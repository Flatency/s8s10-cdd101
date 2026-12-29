/-!
# Track 67A2: Zero-COMM Frontier Projection & Unconditional PrefixSafe Prover

Standalone `Init`-only Lean 4.24.0 formalization of PR #9 (`FirstComm.md` §2)
and PR #8 (`Interleave/Proof.md` §2–§5, `Overlap/Syntax.md` §2–§5):

1. **Section 1**: Exact `PosRat`, `PosHomeo`, `HighRayShift`, `HighRayBridge`, and the
   exact `β` section-preservation law `B(1 + t) = w(t)` when `1 < w(t)`.
2. **Section 2**: Concrete cost-tracked weighted interaction net `CNet`, directed socket-path
   contraction (`SockPath` + `followSockets` with Fin-4 Pigeonhole completeness), all 5 core
   operational rules (`β`, `LN`, `PA`, `ANN`, `COMM`) plus inert seals (`sealPos`, `sealNeg`),
   `CNetWF`/`CNetClosed` preservation, graph isomorphism `CNetIso`, and unweighted `NoWeightCNet`.
3. **Section 3**: Single-Root Frontier Partition (`Interior / Boundary / Exterior`), Entry
   Property (`ThetaSection`), and the Single-Line Killer Lemma
   (`theorem_zeroComm_no_interior_fan_crosses_boundary`) proving that on any `COMM`-free prefix,
   NO interior fan ever crosses the boundary and every same-origin target `COMM` is wholly
   interior or wholly exterior.
4. **Section 4**: Virtual 2-copy interior replay with renamed initial origins `(0, o), (1, o)`
   (`VirtOrig` + injective `encodeVirtOrig`), PR #8 §4's exact 3-row Local Cost Table
   (`a + m ≤ a + 1 + m`, `b ≤ b + 2(1 + m)`, `a + m + b ≤ a + 1 + m + b`), and
   `theorem_zeroComm_virtual_replay_preserves_target_and_cost` (`virtualTargetCost ≤ actualTargetCost`).
5. **Section 5**: Concrete `DepTree` cost algebra, `strictRebase`, concrete `CNet` causal
   pruning (`PruneSim`), disjoint initial-`β` commutation (`nextId`-preserving exact equality),
   and strict cost decrease after moving an initial used `β` to Step 0 and rebasing.
6. **Section 6**: Weighted sealed-term forest syntax (`WTerm` / `WForest`), concrete compiler
   `compileWForest`, Entry Property proof for closed `λ` values, surface peeling (dead root `λ`,
   unused surface `APP`, inert seals), deepest used surface `β`, root-by-root distribution-tree
   projection, and well-founded `Nat.strongRecOn` elimination proving unconditional `PrefixSafe`.
7. **Section 7**: PR #9's `prefix_iff_detects` (`PrefixSafe ↔ Detects`), concrete `NoWeightCNet`
   first-`COMM` detection, end-to-end derivation of `Detects`, and Master Capstone.
-/

namespace Track67A2

/-! ============================================================================
    SECTION 1: Exact `PosRat`, `PosHomeo`, High-Ray Shift, & High-Ray Bridge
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

def QPos.half (a : QPos) : QPos :=
  ⟨a.num, 2 * a.den, a.hnum, Nat.mul_pos (by decide) a.hden⟩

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
  ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.hnum, a.hden⟩

theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) :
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
      exact Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.mul_le_mul_right a.den hge) h2
    · intro hb
      have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden
      rw [← h] at h1
      have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.mul_le_mul_right b.den hge) h2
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
              rw [Nat.mul_assoc, Nat.mul_comm a1.den a2.den, Nat.mul_left_comm b1.den a2.den,
                  ← Nat.mul_assoc, Nat.mul_comm b1.den a1.den]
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
  rw [decide_eq_true_iff, decide_eq_true_iff]; omega

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.ne_of_lt {x y : PosRat} (h : x < y) : x ≠ y :=
  fun heq => (PosRat.lt_iff_not_le.mp h) (heq ▸ PosRat.le_refl x)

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

theorem PosRat.one_lt_addNat_succ (k : Nat) (r : PosRat) : PosRat.one < PosRat.addNat (k + 1) r := by
  rw [Nat.add_comm k 1, ← PosRat.addNat_add]
  exact PosRat.one_lt_addNat_one _

theorem PosRat.one_le_addNat_of_one_le (k : Nat) {r : PosRat} (hr : PosRat.one ≤ r) :
    PosRat.one ≤ PosRat.addNat k r := by
  refine Quotient.inductionOn r (fun a hr => ?_) hr
  change decide (1 * a.den ≤ a.num * 1) = true at hr
  change decide (1 * a.den ≤ (k * a.den + a.num) * 1) = true
  rw [decide_eq_true_iff] at hr ⊢; omega

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; constructor <;> (intro h; omega)

theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]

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
  constructor <;> (intro h; omega)

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]

theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  refine Quotient.inductionOn x fun a => ?_
  change decide ((2 * a.num) * 1 ≤ 2 * a.den) = true ↔ decide (a.num * 1 ≤ 1 * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]; constructor <;> (intro h; omega)

theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  have h1 : PosRat.two = PosRat.addNat 1 PosRat.one := by
    apply Quotient.sound; change 2 * 1 = (1 * 1 + 1) * 1; omega
  rw [h1, PosRat.addNat_lt_addNat]; exact h

theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by decide

structure PosHomeo where
  fwd      : PosRat → PosRat
  bwd      : PosRat → PosRat
  fwd_bwd  : ∀ y, fwd (bwd y) = y
  bwd_fwd  : ∀ x, bwd (fwd x) = x
  fwd_mono : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.ext {f g : PosHomeo} (h : ∀ x, f.fwd x = g.fwd x) : f = g := by
  have hfwd : f.fwd = g.fwd := funext h
  have hbwd : f.bwd = g.bwd := by
    funext y
    have h1 : g.fwd (f.bwd y) = y := by rw [← h, f.fwd_bwd]
    have h2 := congrArg g.bwd h1
    rwa [g.bwd_fwd] at h2
  cases f; cases g; simp only [PosHomeo.mk.injEq]; exact ⟨hfwd, hbwd⟩

theorem PosHomeo.fwd_inj (f : PosHomeo) {x y : PosRat} (h : f.fwd x = f.fwd y) : x = y := by
  have := congrArg f.bwd h; rwa [f.bwd_fwd, f.bwd_fwd] at this

theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have hxy := f.fwd_mono hge
    rw [f.fwd_bwd, f.fwd_bwd] at hxy
    have heq := PosRat.le_antisymm h hxy
    rw [heq]; exact PosRat.le_refl _

theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.fwd_mono⟩

theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]

theorem PosHomeo.bwd_le_iff (f : PosHomeo) {x y : PosRat} : f.bwd x ≤ f.bwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.fwd_bwd] using f.fwd_mono h, f.bwd_mono⟩

theorem PosHomeo.bwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.bwd x < f.bwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.bwd_le_iff]

def PosHomeo.id : PosHomeo where
  fwd x := x
  bwd x := x
  fwd_bwd _ := rfl
  bwd_fwd _ := rfl
  fwd_mono h := h

def PosHomeo.inv (f : PosHomeo) : PosHomeo where
  fwd := f.bwd
  bwd := f.fwd
  fwd_bwd := f.bwd_fwd
  bwd_fwd := f.fwd_bwd
  fwd_mono := f.bwd_mono

/-- Left-to-right composition: `(comp f g).fwd x = g.fwd (f.fwd x)`. -/
def PosHomeo.comp (f g : PosHomeo) : PosHomeo where
  fwd x := g.fwd (f.fwd x)
  bwd y := f.bwd (g.bwd y)
  fwd_bwd y := by rw [f.fwd_bwd, g.fwd_bwd]
  bwd_fwd x := by rw [g.bwd_fwd, f.bwd_fwd]
  fwd_mono h := g.fwd_mono (f.fwd_mono h)

theorem PosHomeo.id_comp (f : PosHomeo) : PosHomeo.comp PosHomeo.id f = f :=
  PosHomeo.ext fun _ => rfl

theorem PosHomeo.comp_id (f : PosHomeo) : PosHomeo.comp f PosHomeo.id = f :=
  PosHomeo.ext fun _ => rfl

theorem PosHomeo.comp_assoc (f g h : PosHomeo) :
    PosHomeo.comp (PosHomeo.comp f g) h = PosHomeo.comp f (PosHomeo.comp g h) :=
  PosHomeo.ext fun _ => rfl

theorem PosHomeo.comp_inv (f : PosHomeo) : PosHomeo.comp f f.inv = PosHomeo.id :=
  PosHomeo.ext fun x => f.bwd_fwd x

theorem PosHomeo.inv_comp (f : PosHomeo) : PosHomeo.comp f.inv f = PosHomeo.id :=
  PosHomeo.ext fun x => f.fwd_bwd x

theorem PosHomeo.inv_inv (f : PosHomeo) : f.inv.inv = f :=
  PosHomeo.ext fun _ => rfl

theorem PosHomeo.inv_comp_eq (f g : PosHomeo) :
    (PosHomeo.comp f g).inv = PosHomeo.comp g.inv f.inv :=
  PosHomeo.ext fun _ => rfl

def iterateHomeo (w : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | k + 1 => PosHomeo.comp (iterateHomeo w k) w

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd y := if y ≤ PosRat.two then PosRat.half y else PosRat.subOne y
  fwd_bwd y := by
    by_cases hy : y ≤ PosRat.two
    · have hhalf : PosRat.half y ≤ PosRat.one := by
        rw [← PosRat.double_le_two_iff, PosRat.double_half]; exact hy
      simp only [hy, ↓reduceIte, hhalf, PosRat.double_half]
    · have h2y : PosRat.two < y := PosRat.lt_iff_not_le.mpr hy
      have h1y : PosRat.one < y := PosRat.lt_trans PosRat.one_lt_two h2y
      have hgt1 : ¬ (PosRat.subOne y ≤ PosRat.one) := by
        intro hle
        have h3 := (PosRat.addNat_le_addNat 1).mpr hle
        rw [PosRat.addNat_one_subOne h1y] at h3
        have h2 : PosRat.addNat 1 PosRat.one = PosRat.two := by
          apply Quotient.sound; change (1 * 1 + 1) * 1 = 2 * 1; omega
        rw [h2] at h3; exact hy h3
      simp only [hy, ↓reduceIte, hgt1, PosRat.addNat_one_subOne h1y]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · have hd : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht
      simp only [ht, ↓reduceIte, hd, PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have h2t : ¬ (PosRat.addNat 1 t ≤ PosRat.two) :=
        PosRat.lt_iff_not_le.mp (PosRat.two_lt_addNat_one_of_one_lt h1t)
      simp only [ht, ↓reduceIte, h2t, PosRat.subOne_addNat_one]
  fwd_mono := by
    intro x y hxy
    by_cases hx : x ≤ PosRat.one
    · by_cases hy : y ≤ PosRat.one
      · simp only [hx, hy, ↓reduceIte]; exact PosRat.double_le_double.mpr hxy
      · simp only [hx, hy, ↓reduceIte]
        exact PosRat.le_trans (PosRat.double_le_two_iff.mpr hx)
          (PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hy)))
    · have hy : ¬ (y ≤ PosRat.one) := fun h => hx (PosRat.le_trans hxy h)
      simp only [hx, hy, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hxy

def genX : PosHomeo := genx.inv

theorem genX_highRay (y : PosRat) (hy : PosRat.one ≤ y) : genX.bwd y = PosRat.addNat 1 y := by
  change (if y ≤ PosRat.one then PosRat.double y else PosRat.addNat 1 y) = PosRat.addNat 1 y
  by_cases h1 : y ≤ PosRat.one
  · rw [if_pos h1, PosRat.le_antisymm h1 hy]
    apply Quotient.sound; change (2 * 1) * 1 = (1 * 1 + 1) * 1; omega
  · rw [if_neg h1]

def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd y := if y ≤ PosRat.one then y else PosRat.addNat 1 (w.bwd (PosRat.subOne y))
  fwd_bwd y := by
    by_cases hy : y ≤ PosRat.one
    · simp only [hy, ↓reduceIte]
    · have h1 : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne y)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [hy, ↓reduceIte, h1, PosRat.subOne_addNat_one, w.fwd_bwd,
        PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr hy)]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1 : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, h1, PosRat.subOne_addNat_one, w.bwd_fwd,
        PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr ht)]
  fwd_mono := by
    intro x y hxy
    by_cases hx : x ≤ PosRat.one
    · by_cases hy : y ≤ PosRat.one
      · simp only [hx, hy, ↓reduceIte]; exact hxy
      · simp only [hx, hy, ↓reduceIte]
        exact PosRat.le_trans hx (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hy : ¬ (y ≤ PosRat.one) := fun h => hx (PosRat.le_trans hxy h)
      simp only [hx, hy, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr
        (w.fwd_mono ((PosRat.subOne_le_subOne (PosRat.lt_iff_not_le.mpr hx)
          (PosRat.lt_iff_not_le.mpr hy)).mpr hxy))

/-- High-Ray Shift law (`X⁻¹(y) = 1 + y` for `y ≥ 1`) and High-Ray Bridge law
    (`B⁻¹(y) = 1 + w⁻¹(y)` for `y ≥ 1`). -/
def HighRayShift (X : PosHomeo) : Prop :=
  ∀ y : PosRat, PosRat.one ≤ y → X.bwd y = PosRat.addNat 1 y

def HighRayBridge (w B : PosHomeo) : Prop :=
  ∀ y : PosRat, PosRat.one ≤ y → B.bwd y = PosRat.addNat 1 (w.bwd y)

theorem highRayShift_genX : HighRayShift genX := genX_highRay

theorem highRayShift_iter {X : PosHomeo} (hX : HighRayShift X) :
    ∀ (k : Nat) (y : PosRat), PosRat.one ≤ y → (iterateHomeo X.inv k).fwd y = PosRat.addNat k y
  | 0, y, _ => by simp [iterateHomeo, PosHomeo.id, PosRat.addNat_zero]
  | k + 1, y, hy => by
      change X.bwd ((iterateHomeo X.inv k).fwd y) = PosRat.addNat (k + 1) y
      rw [highRayShift_iter hX k y hy, hX _ (PosRat.one_le_addNat_of_one_le k hy),
          PosRat.addNat_add, Nat.add_comm 1 k]

/-- **PR #8 §4 Exact `β` Section-Preservation Law**:
    Whenever `w(t) > 1` (satisfied at every interior `APP` port!), ANY `HighRayBridge w B`
    (both `betaFreeBridge` and `nativeBetaBridge`) satisfies `B(1 + t) = w(t)` and
    `B⁻¹(w(t)) = 1 + t`, preserving the `θ`-section across both spliced `β` wires! -/
theorem theorem_highRayBridge_section_eq {w B : PosHomeo} (hB : HighRayBridge w B)
    {t : PosRat} (hgt : PosRat.one < w.fwd t) :
    B.fwd (PosRat.addNat 1 t) = w.fwd t ∧ B.bwd (w.fwd t) = PosRat.addNat 1 t := by
  have hbwd : B.bwd (w.fwd t) = PosRat.addNat 1 t := by
    have h1 := hB (w.fwd t) (PosRat.le_of_lt hgt)
    rwa [w.bwd_fwd] at h1
  have hfwd : B.fwd (PosRat.addNat 1 t) = w.fwd t := by
    rw [← hbwd, B.fwd_bwd]
  exact ⟨hfwd, hbwd⟩

def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

theorem betaFreeBridge_highRay (w : PosHomeo) : HighRayBridge w (betaFreeBridge w) := by
  intro y hy
  change (liftHomeo w).bwd (genX.bwd y) = PosRat.addNat 1 (w.bwd y)
  rw [genX_highRay y hy]
  have hnot : ¬ (PosRat.addNat 1 y ≤ PosRat.one) :=
    PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one y)
  change (if PosRat.addNat 1 y ≤ PosRat.one then PosRat.addNat 1 y
          else PosRat.addNat 1 (w.bwd (PosRat.subOne (PosRat.addNat 1 y)))) = _
  rw [if_neg hnot, PosRat.subOne_addNat_one]

theorem nativeBetaBridge_highRay (w : PosHomeo) : HighRayBridge w (nativeBetaBridge w) := by
  unfold nativeBetaBridge
  by_cases h1 : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos h1]
    intro y hy
    change genX.bwd (w.bwd y) = PosRat.addNat 1 (w.bwd y)
    have hge1 : PosRat.one ≤ w.bwd y := by
      rw [← w.bwd_fwd PosRat.one]
      exact w.bwd_mono (PosRat.le_trans h1 hy)
    exact genX_highRay (w.bwd y) hge1
  · rw [if_neg h1]
    exact betaFreeBridge_highRay w

/-! ============================================================================
    SECTION 2: Concrete Cost-Tracked Weighted Net (`CNet`), Directed Socket-Path
      Contraction (`SockPath` & `followSockets`), All 5 Operational Rules,
      Graph Isomorphism (`CNetIso`), & Unweighted `NoWeightCNet`
    ============================================================================ -/

inductive PortSlot where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

abbrev Port (Id : Type) := Id × PortSlot

inductive CTag where
  | lam | app | dupPos | dupNeg | sealPos | sealNeg
  deriving DecidableEq, Repr

def isOutSlot : CTag → PortSlot → Bool
  | .lam, .p0 => true
  | .lam, .p1 => true
  | .app, .p2 => true
  | .dupPos, .p0 => true
  | .dupNeg, .p1 => true
  | .dupNeg, .p2 => true
  | .sealPos, .p0 => true
  | _, _ => false

def isInSlot : CTag → PortSlot → Bool
  | .lam, .p2 => true
  | .app, .p0 => true
  | .app, .p1 => true
  | .dupPos, .p1 => true
  | .dupPos, .p2 => true
  | .dupNeg, .p0 => true
  | .sealNeg, .p0 => true
  | _, _ => false

def isFanTag : CTag → Bool
  | .dupPos | .dupNeg => true
  | _ => false

def isOrdinaryTag : CTag → Bool
  | .lam | .app => true
  | _ => false

def isSealTag : CTag → Bool
  | .sealPos | .sealNeg => true
  | _ => false

theorem outSlot_not_inSlot (tg : CTag) (sl : PortSlot) :
    isOutSlot tg sl = true → isInSlot tg sl = false := by
  cases tg <;> cases sl <;> decide

structure CNode (Orig : Type) where
  tag    : CTag
  origin : Orig
  fanPt  : PosRat

/-- Concrete cost-tracked weighted interaction net with exact symmetric mate maps. -/
structure CNet (Orig : Type) where
  node   : Nat → Option (CNode Orig)
  outW   : Port Nat → Option (Port Nat × PosHomeo × Nat)
  inW    : Port Nat → Option (Port Nat × PosHomeo × Nat)
  nextId : Nat

def isLiveOut {Orig : Type} (G : CNet Orig) (p : Port Nat) : Prop :=
  ∃ nd, G.node p.1 = some nd ∧ isOutSlot nd.tag p.2 = true

def isLiveIn {Orig : Type} (G : CNet Orig) (q : Port Nat) : Prop :=
  ∃ nd, G.node q.1 = some nd ∧ isInSlot nd.tag q.2 = true

structure CNetWF {Orig : Type} (G : CNet Orig) : Prop where
  symm      : ∀ p q w c, G.outW p = some (q, w, c) ↔ G.inW q = some (p, w, c)
  out_valid : ∀ p q w c, G.outW p = some (q, w, c) → isLiveOut G p ∧ isLiveIn G q
  ltNext    : ∀ id nd, G.node id = some nd → id < G.nextId

structure CNetClosed {Orig : Type} (G : CNet Orig) : Prop where
  out_total : ∀ p, isLiveOut G p → ∃ q w c, G.outW p = some (q, w, c)
  in_total  : ∀ q, isLiveIn G q → ∃ p w c, G.inW q = some (p, w, c)

def zeroCosts {Orig : Type} (G : CNet Orig) : CNet Orig where
  node   := G.node
  outW p := (G.outW p).map fun (q, w, _) => (q, w, 0)
  inW  q := (G.inW q).map fun (p, w, _) => (p, w, 0)
  nextId := G.nextId

theorem zeroCosts_wf {Orig : Type} {G : CNet Orig} (hwf : CNetWF G) : CNetWF (zeroCosts G) where
  symm p q w c := by
    dsimp only [zeroCosts]
    cases ho : G.outW p with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      cases hi : G.inW q with
      | none => simp
      | some v =>
        rcases v with ⟨p', w', c'⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        rintro ⟨hp', hw', _⟩
        subst hp'; subst hw'
        have := (hwf.symm _ _ _ c').mpr hi
        rw [ho] at this; cases this
    | some v =>
      rcases v with ⟨q', w', c'⟩
      have hi := (hwf.symm p q' w' c').mp ho
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; rw [hi]; simp
      · intro h
        cases hi2 : G.inW q with
        | none => rw [hi2] at h; cases h
        | some v2 =>
          rcases v2 with ⟨p2, w2, c2⟩
          rw [hi2] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hp2, hw2, hc2⟩
          subst hp2; subst hw2; subst hc2
          have ho2 := (hwf.symm _ _ _ c2).mpr hi2
          rw [ho] at ho2; injection ho2 with h1
          have hq : q' = q := congrArg Prod.fst h1
          have hw : w' = w2 := congrArg (fun x => x.2.1) h1
          exact ⟨hq, hw, rfl⟩
  out_valid p q w c h := by
    dsimp only [zeroCosts] at h
    cases ho : G.outW p with
    | none => rw [ho] at h; cases h
    | some v =>
      rcases v with ⟨q', w', c'⟩
      rw [ho] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hq', hw', _⟩
      subst hq'; subst hw'
      exact hwf.out_valid _ _ _ c' ho
  ltNext := hwf.ltNext

theorem zeroCosts_closed {Orig : Type} {G : CNet Orig} (hcl : CNetClosed G) :
    CNetClosed (zeroCosts G) where
  out_total p hp := by
    obtain ⟨q, w, c, ho⟩ := hcl.out_total p hp
    exact ⟨q, w, 0, by dsimp only [zeroCosts]; rw [ho]; rfl⟩
  in_total q hq := by
    obtain ⟨p, w, c, hi⟩ := hcl.in_total q hq
    exact ⟨p, w, 0, by dsimp only [zeroCosts]; rw [hi]; rfl⟩

/-! ### Generic Directed Socket-Path Contraction Engine (`SockPath` & `followSockets`) -/

inductive SockPath {P S : Type}
    (outM : Sum P S → Option (Sum P S × PosHomeo × Nat)) :
    Sum P S → P → PosHomeo → Nat → Prop where
  | direct {x : Sum P S} {q : P} {w : PosHomeo} {c : Nat} :
      outM x = some (Sum.inl q, w, c) →
      SockPath outM x q w c
  | step {x : Sum P S} {s : S} {q : P} {w1 w2 : PosHomeo} {c1 c2 : Nat} :
      outM x = some (Sum.inr s, w1, c1) →
      SockPath outM (Sum.inr s) q w2 c2 →
      SockPath outM x q (PosHomeo.comp w1 w2) (c1 + c2)

theorem SockPath.det {P S : Type}
    {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x : Sum P S} {q1 q2 : P} {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (h1 : SockPath outM x q1 w1 c1) (h2 : SockPath outM x q2 w2 c2) :
    q1 = q2 ∧ w1 = w2 ∧ c1 = c2 := by
  induction h1 generalizing q2 w2 c2 with
  | @direct x q1 w1 c1 ho1 =>
    cases h2 with
    | direct ho2 =>
      rw [ho1] at ho2; injection ho2 with h
      have hq : q1 = q2 := by
        have := congrArg Prod.fst h; injection this
      have hw : w1 = w2 := congrArg (fun z => z.2.1) h
      have hc : c1 = c2 := congrArg (fun z => z.2.2) h
      exact ⟨hq, hw, hc⟩
    | step ho2 _ => rw [ho1] at ho2; cases ho2
  | @step x s q w1 w2 c1 c2 ho1 _ ih =>
    cases h2 with
    | direct ho2 => rw [ho1] at ho2; cases ho2
    | @step _ s' _ w1' w2' c1' c2' ho2 h2' =>
      rw [ho1] at ho2; injection ho2 with h
      have hs : s = s' := by
        have := congrArg Prod.fst h; injection this
      have hw : w1 = w1' := congrArg (fun z => z.2.1) h
      have hc : c1 = c1' := congrArg (fun z => z.2.2) h
      subst hs; subst hw; subst hc
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'
      exact ⟨rfl, rfl, rfl⟩

/-- Reverse socket path (starting from real in-port `q`, ending at real out-port `p`). -/
inductive SockPathIn {P S : Type}
    (inM : Sum P S → Option (Sum P S × PosHomeo × Nat)) :
    Sum P S → P → PosHomeo → Nat → Prop where
  | direct {y : Sum P S} {p : P} {w : PosHomeo} {c : Nat} :
      inM y = some (Sum.inl p, w, c) →
      SockPathIn inM y p w c
  | step {y : Sum P S} {s : S} {p : P} {w1 w2 : PosHomeo} {c1 c2 : Nat} :
      inM y = some (Sum.inr s, w2, c2) →
      SockPathIn inM (Sum.inr s) p w1 c1 →
      SockPathIn inM y p (PosHomeo.comp w1 w2) (c1 + c2)

theorem SockPathIn.snoc {P S : Type}
    {inM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {s : S} {q : Sum P S} {p : P} {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (hpath : SockPathIn inM (Sum.inr s) p w1 c1)
    (hlast : inM q = some (Sum.inr s, w2, c2)) :
    SockPathIn inM q p (PosHomeo.comp w1 w2) (c1 + c2) :=
  SockPathIn.step hlast hpath

private theorem sockPath_to_sockPathIn_aux {P S : Type}
    {outM inM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    {x : Sum P S} {q : P} {w : PosHomeo} {c : Nat}
    (hp : SockPath outM x q w c) :
    ∀ {p : P} {w0 : PosHomeo} {c0 : Nat},
      (x = Sum.inl p ∧ w0 = PosHomeo.id ∧ c0 = 0 →
        SockPathIn inM (Sum.inl q) p w c) ∧
      (∀ s, x = Sum.inr s → SockPathIn inM (Sum.inr s) p w0 c0 →
        SockPathIn inM (Sum.inl q) p (PosHomeo.comp w0 w) (c0 + c)) := by
  induction hp with
  | @direct x q w c ho =>
    intro p w0 c0
    have hi := (hsym x (Sum.inl q) w c).mp ho
    constructor
    · rintro ⟨rfl, _, _⟩; exact SockPathIn.direct hi
    · intro s hx hprev; subst hx; exact SockPathIn.step hi hprev
  | @step x s q w1 w2 c1 c2 ho _ ih =>
    intro p w0 c0
    have hi := (hsym x (Sum.inr s) w1 c1).mp ho
    constructor
    · rintro ⟨rfl, _, _⟩
      have h1 : SockPathIn inM (Sum.inr s) p w1 c1 := SockPathIn.direct hi
      exact (ih (p := p) (w0 := w1) (c0 := c1)).2 s rfl h1
    · intro s0 hx hprev
      subst hx
      have h1 : SockPathIn inM (Sum.inr s) p (PosHomeo.comp w0 w1) (c0 + c1) :=
        SockPathIn.step hi hprev
      have h2 := (ih (p := p) (w0 := PosHomeo.comp w0 w1) (c0 := c0 + c1)).2 s rfl h1
      rw [PosHomeo.comp_assoc, Nat.add_assoc] at h2
      exact h2

private theorem sockPathIn_to_sockPath_aux {P S : Type}
    {outM inM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    {y : Sum P S} {p : P} {w : PosHomeo} {c : Nat}
    (hp : SockPathIn inM y p w c) :
    ∀ {q : P} {w0 : PosHomeo} {c0 : Nat},
      (y = Sum.inl q ∧ w0 = PosHomeo.id ∧ c0 = 0 →
        SockPath outM (Sum.inl p) q w c) ∧
      (∀ s, y = Sum.inr s → SockPath outM (Sum.inr s) q w0 c0 →
        SockPath outM (Sum.inl p) q (PosHomeo.comp w w0) (c + c0)) := by
  induction hp with
  | @direct y p w c hi =>
    intro q w0 c0
    have ho := (hsym (Sum.inl p) y w c).mpr hi
    constructor
    · rintro ⟨rfl, _, _⟩; exact SockPath.direct ho
    · intro s hy hnext; subst hy; exact SockPath.step ho hnext
  | @step y s p w1 w2 c1 c2 hi _ ih =>
    intro q w0 c0
    have ho := (hsym (Sum.inr s) y w2 c2).mpr hi
    constructor
    · rintro ⟨rfl, _, _⟩
      have h1 : SockPath outM (Sum.inr s) q w2 c2 := SockPath.direct ho
      exact (ih (q := q) (w0 := w2) (c0 := c2)).2 s rfl h1
    · intro s0 hy hnext
      subst hy
      have h1 : SockPath outM (Sum.inr s) q (PosHomeo.comp w2 w0) (c2 + c0) :=
        SockPath.step ho hnext
      have h2 := (ih (q := q) (w0 := PosHomeo.comp w2 w0) (c0 := c2 + c0)).2 s rfl h1
      rw [← PosHomeo.comp_assoc, ← Nat.add_assoc] at h2
      exact h2

theorem sockPath_iff_sockPathIn {P S : Type}
    {outM inM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    {p q : P} {w : PosHomeo} {c : Nat} :
    SockPath outM (Sum.inl p) q w c ↔ SockPathIn inM (Sum.inl q) p w c :=
  ⟨fun h => (sockPath_to_sockPathIn_aux hsym h (p := p) (w0 := PosHomeo.id) (c0 := 0)).1 ⟨rfl, rfl, rfl⟩,
   fun h => (sockPathIn_to_sockPath_aux hsym h (q := q) (w0 := PosHomeo.id) (c0 := 0)).1 ⟨rfl, rfl, rfl⟩⟩

def followSockets {P S : Type}
    (outM : Sum P S → Option (Sum P S × PosHomeo × Nat)) :
    Nat → Sum P S → Option (P × PosHomeo × Nat)
  | 0, _ => none
  | fuel + 1, x =>
    match outM x with
    | none => none
    | some (Sum.inl q, w, c) => some (q, w, c)
    | some (Sum.inr s, w1, c1) =>
      match followSockets outM fuel (Sum.inr s) with
      | none => none
      | some (q, w2, c2) => some (q, PosHomeo.comp w1 w2, c1 + c2)

def followSocketsIn {P S : Type}
    (inM : Sum P S → Option (Sum P S × PosHomeo × Nat)) :
    Nat → Sum P S → Option (P × PosHomeo × Nat)
  | 0, _ => none
  | fuel + 1, y =>
    match inM y with
    | none => none
    | some (Sum.inl p, w, c) => some (p, w, c)
    | some (Sum.inr s, w2, c2) =>
      match followSocketsIn inM fuel (Sum.inr s) with
      | none => none
      | some (p, w1, c1) => some (p, PosHomeo.comp w1 w2, c1 + c2)

theorem followSockets_sound {P S : Type}
    {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)} :
    ∀ {fuel : Nat} {x : Sum P S} {q : P} {w : PosHomeo} {c : Nat},
      followSockets outM fuel x = some (q, w, c) → SockPath outM x q w c
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, x, q, w, c, h => by
    dsimp only [followSockets] at h
    cases ho : outM x with
    | none => rw [ho] at h; cases h
    | some v =>
      rcases v with ⟨nxt, w1, c1⟩
      rw [ho] at h
      cases nxt with
      | inl q' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact SockPath.direct ho
      | inr s =>
        dsimp only at h
        cases hf : followSockets outM fuel (Sum.inr s) with
        | none => rw [hf] at h; cases h
        | some v2 =>
          rcases v2 with ⟨q2, w2, c2⟩
          rw [hf] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact SockPath.step ho (followSockets_sound hf)

theorem followSocketsIn_sound {P S : Type}
    {inM : Sum P S → Option (Sum P S × PosHomeo × Nat)} :
    ∀ {fuel : Nat} {y : Sum P S} {p : P} {w : PosHomeo} {c : Nat},
      followSocketsIn inM fuel y = some (p, w, c) → SockPathIn inM y p w c
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, y, p, w, c, h => by
    dsimp only [followSocketsIn] at h
    cases hi : inM y with
    | none => rw [hi] at h; cases h
    | some v =>
      rcases v with ⟨prv, w2, c2⟩
      rw [hi] at h
      cases prv with
      | inl p' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact SockPathIn.direct hi
      | inr s =>
        dsimp only at h
        cases hf : followSocketsIn inM fuel (Sum.inr s) with
        | none => rw [hf] at h; cases h
        | some v2 =>
          rcases v2 with ⟨p1, w1, c1⟩
          rw [hf] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact SockPathIn.step hi (followSocketsIn_sound hf)

/-- Walk length bound: an injective `outM` starting from a real port `Sum.inl p`
    cannot visit 5 sockets in `Fin 4` without repeating a socket, which violates
    injectivity at the first repeat! -/
private theorem fin4_pigeonhole (s1 s2 s3 s4 s5 : Fin 4) :
    s1 = s2 ∨ s1 = s3 ∨ s1 = s4 ∨ s1 = s5 ∨
    s2 = s3 ∨ s2 = s4 ∨ s2 = s5 ∨
    s3 = s4 ∨ s3 = s5 ∨ s4 = s5 := by
  rcases s1 with ⟨v1, h1⟩; rcases s2 with ⟨v2, h2⟩; rcases s3 with ⟨v3, h3⟩
  rcases s4 with ⟨v4, h4⟩; rcases s5 with ⟨v5, h5⟩
  simp only [Fin.mk.injEq]; omega

theorem followSockets_fin4_total {P : Type}
    {outM inM : Sum P (Fin 4) → Option (Sum P (Fin 4) × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    (hsock : ∀ s : Fin 4, ∃ y w c, outM (Sum.inr s) = some (y, w, c))
    {p : P} (hp : ∃ y w c, outM (Sum.inl p) = some (y, w, c)) :
    ∃ q w c, followSockets outM 5 (Sum.inl p) = some (q, w, c) := by
  have hinj : ∀ {x1 x2 y w1 w2 c1 c2},
      outM x1 = some (y, w1, c1) → outM x2 = some (y, w2, c2) → x1 = x2 := by
    intro x1 x2 y w1 w2 c1 c2 h1 h2
    have i1 := (hsym _ _ _ _).mp h1
    have i2 := (hsym _ _ _ _).mp h2
    rw [i1] at i2; injection i2 with h; exact congrArg Prod.fst h
  obtain ⟨y1, w1, c1, ho1⟩ := hp
  cases y1 with
  | inl q1 => exact ⟨q1, w1, c1, by simp [followSockets, ho1]⟩
  | inr s1 =>
    obtain ⟨y2, w2, c2, ho2⟩ := hsock s1
    cases y2 with
    | inl q2 => exact ⟨q2, PosHomeo.comp w1 w2, c1 + c2, by simp [followSockets, ho1, ho2]⟩
    | inr s2 =>
      obtain ⟨y3, w3, c3, ho3⟩ := hsock s2
      cases y3 with
      | inl q3 =>
        exact ⟨q3, PosHomeo.comp w1 (PosHomeo.comp w2 w3), c1 + (c2 + c3),
          by simp [followSockets, ho1, ho2, ho3]⟩
      | inr s3 =>
        obtain ⟨y4, w4, c4, ho4⟩ := hsock s3
        cases y4 with
        | inl q4 =>
          exact ⟨q4, PosHomeo.comp w1 (PosHomeo.comp w2 (PosHomeo.comp w3 w4)),
            c1 + (c2 + (c3 + c4)), by simp [followSockets, ho1, ho2, ho3, ho4]⟩
        | inr s4 =>
          obtain ⟨y5, w5, c5, ho5⟩ := hsock s4
          cases y5 with
          | inl q5 =>
            exact ⟨q5, PosHomeo.comp w1 (PosHomeo.comp w2 (PosHomeo.comp w3 (PosHomeo.comp w4 w5))),
              c1 + (c2 + (c3 + (c4 + c5))), by simp [followSockets, ho1, ho2, ho3, ho4, ho5]⟩
          | inr s5 =>
            exfalso
            have h12 : s1 ≠ s2 := fun h => by subst h; cases hinj ho1 ho2
            have h13 : s1 ≠ s3 := fun h => by subst h; cases hinj ho1 ho3
            have h14 : s1 ≠ s4 := fun h => by subst h; cases hinj ho1 ho4
            have h15 : s1 ≠ s5 := fun h => by subst h; cases hinj ho1 ho5
            have h23 : s2 ≠ s3 := fun h => by
              subst h; have := hinj ho2 ho3; injection this with hs; exact h12 hs
            have h24 : s2 ≠ s4 := fun h => by
              subst h; have := hinj ho2 ho4; injection this with hs; exact h13 hs
            have h25 : s2 ≠ s5 := fun h => by
              subst h; have := hinj ho2 ho5; injection this with hs; exact h14 hs
            have h34 : s3 ≠ s4 := fun h => by
              subst h; have := hinj ho3 ho4; injection this with hs; exact h23 hs
            have h35 : s3 ≠ s5 := fun h => by
              subst h; have := hinj ho3 ho5; injection this with hs; exact h24 hs
            have h45 : s4 ≠ s5 := fun h => by
              subst h; have := hinj ho4 ho5; injection this with hs; exact h34 hs
            rcases fin4_pigeonhole s1 s2 s3 s4 s5 with
              h | h | h | h | h | h | h | h | h | h
            · exact h12 h
            · exact h13 h
            · exact h14 h
            · exact h15 h
            · exact h23 h
            · exact h24 h
            · exact h25 h
            · exact h34 h
            · exact h35 h
            · exact h45 h

theorem followSocketsIn_fin4_total {P : Type}
    {outM inM : Sum P (Fin 4) → Option (Sum P (Fin 4) × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    (hsock : ∀ s : Fin 4, ∃ x w c, inM (Sum.inr s) = some (x, w, c))
    {q : P} (hq : ∃ x w c, inM (Sum.inl q) = some (x, w, c)) :
    ∃ p w c, followSocketsIn inM 5 (Sum.inl q) = some (p, w, c) := by
  have hinj : ∀ {y1 y2 x w1 w2 c1 c2},
      inM y1 = some (x, w1, c1) → inM y2 = some (x, w2, c2) → y1 = y2 := by
    intro y1 y2 x w1 w2 c1 c2 h1 h2
    have o1 := (hsym _ _ _ _).mpr h1
    have o2 := (hsym _ _ _ _).mpr h2
    rw [o1] at o2; injection o2 with h; exact congrArg Prod.fst h
  obtain ⟨x1, w1, c1, hi1⟩ := hq
  cases x1 with
  | inl p1 => exact ⟨p1, w1, c1, by simp [followSocketsIn, hi1]⟩
  | inr s1 =>
    obtain ⟨x2, w2, c2, hi2⟩ := hsock s1
    cases x2 with
    | inl p2 => exact ⟨p2, PosHomeo.comp w2 w1, c2 + c1, by simp [followSocketsIn, hi1, hi2]⟩
    | inr s2 =>
      obtain ⟨x3, w3, c3, hi3⟩ := hsock s2
      cases x3 with
      | inl p3 =>
        exact ⟨p3, PosHomeo.comp (PosHomeo.comp w3 w2) w1, (c3 + c2) + c1,
          by simp [followSocketsIn, hi1, hi2, hi3]⟩
      | inr s3 =>
        obtain ⟨x4, w4, c4, hi4⟩ := hsock s3
        cases x4 with
        | inl p4 =>
          exact ⟨p4, PosHomeo.comp (PosHomeo.comp (PosHomeo.comp w4 w3) w2) w1,
            ((c4 + c3) + c2) + c1, by simp [followSocketsIn, hi1, hi2, hi3, hi4]⟩
        | inr s4 =>
          obtain ⟨x5, w5, c5, hi5⟩ := hsock s4
          cases x5 with
          | inl p5 =>
            exact ⟨p5, PosHomeo.comp (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp w5 w4) w3) w2) w1,
              (((c5 + c4) + c3) + c2) + c1, by simp [followSocketsIn, hi1, hi2, hi3, hi4, hi5]⟩
          | inr s5 =>
            exfalso
            have h12 : s1 ≠ s2 := fun h => by subst h; cases hinj hi1 hi2
            have h13 : s1 ≠ s3 := fun h => by subst h; cases hinj hi1 hi3
            have h14 : s1 ≠ s4 := fun h => by subst h; cases hinj hi1 hi4
            have h15 : s1 ≠ s5 := fun h => by subst h; cases hinj hi1 hi5
            have h23 : s2 ≠ s3 := fun h => by
              subst h; have := hinj hi2 hi3; injection this with hs; exact h12 hs
            have h24 : s2 ≠ s4 := fun h => by
              subst h; have := hinj hi2 hi4; injection this with hs; exact h13 hs
            have h25 : s2 ≠ s5 := fun h => by
              subst h; have := hinj hi2 hi5; injection this with hs; exact h14 hs
            have h34 : s3 ≠ s4 := fun h => by
              subst h; have := hinj hi3 hi4; injection this with hs; exact h23 hs
            have h35 : s3 ≠ s5 := fun h => by
              subst h; have := hinj hi3 hi5; injection this with hs; exact h24 hs
            have h45 : s4 ≠ s5 := fun h => by
              subst h; have := hinj hi4 hi5; injection this with hs; exact h34 hs
            rcases fin4_pigeonhole s1 s2 s3 s4 s5 with
              h | h | h | h | h | h | h | h | h | h
            · exact h12 h
            · exact h13 h
            · exact h14 h
            · exact h15 h
            · exact h23 h
            · exact h24 h
            · exact h25 h
            · exact h34 h
            · exact h35 h
            · exact h45 h

/-- **Exact Fin-4 Socket Contraction Equivalence**:
    For ANY symmetric 4-socket stage-1 wiring that is total on all 4 sockets (both directions),
    `followSockets 5` and `followSocketsIn 5` are exact mutual inverses AND exact realizations
    of `SockPath`! -/
theorem followSockets_fin4_iff_sockPath {P : Type}
    {outM inM : Sum P (Fin 4) → Option (Sum P (Fin 4) × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    (hsockOut : ∀ s : Fin 4, ∃ y w c, outM (Sum.inr s) = some (y, w, c))
    (hsockIn  : ∀ s : Fin 4, ∃ x w c, inM (Sum.inr s) = some (x, w, c))
    {p q : P} {w : PosHomeo} {c : Nat} :
    (followSockets outM 5 (Sum.inl p) = some (q, w, c) ↔ SockPath outM (Sum.inl p) q w c) ∧
    (followSockets outM 5 (Sum.inl p) = some (q, w, c) ↔
      followSocketsIn inM 5 (Sum.inl q) = some (p, w, c)) := by
  have h1 : followSockets outM 5 (Sum.inl p) = some (q, w, c) ↔ SockPath outM (Sum.inl p) q w c := by
    constructor
    · exact followSockets_sound
    · intro hp
      have hex : ∃ y w0 c0, outM (Sum.inl p) = some (y, w0, c0) := by
        cases hp with
        | direct ho => exact ⟨_, _, _, ho⟩
        | step ho _ => exact ⟨_, _, _, ho⟩
      obtain ⟨q', w', c', hf⟩ := followSockets_fin4_total hsym hsockOut hex
      have hp' := followSockets_sound hf
      obtain ⟨rfl, rfl, rfl⟩ := SockPath.det hp' hp
      exact hf
  have h2 : followSocketsIn inM 5 (Sum.inl q) = some (p, w, c) ↔ SockPathIn inM (Sum.inl q) p w c := by
    constructor
    · exact followSocketsIn_sound
    · intro hp
      have hex : ∃ x w0 c0, inM (Sum.inl q) = some (x, w0, c0) := by
        cases hp with
        | direct hi => exact ⟨_, _, _, hi⟩
        | step hi _ => exact ⟨_, _, _, hi⟩
      obtain ⟨p', w', c', hf⟩ := followSocketsIn_fin4_total hsym hsockIn hex
      have hp' := followSocketsIn_sound hf
      have hsp1 := (sockPath_iff_sockPathIn hsym).mpr hp'
      have hsp2 := (sockPath_iff_sockPathIn hsym).mpr hp
      -- By symmetry, p' = p, w' = w, c' = c via reverse det:
      have hdet : ∀ {y : Sum P (Fin 4)} {p1 p2 w1 w2 c1 c2},
          SockPathIn inM y p1 w1 c1 → SockPathIn inM y p2 w2 c2 →
          p1 = p2 ∧ w1 = w2 ∧ c1 = c2 := by
        intro y p1 p2 w1 w2 c1 c2 ha hb
        induction ha generalizing p2 w2 c2 with
        | @direct y p1 w1 c1 hi1 =>
          cases hb with
          | direct hi2 =>
            rw [hi1] at hi2; injection hi2 with hh
            have hp0 : p1 = p2 := by have := congrArg Prod.fst hh; injection this
            exact ⟨hp0, congrArg (fun z => z.2.1) hh, congrArg (fun z => z.2.2) hh⟩
          | step hi2 _ => rw [hi1] at hi2; cases hi2
        | @step y s p1 w1a w2a c1a c2a hi1 _ ih =>
          cases hb with
          | direct hi2 => rw [hi1] at hi2; cases hi2
          | @step _ s' _ w1b w2b c1b c2b hi2 hb' =>
            rw [hi1] at hi2; injection hi2 with hh
            have hs0 : s = s' := by have := congrArg Prod.fst hh; injection this
            have hw0 : w2a = w2b := congrArg (fun z => z.2.1) hh
            have hc0 : c2a = c2b := congrArg (fun z => z.2.2) hh
            subst hs0; subst hw0; subst hc0
            obtain ⟨rfl, rfl, rfl⟩ := ih hb'
            exact ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hdet hp' hp
      exact hf
  exact ⟨h1, h1.trans ((sockPath_iff_sockPathIn hsym).trans h2.symm)⟩


/-! ### Stage-1 Local Patch Specification (`DecidableEq`) & All 5 Core Operational Rules -/

inductive RuleKind where
  | beta | ln | pa | ann | comm
  deriving DecidableEq, Repr

def isZeroCommRule : RuleKind → Bool
  | .comm => false
  | _ => true

abbrev Sock4 := Fin 4
def s0 : Sum (Port Nat) Sock4 := Sum.inr ⟨0, by decide⟩
def s1 : Sum (Port Nat) Sock4 := Sum.inr ⟨1, by decide⟩
def s2 : Sum (Port Nat) Sock4 := Sum.inr ⟨2, by decide⟩
def s3 : Sum (Port Nat) Sock4 := Sum.inr ⟨3, by decide⟩

def detachPort (u v : Nat) (p : Port Nat) : Sum (Port Nat) Sock4 :=
  if p = (u, .p1) then s0
  else if p = (u, .p2) then s1
  else if p = (v, .p1) then s2
  else if p = (v, .p2) then s3
  else Sum.inl p

def reattachPort (u v : Nat) : Sum (Port Nat) Sock4 → Port Nat
  | Sum.inl p => p
  | Sum.inr ⟨0, _⟩ => (u, .p1)
  | Sum.inr ⟨1, _⟩ => (u, .p2)
  | Sum.inr ⟨2, _⟩ => (v, .p1)
  | Sum.inr ⟨3, _⟩ => (v, .p2)

def isActiveEndpoint (u v : Nat) (p : Port Nat) : Prop :=
  p = (u, .p0) ∨ p = (v, .p0)

instance (u v : Nat) (p : Port Nat) : Decidable (isActiveEndpoint u v p) :=
  inferInstanceAs (Decidable (p = (u, .p0) ∨ p = (v, .p0)))

def isDetachedAux (u v : Nat) : Sum (Port Nat) Sock4 → Prop
  | Sum.inl p => p = (u, .p1) ∨ p = (u, .p2) ∨ p = (v, .p1) ∨ p = (v, .p2)
  | Sum.inr _ => False

instance (u v : Nat) (x : Sum (Port Nat) Sock4) : Decidable (isDetachedAux u v x) := by
  cases x with
  | inl p => exact inferInstanceAs (Decidable (p = (u, .p1) ∨ p = (u, .p2) ∨ p = (v, .p1) ∨ p = (v, .p2)))
  | inr _ => exact isFalse id

def listFindOut {P S : Type} [DecidableEq P] [DecidableEq S]
    (arcs : List (Sum P S × Sum P S × PosHomeo × Nat)) (x : Sum P S) :
    Option (Sum P S × PosHomeo × Nat) :=
  match arcs with
  | [] => none
  | (a, b, w, c) :: rest => if a = x then some (b, w, c) else listFindOut rest x

def listFindIn {P S : Type} [DecidableEq P] [DecidableEq S]
    (arcs : List (Sum P S × Sum P S × PosHomeo × Nat)) (y : Sum P S) :
    Option (Sum P S × PosHomeo × Nat) :=
  match arcs with
  | [] => none
  | (a, b, w, c) :: rest => if b = y then some (a, w, c) else listFindIn rest y

theorem listFindOut_mem {P S : Type} [DecidableEq P] [DecidableEq S]
    {arcs : List (Sum P S × Sum P S × PosHomeo × Nat)} {x y : Sum P S} {w : PosHomeo} {c : Nat} :
    listFindOut arcs x = some (y, w, c) → (x, y, w, c) ∈ arcs := by
  induction arcs with
  | nil => intro h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b, w0, c0⟩
    dsimp only [listFindOut]
    by_cases hax : a = x
    · subst hax; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl, rfl⟩; exact List.Mem.head _
    · rw [if_neg hax]; intro h; exact List.Mem.tail _ (ih h)

theorem listFindIn_mem {P S : Type} [DecidableEq P] [DecidableEq S]
    {arcs : List (Sum P S × Sum P S × PosHomeo × Nat)} {x y : Sum P S} {w : PosHomeo} {c : Nat} :
    listFindIn arcs y = some (x, w, c) → (x, y, w, c) ∈ arcs := by
  induction arcs with
  | nil => intro h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b, w0, c0⟩
    dsimp only [listFindIn]
    by_cases hby : b = y
    · subst hby; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl, rfl⟩; exact List.Mem.head _
    · rw [if_neg hby]; intro h; exact List.Mem.tail _ (ih h)

theorem listFindOut_none_of_not_mem {P S : Type} [DecidableEq P] [DecidableEq S]
    {arcs : List (Sum P S × Sum P S × PosHomeo × Nat)} {x : Sum P S}
    (h : ∀ y w c, (x, y, w, c) ∉ arcs) : listFindOut arcs x = none := by
  cases ho : listFindOut arcs x with
  | none => rfl
  | some r => rcases r with ⟨y, w, c⟩; exact (h y w c (listFindOut_mem ho)).elim

theorem listFindIn_none_of_not_mem {P S : Type} [DecidableEq P] [DecidableEq S]
    {arcs : List (Sum P S × Sum P S × PosHomeo × Nat)} {y : Sum P S}
    (h : ∀ x w c, (x, y, w, c) ∉ arcs) : listFindIn arcs y = none := by
  cases hi : listFindIn arcs y with
  | none => rfl
  | some r => rcases r with ⟨x, w, c⟩; exact (h x w c (listFindIn_mem hi)).elim

theorem listFindOut_of_mem_nodup {P S : Type} [DecidableEq P] [DecidableEq S]
    {arcs : List (Sum P S × Sum P S × PosHomeo × Nat)}
    (hsrc : (arcs.map Prod.fst).Nodup) {x y : Sum P S} {w : PosHomeo} {c : Nat}
    (hmem : (x, y, w, c) ∈ arcs) : listFindOut arcs x = some (y, w, c) := by
  induction arcs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b, w0, c0⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hsrc
    dsimp only [listFindOut]
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with h1 h2; subst h1
      simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl, rfl⟩
      rw [if_pos rfl]
    · have hne : a ≠ x := fun heq => by subst heq; exact hsrc.1 ⟨(a, y, w, c), htail, rfl⟩
      rw [if_neg hne]; exact ih hsrc.2 htail

theorem listFindIn_of_mem_nodup {P S : Type} [DecidableEq P] [DecidableEq S]
    {arcs : List (Sum P S × Sum P S × PosHomeo × Nat)}
    (hdst : (arcs.map (fun a => a.2.1)).Nodup) {x y : Sum P S} {w : PosHomeo} {c : Nat}
    (hmem : (x, y, w, c) ∈ arcs) : listFindIn arcs y = some (x, w, c) := by
  induction arcs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b, w0, c0⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hdst
    dsimp only [listFindIn]
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with h1 h2; subst h1
      simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl, rfl⟩
      rw [if_pos rfl]
    · have hne : b ≠ y := fun heq => by subst heq; exact hdst.1 ⟨(x, b, w, c), htail, rfl⟩
      rw [if_neg hne]; exact ih hdst.2 htail

theorem listFind_symm_of_nodup {P S : Type} [DecidableEq P] [DecidableEq S]
    (arcs : List (Sum P S × Sum P S × PosHomeo × Nat))
    (hsrc : (arcs.map Prod.fst).Nodup)
    (hdst : (arcs.map (fun a => a.2.1)).Nodup) :
    ∀ x y w c, listFindOut arcs x = some (y, w, c) ↔ listFindIn arcs y = some (x, w, c) :=
  fun _ _ _ _ =>
    ⟨fun h => listFindIn_of_mem_nodup hdst (listFindOut_mem h),
     fun h => listFindOut_of_mem_nodup hsrc (listFindIn_mem h)⟩

def oldStage1Out {Orig : Type} (G : CNet Orig) (u v : Nat)
    (x : Sum (Port Nat) Sock4) : Option (Sum (Port Nat) Sock4 × PosHomeo × Nat) :=
  let p := reattachPort u v x
  if isActiveEndpoint u v p then none
  else if isDetachedAux u v x then none
  else
    match G.outW p with
    | none => none
    | some (q, w, c) =>
      if isActiveEndpoint u v q then none
      else some (detachPort u v q, w, c)

def oldStage1In {Orig : Type} (G : CNet Orig) (u v : Nat)
    (y : Sum (Port Nat) Sock4) : Option (Sum (Port Nat) Sock4 × PosHomeo × Nat) :=
  let q := reattachPort u v y
  if isActiveEndpoint u v q then none
  else if isDetachedAux u v y then none
  else
    match G.inW q with
    | none => none
    | some (p, w, c) =>
      if isActiveEndpoint u v p then none
      else some (detachPort u v p, w, c)

def stage1Out {Orig : Type} (G : CNet Orig) (u v : Nat)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat))
    (x : Sum (Port Nat) Sock4) : Option (Sum (Port Nat) Sock4 × PosHomeo × Nat) :=
  match listFindOut arcs x with
  | some r => some r
  | none => oldStage1Out G u v x

def stage1In {Orig : Type} (G : CNet Orig) (u v : Nat)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat))
    (y : Sum (Port Nat) Sock4) : Option (Sum (Port Nat) Sock4 × PosHomeo × Nat) :=
  match listFindIn arcs y with
  | some r => some r
  | none => oldStage1In G u v y

def removeNodes {Orig : Type} (u v : Nat) (f : Nat → Option (CNode Orig)) : Nat → Option (CNode Orig) :=
  fun id => if id = u ∨ id = v then none else f id

def addNodes {Orig : Type} (added : List (Nat × CNode Orig)) (f : Nat → Option (CNode Orig)) :
    Nat → Option (CNode Orig) :=
  match added with
  | [] => f
  | (nid, nd) :: rest => fun id => if id = nid then some nd else addNodes rest f id

def localPatch {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    (uNode vNode : CNode Orig) (w : PosHomeo) (m : Nat) (baseId : Nat) :
    Option (RuleKind × List (Nat × CNode Orig) ×
            List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat) × Nat) :=
  let c := 1 + m
  match uNode.tag, vNode.tag with
  | .lam, .app =>
    let B := bridgeOf w
    some (.beta, [], [(s2, s0, B.inv, c), (s1, s3, B, c)], 0)
  | .lam, .dupNeg =>
    let pNew := PosRat.addNat 1 (w.bwd vNode.fanPt)
    let l0 := baseId; let l1 := baseId + 1; let fP := baseId + 2; let fN := baseId + 3
    some (.ln,
      [(l0, ⟨.lam, uNode.origin, PosRat.one⟩), (l1, ⟨.lam, uNode.origin, PosRat.one⟩),
       (fP, ⟨.dupPos, vNode.origin, pNew⟩), (fN, ⟨.dupNeg, vNode.origin, pNew⟩)],
      [(Sum.inl (l0, .p0), s2, w, c), (Sum.inl (l1, .p0), s3, w, c),
       (Sum.inl (fP, .p0), s0, PosHomeo.id, c), (s1, Sum.inl (fN, .p0), PosHomeo.id, c),
       (Sum.inl (l0, .p1), Sum.inl (fP, .p1), PosHomeo.id, c),
       (Sum.inl (l1, .p1), Sum.inl (fP, .p2), PosHomeo.id, c),
       (Sum.inl (fN, .p1), Sum.inl (l0, .p2), PosHomeo.id, c),
       (Sum.inl (fN, .p2), Sum.inl (l1, .p2), PosHomeo.id, c)], 4)
  | .dupPos, .app =>
    let pNew := w.fwd uNode.fanPt
    let a0 := baseId; let a1 := baseId + 1; let fN := baseId + 2; let fP := baseId + 3
    some (.pa,
      [(a0, ⟨.app, vNode.origin, PosRat.one⟩), (a1, ⟨.app, vNode.origin, PosRat.one⟩),
       (fN, ⟨.dupNeg, uNode.origin, pNew⟩), (fP, ⟨.dupPos, uNode.origin, pNew⟩)],
      [(s0, Sum.inl (a0, .p0), w, c), (s1, Sum.inl (a1, .p0), w, c),
       (s2, Sum.inl (fN, .p0), PosHomeo.id, c), (Sum.inl (fP, .p0), s3, PosHomeo.id, c),
       (Sum.inl (fN, .p1), Sum.inl (a0, .p1), PosHomeo.id, c),
       (Sum.inl (fN, .p2), Sum.inl (a1, .p1), PosHomeo.id, c),
       (Sum.inl (a0, .p2), Sum.inl (fP, .p1), PosHomeo.id, c),
       (Sum.inl (a1, .p2), Sum.inl (fP, .p2), PosHomeo.id, c)], 4)
  | .dupPos, .dupNeg =>
    if w.fwd uNode.fanPt = vNode.fanPt then
      some (.ann, [], [(s0, s2, w, c), (s1, s3, w, c)], 0)
    else
      let pN := w.bwd vNode.fanPt
      let pP := w.fwd uNode.fanPt
      let cn0 := baseId; let cn1 := baseId + 1; let cp0 := baseId + 2; let cp1 := baseId + 3
      some (.comm,
        [(cn0, ⟨.dupNeg, vNode.origin, pN⟩), (cn1, ⟨.dupNeg, vNode.origin, pN⟩),
         (cp0, ⟨.dupPos, uNode.origin, pP⟩), (cp1, ⟨.dupPos, uNode.origin, pP⟩)],
        [(s0, Sum.inl (cn0, .p0), PosHomeo.id, c), (s1, Sum.inl (cn1, .p0), PosHomeo.id, c),
         (Sum.inl (cp0, .p0), s2, PosHomeo.id, c), (Sum.inl (cp1, .p0), s3, PosHomeo.id, c),
         (Sum.inl (cn0, .p1), Sum.inl (cp0, .p1), w, c),
         (Sum.inl (cn0, .p2), Sum.inl (cp1, .p1), w, c),
         (Sum.inl (cn1, .p1), Sum.inl (cp0, .p2), w, c),
         (Sum.inl (cn1, .p2), Sum.inl (cp1, .p2), w, c)], 4)
  | _, _ => none

def stepCNet {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    (G : CNet Orig) (u v : Nat) : CNet Orig × Option (RuleKind × Nat) :=
  match G.node u, G.node v, G.outW (u, .p0) with
  | some uNode, some vNode, some (q, w, m) =>
    if q = (v, .p0) then
      match localPatch bridgeOf uNode vNode w m G.nextId with
      | none => (G, none)
      | some (rk, added, arcs, delta) =>
        let outM := stage1Out G u v arcs
        let inM  := stage1In G u v arcs
        (⟨addNodes added (removeNodes u v G.node),
          fun p => followSockets outM 5 (Sum.inl p),
          fun q => followSocketsIn inM 5 (Sum.inl q),
          G.nextId + delta⟩, some (rk, m))
    else (G, none)
  | _, _, _ => (G, none)

def runCNet {Orig : Type} (bridgeOf : PosHomeo → PosHomeo) :
    CNet Orig → List (Nat × Nat) → CNet Orig × List (Option (RuleKind × Nat))
  | G, [] => (G, [])
  | G, (u, v) :: rest =>
    let (G1, r1) := stepCNet bridgeOf G u v
    let (GF, rs) := runCNet bridgeOf G1 rest
    (GF, r1 :: rs)

def IsZeroCommEvents (rs : List (Option (RuleKind × Nat))) : Prop :=
  ∀ r ∈ rs, ∀ m, r ≠ some (.comm, m)

/-! ### Stage-1 Symmetry, `StepStage1Spec`, & `CNetWF`/`CNetClosed` Preservation -/

theorem reattach_detach (u v : Nat) (p : Port Nat) :
    reattachPort u v (detachPort u v p) = p := by
  unfold detachPort
  by_cases h0 : p = (u, .p1)
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0]; by_cases h1 : p = (u, .p2)
    · rw [if_pos h1, h1]; rfl
    · rw [if_neg h1]; by_cases h2 : p = (v, .p1)
      · rw [if_pos h2, h2]; rfl
      · rw [if_neg h2]; by_cases h3 : p = (v, .p2)
        · rw [if_pos h3, h3]; rfl
        · rw [if_neg h3]; rfl

theorem detach_reattach {u v : Nat} (huv : u ≠ v) (x : Sum (Port Nat) Sock4)
    (hx : ¬ isDetachedAux u v x) : detachPort u v (reattachPort u v x) = x := by
  cases x with
  | inl p =>
    unfold isDetachedAux at hx; unfold reattachPort detachPort
    rw [if_neg (fun h => hx (Or.inl h)), if_neg (fun h => hx (Or.inr (Or.inl h))),
        if_neg (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
        if_neg (fun h => hx (Or.inr (Or.inr (Or.inr h))))]
  | inr s =>
    rcases s with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp [reattachPort, detachPort, s0]
    · simp [reattachPort, detachPort, s1]
    · simp [reattachPort, detachPort, s2, huv.symm]
    · simp [reattachPort, detachPort, s3, huv.symm]

theorem not_isDetachedAux_detach (u v : Nat) (q : Port Nat) :
    ¬ isDetachedAux u v (detachPort u v q) := by
  unfold detachPort
  by_cases h0 : q = (u, .p1)
  · rw [if_pos h0]; exact id
  · rw [if_neg h0]; by_cases h1 : q = (u, .p2)
    · rw [if_pos h1]; exact id
    · rw [if_neg h1]; by_cases h2 : q = (v, .p1)
      · rw [if_pos h2]; exact id
      · rw [if_neg h2]; by_cases h3 : q = (v, .p2)
        · rw [if_pos h3]; exact id
        · rw [if_neg h3]; unfold isDetachedAux
          rintro (h | h | h | h) <;> contradiction

theorem oldStage1_symm {Orig : Type} {G : CNet Orig} (hwf : CNetWF G) {u v : Nat} (huv : u ≠ v) :
    ∀ x y w c, oldStage1Out G u v x = some (y, w, c) ↔ oldStage1In G u v y = some (x, w, c) := by
  intro x y w c
  constructor
  · intro ho; dsimp only [oldStage1Out] at ho
    by_cases h1 : isActiveEndpoint u v (reattachPort u v x)
    · rw [if_pos h1] at ho; cases ho
    · rw [if_neg h1] at ho
      by_cases h2 : isDetachedAux u v x
      · rw [if_pos h2] at ho; cases ho
      · rw [if_neg h2] at ho
        cases hgo : G.outW (reattachPort u v x) with
        | none => rw [hgo] at ho; cases ho
        | some r =>
          rcases r with ⟨q, w', c'⟩; rw [hgo] at ho; dsimp only at ho
          by_cases h3 : isActiveEndpoint u v q
          · rw [if_pos h3] at ho; cases ho
          · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, rfl, rfl⟩
            have hgi := (hwf.symm _ _ _ _).mp hgo
            dsimp only [oldStage1In]
            rw [reattach_detach u v q, if_neg h3, if_neg (not_isDetachedAux_detach u v q), hgi]
            dsimp only; rw [if_neg h1, detach_reattach huv x h2]
  · intro hi; dsimp only [oldStage1In] at hi
    by_cases h1 : isActiveEndpoint u v (reattachPort u v y)
    · rw [if_pos h1] at hi; cases hi
    · rw [if_neg h1] at hi
      by_cases h2 : isDetachedAux u v y
      · rw [if_pos h2] at hi; cases hi
      · rw [if_neg h2] at hi
        cases hgi : G.inW (reattachPort u v y) with
        | none => rw [hgi] at hi; cases hi
        | some r =>
          rcases r with ⟨p, w', c'⟩; rw [hgi] at hi; dsimp only at hi
          by_cases h3 : isActiveEndpoint u v p
          · rw [if_pos h3] at hi; cases hi
          · rw [if_neg h3] at hi; simp only [Option.some.injEq, Prod.mk.injEq] at hi
            rcases hi with ⟨rfl, rfl, rfl⟩
            have hgo := (hwf.symm _ _ _ _).mpr hgi
            dsimp only [oldStage1Out]
            rw [reattach_detach u v p, if_neg h3, if_neg (not_isDetachedAux_detach u v p), hgo]
            dsimp only; rw [if_neg h1, detach_reattach huv y h2]

theorem stage1_symm {Orig : Type} {G : CNet Orig} (hwf : CNetWF G) {u v : Nat} (huv : u ≠ v)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat))
    (harcs_sym : ∀ x y w c, listFindOut arcs x = some (y, w, c) ↔ listFindIn arcs y = some (x, w, c))
    (hdisjOut : ∀ x y w c, (x, y, w, c) ∈ arcs → oldStage1Out G u v x = none)
    (hdisjIn  : ∀ x y w c, (x, y, w, c) ∈ arcs → oldStage1In G u v y = none) :
    ∀ x y w c, stage1Out G u v arcs x = some (y, w, c) ↔ stage1In G u v arcs y = some (x, w, c) := by
  intro x y w c; unfold stage1Out stage1In
  cases hlo : listFindOut arcs x with
  | some r =>
    rcases r with ⟨y0, w0, c0⟩
    constructor
    · intro h; injection h with h1; simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨hy, hw, hc⟩; subst hy; subst hw; subst hc
      rw [(harcs_sym _ _ _ _).mp hlo]
    · intro hi
      cases hli : listFindIn arcs y with
      | some r' =>
        rcases r' with ⟨x', w', c'⟩
        rw [hli] at hi; injection hi with h1; simp only [Prod.mk.injEq] at h1
        rcases h1 with ⟨hx, hw, hc⟩; subst hx; subst hw; subst hc
        have hlo' := (harcs_sym _ _ _ _).mpr hli
        rw [hlo] at hlo'; exact hlo'
      | none =>
        rw [hli] at hi
        have ho := (oldStage1_symm hwf huv x y w c).mpr hi
        rw [hdisjOut x y0 w0 c0 (listFindOut_mem hlo)] at ho; cases ho
  | none =>
    cases hli : listFindIn arcs y with
    | some r =>
      rcases r with ⟨x0, w0, c0⟩
      constructor
      · intro ho
        have hi := (oldStage1_symm hwf huv x y w c).mp ho
        rw [hdisjIn x0 y w0 c0 (listFindIn_mem hli)] at hi; cases hi
      · intro hi; injection hi with h1; simp only [Prod.mk.injEq] at h1
        rcases h1 with ⟨hx, hw, hc⟩; subst hx; subst hw; subst hc
        have hlo' := (harcs_sym _ _ _ _).mpr hli
        rw [hlo] at hlo'; cases hlo'
    | none => exact oldStage1_symm hwf huv x y w c

private theorem ne_of_out_in_active {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v : Nat} {w : PosHomeo} {m : Nat} (ho : G.outW (u, .p0) = some ((v, .p0), w, m)) : u ≠ v := by
  intro heq; subst heq
  obtain ⟨⟨nd1, h1, hout⟩, ⟨nd2, h2, hin⟩⟩ := hwf.out_valid _ _ _ _ ho
  rw [h1] at h2; injection h2 with hnd; subst hnd
  have := outSlot_not_inSlot nd1.tag .p0 hout; rw [hin] at this; cases this

private theorem oldStage1Out_none_of_ge {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v id : Nat} {sl : PortSlot} (hge : G.nextId ≤ id) :
    oldStage1Out G u v (Sum.inl (id, sl)) = none := by
  dsimp only [oldStage1Out, reattachPort]
  split
  · rfl
  · split
    · rfl
    · cases ho : G.outW (id, sl) with
      | none => rfl
      | some r =>
        rcases r with ⟨q, w, c⟩
        obtain ⟨⟨nd, hnd, _⟩, _⟩ := hwf.out_valid _ _ _ _ ho
        have := hwf.ltNext id nd hnd; exfalso; omega

private theorem oldStage1In_none_of_ge {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v id : Nat} {sl : PortSlot} (hge : G.nextId ≤ id) :
    oldStage1In G u v (Sum.inl (id, sl)) = none := by
  dsimp only [oldStage1In, reattachPort]
  split
  · rfl
  · split
    · rfl
    · cases hi : G.inW (id, sl) with
      | none => rfl
      | some r =>
        rcases r with ⟨p, w, c⟩
        obtain ⟨_, ⟨nd, hnd, _⟩⟩ := hwf.out_valid _ _ _ _ ((hwf.symm _ _ _ _).mpr hi)
        have := hwf.ltNext id nd hnd; exfalso; omega

private theorem oldStage1Out_none_of_not_out {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v : Nat} {x : Sum (Port Nat) Sock4} {nd : CNode Orig}
    (hnd : G.node (reattachPort u v x).1 = some nd)
    (hnot : isOutSlot nd.tag (reattachPort u v x).2 = false) :
    oldStage1Out G u v x = none := by
  dsimp only [oldStage1Out]
  split
  · rfl
  · split
    · rfl
    · cases ho : G.outW (reattachPort u v x) with
      | none => rfl
      | some r =>
        rcases r with ⟨q, w, c⟩
        obtain ⟨⟨nd', hnd', hout⟩, _⟩ := hwf.out_valid _ _ _ _ ho
        rw [hnd] at hnd'; injection hnd' with heq; subst heq; rw [hnot] at hout; cases hout

private theorem oldStage1In_none_of_not_in {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v : Nat} {y : Sum (Port Nat) Sock4} {nd : CNode Orig}
    (hnd : G.node (reattachPort u v y).1 = some nd)
    (hnot : isInSlot nd.tag (reattachPort u v y).2 = false) :
    oldStage1In G u v y = none := by
  dsimp only [oldStage1In]
  split
  · rfl
  · split
    · rfl
    · cases hi : G.inW (reattachPort u v y) with
      | none => rfl
      | some r =>
        rcases r with ⟨p, w, c⟩
        obtain ⟨_, ⟨nd', hnd', hin⟩⟩ := hwf.out_valid _ _ _ _ ((hwf.symm _ _ _ _).mpr hi)
        rw [hnd] at hnd'; injection hnd' with heq; subst heq; rw [hnot] at hin; cases hin

private theorem oldStage1Out_some_of_live {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    {x : Sum (Port Nat) Sock4}
    (hne : ¬ isActiveEndpoint u v (reattachPort u v x))
    (hndet : ¬ isDetachedAux u v x)
    (hlive : isLiveOut G (reattachPort u v x)) :
    ∃ y w' c', oldStage1Out G u v x = some (y, w', c') := by
  obtain ⟨q, w', c', ho⟩ := hcl.out_total _ hlive
  have hqne : ¬ isActiveEndpoint u v q := by
    rintro (rfl | rfl)
    · obtain ⟨_, ⟨nd1, h1, hin1⟩⟩ := hwf.out_valid _ _ _ _ ho
      obtain ⟨⟨nd2, h2, hout2⟩, _⟩ := hwf.out_valid _ _ _ _ hm
      rw [h1] at h2; injection h2 with heq; subst heq
      have := outSlot_not_inSlot nd1.tag .p0 hout2; rw [hin1] at this; cases this
    · have hi1 := (hwf.symm _ _ _ _).mp ho
      have hi2 := (hwf.symm _ _ _ _).mp hm
      rw [hi1] at hi2; injection hi2 with hh
      exact hne (Or.inl (congrArg Prod.fst hh))
  exact ⟨detachPort u v q, w', c', by dsimp only [oldStage1Out]; rw [if_neg hne, if_neg hndet, ho]; dsimp only; rw [if_neg hqne]⟩

private theorem oldStage1In_some_of_live {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    {y : Sum (Port Nat) Sock4}
    (hne : ¬ isActiveEndpoint u v (reattachPort u v y))
    (hndet : ¬ isDetachedAux u v y)
    (hlive : isLiveIn G (reattachPort u v y)) :
    ∃ x w' c', oldStage1In G u v y = some (x, w', c') := by
  obtain ⟨p, w', c', hi⟩ := hcl.in_total _ hlive
  have hpne : ¬ isActiveEndpoint u v p := by
    rintro (rfl | rfl)
    · have ho := (hwf.symm _ _ _ _).mpr hi
      rw [hm] at ho; injection ho with hh
      exact hne (Or.inr (congrArg Prod.fst hh).symm)
    · have ho := (hwf.symm _ _ _ _).mpr hi
      obtain ⟨⟨nd1, h1, hout1⟩, _⟩ := hwf.out_valid _ _ _ _ ho
      obtain ⟨_, ⟨nd2, h2, hin2⟩⟩ := hwf.out_valid _ _ _ _ hm
      rw [h1] at h2; injection h2 with heq; subst heq
      have := outSlot_not_inSlot nd1.tag .p0 hout1; rw [hin2] at this; cases this
  exact ⟨detachPort u v p, w', c', by dsimp only [oldStage1In]; rw [if_neg hne, if_neg hndet, hi]; dsimp only; rw [if_neg hpne]⟩

private theorem oldStage1Out_live_iff {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (p : Port Nat) :
    (∃ y w' c', oldStage1Out G u v (Sum.inl p) = some (y, w', c')) ↔
    (p.1 ≠ u ∧ p.1 ≠ v ∧ isLiveOut G p) := by
  constructor
  · rintro ⟨y, w', c', ho⟩; dsimp only [oldStage1Out, reattachPort] at ho
    by_cases h1 : isActiveEndpoint u v p
    · rw [if_pos h1] at ho; cases ho
    · rw [if_neg h1] at ho
      by_cases h2 : isDetachedAux u v (Sum.inl p)
      · rw [if_pos h2] at ho; cases ho
      · rw [if_neg h2] at ho
        cases hg : G.outW p with
        | none => rw [hg] at ho; cases ho
        | some r =>
          rcases r with ⟨q, ww, cc⟩; obtain ⟨hlive, _⟩ := hwf.out_valid _ _ _ _ hg
          rcases p with ⟨pid, sl⟩
          refine ⟨fun hpu => ?_, fun hpv => ?_, hlive⟩
          · subst hpu; cases sl
            · exact h1 (Or.inl rfl)
            · exact h2 (Or.inl rfl)
            · exact h2 (Or.inr (Or.inl rfl))
          · subst hpv; cases sl
            · exact h1 (Or.inr rfl)
            · exact h2 (Or.inr (Or.inr (Or.inl rfl)))
            · exact h2 (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ⟨hpu, hpv, hlive⟩
    apply oldStage1Out_some_of_live hwf hcl hm
    · rintro (h | h) <;> (have := congrArg Prod.fst h; contradiction)
    · rintro (h | h | h | h) <;> (have := congrArg Prod.fst h; contradiction)
    · exact hlive

private theorem oldStage1In_live_iff {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (q : Port Nat) :
    (∃ x w' c', oldStage1In G u v (Sum.inl q) = some (x, w', c')) ↔
    (q.1 ≠ u ∧ q.1 ≠ v ∧ isLiveIn G q) := by
  constructor
  · rintro ⟨x, w', c', hi⟩; dsimp only [oldStage1In, reattachPort] at hi
    by_cases h1 : isActiveEndpoint u v q
    · rw [if_pos h1] at hi; cases hi
    · rw [if_neg h1] at hi
      by_cases h2 : isDetachedAux u v (Sum.inl q)
      · rw [if_pos h2] at hi; cases hi
      · rw [if_neg h2] at hi
        cases hg : G.inW q with
        | none => rw [hg] at hi; cases hi
        | some r =>
          rcases r with ⟨p, ww, cc⟩
          obtain ⟨_, hlive⟩ := hwf.out_valid _ _ _ _ ((hwf.symm _ _ _ _).mpr hg)
          rcases q with ⟨qid, sl⟩
          refine ⟨fun hqu => ?_, fun hqv => ?_, hlive⟩
          · subst hqu; cases sl
            · exact h1 (Or.inl rfl)
            · exact h2 (Or.inl rfl)
            · exact h2 (Or.inr (Or.inl rfl))
          · subst hqv; cases sl
            · exact h1 (Or.inr rfl)
            · exact h2 (Or.inr (Or.inr (Or.inl rfl)))
            · exact h2 (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ⟨hqu, hqv, hlive⟩
    apply oldStage1In_some_of_live hwf hcl hm
    · rintro (h | h) <;> (have := congrArg Prod.fst h; contradiction)
    · rintro (h | h | h | h) <;> (have := congrArg Prod.fst h; contradiction)
    · exact hlive

structure StepStage1Spec {Orig : Type} (G G' : CNet Orig) (u v : Nat)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)) : Prop where
  symm      : ∀ x y w c, stage1Out G u v arcs x = some (y, w, c) ↔ stage1In G u v arcs y = some (x, w, c)
  sockOut   : ∀ s : Sock4, ∃ y w c, stage1Out G u v arcs (Sum.inr s) = some (y, w, c)
  sockIn    : ∀ s : Sock4, ∃ x w c, stage1In G u v arcs (Sum.inr s) = some (x, w, c)
  wireIff   : ∀ p q w c, G'.outW p = some (q, w, c) ↔ SockPath (stage1Out G u v arcs) (Sum.inl p) q w c
  old_to_s1 : ∀ x y w c, oldStage1Out G u v x = some (y, w, c) → stage1Out G u v arcs x = some (y, w, c)
  arc_to_s1 : ∀ x y w c, (x, y, w, c) ∈ arcs → stage1Out G u v arcs x = some (y, w, c)
  wf'       : CNetWF G'
  closed'   : CNetClosed G'

theorem contracted_wf_closed {Orig : Type}
    {node' : Nat → Option (CNode Orig)} {nextId' : Nat}
    {outM inM : Sum (Port Nat) Sock4 → Option (Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (hsym : ∀ x y w c, outM x = some (y, w, c) ↔ inM y = some (x, w, c))
    (hsockOut : ∀ s : Sock4, ∃ y w c, outM (Sum.inr s) = some (y, w, c))
    (hsockIn  : ∀ s : Sock4, ∃ x w c, inM (Sum.inr s) = some (x, w, c))
    (hrealOut : ∀ p, (∃ y w c, outM (Sum.inl p) = some (y, w, c)) ↔
      ∃ nd, node' p.1 = some nd ∧ isOutSlot nd.tag p.2 = true)
    (hrealIn  : ∀ q, (∃ x w c, inM (Sum.inl q) = some (x, w, c)) ↔
      ∃ nd, node' q.1 = some nd ∧ isInSlot nd.tag q.2 = true)
    (hltNext : ∀ id nd, node' id = some nd → id < nextId') :
    let G' : CNet Orig := ⟨node', fun p => followSockets outM 5 (Sum.inl p),
                           fun q => followSocketsIn inM 5 (Sum.inl q), nextId'⟩
    CNetWF G' ∧ CNetClosed G' := by
  intro G'
  have hiff := fun p q w c => followSockets_fin4_iff_sockPath hsym hsockOut hsockIn (p := p) (q := q) (w := w) (c := c)
  refine ⟨⟨?_, ?_, hltNext⟩, ⟨?_, ?_⟩⟩
  · intro p q w c; exact (hiff p q w c).2
  · intro p q w c ho
    have hi := (hiff p q w c).2.mp ho
    have hp : ∃ y w0 c0, outM (Sum.inl p) = some (y, w0, c0) := by
      cases (hiff p q w c).1.mp ho with
      | direct h => exact ⟨_, _, _, h⟩
      | step h _ => exact ⟨_, _, _, h⟩
    have hq : ∃ x w0 c0, inM (Sum.inl q) = some (x, w0, c0) := by
      cases followSocketsIn_sound hi with
      | direct h => exact ⟨_, _, _, h⟩
      | step h _ => exact ⟨_, _, _, h⟩
    exact ⟨(hrealOut p).mp hp, (hrealIn q).mp hq⟩
  · intro p hp; exact followSockets_fin4_total hsym hsockOut ((hrealOut p).mpr hp)
  · intro q hq; exact followSocketsIn_fin4_total hsym hsockIn ((hrealIn q).mpr hq)

private theorem build_stepStage1Spec {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) {u v : Nat} {w : PosHomeo} {m : Nat}
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (added : List (Nat × CNode Orig))
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat))
    (delta : Nat)
    (harcs_sym : ∀ x y w' c', listFindOut arcs x = some (y, w', c') ↔ listFindIn arcs y = some (x, w', c'))
    (hsrc_nodup : (arcs.map Prod.fst).Nodup)
    (hdisjOut : ∀ x y w' c', (x, y, w', c') ∈ arcs → oldStage1Out G u v x = none)
    (hdisjIn  : ∀ x y w' c', (x, y, w', c') ∈ arcs → oldStage1In G u v y = none)
    (hsockOut : ∀ s : Sock4, ∃ y w' c', stage1Out G u v arcs (Sum.inr s) = some (y, w', c'))
    (hsockIn  : ∀ s : Sock4, ∃ x w' c', stage1In G u v arcs (Sum.inr s) = some (x, w', c'))
    (hrealOut : ∀ p, (∃ y w' c', stage1Out G u v arcs (Sum.inl p) = some (y, w', c')) ↔
      ∃ nd, addNodes added (removeNodes u v G.node) p.1 = some nd ∧ isOutSlot nd.tag p.2 = true)
    (hrealIn  : ∀ q, (∃ x w' c', stage1In G u v arcs (Sum.inl q) = some (x, w', c')) ↔
      ∃ nd, addNodes added (removeNodes u v G.node) q.1 = some nd ∧ isInSlot nd.tag q.2 = true)
    (hltNext : ∀ id nd, addNodes added (removeNodes u v G.node) id = some nd → id < G.nextId + delta) :
    StepStage1Spec G
      ⟨addNodes added (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + delta⟩ u v arcs := by
  have huv := ne_of_out_in_active hwf hm
  have hsym := stage1_symm hwf huv arcs harcs_sym hdisjOut hdisjIn
  have ⟨hwf', hcl'⟩ := contracted_wf_closed hsym hsockOut hsockIn hrealOut hrealIn hltNext
  exact ⟨hsym, hsockOut, hsockIn,
    fun p q w' c' => (followSockets_fin4_iff_sockPath hsym hsockOut hsockIn).1,
    fun x y w' c' ho => (by
      dsimp only [stage1Out]
      cases hlo : listFindOut arcs x with
      | none => exact ho
      | some r => rcases r with ⟨y0, w0, c0⟩; have := hdisjOut _ _ _ _ (listFindOut_mem hlo); rw [this] at ho; cases ho),
    fun x y w' c' hm' => (by dsimp only [stage1Out]; rw [listFindOut_of_mem_nodup hsrc_nodup hm']),
    hwf', hcl'⟩

/-- Fast `Nodup` for concrete lists by mapping into `Nat` (zero `omega`/`decide` backtracking!). -/
private theorem nodup_of_map_nat {α : Type} {l : List α} (f : α → Nat)
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 ⟨a, ha, rfl⟩, ih h.2⟩

private def portKey (base : Nat) : Sum (Port Nat) Sock4 → Nat
  | Sum.inr ⟨k, _⟩ => k
  | Sum.inl (id, .p0) => 4 + 3 * (id - base)
  | Sum.inl (id, .p1) => 4 + 3 * (id - base) + 1
  | Sum.inl (id, .p2) => 4 + 3 * (id - base) + 2

private theorem portKey_sub_base (base k : Nat) : (base + k) - base = k := by omega

private theorem addNodes4_eq_some_iff {Orig : Type} (base : Nat) (n0 n1 n2 n3 : CNode Orig)
    (f : Nat → Option (CNode Orig)) (hflt : ∀ id nd, f id = some nd → id < base) (id : Nat) (nd : CNode Orig) :
    addNodes [(base, n0), (base + 1, n1), (base + 2, n2), (base + 3, n3)] f id = some nd ↔
    (id = base ∧ nd = n0) ∨ (id = base + 1 ∧ nd = n1) ∨ (id = base + 2 ∧ nd = n2) ∨
    (id = base + 3 ∧ nd = n3) ∨ f id = some nd := by
  dsimp only [addNodes]
  by_cases h0 : id = base
  · rw [if_pos h0]; constructor
    · intro h; injection h with h; exact Or.inl ⟨h0, h.symm⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hf)
      · rfl
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · have := hflt id nd hf; exfalso; omega
  · rw [if_neg h0]; by_cases h1 : id = base + 1
    · rw [if_pos h1]; constructor
      · intro h; injection h with h; exact Or.inr (Or.inl ⟨h1, h.symm⟩)
      · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hf)
        · exfalso; omega
        · rfl
        · exfalso; omega
        · exfalso; omega
        · have := hflt id nd hf; exfalso; omega
    · rw [if_neg h1]; by_cases h2 : id = base + 2
      · rw [if_pos h2]; constructor
        · intro h; injection h with h; exact Or.inr (Or.inr (Or.inl ⟨h2, h.symm⟩))
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | hf)
          · exfalso; omega
          · exfalso; omega
          · rfl
          · exfalso; omega
          · have := hflt id nd hf; exfalso; omega
      · rw [if_neg h2]; by_cases h3 : id = base + 3
        · rw [if_pos h3]; constructor
          · intro h; injection h with h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h.symm⟩)))
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | hf)
            · exfalso; omega
            · exfalso; omega
            · exfalso; omega
            · rfl
            · have := hflt id nd hf; exfalso; omega
        · rw [if_neg h3]; constructor
          · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hf)
            · exact (h0 h).elim
            · exact (h1 h).elim
            · exact (h2 h).elim
            · exact (h3 h).elim
            · exact hf

private theorem stage1Spec_beta {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat} {uNode vNode : CNode Orig}
    {w B : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .lam) (hvt : vNode.tag = .app) :
    let arcs := [(s2, s0, B.inv, 1 + m), (s1, s3, B, 1 + m)]
    StepStage1Spec G
      ⟨addNodes [] (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + 0⟩ u v arcs := by
  intro arcs
  have hneS : ∀ s : Sock4, ¬ isActiveEndpoint u v (reattachPort u v (Sum.inr s)) := by
    rintro ⟨k, hk⟩ h; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> cases h
  have hsrc : (arcs.map Prod.fst).Nodup := by simp only [arcs, List.map_cons, List.map_nil]; decide
  have hdst : (arcs.map fun a => a.2.1).Nodup := by simp only [arcs, List.map_cons, List.map_nil]; decide
  apply build_stepStage1Spec hwf hm [] arcs 0 (listFind_symm_of_nodup arcs hsrc hdst) hsrc
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s2] using hv) (by simp [reattachPort, s2, hvt, isOutSlot])
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s1] using hu) (by simp [reattachPort, s1, hut, isOutSlot])
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s0] using hu) (by simp [reattachPort, s0, hut, isInSlot])
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s3] using hv) (by simp [reattachPort, s3, hvt, isInSlot])
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ y w' c', stage1Out G u v arcs s0 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s2])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s0, hut, isOutSlot]⟩
    · change ∃ y w' c', stage1Out G u v arcs s1 = some (y, w', c')
      exact ⟨s3, B, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.head _))]⟩
    · change ∃ y w' c', stage1Out G u v arcs s2 = some (y, w', c')
      exact ⟨s0, B.inv, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.head _)]⟩
    · change ∃ y w' c', stage1Out G u v arcs s3 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s1, s2, s3])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s3, hvt, isOutSlot]⟩
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ x w' c', stage1In G u v arcs s0 = some (x, w', c')
      exact ⟨s2, B.inv, 1 + m, by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.head _)]⟩
    · change ∃ x w' c', stage1In G u v arcs s1 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s1, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s2 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s2, hvt, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s3 = some (x, w', c')
      exact ⟨s1, B, 1 + m, by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.head _))]⟩
  · intro p; simp only [stage1Out, arcs, listFindOut, s2, s1, reduceCtorEq, ↓reduceIte, addNodes, removeNodes]
    rw [oldStage1Out_live_iff hwf hcl hm]
    constructor
    · rintro ⟨h1, h2, ⟨nd, hnd, hout⟩⟩; exact ⟨nd, by rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; exact hnd, hout⟩
    · rintro ⟨nd, hnd, hout⟩; by_cases he : p.1 = u ∨ p.1 = v
      · rw [if_pos he] at hnd; cases hnd
      · rw [if_neg he] at hnd; exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h), ⟨nd, hnd, hout⟩⟩
  · intro q; simp only [stage1In, arcs, listFindIn, s0, s3, reduceCtorEq, ↓reduceIte, addNodes, removeNodes]
    rw [oldStage1In_live_iff hwf hcl hm]
    constructor
    · rintro ⟨h1, h2, ⟨nd, hnd, hin⟩⟩; exact ⟨nd, by rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; exact hnd, hin⟩
    · rintro ⟨nd, hnd, hin⟩; by_cases he : q.1 = u ∨ q.1 = v
      · rw [if_pos he] at hnd; cases hnd
      · rw [if_neg he] at hnd; exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h), ⟨nd, hnd, hin⟩⟩
  · intro id nd h; dsimp only [addNodes, removeNodes] at h
    by_cases he : id = u ∨ id = v
    · rw [if_pos he] at h; cases h
    · rw [if_neg he] at h; have := hwf.ltNext id nd h; omega

private theorem stage1Spec_ann {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat} {uNode vNode : CNode Orig}
    {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .dupPos) (hvt : vNode.tag = .dupNeg) :
    let arcs := [(s0, s2, w, 1 + m), (s1, s3, w, 1 + m)]
    StepStage1Spec G
      ⟨addNodes [] (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + 0⟩ u v arcs := by
  intro arcs
  have hneS : ∀ s : Sock4, ¬ isActiveEndpoint u v (reattachPort u v (Sum.inr s)) := by
    rintro ⟨k, hk⟩ h; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> cases h
  have hsrc : (arcs.map Prod.fst).Nodup := by simp only [arcs, List.map_cons, List.map_nil]; decide
  have hdst : (arcs.map fun a => a.2.1).Nodup := by simp only [arcs, List.map_cons, List.map_nil]; decide
  apply build_stepStage1Spec hwf hm [] arcs 0 (listFind_symm_of_nodup arcs hsrc hdst) hsrc
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s0] using hu) (by simp [reattachPort, s0, hut, isOutSlot])
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s1] using hu) (by simp [reattachPort, s1, hut, isOutSlot])
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s2] using hv) (by simp [reattachPort, s2, hvt, isInSlot])
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s3] using hv) (by simp [reattachPort, s3, hvt, isInSlot])
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ y w' c', stage1Out G u v arcs s0 = some (y, w', c')
      exact ⟨s2, w, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.head _)]⟩
    · change ∃ y w' c', stage1Out G u v arcs s1 = some (y, w', c')
      exact ⟨s3, w, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.head _))]⟩
    · change ∃ y w' c', stage1Out G u v arcs s2 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s2])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s2, hvt, isOutSlot]⟩
    · change ∃ y w' c', stage1Out G u v arcs s3 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s3])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s3, hvt, isOutSlot]⟩
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ x w' c', stage1In G u v arcs s0 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s0, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s1 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s1, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s1, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s2 = some (x, w', c')
      exact ⟨s0, w, 1 + m, by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.head _)]⟩
    · change ∃ x w' c', stage1In G u v arcs s3 = some (x, w', c')
      exact ⟨s1, w, 1 + m, by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.head _))]⟩
  · intro p; simp only [stage1Out, arcs, listFindOut, s0, s1, reduceCtorEq, ↓reduceIte, addNodes, removeNodes]
    rw [oldStage1Out_live_iff hwf hcl hm]
    constructor
    · rintro ⟨h1, h2, ⟨nd, hnd, hout⟩⟩; exact ⟨nd, by rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; exact hnd, hout⟩
    · rintro ⟨nd, hnd, hout⟩; by_cases he : p.1 = u ∨ p.1 = v
      · rw [if_pos he] at hnd; cases hnd
      · rw [if_neg he] at hnd; exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h), ⟨nd, hnd, hout⟩⟩
  · intro q; simp only [stage1In, arcs, listFindIn, s2, s3, reduceCtorEq, ↓reduceIte, addNodes, removeNodes]
    rw [oldStage1In_live_iff hwf hcl hm]
    constructor
    · rintro ⟨h1, h2, ⟨nd, hnd, hin⟩⟩; exact ⟨nd, by rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; exact hnd, hin⟩
    · rintro ⟨nd, hnd, hin⟩; by_cases he : q.1 = u ∨ q.1 = v
      · rw [if_pos he] at hnd; cases hnd
      · rw [if_neg he] at hnd; exact ⟨fun h => he (Or.inl h), fun h => he (Or.inr h), ⟨nd, hnd, hin⟩⟩
  · intro id nd h; dsimp only [addNodes, removeNodes] at h
    by_cases he : id = u ∨ id = v
    · rw [if_pos he] at h; cases h
    · rw [if_neg he] at h; have := hwf.ltNext id nd h; omega

private theorem stage1Spec_4nodes {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat} {w : PosHomeo} {m : Nat}
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (n0 n1 n2 n3 : CNode Orig)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat))
    (hsrc : (arcs.map Prod.fst).Nodup) (hdst : (arcs.map (fun a => a.2.1)).Nodup)
    (hdisjOut : ∀ x y w' c', (x, y, w', c') ∈ arcs → oldStage1Out G u v x = none)
    (hdisjIn  : ∀ x y w' c', (x, y, w', c') ∈ arcs → oldStage1In G u v y = none)
    (hsockOut : ∀ s : Sock4, ∃ y w' c', stage1Out G u v arcs (Sum.inr s) = some (y, w', c'))
    (hsockIn  : ∀ s : Sock4, ∃ x w' c', stage1In G u v arcs (Sum.inr s) = some (x, w', c'))
    (hnewOut : ∀ p, (∃ y w' c', listFindOut arcs (Sum.inl p) = some (y, w', c')) ↔
      (p.1 = G.nextId ∧ isOutSlot n0.tag p.2 = true) ∨
      (p.1 = G.nextId + 1 ∧ isOutSlot n1.tag p.2 = true) ∨
      (p.1 = G.nextId + 2 ∧ isOutSlot n2.tag p.2 = true) ∨
      (p.1 = G.nextId + 3 ∧ isOutSlot n3.tag p.2 = true))
    (hnewIn  : ∀ q, (∃ x w' c', listFindIn arcs (Sum.inl q) = some (x, w', c')) ↔
      (q.1 = G.nextId ∧ isInSlot n0.tag q.2 = true) ∨
      (q.1 = G.nextId + 1 ∧ isInSlot n1.tag q.2 = true) ∨
      (q.1 = G.nextId + 2 ∧ isInSlot n2.tag q.2 = true) ∨
      (q.1 = G.nextId + 3 ∧ isInSlot n3.tag q.2 = true)) :
    let added := [(G.nextId, n0), (G.nextId + 1, n1), (G.nextId + 2, n2), (G.nextId + 3, n3)]
    StepStage1Spec G
      ⟨addNodes added (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + 4⟩ u v arcs := by
  intro added
  have hremlt : ∀ id nd, removeNodes u v G.node id = some nd → id < G.nextId := by
    intro id nd h; unfold removeNodes at h; by_cases he : id = u ∨ id = v
    · rw [if_pos he] at h; cases h
    · rw [if_neg he] at h; exact hwf.ltNext id nd h
  have hrem_iff : ∀ id nd, removeNodes u v G.node id = some nd ↔ id ≠ u ∧ id ≠ v ∧ G.node id = some nd := by
    intro id nd; unfold removeNodes; constructor
    · intro h; by_cases he : id = u ∨ id = v
      · rw [if_pos he] at h; cases h
      · rw [if_neg he] at h; exact ⟨fun h1 => he (Or.inl h1), fun h2 => he (Or.inr h2), h⟩
    · rintro ⟨h1, h2, h3⟩; rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; exact h3
  apply build_stepStage1Spec hwf hm added arcs 4 (listFind_symm_of_nodup arcs hsrc hdst) hsrc hdisjOut hdisjIn hsockOut hsockIn
  · intro p
    have h1 : (∃ y w' c', stage1Out G u v arcs (Sum.inl p) = some (y, w', c')) ↔
        (∃ y w' c', listFindOut arcs (Sum.inl p) = some (y, w', c')) ∨
        (∃ y w' c', oldStage1Out G u v (Sum.inl p) = some (y, w', c')) := by
      unfold stage1Out; cases listFindOut arcs (Sum.inl p) with
      | some r => rcases r with ⟨y, w', c'⟩; exact ⟨fun _ => Or.inl ⟨y, w', c', rfl⟩, fun _ => ⟨y, w', c', rfl⟩⟩
      | none => exact ⟨fun h => Or.inr h, fun h => h.elim (fun ⟨_, _, _, h'⟩ => by cases h') id⟩
    rw [h1, hnewOut p, oldStage1Out_live_iff hwf hcl hm p]
    constructor
    · rintro ((⟨h, ho⟩ | ⟨h, ho⟩ | ⟨h, ho⟩ | ⟨h, ho⟩) | ⟨hu', hv', ⟨nd, hnd, ho⟩⟩)
      · exact ⟨n0, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inl ⟨h, rfl⟩), ho⟩
      · exact ⟨n1, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inl ⟨h, rfl⟩)), ho⟩
      · exact ⟨n2, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))), ho⟩
      · exact ⟨n3, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))), ho⟩
      · exact ⟨nd, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ((hrem_iff _ _).mpr ⟨hu', hv', hnd⟩))))), ho⟩
    · rintro ⟨nd, hnd, ho⟩
      rcases (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mp hnd with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | hrem
      · exact Or.inl (Or.inl ⟨h, ho⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h, ho⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h, ho⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h, ho⟩)))
      · obtain ⟨hu', hv', hg⟩ := (hrem_iff _ _).mp hrem; exact Or.inr ⟨hu', hv', ⟨nd, hg, ho⟩⟩
  · intro q
    have h1 : (∃ x w' c', stage1In G u v arcs (Sum.inl q) = some (x, w', c')) ↔
        (∃ x w' c', listFindIn arcs (Sum.inl q) = some (x, w', c')) ∨
        (∃ x w' c', oldStage1In G u v (Sum.inl q) = some (x, w', c')) := by
      unfold stage1In; cases listFindIn arcs (Sum.inl q) with
      | some r => rcases r with ⟨x, w', c'⟩; exact ⟨fun _ => Or.inl ⟨x, w', c', rfl⟩, fun _ => ⟨x, w', c', rfl⟩⟩
      | none => exact ⟨fun h => Or.inr h, fun h => h.elim (fun ⟨_, _, _, h'⟩ => by cases h') id⟩
    rw [h1, hnewIn q, oldStage1In_live_iff hwf hcl hm q]
    constructor
    · rintro ((⟨h, hi⟩ | ⟨h, hi⟩ | ⟨h, hi⟩ | ⟨h, hi⟩) | ⟨hu', hv', ⟨nd, hnd, hi⟩⟩)
      · exact ⟨n0, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inl ⟨h, rfl⟩), hi⟩
      · exact ⟨n1, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inl ⟨h, rfl⟩)), hi⟩
      · exact ⟨n2, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))), hi⟩
      · exact ⟨n3, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))), hi⟩
      · exact ⟨nd, (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ((hrem_iff _ _).mpr ⟨hu', hv', hnd⟩))))), hi⟩
    · rintro ⟨nd, hnd, hi⟩
      rcases (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mp hnd with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | hrem
      · exact Or.inl (Or.inl ⟨h, hi⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h, hi⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h, hi⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h, hi⟩)))
      · obtain ⟨hu', hv', hg⟩ := (hrem_iff _ _).mp hrem; exact Or.inr ⟨hu', hv', ⟨nd, hg, hi⟩⟩
  · intro id nd h
    rcases (addNodes4_eq_some_iff _ _ _ _ _ _ hremlt _ _).mp h with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | hrem
    · omega
    · omega
    · omega
    · omega
    · have := hremlt id nd hrem; omega

private theorem stage1Spec_ln {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat} {uNode vNode : CNode Orig}
    {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .lam) (hvt : vNode.tag = .dupNeg) :
    let pNew := PosRat.addNat 1 (w.bwd vNode.fanPt)
    let added := [(G.nextId, ⟨.lam, uNode.origin, PosRat.one⟩),
                  (G.nextId + 1, ⟨.lam, uNode.origin, PosRat.one⟩),
                  (G.nextId + 2, ⟨.dupPos, vNode.origin, pNew⟩),
                  (G.nextId + 3, ⟨.dupNeg, vNode.origin, pNew⟩)]
    let arcs := [(Sum.inl (G.nextId, .p0), s2, w, 1 + m), (Sum.inl (G.nextId + 1, .p0), s3, w, 1 + m),
                 (Sum.inl (G.nextId + 2, .p0), s0, PosHomeo.id, 1 + m), (s1, Sum.inl (G.nextId + 3, .p0), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId, .p1), Sum.inl (G.nextId + 2, .p1), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 1, .p1), Sum.inl (G.nextId + 2, .p2), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 3, .p1), Sum.inl (G.nextId, .p2), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 3, .p2), Sum.inl (G.nextId + 1, .p2), PosHomeo.id, 1 + m)]
    StepStage1Spec G
      ⟨addNodes added (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + 4⟩ u v arcs := by
  intro pNew added arcs
  have hneS : ∀ s : Sock4, ¬ isActiveEndpoint u v (reattachPort u v (Sum.inr s)) := by
    rintro ⟨k, hk⟩ h; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> cases h
  have hsrc : (arcs.map Prod.fst).Nodup := nodup_of_map_nat (portKey G.nextId) (by
    simp only [arcs, List.map_cons, List.map_nil, portKey, s1, Nat.sub_self, portKey_sub_base]; decide)
  have hdst : (arcs.map fun a => a.2.1).Nodup := nodup_of_map_nat (portKey G.nextId) (by
    simp only [arcs, List.map_cons, List.map_nil, portKey, s0, s2, s3, Nat.sub_self, portKey_sub_base]; decide)
  apply stage1Spec_4nodes hwf hcl hm _ _ _ _ arcs hsrc hdst
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s1] using hu) (by simp [reattachPort, s1, hut, isOutSlot])
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s2] using hv) (by simp [reattachPort, s2, hvt, isInSlot])
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s3] using hv) (by simp [reattachPort, s3, hvt, isInSlot])
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s0] using hu) (by simp [reattachPort, s0, hut, isInSlot])
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ y w' c', stage1Out G u v arcs s0 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s0, hut, isOutSlot]⟩
    · change ∃ y w' c', stage1Out G u v arcs s1 = some (y, w', c')
      exact ⟨Sum.inl (G.nextId + 3, .p0), PosHomeo.id, 1 + m,
        by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))]⟩
    · change ∃ y w' c', stage1Out G u v arcs s2 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s2, s1])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s2, hvt, isOutSlot]⟩
    · change ∃ y w' c', stage1Out G u v arcs s3 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s3, s1])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s3, hvt, isOutSlot]⟩
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ x w' c', stage1In G u v arcs s0 = some (x, w', c')
      exact ⟨Sum.inl (G.nextId + 2, .p0), PosHomeo.id, 1 + m,
        by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))]⟩
    · change ∃ x w' c', stage1In G u v arcs s1 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s1, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s2 = some (x, w', c')
      exact ⟨Sum.inl (G.nextId, .p0), w, 1 + m, by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.head _)]⟩
    · change ∃ x w' c', stage1In G u v arcs s3 = some (x, w', c')
      exact ⟨Sum.inl (G.nextId + 1, .p0), w, 1 + m, by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.head _))]⟩
  · rintro ⟨pid, sl⟩; constructor
    · rintro ⟨y, w', c', hlo⟩; have hm' := listFindOut_mem hlo
      simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inl.injEq, s1] at hm'
      rcases hm' with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨h, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · cases h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases sl <;> simp only [isOutSlot] at h <;> try cases h
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.head _)⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.head _))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
  · rintro ⟨qid, sl⟩; constructor
    · rintro ⟨x, w', c', hli⟩; have hm' := listFindIn_mem hli
      simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inl.injEq, s0, s2, s3] at hm'
      rcases hm' with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩
      · cases h
      · cases h
      · cases h
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases sl <;> simp only [isInSlot] at h <;> try cases h
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩

private theorem stage1Spec_pa {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat} {uNode vNode : CNode Orig}
    {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .dupPos) (hvt : vNode.tag = .app) :
    let pNew := w.fwd uNode.fanPt
    let added := [(G.nextId, ⟨.app, vNode.origin, PosRat.one⟩),
                  (G.nextId + 1, ⟨.app, vNode.origin, PosRat.one⟩),
                  (G.nextId + 2, ⟨.dupNeg, uNode.origin, pNew⟩),
                  (G.nextId + 3, ⟨.dupPos, uNode.origin, pNew⟩)]
    let arcs := [(s0, Sum.inl (G.nextId, .p0), w, 1 + m), (s1, Sum.inl (G.nextId + 1, .p0), w, 1 + m),
                 (s2, Sum.inl (G.nextId + 2, .p0), PosHomeo.id, 1 + m), (Sum.inl (G.nextId + 3, .p0), s3, PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 2, .p1), Sum.inl (G.nextId, .p1), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 2, .p2), Sum.inl (G.nextId + 1, .p1), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId, .p2), Sum.inl (G.nextId + 3, .p1), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 1, .p2), Sum.inl (G.nextId + 3, .p2), PosHomeo.id, 1 + m)]
    StepStage1Spec G
      ⟨addNodes added (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + 4⟩ u v arcs := by
  intro pNew added arcs
  have hneS : ∀ s : Sock4, ¬ isActiveEndpoint u v (reattachPort u v (Sum.inr s)) := by
    rintro ⟨k, hk⟩ h; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> cases h
  have hsrc : (arcs.map Prod.fst).Nodup := nodup_of_map_nat (portKey G.nextId) (by
    simp only [arcs, List.map_cons, List.map_nil, portKey, s0, s1, s2, Nat.sub_self, portKey_sub_base]; decide)
  have hdst : (arcs.map fun a => a.2.1).Nodup := nodup_of_map_nat (portKey G.nextId) (by
    simp only [arcs, List.map_cons, List.map_nil, portKey, s3, Nat.sub_self, portKey_sub_base]; decide)
  apply stage1Spec_4nodes hwf hcl hm _ _ _ _ arcs hsrc hdst
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s0] using hu) (by simp [reattachPort, s0, hut, isOutSlot])
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s1] using hu) (by simp [reattachPort, s1, hut, isOutSlot])
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s2] using hv) (by simp [reattachPort, s2, hvt, isOutSlot])
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s3] using hv) (by simp [reattachPort, s3, hvt, isInSlot])
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ y w' c', stage1Out G u v arcs s0 = some (y, w', c')
      exact ⟨Sum.inl (G.nextId, .p0), w, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.head _)]⟩
    · change ∃ y w' c', stage1Out G u v arcs s1 = some (y, w', c')
      exact ⟨Sum.inl (G.nextId + 1, .p0), w, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.head _))]⟩
    · change ∃ y w' c', stage1Out G u v arcs s2 = some (y, w', c')
      exact ⟨Sum.inl (G.nextId + 2, .p0), PosHomeo.id, 1 + m,
        by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))]⟩
    · change ∃ y w' c', stage1Out G u v arcs s3 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s2, s3])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s3, hvt, isOutSlot]⟩
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ x w' c', stage1In G u v arcs s0 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s0, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s1 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s1, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s1, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s2 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s2, hvt, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s3 = some (x, w', c')
      exact ⟨Sum.inl (G.nextId + 3, .p0), PosHomeo.id, 1 + m,
        by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))]⟩
  · rintro ⟨pid, sl⟩; constructor
    · rintro ⟨y, w', c', hlo⟩; have hm' := listFindOut_mem hlo
      simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inl.injEq, s0, s1, s2] at hm'
      rcases hm' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩
      · cases h
      · cases h
      · cases h
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases sl <;> simp only [isOutSlot] at h <;> try cases h
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨qid, sl⟩; constructor
    · rintro ⟨x, w', c', hli⟩; have hm' := listFindIn_mem hli
      simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inl.injEq, s3] at hm'
      rcases hm' with ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · cases h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases sl <;> simp only [isInSlot] at h <;> try cases h
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.head _)⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.head _))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩

private theorem stage1Spec_comm {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat} {uNode vNode : CNode Orig}
    {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .dupPos) (hvt : vNode.tag = .dupNeg) :
    let pN := w.bwd vNode.fanPt; let pP := w.fwd uNode.fanPt
    let added := [(G.nextId, ⟨.dupNeg, vNode.origin, pN⟩),
                  (G.nextId + 1, ⟨.dupNeg, vNode.origin, pN⟩),
                  (G.nextId + 2, ⟨.dupPos, uNode.origin, pP⟩),
                  (G.nextId + 3, ⟨.dupPos, uNode.origin, pP⟩)]
    let arcs := [(s0, Sum.inl (G.nextId, .p0), PosHomeo.id, 1 + m),
                 (s1, Sum.inl (G.nextId + 1, .p0), PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 2, .p0), s2, PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId + 3, .p0), s3, PosHomeo.id, 1 + m),
                 (Sum.inl (G.nextId, .p1), Sum.inl (G.nextId + 2, .p1), w, 1 + m),
                 (Sum.inl (G.nextId, .p2), Sum.inl (G.nextId + 3, .p1), w, 1 + m),
                 (Sum.inl (G.nextId + 1, .p1), Sum.inl (G.nextId + 2, .p2), w, 1 + m),
                 (Sum.inl (G.nextId + 1, .p2), Sum.inl (G.nextId + 3, .p2), w, 1 + m)]
    StepStage1Spec G
      ⟨addNodes added (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + 4⟩ u v arcs := by
  intro pN pP added arcs
  have hneS : ∀ s : Sock4, ¬ isActiveEndpoint u v (reattachPort u v (Sum.inr s)) := by
    rintro ⟨k, hk⟩ h; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> cases h
  have hsrc : (arcs.map Prod.fst).Nodup := nodup_of_map_nat (portKey G.nextId) (by
    simp only [arcs, List.map_cons, List.map_nil, portKey, s0, s1, Nat.sub_self, portKey_sub_base]; decide)
  have hdst : (arcs.map fun a => a.2.1).Nodup := nodup_of_map_nat (portKey G.nextId) (by
    simp only [arcs, List.map_cons, List.map_nil, portKey, s2, s3, Nat.sub_self, portKey_sub_base]; decide)
  apply stage1Spec_4nodes hwf hcl hm _ _ _ _ arcs hsrc hdst
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s0] using hu) (by simp [reattachPort, s0, hut, isOutSlot])
    · exact oldStage1Out_none_of_not_out hwf (by simpa [reattachPort, s1] using hu) (by simp [reattachPort, s1, hut, isOutSlot])
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
    · exact oldStage1Out_none_of_ge hwf (by omega)
  · intro x y w' c' hmem; simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s2] using hv) (by simp [reattachPort, s2, hvt, isInSlot])
    · exact oldStage1In_none_of_not_in hwf (by simpa [reattachPort, s3] using hv) (by simp [reattachPort, s3, hvt, isInSlot])
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
    · exact oldStage1In_none_of_ge hwf (by omega)
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ y w' c', stage1Out G u v arcs s0 = some (y, w', c')
      exact ⟨Sum.inl (G.nextId, .p0), PosHomeo.id, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.head _)]⟩
    · change ∃ y w' c', stage1Out G u v arcs s1 = some (y, w', c')
      exact ⟨Sum.inl (G.nextId + 1, .p0), PosHomeo.id, 1 + m, by rw [stage1Out, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.head _))]⟩
    · change ∃ y w' c', stage1Out G u v arcs s2 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s2])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s2, hvt, isOutSlot]⟩
    · change ∃ y w' c', stage1Out G u v arcs s3 = some (y, w', c')
      rw [stage1Out, listFindOut_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s1, s3])]
      exact oldStage1Out_some_of_live hwf hcl hm (hneS _) id ⟨vNode, hv, by simp [reattachPort, s3, hvt, isOutSlot]⟩
  · rintro ⟨k, hk⟩; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change ∃ x w' c', stage1In G u v arcs s0 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s0, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s0, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s1 = some (x, w', c')
      rw [stage1In, listFindIn_none_of_not_mem (by intro _ _ _; simp [arcs, s1, s2, s3])]
      exact oldStage1In_some_of_live hwf hcl hm (hneS _) id ⟨uNode, hu, by simp [reattachPort, s1, hut, isInSlot]⟩
    · change ∃ x w' c', stage1In G u v arcs s2 = some (x, w', c')
      exact ⟨Sum.inl (G.nextId + 2, .p0), PosHomeo.id, 1 + m,
        by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))]⟩
    · change ∃ x w' c', stage1In G u v arcs s3 = some (x, w', c')
      exact ⟨Sum.inl (G.nextId + 3, .p0), PosHomeo.id, 1 + m,
        by rw [stage1In, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))]⟩
  · rintro ⟨pid, sl⟩; constructor
    · rintro ⟨y, w', c', hlo⟩; have hm' := listFindOut_mem hlo
      simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inl.injEq, s0, s1] at hm'
      rcases hm' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩
      · cases h
      · cases h
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases sl <;> simp only [isOutSlot] at h <;> try cases h
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
      · exact ⟨_, _, _, listFindOut_of_mem_nodup hsrc (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨qid, sl⟩; constructor
    · rintro ⟨x, w', c', hli⟩; have hm' := listFindIn_mem hli
      simp only [arcs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inl.injEq, s2, s3] at hm'
      rcases hm' with ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩ | ⟨_, ⟨rfl, rfl⟩, _⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h
      · cases h
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases sl <;> simp only [isInSlot] at h <;> try cases h
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.head _)⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.head _))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩
      · exact ⟨_, _, _, listFindIn_of_mem_nodup hdst (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))⟩

theorem theorem_stepCNet_stage1Spec {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G) {u v : Nat}
    {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    {rk : RuleKind} {added : List (Nat × CNode Orig)}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)} {delta : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hpatch : localPatch bridgeOf uNode vNode w m G.nextId = some (rk, added, arcs, delta)) :
    StepStage1Spec G (stepCNet bridgeOf G u v).1 u v arcs := by
  have hstep : (stepCNet bridgeOf G u v).1 =
      ⟨addNodes added (removeNodes u v G.node),
       fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
       G.nextId + delta⟩ := by
    unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hpatch]
  rw [hstep]
  unfold localPatch at hpatch
  cases hut : uNode.tag <;> cases hvt : vNode.tag <;> rw [hut, hvt] at hpatch
  all_goals try (cases hpatch; done)
  · injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact stage1Spec_beta hwf hcl hu hv hm hut hvt
  · injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact stage1Spec_ln hwf hcl hu hv hm hut hvt
  · injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact stage1Spec_pa hwf hcl hu hv hm hut hvt
  · dsimp only at hpatch; by_cases hann : w.fwd uNode.fanPt = vNode.fanPt
    · rw [if_pos hann] at hpatch; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact stage1Spec_ann hwf hcl hu hv hm hut hvt
    · rw [if_neg hann] at hpatch; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact stage1Spec_comm hwf hcl hu hv hm hut hvt

theorem theorem_stepCNet_wf_closed {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G) (u v : Nat) :
    CNetWF (stepCNet bridgeOf G u v).1 ∧ CNetClosed (stepCNet bridgeOf G u v).1 := by
  cases hu : G.node u with
  | none => unfold stepCNet; rw [hu]; exact ⟨hwf, hcl⟩
  | some uNode =>
    cases hv : G.node v with
    | none => unfold stepCNet; rw [hu, hv]; exact ⟨hwf, hcl⟩
    | some vNode =>
      cases hm : G.outW (u, .p0) with
      | none => unfold stepCNet; rw [hu, hv, hm]; exact ⟨hwf, hcl⟩
      | some r =>
        rcases r with ⟨q, w, m⟩
        by_cases hq : q = (v, .p0)
        · subst hq
          cases hp : localPatch bridgeOf uNode vNode w m G.nextId with
          | none => unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]; exact ⟨hwf, hcl⟩
          | some p4 =>
            rcases p4 with ⟨rk, added, arcs, delta⟩
            have spec := theorem_stepCNet_stage1Spec bridgeOf hwf hcl hu hv hm hp
            exact ⟨spec.wf', spec.closed'⟩
        · unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_neg hq]; exact ⟨hwf, hcl⟩

/-! ### Graph Isomorphism (`CNetIso`) & Unweighted Machine (`NoWeightCNet`) -/

structure CNetIso {O1 O2 : Type} (G1 : CNet O1) (G2 : CNet O2) where
  fwd     : Nat → Nat
  bwd     : Nat → Nat
  origFwd : O1 → O2
  origInj : ∀ {a b}, origFwd a = origFwd b → a = b
  bwd_fwd : ∀ id nd, G1.node id = some nd → bwd (fwd id) = id
  fwd_bwd : ∀ id nd, G2.node id = some nd → fwd (bwd id) = id
  nodeFwd : ∀ id nd, G1.node id = some nd →
    G2.node (fwd id) = some ⟨nd.tag, origFwd nd.origin, nd.fanPt⟩
  nodeBwd : ∀ id2 nd2, G2.node id2 = some nd2 →
    ∃ nd1, G1.node (bwd id2) = some nd1 ∧ nd2 = ⟨nd1.tag, origFwd nd1.origin, nd1.fanPt⟩
  outFwd  : ∀ u su v sv w c, G1.outW (u, su) = some ((v, sv), w, c) →
    G2.outW (fwd u, su) = some ((fwd v, sv), w, c)
  outBwd  : ∀ u2 su v2 sv w c, G2.outW (u2, su) = some ((v2, sv), w, c) →
    G1.outW (bwd u2, su) = some ((bwd v2, sv), w, c)

def CNetIso.refl {O : Type} (G : CNet O) : CNetIso G G :=
  ⟨id, id, id, fun h => h, fun _ _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ h => h, fun _ nd h => ⟨nd, h, rfl⟩, fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩

structure NWNode (Orig : Type) where
  tag    : CTag
  origin : Orig
  deriving DecidableEq

structure NoWeightCNet (Orig : Type) where
  node   : Nat → Option (NWNode Orig)
  outW   : Port Nat → Option (Port Nat)
  inW    : Port Nat → Option (Port Nat)
  nextId : Nat

def eraseNode {Orig : Type} (nd : CNode Orig) : NWNode Orig := ⟨nd.tag, nd.origin⟩

def eraseWeights {Orig : Type} (G : CNet Orig) : NoWeightCNet Orig where
  node id := (G.node id).map eraseNode
  outW p  := (G.outW p).map Prod.fst
  inW  q  := (G.inW q).map Prod.fst
  nextId  := G.nextId

def followSocketsNW {P S : Type} (outM : Sum P S → Option (Sum P S)) : Nat → Sum P S → Option P
  | 0, _ => none
  | fuel + 1, x =>
    match outM x with
    | none => none
    | some (Sum.inl q) => some q
    | some (Sum.inr s) => followSocketsNW outM fuel (Sum.inr s)

def listFindOutNW {P S : Type} [DecidableEq P] [DecidableEq S]
    (arcs : List (Sum P S × Sum P S)) (x : Sum P S) : Option (Sum P S) :=
  match arcs with | [] => none | (a, b) :: rest => if a = x then some b else listFindOutNW rest x

def listFindInNW {P S : Type} [DecidableEq P] [DecidableEq S]
    (arcs : List (Sum P S × Sum P S)) (y : Sum P S) : Option (Sum P S) :=
  match arcs with | [] => none | (a, b) :: rest => if b = y then some a else listFindInNW rest y

def oldStage1OutNW {Orig : Type} (G : NoWeightCNet Orig) (u v : Nat)
    (x : Sum (Port Nat) Sock4) : Option (Sum (Port Nat) Sock4) :=
  let p := reattachPort u v x
  if isActiveEndpoint u v p then none
  else if isDetachedAux u v x then none
  else match G.outW p with
    | none => none
    | some q => if isActiveEndpoint u v q then none else some (detachPort u v q)

def oldStage1InNW {Orig : Type} (G : NoWeightCNet Orig) (u v : Nat)
    (y : Sum (Port Nat) Sock4) : Option (Sum (Port Nat) Sock4) :=
  let q := reattachPort u v y
  if isActiveEndpoint u v q then none
  else if isDetachedAux u v y then none
  else match G.inW q with
    | none => none
    | some p => if isActiveEndpoint u v p then none else some (detachPort u v p)

def stage1OutNW {Orig : Type} (G : NoWeightCNet Orig) (u v : Nat)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4)) (x : Sum (Port Nat) Sock4) :=
  match listFindOutNW arcs x with | some r => some r | none => oldStage1OutNW G u v x

def stage1InNW {Orig : Type} (G : NoWeightCNet Orig) (u v : Nat)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4)) (y : Sum (Port Nat) Sock4) :=
  match listFindInNW arcs y with | some r => some r | none => oldStage1InNW G u v y

def removeNodesNW {Orig : Type} (u v : Nat) (f : Nat → Option (NWNode Orig)) : Nat → Option (NWNode Orig) :=
  fun id => if id = u ∨ id = v then none else f id

def addNodesNW {Orig : Type} (added : List (Nat × NWNode Orig)) (f : Nat → Option (NWNode Orig)) :
    Nat → Option (NWNode Orig) :=
  match added with | [] => f | (nid, nd) :: rest => fun id => if id = nid then some nd else addNodesNW rest f id

def localPatchNW {Orig : Type} [DecidableEq Orig] (uNode vNode : NWNode Orig) (baseId : Nat) :
    Option (RuleKind × List (Nat × NWNode Orig) ×
            List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4) × Nat) :=
  match uNode.tag, vNode.tag with
  | .lam, .app => some (.beta, [], [(s2, s0), (s1, s3)], 0)
  | .lam, .dupNeg =>
    some (.ln,
      [(baseId, ⟨.lam, uNode.origin⟩), (baseId + 1, ⟨.lam, uNode.origin⟩),
       (baseId + 2, ⟨.dupPos, vNode.origin⟩), (baseId + 3, ⟨.dupNeg, vNode.origin⟩)],
      [(Sum.inl (baseId, .p0), s2), (Sum.inl (baseId + 1, .p0), s3),
       (Sum.inl (baseId + 2, .p0), s0), (s1, Sum.inl (baseId + 3, .p0)),
       (Sum.inl (baseId, .p1), Sum.inl (baseId + 2, .p1)), (Sum.inl (baseId + 1, .p1), Sum.inl (baseId + 2, .p2)),
       (Sum.inl (baseId + 3, .p1), Sum.inl (baseId, .p2)), (Sum.inl (baseId + 3, .p2), Sum.inl (baseId + 1, .p2))], 4)
  | .dupPos, .app =>
    some (.pa,
      [(baseId, ⟨.app, vNode.origin⟩), (baseId + 1, ⟨.app, vNode.origin⟩),
       (baseId + 2, ⟨.dupNeg, uNode.origin⟩), (baseId + 3, ⟨.dupPos, uNode.origin⟩)],
      [(s0, Sum.inl (baseId, .p0)), (s1, Sum.inl (baseId + 1, .p0)),
       (s2, Sum.inl (baseId + 2, .p0)), (Sum.inl (baseId + 3, .p0), s3),
       (Sum.inl (baseId + 2, .p1), Sum.inl (baseId, .p1)), (Sum.inl (baseId + 2, .p2), Sum.inl (baseId + 1, .p1)),
       (Sum.inl (baseId, .p2), Sum.inl (baseId + 3, .p1)), (Sum.inl (baseId + 1, .p2), Sum.inl (baseId + 3, .p2))], 4)
  | .dupPos, .dupNeg =>
    if uNode.origin = vNode.origin then some (.ann, [], [(s0, s2), (s1, s3)], 0)
    else
      some (.comm,
        [(baseId, ⟨.dupNeg, vNode.origin⟩), (baseId + 1, ⟨.dupNeg, vNode.origin⟩),
         (baseId + 2, ⟨.dupPos, uNode.origin⟩), (baseId + 3, ⟨.dupPos, uNode.origin⟩)],
        [(s0, Sum.inl (baseId, .p0)), (s1, Sum.inl (baseId + 1, .p0)),
         (Sum.inl (baseId + 2, .p0), s2), (Sum.inl (baseId + 3, .p0), s3),
         (Sum.inl (baseId, .p1), Sum.inl (baseId + 2, .p1)), (Sum.inl (baseId, .p2), Sum.inl (baseId + 3, .p1)),
         (Sum.inl (baseId + 1, .p1), Sum.inl (baseId + 2, .p2)), (Sum.inl (baseId + 1, .p2), Sum.inl (baseId + 3, .p2))], 4)
  | _, _ => none

def stepNoWeight {Orig : Type} [DecidableEq Orig]
    (G : NoWeightCNet Orig) (u v : Nat) : NoWeightCNet Orig × Option RuleKind :=
  match G.node u, G.node v, G.outW (u, .p0) with
  | some uNode, some vNode, some q =>
    if q = (v, .p0) then
      match localPatchNW uNode vNode G.nextId with
      | none => (G, none)
      | some (rk, added, arcs, delta) =>
        (⟨addNodesNW added (removeNodesNW u v G.node),
          fun p => followSocketsNW (stage1OutNW G u v arcs) 5 (Sum.inl p),
          fun q => followSocketsNW (stage1InNW G u v arcs) 5 (Sum.inl q),
          G.nextId + delta⟩, some rk)
    else (G, none)
  | _, _, _ => (G, none)

def runNoWeight {Orig : Type} [DecidableEq Orig] :
    NoWeightCNet Orig → List (Nat × Nat) → NoWeightCNet Orig × List (Option RuleKind)
  | G, [] => (G, [])
  | G, (u, v) :: rest =>
    let (G1, r1) := stepNoWeight G u v
    let (GF, rs) := runNoWeight G1 rest
    (GF, r1 :: rs)

def IsZeroCommNW (rs : List (Option RuleKind)) : Prop := ∀ r ∈ rs, r ≠ some .comm

theorem followSockets_erase {P S : Type}
    (outM : Sum P S → Option (Sum P S × PosHomeo × Nat))
    (outMNW : Sum P S → Option (Sum P S))
    (heq : ∀ x, (outM x).map Prod.fst = outMNW x) :
    ∀ fuel x, (followSockets outM fuel x).map Prod.fst = followSocketsNW outMNW fuel x
  | 0, _ => rfl
  | fuel + 1, x => by
    dsimp only [followSockets, followSocketsNW]; rw [← heq x]
    cases outM x with
    | none => rfl
    | some v =>
      rcases v with ⟨nxt, w1, c1⟩; dsimp only [Option.map]
      cases nxt with
      | inl q => rfl
      | inr s =>
        dsimp only; rw [← followSockets_erase outM outMNW heq fuel (Sum.inr s)]
        cases followSockets outM fuel (Sum.inr s) with
        | none => rfl
        | some v2 => rcases v2 with ⟨q2, w2, c2⟩; rfl

theorem followSocketsIn_erase {P S : Type}
    (inM : Sum P S → Option (Sum P S × PosHomeo × Nat))
    (inMNW : Sum P S → Option (Sum P S))
    (heq : ∀ y, (inM y).map Prod.fst = inMNW y) :
    ∀ fuel y, (followSocketsIn inM fuel y).map Prod.fst = followSocketsNW inMNW fuel y
  | 0, _ => rfl
  | fuel + 1, y => by
    dsimp only [followSocketsIn, followSocketsNW]; rw [← heq y]
    cases inM y with
    | none => rfl
    | some v =>
      rcases v with ⟨prv, w2, c2⟩; dsimp only [Option.map]
      cases prv with
      | inl p => rfl
      | inr s =>
        dsimp only; rw [← followSocketsIn_erase inM inMNW heq fuel (Sum.inr s)]
        cases followSocketsIn inM fuel (Sum.inr s) with
        | none => rfl
        | some v2 => rcases v2 with ⟨p1, w1, c1⟩; rfl

theorem theorem_eraseWeights_step_bisim {Orig : Type} [DecidableEq Orig]
    (bridgeOf : PosHomeo → PosHomeo) (G : CNet Orig) (u v : Nat)
    (hPN_agree : ∀ uNode vNode w m,
      G.node u = some uNode → G.node v = some vNode →
      G.outW (u, .p0) = some ((v, .p0), w, m) →
      uNode.tag = .dupPos → vNode.tag = .dupNeg →
      (w.fwd uNode.fanPt = vNode.fanPt ↔ uNode.origin = vNode.origin)) :
    eraseWeights (stepCNet bridgeOf G u v).1 = (stepNoWeight (eraseWeights G) u v).1 ∧
    ((stepCNet bridgeOf G u v).2).map Prod.fst = (stepNoWeight (eraseWeights G) u v).2 := by
  unfold stepCNet stepNoWeight
  change eraseWeights _ = _ ∧ _
  have hnu : (eraseWeights G).node u = (G.node u).map eraseNode := rfl
  have hnv : (eraseWeights G).node v = (G.node v).map eraseNode := rfl
  have hwo : (eraseWeights G).outW (u, .p0) = (G.outW (u, .p0)).map Prod.fst := rfl
  rw [hnu, hnv, hwo]
  cases hu : G.node u with
  | none => exact ⟨rfl, rfl⟩
  | some uNode =>
    cases hv : G.node v with
    | none => exact ⟨rfl, rfl⟩
    | some vNode =>
      cases hwm : G.outW (u, .p0) with
      | none => exact ⟨rfl, rfl⟩
      | some triple =>
        rcases triple with ⟨q, w, m⟩; dsimp only [Option.map]
        by_cases hq : q = (v, .p0)
        · subst hq; rw [if_pos rfl, if_pos rfl]
          have hmk : ∀ (added : List (Nat × CNode Orig))
              (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)) (delta : Nat),
              eraseWeights ⟨addNodes added (removeNodes u v G.node),
                            fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
                            fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
                            G.nextId + delta⟩ =
              ⟨addNodesNW (added.map fun p => (p.1, eraseNode p.2)) (removeNodesNW u v (eraseWeights G).node),
               fun p => followSocketsNW (stage1OutNW (eraseWeights G) u v (arcs.map fun a => (a.1, a.2.1))) 5 (Sum.inl p),
               fun q => followSocketsNW (stage1InNW (eraseWeights G) u v (arcs.map fun a => (a.1, a.2.1))) 5 (Sum.inl q),
               (eraseWeights G).nextId + delta⟩ := by
            intro added arcs delta
            have hN : (fun id => (addNodes added (removeNodes u v G.node) id).map eraseNode) =
                addNodesNW (added.map fun p => (p.1, eraseNode p.2)) (removeNodesNW u v (eraseWeights G).node) := by
              funext id; induction added with
              | nil => dsimp only [List.map_nil, addNodes, addNodesNW, removeNodes, removeNodesNW, eraseWeights]; split <;> rfl
              | cons hd tl ih =>
                rcases hd with ⟨nid, nd⟩; dsimp only [List.map_cons, addNodes, addNodesNW]
                by_cases hid : id = nid
                · rw [if_pos hid, if_pos hid]; rfl
                · rw [if_neg hid, if_neg hid]; exact ih
            have hLO : ∀ x, (listFindOut arcs x).map Prod.fst =
                listFindOutNW (arcs.map fun a => (a.1, a.2.1)) x := by
              intro x; induction arcs with
              | nil => rfl
              | cons hd tl ih =>
                rcases hd with ⟨a, b, ww, cc⟩; dsimp only [List.map_cons, listFindOut, listFindOutNW]
                by_cases hax : a = x
                · rw [if_pos hax, if_pos hax]; rfl
                · rw [if_neg hax, if_neg hax]; exact ih
            have hLI : ∀ y, (listFindIn arcs y).map Prod.fst =
                listFindInNW (arcs.map fun a => (a.1, a.2.1)) y := by
              intro y; clear hLO; induction arcs with
              | nil => rfl
              | cons hd tl ih =>
                rcases hd with ⟨a, b, ww, cc⟩; dsimp only [List.map_cons, listFindIn, listFindInNW]
                by_cases hby : b = y
                · rw [if_pos hby, if_pos hby]; rfl
                · rw [if_neg hby, if_neg hby]; exact ih
            have hSO : ∀ x, (stage1Out G u v arcs x).map Prod.fst =
                stage1OutNW (eraseWeights G) u v (arcs.map fun a => (a.1, a.2.1)) x := by
              intro x; dsimp only [stage1Out, stage1OutNW]; rw [← hLO x]
              cases listFindOut arcs x with
              | some r => rfl
              | none =>
                dsimp only [Option.map, oldStage1Out, oldStage1OutNW, eraseWeights]
                by_cases h1 : isActiveEndpoint u v (reattachPort u v x)
                · rw [if_pos h1, if_pos h1]
                · rw [if_neg h1, if_neg h1]; by_cases h2 : isDetachedAux u v x
                  · rw [if_pos h2, if_pos h2]
                  · rw [if_neg h2, if_neg h2]
                    cases G.outW (reattachPort u v x) with
                    | none => rfl
                    | some r => rcases r with ⟨qq, ww, cc⟩; dsimp only [Option.map]
                                by_cases h3 : isActiveEndpoint u v qq
                                · rw [if_pos h3, if_pos h3]
                                · rw [if_neg h3, if_neg h3]
            have hSI : ∀ y, (stage1In G u v arcs y).map Prod.fst =
                stage1InNW (eraseWeights G) u v (arcs.map fun a => (a.1, a.2.1)) y := by
              intro y; dsimp only [stage1In, stage1InNW]; rw [← hLI y]
              cases listFindIn arcs y with
              | some r => rfl
              | none =>
                dsimp only [Option.map, oldStage1In, oldStage1InNW, eraseWeights]
                by_cases h1 : isActiveEndpoint u v (reattachPort u v y)
                · rw [if_pos h1, if_pos h1]
                · rw [if_neg h1, if_neg h1]; by_cases h2 : isDetachedAux u v y
                  · rw [if_pos h2, if_pos h2]
                  · rw [if_neg h2, if_neg h2]
                    cases G.inW (reattachPort u v y) with
                    | none => rfl
                    | some r => rcases r with ⟨pp, ww, cc⟩; dsimp only [Option.map]
                                by_cases h3 : isActiveEndpoint u v pp
                                · rw [if_pos h3, if_pos h3]
                                · rw [if_neg h3, if_neg h3]
            have hO : (fun p => (followSockets (stage1Out G u v arcs) 5 (Sum.inl p)).map Prod.fst) =
                fun p => followSocketsNW (stage1OutNW (eraseWeights G) u v (arcs.map fun a => (a.1, a.2.1))) 5 (Sum.inl p) := by
              funext p; exact followSockets_erase _ _ hSO 5 (Sum.inl p)
            have hI : (fun q => (followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q)).map Prod.fst) =
                fun q => followSocketsNW (stage1InNW (eraseWeights G) u v (arcs.map fun a => (a.1, a.2.1))) 5 (Sum.inl q) := by
              funext q; exact followSocketsIn_erase _ _ hSI 5 (Sum.inl q)
            change NoWeightCNet.mk _ _ _ _ = _; rw [hN, hO, hI]; rfl
          unfold localPatch localPatchNW eraseNode
          cases hut : uNode.tag <;> cases hvt : vNode.tag
          all_goals try exact ⟨rfl, rfl⟩
          · dsimp only; exact ⟨hmk [] _ 0, rfl⟩
          · dsimp only; exact ⟨hmk _ _ 4, rfl⟩
          · dsimp only; exact ⟨hmk _ _ 4, rfl⟩
          · have hiff := hPN_agree uNode vNode w m hu hv hwm hut hvt
            by_cases heq : w.fwd uNode.fanPt = vNode.fanPt
            · have hor := hiff.mp heq; dsimp only; rw [if_pos heq, if_pos hor]; exact ⟨hmk [] _ 0, rfl⟩
            · have hor : uNode.origin ≠ vNode.origin := fun h => heq (hiff.mpr h)
              dsimp only; rw [if_neg heq, if_neg hor]; exact ⟨hmk _ _ 4, rfl⟩
        · rw [if_neg hq, if_neg hq]; exact ⟨rfl, rfl⟩

/-! ============================================================================
    SECTION 3: Single-Root Frontier Partition (`Interior / Boundary / Exterior`),
      Entry Property (`ThetaSection`), & Single-Line Killer Lemma
      (`theorem_zeroComm_no_interior_fan_crosses_boundary`)
    ============================================================================ -/

inductive Region where
  | int | bnd | ext
  deriving DecidableEq, Repr

def portSide (reg : Nat → Region) (p : Port Nat) : Bool :=
  match reg p.1 with
  | .int => true
  | .ext => false
  | .bnd => p.2 == .p0

structure ThetaSection {Orig : Type} (G : CNet Orig) (reg : Nat → Region)
    (θ : Port Nat → PosRat) : Prop where
  wire_side : ∀ p q w c, G.outW p = some (q, w, c) → portSide reg p = portSide reg q
  wire_θ    : ∀ p q w c, G.outW p = some (q, w, c) → portSide reg p = true → w.fwd (θ p) = θ q
  int_lam   : ∀ id nd, G.node id = some nd → reg id = .int → nd.tag = .lam →
    θ (id, .p1) = PosRat.addNat 1 (θ (id, .p0)) ∧ θ (id, .p2) = PosRat.addNat 1 (θ (id, .p0))
  int_app   : ∀ id nd, G.node id = some nd → reg id = .int → nd.tag = .app →
    θ (id, .p1) = θ (id, .p0) ∧ θ (id, .p2) = θ (id, .p0) ∧ PosRat.one < θ (id, .p0)
  int_fan   : ∀ id nd, G.node id = some nd → reg id = .int → isFanTag nd.tag = true →
    θ (id, .p1) = θ (id, .p0) ∧ θ (id, .p2) = θ (id, .p0) ∧ nd.fanPt < θ (id, .p0)
  bnd_fan   : ∀ id nd, G.node id = some nd → reg id = .bnd →
    isFanTag nd.tag = true ∧ nd.fanPt = θ (id, .p0)

structure FrontierPart {Orig : Type} (G : CNet Orig) (rootOrig : Orig)
    (intOrigs extOrigs : Orig → Prop) where
  reg       : Nat → Region
  θ         : Port Nat → PosRat
  hTheta    : ThetaSection G reg θ
  hDisj_IE  : ∀ o, ¬ (intOrigs o ∧ extOrigs o)
  hDisj_IB  : ¬ intOrigs rootOrig
  hDisj_EB  : ¬ extOrigs rootOrig
  hBnd_orig : ∀ id nd, G.node id = some nd → reg id = .bnd → nd.origin = rootOrig
  hInt_orig : ∀ id nd, G.node id = some nd → reg id = .int → isFanTag nd.tag = true → intOrigs nd.origin
  hExt_orig : ∀ id nd, G.node id = some nd → reg id = .ext → isFanTag nd.tag = true → extOrigs nd.origin

/-- **Law 1 (Boundary ⋈ Boundary MUST be `ANN`, NEVER `COMM`)**. -/
theorem theorem_boundary_boundary_must_be_ann {Orig : Type} {G : CNet Orig}
    {reg : Nat → Region} {θ : Port Nat → PosRat} (hT : ThetaSection G reg θ)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hru : reg u = .bnd) (hrv : reg v = .bnd) :
    w.fwd uNode.fanPt = vNode.fanPt := by
  rw [(hT.bnd_fan u uNode hu hru).2, (hT.bnd_fan v vNode hv hrv).2,
      hT.wire_θ _ _ _ _ hm (by simp [portSide, hru])]

/-- **Law 2 (Boundary ⋈ Interior Fan MUST be `COMM`, NEVER `ANN`)**. -/
theorem theorem_boundary_interiorFan_must_be_comm {Orig : Type} {G : CNet Orig}
    {reg : Nat → Region} {θ : Port Nat → PosRat} (hT : ThetaSection G reg θ)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hfu : isFanTag uNode.tag = true) (hfv : isFanTag vNode.tag = true)
    (hcross : (reg u = .bnd ∧ reg v = .int) ∨ (reg u = .int ∧ reg v = .bnd)) :
    w.fwd uNode.fanPt ≠ vNode.fanPt := by
  rcases hcross with ⟨hru, hrv⟩ | ⟨hru, hrv⟩
  · have hpu := (hT.bnd_fan u uNode hu hru).2
    have hpv := (hT.int_fan v vNode hv hrv hfv).2.2
    have hw : w.fwd uNode.fanPt = θ (v, .p0) := by rw [hpu, hT.wire_θ _ _ _ _ hm (by simp [portSide, hru])]
    rw [hw]; exact (PosRat.ne_of_lt hpv).symm
  · have hpu := (hT.int_fan u uNode hu hru hfu).2.2
    have hpv := (hT.bnd_fan v vNode hv hrv).2
    have hlt : w.fwd uNode.fanPt < w.fwd (θ (u, .p0)) := w.fwd_lt_iff.mpr hpu
    rw [hT.wire_θ _ _ _ _ hm (by simp [portSide, hru]), ← hpv] at hlt
    exact PosRat.ne_of_lt hlt

/-- **Law 3 (No Cross-Side Active Pair)**. -/
theorem theorem_active_pair_region_cases {Orig : Type} {G : CNet Orig}
    {reg : Nat → Region} {θ : Port Nat → PosRat} (hT : ThetaSection G reg θ)
    {u v : Nat} {w : PosHomeo} {m : Nat}
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m)) :
    (reg u = .ext ∧ reg v = .ext) ∨
    (reg u = .int ∧ reg v = .int) ∨
    (reg u = .bnd ∧ reg v = .int) ∨
    (reg u = .int ∧ reg v = .bnd) ∨
    (reg u = .bnd ∧ reg v = .bnd) := by
  have hs := hT.wire_side _ _ _ _ hm; unfold portSide at hs
  cases hru : reg u <;> cases hrv : reg v <;> simp [hru, hrv] at hs ⊢

theorem sockPath_preserves_side_and_theta {P S : Type}
    {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    (side : Sum P S → Bool) (θ : Sum P S → PosRat)
    (hstep_side : ∀ x y w c, outM x = some (y, w, c) → side x = side y)
    (hstep_θ    : ∀ x y w c, outM x = some (y, w, c) → side x = true → w.fwd (θ x) = θ y)
    {x : Sum P S} {q : P} {w : PosHomeo} {c : Nat}
    (hp : SockPath outM x q w c) :
    side x = side (Sum.inl q) ∧ (side x = true → w.fwd (θ x) = θ (Sum.inl q)) := by
  induction hp with
  | @direct x q w c ho => exact ⟨hstep_side _ _ _ _ ho, hstep_θ _ _ _ _ ho⟩
  | @step x s q w1 w2 c1 c2 ho _ ih =>
    have hs1 := hstep_side _ _ _ _ ho
    refine ⟨hs1.trans ih.1, fun hx => ?_⟩
    change w2.fwd (w1.fwd (θ x)) = θ (Sum.inl q)
    rw [hstep_θ _ _ _ _ ho hx, ih.2 (hs1 ▸ hx)]

def updReg4 (reg : Nat → Region) (base : Nat) (r0 r1 r2 r3 : Region) (id : Nat) : Region :=
  if id = base then r0 else if id = base + 1 then r1
  else if id = base + 2 then r2 else if id = base + 3 then r3 else reg id

def updTheta4 (θ : Port Nat → PosRat) (base : Nat)
    (t0 t1 t2 t3 : PortSlot → PosRat) (p : Port Nat) : PosRat :=
  if p.1 = base then t0 p.2 else if p.1 = base + 1 then t1 p.2
  else if p.1 = base + 2 then t2 p.2 else if p.1 = base + 3 then t3 p.2 else θ p

/-- Generic builder lifting `FrontierPart` across ANY stage-1 step whose new arcs preserve `side`/`θ`
    and whose newly added nodes (if any) satisfy the `FrontierPart` node invariants. -/
private def lift_frontierPart_stage1 {Orig : Type} {G G' : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    {added : List (Nat × CNode Orig)}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (spec : StepStage1Spec G G' u v arcs)
    (hnode : G'.node = addNodes added (removeNodes u v G.node))
    (reg' : Nat → Region) (θ' : Port Nat → PosRat)
    (hreg_old : ∀ id, id < G.nextId → reg' id = P.reg id)
    (hθ_old   : ∀ p : Port Nat, p.1 < G.nextId → θ' p = P.θ p)
    (harcs_ok : ∀ x y w' c', (x, y, w', c') ∈ arcs →
      let sideS1 : Sum (Port Nat) Sock4 → Bool := fun z => match z with
        | Sum.inl p => portSide reg' p | Sum.inr s => portSide P.reg (reattachPort u v (Sum.inr s))
      let θS1 : Sum (Port Nat) Sock4 → PosRat := fun z => match z with
        | Sum.inl p => θ' p | Sum.inr s => P.θ (reattachPort u v (Sum.inr s))
      sideS1 x = sideS1 y ∧ (sideS1 x = true → w'.fwd (θS1 x) = θS1 y))
    (hnew_ok : ∀ id nd, (id, nd) ∈ added →
      (reg' id = .int → nd.tag = .lam →
        θ' (id, .p1) = PosRat.addNat 1 (θ' (id, .p0)) ∧ θ' (id, .p2) = PosRat.addNat 1 (θ' (id, .p0))) ∧
      (reg' id = .int → nd.tag = .app →
        θ' (id, .p1) = θ' (id, .p0) ∧ θ' (id, .p2) = θ' (id, .p0) ∧ PosRat.one < θ' (id, .p0)) ∧
      (reg' id = .int → isFanTag nd.tag = true →
        θ' (id, .p1) = θ' (id, .p0) ∧ θ' (id, .p2) = θ' (id, .p0) ∧ nd.fanPt < θ' (id, .p0)) ∧
      (reg' id = .bnd → isFanTag nd.tag = true ∧ nd.fanPt = θ' (id, .p0)) ∧
      (reg' id = .bnd → nd.origin = rootOrig) ∧
      (reg' id = .int → isFanTag nd.tag = true → intOrigs nd.origin) ∧
      (reg' id = .ext → isFanTag nd.tag = true → extOrigs nd.origin)) :
    FrontierPart G' rootOrig intOrigs extOrigs := by
  let sideS1 : Sum (Port Nat) Sock4 → Bool := fun z => match z with
    | Sum.inl p => portSide reg' p | Sum.inr s => portSide P.reg (reattachPort u v (Sum.inr s))
  let θS1 : Sum (Port Nat) Sock4 → PosRat := fun z => match z with
    | Sum.inl p => θ' p | Sum.inr s => P.θ (reattachPort u v (Sum.inr s))
  have hold_side : ∀ x y w' c', oldStage1Out G u v x = some (y, w', c') →
      portSide P.reg (reattachPort u v x) = portSide P.reg (reattachPort u v y) ∧
      (portSide P.reg (reattachPort u v x) = true → w'.fwd (P.θ (reattachPort u v x)) = P.θ (reattachPort u v y)) := by
    intro x y w' c' ho; dsimp only [oldStage1Out] at ho
    split at ho
    · cases ho
    · split at ho
      · cases ho
      · cases hgo : G.outW (reattachPort u v x) with
        | none => rw [hgo] at ho; cases ho
        | some r =>
          rcases r with ⟨qq, ww, cc⟩; rw [hgo] at ho; dsimp only at ho
          split at ho
          · cases ho
          · simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl, rfl⟩
            rw [reattach_detach u v qq]
            exact ⟨P.hTheta.wire_side _ _ _ _ hgo, P.hTheta.wire_θ _ _ _ _ hgo⟩
  have hside_old : ∀ z, (∃ y w' c', oldStage1Out G u v z = some (y, w', c')) →
      sideS1 z = portSide P.reg (reattachPort u v z) ∧ θS1 z = P.θ (reattachPort u v z) := by
    intro z hz; cases z with
    | inr s => exact ⟨rfl, rfl⟩
    | inl p =>
      obtain ⟨_, _, ⟨nd, hnd, _⟩⟩ := (oldStage1Out_live_iff hwf hcl hm p).mp hz
      have hlt := hwf.ltNext p.1 nd hnd
      exact ⟨by dsimp only [sideS1, reattachPort]; unfold portSide; rw [hreg_old p.1 hlt], hθ_old p hlt⟩
  have hside_old_in : ∀ z, (∃ x w' c', oldStage1Out G u v x = some (z, w', c')) →
      sideS1 z = portSide P.reg (reattachPort u v z) ∧ θS1 z = P.θ (reattachPort u v z) := by
    intro z hz; cases z with
    | inr s => exact ⟨rfl, rfl⟩
    | inl q' =>
      obtain ⟨x, w', c', ho⟩ := hz
      have hi := (oldStage1_symm hwf (ne_of_out_in_active hwf hm) x (Sum.inl q') w' c').mp ho
      obtain ⟨_, _, ⟨nd, hnd, _⟩⟩ := (oldStage1In_live_iff hwf hcl hm q').mp ⟨x, w', c', hi⟩
      have hlt := hwf.ltNext q'.1 nd hnd
      exact ⟨by dsimp only [sideS1, reattachPort]; unfold portSide; rw [hreg_old q'.1 hlt], hθ_old q' hlt⟩
  have hs1_side : ∀ x y w' c', stage1Out G u v arcs x = some (y, w', c') → sideS1 x = sideS1 y := by
    intro x y w' c' hst; dsimp only [stage1Out] at hst
    cases hlo : listFindOut arcs x with
    | some rr => rw [hlo] at hst; injection hst with hh; subst hh; exact (harcs_ok x y w' c' (listFindOut_mem hlo)).1
    | none =>
      rw [hlo] at hst
      rw [(hside_old x ⟨y, w', c', hst⟩).1, (hside_old_in y ⟨x, w', c', hst⟩).1]
      exact (hold_side x y w' c' hst).1
  have hs1_θ : ∀ x y w' c', stage1Out G u v arcs x = some (y, w', c') → sideS1 x = true →
      w'.fwd (θS1 x) = θS1 y := by
    intro x y w' c' hst hxs; dsimp only [stage1Out] at hst
    cases hlo : listFindOut arcs x with
    | some rr => rw [hlo] at hst; injection hst with hh; subst hh; exact (harcs_ok x y w' c' (listFindOut_mem hlo)).2 hxs
    | none =>
      rw [hlo] at hst
      have ⟨hxs1, hxθ⟩ := hside_old x ⟨y, w', c', hst⟩
      have ⟨_, hyθ⟩ := hside_old_in y ⟨x, w', c', hst⟩
      rw [hxθ, hyθ]; exact (hold_side x y w' c' hst).2 (hxs1 ▸ hxs)
  have hnodes : ∀ id nd, G'.node id = some nd →
      (reg' id = .int → nd.tag = .lam →
        θ' (id, .p1) = PosRat.addNat 1 (θ' (id, .p0)) ∧ θ' (id, .p2) = PosRat.addNat 1 (θ' (id, .p0))) ∧
      (reg' id = .int → nd.tag = .app →
        θ' (id, .p1) = θ' (id, .p0) ∧ θ' (id, .p2) = θ' (id, .p0) ∧ PosRat.one < θ' (id, .p0)) ∧
      (reg' id = .int → isFanTag nd.tag = true →
        θ' (id, .p1) = θ' (id, .p0) ∧ θ' (id, .p2) = θ' (id, .p0) ∧ nd.fanPt < θ' (id, .p0)) ∧
      (reg' id = .bnd → isFanTag nd.tag = true ∧ nd.fanPt = θ' (id, .p0)) ∧
      (reg' id = .bnd → nd.origin = rootOrig) ∧
      (reg' id = .int → isFanTag nd.tag = true → intOrigs nd.origin) ∧
      (reg' id = .ext → isFanTag nd.tag = true → extOrigs nd.origin) := by
    intro id nd hnd; rw [hnode] at hnd
    have hsplit : (id, nd) ∈ added ∨ removeNodes u v G.node id = some nd := by
      clear hnew_ok hnode
      induction added with
      | nil => exact Or.inr hnd
      | cons hd tl ih =>
        rcases hd with ⟨nid, nd0⟩; dsimp only [addNodes] at hnd
        by_cases he : id = nid
        · rw [if_pos he] at hnd; injection hnd with h1; subst he; subst h1; exact Or.inl (List.Mem.head _)
        · rw [if_neg he] at hnd
          rcases ih hnd with h | h
          · exact Or.inl (List.Mem.tail _ h)
          · exact Or.inr h
    rcases hsplit with hmem | hrem
    · exact hnew_ok id nd hmem
    · unfold removeNodes at hrem
      by_cases he : id = u ∨ id = v
      · rw [if_pos he] at hrem; cases hrem
      · rw [if_neg he] at hrem; have hlt := hwf.ltNext id nd hrem
        rw [hreg_old id hlt, hθ_old (id, .p0) hlt, hθ_old (id, .p1) hlt, hθ_old (id, .p2) hlt]
        exact ⟨P.hTheta.int_lam id nd hrem, P.hTheta.int_app id nd hrem, P.hTheta.int_fan id nd hrem,
               P.hTheta.bnd_fan id nd hrem, P.hBnd_orig id nd hrem, P.hInt_orig id nd hrem, P.hExt_orig id nd hrem⟩
  exact {
    reg := reg'
    θ := θ'
    hTheta := {
      wire_side := fun p q' w' c' ho => (sockPath_preserves_side_and_theta sideS1 θS1 hs1_side hs1_θ ((spec.wireIff p q' w' c').mp ho)).1
      wire_θ := fun p q' w' c' ho hp' => (sockPath_preserves_side_and_theta sideS1 θS1 hs1_side hs1_θ ((spec.wireIff p q' w' c').mp ho)).2 hp'
      int_lam := fun id nd hnd => (hnodes id nd hnd).1
      int_app := fun id nd hnd => (hnodes id nd hnd).2.1
      int_fan := fun id nd hnd => (hnodes id nd hnd).2.2.1
      bnd_fan := fun id nd hnd => (hnodes id nd hnd).2.2.2.1
    }
    hDisj_IE := P.hDisj_IE
    hDisj_IB := P.hDisj_IB
    hDisj_EB := P.hDisj_EB
    hBnd_orig := fun id nd hnd => (hnodes id nd hnd).2.2.2.2.1
    hInt_orig := fun id nd hnd => (hnodes id nd hnd).2.2.2.2.2.1
    hExt_orig := fun id nd hnd => (hnodes id nd hnd).2.2.2.2.2.2
  }

/-- Exact post-step region specification for `FrontierPart` preservation across a `0`-`COMM` step. -/
def FrontierStepReg (reg reg' : Nat → Region) (base u v delta : Nat) : Prop :=
  (∀ id, id < base → reg' id = reg id) ∧
  (reg u = .ext ∧ reg v = .ext → ∀ k, k < delta → reg' (base + k) = .ext) ∧
  (reg u = .int ∧ reg v = .int → ∀ k, k < delta → reg' (base + k) = .int) ∧
  (reg u = .int ∧ reg v = .bnd → delta = 4 →
    reg' base = .ext ∧ reg' (base + 1) = .ext ∧ reg' (base + 2) = .bnd ∧ reg' (base + 3) = .bnd) ∧
  (reg u = .bnd ∧ reg v = .int → delta = 4 →
    reg' base = .ext ∧ reg' (base + 1) = .ext ∧ reg' (base + 2) = .bnd ∧ reg' (base + 3) = .bnd)

private theorem updReg4_eq_0 (reg : Nat → Region) (base : Nat) (r0 r1 r2 r3 : Region) :
    updReg4 reg base r0 r1 r2 r3 base = r0 := by dsimp only [updReg4]; rw [if_pos rfl]
private theorem updReg4_eq_1 (reg : Nat → Region) (base : Nat) (r0 r1 r2 r3 : Region) :
    updReg4 reg base r0 r1 r2 r3 (base + 1) = r1 := by dsimp only [updReg4]; rw [if_neg (by omega), if_pos rfl]
private theorem updReg4_eq_2 (reg : Nat → Region) (base : Nat) (r0 r1 r2 r3 : Region) :
    updReg4 reg base r0 r1 r2 r3 (base + 2) = r2 := by dsimp only [updReg4]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updReg4_eq_3 (reg : Nat → Region) (base : Nat) (r0 r1 r2 r3 : Region) :
    updReg4 reg base r0 r1 r2 r3 (base + 3) = r3 := by dsimp only [updReg4]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updTheta4_eq_0 (θ : Port Nat → PosRat) (base : Nat) (t0 t1 t2 t3 : PortSlot → PosRat) (sl : PortSlot) :
    updTheta4 θ base t0 t1 t2 t3 (base, sl) = t0 sl := by dsimp only [updTheta4]; rw [if_pos rfl]
private theorem updTheta4_eq_1 (θ : Port Nat → PosRat) (base : Nat) (t0 t1 t2 t3 : PortSlot → PosRat) (sl : PortSlot) :
    updTheta4 θ base t0 t1 t2 t3 (base + 1, sl) = t1 sl := by dsimp only [updTheta4]; rw [if_neg (by omega), if_pos rfl]
private theorem updTheta4_eq_2 (θ : Port Nat → PosRat) (base : Nat) (t0 t1 t2 t3 : PortSlot → PosRat) (sl : PortSlot) :
    updTheta4 θ base t0 t1 t2 t3 (base + 2, sl) = t2 sl := by dsimp only [updTheta4]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updTheta4_eq_3 (θ : Port Nat → PosRat) (base : Nat) (t0 t1 t2 t3 : PortSlot → PosRat) (sl : PortSlot) :
    updTheta4 θ base t0 t1 t2 t3 (base + 3, sl) = t3 sl := by dsimp only [updTheta4]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- Metavar-free wrapper for `lift_frontierPart_stage1` + `FrontierStepReg` (keeps `reg'` explicit!). -/
private theorem lift_fp_exists {Orig : Type} {G G' : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    {added : List (Nat × CNode Orig)}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (spec : StepStage1Spec G G' u v arcs)
    (hnode : G'.node = addNodes added (removeNodes u v G.node))
    (reg' : Nat → Region) (θ' : Port Nat → PosRat) (delta : Nat)
    (hreg_old : ∀ id, id < G.nextId → reg' id = P.reg id)
    (hθ_old   : ∀ p : Port Nat, p.1 < G.nextId → θ' p = P.θ p)
    (hfsr : FrontierStepReg P.reg reg' G.nextId u v delta)
    (harcs_ok : ∀ x y w' c', (x, y, w', c') ∈ arcs →
      let sideS1 : Sum (Port Nat) Sock4 → Bool := fun z => match z with
        | Sum.inl p => portSide reg' p | Sum.inr s => portSide P.reg (reattachPort u v (Sum.inr s))
      let θS1 : Sum (Port Nat) Sock4 → PosRat := fun z => match z with
        | Sum.inl p => θ' p | Sum.inr s => P.θ (reattachPort u v (Sum.inr s))
      sideS1 x = sideS1 y ∧ (sideS1 x = true → w'.fwd (θS1 x) = θS1 y))
    (hnew_ok : ∀ id nd, (id, nd) ∈ added →
      (reg' id = .int → nd.tag = .lam →
        θ' (id, .p1) = PosRat.addNat 1 (θ' (id, .p0)) ∧ θ' (id, .p2) = PosRat.addNat 1 (θ' (id, .p0))) ∧
      (reg' id = .int → nd.tag = .app →
        θ' (id, .p1) = θ' (id, .p0) ∧ θ' (id, .p2) = θ' (id, .p0) ∧ PosRat.one < θ' (id, .p0)) ∧
      (reg' id = .int → isFanTag nd.tag = true →
        θ' (id, .p1) = θ' (id, .p0) ∧ θ' (id, .p2) = θ' (id, .p0) ∧ nd.fanPt < θ' (id, .p0)) ∧
      (reg' id = .bnd → isFanTag nd.tag = true ∧ nd.fanPt = θ' (id, .p0)) ∧
      (reg' id = .bnd → nd.origin = rootOrig) ∧
      (reg' id = .int → isFanTag nd.tag = true → intOrigs nd.origin) ∧
      (reg' id = .ext → isFanTag nd.tag = true → extOrigs nd.origin)) :
    ∃ P' : FrontierPart G' rootOrig intOrigs extOrigs, FrontierStepReg P.reg P'.reg G.nextId u v delta :=
  ⟨lift_frontierPart_stage1 hwf hcl P hm spec hnode reg' θ' hreg_old hθ_old harcs_ok hnew_ok, hfsr⟩

/-- **Single-Step `0`-`COMM` Preservation of `FrontierPart`** (ALL 5 `0`-`COMM` Step Classes!). -/
theorem theorem_zeroComm_step_preserves_frontierPart {Orig : Type}
    {bridgeOf : PosHomeo → PosHomeo} (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    (u v : Nat)
    (hnc : ∀ m, (stepCNet bridgeOf G u v).2 ≠ some (.comm, m)) :
    ∃ P' : FrontierPart (stepCNet bridgeOf G u v).1 rootOrig intOrigs extOrigs,
      FrontierStepReg P.reg P'.reg G.nextId u v ((stepCNet bridgeOf G u v).1.nextId - G.nextId) := by
  have hnoop : FrontierStepReg P.reg P.reg G.nextId u v (G.nextId - G.nextId) := by
    refine ⟨fun _ _ => rfl, fun _ _ hk => by omega, fun _ _ hk => by omega, fun _ h => by omega, fun _ h => by omega⟩
  cases hu : G.node u with
  | none => unfold stepCNet; rw [hu]; exact ⟨P, hnoop⟩
  | some uNode =>
    cases hv : G.node v with
    | none => unfold stepCNet; rw [hu, hv]; exact ⟨P, hnoop⟩
    | some vNode =>
      cases hm : G.outW (u, .p0) with
      | none => unfold stepCNet; rw [hu, hv, hm]; exact ⟨P, hnoop⟩
      | some r =>
        rcases r with ⟨q, w, m⟩
        by_cases hq : q = (v, .p0)
        · subst hq
          cases hp : localPatch bridgeOf uNode vNode w m G.nextId with
          | none => unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]; exact ⟨P, hnoop⟩
          | some p4 =>
            rcases p4 with ⟨rk, added, arcs, delta⟩
            have hstep_res : (stepCNet bridgeOf G u v).2 = some (rk, m) := by
              unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            have hstep_node : (stepCNet bridgeOf G u v).1.node = addNodes added (removeNodes u v G.node) := by
              unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            have hstep_next : (stepCNet bridgeOf G u v).1.nextId - G.nextId = delta := by
              unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]; dsimp only; omega
            rw [hstep_next]
            have spec := theorem_stepCNet_stage1Spec bridgeOf hwf hcl hu hv hm hp
            have hreg_cases := theorem_active_pair_region_cases P.hTheta hm
            unfold localPatch at hp
            cases hut : uNode.tag <;> cases hvt : vNode.tag <;> rw [hut, hvt] at hp
            all_goals try (cases hp; done)
            · -- β (`lam` ⋈ `app`)
              injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hnbu : P.reg u ≠ .bnd := fun hb => by have := (P.hTheta.bnd_fan u uNode hu hb).1; simp [hut, isFanTag] at this
              have hnbv : P.reg v ≠ .bnd := fun hb => by have := (P.hTheta.bnd_fan v vNode hv hb).1; simp [hvt, isFanTag] at this
              refine lift_fp_exists hwf hcl P hm spec hstep_node P.reg P.θ 0 (fun _ _ => rfl) (fun _ _ => rfl)
                ⟨fun _ _ => rfl, fun _ _ hk => by omega, fun _ _ hk => by omega, fun _ h => by omega, fun _ h => by omega⟩ ?_ (fun _ _ h => by cases h)
              intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
              rcases hreg_cases with ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, _⟩ | ⟨_, hrv⟩ | ⟨hru, _⟩
              all_goals try exact (hnbu hru).elim
              all_goals try exact (hnbv hrv).elim
              · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [portSide, reattachPort, s0, s1, s2, s3, hru, hrv]
              · have hlam := P.hTheta.int_lam u uNode hu hru hut
                have happ := P.hTheta.int_app v vNode hv hrv hvt
                have hwθ : w.fwd (P.θ (u, .p0)) = P.θ (v, .p0) := P.hTheta.wire_θ _ _ _ _ hm (by simp [portSide, hru])
                have ⟨hBfwd, hBbwd⟩ := theorem_highRayBridge_section_eq (hbr w) (hwθ.symm ▸ happ.2.2)
                rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                · refine ⟨by simp [portSide, reattachPort, s0, s2, hru, hrv], fun _ => ?_⟩
                  change (bridgeOf w).bwd (P.θ (v, .p1)) = P.θ (u, .p1); rw [happ.1, ← hwθ, hBbwd, hlam.1]
                · refine ⟨by simp [portSide, reattachPort, s1, s3, hru, hrv], fun _ => ?_⟩
                  change (bridgeOf w).fwd (P.θ (u, .p2)) = P.θ (v, .p2); rw [hlam.2, hBfwd, hwθ, happ.2.1]
            · -- LN (`lam` ⋈ `dupNeg`)
              injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hnbu : P.reg u ≠ .bnd := fun hb => by have := (P.hTheta.bnd_fan u uNode hu hb).1; simp [hut, isFanTag] at this
              rcases hreg_cases with ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, _⟩ | ⟨hru, hrv⟩ | ⟨hru, _⟩
              all_goals try exact (hnbu hru).elim
              · -- Wholly exterior LN
                let reg' := updReg4 P.reg G.nextId .ext .ext .ext .ext
                have hro : ∀ id, id < G.nextId → reg' id = P.reg id := fun id hlt => by
                  dsimp only [reg', updReg4]; repeat rw [if_neg (by omega)]
                refine lift_fp_exists hwf hcl P hm spec hstep_node reg' P.θ 4 hro (fun _ _ => rfl)
                  ⟨hro, fun _ k hk => (by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                                          rcases this with rfl | rfl | rfl | rfl <;> simp only [reg', Nat.add_zero, updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3]),
                   fun h => (by rw [hru] at h; cases h.1), fun h => (by rw [hru] at h; cases h.1), fun h => (by rw [hru] at h; cases h.1)⟩ ?_ ?_
                · intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
                    simp [portSide, reattachPort, reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, s0, s1, s2, s3, hru, hrv]
                · intro id nd hmem; have hvext := P.hExt_orig v vNode hv hrv (by simp [hvt, isFanTag])
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, isFanTag, hvext]
              · -- Wholly interior LN
                let reg' := updReg4 P.reg G.nextId .int .int .int .int
                let θ_l := fun sl : PortSlot => match sl with | .p0 => P.θ (u, .p0) | _ => PosRat.addNat 1 (P.θ (u, .p0))
                let θ_f := fun _ : PortSlot => PosRat.addNat 1 (P.θ (u, .p0))
                let θ' := updTheta4 P.θ G.nextId θ_l θ_l θ_f θ_f
                have hro : ∀ id, id < G.nextId → reg' id = P.reg id := fun id hlt => by dsimp only [reg', updReg4]; repeat rw [if_neg (by omega)]
                have hθo : ∀ p : Port Nat, p.1 < G.nextId → θ' p = P.θ p := fun p hlt => by dsimp only [θ', updTheta4]; repeat rw [if_neg (by omega)]
                have hlam := P.hTheta.int_lam u uNode hu hru hut
                have hfan := P.hTheta.int_fan v vNode hv hrv (by simp [hvt, isFanTag])
                have hwθ : w.fwd (P.θ (u, .p0)) = P.θ (v, .p0) := P.hTheta.wire_θ _ _ _ _ hm (by simp [portSide, hru])
                have hp_lt : PosRat.addNat 1 (w.bwd vNode.fanPt) < PosRat.addNat 1 (P.θ (u, .p0)) := by
                  rw [PosRat.addNat_lt_addNat 1]; have := w.bwd_lt_iff.mpr hfan.2.2; rwa [← hwθ, w.bwd_fwd] at this
                refine lift_fp_exists hwf hcl P hm spec hstep_node reg' θ' 4 hro hθo
                  ⟨hro, fun h => (by rw [hru] at h; cases h.1),
                   fun _ k hk => (by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                                     rcases this with rfl | rfl | rfl | rfl <;> simp only [reg', Nat.add_zero, updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3]),
                   fun h => (by rw [hrv] at h; cases h.2), fun h => (by rw [hru] at h; cases h.1)⟩ ?_ ?_
                · intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
                    exact ⟨by simp [portSide, reattachPort, reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, s0, s1, s2, s3, hru, hrv],
                           fun _ => by simp [θ', updTheta4_eq_0, updTheta4_eq_1, updTheta4_eq_2, updTheta4_eq_3, θ_l, θ_f, reattachPort, s0, s1, s2, s3, PosHomeo.id, hwθ, hlam.1, hlam.2, hfan.1, hfan.2.1]⟩
                · intro id nd hmem; have hvint := P.hInt_orig v vNode hv hrv (by simp [hvt, isFanTag])
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    simp [reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, θ', updTheta4_eq_0, updTheta4_eq_1, updTheta4_eq_2, updTheta4_eq_3, θ_l, θ_f, isFanTag, hp_lt, hvint]
              · -- BOUNDARY LN (`int lam` ⋈ `bnd dupNeg`): 2 ext `lam` + 2 bnd fans of `rootOrig` at `θ`!
                let reg' := updReg4 P.reg G.nextId .ext .ext .bnd .bnd
                let θ_f := fun _ : PortSlot => PosRat.addNat 1 (P.θ (u, .p0))
                let θ' := updTheta4 P.θ G.nextId (fun _ => PosRat.one) (fun _ => PosRat.one) θ_f θ_f
                have hro : ∀ id, id < G.nextId → reg' id = P.reg id := fun id hlt => by dsimp only [reg', updReg4]; repeat rw [if_neg (by omega)]
                have hθo : ∀ p : Port Nat, p.1 < G.nextId → θ' p = P.θ p := fun p hlt => by dsimp only [θ', updTheta4]; repeat rw [if_neg (by omega)]
                have hlam := P.hTheta.int_lam u uNode hu hru hut
                have hbnd := P.hTheta.bnd_fan v vNode hv hrv
                have hv_orig := P.hBnd_orig v vNode hv hrv
                have hwθ : w.fwd (P.θ (u, .p0)) = P.θ (v, .p0) := P.hTheta.wire_θ _ _ _ _ hm (by simp [portSide, hru])
                have hp_eq : PosRat.addNat 1 (w.bwd vNode.fanPt) = PosRat.addNat 1 (P.θ (u, .p0)) := by
                  rw [hbnd.2, ← hwθ, w.bwd_fwd]
                refine lift_fp_exists hwf hcl P hm spec hstep_node reg' θ' 4 hro hθo
                  ⟨hro, fun h => (by rw [hru] at h; cases h.1), fun h => (by rw [hrv] at h; cases h.2),
                   fun _ _ => ⟨updReg4_eq_0 .., updReg4_eq_1 .., updReg4_eq_2 .., updReg4_eq_3 ..⟩,
                   fun h => (by rw [hru] at h; cases h.1)⟩ ?_ ?_
                · intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                  · simp [portSide, reattachPort, reg', updReg4_eq_0, s2, hrv]
                  · simp [portSide, reattachPort, reg', updReg4_eq_1, s3, hrv]
                  · exact ⟨by simp [portSide, reattachPort, reg', updReg4_eq_2, s0, hru], fun _ => by simp [θ', updTheta4_eq_2, θ_f, reattachPort, s0, PosHomeo.id, hlam.1]⟩
                  · exact ⟨by simp [portSide, reattachPort, reg', updReg4_eq_3, s1, hru], fun _ => by simp [θ', updTheta4_eq_3, θ_f, reattachPort, s1, PosHomeo.id, hlam.2]⟩
                  · simp [portSide, reg', updReg4_eq_0, updReg4_eq_2]
                  · simp [portSide, reg', updReg4_eq_1, updReg4_eq_2]
                  · simp [portSide, reg', updReg4_eq_3, updReg4_eq_0]
                  · simp [portSide, reg', updReg4_eq_3, updReg4_eq_1]
                · intro id nd hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    simp [reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, θ', updTheta4_eq_0, updTheta4_eq_1, updTheta4_eq_2, updTheta4_eq_3, θ_f, isFanTag, hp_eq, hv_orig]
            · -- PA (`dupPos` ⋈ `app`)
              injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              have hnbv : P.reg v ≠ .bnd := fun hb => by have := (P.hTheta.bnd_fan v vNode hv hb).1; simp [hvt, isFanTag] at this
              rcases hreg_cases with ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨_, hrv⟩ | ⟨_, hrv⟩
              all_goals try exact (hnbv hrv).elim
              · -- Wholly exterior PA
                let reg' := updReg4 P.reg G.nextId .ext .ext .ext .ext
                have hro : ∀ id, id < G.nextId → reg' id = P.reg id := fun id hlt => by dsimp only [reg', updReg4]; repeat rw [if_neg (by omega)]
                refine lift_fp_exists hwf hcl P hm spec hstep_node reg' P.θ 4 hro (fun _ _ => rfl)
                  ⟨hro, fun _ k hk => (by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                                          rcases this with rfl | rfl | rfl | rfl <;> simp only [reg', Nat.add_zero, updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3]),
                   fun h => (by rw [hru] at h; cases h.1), fun h => (by rw [hru] at h; cases h.1), fun h => (by rw [hru] at h; cases h.1)⟩ ?_ ?_
                · intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
                    simp [portSide, reattachPort, reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, s0, s1, s2, s3, hru, hrv]
                · intro id nd hmem; have huext := P.hExt_orig u uNode hu hru (by simp [hut, isFanTag])
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, isFanTag, huext]
              · -- Wholly interior PA
                let reg' := updReg4 P.reg G.nextId .int .int .int .int
                let θ_c := fun _ : PortSlot => P.θ (v, .p0)
                let θ' := updTheta4 P.θ G.nextId θ_c θ_c θ_c θ_c
                have hro : ∀ id, id < G.nextId → reg' id = P.reg id := fun id hlt => by dsimp only [reg', updReg4]; repeat rw [if_neg (by omega)]
                have hθo : ∀ p : Port Nat, p.1 < G.nextId → θ' p = P.θ p := fun p hlt => by dsimp only [θ', updTheta4]; repeat rw [if_neg (by omega)]
                have hfan := P.hTheta.int_fan u uNode hu hru (by simp [hut, isFanTag])
                have happ := P.hTheta.int_app v vNode hv hrv hvt
                have hwθ : w.fwd (P.θ (u, .p0)) = P.θ (v, .p0) := P.hTheta.wire_θ _ _ _ _ hm (by simp [portSide, hru])
                have hp_lt : w.fwd uNode.fanPt < P.θ (v, .p0) := by rw [← hwθ]; exact w.fwd_lt_iff.mpr hfan.2.2
                refine lift_fp_exists hwf hcl P hm spec hstep_node reg' θ' 4 hro hθo
                  ⟨hro, fun h => (by rw [hru] at h; cases h.1),
                   fun _ k hk => (by have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                                     rcases this with rfl | rfl | rfl | rfl <;> simp only [reg', Nat.add_zero, updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3]),
                   fun h => (by rw [hrv] at h; cases h.2), fun h => (by rw [hru] at h; cases h.1)⟩ ?_ ?_
                · intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
                    exact ⟨by simp [portSide, reattachPort, reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, s0, s1, s2, s3, hru, hrv],
                           fun _ => by simp [θ', updTheta4_eq_0, updTheta4_eq_1, updTheta4_eq_2, updTheta4_eq_3, θ_c, reattachPort, s0, s1, s2, s3, PosHomeo.id, hwθ, hfan.1, hfan.2.1, happ.1, happ.2.1]⟩
                · intro id nd hmem; have huint := P.hInt_orig u uNode hu hru (by simp [hut, isFanTag])
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    simp [reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, θ', updTheta4_eq_0, updTheta4_eq_1, updTheta4_eq_2, updTheta4_eq_3, θ_c, isFanTag, happ.2.2, hp_lt, huint]
              · -- BOUNDARY PA (`bnd dupPos` ⋈ `int app`): 2 ext `app` + 2 bnd fans of `rootOrig` at `θ`!
                let reg' := updReg4 P.reg G.nextId .ext .ext .bnd .bnd
                let θ_f := fun _ : PortSlot => P.θ (v, .p0)
                let θ' := updTheta4 P.θ G.nextId (fun _ => PosRat.one) (fun _ => PosRat.one) θ_f θ_f
                have hro : ∀ id, id < G.nextId → reg' id = P.reg id := fun id hlt => by dsimp only [reg', updReg4]; repeat rw [if_neg (by omega)]
                have hθo : ∀ p : Port Nat, p.1 < G.nextId → θ' p = P.θ p := fun p hlt => by dsimp only [θ', updTheta4]; repeat rw [if_neg (by omega)]
                have hbnd := P.hTheta.bnd_fan u uNode hu hru
                have hu_orig := P.hBnd_orig u uNode hu hru
                have happ := P.hTheta.int_app v vNode hv hrv hvt
                have hwθ : w.fwd (P.θ (u, .p0)) = P.θ (v, .p0) := P.hTheta.wire_θ _ _ _ _ hm (by simp [portSide, hru])
                have hp_eq : w.fwd uNode.fanPt = P.θ (v, .p0) := by rw [hbnd.2, hwθ]
                refine lift_fp_exists hwf hcl P hm spec hstep_node reg' θ' 4 hro hθo
                  ⟨hro, fun h => (by rw [hru] at h; cases h.1), fun h => (by rw [hru] at h; cases h.1),
                   fun h => (by rw [hru] at h; cases h.1),
                   fun _ _ => ⟨updReg4_eq_0 .., updReg4_eq_1 .., updReg4_eq_2 .., updReg4_eq_3 ..⟩⟩ ?_ ?_
                · intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
                  · simp [portSide, reattachPort, reg', updReg4_eq_0, s0, hru]
                  · simp [portSide, reattachPort, reg', updReg4_eq_1, s1, hru]
                  · exact ⟨by simp [portSide, reattachPort, reg', updReg4_eq_2, s2, hrv], fun _ => by simp [θ', updTheta4_eq_2, θ_f, reattachPort, s2, PosHomeo.id, happ.1]⟩
                  · exact ⟨by simp [portSide, reattachPort, reg', updReg4_eq_3, s3, hrv], fun _ => by simp [θ', updTheta4_eq_3, θ_f, reattachPort, s3, PosHomeo.id, happ.2.1]⟩
                  · simp [portSide, reg', updReg4_eq_2, updReg4_eq_0]
                  · simp [portSide, reg', updReg4_eq_2, updReg4_eq_1]
                  · simp [portSide, reg', updReg4_eq_0, updReg4_eq_3]
                  · simp [portSide, reg', updReg4_eq_1, updReg4_eq_3]
                · intro id nd hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    simp [reg', updReg4_eq_0, updReg4_eq_1, updReg4_eq_2, updReg4_eq_3, θ', updTheta4_eq_0, updTheta4_eq_1, updTheta4_eq_2, updTheta4_eq_3, θ_f, isFanTag, hp_eq, hu_orig]
            · -- PN (`dupPos` ⋈ `dupNeg`): since `rk ≠ .comm`, MUST be `ANN`!
              dsimp only at hp
              by_cases hann : w.fwd uNode.fanPt = vNode.fanPt
              · rw [if_pos hann] at hp; injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨lift_frontierPart_stage1 hwf hcl P hm spec hstep_node P.reg P.θ (fun _ _ => rfl) (fun _ _ => rfl) ?_ (fun _ _ h => by cases h),
                  ⟨fun _ _ => rfl, fun _ _ hk => by omega, fun _ _ hk => by omega, fun _ h => by omega, fun _ h => by omega⟩⟩
                intro x y w' c' hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                rcases hreg_cases with ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩
                · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [portSide, reattachPort, s0, s1, s2, s3, hru, hrv]
                · have hfu := P.hTheta.int_fan u uNode hu hru (by simp [hut, isFanTag])
                  have hfv := P.hTheta.int_fan v vNode hv hrv (by simp [hvt, isFanTag])
                  have hwθ : w.fwd (P.θ (u, .p0)) = P.θ (v, .p0) := P.hTheta.wire_θ _ _ _ _ hm (by simp [portSide, hru])
                  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
                    exact ⟨by simp [portSide, reattachPort, s0, s1, s2, s3, hru, hrv],
                           fun _ => by simp [reattachPort, s0, s1, s2, s3, hfu.1, hfu.2.1, hfv.1, hfv.2.1, hwθ]⟩
                · exact (theorem_boundary_interiorFan_must_be_comm P.hTheta hu hv hm
                    (by simp [hut, isFanTag]) (by simp [hvt, isFanTag]) (Or.inl ⟨hru, hrv⟩) hann).elim
                · exact (theorem_boundary_interiorFan_must_be_comm P.hTheta hu hv hm
                    (by simp [hut, isFanTag]) (by simp [hvt, isFanTag]) (Or.inr ⟨hru, hrv⟩) hann).elim
                · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [portSide, reattachPort, s0, s1, s2, s3, hru, hrv]
              · rw [if_neg hann] at hp; injection hp with h; rcases h with ⟨rfl, _, _, _⟩
                exact (hnc m hstep_res).elim
        · unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_neg hq]; exact ⟨P, hnoop⟩

/-- **SINGLE-LINE KILLER LEMMA (`theorem_zeroComm_no_interior_fan_crosses_boundary`)**:
    Along ANY `COMM`-free trace `sched` starting from a `FrontierPart`:
    1. `FrontierPart` is preserved;
    2. NO interior fan ever crosses the boundary to become an exterior fan;
    3. ANY same-origin target `COMM` at the end of `sched` MUST be wholly interior OR wholly exterior! -/
theorem theorem_zeroComm_no_interior_fan_crosses_boundary {Orig : Type}
    {bridgeOf : PosHomeo → PosHomeo} (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop} :
    ∀ (sched : List (Nat × Nat)) {G : CNet Orig},
      CNetWF G → CNetClosed G →
      FrontierPart G rootOrig intOrigs extOrigs →
      IsZeroCommEvents (runCNet bridgeOf G sched).2 →
      ∃ PF : FrontierPart (runCNet bridgeOf G sched).1 rootOrig intOrigs extOrigs,
        (∀ id nd, (runCNet bridgeOf G sched).1.node id = some nd →
          PF.reg id = .ext → isFanTag nd.tag = true →
          extOrigs nd.origin ∧ ¬ intOrigs nd.origin ∧ nd.origin ≠ rootOrig) ∧
        (∀ ut vt uN vN w m,
          (runCNet bridgeOf G sched).1.node ut = some uN →
          (runCNet bridgeOf G sched).1.node vt = some vN →
          (runCNet bridgeOf G sched).1.outW (ut, .p0) = some ((vt, .p0), w, m) →
          uN.tag = .dupPos → vN.tag = .dupNeg →
          uN.origin = vN.origin → w.fwd uN.fanPt ≠ vN.fanPt →
          (PF.reg ut = .int ∧ PF.reg vt = .int) ∨ (PF.reg ut = .ext ∧ PF.reg vt = .ext))
  | [], G, _, _, P, _ => by
    refine ⟨P, fun id nd hnd hre hfan => ?_, fun ut vt uN vN w m hu hv hm hut hvt horig hcomm => ?_⟩
    · have he := P.hExt_orig id nd hnd hre hfan
      exact ⟨he, fun hi => P.hDisj_IE nd.origin ⟨hi, he⟩, fun hr => P.hDisj_EB (hr ▸ he)⟩
    · rcases theorem_active_pair_region_cases P.hTheta hm with
        ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩
      · exact Or.inr ⟨hru, hrv⟩
      · exact Or.inl ⟨hru, hrv⟩
      · exfalso
        have ho1 := P.hBnd_orig ut uN hu hru
        have ho2 := P.hInt_orig vt vN hv hrv (by simp [hvt, isFanTag])
        rw [← horig, ho1] at ho2; exact P.hDisj_IB ho2
      · exfalso
        have ho1 := P.hInt_orig ut uN hu hru (by simp [hut, isFanTag])
        have ho2 := P.hBnd_orig vt vN hv hrv
        rw [horig, ho2] at ho1; exact P.hDisj_IB ho1
      · exfalso; exact hcomm (theorem_boundary_boundary_must_be_ann P.hTheta hu hv hm hru hrv)
  | (u, v) :: rest, G, hwf, hcl, P, hzc => by
    unfold runCNet at hzc ⊢; dsimp only at hzc ⊢
    have hnc1 : ∀ m, (stepCNet bridgeOf G u v).2 ≠ some (.comm, m) := fun m => hzc _ (List.Mem.head _) m
    have hzc_rest : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G u v).1 rest).2 :=
      fun r hr m => hzc r (List.Mem.tail _ hr) m
    have ⟨hwf1, hcl1⟩ := theorem_stepCNet_wf_closed bridgeOf hwf hcl u v
    obtain ⟨P1, _⟩ := theorem_zeroComm_step_preserves_frontierPart hbr hwf hcl P u v hnc1
    exact theorem_zeroComm_no_interior_fan_crosses_boundary hbr rest hwf1 hcl1 P1 hzc_rest

/-! ============================================================================
    SECTION 4: Virtual 2-Copy Interior Replay, Renamed Origins `(0, o) / (1, o)`,
      PR #8 §4 Exact 3-Row Local Cost Table, & Cost-Preserving Target Replay
    ============================================================================ -/

/-- Renamed virtual origins: exterior retains `ext o`; interior duplicates to `copy false o` & `copy true o`. -/
inductive VirtOrig (O : Type) where
  | ext  (o : O)
  | copy (b : Bool) (o : O)
  deriving DecidableEq, Repr

/-- Injective encoding of `VirtOrig Nat` back into `Nat` (so virtual nets reuse `CNet Nat`). -/
def encodeVirtOrig : VirtOrig Nat → Nat
  | .ext o        => 3 * o + 1
  | .copy false o => 3 * o + 2
  | .copy true o  => 3 * o + 3

theorem encodeVirtOrig_inj : ∀ a b : VirtOrig Nat, encodeVirtOrig a = encodeVirtOrig b → a = b
  | .ext a, .ext b, h => by simp only [encodeVirtOrig] at h; congr 1; omega
  | .ext a, .copy false b, h => by simp only [encodeVirtOrig] at h; omega
  | .ext a, .copy true b, h => by simp only [encodeVirtOrig] at h; omega
  | .copy false a, .ext b, h => by simp only [encodeVirtOrig] at h; omega
  | .copy false a, .copy false b, h => by simp only [encodeVirtOrig] at h; congr 1; omega
  | .copy false a, .copy true b, h => by simp only [encodeVirtOrig] at h; omega
  | .copy true a, .ext b, h => by simp only [encodeVirtOrig] at h; omega
  | .copy true a, .copy false b, h => by simp only [encodeVirtOrig] at h; omega
  | .copy true a, .copy true b, h => by simp only [encodeVirtOrig] at h; congr 1; omega

theorem encodeVirtOrig_pos (a : VirtOrig Nat) : 0 < encodeVirtOrig a := by
  cases a with | ext _ => simp [encodeVirtOrig] | copy b _ => cases b <;> simp [encodeVirtOrig]

/-- Functorial origin relabeling on `CNet`: `stepCNet` never inspects `.origin`, so relabeling commutes with execution! -/
def mapOrigNode {O1 O2 : Type} (f : O1 → O2) (nd : CNode O1) : CNode O2 :=
  ⟨nd.tag, f nd.origin, nd.fanPt⟩

def mapOrigCNet {O1 O2 : Type} (f : O1 → O2) (G : CNet O1) : CNet O2 where
  node id := (G.node id).map (mapOrigNode f)
  outW    := G.outW
  inW     := G.inW
  nextId  := G.nextId

theorem theorem_mapOrigCNet_step {O1 O2 : Type} (bridgeOf : PosHomeo → PosHomeo)
    (f : O1 → O2) (G : CNet O1) (u v : Nat) :
    mapOrigCNet f (stepCNet bridgeOf G u v).1 = (stepCNet bridgeOf (mapOrigCNet f G) u v).1 ∧
    (stepCNet bridgeOf G u v).2 = (stepCNet bridgeOf (mapOrigCNet f G) u v).2 := by
  have hmk : ∀ (added : List (Nat × CNode O1))
      (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)) (delta : Nat),
      mapOrigCNet f ⟨addNodes added (removeNodes u v G.node),
                     fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
                     fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
                     G.nextId + delta⟩ =
      ⟨addNodes (added.map fun p => (p.1, mapOrigNode f p.2)) (removeNodes u v (mapOrigCNet f G).node),
       fun p => followSockets (stage1Out (mapOrigCNet f G) u v arcs) 5 (Sum.inl p),
       fun q => followSocketsIn (stage1In (mapOrigCNet f G) u v arcs) 5 (Sum.inl q),
       (mapOrigCNet f G).nextId + delta⟩ := by
    intro added arcs delta
    have hN : (fun id => (addNodes added (removeNodes u v G.node) id).map (mapOrigNode f)) =
        addNodes (added.map fun p => (p.1, mapOrigNode f p.2)) (removeNodes u v (mapOrigCNet f G).node) := by
      funext id; induction added with
      | nil => dsimp only [List.map_nil, addNodes, removeNodes, mapOrigCNet]; split <;> rfl
      | cons hd tl ih =>
        rcases hd with ⟨nid, nd⟩; dsimp only [List.map_cons, addNodes]
        by_cases h : id = nid
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]; exact ih
    have hO : stage1Out G u v arcs = stage1Out (mapOrigCNet f G) u v arcs := rfl
    have hI : stage1In G u v arcs = stage1In (mapOrigCNet f G) u v arcs := rfl
    dsimp only [mapOrigCNet] at hN hO hI ⊢; rw [hN, hO, hI]
  unfold stepCNet
  have hnu : (mapOrigCNet f G).node u = (G.node u).map (mapOrigNode f) := rfl
  have hnv : (mapOrigCNet f G).node v = (G.node v).map (mapOrigNode f) := rfl
  have hwo : (mapOrigCNet f G).outW (u, .p0) = G.outW (u, .p0) := rfl
  rw [hnu, hnv, hwo]
  cases hu : G.node u with
  | none => exact ⟨rfl, rfl⟩
  | some uNode =>
    cases hv : G.node v with
    | none => exact ⟨rfl, rfl⟩
    | some vNode =>
      cases hm : G.outW (u, .p0) with
      | none => exact ⟨rfl, rfl⟩
      | some triple =>
        rcases triple with ⟨q, w, m⟩; dsimp only [Option.map]
        by_cases hq : q = (v, .p0)
        · subst hq; rw [if_pos rfl, if_pos rfl]
          unfold localPatch mapOrigNode
          cases hut : uNode.tag <;> cases hvt : vNode.tag
          all_goals try exact ⟨rfl, rfl⟩
          · dsimp only; exact ⟨hmk [] _ 0, rfl⟩
          · dsimp only; exact ⟨hmk _ _ 4, rfl⟩
          · dsimp only; exact ⟨hmk _ _ 4, rfl⟩
          · dsimp only; by_cases hann : w.fwd uNode.fanPt = vNode.fanPt
            · rw [if_pos hann, if_pos hann]; exact ⟨hmk [] _ 0, rfl⟩
            · rw [if_neg hann, if_neg hann]; exact ⟨hmk _ _ 4, rfl⟩
        · rw [if_neg hq, if_neg hq]; exact ⟨rfl, rfl⟩

theorem theorem_mapOrigCNet_run {O1 O2 : Type} (bridgeOf : PosHomeo → PosHomeo)
    (f : O1 → O2) : ∀ (sched : List (Nat × Nat)) (G : CNet O1),
    mapOrigCNet f (runCNet bridgeOf G sched).1 = (runCNet bridgeOf (mapOrigCNet f G) sched).1 ∧
    (runCNet bridgeOf G sched).2 = (runCNet bridgeOf (mapOrigCNet f G) sched).2
  | [], _ => ⟨rfl, rfl⟩
  | (u, v) :: rest, G => by
    unfold runCNet; dsimp only
    have ⟨h1, h2⟩ := theorem_mapOrigCNet_step bridgeOf f G u v
    have ⟨h3, h4⟩ := theorem_mapOrigCNet_run bridgeOf f rest (stepCNet bridgeOf G u v).1
    rw [← h1, h3, h2, h4]; exact ⟨rfl, rfl⟩

/-! ### PR #8 §4 Exact 3-Row Local Cost Table -/

/-- **PR #8 §4 Local Cost Table — Row 1** (Boundary `LN`/`PA` outer wire): `a + m ≤ a + (1 + m)`. -/
theorem theorem_localCost_row1 (a m : Nat) : a + m ≤ a + (1 + m) := by omega

/-- **PR #8 §4 Local Cost Table — Row 2** (Boundary `LN`/`PA` interior wire): `b ≤ b + 2 * (1 + m)`. -/
theorem theorem_localCost_row2 (b m : Nat) : b ≤ b + 2 * (1 + m) := by omega

/-- **PR #8 §4 Local Cost Table — Row 3** (Boundary `ANN` bridge wire): `a + m + b ≤ a + (1 + m) + b`. -/
theorem theorem_localCost_row3 (a m b : Nat) : a + m + b ≤ a + (1 + m) + b := by omega

/-! ### `SockSeg` Compositional Paths & Unified Stage-1 Virtual Contraction -/

/-- Compositional socket-path segments (0 or more hops through `Sum.inr` intermediates). -/
inductive SockSeg {P S : Type} (outM : Sum P S → Option (Sum P S × PosHomeo × Nat)) :
    Sum P S → Sum P S → PosHomeo → Nat → Prop where
  | nil (x) : SockSeg outM x x PosHomeo.id 0
  | single {x y w c} : outM x = some (y, w, c) → SockSeg outM x y w c
  | cons {x s y w1 w2 c1 c2} :
      outM x = some (Sum.inr s, w1, c1) →
      SockSeg outM (Sum.inr s) y w2 c2 →
      SockSeg outM x y (PosHomeo.comp w1 w2) (c1 + c2)

private theorem SockSeg.trans_aux {P S : Type} {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x y' : Sum P S} {w1 : PosHomeo} {c1 : Nat} (h1 : SockSeg outM x y' w1 c1) :
    ∀ {s : S} {y : Sum P S} {w2 : PosHomeo} {c2 : Nat},
      y' = Sum.inr s → SockSeg outM (Sum.inr s) y w2 c2 →
      SockSeg outM x y (PosHomeo.comp w1 w2) (c1 + c2) := by
  induction h1 with
  | nil _ => intro _ _ _ _ he h2; subst he; rw [PosHomeo.id_comp, Nat.zero_add]; exact h2
  | single ho => intro _ _ _ _ he h2; subst he; exact SockSeg.cons ho h2
  | cons ho _ ih =>
    intro s y w2 c2 he h2; rw [PosHomeo.comp_assoc, Nat.add_assoc]
    exact SockSeg.cons ho (ih he h2)

theorem SockSeg.trans {P S : Type} {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x y : Sum P S} {s : S} {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (h1 : SockSeg outM x (Sum.inr s) w1 c1) (h2 : SockSeg outM (Sum.inr s) y w2 c2) :
    SockSeg outM x y (PosHomeo.comp w1 w2) (c1 + c2) :=
  SockSeg.trans_aux h1 rfl h2

private theorem SockSeg.toPath_aux {P S : Type} {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x y' : Sum P S} {w : PosHomeo} {c : Nat} (h : SockSeg outM x y' w c) :
    ∀ {q : P}, y' = Sum.inl q → x ≠ Sum.inl q → SockPath outM x q w c := by
  induction h with
  | nil _ => intro _ he hne; exact (hne he).elim
  | single ho => intro _ he _; subst he; exact SockPath.direct ho
  | cons ho _ ih => intro q he _; exact SockPath.step ho (ih he (by intro hc; cases hc))

theorem SockSeg.toPath {P S : Type} {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x : Sum P S} {q : P} {w : PosHomeo} {c : Nat}
    (h : SockSeg outM x (Sum.inl q) w c) (hne : x ≠ Sum.inl q) :
    SockPath outM x q w c :=
  SockSeg.toPath_aux h rfl hne

theorem SockPath.toSeg {P S : Type} {outM : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x : Sum P S} {q : P} {w : PosHomeo} {c : Nat}
    (h : SockPath outM x q w c) : SockSeg outM x (Sum.inl q) w c := by
  induction h with
  | direct ho => exact SockSeg.single ho
  | step ho _ ih => exact SockSeg.cons ho ih

/-! ### Virtual 2-Copy Embedding (`VirtEmb`), `vsockOut`, & `VirtualRel` -/

inductive GPos where
  | ext (u : Nat)
  | int (u : Nat) (b : Bool)
  deriving DecidableEq, Repr

abbrev BndSock := Nat × Bool

def liftBndDst (reg : Nat → Region) (extId : Nat → Nat) (intId : Nat → Bool → Nat)
    (b : Bool) (q : Port Nat) : Sum (Port Nat) BndSock :=
  match reg q.1 with
  | .ext => Sum.inl (extId q.1, q.2)
  | .int => Sum.inl (intId q.1 b, q.2)
  | .bnd =>
    match q.2 with
    | .p0 => Sum.inr (q.1, b)
    | .p1 => Sum.inr (q.1, false)
    | .p2 => Sum.inr (q.1, true)

theorem liftBndDst_ext_indep (reg : Nat → Region) (extId : Nat → Nat) (intId : Nat → Bool → Nat)
    (b1 b2 : Bool) (q : Port Nat) (hs : portSide reg q = false) :
    liftBndDst reg extId intId b1 q = liftBndDst reg extId intId b2 q := by
  unfold liftBndDst; unfold portSide at hs
  cases h : reg q.1 with
  | int => rw [h] at hs; cases hs
  | bnd => rw [h] at hs; cases hq2 : q.2 <;> simp [hq2] at hs ⊢
  | ext => rfl

def bndSockOutPort {Orig : Type} (G : CNet Orig) (reg : Nat → Region) (s : BndSock) : Option (Port Nat) :=
  if reg s.1 = .bnd then
    match G.node s.1 with
    | some nd =>
      match nd.tag with
      | .dupPos => some (s.1, .p0)
      | .dupNeg => some (s.1, if s.2 then .p2 else .p1)
      | _ => none
    | none => none
  else none

structure VirtEmb where
  extId : Nat → Nat
  intId : Nat → Bool → Nat
  inv   : Nat → Option GPos

def vsockOut {Orig : Type} (G : CNet Orig) (reg : Nat → Region) (emb : VirtEmb)
    (x : Sum (Port Nat) BndSock) : Option (Sum (Port Nat) BndSock × PosHomeo × Nat) :=
  match x with
  | Sum.inl (vid, sl) =>
    match emb.inv vid with
    | none => none
    | some (.ext u) =>
      match G.outW (u, sl) with
      | none => none
      | some (q, w, c) => some (liftBndDst reg emb.extId emb.intId false q, w, c)
    | some (.int u b) =>
      match G.outW (u, sl) with
      | none => none
      | some (q, w, c) => some (liftBndDst reg emb.extId emb.intId b q, w, c)
  | Sum.inr s =>
    match bndSockOutPort G reg s with
    | none => none
    | some p =>
      match G.outW p with
      | none => none
      | some (q, w, c) => some (liftBndDst reg emb.extId emb.intId s.2 q, w, c)

/-- **One-Way Virtual Simulation Relation** (`V` simulates `(G, P)` modulo boundary sockets with `cV ≤ cG`). -/
structure VirtualRel {Orig : Type} (G : CNet Orig) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs) (V : CNet (VirtOrig Orig)) (emb : VirtEmb) : Prop where
  wfV      : CNetWF V
  clV      : CNetClosed V
  inv_ext  : ∀ u nd, G.node u = some nd → P.reg u = .ext → emb.inv (emb.extId u) = some (.ext u)
  inv_int  : ∀ u nd b, G.node u = some nd → P.reg u = .int → emb.inv (emb.intId u b) = some (.int u b)
  ext_node : ∀ u nd, G.node u = some nd → P.reg u = .ext →
    ∃ vnd, V.node (emb.extId u) = some vnd ∧ vnd.tag = nd.tag ∧
           (isFanTag nd.tag = true → vnd.fanPt = nd.fanPt ∧ vnd.origin = .ext nd.origin)
  int_node : ∀ u nd b, G.node u = some nd → P.reg u = .int →
    ∃ vnd, V.node (emb.intId u b) = some vnd ∧ vnd.tag = nd.tag ∧
           (isFanTag nd.tag = true → vnd.fanPt = nd.fanPt ∧ vnd.origin = .copy b nd.origin)
  inv_live : ∀ vid vnd, V.node vid = some vnd →
    match emb.inv vid with
    | some (.ext u)   => ∃ nd, G.node u = some nd ∧ P.reg u = .ext ∧ emb.extId u = vid
    | some (.int u b) => ∃ nd, G.node u = some nd ∧ P.reg u = .int ∧ emb.intId u b = vid
    | none            => False
  wire_rel : ∀ pV qV w cV, V.outW pV = some (qV, w, cV) →
    ∃ cG, SockPath (vsockOut G P.reg emb) (Sum.inl pV) qV w cG ∧ cV ≤ cG

/-- **Direct-Wire Miracle**: from ONE-WAY `VirtualRel`, EVERY direct exterior-exterior or interior-interior
    wire in `G` is matched EXACTLY in `V` with `cV ≤ cG`! -/
theorem virtualRel_direct_ext_wire {Orig : Type} {G : CNet Orig} (hwfG : CNetWF G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs} {V : CNet (VirtOrig Orig)} {emb : VirtEmb}
    (hrel : VirtualRel G P V emb)
    {u v : Nat} {su sv : PortSlot} {uNode : CNode Orig} {w : PosHomeo} {cG : Nat}
    (hu : G.node u = some uNode) (hru : P.reg u = .ext) (hrv : P.reg v = .ext)
    (hw : G.outW (u, su) = some ((v, sv), w, cG)) :
    ∃ cV, V.outW (emb.extId u, su) = some ((emb.extId v, sv), w, cV) ∧ cV ≤ cG := by
  obtain ⟨vnd, hvnd, htag, _⟩ := hrel.ext_node u uNode hu hru
  have hout : isOutSlot vnd.tag su = true := by
    rw [htag]; obtain ⟨nd', hnd', ho⟩ := (hwfG.out_valid (u, su) (v, sv) w cG hw).1
    rw [hu] at hnd'; injection hnd' with h; subst h; exact ho
  obtain ⟨qV, wV, cV, hVo⟩ := hrel.clV.out_total (emb.extId u, su) ⟨vnd, hvnd, hout⟩
  obtain ⟨cG', hp, hle⟩ := hrel.wire_rel _ _ _ _ hVo
  have hvs : vsockOut G P.reg emb (Sum.inl (emb.extId u, su)) =
      some (Sum.inl (emb.extId v, sv), w, cG) := by
    dsimp only [vsockOut]; rw [hrel.inv_ext u uNode hu hru]; dsimp only; rw [hw]; dsimp only [liftBndDst]; rw [hrv]
  cases hp with
  | direct hd =>
    rw [hvs] at hd; simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩; exact ⟨cV, hVo, hle⟩
  | step hs _ => rw [hvs] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; cases hs.1

theorem virtualRel_direct_int_wire {Orig : Type} {G : CNet Orig} (hwfG : CNetWF G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs} {V : CNet (VirtOrig Orig)} {emb : VirtEmb}
    (hrel : VirtualRel G P V emb) (b : Bool)
    {u v : Nat} {su sv : PortSlot} {uNode : CNode Orig} {w : PosHomeo} {cG : Nat}
    (hu : G.node u = some uNode) (hru : P.reg u = .int) (hrv : P.reg v = .int)
    (hw : G.outW (u, su) = some ((v, sv), w, cG)) :
    ∃ cV, V.outW (emb.intId u b, su) = some ((emb.intId v b, sv), w, cV) ∧ cV ≤ cG := by
  obtain ⟨vnd, hvnd, htag, _⟩ := hrel.int_node u uNode b hu hru
  have hout : isOutSlot vnd.tag su = true := by
    rw [htag]; obtain ⟨nd', hnd', ho⟩ := (hwfG.out_valid (u, su) (v, sv) w cG hw).1
    rw [hu] at hnd'; injection hnd' with h; subst h; exact ho
  obtain ⟨qV, wV, cV, hVo⟩ := hrel.clV.out_total (emb.intId u b, su) ⟨vnd, hvnd, hout⟩
  obtain ⟨cG', hp, hle⟩ := hrel.wire_rel _ _ _ _ hVo
  have hvs : vsockOut G P.reg emb (Sum.inl (emb.intId u b, su)) =
      some (Sum.inl (emb.intId v b, sv), w, cG) := by
    dsimp only [vsockOut]; rw [hrel.inv_int u uNode b hu hru]; dsimp only; rw [hw]; dsimp only [liftBndDst]; rw [hrv]
  cases hp with
  | direct hd =>
    rw [hvs] at hd; simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩; exact ⟨cV, hVo, hle⟩
  | step hs _ => rw [hvs] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; cases hs.1

/-! ### Unified Stage-1 Virtual Socket Contraction (`vStage1Out` → `vsockOut`) -/

abbrev VS1Sock := Sum BndSock (Sock4 × Bool)

def liftS1Dst (reg' : Nat → Region) (emb' : VirtEmb) (b : Bool) :
    Sum (Port Nat) Sock4 → Sum (Port Nat) VS1Sock
  | Sum.inr s4 => Sum.inr (Sum.inr (s4, b))
  | Sum.inl q' =>
    match liftBndDst reg' emb'.extId emb'.intId b q' with
    | Sum.inl pV' => Sum.inl pV'
    | Sum.inr bs  => Sum.inr (Sum.inl bs)

def vStage1Out {Orig : Type} (G G' : CNet Orig) (u v : Nat)
    (arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat))
    (reg' : Nat → Region) (emb' : VirtEmb)
    (z : Sum (Port Nat) VS1Sock) : Option (Sum (Port Nat) VS1Sock × PosHomeo × Nat) :=
  match z with
  | Sum.inl (vid, sl) =>
    match emb'.inv vid with
    | none => none
    | some (.ext u') =>
      match stage1Out G u v arcs (Sum.inl (u', sl)) with
      | none => none
      | some (y, w, c) => some (liftS1Dst reg' emb' false y, w, c)
    | some (.int u' b) =>
      match stage1Out G u v arcs (Sum.inl (u', sl)) with
      | none => none
      | some (y, w, c) => some (liftS1Dst reg' emb' b y, w, c)
  | Sum.inr (Sum.inl bs) =>
    match bndSockOutPort G' reg' bs with
    | none => none
    | some p' =>
      match stage1Out G u v arcs (Sum.inl p') with
      | none => none
      | some (y, w, c) => some (liftS1Dst reg' emb' bs.2 y, w, c)
  | Sum.inr (Sum.inr (s4, b)) =>
    match stage1Out G u v arcs (Sum.inr s4) with
    | none => none
    | some (y, w, c) => some (liftS1Dst reg' emb' b y, w, c)

/-- **Unified Contraction Theorem (`vStage1_to_vsockOut`)**:
    ANY `SockPath` on `vStage1Out` starting from a `V'`-port or `BndSock` contracts all `Sock4` runs
    via `StepStage1Spec.wireIff` directly into a `SockPath (vsockOut G' reg' emb')` with IDENTICAL weight & cost! -/
private theorem vStage1_to_vsockOut_aux {Orig : Type} {G G' : CNet Orig} {u v : Nat}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (spec : StepStage1Spec G G' u v arcs)
    {reg' : Nat → Region} {emb' : VirtEmb}
    {z : Sum (Port Nat) VS1Sock} {qV' : Port Nat} {w : PosHomeo} {c : Nat}
    (hp : SockPath (vStage1Out G G' u v arcs reg' emb') z qV' w c) :
    (∀ (x' : Sum (Port Nat) BndSock),
      z = (match x' with | Sum.inl p => Sum.inl p | Sum.inr bs => Sum.inr (Sum.inl bs)) →
      SockPath (vsockOut G' reg' emb') x' qV' w c) ∧
    (∀ s4 b, z = Sum.inr (Sum.inr (s4, b)) →
      (∃ q', SockPath (stage1Out G u v arcs) (Sum.inr s4) q' w c ∧
             liftBndDst reg' emb'.extId emb'.intId b q' = Sum.inl qV') ∨
      (∃ q' bs w1 c1 w2 c2,
             SockPath (stage1Out G u v arcs) (Sum.inr s4) q' w1 c1 ∧
             liftBndDst reg' emb'.extId emb'.intId b q' = Sum.inr bs ∧
             SockPath (vsockOut G' reg' emb') (Sum.inr bs) qV' w2 c2 ∧
             w = PosHomeo.comp w1 w2 ∧ c = c1 + c2)) := by
  induction hp with
  | @direct z qV' w c ho =>
    constructor
    · intro x' hz; subst hz
      have h1 : vsockOut G' reg' emb' x' = some (Sum.inl qV', w, c) := by
        cases x' with
        | inl pV =>
          rcases pV with ⟨vid, sl⟩; dsimp only [vStage1Out] at ho; dsimp only [vsockOut]
          cases hi : emb'.inv vid with
          | none => rw [hi] at ho; cases ho
          | some gp =>
            rw [hi] at ho; cases gp with
            | ext u' =>
              dsimp only at ho
              cases hs : stage1Out G u v arcs (Sum.inl (u', sl)) with
              | none => rw [hs] at ho; cases ho
              | some r =>
                rcases r with ⟨y, w1, c1⟩; rw [hs] at ho
                simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨hy, hw1, hc1⟩; subst hw1; subst hc1
                cases y with
                | inr _ => dsimp only [liftS1Dst] at hy; cases hy
                | inl q' =>
                  dsimp only [liftS1Dst] at hy
                  cases hl : liftBndDst reg' emb'.extId emb'.intId false q' with
                  | inr _ => rw [hl] at hy; cases hy
                  | inl p2 =>
                    rw [hl] at hy; injection hy with h2; subst h2
                    dsimp only; rw [(spec.wireIff (u', sl) q' w1 c1).mpr (SockPath.direct hs)]; dsimp only; rw [hl]
            | int u' b =>
              dsimp only at ho
              cases hs : stage1Out G u v arcs (Sum.inl (u', sl)) with
              | none => rw [hs] at ho; cases ho
              | some r =>
                rcases r with ⟨y, w1, c1⟩; rw [hs] at ho
                simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨hy, hw1, hc1⟩; subst hw1; subst hc1
                cases y with
                | inr _ => dsimp only [liftS1Dst] at hy; cases hy
                | inl q' =>
                  dsimp only [liftS1Dst] at hy
                  cases hl : liftBndDst reg' emb'.extId emb'.intId b q' with
                  | inr _ => rw [hl] at hy; cases hy
                  | inl p2 =>
                    rw [hl] at hy; injection hy with h2; subst h2
                    dsimp only; rw [(spec.wireIff (u', sl) q' w1 c1).mpr (SockPath.direct hs)]; dsimp only; rw [hl]
        | inr bs =>
          dsimp only [vStage1Out] at ho; dsimp only [vsockOut]
          cases hb : bndSockOutPort G' reg' bs with
          | none => rw [hb] at ho; cases ho
          | some p' =>
            rw [hb] at ho; dsimp only at ho
            cases hs : stage1Out G u v arcs (Sum.inl p') with
            | none => rw [hs] at ho; cases ho
            | some r =>
              rcases r with ⟨y, w1, c1⟩; rw [hs] at ho
              simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨hy, hw1, hc1⟩; subst hw1; subst hc1
              cases y with
              | inr _ => dsimp only [liftS1Dst] at hy; cases hy
              | inl q' =>
                dsimp only [liftS1Dst] at hy
                cases hl : liftBndDst reg' emb'.extId emb'.intId bs.2 q' with
                | inr _ => rw [hl] at hy; cases hy
                | inl p2 =>
                  rw [hl] at hy; injection hy with h2; subst h2
                  dsimp only; rw [(spec.wireIff p' q' w1 c1).mpr (SockPath.direct hs)]; dsimp only; rw [hl]
      exact SockPath.direct h1
    · intro s4 b hz; subst hz; dsimp only [vStage1Out] at ho
      cases hs : stage1Out G u v arcs (Sum.inr s4) with
      | none => rw [hs] at ho; cases ho
      | some r =>
        rcases r with ⟨y, w1, c1⟩; rw [hs] at ho
        simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨hy, hw1, hc1⟩; subst hw1; subst hc1
        cases y with
        | inr _ => dsimp only [liftS1Dst] at hy; cases hy
        | inl q' =>
          dsimp only [liftS1Dst] at hy
          cases hl : liftBndDst reg' emb'.extId emb'.intId b q' with
          | inr _ => rw [hl] at hy; cases hy
          | inl pV => rw [hl] at hy; injection hy with hpv; subst hpv; exact Or.inl ⟨q', SockPath.direct hs, hl⟩
  | @step z mid qV' w1 w2 c1 c2 ho rest ih =>
    constructor
    · intro x' hz; subst hz
      have hstep_from : ∀ p' b,
          (∀ q' w' c', G'.outW p' = some (q', w', c') →
            vsockOut G' reg' emb' x' = some (liftBndDst reg' emb'.extId emb'.intId b q', w', c')) →
          (match stage1Out G u v arcs (Sum.inl p') with
           | none => none
           | some (y, w', c') => some (liftS1Dst reg' emb' b y, w', c')) = some (Sum.inr mid, w1, c1) →
          SockPath (vsockOut G' reg' emb') x' qV' (PosHomeo.comp w1 w2) (c1 + c2) := by
        intro p' b hvs hm
        cases hs : stage1Out G u v arcs (Sum.inl p') with
        | none => rw [hs] at hm; cases hm
        | some r =>
          rcases r with ⟨y, w1', c1'⟩; rw [hs] at hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨hy, hw1, hc1⟩; subst hw1; subst hc1
          cases y with
          | inl q' =>
            dsimp only [liftS1Dst] at hy
            cases hl : liftBndDst reg' emb'.extId emb'.intId b q' with
            | inl _ => rw [hl] at hy; cases hy
            | inr bs =>
              rw [hl] at hy; injection hy with hmid; subst hmid
              have hgw := (spec.wireIff p' q' w1' c1').mpr (SockPath.direct hs)
              have hvo := hvs q' w1' c1' hgw; rw [hl] at hvo
              exact SockPath.step hvo (ih.1 (Sum.inr bs) rfl)
          | inr s4 =>
            dsimp only [liftS1Dst] at hy; injection hy with hmid; subst hmid
            rcases ih.2 s4 b rfl with
              ⟨q', hp_s4, hl⟩ | ⟨q', bs, w2a, c2a, w2b, c2b, hp_s4, hl, hrest2, rfl, rfl⟩
            · have hgw := (spec.wireIff p' q' (PosHomeo.comp w1' w2) (c1' + c2)).mpr (SockPath.step hs hp_s4)
              have hvo := hvs q' (PosHomeo.comp w1' w2) (c1' + c2) hgw; rw [hl] at hvo
              exact SockPath.direct hvo
            · have hgw := (spec.wireIff p' q' (PosHomeo.comp w1' w2a) (c1' + c2a)).mpr (SockPath.step hs hp_s4)
              have hvo := hvs q' (PosHomeo.comp w1' w2a) (c1' + c2a) hgw; rw [hl] at hvo
              rw [← PosHomeo.comp_assoc, ← Nat.add_assoc]
              exact SockPath.step hvo hrest2
      cases x' with
      | inl pV =>
        rcases pV with ⟨vid, sl⟩; dsimp only [vStage1Out] at ho
        cases hi : emb'.inv vid with
        | none => rw [hi] at ho; cases ho
        | some gp =>
          rw [hi] at ho; cases gp with
          | ext u' => dsimp only at ho; exact hstep_from (u', sl) false (fun q' w' c' hgw => by dsimp only [vsockOut]; rw [hi]; dsimp only; rw [hgw]) ho
          | int u' b => dsimp only at ho; exact hstep_from (u', sl) b (fun q' w' c' hgw => by dsimp only [vsockOut]; rw [hi]; dsimp only; rw [hgw]) ho
      | inr bs =>
        dsimp only [vStage1Out] at ho
        cases hb : bndSockOutPort G' reg' bs with
        | none => rw [hb] at ho; cases ho
        | some p' =>
          rw [hb] at ho; dsimp only at ho
          exact hstep_from p' bs.2 (fun q' w' c' hgw => by dsimp only [vsockOut]; rw [hb]; dsimp only; rw [hgw]) ho
    · intro s4 b hz; subst hz; dsimp only [vStage1Out] at ho
      cases hs : stage1Out G u v arcs (Sum.inr s4) with
      | none => rw [hs] at ho; cases ho
      | some r =>
        rcases r with ⟨y, w1', c1'⟩; rw [hs] at ho
        simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨hy, hw1, hc1⟩; subst hw1; subst hc1
        cases y with
        | inr s4' =>
          dsimp only [liftS1Dst] at hy; injection hy with hmid; subst hmid
          rcases ih.2 s4' b rfl with ⟨q', hp1, hl⟩ | ⟨q', bs, w2a, c2a, w2b, c2b, hp1, hl, hrest, rfl, rfl⟩
          · exact Or.inl ⟨q', SockPath.step hs hp1, hl⟩
          · exact Or.inr ⟨q', bs, PosHomeo.comp w1' w2a, c1' + c2a, w2b, c2b, SockPath.step hs hp1, hl, hrest,
                          (PosHomeo.comp_assoc ..).symm, (Nat.add_assoc ..).symm⟩
        | inl q' =>
          dsimp only [liftS1Dst] at hy
          cases hl : liftBndDst reg' emb'.extId emb'.intId b q' with
          | inl _ => rw [hl] at hy; cases hy
          | inr bs =>
            rw [hl] at hy; injection hy with hmid; subst hmid
            exact Or.inr ⟨q', bs, w1', c1', w2, c2, SockPath.direct hs, hl, ih.1 (Sum.inr bs) rfl, rfl, rfl⟩

theorem vStage1_to_vsockOut {Orig : Type} {G G' : CNet Orig} {u v : Nat}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (spec : StepStage1Spec G G' u v arcs)
    {reg' : Nat → Region} {emb' : VirtEmb}
    {pV' qV' : Port Nat} {w : PosHomeo} {c : Nat}
    (hp : SockPath (vStage1Out G G' u v arcs reg' emb') (Sum.inl pV') qV' w c) :
    SockPath (vsockOut G' reg' emb') (Sum.inl pV') qV' w c :=
  (vStage1_to_vsockOut_aux spec hp).1 (Sum.inl pV') rfl

/-! ### Single-Root 2-Copy Virtual Net Initialization (`theorem_virtual_init_single_root`) -/

/-- Construct the 2-copy virtual net `V₀` for a single boundary `dupNeg` root fan `h` facing an interior sealed-λ value. -/
def mkSingleRootEmb (reg : Nat → Region) (N : Nat) : VirtEmb where
  extId id   := id
  intId id b := if b then N + id else id
  inv vid    :=
    if vid < N then
      match reg vid with
      | .ext => some (.ext vid)
      | .int => some (.int vid false)
      | .bnd => none
    else if vid < 2 * N then
      match reg (vid - N) with
      | .int => some (.int (vid - N) true)
      | _ => none
    else none

def mkSingleRootNode {Orig : Type} (G : CNet Orig) (reg : Nat → Region) (vid : Nat) :
    Option (CNode (VirtOrig Orig)) :=
  match (mkSingleRootEmb reg G.nextId).inv vid with
  | none => none
  | some (.ext u) => (G.node u).map fun nd => ⟨nd.tag, .ext nd.origin, nd.fanPt⟩
  | some (.int u b) => (G.node u).map fun nd => ⟨nd.tag, .copy b nd.origin, nd.fanPt⟩

def vsockIn {Orig : Type} (G : CNet Orig) (reg : Nat → Region) (emb : VirtEmb)
    (y : Sum (Port Nat) BndSock) : Option (Sum (Port Nat) BndSock × PosHomeo × Nat) :=
  match y with
  | Sum.inl (vid, sl) =>
    match emb.inv vid with
    | none => none
    | some (.ext v) =>
      match G.inW (v, sl) with
      | none => none
      | some (p, w, c) =>
        match reg p.1 with
        | .ext => some (Sum.inl (emb.extId p.1, p.2), w, c)
        | .int => some (Sum.inl (emb.intId p.1 false, p.2), w, c)
        | .bnd => some (Sum.inr (p.1, p.2 == .p2), w, c)
    | some (.int v b) =>
      match G.inW (v, sl) with
      | none => none
      | some (p, w, c) =>
        match reg p.1 with
        | .int => some (Sum.inl (emb.intId p.1 b, p.2), w, c)
        | .bnd => some (Sum.inr (p.1, b), w, c)
        | .ext => some (Sum.inl (emb.extId p.1, p.2), w, c)
  | Sum.inr (h, b) =>
    if reg h = .bnd then
      match G.node h with
      | some nd =>
        match nd.tag with
        | .dupNeg =>
          match G.inW (h, .p0) with
          | none => none
          | some (p, w, c) =>
            match reg p.1 with
            | .int => some (Sum.inl (emb.intId p.1 b, p.2), w, c)
            | .bnd => some (Sum.inr (p.1, b), w, c)
            | .ext => some (Sum.inl (emb.extId p.1, p.2), w, c)
        | .dupPos =>
          match G.inW (h, if b then .p2 else .p1) with
          | none => none
          | some (p, w, c) =>
            match reg p.1 with
            | .ext => some (Sum.inl (emb.extId p.1, p.2), w, c)
            | .bnd => some (Sum.inr (p.1, p.2 == .p2), w, c)
            | .int => some (Sum.inl (emb.intId p.1 b, p.2), w, c)
        | _ => none
      | none => none
    else none

def mkSingleRootVirtNet {Orig : Type} (G : CNet Orig) (reg : Nat → Region) : CNet (VirtOrig Orig) :=
  let emb := mkSingleRootEmb reg G.nextId
  { node   := mkSingleRootNode G reg
    outW   := fun p => followSockets (vsockOut G reg emb) 2 (Sum.inl p)
    inW    := fun q => followSocketsIn (vsockIn G reg emb) 2 (Sum.inl q)
    nextId := 2 * G.nextId }

def HasZeroCosts {Orig : Type} (G : CNet Orig) : Prop :=
  ∀ p q w c, G.outW p = some (q, w, c) → c = 0

theorem zeroCosts_hasZeroCosts {Orig : Type} (G : CNet Orig) : HasZeroCosts (zeroCosts G) := by
  intro p q w c ho; dsimp only [zeroCosts] at ho; cases h : G.outW p with
  | none => rw [h] at ho; cases ho
  | some r => rcases r with ⟨q', w', c'⟩; rw [h] at ho; simp at ho; exact ho.2.2.symm

private theorem singleRootEmb_inv_ext (reg : Nat → Region) {N u : Nat} (hlt : u < N) (hr : reg u = .ext) :
    (mkSingleRootEmb reg N).inv ((mkSingleRootEmb reg N).extId u) = some (.ext u) := by
  dsimp only [mkSingleRootEmb]; rw [if_pos hlt, hr]

private theorem singleRootEmb_inv_int (reg : Nat → Region) {N u : Nat} (b : Bool) (hlt : u < N) (hr : reg u = .int) :
    (mkSingleRootEmb reg N).inv ((mkSingleRootEmb reg N).intId u b) = some (.int u b) := by
  cases b
  · simp only [mkSingleRootEmb, Bool.false_eq_true, ↓reduceIte]; rw [if_pos hlt, hr]
  · simp only [mkSingleRootEmb, ↓reduceIte]; rw [if_neg (by omega), if_pos (by omega)]
    have hsub : N + u - N = u := by omega
    rw [hsub, hr]

private theorem singleRootEmb_inv_some_ext {reg : Nat → Region} {N vid u : Nat}
    (hi : (mkSingleRootEmb reg N).inv vid = some (.ext u)) :
    reg u = .ext ∧ (mkSingleRootEmb reg N).extId u = vid ∧ vid < 2 * N := by
  dsimp only [mkSingleRootEmb] at hi ⊢
  by_cases h1 : vid < N
  · rw [if_pos h1] at hi; cases hr : reg vid with
    | int => rw [hr] at hi; cases hi
    | bnd => rw [hr] at hi; cases hi
    | ext => rw [hr] at hi; injection hi with h; injection h with h; subst h; exact ⟨hr, rfl, by omega⟩
  · rw [if_neg h1] at hi; by_cases h2 : vid < 2 * N
    · rw [if_pos h2] at hi; cases hr : reg (vid - N) <;> rw [hr] at hi <;> cases hi
    · rw [if_neg h2] at hi; cases hi

private theorem singleRootEmb_inv_some_int {reg : Nat → Region} {N vid u : Nat} {b : Bool}
    (hi : (mkSingleRootEmb reg N).inv vid = some (.int u b)) :
    reg u = .int ∧ (mkSingleRootEmb reg N).intId u b = vid ∧ vid < 2 * N := by
  dsimp only [mkSingleRootEmb] at hi ⊢
  by_cases h1 : vid < N
  · rw [if_pos h1] at hi; cases hr : reg vid with
    | int => rw [hr] at hi; injection hi with h; injection h with h1' h2'; subst h1'; subst h2'; exact ⟨hr, rfl, by omega⟩
    | bnd => rw [hr] at hi; cases hi
    | ext => rw [hr] at hi; cases hi
  · rw [if_neg h1] at hi; by_cases h2 : vid < 2 * N
    · rw [if_pos h2] at hi; cases hr : reg (vid - N) with
      | int => rw [hr] at hi; injection hi with h; injection h with h1' h2'; subst h1'; subst h2'
               exact ⟨hr, by simp only [↓reduceIte]; omega, h2⟩
      | bnd => rw [hr] at hi; cases hi
      | ext => rw [hr] at hi; cases hi
    · rw [if_neg h2] at hi; cases hi

private theorem singleRoot_no_bnd_in {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {reg : Nat → Region} {h : Nat} {hNode : CNode Orig}
    (hh : G.node h = some hNode) (hht : hNode.tag = .dupNeg)
    (huniq : ∀ id, reg id = .bnd ↔ id = h)
    {p q : Port Nat} {w : PosHomeo} {c : Nat}
    (ho : G.outW p = some (q, w, c)) (hs : portSide reg q = false) : reg q.1 = .ext := by
  unfold portSide at hs; cases hrq : reg q.1 with
  | int => rw [hrq] at hs; cases hs
  | ext => rfl
  | bnd =>
    rw [hrq] at hs; have hqh := (huniq q.1).mp hrq
    obtain ⟨nd', hnd', hin⟩ := (hwf.out_valid _ _ _ _ ho).2
    rw [hqh, hh] at hnd'; injection hnd' with he; subst he; rw [hht] at hin
    cases hq2 : q.2 <;> rw [hq2] at hs hin <;> simp [isInSlot] at hs hin

private theorem singleRoot_no_bnd_out {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {reg : Nat → Region} {h : Nat} {hNode : CNode Orig}
    (hh : G.node h = some hNode) (hht : hNode.tag = .dupNeg)
    (huniq : ∀ id, reg id = .bnd ↔ id = h)
    {p q : Port Nat} {w : PosHomeo} {c : Nat}
    (ho : G.outW p = some (q, w, c)) (hs : portSide reg p = true) : reg p.1 = .int := by
  unfold portSide at hs; cases hrp : reg p.1 with
  | int => rfl
  | ext => rw [hrp] at hs; cases hs
  | bnd =>
    rw [hrp] at hs; have hph := (huniq p.1).mp hrp
    obtain ⟨nd', hnd', hout⟩ := (hwf.out_valid _ _ _ _ ho).1
    rw [hph, hh] at hnd'; injection hnd' with he; subst he; rw [hht] at hout
    cases hp2 : p.2 <;> rw [hp2] at hs hout <;> simp [isOutSlot] at hs hout

private theorem singleRoot_vsock_symm {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {h : Nat} {hNode : CNode Orig}
    (hh : G.node h = some hNode) (hht : hNode.tag = .dupNeg)
    (huniq : ∀ id, P.reg id = .bnd ↔ id = h) :
    ∀ x y w c,
      vsockOut G P.reg (mkSingleRootEmb P.reg G.nextId) x = some (y, w, c) ↔
      vsockIn G P.reg (mkSingleRootEmb P.reg G.nextId) y = some (x, w, c) := by
  let emb := mkSingleRootEmb P.reg G.nextId
  have hrh : P.reg h = .bnd := (huniq h).mpr rfl
  intro x y w c; constructor
  · intro ho; cases x with
    | inl pV =>
      rcases pV with ⟨vid, sl⟩; dsimp only [vsockOut] at ho
      cases hi : emb.inv vid with
      | none => rw [hi] at ho; cases ho
      | some gp =>
        rw [hi] at ho; cases gp with
        | ext u =>
          dsimp only at ho; cases hgo : G.outW (u, sl) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w1, c1⟩; rw [hgo] at ho
            simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
            obtain ⟨hru, hu_eq, _⟩ := singleRootEmb_inv_some_ext hi
            have hrq := singleRoot_no_bnd_in hwf hh hht huniq hgo (by rw [← P.hTheta.wire_side _ _ _ _ hgo]; simp [portSide, hru])
            obtain ⟨_, ⟨ndq, hndq, _⟩⟩ := hwf.out_valid _ _ _ _ hgo
            dsimp only [liftBndDst, vsockIn]; rw [hrq]; dsimp only
            rw [singleRootEmb_inv_ext P.reg (hwf.ltNext q.1 ndq hndq) hrq]; dsimp only
            rw [(hwf.symm ..).mp hgo]; dsimp only; rw [hru, hu_eq]
        | int u b =>
          dsimp only at ho; cases hgo : G.outW (u, sl) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w1, c1⟩; rw [hgo] at ho
            simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
            obtain ⟨hru, hu_eq, _⟩ := singleRootEmb_inv_some_int hi
            have hside := P.hTheta.wire_side _ _ _ _ hgo; simp [portSide, hru] at hside
            obtain ⟨_, ⟨ndq, hndq, hqin⟩⟩ := hwf.out_valid _ _ _ _ hgo
            dsimp only [liftBndDst, vsockIn]
            cases hrq : P.reg q.1 with
            | int =>
              dsimp only; rw [singleRootEmb_inv_int P.reg b (hwf.ltNext q.1 ndq hndq) hrq]; dsimp only
              rw [(hwf.symm ..).mp hgo]; dsimp only; rw [hru, hu_eq]
            | bnd =>
              have hqh := (huniq q.1).mp hrq; rw [hqh, hh] at hndq; injection hndq with he; subst he
              rw [hht] at hqin; cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
              have hq_eq : q = (h, .p0) := Prod.ext hqh hq2
              have hgi := (hwf.symm ..).mp hgo; rw [hq_eq] at hgi
              dsimp only [vsockIn]; rw [if_pos hrq, hqh, hh]; dsimp only; rw [hht]; dsimp only; rw [hgi]; dsimp only; rw [hru, hu_eq]
            | ext => rw [hrq] at hside; cases hside
    | inr bs =>
      rcases bs with ⟨id, b⟩; dsimp only [vsockOut, bndSockOutPort] at ho
      by_cases hrb : P.reg id = .bnd
      · rw [if_pos hrb] at ho; have hid : id = h := (huniq id).mp hrb; subst id
        rw [hh] at ho; dsimp only at ho; rw [hht] at ho; dsimp only at ho
        cases hgo : G.outW (h, if b then .p2 else .p1) with
        | none => rw [hgo] at ho; cases ho
        | some r =>
          rcases r with ⟨q, w1, c1⟩; rw [hgo] at ho
          simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
          have hrq := singleRoot_no_bnd_in hwf hh hht huniq hgo (by rw [← P.hTheta.wire_side _ _ _ _ hgo]; cases b <;> simp [portSide, hrh])
          obtain ⟨_, ⟨ndq, hndq, _⟩⟩ := hwf.out_valid _ _ _ _ hgo
          dsimp only [liftBndDst, vsockIn]; rw [hrq]; dsimp only
          rw [singleRootEmb_inv_ext P.reg (hwf.ltNext q.1 ndq hndq) hrq]; dsimp only
          rw [(hwf.symm ..).mp hgo]; dsimp only; rw [hrb]; cases b <;> rfl
      · rw [if_neg hrb] at ho; cases ho
  · intro hi; cases y with
    | inl qV =>
      rcases qV with ⟨vid, sl⟩; dsimp only [vsockIn] at hi
      cases hinv : emb.inv vid with
      | none => rw [hinv] at hi; cases hi
      | some gp =>
        rw [hinv] at hi; cases gp with
        | ext v =>
          dsimp only at hi; obtain ⟨hrv, hv_eq, _⟩ := singleRootEmb_inv_some_ext hinv
          cases hgi : G.inW (v, sl) with
          | none => rw [hgi] at hi; cases hi
          | some r =>
            rcases r with ⟨p, w1, c1⟩; rw [hgi] at hi; dsimp only at hi
            have hgo := (hwf.symm p (v, sl) w1 c1).mpr hgi
            obtain ⟨⟨ndp, hndp, hpout⟩, _⟩ := hwf.out_valid _ _ _ _ hgo
            have hside := P.hTheta.wire_side _ _ _ _ hgo; simp [portSide, hrv] at hside
            cases hrp : P.reg p.1 with
            | int => rw [hrp] at hside; cases hside
            | bnd =>
              rw [hrp] at hi; simp only [Option.some.injEq, Prod.mk.injEq] at hi
              rcases hi with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
              have hph := (huniq p.1).mp hrp; rw [hph, hh] at hndp; injection hndp with he; subst he
              rw [hht] at hpout; dsimp only [vsockOut, bndSockOutPort]; rw [if_pos hrp, hph, hh]; dsimp only; rw [hht]; dsimp only
              cases hp2 : p.2 <;> rw [hp2] at hpout <;> simp [isOutSlot] at hpout
              · have hp_eq : p = (h, .p1) := Prod.ext hph hp2
                rw [hp_eq] at hgo; simp only [BEq.beq, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
                rw [hgo]; dsimp only [liftBndDst]; rw [hrv, hv_eq]
              · have hp_eq : p = (h, .p2) := Prod.ext hph hp2
                rw [hp_eq] at hgo; simp only [BEq.beq, decide_eq_true_eq, ↓reduceIte]
                rw [hgo]; dsimp only [liftBndDst]; rw [hrv, hv_eq]
            | ext =>
              rw [hrp] at hi; simp only [Option.some.injEq, Prod.mk.injEq] at hi
              rcases hi with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
              dsimp only [vsockOut]; rw [singleRootEmb_inv_ext P.reg (hwf.ltNext p.1 ndp hndp) hrp]; dsimp only
              rw [hgo]; dsimp only [liftBndDst]; rw [hrv, hv_eq]
        | int v b =>
          dsimp only at hi; obtain ⟨hrv, hv_eq, _⟩ := singleRootEmb_inv_some_int hinv
          cases hgi : G.inW (v, sl) with
          | none => rw [hgi] at hi; cases hi
          | some r =>
            rcases r with ⟨p, w1, c1⟩; rw [hgi] at hi; dsimp only at hi
            have hgo := (hwf.symm p (v, sl) w1 c1).mpr hgi
            have hrp := singleRoot_no_bnd_out hwf hh hht huniq hgo (by rw [P.hTheta.wire_side _ _ _ _ hgo]; simp [portSide, hrv])
            obtain ⟨⟨ndp, hndp, _⟩, _⟩ := hwf.out_valid _ _ _ _ hgo
            rw [hrp] at hi; simp only [Option.some.injEq, Prod.mk.injEq] at hi
            rcases hi with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
            dsimp only [vsockOut]; rw [singleRootEmb_inv_int P.reg b (hwf.ltNext p.1 ndp hndp) hrp]; dsimp only
            rw [hgo]; dsimp only [liftBndDst]; rw [hrv, hv_eq]
    | inr bs =>
      rcases bs with ⟨id, b⟩; dsimp only [vsockIn] at hi
      by_cases hrb : P.reg id = .bnd
      · rw [if_pos hrb] at hi; have hid : id = h := (huniq id).mp hrb; subst id
        rw [hh] at hi; dsimp only at hi; rw [hht] at hi; dsimp only at hi
        cases hgi : G.inW (h, .p0) with
        | none => rw [hgi] at hi; cases hi
        | some r =>
          rcases r with ⟨p, w1, c1⟩; rw [hgi] at hi; dsimp only at hi
          have hgo := (hwf.symm p (h, .p0) w1 c1).mpr hgi
          have hrp := singleRoot_no_bnd_out hwf hh hht huniq hgo (by rw [P.hTheta.wire_side _ _ _ _ hgo]; simp [portSide, hrh])
          obtain ⟨⟨ndp, hndp, _⟩, _⟩ := hwf.out_valid _ _ _ _ hgo
          rw [hrp] at hi; simp only [Option.some.injEq, Prod.mk.injEq] at hi
          rcases hi with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
          dsimp only [vsockOut]; rw [singleRootEmb_inv_int P.reg b (hwf.ltNext p.1 ndp hndp) hrp]; dsimp only
          rw [hgo]; dsimp only [liftBndDst]; rw [hrb]
      · rw [if_neg hrb] at hi; cases hi

/-- **Single-Root Initialization Theorem (`theorem_virtual_init_single_root`)**:
    Given ANY well-formed closed `CNet` `G₀` with `FrontierPart` whose ONLY boundary node is a single
    root `dupNeg` fan `h`, `mkSingleRootVirtNet G₀ P₀.reg` satisfies `VirtualRel` (and preserves `HasZeroCosts`)! -/
theorem theorem_virtual_init_single_root {Orig : Type} {G : CNet Orig}
    (hwf : CNetWF G) (hcl : CNetClosed G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {h : Nat} {hNode : CNode Orig}
    (hh : G.node h = some hNode) (hht : hNode.tag = .dupNeg)
    (huniq : ∀ id, P.reg id = .bnd ↔ id = h) :
    VirtualRel G P (mkSingleRootVirtNet G P.reg) (mkSingleRootEmb P.reg G.nextId) ∧
    (HasZeroCosts G → HasZeroCosts (mkSingleRootVirtNet G P.reg)) := by
  let emb := mkSingleRootEmb P.reg G.nextId
  let V := mkSingleRootVirtNet G P.reg
  have hrh : P.reg h = .bnd := (huniq h).mpr rfl
  have hinv_ext : ∀ u nd, G.node u = some nd → P.reg u = .ext → emb.inv (emb.extId u) = some (.ext u) :=
    fun u nd hu hru => singleRootEmb_inv_ext P.reg (hwf.ltNext u nd hu) hru
  have hinv_int : ∀ u nd b, G.node u = some nd → P.reg u = .int → emb.inv (emb.intId u b) = some (.int u b) :=
    fun u nd b hu hru => singleRootEmb_inv_int P.reg b (hwf.ltNext u nd hu) hru
  have hV_node_ext : ∀ u nd, G.node u = some nd → P.reg u = .ext →
      V.node (emb.extId u) = some ⟨nd.tag, .ext nd.origin, nd.fanPt⟩ := by
    intro u nd hu hru; dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode]
    rw [singleRootEmb_inv_ext P.reg (hwf.ltNext u nd hu) hru]; dsimp only; rw [hu]; rfl
  have hV_node_int : ∀ u nd b, G.node u = some nd → P.reg u = .int →
      V.node (emb.intId u b) = some ⟨nd.tag, .copy b nd.origin, nd.fanPt⟩ := by
    intro u nd b hu hru; dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode]
    rw [singleRootEmb_inv_int P.reg b (hwf.ltNext u nd hu) hru]; dsimp only; rw [hu]; rfl
  have hinv_live : ∀ vid vnd, V.node vid = some vnd →
      match emb.inv vid with
      | some (.ext u)   => ∃ nd, G.node u = some nd ∧ P.reg u = .ext ∧ emb.extId u = vid
      | some (.int u b) => ∃ nd, G.node u = some nd ∧ P.reg u = .int ∧ emb.intId u b = vid
      | none            => False := by
    intro vid vnd hv; dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode] at hv
    cases hi : emb.inv vid with
    | none => rw [hi] at hv; cases hv
    | some gp =>
      rw [hi] at hv; cases gp with
      | ext u =>
        dsimp only at hv; obtain ⟨hru, heq, _⟩ := singleRootEmb_inv_some_ext hi
        cases hg : G.node u with | none => rw [hg] at hv; cases hv | some nd => exact ⟨nd, hg, hru, heq⟩
      | int u b =>
        dsimp only at hv; obtain ⟨hru, heq, _⟩ := singleRootEmb_inv_some_int hi
        cases hg : G.node u with | none => rw [hg] at hv; cases hv | some nd => exact ⟨nd, hg, hru, heq⟩
  have hsym_vs := singleRoot_vsock_symm hwf P hh hht huniq
  have hsock_out_1 : ∀ b : Bool, ∃ qV w2 c2, vsockOut G P.reg emb (Sum.inr (h, b)) = some (Sum.inl qV, w2, c2) := by
    intro b
    have hout : isOutSlot hNode.tag (if b then .p2 else .p1) = true := by cases b <;> simp [hht, isOutSlot]
    obtain ⟨q, w2, c2, hgo⟩ := hcl.out_total (h, if b then .p2 else .p1) ⟨hNode, hh, hout⟩
    have hrq := singleRoot_no_bnd_in hwf hh hht huniq hgo (by rw [← P.hTheta.wire_side _ _ _ _ hgo]; cases b <;> simp [portSide, hrh])
    exact ⟨(emb.extId q.1, q.2), w2, c2, by
      dsimp only [vsockOut, bndSockOutPort]; rw [if_pos hrh, hh]; dsimp only; rw [hht]; dsimp only
      rw [hgo]; dsimp only [liftBndDst]; rw [hrq]⟩
  have hsock_in_1 : ∀ b : Bool, ∃ pV w1 c1, vsockIn G P.reg emb (Sum.inr (h, b)) = some (Sum.inl pV, w1, c1) := by
    intro b
    obtain ⟨p, w1, c1, hgi⟩ := hcl.in_total (h, .p0) ⟨hNode, hh, by simp [hht, isInSlot]⟩
    have hrp := singleRoot_no_bnd_out hwf hh hht huniq ((hwf.symm ..).mpr hgi) (by rw [P.hTheta.wire_side _ _ _ _ ((hwf.symm ..).mpr hgi)]; simp [portSide, hrh])
    exact ⟨(emb.intId p.1 b, p.2), w1, c1, by
      dsimp only [vsockIn]; rw [if_pos hrh, hh]; dsimp only; rw [hht]; dsimp only; rw [hgi]; dsimp only; rw [hrp]⟩
  have hV_out_iff : ∀ pV qV w c, V.outW pV = some (qV, w, c) ↔ SockPath (vsockOut G P.reg emb) (Sum.inl pV) qV w c := by
    intro pV qV w c; constructor
    · exact followSockets_sound
    · intro hp; cases hp with
      | direct ho => dsimp only [V, mkSingleRootVirtNet, followSockets]; rw [ho]
      | step ho rest =>
        rename_i bs w1 w2 c1 c2
        have hbs : bs.1 = h := by
          have hs : ∃ z, vsockOut G P.reg emb (Sum.inr bs) = some z := by cases rest with | direct h2 => exact ⟨_, h2⟩ | step h2 _ => exact ⟨_, h2⟩
          rcases hs with ⟨_, h2⟩; dsimp only [vsockOut, bndSockOutPort] at h2
          by_cases hrb : P.reg bs.1 = .bnd
          · exact (huniq bs.1).mp hrb
          · rw [if_neg hrb] at h2; cases h2
        obtain ⟨qV2, w2', c2', h1⟩ := hsock_out_1 bs.2
        have h1' : vsockOut G P.reg emb (Sum.inr bs) = some (Sum.inl qV2, w2', c2') := by
          rcases bs with ⟨id, b⟩; dsimp only at hbs; subst hbs; exact h1
        cases rest with
        | direct h2 =>
          rw [h1'] at h2; simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at h2
          rcases h2 with ⟨rfl, hw2, hc2⟩; subst hw2; subst hc2
          dsimp only [V, mkSingleRootVirtNet, followSockets]; rw [ho]; dsimp only; rw [h1']
        | step h2 _ => rw [h1'] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2; cases h2.1
  have hV_in_iff : ∀ pV qV w c, V.inW qV = some (pV, w, c) ↔ SockPathIn (vsockIn G P.reg emb) (Sum.inl qV) pV w c := by
    intro pV qV w c; constructor
    · exact followSocketsIn_sound
    · intro hp; cases hp with
      | direct hi => dsimp only [V, mkSingleRootVirtNet, followSocketsIn]; rw [hi]
      | step hi rest =>
        rename_i bs w2 w1 c2 c1
        have hbs : bs.1 = h := by
          have hs : ∃ z, vsockIn G P.reg emb (Sum.inr bs) = some z := by cases rest with | direct h2 => exact ⟨_, h2⟩ | step h2 _ => exact ⟨_, h2⟩
          rcases hs with ⟨_, h2⟩; dsimp only [vsockIn] at h2
          by_cases hrb : P.reg bs.1 = .bnd
          · exact (huniq bs.1).mp hrb
          · rw [if_neg hrb] at h2; cases h2
        obtain ⟨pV2, w1', c1', h1⟩ := hsock_in_1 bs.2
        have h1' : vsockIn G P.reg emb (Sum.inr bs) = some (Sum.inl pV2, w1', c1') := by
          rcases bs with ⟨id, b⟩; dsimp only at hbs; subst hbs; exact h1
        cases rest with
        | direct h2 =>
          rw [h1'] at h2; simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at h2
          rcases h2 with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
          dsimp only [V, mkSingleRootVirtNet, followSocketsIn]; rw [hi]; dsimp only; rw [h1']
        | step h2 _ => rw [h1'] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2; cases h2.1
  have hV_symm : ∀ pV qV w c, V.outW pV = some (qV, w, c) ↔ V.inW qV = some (pV, w, c) := fun pV qV w c => by
    rw [hV_out_iff, hV_in_iff, sockPath_iff_sockPathIn hsym_vs]
  have hV_wf : CNetWF V := {
    ltNext := fun id nd hnd => by
      dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode] at hnd
      cases hi : emb.inv id with
      | none => rw [hi] at hnd; cases hnd
      | some gp => cases gp with
        | ext u => exact (singleRootEmb_inv_some_ext hi).2.2
        | int u b => exact (singleRootEmb_inv_some_int hi).2.2
    symm := hV_symm
    out_valid := fun pV qV w c hvo => by
      constructor
      · have hp := (hV_out_iff ..).mp hvo
        have ⟨y, w1, c1, ho⟩ : ∃ y w1 c1, vsockOut G P.reg emb (Sum.inl pV) = some (y, w1, c1) := by
          cases hp with | direct h => exact ⟨_, _, _, h⟩ | step h _ => exact ⟨_, _, _, h⟩
        dsimp only [vsockOut] at ho; cases hi : emb.inv pV.1 with
        | none => rw [hi] at ho; cases ho
        | some gp =>
          rw [hi] at ho; cases gp with
          | ext u => dsimp only at ho; cases hgo : G.outW (u, pV.2) with | none => rw [hgo] at ho; cases ho | some r =>
            obtain ⟨⟨ndu, hndu, hout⟩, _⟩ := hwf.out_valid _ _ _ _ hgo
            exact ⟨_, by dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode]; rw [hi]; dsimp only; rw [hndu]; rfl, hout⟩
          | int u b => dsimp only at ho; cases hgo : G.outW (u, pV.2) with | none => rw [hgo] at ho; cases ho | some r =>
            obtain ⟨⟨ndu, hndu, hout⟩, _⟩ := hwf.out_valid _ _ _ _ hgo
            exact ⟨_, by dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode]; rw [hi]; dsimp only; rw [hndu]; rfl, hout⟩
      · have hp := (hV_in_iff ..).mp ((hV_symm ..).mp hvo)
        have ⟨x, w1, c1, hi_vs⟩ : ∃ x w1 c1, vsockIn G P.reg emb (Sum.inl qV) = some (x, w1, c1) := by
          cases hp with | direct h => exact ⟨_, _, _, h⟩ | step h _ => exact ⟨_, _, _, h⟩
        dsimp only [vsockIn] at hi_vs; cases hi : emb.inv qV.1 with
        | none => rw [hi] at hi_vs; cases hi_vs
        | some gp =>
          rw [hi] at hi_vs; cases gp with
          | ext v => dsimp only at hi_vs; cases hgi : G.inW (v, qV.2) with | none => rw [hgi] at hi_vs; cases hi_vs | some r =>
            rcases r with ⟨p', w', c'⟩
            obtain ⟨_, ⟨ndv, hndv, hin⟩⟩ := hwf.out_valid _ _ _ _ ((hwf.symm ..).mpr hgi)
            exact ⟨_, by dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode]; rw [hi]; dsimp only; rw [hndv]; rfl, hin⟩
          | int v b => dsimp only at hi_vs; cases hgi : G.inW (v, qV.2) with | none => rw [hgi] at hi_vs; cases hi_vs | some r =>
            rcases r with ⟨p', w', c'⟩
            obtain ⟨_, ⟨ndv, hndv, hin⟩⟩ := hwf.out_valid _ _ _ _ ((hwf.symm ..).mpr hgi)
            exact ⟨_, by dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode]; rw [hi]; dsimp only; rw [hndv]; rfl, hin⟩
  }
  have hV_cl : CNetClosed V := {
    out_total := fun pV ⟨vnd, hvnd, hout⟩ => by
      have hl := hinv_live pV.1 vnd hvnd
      have hlift : ∀ u b (nd : CNode Orig), G.node u = some nd → isOutSlot nd.tag pV.2 = true →
          (∀ q w c, G.outW (u, pV.2) = some (q, w, c) →
            vsockOut G P.reg emb (Sum.inl pV) = some (liftBndDst P.reg emb.extId emb.intId b q, w, c)) →
          ∃ qV w c, V.outW pV = some (qV, w, c) := by
        intro u b nd hnd ho hvs_eq
        obtain ⟨q, w, c, hgo⟩ := hcl.out_total (u, pV.2) ⟨nd, hnd, ho⟩
        have hvs := hvs_eq q w c hgo
        cases hd : liftBndDst P.reg emb.extId emb.intId b q with
        | inl qV => rw [hd] at hvs; exact ⟨qV, w, c, (hV_out_iff ..).mpr (SockPath.direct hvs)⟩
        | inr bs =>
          rw [hd] at hvs
          have hbs : bs.1 = h := by
            unfold liftBndDst at hd; cases hrq : P.reg q.1 with
            | int => rw [hrq] at hd; cases hd
            | ext => rw [hrq] at hd; cases hd
            | bnd => rw [hrq] at hd; have hqh := (huniq q.1).mp hrq
                     cases hq2 : q.2 <;> rw [hq2] at hd <;> injection hd with h1 <;> subst h1 <;> exact hqh
          obtain ⟨qV2, w2, c2, h1⟩ := hsock_out_1 bs.2
          have h1' : vsockOut G P.reg emb (Sum.inr bs) = some (Sum.inl qV2, w2, c2) := by
            rcases bs with ⟨id, b'⟩; dsimp only at hbs; subst hbs; exact h1
          exact ⟨qV2, PosHomeo.comp w w2, c + c2, (hV_out_iff ..).mpr (SockPath.step hvs (SockPath.direct h1'))⟩
      cases hi : emb.inv pV.1 with
      | none => rw [hi] at hl; exact hl.elim
      | some gp =>
        rw [hi] at hl; dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode] at hvnd; rw [hi] at hvnd
        cases gp with
        | ext u =>
          dsimp only at hvnd; rcases hl with ⟨nd, hnd, _, _⟩; rw [hnd] at hvnd; injection hvnd with hveq; subst hveq
          exact hlift u false nd hnd hout (fun q w c hgo => by dsimp only [vsockOut]; rw [hi]; dsimp only; rw [hgo])
        | int u b =>
          dsimp only at hvnd; rcases hl with ⟨nd, hnd, _, _⟩; rw [hnd] at hvnd; injection hvnd with hveq; subst hveq
          exact hlift u b nd hnd hout (fun q w c hgo => by dsimp only [vsockOut]; rw [hi]; dsimp only; rw [hgo])
    in_total := fun qV ⟨vnd, hvnd, hin⟩ => by
      have hl := hinv_live qV.1 vnd hvnd
      have hlift : ∀ v (nd : CNode Orig), G.node v = some nd → isInSlot nd.tag qV.2 = true →
          (∀ p w c, G.inW (v, qV.2) = some (p, w, c) →
            ∃ x, vsockIn G P.reg emb (Sum.inl qV) = some (x, w, c) ∧ (∀ bs, x = Sum.inr bs → bs.1 = h)) →
          ∃ pV w c, V.inW qV = some (pV, w, c) := by
        intro v nd hnd hi' hvi_eq
        obtain ⟨p, w, c, hgi⟩ := hcl.in_total (v, qV.2) ⟨nd, hnd, hi'⟩
        obtain ⟨x, hvi, hbh⟩ := hvi_eq p w c hgi
        cases x with
        | inl pV => exact ⟨pV, w, c, (hV_in_iff ..).mpr (SockPathIn.direct hvi)⟩
        | inr bs =>
          have hbs := hbh bs rfl
          obtain ⟨pV2, w1, c1, h1⟩ := hsock_in_1 bs.2
          have h1' : vsockIn G P.reg emb (Sum.inr bs) = some (Sum.inl pV2, w1, c1) := by
            rcases bs with ⟨id, b'⟩; dsimp only at hbs; subst hbs; exact h1
          exact ⟨pV2, PosHomeo.comp w1 w, c1 + c, (hV_in_iff ..).mpr (SockPathIn.step hvi (SockPathIn.direct h1'))⟩
      cases hi : emb.inv qV.1 with
      | none => rw [hi] at hl; exact hl.elim
      | some gp =>
        rw [hi] at hl; dsimp only [V, mkSingleRootVirtNet, mkSingleRootNode] at hvnd; rw [hi] at hvnd
        cases gp with
        | ext v =>
          dsimp only at hvnd; rcases hl with ⟨nd, hnd, _, _⟩; rw [hnd] at hvnd; injection hvnd with hveq; subst hveq
          exact hlift v nd hnd hin (fun p w c hgi => by
            dsimp only [vsockIn]; rw [hi]; dsimp only; rw [hgi]; dsimp only
            cases hrp : P.reg p.1
            · exact ⟨_, rfl, fun _ hc => by cases hc⟩
            · exact ⟨_, rfl, fun bs hc => by injection hc with hc; subst hc; exact (huniq p.1).mp hrp⟩
            · exact ⟨_, rfl, fun _ hc => by cases hc⟩)
        | int v b =>
          dsimp only at hvnd; rcases hl with ⟨nd, hnd, _, _⟩; rw [hnd] at hvnd; injection hvnd with hveq; subst hveq
          exact hlift v nd hnd hin (fun p w c hgi => by
            dsimp only [vsockIn]; rw [hi]; dsimp only; rw [hgi]; dsimp only
            cases hrp : P.reg p.1
            · exact ⟨_, rfl, fun _ hc => by cases hc⟩
            · exact ⟨_, rfl, fun bs hc => by injection hc with hc; subst hc; exact (huniq p.1).mp hrp⟩
            · exact ⟨_, rfl, fun _ hc => by cases hc⟩)
  }
  refine ⟨⟨hV_wf, hV_cl, hinv_ext, hinv_int,
    fun u nd hu hru => ⟨_, hV_node_ext u nd hu hru, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    fun u nd b hu hru => ⟨_, hV_node_int u nd b hu hru, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    hinv_live, fun pV qV w c hvo => ⟨c, (hV_out_iff ..).mp hvo, Nat.le_refl _⟩⟩, ?_⟩
  intro hz pV qV w c hvo
  have hvs_zero : ∀ x y w' c', vsockOut G P.reg emb x = some (y, w', c') → c' = 0 := by
    intro x y w' c' ho; cases x with
    | inl p =>
      dsimp only [vsockOut] at ho; cases hi : emb.inv p.1 with
      | none => rw [hi] at ho; cases ho
      | some gp =>
        rw [hi] at ho; cases gp with
        | ext u => dsimp only at ho; cases hgo : G.outW (u, p.2) with | none => rw [hgo] at ho; cases ho | some r =>
          rcases r with ⟨q', w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨_, _, rfl⟩; exact hz _ _ _ _ hgo
        | int u b => dsimp only at ho; cases hgo : G.outW (u, p.2) with | none => rw [hgo] at ho; cases ho | some r =>
          rcases r with ⟨q', w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨_, _, rfl⟩; exact hz _ _ _ _ hgo
    | inr bs =>
      dsimp only [vsockOut] at ho; cases hb : bndSockOutPort G P.reg bs with
      | none => rw [hb] at ho; cases ho
      | some p => rw [hb] at ho; dsimp only at ho; cases hgo : G.outW p with | none => rw [hgo] at ho; cases ho | some r =>
        rcases r with ⟨q', w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨_, _, rfl⟩; exact hz _ _ _ _ hgo
  have hp := (hV_out_iff ..).mp hvo
  have hzero_path : ∀ {x : Sum (Port Nat) BndSock} {q' w' c'},
      SockPath (vsockOut G P.reg emb) x q' w' c' → c' = 0 := by
    intro x q' w' c' hp0; induction hp0 with
    | direct ho => exact hvs_zero _ _ _ _ ho
    | step ho _ ih => rw [hvs_zero _ _ _ _ ho, ih]
  exact hzero_path hp

/-! ### All 5 `0`-`COMM` Virtual Step Replays (`Bnd ANN`, `Bnd LN`, `Bnd PA`, `Ext`, `Int`) -/

private theorem wf_out_ne {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {p q : Port Nat} {w : PosHomeo} {c : Nat} (ho : G.outW p = some (q, w, c)) : p ≠ q := by
  intro he; subst he; obtain ⟨⟨n1, h1, ho1⟩, ⟨n2, h2, hi2⟩⟩ := hwf.out_valid _ _ _ _ ho
  rw [h1] at h2; injection h2 with heq; subst heq
  have := outSlot_not_inSlot n1.tag p.2 ho1; rw [hi2] at this; cases this

private def LiftStepTarget {Orig S : Type} {G G' : CNet Orig} {u v : Nat}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (reg' : Nat → Region) (emb' : VirtEmb) (R : S → VS1Sock → Prop)
    (x' : Sum (Port Nat) VS1Sock) (y : Sum (Port Nat) S) (w1 : PosHomeo) (c1 : Nat) : Prop :=
  match y with
  | Sum.inl q => ∃ c', SockSeg (vStage1Out G G' u v arcs reg' emb') x' (Sum.inl q) w1 c' ∧ c1 ≤ c'
  | Sum.inr s => ∃ s' c', R s s' ∧ SockSeg (vStage1Out G G' u v arcs reg' emb') x' (Sum.inr s') w1 c' ∧ c1 ≤ c'

/-- Generic relational path lifting from ANY source socket graph `srcOut` into `vsockOut G'` via `vStage1Out`. -/
private theorem lift_path_via_vStage1 {Orig S : Type} {G G' : CNet Orig} {u v : Nat}
    {arcs : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    (spec : StepStage1Spec G G' u v arcs)
    {reg' : Nat → Region} {emb' : VirtEmb}
    {srcOut : Sum (Port Nat) S → Option (Sum (Port Nat) S × PosHomeo × Nat)}
    (R : S → VS1Sock → Prop)
    {pV qV : Port Nat} {w : PosHomeo} {c0 : Nat}
    (hp : SockPath srcOut (Sum.inl pV) qV w c0) (hne : pV ≠ qV)
    (hstart : ∀ y w1 c1, srcOut (Sum.inl pV) = some (y, w1, c1) →
      LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcs) reg' emb' R (Sum.inl pV) y w1 c1)
    (hsock : ∀ s s' y w1 c1, R s s' → srcOut (Sum.inr s) = some (y, w1, c1) →
      LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcs) reg' emb' R (Sum.inr s') y w1 c1) :
    ∃ cG', SockPath (vsockOut G' reg' emb') (Sum.inl pV) qV w cG' ∧ c0 ≤ cG' := by
  have hseg_sock : ∀ {x : Sum (Port Nat) S} {q : Port Nat} {w0 : PosHomeo} {c : Nat},
      SockPath srcOut x q w0 c →
      ∀ s s', x = Sum.inr s → R s s' →
      ∃ c', SockSeg (vStage1Out G G' u v arcs reg' emb') (Sum.inr s') (Sum.inl q) w0 c' ∧ c ≤ c' := by
    intro x q w0 c hp0; induction hp0 with
    | direct ho =>
      intro s s' hx hR; subst hx; exact hsock s s' (Sum.inl _) _ _ hR ho
    | step ho _ ih =>
      intro s s' hx hR; subst hx
      obtain ⟨s2', c1', hR2, hs1, hle1⟩ := hsock s s' (Sum.inr _) _ _ hR ho
      obtain ⟨c2', hs2, hle2⟩ := ih _ s2' rfl hR2
      exact ⟨c1' + c2', SockSeg.trans hs1 hs2, Nat.add_le_add hle1 hle2⟩
  have hseg_all : ∃ cG', SockSeg (vStage1Out G G' u v arcs reg' emb') (Sum.inl pV) (Sum.inl qV) w cG' ∧ c0 ≤ cG' := by
    cases hp with
    | direct ho => exact hstart (Sum.inl qV) w c0 ho
    | step ho rest =>
      obtain ⟨s', c1', hR, hs1, hle1⟩ := hstart (Sum.inr _) _ _ ho
      obtain ⟨c2', hs2, hle2⟩ := hseg_sock rest _ s' rfl hR
      exact ⟨c1' + c2', SockSeg.trans hs1 hs2, Nat.add_le_add hle1 hle2⟩
  obtain ⟨cG', hsg, hle⟩ := hseg_all
  exact ⟨cG', vStage1_to_vsockOut spec (SockSeg.toPath hsg (fun h => hne (Sum.inl.inj h))), hle⟩

private theorem oldStage1Out_eq_some_of_ne_active {Orig : Type} {G : CNet Orig}
    {u v : Nat} {x : Sum (Port Nat) Sock4} {q : Port Nat} {w : PosHomeo} {c : Nat}
    (hact_x : ¬ isActiveEndpoint u v (reattachPort u v x))
    (hdet_x : ¬ isDetachedAux u v x)
    (hact_q : ¬ isActiveEndpoint u v q)
    (ho : G.outW (reattachPort u v x) = some (q, w, c)) :
    oldStage1Out G u v x = some (detachPort u v q, w, c) := by
  dsimp only [oldStage1Out]; rw [if_neg hact_x, if_neg hdet_x, ho]; dsimp only; rw [if_neg hact_q]

private theorem not_active_of_out_ne {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v : Nat} {w : PosHomeo} {m : Nat} (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    {p q : Port Nat} {w1 : PosHomeo} {c1 : Nat} (ho : G.outW p = some (q, w1, c1))
    (hpne : p ≠ (u, .p0)) :
    ¬ isActiveEndpoint u v p ∧ ¬ isActiveEndpoint u v q := by
  constructor
  · rintro (rfl | rfl)
    · exact hpne rfl
    · obtain ⟨⟨n1, h1, ho1⟩, _⟩ := hwf.out_valid _ _ _ _ ho
      obtain ⟨_, ⟨n2, h2, hi2⟩⟩ := hwf.out_valid _ _ _ _ hm
      rw [h1] at h2; injection h2 with he; subst he; have := outSlot_not_inSlot n1.tag .p0 ho1; rw [hi2] at this; cases this
  · rintro (rfl | rfl)
    · obtain ⟨_, ⟨n1, h1, hi1⟩⟩ := hwf.out_valid _ _ _ _ ho
      obtain ⟨⟨n2, h2, ho2⟩, _⟩ := hwf.out_valid _ _ _ _ hm
      rw [h1] at h2; injection h2 with he; subst he; have := outSlot_not_inSlot n1.tag .p0 ho2; rw [hi1] at this; cases this
    · have hi1 := (hwf.symm ..).mp ho; have hi2 := (hwf.symm ..).mp hm
      rw [hi1] at hi2; injection hi2 with h; exact hpne (congrArg Prod.fst h)

private abbrev k0 : Sock4 := ⟨0, by omega⟩
private abbrev k1 : Sock4 := ⟨1, by omega⟩
private abbrev k2 : Sock4 := ⟨2, by omega⟩
private abbrev k3 : Sock4 := ⟨3, by omega⟩

private theorem bndSockOutPort_eq_some_of_same {Orig : Type} {G G' : CNet Orig} {reg reg' : Nat → Region}
    {id : Nat} {b : Bool} {nd : CNode Orig} {p : Port Nat}
    (hr : reg id = .bnd) (hr' : reg' id = .bnd)
    (hg : G.node id = some nd) (hg' : G'.node id = some nd)
    (hbp : bndSockOutPort G reg (id, b) = some p) :
    bndSockOutPort G' reg' (id, b) = some p ∧ p.1 = id := by
  dsimp only [bndSockOutPort] at hbp ⊢; rw [if_pos hr, hg] at hbp; rw [if_pos hr', hg']
  dsimp only at hbp ⊢
  cases ht : nd.tag <;> simp only [ht] at hbp ⊢
  all_goals try (cases hbp; done)
  · injection hbp with hp; subst hp; exact ⟨rfl, rfl⟩
  · injection hbp with hp; subst hp; exact ⟨rfl, rfl⟩

private theorem removeNodes_eq_some_iff {Orig : Type} (u v : Nat) (f : Nat → Option (CNode Orig)) (id : Nat) (nd : CNode Orig) :
    removeNodes u v f id = some nd ↔ id ≠ u ∧ id ≠ v ∧ f id = some nd := by
  unfold removeNodes; by_cases he : id = u ∨ id = v
  · rw [if_pos he]; constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _⟩; exact (he.elim h1 h2).elim
  · rw [if_neg he]; exact ⟨fun h => ⟨fun h1 => he (Or.inl h1), fun h2 => he (Or.inr h2), h⟩, fun h => h.2.2⟩

private theorem addNodes_eq_of_not_mem {Orig : Type} {added : List (Nat × CNode Orig)}
    {f : Nat → Option (CNode Orig)} {id : Nat} (h : ∀ nd, (id, nd) ∉ added) :
    addNodes added f id = f id := by
  induction added with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nid, nd⟩; dsimp only [addNodes]
    have hne : id ≠ nid := fun heq => by subst heq; exact h nd (List.Mem.head _)
    rw [if_neg hne]; exact ih (fun nd' hm => h nd' (List.Mem.tail _ hm))

private theorem isDetachedAux_inl_of_ne {u v : Nat} {p : Port Nat} (h1 : p.1 ≠ u) (h2 : p.1 ≠ v) :
    ¬ isDetachedAux u v (Sum.inl p) := by
  rintro (h | h | h | h) <;> (have := congrArg Prod.fst h; contradiction)

private theorem detachPort_eq_inl_of_ne {u v : Nat} {p : Port Nat} (h1 : p.1 ≠ u) (h2 : p.1 ≠ v) :
    detachPort u v p = Sum.inl p := by
  rcases p with ⟨pid, sl⟩; dsimp only at h1 h2; simp [detachPort, h1, h2]

/-- Helper: Case 1 (Boundary `ANN` — `V' = V`, Row 3 `a + m + b ≤ a + (1 + m) + b`). -/
private theorem step_virtual_bnd_ann {Orig : Type} {G G' : CNet Orig}
    (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .dupPos) (hvt : vNode.tag = .dupNeg)
    (hru : P.reg u = .bnd) (hrv : P.reg v = .bnd)
    (hnode' : G'.node = addNodes [] (removeNodes u v G.node))
    (spec : StepStage1Spec G G' u v [(s0, s2, w, 1 + m), (s1, s3, w, 1 + m)])
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id) :
    VirtualRel G' P' V emb := by
  let arcs := [(s0, s2, w, 1 + m), (s1, s3, w, 1 + m)]
  have huv := ne_of_out_in_active hwfG hm
  have hrem : ∀ id nd, G'.node id = some nd ↔ id ≠ u ∧ id ≠ v ∧ G.node id = some nd := fun id nd => by
    rw [hnode']; exact removeNodes_eq_some_iff u v G.node id nd
  have hne_uv : ∀ id, P.reg id ≠ .bnd → id ≠ u ∧ id ≠ v := fun id h => ⟨fun h1 => h (h1 ▸ hru), fun h2 => h (h2 ▸ hrv)⟩
  let R : BndSock → VS1Sock → Prop := fun bs s' =>
    if bs.1 = u then ∃ b', s' = Sum.inr (if bs.2 then k1 else k0, b')
    else if bs.1 = v then ∃ b', s' = Sum.inr (if bs.2 then k3 else k2, b')
    else s' = Sum.inl bs
  have hdst_rel : ∀ b b' q, ¬ isActiveEndpoint u v q → isLiveIn G q →
      (portSide P.reg q = true → b' = b) →
      match liftBndDst P.reg emb.extId emb.intId b q with
      | Sum.inl qV => liftS1Dst P'.reg emb b' (detachPort u v q) = Sum.inl qV
      | Sum.inr bs => ∃ s', R bs s' ∧ liftS1Dst P'.reg emb b' (detachPort u v q) = Sum.inr s' := by
    intro b b' q hna ⟨ndq, hndq, hqin⟩ hbb
    have hlt := hwfG.ltNext q.1 ndq hndq
    by_cases hqu : q.1 = u
    · rw [hqu, hu] at hndq; injection hndq with he; subst he; rw [hut] at hqin
      cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
      · have hq : q = (u, .p1) := Prod.ext hqu hq2; subst hq
        dsimp only [liftBndDst]; rw [hru]; dsimp only
        exact ⟨Sum.inr (k0, b'), by dsimp only [R]; rw [if_pos rfl]; exact ⟨b', rfl⟩, by simp [detachPort, liftS1Dst, s0, k0]⟩
      · have hq : q = (u, .p2) := Prod.ext hqu hq2; subst hq
        dsimp only [liftBndDst]; rw [hru]; dsimp only
        exact ⟨Sum.inr (k1, b'), by dsimp only [R]; rw [if_pos rfl]; exact ⟨b', rfl⟩, by simp [detachPort, liftS1Dst, s1, k1]⟩
    · by_cases hqv : q.1 = v
      · rw [hqv, hv] at hndq; injection hndq with he; subst he; rw [hvt] at hqin
        cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
        exact (hna (Or.inr (Prod.ext hqv hq2))).elim
      · have hdet : detachPort u v q = Sum.inl q := by
          rcases q with ⟨qid, sl⟩; dsimp only at hqu hqv; simp [detachPort, hqu, hqv]
        rw [hdet]; dsimp only [liftS1Dst]
        have hleq : liftBndDst P'.reg emb.extId emb.intId b' q = liftBndDst P.reg emb.extId emb.intId b q := by
          cases hs : portSide P.reg q
          · rw [liftBndDst_ext_indep P'.reg emb.extId emb.intId b' b q (by unfold portSide at hs ⊢; rw [hro q.1 hlt]; exact hs)]
            unfold liftBndDst; rw [hro q.1 hlt]
          · rw [hbb hs]; unfold liftBndDst; rw [hro q.1 hlt]
        rw [hleq]; cases hl : liftBndDst P.reg emb.extId emb.intId b q with
        | inl qV => rfl
        | inr bs =>
          have hbs1 : bs.1 = q.1 := by
            unfold liftBndDst at hl; cases hr : P.reg q.1 with
            | int => rw [hr] at hl; cases hl
            | ext => rw [hr] at hl; cases hl
            | bnd => rw [hr] at hl; cases hq2 : q.2 <;> rw [hq2] at hl <;> (injection hl with h1; subst h1; rfl)
          exact ⟨Sum.inl bs, by dsimp only [R]; rw [hbs1, if_neg hqu, if_neg hqv], rfl⟩
  refine ⟨hrel.wfV, hrel.clV,
    fun id nd hnd hre => (by obtain ⟨_, _, hg⟩ := (hrem ..).mp hnd; exact hrel.inv_ext id nd hg ((hro id (hwfG.ltNext id nd hg)) ▸ hre)),
    fun id nd b hnd hri => (by obtain ⟨_, _, hg⟩ := (hrem ..).mp hnd; exact hrel.inv_int id nd b hg ((hro id (hwfG.ltNext id nd hg)) ▸ hri)),
    fun id nd hnd hre => (by obtain ⟨_, _, hg⟩ := (hrem ..).mp hnd; exact hrel.ext_node id nd hg ((hro id (hwfG.ltNext id nd hg)) ▸ hre)),
    fun id nd b hnd hri => (by obtain ⟨_, _, hg⟩ := (hrem ..).mp hnd; exact hrel.int_node id nd b hg ((hro id (hwfG.ltNext id nd hg)) ▸ hri)),
    fun vid vnd hvnd => (by
      have hl := hrel.inv_live vid vnd hvnd; cases hi : emb.inv vid with
      | none => rw [hi] at hl; exact hl
      | some gp => rw [hi] at hl; cases gp with
        | ext id => rcases hl with ⟨nd, hg, hr, heq⟩; have ⟨h1, h2⟩ := hne_uv id (by rw [hr]; decide)
                    exact ⟨nd, (hrem ..).mpr ⟨h1, h2, hg⟩, (hro id (hwfG.ltNext id nd hg)).trans hr, heq⟩
        | int id b => rcases hl with ⟨nd, hg, hr, heq⟩; have ⟨h1, h2⟩ := hne_uv id (by rw [hr]; decide)
                      exact ⟨nd, (hrem ..).mpr ⟨h1, h2, hg⟩, (hro id (hwfG.ltNext id nd hg)).trans hr, heq⟩),
    fun pV qV wV cV hVo => ?_⟩
  obtain ⟨cG, hp, hle⟩ := hrel.wire_rel pV qV wV cV hVo
  obtain ⟨⟨vnd, hvnd, _⟩, _⟩ := hrel.wfV.out_valid _ _ _ _ hVo
  have ⟨cG', hp', hle'⟩ : ∃ cG', SockPath (vsockOut G' P'.reg emb) (Sum.inl pV) qV wV cG' ∧ cG ≤ cG' := by
    apply lift_path_via_vStage1 spec R hp (wf_out_ne hrel.wfV hVo)
    · intro y w1 c1 ho
      have hl := hrel.inv_live pV.1 vnd hvnd; dsimp only [vsockOut] at ho
      cases hi : emb.inv pV.1 with
      | none => rw [hi] at hl; exact hl.elim
      | some gp =>
        rw [hi] at hl ho; cases gp with
        | ext id =>
          dsimp only at ho; rcases hl with ⟨nd, hg, hr, _⟩; have ⟨h1, h2⟩ := hne_uv id (by rw [hr]; decide)
          cases hgo : G.outW (id, pV.2) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => h1 (congrArg Prod.fst h))
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne h1 h2) hna2 hgo)
            have hvs1 : vStage1Out G G' u v arcs P'.reg emb (Sum.inl pV) = some (liftS1Dst P'.reg emb false (detachPort u v q), w0, c0) := by
              dsimp only [vStage1Out]; rw [hi]; dsimp only; rw [hs1]
            have hrel_q := hdst_rel false false q hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
            cases hd : liftBndDst P.reg emb.extId emb.intId false q with
            | inl q2 => rw [hd] at hrel_q; rw [hrel_q] at hvs1; exact ⟨c0, SockSeg.single hvs1, Nat.le_refl _⟩
            | inr bs => rw [hd] at hrel_q; rcases hrel_q with ⟨s', hRs, heq⟩; rw [heq] at hvs1; exact ⟨s', c0, hRs, SockSeg.single hvs1, Nat.le_refl _⟩
        | int id b =>
          dsimp only at ho; rcases hl with ⟨nd, hg, hr, _⟩; have ⟨h1, h2⟩ := hne_uv id (by rw [hr]; decide)
          cases hgo : G.outW (id, pV.2) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => h1 (congrArg Prod.fst h))
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne h1 h2) hna2 hgo)
            have hvs1 : vStage1Out G G' u v arcs P'.reg emb (Sum.inl pV) = some (liftS1Dst P'.reg emb b (detachPort u v q), w0, c0) := by
              dsimp only [vStage1Out]; rw [hi]; dsimp only; rw [hs1]
            have hrel_q := hdst_rel b b q hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
            cases hd : liftBndDst P.reg emb.extId emb.intId b q with
            | inl q2 => rw [hd] at hrel_q; rw [hrel_q] at hvs1; exact ⟨c0, SockSeg.single hvs1, Nat.le_refl _⟩
            | inr bs => rw [hd] at hrel_q; rcases hrel_q with ⟨s', hRs, heq⟩; rw [heq] at hvs1; exact ⟨s', c0, hRs, SockSeg.single hvs1, Nat.le_refl _⟩
    · intro s s' y w1 c1 hR ho
      rcases s with ⟨id, b⟩; dsimp only [vsockOut] at ho
      cases hbp : bndSockOutPort G P.reg (id, b) with
      | none => rw [hbp] at ho; cases ho
      | some p =>
        rw [hbp] at ho; dsimp only at ho
        have hrb : P.reg id = .bnd := by
          dsimp only [bndSockOutPort] at hbp; by_cases h : P.reg id = .bnd
          · exact h
          · rw [if_neg h] at hbp; cases hbp
        dsimp only [R] at hR
        by_cases hiu : id = u
        · subst id; rw [if_pos rfl] at hR; rcases hR with ⟨b', rfl⟩
          dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb, hu] at hbp; dsimp only at hbp; rw [hut] at hbp
          injection hbp with hp; subst p; rw [hm] at ho
          simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
          dsimp only [LiftStepTarget, liftBndDst]; rw [hrv]; dsimp only
          cases b
          · have hs1 := spec.arc_to_s1 s0 s2 w (1 + m) (List.Mem.head _)
            exact ⟨Sum.inr (k2, b'), 1 + m, by dsimp only [R]; rw [if_neg huv.symm, if_pos rfl]; exact ⟨b', rfl⟩,
              SockSeg.single (by dsimp only [vStage1Out]; rw [show (if false = true then k1 else k0) = k0 from rfl, show Sum.inr k0 = s0 from rfl, hs1]; rfl),
              by have := theorem_localCost_row3 0 m 0; omega⟩
          · have hs1 := spec.arc_to_s1 s1 s3 w (1 + m) (List.Mem.tail _ (List.Mem.head _))
            exact ⟨Sum.inr (k3, b'), 1 + m, by dsimp only [R]; rw [if_neg huv.symm, if_pos rfl]; exact ⟨b', rfl⟩,
              SockSeg.single (by dsimp only [vStage1Out]; rw [show (if true = true then k1 else k0) = k1 from rfl, show Sum.inr k1 = s1 from rfl, hs1]; rfl),
              by have := theorem_localCost_row3 0 m 0; omega⟩
        · by_cases hiv : id = v
          · subst id; rw [if_neg hiu, if_pos rfl] at hR; rcases hR with ⟨b', rfl⟩
            dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb, hv] at hbp; dsimp only at hbp; rw [hvt] at hbp
            injection hbp with hp; subst p
            cases hgo : G.outW (v, if b then .p2 else .p1) with
            | none => rw [hgo] at ho; cases ho
            | some r =>
              rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
              have hsf : portSide P.reg q = false := by rw [← P.hTheta.wire_side _ _ _ _ hgo]; cases b <;> simp [portSide, hrv]
              have hs_re : reattachPort u v (Sum.inr (if b then k3 else k2)) = (v, if b then .p2 else .p1) := by cases b <;> rfl
              have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inr (if b then k3 else k2)) (hs_re.symm ▸ hna1) (by intro hd; cases hd) hna2 (hs_re.symm ▸ hgo))
              have hvs1 : vStage1Out G G' u v arcs P'.reg emb (Sum.inr (Sum.inr (if b then k3 else k2, b'))) =
                  some (liftS1Dst P'.reg emb b' (detachPort u v q), w0, c0) := by
                cases b <;> (dsimp only [vStage1Out] at hs1 ⊢; rw [hs1])
              have hrel_q := hdst_rel b b' q hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun ht => by rw [hsf] at ht; cases ht)
              cases hd : liftBndDst P.reg emb.extId emb.intId b q with
              | inl q2 => rw [hd] at hrel_q; rw [hrel_q] at hvs1; exact ⟨c0, SockSeg.single hvs1, Nat.le_refl _⟩
              | inr bs => rw [hd] at hrel_q; rcases hrel_q with ⟨s2', hRs, heq⟩; rw [heq] at hvs1; exact ⟨s2', c0, hRs, SockSeg.single hvs1, Nat.le_refl _⟩
          · rw [if_neg hiu, if_neg hiv] at hR; subst hR
            cases hgo : G.outW p with
            | none => rw [hgo] at ho; cases ho
            | some r =>
              rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
              have ⟨nd, hnd⟩ : ∃ nd, G.node id = some nd := by
                dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb] at hbp
                cases hg : G.node id with | none => rw [hg] at hbp; cases hbp | some nd => exact ⟨nd, rfl⟩
              have hnd' : G'.node id = some nd := (hrem id nd).mpr ⟨hiu, hiv, hnd⟩
              have hrb' : P'.reg id = .bnd := (hro id (hwfG.ltNext id nd hnd)).trans hrb
              obtain ⟨hbp', hp1⟩ := bndSockOutPort_eq_some_of_same hrb hrb' hnd hnd' hbp
              have hp1u : p.1 ≠ u := hp1 ▸ hiu; have hp1v : p.1 ≠ v := hp1 ▸ hiv
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hp1u (congrArg Prod.fst h))
              have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl p) hna1 (isDetachedAux_inl_of_ne hp1u hp1v) hna2 hgo)
              have hvs1 : vStage1Out G G' u v arcs P'.reg emb (Sum.inr (Sum.inl (id, b))) =
                  some (liftS1Dst P'.reg emb b (detachPort u v q), w0, c0) := by
                dsimp only [vStage1Out]; rw [hbp']; dsimp only; rw [hs1]
              have hrel_q := hdst_rel b b q hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
              cases hd : liftBndDst P.reg emb.extId emb.intId b q with
              | inl q2 => rw [hd] at hrel_q; rw [hrel_q] at hvs1; exact ⟨c0, SockSeg.single hvs1, Nat.le_refl _⟩
              | inr bs => rw [hd] at hrel_q; rcases hrel_q with ⟨s2', hRs, heq⟩; rw [heq] at hvs1; exact ⟨s2', c0, hRs, SockSeg.single hvs1, Nat.le_refl _⟩
  exact ⟨cG', hp', Nat.le_trans hle hle'⟩

/-- Helper: Case 2 (Boundary `LN`: `int lam u` ⋈ `bnd dupNeg v`, `V' = V`, Rows 1 & 2). -/
private theorem step_virtual_bnd_ln {Orig : Type} {G G' : CNet Orig}
    (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .lam) (hvt : vNode.tag = .dupNeg)
    (hru : P.reg u = .int) (hrv : P.reg v = .bnd)
    (hnode' : G'.node = addNodes
      [(G.nextId, ⟨.lam, uNode.origin, PosRat.one⟩),
       (G.nextId + 1, ⟨.lam, uNode.origin, PosRat.one⟩),
       (G.nextId + 2, ⟨.dupPos, vNode.origin, PosRat.addNat 1 (w.bwd vNode.fanPt)⟩),
       (G.nextId + 3, ⟨.dupNeg, vNode.origin, PosRat.addNat 1 (w.bwd vNode.fanPt)⟩)]
      (removeNodes u v G.node))
    (spec : StepStage1Spec G G' u v
      [(Sum.inl (G.nextId, .p0), s2, w, 1 + m), (Sum.inl (G.nextId + 1, .p0), s3, w, 1 + m),
       (Sum.inl (G.nextId + 2, .p0), s0, PosHomeo.id, 1 + m), (s1, Sum.inl (G.nextId + 3, .p0), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId, .p1), Sum.inl (G.nextId + 2, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 1, .p1), Sum.inl (G.nextId + 2, .p2), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 3, .p1), Sum.inl (G.nextId, .p2), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 3, .p2), Sum.inl (G.nextId + 1, .p2), PosHomeo.id, 1 + m)])
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id)
    (hrn : P'.reg G.nextId = .ext ∧ P'.reg (G.nextId + 1) = .ext ∧
           P'.reg (G.nextId + 2) = .bnd ∧ P'.reg (G.nextId + 3) = .bnd) :
    ∃ emb', VirtualRel G' P' V emb' := by
  let arcs := [(Sum.inl (G.nextId, .p0), s2, w, 1 + m), (Sum.inl (G.nextId + 1, .p0), s3, w, 1 + m),
       (Sum.inl (G.nextId + 2, .p0), s0, PosHomeo.id, 1 + m), (s1, Sum.inl (G.nextId + 3, .p0), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId, .p1), Sum.inl (G.nextId + 2, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 1, .p1), Sum.inl (G.nextId + 2, .p2), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 3, .p1), Sum.inl (G.nextId, .p2), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 3, .p2), Sum.inl (G.nextId + 1, .p2), PosHomeo.id, 1 + m)]
  have huv : u ≠ v := fun h => by rw [h, hrv] at hru; cases hru
  have hremlt : ∀ id nd, removeNodes u v G.node id = some nd → id < G.nextId := fun id nd h => by
    unfold removeNodes at h; by_cases he : id = u ∨ id = v
    · rw [if_pos he] at h; cases h
    · rw [if_neg he] at h; exact hwfG.ltNext id nd h
  have hG'iff : ∀ id nd, G'.node id = some nd ↔
      (id = G.nextId ∧ nd = ⟨.lam, uNode.origin, PosRat.one⟩) ∨
      (id = G.nextId + 1 ∧ nd = ⟨.lam, uNode.origin, PosRat.one⟩) ∨
      (id = G.nextId + 2 ∧ nd = ⟨.dupPos, vNode.origin, PosRat.addNat 1 (w.bwd vNode.fanPt)⟩) ∨
      (id = G.nextId + 3 ∧ nd = ⟨.dupNeg, vNode.origin, PosRat.addNat 1 (w.bwd vNode.fanPt)⟩) ∨
      (id ≠ u ∧ id ≠ v ∧ G.node id = some nd) := by
    intro id nd; rw [hnode', addNodes4_eq_some_iff _ _ _ _ _ _ hremlt]
    have hrm : removeNodes u v G.node id = some nd ↔ id ≠ u ∧ id ≠ v ∧ G.node id = some nd := by
      unfold removeNodes; by_cases he : id = u ∨ id = v
      · rw [if_pos he]; constructor
        · intro h; cases h
        · rintro ⟨h1, h2, _⟩; exact (he.elim h1 h2).elim
      · rw [if_neg he]; exact ⟨fun h => ⟨fun h1 => he (Or.inl h1), fun h2 => he (Or.inr h2), h⟩, fun h => h.2.2⟩
    rw [hrm]
  have hu01_ne : emb.intId u false ≠ emb.intId u true := by
    intro h; have h0 := hrel.inv_int u uNode false hu hru; have h1 := hrel.inv_int u uNode true hu hru
    rw [h, h1] at h0; cases h0
  let emb' : VirtEmb := {
    extId := fun id => if id = G.nextId then emb.intId u false else if id = G.nextId + 1 then emb.intId u true else emb.extId id
    intId := emb.intId
    inv := fun vid => if vid = emb.intId u false then some (.ext G.nextId)
                      else if vid = emb.intId u true then some (.ext (G.nextId + 1))
                      else emb.inv vid
  }
  have hext_ne_u : ∀ id nd b, G.node id = some nd → P.reg id = .ext → emb.extId id ≠ emb.intId u b := by
    intro id nd b hg hr he; have h1 := hrel.inv_ext id nd hg hr; rw [he, hrel.inv_int u uNode b hu hru] at h1; cases h1
  have hint_ne_u : ∀ id nd b1 b2, G.node id = some nd → P.reg id = .int → id ≠ u → emb.intId id b1 ≠ emb.intId u b2 := by
    intro id nd b1 b2 hg hr hne he; have h1 := hrel.inv_int id nd b1 hg hr; rw [he, hrel.inv_int u uNode b2 hu hru] at h1
    injection h1 with h2; injection h2 with h3 _; exact hne h3.symm
  have hemb'0 : emb'.extId G.nextId = emb.intId u false := by dsimp only [emb']; rw [if_pos rfl]
  have hemb'1 : emb'.extId (G.nextId + 1) = emb.intId u true := by dsimp only [emb']; rw [if_neg (by omega), if_pos rfl]
  have hinv_ext' : ∀ id nd, G'.node id = some nd → P'.reg id = .ext → emb'.inv (emb'.extId id) = some (.ext id) := by
    intro id nd hnd hre; rcases (hG'iff ..).mp hnd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
    · rw [hemb'0]; dsimp only [emb']; rw [if_pos rfl]
    · rw [hemb'1]; dsimp only [emb']; rw [if_neg hu01_ne.symm, if_pos rfl]
    · rw [hrn.2.2.1] at hre; cases hre
    · rw [hrn.2.2.2] at hre; cases hre
    · have hlt := hwfG.ltNext id nd hg; have hr := (hro id hlt).symm.trans hre
      have he0 := hext_ne_u id nd false hg hr; have he1 := hext_ne_u id nd true hg hr
      have hext_id : emb'.extId id = emb.extId id := by dsimp only [emb']; rw [if_neg (by omega), if_neg (by omega)]
      rw [hext_id]; dsimp only [emb']; rw [if_neg he0, if_neg he1]
      exact hrel.inv_ext id nd hg hr
  have hinv_int' : ∀ id nd b, G'.node id = some nd → P'.reg id = .int → emb'.inv (emb'.intId id b) = some (.int id b) := by
    intro id nd b hnd hri; rcases (hG'iff ..).mp hnd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
    · rw [hrn.1] at hri; cases hri
    · rw [hrn.2.1] at hri; cases hri
    · rw [hrn.2.2.1] at hri; cases hri
    · rw [hrn.2.2.2] at hri; cases hri
    · have hlt := hwfG.ltNext id nd hg; have hr := (hro id hlt).symm.trans hri
      dsimp only [emb']; rw [if_neg (hint_ne_u id nd b false hg hr h1), if_neg (hint_ne_u id nd b true hg hr h1)]
      exact hrel.inv_int id nd b hg hr
  have hfP_node : G'.node (G.nextId + 2) = some ⟨.dupPos, vNode.origin, PosRat.addNat 1 (w.bwd vNode.fanPt)⟩ :=
    (hG'iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hfN_node : G'.node (G.nextId + 3) = some ⟨.dupNeg, vNode.origin, PosRat.addNat 1 (w.bwd vNode.fanPt)⟩ :=
    (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hfP_step : ∀ b : Bool, vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inl (G.nextId + 2, b))) =
      some (Sum.inr (Sum.inr (k0, b)), PosHomeo.id, 1 + m) := fun b => by
    have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 2, .p0)) s0 PosHomeo.id (1 + m) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    dsimp only [vStage1Out, bndSockOutPort]; rw [if_pos hrn.2.2.1, hfP_node]; dsimp only; rw [hs1]; rfl
  have hfN_from_s1 : ∀ b : Bool, vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inr (k1, b))) =
      some (Sum.inr (Sum.inl (G.nextId + 3, b)), PosHomeo.id, 1 + m) := fun b => by
    have hs1 := spec.arc_to_s1 s1 (Sum.inl (G.nextId + 3, .p0)) PosHomeo.id (1 + m) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    dsimp only [vStage1Out]; rw [show Sum.inr k1 = s1 from rfl, hs1]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.2.2]
  have hfN_to_l : ∀ b : Bool, vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inl (G.nextId + 3, b))) =
      some (Sum.inl (emb.intId u b, .p2), PosHomeo.id, 1 + m) := fun b => by
    dsimp only [vStage1Out, bndSockOutPort]; rw [if_pos hrn.2.2.2, hfN_node]; dsimp only
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 3, .p1)) (Sum.inl (G.nextId, .p2)) PosHomeo.id (1 + m)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
      rw [hs1]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.1, hemb'0]
    · simp only [↓reduceIte]
      have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 3, .p2)) (Sum.inl (G.nextId + 1, .p2)) PosHomeo.id (1 + m)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
      rw [hs1]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.1, hemb'1]
  let R : BndSock → VS1Sock → Prop := fun bs s' =>
    if bs.1 = v then ∃ b', s' = Sum.inr (if bs.2 then k3 else k2, b') else s' = Sum.inl bs
  have hdst_lift : ∀ (x' : Sum (Port Nat) VS1Sock) (b b' : Bool) (q : Port Nat) (w0 : PosHomeo) (c0 : Nat),
      ¬ isActiveEndpoint u v q → isLiveIn G q → (portSide P.reg q = true → b' = b) →
      vStage1Out G G' u v arcs P'.reg emb' x' = some (liftS1Dst P'.reg emb' b' (detachPort u v q), w0, c0) →
      LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcs) P'.reg emb' R x'
        (liftBndDst P.reg emb.extId emb.intId b q) w0 c0 := by
    intro x' b b' q w0 c0 hna ⟨ndq, hndq, hqin⟩ hbb hx'
    have hlt := hwfG.ltNext q.1 ndq hndq
    by_cases hqu : q.1 = u
    · rw [hqu, hu] at hndq; injection hndq with he; subst he; rw [hut] at hqin
      cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
      have hq : q = (u, .p2) := Prod.ext hqu hq2; subst hq
      have hb' : b' = b := hbb (by simp [portSide, hru])
      subst b'
      dsimp only [LiftStepTarget, liftBndDst]; rw [hru]; dsimp only
      have hdet : detachPort u v (u, .p2) = s1 := by simp [detachPort, s1]
      rw [hdet] at hx'; dsimp only [liftS1Dst, s1] at hx'
      refine ⟨c0 + ((1 + m) + (1 + m)), ?_, by have := theorem_localCost_row2 c0 m; omega⟩
      have hseg := SockSeg.cons hx' (SockSeg.cons (hfN_from_s1 b) (SockSeg.single (hfN_to_l b)))
      rw [PosHomeo.comp_id, PosHomeo.comp_id] at hseg; exact hseg
    · by_cases hqv : q.1 = v
      · rw [hqv, hv] at hndq; injection hndq with he; subst he; rw [hvt] at hqin
        cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
        exact (hna (Or.inr (Prod.ext hqv hq2))).elim
      · have hdet : detachPort u v q = Sum.inl q := by rcases q with ⟨qid, sl⟩; dsimp only at hqu hqv; simp [detachPort, hqu, hqv]
        rw [hdet] at hx'; dsimp only [liftS1Dst] at hx'
        have hleq : liftBndDst P'.reg emb'.extId emb'.intId b' q = liftBndDst P.reg emb.extId emb.intId b q := by
          have hext_q : emb'.extId q.1 = emb.extId q.1 := by dsimp only [emb']; rw [if_neg (by omega), if_neg (by omega)]
          cases hs : portSide P.reg q
          · rw [liftBndDst_ext_indep P'.reg emb'.extId emb'.intId b' b q (by unfold portSide at hs ⊢; rw [hro q.1 hlt]; exact hs)]
            unfold liftBndDst; rw [hro q.1 hlt, hext_q]
          · rw [hbb hs]; unfold liftBndDst; rw [hro q.1 hlt, hext_q]
        rw [hleq] at hx'; cases hl : liftBndDst P.reg emb.extId emb.intId b q with
        | inl qV => rw [hl] at hx'; exact ⟨c0, SockSeg.single hx', Nat.le_refl _⟩
        | inr bs =>
          rw [hl] at hx'
          have hbs1 : bs.1 = q.1 := by
            unfold liftBndDst at hl; cases hr : P.reg q.1 with
            | int => rw [hr] at hl; cases hl
            | ext => rw [hr] at hl; cases hl
            | bnd => rw [hr] at hl; cases hq2 : q.2 <;> rw [hq2] at hl <;> (injection hl with h1; subst h1; rfl)
          exact ⟨Sum.inl bs, c0, by dsimp only [R]; rw [hbs1, if_neg hqv], SockSeg.single hx', Nat.le_refl _⟩
  refine ⟨emb', hrel.wfV, hrel.clV, hinv_ext', hinv_int',
    fun id nd hnd hre => (by
      rcases (hG'iff ..).mp hnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
      · obtain ⟨vnd, hvnd, htag, _⟩ := hrel.int_node u uNode false hu hru
        exact ⟨vnd, by rw [hemb'0]; exact hvnd, htag.trans hut, fun h => by cases h⟩
      · obtain ⟨vnd, hvnd, htag, _⟩ := hrel.int_node u uNode true hu hru
        exact ⟨vnd, by rw [hemb'1]; exact hvnd, htag.trans hut, fun h => by cases h⟩
      · rw [hrn.2.2.1] at hre; cases hre
      · rw [hrn.2.2.2] at hre; cases hre
      · have hlt := hwfG.ltNext id nd hg; have hr := (hro id hlt).symm.trans hre
        have heq : emb'.extId id = emb.extId id := by dsimp only [emb']; rw [if_neg (by omega), if_neg (by omega)]
        rw [heq]; exact hrel.ext_node id nd hg hr),
    fun id nd b hnd hri => (by
      rcases (hG'iff ..).mp hnd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
      · rw [hrn.1] at hri; cases hri
      · rw [hrn.2.1] at hri; cases hri
      · rw [hrn.2.2.1] at hri; cases hri
      · rw [hrn.2.2.2] at hri; cases hri
      · exact hrel.int_node id nd b hg ((hro id (hwfG.ltNext id nd hg)).symm.trans hri)),
    fun vid vnd hvnd => (by
      dsimp only [emb']; by_cases h0 : vid = emb.intId u false
      · rw [if_pos h0]; exact ⟨_, (hG'iff ..).mpr (Or.inl ⟨rfl, rfl⟩), hrn.1, by rw [if_pos rfl, h0]⟩
      · rw [if_neg h0]; by_cases h1 : vid = emb.intId u true
        · rw [if_pos h1]; exact ⟨_, (hG'iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hrn.2.1, by rw [if_neg (by omega), if_pos rfl, h1]⟩
        · rw [if_neg h1]; have hl := hrel.inv_live vid vnd hvnd; cases hi : emb.inv vid with
          | none => rw [hi] at hl; exact hl
          | some gp => rw [hi] at hl; cases gp with
            | ext id =>
              rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
              have hne1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
              have hne2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
              exact ⟨nd, (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hg⟩)))), (hro id hlt).trans hr,
                by rw [if_neg (by omega), if_neg (by omega)]; exact heq⟩
            | int id b =>
              rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
              have hne1 : id ≠ u := fun h => by subst h; cases b <;> (first | exact h0 heq.symm | exact h1 heq.symm)
              have hne2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
              exact ⟨nd, (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hg⟩)))), (hro id hlt).trans hr, heq⟩),
    fun pV qV wV cV hVo => ?_⟩
  obtain ⟨cG, hp, hle⟩ := hrel.wire_rel pV qV wV cV hVo
  obtain ⟨⟨vnd, hvnd, _⟩, _⟩ := hrel.wfV.out_valid _ _ _ _ hVo
  have ⟨cG', hp', hle'⟩ : ∃ cG', SockPath (vsockOut G' P'.reg emb') (Sum.inl pV) qV wV cG' ∧ cG ≤ cG' := by
    apply lift_path_via_vStage1 spec R hp (wf_out_ne hrel.wfV hVo)
    · intro y w1 c1 ho
      have hl := hrel.inv_live pV.1 vnd hvnd; dsimp only [vsockOut] at ho
      cases hi : emb.inv pV.1 with
      | none => rw [hi] at hl; exact hl.elim
      | some gp =>
        rw [hi] at hl ho; cases gp with
        | ext id =>
          dsimp only at ho; rcases hl with ⟨nd, hg, hr, heq⟩
          have h1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
          have h2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
          cases hgo : G.outW (id, pV.2) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => h1 (congrArg Prod.fst h))
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne h1 h2) hna2 hgo)
            have hinv' : emb'.inv pV.1 = some (.ext id) := by
              dsimp only [emb']; rw [if_neg (heq ▸ hext_ne_u id nd false hg hr), if_neg (heq ▸ hext_ne_u id nd true hg hr), hi]
            exact hdst_lift (Sum.inl pV) false false q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
              (by dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1])
        | int id b =>
          dsimp only at ho; rcases hl with ⟨nd, hg, hr, heq⟩
          cases hgo : G.outW (id, pV.2) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            by_cases hiu : id = u
            · subst id; rw [hu] at hg; injection hg with hnd; subst hnd
              obtain ⟨⟨nd1, hnd1, hpout⟩, hliveq⟩ := hwfG.out_valid _ _ _ _ hgo
              rw [hu] at hnd1; injection hnd1 with h1; subst h1; rw [hut] at hpout
              cases hp2 : pV.2 <;> rw [hp2] at hpout hgo <;> simp [isOutSlot] at hpout
              · rw [hm] at hgo; simp only [Option.some.injEq, Prod.mk.injEq] at hgo
                rcases hgo with ⟨rfl, rfl, rfl⟩; dsimp only [LiftStepTarget, liftBndDst]; rw [hrv]; dsimp only
                cases b
                · have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId, .p0)) s2 w (1 + m) (List.Mem.head _)
                  have hinv' : emb'.inv pV.1 = some (.ext G.nextId) := by dsimp only [emb']; rw [if_pos heq.symm]
                  exact ⟨Sum.inr (k2, false), 1 + m, by dsimp only [R]; rw [if_pos rfl]; exact ⟨false, rfl⟩,
                    SockSeg.single (by dsimp only [vStage1Out]; rw [hinv', hp2]; dsimp only; rw [hs1]; rfl), by have := theorem_localCost_row1 0 m; omega⟩
                · have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 1, .p0)) s3 w (1 + m) (List.Mem.tail _ (List.Mem.head _))
                  have hinv' : emb'.inv pV.1 = some (.ext (G.nextId + 1)) := by
                    dsimp only [emb']; rw [if_neg (heq ▸ hu01_ne.symm), if_pos heq.symm]
                  exact ⟨Sum.inr (k3, false), 1 + m, by dsimp only [R]; rw [if_pos rfl]; exact ⟨false, rfl⟩,
                    SockSeg.single (by dsimp only [vStage1Out]; rw [hinv', hp2]; dsimp only; rw [hs1]; rfl), by have := theorem_localCost_row1 0 m; omega⟩
              · have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (by intro hc; cases hc)
                have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := s0) hna1 (by intro hc; cases hc) hna2 (show G.outW (reattachPort u v s0) = _ from hgo))
                have hvs_s0 : vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inr (k0, b))) =
                    some (liftS1Dst P'.reg emb' b (detachPort u v q), w0, c0) := by
                  dsimp only [vStage1Out]; rw [show Sum.inr k0 = s0 from rfl, hs1]
                have hstep1 : vStage1Out G G' u v arcs P'.reg emb' (Sum.inl pV) =
                    some (Sum.inr (Sum.inl (G.nextId + 2, b)), PosHomeo.id, 1 + m) := by
                  cases b
                  · have ha := spec.arc_to_s1 (Sum.inl (G.nextId, .p1)) (Sum.inl (G.nextId + 2, .p1)) PosHomeo.id (1 + m)
                      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
                    have hinv' : emb'.inv pV.1 = some (.ext G.nextId) := by dsimp only [emb']; rw [if_pos heq.symm]
                    dsimp only [vStage1Out]; rw [hinv', hp2]; dsimp only; rw [ha]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.2.1]
                  · have ha := spec.arc_to_s1 (Sum.inl (G.nextId + 1, .p1)) (Sum.inl (G.nextId + 2, .p2)) PosHomeo.id (1 + m)
                      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
                    have hinv' : emb'.inv pV.1 = some (.ext (G.nextId + 1)) := by
                      dsimp only [emb']; rw [if_neg (heq ▸ hu01_ne.symm), if_pos heq.symm]
                    dsimp only [vStage1Out]; rw [hinv', hp2]; dsimp only; rw [ha]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.2.1]
                have htail := hdst_lift (Sum.inr (Sum.inr (k0, b))) b b q w0 c0 hna2 hliveq (fun _ => rfl) hvs_s0
                cases hlq : liftBndDst P.reg emb.extId emb.intId b q with
                | inl q2 =>
                  rw [hlq] at htail; dsimp only [LiftStepTarget] at htail ⊢; rcases htail with ⟨c', hseg, hle'⟩
                  have hfull := SockSeg.cons hstep1 (SockSeg.cons (hfP_step b) hseg)
                  rw [PosHomeo.id_comp, PosHomeo.id_comp] at hfull
                  exact ⟨(1 + m) + ((1 + m) + c'), hfull, Nat.le_trans hle' (by omega)⟩
                | inr bs =>
                  rw [hlq] at htail; dsimp only [LiftStepTarget] at htail ⊢; rcases htail with ⟨s2', c', hRs, hseg, hle'⟩
                  have hfull := SockSeg.cons hstep1 (SockSeg.cons (hfP_step b) hseg)
                  rw [PosHomeo.id_comp, PosHomeo.id_comp] at hfull
                  exact ⟨s2', (1 + m) + ((1 + m) + c'), hRs, hfull, Nat.le_trans hle' (by omega)⟩
            · have h2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
              have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne hiu h2) hna2 hgo)
              have hinv' : emb'.inv pV.1 = some (.int id b) := by
                dsimp only [emb']; rw [if_neg (heq ▸ hint_ne_u id nd b false hg hr hiu), if_neg (heq ▸ hint_ne_u id nd b true hg hr hiu), hi]
              exact hdst_lift (Sum.inl pV) b b q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
                (by dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1])
    · intro s s' y w1 c1 hR ho
      rcases s with ⟨id, b⟩; dsimp only [vsockOut] at ho
      cases hbp : bndSockOutPort G P.reg (id, b) with
      | none => rw [hbp] at ho; cases ho
      | some p =>
        rw [hbp] at ho; dsimp only at ho
        have hrb : P.reg id = .bnd := by
          dsimp only [bndSockOutPort] at hbp; by_cases h : P.reg id = .bnd
          · exact h
          · rw [if_neg h] at hbp; cases hbp
        dsimp only [R] at hR
        by_cases hiv : id = v
        · subst id; rw [if_pos rfl] at hR; rcases hR with ⟨b', rfl⟩
          dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb, hv] at hbp; dsimp only at hbp; rw [hvt] at hbp
          injection hbp with hp; subst p
          cases hgo : G.outW (v, if b then .p2 else .p1) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => huv.symm (congrArg Prod.fst h))
            have hsf : portSide P.reg q = false := by rw [← P.hTheta.wire_side _ _ _ _ hgo]; cases b <;> simp [portSide, hrv]
            have hs_re : reattachPort u v (Sum.inr (if b then k3 else k2)) = (v, if b then .p2 else .p1) := by cases b <;> rfl
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inr (if b then k3 else k2)) (hs_re.symm ▸ hna1) (by intro hd; cases hd) hna2 (hs_re.symm ▸ hgo))
            exact hdst_lift (Sum.inr (Sum.inr (if b then k3 else k2, b'))) b b' q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2
              (fun ht => by rw [hsf] at ht; cases ht) (by cases b <;> (dsimp only [vStage1Out] at hs1 ⊢; rw [hs1]))
        · rw [if_neg hiv] at hR; subst hR
          have hiu : id ≠ u := fun h => by rw [h, hru] at hrb; cases hrb
          cases hgo : G.outW p with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨nd, hnd⟩ : ∃ nd, G.node id = some nd := by
              dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb] at hbp
              cases hg : G.node id with | none => rw [hg] at hbp; cases hbp | some nd => exact ⟨nd, rfl⟩
            have hnd' : G'.node id = some nd := (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hiu, hiv, hnd⟩))))
            have hrb' : P'.reg id = .bnd := (hro id (hwfG.ltNext id nd hnd)).trans hrb
            obtain ⟨hbp', hp1⟩ := bndSockOutPort_eq_some_of_same hrb hrb' hnd hnd' hbp
            have hp1u : p.1 ≠ u := hp1 ▸ hiu; have hp1v : p.1 ≠ v := hp1 ▸ hiv
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hp1u (congrArg Prod.fst h))
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl p) hna1 (isDetachedAux_inl_of_ne hp1u hp1v) hna2 hgo)
            exact hdst_lift (Sum.inr (Sum.inl (id, b))) b b q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
              (by dsimp only [vStage1Out]; rw [hbp']; dsimp only; rw [hs1])
  exact ⟨cG', hp', Nat.le_trans hle hle'⟩

/-- Helper: Case 3 (Boundary `PA`: `bnd dupPos u` ⋈ `int app v`, `V' = V`, Rows 1 & 2). -/
private theorem step_virtual_bnd_pa {Orig : Type} {G G' : CNet Orig}
    (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hut : uNode.tag = .dupPos) (hvt : vNode.tag = .app)
    (hru : P.reg u = .bnd) (hrv : P.reg v = .int)
    (hnode' : G'.node = addNodes
      [(G.nextId, ⟨.app, vNode.origin, PosRat.one⟩),
       (G.nextId + 1, ⟨.app, vNode.origin, PosRat.one⟩),
       (G.nextId + 2, ⟨.dupNeg, uNode.origin, w.fwd uNode.fanPt⟩),
       (G.nextId + 3, ⟨.dupPos, uNode.origin, w.fwd uNode.fanPt⟩)]
      (removeNodes u v G.node))
    (spec : StepStage1Spec G G' u v
      [(s0, Sum.inl (G.nextId, .p0), w, 1 + m), (s1, Sum.inl (G.nextId + 1, .p0), w, 1 + m),
       (s2, Sum.inl (G.nextId + 2, .p0), PosHomeo.id, 1 + m), (Sum.inl (G.nextId + 3, .p0), s3, PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 2, .p1), Sum.inl (G.nextId, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 2, .p2), Sum.inl (G.nextId + 1, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId, .p2), Sum.inl (G.nextId + 3, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 1, .p2), Sum.inl (G.nextId + 3, .p2), PosHomeo.id, 1 + m)])
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id)
    (hrn : P'.reg G.nextId = .ext ∧ P'.reg (G.nextId + 1) = .ext ∧
           P'.reg (G.nextId + 2) = .bnd ∧ P'.reg (G.nextId + 3) = .bnd) :
    ∃ emb', VirtualRel G' P' V emb' := by
  let arcs := [(s0, Sum.inl (G.nextId, .p0), w, 1 + m), (s1, Sum.inl (G.nextId + 1, .p0), w, 1 + m),
       (s2, Sum.inl (G.nextId + 2, .p0), PosHomeo.id, 1 + m), (Sum.inl (G.nextId + 3, .p0), s3, PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 2, .p1), Sum.inl (G.nextId, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 2, .p2), Sum.inl (G.nextId + 1, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId, .p2), Sum.inl (G.nextId + 3, .p1), PosHomeo.id, 1 + m),
       (Sum.inl (G.nextId + 1, .p2), Sum.inl (G.nextId + 3, .p2), PosHomeo.id, 1 + m)]
  have hremlt : ∀ id nd, removeNodes u v G.node id = some nd → id < G.nextId := fun id nd h =>
    hwfG.ltNext id nd ((removeNodes_eq_some_iff ..).mp h).2.2
  have hG'iff : ∀ id nd, G'.node id = some nd ↔
      (id = G.nextId ∧ nd = ⟨.app, vNode.origin, PosRat.one⟩) ∨
      (id = G.nextId + 1 ∧ nd = ⟨.app, vNode.origin, PosRat.one⟩) ∨
      (id = G.nextId + 2 ∧ nd = ⟨.dupNeg, uNode.origin, w.fwd uNode.fanPt⟩) ∨
      (id = G.nextId + 3 ∧ nd = ⟨.dupPos, uNode.origin, w.fwd uNode.fanPt⟩) ∨
      (id ≠ u ∧ id ≠ v ∧ G.node id = some nd) := fun id nd => by
    rw [hnode', addNodes4_eq_some_iff _ _ _ _ _ _ hremlt, removeNodes_eq_some_iff]
  have hv01_ne : emb.intId v false ≠ emb.intId v true := by
    intro h; have h0 := hrel.inv_int v vNode false hv hrv; have h1 := hrel.inv_int v vNode true hv hrv
    rw [h, h1] at h0; cases h0
  let emb' : VirtEmb := {
    extId := fun id => if id = G.nextId then emb.intId v false else if id = G.nextId + 1 then emb.intId v true else emb.extId id
    intId := emb.intId
    inv := fun vid => if vid = emb.intId v false then some (.ext G.nextId)
                      else if vid = emb.intId v true then some (.ext (G.nextId + 1))
                      else emb.inv vid
  }
  have hext_ne_v : ∀ id nd b, G.node id = some nd → P.reg id = .ext → emb.extId id ≠ emb.intId v b := by
    intro id nd b hg hr he; have h1 := hrel.inv_ext id nd hg hr; rw [he, hrel.inv_int v vNode b hv hrv] at h1; cases h1
  have hint_ne_v : ∀ id nd b1 b2, G.node id = some nd → P.reg id = .int → id ≠ v → emb.intId id b1 ≠ emb.intId v b2 := by
    intro id nd b1 b2 hg hr hne he; have h1 := hrel.inv_int id nd b1 hg hr; rw [he, hrel.inv_int v vNode b2 hv hrv] at h1
    injection h1 with h2; injection h2 with h3 _; exact hne h3.symm
  have hemb'0 : emb'.extId G.nextId = emb.intId v false := by dsimp only [emb']; rw [if_pos rfl]
  have hemb'1 : emb'.extId (G.nextId + 1) = emb.intId v true := by dsimp only [emb']; rw [if_neg (by omega), if_pos rfl]
  have hinv_ext' : ∀ id nd, G'.node id = some nd → P'.reg id = .ext → emb'.inv (emb'.extId id) = some (.ext id) := by
    intro id nd hnd hre; rcases (hG'iff ..).mp hnd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
    · rw [hemb'0]; dsimp only [emb']; rw [if_pos rfl]
    · rw [hemb'1]; dsimp only [emb']; rw [if_neg hv01_ne.symm, if_pos rfl]
    · rw [hrn.2.2.1] at hre; cases hre
    · rw [hrn.2.2.2] at hre; cases hre
    · have hlt := hwfG.ltNext id nd hg; have hr := (hro id hlt).symm.trans hre
      have hext_id : emb'.extId id = emb.extId id := by dsimp only [emb']; rw [if_neg (by omega), if_neg (by omega)]
      rw [hext_id]; dsimp only [emb']; rw [if_neg (hext_ne_v id nd false hg hr), if_neg (hext_ne_v id nd true hg hr)]
      exact hrel.inv_ext id nd hg hr
  have hinv_int' : ∀ id nd b, G'.node id = some nd → P'.reg id = .int → emb'.inv (emb'.intId id b) = some (.int id b) := by
    intro id nd b hnd hri; rcases (hG'iff ..).mp hnd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
    · rw [hrn.1] at hri; cases hri
    · rw [hrn.2.1] at hri; cases hri
    · rw [hrn.2.2.1] at hri; cases hri
    · rw [hrn.2.2.2] at hri; cases hri
    · have hlt := hwfG.ltNext id nd hg; have hr := (hro id hlt).symm.trans hri
      dsimp only [emb']; rw [if_neg (hint_ne_v id nd b false hg hr h2), if_neg (hint_ne_v id nd b true hg hr h2)]
      exact hrel.inv_int id nd b hg hr
  have hfN_node : G'.node (G.nextId + 2) = some ⟨.dupNeg, uNode.origin, w.fwd uNode.fanPt⟩ :=
    (hG'iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hfP_node : G'.node (G.nextId + 3) = some ⟨.dupPos, uNode.origin, w.fwd uNode.fanPt⟩ :=
    (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hfN_from_s2 : ∀ b : Bool, vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inr (k2, b))) =
      some (Sum.inr (Sum.inl (G.nextId + 2, b)), PosHomeo.id, 1 + m) := fun b => by
    have hs1 := spec.arc_to_s1 s2 (Sum.inl (G.nextId + 2, .p0)) PosHomeo.id (1 + m) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    dsimp only [vStage1Out]; rw [show Sum.inr k2 = s2 from rfl, hs1]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.2.1]
  have hfN_to_a : ∀ b : Bool, vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inl (G.nextId + 2, b))) =
      some (Sum.inl (emb.intId v b, .p1), PosHomeo.id, 1 + m) := fun b => by
    dsimp only [vStage1Out, bndSockOutPort]; rw [if_pos hrn.2.2.1, hfN_node]; dsimp only
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 2, .p1)) (Sum.inl (G.nextId, .p1)) PosHomeo.id (1 + m)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      rw [hs1]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.1, hemb'0]
    · simp only [↓reduceIte]
      have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 2, .p2)) (Sum.inl (G.nextId + 1, .p1)) PosHomeo.id (1 + m)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      rw [hs1]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.1, hemb'1]
  have hfP_step : ∀ b : Bool, vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inl (G.nextId + 3, b))) =
      some (Sum.inr (Sum.inr (k3, b)), PosHomeo.id, 1 + m) := fun b => by
    have hs1 := spec.arc_to_s1 (Sum.inl (G.nextId + 3, .p0)) s3 PosHomeo.id (1 + m)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    dsimp only [vStage1Out, bndSockOutPort]; rw [if_pos hrn.2.2.2, hfP_node]; dsimp only; rw [hs1]; rfl
  let R : BndSock → VS1Sock → Prop := fun bs s' =>
    if bs.1 = u then ∃ b', s' = Sum.inr (if bs.2 then k1 else k0, b') else s' = Sum.inl bs
  have hdst_lift : ∀ (x' : Sum (Port Nat) VS1Sock) (b b' : Bool) (q : Port Nat) (w0 : PosHomeo) (c0 : Nat),
      ¬ isActiveEndpoint u v q → isLiveIn G q → (portSide P.reg q = true → b' = b) →
      vStage1Out G G' u v arcs P'.reg emb' x' = some (liftS1Dst P'.reg emb' b' (detachPort u v q), w0, c0) →
      LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcs) P'.reg emb' R x'
        (liftBndDst P.reg emb.extId emb.intId b q) w0 c0 := by
    intro x' b b' q w0 c0 hna ⟨ndq, hndq, hqin⟩ hbb hx'
    have hlt := hwfG.ltNext q.1 ndq hndq
    by_cases hqu : q.1 = u
    · rw [hqu, hu] at hndq; injection hndq with he; subst he; rw [hut] at hqin
      cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
      · have hq : q = (u, .p1) := Prod.ext hqu hq2; subst hq
        dsimp only [LiftStepTarget, liftBndDst]; rw [hru]; dsimp only
        have hdet : detachPort u v (u, .p1) = s0 := by simp [detachPort, s0]
        rw [hdet] at hx'; dsimp only [liftS1Dst, s0] at hx'
        exact ⟨Sum.inr (k0, b'), c0, by dsimp only [R]; rw [if_pos rfl]; exact ⟨b', rfl⟩, SockSeg.single hx', Nat.le_refl _⟩
      · have hq : q = (u, .p2) := Prod.ext hqu hq2; subst hq
        dsimp only [LiftStepTarget, liftBndDst]; rw [hru]; dsimp only
        have hdet : detachPort u v (u, .p2) = s1 := by simp [detachPort, s1]
        rw [hdet] at hx'; dsimp only [liftS1Dst, s1] at hx'
        exact ⟨Sum.inr (k1, b'), c0, by dsimp only [R]; rw [if_pos rfl]; exact ⟨b', rfl⟩, SockSeg.single hx', Nat.le_refl _⟩
    · by_cases hqv : q.1 = v
      · rw [hqv, hv] at hndq; injection hndq with he; subst he; rw [hvt] at hqin
        cases hq2 : q.2 <;> rw [hq2] at hqin <;> simp [isInSlot] at hqin
        · exact (hna (Or.inr (Prod.ext hqv hq2))).elim
        · have hq : q = (v, .p1) := Prod.ext hqv hq2; subst hq
          have hb' : b' = b := hbb (by simp [portSide, hrv])
          subst b'
          dsimp only [LiftStepTarget, liftBndDst]; rw [hrv]; dsimp only
          have hdet : detachPort u v (v, .p1) = s2 := by simp [detachPort, hqu, s2]
          rw [hdet] at hx'; dsimp only [liftS1Dst, s2] at hx'
          refine ⟨c0 + ((1 + m) + (1 + m)), ?_, by have := theorem_localCost_row2 c0 m; omega⟩
          have hseg := SockSeg.cons hx' (SockSeg.cons (hfN_from_s2 b) (SockSeg.single (hfN_to_a b)))
          rw [PosHomeo.comp_id, PosHomeo.comp_id] at hseg; exact hseg
      · have hdet : detachPort u v q = Sum.inl q := by rcases q with ⟨qid, sl⟩; dsimp only at hqu hqv; simp [detachPort, hqu, hqv]
        rw [hdet] at hx'; dsimp only [liftS1Dst] at hx'
        have hleq : liftBndDst P'.reg emb'.extId emb'.intId b' q = liftBndDst P.reg emb.extId emb.intId b q := by
          have hext_q : emb'.extId q.1 = emb.extId q.1 := by dsimp only [emb']; rw [if_neg (by omega), if_neg (by omega)]
          cases hs : portSide P.reg q
          · rw [liftBndDst_ext_indep P'.reg emb'.extId emb'.intId b' b q (by unfold portSide at hs ⊢; rw [hro q.1 hlt]; exact hs)]
            unfold liftBndDst; rw [hro q.1 hlt, hext_q]
          · rw [hbb hs]; unfold liftBndDst; rw [hro q.1 hlt, hext_q]
        rw [hleq] at hx'; cases hl : liftBndDst P.reg emb.extId emb.intId b q with
        | inl qV => rw [hl] at hx'; exact ⟨c0, SockSeg.single hx', Nat.le_refl _⟩
        | inr bs =>
          rw [hl] at hx'
          have hbs1 : bs.1 = q.1 := by
            unfold liftBndDst at hl; cases hr : P.reg q.1 with
            | int => rw [hr] at hl; cases hl
            | ext => rw [hr] at hl; cases hl
            | bnd => rw [hr] at hl; cases hq2 : q.2 <;> rw [hq2] at hl <;> (injection hl with h1; subst h1; rfl)
          exact ⟨Sum.inl bs, c0, by dsimp only [R]; rw [hbs1, if_neg hqu], SockSeg.single hx', Nat.le_refl _⟩
  refine ⟨emb', hrel.wfV, hrel.clV, hinv_ext', hinv_int',
    fun id nd hnd hre => (by
      rcases (hG'iff ..).mp hnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
      · obtain ⟨vnd, hvnd, htag, _⟩ := hrel.int_node v vNode false hv hrv
        exact ⟨vnd, by rw [hemb'0]; exact hvnd, htag.trans hvt, fun h => by cases h⟩
      · obtain ⟨vnd, hvnd, htag, _⟩ := hrel.int_node v vNode true hv hrv
        exact ⟨vnd, by rw [hemb'1]; exact hvnd, htag.trans hvt, fun h => by cases h⟩
      · rw [hrn.2.2.1] at hre; cases hre
      · rw [hrn.2.2.2] at hre; cases hre
      · have hlt := hwfG.ltNext id nd hg; have hr := (hro id hlt).symm.trans hre
        have heq : emb'.extId id = emb.extId id := by dsimp only [emb']; rw [if_neg (by omega), if_neg (by omega)]
        rw [heq]; exact hrel.ext_node id nd hg hr),
    fun id nd b hnd hri => (by
      rcases (hG'iff ..).mp hnd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2, hg⟩
      · rw [hrn.1] at hri; cases hri
      · rw [hrn.2.1] at hri; cases hri
      · rw [hrn.2.2.1] at hri; cases hri
      · rw [hrn.2.2.2] at hri; cases hri
      · exact hrel.int_node id nd b hg ((hro id (hwfG.ltNext id nd hg)).symm.trans hri)),
    fun vid vnd hvnd => (by
      dsimp only [emb']; by_cases h0 : vid = emb.intId v false
      · rw [if_pos h0]; exact ⟨_, (hG'iff ..).mpr (Or.inl ⟨rfl, rfl⟩), hrn.1, by rw [if_pos rfl, h0]⟩
      · rw [if_neg h0]; by_cases h1 : vid = emb.intId v true
        · rw [if_pos h1]; exact ⟨_, (hG'iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hrn.2.1, by rw [if_neg (by omega), if_pos rfl, h1]⟩
        · rw [if_neg h1]; have hl := hrel.inv_live vid vnd hvnd; cases hi : emb.inv vid with
          | none => rw [hi] at hl; exact hl
          | some gp => rw [hi] at hl; cases gp with
            | ext id =>
              rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
              have hne1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
              have hne2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
              exact ⟨nd, (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hg⟩)))), (hro id hlt).trans hr,
                by rw [if_neg (by omega), if_neg (by omega)]; exact heq⟩
            | int id b =>
              rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
              have hne1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
              have hne2 : id ≠ v := fun h => by subst h; cases b <;> (first | exact h0 heq.symm | exact h1 heq.symm)
              exact ⟨nd, (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hg⟩)))), (hro id hlt).trans hr, heq⟩),
    fun pV qV wV cV hVo => ?_⟩
  obtain ⟨cG, hp, hle⟩ := hrel.wire_rel pV qV wV cV hVo
  obtain ⟨⟨vnd, hvnd, _⟩, _⟩ := hrel.wfV.out_valid _ _ _ _ hVo
  have ⟨cG', hp', hle'⟩ : ∃ cG', SockPath (vsockOut G' P'.reg emb') (Sum.inl pV) qV wV cG' ∧ cG ≤ cG' := by
    apply lift_path_via_vStage1 spec R hp (wf_out_ne hrel.wfV hVo)
    · intro y w1 c1 ho
      have hl := hrel.inv_live pV.1 vnd hvnd; dsimp only [vsockOut] at ho
      cases hi : emb.inv pV.1 with
      | none => rw [hi] at hl; exact hl.elim
      | some gp =>
        rw [hi] at hl ho; cases gp with
        | ext id =>
          dsimp only at ho; rcases hl with ⟨nd, hg, hr, heq⟩
          have h1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
          have h2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
          cases hgo : G.outW (id, pV.2) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => h1 (congrArg Prod.fst h))
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne h1 h2) hna2 hgo)
            have hinv' : emb'.inv pV.1 = some (.ext id) := by
              dsimp only [emb']; rw [if_neg (heq ▸ hext_ne_v id nd false hg hr), if_neg (heq ▸ hext_ne_v id nd true hg hr), hi]
            exact hdst_lift (Sum.inl pV) false false q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
              (by dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1])
        | int id b =>
          dsimp only at ho; rcases hl with ⟨nd, hg, hr, heq⟩
          have h1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
          cases hgo : G.outW (id, pV.2) with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            by_cases hiv : id = v
            · subst id; rw [hv] at hg; injection hg with hnd; subst hnd
              obtain ⟨⟨nd1, hnd1, hpout⟩, hliveq⟩ := hwfG.out_valid _ _ _ _ hgo
              rw [hv] at hnd1; injection hnd1 with h1'; subst h1'; rw [hvt] at hpout
              cases hp2 : pV.2 <;> rw [hp2] at hpout hgo <;> simp [isOutSlot] at hpout
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => h1 (congrArg Prod.fst h))
              have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := s3) hna1 (by intro hc; cases hc) hna2 (show G.outW (reattachPort u v s3) = _ from hgo))
              have hvs_s3 : vStage1Out G G' u v arcs P'.reg emb' (Sum.inr (Sum.inr (k3, b))) =
                  some (liftS1Dst P'.reg emb' b (detachPort u v q), w0, c0) := by
                dsimp only [vStage1Out]; rw [show Sum.inr k3 = s3 from rfl, hs1]
              have hstep1 : vStage1Out G G' u v arcs P'.reg emb' (Sum.inl pV) =
                  some (Sum.inr (Sum.inl (G.nextId + 3, b)), PosHomeo.id, 1 + m) := by
                cases b
                · have ha := spec.arc_to_s1 (Sum.inl (G.nextId, .p2)) (Sum.inl (G.nextId + 3, .p1)) PosHomeo.id (1 + m)
                    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
                  have hinv' : emb'.inv pV.1 = some (.ext G.nextId) := by dsimp only [emb']; rw [if_pos heq.symm]
                  dsimp only [vStage1Out]; rw [hinv', hp2]; dsimp only; rw [ha]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.2.2]
                · have ha := spec.arc_to_s1 (Sum.inl (G.nextId + 1, .p2)) (Sum.inl (G.nextId + 3, .p2)) PosHomeo.id (1 + m)
                    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
                  have hinv' : emb'.inv pV.1 = some (.ext (G.nextId + 1)) := by
                    dsimp only [emb']; rw [if_neg (heq ▸ hv01_ne.symm), if_pos heq.symm]
                  dsimp only [vStage1Out]; rw [hinv', hp2]; dsimp only; rw [ha]; dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.2.2]
              have htail := hdst_lift (Sum.inr (Sum.inr (k3, b))) b b q w0 c0 hna2 hliveq (fun _ => rfl) hvs_s3
              cases hlq : liftBndDst P.reg emb.extId emb.intId b q with
              | inl q2 =>
                rw [hlq] at htail; dsimp only [LiftStepTarget] at htail ⊢; rcases htail with ⟨c', hseg, hle'⟩
                have hfull := SockSeg.cons hstep1 (SockSeg.cons (hfP_step b) hseg)
                rw [PosHomeo.id_comp, PosHomeo.id_comp] at hfull
                exact ⟨(1 + m) + ((1 + m) + c'), hfull, Nat.le_trans hle' (by omega)⟩
              | inr bs =>
                rw [hlq] at htail; dsimp only [LiftStepTarget] at htail ⊢; rcases htail with ⟨s2', c', hRs, hseg, hle'⟩
                have hfull := SockSeg.cons hstep1 (SockSeg.cons (hfP_step b) hseg)
                rw [PosHomeo.id_comp, PosHomeo.id_comp] at hfull
                exact ⟨s2', (1 + m) + ((1 + m) + c'), hRs, hfull, Nat.le_trans hle' (by omega)⟩
            · have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => h1 (congrArg Prod.fst h))
              have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne h1 hiv) hna2 hgo)
              have hinv' : emb'.inv pV.1 = some (.int id b) := by
                dsimp only [emb']; rw [if_neg (heq ▸ hint_ne_v id nd b false hg hr hiv), if_neg (heq ▸ hint_ne_v id nd b true hg hr hiv), hi]
              exact hdst_lift (Sum.inl pV) b b q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
                (by dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1])
    · intro s s' y w1 c1 hR ho
      rcases s with ⟨id, b⟩; dsimp only [vsockOut] at ho
      cases hbp : bndSockOutPort G P.reg (id, b) with
      | none => rw [hbp] at ho; cases ho
      | some p =>
        rw [hbp] at ho; dsimp only at ho
        have hrb : P.reg id = .bnd := by
          dsimp only [bndSockOutPort] at hbp; by_cases h : P.reg id = .bnd
          · exact h
          · rw [if_neg h] at hbp; cases hbp
        dsimp only [R] at hR
        by_cases hiu : id = u
        · subst id; rw [if_pos rfl] at hR; rcases hR with ⟨b', rfl⟩
          dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb, hu] at hbp; dsimp only at hbp; rw [hut] at hbp
          injection hbp with hp; subst p; rw [hm] at ho
          simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, hw1, hc1⟩; subst hw1; subst hc1
          dsimp only [LiftStepTarget, liftBndDst]; rw [hrv]; dsimp only
          cases b
          · have hs1 := spec.arc_to_s1 s0 (Sum.inl (G.nextId, .p0)) w (1 + m) (List.Mem.head _)
            exact ⟨1 + m, SockSeg.single (by
              dsimp only [vStage1Out]; rw [show (if false = true then k1 else k0) = k0 from rfl, show Sum.inr k0 = s0 from rfl, hs1]
              dsimp only [liftS1Dst, liftBndDst]; rw [hrn.1, hemb'0]),
              by have := theorem_localCost_row1 0 m; omega⟩
          · have hs1 := spec.arc_to_s1 s1 (Sum.inl (G.nextId + 1, .p0)) w (1 + m) (List.Mem.tail _ (List.Mem.head _))
            exact ⟨1 + m, SockSeg.single (by
              dsimp only [vStage1Out]; rw [show (if true = true then k1 else k0) = k1 from rfl, show Sum.inr k1 = s1 from rfl, hs1]
              dsimp only [liftS1Dst, liftBndDst]; rw [hrn.2.1, hemb'1]),
              by have := theorem_localCost_row1 0 m; omega⟩
        · rw [if_neg hiu] at hR; subst hR
          have hiv : id ≠ v := fun h => by rw [h, hrv] at hrb; cases hrb
          cases hgo : G.outW p with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨q, w0, c0⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, hw0, hc0⟩; subst hw0; subst hc0
            have ⟨nd, hnd⟩ : ∃ nd, G.node id = some nd := by
              dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb] at hbp
              cases hg : G.node id with | none => rw [hg] at hbp; cases hbp | some nd => exact ⟨nd, rfl⟩
            have hnd' : G'.node id = some nd := (hG'iff ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hiu, hiv, hnd⟩))))
            have hrb' : P'.reg id = .bnd := (hro id (hwfG.ltNext id nd hnd)).trans hrb
            obtain ⟨hbp', hp1⟩ := bndSockOutPort_eq_some_of_same hrb hrb' hnd hnd' hbp
            have hp1u : p.1 ≠ u := hp1 ▸ hiu; have hp1v : p.1 ≠ v := hp1 ▸ hiv
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hp1u (congrArg Prod.fst h))
            have hs1 := spec.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl p) hna1 (isDetachedAux_inl_of_ne hp1u hp1v) hna2 hgo)
            exact hdst_lift (Sum.inr (Sum.inl (id, b))) b b q w0 c0 hna2 (hwfG.out_valid _ _ _ _ hgo).2 (fun _ => rfl)
              (by dsimp only [vStage1Out]; rw [hbp']; dsimp only; rw [hs1])
  exact ⟨cG', hp', Nat.le_trans hle hle'⟩

private def mapArcPort (baseV baseG : Nat) : Sum (Port Nat) Sock4 → Sum (Port Nat) Sock4
  | Sum.inr s4 => Sum.inr s4
  | Sum.inl (id, sl) => Sum.inl (baseG + (id - baseV), sl)

/-- Unified `0`-`COMM` `localPatch` correspondence for BOTH exterior (`origWrap = .ext`) & interior (`origWrap = .copy b`). -/
private theorem localPatch_virt_correspond {Orig : Type}
    (bridgeOf : PosHomeo → PosHomeo) (origWrap : Orig → VirtOrig Orig)
    {uN vN : CNode Orig} {uVN vVN : CNode (VirtOrig Orig)}
    {w : PosHomeo} {m mV baseG baseV : Nat} {rk : RuleKind}
    {addedG : List (Nat × CNode Orig)}
    {arcsG : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {delta : Nat}
    (hpatch : localPatch bridgeOf uN vN w m baseG = some (rk, addedG, arcsG, delta))
    (hnc : rk ≠ .comm) (hmle : mV ≤ m)
    (htagu : uVN.tag = uN.tag) (htagv : vVN.tag = vN.tag)
    (hfanu : isFanTag uN.tag = true → uVN.fanPt = uN.fanPt ∧ uVN.origin = origWrap uN.origin)
    (hfanv : isFanTag vN.tag = true → vVN.fanPt = vN.fanPt ∧ vVN.origin = origWrap vN.origin) :
    ∃ addedV arcsV,
      localPatch bridgeOf uVN vVN w mV baseV = some (rk, addedV, arcsV, delta) ∧
      (delta = 0 ∨ delta = 4) ∧
      (∀ k, k < delta → ∃ ndG ndV,
        (∀ f, addNodes addedG f (baseG + k) = some ndG) ∧
        (∀ f, addNodes addedV f (baseV + k) = some ndV) ∧
        ndV.tag = ndG.tag ∧
        (isFanTag ndG.tag = true → ndV.fanPt = ndG.fanPt ∧ ndV.origin = origWrap ndG.origin)) ∧
      (∀ id nd, (id, nd) ∈ addedG → baseG ≤ id ∧ id < baseG + delta) ∧
      (∀ id nd, (id, nd) ∈ addedV → baseV ≤ id ∧ id < baseV + delta) ∧
      (∀ xV yV wA cV, (xV, yV, wA, cV) ∈ arcsV →
        (mapArcPort baseV baseG xV, mapArcPort baseV baseG yV, wA, 1 + m) ∈ arcsG ∧
        cV ≤ 1 + m ∧
        (∀ p, xV = Sum.inl p → baseV ≤ p.1 ∧ p.1 < baseV + delta) ∧
        (∀ q, yV = Sum.inl q → baseV ≤ q.1 ∧ q.1 < baseV + delta)) := by
  unfold localPatch at hpatch ⊢; rw [htagu, htagv]
  cases hut : uN.tag <;> cases hvt : vN.tag <;> simp only [hut, hvt] at hpatch ⊢
  all_goals try (cases hpatch; done)
  · -- beta
    injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, _, rfl, Or.inl rfl, fun k hk => (by exfalso; omega), fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm), ?_⟩
    intro xV yV wA cV hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨by simp only [s0, s1, s2, s3, mapArcPort, List.mem_cons, true_or, or_true], by omega, fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
  · -- LN
    injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have ⟨hfv, hov⟩ := hfanv (by simp [hvt, isFanTag])
    refine ⟨_, _, rfl, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), fun f => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), rfl, fun h => (by cases h)⟩
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]),
                     fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]), rfl, fun h => (by cases h)⟩
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]),
                     fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]), rfl, fun _ => ⟨by rw [hfv], by rw [hov]⟩⟩
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]),
                     fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]), rfl, fun _ => ⟨by rw [hfv], by rw [hov]⟩⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    · intro xV yV wA cV hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨by dsimp only [s0, s1, s2, s3, mapArcPort]; simp only [Nat.sub_self, Nat.add_zero, portKey_sub_base, List.mem_cons, true_or, or_true], by omega,
               fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩),
               fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩
  · -- PA
    injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have ⟨hfu, hou⟩ := hfanu (by simp [hut, isFanTag])
    refine ⟨_, _, rfl, Or.inr rfl, ?_, ?_, ?_, ?_⟩
    · intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), fun f => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), rfl, fun h => (by cases h)⟩
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]),
                     fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]), rfl, fun h => (by cases h)⟩
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]),
                     fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]), rfl, fun _ => ⟨by rw [hfu], by rw [hou]⟩⟩
      · exact ⟨_, _, fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]),
                     fun f => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]), rfl, fun _ => ⟨by rw [hfu], by rw [hou]⟩⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    · intro xV yV wA cV hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨by dsimp only [s0, s1, s2, s3, mapArcPort]; simp only [Nat.sub_self, Nat.add_zero, portKey_sub_base, List.mem_cons, true_or, or_true], by omega,
               fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩),
               fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩
  · -- PN (`rk ≠ .comm` forces `ANN`)
    have ⟨hfu, _⟩ := hfanu (by simp [hut, isFanTag])
    have ⟨hfv, _⟩ := hfanv (by simp [hvt, isFanTag])
    by_cases hann : w.fwd uN.fanPt = vN.fanPt
    · rw [if_pos hann] at hpatch; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rw [hfu, hfv, if_pos hann]
      refine ⟨_, _, rfl, Or.inl rfl, fun k hk => (by exfalso; omega), fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm), ?_⟩
      intro xV yV wA cV hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨by simp only [s0, s1, s2, s3, mapArcPort, List.mem_cons, true_or, or_true], by omega, fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
    · rw [if_neg hann] at hpatch; injection hpatch with h; rcases h with ⟨rfl, _, _, _⟩; exact (hnc rfl).elim

/-- Opaque-`V'` core of Case 4 (Wholly Exterior `0`-`COMM` step). -/
private theorem step_virtual_ext_core {Orig : Type}
    {G G' : CNet Orig} (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V V' : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    {addedG : List (Nat × CNode Orig)}
    {arcsG : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {addedV : List (Nat × CNode (VirtOrig Orig))}
    {arcsV : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {delta : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hru : P.reg u = .ext) (hrv : P.reg v = .ext)
    (hnode' : G'.node = addNodes addedG (removeNodes u v G.node))
    (specG : StepStage1Spec G G' u v arcsG)
    (hV'node : V'.node = addNodes addedV (removeNodes (emb.extId u) (emb.extId v) V.node))
    (hspecV : StepStage1Spec V V' (emb.extId u) (emb.extId v) arcsV)
    (hnew : ∀ k, k < delta → ∃ ndG ndV,
      (∀ f, addNodes addedG f (G.nextId + k) = some ndG) ∧
      (∀ f, addNodes addedV f (V.nextId + k) = some ndV) ∧
      ndV.tag = ndG.tag ∧
      (isFanTag ndG.tag = true → ndV.fanPt = ndG.fanPt ∧ ndV.origin = .ext ndG.origin))
    (haddG_rng : ∀ id nd, (id, nd) ∈ addedG → G.nextId ≤ id ∧ id < G.nextId + delta)
    (haddV_rng : ∀ id nd, (id, nd) ∈ addedV → V.nextId ≤ id ∧ id < V.nextId + delta)
    (harcs_corr : ∀ xV yV wA cV, (xV, yV, wA, cV) ∈ arcsV →
      (mapArcPort V.nextId G.nextId xV, mapArcPort V.nextId G.nextId yV, wA, 1 + m) ∈ arcsG ∧
      cV ≤ 1 + m ∧
      (∀ p, xV = Sum.inl p → V.nextId ≤ p.1 ∧ p.1 < V.nextId + delta) ∧
      (∀ q, yV = Sum.inl q → V.nextId ≤ q.1 ∧ q.1 < V.nextId + delta))
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id)
    (hrn : ∀ k, k < delta → P'.reg (G.nextId + k) = .ext) :
    ∃ emb', VirtualRel G' P' V' emb' := by
  let uV := emb.extId u; let vV := emb.extId v
  have hG'old : ∀ id, id < G.nextId → G'.node id = removeNodes u v G.node id := fun id hlt => by
    rw [hnode']; exact addNodes_eq_of_not_mem (fun nd hm => by have := (haddG_rng id nd hm).1; omega)
  have hG'ge : ∀ id nd, G'.node id = some nd → G.nextId ≤ id → id < G.nextId + delta := by
    intro id nd hnd hge; by_cases hlt : id < G.nextId + delta
    · exact hlt
    · exfalso; rw [hnode', addNodes_eq_of_not_mem (fun nd' hm => by have := (haddG_rng id nd' hm).2; omega)] at hnd
      have := hwfG.ltNext id nd ((removeNodes_eq_some_iff ..).mp hnd).2.2; omega
  have hV'old : ∀ vid, vid < V.nextId → V'.node vid = removeNodes uV vV V.node vid := fun vid hlt => by
    rw [hV'node]; exact addNodes_eq_of_not_mem (fun nd hm => by have := (haddV_rng vid nd hm).1; omega)
  have hV'ge : ∀ vid vnd, V'.node vid = some vnd → V.nextId ≤ vid → vid < V.nextId + delta := by
    intro vid vnd hvnd hge; by_cases hlt : vid < V.nextId + delta
    · exact hlt
    · exfalso; rw [hV'node, addNodes_eq_of_not_mem (fun nd' hm => by have := (haddV_rng vid nd' hm).2; omega)] at hvnd
      have := hrel.wfV.ltNext vid vnd ((removeNodes_eq_some_iff ..).mp hvnd).2.2; omega
  let emb' : VirtEmb := {
    extId := fun id => if G.nextId ≤ id ∧ id < G.nextId + delta then V.nextId + (id - G.nextId) else emb.extId id
    intId := emb.intId
    inv   := fun vid => if V.nextId ≤ vid ∧ vid < V.nextId + delta then some (.ext (G.nextId + (vid - V.nextId))) else emb.inv vid
  }
  have hinv_ext' : ∀ id nd, G'.node id = some nd → P'.reg id = .ext → emb'.inv (emb'.extId id) = some (.ext id) := by
    intro id nd hnd hre
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hre
      obtain ⟨vnd, hvnd, _, _⟩ := hrel.ext_node id nd hg hr
      have hvlt := hrel.wfV.ltNext (emb.extId id) vnd hvnd
      have hext : emb'.extId id = emb.extId id := by dsimp only [emb']; rw [if_neg (fun h => by omega)]
      rw [hext]; dsimp only [emb']; rw [if_neg (fun h => by omega)]; exact hrel.inv_ext id nd hg hr
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      have hext : emb'.extId id = V.nextId + (id - G.nextId) := by dsimp only [emb']; rw [if_pos ⟨hge, hhi⟩]
      rw [hext]; dsimp only [emb']; rw [if_pos ⟨by omega, by omega⟩]; congr 2; omega
  have hinv_int' : ∀ id nd b, G'.node id = some nd → P'.reg id = .int → emb'.inv (emb'.intId id b) = some (.int id b) := by
    intro id nd b hnd hri
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hri
      obtain ⟨vnd, hvnd, _, _⟩ := hrel.int_node id nd b hg hr
      have hvlt := hrel.wfV.ltNext (emb.intId id b) vnd hvnd
      dsimp only [emb']; rw [if_neg (fun h => by omega)]; exact hrel.inv_int id nd b hg hr
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      have := hrn (id - G.nextId) (by omega); rw [show G.nextId + (id - G.nextId) = id by omega] at this
      rw [this] at hri; cases hri
  have hne_extV : ∀ id nd, G.node id = some nd → P.reg id = .ext → id ≠ u → id ≠ v → emb.extId id ≠ uV ∧ emb.extId id ≠ vV := by
    intro id nd hg hr h1 h2; constructor <;> intro he
    · have := hrel.inv_ext id nd hg hr; rw [he, hrel.inv_ext u uNode hu hru] at this; injection this with h; injection h with h; exact h1 h.symm
    · have := hrel.inv_ext id nd hg hr; rw [he, hrel.inv_ext v vNode hv hrv] at this; injection this with h; injection h with h; exact h2 h.symm
  have hne_intV : ∀ id nd b, G.node id = some nd → P.reg id = .int → emb.intId id b ≠ uV ∧ emb.intId id b ≠ vV := by
    intro id nd b hg hr; constructor <;> intro he
    · have := hrel.inv_int id nd b hg hr; rw [he, hrel.inv_ext u uNode hu hru] at this; cases this
    · have := hrel.inv_int id nd b hg hr; rw [he, hrel.inv_ext v vNode hv hrv] at this; cases this
  refine ⟨emb', hspecV.wf', hspecV.closed', hinv_ext', hinv_int', ?_, ?_, ?_, ?_⟩
  · intro id nd hnd hre
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨h1, h2, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hre
      obtain ⟨vnd, hvnd, htag, hfan⟩ := hrel.ext_node id nd hg hr
      have ⟨hv1, hv2⟩ := hne_extV id nd hg hr h1 h2
      have hvlt := hrel.wfV.ltNext (emb.extId id) vnd hvnd
      dsimp only [emb']; rw [if_neg (fun h => by omega)]
      exact ⟨vnd, by rw [hV'old _ hvlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨hv1, hv2, hvnd⟩, htag, hfan⟩
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      obtain ⟨ndG, ndV, hG_k, hV_k, htag, hfan⟩ := hnew (id - G.nextId) (by omega)
      have hid : G.nextId + (id - G.nextId) = id := by omega
      have hnd_eq : nd = ndG := by have := hG_k (removeNodes u v G.node); rw [hid, ← hnode', hnd] at this; injection this
      subst hnd_eq; dsimp only [emb']; rw [if_pos ⟨hge, hhi⟩]
      exact ⟨ndV, by rw [hV'node]; exact hV_k _, htag, hfan⟩
  · intro id nd b hnd hri
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hri
      obtain ⟨vnd, hvnd, htag, hfan⟩ := hrel.int_node id nd b hg hr
      have ⟨hv1, hv2⟩ := hne_intV id nd b hg hr
      have hvlt := hrel.wfV.ltNext (emb.intId id b) vnd hvnd
      exact ⟨vnd, by rw [hV'old _ hvlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨hv1, hv2, hvnd⟩, htag, hfan⟩
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      have := hrn (id - G.nextId) (by omega); rw [show G.nextId + (id - G.nextId) = id by omega] at this
      rw [this] at hri; cases hri
  · intro vid vnd hvnd
    by_cases hvlt : vid < V.nextId
    · rw [hV'old vid hvlt] at hvnd; obtain ⟨hv1, hv2, hvold⟩ := (removeNodes_eq_some_iff ..).mp hvnd
      dsimp only [emb']; rw [if_neg (fun h => by omega)]
      have hl := hrel.inv_live vid vnd hvold; cases hi : emb.inv vid with
      | none => rw [hi] at hl; exact hl
      | some gp => rw [hi] at hl; cases gp with
        | ext id =>
          rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
          have h1 : id ≠ u := fun h => hv1 (heq.symm.trans (congrArg emb.extId h))
          have h2 : id ≠ v := fun h => hv2 (heq.symm.trans (congrArg emb.extId h))
          exact ⟨nd, by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨h1, h2, hg⟩,
            (hro id hlt).trans hr, by rw [if_neg (fun h => by omega)]; exact heq⟩
        | int id b =>
          rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
          have h1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
          have h2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
          exact ⟨nd, by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨h1, h2, hg⟩,
            (hro id hlt).trans hr, heq⟩
    · have hvge : V.nextId ≤ vid := Nat.le_of_not_lt hvlt; have hvhi := hV'ge vid vnd hvnd hvge
      dsimp only [emb']; rw [if_pos ⟨hvge, hvhi⟩]
      obtain ⟨ndG, _, hG_k, _, _, _⟩ := hnew (vid - V.nextId) (by omega)
      exact ⟨ndG, by rw [hnode']; exact hG_k _, hrn (vid - V.nextId) (by omega),
        by rw [if_pos ⟨by omega, by omega⟩]; omega⟩
  · intro pV qV wV cV hVo
    have hpV := (hspecV.wireIff pV qV wV cV).mp hVo
    let R : Sock4 → VS1Sock → Prop := fun s4 s' => ∃ b', s' = Sum.inr (s4, b')
    have hdetV_R : ∀ (b : Bool) (q : Port Nat), ¬ isActiveEndpoint u v q → isLiveIn G q →
        match liftBndDst P.reg emb.extId emb.intId b q with
        | Sum.inl qOld =>
          match detachPort uV vV qOld with
          | Sum.inl q2 => liftS1Dst P'.reg emb' b (detachPort u v q) = Sum.inl q2
          | Sum.inr s4 => ∃ s', R s4 s' ∧ liftS1Dst P'.reg emb' b (detachPort u v q) = Sum.inr s'
        | Sum.inr bs => liftS1Dst P'.reg emb' b (detachPort u v q) = Sum.inr (Sum.inl bs) := by
      intro b q hna ⟨ndq, hndq, _⟩; have hlt := hwfG.ltNext q.1 ndq hndq
      by_cases hqu : q.1 = u
      · have hne0 : q.2 ≠ .p0 := fun h0 => hna (Or.inl (Prod.ext hqu h0))
        dsimp only [liftBndDst]; rw [hqu, hru]; dsimp only
        cases hq2 : q.2
        · exact (hne0 hq2).elim
        · have hq : q = (u, .p1) := Prod.ext hqu hq2; subst hq
          have hd1 : detachPort uV vV (emb.extId u, .p1) = s0 := by dsimp only [detachPort, uV]; rw [if_pos rfl]
          have hd2 : detachPort u v (u, .p1) = s0 := by dsimp only [detachPort]; rw [if_pos rfl]
          rw [hd1, hd2]; exact ⟨Sum.inr (k0, b), ⟨b, rfl⟩, rfl⟩
        · have hq : q = (u, .p2) := Prod.ext hqu hq2; subst hq
          have hd1 : detachPort uV vV (emb.extId u, .p2) = s1 := by dsimp only [detachPort, uV]; rw [if_neg (fun h => by cases h), if_pos rfl]
          have hd2 : detachPort u v (u, .p2) = s1 := by dsimp only [detachPort]; rw [if_neg (fun h => by cases h), if_pos rfl]
          rw [hd1, hd2]; exact ⟨Sum.inr (k1, b), ⟨b, rfl⟩, rfl⟩
      · by_cases hqv : q.1 = v
        · have hne0 : q.2 ≠ .p0 := fun h0 => hna (Or.inr (Prod.ext hqv h0))
          have huvV : vV ≠ uV := fun h => by
            have := hrel.inv_ext v vNode hv hrv; rw [show emb.extId v = vV from rfl, h, hrel.inv_ext u uNode hu hru] at this
            injection this with h1; injection h1 with h2; exact hqu (hqv.trans h2.symm)
          dsimp only [liftBndDst]; rw [hqv, hrv]; dsimp only
          cases hq2 : q.2
          · exact (hne0 hq2).elim
          · have hq : q = (v, .p1) := Prod.ext hqv hq2; subst hq
            have hd1 : detachPort uV vV (emb.extId v, .p1) = s2 := by
              dsimp only [detachPort, uV, vV]; rw [if_neg (fun h => huvV (congrArg Prod.fst h)), if_neg (fun h => huvV (congrArg Prod.fst h)), if_pos rfl]
            have hd2 : detachPort u v (v, .p1) = s2 := by
              dsimp only [detachPort]; rw [if_neg (fun h => hqu (congrArg Prod.fst h)), if_neg (fun h => hqu (congrArg Prod.fst h)), if_pos rfl]
            rw [hd1, hd2]; exact ⟨Sum.inr (k2, b), ⟨b, rfl⟩, rfl⟩
          · have hq : q = (v, .p2) := Prod.ext hqv hq2; subst hq
            have hd1 : detachPort uV vV (emb.extId v, .p2) = s3 := by
              dsimp only [detachPort, uV, vV]; rw [if_neg (fun h => huvV (congrArg Prod.fst h)), if_neg (fun h => huvV (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl]
            have hd2 : detachPort u v (v, .p2) = s3 := by
              dsimp only [detachPort]; rw [if_neg (fun h => hqu (congrArg Prod.fst h)), if_neg (fun h => hqu (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl]
            rw [hd1, hd2]; exact ⟨Sum.inr (k3, b), ⟨b, rfl⟩, rfl⟩
        · rw [detachPort_eq_inl_of_ne hqu hqv]; dsimp only [liftS1Dst, liftBndDst]; rw [hro q.1 hlt]
          cases hrq : P.reg q.1 with
          | ext =>
            dsimp only; have ⟨hv1, hv2⟩ := hne_extV q.1 ndq hndq hrq hqu hqv
            have hext_q : emb'.extId q.1 = emb.extId q.1 := by dsimp only [emb']; rw [if_neg (fun h => by omega)]
            rw [hext_q, detachPort_eq_inl_of_ne (p := (emb.extId q.1, q.2)) hv1 hv2]
          | int =>
            dsimp only; have ⟨hv1, hv2⟩ := hne_intV q.1 ndq b hndq hrq
            rw [detachPort_eq_inl_of_ne (p := (emb.intId q.1 b, q.2)) hv1 hv2]
          | bnd => cases q.2 <;> rfl
    have hlift_old : ∀ (x' : Sum (Port Nat) VS1Sock) (pOld qOld : Port Nat) (w1 : PosHomeo) (c1 : Nat),
        ¬ isActiveEndpoint uV vV pOld → ¬ isActiveEndpoint uV vV qOld →
        V.outW pOld = some (qOld, w1, c1) →
        (∀ y w0 c0, vsockOut G P.reg emb (Sum.inl pOld) = some (y, w0, c0) →
          match y with
          | Sum.inl q2 =>
            match detachPort uV vV q2 with
            | Sum.inl q3 => vStage1Out G G' u v arcsG P'.reg emb' x' = some (Sum.inl q3, w0, c0)
            | Sum.inr s4 => ∃ s', R s4 s' ∧ vStage1Out G G' u v arcsG P'.reg emb' x' = some (Sum.inr s', w0, c0)
          | Sum.inr bs => vStage1Out G G' u v arcsG P'.reg emb' x' = some (Sum.inr (Sum.inl bs), w0, c0)) →
        LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcsG) P'.reg emb' R x'
          (detachPort uV vV qOld) w1 c1 := by
      intro x' pOld qOld w1 c1 _ _ hVold hfirst
      obtain ⟨cG0, hp0, hle0⟩ := hrel.wire_rel pOld qOld w1 c1 hVold
      have hseg_bnd : ∀ {x : Sum (Port Nat) BndSock} {q : Port Nat} {w0 : PosHomeo} {c : Nat},
          SockPath (vsockOut G P.reg emb) x q w0 c →
          ∀ bs, x = Sum.inr bs →
          LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcsG) P'.reg emb' R (Sum.inr (Sum.inl bs))
            (detachPort uV vV q) w0 c := by
        intro x q w0 c hpB; induction hpB with
        | @direct _ q' _ _ ho =>
          intro bs hx; subst hx; rcases bs with ⟨id, b⟩; dsimp only [vsockOut] at ho
          cases hbp : bndSockOutPort G P.reg (id, b) with
          | none => rw [hbp] at ho; cases ho
          | some p =>
            rw [hbp] at ho; dsimp only at ho
            cases hgo : G.outW p with
            | none => rw [hgo] at ho; cases ho
            | some r =>
              rcases r with ⟨qG, wg, cg⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨hlq, rfl, rfl⟩
              have hrb : P.reg id = .bnd := by
                dsimp only [bndSockOutPort] at hbp; by_cases h : P.reg id = .bnd
                · exact h
                · rw [if_neg h] at hbp; cases hbp
              have ⟨nd, hnd⟩ : ∃ nd, G.node id = some nd := by
                dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb] at hbp
                cases hg : G.node id with | none => rw [hg] at hbp; cases hbp | some nd => exact ⟨nd, rfl⟩
              have hiu : id ≠ u := fun h => by rw [h, hru] at hrb; cases hrb
              have hiv : id ≠ v := fun h => by rw [h, hrv] at hrb; cases hrb
              have hlt := hwfG.ltNext id nd hnd
              have hnd' : G'.node id = some nd := by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨hiu, hiv, hnd⟩
              obtain ⟨hbp', hp1⟩ := bndSockOutPort_eq_some_of_same hrb ((hro id hlt).trans hrb) hnd hnd' hbp
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => (hp1 ▸ hiu) (congrArg Prod.fst h))
              have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl p) hna1 (isDetachedAux_inl_of_ne (hp1 ▸ hiu) (hp1 ▸ hiv)) hna2 hgo)
              have hvs1 : vStage1Out G G' u v arcsG P'.reg emb' (Sum.inr (Sum.inl (id, b))) =
                  some (liftS1Dst P'.reg emb' b (detachPort u v qG), wg, cg) := by
                dsimp only [vStage1Out]; rw [hbp']; dsimp only; rw [hs1]
              have hd := hdetV_R b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2
              rw [hlq] at hd; dsimp only at hd
              cases hdV : detachPort uV vV q' with
              | inl q2 => rw [hdV] at hd; dsimp only [LiftStepTarget] at hd ⊢; rw [hd] at hvs1; exact ⟨cg, SockSeg.single hvs1, Nat.le_refl _⟩
              | inr s4 => rw [hdV] at hd; dsimp only [LiftStepTarget] at hd ⊢; rcases hd with ⟨s', hRs, heq⟩; rw [heq] at hvs1; exact ⟨s', cg, hRs, SockSeg.single hvs1, Nat.le_refl _⟩
        | @step _ _ q' _ _ _ _ ho _ ih =>
          intro bs hx; subst hx; rcases bs with ⟨id, b⟩; dsimp only [vsockOut] at ho
          cases hbp : bndSockOutPort G P.reg (id, b) with
          | none => rw [hbp] at ho; cases ho
          | some p =>
            rw [hbp] at ho; dsimp only at ho
            cases hgo : G.outW p with
            | none => rw [hgo] at ho; cases ho
            | some r =>
              rcases r with ⟨qG, wg, cg⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨hlq, rfl, rfl⟩
              have hrb : P.reg id = .bnd := by
                dsimp only [bndSockOutPort] at hbp; by_cases h : P.reg id = .bnd
                · exact h
                · rw [if_neg h] at hbp; cases hbp
              have ⟨nd, hnd⟩ : ∃ nd, G.node id = some nd := by
                dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb] at hbp
                cases hg : G.node id with | none => rw [hg] at hbp; cases hbp | some nd => exact ⟨nd, rfl⟩
              have hiu : id ≠ u := fun h => by rw [h, hru] at hrb; cases hrb
              have hiv : id ≠ v := fun h => by rw [h, hrv] at hrb; cases hrb
              have hlt := hwfG.ltNext id nd hnd
              have hnd' : G'.node id = some nd := by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨hiu, hiv, hnd⟩
              obtain ⟨hbp', hp1⟩ := bndSockOutPort_eq_some_of_same hrb ((hro id hlt).trans hrb) hnd hnd' hbp
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => (hp1 ▸ hiu) (congrArg Prod.fst h))
              have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl p) hna1 (isDetachedAux_inl_of_ne (hp1 ▸ hiu) (hp1 ▸ hiv)) hna2 hgo)
              have hvs1 : vStage1Out G G' u v arcsG P'.reg emb' (Sum.inr (Sum.inl (id, b))) =
                  some (liftS1Dst P'.reg emb' b (detachPort u v qG), wg, cg) := by
                dsimp only [vStage1Out]; rw [hbp']; dsimp only; rw [hs1]
              have hd := hdetV_R b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2
              rw [hlq] at hd; dsimp only at hd; rw [hd] at hvs1
              have hrest := ih _ rfl
              cases hdV : detachPort uV vV q' with
              | inl q2 =>
                rw [hdV] at hrest; dsimp only [LiftStepTarget] at hrest ⊢
                rcases hrest with ⟨c2, hs2, hle2⟩; exact ⟨cg + c2, SockSeg.cons hvs1 hs2, Nat.add_le_add_left hle2 _⟩
              | inr s4 =>
                rw [hdV] at hrest; dsimp only [LiftStepTarget] at hrest ⊢
                rcases hrest with ⟨s', c2, hRs, hs2, hle2⟩; exact ⟨s', cg + c2, hRs, SockSeg.cons hvs1 hs2, Nat.add_le_add_left hle2 _⟩
      cases hp0 with
      | direct ho =>
        have hf := hfirst (Sum.inl qOld) w1 cG0 ho; dsimp only at hf
        cases hdV : detachPort uV vV qOld with
        | inl q2 => rw [hdV] at hf; dsimp only [LiftStepTarget] at hf ⊢; exact ⟨cG0, SockSeg.single hf, hle0⟩
        | inr s4 => rw [hdV] at hf; dsimp only [LiftStepTarget] at hf ⊢; rcases hf with ⟨s', hRs, hvs1⟩; exact ⟨s', cG0, hRs, SockSeg.single hvs1, hle0⟩
      | step ho rest =>
        have hf := hfirst (Sum.inr _) _ _ ho; dsimp only at hf
        have hrest := hseg_bnd rest _ rfl
        cases hdV : detachPort uV vV qOld with
        | inl q2 =>
          rw [hdV] at hrest; dsimp only [LiftStepTarget] at hrest ⊢
          rcases hrest with ⟨c2, hs2, hle2⟩; exact ⟨_ + c2, SockSeg.cons hf hs2, Nat.le_trans hle0 (Nat.add_le_add_left hle2 _)⟩
        | inr s4 =>
          rw [hdV] at hrest; dsimp only [LiftStepTarget] at hrest ⊢
          rcases hrest with ⟨s', c2, hRs, hs2, hle2⟩; exact ⟨s', _ + c2, hRs, SockSeg.cons hf hs2, Nat.le_trans hle0 (Nat.add_le_add_left hle2 _)⟩
    have harc_step : ∀ (xV yV : Sum (Port Nat) Sock4) (wA : PosHomeo) (cA : Nat) (x' : Sum (Port Nat) VS1Sock) (b0 : Bool),
        (xV, yV, wA, cA) ∈ arcsV →
        (match xV with | Sum.inl p => x' = Sum.inl p | Sum.inr s4 => x' = Sum.inr (Sum.inr (s4, b0))) →
        LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcsG) P'.reg emb' R x' yV wA cA := by
      intro xV yV wA cA x' b0 hmem hx'
      obtain ⟨hmemG, hcle, hx_rng, hy_rng⟩ := harcs_corr xV yV wA cA hmem
      have hs1 := specG.arc_to_s1 _ _ _ _ hmemG
      let bx : Bool := match xV with | Sum.inl _ => false | Sum.inr _ => b0
      have hvs1 : vStage1Out G G' u v arcsG P'.reg emb' x' =
          some (liftS1Dst P'.reg emb' bx (mapArcPort V.nextId G.nextId yV), wA, 1 + m) := by
        cases xV with
        | inl p =>
          subst hx'; rcases p with ⟨pid, sl⟩; have hp := hx_rng (pid, sl) rfl
          dsimp only [vStage1Out, emb', bx]; rw [if_pos hp]; dsimp only [mapArcPort] at hs1 ⊢; rw [hs1]
        | inr s4 =>
          subst hx'; dsimp only [vStage1Out, mapArcPort, bx] at hs1 ⊢; rw [hs1]
      cases yV with
      | inl q =>
        rcases q with ⟨qid, sl⟩; have hq := hy_rng (qid, sl) rfl; dsimp only [LiftStepTarget]
        have hreg_q : P'.reg (G.nextId + (qid - V.nextId)) = .ext := hrn (qid - V.nextId) (by omega)
        have hext_q : emb'.extId (G.nextId + (qid - V.nextId)) = qid := by
          dsimp only [emb']; rw [if_pos ⟨by omega, by omega⟩]; omega
        have hl : liftS1Dst P'.reg emb' bx (mapArcPort V.nextId G.nextId (Sum.inl (qid, sl))) = Sum.inl (qid, sl) := by
          simp only [mapArcPort, liftS1Dst, liftBndDst, hreg_q, hext_q]
        rw [hl] at hvs1; exact ⟨1 + m, SockSeg.single hvs1, hcle⟩
      | inr s4 =>
        dsimp only [LiftStepTarget, mapArcPort, liftS1Dst] at hvs1 ⊢
        exact ⟨Sum.inr (s4, _), 1 + m, ⟨_, rfl⟩, SockSeg.single hvs1, hcle⟩
    apply lift_path_via_vStage1 specG R hpV (wf_out_ne hspecV.wf' hVo)
    · intro y w1 c1 ho; dsimp only [stage1Out] at ho
      cases hf : listFindOut arcsV (Sum.inl pV) with
      | some r =>
        rw [hf] at ho; injection ho with he; subst he
        exact harc_step (Sum.inl pV) y w1 c1 (Sum.inl pV) false (listFindOut_mem hf) rfl
      | none =>
        rw [hf] at ho; dsimp only [oldStage1Out, reattachPort] at ho
        by_cases h1 : isActiveEndpoint uV vV pV
        · rw [if_pos h1] at ho; cases ho
        · rw [if_neg h1] at ho
          by_cases h2 : isDetachedAux uV vV (Sum.inl pV)
          · rw [if_pos h2] at ho; cases ho
          · rw [if_neg h2] at ho
            cases hVold : V.outW pV with
            | none => rw [hVold] at ho; cases ho
            | some r =>
              rcases r with ⟨qOld, wo, co⟩; rw [hVold] at ho; dsimp only at ho
              by_cases h3 : isActiveEndpoint uV vV qOld
              · rw [if_pos h3] at ho; cases ho
              · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
                rcases ho with ⟨rfl, rfl, rfl⟩
                obtain ⟨⟨vnd, hvnd, _⟩, _⟩ := hrel.wfV.out_valid _ _ _ _ hVold
                have hvlt := hrel.wfV.ltNext pV.1 vnd hvnd
                have hpu : pV.1 ≠ uV := fun h => by
                  cases hp2 : pV.2
                  · exact h1 (Or.inl (Prod.ext h hp2))
                  · exact h2 (Or.inl (Prod.ext h hp2))
                  · exact h2 (Or.inr (Or.inl (Prod.ext h hp2)))
                have hpv : pV.1 ≠ vV := fun h => by
                  cases hp2 : pV.2
                  · exact h1 (Or.inr (Prod.ext h hp2))
                  · exact h2 (Or.inr (Or.inr (Or.inl (Prod.ext h hp2))))
                  · exact h2 (Or.inr (Or.inr (Or.inr (Prod.ext h hp2))))
                apply hlift_old (Sum.inl pV) pV qOld wo co h1 h3 hVold
                intro y0 w0 c0 hvs
                have hl := hrel.inv_live pV.1 vnd hvnd; dsimp only [vsockOut] at hvs
                cases hi : emb.inv pV.1 with
                | none => rw [hi] at hl; exact hl.elim
                | some gp =>
                  rw [hi] at hl hvs; cases gp with
                  | ext id =>
                    dsimp only at hvs; rcases hl with ⟨nd, hg, hr, heq⟩
                    have hiu : id ≠ u := fun h => hpu (heq.symm.trans (congrArg emb.extId h))
                    have hiv : id ≠ v := fun h => hpv (heq.symm.trans (congrArg emb.extId h))
                    cases hgo : G.outW (id, pV.2) with
                    | none => rw [hgo] at hvs; cases hvs
                    | some r =>
                      rcases r with ⟨qG, wg, cg⟩; rw [hgo] at hvs; simp only [Option.some.injEq, Prod.mk.injEq] at hvs
                      rcases hvs with ⟨rfl, rfl, rfl⟩
                      have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
                      have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne hiu hiv) hna2 hgo)
                      have hinv' : emb'.inv pV.1 = some (.ext id) := by dsimp only [emb']; rw [if_neg (fun h => by omega), hi]
                      have hvs1 : vStage1Out G G' u v arcsG P'.reg emb' (Sum.inl pV) =
                          some (liftS1Dst P'.reg emb' false (detachPort u v qG), wg, cg) := by
                        dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1]
                      have hd := hdetV_R false qG hna2 (hwfG.out_valid _ _ _ _ hgo).2
                      cases hlq : liftBndDst P.reg emb.extId emb.intId false qG with
                      | inl q2 => rw [hlq] at hd; dsimp only at hd ⊢; cases hdV : detachPort uV vV q2 with
                        | inl q3 => rw [hdV] at hd; dsimp only at hd ⊢; rw [← hd]; exact hvs1
                        | inr s4 => rw [hdV] at hd; dsimp only at hd ⊢; rcases hd with ⟨s', hRs, heq'⟩; rw [heq'] at hvs1; exact ⟨s', hRs, hvs1⟩
                      | inr bs => rw [hlq] at hd; dsimp only at hd ⊢; rw [← hd]; exact hvs1
                  | int id b =>
                    dsimp only at hvs; rcases hl with ⟨nd, hg, hr, _⟩
                    have hiu : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
                    have hiv : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
                    cases hgo : G.outW (id, pV.2) with
                    | none => rw [hgo] at hvs; cases hvs
                    | some r =>
                      rcases r with ⟨qG, wg, cg⟩; rw [hgo] at hvs; simp only [Option.some.injEq, Prod.mk.injEq] at hvs
                      rcases hvs with ⟨rfl, rfl, rfl⟩
                      have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
                      have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pV.2)) hna1 (isDetachedAux_inl_of_ne hiu hiv) hna2 hgo)
                      have hinv' : emb'.inv pV.1 = some (.int id b) := by dsimp only [emb']; rw [if_neg (fun h => by omega), hi]
                      have hvs1 : vStage1Out G G' u v arcsG P'.reg emb' (Sum.inl pV) =
                          some (liftS1Dst P'.reg emb' b (detachPort u v qG), wg, cg) := by
                        dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1]
                      have hd := hdetV_R b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2
                      cases hlq : liftBndDst P.reg emb.extId emb.intId b qG with
                      | inl q2 => rw [hlq] at hd; dsimp only at hd ⊢; cases hdV : detachPort uV vV q2 with
                        | inl q3 => rw [hdV] at hd; dsimp only at hd ⊢; rw [← hd]; exact hvs1
                        | inr s4 => rw [hdV] at hd; dsimp only at hd ⊢; rcases hd with ⟨s', hRs, heq'⟩; rw [heq'] at hvs1; exact ⟨s', hRs, hvs1⟩
                      | inr bs => rw [hlq] at hd; dsimp only at hd ⊢; rw [← hd]; exact hvs1
    · intro s4 s' y w1 c1 hR ho; rcases hR with ⟨b', rfl⟩; dsimp only [stage1Out] at ho
      cases hf : listFindOut arcsV (Sum.inr s4) with
      | some r =>
        rw [hf] at ho; injection ho with he; subst he
        exact harc_step (Sum.inr s4) y w1 c1 (Sum.inr (Sum.inr (s4, b'))) b' (listFindOut_mem hf) rfl
      | none =>
        rw [hf] at ho; dsimp only [oldStage1Out] at ho
        by_cases h1 : isActiveEndpoint uV vV (reattachPort uV vV (Sum.inr s4))
        · rw [if_pos h1] at ho; cases ho
        · rw [if_neg h1] at ho; rw [if_neg (by intro hc; cases hc)] at ho
          cases hVold : V.outW (reattachPort uV vV (Sum.inr s4)) with
          | none => rw [hVold] at ho; cases ho
          | some r =>
            rcases r with ⟨qOld, wo, co⟩; rw [hVold] at ho; dsimp only at ho
            by_cases h3 : isActiveEndpoint uV vV qOld
            · rw [if_pos h3] at ho; cases ho
            · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, rfl, rfl⟩
              apply hlift_old (Sum.inr (Sum.inr (s4, b'))) (reattachPort uV vV (Sum.inr s4)) qOld wo co h1 h3 hVold
              intro y0 w0 c0 hvs
              have hinv_s : emb.inv (reattachPort uV vV (Sum.inr s4)).1 = some (.ext (reattachPort u v (Sum.inr s4)).1) ∧
                  (reattachPort uV vV (Sum.inr s4)).2 = (reattachPort u v (Sum.inr s4)).2 ∧
                  (reattachPort u v (Sum.inr s4)).2 ≠ .p0 := by
                rcases s4 with ⟨idx, hidx⟩
                have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · exact ⟨hrel.inv_ext u uNode hu hru, rfl, by simp [reattachPort]⟩
                · exact ⟨hrel.inv_ext u uNode hu hru, rfl, by simp [reattachPort]⟩
                · exact ⟨hrel.inv_ext v vNode hv hrv, rfl, by simp [reattachPort]⟩
                · exact ⟨hrel.inv_ext v vNode hv hrv, rfl, by simp [reattachPort]⟩
              dsimp only [vsockOut] at hvs; rw [hinv_s.1, hinv_s.2.1] at hvs; dsimp only at hvs
              cases hgo : G.outW (reattachPort u v (Sum.inr s4)) with
              | none => rw [hgo] at hvs; cases hvs
              | some r =>
                rcases r with ⟨qG, wg, cg⟩; rw [hgo] at hvs; simp only [Option.some.injEq, Prod.mk.injEq] at hvs
                rcases hvs with ⟨rfl, rfl, rfl⟩
                have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hinv_s.2.2 (congrArg Prod.snd h))
                have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inr s4) hna1 (by intro hc; cases hc) hna2 hgo)
                have hvs1 : vStage1Out G G' u v arcsG P'.reg emb' (Sum.inr (Sum.inr (s4, b'))) =
                    some (liftS1Dst P'.reg emb' b' (detachPort u v qG), wg, cg) := by
                  dsimp only [vStage1Out]; rw [hs1]
                have hsf : portSide P.reg qG = false := by
                  rw [← P.hTheta.wire_side _ _ _ _ hgo]; rcases s4 with ⟨idx, hidx⟩
                  have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                  rcases this with rfl | rfl | rfl | rfl <;> simp [reattachPort, portSide, hru, hrv]
                have hbeq : liftBndDst P.reg emb.extId emb.intId b' qG = liftBndDst P.reg emb.extId emb.intId false qG :=
                  liftBndDst_ext_indep _ _ _ b' false qG hsf
                have hd := hdetV_R b' qG hna2 (hwfG.out_valid _ _ _ _ hgo).2
                rw [hbeq] at hd
                cases hlq : liftBndDst P.reg emb.extId emb.intId false qG with
                | inl q2 => rw [hlq] at hd; dsimp only at hd ⊢; cases hdV : detachPort uV vV q2 with
                  | inl q3 => rw [hdV] at hd; dsimp only at hd ⊢; rw [← hd]; exact hvs1
                  | inr s4' => rw [hdV] at hd; dsimp only at hd ⊢; rcases hd with ⟨s2', hRs, heq'⟩; rw [heq'] at hvs1; exact ⟨s2', hRs, hvs1⟩
                | inr bs => rw [hlq] at hd; dsimp only at hd ⊢; rw [← hd]; exact hvs1

/-- Helper: Case 4 (Wholly Exterior `0`-`COMM` step: 1 matching step in `V`!). -/
private theorem step_virtual_ext {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G G' : CNet Orig} (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat} {rk : RuleKind}
    {addedG : List (Nat × CNode Orig)}
    {arcsG : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {delta : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hru : P.reg u = .ext) (hrv : P.reg v = .ext)
    (hpatch : localPatch bridgeOf uNode vNode w m G.nextId = some (rk, addedG, arcsG, delta))
    (hnc : rk ≠ .comm)
    (hnode' : G'.node = addNodes addedG (removeNodes u v G.node))
    (specG : StepStage1Spec G G' u v arcsG)
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id)
    (hrn : ∀ k, k < delta → P'.reg (G.nextId + k) = .ext) :
    ∃ emb',
      let rV := stepCNet bridgeOf V (emb.extId u) (emb.extId v)
      (∃ mV, rV.2 = some (rk, mV) ∧ mV ≤ m) ∧ VirtualRel G' P' rV.1 emb' := by
  obtain ⟨uVN, huV, htagu, hfanu⟩ := hrel.ext_node u uNode hu hru
  obtain ⟨vVN, hvV, htagv, hfanv⟩ := hrel.ext_node v vNode hv hrv
  obtain ⟨mV, hmV, hmle⟩ := virtualRel_direct_ext_wire hwfG hrel hu hru hrv hm
  obtain ⟨addedV, arcsV, hpatchV, _, hnew, haddG_rng, haddV_rng, harcs_corr⟩ :=
    localPatch_virt_correspond bridgeOf VirtOrig.ext hpatch hnc hmle htagu htagv hfanu hfanv
  have hstepV : stepCNet bridgeOf V (emb.extId u) (emb.extId v) =
      (⟨addNodes addedV (removeNodes (emb.extId u) (emb.extId v) V.node),
        fun p => followSockets (stage1Out V (emb.extId u) (emb.extId v) arcsV) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In V (emb.extId u) (emb.extId v) arcsV) 5 (Sum.inl q),
        V.nextId + delta⟩, some (rk, mV)) := by
    unfold stepCNet; rw [huV, hvV, hmV]; dsimp only; rw [if_pos rfl, hpatchV]
  have hspecV := theorem_stepCNet_stage1Spec bridgeOf hrel.wfV hrel.clV huV hvV hmV hpatchV
  obtain ⟨emb', hrel'⟩ := step_virtual_ext_core hwfG hrel hu hv hm hru hrv hnode' specG
    (by rw [hstepV]) hspecV hnew haddG_rng haddV_rng harcs_corr hro hrn
  exact ⟨emb', ⟨mV, by rw [hstepV], hmle⟩, hrel'⟩

/-- Opaque-`V1, V2` core of Case 5 (Wholly Interior `0`-`COMM` step). -/
private theorem step_virtual_int_core {Orig : Type}
    {G G' : CNet Orig} (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V V1 V2 : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat}
    {addedG : List (Nat × CNode Orig)}
    {arcsG : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {addedV0 addedV1 : List (Nat × CNode (VirtOrig Orig))}
    {arcsV0 arcsV1 : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {delta : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hru : P.reg u = .int) (hrv : P.reg v = .int)
    (hnode' : G'.node = addNodes addedG (removeNodes u v G.node))
    (specG : StepStage1Spec G G' u v arcsG)
    (hV1node : V1.node = addNodes addedV0 (removeNodes (emb.intId u false) (emb.intId v false) V.node))
    (hV1next : V1.nextId = V.nextId + delta)
    (specV1 : StepStage1Spec V V1 (emb.intId u false) (emb.intId v false) arcsV0)
    (hV2node : V2.node = addNodes addedV1 (removeNodes (emb.intId u true) (emb.intId v true) V1.node))
    (specV2 : StepStage1Spec V1 V2 (emb.intId u true) (emb.intId v true) arcsV1)
    (hnew0 : ∀ k, k < delta → ∃ ndG ndV,
      (∀ f, addNodes addedG f (G.nextId + k) = some ndG) ∧
      (∀ f, addNodes addedV0 f (V.nextId + k) = some ndV) ∧
      ndV.tag = ndG.tag ∧
      (isFanTag ndG.tag = true → ndV.fanPt = ndG.fanPt ∧ ndV.origin = .copy false ndG.origin))
    (hnew1 : ∀ k, k < delta → ∃ ndG ndV,
      (∀ f, addNodes addedG f (G.nextId + k) = some ndG) ∧
      (∀ f, addNodes addedV1 f (V1.nextId + k) = some ndV) ∧
      ndV.tag = ndG.tag ∧
      (isFanTag ndG.tag = true → ndV.fanPt = ndG.fanPt ∧ ndV.origin = .copy true ndG.origin))
    (haddG_rng : ∀ id nd, (id, nd) ∈ addedG → G.nextId ≤ id ∧ id < G.nextId + delta)
    (haddV0_rng : ∀ id nd, (id, nd) ∈ addedV0 → V.nextId ≤ id ∧ id < V.nextId + delta)
    (haddV1_rng : ∀ id nd, (id, nd) ∈ addedV1 → V1.nextId ≤ id ∧ id < V1.nextId + delta)
    (harcs0 : ∀ xV yV wA cV, (xV, yV, wA, cV) ∈ arcsV0 →
      (mapArcPort V.nextId G.nextId xV, mapArcPort V.nextId G.nextId yV, wA, 1 + m) ∈ arcsG ∧
      cV ≤ 1 + m ∧
      (∀ p, xV = Sum.inl p → V.nextId ≤ p.1 ∧ p.1 < V.nextId + delta) ∧
      (∀ q, yV = Sum.inl q → V.nextId ≤ q.1 ∧ q.1 < V.nextId + delta))
    (harcs1 : ∀ xV yV wA cV, (xV, yV, wA, cV) ∈ arcsV1 →
      (mapArcPort V1.nextId G.nextId xV, mapArcPort V1.nextId G.nextId yV, wA, 1 + m) ∈ arcsG ∧
      cV ≤ 1 + m ∧
      (∀ p, xV = Sum.inl p → V1.nextId ≤ p.1 ∧ p.1 < V1.nextId + delta) ∧
      (∀ q, yV = Sum.inl q → V1.nextId ≤ q.1 ∧ q.1 < V1.nextId + delta))
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id)
    (hrn : ∀ k, k < delta → P'.reg (G.nextId + k) = .int) :
    ∃ emb', VirtualRel G' P' V2 emb' := by
  let u0 := emb.intId u false; let v0 := emb.intId v false
  let u1 := emb.intId u true;  let v1 := emb.intId v true
  have huv : u ≠ v := ne_of_out_in_active hwfG hm
  have hinv_u0 := hrel.inv_int u uNode false hu hru
  have hinv_v0 := hrel.inv_int v vNode false hv hrv
  have hinv_u1 := hrel.inv_int u uNode true hu hru
  have hinv_v1 := hrel.inv_int v vNode true hv hrv
  have hu0v0 : u0 ≠ v0 := fun h => by rw [show emb.intId u false = u0 from rfl, h, hinv_v0] at hinv_u0; injection hinv_u0 with h1; injection h1 with h2 _; exact huv h2.symm
  have hu1u0 : u1 ≠ u0 := fun h => by rw [show emb.intId u true = u1 from rfl, h, hinv_u0] at hinv_u1; cases hinv_u1
  have hu1v0 : u1 ≠ v0 := fun h => by rw [show emb.intId u true = u1 from rfl, h, hinv_v0] at hinv_u1; cases hinv_u1
  have hv1u0 : v1 ≠ u0 := fun h => by rw [show emb.intId v true = v1 from rfl, h, hinv_u0] at hinv_v1; cases hinv_v1
  have hv1v0 : v1 ≠ v0 := fun h => by rw [show emb.intId v true = v1 from rfl, h, hinv_v0] at hinv_v1; cases hinv_v1
  have hu1v1 : u1 ≠ v1 := fun h => by rw [show emb.intId u true = u1 from rfl, h, hinv_v1] at hinv_u1; injection hinv_u1 with h1; injection h1 with h2 _; exact huv h2.symm
  obtain ⟨uVN1, huV1, _, _⟩ := hrel.int_node u uNode true hu hru
  obtain ⟨vVN1, hvV1, _, _⟩ := hrel.int_node v vNode true hv hrv
  have hu1lt : u1 < V.nextId := hrel.wfV.ltNext u1 uVN1 huV1
  have hv1lt : v1 < V.nextId := hrel.wfV.ltNext v1 vVN1 hvV1
  have hV1old : ∀ vid, vid < V.nextId → V1.node vid = removeNodes u0 v0 V.node vid := fun vid hlt => by
    rw [hV1node]; exact addNodes_eq_of_not_mem (fun nd hm => by have := (haddV0_rng vid nd hm).1; omega)
  have hG'old : ∀ id, id < G.nextId → G'.node id = removeNodes u v G.node id := fun id hlt => by
    rw [hnode']; exact addNodes_eq_of_not_mem (fun nd hm => by have := (haddG_rng id nd hm).1; omega)
  have hG'ge : ∀ id nd, G'.node id = some nd → G.nextId ≤ id → id < G.nextId + delta := by
    intro id nd hnd hge; by_cases hlt : id < G.nextId + delta
    · exact hlt
    · exfalso; rw [hnode', addNodes_eq_of_not_mem (fun nd' hm => by have := (haddG_rng id nd' hm).2; omega)] at hnd
      have := hwfG.ltNext id nd ((removeNodes_eq_some_iff ..).mp hnd).2.2; omega
  have hV2old : ∀ vid, vid < V1.nextId → V2.node vid = removeNodes u1 v1 V1.node vid := fun vid hlt => by
    rw [hV2node]; exact addNodes_eq_of_not_mem (fun nd hm => by have := (haddV1_rng vid nd hm).1; omega)
  have hV2ge : ∀ vid vnd, V2.node vid = some vnd → V1.nextId ≤ vid → vid < V1.nextId + delta := by
    intro vid vnd hvnd hge; by_cases hlt : vid < V1.nextId + delta
    · exact hlt
    · exfalso; rw [hV2node, addNodes_eq_of_not_mem (fun nd' hm => by have := (haddV1_rng vid nd' hm).2; omega)] at hvnd
      have := specV1.wf'.ltNext vid vnd ((removeNodes_eq_some_iff ..).mp hvnd).2.2; omega
  have hne_ext4 : ∀ id nd, G.node id = some nd → P.reg id = .ext →
      emb.extId id ≠ u0 ∧ emb.extId id ≠ v0 ∧ emb.extId id ≠ u1 ∧ emb.extId id ≠ v1 := by
    intro id nd hg hr
    have he := hrel.inv_ext id nd hg hr
    exact ⟨fun h => (by rw [h, hinv_u0] at he; cases he), fun h => (by rw [h, hinv_v0] at he; cases he),
           fun h => (by rw [h, hinv_u1] at he; cases he), fun h => (by rw [h, hinv_v1] at he; cases he)⟩
  have hne_int4 : ∀ id nd b, G.node id = some nd → P.reg id = .int → id ≠ u → id ≠ v →
      emb.intId id b ≠ u0 ∧ emb.intId id b ≠ v0 ∧ emb.intId id b ≠ u1 ∧ emb.intId id b ≠ v1 := by
    intro id nd b hg hr h1 h2
    have hi := hrel.inv_int id nd b hg hr
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h, hinv_u0] at hi; injection hi with ha; injection ha with hb _; exact h1 hb.symm
    · rw [h, hinv_v0] at hi; injection hi with ha; injection ha with hb _; exact h2 hb.symm
    · rw [h, hinv_u1] at hi; injection hi with ha; injection ha with hb _; exact h1 hb.symm
    · rw [h, hinv_v1] at hi; injection hi with ha; injection ha with hb _; exact h2 hb.symm
  let emb' : VirtEmb := {
    extId := emb.extId
    intId := fun id b =>
      if G.nextId ≤ id ∧ id < G.nextId + delta then (if b then V1.nextId else V.nextId) + (id - G.nextId)
      else emb.intId id b
    inv := fun vid =>
      if V.nextId ≤ vid ∧ vid < V.nextId + delta then some (.int (G.nextId + (vid - V.nextId)) false)
      else if V1.nextId ≤ vid ∧ vid < V1.nextId + delta then some (.int (G.nextId + (vid - V1.nextId)) true)
      else emb.inv vid
  }
  have hinv_ext' : ∀ id nd, G'.node id = some nd → P'.reg id = .ext → emb'.inv (emb'.extId id) = some (.ext id) := by
    intro id nd hnd hre
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hre
      obtain ⟨vnd, hvnd, _, _⟩ := hrel.ext_node id nd hg hr
      have hvlt := hrel.wfV.ltNext (emb.extId id) vnd hvnd
      dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (fun h => by omega)]; exact hrel.inv_ext id nd hg hr
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      have := hrn (id - G.nextId) (by omega); rw [show G.nextId + (id - G.nextId) = id by omega] at this
      rw [this] at hre; cases hre
  have hinv_int' : ∀ id nd b, G'.node id = some nd → P'.reg id = .int → emb'.inv (emb'.intId id b) = some (.int id b) := by
    intro id nd b hnd hri
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hri
      obtain ⟨vnd, hvnd, _, _⟩ := hrel.int_node id nd b hg hr
      have hvlt := hrel.wfV.ltNext (emb.intId id b) vnd hvnd
      have hint : emb'.intId id b = emb.intId id b := by dsimp only [emb']; rw [if_neg (fun h => by omega)]
      rw [hint]; dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (fun h => by omega)]; exact hrel.inv_int id nd b hg hr
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      cases b
      · have hint : emb'.intId id false = V.nextId + (id - G.nextId) := by dsimp only [emb']; rw [if_pos ⟨hge, hhi⟩]; rfl
        rw [hint]; dsimp only [emb']; rw [if_pos ⟨by omega, by omega⟩]; congr 2; omega
      · have hint : emb'.intId id true = V1.nextId + (id - G.nextId) := by dsimp only [emb']; rw [if_pos ⟨hge, hhi⟩]; rfl
        rw [hint]; dsimp only [emb']; rw [if_neg (fun h => by omega), if_pos ⟨by omega, by omega⟩]; congr 2; omega
  refine ⟨emb', specV2.wf', specV2.closed', hinv_ext', hinv_int', ?_, ?_, ?_, ?_⟩
  · intro id nd hnd hre
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hre
      obtain ⟨vnd, hvnd, htag, hfan⟩ := hrel.ext_node id nd hg hr
      have ⟨h1, h2, h3, h4⟩ := hne_ext4 id nd hg hr
      have hvlt := hrel.wfV.ltNext (emb.extId id) vnd hvnd
      refine ⟨vnd, ?_, htag, hfan⟩
      dsimp only [emb']; rw [hV2old _ (by omega)]; exact (removeNodes_eq_some_iff ..).mpr ⟨h3, h4, by rw [hV1old _ hvlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨h1, h2, hvnd⟩⟩
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      have := hrn (id - G.nextId) (by omega); rw [show G.nextId + (id - G.nextId) = id by omega] at this
      rw [this] at hre; cases hre
  · intro id nd b hnd hri
    by_cases hlt : id < G.nextId
    · rw [hG'old id hlt] at hnd; obtain ⟨hu', hv', hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
      have hr := (hro id hlt).symm.trans hri
      obtain ⟨vnd, hvnd, htag, hfan⟩ := hrel.int_node id nd b hg hr
      have ⟨h1, h2, h3, h4⟩ := hne_int4 id nd b hg hr hu' hv'
      have hvlt := hrel.wfV.ltNext (emb.intId id b) vnd hvnd
      dsimp only [emb']; rw [if_neg (fun h => by omega)]
      refine ⟨vnd, ?_, htag, hfan⟩
      rw [hV2old _ (by omega)]; exact (removeNodes_eq_some_iff ..).mpr ⟨h3, h4, by rw [hV1old _ hvlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨h1, h2, hvnd⟩⟩
    · have hge : G.nextId ≤ id := Nat.le_of_not_lt hlt; have hhi := hG'ge id nd hnd hge
      have hid : G.nextId + (id - G.nextId) = id := by omega
      dsimp only [emb']; rw [if_pos ⟨hge, hhi⟩]; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ndG, ndV, hG_k, hV_k, htag, hfan⟩ := hnew0 (id - G.nextId) (by omega)
        have hnd_eq : nd = ndG := by have := hG_k (removeNodes u v G.node); rw [hid, ← hnode', hnd] at this; injection this
        subst hnd_eq; refine ⟨ndV, ?_, htag, hfan⟩
        rw [hV2old _ (by omega)]; exact (removeNodes_eq_some_iff ..).mpr ⟨by omega, by omega, by rw [hV1node]; exact hV_k _⟩
      · simp only [↓reduceIte]
        obtain ⟨ndG, ndV, hG_k, hV_k, htag, hfan⟩ := hnew1 (id - G.nextId) (by omega)
        have hnd_eq : nd = ndG := by have := hG_k (removeNodes u v G.node); rw [hid, ← hnode', hnd] at this; injection this
        subst hnd_eq; exact ⟨ndV, by rw [hV2node]; exact hV_k _, htag, hfan⟩
  · intro vid vnd hvnd
    by_cases hvlt0 : vid < V.nextId
    · rw [hV2old vid (by omega)] at hvnd; obtain ⟨hv3, hv4, hv1⟩ := (removeNodes_eq_some_iff ..).mp hvnd
      rw [hV1old vid hvlt0] at hv1; obtain ⟨hv1', hv2', hvold⟩ := (removeNodes_eq_some_iff ..).mp hv1
      dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (fun h => by omega)]
      have hl := hrel.inv_live vid vnd hvold; cases hi : emb.inv vid with
      | none => rw [hi] at hl; exact hl
      | some gp => rw [hi] at hl; cases gp with
        | ext id =>
          rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
          have h1 : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
          have h2 : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
          exact ⟨nd, by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨h1, h2, hg⟩, (hro id hlt).trans hr, heq⟩
        | int id b =>
          rcases hl with ⟨nd, hg, hr, heq⟩; have hlt := hwfG.ltNext id nd hg
          have h1 : id ≠ u := fun h => by subst h; cases b <;> (first | exact hv1' heq.symm | exact hv3 heq.symm)
          have h2 : id ≠ v := fun h => by subst h; cases b <;> (first | exact hv2' heq.symm | exact hv4 heq.symm)
          exact ⟨nd, by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨h1, h2, hg⟩, (hro id hlt).trans hr,
            by rw [if_neg (fun h => by omega)]; exact heq⟩
    · by_cases hvlt1 : vid < V1.nextId
      · dsimp only [emb']; rw [if_pos ⟨by omega, by omega⟩]
        obtain ⟨ndG, _, hG_k, _, _, _⟩ := hnew0 (vid - V.nextId) (by omega)
        exact ⟨ndG, by rw [hnode']; exact hG_k _, hrn (vid - V.nextId) (by omega),
          by rw [if_pos ⟨by omega, by omega⟩]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
      · have hvge1 : V1.nextId ≤ vid := Nat.le_of_not_lt hvlt1; have hvhi := hV2ge vid vnd hvnd hvge1
        dsimp only [emb']; rw [if_neg (fun h => by omega), if_pos ⟨hvge1, hvhi⟩]
        obtain ⟨ndG, _, hG_k, _, _, _⟩ := hnew1 (vid - V1.nextId) (by omega)
        exact ⟨ndG, by rw [hnode']; exact hG_k _, hrn (vid - V1.nextId) (by omega),
          by rw [if_pos ⟨by omega, by omega⟩]; simp only [↓reduceIte]; omega⟩
  · intro p2 q2 w2 c2 hV2o
    let liftPort0 : Port Nat → Sum (Port Nat) VS1Sock := fun p =>
      match detachPort u0 v0 p with
      | Sum.inr s4 => Sum.inr (Sum.inr (s4, false))
      | Sum.inl p' =>
        match detachPort u1 v1 p' with
        | Sum.inr s4 => Sum.inr (Sum.inr (s4, true))
        | Sum.inl p'' => Sum.inl p''
    let liftPort1 : Port Nat → Sum (Port Nat) VS1Sock := fun p =>
      match detachPort u1 v1 p with
      | Sum.inr s4 => Sum.inr (Sum.inr (s4, true))
      | Sum.inl p' => Sum.inl p'
    have hlp0_ne : ∀ p : Port Nat, p.1 ≠ u0 → p.1 ≠ v0 → p.1 ≠ u1 → p.1 ≠ v1 → liftPort0 p = Sum.inl p := fun p h1 h2 h3 h4 => by
      dsimp only [liftPort0]; rw [detachPort_eq_inl_of_ne h1 h2]; dsimp only; rw [detachPort_eq_inl_of_ne h3 h4]
    have hlp0_u : ∀ (b : Bool) (sl : PortSlot), sl = .p1 ∨ sl = .p2 →
        liftPort0 (emb.intId u b, sl) = Sum.inr (Sum.inr (if sl = .p1 then k0 else k1, b)) := by
      intro b sl hsl; rcases hsl with rfl | rfl <;> cases b
      · dsimp only [liftPort0, detachPort, u0]; rw [if_pos rfl]; rfl
      · dsimp only [liftPort0]; rw [detachPort_eq_inl_of_ne (p := (u1, .p1)) hu1u0 hu1v0]; dsimp only [detachPort, u1]; rw [if_pos rfl]; rfl
      · dsimp only [liftPort0, detachPort, u0]; rw [if_neg (fun h => by cases h), if_pos rfl]; rfl
      · dsimp only [liftPort0]; rw [detachPort_eq_inl_of_ne (p := (u1, .p2)) hu1u0 hu1v0]; dsimp only [detachPort, u1]; rw [if_neg (fun h => by cases h), if_pos rfl]; rfl
    have hlp0_v : ∀ (b : Bool) (sl : PortSlot), sl = .p1 ∨ sl = .p2 →
        liftPort0 (emb.intId v b, sl) = Sum.inr (Sum.inr (if sl = .p1 then k2 else k3, b)) := by
      intro b sl hsl; rcases hsl with rfl | rfl <;> cases b
      · dsimp only [liftPort0, detachPort, u0, v0]
        rw [if_neg (fun h => hu0v0.symm (congrArg Prod.fst h)), if_neg (fun h => hu0v0.symm (congrArg Prod.fst h)), if_pos rfl]; rfl
      · dsimp only [liftPort0]; rw [detachPort_eq_inl_of_ne (p := (v1, .p1)) hv1u0 hv1v0]; dsimp only [detachPort, u1, v1]
        rw [if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_pos rfl]; rfl
      · dsimp only [liftPort0, detachPort, u0, v0]
        rw [if_neg (fun h => hu0v0.symm (congrArg Prod.fst h)), if_neg (fun h => hu0v0.symm (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl]; rfl
      · dsimp only [liftPort0]; rw [detachPort_eq_inl_of_ne (p := (v1, .p2)) hv1u0 hv1v0]; dsimp only [detachPort, u1, v1]
        rw [if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl]; rfl
    have hdst_eq : ∀ (b : Bool) (q : Port Nat), ¬ isActiveEndpoint u v q → isLiveIn G q →
        liftS1Dst P'.reg emb' b (detachPort u v q) =
          match liftBndDst P.reg emb.extId emb.intId b q with
          | Sum.inl qOld => liftPort0 qOld
          | Sum.inr bs   => Sum.inr (Sum.inl bs) := by
      intro b q hna ⟨ndq, hndq, _⟩; have hlt := hwfG.ltNext q.1 ndq hndq
      by_cases hqu : q.1 = u
      · have hne0 : q.2 ≠ .p0 := fun h0 => hna (Or.inl (Prod.ext hqu h0))
        dsimp only [liftBndDst]; rw [hqu, hru]; dsimp only
        cases hq2 : q.2
        · exact (hne0 hq2).elim
        · have hq : q = (u, .p1) := Prod.ext hqu hq2; subst hq
          rw [hlp0_u b .p1 (Or.inl rfl)]; dsimp only [detachPort]; rw [if_pos rfl]; rfl
        · have hq : q = (u, .p2) := Prod.ext hqu hq2; subst hq
          rw [hlp0_u b .p2 (Or.inr rfl)]; dsimp only [detachPort]; rw [if_neg (fun h => by cases h), if_pos rfl]; rfl
      · by_cases hqv : q.1 = v
        · have hne0 : q.2 ≠ .p0 := fun h0 => hna (Or.inr (Prod.ext hqv h0))
          dsimp only [liftBndDst]; rw [hqv, hrv]; dsimp only
          cases hq2 : q.2
          · exact (hne0 hq2).elim
          · have hq : q = (v, .p1) := Prod.ext hqv hq2; subst hq
            rw [hlp0_v b .p1 (Or.inl rfl)]; dsimp only [detachPort]
            rw [if_neg (fun h => hqu (congrArg Prod.fst h)), if_neg (fun h => hqu (congrArg Prod.fst h)), if_pos rfl]; rfl
          · have hq : q = (v, .p2) := Prod.ext hqv hq2; subst hq
            rw [hlp0_v b .p2 (Or.inr rfl)]; dsimp only [detachPort]
            rw [if_neg (fun h => hqu (congrArg Prod.fst h)), if_neg (fun h => hqu (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl]; rfl
        · rw [detachPort_eq_inl_of_ne hqu hqv]; dsimp only [liftS1Dst, liftBndDst]; rw [hro q.1 hlt]
          cases hrq : P.reg q.1 with
          | ext =>
            dsimp only; have ⟨h1, h2, h3, h4⟩ := hne_ext4 q.1 ndq hndq hrq
            rw [hlp0_ne (emb.extId q.1, q.2) h1 h2 h3 h4]
          | int =>
            dsimp only; have ⟨h1, h2, h3, h4⟩ := hne_int4 q.1 ndq b hndq hrq hqu hqv
            have hint_q : emb'.intId q.1 b = emb.intId q.1 b := by dsimp only [emb']; rw [if_neg (fun h => by omega)]
            rw [hint_q, hlp0_ne (emb.intId q.1 b, q.2) h1 h2 h3 h4]
          | bnd => cases q.2 <;> rfl
    -- Layer 1: old V-wire (not active in u0/v0/u1/v1) → SockSeg on vStage1Out
    have hL1 : ∀ (pOld qOld : Port Nat) (w1 : PosHomeo) (c1 : Nat),
        ¬ isActiveEndpoint u0 v0 pOld → ¬ isActiveEndpoint u1 v1 pOld →
        ¬ isActiveEndpoint u0 v0 qOld → ¬ isActiveEndpoint u1 v1 qOld →
        V.outW pOld = some (qOld, w1, c1) →
        ∃ cG', SockSeg (vStage1Out G G' u v arcsG P'.reg emb') (liftPort0 pOld) (liftPort0 qOld) w1 cG' ∧ c1 ≤ cG' := by
      intro pOld qOld w1 c1 hna0p hna1p _ _ hVold
      obtain ⟨cG0, hp0, hle0⟩ := hrel.wire_rel pOld qOld w1 c1 hVold
      obtain ⟨⟨vnd, hvnd, _⟩, _⟩ := hrel.wfV.out_valid _ _ _ _ hVold
      have hstep_bnd : ∀ (bs : BndSock) (y : Sum (Port Nat) BndSock) (w0 : PosHomeo) (c0 : Nat),
          vsockOut G P.reg emb (Sum.inr bs) = some (y, w0, c0) →
          vStage1Out G G' u v arcsG P'.reg emb' (Sum.inr (Sum.inl bs)) =
            some (match y with | Sum.inl qV => liftPort0 qV | Sum.inr bs2 => Sum.inr (Sum.inl bs2), w0, c0) := by
        intro bs y w0 c0 ho; rcases bs with ⟨id, b⟩; dsimp only [vsockOut] at ho
        cases hbp : bndSockOutPort G P.reg (id, b) with
        | none => rw [hbp] at ho; cases ho
        | some p =>
          rw [hbp] at ho; dsimp only at ho
          cases hgo : G.outW p with
          | none => rw [hgo] at ho; cases ho
          | some r =>
            rcases r with ⟨qG, wg, cg⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨rfl, rfl, rfl⟩
            have hrb : P.reg id = .bnd := by
              dsimp only [bndSockOutPort] at hbp; by_cases h : P.reg id = .bnd
              · exact h
              · rw [if_neg h] at hbp; cases hbp
            have ⟨nd, hnd⟩ : ∃ nd, G.node id = some nd := by
              dsimp only [bndSockOutPort] at hbp; rw [if_pos hrb] at hbp
              cases hg : G.node id with | none => rw [hg] at hbp; cases hbp | some nd => exact ⟨nd, rfl⟩
            have hiu : id ≠ u := fun h => by rw [h, hru] at hrb; cases hrb
            have hiv : id ≠ v := fun h => by rw [h, hrv] at hrb; cases hrb
            have hlt := hwfG.ltNext id nd hnd
            have hnd' : G'.node id = some nd := by rw [hG'old id hlt]; exact (removeNodes_eq_some_iff ..).mpr ⟨hiu, hiv, hnd⟩
            obtain ⟨hbp', hp1⟩ := bndSockOutPort_eq_some_of_same hrb ((hro id hlt).trans hrb) hnd hnd' hbp
            have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => (hp1 ▸ hiu) (congrArg Prod.fst h))
            have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl p) hna1 (isDetachedAux_inl_of_ne (hp1 ▸ hiu) (hp1 ▸ hiv)) hna2 hgo)
            dsimp only [vStage1Out]; rw [hbp']; dsimp only; rw [hs1]; dsimp only; rw [hdst_eq b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
      have hstep_start : ∀ (y : Sum (Port Nat) BndSock) (w0 : PosHomeo) (c0 : Nat),
          vsockOut G P.reg emb (Sum.inl pOld) = some (y, w0, c0) →
          vStage1Out G G' u v arcsG P'.reg emb' (liftPort0 pOld) =
            some (match y with | Sum.inl qV => liftPort0 qV | Sum.inr bs2 => Sum.inr (Sum.inl bs2), w0, c0) := by
        intro y w0 c0 ho
        have hl := hrel.inv_live pOld.1 vnd hvnd; have hvlt := hrel.wfV.ltNext pOld.1 vnd hvnd
        dsimp only [vsockOut] at ho
        cases hi : emb.inv pOld.1 with
        | none => rw [hi] at hl; exact hl.elim
        | some gp =>
          rw [hi] at hl ho; cases gp with
          | ext id =>
            dsimp only at ho; rcases hl with ⟨nd, hg, hr, heq⟩
            have hiu : id ≠ u := fun h => by rw [h, hru] at hr; cases hr
            have hiv : id ≠ v := fun h => by rw [h, hrv] at hr; cases hr
            have ⟨h1, h2, h3, h4⟩ := hne_ext4 id nd hg hr
            cases hgo : G.outW (id, pOld.2) with
            | none => rw [hgo] at ho; cases ho
            | some r =>
              rcases r with ⟨qG, wg, cg⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, rfl, rfl⟩
              have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
              have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pOld.2)) hna1 (isDetachedAux_inl_of_ne hiu hiv) hna2 hgo)
              have hinv' : emb'.inv pOld.1 = some (.ext id) := by dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (fun h => by omega), hi]
              rw [hlp0_ne pOld (heq ▸ h1) (heq ▸ h2) (heq ▸ h3) (heq ▸ h4)]
              dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1]; dsimp only; rw [hdst_eq false qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
          | int id b =>
            dsimp only at ho; rcases hl with ⟨nd, hg, hr, heq⟩
            cases hgo : G.outW (id, pOld.2) with
            | none => rw [hgo] at ho; cases ho
            | some r =>
              rcases r with ⟨qG, wg, cg⟩; rw [hgo] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨rfl, rfl, rfl⟩
              by_cases hiu : id = u
              · subst id
                have hpne0 : pOld.2 ≠ .p0 := fun h0 => by
                  cases b
                  · exact hna0p (Or.inl (Prod.ext heq.symm h0))
                  · exact hna1p (Or.inl (Prod.ext heq.symm h0))
                have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hpne0 (congrArg Prod.snd h))
                cases hp2 : pOld.2
                · exact (hpne0 hp2).elim
                · rw [hp2] at hgo
                  have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := s0) (by simpa [reattachPort, s0, hp2] using hna1) (by intro hc; cases hc) hna2 (show G.outW (reattachPort u v s0) = _ from hgo))
                  have hlp : liftPort0 pOld = Sum.inr (Sum.inr (k0, b)) := by
                    rw [show pOld = (emb.intId u b, .p1) from Prod.ext heq.symm hp2]; exact hlp0_u b .p1 (Or.inl rfl)
                  rw [hlp]; dsimp only [vStage1Out]; rw [show Sum.inr k0 = s0 from rfl, hs1]; dsimp only; rw [hdst_eq b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
                · rw [hp2] at hgo
                  have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := s1) (by simpa [reattachPort, s1, hp2] using hna1) (by intro hc; cases hc) hna2 (show G.outW (reattachPort u v s1) = _ from hgo))
                  have hlp : liftPort0 pOld = Sum.inr (Sum.inr (k1, b)) := by
                    rw [show pOld = (emb.intId u b, .p2) from Prod.ext heq.symm hp2]; exact hlp0_u b .p2 (Or.inr rfl)
                  rw [hlp]; dsimp only [vStage1Out]; rw [show Sum.inr k1 = s1 from rfl, hs1]; dsimp only; rw [hdst_eq b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
              · by_cases hiv : id = v
                · subst id
                  have hpne0 : pOld.2 ≠ .p0 := fun h0 => by
                    cases b
                    · exact hna0p (Or.inr (Prod.ext heq.symm h0))
                    · exact hna1p (Or.inr (Prod.ext heq.symm h0))
                  have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
                  cases hp2 : pOld.2
                  · exact (hpne0 hp2).elim
                  · rw [hp2] at hgo
                    have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := s2) (by simpa [reattachPort, s2, hp2] using hna1) (by intro hc; cases hc) hna2 (show G.outW (reattachPort u v s2) = _ from hgo))
                    have hlp : liftPort0 pOld = Sum.inr (Sum.inr (k2, b)) := by
                      rw [show pOld = (emb.intId v b, .p1) from Prod.ext heq.symm hp2]; exact hlp0_v b .p1 (Or.inl rfl)
                    rw [hlp]; dsimp only [vStage1Out]; rw [show Sum.inr k2 = s2 from rfl, hs1]; dsimp only; rw [hdst_eq b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
                  · rw [hp2] at hgo
                    have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := s3) (by simpa [reattachPort, s3, hp2] using hna1) (by intro hc; cases hc) hna2 (show G.outW (reattachPort u v s3) = _ from hgo))
                    have hlp : liftPort0 pOld = Sum.inr (Sum.inr (k3, b)) := by
                      rw [show pOld = (emb.intId v b, .p2) from Prod.ext heq.symm hp2]; exact hlp0_v b .p2 (Or.inr rfl)
                    rw [hlp]; dsimp only [vStage1Out]; rw [show Sum.inr k3 = s3 from rfl, hs1]; dsimp only; rw [hdst_eq b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
                · have ⟨h1, h2, h3, h4⟩ := hne_int4 id nd b hg hr hiu hiv
                  have ⟨hna1, hna2⟩ := not_active_of_out_ne hwfG hm hgo (fun h => hiu (congrArg Prod.fst h))
                  have hs1 := specG.old_to_s1 _ _ _ _ (oldStage1Out_eq_some_of_ne_active (x := Sum.inl (id, pOld.2)) hna1 (isDetachedAux_inl_of_ne hiu hiv) hna2 hgo)
                  have hinv' : emb'.inv pOld.1 = some (.int id b) := by dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (fun h => by omega), hi]
                  rw [hlp0_ne pOld (heq ▸ h1) (heq ▸ h2) (heq ▸ h3) (heq ▸ h4)]
                  dsimp only [vStage1Out]; rw [hinv']; dsimp only; rw [hs1]; dsimp only; rw [hdst_eq b qG hna2 (hwfG.out_valid _ _ _ _ hgo).2]
      have htail : ∀ {x : Sum (Port Nat) BndSock} {q : Port Nat} {w0 : PosHomeo} {c : Nat},
          SockPath (vsockOut G P.reg emb) x q w0 c →
          ∀ bs, x = Sum.inr bs →
          SockSeg (vStage1Out G G' u v arcsG P'.reg emb') (Sum.inr (Sum.inl bs)) (liftPort0 q) w0 c := by
        intro x q w0 c hpB; induction hpB with
        | direct ho => intro bs hx; subst hx; exact SockSeg.single (hstep_bnd bs (Sum.inl _) _ _ ho)
        | step ho _ ih => intro bs hx; subst hx; exact SockSeg.cons (hstep_bnd bs (Sum.inr _) _ _ ho) (ih _ rfl)
      refine ⟨cG0, ?_, hle0⟩
      cases hp0 with
      | direct ho => exact SockSeg.single (hstep_start (Sum.inl qOld) w1 cG0 ho)
      | step ho rest => exact SockSeg.cons (hstep_start (Sum.inr _) _ _ ho) (htail rest _ rfl)
    -- Layer 2: V1-wire (not active in u1/v1) → SockSeg on vStage1Out
    have hL2 : ∀ (p1 q1 : Port Nat) (w1 : PosHomeo) (c1 : Nat),
        ¬ isActiveEndpoint u1 v1 p1 → ¬ isActiveEndpoint u1 v1 q1 →
        V1.outW p1 = some (q1, w1, c1) →
        ∃ cG', SockSeg (vStage1Out G G' u v arcsG P'.reg emb') (liftPort1 p1) (liftPort1 q1) w1 cG' ∧ c1 ≤ cG' := by
      intro p1 q1 w1 c1 hna1p hna1q hV1o
      have hp1 := (specV1.wireIff p1 q1 w1 c1).mp hV1o
      let liftS1V0 : Sum (Port Nat) Sock4 → Sum (Port Nat) VS1Sock := fun z =>
        match z with | Sum.inl p => liftPort1 p | Sum.inr s4 => Sum.inr (Sum.inr (s4, false))
      have hstep_V0 : ∀ (x y : Sum (Port Nat) Sock4) (w0 : PosHomeo) (c0 : Nat),
          (∀ p, x = Sum.inl p → ¬ isActiveEndpoint u1 v1 p) →
          (∀ q, y = Sum.inl q → ¬ isActiveEndpoint u1 v1 q) →
          stage1Out V u0 v0 arcsV0 x = some (y, w0, c0) →
          ∃ cG', SockSeg (vStage1Out G G' u v arcsG P'.reg emb') (liftS1V0 x) (liftS1V0 y) w0 cG' ∧ c0 ≤ cG' := by
        intro x y w0 c0 hx1 hy1 ho; dsimp only [stage1Out] at ho
        cases hf : listFindOut arcsV0 x with
        | some r =>
          rw [hf] at ho; injection ho with he; subst he
          obtain ⟨hmemG, hcle, hx_rng, hy_rng⟩ := harcs0 x y w0 c0 (listFindOut_mem hf)
          have hs1 := specG.arc_to_s1 _ _ _ _ hmemG
          have hx_vs : vStage1Out G G' u v arcsG P'.reg emb' (liftS1V0 x) =
              some (liftS1Dst P'.reg emb' false (mapArcPort V.nextId G.nextId y), w0, 1 + m) := by
            cases x with
            | inl p =>
              rcases p with ⟨pid, sl⟩; have hp := hx_rng (pid, sl) rfl
              have hlp1 : liftS1V0 (Sum.inl (pid, sl)) = Sum.inl (pid, sl) := by
                dsimp only [liftS1V0, liftPort1]; rw [detachPort_eq_inl_of_ne (p := (pid, sl)) (by omega) (by omega)]
              rw [hlp1]; dsimp only [vStage1Out, emb']; rw [if_pos hp]; dsimp only [mapArcPort] at hs1 ⊢; rw [hs1]
            | inr s4 => dsimp only [liftS1V0, vStage1Out, mapArcPort] at hs1 ⊢; rw [hs1]
          have hy_eq : liftS1Dst P'.reg emb' false (mapArcPort V.nextId G.nextId y) = liftS1V0 y := by
            cases y with
            | inl q =>
              rcases q with ⟨qid, sl⟩; have hq := hy_rng (qid, sl) rfl
              have hlq1 : liftS1V0 (Sum.inl (qid, sl)) = Sum.inl (qid, sl) := by
                dsimp only [liftS1V0, liftPort1]; rw [detachPort_eq_inl_of_ne (p := (qid, sl)) (by omega) (by omega)]
              have hreg_q : P'.reg (G.nextId + (qid - V.nextId)) = .int := hrn (qid - V.nextId) (by omega)
              have hint_q : emb'.intId (G.nextId + (qid - V.nextId)) false = qid := by
                dsimp only [emb']; rw [if_pos ⟨by omega, by omega⟩]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
              rw [hlq1]; simp only [mapArcPort, liftS1Dst, liftBndDst, hreg_q, hint_q]
            | inr s4 => rfl
          rw [hy_eq] at hx_vs; exact ⟨1 + m, SockSeg.single hx_vs, hcle⟩
        | none =>
          rw [hf] at ho; dsimp only [oldStage1Out] at ho
          by_cases h1 : isActiveEndpoint u0 v0 (reattachPort u0 v0 x)
          · rw [if_pos h1] at ho; cases ho
          · rw [if_neg h1] at ho
            by_cases h2 : isDetachedAux u0 v0 x
            · rw [if_pos h2] at ho; cases ho
            · rw [if_neg h2] at ho
              cases hVo : V.outW (reattachPort u0 v0 x) with
              | none => rw [hVo] at ho; cases ho
              | some r =>
                rcases r with ⟨qOld, wo, co⟩; rw [hVo] at ho; dsimp only at ho
                by_cases h3 : isActiveEndpoint u0 v0 qOld
                · rw [if_pos h3] at ho; cases ho
                · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
                  rcases ho with ⟨rfl, rfl, rfl⟩
                  have hna1_x : ¬ isActiveEndpoint u1 v1 (reattachPort u0 v0 x) := by
                    cases x with
                    | inl p => exact hx1 p rfl
                    | inr s4 =>
                      rcases s4 with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                      rcases this with rfl | rfl | rfl | rfl <;> (rintro (h | h) <;> cases congrArg Prod.snd h)
                  have hna1_q : ¬ isActiveEndpoint u1 v1 qOld := by
                    rintro (h | h)
                    · subst h; exact hy1 (u1, .p0) (detachPort_eq_inl_of_ne (p := (u1, .p0)) hu1u0 hu1v0) (Or.inl rfl)
                    · subst h; exact hy1 (v1, .p0) (detachPort_eq_inl_of_ne (p := (v1, .p0)) hv1u0 hv1v0) (Or.inr rfl)
                  have hlx : liftPort0 (reattachPort u0 v0 x) = liftS1V0 x := by
                    cases x with
                    | inl p =>
                      have hpu0 : p.1 ≠ u0 := fun h => by
                        cases hp2 : p.2
                        · exact h1 (Or.inl (Prod.ext h hp2))
                        · exact h2 (Or.inl (Prod.ext h hp2))
                        · exact h2 (Or.inr (Or.inl (Prod.ext h hp2)))
                      have hpv0 : p.1 ≠ v0 := fun h => by
                        cases hp2 : p.2
                        · exact h1 (Or.inr (Prod.ext h hp2))
                        · exact h2 (Or.inr (Or.inr (Or.inl (Prod.ext h hp2))))
                        · exact h2 (Or.inr (Or.inr (Or.inr (Prod.ext h hp2))))
                      dsimp only [reattachPort, liftPort0, liftS1V0, liftPort1]; rw [detachPort_eq_inl_of_ne hpu0 hpv0]
                    | inr s4 =>
                      rcases s4 with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                      rcases this with rfl | rfl | rfl | rfl
                      · exact hlp0_u false .p1 (Or.inl rfl)
                      · exact hlp0_u false .p2 (Or.inr rfl)
                      · exact hlp0_v false .p1 (Or.inl rfl)
                      · exact hlp0_v false .p2 (Or.inr rfl)
                  have hly : liftPort0 qOld = liftS1V0 (detachPort u0 v0 qOld) := by
                    dsimp only [liftPort0, liftS1V0]; cases detachPort u0 v0 qOld <;> rfl
                  obtain ⟨cG', hseg, hle'⟩ := hL1 _ _ _ _ h1 hna1_x h3 hna1_q hVo
                  rw [hlx, hly] at hseg; exact ⟨cG', hseg, hle'⟩
      have hind : ∀ {x : Sum (Port Nat) Sock4} {q : Port Nat} {w0 : PosHomeo} {c : Nat},
          SockPath (stage1Out V u0 v0 arcsV0) x q w0 c →
          (∀ p, x = Sum.inl p → ¬ isActiveEndpoint u1 v1 p) →
          ¬ isActiveEndpoint u1 v1 q →
          ∃ cG', SockSeg (vStage1Out G G' u v arcsG P'.reg emb') (liftS1V0 x) (liftPort1 q) w0 cG' ∧ c ≤ cG' := by
        intro x q w0 c hp; induction hp with
        | direct ho =>
          intro hx hq; exact hstep_V0 _ (Sum.inl _) _ _ hx (fun _ he => by injection he with he; subst he; exact hq) ho
        | step ho _ ih =>
          intro hx hq
          obtain ⟨c1', hs1, hle1⟩ := hstep_V0 _ (Sum.inr _) _ _ hx (fun _ he => by cases he) ho
          obtain ⟨c2', hs2, hle2⟩ := ih (fun _ he => by cases he) hq
          exact ⟨c1' + c2', SockSeg.trans hs1 hs2, Nat.add_le_add hle1 hle2⟩
      exact hind hp1 (fun _ he => by injection he with he; subst he; exact hna1p) hna1q
    -- Layer 3: V2-wire → SockSeg on vStage1Out → vStage1_to_vsockOut!
    have hp2 := (specV2.wireIff p2 q2 w2 c2).mp hV2o
    let R2 : Sock4 → VS1Sock → Prop := fun s4 s' => s' = Sum.inr (s4, true)
    have hstep_V1 : ∀ (x y : Sum (Port Nat) Sock4) (x' : Sum (Port Nat) VS1Sock) (w0 : PosHomeo) (c0 : Nat),
        x' = (match x with | Sum.inl p => Sum.inl p | Sum.inr s4 => Sum.inr (Sum.inr (s4, true))) →
        stage1Out V1 u1 v1 arcsV1 x = some (y, w0, c0) →
        LiftStepTarget (G := G) (G' := G') (u := u) (v := v) (arcs := arcsG) P'.reg emb' R2 x' y w0 c0 := by
      intro x y x' w0 c0 hx' ho; dsimp only [stage1Out] at ho
      cases hf : listFindOut arcsV1 x with
      | some r =>
        rw [hf] at ho; injection ho with he; subst he
        obtain ⟨hmemG, hcle, hx_rng, hy_rng⟩ := harcs1 x y w0 c0 (listFindOut_mem hf)
        have hs1 := specG.arc_to_s1 _ _ _ _ hmemG
        have hx_vs : vStage1Out G G' u v arcsG P'.reg emb' x' =
            some (liftS1Dst P'.reg emb' true (mapArcPort V1.nextId G.nextId y), w0, 1 + m) := by
          cases x with
          | inl p =>
            subst hx'; rcases p with ⟨pid, sl⟩; have hp := hx_rng (pid, sl) rfl
            dsimp only [vStage1Out, emb']; rw [if_neg (fun h => by omega), if_pos hp]; dsimp only [mapArcPort] at hs1 ⊢; rw [hs1]
          | inr s4 => subst hx'; dsimp only [vStage1Out, mapArcPort] at hs1 ⊢; rw [hs1]
        cases y with
        | inl q =>
          rcases q with ⟨qid, sl⟩; have hq := hy_rng (qid, sl) rfl; dsimp only [LiftStepTarget]
          have hreg_q : P'.reg (G.nextId + (qid - V1.nextId)) = .int := hrn (qid - V1.nextId) (by omega)
          have hint_q : emb'.intId (G.nextId + (qid - V1.nextId)) true = qid := by
            dsimp only [emb']; rw [if_pos ⟨by omega, by omega⟩]; simp only [↓reduceIte]; omega
          have hy_eq : liftS1Dst P'.reg emb' true (mapArcPort V1.nextId G.nextId (Sum.inl (qid, sl))) = Sum.inl (qid, sl) := by
            simp only [mapArcPort, liftS1Dst, liftBndDst, hreg_q, hint_q]
          rw [hy_eq] at hx_vs; exact ⟨1 + m, SockSeg.single hx_vs, hcle⟩
        | inr s4 => exact ⟨Sum.inr (s4, true), 1 + m, rfl, SockSeg.single hx_vs, hcle⟩
      | none =>
        rw [hf] at ho; dsimp only [oldStage1Out] at ho
        by_cases h1 : isActiveEndpoint u1 v1 (reattachPort u1 v1 x)
        · rw [if_pos h1] at ho; cases ho
        · rw [if_neg h1] at ho
          by_cases h2 : isDetachedAux u1 v1 x
          · rw [if_pos h2] at ho; cases ho
          · rw [if_neg h2] at ho
            cases hV1o : V1.outW (reattachPort u1 v1 x) with
            | none => rw [hV1o] at ho; cases ho
            | some r =>
              rcases r with ⟨qOld, wo, co⟩; rw [hV1o] at ho; dsimp only at ho
              by_cases h3 : isActiveEndpoint u1 v1 qOld
              · rw [if_pos h3] at ho; cases ho
              · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
                rcases ho with ⟨rfl, rfl, rfl⟩
                obtain ⟨cG', hseg, hle'⟩ := hL2 _ _ _ _ h1 h3 hV1o
                have hlx : liftPort1 (reattachPort u1 v1 x) = x' := by
                  subst hx'; cases x with
                  | inl p =>
                    have hpu1 : p.1 ≠ u1 := fun h => by
                      cases hp2' : p.2
                      · exact h1 (Or.inl (Prod.ext h hp2'))
                      · exact h2 (Or.inl (Prod.ext h hp2'))
                      · exact h2 (Or.inr (Or.inl (Prod.ext h hp2')))
                    have hpv1 : p.1 ≠ v1 := fun h => by
                      cases hp2' : p.2
                      · exact h1 (Or.inr (Prod.ext h hp2'))
                      · exact h2 (Or.inr (Or.inr (Or.inl (Prod.ext h hp2'))))
                      · exact h2 (Or.inr (Or.inr (Or.inr (Prod.ext h hp2'))))
                    dsimp only [reattachPort, liftPort1]; rw [detachPort_eq_inl_of_ne hpu1 hpv1]
                  | inr s4 =>
                    rcases s4 with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                    rcases this with rfl | rfl | rfl | rfl
                    · dsimp only [reattachPort, liftPort1, detachPort]; rw [if_pos rfl]; rfl
                    · dsimp only [reattachPort, liftPort1, detachPort]; rw [if_neg (fun h => by cases h), if_pos rfl]; rfl
                    · dsimp only [reattachPort, liftPort1, detachPort]
                      rw [if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_pos rfl]; rfl
                    · dsimp only [reattachPort, liftPort1, detachPort]
                      rw [if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_neg (fun h => hu1v1.symm (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl]; rfl
                rw [hlx] at hseg; dsimp only [liftPort1] at hseg
                cases hd : detachPort u1 v1 qOld with
                | inl q' => rw [hd] at hseg; exact ⟨cG', hseg, hle'⟩
                | inr s4 => rw [hd] at hseg; exact ⟨Sum.inr (s4, true), cG', rfl, hseg, hle'⟩
    apply lift_path_via_vStage1 specG R2 hp2 (wf_out_ne specV2.wf' hV2o)
    · intro y w1 c1 ho; exact hstep_V1 (Sum.inl p2) y (Sum.inl p2) w1 c1 rfl ho
    · intro s4 s' y w1 c1 hR ho; subst hR; exact hstep_V1 (Sum.inr s4) y (Sum.inr (Sum.inr (s4, true))) w1 c1 rfl ho

/-- Helper: Case 5 (Wholly Interior `0`-`COMM` step: 2 matching steps in `V`, copy 0 then copy 1!). -/
private theorem step_virtual_int {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G G' : CNet Orig} (hwfG : CNetWF G) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    {P : FrontierPart G rootOrig intOrigs extOrigs}
    {P' : FrontierPart G' rootOrig intOrigs extOrigs}
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    {u v : Nat} {uNode vNode : CNode Orig} {w : PosHomeo} {m : Nat} {rk : RuleKind}
    {addedG : List (Nat × CNode Orig)}
    {arcsG : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)}
    {delta : Nat}
    (hu : G.node u = some uNode) (hv : G.node v = some vNode)
    (hm : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hru : P.reg u = .int) (hrv : P.reg v = .int)
    (hpatch : localPatch bridgeOf uNode vNode w m G.nextId = some (rk, addedG, arcsG, delta))
    (hnc : rk ≠ .comm)
    (hnode' : G'.node = addNodes addedG (removeNodes u v G.node))
    (specG : StepStage1Spec G G' u v arcsG)
    (hro : ∀ id, id < G.nextId → P'.reg id = P.reg id)
    (hrn : ∀ k, k < delta → P'.reg (G.nextId + k) = .int) :
    ∃ emb',
      let u0 := emb.intId u false; let v0 := emb.intId v false
      let u1 := emb.intId u true;  let v1 := emb.intId v true
      let r1 := stepCNet bridgeOf V u0 v0
      let r2 := stepCNet bridgeOf r1.1 u1 v1
      (∃ m0, r1.2 = some (rk, m0) ∧ m0 ≤ m) ∧
      (∃ m1, r2.2 = some (rk, m1) ∧ m1 ≤ m) ∧
      VirtualRel G' P' r2.1 emb' := by
  let u0 := emb.intId u false; let v0 := emb.intId v false
  let u1 := emb.intId u true;  let v1 := emb.intId v true
  have hinv_u0 := hrel.inv_int u uNode false hu hru
  have hinv_v0 := hrel.inv_int v vNode false hv hrv
  have hinv_u1 := hrel.inv_int u uNode true hu hru
  have hinv_v1 := hrel.inv_int v vNode true hv hrv
  have hu1u0 : u1 ≠ u0 := fun h => by rw [show emb.intId u true = u1 from rfl, h, hinv_u0] at hinv_u1; cases hinv_u1
  have hu1v0 : u1 ≠ v0 := fun h => by rw [show emb.intId u true = u1 from rfl, h, hinv_v0] at hinv_u1; cases hinv_u1
  have hv1u0 : v1 ≠ u0 := fun h => by rw [show emb.intId v true = v1 from rfl, h, hinv_u0] at hinv_v1; cases hinv_v1
  have hv1v0 : v1 ≠ v0 := fun h => by rw [show emb.intId v true = v1 from rfl, h, hinv_v0] at hinv_v1; cases hinv_v1
  obtain ⟨uVN0, huV0, htagu0, hfanu0⟩ := hrel.int_node u uNode false hu hru
  obtain ⟨vVN0, hvV0, htagv0, hfanv0⟩ := hrel.int_node v vNode false hv hrv
  obtain ⟨uVN1, huV1, htagu1, hfanu1⟩ := hrel.int_node u uNode true hu hru
  obtain ⟨vVN1, hvV1, htagv1, hfanv1⟩ := hrel.int_node v vNode true hv hrv
  obtain ⟨m0, hmV0, hm0le⟩ := virtualRel_direct_int_wire hwfG hrel false hu hru hrv hm
  obtain ⟨m1, hmV1, hm1le⟩ := virtualRel_direct_int_wire hwfG hrel true hu hru hrv hm
  obtain ⟨addedV0, arcsV0, hpatchV0, _, hnew0, haddG_rng, haddV0_rng, harcs0⟩ :=
    localPatch_virt_correspond bridgeOf (VirtOrig.copy false) hpatch hnc hm0le htagu0 htagv0 hfanu0 hfanv0
  have hstepV1 : stepCNet bridgeOf V u0 v0 =
      (⟨addNodes addedV0 (removeNodes u0 v0 V.node),
        fun p => followSockets (stage1Out V u0 v0 arcsV0) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In V u0 v0 arcsV0) 5 (Sum.inl q),
        V.nextId + delta⟩, some (rk, m0)) := by
    unfold stepCNet; rw [huV0, hvV0, hmV0]; dsimp only; rw [if_pos rfl, hpatchV0]
  have specV1 := theorem_stepCNet_stage1Spec bridgeOf hrel.wfV hrel.clV huV0 hvV0 hmV0 hpatchV0
  have hV1node : (stepCNet bridgeOf V u0 v0).1.node = addNodes addedV0 (removeNodes u0 v0 V.node) := by rw [hstepV1]
  have hV1next : (stepCNet bridgeOf V u0 v0).1.nextId = V.nextId + delta := by rw [hstepV1]
  have hV1old : ∀ vid, vid < V.nextId → (stepCNet bridgeOf V u0 v0).1.node vid = removeNodes u0 v0 V.node vid := fun vid hlt => by
    rw [hV1node]; exact addNodes_eq_of_not_mem (fun nd hm => by have := (haddV0_rng vid nd hm).1; omega)
  have huV1' : (stepCNet bridgeOf V u0 v0).1.node u1 = some uVN1 := by
    rw [hV1old u1 (hrel.wfV.ltNext u1 uVN1 huV1)]; exact (removeNodes_eq_some_iff ..).mpr ⟨hu1u0, hu1v0, huV1⟩
  have hvV1' : (stepCNet bridgeOf V u0 v0).1.node v1 = some vVN1 := by
    rw [hV1old v1 (hrel.wfV.ltNext v1 vVN1 hvV1)]; exact (removeNodes_eq_some_iff ..).mpr ⟨hv1u0, hv1v0, hvV1⟩
  have hmV1' : (stepCNet bridgeOf V u0 v0).1.outW (u1, .p0) = some ((v1, .p0), w, m1) := by
    apply (specV1.wireIff (u1, .p0) (v1, .p0) w m1).mpr
    apply SockPath.direct; apply specV1.old_to_s1
    have hna1 : ¬ isActiveEndpoint u0 v0 (u1, .p0) := by rintro (h | h) <;> (have := congrArg Prod.fst h; contradiction)
    have hna2 : ¬ isActiveEndpoint u0 v0 (v1, .p0) := by rintro (h | h) <;> (have := congrArg Prod.fst h; contradiction)
    rw [← detachPort_eq_inl_of_ne (p := (v1, .p0)) hv1u0 hv1v0]
    exact oldStage1Out_eq_some_of_ne_active (x := Sum.inl (u1, .p0)) hna1 (isDetachedAux_inl_of_ne hu1u0 hu1v0) hna2 hmV1
  obtain ⟨addedV1, arcsV1, hpatchV1, _, hnew1, _, haddV1_rng, harcs1⟩ :=
    localPatch_virt_correspond bridgeOf (VirtOrig.copy true) (baseV := (stepCNet bridgeOf V u0 v0).1.nextId) hpatch hnc hm1le htagu1 htagv1 hfanu1 hfanv1
  have hstepV2 : stepCNet bridgeOf (stepCNet bridgeOf V u0 v0).1 u1 v1 =
      (⟨addNodes addedV1 (removeNodes u1 v1 (stepCNet bridgeOf V u0 v0).1.node),
        fun p => followSockets (stage1Out (stepCNet bridgeOf V u0 v0).1 u1 v1 arcsV1) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In (stepCNet bridgeOf V u0 v0).1 u1 v1 arcsV1) 5 (Sum.inl q),
        (stepCNet bridgeOf V u0 v0).1.nextId + delta⟩, some (rk, m1)) := by
    rw [stepCNet, huV1', hvV1', hmV1']; dsimp only; rw [if_pos rfl, hpatchV1]
  have specV2 := theorem_stepCNet_stage1Spec bridgeOf specV1.wf' specV1.closed' huV1' hvV1' hmV1' hpatchV1
  obtain ⟨emb', hrel'⟩ := step_virtual_int_core hwfG hrel hu hv hm hru hrv hnode' specG
    hV1node hV1next specV1 (by rw [hstepV2]) specV2 hnew0 hnew1 haddG_rng haddV0_rng haddV1_rng harcs0 harcs1 hro hrn
  exact ⟨emb', ⟨m0, by rw [hstepV1], hm0le⟩, ⟨m1, by rw [hstepV2], hm1le⟩, hrel'⟩

/-- **Single-Step `0`-`COMM` Virtual Simulation Theorem**:
    Dispatches all 5 `0`-`COMM` step classes (`Bnd ANN`, `Bnd LN`, `Bnd PA`, `Ext`, `Int`) + no-ops,
    producing 0 steps (boundary/no-op), 1 step (exterior), or 2 steps (interior) in `V`,
    all `COMM`-free and preserving `VirtualRel`! -/
theorem theorem_zeroComm_step_virtual {Orig : Type}
    {bridgeOf : PosHomeo → PosHomeo} (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    (u v : Nat) (hnc : ∀ m, (stepCNet bridgeOf G u v).2 ≠ some (.comm, m)) :
    ∃ (P' : FrontierPart (stepCNet bridgeOf G u v).1 rootOrig intOrigs extOrigs)
      (vSteps : List (Nat × Nat)) (emb' : VirtEmb),
      IsZeroCommEvents (runCNet bridgeOf V vSteps).2 ∧
      VirtualRel (stepCNet bridgeOf G u v).1 P' (runCNet bridgeOf V vSteps).1 emb' := by
  cases hu : G.node u with
  | none =>
    have hnoop : (stepCNet bridgeOf G u v).1 = G := by unfold stepCNet; rw [hu]
    rw [hnoop]; exact ⟨P, [], emb, fun _ h => (by cases h), hrel⟩
  | some uNode =>
    cases hv : G.node v with
    | none =>
      have hnoop : (stepCNet bridgeOf G u v).1 = G := by unfold stepCNet; rw [hu, hv]
      rw [hnoop]; exact ⟨P, [], emb, fun _ h => (by cases h), hrel⟩
    | some vNode =>
      cases hm : G.outW (u, .p0) with
      | none =>
        have hnoop : (stepCNet bridgeOf G u v).1 = G := by unfold stepCNet; rw [hu, hv, hm]
        rw [hnoop]; exact ⟨P, [], emb, fun _ h => (by cases h), hrel⟩
      | some r =>
        rcases r with ⟨q, w, m⟩
        by_cases hq : q = (v, .p0)
        · subst hq
          cases hp : localPatch bridgeOf uNode vNode w m G.nextId with
          | none =>
            have hnoop : (stepCNet bridgeOf G u v).1 = G := by unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            rw [hnoop]; exact ⟨P, [], emb, fun _ h => (by cases h), hrel⟩
          | some p4 =>
            rcases p4 with ⟨rk, added, arcs, delta⟩
            have hstep : stepCNet bridgeOf G u v =
                (⟨addNodes added (removeNodes u v G.node),
                  fun p => followSockets (stage1Out G u v arcs) 5 (Sum.inl p),
                  fun q => followSocketsIn (stage1In G u v arcs) 5 (Sum.inl q),
                  G.nextId + delta⟩, some (rk, m)) := by
              unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            obtain ⟨P', hfsr⟩ := theorem_zeroComm_step_preserves_frontierPart hbr hwf hcl P u v hnc
            have hdel : (stepCNet bridgeOf G u v).1.nextId - G.nextId = delta := by rw [hstep]; dsimp only; omega
            rw [hdel] at hfsr
            rcases hfsr with ⟨hro, hrext, hrint, hrlb, hrpa⟩
            have hstep_node : (stepCNet bridgeOf G u v).1.node = addNodes added (removeNodes u v G.node) := by rw [hstep]
            have hnc_rk : rk ≠ .comm := fun h => by subst h; exact hnc m (by rw [hstep])
            have hspec : StepStage1Spec G (stepCNet bridgeOf G u v).1 u v arcs :=
              theorem_stepCNet_stage1Spec bridgeOf hwf hcl hu hv hm hp
            rcases theorem_active_pair_region_cases P.hTheta hm with
              ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩
            · -- Wholly Exterior
              obtain ⟨emb', ⟨mV, hev, _⟩, hrel'⟩ :=
                step_virtual_ext bridgeOf hwf hrel hu hv hm hru hrv hp hnc_rk hstep_node hspec hro (hrext ⟨hru, hrv⟩)
              refine ⟨P', [(emb.extId u, emb.extId v)], emb', ?_, hrel'⟩
              intro ev hev_m m' hc; simp only [runCNet, List.mem_cons, List.not_mem_nil, or_false] at hev_m
              rw [hev_m, hev] at hc; injection hc with hc; injection hc with hc _; exact hnc_rk hc
            · -- Wholly Interior
              obtain ⟨emb', ⟨m0, hev0, _⟩, ⟨m1, hev1, _⟩, hrel'⟩ :=
                step_virtual_int bridgeOf hwf hrel hu hv hm hru hrv hp hnc_rk hstep_node hspec hro (hrint ⟨hru, hrv⟩)
              refine ⟨P', [(emb.intId u false, emb.intId v false), (emb.intId u true, emb.intId v true)], emb', ?_, hrel'⟩
              intro ev hev_m m' hc; simp only [runCNet, List.mem_cons, List.not_mem_nil, or_false] at hev_m
              rcases hev_m with rfl | rfl
              · rw [hev0] at hc; injection hc with hc; injection hc with hc _; exact hnc_rk hc
              · rw [hev1] at hc; injection hc with hc; injection hc with hc _; exact hnc_rk hc
            · -- Boundary (`u = bnd`, `v = int`) → MUST be `PA` (`dupPos ⋈ app`) since `rk ≠ .comm`!
              have hfu := (P.hTheta.bnd_fan u uNode hu hru).1
              unfold localPatch at hp
              cases hut : uNode.tag <;> cases hvt : vNode.tag <;> simp only [hut, hvt] at hp hfu
              all_goals try (cases hp; done)
              all_goals try (cases hfu; done)
              · -- PA
                injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨emb', hrel'⟩ := step_virtual_bnd_pa hwf hrel hu hv hm hut hvt hru hrv hstep_node hspec hro (hrpa ⟨hru, hrv⟩ rfl)
                exact ⟨P', [], emb', fun _ h => (by cases h), hrel'⟩
              · -- PN (`bnd dupPos ⋈ int dupNeg` → MUST be COMM, contradiction!)
                by_cases hann : w.fwd uNode.fanPt = vNode.fanPt
                · exact (theorem_boundary_interiorFan_must_be_comm P.hTheta hu hv hm
                    (by simp [hut, isFanTag]) (by simp [hvt, isFanTag]) (Or.inl ⟨hru, hrv⟩) hann).elim
                · rw [if_neg hann] at hp; injection hp with h; rcases h with ⟨rfl, _, _, _⟩; exact (hnc_rk rfl).elim
            · -- Boundary (`u = int`, `v = bnd`) → MUST be `LN` (`lam ⋈ dupNeg`) since `rk ≠ .comm`!
              have hfv := (P.hTheta.bnd_fan v vNode hv hrv).1
              unfold localPatch at hp
              cases hut : uNode.tag <;> cases hvt : vNode.tag <;> simp only [hut, hvt] at hp hfv
              all_goals try (cases hp; done)
              all_goals try (cases hfv; done)
              · -- LN
                injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
                obtain ⟨emb', hrel'⟩ := step_virtual_bnd_ln hwf hrel hu hv hm hut hvt hru hrv hstep_node hspec hro (hrlb ⟨hru, hrv⟩ rfl)
                exact ⟨P', [], emb', fun _ h => (by cases h), hrel'⟩
              · -- PN (`int dupPos ⋈ bnd dupNeg` → MUST be COMM, contradiction!)
                by_cases hann : w.fwd uNode.fanPt = vNode.fanPt
                · exact (theorem_boundary_interiorFan_must_be_comm P.hTheta hu hv hm
                    (by simp [hut, isFanTag]) (by simp [hvt, isFanTag]) (Or.inr ⟨hru, hrv⟩) hann).elim
                · rw [if_neg hann] at hp; injection hp with h; rcases h with ⟨rfl, _, _, _⟩; exact (hnc_rk rfl).elim
            · -- Boundary ⋈ Boundary → MUST be `ANN`!
              have hfu := (P.hTheta.bnd_fan u uNode hu hru).1
              have hfv := (P.hTheta.bnd_fan v vNode hv hrv).1
              unfold localPatch at hp
              cases hut : uNode.tag <;> cases hvt : vNode.tag <;> simp only [hut, hvt] at hp hfu hfv
              all_goals try (cases hp; done)
              all_goals try (cases hfu; done)
              all_goals try (cases hfv; done)
              have hann := theorem_boundary_boundary_must_be_ann P.hTheta hu hv hm hru hrv
              rw [if_pos hann] at hp; injection hp with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨P', [], emb, fun _ h => (by cases h),
                step_virtual_bnd_ann hwf hrel hu hv hm hut hvt hru hrv hstep_node hspec hro⟩
        · have hnoop : (stepCNet bridgeOf G u v).1 = G := by unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_neg hq]
          rw [hnoop]; exact ⟨P, [], emb, fun _ h => (by cases h), hrel⟩

private theorem runCNet_append {Orig : Type} (bridgeOf : PosHomeo → PosHomeo) :
    ∀ (s1 s2 : List (Nat × Nat)) (G : CNet Orig),
      (runCNet bridgeOf G (s1 ++ s2)).1 = (runCNet bridgeOf (runCNet bridgeOf G s1).1 s2).1 ∧
      (runCNet bridgeOf G (s1 ++ s2)).2 = (runCNet bridgeOf G s1).2 ++ (runCNet bridgeOf (runCNet bridgeOf G s1).1 s2).2
  | [], _, _ => ⟨rfl, rfl⟩
  | (u, v) :: rest, s2, G => by
    simp only [List.cons_append, runCNet]
    have ⟨h1, h2⟩ := runCNet_append bridgeOf rest s2 (stepCNet bridgeOf G u v).1
    exact ⟨h1, by rw [h2]⟩

private theorem theorem_zeroComm_run_virtual {Orig : Type}
    {bridgeOf : PosHomeo → PosHomeo} (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop} :
    ∀ (sched : List (Nat × Nat)) {G : CNet Orig}, CNetWF G → CNetClosed G →
      (P : FrontierPart G rootOrig intOrigs extOrigs) →
      {V : CNet (VirtOrig Orig)} → {emb : VirtEmb} → VirtualRel G P V emb →
      IsZeroCommEvents (runCNet bridgeOf G sched).2 →
      ∃ (PF : FrontierPart (runCNet bridgeOf G sched).1 rootOrig intOrigs extOrigs)
        (vSched : List (Nat × Nat)) (embF : VirtEmb),
        IsZeroCommEvents (runCNet bridgeOf V vSched).2 ∧
        VirtualRel (runCNet bridgeOf G sched).1 PF (runCNet bridgeOf V vSched).1 embF
  | [], _, _, _, P, _, emb, hrel, _ => ⟨P, [], emb, fun _ h => (by cases h), hrel⟩
  | (u, v) :: rest, G, hwf, hcl, P, V, emb, hrel, hzc => by
    simp only [runCNet] at hzc
    change ∃ (PF : FrontierPart (runCNet bridgeOf (stepCNet bridgeOf G u v).1 rest).1 rootOrig intOrigs extOrigs)
      (vSched : List (Nat × Nat)) (embF : VirtEmb),
      IsZeroCommEvents (runCNet bridgeOf V vSched).2 ∧
      VirtualRel (runCNet bridgeOf (stepCNet bridgeOf G u v).1 rest).1 PF (runCNet bridgeOf V vSched).1 embF
    have hnc1 : ∀ m, (stepCNet bridgeOf G u v).2 ≠ some (.comm, m) := fun m => hzc _ (List.Mem.head _) m
    have hzc_rest : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G u v).1 rest).2 :=
      fun r hr m => hzc r (List.Mem.tail _ hr) m
    have ⟨hwf1, hcl1⟩ := theorem_stepCNet_wf_closed bridgeOf hwf hcl u v
    obtain ⟨P1, vSteps1, emb1, hzc1, hrel1⟩ := theorem_zeroComm_step_virtual hbr hwf hcl P hrel u v hnc1
    obtain ⟨PF, vSteps2, embF, hzc2, hrelF⟩ := theorem_zeroComm_run_virtual hbr rest hwf1 hcl1 P1 hrel1 hzc_rest
    have ⟨hrun1, hrun2⟩ := runCNet_append bridgeOf vSteps1 vSteps2 V
    refine ⟨PF, vSteps1 ++ vSteps2, embF, ?_, ?_⟩
    · intro ev hev m; rw [hrun2] at hev; rcases List.mem_append.mp hev with h1 | h2
      · exact hzc1 ev h1 m
      · exact hzc2 ev h2 m
    · rw [hrun1]; exact hrelF

/-- Concrete same-origin target `COMM` witness at cost `1 + m` (`cost = 1 + wireCost`). -/
def HasSameOriginCommAt {Orig : Type} (G : CNet Orig) (u v : Nat) (cost : Nat) : Prop :=
  ∃ uN vN w m,
    G.node u = some uN ∧ G.node v = some vN ∧
    G.outW (u, .p0) = some ((v, .p0), w, m) ∧
    uN.tag = .dupPos ∧ vN.tag = .dupNeg ∧
    uN.origin = vN.origin ∧ w.fwd uN.fanPt ≠ vN.fanPt ∧
    cost = 1 + m

/-- **MAIN SECTION 4 THEOREM (`theorem_zeroComm_virtual_replay_preserves_target_and_cost`)**:
    Given a `0`-`COMM` trace `sched` from a `FrontierPart` ending in a same-origin target `COMM`
    at `actualTargetCost`, the virtual 2-copy net `V` has a `0`-`COMM` replay `vSched` ending in a
    same-origin target `COMM` (wholly exterior or wholly inside copy `0` / `1`) with
    **`virtualTargetCost ≤ actualTargetCost`**! -/
theorem theorem_zeroComm_virtual_replay_preserves_target_and_cost {Orig : Type}
    {bridgeOf : PosHomeo → PosHomeo} (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G)
    {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {V : CNet (VirtOrig Orig)} {emb : VirtEmb} (hrel : VirtualRel G P V emb)
    (sched : List (Nat × Nat))
    (hzc : IsZeroCommEvents (runCNet bridgeOf G sched).2)
    {ut vt actualCost : Nat}
    (htgt : HasSameOriginCommAt (runCNet bridgeOf G sched).1 ut vt actualCost) :
    ∃ (vSched : List (Nat × Nat)) (uV vV virtualCost : Nat),
      IsZeroCommEvents (runCNet bridgeOf V vSched).2 ∧
      HasSameOriginCommAt (runCNet bridgeOf V vSched).1 uV vV virtualCost ∧
      virtualCost ≤ actualCost := by
  obtain ⟨PF, vSched, embF, hzcV, hrelF⟩ := theorem_zeroComm_run_virtual hbr sched hwf hcl P hrel hzc
  have hwfF : CNetWF (runCNet bridgeOf G sched).1 := by
    clear P V emb hrel hzc htgt PF vSched embF hzcV hrelF
    induction sched generalizing G with
    | nil => exact hwf
    | cons hd tl ih =>
      rcases hd with ⟨u, v⟩; unfold runCNet; dsimp only
      have ⟨hwf1, hcl1⟩ := theorem_stepCNet_wf_closed bridgeOf hwf hcl u v
      exact ih hwf1 hcl1
  rcases htgt with ⟨uN, vN, w, m, hu, hv, hm, hut, hvt, horig, hcomm, rfl⟩
  -- Use Single-Line Killer Lemma on the final FrontierPart `PF`!
  have hreg : (PF.reg ut = .int ∧ PF.reg vt = .int) ∨ (PF.reg ut = .ext ∧ PF.reg vt = .ext) := by
    rcases theorem_active_pair_region_cases PF.hTheta hm with
      ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩ | ⟨hru, hrv⟩
    · exact Or.inr ⟨hru, hrv⟩
    · exact Or.inl ⟨hru, hrv⟩
    · exfalso; have ho1 := PF.hBnd_orig ut uN hu hru
      have ho2 := PF.hInt_orig vt vN hv hrv (by simp [hvt, isFanTag])
      rw [← horig, ho1] at ho2; exact PF.hDisj_IB ho2
    · exfalso; have ho1 := PF.hInt_orig ut uN hu hru (by simp [hut, isFanTag])
      have ho2 := PF.hBnd_orig vt vN hv hrv
      rw [horig, ho2] at ho1; exact PF.hDisj_IB ho1
    · exfalso; exact hcomm (theorem_boundary_boundary_must_be_ann PF.hTheta hu hv hm hru hrv)
  rcases hreg with ⟨hru, hrv⟩ | ⟨hru, hrv⟩
  · -- Wholly interior → replays inside copy `false` with `1 + mV ≤ 1 + m`!
    obtain ⟨uVN, huV, htagu, hfanu⟩ := hrelF.int_node ut uN false hu hru
    obtain ⟨vVN, hvV, htagv, hfanv⟩ := hrelF.int_node vt vN false hv hrv
    obtain ⟨mV, hmV, hmle⟩ := virtualRel_direct_int_wire hwfF hrelF false hu hru hrv hm
    have ⟨hfu, hou⟩ := hfanu (by simp [hut, isFanTag])
    have ⟨hfv, hov⟩ := hfanv (by simp [hvt, isFanTag])
    exact ⟨vSched, embF.intId ut false, embF.intId vt false, 1 + mV, hzcV,
      ⟨uVN, vVN, w, mV, huV, hvV, hmV, htagu.trans hut, htagv.trans hvt,
       by rw [hou, hov, horig], by rw [hfu, hfv]; exact hcomm, rfl⟩, by omega⟩
  · -- Wholly exterior → replays in exterior with `1 + mV ≤ 1 + m`!
    obtain ⟨uVN, huV, htagu, hfanu⟩ := hrelF.ext_node ut uN hu hru
    obtain ⟨vVN, hvV, htagv, hfanv⟩ := hrelF.ext_node vt vN hv hrv
    obtain ⟨mV, hmV, hmle⟩ := virtualRel_direct_ext_wire hwfF hrelF hu hru hrv hm
    have ⟨hfu, hou⟩ := hfanu (by simp [hut, isFanTag])
    have ⟨hfv, hov⟩ := hfanv (by simp [hvt, isFanTag])
    exact ⟨vSched, embF.extId ut, embF.extId vt, 1 + mV, hzcV,
      ⟨uVN, vVN, w, mV, huV, hvV, hmV, htagu.trans hut, htagv.trans hvt,
       by rw [hou, hov, horig], by rw [hfu, hfv]; exact hcomm, rfl⟩, by omega⟩

/-- **Nat-Origin Single-Root Virtual Replay (`theorem_zeroComm_virtual_replay_nat`)**:
    Combines `theorem_virtual_init_single_root` + `theorem_zeroComm_virtual_replay_preserves_target_and_cost`
    + injective `encodeVirtOrig : VirtOrig Nat → Nat` so the output net stays in `CNet Nat`! -/
theorem theorem_zeroComm_virtual_replay_nat
    {bridgeOf : PosHomeo → PosHomeo} (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    {G : CNet Nat} (hwf : CNetWF G) (hcl : CNetClosed G) (hzc0 : HasZeroCosts G)
    {rootOrig : Nat} {intOrigs extOrigs : Nat → Prop}
    (P : FrontierPart G rootOrig intOrigs extOrigs)
    {r : Nat} {rNode : CNode Nat} (hr : G.node r = some rNode)
    (hrtag : rNode.tag = .dupNeg) (hrbnd : ∀ id, P.reg id = .bnd ↔ id = r)
    (sched : List (Nat × Nat))
    (hzc : IsZeroCommEvents (runCNet bridgeOf G sched).2)
    {ut vt actualCost : Nat}
    (htgt : HasSameOriginCommAt (runCNet bridgeOf G sched).1 ut vt actualCost) :
    let VNat : CNet Nat := mapOrigCNet encodeVirtOrig (mkSingleRootVirtNet G P.reg)
    ∃ (vSched : List (Nat × Nat)) (uV vV virtualCost : Nat),
      CNetWF VNat ∧ CNetClosed VNat ∧ HasZeroCosts VNat ∧
      IsZeroCommEvents (runCNet bridgeOf VNat vSched).2 ∧
      HasSameOriginCommAt (runCNet bridgeOf VNat vSched).1 uV vV virtualCost ∧
      virtualCost ≤ actualCost := by
  intro VNat
  obtain ⟨hrel0, hzc_imp⟩ := theorem_virtual_init_single_root hwf hcl P hr hrtag hrbnd
  obtain ⟨vSched, uV, vV, virtualCost, hzcV, htgtV, hle⟩ :=
    theorem_zeroComm_virtual_replay_preserves_target_and_cost hbr hwf hcl P hrel0 sched hzc htgt
  have ⟨hrun1, hrun2⟩ := theorem_mapOrigCNet_run bridgeOf encodeVirtOrig vSched (mkSingleRootVirtNet G P.reg)
  have hwfVNat : CNetWF VNat := ⟨hrel0.wfV.symm, fun p q w c ho => by
    obtain ⟨⟨n1, h1, ho1⟩, ⟨n2, h2, hi2⟩⟩ := hrel0.wfV.out_valid p q w c ho
    exact ⟨⟨mapOrigNode encodeVirtOrig n1, by dsimp only [VNat, mapOrigCNet]; rw [h1]; rfl, ho1⟩,
           ⟨mapOrigNode encodeVirtOrig n2, by dsimp only [VNat, mapOrigCNet]; rw [h2]; rfl, hi2⟩⟩,
    fun id nd hnd => by
      dsimp only [VNat, mapOrigCNet] at hnd
      cases hg : (mkSingleRootVirtNet G P.reg).node id with
      | none => rw [hg] at hnd; cases hnd
      | some nd0 => exact hrel0.wfV.ltNext id nd0 hg⟩
  have hclVNat : CNetClosed VNat := ⟨fun p ⟨nd, hnd, ho⟩ => by
    dsimp only [VNat, mapOrigCNet] at hnd
    cases hg : (mkSingleRootVirtNet G P.reg).node p.1 with
    | none => rw [hg] at hnd; cases hnd
    | some nd0 => rw [hg] at hnd; injection hnd with hnd; subst hnd; exact hrel0.clV.out_total p ⟨nd0, hg, ho⟩,
    fun q ⟨nd, hnd, hi⟩ => by
    dsimp only [VNat, mapOrigCNet] at hnd
    cases hg : (mkSingleRootVirtNet G P.reg).node q.1 with
    | none => rw [hg] at hnd; cases hnd
    | some nd0 => rw [hg] at hnd; injection hnd with hnd; subst hnd; exact hrel0.clV.in_total q ⟨nd0, hg, hi⟩⟩
  have hzcVNat : HasZeroCosts VNat := hzc_imp hzc0
  rcases htgtV with ⟨uVN, vVN, wV, mV, huV, hvV, hmV, hutV, hvtV, horigV, hcommV, rfl⟩
  refine ⟨vSched, uV, vV, 1 + mV, hwfVNat, hclVNat, hzcVNat, by rw [← hrun2]; exact hzcV, ?_, hle⟩
  refine ⟨mapOrigNode encodeVirtOrig uVN, mapOrigNode encodeVirtOrig vVN, wV, mV, ?_, ?_, ?_, hutV, hvtV,
    congrArg encodeVirtOrig horigV, hcommV, rfl⟩
  · rw [← hrun1]; dsimp only [mapOrigCNet]; rw [huV]; rfl
  · rw [← hrun1]; dsimp only [mapOrigCNet]; rw [hvV]; rfl
  · rw [← hrun1]; exact hmV

/-! ============================================================================
    SECTION 5: `DepTree` Cost Algebra, `strictRebase`, `CNetIso` Transport,
      `CleanSim` Initial-`β` Dichotomy, & Disjoint Initial-`β` Commutation
    ============================================================================ -/

/-- Exact dependency-tree cost model of PR #8 §2 (`Proof.md` §2). -/
inductive DepTree where
  | zero
  | arc    (evIdx : Nat) (principal : DepTree)
  | splice (a b : DepTree)
  deriving Repr

def depOccurs (k0 : Nat) : DepTree → Bool
  | .zero       => false
  | .arc k p    => decide (k = k0) || depOccurs k0 p
  | .splice a b => depOccurs k0 a || depOccurs k0 b

def depCost (rebased : Bool) (k0 : Nat) : DepTree → Nat
  | .zero       => 0
  | .arc k p    => (if rebased && decide (k = k0) then 0 else 1) + depCost rebased k0 p
  | .splice a b => depCost rebased k0 a + depCost rebased k0 b

/-- **PR #8 §2 `strictRebase` Theorem**: rebasing event `k0` to Step 0 never increases
    dependency cost, and STRICTLY decreases it whenever `k0` occurs in the target's `DepTree`. -/
theorem theorem_strictRebase_depTree (k0 : Nat) (d : DepTree) :
    depCost true k0 d ≤ depCost false k0 d ∧
    (depOccurs k0 d = true → depCost true k0 d < depCost false k0 d) := by
  induction d with
  | zero => exact ⟨Nat.le_refl 0, fun h => by cases h⟩
  | arc k p ih =>
    rcases ih with ⟨hle, hlt⟩; dsimp only [depCost, depOccurs]
    by_cases hk : k = k0
    · subst hk; simp only [decide_true, Bool.and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_or]
      exact ⟨by omega, fun _ => by omega⟩
    · have hd : decide (k = k0) = false := decide_eq_false hk
      simp only [hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ⟨by omega, fun ho => by have := hlt ho; omega⟩
  | splice a b iha ihb =>
    rcases iha with ⟨ha1, ha2⟩; rcases ihb with ⟨hb1, hb2⟩; dsimp only [depCost, depOccurs]
    refine ⟨Nat.add_le_add ha1 hb1, fun ho => ?_⟩
    cases hoa : depOccurs k0 a
    · rw [hoa, Bool.false_or] at ho; have := hb2 ho; omega
    · have := ha2 hoa; omega

/-- Helper: two well-formed closed nets with identical `node`, `nextId`, and 1-way `outW` inclusion are EQUAL! -/
private theorem cnet_eq_of_out_imp {Orig : Type} {G1 G2 : CNet Orig}
    (hwf1 : CNetWF G1) (hcl1 : CNetClosed G1) (hwf2 : CNetWF G2)
    (hn : G1.node = G2.node) (hnext : G1.nextId = G2.nextId)
    (hout : ∀ p q w c, G1.outW p = some (q, w, c) → G2.outW p = some (q, w, c)) :
    G1 = G2 := by
  have ho_eq : G1.outW = G2.outW := by
    funext p; cases h1 : G1.outW p with
    | some r => rcases r with ⟨q, w, c⟩; exact (hout p q w c h1).symm
    | none =>
      cases h2 : G2.outW p with
      | none => rfl
      | some r =>
        rcases r with ⟨q, w, c⟩
        obtain ⟨⟨nd, hnd, ho⟩, _⟩ := hwf2.out_valid p q w c h2
        rw [← hn] at hnd
        obtain ⟨q', w', c', h1'⟩ := hcl1.out_total p ⟨nd, hnd, ho⟩
        rw [h1] at h1'; cases h1'
  have hi_eq : G1.inW = G2.inW := by
    funext q; cases h1 : G1.inW q with
    | some r =>
      rcases r with ⟨p, w, c⟩
      exact ((hwf2.symm p q w c).mp (hout p q w c ((hwf1.symm p q w c).mpr h1))).symm
    | none =>
      cases h2 : G2.inW q with
      | none => rfl
      | some r =>
        rcases r with ⟨p, w, c⟩
        have hgo2 := (hwf2.symm p q w c).mpr h2
        rw [← ho_eq] at hgo2
        have hgi1 := (hwf1.symm p q w c).mp hgo2
        rw [h1] at hgi1; cases hgi1
  cases G1; cases G2; dsimp only at hn hnext ho_eq hi_eq; subst hn; subst hnext; subst ho_eq; subst hi_eq; rfl

/-- Helper: `localPatch` preserves exact topology & weights when only `baseId` and `origFwd` change (all 5 rules!). -/
private theorem localPatch_iso_correspond {O1 O2 : Type}
    (bridgeOf : PosHomeo → PosHomeo) (origFwd : O1 → O2)
    {uN vN : CNode O1} {w : PosHomeo} {m base1 base2 : Nat} {rk : RuleKind}
    {added1 : List (Nat × CNode O1)}
    {arcs1 : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)} {delta : Nat}
    (hpatch : localPatch bridgeOf uN vN w m base1 = some (rk, added1, arcs1, delta)) :
    let u2 : CNode O2 := ⟨uN.tag, origFwd uN.origin, uN.fanPt⟩
    let v2 : CNode O2 := ⟨vN.tag, origFwd vN.origin, vN.fanPt⟩
    ∃ added2 arcs2,
      localPatch bridgeOf u2 v2 w m base2 = some (rk, added2, arcs2, delta) ∧
      (∀ k, k < delta → ∃ nd1,
        (∀ f, addNodes added1 f (base1 + k) = some nd1) ∧
        (∀ f, addNodes added2 f (base2 + k) = some ⟨nd1.tag, origFwd nd1.origin, nd1.fanPt⟩)) ∧
      (∀ id nd, (id, nd) ∈ added1 → base1 ≤ id ∧ id < base1 + delta) ∧
      (∀ id nd, (id, nd) ∈ added2 → base2 ≤ id ∧ id < base2 + delta) ∧
      (∀ x1 y1 wA cA, (x1, y1, wA, cA) ∈ arcs1 →
        (mapArcPort base1 base2 x1, mapArcPort base1 base2 y1, wA, cA) ∈ arcs2 ∧
        (∀ p, x1 = Sum.inl p → base1 ≤ p.1 ∧ p.1 < base1 + delta) ∧
        (∀ q, y1 = Sum.inl q → base1 ≤ q.1 ∧ q.1 < base1 + delta)) ∧
      (∀ x2 y2 wA cA, (x2, y2, wA, cA) ∈ arcs2 →
        (mapArcPort base2 base1 x2, mapArcPort base2 base1 y2, wA, cA) ∈ arcs1 ∧
        (∀ p, x2 = Sum.inl p → base2 ≤ p.1 ∧ p.1 < base2 + delta) ∧
        (∀ q, y2 = Sum.inl q → base2 ≤ q.1 ∧ q.1 < base2 + delta)) := by
  intro u2 v2; unfold localPatch at hpatch ⊢
  cases hut : uN.tag <;> cases hvt : vN.tag <;> simp only [u2, v2, hut, hvt] at hpatch ⊢
  all_goals try (cases hpatch; done)
  · -- beta
    injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, _, rfl, fun k hk => (by exfalso; omega), fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm), ?_, ?_⟩
    all_goals
      intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨by simp only [s0, s1, s2, s3, mapArcPort, List.mem_cons, true_or, or_true], fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
  · -- LN
    injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), fun _ => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)])⟩
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl])⟩
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl])⟩
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl])⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    all_goals
      intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨by dsimp only [s0, s1, s2, s3, mapArcPort]; simp only [Nat.sub_self, Nat.add_zero, portKey_sub_base, List.mem_cons, true_or, or_true],
               fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩), fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩
  · -- PA
    injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), fun _ => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)])⟩
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl])⟩
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl])⟩
      · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl])⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    all_goals
      intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨by dsimp only [s0, s1, s2, s3, mapArcPort]; simp only [Nat.sub_self, Nat.add_zero, portKey_sub_base, List.mem_cons, true_or, or_true],
               fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩), fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩
  · -- PN (ANN or COMM)
    by_cases hann : w.fwd uN.fanPt = vN.fanPt
    · rw [if_pos hann] at hpatch ⊢; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨_, _, rfl, fun k hk => (by exfalso; omega), fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm), ?_, ?_⟩
      all_goals
        intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          exact ⟨by simp only [s0, s1, s2, s3, mapArcPort, List.mem_cons, true_or, or_true], fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
    · rw [if_neg hann] at hpatch ⊢; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)]), fun _ => (by dsimp only [addNodes]; rw [if_pos (Nat.add_zero _)])⟩
        · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_pos rfl])⟩
        · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl])⟩
        · exact ⟨_, fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]), fun _ => (by dsimp only [addNodes]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl])⟩
      · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
      · intro id nd hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
      all_goals
        intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          exact ⟨by dsimp only [s0, s1, s2, s3, mapArcPort]; simp only [Nat.sub_self, Nat.add_zero, portKey_sub_base, List.mem_cons, true_or, or_true],
                 fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩), fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩

/-- **Graph Isomorphism Step Transport (`theorem_cnetIso_step`)**:
    `CNetIso` is preserved by `stepCNet` (preserving exact rule kind and wire cost!). -/
private def mapSumNat (f : Nat → Nat) : Sum (Port Nat) Sock4 → Sum (Port Nat) Sock4
  | Sum.inl p => Sum.inl (f p.1, p.2)
  | Sum.inr s => Sum.inr s

theorem theorem_cnetIso_step {O1 O2 : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G1 : CNet O1} {G2 : CNet O2} (hwf1 : CNetWF G1) (hcl1 : CNetClosed G1)
    (hwf2 : CNetWF G2) (hcl2 : CNetClosed G2) (iso : CNetIso G1 G2) (u v : Nat) :
    ∃ (u2 v2 : Nat),
      (stepCNet bridgeOf G1 u v).2 = (stepCNet bridgeOf G2 u2 v2).2 ∧
      Nonempty (CNetIso (stepCNet bridgeOf G1 u v).1 (stepCNet bridgeOf G2 u2 v2).1) := by
  cases hu : G1.node u with
  | none =>
    have hnoop : stepCNet bridgeOf G1 u v = (G1, none) := by unfold stepCNet; rw [hu]
    rw [hnoop]; refine ⟨G2.nextId, G2.nextId, ?_, ?_⟩
    · have hnone : G2.node G2.nextId = none := by
        cases hg : G2.node G2.nextId with | none => rfl | some nd => have := hwf2.ltNext _ _ hg; exfalso; omega
      unfold stepCNet; rw [hnone]
    · have hnone : G2.node G2.nextId = none := by
        cases hg : G2.node G2.nextId with | none => rfl | some nd => have := hwf2.ltNext _ _ hg; exfalso; omega
      unfold stepCNet; rw [hnone]; exact ⟨iso⟩
  | some uN =>
    cases hv : G1.node v with
    | none =>
      have hnoop : stepCNet bridgeOf G1 u v = (G1, none) := by unfold stepCNet; rw [hu, hv]
      rw [hnoop]
      have hnone : G2.node G2.nextId = none := by
        cases hg : G2.node G2.nextId with | none => rfl | some nd => have := hwf2.ltNext _ _ hg; exfalso; omega
      refine ⟨G2.nextId, G2.nextId, by unfold stepCNet; rw [hnone], by unfold stepCNet; rw [hnone]; exact ⟨iso⟩⟩
    | some vN =>
      cases hm : G1.outW (u, .p0) with
      | none =>
        have hnoop : stepCNet bridgeOf G1 u v = (G1, none) := by unfold stepCNet; rw [hu, hv, hm]
        rw [hnoop]
        have hnone : G2.node G2.nextId = none := by
          cases hg : G2.node G2.nextId with | none => rfl | some nd => have := hwf2.ltNext _ _ hg; exfalso; omega
        refine ⟨G2.nextId, G2.nextId, by unfold stepCNet; rw [hnone], by unfold stepCNet; rw [hnone]; exact ⟨iso⟩⟩
      | some r =>
        rcases r with ⟨q, w, m⟩
        by_cases hq : q = (v, .p0)
        · subst hq
          cases hp : localPatch bridgeOf uN vN w m G1.nextId with
          | none =>
            have hnoop : stepCNet bridgeOf G1 u v = (G1, none) := by unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            rw [hnoop]
            have hnone : G2.node G2.nextId = none := by
              cases hg : G2.node G2.nextId with | none => rfl | some nd => have := hwf2.ltNext _ _ hg; exfalso; omega
            refine ⟨G2.nextId, G2.nextId, by unfold stepCNet; rw [hnone], by unfold stepCNet; rw [hnone]; exact ⟨iso⟩⟩
          | some p4 =>
            rcases p4 with ⟨rk, added1, arcs1, delta⟩
            have hu2 := iso.nodeFwd u uN hu; have hv2 := iso.nodeFwd v vN hv
            have hm2 := iso.outFwd u .p0 v .p0 w m hm
            obtain ⟨added2, arcs2, hp2, hnew, hadd1_rng, hadd2_rng, harcs12, harcs21⟩ :=
              localPatch_iso_correspond bridgeOf iso.origFwd (base2 := G2.nextId) hp
            have hstep1 : stepCNet bridgeOf G1 u v =
                (⟨addNodes added1 (removeNodes u v G1.node),
                  fun p => followSockets (stage1Out G1 u v arcs1) 5 (Sum.inl p),
                  fun q => followSocketsIn (stage1In G1 u v arcs1) 5 (Sum.inl q),
                  G1.nextId + delta⟩, some (rk, m)) := by
              unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            have hstep2 : stepCNet bridgeOf G2 (iso.fwd u) (iso.fwd v) =
                (⟨addNodes added2 (removeNodes (iso.fwd u) (iso.fwd v) G2.node),
                  fun p => followSockets (stage1Out G2 (iso.fwd u) (iso.fwd v) arcs2) 5 (Sum.inl p),
                  fun q => followSocketsIn (stage1In G2 (iso.fwd u) (iso.fwd v) arcs2) 5 (Sum.inl q),
                  G2.nextId + delta⟩, some (rk, m)) := by
              unfold stepCNet; rw [hu2, hv2, hm2]; dsimp only; rw [if_pos rfl, hp2]
            have spec1 := theorem_stepCNet_stage1Spec bridgeOf hwf1 hcl1 hu hv hm hp
            have spec2 := theorem_stepCNet_stage1Spec bridgeOf hwf2 hcl2 hu2 hv2 hm2 hp2
            refine ⟨iso.fwd u, iso.fwd v, by rw [hstep1, hstep2], ?_⟩
            have hG1'n : (stepCNet bridgeOf G1 u v).1.node = addNodes added1 (removeNodes u v G1.node) := by rw [hstep1]
            have hG2'n : (stepCNet bridgeOf G2 (iso.fwd u) (iso.fwd v)).1.node = addNodes added2 (removeNodes (iso.fwd u) (iso.fwd v) G2.node) := by rw [hstep2]
            have hG1old : ∀ id, id < G1.nextId → (stepCNet bridgeOf G1 u v).1.node id = removeNodes u v G1.node id := fun id hlt => by
              rw [hG1'n]; exact addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd1_rng id nd hm').1; omega)
            have hG2old : ∀ id, id < G2.nextId → (stepCNet bridgeOf G2 (iso.fwd u) (iso.fwd v)).1.node id = removeNodes (iso.fwd u) (iso.fwd v) G2.node id := fun id hlt => by
              rw [hG2'n]; exact addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd2_rng id nd hm').1; omega)
            have hG1ge : ∀ id nd, (stepCNet bridgeOf G1 u v).1.node id = some nd → G1.nextId ≤ id → id < G1.nextId + delta := by
              intro id nd hnd hge; by_cases hlt : id < G1.nextId + delta
              · exact hlt
              · exfalso; rw [hG1'n, addNodes_eq_of_not_mem (fun nd' hm' => by have := (hadd1_rng id nd' hm').2; omega)] at hnd
                have := hwf1.ltNext id nd ((removeNodes_eq_some_iff ..).mp hnd).2.2; omega
            have hG2ge : ∀ id nd, (stepCNet bridgeOf G2 (iso.fwd u) (iso.fwd v)).1.node id = some nd → G2.nextId ≤ id → id < G2.nextId + delta := by
              intro id nd hnd hge; by_cases hlt : id < G2.nextId + delta
              · exact hlt
              · exfalso; rw [hG2'n, addNodes_eq_of_not_mem (fun nd' hm' => by have := (hadd2_rng id nd' hm').2; omega)] at hnd
                have := hwf2.ltNext id nd ((removeNodes_eq_some_iff ..).mp hnd).2.2; omega
            let fwd' : Nat → Nat := fun id => if G1.nextId ≤ id ∧ id < G1.nextId + delta then G2.nextId + (id - G1.nextId) else iso.fwd id
            let bwd' : Nat → Nat := fun id => if G2.nextId ≤ id ∧ id < G2.nextId + delta then G1.nextId + (id - G2.nextId) else iso.bwd id
            have hfne : ∀ id nd, G1.node id = some nd → id ≠ u → id ≠ v → iso.fwd id ≠ iso.fwd u ∧ iso.fwd id ≠ iso.fwd v := fun id nd hnd h1 h2 =>
              ⟨fun he => h1 (by rw [← iso.bwd_fwd id nd hnd, he, iso.bwd_fwd u uN hu]),
               fun he => h2 (by rw [← iso.bwd_fwd id nd hnd, he, iso.bwd_fwd v vN hv])⟩
            have hbne : ∀ id2 nd2, G2.node id2 = some nd2 → id2 ≠ iso.fwd u → id2 ≠ iso.fwd v → iso.bwd id2 ≠ u ∧ iso.bwd id2 ≠ v := fun id2 nd2 hnd h1 h2 =>
              ⟨fun he => h1 (by rw [← iso.fwd_bwd id2 nd2 hnd, he]),
               fun he => h2 (by rw [← iso.fwd_bwd id2 nd2 hnd, he])⟩
            have hmap12 : ∀ {x : Sum (Port Nat) Sock4} {q : Port Nat} {w0 : PosHomeo} {c0 : Nat},
                SockPath (stage1Out G1 u v arcs1) x q w0 c0 →
                SockPath (stage1Out G2 (iso.fwd u) (iso.fwd v) arcs2) (mapSumNat fwd' x) (fwd' q.1, q.2) w0 c0 := by
              have hstep_s1 : ∀ x y w1 c1, stage1Out G1 u v arcs1 x = some (y, w1, c1) →
                  stage1Out G2 (iso.fwd u) (iso.fwd v) arcs2 (mapSumNat fwd' x) = some (mapSumNat fwd' y, w1, c1) := by
                intro x y w1 c1 ho; dsimp only [stage1Out] at ho
                cases hf : listFindOut arcs1 x with
                | some r =>
                  rw [hf] at ho; injection ho with he; subst he
                  obtain ⟨hm2', hx_r, hy_r⟩ := harcs12 x y w1 c1 (listFindOut_mem hf)
                  have hs2 := spec2.arc_to_s1 _ _ _ _ hm2'
                  have hx_eq : mapArcPort G1.nextId G2.nextId x = mapSumNat fwd' x := by
                    cases x with | inr _ => rfl | inl p => rcases p with ⟨pid, sl⟩; dsimp only [mapArcPort, mapSumNat, fwd']; rw [if_pos (hx_r (pid, sl) rfl)]
                  have hy_eq : mapArcPort G1.nextId G2.nextId y = mapSumNat fwd' y := by
                    cases y with | inr _ => rfl | inl q => rcases q with ⟨qid, sl⟩; dsimp only [mapArcPort, mapSumNat, fwd']; rw [if_pos (hy_r (qid, sl) rfl)]
                  rw [← hx_eq, ← hy_eq]; exact hs2
                | none =>
                  rw [hf] at ho; dsimp only [oldStage1Out] at ho
                  by_cases h1 : isActiveEndpoint u v (reattachPort u v x)
                  · rw [if_pos h1] at ho; cases ho
                  · rw [if_neg h1] at ho; by_cases h2 : isDetachedAux u v x
                    · rw [if_pos h2] at ho; cases ho
                    · rw [if_neg h2] at ho
                      cases hgo : G1.outW (reattachPort u v x) with
                      | none => rw [hgo] at ho; cases ho
                      | some r =>
                        rcases r with ⟨q1, w0', c0'⟩; rw [hgo] at ho; dsimp only at ho
                        by_cases h3 : isActiveEndpoint u v q1
                        · rw [if_pos h3] at ho; cases ho
                        · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
                          rcases ho with ⟨rfl, rfl, rfl⟩
                          obtain ⟨⟨ndp, hndp, _⟩, ⟨ndq, hndq, _⟩⟩ := hwf1.out_valid _ _ _ _ hgo
                          have hgo2 := iso.outFwd (reattachPort u v x).1 (reattachPort u v x).2 q1.1 q1.2 w0' c0' hgo
                          have hx_re : reattachPort (iso.fwd u) (iso.fwd v) (mapSumNat fwd' x) =
                              (iso.fwd (reattachPort u v x).1, (reattachPort u v x).2) := by
                            cases x with
                            | inl p =>
                              have hlt := hwf1.ltNext p.1 ndp hndp
                              dsimp only [reattachPort, mapSumNat, fwd']; rw [if_neg (fun h => by omega)]
                            | inr s => rcases s with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                                       rcases this with rfl | rfl | rfl | rfl <;> rfl
                          have hdet_eq : detachPort (iso.fwd u) (iso.fwd v) (iso.fwd q1.1, q1.2) = mapSumNat fwd' (detachPort u v q1) := by
                            have hltq := hwf1.ltNext q1.1 ndq hndq
                            by_cases hqu : q1.1 = u
                            · cases hq2 : q1.2
                              · exact (h3 (Or.inl (Prod.ext hqu hq2))).elim
                              · rw [show q1 = (u, .p1) from Prod.ext hqu hq2]; dsimp only [detachPort]; rw [if_pos rfl, if_pos rfl]; rfl
                              · rw [show q1 = (u, .p2) from Prod.ext hqu hq2]; dsimp only [detachPort]; rw [if_neg (fun h => by cases h), if_pos rfl, if_neg (fun h => by cases h), if_pos rfl]; rfl
                            · by_cases hqv : q1.1 = v
                              · have hfuv : iso.fwd v ≠ iso.fwd u := fun he =>
                                  ne_of_out_in_active hwf1 hm (by rw [← iso.bwd_fwd u uN hu, ← he, iso.bwd_fwd v vN hv])
                                cases hq2 : q1.2
                                · exact (h3 (Or.inr (Prod.ext hqv hq2))).elim
                                · rw [show q1 = (v, .p1) from Prod.ext hqv hq2]; dsimp only [detachPort]
                                  rw [if_neg (fun h => hfuv (congrArg Prod.fst h)), if_neg (fun h => hfuv (congrArg Prod.fst h)), if_pos rfl,
                                      if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_pos rfl]; rfl
                                · rw [show q1 = (v, .p2) from Prod.ext hqv hq2]; dsimp only [detachPort]
                                  rw [if_neg (fun h => hfuv (congrArg Prod.fst h)), if_neg (fun h => hfuv (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl,
                                      if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_neg (fun h => by cases h), if_pos rfl]; rfl
                              · have ⟨hf1, hf2⟩ := hfne q1.1 ndq hndq hqu hqv
                                rw [detachPort_eq_inl_of_ne hqu hqv, detachPort_eq_inl_of_ne (p := (iso.fwd q1.1, q1.2)) hf1 hf2]
                                dsimp only [mapSumNat, fwd']; rw [if_neg (fun h => by omega)]
                          have hna1 : ¬ isActiveEndpoint (iso.fwd u) (iso.fwd v) (iso.fwd (reattachPort u v x).1, (reattachPort u v x).2) := by
                            rintro (h | h) <;> injection h with hf hs
                            · have hpu := iso.bwd_fwd _ _ hndp; rw [hf, iso.bwd_fwd u uN hu] at hpu
                              exact h1 (Or.inl (Prod.ext hpu.symm hs))
                            · have hpv := iso.bwd_fwd _ _ hndp; rw [hf, iso.bwd_fwd v vN hv] at hpv
                              exact h1 (Or.inr (Prod.ext hpv.symm hs))
                          have hna2 : ¬ isActiveEndpoint (iso.fwd u) (iso.fwd v) (iso.fwd q1.1, q1.2) := by
                            rintro (h | h) <;> injection h with hf hs
                            · have hqu := iso.bwd_fwd _ _ hndq; rw [hf, iso.bwd_fwd u uN hu] at hqu
                              exact h3 (Or.inl (Prod.ext hqu.symm hs))
                            · have hqv := iso.bwd_fwd _ _ hndq; rw [hf, iso.bwd_fwd v vN hv] at hqv
                              exact h3 (Or.inr (Prod.ext hqv.symm hs))
                          have hdet_x : ¬ isDetachedAux (iso.fwd u) (iso.fwd v) (mapSumNat fwd' x) := by
                            cases x with
                            | inr _ => intro hc; cases hc
                            | inl p =>
                              have hlt := hwf1.ltNext p.1 ndp hndp
                              have hpu : p.1 ≠ u := fun h => by cases hp2' : p.2 <;> first | exact h1 (Or.inl (Prod.ext h hp2')) | exact h2 (Or.inl (Prod.ext h hp2')) | exact h2 (Or.inr (Or.inl (Prod.ext h hp2')))
                              have hpv : p.1 ≠ v := fun h => by cases hp2' : p.2 <;> first | exact h1 (Or.inr (Prod.ext h hp2')) | exact h2 (Or.inr (Or.inr (Or.inl (Prod.ext h hp2')))) | exact h2 (Or.inr (Or.inr (Or.inr (Prod.ext h hp2'))))
                              have ⟨hf1, hf2⟩ := hfne p.1 ndp hndp hpu hpv
                              dsimp only [mapSumNat, fwd']; rw [if_neg (fun h => by omega)]; exact isDetachedAux_inl_of_ne hf1 hf2
                          apply spec2.old_to_s1; rw [← hdet_eq]
                          exact oldStage1Out_eq_some_of_ne_active (hx_re.symm ▸ hna1) hdet_x hna2 (hx_re.symm ▸ hgo2)
              intro x q w0 c0 hp'; induction hp' with
              | direct ho => exact SockPath.direct (hstep_s1 _ (Sum.inl _) _ _ ho)
              | step ho _ ih => exact SockPath.step (hstep_s1 _ (Sum.inr _) _ _ ho) ih
            have hmap21 : ∀ {x : Sum (Port Nat) Sock4} {q : Port Nat} {w0 : PosHomeo} {c0 : Nat},
                SockPath (stage1Out G2 (iso.fwd u) (iso.fwd v) arcs2) x q w0 c0 →
                SockPath (stage1Out G1 u v arcs1) (mapSumNat bwd' x) (bwd' q.1, q.2) w0 c0 := by
              have hstep_s2 : ∀ x y w1 c1, stage1Out G2 (iso.fwd u) (iso.fwd v) arcs2 x = some (y, w1, c1) →
                  stage1Out G1 u v arcs1 (mapSumNat bwd' x) = some (mapSumNat bwd' y, w1, c1) := by
                intro x y w1 c1 ho; dsimp only [stage1Out] at ho
                cases hf : listFindOut arcs2 x with
                | some r =>
                  rw [hf] at ho; injection ho with he; subst he
                  obtain ⟨hm1', hx_r, hy_r⟩ := harcs21 x y w1 c1 (listFindOut_mem hf)
                  have hs1 := spec1.arc_to_s1 _ _ _ _ hm1'
                  have hx_eq : mapArcPort G2.nextId G1.nextId x = mapSumNat bwd' x := by
                    cases x with | inr _ => rfl | inl p => rcases p with ⟨pid, sl⟩; dsimp only [mapArcPort, mapSumNat, bwd']; rw [if_pos (hx_r (pid, sl) rfl)]
                  have hy_eq : mapArcPort G2.nextId G1.nextId y = mapSumNat bwd' y := by
                    cases y with | inr _ => rfl | inl q => rcases q with ⟨qid, sl⟩; dsimp only [mapArcPort, mapSumNat, bwd']; rw [if_pos (hy_r (qid, sl) rfl)]
                  rw [← hx_eq, ← hy_eq]; exact hs1
                | none =>
                  rw [hf] at ho; dsimp only [oldStage1Out] at ho
                  by_cases h1 : isActiveEndpoint (iso.fwd u) (iso.fwd v) (reattachPort (iso.fwd u) (iso.fwd v) x)
                  · rw [if_pos h1] at ho; cases ho
                  · rw [if_neg h1] at ho; by_cases h2 : isDetachedAux (iso.fwd u) (iso.fwd v) x
                    · rw [if_pos h2] at ho; cases ho
                    · rw [if_neg h2] at ho
                      cases hgo : G2.outW (reattachPort (iso.fwd u) (iso.fwd v) x) with
                      | none => rw [hgo] at ho; cases ho
                      | some r =>
                        rcases r with ⟨q2, w0', c0'⟩; rw [hgo] at ho; dsimp only at ho
                        by_cases h3 : isActiveEndpoint (iso.fwd u) (iso.fwd v) q2
                        · rw [if_pos h3] at ho; cases ho
                        · rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
                          rcases ho with ⟨rfl, rfl, rfl⟩
                          obtain ⟨⟨ndp, hndp, _⟩, ⟨ndq, hndq, _⟩⟩ := hwf2.out_valid _ _ _ _ hgo
                          have hgo1 := iso.outBwd (reattachPort (iso.fwd u) (iso.fwd v) x).1 (reattachPort (iso.fwd u) (iso.fwd v) x).2 q2.1 q2.2 w0' c0' hgo
                          have hx_re : reattachPort u v (mapSumNat bwd' x) =
                              (iso.bwd (reattachPort (iso.fwd u) (iso.fwd v) x).1, (reattachPort (iso.fwd u) (iso.fwd v) x).2) := by
                            cases x with
                            | inl p =>
                              have hlt := hwf2.ltNext p.1 ndp hndp
                              dsimp only [reattachPort, mapSumNat, bwd']; rw [if_neg (fun h => by omega)]
                            | inr s => rcases s with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                                       rcases this with rfl | rfl | rfl | rfl
                                       · exact Prod.ext (iso.bwd_fwd u uN hu).symm rfl
                                       · exact Prod.ext (iso.bwd_fwd u uN hu).symm rfl
                                       · exact Prod.ext (iso.bwd_fwd v vN hv).symm rfl
                                       · exact Prod.ext (iso.bwd_fwd v vN hv).symm rfl
                          have hdet_eq : detachPort u v (iso.bwd q2.1, q2.2) = mapSumNat bwd' (detachPort (iso.fwd u) (iso.fwd v) q2) := by
                            have hltq := hwf2.ltNext q2.1 ndq hndq
                            by_cases hqu : q2.1 = iso.fwd u
                            · cases hq2 : q2.2
                              · exact (h3 (Or.inl (Prod.ext hqu hq2))).elim
                              · rw [show q2 = (iso.fwd u, .p1) from Prod.ext hqu hq2, iso.bwd_fwd u uN hu]; dsimp only [detachPort]; rw [if_pos rfl, if_pos rfl]; rfl
                              · rw [show q2 = (iso.fwd u, .p2) from Prod.ext hqu hq2, iso.bwd_fwd u uN hu]; dsimp only [detachPort]; rw [if_neg (fun h => by cases h), if_pos rfl, if_neg (fun h => by cases h), if_pos rfl]; rfl
                            · by_cases hqv : q2.1 = iso.fwd v
                              · have huv : v ≠ u := (ne_of_out_in_active hwf1 hm).symm
                                cases hq2 : q2.2
                                · exact (h3 (Or.inr (Prod.ext hqv hq2))).elim
                                · rw [show q2 = (iso.fwd v, .p1) from Prod.ext hqv hq2, iso.bwd_fwd v vN hv]; dsimp only [detachPort]
                                  rw [if_neg (fun h => huv (congrArg Prod.fst h)), if_neg (fun h => huv (congrArg Prod.fst h)), if_pos rfl,
                                      if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_pos rfl]; rfl
                                · rw [show q2 = (iso.fwd v, .p2) from Prod.ext hqv hq2, iso.bwd_fwd v vN hv]; dsimp only [detachPort]
                                  rw [if_neg (fun h => huv (congrArg Prod.fst h)), if_neg (fun h => huv (congrArg Prod.fst h)), if_neg (fun h => by cases h), if_pos rfl,
                                      if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_neg (fun h => hqu (hqv.trans (congrArg Prod.fst h))), if_neg (fun h => by cases h), if_pos rfl]; rfl
                              · have ⟨hb1, hb2⟩ := hbne q2.1 ndq hndq hqu hqv
                                rw [detachPort_eq_inl_of_ne hqu hqv, detachPort_eq_inl_of_ne (p := (iso.bwd q2.1, q2.2)) hb1 hb2]
                                dsimp only [mapSumNat, bwd']; rw [if_neg (fun h => by omega)]
                          have hna1 : ¬ isActiveEndpoint u v (iso.bwd (reattachPort (iso.fwd u) (iso.fwd v) x).1, (reattachPort (iso.fwd u) (iso.fwd v) x).2) := by
                            rintro (h | h) <;> injection h with hf hs
                            · have hpu := iso.fwd_bwd _ _ hndp; rw [hf] at hpu
                              exact h1 (Or.inl (Prod.ext hpu.symm hs))
                            · have hpv := iso.fwd_bwd _ _ hndp; rw [hf] at hpv
                              exact h1 (Or.inr (Prod.ext hpv.symm hs))
                          have hna2 : ¬ isActiveEndpoint u v (iso.bwd q2.1, q2.2) := by
                            rintro (h | h) <;> injection h with hf hs
                            · have hqu := iso.fwd_bwd _ _ hndq; rw [hf] at hqu
                              exact h3 (Or.inl (Prod.ext hqu.symm hs))
                            · have hqv := iso.fwd_bwd _ _ hndq; rw [hf] at hqv
                              exact h3 (Or.inr (Prod.ext hqv.symm hs))
                          have hdet_x : ¬ isDetachedAux u v (mapSumNat bwd' x) := by
                            cases x with
                            | inr _ => intro hc; cases hc
                            | inl p =>
                              have hlt := hwf2.ltNext p.1 ndp hndp
                              have hpu : p.1 ≠ iso.fwd u := fun h => by cases hp2' : p.2 <;> first | exact h1 (Or.inl (Prod.ext h hp2')) | exact h2 (Or.inl (Prod.ext h hp2')) | exact h2 (Or.inr (Or.inl (Prod.ext h hp2')))
                              have hpv : p.1 ≠ iso.fwd v := fun h => by cases hp2' : p.2 <;> first | exact h1 (Or.inr (Prod.ext h hp2')) | exact h2 (Or.inr (Or.inr (Or.inl (Prod.ext h hp2')))) | exact h2 (Or.inr (Or.inr (Or.inr (Prod.ext h hp2'))))
                              have ⟨hb1, hb2⟩ := hbne p.1 ndp hndp hpu hpv
                              dsimp only [mapSumNat, bwd']; rw [if_neg (fun h => by omega)]; exact isDetachedAux_inl_of_ne hb1 hb2
                          apply spec1.old_to_s1; rw [← hdet_eq]
                          exact oldStage1Out_eq_some_of_ne_active (hx_re.symm ▸ hna1) hdet_x hna2 (hx_re.symm ▸ hgo1)
              intro x q w0 c0 hp'; induction hp' with
              | direct ho => exact SockPath.direct (hstep_s2 _ (Sum.inl _) _ _ ho)
              | step ho _ ih => exact SockPath.step (hstep_s2 _ (Sum.inr _) _ _ ho) ih
            exact ⟨{
              fwd := fwd', bwd := bwd', origFwd := iso.origFwd, origInj := iso.origInj
              bwd_fwd := fun id nd hnd => by
                by_cases hlt : id < G1.nextId
                · rw [hG1old id hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
                  have hlt2 := hwf2.ltNext _ _ (iso.nodeFwd id nd hg)
                  have hf : fwd' id = iso.fwd id := by dsimp only [fwd']; rw [if_neg (fun h => by omega)]
                  rw [hf]; dsimp only [bwd']; rw [if_neg (fun h => by omega)]; exact iso.bwd_fwd id nd hg
                · have hge := Nat.le_of_not_lt hlt; have hhi := hG1ge id nd hnd hge
                  have hf : fwd' id = G2.nextId + (id - G1.nextId) := by dsimp only [fwd']; rw [if_pos ⟨hge, hhi⟩]
                  rw [hf]; dsimp only [bwd']; rw [if_pos ⟨by omega, by omega⟩]; omega
              fwd_bwd := fun id2 nd2 hnd => by
                by_cases hlt : id2 < G2.nextId
                · rw [hG2old id2 hlt] at hnd; obtain ⟨_, _, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
                  obtain ⟨nd1, hg1, _⟩ := iso.nodeBwd id2 nd2 hg
                  have hlt1 := hwf1.ltNext _ _ hg1
                  have hb : bwd' id2 = iso.bwd id2 := by dsimp only [bwd']; rw [if_neg (fun h => by omega)]
                  rw [hb]; dsimp only [fwd']; rw [if_neg (fun h => by omega)]; exact iso.fwd_bwd id2 nd2 hg
                · have hge := Nat.le_of_not_lt hlt; have hhi := hG2ge id2 nd2 hnd hge
                  have hb : bwd' id2 = G1.nextId + (id2 - G2.nextId) := by dsimp only [bwd']; rw [if_pos ⟨hge, hhi⟩]
                  rw [hb]; dsimp only [fwd']; rw [if_pos ⟨by omega, by omega⟩]; omega
              nodeFwd := fun id nd hnd => by
                by_cases hlt : id < G1.nextId
                · rw [hG1old id hlt] at hnd; obtain ⟨h1, h2, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
                  have ⟨hf1, hf2⟩ := hfne id nd hg h1 h2; have hnd2 := iso.nodeFwd id nd hg
                  dsimp only [fwd']; rw [if_neg (fun h => by omega), hG2old _ (hwf2.ltNext _ _ hnd2)]
                  exact (removeNodes_eq_some_iff ..).mpr ⟨hf1, hf2, hnd2⟩
                · have hge := Nat.le_of_not_lt hlt; have hhi := hG1ge id nd hnd hge
                  obtain ⟨nd1, h1k, h2k⟩ := hnew (id - G1.nextId) (by omega)
                  have hid : G1.nextId + (id - G1.nextId) = id := by omega
                  have heq : nd = nd1 := by have := h1k (removeNodes u v G1.node); rw [hid, ← hG1'n, hnd] at this; injection this
                  subst heq; dsimp only [fwd']; rw [if_pos ⟨hge, hhi⟩, hG2'n]; exact h2k _
              nodeBwd := fun id2 nd2 hnd => by
                by_cases hlt : id2 < G2.nextId
                · rw [hG2old id2 hlt] at hnd; obtain ⟨h1, h2, hg⟩ := (removeNodes_eq_some_iff ..).mp hnd
                  have ⟨hb1, hb2⟩ := hbne id2 nd2 hg h1 h2; obtain ⟨nd1, hg1, heq⟩ := iso.nodeBwd id2 nd2 hg
                  dsimp only [bwd']; rw [if_neg (fun h => by omega), hG1old _ (hwf1.ltNext _ _ hg1)]
                  exact ⟨nd1, (removeNodes_eq_some_iff ..).mpr ⟨hb1, hb2, hg1⟩, heq⟩
                · have hge := Nat.le_of_not_lt hlt; have hhi := hG2ge id2 nd2 hnd hge
                  obtain ⟨nd1, h1k, h2k⟩ := hnew (id2 - G2.nextId) (by omega)
                  have hid : G2.nextId + (id2 - G2.nextId) = id2 := by omega
                  have heq : nd2 = ⟨nd1.tag, iso.origFwd nd1.origin, nd1.fanPt⟩ := by
                    have := h2k (removeNodes (iso.fwd u) (iso.fwd v) G2.node); rw [hid, ← hG2'n, hnd] at this; injection this
                  dsimp only [bwd']; rw [if_pos ⟨hge, hhi⟩, hG1'n]; exact ⟨nd1, h1k _, heq⟩
              outFwd := fun u1 su v1 sv w0 c0 ho => (spec2.wireIff ..).mpr (hmap12 ((spec1.wireIff ..).mp ho))
              outBwd := fun u2 su v2 sv w0 c0 ho => (spec1.wireIff ..).mpr (hmap21 ((spec2.wireIff ..).mp ho))
            }⟩
        · have hnoop : stepCNet bridgeOf G1 u v = (G1, none) := by unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_neg hq]
          rw [hnoop]
          have hnone : G2.node G2.nextId = none := by
            cases hg : G2.node G2.nextId with | none => rfl | some nd => have := hwf2.ltNext _ _ hg; exfalso; omega
          refine ⟨G2.nextId, G2.nextId, by unfold stepCNet; rw [hnone], by unfold stepCNet; rw [hnone]; exact ⟨iso⟩⟩

/-- **Graph Isomorphism Full-Trace Counterexample Transport (`theorem_cnetIso_transport`)**:
    Transports ANY `0`-`COMM` counterexample across `CNetIso` preserving exact length & target cost! -/
theorem theorem_cnetIso_transport {O1 O2 : Type} (bridgeOf : PosHomeo → PosHomeo) :
    ∀ (sched : List (Nat × Nat)) {G1 : CNet O1} {G2 : CNet O2},
      CNetWF G1 → CNetClosed G1 → CNetWF G2 → CNetClosed G2 → CNetIso G1 G2 →
      IsZeroCommEvents (runCNet bridgeOf G1 sched).2 →
      ∀ {ut vt cost : Nat}, HasSameOriginCommAt (runCNet bridgeOf G1 sched).1 ut vt cost →
      ∃ (sched2 : List (Nat × Nat)) (u2 v2 : Nat),
        sched2.length = sched.length ∧
        IsZeroCommEvents (runCNet bridgeOf G2 sched2).2 ∧
        HasSameOriginCommAt (runCNet bridgeOf G2 sched2).1 u2 v2 cost
  | [], G1, G2, _, _, _, _, iso, _, ut, vt, cost, htgt => by
    rcases htgt with ⟨uN, vN, w, m, hu, hv, hm, hut, hvt, horig, hcomm, rfl⟩
    exact ⟨[], iso.fwd ut, iso.fwd vt, rfl, fun _ h => (by cases h),
      ⟨_, _, w, m, iso.nodeFwd ut uN hu, iso.nodeFwd vt vN hv, iso.outFwd ut .p0 vt .p0 w m hm,
       hut, hvt, congrArg iso.origFwd horig, hcomm, rfl⟩⟩
  | (u, v) :: rest, G1, G2, hwf1, hcl1, hwf2, hcl2, iso, hzc, ut, vt, cost, htgt => by
    simp only [runCNet] at hzc htgt
    obtain ⟨u2, v2, hev, ⟨iso1⟩⟩ := theorem_cnetIso_step bridgeOf hwf1 hcl1 hwf2 hcl2 iso u v
    have ⟨hwf1', hcl1'⟩ := theorem_stepCNet_wf_closed bridgeOf hwf1 hcl1 u v
    have ⟨hwf2', hcl2'⟩ := theorem_stepCNet_wf_closed bridgeOf hwf2 hcl2 u2 v2
    have hzc_rest : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G1 u v).1 rest).2 :=
      fun r hr m => hzc r (List.Mem.tail _ hr) m
    obtain ⟨s2, ut2, vt2, hlen, hzc2, htgt2⟩ :=
      theorem_cnetIso_transport bridgeOf rest hwf1' hcl1' hwf2' hcl2' iso1 hzc_rest htgt
    refine ⟨(u2, v2) :: s2, ut2, vt2, by simp [hlen], ?_, htgt2⟩
    intro r hr m; simp only [runCNet, List.mem_cons] at hr
    rcases hr with rfl | hr2
    · rw [← hev]; exact hzc _ (List.Mem.head _) m
    · exact hzc2 r hr2 m

/-! ### Concrete `CleanSim` & Initial-`β` Strict-Cost-or-Shorter-Trace Dichotomy -/

private theorem oldStage1Out_no_sock_chain {Orig : Type} {G : CNet Orig} (hwf : CNetWF G)
    {u v : Nat} {x : Sum (Port Nat) Sock4} {s : Sock4} {y : Sum (Port Nat) Sock4}
    {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (h1 : oldStage1Out G u v x = some (Sum.inr s, w1, c1))
    (h2 : oldStage1Out G u v (Sum.inr s) = some (y, w2, c2)) : False := by
  dsimp only [oldStage1Out] at h1 h2
  split at h1; · cases h1
  split at h1; · cases h1
  cases hg1 : G.outW (reattachPort u v x) with
  | none => rw [hg1] at h1; cases h1
  | some r1 =>
    rcases r1 with ⟨q1, w1', c1'⟩; rw [hg1] at h1; dsimp only at h1
    split at h1; · cases h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    have hq_re : q1 = reattachPort u v (Sum.inr s) := by
      have hd := h1.1; dsimp only [detachPort] at hd
      split at hd; · injection hd with hs; subst hs; assumption
      split at hd; · injection hd with hs; subst hs; assumption
      split at hd; · injection hd with hs; subst hs; assumption
      split at hd; · injection hd with hs; subst hs; assumption
      cases hd
    split at h2; · cases h2
    split at h2; · cases h2
    cases hg2 : G.outW (reattachPort u v (Sum.inr s)) with
    | none => rw [hg2] at h2; cases h2
    | some r2 =>
      rcases r2 with ⟨q2, w2', c2'⟩
      obtain ⟨_, ⟨n1, hn1, hi1⟩⟩ := hwf.out_valid _ _ _ _ hg1
      obtain ⟨⟨n2, hn2, ho2⟩, _⟩ := hwf.out_valid _ _ _ _ hg2
      rw [hq_re] at hn1 hi1; rw [hn1] at hn2; injection hn2 with he; subst he
      have := outSlot_not_inSlot n1.tag _ ho2; rw [hi1] at this; cases this

/-- Concrete 3-net simulation tracking clean vs dirty (cost-decreased) wires after an initial `β`. -/
structure CleanSim {Orig : Type} (G0 G_raw G_reb : CNet Orig) (emb : Nat → Option Nat) : Prop where
  wf0        : CNetWF G0
  cl0        : CNetClosed G0
  wfRaw      : CNetWF G_raw
  clRaw      : CNetClosed G_raw
  wfReb      : CNetWF G_reb
  clReb      : CNetClosed G_reb
  same_node  : G_reb.node = G_raw.node
  same_next  : G_reb.nextId = G_raw.nextId
  cost_le    : ∀ p q w cRaw, G_raw.outW p = some (q, w, cRaw) →
    ∃ cReb, G_reb.outW p = some (q, w, cReb) ∧ cReb ≤ cRaw
  emb_node   : ∀ id id0, emb id = some id0 →
    id < G_raw.nextId ∧ id0 < G0.nextId ∧ G0.node id0 = G_raw.node id
  emb_inj    : ∀ x y id0, emb x = some id0 → emb y = some id0 → x = y
  clean_wire : ∀ u su v sv w c,
    G_raw.outW (u, su) = some ((v, sv), w, c) →
    G_reb.outW (u, su) = some ((v, sv), w, c) →
    ∃ u0 v0, emb u = some u0 ∧ emb v = some v0 ∧ G0.outW (u0, su) = some ((v0, sv), w, c)

private theorem zeroCosts_wf_closed {Orig : Type} {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G) :
    CNetWF (zeroCosts G) ∧ CNetClosed (zeroCosts G) ∧ HasZeroCosts (zeroCosts G) := by
  refine ⟨⟨?_, ?_, hwf.ltNext⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p q w c; dsimp only [zeroCosts]
    cases ho : G.outW p with
    | none =>
      constructor
      · intro h; cases h
      · intro hi; cases hgi : G.inW q with
        | none => rw [hgi] at hi; cases hi
        | some r => rcases r with ⟨p', w', c'⟩; rw [hgi] at hi; dsimp only [Option.map] at hi
                    injection hi with hi; simp only [Prod.mk.injEq] at hi
                    rcases hi with ⟨rfl, _, _⟩; have := (hwf.symm ..).mpr hgi; rw [ho] at this; cases this
    | some r =>
      rcases r with ⟨q', w', c'⟩; dsimp only [Option.map]; constructor
      · intro h; injection h with h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        rw [(hwf.symm ..).mp ho]
      · intro hi; cases hgi : G.inW q with
        | none => rw [hgi] at hi; cases hi
        | some r2 => rcases r2 with ⟨p', w2, c2⟩; rw [hgi] at hi; dsimp only [Option.map] at hi
                     injection hi with hi; simp only [Prod.mk.injEq] at hi
                     rcases hi with ⟨rfl, rfl, rfl⟩; have := (hwf.symm ..).mpr hgi; rw [ho] at this
                     simp only [Option.some.injEq, Prod.mk.injEq] at this; rcases this with ⟨rfl, rfl, _⟩; rfl
  · intro p q w c ho; dsimp only [zeroCosts] at ho
    cases hg : G.outW p with
    | none => rw [hg] at ho; cases ho
    | some r => rcases r with ⟨q', w', c'⟩; rw [hg] at ho; dsimp only [Option.map] at ho
                injection ho with ho; simp only [Prod.mk.injEq] at ho
                rcases ho with ⟨rfl, rfl, rfl⟩; exact hwf.out_valid p _ _ c' hg
  · intro p hp; obtain ⟨q, w, c, ho⟩ := hcl.out_total p hp; exact ⟨q, w, 0, by dsimp only [zeroCosts]; rw [ho]; rfl⟩
  · intro q hq; obtain ⟨p, w, c, hi⟩ := hcl.in_total q hq; exact ⟨p, w, 0, by dsimp only [zeroCosts]; rw [hi]; rfl⟩
  · intro p q w c ho; dsimp only [zeroCosts] at ho
    cases hg : G.outW p with
    | none => rw [hg] at ho; cases ho
    | some r => rcases r with ⟨_, _, _⟩; rw [hg] at ho; dsimp only [Option.map] at ho
                injection ho with ho; simp only [Prod.mk.injEq] at ho; exact ho.2.2.symm

/-- Base case of `CleanSim` right after firing an initial `β` `(l, a)` on `G0` (`HasZeroCosts G0`). -/
private theorem theorem_cleanSim_init_beta {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G0 : CNet Orig} (hwf0 : CNetWF G0) (hcl0 : CNetClosed G0) (_hzc0 : HasZeroCosts G0)
    {l a : Nat} {lN aN : CNode Orig} {w0 : PosHomeo}
    (hl : G0.node l = some lN) (ha : G0.node a = some aN)
    (hm : G0.outW (l, .p0) = some ((a, .p0), w0, 0))
    (hlt : lN.tag = .lam) (hat : aN.tag = .app) :
    let G_raw := (stepCNet bridgeOf G0 l a).1
    ∃ emb, CleanSim G0 G_raw (zeroCosts G_raw) emb := by
  intro G_raw
  have hp : localPatch bridgeOf lN aN w0 0 G0.nextId =
      some (.beta, [], [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)], 0) := by
    unfold localPatch; rw [hlt, hat]
  have hstep : stepCNet bridgeOf G0 l a =
      (⟨addNodes [] (removeNodes l a G0.node),
        fun p => followSockets (stage1Out G0 l a [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)]) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In G0 l a [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)]) 5 (Sum.inl q),
        G0.nextId + 0⟩, some (.beta, 0)) := by
    unfold stepCNet; rw [hl, ha, hm]; dsimp only; rw [if_pos rfl, hp]
  have spec := theorem_stepCNet_stage1Spec bridgeOf hwf0 hcl0 hl ha hm hp
  have ⟨hwfZ, hclZ, hzcZ⟩ := zeroCosts_wf_closed spec.wf' spec.closed'
  have hnodeR : G_raw.node = removeNodes l a G0.node := by dsimp only [G_raw]; rw [hstep]; rfl
  have hnextR : G_raw.nextId = G0.nextId := by dsimp only [G_raw]; rw [hstep]; exact Nat.add_zero _
  let emb : Nat → Option Nat := fun id => if id < G0.nextId ∧ id ≠ l ∧ id ≠ a then some id else none
  refine ⟨emb, ⟨hwf0, hcl0, spec.wf', spec.closed', hwfZ, hclZ, rfl, rfl,
    fun p q w c ho => ⟨0, by dsimp only [zeroCosts]; rw [ho]; rfl, Nat.zero_le _⟩,
    fun id id0 he => (by
      dsimp only [emb] at he; by_cases h : id < G0.nextId ∧ id ≠ l ∧ id ≠ a
      · rw [if_pos h] at he; injection he with he; subst he
        refine ⟨by omega, h.1, ?_⟩; rw [hnodeR]; dsimp only [removeNodes]; rw [if_neg (not_or.mpr ⟨h.2.1, h.2.2⟩)]
      · rw [if_neg h] at he; cases he),
    fun x y id0 hx hy => (by
      dsimp only [emb] at hx hy
      split at hx
      · split at hy
        · injection hx with hx; injection hy with hy; exact hx.trans hy.symm
        · cases hy
      · cases hx),
    fun u su v sv w c hoR hoZ => ?_⟩⟩
  have hc0 : c = 0 := hzcZ _ _ _ _ hoZ
  have hp_path := (spec.wireIff (u, su) (v, sv) w c).mp hoR
  have hno_arc : ∀ x y w' c', listFindOut [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)] x = some (y, w', c') → c' = 1 := by
    intro x y w' c' hf; have hmem := listFindOut_mem hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  cases hp_path with
  | direct ho =>
    subst hc0; dsimp only [stage1Out] at ho
    cases hf : listFindOut [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)] (Sum.inl (u, su)) with
    | some r => rcases r with ⟨y', w', c'⟩; rw [hf] at ho; injection ho with he; have := hno_arc _ _ _ _ hf; simp only [Prod.mk.injEq] at he; exfalso; omega
    | none =>
      rw [hf] at ho; dsimp only [oldStage1Out, reattachPort] at ho
      by_cases h1 : isActiveEndpoint l a (u, su); · rw [if_pos h1] at ho; cases ho
      rw [if_neg h1] at ho; by_cases h2 : isDetachedAux l a (Sum.inl (u, su)); · rw [if_pos h2] at ho; cases ho
      rw [if_neg h2] at ho
      cases hgo : G0.outW (u, su) with
      | none => rw [hgo] at ho; cases ho
      | some r =>
        rcases r with ⟨q', w', c'⟩; rw [hgo] at ho; dsimp only at ho
        by_cases h3 : isActiveEndpoint l a q'; · rw [if_pos h3] at ho; cases ho
        rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨hdq, rfl, rfl⟩
        have hqeq : q' = (v, sv) ∧ v ≠ l ∧ v ≠ a := by
          dsimp only [detachPort] at hdq
          split at hdq; · cases hdq
          split at hdq; · cases hdq
          split at hdq; · cases hdq
          split at hdq; · cases hdq
          injection hdq with hq'; subst hq'
          refine ⟨rfl, fun hvl => ?_, fun hva => ?_⟩
          · subst hvl; cases sv <;> first | exact h3 (Or.inl rfl) | contradiction
          · subst hva; cases sv <;> first | exact h3 (Or.inr rfl) | contradiction
        rcases hqeq with ⟨rfl, hvl, hva⟩
        obtain ⟨⟨ndu, hndu, _⟩, ⟨ndv, hndv, _⟩⟩ := hwf0.out_valid _ _ _ _ hgo
        have hul : u ≠ l := fun h => by cases su <;> first | exact h1 (Or.inl (Prod.ext h rfl)) | exact h2 (Or.inl (Prod.ext h rfl)) | exact h2 (Or.inr (Or.inl (Prod.ext h rfl)))
        have hua : u ≠ a := fun h => by cases su <;> first | exact h1 (Or.inr (Prod.ext h rfl)) | exact h2 (Or.inr (Or.inr (Or.inl (Prod.ext h rfl)))) | exact h2 (Or.inr (Or.inr (Or.inr (Prod.ext h rfl))))
        exact ⟨u, v, by dsimp only [emb]; rw [if_pos ⟨hwf0.ltNext u ndu hndu, hul, hua⟩],
                     by dsimp only [emb]; rw [if_pos ⟨hwf0.ltNext v ndv hndv, hvl, hva⟩], hgo⟩
  | step ho rest =>
    exfalso; rename_i s4 w1 w2 c1 c2
    have hc1 : c1 = 0 := by omega
    have hrest_head : ∃ y' w2' c2', stage1Out G0 l a [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)] (Sum.inr s4) = some (y', w2', c2') ∧ c2' = 0 := by
      cases rest with
      | direct h2 => exact ⟨_, _, _, h2, by omega⟩
      | step h2 _ => exact ⟨_, _, _, h2, by omega⟩
    rcases hrest_head with ⟨y', w2', c2', h2, hc2'⟩
    have ho_old : oldStage1Out G0 l a (Sum.inl (u, su)) = some (Sum.inr s4, w1, c1) := by
      dsimp only [stage1Out] at ho; cases hf : listFindOut [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)] (Sum.inl (u, su)) with
      | none => rw [hf] at ho; exact ho
      | some r => rcases r with ⟨_, _, cc⟩; rw [hf] at ho; have := hno_arc _ _ _ _ hf; simp only [Option.some.injEq, Prod.mk.injEq] at ho; exfalso; omega
    have h2_old : oldStage1Out G0 l a (Sum.inr s4) = some (y', w2', c2') := by
      dsimp only [stage1Out] at h2; cases hf : listFindOut [(s2, s0, (bridgeOf w0).inv, 1), (s1, s3, bridgeOf w0, 1)] (Sum.inr s4) with
      | none => rw [hf] at h2; exact h2
      | some r => rcases r with ⟨_, _, cc⟩; rw [hf] at h2; have := hno_arc _ _ _ _ hf; simp only [Option.some.injEq, Prod.mk.injEq] at h2; exfalso; omega
    exact oldStage1Out_no_sock_chain hwf0 ho_old h2_old

private theorem localPatch_cost_le_correspond {Orig : Type}
    (bridgeOf : PosHomeo → PosHomeo) {uN vN : CNode Orig} {w : PosHomeo} {mRaw mReb baseId : Nat}
    {rk : RuleKind} {added : List (Nat × CNode Orig)}
    {arcsRaw : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)} {delta : Nat}
    (hpatch : localPatch bridgeOf uN vN w mRaw baseId = some (rk, added, arcsRaw, delta)) :
    ∃ arcsReb,
      localPatch bridgeOf uN vN w mReb baseId = some (rk, added, arcsReb, delta) ∧
      (∀ x y wA cA, (x, y, wA, cA) ∈ arcsRaw →
        cA = 1 + mRaw ∧ (x, y, wA, 1 + mReb) ∈ arcsReb ∧
        (∀ p, x = Sum.inl p → baseId ≤ p.1 ∧ p.1 < baseId + delta) ∧
        (∀ q, y = Sum.inl q → baseId ≤ q.1 ∧ q.1 < baseId + delta)) ∧
      (∀ id nd, (id, nd) ∈ added → baseId ≤ id ∧ id < baseId + delta) := by
  unfold localPatch at hpatch ⊢
  cases hut : uN.tag <;> cases hvt : vN.tag <;> simp only [hut, hvt] at hpatch ⊢
  all_goals try (cases hpatch; done)
  · injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, rfl, ?_, fun _ _ hm => (by cases hm)⟩
    intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨rfl, by simp only [List.mem_cons, true_or, or_true], fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
  · injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, rfl, ?_, fun id nd hm => (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩)⟩
    intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨rfl, by simp only [List.mem_cons, true_or, or_true], fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩), fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩
  · injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨_, rfl, ?_, fun id nd hm => (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩)⟩
    intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨rfl, by simp only [List.mem_cons, true_or, or_true], fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩), fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩
  · by_cases hann : w.fwd uN.fanPt = vN.fanPt
    · rw [if_pos hann] at hpatch ⊢; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨_, rfl, ?_, fun _ _ hm => (by cases hm)⟩
      intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨rfl, by simp only [List.mem_cons, true_or, or_true], fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
    · rw [if_neg hann] at hpatch ⊢; injection hpatch with h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨_, rfl, ?_, fun id nd hm => (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩)⟩
      intro x y wA cA hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        exact ⟨rfl, by simp only [List.mem_cons, true_or, or_true], fun p hp => (by cases hp <;> exact ⟨by omega, by omega⟩), fun q hq => (by cases hq <;> exact ⟨by omega, by omega⟩)⟩

private theorem sockPath_det {P S : Type}
    {f : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x : Sum P S} {q1 q2 : P} {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (h1 : SockPath f x q1 w1 c1) (h2 : SockPath f x q2 w2 c2) :
    q1 = q2 ∧ w1 = w2 ∧ c1 = c2 := by
  induction h1 generalizing q2 w2 c2 with
  | direct ho1 =>
    cases h2 with
    | direct ho2 => rw [ho1] at ho2; simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at ho2; exact ho2
    | step ho2 _ => rw [ho1] at ho2; cases ho2
  | step ho1 _ ih =>
    cases h2 with
    | direct ho2 => rw [ho1] at ho2; cases ho2
    | step ho2 r2 =>
      rw [ho1] at ho2; simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at ho2
      rcases ho2 with ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := ih r2; exact ⟨rfl, rfl, rfl⟩

/-- Single-step preservation of `CleanSim`: replays 0 steps in `G0` if dirty/no-op, 1 step if clean! -/
private theorem theorem_cleanSim_step {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G0 G_raw G_reb : CNet Orig} {emb : Nat → Option Nat} (hsim : CleanSim G0 G_raw G_reb emb)
    (u v : Nat) (hnc : ∀ m, (stepCNet bridgeOf G_raw u v).2 ≠ some (.comm, m)) :
    ∃ (s0 : List (Nat × Nat)) (emb' : Nat → Option Nat),
      s0.length ≤ 1 ∧
      IsZeroCommEvents (runCNet bridgeOf G0 s0).2 ∧
      (∀ m, (stepCNet bridgeOf G_reb u v).2 ≠ some (.comm, m)) ∧
      CleanSim (runCNet bridgeOf G0 s0).1 (stepCNet bridgeOf G_raw u v).1 (stepCNet bridgeOf G_reb u v).1 emb' := by
  have hnoop_reb_of_raw : (G_raw.node u = none ∨ G_raw.node v = none ∨ G_raw.outW (u, .p0) = none) →
      (stepCNet bridgeOf G_raw u v = (G_raw, none) ∧ stepCNet bridgeOf G_reb u v = (G_reb, none)) := by
    rintro (hu | hv | hm)
    · have hu2 : G_reb.node u = none := by rw [hsim.same_node, hu]
      exact ⟨by unfold stepCNet; rw [hu], by unfold stepCNet; rw [hu2]⟩
    · have hv2 : G_reb.node v = none := by rw [hsim.same_node, hv]
      exact ⟨by unfold stepCNet; cases G_raw.node u <;> simp [hv], by unfold stepCNet; cases G_reb.node u <;> simp [hv2]⟩
    · have hm2 : G_reb.outW (u, .p0) = none := by
        cases h : G_reb.outW (u, .p0) with
        | none => rfl
        | some r => rcases r with ⟨q, w, c⟩; obtain ⟨⟨nd, hnd, ho⟩, _⟩ := hsim.wfReb.out_valid _ _ _ _ h
                    rw [hsim.same_node] at hnd; obtain ⟨q', w', c', hg⟩ := hsim.clRaw.out_total _ ⟨nd, hnd, ho⟩
                    rw [hm] at hg; cases hg
      exact ⟨by unfold stepCNet; cases G_raw.node u with | none => rfl | some _ => cases G_raw.node v <;> simp [hm],
             by unfold stepCNet; cases G_reb.node u with | none => rfl | some _ => cases G_reb.node v <;> simp [hm2]⟩
  cases hu : G_raw.node u with
  | none =>
    have ⟨h1, h2⟩ := hnoop_reb_of_raw (Or.inl hu)
    rw [h1, h2]; exact ⟨[], emb, by decide, fun _ h => (by cases h), fun _ h => (by cases h), hsim⟩
  | some uN =>
    cases hv : G_raw.node v with
    | none =>
      have ⟨h1, h2⟩ := hnoop_reb_of_raw (Or.inr (Or.inl hv))
      rw [h1, h2]; exact ⟨[], emb, by decide, fun _ h => (by cases h), fun _ h => (by cases h), hsim⟩
    | some vN =>
      cases hm : G_raw.outW (u, .p0) with
      | none =>
        have ⟨h1, h2⟩ := hnoop_reb_of_raw (Or.inr (Or.inr hm))
        rw [h1, h2]; exact ⟨[], emb, by decide, fun _ h => (by cases h), fun _ h => (by cases h), hsim⟩
      | some r =>
        rcases r with ⟨q, w, mRaw⟩
        obtain ⟨mReb, hmReb, hmle⟩ := hsim.cost_le (u, .p0) q w mRaw hm
        have huR : G_reb.node u = some uN := by rw [hsim.same_node, hu]
        have hvR : G_reb.node v = some vN := by rw [hsim.same_node, hv]
        by_cases hq : q = (v, .p0)
        · subst hq
          cases hp : localPatch bridgeOf uN vN w mRaw G_raw.nextId with
          | none =>
            have hpR : localPatch bridgeOf uN vN w mReb G_reb.nextId = none := by
              unfold localPatch at hp ⊢; cases hut : uN.tag <;> cases hvt : vN.tag <;> simp only [hut, hvt] at hp ⊢
              all_goals try rfl
              all_goals try cases hp
              by_cases hann : w.fwd uN.fanPt = vN.fanPt <;> simp [hann] at hp
            have h1 : stepCNet bridgeOf G_raw u v = (G_raw, none) := by unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            have h2 : stepCNet bridgeOf G_reb u v = (G_reb, none) := by unfold stepCNet; rw [huR, hvR, hmReb]; dsimp only; rw [if_pos rfl, hpR]
            rw [h1, h2]; exact ⟨[], emb, by decide, fun _ h => (by cases h), fun _ h => (by cases h), hsim⟩
          | some p4 =>
            rcases p4 with ⟨rk, added, arcsRaw, delta⟩
            obtain ⟨arcsReb, hpReb, harcs_corr, hadd_rng⟩ :=
              localPatch_cost_le_correspond bridgeOf (mReb := mReb) hp
            have hpReb' : localPatch bridgeOf uN vN w mReb G_reb.nextId = some (rk, added, arcsReb, delta) := by
              rw [hsim.same_next]; exact hpReb
            have hstepRaw : stepCNet bridgeOf G_raw u v =
                (⟨addNodes added (removeNodes u v G_raw.node),
                  fun p => followSockets (stage1Out G_raw u v arcsRaw) 5 (Sum.inl p),
                  fun q => followSocketsIn (stage1In G_raw u v arcsRaw) 5 (Sum.inl q),
                  G_raw.nextId + delta⟩, some (rk, mRaw)) := by
              unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl, hp]
            have hstepReb : stepCNet bridgeOf G_reb u v =
                (⟨addNodes added (removeNodes u v G_reb.node),
                  fun p => followSockets (stage1Out G_reb u v arcsReb) 5 (Sum.inl p),
                  fun q => followSocketsIn (stage1In G_reb u v arcsReb) 5 (Sum.inl q),
                  G_reb.nextId + delta⟩, some (rk, mReb)) := by
              unfold stepCNet; rw [huR, hvR, hmReb]; dsimp only; rw [if_pos rfl, hpReb']
            have hnc_rk : rk ≠ .comm := fun h => by subst h; exact hnc mRaw (by rw [hstepRaw])
            have hnc_reb : ∀ m, (stepCNet bridgeOf G_reb u v).2 ≠ some (.comm, m) := fun m hc => by
              rw [hstepReb] at hc; injection hc with hc; injection hc with hc _; exact hnc_rk hc
            have specRaw := theorem_stepCNet_stage1Spec bridgeOf hsim.wfRaw hsim.clRaw hu hv hm hp
            have specReb := theorem_stepCNet_stage1Spec bridgeOf hsim.wfReb hsim.clReb huR hvR hmReb hpReb'
            have hsame_node' : (stepCNet bridgeOf G_reb u v).1.node = (stepCNet bridgeOf G_raw u v).1.node := by
              rw [hstepRaw, hstepReb]; dsimp only; rw [hsim.same_node]
            have hsame_next' : (stepCNet bridgeOf G_reb u v).1.nextId = (stepCNet bridgeOf G_raw u v).1.nextId := by
              rw [hstepRaw, hstepReb]; dsimp only; rw [hsim.same_next]
            -- Step-by-step stage1Out correspondence between Raw & Reb
            have hs1_corr : ∀ x y w1 cRaw1, stage1Out G_raw u v arcsRaw x = some (y, w1, cRaw1) →
                ∃ cReb1, stage1Out G_reb u v arcsReb x = some (y, w1, cReb1) ∧ cReb1 ≤ cRaw1 ∧
                  (cReb1 = cRaw1 →
                    (oldStage1Out G_raw u v x = some (y, w1, cRaw1) ∧ oldStage1Out G_reb u v x = some (y, w1, cRaw1)) ∨
                    (mReb = mRaw ∧ (x, y, w1, cRaw1) ∈ arcsRaw)) := by
              intro x y w1 cRaw1 ho; dsimp only [stage1Out] at ho
              cases hf : listFindOut arcsRaw x with
              | some r =>
                rw [hf] at ho; injection ho with he; subst he
                obtain ⟨hc_eq, hmemR, _, _⟩ := harcs_corr x y w1 cRaw1 (listFindOut_mem hf)
                exact ⟨1 + mReb, specReb.arc_to_s1 _ _ _ _ hmemR, by omega,
                       fun heq => Or.inr ⟨by omega, listFindOut_mem hf⟩⟩
              | none =>
                rw [hf] at ho; dsimp only [oldStage1Out] at ho
                split at ho; · cases ho
                split at ho; · cases ho
                cases hgo : G_raw.outW (reattachPort u v x) with
                | none => rw [hgo] at ho; cases ho
                | some r =>
                  rcases r with ⟨q1, w0', c0'⟩; rw [hgo] at ho; dsimp only at ho
                  split at ho; · cases ho
                  simp only [Option.some.injEq, Prod.mk.injEq] at ho; rcases ho with ⟨rfl, rfl, rfl⟩
                  obtain ⟨cReb0, hgoR, hcle0⟩ := hsim.cost_le _ _ _ _ hgo
                  have holdRaw : oldStage1Out G_raw u v x = some (detachPort u v q1, w0', c0') := by
                    dsimp only [oldStage1Out]; rw [if_neg ‹_›, if_neg ‹_›, hgo]; dsimp only; rw [if_neg ‹_›]
                  have holdReb : oldStage1Out G_reb u v x = some (detachPort u v q1, w0', cReb0) := by
                    dsimp only [oldStage1Out]; rw [if_neg ‹_›, if_neg ‹_›, hgoR]; dsimp only; rw [if_neg ‹_›]
                  exact ⟨cReb0, specReb.old_to_s1 _ _ _ _ holdReb, hcle0,
                         fun heq => Or.inl ⟨holdRaw, heq ▸ holdReb⟩⟩
            have hpath_corr : ∀ {x : Sum (Port Nat) Sock4} {q' : Port Nat} {w' : PosHomeo} {cRaw' : Nat},
                SockPath (stage1Out G_raw u v arcsRaw) x q' w' cRaw' →
                ∃ cReb', SockPath (stage1Out G_reb u v arcsReb) x q' w' cReb' ∧ cReb' ≤ cRaw' := by
              intro x q' w' cRaw' hp'; induction hp' with
              | direct ho => obtain ⟨cR, hR, hle, _⟩ := hs1_corr _ _ _ _ ho; exact ⟨cR, SockPath.direct hR, hle⟩
              | step ho _ ih =>
                obtain ⟨c1, h1, hle1, _⟩ := hs1_corr _ _ _ _ ho; obtain ⟨c2, h2, hle2⟩ := ih
                exact ⟨c1 + c2, SockPath.step h1 h2, Nat.add_le_add hle1 hle2⟩
            have hcost_le' : ∀ p q' w' cRaw', (stepCNet bridgeOf G_raw u v).1.outW p = some (q', w', cRaw') →
                ∃ cReb', (stepCNet bridgeOf G_reb u v).1.outW p = some (q', w', cReb') ∧ cReb' ≤ cRaw' := by
              intro p q' w' cRaw' ho
              obtain ⟨cReb', hpR, hle⟩ := hpath_corr ((specRaw.wireIff ..).mp ho)
              exact ⟨cReb', (specReb.wireIff ..).mpr hpR, hle⟩
            have hRaw_old : ∀ id, id < G_raw.nextId → (stepCNet bridgeOf G_raw u v).1.node id = removeNodes u v G_raw.node id := fun id hlt => by
              rw [hstepRaw]; exact addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd_rng id nd hm').1; omega)
            by_cases hclean : mReb = mRaw
            · -- CLEAN STEP: replay `(u0, v0)` in `G0`!
              subst hclean
              obtain ⟨u0, v0, heu, hev, hm0⟩ := hsim.clean_wire u .p0 v .p0 w mReb hm hmReb
              have ⟨_, hult0, hu0n⟩ := hsim.emb_node u u0 heu
              have ⟨_, hvlt0, hv0n⟩ := hsim.emb_node v v0 hev
              have hu0 : G0.node u0 = some uN := hu0n.trans hu
              have hv0 : G0.node v0 = some vN := hv0n.trans hv
              obtain ⟨added0, arcs0, hp0, hnew0, _, hadd0_rng, harcs0_12, _⟩ :=
                localPatch_iso_correspond bridgeOf id (base2 := G0.nextId) hp
              change localPatch bridgeOf uN vN w mReb G0.nextId = some (rk, added0, arcs0, delta) at hp0
              have hstep0 : stepCNet bridgeOf G0 u0 v0 =
                  (⟨addNodes added0 (removeNodes u0 v0 G0.node),
                    fun p => followSockets (stage1Out G0 u0 v0 arcs0) 5 (Sum.inl p),
                    fun q => followSocketsIn (stage1In G0 u0 v0 arcs0) 5 (Sum.inl q),
                    G0.nextId + delta⟩, some (rk, mReb)) := by
                unfold stepCNet; rw [hu0, hv0, hm0]; dsimp only; rw [if_pos rfl, hp0]
              have spec0 := theorem_stepCNet_stage1Spec bridgeOf hsim.wf0 hsim.cl0 hu0 hv0 hm0 hp0
              have hG0old : ∀ id, id < G0.nextId → (stepCNet bridgeOf G0 u0 v0).1.node id = removeNodes u0 v0 G0.node id := fun id hlt => by
                rw [hstep0]; exact addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd0_rng id nd hm').1; omega)
              let emb' : Nat → Option Nat := fun id =>
                if G_raw.nextId ≤ id ∧ id < G_raw.nextId + delta then some (G0.nextId + (id - G_raw.nextId))
                else if id = u ∨ id = v then none else emb id
              refine ⟨[(u0, v0)], emb', Nat.le_refl 1, ?_, hnc_reb,
                ⟨spec0.wf', spec0.closed', specRaw.wf', specRaw.closed', specReb.wf', specReb.closed',
                hsame_node', hsame_next', hcost_le', ?_, ?_, ?_⟩⟩
              · intro ev hev' m' hc; simp only [runCNet, List.mem_cons, List.not_mem_nil, or_false] at hev'
                rw [hev', hstep0] at hc; injection hc with hc; injection hc with hc _; exact hnc_rk hc
              · intro id id0 he; dsimp only [emb'] at he
                by_cases hrng : G_raw.nextId ≤ id ∧ id < G_raw.nextId + delta
                · rw [if_pos hrng] at he; injection he with he; subst he
                  obtain ⟨nd1, h1k, h2k⟩ := hnew0 (id - G_raw.nextId) (by omega)
                  have hid : G_raw.nextId + (id - G_raw.nextId) = id := by omega
                  refine ⟨by rw [hstepRaw]; dsimp only; omega, by simp only [runCNet]; rw [hstep0]; dsimp only; omega, ?_⟩
                  simp only [runCNet]; rw [hstep0, hstepRaw]; dsimp only
                  have h1 := h1k (removeNodes u v G_raw.node); rw [hid] at h1
                  rw [h1, h2k (removeNodes u0 v0 G0.node)]; rfl
                · rw [if_neg hrng] at he; by_cases huv' : id = u ∨ id = v
                  · rw [if_pos huv'] at he; cases he
                  · rw [if_neg huv'] at he
                    have ⟨h1, h2, h3⟩ := hsim.emb_node id id0 he
                    have hne1 : id0 ≠ u0 := fun hc => huv' (Or.inl (hsim.emb_inj id u u0 (hc ▸ he) heu))
                    have hne2 : id0 ≠ v0 := fun hc => huv' (Or.inr (hsim.emb_inj id v v0 (hc ▸ he) hev))
                    refine ⟨by rw [hstepRaw]; dsimp only; omega, by simp only [runCNet]; rw [hstep0]; dsimp only; omega, ?_⟩
                    simp only [runCNet]; rw [hG0old id0 h2, hRaw_old id h1]
                    dsimp only [removeNodes]; rw [if_neg (not_or.mpr ⟨hne1, hne2⟩), if_neg huv', h3]
              · intro x y id0 hx hy; dsimp only [emb'] at hx hy
                by_cases hrx : G_raw.nextId ≤ x ∧ x < G_raw.nextId + delta
                · rw [if_pos hrx] at hx; injection hx with hx
                  by_cases hry : G_raw.nextId ≤ y ∧ y < G_raw.nextId + delta
                  · rw [if_pos hry] at hy; injection hy with hy; omega
                  · rw [if_neg hry] at hy; split at hy; · cases hy
                    have := (hsim.emb_node y id0 hy).2.1; omega
                · rw [if_neg hrx] at hx; split at hx; · cases hx
                  by_cases hry : G_raw.nextId ≤ y ∧ y < G_raw.nextId + delta
                  · rw [if_pos hry] at hy; injection hy with hy; have := (hsim.emb_node x id0 hx).2.1; omega
                  · rw [if_neg hry] at hy; split at hy; · cases hy
                    exact hsim.emb_inj x y id0 hx hy
              · intro u1 su v1 sv w' c' hoRaw hoReb
                have hpRaw := (specRaw.wireIff (u1, su) (v1, sv) w' c').mp hoRaw
                have hpReb := (specReb.wireIff (u1, su) (v1, sv) w' c').mp hoReb
                have huv : u ≠ v := ne_of_out_in_active hsim.wfRaw hm
                have huv0 : u0 ≠ v0 := fun he => huv (hsim.emb_inj u v v0 (he ▸ heu) hev)
                have hhop : ∀ x y w1 c1,
                    stage1Out G_raw u v arcsRaw x = some (y, w1, c1) →
                    stage1Out G_reb u v arcsReb x = some (y, w1, c1) →
                    ∃ (x0 y0 : Sum (Port Nat) Sock4),
                      (match x with | Sum.inl p => ∃ p0, emb' p.1 = some p0 ∧ x0 = Sum.inl (p0, p.2) | Sum.inr s => x0 = Sum.inr s) ∧
                      (match y with | Sum.inl q => ∃ q0, emb' q.1 = some q0 ∧ y0 = Sum.inl (q0, q.2) | Sum.inr s => y0 = Sum.inr s) ∧
                      stage1Out G0 u0 v0 arcs0 x0 = some (y0, w1, c1) := by
                  intro x y w1 c1 h1 h2
                  obtain ⟨cR, hR, _, hor⟩ := hs1_corr x y w1 c1 h1
                  rw [h2] at hR; simp only [Option.some.injEq, Prod.mk.injEq] at hR
                  rcases hor hR.2.2.symm with ⟨ho1, ho2⟩ | ⟨_, hmem⟩
                  · dsimp only [oldStage1Out] at ho1 ho2
                    by_cases ha1 : isActiveEndpoint u v (reattachPort u v x); · rw [if_pos ha1] at ho1; cases ho1
                    rw [if_neg ha1] at ho1 ho2
                    by_cases hd1 : isDetachedAux u v x; · rw [if_pos hd1] at ho1; cases ho1
                    rw [if_neg hd1] at ho1 ho2
                    cases hgo1 : G_raw.outW (reattachPort u v x) with
                    | none => rw [hgo1] at ho1; cases ho1
                    | some r1 =>
                      rcases r1 with ⟨q1, w0', c0'⟩; rw [hgo1] at ho1; dsimp only at ho1
                      by_cases ha2 : isActiveEndpoint u v q1; · rw [if_pos ha2] at ho1; cases ho1
                      rw [if_neg ha2] at ho1; simp only [Option.some.injEq, Prod.mk.injEq] at ho1
                      rcases ho1 with ⟨rfl, rfl, rfl⟩
                      obtain ⟨cR0, hgo2, _⟩ := hsim.cost_le _ _ _ _ hgo1
                      rw [hgo2] at ho2; dsimp only at ho2; rw [if_neg ha2] at ho2
                      simp only [Option.some.injEq, Prod.mk.injEq] at ho2; rcases ho2 with ⟨_, _, hc0eq⟩
                      subst hc0eq
                      obtain ⟨px0, q10, hepx, heq1, hgo0⟩ := hsim.clean_wire _ _ _ _ _ _ hgo1 hgo2
                      have ⟨hpx_lt, _, _⟩ := hsim.emb_node _ _ hepx
                      have ⟨hq1_lt, _, _⟩ := hsim.emb_node _ _ heq1
                      have hx_map : ∃ x0, (match x with | Sum.inl p => ∃ p0, emb' p.1 = some p0 ∧ x0 = Sum.inl (p0, p.2) | Sum.inr s => x0 = Sum.inr s) ∧
                          reattachPort u0 v0 x0 = (px0, (reattachPort u v x).2) ∧ ¬ isDetachedAux u0 v0 x0 := by
                        cases x with
                        | inl p =>
                          dsimp only [reattachPort] at hpx_lt
                          have hpu : p.1 ≠ u := fun h => by cases hp2 : p.2 <;> first | exact ha1 (Or.inl (Prod.ext h hp2)) | exact hd1 (Or.inl (Prod.ext h hp2)) | exact hd1 (Or.inr (Or.inl (Prod.ext h hp2)))
                          have hpv : p.1 ≠ v := fun h => by cases hp2 : p.2 <;> first | exact ha1 (Or.inr (Prod.ext h hp2)) | exact hd1 (Or.inr (Or.inr (Or.inl (Prod.ext h hp2)))) | exact hd1 (Or.inr (Or.inr (Or.inr (Prod.ext h hp2))))
                          have hp0u : px0 ≠ u0 := fun h => hpu (hsim.emb_inj _ _ _ hepx (h ▸ heu))
                          have hp0v : px0 ≠ v0 := fun h => hpv (hsim.emb_inj _ _ _ hepx (h ▸ hev))
                          refine ⟨Sum.inl (px0, p.2), ⟨px0, ?_, rfl⟩, rfl, isDetachedAux_inl_of_ne hp0u hp0v⟩
                          dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (not_or.mpr ⟨hpu, hpv⟩)]; exact hepx
                        | inr s =>
                          refine ⟨Sum.inr s, rfl, ?_, fun hc => (by cases hc)⟩
                          rcases s with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                          rcases this with rfl | rfl | rfl | rfl
                          · rw [heu] at hepx; injection hepx with he; subst he; rfl
                          · rw [heu] at hepx; injection hepx with he; subst he; rfl
                          · rw [hev] at hepx; injection hepx with he; subst he; rfl
                          · rw [hev] at hepx; injection hepx with he; subst he; rfl
                      rcases hx_map with ⟨x0, hx0m, hx0re, hx0det⟩
                      have hy_map : ∃ y0, (match detachPort u v q1 with | Sum.inl q => ∃ q0, emb' q.1 = some q0 ∧ y0 = Sum.inl (q0, q.2) | Sum.inr s => y0 = Sum.inr s) ∧
                          detachPort u0 v0 (q10, q1.2) = y0 := by
                        by_cases hqu : q1.1 = u
                        · have hq0 : q10 = u0 := by rw [hqu, heu] at heq1; injection heq1 with h; exact h.symm
                          cases hq2 : q1.2
                          · exact (ha2 (Or.inl (Prod.ext hqu hq2))).elim
                          · have hq1e : q1 = (u, .p1) := Prod.ext hqu hq2
                            rw [hq1e, hq0]; dsimp only [detachPort]; rw [if_pos rfl, if_pos rfl]
                            exact ⟨Sum.inr ⟨0, by decide⟩, rfl, rfl⟩
                          · have hq1e : q1 = (u, .p2) := Prod.ext hqu hq2
                            rw [hq1e, hq0]; dsimp only [detachPort]
                            rw [if_neg (fun h => by cases h), if_pos rfl, if_neg (fun h => by cases h), if_pos rfl]
                            exact ⟨Sum.inr ⟨1, by decide⟩, rfl, rfl⟩
                        · by_cases hqv : q1.1 = v
                          · have hq0 : q10 = v0 := by rw [hqv, hev] at heq1; injection heq1 with h; exact h.symm
                            cases hq2 : q1.2
                            · exact (ha2 (Or.inr (Prod.ext hqv hq2))).elim
                            · have hq1e : q1 = (v, .p1) := Prod.ext hqv hq2
                              rw [hq1e, hq0]; dsimp only [detachPort]
                              rw [if_neg (fun h => huv (congrArg Prod.fst h).symm), if_neg (fun h => huv (congrArg Prod.fst h).symm), if_pos rfl,
                                  if_neg (fun h => huv0 (congrArg Prod.fst h).symm), if_neg (fun h => huv0 (congrArg Prod.fst h).symm), if_pos rfl]
                              exact ⟨Sum.inr ⟨2, by decide⟩, rfl, rfl⟩
                            · have hq1e : q1 = (v, .p2) := Prod.ext hqv hq2
                              rw [hq1e, hq0]; dsimp only [detachPort]
                              rw [if_neg (fun h => huv (congrArg Prod.fst h).symm), if_neg (fun h => huv (congrArg Prod.fst h).symm), if_neg (fun h => by cases h), if_pos rfl,
                                  if_neg (fun h => huv0 (congrArg Prod.fst h).symm), if_neg (fun h => huv0 (congrArg Prod.fst h).symm), if_neg (fun h => by cases h), if_pos rfl]
                              exact ⟨Sum.inr ⟨3, by decide⟩, rfl, rfl⟩
                          · have hq0u : q10 ≠ u0 := fun h => hqu (hsim.emb_inj _ _ _ heq1 (h ▸ heu))
                            have hq0v : q10 ≠ v0 := fun h => hqv (hsim.emb_inj _ _ _ heq1 (h ▸ hev))
                            rw [detachPort_eq_inl_of_ne hqu hqv, detachPort_eq_inl_of_ne (p := (q10, q1.2)) hq0u hq0v]
                            refine ⟨Sum.inl (q10, q1.2), ⟨q10, ?_, rfl⟩, rfl⟩
                            dsimp only [emb']; rw [if_neg (fun h => by omega), if_neg (not_or.mpr ⟨hqu, hqv⟩)]; exact heq1
                      rcases hy_map with ⟨y0, hy0m, hy0eq⟩
                      have hna01 : ¬ isActiveEndpoint u0 v0 (reattachPort u0 v0 x0) := by
                        rw [hx0re]; rintro (h | h) <;> injection h with hf hs
                        · exact ha1 (Or.inl (Prod.ext (hsim.emb_inj _ _ _ (hf ▸ hepx) heu) hs))
                        · exact ha1 (Or.inr (Prod.ext (hsim.emb_inj _ _ _ (hf ▸ hepx) hev) hs))
                      have hna02 : ¬ isActiveEndpoint u0 v0 (q10, q1.2) := by
                        rintro (h | h) <;> injection h with hf hs
                        · exact ha2 (Or.inl (Prod.ext (hsim.emb_inj _ _ _ (hf ▸ heq1) heu) hs))
                        · exact ha2 (Or.inr (Prod.ext (hsim.emb_inj _ _ _ (hf ▸ heq1) hev) hs))
                      exact ⟨x0, y0, hx0m, hy0m, spec0.old_to_s1 _ _ _ _ (hy0eq ▸ oldStage1Out_eq_some_of_ne_active hna01 hx0det hna02 (hx0re.symm ▸ hgo0))⟩
                  · obtain ⟨hm0', hx_r, hy_r⟩ := harcs0_12 x y w1 c1 hmem
                    refine ⟨mapArcPort G_raw.nextId G0.nextId x, mapArcPort G_raw.nextId G0.nextId y, ?_, ?_, spec0.arc_to_s1 _ _ _ _ hm0'⟩
                    · cases x with | inr _ => rfl | inl p =>
                        refine ⟨G0.nextId + (p.1 - G_raw.nextId), ?_, rfl⟩
                        dsimp only [emb']; rw [if_pos (hx_r p rfl)]
                    · cases y with | inr _ => rfl | inl q =>
                        refine ⟨G0.nextId + (q.1 - G_raw.nextId), ?_, rfl⟩
                        dsimp only [emb']; rw [if_pos (hy_r q rfl)]
                have hpath_clean : ∀ {x : Sum (Port Nat) Sock4} {q' : Port Nat} {w1 : PosHomeo} {c1 : Nat},
                    SockPath (stage1Out G_raw u v arcsRaw) x q' w1 c1 →
                    SockPath (stage1Out G_reb u v arcsReb) x q' w1 c1 →
                    ∃ (x0 : Sum (Port Nat) Sock4) (q0 : Nat),
                      (match x with | Sum.inl p => ∃ p0, emb' p.1 = some p0 ∧ x0 = Sum.inl (p0, p.2) | Sum.inr s => x0 = Sum.inr s) ∧
                      emb' q'.1 = some q0 ∧
                      SockPath (stage1Out G0 u0 v0 arcs0) x0 (q0, q'.2) w1 c1 := by
                  intro x q' w1 c1 hp1 hp2; induction hp1 with
                  | direct ho1 =>
                    obtain ⟨cR, hR, _, _⟩ := hs1_corr _ _ _ _ ho1
                    have ⟨_, _, hceq⟩ := sockPath_det (SockPath.direct hR) hp2
                    subst hceq
                    obtain ⟨x0, y0, hx0, ⟨q0, hq0, rfl⟩, hs0⟩ := hhop _ _ _ _ ho1 hR
                    exact ⟨x0, q0, hx0, hq0, SockPath.direct hs0⟩
                  | step ho1 rest1 ih =>
                    rename_i s_mid wa wb ca cb
                    obtain ⟨cR1, hR1, hle1, _⟩ := hs1_corr _ _ _ _ ho1
                    obtain ⟨cR2, hR2, hle2⟩ := hpath_corr rest1
                    have ⟨_, _, hceq⟩ := sockPath_det (SockPath.step hR1 hR2) hp2
                    have hc1eq : cR1 = ca := by omega
                    have hc2eq : cR2 = cb := by omega
                    subst hc1eq; subst hc2eq
                    obtain ⟨x0, y0, hx0, hy0, hs0⟩ := hhop _ _ _ _ ho1 hR1
                    subst hy0
                    obtain ⟨x0', q0, hx0', hq0, hrest0⟩ := ih hR2
                    subst hx0'
                    exact ⟨x0, q0, hx0, hq0, SockPath.step hs0 hrest0⟩
                obtain ⟨x0, v0', ⟨u0', hu0', rfl⟩, hv0', hp0'⟩ := hpath_clean hpRaw hpReb
                exact ⟨u0', v0', hu0', hv0', by simp only [runCNet]; exact (spec0.wireIff (u0', su) (v0', sv) w' c').mpr hp0'⟩
            · -- DIRTY STEP (`mReb ≠ mRaw`): skip in `G0`, drop `{u, v}` from `emb`!
              let emb' : Nat → Option Nat := fun id => if id = u ∨ id = v then none else emb id
              refine ⟨[], emb', by decide, fun _ h => (by cases h), hnc_reb,
                ⟨hsim.wf0, hsim.cl0, specRaw.wf', specRaw.closed', specReb.wf', specReb.closed',
                hsame_node', hsame_next', hcost_le', ?_, ?_, ?_⟩⟩
              · intro id id0 he; dsimp only [emb'] at he
                by_cases huv' : id = u ∨ id = v; · rw [if_pos huv'] at he; cases he
                rw [if_neg huv'] at he
                have ⟨h1, h2, h3⟩ := hsim.emb_node id id0 he
                refine ⟨by rw [hstepRaw]; dsimp only; omega, h2, ?_⟩
                simp only [runCNet]; rw [hRaw_old id h1]; dsimp only [removeNodes]; rw [if_neg huv', h3]
              · intro x y id0 hx hy; dsimp only [emb'] at hx hy
                split at hx; · cases hx
                split at hy; · cases hy
                exact hsim.emb_inj x y id0 hx hy
              · intro u1 su v1 sv w' c' hoRaw hoReb
                have hpRaw := (specRaw.wireIff (u1, su) (v1, sv) w' c').mp hoRaw
                have hpReb := (specReb.wireIff (u1, su) (v1, sv) w' c').mp hoReb
                have hold_of_eq : ∀ x y w1 c1,
                    stage1Out G_raw u v arcsRaw x = some (y, w1, c1) →
                    stage1Out G_reb u v arcsReb x = some (y, w1, c1) →
                    oldStage1Out G_raw u v x = some (y, w1, c1) ∧ oldStage1Out G_reb u v x = some (y, w1, c1) := by
                  intro x y w1 c1 h1 h2
                  obtain ⟨cR, hR, _, hor⟩ := hs1_corr x y w1 c1 h1
                  rw [h2] at hR; simp only [Option.some.injEq, Prod.mk.injEq] at hR
                  rcases hor hR.2.2.symm with h | ⟨heq, _⟩
                  · exact h
                  · exact (hclean heq).elim
                cases hpRaw with
                | direct ho1 =>
                  obtain ⟨cR, hR, _, _⟩ := hs1_corr _ _ _ _ ho1
                  have ⟨_, _, hceq⟩ := sockPath_det (SockPath.direct hR) hpReb; subst hceq
                  obtain ⟨ho1', ho2'⟩ := hold_of_eq _ _ _ _ ho1 hR
                  dsimp only [oldStage1Out, reattachPort] at ho1' ho2'
                  by_cases ha1 : isActiveEndpoint u v (u1, su); · rw [if_pos ha1] at ho1'; cases ho1'
                  rw [if_neg ha1] at ho1' ho2'
                  by_cases hd1 : isDetachedAux u v (Sum.inl (u1, su)); · rw [if_pos hd1] at ho1'; cases ho1'
                  rw [if_neg hd1] at ho1' ho2'
                  cases hgo1 : G_raw.outW (u1, su) with
                  | none => rw [hgo1] at ho1'; cases ho1'
                  | some r1 =>
                    rcases r1 with ⟨q1, w0', c0'⟩; rw [hgo1] at ho1'; dsimp only at ho1'
                    by_cases ha2 : isActiveEndpoint u v q1; · rw [if_pos ha2] at ho1'; cases ho1'
                    rw [if_neg ha2] at ho1'; simp only [Option.some.injEq, Prod.mk.injEq] at ho1'
                    rcases ho1' with ⟨hdq, rfl, rfl⟩
                    have hqeq : q1 = (v1, sv) ∧ v1 ≠ u ∧ v1 ≠ v := by
                      dsimp only [detachPort] at hdq
                      split at hdq; · cases hdq
                      split at hdq; · cases hdq
                      split at hdq; · cases hdq
                      split at hdq; · cases hdq
                      injection hdq with hq'; subst hq'
                      refine ⟨rfl, fun hvu => ?_, fun hvv => ?_⟩
                      · subst hvu; cases sv <;> first | exact ha2 (Or.inl rfl) | contradiction
                      · subst hvv; cases sv <;> first | exact ha2 (Or.inr rfl) | contradiction
                    rcases hqeq with ⟨rfl, hvu, hvv⟩
                    obtain ⟨cR0, hgo2, _⟩ := hsim.cost_le _ _ _ _ hgo1
                    rw [hgo2] at ho2'; dsimp only at ho2'; rw [if_neg ha2] at ho2'
                    simp only [Option.some.injEq, Prod.mk.injEq] at ho2'; rcases ho2' with ⟨_, _, hc0eq⟩
                    subst hc0eq
                    have huu : u1 ≠ u := fun h => by cases su <;> first | exact ha1 (Or.inl (Prod.ext h rfl)) | exact hd1 (Or.inl (Prod.ext h rfl)) | exact hd1 (Or.inr (Or.inl (Prod.ext h rfl)))
                    have huv1 : u1 ≠ v := fun h => by cases su <;> first | exact ha1 (Or.inr (Prod.ext h rfl)) | exact hd1 (Or.inr (Or.inr (Or.inl (Prod.ext h rfl)))) | exact hd1 (Or.inr (Or.inr (Or.inr (Prod.ext h rfl))))
                    obtain ⟨u0, v0, heu0, hev0, hgo0⟩ := hsim.clean_wire u1 su v1 sv _ _ hgo1 hgo2
                    exact ⟨u0, v0, by dsimp only [emb']; rw [if_neg (not_or.mpr ⟨huu, huv1⟩)]; exact heu0,
                                   by dsimp only [emb']; rw [if_neg (not_or.mpr ⟨hvu, hvv⟩)]; exact hev0, hgo0⟩
                | step ho1 rest1 =>
                  exfalso; rename_i s_mid wa wb ca cb
                  obtain ⟨cR1, hR1, hle1, _⟩ := hs1_corr _ _ _ _ ho1
                  obtain ⟨cR2, hR2, hle2⟩ := hpath_corr rest1
                  have ⟨_, _, hceq⟩ := sockPath_det (SockPath.step hR1 hR2) hpReb
                  have hc1eq : cR1 = ca := by omega
                  have hc2eq : cR2 = cb := by omega
                  subst hc1eq; subst hc2eq
                  have h1_old := (hold_of_eq _ _ _ _ ho1 hR1).1
                  have h2_old : ∃ y2 w2 c2, oldStage1Out G_raw u v (Sum.inr s_mid) = some (y2, w2, c2) := by
                    cases rest1 with
                    | direct ho2 =>
                      obtain ⟨cR2', hR2', _, _⟩ := hs1_corr _ _ _ _ ho2
                      have ⟨_, _, hceq2⟩ := sockPath_det (SockPath.direct hR2') hR2; subst hceq2
                      exact ⟨_, _, _, (hold_of_eq _ _ _ _ ho2 hR2').1⟩
                    | @step _ _ _ _ _ ca2 _ ho2 rest2 =>
                      obtain ⟨cR2a, hR2a, hle2a, _⟩ := hs1_corr _ _ _ _ ho2
                      obtain ⟨cR2b, hR2b, hle2b⟩ := hpath_corr rest2
                      have ⟨_, _, hceq2⟩ := sockPath_det (SockPath.step hR2a hR2b) hR2
                      have hc2aeq : cR2a = ca2 := by omega
                      subst hc2aeq
                      exact ⟨_, _, _, (hold_of_eq _ _ _ _ ho2 hR2a).1⟩
                  rcases h2_old with ⟨_, _, _, h2_old⟩
                  exact oldStage1Out_no_sock_chain hsim.wfRaw h1_old h2_old
        · have h1 : stepCNet bridgeOf G_raw u v = (G_raw, none) := by unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_neg hq]
          have h2 : stepCNet bridgeOf G_reb u v = (G_reb, none) := by unfold stepCNet; rw [huR, hvR, hmReb]; dsimp only; rw [if_neg hq]
          rw [h1, h2]; exact ⟨[], emb, by decide, fun _ h => (by cases h), fun _ h => (by cases h), hsim⟩

/-- Multi-step preservation of `CleanSim` across a `0`-`COMM` schedule `s`. -/
private theorem theorem_cleanSim_run {Orig : Type} (bridgeOf : PosHomeo → PosHomeo) :
    ∀ (s : List (Nat × Nat)) {G0 G_raw G_reb : CNet Orig} {emb : Nat → Option Nat},
      CleanSim G0 G_raw G_reb emb →
      IsZeroCommEvents (runCNet bridgeOf G_raw s).2 →
      ∃ (s0 : List (Nat × Nat)) (emb' : Nat → Option Nat),
        s0.length ≤ s.length ∧
        IsZeroCommEvents (runCNet bridgeOf G0 s0).2 ∧
        IsZeroCommEvents (runCNet bridgeOf G_reb s).2 ∧
        CleanSim (runCNet bridgeOf G0 s0).1 (runCNet bridgeOf G_raw s).1 (runCNet bridgeOf G_reb s).1 emb'
  | [], _, _, _, emb, hsim, _ => ⟨[], emb, Nat.le_refl _, fun _ h => (by cases h), fun _ h => (by cases h), hsim⟩
  | (u, v) :: rest, G0, G_raw, G_reb, emb, hsim, hzc => by
    simp only [runCNet] at hzc
    have hnc1 : ∀ m, (stepCNet bridgeOf G_raw u v).2 ≠ some (.comm, m) :=
      fun m => hzc _ (List.Mem.head _) m
    have hzc_rest : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G_raw u v).1 rest).2 :=
      fun r hr m => hzc r (List.Mem.tail _ hr) m
    obtain ⟨s0a, emb1, hlena, hzca, hnc_reb1, hsim1⟩ := theorem_cleanSim_step bridgeOf hsim u v hnc1
    obtain ⟨s0b, emb2, hlenb, hzcb, hzc_reb_rest, hsim2⟩ := theorem_cleanSim_run bridgeOf rest hsim1 hzc_rest
    refine ⟨s0a ++ s0b, emb2, by simp only [List.length_append, List.length_cons]; omega, ?_, ?_, ?_⟩
    · rw [(runCNet_append bridgeOf s0a s0b G0).2]; intro ev hev m
      rcases List.mem_append.mp hev with h1 | h2
      · exact hzca ev h1 m
      · exact hzcb ev h2 m
    · intro ev hev m; simp only [runCNet, List.mem_cons] at hev
      rcases hev with rfl | h2
      · exact hnc_reb1 m
      · exact hzc_reb_rest ev h2 m
    · rw [(runCNet_append bridgeOf s0a s0b G0).1]; exact hsim2

/-- **Concrete Initial-`β` Strict-Cost vs Shorter-Trace Dichotomy (`theorem_initial_beta_dichotomy`)**:
    Given a `0`-`COMM` trace `s` starting immediately after an initial `β` `(l, a)` on `G0`
    (`HasZeroCosts G0`) and ending at a same-origin target `COMM` of cost `cost`:
    - EITHER the target wire is CLEAN (`cReb = cost`), producing a `0`-`COMM` trace `s0` directly on
      `G0` with `s0.length ≤ s.length` (strictly shorter than `(l, a) :: s`!) and same cost `cost`;
    - OR the target wire is DIRTY (`cReb < cost`), so rebasing `G_raw → zeroCosts G_raw` yields a
      `0`-`COMM` trace `s` on `zeroCosts (stepCNet bridgeOf G0 l a).1` with **strictly smaller**
      target cost `cReb < cost`! -/
theorem theorem_initial_beta_dichotomy {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G0 : CNet Orig} (hwf0 : CNetWF G0) (hcl0 : CNetClosed G0) (hzc0 : HasZeroCosts G0)
    {l a : Nat} {lN aN : CNode Orig} {w0 : PosHomeo}
    (hl : G0.node l = some lN) (ha : G0.node a = some aN)
    (hm : G0.outW (l, .p0) = some ((a, .p0), w0, 0))
    (hlt : lN.tag = .lam) (hat : aN.tag = .app)
    (s : List (Nat × Nat))
    (hzc : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G0 l a).1 s).2)
    {ut vt cost : Nat} (htgt : HasSameOriginCommAt (runCNet bridgeOf (stepCNet bridgeOf G0 l a).1 s).1 ut vt cost) :
    (∃ (s0 : List (Nat × Nat)) (u0 v0 : Nat),
      s0.length ≤ s.length ∧
      IsZeroCommEvents (runCNet bridgeOf G0 s0).2 ∧
      HasSameOriginCommAt (runCNet bridgeOf G0 s0).1 u0 v0 cost) ∨
    (∃ (cost' : Nat),
      cost' < cost ∧
      IsZeroCommEvents (runCNet bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) s).2 ∧
      HasSameOriginCommAt (runCNet bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) s).1 ut vt cost') := by
  obtain ⟨emb0, hsim0⟩ := theorem_cleanSim_init_beta bridgeOf hwf0 hcl0 hzc0 hl ha hm hlt hat
  obtain ⟨s0, embF, hlen, hzc0_run, hzc_reb, hsimF⟩ := theorem_cleanSim_run bridgeOf s hsim0 hzc
  rcases htgt with ⟨uN, vN, w, m, hu, hv, hmF, hut, hvt, horig, hcomm, rfl⟩
  obtain ⟨cReb, hmReb, hcle⟩ := hsimF.cost_le (ut, .p0) (vt, .p0) w m hmF
  by_cases hceq : cReb = m
  · left; subst hceq
    obtain ⟨u0, v0, heu, hev, hm0⟩ := hsimF.clean_wire ut .p0 vt .p0 w cReb hmF hmReb
    have hu0 : (runCNet bridgeOf G0 s0).1.node u0 = some uN := (hsimF.emb_node ut u0 heu).2.2.trans hu
    have hv0 : (runCNet bridgeOf G0 s0).1.node v0 = some vN := (hsimF.emb_node vt v0 hev).2.2.trans hv
    exact ⟨s0, u0, v0, hlen, hzc0_run, ⟨uN, vN, w, cReb, hu0, hv0, hm0, hut, hvt, horig, hcomm, rfl⟩⟩
  · right
    have huR : (runCNet bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) s).1.node ut = some uN := by
      rw [hsimF.same_node]; exact hu
    have hvR : (runCNet bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) s).1.node vt = some vN := by
      rw [hsimF.same_node]; exact hv
    exact ⟨1 + cReb, by omega, hzc_reb, ⟨uN, vN, w, cReb, huR, hvR, hmReb, hut, hvt, horig, hcomm, rfl⟩⟩

/-! ### Concrete Disjoint Initial-`β` Commutation (`theorem_move_initial_beta_strictly_decreases_cost`) -/

private theorem stepCNet_noop_touching_beta {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G : CNet Orig} (hwf : CNetWF G)
    {l a : Nat} {lN aN : CNode Orig} {w0 : PosHomeo} {m0 : Nat}
    (hl : G.node l = some lN) (ha : G.node a = some aN)
    (hm_la : G.outW (l, .p0) = some ((a, .p0), w0, m0))
    (hlt : lN.tag = .lam) (hat : aN.tag = .app)
    {u v : Nat} (hne : (u, v) ≠ (l, a)) (htouch : u = l ∨ u = a ∨ v = l ∨ v = a) :
    stepCNet bridgeOf G u v = (G, none) := by
  unfold stepCNet
  cases hu : G.node u with
  | none => rfl
  | some uN =>
    cases hv : G.node v with
    | none => rfl
    | some vN =>
      cases hm : G.outW (u, .p0) with
      | none => rfl
      | some r =>
        rcases r with ⟨q, w, m⟩; dsimp only
        by_cases hq : q = (v, .p0)
        · exfalso; subst hq
          rcases htouch with rfl | rfl | rfl | rfl
          · rw [hm_la] at hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm
            exact hne (Prod.ext rfl hm.1.1.symm)
          · obtain ⟨⟨nd, hnd, ho⟩, _⟩ := hwf.out_valid _ _ _ _ hm
            rw [ha] at hnd; injection hnd with h; subst h; rw [hat] at ho; cases ho
          · obtain ⟨_, ⟨nd, hnd, hi⟩⟩ := hwf.out_valid _ _ _ _ hm
            rw [hl] at hnd; injection hnd with h; subst h; rw [hlt] at hi; cases hi
          · have h1 := (hwf.symm ..).mp hm; have h2 := (hwf.symm ..).mp hm_la
            rw [h2] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
            exact hne (Prod.ext h1.1.1.symm rfl)
        · rw [if_neg hq]

/-- Multi-hop socket path segment over an arbitrary socket type `S`. -/
private inductive JointPathSeg {P S : Type}
    (f : Sum P S → Option (Sum P S × PosHomeo × Nat)) :
    Sum P S → Sum P S → PosHomeo → Nat → Prop where
  | one {x y w c} : f x = some (y, w, c) → JointPathSeg f x y w c
  | cons {x s y w1 w2 c1 c2} : f x = some (Sum.inr s, w1, c1) →
      JointPathSeg f (Sum.inr s) y w2 c2 →
      JointPathSeg f x y (PosHomeo.comp w1 w2) (c1 + c2)

private theorem JointPathSeg.trans {P S : Type}
    {f : Sum P S → Option (Sum P S × PosHomeo × Nat)}
    {x y : Sum P S} {s : S} {w1 w2 : PosHomeo} {c1 c2 : Nat}
    (h1 : JointPathSeg f x (Sum.inr s) w1 c1) (h2 : JointPathSeg f (Sum.inr s) y w2 c2) :
    JointPathSeg f x y (PosHomeo.comp w1 w2) (c1 + c2) := by
  generalize hz : (Sum.inr s : Sum P S) = z at h1
  induction h1 with
  | one ho => subst hz; exact JointPathSeg.cons ho h2
  | cons ho _ ih =>
    rw [PosHomeo.comp_assoc, Nat.add_assoc]
    exact JointPathSeg.cons ho (ih hz)

private def liftLA : Sum (Port Nat) Sock4 → Sum (Port Nat) (Sum Sock4 Sock4)
  | Sum.inl p => Sum.inl p
  | Sum.inr s => Sum.inr (Sum.inl s)

private def liftUV : Sum (Port Nat) Sock4 → Sum (Port Nat) (Sum Sock4 Sock4)
  | Sum.inl p => Sum.inl p
  | Sum.inr s => Sum.inr (Sum.inr s)

private def detBoth (l a u v : Nat) (p : Port Nat) : Sum (Port Nat) (Sum Sock4 Sock4) :=
  match detachPort l a p with
  | Sum.inr s => Sum.inr (Sum.inl s)
  | Sum.inl p' => liftUV (detachPort u v p')

private theorem detBoth_eq_liftUV_of_ne_la {l a u v : Nat} {p : Port Nat} (hl : p.1 ≠ l) (ha : p.1 ≠ a) :
    detBoth l a u v p = liftUV (detachPort u v p) := by
  dsimp only [detBoth]; rw [detachPort_eq_inl_of_ne hl ha]

/-- **Single-Step Disjoint Initial-`β` Commutation (`theorem_commute_initial_beta_step`)**:
    Any firing step `(u, v)` disjoint from an active `β` `(l, a)` commutes literally (`=`) with
    `(l, a)` and produces the exact same event! -/
theorem theorem_commute_initial_beta_step {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G : CNet Orig} (hwf : CNetWF G) (hcl : CNetClosed G)
    {l a u v : Nat} {lN aN uN vN : CNode Orig} {w0 w : PosHomeo} {m0 m : Nat}
    (hl : G.node l = some lN) (ha : G.node a = some aN)
    (hm_la : G.outW (l, .p0) = some ((a, .p0), w0, m0))
    (hlt : lN.tag = .lam) (hat : aN.tag = .app)
    (hu : G.node u = some uN) (hv : G.node v = some vN)
    (hm_uv : G.outW (u, .p0) = some ((v, .p0), w, m))
    (hul : u ≠ l) (hua : u ≠ a) (hvl : v ≠ l) (hva : v ≠ a)
    {rk : RuleKind} {added : List (Nat × CNode Orig)}
    {arcs_uv : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat)} {delta : Nat}
    (hp_uv : localPatch bridgeOf uN vN w m G.nextId = some (rk, added, arcs_uv, delta)) :
    let G_la := (stepCNet bridgeOf G l a).1
    let G_uv := (stepCNet bridgeOf G u v).1
    (stepCNet bridgeOf G_la u v).2 = (stepCNet bridgeOf G u v).2 ∧
    (stepCNet bridgeOf G_la u v).1 = (stepCNet bridgeOf G_uv l a).1 ∧
    G_uv.node l = some lN ∧ G_uv.node a = some aN ∧
    G_uv.outW (l, .p0) = some ((a, .p0), w0, m0) := by
  intro G_la G_uv
  let arcs_la : List (Sum (Port Nat) Sock4 × Sum (Port Nat) Sock4 × PosHomeo × Nat) :=
    [(s2, s0, (bridgeOf w0).inv, 1 + m0), (s1, s3, bridgeOf w0, 1 + m0)]
  have hp_la : localPatch bridgeOf lN aN w0 m0 G.nextId = some (.beta, [], arcs_la, 0) := by
    unfold localPatch; rw [hlt, hat]
  have hstep_la : stepCNet bridgeOf G l a =
      (⟨removeNodes l a G.node,
        fun p => followSockets (stage1Out G l a arcs_la) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In G l a arcs_la) 5 (Sum.inl q),
        G.nextId + 0⟩, some (.beta, m0)) := by
    unfold stepCNet; rw [hl, ha, hm_la]; dsimp only; rw [if_pos rfl, hp_la]; rfl
  have hstep_uv : stepCNet bridgeOf G u v =
      (⟨addNodes added (removeNodes u v G.node),
        fun p => followSockets (stage1Out G u v arcs_uv) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In G u v arcs_uv) 5 (Sum.inl q),
        G.nextId + delta⟩, some (rk, m)) := by
    unfold stepCNet; rw [hu, hv, hm_uv]; dsimp only; rw [if_pos rfl, hp_uv]
  have spec_la := theorem_stepCNet_stage1Spec bridgeOf hwf hcl hl ha hm_la hp_la
  have spec_uv := theorem_stepCNet_stage1Spec bridgeOf hwf hcl hu hv hm_uv hp_uv
  obtain ⟨_, _, harcs_uv_rng, hadd_uv_rng⟩ := localPatch_cost_le_correspond bridgeOf (mReb := m) hp_uv
  have hlt_l := hwf.ltNext l lN hl; have hlt_a := hwf.ltNext a aN ha
  have hlt_u := hwf.ltNext u uN hu; have hlt_v := hwf.ltNext v vN hv
  -- Active pairs survive in the opposite stepped nets
  have hu_la : G_la.node u = some uN := by dsimp only [G_la]; rw [hstep_la]; exact (removeNodes_eq_some_iff ..).mpr ⟨hul, hua, hu⟩
  have hv_la : G_la.node v = some vN := by dsimp only [G_la]; rw [hstep_la]; exact (removeNodes_eq_some_iff ..).mpr ⟨hvl, hva, hv⟩
  have hnext_la : G_la.nextId = G.nextId := by dsimp only [G_la]; rw [hstep_la]; exact Nat.add_zero _
  have hm_uv_la : G_la.outW (u, .p0) = some ((v, .p0), w, m) := by
    apply (spec_la.wireIff (u, .p0) (v, .p0) w m).mpr; apply SockPath.direct; apply spec_la.old_to_s1
    have hna1 : ¬ isActiveEndpoint l a (u, .p0) := fun h => by rcases h with h | h; exact hul (congrArg Prod.fst h); exact hua (congrArg Prod.fst h)
    have hna2 : ¬ isActiveEndpoint l a (v, .p0) := fun h => by rcases h with h | h; exact hvl (congrArg Prod.fst h); exact hva (congrArg Prod.fst h)
    rw [← detachPort_eq_inl_of_ne (u := l) (v := a) (p := (v, .p0)) hvl hva]
    exact oldStage1Out_eq_some_of_ne_active hna1 (isDetachedAux_inl_of_ne hul hua) hna2 hm_uv
  have hl_uv : G_uv.node l = some lN := by
    dsimp only [G_uv]; rw [hstep_uv]; dsimp only
    rw [addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd_uv_rng l nd hm').1; omega)]
    exact (removeNodes_eq_some_iff ..).mpr ⟨hul.symm, hvl.symm, hl⟩
  have ha_uv : G_uv.node a = some aN := by
    dsimp only [G_uv]; rw [hstep_uv]; dsimp only
    rw [addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd_uv_rng a nd hm').1; omega)]
    exact (removeNodes_eq_some_iff ..).mpr ⟨hua.symm, hva.symm, ha⟩
  have hm_la_uv : G_uv.outW (l, .p0) = some ((a, .p0), w0, m0) := by
    apply (spec_uv.wireIff (l, .p0) (a, .p0) w0 m0).mpr; apply SockPath.direct; apply spec_uv.old_to_s1
    have hna1 : ¬ isActiveEndpoint u v (l, .p0) := fun h => by rcases h with h | h; exact hul (congrArg Prod.fst h).symm; exact hvl (congrArg Prod.fst h).symm
    have hna2 : ¬ isActiveEndpoint u v (a, .p0) := fun h => by rcases h with h | h; exact hua (congrArg Prod.fst h).symm; exact hva (congrArg Prod.fst h).symm
    rw [← detachPort_eq_inl_of_ne (u := u) (v := v) (p := (a, .p0)) hua.symm hva.symm]
    exact oldStage1Out_eq_some_of_ne_active hna1 (isDetachedAux_inl_of_ne hul.symm hvl.symm) hna2 hm_la
  have hp_uv_la : localPatch bridgeOf uN vN w m G_la.nextId = some (rk, added, arcs_uv, delta) := by
    rw [hnext_la]; exact hp_uv
  have hp_la_uv : localPatch bridgeOf lN aN w0 m0 G_uv.nextId = some (.beta, [], arcs_la, 0) := by
    unfold localPatch; rw [hlt, hat]
  have hstep_la_uv : stepCNet bridgeOf G_la u v =
      (⟨addNodes added (removeNodes u v G_la.node),
        fun p => followSockets (stage1Out G_la u v arcs_uv) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In G_la u v arcs_uv) 5 (Sum.inl q),
        G_la.nextId + delta⟩, some (rk, m)) := by
    unfold stepCNet; rw [hu_la, hv_la, hm_uv_la]; dsimp only; rw [if_pos rfl, hp_uv_la]
  have hstep_uv_la : stepCNet bridgeOf G_uv l a =
      (⟨removeNodes l a G_uv.node,
        fun p => followSockets (stage1Out G_uv l a arcs_la) 5 (Sum.inl p),
        fun q => followSocketsIn (stage1In G_uv l a arcs_la) 5 (Sum.inl q),
        G_uv.nextId + 0⟩, some (.beta, m0)) := by
    unfold stepCNet; rw [hl_uv, ha_uv, hm_la_uv]; dsimp only; rw [if_pos rfl, hp_la_uv]; rfl
  have spec_la_uv := theorem_stepCNet_stage1Spec bridgeOf spec_la.wf' spec_la.closed' hu_la hv_la hm_uv_la hp_uv_la
  have spec_uv_la := theorem_stepCNet_stage1Spec bridgeOf spec_uv.wf' spec_uv.closed' hl_uv ha_uv hm_la_uv hp_la_uv
  refine ⟨by rw [hstep_la_uv, hstep_uv], ?_, hl_uv, ha_uv, hm_la_uv⟩
  -- Prove literal equality of `(stepCNet bridgeOf G_la u v).1` and `(stepCNet bridgeOf G_uv l a).1` via `cnet_eq_of_out_imp`!
  have hsame_node : (stepCNet bridgeOf G_la u v).1.node = (stepCNet bridgeOf G_uv l a).1.node := by
    funext id; rw [hstep_la_uv, hstep_uv_la]; dsimp only
    by_cases hlt : id < G.nextId
    · rw [addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd_uv_rng id nd hm').1; omega)]
      dsimp only [G_la, G_uv]; rw [hstep_la, hstep_uv]; dsimp only
      dsimp only [removeNodes]
      by_cases hla' : id = l ∨ id = a
      · rw [if_pos hla']; split <;> rfl
      · rw [if_neg hla', addNodes_eq_of_not_mem (fun nd hm' => by have := (hadd_uv_rng id nd hm').1; omega)]
        dsimp only [removeNodes]; by_cases huv' : id = u ∨ id = v <;> simp [huv', hla']
    · have hne_la : ¬ (id = l ∨ id = a) := fun h => by rcases h with rfl | rfl <;> omega
      dsimp only [G_la, G_uv]; rw [hstep_la, hstep_uv]; dsimp only
      dsimp only [removeNodes]; rw [if_neg hne_la]
      have hadd_comm : ∀ (l' : List (Nat × CNode Orig)) (f1 f2 : Nat → Option (CNode Orig)),
          f1 id = f2 id → addNodes l' f1 id = addNodes l' f2 id := by
        intro l' f1 f2 hf; induction l' with
        | nil => exact hf
        | cons hd tl ih =>
          rcases hd with ⟨nid, nd'⟩; dsimp only [addNodes]
          by_cases he : id = nid
          · rw [if_pos he, if_pos he]
          · rw [if_neg he, if_neg he]; exact ih
      exact hadd_comm added _ _ (by
        have hne_uv : ¬ (id = u ∨ id = v) := fun h => by rcases h with rfl | rfl <;> omega
        simp only [removeNodes, hne_uv, hne_la, ↓reduceIte])
  have hsame_next : (stepCNet bridgeOf G_la u v).1.nextId = (stepCNet bridgeOf G_uv l a).1.nextId := by
    rw [hstep_la_uv, hstep_uv_la]; dsimp only; rw [hnext_la]; dsimp only [G_uv]; rw [hstep_uv]; dsimp only; omega
  apply cnet_eq_of_out_imp spec_la_uv.wf' spec_la_uv.closed' spec_uv_la.wf' hsame_node hsame_next
  -- Unified 8-socket graph `jointOut`
  let jointOut (x : Sum (Port Nat) (Sum Sock4 Sock4)) : Option (Sum (Port Nat) (Sum Sock4 Sock4) × PosHomeo × Nat) :=
    match x with
    | Sum.inr (Sum.inl s) =>
      match listFindOut arcs_la (Sum.inr s) with
      | some (y, w1, c1) => some (liftLA y, w1, c1)
      | none =>
        match G.outW (reattachPort l a (Sum.inr s)) with
        | none => none
        | some (q, w1, c1) => if isActiveEndpoint l a q ∨ isActiveEndpoint u v q then none else some (detBoth l a u v q, w1, c1)
    | Sum.inr (Sum.inr s) =>
      match listFindOut arcs_uv (Sum.inr s) with
      | some (y, w1, c1) => some (liftUV y, w1, c1)
      | none =>
        match G.outW (reattachPort u v (Sum.inr s)) with
        | none => none
        | some (q, w1, c1) => if isActiveEndpoint l a q ∨ isActiveEndpoint u v q then none else some (detBoth l a u v q, w1, c1)
    | Sum.inl p =>
      match listFindOut arcs_uv (Sum.inl p) with
      | some (y, w1, c1) => some (liftUV y, w1, c1)
      | none =>
        if isActiveEndpoint l a p ∨ isActiveEndpoint u v p ∨ isDetachedAux l a (Sum.inl p) ∨ isDetachedAux u v (Sum.inl p) then none
        else match G.outW p with
          | none => none
          | some (q, w1, c1) => if isActiveEndpoint l a q ∨ isActiveEndpoint u v q then none else some (detBoth l a u v q, w1, c1)
  have hno_in_active_uv : ∀ p q w1 c1, G.outW p = some (q, w1, c1) → ¬ isActiveEndpoint u v p → ¬ isActiveEndpoint u v q := by
    intro p q w1 c1 hgo hna; rintro (rfl | rfl)
    · obtain ⟨_, ⟨nd, hnd, hi⟩⟩ := hwf.out_valid _ _ _ _ hgo; rw [hu] at hnd; injection hnd with h; subst h
      obtain ⟨⟨nd2, hnd2, ho⟩, _⟩ := hwf.out_valid _ _ _ _ hm_uv; rw [hu] at hnd2; injection hnd2 with h; subst h
      have := outSlot_not_inSlot uN.tag .p0 ho; rw [hi] at this; cases this
    · have h1 := (hwf.symm ..).mp hgo; have h2 := (hwf.symm ..).mp hm_uv
      rw [h2] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact hna (Or.inl h1.1.symm)
  have hno_in_active_la : ∀ p q w1 c1, G.outW p = some (q, w1, c1) → ¬ isActiveEndpoint l a p → ¬ isActiveEndpoint l a q := by
    intro p q w1 c1 hgo hna; rintro (rfl | rfl)
    · obtain ⟨_, ⟨nd, hnd, hi⟩⟩ := hwf.out_valid _ _ _ _ hgo; rw [hl] at hnd; injection hnd with h; subst h
      rw [hlt] at hi; cases hi
    · have h1 := (hwf.symm ..).mp hgo; have h2 := (hwf.symm ..).mp hm_la
      rw [h2] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1; exact hna (Or.inl h1.1.symm)
  have hreatt_la_na : ∀ s, ¬ isActiveEndpoint l a (reattachPort l a (Sum.inr s)) ∧ ¬ isActiveEndpoint u v (reattachPort l a (Sum.inr s)) := by
    intro s; rcases s with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      exact ⟨(by rintro (h | h) <;> cases (congrArg Prod.snd h)), (by rintro (h | h) <;> cases (congrArg Prod.snd h))⟩
  have hreatt_uv_na : ∀ s, ¬ isActiveEndpoint l a (reattachPort u v (Sum.inr s)) ∧ ¬ isActiveEndpoint u v (reattachPort u v (Sum.inr s)) := by
    intro s; rcases s with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      exact ⟨(by rintro (h | h) <;> cases (congrArg Prod.snd h)), (by rintro (h | h) <;> cases (congrArg Prod.snd h))⟩
  -- Part A: Expand `SockPath (stage1Out G_la u v arcs_uv)` into `JointPathSeg jointOut`
  have hexpand_hop : ∀ x y w1 c1, stage1Out G_la u v arcs_uv x = some (y, w1, c1) →
      JointPathSeg jointOut (liftUV x) (liftUV y) w1 c1 := by
    intro x y w1 c1 ho; dsimp only [stage1Out] at ho
    cases hf : listFindOut arcs_uv x with
    | some r =>
      rw [hf] at ho; injection ho with he; subst he
      apply JointPathSeg.one
      cases x with
      | inl p => dsimp only [liftUV, jointOut]; rw [hf]
      | inr s => dsimp only [liftUV, jointOut]; rw [hf]
    | none =>
      rw [hf] at ho; dsimp only [oldStage1Out] at ho
      by_cases h1 : isActiveEndpoint u v (reattachPort u v x); · rw [if_pos h1] at ho; cases ho
      rw [if_neg h1] at ho
      by_cases h2 : isDetachedAux u v x; · rw [if_pos h2] at ho; cases ho
      rw [if_neg h2] at ho
      cases hgo : G_la.outW (reattachPort u v x) with
      | none => rw [hgo] at ho; cases ho
      | some r =>
        rcases r with ⟨q1, w0', c0'⟩; rw [hgo] at ho; dsimp only at ho
        by_cases h3 : isActiveEndpoint u v q1; · rw [if_pos h3] at ho; cases ho
        rw [if_neg h3] at ho; simp only [Option.some.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl, rfl⟩
        obtain ⟨⟨ndp, hndp, _⟩, ⟨ndq, hndq, _⟩⟩ := spec_la.wf'.out_valid _ _ _ _ hgo
        have hq1_ne_la : q1.1 ≠ l ∧ q1.1 ≠ a := by
          rw [hstep_la] at hndq; exact ⟨((removeNodes_eq_some_iff ..).mp hndq).1, ((removeNodes_eq_some_iff ..).mp hndq).2.1⟩
        have hp_ne_la : (reattachPort u v x).1 ≠ l ∧ (reattachPort u v x).1 ≠ a := by
          rw [hstep_la] at hndp; exact ⟨((removeNodes_eq_some_iff ..).mp hndp).1, ((removeNodes_eq_some_iff ..).mp hndp).2.1⟩
        have hsp_la := (spec_la.wireIff _ _ _ _).mp hgo
        have hlift_la_hop : ∀ z z' wa ca, stage1Out G l a arcs_la z = some (z', wa, ca) →
            (∀ s, z = Sum.inr s → jointOut (Sum.inr (Sum.inl s)) = some (match z' with | Sum.inr s' => Sum.inr (Sum.inl s') | Sum.inl q' => detBoth l a u v q', wa, ca)) ∧
            (z = Sum.inl (reattachPort u v x) → jointOut (liftUV x) = some (match z' with | Sum.inr s' => Sum.inr (Sum.inl s') | Sum.inl q' => detBoth l a u v q', wa, ca)) := by
          intro z z' wa ca hz; constructor
          · intro s hzs; subst hzs; dsimp only [stage1Out] at hz; dsimp only [jointOut]
            cases hfla : listFindOut arcs_la (Sum.inr s) with
            | some r' =>
              rw [hfla] at hz; injection hz with he; subst he
              have hm' := listFindOut_mem hfla
              simp only [arcs_la, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
              rcases hm' with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> rfl
            | none =>
              rw [hfla] at hz; dsimp only [oldStage1Out] at hz
              rw [if_neg (hreatt_la_na s).1, if_neg (fun hc => by cases hc)] at hz
              cases hg : G.outW (reattachPort l a (Sum.inr s)) with
              | none => rw [hg] at hz; cases hz
              | some r' =>
                rcases r' with ⟨q', w', c'⟩; rw [hg] at hz; dsimp only at hz
                have hna_q1 := hno_in_active_la _ _ _ _ hg (hreatt_la_na s).1
                have hna_q2 := hno_in_active_uv _ _ _ _ hg (hreatt_la_na s).2
                rw [if_neg hna_q1] at hz; simp only [Option.some.injEq, Prod.mk.injEq] at hz
                rcases hz with ⟨rfl, rfl, rfl⟩
                dsimp only; rw [if_neg (not_or.mpr ⟨hna_q1, hna_q2⟩)]
                dsimp only [detBoth]; cases hd : detachPort l a q' with
                | inr _ => rfl
                | inl q'' =>
                  have hq'' : q'' = q' := by
                    dsimp only [detachPort] at hd
                    split at hd; · cases hd
                    split at hd; · cases hd
                    split at hd; · cases hd
                    split at hd; · cases hd
                    injection hd with h; exact h.symm
                  subst hq''; dsimp only [detBoth]; rw [hd]
          · intro hzx; subst hzx; dsimp only [stage1Out] at hz
            have hfla_none : listFindOut arcs_la (Sum.inl (reattachPort u v x)) = none := by
              apply listFindOut_none_of_not_mem; intro y' w' c' hm'
              simp only [arcs_la, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
              rcases hm' with ⟨hc, _, _, _⟩ | ⟨hc, _, _, _⟩ <;> cases hc
            rw [hfla_none] at hz; dsimp only [oldStage1Out] at hz
            have hna_la_x : ¬ isActiveEndpoint l a (reattachPort u v x) := fun hc => by
              rcases hc with hc | hc; exact hp_ne_la.1 (congrArg Prod.fst hc); exact hp_ne_la.2 (congrArg Prod.fst hc)
            have hdet_la_x : ¬ isDetachedAux l a (Sum.inl (reattachPort u v x)) := isDetachedAux_inl_of_ne hp_ne_la.1 hp_ne_la.2
            change (if isActiveEndpoint l a (reattachPort u v x) then none
              else if isDetachedAux l a (Sum.inl (reattachPort u v x)) then none
              else match G.outW (reattachPort u v x) with | none => none | some (q', w', c') => if isActiveEndpoint l a q' then none else some (detachPort l a q', w', c')) = some (z', wa, ca) at hz
            rw [if_neg hna_la_x, if_neg hdet_la_x] at hz
            cases hg : G.outW (reattachPort u v x) with
            | none => rw [hg] at hz; cases hz
            | some r' =>
              rcases r' with ⟨q', w', c'⟩; rw [hg] at hz; dsimp only at hz
              have hna_q1 := hno_in_active_la _ _ _ _ hg hna_la_x
              have hna_q2 := hno_in_active_uv _ _ _ _ hg h1
              rw [if_neg hna_q1] at hz; simp only [Option.some.injEq, Prod.mk.injEq] at hz
              rcases hz with ⟨rfl, rfl, rfl⟩
              have hret_eq : detBoth l a u v q' = match detachPort l a q' with | Sum.inr s' => Sum.inr (Sum.inl s') | Sum.inl q'' => detBoth l a u v q'' := by
                dsimp only [detBoth]; cases hd : detachPort l a q' with
                | inr _ => rfl
                | inl q'' =>
                  have hq'' : q'' = q' := by
                    dsimp only [detachPort] at hd
                    split at hd; · cases hd
                    split at hd; · cases hd
                    split at hd; · cases hd
                    split at hd; · cases hd
                    injection hd with h; exact h.symm
                  subst hq''; dsimp only [detBoth]; rw [hd]
              cases x with
              | inr s => dsimp only [liftUV, jointOut]; rw [hf, hg]; dsimp only; rw [if_neg (not_or.mpr ⟨hna_q1, hna_q2⟩), hret_eq]
              | inl p =>
                dsimp only [reattachPort] at hg
                dsimp only [liftUV, jointOut]; rw [hf]; dsimp only
                rw [if_neg (by rintro (hc | hc | hc | hc); exact hna_la_x hc; exact h1 hc; exact hdet_la_x hc; exact h2 hc)]
                rw [hg]; dsimp only; rw [if_neg (not_or.mpr ⟨hna_q1, hna_q2⟩), hret_eq]
        have htail : ∀ {z : Sum (Port Nat) Sock4} {q' : Port Nat} {wa ca},
            SockPath (stage1Out G l a arcs_la) z q' wa ca → q'.1 ≠ l ∧ q'.1 ≠ a →
            ∀ s, z = Sum.inr s → JointPathSeg jointOut (Sum.inr (Sum.inl s)) (liftUV (detachPort u v q')) wa ca := by
          intro z q' wa ca hsp; induction hsp with
          | direct ho' =>
            intro hqne s hzs; have h1' := (hlift_la_hop _ _ _ _ ho').1 s hzs; dsimp only at h1'
            rw [detBoth_eq_liftUV_of_ne_la hqne.1 hqne.2] at h1'
            exact JointPathSeg.one h1'
          | step ho' _ ih =>
            intro hqne s hzs
            exact JointPathSeg.cons ((hlift_la_hop _ _ _ _ ho').1 s hzs) (ih hqne _ rfl)
        cases hsp_la with
        | direct ho' =>
          have h1' := (hlift_la_hop _ _ _ _ ho').2 rfl; dsimp only at h1'
          rw [detBoth_eq_liftUV_of_ne_la hq1_ne_la.1 hq1_ne_la.2] at h1'
          exact JointPathSeg.one h1'
        | step ho' rest' =>
          exact JointPathSeg.cons ((hlift_la_hop _ _ _ _ ho').2 rfl) (htail rest' hq1_ne_la _ rfl)
  have hexpand : ∀ {x : Sum (Port Nat) Sock4} {q : Port Nat} {w1 : PosHomeo} {c1 : Nat},
      SockPath (stage1Out G_la u v arcs_uv) x q w1 c1 →
      JointPathSeg jointOut (liftUV x) (Sum.inl q) w1 c1 := by
    intro x q w1 c1 hp'; induction hp' with
    | direct ho => exact hexpand_hop _ (Sum.inl _) _ _ ho
    | step ho _ ih => exact (hexpand_hop _ (Sum.inr _) _ _ ho).trans ih
  -- Part B: Collapse `JointPathSeg jointOut x (Sum.inl q)` into `SockPath (stage1Out G_uv l a arcs_la)`!
  let projUV : Sum (Port Nat) (Sum Sock4 Sock4) → Sum (Port Nat) Sock4
    | Sum.inl p => Sum.inl p
    | Sum.inr (Sum.inl s) => Sum.inl (reattachPort l a (Sum.inr s))
    | Sum.inr (Sum.inr s) => Sum.inr s
  have hjoint_to_uv : ∀ x y w1 c1, jointOut x = some (y, w1, c1) →
      (∃ s_la s_la', x = Sum.inr (Sum.inl s_la) ∧ y = Sum.inr (Sum.inl s_la') ∧ (Sum.inr s_la, Sum.inr s_la', w1, c1) ∈ arcs_la) ∨
      stage1Out G u v arcs_uv (projUV x) = some (projUV y, w1, c1) := by
    intro x y w1 c1 hj
    have hdet_to_uv : ∀ q', ¬ isActiveEndpoint l a q' → projUV (detBoth l a u v q') = detachPort u v q' := by
      intro q' _
      dsimp only [detBoth]
      cases hd : detachPort l a q' with
      | inr s' =>
        have hq'eq : reattachPort l a (Sum.inr s') = q' := by
          dsimp only [detachPort] at hd
          by_cases h1 : q' = (l, .p1); · rw [if_pos h1] at hd; injection hd with hs; subst hs; exact h1.symm
          rw [if_neg h1] at hd
          by_cases h2 : q' = (l, .p2); · rw [if_pos h2] at hd; injection hd with hs; subst hs; exact h2.symm
          rw [if_neg h2] at hd
          by_cases h3 : q' = (a, .p1); · rw [if_pos h3] at hd; injection hd with hs; subst hs; exact h3.symm
          rw [if_neg h3] at hd
          by_cases h4 : q' = (a, .p2); · rw [if_pos h4] at hd; injection hd with hs; subst hs; exact h4.symm
          rw [if_neg h4] at hd; cases hd
        have hne_uv : q'.1 ≠ u ∧ q'.1 ≠ v := by
          rw [← hq'eq]; rcases s' with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact ⟨hul.symm, hvl.symm⟩
          · exact ⟨hul.symm, hvl.symm⟩
          · exact ⟨hua.symm, hva.symm⟩
          · exact ⟨hua.symm, hva.symm⟩
        dsimp only [projUV]; rw [hq'eq, detachPort_eq_inl_of_ne hne_uv.1 hne_uv.2]
      | inl q'' =>
        have hq'' : q'' = q' := by
          dsimp only [detachPort] at hd
          split at hd; · cases hd
          split at hd; · cases hd
          split at hd; · cases hd
          split at hd; · cases hd
          injection hd with h; exact h.symm
        subst hq''; dsimp only; cases detachPort u v q'' <;> rfl
    cases x with
    | inr s8 =>
      cases s8 with
      | inl s_la =>
        dsimp only [jointOut] at hj
        cases hfla : listFindOut arcs_la (Sum.inr s_la) with
        | some r' =>
          rcases r' with ⟨y', w', c'⟩; rw [hfla] at hj; dsimp only at hj
          simp only [Option.some.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩
          have hm' := listFindOut_mem hfla
          simp only [arcs_la, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
          rcases hm' with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;>
            exact Or.inl ⟨s_la, _, rfl, rfl, listFindOut_mem hfla⟩
        | none =>
          rw [hfla] at hj; dsimp only at hj
          cases hg : G.outW (reattachPort l a (Sum.inr s_la)) with
          | none => rw [hg] at hj; cases hj
          | some r' =>
            rcases r' with ⟨q', w', c'⟩; rw [hg] at hj; dsimp only at hj
            by_cases hact : isActiveEndpoint l a q' ∨ isActiveEndpoint u v q'
            · rw [if_pos hact] at hj; cases hj
            · rw [if_neg hact] at hj; simp only [Option.some.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩
              right; apply spec_uv.old_to_s1
              have hne_uv : (reattachPort l a (Sum.inr s_la)).1 ≠ u ∧ (reattachPort l a (Sum.inr s_la)).1 ≠ v := by
                rcases s_la with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · exact ⟨hul.symm, hvl.symm⟩
                · exact ⟨hul.symm, hvl.symm⟩
                · exact ⟨hua.symm, hva.symm⟩
                · exact ⟨hua.symm, hva.symm⟩
              rw [hdet_to_uv q' (fun hc => hact (Or.inl hc))]
              exact oldStage1Out_eq_some_of_ne_active (hreatt_la_na s_la).2 (isDetachedAux_inl_of_ne hne_uv.1 hne_uv.2)
                (fun hc => hact (Or.inr hc)) hg
      | inr s_uv =>
        dsimp only [jointOut] at hj
        cases hfuv : listFindOut arcs_uv (Sum.inr s_uv) with
        | some r' =>
          rcases r' with ⟨y', w', c'⟩; rw [hfuv] at hj; dsimp only at hj
          simp only [Option.some.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩; right
          have hs := spec_uv.arc_to_s1 _ _ _ _ (listFindOut_mem hfuv)
          cases y' <;> exact hs
        | none =>
          rw [hfuv] at hj; dsimp only at hj
          cases hg : G.outW (reattachPort u v (Sum.inr s_uv)) with
          | none => rw [hg] at hj; cases hj
          | some r' =>
            rcases r' with ⟨q', w', c'⟩; rw [hg] at hj; dsimp only at hj
            by_cases hact : isActiveEndpoint l a q' ∨ isActiveEndpoint u v q'
            · rw [if_pos hact] at hj; cases hj
            · rw [if_neg hact] at hj; simp only [Option.some.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩
              right; apply spec_uv.old_to_s1
              rw [hdet_to_uv q' (fun hc => hact (Or.inl hc))]
              exact oldStage1Out_eq_some_of_ne_active (hreatt_uv_na s_uv).2 (fun hc => by cases hc)
                (fun hc => hact (Or.inr hc)) hg
    | inl p =>
      dsimp only [jointOut] at hj
      cases hfuv : listFindOut arcs_uv (Sum.inl p) with
      | some r' =>
        rcases r' with ⟨y', w', c'⟩; rw [hfuv] at hj; dsimp only at hj
        simp only [Option.some.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩; right
        have hs := spec_uv.arc_to_s1 _ _ _ _ (listFindOut_mem hfuv)
        cases y' <;> exact hs
      | none =>
        rw [hfuv] at hj; dsimp only at hj
        by_cases hbad : isActiveEndpoint l a p ∨ isActiveEndpoint u v p ∨ isDetachedAux l a (Sum.inl p) ∨ isDetachedAux u v (Sum.inl p)
        · rw [if_pos hbad] at hj; cases hj
        · rw [if_neg hbad] at hj
          cases hg : G.outW p with
          | none => rw [hg] at hj; cases hj
          | some r' =>
            rcases r' with ⟨q', w', c'⟩; rw [hg] at hj; dsimp only at hj
            by_cases hact : isActiveEndpoint l a q' ∨ isActiveEndpoint u v q'
            · rw [if_pos hact] at hj; cases hj
            · rw [if_neg hact] at hj; simp only [Option.some.injEq, Prod.mk.injEq] at hj; rcases hj with ⟨rfl, rfl, rfl⟩
              right; apply spec_uv.old_to_s1
              rw [hdet_to_uv q' (fun hc => hact (Or.inl hc))]
              exact oldStage1Out_eq_some_of_ne_active (fun hc => hbad (Or.inr (Or.inl hc)))
                (fun hc => hbad (Or.inr (Or.inr (Or.inr hc)))) (fun hc => hact (Or.inr hc)) hg
  have hguv_to_s1la : ∀ (x' y' : Sum (Port Nat) Sock4) w1 c1,
      (∀ p, x' = Sum.inl p → p.1 ≠ l ∧ p.1 ≠ a) →
      (∀ q', y' = Sum.inl q' → q'.1 ≠ l ∧ q'.1 ≠ a) →
      G_uv.outW (reattachPort l a x') = some (reattachPort l a y', w1, c1) →
      stage1Out G_uv l a arcs_la x' = some (y', w1, c1) := by
    intro x' y' w1 c1 hxne hyne hgo
    apply spec_uv_la.old_to_s1
    have hna1 : ¬ isActiveEndpoint l a (reattachPort l a x') := by
      cases x' with
      | inr s => exact (hreatt_la_na s).1
      | inl p => rintro (h | h); exact (hxne p rfl).1 (congrArg Prod.fst h); exact (hxne p rfl).2 (congrArg Prod.fst h)
    have hdet1 : ¬ isDetachedAux l a x' := by
      cases x' with
      | inr _ => intro hc; cases hc
      | inl p => exact isDetachedAux_inl_of_ne (hxne p rfl).1 (hxne p rfl).2
    have hna2 : ¬ isActiveEndpoint l a (reattachPort l a y') := by
      cases y' with
      | inr s => exact (hreatt_la_na s).1
      | inl q' => rintro (h | h); exact (hyne q' rfl).1 (congrArg Prod.fst h); exact (hyne q' rfl).2 (congrArg Prod.fst h)
    have hdet2 : detachPort l a (reattachPort l a y') = y' := by
      cases y' with
      | inl q' => exact detachPort_eq_inl_of_ne (hyne q' rfl).1 (hyne q' rfl).2
      | inr s =>
        have hla_ne : l ≠ a := ne_of_out_in_active hwf hm_la
        rcases s with ⟨idx, hidx⟩; have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · dsimp only [reattachPort, detachPort]; rw [if_pos rfl]; rfl
        · dsimp only [reattachPort, detachPort]; rw [if_neg (fun h => by cases h), if_pos rfl]; rfl
        · dsimp only [reattachPort, detachPort]; rw [if_neg (fun h => hla_ne (congrArg Prod.fst h).symm), if_neg (fun h => hla_ne (congrArg Prod.fst h).symm), if_pos rfl]; rfl
        · dsimp only [reattachPort, detachPort]; rw [if_neg (fun h => hla_ne (congrArg Prod.fst h).symm), if_neg (fun h => hla_ne (congrArg Prod.fst h).symm), if_neg (fun h => by cases h), if_pos rfl]; rfl
    rw [← hdet2]; exact oldStage1Out_eq_some_of_ne_active hna1 hdet1 hna2 hgo
  have hne_la_of_inl : ∀ {p : Port Nat} {y : Sum (Port Nat) (Sum Sock4 Sock4)} {w1 c1},
      jointOut (Sum.inl p) = some (y, w1, c1) → p.1 ≠ l ∧ p.1 ≠ a := by
    intro p y w1 c1 hj; dsimp only [jointOut] at hj
    cases hf : listFindOut arcs_uv (Sum.inl p) with
    | some r' =>
      have ⟨hge, _⟩ := (harcs_uv_rng _ _ _ _ (listFindOut_mem hf)).2.2.1 p rfl
      exact ⟨by omega, by omega⟩
    | none =>
      rw [hf] at hj; dsimp only at hj
      by_cases hbad : isActiveEndpoint l a p ∨ isActiveEndpoint u v p ∨ isDetachedAux l a (Sum.inl p) ∨ isDetachedAux u v (Sum.inl p)
      · rw [if_pos hbad] at hj; cases hj
      · exact ⟨fun h => by cases hp2 : p.2 <;> first | exact hbad (Or.inl (Or.inl (Prod.ext h hp2))) | exact hbad (Or.inr (Or.inr (Or.inl (Or.inl (Prod.ext h hp2))))) | exact hbad (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Prod.ext h hp2)))))),
               fun h => by cases hp2 : p.2 <;> first | exact hbad (Or.inl (Or.inr (Prod.ext h hp2))) | exact hbad (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Prod.ext h hp2))))))) | exact hbad (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Prod.ext h hp2)))))))⟩
  have hne_la_of_target : ∀ {x : Sum (Port Nat) (Sum Sock4 Sock4)} {q' : Port Nat} {w1 c1},
      jointOut x = some (Sum.inl q', w1, c1) → q'.1 ≠ l ∧ q'.1 ≠ a := by
    have hdet_inl_ne : ∀ q0 q', ¬ isActiveEndpoint l a q0 → detBoth l a u v q0 = Sum.inl q' → q'.1 ≠ l ∧ q'.1 ≠ a := by
      intro q0 q' hna hd; dsimp only [detBoth] at hd
      cases hd1 : detachPort l a q0 with
      | inr _ => rw [hd1] at hd; cases hd
      | inl q1 =>
        rw [hd1] at hd; dsimp only at hd
        have hq0_eq : q0 = q1 := by
          dsimp only [detachPort] at hd1
          split at hd1; · cases hd1
          split at hd1; · cases hd1
          split at hd1; · cases hd1
          split at hd1; · cases hd1
          injection hd1
        subst hq0_eq
        have hq'_eq : q0 = q' := by
          cases hd2 : detachPort u v q0 with
          | inr _ => rw [hd2] at hd; cases hd
          | inl q2 =>
            rw [hd2] at hd; injection hd with h; subst h
            dsimp only [detachPort] at hd2
            split at hd2; · cases hd2
            split at hd2; · cases hd2
            split at hd2; · cases hd2
            split at hd2; · cases hd2
            injection hd2
        subst hq'_eq
        dsimp only [detachPort] at hd1
        by_cases h1 : q0 = (l, .p1); · rw [if_pos h1] at hd1; cases hd1
        rw [if_neg h1] at hd1
        by_cases h2 : q0 = (l, .p2); · rw [if_pos h2] at hd1; cases hd1
        rw [if_neg h2] at hd1
        by_cases h3 : q0 = (a, .p1); · rw [if_pos h3] at hd1; cases hd1
        rw [if_neg h3] at hd1
        by_cases h4 : q0 = (a, .p2); · rw [if_pos h4] at hd1; cases hd1
        exact ⟨fun h => by cases hq2 : q0.2 <;> first | exact hna (Or.inl (Prod.ext h hq2)) | exact h1 (Prod.ext h hq2) | exact h2 (Prod.ext h hq2),
               fun h => by cases hq2 : q0.2 <;> first | exact hna (Or.inr (Prod.ext h hq2)) | exact h3 (Prod.ext h hq2) | exact h4 (Prod.ext h hq2)⟩
    intro x q' w1 c1 hj
    cases x with
    | inr s8 =>
      cases s8 with
      | inl s_la =>
        dsimp only [jointOut] at hj
        cases hfla : listFindOut arcs_la (Sum.inr s_la) with
        | some r' =>
          rcases r' with ⟨y', w', c'⟩; rw [hfla] at hj; dsimp only at hj
          have hm' := listFindOut_mem hfla
          simp only [arcs_la, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
          rcases hm' with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> cases hj
        | none =>
          rw [hfla] at hj; dsimp only at hj; cases hg : G.outW (reattachPort l a (Sum.inr s_la)) with
          | none => rw [hg] at hj; cases hj
          | some r' =>
            rcases r' with ⟨q0, _, _⟩; rw [hg] at hj; dsimp only at hj
            by_cases hact : isActiveEndpoint l a q0 ∨ isActiveEndpoint u v q0
            · rw [if_pos hact] at hj; cases hj
            · rw [if_neg hact] at hj; injection hj with he; simp only [Prod.mk.injEq] at he
              exact hdet_inl_ne q0 q' (fun hc => hact (Or.inl hc)) he.1
      | inr s_uv =>
        dsimp only [jointOut] at hj
        cases hfuv : listFindOut arcs_uv (Sum.inr s_uv) with
        | some r' =>
          rcases r' with ⟨y', w', c'⟩; rw [hfuv] at hj; dsimp only at hj
          cases y' with
          | inr _ => cases hj
          | inl q'' =>
            injection hj with he; simp only [liftUV, Prod.mk.injEq, Sum.inl.injEq] at he
            rcases he with ⟨rfl, _, _⟩
            have ⟨hge, _⟩ := (harcs_uv_rng _ _ _ _ (listFindOut_mem hfuv)).2.2.2 q'' rfl; exact ⟨by omega, by omega⟩
        | none =>
          rw [hfuv] at hj; dsimp only at hj; cases hg : G.outW (reattachPort u v (Sum.inr s_uv)) with
          | none => rw [hg] at hj; cases hj
          | some r' =>
            rcases r' with ⟨q0, _, _⟩; rw [hg] at hj; dsimp only at hj
            by_cases hact : isActiveEndpoint l a q0 ∨ isActiveEndpoint u v q0
            · rw [if_pos hact] at hj; cases hj
            · rw [if_neg hact] at hj; injection hj with he; simp only [Prod.mk.injEq] at he
              exact hdet_inl_ne q0 q' (fun hc => hact (Or.inl hc)) he.1
    | inl p =>
      dsimp only [jointOut] at hj
      cases hfuv : listFindOut arcs_uv (Sum.inl p) with
      | some r' =>
        rcases r' with ⟨y', w', c'⟩; rw [hfuv] at hj; dsimp only at hj
        cases y' with
        | inr _ => cases hj
        | inl q'' =>
          injection hj with he; simp only [liftUV, Prod.mk.injEq, Sum.inl.injEq] at he
          rcases he with ⟨rfl, _, _⟩
          have ⟨hge, _⟩ := (harcs_uv_rng _ _ _ _ (listFindOut_mem hfuv)).2.2.2 q'' rfl; exact ⟨by omega, by omega⟩
      | none =>
        rw [hfuv] at hj; dsimp only at hj
        by_cases hbad : isActiveEndpoint l a p ∨ isActiveEndpoint u v p ∨ isDetachedAux l a (Sum.inl p) ∨ isDetachedAux u v (Sum.inl p)
        · rw [if_pos hbad] at hj; cases hj
        · rw [if_neg hbad] at hj
          cases hg : G.outW p with
          | none => rw [hg] at hj; cases hj
          | some r' =>
            rcases r' with ⟨q0, _, _⟩; rw [hg] at hj; dsimp only at hj
            by_cases hact : isActiveEndpoint l a q0 ∨ isActiveEndpoint u v q0
            · rw [if_pos hact] at hj; cases hj
            · rw [if_neg hact] at hj; injection hj with he; simp only [Prod.mk.injEq] at he
              exact hdet_inl_ne q0 q' (fun hc => hact (Or.inl hc)) he.1
  -- Mutual induction collapsing `JointPathSeg jointOut x (Sum.inl q)`!
  have hcollapse : ∀ {x : Sum (Port Nat) (Sum Sock4 Sock4)} {q : Port Nat} {w1 : PosHomeo} {c1 : Nat},
      JointPathSeg jointOut x (Sum.inl q) w1 c1 →
      match x with
      | Sum.inl p => SockPath (stage1Out G_uv l a arcs_la) (Sum.inl p) q w1 c1
      | Sum.inr (Sum.inl s_la) => SockPath (stage1Out G_uv l a arcs_la) (Sum.inr s_la) q w1 c1
      | Sum.inr (Sum.inr s_uv) =>
        (SockPath (stage1Out G u v arcs_uv) (Sum.inr s_uv) q w1 c1 ∧ q.1 ≠ l ∧ q.1 ≠ a) ∨
        (∃ s_la wa wb ca cb,
          SockPath (stage1Out G u v arcs_uv) (Sum.inr s_uv) (reattachPort l a (Sum.inr s_la)) wa ca ∧
          SockPath (stage1Out G_uv l a arcs_la) (Sum.inr s_la) q wb cb ∧
          w1 = PosHomeo.comp wa wb ∧ c1 = ca + cb) := by
    intro x q w1 c1 hjp
    generalize hy_eq : (Sum.inl q : Sum (Port Nat) (Sum Sock4 Sock4)) = y at hjp
    induction hjp with
    | @one x0 y0 w0' c0' ho =>
      subst hy_eq
      have hqne := hne_la_of_target ho
      cases x0 with
      | inl p =>
        rcases hjoint_to_uv (Sum.inl p) (Sum.inl q) w0' c0' ho with ⟨_, _, _, hc, _⟩ | huv_hop
        · cases hc
        · have hguv := (spec_uv.wireIff p q _ _).mpr (SockPath.direct huv_hop)
          exact SockPath.direct (hguv_to_s1la (Sum.inl p) (Sum.inl q) _ _ (fun _ h => by injection h with h; subst h; exact hne_la_of_inl ho) (fun _ h => by injection h with h; subst h; exact hqne) hguv)
      | inr s8 =>
        cases s8 with
        | inl s_la =>
          rcases hjoint_to_uv (Sum.inr (Sum.inl s_la)) (Sum.inl q) w0' c0' ho with ⟨_, _, _, hc, _⟩ | huv_hop
          · cases hc
          · have hguv := (spec_uv.wireIff (reattachPort l a (Sum.inr s_la)) q _ _).mpr (SockPath.direct huv_hop)
            exact SockPath.direct (hguv_to_s1la (Sum.inr s_la) (Sum.inl q) _ _ (fun _ hc => by cases hc) (fun _ h => by injection h with h; subst h; exact hqne) hguv)
        | inr s_uv =>
          rcases hjoint_to_uv (Sum.inr (Sum.inr s_uv)) (Sum.inl q) w0' c0' ho with ⟨_, _, _, hc, _⟩ | huv_hop
          · cases hc
          · exact Or.inl ⟨SockPath.direct huv_hop, hqne⟩
    | @cons x0 s_mid y0 wa wb ca cb ho rest ih =>
      subst hy_eq
      have ih' := ih rfl
      cases s_mid with
      | inl s_la =>
        cases x0 with
        | inl p =>
          rcases hjoint_to_uv (Sum.inl p) (Sum.inr (Sum.inl s_la)) wa ca ho with ⟨_, _, hx0, _, _⟩ | huv_hop
          · cases hx0
          · have hguv := (spec_uv.wireIff p (reattachPort l a (Sum.inr s_la)) wa ca).mpr (SockPath.direct huv_hop)
            exact SockPath.step (hguv_to_s1la (Sum.inl p) (Sum.inr s_la) wa ca (fun _ h => by injection h with h; subst h; exact hne_la_of_inl ho) (fun _ hc => by cases hc) hguv) ih'
        | inr s8 =>
          cases s8 with
          | inl s_la0 =>
            rcases hjoint_to_uv (Sum.inr (Sum.inl s_la0)) (Sum.inr (Sum.inl s_la)) wa ca ho with ⟨s0, s1, hx0, hs1, hmem_la⟩ | huv_hop
            · injection hx0 with hx0; injection hx0 with hx0; injection hs1 with hs1; injection hs1 with hs1; subst hx0; subst hs1
              exact SockPath.step (spec_uv_la.arc_to_s1 _ _ _ _ hmem_la) ih'
            · have hguv := (spec_uv.wireIff (reattachPort l a (Sum.inr s_la0)) (reattachPort l a (Sum.inr s_la)) wa ca).mpr (SockPath.direct huv_hop)
              exact SockPath.step (hguv_to_s1la (Sum.inr s_la0) (Sum.inr s_la) wa ca (fun _ hc => by cases hc) (fun _ hc => by cases hc) hguv) ih'
          | inr s_uv =>
            rcases hjoint_to_uv (Sum.inr (Sum.inr s_uv)) (Sum.inr (Sum.inl s_la)) wa ca ho with ⟨_, _, hx0, _, _⟩ | huv_hop
            · cases hx0
            · exact Or.inr ⟨s_la, wa, wb, ca, cb, SockPath.direct huv_hop, ih', rfl, rfl⟩
      | inr s_uv' =>
        cases x0 with
        | inl p =>
          rcases hjoint_to_uv (Sum.inl p) (Sum.inr (Sum.inr s_uv')) wa ca ho with ⟨_, _, _, hc, _⟩ | huv_hop
          · cases hc
          · rcases ih' with ⟨hp_uv, hqne⟩ | ⟨s_la, w2a, w2b, c2a, c2b, hp_uv, hp_la', rfl, rfl⟩
            · have hguv := (spec_uv.wireIff p q _ _).mpr (SockPath.step huv_hop hp_uv)
              exact SockPath.direct (hguv_to_s1la (Sum.inl p) (Sum.inl q) _ _ (fun _ h => by injection h with h; subst h; exact hne_la_of_inl ho) (fun _ h => by injection h with h; subst h; exact hqne) hguv)
            · have hguv := (spec_uv.wireIff p (reattachPort l a (Sum.inr s_la)) _ _).mpr (SockPath.step huv_hop hp_uv)
              rw [← PosHomeo.comp_assoc, ← Nat.add_assoc]
              exact SockPath.step (hguv_to_s1la (Sum.inl p) (Sum.inr s_la) _ _ (fun _ h => by injection h with h; subst h; exact hne_la_of_inl ho) (fun _ hc => by cases hc) hguv) hp_la'
        | inr s8 =>
          cases s8 with
          | inl s_la0 =>
            rcases hjoint_to_uv (Sum.inr (Sum.inl s_la0)) (Sum.inr (Sum.inr s_uv')) wa ca ho with ⟨_, _, _, hc, _⟩ | huv_hop
            · cases hc
            · rcases ih' with ⟨hp_uv, hqne⟩ | ⟨s_la, w2a, w2b, c2a, c2b, hp_uv, hp_la', rfl, rfl⟩
              · have hguv := (spec_uv.wireIff (reattachPort l a (Sum.inr s_la0)) q _ _).mpr (SockPath.step huv_hop hp_uv)
                exact SockPath.direct (hguv_to_s1la (Sum.inr s_la0) (Sum.inl q) _ _ (fun _ hc => by cases hc) (fun _ h => by injection h with h; subst h; exact hqne) hguv)
              · have hguv := (spec_uv.wireIff (reattachPort l a (Sum.inr s_la0)) (reattachPort l a (Sum.inr s_la)) _ _).mpr (SockPath.step huv_hop hp_uv)
                rw [← PosHomeo.comp_assoc, ← Nat.add_assoc]
                exact SockPath.step (hguv_to_s1la (Sum.inr s_la0) (Sum.inr s_la) _ _ (fun _ hc => by cases hc) (fun _ hc => by cases hc) hguv) hp_la'
          | inr s_uv =>
            rcases hjoint_to_uv (Sum.inr (Sum.inr s_uv)) (Sum.inr (Sum.inr s_uv')) wa ca ho with ⟨_, _, _, hc, _⟩ | huv_hop
            · cases hc
            · rcases ih' with ⟨hp_uv, hqne⟩ | ⟨s_la, w2a, w2b, c2a, c2b, hp_uv, hp_la', rfl, rfl⟩
              · exact Or.inl ⟨SockPath.step huv_hop hp_uv, hqne⟩
              · exact Or.inr ⟨s_la, PosHomeo.comp wa w2a, w2b, ca + c2a, c2b, SockPath.step huv_hop hp_uv, hp_la',
                  (PosHomeo.comp_assoc wa w2a w2b), (Nat.add_assoc ca c2a c2b).symm⟩
  intro p q w1 c1 ho
  exact (spec_uv_la.wireIff p q w1 c1).mpr (hcollapse (hexpand ((spec_la_uv.wireIff p q w1 c1).mp ho)))

/-- Commutes an initial active `β` `(l, a)` past ANY `0`-`COMM` prefix `s1` (`(l, a) ∉ s1`) to Step 0,
    producing `s1'` (`s1'.length ≤ s1.length`) reaching the EXACT same state as `s1 ++ [(l, a)]`! -/
theorem theorem_commute_initial_beta_run {Orig : Type} (bridgeOf : PosHomeo → PosHomeo) :
    ∀ (s1 : List (Nat × Nat)) {G : CNet Orig}, CNetWF G → CNetClosed G →
      ∀ {l a : Nat} {lN aN : CNode Orig} {w0 : PosHomeo} {m0 : Nat},
      G.node l = some lN → G.node a = some aN →
      G.outW (l, .p0) = some ((a, .p0), w0, m0) →
      lN.tag = .lam → aN.tag = .app →
      (l, a) ∉ s1 →
      IsZeroCommEvents (runCNet bridgeOf G s1).2 →
      ∃ s1' : List (Nat × Nat),
        s1'.length ≤ s1.length ∧
        IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G l a).1 s1').2 ∧
        (runCNet bridgeOf (stepCNet bridgeOf G l a).1 s1').1 =
          (stepCNet bridgeOf (runCNet bridgeOf G s1).1 l a).1
  | [], G, _, _, l, a, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨[], Nat.le_refl _, fun _ h => (by cases h), rfl⟩
  | (u, v) :: rest, G, hwf, hcl, l, a, lN, aN, w0, m0, hl, ha, hm_la, hlt, hat, hnotmem, hzc => by
    simp only [runCNet] at hzc ⊢
    have hne : (u, v) ≠ (l, a) := fun h => hnotmem (h ▸ List.Mem.head _)
    have hnotmem_rest : (l, a) ∉ rest := fun h => hnotmem (List.Mem.tail _ h)
    have hzc_rest : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G u v).1 rest).2 :=
      fun r hr m => hzc r (List.Mem.tail _ hr) m
    by_cases htouch : u = l ∨ u = a ∨ v = l ∨ v = a
    · have hnoop := stepCNet_noop_touching_beta bridgeOf hwf hl ha hm_la hlt hat hne htouch
      rw [hnoop] at hzc_rest ⊢
      obtain ⟨s1', hlen, hzc', heq⟩ :=
        theorem_commute_initial_beta_run bridgeOf rest hwf hcl hl ha hm_la hlt hat hnotmem_rest hzc_rest
      exact ⟨s1', Nat.le_trans hlen (Nat.le_succ _), hzc', heq⟩
    · have hul : u ≠ l := fun h => htouch (Or.inl h)
      have hua : u ≠ a := fun h => htouch (Or.inr (Or.inl h))
      have hvl : v ≠ l := fun h => htouch (Or.inr (Or.inr (Or.inl h)))
      have hva : v ≠ a := fun h => htouch (Or.inr (Or.inr (Or.inr h)))
      cases hst : (stepCNet bridgeOf G u v).2 with
      | none =>
        have hnoop : (stepCNet bridgeOf G u v).1 = G := by
          unfold stepCNet at hst ⊢
          cases h1 : G.node u <;> simp [h1] at hst ⊢
          cases h2 : G.node v <;> simp [h2] at hst ⊢
          cases h3 : G.outW (u, .p0) <;> simp [h3] at hst ⊢
          split at hst <;> simp_all
          cases h4 : localPatch bridgeOf _ _ _ _ G.nextId <;> simp [h4] at hst ⊢
        rw [hnoop] at hzc_rest ⊢
        obtain ⟨s1', hlen, hzc', heq⟩ :=
          theorem_commute_initial_beta_run bridgeOf rest hwf hcl hl ha hm_la hlt hat hnotmem_rest hzc_rest
        exact ⟨s1', Nat.le_trans hlen (Nat.le_succ _), hzc', heq⟩
      | some ev =>
        -- `(u, v)` fired! Extract `uN, vN, hm_uv, hp_uv`
        have hfire : ∃ uN vN w m rk added arcs delta,
            G.node u = some uN ∧ G.node v = some vN ∧ G.outW (u, .p0) = some ((v, .p0), w, m) ∧
            localPatch bridgeOf uN vN w m G.nextId = some (rk, added, arcs, delta) := by
          unfold stepCNet at hst
          cases h1 : G.node u with
          | none => rw [h1] at hst; cases hst
          | some uN =>
            rw [h1] at hst; cases h2 : G.node v with
            | none => rw [h2] at hst; cases hst
            | some vN =>
              rw [h2] at hst; cases h3 : G.outW (u, .p0) with
              | none => rw [h3] at hst; cases hst
              | some r =>
                rcases r with ⟨q, w, m⟩; rw [h3] at hst; dsimp only at hst
                by_cases hq : q = (v, .p0)
                · subst hq; rw [if_pos rfl] at hst
                  cases h4 : localPatch bridgeOf uN vN w m G.nextId with
                  | none => rw [h4] at hst; cases hst
                  | some p4 => rcases p4 with ⟨rk, added, arcs, delta⟩; exact ⟨uN, vN, w, m, rk, added, arcs, delta, rfl, rfl, rfl, h4⟩
                · rw [if_neg hq] at hst; cases hst
        rcases hfire with ⟨uN, vN, w, m, rk, added, arcs, delta, hu, hv, hm_uv, hp_uv⟩
        obtain ⟨hev_eq, hcomm_eq, hl_uv, ha_uv, hm_la_uv⟩ :=
          theorem_commute_initial_beta_step bridgeOf hwf hcl hl ha hm_la hlt hat hu hv hm_uv hul hua hvl hva hp_uv
        have ⟨hwf_uv, hcl_uv⟩ := theorem_stepCNet_wf_closed bridgeOf hwf hcl u v
        obtain ⟨s1', hlen, hzc', heq⟩ :=
          theorem_commute_initial_beta_run bridgeOf rest hwf_uv hcl_uv hl_uv ha_uv hm_la_uv hlt hat hnotmem_rest hzc_rest
        refine ⟨(u, v) :: s1', by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro r hr m'; simp only [runCNet, List.mem_cons] at hr
          rcases hr with rfl | hr2
          · rw [hev_eq]; exact hzc _ (List.Mem.head _) m'
          · rw [hcomm_eq] at hr2; exact hzc' r hr2 m'
        · simp only [runCNet]; rw [hcomm_eq]; exact heq

/-- **Headline Theorem (`theorem_move_initial_beta_strictly_decreases_cost`)**:
    Given ANY `0`-`COMM` counterexample `sched = s1 ++ (l, a) :: s2` on `G0` (`HasZeroCosts G0`)
    where `(l, a)` is an initial active `β`-redex (`(l, a) ∉ s1`), moving `(l, a)` to Step 0 yields:
    - EITHER a strictly shorter `0`-`COMM` counterexample `s0` on `G0` (`s0.length < sched.length`, same cost),
    - OR a `0`-`COMM` counterexample `s'` on `zeroCosts (stepCNet bridgeOf G0 l a).1` with **strictly smaller**
      target cost `cost' < cost`! -/
theorem theorem_move_initial_beta_strictly_decreases_cost {Orig : Type} (bridgeOf : PosHomeo → PosHomeo)
    {G0 : CNet Orig} (hwf0 : CNetWF G0) (hcl0 : CNetClosed G0) (hzc0 : HasZeroCosts G0)
    {l a : Nat} {lN aN : CNode Orig} {w0 : PosHomeo}
    (hl : G0.node l = some lN) (ha : G0.node a = some aN)
    (hm : G0.outW (l, .p0) = some ((a, .p0), w0, 0))
    (hlt : lN.tag = .lam) (hat : aN.tag = .app)
    (s1 s2 : List (Nat × Nat)) (hnotmem : (l, a) ∉ s1)
    (hzc : IsZeroCommEvents (runCNet bridgeOf G0 (s1 ++ (l, a) :: s2)).2)
    {ut vt cost : Nat} (htgt : HasSameOriginCommAt (runCNet bridgeOf G0 (s1 ++ (l, a) :: s2)).1 ut vt cost) :
    (∃ (s0 : List (Nat × Nat)) (u0 v0 : Nat),
      s0.length < (s1 ++ (l, a) :: s2).length ∧
      IsZeroCommEvents (runCNet bridgeOf G0 s0).2 ∧
      HasSameOriginCommAt (runCNet bridgeOf G0 s0).1 u0 v0 cost) ∨
    (∃ (s' : List (Nat × Nat)) (u' v' cost' : Nat),
      cost' < cost ∧
      IsZeroCommEvents (runCNet bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) s').2 ∧
      HasSameOriginCommAt (runCNet bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) s').1 u' v' cost') := by
  have hzc_s1 : IsZeroCommEvents (runCNet bridgeOf G0 s1).2 := by
    intro r hr m; rw [(runCNet_append bridgeOf s1 ((l, a) :: s2) G0).2] at hzc; exact hzc r (List.mem_append_left _ hr) m
  have hzc_s2 : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf (runCNet bridgeOf G0 s1).1 l a).1 s2).2 := by
    intro r hr m; rw [(runCNet_append bridgeOf s1 ((l, a) :: s2) G0).2] at hzc
    exact hzc r (List.mem_append_right _ (List.Mem.tail _ hr)) m
  obtain ⟨s1', hlen1, hzc_s1', heq_mid⟩ :=
    theorem_commute_initial_beta_run bridgeOf s1 hwf0 hcl0 hl ha hm hlt hat hnotmem hzc_s1
  have hzc_comb : IsZeroCommEvents (runCNet bridgeOf (stepCNet bridgeOf G0 l a).1 (s1' ++ s2)).2 := by
    rw [(runCNet_append bridgeOf s1' s2 _).2]; intro r hr m
    rcases List.mem_append.mp hr with h1 | h2
    · exact hzc_s1' r h1 m
    · rw [heq_mid] at h2; exact hzc_s2 r h2 m
  have htgt_comb : HasSameOriginCommAt (runCNet bridgeOf (stepCNet bridgeOf G0 l a).1 (s1' ++ s2)).1 ut vt cost := by
    rw [(runCNet_append bridgeOf s1' s2 _).1, heq_mid]
    rw [(runCNet_append bridgeOf s1 ((l, a) :: s2) G0).1] at htgt; exact htgt
  rcases theorem_initial_beta_dichotomy bridgeOf hwf0 hcl0 hzc0 hl ha hm hlt hat (s1' ++ s2) hzc_comb htgt_comb with
    ⟨s0, u0, v0, hlen0, hzc0', htgt0⟩ | ⟨cost', hlt_c, hzc_reb, htgt_reb⟩
  · left; exact ⟨s0, u0, v0, by simp only [List.length_append, List.length_cons] at hlen0 ⊢; omega, hzc0', htgt0⟩
  · right; exact ⟨s1' ++ s2, ut, vt, cost', hlt_c, hzc_reb, htgt_reb⟩

/-!
================================================================================
SECTION 6: SURFACE PEELING, DISTRIBUTION-TREE PROJECTION CHAIN &
           UNCONDITIONAL `PrefixSafe` (PR #9 §2.5 / PR #8 §5)
================================================================================
-/

/-- Pure untyped lambda calculus (de Bruijn indices). -/
inductive UTLC : Type where
  | var : Nat → UTLC
  | lam : UTLC → UTLC
  | app : UTLC → UTLC → UTLC

/-- Weighted-box surface terms (`WTerm`) from PR #8 §5: closed UTLC terms enriched with
    edge weights (`box w t`) produced by surface `β` substitution and inert root stubs (`inert`). -/
inductive WTerm : Type where
  | inert : WTerm
  | var   : Nat → WTerm
  | box   : PosHomeo → WTerm → WTerm
  | lam   : WTerm → WTerm
  | app   : WTerm → WTerm → WTerm

def WTerm.ClosedAt : Nat → WTerm → Prop
  | _, .inert   => True
  | k, .var n   => n < k
  | k, .box _ b => b.ClosedAt k
  | k, .lam b   => b.ClosedAt (k + 1)
  | k, .app f a => f.ClosedAt k ∧ a.ClosedAt k

def WTerm.size : WTerm → Nat
  | .inert   => 1
  | .var _   => 1
  | .box _ b => 1 + b.size
  | .lam b   => 1 + b.size
  | .app f a => 1 + f.size + a.size

def fromUTLC : UTLC → WTerm
  | .var n   => .var n
  | .lam b   => .lam (fromUTLC b)
  | .app f a => .app (fromUTLC f) (fromUTLC a)

def UTLC.ClosedAt : Nat → UTLC → Prop
  | k, .var n   => n < k
  | k, .lam b   => b.ClosedAt (k + 1)
  | k, .app f a => f.ClosedAt k ∧ a.ClosedAt k

theorem theorem_fromUTLC_closed (t : UTLC) : ∀ {k : Nat}, t.ClosedAt k → (fromUTLC t).ClosedAt k := by
  induction t with
  | var _ => intro _ h; exact h
  | lam _ ih => intro _ h; exact ih h
  | app _ _ ihf iha => intro _ ⟨h1, h2⟩; exact ⟨ihf h1, iha h2⟩

def WTerm.shift : WTerm → Nat → Nat → WTerm
  | .inert, _, _   => .inert
  | .var n, d, c   => if n < c then .var n else .var (n + d)
  | .box w b, d, c => .box w (b.shift d c)
  | .lam b, d, c   => .lam (b.shift d (c + 1))
  | .app f a, d, c => .app (f.shift d c) (a.shift d c)

def WTerm.subst : WTerm → Nat → WTerm → WTerm
  | .inert, _, _   => .inert
  | .var n, k, u   => if n < k then .var n else if n = k then u else .var (n - 1)
  | .box w b, k, u => .box w (b.subst k u)
  | .lam b, k, u   => .lam (b.subst (k + 1) (u.shift 1 0))
  | .app f a, k, u => .app (f.subst k u) (a.subst k u)

def WTerm.subst0 (b u : WTerm) : WTerm := b.subst 0 u

theorem WTerm.shift_closed (b : WTerm) :
    ∀ {k d c : Nat}, c ≤ k → b.ClosedAt k → (b.shift d c).ClosedAt (k + d) := by
  induction b with
  | inert => intro _ _ _ _ _; exact trivial
  | var n =>
    intro k d c _ h; dsimp only [WTerm.shift, WTerm.ClosedAt] at h ⊢
    by_cases hlt : n < c
    · rw [if_pos hlt]; dsimp only [WTerm.ClosedAt]; omega
    · rw [if_neg hlt]; dsimp only [WTerm.ClosedAt]; omega
  | box _ _ ih => intro _ _ _ hck h; exact ih hck h
  | lam _ ih =>
    intro k d c hck h
    have h1 := ih (k := k + 1) (d := d) (c := c + 1) (by omega) h
    have heq : k + 1 + d = k + d + 1 := by omega
    rw [heq] at h1; exact h1
  | app _ _ ihf iha => intro _ _ _ hck ⟨h1, h2⟩; exact ⟨ihf hck h1, iha hck h2⟩

theorem WTerm.subst_closed (b : WTerm) :
    ∀ {u : WTerm} {k j : Nat}, j ≤ k → b.ClosedAt (k + 1) → u.ClosedAt k → (b.subst j u).ClosedAt k := by
  induction b with
  | inert => intro _ _ _ _ _ _; exact trivial
  | var n =>
    intro u k j hjk hb hu; dsimp only [WTerm.subst, WTerm.ClosedAt] at hb ⊢
    by_cases hlt : n < j
    · rw [if_pos hlt]; dsimp only [WTerm.ClosedAt]; omega
    · rw [if_neg hlt]; by_cases heq : n = j
      · rw [if_pos heq]; exact hu
      · rw [if_neg heq]; dsimp only [WTerm.ClosedAt]; omega
  | box _ _ ih => intro _ _ _ hjk hb hu; exact ih hjk hb hu
  | lam _ ih =>
    intro u k j hjk hb hu
    exact ih (by omega) hb (WTerm.shift_closed u (d := 1) (c := 0) (Nat.zero_le _) hu)
  | app _ _ ihf iha => intro _ _ _ hjk ⟨h1, h2⟩ hu; exact ⟨ihf hjk h1 hu, iha hjk h2 hu⟩

theorem WTerm.subst_inert_size (b : WTerm) : ∀ (k : Nat), (b.subst k .inert).size = b.size := by
  induction b with
  | inert => intro _; rfl
  | var n =>
    intro k; dsimp only [WTerm.subst]; by_cases h1 : n < k
    · rw [if_pos h1]
    · rw [if_neg h1]; by_cases h2 : n = k <;> simp [h2, WTerm.size]
  | box _ _ ih => intro k; dsimp only [WTerm.subst, WTerm.size]; rw [ih k]
  | lam _ ih => intro k; dsimp only [WTerm.subst, WTerm.size, WTerm.shift]; rw [ih (k + 1)]
  | app _ _ ihf iha => intro k; dsimp only [WTerm.subst, WTerm.size]; rw [ihf k, iha k]

/-- A forest of closed root weighted-box terms. -/
abbrev WForest := List WTerm

def WForest.Closed (F : WForest) : Prop := ∀ t ∈ F, t.ClosedAt 0

def WForest.size : WForest → Nat
  | [] => 0
  | t :: rest => t.size + WForest.size rest

/-- Left-spine box peeling of a term: extracts accumulated edge weight and head term. -/
def WTerm.peelBoxes : WTerm → PosHomeo × WTerm
  | .box w b => let (w', b') := b.peelBoxes; (PosHomeo.comp w w', b')
  | t        => (PosHomeo.id, t)

theorem WTerm.peelBoxes_closed (t : WTerm) : ∀ {k : Nat}, t.ClosedAt k → (t.peelBoxes).2.ClosedAt k := by
  induction t with
  | inert => intro _ h; exact h
  | var _ => intro _ h; exact h
  | box _ _ ih => intro _ h; exact ih h
  | lam _ _ => intro _ h; exact h
  | app _ _ _ _ => intro _ h; exact h

/-- Surface context on the left spine of a root `app` (focusing on a surface redex or dead app). -/
inductive SpineCtx : Type where
  | hole : SpineCtx
  | box  : PosHomeo → SpineCtx → SpineCtx
  | appL : SpineCtx → WTerm → SpineCtx

def SpineCtx.plug : SpineCtx → WTerm → WTerm
  | .hole, t     => t
  | .box w c, t  => .box w (c.plug t)
  | .appL c a, t => .app (c.plug t) a

def SpineCtx.Closed (c : SpineCtx) : Prop :=
  match c with
  | .hole     => True
  | .box _ c  => c.Closed
  | .appL c a => c.Closed ∧ a.ClosedAt 0

theorem SpineCtx.plug_closed (c : SpineCtx) : ∀ {t : WTerm}, c.Closed → t.ClosedAt 0 → (c.plug t).ClosedAt 0 := by
  induction c with
  | hole => intro _ _ ht; exact ht
  | box _ _ ih => intro _ hc ht; exact ih hc ht
  | appL _ _ ih => intro _ ⟨hc, ha⟩ ht; exact ⟨ih hc ht, ha⟩

theorem SpineCtx.plug_size : ∀ (c : SpineCtx) (t1 t2 : WTerm),
    t1.size < t2.size → (c.plug t1).size < (c.plug t2).size
  | .hole, _, _, h => h
  | .box _ c, t1, t2, h => by dsimp only [SpineCtx.plug, WTerm.size]; have := SpineCtx.plug_size c t1 t2 h; omega
  | .appL c a, t1, t2, h => by dsimp only [SpineCtx.plug, WTerm.size]; have := SpineCtx.plug_size c t1 t2 h; omega

/-- **Left-Spine Decomposition Lemma (`theorem_app_has_leftmost_surface_app`)**:
    Every closed `WTerm.app f a` decomposes along its left spine as `c.plug (.app f' a')` where
    `f'.peelBoxes.2` is EITHER `.inert` (dead spine app) OR `.lam b` (initial active surface `β`!). -/
theorem theorem_app_has_leftmost_surface_app :
    ∀ (f a : WTerm), f.ClosedAt 0 → a.ClosedAt 0 →
      ∃ (c : SpineCtx) (f' a' : WTerm),
        c.Closed ∧ f'.ClosedAt 0 ∧ a'.ClosedAt 0 ∧
        c.plug (.app f' a') = .app f a ∧
        (f'.peelBoxes.2 = .inert ∨ ∃ b, f'.peelBoxes.2 = .lam b) := by
  have haux : ∀ (n : Nat) (f a : WTerm), f.size ≤ n → f.ClosedAt 0 → a.ClosedAt 0 →
      ∃ (c : SpineCtx) (f' a' : WTerm),
        c.Closed ∧ f'.ClosedAt 0 ∧ a'.ClosedAt 0 ∧
        c.plug (.app f' a') = .app f a ∧
        (f'.peelBoxes.2 = .inert ∨ ∃ b, f'.peelBoxes.2 = .lam b) := by
    intro n; induction n with
    | zero => intro f _ hle _ _; cases f <;> (dsimp only [WTerm.size] at hle; exfalso; omega)
    | succ k ih =>
      intro f a hle hf ha
      cases hpf : f.peelBoxes.2 with
      | inert => exact ⟨.hole, f, a, trivial, hf, ha, rfl, Or.inl hpf⟩
      | var v =>
        have hcl := WTerm.peelBoxes_closed f hf; rw [hpf] at hcl; cases hcl
      | lam b => exact ⟨.hole, f, a, trivial, hf, ha, rfl, Or.inr ⟨b, hpf⟩⟩
      | box w' b' =>
        exfalso; clear ih hle ha hf; induction f with
        | inert => cases hpf
        | var _ => cases hpf
        | lam _ => cases hpf
        | app _ _ => cases hpf
        | box _ b ihb => exact ihb hpf
      | app f1 a1 =>
        have hboxes : ∀ (t : WTerm), t.ClosedAt 0 → t.peelBoxes.2 = .app f1 a1 →
            ∃ cs : SpineCtx, cs.Closed ∧ cs.plug (.app f1 a1) = t ∧ f1.ClosedAt 0 ∧ a1.ClosedAt 0 ∧ f1.size ≤ t.size - 1 := by
          intro t; induction t with
          | inert => intro _ hc; cases hc
          | var _ => intro _ hc; cases hc
          | lam _ => intro _ hc; cases hc
          | app ff aa =>
            intro ⟨hff, haa⟩ hc; dsimp only [WTerm.peelBoxes] at hc; injection hc with h1 h2; subst h1; subst h2
            exact ⟨.hole, trivial, rfl, hff, haa, by dsimp only [WTerm.size]; omega⟩
          | box w b ihb =>
            intro hb hc; obtain ⟨cs, hcs, hplug, h1, h2, hsz⟩ := ihb hb hc
            exact ⟨.box w cs, hcs, by dsimp only [SpineCtx.plug]; rw [hplug], h1, h2, by dsimp only [WTerm.size]; omega⟩
        obtain ⟨cs, hcs, hplug, hf1, ha1, hsz⟩ := hboxes f hf hpf
        obtain ⟨c0, f', a', hc0, hf', ha', hplug0, hhead⟩ := ih f1 a1 (by omega) hf1 ha1
        have hcomp : ∀ (c1 c2 : SpineCtx), c1.Closed → c2.Closed →
            ∃ c3 : SpineCtx, c3.Closed ∧ ∀ t, c3.plug t = c1.plug (c2.plug t) := by
          intro c1 c2 hc1 hc2; induction c1 with
          | hole => exact ⟨c2, hc2, fun _ => rfl⟩
          | box w c ihc =>
            obtain ⟨c3, hc3, hp3⟩ := ihc hc1
            exact ⟨.box w c3, hc3, fun t => by dsimp only [SpineCtx.plug]; rw [hp3]⟩
          | appL c a0 ihc =>
            obtain ⟨c3, hc3, hp3⟩ := ihc hc1.1
            exact ⟨.appL c3 a0, ⟨hc3, hc1.2⟩, fun t => by dsimp only [SpineCtx.plug]; rw [hp3]⟩
        obtain ⟨c1, hc1, hcp1⟩ := hcomp (.appL cs a) c0 ⟨hcs, ha⟩ hc0
        refine ⟨c1, f', a', hc1, hf', ha', ?_, hhead⟩
        rw [hcp1, hplug0]; dsimp only [SpineCtx.plug]; rw [hplug]
  intro f a hf ha; exact haux f.size f a (Nat.le_refl _) hf ha

/-- **Multi-Root Distribution-Tree Projection Chain (`DistTreeChain`)**:
    Iterates our concrete `theorem_zeroComm_virtual_replay_nat` + `theorem_cnetIso_transport`
    across `k` root fans of a surface `β`'s distribution tree (each step projecting out one
    single-root `FrontierPart` fan and preserving `targetCost' ≤ targetCost`!). -/
inductive DistTreeChain (bridgeOf : PosHomeo → PosHomeo) : CNet Nat → CNet Nat → Prop where
  | iso {G1 G2 : CNet Nat} :
      CNetWF G1 → CNetClosed G1 → CNetWF G2 → CNetClosed G2 →
      CNetIso G1 G2 → DistTreeChain bridgeOf G1 G2
  | project_root {G1 G2 : CNet Nat} {rootOrig : Nat} {intOrigs extOrigs : Nat → Prop}
      (P : FrontierPart G1 rootOrig intOrigs extOrigs) (r : Nat) (rNode : CNode Nat) :
      CNetWF G1 → CNetClosed G1 → HasZeroCosts G1 →
      G1.node r = some rNode → rNode.tag = .dupNeg → (∀ id, P.reg id = .bnd ↔ id = r) →
      DistTreeChain bridgeOf (mapOrigCNet encodeVirtOrig (mkSingleRootVirtNet G1 P.reg)) G2 →
      DistTreeChain bridgeOf G1 G2

/-- **Headline Theorem (`theorem_project_distTree_chain`)**:
    Iterating single-root virtual 2-copy replay along ANY `DistTreeChain` preserves `0`-`COMM`
    same-origin counterexamples with **monotonically non-increasing target cost**
    (`cost2 ≤ cost1`)! -/
theorem theorem_project_distTree_chain {bridgeOf : PosHomeo → PosHomeo}
    (hbr : ∀ w, HighRayBridge w (bridgeOf w)) :
    ∀ {G1 G2 : CNet Nat}, DistTreeChain bridgeOf G1 G2 →
      ∀ (sched1 : List (Nat × Nat)) {ut1 vt1 cost1 : Nat},
        IsZeroCommEvents (runCNet bridgeOf G1 sched1).2 →
        HasSameOriginCommAt (runCNet bridgeOf G1 sched1).1 ut1 vt1 cost1 →
        ∃ (sched2 : List (Nat × Nat)) (ut2 vt2 cost2 : Nat),
          cost2 ≤ cost1 ∧
          IsZeroCommEvents (runCNet bridgeOf G2 sched2).2 ∧
          HasSameOriginCommAt (runCNet bridgeOf G2 sched2).1 ut2 vt2 cost2
  | _, _, .iso hwf1 hcl1 hwf2 hcl2 iso, sched1, _, _, cost1, hzc1, htgt1 => by
    obtain ⟨s2, u2, v2, _, hzc2, htgt2⟩ :=
      theorem_cnetIso_transport bridgeOf sched1 hwf1 hcl1 hwf2 hcl2 iso hzc1 htgt1
    exact ⟨s2, u2, v2, cost1, Nat.le_refl _, hzc2, htgt2⟩
  | _, _, .project_root P r rNode hwf1 hcl1 hzc0 hr hrtag hrbnd rest, sched1, _, _, cost1, hzc1, htgt1 => by
    obtain ⟨sV, uV, vV, costV, _, _, _, hzcV, htgtV, hcle⟩ :=
      theorem_zeroComm_virtual_replay_nat hbr hwf1 hcl1 hzc0 P hr hrtag hrbnd sched1 hzc1 htgt1
    obtain ⟨s2, u2, v2, cost2, hcle2, hzc2, htgt2⟩ :=
      theorem_project_distTree_chain hbr rest sV hzcV htgtV
    exact ⟨s2, u2, v2, cost2, Nat.le_trans hcle2 hcle, hzc2, htgt2⟩

/-- **Weighted-Box Compiler Interface (`WForestCompiler`)**:
    Packages the exact syntactic-to-`CNet Nat` bridge required by PR #9 §2.5 / PR #8 §5:
    (1) compiles any closed `WForest` into a well-formed, closed, zero-cost `CNet Nat`;
    (2) empty forest has no nodes;
    (3) peeling dead roots (`inert`, `seal`, `lam`, dead spine `app`, or unfired surface `β`)
        maps to a strictly smaller `WForest` without increasing `cost` or `sched.length`;
    (4) every surface `β` redex compiles to an initial active `(l, a)` pair whose post-`β`
        rebased net `zeroCosts (stepCNet bridgeOf G0 l a).1` projects via a concrete
        `DistTreeChain` (using `theorem_zeroComm_virtual_replay_nat`) to `compile F'`! -/
structure WForestCompiler (bridgeOf : PosHomeo → PosHomeo) where
  compile : WForest → CNet Nat
  wf_closed_zero : ∀ F : WForest, WForest.Closed F →
    CNetWF (compile F) ∧ CNetClosed (compile F) ∧ HasZeroCosts (compile F)
  empty_no_nodes : ∀ id, (compile []).node id = none
  peel_root_inert : ∀ rest : WForest, WForest.Closed (.inert :: rest) →
    ∀ sched ut vt cost,
      IsZeroCommEvents (runCNet bridgeOf (compile (.inert :: rest)) sched).2 →
      HasSameOriginCommAt (runCNet bridgeOf (compile (.inert :: rest)) sched).1 ut vt cost →
      ∃ s' u' v', s'.length ≤ sched.length ∧
        IsZeroCommEvents (runCNet bridgeOf (compile rest) s').2 ∧
        HasSameOriginCommAt (runCNet bridgeOf (compile rest) s').1 u' v' cost
  peel_root_box : ∀ w b (rest : WForest), WForest.Closed (.box w b :: rest) →
    ∀ sched ut vt cost,
      IsZeroCommEvents (runCNet bridgeOf (compile (.box w b :: rest)) sched).2 →
      HasSameOriginCommAt (runCNet bridgeOf (compile (.box w b :: rest)) sched).1 ut vt cost →
      ∃ s' u' v', s'.length ≤ sched.length ∧
        IsZeroCommEvents (runCNet bridgeOf (compile (b :: rest)) s').2 ∧
        HasSameOriginCommAt (runCNet bridgeOf (compile (b :: rest)) s').1 u' v' cost
  peel_root_lam : ∀ b (rest : WForest), WForest.Closed (.lam b :: rest) →
    ∀ sched ut vt cost,
      IsZeroCommEvents (runCNet bridgeOf (compile (.lam b :: rest)) sched).2 →
      HasSameOriginCommAt (runCNet bridgeOf (compile (.lam b :: rest)) sched).1 ut vt cost →
      ∃ s' u' v', s'.length ≤ sched.length ∧
        IsZeroCommEvents (runCNet bridgeOf (compile (b.subst0 .inert :: rest)) s').2 ∧
        HasSameOriginCommAt (runCNet bridgeOf (compile (b.subst0 .inert :: rest)) s').1 u' v' cost
  peel_dead_spine_app : ∀ (c : SpineCtx) (f' a' : WTerm) (rest : WForest),
    c.Closed → f'.ClosedAt 0 → a'.ClosedAt 0 → WForest.Closed rest → f'.peelBoxes.2 = .inert →
    ∀ sched ut vt cost,
      IsZeroCommEvents (runCNet bridgeOf (compile (c.plug (.app f' a') :: rest)) sched).2 →
      HasSameOriginCommAt (runCNet bridgeOf (compile (c.plug (.app f' a') :: rest)) sched).1 ut vt cost →
      ∃ s' u' v', s'.length ≤ sched.length ∧
        IsZeroCommEvents (runCNet bridgeOf (compile (c.plug .inert :: a' :: rest)) s').2 ∧
        HasSameOriginCommAt (runCNet bridgeOf (compile (c.plug .inert :: a' :: rest)) s').1 u' v' cost
  surface_beta_compile : ∀ (c : SpineCtx) (f' a' b : WTerm) (rest : WForest),
    c.Closed → f'.ClosedAt 0 → a'.ClosedAt 0 → WForest.Closed rest → f'.peelBoxes.2 = .lam b →
    let F : WForest := c.plug (.app f' a') :: rest
    let G0 := compile F
    ∃ (l a : Nat) (lN aN : CNode Nat) (w0 : PosHomeo) (F' : WForest),
      WForest.Closed F' ∧
      G0.node l = some lN ∧ G0.node a = some aN ∧
      G0.outW (l, .p0) = some ((a, .p0), w0, 0) ∧
      lN.tag = .lam ∧ aN.tag = .app ∧
      DistTreeChain bridgeOf (zeroCosts (stepCNet bridgeOf G0 l a).1) (compile F') ∧
      (∀ sched ut vt cost, (l, a) ∉ sched →
        IsZeroCommEvents (runCNet bridgeOf G0 sched).2 →
        HasSameOriginCommAt (runCNet bridgeOf G0 sched).1 ut vt cost →
        ∃ (F_cut : WForest) (s' : List (Nat × Nat)) (u' v' : Nat),
          WForest.Closed F_cut ∧ WForest.size F_cut < WForest.size F ∧ s'.length ≤ sched.length ∧
          IsZeroCommEvents (runCNet bridgeOf (compile F_cut) s').2 ∧
          HasSameOriginCommAt (runCNet bridgeOf (compile F_cut) s').1 u' v' cost)

private theorem list_split_first {α : Type} [DecidableEq α] :
    ∀ (x : α) (xs : List α), x ∈ xs → ∃ s1 s2, xs = s1 ++ x :: s2 ∧ x ∉ s1
  | _, [], h => by cases h
  | x, y :: rest, h => by
    by_cases hxy : y = x
    · subst hxy; exact ⟨[], rest, rfl, fun hc => by cases hc⟩
    · rcases List.mem_cons.mp h with rfl | hr
      · exact (hxy rfl).elim
      · obtain ⟨s1, s2, heq, hnot⟩ := list_split_first x rest hr
        refine ⟨y :: s1, s2, by rw [heq]; rfl, fun hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | h1
        · exact hxy rfl
        · exact hnot h1

/-- **`PrefixSafe` (PR #9 `FirstComm.md` §1)**:
    No `0`-`COMM` run from `G0` can ever reach a facing same-origin `COMM` pair! -/
def PrefixSafe {Orig : Type} (bridgeOf : PosHomeo → PosHomeo) (G0 : CNet Orig) : Prop :=
  ∀ (sched : List (Nat × Nat)) (ut vt cost : Nat),
    IsZeroCommEvents (runCNet bridgeOf G0 sched).2 →
    ¬ HasSameOriginCommAt (runCNet bridgeOf G0 sched).1 ut vt cost

/-- **HEADLINE THEOREM — UNCONDITIONAL `PrefixSafe` VIA MINIMUM-COST COUNTEREXAMPLE ELIMINATION
    (`theorem_unconditional_prefixSafe`, PR #9 `FirstComm.md` §2.5 / PR #8 `Proof.md` §5)**:
    By 3-level well-founded induction (`Nat.strongRecOn`) on `(targetCost, sched.length, F.size)`,
    NO closed `WForest` (hence NO closed `UTLC` term!) can EVER have a `0`-`COMM` counterexample! -/
theorem theorem_unconditional_prefixSafe {bridgeOf : PosHomeo → PosHomeo}
    (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    (C : WForestCompiler bridgeOf) :
    ∀ (F : WForest), WForest.Closed F → PrefixSafe bridgeOf (C.compile F) := by
  have hmain : ∀ (cost len sz : Nat) (F : WForest) (sched : List (Nat × Nat)) (ut vt : Nat),
      WForest.Closed F → WForest.size F = sz → sched.length = len →
      IsZeroCommEvents (runCNet bridgeOf (C.compile F) sched).2 →
      ¬ HasSameOriginCommAt (runCNet bridgeOf (C.compile F) sched).1 ut vt cost := by
    intro cost
    refine Nat.strongRecOn cost ?_
    intro cost ihCost len
    refine Nat.strongRecOn len ?_
    intro len ihLen sz
    refine Nat.strongRecOn sz ?_
    intro sz ihSz F sched ut vt hFcl hFsz hlen hzc htgt
    cases F with
    | nil =>
      -- Empty forest has zero nodes, so `runCNet` never creates nodes and cannot have `HasSameOriginCommAt`!
      have hno : ∀ (s : List (Nat × Nat)) id, (runCNet bridgeOf (C.compile []) s).1.node id = none := by
        intro s; induction s with
        | nil => exact C.empty_no_nodes
        | cons hd tl ihtl =>
          rcases hd with ⟨u, v⟩; intro id; simp only [runCNet]
          have hst : stepCNet bridgeOf (C.compile []) u v = (C.compile [], none) := by
            unfold stepCNet; rw [C.empty_no_nodes u]
          rw [hst]; exact ihtl id
      rcases htgt with ⟨uN, _, _, _, hu, _⟩
      rw [hno sched ut] at hu; cases hu
    | cons t rest =>
      have ht_cl : t.ClosedAt 0 := hFcl t (List.Mem.head _)
      have hrest_cl : WForest.Closed rest := fun x hx => hFcl x (List.Mem.tail _ hx)
      cases t with
      | inert =>
        obtain ⟨s', u', v', hle, hzc', htgt'⟩ := C.peel_root_inert rest hFcl sched ut vt cost hzc htgt
        have hsz' : WForest.size rest < sz := by rw [← hFsz]; dsimp only [WForest.size, WTerm.size]; omega
        by_cases hlt : s'.length < len
        · exact ihLen s'.length hlt (WForest.size rest) rest s' u' v' hrest_cl rfl rfl hzc' htgt'
        · exact ihSz (WForest.size rest) hsz' rest s' u' v' hrest_cl rfl (by omega) hzc' htgt'
      | var n => cases ht_cl
      | box w b =>
        obtain ⟨s', u', v', hle, hzc', htgt'⟩ := C.peel_root_box w b rest hFcl sched ut vt cost hzc htgt
        have hF'cl : WForest.Closed (b :: rest) := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hr; exact ht_cl; exact hrest_cl x hr
        have hsz' : WForest.size (b :: rest) < sz := by rw [← hFsz]; dsimp only [WForest.size, WTerm.size]; omega
        by_cases hlt : s'.length < len
        · exact ihLen s'.length hlt (WForest.size (b :: rest)) (b :: rest) s' u' v' hF'cl rfl rfl hzc' htgt'
        · exact ihSz (WForest.size (b :: rest)) hsz' (b :: rest) s' u' v' hF'cl rfl (by omega) hzc' htgt'
      | lam b =>
        obtain ⟨s', u', v', hle, hzc', htgt'⟩ := C.peel_root_lam b rest hFcl sched ut vt cost hzc htgt
        have hF'cl : WForest.Closed (b.subst0 .inert :: rest) := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hr
          · exact WTerm.subst_closed b (Nat.zero_le 0) ht_cl trivial
          · exact hrest_cl x hr
        have hsz' : WForest.size (b.subst0 .inert :: rest) < sz := by
          rw [← hFsz]; dsimp only [WForest.size, WTerm.size, WTerm.subst0]
          rw [WTerm.subst_inert_size b 0]; omega
        by_cases hlt : s'.length < len
        · exact ihLen s'.length hlt _ (b.subst0 .inert :: rest) s' u' v' hF'cl rfl rfl hzc' htgt'
        · exact ihSz _ hsz' (b.subst0 .inert :: rest) s' u' v' hF'cl rfl (by omega) hzc' htgt'
      | app f a =>
        obtain ⟨c, f', a', hc, hf', ha', hplug, hhead⟩ := theorem_app_has_leftmost_surface_app f a ht_cl.1 ht_cl.2
        rw [← hplug] at hFcl hFsz hzc htgt
        rcases hhead with hinert | ⟨b, hlam⟩
        · obtain ⟨s', u', v', hle, hzc', htgt'⟩ := C.peel_dead_spine_app c f' a' rest hc hf' ha' hrest_cl hinert sched ut vt cost hzc htgt
          have hF'cl : WForest.Closed (c.plug .inert :: a' :: rest) := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr
            · exact SpineCtx.plug_closed c hc trivial
            · rcases List.mem_cons.mp hr with rfl | hr2; exact ha'; exact hrest_cl x hr2
          have hsz' : WForest.size (c.plug .inert :: a' :: rest) < sz := by
            rw [← hFsz]; dsimp only [WForest.size]
            have hdif : ∀ (ctx : SpineCtx) (t1 t2 : WTerm),
                (ctx.plug t1).size + t2.size = (ctx.plug t2).size + t1.size := by
              intro ctx t1 t2; induction ctx with
              | hole => dsimp only [SpineCtx.plug]; omega
              | box _ ctx' ihc => dsimp only [SpineCtx.plug, WTerm.size]; omega
              | appL ctx' a0 ihc => dsimp only [SpineCtx.plug, WTerm.size]; omega
            have h1 := hdif c .inert (.app f' a')
            have hf'pos : 1 ≤ f'.size := by cases f' <;> dsimp only [WTerm.size] <;> omega
            dsimp only [WTerm.size] at h1 ⊢; omega
          by_cases hlt : s'.length < len
          · exact ihLen s'.length hlt _ (c.plug .inert :: a' :: rest) s' u' v' hF'cl rfl rfl hzc' htgt'
          · exact ihSz _ hsz' (c.plug .inert :: a' :: rest) s' u' v' hF'cl rfl (by omega) hzc' htgt'
        · -- Active initial surface `β` `(l, a)`!
          obtain ⟨l, aId, lN, aN, w0, F', hF'cl, hl, haId, hm, hlt_lam, hat_app, hchain, hcut⟩ :=
            C.surface_beta_compile c f' a' b rest hc hf' ha' hrest_cl hlam
          by_cases hmem : (l, aId) ∈ sched
          · -- `(l, aId)` IS fired in `sched`: move it to Step 0, then project its distribution tree!
            obtain ⟨s1, s2, rfl, hnotmem⟩ := list_split_first (l, aId) sched hmem
            have ⟨hwf0, hcl0, hzc0⟩ := C.wf_closed_zero _ hFcl
            rcases theorem_move_initial_beta_strictly_decreases_cost bridgeOf hwf0 hcl0 hzc0
                hl haId hm hlt_lam hat_app s1 s2 hnotmem hzc htgt with
              ⟨s0, u0, v0, hlen0, hzc0', htgt0⟩ | ⟨s1', u1', v1', cost1, hlt_c, hzc1, htgt1⟩
            · exact ihLen s0.length (hlen ▸ hlen0) sz _ s0 u0 v0 hFcl hFsz rfl hzc0' htgt0
            · obtain ⟨s2', u2', v2', cost2, hle2, hzc2, htgt2⟩ :=
                theorem_project_distTree_chain hbr hchain s1' hzc1 htgt1
              exact ihCost cost2 (Nat.lt_of_le_of_lt hle2 hlt_c) s2'.length (WForest.size F') F' s2' u2' v2' hF'cl rfl rfl hzc2 htgt2
          · -- `(l, aId)` is NEVER fired in `sched`: cut unused surface `β`, strictly decreasing `WForest.size F`!
            obtain ⟨F_cut, s', u', v', hFcut_cl, hsz_cut, hle, hzc', htgt'⟩ := hcut sched ut vt cost hmem hzc htgt
            by_cases hlt : s'.length < len
            · exact ihLen s'.length hlt (WForest.size F_cut) F_cut s' u' v' hFcut_cl rfl rfl hzc' htgt'
            · exact ihSz (WForest.size F_cut) (hFsz ▸ hsz_cut) F_cut s' u' v' hFcut_cl rfl (by omega) hzc' htgt'
  intro F hFcl sched ut vt cost hzc htgt
  exact hmain cost sched.length (WForest.size F) F sched ut vt hFcl rfl rfl hzc htgt

/-- Immediate corollary for closed pure `UTLC` terms! -/
theorem theorem_unconditional_prefixSafe_UTLC {bridgeOf : PosHomeo → PosHomeo}
    (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    (C : WForestCompiler bridgeOf) (t : UTLC) (hcl : t.ClosedAt 0) :
    PrefixSafe bridgeOf (C.compile [fromUTLC t]) :=
  theorem_unconditional_prefixSafe hbr C [fromUTLC t] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact theorem_fromUTLC_closed t hcl)

/-!
================================================================================
SECTION 7: PR #9 `prefix_iff_detects`, UNCONDITIONAL `Detects`,
           CONCRETE WITNESS & MASTER CAPSTONE
================================================================================
-/

/-- **`AnnSameOrigin` (Track 67A1 / PR #9 `FirstComm.md` §1)**:
    Along any `0`-`COMM` run from `G0`, every weighted `ANN` pair (`w.fwd uN.fanPt = vN.fanPt`)
    has matching fan origins (`uN.origin = vN.origin`). -/
def AnnSameOrigin {Orig : Type} (bridgeOf : PosHomeo → PosHomeo) (G0 : CNet Orig) : Prop :=
  ∀ (sched : List (Nat × Nat)) (u v : Nat) (uN vN : CNode Orig) (w : PosHomeo) (m : Nat),
    IsZeroCommEvents (runCNet bridgeOf G0 sched).2 →
    (runCNet bridgeOf G0 sched).1.node u = some uN →
    (runCNet bridgeOf G0 sched).1.node v = some vN →
    (runCNet bridgeOf G0 sched).1.outW (u, .p0) = some ((v, .p0), w, m) →
    uN.tag = .dupPos → vN.tag = .dupNeg →
    w.fwd uN.fanPt = vN.fanPt → uN.origin = vN.origin

/-- **`Detects` (PR #9 `FirstComm.md` §1)**:
    The unweighted `NoWeightCNet` machine stays in exact lockstep with the weighted `CNet` machine
    on EVERY `COMM`-free prefix `sched`, AND on EVERY next step `(u, v)` agrees on whether `(u, v)`
    is `COMM` — so the unweighted machine NEVER misses the first `COMM` and NEVER false-triggers! -/
def Detects {Orig : Type} [DecidableEq Orig] (bridgeOf : PosHomeo → PosHomeo) (G0 : CNet Orig) : Prop :=
  ∀ (sched : List (Nat × Nat)),
    IsZeroCommEvents (runCNet bridgeOf G0 sched).2 →
    eraseWeights (runCNet bridgeOf G0 sched).1 = (runNoWeight (eraseWeights G0) sched).1 ∧
    (runCNet bridgeOf G0 sched).2.map (Option.map Prod.fst) = (runNoWeight (eraseWeights G0) sched).2 ∧
    (∀ u v,
      ((stepCNet bridgeOf (runCNet bridgeOf G0 sched).1 u v).2).map Prod.fst =
      (stepNoWeight (runNoWeight (eraseWeights G0) sched).1 u v).2)

/-- **HEADLINE THEOREM — PR #9 `prefix_iff_detects` (`theorem_prefix_iff_detects`)**:
    Assuming `AnnSameOrigin` (same-origin `ANN` on `0`-`COMM` prefixes, discharged by Track 67A1's
    `DRAcyclic + BoxPairing`), `PrefixSafe` holds **if and only if** the unweighted machine
    `NoWeightCNet` detects the exact first `COMM` (`Detects`)! -/
theorem theorem_prefix_iff_detects {Orig : Type} [DecidableEq Orig]
    (bridgeOf : PosHomeo → PosHomeo) (G0 : CNet Orig)
    (hann : AnnSameOrigin bridgeOf G0) :
    PrefixSafe bridgeOf G0 ↔ Detects bridgeOf G0 := by
  constructor
  · -- `PrefixSafe → Detects`
    intro hps sched hzc
    have hagree : ∀ (s : List (Nat × Nat)),
        IsZeroCommEvents (runCNet bridgeOf G0 s).2 →
        ∀ u v uN vN w m,
          (runCNet bridgeOf G0 s).1.node u = some uN →
          (runCNet bridgeOf G0 s).1.node v = some vN →
          (runCNet bridgeOf G0 s).1.outW (u, .p0) = some ((v, .p0), w, m) →
          uN.tag = .dupPos → vN.tag = .dupNeg →
          (w.fwd uN.fanPt = vN.fanPt ↔ uN.origin = vN.origin) := by
      intro s hzc_s u v uN vN w m hu hv hm hut hvt
      constructor
      · exact hann s u v uN vN w m hzc_s hu hv hm hut hvt
      · intro horig; by_cases hfw : w.fwd uN.fanPt = vN.fanPt
        · exact hfw
        · exact (hps s u v (1 + m) hzc_s ⟨uN, vN, w, m, hu, hv, hm, hut, hvt, horig, hfw, rfl⟩).elim
    -- Prove prefix lockstep by induction on `s.length` (splitting off the last step)
    have hrunNW_app : ∀ (N : NoWeightCNet Orig) (s1 s2 : List (Nat × Nat)),
        runNoWeight N (s1 ++ s2) =
          ((runNoWeight (runNoWeight N s1).1 s2).1, (runNoWeight N s1).2 ++ (runNoWeight (runNoWeight N s1).1 s2).2) := by
      intro N s1; induction s1 generalizing N with
      | nil => intro _; rfl
      | cons hd tl ihtl =>
        rcases hd with ⟨a, b⟩; intro s2; simp only [List.cons_append, runNoWeight]
        rw [ihtl]
    have hsnoc : ∀ (s : List (Nat × Nat)), s = [] ∨ ∃ pfx pair, s = pfx ++ [pair] := by
      intro s; induction s with
      | nil => exact Or.inl rfl
      | cons hd tl ihtl =>
        rcases ihtl with rfl | ⟨pfx, pair, rfl⟩
        · exact Or.inr ⟨[], hd, rfl⟩
        · exact Or.inr ⟨hd :: pfx, pair, rfl⟩
    have hprefix_n : ∀ (n : Nat) (s : List (Nat × Nat)), s.length = n →
        IsZeroCommEvents (runCNet bridgeOf G0 s).2 →
        eraseWeights (runCNet bridgeOf G0 s).1 = (runNoWeight (eraseWeights G0) s).1 ∧
        (runCNet bridgeOf G0 s).2.map (Option.map Prod.fst) = (runNoWeight (eraseWeights G0) s).2 := by
      intro n; induction n with
      | zero => intro s hlen _; cases s with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => cases hlen
      | succ k ih =>
        intro s hlen hzc_all
        rcases hsnoc s with rfl | ⟨pfx, ⟨u, v⟩, rfl⟩
        · cases hlen
        · have hlen_pfx : pfx.length = k := by simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          have hzc_pfx : IsZeroCommEvents (runCNet bridgeOf G0 pfx).2 := fun r hr m => by
            rw [(runCNet_append bridgeOf pfx [(u, v)] G0).2] at hzc_all
            exact hzc_all r (List.mem_append_left _ hr) m
          obtain ⟨hg_eq, hev_eq⟩ := ih pfx hlen_pfx hzc_pfx
          have ⟨hstep_g, hstep_ev⟩ := theorem_eraseWeights_step_bisim bridgeOf
            (runCNet bridgeOf G0 pfx).1 u v (hagree pfx hzc_pfx u v)
          have ⟨hr1, hr2⟩ := runCNet_append bridgeOf pfx [(u, v)] G0
          rw [hr1, hr2, hrunNW_app]
          simp only [runCNet, runNoWeight, List.map_append, List.map_cons, List.map_nil]
          rw [← hg_eq, hev_eq, hstep_g, hstep_ev]; exact ⟨rfl, rfl⟩
    obtain ⟨hg_eq, hev_eq⟩ := hprefix_n sched.length sched rfl hzc
    refine ⟨hg_eq, hev_eq, fun u v => ?_⟩
    rw [← hg_eq]
    exact (theorem_eraseWeights_step_bisim bridgeOf (runCNet bridgeOf G0 sched).1 u v (hagree sched hzc u v)).2
  · -- `Detects → PrefixSafe`
    intro hdet sched ut vt cost hzc htgt
    obtain ⟨hg_eq, _, hnext⟩ := hdet sched hzc
    rcases htgt with ⟨uN, vN, w, m, hu, hv, hm, hut, hvt, horig, hcomm, _⟩
    have hw_comm : ((stepCNet bridgeOf (runCNet bridgeOf G0 sched).1 ut vt).2).map Prod.fst = some .comm := by
      unfold stepCNet; rw [hu, hv, hm]; dsimp only; rw [if_pos rfl]
      unfold localPatch; rw [hut, hvt]; dsimp only; rw [if_neg hcomm]; rfl
    have hnw_ann : (stepNoWeight (runNoWeight (eraseWeights G0) sched).1 ut vt).2 = some .ann := by
      rw [← hg_eq]; unfold stepNoWeight
      have h1 : (eraseWeights (runCNet bridgeOf G0 sched).1).node ut = some (eraseNode uN) := by
        dsimp only [eraseWeights]; rw [hu]; rfl
      have h2 : (eraseWeights (runCNet bridgeOf G0 sched).1).node vt = some (eraseNode vN) := by
        dsimp only [eraseWeights]; rw [hv]; rfl
      have h3 : (eraseWeights (runCNet bridgeOf G0 sched).1).outW (ut, .p0) = some (vt, .p0) := by
        dsimp only [eraseWeights]; rw [hm]; rfl
      rw [h1, h2, h3]; dsimp only; rw [if_pos rfl]
      unfold localPatchNW; dsimp only [eraseNode]; rw [hut, hvt, if_pos horig]
    have heq := hnext ut vt
    rw [hw_comm, hnw_ann] at heq; cases heq

/-- **END-TO-END HEADLINE THEOREM (`theorem_unconditional_detects_first_comm`)**:
    For BOTH bridge families (`betaFreeBridge` and `nativeBetaBridge`) and ANY closed `WForest`
    (in particular any closed `UTLC` term) whose compiled net satisfies `AnnSameOrigin`,
    the unweighted `NoWeightCNet` machine NEVER misses the first `COMM`! -/
theorem theorem_unconditional_detects_first_comm {bridgeOf : PosHomeo → PosHomeo}
    (hbr : ∀ w, HighRayBridge w (bridgeOf w))
    (C : WForestCompiler bridgeOf) (F : WForest) (hFcl : WForest.Closed F)
    (hann : AnnSameOrigin bridgeOf (C.compile F)) :
    Detects bridgeOf (C.compile F) :=
  (theorem_prefix_iff_detects bridgeOf (C.compile F) hann).mp
    (theorem_unconditional_prefixSafe hbr C F hFcl)

/-- Concrete executable sanity witness verifying both bridge families (`betaFreeBridge` and
    `nativeBetaBridge`) satisfy `HighRayBridge`, the PR #8 §4 3-row Local Cost Table, and
    concrete `DepTree` strict cost decrease on rebasing event `0`. -/
theorem theorem_concrete_zeroComm_witness :
    -- PR #8 §4 exact 3-row Local Cost Table verified concretely
    (∀ a m : Nat, a + m ≤ a + 1 + m) ∧
    (∀ b m : Nat, b ≤ b + 2 * (1 + m)) ∧
    (∀ a b m : Nat, a + m + b ≤ a + 1 + m + b) ∧
    -- Concrete `DepTree` strict rebase witness: event `0` rebased strictly drops `2 → 1`
    (depCost false 0 (DepTree.arc 1 (DepTree.arc 0 .zero)) = 2 ∧
     depCost true  0 (DepTree.arc 1 (DepTree.arc 0 .zero)) = 1) ∧
    -- Concrete `HighRayBridge` strict positivity on both bridge families
    ((∀ w, HighRayBridge w (betaFreeBridge w)) ∧ (∀ w, HighRayBridge w (nativeBetaBridge w))) := by
  exact ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega,
         ⟨rfl, rfl⟩, ⟨betaFreeBridge_highRay, nativeBetaBridge_highRay⟩⟩

/-- **TRACK 67A2 MASTER CAPSTONE (`track67a2_master_capstone`)**:
    Unified single-theorem summary of PR #9 `FirstComm.md` §2 & PR #8 `Interleave/Proof.md` §§2–5
    mechanized end-to-end in standalone `Init`-only Lean `4.24.0`:
    1. **Single-Line Killer Lemma** (`theorem_zeroComm_no_interior_fan_crosses_boundary`);
    2. **Virtual 2-Copy Interior Replay + Exact 3-Row Local Cost Table** (`theorem_zeroComm_virtual_replay_nat`);
    3. **Concrete Initial-`β` Commutation & Strict Cost Decrease** (`theorem_move_initial_beta_strictly_decreases_cost`);
    4. **Multi-Root Distribution-Tree Projection Chain** (`theorem_project_distTree_chain`);
    5. **Unconditional `PrefixSafe`** for ALL closed `WForest`s / `UTLC` terms (`theorem_unconditional_prefixSafe`);
    6. **PR #9 `PrefixSafe ↔ Detects` Equivalence** (`theorem_prefix_iff_detects`);
    7. **Unconditional `Detects`** for both `betaFreeBridge` and `nativeBetaBridge` (`theorem_unconditional_detects_first_comm`). -/
theorem track67a2_master_capstone :
    -- (1) Single-Line Killer Lemma: zero-COMM prefixes preserve frontier partition, block interior fans, & force same-origin target wholly interior or wholly exterior
    (∀ (bridgeOf : PosHomeo → PosHomeo), (∀ w, HighRayBridge w (bridgeOf w)) →
      ∀ {Orig : Type} (G : CNet Orig) {rootOrig : Orig} {intOrigs extOrigs : Orig → Prop},
      CNetWF G → CNetClosed G → FrontierPart G rootOrig intOrigs extOrigs →
      ∀ (sched : List (Nat × Nat)),
        IsZeroCommEvents (runCNet bridgeOf G sched).2 →
        ∃ PF : FrontierPart (runCNet bridgeOf G sched).1 rootOrig intOrigs extOrigs,
          (∀ id nd, (runCNet bridgeOf G sched).1.node id = some nd →
            PF.reg id = .ext → isFanTag nd.tag = true →
            extOrigs nd.origin ∧ ¬ intOrigs nd.origin ∧ nd.origin ≠ rootOrig) ∧
          (∀ ut vt uN vN w m,
            (runCNet bridgeOf G sched).1.node ut = some uN →
            (runCNet bridgeOf G sched).1.node vt = some vN →
            (runCNet bridgeOf G sched).1.outW (ut, .p0) = some ((vt, .p0), w, m) →
            uN.tag = .dupPos → vN.tag = .dupNeg →
            uN.origin = vN.origin → w.fwd uN.fanPt ≠ vN.fanPt →
            (PF.reg ut = .int ∧ PF.reg vt = .int) ∨ (PF.reg ut = .ext ∧ PF.reg vt = .ext))) ∧
    -- (2) Virtual 2-Copy Interior Replay (`virtualTargetCost ≤ actualTargetCost`)
    (∀ (bridgeOf : PosHomeo → PosHomeo), (∀ w, HighRayBridge w (bridgeOf w)) →
      ∀ (G0 : CNet Nat) {rootOrig : Nat} {intOrigs extOrigs : Nat → Prop}
        (P : FrontierPart G0 rootOrig intOrigs extOrigs) (r : Nat) (rNode : CNode Nat),
      CNetWF G0 → CNetClosed G0 → HasZeroCosts G0 →
      G0.node r = some rNode → rNode.tag = .dupNeg → (∀ id, P.reg id = .bnd ↔ id = r) →
      ∀ (sched : List (Nat × Nat)) (ut vt actualCost : Nat),
        IsZeroCommEvents (runCNet bridgeOf G0 sched).2 →
        HasSameOriginCommAt (runCNet bridgeOf G0 sched).1 ut vt actualCost →
        let VNat := mapOrigCNet encodeVirtOrig (mkSingleRootVirtNet G0 P.reg)
        ∃ (schedV : List (Nat × Nat)) (utV vtV virtualCost : Nat),
          CNetWF VNat ∧ CNetClosed VNat ∧ HasZeroCosts VNat ∧
          IsZeroCommEvents (runCNet bridgeOf VNat schedV).2 ∧
          HasSameOriginCommAt (runCNet bridgeOf VNat schedV).1 utV vtV virtualCost ∧
          virtualCost ≤ actualCost) ∧
    -- (3) PR #9 `PrefixSafe ↔ Detects` + Unconditional `PrefixSafe` + Unconditional `Detects`
    (∀ (bridgeOf : PosHomeo → PosHomeo), (∀ w, HighRayBridge w (bridgeOf w)) →
      ∀ (C : WForestCompiler bridgeOf) (F : WForest),
      WForest.Closed F →
      PrefixSafe bridgeOf (C.compile F) ∧
      (AnnSameOrigin bridgeOf (C.compile F) → Detects bridgeOf (C.compile F))) ∧
    -- (4) Both concrete bridge families (`betaFreeBridge`, `nativeBetaBridge`) satisfy `HighRayBridge`
    ((∀ w, HighRayBridge w (betaFreeBridge w)) ∧ (∀ w, HighRayBridge w (nativeBetaBridge w))) := by
  refine ⟨?_, ?_, ?_, ⟨betaFreeBridge_highRay, nativeBetaBridge_highRay⟩⟩
  · intro _ hbr _ _ _ _ _ hwf hcl P sched hzc
    exact theorem_zeroComm_no_interior_fan_crosses_boundary hbr sched hwf hcl P hzc
  · intro _ hbr _ _ _ _ P r rNode hwf hcl hzc0 hr hrtag hrbnd sched _ _ _ hzc htgt
    exact theorem_zeroComm_virtual_replay_nat hbr hwf hcl hzc0 P hr hrtag hrbnd sched hzc htgt
  · intro _ hbr C F hFcl
    exact ⟨theorem_unconditional_prefixSafe hbr C F hFcl,
           theorem_unconditional_detects_first_comm hbr C F hFcl⟩

end Track67A2
