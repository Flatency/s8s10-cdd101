/-
  Sprint 48 — Track 48A: Standalone `Init`-Only Lean 4.24.0 Machine-Checked Proof (`0` imports)
  `GermsOpNetSoundnessAndWExtBound.lean`

  PILLAR 1 — 100% Unconditional Raw-AST `Germs` Low-Region Unobservability & Online Alphabet
             Reuse (`PrefixAlt/Rank.md` & `max_ts + 1`) Soundness on Concrete 25-Rule `OpNet`:
    * Section 1: Positive Rationals (`QPos`), Dedekind-Complete Positive Reals (`PReal`),
                 Unit Interval `[0, 1]` Connectedness (`unitR_connected`, `sameTest_unitR`),
                 and Constructive IVT Inverse (`mkHomeo0_of_mono_cont`).
    * Section 2: Jointly Continuous Homotopy Families (`HomeoFam`) on `[0, 1] × (0, ∞)` and
                 Exact `Germs` Homotopy Bridge (`homotopyBridgeFam`) connecting ANY two
                 High-Ray bridge families (`B⁻¹(y) = 1 + w⁻¹(y)` for `y ≥ 1`).
    * Section 3: Exact Order-Isomorphic Piecewise-Linear Embedding of `ValidStack` (`Rank.md`
                 & `max_ts + 1`) into `PReal` / `Homeo0`, plus Real High-Ray Theorems for
                 `PrefixAlt/Rank.md`, `max_ts + 1`, Beta-Free `[w]X` `Pure-F+`, and Native Beta.
    * Section 4: `FreeTerminal` (`uniqueSink`, `flatAtSink`) + Abstract `GermGraph` Flatness
                 Framework (`local_replacement`, `consume_freeEnds`, `contract_degree2`).
    * Section 5: Concrete Raw-AST `UTLC` → `translateAlg` / `translateFam` → 25-Rule `OpNet`
                 (`stepAlgNet`, `runAlgSched`), Expanded Port Graph, Unconditional
                 `theorem_translateFam_germInvariant`, `theorem_stepFamNet_germInvariant`,
                 `theorem_pn_rigidity_constant`, `theorem_opnet_germs_low_region_unobservability`,
                 `theorem_opnet_unconditional_onlineRankReuse_sound`,
                 `theorem_opnet_unconditional_maxTsReuse_sound`, and
                 `theorem_opnet_unconditional_betaFree_eq_nativeBeta` (closing 47C's `[开放]` gap!).

  PILLAR 2 — Beta-Free Low-Region Erasure & `OpNet` `W_ext_reuse` / `V_dag` Boss-1 Bridge:
    * Section 6: `theorem_betaFree_erases_low_region_bridge_feedback`, Local Rank Dominance
                 (`theorem_rank_dominates_maxTs_alloc`), Concrete Linear Alphabet & Net-Size Bounds
                 (`d ≤ 1 + u`, `nodes ≤ n_0 + 4u`, `wires ≤ w_0 + 8u`), Exact RangeTable Width
                 Decompositions (`W_ext ≤ W_range ≤ (d+2)*W_ext`, `W_range ≤ (d+2)^2 + V_dag`,
                 `K_range ≤ G_act*(d+2)^2 + V_dag_sum`), and Unconditional `RankReuseSound` Discharge
                 yielding `theorem_boss1_single_hypothesis_bridge` (`W_ext_reuse` / `V_dag_max` ⇒ `DetPolyRAM`).
-/

namespace S8S10.GermsOpNetSoundness

attribute [local instance] Classical.propDecidable

/-! ============================================================================
    SECTION 1: Positive Rationals (`QPos`), Complete Positive Reals (`PReal`),
               `[0, 1]` Connectedness (`UnitR`), and IVT Inverse (`mkHomeo0_of_mono_cont`)
    ============================================================================ -/

structure QPos where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

def QPos.lt (a b : QPos) : Prop := a.num * b.den < b.num * a.den
def QPos.le (a b : QPos) : Prop := a.num * b.den ≤ b.num * a.den
def QPos.eqv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

def QPos.ofNatSucc (n : Nat) : QPos := ⟨n + 1, 1, Nat.succ_pos n, Nat.one_pos⟩
def QPos.one : QPos := QPos.ofNatSucc 0
def QPos.two : QPos := QPos.ofNatSucc 1
def QPos.half : QPos := ⟨1, 2, Nat.one_pos, Nat.succ_pos 1⟩

def QPos.add (a b : QPos) : QPos :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.hnum b.hden) _,
   Nat.mul_pos a.hden b.hden⟩

def QPos.mul (a b : QPos) : QPos :=
  ⟨a.num * b.num, a.den * b.den,
   Nat.mul_pos a.hnum b.hnum, Nat.mul_pos a.hden b.hden⟩

def QPos.inv (a : QPos) : QPos := ⟨a.den, a.num, a.hden, a.hnum⟩
def QPos.mid (a b : QPos) : QPos := QPos.mul QPos.half (QPos.add a b)

theorem QPos.le_refl (a : QPos) : a.le a := Nat.le_refl _
theorem QPos.lt_irrefl (a : QPos) : ¬ a.lt a := Nat.lt_irrefl _
theorem QPos.le_of_lt {a b : QPos} (h : a.lt b) : a.le b := Nat.le_of_lt h
theorem QPos.le_of_eqv {a b : QPos} (h : a.eqv b) : a.le b := Nat.le_of_eq h
theorem QPos.le_of_eqv_symm {a b : QPos} (h : a.eqv b) : b.le a := Nat.le_of_eq h.symm
theorem QPos.eqv_of_le_le {a b : QPos} (h1 : a.le b) (h2 : b.le a) : a.eqv b := Nat.le_antisymm h1 h2

theorem QPos.lt_trans {a b c : QPos} (h1 : a.lt b) (h2 : b.lt c) : a.lt c := by
  unfold QPos.lt at *
  have h1' := Nat.mul_lt_mul_of_pos_right h1 c.hden
  have h2' := Nat.mul_lt_mul_of_pos_right h2 a.hden
  have hm1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have htr := Nat.lt_trans (hm1 ▸ h1') h2'
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  rw [hl, hr] at htr; exact Nat.lt_of_mul_lt_mul_right htr

theorem QPos.le_trans {a b c : QPos} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  unfold QPos.le at *
  have h1' := Nat.mul_le_mul_right c.den h1
  have h2' := Nat.mul_le_mul_right a.den h2
  have hm1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have htr := Nat.le_trans (hm1 ▸ h1') h2'
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  rw [hl, hr] at htr; exact Nat.le_of_mul_le_mul_right htr b.hden

theorem QPos.lt_of_lt_of_le {a b c : QPos} (h1 : a.lt b) (h2 : b.le c) : a.lt c := by
  unfold QPos.lt QPos.le at *
  have h1' := Nat.mul_lt_mul_of_pos_right h1 c.hden
  have h2' := Nat.mul_le_mul_right a.den h2
  have hm1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have htr := Nat.lt_of_lt_of_le (hm1 ▸ h1') h2'
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  rw [hl, hr] at htr; exact Nat.lt_of_mul_lt_mul_right htr

theorem QPos.lt_of_le_of_lt {a b c : QPos} (h1 : a.le b) (h2 : b.lt c) : a.lt c := by
  unfold QPos.lt QPos.le at *
  have h1' := Nat.mul_le_mul_right c.den h1
  have h2' := Nat.mul_lt_mul_of_pos_right h2 a.hden
  have hm1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have htr := Nat.lt_of_le_of_lt (hm1 ▸ h1') h2'
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by ac_rfl
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by ac_rfl
  rw [hl, hr] at htr; exact Nat.lt_of_mul_lt_mul_right htr

theorem QPos.lt_or_le (a b : QPos) : a.lt b ∨ b.le a := by unfold QPos.lt QPos.le; omega

theorem QPos.mid_between {a b : QPos} (h : a.lt b) : a.lt (a.mid b) ∧ (a.mid b).lt b := by
  unfold QPos.lt QPos.mid QPos.mul QPos.add QPos.half at *; dsimp only
  have h1 : a.num * (2 * (a.den * b.den)) = 2 * (a.num * a.den * b.den) := by ac_rfl
  have h2 : 1 * (a.num * b.den + b.num * a.den) * a.den = a.num * a.den * b.den + b.num * a.den * a.den := by
    rw [Nat.one_mul, Nat.add_mul]
    have ha : a.num * b.den * a.den = a.num * a.den * b.den := by ac_rfl
    rw [ha]
  have h3 : a.num * a.den * b.den < b.num * a.den * a.den := by
    have hm := Nat.mul_lt_mul_of_pos_right h a.hden
    have hl : a.num * b.den * a.den = a.num * a.den * b.den := by ac_rfl
    rw [hl] at hm
    exact hm
  have h4 : 1 * (a.num * b.den + b.num * a.den) * b.den = a.num * b.den * b.den + b.num * a.den * b.den := by
    rw [Nat.one_mul, Nat.add_mul]
  have h5 : b.num * (2 * (a.den * b.den)) = 2 * (b.num * a.den * b.den) := by ac_rfl
  have h6 : a.num * b.den * b.den < b.num * a.den * b.den := Nat.mul_lt_mul_of_pos_right h b.hden
  constructor <;> omega

theorem QPos.add_le_add {a b c d : QPos} (h1 : a.le c) (h2 : b.le d) : (a.add b).le (c.add d) := by
  unfold QPos.le QPos.add at *; dsimp only
  have hsum := Nat.add_le_add (Nat.mul_le_mul_right (b.den * d.den) h1) (Nat.mul_le_mul_right (a.den * c.den) h2)
  have hl : (a.num * b.den + b.num * a.den) * (c.den * d.den) =
      a.num * c.den * (b.den * d.den) + b.num * d.den * (a.den * c.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  have hr : (c.num * d.den + d.num * c.den) * (a.den * b.den) =
      c.num * a.den * (b.den * d.den) + d.num * b.den * (a.den * c.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  rw [hl, hr]; exact hsum

theorem QPos.add_lt_add_left {a b c : QPos} (h : b.lt c) : (a.add b).lt (a.add c) := by
  unfold QPos.lt QPos.add at *; dsimp only
  have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos a.hden a.hden)
  rw [Nat.add_mul, Nat.add_mul]
  have t1 : a.num * b.den * (a.den * c.den) = a.num * c.den * (a.den * b.den) := by ac_rfl
  have t2 : b.num * a.den * (a.den * c.den) = b.num * c.den * (a.den * a.den) := by ac_rfl
  have t3 : c.num * a.den * (a.den * b.den) = c.num * b.den * (a.den * a.den) := by ac_rfl
  rw [t1, t2, t3]; omega

theorem QPos.add_lt_add_right {a b c : QPos} (h : a.lt b) : (a.add c).lt (b.add c) := by
  unfold QPos.lt QPos.add at *; dsimp only
  have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.hden c.hden)
  rw [Nat.add_mul, Nat.add_mul]
  have t1 : a.num * c.den * (b.den * c.den) = a.num * b.den * (c.den * c.den) := by ac_rfl
  have t2 : b.num * c.den * (a.den * c.den) = b.num * a.den * (c.den * c.den) := by ac_rfl
  have t3 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by ac_rfl
  rw [t1, t2, t3]; omega

theorem QPos.add_lt_add {a b c d : QPos} (h1 : a.lt c) (h2 : b.lt d) : (a.add b).lt (c.add d) :=
  QPos.lt_trans (QPos.add_lt_add_right h1) (QPos.add_lt_add_left h2)

theorem QPos.mul_le_mul {a b c d : QPos} (h1 : a.le c) (h2 : b.le d) : (a.mul b).le (c.mul d) := by
  unfold QPos.le QPos.mul at *; dsimp only
  have htr := Nat.le_trans (Nat.mul_le_mul_right (b.num * d.den) h1) (Nat.mul_le_mul_left (c.num * a.den) h2)
  have hl : a.num * b.num * (c.den * d.den) = a.num * c.den * (b.num * d.den) := by ac_rfl
  have hr : c.num * d.num * (a.den * b.den) = c.num * a.den * (d.num * b.den) := by ac_rfl
  rw [hl, hr]; exact htr

theorem QPos.mul_lt_mul_left {a b c : QPos} (h : b.lt c) : (a.mul b).lt (a.mul c) := by
  unfold QPos.lt QPos.mul at *; dsimp only
  have hm := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos a.hnum a.hden)
  have hl : a.num * b.num * (a.den * c.den) = a.num * a.den * (b.num * c.den) := by ac_rfl
  have hr : a.num * c.num * (a.den * b.den) = a.num * a.den * (c.num * b.den) := by ac_rfl
  rw [hl, hr]; exact hm

theorem QPos.mul_lt_mul_right {a b c : QPos} (h : a.lt b) : (a.mul c).lt (b.mul c) := by
  unfold QPos.lt QPos.mul at *; dsimp only
  have hm := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.hnum c.hden)
  have hl : a.num * c.num * (b.den * c.den) = a.num * b.den * (c.num * c.den) := by ac_rfl
  have hr : b.num * c.num * (a.den * c.den) = b.num * a.den * (c.num * c.den) := by ac_rfl
  rw [hl, hr]; exact hm

theorem QPos.lt_add_right (a b : QPos) : a.lt (a.add b) := by
  unfold QPos.lt QPos.add; dsimp only
  have hpos : 0 < b.num * a.den * a.den := Nat.mul_pos (Nat.mul_pos b.hnum a.hden) a.hden
  rw [Nat.add_mul]
  have heq : a.num * (a.den * b.den) = a.num * b.den * a.den := by ac_rfl
  omega

theorem QPos.add_comm_eqv (a b : QPos) : (a.add b).eqv (b.add a) := by
  unfold QPos.eqv QPos.add; dsimp only; rw [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem QPos.add_assoc_eqv (a b c : QPos) : ((a.add b).add c).eqv (a.add (b.add c)) := by
  unfold QPos.eqv QPos.add; dsimp only
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
            a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    congr 1
    have t1 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have t2 : c.num * (a.den * b.den) = c.num * b.den * a.den := by ac_rfl
    rw [t1, t2]
  rw [h1, Nat.mul_assoc a.den b.den c.den]

theorem QPos.mul_comm_eqv (a b : QPos) : (a.mul b).eqv (b.mul a) := by
  unfold QPos.eqv QPos.mul; dsimp only; rw [Nat.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem QPos.mul_assoc_eqv (a b c : QPos) : ((a.mul b).mul c).eqv (a.mul (b.mul c)) := by
  unfold QPos.eqv QPos.mul; dsimp only; rw [Nat.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem QPos.mul_one_eqv (a : QPos) : (a.mul QPos.one).eqv a := by
  unfold QPos.eqv QPos.mul QPos.one QPos.ofNatSucc; dsimp only; rw [Nat.mul_one, Nat.mul_one]

theorem QPos.mul_inv_eqv (a : QPos) : (a.mul a.inv).eqv QPos.one := by
  unfold QPos.eqv QPos.mul QPos.inv QPos.one QPos.ofNatSucc; dsimp only
  rw [Nat.mul_one, Nat.one_mul, Nat.mul_comm]

theorem QPos.inv_lt_inv {a b : QPos} (h : a.lt b) : b.inv.lt a.inv := by
  unfold QPos.lt QPos.inv at *; dsimp only; rw [Nat.mul_comm b.den a.num, Nat.mul_comm a.den b.num]; exact h

theorem QPos.inv_inv (a : QPos) : a.inv.inv = a := rfl

theorem QPos.mul_add_eqv (a b c : QPos) : (a.mul (b.add c)).eqv ((a.mul b).add (a.mul c)) := by
  unfold QPos.eqv QPos.mul QPos.add; dsimp only
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1 <;> (simp only [Nat.mul_assoc]; ac_rfl)

theorem QPos.exists_lt (a : QPos) : ∃ b : QPos, b.lt a := by
  refine ⟨⟨a.num, a.den + a.den, a.hnum, Nat.add_pos_left a.hden _⟩, ?_⟩
  unfold QPos.lt; dsimp only; have := Nat.mul_pos a.hnum a.hden; rw [Nat.mul_add]; omega

theorem QPos.exists_gt (a : QPos) : ∃ b : QPos, a.lt b := by
  refine ⟨⟨a.num + a.num, a.den, Nat.add_pos_left a.hnum _, a.hden⟩, ?_⟩
  unfold QPos.lt; dsimp only; have := Nat.mul_pos a.hnum a.hden; rw [Nat.add_mul]; omega

theorem QPos.sub_exists {a b : QPos} (h : a.lt b) : ∃ d : QPos, (a.add d).eqv b := by
  unfold QPos.lt at h
  have hpos : 0 < b.num * a.den - a.num * b.den := by omega
  refine ⟨⟨b.num * a.den - a.num * b.den, a.den * b.den, hpos, Nat.mul_pos a.hden b.hden⟩, ?_⟩
  unfold QPos.eqv QPos.add; dsimp only
  have h1 : a.num * (a.den * b.den) + (b.num * a.den - a.num * b.den) * a.den = b.num * a.den * a.den := by
    have h2 : a.num * (a.den * b.den) = a.num * b.den * a.den := by ac_rfl
    rw [h2, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt h)]
  rw [h1]; ac_rfl

/-- Positive Dedekind Reals `PReal = (0, ∞)` as open nonempty bounded lower cuts of `QPos`. -/
structure PReal where
  cut : QPos → Prop
  down : ∀ {p q}, p.lt q → cut q → cut p
  nonempty : ∃ q, cut q
  bounded : ∃ q, ¬ cut q
  open_cut : ∀ {p}, cut p → ∃ q, p.lt q ∧ cut q

theorem PReal.ext {x y : PReal} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y; congr; funext q; exact propext (h q)

theorem PReal.cut_of_le {x : PReal} {p q : QPos} (hle : p.le q) (hq : x.cut q) : x.cut p := by
  obtain ⟨r, hqr, hr⟩ := x.open_cut hq; exact x.down (QPos.lt_of_le_of_lt hle hqr) hr

theorem PReal.not_cut_of_le {x : PReal} {p q : QPos} (hle : p.le q) (hp : ¬ x.cut p) : ¬ x.cut q :=
  fun hq => hp (x.cut_of_le hle hq)

def PReal.ofQPos (a : QPos) : PReal where
  cut q := q.lt a
  down h1 h2 := QPos.lt_trans h1 h2
  nonempty := QPos.exists_lt a
  bounded := ⟨a, QPos.lt_irrefl a⟩
  open_cut h := ⟨_, (QPos.mid_between h).1, (QPos.mid_between h).2⟩

def PReal.one : PReal := PReal.ofQPos QPos.one
def PReal.two : PReal := PReal.ofQPos QPos.two
def PReal.half : PReal := PReal.ofQPos QPos.half

def PReal.lt (x y : PReal) : Prop := ∃ q, y.cut q ∧ ¬ x.cut q
def PReal.le (x y : PReal) : Prop := ∀ q, x.cut q → y.cut q

theorem PReal.lt_irrefl (x : PReal) : ¬ x.lt x := fun ⟨_, h1, h2⟩ => h2 h1
theorem PReal.le_refl (x : PReal) : x.le x := fun _ h => h
theorem PReal.le_trans {x y z : PReal} (h1 : x.le y) (h2 : y.le z) : x.le z := fun q h => h2 q (h1 q h)
theorem PReal.le_antisymm {x y : PReal} (h1 : x.le y) (h2 : y.le x) : x = y := PReal.ext fun q => ⟨h1 q, h2 q⟩

theorem PReal.lt_implies_le {x y : PReal} (h : x.lt y) : x.le y := by
  obtain ⟨r, hry, hnrx⟩ := h; intro q hqx
  rcases QPos.lt_or_le q r with hlt | hle
  · exact y.down hlt hry
  · exact False.elim (hnrx (x.cut_of_le hle hqx))

theorem PReal.lt_trans {x y z : PReal} (h1 : x.lt y) (h2 : y.lt z) : x.lt z :=
  let ⟨q, hqz, hnqy⟩ := h2; ⟨q, hqz, fun hqx => hnqy (PReal.lt_implies_le h1 q hqx)⟩

theorem PReal.lt_of_lt_of_le {x y z : PReal} (h1 : x.lt y) (h2 : y.le z) : x.lt z :=
  let ⟨q, hqy, hnqx⟩ := h1; ⟨q, h2 q hqy, hnqx⟩

theorem PReal.lt_of_le_of_lt {x y z : PReal} (h1 : x.le y) (h2 : y.lt z) : x.lt z :=
  let ⟨q, hqz, hnqy⟩ := h2; ⟨q, hqz, fun hqx => hnqy (h1 q hqx)⟩

theorem PReal.le_iff_lt_or_eq {x y : PReal} : x.le y ↔ x.lt y ∨ x = y := by
  constructor
  · intro hle
    by_cases heq : ∀ q, y.cut q → x.cut q
    · exact Or.inr (PReal.le_antisymm hle heq)
    · left
      exact Classical.byContradiction fun hno =>
        heq fun q hqy => Classical.byContradiction fun hnx => hno ⟨q, hqy, hnx⟩
  · rintro (hlt | rfl); exact PReal.lt_implies_le hlt; exact PReal.le_refl _

theorem PReal.lt_trich (x y : PReal) : x.lt y ∨ x = y ∨ y.lt x := by
  by_cases h1 : x.lt y
  · exact Or.inl h1
  · by_cases h2 : y.lt x
    · exact Or.inr (Or.inr h2)
    · right; left; apply PReal.ext; intro q; constructor
      · intro hqx; exact Classical.byContradiction fun hny => h2 ⟨q, hqx, hny⟩
      · intro hqy; exact Classical.byContradiction fun hnx => h1 ⟨q, hqy, hnx⟩

theorem PReal.le_total (x y : PReal) : x.le y ∨ y.le x := by
  rcases PReal.lt_trich x y with h | rfl | h
  · exact Or.inl (PReal.lt_implies_le h)
  · exact Or.inl (PReal.le_refl _)
  · exact Or.inr (PReal.lt_implies_le h)

theorem PReal.not_lt_iff_le {x y : PReal} : ¬ x.lt y ↔ y.le x :=
  ⟨fun h q hqy => Classical.byContradiction fun hnx => h ⟨q, hqy, hnx⟩,
   fun hle ⟨q, hqy, hnx⟩ => hnx (hle q hqy)⟩

theorem PReal.not_le_iff_lt {x y : PReal} : ¬ x.le y ↔ y.lt x :=
  ⟨fun h => Classical.byContradiction fun hnt => h (PReal.not_lt_iff_le.mp hnt),
   fun hlt hle => PReal.not_lt_iff_le.mpr hle hlt⟩

theorem PReal.lt_implies_not_le {x y : PReal} (h : x.lt y) : ¬ y.le x :=
  PReal.not_le_iff_lt.mpr h

theorem PReal.ofQPos_lt_self_iff {q : QPos} {x : PReal} : (PReal.ofQPos q).lt x ↔ x.cut q := by
  constructor
  · rintro ⟨r, hrx, hnrq⟩
    have hqr : q.le r := by unfold QPos.le; unfold PReal.ofQPos QPos.lt at hnrq; omega
    exact x.cut_of_le hqr hrx
  · intro hqx; obtain ⟨r, hqr, hrx⟩ := x.open_cut hqx
    exact ⟨r, hrx, fun h => QPos.lt_irrefl q (QPos.lt_trans hqr h)⟩

theorem PReal.exists_qpos_between {x y : PReal} (h : x.lt y) :
    ∃ q : QPos, x.lt (PReal.ofQPos q) ∧ (PReal.ofQPos q).lt y := by
  obtain ⟨r, hry, hnrx⟩ := h; obtain ⟨q, hrq, hqy⟩ := y.open_cut hry
  exact ⟨q, ⟨r, hrq, hnrx⟩, PReal.ofQPos_lt_self_iff.mpr hqy⟩

theorem PReal.exists_between {x y : PReal} (h : x.lt y) : ∃ z : PReal, x.lt z ∧ z.lt y :=
  let ⟨q, h1, h2⟩ := PReal.exists_qpos_between h; ⟨PReal.ofQPos q, h1, h2⟩

theorem PReal.exists_lt (x : PReal) : ∃ y : PReal, y.lt x :=
  let ⟨q, hqx⟩ := x.nonempty; ⟨PReal.ofQPos q, PReal.ofQPos_lt_self_iff.mpr hqx⟩

theorem PReal.exists_gt (x : PReal) : ∃ y : PReal, x.lt y :=
  let ⟨q, hnqx⟩ := x.bounded; let ⟨r, hqr⟩ := QPos.exists_gt q; ⟨PReal.ofQPos r, ⟨q, hqr, hnqx⟩⟩

def PReal.min (x y : PReal) : PReal where
  cut q := x.cut q ∧ y.cut q
  down h := fun ⟨hx, hy⟩ => ⟨x.down h hx, y.down h hy⟩
  nonempty := by
    obtain ⟨p, hpx⟩ := x.nonempty; obtain ⟨q, hqy⟩ := y.nonempty
    rcases QPos.lt_or_le p q with h | h
    · exact ⟨p, hpx, y.down h hqy⟩
    · exact ⟨q, x.cut_of_le h hpx, hqy⟩
  bounded := let ⟨q, hq⟩ := x.bounded; ⟨q, fun h => hq h.1⟩
  open_cut := fun ⟨hx, hy⟩ => by
    obtain ⟨p, hp1, hp2⟩ := x.open_cut hx; obtain ⟨q, hq1, hq2⟩ := y.open_cut hy
    rcases QPos.lt_or_le p q with h | h
    · exact ⟨p, hp1, hp2, y.down h hq2⟩
    · exact ⟨q, hq1, x.cut_of_le h hp2, hq2⟩

def PReal.max (x y : PReal) : PReal where
  cut q := x.cut q ∨ y.cut q
  down h := fun hxy => hxy.elim (fun hx => Or.inl (x.down h hx)) (fun hy => Or.inr (y.down h hy))
  nonempty := let ⟨q, hq⟩ := x.nonempty; ⟨q, Or.inl hq⟩
  bounded := by
    obtain ⟨p, hpx⟩ := x.bounded; obtain ⟨q, hqy⟩ := y.bounded
    rcases QPos.lt_or_le p q with h | h
    · exact ⟨q, fun hor => hor.elim (x.not_cut_of_le (QPos.le_of_lt h) hpx) hqy⟩
    · exact ⟨p, fun hor => hor.elim hpx (y.not_cut_of_le h hqy)⟩
  open_cut := fun hxy => hxy.elim
    (fun hx => let ⟨q, h1, h2⟩ := x.open_cut hx; ⟨q, h1, Or.inl h2⟩)
    (fun hy => let ⟨q, h1, h2⟩ := y.open_cut hy; ⟨q, h1, Or.inr h2⟩)

theorem PReal.min_le_left (x y : PReal) : (x.min y).le x := fun _ h => h.1
theorem PReal.min_le_right (x y : PReal) : (x.min y).le y := fun _ h => h.2
theorem PReal.le_min {z x y : PReal} (h1 : z.le x) (h2 : z.le y) : z.le (x.min y) := fun q hq => ⟨h1 q hq, h2 q hq⟩
theorem PReal.lt_min {z x y : PReal} (h1 : z.lt x) (h2 : z.lt y) : z.lt (x.min y) := by
  obtain ⟨p, hpx, hnpz⟩ := h1; obtain ⟨q, hqy, hnqz⟩ := h2
  rcases QPos.lt_or_le p q with h | h
  · exact ⟨p, ⟨hpx, y.down h hqy⟩, hnpz⟩
  · exact ⟨q, ⟨x.cut_of_le h hpx, hqy⟩, hnqz⟩
theorem PReal.left_le_max (x y : PReal) : x.le (x.max y) := fun _ h => Or.inl h
theorem PReal.right_le_max (x y : PReal) : y.le (x.max y) := fun _ h => Or.inr h
theorem PReal.max_lt {z x y : PReal} (h1 : x.lt z) (h2 : y.lt z) : (x.max y).lt z := by
  obtain ⟨p, hpz, hnpx⟩ := h1; obtain ⟨q, hqz, hnqy⟩ := h2
  rcases QPos.lt_or_le p q with h | h
  · exact ⟨q, hqz, fun hor => hor.elim (x.not_cut_of_le (QPos.le_of_lt h) hnpx) hnqy⟩
  · exact ⟨p, hpz, fun hor => hor.elim hnpx (y.not_cut_of_le h hnqy)⟩

/-- Exact Dedekind Supremum of any nonempty bounded-above set of positive reals! -/
def PReal.sSup (S : PReal → Prop) (hne : ∃ x, S x) (hbdd : ∃ b, ∀ x, S x → x.le b) : PReal where
  cut q := ∃ x, S x ∧ x.cut q
  down h := fun ⟨x, hxS, hxq⟩ => ⟨x, hxS, x.down h hxq⟩
  nonempty := let ⟨x, hxS⟩ := hne; let ⟨q, hq⟩ := x.nonempty; ⟨q, x, hxS, hq⟩
  bounded := let ⟨b, hb⟩ := hbdd; let ⟨q, hnq⟩ := b.bounded; ⟨q, fun ⟨x, hxS, hxq⟩ => hnq (hb x hxS q hxq)⟩
  open_cut := fun ⟨x, hxS, hxq⟩ => let ⟨r, hr1, hr2⟩ := x.open_cut hxq; ⟨r, hr1, x, hxS, hr2⟩

theorem PReal.le_sSup {S : PReal → Prop} {hne hbdd} {x : PReal} (hx : S x) :
    x.le (PReal.sSup S hne hbdd) := fun _ hq => ⟨x, hx, hq⟩

theorem PReal.sSup_le {S : PReal → Prop} {hne hbdd} {b : PReal} (hb : ∀ x, S x → x.le b) :
    (PReal.sSup S hne hbdd).le b := fun q ⟨x, hxS, hxq⟩ => hb x hxS q hxq

theorem PReal.lt_sSup_iff {S : PReal → Prop} {hne hbdd} {a : PReal} :
    a.lt (PReal.sSup S hne hbdd) ↔ ∃ x, S x ∧ a.lt x :=
  ⟨fun ⟨q, ⟨x, hxS, hxq⟩, hna⟩ => ⟨x, hxS, ⟨q, hxq, hna⟩⟩,
   fun ⟨_, hxS, hlt⟩ => PReal.lt_of_lt_of_le hlt (PReal.le_sSup hxS)⟩

-- Arithmetic on `PReal`: `+`, `*`, `inv`, and `sub` (for `y < x`)

def PReal.add (x y : PReal) : PReal where
  cut r := ∃ p q, x.cut p ∧ y.cut q ∧ r.lt (p.add q)
  down h := fun ⟨p, q, hp, hq, hr⟩ => ⟨p, q, hp, hq, QPos.lt_trans h hr⟩
  nonempty := let ⟨p, hp⟩ := x.nonempty; let ⟨q, hq⟩ := y.nonempty; ⟨p, p, q, hp, hq, QPos.lt_add_right p q⟩
  bounded := by
    obtain ⟨a, ha⟩ := x.bounded; obtain ⟨b, hb⟩ := y.bounded
    refine ⟨a.add b, fun ⟨p, q, hp, hq, hlt⟩ => ?_⟩
    have hpa : p.le a := by rcases QPos.lt_or_le p a with h | h; exact QPos.le_of_lt h; exact False.elim (ha (x.cut_of_le h hp))
    have hqb : q.le b := by rcases QPos.lt_or_le q b with h | h; exact QPos.le_of_lt h; exact False.elim (hb (y.cut_of_le h hq))
    exact QPos.lt_irrefl _ (QPos.lt_of_lt_of_le hlt (QPos.add_le_add hpa hqb))
  open_cut := fun ⟨p, q, hp, hq, hr⟩ => ⟨_, (QPos.mid_between hr).1, p, q, hp, hq, (QPos.mid_between hr).2⟩

def PReal.mul (x y : PReal) : PReal where
  cut r := ∃ p q, x.cut p ∧ y.cut q ∧ r.lt (p.mul q)
  down h := fun ⟨p, q, hp, hq, hr⟩ => ⟨p, q, hp, hq, QPos.lt_trans h hr⟩
  nonempty := let ⟨p, hp⟩ := x.nonempty; let ⟨q, hq⟩ := y.nonempty; let ⟨r, hr⟩ := QPos.exists_lt (p.mul q); ⟨r, p, q, hp, hq, hr⟩
  bounded := by
    obtain ⟨a, ha⟩ := x.bounded; obtain ⟨b, hb⟩ := y.bounded
    refine ⟨a.mul b, fun ⟨p, q, hp, hq, hlt⟩ => ?_⟩
    have hpa : p.le a := by rcases QPos.lt_or_le p a with h | h; exact QPos.le_of_lt h; exact False.elim (ha (x.cut_of_le h hp))
    have hqb : q.le b := by rcases QPos.lt_or_le q b with h | h; exact QPos.le_of_lt h; exact False.elim (hb (y.cut_of_le h hq))
    exact QPos.lt_irrefl _ (QPos.lt_of_lt_of_le hlt (QPos.mul_le_mul hpa hqb))
  open_cut := fun ⟨p, q, hp, hq, hr⟩ => ⟨_, (QPos.mid_between hr).1, p, q, hp, hq, (QPos.mid_between hr).2⟩

def PReal.inv (x : PReal) : PReal where
  cut r := ∃ s, s.lt r.inv ∧ ¬ x.cut s
  down h := fun ⟨s, hs1, hs2⟩ => ⟨s, QPos.lt_trans hs1 (QPos.inv_lt_inv h), hs2⟩
  nonempty := let ⟨b, hb⟩ := x.bounded; let ⟨b', hbb'⟩ := QPos.exists_gt b; ⟨b'.inv, b, by rw [QPos.inv_inv]; exact hbb', hb⟩
  bounded := let ⟨a, ha⟩ := x.nonempty; ⟨a.inv, fun ⟨s, hs1, hs2⟩ => by rw [QPos.inv_inv] at hs1; exact hs2 (x.down hs1 ha)⟩
  open_cut := fun ⟨s, hs1, hs2⟩ =>
    let hm := QPos.mid_between hs1
    ⟨(s.mid _).inv, by have := QPos.inv_lt_inv hm.2; rwa [QPos.inv_inv] at this, s, by rw [QPos.inv_inv]; exact hm.1, hs2⟩

def PReal.sub (x y : PReal) (h : y.lt x) : PReal where
  cut r := ∃ p q, x.cut p ∧ ¬ y.cut q ∧ (r.add q).lt p
  down hlt := fun ⟨p, q, hp, hq, hr⟩ => ⟨p, q, hp, hq, QPos.lt_trans (QPos.add_lt_add_right hlt) hr⟩
  nonempty := by
    obtain ⟨q, hqx, hnqy⟩ := h; obtain ⟨p, hqp, hpx⟩ := x.open_cut hqx
    obtain ⟨d, hd⟩ := QPos.sub_exists hqp; obtain ⟨r, hrd⟩ := QPos.exists_lt d
    refine ⟨r, p, q, hpx, hnqy, ?_⟩
    exact QPos.lt_of_lt_of_le (QPos.add_lt_add_right hrd)
      (QPos.le_trans (QPos.le_of_eqv (QPos.add_comm_eqv d q)) (QPos.le_of_eqv hd))
  bounded := let ⟨b, hb⟩ := x.bounded; ⟨b, fun ⟨p, q, hp, _, hr⟩ => hb (x.down (QPos.lt_trans (QPos.lt_add_right b q) hr) hp)⟩
  open_cut := fun {r} ⟨p, q, hp, hq, hr⟩ => by
    have hm := QPos.mid_between hr
    obtain ⟨e, he⟩ := QPos.sub_exists hm.1
    refine ⟨r.add e, QPos.lt_add_right r e, p, q, hp, hq, ?_⟩
    have hle : ((r.add e).add q).le ((r.add q).add e) :=
      QPos.le_trans (QPos.le_of_eqv (QPos.add_assoc_eqv r e q))
        (QPos.le_trans (QPos.add_le_add (QPos.le_refl r) (QPos.le_of_eqv (QPos.add_comm_eqv e q)))
          (QPos.le_of_eqv_symm (QPos.add_assoc_eqv r q e)))
    exact QPos.lt_of_le_of_lt (QPos.le_trans hle (QPos.le_of_eqv he)) hm.2

private def qposAddSteps (a step : QPos) : Nat → QPos
  | 0 => a
  | k + 1 => (qposAddSteps a step k).add step

theorem PReal.exists_tight_add (x : PReal) (eps : QPos) :
    ∃ p q : QPos, x.cut p ∧ ¬ x.cut q ∧ q.lt (p.add eps) := by
  obtain ⟨p0, hp0⟩ := x.nonempty; obtain ⟨b, hb⟩ := x.bounded
  let step : QPos := QPos.mul QPos.half eps
  have hstep_pos : ∀ k, (qposAddSteps p0 step k).num * step.den ≥ k * step.num * (qposAddSteps p0 step k).den := by
    intro k; induction k with
    | zero => simp [qposAddSteps]
    | succ m ih =>
      simp only [qposAddSteps, QPos.add]; rw [Nat.add_mul]
      have h1 := Nat.mul_le_mul_right step.den ih
      have h2 : (m + 1) * step.num * ((qposAddSteps p0 step m).den * step.den) =
          m * step.num * (qposAddSteps p0 step m).den * step.den + step.num * (qposAddSteps p0 step m).den * step.den := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; ac_rfl
      rw [h2]; exact Nat.add_le_add_right h1 _
  let N : Nat := b.num * step.den + 1
  have hN_not : ¬ x.cut (qposAddSteps p0 step N) := by
    intro hcut; apply hb; apply x.cut_of_le _ hcut; unfold QPos.le
    have hmul := Nat.mul_le_mul_right b.den (hstep_pos N)
    have hl : b.num * (qposAddSteps p0 step N).den * step.den ≤
        (b.num * step.den) * (qposAddSteps p0 step N).den * (step.num * b.den) := by
      have : b.num * (qposAddSteps p0 step N).den * step.den = (b.num * step.den) * (qposAddSteps p0 step N).den * 1 := by ac_rfl
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_pos step.hnum b.hden)
    have hr : (b.num * step.den) * (qposAddSteps p0 step N).den * (step.num * b.den) ≤
        N * step.num * (qposAddSteps p0 step N).den * b.den := by
      have heq : (b.num * step.den) * (qposAddSteps p0 step N).den * (step.num * b.den) =
          (b.num * step.den) * step.num * (qposAddSteps p0 step N).den * b.den := by ac_rfl
      rw [heq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hr2 : (qposAddSteps p0 step N).num * step.den * b.den = (qposAddSteps p0 step N).num * b.den * step.den := by ac_rfl
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_trans hl hr) (hr2 ▸ hmul)) step.hden
  have hfind : ∀ n, ¬ x.cut (qposAddSteps p0 step n) →
      ∃ k, x.cut (qposAddSteps p0 step k) ∧ ¬ x.cut (qposAddSteps p0 step (k + 1)) := by
    intro n; induction n with
    | zero => intro h; exact False.elim (h hp0)
    | succ m ih => intro hm1; by_cases hm : x.cut (qposAddSteps p0 step m); exact ⟨m, hm, hm1⟩; exact ih hm
  obtain ⟨k, hk_in, hk_out⟩ := hfind N hN_not
  have hse : step.lt eps := by
    unfold step QPos.lt QPos.mul QPos.half; dsimp only
    have := Nat.mul_pos eps.hnum eps.hden; rw [Nat.one_mul, Nat.mul_comm 2 eps.den, ← Nat.mul_assoc]; omega
  exact ⟨qposAddSteps p0 step k, qposAddSteps p0 step (k + 1), hk_in, hk_out, QPos.add_lt_add_left hse⟩

theorem PReal.exists_tight_mul (x : PReal) (eps : QPos) :
    ∃ p q : QPos, x.cut p ∧ ¬ x.cut q ∧ q.lt (p.mul (QPos.one.add eps)) := by
  obtain ⟨a, ha⟩ := x.nonempty
  obtain ⟨p, q, hp, hq, hlt⟩ := PReal.exists_tight_add x (a.mul eps)
  rcases QPos.lt_or_le p a with hpa | hap
  · refine ⟨a, q, ha, hq, ?_⟩
    have h1 := QPos.lt_trans hlt (QPos.add_lt_add_right hpa)
    have h2 : (a.add (a.mul eps)).le (a.mul (QPos.one.add eps)) :=
      QPos.le_trans (QPos.add_le_add (QPos.le_of_eqv_symm (QPos.mul_one_eqv a)) (QPos.le_refl _))
        (QPos.le_of_eqv_symm (QPos.mul_add_eqv a QPos.one eps))
    exact QPos.lt_of_lt_of_le h1 h2
  · refine ⟨p, q, hp, hq, ?_⟩
    have h1 := QPos.add_le_add (QPos.le_refl p) (QPos.mul_le_mul hap (QPos.le_refl eps))
    have h2 := QPos.le_trans (QPos.add_le_add (QPos.le_of_eqv_symm (QPos.mul_one_eqv p)) (QPos.le_refl _))
      (QPos.le_of_eqv_symm (QPos.mul_add_eqv p QPos.one eps))
    exact QPos.lt_of_lt_of_le hlt (QPos.le_trans h1 h2)

theorem PReal.add_comm (x y : PReal) : x.add y = y.add x := PReal.ext fun _ =>
  ⟨fun ⟨p, q, hp, hq, hr⟩ => ⟨q, p, hq, hp, QPos.lt_of_lt_of_le hr (QPos.le_of_eqv (QPos.add_comm_eqv p q))⟩,
   fun ⟨q, p, hq, hp, hr⟩ => ⟨p, q, hp, hq, QPos.lt_of_lt_of_le hr (QPos.le_of_eqv (QPos.add_comm_eqv q p))⟩⟩

theorem PReal.add_assoc (x y z : PReal) : (x.add y).add z = x.add (y.add z) := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hr⟩
    have h1 := QPos.lt_of_lt_of_le hr (QPos.add_le_add (QPos.le_of_lt hab) (QPos.le_refl c))
    have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv (QPos.add_assoc_eqv a b c))
    obtain ⟨b', hb1, hb2⟩ := y.open_cut hb
    exact ⟨a, b.add c, ha, ⟨b', c, hb2, hc, QPos.add_lt_add_right hb1⟩, h2⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hr⟩
    have h1 := QPos.lt_of_lt_of_le hr (QPos.add_le_add (QPos.le_refl a) (QPos.le_of_lt hbc))
    have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_symm (QPos.add_assoc_eqv a b c))
    obtain ⟨a', ha1, ha2⟩ := x.open_cut ha
    exact ⟨a.add b, c, ⟨a', b, ha2, hb, QPos.add_lt_add_right ha1⟩, hc, h2⟩

theorem PReal.mul_comm (x y : PReal) : x.mul y = y.mul x := PReal.ext fun _ =>
  ⟨fun ⟨p, q, hp, hq, hr⟩ => ⟨q, p, hq, hp, QPos.lt_of_lt_of_le hr (QPos.le_of_eqv (QPos.mul_comm_eqv p q))⟩,
   fun ⟨q, p, hq, hp, hr⟩ => ⟨p, q, hp, hq, QPos.lt_of_lt_of_le hr (QPos.le_of_eqv (QPos.mul_comm_eqv q p))⟩⟩

theorem PReal.mul_assoc (x y z : PReal) : (x.mul y).mul z = x.mul (y.mul z) := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hr⟩
    have h1 := QPos.lt_of_lt_of_le hr (QPos.mul_le_mul (QPos.le_of_lt hab) (QPos.le_refl c))
    have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv (QPos.mul_assoc_eqv a b c))
    obtain ⟨b', hb1, hb2⟩ := y.open_cut hb
    exact ⟨a, b.mul c, ha, ⟨b', c, hb2, hc, QPos.mul_lt_mul_right hb1⟩, h2⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hr⟩
    have h1 := QPos.lt_of_lt_of_le hr (QPos.mul_le_mul (QPos.le_refl a) (QPos.le_of_lt hbc))
    have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_symm (QPos.mul_assoc_eqv a b c))
    obtain ⟨a', ha1, ha2⟩ := x.open_cut ha
    exact ⟨a.mul b, c, ⟨a', b, ha2, hb, QPos.mul_lt_mul_right ha1⟩, hc, h2⟩

instance : Std.Associative PReal.add := ⟨PReal.add_assoc⟩
instance : Std.Commutative PReal.add := ⟨PReal.add_comm⟩
instance : Std.Associative PReal.mul := ⟨PReal.mul_assoc⟩
instance : Std.Commutative PReal.mul := ⟨PReal.mul_comm⟩

theorem PReal.mul_one (x : PReal) : x.mul PReal.one = x := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨p, q, hp, hq, hr⟩
    exact x.down (QPos.lt_of_lt_of_le hr (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl p) (QPos.le_of_lt hq)) (QPos.le_of_eqv (QPos.mul_one_eqv p)))) hp
  · intro hr; obtain ⟨p, hrp, hp⟩ := x.open_cut hr
    have hrpi : (r.mul p.inv).lt QPos.one :=
      QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right hrp) (QPos.le_of_eqv (QPos.mul_inv_eqv p))
    have hmid := QPos.mid_between hrpi
    refine ⟨p, (r.mul p.inv).mid QPos.one, hp, hmid.2, ?_⟩
    have hm := QPos.mul_lt_mul_left (a := p) hmid.1
    have hl : r.le (p.mul (r.mul p.inv)) :=
      QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_one_eqv r))
        (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl r) (QPos.le_of_eqv_symm (QPos.mul_inv_eqv p)))
          (QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_assoc_eqv r p p.inv))
            (QPos.le_trans (QPos.mul_le_mul (QPos.le_of_eqv (QPos.mul_comm_eqv r p)) (QPos.le_refl _))
              (QPos.le_of_eqv (QPos.mul_assoc_eqv p r p.inv)))))
    exact QPos.lt_of_le_of_lt hl hm

theorem PReal.one_mul (x : PReal) : PReal.one.mul x = x := by rw [PReal.mul_comm, PReal.mul_one]

theorem PReal.mul_add (x y z : PReal) : x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hr⟩
    have h1 := QPos.lt_of_lt_of_le hr (QPos.mul_le_mul (QPos.le_refl a) (QPos.le_of_lt hbc))
    have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv (QPos.mul_add_eqv a b c))
    obtain ⟨a', ha1, ha2⟩ := x.open_cut ha
    exact ⟨a.mul b, a.mul c, ⟨a', b, ha2, hb, QPos.mul_lt_mul_right ha1⟩,
           ⟨a', c, ha2, hc, QPos.mul_lt_mul_right ha1⟩, h2⟩
  · rintro ⟨u, v, ⟨a1, b, ha1, hb, hu⟩, ⟨a2, c, ha2, hc, hv⟩, hr⟩
    rcases QPos.lt_or_le a1 a2 with h12 | h21
    · have hu' := QPos.lt_trans hu (QPos.mul_lt_mul_right h12)
      have h1 := QPos.lt_of_lt_of_le hr (QPos.add_le_add (QPos.le_of_lt hu') (QPos.le_of_lt hv))
      have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_symm (QPos.mul_add_eqv a2 b c))
      obtain ⟨b', hb1, hb2⟩ := y.open_cut hb
      exact ⟨a2, b.add c, ha2, ⟨b', c, hb2, hc, QPos.add_lt_add_right hb1⟩, h2⟩
    · have hv' := QPos.lt_of_lt_of_le hv (QPos.mul_le_mul h21 (QPos.le_refl c))
      have h1 := QPos.lt_of_lt_of_le hr (QPos.add_le_add (QPos.le_of_lt hu) (QPos.le_of_lt hv'))
      have h2 := QPos.lt_of_lt_of_le h1 (QPos.le_of_eqv_symm (QPos.mul_add_eqv a1 b c))
      obtain ⟨b', hb1, hb2⟩ := y.open_cut hb
      exact ⟨a1, b.add c, ha1, ⟨b', c, hb2, hc, QPos.add_lt_add_right hb1⟩, h2⟩

theorem PReal.mul_inv (x : PReal) : x.mul x.inv = PReal.one := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨p, q, hp, ⟨s, hsq, hns⟩, hr⟩
    have hps : p.le s := by rcases QPos.lt_or_le p s with h | h; exact QPos.le_of_lt h; exact False.elim (hns (x.cut_of_le h hp))
    have hpq : (p.mul q).lt QPos.one :=
      QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right (QPos.lt_of_le_of_lt hps hsq))
        (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv q.inv q)) (QPos.le_of_eqv (QPos.mul_inv_eqv q)))
    exact QPos.lt_trans hr hpq
  · intro hr
    have h1ri : QPos.one.lt r.inv :=
      QPos.lt_of_le_of_lt (by unfold QPos.le QPos.one QPos.ofNatSucc QPos.inv; decide) (QPos.inv_lt_inv hr)
    obtain ⟨eps, heps⟩ := QPos.sub_exists h1ri
    obtain ⟨p, q, hp, hq, hlt⟩ := PReal.exists_tight_mul x eps
    have hqpr : q.lt (p.mul r.inv) := QPos.lt_of_lt_of_le hlt (QPos.mul_le_mul (QPos.le_refl p) (QPos.le_of_eqv heps))
    have hm := QPos.mid_between hqpr
    let m := q.mid (p.mul r.inv)
    refine ⟨p, m.inv, hp, ⟨q, by rw [QPos.inv_inv]; exact hm.1, hq⟩, ?_⟩
    have hm3 := QPos.mul_lt_mul_right (c := m.inv) hm.2
    have hpm : ((p.mul r.inv).mul m.inv).le ((p.mul m.inv).mul r.inv) :=
      QPos.le_trans (QPos.le_of_eqv (QPos.mul_assoc_eqv p r.inv m.inv))
        (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl p) (QPos.le_of_eqv (QPos.mul_comm_eqv r.inv m.inv)))
          (QPos.le_of_eqv_symm (QPos.mul_assoc_eqv p m.inv r.inv)))
    have h1lt : QPos.one.lt ((p.mul m.inv).mul r.inv) :=
      QPos.lt_of_le_of_lt (QPos.le_of_eqv_symm (QPos.mul_inv_eqv m)) (QPos.lt_of_lt_of_le hm3 hpm)
    have hrm := QPos.mul_lt_mul_right (c := r) h1lt
    have hl1 : r.le (QPos.one.mul r) := QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_one_eqv r)) (QPos.le_of_eqv (QPos.mul_comm_eqv r QPos.one))
    have hr1 : (((p.mul m.inv).mul r.inv).mul r).le (p.mul m.inv) :=
      QPos.le_trans (QPos.le_of_eqv (QPos.mul_assoc_eqv _ r.inv r))
        (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl _) (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv r.inv r)) (QPos.le_of_eqv (QPos.mul_inv_eqv r))))
          (QPos.le_of_eqv (QPos.mul_one_eqv _)))
    exact QPos.lt_of_le_of_lt hl1 (QPos.lt_of_lt_of_le hrm hr1)

theorem PReal.lt_add_right (x y : PReal) : x.lt (x.add y) := by
  obtain ⟨e, he⟩ := y.nonempty; obtain ⟨p, q, hp, hnq, hlt⟩ := PReal.exists_tight_add x e
  exact ⟨q, ⟨p, e, hp, he, hlt⟩, hnq⟩

theorem PReal.add_le_add {x1 x2 y1 y2 : PReal} (h1 : x1.le x2) (h2 : y1.le y2) :
    (x1.add y1).le (x2.add y2) := fun _ ⟨p, q, hp, hq, hr⟩ => ⟨p, q, h1 p hp, h2 q hq, hr⟩

theorem PReal.add_lt_add_left {x y z : PReal} (h : y.lt z) : (x.add y).lt (x.add z) := by
  obtain ⟨q1, hq1z, hnq1y⟩ := h; obtain ⟨q2, hq12, hq2z⟩ := z.open_cut hq1z
  obtain ⟨e, he⟩ := QPos.sub_exists hq12; obtain ⟨p1, p2, hp1x, hnp2x, hp12⟩ := PReal.exists_tight_add x e
  refine ⟨p2.add q1, ⟨p1, q2, hp1x, hq2z, ?_⟩, ?_⟩
  · have h1 := QPos.add_lt_add_right (c := q1) hp12
    have h2 : ((p1.add e).add q1).le (p1.add q2) :=
      QPos.le_trans (QPos.le_of_eqv (QPos.add_assoc_eqv p1 e q1))
        (QPos.add_le_add (QPos.le_refl p1) (QPos.le_trans (QPos.le_of_eqv (QPos.add_comm_eqv e q1)) (QPos.le_of_eqv he)))
    exact QPos.lt_of_lt_of_le h1 h2
  · rintro ⟨a, b, hax, hby, hlt⟩
    have hap : a.le p2 := by rcases QPos.lt_or_le a p2 with h' | h'; exact QPos.le_of_lt h'; exact False.elim (hnp2x (x.cut_of_le h' hax))
    have hbq : b.le q1 := by rcases QPos.lt_or_le b q1 with h' | h'; exact QPos.le_of_lt h'; exact False.elim (hnq1y (y.cut_of_le h' hby))
    exact QPos.lt_irrefl _ (QPos.lt_of_lt_of_le hlt (QPos.add_le_add hap hbq))

theorem PReal.add_lt_add_right {x y z : PReal} (h : x.lt y) : (x.add z).lt (y.add z) := by
  rw [PReal.add_comm x z, PReal.add_comm y z]; exact PReal.add_lt_add_left h

theorem PReal.add_lt_add {x1 x2 y1 y2 : PReal} (h1 : x1.lt x2) (h2 : y1.lt y2) : (x1.add y1).lt (x2.add y2) :=
  PReal.lt_trans (PReal.add_lt_add_right h1) (PReal.add_lt_add_left h2)

theorem PReal.add_lt_add_left_iff {x y z : PReal} : (x.add y).lt (x.add z) ↔ y.lt z :=
  ⟨fun h => by
    rcases PReal.lt_trich y z with h1 | rfl | h2
    · exact h1
    · exact False.elim (PReal.lt_irrefl _ h)
    · exact False.elim (PReal.lt_irrefl _ (PReal.lt_trans h (PReal.add_lt_add_left h2))),
   PReal.add_lt_add_left⟩

theorem PReal.add_lt_add_right_iff {x y z : PReal} : (x.add z).lt (y.add z) ↔ x.lt y := by
  rw [PReal.add_comm x z, PReal.add_comm y z]; exact PReal.add_lt_add_left_iff

theorem PReal.add_cancel_left {x y z : PReal} (h : x.add y = x.add z) : y = z := by
  rcases PReal.lt_trich y z with hlt | heq | hgt
  · exact False.elim (PReal.lt_irrefl _ (h ▸ PReal.add_lt_add_left (x := x) hlt))
  · exact heq
  · exact False.elim (PReal.lt_irrefl _ (h.symm ▸ PReal.add_lt_add_left (x := x) hgt))

theorem PReal.mul_le_mul {x1 x2 y1 y2 : PReal} (h1 : x1.le x2) (h2 : y1.le y2) :
    (x1.mul y1).le (x2.mul y2) := fun _ ⟨p, q, hp, hq, hr⟩ => ⟨p, q, h1 p hp, h2 q hq, hr⟩

theorem PReal.mul_lt_mul_left {x y z : PReal} (h : y.lt z) : (x.mul y).lt (x.mul z) := by
  obtain ⟨q1, hq1z, hnq1y⟩ := h; obtain ⟨q2, hq12, hq2z⟩ := z.open_cut hq1z
  have hrat : QPos.one.lt (q2.mul q1.inv) :=
    QPos.lt_of_le_of_lt (QPos.le_of_eqv_symm (QPos.mul_inv_eqv q1)) (QPos.mul_lt_mul_right hq12)
  obtain ⟨eps, heps⟩ := QPos.sub_exists hrat
  obtain ⟨p1, p2, hp1x, hnp2x, hp12⟩ := PReal.exists_tight_mul x eps
  refine ⟨p2.mul q1, ⟨p1, q2, hp1x, hq2z, ?_⟩, ?_⟩
  · have h1 := QPos.mul_lt_mul_right (c := q1) hp12
    have h2 : ((p1.mul (QPos.one.add eps)).mul q1).le (p1.mul q2) :=
      QPos.le_trans (QPos.le_of_eqv (QPos.mul_assoc_eqv p1 _ q1))
        (QPos.mul_le_mul (QPos.le_refl p1)
          (QPos.le_trans (QPos.mul_le_mul (QPos.le_of_eqv heps) (QPos.le_refl q1))
            (QPos.le_trans (QPos.le_of_eqv (QPos.mul_assoc_eqv q2 q1.inv q1))
              (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl q2) (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv q1.inv q1)) (QPos.le_of_eqv (QPos.mul_inv_eqv q1))))
                (QPos.le_of_eqv (QPos.mul_one_eqv q2))))))
    exact QPos.lt_of_lt_of_le h1 h2
  · rintro ⟨a, b, hax, hby, hlt⟩
    have hap : a.le p2 := by rcases QPos.lt_or_le a p2 with h' | h'; exact QPos.le_of_lt h'; exact False.elim (hnp2x (x.cut_of_le h' hax))
    have hbq : b.le q1 := by rcases QPos.lt_or_le b q1 with h' | h'; exact QPos.le_of_lt h'; exact False.elim (hnq1y (y.cut_of_le h' hby))
    exact QPos.lt_irrefl _ (QPos.lt_of_lt_of_le hlt (QPos.mul_le_mul hap hbq))

theorem PReal.mul_lt_mul_right {x y z : PReal} (h : x.lt y) : (x.mul z).lt (y.mul z) := by
  rw [PReal.mul_comm x z, PReal.mul_comm y z]; exact PReal.mul_lt_mul_left h

theorem PReal.mul_lt_mul_left_iff {x y z : PReal} : (x.mul y).lt (x.mul z) ↔ y.lt z :=
  ⟨fun h => by
    rcases PReal.lt_trich y z with h1 | rfl | h2
    · exact h1
    · exact False.elim (PReal.lt_irrefl _ h)
    · exact False.elim (PReal.lt_irrefl _ (PReal.lt_trans h (PReal.mul_lt_mul_left h2))),
   PReal.mul_lt_mul_left⟩

theorem PReal.mul_lt_mul_right_iff {x y z : PReal} : (x.mul z).lt (y.mul z) ↔ x.lt y := by
  rw [PReal.mul_comm x z, PReal.mul_comm y z]; exact PReal.mul_lt_mul_left_iff

theorem PReal.sub_add {x y : PReal} (h : y.lt x) : (PReal.sub x y h).add y = x := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨a, b, ⟨p, q, hpx, hnqy, haqp⟩, hby, hr⟩
    have hbq : b.le q := by rcases QPos.lt_or_le b q with h' | h'; exact QPos.le_of_lt h'; exact False.elim (hnqy (y.cut_of_le h' hby))
    exact x.down (QPos.lt_trans (QPos.lt_of_lt_of_le hr (QPos.add_le_add (QPos.le_refl a) hbq)) haqp) hpx
  · intro hrx; obtain ⟨p, hrp, hpx⟩ := x.open_cut hrx
    have hm := QPos.mid_between hrp
    let m := r.mid p
    obtain ⟨e2, he2⟩ := QPos.sub_exists hm.2
    obtain ⟨q1, q2, hq1y, hnq2y, hq12⟩ := PReal.exists_tight_add y e2
    rcases QPos.lt_or_le q1 r with hq1r | hrq1
    · obtain ⟨a, ha⟩ := QPos.sub_exists hq1r
      obtain ⟨q1', hq1_lt, hq1'y⟩ := y.open_cut hq1y
      refine ⟨a, q1', ⟨p, q2, hpx, hnq2y, ?_⟩, hq1'y, ?_⟩
      · have h1 := QPos.add_lt_add_left (a := a) hq12
        have h2 : (a.add (q1.add e2)).le ((q1.add a).add e2) :=
          QPos.le_trans (QPos.le_of_eqv_symm (QPos.add_assoc_eqv a q1 e2))
            (QPos.add_le_add (QPos.le_of_eqv (QPos.add_comm_eqv a q1)) (QPos.le_refl e2))
        have h3 : ((q1.add a).add e2).le (m.add e2) :=
          QPos.add_le_add (QPos.le_trans (QPos.le_of_eqv ha) (QPos.le_of_lt hm.1)) (QPos.le_refl e2)
        exact QPos.lt_of_lt_of_le h1 (QPos.le_trans h2 (QPos.le_trans h3 (QPos.le_of_eqv he2)))
      · have h1 := QPos.add_lt_add_left (a := a) hq1_lt
        exact QPos.lt_of_le_of_lt (QPos.le_trans (QPos.le_of_eqv_symm ha) (QPos.le_of_eqv (QPos.add_comm_eqv q1 a))) h1
    · obtain ⟨a, ha⟩ := (PReal.sub x y h).nonempty
      exact ⟨a, q1, ha, hq1y, QPos.lt_of_le_of_lt hrq1 (QPos.lt_of_lt_of_le (QPos.lt_add_right q1 a) (QPos.le_of_eqv (QPos.add_comm_eqv q1 a)))⟩

theorem PReal.add_sub {x y : PReal} :
    PReal.sub (x.add y) y (by rw [PReal.add_comm]; exact PReal.lt_add_right y x) = x :=
  PReal.add_cancel_left (x := y) (by rw [PReal.add_comm y, PReal.sub_add, PReal.add_comm])

theorem PReal.lt_sub_iff {x y z : PReal} (h : y.lt x) : z.lt (PReal.sub x y h) ↔ (z.add y).lt x := by
  rw [← PReal.add_lt_add_right_iff (z := y), PReal.sub_add h]

theorem PReal.sub_lt_iff {x y z : PReal} (h : y.lt x) : (PReal.sub x y h).lt z ↔ x.lt (z.add y) := by
  rw [← PReal.add_lt_add_right_iff (z := y), PReal.sub_add h]

theorem PReal.sub_lt_sub_of_lt {x1 x2 y : PReal} (h1 : y.lt x1) (h2 : y.lt x2) (h12 : x1.lt x2) :
    (PReal.sub x1 y h1).lt (PReal.sub x2 y h2) := by
  rw [PReal.sub_lt_iff, PReal.sub_add h2]; exact h12

theorem PReal.mul_inv_cancel_right (x y : PReal) : (x.mul y).mul y.inv = x := by
  rw [PReal.mul_assoc, PReal.mul_inv, PReal.mul_one]

theorem PReal.inv_mul_cancel_right (x y : PReal) : (x.mul y.inv).mul y = x := by
  rw [PReal.mul_assoc, PReal.mul_comm y.inv y, PReal.mul_inv, PReal.mul_one]

theorem PReal.lt_mul_inv_iff {x y z : PReal} : x.lt (y.mul z.inv) ↔ (x.mul z).lt y := by
  rw [← PReal.mul_lt_mul_right_iff (z := z), PReal.inv_mul_cancel_right]

theorem PReal.mul_inv_lt_iff {x y z : PReal} : (x.mul z.inv).lt y ↔ x.lt (y.mul z) := by
  rw [← PReal.mul_lt_mul_right_iff (z := z), PReal.inv_mul_cancel_right]

theorem PReal.ofQPos_add (a b : QPos) : (PReal.ofQPos a).add (PReal.ofQPos b) = PReal.ofQPos (a.add b) := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨p, q, hp, hq, hr⟩; exact QPos.lt_trans hr (QPos.add_lt_add hp hq)
  · intro hr
    have hs : (r.mul (a.add b).inv).lt QPos.one :=
      QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right hr) (QPos.le_of_eqv (QPos.mul_inv_eqv (a.add b)))
    have ht := QPos.mid_between hs
    let t := (r.mul (a.add b).inv).mid QPos.one
    refine ⟨t.mul a, t.mul b, ?_, ?_, ?_⟩
    · exact QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right ht.2) (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv QPos.one a)) (QPos.le_of_eqv (QPos.mul_one_eqv a)))
    · exact QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right ht.2) (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv QPos.one b)) (QPos.le_of_eqv (QPos.mul_one_eqv b)))
    · have hm := QPos.mul_lt_mul_right (c := a.add b) ht.1
      have hl : r.le ((r.mul (a.add b).inv).mul (a.add b)) :=
        QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_one_eqv r))
          (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl r) (QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_inv_eqv _)) (QPos.le_of_eqv (QPos.mul_comm_eqv _ _))))
            (QPos.le_of_eqv_symm (QPos.mul_assoc_eqv _ _ _)))
      exact QPos.lt_of_le_of_lt hl (QPos.lt_of_lt_of_le hm (QPos.le_of_eqv (QPos.mul_add_eqv t a b)))

theorem PReal.ofQPos_mul (a b : QPos) : (PReal.ofQPos a).mul (PReal.ofQPos b) = PReal.ofQPos (a.mul b) := by
  apply PReal.ext; intro r; constructor
  · rintro ⟨p, q, hp, hq, hr⟩; exact QPos.lt_trans hr (QPos.lt_trans (QPos.mul_lt_mul_right hp) (QPos.mul_lt_mul_left hq))
  · intro hr
    have hs : (r.mul (a.mul b).inv).lt QPos.one :=
      QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right hr) (QPos.le_of_eqv (QPos.mul_inv_eqv (a.mul b)))
    have ht := QPos.mid_between hs
    let t := (r.mul (a.mul b).inv).mid QPos.one
    have ht' := QPos.mid_between ht.2
    let t' := t.mid QPos.one
    have huv : (t.mul t'.inv).lt QPos.one :=
      QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right ht'.1) (QPos.le_of_eqv (QPos.mul_inv_eqv t'))
    refine ⟨(t.mul t'.inv).mul a, t'.mul b, ?_, ?_, ?_⟩
    · exact QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right huv) (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv QPos.one a)) (QPos.le_of_eqv (QPos.mul_one_eqv a)))
    · exact QPos.lt_of_lt_of_le (QPos.mul_lt_mul_right ht'.2) (QPos.le_trans (QPos.le_of_eqv (QPos.mul_comm_eqv QPos.one b)) (QPos.le_of_eqv (QPos.mul_one_eqv b)))
    · have hm := QPos.mul_lt_mul_right (c := a.mul b) ht.1
      have hl : r.le ((r.mul (a.mul b).inv).mul (a.mul b)) :=
        QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_one_eqv r))
          (QPos.le_trans (QPos.mul_le_mul (QPos.le_refl r) (QPos.le_trans (QPos.le_of_eqv_symm (QPos.mul_inv_eqv _)) (QPos.le_of_eqv (QPos.mul_comm_eqv _ _))))
            (QPos.le_of_eqv_symm (QPos.mul_assoc_eqv _ _ _)))
      have hprod : (t.mul (a.mul b)).le (((t.mul t'.inv).mul a).mul (t'.mul b)) := by
        unfold QPos.le QPos.mul QPos.inv; dsimp only
        have : t.num * (a.num * b.num) * (t.den * t'.num * a.den * (t'.den * b.den)) =
               t.num * t'.den * a.num * (t'.num * b.num) * (t.den * (a.den * b.den)) := by ac_rfl
        exact Nat.le_of_eq this
      exact QPos.lt_of_le_of_lt hl (QPos.lt_of_lt_of_le hm hprod)

theorem PReal.half_add_half : PReal.half.add PReal.half = PReal.one := by
  unfold PReal.half PReal.one; rw [PReal.ofQPos_add]
  apply PReal.ext; intro r; unfold PReal.ofQPos QPos.lt QPos.add QPos.half QPos.one QPos.ofNatSucc; dsimp only; omega

theorem PReal.two_mul_half : PReal.two.mul PReal.half = PReal.one := by
  unfold PReal.two PReal.half PReal.one; rw [PReal.ofQPos_mul]
  apply PReal.ext; intro r; unfold PReal.ofQPos QPos.lt QPos.mul QPos.two QPos.half QPos.one QPos.ofNatSucc; dsimp only; omega

theorem PReal.one_add_one : PReal.one.add PReal.one = PReal.two := by
  unfold PReal.one PReal.two; rw [PReal.ofQPos_add]
  apply PReal.ext; intro r; unfold PReal.ofQPos QPos.lt QPos.add QPos.two QPos.one QPos.ofNatSucc; dsimp only; omega

theorem PReal.half_lt_one : PReal.half.lt PReal.one :=
  ⟨QPos.half, by unfold PReal.one PReal.ofQPos QPos.lt QPos.half QPos.one QPos.ofNatSucc; decide, QPos.lt_irrefl _⟩

theorem PReal.inv_lt_inv {x y : PReal} (h : x.lt y) : y.inv.lt x.inv := by
  rw [← PReal.mul_lt_mul_left_iff (x := x), PReal.mul_inv, PReal.mul_inv_lt_iff, PReal.one_mul]; exact h

theorem PReal.inv_inv (x : PReal) : x.inv.inv = x := by
  rcases PReal.lt_trich x.inv.inv x with h | h | h
  · exact False.elim (PReal.lt_irrefl _ (by have := PReal.mul_lt_mul_left (x := x.inv) h; rw [PReal.mul_inv, PReal.mul_comm x.inv x, PReal.mul_inv] at this; exact this))
  · exact h
  · exact False.elim (PReal.lt_irrefl _ (by have := PReal.mul_lt_mul_left (x := x.inv) h; rw [PReal.mul_inv, PReal.mul_comm x.inv x, PReal.mul_inv] at this; exact this))

/-! ### Unit Interval `[0, 1]` (`UnitR`), Open Neighborhoods, and Connectedness (`unitR_connected`) -/

/-- Exact unit interval `[0, 1]` represented as `val = 1 + r ∈ [1, 2] ⊂ PReal` (zero `0`-edge cases!). -/
structure UnitR where
  val : PReal
  hlo : PReal.one.le val
  hhi : val.le PReal.two

def UnitR.zero : UnitR := ⟨PReal.one, PReal.le_refl _, PReal.lt_implies_le (by rw [← PReal.one_add_one]; exact PReal.lt_add_right _ _)⟩
def UnitR.one : UnitR := ⟨PReal.two, PReal.lt_implies_le (by rw [← PReal.one_add_one]; exact PReal.lt_add_right _ _), PReal.le_refl _⟩

theorem UnitR.ext {r s : UnitR} (h : r.val = s.val) : r = s := by cases r; cases s; cases h; rfl

def UnitR.Around (r0 : UnitR) (P : UnitR → Prop) : Prop :=
  ∃ a b : PReal, a.lt r0.val ∧ r0.val.lt b ∧ ∀ s : UnitR, a.lt s.val → s.val.lt b → P s

theorem UnitR.around_self {r0 : UnitR} {P : UnitR → Prop} (h : UnitR.Around r0 P) : P r0 :=
  let ⟨_, _, ha, hb, hall⟩ := h; hall r0 ha hb

theorem UnitR.around_mono {r0 : UnitR} {P Q : UnitR → Prop}
    (h : UnitR.Around r0 P) (himp : ∀ s, P s → Q s) : UnitR.Around r0 Q :=
  let ⟨a, b, ha, hb, hall⟩ := h; ⟨a, b, ha, hb, fun s hsa hsb => himp s (hall s hsa hsb)⟩

theorem UnitR.around_and {r0 : UnitR} {P Q : UnitR → Prop}
    (h1 : UnitR.Around r0 P) (h2 : UnitR.Around r0 Q) : UnitR.Around r0 (fun s => P s ∧ Q s) := by
  obtain ⟨a1, b1, ha1, hb1, hp⟩ := h1; obtain ⟨a2, b2, ha2, hb2, hq⟩ := h2
  refine ⟨a1.max a2, b1.min b2, PReal.max_lt ha1 ha2, PReal.lt_min hb1 hb2, fun s hsa hsb => ?_⟩
  exact ⟨hp s (PReal.lt_of_le_of_lt (PReal.left_le_max _ _) hsa) (PReal.lt_of_lt_of_le hsb (PReal.min_le_left _ _)),
         hq s (PReal.lt_of_le_of_lt (PReal.right_le_max _ _) hsa) (PReal.lt_of_lt_of_le hsb (PReal.min_le_right _ _))⟩

/-- **Connectedness of `[0, 1]` (`[机证]` from `PReal.sSup`)**: -/
theorem unitR_connected (P : UnitR → Prop)
    (hopen : ∀ r, P r → UnitR.Around r P)
    (hclosed : ∀ r, ¬ P r → UnitR.Around r (fun s => ¬ P s))
    (h0 : P UnitR.zero) : ∀ r : UnitR, P r := by
  let S : PReal → Prop := fun x =>
    PReal.one.le x ∧ x.le PReal.two ∧ ∀ s : UnitR, s.val.le x → P s
  have hne : ∃ x, S x := ⟨PReal.one, PReal.le_refl _, UnitR.zero.hhi, fun s hs => by
    have heq : s = UnitR.zero := UnitR.ext (PReal.le_antisymm hs s.hlo); exact heq ▸ h0⟩
  have hbdd : ∃ b, ∀ x, S x → x.le b := ⟨PReal.two, fun _ hx => hx.2.1⟩
  let cVal : PReal := PReal.sSup S hne hbdd
  have hc_lo : PReal.one.le cVal := PReal.le_trans hne.choose_spec.1 (PReal.le_sSup hne.choose_spec)
  have hc_hi : cVal.le PReal.two := PReal.sSup_le fun _ hx => hx.2.1
  let c : UnitR := ⟨cVal, hc_lo, hc_hi⟩
  have hPc : P c := Classical.byContradiction fun hnc => by
    obtain ⟨a, b, hac, hcb, hnot⟩ := hclosed c hnc
    obtain ⟨x, hxS, hax⟩ := (@PReal.lt_sSup_iff S hne hbdd a).mp hac
    let xU : UnitR := ⟨x, hxS.1, hxS.2.1⟩
    exact hnot xU hax (PReal.lt_of_le_of_lt (@PReal.le_sSup S hne hbdd x hxS) hcb) (hxS.2.2 xU (PReal.le_refl _))
  have hle_c : ∀ s : UnitR, s.val.le cVal → P s := fun s hs => by
    rcases PReal.le_iff_lt_or_eq.mp hs with hlt | heq
    · obtain ⟨x, hxS, hsx⟩ := (@PReal.lt_sSup_iff S hne hbdd s.val).mp hlt
      exact hxS.2.2 s (PReal.lt_implies_le hsx)
    · exact (UnitR.ext heq : s = c) ▸ hPc
  have hc_two : cVal = PReal.two := by
    rcases PReal.le_iff_lt_or_eq.mp hc_hi with hlt | heq
    · exfalso
      obtain ⟨a, b, hac, hcb, hyes⟩ := hopen c hPc
      let b' := b.min PReal.two
      obtain ⟨y, hcy, hyb'⟩ := PReal.exists_between (PReal.lt_min hcb hlt)
      have hyS : S y := ⟨PReal.le_trans hc_lo (PReal.lt_implies_le hcy),
        PReal.le_trans (PReal.lt_implies_le hyb') (PReal.min_le_right _ _), fun s hsy => by
        rcases PReal.le_total s.val cVal with hsc | hcs
        · exact hle_c s hsc
        · exact hyes s (PReal.lt_of_lt_of_le hac hcs) (PReal.lt_of_le_of_lt hsy (PReal.lt_of_lt_of_le hyb' (PReal.min_le_left _ _)))⟩
      exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hcy (@PReal.le_sSup S hne hbdd y hyS))
    · exact heq
  intro r; exact hle_c r (hc_two ▸ r.hhi)

/-- Exact `High.lean` trichotomy transfer on `[0, 1]`. -/
theorem sameTest_unitR (answer : UnitR → Ordering)
    (hstrict : ∀ r, answer r ≠ .eq → UnitR.Around r (fun s => answer s = answer r))
    (hgerms : ∀ r, answer r = .eq → UnitR.Around r (fun s => answer s = .eq)) :
    answer UnitR.zero = answer UnitR.one := by
  have hloc : ∀ r, UnitR.Around r (fun s => answer s = answer r) := fun r => by
    by_cases he : answer r = .eq
    · rw [he]; exact hgerms r he
    · exact hstrict r he
  have hall := unitR_connected (fun r => answer r = answer UnitR.zero)
    (fun r hr => UnitR.around_mono (hloc r) fun s hs => hs.trans hr)
    (fun r hnr => UnitR.around_mono (hloc r) fun s hs h0 => hnr (hs.symm.trans h0)) rfl
  exact (hall UnitR.one).symm

/-- Exact convex combination `(1 - r) * a + r * b` for `r : UnitR` (`r.val = 1 + t ∈ [1, 2]`). -/
noncomputable def UnitR.mix (r : UnitR) (a b : PReal) : PReal :=
  if h0 : r.val = PReal.one then a
  else if h1 : r.val = PReal.two then b
  else
    have ht0 : PReal.one.lt r.val := (PReal.le_iff_lt_or_eq.mp r.hlo).resolve_right (Ne.symm h0)
    have ht1 : r.val.lt PReal.two := (PReal.le_iff_lt_or_eq.mp r.hhi).resolve_right h1
    ((PReal.sub PReal.two r.val ht1).mul a).add ((PReal.sub r.val PReal.one ht0).mul b)

theorem UnitR.mix_zero (a b : PReal) : UnitR.mix UnitR.zero a b = a := by
  unfold UnitR.mix UnitR.zero; simp

theorem UnitR.mix_one (a b : PReal) : UnitR.mix UnitR.one a b = b := by
  unfold UnitR.mix UnitR.one
  have hlt : PReal.one.lt PReal.two := by rw [← PReal.one_add_one]; exact PReal.lt_add_right PReal.one PReal.one
  have hne : PReal.two ≠ PReal.one := fun h => PReal.lt_irrefl PReal.one (h ▸ hlt)
  simp [hne]

theorem UnitR.mix_self (r : UnitR) (a : PReal) : UnitR.mix r a a = a := by
  unfold UnitR.mix
  split; rfl; split; rfl
  rename_i h0 h1; dsimp only
  have ht0 : PReal.one.lt r.val := (PReal.le_iff_lt_or_eq.mp r.hlo).resolve_right (Ne.symm h0)
  have ht1 : r.val.lt PReal.two := (PReal.le_iff_lt_or_eq.mp r.hhi).resolve_right h1
  have hsum : (PReal.sub PReal.two r.val ht1).add (PReal.sub r.val PReal.one ht0) = PReal.one := by
    apply PReal.add_cancel_left (x := PReal.one)
    rw [PReal.one_add_one, PReal.add_comm PReal.one, PReal.add_assoc, PReal.sub_add ht0, PReal.sub_add ht1]
  rw [PReal.mul_comm _ a, PReal.mul_comm _ a, ← PReal.mul_add, hsum, PReal.mul_one]

theorem UnitR.mix_lt_mix (r : UnitR) {a1 a2 b1 b2 : PReal} (ha : a1.lt a2) (hb : b1.lt b2) :
    (UnitR.mix r a1 b1).lt (UnitR.mix r a2 b2) := by
  unfold UnitR.mix; split; exact ha; split; exact hb
  exact PReal.add_lt_add (PReal.mul_lt_mul_left ha) (PReal.mul_lt_mul_left hb)

theorem UnitR.mix_between (r : UnitR) (a b : PReal) :
    (a.min b).le (UnitR.mix r a b) ∧ (UnitR.mix r a b).le (a.max b) := by
  have hmono : ∀ {x1 x2 y1 y2}, x1.le x2 → y1.le y2 → (UnitR.mix r x1 y1).le (UnitR.mix r x2 y2) := by
    intro x1 x2 y1 y2 hx hy; unfold UnitR.mix; split; exact hx; split; exact hy
    exact PReal.add_le_add (PReal.mul_le_mul (PReal.le_refl _) hx) (PReal.mul_le_mul (PReal.le_refl _) hy)
  exact ⟨UnitR.mix_self r (a.min b) ▸ hmono (PReal.min_le_left _ _) (PReal.min_le_right _ _),
         UnitR.mix_self r (a.max b) ▸ hmono (PReal.left_le_max _ _) (PReal.right_le_max _ _)⟩

private theorem preal_add_ac_swap (x y z : PReal) : x.add (y.add z) = y.add (x.add z) := by
  rw [← PReal.add_assoc, PReal.add_comm x y, PReal.add_assoc]

theorem UnitR.mix_continuous (r0 : UnitR) (a b : PReal) (lo hi : PReal)
    (hlo : lo.lt (UnitR.mix r0 a b)) (hhi : (UnitR.mix r0 a b).lt hi) :
    UnitR.Around r0 (fun s => lo.lt (UnitR.mix s a b) ∧ (UnitR.mix s a b).lt hi) := by
  have h2mul : ∀ x : PReal, PReal.two.mul x = x.add x := fun x => by
    rw [← PReal.one_add_one, PReal.mul_comm _ x, PReal.mul_add, PReal.mul_one]
  have hlin : ∀ r : UnitR,
      (UnitR.mix r a b).add (b.add (r.val.mul a)) = (PReal.two.mul a).add (r.val.mul b) := by
    intro r; unfold UnitR.mix
    split
    · rename_i h0; rw [h0, PReal.one_mul, PReal.one_mul, h2mul]; ac_rfl
    · split
      · rename_i h1; rw [h1, h2mul b]; ac_rfl
      · rename_i h0 h1; dsimp only
        have ht0 : PReal.one.lt r.val := (PReal.le_iff_lt_or_eq.mp r.hlo).resolve_right (Ne.symm h0)
        have ht1 : r.val.lt PReal.two := (PReal.le_iff_lt_or_eq.mp r.hhi).resolve_right h1
        have ha_sum : ((PReal.sub PReal.two r.val ht1).mul a).add (r.val.mul a) = PReal.two.mul a := by
          rw [PReal.mul_comm _ a, PReal.mul_comm r.val a, ← PReal.mul_add, PReal.sub_add ht1, PReal.mul_comm]
        have hb_sum : ((PReal.sub r.val PReal.one ht0).mul b).add b = r.val.mul b := by
          conv => lhs; arg 2; rw [← PReal.one_mul b]
          rw [PReal.mul_comm _ b, PReal.mul_comm PReal.one b, ← PReal.mul_add, PReal.sub_add ht0, PReal.mul_comm]
        rw [PReal.add_assoc, ← PReal.add_assoc ((PReal.sub r.val PReal.one ht0).mul b), hb_sum,
            PReal.add_comm (r.val.mul b), ← PReal.add_assoc, ha_sum]
  rcases PReal.lt_trich a b with hab | rfl | hba
  · let d : PReal := PReal.sub b a hab
    have hform : ∀ r : UnitR, (UnitR.mix r a b).add d = a.add (r.val.mul d) := fun r => by
      apply PReal.add_cancel_left (x := b.add (r.val.mul a))
      have h1 : (b.add (r.val.mul a)).add ((UnitR.mix r a b).add d) =
          ((PReal.two.mul a).add (r.val.mul b)).add d := by
        rw [← PReal.add_assoc, PReal.add_comm (b.add (r.val.mul a)), hlin r]
      rw [h1, ← PReal.sub_add hab, PReal.mul_add, h2mul a]
      change ((a.add a).add ((r.val.mul d).add (r.val.mul a))).add d =
             ((d.add a).add (r.val.mul a)).add (a.add (r.val.mul d))
      ac_rfl
    have hlo_d : (lo.add d).lt (a.add (r0.val.mul d)) := by rw [← hform r0]; exact PReal.add_lt_add_right hlo
    have hhi_d : (a.add (r0.val.mul d)).lt (hi.add d) := by rw [← hform r0]; exact PReal.add_lt_add_right hhi
    have hu_ex : ∃ u : PReal, u.lt r0.val ∧ (lo.add d).lt (a.add (u.mul d)) := by
      rcases PReal.lt_trich a (lo.add d) with hlt | heq | hgt
      · let target := (PReal.sub (lo.add d) a hlt).mul d.inv
        have htr0 : target.lt r0.val := by
          rw [PReal.mul_inv_lt_iff, PReal.sub_lt_iff, PReal.add_comm (r0.val.mul d) a]; exact hlo_d
        obtain ⟨u, hu1, hu2⟩ := PReal.exists_between htr0
        refine ⟨u, hu2, ?_⟩
        rw [PReal.mul_inv_lt_iff, PReal.sub_lt_iff, PReal.add_comm (u.mul d) a] at hu1; exact hu1
      · obtain ⟨u, hu⟩ := PReal.exists_lt r0.val; exact ⟨u, hu, heq ▸ PReal.lt_add_right a (u.mul d)⟩
      · obtain ⟨u, hu⟩ := PReal.exists_lt r0.val; exact ⟨u, hu, PReal.lt_trans hgt (PReal.lt_add_right a (u.mul d))⟩
    have hv_ex : ∃ v : PReal, r0.val.lt v ∧ (a.add (v.mul d)).lt (hi.add d) := by
      have ha_hi : a.lt (hi.add d) := PReal.lt_trans (PReal.lt_add_right a (r0.val.mul d)) hhi_d
      let target := (PReal.sub (hi.add d) a ha_hi).mul d.inv
      have hr0t : r0.val.lt target := by
        rw [PReal.lt_mul_inv_iff, PReal.lt_sub_iff, PReal.add_comm]; exact hhi_d
      obtain ⟨v, hv1, hv2⟩ := PReal.exists_between hr0t
      refine ⟨v, hv1, ?_⟩
      rw [PReal.lt_mul_inv_iff, PReal.lt_sub_iff, PReal.add_comm] at hv2; exact hv2
    obtain ⟨u, hur, hulo⟩ := hu_ex; obtain ⟨v, hrv, hvhi⟩ := hv_ex
    refine ⟨u, v, hur, hrv, fun s hus hsv => ?_⟩
    exact ⟨PReal.add_lt_add_right_iff.mp (by rw [hform s]; exact PReal.lt_trans hulo (PReal.add_lt_add_left (PReal.mul_lt_mul_right hus))),
           PReal.add_lt_add_right_iff.mp (by rw [hform s]; exact PReal.lt_trans (PReal.add_lt_add_left (PReal.mul_lt_mul_right hsv)) hvhi)⟩
  · obtain ⟨u, hu⟩ := PReal.exists_lt r0.val; obtain ⟨v, hv⟩ := PReal.exists_gt r0.val
    rw [UnitR.mix_self] at hlo hhi
    exact ⟨u, v, hu, hv, fun s _ _ => by dsimp only; rw [UnitR.mix_self]; exact ⟨hlo, hhi⟩⟩
  · let d : PReal := PReal.sub a b hba
    have hform : ∀ r : UnitR, (UnitR.mix r a b).add (r.val.mul d) = b.add (PReal.two.mul d) := fun r => by
      apply PReal.add_cancel_left (x := b.add (r.val.mul a))
      have ha_eq : a = d.add b := (PReal.sub_add hba).symm
      have h1 : (b.add (r.val.mul a)).add ((UnitR.mix r a b).add (r.val.mul d)) =
          ((PReal.two.mul a).add (r.val.mul b)).add (r.val.mul d) := by
        rw [← PReal.add_assoc, PReal.add_comm (b.add (r.val.mul a)), hlin r]
      rw [h1, PReal.add_assoc (PReal.two.mul a), ← PReal.mul_add, PReal.add_comm b d, ← ha_eq]
      have h2a : PReal.two.mul a = (b.add b).add (PReal.two.mul d) := by
        rw [ha_eq, PReal.mul_add, PReal.add_comm (PReal.two.mul d), h2mul b]
      rw [h2a, PReal.add_comm b (r.val.mul a), PReal.add_assoc (r.val.mul a), PReal.add_comm (r.val.mul a), PReal.add_assoc b b]
    have hlo_d : (lo.add (r0.val.mul d)).lt (b.add (PReal.two.mul d)) := by rw [← hform r0]; exact PReal.add_lt_add_right hlo
    have hhi_d : (b.add (PReal.two.mul d)).lt (hi.add (r0.val.mul d)) := by rw [← hform r0]; exact PReal.add_lt_add_right hhi
    have hv_ex : ∃ v : PReal, r0.val.lt v ∧ (lo.add (v.mul d)).lt (b.add (PReal.two.mul d)) := by
      have hlo_b : lo.lt (b.add (PReal.two.mul d)) := PReal.lt_trans (PReal.lt_add_right lo _) hlo_d
      let target := (PReal.sub (b.add (PReal.two.mul d)) lo hlo_b).mul d.inv
      have hr0t : r0.val.lt target := by
        rw [PReal.lt_mul_inv_iff, PReal.lt_sub_iff, PReal.add_comm]; exact hlo_d
      obtain ⟨v, hv1, hv2⟩ := PReal.exists_between hr0t
      refine ⟨v, hv1, ?_⟩
      rw [PReal.lt_mul_inv_iff, PReal.lt_sub_iff, PReal.add_comm] at hv2; exact hv2
    have hu_ex : ∃ u : PReal, u.lt r0.val ∧ (b.add (PReal.two.mul d)).lt (hi.add (u.mul d)) := by
      rcases PReal.lt_trich hi (b.add (PReal.two.mul d)) with hlt | heq | hgt
      · let target := (PReal.sub (b.add (PReal.two.mul d)) hi hlt).mul d.inv
        have htr0 : target.lt r0.val := by
          rw [PReal.mul_inv_lt_iff, PReal.sub_lt_iff, PReal.add_comm (r0.val.mul d) hi]; exact hhi_d
        obtain ⟨u, hu1, hu2⟩ := PReal.exists_between htr0
        refine ⟨u, hu2, ?_⟩
        rw [PReal.mul_inv_lt_iff, PReal.sub_lt_iff, PReal.add_comm (u.mul d) hi] at hu1; exact hu1
      · obtain ⟨u, hu⟩ := PReal.exists_lt r0.val; exact ⟨u, hu, heq ▸ PReal.lt_add_right hi (u.mul d)⟩
      · obtain ⟨u, hu⟩ := PReal.exists_lt r0.val; exact ⟨u, hu, PReal.lt_trans hgt (PReal.lt_add_right hi (u.mul d))⟩
    obtain ⟨u, hur, huhi⟩ := hu_ex; obtain ⟨v, hrv, hvlo⟩ := hv_ex
    refine ⟨u, v, hur, hrv, fun s hus hsv => ?_⟩
    exact ⟨PReal.add_lt_add_right_iff.mp (by rw [hform s]; exact PReal.lt_trans (PReal.add_lt_add_left (PReal.mul_lt_mul_right hsv)) hvlo),
           PReal.add_lt_add_right_iff.mp (by rw [hform s]; exact PReal.lt_trans huhi (PReal.add_lt_add_left (PReal.mul_lt_mul_right hus)))⟩


/-! ============================================================================
    SECTION 2: Strictly Increasing Continuous Bijections (`Homeo0`), Jointly
               Continuous Homotopy Families (`HomeoFam`), & `Germs` Bridge
    ============================================================================ -/

structure Homeo0 where
  fwd : PReal → PReal
  bwd : PReal → PReal
  bwd_fwd : ∀ x, bwd (fwd x) = x
  fwd_bwd : ∀ y, fwd (bwd y) = y
  fwd_lt_iff : ∀ x y, (fwd x).lt (fwd y) ↔ x.lt y

theorem Homeo0.fwd_inj (f : Homeo0) {x y : PReal} (h : f.fwd x = f.fwd y) : x = y := by
  have := congrArg f.bwd h; rwa [f.bwd_fwd, f.bwd_fwd] at this

theorem Homeo0.ext {f g : Homeo0} (hfwd : ∀ x, f.fwd x = g.fwd x) : f = g := by
  have hfe : f.fwd = g.fwd := funext hfwd
  have hbe : f.bwd = g.bwd := funext fun y => f.fwd_inj (by rw [f.fwd_bwd, hfwd, g.fwd_bwd])
  cases f; cases g; simp only at hfe hbe; subst hfe; subst hbe; rfl

theorem Homeo0.ext_bwd {f g : Homeo0} (hbwd : ∀ y, f.bwd y = g.bwd y) : f = g :=
  Homeo0.ext fun x => by
    have h1 := hbwd (f.fwd x)
    rw [f.bwd_fwd] at h1
    have h2 := congrArg g.fwd h1
    rw [g.fwd_bwd] at h2
    exact h2.symm

theorem Homeo0.bwd_lt_iff (f : Homeo0) (x y : PReal) : (f.bwd x).lt (f.bwd y) ↔ x.lt y := by
  have h := f.fwd_lt_iff (f.bwd x) (f.bwd y); rw [f.fwd_bwd, f.fwd_bwd] at h; exact h.symm

theorem Homeo0.fwd_le_iff (f : Homeo0) (x y : PReal) : (f.fwd x).le (f.fwd y) ↔ x.le y := by
  rw [PReal.le_iff_lt_or_eq, PReal.le_iff_lt_or_eq, f.fwd_lt_iff]
  exact ⟨fun h => h.elim Or.inl (fun e => Or.inr (f.fwd_inj e)), fun h => h.elim Or.inl (fun e => Or.inr (congrArg f.fwd e))⟩

theorem Homeo0.bwd_le_iff (f : Homeo0) (x y : PReal) : (f.bwd x).le (f.bwd y) ↔ x.le y := by
  have h := f.fwd_le_iff (f.bwd x) (f.bwd y); rw [f.fwd_bwd, f.fwd_bwd] at h; exact h.symm

theorem Homeo0.continuous (f : Homeo0) (x0 lo hi : PReal) (hlo : lo.lt (f.fwd x0)) (hhi : (f.fwd x0).lt hi) :
    ∃ a b : PReal, a.lt x0 ∧ x0.lt b ∧ ∀ x, a.lt x → x.lt b → lo.lt (f.fwd x) ∧ (f.fwd x).lt hi := by
  refine ⟨f.bwd lo, f.bwd hi, ?_, ?_, fun x hax hxb => ?_⟩
  · have := (f.bwd_lt_iff lo (f.fwd x0)).mpr hlo; rwa [f.bwd_fwd] at this
  · have := (f.bwd_lt_iff (f.fwd x0) hi).mpr hhi; rwa [f.bwd_fwd] at this
  · exact ⟨by have := (f.fwd_lt_iff (f.bwd lo) x).mpr hax; rwa [f.fwd_bwd] at this,
           by have := (f.fwd_lt_iff x (f.bwd hi)).mpr hxb; rwa [f.fwd_bwd] at this⟩

def Homeo0.idH : Homeo0 where
  fwd := id; bwd := id; bwd_fwd _ := rfl; fwd_bwd _ := rfl; fwd_lt_iff _ _ := Iff.rfl

def Homeo0.comp (f g : Homeo0) : Homeo0 where
  fwd x := g.fwd (f.fwd x)
  bwd y := f.bwd (g.bwd y)
  bwd_fwd x := by rw [g.bwd_fwd, f.bwd_fwd]
  fwd_bwd y := by rw [f.fwd_bwd, g.fwd_bwd]
  fwd_lt_iff x y := (g.fwd_lt_iff _ _).trans (f.fwd_lt_iff _ _)

def Homeo0.inv (f : Homeo0) : Homeo0 where
  fwd := f.bwd; bwd := f.fwd; bwd_fwd := f.fwd_bwd; fwd_bwd := f.bwd_fwd; fwd_lt_iff := f.bwd_lt_iff

noncomputable def Homeo0.lift (w : Homeo0) : Homeo0 where
  fwd t := if h : PReal.one.lt t then PReal.one.add (w.fwd (PReal.sub t PReal.one h)) else t
  bwd t := if h : PReal.one.lt t then PReal.one.add (w.bwd (PReal.sub t PReal.one h)) else t
  bwd_fwd x := by
    by_cases hx : PReal.one.lt x
    · simp only [hx, ↓reduceDIte]
      have hgt : PReal.one.lt (PReal.one.add (w.fwd (PReal.sub x PReal.one hx))) := PReal.lt_add_right _ _
      simp only [hgt, ↓reduceDIte]
      have hsub : PReal.sub (PReal.one.add (w.fwd (PReal.sub x PReal.one hx))) PReal.one hgt = w.fwd (PReal.sub x PReal.one hx) :=
        PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add hgt, PReal.add_comm])
      rw [hsub, w.bwd_fwd, PReal.add_comm, PReal.sub_add hx]
    · simp only [hx, ↓reduceDIte]
  fwd_bwd y := by
    by_cases hy : PReal.one.lt y
    · simp only [hy, ↓reduceDIte]
      have hgt : PReal.one.lt (PReal.one.add (w.bwd (PReal.sub y PReal.one hy))) := PReal.lt_add_right _ _
      simp only [hgt, ↓reduceDIte]
      have hsub : PReal.sub (PReal.one.add (w.bwd (PReal.sub y PReal.one hy))) PReal.one hgt = w.bwd (PReal.sub y PReal.one hy) :=
        PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add hgt, PReal.add_comm])
      rw [hsub, w.fwd_bwd, PReal.add_comm, PReal.sub_add hy]
    · simp only [hy, ↓reduceDIte]
  fwd_lt_iff x y := by
    by_cases hx : PReal.one.lt x <;> by_cases hy : PReal.one.lt y
    · simp only [hx, hy, ↓reduceDIte]
      rw [PReal.add_lt_add_left_iff, w.fwd_lt_iff]
      exact ⟨fun h => by have := PReal.add_lt_add_right (z := PReal.one) h; rwa [PReal.sub_add hx, PReal.sub_add hy] at this,
             PReal.sub_lt_sub_of_lt hx hy⟩
    · simp only [hx, hy, ↓reduceDIte]
      have hy1 : y.le PReal.one := PReal.not_lt_iff_le.mp hy
      exact ⟨fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans h (PReal.lt_of_le_of_lt hy1 (PReal.lt_add_right _ _)))),
             fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans h (PReal.lt_of_le_of_lt hy1 hx)))⟩
    · simp only [hx, hy, ↓reduceDIte]
      have hx1 : x.le PReal.one := PReal.not_lt_iff_le.mp hx
      exact ⟨fun _ => PReal.lt_of_le_of_lt hx1 hy, fun _ => PReal.lt_of_le_of_lt hx1 (PReal.lt_add_right _ _)⟩
    · simp only [hx, hy, ↓reduceDIte]

/-- Constructive IVT inverse: ANY strictly increasing continuous unbounded `f : PReal → PReal` is a `Homeo0`! -/
noncomputable def mkHomeo0_of_mono_cont
    (f : PReal → PReal)
    (hmono : ∀ {x y : PReal}, x.lt y → (f x).lt (f y))
    (hcont : ∀ (x0 lo hi : PReal), lo.lt (f x0) → (f x0).lt hi →
      ∃ a b : PReal, a.lt x0 ∧ x0.lt b ∧ ∀ x : PReal, a.lt x → x.lt b → lo.lt (f x) ∧ (f x).lt hi)
    (hlow : ∀ z : PReal, ∃ x : PReal, (f x).lt z)
    (hhigh : ∀ z : PReal, ∃ x : PReal, z.lt (f x)) : Homeo0 :=
  have hle_of_le : ∀ {x y : PReal}, x.le y → (f x).le (f y) := fun {x y} h => by
    rcases PReal.le_iff_lt_or_eq.mp h with hlt | rfl
    · exact PReal.lt_implies_le (hmono hlt)
    · exact PReal.le_refl _
  let g (z : PReal) : PReal :=
    PReal.sSup (fun x => (f x).lt z) (hlow z) (by
      obtain ⟨b, hb⟩ := hhigh z
      exact ⟨b, fun x hx => by
        rcases PReal.le_total x b with h | h
        · exact h
        · exact False.elim (PReal.lt_irrefl _ (PReal.lt_trans hx (PReal.lt_of_lt_of_le hb (hle_of_le h))))⟩)
  have hg_fwd : ∀ z, f (g z) = z := fun z => by
    rcases PReal.lt_trich (f (g z)) z with hlt | heq | hgt
    · exfalso
      obtain ⟨lo, hlo⟩ := PReal.exists_lt (f (g z))
      obtain ⟨a, b, hag, hgb, hball⟩ := hcont (g z) lo z hlo hlt
      obtain ⟨x, hgx, hxb⟩ := PReal.exists_between hgb
      have hfx : (f x).lt z := (hball x (PReal.lt_trans hag hgx) hxb).2
      exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgx (PReal.le_sSup hfx))
    · exact heq
    · exfalso
      obtain ⟨hi, hhi⟩ := PReal.exists_gt (f (g z))
      obtain ⟨a, b, hag, hgb, hball⟩ := hcont (g z) z hi hgt hhi
      obtain ⟨x, hfx, hax⟩ := PReal.lt_sSup_iff.mp hag
      have hxg : x.le (g z) := PReal.le_sSup hfx
      have hzx : z.lt (f x) := (hball x hax (PReal.lt_of_le_of_lt hxg hgb)).1
      exact PReal.lt_irrefl _ (PReal.lt_trans hfx hzx)
  { fwd := f
    bwd := g
    bwd_fwd := fun x => by
      have hfg := hg_fwd (f x)
      rcases PReal.lt_trich (g (f x)) x with hlt | heq | hgt
      · have h1 := hmono hlt; rw [hfg] at h1; exact False.elim (PReal.lt_irrefl _ h1)
      · exact heq
      · have h1 := hmono hgt; rw [hfg] at h1; exact False.elim (PReal.lt_irrefl _ h1)
    fwd_bwd := hg_fwd
    fwd_lt_iff := fun x y =>
      ⟨fun h => by
        rcases PReal.lt_trich x y with h1 | rfl | h2
        · exact h1
        · exact False.elim (PReal.lt_irrefl _ h)
        · exact False.elim (PReal.lt_irrefl _ (PReal.lt_trans h (hmono h2))),
       hmono⟩ }

structure HomeoFam where
  atR : UnitR → Homeo0
  contR : ∀ (r0 : UnitR) (x lo hi : PReal),
    lo.lt ((atR r0).fwd x) → ((atR r0).fwd x).lt hi →
    UnitR.Around r0 (fun r => lo.lt ((atR r).fwd x) ∧ ((atR r).fwd x).lt hi)

theorem HomeoFam.joint_cont_fwd (F : HomeoFam) (r0 : UnitR) (x0 lo hi : PReal)
    (hlo : lo.lt ((F.atR r0).fwd x0)) (hhi : ((F.atR r0).fwd x0).lt hi) :
    ∃ a b : PReal, a.lt x0 ∧ x0.lt b ∧
      UnitR.Around r0 (fun r => ∀ x, a.lt x → x.lt b → lo.lt ((F.atR r).fwd x) ∧ ((F.atR r).fwd x).lt hi) := by
  obtain ⟨a, b, hax, hxb, h0⟩ := (F.atR r0).continuous x0 lo hi hlo hhi
  obtain ⟨a', haa', ha'x⟩ := PReal.exists_between hax
  obtain ⟨b', hxb', hb'b⟩ := PReal.exists_between hxb
  have ha'_bounds := h0 a' haa' (PReal.lt_trans ha'x hxb)
  have hb'_bounds := h0 b' (PReal.lt_trans hax hxb') hb'b
  have hca := F.contR r0 a' lo hi ha'_bounds.1 ha'_bounds.2
  have hcb := F.contR r0 b' lo hi hb'_bounds.1 hb'_bounds.2
  refine ⟨a', b', ha'x, hxb', UnitR.around_mono (UnitR.around_and hca hcb) ?_⟩
  intro r ⟨⟨hlo_a, _⟩, ⟨_, hhi_b⟩⟩ x hax' hxb''
  exact ⟨PReal.lt_trans hlo_a (((F.atR r).fwd_lt_iff a' x).mpr hax'),
         PReal.lt_trans (((F.atR r).fwd_lt_iff x b').mpr hxb'') hhi_b⟩

def HomeoFam.inv (F : HomeoFam) : HomeoFam where
  atR r := (F.atR r).inv
  contR r0 y lo hi hlo hhi := by
    let x0 := (F.atR r0).bwd y
    obtain ⟨a, ha1, ha2⟩ := PReal.exists_between hlo
    obtain ⟨b, hb1, hb2⟩ := PReal.exists_between hhi
    have hfa : ((F.atR r0).fwd a).lt y := by
      have := ((F.atR r0).fwd_lt_iff a x0).mpr ha2; rwa [(F.atR r0).fwd_bwd] at this
    have hfb : y.lt ((F.atR r0).fwd b) := by
      have := ((F.atR r0).fwd_lt_iff x0 b).mpr hb1; rwa [(F.atR r0).fwd_bwd] at this
    obtain ⟨la, hla⟩ := PReal.exists_lt ((F.atR r0).fwd a)
    obtain ⟨hb', hhb'⟩ := PReal.exists_gt ((F.atR r0).fwd b)
    have hca := F.contR r0 a la y hla hfa
    have hcb := F.contR r0 b y hb' hfb hhb'
    exact UnitR.around_mono (UnitR.around_and hca hcb) fun r ⟨⟨_, hfar⟩, ⟨hfbr, _⟩⟩ => by
      have h1 : a.lt ((F.atR r).bwd y) := by
        have := ((F.atR r).bwd_lt_iff ((F.atR r).fwd a) y).mpr hfar; rwa [(F.atR r).bwd_fwd] at this
      have h2 : ((F.atR r).bwd y).lt b := by
        have := ((F.atR r).bwd_lt_iff y ((F.atR r).fwd b)).mpr hfbr; rwa [(F.atR r).bwd_fwd] at this
      exact ⟨PReal.lt_trans ha1 h1, PReal.lt_trans h2 hb2⟩

def HomeoFam.const (f : Homeo0) : HomeoFam where
  atR _ := f
  contR r0 _ _ _ hlo hhi :=
    let ⟨a, ha⟩ := PReal.exists_lt r0.val; let ⟨b, hb⟩ := PReal.exists_gt r0.val
    ⟨a, b, ha, hb, fun _ _ _ => ⟨hlo, hhi⟩⟩

def HomeoFam.idFam : HomeoFam := HomeoFam.const Homeo0.idH

def HomeoFam.comp (F G : HomeoFam) : HomeoFam where
  atR r := (F.atR r).comp (G.atR r)
  contR r0 x lo hi hlo hhi := by
    obtain ⟨a, b, ha, hb, hG⟩ := G.joint_cont_fwd r0 ((F.atR r0).fwd x) lo hi hlo hhi
    have hF := F.contR r0 x a b ha hb
    exact UnitR.around_mono (UnitR.around_and hF hG) fun r ⟨⟨h1, h2⟩, h3⟩ => h3 _ h1 h2

def CurveCont (p : UnitR → PReal) : Prop :=
  ∀ (r0 : UnitR) (lo hi : PReal), lo.lt (p r0) → (p r0).lt hi →
    UnitR.Around r0 (fun r => lo.lt (p r) ∧ (p r).lt hi)

theorem curveCont_const (c : PReal) : CurveCont (fun _ => c) := fun r0 _ _ hlo hhi =>
  let ⟨a, ha⟩ := PReal.exists_lt r0.val; let ⟨b, hb⟩ := PReal.exists_gt r0.val
  ⟨a, b, ha, hb, fun _ _ _ => ⟨hlo, hhi⟩⟩

theorem curveCont_apply (F : HomeoFam) {p : UnitR → PReal} (hp : CurveCont p) :
    CurveCont (fun r => (F.atR r).fwd (p r)) := fun r0 lo hi hlo hhi => by
  obtain ⟨a, b, ha, hb, hF⟩ := F.joint_cont_fwd r0 (p r0) lo hi hlo hhi
  exact UnitR.around_mono (UnitR.around_and (hp r0 a b ha hb) hF) fun r ⟨⟨h1, h2⟩, h3⟩ => h3 _ h1 h2

theorem curveCont_addOne {p : UnitR → PReal} (hp : CurveCont p) :
    CurveCont (fun r => PReal.one.add (p r)) := fun r0 lo hi hlo hhi => by
  have h1hi : PReal.one.lt hi := PReal.lt_trans (PReal.lt_add_right PReal.one (p r0)) hhi
  let hi' := PReal.sub hi PReal.one h1hi
  have hphi' : (p r0).lt hi' := by rw [PReal.lt_sub_iff, PReal.add_comm]; exact hhi
  rcases PReal.lt_trich PReal.one lo with h1lo | heq | hlo1
  · let lo' := PReal.sub lo PReal.one h1lo
    have hlo'p : lo'.lt (p r0) := by rw [PReal.sub_lt_iff, PReal.add_comm]; exact hlo
    exact UnitR.around_mono (hp r0 lo' hi' hlo'p hphi') fun r ⟨h1, h2⟩ =>
      ⟨by rw [PReal.sub_lt_iff, PReal.add_comm] at h1; exact h1,
       by rw [PReal.lt_sub_iff, PReal.add_comm] at h2; exact h2⟩
  · obtain ⟨lo', hlo'⟩ := PReal.exists_lt (p r0)
    exact UnitR.around_mono (hp r0 lo' hi' hlo' hphi') fun r ⟨_, h2⟩ =>
      ⟨heq ▸ PReal.lt_add_right PReal.one (p r),
       by rw [PReal.lt_sub_iff, PReal.add_comm] at h2; exact h2⟩
  · obtain ⟨lo', hlo'⟩ := PReal.exists_lt (p r0)
    exact UnitR.around_mono (hp r0 lo' hi' hlo' hphi') fun r ⟨_, h2⟩ =>
      ⟨PReal.lt_trans hlo1 (PReal.lt_add_right PReal.one (p r)),
       by rw [PReal.lt_sub_iff, PReal.add_comm] at h2; exact h2⟩

theorem curveCont_mul {p q : UnitR → PReal} (hp : CurveCont p) (hq : CurveCont q) :
    CurveCont (fun r => (p r).mul (q r)) := fun r0 lo hi hlo hhi => by
  have hlo' : (lo.mul (q r0).inv).lt (p r0) := by rw [PReal.mul_inv_lt_iff]; exact hlo
  obtain ⟨a1, ha1_1, ha1_2⟩ := PReal.exists_between hlo'
  have hb1_lo : (lo.mul a1.inv).lt (q r0) := by
    rw [PReal.mul_inv_lt_iff, PReal.mul_comm (q r0) a1]; rw [PReal.mul_inv_lt_iff] at ha1_1; exact ha1_1
  obtain ⟨b1, hb1_1, hb1_2⟩ := PReal.exists_between hb1_lo
  have hhi' : (p r0).lt (hi.mul (q r0).inv) := by rw [PReal.lt_mul_inv_iff]; exact hhi
  obtain ⟨a2, ha2_1, ha2_2⟩ := PReal.exists_between hhi'
  have hb2_hi : (q r0).lt (hi.mul a2.inv) := by
    rw [PReal.lt_mul_inv_iff, PReal.mul_comm (q r0) a2]; rw [PReal.lt_mul_inv_iff] at ha2_2; exact ha2_2
  obtain ⟨b2, hb2_1, hb2_2⟩ := PReal.exists_between hb2_hi
  exact UnitR.around_mono (UnitR.around_and (hp r0 a1 a2 ha1_2 ha2_1) (hq r0 b1 b2 hb1_2 hb2_1)) fun r ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩ => by
    constructor
    · rw [PReal.mul_inv_lt_iff, PReal.mul_comm b1 a1] at hb1_1
      exact PReal.lt_trans hb1_1 (PReal.lt_trans (PReal.mul_lt_mul_right hp1) (PReal.mul_lt_mul_left hq1))
    · rw [PReal.lt_mul_inv_iff, PReal.mul_comm b2 a2] at hb2_2
      exact PReal.lt_trans (PReal.lt_trans (PReal.mul_lt_mul_right hp2) (PReal.mul_lt_mul_left hq2)) hb2_2

theorem curveCont_strict_around {p q : UnitR → PReal} (hp : CurveCont p) (hq : CurveCont q)
    (r0 : UnitR) (hlt : (p r0).lt (q r0)) :
    UnitR.Around r0 (fun r => (p r).lt (q r)) := by
  obtain ⟨m, hm1, hm2⟩ := PReal.exists_between hlt
  obtain ⟨lo, hlo⟩ := PReal.exists_lt (p r0); obtain ⟨hi, hhi⟩ := PReal.exists_gt (q r0)
  exact UnitR.around_mono (UnitR.around_and (hp r0 lo m hlo hm1) (hq r0 m hi hm2 hhi))
    fun _ ⟨⟨_, hp_m⟩, ⟨hm_q, _⟩⟩ => PReal.lt_trans hp_m hm_q

noncomputable def homotopyBridgeInvAt (N0 N1 : Homeo0) (W : HomeoFam) (r : UnitR) (y : PReal) : PReal :=
  if PReal.one.lt y then
    PReal.one.add ((W.atR r).bwd y)
  else
    let scale := PReal.one.add ((W.atR r).bwd PReal.one)
    let d0 := (N0.fwd y).mul (N0.fwd PReal.one).inv
    let d1 := (N1.fwd y).mul (N1.fwd PReal.one).inv
    scale.mul (UnitR.mix r d0 d1)

theorem homotopyBridgeInvAt_one (N0 N1 : Homeo0) (W : HomeoFam) (r : UnitR) :
    homotopyBridgeInvAt N0 N1 W r PReal.one = PReal.one.add ((W.atR r).bwd PReal.one) := by
  unfold homotopyBridgeInvAt; rw [if_neg (PReal.lt_irrefl _)]
  simp only [PReal.mul_inv, UnitR.mix_self, PReal.mul_one]

theorem homotopyBridgeInvAt_high (N0 N1 : Homeo0) (W : HomeoFam) (r : UnitR) {y : PReal} (hy : PReal.one.le y) :
    homotopyBridgeInvAt N0 N1 W r y = PReal.one.add ((W.atR r).bwd y) := by
  rcases PReal.le_iff_lt_or_eq.mp hy with hlt | rfl
  · unfold homotopyBridgeInvAt; rw [if_pos hlt]
  · exact homotopyBridgeInvAt_one N0 N1 W r

theorem homotopyBridgeInvAt_mono (N0 N1 : Homeo0) (W : HomeoFam) (r : UnitR) {x y : PReal} (hxy : x.lt y) :
    (homotopyBridgeInvAt N0 N1 W r x).lt (homotopyBridgeInvAt N0 N1 W r y) := by
  by_cases hx : PReal.one.lt x
  · have hy : PReal.one.lt y := PReal.lt_trans hx hxy
    unfold homotopyBridgeInvAt; rw [if_pos hx, if_pos hy]
    exact PReal.add_lt_add_left (((W.atR r).bwd_lt_iff x y).mpr hxy)
  · by_cases hy : PReal.one.lt y
    · have hle1 : x.le PReal.one := PReal.not_lt_iff_le.mp hx
      have hx_le : (homotopyBridgeInvAt N0 N1 W r x).le (homotopyBridgeInvAt N0 N1 W r PReal.one) := by
        rcases PReal.le_iff_lt_or_eq.mp hle1 with hx1 | rfl
        · unfold homotopyBridgeInvAt; rw [if_neg hx, if_neg (PReal.lt_irrefl _)]
          have h0 := PReal.mul_lt_mul_right (z := (N0.fwd PReal.one).inv) ((N0.fwd_lt_iff x PReal.one).mpr hx1)
          have h1 := PReal.mul_lt_mul_right (z := (N1.fwd PReal.one).inv) ((N1.fwd_lt_iff x PReal.one).mpr hx1)
          exact PReal.lt_implies_le (PReal.mul_lt_mul_left (UnitR.mix_lt_mix r h0 h1))
        · exact PReal.le_refl _
      rw [homotopyBridgeInvAt_one] at hx_le; unfold homotopyBridgeInvAt; rw [if_pos hy]
      exact PReal.lt_of_le_of_lt hx_le (PReal.add_lt_add_left (((W.atR r).bwd_lt_iff PReal.one y).mpr hy))
    · unfold homotopyBridgeInvAt; rw [if_neg hx, if_neg hy]
      have h0 := PReal.mul_lt_mul_right (z := (N0.fwd PReal.one).inv) ((N0.fwd_lt_iff x y).mpr hxy)
      have h1 := PReal.mul_lt_mul_right (z := (N1.fwd PReal.one).inv) ((N1.fwd_lt_iff x y).mpr hxy)
      exact PReal.mul_lt_mul_left (UnitR.mix_lt_mix r h0 h1)

theorem homotopyBridgeInvAt_contY (N0 N1 : Homeo0) (W : HomeoFam) (r : UnitR) (y0 lo hi : PReal)
    (hlo : lo.lt (homotopyBridgeInvAt N0 N1 W r y0)) (hhi : (homotopyBridgeInvAt N0 N1 W r y0).lt hi) :
    ∃ a b : PReal, a.lt y0 ∧ y0.lt b ∧
      ∀ y, a.lt y → y.lt b → lo.lt (homotopyBridgeInvAt N0 N1 W r y) ∧ (homotopyBridgeInvAt N0 N1 W r y).lt hi := by
  let S := PReal.one.add ((W.atR r).bwd PReal.one)
  have hmix_scale : ∀ (t u v : PReal), UnitR.mix r (t.mul u) (t.mul v) = t.mul (UnitR.mix r u v) := fun t u v => by
    unfold UnitR.mix; split; rfl; split; rfl; dsimp only
    rw [PReal.mul_add, ← PReal.mul_assoc, ← PReal.mul_assoc, PReal.mul_comm _ t, PReal.mul_comm _ t, PReal.mul_assoc, PReal.mul_assoc]
  have hmix_mono : ∀ {u1 u2 v1 v2}, u1.le u2 → v1.le v2 → (UnitR.mix r u1 v1).le (UnitR.mix r u2 v2) := by
    intro u1 u2 v1 v2 hu hv; unfold UnitR.mix; split; exact hu; split; exact hv
    exact PReal.add_le_add (PReal.mul_le_mul (PReal.le_refl _) hu) (PReal.mul_le_mul (PReal.le_refl _) hv)
  have hlow_below : ∀ (y0' lo' : PReal), y0'.le PReal.one → lo'.lt (homotopyBridgeInvAt N0 N1 W r y0') →
      ∃ a, a.lt y0' ∧ lo'.lt (homotopyBridgeInvAt N0 N1 W r a) := by
    intro y0' lo' hy0' hlo'
    have hnot1 : ¬ PReal.one.lt y0' := fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h hy0')
    unfold homotopyBridgeInvAt at hlo'; rw [if_neg hnot1] at hlo'
    let M := UnitR.mix r ((N0.fwd y0').mul (N0.fwd PReal.one).inv) ((N1.fwd y0').mul (N1.fwd PReal.one).inv)
    have ht_lt : (lo'.mul (S.mul M).inv).lt PReal.one := by rw [PReal.mul_inv_lt_iff, PReal.one_mul]; exact hlo'
    obtain ⟨t, ht1, ht2⟩ := PReal.exists_between ht_lt
    have ha0 : (t.mul (N0.fwd y0')).lt (N0.fwd y0') := by have := PReal.mul_lt_mul_right (z := N0.fwd y0') ht2; rwa [PReal.one_mul] at this
    have ha1 : (t.mul (N1.fwd y0')).lt (N1.fwd y0') := by have := PReal.mul_lt_mul_right (z := N1.fwd y0') ht2; rwa [PReal.one_mul] at this
    let a0 := N0.bwd (t.mul (N0.fwd y0')); let a1 := N1.bwd (t.mul (N1.fwd y0'))
    have ha0_lt : a0.lt y0' := by have := (N0.bwd_lt_iff _ _).mpr ha0; rwa [N0.bwd_fwd] at this
    have ha1_lt : a1.lt y0' := by have := (N1.bwd_lt_iff _ _).mpr ha1; rwa [N1.bwd_fwd] at this
    let a := a0.max a1
    have ha_lt : a.lt y0' := PReal.max_lt ha0_lt ha1_lt
    refine ⟨a, ha_lt, ?_⟩
    unfold homotopyBridgeInvAt; rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_trans h (PReal.lt_of_lt_of_le ha_lt hy0')))]
    have hN0a : (t.mul ((N0.fwd y0').mul (N0.fwd PReal.one).inv)).le ((N0.fwd a).mul (N0.fwd PReal.one).inv) := by
      have hle := (N0.fwd_le_iff a0 a).mpr (PReal.left_le_max _ _); rw [N0.fwd_bwd] at hle
      rw [← PReal.mul_assoc]; exact PReal.mul_le_mul hle (PReal.le_refl _)
    have hN1a : (t.mul ((N1.fwd y0').mul (N1.fwd PReal.one).inv)).le ((N1.fwd a).mul (N1.fwd PReal.one).inv) := by
      have hle := (N1.fwd_le_iff a1 a).mpr (PReal.right_le_max _ _); rw [N1.fwd_bwd] at hle
      rw [← PReal.mul_assoc]; exact PReal.mul_le_mul hle (PReal.le_refl _)
    have h1 : (t.mul (S.mul M)).le (S.mul (UnitR.mix r ((N0.fwd a).mul (N0.fwd PReal.one).inv) ((N1.fwd a).mul (N1.fwd PReal.one).inv))) := by
      have heq : t.mul (S.mul M) = S.mul (t.mul M) := by rw [← PReal.mul_assoc, PReal.mul_comm t S, PReal.mul_assoc]
      rw [heq, ← hmix_scale]; exact PReal.mul_le_mul (PReal.le_refl S) (hmix_mono hN0a hN1a)
    rw [PReal.mul_inv_lt_iff] at ht1
    exact PReal.lt_of_lt_of_le ht1 h1
  have hlow_above : ∀ (y0' hi' : PReal), y0'.lt PReal.one → (homotopyBridgeInvAt N0 N1 W r y0').lt hi' →
      ∃ b, y0'.lt b ∧ (homotopyBridgeInvAt N0 N1 W r b).lt hi' := by
    intro y0' hi' hy0' hhi'
    have hnot1 : ¬ PReal.one.lt y0' := fun h => PReal.lt_irrefl _ (PReal.lt_trans h hy0')
    unfold homotopyBridgeInvAt at hhi'; rw [if_neg hnot1] at hhi'
    let M := UnitR.mix r ((N0.fwd y0').mul (N0.fwd PReal.one).inv) ((N1.fwd y0').mul (N1.fwd PReal.one).inv)
    have ht_gt : PReal.one.lt (hi'.mul (S.mul M).inv) := by rw [PReal.lt_mul_inv_iff, PReal.one_mul]; exact hhi'
    obtain ⟨t, ht1, ht2⟩ := PReal.exists_between ht_gt
    have hb0 : (N0.fwd y0').lt (t.mul (N0.fwd y0')) := by have := PReal.mul_lt_mul_right (z := N0.fwd y0') ht1; rwa [PReal.one_mul] at this
    have hb1 : (N1.fwd y0').lt (t.mul (N1.fwd y0')) := by have := PReal.mul_lt_mul_right (z := N1.fwd y0') ht1; rwa [PReal.one_mul] at this
    let b0 := N0.bwd (t.mul (N0.fwd y0')); let b1 := N1.bwd (t.mul (N1.fwd y0'))
    have hb0_gt : y0'.lt b0 := by have := (N0.bwd_lt_iff _ _).mpr hb0; rwa [N0.bwd_fwd] at this
    have hb1_gt : y0'.lt b1 := by have := (N1.bwd_lt_iff _ _).mpr hb1; rwa [N1.bwd_fwd] at this
    let b := (b0.min b1).min PReal.one
    have hb_gt : y0'.lt b := PReal.lt_min (PReal.lt_min hb0_gt hb1_gt) hy0'
    refine ⟨b, hb_gt, ?_⟩
    unfold homotopyBridgeInvAt; rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h (PReal.min_le_right _ _)))]
    have hN0b : ((N0.fwd b).mul (N0.fwd PReal.one).inv).le (t.mul ((N0.fwd y0').mul (N0.fwd PReal.one).inv)) := by
      have hle := (N0.fwd_le_iff b b0).mpr (PReal.le_trans (PReal.min_le_left _ _) (PReal.min_le_left _ _))
      rw [N0.fwd_bwd] at hle; rw [← PReal.mul_assoc]; exact PReal.mul_le_mul hle (PReal.le_refl _)
    have hN1b : ((N1.fwd b).mul (N1.fwd PReal.one).inv).le (t.mul ((N1.fwd y0').mul (N1.fwd PReal.one).inv)) := by
      have hle := (N1.fwd_le_iff b b1).mpr (PReal.le_trans (PReal.min_le_left _ _) (PReal.min_le_right _ _))
      rw [N1.fwd_bwd] at hle; rw [← PReal.mul_assoc]; exact PReal.mul_le_mul hle (PReal.le_refl _)
    have h1 : (S.mul (UnitR.mix r ((N0.fwd b).mul (N0.fwd PReal.one).inv) ((N1.fwd b).mul (N1.fwd PReal.one).inv))).le (t.mul (S.mul M)) := by
      have heq : t.mul (S.mul M) = S.mul (t.mul M) := by ac_rfl
      rw [heq, ← hmix_scale t]; exact PReal.mul_le_mul (PReal.le_refl S) (hmix_mono hN0b hN1b)
    rw [PReal.lt_mul_inv_iff] at ht2
    exact PReal.lt_of_le_of_lt h1 ht2
  have hhigh_above : ∀ (y0' hi' : PReal), PReal.one.le y0' → (homotopyBridgeInvAt N0 N1 W r y0').lt hi' →
      ∃ b, y0'.lt b ∧ (homotopyBridgeInvAt N0 N1 W r b).lt hi' := by
    intro y0' hi' hy0' hhi'
    rw [homotopyBridgeInvAt_high N0 N1 W r hy0'] at hhi'
    have h1hi : PReal.one.lt hi' := PReal.lt_trans (PReal.lt_add_right PReal.one _) hhi'
    let hi_sub := PReal.sub hi' PReal.one h1hi
    have hw_lt : ((W.atR r).bwd y0').lt hi_sub := by rw [PReal.lt_sub_iff, PReal.add_comm]; exact hhi'
    let b_hi := (W.atR r).fwd hi_sub
    have hy0_b : y0'.lt b_hi := by have := ((W.atR r).fwd_lt_iff _ _).mpr hw_lt; rwa [(W.atR r).fwd_bwd] at this
    obtain ⟨b, hb1, hb2⟩ := PReal.exists_between hy0_b
    refine ⟨b, hb1, ?_⟩
    rw [homotopyBridgeInvAt_high N0 N1 W r (PReal.le_trans hy0' (PReal.lt_implies_le hb1))]
    have hbw : ((W.atR r).bwd b).lt hi_sub := by have := ((W.atR r).bwd_lt_iff _ _).mpr hb2; rwa [(W.atR r).bwd_fwd] at this
    rw [PReal.lt_sub_iff, PReal.add_comm] at hbw; exact hbw
  have hhigh_below : ∀ (y0' lo' : PReal), PReal.one.lt y0' → lo'.lt (homotopyBridgeInvAt N0 N1 W r y0') →
      ∃ a, a.lt y0' ∧ lo'.lt (homotopyBridgeInvAt N0 N1 W r a) := by
    intro y0' lo' hy0' hlo'
    rw [homotopyBridgeInvAt_high N0 N1 W r (PReal.lt_implies_le hy0')] at hlo'
    rcases PReal.lt_trich PReal.one lo' with h1lo | heq | hlo1
    · let lo_sub := PReal.sub lo' PReal.one h1lo
      have hlt_w : lo_sub.lt ((W.atR r).bwd y0') := by rw [PReal.sub_lt_iff, PReal.add_comm]; exact hlo'
      let a_lo := ((W.atR r).fwd lo_sub).max PReal.one
      have ha_lt : a_lo.lt y0' := PReal.max_lt (by have := ((W.atR r).fwd_lt_iff _ _).mpr hlt_w; rwa [(W.atR r).fwd_bwd] at this) hy0'
      obtain ⟨a, ha1, ha2⟩ := PReal.exists_between ha_lt
      refine ⟨a, ha2, ?_⟩
      rw [homotopyBridgeInvAt_high N0 N1 W r (PReal.le_trans (PReal.right_le_max _ _) (PReal.lt_implies_le ha1))]
      have hwa : lo_sub.lt ((W.atR r).bwd a) := by
        have := ((W.atR r).bwd_lt_iff _ _).mpr (PReal.lt_of_le_of_lt (PReal.left_le_max _ _) ha1); rwa [(W.atR r).bwd_fwd] at this
      rw [PReal.sub_lt_iff, PReal.add_comm] at hwa; exact hwa
    · obtain ⟨a, ha1, ha2⟩ := PReal.exists_between hy0'
      exact ⟨a, ha2, by rw [homotopyBridgeInvAt_high N0 N1 W r (PReal.lt_implies_le ha1), ← heq]; exact PReal.lt_add_right _ _⟩
    · obtain ⟨a, ha1, ha2⟩ := PReal.exists_between hy0'
      exact ⟨a, ha2, by rw [homotopyBridgeInvAt_high N0 N1 W r (PReal.lt_implies_le ha1)]; exact PReal.lt_trans hlo1 (PReal.lt_add_right _ _)⟩
  rcases PReal.lt_trich y0 PReal.one with hy1 | rfl | h1y
  · obtain ⟨a, ha, hloa⟩ := hlow_below y0 lo (PReal.lt_implies_le hy1) hlo
    obtain ⟨b, hb, hhib⟩ := hlow_above y0 hi hy1 hhi
    exact ⟨a, b, ha, hb, fun y hay hyb =>
      ⟨PReal.lt_trans hloa (homotopyBridgeInvAt_mono N0 N1 W r hay),
       PReal.lt_trans (homotopyBridgeInvAt_mono N0 N1 W r hyb) hhib⟩⟩
  · obtain ⟨a, ha, hloa⟩ := hlow_below PReal.one lo (PReal.le_refl _) hlo
    obtain ⟨b, hb, hhib⟩ := hhigh_above PReal.one hi (PReal.le_refl _) hhi
    exact ⟨a, b, ha, hb, fun y hay hyb =>
      ⟨PReal.lt_trans hloa (homotopyBridgeInvAt_mono N0 N1 W r hay),
       PReal.lt_trans (homotopyBridgeInvAt_mono N0 N1 W r hyb) hhib⟩⟩
  · obtain ⟨a, ha, hloa⟩ := hhigh_below y0 lo h1y hlo
    obtain ⟨b, hb, hhib⟩ := hhigh_above y0 hi (PReal.lt_implies_le h1y) hhi
    exact ⟨a, b, ha, hb, fun y hay hyb =>
      ⟨PReal.lt_trans hloa (homotopyBridgeInvAt_mono N0 N1 W r hay),
       PReal.lt_trans (homotopyBridgeInvAt_mono N0 N1 W r hyb) hhib⟩⟩

noncomputable def homotopyBridgeInvFam (N0 N1 : Homeo0) (W : HomeoFam) : HomeoFam where
  atR r := mkHomeo0_of_mono_cont (homotopyBridgeInvAt N0 N1 W r)
    (fun h => homotopyBridgeInvAt_mono N0 N1 W r h)
    (homotopyBridgeInvAt_contY N0 N1 W r)
    (fun z => by
      let scale := PReal.one.add ((W.atR r).bwd PReal.one)
      let t := (z.mul scale.inv).min PReal.one
      obtain ⟨t', ht'⟩ := PReal.exists_lt t
      have ht'1 : t'.lt PReal.one := PReal.lt_of_lt_of_le ht' (PReal.min_le_right _ _)
      have ht'z : (scale.mul t').lt z := by
        have h1 := PReal.lt_of_lt_of_le ht' (PReal.min_le_left _ _)
        rw [PReal.lt_mul_inv_iff, PReal.mul_comm] at h1; exact h1
      let y0 := N0.bwd (t'.mul (N0.fwd PReal.one)); let y1 := N1.bwd (t'.mul (N1.fwd PReal.one))
      have hy0_lt : y0.lt PReal.one := by
        have hm := PReal.mul_lt_mul_right (z := N0.fwd PReal.one) ht'1; rw [PReal.one_mul] at hm
        have := (N0.bwd_lt_iff _ _).mpr hm; rwa [N0.bwd_fwd] at this
      have hy1_lt : y1.lt PReal.one := by
        have hm := PReal.mul_lt_mul_right (z := N1.fwd PReal.one) ht'1; rw [PReal.one_mul] at hm
        have := (N1.bwd_lt_iff _ _).mpr hm; rwa [N1.bwd_fwd] at this
      let y := y0.min y1
      have hy_lt : y.lt PReal.one := PReal.lt_of_le_of_lt (PReal.min_le_left _ _) hy0_lt
      refine ⟨y, ?_⟩
      unfold homotopyBridgeInvAt; rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_trans h hy_lt))]
      have h0 : ((N0.fwd y).mul (N0.fwd PReal.one).inv).le t' := by
        have hle := (N0.fwd_le_iff y y0).mpr (PReal.min_le_left _ _); rw [N0.fwd_bwd] at hle
        have hm := PReal.mul_le_mul hle (PReal.le_refl (N0.fwd PReal.one).inv)
        rwa [PReal.mul_inv_cancel_right] at hm
      have h1 : ((N1.fwd y).mul (N1.fwd PReal.one).inv).le t' := by
        have hle := (N1.fwd_le_iff y y1).mpr (PReal.min_le_right _ _); rw [N1.fwd_bwd] at hle
        have hm := PReal.mul_le_mul hle (PReal.le_refl (N1.fwd PReal.one).inv)
        rwa [PReal.mul_inv_cancel_right] at hm
      have hmix_le := (UnitR.mix_between r ((N0.fwd y).mul (N0.fwd PReal.one).inv) ((N1.fwd y).mul (N1.fwd PReal.one).inv)).2
      have hmax_le : (((N0.fwd y).mul (N0.fwd PReal.one).inv).max ((N1.fwd y).mul (N1.fwd PReal.one).inv)).le t' :=
        fun q hq => hq.elim (h0 q) (h1 q)
      exact PReal.lt_of_le_of_lt (PReal.mul_le_mul (PReal.le_refl scale) (PReal.le_trans hmix_le hmax_le)) ht'z)
    (fun z => by
      let y := PReal.two.max ((W.atR r).fwd z)
      have h1y : PReal.one.lt y := PReal.lt_of_lt_of_le (by rw [← PReal.one_add_one]; exact PReal.lt_add_right _ _) (PReal.left_le_max _ _)
      refine ⟨y, ?_⟩
      unfold homotopyBridgeInvAt; rw [if_pos h1y]
      have hz_le : z.le ((W.atR r).bwd y) := by
        have := ((W.atR r).bwd_le_iff ((W.atR r).fwd z) y).mpr (PReal.right_le_max _ _); rwa [(W.atR r).bwd_fwd] at this
      exact PReal.lt_of_le_of_lt hz_le (by rw [PReal.add_comm]; exact PReal.lt_add_right _ _))
  contR r0 y lo hi hlo hhi := by
    dsimp only [mkHomeo0_of_mono_cont] at hlo hhi ⊢
    by_cases hy : PReal.one.lt y
    · simp only [homotopyBridgeInvAt, hy, ↓reduceIte] at hlo hhi ⊢
      exact curveCont_addOne (fun r' l' h' hl' hh' => W.inv.contR r' y l' h' hl' hh') r0 lo hi hlo hhi
    · simp only [homotopyBridgeInvAt, hy, ↓reduceIte] at hlo hhi ⊢
      have hc1 : CurveCont (fun r => PReal.one.add ((W.atR r).bwd PReal.one)) :=
        curveCont_addOne (fun r' l' h' hl' hh' => W.inv.contR r' PReal.one l' h' hl' hh')
      have hc2 : CurveCont (fun r => UnitR.mix r ((N0.fwd y).mul (N0.fwd PReal.one).inv) ((N1.fwd y).mul (N1.fwd PReal.one).inv)) :=
        fun r' l' h' hl' hh' => UnitR.mix_continuous r' _ _ l' h' hl' hh'
      exact curveCont_mul hc1 hc2 r0 lo hi hlo hhi

noncomputable def homotopyBridgeFam (N0 N1 : Homeo0) (W : HomeoFam) : HomeoFam :=
  (homotopyBridgeInvFam N0 N1 W).inv

theorem homotopyBridgeFam_spec (N0 N1 : Homeo0) (W : HomeoFam) :
    (∀ (r : UnitR) (y : PReal), PReal.one.le y →
      ((homotopyBridgeFam N0 N1 W).atR r).bwd y = PReal.one.add ((W.atR r).bwd y)) ∧
    ((∀ y, PReal.one.le y → N0.fwd y = PReal.one.add ((W.atR UnitR.zero).bwd y)) →
      ∀ y, ((homotopyBridgeFam N0 N1 W).atR UnitR.zero).bwd y = N0.fwd y) ∧
    ((∀ y, PReal.one.le y → N1.fwd y = PReal.one.add ((W.atR UnitR.one).bwd y)) →
      ∀ y, ((homotopyBridgeFam N0 N1 W).atR UnitR.one).bwd y = N1.fwd y) := by
  refine ⟨fun r y hy => homotopyBridgeInvAt_high N0 N1 W r hy, ?_, ?_⟩
  · intro hN0 y
    change homotopyBridgeInvAt N0 N1 W UnitR.zero y = N0.fwd y
    by_cases hy : PReal.one.lt y
    · unfold homotopyBridgeInvAt; rw [if_pos hy, hN0 y (PReal.lt_implies_le hy)]
    · unfold homotopyBridgeInvAt; rw [if_neg hy]; dsimp only
      rw [UnitR.mix_zero, ← hN0 PReal.one (PReal.le_refl _), PReal.mul_comm (N0.fwd PReal.one), PReal.inv_mul_cancel_right]
  · intro hN1 y
    change homotopyBridgeInvAt N0 N1 W UnitR.one y = N1.fwd y
    by_cases hy : PReal.one.lt y
    · unfold homotopyBridgeInvAt; rw [if_pos hy, hN1 y (PReal.lt_implies_le hy)]
    · unfold homotopyBridgeInvAt; rw [if_neg hy]; dsimp only
      rw [UnitR.mix_one, ← hN1 PReal.one (PReal.le_refl _), PReal.mul_comm (N1.fwd PReal.one), PReal.inv_mul_cancel_right]


/-! ============================================================================
    SECTION 3: Concrete `ValidStack` (`PrefixAlt/Rank.md` & `max_ts + 1`)
               Exact Real Embedding into `(PReal, Homeo0)` & Real High-Ray Proofs
    ============================================================================ -/

/-- Positive rational `1 / 2^n`. -/
def pow2Pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

def cQPos (n : Nat) : QPos := ⟨1, 2 ^ n, Nat.zero_lt_one, pow2Pos n⟩
def cSeq (n : Nat) : PReal := PReal.ofQPos (cQPos n)

theorem cSeq_zero : cSeq 0 = PReal.one := by
  apply PReal.ext; intro r; rfl

theorem cSeq_succ_lt (n : Nat) : (cSeq (n + 1)).lt (cSeq n) := by
  refine ⟨cQPos (n + 1), ?_, QPos.lt_irrefl _⟩
  unfold cSeq PReal.ofQPos QPos.lt cQPos; dsimp only
  rw [Nat.pow_succ]; have := pow2Pos n; omega

theorem cSeq_anti_lt {n m : Nat} (h : n < m) : (cSeq m).lt (cSeq n) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hnk : n = k
    · subst hnk; exact cSeq_succ_lt n
    · exact PReal.lt_trans (cSeq_succ_lt k) (ih (by omega))

theorem cSeq_anti_le {n m : Nat} (h : n ≤ m) : (cSeq m).le (cSeq n) := by
  rcases Nat.lt_or_eq_of_le h with hlt | rfl
  · exact PReal.lt_implies_le (cSeq_anti_lt hlt)
  · exact PReal.le_refl _

theorem cSeq_add_self (n : Nat) : (cSeq (n + 1)).add (cSeq (n + 1)) = cSeq n := by
  unfold cSeq; rw [PReal.ofQPos_add]; apply PReal.ext; intro r
  unfold PReal.ofQPos QPos.lt QPos.add cQPos; dsimp only
  rw [Nat.pow_succ]
  have hp := pow2Pos n
  have h1 : (1 * 2 ^ n + 1 * 2 ^ n) = 2 * 2 ^ n := by omega
  have h2 : r.num * (2 ^ n * 2 * (2 ^ n * 2)) = (r.num * (2 ^ n * 2)) * (2 ^ n * 2) := by ac_rfl
  have h3 : (1 * (2 ^ n * 2) + 1 * (2 ^ n * 2)) * r.den = (r.den * 2) * (2 ^ n * 2) := by
    have : 1 * (2 ^ n * 2) + 1 * (2 ^ n * 2) = 2 * (2 ^ n * 2) := by omega
    rw [this]; ac_rfl
  have h4 : r.num * (2 ^ n) * (2 * (2 ^ n * 2)) = r.num * (2 ^ n * 2) * (2 ^ n * 2) := by ac_rfl
  have h5 : 1 * r.den * (2 * (2 ^ n * 2)) = (r.den * 2) * (2 ^ n * 2) := by ac_rfl
  constructor
  · intro hlt
    have hlt' : r.num * (2 ^ n) * (2 * (2 ^ n * 2)) < 1 * r.den * (2 * (2 ^ n * 2)) := by
      rw [h4, h5]; rwa [h2, h3] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt'
  · intro hlt
    rw [h2, h3, ← h4, ← h5]
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega)

theorem preal_one_lt_two : PReal.one.lt PReal.two := by
  rw [← PReal.one_add_one]; exact PReal.lt_add_right PReal.one PReal.one

/-- Exact `Pure-F+` generator `X`: `t/2` on `(0, 2]`, `t - 1` on `[2, ∞)`. -/
noncomputable def pureX : Homeo0 where
  fwd t := if h : PReal.two.lt t then PReal.sub t PReal.one (PReal.lt_trans preal_one_lt_two h) else PReal.half.mul t
  bwd y := if PReal.one.lt y then PReal.one.add y else PReal.two.mul y
  bwd_fwd t := by
    by_cases h : PReal.two.lt t
    · simp only [h, ↓reduceDIte]
      have hgt : PReal.one.lt (PReal.sub t PReal.one (PReal.lt_trans preal_one_lt_two h)) := by
        rw [PReal.lt_sub_iff, PReal.one_add_one]; exact h
      rw [if_pos hgt, PReal.add_comm, PReal.sub_add]
    · simp only [h, ↓reduceDIte]
      have hle : t.le PReal.two := PReal.not_lt_iff_le.mp h
      have hnot : ¬ PReal.one.lt (PReal.half.mul t) := by
        intro h1
        have hm := PReal.mul_le_mul (PReal.le_refl PReal.half) hle
        rw [PReal.mul_comm PReal.half PReal.two, PReal.two_mul_half] at hm
        exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h1 hm)
      rw [if_neg hnot, ← PReal.mul_assoc, PReal.two_mul_half, PReal.one_mul]
  fwd_bwd y := by
    by_cases h : PReal.one.lt y
    · rw [if_pos h]
      have h2 : PReal.two.lt (PReal.one.add y) := by
        rw [← PReal.one_add_one]; exact PReal.add_lt_add_left h
      simp only [h2, ↓reduceDIte]
      exact PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm])
    · rw [if_neg h]
      have hle : y.le PReal.one := PReal.not_lt_iff_le.mp h
      have hnot : ¬ PReal.two.lt (PReal.two.mul y) := by
        intro h2
        have hm := PReal.mul_le_mul (PReal.le_refl PReal.two) hle
        rw [PReal.mul_one] at hm
        exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h2 hm)
      simp only [hnot, ↓reduceDIte]
      rw [← PReal.mul_assoc, PReal.mul_comm PReal.half PReal.two, PReal.two_mul_half, PReal.one_mul]
  fwd_lt_iff x y := by
    by_cases hx : PReal.two.lt x <;> by_cases hy : PReal.two.lt y
    · simp only [hx, hy, ↓reduceDIte]
      exact ⟨fun h => by have := PReal.add_lt_add_right (z := PReal.one) h; rwa [PReal.sub_add, PReal.sub_add] at this,
             PReal.sub_lt_sub_of_lt _ _⟩
    · simp only [hx, hy, ↓reduceDIte]
      have hy2 : y.le PReal.two := PReal.not_lt_iff_le.mp hy
      have hhy1 : (PReal.half.mul y).le PReal.one := by
        have := PReal.mul_le_mul (PReal.le_refl PReal.half) hy2
        rwa [PReal.mul_comm PReal.half PReal.two, PReal.two_mul_half] at this
      have h1x : PReal.one.lt (PReal.sub x PReal.one (PReal.lt_trans preal_one_lt_two hx)) := by
        rw [PReal.lt_sub_iff, PReal.one_add_one]; exact hx
      exact ⟨fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans h1x (PReal.lt_of_lt_of_le h hhy1))),
             fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans hx (PReal.lt_of_lt_of_le h hy2)))⟩
    · simp only [hx, hy, ↓reduceDIte]
      have hx2 : x.le PReal.two := PReal.not_lt_iff_le.mp hx
      have hhx1 : (PReal.half.mul x).le PReal.one := by
        have := PReal.mul_le_mul (PReal.le_refl PReal.half) hx2
        rwa [PReal.mul_comm PReal.half PReal.two, PReal.two_mul_half] at this
      have h1y : PReal.one.lt (PReal.sub y PReal.one (PReal.lt_trans preal_one_lt_two hy)) := by
        rw [PReal.lt_sub_iff, PReal.one_add_one]; exact hy
      exact ⟨fun _ => PReal.lt_of_le_of_lt hx2 hy, fun _ => PReal.lt_of_le_of_lt hhx1 h1y⟩
    · simp only [hx, hy, ↓reduceDIte]; exact PReal.mul_lt_mul_left_iff

theorem pureX_bwd_high {y : PReal} (hy : PReal.one.le y) : pureX.bwd y = PReal.one.add y := by
  rcases PReal.le_iff_lt_or_eq.mp hy with hlt | rfl
  · unfold pureX; dsimp only; rw [if_pos hlt]
  · unfold pureX; dsimp only; rw [if_neg (PReal.lt_irrefl _), PReal.mul_one, PReal.one_add_one]

/-- Exact 3-piece linear generator `genHomeo (e + 1)` (`e : Nat`, so generator index `E = e + 1 ≥ 1`):
    - fixes `(0, c_{e+1}]`,
    - maps `(c_{e+1}, 1 + c_e]` linearly onto `(c_{e+1}, c_e]`,
    - maps `(1 + c_e, ∞)` by `t ↦ t - 1` onto `(c_e, ∞)`. -/
noncomputable def genHomeoSucc (e : Nat) : Homeo0 :=
  let c := cSeq (e + 1)
  let cPrev := cSeq e
  have hcPrev : c.add c = cPrev := cSeq_add_self e
  have hc_lt : c.lt cPrev := hcPrev ▸ PReal.lt_add_right c c
  have h1_lt : PReal.one.lt (PReal.one.add cPrev) := PReal.lt_add_right PReal.one cPrev
  have hc_lt_hi : c.lt (PReal.one.add cPrev) :=
    PReal.lt_trans hc_lt (by rw [PReal.add_comm]; exact PReal.lt_add_right cPrev PReal.one)
  let lam := c.mul (PReal.one.add c).inv
  let invLam := (PReal.one.add c).mul c.inv
  have hlam_inv : lam.mul invLam = PReal.one := by
    dsimp only [lam, invLam]
    have h1 : (c.mul (PReal.one.add c).inv).mul ((PReal.one.add c).mul c.inv) =
              (c.mul c.inv).mul ((PReal.one.add c).mul (PReal.one.add c).inv) := by ac_rfl
    rw [h1, PReal.mul_inv, PReal.mul_inv, PReal.mul_one]
  { fwd := fun t =>
      if hhi : (PReal.one.add cPrev).lt t then
        PReal.sub t PReal.one (PReal.lt_trans h1_lt hhi)
      else if hlo : c.lt t then
        c.add (lam.mul (PReal.sub t c hlo))
      else t
    bwd := fun y =>
      if cPrev.lt y then
        PReal.one.add y
      else if hlo : c.lt y then
        c.add (invLam.mul (PReal.sub y c hlo))
      else y
    bwd_fwd := fun t => by
      by_cases hhi : (PReal.one.add cPrev).lt t
      · simp only [hhi, ↓reduceDIte]
        have hgt : cPrev.lt (PReal.sub t PReal.one (PReal.lt_trans h1_lt hhi)) := by
          rw [PReal.lt_sub_iff, PReal.add_comm]; exact hhi
        rw [if_pos hgt, PReal.add_comm, PReal.sub_add]
      · simp only [hhi, ↓reduceDIte]
        have hle_hi : t.le (PReal.one.add cPrev) := PReal.not_lt_iff_le.mp hhi
        by_cases hlo : c.lt t
        · simp only [hlo, ↓reduceDIte]
          have hsub_le : (PReal.sub t c hlo).le (PReal.one.add c) := by
            apply PReal.not_lt_iff_le.mp; intro hgt
            have h1 := PReal.add_lt_add_right (z := c) hgt
            rw [PReal.sub_add hlo, PReal.add_assoc, hcPrev] at h1
            exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h1 hle_hi)
          have hnot_hi : ¬ cPrev.lt (c.add (lam.mul (PReal.sub t c hlo))) := by
            intro hgt
            have hm := PReal.mul_le_mul (PReal.le_refl lam) hsub_le
            have hlc : lam.mul (PReal.one.add c) = c := PReal.inv_mul_cancel_right c (PReal.one.add c)
            rw [hlc] at hm
            have hadd := PReal.add_le_add (PReal.le_refl c) hm
            rw [hcPrev] at hadd
            exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt hadd)
          have hgt_lo : c.lt (c.add (lam.mul (PReal.sub t c hlo))) := PReal.lt_add_right _ _
          rw [if_neg hnot_hi, dif_pos hgt_lo]
          have hsub_eq : PReal.sub (c.add (lam.mul (PReal.sub t c hlo))) c hgt_lo = lam.mul (PReal.sub t c hlo) :=
            PReal.add_cancel_left (x := c) (by rw [PReal.add_comm c (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm])
          rw [hsub_eq, ← PReal.mul_assoc, PReal.mul_comm invLam lam, hlam_inv, PReal.one_mul,
              PReal.add_comm, PReal.sub_add hlo]
        · simp only [hlo, ↓reduceDIte]
          have hle_lo : t.le c := PReal.not_lt_iff_le.mp hlo
          have hnot_hi : ¬ cPrev.lt t := fun h => PReal.lt_irrefl _ (PReal.lt_trans hc_lt (PReal.lt_of_lt_of_le h hle_lo))
          rw [if_neg hnot_hi]
    fwd_bwd := fun y => by
      by_cases hhi : cPrev.lt y
      · rw [if_pos hhi]
        have hgt : (PReal.one.add cPrev).lt (PReal.one.add y) := PReal.add_lt_add_left hhi
        simp only [hgt, ↓reduceDIte]
        exact PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm])
      · rw [if_neg hhi]
        have hle_hi : y.le cPrev := PReal.not_lt_iff_le.mp hhi
        by_cases hlo : c.lt y
        · simp only [hlo, ↓reduceDIte]
          have hsub_le : (PReal.sub y c hlo).le c := by
            apply PReal.not_lt_iff_le.mp; intro hgt
            have h1 := PReal.add_lt_add_right (z := c) hgt
            rw [PReal.sub_add hlo, hcPrev] at h1
            exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h1 hle_hi)
          have hnot_hi : ¬ (PReal.one.add cPrev).lt (c.add (invLam.mul (PReal.sub y c hlo))) := by
            intro hgt
            have hm := PReal.mul_le_mul (PReal.le_refl invLam) hsub_le
            have hlc : invLam.mul c = PReal.one.add c := PReal.inv_mul_cancel_right (PReal.one.add c) c
            rw [hlc] at hm
            have hadd := PReal.add_le_add (PReal.le_refl c) hm
            have heq : c.add (PReal.one.add c) = PReal.one.add cPrev := by rw [← hcPrev]; ac_rfl
            rw [heq] at hadd
            exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt hadd)
          have hgt_lo : c.lt (c.add (invLam.mul (PReal.sub y c hlo))) := PReal.lt_add_right _ _
          simp only [hnot_hi, hgt_lo, ↓reduceDIte]
          have hsub_eq : PReal.sub (c.add (invLam.mul (PReal.sub y c hlo))) c hgt_lo = invLam.mul (PReal.sub y c hlo) :=
            PReal.add_cancel_left (x := c) (by rw [PReal.add_comm c (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm])
          rw [hsub_eq, ← PReal.mul_assoc, hlam_inv, PReal.one_mul, PReal.add_comm, PReal.sub_add hlo]
        · simp only [hlo, ↓reduceDIte]
          have hle_lo : y.le c := PReal.not_lt_iff_le.mp hlo
          have hnot_hi : ¬ (PReal.one.add cPrev).lt y := fun h => PReal.lt_irrefl _ (PReal.lt_trans hc_lt_hi (PReal.lt_of_lt_of_le h hle_lo))
          simp only [hnot_hi, ↓reduceDIte]
    fwd_lt_iff := fun x y => by
      have hmid_le : ∀ {z : PReal} (h1 : c.lt z) (h2 : ¬ (PReal.one.add cPrev).lt z),
          (c.add (lam.mul (PReal.sub z c h1))).le cPrev := by
        intro z h1 h2
        have hle := PReal.not_lt_iff_le.mp h2
        have hsub : (PReal.sub z c h1).le (PReal.one.add c) := by
          apply PReal.not_lt_iff_le.mp; intro hgt
          have hh := PReal.add_lt_add_right (z := c) hgt
          rw [PReal.sub_add h1, PReal.add_assoc, hcPrev] at hh
          exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hh hle)
        have hm := PReal.mul_le_mul (PReal.le_refl lam) hsub
        rw [PReal.inv_mul_cancel_right c (PReal.one.add c)] at hm
        have := PReal.add_le_add (PReal.le_refl c) hm; rwa [hcPrev] at this
      by_cases hxhi : (PReal.one.add cPrev).lt x <;> by_cases hyhi : (PReal.one.add cPrev).lt y
      · simp only [hxhi, hyhi, ↓reduceDIte]
        exact ⟨fun h => by have := PReal.add_lt_add_right (z := PReal.one) h; rwa [PReal.sub_add, PReal.sub_add] at this,
               PReal.sub_lt_sub_of_lt _ _⟩
      · simp only [hxhi, hyhi, ↓reduceDIte]
        have hy_le : y.le (PReal.one.add cPrev) := PReal.not_lt_iff_le.mp hyhi
        have hfx_gt : cPrev.lt (PReal.sub x PReal.one (PReal.lt_trans h1_lt hxhi)) := by
          rw [PReal.lt_sub_iff, PReal.add_comm]; exact hxhi
        by_cases hylo : c.lt y
        · simp only [hylo, ↓reduceDIte]
          have hfy_le := hmid_le hylo hyhi
          exact ⟨fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans hfx_gt (PReal.lt_of_lt_of_le h hfy_le))),
                 fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans hxhi (PReal.lt_of_lt_of_le h hy_le)))⟩
        · simp only [hylo, ↓reduceDIte]
          have hfy_le : y.le cPrev := PReal.le_trans (PReal.not_lt_iff_le.mp hylo) (PReal.lt_implies_le hc_lt)
          exact ⟨fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans hfx_gt (PReal.lt_of_lt_of_le h hfy_le))),
                 fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans hxhi (PReal.lt_of_lt_of_le h hy_le)))⟩
      · simp only [hxhi, hyhi, ↓reduceDIte]
        have hx_le : x.le (PReal.one.add cPrev) := PReal.not_lt_iff_le.mp hxhi
        have hfy_gt : cPrev.lt (PReal.sub y PReal.one (PReal.lt_trans h1_lt hyhi)) := by
          rw [PReal.lt_sub_iff, PReal.add_comm]; exact hyhi
        by_cases hxlo : c.lt x
        · simp only [hxlo, ↓reduceDIte]
          exact ⟨fun _ => PReal.lt_of_le_of_lt hx_le hyhi,
                 fun _ => PReal.lt_of_le_of_lt (hmid_le hxlo hxhi) hfy_gt⟩
        · simp only [hxlo, ↓reduceDIte]
          have hfx_le : x.le cPrev := PReal.le_trans (PReal.not_lt_iff_le.mp hxlo) (PReal.lt_implies_le hc_lt)
          exact ⟨fun _ => PReal.lt_of_le_of_lt hx_le hyhi,
                 fun _ => PReal.lt_of_le_of_lt hfx_le hfy_gt⟩
      · simp only [hxhi, hyhi, ↓reduceDIte]
        by_cases hxlo : c.lt x <;> by_cases hylo : c.lt y
        · simp only [hxlo, hylo, ↓reduceDIte]
          rw [PReal.add_lt_add_left_iff, PReal.mul_lt_mul_left_iff]
          exact ⟨fun h => by have := PReal.add_lt_add_right (z := c) h; rwa [PReal.sub_add, PReal.sub_add] at this,
                 PReal.sub_lt_sub_of_lt _ _⟩
        · simp only [hxlo, hylo, ↓reduceDIte]
          have hy_le : y.le c := PReal.not_lt_iff_le.mp hylo
          exact ⟨fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans (PReal.lt_add_right c _) (PReal.lt_of_lt_of_le h hy_le))),
                 fun h => False.elim (PReal.lt_irrefl _ (PReal.lt_trans hxlo (PReal.lt_of_lt_of_le h hy_le)))⟩
        · simp only [hxlo, hylo, ↓reduceDIte]
          have hx_le : x.le c := PReal.not_lt_iff_le.mp hxlo
          exact ⟨fun _ => PReal.lt_of_le_of_lt hx_le hylo,
                 fun _ => PReal.lt_of_le_of_lt hx_le (PReal.lt_add_right c _)⟩
        · simp only [hxlo, hylo, ↓reduceDIte] }

noncomputable def genHomeo : Nat → Homeo0
  | 0 => Homeo0.idH
  | e + 1 => genHomeoSucc e

theorem genHomeoSucc_fwd_low (e : Nat) {t : PReal} (ht : t.le (cSeq (e + 1))) :
    (genHomeoSucc e).fwd t = t := by
  have hc_lt : (cSeq (e + 1)).lt (cSeq e) := cSeq_succ_lt e
  have hnot_lo : ¬ (cSeq (e + 1)).lt t := fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h ht)
  have hnot_hi : ¬ (PReal.one.add (cSeq e)).lt t := fun h =>
    PReal.lt_irrefl _ (PReal.lt_trans hc_lt (PReal.lt_trans (by rw [PReal.add_comm]; exact PReal.lt_add_right _ _) (PReal.lt_of_lt_of_le h ht)))
  unfold genHomeoSucc; dsimp only; rw [dif_neg hnot_hi, dif_neg hnot_lo]

theorem genHomeoSucc_bwd_low (e : Nat) {y : PReal} (hy : y.le (cSeq (e + 1))) :
    (genHomeoSucc e).bwd y = y := by
  have := congrArg (genHomeoSucc e).bwd (genHomeoSucc_fwd_low e hy)
  rw [(genHomeoSucc e).bwd_fwd] at this; exact this.symm

theorem genHomeoSucc_bwd_high (e : Nat) {y : PReal} (hy : (cSeq e).le y) :
    (genHomeoSucc e).bwd y = PReal.one.add y := by
  rcases PReal.le_iff_lt_or_eq.mp hy with hlt | rfl
  · unfold genHomeoSucc; dsimp only; rw [if_pos hlt]
  · unfold genHomeoSucc; dsimp only
    have hc_lt : (cSeq (e + 1)).lt (cSeq e) := cSeq_succ_lt e
    rw [if_neg (PReal.lt_irrefl _), dif_pos hc_lt]
    have hsub : PReal.sub (cSeq e) (cSeq (e + 1)) hc_lt = cSeq (e + 1) :=
      PReal.add_cancel_left (x := cSeq (e + 1)) (by rw [PReal.add_comm (cSeq (e + 1)) (PReal.sub _ _ _), PReal.sub_add, cSeq_add_self])
    rw [hsub, PReal.inv_mul_cancel_right, ← cSeq_add_self e]; ac_rfl

theorem genHomeoSucc_fwd_high_end (e : Nat) :
    (genHomeoSucc e).fwd (PReal.one.add (cSeq e)) = cSeq e := by
  have := congrArg (genHomeoSucc e).fwd (genHomeoSucc_bwd_high e (PReal.le_refl _))
  rw [(genHomeoSucc e).fwd_bwd] at this; exact this.symm

theorem genHomeoSucc_fwd_gt_c (e : Nat) {t : PReal} (ht : (cSeq (e + 1)).lt t) :
    (cSeq (e + 1)).lt ((genHomeoSucc e).fwd t) := by
  have h1 := ((genHomeoSucc e).fwd_lt_iff (cSeq (e + 1)) t).mpr ht
  rwa [genHomeoSucc_fwd_low e (PReal.le_refl _)] at h1

theorem genHomeoSucc_fwd_lt_cPrev (e : Nat) {t : PReal} (ht : t.lt (PReal.one.add (cSeq e))) :
    ((genHomeoSucc e).fwd t).lt (cSeq e) := by
  have h1 := ((genHomeoSucc e).fwd_lt_iff t (PReal.one.add (cSeq e))).mpr ht
  rwa [genHomeoSucc_fwd_high_end e] at h1

-- Concrete `ValidStack`, `StackLt`, `TriSign`, `actPos`, `actNeg`, `Letter`, `BoundFn` (exact 47C)

inductive ValidStack : List Nat → Prop where
  | zero_end : ValidStack [0]
  | cons_zero {s : List Nat} : ValidStack s → ValidStack (0 :: s)
  | cons_pos_zero {h : Nat} {s : List Nat} : ValidStack (0 :: s) → ValidStack ((h + 1) :: 0 :: s)
  | cons_pos_pos {h k : Nat} {s : List Nat} : k ≤ h → ValidStack ((k + 1) :: s) → ValidStack ((h + 1) :: (k + 1) :: s)

inductive StackLt : List Nat → List Nat → Prop where
  | nil_cons (a : Nat) (t : List Nat) : StackLt [] (a :: t)
  | head_gt {a b : Nat} {s t : List Nat} : b < a → StackLt (a :: s) (b :: t)
  | head_eq {a : Nat} {s t : List Nat} : StackLt s t → StackLt (a :: s) (a :: t)

inductive TriSign where | lt | eq | gt deriving DecidableEq, Repr

def cmpStack : List Nat → List Nat → TriSign
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => if b < a then .lt else if a < b then .gt else cmpStack s t

noncomputable def cmpPReal (x y : PReal) : TriSign :=
  if x.lt y then .lt else if y.lt x then .gt else .eq

def TriSign.toOrdering : TriSign → Ordering | .lt => .lt | .eq => .eq | .gt => .gt
def Ordering.toTriSign : Ordering → TriSign | .lt => .lt | .eq => .eq | .gt => .gt

theorem StackLt.irrefl : ∀ s, ¬ StackLt s s
  | [], h => nomatch h
  | _ :: _, .head_gt hlt => Nat.lt_irrefl _ hlt
  | _ :: s, .head_eq hlt => StackLt.irrefl s hlt

theorem StackLt.trichotomy : ∀ s t, StackLt s t ∨ s = t ∨ StackLt t s
  | [], [] => Or.inr (Or.inl rfl)
  | [], b :: t => Or.inl (.nil_cons b t)
  | a :: s, [] => Or.inr (Or.inr (.nil_cons a s))
  | a :: s, b :: t => by
    by_cases hab : b < a
    · exact Or.inl (.head_gt hab)
    · by_cases hba : a < b
      · exact Or.inr (Or.inr (.head_gt hba))
      · have heq : a = b := by omega
        subst heq
        rcases StackLt.trichotomy s t with h1 | rfl | h3
        · exact Or.inl (.head_eq h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (.head_eq h3))

theorem cmpStack_spec : ∀ s t,
    (cmpStack s t = .lt ↔ StackLt s t) ∧
    (cmpStack s t = .eq ↔ s = t) ∧
    (cmpStack s t = .gt ↔ StackLt t s)
  | [], [] =>
      ⟨Iff.intro (fun h => by cases h) (fun h => nomatch h),
       Iff.intro (fun _ => rfl) (fun _ => rfl),
       Iff.intro (fun h => by cases h) (fun h => nomatch h)⟩
  | [], b :: t =>
      ⟨Iff.intro (fun _ => .nil_cons b t) (fun _ => rfl),
       Iff.intro (fun h => by cases h) (fun h => by cases h),
       Iff.intro (fun h => by cases h) (fun h => nomatch h)⟩
  | a :: s, [] =>
      ⟨Iff.intro (fun h => by cases h) (fun h => nomatch h),
       Iff.intro (fun h => by cases h) (fun h => by cases h),
       Iff.intro (fun _ => .nil_cons a s) (fun _ => rfl)⟩
  | a :: s, b :: t => by
    simp only [cmpStack]
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte]
      exact ⟨Iff.intro (fun _ => .head_gt hba) (fun _ => trivial),
             Iff.intro (fun h => by cases h) (fun h => by injection h with h1; omega),
             Iff.intro (fun h => by cases h) (fun h => by cases h with | head_gt _ => omega | head_eq _ => omega)⟩
    · by_cases hab : a < b
      · simp only [hba, hab, ↓reduceIte]
        exact ⟨Iff.intro (fun h => by cases h) (fun h => by cases h with | head_gt _ => omega | head_eq _ => omega),
               Iff.intro (fun h => by cases h) (fun h => by injection h with h1; omega),
               Iff.intro (fun _ => .head_gt hab) (fun _ => trivial)⟩
      · have heq : a = b := by omega
        subst heq; simp only [hba, ↓reduceIte]; have ih := cmpStack_spec s t
        exact ⟨Iff.intro (fun h => .head_eq (ih.1.mp h)) (fun h => by cases h with | head_gt _ => omega | head_eq h2 => exact ih.1.mpr h2),
               Iff.intro (fun h => congrArg (a :: ·) (ih.2.1.mp h)) (fun h => by injection h with _ h2; exact ih.2.1.mpr h2),
               Iff.intro (fun h => .head_eq (ih.2.2.mp h)) (fun h => by cases h with | head_gt _ => omega | head_eq h2 => exact ih.2.2.mpr h2)⟩

def actPos (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: [] => e :: [0]
  | 0 :: c :: rest => if c < e then c :: rest else if c = e then e :: 0 :: rest else e :: 0 :: c :: rest
  | (h + 1) :: rest => if e < h + 1 then (h + 1) :: rest else e :: (h + 1) :: rest

def actNeg (e : Nat) : List Nat → List Nat
  | [] => []
  | 0 :: rest => 0 :: 0 :: rest
  | (h + 1) :: rest =>
      if e < h + 1 then (h + 1) :: rest
      else if h + 1 < e then 0 :: (h + 1) :: rest
      else match rest with
        | [] => []
        | 0 :: [] => [0]
        | 0 :: c :: rest2 => if e < c then 0 :: c :: rest2 else 0 :: e :: c :: rest2
        | (c + 1) :: rest2 => (c + 1) :: rest2

theorem actPos_valid {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) : ValidStack (actPos e s) := by
  rcases e with _ | m; · omega
  cases hv with
  | zero_end => exact .cons_pos_zero .zero_end
  | @cons_zero t hvt =>
    cases hvt with
    | zero_end => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .zero_end
    | @cons_zero u hvu => simp only [actPos, Nat.zero_lt_succ, ↓reduceIte]; exact .cons_zero hvu
    | @cons_pos_zero c u hvu =>
      simp only [actPos]; split; exact .cons_pos_zero hvu; split; exact .cons_pos_zero (.cons_zero hvu)
      exact .cons_pos_zero (.cons_zero (.cons_pos_zero hvu))
    | @cons_pos_pos c k u hkc hvu =>
      simp only [actPos]; split; exact .cons_pos_pos hkc hvu; split; exact .cons_pos_zero (.cons_zero hvu)
      exact .cons_pos_zero (.cons_zero (.cons_pos_pos hkc hvu))
  | @cons_pos_zero h u hvu =>
    simp only [actPos]; split; exact .cons_pos_zero hvu; exact .cons_pos_pos (by omega) (.cons_pos_zero hvu)
  | @cons_pos_pos h k u hkh hvu =>
    simp only [actPos]; split; exact .cons_pos_pos hkh hvu; exact .cons_pos_pos (by omega) (.cons_pos_pos hkh hvu)

theorem actNeg_valid {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) : ValidStack (actNeg e s) := by
  rcases e with _ | m; · omega
  cases hv with
  | zero_end => exact .cons_zero .zero_end
  | @cons_zero t hvt => exact .cons_zero (.cons_zero hvt)
  | @cons_pos_zero h u hvu =>
    simp only [actNeg]
    by_cases hih : m + 1 < h + 1
    · simp only [hih, ↓reduceIte]; exact .cons_pos_zero hvu
    · by_cases hhi : h + 1 < m + 1
      · simp only [hih, hhi, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvu)
      · simp only [hih, hhi, ↓reduceIte]
        cases hvu with
        | zero_end => exact .zero_end
        | @cons_zero v hvv =>
          cases hvv with
          | zero_end =>
            have h0 : ¬ m + 1 < 0 := by omega
            simp only [h0, ↓reduceIte]; exact .cons_zero (.cons_pos_zero .zero_end)
          | @cons_zero w hvw =>
            have h0 : ¬ m + 1 < 0 := by omega
            simp only [h0, ↓reduceIte]; exact .cons_zero (.cons_pos_zero (.cons_zero hvw))
          | @cons_pos_zero c w hvw =>
            by_cases hmc : m + 1 < c + 1
            · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_zero hvw)
            · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_zero hvw))
          | @cons_pos_pos c k w hkc hvw =>
            by_cases hmc : m + 1 < c + 1
            · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos hkc hvw)
            · simp only [hmc, ↓reduceIte]; exact .cons_zero (.cons_pos_pos (by omega) (.cons_pos_pos hkc hvw))
  | @cons_pos_pos h k u hkh hvu =>
    simp only [actNeg]; split; exact .cons_pos_pos hkh hvu; split; exact .cons_zero (.cons_pos_pos hkh hvu); exact hvu

theorem actNeg_actPos {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) : actNeg e (actPos e s) = s := by
  rcases e with _ | m; · omega
  have hnm : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
  have h0 : ¬ m + 1 < 0 := by omega
  cases hv with
  | zero_end => simp only [actPos, actNeg, hnm, ↓reduceIte]
  | @cons_zero t hvt =>
    cases hvt with
    | zero_end => simp only [actPos, actNeg, Nat.zero_lt_succ, ↓reduceIte]
    | cons_zero _ => simp only [actPos, actNeg, Nat.zero_lt_succ, ↓reduceIte]
    | @cons_pos_zero c u hvu =>
      simp only [actPos]
      by_cases hci : c + 1 < m + 1
      · have hnot : ¬ m + 1 < c + 1 := by omega
        simp only [hci, ↓reduceIte, actNeg, hnot]
      · by_cases hce : c + 1 = m + 1
        · have hc : c = m := by omega
          subst hc; simp only [hci, ↓reduceIte, actNeg]
          cases hvu with | zero_end => simp only [h0, ↓reduceIte] | cons_zero _ => simp only [h0, ↓reduceIte]
        · have hic : m + 1 < c + 1 := by omega
          simp only [hci, hce, ↓reduceIte, actNeg, hnm, hic]
    | @cons_pos_pos c k u hkc _ =>
      simp only [actPos]
      by_cases hci : c + 1 < m + 1
      · have hnot : ¬ m + 1 < c + 1 := by omega
        simp only [hci, ↓reduceIte, actNeg, hnot]
      · by_cases hce : c + 1 = m + 1
        · have hc : c = m := by omega
          subst hc
          have hnk : ¬ c + 1 < k + 1 := by omega
          simp only [hci, ↓reduceIte, actNeg, hnk]
        · have hic : m + 1 < c + 1 := by omega
          simp only [hci, hce, ↓reduceIte, actNeg, hnm, hic]
  | @cons_pos_zero h u _ =>
    simp only [actPos]; by_cases hih : m + 1 < h + 1 <;> simp only [hih, ↓reduceIte, actNeg, hnm]
  | @cons_pos_pos h k u _ _ =>
    simp only [actPos]; by_cases hih : m + 1 < h + 1 <;> simp only [hih, ↓reduceIte, actNeg, hnm]

/-- **Exact Order-Preserving Embedding `embedStack : ValidStack → PReal`**! -/
noncomputable def embedStack : List Nat → PReal
  | [] => PReal.one
  | 0 :: [] => PReal.one
  | 0 :: x :: rest => PReal.one.add (embedStack (x :: rest))
  | (e + 1) :: [] => (genHomeoSucc e).fwd PReal.one
  | (e + 1) :: 0 :: [] => (genHomeoSucc e).fwd PReal.one
  | (e + 1) :: 0 :: c :: rest =>
      if e + 1 < c then (genHomeoSucc e).fwd (PReal.one.add (embedStack (c :: rest)))
      else (genHomeoSucc e).fwd (PReal.one.add (embedStack ((e + 1) :: c :: rest)))
  | (e + 1) :: (c + 1) :: rest => (genHomeoSucc e).fwd (embedStack ((c + 1) :: rest))
termination_by s => s.length

theorem embedStack_zero : embedStack [0] = PReal.one := by rw [embedStack]
theorem embedStack_pos_zero_end (e : Nat) : embedStack [(e + 1), 0] = (genHomeoSucc e).fwd PReal.one := by rw [embedStack]
theorem embedStack_pos_pos (e c : Nat) (rest : List Nat) :
    embedStack ((e + 1) :: (c + 1) :: rest) = (genHomeoSucc e).fwd (embedStack ((c + 1) :: rest)) := by rw [embedStack]

private def peel0 (E : Nat) : List Nat → List Nat
  | [] => []
  | c :: r => if E < c then c :: r else E :: c :: r

private theorem embedStack_pos_zero_cons (e : Nat) {u : List Nat} (hvu : ValidStack u) :
    embedStack ((e + 1) :: 0 :: u) = (genHomeoSucc e).fwd (PReal.one.add (embedStack (peel0 (e + 1) u))) := by
  cases hvu with
  | zero_end | cons_zero _ | cons_pos_zero _ | cons_pos_pos _ _ =>
    conv => lhs; rw [embedStack]
    simp only [peel0]; split <;> rfl

theorem embedStack_cons_zero {s : List Nat} (hv : ValidStack s) :
    embedStack (0 :: s) = PReal.one.add (embedStack s) := by
  cases hv <;> (conv => lhs; rw [embedStack])

private theorem peel0_valid {E : Nat} (hE : 0 < E) {u : List Nat} (hv : ValidStack u) :
    ValidStack (peel0 E u) := by
  rcases E with _ | m; · omega
  cases hv with
  | zero_end =>
    have h0 : ¬ m + 1 < 0 := by omega
    simp only [peel0, h0, ↓reduceIte]; exact .cons_pos_zero .zero_end
  | @cons_zero w hvw =>
    have h0 : ¬ m + 1 < 0 := by omega
    simp only [peel0, h0, ↓reduceIte]; exact .cons_pos_zero (.cons_zero hvw)
  | @cons_pos_zero c w hvw =>
    simp only [peel0]; split; exact .cons_pos_zero hvw; exact .cons_pos_pos (by omega) (.cons_pos_zero hvw)
  | @cons_pos_pos c k w hkc hvw =>
    simp only [peel0]; split; exact .cons_pos_pos hkc hvw; exact .cons_pos_pos (by omega) (.cons_pos_pos hkc hvw)

private theorem peel0_len (E : Nat) (u : List Nat) : (peel0 E u).length ≤ u.length + 1 := by
  cases u with | nil => simp [peel0] | cons c r => simp only [peel0]; split <;> simp

private theorem peel0_lt (E : Nat) {u v : List Nat} (hu : u ≠ []) (hv : v ≠ []) (hlt : StackLt u v) :
    StackLt (peel0 E u) (peel0 E v) := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons a r =>
    cases v with
    | nil => exact False.elim (hv rfl)
    | cons b q =>
      simp only [peel0]
      cases hlt with
      | head_gt hba =>
        by_cases ha : E < a
        · rw [if_pos ha]; by_cases hb : E < b
          · rw [if_pos hb]; exact .head_gt hba
          · rw [if_neg hb]; exact .head_gt ha
        · rw [if_neg ha]; have hnb : ¬ E < b := by omega
          rw [if_neg hnb]; exact .head_eq (.head_gt hba)
      | head_eq hsub =>
        by_cases ha : E < a
        · rw [if_pos ha, if_pos ha]; exact .head_eq hsub
        · rw [if_neg ha, if_neg ha]; exact .head_eq (.head_eq hsub)

theorem embedStack_range : ∀ {s : List Nat}, ValidStack s →
    match s with
    | [] => True
    | 0 :: [] => embedStack s = PReal.one
    | 0 :: _ :: _ => PReal.one.lt (embedStack s)
    | (h + 1) :: _ => (cSeq (h + 1)).lt (embedStack s) ∧ (embedStack s).lt (cSeq h) := by
  intro s hv
  suffices H : ∀ n (s : List Nat), s.length ≤ n → ValidStack s →
      match s with
      | [] => True
      | 0 :: [] => embedStack s = PReal.one
      | 0 :: _ :: _ => PReal.one.lt (embedStack s)
      | (h + 1) :: _ => (cSeq (h + 1)).lt (embedStack s) ∧ (embedStack s).lt (cSeq h) from
    H s.length s (Nat.le_refl _) hv
  intro n; induction n with
  | zero => intro s hlen hv; cases hv <;> simp at hlen
  | succ m ih =>
    intro s hlen hv
    cases hv with
    | zero_end => exact embedStack_zero
    | @cons_zero t hvt =>
      have hcz := embedStack_cons_zero hvt
      cases hvt <;> (rw [hcz]; exact PReal.lt_add_right PReal.one _)
    | @cons_pos_zero h u hvu =>
      cases hvu with
      | zero_end =>
        rw [embedStack_pos_zero_end]
        have h1 : (cSeq (h + 1)).lt PReal.one := cSeq_zero ▸ cSeq_anti_lt (Nat.zero_lt_succ h)
        have h2 : PReal.one.lt (PReal.one.add (cSeq h)) := PReal.lt_add_right PReal.one (cSeq h)
        exact ⟨genHomeoSucc_fwd_gt_c h h1, genHomeoSucc_fwd_lt_cPrev h h2⟩
      | cons_zero hvv =>
        rw [embedStack_pos_zero_cons h hvv]
        have hvp : ValidStack (peel0 (h + 1) u) := peel0_valid (Nat.zero_lt_succ h) hvv
        have hpl : (peel0 (h + 1) u).length ≤ m := by have := peel0_len (h + 1) u; simp at hlen; omega
        have hih := ih (peel0 (h + 1) u) hpl hvp
        have hbounds : (cSeq (h + 1)).lt (PReal.one.add (embedStack (peel0 (h + 1) u))) ∧
                       (PReal.one.add (embedStack (peel0 (h + 1) u))).lt (PReal.one.add (cSeq h)) := by
          cases hvv with
          | zero_end =>
            have hp : peel0 (h + 1) [0] = [h + 1, 0] := by dsimp only [peel0]; rw [if_neg (by omega)]
            rw [hp] at hih ⊢; dsimp only at hih
            exact ⟨PReal.lt_trans hih.1 (by rw [PReal.add_comm]; exact PReal.lt_add_right _ _), PReal.add_lt_add_left hih.2⟩
          | @cons_zero w hvw =>
            have hp : peel0 (h + 1) (0 :: w) = (h + 1) :: 0 :: w := by dsimp only [peel0]; rw [if_neg (by omega)]
            rw [hp] at hih ⊢; dsimp only at hih
            exact ⟨PReal.lt_trans hih.1 (by rw [PReal.add_comm]; exact PReal.lt_add_right _ _), PReal.add_lt_add_left hih.2⟩
          | @cons_pos_zero c w hvw =>
            by_cases hhc : h + 1 < c + 1
            · have hp : peel0 (h + 1) ((c + 1) :: 0 :: w) = (c + 1) :: 0 :: w := by dsimp only [peel0]; rw [if_pos hhc]
              rw [hp] at hih ⊢; dsimp only at hih
              exact ⟨PReal.lt_trans (cSeq_zero ▸ cSeq_anti_lt (Nat.zero_lt_succ h)) (PReal.lt_add_right PReal.one _),
                     PReal.add_lt_add_left (PReal.lt_of_lt_of_le hih.2 (cSeq_anti_le (by omega)))⟩
            · have hp : peel0 (h + 1) ((c + 1) :: 0 :: w) = (h + 1) :: (c + 1) :: 0 :: w := by dsimp only [peel0]; rw [if_neg hhc]
              rw [hp] at hih ⊢; dsimp only at hih
              exact ⟨PReal.lt_trans hih.1 (by rw [PReal.add_comm]; exact PReal.lt_add_right _ _), PReal.add_lt_add_left hih.2⟩
          | @cons_pos_pos c k w hkc hvw =>
            by_cases hhc : h + 1 < c + 1
            · have hp : peel0 (h + 1) ((c + 1) :: (k + 1) :: w) = (c + 1) :: (k + 1) :: w := by dsimp only [peel0]; rw [if_pos hhc]
              rw [hp] at hih ⊢; dsimp only at hih
              exact ⟨PReal.lt_trans (cSeq_zero ▸ cSeq_anti_lt (Nat.zero_lt_succ h)) (PReal.lt_add_right PReal.one _),
                     PReal.add_lt_add_left (PReal.lt_of_lt_of_le hih.2 (cSeq_anti_le (by omega)))⟩
            · have hp : peel0 (h + 1) ((c + 1) :: (k + 1) :: w) = (h + 1) :: (c + 1) :: (k + 1) :: w := by dsimp only [peel0]; rw [if_neg hhc]
              rw [hp] at hih ⊢; dsimp only at hih
              exact ⟨PReal.lt_trans hih.1 (by rw [PReal.add_comm]; exact PReal.lt_add_right _ _), PReal.add_lt_add_left hih.2⟩
        exact ⟨genHomeoSucc_fwd_gt_c h hbounds.1, genHomeoSucc_fwd_lt_cPrev h hbounds.2⟩
    | @cons_pos_pos h k u hkh hvu =>
      rw [embedStack_pos_pos]
      have hih := ih ((k + 1) :: u) (by simp at hlen ⊢; omega) hvu
      dsimp only at hih
      have h1 : (cSeq (h + 1)).lt (embedStack ((k + 1) :: u)) :=
        PReal.lt_of_le_of_lt (cSeq_anti_le (by omega)) hih.1
      have h2 : (embedStack ((k + 1) :: u)).lt (PReal.one.add (cSeq h)) :=
        PReal.lt_trans (PReal.lt_of_lt_of_le hih.2 (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le k))) (PReal.lt_add_right PReal.one _)
      exact ⟨genHomeoSucc_fwd_gt_c h h1, genHomeoSucc_fwd_lt_cPrev h h2⟩

theorem embedStack_actNeg {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    embedStack (actNeg e s) = (genHomeo e).bwd (embedStack s) := by
  rcases e with _ | m; · omega
  simp only [genHomeo]
  cases hv with
  | zero_end =>
    rw [show actNeg (m + 1) [0] = [0, 0] from rfl, embedStack_cons_zero .zero_end, embedStack_zero]
    exact (genHomeoSucc_bwd_high m (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le m))).symm
  | @cons_zero t hvt =>
    rw [show actNeg (m + 1) (0 :: t) = 0 :: 0 :: t from rfl]
    rw [embedStack_cons_zero (.cons_zero hvt), embedStack_cons_zero hvt]
    have hge : (cSeq m).le (PReal.one.add (embedStack t)) :=
      PReal.le_trans (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le m)) (PReal.lt_implies_le (PReal.lt_add_right PReal.one _))
    exact (genHomeoSucc_bwd_high m hge).symm
  | @cons_pos_zero h u hvu =>
    have hr := embedStack_range (.cons_pos_zero (h := h) hvu); dsimp only at hr
    simp only [actNeg]
    by_cases hmh : m + 1 < h + 1
    · simp only [hmh, ↓reduceIte]
      have hle : (embedStack ((h + 1) :: 0 :: u)).le (cSeq (m + 1)) :=
        PReal.le_trans (PReal.lt_implies_le hr.2) (cSeq_anti_le (by omega))
      exact (genHomeoSucc_bwd_low m hle).symm
    · by_cases hhm : h + 1 < m + 1
      · simp only [hmh, hhm, ↓reduceIte]
        rw [embedStack_cons_zero (.cons_pos_zero hvu)]
        have hge : (cSeq m).le (embedStack ((h + 1) :: 0 :: u)) :=
          PReal.le_trans (cSeq_anti_le (by omega)) (PReal.lt_implies_le hr.1)
        exact (genHomeoSucc_bwd_high m hge).symm
      · have heq : m = h := by omega
        subst heq; simp only [hmh, ↓reduceIte]
        cases hvu with
        | zero_end =>
          rw [embedStack_zero, embedStack_pos_zero_end, (genHomeoSucc m).bwd_fwd]
        | cons_zero hvv =>
          rw [embedStack_pos_zero_cons m hvv, (genHomeoSucc m).bwd_fwd]
          have hact : (match 0 :: u with
            | [] => []
            | [0] => [0]
            | 0 :: c :: rest2 => if m + 1 < c then 0 :: c :: rest2 else 0 :: (m + 1) :: c :: rest2
            | (c + 1) :: rest2 => (c + 1) :: rest2) = 0 :: peel0 (m + 1) u := by
            cases hvv <;> (simp only [peel0]; split <;> rfl)
          rw [hact, embedStack_cons_zero (peel0_valid (Nat.zero_lt_succ m) hvv)]
  | @cons_pos_pos h k u hkh hvu =>
    have hr := embedStack_range (.cons_pos_pos (h := h) hkh hvu); dsimp only at hr
    simp only [actNeg]
    by_cases hmh : m + 1 < h + 1
    · simp only [hmh, ↓reduceIte]
      have hle : (embedStack ((h + 1) :: (k + 1) :: u)).le (cSeq (m + 1)) :=
        PReal.le_trans (PReal.lt_implies_le hr.2) (cSeq_anti_le (by omega))
      exact (genHomeoSucc_bwd_low m hle).symm
    · by_cases hhm : h + 1 < m + 1
      · simp only [hmh, hhm, ↓reduceIte]
        rw [embedStack_cons_zero (.cons_pos_pos hkh hvu)]
        have hge : (cSeq m).le (embedStack ((h + 1) :: (k + 1) :: u)) :=
          PReal.le_trans (cSeq_anti_le (by omega)) (PReal.lt_implies_le hr.1)
        exact (genHomeoSucc_bwd_high m hge).symm
      · have heq : m = h := by omega
        subst heq; simp only [hmh, ↓reduceIte]
        rw [embedStack_pos_pos, (genHomeoSucc m).bwd_fwd]

theorem embedStack_actPos {e : Nat} (he : 0 < e) {s : List Nat} (hv : ValidStack s) :
    embedStack (actPos e s) = (genHomeo e).fwd (embedStack s) := by
  have h1 := embedStack_actNeg he (actPos_valid he hv)
  rw [actNeg_actPos he hv] at h1
  have h2 := congrArg (genHomeo e).fwd h1
  rw [(genHomeo e).fwd_bwd] at h2; exact h2.symm

theorem validStack_ne_nil {s : List Nat} (hv : ValidStack s) : s ≠ [] := by
  cases hv <;> intro h <;> cases h

theorem embedStack_strict_mono {s t : List Nat} (hvs : ValidStack s) (hvt : ValidStack t) (hlt : StackLt s t) :
    (embedStack s).lt (embedStack t) := by
  suffices H : ∀ n (s t : List Nat), s.length + t.length ≤ n → ValidStack s → ValidStack t → StackLt s t →
      (embedStack s).lt (embedStack t) from H (s.length + t.length) s t (Nat.le_refl _) hvs hvt hlt
  intro n; induction n with
  | zero => intro s t hlen hvs _ _; cases hvs <;> simp at hlen
  | succ m ih =>
    intro s t hlen hvs hvt hlt
    have hs_r := embedStack_range hvs; have ht_r := embedStack_range hvt
    cases hvs with
    | zero_end =>
      rw [embedStack_zero]
      cases hvt with
      | zero_end => exact False.elim (StackLt.irrefl _ hlt)
      | @cons_zero v hvv =>
        rw [embedStack_cons_zero hvv]; exact PReal.lt_add_right PReal.one _
      | cons_pos_zero _ => cases hlt with | head_gt _ => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt _ => omega
    | @cons_zero u hvu =>
      cases hvt with
      | zero_end => cases hlt with | head_gt _ => omega | head_eq hs => cases hs
      | @cons_zero v hvv =>
        have huv : StackLt u v := by cases hlt with | head_gt _ => omega | head_eq h => exact h
        rw [embedStack_cons_zero hvu, embedStack_cons_zero hvv]
        exact PReal.add_lt_add_left (ih u v (by simp at hlen ⊢; omega) hvu hvv huv)
      | cons_pos_zero _ => cases hlt with | head_gt _ => omega
      | cons_pos_pos _ _ => cases hlt with | head_gt _ => omega
    | @cons_pos_zero a u hvu =>
      dsimp only at hs_r
      cases hvt with
      | zero_end => rw [embedStack_zero]; exact PReal.lt_of_lt_of_le hs_r.2 (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le a))
      | @cons_zero v hvv =>
        rw [embedStack_cons_zero hvv]
        exact PReal.lt_trans (PReal.lt_of_lt_of_le hs_r.2 (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le a))) (PReal.lt_add_right PReal.one _)
      | @cons_pos_zero b v hvv =>
        dsimp only at ht_r
        cases hlt with
        | head_gt hba => exact PReal.lt_trans (PReal.lt_of_lt_of_le hs_r.2 (cSeq_anti_le (by omega))) ht_r.1
        | head_eq hsub =>
          cases hvu with
          | zero_end =>
            cases hvv with
            | zero_end => exact False.elim (StackLt.irrefl _ hsub)
            | @cons_zero w hvw =>
              rw [embedStack_pos_zero_end, embedStack_pos_zero_cons a hvw]
              exact ((genHomeoSucc a).fwd_lt_iff _ _).mpr (PReal.lt_add_right PReal.one _)
          | cons_zero hvw1 =>
            cases hvv with
            | zero_end => cases hsub with | head_gt _ => omega | head_eq h2 => cases h2
            | cons_zero hvw2 =>
              have hw : StackLt u v := by cases hsub with | head_gt _ => omega | head_eq h2 => exact h2
              rw [embedStack_pos_zero_cons a hvw1, embedStack_pos_zero_cons a hvw2]
              apply ((genHomeoSucc a).fwd_lt_iff _ _).mpr; apply PReal.add_lt_add_left
              have hl1 := peel0_len (a + 1) u; have hl2 := peel0_len (a + 1) v
              exact ih _ _ (by simp at hlen ⊢; omega) (peel0_valid (Nat.zero_lt_succ a) hvw1)
                (peel0_valid (Nat.zero_lt_succ a) hvw2) (peel0_lt (a + 1) (validStack_ne_nil hvw1) (validStack_ne_nil hvw2) hw)
      | @cons_pos_pos b k v hkb hvv =>
        dsimp only at ht_r
        cases hlt with
        | head_gt hba => exact PReal.lt_trans (PReal.lt_of_lt_of_le hs_r.2 (cSeq_anti_le (by omega))) ht_r.1
        | head_eq hsub => cases hsub with | head_gt _ => omega
    | @cons_pos_pos a j u hja hvu =>
      dsimp only at hs_r
      cases hvt with
      | zero_end => rw [embedStack_zero]; exact PReal.lt_of_lt_of_le hs_r.2 (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le a))
      | @cons_zero v hvv =>
        rw [embedStack_cons_zero hvv]
        exact PReal.lt_trans (PReal.lt_of_lt_of_le hs_r.2 (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le a))) (PReal.lt_add_right PReal.one _)
      | @cons_pos_zero b v hvv =>
        dsimp only at ht_r
        cases hlt with
        | head_gt hba => exact PReal.lt_trans (PReal.lt_of_lt_of_le hs_r.2 (cSeq_anti_le (by omega))) ht_r.1
        | head_eq _ =>
          have hju := embedStack_range hvu; dsimp only at hju
          have hlt1 : (embedStack ((j + 1) :: u)).lt PReal.one :=
            PReal.lt_of_lt_of_le hju.2 (cSeq_zero ▸ cSeq_anti_le (Nat.zero_le j))
          cases hvv with
          | zero_end =>
            rw [embedStack_pos_pos, embedStack_pos_zero_end]; exact ((genHomeoSucc a).fwd_lt_iff _ _).mpr hlt1
          | @cons_zero w hvw =>
            rw [embedStack_pos_pos, embedStack_pos_zero_cons a hvw]
            exact ((genHomeoSucc a).fwd_lt_iff _ _).mpr (PReal.lt_trans hlt1 (PReal.lt_add_right PReal.one _))
      | @cons_pos_pos b k v hkb hvv =>
        dsimp only at ht_r
        cases hlt with
        | head_gt hba => exact PReal.lt_trans (PReal.lt_of_lt_of_le hs_r.2 (cSeq_anti_le (by omega))) ht_r.1
        | head_eq hsub =>
          rw [embedStack_pos_pos, embedStack_pos_pos]
          exact ((genHomeoSucc a).fwd_lt_iff _ _).mpr (ih _ _ (by simp at hlen ⊢; omega) hvu hvv hsub)

theorem embedStack_cmpStack {s t : List Nat} (hvs : ValidStack s) (hvt : ValidStack t) :
    cmpStack s t = cmpPReal (embedStack s) (embedStack t) := by
  rcases StackLt.trichotomy s t with hlt | rfl | hgt
  · rw [(cmpStack_spec s t).1.mpr hlt]
    unfold cmpPReal; rw [if_pos (embedStack_strict_mono hvs hvt hlt)]
  · rw [(cmpStack_spec s s).2.1.mpr rfl]
    unfold cmpPReal; rw [if_neg (PReal.lt_irrefl _), if_neg (PReal.lt_irrefl _)]
  · rw [(cmpStack_spec s t).2.2.mpr hgt]
    have hgt' := embedStack_strict_mono hvt hvs hgt
    unfold cmpPReal; rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_trans h hgt')), if_pos hgt']

-- Letters, words, `evalWord`, `evalWordReal`, `PrefixAlt/Rank.md` `wordBound`, and Real High-Ray Theorems!

inductive Letter where | pos (e : Nat) | neg (e : Nat) deriving DecidableEq, Repr

def Letter.idx : Letter → Nat | .pos e => e | .neg e => e
def Letter.isValid (a : Letter) : Prop := 0 < a.idx
def invLetter : Letter → Letter | .pos e => .neg e | .neg e => .pos e
def actLetter : Letter → List Nat → List Nat | .pos e, s => actPos e s | .neg e, s => actNeg e s
def ValidWord (w : List Letter) : Prop := ∀ a ∈ w, a.isValid
def evalWord : List Letter → List Nat → List Nat | [], s => s | a :: ws, s => evalWord ws (actLetter a s)
def invWord (w : List Letter) : List Letter := (w.map invLetter).reverse
def shiftWord (k : Nat) : List Letter := List.replicate k (.neg 1)

noncomputable def letterHomeo : Letter → Homeo0
  | .pos e => genHomeo e
  | .neg e => (genHomeo e).inv

noncomputable def evalWordReal : List Letter → Homeo0
  | [] => Homeo0.idH
  | a :: ws => (letterHomeo a).comp (evalWordReal ws)

theorem evalWordReal_append (u v : List Letter) :
    evalWordReal (u ++ v) = (evalWordReal u).comp (evalWordReal v) := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    simp only [List.cons_append, evalWordReal, ih]
    cases evalWordReal us; cases evalWordReal v; cases letterHomeo a; rfl

theorem evalWordReal_invWord (w : List Letter) :
    evalWordReal (invWord w) = (evalWordReal w).inv := by
  induction w with
  | nil => apply Homeo0.ext; intro x; rfl
  | cons a ws ih =>
    have h1 : invWord (a :: ws) = invWord ws ++ [invLetter a] := by
      simp only [invWord, List.map_cons, List.reverse_cons]
    rw [h1, evalWordReal_append, ih]
    apply Homeo0.ext; intro x
    cases a <;> rfl

theorem evalWord_valid {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    ValidStack (evalWord w s) := by
  induction w generalizing s with
  | nil => exact hv
  | cons a ws ih =>
    have ha : a.isValid := hw a (by simp)
    have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
    cases a with
    | pos e => exact ih hws (actPos_valid ha hv)
    | neg e => exact ih hws (actNeg_valid ha hv)

theorem embedStack_evalWord {w : List Letter} (hw : ValidWord w) {s : List Nat} (hv : ValidStack s) :
    embedStack (evalWord w s) = (evalWordReal w).fwd (embedStack s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a ws ih =>
    have ha : a.isValid := hw a (by simp)
    have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
    simp only [evalWord, evalWordReal, Homeo0.comp]
    cases a with
    | pos e =>
      have he : 0 < e := ha
      simp only [actLetter, letterHomeo]; rw [ih hws (actPos_valid he hv), embedStack_actPos he hv]
    | neg e =>
      have he : 0 < e := ha
      simp only [actLetter, letterHomeo]; rw [ih hws (actNeg_valid he hv), embedStack_actNeg he hv]; rfl

theorem validWord_append {u v : List Letter} (hu : ValidWord u) (hv : ValidWord v) : ValidWord (u ++ v) := by
  intro a ha; rcases List.mem_append.mp ha with h | h; exact hu a h; exact hv a h

theorem validWord_invWord {w : List Letter} (hw : ValidWord w) : ValidWord (invWord w) := by
  intro a ha
  unfold invWord at ha; rw [List.mem_reverse, List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩
  have := hw b hb; cases b <;> exact this

-- Exact `PrefixAlt/Rank.md` Bound Automaton & Real High-Ray Soundness!

abbrev BoundFn := Nat × Nat
def evalBound (f : BoundFn) (h : Nat) : Nat := if h < f.2 then f.1 else max f.1 h
def compBound (f g : BoundFn) : BoundFn := (evalBound g f.1, max f.2 g.2)
def idBound : BoundFn := (0, 0)
def letterBound : Letter → BoundFn | .pos e => (e, 0) | .neg e => (0, e)
def wordBound : List Letter → BoundFn | [] => idBound | a :: ws => compBound (letterBound a) (wordBound ws)
def maxIdx : List Letter → Nat | [] => 0 | a :: ws => max a.idx (maxIdx ws)
def allocBetaRank (w : List Letter) : Nat := (wordBound (invWord w)).1 + 1
def allocLNRank (u : List Letter) : Nat := (wordBound u).1 + 1
def allocMaxTs (w : List Letter) : Nat := maxIdx w + 1

theorem evalBound_zero (f : BoundFn) : evalBound f 0 = f.1 := by
  rcases f with ⟨a, b⟩; simp only [evalBound]; split <;> omega

theorem F_comp_exact (f g : BoundFn) (h : Nat) :
    evalBound (compBound f g) h = evalBound g (evalBound f h) := by
  rcases f with ⟨a, b⟩; rcases g with ⟨c, d⟩; simp only [compBound, evalBound]
  by_cases h1 : h < b <;> by_cases h3 : a < d <;> by_cases h4 : max a h < d <;>
    by_cases h5 : h < max b d <;> simp only [h1, h3, h4, h5, ↓reduceIte] <;> omega

theorem wordBound_fst_le_maxIdx (w : List Letter) : (wordBound w).1 ≤ maxIdx w := by
  induction w with
  | nil => simp [wordBound, idBound, maxIdx]
  | cons a ws ih =>
    simp only [wordBound, compBound, evalBound, maxIdx]
    cases a <;> (simp only [letterBound, Letter.idx]; split <;> omega)

theorem maxIdx_append (u v : List Letter) : maxIdx (u ++ v) = max (maxIdx u) (maxIdx v) := by
  induction u with | nil => simp [maxIdx] | cons a us ih => simp [maxIdx, ih, Nat.max_assoc]

theorem maxIdx_invWord (w : List Letter) : maxIdx (invWord w) = maxIdx w := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    have hinv : invWord (a :: ws) = invWord ws ++ [invLetter a] := by simp [invWord]
    rw [hinv, maxIdx_append, ih]
    have hi : (invLetter a).idx = a.idx := by cases a <;> rfl
    simp only [maxIdx, hi, Nat.max_zero]; exact Nat.max_comm _ _

/-- **Real High-Ray Visibility Bound (`[机证]`)**:
    For EVERY valid word `w`, EVERY `h : Nat`, and EVERY positive real `t ≥ c_h`,
    `(evalWordReal w).fwd t ≥ c_{F_w(h)}`! -/
theorem wordBound_real_sound {w : List Letter} (hw : ValidWord w) :
    ∀ (h : Nat) (t : PReal), (cSeq h).le t →
      (cSeq (evalBound (wordBound w) h)).le ((evalWordReal w).fwd t) := by
  induction w with
  | nil =>
    intro h t ht; simp only [wordBound, idBound, evalBound, evalWordReal, Homeo0.idH]
    split; omega; simp only [Nat.zero_max]; exact ht
  | cons a ws ih =>
    intro h t ht
    have ha : a.isValid := hw a (by simp)
    have hws : ValidWord ws := fun b hb => hw b (by simp [hb])
    simp only [wordBound, F_comp_exact, evalWordReal, Homeo0.comp]
    apply ih hws
    cases a with
    | pos e =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      simp only [letterBound, evalBound, letterHomeo, genHomeo]
      have hnot0 : ¬ h < 0 := by omega
      rw [if_neg hnot0]
      by_cases hme : m + 1 ≤ h
      · rw [Nat.max_eq_right hme]
        have h1 : (cSeq h).le (cSeq (m + 1)) := cSeq_anti_le hme
        have h2 := ((genHomeoSucc m).fwd_le_iff (cSeq h) t).mpr ht
        rwa [genHomeoSucc_fwd_low m h1] at h2
      · rw [Nat.max_eq_left (by omega)]
        have h1 : (cSeq (m + 1)).le t := PReal.le_trans (cSeq_anti_le (by omega)) ht
        have h2 := ((genHomeoSucc m).fwd_le_iff (cSeq (m + 1)) t).mpr h1
        rwa [genHomeoSucc_fwd_low m (PReal.le_refl _)] at h2
    | neg e =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      simp only [letterBound, evalBound, letterHomeo, genHomeo, Homeo0.inv]
      by_cases hhm : h < m + 1
      · rw [if_pos hhm, cSeq_zero]
        have hge : (cSeq m).le t := PReal.le_trans (cSeq_anti_le (by omega)) ht
        rw [genHomeoSucc_bwd_high m hge]
        exact PReal.lt_implies_le (PReal.lt_add_right PReal.one t)
      · rw [if_neg hhm, Nat.zero_max]
        have h1 : (cSeq h).le (cSeq (m + 1)) := cSeq_anti_le (by omega)
        have h2 := ((genHomeoSucc m).bwd_le_iff (cSeq h) t).mpr ht
        rwa [genHomeoSucc_bwd_low m h1] at h2

/-- **`PrefixAlt/Rank.md` Real High-Ray Beta Theorem (`[机证]`)**:
    For ANY valid word `w`, ANY `e > F_{w⁻¹}(0)` (in particular `allocBetaRank w` or `allocMaxTs w`),
    and **EVERY real `y ≥ 1`**, `((evalWordReal (.pos e :: w)).bwd y) = 1 + (evalWordReal w).bwd y`! -/
theorem theorem_rank_real_high_ray_beta (w : List Letter) (hw : ValidWord w) (e : Nat)
    (hguard : (wordBound (invWord w)).1 < e) :
    ∀ y : PReal, PReal.one.le y →
      (evalWordReal (.pos e :: w)).bwd y = PReal.one.add ((evalWordReal w).bwd y) := by
  intro y hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have h1 := wordBound_real_sound (validWord_invWord hw) 0 y (cSeq_zero.symm ▸ hy)
  rw [evalBound_zero, evalWordReal_invWord] at h1
  have hge : (cSeq m).le ((evalWordReal w).bwd y) := PReal.le_trans (cSeq_anti_le (by omega)) h1
  change (genHomeoSucc m).bwd ((evalWordReal w).bwd y) = PReal.one.add ((evalWordReal w).bwd y)
  exact genHomeoSucc_bwd_high m hge

/-- **`PrefixAlt/Rank.md` Real High-Ray LN Theorem (`[机证]`)**:
    For ANY valid word `u`, ANY `e > F_u(0)` (in particular `allocLNRank u` or `allocMaxTs u`),
    and **EVERY real `y ≥ 1`**, `(evalWordReal (u ++ [.neg e])).fwd y = 1 + (evalWordReal u).fwd y`! -/
theorem theorem_rank_real_high_ray_ln (u : List Letter) (hu : ValidWord u) (e : Nat)
    (hguard : (wordBound u).1 < e) :
    ∀ y : PReal, PReal.one.le y →
      (evalWordReal (u ++ [.neg e])).fwd y = PReal.one.add ((evalWordReal u).fwd y) := by
  intro y hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have h1 := wordBound_real_sound hu 0 y (cSeq_zero.symm ▸ hy)
  rw [evalBound_zero] at h1
  have hge : (cSeq m).le ((evalWordReal u).fwd y) := PReal.le_trans (cSeq_anti_le (by omega)) h1
  rw [evalWordReal_append]
  change (genHomeoSucc m).bwd ((evalWordReal u).fwd y) = PReal.one.add ((evalWordReal u).fwd y)
  exact genHomeoSucc_bwd_high m hge

/-- Conservative `maxIdx + 1` satisfies `Rank.md`'s Real High-Ray Beta & LN Theorems automatically! -/
theorem theorem_maxTs_real_high_ray_beta (w : List Letter) (hw : ValidWord w) :
    ∀ y : PReal, PReal.one.le y →
      (evalWordReal (.pos (allocMaxTs w) :: w)).bwd y = PReal.one.add ((evalWordReal w).bwd y) :=
  theorem_rank_real_high_ray_beta w hw (allocMaxTs w) (by
    unfold allocMaxTs; have := wordBound_fst_le_maxIdx (invWord w); rw [maxIdx_invWord] at this; omega)

theorem theorem_maxTs_real_high_ray_ln (u : List Letter) (hu : ValidWord u) :
    ∀ y : PReal, PReal.one.le y →
      (evalWordReal (u ++ [.neg (allocMaxTs u)])).fwd y = PReal.one.add ((evalWordReal u).fwd y) :=
  theorem_rank_real_high_ray_ln u hu (allocMaxTs u) (by
    unfold allocMaxTs; have := wordBound_fst_le_maxIdx u; omega)

/-- **`Pure-F+` Beta-Free `[w]X` Bridge (`w.lift.comp X`, left-to-right execution `[w]` then `X`)**! -/
noncomputable def betaFreeBridge (X w : Homeo0) : Homeo0 := w.lift.comp X

theorem theorem_betaFree_high_ray (X w : Homeo0) (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y) :
    ∀ y : PReal, PReal.one.le y → (betaFreeBridge X w).bwd y = PReal.one.add (w.bwd y) := by
  intro y hy
  change w.lift.bwd (X.bwd y) = PReal.one.add (w.bwd y)
  rw [hX y hy]
  unfold Homeo0.lift; dsimp only
  have hgt : PReal.one.lt (PReal.one.add y) := PReal.lt_add_right PReal.one y
  rw [dif_pos hgt]
  have hsub : PReal.sub (PReal.one.add y) PReal.one hgt = y :=
    PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm])
  rw [hsub]

/-- **`Pure-F+` Native Beta Bridge (`if w(1) ≤ 1 then X.comp w else w.lift.comp X`)**! -/
noncomputable def nativeBetaBridge (X w : Homeo0) : Homeo0 :=
  if (w.fwd PReal.one).le PReal.one then X.comp w else w.lift.comp X

theorem theorem_nativeBeta_high_ray (X w : Homeo0) (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y) :
    ∀ y : PReal, PReal.one.le y → (nativeBetaBridge X w).bwd y = PReal.one.add (w.bwd y) := by
  intro y hy; unfold nativeBetaBridge
  by_cases h : (w.fwd PReal.one).le PReal.one
  · rw [if_pos h]
    change X.bwd (w.bwd y) = PReal.one.add (w.bwd y)
    have hge1 : PReal.one.le (w.bwd y) := by
      have := (w.bwd_le_iff (w.fwd PReal.one) y).mpr (PReal.le_trans h hy)
      rwa [w.bwd_fwd] at this
    exact hX _ hge1
  · rw [if_neg h]; exact theorem_betaFree_high_ray X w hX y hy


/-! ============================================================================
    SECTION 4: Positive Continuous Function Germs (`Germ r0 t`), `FreeTerminal`
               Gluing (`uniqueSink` / `flatAtSink`), & `TGraph` Transport Lemmas
    ============================================================================ -/

/-- Continuity of a curve `f : UnitR → PReal` at a single parameter `r0 : UnitR`. -/
def ContAt (r0 : UnitR) (f : UnitR → PReal) : Prop :=
  ∀ lo hi : PReal, lo.lt (f r0) → (f r0).lt hi →
    UnitR.Around r0 (fun r => lo.lt (f r) ∧ (f r).lt hi)

theorem CurveCont.contAt {f : UnitR → PReal} (hf : CurveCont f) (r0 : UnitR) : ContAt r0 f :=
  hf r0

theorem contAt_const (r0 : UnitR) (c : PReal) : ContAt r0 (fun _ => c) :=
  curveCont_const c r0

theorem contAt_apply (F : HomeoFam) {r0 : UnitR} {f : UnitR → PReal} (hf : ContAt r0 f) :
    ContAt r0 (fun r => (F.atR r).fwd (f r)) := fun lo hi hlo hhi => by
  obtain ⟨a, b, ha, hb, hF⟩ := F.joint_cont_fwd r0 (f r0) lo hi hlo hhi
  exact UnitR.around_mono (UnitR.around_and (hf a b ha hb) hF) fun _ ⟨⟨h1, h2⟩, h3⟩ => h3 _ h1 h2

theorem contAt_addOne {r0 : UnitR} {f : UnitR → PReal} (hf : ContAt r0 f) :
    ContAt r0 (fun r => PReal.one.add (f r)) := fun lo hi hlo hhi => by
  have h1hi : PReal.one.lt hi := PReal.lt_trans (PReal.lt_add_right PReal.one (f r0)) hhi
  let hi' := PReal.sub hi PReal.one h1hi
  have hphi' : (f r0).lt hi' := by rw [PReal.lt_sub_iff, PReal.add_comm]; exact hhi
  rcases PReal.lt_trich PReal.one lo with h1lo | heq | hlo1
  · let lo' := PReal.sub lo PReal.one h1lo
    have hlo'p : lo'.lt (f r0) := by rw [PReal.sub_lt_iff, PReal.add_comm]; exact hlo
    exact UnitR.around_mono (hf lo' hi' hlo'p hphi') fun r ⟨h1, h2⟩ =>
      ⟨by rw [PReal.sub_lt_iff, PReal.add_comm] at h1; exact h1,
       by rw [PReal.lt_sub_iff, PReal.add_comm] at h2; exact h2⟩
  · obtain ⟨lo', hlo'⟩ := PReal.exists_lt (f r0)
    exact UnitR.around_mono (hf lo' hi' hlo' hphi') fun r ⟨_, h2⟩ =>
      ⟨heq ▸ PReal.lt_add_right PReal.one (f r),
       by rw [PReal.lt_sub_iff, PReal.add_comm] at h2; exact h2⟩
  · obtain ⟨lo', hlo'⟩ := PReal.exists_lt (f r0)
    exact UnitR.around_mono (hf lo' hi' hlo' hphi') fun r ⟨_, h2⟩ =>
      ⟨PReal.lt_trans hlo1 (PReal.lt_add_right PReal.one (f r)),
       by rw [PReal.lt_sub_iff, PReal.add_comm] at h2; exact h2⟩

theorem contAt_gt_around {r0 : UnitR} {f : UnitR → PReal} (hf : ContAt r0 f)
    {c : PReal} (hc : c.lt (f r0)) : UnitR.Around r0 (fun r => c.lt (f r)) := by
  obtain ⟨hi, hhi⟩ := PReal.exists_gt (f r0)
  exact UnitR.around_mono (hf c hi hc hhi) fun _ h => h.1

noncomputable def subOneOrFallback (f : UnitR → PReal) (fallback : PReal) (r : UnitR) : PReal :=
  if h : PReal.one.lt (f r) then PReal.sub (f r) PReal.one h else fallback

theorem contAt_subOne {r0 : UnitR} {f : UnitR → PReal} (hf : ContAt r0 f)
    (h1 : PReal.one.lt (f r0)) :
    ContAt r0 (subOneOrFallback f (PReal.sub (f r0) PReal.one h1)) := fun lo hi hlo hhi => by
  have hval : subOneOrFallback f (PReal.sub (f r0) PReal.one h1) r0 = PReal.sub (f r0) PReal.one h1 := by
    unfold subOneOrFallback; rw [dif_pos h1]
  rw [hval] at hlo hhi
  have hlo' : (lo.add PReal.one).lt (f r0) := (PReal.lt_sub_iff h1).mp hlo
  have hhi' : (f r0).lt (hi.add PReal.one) := (PReal.sub_lt_iff h1).mp hhi
  exact UnitR.around_mono (hf (lo.add PReal.one) (hi.add PReal.one) hlo' hhi') fun r ⟨hl, hh⟩ => by
    have h1r : PReal.one.lt (f r) := PReal.lt_trans (by rw [PReal.add_comm]; exact PReal.lt_add_right PReal.one lo) hl
    unfold subOneOrFallback; rw [dif_pos h1r]
    exact ⟨(PReal.lt_sub_iff h1r).mpr hl, (PReal.sub_lt_iff h1r).mpr hh⟩

/-- Representative of a germ at `(r0, t)`: a curve continuous at `r0` passing through `t`. -/
structure GermRep (r0 : UnitR) (t : PReal) where
  fn   : UnitR → PReal
  cont : ContAt r0 fn
  at0  : fn r0 = t

def GermEq (r0 : UnitR) {t : PReal} (a b : GermRep r0 t) : Prop :=
  UnitR.Around r0 (fun r => a.fn r = b.fn r)

theorem germEq_refl (r0 : UnitR) {t : PReal} (a : GermRep r0 t) : GermEq r0 a a :=
  let ⟨u, hu⟩ := PReal.exists_lt r0.val; let ⟨v, hv⟩ := PReal.exists_gt r0.val
  ⟨u, v, hu, hv, fun _ _ _ => rfl⟩

theorem germEq_symm {r0 : UnitR} {t : PReal} {a b : GermRep r0 t} (h : GermEq r0 a b) : GermEq r0 b a :=
  UnitR.around_mono h fun _ e => e.symm

theorem germEq_trans {r0 : UnitR} {t : PReal} {a b c : GermRep r0 t}
    (h1 : GermEq r0 a b) (h2 : GermEq r0 b c) : GermEq r0 a c :=
  UnitR.around_mono (UnitR.around_and h1 h2) fun _ ⟨e1, e2⟩ => e1.trans e2

instance germSetoid (r0 : UnitR) (t : PReal) : Setoid (GermRep r0 t) where
  r := GermEq r0
  iseqv := ⟨germEq_refl r0, fun h => germEq_symm h, fun h1 h2 => germEq_trans h1 h2⟩

/-- Exact fiber `E_v = Germ r0 t`: germs of positive continuous functions passing through `t` at `r0`. -/
def Germ (r0 : UnitR) (t : PReal) : Type := Quotient (germSetoid r0 t)

def Germ.mk {r0 : UnitR} {t : PReal} (f : UnitR → PReal) (hc : ContAt r0 f) (h0 : f r0 = t) : Germ r0 t :=
  Quotient.mk (germSetoid r0 t) ⟨f, hc, h0⟩

theorem Germ.eq_iff {r0 : UnitR} {t : PReal} {a b : GermRep r0 t} :
    (Quotient.mk (germSetoid r0 t) a : Germ r0 t) = Quotient.mk (germSetoid r0 t) b ↔ GermEq r0 a b :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

private theorem germ_cast_mk {r0 : UnitR} {t1 t2 : PReal} (he : t1 = t2)
    (f : UnitR → PReal) (hc : ContAt r0 f) (h0 : f r0 = t1) :
    (he ▸ Germ.mk f hc h0 : Germ r0 t2) = Germ.mk f hc (h0.trans he) := by
  subst he; rfl

/-- Transport a germ across a `HomeoFam` `F`: `u ↦ (r ↦ F_r(u(r)))`. -/
def germHomeo (F : HomeoFam) {r0 : UnitR} {t : PReal} :
    Germ r0 t → Germ r0 ((F.atR r0).fwd t) :=
  Quotient.lift
    (fun a => Germ.mk (fun r => (F.atR r).fwd (a.fn r)) (contAt_apply F a.cont) (congrArg (F.atR r0).fwd a.at0))
    (fun _ _ hab => Quotient.sound (UnitR.around_mono hab fun _ e => congrArg _ e))

theorem germHomeo_bwd_fwd (F : HomeoFam) {r0 : UnitR} {t : PReal} (g : Germ r0 t) :
    ((F.atR r0).bwd_fwd t ▸ germHomeo F.inv (germHomeo F g) : Germ r0 t) = g := by
  refine Quotient.inductionOn g fun a => ?_
  have h1 : germHomeo F.inv (germHomeo F (Quotient.mk (germSetoid r0 t) a)) =
      Germ.mk (fun r => (F.atR r).bwd ((F.atR r).fwd (a.fn r)))
        (contAt_apply F.inv (contAt_apply F a.cont)) (congrArg (F.atR r0).bwd (congrArg (F.atR r0).fwd a.at0)) := rfl
  rw [h1]
  have heq : (F.atR r0).bwd ((F.atR r0).fwd t) = t := (F.atR r0).bwd_fwd t
  have hcast : ∀ {t1 t2 : PReal} (he : t1 = t2) (f : UnitR → PReal) (hc : ContAt r0 f) (h0 : f r0 = t1),
      (he ▸ Germ.mk f hc h0 : Germ r0 t2) = Germ.mk f hc (h0.trans he) := by
    intro t1 t2 he; subst he; intro _ _ _; rfl
  rw [hcast heq]; apply Quotient.sound
  exact UnitR.around_mono (germEq_refl r0 a) fun r _ => (F.atR r).bwd_fwd (a.fn r)

theorem germHomeo_fwd_bwd (F : HomeoFam) {r0 : UnitR} {y : PReal} (g : Germ r0 y) :
    ((F.atR r0).fwd_bwd y ▸ germHomeo F (germHomeo F.inv g) : Germ r0 y) = g := by
  have h := germHomeo_bwd_fwd F.inv g
  exact h

/-- Transport a germ along `J(u) = 1 + u`. -/
def germAddOne {r0 : UnitR} {t : PReal} : Germ r0 t → Germ r0 (PReal.one.add t) :=
  Quotient.lift
    (fun a => Germ.mk (fun r => PReal.one.add (a.fn r)) (contAt_addOne a.cont) (congrArg PReal.one.add a.at0))
    (fun _ _ hab => Quotient.sound (UnitR.around_mono hab fun _ e => congrArg PReal.one.add e))

/-- Transport a germ along `J⁻¹(u) = u - 1` when `1 < t` (well-defined on germs since `u(r) > 1` near `r0`!). -/
noncomputable def germSubOne {r0 : UnitR} {t : PReal} (ht : PReal.one.lt t) :
    Germ r0 t → Germ r0 (PReal.sub t PReal.one ht) :=
  Quotient.lift
    (fun a =>
      have h1 : PReal.one.lt (a.fn r0) := a.at0.symm ▸ ht
      Germ.mk (subOneOrFallback a.fn (PReal.sub (a.fn r0) PReal.one h1))
        (contAt_subOne a.cont h1)
        (by unfold subOneOrFallback; rw [dif_pos h1]; apply PReal.add_cancel_left (x := PReal.one); rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, a.at0]))
    (fun a b hab => by
      have ha1 : PReal.one.lt (a.fn r0) := a.at0.symm ▸ ht
      have hgt := contAt_gt_around a.cont ha1
      apply Quotient.sound
      exact UnitR.around_mono (UnitR.around_and hab hgt) fun r ⟨heq, h1a⟩ => by
        have h1b : PReal.one.lt (b.fn r) := heq ▸ h1a
        dsimp only
        unfold subOneOrFallback; rw [dif_pos h1a, dif_pos h1b]
        apply PReal.add_cancel_left (x := PReal.one)
        rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add, heq])

private theorem preal_add_one_sub_one (t : PReal) :
    PReal.sub (PReal.one.add t) PReal.one (PReal.lt_add_right PReal.one t) = t :=
  PReal.add_cancel_left (x := PReal.one) (by
    rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add (PReal.lt_add_right PReal.one t), PReal.add_comm])

theorem germSubOne_addOne {r0 : UnitR} {t : PReal} (g : Germ r0 t) :
    (preal_add_one_sub_one t ▸
      germSubOne (PReal.lt_add_right PReal.one t) (germAddOne g) : Germ r0 t) = g := by
  refine Quotient.inductionOn g fun a => ?_
  change (preal_add_one_sub_one t ▸ Germ.mk _ _ _ : Germ r0 t) = _
  rw [germ_cast_mk]; apply Quotient.sound
  exact UnitR.around_mono (germEq_refl r0 a) fun r _ => by
    dsimp only; unfold subOneOrFallback; rw [dif_pos (PReal.lt_add_right PReal.one (a.fn r))]
    exact preal_add_one_sub_one (a.fn r)

private theorem preal_one_add_sub_one {t : PReal} (ht : PReal.one.lt t) :
    PReal.one.add (PReal.sub t PReal.one ht) = t := by
  rw [PReal.add_comm, PReal.sub_add ht]

theorem germAddOne_subOne {r0 : UnitR} {t : PReal} (ht : PReal.one.lt t) (g : Germ r0 t) :
    (preal_one_add_sub_one ht ▸ germAddOne (germSubOne ht g) : Germ r0 t) = g := by
  refine Quotient.inductionOn g fun a => ?_
  change (preal_one_add_sub_one ht ▸ Germ.mk _ _ _ : Germ r0 t) = _
  rw [germ_cast_mk]; apply Quotient.sound
  have ha1 : PReal.one.lt (a.fn r0) := a.at0.symm ▸ ht
  exact UnitR.around_mono (contAt_gt_around a.cont ha1) fun r h1r => by
    dsimp only; unfold subOneOrFallback; rw [dif_pos h1r, PReal.add_comm, PReal.sub_add h1r]

theorem germHomeo_comp (F G : HomeoFam) {r0 : UnitR} {t : PReal} (g : Germ r0 t) :
    germHomeo (F.comp G) g = germHomeo G (germHomeo F g) := by
  refine Quotient.inductionOn g fun a => rfl

theorem germHomeo_id {r0 : UnitR} {t : PReal} (g : Germ r0 t) :
    germHomeo HomeoFam.idFam g = g := by
  refine Quotient.inductionOn g fun a => rfl

/-- **Key High-Ray Bridge Germ Identity (`Germs/README.md` §2 Item 3)**:
    If `B, W : HomeoFam` satisfy `B_r⁻¹(y) = 1 + W_r⁻¹(y)` for all `y ≥ 1`, and at `r0` we have
    `y := B_{r0}(s) > 1`, then `s > 1`, `B_{r0}(s) = W_{r0}(s - 1)`, AND on germs at `(r0, s)`,
    `germHomeo B = germHomeo W ∘ germSubOne`! -/
theorem germHomeo_bridge_high {B W : HomeoFam}
    (hHR : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (B.atR r).bwd y = PReal.one.add ((W.atR r).bwd y))
    {r0 : UnitR} {s : PReal} (hy : PReal.one.lt ((B.atR r0).fwd s)) :
    ∃ (hs : PReal.one.lt s) (heq : (W.atR r0).fwd (PReal.sub s PReal.one hs) = (B.atR r0).fwd s),
      ∀ (g : Germ r0 s), (heq ▸ germHomeo W (germSubOne hs g) : Germ r0 ((B.atR r0).fwd s)) = germHomeo B g := by
  have hs_eq : s = PReal.one.add ((W.atR r0).bwd ((B.atR r0).fwd s)) := by
    have := hHR r0 ((B.atR r0).fwd s) (PReal.lt_implies_le hy)
    rwa [(B.atR r0).bwd_fwd] at this
  have hs : PReal.one.lt s := hs_eq.symm ▸ PReal.lt_add_right PReal.one _
  have hsub : PReal.sub s PReal.one hs = (W.atR r0).bwd ((B.atR r0).fwd s) :=
    PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add hs, ← hs_eq])
  have heq : (W.atR r0).fwd (PReal.sub s PReal.one hs) = (B.atR r0).fwd s := by rw [hsub, (W.atR r0).fwd_bwd]
  refine ⟨hs, heq, fun g => ?_⟩
  refine Quotient.inductionOn g fun a => ?_
  change (heq ▸ Germ.mk _ _ _ : Germ r0 ((B.atR r0).fwd s)) = _
  rw [germ_cast_mk]; apply Quotient.sound
  have ha1 : PReal.one.lt (a.fn r0) := a.at0.symm ▸ hs
  have hba1 : PReal.one.lt ((B.atR r0).fwd (a.fn r0)) := a.at0.symm ▸ hy
  have hA1 := contAt_gt_around a.cont ha1
  have hA2 := contAt_gt_around (contAt_apply B a.cont) hba1
  exact UnitR.around_mono (UnitR.around_and hA1 hA2) fun r ⟨h1r, h2r⟩ => by
    dsimp only; unfold subOneOrFallback; rw [dif_pos h1r]
    have hhr := hHR r ((B.atR r).fwd (a.fn r)) (PReal.lt_implies_le h2r)
    rw [(B.atR r).bwd_fwd] at hhr
    have hsub_r : PReal.sub (a.fn r) PReal.one h1r = (W.atR r).bwd ((B.atR r).fwd (a.fn r)) :=
      PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add h1r, ← hhr])
    rw [hsub_r, (W.atR r).fwd_bwd]

/-- **High-Ray Shift Germ Identity**:
    If `X_fam` satisfies `X_r⁻¹(y) = 1 + y` for all `y ≥ 1`, then at any `t > 1`, `germHomeo X_fam.inv = germAddOne`! -/
theorem germHomeo_invShift_high {X : HomeoFam}
    (hX : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (X.atR r).bwd y = PReal.one.add y)
    {r0 : UnitR} {t : PReal} (ht : PReal.one.lt t) :
    ∃ (heq : (X.atR r0).bwd t = PReal.one.add t),
      ∀ (g : Germ r0 t), (heq ▸ germHomeo X.inv g : Germ r0 (PReal.one.add t)) = germAddOne g := by
  have heq : (X.atR r0).bwd t = PReal.one.add t := hX r0 t (PReal.lt_implies_le ht)
  refine ⟨heq, fun g => ?_⟩
  refine Quotient.inductionOn g fun a => ?_
  change (heq ▸ Germ.mk _ _ _ : Germ r0 (PReal.one.add t)) = _
  rw [germ_cast_mk]; apply Quotient.sound
  have ha1 : PReal.one.lt (a.fn r0) := a.at0.symm ▸ ht
  exact UnitR.around_mono (contAt_gt_around a.cont ha1) fun r h1r => hX r (a.fn r) (PReal.lt_implies_le h1r)

/-! ### `FreeTerminal` Gluing Lemmas (`uniqueSink` & `flatAtSink`) -/

section FreeTerminal

variable {V : Type} {e : V → V → Prop}

def FTFunctional (e : V → V → Prop) : Prop := ∀ ⦃u v w⦄, e u v → e u w → v = w
def FTSink (e : V → V → Prop) (u : V) : Prop := ∀ v, ¬ e u v

inductive FTToward (e : V → V → Prop) (s : V) : V → Prop
  | here : FTToward e s s
  | step {u v} : e u v → FTToward e s v → FTToward e s u

inductive FTWalk (e : V → V → Prop) (s : V) : V → Prop
  | here : FTWalk e s s
  | forward {u v} : FTWalk e s u → e u v → FTWalk e s v
  | backward {u v} : FTWalk e s u → e v u → FTWalk e s v

theorem ft_pointsToSink (func : FTFunctional e) {s t : V}
    (sink : FTSink e s) (walk : FTWalk e s t) : FTToward e s t := by
  induction walk with
  | here => exact .here
  | backward _ h ih => exact .step h ih
  | forward _ h ih =>
    cases ih with
    | here => exact (sink _ h).elim
    | step h' rest => rw [func h h']; exact rest

theorem ft_uniqueSink (func : FTFunctional e) {s t : V}
    (first : FTSink e s) (last : FTSink e t) (walk : FTWalk e s t) : s = t := by
  cases ft_pointsToSink func first walk with
  | here => rfl
  | step edge _ => exact (last _ edge).elim

inductive FTLift {E : V → Type} (T : ∀ u v, e u v → E u → E v) : Sigma E → Sigma E → Prop
  | send {u v : V} (h : e u v) (x : E u) : FTLift T ⟨u, x⟩ ⟨v, T u v h x⟩

theorem ft_liftFunctional {E : V → Type} (T : ∀ u v, e u v → E u → E v) (func : FTFunctional e) :
    FTFunctional (FTLift T) := by
  intro a b c h k
  cases h with
  | send f x =>
    cases k with
    | send g => cases func f g; rfl

theorem ft_liftSink {E : V → Type} (T : ∀ u v, e u v → E u → E v) {s : V} (x : E s) (sink : FTSink e s) :
    FTSink (FTLift T) ⟨s, x⟩ := by
  intro _ step; cases step with | send h => exact sink _ h

theorem ft_flatAtSink {E : V → Type} (T : ∀ u v, e u v → E u → E v) (func : FTFunctional e)
    {s : V} (sink : FTSink e s) {x y : E s} (walk : FTWalk (FTLift T) ⟨s, x⟩ ⟨s, y⟩) : x = y := by
  have h := ft_uniqueSink (ft_liftFunctional T func) (ft_liftSink T x sink) (ft_liftSink T y sink) walk
  cases h; rfl

end FreeTerminal

/-! ### General Transport Graph (`TGraph`), `GermInvariant`, Local Replacement & Free-End Consumption -/

structure TGraph where
  V      : Type
  E      : V → Type
  Edge   : Type
  src    : Edge → V
  dst    : Edge → V
  fwd    : (e : Edge) → E (src e) → E (dst e)
  bwd    : (e : Edge) → E (dst e) → E (src e)
  bwd_fwd : ∀ e x, bwd e (fwd e x) = x
  fwd_bwd : ∀ e y, fwd e (bwd e y) = y
  isFree : V → Prop
  mark   : (v : V) → Option (E v)

inductive TWalk (G : TGraph) : G.V → G.V → Type
  | nil (v : G.V) : TWalk G v v
  | fwdStep (e : G.Edge) {w : G.V} : TWalk G (G.dst e) w → TWalk G (G.src e) w
  | bwdStep (e : G.Edge) {w : G.V} : TWalk G (G.src e) w → TWalk G (G.dst e) w

def TWalk.transport {G : TGraph} : ∀ {u v : G.V}, TWalk G u v → G.E u → G.E v
  | _, _, .nil _, x => x
  | _, _, .fwdStep e p, x => p.transport (G.fwd e x)
  | _, _, .bwdStep e p, x => p.transport (G.bwd e x)

def TWalk.append {G : TGraph} : ∀ {u v w : G.V}, TWalk G u v → TWalk G v w → TWalk G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .fwdStep e p, q => .fwdStep e (p.append q)
  | _, _, _, .bwdStep e p, q => .bwdStep e (p.append q)

def TWalk.rev {G : TGraph} : ∀ {u v : G.V}, TWalk G u v → TWalk G v u
  | _, _, .nil v => .nil v
  | _, _, .fwdStep e p => p.rev.append (.bwdStep e (.nil _))
  | _, _, .bwdStep e p => p.rev.append (.fwdStep e (.nil _))

theorem TWalk.transport_append {G : TGraph} {u v w : G.V} (p : TWalk G u v) (q : TWalk G v w) (x : G.E u) :
    (p.append q).transport x = q.transport (p.transport x) := by
  induction p with
  | nil _ => rfl
  | fwdStep e _ ih => exact ih q (G.fwd e x)
  | bwdStep e _ ih => exact ih q (G.bwd e x)

theorem TWalk.transport_rev_fwd {G : TGraph} {u v : G.V} (p : TWalk G u v) (x : G.E u) :
    p.rev.transport (p.transport x) = x := by
  induction p with
  | nil _ => rfl
  | fwdStep e p ih =>
    simp only [TWalk.rev, TWalk.transport, TWalk.transport_append]
    rw [ih (G.fwd e x), G.bwd_fwd]
  | bwdStep e p ih =>
    simp only [TWalk.rev, TWalk.transport, TWalk.transport_append]
    rw [ih (G.bwd e x), G.fwd_bwd]

theorem TWalk.transport_fwd_rev {G : TGraph} {u v : G.V} (p : TWalk G u v) (y : G.E v) :
    p.transport (p.rev.transport y) = y := by
  induction p with
  | nil _ => rfl
  | fwdStep e p ih =>
    simp only [TWalk.rev, TWalk.transport, TWalk.transport_append]
    rw [G.fwd_bwd]; exact ih y
  | bwdStep e p ih =>
    simp only [TWalk.rev, TWalk.transport, TWalk.transport_append]
    rw [G.bwd_fwd]; exact ih y

def TConn (G : TGraph) (u v : G.V) : Prop := Nonempty (TWalk G u v)

theorem TConn.refl (G : TGraph) (v : G.V) : TConn G v v := ⟨.nil v⟩
theorem TConn.symm {G : TGraph} {u v : G.V} (h : TConn G u v) : TConn G v u := let ⟨p⟩ := h; ⟨p.rev⟩
theorem TConn.trans {G : TGraph} {u v w : G.V} (h1 : TConn G u v) (h2 : TConn G v w) : TConn G u w :=
  let ⟨p⟩ := h1; let ⟨q⟩ := h2; ⟨p.append q⟩

def TConstrained (G : TGraph) (v : G.V) : Prop :=
  (∃ u, G.isFree u ∧ TConn G u v) ∨ (∃ u m, G.mark u = some m ∧ TConn G u v)

/-- **Exact `FreeRack/README.md` §3 + `Germs/README.md` §2 Invariant**:
    (1) Every free end is alone in its component;
    (2) No component has both a free end and a mark;
    (3) Every constrained component (having a free end or a mark) is flat (`loop.transport = id`);
    (4) Every walk between marks transports the start mark to the end mark. -/
structure GermInvariant (G : TGraph) : Prop where
  free_unique  : ∀ u v, G.isFree u → G.isFree v → TConn G u v → u = v
  free_no_mark : ∀ u v m, G.isFree u → G.mark v = some m → ¬ TConn G u v
  flat         : ∀ v, TConstrained G v → ∀ (p : TWalk G v v) (x : G.E v), p.transport x = x
  mark_compat  : ∀ u v mu mv, G.mark u = some mu → G.mark v = some mv → ∀ (p : TWalk G u v), p.transport mu = mv

theorem GermInvariant.walk_indep {G : TGraph} (hI : GermInvariant G) {u v : G.V}
    (hc : TConstrained G u) (p q : TWalk G u v) (x : G.E u) : p.transport x = q.transport x := by
  have hloop := hI.flat u hc (p.append q.rev) x
  rw [TWalk.transport_append] at hloop
  have h1 := congrArg q.transport hloop
  rwa [TWalk.transport_fwd_rev] at h1

private def liftWalkRep {G G' : TGraph} (f : G'.V → G.V)
    (γ : (e' : G'.Edge) → TWalk G (f (G'.src e')) (f (G'.dst e'))) :
    ∀ {u v : G'.V}, TWalk G' u v → TWalk G (f u) (f v)
  | _, _, .nil u => .nil (f u)
  | _, _, .fwdStep e' p => (γ e').append (liftWalkRep f γ p)
  | _, _, .bwdStep e' p => (γ e').rev.append (liftWalkRep f γ p)

/-- **General Theorem 1 (`FreeRack/README.md` §3 "局部替换")**:
    Any local replacement mapping vertices `f : G'.V → G.V`, fibers by bijections `R`,
    edges to commuting old walks `γ`, free ends injectively to old free ends, and marks to
    corresponding old marks PRESERVES `GermInvariant`! -/
theorem localReplacement_preserves_germInvariant {G G' : TGraph} (hI : GermInvariant G)
    (f : G'.V → G.V)
    (R : (v : G'.V) → G.E (f v) → G'.E v)
    (Rinv : (v : G'.V) → G'.E v → G.E (f v))
    (hR_Rinv : ∀ v y, R v (Rinv v y) = y)
    (γ : (e' : G'.Edge) → TWalk G (f (G'.src e')) (f (G'.dst e')))
    (hcomm : ∀ (e' : G'.Edge) (x : G.E (f (G'.src e'))),
      G'.fwd e' (R (G'.src e') x) = R (G'.dst e') ((γ e').transport x))
    (hfree_map : ∀ v, G'.isFree v → G.isFree (f v))
    (hfree_inj : ∀ u v, G'.isFree u → G'.isFree v → f u = f v → u = v)
    (hmark_map : ∀ v m', G'.mark v = some m' → ∃ m, G.mark (f v) = some m ∧ R v m = m') :
    GermInvariant G' := by
  have hcomm_bwd : ∀ (e' : G'.Edge) (y : G.E (f (G'.dst e'))),
      G'.bwd e' (R (G'.dst e') y) = R (G'.src e') ((γ e').rev.transport y) := fun e' y => by
    have h1 := hcomm e' ((γ e').rev.transport y)
    rw [TWalk.transport_fwd_rev] at h1
    have h2 := congrArg (G'.bwd e') h1
    rw [G'.bwd_fwd] at h2; exact h2.symm
  have hlift_tr : ∀ {u v : G'.V} (p : TWalk G' u v) (x : G.E (f u)),
      p.transport (R u x) = R v ((liftWalkRep f γ p).transport x) := by
    intro u v p
    induction p with
    | nil _ => intro _; rfl
    | fwdStep e' p ih =>
      intro x; simp only [TWalk.transport, liftWalkRep, TWalk.transport_append, hcomm e' x]; exact ih _
    | bwdStep e' p ih =>
      intro x; simp only [TWalk.transport, liftWalkRep, TWalk.transport_append, hcomm_bwd e' x]; exact ih _
  have hlift_conn : ∀ {u v : G'.V}, TConn G' u v → TConn G (f u) (f v) :=
    fun ⟨p⟩ => ⟨liftWalkRep f γ p⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv hconn
    exact hfree_inj u v hu hv (hI.free_unique _ _ (hfree_map u hu) (hfree_map v hv) (hlift_conn hconn))
  · intro u v m' hu hm' hconn
    obtain ⟨m, hm, _⟩ := hmark_map v m' hm'
    exact hI.free_no_mark (f u) (f v) m (hfree_map u hu) hm (hlift_conn hconn)
  · intro v hc p x
    have hcf : TConstrained G (f v) := by
      rcases hc with ⟨u, hu, hconn⟩ | ⟨u, m', hm', hconn⟩
      · exact Or.inl ⟨f u, hfree_map u hu, hlift_conn hconn⟩
      · obtain ⟨m, hm, _⟩ := hmark_map u m' hm'
        exact Or.inr ⟨f u, m, hm, hlift_conn hconn⟩
    have h1 := hlift_tr p (Rinv v x)
    rw [hR_Rinv, hI.flat (f v) hcf (liftWalkRep f γ p) (Rinv v x), hR_Rinv] at h1
    exact h1
  · intro u v mu' mv' hmu' hmv' p
    obtain ⟨mu, hmu, hRmu⟩ := hmark_map u mu' hmu'
    obtain ⟨mv, hmv, hRmv⟩ := hmark_map v mv' hmv'
    rw [← hRmu, hlift_tr p mu, hI.mark_compat (f u) (f v) mu mv hmu hmv (liftWalkRep f γ p), hRmv]

/-- Bundled existential version of `localReplacement_preserves_germInvariant`:
    eliminates duplicating case splits between `γ` and `hcomm`! -/
theorem localReplacement_exists_preserves_germInvariant {G G' : TGraph} (hI : GermInvariant G)
    (f : G'.V → G.V)
    (R : (v : G'.V) → G.E (f v) → G'.E v)
    (Rinv : (v : G'.V) → G'.E v → G.E (f v))
    (hR_Rinv : ∀ v y, R v (Rinv v y) = y)
    (hedge : ∀ (e' : G'.Edge), ∃ (p : TWalk G (f (G'.src e')) (f (G'.dst e'))),
      ∀ (x : G.E (f (G'.src e'))), G'.fwd e' (R (G'.src e') x) = R (G'.dst e') (p.transport x))
    (hfree_map : ∀ v, G'.isFree v → G.isFree (f v))
    (hfree_inj : ∀ u v, G'.isFree u → G'.isFree v → f u = f v → u = v)
    (hmark_map : ∀ v m', G'.mark v = some m' → ∃ m, G.mark (f v) = some m ∧ R v m = m') :
    GermInvariant G' :=
  localReplacement_preserves_germInvariant hI f R Rinv hR_Rinv
    (fun e' => Classical.choose (hedge e'))
    (fun e' => Classical.choose_spec (hedge e'))
    hfree_map hfree_inj hmark_map

/-- Helper: building a 1-step `TWalk` between vertices equal to `(e.src, e.dst)` with explicit transport proof. -/
theorem twalk_fwd_eq {G : TGraph} (e : G.Edge) {u v : G.V} (hu : G.src e = u) (hv : G.dst e = v) :
    ∃ p : TWalk G u v, ∀ (x : G.E (G.src e)), p.transport (hu ▸ x) = (hv ▸ G.fwd e x) := by
  subst hu; subst hv; exact ⟨.fwdStep e (.nil _), fun _ => rfl⟩

theorem twalk_bwd_eq {G : TGraph} (e : G.Edge) {u v : G.V} (hu : G.dst e = u) (hv : G.src e = v) :
    ∃ p : TWalk G u v, ∀ (x : G.E (G.dst e)), p.transport (hu ▸ x) = (hv ▸ G.bwd e x) := by
  subst hu; subst hv; exact ⟨.bwdStep e (.nil _), fun _ => rfl⟩

theorem twalk_nil_eq {G : TGraph} {u v : G.V} (h : u = v) :
    ∃ p : TWalk G u v, ∀ (x : G.E u), p.transport x = (h ▸ x) := by
  subst h; exact ⟨.nil _, fun _ => rfl⟩

theorem twalk_comp_ex {G : TGraph} {u v w : G.V}
    {f1 : G.E u → G.E v} {f2 : G.E v → G.E w}
    (h1 : ∃ p : TWalk G u v, ∀ x, p.transport x = f1 x)
    (h2 : ∃ q : TWalk G v w, ∀ y, q.transport y = f2 y) :
    ∃ pq : TWalk G u w, ∀ x, pq.transport x = f2 (f1 x) := by
  obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, fun x => by rw [TWalk.transport_append, hp, hq]⟩

def addEdgesGraph (G : TGraph) (AddEdge : Type)
    (asrc adst : AddEdge → G.V)
    (afwd : (a : AddEdge) → G.E (asrc a) → G.E (adst a))
    (abwd : (a : AddEdge) → G.E (adst a) → G.E (asrc a))
    (habwd_fwd : ∀ a x, abwd a (afwd a x) = x)
    (hafwd_bwd : ∀ a y, afwd a (abwd a y) = y)
    (consumed : G.V → Prop) : TGraph where
  V := G.V
  E := G.E
  Edge := G.Edge ⊕ AddEdge
  src := fun | .inl e => G.src e | .inr a => asrc a
  dst := fun | .inl e => G.dst e | .inr a => adst a
  fwd := fun | .inl e => G.fwd e | .inr a => afwd a
  bwd := fun | .inl e => G.bwd e | .inr a => abwd a
  bwd_fwd := fun | .inl e => G.bwd_fwd e | .inr a => habwd_fwd a
  fwd_bwd := fun | .inl e => G.fwd_bwd e | .inr a => hafwd_bwd a
  isFree := fun v => G.isFree v ∧ ¬ consumed v
  mark := G.mark

/-- **General Theorem 2 (`FreeRack/README.md` §3 + §5 "消耗自由端" via `FreeTerminal`)**:
    Adding edges `AddEdge` to a `GermInvariant` graph `G` where each added edge consumes a
    distinct free end in its source component (clearing `consumed` free ends) PRESERVES `GermInvariant`! -/
theorem consumeFreeEnds_preserves_germInvariant (G : TGraph) (hI : GermInvariant G)
    (AddEdge : Type)
    (asrc adst : AddEdge → G.V)
    (afwd : (a : AddEdge) → G.E (asrc a) → G.E (adst a))
    (abwd : (a : AddEdge) → G.E (adst a) → G.E (asrc a))
    (habwd_fwd : ∀ a x, abwd a (afwd a x) = x)
    (hafwd_bwd : ∀ a y, afwd a (abwd a y) = y)
    (consumed : G.V → Prop)
    (owner : AddEdge → G.V)
    (howner_free : ∀ a, G.isFree (owner a))
    (howner_cons : ∀ a, consumed (owner a))
    (howner_conn : ∀ a, TConn G (owner a) (asrc a))
    (howner_inj : ∀ a1 a2, owner a1 = owner a2 → a1 = a2) :
    GermInvariant (addEdgesGraph G AddEdge asrc adst afwd abwd habwd_fwd hafwd_bwd consumed) := by
  let Gplus := addEdgesGraph G AddEdge asrc adst afwd abwd habwd_fwd hafwd_bwd consumed
  let compSetoid : Setoid G.V := ⟨TConn G, ⟨TConn.refl G, fun h => TConn.symm h, fun h1 h2 => TConn.trans h1 h2⟩⟩
  let Comp := Quotient compSetoid
  let cls (v : G.V) : Comp := Quotient.mk compSetoid v
  have hcls_eq : ∀ u v, cls u = cls v ↔ TConn G u v := fun _ _ => ⟨Quotient.exact, fun h => Quotient.sound h⟩
  have hrep_ex : ∀ c : Comp, ∃ v : G.V, cls v = c := fun c => Quotient.inductionOn c fun v => ⟨v, rfl⟩
  let rep (c : Comp) : G.V := Classical.choose (hrep_ex c)
  have hrep_cls : ∀ c : Comp, cls (rep c) = c := fun c => Classical.choose_spec (hrep_ex c)
  let ce : Comp → Comp → Prop := fun c1 c2 => ∃ a : AddEdge, cls (asrc a) = c1 ∧ cls (adst a) = c2
  have hfunc : FTFunctional ce := by
    rintro c1 c2 c3 ⟨a1, hs1, hd1⟩ ⟨a2, hs2, hd2⟩
    have hconn12 : TConn G (asrc a1) (asrc a2) := (hcls_eq _ _).mp (hs1.trans hs2.symm)
    have hown : TConn G (owner a1) (owner a2) :=
      TConn.trans (howner_conn a1) (TConn.trans hconn12 (TConn.symm (howner_conn a2)))
    have heq_a : a1 = a2 := howner_inj a1 a2 (hI.free_unique _ _ (howner_free a1) (howner_free a2) hown)
    subst heq_a; exact hd1.symm.trans hd2
  have hsink_free : ∀ u, G.isFree u → ¬ consumed u → FTSink ce (cls u) := by
    intro u hfu hnc c2 ⟨a, hs, _⟩
    have hconn : TConn G u (owner a) :=
      TConn.trans ((hcls_eq _ _).mp hs.symm) (TConn.symm (howner_conn a))
    have heq := hI.free_unique u (owner a) hfu (howner_free a) hconn
    exact hnc (heq ▸ howner_cons a)
  have hsink_mark : ∀ u m, G.mark u = some m → FTSink ce (cls u) := by
    intro u m hm c2 ⟨a, hs, _⟩
    have hconn : TConn G (owner a) u :=
      TConn.trans (howner_conn a) ((hcls_eq _ _).mp hs)
    exact hI.free_no_mark (owner a) u m (howner_free a) hm hconn
  have hft_trans : ∀ {α : Type} {rel : α → α → Prop} {x y z : α},
      FTWalk rel x y → FTWalk rel y z → FTWalk rel x z := by
    intro α rel x y z w1 w2
    induction w2 with
    | here => exact w1
    | forward _ h i => exact .forward i h
    | backward _ h i => exact .backward i h
  have hlift_comp : ∀ {u v : Gplus.V}, TWalk Gplus u v → FTWalk ce (cls u) (cls v) := by
    intro u v p
    induction p with
    | nil _ => exact .here
    | fwdStep e p ih =>
      cases e with
      | inl ge =>
        have heq : cls (G.src ge) = cls (G.dst ge) := (hcls_eq _ _).mpr ⟨.fwdStep ge (.nil _)⟩
        exact heq.symm ▸ ih
      | inr a => exact hft_trans (.forward .here ⟨a, rfl, rfl⟩) ih
    | bwdStep e p ih =>
      cases e with
      | inl ge =>
        have heq : cls (G.dst ge) = cls (G.src ge) := (hcls_eq _ _).mpr ⟨.bwdStep ge (.nil _)⟩
        exact heq.symm ▸ ih
      | inr a => exact hft_trans (.backward .here ⟨a, rfl, rfl⟩) ih
  let walkInComp (u v : G.V) (h : cls u = cls v) : TWalk G u v :=
    Classical.choice ((hcls_eq u v).mp h)
  let toRep (v : G.V) (x : G.E v) : G.E (rep (cls v)) :=
    (walkInComp v (rep (cls v)) (hrep_cls (cls v)).symm).transport x
  let fromRep (v : G.V) (y : G.E (rep (cls v))) : G.E v :=
    (walkInComp v (rep (cls v)) (hrep_cls (cls v)).symm).rev.transport y
  have hfrom_to : ∀ v x, fromRep v (toRep v x) = x := fun v x => TWalk.transport_rev_fwd _ x
  let TcompOf (c1 c2 : Comp) (a : AddEdge) (ha1 : cls (asrc a) = c1) (ha2 : cls (adst a) = c2)
      (y : G.E (rep c1)) : G.E (rep c2) :=
    let x_src : G.E (asrc a) := (walkInComp (rep c1) (asrc a) ((hrep_cls c1).trans ha1.symm)).transport y
    let x_dst : G.E (adst a) := afwd a x_src
    (walkInComp (adst a) (rep c2) (ha2.trans (hrep_cls c2).symm)).transport x_dst
  have hTcompOf_eq : ∀ {c1 c2 : Comp} {a b : AddEdge}
      (ha1 : cls (asrc a) = c1) (ha2 : cls (adst a) = c2)
      (hb1 : cls (asrc b) = c1) (hb2 : cls (adst b) = c2)
      (hab : a = b) (y : G.E (rep c1)),
      TcompOf c1 c2 a ha1 ha2 y = TcompOf c1 c2 b hb1 hb2 y := by
    intro c1 c2 a b ha1 ha2 hb1 hb2 hab y; subst hab; rfl
  let Tcomp (c1 c2 : Comp) (h : ce c1 c2) (y : G.E (rep c1)) : G.E (rep c2) :=
    TcompOf c1 c2 (Classical.choose h) (Classical.choose_spec h).1 (Classical.choose_spec h).2 y
  have hconstrained_toward : ∀ {s c : Comp}, TConstrained G (rep s) → FTToward ce s c → TConstrained G (rep c) := by
    intro s c hs htw
    cases htw with
    | here => exact hs
    | step h _ =>
      rcases h with ⟨a, ha1, _⟩
      exact Or.inl ⟨owner a, howner_free a, TConn.trans (howner_conn a) ((hcls_eq _ _).mp (ha1.trans (hrep_cls _).symm))⟩
  have hcon_of_cls : ∀ {u : G.V}, TConstrained G (rep (cls u)) → TConstrained G u := by
    intro u hcu
    have hc : TConn G (rep (cls u)) u := (hcls_eq _ _).mp (hrep_cls (cls u))
    rcases hcu with ⟨w, hw, hcw⟩ | ⟨w, m, hmw, hcw⟩
    · exact Or.inl ⟨w, hw, TConn.trans hcw hc⟩
    · exact Or.inr ⟨w, m, hmw, TConn.trans hcw hc⟩
  have hsig_eq : ∀ {c1 c2 : Comp} (hc : c1 = c2) {y1 : G.E (rep c1)} {y2 : G.E (rep c2)},
      (hc ▸ y1 : G.E (rep c2)) = y2 → (⟨c1, y1⟩ : Sigma (fun c => G.E (rep c))) = ⟨c2, y2⟩ := by
    intro c1 c2 hc; subst hc; intro _ _ h; cases h; rfl
  have hcast_walk_transport : ∀ {c1 c2 : Comp} (hc : c1 = c2) (u : G.V)
      (h1 : cls u = c1) (h2 : cls u = c2) (x : G.E u),
      (hc ▸ (walkInComp u (rep c1) (h1.trans (hrep_cls c1).symm)).transport x : G.E (rep c2)) =
      (walkInComp u (rep c2) (h2.trans (hrep_cls c2).symm)).transport x := by
    intro c1 c2 hc; subst hc; intro _ _ _ _; rfl
  have hlift_fiber : ∀ {s : Comp} (hsink : FTSink ce s) (hscon : TConstrained G (rep s))
      {u v : Gplus.V} (p : TWalk Gplus u v) (hsu : FTWalk ce s (cls u)) (x : G.E u),
      FTWalk (FTLift Tcomp) ⟨cls u, toRep u x⟩ ⟨cls v, toRep v (p.transport x)⟩ := by
    intro s hsink hscon u v p
    induction p with
    | nil u => intro _ _; exact .here
    | fwdStep e p ih =>
      intro hsu x
      have hcon_u : TConstrained G (rep (cls (Gplus.src e))) :=
        hconstrained_toward hscon (ft_pointsToSink hfunc hsink hsu)
      cases e with
      | inl ge =>
        have hcls_e : cls (G.src ge) = cls (G.dst ge) := (hcls_eq _ _).mpr ⟨.fwdStep ge (.nil _)⟩
        have hsu' : FTWalk ce s (cls (G.dst ge)) := hcls_e ▸ hsu
        have hrec := ih hsu' (G.fwd ge x)
        have hcon_src : TConstrained G (G.src ge) := hcon_of_cls hcon_u
        have hcoord : (⟨cls (G.src ge), toRep (G.src ge) x⟩ : Sigma (fun c => G.E (rep c))) =
                      ⟨cls (G.dst ge), toRep (G.dst ge) (G.fwd ge x)⟩ := by
          apply hsig_eq hcls_e
          rw [hcast_walk_transport hcls_e (G.src ge) rfl hcls_e x]
          dsimp only [toRep]
          exact hI.walk_indep hcon_src
            (walkInComp (G.src ge) (rep (cls (G.dst ge))) (hcls_e.trans (hrep_cls (cls (G.dst ge))).symm))
            (TWalk.fwdStep ge (walkInComp (G.dst ge) (rep (cls (G.dst ge))) (hrep_cls (cls (G.dst ge))).symm)) x
        exact hcoord.symm ▸ hrec
      | inr a =>
        have hstep : ce (cls (asrc a)) (cls (adst a)) := ⟨a, rfl, rfl⟩
        have hsu' : FTWalk ce s (cls (adst a)) := .forward hsu hstep
        have hcon_dst : TConstrained G (rep (cls (adst a))) :=
          hconstrained_toward hscon (ft_pointsToSink hfunc hsink hsu')
        have hrec := ih hsu' (afwd a x)
        have ha_eq : Classical.choose hstep = a := by
          have hspec := Classical.choose_spec hstep
          have hconn : TConn G (asrc (Classical.choose hstep)) (asrc a) := (hcls_eq _ _).mp hspec.1
          exact howner_inj _ _ (hI.free_unique _ _ (howner_free _) (howner_free _)
            (TConn.trans (howner_conn _) (TConn.trans hconn (TConn.symm (howner_conn _)))))
        have hT_eq : Tcomp (cls (asrc a)) (cls (adst a)) hstep (toRep (asrc a) x) = toRep (adst a) (afwd a x) := by
          dsimp only [Tcomp]
          rw [hTcompOf_eq (Classical.choose_spec hstep).1 (Classical.choose_spec hstep).2 rfl rfl ha_eq]
          dsimp only [TcompOf]
          have hx_eq : (walkInComp (rep (cls (asrc a))) (asrc a) ((hrep_cls (cls (asrc a))).trans rfl)).transport (toRep (asrc a) x) = x := by
            have hloop := hI.flat (asrc a) (hcon_of_cls hcon_u)
              ((walkInComp (asrc a) (rep (cls (asrc a))) (hrep_cls (cls (asrc a))).symm).append
                (walkInComp (rep (cls (asrc a))) (asrc a) ((hrep_cls (cls (asrc a))).trans rfl))) x
            rwa [TWalk.transport_append] at hloop
          rw [hx_eq]
        have h1 : FTWalk (FTLift Tcomp) ⟨cls (asrc a), toRep (asrc a) x⟩
            ⟨cls (adst a), Tcomp (cls (asrc a)) (cls (adst a)) hstep (toRep (asrc a) x)⟩ :=
          .forward .here (@FTLift.send Comp ce (fun c => G.E (rep c)) Tcomp _ _ hstep (toRep (asrc a) x))
        rw [hT_eq] at h1
        exact hft_trans h1 hrec
    | bwdStep e p ih =>
      intro hsu x
      have hcon_u : TConstrained G (rep (cls (Gplus.dst e))) :=
        hconstrained_toward hscon (ft_pointsToSink hfunc hsink hsu)
      cases e with
      | inl ge =>
        have hcls_e : cls (G.dst ge) = cls (G.src ge) := (hcls_eq _ _).mpr ⟨.bwdStep ge (.nil _)⟩
        have hsu' : FTWalk ce s (cls (G.src ge)) := hcls_e ▸ hsu
        have hrec := ih hsu' (G.bwd ge x)
        have hcon_dst : TConstrained G (G.dst ge) := hcon_of_cls hcon_u
        have hcoord : (⟨cls (G.dst ge), toRep (G.dst ge) x⟩ : Sigma (fun c => G.E (rep c))) =
                      ⟨cls (G.src ge), toRep (G.src ge) (G.bwd ge x)⟩ := by
          apply hsig_eq hcls_e
          rw [hcast_walk_transport hcls_e (G.dst ge) rfl hcls_e x]
          dsimp only [toRep]
          exact hI.walk_indep hcon_dst
            (walkInComp (G.dst ge) (rep (cls (G.src ge))) (hcls_e.trans (hrep_cls (cls (G.src ge))).symm))
            (TWalk.bwdStep ge (walkInComp (G.src ge) (rep (cls (G.src ge))) (hrep_cls (cls (G.src ge))).symm)) x
        exact hcoord.symm ▸ hrec
      | inr a =>
        have hstep : ce (cls (asrc a)) (cls (adst a)) := ⟨a, rfl, rfl⟩
        have hsu' : FTWalk ce s (cls (asrc a)) := .backward hsu hstep
        have hcon_src : TConstrained G (rep (cls (asrc a))) :=
          hconstrained_toward hscon (ft_pointsToSink hfunc hsink hsu')
        have hrec := ih hsu' (abwd a x)
        have ha_eq : Classical.choose hstep = a := by
          have hspec := Classical.choose_spec hstep
          have hconn : TConn G (asrc (Classical.choose hstep)) (asrc a) := (hcls_eq _ _).mp hspec.1
          exact howner_inj _ _ (hI.free_unique _ _ (howner_free _) (howner_free _)
            (TConn.trans (howner_conn _) (TConn.trans hconn (TConn.symm (howner_conn _)))))
        have hT_eq : Tcomp (cls (asrc a)) (cls (adst a)) hstep (toRep (asrc a) (abwd a x)) = toRep (adst a) x := by
          dsimp only [Tcomp]
          rw [hTcompOf_eq (Classical.choose_spec hstep).1 (Classical.choose_spec hstep).2 rfl rfl ha_eq]
          dsimp only [TcompOf]
          have hx_eq : (walkInComp (rep (cls (asrc a))) (asrc a) ((hrep_cls (cls (asrc a))).trans rfl)).transport (toRep (asrc a) (abwd a x)) = abwd a x := by
            have hloop := hI.flat (asrc a) (hcon_of_cls hcon_src)
              ((walkInComp (asrc a) (rep (cls (asrc a))) (hrep_cls (cls (asrc a))).symm).append
                (walkInComp (rep (cls (asrc a))) (asrc a) ((hrep_cls (cls (asrc a))).trans rfl))) (abwd a x)
            rwa [TWalk.transport_append] at hloop
          rw [hx_eq, hafwd_bwd]
        have h1 : FTWalk (FTLift Tcomp)
            ⟨cls (adst a), Tcomp (cls (asrc a)) (cls (adst a)) hstep (toRep (asrc a) (abwd a x))⟩
            ⟨cls (asrc a), toRep (asrc a) (abwd a x)⟩ :=
          .backward .here (@FTLift.send Comp ce (fun c => G.E (rep c)) Tcomp _ _ hstep (toRep (asrc a) (abwd a x)))
        rw [hT_eq] at h1
        exact hft_trans h1 hrec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v ⟨hfu, hncu⟩ ⟨hfv, hncv⟩ ⟨p⟩
    have hcls_uv : cls u = cls v := ft_uniqueSink hfunc (hsink_free u hfu hncu) (hsink_free v hfv hncv) (hlift_comp p)
    exact hI.free_unique u v hfu hfv ((hcls_eq u v).mp hcls_uv)
  · intro u v m ⟨hfu, hncu⟩ hm ⟨p⟩
    have hcls_uv : cls u = cls v := ft_uniqueSink hfunc (hsink_free u hfu hncu) (hsink_mark v m hm) (hlift_comp p)
    exact hI.free_no_mark u v m hfu hm ((hcls_eq u v).mp hcls_uv)
  · intro v hc p x
    have hsink_ex : ∃ u : Gplus.V, FTSink ce (cls u) ∧ TConstrained G (rep (cls u)) ∧ Nonempty (TWalk Gplus u v) := by
      rcases hc with ⟨u, ⟨hfu, hncu⟩, ⟨q⟩⟩ | ⟨u, m, hm, ⟨q⟩⟩
      · exact ⟨u, hsink_free u hfu hncu, Or.inl ⟨u, hfu, (hcls_eq _ _).mp (hrep_cls (cls u)).symm⟩, ⟨q⟩⟩
      · exact ⟨u, hsink_mark u m hm, Or.inr ⟨u, m, hm, (hcls_eq _ _).mp (hrep_cls (cls u)).symm⟩, ⟨q⟩⟩
    obtain ⟨u, hsink, hscon, ⟨q⟩⟩ := hsink_ex
    let y0 : G.E u := q.rev.transport x
    have hq_loop : (q.append (p.append q.rev)).transport y0 = y0 := by
      have hw := hlift_fiber hsink hscon (q.append (p.append q.rev)) .here y0
      have heq_rep := ft_flatAtSink Tcomp hfunc hsink hw
      have h1 := congrArg (fromRep u) heq_rep
      rw [hfrom_to, hfrom_to] at h1; exact h1.symm
    rw [TWalk.transport_append, TWalk.transport_append] at hq_loop
    have hqx : q.transport y0 = x := TWalk.transport_fwd_rev q x
    rw [hqx] at hq_loop
    have h2 := congrArg q.transport hq_loop
    rwa [TWalk.transport_fwd_rev, hqx] at h2
  · intro u v mu mv hmu hmv p
    have hsu := hsink_mark u mu hmu
    have hsv := hsink_mark v mv hmv
    have hcls_uv : cls u = cls v := ft_uniqueSink hfunc hsu hsv (hlift_comp p)
    have hscon : TConstrained G (rep (cls u)) :=
      Or.inr ⟨u, mu, hmu, (hcls_eq _ _).mp (hrep_cls (cls u)).symm⟩
    have hw := hlift_fiber hsu hscon p .here mu
    have hflat_sig : (⟨cls u, toRep u mu⟩ : Sigma (fun c => G.E (rep c))) =
                     ⟨cls v, toRep v (p.transport mu)⟩ := by
      have h1 : ∀ {c1 c2 : Comp} (hc : c1 = c2) (y1 : G.E (rep c1)) (y2 : G.E (rep c2)),
          FTSink ce c1 → FTWalk (FTLift Tcomp) ⟨c1, y1⟩ ⟨c2, y2⟩ →
          (⟨c1, y1⟩ : Sigma (fun c => G.E (rep c))) = ⟨c2, y2⟩ := by
        intro c1 c2 hc; subst hc; intro y1 y2 hs1 hw'
        have := ft_flatAtSink Tcomp hfunc hs1 hw'; subst this; rfl
      exact h1 hcls_uv (toRep u mu) (toRep v (p.transport mu)) hsu hw
    have hmark_sig : (⟨cls u, toRep u mu⟩ : Sigma (fun c => G.E (rep c))) =
                     ⟨cls v, toRep v mv⟩ := by
      apply hsig_eq hcls_uv
      rw [hcast_walk_transport hcls_uv u rfl hcls_uv mu]
      dsimp only [toRep]
      have h1 := hI.mark_compat u v mu mv hmu hmv
        ((walkInComp u (rep (cls v)) (hcls_uv.trans (hrep_cls (cls v)).symm)).append
          (walkInComp v (rep (cls v)) (hrep_cls (cls v)).symm).rev)
      rw [TWalk.transport_append] at h1
      have h2 := congrArg (walkInComp v (rep (cls v)) (hrep_cls (cls v)).symm).transport h1
      rwa [TWalk.transport_fwd_rev] at h2
    have hsame : (⟨cls v, toRep v (p.transport mu)⟩ : Sigma (fun c => G.E (rep c))) = ⟨cls v, toRep v mv⟩ :=
      hflat_sig.symm.trans hmark_sig
    have h3 : toRep v (p.transport mu) = toRep v mv := eq_of_heq (Sigma.mk.inj hsame).2
    have h4 := congrArg (fromRep v) h3
    rwa [hfrom_to, hfrom_to] at h4


/-! ============================================================================
    SECTION 5A: Raw-AST `UTLC`, 10-Tag / 25-Rule Concrete `OpNet` Machine,
                Parameterized `NetAlg`, & All 4 Concrete High-Ray Evaluators
                (`Pure-F+` Beta-Free `[w]X`, Native Beta, `Rank.md`, `max_ts + 1`)
    ============================================================================ -/

inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.size : UTLC → Nat
  | .var _ => 1
  | .lam b => b.size + 1
  | .app f a => f.size + a.size + 1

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

inductive Rule25 where
  | eraPos_app | eraPos_frc | eraPos_nfrcNeg | eraPos_eraNeg | eraPos_dupNeg
  | lam_eraNeg | lapp_eraNeg | nfrcPos_eraNeg | dupPos_eraNeg
  | lapp_app | lapp_frc | lapp_nfrcNeg | lam_frc | nfrcPos_nfrcNeg
  | lam_nfrcNeg | nfrcPos_app | nfrcPos_frc | nfrcPos_dupNeg | dupPos_frc | dupPos_nfrcNeg
  | lam_app
  | dupPos_dupNeg | dupPos_app | lam_dupNeg | lapp_dupNeg
  deriving DecidableEq, Repr

def ruleOfPair : PosTag → NegTag → Rule25
  | .eraPos, .app => .eraPos_app | .eraPos, .frc => .eraPos_frc
  | .eraPos, .nfrcNeg => .eraPos_nfrcNeg | .eraPos, .eraNeg => .eraPos_eraNeg
  | .eraPos, .dupNeg => .eraPos_dupNeg | .lam, .eraNeg => .lam_eraNeg
  | .lapp, .eraNeg => .lapp_eraNeg | .nfrcPos, .eraNeg => .nfrcPos_eraNeg
  | .dupPos, .eraNeg => .dupPos_eraNeg | .lapp, .app => .lapp_app
  | .lapp, .frc => .lapp_frc | .lapp, .nfrcNeg => .lapp_nfrcNeg
  | .lam, .frc => .lam_frc | .nfrcPos, .nfrcNeg => .nfrcPos_nfrcNeg
  | .lam, .nfrcNeg => .lam_nfrcNeg | .nfrcPos, .app => .nfrcPos_app
  | .nfrcPos, .frc => .nfrcPos_frc | .nfrcPos, .dupNeg => .nfrcPos_dupNeg
  | .dupPos, .frc => .dupPos_frc | .dupPos, .nfrcNeg => .dupPos_nfrcNeg
  | .lam, .app => .lam_app | .dupPos, .dupNeg => .dupPos_dupNeg
  | .dupPos, .app => .dupPos_app | .lam, .dupNeg => .lam_dupNeg
  | .lapp, .dupNeg => .lapp_dupNeg

def pairOfRule : Rule25 → PosTag × NegTag
  | .eraPos_app => (.eraPos, .app) | .eraPos_frc => (.eraPos, .frc)
  | .eraPos_nfrcNeg => (.eraPos, .nfrcNeg) | .eraPos_eraNeg => (.eraPos, .eraNeg)
  | .eraPos_dupNeg => (.eraPos, .dupNeg) | .lam_eraNeg => (.lam, .eraNeg)
  | .lapp_eraNeg => (.lapp, .eraNeg) | .nfrcPos_eraNeg => (.nfrcPos, .eraNeg)
  | .dupPos_eraNeg => (.dupPos, .eraNeg) | .lapp_app => (.lapp, .app)
  | .lapp_frc => (.lapp, .frc) | .lapp_nfrcNeg => (.lapp, .nfrcNeg)
  | .lam_frc => (.lam, .frc) | .nfrcPos_nfrcNeg => (.nfrcPos, .nfrcNeg)
  | .lam_nfrcNeg => (.lam, .nfrcNeg) | .nfrcPos_app => (.nfrcPos, .app)
  | .nfrcPos_frc => (.nfrcPos, .frc) | .nfrcPos_dupNeg => (.nfrcPos, .dupNeg)
  | .dupPos_frc => (.dupPos, .frc) | .dupPos_nfrcNeg => (.dupPos, .nfrcNeg)
  | .lam_app => (.lam, .app) | .dupPos_dupNeg => (.dupPos, .dupNeg)
  | .dupPos_app => (.dupPos, .app) | .lam_dupNeg => (.lam, .dupNeg)
  | .lapp_dupNeg => (.lapp, .dupNeg)

theorem theorem_25rule_bijection :
    (∀ p n, pairOfRule (ruleOfPair p n) = (p, n)) ∧
    (∀ r, ruleOfPair (pairOfRule r).1 (pairOfRule r).2 = r) :=
  ⟨fun p n => by cases p <;> cases n <;> rfl, fun r => by cases r <;> rfl⟩

def isCoreTag : NodeTag → Prop
  | .posTag .lam | .posTag .eraPos | .posTag .dupPos
  | .negTag .app | .negTag .eraNeg | .negTag .dupNeg => True
  | _ => False

def pushRefl (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a = b then bs else a :: b :: bs

def reduceRefl (l : List Nat) : List Nat := l.foldr pushRefl []
def conjRefl (H L : List Nat) : List Nat := reduceRefl (H ++ L ++ H.reverse)

inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  | sock (sid : Nat)
  deriving DecidableEq, Repr

/-- Semantic algebra parameterizing the concrete 25-rule `OpNet` machine. -/
structure NetAlg where
  W          : Type
  P          : Type
  idW        : W
  compW      : W → W → W
  invW       : W → W
  shiftW     : Nat → W
  initPt     : P
  actPt      : W → P → P
  invActPt   : W → P → P
  lnPt       : W → P → P
  cmpPt      : P → P → TriSign
  betaBridge : Nat → W → W

structure AlgNode (A : NetAlg) where
  id      : Nat
  tag     : NodeTag
  fanId   : Nat
  fanPt   : A.P
  reflKey : List Nat

structure AlgWire (A : NetAlg) where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : A.W

structure AlgNet (A : NetAlg) where
  nodes      : List (AlgNode A)
  wires      : List (AlgWire A)
  nextId     : Nat
  nextFanId  : Nat
  eventClock : Nat

def findAlgNode {A : NetAlg} (nodes : List (AlgNode A)) (nid : Nat) : Option (AlgNode A) :=
  nodes.find? (fun nd => nd.id == nid)

/-- Topological signature of a net (all discrete data: node IDs, tags, fanIds, reflKeys, wire endpoints). -/
structure TopoNode where
  id      : Nat
  tag     : NodeTag
  fanId   : Nat
  reflKey : List Nat
  deriving DecidableEq, Repr

structure TopoWire where
  src : PortEndpoint
  dst : PortEndpoint
  deriving DecidableEq, Repr

structure TopoNet where
  nodes      : List TopoNode
  wires      : List TopoWire
  nextId     : Nat
  nextFanId  : Nat
  eventClock : Nat
  deriving DecidableEq, Repr

def AlgNet.topo {A : NetAlg} (net : AlgNet A) : TopoNet where
  nodes := net.nodes.map fun nd => ⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩
  wires := net.wires.map fun w => ⟨w.src, w.dst⟩
  nextId := net.nextId
  nextFanId := net.nextFanId
  eventClock := net.eventClock

structure AlgActivePair where
  posId : Nat
  negId : Nat
  rule  : Rule25
  deriving DecidableEq, Repr

def algActivePairs {A : NetAlg} (net : AlgNet A) : List AlgActivePair :=
  net.wires.filterMap fun e =>
    match e.src, e.dst with
    | .node uid .p0, .node vid .p0 =>
      match findAlgNode net.nodes uid, findAlgNode net.nodes vid with
      | some u, some v =>
        match u.tag, v.tag with
        | .posTag pt, .negTag nt => some ⟨uid, vid, ruleOfPair pt nt⟩
        | _, _ => none
      | _, _ => none
    | _, _ => none

-- Exact `45F` raw-AST UTLC compiler `translateAlg` (producing `AlgNet A`)

inductive AlgPlug (A : NetAlg) where
  | port (ep : PortEndpoint) (w : A.W)
  | var  (dbIdx : Nat)

structure AlgCompileState (A : NetAlg) where
  nodes     : List (AlgNode A)
  wires     : List (AlgWire A)
  nextId    : Nat
  nextFanId : Nat

def AlgCompileState.addNode {A : NetAlg} (st : AlgCompileState A) (tag : NodeTag)
    (fanId : Nat) (reflKey : List Nat) : AlgCompileState A × Nat :=
  let nid := st.nextId
  let nd : AlgNode A := ⟨nid, tag, fanId, A.initPt, reflKey⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if fanId = 0 then st.nextFanId else max st.nextFanId (fanId + 1)⟩, nid)

def AlgCompileState.addWire {A : NetAlg} (st : AlgCompileState A) (src dst : PortEndpoint) (w : A.W) :
    AlgCompileState A :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesAlg {A : NetAlg} (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : AlgCompileState A) : AlgCompileState A :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0 []
    st1.addWire srcEp (.node eid .p0) A.idW
  | [(ep, k)] =>
    st.addWire srcEp ep (A.shiftW k)
  | (ep1, k1) :: rest =>
    let fid := st.nextFanId
    let (st1, dupId) := st.addNode (.negTag .dupNeg) fid [fid]
    let st2 := st1.addWire srcEp (.node dupId .p0) A.idW
    let st3 := st2.addWire (.node dupId .p1) ep1 (A.shiftW k1)
    wireVarUsesAlg (.node dupId .p2) rest st3

def compileAlgRec {A : NetAlg} (t : UTLC) (st : AlgCompileState A) :
    AlgPlug A × List (Nat × PortEndpoint × Nat) × AlgCompileState A :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0 []
    let (bodyPlug, bodyEnv, st2) := compileAlgRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep w => (bodyEnv, st2.addWire ep (.node lid .p2) w)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesAlg (.node lid .p1) boundUses st3
    (.port (.node lid .p0) A.idW, freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0 []
    let (fnPlug, fnEnv, st2) := compileAlgRec fn st1
    let (argPlug, argEnv, st3) := compileAlgRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep w => (fnEnv, st3.addWire ep (.node aid .p0) w)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep w => (argEnv, st4.addWire ep (.node aid .p1) w)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2) A.idW, env1 ++ env2, st5)

def translateAlg (A : NetAlg) (ct : ClosedTerm) : AlgNet A :=
  let st0 : AlgCompileState A := ⟨[], [], 0, 1⟩
  let res := compileAlgRec ct.term st0
  let stFinal := match res.1 with
    | .port ep w => res.2.2.addWire ep .root w
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextFanId, 0⟩

-- Socket replacement & contraction (exact 25-rule `OpNet` rewiring including ALL self-loops!)

def remapEp (oldEp newEp ep : PortEndpoint) : PortEndpoint :=
  if ep == oldEp then newEp else ep

def remapWires {A : NetAlg} (f : PortEndpoint → PortEndpoint) (ws : List (AlgWire A)) : List (AlgWire A) :=
  ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

def removeMainWire {A : NetAlg} (uid vid : Nat) (ws : List (AlgWire A)) : List (AlgWire A) :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def removeAlgNodes {A : NetAlg} (uid vid : Nat) (ns : List (AlgNode A)) : List (AlgNode A) :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

/-- Contract a single degree-2 socket `.sock sid`:
    - self-loop `s --w--> s` is dropped;
    - pair `a --w1--> s` and `s --w2--> b` is spliced to `a --(w1 · w2)--> b`. -/
def contractOneSocket {A : NetAlg} (sid : Nat) (ws : List (AlgWire A)) : List (AlgWire A) :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s then rest
    else ⟨e1.src, e2.dst, A.compW e1.weight e2.weight⟩ :: rest
  | _, _ => rest

def contractSockets4 {A : NetAlg} (ws : List (AlgWire A)) : List (AlgWire A) :=
  contractOneSocket 3 (contractOneSocket 2 (contractOneSocket 1 (contractOneSocket 0 ws)))

def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep

/-- Stage-1 local gadget BEFORE socket contraction (returns new net with sockets `0..3` + optional PN outcome). -/
def stepStage1 {A : NetAlg} (net : AlgNet A) (uid vid : Nat) : AlgNet A × Option TriSign :=
  match findAlgNode net.nodes uid, findAlgNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeAlgNodes uid vid net.nodes
    let baseWires := remapWires (detachAux4 uid vid) (removeMainWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, A.initPt, []⟩ :: ⟨e2, .posTag .eraPos, 0, A.initPt, []⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, A.idW⟩ :: ⟨.node e2 .p0, .sock 3, A.idW⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, A.initPt, []⟩ :: ⟨e2, .posTag .eraPos, 0, A.initPt, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, A.idW⟩ :: ⟨.node e2 .p0, .sock 3, A.idW⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, A.initPt, []⟩ :: ⟨e2, .negTag .eraNeg, 0, A.initPt, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, A.idW⟩ :: ⟨.sock 1, .node e2 .p0, A.idW⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, A.initPt, []⟩ :: ⟨e2, .negTag .eraNeg, 0, A.initPt, []⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, A.idW⟩ :: ⟨.sock 1, .node e2 .p0, A.idW⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := A.betaBridge net.eventClock w
      let ws := ⟨.sock 2, .sock 0, A.invW B⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      let cmp := A.cmpPt (A.actPt w u.fanPt) v.fanPt
      match cmp with
      | .eq =>
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextFanId, net.eventClock + 1⟩, some .eq)
      | ord =>
        let pHigh := (ord == .gt)
        let rkN0 := v.reflKey; let rkN1 := if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey
        let rkP0 := u.reflKey; let rkP1 := if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey
        let pN := A.invActPt w v.fanPt
        let pP := A.actPt w u.fanPt
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.fanId, pN, rkN0⟩ ::
          ⟨cn1, .negTag .dupNeg, v.fanId, pN, rkN1⟩ ::
          ⟨cp0, .posTag .dupPos, u.fanId, pP, rkP0⟩ ::
          ⟨cp1, .posTag .dupPos, u.fanId, pP, rkP1⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, A.idW⟩ :: ⟨.sock 1, .node cn1 .p0, A.idW⟩ ::
          ⟨.node cp0 .p0, .sock 2, A.idW⟩ :: ⟨.node cp1 .p0, .sock 3, A.idW⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextFanId, net.eventClock + 1⟩, some ord)
    | .posTag .dupPos, .negTag .app =>
      let pNew := A.actPt w u.fanPt
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, A.initPt, []⟩ :: ⟨a1, .negTag .app, 0, A.initPt, []⟩ ::
        ⟨fN, .negTag .dupNeg, u.fanId, pNew, u.reflKey⟩ ::
        ⟨fP, .posTag .dupPos, u.fanId, pNew, u.reflKey⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, A.idW⟩ :: ⟨.node fP .p0, .sock 3, A.idW⟩ ::
        ⟨.node fN .p1, .node a0 .p1, A.idW⟩ :: ⟨.node fN .p2, .node a1 .p1, A.idW⟩ ::
        ⟨.node a0 .p2, .node fP .p1, A.idW⟩ :: ⟨.node a1 .p2, .node fP .p2, A.idW⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextFanId, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let pNew := A.lnPt w v.fanPt
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, A.initPt, []⟩ :: ⟨l1, .posTag .lam, 0, A.initPt, []⟩ ::
        ⟨fP, .posTag .dupPos, v.fanId, pNew, v.reflKey⟩ ::
        ⟨fN, .negTag .dupNeg, v.fanId, pNew, v.reflKey⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, A.idW⟩ :: ⟨.sock 1, .node fN .p0, A.idW⟩ ::
        ⟨.node l0 .p1, .node fP .p1, A.idW⟩ :: ⟨.node l1 .p1, .node fP .p2, A.idW⟩ ::
        ⟨.node fN .p1, .node l0 .p2, A.idW⟩ :: ⟨.node fN .p2, .node l1 .p2, A.idW⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextFanId, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

/-- One complete concrete `OpNet` reduction step (Stage 1 gadget + Stage 2 socket contraction). -/
def stepAlgNet {A : NetAlg} (net : AlgNet A) (uid vid : Nat) : AlgNet A × Option TriSign :=
  let (st1, pn) := stepStage1 net uid vid
  ({ st1 with wires := contractSockets4 st1.wires }, pn)

/-- Run a finite schedule `sched : List (Nat × Nat)` and return `(finalNet, pnTrace)`. -/
def runAlgSched {A : NetAlg} (net : AlgNet A) : List (Nat × Nat) → AlgNet A × List (Option TriSign)
  | [] => (net, [])
  | (uid, vid) :: rest =>
    let (net1, pn) := stepAlgNet net uid vid
    let (netF, tr) := runAlgSched net1 rest
    (netF, pn :: tr)

-- Realizable High-Ray Algebra interface + All 4 concrete instances!

noncomputable def iterCompH (f : Homeo0) : Nat → Homeo0
  | 0 => Homeo0.idH
  | k + 1 => f.comp (iterCompH f k)

structure RealizableHighRayAlg (A : NetAlg) where
  validW : A.W → Prop
  validP : A.P → Prop
  realW  : A.W → Homeo0
  realP  : A.P → PReal
  baseX  : Homeo0
  hBaseX : ∀ y : PReal, PReal.one.le y → baseX.bwd y = PReal.one.add y
  hIdW_v : validW A.idW
  hIdW   : realW A.idW = Homeo0.idH
  hComp_v : ∀ {u v}, validW u → validW v → validW (A.compW u v)
  hComp   : ∀ {u v}, validW u → validW v → realW (A.compW u v) = (realW u).comp (realW v)
  hInv_v  : ∀ {u}, validW u → validW (A.invW u)
  hInv    : ∀ {u}, validW u → realW (A.invW u) = (realW u).inv
  hShift_v : ∀ k, validW (A.shiftW k)
  hShift   : ∀ k, realW (A.shiftW k) = iterCompH baseX.inv k
  hInitP_v : validP A.initPt
  hInitP   : realP A.initPt = PReal.one
  hAct_v   : ∀ {w p}, validW w → validP p → validP (A.actPt w p)
  hAct     : ∀ {w p}, validW w → validP p → realP (A.actPt w p) = (realW w).fwd (realP p)
  hInvAct_v : ∀ {w p}, validW w → validP p → validP (A.invActPt w p)
  hInvAct   : ∀ {w p}, validW w → validP p → realP (A.invActPt w p) = (realW w).bwd (realP p)
  hLn_v    : ∀ {w p}, validW w → validP p → validP (A.lnPt w p)
  hLn      : ∀ {w p}, validW w → validP p → realP (A.lnPt w p) = PReal.one.add ((realW w).bwd (realP p))
  hCmp     : ∀ {p1 p2}, validP p1 → validP p2 → A.cmpPt p1 p2 = cmpPReal (realP p1) (realP p2)
  hBeta_v  : ∀ ev {w}, validW w → validW (A.betaBridge ev w)
  hBeta_HR : ∀ ev {w}, validW w → ∀ y : PReal, PReal.one.le y →
      (realW (A.betaBridge ev w)).bwd y = PReal.one.add ((realW w).bwd y)

/-- Concrete Instance 1: **`Pure-F+` Beta-Free `[w]X`** (`45F` / `Germs/README.md`). -/
noncomputable def pureBetaFreeAlg : NetAlg where
  W := Homeo0; P := PReal
  idW := Homeo0.idH; compW := Homeo0.comp; invW := Homeo0.inv
  shiftW := iterCompH pureX.inv
  initPt := PReal.one
  actPt w p := w.fwd p; invActPt w p := w.bwd p
  lnPt w p := PReal.one.add (w.bwd p)
  cmpPt := cmpPReal
  betaBridge _ w := betaFreeBridge pureX w

noncomputable def pureBetaFree_realizable : RealizableHighRayAlg pureBetaFreeAlg where
  validW _ := True; validP _ := True
  realW := id; realP := id; baseX := pureX
  hBaseX _ hy := pureX_bwd_high hy
  hIdW_v := trivial; hIdW := rfl
  hComp_v _ _ := trivial; hComp _ _ := rfl
  hInv_v _ := trivial; hInv _ := rfl
  hShift_v _ := trivial; hShift _ := rfl
  hInitP_v := trivial; hInitP := rfl
  hAct_v _ _ := trivial; hAct _ _ := rfl
  hInvAct_v _ _ := trivial; hInvAct _ _ := rfl
  hLn_v _ _ := trivial; hLn _ _ := rfl
  hCmp _ _ := rfl
  hBeta_v _ _ _ := trivial
  hBeta_HR _ _ _ y hy := theorem_betaFree_high_ray pureX _ (fun _ => pureX_bwd_high) y hy

/-- Concrete Instance 2: **`Pure-F+` Native Beta (`wX / [w]X`)**. -/
noncomputable def pureNativeBetaAlg : NetAlg where
  W := Homeo0; P := PReal
  idW := Homeo0.idH; compW := Homeo0.comp; invW := Homeo0.inv
  shiftW := iterCompH pureX.inv
  initPt := PReal.one
  actPt w p := w.fwd p; invActPt w p := w.bwd p
  lnPt w p := PReal.one.add (w.bwd p)
  cmpPt := cmpPReal
  betaBridge _ w := nativeBetaBridge pureX w

noncomputable def pureNativeBeta_realizable : RealizableHighRayAlg pureNativeBetaAlg where
  validW _ := True; validP _ := True
  realW := id; realP := id; baseX := pureX
  hBaseX _ hy := pureX_bwd_high hy
  hIdW_v := trivial; hIdW := rfl
  hComp_v _ _ := trivial; hComp _ _ := rfl
  hInv_v _ := trivial; hInv _ := rfl
  hShift_v _ := trivial; hShift _ := rfl
  hInitP_v := trivial; hInitP := rfl
  hAct_v _ _ := trivial; hAct _ _ := rfl
  hInvAct_v _ _ := trivial; hInvAct _ _ := rfl
  hLn_v _ _ := trivial; hLn _ _ := rfl
  hCmp _ _ := rfl
  hBeta_v _ _ _ := trivial
  hBeta_HR _ _ _ y hy := theorem_nativeBeta_high_ray pureX _ (fun _ => pureX_bwd_high) y hy

/-- Concrete Instance 3: **Computable `ValidStack` + `PrefixAlt/Rank.md` Online Reuse (`e = F(0) + 1`)**! -/
def rankReuseStackAlg : NetAlg where
  W := List Letter; P := List Letter
  idW := []; compW u v := u ++ v; invW := invWord
  shiftW := shiftWord
  initPt := []
  actPt w p := p ++ w
  invActPt w p := p ++ invWord w
  lnPt w p := let u := p ++ invWord w; u ++ [.neg (allocLNRank u)]
  cmpPt p1 p2 := cmpStack (evalWord p1 [0]) (evalWord p2 [0])
  betaBridge _ w := .pos (allocBetaRank w) :: w

theorem shiftWord_valid (k : Nat) : ValidWord (shiftWord k) := by
  intro a ha; unfold shiftWord at ha
  have := List.eq_of_mem_replicate ha; subst this; exact Nat.zero_lt_one

theorem evalWordReal_shiftWord (k : Nat) : evalWordReal (shiftWord k) = iterCompH (genHomeo 1).inv k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold shiftWord at ih ⊢; rw [List.replicate_succ]; simp only [evalWordReal, iterCompH, ih]; rfl

noncomputable def rankReuseStack_realizable : RealizableHighRayAlg rankReuseStackAlg where
  validW := ValidWord; validP := ValidWord
  realW := evalWordReal
  realP u := (evalWordReal u).fwd PReal.one
  baseX := genHomeo 1
  hBaseX y hy := genHomeoSucc_bwd_high 0 (cSeq_zero.symm ▸ hy)
  hIdW_v := fun _ h => nomatch h
  hIdW := rfl
  hComp_v hu hv := validWord_append hu hv
  hComp _ _ := evalWordReal_append _ _
  hInv_v hu := validWord_invWord hu
  hInv _ := evalWordReal_invWord _
  hShift_v := shiftWord_valid
  hShift := evalWordReal_shiftWord
  hInitP_v := fun _ h => nomatch h
  hInitP := rfl
  hAct_v hw hp := validWord_append hp hw
  hAct _ _ := by dsimp only [rankReuseStackAlg]; rw [evalWordReal_append]; rfl
  hInvAct_v hw hp := validWord_append hp (validWord_invWord hw)
  hInvAct _ _ := by dsimp only [rankReuseStackAlg]; rw [evalWordReal_append, evalWordReal_invWord]; rfl
  hLn_v hw hp := validWord_append (validWord_append hp (validWord_invWord hw)) (fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; unfold Letter.isValid Letter.idx allocLNRank; exact Nat.zero_lt_succ _)
  hLn {w p} hw hp := by
    let p' : List Letter := p; let w' : List Letter := w
    change (evalWordReal ((p' ++ invWord w') ++ [Letter.neg (allocLNRank (p' ++ invWord w'))])).fwd PReal.one =
      PReal.one.add ((evalWordReal w').bwd ((evalWordReal p').fwd PReal.one))
    have hu : ValidWord (p' ++ invWord w') := validWord_append hp (validWord_invWord hw)
    rw [theorem_rank_real_high_ray_ln _ hu (allocLNRank _) (by unfold allocLNRank; omega) PReal.one (PReal.le_refl _)]
    rw [evalWordReal_append, evalWordReal_invWord]; rfl
  hCmp {p1 p2} hp1 hp2 := by
    dsimp only [rankReuseStackAlg]
    rw [embedStack_cmpStack (evalWord_valid hp1 .zero_end) (evalWord_valid hp2 .zero_end),
        embedStack_evalWord hp1 .zero_end, embedStack_evalWord hp2 .zero_end, embedStack_zero]
  hBeta_v _ _ hw a ha := by
    rcases List.mem_cons.mp ha with rfl | hm
    · unfold Letter.isValid Letter.idx allocBetaRank; exact Nat.zero_lt_succ _
    · exact hw a hm
  hBeta_HR _ _ hw y hy :=
    theorem_rank_real_high_ray_beta _ hw (allocBetaRank _) (by unfold allocBetaRank; omega) y hy

/-- Concrete Instance 4: **Computable `ValidStack` + Conservative `maxIdx + 1` (`46C`)**! -/
def maxTsStackAlg : NetAlg where
  W := List Letter; P := List Letter
  idW := []; compW u v := u ++ v; invW := invWord
  shiftW := shiftWord
  initPt := []
  actPt w p := p ++ w
  invActPt w p := p ++ invWord w
  lnPt w p := let u := p ++ invWord w; u ++ [.neg (allocMaxTs u)]
  cmpPt p1 p2 := cmpStack (evalWord p1 [0]) (evalWord p2 [0])
  betaBridge _ w := .pos (allocMaxTs w) :: w

noncomputable def maxTsStack_realizable : RealizableHighRayAlg maxTsStackAlg where
  validW := ValidWord; validP := ValidWord
  realW := evalWordReal
  realP u := (evalWordReal u).fwd PReal.one
  baseX := genHomeo 1
  hBaseX y hy := genHomeoSucc_bwd_high 0 (cSeq_zero.symm ▸ hy)
  hIdW_v := fun _ h => nomatch h
  hIdW := rfl
  hComp_v hu hv := validWord_append hu hv
  hComp _ _ := evalWordReal_append _ _
  hInv_v hu := validWord_invWord hu
  hInv _ := evalWordReal_invWord _
  hShift_v := shiftWord_valid
  hShift := evalWordReal_shiftWord
  hInitP_v := fun _ h => nomatch h
  hInitP := rfl
  hAct_v hw hp := validWord_append hp hw
  hAct _ _ := by dsimp only [maxTsStackAlg]; rw [evalWordReal_append]; rfl
  hInvAct_v hw hp := validWord_append hp (validWord_invWord hw)
  hInvAct _ _ := by dsimp only [maxTsStackAlg]; rw [evalWordReal_append, evalWordReal_invWord]; rfl
  hLn_v hw hp := validWord_append (validWord_append hp (validWord_invWord hw)) (fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; unfold Letter.isValid Letter.idx allocMaxTs; exact Nat.zero_lt_succ _)
  hLn {w p} hw hp := by
    let p' : List Letter := p; let w' : List Letter := w
    change (evalWordReal ((p' ++ invWord w') ++ [Letter.neg (allocMaxTs (p' ++ invWord w'))])).fwd PReal.one =
      PReal.one.add ((evalWordReal w').bwd ((evalWordReal p').fwd PReal.one))
    have hu : ValidWord (p' ++ invWord w') := validWord_append hp (validWord_invWord hw)
    rw [theorem_maxTs_real_high_ray_ln _ hu PReal.one (PReal.le_refl _)]
    rw [evalWordReal_append, evalWordReal_invWord]; rfl
  hCmp {p1 p2} hp1 hp2 := by
    dsimp only [maxTsStackAlg]
    rw [embedStack_cmpStack (evalWord_valid hp1 .zero_end) (evalWord_valid hp2 .zero_end),
        embedStack_evalWord hp1 .zero_end, embedStack_evalWord hp2 .zero_end, embedStack_zero]
  hBeta_v _ _ hw a ha := by
    rcases List.mem_cons.mp ha with rfl | hm
    · unfold Letter.isValid Letter.idx allocMaxTs; exact Nat.zero_lt_succ _
    · exact hw a hm
  hBeta_HR _ _ hw y hy := theorem_maxTs_real_high_ray_beta _ hw y hy


/-! ============================================================================
    SECTION 5B-1: Tail-Supported String Algebra (`TailS`), Homotopy Net (`FamNet`),
                  Expanded Germ Graph (`expandedGraph`), Socket Contraction, & PN Rigidity
    ============================================================================ -/

abbrev TailS := PReal → List Bool

def TailValid (t : PReal) (S : TailS) : Prop := ∀ x : PReal, x.lt t → S x = []

def emptyTail : TailS := fun _ => []

theorem emptyTail_valid (t : PReal) : TailValid t emptyTail := fun _ _ => rfl

noncomputable def pushTail (f : Homeo0) (t : PReal) (S : TailS) : TailS :=
  fun y => if (f.fwd t).le y then S (f.bwd y) else []

theorem pushTail_valid (f : Homeo0) (t : PReal) (S : TailS) : TailValid (f.fwd t) (pushTail f t S) := by
  intro y hy; unfold pushTail
  rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hy h))]

theorem pushTail_id {t : PReal} {S : TailS} (hS : TailValid t S) : pushTail Homeo0.idH t S = S := by
  funext y; unfold pushTail Homeo0.idH; dsimp only [id]
  by_cases h : t.le y
  · rw [if_pos h]
  · rw [if_neg h]
    have hlt : y.lt t := by rcases PReal.lt_trich y t with h1 | rfl | h2; exact h1; exact False.elim (h (PReal.le_refl _)); exact False.elim (h (PReal.lt_implies_le h2))
    exact (hS y hlt).symm

theorem pushTail_comp (f g : Homeo0) (t : PReal) (S : TailS) :
    pushTail (f.comp g) t S = pushTail g (f.fwd t) (pushTail f t S) := by
  funext y; unfold pushTail Homeo0.comp; dsimp only
  by_cases h : (g.fwd (f.fwd t)).le y
  · have h1 : (f.fwd t).le (g.bwd y) := by
      have := (g.bwd_le_iff (g.fwd (f.fwd t)) y).mpr h; rwa [g.bwd_fwd] at this
    simp only [h, h1, ↓reduceIte]
  · simp only [h, ↓reduceIte]

theorem pushTail_bwd_fwd (f : Homeo0) {t : PReal} {S : TailS} (hS : TailValid t S) :
    pushTail f.inv (f.fwd t) (pushTail f t S) = S := by
  rw [← pushTail_comp]
  have hid : f.comp f.inv = Homeo0.idH := Homeo0.ext fun x => f.bwd_fwd x
  rw [hid]; exact pushTail_id hS

theorem pushTail_fwd_bwd (f : Homeo0) {y : PReal} {S : TailS} (hS : TailValid y S) :
    pushTail f (f.bwd y) (pushTail f.inv y S) = S := by
  have := pushTail_bwd_fwd f.inv hS; exact this

theorem pushTail_eq_of_high {f g : Homeo0} {t : PReal} (S : TailS)
    (hft : f.fwd t = g.fwd t) (hbwd : ∀ y, (f.fwd t).le y → f.bwd y = g.bwd y) :
    pushTail f t S = pushTail g t S := by
  funext y; unfold pushTail
  by_cases h : (f.fwd t).le y
  · rw [if_pos h, ← hft, if_pos h, hbwd y h]
  · rw [if_neg h, ← hft, if_neg h]

noncomputable def pushAddOne (t : PReal) (S : TailS) : TailS :=
  fun y => if h : (PReal.one.add t).le y then
    S (PReal.sub y PReal.one (PReal.lt_of_lt_of_le (PReal.lt_add_right PReal.one t) h)) else []

theorem pushAddOne_valid (t : PReal) (S : TailS) : TailValid (PReal.one.add t) (pushAddOne t S) := by
  intro y hy; unfold pushAddOne
  rw [dif_neg (fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hy h))]

noncomputable def pushSubOne (t : PReal) (ht : PReal.one.lt t) (S : TailS) : TailS :=
  fun x => if (PReal.sub t PReal.one ht).le x then S (PReal.one.add x) else []

theorem pushSubOne_valid (t : PReal) (ht : PReal.one.lt t) (S : TailS) :
    TailValid (PReal.sub t PReal.one ht) (pushSubOne t ht S) := by
  intro x hx; unfold pushSubOne
  rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hx h))]

theorem pushSubOne_pushAddOne {t : PReal} {S : TailS} (hS : TailValid t S) :
    pushSubOne (PReal.one.add t) (PReal.lt_add_right PReal.one t) (pushAddOne t S) = S := by
  funext x; unfold pushSubOne pushAddOne
  rw [preal_add_one_sub_one]
  by_cases h : t.le x
  · rw [if_pos h, dif_pos (PReal.add_le_add (PReal.le_refl PReal.one) h), preal_add_one_sub_one]
  · rw [if_neg h]
    have hlt : x.lt t := by rcases PReal.lt_trich x t with h1 | rfl | h2; exact h1; exact False.elim (h (PReal.le_refl _)); exact False.elim (h (PReal.lt_implies_le h2))
    exact (hS x hlt).symm

theorem pushAddOne_pushSubOne {t : PReal} (ht : PReal.one.lt t) {S : TailS} (hS : TailValid t S) :
    pushAddOne (PReal.sub t PReal.one ht) (pushSubOne t ht S) = S := by
  funext y; unfold pushAddOne pushSubOne
  by_cases h : (PReal.one.add (PReal.sub t PReal.one ht)).le y
  · rw [dif_pos h]
    have hsub : (PReal.sub t PReal.one ht).le (PReal.sub y PReal.one (PReal.lt_of_lt_of_le (PReal.lt_add_right PReal.one _) h)) := by
      apply PReal.not_lt_iff_le.mp; intro hlt
      have h1 := PReal.add_lt_add_left (x := PReal.one) hlt
      rw [preal_one_add_sub_one] at h1
      exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le h1 h)
    rw [if_pos hsub, preal_one_add_sub_one]
  · rw [dif_neg h]
    rw [preal_one_add_sub_one ht] at h
    have hlt : y.lt t := by rcases PReal.lt_trich y t with h1 | rfl | h2; exact h1; exact False.elim (h (PReal.le_refl _)); exact False.elim (h (PReal.lt_implies_le h2))
    exact (hS y hlt).symm

theorem pushTail_invShift_high {X : Homeo0}
    (hX : ∀ y : PReal, PReal.one.le y → X.bwd y = PReal.one.add y)
    {t : PReal} (ht : PReal.one.lt t) (S : TailS) :
    pushTail X.inv t S = pushAddOne t S := by
  have hXt : X.bwd t = PReal.one.add t := hX t (PReal.lt_implies_le ht)
  funext y; unfold pushTail pushAddOne Homeo0.inv; dsimp only
  rw [hXt]
  by_cases h : (PReal.one.add t).le y
  · rw [if_pos h, dif_pos h]
    have h1y : PReal.one.lt y := PReal.lt_of_lt_of_le (PReal.lt_add_right PReal.one t) h
    have hsub_ge : PReal.one.le (PReal.sub y PReal.one h1y) := by
      have ht_le : t.le (PReal.sub y PReal.one h1y) := by
        apply PReal.not_lt_iff_le.mp; intro hlt
        have := PReal.add_lt_add_left (x := PReal.one) hlt
        rw [preal_one_add_sub_one h1y] at this
        exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le this h)
      exact PReal.le_trans (PReal.lt_implies_le ht) ht_le
    have hxy : X.fwd y = PReal.sub y PReal.one h1y := by
      have := hX (PReal.sub y PReal.one h1y) hsub_ge
      rw [preal_one_add_sub_one h1y] at this
      have h2 := congrArg X.fwd this
      rw [X.fwd_bwd] at h2; exact h2.symm
    rw [hxy]
  · rw [if_neg h, dif_neg h]

theorem pushTail_bridge_high {B W : Homeo0}
    (hHR : ∀ y : PReal, PReal.one.le y → B.bwd y = PReal.one.add (W.bwd y))
    {s : PReal} (hy : PReal.one.lt (B.fwd s)) (hs : PReal.one.lt s) (S : TailS) :
    pushTail B s S = pushTail W (PReal.sub s PReal.one hs) (pushSubOne s hs S) := by
  have hs_eq : s = PReal.one.add (W.bwd (B.fwd s)) := by
    have := hHR (B.fwd s) (PReal.lt_implies_le hy); rwa [B.bwd_fwd] at this
  have hsub : PReal.sub s PReal.one hs = W.bwd (B.fwd s) :=
    PReal.add_cancel_left (x := PReal.one) (by rw [PReal.add_comm PReal.one (PReal.sub _ _ _), PReal.sub_add hs, ← hs_eq])
  have hW_eq : W.fwd (PReal.sub s PReal.one hs) = B.fwd s := by rw [hsub, W.fwd_bwd]
  funext y; unfold pushTail pushSubOne
  rw [hW_eq]
  by_cases h : (B.fwd s).le y
  · have hwy : (PReal.sub s PReal.one hs).le (W.bwd y) := by
      rw [hsub]; exact (W.bwd_le_iff _ _).mpr h
    simp only [h, hwy, ↓reduceIte, hHR y (PReal.le_trans (PReal.lt_implies_le hy) h)]
  · simp only [h, ↓reduceIte]

noncomputable def consAt (p : PReal) (b : Bool) (S : TailS) : TailS :=
  fun x => if x = p then b :: S p else S x

theorem consAt_valid {t p : PReal} (hle : t.le p) (b : Bool) {S : TailS} (hS : TailValid t S) :
    TailValid t (consAt p b S) := by
  intro x hx; unfold consAt
  have hne : x ≠ p := fun h => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le (h ▸ hx) hle)
  rw [if_neg hne]; exact hS x hx

theorem consAt_ne_empty (p : PReal) (b : Bool) (S : TailS) : consAt p b S p ≠ [] := by
  unfold consAt; rw [if_pos rfl]; intro h; cases h

theorem consAt_inj {p : PReal} {b1 b2 : Bool} {S1 S2 : TailS}
    (h : consAt p b1 S1 = consAt p b2 S2) : b1 = b2 ∧ S1 = S2 := by
  have hp := congrFun h p
  unfold consAt at hp; rw [if_pos rfl, if_pos rfl] at hp
  injection hp with hb hs
  refine ⟨hb, funext fun x => ?_⟩
  by_cases hx : x = p
  · subst hx; exact hs
  · have hx' := congrFun h x; unfold consAt at hx'; rwa [if_neg hx, if_neg hx] at hx'

theorem consAt_comm {p q : PReal} (hne : p ≠ q) (b1 b2 : Bool) (S : TailS) :
    consAt p b1 (consAt q b2 S) = consAt q b2 (consAt p b1 S) := by
  funext x; unfold consAt
  by_cases hp : x = p
  · subst hp; rw [if_pos rfl, if_neg hne, if_neg hne, if_pos rfl]
  · by_cases hq : x = q
    · subst hq; rw [if_neg hp, if_pos rfl, if_pos rfl, if_neg hp]
    · rw [if_neg hp, if_neg hq, if_neg hq, if_neg hp]

theorem pushTail_consAt (f : Homeo0) {t p : PReal} (hle : t.le p) (b : Bool) (S : TailS) :
    pushTail f t (consAt p b S) = consAt (f.fwd p) b (pushTail f t S) := by
  funext y; unfold pushTail consAt; dsimp only
  by_cases hyp : y = f.fwd p
  · subst hyp
    have hft : (f.fwd t).le (f.fwd p) := (f.fwd_le_iff t p).mpr hle
    simp only [hft, f.bwd_fwd, ↓reduceIte]
  · by_cases h : (f.fwd t).le y
    · have hne : f.bwd y ≠ p := fun heq => hyp (by rw [← heq, f.fwd_bwd])
      simp only [hyp, h, hne, ↓reduceIte]
    · simp only [hyp, h, ↓reduceIte]

theorem pushAddOne_consAt {t p : PReal} (hle : t.le p) (b : Bool) (S : TailS) :
    pushAddOne t (consAt p b S) = consAt (PReal.one.add p) b (pushAddOne t S) := by
  funext y; unfold pushAddOne consAt; dsimp only
  by_cases hyp : y = PReal.one.add p
  · subst hyp
    have hle' : (PReal.one.add t).le (PReal.one.add p) := PReal.add_le_add (PReal.le_refl PReal.one) hle
    simp only [hle', preal_add_one_sub_one, ↓reduceDIte, ↓reduceIte]
  · by_cases h : (PReal.one.add t).le y
    · have hne : PReal.sub y PReal.one (PReal.lt_of_lt_of_le (PReal.lt_add_right PReal.one t) h) ≠ p :=
        fun heq => hyp (by rw [← heq, preal_one_add_sub_one])
      simp only [hyp, h, hne, ↓reduceDIte, ↓reduceIte]
    · simp only [hyp, h, ↓reduceDIte, ↓reduceIte]

noncomputable def consIf (t p : PReal) (b : Bool) (S : TailS) : TailS :=
  if t.le p then consAt p b S else S

theorem consIf_valid (t p : PReal) (b : Bool) {S : TailS} (hS : TailValid t S) :
    TailValid t (consIf t p b S) := by
  unfold consIf; split; exact consAt_valid (by assumption) b hS; exact hS

theorem pushTail_consIf (f : Homeo0) (t p : PReal) (b : Bool) (S : TailS) :
    pushTail f t (consIf t p b S) = consIf (f.fwd t) (f.fwd p) b (pushTail f t S) := by
  unfold consIf
  by_cases h : t.le p
  · have hf : (f.fwd t).le (f.fwd p) := (f.fwd_le_iff t p).mpr h
    rw [if_pos h, if_pos hf, pushTail_consAt f h b S]
  · have hnf : ¬ (f.fwd t).le (f.fwd p) := fun hf => h ((f.fwd_le_iff t p).mp hf)
    rw [if_neg h, if_neg hnf]

theorem pushAddOne_consIf (t p : PReal) (b : Bool) (S : TailS) :
    pushAddOne t (consIf t p b S) = consIf (PReal.one.add t) (PReal.one.add p) b (pushAddOne t S) := by
  unfold consIf
  by_cases h : t.le p
  · have hf : (PReal.one.add t).le (PReal.one.add p) := PReal.add_le_add (PReal.le_refl PReal.one) h
    rw [if_pos h, if_pos hf, pushAddOne_consAt h b S]
  · have hnf : ¬ (PReal.one.add t).le (PReal.one.add p) := fun hf => h (by
      apply PReal.not_lt_iff_le.mp; intro hlt
      exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le (PReal.add_lt_add_left hlt) hf))
    rw [if_neg h, if_neg hnf]

/-! ### Continuous Homotopy Net (`FamNet`) & Its Expanded Germ Graph (`expandedGraph`) -/

structure CurvePt where
  fn   : UnitR → PReal
  cont : CurveCont fn

def CurvePt.const (c : PReal) : CurvePt := ⟨fun _ => c, curveCont_const c⟩
def CurvePt.apply (F : HomeoFam) (p : CurvePt) : CurvePt := ⟨fun r => (F.atR r).fwd (p.fn r), curveCont_apply F p.cont⟩
def CurvePt.addOne (p : CurvePt) : CurvePt := ⟨fun r => PReal.one.add (p.fn r), curveCont_addOne p.cont⟩

def iterCompFam (F : HomeoFam) : Nat → HomeoFam
  | 0 => HomeoFam.idFam
  | k + 1 => F.comp (iterCompFam F k)

theorem iterCompFam_atR (F : HomeoFam) (k : Nat) (r : UnitR) :
    (iterCompFam F k).atR r = iterCompH (F.atR r) k := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [iterCompFam, HomeoFam.comp, iterCompH, ih]

structure FamNode where
  id      : Nat
  tag     : NodeTag
  fanId   : Nat
  fanPt   : CurvePt
  reflKey : List Nat

structure FamWire where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : HomeoFam

structure FamNet where
  nodes      : List FamNode
  wires      : List FamWire
  nextId     : Nat
  nextFanId  : Nat
  eventClock : Nat

def FamNet.topo (net : FamNet) : TopoNet where
  nodes := net.nodes.map fun nd => ⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩
  wires := net.wires.map fun w => ⟨w.src, w.dst⟩
  nextId := net.nextId
  nextFanId := net.nextFanId
  eventClock := net.eventClock

def findFamNode (nodes : List FamNode) (nid : Nat) : Option FamNode :=
  nodes.find? fun nd => nd.id == nid

/-- Expanded port-graph vertex `(ep, t, S)` with `TailValid t S`. -/
structure ExpV where
  ep    : PortEndpoint
  t     : PReal
  S     : TailS
  htail : TailValid t S

theorem ExpV.ext {u v : ExpV} (hep : u.ep = v.ep) (ht : u.t = v.t) (hS : u.S = v.S) : u = v := by
  cases u; cases v; simp only at hep ht hS; subst hep; subst ht; subst hS; rfl

/-- Expanded port-graph edges of a `FamNet` at parameter `r0 : UnitR`. -/
inductive ExpEdge (net : FamNet) (r0 : UnitR) where
  | wire (e : FamWire) (he : e ∈ net.wires) (t : PReal) (S : TailS) (hS : TailValid t S)
  | lamInt (nd : FamNode) (hnd : nd ∈ net.nodes) (htag : nd.tag = .posTag .lam)
      (slot : Bool) (t : PReal) (S : TailS) (hS : TailValid t S)
  | appInt (nd : FamNode) (hnd : nd ∈ net.nodes) (htag : nd.tag = .negTag .app)
      (slot : Bool) (t : PReal) (S : TailS) (hS : TailValid t S) (hgt : PReal.one.lt t)
  | fanPass (nd : FamNode) (hnd : nd ∈ net.nodes)
      (hfan : nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg)
      (slot : Bool) (t : PReal) (S : TailS) (hS : TailValid t S) (hgt : (nd.fanPt.fn r0).lt t)
  | fanPush (nd : FamNode) (hnd : nd ∈ net.nodes)
      (hfan : nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg)
      (slot : Bool) (t : PReal) (S : TailS) (hS : TailValid t S) (hle : t.le (nd.fanPt.fn r0))

def ExpEdge.src {net : FamNet} {r0 : UnitR} : ExpEdge net r0 → ExpV
  | .wire e _ t S hS => ⟨e.src, t, S, hS⟩
  | .lamInt nd _ _ _ t S hS => ⟨.node nd.id .p0, t, S, hS⟩
  | .appInt nd _ _ _ t S hS _ => ⟨.node nd.id .p0, t, S, hS⟩
  | .fanPass nd _ _ _ t S hS _ => ⟨.node nd.id .p0, t, S, hS⟩
  | .fanPush nd _ _ slot t S hS _ => ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩

noncomputable def ExpEdge.dst {net : FamNet} {r0 : UnitR} : ExpEdge net r0 → ExpV
  | .wire e _ t S _ =>
      ⟨e.dst, (e.weight.atR r0).fwd t, pushTail (e.weight.atR r0) t S, pushTail_valid _ _ _⟩
  | .lamInt nd _ _ slot t S _ =>
      ⟨.node nd.id (if slot then .p2 else .p1), PReal.one.add t, pushAddOne t S, pushAddOne_valid _ _⟩
  | .appInt nd _ _ slot t S hS _ =>
      ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩
  | .fanPass nd _ _ slot t S hS _ =>
      ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩
  | .fanPush nd _ _ slot t S hS hle =>
      ⟨.node nd.id .p0, t, consAt (nd.fanPt.fn r0) slot S, consAt_valid hle slot hS⟩

def ExpEdge.fwd {net : FamNet} {r0 : UnitR} : (e : ExpEdge net r0) → Germ r0 e.src.t → Germ r0 e.dst.t
  | .wire e _ _ _ _ => germHomeo e.weight
  | .lamInt _ _ _ _ _ _ _ => germAddOne
  | .appInt _ _ _ _ _ _ _ _ => id
  | .fanPass _ _ _ _ _ _ _ _ => id
  | .fanPush _ _ _ _ _ _ _ _ => id

noncomputable def ExpEdge.bwd {net : FamNet} {r0 : UnitR} : (e : ExpEdge net r0) → Germ r0 e.dst.t → Germ r0 e.src.t
  | .wire e _ t _ _ => fun g => ((e.weight.atR r0).bwd_fwd t ▸ germHomeo e.weight.inv g : Germ r0 t)
  | .lamInt _ _ _ _ t _ _ => fun g => (preal_add_one_sub_one t ▸ germSubOne (PReal.lt_add_right PReal.one t) g : Germ r0 t)
  | .appInt _ _ _ _ _ _ _ _ => id
  | .fanPass _ _ _ _ _ _ _ _ => id
  | .fanPush _ _ _ _ _ _ _ _ => id

theorem ExpEdge.bwd_fwd {net : FamNet} {r0 : UnitR} (e : ExpEdge net r0) (x : Germ r0 e.src.t) :
    e.bwd (e.fwd x) = x := by
  cases e with
  | wire e _ t _ _ => exact germHomeo_bwd_fwd e.weight x
  | lamInt _ _ _ _ t _ _ => exact germSubOne_addOne x
  | appInt _ _ _ _ _ _ _ _ => rfl
  | fanPass _ _ _ _ _ _ _ _ => rfl
  | fanPush _ _ _ _ _ _ _ _ => rfl

theorem ExpEdge.fwd_bwd {net : FamNet} {r0 : UnitR} (e : ExpEdge net r0) (y : Germ r0 e.dst.t) :
    e.fwd (e.bwd y) = y := by
  cases e with
  | wire e _ t _ _ =>
    dsimp only [ExpEdge.fwd, ExpEdge.bwd]
    have hcast : ∀ {a b : PReal} (he : a = b) (g : Germ r0 a),
        germHomeo e.weight (he ▸ g : Germ r0 b) =
        (congrArg (e.weight.atR r0).fwd he ▸ germHomeo e.weight g : Germ r0 ((e.weight.atR r0).fwd b)) := by
      intro a b he; subst he; intro _; rfl
    rw [hcast ((e.weight.atR r0).bwd_fwd t) (germHomeo e.weight.inv y)]
    exact germHomeo_fwd_bwd e.weight y
  | lamInt _ _ _ _ t _ _ =>
    dsimp only [ExpEdge.fwd, ExpEdge.bwd]
    have hcast : ∀ {a b : PReal} (he : a = b) (g : Germ r0 a),
        germAddOne (he ▸ g : Germ r0 b) =
        (congrArg PReal.one.add he ▸ germAddOne g : Germ r0 (PReal.one.add b)) := by
      intro a b he; subst he; intro _; rfl
    rw [hcast (preal_add_one_sub_one t) (germSubOne (PReal.lt_add_right PReal.one t) y)]
    exact germAddOne_subOne (PReal.lt_add_right PReal.one t) y
  | appInt _ _ _ _ _ _ _ _ => rfl
  | fanPass _ _ _ _ _ _ _ _ => rfl
  | fanPush _ _ _ _ _ _ _ _ => rfl

def expIsFree (net : FamNet) (v : ExpV) : Prop :=
  v.t.le PReal.one ∧ ∃ nd ∈ net.nodes,
    (nd.tag = .negTag .app ∧ (v.ep = .node nd.id .p0 ∨ v.ep = .node nd.id .p1)) ∨
    (nd.tag = .posTag .lam ∧ v.ep = .node nd.id .p2)

def expHasMark (net : FamNet) (r0 : UnitR) (v : ExpV) : Prop :=
  ∃ nd ∈ net.nodes, (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) ∧
    v.ep = .node nd.id .p0 ∧ v.t = nd.fanPt.fn r0 ∧ v.S v.t = []

noncomputable def expMark (net : FamNet) (r0 : UnitR) (v : ExpV) : Option (Germ r0 v.t) :=
  if h : expHasMark net r0 v then
    let nd := Classical.choose h
    let hspec := Classical.choose_spec h
    some (Germ.mk nd.fanPt.fn (nd.fanPt.cont r0) hspec.2.2.2.1.symm)
  else none

/-- The concrete expanded germ transport graph of a `FamNet` at parameter `r0 : UnitR`! -/
noncomputable def expandedGraph (net : FamNet) (r0 : UnitR) : TGraph where
  V := ExpV
  E v := Germ r0 v.t
  Edge := ExpEdge net r0
  src := ExpEdge.src
  dst := ExpEdge.dst
  fwd := ExpEdge.fwd
  bwd := ExpEdge.bwd
  bwd_fwd := ExpEdge.bwd_fwd
  fwd_bwd := ExpEdge.fwd_bwd
  isFree := expIsFree net
  mark := expMark net r0

/-- Well-formedness of a `FamNet` (node ID uniqueness + core tags). -/
structure FamNodesWF (net : FamNet) : Prop where
  nodup : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  core  : ∀ u ∈ net.nodes, isCoreTag u.tag
  ltNext : ∀ u ∈ net.nodes, u.id < net.nextId

theorem expMark_eq_some_of_node {net : FamNet} (hwf : FamNodesWF net) {r0 : UnitR}
    {nd : FamNode} (hnd : nd ∈ net.nodes)
    (hfan : nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg)
    {v : ExpV} (hep : v.ep = .node nd.id .p0) (ht : v.t = nd.fanPt.fn r0) (hS : v.S v.t = []) :
    expMark net r0 v = some (Germ.mk nd.fanPt.fn (nd.fanPt.cont r0) ht.symm) := by
  have hex : expHasMark net r0 v := ⟨nd, hnd, hfan, hep, ht, hS⟩
  unfold expMark; rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hid : (Classical.choose hex).id = nd.id := by
    have h1 := hspec.2.2.1.symm.trans hep; injection h1
  have heq : Classical.choose hex = nd := hwf.nodup _ hspec.1 nd hnd hid
  have hmk : ∀ (n1 n2 : FamNode) (h12 : n1 = n2) (h1 : n1.fanPt.fn r0 = v.t) (h2 : n2.fanPt.fn r0 = v.t),
      Germ.mk n1.fanPt.fn (n1.fanPt.cont r0) h1 = Germ.mk n2.fanPt.fn (n2.fanPt.cont r0) h2 := by
    intro n1 n2 h12; subst h12; intro _ _; rfl
  exact congrArg some (hmk _ _ heq hspec.2.2.2.1.symm ht.symm)

/-- **PN Rigidity Theorem (`Germs/README.md` §2 Final Step)**:
    If `expandedGraph net r0` satisfies `GermInvariant` at EVERY `r0 : UnitR`, then for ANY active
    `PN` pair `(u, v)` connected by wire `em`, the 3-way comparison `cmpPReal (W_r(p_u(r))) (p_v(r))`
    is **CONSTANT across the entire `[0, 1]` homotopy**! -/
theorem theorem_pn_rigidity_constant {net : FamNet} (hwf : FamNodesWF net)
    (hInv : ∀ r0 : UnitR, GermInvariant (expandedGraph net r0))
    {u v : FamNode} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (hutag : u.tag = .posTag .dupPos) (hvtag : v.tag = .negTag .dupNeg)
    {em : FamWire} (hem : em ∈ net.wires)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    ∀ r : UnitR,
      cmpPReal ((em.weight.atR r).fwd (u.fanPt.fn r)) (v.fanPt.fn r) =
      cmpPReal ((em.weight.atR UnitR.zero).fwd (u.fanPt.fn UnitR.zero)) (v.fanPt.fn UnitR.zero) := by
  let lhs : UnitR → PReal := fun r => (em.weight.atR r).fwd (u.fanPt.fn r)
  let rhs : UnitR → PReal := v.fanPt.fn
  have hlhs_c : CurveCont lhs := curveCont_apply em.weight u.fanPt.cont
  have hrhs_c : CurveCont rhs := v.fanPt.cont
  let ans (r : UnitR) : TriSign := cmpPReal (lhs r) (rhs r)
  have hloc : ∀ r0 : UnitR, UnitR.Around r0 (fun r => ans r = ans r0) := by
    intro r0
    rcases PReal.lt_trich (lhs r0) (rhs r0) with hlt | heq | hgt
    · have hans0 : ans r0 = .lt := by unfold ans cmpPReal; rw [if_pos hlt]
      exact UnitR.around_mono (curveCont_strict_around hlhs_c hrhs_c r0 hlt) fun r hr => by
        rw [hans0]; unfold ans cmpPReal; rw [if_pos hr]
    · have hans0 : ans r0 = .eq := by
        unfold ans cmpPReal; rw [heq, if_neg (PReal.lt_irrefl _), if_neg (PReal.lt_irrefl _)]
      -- Use `GermInvariant (expandedGraph net r0)` across wire `em` with `emptyTail`!
      let e : ExpEdge net r0 := .wire em hem (u.fanPt.fn r0) emptyTail (emptyTail_valid _)
      have hmark_u : (expandedGraph net r0).mark e.src =
          some (Germ.mk u.fanPt.fn (u.fanPt.cont r0) rfl) :=
        expMark_eq_some_of_node hwf hu (Or.inl hutag) hsrc rfl rfl
      have hdst_t : e.dst.t = v.fanPt.fn r0 := heq
      have hdst_S : e.dst.S e.dst.t = [] := by
        change pushTail (em.weight.atR r0) (u.fanPt.fn r0) emptyTail _ = []
        unfold pushTail emptyTail; split <;> rfl
      have hmark_v : (expandedGraph net r0).mark e.dst =
          some (Germ.mk v.fanPt.fn (v.fanPt.cont r0) hdst_t.symm) :=
        expMark_eq_some_of_node hwf hv (Or.inr hvtag) hdst hdst_t hdst_S
      have hcompat := (hInv r0).mark_compat e.src e.dst _ _ hmark_u hmark_v
        (TWalk.fwdStep (G := expandedGraph net r0) e (.nil _))
      have hge : GermEq r0
          ⟨lhs, hlhs_c.contAt r0, rfl⟩
          ⟨rhs, hrhs_c.contAt r0, hdst_t.symm⟩ := Germ.eq_iff.mp hcompat
      exact UnitR.around_mono hge fun r hr => by
        rw [hans0]; unfold ans cmpPReal; dsimp only at hr
        rw [hr, if_neg (PReal.lt_irrefl _), if_neg (PReal.lt_irrefl _)]
    · have hans0 : ans r0 = .gt := by
        unfold ans cmpPReal; rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_trans h hgt)), if_pos hgt]
      exact UnitR.around_mono (curveCont_strict_around hrhs_c hlhs_c r0 hgt) fun r hr => by
        rw [hans0]; unfold ans cmpPReal
        rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_trans h hr)), if_pos hr]
  exact unitR_connected (fun r => ans r = ans UnitR.zero)
    (fun r hr => UnitR.around_mono (hloc r) fun s hs => hs.trans hr)
    (fun r hnr => UnitR.around_mono (hloc r) fun s hs h0 => hnr (hs.symm.trans h0)) rfl

/-- Stage-2 socket contraction on `FamNet` wires (`contractOneSocket` specialized to `FamWire`). -/
def contractOneFamSocket (sid : Nat) (ws : List FamWire) : List FamWire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s then rest
    else ⟨e1.src, e2.dst, e1.weight.comp e2.weight⟩ :: rest
  | _, _ => rest

def contractFamSockets4 (ws : List FamWire) : List FamWire :=
  contractOneFamSocket 3 (contractOneFamSocket 2 (contractOneFamSocket 1 (contractOneFamSocket 0 ws)))

/-- **Universal Socket Contraction Preservation (`[机证]`)**:
    Contracting ANY socket `.sock sid` (including dropping closed socket loops!) preserves
    `GermInvariant (expandedGraph net r0)` with ZERO self-loop case-splitting! -/
private theorem list_find?_mem_pred {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : l.find? p = some x) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => cases h
  | cons a tl ih =>
    simp only [List.find?] at h
    cases hb : p a with
    | true => rw [hb] at h; injection h with heq; subst heq; exact ⟨List.Mem.head tl, hb⟩
    | false => rw [hb] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.Mem.tail a hm, hp⟩

theorem contractOneFamSocket_preserves_germInvariant (net : FamNet) (r0 : UnitR) (sid : Nat)
    (hI : GermInvariant (expandedGraph net r0)) :
    GermInvariant (expandedGraph { net with wires := contractOneFamSocket sid net.wires } r0) := by
  let net' : FamNet := { net with wires := contractOneFamSocket sid net.wires }
  apply localReplacement_exists_preserves_germInvariant (G := expandedGraph net r0) (G' := expandedGraph net' r0)
    hI id (fun _ x => x) (fun _ y => y) (fun _ _ => rfl)
  · intro e'
    cases e' with
    | lamInt nd hnd htag slot t S hS =>
      exact ⟨TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS) (.nil _), fun _ => rfl⟩
    | appInt nd hnd htag slot t S hS hgt =>
      exact ⟨TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.appInt (r0 := r0) nd hnd htag slot t S hS hgt) (.nil _), fun _ => rfl⟩
    | fanPass nd hnd hfan slot t S hS hgt =>
      exact ⟨TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.fanPass nd hnd hfan slot t S hS hgt) (.nil _), fun _ => rfl⟩
    | fanPush nd hnd hfan slot t S hS hle =>
      exact ⟨TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.fanPush nd hnd hfan slot t S hS hle) (.nil _), fun _ => rfl⟩
    | wire ew hew t S hS =>
      have hcase : ew ∈ net.wires ∨
          ∃ e1 e2 : FamWire, e1 ∈ net.wires ∧ e2 ∈ net.wires ∧
            e1.dst = e2.src ∧ ew = ⟨e1.src, e2.dst, e1.weight.comp e2.weight⟩ := by
        dsimp only [net', contractOneFamSocket] at hew
        cases hinc : net.wires.find? (fun e => e.dst == PortEndpoint.sock sid) with
        | none => rw [hinc] at hew; exact Or.inl (List.mem_filter.mp hew).1
        | some e1 =>
          rw [hinc] at hew
          cases hout : net.wires.find? (fun e => e.src == PortEndpoint.sock sid) with
          | none => rw [hout] at hew; exact Or.inl (List.mem_filter.mp hew).1
          | some e2 =>
            rw [hout] at hew; dsimp only at hew
            by_cases hsl : (e1.src == PortEndpoint.sock sid) = true
            · rw [if_pos hsl] at hew; exact Or.inl (List.mem_filter.mp hew).1
            · rw [if_neg hsl] at hew
              rcases List.mem_cons.mp hew with rfl | hrest
              · obtain ⟨hm1, hp1b⟩ := list_find?_mem_pred hinc
                obtain ⟨hm2, hp2b⟩ := list_find?_mem_pred hout
                exact Or.inr ⟨e1, e2, hm1, hm2, (beq_iff_eq.mp hp1b).trans (beq_iff_eq.mp hp2b).symm, rfl⟩
              · exact Or.inl (List.mem_filter.mp hrest).1
      rcases hcase with hmem | ⟨e1, e2, hm1, hm2, hjoin, hew_eq⟩
      · exact ⟨TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.wire ew hmem t S hS) (.nil _), fun _ => rfl⟩
      · subst hew_eq
        let w1 : ExpEdge net r0 := .wire e1 hm1 t S hS
        let w2 : ExpEdge net r0 := .wire e2 hm2 ((e1.weight.atR r0).fwd t)
          (pushTail (e1.weight.atR r0) t S) (pushTail_valid _ _ _)
        have hmid_eq : w1.dst = w2.src := ExpV.ext hjoin rfl rfl
        have hdst_eq : w2.dst = (ExpEdge.wire ⟨e1.src, e2.dst, e1.weight.comp e2.weight⟩ hew t S hS).dst :=
          ExpV.ext rfl rfl (pushTail_comp (e1.weight.atR r0) (e2.weight.atR r0) t S).symm
        have h1 : ∃ p : TWalk (expandedGraph net r0) w1.src w2.src,
            ∀ x, p.transport x = germHomeo e1.weight x := by
          obtain ⟨p, hp⟩ := twalk_fwd_eq (G := expandedGraph net r0) w1 rfl hmid_eq
          refine ⟨p, fun x => ?_⟩
          have h := hp x
          have ht : congrArg ExpV.t hmid_eq = rfl := rfl
          -- `w1.dst` and `w2.src` have definitionally equal `.t`!
          have hcast : ∀ {a b : ExpV} (hab : a = b) (htab : a.t = b.t) (g : Germ r0 a.t),
              (hab ▸ g : Germ r0 b.t) = (htab ▸ g : Germ r0 b.t) := by intro a b hab; subst hab; intro _ _; rfl
          rw [hcast hmid_eq rfl] at h; exact h
        have h2 : ∃ q : TWalk (expandedGraph net r0) w2.src (ExpEdge.wire ⟨e1.src, e2.dst, e1.weight.comp e2.weight⟩ hew t S hS).dst,
            ∀ y, q.transport y = germHomeo e2.weight y := by
          obtain ⟨q, hq⟩ := twalk_fwd_eq (G := expandedGraph net r0) w2 rfl hdst_eq
          refine ⟨q, fun y => ?_⟩
          have h := hq y
          have hcast : ∀ {a b : ExpV} (hab : a = b) (htab : a.t = b.t) (g : Germ r0 a.t),
              (hab ▸ g : Germ r0 b.t) = (htab ▸ g : Germ r0 b.t) := by intro a b hab; subst hab; intro _ _; rfl
          rw [hcast hdst_eq rfl] at h; exact h
        obtain ⟨pq, hpq⟩ := twalk_comp_ex h1 h2
        exact ⟨pq, fun x => by rw [hpq]; exact germHomeo_comp e1.weight e2.weight x⟩
  · intro v hv; exact hv
  · intro _ _ _ _ h; exact h
  · intro v m hm; exact ⟨m, hm, rfl⟩

theorem contractFamSockets4_preserves_germInvariant (net : FamNet) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0)) :
    GermInvariant (expandedGraph { net with wires := contractFamSockets4 net.wires } r0) := by
  unfold contractFamSockets4
  exact contractOneFamSocket_preserves_germInvariant _ r0 3
    (contractOneFamSocket_preserves_germInvariant _ r0 2
      (contractOneFamSocket_preserves_germInvariant _ r0 1
        (contractOneFamSocket_preserves_germInvariant net r0 0 hI)))


/-! ============================================================================
    SECTION 5B-2: Initial Closed-UTLC Compiler (`translateFam`), DFS-Interval
                  Structural Certificate, & `theorem_translateFam_germInvariant`
    ============================================================================ -/

/-- Exact `FamNet` compiler matching `translateAlg` (parameterized by base shift homotopy `X_fam`). -/
def famShiftAlg (X_fam : HomeoFam) : NetAlg where
  W := HomeoFam; P := CurvePt
  idW := HomeoFam.idFam; compW := HomeoFam.comp; invW := HomeoFam.inv
  shiftW := iterCompFam X_fam.inv
  initPt := CurvePt.const PReal.one
  actPt := CurvePt.apply
  invActPt w p := CurvePt.apply w.inv p
  lnPt w p := CurvePt.addOne (CurvePt.apply w.inv p)
  cmpPt _ _ := .eq
  betaBridge _ w := w

def algNetToFamNet {X_fam : HomeoFam} (net : AlgNet (famShiftAlg X_fam)) : FamNet where
  nodes := net.nodes.map fun nd => ⟨nd.id, nd.tag, nd.fanId, nd.fanPt, nd.reflKey⟩
  wires := net.wires.map fun w => ⟨w.src, w.dst, w.weight⟩
  nextId := net.nextId
  nextFanId := net.nextFanId
  eventClock := net.eventClock

def translateFam (X_fam : HomeoFam) (ct : ClosedTerm) : FamNet :=
  algNetToFamNet (translateAlg (famShiftAlg X_fam) ct)

-- Iterated `+1` on `PReal`, `TailS`, and `Germ`

def addNatPReal : Nat → PReal → PReal
  | 0, t => t
  | k + 1, t => PReal.one.add (addNatPReal k t)

theorem addNatPReal_add (a b : Nat) (t : PReal) :
    addNatPReal (a + b) t = addNatPReal a (addNatPReal b t) := by
  induction a with
  | zero => simp [addNatPReal]
  | succ m ih => rw [Nat.succ_add]; simp only [addNatPReal, ih]

theorem addNatPReal_pos_gt_one (k : Nat) (t : PReal) : PReal.one.lt (addNatPReal (k + 1) t) :=
  PReal.lt_add_right PReal.one _

theorem addNatPReal_inj (k : Nat) {t1 t2 : PReal} (h : addNatPReal k t1 = addNatPReal k t2) : t1 = t2 := by
  induction k with
  | zero => exact h
  | succ m ih => exact ih (PReal.add_cancel_left h)

theorem X_fwd_le_one {X : Homeo0} (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y)
    {u : PReal} (hu : u.le PReal.two) : (X.fwd u).le PReal.one := by
  have h2 : X.bwd PReal.one = PReal.two := by rw [hX PReal.one (PReal.le_refl _), PReal.one_add_one]
  have h1 := (X.fwd_le_iff u (X.bwd PReal.one)).mpr (h2.symm ▸ hu)
  rwa [X.fwd_bwd] at h1

theorem X_fwd_addOne_of_gt_one {X : Homeo0} (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y)
    {u : PReal} (hu : PReal.one.lt u) : X.fwd (PReal.one.add u) = u := by
  have h1 := hX u (PReal.lt_implies_le hu)
  have h2 := congrArg X.fwd h1
  rw [X.fwd_bwd] at h2; exact h2.symm

theorem iterShift_bwd_addNat_le_one {X : Homeo0} (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y) :
    ∀ (k d : Nat) {t0 : PReal}, t0.le PReal.one → d ≤ k →
      ((iterCompH X.inv k).bwd (addNatPReal d t0)).le PReal.one := by
  intro k
  induction k with
  | zero =>
    intro d t0 ht0 hd
    have h0 : d = 0 := by omega
    subst h0; exact ht0
  | succ m ih =>
    intro d t0 ht0 hd
    have hstep' : ∀ y, (iterCompH X.inv (m + 1)).bwd y = (iterCompH X.inv m).bwd (X.fwd y) := by
      have hcomm : iterCompH X.inv (m + 1) = (iterCompH X.inv m).comp X.inv := by
        clear ih d hd
        induction m with
        | zero => apply Homeo0.ext; intro x; rfl
        | succ j ihj =>
          change X.inv.comp (iterCompH X.inv (j + 1)) = (X.inv.comp (iterCompH X.inv j)).comp X.inv
          rw [ihj]; apply Homeo0.ext; intro x; rfl
      intro y; rw [hcomm]; rfl
    rw [hstep']
    cases d with
    | zero =>
      have hle2 : t0.le PReal.two := PReal.le_trans ht0 (PReal.lt_implies_le preal_one_lt_two)
      exact ih 0 (X_fwd_le_one hX hle2) (Nat.zero_le m)
    | succ d' =>
      cases d' with
      | zero =>
        have hle2 : (PReal.one.add t0).le PReal.two := by
          rw [← PReal.one_add_one]; exact PReal.add_le_add (PReal.le_refl PReal.one) ht0
        exact ih 0 (X_fwd_le_one hX hle2) (Nat.zero_le m)
      | succ d'' =>
        change ((iterCompH X.inv m).bwd (X.fwd (PReal.one.add (addNatPReal (d'' + 1) t0)))).le PReal.one
        rw [X_fwd_addOne_of_gt_one hX (addNatPReal_pos_gt_one d'' t0)]
        exact ih (d'' + 1) ht0 (by omega)

noncomputable def iterPushAddOne : Nat → PReal → TailS → TailS
  | 0, _, S => S
  | k + 1, t, S => pushAddOne (addNatPReal k t) (iterPushAddOne k t S)

theorem iterPushAddOne_add (a b : Nat) (t : PReal) (S : TailS) :
    iterPushAddOne (a + b) t S = iterPushAddOne a (addNatPReal b t) (iterPushAddOne b t S) := by
  induction a with
  | zero => simp [iterPushAddOne]
  | succ m ih =>
    rw [Nat.succ_add]; simp only [iterPushAddOne, ih, addNatPReal_add]

theorem iterShift_fwd_high {X : Homeo0} (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y)
    (k : Nat) {t : PReal} (ht : PReal.one.lt t) :
    (iterCompH X.inv k).fwd t = addNatPReal k t := by
  induction k generalizing t with
  | zero => rfl
  | succ m ih =>
    have h1 : (iterCompH X.inv (m + 1)).fwd t = (iterCompH X.inv m).fwd (X.bwd t) := rfl
    rw [h1, hX t (PReal.lt_implies_le ht), ih (PReal.lt_add_right PReal.one t)]
    rw [show m + 1 = m + 1 from rfl]
    clear h1 ih
    induction m with
    | zero => rfl
    | succ j ihj => simp only [addNatPReal] at ihj ⊢; rw [ihj]

theorem iterPushTail_invShift_high {X : Homeo0} (hX : ∀ y, PReal.one.le y → X.bwd y = PReal.one.add y)
    (k : Nat) {t : PReal} (ht : PReal.one.lt t) (S : TailS) (hS : TailValid t S) :
    pushTail (iterCompH X.inv k) t S = iterPushAddOne k t S := by
  induction k generalizing t S with
  | zero => exact pushTail_id hS
  | succ m ih =>
    change pushTail (X.inv.comp (iterCompH X.inv m)) t S = iterPushAddOne (m + 1) t S
    rw [pushTail_comp, pushTail_invShift_high hX ht S]
    have hXt : X.inv.fwd t = PReal.one.add t := hX t (PReal.lt_implies_le ht)
    rw [hXt, ih (PReal.lt_add_right PReal.one t) (pushAddOne t S) (pushAddOne_valid t S)]
    have hcomm : iterPushAddOne (m + 1) t S = iterPushAddOne m (PReal.one.add t) (pushAddOne t S) := by
      have := iterPushAddOne_add m 1 t S
      simpa [iterPushAddOne, addNatPReal] using this
    exact hcomm.symm

def iterGermAddOne {r0 : UnitR} : ∀ (k : Nat) {t : PReal}, Germ r0 t → Germ r0 (addNatPReal k t)
  | 0, _, g => g
  | k + 1, _, g => germAddOne (iterGermAddOne k g)

theorem iterGermAddOne_add {r0 : UnitR} (a b : Nat) {t : PReal} (g : Germ r0 t) :
    (addNatPReal_add a b t ▸ iterGermAddOne (a + b) g : Germ r0 (addNatPReal a (addNatPReal b t))) =
    iterGermAddOne a (iterGermAddOne b g) := by
  induction a with
  | zero =>
    have h0 : ∀ (n m : Nat) (hnm : n = m) (he : addNatPReal n t = addNatPReal m t),
        (he ▸ iterGermAddOne n g : Germ r0 (addNatPReal m t)) = iterGermAddOne m g := by
      intro n m hnm; subst hnm; intro _; rfl
    exact h0 (0 + b) b (Nat.zero_add b) (addNatPReal_add 0 b t)
  | succ m ih =>
    have hcast : ∀ {x y : PReal} (hxy : x = y) (z : Germ r0 x),
        (congrArg PReal.one.add hxy ▸ germAddOne z : Germ r0 (PReal.one.add y)) =
        germAddOne (hxy ▸ z : Germ r0 y) := by intro x y hxy; subst hxy; intro _; rfl
    have hsucc : ∀ (k : Nat) (hk : m + 1 + b = k + 1) (he : addNatPReal (m + 1 + b) t = PReal.one.add (addNatPReal k t)),
        (he ▸ iterGermAddOne (m + 1 + b) g : Germ r0 (PReal.one.add (addNatPReal k t))) =
        germAddOne (iterGermAddOne k g) := by
      intro k hk; rw [hk]; intro _; rfl
    have heq_step : addNatPReal (m + 1 + b) t = PReal.one.add (addNatPReal (m + b) t) := by
      have hk : m + 1 + b = (m + b) + 1 := by omega
      rw [hk]; rfl
    have h1 := hsucc (m + b) (by omega) heq_step
    have h2 : (addNatPReal_add (m + 1) b t ▸ iterGermAddOne (m + 1 + b) g : Germ r0 (addNatPReal (m + 1) (addNatPReal b t))) =
        (congrArg PReal.one.add (addNatPReal_add m b t) ▸
          (heq_step ▸ iterGermAddOne (m + 1 + b) g : Germ r0 (PReal.one.add (addNatPReal (m + b) t))) :
          Germ r0 (PReal.one.add (addNatPReal m (addNatPReal b t)))) := by
      have htr : ∀ {x y z : PReal} (h1 : x = y) (h2 : y = z) (h3 : x = z) (w : Germ r0 x),
          (h3 ▸ w : Germ r0 z) = (h2 ▸ (h1 ▸ w : Germ r0 y) : Germ r0 z) := by
        intro x y z h1 h2; subst h1; subst h2; intro _ _; rfl
      exact htr _ _ _ _
    rw [h2, h1, hcast (addNatPReal_add m b t), ih]; rfl

theorem iterGermAddOne_inj {r0 : UnitR} (k : Nat) {t : PReal} {g1 g2 : Germ r0 t}
    (h : iterGermAddOne k g1 = iterGermAddOne k g2) : g1 = g2 := by
  induction k with
  | zero => exact h
  | succ m ih =>
    apply ih
    have hsub := congrArg (fun z => (preal_add_one_sub_one (addNatPReal m t) ▸
      germSubOne (PReal.lt_add_right PReal.one (addNatPReal m t)) z : Germ r0 (addNatPReal m t))) h
    dsimp only [iterGermAddOne] at hsub
    rwa [germSubOne_addOne, germSubOne_addOne] at hsub

noncomputable def iterGermSubOne {r0 : UnitR} : ∀ (k : Nat) {t : PReal}, Germ r0 (addNatPReal k t) → Germ r0 t
  | 0, _, y => y
  | k + 1, t, y => iterGermSubOne k (preal_add_one_sub_one (addNatPReal k t) ▸
      germSubOne (PReal.lt_add_right PReal.one (addNatPReal k t)) y)

theorem iterGermAddOne_subOne {r0 : UnitR} (k : Nat) {t : PReal} (y : Germ r0 (addNatPReal k t)) :
    iterGermAddOne k (iterGermSubOne k y) = y := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only [iterGermAddOne, iterGermSubOne]
    rw [ih]
    have hcast : ∀ {a b : PReal} (he : a = b) (g : Germ r0 a),
        germAddOne (he ▸ g : Germ r0 b) = (congrArg PReal.one.add he ▸ germAddOne g : Germ r0 (PReal.one.add b)) := by
      intro a b he; subst he; intro _; rfl
    rw [hcast (preal_add_one_sub_one (addNatPReal m t))]
    exact germAddOne_subOne (PReal.lt_add_right PReal.one (addNatPReal m t)) y

theorem iterGermHomeo_invShift_high {X_fam : HomeoFam}
    (hX : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (X_fam.atR r).bwd y = PReal.one.add y)
    (k : Nat) {r0 : UnitR} :
    ∀ {t : PReal}, PReal.one.lt t →
    ∃ (heq : ((iterCompFam X_fam.inv k).atR r0).fwd t = addNatPReal k t),
      ∀ (g : Germ r0 t), (heq ▸ germHomeo (iterCompFam X_fam.inv k) g : Germ r0 (addNatPReal k t)) = iterGermAddOne k g := by
  induction k with
  | zero => intro t _; exact ⟨rfl, fun g => germHomeo_id g⟩
  | succ m ih =>
    intro t ht
    have heq : ((iterCompFam X_fam.inv (m + 1)).atR r0).fwd t = addNatPReal (m + 1) t := by
      rw [iterCompFam_atR]; exact iterShift_fwd_high (hX r0) (m + 1) ht
    refine ⟨heq, fun g => ?_⟩
    obtain ⟨heq1, h1⟩ := germHomeo_invShift_high hX ht
    obtain ⟨heqM, hM⟩ := ih (PReal.lt_add_right PReal.one t)
    have hcomp := germHomeo_comp X_fam.inv (iterCompFam X_fam.inv m) g
    have hstep : ∀ {a b c : PReal} (hab : a = b) (hbc : b = c) (z : Germ r0 a),
        (hab.trans hbc ▸ z : Germ r0 c) = (hbc ▸ (hab ▸ z : Germ r0 b) : Germ r0 c) := by
      intro a b c hab hbc; subst hab; subst hbc; intro _; rfl
    have hcongr : ∀ {a b : PReal} (hab : a = b) (z : Germ r0 a),
        germHomeo (iterCompFam X_fam.inv m) (hab ▸ z : Germ r0 b) =
        (congrArg ((iterCompFam X_fam.inv m).atR r0).fwd hab ▸ germHomeo (iterCompFam X_fam.inv m) z) := by
      intro a b hab; subst hab; intro _; rfl
    have h2 := hM (germAddOne g)
    rw [← h1 g, hcongr heq1 (germHomeo X_fam.inv g), ← hcomp, ← hstep] at h2
    have hadd1 : addNatPReal m (PReal.one.add t) = addNatPReal (m + 1) t := by
      have := addNatPReal_add m 1 t; simpa [addNatPReal] using this.symm
    have h3 : (hadd1 ▸ iterGermAddOne m (germAddOne g) : Germ r0 (addNatPReal (m + 1) t)) = iterGermAddOne (m + 1) g := by
      have := iterGermAddOne_add m 1 g
      have hsym : ∀ {a b : PReal} (h : a = b) (x : Germ r0 a) (y : Germ r0 b), (h ▸ x) = y → (h.symm ▸ y) = x := by
        intro a b h; subst h; intro _ _ he; exact he.symm
      exact hsym (addNatPReal_add m 1 t) (iterGermAddOne (m + 1) g) (iterGermAddOne m (germAddOne g)) this
    have h4 := congrArg (fun z => (hadd1 ▸ z : Germ r0 (addNatPReal (m + 1) t))) h2
    dsimp only at h4
    rw [← hstep, h1 g, h3] at h4
    exact h4

/-- **Spine-Bit Prefix Helpers** for proving `InMarkComp` & Type-L Disjointness on `translateFam`! -/
noncomputable def consRepTrue (p : PReal) : Nat → TailS → TailS
  | 0, S => S
  | k + 1, S => consAt p true (consRepTrue p k S)

theorem consRepTrue_at (p : PReal) (k : Nat) (S : TailS) :
    consRepTrue p k S p = List.replicate k true ++ S p := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [consRepTrue, consAt, ↓reduceIte, ih, List.replicate_succ, List.cons_append]

theorem consRepTrue_valid {t p : PReal} (hle : t.le p) (k : Nat) {S : TailS} (hS : TailValid t S) :
    TailValid t (consRepTrue p k S) := by
  induction k with
  | zero => exact hS
  | succ m ih => exact consAt_valid hle true ih

theorem consRepTrue_inj {p : PReal} {k : Nat} {S1 S2 : TailS}
    (h : consRepTrue p k S1 = consRepTrue p k S2) : S1 = S2 := by
  induction k with
  | zero => exact h
  | succ m ih => exact ih (consAt_inj h).2

/-- Distinct leaf indices in a `dupNeg` spine produce disjoint `S(1)` lists! -/
theorem spine_codes_disjoint {j1 j2 : Nat} {l1 l2 : List Bool}
    (hlt : j1 < j2) :
    List.replicate j1 true ++ false :: l1 ≠ List.replicate j2 true ++ l2 := by
  induction j1 generalizing j2 with
  | zero =>
    cases j2 with
    | zero => omega
    | succ m => intro h; simp [List.replicate_succ] at h
  | succ m ih =>
    cases j2 with
    | zero => omega
    | succ n =>
      intro h; simp only [List.replicate_succ, List.cons_append] at h
      injection h with _ htl
      exact ih (by omega) htl

/-- **Initial-Net Structural Certificate (`InitNetCert`)**:
    Captures EVERY structural property of `translateFam X_fam ct` needed to prove
    `GermInvariant (expandedGraph (translateFam X_fam ct) r0)` cleanly in one shot! -/
structure InitNetCert (net : FamNet) (X_fam : HomeoFam) where
  hwf : FamNodesWF net
  -- Every node is `lam`, `app`, `dupNeg`, or `eraNeg`, and every `dupNeg` has `fanPt = const 1`.
  hTagOnly : ∀ nd ∈ net.nodes,
    nd.tag = .posTag .lam ∨ nd.tag = .negTag .app ∨
    (nd.tag = .negTag .dupNeg ∧ nd.fanPt = CurvePt.const PReal.one) ∨
    nd.tag = .negTag .eraNeg
  -- Every node has an AST depth `ndDepth nd.id`, and every `lam` has an exclusive DFS subterm interval `[lid, lamHi lid)`.
  ndDepth  : Nat → Nat
  lamHi    : Nat → Nat
  -- Every `dupNeg` belongs to a unique `lam` binder's spine `d_0 → d_1 → ... → d_{m-1}`:
  dupBinder : Nat → Nat
  dupIdx    : Nat → Nat
  dupParent : Nat → PortEndpoint
  dupLen    : Nat → Nat    -- number of `dupNeg` nodes in binder `lid`'s spine (`0` if ≤ 1 use)
  dupAt     : Nat → Nat → Nat  -- `dupAt lid j` = node ID of `j`-th `dupNeg` of binder `lid`
  hDupSpec  : ∀ nd ∈ net.nodes, nd.tag = .negTag .dupNeg →
    let lid := dupBinder nd.id
    let j := dupIdx nd.id
    ∃ bnd ∈ net.nodes, bnd.id = lid ∧ bnd.tag = .posTag .lam ∧
      j < dupLen lid ∧ dupAt lid j = nd.id ∧
      ndDepth nd.id = ndDepth lid + 1 ∧
      dupParent nd.id = (if j = 0 then .node lid .p1 else .node (dupAt lid (j - 1)) .p2) ∧
      (∀ lid0 ∈ net.nodes, lid0.tag = .posTag .lam →
        ((lid0.id ≤ nd.id ∧ nd.id < lamHi lid0.id) ↔ (lid0.id ≤ lid ∧ lid < lamHi lid0.id)))
  hDupAt_spec : ∀ bnd ∈ net.nodes, bnd.tag = .posTag .lam → ∀ j < dupLen bnd.id,
    ∃ dnd ∈ net.nodes, dnd.id = dupAt bnd.id j ∧ dnd.tag = .negTag .dupNeg ∧
      dupBinder dnd.id = bnd.id ∧ dupIdx dnd.id = j
  -- Port depth helper: `lam.p1, lam.p2` are at `ndDepth + 1`; all other ports at `ndDepth`.
  -- Every wire has unique `src` and unique `dst` across `net.wires`!
  hSrcUniq : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.src = e2.src → e1 = e2
  hDstUniq : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.dst = e2.dst → e1 = e2
  -- Wire endpoint validity & exact classification into 4 kinds!
  hWires : ∀ e ∈ net.wires,
    -- (A) Spine wire: `dupParent d.id --id--> d.p0`
    (∃ d ∈ net.nodes, d.tag = .negTag .dupNeg ∧
      e.src = dupParent d.id ∧ e.dst = .node d.id .p0 ∧ e.weight = HomeoFam.idFam) ∨
    -- (B) Era wire: `lid.p1 --id--> era.p0`
    (∃ lid ∈ net.nodes, ∃ er ∈ net.nodes, lid.tag = .posTag .lam ∧ er.tag = .negTag .eraNeg ∧
      e.src = .node lid.id .p1 ∧ e.dst = .node er.id .p0 ∧ e.weight = HomeoFam.idFam) ∨
    -- (C) Subterm plug wire: `plug (lam.p0 or app.p2) --id--> (root or free-end port)`
    (∃ s ∈ net.nodes, (s.tag = .posTag .lam ∧ e.src = .node s.id .p0 ∨ s.tag = .negTag .app ∧ e.src = .node s.id .p2) ∧
      e.weight = HomeoFam.idFam ∧
      (e.dst = .root ∨
        ∃ t ∈ net.nodes,
          (t.tag = .negTag .app ∧ (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1) ∧ ndDepth s.id = ndDepth t.id) ∨
          (t.tag = .posTag .lam ∧ e.dst = .node t.id .p2 ∧ ndDepth s.id = ndDepth t.id + 1))) ∨
    -- (D) Variable leaf wire: `src_leaf(lid) --Y^k--> ep_use(t)`
    (∃ lid ∈ net.nodes, ∃ t ∈ net.nodes,
      lid.tag = .posTag .lam ∧
      ((dupLen lid.id = 0 ∧ e.src = .node lid.id .p1) ∨
       (∃ j < dupLen lid.id, e.src = .node (dupAt lid.id j) .p1) ∨
       (0 < dupLen lid.id ∧ e.src = .node (dupAt lid.id (dupLen lid.id - 1)) .p2)) ∧
      ((t.tag = .negTag .app ∧ (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1) ∧
        ndDepth lid.id + 1 ≤ ndDepth t.id ∧
        e.weight = iterCompFam X_fam.inv (ndDepth t.id - (ndDepth lid.id + 1))) ∨
       (t.tag = .posTag .lam ∧ e.dst = .node t.id .p2 ∧
        ndDepth lid.id + 1 ≤ ndDepth t.id + 1 ∧
        e.weight = iterCompFam X_fam.inv ((ndDepth t.id + 1) - (ndDepth lid.id + 1)))) ∧
      (lid.id ≤ t.id ∧ t.id < lamHi lid.id) ∧
      (∀ l0 ∈ net.nodes, l0.tag = .posTag .lam →
        (l0.id ≤ lid.id ∧ lid.id < lamHi l0.id → l0.id ≤ t.id ∧ t.id < lamHi l0.id) ∧
        (l0.id ≤ t.id ∧ t.id < lamHi l0.id → ¬ (l0.id ≤ lid.id ∧ lid.id < lamHi l0.id) → ndDepth lid.id < ndDepth l0.id)))
  hLamBodyDepth : ∀ l0 ∈ net.nodes, l0.tag = .posTag .lam →
    l0.id < lamHi l0.id ∧
    ∀ x ∈ net.nodes, l0.id < x.id → x.id < lamHi l0.id → ndDepth l0.id + 1 ≤ ndDepth x.id
  hPlugNest : ∀ e ∈ net.wires, ∀ s ∈ net.nodes, ∀ t ∈ net.nodes,
    (s.tag = .posTag .lam ∧ e.src = .node s.id .p0 ∨ s.tag = .negTag .app ∧ e.src = .node s.id .p2) →
    (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1 ∨ e.dst = .node t.id .p2) →
    ∀ l0 ∈ net.nodes, l0.tag = .posTag .lam →
      s.id ≠ l0.id → ((l0.id ≤ s.id ∧ s.id < lamHi l0.id) ↔ (l0.id ≤ t.id ∧ t.id < lamHi l0.id))
  hLamPlugOut : ∀ e ∈ net.wires, ∀ l0 ∈ net.nodes, ∀ t ∈ net.nodes,
    l0.tag = .posTag .lam → e.src = .node l0.id .p0 →
    (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1 ∨ e.dst = .node t.id .p2) →
    ¬ (l0.id ≤ t.id ∧ t.id < lamHi l0.id)
  hDupInLam : ∀ d ∈ net.nodes, d.tag = .negTag .dupNeg →
    dupBinder d.id < d.id ∧ d.id < lamHi (dupBinder d.id)
  -- Every `dupNeg` spine wire `dupParent d.id → d.p0` IS present in `net.wires` (needed to block Case B on `lid.p1`!)
  hSpineWireEx : ∀ d ∈ net.nodes, d.tag = .negTag .dupNeg →
    ∃ e ∈ net.wires, e.src = dupParent d.id ∧ e.dst = .node d.id .p0
  -- Every `eraNeg` wire connects `l1.p1` to `er.p0` with `er` inside `l1`'s DFS interval at depth `ndDepth l1 + 1`.
  hEraSpec : ∀ l1 ∈ net.nodes, ∀ er ∈ net.nodes, ∀ e ∈ net.wires,
    l1.tag = .posTag .lam → er.tag = .negTag .eraNeg →
    e.src = .node l1.id .p1 → e.dst = .node er.id .p0 →
    ndDepth er.id = ndDepth l1.id + 1 ∧
    (∀ l0 ∈ net.nodes, l0.tag = .posTag .lam →
      ((l0.id ≤ er.id ∧ er.id < lamHi l0.id) ↔ (l0.id ≤ l1.id ∧ l1.id < lamHi l0.id)))
  -- A plug wire whose destination is `.root` comes from the outermost term (outside every strictly inner `lam`).
  hRootPlugOut : ∀ e ∈ net.wires, ∀ s ∈ net.nodes, ∀ l0 ∈ net.nodes,
    (s.tag = .posTag .lam ∧ e.src = .node s.id .p0 ∨ s.tag = .negTag .app ∧ e.src = .node s.id .p2) →
    e.dst = .root → l0.tag = .posTag .lam → s.id ≠ l0.id →
    ¬ (l0.id ≤ s.id ∧ s.id < lamHi l0.id)

/-- General closed-predicate transport flatness helper:
    If `P : G.V → Prop` is closed under all edges (both directions) and `lift : (v : G.V) → P v → F → G.E v`
    is surjective at each `v` and preserved by every edge, then EVERY walk starting in `P` stays in `P`
    and commutes with `lift`! -/
theorem tgraph_closed_lift_invariant {G : TGraph} {F : Type}
    (P : G.V → Prop)
    (lift : (v : G.V) → P v → F → G.E v)
    (hclosed : ∀ e : G.Edge, P (G.src e) ↔ P (G.dst e))
    (hcomm : ∀ (e : G.Edge) (hs : P (G.src e)) (hd : P (G.dst e)) (z : F),
      G.fwd e (lift (G.src e) hs z) = lift (G.dst e) hd z) :
    ∀ {u v : G.V} (p : TWalk G u v) (hu : P u),
      ∃ hv : P v, ∀ z : F, p.transport (lift u hu z) = lift v hv z := by
  intro u v p
  induction p with
  | nil u => intro hu; exact ⟨hu, fun _ => rfl⟩
  | fwdStep e p ih =>
    intro hu
    have hd : P (G.dst e) := (hclosed e).mp hu
    obtain ⟨hv, htr⟩ := ih hd
    exact ⟨hv, fun z => by dsimp only [TWalk.transport]; rw [hcomm e hu hd z, htr z]⟩
  | bwdStep e p ih =>
    intro hu
    have hs : P (G.src e) := (hclosed e).mpr hu
    obtain ⟨hv, htr⟩ := ih hs
    exact ⟨hv, fun z => by
      dsimp only [TWalk.transport]
      have h1 := congrArg (G.bwd e) (hcomm e hs hu z)
      rw [G.bwd_fwd] at h1; rw [← h1, htr z]⟩

def portDepthOf (ndDepth : Nat → Nat) (nd : FamNode) (slot : PortSlot) : Nat :=
  match nd.tag, slot with
  | .posTag .lam, .p1 => ndDepth nd.id + 1
  | .posTag .lam, .p2 => ndDepth nd.id + 1
  | _, _ => ndDepth nd.id

set_option maxHeartbeats 1200000 in
/-- **Pillar 1 Initial-Graph Theorem (`[机证]`)**:
    ANY `FamNet` carrying `InitNetCert net X_fam` (with `X_r⁻¹(y) = 1 + y` on `y ≥ 1`) satisfies
    `GermInvariant (expandedGraph net r0)` at EVERY `r0 : UnitR`! -/
theorem theorem_initNetCert_germInvariant {net : FamNet} {X_fam : HomeoFam}
    (C : InitNetCert net X_fam)
    (hX : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (X_fam.atR r).bwd y = PReal.one.add y)
    (r0 : UnitR) :
    GermInvariant (expandedGraph net r0) := by
  let G := expandedGraph net r0
  -- Helper: no node in `net.nodes` is `dupPos`
  have hNoDupPos : ∀ nd ∈ net.nodes, nd.tag ≠ .posTag .dupPos := by
    intro nd hnd ht
    rcases C.hTagOnly nd hnd with h | h | ⟨h, _⟩ | h <;> rw [ht] at h <;> cases h
  -- PART 1: Mark-component closure (`InMarkComp`)
  have hMarkComp : ∀ (vM : ExpV) (m0 : Germ r0 vM.t), G.mark vM = some m0 →
      (∀ v, TConn G vM v → ¬ G.isFree v) ∧
      (∀ v mv, G.mark v = some mv → ∀ p : TWalk G vM v, p.transport m0 = mv) ∧
      (∀ v, TConn G vM v → ∀ (p : TWalk G v v) (x : Germ r0 v.t), p.transport x = x) := by
    intro vM m0 hm0
    -- Extract the `dupNeg` node `d0` at `vM`
    have hhas : expHasMark net r0 vM := by
      unfold G expandedGraph expMark at hm0; dsimp only at hm0
      by_cases h : expHasMark net r0 vM; exact h; rw [dif_neg h] at hm0; cases hm0
    obtain ⟨d0, hd0, hd0_fan, hd0_ep, hd0_t, hd0_S⟩ := hhas
    have hd0_tag : d0.tag = .negTag .dupNeg := hd0_fan.resolve_left (hNoDupPos d0 hd0)
    have hd0_pt : d0.fanPt = CurvePt.const PReal.one := by
      rcases C.hTagOnly d0 hd0 with h | h | ⟨_, hp⟩ | h
      · rw [hd0_tag] at h; cases h
      · rw [hd0_tag] at h; cases h
      · exact hp
      · rw [hd0_tag] at h; cases h
    have hvM_t : vM.t = PReal.one := by rw [hd0_t, hd0_pt]; rfl
    obtain ⟨bnd, hbnd, hbid, hbtag, hj0_lt, hdupAt0, _, _, _⟩ := C.hDupSpec d0 hd0 hd0_tag
    let lid := C.dupBinder d0.id
    let j0 := C.dupIdx d0.id
    let PM (v : ExpV) : Prop :=
      v.t = PReal.one ∧ (
        (v.ep = .node lid .p1 ∧ v.S = consRepTrue PReal.one j0 vM.S) ∨
        (∃ j ≤ j0, v.ep = .node (C.dupAt lid j) .p0 ∧ v.S = consRepTrue PReal.one (j0 - j) vM.S) ∨
        (∃ j < j0, v.ep = .node (C.dupAt lid j) .p2 ∧ v.S = consRepTrue PReal.one (j0 - 1 - j) vM.S))
    have hPM_vM : PM vM := ⟨hvM_t, Or.inr (Or.inl ⟨j0, Nat.le_refl _, hd0_ep.trans (by rw [hdupAt0]), by simp [consRepTrue]⟩)⟩
    have hPM_closed : ∀ e : ExpEdge net r0, PM e.src ↔ PM e.dst := by
      intro e
      cases e with
      | lamInt nd hnd htag slot t S hS =>
        dsimp only [PM, ExpEdge.src, ExpEdge.dst]
        constructor
        · intro ⟨_, hdisj⟩
          rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, _⟩ | ⟨j, hj, hep, _⟩
          · simp at hep
          · obtain ⟨dnd, hdnd, hdid, hdtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
            have heq_id : nd.id = dnd.id := by injection hep with hid; rw [hid, hdid, hbid]
            have := C.hwf.nodup nd hnd dnd hdnd heq_id; rw [this, hdtag] at htag; cases htag
          · simp at hep
        · intro ⟨ht1, _⟩
          have hlt := PReal.lt_add_right PReal.one t; rw [ht1] at hlt; exact False.elim (PReal.lt_irrefl _ hlt)
      | appInt _ _ _ _ t _ _ hgt =>
        dsimp only [PM, ExpEdge.src, ExpEdge.dst]
        constructor <;> (intro ⟨ht1, _⟩; rw [ht1] at hgt; exact False.elim (PReal.lt_irrefl _ hgt))
      | fanPass nd hnd hfan _ t _ _ hgt =>
        dsimp only [PM, ExpEdge.src, ExpEdge.dst]
        have htag : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
        have hpt : nd.fanPt = CurvePt.const PReal.one := by
          rcases C.hTagOnly nd hnd with h | h | ⟨_, hp⟩ | h <;> first | exact hp | (rw [htag] at h; cases h)
        rw [hpt] at hgt
        constructor <;> (intro ⟨ht1, _⟩; rw [ht1] at hgt; exact False.elim (PReal.lt_irrefl _ hgt))
      | fanPush nd hnd hfan slot t S hS hle =>
        have htag : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
        have hpt : nd.fanPt = CurvePt.const PReal.one := by
          rcases C.hTagOnly nd hnd with h | h | ⟨_, hp⟩ | h <;> first | exact hp | (rw [htag] at h; cases h)
        dsimp only [PM, ExpEdge.src, ExpEdge.dst]; rw [hpt]; dsimp only [CurvePt.const]
        constructor
        · intro ⟨ht1, hdisj⟩
          rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, hS_eq⟩
          · cases slot <;> simp at hep
            have heq_id : nd.id = bnd.id := by rw [hbid]; exact hep
            have := C.hwf.nodup nd hnd bnd hbnd heq_id; rw [this, hbtag] at htag; cases htag
          · cases slot <;> simp at hep
          · cases slot with
            | false => simp at hep
            | true =>
              simp only [↓reduceIte] at hep
              injection hep with hid
              have hsub : j0 - j = (j0 - 1 - j) + 1 := by omega
              refine ⟨ht1, Or.inr (Or.inl ⟨j, Nat.le_of_lt hj, by rw [hid], ?_⟩)⟩
              rw [hsub, hS_eq]; rfl
        · intro ⟨ht1, hdisj⟩
          rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, hS_eq⟩ | ⟨_, _, hep, _⟩
          · simp at hep
          · injection hep with hid
            by_cases hjj0 : j = j0
            · subst hjj0; simp only [Nat.sub_self, consRepTrue] at hS_eq
              have h1 := congrFun hS_eq PReal.one
              have hd0_S1 : vM.S PReal.one = [] := by rwa [hvM_t] at hd0_S
              rw [hd0_S1] at h1; exact False.elim (consAt_ne_empty PReal.one slot S h1)
            · have hj_lt : j < j0 := by omega
              have hsub : j0 - j = (j0 - 1 - j) + 1 := by omega
              rw [hsub] at hS_eq
              obtain ⟨hsl, hS'⟩ := consAt_inj hS_eq
              subst hsl
              exact ⟨ht1, Or.inr (Or.inr ⟨j, hj_lt, by rw [hid]; rfl, hS'⟩)⟩
          · simp at hep
      | wire ew hew t S hS =>
        dsimp only [PM, ExpEdge.src, ExpEdge.dst]
        rcases C.hWires ew hew with
          ⟨d, hd, hdtag, hsrc, hdst, hw⟩ |
          ⟨l1, hl1, er, her, hl1tag, hertag, hsrc, hdst, _⟩ |
          ⟨s, hs, hs_ep, _, hdst_disj⟩ |
          ⟨l1, hl1, tnd, htnd, hl1tag, hsrc_disj, hdst_disj, _, _⟩
        · -- Case A: Spine wire `dupParent d.id --id--> d.p0`
          have hSt : pushTail (ew.weight.atR r0) t S = S := by rw [hw]; exact pushTail_id hS
          have htf : (ew.weight.atR r0).fwd t = t := by rw [hw]; rfl
          rw [hsrc, hdst, hSt, htf]
          obtain ⟨b1, hb1, hb1id, hb1tag, hd_lt, hd_at, _, hd_par, _⟩ := C.hDupSpec d hd hdtag
          constructor
          · intro ⟨ht1, hdisj⟩
            rcases hdisj with ⟨hep, hS_eq⟩ | ⟨j, hj, hep, _⟩ | ⟨j, hj, hep, hS_eq⟩
            · rw [hd_par] at hep
              by_cases h0 : C.dupIdx d.id = 0
              · rw [if_pos h0] at hep; injection hep with hbl
                have hdeq : d.id = C.dupAt lid 0 := by rw [← hbl, ← h0, hd_at]
                exact ⟨ht1, Or.inr (Or.inl ⟨0, Nat.zero_le _, by rw [hdeq], by simpa using hS_eq⟩)⟩
              · rw [if_neg h0] at hep; simp at hep
            · rw [hd_par] at hep; split at hep <;> simp at hep
            · rw [hd_par] at hep
              by_cases h0 : C.dupIdx d.id = 0
              · rw [if_pos h0] at hep; simp at hep
              · rw [if_neg h0] at hep; injection hep with hprev
                obtain ⟨dprev, hdprev, hdpid, hdptag, hdpb, hdpi⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
                obtain ⟨dprev2, hdprev2, hdp2id, _, hdp2b, hdp2i⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                have hdeq : dprev = dprev2 := C.hwf.nodup dprev hdprev dprev2 hdprev2 (by rw [hdpid, hb1id, hprev, hdp2id, hbid])
                have hbl : C.dupBinder d.id = lid := by rw [← hb1id, ← hdpb, hdeq, hdp2b, hbid]
                have hji : C.dupIdx d.id = j + 1 := by
                  have := congrArg C.dupIdx (congrArg FamNode.id hdeq)
                  rw [hdpi, hdp2i] at this; omega
                have hdat : d.id = C.dupAt lid (j + 1) := by rw [← hbl, ← hji, hd_at]
                have hsub : j0 - (j + 1) = j0 - 1 - j := by omega
                exact ⟨ht1, Or.inr (Or.inl ⟨j + 1, by omega, by rw [hdat], by rw [hsub]; exact hS_eq⟩)⟩
          · intro ⟨ht1, hdisj⟩
            rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, hS_eq⟩ | ⟨_, _, hep, _⟩
            · simp at hep
            · injection hep with hid
              obtain ⟨dj, hdj, hdjid, _, hdjb, hdji⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
              have hdeq : d = dj := C.hwf.nodup d hd dj hdj (by rw [hid, hdjid, hbid])
              have hbl : C.dupBinder d.id = lid := by rw [hdeq, hdjb, hbid]
              have hji : C.dupIdx d.id = j := by rw [hdeq, hdji]
              rw [hd_par, hbl, hji]
              by_cases hj0 : j = 0
              · subst hj0; rw [if_pos rfl]; exact ⟨ht1, Or.inl ⟨rfl, by simpa using hS_eq⟩⟩
              · rw [if_neg hj0]
                have hsub : j0 - 1 - (j - 1) = j0 - j := by omega
                exact ⟨ht1, Or.inr (Or.inr ⟨j - 1, by omega, rfl, by rw [hsub]; exact hS_eq⟩)⟩
            · simp at hep
        · -- Case B: Era wire `l1.p1 --id--> er.p0` — impossible for `l1 = lid` (since `lid` has `dupNeg` `d0`)!
          rw [hsrc, hdst]
          constructor
          · intro ⟨_, hdisj⟩
            rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
            · injection hep with hl1_eq
              obtain ⟨d1, hd1, hd1id, hd1tag, hd1b, hd1i⟩ := C.hDupAt_spec bnd hbnd hbtag 0 (by rw [hbid]; omega)
              obtain ⟨e1, he1, he1s, he1d⟩ := C.hSpineWireEx d1 hd1 hd1tag
              obtain ⟨_, _, _, _, _, _, _, hd1_par, _⟩ := C.hDupSpec d1 hd1 hd1tag
              rw [hd1_par, hd1i, if_pos rfl, hd1b, hbid] at he1s
              have he1s' : e1.src = .node l1.id .p1 := he1s.trans (by rw [hl1_eq])
              have hew1 := C.hSrcUniq ew hew e1 he1 (hsrc.trans he1s'.symm)
              have hdd := (hdst.symm.trans (congrArg FamWire.dst hew1)).trans he1d
              injection hdd with hed
              have := C.hwf.nodup er her d1 hd1 hed; rw [this, hd1tag] at hertag; cases hertag
            · simp at hep
            · simp at hep
          · intro ⟨_, hdisj⟩
            rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, _⟩ | ⟨_, _, hep, _⟩
            · simp at hep
            · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
              injection hep with hed
              have := C.hwf.nodup er her dj hdj (by rw [hed, hdjid, hbid]); rw [this, hdjtag] at hertag; cases hertag
            · simp at hep
        · -- Case C: Subterm plug wire — neither endpoint is ever in `PM`!
          constructor
          · intro ⟨_, hdisj⟩
            rcases hs_ep with ⟨hstag, hsrc⟩ | ⟨hstag, hsrc⟩
            · rw [hsrc] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, _⟩ | ⟨_, _, hep, _⟩
              · simp at hep
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                injection hep with hid; have := C.hwf.nodup s hs dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at hstag; cases hstag
              · simp at hep
            · rw [hsrc] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
              · simp at hep
              · simp at hep
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                injection hep with hid; have := C.hwf.nodup s hs dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at hstag; cases hstag
          · intro ⟨_, hdisj⟩
            rcases hdst_disj with hdst | ⟨tnd, htnd, ⟨httag, hdst | hdst, _⟩ | ⟨httag, hdst, _⟩⟩
            · rw [hdst] at hdisj; rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩ <;> cases hep
            · rw [hdst] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, _⟩ | ⟨_, _, hep, _⟩
              · simp at hep
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                injection hep with hid; have := C.hwf.nodup tnd htnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at httag; cases httag
              · simp at hep
            · rw [hdst] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
              · injection hep with hid; have := C.hwf.nodup tnd htnd bnd hbnd (by rw [hid, hbid]); rw [this, hbtag] at httag; cases httag
              · simp at hep
              · simp at hep
            · rw [hdst] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
              · simp at hep
              · simp at hep
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                injection hep with hid; have := C.hwf.nodup tnd htnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at httag; cases httag
        · -- Case D: Variable leaf wire — neither endpoint is ever in `PM`!
          constructor
          · intro ⟨_, hdisj⟩
            rcases hsrc_disj with ⟨hlen0, hsrc⟩ | ⟨j1, hj1, hsrc⟩ | ⟨hlenp, hsrc⟩
            · rw [hsrc] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
              · injection hep with hid; dsimp only [lid] at hid; rw [hid] at hlen0; omega
              · simp at hep
              · simp at hep
            · rw [hsrc] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j1 hj1
                injection hep with hid; have := C.hwf.nodup dj hdj bnd hbnd (by rw [hdjid, hid, hbid]); rw [this, hbtag] at hdjtag; cases hdjtag
              · simp at hep
              · simp at hep
            · rw [hsrc] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
              · simp at hep
              · simp at hep
              · injection hep with hid
                obtain ⟨dj1, hdj1, hdj1id, _, hdj1b, hdj1i⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
                obtain ⟨dj2, hdj2, hdj2id, _, hdj2b, hdj2i⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                have hdeq : dj1 = dj2 := C.hwf.nodup dj1 hdj1 dj2 hdj2 (by rw [hdj1id, hid, hdj2id, hbid])
                have hbeq : l1.id = lid := by rw [← hdj1b, hdeq, hdj2b, hbid]
                have hieq : C.dupLen l1.id - 1 = j := by rw [← hdj1i, hdeq, hdj2i]
                dsimp only [lid, j0] at hbeq hj; rw [hbeq] at hieq; omega
          · intro ⟨_, hdisj⟩
            rcases hdst_disj with ⟨httag, hdst | hdst, _, _⟩ | ⟨httag, hdst, _, _⟩
            · rw [hdst] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨j, hj, hep, _⟩ | ⟨_, _, hep, _⟩
              · simp at hep
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                injection hep with hid; have := C.hwf.nodup tnd htnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at httag; cases httag
              · simp at hep
            · rw [hdst] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
              · injection hep with hid; have := C.hwf.nodup tnd htnd bnd hbnd (by rw [hid, hbid]); rw [this, hbtag] at httag; cases httag
              · simp at hep
              · simp at hep
            · rw [hdst] at hdisj
              rcases hdisj with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
              · simp at hep
              · simp at hep
              · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
                injection hep with hid; have := C.hwf.nodup tnd htnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at httag; cases httag
    -- Every edge inside `PM` is `idFam` or `fanPush`, so its transport is `id` on `Germ r0 PReal.one`!
    let liftM (v : ExpV) (hv : PM v) (z : Germ r0 PReal.one) : Germ r0 v.t := hv.1.symm ▸ z
    have hPM_comm : ∀ (e : ExpEdge net r0) (hs : PM e.src) (hd : PM e.dst) (z : Germ r0 PReal.one),
        e.fwd (liftM e.src hs z) = liftM e.dst hd z := by
      intro e hs hd z
      cases e with
      | lamInt _ _ _ _ t _ _ =>
        have ht1 : PReal.one.add t = PReal.one := hd.1
        have hlt := PReal.lt_add_right PReal.one t; rw [ht1] at hlt; exact False.elim (PReal.lt_irrefl _ hlt)
      | appInt _ _ _ _ t _ _ hgt =>
        have ht1 : t = PReal.one := hs.1
        have hlt := hgt; rw [ht1] at hlt; exact False.elim (PReal.lt_irrefl _ hlt)
      | fanPass nd hnd hfan _ t _ _ hgt =>
        have htag : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
        have hpt : nd.fanPt = CurvePt.const PReal.one := by
          rcases C.hTagOnly nd hnd with h | h | ⟨_, hp⟩ | h <;> first | exact hp | (rw [htag] at h; cases h)
        have ht1 : t = PReal.one := hs.1
        rw [hpt] at hgt; rw [ht1] at hgt; exact False.elim (PReal.lt_irrefl _ hgt)
      | fanPush _ _ _ _ _ _ _ _ => rfl
      | wire ew hew t S hS =>
        rcases C.hWires ew hew with
          ⟨_, _, _, _, _, hw⟩ |
          ⟨l1, hl1, er, her, _, hertag, hsrc, hdst, _⟩ |
          ⟨s, hsnd, hs_ep, _, _⟩ |
          ⟨l1, hl1, _, _, hl1tag, hsrc_disj, _, _, _⟩
        · dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst, liftM]
          have h1 : t = PReal.one := hs.1
          subst h1
          have hwf_id : ∀ (W : HomeoFam) (hW : W = HomeoFam.idFam) (h2 : (W.atR r0).fwd PReal.one = PReal.one)
              (g : Germ r0 PReal.one), germHomeo W g = (h2.symm ▸ g : Germ r0 ((W.atR r0).fwd PReal.one)) := by
            intro W hW; subst hW; intro _ g; exact germHomeo_id g
          exact hwf_id ew.weight hw hd.1 z
        · exfalso; rcases hs.2 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
          · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; injection hep with hl1_eq
            obtain ⟨d1, hd1, _, hd1tag, hd1b, hd1i⟩ := C.hDupAt_spec bnd hbnd hbtag 0 (by rw [hbid]; omega)
            obtain ⟨e1, he1, he1s, he1d⟩ := C.hSpineWireEx d1 hd1 hd1tag
            obtain ⟨_, _, _, _, _, _, _, hd1_par, _⟩ := C.hDupSpec d1 hd1 hd1tag
            rw [hd1_par, hd1i, if_pos rfl, hd1b, hbid] at he1s
            have he1s' : e1.src = .node l1.id .p1 := he1s.trans (by rw [hl1_eq])
            have hew1 := C.hSrcUniq ew hew e1 he1 (hsrc.trans he1s'.symm)
            have hdd := (hdst.symm.trans (congrArg FamWire.dst hew1)).trans he1d
            injection hdd with hed; have := C.hwf.nodup er her d1 hd1 hed; rw [this, hd1tag] at hertag; cases hertag
          · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
          · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
        · exfalso
          rcases hs_ep with ⟨hstag, hsrc⟩ | ⟨hstag, hsrc⟩
          · rcases hs.2 with ⟨hep, _⟩ | ⟨j, hj, hep, _⟩ | ⟨_, _, hep, _⟩
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; injection hep with hid
              obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
              have := C.hwf.nodup s hsnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at hstag; cases hstag
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
          · rcases hs.2 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; injection hep with hid
              obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
              have := C.hwf.nodup s hsnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at hstag; cases hstag
        · exfalso
          rcases hsrc_disj with ⟨hlen0, hsrc⟩ | ⟨j1, hj1, hsrc⟩ | ⟨hlenp, hsrc⟩
          · rcases hs.2 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; injection hep with hid; dsimp only [lid] at hid; rw [hid] at hlen0; omega
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
          · rcases hs.2 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨_, _, hep, _⟩
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; injection hep with hid
              obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j1 hj1
              have := C.hwf.nodup dj hdj bnd hbnd (by rw [hdjid, hid, hbid]); rw [this, hbtag] at hdjtag; cases hdjtag
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
          · rcases hs.2 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; simp at hep
            · dsimp only [ExpEdge.src] at hep; rw [hsrc] at hep; injection hep with hid
              obtain ⟨dj1, hdj1, hdj1id, _, hdj1b, hdj1i⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
              obtain ⟨dj2, hdj2, hdj2id, _, hdj2b, hdj2i⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
              have hdeq : dj1 = dj2 := C.hwf.nodup dj1 hdj1 dj2 hdj2 (by rw [hdj1id, hid, hdj2id, hbid])
              have hbeq : l1.id = lid := by rw [← hdj1b, hdeq, hdj2b, hbid]
              have hieq : C.dupLen l1.id - 1 = j := by rw [← hdj1i, hdeq, hdj2i]
              dsimp only [lid, j0] at hbeq hj; rw [hbeq] at hieq; omega
    have hPM_walk : ∀ {u v : G.V} (p : TWalk G u v) (hu : PM u),
        ∃ hv : PM v, ∀ z : Germ r0 PReal.one, p.transport (liftM u hu z) = liftM v hv z :=
      fun p hu => tgraph_closed_lift_invariant (G := G) PM liftM hPM_closed hPM_comm p hu
    refine ⟨?_, ?_, ?_⟩
    · intro v ⟨p⟩ hfv
      obtain ⟨hv, _⟩ := hPM_walk p hPM_vM
      obtain ⟨_, nd, hnd, ⟨hnt, hep | hep⟩ | ⟨hnt, hep⟩⟩ := hfv
      · rcases hv.2 with ⟨h1, _⟩ | ⟨j, hj, h1, _⟩ | ⟨_, _, h1, _⟩
        · rw [hep] at h1; simp at h1
        · rw [hep] at h1; injection h1 with hid
          obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
          have := C.hwf.nodup nd hnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at hnt; cases hnt
        · rw [hep] at h1; simp at h1
      · rcases hv.2 with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
        · rw [hep] at h1; injection h1 with hid
          have := C.hwf.nodup nd hnd bnd hbnd (by rw [hid, hbid]); rw [this, hbtag] at hnt; cases hnt
        · rw [hep] at h1; simp at h1
        · rw [hep] at h1; simp at h1
      · rcases hv.2 with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨j, hj, h1, _⟩
        · rw [hep] at h1; simp at h1
        · rw [hep] at h1; simp at h1
        · rw [hep] at h1; injection h1 with hid
          obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec bnd hbnd hbtag j (by rw [hbid]; omega)
          have := C.hwf.nodup nd hnd dj hdj (by rw [hid, hdjid, hbid]); rw [this, hdjtag] at hnt; cases hnt
    · intro v mv hmv p
      obtain ⟨hv, htr⟩ := hPM_walk p hPM_vM
      have hhasv : expHasMark net r0 v := by
        unfold G expandedGraph expMark at hmv; dsimp only at hmv
        by_cases h : expHasMark net r0 v; exact h; rw [dif_neg h] at hmv; cases hmv
      obtain ⟨dv, hdv, _, hdv_ep, _, hdv_S⟩ := hhasv
      have hd0_S1 : vM.S PReal.one = [] := by rwa [hvM_t] at hd0_S
      have hv_eq : v = vM := by
        rcases hv.2 with ⟨h1, _⟩ | ⟨j, hj, h1, hS_eq⟩ | ⟨_, _, h1, _⟩
        · rw [hdv_ep] at h1; simp at h1
        · rw [hv.1] at hdv_S; rw [hS_eq, consRepTrue_at, hd0_S1, List.append_nil] at hdv_S
          have hjj0 : j = j0 := by
            by_cases hne : j0 - j = 0; omega
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
            rw [hk, List.replicate_succ] at hdv_S; cases hdv_S
          subst hjj0; simp only [Nat.sub_self, consRepTrue] at hS_eq
          exact ExpV.ext (h1.trans (by rw [hd0_ep, ← hdupAt0])) (hv.1.trans hvM_t.symm) hS_eq
        · rw [hdv_ep] at h1; simp at h1
      subst hv_eq
      have hm_eq : m0 = mv := by rw [hm0] at hmv; injection hmv
      have hinv : ∀ {a b : PReal} (hab : a = b) (g : Germ r0 a), (hab.symm ▸ (hab ▸ g : Germ r0 b) : Germ r0 a) = g := by
        intro a b hab; subst hab; intro _; rfl
      have htr0 := htr (hvM_t ▸ m0)
      have hlm : liftM v hPM_vM (hvM_t ▸ m0) = m0 := hinv hvM_t m0
      rw [hlm] at htr0; rw [htr0, hm_eq]
    · intro v ⟨q⟩ p x
      obtain ⟨hv, _⟩ := hPM_walk q hPM_vM
      obtain ⟨_, htr⟩ := hPM_walk p hv
      have hinv : ∀ {a b : PReal} (hab : a = b) (g : Germ r0 a), (hab.symm ▸ (hab ▸ g : Germ r0 b) : Germ r0 a) = g := by
        intro a b hab; subst hab; intro _; rfl
      have hlv : liftM v hv (hv.1 ▸ x) = x := hinv hv.1 x
      have h := htr (hv.1 ▸ x); rwa [hlv] at h
  -- Reusable polarity & spine-ray lemmas for `hFreeComp`
  have hDupPt : ∀ d ∈ net.nodes, d.tag = .negTag .dupNeg → d.fanPt = CurvePt.const PReal.one := by
    intro d hd hdt
    rcases C.hTagOnly d hd with h | h | ⟨_, hp⟩ | h <;> first | exact hp | (rw [hdt] at h; cases h)
  have hWireSrcNotFree : ∀ ew ∈ net.wires, ∀ nd ∈ net.nodes,
      (nd.tag = .negTag .app → ew.src ≠ .node nd.id .p0 ∧ ew.src ≠ .node nd.id .p1) ∧
      (nd.tag = .posTag .lam → ew.src ≠ .node nd.id .p2) ∧
      (nd.tag = .negTag .dupNeg → ew.src ≠ .node nd.id .p0) ∧
      (nd.tag = .negTag .eraNeg → ew.src ≠ .node nd.id .p0) := by
    intro ew hew nd hnd
    have hsrc_class : (∃ s ∈ net.nodes, s.tag = .posTag .lam ∧ (ew.src = .node s.id .p0 ∨ ew.src = .node s.id .p1)) ∨
        (∃ s ∈ net.nodes, s.tag = .negTag .app ∧ ew.src = .node s.id .p2) ∨
        (∃ s ∈ net.nodes, s.tag = .negTag .dupNeg ∧ (ew.src = .node s.id .p1 ∨ ew.src = .node s.id .p2)) := by
      rcases C.hWires ew hew with
        ⟨d, hd, hdtag, hsrc, _, _⟩ | ⟨l1, hl1, _, _, hl1tag, _, hsrc, _, _⟩ |
        ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩, _, _⟩ | ⟨l1, hl1, _, _, hl1tag, hs_d, _, _, _⟩
      · obtain ⟨b1, hb1, hb1id, hb1tag, hdlt, _, _, hdpar, _⟩ := C.hDupSpec d hd hdtag
        rw [hsrc, hdpar]
        by_cases h0 : C.dupIdx d.id = 0
        · rw [if_pos h0]; exact Or.inl ⟨b1, hb1, hb1tag, Or.inr (by rw [hb1id])⟩
        · rw [if_neg h0]
          obtain ⟨dp, hdp, hdpid, hdptag, _, _⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
          exact Or.inr (Or.inr ⟨dp, hdp, hdptag, Or.inr (by rw [hdpid, hb1id])⟩)
      · exact Or.inl ⟨l1, hl1, hl1tag, Or.inr hsrc⟩
      · exact Or.inl ⟨s, hs, h1, Or.inl h2⟩
      · exact Or.inr (Or.inl ⟨s, hs, h1, h2⟩)
      · rcases hs_d with ⟨_, hsrc⟩ | ⟨j1, hj1, hsrc⟩ | ⟨hp, hsrc⟩
        · exact Or.inl ⟨l1, hl1, hl1tag, Or.inr hsrc⟩
        · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j1 hj1
          exact Or.inr (Or.inr ⟨dj, hdj, hdjtag, Or.inl (by rw [hsrc, hdjid])⟩)
        · obtain ⟨dj, hdj, hdjid, hdjtag, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
          exact Or.inr (Or.inr ⟨dj, hdj, hdjtag, Or.inr (by rw [hsrc, hdjid])⟩)
    refine ⟨fun hnt => ⟨fun h => ?_, fun h => ?_⟩, fun hnt h => ?_, fun hnt h => ?_, fun hnt h => ?_⟩
    all_goals
      rcases hsrc_class with ⟨s, hs, hst, hs1 | hs1⟩ | ⟨s, hs, hst, hs1⟩ | ⟨s, hs, hst, hs1 | hs1⟩ <;>
        (rw [hs1] at h; try simp at h) <;>
        (have heq := C.hwf.nodup s hs nd hnd h; rw [heq, hnt] at hst; cases hst)
  have hWireDstNeg : ∀ ew ∈ net.wires, ∀ nd ∈ net.nodes,
      (nd.tag = .posTag .lam → ew.dst ≠ .node nd.id .p0 ∧ ew.dst ≠ .node nd.id .p1) ∧
      (nd.tag = .negTag .app → ew.dst ≠ .node nd.id .p2) ∧
      (nd.tag = .negTag .dupNeg → ew.dst ≠ .node nd.id .p1 ∧ ew.dst ≠ .node nd.id .p2) := by
    intro ew hew nd hnd
    have hdst_class : ew.dst = .root ∨
        (∃ t ∈ net.nodes, t.tag = .negTag .dupNeg ∧ ew.dst = .node t.id .p0) ∨
        (∃ t ∈ net.nodes, t.tag = .negTag .eraNeg ∧ ew.dst = .node t.id .p0) ∨
        (∃ t ∈ net.nodes, t.tag = .negTag .app ∧ (ew.dst = .node t.id .p0 ∨ ew.dst = .node t.id .p1)) ∨
        (∃ t ∈ net.nodes, t.tag = .posTag .lam ∧ ew.dst = .node t.id .p2) := by
      rcases C.hWires ew hew with
        ⟨d, hd, hdtag, _, hdst, _⟩ | ⟨_, _, er, her, _, hertag, _, hdst, _⟩ |
        ⟨_, _, _, _, hdst | ⟨t, ht, ⟨htt, h1, _⟩ | ⟨htt, h1, _⟩⟩⟩ |
        ⟨_, _, t, ht, _, _, ⟨htt, h1, _, _⟩ | ⟨htt, h1, _, _⟩, _, _⟩
      · exact Or.inr (Or.inl ⟨d, hd, hdtag, hdst⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨er, her, hertag, hdst⟩))
      · exact Or.inl hdst
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, htt, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, htt, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, htt, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, htt, h1⟩)))
    refine ⟨fun hnt => ⟨fun h => ?_, fun h => ?_⟩, fun hnt h => ?_, fun hnt => ⟨fun h => ?_, fun h => ?_⟩⟩
    all_goals
      rcases hdst_class with hd1 | ⟨t, ht, htt, hd1⟩ | ⟨t, ht, htt, hd1⟩ | ⟨t, ht, htt, hd1 | hd1⟩ | ⟨t, ht, htt, hd1⟩ <;>
        (rw [hd1] at h; try simp at h) <;>
        (have heq := C.hwf.nodup t ht nd hnd h; rw [heq, hnt] at htt; cases htt)
  -- Universal spine-ray predicate `onSpineRay` & its exact closure/uniqueness theorems!
  let onSpineRay (lid : FamNode) (ew : FamWire) (u : PReal) (Su : TailS) (v : ExpV) : Prop :=
    v.t = u ∧ (
      (C.dupLen lid.id = 0 ∧ ew.src = .node lid.id .p1 ∧ v.ep = .node lid.id .p1 ∧ v.S = Su) ∨
      (∃ j0 < C.dupLen lid.id, ew.src = .node (C.dupAt lid.id j0) .p1 ∧ (
        (v.ep = .node (C.dupAt lid.id j0) .p1 ∧ v.S = Su) ∨
        (v.ep = .node lid.id .p1 ∧ v.S = consRepTrue PReal.one j0 (consAt PReal.one false Su)) ∨
        (∃ j ≤ j0, v.ep = .node (C.dupAt lid.id j) .p0 ∧ v.S = consRepTrue PReal.one (j0 - j) (consAt PReal.one false Su)) ∨
        (∃ j < j0, v.ep = .node (C.dupAt lid.id j) .p2 ∧ v.S = consRepTrue PReal.one (j0 - 1 - j) (consAt PReal.one false Su)))) ∨
      (0 < C.dupLen lid.id ∧ ew.src = .node (C.dupAt lid.id (C.dupLen lid.id - 1)) .p2 ∧ (
        (v.ep = .node lid.id .p1 ∧ v.S = consRepTrue PReal.one (C.dupLen lid.id) Su) ∨
        (∃ j < C.dupLen lid.id, v.ep = .node (C.dupAt lid.id j) .p0 ∧ v.S = consRepTrue PReal.one (C.dupLen lid.id - j) Su) ∨
        (∃ j < C.dupLen lid.id, v.ep = .node (C.dupAt lid.id j) .p2 ∧ v.S = consRepTrue PReal.one (C.dupLen lid.id - 1 - j) Su))))
  have hSpineEpInfo : ∀ {lid ew u Su v}, lid ∈ net.nodes → lid.tag = .posTag .lam →
      onSpineRay lid ew u Su v →
      (v.ep = .node lid.id .p1) ∨
      (∃ j < C.dupLen lid.id, ∃ d ∈ net.nodes, d.id = C.dupAt lid.id j ∧ d.tag = .negTag .dupNeg ∧
        C.dupBinder d.id = lid.id ∧ C.dupIdx d.id = j ∧
        (v.ep = .node d.id .p0 ∨ v.ep = .node d.id .p1 ∨ v.ep = .node d.id .p2)) := by
    intro lid ew u Su v hlid hltag ⟨_, h⟩
    rcases h with ⟨_, _, hep, _⟩ | ⟨j0, hj0, _, h1 | h1 | ⟨j, hj, hep, _⟩ | ⟨j, hj, hep, _⟩⟩ |
                  ⟨hpos, _, h1 | ⟨j, hj, hep, _⟩ | ⟨j, hj, hep, _⟩⟩
    · exact Or.inl hep
    · obtain ⟨d, hd, hdid, hdt, hdb, hdi⟩ := C.hDupAt_spec lid hlid hltag j0 hj0
      exact Or.inr ⟨j0, hj0, d, hd, hdid, hdt, hdb, hdi, Or.inr (Or.inl (by rw [hdid]; exact h1.1))⟩
    · exact Or.inl h1.1
    · obtain ⟨d, hd, hdid, hdt, hdb, hdi⟩ := C.hDupAt_spec lid hlid hltag j (by omega)
      exact Or.inr ⟨j, by omega, d, hd, hdid, hdt, hdb, hdi, Or.inl (by rw [hdid]; exact hep)⟩
    · obtain ⟨d, hd, hdid, hdt, hdb, hdi⟩ := C.hDupAt_spec lid hlid hltag j (by omega)
      exact Or.inr ⟨j, by omega, d, hd, hdid, hdt, hdb, hdi, Or.inr (Or.inr (by rw [hdid]; exact hep))⟩
    · exact Or.inl h1.1
    · obtain ⟨d, hd, hdid, hdt, hdb, hdi⟩ := C.hDupAt_spec lid hlid hltag j hj
      exact Or.inr ⟨j, hj, d, hd, hdid, hdt, hdb, hdi, Or.inl (by rw [hdid]; exact hep)⟩
    · obtain ⟨d, hd, hdid, hdt, hdb, hdi⟩ := C.hDupAt_spec lid hlid hltag j hj
      exact Or.inr ⟨j, hj, d, hd, hdid, hdt, hdb, hdi, Or.inr (Or.inr (by rw [hdid]; exact hep))⟩
  have hSpineNotFree : ∀ {lid ew u Su v}, lid ∈ net.nodes → lid.tag = .posTag .lam →
      onSpineRay lid ew u Su v → ¬ G.isFree v := by
    rintro lid ew u Su v hlid hltag hray ⟨_, nd, hnd, ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩⟩
    all_goals
      rcases hSpineEpInfo hlid hltag hray with hep | ⟨_, _, d, hd, _, hdt, _, _, hep | hep | hep⟩ <;>
        (rw [h1] at hep; try simp at hep)
    · have := C.hwf.nodup nd hnd d hd hep; rw [this, hdt] at hnt; cases hnt
    · have := C.hwf.nodup nd hnd lid hlid hep; rw [this, hltag] at hnt; cases hnt
    · have := C.hwf.nodup nd hnd d hd hep; rw [this, hdt] at hnt; cases hnt
    · have := C.hwf.nodup nd hnd d hd hep; rw [this, hdt] at hnt; cases hnt
  have hSpineRay_uniq : ∀ {l1 l2 ew1 ew2 u1 u2 S1 S2 v},
      l1 ∈ net.nodes → l1.tag = .posTag .lam → ew1 ∈ net.wires →
      l2 ∈ net.nodes → l2.tag = .posTag .lam → ew2 ∈ net.wires →
      onSpineRay l1 ew1 u1 S1 v → onSpineRay l2 ew2 u2 S2 v → l1 = l2 ∧ ew1 = ew2 := by
    intro l1 l2 ew1 ew2 u1 u2 S1 S2 v hl1 hlt1 hew1 hl2 hlt2 hew2 hr1 hr2
    have hl_eq : l1 = l2 := by
      rcases hSpineEpInfo hl1 hlt1 hr1 with hp1 | ⟨_, _, d1, hd1, _, hdt1, hdb1, _, hp1 | hp1 | hp1⟩ <;>
      rcases hSpineEpInfo hl2 hlt2 hr2 with hp2 | ⟨_, _, d2, hd2, _, hdt2, hdb2, _, hp2 | hp2 | hp2⟩ <;>
      (rw [hp1] at hp2; try simp at hp2)
      · exact C.hwf.nodup l1 hl1 l2 hl2 hp2
      · have := C.hwf.nodup l1 hl1 d2 hd2 hp2; rw [this, hdt2] at hlt1; cases hlt1
      · have := C.hwf.nodup d1 hd1 d2 hd2 hp2; exact C.hwf.nodup l1 hl1 l2 hl2 (by rw [← hdb1, this, hdb2])
      · have := C.hwf.nodup d1 hd1 l2 hl2 hp2; rw [this, hlt2] at hdt1; cases hdt1
      · have := C.hwf.nodup d1 hd1 d2 hd2 hp2; exact C.hwf.nodup l1 hl1 l2 hl2 (by rw [← hdb1, this, hdb2])
      · have := C.hwf.nodup d1 hd1 d2 hd2 hp2; exact C.hwf.nodup l1 hl1 l2 hl2 (by rw [← hdb1, this, hdb2])
    subst hl_eq
    refine ⟨rfl, C.hSrcUniq ew1 hew1 ew2 hew2 ?_⟩
    rcases hr1.2 with ⟨hl0, hs1, hp1, _⟩ | ⟨j1, hj1, hs1, h1⟩ | ⟨hpos, hs1, h1⟩ <;>
    rcases hr2.2 with ⟨hl0', hs2, hp2, _⟩ | ⟨j2, hj2, hs2, h2⟩ | ⟨hpos', hs2, h2⟩
    · exact hs1.trans hs2.symm
    · omega
    · omega
    · omega
    · -- Both `.p1` leaves: prove `j1 = j2`!
      have hjj : j1 = j2 := by
        rcases h1 with ⟨hp1, _⟩ | ⟨hp1, hS1⟩ | ⟨a1, ha1, hp1, hS1⟩ | ⟨a1, ha1, hp1, hS1⟩ <;>
        rcases h2 with ⟨hp2, _⟩ | ⟨hp2, hS2⟩ | ⟨a2, ha2, hp2, hS2⟩ | ⟨a2, ha2, hp2, hS2⟩ <;>
        (rw [hp1] at hp2; try simp at hp2)
        · obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 j1 hj1
          obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 j2 hj2
          have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hp2]); rw [← hd1i, this, hd2i]
        · obtain ⟨d1, hd1, hd1id, hd1t, _, _⟩ := C.hDupAt_spec l1 hl1 hlt1 j1 hj1
          have := C.hwf.nodup d1 hd1 l1 hl1 (by rw [hd1id, hp2]); rw [this, hlt1] at hd1t; cases hd1t
        · obtain ⟨d2, hd2, hd2id, hd2t, _, _⟩ := C.hDupAt_spec l1 hl1 hlt1 j2 hj2
          have := C.hwf.nodup l1 hl1 d2 hd2 (by rw [hd2id]; exact hp2); rw [this, hd2t] at hlt1; cases hlt1
        · have heqS := congrFun (hS1.symm.trans hS2) PReal.one
          rw [consRepTrue_at, consRepTrue_at] at heqS
          unfold consAt at heqS; simp only [↓reduceIte] at heqS
          by_cases hlt : j1 < j2
          · exact False.elim (spine_codes_disjoint hlt heqS)
          · by_cases hgt : j2 < j1
            · exact False.elim (spine_codes_disjoint hgt heqS.symm)
            · omega
        · obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 a1 (by omega)
          obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 a2 (by omega)
          have ha_eq : a1 = a2 := by have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hp2]); rw [← hd1i, this, hd2i]
          subst ha_eq
          have heqS := congrFun (hS1.symm.trans hS2) PReal.one
          rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
          by_cases hlt : j1 - a1 < j2 - a1
          · exact False.elim (spine_codes_disjoint hlt heqS)
          · by_cases hgt : j2 - a1 < j1 - a1
            · exact False.elim (spine_codes_disjoint hgt heqS.symm)
            · omega
        · obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 a1 (by omega)
          obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 a2 (by omega)
          have ha_eq : a1 = a2 := by have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hp2]); rw [← hd1i, this, hd2i]
          subst ha_eq
          have heqS := congrFun (hS1.symm.trans hS2) PReal.one
          rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
          by_cases hlt : j1 - 1 - a1 < j2 - 1 - a1
          · exact False.elim (spine_codes_disjoint hlt heqS)
          · by_cases hgt : j2 - 1 - a1 < j1 - 1 - a1
            · exact False.elim (spine_codes_disjoint hgt heqS.symm)
            · omega
      rw [hs1, hs2, hjj]
    · -- `.p1` leaf vs last `.p2` leaf: IMPOSSIBLE by `spine_codes_disjoint`!
      exfalso
      rcases h1 with ⟨hp1, _⟩ | ⟨hp1, hS1⟩ | ⟨a1, ha1, hp1, hS1⟩ | ⟨a1, ha1, hp1, hS1⟩ <;>
      rcases h2 with ⟨hp2, hS2⟩ | ⟨a2, ha2, hp2, hS2⟩ | ⟨a2, ha2, hp2, hS2⟩ <;>
      (rw [hp1] at hp2; try simp at hp2)
      · obtain ⟨d1, hd1, hd1id, hd1t, _, _⟩ := C.hDupAt_spec l1 hl1 hlt1 j1 hj1
        have := C.hwf.nodup d1 hd1 l1 hl1 (by rw [hd1id, hp2]); rw [this, hlt1] at hd1t; cases hd1t
      · have heqS := congrFun (hS1.symm.trans hS2) PReal.one
        rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
        exact spine_codes_disjoint hj1 heqS
      · obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 a1 (by omega)
        obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 a2 ha2
        have ha_eq : a1 = a2 := by have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hp2]); rw [← hd1i, this, hd2i]
        subst ha_eq
        have heqS := congrFun (hS1.symm.trans hS2) PReal.one
        rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
        exact spine_codes_disjoint (by omega : j1 - a1 < C.dupLen l1.id - a1) heqS
      · obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 a1 (by omega)
        obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 a2 ha2
        have ha_eq : a1 = a2 := by have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hp2]); rw [← hd1i, this, hd2i]
        subst ha_eq
        have heqS := congrFun (hS1.symm.trans hS2) PReal.one
        rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
        exact spine_codes_disjoint (by omega : j1 - 1 - a1 < C.dupLen l1.id - 1 - a1) heqS
    · omega
    · -- symmetric: last `.p2` vs `.p1` leaf
      exfalso
      rcases h2 with ⟨hp2, _⟩ | ⟨hp2, hS2⟩ | ⟨a2, ha2, hp2, hS2⟩ | ⟨a2, ha2, hp2, hS2⟩ <;>
      rcases h1 with ⟨hp1, hS1⟩ | ⟨a1, ha1, hp1, hS1⟩ | ⟨a1, ha1, hp1, hS1⟩ <;>
      (rw [hp2] at hp1; try simp at hp1)
      · obtain ⟨d2, hd2, hd2id, hd2t, _, _⟩ := C.hDupAt_spec l1 hl1 hlt1 j2 hj2
        have := C.hwf.nodup d2 hd2 l1 hl1 (by rw [hd2id, hp1]); rw [this, hlt1] at hd2t; cases hd2t
      · have heqS := congrFun (hS2.symm.trans hS1) PReal.one
        rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
        exact spine_codes_disjoint hj2 heqS
      · obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 a2 (by omega)
        obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 a1 ha1
        have ha_eq : a2 = a1 := by have := C.hwf.nodup d2 hd2 d1 hd1 (by rw [hd2id, hd1id, hp1]); rw [← hd2i, this, hd1i]
        subst ha_eq
        have heqS := congrFun (hS2.symm.trans hS1) PReal.one
        rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
        exact spine_codes_disjoint (by omega : j2 - a2 < C.dupLen l1.id - a2) heqS
      · obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hlt1 a2 (by omega)
        obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hlt1 a1 ha1
        have ha_eq : a2 = a1 := by have := C.hwf.nodup d2 hd2 d1 hd1 (by rw [hd2id, hd1id, hp1]); rw [← hd2i, this, hd1i]
        subst ha_eq
        have heqS := congrFun (hS2.symm.trans hS1) PReal.one
        rw [consRepTrue_at, consRepTrue_at] at heqS; unfold consAt at heqS; simp only [↓reduceIte] at heqS
        exact spine_codes_disjoint (by omega : j2 - 1 - a2 < C.dupLen l1.id - 1 - a2) heqS
    · exact hs1.trans hs2.symm
  -- Exact closure of `onSpineRay` under EVERY non-`ew` edge (with transport `id`), plus boundary at `ew`!
  have hSpineRay_edge : ∀ {lid ew u Su}, lid ∈ net.nodes → lid.tag = .posTag .lam →
      ew ∈ net.wires → u.le PReal.one →
      ((C.dupLen lid.id = 0 ∧ ew.src = .node lid.id .p1) ∨
       (∃ j0 < C.dupLen lid.id, ew.src = .node (C.dupAt lid.id j0) .p1) ∨
       (0 < C.dupLen lid.id ∧ ew.src = .node (C.dupAt lid.id (C.dupLen lid.id - 1)) .p2)) →
      ∀ e : ExpEdge net r0,
        (∀ t S hS hew, e ≠ .wire ew hew t S hS) →
        (onSpineRay lid ew u Su e.src ↔ onSpineRay lid ew u Su e.dst) ∧
        (∀ (hs : onSpineRay lid ew u Su e.src) (hd : onSpineRay lid ew u Su e.dst) (z : Germ r0 u),
          e.fwd (hs.1.symm ▸ z) = (hd.1.symm ▸ z)) := by
    intro lid ew u Su hlid hltag hew hu_le1 hleaf e hne_ew
    cases e with
    | lamInt nd hnd htag slot t S hS =>
      have hns : ¬ onSpineRay lid ew u Su (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).src := by
        intro h; rcases hSpineEpInfo hlid hltag h with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩ <;>
        (dsimp only [ExpEdge.src] at hp; try simp at hp)
        have := C.hwf.nodup nd hnd d hd hp; rw [this, hdt] at htag; cases htag
      have hndst : ¬ onSpineRay lid ew u Su (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).dst := by
        intro h; have hlt := PReal.lt_add_right PReal.one t; have h1 : PReal.one.add t = u := h.1; rw [h1] at hlt
        exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le1)
      exact ⟨⟨fun h => False.elim (hns h), fun h => False.elim (hndst h)⟩, fun h => False.elim (hns h)⟩
    | appInt _ _ _ _ t _ _ hgt =>
      have hns : ∀ v : ExpV, v.t = t → ¬ onSpineRay lid ew u Su v := fun v hvt h => by
        have hlt := hgt; rw [← hvt, h.1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le1)
      exact ⟨⟨fun h => False.elim (hns _ rfl h), fun h => False.elim (hns _ rfl h)⟩, fun h => False.elim (hns _ rfl h)⟩
    | fanPass nd hnd hfan _ t _ _ hgt =>
      have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
      rw [hDupPt nd hnd hdt] at hgt
      have hns : ∀ v : ExpV, v.t = t → ¬ onSpineRay lid ew u Su v := fun v hvt h => by
        have hlt := hgt; rw [← hvt, h.1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le1)
      exact ⟨⟨fun h => False.elim (hns _ rfl h), fun h => False.elim (hns _ rfl h)⟩, fun h => False.elim (hns _ rfl h)⟩
    | fanPush nd hnd hfan slot t S hS hle =>
      have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
      have hpt := hDupPt nd hnd hdt
      refine ⟨?_, fun _ _ _ => rfl⟩
      dsimp only [onSpineRay, ExpEdge.src, ExpEdge.dst]; rw [hpt]; dsimp only [CurvePt.const]
      constructor
      · intro ⟨htu, hdisj⟩
        rcases hdisj with ⟨hl0, hse, hep, _⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
        · cases slot <;> simp at hep
          have := C.hwf.nodup nd hnd lid hlid hep; rw [this, hltag] at hdt; cases hdt
        · rcases h1 with ⟨hep, hS_eq⟩ | ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, hS_eq⟩
          · cases slot <;> simp at hep
            refine ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inr (Or.inl ⟨j0, Nat.le_refl _, by rw [hep], ?_⟩))⟩)⟩
            simp only [Nat.sub_self, consRepTrue, hS_eq]
          · cases slot <;> simp at hep
            have := C.hwf.nodup nd hnd lid hlid hep; rw [this, hltag] at hdt; cases hdt
          · cases slot <;> simp at hep
          · cases slot <;> simp at hep
            have hsub : j0 - j = (j0 - 1 - j) + 1 := by omega
            refine ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inr (Or.inl ⟨j, Nat.le_of_lt hj, by rw [hep], ?_⟩))⟩)⟩
            rw [hsub, hS_eq]; rfl
        · rcases h1 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, hS_eq⟩
          · cases slot <;> simp at hep
            have := C.hwf.nodup nd hnd lid hlid hep; rw [this, hltag] at hdt; cases hdt
          · cases slot <;> simp at hep
          · cases slot <;> simp at hep
            have hsub : C.dupLen lid.id - j = (C.dupLen lid.id - 1 - j) + 1 := by omega
            refine ⟨htu, Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inl ⟨j, hj, by rw [hep], ?_⟩)⟩)⟩
            rw [hsub, hS_eq]; rfl
      · intro ⟨htu, hdisj⟩
        rcases hdisj with ⟨_, _, hep, _⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
        · simp at hep
        · rcases h1 with ⟨hep, _⟩ | ⟨hep, _⟩ | ⟨j, hj, hep, hS_eq⟩ | ⟨_, _, hep, _⟩
          · simp at hep
          · simp at hep
          · injection hep with hid
            by_cases hjj0 : j = j0
            · rw [hjj0] at hS_eq hid; simp only [Nat.sub_self, consRepTrue] at hS_eq
              obtain ⟨hsl, hS'⟩ := consAt_inj hS_eq; subst hsl
              exact ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inl ⟨by rw [hid]; rfl, hS'⟩⟩)⟩
            · have hsub : j0 - j = (j0 - 1 - j) + 1 := by omega
              rw [hsub] at hS_eq
              obtain ⟨hsl, hS'⟩ := consAt_inj hS_eq; subst hsl
              exact ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inr (Or.inr ⟨j, by omega, by rw [hid]; rfl, hS'⟩))⟩)⟩
          · simp at hep
        · rcases h1 with ⟨hep, _⟩ | ⟨j, hj, hep, hS_eq⟩ | ⟨_, _, hep, _⟩
          · simp at hep
          · injection hep with hid
            have hsub : C.dupLen lid.id - j = (C.dupLen lid.id - 1 - j) + 1 := by omega
            rw [hsub] at hS_eq
            obtain ⟨hsl, hS'⟩ := consAt_inj hS_eq; subst hsl
            exact ⟨htu, Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inr ⟨j, hj, by rw [hid]; rfl, hS'⟩)⟩)⟩
          · simp at hep
    | wire ew1 hew1 t S hS =>
      have hne_w : ew1 ≠ ew := fun heq => by subst heq; exact hne_ew t S hS hew1 rfl
      rcases C.hWires ew1 hew1 with
        ⟨d, hd, hdtag, hsrc1, hdst1, hw1⟩ |
        ⟨l1, hl1, er, her, hl1tag, hertag, hsrc1, hdst1, _⟩ |
        ⟨s, hs, hs_ep, _, hdst1_c⟩ |
        ⟨l1, hl1, tnd, htnd, hl1tag, hs1_d, hdst1_d, _, _⟩
      · -- Case A: Spine wire `dupParent d.id --id--> d.p0`
        obtain ⟨b1, hb1, hb1id, hb1tag, hd_lt, hd_at, _, hd_par, _⟩ := C.hDupSpec d hd hdtag
        have hSt : pushTail Homeo0.idH t S = S := pushTail_id hS
        have hiff : onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).src ↔
            onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).dst := by
          dsimp only [onSpineRay, ExpEdge.src, ExpEdge.dst]; rw [hw1, hsrc1, hdst1]
          dsimp only [HomeoFam.idFam, HomeoFam.const]; rw [hSt]; dsimp only [Homeo0.idH, id]
          constructor
          · intro ⟨htu, hdisj⟩
            rcases hdisj with ⟨hl0, hse, hep, _⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
            · exfalso; exact hne_w (C.hSrcUniq ew1 hew1 ew hew (hsrc1.trans (hep.trans hse.symm)))
            · rcases h1 with ⟨hep, _⟩ | ⟨hep, hS_eq⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, hS_eq⟩
              · exfalso; exact hne_w (C.hSrcUniq ew1 hew1 ew hew (hsrc1.trans (hep.trans hse.symm)))
              · rw [hd_par] at hep
                by_cases h0 : C.dupIdx d.id = 0
                · rw [if_pos h0] at hep; injection hep with hbl
                  have hdeq : d.id = C.dupAt lid.id 0 := by rw [← hbl, ← h0, hd_at]
                  exact ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inr (Or.inl ⟨0, Nat.zero_le _, by rw [hdeq], by simpa using hS_eq⟩))⟩)⟩
                · rw [if_neg h0] at hep; simp at hep
              · rw [hd_par] at hep; split at hep <;> simp at hep
              · rw [hd_par] at hep
                by_cases h0 : C.dupIdx d.id = 0
                · rw [if_pos h0] at hep; simp at hep
                · rw [if_neg h0] at hep; injection hep with hprev
                  obtain ⟨dp1, hdp1, hdp1id, _, hdp1b, hdp1i⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
                  obtain ⟨dp2, hdp2, hdp2id, _, hdp2b, hdp2i⟩ := C.hDupAt_spec lid hlid hltag j (by omega)
                  have hdeq : dp1 = dp2 := C.hwf.nodup dp1 hdp1 dp2 hdp2 (by rw [hdp1id, hdp2id, hb1id, hprev])
                  have hbl : C.dupBinder d.id = lid.id := by rw [← hb1id, ← hdp1b, hdeq, hdp2b]
                  have hji : C.dupIdx d.id = j + 1 := by
                    have := congrArg C.dupIdx (congrArg FamNode.id hdeq); rw [hdp1i, hdp2i] at this; omega
                  have hdat : d.id = C.dupAt lid.id (j + 1) := by rw [← hbl, ← hji, hd_at]
                  have hsub : j0 - (j + 1) = j0 - 1 - j := by omega
                  exact ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, by rw [hdat], by rw [hsub]; exact hS_eq⟩))⟩)⟩
            · rcases h1 with ⟨hep, hS_eq⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, hS_eq⟩
              · rw [hd_par] at hep
                by_cases h0 : C.dupIdx d.id = 0
                · rw [if_pos h0] at hep; injection hep with hbl
                  have hdeq : d.id = C.dupAt lid.id 0 := by rw [← hbl, ← h0, hd_at]
                  exact ⟨htu, Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inl ⟨0, hpos, by rw [hdeq], by simpa using hS_eq⟩)⟩)⟩
                · rw [if_neg h0] at hep; simp at hep
              · rw [hd_par] at hep; split at hep <;> simp at hep
              · by_cases hlast : j = C.dupLen lid.id - 1
                · exfalso; subst hlast; exact hne_w (C.hSrcUniq ew1 hew1 ew hew (hsrc1.trans (hep.trans hse.symm)))
                · rw [hd_par] at hep
                  by_cases h0 : C.dupIdx d.id = 0
                  · rw [if_pos h0] at hep; simp at hep
                  · rw [if_neg h0] at hep; injection hep with hprev
                    obtain ⟨dp1, hdp1, hdp1id, _, hdp1b, hdp1i⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
                    obtain ⟨dp2, hdp2, hdp2id, _, hdp2b, hdp2i⟩ := C.hDupAt_spec lid hlid hltag j hj
                    have hdeq : dp1 = dp2 := C.hwf.nodup dp1 hdp1 dp2 hdp2 (by rw [hdp1id, hdp2id, hb1id, hprev])
                    have hbl : C.dupBinder d.id = lid.id := by rw [← hb1id, ← hdp1b, hdeq, hdp2b]
                    have hji : C.dupIdx d.id = j + 1 := by
                      have := congrArg C.dupIdx (congrArg FamNode.id hdeq); rw [hdp1i, hdp2i] at this; omega
                    have hdat : d.id = C.dupAt lid.id (j + 1) := by rw [← hbl, ← hji, hd_at]
                    have hsub : C.dupLen lid.id - (j + 1) = C.dupLen lid.id - 1 - j := by omega
                    exact ⟨htu, Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inl ⟨j + 1, by omega, by rw [hdat], by rw [hsub]; exact hS_eq⟩)⟩)⟩
          · intro ⟨htu, hdisj⟩
            rcases hdisj with ⟨_, _, hep, _⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
            · simp at hep
            · rcases h1 with ⟨hep, _⟩ | ⟨hep, _⟩ | ⟨j, hj, hep, hS_eq⟩ | ⟨_, _, hep, _⟩
              · simp at hep
              · simp at hep
              · injection hep with hid
                obtain ⟨dj, hdj, hdjid, _, hdjb, hdji⟩ := C.hDupAt_spec lid hlid hltag j (by omega)
                have hdeq : d = dj := C.hwf.nodup d hd dj hdj (by rw [hid, hdjid])
                have hbl : C.dupBinder d.id = lid.id := by rw [hdeq, hdjb]
                have hji : C.dupIdx d.id = j := by rw [hdeq, hdji]
                rw [hd_par, hbl, hji]
                by_cases hj0' : j = 0
                · subst hj0'; rw [if_pos rfl]
                  exact ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inl ⟨rfl, by simpa using hS_eq⟩)⟩)⟩
                · rw [if_neg hj0']
                  have hsub : j0 - 1 - (j - 1) = j0 - j := by omega
                  exact ⟨htu, Or.inr (Or.inl ⟨j0, hj0, hse, Or.inr (Or.inr (Or.inr ⟨j - 1, by omega, rfl, by rw [hsub]; exact hS_eq⟩))⟩)⟩
              · simp at hep
            · rcases h1 with ⟨hep, _⟩ | ⟨j, hj, hep, hS_eq⟩ | ⟨_, _, hep, _⟩
              · simp at hep
              · injection hep with hid
                obtain ⟨dj, hdj, hdjid, _, hdjb, hdji⟩ := C.hDupAt_spec lid hlid hltag j hj
                have hdeq : d = dj := C.hwf.nodup d hd dj hdj (by rw [hid, hdjid])
                have hbl : C.dupBinder d.id = lid.id := by rw [hdeq, hdjb]
                have hji : C.dupIdx d.id = j := by rw [hdeq, hdji]
                rw [hd_par, hbl, hji]
                by_cases hj0' : j = 0
                · subst hj0'; rw [if_pos rfl]
                  exact ⟨htu, Or.inr (Or.inr ⟨hpos, hse, Or.inl ⟨rfl, by simpa using hS_eq⟩⟩)⟩
                · rw [if_neg hj0']
                  have hsub : C.dupLen lid.id - 1 - (j - 1) = C.dupLen lid.id - j := by omega
                  exact ⟨htu, Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inr ⟨j - 1, by omega, rfl, by rw [hsub]; exact hS_eq⟩)⟩)⟩
              · simp at hep
        refine ⟨hiff, fun hs hd z => ?_⟩
        dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst]
        have ht1 : t = u := hs.1; subst ht1
        have hwf_id : ∀ (W : HomeoFam) (hW : W = HomeoFam.idFam) (h2 : (W.atR r0).fwd t = t) (g : Germ r0 t),
            germHomeo W g = (h2.symm ▸ g : Germ r0 ((W.atR r0).fwd t)) := by
          intro W hW; subst hW; intro _ g; exact germHomeo_id g
        exact hwf_id ew1.weight hw1 hd.1 z
      · -- Case B: Era wire `l1.p1 → er.p0`: impossible (`l1 ≠ lid` since `lid` has `ew` or `dupNeg` at `lid.p1`)!
        have hns : ¬ onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).src := by
          intro h; rcases hSpineEpInfo hlid hltag h with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩ <;>
          (dsimp only [ExpEdge.src] at hp; rw [hsrc1] at hp; try simp at hp)
          · rcases hleaf with ⟨_, hse⟩ | ⟨j0, hj0, _⟩ | ⟨hpos, _⟩
            · exact hne_w (C.hSrcUniq ew1 hew1 ew hew (hsrc1.trans (by rw [hp, hse])))
            · obtain ⟨d0, hd0, _, hd0t, hd0b, hd0i⟩ := C.hDupAt_spec lid hlid hltag 0 (by omega)
              obtain ⟨es, hes, hess, hesd⟩ := C.hSpineWireEx d0 hd0 hd0t
              obtain ⟨_, _, _, _, _, _, _, hd0par, _⟩ := C.hDupSpec d0 hd0 hd0t
              rw [hd0par, hd0i, if_pos rfl, hd0b] at hess
              have hew_s := C.hSrcUniq ew1 hew1 es hes (hsrc1.trans (by rw [hp, hess]))
              have hdd := (hdst1.symm.trans (congrArg FamWire.dst hew_s)).trans hesd
              injection hdd with hed; have := C.hwf.nodup er her d0 hd0 hed; rw [this, hd0t] at hertag; cases hertag
            · obtain ⟨d0, hd0, _, hd0t, hd0b, hd0i⟩ := C.hDupAt_spec lid hlid hltag 0 hpos
              obtain ⟨es, hes, hess, hesd⟩ := C.hSpineWireEx d0 hd0 hd0t
              obtain ⟨_, _, _, _, _, _, _, hd0par, _⟩ := C.hDupSpec d0 hd0 hd0t
              rw [hd0par, hd0i, if_pos rfl, hd0b] at hess
              have hew_s := C.hSrcUniq ew1 hew1 es hes (hsrc1.trans (by rw [hp, hess]))
              have hdd := (hdst1.symm.trans (congrArg FamWire.dst hew_s)).trans hesd
              injection hdd with hed; have := C.hwf.nodup er her d0 hd0 hed; rw [this, hd0t] at hertag; cases hertag
          · have := C.hwf.nodup l1 hl1 d hd hp; rw [this, hdt] at hl1tag; cases hl1tag
        have hnd : ¬ onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).dst := by
          intro h; rcases hSpineEpInfo hlid hltag h with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩ <;>
          (dsimp only [ExpEdge.dst] at hp; rw [hdst1] at hp; try simp at hp)
          have := C.hwf.nodup er her d hd hp; rw [this, hdt] at hertag; cases hertag
        exact ⟨⟨fun h => False.elim (hns h), fun h => False.elim (hnd h)⟩, fun h => False.elim (hns h)⟩
      · -- Case C: Plug wire — neither endpoint is in `lid`'s spine!
        have hns : ¬ onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).src := by
          intro h; rcases hSpineEpInfo hlid hltag h with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩ <;>
          rcases hs_ep with ⟨hst, hsrc1⟩ | ⟨hst, hsrc1⟩ <;>
          (dsimp only [ExpEdge.src] at hp; rw [hsrc1] at hp; try simp at hp)
          · have := C.hwf.nodup s hs d hd hp; rw [this, hdt] at hst; cases hst
          · have := C.hwf.nodup s hs d hd hp; rw [this, hdt] at hst; cases hst
        have hnd : ¬ onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).dst := by
          intro h; rcases hSpineEpInfo hlid hltag h with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩
          · exact (hWireDstNeg ew1 hew1 lid hlid).1 hltag |>.2 hp
          · rcases hdst1_c with hd1 | ⟨tnd, htnd, ⟨htt, hd1 | hd1, _⟩ | ⟨htt, hd1, _⟩⟩ <;>
            (dsimp only [ExpEdge.dst] at hp; rw [hd1] at hp; try simp at hp)
            have := C.hwf.nodup tnd htnd d hd hp; rw [this, hdt] at htt; cases htt
          · exact (hWireDstNeg ew1 hew1 d hd).2.2 hdt |>.1 hp
          · exact (hWireDstNeg ew1 hew1 d hd).2.2 hdt |>.2 hp
        exact ⟨⟨fun h => False.elim (hns h), fun h => False.elim (hnd h)⟩, fun h => False.elim (hns h)⟩
      · -- Case D: Variable leaf wire `ew1 ≠ ew` — cannot hit `onSpineRay lid ew`!
        have hns : ¬ onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).src := by
          intro h
          have heq_src : ew1.src = ew.src := by
            rcases h.2 with ⟨hl0, hse, hep, _⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
            · exact hep.trans hse.symm
            · rcases h1 with ⟨hep, _⟩ | ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
              · exact hep.trans hse.symm
              · exfalso; rcases hs1_d with ⟨hl10, hsrc1⟩ | ⟨j1, hj1, hsrc1⟩ | ⟨_, hsrc1⟩ <;>
                (dsimp only [ExpEdge.src] at hep; rw [hsrc1] at hep; try simp at hep)
                · rw [hep] at hl10; omega
                · obtain ⟨dj, hdj, hdjid, hdjt, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j1 hj1
                  have := C.hwf.nodup dj hdj lid hlid (by rw [hdjid, hep]); rw [this, hltag] at hdjt; cases hdjt
              · exfalso; rcases hs1_d with ⟨_, hsrc1⟩ | ⟨_, _, hsrc1⟩ | ⟨_, hsrc1⟩ <;>
                (dsimp only [ExpEdge.src] at hep; rw [hsrc1] at hep; simp at hep)
              · exfalso; rcases hs1_d with ⟨_, hsrc1⟩ | ⟨_, _, hsrc1⟩ | ⟨hl1p, hsrc1⟩ <;>
                (dsimp only [ExpEdge.src] at hep; rw [hsrc1] at hep; try simp at hep)
                obtain ⟨d1, hd1, hd1id, _, hd1b, hd1i⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
                obtain ⟨d2, hd2, hd2id, _, hd2b, hd2i⟩ := C.hDupAt_spec lid hlid hltag j (by omega)
                have hdeq := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hep])
                have hbeq : l1.id = lid.id := by rw [← hd1b, hdeq, hd2b]
                have hieq : C.dupLen l1.id - 1 = j := by rw [← hd1i, hdeq, hd2i]
                rw [hbeq] at hieq; omega
            · rcases h1 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
              · exfalso; rcases hs1_d with ⟨hl10, hsrc1⟩ | ⟨j1, hj1, hsrc1⟩ | ⟨_, hsrc1⟩ <;>
                (dsimp only [ExpEdge.src] at hep; rw [hsrc1] at hep; try simp at hep)
                · rw [hep] at hl10; omega
                · obtain ⟨dj, hdj, hdjid, hdjt, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j1 hj1
                  have := C.hwf.nodup dj hdj lid hlid (by rw [hdjid, hep]); rw [this, hltag] at hdjt; cases hdjt
              · exfalso; rcases hs1_d with ⟨_, hsrc1⟩ | ⟨_, _, hsrc1⟩ | ⟨_, hsrc1⟩ <;>
                (dsimp only [ExpEdge.src] at hep; rw [hsrc1] at hep; simp at hep)
              · rcases hs1_d with ⟨_, hsrc1⟩ | ⟨_, _, hsrc1⟩ | ⟨hl1p, hsrc1⟩ <;>
                (dsimp only [ExpEdge.src] at hep; rw [hsrc1] at hep; try simp at hep)
                obtain ⟨d1, hd1, hd1id, _, hd1b, hd1i⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
                obtain ⟨d2, hd2, hd2id, _, hd2b, hd2i⟩ := C.hDupAt_spec lid hlid hltag j hj
                have hdeq := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hep])
                have hbeq : l1.id = lid.id := by rw [← hd1b, hdeq, hd2b]
                rw [hsrc1, hse, hbeq]
          exact hne_w (C.hSrcUniq ew1 hew1 ew hew heq_src)
        have hnd : ¬ onSpineRay lid ew u Su (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).dst := by
          intro h
          have hdst_free : G.isFree (ExpEdge.wire (r0 := r0) ew1 hew1 t S hS).dst := by
            refine ⟨h.1 ▸ hu_le1, tnd, htnd, ?_⟩
            rcases hdst1_d with ⟨htt, hd1, _, _⟩ | ⟨htt, hd1, _, _⟩
            · exact Or.inl ⟨htt, hd1⟩
            · exact Or.inr ⟨htt, hd1⟩
          exact hSpineNotFree hlid hltag h hdst_free
        exact ⟨⟨fun h => False.elim (hns h), fun h => False.elim (hnd h)⟩, fun h => False.elim (hns h)⟩
  -- PART 2: Free-end component closure (`hFreeComp`) — ALL 4 cases cleanly closed!
  have hFreeComp : ∀ (v0 : ExpV), G.isFree v0 →
      (∀ v, G.isFree v → TConn G v0 v → v = v0) ∧
      (∀ v, TConn G v0 v → ∀ (p : TWalk G v v) (x : Germ r0 v.t), p.transport x = x) := by
    intro v0 ⟨ht0_le1, nd0, hnd0, hnd0_ep⟩
    let d0 : Nat := if nd0.tag == .posTag .lam then C.ndDepth nd0.id + 1 else C.ndDepth nd0.id
    have hd0_app : nd0.tag = .negTag .app → d0 = C.ndDepth nd0.id := fun ht => by dsimp only [d0]; rw [ht]; rfl
    have hd0_lam : nd0.tag = .posTag .lam → d0 = C.ndDepth nd0.id + 1 := fun ht => by dsimp only [d0]; rw [ht]; rfl
    have hv0_ep_depth : ∀ (t : FamNode), t ∈ net.nodes →
        (t.tag = .negTag .app ∧ (v0.ep = .node t.id .p0 ∨ v0.ep = .node t.id .p1) → C.ndDepth t.id = d0) ∧
        (t.tag = .posTag .lam ∧ v0.ep = .node t.id .p2 → C.ndDepth t.id + 1 = d0) := by
      intro t ht; constructor
      · rintro ⟨htt, hep | hep⟩
        · have heq_id : t.id = nd0.id := by
            rcases hnd0_ep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [hep] at h1; try simp at h1) <;> exact h1
          have := C.hwf.nodup t ht nd0 hnd0 heq_id; subst this; exact (hd0_app htt).symm
        · have heq_id : t.id = nd0.id := by
            rcases hnd0_ep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [hep] at h1; try simp at h1) <;> exact h1
          have := C.hwf.nodup t ht nd0 hnd0 heq_id; subst this; exact (hd0_app htt).symm
      · rintro ⟨htt, hep⟩
        have heq_id : t.id = nd0.id := by
          rcases hnd0_ep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [hep] at h1; try simp at h1) <;> exact h1
        have := C.hwf.nodup t ht nd0 hnd0 heq_id; subst this; exact (hd0_lam htt).symm
    have hv0_no_src : ∀ ew ∈ net.wires, ew.src ≠ v0.ep := fun ew hew h => by
      rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩
      · exact ((hWireSrcNotFree ew hew nd0 hnd0).1 hnt).1 (h.trans h1)
      · exact ((hWireSrcNotFree ew hew nd0 hnd0).1 hnt).2 (h.trans h1)
      · exact (hWireSrcNotFree ew hew nd0 hnd0).2.1 hnt (h.trans h1)
    by_cases hex0 : ∃ ew0 ∈ net.wires, ew0.dst = v0.ep
    · obtain ⟨ew0, hew0, hew0_dst⟩ := hex0
      rcases C.hWires ew0 hew0 with
        ⟨d, hd, hdtag, _, hdst, _⟩ |
        ⟨_, _, er, her, _, hertag, _, hdst, _⟩ |
        ⟨s0, hs0, hs0_ep, hw0, hdst0_c⟩ |
        ⟨lid_ext, hlid_ext, t0nd, ht0nd, hlid_tag, hsrc_ext, hdst_ext, _, _⟩
      · exfalso; rw [hew0_dst] at hdst
        rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hdst; try simp at hdst)
        have := C.hwf.nodup nd0 hnd0 d hd hdst; rw [this, hdtag] at hnt; cases hnt
      · exfalso; rw [hew0_dst] at hdst
        rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hdst; try simp at hdst)
        have := C.hwf.nodup nd0 hnd0 er her hdst; rw [this, hertag] at hnt; cases hnt
      · -- Case C: Subterm plug wire (`s0` is `lam` OR `s0` is `app`)!
        rcases hs0_ep with ⟨hs0_lam, hsrc0⟩ | ⟨hs0_app, hsrc0⟩
        · -- Subcase C1: `s0` is `lam` at depth `d0` with DFS interval `[s0.id, C.lamHi s0.id)`!
          have hl0_depth : C.ndDepth s0.id = d0 := by
            rcases hdst0_c with hrt | ⟨tnd, htnd, ⟨htt, h1, hdep⟩ | ⟨htt, h1, hdep⟩⟩
            · rw [hew0_dst] at hrt; rcases hnd0_ep with ⟨_, h | h⟩ | ⟨_, h⟩ <;> rw [h] at hrt <;> cases hrt
            · rw [hdep]; exact (hv0_ep_depth tnd htnd).1 ⟨htt, hew0_dst ▸ h1⟩
            · rw [hdep]; exact (hv0_ep_depth tnd htnd).2 ⟨htt, hew0_dst ▸ h1⟩
          have hl0_bounds := C.hLamBodyDepth s0 hs0 hs0_lam
          have hv0_not_in_s0 : ¬ (s0.id ≤ nd0.id ∧ nd0.id < C.lamHi s0.id) := by
            have hd0_ep' : ew0.dst = .node nd0.id .p0 ∨ ew0.dst = .node nd0.id .p1 ∨ ew0.dst = .node nd0.id .p2 := by
              rw [hew0_dst]; rcases hnd0_ep with ⟨_, h | h⟩ | ⟨_, h⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            exact C.hLamPlugOut ew0 hew0 s0 hs0 nd0 hnd0 hs0_lam hsrc0 hd0_ep'
          -- Define `TypeH` and `TypeL` for `s0`!
          let TypeH (v : ExpV) : Prop :=
            v = v0 ∨
            (∃ nd ∈ net.nodes, ∃ slot : PortSlot,
              v.ep = .node nd.id slot ∧ s0.id ≤ nd.id ∧ nd.id < C.lamHi s0.id ∧
              d0 ≤ portDepthOf C.ndDepth nd slot ∧
              v.t = addNatPReal (portDepthOf C.ndDepth nd slot - d0) v0.t ∧
              v.S = iterPushAddOne (portDepthOf C.ndDepth nd slot - d0) v0.t v0.S)
          let IsExtW (ew : FamWire) (lid tnd : FamNode) (k Δu : Nat) : Prop :=
            ew ∈ net.wires ∧ lid ∈ net.nodes ∧ tnd ∈ net.nodes ∧
            lid.tag = .posTag .lam ∧
            ((C.dupLen lid.id = 0 ∧ ew.src = .node lid.id .p1) ∨
             (∃ j0 < C.dupLen lid.id, ew.src = .node (C.dupAt lid.id j0) .p1) ∨
             (0 < C.dupLen lid.id ∧ ew.src = .node (C.dupAt lid.id (C.dupLen lid.id - 1)) .p2)) ∧
            (s0.id ≤ tnd.id ∧ tnd.id < C.lamHi s0.id) ∧
            ¬ (s0.id ≤ lid.id ∧ lid.id < C.lamHi s0.id) ∧
            C.ndDepth lid.id < d0 ∧
            ((tnd.tag = .negTag .app ∧ (ew.dst = .node tnd.id .p0 ∨ ew.dst = .node tnd.id .p1) ∧
              Δu = C.ndDepth tnd.id - d0 ∧ k = C.ndDepth tnd.id - (C.ndDepth lid.id + 1)) ∨
             (tnd.tag = .posTag .lam ∧ ew.dst = .node tnd.id .p2 ∧
              Δu = (C.ndDepth tnd.id + 1) - d0 ∧ k = (C.ndDepth tnd.id + 1) - (C.ndDepth lid.id + 1))) ∧
            1 ≤ Δu ∧ Δu ≤ k ∧ ew.weight = iterCompFam X_fam.inv k
          let TypeL (v : ExpV) : Prop :=
            ∃ (ew : FamWire) (lid tnd : FamNode) (k Δu : Nat),
              IsExtW ew lid tnd k Δu ∧
              onSpineRay lid ew
                (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t))
                (pushTail ((iterCompFam X_fam.inv k).atR r0).inv (addNatPReal Δu v0.t) (iterPushAddOne Δu v0.t v0.S)) v
          let PC1 (v : ExpV) : Prop := TypeH v ∨ TypeL v
          -- Note: `TypeH` nodes inside `[s0.id, C.lamHi s0.id)` have `portDepth ≥ d0 + 1` EXCEPT `(s0.id, .p0)` (at `d0`)!
          have hTypeH_gt1 : ∀ {nd slot}, nd ∈ net.nodes → s0.id ≤ nd.id → nd.id < C.lamHi s0.id →
              (nd.id = s0.id → slot ≠ .p0) → d0 + 1 ≤ portDepthOf C.ndDepth nd slot := by
            intro nd slot hnd hlo hhi hne
            by_cases heq : nd.id = s0.id
            · have hnds : nd = s0 := C.hwf.nodup nd hnd s0 hs0 heq
              subst hnds
              cases slot with
              | p0 => exact False.elim (hne rfl rfl)
              | p1 | p2 => simp only [portDepthOf, hs0_lam, hl0_depth]; omega
            · have hdep := hl0_bounds.2 nd hnd (by omega) hhi
              rw [hl0_depth] at hdep
              unfold portDepthOf; split <;> omega
          have hDisjHL : ∀ v, TypeH v → ¬ TypeL v := by
            intro v hH ⟨ew, lid, tnd, k, Δu, hExt, hRay⟩
            have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
              rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hExt.2.2.2.2.2.2.2.2.2.2.1
            rcases hH with rfl | ⟨nd, hnd, slot, hep, hlo, hhi, hpd, ht_eq, _⟩
            · exact hSpineNotFree hExt.2.1 hExt.2.2.2.1 hRay ⟨ht0_le1, nd0, hnd0, hnd0_ep⟩
            · by_cases hsp0 : nd.id = s0.id ∧ slot = .p0
              · rcases hSpineEpInfo hExt.2.1 hExt.2.2.2.1 hRay with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩ <;>
                (rw [hep, hsp0.1, hsp0.2] at hp; try simp at hp)
                have := C.hwf.nodup s0 hs0 d hd hp; rw [this, hdt] at hs0_lam; cases hs0_lam
              · have hge1 : d0 + 1 ≤ portDepthOf C.ndDepth nd slot :=
                  hTypeH_gt1 hnd hlo hhi (fun h1 h2 => hsp0 ⟨h1, h2⟩)
                have hgt1 : PReal.one.lt v.t := by
                  rw [ht_eq]; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : portDepthOf C.ndDepth nd slot - d0 ≠ 0)
                  rw [hm]; exact addNatPReal_pos_gt_one m v0.t
                rw [hRay.1] at hgt1
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt1 hu_le)
          -- Extract canonical `Δ` on `TypeH` and unique `(k, Δu)` on `TypeL` to define `liftC1`!
          have hTypeH_d : ∀ v, TypeH v → ∃ Δ : Nat, v.t = addNatPReal Δ v0.t := by
            intro v hH; rcases hH with rfl | ⟨nd, _, slot, _, _, _, _, ht_eq, _⟩
            · exact ⟨0, rfl⟩
            · exact ⟨portDepthOf C.ndDepth nd slot - d0, ht_eq⟩
          have hTypeH_d_uniq : ∀ {v : ExpV} {Δ1 Δ2 : Nat}, v.t = addNatPReal Δ1 v0.t → v.t = addNatPReal Δ2 v0.t → Δ1 = Δ2 := by
            intro v Δ1 Δ2 h1 h2
            have heq := h1.symm.trans h2
            -- `addNatPReal` is strictly monotone in `Δ`!
            have hlt_add : ∀ a b, a < b → (addNatPReal a v0.t).lt (addNatPReal b v0.t) := by
              intro a b hab
              induction b generalizing a with
              | zero => omega
              | succ m ih =>
                by_cases ham : a = m
                · subst ham
                  change (addNatPReal a v0.t).lt (PReal.one.add (addNatPReal a v0.t))
                  rw [PReal.add_comm]; exact PReal.lt_add_right _ _
                · refine PReal.lt_trans (ih a (by omega)) ?_
                  change (addNatPReal m v0.t).lt (PReal.one.add (addNatPReal m v0.t))
                  rw [PReal.add_comm]; exact PReal.lt_add_right _ _
            by_cases hlt : Δ1 < Δ2
            · exact False.elim (PReal.lt_irrefl _ (heq ▸ hlt_add Δ1 Δ2 hlt))
            · by_cases hgt : Δ2 < Δ1
              · exact False.elim (PReal.lt_irrefl _ (heq.symm ▸ hlt_add Δ2 Δ1 hgt))
              · omega
          have hTypeL_uniq : ∀ {v ew1 lid1 t1 k1 Δ1 ew2 lid2 t2 k2 Δ2},
              IsExtW ew1 lid1 t1 k1 Δ1 →
              onSpineRay lid1 ew1 (((iterCompFam X_fam.inv k1).atR r0).bwd (addNatPReal Δ1 v0.t))
                (pushTail ((iterCompFam X_fam.inv k1).atR r0).inv (addNatPReal Δ1 v0.t) (iterPushAddOne Δ1 v0.t v0.S)) v →
              IsExtW ew2 lid2 t2 k2 Δ2 →
              onSpineRay lid2 ew2 (((iterCompFam X_fam.inv k2).atR r0).bwd (addNatPReal Δ2 v0.t))
                (pushTail ((iterCompFam X_fam.inv k2).atR r0).inv (addNatPReal Δ2 v0.t) (iterPushAddOne Δ2 v0.t v0.S)) v →
              ew1 = ew2 ∧ lid1 = lid2 ∧ t1 = t2 ∧ k1 = k2 ∧ Δ1 = Δ2 := by
            intro v ew1 lid1 t1 k1 Δ1 ew2 lid2 t2 k2 Δ2 hE1 hR1 hE2 hR2
            obtain ⟨hl_eq, hew_eq⟩ := hSpineRay_uniq hE1.2.1 hE1.2.2.2.1 hE1.1 hE2.2.1 hE2.2.2.2.1 hE2.1 hR1 hR2
            subst hl_eq; subst hew_eq
            have ht_eq : t1 = t2 := by
              rcases hE1.2.2.2.2.2.2.2.2.1 with ⟨ht1t, h1 | h1, _, _⟩ | ⟨ht1t, h1, _, _⟩ <;>
              rcases hE2.2.2.2.2.2.2.2.2.1 with ⟨ht2t, h2 | h2, _, _⟩ | ⟨ht2t, h2, _, _⟩ <;>
              (rw [h1] at h2; try simp at h2) <;>
              exact C.hwf.nodup t1 hE1.2.2.1 t2 hE2.2.2.1 h2
            subst ht_eq
            have hkd : k1 = k2 ∧ Δ1 = Δ2 := by
              rcases hE1.2.2.2.2.2.2.2.2.1 with ⟨ht1t, _, hD1, hK1⟩ | ⟨ht1t, _, hD1, hK1⟩ <;>
              rcases hE2.2.2.2.2.2.2.2.2.1 with ⟨ht2t, _, hD2, hK2⟩ | ⟨ht2t, _, hD2, hK2⟩
              · exact ⟨hK1.trans hK2.symm, hD1.trans hD2.symm⟩
              · rw [ht1t] at ht2t; cases ht2t
              · rw [ht1t] at ht2t; cases ht2t
              · exact ⟨hK1.trans hK2.symm, hD1.trans hD2.symm⟩
            exact ⟨rfl, rfl, rfl, hkd.1, hkd.2⟩
          -- Define the canonical lift `liftC1` and prove surjectivity!
          let liftC1 (v : ExpV) (hv : PC1 v) (z : Germ r0 v0.t) : Germ r0 v.t :=
            if hH : TypeH v then
              let Δ := Classical.choose (hTypeH_d v hH)
              have ht := Classical.choose_spec (hTypeH_d v hH)
              (ht.symm ▸ iterGermAddOne Δ z : Germ r0 v.t)
            else
              have hL : TypeL v := hv.resolve_left hH
              let ew := Classical.choose hL
              let h1 := Classical.choose_spec hL
              let lid := Classical.choose h1
              let h2 := Classical.choose_spec h1
              let tnd := Classical.choose h2
              let h3 := Classical.choose_spec h2
              let k := Classical.choose h3
              let h4 := Classical.choose_spec h3
              let Δu := Classical.choose h4
              let h5 := Classical.choose_spec h4
              (h5.2.1.symm ▸ germHomeo (iterCompFam X_fam.inv k).inv (iterGermAddOne Δu z) : Germ r0 v.t)
          have hLiftH : ∀ {v : ExpV} (hv : PC1 v) (Δ : Nat) (ht : v.t = addNatPReal Δ v0.t) (hH : TypeH v) (z : Germ r0 v0.t),
              liftC1 v hv z = (ht.symm ▸ iterGermAddOne Δ z : Germ r0 v.t) := by
            intro v hv Δ ht hH z
            dsimp only [liftC1]; rw [dif_pos hH]
            have hΔ := hTypeH_d_uniq (Classical.choose_spec (hTypeH_d v hH)) ht
            have hmk : ∀ (a b : Nat) (hab : a = b) (h1 : v.t = addNatPReal a v0.t) (h2 : v.t = addNatPReal b v0.t),
                (h1.symm ▸ iterGermAddOne a z : Germ r0 v.t) = (h2.symm ▸ iterGermAddOne b z : Germ r0 v.t) := by
              intro a b hab; subst hab; intro _ _; rfl
            exact hmk _ _ hΔ (Classical.choose_spec (hTypeH_d v hH)) ht
          have hLiftL : ∀ {v : ExpV} (hv : PC1 v) {ew lid tnd k Δu}
              (hE : IsExtW ew lid tnd k Δu)
              (hR : onSpineRay lid ew (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t))
                (pushTail ((iterCompFam X_fam.inv k).atR r0).inv (addNatPReal Δu v0.t) (iterPushAddOne Δu v0.t v0.S)) v)
              (z : Germ r0 v0.t),
              liftC1 v hv z = (hR.1.symm ▸ germHomeo (iterCompFam X_fam.inv k).inv (iterGermAddOne Δu z) : Germ r0 v.t) := by
            intro v hv ew lid tnd k Δu hE hR z
            have hnH : ¬ TypeH v := fun hH => hDisjHL v hH ⟨ew, lid, tnd, k, Δu, hE, hR⟩
            dsimp only [liftC1]; rw [dif_neg hnH]
            have hL : TypeL v := hv.resolve_left hnH
            have h5 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hL))))
            obtain ⟨_, _, _, hk, hΔ⟩ := hTypeL_uniq h5.1 h5.2 hE hR
            have hmk : ∀ (k1 k2 d1 d2 : Nat) (hk' : k1 = k2) (hd' : d1 = d2)
                (h1 : v.t = ((iterCompFam X_fam.inv k1).atR r0).bwd (addNatPReal d1 v0.t))
                (h2 : v.t = ((iterCompFam X_fam.inv k2).atR r0).bwd (addNatPReal d2 v0.t)),
                (h1.symm ▸ germHomeo (iterCompFam X_fam.inv k1).inv (iterGermAddOne d1 z) : Germ r0 v.t) =
                (h2.symm ▸ germHomeo (iterCompFam X_fam.inv k2).inv (iterGermAddOne d2 z) : Germ r0 v.t) := by
              intro k1 k2 d1 d2 hk' hd'; subst hk'; subst hd'; intro _ _; rfl
            exact hmk _ _ _ _ hk hΔ h5.2.1 hR.1
          have hLiftC1_surj : ∀ (v : ExpV) (hv : PC1 v) (x : Germ r0 v.t), ∃ z : Germ r0 v0.t, liftC1 v hv z = x := by
            intro v hv x
            have hinv : ∀ {a b : PReal} (hab : a = b) (g : Germ r0 a), (hab.symm ▸ (hab ▸ g : Germ r0 b) : Germ r0 a) = g := by
              intro a b hab; subst hab; intro _; rfl
            by_cases hH : TypeH v
            · obtain ⟨Δ, ht⟩ := hTypeH_d v hH
              refine ⟨iterGermSubOne Δ (ht ▸ x), ?_⟩
              rw [hLiftH hv Δ ht hH, iterGermAddOne_subOne]
              exact hinv ht x
            · obtain ⟨ew, lid, tnd, k, Δu, hE, hR⟩ := hv.resolve_left hH
              let y : Germ r0 (addNatPReal Δu v0.t) :=
                (((iterCompFam X_fam.inv k).atR r0).fwd_bwd (addNatPReal Δu v0.t) ▸
                  germHomeo (iterCompFam X_fam.inv k) (hR.1 ▸ x) : Germ r0 (addNatPReal Δu v0.t))
              refine ⟨iterGermSubOne Δu y, ?_⟩
              rw [hLiftL hv hE hR, iterGermAddOne_subOne]
              have hinv_fwd : ∀ (g : Germ r0 (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t))),
                  germHomeo (iterCompFam X_fam.inv k).inv
                    (((iterCompFam X_fam.inv k).atR r0).fwd_bwd (addNatPReal Δu v0.t) ▸
                      germHomeo (iterCompFam X_fam.inv k) g : Germ r0 (addNatPReal Δu v0.t)) = g := by
                intro g
                have hcast : ∀ {a b : PReal} (hab : a = b) (z : Germ r0 a),
                    germHomeo (iterCompFam X_fam.inv k).inv (hab ▸ z : Germ r0 b) =
                    (congrArg ((iterCompFam X_fam.inv k).inv.atR r0).fwd hab ▸ germHomeo (iterCompFam X_fam.inv k).inv z :
                      Germ r0 (((iterCompFam X_fam.inv k).inv.atR r0).fwd b)) := by
                  intro a b hab; subst hab; intro _; rfl
                rw [hcast (((iterCompFam X_fam.inv k).atR r0).fwd_bwd (addNatPReal Δu v0.t))]
                exact germHomeo_bwd_fwd (iterCompFam X_fam.inv k) g
              dsimp only [y]; rw [hinv_fwd (hR.1 ▸ x)]
              exact hinv hR.1 x
          -- Prove closure & edge-commutativity for `PC1` + `liftC1`!
          have hwf_id : ∀ {t : PReal} (W : HomeoFam) (hW : W = HomeoFam.idFam) (h2 : (W.atR r0).fwd t = t) (g : Germ r0 t),
              germHomeo W g = (h2.symm ▸ g : Germ r0 ((W.atR r0).fwd t)) := by
            intro t W hW; subst hW; intro _ g; exact germHomeo_id g
          have hwf_iter : ∀ {t : PReal} (W : HomeoFam) (k : Nat) (hW : W = iterCompFam X_fam.inv k)
              (ht : PReal.one.lt t) (h2 : (W.atR r0).fwd t = addNatPReal k t) (g : Germ r0 t),
              germHomeo W g = (h2.symm ▸ iterGermAddOne k g : Germ r0 ((W.atR r0).fwd t)) := by
            intro t W k hW ht; subst hW
            obtain ⟨heq, hgh⟩ := iterGermHomeo_invShift_high hX k ht
            intro h2 g
            have h3 := hgh g
            have hsym : ∀ {a b : PReal} (h : a = b) (x : Germ r0 a) (y : Germ r0 b), (h ▸ x) = y → x = (h.symm ▸ y) := by
              intro a b h; subst h; intro _ _ he; exact he
            exact hsym h2 (germHomeo (iterCompFam X_fam.inv k) g) (iterGermAddOne k g) h3
          have hwf_iter_bwd : ∀ {t u : PReal} (W : HomeoFam) (k : Nat) (hW : W = iterCompFam X_fam.inv k)
              (ht : t = ((iterCompFam X_fam.inv k).atR r0).bwd u) (h2 : (W.atR r0).fwd t = u) (g : Germ r0 u),
              germHomeo W (ht.symm ▸ germHomeo (iterCompFam X_fam.inv k).inv g : Germ r0 t) =
              (h2.symm ▸ g : Germ r0 ((W.atR r0).fwd t)) := by
            intro t u W k hW ht; subst hW; subst ht; intro h2 g
            have hfb := germHomeo_fwd_bwd (iterCompFam X_fam.inv k) g
            have hsym : ∀ {a b : PReal} (h : a = b) (x : Germ r0 a) (y : Germ r0 b), (h ▸ x) = y → x = (h.symm ▸ y) := by
              intro a b h; subst h; intro _ _ he; exact he
            exact hsym h2 _ g hfb
          have hPC1_edge : ∀ e : ExpEdge net r0,
              (PC1 e.src ↔ PC1 e.dst) ∧
              (∀ (hs : PC1 e.src) (hd : PC1 e.dst) (z : Germ r0 v0.t), e.fwd (liftC1 e.src hs z) = liftC1 e.dst hd z) := by
            intro e
            cases e with
            | lamInt nd hnd htag slot t S hS =>
              have hnLs : ¬ TypeL (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).src := by
                rintro ⟨ew, lid, tnd, k, Δu, hE, hR⟩
                rcases hSpineEpInfo hE.2.1 hE.2.2.2.1 hR with hp | ⟨_, _, d, hd, _, hdt, _, _, hp | hp | hp⟩ <;>
                (dsimp only [ExpEdge.src] at hp; try simp at hp)
                have := C.hwf.nodup nd hnd d hd hp; rw [this, hdt] at htag; cases htag
              have hnLd : ¬ TypeL (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).dst := by
                rintro ⟨ew, lid, tnd, k, Δu, hE, hR⟩
                have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                  rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                have hlt := PReal.lt_add_right PReal.one t; have h1 : PReal.one.add t = _ := hR.1; rw [h1] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le)
              have hsrc_v0 : (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).src ≠ v0 := fun h => by
                have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep
                rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
                have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at htag; cases htag
              have hdst_v0 : (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).dst ≠ v0 := fun h => by
                have ht := congrArg ExpV.t h; dsimp only [ExpEdge.dst] at ht
                have hlt := PReal.lt_add_right PReal.one t; rw [ht] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
              have hpd_s : portDepthOf C.ndDepth nd .p0 = C.ndDepth nd.id := by unfold portDepthOf; rw [htag]
              have hpd_d : portDepthOf C.ndDepth nd (if slot then .p2 else .p1) = C.ndDepth nd.id + 1 := by
                cases slot <;> simp [portDepthOf, htag]
              have hiff : PC1 (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).src ↔
                          PC1 (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).dst := by
                constructor
                · intro hs
                  have hHs : TypeH _ := hs.resolve_right hnLs
                  rcases hHs with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                  · exact False.elim (hsrc_v0 h)
                  · dsimp only [ExpEdge.src] at hep ht_eq hS_eq
                    injection hep with hid hsl; subst hsl
                    have hnd_eq : nd = nd' := C.hwf.nodup nd hnd nd' hnd' hid
                    subst hnd_eq; rw [hpd_s] at hpd ht_eq hS_eq
                    have hsub : C.ndDepth nd.id + 1 - d0 = (C.ndDepth nd.id - d0) + 1 := by omega
                    refine Or.inl (Or.inr ⟨nd, hnd, if slot then .p2 else .p1, rfl, hlo, hhi, by rw [hpd_d]; omega, ?_, ?_⟩)
                    · dsimp only [ExpEdge.dst]; rw [hpd_d, hsub, ht_eq]; rfl
                    · dsimp only [ExpEdge.dst]; rw [hpd_d, hsub, ht_eq, hS_eq]; rfl
                · intro hd
                  have hHd : TypeH _ := hd.resolve_right hnLd
                  rcases hHd with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                  · exact False.elim (hdst_v0 h)
                  · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq
                    injection hep with hid hsl; subst hsl
                    have hnd_eq : nd = nd' := C.hwf.nodup nd hnd nd' hnd' hid
                    subst hnd_eq; rw [hpd_d] at hpd ht_eq hS_eq
                    have hge : d0 ≤ C.ndDepth nd.id := by
                      by_cases hns : nd.id = s0.id
                      · rw [hns, hl0_depth]; exact Nat.le_refl _
                      · have := hl0_bounds.2 nd hnd (by omega) hhi; rw [hl0_depth] at this; omega
                    have hsub : C.ndDepth nd.id + 1 - d0 = (C.ndDepth nd.id - d0) + 1 := by omega
                    rw [hsub] at ht_eq hS_eq
                    have ht_t : t = addNatPReal (C.ndDepth nd.id - d0) v0.t := PReal.add_cancel_left ht_eq
                    have hS_t : S = iterPushAddOne (C.ndDepth nd.id - d0) v0.t v0.S := by
                      have h1 := congrArg (pushSubOne (PReal.one.add t) (PReal.lt_add_right PReal.one t)) hS_eq
                      rw [pushSubOne_pushAddOne hS] at h1
                      dsimp only [iterPushAddOne] at h1
                      have h2 : pushSubOne (PReal.one.add t) (PReal.lt_add_right PReal.one t)
                          (pushAddOne (addNatPReal (C.ndDepth nd.id - d0) v0.t) (iterPushAddOne (C.ndDepth nd.id - d0) v0.t v0.S)) =
                          iterPushAddOne (C.ndDepth nd.id - d0) v0.t v0.S := by
                        have htv : TailValid (addNatPReal (C.ndDepth nd.id - d0) v0.t) (iterPushAddOne (C.ndDepth nd.id - d0) v0.t v0.S) := by
                          clear h1 hS_eq; induction (C.ndDepth nd.id - d0) with | zero => exact v0.htail | succ m _ => exact pushAddOne_valid _ _
                        revert h1; rw [ht_t]; intro _; exact pushSubOne_pushAddOne htv
                      exact h1.trans h2
                    exact Or.inl (Or.inr ⟨nd, hnd, .p0, rfl, hlo, hhi, by rw [hpd_s]; exact hge, by rw [hpd_s]; exact ht_t, by rw [hpd_s]; exact hS_t⟩)
              refine ⟨hiff, fun hs hd z => ?_⟩
              have hHs : TypeH _ := hs.resolve_right hnLs
              have hHd : TypeH _ := hd.resolve_right hnLd
              obtain ⟨Δs, hts⟩ := hTypeH_d _ hHs
              have htd : (ExpEdge.lamInt (r0 := r0) nd hnd htag slot t S hS).dst.t = addNatPReal (Δs + 1) v0.t := by
                dsimp only [ExpEdge.dst]; dsimp only [ExpEdge.src] at hts; rw [hts]; rfl
              rw [hLiftH hs Δs hts hHs, hLiftH hd (Δs + 1) htd hHd]
              dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at hts htd ⊢
              have hcast : ∀ {a b : PReal} (hab : a = b) (g : Germ r0 a),
                  germAddOne (hab ▸ g : Germ r0 b) = (congrArg PReal.one.add hab ▸ germAddOne g) := by
                intro a b hab; subst hab; intro _; rfl
              rw [hcast hts.symm]; rfl
            | appInt nd hnd htag slot t S hS hgt =>
              have hnLs : ¬ TypeL (ExpEdge.appInt (r0 := r0) nd hnd htag slot t S hS hgt).src := by
                rintro ⟨ew, lid, tnd, k, Δu, hE, hR⟩
                have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                  rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                have hlt := hgt; have h1 : t = _ := hR.1; rw [h1] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le)
              have hnLd : ¬ TypeL (ExpEdge.appInt (r0 := r0) nd hnd htag slot t S hS hgt).dst := by
                rintro ⟨ew, lid, tnd, k, Δu, hE, hR⟩
                have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                  rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                have hlt := hgt; have h1 : t = _ := hR.1; rw [h1] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le)
              have hnv0 : ∀ v : ExpV, v.t = t → v ≠ v0 := fun v hvt h => by
                have hlt := hgt; rw [← hvt, h] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
              have hpd_eq : portDepthOf C.ndDepth nd (if slot then .p2 else .p1) = portDepthOf C.ndDepth nd .p0 := by
                unfold portDepthOf; cases slot <;> rw [htag]
              have hiff : PC1 (ExpEdge.appInt (r0 := r0) nd hnd htag slot t S hS hgt).src ↔
                          PC1 (ExpEdge.appInt (r0 := r0) nd hnd htag slot t S hS hgt).dst := by
                constructor
                · intro hs; rcases hs.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                  · exact False.elim (hnv0 _ rfl h)
                  · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; injection hep with hid hsl; subst hsl
                    have := C.hwf.nodup nd hnd nd' hnd' hid; subst this
                    exact Or.inl (Or.inr ⟨nd, hnd, if slot then .p2 else .p1, rfl, hlo, hhi, by rw [hpd_eq]; exact hpd, by rw [hpd_eq]; exact ht_eq, by rw [hpd_eq]; exact hS_eq⟩)
                · intro hd; rcases hd.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                  · exact False.elim (hnv0 _ rfl h)
                  · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; injection hep with hid hsl; subst hsl
                    have := C.hwf.nodup nd hnd nd' hnd' hid; subst this
                    exact Or.inl (Or.inr ⟨nd, hnd, .p0, rfl, hlo, hhi, by rw [← hpd_eq]; exact hpd, by rw [← hpd_eq]; exact ht_eq, by rw [← hpd_eq]; exact hS_eq⟩)
              refine ⟨hiff, fun hs hd z => ?_⟩
              have hHs := hs.resolve_right hnLs; have hHd := hd.resolve_right hnLd
              obtain ⟨Δ, ht⟩ := hTypeH_d _ hHs
              rw [hLiftH hs Δ ht hHs, hLiftH hd Δ ht hHd]; rfl
            | fanPass nd hnd hfan slot t S hS hgt =>
              have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
              have hgt1 : PReal.one.lt t := by have h := hgt; rw [hDupPt nd hnd hdt] at h; exact h
              have hnLs : ¬ TypeL (ExpEdge.fanPass nd hnd hfan slot t S hS hgt).src := by
                rintro ⟨ew, lid, tnd, k, Δu, hE, hR⟩
                have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                  rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                have ht1 : t = _ := hR.1; have hlt := hgt1; rw [ht1] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le)
              have hnLd : ¬ TypeL (ExpEdge.fanPass nd hnd hfan slot t S hS hgt).dst := by
                rintro ⟨ew, lid, tnd, k, Δu, hE, hR⟩
                have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                  rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                have ht1 : t = _ := hR.1; have hlt := hgt1; rw [ht1] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt hu_le)
              have hnv0 : ∀ v : ExpV, v.t = t → v ≠ v0 := fun v hvt h => by
                have hlt := hgt1; rw [← hvt, h] at hlt
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
              have hpd_eq : portDepthOf C.ndDepth nd (if slot then .p2 else .p1) = portDepthOf C.ndDepth nd .p0 := by
                unfold portDepthOf; cases slot <;> rw [hdt]
              have hiff : PC1 (ExpEdge.fanPass nd hnd hfan slot t S hS hgt).src ↔
                          PC1 (ExpEdge.fanPass nd hnd hfan slot t S hS hgt).dst := by
                constructor
                · intro hs; rcases hs.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                  · exact False.elim (hnv0 _ rfl h)
                  · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; injection hep with hid hsl; subst hsl
                    have := C.hwf.nodup nd hnd nd' hnd' hid; subst this
                    exact Or.inl (Or.inr ⟨nd, hnd, if slot then .p2 else .p1, rfl, hlo, hhi, by rw [hpd_eq]; exact hpd, by rw [hpd_eq]; exact ht_eq, by rw [hpd_eq]; exact hS_eq⟩)
                · intro hd; rcases hd.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                  · exact False.elim (hnv0 _ rfl h)
                  · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; injection hep with hid hsl; subst hsl
                    have := C.hwf.nodup nd hnd nd' hnd' hid; subst this
                    exact Or.inl (Or.inr ⟨nd, hnd, .p0, rfl, hlo, hhi, by rw [← hpd_eq]; exact hpd, by rw [← hpd_eq]; exact ht_eq, by rw [← hpd_eq]; exact hS_eq⟩)
              refine ⟨hiff, fun hs hd z => ?_⟩
              have hHs := hs.resolve_right hnLs; have hHd := hd.resolve_right hnLd
              obtain ⟨Δ, ht⟩ := hTypeH_d _ hHs
              rw [hLiftH hs Δ ht hHs, hLiftH hd Δ ht hHd]; rfl
            | fanPush nd hnd hfan slot t S hS hle =>
              have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
              have hpt := hDupPt nd hnd hdt
              have htle1 : t.le PReal.one := by rw [hpt] at hle; exact hle
              have hnH : ∀ v : ExpV, (v.ep = .node nd.id (if slot then .p2 else .p1) ∨ v.ep = .node nd.id .p0) →
                  v.t = t → ¬ TypeH v := by
                intro v hep hvt hH
                rcases hH with rfl | ⟨nd', hnd', sl', hep', hlo, hhi, _, ht_eq, _⟩
                · rcases hep with h | h
                  · cases slot <;> (simp at h; rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at h; try simp at h) <;>
                      (have := C.hwf.nodup nd hnd nd0 hnd0 h.symm; rw [this, hnt] at hdt; cases hdt))
                  · rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at h; try simp at h)
                    have := C.hwf.nodup nd hnd nd0 hnd0 h.symm; rw [this, hnt] at hdt; cases hdt
                · have hid : nd.id = nd'.id := by rcases hep with h | h <;> (rw [hep'] at h; injection h with hi; exact hi.symm)
                  have hne_s0 : nd'.id ≠ s0.id := fun h => by
                    have := C.hwf.nodup nd hnd s0 hs0 (hid.trans h); rw [this, hs0_lam] at hdt; cases hdt
                  have hge1 : d0 + 1 ≤ portDepthOf C.ndDepth nd' sl' := hTypeH_gt1 hnd' hlo hhi (fun h => False.elim (hne_s0 h))
                  have hgt1 : PReal.one.lt v.t := by
                    rw [ht_eq]; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : portDepthOf C.ndDepth nd' sl' - d0 ≠ 0)
                    rw [hm]; exact addNatPReal_pos_gt_one m v0.t
                  rw [hvt] at hgt1
                  exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt1 htle1)
              have hnHs := hnH (ExpEdge.fanPush nd hnd hfan slot t S hS hle).src (Or.inl rfl) rfl
              have hnHd := hnH (ExpEdge.fanPush nd hnd hfan slot t S hS hle).dst (Or.inr rfl) rfl
              have hiff : PC1 (ExpEdge.fanPush nd hnd hfan slot t S hS hle).src ↔
                          PC1 (ExpEdge.fanPush nd hnd hfan slot t S hS hle).dst := by
                constructor
                · intro hs
                  obtain ⟨ew, lid, tnd, k, Δu, hE, hR⟩ := hs.resolve_left hnHs
                  have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                    rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                  exact Or.inr ⟨ew, lid, tnd, k, Δu, hE,
                    (hSpineRay_edge hE.2.1 hE.2.2.2.1 hE.1 hu_le hE.2.2.2.2.1
                      (ExpEdge.fanPush nd hnd hfan slot t S hS hle) (fun _ _ _ _ h => by cases h)).1.mp hR⟩
                · intro hd
                  obtain ⟨ew, lid, tnd, k, Δu, hE, hR⟩ := hd.resolve_left hnHd
                  have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                    rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
                  exact Or.inr ⟨ew, lid, tnd, k, Δu, hE,
                    (hSpineRay_edge hE.2.1 hE.2.2.2.1 hE.1 hu_le hE.2.2.2.2.1
                      (ExpEdge.fanPush nd hnd hfan slot t S hS hle) (fun _ _ _ _ h => by cases h)).1.mpr hR⟩
              refine ⟨hiff, fun hs hd z => ?_⟩
              obtain ⟨ew, lid, tnd, k, Δu, hE, hRs⟩ := hs.resolve_left hnHs
              have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE.2.2.2.2.2.2.2.2.2.2.1
              have hRd := (hSpineRay_edge hE.2.1 hE.2.2.2.1 hE.1 hu_le hE.2.2.2.2.1
                (ExpEdge.fanPush nd hnd hfan slot t S hS hle) (fun _ _ _ _ h => by cases h)).1.mp hRs
              rw [hLiftL hs hE hRs, hLiftL hd hE hRd]; rfl
            | wire ew hew t S hS =>
              rcases C.hWires ew hew with
                ⟨d, hd, hdtag, hsrc, hdst, hw⟩ |
                ⟨l1, hl1, er, her, hl1tag, hertag, hsrc, hdst, hw⟩ |
                ⟨s, hs, hs_ep, hw, hdst_c⟩ |
                ⟨l1, hl1, tnd, htnd, hl1tag, hsrc_d, hdst_d, htinl1, hscope⟩
              · -- Case A: Spine wire `dupParent d.id --id--> d.p0`!
                obtain ⟨b1, hb1, hb1id, hb1tag, hd_lt, _, hd_dep, hd_par, hd_in⟩ := C.hDupSpec d hd hdtag
                have hb1_in_iff : (s0.id ≤ d.id ∧ d.id < C.lamHi s0.id) ↔ (s0.id ≤ b1.id ∧ b1.id < C.lamHi s0.id) := by
                  rw [hb1id]; exact hd_in s0 hs0 hs0_lam
                by_cases hdin : s0.id ≤ d.id ∧ d.id < C.lamHi s0.id
                · have hb1in : s0.id ≤ b1.id ∧ b1.id < C.lamHi s0.id := hb1_in_iff.mp hdin
                  have hnLs : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                    rintro ⟨ew1, lid, _, _, _, hE1, hR1⟩
                    rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hR1 with hp | ⟨_, _, d', hd', _, hdt', hdb', _, hp | hp | hp⟩
                    · dsimp only [ExpEdge.src] at hp; rw [hsrc, hd_par] at hp
                      by_cases h0 : C.dupIdx d.id = 0
                      · rw [if_pos h0] at hp; injection hp with hid
                        have := C.hwf.nodup b1 hb1 lid hE1.2.1 (by rw [hb1id, hid]); subst this
                        exact hE1.2.2.2.2.2.2.1 hb1in
                      · rw [if_neg h0] at hp; simp at hp
                    · dsimp only [ExpEdge.src] at hp; rw [hsrc, hd_par] at hp
                      by_cases h0 : C.dupIdx d.id = 0
                      · rw [if_pos h0] at hp; simp at hp
                      · rw [if_neg h0] at hp; simp at hp
                    · dsimp only [ExpEdge.src] at hp; rw [hsrc, hd_par] at hp
                      by_cases h0 : C.dupIdx d.id = 0
                      · rw [if_pos h0] at hp; injection hp with hid
                        have := C.hwf.nodup b1 hb1 d' hd' (by rw [hb1id, hid]); rw [this, hdt'] at hb1tag; cases hb1tag
                      · rw [if_neg h0] at hp; simp at hp
                    · dsimp only [ExpEdge.src] at hp; rw [hsrc, hd_par] at hp
                      by_cases h0 : C.dupIdx d.id = 0
                      · rw [if_pos h0] at hp; simp at hp
                      · rw [if_neg h0] at hp; injection hp with hid
                        obtain ⟨dp, hdp, hdpid, _, hdpb, _⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
                        have hdd := C.hwf.nodup dp hdp d' hd' (by rw [hdpid, hb1id, hid])
                        have hbl : b1.id = lid.id := by rw [← hdpb, hdd, hdb']
                        have := C.hwf.nodup b1 hb1 lid hE1.2.1 hbl; subst this; exact hE1.2.2.2.2.2.2.1 hb1in
                  have hnLd : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    rintro ⟨ew1, lid, _, _, _, hE1, hR1⟩
                    rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hR1 with hp | ⟨_, _, d', hd', _, hdt', hdb', _, hp | hp | hp⟩ <;>
                    (dsimp only [ExpEdge.dst] at hp; rw [hdst] at hp; try simp at hp)
                    have hdd := C.hwf.nodup d hd d' hd' hp
                    have hbl : b1.id = lid.id := by rw [hb1id, hdd, hdb']
                    have := C.hwf.nodup b1 hb1 lid hE1.2.1 hbl; subst this; exact hE1.2.2.2.2.2.2.1 hb1in
                  have hpar_node : ∃ (pnd : FamNode) (psl : PortSlot), pnd ∈ net.nodes ∧
                      ew.src = .node pnd.id psl ∧ s0.id ≤ pnd.id ∧ pnd.id < C.lamHi s0.id ∧
                      portDepthOf C.ndDepth pnd psl = portDepthOf C.ndDepth d .p0 := by
                    rw [hsrc, hd_par]
                    by_cases h0 : C.dupIdx d.id = 0
                    · rw [if_pos h0]
                      refine ⟨b1, .p1, hb1, by rw [hb1id], hb1in.1, hb1in.2, ?_⟩
                      simp only [portDepthOf, hb1tag, hdtag, hd_dep, hb1id]
                    · rw [if_neg h0]
                      obtain ⟨dp, hdp, hdpid, hdpt, hdpb, _⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
                      obtain ⟨_, _, _, _, _, _, hdp_dep, _, hdp_in⟩ := C.hDupSpec dp hdp hdpt
                      have hdpin : s0.id ≤ dp.id ∧ dp.id < C.lamHi s0.id := (hdp_in s0 hs0 hs0_lam).mpr (by rw [hdpb]; exact hb1in)
                      refine ⟨dp, .p2, hdp, by rw [hdpid, hb1id], hdpin.1, hdpin.2, ?_⟩
                      simp only [portDepthOf, hdpt, hdtag, hdp_dep, hd_dep, hdpb, hb1id]
                  obtain ⟨pnd, psl, hpnd, hpnd_ep, hpnd_lo, hpnd_hi, hpnd_pd⟩ := hpar_node
                  have hdst_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst ≠ v0 := fun h => by
                    have := congrArg ExpV.ep h; dsimp only [ExpEdge.dst] at this; rw [hdst] at this
                    rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at this; try simp at this)
                    have := C.hwf.nodup d hd nd0 hnd0 this; rw [this, hnt] at hdtag; cases hdtag
                  have hsrc_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).src ≠ v0 := fun h => hv0_no_src ew hew (congrArg ExpV.ep h)
                  have hSt : pushTail (ew.weight.atR r0) t S = S := by rw [hw]; exact pushTail_id hS
                  have htf : (ew.weight.atR r0).fwd t = t := by rw [hw]; rfl
                  have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    constructor
                    · intro hs; rcases hs.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, _, _, hpd, ht_eq, hS_eq⟩
                      · exact False.elim (hsrc_nv0 h)
                      · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; rw [hpnd_ep] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup pnd hpnd nd' hnd' hid; subst this
                        rw [hpnd_pd] at hpd ht_eq hS_eq
                        refine Or.inl (Or.inr ⟨d, hd, .p0, hdst, hdin.1, hdin.2, hpd, ?_, ?_⟩)
                        · dsimp only [ExpEdge.dst]; rw [htf]; exact ht_eq
                        · dsimp only [ExpEdge.dst]; rw [hSt]; exact hS_eq
                    · intro hdstP; rcases hdstP.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, _, _, hpd, ht_eq, hS_eq⟩
                      · exact False.elim (hdst_nv0 h)
                      · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; rw [hdst] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup d hd nd' hnd' hid; subst this
                        rw [htf] at ht_eq; rw [hSt] at hS_eq
                        exact Or.inl (Or.inr ⟨pnd, hpnd, psl, hpnd_ep, hpnd_lo, hpnd_hi, hpnd_pd.symm ▸ hpd, hpnd_pd.symm ▸ ht_eq, hpnd_pd.symm ▸ hS_eq⟩)
                  refine ⟨hiff, fun hs hdstP z => ?_⟩
                  have hHs := hs.resolve_right hnLs; have hHd := hdstP.resolve_right hnLd
                  obtain ⟨Δ, ht⟩ := hTypeH_d _ hHs
                  have htd : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst.t = addNatPReal Δ v0.t := by
                    dsimp only [ExpEdge.dst]; dsimp only [ExpEdge.src] at ht; rw [htf, ht]
                  rw [hLiftH hs Δ ht hHs, hLiftH hdstP Δ htd hHd]
                  dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at ht htd ⊢
                  have hcast_id : ∀ {a b : PReal} (hab : a = b) (h2 : (ew.weight.atR r0).fwd a = a)
                      (h3 : (ew.weight.atR r0).fwd a = b) (g : Germ r0 b),
                      germHomeo ew.weight (hab.symm ▸ g : Germ r0 a) = (h3.symm ▸ g : Germ r0 ((ew.weight.atR r0).fwd a)) := by
                    intro a b hab; subst hab; intro h2 _ g; exact hwf_id ew.weight hw h2 g
                  exact hcast_id ht htf htd (iterGermAddOne Δ z)
                · have hnHs : ¬ TypeH (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                    intro hH; rcases hH with h | ⟨nd', hnd', sl', hep, hlo, hhi, _, _, _⟩
                    · exact hv0_no_src ew hew (congrArg ExpV.ep h)
                    · dsimp only [ExpEdge.src] at hep; rw [hsrc, hd_par] at hep
                      by_cases h0 : C.dupIdx d.id = 0
                      · rw [if_pos h0] at hep; injection hep with hid
                        have := C.hwf.nodup b1 hb1 nd' hnd' (by rw [hb1id, hid]); subst this
                        exact hdin (hb1_in_iff.mpr ⟨hlo, hhi⟩)
                      · rw [if_neg h0] at hep; injection hep with hid
                        obtain ⟨dp, hdp, hdpid, hdpt, hdpb, _⟩ := C.hDupAt_spec b1 hb1 hb1tag (C.dupIdx d.id - 1) (by rw [hb1id]; omega)
                        obtain ⟨_, _, _, _, _, _, _, _, hdp_in⟩ := C.hDupSpec dp hdp hdpt
                        have := C.hwf.nodup dp hdp nd' hnd' (by rw [hdpid, hb1id, hid]); subst this
                        have hb1in := (hdp_in s0 hs0 hs0_lam).mp ⟨hlo, hhi⟩
                        rw [hdpb] at hb1in; exact hdin (hb1_in_iff.mpr hb1in)
                  have hnHd : ¬ TypeH (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    intro hH; rcases hH with h | ⟨nd', hnd', sl', hep, hlo, hhi, _, _, _⟩
                    · have := congrArg ExpV.ep h; dsimp only [ExpEdge.dst] at this; rw [hdst] at this
                      rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at this; try simp at this)
                      have := C.hwf.nodup d hd nd0 hnd0 this; rw [this, hnt] at hdtag; cases hdtag
                    · dsimp only [ExpEdge.dst] at hep; rw [hdst] at hep; injection hep with hid
                      have := C.hwf.nodup d hd nd' hnd' hid; subst this; exact hdin ⟨hlo, hhi⟩
                  have hne_ext : ∀ ew1 lid tnd k Δu, IsExtW ew1 lid tnd k Δu → ew ≠ ew1 := by
                    intro ew1 lid tnd k Δu hE heq; subst heq
                    rcases hE.2.2.2.2.2.2.2.2.1 with ⟨ht1t, h1 | h1, _, _⟩ | ⟨ht1t, h1, _, _⟩ <;>
                    (rw [hdst] at h1; try simp at h1)
                    have := C.hwf.nodup d hd tnd hE.2.2.1 h1; rw [this, ht1t] at hdtag; cases hdtag
                  have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    constructor
                    · intro hs; obtain ⟨ew1, lid, tnd, k, Δu, hE1, hR1⟩ := hs.resolve_left hnHs
                      have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                        rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                      exact Or.inr ⟨ew1, lid, tnd, k, Δu, hE1,
                        (hSpineRay_edge hE1.2.1 hE1.2.2.2.1 hE1.1 hu_le hE1.2.2.2.2.1
                          (ExpEdge.wire (r0 := r0) ew hew t S hS) (fun _ _ _ _ heq => by injection heq with hw'; exact hne_ext ew1 lid tnd k Δu hE1 hw')).1.mp hR1⟩
                    · intro hdstP; obtain ⟨ew1, lid, tnd, k, Δu, hE1, hR1⟩ := hdstP.resolve_left hnHd
                      have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                        rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                      exact Or.inr ⟨ew1, lid, tnd, k, Δu, hE1,
                        (hSpineRay_edge hE1.2.1 hE1.2.2.2.1 hE1.1 hu_le hE1.2.2.2.2.1
                          (ExpEdge.wire (r0 := r0) ew hew t S hS) (fun _ _ _ _ heq => by injection heq with hw'; exact hne_ext ew1 lid tnd k Δu hE1 hw')).1.mpr hR1⟩
                  refine ⟨hiff, fun hs hdstP z => ?_⟩
                  obtain ⟨ew1, lid, tnd, k, Δu, hE1, hRs⟩ := hs.resolve_left hnHs
                  have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                    rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                  have hsr := hSpineRay_edge
                    (Su := pushTail ((iterCompFam X_fam.inv k).atR r0).inv (addNatPReal Δu v0.t) (iterPushAddOne Δu v0.t v0.S))
                    hE1.2.1 hE1.2.2.2.1 hE1.1 hu_le hE1.2.2.2.2.1
                    (ExpEdge.wire (r0 := r0) ew hew t S hS) (fun _ _ _ _ heq => by injection heq with hw'; exact hne_ext ew1 lid tnd k Δu hE1 hw')
                  have hRd := hsr.1.mp hRs
                  rw [hLiftL hs hE1 hRs, hLiftL hdstP hE1 hRd]
                  exact hsr.2 hRs hRd (germHomeo (iterCompFam X_fam.inv k).inv (iterGermAddOne Δu z))
              · -- Case B: Era wire `l1.p1 --id--> er.p0`!
                have hnLs : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                  rintro ⟨ew1, lid, tnd, k, Δu, hE1, hR1⟩
                  have hu_le : (((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)).le PReal.one := by
                    rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k Δu ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                  have hne : ew ≠ ew1 := fun heq => by
                    subst heq
                    rcases hE1.2.2.2.2.2.2.2.2.1 with ⟨ht1t, h1 | h1, _, _⟩ | ⟨ht1t, h1, _, _⟩ <;> (rw [hdst] at h1; try simp at h1)
                    have := C.hwf.nodup er her tnd hE1.2.2.1 h1; rw [this, ht1t] at hertag; cases hertag
                  have hRd := (hSpineRay_edge hE1.2.1 hE1.2.2.2.1 hE1.1 hu_le hE1.2.2.2.2.1
                    (ExpEdge.wire (r0 := r0) ew hew t S hS) (fun _ _ _ _ heq => by injection heq with hw'; exact hne hw')).1.mp hR1
                  rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hRd with hp | ⟨_, _, d', hd', _, hdt', _, _, hp | hp | hp⟩ <;>
                  (dsimp only [ExpEdge.dst] at hp; rw [hdst] at hp; try simp at hp)
                  have := C.hwf.nodup er her d' hd' hp; rw [this, hdt'] at hertag; cases hertag
                have hnLd : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                  rintro ⟨ew1, lid, _, _, _, hE1, hR1⟩
                  rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hR1 with hp | ⟨_, _, d', hd', _, hdt', _, _, hp | hp | hp⟩ <;>
                  (dsimp only [ExpEdge.dst] at hp; rw [hdst] at hp; try simp at hp)
                  have := C.hwf.nodup er her d' hd' hp; rw [this, hdt'] at hertag; cases hertag
                obtain ⟨her_dep, her_in⟩ := C.hEraSpec l1 hl1 er her ew hew hl1tag hertag hsrc hdst
                have hpd_eq : portDepthOf C.ndDepth l1 .p1 = portDepthOf C.ndDepth er .p0 := by
                  simp only [portDepthOf, hl1tag, hertag, her_dep]
                have hsrc_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).src ≠ v0 := fun h => hv0_no_src ew hew (congrArg ExpV.ep h)
                have hdst_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst ≠ v0 := fun h => by
                  have := congrArg ExpV.ep h; dsimp only [ExpEdge.dst] at this; rw [hdst] at this
                  rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at this; try simp at this)
                  have := C.hwf.nodup er her nd0 hnd0 this; rw [this, hnt] at hertag; cases hertag
                have hSt : pushTail (ew.weight.atR r0) t S = S := by rw [hw]; exact pushTail_id hS
                have htf : (ew.weight.atR r0).fwd t = t := by rw [hw]; rfl
                have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                  constructor
                  · intro hs; rcases hs.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                    · exact False.elim (hsrc_nv0 h)
                    · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; rw [hsrc] at hep
                      injection hep with hid hsl; subst hsl; have := C.hwf.nodup l1 hl1 nd' hnd' hid; subst this
                      have herin := (her_in s0 hs0 hs0_lam).mpr ⟨hlo, hhi⟩
                      rw [hpd_eq] at hpd ht_eq hS_eq
                      exact Or.inl (Or.inr ⟨er, her, .p0, hdst, herin.1, herin.2, hpd, by dsimp only [ExpEdge.dst]; rw [htf]; exact ht_eq, by dsimp only [ExpEdge.dst]; rw [hSt]; exact hS_eq⟩)
                  · intro hdstP; rcases hdstP.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                    · exact False.elim (hdst_nv0 h)
                    · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; rw [hdst] at hep
                      injection hep with hid hsl; subst hsl; have := C.hwf.nodup er her nd' hnd' hid; subst this
                      have hl1in := (her_in s0 hs0 hs0_lam).mp ⟨hlo, hhi⟩
                      rw [htf] at ht_eq; rw [hSt] at hS_eq
                      exact Or.inl (Or.inr ⟨l1, hl1, .p1, hsrc, hl1in.1, hl1in.2, hpd_eq.symm ▸ hpd, hpd_eq.symm ▸ ht_eq, hpd_eq.symm ▸ hS_eq⟩)
                refine ⟨hiff, fun hs hdstP z => ?_⟩
                have hHs := hs.resolve_right hnLs; have hHd := hdstP.resolve_right hnLd
                obtain ⟨Δ, ht⟩ := hTypeH_d _ hHs
                have htd : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst.t = addNatPReal Δ v0.t := by
                  dsimp only [ExpEdge.dst]; dsimp only [ExpEdge.src] at ht; rw [htf, ht]
                rw [hLiftH hs Δ ht hHs, hLiftH hdstP Δ htd hHd]
                dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at ht htd ⊢
                have hcast_id : ∀ {a b : PReal} (hab : a = b) (h2 : (ew.weight.atR r0).fwd a = a)
                    (h3 : (ew.weight.atR r0).fwd a = b) (g : Germ r0 b),
                    germHomeo ew.weight (hab.symm ▸ g : Germ r0 a) = (h3.symm ▸ g : Germ r0 ((ew.weight.atR r0).fwd a)) := by
                  intro a b hab; subst hab; intro h2 _ g; exact hwf_id ew.weight hw h2 g
                exact hcast_id ht htf htd (iterGermAddOne Δ z)
              · -- Case C: Subterm plug wire `s (lam.p0 or app.p2) --id--> dst`!
                have hnLs : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                  rintro ⟨ew1, lid, _, _, _, hE1, hR1⟩
                  rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hR1 with hp | ⟨_, _, d', hd', _, hdt', _, _, hp | hp | hp⟩ <;>
                  rcases hs_ep with ⟨hst, hsrc⟩ | ⟨hst, hsrc⟩ <;>
                  (dsimp only [ExpEdge.src] at hp; rw [hsrc] at hp; try simp at hp)
                  · have := C.hwf.nodup s hs d' hd' hp; rw [this, hdt'] at hst; cases hst
                  · have := C.hwf.nodup s hs d' hd' hp; rw [this, hdt'] at hst; cases hst
                have hnLd : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                  rintro ⟨ew1, lid, _, _, _, hE1, hR1⟩
                  rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hR1 with hp | ⟨_, _, d', hd', _, hdt', _, _, hp | hp | hp⟩
                  · exact (hWireDstNeg ew hew lid hE1.2.1).1 hE1.2.2.2.1 |>.2 hp
                  · rcases hdst_c with hd1 | ⟨tnd, htnd, ⟨htt, hd1 | hd1, _⟩ | ⟨htt, hd1, _⟩⟩ <;>
                    (dsimp only [ExpEdge.dst] at hp; rw [hd1] at hp; try simp at hp)
                    have := C.hwf.nodup tnd htnd d' hd' hp; rw [this, hdt'] at htt; cases htt
                  · exact (hWireDstNeg ew hew d' hd').2.2 hdt' |>.1 hp
                  · exact (hWireDstNeg ew hew d' hd').2.2 hdt' |>.2 hp
                have hSt : pushTail (ew.weight.atR r0) t S = S := by rw [hw]; exact pushTail_id hS
                have htf : (ew.weight.atR r0).fwd t = t := by rw [hw]; rfl
                have hsrc_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).src ≠ v0 := fun h => hv0_no_src ew hew (congrArg ExpV.ep h)
                by_cases hew_eq0 : ew = ew0
                · -- The boundary plug wire `ew0 : s0.p0 --id--> v0.ep`!
                  subst hew_eq0
                  have hs_eq_s0 : s = s0 := by
                    rcases hs_ep with ⟨hst, hsrc⟩ | ⟨hst, hsrc⟩
                    · rw [hsrc0] at hsrc; injection hsrc with hid; exact C.hwf.nodup s hs s0 hs0 hid.symm
                    · rw [hsrc0] at hsrc; simp at hsrc
                  subst hs_eq_s0
                  have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    constructor
                    · intro hsrcP
                      rcases hsrcP.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, hS_eq⟩
                      · exact False.elim (hsrc_nv0 h)
                      · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; rw [hsrc0] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup s hs nd' hnd' hid; subst this
                        have hpd0 : portDepthOf C.ndDepth s .p0 = d0 := by unfold portDepthOf; rw [hs0_lam, hl0_depth]
                        rw [hpd0, Nat.sub_self] at ht_eq hS_eq
                        refine Or.inl (Or.inl (ExpV.ext hew0_dst ?_ ?_))
                        · dsimp only [ExpEdge.dst]; rw [htf]; exact ht_eq
                        · dsimp only [ExpEdge.dst]; rw [hSt]; exact hS_eq
                    · intro hdstP
                      rcases hdstP.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, hlo, hhi, _, _, _⟩
                      · have ht_eq : t = v0.t := by have h1 := congrArg ExpV.t h; dsimp only [ExpEdge.dst] at h1; rwa [htf] at h1
                        have hS_eq : S = v0.S := by have h1 := congrArg ExpV.S h; dsimp only [ExpEdge.dst] at h1; rwa [hSt] at h1
                        have hpd0 : portDepthOf C.ndDepth s .p0 = d0 := by unfold portDepthOf; rw [hs0_lam, hl0_depth]
                        exact Or.inl (Or.inr ⟨s, hs, .p0, hsrc0, Nat.le_refl _, hl0_bounds.1, by rw [hpd0]; exact Nat.le_refl _,
                          by dsimp only [ExpEdge.src]; rw [hpd0, Nat.sub_self]; exact ht_eq,
                          by dsimp only [ExpEdge.src]; rw [hpd0, Nat.sub_self]; exact hS_eq⟩)
                      · exfalso
                        dsimp only [ExpEdge.dst] at hep; rw [hew0_dst] at hep
                        rcases hnd0_ep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> rw [h1] at hep <;>
                        (injection hep with hid; have := C.hwf.nodup nd0 hnd0 nd' hnd' hid; subst this; exact hv0_not_in_s0 ⟨hlo, hhi⟩)
                  refine ⟨hiff, fun hsrcP hdstP z => ?_⟩
                  have hHs := hsrcP.resolve_right hnLs; have hHd := hdstP.resolve_right hnLd
                  obtain ⟨Δ, ht⟩ := hTypeH_d _ hHs
                  have htd : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst.t = addNatPReal Δ v0.t := by
                    dsimp only [ExpEdge.dst]; dsimp only [ExpEdge.src] at ht; rw [htf, ht]
                  rw [hLiftH hsrcP Δ ht hHs, hLiftH hdstP Δ htd hHd]
                  dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at ht htd ⊢
                  have hcast_id : ∀ {a b : PReal} (hab : a = b) (h2 : (ew.weight.atR r0).fwd a = a)
                      (h3 : (ew.weight.atR r0).fwd a = b) (g : Germ r0 b),
                      germHomeo ew.weight (hab.symm ▸ g : Germ r0 a) = (h3.symm ▸ g : Germ r0 ((ew.weight.atR r0).fwd a)) := by
                    intro a b hab; subst hab; intro h2 _ g; exact hwf_id ew.weight hw h2 g
                  exact hcast_id ht htf htd (iterGermAddOne Δ z)
                · -- Non-boundary plug wire (`ew ≠ ew0`, hence `s.id ≠ s0.id` and `e.dst ≠ v0`)!
                  have hdst_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst ≠ v0 := fun h =>
                    hew_eq0 (C.hDstUniq ew hew ew0 hew0 ((congrArg ExpV.ep h).trans hew0_dst.symm))
                  have hs_ne_s0 : s.id ≠ s0.id := fun hid => by
                    have := C.hwf.nodup s hs s0 hs0 hid; subst this
                    rcases hs_ep with ⟨_, hsrc⟩ | ⟨hsa, _⟩
                    · exact hew_eq0 (C.hSrcUniq ew hew ew0 hew0 (hsrc.trans hsrc0.symm))
                    · rw [hs0_lam] at hsa; cases hsa
                  rcases hdst_c with hroot | ⟨tnd, htnd, htdst⟩
                  · -- Root plug wire: outside `s0`, so neither endpoint is in `PC1`!
                    have hnHs : ¬ TypeH (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                      intro hH; rcases hH with h | ⟨nd', hnd', _, hep, hlo, hhi, _, _, _⟩
                      · exact hsrc_nv0 h
                      · dsimp only [ExpEdge.src] at hep
                        have hsid : s.id = nd'.id := by
                          rcases hs_ep with ⟨_, hsrc⟩ | ⟨_, hsrc⟩ <;> (rw [hsrc] at hep; exact (PortEndpoint.node.inj hep).1)
                        have := C.hwf.nodup s hs nd' hnd' hsid; subst this
                        exact C.hRootPlugOut ew hew s hs s0 hs0 hs_ep hroot hs0_lam hs_ne_s0 ⟨hlo, hhi⟩
                    have hnHd : ¬ TypeH (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                      intro hH; rcases hH with h | ⟨_, _, _, hep, _, _, _, _, _⟩
                      · exact hdst_nv0 h
                      · dsimp only [ExpEdge.dst] at hep; rw [hroot] at hep; cases hep
                    exact ⟨⟨fun h => False.elim (hnHs (h.resolve_right hnLs)), fun h => False.elim (hnHd (h.resolve_right hnLd))⟩,
                           fun h => False.elim (hnHs (h.resolve_right hnLs))⟩
                  · -- Internal/external plug wire `s → tnd` (`s.id ≠ s0.id`), depth preserved & DFS interval preserved!
                    obtain ⟨sl_s, hsrc_s, hpd_s⟩ : ∃ sl_s, ew.src = .node s.id sl_s ∧ portDepthOf C.ndDepth s sl_s = C.ndDepth s.id := by
                      rcases hs_ep with ⟨hst, hsrc⟩ | ⟨hst, hsrc⟩
                      · exact ⟨.p0, hsrc, by unfold portDepthOf; rw [hst]⟩
                      · exact ⟨.p2, hsrc, by unfold portDepthOf; rw [hst]⟩
                    obtain ⟨sl_t, hdst_t, hpd_t, hdst_or⟩ :
                        ∃ sl_t, ew.dst = .node tnd.id sl_t ∧
                          portDepthOf C.ndDepth tnd sl_t = C.ndDepth s.id ∧
                          (ew.dst = .node tnd.id .p0 ∨ ew.dst = .node tnd.id .p1 ∨ ew.dst = .node tnd.id .p2) := by
                      rcases htdst with ⟨htt, hd1 | hd1, hdep⟩ | ⟨htt, hd1, hdep⟩
                      · exact ⟨.p0, hd1, by unfold portDepthOf; rw [htt, hdep], Or.inl hd1⟩
                      · exact ⟨.p1, hd1, by unfold portDepthOf; rw [htt, hdep], Or.inr (Or.inl hd1)⟩
                      · exact ⟨.p2, hd1, by unfold portDepthOf; rw [htt, hdep], Or.inr (Or.inr hd1)⟩
                    have hnest := C.hPlugNest ew hew s hs tnd htnd hs_ep hdst_or s0 hs0 hs0_lam hs_ne_s0
                    have hpd_eq : portDepthOf C.ndDepth s sl_s = portDepthOf C.ndDepth tnd sl_t := hpd_s.trans hpd_t.symm
                    have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                      constructor
                      · intro hsrcP; rcases hsrcP.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                        · exact False.elim (hsrc_nv0 h)
                        · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; rw [hsrc_s] at hep
                          injection hep with hid hsl; subst hsl; have := C.hwf.nodup s hs nd' hnd' hid; subst this
                          have htin := hnest.mp ⟨hlo, hhi⟩
                          rw [hpd_eq] at hpd ht_eq hS_eq
                          exact Or.inl (Or.inr ⟨tnd, htnd, sl_t, hdst_t, htin.1, htin.2, hpd,
                            by dsimp only [ExpEdge.dst]; rw [htf]; exact ht_eq,
                            by dsimp only [ExpEdge.dst]; rw [hSt]; exact hS_eq⟩)
                      · intro hdstP; rcases hdstP.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, hlo, hhi, hpd, ht_eq, hS_eq⟩
                        · exact False.elim (hdst_nv0 h)
                        · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; rw [hdst_t] at hep
                          injection hep with hid hsl; subst hsl; have := C.hwf.nodup tnd htnd nd' hnd' hid; subst this
                          have hsin := hnest.mpr ⟨hlo, hhi⟩
                          rw [htf] at ht_eq; rw [hSt] at hS_eq
                          exact Or.inl (Or.inr ⟨s, hs, sl_s, hsrc_s, hsin.1, hsin.2, hpd_eq.symm ▸ hpd, hpd_eq.symm ▸ ht_eq, hpd_eq.symm ▸ hS_eq⟩)
                    refine ⟨hiff, fun hsrcP hdstP z => ?_⟩
                    have hHs := hsrcP.resolve_right hnLs; have hHd := hdstP.resolve_right hnLd
                    obtain ⟨Δ, ht⟩ := hTypeH_d _ hHs
                    have htd : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst.t = addNatPReal Δ v0.t := by
                      dsimp only [ExpEdge.dst]; dsimp only [ExpEdge.src] at ht; rw [htf, ht]
                    rw [hLiftH hsrcP Δ ht hHs, hLiftH hdstP Δ htd hHd]
                    dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at ht htd ⊢
                    have hcast_id : ∀ {a b : PReal} (hab : a = b) (h2 : (ew.weight.atR r0).fwd a = a)
                        (h3 : (ew.weight.atR r0).fwd a = b) (g : Germ r0 b),
                        germHomeo ew.weight (hab.symm ▸ g : Germ r0 a) = (h3.symm ▸ g : Germ r0 ((ew.weight.atR r0).fwd a)) := by
                      intro a b hab; subst hab; intro h2 _ g; exact hwf_id ew.weight hw h2 g
                    exact hcast_id ht htf htd (iterGermAddOne Δ z)
              · -- Case D: Variable leaf wire `src_leaf(l1) --Y^k--> tnd`!
                -- Extract unified source node `pnd`, target port `sl_t`, and shift count `k`!
                obtain ⟨pnd, sl_p, hpnd, hpnd_ep, hpnd_pd, hpnd_in_iff, hpnd_not_s0p0⟩ :
                    ∃ (pnd : FamNode) (sl_p : PortSlot), pnd ∈ net.nodes ∧
                      ew.src = .node pnd.id sl_p ∧
                      portDepthOf C.ndDepth pnd sl_p = C.ndDepth l1.id + 1 ∧
                      ((s0.id ≤ pnd.id ∧ pnd.id < C.lamHi s0.id) ↔ (s0.id ≤ l1.id ∧ l1.id < C.lamHi s0.id)) ∧
                      (pnd.id = s0.id → sl_p ≠ .p0) := by
                  rcases hsrc_d with ⟨_, hsrc⟩ | ⟨j0, hj0, hsrc⟩ | ⟨hpos, hsrc⟩
                  · refine ⟨l1, .p1, hl1, hsrc, by unfold portDepthOf; rw [hl1tag], Iff.rfl, fun _ h => by cases h⟩
                  · obtain ⟨dj, hdj, hdjid, hdjt, hdjb, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j0 hj0
                    obtain ⟨_, _, _, _, _, _, hdj_dep, _, hdj_in⟩ := C.hDupSpec dj hdj hdjt
                    refine ⟨dj, .p1, hdj, by rw [hsrc, hdjid],
                      by unfold portDepthOf; rw [hdjt, hdj_dep, hdjb],
                      by have := hdj_in s0 hs0 hs0_lam; rwa [hdjb] at this,
                      fun _ h => by cases h⟩
                  · obtain ⟨dj, hdj, hdjid, hdjt, hdjb, _⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
                    obtain ⟨_, _, _, _, _, _, hdj_dep, _, hdj_in⟩ := C.hDupSpec dj hdj hdjt
                    refine ⟨dj, .p2, hdj, by rw [hsrc, hdjid],
                      by unfold portDepthOf; rw [hdjt, hdj_dep, hdjb],
                      by have := hdj_in s0 hs0 hs0_lam; rwa [hdjb] at this,
                      fun _ h => by cases h⟩
                obtain ⟨sl_t, hdst_t, hle_d, k, hk_eq, hw_k, htnd_not_s0p0⟩ :
                    ∃ (sl_t : PortSlot), ew.dst = .node tnd.id sl_t ∧
                      C.ndDepth l1.id + 1 ≤ portDepthOf C.ndDepth tnd sl_t ∧
                      ∃ k : Nat, k = portDepthOf C.ndDepth tnd sl_t - (C.ndDepth l1.id + 1) ∧
                      ew.weight = iterCompFam X_fam.inv k ∧
                      (tnd.id = s0.id → sl_t ≠ .p0) := by
                  rcases hdst_d with ⟨htt, hd1 | hd1, hle, hwk⟩ | ⟨htt, hd1, hle, hwk⟩
                  · exact ⟨.p0, hd1, by unfold portDepthOf; rw [htt]; exact hle,
                      C.ndDepth tnd.id - (C.ndDepth l1.id + 1), by unfold portDepthOf; rw [htt], hwk,
                      fun hid _ => by have := C.hwf.nodup tnd htnd s0 hs0 hid; rw [this, hs0_lam] at htt; cases htt⟩
                  · exact ⟨.p1, hd1, by unfold portDepthOf; rw [htt]; exact hle,
                      C.ndDepth tnd.id - (C.ndDepth l1.id + 1), by unfold portDepthOf; rw [htt], hwk,
                      fun _ h => by cases h⟩
                  · exact ⟨.p2, hd1, by unfold portDepthOf; rw [htt]; exact hle,
                      (C.ndDepth tnd.id + 1) - (C.ndDepth l1.id + 1), by unfold portDepthOf; rw [htt], hwk,
                      fun _ h => by cases h⟩
                have hsrc_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).src ≠ v0 := fun h => hv0_no_src ew hew (congrArg ExpV.ep h)
                have hdst_nv0 : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst ≠ v0 := fun h => by
                  have heq := C.hDstUniq ew hew ew0 hew0 ((congrArg ExpV.ep h).trans hew0_dst.symm)
                  have hsrc_eq : ew.src = ew0.src := congrArg FamWire.src heq
                  rw [hpnd_ep, hsrc0] at hsrc_eq
                  injection hsrc_eq with hid hsl
                  exact hpnd_not_s0p0 hid hsl
                have hnLd : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                  rintro ⟨ew1, lid, _, k1, Δu1, hE1, hR1⟩
                  have hu_le : (((iterCompFam X_fam.inv k1).atR r0).bwd (addNatPReal Δu1 v0.t)).le PReal.one := by
                    rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k1 Δu1 ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                  have hfree : G.isFree (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    refine ⟨hR1.1 ▸ hu_le, tnd, htnd, ?_⟩
                    rcases hdst_d with ⟨htt, hd1, _, _⟩ | ⟨htt, hd1, _, _⟩
                    · exact Or.inl ⟨htt, hd1⟩
                    · exact Or.inr ⟨htt, hd1⟩
                  exact hSpineNotFree hE1.2.1 hE1.2.2.2.1 hR1 hfree
                by_cases hl1in : s0.id ≤ l1.id ∧ l1.id < C.lamHi s0.id
                · -- Subcase D1: Internal variable wire (`l1 ∈ [s0, lamHi s0)` ⇒ `tnd ∈ [s0, lamHi s0)`, `TypeH ↔ TypeH` with `t > 1`!)
                  have htndin : s0.id ≤ tnd.id ∧ tnd.id < C.lamHi s0.id := (hscope s0 hs0 hs0_lam).1 hl1in
                  have hpndin : s0.id ≤ pnd.id ∧ pnd.id < C.lamHi s0.id := hpnd_in_iff.mpr hl1in
                  have hnLs : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                    rintro ⟨ew1, lid, _, _, _, hE1, hR1⟩
                    rcases hSpineEpInfo hE1.2.1 hE1.2.2.2.1 hR1 with hp | ⟨_, _, d', hd', _, hdt', hdb', _, hp | hp | hp⟩ <;>
                    (dsimp only [ExpEdge.src] at hp; rw [hpnd_ep] at hp; injection hp with hid)
                    all_goals
                      have hne_out := hE1.2.2.2.2.2.2.1
                    · have := C.hwf.nodup pnd hpnd lid hE1.2.1 hid; subst this; exact hne_out hpndin
                    · have := C.hwf.nodup pnd hpnd d' hd' hid; subst this
                      obtain ⟨_, _, _, _, _, _, _, _, hd'_in⟩ := C.hDupSpec pnd hpnd hdt'
                      have := (hd'_in s0 hs0 hs0_lam).mp hpndin; rw [hdb'] at this; exact hne_out this
                    · have := C.hwf.nodup pnd hpnd d' hd' hid; subst this
                      obtain ⟨_, _, _, _, _, _, _, _, hd'_in⟩ := C.hDupSpec pnd hpnd hdt'
                      have := (hd'_in s0 hs0 hs0_lam).mp hpndin; rw [hdb'] at this; exact hne_out this
                    · have := C.hwf.nodup pnd hpnd d' hd' hid; subst this
                      obtain ⟨_, _, _, _, _, _, _, _, hd'_in⟩ := C.hDupSpec pnd hpnd hdt'
                      have := (hd'_in s0 hs0 hs0_lam).mp hpndin; rw [hdb'] at this; exact hne_out this
                  have hge1_p : d0 + 1 ≤ portDepthOf C.ndDepth pnd sl_p := hTypeH_gt1 hpnd hpndin.1 hpndin.2 hpnd_not_s0p0
                  have hge1_t : d0 + 1 ≤ portDepthOf C.ndDepth tnd sl_t := hTypeH_gt1 htnd htndin.1 htndin.2 htnd_not_s0p0
                  let Δs := portDepthOf C.ndDepth pnd sl_p - d0
                  let Δd := portDepthOf C.ndDepth tnd sl_t - d0
                  have hΔs_pos : 1 ≤ Δs := by omega
                  have hΔd_eq : Δd = k + Δs := by dsimp only [Δs, Δd]; rw [hk_eq, ← hpnd_pd]; omega
                  have hts_gt1 : PReal.one.lt (addNatPReal Δs v0.t) := by
                    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Δs ≠ 0)
                    rw [hm]; exact addNatPReal_pos_gt_one m v0.t
                  have hfwd_s : (ew.weight.atR r0).fwd (addNatPReal Δs v0.t) = addNatPReal Δd v0.t := by
                    rw [hw_k, iterCompFam_atR]; dsimp only [HomeoFam.inv]
                    rw [iterShift_fwd_high (hX r0) k hts_gt1, ← addNatPReal_add, hΔd_eq]
                  have hS_valid_s : TailValid (addNatPReal Δs v0.t) (iterPushAddOne Δs v0.t v0.S) := by
                    clear hfwd_s; induction Δs with | zero => exact v0.htail | succ m _ => exact pushAddOne_valid _ _
                  have hpush_s : pushTail (ew.weight.atR r0) (addNatPReal Δs v0.t) (iterPushAddOne Δs v0.t v0.S) =
                      iterPushAddOne Δd v0.t v0.S := by
                    rw [hw_k, iterCompFam_atR]; dsimp only [HomeoFam.inv]
                    rw [iterPushTail_invShift_high (hX r0) k hts_gt1 (iterPushAddOne Δs v0.t v0.S) hS_valid_s, ← iterPushAddOne_add, hΔd_eq]
                  have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                    constructor
                    · intro hsrcP; rcases hsrcP.resolve_right hnLs with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, hS_eq⟩
                      · exact False.elim (hsrc_nv0 h)
                      · dsimp only [ExpEdge.src] at hep ht_eq hS_eq; rw [hpnd_ep] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup pnd hpnd nd' hnd' hid; subst this
                        refine Or.inl (Or.inr ⟨tnd, htnd, sl_t, hdst_t, htndin.1, htndin.2, by have := hTypeH_gt1 htnd htndin.1 htndin.2 htnd_not_s0p0; omega, ?_, ?_⟩)
                        · dsimp only [ExpEdge.dst]; rw [ht_eq]; exact hfwd_s
                        · dsimp only [ExpEdge.dst]; rw [ht_eq, hS_eq]; exact hpush_s
                    · intro hdstP; rcases hdstP.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, hS_eq⟩
                      · exact False.elim (hdst_nv0 h)
                      · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; rw [hdst_t] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup tnd htnd nd' hnd' hid; subst this
                        have ht_s : t = addNatPReal Δs v0.t := by
                          have h1 := congrArg (ew.weight.atR r0).bwd (ht_eq.trans hfwd_s.symm)
                          rwa [(ew.weight.atR r0).bwd_fwd, (ew.weight.atR r0).bwd_fwd] at h1
                        have hS_s : S = iterPushAddOne Δs v0.t v0.S := by
                          have h1 : pushTail (ew.weight.atR r0) t S = pushTail (ew.weight.atR r0) t (iterPushAddOne Δs v0.t v0.S) := by
                            rw [ht_s] at hS_eq ⊢; exact hS_eq.trans hpush_s.symm
                          have h2 := congrArg (pushTail (ew.weight.atR r0).inv ((ew.weight.atR r0).fwd t)) h1
                          have htv : TailValid t (iterPushAddOne Δs v0.t v0.S) := ht_s ▸ hS_valid_s
                          rwa [pushTail_bwd_fwd _ hS, pushTail_bwd_fwd _ htv] at h2
                        exact Or.inl (Or.inr ⟨pnd, hpnd, sl_p, hpnd_ep, hpndin.1, hpndin.2, by omega, ht_s, hS_s⟩)
                  refine ⟨hiff, fun hsrcP hdstP z => ?_⟩
                  have hHs := hsrcP.resolve_right hnLs; have hHd := hdstP.resolve_right hnLd
                  have hts : (ExpEdge.wire (r0 := r0) ew hew t S hS).src.t = addNatPReal Δs v0.t := by
                    rcases hHs with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, _⟩
                    · exact False.elim (hsrc_nv0 h)
                    · dsimp only [ExpEdge.src] at hep ht_eq; rw [hpnd_ep] at hep
                      injection hep with hid hsl; subst hsl; have := C.hwf.nodup pnd hpnd nd' hnd' hid; subst this; exact ht_eq
                  have htd : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst.t = addNatPReal Δd v0.t := by
                    dsimp only [ExpEdge.dst]; dsimp only [ExpEdge.src] at hts; rw [hts]; exact hfwd_s
                  rw [hLiftH hsrcP Δs hts hHs, hLiftH hdstP Δd htd hHd]
                  dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at hts htd ⊢
                  have htr_d1 : ∀ (a : PReal) (ha : a = addNatPReal Δs v0.t)
                      (h1 : (ew.weight.atR r0).fwd a = addNatPReal Δd v0.t),
                      germHomeo ew.weight (ha.symm ▸ iterGermAddOne Δs z : Germ r0 a) =
                      (h1.symm ▸ iterGermAddOne Δd z : Germ r0 ((ew.weight.atR r0).fwd a)) := by
                    intro a ha; subst ha; intro h1
                    have h2 : (ew.weight.atR r0).fwd (addNatPReal Δs v0.t) = addNatPReal k (addNatPReal Δs v0.t) := by
                      rw [hw_k, iterCompFam_atR]; exact iterShift_fwd_high (hX r0) k hts_gt1
                    rw [hwf_iter ew.weight k hw_k hts_gt1 h2 (iterGermAddOne Δs z)]
                    have hadd := iterGermAddOne_add (r0 := r0) k Δs z
                    have hcast_eq : ∀ (n m : Nat) (hnm : n = m)
                        (e1 : (ew.weight.atR r0).fwd (addNatPReal Δs v0.t) = addNatPReal k (addNatPReal Δs v0.t))
                        (e2 : (ew.weight.atR r0).fwd (addNatPReal Δs v0.t) = addNatPReal m v0.t)
                        (e3 : addNatPReal n v0.t = addNatPReal k (addNatPReal Δs v0.t)),
                        (e3 ▸ iterGermAddOne n z : Germ r0 (addNatPReal k (addNatPReal Δs v0.t))) = iterGermAddOne k (iterGermAddOne Δs z) →
                        (e1.symm ▸ iterGermAddOne k (iterGermAddOne Δs z) : Germ r0 ((ew.weight.atR r0).fwd (addNatPReal Δs v0.t))) =
                        (e2.symm ▸ iterGermAddOne m z : Germ r0 ((ew.weight.atR r0).fwd (addNatPReal Δs v0.t))) := by
                      intro n m hnm; subst hnm; intro e1 e2 e3 h
                      rw [← h]
                      have htr2 : ∀ {x y z1 : PReal} (p1 : x = y) (p2 : z1 = y) (p3 : z1 = x) (g : Germ r0 x),
                          (p2.symm ▸ (p1 ▸ g : Germ r0 y) : Germ r0 z1) = (p3.symm ▸ g : Germ r0 z1) := by
                        intro x y z1 p1 p2; subst p1; subst p2; intro _ _; rfl
                      exact htr2 e3 e1 e2 (iterGermAddOne n z)
                    exact hcast_eq (k + Δs) Δd hΔd_eq.symm h2 h1 (addNatPReal_add k Δs v0.t) hadd
                  exact htr_d1 t hts htd
                · -- `l1 ∉ [s0, lamHi s0)`: split on whether `tnd ∈ [s0, lamHi s0)`!
                  have hnHs : ¬ TypeH (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                    intro hH; rcases hH with h | ⟨nd', hnd', _, hep, hlo, hhi, _, _, _⟩
                    · exact hsrc_nv0 h
                    · dsimp only [ExpEdge.src] at hep; rw [hpnd_ep] at hep
                      injection hep with hid; have := C.hwf.nodup pnd hpnd nd' hnd' hid; subst this
                      exact hl1in (hpnd_in_iff.mp ⟨hlo, hhi⟩)
                  by_cases htndin : s0.id ≤ tnd.id ∧ tnd.id < C.lamHi s0.id
                  · -- Subcase D2: External variable wire ENTERING `s0` (`TypeL ↔ TypeH` BRIDGE!)
                    have hl1_lt_d0 : C.ndDepth l1.id < d0 := by
                      rw [← hl0_depth]; exact (hscope s0 hs0 hs0_lam).2 htndin hl1in
                    let Δu := portDepthOf C.ndDepth tnd sl_t - d0
                    have hΔu_pos : 1 ≤ Δu := by
                      have := hTypeH_gt1 htnd htndin.1 htndin.2 htnd_not_s0p0; omega
                    have hΔu_le_k : Δu ≤ k := by dsimp only [Δu]; rw [hk_eq]; omega
                    have hExt_ew : IsExtW ew l1 tnd k Δu := by
                      refine ⟨hew, hl1, htnd, hl1tag, hsrc_d, htndin, hl1in, hl1_lt_d0, ?_, hΔu_pos, hΔu_le_k, hw_k⟩
                      rcases hdst_d with ⟨htt, hd1, _, hwk⟩ | ⟨htt, hd1, _, hwk⟩
                      · have hpd_t : portDepthOf C.ndDepth tnd sl_t = C.ndDepth tnd.id := by
                          rcases hd1 with h1 | h1 <;> (rw [hdst_t] at h1; injection h1 with _ hsl; subst hsl; unfold portDepthOf; rw [htt])
                        exact Or.inl ⟨htt, hd1, by dsimp only [Δu]; rw [hpd_t], by rw [hk_eq, hpd_t]⟩
                      · have hpd_t : portDepthOf C.ndDepth tnd sl_t = C.ndDepth tnd.id + 1 := by
                          rw [hdst_t] at hd1; injection hd1 with _ hsl; subst hsl; unfold portDepthOf; rw [htt]
                        exact Or.inr ⟨htt, hd1, by dsimp only [Δu]; rw [hpd_t], by rw [hk_eq, hpd_t]⟩
                    let u_t := ((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal Δu v0.t)
                    let S_t := pushTail ((iterCompFam X_fam.inv k).atR r0).inv (addNatPReal Δu v0.t) (iterPushAddOne Δu v0.t v0.S)
                    have hS_valid_u : TailValid (addNatPReal Δu v0.t) (iterPushAddOne Δu v0.t v0.S) := by
                      clear hExt_ew; induction Δu with | zero => exact v0.htail | succ m _ => exact pushAddOne_valid _ _
                    have hiff : PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).src ↔ PC1 (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                      constructor
                      · intro hsrcP
                        obtain ⟨ew1, lid1, tnd1, k1, Δu1, hE1, hR1⟩ := hsrcP.resolve_left hnHs
                        have hew1_eq : ew1 = ew := by
                          apply C.hSrcUniq ew1 hE1.1 ew hew
                          -- Same proof as in `hSpineRay_edge` Case D: `e.src.ep = ew.src` on `onSpineRay lid1 ew1` forces `ew1.src = ew.src`!
                          have hne_c : ew ≠ ew1 → False := fun hne => by
                            have hu1 : (((iterCompFam X_fam.inv k1).atR r0).bwd (addNatPReal Δu1 v0.t)).le PReal.one := by
                              rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k1 Δu1 ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                            have hRd := (hSpineRay_edge hE1.2.1 hE1.2.2.2.1 hE1.1 hu1 hE1.2.2.2.2.1
                              (ExpEdge.wire (r0 := r0) ew hew t S hS) (fun _ _ _ _ heq => by injection heq with hw'; exact hne hw')).1.mp hR1
                            exact hnLd ⟨ew1, lid1, tnd1, k1, Δu1, hE1, hRd⟩
                          exact congrArg FamWire.src (Classical.byContradiction fun h => hne_c (fun h' => h h'.symm))
                        -- Since `ew1 = ew`, `hTypeL_uniq`-style uniqueness forces `lid1 = l1, tnd1 = tnd, k1 = k, Δu1 = Δu`!
                        have hR1' : onSpineRay l1 ew u_t S_t (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                          subst hew1_eq
                          have hlid_eq : lid1 = l1 := by
                            rcases hE1.2.2.2.2.1 with ⟨_, hs1⟩ | ⟨j1, hj1, hs1⟩ | ⟨hp1, hs1⟩ <;>
                            rcases hsrc_d with ⟨_, hs2⟩ | ⟨j2, hj2, hs2⟩ | ⟨hp2, hs2⟩ <;>
                            (rw [hs1] at hs2; try simp at hs2)
                            · exact C.hwf.nodup lid1 hE1.2.1 l1 hl1 hs2
                            · obtain ⟨d2, hd2, hd2id, hd2t, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j2 hj2
                              have hlt1 := hE1.2.2.2.1
                              have := C.hwf.nodup lid1 hE1.2.1 d2 hd2 (by rw [hd2id, hs2]); rw [this, hd2t] at hlt1; cases hlt1
                            · obtain ⟨d1, hd1, hd1id, hd1t, _, _⟩ := C.hDupAt_spec lid1 hE1.2.1 hE1.2.2.2.1 j1 hj1
                              have := C.hwf.nodup d1 hd1 l1 hl1 (by rw [hd1id, hs2]); rw [this, hl1tag] at hd1t; cases hd1t
                            · obtain ⟨d1, hd1, hd1id, _, hd1b, _⟩ := C.hDupAt_spec lid1 hE1.2.1 hE1.2.2.2.1 j1 hj1
                              obtain ⟨d2, hd2, hd2id, _, hd2b, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j2 hj2
                              have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hs2])
                              exact C.hwf.nodup lid1 hE1.2.1 l1 hl1 (by rw [← hd1b, this, hd2b])
                            · obtain ⟨d1, hd1, hd1id, _, hd1b, _⟩ := C.hDupAt_spec lid1 hE1.2.1 hE1.2.2.2.1 (C.dupLen lid1.id - 1) (by omega)
                              obtain ⟨d2, hd2, hd2id, _, hd2b, _⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
                              have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hs2])
                              exact C.hwf.nodup lid1 hE1.2.1 l1 hl1 (by rw [← hd1b, this, hd2b])
                          subst hlid_eq
                          have htnd_eq : tnd1 = tnd := by
                            rcases hE1.2.2.2.2.2.2.2.2.1 with ⟨_, h1 | h1, _, _⟩ | ⟨_, h1, _, _⟩ <;>
                            (rw [hdst_t] at h1; injection h1 with hid) <;>
                            exact C.hwf.nodup tnd1 hE1.2.2.1 tnd htnd hid.symm
                          subst htnd_eq
                          have hkd : k1 = k ∧ Δu1 = Δu := by
                            rcases hE1.2.2.2.2.2.2.2.2.1 with ⟨ht1t, _, hD1, hK1⟩ | ⟨ht1t, _, hD1, hK1⟩ <;>
                            rcases hExt_ew.2.2.2.2.2.2.2.2.1 with ⟨ht2t, _, hD2, hK2⟩ | ⟨ht2t, _, hD2, hK2⟩
                            · exact ⟨hK1.trans hK2.symm, hD1.trans hD2.symm⟩
                            · rw [ht1t] at ht2t; cases ht2t
                            · rw [ht1t] at ht2t; cases ht2t
                            · exact ⟨hK1.trans hK2.symm, hD1.trans hD2.symm⟩
                          rcases hkd with ⟨rfl, rfl⟩; exact hR1
                        have ht_eq : t = u_t := hR1'.1
                        have hS_eq : S = S_t := by
                          rcases hR1'.2 with ⟨_, _, _, h⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
                          · exact h
                          · rcases h1 with ⟨_, h⟩ | ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
                            · exact h
                            · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep
                              obtain ⟨d0, hd0, hd0id, hd0t, _, _⟩ := C.hDupAt_spec l1 hl1 hl1tag j0 hj0
                              injection hep with hid; have := C.hwf.nodup d0 hd0 l1 hl1 (by rw [hd0id, hid]); rw [this, hl1tag] at hd0t; cases hd0t
                            · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                            · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                          · rcases h1 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, h⟩
                            · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                            · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                            · dsimp only [ExpEdge.src] at hep; rw [hse] at hep; injection hep with hid
                              obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec l1 hl1 hl1tag (C.dupLen l1.id - 1) (by omega)
                              obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec l1 hl1 hl1tag j hj
                              have hjeq : C.dupLen l1.id - 1 = j := by have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hid]); rw [← hd1i, this, hd2i]
                              rw [← hjeq, Nat.sub_self] at h; exact h
                        refine Or.inl (Or.inr ⟨tnd, htnd, sl_t, hdst_t, htndin.1, htndin.2, by have := hTypeH_gt1 htnd htndin.1 htndin.2 htnd_not_s0p0; omega, ?_, ?_⟩)
                        · dsimp only [ExpEdge.dst]; rw [hw_k, ht_eq]; exact ((iterCompFam X_fam.inv k).atR r0).fwd_bwd (addNatPReal Δu v0.t)
                        · dsimp only [ExpEdge.dst]; rw [hw_k, ht_eq, hS_eq]; exact pushTail_fwd_bwd _ hS_valid_u
                      · intro hdstP
                        rcases hdstP.resolve_right hnLd with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, hS_eq⟩
                        · exact False.elim (hdst_nv0 h)
                        · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; rw [hdst_t] at hep
                          injection hep with hid hsl; subst hsl; have := C.hwf.nodup tnd htnd nd' hnd' hid; subst this
                          have ht_u : t = u_t := by
                            rw [hw_k] at ht_eq
                            have h1 := congrArg ((iterCompFam X_fam.inv k).atR r0).bwd ht_eq
                            rwa [((iterCompFam X_fam.inv k).atR r0).bwd_fwd] at h1
                          have hS_u : S = S_t := by
                            rw [hw_k] at hS_eq ht_eq
                            have h1 := congrArg (pushTail ((iterCompFam X_fam.inv k).atR r0).inv (addNatPReal Δu v0.t)) hS_eq
                            dsimp only [S_t]; rw [← h1, ← ht_eq]; exact (pushTail_bwd_fwd _ hS).symm
                          refine Or.inr ⟨ew, l1, tnd, k, Δu, hExt_ew, ht_u, ?_⟩
                          rcases hsrc_d with ⟨hl0, hse⟩ | ⟨j0, hj0, hse⟩ | ⟨hpos, hse⟩
                          · exact Or.inl ⟨hl0, hse, hse, hS_u⟩
                          · exact Or.inr (Or.inl ⟨j0, hj0, hse, Or.inl ⟨hse, hS_u⟩⟩)
                          · exact Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inr ⟨C.dupLen l1.id - 1, by omega, hse, by dsimp only [ExpEdge.src]; rw [Nat.sub_self]; exact hS_u⟩)⟩)
                    refine ⟨hiff, fun hsrcP hdstP z => ?_⟩
                    have hHd := hdstP.resolve_right hnLd
                    have htd : (ExpEdge.wire (r0 := r0) ew hew t S hS).dst.t = addNatPReal Δu v0.t := by
                      rcases hHd with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, _⟩
                      · exact False.elim (hdst_nv0 h)
                      · dsimp only [ExpEdge.dst] at hep ht_eq; rw [hdst_t] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup tnd htnd nd' hnd' hid; subst this; exact ht_eq
                    have ht_u : t = u_t := by
                      dsimp only [ExpEdge.dst] at htd; rw [hw_k] at htd
                      have h1 := congrArg ((iterCompFam X_fam.inv k).atR r0).bwd htd
                      rwa [((iterCompFam X_fam.inv k).atR r0).bwd_fwd] at h1
                    have hS_u : S = S_t := by
                      rcases hHd with h | ⟨nd', hnd', sl', hep, _, _, _, ht_eq, hS_eq⟩
                      · exact False.elim (hdst_nv0 h)
                      · dsimp only [ExpEdge.dst] at hep ht_eq hS_eq; rw [hdst_t] at hep
                        injection hep with hid hsl; subst hsl; have := C.hwf.nodup tnd htnd nd' hnd' hid; subst this
                        rw [hw_k] at hS_eq ht_eq
                        have h1 := congrArg (pushTail ((iterCompFam X_fam.inv k).atR r0).inv (addNatPReal Δu v0.t)) hS_eq
                        dsimp only [S_t]; rw [← h1, ← ht_eq]; exact (pushTail_bwd_fwd _ hS).symm
                    have hR_ew : onSpineRay l1 ew u_t S_t (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                      refine ⟨ht_u, ?_⟩
                      rcases hsrc_d with ⟨hl0, hse⟩ | ⟨j0, hj0, hse⟩ | ⟨hpos, hse⟩
                      · exact Or.inl ⟨hl0, hse, hse, hS_u⟩
                      · exact Or.inr (Or.inl ⟨j0, hj0, hse, Or.inl ⟨hse, hS_u⟩⟩)
                      · exact Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inr ⟨C.dupLen l1.id - 1, by omega, hse, by dsimp only [ExpEdge.src]; rw [Nat.sub_self]; exact hS_u⟩)⟩)
                    rw [hLiftL hsrcP hExt_ew hR_ew, hLiftH hdstP Δu htd hHd]
                    dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst] at htd ⊢
                    exact hwf_iter_bwd ew.weight k hw_k hR_ew.1 htd (iterGermAddOne Δu z)
                  · -- Subcase D3: Completely external variable wire (`l1 ∉ [s0, lamHi s0)` and `tnd ∉ [s0, lamHi s0)`)!
                    have hnHd : ¬ TypeH (ExpEdge.wire (r0 := r0) ew hew t S hS).dst := by
                      intro hH; rcases hH with h | ⟨nd', hnd', _, hep, hlo, hhi, _, _, _⟩
                      · exact hdst_nv0 h
                      · dsimp only [ExpEdge.dst] at hep; rw [hdst_t] at hep
                        injection hep with hid; have := C.hwf.nodup tnd htnd nd' hnd' hid; subst this
                        exact htndin ⟨hlo, hhi⟩
                    have hnLs : ¬ TypeL (ExpEdge.wire (r0 := r0) ew hew t S hS).src := by
                      rintro ⟨ew1, lid1, tnd1, k1, Δu1, hE1, hR1⟩
                      have hne : ew ≠ ew1 := fun heq => by
                        subst heq
                        rcases hE1.2.2.2.2.2.2.2.2.1 with ⟨_, h1 | h1, _, _⟩ | ⟨_, h1, _, _⟩ <;>
                        (rw [hdst_t] at h1; injection h1 with hid) <;>
                        (have := C.hwf.nodup tnd htnd tnd1 hE1.2.2.1 hid; subst this; exact htndin hE1.2.2.2.2.2.1)
                      have hu1 : (((iterCompFam X_fam.inv k1).atR r0).bwd (addNatPReal Δu1 v0.t)).le PReal.one := by
                        rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k1 Δu1 ht0_le1 hE1.2.2.2.2.2.2.2.2.2.2.1
                      have hRd := (hSpineRay_edge hE1.2.1 hE1.2.2.2.1 hE1.1 hu1 hE1.2.2.2.2.1
                        (ExpEdge.wire (r0 := r0) ew hew t S hS) (fun _ _ _ _ heq => by injection heq with hw'; exact hne hw')).1.mp hR1
                      exact hnLd ⟨ew1, lid1, tnd1, k1, Δu1, hE1, hRd⟩
                    exact ⟨⟨fun h => False.elim (hnHs (h.resolve_right hnLs)), fun h => False.elim (hnHd (h.resolve_right hnLd))⟩,
                           fun h => False.elim (hnHs (h.resolve_right hnLs))⟩
          have hPC1_walk : ∀ {u v : G.V} (p : TWalk G u v) (hu : PC1 u),
              ∃ hv : PC1 v, ∀ z : Germ r0 v0.t, p.transport (liftC1 u hu z) = liftC1 v hv z :=
            fun p hu => tgraph_closed_lift_invariant (G := G) PC1 liftC1 (fun e => (hPC1_edge e).1) (fun e => (hPC1_edge e).2) p hu
          refine ⟨?_, ?_⟩
          · intro v hfv ⟨p⟩
            obtain ⟨hv, _⟩ := hPC1_walk p (Or.inl (Or.inl rfl))
            rcases hv with (rfl | ⟨nd, hnd, slot, hep, hlo, hhi, _, ht_eq, _⟩) | ⟨_, lid, _, _, _, hE, hR⟩
            · rfl
            · exfalso
              by_cases hsp0 : nd.id = s0.id ∧ slot = .p0
              · obtain ⟨_, nd', hnd', ⟨hnt', h1 | h1⟩ | ⟨hnt', h1⟩⟩ := hfv <;>
                (rw [hep, hsp0.1, hsp0.2] at h1; try simp at h1)
                have := C.hwf.nodup s0 hs0 nd' hnd' h1; rw [this, hnt'] at hs0_lam; cases hs0_lam
              · have hge1 : d0 + 1 ≤ portDepthOf C.ndDepth nd slot := hTypeH_gt1 hnd hlo hhi (fun h1 h2 => hsp0 ⟨h1, h2⟩)
                have hgt1 : PReal.one.lt v.t := by
                  rw [ht_eq]; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : portDepthOf C.ndDepth nd slot - d0 ≠ 0)
                  rw [hm]; exact addNatPReal_pos_gt_one m v0.t
                exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt1 hfv.1)
            · exact False.elim (hSpineNotFree hE.2.1 hE.2.2.2.1 hR hfv)
          · intro v ⟨q⟩ p x
            obtain ⟨hv, _⟩ := hPC1_walk q (Or.inl (Or.inl rfl))
            obtain ⟨z, hz⟩ := hLiftC1_surj v hv x
            obtain ⟨_, htr⟩ := hPC1_walk p hv
            have h := htr z; rwa [hz] at h
        · -- Subcase C2: `s0` is `app` (`ew0 : s0.p2 --id--> v0.ep`)!
          let P2 (v : ExpV) : Prop := v = v0 ∨ v = ⟨.node s0.id .p2, v0.t, v0.S, v0.htail⟩
          have hP2_t : ∀ v, P2 v → v.t = v0.t := fun v h => by rcases h with rfl | rfl <;> rfl
          have hP2_closed : ∀ e : ExpEdge net r0, P2 e.src ↔ P2 e.dst := by
            intro e
            cases e with
            | lamInt nd hnd htag _ t _ _ =>
              constructor
              · intro h; rcases h with h | h <;> (have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep)
                · rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
                  have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at htag; cases htag
                · simp at hep
              · intro h; have ht1 : PReal.one.add t = v0.t := hP2_t _ h
                have hlt := PReal.lt_add_right PReal.one t; rw [ht1] at hlt
                exact False.elim (PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1))
            | appInt _ _ _ _ t _ _ hgt =>
              constructor <;> (intro h; have ht1 : t = v0.t := hP2_t _ h; have hlt := hgt; rw [ht1] at hlt; exact False.elim (PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)))
            | fanPass nd hnd hfan _ t _ _ hgt =>
              have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
              rw [hDupPt nd hnd hdt] at hgt
              constructor <;> (intro h; have ht1 : t = v0.t := hP2_t _ h; have hlt := hgt; rw [ht1] at hlt; exact False.elim (PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)))
            | fanPush nd hnd hfan slot _ _ _ _ =>
              have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
              constructor
              · intro h; rcases h with h | h <;> (have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep)
                · cases slot <;> (simp at hep; rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep) <;>
                  (have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt))
                · cases slot <;> simp at hep
                  have := C.hwf.nodup nd hnd s0 hs0 hep; rw [this, hs0_app] at hdt; cases hdt
              · intro h; rcases h with h | h <;> (have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.dst] at hep)
                · rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
                  have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt
                · simp at hep
            | wire ew hew t S hS =>
              constructor
              · intro h; rcases h with h | h
                · exact False.elim (hv0_no_src ew hew (congrArg ExpV.ep h))
                · have hew_eq := C.hSrcUniq ew hew ew0 hew0 ((congrArg ExpV.ep h).trans hsrc0.symm)
                  subst hew_eq
                  have hSt : pushTail (ew.weight.atR r0) t S = S := by rw [hw0]; exact pushTail_id hS
                  have htf : (ew.weight.atR r0).fwd t = t := by rw [hw0]; rfl
                  refine Or.inl (ExpV.ext hew0_dst ?_ ?_)
                  · dsimp only [ExpEdge.dst]; rw [htf]; exact congrArg ExpV.t h
                  · dsimp only [ExpEdge.dst]; rw [hSt]; exact congrArg ExpV.S h
              · intro h; rcases h with h | h
                · have hew_eq := C.hDstUniq ew hew ew0 hew0 ((congrArg ExpV.ep h).trans hew0_dst.symm)
                  subst hew_eq
                  have hSt : pushTail (ew.weight.atR r0) t S = S := by rw [hw0]; exact pushTail_id hS
                  have htf : (ew.weight.atR r0).fwd t = t := by rw [hw0]; rfl
                  have ht_eq : t = v0.t := by have h1 := congrArg ExpV.t h; dsimp only [ExpEdge.dst] at h1; rwa [htf] at h1
                  have hS_eq : S = v0.S := by have h1 := congrArg ExpV.S h; dsimp only [ExpEdge.dst] at h1; rwa [hSt] at h1
                  exact Or.inr (ExpV.ext hsrc0 ht_eq hS_eq)
                · exact False.elim ((hWireDstNeg ew hew s0 hs0).2.1 hs0_app (congrArg ExpV.ep h))
          let lift2 (v : ExpV) (hv : P2 v) (z : Germ r0 v0.t) : Germ r0 v.t := (hP2_t v hv).symm ▸ z
          have hP2_comm : ∀ (e : ExpEdge net r0) (hs : P2 e.src) (hd : P2 e.dst) (z : Germ r0 v0.t),
              e.fwd (lift2 e.src hs z) = lift2 e.dst hd z := by
            intro e hs hd z
            cases e with
            | lamInt _ _ _ _ t _ _ =>
              have ht1 : PReal.one.add t = v0.t := hP2_t _ hd
              have hlt := PReal.lt_add_right PReal.one t; rw [ht1] at hlt
              exact False.elim (PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1))
            | appInt _ _ _ _ t _ _ hgt =>
              have ht1 : t = v0.t := hP2_t _ hs
              have hlt := hgt; rw [ht1] at hlt
              exact False.elim (PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1))
            | fanPass nd hnd hfan _ t _ _ hgt =>
              have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
              rw [hDupPt nd hnd hdt] at hgt
              have ht1 : t = v0.t := hP2_t _ hs
              have hlt := hgt; rw [ht1] at hlt
              exact False.elim (PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1))
            | fanPush _ _ _ _ _ _ _ _ => rfl
            | wire ew hew t S hS =>
              have hew_eq : ew = ew0 := by
                rcases hd with h | h
                · exact C.hDstUniq ew hew ew0 hew0 ((congrArg ExpV.ep h).trans hew0_dst.symm)
                · exact False.elim ((hWireDstNeg ew hew s0 hs0).2.1 hs0_app (congrArg ExpV.ep h))
              subst hew_eq
              dsimp only [ExpEdge.fwd, ExpEdge.src, ExpEdge.dst, lift2]
              have ht1 : t = v0.t := hP2_t _ hs
              have hwf_id0 : ∀ (a : PReal) (ha : a = v0.t) (W : HomeoFam) (hW : W = HomeoFam.idFam)
                  (h2 : (W.atR r0).fwd a = v0.t) (g : Germ r0 v0.t),
                  germHomeo W (ha.symm ▸ g : Germ r0 a) = (h2.symm ▸ g : Germ r0 ((W.atR r0).fwd a)) := by
                intro a ha W hW; subst ha; subst hW; intro _ g; exact germHomeo_id g
              exact hwf_id0 t ht1 ew.weight hw0 (hP2_t _ hd) z
          have hP2_walk : ∀ {u v : G.V} (p : TWalk G u v) (hu : P2 u),
              ∃ hv : P2 v, ∀ z : Germ r0 v0.t, p.transport (lift2 u hu z) = lift2 v hv z :=
            fun p hu => tgraph_closed_lift_invariant (G := G) P2 lift2 hP2_closed hP2_comm p hu
          refine ⟨?_, ?_⟩
          · intro v hfv ⟨p⟩
            obtain ⟨hv, _⟩ := hP2_walk p (Or.inl rfl)
            rcases hv with rfl | rfl; · rfl
            exfalso; obtain ⟨_, nd, hnd, ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩⟩ := hfv <;> (try simp at h1)
            have := C.hwf.nodup nd hnd s0 hs0 h1.symm; rw [this, hs0_app] at hnt; cases hnt
          · intro v ⟨q⟩ p x
            obtain ⟨hv, _⟩ := hP2_walk q (Or.inl rfl)
            obtain ⟨_, htr⟩ := hP2_walk p hv
            have hinv : ∀ {a b : PReal} (hab : a = b) (g : Germ r0 a), (hab.symm ▸ (hab ▸ g : Germ r0 b) : Germ r0 a) = g := by
              intro a b hab; subst hab; intro _; rfl
            have hlv : lift2 v hv ((hP2_t v hv) ▸ x) = x := hinv (hP2_t v hv) x
            have h := htr ((hP2_t v hv) ▸ x); rwa [hlv] at h
      · -- Case D: `ew0` is a variable leaf wire `src_leaf(lid_ext) --Y^k--> v0.ep`!
        obtain ⟨k, hw0⟩ : ∃ k : Nat, ew0.weight = iterCompFam X_fam.inv k := by
          rcases hdst_ext with ⟨_, _, _, hw⟩ | ⟨_, _, _, hw⟩ <;> exact ⟨_, hw⟩
        let u_ext := ((iterCompFam X_fam.inv k).atR r0).bwd v0.t
        let S_ext := pushTail ((iterCompFam X_fam.inv k).atR r0).inv v0.t v0.S
        have hu_le : u_ext.le PReal.one := by
          change ((iterCompFam X_fam.inv k).atR r0).bwd (addNatPReal 0 v0.t) |>.le PReal.one
          rw [iterCompFam_atR]; exact iterShift_bwd_addNat_le_one (hX r0) k 0 ht0_le1 (Nat.zero_le k)
        let PD (v : ExpV) : Prop := v = v0 ∨ onSpineRay lid_ext ew0 u_ext S_ext v
        let liftD (v : ExpV) (hv : PD v) (z : Germ r0 v0.t) : Germ r0 v.t :=
          if h0 : v = v0 then (h0.symm ▸ z : Germ r0 v.t)
          else
            have hR : onSpineRay lid_ext ew0 u_ext S_ext v := hv.resolve_left h0
            (hR.1.symm ▸ germHomeo (iterCompFam X_fam.inv k).inv z : Germ r0 v.t)
        have hv0_not_ray : ¬ onSpineRay lid_ext ew0 u_ext S_ext v0 :=
          fun hR => hSpineNotFree hlid_ext hlid_tag hR ⟨ht0_le1, nd0, hnd0, hnd0_ep⟩
        have hPD_edge : ∀ e : ExpEdge net r0,
            (PD e.src ↔ PD e.dst) ∧
            (∀ (hs : PD e.src) (hd : PD e.dst) (z : Germ r0 v0.t), e.fwd (liftD e.src hs z) = liftD e.dst hd z) := by
          intro e
          by_cases hew_case : ∃ t S hS hew', e = .wire ew0 hew' t S hS
          · obtain ⟨t, S, hS, hew', rfl⟩ := hew_case
            have hsrc_v0 : (ExpEdge.wire (r0 := r0) ew0 hew' t S hS).src ≠ v0 := fun h => hv0_no_src ew0 hew' (congrArg ExpV.ep h)
            have hdst_nray : ¬ onSpineRay lid_ext ew0 u_ext S_ext (ExpEdge.wire (r0 := r0) ew0 hew' t S hS).dst := by
              intro hR; exact hSpineNotFree hlid_ext hlid_tag hR ⟨hR.1 ▸ hu_le, nd0, hnd0, by rw [← hew0_dst] at hnd0_ep; exact hnd0_ep⟩
            have hiff : PD (ExpEdge.wire (r0 := r0) ew0 hew' t S hS).src ↔ PD (ExpEdge.wire (r0 := r0) ew0 hew' t S hS).dst := by
              constructor
              · intro hs; have hR := hs.resolve_left hsrc_v0
                have ht_eq : t = u_ext := hR.1
                have hS_eq : S = S_ext := by
                  rcases hR.2 with ⟨_, _, _, h⟩ | ⟨j0, hj0, hse, h1⟩ | ⟨hpos, hse, h1⟩
                  · exact h
                  · rcases h1 with ⟨_, h⟩ | ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, _⟩
                    · exact h
                    · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep
                      obtain ⟨d0, hd0, hd0id, hd0t, _, _⟩ := C.hDupAt_spec lid_ext hlid_ext hlid_tag j0 hj0
                      injection hep with hid; have := C.hwf.nodup d0 hd0 lid_ext hlid_ext (by rw [hd0id, hid]); rw [this, hlid_tag] at hd0t; cases hd0t
                    · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                    · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                  · rcases h1 with ⟨hep, _⟩ | ⟨_, _, hep, _⟩ | ⟨j, hj, hep, h⟩
                    · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                    · exfalso; dsimp only [ExpEdge.src] at hep; rw [hse] at hep; simp at hep
                    · dsimp only [ExpEdge.src] at hep; rw [hse] at hep; injection hep with hid
                      obtain ⟨d1, hd1, hd1id, _, _, hd1i⟩ := C.hDupAt_spec lid_ext hlid_ext hlid_tag (C.dupLen lid_ext.id - 1) (by omega)
                      obtain ⟨d2, hd2, hd2id, _, _, hd2i⟩ := C.hDupAt_spec lid_ext hlid_ext hlid_tag j hj
                      have hjeq : C.dupLen lid_ext.id - 1 = j := by have := C.hwf.nodup d1 hd1 d2 hd2 (by rw [hd1id, hd2id, hid]); rw [← hd1i, this, hd2i]
                      rw [← hjeq, Nat.sub_self] at h; exact h
                refine Or.inl (ExpV.ext hew0_dst ?_ ?_)
                · dsimp only [ExpEdge.dst]; rw [ht_eq, hw0]; exact ((iterCompFam X_fam.inv k).atR r0).fwd_bwd v0.t
                · dsimp only [ExpEdge.dst]; rw [ht_eq, hS_eq, hw0]; exact pushTail_fwd_bwd _ v0.htail
              · intro hd; have h0 := hd.resolve_right hdst_nray
                have ht_eq : t = u_ext := by
                  have h1 := congrArg ExpV.t h0; dsimp only [ExpEdge.dst] at h1; rw [hw0] at h1
                  have h2 := congrArg ((iterCompFam X_fam.inv k).atR r0).bwd h1
                  rwa [((iterCompFam X_fam.inv k).atR r0).bwd_fwd] at h2
                have hS_eq : S = S_ext := by
                  have h1 := congrArg ExpV.S h0; dsimp only [ExpEdge.dst] at h1; rw [hw0] at h1
                  have h2 := congrArg (pushTail ((iterCompFam X_fam.inv k).atR r0).inv v0.t) h1
                  dsimp only [S_ext]; rw [← h2]
                  have h3 := congrArg ExpV.t h0; dsimp only [ExpEdge.dst] at h3; rw [hw0] at h3
                  rw [← h3]; exact (pushTail_bwd_fwd _ hS).symm
                refine Or.inr ⟨ht_eq, ?_⟩
                rcases hsrc_ext with ⟨hl0, hse⟩ | ⟨j0, hj0, hse⟩ | ⟨hpos, hse⟩
                · exact Or.inl ⟨hl0, hse, hse, hS_eq⟩
                · exact Or.inr (Or.inl ⟨j0, hj0, hse, Or.inl ⟨hse, hS_eq⟩⟩)
                · exact Or.inr (Or.inr ⟨hpos, hse, Or.inr (Or.inr ⟨C.dupLen lid_ext.id - 1, by omega, hse, by dsimp only [ExpEdge.src]; rw [Nat.sub_self]; exact hS_eq⟩)⟩)
            refine ⟨hiff, fun hs hd z => ?_⟩
            have h0 := hd.resolve_right hdst_nray
            dsimp only [liftD]; rw [dif_neg hsrc_v0, dif_pos h0]
            dsimp only [ExpEdge.fwd]
            have hwf_bwd0 : ∀ (W : HomeoFam) (hW : W = iterCompFam X_fam.inv k)
                (ht : t = ((iterCompFam X_fam.inv k).atR r0).bwd v0.t)
                (h2 : (W.atR r0).fwd t = v0.t) (g : Germ r0 v0.t),
                germHomeo W (ht.symm ▸ germHomeo (iterCompFam X_fam.inv k).inv g : Germ r0 t) =
                (h2.symm ▸ g : Germ r0 ((W.atR r0).fwd t)) := by
              intro W hW ht; subst hW; subst ht; intro h2 g
              have hfb := germHomeo_fwd_bwd (iterCompFam X_fam.inv k) g
              have hsym : ∀ {a b : PReal} (h : a = b) (x : Germ r0 a) (y : Germ r0 b), (h ▸ x) = y → x = (h.symm ▸ y) := by
                intro a b h; subst h; intro _ _ he; exact he
              exact hsym h2 _ g hfb
            have h1 := hwf_bwd0 ew0.weight hw0 (hs.resolve_left hsrc_v0).1 (congrArg ExpV.t h0) z
            have hsym : ∀ {u1 u2 : ExpV} (hu : u1 = u2) (g : Germ r0 u2.t),
                ((congrArg ExpV.t hu).symm ▸ g : Germ r0 u1.t) = (hu.symm ▸ g : Germ r0 u1.t) := by
              intro u1 u2 hu; subst hu; intro _; rfl
            exact h1.trans (hsym h0 z)
          · have hne_ew : ∀ t S hS hew', e ≠ .wire ew0 hew' t S hS := fun t S hS hew' h => hew_case ⟨t, S, hS, hew', h⟩
            have hn_v0 : e.src ≠ v0 ∧ e.dst ≠ v0 := by
              cases e with
              | lamInt nd hnd htag _ t _ _ =>
                refine ⟨fun h => ?_, fun h => ?_⟩
                · have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep
                  rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
                  have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at htag; cases htag
                · have ht1 : PReal.one.add t = v0.t := congrArg ExpV.t h
                  have hlt := PReal.lt_add_right PReal.one t; rw [ht1] at hlt
                  exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
              | appInt _ _ _ _ t _ _ hgt =>
                exact ⟨fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1),
                       fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)⟩
              | fanPass nd hnd hfan _ t _ _ hgt =>
                have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
                rw [hDupPt nd hnd hdt] at hgt
                exact ⟨fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1),
                       fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)⟩
              | fanPush nd hnd hfan slot _ _ _ _ =>
                have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
                refine ⟨fun h => ?_, fun h => ?_⟩
                · have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep
                  cases slot <;> (simp at hep; rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep) <;>
                  (have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt))
                · have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.dst] at hep
                  rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
                  have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt
              | wire ew1 hew1 t S hS =>
                refine ⟨fun h => hv0_no_src ew1 hew1 (congrArg ExpV.ep h), fun h => ?_⟩
                have heq := C.hDstUniq ew1 hew1 ew0 hew0 ((congrArg ExpV.ep h).trans hew0_dst.symm)
                subst heq; exact hne_ew t S hS hew1 rfl
            have hsr := hSpineRay_edge (Su := S_ext) hlid_ext hlid_tag hew0 hu_le hsrc_ext e hne_ew
            refine ⟨⟨fun hs => Or.inr (hsr.1.mp (hs.resolve_left hn_v0.1)), fun hd => Or.inr (hsr.1.mpr (hd.resolve_left hn_v0.2))⟩,
                    fun hs hd z => ?_⟩
            dsimp only [liftD]; rw [dif_neg hn_v0.1, dif_neg hn_v0.2]
            exact hsr.2 (hs.resolve_left hn_v0.1) (hd.resolve_left hn_v0.2) (germHomeo (iterCompFam X_fam.inv k).inv z)
        have hPD_walk : ∀ {u v : G.V} (p : TWalk G u v) (hu : PD u),
            ∃ hv : PD v, ∀ z : Germ r0 v0.t, p.transport (liftD u hu z) = liftD v hv z :=
          fun p hu => tgraph_closed_lift_invariant (G := G) PD liftD (fun e => (hPD_edge e).1) (fun e => (hPD_edge e).2) p hu
        refine ⟨?_, ?_⟩
        · intro v hfv ⟨p⟩
          obtain ⟨hv, _⟩ := hPD_walk p (Or.inl rfl)
          rcases hv with rfl | hR; · rfl
          exact False.elim (hSpineNotFree hlid_ext hlid_tag hR hfv)
        · intro v ⟨q⟩ p x
          obtain ⟨hv, _⟩ := hPD_walk q (Or.inl rfl)
          obtain ⟨_, htr⟩ := hPD_walk p hv
          by_cases h0 : v = v0
          · subst h0
            have hl0 : liftD v hv x = x := by dsimp only [liftD]; rw [dif_pos rfl]
            have h := htr x; rwa [hl0] at h
          · have hR := hv.resolve_left h0
            have htR : v.t = ((iterCompFam X_fam.inv k).atR r0).bwd v0.t := hR.1
            let z : Germ r0 v0.t := (((iterCompFam X_fam.inv k).atR r0).fwd_bwd v0.t ▸
              germHomeo (iterCompFam X_fam.inv k) (htR ▸ x) : Germ r0 v0.t)
            have hl : liftD v hv z = x := by
              dsimp only [liftD]; rw [dif_neg h0]
              have hinv_fwd : ∀ (g : Germ r0 (((iterCompFam X_fam.inv k).atR r0).bwd v0.t)),
                  germHomeo (iterCompFam X_fam.inv k).inv
                    (((iterCompFam X_fam.inv k).atR r0).fwd_bwd v0.t ▸
                      germHomeo (iterCompFam X_fam.inv k) g : Germ r0 v0.t) = g := by
                intro g
                have hcast : ∀ {a b : PReal} (hab : a = b) (w : Germ r0 a),
                    germHomeo (iterCompFam X_fam.inv k).inv (hab ▸ w : Germ r0 b) =
                    (congrArg ((iterCompFam X_fam.inv k).inv.atR r0).fwd hab ▸ germHomeo (iterCompFam X_fam.inv k).inv w :
                      Germ r0 (((iterCompFam X_fam.inv k).inv.atR r0).fwd b)) := by
                  intro a b hab; subst hab; intro _; rfl
                rw [hcast (((iterCompFam X_fam.inv k).atR r0).fwd_bwd v0.t)]
                exact germHomeo_bwd_fwd (iterCompFam X_fam.inv k) g
              have hinv : ∀ {a b : PReal} (hab : a = b) (g : Germ r0 a), (hab.symm ▸ (hab ▸ g : Germ r0 b) : Germ r0 a) = g := by
                intro a b hab; subst hab; intro _; rfl
              dsimp only [z]; rw [hinv_fwd (htR ▸ x)]
              exact hinv htR x
            have h := htr z; rwa [hl] at h
    · -- No incoming wire into `v0.ep`: `v0` is completely isolated (`P v := v = v0`)!
      let P0 (v : ExpV) : Prop := v = v0
      have hP0_closed : ∀ e : ExpEdge net r0, P0 e.src ↔ P0 e.dst := by
        intro e
        have hn : e.src ≠ v0 ∧ e.dst ≠ v0 := by
          cases e with
          | lamInt nd hnd htag _ t _ _ =>
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep
              rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
              have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at htag; cases htag
            · have ht1 : PReal.one.add t = v0.t := congrArg ExpV.t h
              have hlt := PReal.lt_add_right PReal.one t; rw [ht1] at hlt
              exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
          | appInt _ _ _ _ t _ _ hgt =>
            exact ⟨fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1),
                   fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)⟩
          | fanPass nd hnd hfan _ t _ _ hgt =>
            have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
            rw [hDupPt nd hnd hdt] at hgt
            exact ⟨fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1),
                   fun h => by have ht1 : t = v0.t := congrArg ExpV.t h; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)⟩
          | fanPush nd hnd hfan slot _ _ _ _ =>
            have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.src] at hep
              cases slot <;> (simp at hep; rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep) <;>
              (have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt))
            · have hep := congrArg ExpV.ep h; dsimp only [ExpEdge.dst] at hep
              rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
              have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt
          | wire ew hew _ _ _ =>
            exact ⟨fun h => hv0_no_src ew hew (congrArg ExpV.ep h), fun h => hex0 ⟨ew, hew, congrArg ExpV.ep h⟩⟩
        exact ⟨fun h => False.elim (hn.1 h), fun h => False.elim (hn.2 h)⟩
      let lift0 (v : ExpV) (hv : P0 v) (z : Germ r0 v0.t) : Germ r0 v.t := hv.symm ▸ z
      have hP0_comm : ∀ (e : ExpEdge net r0) (hs : P0 e.src) (hd : P0 e.dst) (z : Germ r0 v0.t),
          e.fwd (lift0 e.src hs z) = lift0 e.dst hd z := fun e hs => False.elim (by
        cases e with
        | lamInt nd hnd htag _ _ _ _ =>
          have hep := congrArg ExpV.ep hs; dsimp only [ExpEdge.src] at hep
          rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep)
          have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at htag; cases htag
        | appInt _ _ _ _ t _ _ hgt =>
          have ht1 : t = v0.t := congrArg ExpV.t hs; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
        | fanPass nd hnd hfan _ t _ _ hgt =>
          have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
          rw [hDupPt nd hnd hdt] at hgt
          have ht1 : t = v0.t := congrArg ExpV.t hs; have hlt := hgt; rw [ht1] at hlt; exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hlt ht0_le1)
        | fanPush nd hnd hfan slot _ _ _ _ =>
          have hdt : nd.tag = .negTag .dupNeg := hfan.resolve_left (hNoDupPos nd hnd)
          have hep := congrArg ExpV.ep hs; dsimp only [ExpEdge.src] at hep
          cases slot <;> (simp at hep; rcases hnd0_ep with ⟨hnt, h1 | h1⟩ | ⟨hnt, h1⟩ <;> (rw [h1] at hep; try simp at hep) <;>
          (have := C.hwf.nodup nd hnd nd0 hnd0 hep; rw [this, hnt] at hdt; cases hdt))
        | wire ew hew _ _ _ => exact hv0_no_src ew hew (congrArg ExpV.ep hs))
      have hP0_walk : ∀ {u v : G.V} (p : TWalk G u v) (hu : P0 u),
          ∃ hv : P0 v, ∀ z : Germ r0 v0.t, p.transport (lift0 u hu z) = lift0 v hv z :=
        fun p hu => tgraph_closed_lift_invariant (G := G) P0 lift0 hP0_closed hP0_comm p hu
      refine ⟨fun v _ ⟨p⟩ => (hP0_walk p rfl).1, fun v ⟨q⟩ p x => ?_⟩
      obtain ⟨hv, _⟩ := hP0_walk q rfl
      obtain ⟨_, htr⟩ := hP0_walk p hv
      have hinv : ∀ {a b : ExpV} (hab : a = b) (g : Germ r0 a.t), (hab.symm ▸ (hab ▸ g : Germ r0 b.t) : Germ r0 a.t) = g := by
        intro a b hab; subst hab; intro _; rfl
      have hlv : lift0 v hv (hv ▸ x) = x := hinv hv x
      have h := htr (hv ▸ x); rwa [hlv] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv hconn; exact (hFreeComp u hu).1 v hv hconn |> Eq.symm
  · intro u v m hu hm hconn; exact (hMarkComp v m hm).1 u (TConn.symm hconn) hu
  · intro v hc p x
    rcases hc with ⟨u, hu, hconn⟩ | ⟨u, m, hm, hconn⟩
    · exact (hFreeComp u hu).2 v hconn p x
    · exact (hMarkComp u m hm).2.2 v hconn p x
  · intro u v mu mv hmu hmv p; exact (hMarkComp u mu hmu).2.1 v mv hmv p

-- Constructive proof that `translateFam X_fam ct` satisfies `InitNetCert`!

def algNodeToFam {X_fam : HomeoFam} (nd : AlgNode (famShiftAlg X_fam)) : FamNode :=
  ⟨nd.id, nd.tag, nd.fanId, nd.fanPt, nd.reflKey⟩

def algWireToFam {X_fam : HomeoFam} (w : AlgWire (famShiftAlg X_fam)) : FamWire :=
  ⟨w.src, w.dst, w.weight⟩

theorem algNetToFamNet_nodes {X_fam : HomeoFam} (net : AlgNet (famShiftAlg X_fam)) :
    (algNetToFamNet net).nodes = net.nodes.map algNodeToFam := rfl

theorem algNetToFamNet_wires {X_fam : HomeoFam} (net : AlgNet (famShiftAlg X_fam)) :
    (algNetToFamNet net).wires = net.wires.map algWireToFam := rfl

structure CompileMeta where
  ndDepth   : Nat → Nat
  lamHi     : Nat → Nat
  dupBinder : Nat → Nat
  dupIdx    : Nat → Nat
  dupParent : Nat → PortEndpoint
  dupLen    : Nat → Nat
  dupAt     : Nat → Nat → Nat

/-- Helper: `List.Pairwise` preservation under `List.filterMap` for injective projections. -/
theorem pairwise_filterMap_of_pairwise {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → Option β} {l : List α}
    (hp : l.Pairwise R)
    (hRS : ∀ a1 a2 b1 b2, R a1 a2 → f a1 = some b1 → f a2 = some b2 → S b1 b2) :
    (l.filterMap f).Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases hp with
    | cons ha htl =>
      simp only [List.filterMap]
      cases hf : f a with
      | none => exact ih htl
      | some b =>
        refine List.Pairwise.cons ?_ (ih htl)
        intro b' hb'
        obtain ⟨a', ha'tl, hfa'⟩ := List.mem_filterMap.mp hb'
        exact hRS a a' b b' (ha a' ha'tl) hf hfa'

theorem pairwise_append_of_disjoint {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.Pairwise R) (h2 : l2.Pairwise R)
    (h12 : ∀ a ∈ l1, ∀ b ∈ l2, R a b) :
    (l1 ++ l2).Pairwise R := by
  induction l1 with
  | nil => exact h2
  | cons a tl ih =>
    cases h1 with
    | cons ha htl =>
      refine List.Pairwise.cons ?_ (ih htl (fun x hx b hb => h12 x (List.Mem.tail a hx) b hb))
      intro b hb
      rcases List.mem_append.mp hb with hbtl | hbl2
      · exact ha b hbtl
      · exact h12 a (List.Mem.head tl) b hbl2

/-- Exact structural specification of `wireVarUsesAlg` for non-empty `uses`! -/
theorem wireVarUsesAlg_nonempty_spec (X_fam : HomeoFam) (lid base : Nat) (hlid_lt : lid < base) :
    ∀ (uses : List (PortEndpoint × Nat)) (idx : Nat) (st : AlgCompileState (famShiftAlg X_fam)),
      uses ≠ [] →
      st.nextId = base + idx →
      uses.Pairwise (fun a b => a.1 ≠ b.1) →
      (∀ u ∈ uses, ∀ nid, base + idx ≤ nid → u.1 ≠ .node nid .p0) →
      let m := uses.length - 1
      let srcEp := if idx = 0 then PortEndpoint.node lid .p1 else PortEndpoint.node (base + idx - 1) .p2
      let st' := wireVarUsesAlg (A := famShiftAlg X_fam) srcEp uses st
      st'.nextId = base + idx + m ∧
      ∃ (ns : List FamNode) (ws : List FamWire),
        st'.nodes.map algNodeToFam = ns ++ st.nodes.map algNodeToFam ∧
        st'.wires.map algWireToFam = ws ++ st.wires.map algWireToFam ∧
        (∀ nd ∈ ns, base + idx ≤ nd.id ∧ nd.id < base + idx + m ∧
          nd.tag = .negTag .dupNeg ∧ nd.fanPt = CurvePt.const PReal.one) ∧
        (∀ u ∈ ns, ∀ v ∈ ns, u.id = v.id → u = v) ∧
        (∀ j, idx ≤ j → j < idx + m → ∃ nd ∈ ns, nd.id = base + j ∧ nd.tag = .negTag .dupNeg) ∧
        (∀ e ∈ ws,
          (∃ j, idx ≤ j ∧ j < idx + m ∧
            e.src = (if j = 0 then .node lid .p1 else .node (base + j - 1) .p2) ∧
            e.dst = .node (base + j) .p0 ∧ e.weight = HomeoFam.idFam) ∨
          (∃ j, idx ≤ j ∧ j < idx + m ∧ ∃ u ∈ uses,
            e.src = .node (base + j) .p1 ∧ e.dst = u.1 ∧ e.weight = iterCompFam X_fam.inv u.2) ∨
          (∃ u ∈ uses,
            e.src = (if idx + m = 0 then .node lid .p1 else .node (base + idx + m - 1) .p2) ∧
            e.dst = u.1 ∧ e.weight = iterCompFam X_fam.inv u.2)) ∧
        (∀ j, idx ≤ j → j < idx + m →
          ∃ e ∈ ws, e.src = (if j = 0 then .node lid .p1 else .node (base + j - 1) .p2) ∧
            e.dst = .node (base + j) .p0) ∧
        (∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.src = e2.src → e1 = e2) ∧
        (∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.dst = e2.dst → e1 = e2) := by
  intro uses
  induction uses with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons u1 rest ih =>
    intro idx st _ hnid hpw hfresh
    cases rest with
    | nil =>
      -- Base case: single use `[u1]`, `m = 0`, 0 new nodes, 1 leaf wire!
      refine ⟨by simp [wireVarUsesAlg, AlgCompileState.addWire, hnid], [], [⟨if idx = 0 then .node lid .p1 else .node (base + idx - 1) .p2, u1.1, iterCompFam X_fam.inv u1.2⟩], rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro j hj1 hj2; simp at hj2; omega
      · intro e he
        rcases List.mem_singleton.mp he with rfl
        exact Or.inr (Or.inr ⟨u1, List.Mem.head [], by simp, rfl, rfl⟩)
      · intro j hj1 hj2; simp at hj2; omega
      · intro e1 h1 e2 h2 _; rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
      · intro e1 h1 e2 h2 _; rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
    | cons u2 tl =>
      -- Recursive case: `u1 :: u2 :: tl`, allocates `dupId = base + idx`, adds 2 wires, recurses on `u2 :: tl` at `idx + 1`!
      cases hpw with
      | cons hu1_ne hpw_rest =>
        have hst3_nid : (let fid := st.nextFanId;
            let st1 := (st.addNode (.negTag .dupNeg) fid [fid]).1;
            let st2 := st1.addWire (if idx = 0 then .node lid .p1 else .node (base + idx - 1) .p2) (.node st.nextId .p0) HomeoFam.idFam;
            st2.addWire (.node st.nextId .p1) u1.1 (iterCompFam X_fam.inv u1.2)).nextId = base + (idx + 1) := by
          simp only [AlgCompileState.addNode, AlgCompileState.addWire]; omega
        have hfresh_rest : ∀ u ∈ u2 :: tl, ∀ nid, base + (idx + 1) ≤ nid → u.1 ≠ .node nid .p0 :=
          fun u hu nid hle => hfresh u (List.Mem.tail u1 hu) nid (by omega)
        have hrec := ih (idx + 1)
          (let fid := st.nextFanId;
           let (st1, dupId) := st.addNode (.negTag .dupNeg) fid [fid];
           let st2 := st1.addWire (if idx = 0 then .node lid .p1 else .node (base + idx - 1) .p2) (.node dupId .p0) HomeoFam.idFam;
           st2.addWire (.node dupId .p1) u1.1 (iterCompFam X_fam.inv u1.2))
          (by intro h; cases h) hst3_nid hpw_rest hfresh_rest
        dsimp only at hrec
        have hsrc_next : (if idx + 1 = 0 then PortEndpoint.node lid .p1 else PortEndpoint.node (base + (idx + 1) - 1) .p2) =
            PortEndpoint.node (base + idx) .p2 := by
          rw [if_neg (by omega)]; congr 1
        rw [hsrc_next] at hrec
        obtain ⟨hnid', nsR, wsR, hnsR_eq, hwsR_eq, hnsR_bnd, hnsR_nodup, hnsR_ex, hwsR_cls, hwsR_sp, hwsR_su, hwsR_du⟩ := hrec
        let dupId := base + idx
        let dNode : FamNode := ⟨dupId, .negTag .dupNeg, st.nextFanId, CurvePt.const PReal.one, [st.nextFanId]⟩
        let wSp : FamWire := ⟨if idx = 0 then .node lid .p1 else .node (base + idx - 1) .p2, .node dupId .p0, HomeoFam.idFam⟩
        let wLf : FamWire := ⟨.node dupId .p1, u1.1, iterCompFam X_fam.inv u1.2⟩
        have hm_eq : (u1 :: u2 :: tl).length - 1 = ((u2 :: tl).length - 1) + 1 := by simp
        have hidxm_eq : idx + ((u1 :: u2 :: tl).length - 1) = (idx + 1) + ((u2 :: tl).length - 1) := by omega
        have hnid_fin : base + idx + ((u1 :: u2 :: tl).length - 1) = base + (idx + 1) + ((u2 :: tl).length - 1) := by omega
        have hstep_def : wireVarUsesAlg (A := famShiftAlg X_fam)
            (if idx = 0 then .node lid .p1 else .node (base + idx - 1) .p2) (u1 :: u2 :: tl) st =
            wireVarUsesAlg (A := famShiftAlg X_fam) (.node dupId .p2) (u2 :: tl)
              (let fid := st.nextFanId;
               let (st1, d) := st.addNode (.negTag .dupNeg) fid [fid];
               let st2 := st1.addWire (if idx = 0 then .node lid .p1 else .node (base + idx - 1) .p2) (.node d .p0) HomeoFam.idFam;
               st2.addWire (.node d .p1) u1.1 (iterCompFam X_fam.inv u1.2)) := by
          clear hnid' hnsR_eq hwsR_eq hnsR_bnd hnsR_nodup hnsR_ex hwsR_cls hwsR_sp hwsR_su hwsR_du hst3_nid hu1_ne hfresh dNode wSp wLf hm_eq hidxm_eq hnid_fin
          cases u1
          conv => lhs; unfold wireVarUsesAlg
          exact congrArg (fun x => wireVarUsesAlg (A := famShiftAlg X_fam) (.node x .p2) (u2 :: tl) _) hnid
        refine ⟨by rw [hstep_def, hnid', hnid_fin], nsR ++ [dNode], wsR ++ [wLf, wSp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hstep_def, hnsR_eq]; simp [AlgCompileState.addNode, AlgCompileState.addWire, algNodeToFam, dNode, dupId, hnid, famShiftAlg, List.append_assoc]
        · rw [hstep_def, hwsR_eq]; simp [AlgCompileState.addNode, AlgCompileState.addWire, algWireToFam, wLf, wSp, dupId, hnid, famShiftAlg, List.append_assoc]
        · intro nd hnd
          rcases List.mem_append.mp hnd with hR | h1
          · obtain ⟨h1, h2, h3, h4⟩ := hnsR_bnd nd hR; exact ⟨by omega, by omega, h3, h4⟩
          · rcases List.mem_singleton.mp h1 with rfl; exact ⟨Nat.le_refl _, by dsimp only [dNode, dupId]; omega, rfl, rfl⟩
        · intro a ha b hb hab
          rcases List.mem_append.mp ha with haR | ha1 <;> rcases List.mem_append.mp hb with hbR | hb1
          · exact hnsR_nodup a haR b hbR hab
          · rcases List.mem_singleton.mp hb1 with rfl
            have := (hnsR_bnd a haR).1; dsimp only [dNode, dupId] at hab; omega
          · rcases List.mem_singleton.mp ha1 with rfl
            have := (hnsR_bnd b hbR).1; dsimp only [dNode, dupId] at hab; omega
          · rw [List.mem_singleton.mp ha1, List.mem_singleton.mp hb1]
        · intro j hj1 hj2
          by_cases hj : j = idx
          · subst hj; exact ⟨dNode, List.mem_append.mpr (Or.inr (List.Mem.head [])), rfl, rfl⟩
          · obtain ⟨nd, hnd, hnid_j, htag_j⟩ := hnsR_ex j (by omega) (by omega)
            exact ⟨nd, List.mem_append.mpr (Or.inl hnd), hnid_j, htag_j⟩
        · intro e he
          rcases List.mem_append.mp he with heR | he2
          · rcases hwsR_cls e heR with
              ⟨j, hj1, hj2, hs, hd, hw⟩ | ⟨j, hj1, hj2, u, hu, hs, hd, hw⟩ | ⟨u, hu, hs, hd, hw⟩
            · exact Or.inl ⟨j, by omega, by omega, hs, hd, hw⟩
            · exact Or.inr (Or.inl ⟨j, by omega, by omega, u, List.Mem.tail u1 hu, hs, hd, hw⟩)
            · refine Or.inr (Or.inr ⟨u, List.Mem.tail u1 hu, ?_, hd, hw⟩)
              rw [if_neg (by omega)] at hs ⊢; rw [hs]; congr 1; omega
          · rcases List.mem_cons.mp he2 with rfl | he1
            · exact Or.inr (Or.inl ⟨idx, Nat.le_refl _, by omega, u1, List.Mem.head _, rfl, rfl, rfl⟩)
            · rcases List.mem_singleton.mp he1 with rfl
              exact Or.inl ⟨idx, Nat.le_refl _, by omega, rfl, rfl, rfl⟩
        · intro j hj1 hj2
          by_cases hj : j = idx
          · subst hj; exact ⟨wSp, List.mem_append.mpr (Or.inr (List.Mem.tail wLf (List.Mem.head []))), rfl, rfl⟩
          · obtain ⟨e, he, hs, hd⟩ := hwsR_sp j (by omega) (by omega)
            exact ⟨e, List.mem_append.mpr (Or.inl he), hs, hd⟩
        · -- `hSrcUniq` on `wsR ++ [wLf, wSp]`!
          have hR_src_ne_wSp : ∀ e ∈ wsR, e.src ≠ wSp.src := by
            intro e he hseq
            rcases hwsR_cls e he with ⟨j, hj1, _, hs, _, _⟩ | ⟨j, hj1, _, _, _, hs, _, _⟩ | ⟨_, _, hs, _, _⟩
            · rw [hs] at hseq; dsimp only [wSp] at hseq
              rw [if_neg (by omega)] at hseq
              by_cases h0 : idx = 0
              · rw [if_pos h0] at hseq; simp at hseq
              · rw [if_neg h0] at hseq; injection hseq with hi; omega
            · rw [hs] at hseq; dsimp only [wSp] at hseq
              by_cases h0 : idx = 0
              · rw [if_pos h0] at hseq; injection hseq with hi; omega
              · rw [if_neg h0] at hseq; simp at hseq
            · rw [hs] at hseq; dsimp only [wSp] at hseq
              rw [if_neg (by omega)] at hseq
              by_cases h0 : idx = 0
              · rw [if_pos h0] at hseq; simp at hseq
              · rw [if_neg h0] at hseq; injection hseq with hi; omega
          have hR_src_ne_wLf : ∀ e ∈ wsR, e.src ≠ wLf.src := by
            intro e he hseq
            rcases hwsR_cls e he with ⟨j, hj1, _, hs, _, _⟩ | ⟨j, hj1, _, _, _, hs, _, _⟩ | ⟨_, _, hs, _, _⟩
            · rw [hs, if_neg (by omega)] at hseq; dsimp only [wLf] at hseq; simp at hseq
            · rw [hs] at hseq; dsimp only [wLf, dupId] at hseq; injection hseq with hi; omega
            · rw [hs, if_neg (by omega)] at hseq; dsimp only [wLf] at hseq; simp at hseq
          have hwLf_ne_wSp : wLf.src ≠ wSp.src := by
            intro hseq; dsimp only [wLf, wSp, dupId] at hseq
            by_cases h0 : idx = 0
            · rw [if_pos h0] at hseq; injection hseq with hi; omega
            · rw [if_neg h0] at hseq; simp at hseq
          intro e1 h1 e2 h2 hseq
          rcases List.mem_append.mp h1 with h1R | h1L <;> rcases List.mem_append.mp h2 with h2R | h2L
          · exact hwsR_su e1 h1R e2 h2R hseq
          · rcases List.mem_cons.mp h2L with rfl | h2S
            · exact False.elim (hR_src_ne_wLf e1 h1R hseq)
            · rcases List.mem_singleton.mp h2S with rfl; exact False.elim (hR_src_ne_wSp e1 h1R hseq)
          · rcases List.mem_cons.mp h1L with rfl | h1S
            · exact False.elim (hR_src_ne_wLf e2 h2R hseq.symm)
            · rcases List.mem_singleton.mp h1S with rfl; exact False.elim (hR_src_ne_wSp e2 h2R hseq.symm)
          · rcases List.mem_cons.mp h1L with rfl | h1S <;> rcases List.mem_cons.mp h2L with rfl | h2S
            · rfl
            · rcases List.mem_singleton.mp h2S with rfl; exact False.elim (hwLf_ne_wSp hseq)
            · rcases List.mem_singleton.mp h1S with rfl; exact False.elim (hwLf_ne_wSp hseq.symm)
            · rw [List.mem_singleton.mp h1S, List.mem_singleton.mp h2S]
        · -- `hDstUniq` on `wsR ++ [wLf, wSp]`!
          have hR_dst_ne_wSp : ∀ e ∈ wsR, e.dst ≠ wSp.dst := by
            intro e he hdeq
            rcases hwsR_cls e he with ⟨j, hj1, _, _, hd, _⟩ | ⟨_, _, _, u, hu, _, hd, _⟩ | ⟨u, hu, _, hd, _⟩
            · rw [hd] at hdeq; dsimp only [wSp, dupId] at hdeq; injection hdeq with hi; omega
            · rw [hd] at hdeq; exact hfresh u (List.Mem.tail u1 hu) dupId (Nat.le_refl _) hdeq
            · rw [hd] at hdeq; exact hfresh u (List.Mem.tail u1 hu) dupId (Nat.le_refl _) hdeq
          have hR_dst_ne_wLf : ∀ e ∈ wsR, e.dst ≠ wLf.dst := by
            intro e he hdeq
            rcases hwsR_cls e he with ⟨j, hj1, _, _, hd, _⟩ | ⟨_, _, _, u, hu, _, hd, _⟩ | ⟨u, hu, _, hd, _⟩
            · rw [hd] at hdeq; exact hfresh u1 (List.Mem.head _) (base + j) (by omega) hdeq.symm
            · rw [hd] at hdeq; exact (hu1_ne u hu) hdeq.symm
            · rw [hd] at hdeq; exact (hu1_ne u hu) hdeq.symm
          have hwLf_ne_wSp : wLf.dst ≠ wSp.dst := fun hdeq =>
            hfresh u1 (List.Mem.head _) dupId (Nat.le_refl _) hdeq
          intro e1 h1 e2 h2 hdeq
          rcases List.mem_append.mp h1 with h1R | h1L <;> rcases List.mem_append.mp h2 with h2R | h2L
          · exact hwsR_du e1 h1R e2 h2R hdeq
          · rcases List.mem_cons.mp h2L with rfl | h2S
            · exact False.elim (hR_dst_ne_wLf e1 h1R hdeq)
            · rcases List.mem_singleton.mp h2S with rfl; exact False.elim (hR_dst_ne_wSp e1 h1R hdeq)
          · rcases List.mem_cons.mp h1L with rfl | h1S
            · exact False.elim (hR_dst_ne_wLf e2 h2R hdeq.symm)
            · rcases List.mem_singleton.mp h1S with rfl; exact False.elim (hR_dst_ne_wSp e2 h2R hdeq.symm)
          · rcases List.mem_cons.mp h1L with rfl | h1S <;> rcases List.mem_cons.mp h2L with rfl | h2S
            · rfl
            · rcases List.mem_singleton.mp h2S with rfl; exact False.elim (hwLf_ne_wSp hdeq)
            · rcases List.mem_singleton.mp h1S with rfl; exact False.elim (hwLf_ne_wSp hdeq.symm)
            · rw [List.mem_singleton.mp h1S, List.mem_singleton.mp h2S]

/-- Composable structural certificate for a single `compileAlgRec` subterm on DFS interval `[lo, hi)`. -/
structure SubCert (X_fam : HomeoFam) (d lo hi : Nat)
    (ns : List FamNode) (ws : List FamWire)
    (plug : AlgPlug (famShiftAlg X_fam)) (env : List (Nat × PortEndpoint × Nat))
    (M : CompileMeta) : Prop where
  hlo_le : lo ≤ hi
  hRange : ∀ nd ∈ ns, lo ≤ nd.id ∧ nd.id < hi
  hNodup : ∀ u ∈ ns, ∀ v ∈ ns, u.id = v.id → u = v
  hTagOnly : ∀ nd ∈ ns,
    nd.tag = .posTag .lam ∨ nd.tag = .negTag .app ∨
    (nd.tag = .negTag .dupNeg ∧ nd.fanPt = CurvePt.const PReal.one) ∨
    nd.tag = .negTag .eraNeg
  hDepthGe : ∀ nd ∈ ns, d ≤ M.ndDepth nd.id
  hDupSpec : ∀ nd ∈ ns, nd.tag = .negTag .dupNeg →
    let lid := M.dupBinder nd.id; let j := M.dupIdx nd.id
    ∃ bnd ∈ ns, bnd.id = lid ∧ bnd.tag = .posTag .lam ∧
      j < M.dupLen lid ∧ M.dupAt lid j = nd.id ∧
      M.ndDepth nd.id = M.ndDepth lid + 1 ∧
      M.dupParent nd.id = (if j = 0 then .node lid .p1 else .node (M.dupAt lid (j - 1)) .p2) ∧
      (∀ l0 ∈ ns, l0.tag = .posTag .lam →
        ((l0.id ≤ nd.id ∧ nd.id < M.lamHi l0.id) ↔ (l0.id ≤ lid ∧ lid < M.lamHi l0.id)))
  hDupAt_spec : ∀ bnd ∈ ns, bnd.tag = .posTag .lam → ∀ j < M.dupLen bnd.id,
    ∃ dnd ∈ ns, dnd.id = M.dupAt bnd.id j ∧ dnd.tag = .negTag .dupNeg ∧
      M.dupBinder dnd.id = bnd.id ∧ M.dupIdx dnd.id = j
  hSrcUniq : ∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.src = e2.src → e1 = e2
  hDstUniq : ∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.dst = e2.dst → e1 = e2
  hWireInRange : ∀ e ∈ ws, (∃ nid sl, e.src = .node nid sl ∧ lo ≤ nid ∧ nid < hi) ∧
                            (∃ nid sl, e.dst = .node nid sl ∧ lo ≤ nid ∧ nid < hi)
  hWires : ∀ e ∈ ws,
    (∃ d ∈ ns, d.tag = .negTag .dupNeg ∧
      e.src = M.dupParent d.id ∧ e.dst = .node d.id .p0 ∧ e.weight = HomeoFam.idFam) ∨
    (∃ lid ∈ ns, ∃ er ∈ ns, lid.tag = .posTag .lam ∧ er.tag = .negTag .eraNeg ∧
      e.src = .node lid.id .p1 ∧ e.dst = .node er.id .p0 ∧ e.weight = HomeoFam.idFam) ∨
    (∃ s ∈ ns, (s.tag = .posTag .lam ∧ e.src = .node s.id .p0 ∨ s.tag = .negTag .app ∧ e.src = .node s.id .p2) ∧
      e.weight = HomeoFam.idFam ∧
      (∃ t ∈ ns,
        (t.tag = .negTag .app ∧ (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1) ∧ M.ndDepth s.id = M.ndDepth t.id) ∨
        (t.tag = .posTag .lam ∧ e.dst = .node t.id .p2 ∧ M.ndDepth s.id = M.ndDepth t.id + 1))) ∨
    (∃ lid ∈ ns, ∃ t ∈ ns,
      lid.tag = .posTag .lam ∧
      ((M.dupLen lid.id = 0 ∧ e.src = .node lid.id .p1) ∨
       (∃ j < M.dupLen lid.id, e.src = .node (M.dupAt lid.id j) .p1) ∨
       (0 < M.dupLen lid.id ∧ e.src = .node (M.dupAt lid.id (M.dupLen lid.id - 1)) .p2)) ∧
      ((t.tag = .negTag .app ∧ (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1) ∧
        M.ndDepth lid.id + 1 ≤ M.ndDepth t.id ∧
        e.weight = iterCompFam X_fam.inv (M.ndDepth t.id - (M.ndDepth lid.id + 1))) ∨
       (t.tag = .posTag .lam ∧ e.dst = .node t.id .p2 ∧
        M.ndDepth lid.id + 1 ≤ M.ndDepth t.id + 1 ∧
        e.weight = iterCompFam X_fam.inv ((M.ndDepth t.id + 1) - (M.ndDepth lid.id + 1)))) ∧
      (lid.id ≤ t.id ∧ t.id < M.lamHi lid.id) ∧
      (∀ l0 ∈ ns, l0.tag = .posTag .lam →
        (l0.id ≤ lid.id ∧ lid.id < M.lamHi l0.id → l0.id ≤ t.id ∧ t.id < M.lamHi l0.id) ∧
        (l0.id ≤ t.id ∧ t.id < M.lamHi l0.id → ¬ (l0.id ≤ lid.id ∧ lid.id < M.lamHi l0.id) → M.ndDepth lid.id < M.ndDepth l0.id)))
  hLamBodyDepth : ∀ l0 ∈ ns, l0.tag = .posTag .lam →
    l0.id < M.lamHi l0.id ∧ M.lamHi l0.id ≤ hi ∧
    ∀ x ∈ ns, l0.id < x.id → x.id < M.lamHi l0.id → M.ndDepth l0.id + 1 ≤ M.ndDepth x.id
  hPlugNest : ∀ e ∈ ws, ∀ s ∈ ns, ∀ t ∈ ns,
    (s.tag = .posTag .lam ∧ e.src = .node s.id .p0 ∨ s.tag = .negTag .app ∧ e.src = .node s.id .p2) →
    (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1 ∨ e.dst = .node t.id .p2) →
    ∀ l0 ∈ ns, l0.tag = .posTag .lam →
      s.id ≠ l0.id → ((l0.id ≤ s.id ∧ s.id < M.lamHi l0.id) ↔ (l0.id ≤ t.id ∧ t.id < M.lamHi l0.id))
  hLamPlugOut : ∀ e ∈ ws, ∀ l0 ∈ ns, ∀ t ∈ ns,
    l0.tag = .posTag .lam → e.src = .node l0.id .p0 →
    (e.dst = .node t.id .p0 ∨ e.dst = .node t.id .p1 ∨ e.dst = .node t.id .p2) →
    ¬ (l0.id ≤ t.id ∧ t.id < M.lamHi l0.id)
  hDupInLam : ∀ d ∈ ns, d.tag = .negTag .dupNeg →
    M.dupBinder d.id < d.id ∧ d.id < M.lamHi (M.dupBinder d.id)
  hSpineWireEx : ∀ d ∈ ns, d.tag = .negTag .dupNeg →
    ∃ e ∈ ws, e.src = M.dupParent d.id ∧ e.dst = .node d.id .p0
  hEraSpec : ∀ l1 ∈ ns, ∀ er ∈ ns, ∀ e ∈ ws,
    l1.tag = .posTag .lam → er.tag = .negTag .eraNeg →
    e.src = .node l1.id .p1 → e.dst = .node er.id .p0 →
    M.ndDepth er.id = M.ndDepth l1.id + 1 ∧
    (∀ l0 ∈ ns, l0.tag = .posTag .lam →
      ((l0.id ≤ er.id ∧ er.id < M.lamHi l0.id) ↔ (l0.id ≤ l1.id ∧ l1.id < M.lamHi l0.id)))
  hPlugSpec : match plug with
    | .var _ => ns = [] ∧ ws = [] ∧ env = [] ∧ hi = lo
    | .port ep w => w = HomeoFam.idFam ∧ (∀ e ∈ ws, e.src ≠ ep) ∧
        ∃ s ∈ ns, s.id = lo ∧ M.ndDepth s.id = d ∧
          ((s.tag = .posTag .lam ∧ ep = .node s.id .p0) ∨ (s.tag = .negTag .app ∧ ep = .node s.id .p2))
  hEnvPW : env.Pairwise (fun a b => a.2.1 ≠ b.2.1)
  hEnvSpec : ∀ a ∈ env,
    (∀ e ∈ ws, e.dst ≠ a.2.1) ∧
    ∃ t ∈ ns,
      (t.tag = .negTag .app ∧ (a.2.1 = .node t.id .p0 ∨ a.2.1 = .node t.id .p1) ∧ M.ndDepth t.id = d + a.2.2) ∨
      (t.tag = .posTag .lam ∧ a.2.1 = .node t.id .p2 ∧ M.ndDepth t.id + 1 = d + a.2.2)

/-- Metadata congruence on `[lo, hi)`: allows clean disjoint interval merging in `.lam` and `.app`! -/
theorem subCert_meta_congr {X_fam : HomeoFam} {d lo hi : Nat} {ns : List FamNode} {ws : List FamWire}
    {plug : AlgPlug (famShiftAlg X_fam)} {env : List (Nat × PortEndpoint × Nat)} {M1 M2 : CompileMeta}
    (h : SubCert X_fam d lo hi ns ws plug env M1)
    (hEq : ∀ nid, lo ≤ nid → nid < hi →
      M2.ndDepth nid = M1.ndDepth nid ∧ M2.lamHi nid = M1.lamHi nid ∧
      M2.dupBinder nid = M1.dupBinder nid ∧ M2.dupIdx nid = M1.dupIdx nid ∧
      M2.dupParent nid = M1.dupParent nid ∧ M2.dupLen nid = M1.dupLen nid ∧
      (∀ j, M2.dupAt nid j = M1.dupAt nid j)) :
    SubCert X_fam d lo hi ns ws plug env M2 := by
  have heq : ∀ nd ∈ ns, M2.ndDepth nd.id = M1.ndDepth nd.id ∧ M2.lamHi nd.id = M1.lamHi nd.id ∧
      M2.dupBinder nd.id = M1.dupBinder nd.id ∧ M2.dupIdx nd.id = M1.dupIdx nd.id ∧
      M2.dupParent nd.id = M1.dupParent nd.id ∧ M2.dupLen nd.id = M1.dupLen nd.id ∧
      (∀ j, M2.dupAt nd.id j = M1.dupAt nd.id j) := fun nd hnd =>
    hEq nd.id (h.hRange nd hnd).1 (h.hRange nd hnd).2
  refine ⟨h.hlo_le, h.hRange, h.hNodup, h.hTagOnly, ?_, ?_, ?_, h.hSrcUniq, h.hDstUniq, h.hWireInRange, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.hEnvPW, ?_⟩
  · intro nd hnd; rw [(heq nd hnd).1]; exact h.hDepthGe nd hnd
  · intro nd hnd hdt
    obtain ⟨bnd, hbnd, hbid, hbtag, hjlt, hdat, hdep, hpar, hin⟩ := h.hDupSpec nd hnd hdt
    have hndE := heq nd hnd; have hbE := heq bnd hbnd
    refine ⟨bnd, hbnd, ?_, hbtag, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hndE.2.2.1]; exact hbid
    · rw [hndE.2.2.1, hndE.2.2.2.1, ← hbid, hbE.2.2.2.2.2.1, hbid]; exact hjlt
    · rw [hndE.2.2.1, hndE.2.2.2.1, ← hbid, hbE.2.2.2.2.2.2, hbid]; exact hdat
    · rw [hndE.1, hndE.2.2.1, ← hbid, hbE.1, hbid]; exact hdep
    · rw [hndE.2.2.2.2.1, hndE.2.2.1, hndE.2.2.2.1, ← hbid, hbE.2.2.2.2.2.2, hbid]; exact hpar
    · intro l0 hl0 hl0t; rw [(heq l0 hl0).2.1, hndE.2.2.1]; exact hin l0 hl0 hl0t
  · intro bnd hbnd hbtag j hj
    have hbE := heq bnd hbnd
    rw [hbE.2.2.2.2.2.1] at hj
    obtain ⟨dnd, hdnd, hdid, hdt, hdb, hdi⟩ := h.hDupAt_spec bnd hbnd hbtag j hj
    have hdE := heq dnd hdnd
    exact ⟨dnd, hdnd, by rw [hbE.2.2.2.2.2.2]; exact hdid, hdt, by rw [hdE.2.2.1]; exact hdb, by rw [hdE.2.2.2.1]; exact hdi⟩
  · intro e he
    rcases h.hWires e he with
      ⟨d, hd, hdt, hs, hdst, hw⟩ | ⟨lid, hlid, er, her, hlt, hert, hs, hdst, hw⟩ |
      ⟨s, hs, hsep, hw, t, ht, htd⟩ | ⟨lid, hlid, t, ht, hlt, hsrc, hdst, htin, hsc⟩
    · exact Or.inl ⟨d, hd, hdt, by rw [(heq d hd).2.2.2.2.1]; exact hs, hdst, hw⟩
    · exact Or.inr (Or.inl ⟨lid, hlid, er, her, hlt, hert, hs, hdst, hw⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨s, hs, hsep, hw, t, ht, ?_⟩))
      rw [(heq s hs).1, (heq t ht).1]; exact htd
    · have hlE := heq lid hlid; have htE := heq t ht
      refine Or.inr (Or.inr (Or.inr ⟨lid, hlid, t, ht, hlt, ?_, ?_, ?_, ?_⟩))
      · rcases hsrc with ⟨h0, h1⟩ | ⟨j, hj, h1⟩ | ⟨hp, h1⟩
        · exact Or.inl ⟨by rw [hlE.2.2.2.2.2.1]; exact h0, h1⟩
        · exact Or.inr (Or.inl ⟨j, by rw [hlE.2.2.2.2.2.1]; exact hj, by rw [hlE.2.2.2.2.2.2]; exact h1⟩)
        · exact Or.inr (Or.inr ⟨by rw [hlE.2.2.2.2.2.1]; exact hp, by rw [hlE.2.2.2.2.2.1, hlE.2.2.2.2.2.2]; exact h1⟩)
      · rw [hlE.1, htE.1]; exact hdst
      · rw [hlE.2.1]; exact htin
      · intro l0 hl0 hl0t; rw [(heq l0 hl0).2.1, (heq l0 hl0).1, hlE.1]; exact hsc l0 hl0 hl0t
  · intro l0 hl0 hl0t
    have hlE := heq l0 hl0; obtain ⟨h1, h2, h3⟩ := h.hLamBodyDepth l0 hl0 hl0t
    refine ⟨by rw [hlE.2.1]; exact h1, by rw [hlE.2.1]; exact h2, fun x hx hx1 hx2 => ?_⟩
    rw [hlE.1, (heq x hx).1]; exact h3 x hx hx1 (by rw [← hlE.2.1]; exact hx2)
  · intro e he s hs t ht hsep hdep l0 hl0 hl0t hne
    rw [(heq l0 hl0).2.1]; exact h.hPlugNest e he s hs t ht hsep hdep l0 hl0 hl0t hne
  · intro e he l0 hl0 t ht hl0t hs hd
    rw [(heq l0 hl0).2.1]; exact h.hLamPlugOut e he l0 hl0 t ht hl0t hs hd
  · intro d hd hdt
    obtain ⟨bnd, hbnd, hbid, _, _, _, _, _, _⟩ := h.hDupSpec d hd hdt
    have hdE := heq d hd; have hbE := heq bnd hbnd
    rw [hdE.2.2.1, ← hbid, hbE.2.1, hbid]; exact h.hDupInLam d hd hdt
  · intro d hd hdt
    rw [(heq d hd).2.2.2.2.1]; exact h.hSpineWireEx d hd hdt
  · intro l1 hl1 er her e he hl1t hert hs hd
    obtain ⟨hdep, hin⟩ := h.hEraSpec l1 hl1 er her e he hl1t hert hs hd
    refine ⟨by rw [(heq er her).1, (heq l1 hl1).1]; exact hdep, fun l0 hl0 hl0t => ?_⟩
    rw [(heq l0 hl0).2.1]; exact hin l0 hl0 hl0t
  · have hp := h.hPlugSpec
    cases plug with
    | var _ => exact hp
    | port ep w =>
      obtain ⟨hw, hne, s, hs, hsid, hdep, htag⟩ := hp
      exact ⟨hw, hne, s, hs, hsid, by rw [(heq s hs).1]; exact hdep, htag⟩
  · intro a ha
    obtain ⟨hne, t, ht, htd⟩ := h.hEnvSpec a ha
    exact ⟨hne, t, ht, by rw [(heq t ht).1]; exact htd⟩

private def optPlugWire {X_fam : HomeoFam} (dstEp : PortEndpoint) (pl : AlgPlug (famShiftAlg X_fam)) : List FamWire :=
  match pl with | .port ep w => [⟨ep, dstEp, w⟩] | .var _ => []

/-- **Main Compiler Structural Theorem (`compileAlgRec_subCert`)**:
    For ANY raw de Bruijn `t : UTLC`, ANY depth `d : Nat`, and ANY compiler state `st`,
    `compileAlgRec (famShiftAlg X_fam) t st` produces a disjoint local sub-net on `[st.nextId, st'.nextId)`
    satisfying the full `SubCert`! -/
theorem compileAlgRec_subCert (X_fam : HomeoFam) :
    ∀ (t : UTLC) (d : Nat) (st : AlgCompileState (famShiftAlg X_fam)),
      let res := compileAlgRec (A := famShiftAlg X_fam) t st
      ∃ (ns : List FamNode) (ws : List FamWire) (M : CompileMeta),
        res.2.2.nodes.map algNodeToFam = ns ++ st.nodes.map algNodeToFam ∧
        res.2.2.wires.map algWireToFam = ws ++ st.wires.map algWireToFam ∧
        SubCert X_fam d st.nextId res.2.2.nextId ns ws res.1 res.2.1 M := by
  intro t
  induction t with
  | var k =>
    intro d st
    let M0 : CompileMeta := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => .root, fun _ => 0, fun _ _ => 0⟩
    refine ⟨[], [], M0, rfl, rfl, ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.Pairwise.nil, ?_⟩⟩
    all_goals try (intro _ h; cases h)
    · exact ⟨rfl, rfl, rfl, rfl⟩
  | lam body ih =>
    intro d st
    let lid := st.nextId
    let lNode : FamNode := ⟨lid, .posTag .lam, 0, CurvePt.const PReal.one, []⟩
    let st1 := (st.addNode (.posTag .lam) 0 []).1
    have hst1_nid : st1.nextId = lid + 1 := rfl
    have hst1_ns : st1.nodes.map algNodeToFam = lNode :: st.nodes.map algNodeToFam := rfl
    have hst1_ws : st1.wires.map algWireToFam = st.wires.map algWireToFam := rfl
    -- Inductive hypothesis on `body` at depth `d + 1`!
    obtain ⟨nsB, wsB, MB, hnsB_eq, hwsB_eq, hB⟩ := ih (d + 1) st1
    rcases hrecB : compileAlgRec (A := famShiftAlg X_fam) body st1 with ⟨bodyPlug, bodyEnv, st2⟩
    rw [hrecB] at hnsB_eq hwsB_eq hB; dsimp only at hnsB_eq hwsB_eq hB
    let mid := st2.nextId
    have hmid_ge : lid + 1 ≤ mid := hB.hlo_le
    -- Step 2: Wire `bodyPlug` to `lid.p2` (producing `envWithBody`, `ws3`, `st3`)!
    let step3 := match (generalizing := false) bodyPlug with
      | .port ep w => (bodyEnv, st2.addWire ep (.node lid .p2) w)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let envWithBody := step3.1
    let st3 := step3.2
    have hst3_nid : st3.nextId = mid := by dsimp only [st3, step3]; cases bodyPlug <;> rfl
    have hst3_ns : st3.nodes.map algNodeToFam = nsB ++ lNode :: st.nodes.map algNodeToFam := by
      dsimp only [st3, step3]; cases bodyPlug <;> exact hnsB_eq
    obtain ⟨ws3, hws3_eq, hws3_sub, hws3_in, hws3_su, hws3_du, hws3_new, hEnvWB_pw, hEnvWB_spec⟩ :
        ∃ ws3 : List FamWire,
          st3.wires.map algWireToFam = ws3 ++ st.wires.map algWireToFam ∧
          (∀ e ∈ wsB, e ∈ ws3) ∧
          (∀ e ∈ ws3, (∃ nid sl, e.src = .node nid sl ∧ lid ≤ nid ∧ nid < mid) ∧
                       (∃ nid sl, e.dst = .node nid sl ∧ lid ≤ nid ∧ nid < mid)) ∧
          (∀ e1 ∈ ws3, ∀ e2 ∈ ws3, e1.src = e2.src → e1 = e2) ∧
          (∀ e1 ∈ ws3, ∀ e2 ∈ ws3, e1.dst = e2.dst → e1 = e2) ∧
          (∀ e ∈ ws3, e ∈ wsB ∨
            (e.dst = .node lid .p2 ∧ e.weight = HomeoFam.idFam ∧
              ∃ s ∈ nsB, s.id = lid + 1 ∧ MB.ndDepth s.id = d + 1 ∧
                ((s.tag = .posTag .lam ∧ e.src = .node s.id .p0) ∨ (s.tag = .negTag .app ∧ e.src = .node s.id .p2)))) ∧
          envWithBody.Pairwise (fun a b => a.2.1 ≠ b.2.1) ∧
          (∀ a ∈ envWithBody, (∀ e ∈ ws3, e.dst ≠ a.2.1) ∧
            ∃ t ∈ lNode :: nsB,
              (t.tag = .negTag .app ∧ (a.2.1 = .node t.id .p0 ∨ a.2.1 = .node t.id .p1) ∧
                (if t.id = lid then d else MB.ndDepth t.id) = (d + 1) + a.2.2) ∨
              (t.tag = .posTag .lam ∧ a.2.1 = .node t.id .p2 ∧
                (if t.id = lid then d else MB.ndDepth t.id) + 1 = (d + 1) + a.2.2)) := by
      have hpB := hB.hPlugSpec
      cases hbp : bodyPlug with
      | var k =>
        rw [hbp] at hpB
        refine ⟨wsB, by dsimp only [st3, step3]; rw [hbp]; exact hwsB_eq,
          fun _ h => h,
          fun e he => by obtain ⟨⟨n1, s1, h1, h2, h3⟩, ⟨n2, s2, h4, h5, h6⟩⟩ := hB.hWireInRange e he; exact ⟨⟨n1, s1, h1, by omega, h3⟩, ⟨n2, s2, h4, by omega, h6⟩⟩,
          hB.hSrcUniq, hB.hDstUniq, fun _ h => Or.inl h, ?_, ?_⟩
        · dsimp only [envWithBody, step3]; rw [hbp]
          refine List.Pairwise.cons (fun b hb => ?_) hB.hEnvPW
          rw [hpB.2.2.1] at hb; cases hb
        · intro a ha; dsimp only [envWithBody, step3] at ha; rw [hbp] at ha
          rcases List.mem_cons.mp ha with rfl | haB
          · refine ⟨fun e he hdst => ?_, lNode, List.Mem.head _, Or.inr ⟨rfl, rfl, by dsimp only [lNode]; rw [if_pos rfl]⟩⟩
            obtain ⟨_, ⟨n2, s2, h4, h5, _⟩⟩ := hB.hWireInRange e he; rw [h4] at hdst; injection hdst with hi; omega
          · rw [hpB.2.2.1] at haB; cases haB
      | port ep w =>
        rw [hbp] at hpB
        obtain ⟨hw_id, hne_src, s, hs, hsid, hsdep, hstag⟩ := hpB
        let wPlug : FamWire := ⟨ep, .node lid .p2, w⟩
        have hwB_ne_lid : ∀ e ∈ wsB, e.dst ≠ .node lid .p2 := fun e he hdst => by
          obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := hB.hWireInRange e he; rw [h4] at hdst; injection hdst with hi; omega
        refine ⟨wPlug :: wsB, by dsimp only [st3, step3]; rw [hbp]; simp only [AlgCompileState.addWire, List.map_cons, algWireToFam, hwsB_eq]; rfl,
          fun _ h => List.Mem.tail _ h, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | heB
          · refine ⟨?_, ⟨lid, .p2, rfl, Nat.le_refl _, by omega⟩⟩
            rcases hstag with ⟨_, h1⟩ | ⟨_, h1⟩
            · exact ⟨s.id, .p0, h1, by omega, (hB.hRange s hs).2⟩
            · exact ⟨s.id, .p2, h1, by omega, (hB.hRange s hs).2⟩
          · obtain ⟨⟨n1, s1, h1, h2, h3⟩, ⟨n2, s2, h4, h5, h6⟩⟩ := hB.hWireInRange e heB
            exact ⟨⟨n1, s1, h1, by omega, h3⟩, ⟨n2, s2, h4, by omega, h6⟩⟩
        · intro e1 h1 e2 h2 hseq
          rcases List.mem_cons.mp h1 with rfl | h1B <;> rcases List.mem_cons.mp h2 with rfl | h2B
          · rfl
          · exact False.elim (hne_src e2 h2B hseq.symm)
          · exact False.elim (hne_src e1 h1B hseq)
          · exact hB.hSrcUniq e1 h1B e2 h2B hseq
        · intro e1 h1 e2 h2 hdeq
          rcases List.mem_cons.mp h1 with rfl | h1B <;> rcases List.mem_cons.mp h2 with rfl | h2B
          · rfl
          · exact False.elim (hwB_ne_lid e2 h2B hdeq.symm)
          · exact False.elim (hwB_ne_lid e1 h1B hdeq)
          · exact hB.hDstUniq e1 h1B e2 h2B hdeq
        · intro e he
          rcases List.mem_cons.mp he with rfl | heB
          · exact Or.inr ⟨rfl, hw_id, s, hs, hsid, hsdep, hstag⟩
          · exact Or.inl heB
        · dsimp only [envWithBody, step3]; rw [hbp]; exact hB.hEnvPW
        · intro a ha; dsimp only [envWithBody, step3] at ha; rw [hbp] at ha
          obtain ⟨hndst, t, ht, htd⟩ := hB.hEnvSpec a ha
          have hne_lid : t.id ≠ lid := by have := (hB.hRange t ht).1; omega
          refine ⟨fun e he => ?_, t, List.Mem.tail _ ht, by rw [if_neg hne_lid]; exact htd⟩
          rcases List.mem_cons.mp he with rfl | heB
          · intro hdeq; dsimp only [wPlug] at hdeq
            rcases htd with ⟨_, h1 | h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [h1] at hdeq; injection hdeq with hi; omega)
          · exact hndst e heB
    -- Step 3: Split `envWithBody` into `boundUses` and `freeEnv`!
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesAlg (A := famShiftAlg X_fam) (.node lid .p1) boundUses st3
    let hi := st4.nextId
    have hBoundPW : boundUses.Pairwise (fun a b => a.1 ≠ b.1) := by
      refine pairwise_filterMap_of_pairwise hEnvWB_pw fun a1 a2 b1 b2 hne hf1 hf2 => ?_
      split at hf1 <;> cases hf1; split at hf2 <;> cases hf2; exact hne
    have hFreePW : freeEnv.Pairwise (fun a b => a.2.1 ≠ b.2.1) := by
      refine pairwise_filterMap_of_pairwise hEnvWB_pw fun a1 a2 b1 b2 hne hf1 hf2 => ?_
      split at hf1 <;> cases hf1; split at hf2 <;> cases hf2; exact hne
    have hBoundFreeDisj : ∀ u ∈ boundUses, ∀ f ∈ freeEnv, u.1 ≠ f.2.1 := by
      intro u hu f hf heq
      obtain ⟨a1, ha1, hfa1⟩ := List.mem_filterMap.mp hu
      obtain ⟨a2, ha2, hfa2⟩ := List.mem_filterMap.mp hf
      split at hfa1 <;> cases hfa1; split at hfa2 <;> cases hfa2
      rename_i h0_1 h0_2
      have hne_a : a1 ≠ a2 := fun h => h0_2 (h ▸ h0_1)
      have hpw_ne : ∀ {α : Type} {R : α → α → Prop} {l : List α} (hR : ∀ x y, R x y → R y x),
          l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
        intro α R l hsym hpw
        induction hpw with
        | nil => intro _ h; cases h
        | cons ha _ ih =>
          intro x hx y hy hxy
          rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
          · exact False.elim (hxy rfl)
          · exact ha y hyt
          · exact hsym _ _ (ha x hxt)
          · exact ih x hxt y hyt hxy
      exact hpw_ne (fun _ _ h => h.symm) hEnvWB_pw a1 ha1 a2 ha2 hne_a heq
    have hBoundSpec : ∀ u ∈ boundUses, (∀ e ∈ ws3, e.dst ≠ u.1) ∧
        ∃ t ∈ lNode :: nsB,
          (t.tag = .negTag .app ∧ (u.1 = .node t.id .p0 ∨ u.1 = .node t.id .p1) ∧
            (if t.id = lid then d else MB.ndDepth t.id) = (d + 1) + u.2) ∨
          (t.tag = .posTag .lam ∧ u.1 = .node t.id .p2 ∧
            (if t.id = lid then d else MB.ndDepth t.id) + 1 = (d + 1) + u.2) := by
      intro u hu
      obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hu
      split at hfa <;> cases hfa
      exact hEnvWB_spec a ha
    -- Step 4: Characterize `wireVarUsesAlg (.node lid .p1) boundUses st3` uniformly across `boundUses = []` vs `boundUses ≠ []`!
    let mLen := if boundUses.length ≤ 1 then 0 else boundUses.length - 1
    let M : CompileMeta := {
      ndDepth   := fun x => if x = lid then d else if x < mid then MB.ndDepth x else d + 1
      lamHi     := fun x => if x = lid then hi else MB.lamHi x
      dupBinder := fun x => if x < mid then MB.dupBinder x else lid
      dupIdx    := fun x => if x < mid then MB.dupIdx x else x - mid
      dupParent := fun x => if x < mid then MB.dupParent x else if x = mid then .node lid .p1 else .node (x - 1) .p2
      dupLen    := fun x => if x = lid then mLen else MB.dupLen x
      dupAt     := fun x j => if x = lid then mid + j else MB.dupAt x j
    }
    have hB' : SubCert X_fam (d + 1) (lid + 1) mid nsB wsB bodyPlug bodyEnv M := by
      apply subCert_meta_congr hB
      intro nid hlo hhi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_⟩ <;> dsimp only [M]
      · rw [if_neg (by omega), if_pos hhi]
      · rw [if_neg (by omega)]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
    -- Extract `(nsS, wsS)` from `wireVarUsesAlg`!
    obtain ⟨hhi_ge, nsS, wsS, hnsS_eq, hwsS_eq, hnsS_bnd, hnsS_nodup, hnsS_tag, hnsS_dup_ex, hwsS_in, hwsS_cls, hwsS_sp_ex, hwsS_su, hwsS_du, hwsS_src_ne_ws3, hwsS_dst_ne_ws3, hwsS_dst_ne_free, hwsS_era_spec⟩ :
        mid ≤ hi ∧
        ∃ (nsS : List FamNode) (wsS : List FamWire),
          st4.nodes.map algNodeToFam = nsS ++ nsB ++ lNode :: st.nodes.map algNodeToFam ∧
          st4.wires.map algWireToFam = wsS ++ ws3 ++ st.wires.map algWireToFam ∧
          (∀ nd ∈ nsS, mid ≤ nd.id ∧ nd.id < hi) ∧
          (∀ u ∈ nsS, ∀ v ∈ nsS, u.id = v.id → u = v) ∧
          (∀ nd ∈ nsS, (nd.tag = .negTag .dupNeg ∧ nd.fanPt = CurvePt.const PReal.one ∧ nd.id - mid < mLen) ∨
                        nd.tag = .negTag .eraNeg) ∧
          (∀ j < mLen, ∃ dnd ∈ nsS, dnd.id = mid + j ∧ dnd.tag = .negTag .dupNeg) ∧
          (∀ e ∈ wsS, (∃ nid sl, e.src = .node nid sl ∧ lid ≤ nid ∧ nid < hi) ∧
                       (∃ nid sl, e.dst = .node nid sl ∧ lid ≤ nid ∧ nid < hi)) ∧
          (∀ e ∈ wsS,
            (∃ d ∈ nsS, d.tag = .negTag .dupNeg ∧ e.src = M.dupParent d.id ∧ e.dst = .node d.id .p0 ∧ e.weight = HomeoFam.idFam) ∨
            (∃ er ∈ nsS, er.tag = .negTag .eraNeg ∧ e.src = .node lid .p1 ∧ e.dst = .node er.id .p0 ∧ e.weight = HomeoFam.idFam) ∨
            (∃ u ∈ boundUses,
              ((mLen = 0 ∧ e.src = .node lid .p1) ∨
               (∃ j < mLen, e.src = .node (mid + j) .p1) ∨
               (0 < mLen ∧ e.src = .node (mid + (mLen - 1)) .p2)) ∧
              e.dst = u.1 ∧ e.weight = iterCompFam X_fam.inv u.2)) ∧
          (∀ d ∈ nsS, d.tag = .negTag .dupNeg → ∃ e ∈ wsS, e.src = M.dupParent d.id ∧ e.dst = .node d.id .p0) ∧
          (∀ e1 ∈ wsS, ∀ e2 ∈ wsS, e1.src = e2.src → e1 = e2) ∧
          (∀ e1 ∈ wsS, ∀ e2 ∈ wsS, e1.dst = e2.dst → e1 = e2) ∧
          (∀ e1 ∈ wsS, ∀ e2 ∈ ws3, e1.src ≠ e2.src) ∧
          (∀ e1 ∈ wsS, ∀ e2 ∈ ws3, e1.dst ≠ e2.dst) ∧
          (∀ e ∈ wsS, ∀ f ∈ freeEnv, e.dst ≠ f.2.1) ∧
          (∀ er ∈ nsS, er.tag = .negTag .eraNeg → ∀ e ∈ wsS, e.dst = .node er.id .p0 → e.src = .node lid .p1) := by
      cases hbu : boundUses with
      | nil =>
        let eNode : FamNode := ⟨mid, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩
        let eWire : FamWire := ⟨.node lid .p1, .node mid .p0, HomeoFam.idFam⟩
        have hhi_eq : hi = mid + 1 := by dsimp only [hi, st4]; rw [hbu]; simp [wireVarUsesAlg, AlgCompileState.addNode, AlgCompileState.addWire, hst3_nid]
        have hm0 : mLen = 0 := by dsimp only [mLen]; rw [hbu]; rfl
        refine ⟨by omega, [eNode], [eWire], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [st4]; rw [hbu]; simp [wireVarUsesAlg, AlgCompileState.addNode, AlgCompileState.addWire, algNodeToFam, hst3_ns, hst3_nid, eNode, famShiftAlg]
        · dsimp only [st4]; rw [hbu]; simp [wireVarUsesAlg, AlgCompileState.addNode, AlgCompileState.addWire, algWireToFam, hws3_eq, hst3_nid, eWire, famShiftAlg]
        · intro nd hnd; rcases List.mem_singleton.mp hnd with rfl; exact ⟨Nat.le_refl _, by dsimp only [eNode]; omega⟩
        · intro a ha b hb _; rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
        · intro nd hnd; rcases List.mem_singleton.mp hnd with rfl; exact Or.inr rfl
        · intro j hj; rw [hm0] at hj; omega
        · intro e he; rcases List.mem_singleton.mp he with rfl; exact ⟨⟨lid, .p1, rfl, Nat.le_refl _, by omega⟩, ⟨mid, .p0, rfl, by omega, by omega⟩⟩
        · intro e he; rcases List.mem_singleton.mp he with rfl
          exact Or.inr (Or.inl ⟨eNode, List.Mem.head [], rfl, rfl, rfl, rfl⟩)
        · intro d hd hdt; rcases List.mem_singleton.mp hd with rfl; cases hdt
        · intro e1 h1 e2 h2 _; rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
        · intro e1 h1 e2 h2 _; rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
        · intro e1 h1 e2 h2 hseq
          rcases List.mem_singleton.mp h1 with rfl
          rcases hws3_new e2 h2 with h2B | ⟨_, _, s, hs, hsid, _, ⟨_, hs2⟩ | ⟨_, hs2⟩⟩
          · obtain ⟨⟨n1, _, h4, h5, _⟩, _⟩ := hB.hWireInRange e2 h2B; rw [h4] at hseq; dsimp only [eWire] at hseq; injection hseq with hi'; omega
          · rw [hs2] at hseq; dsimp only [eWire] at hseq; simp at hseq
          · rw [hs2] at hseq; dsimp only [eWire] at hseq; simp at hseq
        · intro e1 h1 e2 h2 hdeq
          rcases List.mem_singleton.mp h1 with rfl
          obtain ⟨_, ⟨n2, _, h4, _, h6⟩⟩ := hws3_in e2 h2; rw [h4] at hdeq; dsimp only [eWire] at hdeq; injection hdeq with hi'; omega
        · intro e he f hf hdeq
          rcases List.mem_singleton.mp he with rfl
          obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hf
          split at hfa <;> cases hfa
          obtain ⟨_, t, ht, htd⟩ := hEnvWB_spec a ha
          have ht_lt : t.id < mid := by rcases List.mem_cons.mp ht with rfl | htB; dsimp only [lNode]; omega; exact (hB.hRange t htB).2
          dsimp only [eWire] at hdeq
          rcases htd with ⟨_, h1 | h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [h1] at hdeq; injection hdeq with hi; omega)
        · intro er her _ e he _; rcases List.mem_singleton.mp he with rfl; rfl
      | cons u1 rest =>
        have hne_bu : boundUses ≠ [] := by rw [hbu]; intro h; cases h
        have hfresh_bu : ∀ u ∈ boundUses, ∀ nid, mid + 0 ≤ nid → u.1 ≠ .node nid .p0 := by
          intro u hu nid hnid hdeq
          obtain ⟨_, t, ht, htd⟩ := hBoundSpec u hu
          have ht_lt : t.id < mid := by rcases List.mem_cons.mp ht with rfl | htB; dsimp only [lNode]; omega; exact (hB.hRange t htB).2
          rcases htd with ⟨_, h1 | h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [h1] at hdeq; injection hdeq with hi; omega)
        have hspec := wireVarUsesAlg_nonempty_spec X_fam lid mid (by omega) boundUses 0 st3 hne_bu (by omega) hBoundPW hfresh_bu
        dsimp only at hspec
        obtain ⟨hhi_eq, nsS, wsS, hnsS_eq', hwsS_eq', hnsS_bnd', hnsS_nodup', hnsS_ex', hwsS_cls', hwsS_sp', hwsS_su', hwsS_du'⟩ := hspec
        simp only [↓reduceIte] at hhi_eq hnsS_eq' hwsS_eq'
        have hm_eq : mLen = boundUses.length - 1 := by
          dsimp only [mLen]; rw [hbu]; cases rest <;> simp
        have hhi_eq' : hi = mid + mLen := by rw [hm_eq]; exact hhi_eq
        have hnsS_eq : st4.nodes.map algNodeToFam = nsS ++ nsB ++ lNode :: st.nodes.map algNodeToFam := by
          change (wireVarUsesAlg (A := famShiftAlg X_fam) (.node lid .p1) boundUses st3).nodes.map algNodeToFam = _
          rw [hnsS_eq', hst3_ns, List.append_assoc]
        have hwsS_eq : st4.wires.map algWireToFam = wsS ++ ws3 ++ st.wires.map algWireToFam := by
          change (wireVarUsesAlg (A := famShiftAlg X_fam) (.node lid .p1) boundUses st3).wires.map algWireToFam = _
          rw [hwsS_eq', hws3_eq, List.append_assoc]
        refine ⟨by omega, nsS, wsS, hnsS_eq, hwsS_eq, ?_, hnsS_nodup', ?_, ?_, ?_, ?_, ?_, hwsS_su', hwsS_du', ?_, ?_, ?_, ?_⟩
        · intro nd hnd; obtain ⟨h1, h2, _, _⟩ := hnsS_bnd' nd hnd; exact ⟨by omega, by omega⟩
        · intro nd hnd; obtain ⟨h1, h2, h3, h4⟩ := hnsS_bnd' nd hnd; exact Or.inl ⟨h3, h4, by omega⟩
        · intro j hj; obtain ⟨nd, hnd, hnid, htag⟩ := hnsS_ex' j (Nat.zero_le _) (by omega); exact ⟨nd, hnd, hnid, htag⟩
        · intro e he
          rcases hwsS_cls' e he with ⟨j, _, hj2, hs, hd, _⟩ | ⟨j, _, hj2, u, hu, hs, hd, _⟩ | ⟨u, hu, hs, hd, _⟩
          · refine ⟨?_, ⟨mid + j, .p0, hd, by omega, by omega⟩⟩
            by_cases h0 : j = 0
            · rw [if_pos h0] at hs; exact ⟨lid, .p1, hs, Nat.le_refl _, by omega⟩
            · rw [if_neg h0] at hs; exact ⟨mid + j - 1, .p2, hs, by omega, by omega⟩
          · obtain ⟨_, t, ht, htd⟩ := hBoundSpec u hu
            have ht_r : lid ≤ t.id ∧ t.id < mid := by rcases List.mem_cons.mp ht with rfl | htB; exact ⟨Nat.le_refl _, by dsimp only [lNode]; omega⟩; exact ⟨by have := (hB.hRange t htB).1; omega, (hB.hRange t htB).2⟩
            refine ⟨⟨mid + j, .p1, hs, by omega, by omega⟩, ?_⟩
            rcases htd with ⟨_, h1 | h1, _⟩ | ⟨_, h1, _⟩
            · exact ⟨t.id, .p0, hd.trans h1, ht_r.1, by omega⟩
            · exact ⟨t.id, .p1, hd.trans h1, ht_r.1, by omega⟩
            · exact ⟨t.id, .p2, hd.trans h1, ht_r.1, by omega⟩
          · obtain ⟨_, t, ht, htd⟩ := hBoundSpec u hu
            have ht_r : lid ≤ t.id ∧ t.id < mid := by rcases List.mem_cons.mp ht with rfl | htB; exact ⟨Nat.le_refl _, by dsimp only [lNode]; omega⟩; exact ⟨by have := (hB.hRange t htB).1; omega, (hB.hRange t htB).2⟩
            refine ⟨?_, ?_⟩
            · by_cases h0 : 0 + (boundUses.length - 1) = 0
              · rw [if_pos h0] at hs; exact ⟨lid, .p1, hs, Nat.le_refl _, by omega⟩
              · rw [if_neg h0] at hs; exact ⟨mid + 0 + (boundUses.length - 1) - 1, .p2, hs, by omega, by omega⟩
            · rcases htd with ⟨_, h1 | h1, _⟩ | ⟨_, h1, _⟩
              · exact ⟨t.id, .p0, hd.trans h1, ht_r.1, by omega⟩
              · exact ⟨t.id, .p1, hd.trans h1, ht_r.1, by omega⟩
              · exact ⟨t.id, .p2, hd.trans h1, ht_r.1, by omega⟩
        · intro e he
          rcases hwsS_cls' e he with ⟨j, _, hj2, hs, hd, hw⟩ | ⟨j, _, hj2, u, hu, hs, hd, hw⟩ | ⟨u, hu, hs, hd, hw⟩
          · obtain ⟨dnd, hdnd, hdnid, hdt⟩ := hnsS_ex' j (Nat.zero_le _) hj2
            refine Or.inl ⟨dnd, hdnd, hdt, ?_, by rw [hdnid]; exact hd, hw⟩
            dsimp only [M]; rw [if_neg (by omega)]
            by_cases h0 : j = 0
            · subst h0; rw [if_pos (by omega)]; simpa using hs
            · rw [if_neg (by omega)]; rw [if_neg h0] at hs; rw [hs]; congr 1; omega
          · exact Or.inr (Or.inr ⟨u, hbu ▸ hu, Or.inr (Or.inl ⟨j, by omega, hs⟩), hd, hw⟩)
          · refine Or.inr (Or.inr ⟨u, hbu ▸ hu, ?_, hd, hw⟩)
            by_cases h0 : mLen = 0
            · exact Or.inl ⟨h0, by rw [if_pos (by omega)] at hs; exact hs⟩
            · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
              rw [if_neg (by omega)] at hs; rw [hs]; congr 1; omega
        · intro d hd _
          obtain ⟨h1, h2, _, _⟩ := hnsS_bnd' d hd
          obtain ⟨e, he, hs, hd'⟩ := hwsS_sp' (d.id - mid) (Nat.zero_le _) (by omega)
          refine ⟨e, he, ?_, by rw [hd']; congr 1; omega⟩
          dsimp only [M]; rw [if_neg (by omega)]
          by_cases h0 : d.id = mid
          · rw [if_pos h0]; rw [if_pos (by omega)] at hs; exact hs
          · rw [if_neg h0]; rw [if_neg (by omega)] at hs; rw [hs]; congr 1; omega
        · intro e1 h1 e2 h2 hseq
          obtain ⟨⟨n2, _, hs2, h2lo, h2hi⟩, _⟩ := hws3_in e2 h2
          rcases hwsS_cls' e1 h1 with ⟨j, _, hj2, hs1, _, _⟩ | ⟨j, _, hj2, _, _, hs1, _, _⟩ | ⟨_, _, hs1, _, _⟩
          · by_cases h0 : j = 0
            · rw [if_pos h0] at hs1
              rcases hws3_new e2 h2 with h2B | ⟨_, _, s, hs, hsid, _, ⟨_, hss⟩ | ⟨_, hss⟩⟩
              · obtain ⟨⟨n', _, h4, h5, _⟩, _⟩ := hB.hWireInRange e2 h2B; rw [hs1, h4] at hseq; injection hseq with hi'; omega
              · rw [hs1, hss] at hseq; simp at hseq
              · rw [hs1, hss] at hseq; simp at hseq
            · rw [if_neg h0] at hs1; rw [hs1, hs2] at hseq; injection hseq with hi'; omega
          · rw [hs1, hs2] at hseq; injection hseq with hi'; omega
          · by_cases h0 : 0 + (boundUses.length - 1) = 0
            · rw [if_pos h0] at hs1
              rcases hws3_new e2 h2 with h2B | ⟨_, _, s, hs, hsid, _, ⟨_, hss⟩ | ⟨_, hss⟩⟩
              · obtain ⟨⟨n', _, h4, h5, _⟩, _⟩ := hB.hWireInRange e2 h2B; rw [hs1, h4] at hseq; injection hseq with hi'; omega
              · rw [hs1, hss] at hseq; simp at hseq
              · rw [hs1, hss] at hseq; simp at hseq
            · rw [if_neg h0] at hs1; rw [hs1, hs2] at hseq; injection hseq with hi'; omega
        · intro e1 h1 e2 h2 hdeq
          rcases hwsS_cls' e1 h1 with ⟨j, _, _, _, hd1, _⟩ | ⟨_, _, _, u, hu, _, hd1, _⟩ | ⟨u, hu, _, hd1, _⟩
          · obtain ⟨_, ⟨n2, _, h4, _, h6⟩⟩ := hws3_in e2 h2; rw [hd1, h4] at hdeq; injection hdeq with hi'; omega
          · exact (hBoundSpec u hu).1 e2 h2 (hd1.symm.trans hdeq).symm
          · exact (hBoundSpec u hu).1 e2 h2 (hd1.symm.trans hdeq).symm
        · intro e he f hf hdeq
          rcases hwsS_cls' e he with ⟨j, _, _, _, hd1, _⟩ | ⟨_, _, _, u, hu, _, hd1, _⟩ | ⟨u, hu, _, hd1, _⟩
          · obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hf
            split at hfa <;> cases hfa
            obtain ⟨_, t, ht, htd⟩ := hEnvWB_spec a ha
            have ht_lt : t.id < mid := by rcases List.mem_cons.mp ht with rfl | htB; dsimp only [lNode]; omega; exact (hB.hRange t htB).2
            rw [hd1] at hdeq
            rcases htd with ⟨_, h1 | h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [h1] at hdeq; injection hdeq with hi; omega)
          · exact hBoundFreeDisj u hu f hf (hd1.symm.trans hdeq)
          · exact hBoundFreeDisj u hu f hf (hd1.symm.trans hdeq)
        · intro er her hert; obtain ⟨_, _, hdt, _⟩ := hnsS_bnd' er her; rw [hert] at hdt; cases hdt
    -- Assemble full `SubCert` for `.lam body`!
    let ns := nsS ++ nsB ++ [lNode]
    let ws := wsS ++ ws3
    have hns_mem : ∀ nd, nd ∈ ns ↔ nd ∈ nsS ∨ nd ∈ nsB ∨ nd = lNode := by
      intro nd; simp only [ns, List.mem_append, List.mem_singleton, or_assoc]
    have hns_range : ∀ nd ∈ ns, lid ≤ nd.id ∧ nd.id < hi := by
      intro nd hnd; rcases (hns_mem nd).mp hnd with h1 | h2 | rfl
      · obtain ⟨a, b⟩ := hnsS_bnd nd h1; exact ⟨by omega, b⟩
      · obtain ⟨a, b⟩ := hB'.hRange nd h2; exact ⟨by omega, by omega⟩
      · exact ⟨Nat.le_refl _, by dsimp only [lNode]; omega⟩
    have hns_nodup : ∀ u ∈ ns, ∀ v ∈ ns, u.id = v.id → u = v := by
      intro u hu v hv huv
      rcases (hns_mem u).mp hu with huS | huB | rfl <;> rcases (hns_mem v).mp hv with hvS | hvB | rfl
      · exact hnsS_nodup u huS v hvS huv
      · have := (hnsS_bnd u huS).1; have := (hB'.hRange v hvB).2; omega
      · have := (hnsS_bnd u huS).1; dsimp only [lNode] at huv; omega
      · have := (hB'.hRange u huB).2; have := (hnsS_bnd v hvS).1; omega
      · exact hB'.hNodup u huB v hvB huv
      · have := (hB'.hRange u huB).1; dsimp only [lNode] at huv; omega
      · have := (hnsS_bnd v hvS).1; dsimp only [lNode] at huv; omega
      · have := (hB'.hRange v hvB).1; dsimp only [lNode] at huv; omega
      · rfl
    have hM_depth_eq : ∀ t ∈ lNode :: nsB, (if t.id = lid then d else MB.ndDepth t.id) = M.ndDepth t.id := by
      intro t ht; dsimp only [M]
      rcases List.mem_cons.mp ht with rfl | htB
      · simp [lNode]
      · have := hB.hRange t htB; rw [if_neg (by omega), if_neg (by omega), if_pos this.2]
    have hcomp_eq : compileAlgRec (A := famShiftAlg X_fam) (body.lam) st =
        (.port (.node lid .p0) HomeoFam.idFam, freeEnv, st4) := by
      dsimp only [compileAlgRec]; rw [hrecB]; dsimp only [AlgCompileState.addNode, famShiftAlg, freeEnv, st4, boundUses, envWithBody, st3, step3, lid]
      cases bodyPlug <;> rfl
    rw [hcomp_eq]; dsimp only
    refine ⟨ns, ws, M, ?_, ?_, ?_⟩
    · rw [hnsS_eq]; simp [ns, List.append_assoc]
    · rw [hwsS_eq, List.append_assoc]
    · refine ⟨by omega, hns_range, hns_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFreePW, ?_⟩
      · -- `hTagOnly`
        intro nd hnd; rcases (hns_mem nd).mp hnd with hS | hB1 | rfl
        · rcases hnsS_tag nd hS with ⟨h1, h2, _⟩ | h3
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact Or.inr (Or.inr (Or.inr h3))
        · exact hB'.hTagOnly nd hB1
        · exact Or.inl rfl
      · -- `hDepthGe`
        intro nd hnd; rcases (hns_mem nd).mp hnd with hS | hB1 | rfl
        · have := (hnsS_bnd nd hS).1; dsimp only [M]; rw [if_neg (by omega), if_neg (by omega)]; omega
        · have := hB'.hDepthGe nd hB1; omega
        · dsimp only [M]; rw [if_pos rfl]; exact Nat.le_refl _
      · -- `hDupSpec`
        intro nd hnd hdt
        rcases (hns_mem nd).mp hnd with hS | hB1 | rfl
        · obtain ⟨hlo, hhi⟩ := hnsS_bnd nd hS
          rcases hnsS_tag nd hS with ⟨_, _, hltm⟩ | hert
          · have hnot : ¬ nd.id < mid := by omega
            have hne_lid : nd.id ≠ lid := by omega
            refine ⟨lNode, (hns_mem lNode).mpr (Or.inr (Or.inr rfl)), ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [M, lNode, hnot, ↓reduceIte]
            · simp only [M, hnot, ↓reduceIte]; exact hltm
            · simp only [M, hnot, ↓reduceIte]; omega
            · simp only [M, hnot, hne_lid, ↓reduceIte]
            · simp only [M, hnot, ↓reduceIte]
              by_cases h0 : nd.id = mid
              · rw [if_pos h0, if_pos (by omega)]
              · rw [if_neg h0, if_neg (by omega)]; congr 1; omega
            · intro l0 hl0 hl0t
              rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
              · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
              · have hl0_r := hB'.hRange l0 hl0B
                have hl0_hi := (hB'.hLamBodyDepth l0 hl0B hl0t).2.1
                simp only [M, hnot, ↓reduceIte] at hl0_hi ⊢
                rw [if_neg (by omega : l0.id ≠ lid)] at hl0_hi ⊢
                constructor <;> (intro ⟨a, b⟩; omega)
              · simp only [M, lNode, hnot, ↓reduceIte]
                exact ⟨fun _ => ⟨Nat.le_refl _, by omega⟩, fun _ => ⟨by omega, hhi⟩⟩
          · rw [hert] at hdt; cases hdt
        · obtain ⟨bnd, hbnd, hbid, hbtag, hjlt, hdat, hdep, hpar, hin⟩ := hB'.hDupSpec nd hB1 hdt
          refine ⟨bnd, (hns_mem bnd).mpr (Or.inr (Or.inl hbnd)), hbid, hbtag, hjlt, hdat, hdep, hpar, ?_⟩
          intro l0 hl0 hl0t
          rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
          · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
          · exact hin l0 hl0B hl0t
          · have hnd_r := hB'.hRange nd hB1; have hb_r := hB'.hRange bnd hbnd
            rw [← hbid]; simp only [M, lNode, ↓reduceIte]
            exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
        · cases hdt
      · -- `hDupAt_spec`
        intro bnd hbnd hbtag j hj
        rcases (hns_mem bnd).mp hbnd with hS | hB1 | rfl
        · rcases hnsS_tag bnd hS with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hbtag; cases hbtag)
        · obtain ⟨dnd, hdnd, hdid, hdt, hdb, hdi⟩ := hB'.hDupAt_spec bnd hB1 hbtag j hj
          exact ⟨dnd, (hns_mem dnd).mpr (Or.inr (Or.inl hdnd)), hdid, hdt, hdb, hdi⟩
        · dsimp only [M, lNode] at hj ⊢; rw [if_pos rfl] at hj ⊢
          obtain ⟨dnd, hdnd, hdnid, hdt⟩ := hnsS_dup_ex j hj
          exact ⟨dnd, (hns_mem dnd).mpr (Or.inl hdnd), hdnid, hdt,
            by rw [if_neg (by omega)], by rw [if_neg (by omega)]; omega⟩
      · -- `hSrcUniq`
        intro e1 h1 e2 h2 hseq
        rcases List.mem_append.mp h1 with h1S | h13 <;> rcases List.mem_append.mp h2 with h2S | h23
        · exact hwsS_su e1 h1S e2 h2S hseq
        · exact False.elim (hwsS_src_ne_ws3 e1 h1S e2 h23 hseq)
        · exact False.elim (hwsS_src_ne_ws3 e2 h2S e1 h13 hseq.symm)
        · exact hws3_su e1 h13 e2 h23 hseq
      · -- `hDstUniq`
        intro e1 h1 e2 h2 hdeq
        rcases List.mem_append.mp h1 with h1S | h13 <;> rcases List.mem_append.mp h2 with h2S | h23
        · exact hwsS_du e1 h1S e2 h2S hdeq
        · exact False.elim (hwsS_dst_ne_ws3 e1 h1S e2 h23 hdeq)
        · exact False.elim (hwsS_dst_ne_ws3 e2 h2S e1 h13 hdeq.symm)
        · exact hws3_du e1 h13 e2 h23 hdeq
      · -- `hWireInRange`
        intro e he; rcases List.mem_append.mp he with heS | he3
        · exact hwsS_in e heS
        · obtain ⟨⟨n1, s1, h1, h2, h3⟩, ⟨n2, s2, h4, h5, h6⟩⟩ := hws3_in e he3
          exact ⟨⟨n1, s1, h1, h2, by omega⟩, ⟨n2, s2, h4, h5, by omega⟩⟩
      · -- `hWires`
        intro e he; rcases List.mem_append.mp he with heS | he3
        · rcases hwsS_cls e heS with ⟨dnd, hdnd, hdt, hs, hd, hw⟩ | ⟨er, her, hert, hs, hd, hw⟩ | ⟨u, hu, hsrc_u, hd, hw⟩
          · exact Or.inl ⟨dnd, (hns_mem dnd).mpr (Or.inl hdnd), hdt, hs, hd, hw⟩
          · exact Or.inr (Or.inl ⟨lNode, (hns_mem lNode).mpr (Or.inr (Or.inr rfl)), er, (hns_mem er).mpr (Or.inl her), rfl, hert, hs, hd, hw⟩)
          · obtain ⟨_, t, ht, htd⟩ := hBoundSpec u hu
            rw [hM_depth_eq t ht] at htd
            have ht_ns : t ∈ ns := by rcases List.mem_cons.mp ht with rfl | htB; exact (hns_mem lNode).mpr (Or.inr (Or.inr rfl)); exact (hns_mem t).mpr (Or.inr (Or.inl htB))
            have ht_r := hns_range t ht_ns
            have hM_lid_d : M.ndDepth lid = d := by dsimp only [M]; rw [if_pos rfl]
            have hM_lid_hi : M.lamHi lid = hi := by dsimp only [M]; rw [if_pos rfl]
            have hM_lid_len : M.dupLen lid = mLen := by dsimp only [M]; rw [if_pos rfl]
            have hM_lid_at : ∀ j, M.dupAt lid j = mid + j := fun j => by dsimp only [M]; rw [if_pos rfl]
            refine Or.inr (Or.inr (Or.inr ⟨lNode, (hns_mem lNode).mpr (Or.inr (Or.inr rfl)), t, ht_ns, rfl, ?_, ?_, ?_, ?_⟩))
            · rcases hsrc_u with ⟨h0, h1⟩ | ⟨j, hj, h1⟩ | ⟨hp, h1⟩
              · exact Or.inl ⟨by dsimp only [lNode]; rw [hM_lid_len]; exact h0, h1⟩
              · exact Or.inr (Or.inl ⟨j, by dsimp only [lNode]; rw [hM_lid_len]; exact hj, by dsimp only [lNode]; rw [hM_lid_at]; exact h1⟩)
              · exact Or.inr (Or.inr ⟨by dsimp only [lNode]; rw [hM_lid_len]; exact hp, by dsimp only [lNode]; rw [hM_lid_len, hM_lid_at]; exact h1⟩)
            · rcases htd with ⟨htt, h1, hdep⟩ | ⟨htt, h1, hdep⟩
              · exact Or.inl ⟨htt, by rw [hd]; exact h1, by dsimp only [lNode]; rw [hM_lid_d, hdep]; omega,
                  by dsimp only [lNode]; rw [hM_lid_d, hdep, hw]; congr 1; omega⟩
              · exact Or.inr ⟨htt, by rw [hd]; exact h1, by dsimp only [lNode]; rw [hM_lid_d, hdep]; omega,
                  by dsimp only [lNode]; rw [hM_lid_d, hdep, hw]; congr 1; omega⟩
            · dsimp only [lNode]; rw [hM_lid_hi]; exact ht_r
            · intro l0 hl0 hl0t
              rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
              · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
              · have hl0_r := hB'.hRange l0 hl0B
                have hl0_d := hB'.hDepthGe l0 hl0B
                exact ⟨fun ⟨a, _⟩ => by dsimp only [lNode] at a; omega,
                       fun _ _ => by dsimp only [lNode]; rw [hM_lid_d]; omega⟩
              · exact ⟨fun _ => by dsimp only [lNode]; rw [hM_lid_hi]; exact ht_r,
                       fun _ hnot => False.elim (hnot ⟨Nat.le_refl _, by dsimp only [lNode]; rw [hM_lid_hi]; omega⟩)⟩
        · rcases hws3_new e he3 with heB | ⟨hdst, hw, s, hs, _, hsdep, hstag⟩
          · rcases hB'.hWires e heB with
              ⟨dnd, hdnd, hdt, hs, hd, hw⟩ | ⟨l1, hl1, er, her, hlt, hert, hs, hd, hw⟩ |
              ⟨s, hs, hsep, hw, t, ht, htd⟩ | ⟨l1, hl1, t, ht, hlt, hsrc, hdst, htin, hsc⟩
            · exact Or.inl ⟨dnd, (hns_mem dnd).mpr (Or.inr (Or.inl hdnd)), hdt, hs, hd, hw⟩
            · exact Or.inr (Or.inl ⟨l1, (hns_mem l1).mpr (Or.inr (Or.inl hl1)), er, (hns_mem er).mpr (Or.inr (Or.inl her)), hlt, hert, hs, hd, hw⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨s, (hns_mem s).mpr (Or.inr (Or.inl hs)), hsep, hw, t, (hns_mem t).mpr (Or.inr (Or.inl ht)), htd⟩))
            · refine Or.inr (Or.inr (Or.inr ⟨l1, (hns_mem l1).mpr (Or.inr (Or.inl hl1)), t, (hns_mem t).mpr (Or.inr (Or.inl ht)), hlt, hsrc, hdst, htin, ?_⟩))
              intro l0 hl0 hl0t
              rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
              · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
              · exact hsc l0 hl0B hl0t
              · have hl1_r := hB'.hRange l1 hl1; have ht_r := hB'.hRange t ht
                dsimp only [M, lNode]; rw [if_pos rfl]
                exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ hnot => False.elim (hnot ⟨by omega, by omega⟩)⟩
          · refine Or.inr (Or.inr (Or.inl ⟨s, (hns_mem s).mpr (Or.inr (Or.inl hs)), hstag, hw, lNode, (hns_mem lNode).mpr (Or.inr (Or.inr rfl)), Or.inr ⟨rfl, hdst, ?_⟩⟩))
            have hs_r := hB.hRange s hs
            dsimp only [M, lNode]; rw [if_neg (by omega), if_pos hs_r.2, if_pos rfl, hsdep]
      · -- `hLamBodyDepth`
        intro l0 hl0 hl0t
        rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
        · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
        · obtain ⟨h1, h2, h3⟩ := hB'.hLamBodyDepth l0 hl0B hl0t
          refine ⟨h1, by omega, fun x hx hx1 hx2 => ?_⟩
          rcases (hns_mem x).mp hx with hxS | hxB | rfl
          · have := (hnsS_bnd x hxS).1; omega
          · exact h3 x hxB hx1 hx2
          · have := (hB'.hRange l0 hl0B).1; dsimp only [lNode] at hx1; omega
        · dsimp only [M, lNode]; rw [if_pos rfl]
          refine ⟨by omega, Nat.le_refl _, fun x hx hx1 _ => ?_⟩
          rcases (hns_mem x).mp hx with hxS | hxB | rfl
          · have := (hnsS_bnd x hxS).1; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]; exact Nat.le_refl _
          · have hxr := hB'.hRange x hxB; have hxd := hB'.hDepthGe x hxB
            rw [if_pos rfl]; dsimp only [M] at hxd; exact hxd
          · dsimp only [lNode] at hx1; omega
      · -- `hPlugNest`
        intro e he s hs t ht hsep hdep l0 hl0 hl0t hne
        -- Any wire `e ∈ wsS` has `src` on `lid.p1` or `dupNeg`, NEVER `lam.p0`/`app.p2`!
        have he3 : e ∈ ws3 := by
          rcases List.mem_append.mp he with heS | he3
          · exfalso
            rcases hwsS_cls e heS with ⟨dnd, hdnd, hdndt, hs1, _, _⟩ | ⟨_, _, _, hs1, _, _⟩ | ⟨_, _, hsrc_u, _, _⟩
            · have hnd_r := hnsS_bnd dnd hdnd
              dsimp only [M] at hs1; rw [if_neg (by omega)] at hs1
              split at hs1 <;> rcases hsep with ⟨hst, hs2⟩ | ⟨hst, hs2⟩ <;> (rw [hs1] at hs2; try simp at hs2)
              obtain ⟨dp, hdp, hdpid, hdpt⟩ := hnsS_dup_ex (dnd.id - 1 - mid) (by
                rcases hnsS_tag dnd hdnd with ⟨_, _, hltm⟩ | hert
                · omega
                · rw [hert] at hdndt; cases hdndt)
              have h1 : s = dp := hns_nodup s hs dp ((hns_mem dp).mpr (Or.inl hdp)) (by omega)
              rw [h1, hdpt] at hst; cases hst
            · rcases hsep with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> (rw [hs1] at hs2; simp at hs2)
            · rcases hsrc_u with ⟨_, hs1⟩ | ⟨j, hj, hs1⟩ | ⟨hp, hs1⟩
              · rcases hsep with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> (rw [hs1] at hs2; simp at hs2)
              · rcases hsep with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> (rw [hs1] at hs2; simp at hs2)
              · rcases hsep with ⟨_, hs2⟩ | ⟨hst, hs2⟩ <;> (rw [hs1] at hs2; try simp at hs2)
                obtain ⟨dp, hdp, hdpid, hdpt⟩ := hnsS_dup_ex (mLen - 1) (by omega)
                have h1 : s = dp := hns_nodup s hs dp ((hns_mem dp).mpr (Or.inl hdp)) (by omega)
                rw [h1, hdpt] at hst; cases hst
          · exact he3
        rcases hws3_new e he3 with heB | ⟨hdst, _, s', hs', hs'id, _, hstag⟩
        · have hsB : s ∈ nsB := by
            obtain ⟨⟨n1, _, h1, h2, h3⟩, _⟩ := hB'.hWireInRange e heB
            have hsid : s.id = n1 := by rcases hsep with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h1] at h; injection h with hi; exact hi.symm)
            rcases (hns_mem s).mp hs with hS | hB1 | rfl
            · have := (hnsS_bnd s hS).1; omega
            · exact hB1
            · dsimp only [lNode] at hsid; omega
          have htB : t ∈ nsB := by
            obtain ⟨_, ⟨n2, _, h1, h2, h3⟩⟩ := hB'.hWireInRange e heB
            have htid : t.id = n2 := by rcases hdep with h | h | h <;> (rw [h1] at h; injection h with hi; exact hi.symm)
            rcases (hns_mem t).mp ht with hS | hB1 | rfl
            · have := (hnsS_bnd t hS).1; omega
            · exact hB1
            · dsimp only [lNode] at htid; omega
          rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
          · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
          · exact hB'.hPlugNest e heB s hsB t htB hsep hdep l0 hl0B hl0t hne
          · have hs_r := hB'.hRange s hsB; have ht_r := hB'.hRange t htB
            dsimp only [M, lNode]; rw [if_pos rfl]
            exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
        · have hsid : s.id = lid + 1 := by
            rcases hsep with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hstag with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h1] at h2; injection h2 with hi; exact hi.trans hs'id)
          have htid : t.id = lid := by rcases hdep with h | h | h <;> (rw [hdst] at h; injection h with hi; exact hi.symm)
          have hs'_lt := (hB'.hRange s' hs').2
          rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
          · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
          · have hl0_r := hB'.hRange l0 hl0B
            constructor <;> (intro ⟨a, _⟩; omega)
          · dsimp only [M, lNode]; rw [if_pos rfl]
            exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
      · -- `hLamPlugOut`
        intro e he l0 hl0 t ht hl0t hs hd
        have he3 : e ∈ ws3 := by
          rcases List.mem_append.mp he with heS | he3
          · exfalso
            rcases hwsS_cls e heS with ⟨dnd, hdnd, _, hs1, _, _⟩ | ⟨_, _, _, hs1, _, _⟩ | ⟨_, _, hsrc_u, _, _⟩
            · dsimp only [M] at hs1; rw [if_neg (by have := (hnsS_bnd dnd hdnd).1; omega)] at hs1
              split at hs1 <;> (rw [hs1] at hs; simp at hs)
            · rw [hs1] at hs; simp at hs
            · rcases hsrc_u with ⟨_, hs1⟩ | ⟨_, _, hs1⟩ | ⟨_, hs1⟩ <;> (rw [hs1] at hs; simp at hs)
          · exact he3
        rcases hws3_new e he3 with heB | ⟨hdst, _, s', hs', hs'id, _, hstag⟩
        · have hl0B : l0 ∈ nsB := by
            obtain ⟨⟨n1, _, h1, h2, h3⟩, _⟩ := hB'.hWireInRange e heB
            rw [hs] at h1; injection h1 with hid
            rcases (hns_mem l0).mp hl0 with hS | hB1 | rfl
            · have := (hnsS_bnd l0 hS).1; omega
            · exact hB1
            · dsimp only [lNode] at hid; omega
          have htB : t ∈ nsB := by
            obtain ⟨_, ⟨n2, _, h1, h2, h3⟩⟩ := hB'.hWireInRange e heB
            have htid : t.id = n2 := by rcases hd with h | h | h <;> (rw [h1] at h; injection h with hi; exact hi.symm)
            rcases (hns_mem t).mp ht with hS | hB1 | rfl
            · have := (hnsS_bnd t hS).1; omega
            · exact hB1
            · dsimp only [lNode] at htid; omega
          exact hB'.hLamPlugOut e heB l0 hl0B t htB hl0t hs hd
        · have hl0id : l0.id = lid + 1 := by
            rcases hstag with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [hs] at h2; injection h2 with hi; exact hi.trans hs'id)
          have htid : t.id = lid := by rcases hd with h | h | h <;> (rw [hdst] at h; injection h with hi; exact hi.symm)
          intro ⟨a, _⟩; omega
      · -- `hDupInLam`
        intro dnd hdnd hdt
        rcases (hns_mem dnd).mp hdnd with hS | hB1 | rfl
        · obtain ⟨hlo, hhi⟩ := hnsS_bnd dnd hS
          dsimp only [M]; rw [if_neg (by omega), if_pos rfl]; exact ⟨by omega, hhi⟩
        · exact hB'.hDupInLam dnd hB1 hdt
        · cases hdt
      · -- `hSpineWireEx`
        intro dnd hdnd hdt
        rcases (hns_mem dnd).mp hdnd with hS | hB1 | rfl
        · obtain ⟨e, he, hs, hd⟩ := hwsS_sp_ex dnd hS hdt
          exact ⟨e, List.mem_append.mpr (Or.inl he), hs, hd⟩
        · obtain ⟨e, he, hs, hd⟩ := hB'.hSpineWireEx dnd hB1 hdt
          exact ⟨e, List.mem_append.mpr (Or.inr (hws3_sub e he)), hs, hd⟩
        · cases hdt
      · -- `hEraSpec`
        intro l1 hl1 er her e he hl1t hert hs hd
        rcases List.mem_append.mp he with heS | he3
        · have hl1_eq : l1.id = lid := by
            rcases (hns_mem er).mp her with herS | herB | rfl
            · have := hwsS_era_spec er herS hert e heS hd; rw [hs] at this; injection this
            · exfalso
              have her_r := hB'.hRange er herB
              rcases hwsS_cls e heS with ⟨dnd, hdnd, _, _, hd1, _⟩ | ⟨er', her', _, _, hd1, _⟩ | ⟨u, hu, _, hd1, _⟩
              · rw [hd] at hd1; injection hd1 with hi'; have := (hnsS_bnd dnd hdnd).1; omega
              · rw [hd] at hd1; injection hd1 with hi'; have := (hnsS_bnd er' her').1; omega
              · obtain ⟨_, t, ht, htd⟩ := hBoundSpec u hu
                rw [hd] at hd1
                rcases htd with ⟨htt, h1 | h1, _⟩ | ⟨htt, h1, _⟩ <;> (rw [h1] at hd1; try simp at hd1)
                have ht_ns : t ∈ ns := by rcases List.mem_cons.mp ht with rfl | htB; exact (hns_mem lNode).mpr (Or.inr (Or.inr rfl)); exact (hns_mem t).mpr (Or.inr (Or.inl htB))
                have := hns_nodup er her t ht_ns hd1; rw [this, htt] at hert; cases hert
            · cases hert
          have herS : er ∈ nsS := by
            rcases (hns_mem er).mp her with hS | hB1 | rfl
            · exact hS
            · exfalso
              have her_r := hB'.hRange er hB1
              rcases hwsS_cls e heS with ⟨dnd, hdnd, _, _, hd1, _⟩ | ⟨er', her', _, _, hd1, _⟩ | ⟨u, hu, _, hd1, _⟩
              · rw [hd] at hd1; injection hd1 with hi'; have := (hnsS_bnd dnd hdnd).1; omega
              · rw [hd] at hd1; injection hd1 with hi'; have := (hnsS_bnd er' her').1; omega
              · obtain ⟨_, t, ht, htd⟩ := hBoundSpec u hu; rw [hd] at hd1
                rcases htd with ⟨htt, h1 | h1, _⟩ | ⟨htt, h1, _⟩ <;> (rw [h1] at hd1; try simp at hd1)
                have ht_ns : t ∈ ns := by rcases List.mem_cons.mp ht with rfl | htB; exact (hns_mem lNode).mpr (Or.inr (Or.inr rfl)); exact (hns_mem t).mpr (Or.inr (Or.inl htB))
                have := hns_nodup er her t ht_ns hd1; rw [this, htt] at hert; cases hert
            · cases hert
          obtain ⟨her_lo, her_hi⟩ := hnsS_bnd er herS
          refine ⟨by dsimp only [M]; rw [if_neg (by omega), if_neg (by omega), if_pos hl1_eq], fun l0 hl0 hl0t => ?_⟩
          rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
          · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
          · have hl0_r := hB'.hRange l0 hl0B; have hl0_hi := (hB'.hLamBodyDepth l0 hl0B hl0t).2.1
            constructor <;> (intro ⟨a, b⟩; omega)
          · dsimp only [M, lNode]; rw [if_pos rfl]
            exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, her_hi⟩⟩
        · rcases hws3_new e he3 with heB | ⟨hdst, _, _, _, _, _, _⟩
          · have hl1B : l1 ∈ nsB := by
              obtain ⟨⟨n1, _, h1, h2, h3⟩, _⟩ := hB'.hWireInRange e heB
              rw [hs] at h1; injection h1 with hid
              rcases (hns_mem l1).mp hl1 with hS | hB1 | rfl
              · have := (hnsS_bnd l1 hS).1; omega
              · exact hB1
              · dsimp only [lNode] at hid; omega
            have herB : er ∈ nsB := by
              obtain ⟨_, ⟨n2, _, h1, h2, h3⟩⟩ := hB'.hWireInRange e heB
              rw [hd] at h1; injection h1 with hid
              rcases (hns_mem er).mp her with hS | hB1 | rfl
              · have := (hnsS_bnd er hS).1; omega
              · exact hB1
              · dsimp only [lNode] at hid; omega
            obtain ⟨hdep, hin⟩ := hB'.hEraSpec l1 hl1B er herB e heB hl1t hert hs hd
            refine ⟨hdep, fun l0 hl0 hl0t => ?_⟩
            rcases (hns_mem l0).mp hl0 with hl0S | hl0B | rfl
            · rcases hnsS_tag l0 hl0S with ⟨h1, _, _⟩ | h1 <;> (rw [h1] at hl0t; cases hl0t)
            · exact hin l0 hl0B hl0t
            · have hl1_r := hB'.hRange l1 hl1B; have her_r := hB'.hRange er herB
              dsimp only [M, lNode]; rw [if_pos rfl]
              exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
          · rw [hd] at hdst; simp at hdst
      · -- `hPlugSpec` (`plug = .port (.node lid .p0) idW`)!
        refine ⟨rfl, ?_, lNode, (hns_mem lNode).mpr (Or.inr (Or.inr rfl)), rfl, by dsimp only [M, lNode]; rw [if_pos rfl], Or.inl ⟨rfl, rfl⟩⟩
        intro e he hseq
        rcases List.mem_append.mp he with heS | he3
        · rcases hwsS_cls e heS with ⟨dnd, hdnd, _, hs1, _, _⟩ | ⟨_, _, _, hs1, _, _⟩ | ⟨_, _, hsrc_u, _, _⟩
          · dsimp only [M] at hs1; rw [if_neg (by have := (hnsS_bnd dnd hdnd).1; omega)] at hs1
            split at hs1 <;> (rw [hs1] at hseq; simp at hseq)
          · rw [hs1] at hseq; simp at hseq
          · rcases hsrc_u with ⟨_, hs1⟩ | ⟨_, _, hs1⟩ | ⟨_, hs1⟩ <;> (rw [hs1] at hseq; simp at hseq)
        · rcases hws3_new e he3 with heB | ⟨_, _, s, hs, hsid, _, ⟨_, h1⟩ | ⟨_, h1⟩⟩
          · obtain ⟨⟨n1, _, h4, h5, _⟩, _⟩ := hB.hWireInRange e heB; rw [h4] at hseq; injection hseq with hi'; omega
          · rw [h1] at hseq; injection hseq with hi'; omega
          · rw [h1] at hseq; simp at hseq
      · -- `hEnvSpec` on `freeEnv`!
        intro f hf
        obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hf
        split at hfa <;> cases hfa
        obtain ⟨hndst3, t, ht, htd⟩ := hEnvWB_spec a ha
        rw [hM_depth_eq t ht] at htd
        have ht_ns : t ∈ ns := by rcases List.mem_cons.mp ht with rfl | htB; exact (hns_mem lNode).mpr (Or.inr (Or.inr rfl)); exact (hns_mem t).mpr (Or.inr (Or.inl htB))
        refine ⟨fun e he => ?_, t, ht_ns, ?_⟩
        · rcases List.mem_append.mp he with heS | he3
          · exact hwsS_dst_ne_free e heS (a.1 - 1, a.2.1, a.2.2 + 1) hf
          · exact hndst3 e he3
        · rcases htd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact Or.inl ⟨h1, h2, by dsimp only; omega⟩
          · exact Or.inr ⟨h1, h2, by dsimp only; omega⟩
  | app fn arg ih1 ih2 =>
    intro d st
    let aid := st.nextId
    let aNode : FamNode := ⟨aid, .negTag .app, 0, CurvePt.const PReal.one, []⟩
    let st1 := (st.addNode (.negTag .app) 0 []).1
    have hst1_nid : st1.nextId = aid + 1 := rfl
    obtain ⟨ns1, ws1, M1, hns1_eq, hws1_eq, h1⟩ := ih1 d st1
    rcases hrec1 : compileAlgRec (A := famShiftAlg X_fam) fn st1 with ⟨fnPlug, fnEnv, st2⟩
    rw [hrec1] at hns1_eq hws1_eq h1; dsimp only at hns1_eq hws1_eq h1
    let mid := st2.nextId
    obtain ⟨ns2, ws2, M2, hns2_eq, hws2_eq, h2⟩ := ih2 d st2
    rcases hrec2 : compileAlgRec (A := famShiftAlg X_fam) arg st2 with ⟨argPlug, argEnv, st3⟩
    rw [hrec2] at hns2_eq hws2_eq h2; dsimp only at hns2_eq hws2_eq h2
    let hi := st3.nextId
    have hlo_mid : aid + 1 ≤ mid := h1.hlo_le
    have hmid_hi : mid ≤ hi := h2.hlo_le
    let M : CompileMeta := {
      ndDepth   := fun x => if x = aid then d else if x < mid then M1.ndDepth x else M2.ndDepth x
      lamHi     := fun x => if x < mid then M1.lamHi x else M2.lamHi x
      dupBinder := fun x => if x < mid then M1.dupBinder x else M2.dupBinder x
      dupIdx    := fun x => if x < mid then M1.dupIdx x else M2.dupIdx x
      dupParent := fun x => if x < mid then M1.dupParent x else M2.dupParent x
      dupLen    := fun x => if x < mid then M1.dupLen x else M2.dupLen x
      dupAt     := fun x j => if x < mid then M1.dupAt x j else M2.dupAt x j
    }
    have h1' : SubCert X_fam d (aid + 1) mid ns1 ws1 fnPlug fnEnv M := by
      apply subCert_meta_congr h1; intro nid hlo hhi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> dsimp only [M]
      · rw [if_neg (by omega), if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
      · rw [if_pos hhi]
    have h2' : SubCert X_fam d mid hi ns2 ws2 argPlug argEnv M := by
      apply subCert_meta_congr h2; intro nid hlo hhi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> dsimp only [M]
      · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
    -- Wire `fnPlug` to `aid.p0` (`step4`) and `argPlug` to `aid.p1` (`step5`)!
    let step4 := match (generalizing := false) fnPlug with
      | .port ep w => (fnEnv, st3.addWire ep (.node aid .p0) w)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let env1 := step4.1; let st4 := step4.2
    let step5 := match (generalizing := false) argPlug with
      | .port ep w => (argEnv, st4.addWire ep (.node aid .p1) w)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    let env2 := step5.1; let st5 := step5.2
    let ns := ns2 ++ ns1 ++ [aNode]
    have hns_mem : ∀ nd, nd ∈ ns ↔ nd ∈ ns2 ∨ nd ∈ ns1 ∨ nd = aNode := by
      intro nd; simp only [ns, List.mem_append, List.mem_singleton, or_assoc]
    have hns_range : ∀ nd ∈ ns, aid ≤ nd.id ∧ nd.id < hi := by
      intro nd hnd; rcases (hns_mem nd).mp hnd with hB2 | hB1 | rfl
      · obtain ⟨a, b⟩ := h2'.hRange nd hB2; exact ⟨by omega, b⟩
      · obtain ⟨a, b⟩ := h1'.hRange nd hB1; exact ⟨by omega, by omega⟩
      · exact ⟨Nat.le_refl _, by dsimp only [aNode]; omega⟩
    have hns_nodup : ∀ u ∈ ns, ∀ v ∈ ns, u.id = v.id → u = v := by
      intro u hu v hv huv
      rcases (hns_mem u).mp hu with hu2 | hu1 | rfl <;> rcases (hns_mem v).mp hv with hv2 | hv1 | rfl
      · exact h2'.hNodup u hu2 v hv2 huv
      · have := (h2'.hRange u hu2).1; have := (h1'.hRange v hv1).2; omega
      · have := (h2'.hRange u hu2).1; dsimp only [aNode] at huv; omega
      · have := (h1'.hRange u hu1).2; have := (h2'.hRange v hv2).1; omega
      · exact h1'.hNodup u hu1 v hv1 huv
      · have := (h1'.hRange u hu1).1; dsimp only [aNode] at huv; omega
      · have := (h2'.hRange v hv2).1; dsimp only [aNode] at huv; omega
      · have := (h1'.hRange v hv1).1; dsimp only [aNode] at huv; omega
      · rfl
    have hst5_nid : st5.nextId = hi := by dsimp only [st5, step5, st4, step4]; cases fnPlug <;> cases argPlug <;> rfl
    have hst5_ns : st5.nodes.map algNodeToFam = ns ++ st.nodes.map algNodeToFam := by
      have h3ns : st3.nodes.map algNodeToFam = ns ++ st.nodes.map algNodeToFam := by
        rw [hns2_eq, hns1_eq]; simp [ns, aNode, aid, st1, AlgCompileState.addNode, algNodeToFam, famShiftAlg, List.append_assoc]
      dsimp only [st5, step5, st4, step4]; cases fnPlug <;> cases argPlug <;> exact h3ns
    let wOpt1 : List FamWire := optPlugWire (.node aid .p0) fnPlug
    let wOpt2 : List FamWire := optPlugWire (.node aid .p1) argPlug
    let ws := wOpt2 ++ wOpt1 ++ ws2 ++ ws1
    have hst5_ws : st5.wires.map algWireToFam = ws ++ st.wires.map algWireToFam := by
      have h3ws : st3.wires.map algWireToFam = (ws2 ++ ws1) ++ st.wires.map algWireToFam := by
        rw [hws2_eq, hws1_eq, List.append_assoc]; rfl
      dsimp only [st5, step5, st4, step4, ws, wOpt2, wOpt1, optPlugWire]
      cases fnPlug <;> cases argPlug <;> simp [AlgCompileState.addWire, algWireToFam, h3ws, List.append_assoc]
    have hwo1_spec : ∀ e ∈ wOpt1, e.dst = .node aid .p0 ∧ e.weight = HomeoFam.idFam ∧
        (∀ e' ∈ ws1, e'.src ≠ e.src) ∧
        ∃ s ∈ ns1, s.id = aid + 1 ∧ M.ndDepth s.id = d ∧
          ((s.tag = .posTag .lam ∧ e.src = .node s.id .p0) ∨ (s.tag = .negTag .app ∧ e.src = .node s.id .p2)) := by
      intro e he; have hp1 := h1'.hPlugSpec; dsimp only [wOpt1, optPlugWire] at he
      cases hfp : fnPlug with
      | var _ => rw [hfp] at he; cases he
      | port ep w =>
        rw [hfp] at he hp1; rcases List.mem_singleton.mp he with rfl
        obtain ⟨hw, hne, s, hs, hsid, hsdep, hstag⟩ := hp1
        exact ⟨rfl, hw, hne, s, hs, hsid, hsdep, hstag⟩
    have hwo2_spec : ∀ e ∈ wOpt2, e.dst = .node aid .p1 ∧ e.weight = HomeoFam.idFam ∧
        (∀ e' ∈ ws2, e'.src ≠ e.src) ∧
        ∃ s ∈ ns2, s.id = mid ∧ M.ndDepth s.id = d ∧
          ((s.tag = .posTag .lam ∧ e.src = .node s.id .p0) ∨ (s.tag = .negTag .app ∧ e.src = .node s.id .p2)) := by
      intro e he; have hp2 := h2'.hPlugSpec; dsimp only [wOpt2, optPlugWire] at he
      cases hap : argPlug with
      | var _ => rw [hap] at he; cases he
      | port ep w =>
        rw [hap] at he hp2; rcases List.mem_singleton.mp he with rfl
        obtain ⟨hw, hne, s, hs, hsid, hsdep, hstag⟩ := hp2
        exact ⟨rfl, hw, hne, s, hs, hsid, hsdep, hstag⟩
    have hws_mem : ∀ e, e ∈ ws ↔ e ∈ wOpt2 ∨ e ∈ wOpt1 ∨ e ∈ ws2 ∨ e ∈ ws1 := by
      intro e; simp only [ws, List.mem_append, or_assoc]
    have hws_src_range : ∀ e, (e ∈ wOpt1 ∨ e ∈ ws1 → ∃ nid sl, e.src = .node nid sl ∧ aid + 1 ≤ nid ∧ nid < mid) ∧
                              (e ∈ wOpt2 ∨ e ∈ ws2 → ∃ nid sl, e.src = .node nid sl ∧ mid ≤ nid ∧ nid < hi) := by
      intro e; constructor
      · rintro (h | h)
        · obtain ⟨_, _, _, s, hs, _, _, ⟨_, hs1⟩ | ⟨_, hs1⟩⟩ := hwo1_spec e h
          · exact ⟨s.id, .p0, hs1, (h1'.hRange s hs).1, (h1'.hRange s hs).2⟩
          · exact ⟨s.id, .p2, hs1, (h1'.hRange s hs).1, (h1'.hRange s hs).2⟩
        · exact (h1'.hWireInRange e h).1
      · rintro (h | h)
        · obtain ⟨_, _, _, s, hs, _, _, ⟨_, hs1⟩ | ⟨_, hs1⟩⟩ := hwo2_spec e h
          · exact ⟨s.id, .p0, hs1, (h2'.hRange s hs).1, (h2'.hRange s hs).2⟩
          · exact ⟨s.id, .p2, hs1, (h2'.hRange s hs).1, (h2'.hRange s hs).2⟩
        · exact (h2'.hWireInRange e h).1
    have hws_dst_ne : ∀ e1 e2,
        (e1 ∈ wOpt2 → e2 ∈ wOpt1 → e1.dst ≠ e2.dst) ∧
        (e1 ∈ wOpt2 → e2 ∈ ws2 → e1.dst ≠ e2.dst) ∧
        (e1 ∈ wOpt2 → e2 ∈ ws1 → e1.dst ≠ e2.dst) ∧
        (e1 ∈ wOpt1 → e2 ∈ ws2 → e1.dst ≠ e2.dst) ∧
        (e1 ∈ wOpt1 → e2 ∈ ws1 → e1.dst ≠ e2.dst) ∧
        (e1 ∈ ws2 → e2 ∈ ws1 → e1.dst ≠ e2.dst) := by
      intro e1 e2
      refine ⟨fun h1 h2 heq => ?_, fun h1 h2 heq => ?_, fun h1 h2 heq => ?_, fun h1 h2 heq => ?_, fun h1 h2 heq => ?_, fun h1 h2 heq => ?_⟩
      · rw [(hwo2_spec e1 h1).1, (hwo1_spec e2 h2).1] at heq; simp at heq
      · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h2'.hWireInRange e2 h2; rw [(hwo2_spec e1 h1).1, h4] at heq; injection heq with hi'; omega
      · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h1'.hWireInRange e2 h2; rw [(hwo2_spec e1 h1).1, h4] at heq; injection heq with hi'; omega
      · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h2'.hWireInRange e2 h2; rw [(hwo1_spec e1 h1).1, h4] at heq; injection heq with hi'; omega
      · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h1'.hWireInRange e2 h2; rw [(hwo1_spec e1 h1).1, h4] at heq; injection heq with hi'; omega
      · obtain ⟨_, ⟨n1, _, h3, h4, _⟩⟩ := h2'.hWireInRange e1 h1; obtain ⟨_, ⟨n2, _, h5, _, h6⟩⟩ := h1'.hWireInRange e2 h2
        rw [h3, h5] at heq; injection heq with hi'; omega
    have hcomp_eq : compileAlgRec (A := famShiftAlg X_fam) (fn.app arg) st =
        (.port (.node aid .p2) HomeoFam.idFam, env1 ++ env2, st5) := by
      dsimp only [compileAlgRec]; rw [hrec1, hrec2]; dsimp only [AlgCompileState.addNode, famShiftAlg, env1, env2, st5, step5, st4, step4, aid]
      cases fnPlug <;> cases argPlug <;> rfl
    rw [hcomp_eq]; dsimp only
    refine ⟨ns, ws, M, hst5_ns, hst5_ws, ?_⟩
    rw [hst5_nid]
    refine ⟨by omega, hns_range, hns_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `hTagOnly`
      intro nd hnd; rcases (hns_mem nd).mp hnd with hB2 | hB1 | rfl
      · exact h2'.hTagOnly nd hB2
      · exact h1'.hTagOnly nd hB1
      · exact Or.inr (Or.inl rfl)
    · -- `hDepthGe`
      intro nd hnd; rcases (hns_mem nd).mp hnd with hB2 | hB1 | rfl
      · exact h2'.hDepthGe nd hB2
      · exact h1'.hDepthGe nd hB1
      · dsimp only [M, aNode]; rw [if_pos rfl]; exact Nat.le_refl _
    · -- `hDupSpec`
      intro nd hnd hdt; rcases (hns_mem nd).mp hnd with hB2 | hB1 | rfl
      · obtain ⟨bnd, hbnd, hbid, hbtag, hjlt, hdat, hdep, hpar, hin⟩ := h2'.hDupSpec nd hB2 hdt
        refine ⟨bnd, (hns_mem bnd).mpr (Or.inl hbnd), hbid, hbtag, hjlt, hdat, hdep, hpar, ?_⟩
        intro l0 hl0 hl0t; rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · exact hin l0 hl02 hl0t
        · have := (h1'.hLamBodyDepth l0 hl01 hl0t).2.1; have := (h2'.hRange nd hB2).1; have := (h2'.hRange bnd hbnd).1
          constructor <;> (intro ⟨_, b⟩; omega)
        · cases hl0t
      · obtain ⟨bnd, hbnd, hbid, hbtag, hjlt, hdat, hdep, hpar, hin⟩ := h1'.hDupSpec nd hB1 hdt
        refine ⟨bnd, (hns_mem bnd).mpr (Or.inr (Or.inl hbnd)), hbid, hbtag, hjlt, hdat, hdep, hpar, ?_⟩
        intro l0 hl0 hl0t; rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · have := (h2'.hRange l0 hl02).1; have := (h1'.hRange nd hB1).2; have := (h1'.hRange bnd hbnd).2
          constructor <;> (intro ⟨a, _⟩; omega)
        · exact hin l0 hl01 hl0t
        · cases hl0t
      · cases hdt
    · -- `hDupAt_spec`
      intro bnd hbnd hbtag j hj; rcases (hns_mem bnd).mp hbnd with hB2 | hB1 | rfl
      · obtain ⟨dnd, hdnd, h1, h2, h3, h4⟩ := h2'.hDupAt_spec bnd hB2 hbtag j hj
        exact ⟨dnd, (hns_mem dnd).mpr (Or.inl hdnd), h1, h2, h3, h4⟩
      · obtain ⟨dnd, hdnd, h1, h2, h3, h4⟩ := h1'.hDupAt_spec bnd hB1 hbtag j hj
        exact ⟨dnd, (hns_mem dnd).mpr (Or.inr (Or.inl hdnd)), h1, h2, h3, h4⟩
      · cases hbtag
    · -- `hSrcUniq`
      intro e1 h1e e2 h2e hseq
      have hdisj12 : ∀ a b, (a ∈ wOpt1 ∨ a ∈ ws1) → (b ∈ wOpt2 ∨ b ∈ ws2) → a.src ≠ b.src := by
        intro a b ha hb h; obtain ⟨n1, _, h3, _, h4⟩ := (hws_src_range a).1 ha; obtain ⟨n2, _, h5, h6, _⟩ := (hws_src_range b).2 hb
        rw [h3, h5] at h; injection h with hi'; omega
      rcases (hws_mem e1).mp h1e with h1a | h1b | h1c | h1d <;> rcases (hws_mem e2).mp h2e with h2a | h2b | h2c | h2d
      · dsimp only [wOpt2, optPlugWire] at h1a h2a; cases argPlug with | var _ => cases h1a | port _ _ => rw [List.mem_singleton.mp h1a, List.mem_singleton.mp h2a]
      · exact False.elim (hdisj12 e2 e1 (Or.inl h2b) (Or.inl h1a) hseq.symm)
      · exact False.elim ((hwo2_spec e1 h1a).2.2.1 e2 h2c hseq.symm)
      · exact False.elim (hdisj12 e2 e1 (Or.inr h2d) (Or.inl h1a) hseq.symm)
      · exact False.elim (hdisj12 e1 e2 (Or.inl h1b) (Or.inl h2a) hseq)
      · dsimp only [wOpt1, optPlugWire] at h1b h2b; cases fnPlug with | var _ => cases h1b | port _ _ => rw [List.mem_singleton.mp h1b, List.mem_singleton.mp h2b]
      · exact False.elim (hdisj12 e1 e2 (Or.inl h1b) (Or.inr h2c) hseq)
      · exact False.elim ((hwo1_spec e1 h1b).2.2.1 e2 h2d hseq.symm)
      · exact False.elim ((hwo2_spec e2 h2a).2.2.1 e1 h1c hseq)
      · exact False.elim (hdisj12 e2 e1 (Or.inl h2b) (Or.inr h1c) hseq.symm)
      · exact h2'.hSrcUniq e1 h1c e2 h2c hseq
      · exact False.elim (hdisj12 e2 e1 (Or.inr h2d) (Or.inr h1c) hseq.symm)
      · exact False.elim (hdisj12 e1 e2 (Or.inr h1d) (Or.inl h2a) hseq)
      · exact False.elim ((hwo1_spec e2 h2b).2.2.1 e1 h1d hseq)
      · exact False.elim (hdisj12 e1 e2 (Or.inr h1d) (Or.inr h2c) hseq)
      · exact h1'.hSrcUniq e1 h1d e2 h2d hseq
    · -- `hDstUniq`
      intro e1 h1e e2 h2e hdeq
      rcases (hws_mem e1).mp h1e with h1a | h1b | h1c | h1d <;> rcases (hws_mem e2).mp h2e with h2a | h2b | h2c | h2d
      · dsimp only [wOpt2, optPlugWire] at h1a h2a; cases argPlug with | var _ => cases h1a | port _ _ => rw [List.mem_singleton.mp h1a, List.mem_singleton.mp h2a]
      · exact False.elim ((hws_dst_ne e1 e2).1 h1a h2b hdeq)
      · exact False.elim ((hws_dst_ne e1 e2).2.1 h1a h2c hdeq)
      · exact False.elim ((hws_dst_ne e1 e2).2.2.1 h1a h2d hdeq)
      · exact False.elim ((hws_dst_ne e2 e1).1 h2a h1b hdeq.symm)
      · dsimp only [wOpt1, optPlugWire] at h1b h2b; cases fnPlug with | var _ => cases h1b | port _ _ => rw [List.mem_singleton.mp h1b, List.mem_singleton.mp h2b]
      · exact False.elim ((hws_dst_ne e1 e2).2.2.2.1 h1b h2c hdeq)
      · exact False.elim ((hws_dst_ne e1 e2).2.2.2.2.1 h1b h2d hdeq)
      · exact False.elim ((hws_dst_ne e2 e1).2.1 h2a h1c hdeq.symm)
      · exact False.elim ((hws_dst_ne e2 e1).2.2.2.1 h2b h1c hdeq.symm)
      · exact h2'.hDstUniq e1 h1c e2 h2c hdeq
      · exact False.elim ((hws_dst_ne e1 e2).2.2.2.2.2 h1c h2d hdeq)
      · exact False.elim ((hws_dst_ne e2 e1).2.2.1 h2a h1d hdeq.symm)
      · exact False.elim ((hws_dst_ne e2 e1).2.2.2.2.1 h2b h1d hdeq.symm)
      · exact False.elim ((hws_dst_ne e2 e1).2.2.2.2.2 h2c h1d hdeq.symm)
      · exact h1'.hDstUniq e1 h1d e2 h2d hdeq
    · -- `hWireInRange`
      intro e he; rcases (hws_mem e).mp he with ha | hb | hc | hd
      · obtain ⟨n1, s1, h1, h2, h3⟩ := (hws_src_range e).2 (Or.inl ha)
        exact ⟨⟨n1, s1, h1, by omega, h3⟩, ⟨aid, .p1, (hwo2_spec e ha).1, Nat.le_refl _, by omega⟩⟩
      · obtain ⟨n1, s1, h1, h2, h3⟩ := (hws_src_range e).1 (Or.inl hb)
        exact ⟨⟨n1, s1, h1, by omega, by omega⟩, ⟨aid, .p0, (hwo1_spec e hb).1, Nat.le_refl _, by omega⟩⟩
      · obtain ⟨⟨n1, s1, h1, h2, h3⟩, ⟨n2, s2, h4, h5, h6⟩⟩ := h2'.hWireInRange e hc
        exact ⟨⟨n1, s1, h1, by omega, h3⟩, ⟨n2, s2, h4, by omega, h6⟩⟩
      · obtain ⟨⟨n1, s1, h1, h2, h3⟩, ⟨n2, s2, h4, h5, h6⟩⟩ := h1'.hWireInRange e hd
        exact ⟨⟨n1, s1, h1, by omega, by omega⟩, ⟨n2, s2, h4, by omega, by omega⟩⟩
    · -- `hWires`
      intro e he; rcases (hws_mem e).mp he with ha | hb | hc | hd
      · obtain ⟨hdst, hw, _, s, hs, _, hsdep, hstag⟩ := hwo2_spec e ha
        exact Or.inr (Or.inr (Or.inl ⟨s, (hns_mem s).mpr (Or.inl hs), hstag, hw, aNode, (hns_mem aNode).mpr (Or.inr (Or.inr rfl)),
          Or.inl ⟨rfl, Or.inr hdst, by dsimp only [M, aNode]; rw [if_pos rfl]; exact hsdep⟩⟩))
      · obtain ⟨hdst, hw, _, s, hs, _, hsdep, hstag⟩ := hwo1_spec e hb
        exact Or.inr (Or.inr (Or.inl ⟨s, (hns_mem s).mpr (Or.inr (Or.inl hs)), hstag, hw, aNode, (hns_mem aNode).mpr (Or.inr (Or.inr rfl)),
          Or.inl ⟨rfl, Or.inl hdst, by dsimp only [M, aNode]; rw [if_pos rfl]; exact hsdep⟩⟩))
      · rcases h2'.hWires e hc with
          ⟨dnd, hdnd, hdt, hs, hd, hw⟩ | ⟨l1, hl1, er, her, hlt, hert, hs, hd, hw⟩ |
          ⟨s, hs, hsep, hw, t, ht, htd⟩ | ⟨l1, hl1, t, ht, hlt, hsrc, hdst, htin, hsc⟩
        · exact Or.inl ⟨dnd, (hns_mem dnd).mpr (Or.inl hdnd), hdt, hs, hd, hw⟩
        · exact Or.inr (Or.inl ⟨l1, (hns_mem l1).mpr (Or.inl hl1), er, (hns_mem er).mpr (Or.inl her), hlt, hert, hs, hd, hw⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨s, (hns_mem s).mpr (Or.inl hs), hsep, hw, t, (hns_mem t).mpr (Or.inl ht), htd⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨l1, (hns_mem l1).mpr (Or.inl hl1), t, (hns_mem t).mpr (Or.inl ht), hlt, hsrc, hdst, htin, ?_⟩))
          intro l0 hl0 hl0t; rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
          · exact hsc l0 hl02 hl0t
          · have := (h1'.hLamBodyDepth l0 hl01 hl0t).2.1; have := (h2'.hRange l1 hl1).1; have := (h2'.hRange t ht).1
            exact ⟨fun ⟨_, b⟩ => by omega, fun ⟨_, b⟩ _ => by omega⟩
          · cases hl0t
      · rcases h1'.hWires e hd with
          ⟨dnd, hdnd, hdt, hs, hd, hw⟩ | ⟨l1, hl1, er, her, hlt, hert, hs, hd, hw⟩ |
          ⟨s, hs, hsep, hw, t, ht, htd⟩ | ⟨l1, hl1, t, ht, hlt, hsrc, hdst, htin, hsc⟩
        · exact Or.inl ⟨dnd, (hns_mem dnd).mpr (Or.inr (Or.inl hdnd)), hdt, hs, hd, hw⟩
        · exact Or.inr (Or.inl ⟨l1, (hns_mem l1).mpr (Or.inr (Or.inl hl1)), er, (hns_mem er).mpr (Or.inr (Or.inl her)), hlt, hert, hs, hd, hw⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨s, (hns_mem s).mpr (Or.inr (Or.inl hs)), hsep, hw, t, (hns_mem t).mpr (Or.inr (Or.inl ht)), htd⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨l1, (hns_mem l1).mpr (Or.inr (Or.inl hl1)), t, (hns_mem t).mpr (Or.inr (Or.inl ht)), hlt, hsrc, hdst, htin, ?_⟩))
          intro l0 hl0 hl0t; rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
          · have := (h2'.hRange l0 hl02).1; have := (h1'.hRange l1 hl1).2; have := (h1'.hRange t ht).2
            exact ⟨fun ⟨a, _⟩ => by omega, fun ⟨a, _⟩ _ => by omega⟩
          · exact hsc l0 hl01 hl0t
          · cases hl0t
    · -- `hLamBodyDepth`
      intro l0 hl0 hl0t; rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
      · obtain ⟨h1a, h2a, h3a⟩ := h2'.hLamBodyDepth l0 hl02 hl0t
        refine ⟨h1a, h2a, fun x hx hx1 hx2 => ?_⟩
        rcases (hns_mem x).mp hx with hx2' | hx1' | rfl
        · exact h3a x hx2' hx1 hx2
        · have := (h2'.hRange l0 hl02).1; have := (h1'.hRange x hx1').2; omega
        · have := (h2'.hRange l0 hl02).1; dsimp only [aNode] at hx1; omega
      · obtain ⟨h1a, h2a, h3a⟩ := h1'.hLamBodyDepth l0 hl01 hl0t
        refine ⟨h1a, by omega, fun x hx hx1 hx2 => ?_⟩
        rcases (hns_mem x).mp hx with hx2' | hx1' | rfl
        · have := (h2'.hRange x hx2').1; omega
        · exact h3a x hx1' hx1 hx2
        · have := (h1'.hRange l0 hl01).1; dsimp only [aNode] at hx1; omega
      · cases hl0t
    · -- `hPlugNest`
      intro e he s hs t ht hsep hdep l0 hl0 hl0t hne
      rcases (hws_mem e).mp he with ha | hb | hc | hd
      · obtain ⟨hdst, _, _, s', hs', hs'id, _, hstag⟩ := hwo2_spec e ha
        have hsid : s.id = mid := by rcases hsep with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hstag with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h1] at h2; injection h2 with hi; exact hi.trans hs'id)
        have htid : t.id = aid := by rcases hdep with h | h | h <;> (rw [hdst] at h; injection h with hi; exact hi.symm)
        rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · have := (h2'.hRange l0 hl02).1; constructor <;> (intro ⟨a, _⟩; omega)
        · have := (h1'.hLamBodyDepth l0 hl01 hl0t).2.1; have := (h1'.hRange l0 hl01).1; constructor <;> (intro ⟨a, b⟩; omega)
        · cases hl0t
      · obtain ⟨hdst, _, _, s', hs', hs'id, _, hstag⟩ := hwo1_spec e hb
        have hsid : s.id = aid + 1 := by rcases hsep with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hstag with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h1] at h2; injection h2 with hi; exact hi.trans hs'id)
        have htid : t.id = aid := by rcases hdep with h | h | h <;> (rw [hdst] at h; injection h with hi; exact hi.symm)
        rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · have := (h2'.hRange l0 hl02).1; constructor <;> (intro ⟨a, _⟩; omega)
        · have := (h1'.hRange l0 hl01).1; constructor <;> (intro ⟨a, _⟩; omega)
        · cases hl0t
      · have hs2 : s ∈ ns2 := by
          obtain ⟨⟨n1, _, h1, h2, _⟩, _⟩ := h2'.hWireInRange e hc
          have hsid : s.id = n1 := by rcases hsep with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h1] at h; injection h with hi; exact hi.symm)
          rcases (hns_mem s).mp hs with hB2 | hB1 | rfl
          · exact hB2
          · have := (h1'.hRange s hB1).2; omega
          · dsimp only [aNode] at hsid; omega
        have ht2 : t ∈ ns2 := by
          obtain ⟨_, ⟨n2, _, h1, h2, _⟩⟩ := h2'.hWireInRange e hc
          have htid : t.id = n2 := by rcases hdep with h | h | h <;> (rw [h1] at h; injection h with hi; exact hi.symm)
          rcases (hns_mem t).mp ht with hB2 | hB1 | rfl
          · exact hB2
          · have := (h1'.hRange t hB1).2; omega
          · dsimp only [aNode] at htid; omega
        rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · exact h2'.hPlugNest e hc s hs2 t ht2 hsep hdep l0 hl02 hl0t hne
        · have := (h1'.hLamBodyDepth l0 hl01 hl0t).2.1; have := (h2'.hRange s hs2).1; have := (h2'.hRange t ht2).1
          constructor <;> (intro ⟨_, b⟩; omega)
        · cases hl0t
      · have hs1 : s ∈ ns1 := by
          obtain ⟨⟨n1, _, h1, h2, h3⟩, _⟩ := h1'.hWireInRange e hd
          have hsid : s.id = n1 := by rcases hsep with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h1] at h; injection h with hi; exact hi.symm)
          rcases (hns_mem s).mp hs with hB2 | hB1 | rfl
          · have := (h2'.hRange s hB2).1; omega
          · exact hB1
          · dsimp only [aNode] at hsid; omega
        have ht1 : t ∈ ns1 := by
          obtain ⟨_, ⟨n2, _, h1, h2, h3⟩⟩ := h1'.hWireInRange e hd
          have htid : t.id = n2 := by rcases hdep with h | h | h <;> (rw [h1] at h; injection h with hi; exact hi.symm)
          rcases (hns_mem t).mp ht with hB2 | hB1 | rfl
          · have := (h2'.hRange t hB2).1; omega
          · exact hB1
          · dsimp only [aNode] at htid; omega
        rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · have := (h2'.hRange l0 hl02).1; have := (h1'.hRange s hs1).2; have := (h1'.hRange t ht1).2
          constructor <;> (intro ⟨a, _⟩; omega)
        · exact h1'.hPlugNest e hd s hs1 t ht1 hsep hdep l0 hl01 hl0t hne
        · cases hl0t
    · -- `hLamPlugOut`
      intro e he l0 hl0 t ht hl0t hs hd
      rcases (hws_mem e).mp he with ha | hb | hc | hd1
      · obtain ⟨hdst, _, _, _, _, hs'id, _, hstag⟩ := hwo2_spec e ha
        have hl0id : l0.id = mid := by rcases hstag with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [hs] at h2; injection h2 with hi; exact hi.trans hs'id)
        have htid : t.id = aid := by rcases hd with h | h | h <;> (rw [hdst] at h; injection h with hi; exact hi.symm)
        intro ⟨a, _⟩; omega
      · obtain ⟨hdst, _, _, _, _, hs'id, _, hstag⟩ := hwo1_spec e hb
        have hl0id : l0.id = aid + 1 := by rcases hstag with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [hs] at h2; injection h2 with hi; exact hi.trans hs'id)
        have htid : t.id = aid := by rcases hd with h | h | h <;> (rw [hdst] at h; injection h with hi; exact hi.symm)
        intro ⟨a, _⟩; omega
      · have hl02 : l0 ∈ ns2 := by
          obtain ⟨⟨n1, _, h1, h2, _⟩, _⟩ := h2'.hWireInRange e hc; rw [hs] at h1; injection h1 with hi'
          rcases (hns_mem l0).mp hl0 with hB2 | hB1 | rfl
          · exact hB2
          · have := (h1'.hRange l0 hB1).2; omega
          · dsimp only [aNode] at hi'; omega
        have ht2 : t ∈ ns2 := by
          obtain ⟨_, ⟨n2, _, h1, h2, _⟩⟩ := h2'.hWireInRange e hc
          have htid : t.id = n2 := by rcases hd with h | h | h <;> (rw [h1] at h; injection h with hi; exact hi.symm)
          rcases (hns_mem t).mp ht with hB2 | hB1 | rfl
          · exact hB2
          · have := (h1'.hRange t hB1).2; omega
          · dsimp only [aNode] at htid; omega
        exact h2'.hLamPlugOut e hc l0 hl02 t ht2 hl0t hs hd
      · have hl01 : l0 ∈ ns1 := by
          obtain ⟨⟨n1, _, h1, h2, h3⟩, _⟩ := h1'.hWireInRange e hd1; rw [hs] at h1; injection h1 with hi'
          rcases (hns_mem l0).mp hl0 with hB2 | hB1 | rfl
          · have := (h2'.hRange l0 hB2).1; omega
          · exact hB1
          · dsimp only [aNode] at hi'; omega
        have ht1 : t ∈ ns1 := by
          obtain ⟨_, ⟨n2, _, h1, h2, h3⟩⟩ := h1'.hWireInRange e hd1
          have htid : t.id = n2 := by rcases hd with h | h | h <;> (rw [h1] at h; injection h with hi; exact hi.symm)
          rcases (hns_mem t).mp ht with hB2 | hB1 | rfl
          · have := (h2'.hRange t hB2).1; omega
          · exact hB1
          · dsimp only [aNode] at htid; omega
        exact h1'.hLamPlugOut e hd1 l0 hl01 t ht1 hl0t hs hd
    · -- `hDupInLam`
      intro dnd hdnd hdt; rcases (hns_mem dnd).mp hdnd with hB2 | hB1 | rfl
      · exact h2'.hDupInLam dnd hB2 hdt
      · exact h1'.hDupInLam dnd hB1 hdt
      · cases hdt
    · -- `hSpineWireEx`
      intro dnd hdnd hdt; rcases (hns_mem dnd).mp hdnd with hB2 | hB1 | rfl
      · obtain ⟨e, he, hs, hd⟩ := h2'.hSpineWireEx dnd hB2 hdt
        exact ⟨e, (hws_mem e).mpr (Or.inr (Or.inr (Or.inl he))), hs, hd⟩
      · obtain ⟨e, he, hs, hd⟩ := h1'.hSpineWireEx dnd hB1 hdt
        exact ⟨e, (hws_mem e).mpr (Or.inr (Or.inr (Or.inr he))), hs, hd⟩
      · cases hdt
    · -- `hEraSpec`
      intro l1 hl1 er her e he hl1t hert hs hd
      rcases (hws_mem e).mp he with ha | hb | hc | hd1
      · rw [(hwo2_spec e ha).1] at hd; simp at hd
      · rw [(hwo1_spec e hb).1] at hd; injection hd with hid
        have := hns_nodup er her aNode ((hns_mem aNode).mpr (Or.inr (Or.inr rfl))) hid.symm; rw [this] at hert; cases hert
      · have hl12 : l1 ∈ ns2 := by
          obtain ⟨⟨n1, _, h1, h2, _⟩, _⟩ := h2'.hWireInRange e hc; rw [hs] at h1; injection h1 with hi'
          rcases (hns_mem l1).mp hl1 with hB2 | hB1 | rfl; exact hB2; have := (h1'.hRange l1 hB1).2; omega; dsimp only [aNode] at hi'; omega
        have her2 : er ∈ ns2 := by
          obtain ⟨_, ⟨n2, _, h1, h2, _⟩⟩ := h2'.hWireInRange e hc; rw [hd] at h1; injection h1 with hi'
          rcases (hns_mem er).mp her with hB2 | hB1 | rfl; exact hB2; have := (h1'.hRange er hB1).2; omega; dsimp only [aNode] at hi'; omega
        obtain ⟨hdep, hin⟩ := h2'.hEraSpec l1 hl12 er her2 e hc hl1t hert hs hd
        refine ⟨hdep, fun l0 hl0 hl0t => ?_⟩
        rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · exact hin l0 hl02 hl0t
        · have := (h1'.hLamBodyDepth l0 hl01 hl0t).2.1; have := (h2'.hRange er her2).1; have := (h2'.hRange l1 hl12).1
          constructor <;> (intro ⟨_, b⟩; omega)
        · cases hl0t
      · have hl11 : l1 ∈ ns1 := by
          obtain ⟨⟨n1, _, h1, h2, h3⟩, _⟩ := h1'.hWireInRange e hd1; rw [hs] at h1; injection h1 with hi'
          rcases (hns_mem l1).mp hl1 with hB2 | hB1 | rfl; have := (h2'.hRange l1 hB2).1; omega; exact hB1; dsimp only [aNode] at hi'; omega
        have her1 : er ∈ ns1 := by
          obtain ⟨_, ⟨n2, _, h1, h2, h3⟩⟩ := h1'.hWireInRange e hd1; rw [hd] at h1; injection h1 with hi'
          rcases (hns_mem er).mp her with hB2 | hB1 | rfl; have := (h2'.hRange er hB2).1; omega; exact hB1; dsimp only [aNode] at hi'; omega
        obtain ⟨hdep, hin⟩ := h1'.hEraSpec l1 hl11 er her1 e hd1 hl1t hert hs hd
        refine ⟨hdep, fun l0 hl0 hl0t => ?_⟩
        rcases (hns_mem l0).mp hl0 with hl02 | hl01 | rfl
        · have := (h2'.hRange l0 hl02).1; have := (h1'.hRange er her1).2; have := (h1'.hRange l1 hl11).2
          constructor <;> (intro ⟨a, _⟩; omega)
        · exact hin l0 hl01 hl0t
        · cases hl0t
    · -- `hPlugSpec` (`plug = .port (.node aid .p2) idW`)!
      refine ⟨rfl, ?_, aNode, (hns_mem aNode).mpr (Or.inr (Or.inr rfl)), rfl, by dsimp only [M, aNode]; rw [if_pos rfl], Or.inr ⟨rfl, rfl⟩⟩
      intro e he hseq
      rcases (hws_mem e).mp he with ha | hb | hc | hd
      · obtain ⟨n1, _, h1, h2, _⟩ := (hws_src_range e).2 (Or.inl ha); rw [h1] at hseq; injection hseq with hi'; omega
      · obtain ⟨n1, _, h1, h2, _⟩ := (hws_src_range e).1 (Or.inl hb); rw [h1] at hseq; injection hseq with hi'; omega
      · obtain ⟨n1, _, h1, h2, _⟩ := (hws_src_range e).2 (Or.inr hc); rw [h1] at hseq; injection hseq with hi'; omega
      · obtain ⟨n1, _, h1, h2, _⟩ := (hws_src_range e).1 (Or.inr hd); rw [h1] at hseq; injection hseq with hi'; omega
    · -- `hEnvPW` on `env1 ++ env2`!
      have h1pw : env1.Pairwise (fun a b => a.2.1 ≠ b.2.1) := by
        dsimp only [env1, step4]; cases fnPlug with
        | port _ _ => exact h1'.hEnvPW
        | var _ =>
          refine List.Pairwise.cons (fun b hb heq => ?_) h1'.hEnvPW
          obtain ⟨_, t, ht, htd⟩ := h1'.hEnvSpec b hb; have := (h1'.hRange t ht).1
          dsimp only at heq
          rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at heq; injection heq with hi; omega)
      have h2pw : env2.Pairwise (fun a b => a.2.1 ≠ b.2.1) := by
        dsimp only [env2, step5]; cases argPlug with
        | port _ _ => exact h2'.hEnvPW
        | var _ =>
          refine List.Pairwise.cons (fun b hb heq => ?_) h2'.hEnvPW
          obtain ⟨_, t, ht, htd⟩ := h2'.hEnvSpec b hb; have := (h2'.hRange t ht).1
          dsimp only at heq
          rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at heq; injection heq with hi; omega)
      refine pairwise_append_of_disjoint h1pw h2pw fun a ha b hb heq => ?_
      have ha_loc : a.2.1 = .node aid .p0 ∨ ∃ t ∈ ns1, (a.2.1 = .node t.id .p0 ∨ a.2.1 = .node t.id .p1 ∨ a.2.1 = .node t.id .p2) := by
        dsimp only [env1, step4] at ha; cases fnPlug with
        | port _ _ =>
          obtain ⟨_, t, ht, ⟨_, h | h, _⟩ | ⟨_, h, _⟩⟩ := h1'.hEnvSpec a ha
          · exact Or.inr ⟨t, ht, Or.inl h⟩
          · exact Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩
          · exact Or.inr ⟨t, ht, Or.inr (Or.inr h)⟩
        | var _ =>
          rcases List.mem_cons.mp ha with rfl | ha1
          · exact Or.inl rfl
          · obtain ⟨_, t, ht, ⟨_, h | h, _⟩ | ⟨_, h, _⟩⟩ := h1'.hEnvSpec a ha1
            · exact Or.inr ⟨t, ht, Or.inl h⟩
            · exact Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩
            · exact Or.inr ⟨t, ht, Or.inr (Or.inr h)⟩
      have hb_loc : b.2.1 = .node aid .p1 ∨ ∃ t ∈ ns2, (b.2.1 = .node t.id .p0 ∨ b.2.1 = .node t.id .p1 ∨ b.2.1 = .node t.id .p2) := by
        dsimp only [env2, step5] at hb; cases argPlug with
        | port _ _ =>
          obtain ⟨_, t, ht, ⟨_, h | h, _⟩ | ⟨_, h, _⟩⟩ := h2'.hEnvSpec b hb
          · exact Or.inr ⟨t, ht, Or.inl h⟩
          · exact Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩
          · exact Or.inr ⟨t, ht, Or.inr (Or.inr h)⟩
        | var _ =>
          rcases List.mem_cons.mp hb with rfl | hb2
          · exact Or.inl rfl
          · obtain ⟨_, t, ht, ⟨_, h | h, _⟩ | ⟨_, h, _⟩⟩ := h2'.hEnvSpec b hb2
            · exact Or.inr ⟨t, ht, Or.inl h⟩
            · exact Or.inr ⟨t, ht, Or.inr (Or.inl h)⟩
            · exact Or.inr ⟨t, ht, Or.inr (Or.inr h)⟩
      rcases ha_loc with h1 | ⟨t1, ht1, h1 | h1 | h1⟩ <;> rcases hb_loc with h2 | ⟨t2, ht2, h2 | h2 | h2⟩ <;>
        (rw [h1, h2] at heq; try simp at heq)
      all_goals try (have := (h2'.hRange t2 ht2).1; omega)
      all_goals try (have := (h1'.hRange t1 ht1).1; omega)
      all_goals (have := (h1'.hRange t1 ht1).2; have := (h2'.hRange t2 ht2).1; omega)
    · -- `hEnvSpec` on `env1 ++ env2`!
      intro a ha
      rcases List.mem_append.mp ha with ha1 | ha2
      · have hcase1 : (a.2.1 = .node aid .p0 ∧ a.2.2 = 0 ∧ wOpt1 = []) ∨ a ∈ fnEnv := by
          dsimp only [env1, step4, wOpt1] at ha1 ⊢; cases hfp : fnPlug with
          | port _ _ => rw [hfp] at ha1; exact Or.inr ha1
          | var _ =>
            rw [hfp] at ha1; rcases List.mem_cons.mp ha1 with rfl | h1''; exact Or.inl ⟨rfl, rfl, rfl⟩; exact Or.inr h1''
        rcases hcase1 with ⟨hep, hk0, hwo1_nil⟩ | ha1'
        · refine ⟨fun e he hdeq => ?_, aNode, (hns_mem aNode).mpr (Or.inr (Or.inr rfl)), Or.inl ⟨rfl, Or.inl hep, by dsimp only [M, aNode]; rw [if_pos rfl, hk0]; omega⟩⟩
          rcases (hws_mem e).mp he with hA | hB | hC | hD
          · rw [(hwo2_spec e hA).1, hep] at hdeq; simp at hdeq
          · rw [hwo1_nil] at hB; cases hB
          · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h2'.hWireInRange e hC; rw [h4, hep] at hdeq; injection hdeq with hi'; omega
          · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h1'.hWireInRange e hD; rw [h4, hep] at hdeq; injection hdeq with hi'; omega
        · obtain ⟨hndst1, t, ht, htd⟩ := h1'.hEnvSpec a ha1'
          have ht_r := h1'.hRange t ht
          refine ⟨fun e he hdeq => ?_, t, (hns_mem t).mpr (Or.inr (Or.inl ht)), htd⟩
          rcases (hws_mem e).mp he with hA | hB | hC | hD
          · rw [(hwo2_spec e hA).1] at hdeq; rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at hdeq; injection hdeq with hi; omega)
          · rw [(hwo1_spec e hB).1] at hdeq; rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at hdeq; injection hdeq with hi; omega)
          · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h2'.hWireInRange e hC; rw [h4] at hdeq
            rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at hdeq; injection hdeq with hi; omega)
          · exact hndst1 e hD hdeq
      · have hcase2 : (a.2.1 = .node aid .p1 ∧ a.2.2 = 0 ∧ wOpt2 = []) ∨ a ∈ argEnv := by
          dsimp only [env2, step5, wOpt2] at ha2 ⊢; cases hap : argPlug with
          | port _ _ => rw [hap] at ha2; exact Or.inr ha2
          | var _ =>
            rw [hap] at ha2; rcases List.mem_cons.mp ha2 with rfl | h2''; exact Or.inl ⟨rfl, rfl, rfl⟩; exact Or.inr h2''
        rcases hcase2 with ⟨hep, hk0, hwo2_nil⟩ | ha2'
        · refine ⟨fun e he hdeq => ?_, aNode, (hns_mem aNode).mpr (Or.inr (Or.inr rfl)), Or.inl ⟨rfl, Or.inr hep, by dsimp only [M, aNode]; rw [if_pos rfl, hk0]; omega⟩⟩
          rcases (hws_mem e).mp he with hA | hB | hC | hD
          · rw [hwo2_nil] at hA; cases hA
          · rw [(hwo1_spec e hB).1, hep] at hdeq; simp at hdeq
          · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h2'.hWireInRange e hC; rw [h4, hep] at hdeq; injection hdeq with hi'; omega
          · obtain ⟨_, ⟨n2, _, h4, h5, _⟩⟩ := h1'.hWireInRange e hD; rw [h4, hep] at hdeq; injection hdeq with hi'; omega
        · obtain ⟨hndst2, t, ht, htd⟩ := h2'.hEnvSpec a ha2'
          have ht_r := h2'.hRange t ht
          refine ⟨fun e he hdeq => ?_, t, (hns_mem t).mpr (Or.inl ht), htd⟩
          rcases (hws_mem e).mp he with hA | hB | hC | hD
          · rw [(hwo2_spec e hA).1] at hdeq; rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at hdeq; injection hdeq with hi; omega)
          · rw [(hwo1_spec e hB).1] at hdeq; rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at hdeq; injection hdeq with hi; omega)
          · exact hndst2 e hC hdeq
          · obtain ⟨_, ⟨n2, _, h4, _, h6⟩⟩ := h1'.hWireInRange e hD; rw [h4] at hdeq
            rcases htd with ⟨_, h | h, _⟩ | ⟨_, h, _⟩ <;> (rw [h] at hdeq; injection hdeq with hi; omega)

/-- **Top-Level Initial-Net Certificate (`[机证]`)**:
    For EVERY closed UTLC term `ct : ClosedTerm` and EVERY homotopy `X_fam : HomeoFam`,
    `translateFam X_fam ct` satisfies `InitNetCert (translateFam X_fam ct) X_fam`! -/
theorem theorem_translateFam_initNetCert (X_fam : HomeoFam) (ct : ClosedTerm) :
    Nonempty (InitNetCert (translateFam X_fam ct) X_fam) := by
  let st0 : AlgCompileState (famShiftAlg X_fam) := ⟨[], [], 0, 1⟩
  obtain ⟨ns, ws, M, hns_eq, hws_eq, hSub⟩ := compileAlgRec_subCert X_fam ct.term 0 st0
  let res := compileAlgRec (A := famShiftAlg X_fam) ct.term st0
  have hns_nil : res.2.2.nodes.map algNodeToFam = ns := by rw [hns_eq]; exact List.append_nil ns
  have hws_nil : res.2.2.wires.map algWireToFam = ws := by rw [hws_eq]; exact List.append_nil ws
  have hwf_ns : ∀ nd ∈ ns, isCoreTag nd.tag := fun nd hnd => by
    rcases hSub.hTagOnly nd hnd with h | h | ⟨h, _⟩ | h <;> rw [h] <;> trivial
  have hhp := hSub.hPlugSpec
  cases hpl : res.1 with
  | var _ =>
    have hnet_ns : (translateFam X_fam ct).nodes = ns := by
      unfold translateFam translateAlg algNetToFamNet; dsimp only; rw [hpl]; exact hns_nil
    have hnet_ws : (translateFam X_fam ct).wires = ws := by
      unfold translateFam translateAlg algNetToFamNet; dsimp only; rw [hpl]; exact hws_nil
    have hnet_nid : (translateFam X_fam ct).nextId = res.2.2.nextId := by
      unfold translateFam translateAlg algNetToFamNet; dsimp only; rw [hpl]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, M.ndDepth, M.lamHi, M.dupBinder, M.dupIdx, M.dupParent, M.dupLen, M.dupAt,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals rw [hnet_ns] at *
    all_goals try rw [hnet_ws] at *
    all_goals try rw [hnet_nid] at *
    · exact hSub.hNodup
    · exact hwf_ns
    · intro u hu; exact (hSub.hRange u hu).2
    · exact hSub.hTagOnly
    · exact hSub.hDupSpec
    · exact hSub.hDupAt_spec
    · exact hSub.hSrcUniq
    · exact hSub.hDstUniq
    · intro e he
      rcases hSub.hWires e he with hA | hB | ⟨s, hs, hsep, hw, t, ht, htd⟩ | hD
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr (Or.inl ⟨s, hs, hsep, hw, Or.inr ⟨t, ht, htd⟩⟩))
      · exact Or.inr (Or.inr (Or.inr hD))
    · intro l0 hl0 hl0t; obtain ⟨h1, _, h3⟩ := hSub.hLamBodyDepth l0 hl0 hl0t; exact ⟨h1, h3⟩
    · exact hSub.hPlugNest
    · exact hSub.hLamPlugOut
    · exact hSub.hDupInLam
    · exact hSub.hSpineWireEx
    · exact hSub.hEraSpec
    · intro e he _ _ _ _ _ hrt; obtain ⟨_, ⟨_, _, h4, _, _⟩⟩ := hSub.hWireInRange e he; rw [h4] at hrt; cases hrt
  | port ep w =>
    dsimp only [res] at hpl; rw [hpl] at hhp
    obtain ⟨hw_id, hne_src, s0, hs0, hs0id, _, hstag0⟩ := hhp
    let wRoot : FamWire := ⟨ep, .root, w⟩
    have hnet_ns : (translateFam X_fam ct).nodes = ns := by
      unfold translateFam translateAlg algNetToFamNet; dsimp only; rw [hpl]; exact hns_nil
    have hnet_ws : (translateFam X_fam ct).wires = wRoot :: ws := by
      unfold translateFam translateAlg algNetToFamNet; dsimp only; rw [hpl]
      exact congrArg (wRoot :: ·) hws_nil
    have hnet_nid : (translateFam X_fam ct).nextId = res.2.2.nextId := by
      unfold translateFam translateAlg algNetToFamNet; dsimp only; rw [hpl]; rfl
    have hws_no_root : ∀ e ∈ ws, e.dst ≠ .root := fun e he hrt => by
      obtain ⟨_, ⟨_, _, h4, _, _⟩⟩ := hSub.hWireInRange e he; rw [h4] at hrt; cases hrt
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, M.ndDepth, M.lamHi, M.dupBinder, M.dupIdx, M.dupParent, M.dupLen, M.dupAt,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals rw [hnet_ns] at *
    all_goals try rw [hnet_ws] at *
    all_goals try rw [hnet_nid] at *
    · exact hSub.hNodup
    · exact hwf_ns
    · intro u hu; exact (hSub.hRange u hu).2
    · exact hSub.hTagOnly
    · exact hSub.hDupSpec
    · exact hSub.hDupAt_spec
    · intro e1 h1 e2 h2 hseq
      rcases List.mem_cons.mp h1 with rfl | h1w <;> rcases List.mem_cons.mp h2 with rfl | h2w
      · rfl
      · exact False.elim (hne_src e2 h2w hseq.symm)
      · exact False.elim (hne_src e1 h1w hseq)
      · exact hSub.hSrcUniq e1 h1w e2 h2w hseq
    · intro e1 h1 e2 h2 hdeq
      rcases List.mem_cons.mp h1 with rfl | h1w <;> rcases List.mem_cons.mp h2 with rfl | h2w
      · rfl
      · exact False.elim (hws_no_root e2 h2w hdeq.symm)
      · exact False.elim (hws_no_root e1 h1w hdeq)
      · exact hSub.hDstUniq e1 h1w e2 h2w hdeq
    · intro e he
      rcases List.mem_cons.mp he with rfl | hew
      · exact Or.inr (Or.inr (Or.inl ⟨s0, hs0, hstag0, hw_id, Or.inl rfl⟩))
      · rcases hSub.hWires e hew with hA | hB | ⟨s, hs, hsep, hw, t, ht, htd⟩ | hD
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl ⟨s, hs, hsep, hw, Or.inr ⟨t, ht, htd⟩⟩))
        · exact Or.inr (Or.inr (Or.inr hD))
    · intro l0 hl0 hl0t; obtain ⟨h1, _, h3⟩ := hSub.hLamBodyDepth l0 hl0 hl0t; exact ⟨h1, h3⟩
    · intro e he s hs t ht hsep hdep l0 hl0 hl0t hne
      rcases List.mem_cons.mp he with rfl | hew
      · rcases hdep with h | h | h <;> cases h
      · exact hSub.hPlugNest e hew s hs t ht hsep hdep l0 hl0 hl0t hne
    · intro e he l0 hl0 t ht hl0t hs hd
      rcases List.mem_cons.mp he with rfl | hew
      · rcases hd with h | h | h <;> cases h
      · exact hSub.hLamPlugOut e hew l0 hl0 t ht hl0t hs hd
    · exact hSub.hDupInLam
    · intro d hd hdt; obtain ⟨e, he, hs, hd'⟩ := hSub.hSpineWireEx d hd hdt
      exact ⟨e, List.Mem.tail _ he, hs, hd'⟩
    · intro l1 hl1 er her e he hl1t hert hs hd
      rcases List.mem_cons.mp he with rfl | hew
      · cases hd
      · exact hSub.hEraSpec l1 hl1 er her e hew hl1t hert hs hd
    · intro e he s hs l0 hl0 hsep hrt hl0t hne ⟨hlo, _⟩
      rcases List.mem_cons.mp he with rfl | hew
      · have hsid : s.id = 0 := by
          rcases hsep with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hstag0 with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
          (dsimp only [wRoot] at h1; rw [h1] at h2; injection h2 with hi; exact hi.trans hs0id)
        omega
      · exact hws_no_root e hew hrt

/-- **Pillar 1 Headline Base-Case Theorem (`[机证]`)**:
    For EVERY closed UTLC term `ct : ClosedTerm` and EVERY High-Ray base-shift homotopy `X_fam`,
    the concrete compiled `OpNet` `translateFam X_fam ct` satisfies `GermInvariant` at EVERY `r0 : UnitR`! -/
theorem theorem_translateFam_germInvariant (X_fam : HomeoFam)
    (hX : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (X_fam.atR r).bwd y = PReal.one.add y)
    (ct : ClosedTerm) (r0 : UnitR) :
    GermInvariant (expandedGraph (translateFam X_fam ct) r0) := by
  obtain ⟨C⟩ := theorem_translateFam_initNetCert X_fam ct
  exact theorem_initNetCert_germInvariant C hX r0


/-! ============================================================================
    SECTION 5C: Concrete `OpNet` Step Preservation (`theorem_stepFamNet_germInvariant`),
                Lockstep Homotopy (`SyncHomotopy`), & Unconditional Full-UTLC Soundness
    ============================================================================ -/

theorem consIf_comm {t p q : PReal} (hne : p ≠ q) (b1 b2 : Bool) (S : TailS) :
    consIf t p b1 (consIf t q b2 S) = consIf t q b2 (consIf t p b1 S) := by
  unfold consIf
  by_cases hp : t.le p <;> by_cases hq : t.le q <;> simp only [hp, hq, ↓reduceIte]
  exact consAt_comm hne b1 b2 S

theorem consIf_at_ne {t p q : PReal} (hne : q ≠ p) (b : Bool) (S : TailS) :
    consIf t p b S q = S q := by
  unfold consIf; by_cases h : t.le p
  · rw [if_pos h]; unfold consAt; rw [if_neg hne]
  · rw [if_neg h]

/-- Port polarity classification for core `OpNet` nodes. -/
def isOutPort : NodeTag → PortSlot → Prop
  | .posTag .lam, .p0 => True
  | .posTag .lam, .p1 => True
  | .posTag .eraPos, .p0 => True
  | .posTag .dupPos, .p0 => True
  | .negTag .app, .p2 => True
  | .negTag .dupNeg, .p1 => True
  | .negTag .dupNeg, .p2 => True
  | _, _ => False

def isInPort : NodeTag → PortSlot → Prop
  | .posTag .lam, .p2 => True
  | .negTag .app, .p0 => True
  | .negTag .app, .p1 => True
  | .negTag .eraNeg, .p0 => True
  | .posTag .dupPos, .p1 => True
  | .posTag .dupPos, .p2 => True
  | .negTag .dupNeg, .p0 => True
  | _, _ => False

theorem outPort_not_inPort {tg : NodeTag} {sl : PortSlot} : isOutPort tg sl → ¬ isInPort tg sl := by
  cases tg with
  | posTag p => cases p <;> cases sl <;> simp [isOutPort, isInPort]
  | negTag n => cases n <;> cases sl <;> simp [isOutPort, isInPort]

/-- Structural port-polarity & wire-uniqueness invariant on a socket-free `FamNet`. -/
structure FamNetStruct (net : FamNet) : Prop where
  wf      : FamNodesWF net
  srcPol  : ∀ e ∈ net.wires, ∃ nd ∈ net.nodes, ∃ sl, e.src = .node nd.id sl ∧ isOutPort nd.tag sl
  dstPol  : ∀ e ∈ net.wires, e.dst = .root ∨ ∃ nd ∈ net.nodes, ∃ sl, e.dst = .node nd.id sl ∧ isInPort nd.tag sl
  srcUniq : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.src = e2.src → e1 = e2
  dstUniq : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.dst = e2.dst → e1 = e2

theorem FamNetStruct.noSockets {net : FamNet} (hs : FamNetStruct net) :
    ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k
  constructor
  · obtain ⟨_, _, _, h1, _⟩ := hs.srcPol e he; rw [h1]; intro h; cases h
  · rcases hs.dstPol e he with h1 | ⟨_, _, _, h1, _⟩ <;> (rw [h1]; intro h; cases h)

theorem initNetCert_famNetStruct {net : FamNet} {X_fam : HomeoFam} (C : InitNetCert net X_fam) :
    FamNetStruct net := by
  refine ⟨C.hwf, ?_, ?_, C.hSrcUniq, C.hDstUniq⟩
  · intro e he
    rcases C.hWires e he with
      ⟨d, hd, hdt, hsrc, _, _⟩ | ⟨l1, hl1, _, _, hl1t, _, hsrc, _, _⟩ |
      ⟨s, hs, ⟨hst, hsrc⟩ | ⟨hst, hsrc⟩, _, _⟩ | ⟨l1, hl1, _, _, hl1t, hsrc_d, _, _, _⟩
    · obtain ⟨b, hb, hbid, hbt, hjlt, _, _, hpar, _⟩ := C.hDupSpec d hd hdt
      rw [hpar] at hsrc
      by_cases h0 : C.dupIdx d.id = 0
      · rw [if_pos h0, ← hbid] at hsrc; exact ⟨b, hb, .p1, hsrc, by rw [hbt]; trivial⟩
      · rw [if_neg h0] at hsrc
        obtain ⟨dp, hdp, hdpid, hdpt, _, _⟩ := C.hDupAt_spec b hb hbt (C.dupIdx d.id - 1) (by rw [hbid]; omega)
        rw [← hbid, ← hdpid] at hsrc; exact ⟨dp, hdp, .p2, hsrc, by rw [hdpt]; trivial⟩
    · exact ⟨l1, hl1, .p1, hsrc, by rw [hl1t]; trivial⟩
    · exact ⟨s, hs, .p0, hsrc, by rw [hst]; trivial⟩
    · exact ⟨s, hs, .p2, hsrc, by rw [hst]; trivial⟩
    · rcases hsrc_d with ⟨_, hs1⟩ | ⟨j, hj, hs1⟩ | ⟨hp, hs1⟩
      · exact ⟨l1, hl1, .p1, hs1, by rw [hl1t]; trivial⟩
      · obtain ⟨d, hd, hdid, hdt, _, _⟩ := C.hDupAt_spec l1 hl1 hl1t j hj
        rw [← hdid] at hs1; exact ⟨d, hd, .p1, hs1, by rw [hdt]; trivial⟩
      · obtain ⟨d, hd, hdid, hdt, _, _⟩ := C.hDupAt_spec l1 hl1 hl1t (C.dupLen l1.id - 1) (by omega)
        rw [← hdid] at hs1; exact ⟨d, hd, .p2, hs1, by rw [hdt]; trivial⟩
  · intro e he
    rcases C.hWires e he with
      ⟨d, hd, hdt, _, hdst, _⟩ | ⟨_, _, er, her, _, hert, _, hdst, _⟩ |
      ⟨_, _, _, _, hroot | ⟨t, ht, ⟨htt, hd1 | hd1, _⟩ | ⟨htt, hd1, _⟩⟩⟩ |
      ⟨_, _, t, ht, _, _, ⟨htt, hd1 | hd1, _, _⟩ | ⟨htt, hd1, _, _⟩, _, _⟩
    · exact Or.inr ⟨d, hd, .p0, hdst, by rw [hdt]; trivial⟩
    · exact Or.inr ⟨er, her, .p0, hdst, by rw [hert]; trivial⟩
    · exact Or.inl hroot
    · exact Or.inr ⟨t, ht, .p0, hd1, by rw [htt]; trivial⟩
    · exact Or.inr ⟨t, ht, .p1, hd1, by rw [htt]; trivial⟩
    · exact Or.inr ⟨t, ht, .p2, hd1, by rw [htt]; trivial⟩
    · exact Or.inr ⟨t, ht, .p0, hd1, by rw [htt]; trivial⟩
    · exact Or.inr ⟨t, ht, .p1, hd1, by rw [htt]; trivial⟩
    · exact Or.inr ⟨t, ht, .p2, hd1, by rw [htt]; trivial⟩

/-- Stage-1 `FamNet` reduction matching `stepStage1` verbatim, parameterized by `B_fam` and `ord`. -/
def removeFamNodes (uid vid : Nat) (ns : List FamNode) : List FamNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainFamWire (uid vid : Nat) (ws : List FamWire) : List FamWire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapFamWires (f : PortEndpoint → PortEndpoint) (ws : List FamWire) : List FamWire :=
  ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

def stepFamStage1 (net : FamNet) (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign) : FamNet :=
  match findFamNode net.nodes uid, findFamNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeFamNodes uid vid net.nodes
    let baseWires := remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      ⟨baseNodes, baseWires, net.nextId, net.nextFanId, net.eventClock + 1⟩
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, HomeoFam.idFam⟩ :: ⟨.node e2 .p0, .sock 3, HomeoFam.idFam⟩ :: baseWires
      ⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, HomeoFam.idFam⟩ :: ⟨.node e2 .p0, .sock 3, HomeoFam.idFam⟩ :: baseWires
      ⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node e2 .p0, HomeoFam.idFam⟩ :: baseWires
      ⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node e2 .p0, HomeoFam.idFam⟩ :: baseWires
      ⟨ns, ws, net.nextId + 2, net.nextFanId, net.eventClock + 1⟩
    | .posTag .lam, .negTag .app =>
      let ws := ⟨.sock 2, .sock 0, B_fam.inv⟩ :: ⟨.sock 1, .sock 3, B_fam⟩ :: baseWires
      ⟨baseNodes, ws, net.nextId, net.nextFanId, net.eventClock + 1⟩
    | .posTag .dupPos, .negTag .dupNeg =>
      match ord with
      | .eq =>
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        ⟨baseNodes, ws, net.nextId, net.nextFanId, net.eventClock + 1⟩
      | ord =>
        let pHigh := (ord == .gt)
        let rkN0 := v.reflKey; let rkN1 := if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey
        let rkP0 := u.reflKey; let rkP1 := if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey
        let pN := CurvePt.apply w.inv v.fanPt
        let pP := CurvePt.apply w u.fanPt
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.fanId, pN, rkN0⟩ ::
          ⟨cn1, .negTag .dupNeg, v.fanId, pN, rkN1⟩ ::
          ⟨cp0, .posTag .dupPos, u.fanId, pP, rkP0⟩ ::
          ⟨cp1, .posTag .dupPos, u.fanId, pP, rkP1⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node cn1 .p0, HomeoFam.idFam⟩ ::
          ⟨.node cp0 .p0, .sock 2, HomeoFam.idFam⟩ :: ⟨.node cp1 .p0, .sock 3, HomeoFam.idFam⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        ⟨ns, ws, net.nextId + 4, net.nextFanId, net.eventClock + 1⟩
    | .posTag .dupPos, .negTag .app =>
      let pNew := CurvePt.apply w u.fanPt
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, CurvePt.const PReal.one, []⟩ ::
        ⟨a1, .negTag .app, 0, CurvePt.const PReal.one, []⟩ ::
        ⟨fN, .negTag .dupNeg, u.fanId, pNew, u.reflKey⟩ ::
        ⟨fP, .posTag .dupPos, u.fanId, pNew, u.reflKey⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, HomeoFam.idFam⟩ :: ⟨.node fP .p0, .sock 3, HomeoFam.idFam⟩ ::
        ⟨.node fN .p1, .node a0 .p1, HomeoFam.idFam⟩ :: ⟨.node fN .p2, .node a1 .p1, HomeoFam.idFam⟩ ::
        ⟨.node a0 .p2, .node fP .p1, HomeoFam.idFam⟩ :: ⟨.node a1 .p2, .node fP .p2, HomeoFam.idFam⟩ :: baseWires
      ⟨ns, ws, net.nextId + 4, net.nextFanId, net.eventClock + 1⟩
    | .posTag .lam, .negTag .dupNeg =>
      let pNew := CurvePt.addOne (CurvePt.apply w.inv v.fanPt)
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, CurvePt.const PReal.one, []⟩ ::
        ⟨l1, .posTag .lam, 0, CurvePt.const PReal.one, []⟩ ::
        ⟨fP, .posTag .dupPos, v.fanId, pNew, v.reflKey⟩ ::
        ⟨fN, .negTag .dupNeg, v.fanId, pNew, v.reflKey⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node fN .p0, HomeoFam.idFam⟩ ::
        ⟨.node l0 .p1, .node fP .p1, HomeoFam.idFam⟩ :: ⟨.node l1 .p1, .node fP .p2, HomeoFam.idFam⟩ ::
        ⟨.node fN .p1, .node l0 .p2, HomeoFam.idFam⟩ :: ⟨.node fN .p2, .node l1 .p2, HomeoFam.idFam⟩ :: baseWires
      ⟨ns, ws, net.nextId + 4, net.nextFanId, net.eventClock + 1⟩
    | _, _ => net
  | _, _, _ => net

def stepFamNet (net : FamNet) (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign) : FamNet :=
  let st1 := stepFamStage1 net uid vid B_fam ord
  { st1 with wires := contractFamSockets4 st1.wires }

/-- Left-inverse of `detachAux4 uid vid` on socket-free endpoints! -/
def unDetach4 (uid vid : Nat) : PortEndpoint → PortEndpoint
  | .sock 0 => .node uid .p1
  | .sock 1 => .node uid .p2
  | .sock 2 => .node vid .p1
  | .sock 3 => .node vid .p2
  | ep => ep

theorem unDetach4_detachAux4 {uid vid : Nat} {ep : PortEndpoint}
    (hns : ∀ k, ep ≠ .sock k) :
    unDetach4 uid vid (detachAux4 uid vid ep) = ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0]; exact (beq_iff_eq.mp h0).symm
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1]; exact (beq_iff_eq.mp h1).symm
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2]; exact (beq_iff_eq.mp h2).symm
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3]; exact (beq_iff_eq.mp h3).symm
        · rw [if_neg h3]
          cases ep with
          | root => rfl
          | node _ _ => rfl
          | sock k => exact False.elim (hns k rfl)

theorem detachAux4_inj {uid vid : Nat} {a b : PortEndpoint}
    (ha : ∀ k, a ≠ .sock k) (hb : ∀ k, b ≠ .sock k)
    (heq : detachAux4 uid vid a = detachAux4 uid vid b) : a = b := by
  have h := congrArg (unDetach4 uid vid) heq
  rwa [unDetach4_detachAux4 ha, unDetach4_detachAux4 hb] at h

/-- Stage-1 intermediate polarity invariant (parameterized by allowed socket predicate `allow`). -/
private structure Stage1Struct (net : FamNet) (allow : Nat → Prop) : Prop where
  wf      : FamNodesWF net
  srcPol  : ∀ e ∈ net.wires, (∃ s, allow s ∧ e.src = .sock s) ∨ ∃ nd ∈ net.nodes, ∃ sl, e.src = .node nd.id sl ∧ isOutPort nd.tag sl
  dstPol  : ∀ e ∈ net.wires, (∃ s, allow s ∧ e.dst = .sock s) ∨ e.dst = .root ∨ ∃ nd ∈ net.nodes, ∃ sl, e.dst = .node nd.id sl ∧ isInPort nd.tag sl
  srcUniq : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.src = e2.src → e1 = e2
  dstUniq : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.dst = e2.dst → e1 = e2

private theorem contractOneFamSocket_struct {net : FamNet} {allow : Nat → Prop} {sid : Nat}
    (hs : Stage1Struct net allow) :
    Stage1Struct { net with wires := contractOneFamSocket sid net.wires } (fun i => allow i ∧ i ≠ sid) := by
  let s := PortEndpoint.sock sid
  have hmem_case : ∀ e ∈ contractOneFamSocket sid net.wires,
      (e ∈ net.wires ∧ e.src ≠ s ∧ e.dst ≠ s) ∨
      ∃ e1 e2, e1 ∈ net.wires ∧ e2 ∈ net.wires ∧ e1.dst = s ∧ e2.src = s ∧ e1.src ≠ s ∧ e2.dst ≠ s ∧
        e = ⟨e1.src, e2.dst, e1.weight.comp e2.weight⟩ := by
    intro e he; unfold contractOneFamSocket at he; dsimp only at he
    have hrest : ∀ x ∈ net.wires.filter (fun w => w.src != s && w.dst != s), x ∈ net.wires ∧ x.src ≠ s ∧ x.dst ≠ s := by
      intro x hx; obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
      simp only [Bool.and_eq_true, bne_iff_ne] at hp; exact ⟨hm, hp.1, hp.2⟩
    cases hinc : net.wires.find? (fun w => w.dst == s) with
    | none => rw [hinc] at he; exact Or.inl (hrest e he)
    | some e1 =>
      rw [hinc] at he
      cases hout : net.wires.find? (fun w => w.src == s) with
      | none => rw [hout] at he; exact Or.inl (hrest e he)
      | some e2 =>
        rw [hout] at he; dsimp only at he
        by_cases hsl : (e1.src == s) = true
        · rw [if_pos hsl] at he; exact Or.inl (hrest e he)
        · rw [if_neg hsl] at he
          rcases List.mem_cons.mp he with rfl | hr
          · obtain ⟨hm1, hp1⟩ := list_find?_mem_pred hinc
            obtain ⟨hm2, hp2⟩ := list_find?_mem_pred hout
            have h1d : e1.dst = s := beq_iff_eq.mp hp1
            have h2s : e2.src = s := beq_iff_eq.mp hp2
            have h1s : e1.src ≠ s := fun h => hsl (beq_iff_eq.mpr h)
            have h2d : e2.dst ≠ s := fun h => h1s (by have := hs.dstUniq e1 hm1 e2 hm2 (h1d.trans h.symm); rw [this, h2s])
            exact Or.inr ⟨e1, e2, hm1, hm2, h1d, h2s, h1s, h2d, rfl⟩
          · exact Or.inl (hrest e hr)
  refine ⟨⟨hs.wf.nodup, hs.wf.core, hs.wf.ltNext⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    have hsrc_from : ∀ w ∈ net.wires, w.src ≠ s →
        (∃ i, (allow i ∧ i ≠ sid) ∧ w.src = .sock i) ∨ ∃ nd ∈ net.nodes, ∃ sl, w.src = .node nd.id sl ∧ isOutPort nd.tag sl := by
      intro w hw hne
      rcases hs.srcPol w hw with ⟨i, hi, hsi⟩ | hnd
      · exact Or.inl ⟨i, ⟨hi, fun h => hne (hsi.trans (congrArg PortEndpoint.sock h))⟩, hsi⟩
      · exact Or.inr hnd
    rcases hmem_case e he with ⟨hm, hne, _⟩ | ⟨e1, _, hm1, _, _, _, h1s, _, rfl⟩
    · exact hsrc_from e hm hne
    · exact hsrc_from e1 hm1 h1s
  · intro e he
    have hdst_from : ∀ w ∈ net.wires, w.dst ≠ s →
        (∃ i, (allow i ∧ i ≠ sid) ∧ w.dst = .sock i) ∨ w.dst = .root ∨ ∃ nd ∈ net.nodes, ∃ sl, w.dst = .node nd.id sl ∧ isInPort nd.tag sl := by
      intro w hw hne
      rcases hs.dstPol w hw with ⟨i, hi, hdi⟩ | hrt | hnd
      · exact Or.inl ⟨i, ⟨hi, fun h => hne (hdi.trans (congrArg PortEndpoint.sock h))⟩, hdi⟩
      · exact Or.inr (Or.inl hrt)
      · exact Or.inr (Or.inr hnd)
    rcases hmem_case e he with ⟨hm, _, hne⟩ | ⟨_, e2, _, hm2, _, _, _, h2d, rfl⟩
    · exact hdst_from e hm hne
    · exact hdst_from e2 hm2 h2d
  · intro a ha b hb hseq
    rcases hmem_case a ha with ⟨ha1, _, had⟩ | ⟨a1, a2, ha1, ha2, ha1d, ha2s, _, _, rfl⟩ <;>
    rcases hmem_case b hb with ⟨hb1, _, hbd⟩ | ⟨b1, b2, hb1, hb2, hb1d, hb2s, _, _, rfl⟩
    · exact hs.srcUniq a ha1 b hb1 hseq
    · have := hs.srcUniq a ha1 b1 hb1 hseq; exact False.elim (had (by rw [this, hb1d]))
    · have := hs.srcUniq a1 ha1 b hb1 hseq; exact False.elim (hbd (by rw [← this, ha1d]))
    · have h1 := hs.srcUniq a1 ha1 b1 hb1 hseq
      have h2 := hs.srcUniq a2 ha2 b2 hb2 (ha2s.trans hb2s.symm)
      subst h1; subst h2; rfl
  · intro a ha b hb hdeq
    rcases hmem_case a ha with ⟨ha1, has, _⟩ | ⟨a1, a2, ha1, ha2, ha1d, ha2s, _, _, rfl⟩ <;>
    rcases hmem_case b hb with ⟨hb1, hbs, _⟩ | ⟨b1, b2, hb1, hb2, hb1d, hb2s, _, _, rfl⟩
    · exact hs.dstUniq a ha1 b hb1 hdeq
    · have := hs.dstUniq a ha1 b2 hb2 hdeq; exact False.elim (has (by rw [this, hb2s]))
    · have := hs.dstUniq a2 ha2 b hb1 hdeq; exact False.elim (hbs (by rw [← this, ha2s]))
    · have h1 := hs.dstUniq a1 ha1 b1 hb1 (ha1d.trans hb1d.symm)
      have h2 := hs.dstUniq a2 ha2 b2 hb2 hdeq
      subst h1; subst h2; rfl

private theorem contractFamSockets4_struct {net : FamNet} (hs : Stage1Struct net (fun i => i < 4)) :
    FamNetStruct { net with wires := contractFamSockets4 net.wires } := by
  have h4 := contractOneFamSocket_struct (sid := 3)
    (contractOneFamSocket_struct (sid := 2)
      (contractOneFamSocket_struct (sid := 1)
        (contractOneFamSocket_struct (sid := 0) hs)))
  refine ⟨⟨h4.wf.nodup, h4.wf.core, h4.wf.ltNext⟩, ?_, ?_, h4.srcUniq, h4.dstUniq⟩
  · intro e he; rcases h4.srcPol e he with ⟨i, ⟨⟨⟨⟨hi, h0⟩, h1⟩, h2⟩, h3⟩, _⟩ | h; omega; exact h
  · intro e he; rcases h4.dstPol e he with ⟨i, ⟨⟨⟨⟨hi, h0⟩, h1⟩, h2⟩, h3⟩, _⟩ | h; omega; exact h

/-- Shared properties of `baseNodes` and `baseWires` after detaching an active pair `(u, v, em)`. -/
private theorem baseNodes_baseWires_spec {net : FamNet} (hs : FamNetStruct net)
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hup0 : isOutPort u.tag .p0) (hvp0 : isInPort v.tag .p0)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0) :
    let baseNodes := removeFamNodes uid vid net.nodes
    let baseWires := remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires)
    (∀ nd ∈ baseNodes, nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid ∧ nd.id < net.nextId) ∧
    (∀ a ∈ baseNodes, ∀ b ∈ baseNodes, a.id = b.id → a = b) ∧
    (∀ e' ∈ baseWires, ∃ e ∈ net.wires, e ≠ em ∧
      e' = ⟨detachAux4 uid vid e.src, detachAux4 uid vid e.dst, e.weight⟩ ∧
      unDetach4 uid vid e'.src = e.src ∧ unDetach4 uid vid e'.dst = e.dst ∧
      ((e'.src = .sock 0 ∧ isOutPort u.tag .p1) ∨ (e'.src = .sock 1 ∧ isOutPort u.tag .p2) ∨
       (e'.src = .sock 2 ∧ isOutPort v.tag .p1) ∨ (e'.src = .sock 3 ∧ isOutPort v.tag .p2) ∨
       ∃ nd ∈ baseNodes, ∃ sl, e'.src = .node nd.id sl ∧ isOutPort nd.tag sl) ∧
      ((e'.dst = .sock 0 ∧ isInPort u.tag .p1) ∨ (e'.dst = .sock 1 ∧ isInPort u.tag .p2) ∨
       (e'.dst = .sock 2 ∧ isInPort v.tag .p1) ∨ (e'.dst = .sock 3 ∧ isInPort v.tag .p2) ∨
       e'.dst = .root ∨ ∃ nd ∈ baseNodes, ∃ sl, e'.dst = .node nd.id sl ∧ isInPort nd.tag sl)) ∧
    (∀ e1 ∈ baseWires, ∀ e2 ∈ baseWires, e1.src = e2.src → e1 = e2) ∧
    (∀ e1 ∈ baseWires, ∀ e2 ∈ baseWires, e1.dst = e2.dst → e1 = e2) := by
  intro baseNodes baseWires
  have hbn : ∀ nd ∈ baseNodes, nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid ∧ nd.id < net.nextId := by
    intro nd hnd; obtain ⟨hm, hp⟩ := List.mem_filter.mp hnd
    simp only [Bool.and_eq_true, bne_iff_ne] at hp
    exact ⟨hm, hp.1, hp.2, hs.wf.ltNext nd hm⟩
  have hbn_nodup : ∀ a ∈ baseNodes, ∀ b ∈ baseNodes, a.id = b.id → a = b :=
    fun a ha b hb h => hs.wf.nodup a (hbn a ha).1 b (hbn b hb).1 h
  have hdet_ne : ∀ nid sl, nid ≠ uid → nid ≠ vid → detachAux4 uid vid (.node nid sl) = .node nid sl := by
    intro nid sl h1 h2; unfold detachAux4
    repeat (rw [if_neg (by intro h; have := beq_iff_eq.mp h; injection this with hi; first | exact h1 hi | exact h2 hi)])
  have hbw_spec : ∀ e' ∈ baseWires, ∃ e ∈ net.wires, e ≠ em ∧
      e' = ⟨detachAux4 uid vid e.src, detachAux4 uid vid e.dst, e.weight⟩ ∧
      unDetach4 uid vid e'.src = e.src ∧ unDetach4 uid vid e'.dst = e.dst ∧
      ((e'.src = .sock 0 ∧ isOutPort u.tag .p1) ∨ (e'.src = .sock 1 ∧ isOutPort u.tag .p2) ∨
       (e'.src = .sock 2 ∧ isOutPort v.tag .p1) ∨ (e'.src = .sock 3 ∧ isOutPort v.tag .p2) ∨
       ∃ nd ∈ baseNodes, ∃ sl, e'.src = .node nd.id sl ∧ isOutPort nd.tag sl) ∧
      ((e'.dst = .sock 0 ∧ isInPort u.tag .p1) ∨ (e'.dst = .sock 1 ∧ isInPort u.tag .p2) ∨
       (e'.dst = .sock 2 ∧ isInPort v.tag .p1) ∨ (e'.dst = .sock 3 ∧ isInPort v.tag .p2) ∨
       e'.dst = .root ∨ ∃ nd ∈ baseNodes, ∃ sl, e'.dst = .node nd.id sl ∧ isInPort nd.tag sl) := by
    intro e' he'
    obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp he'
    obtain ⟨he, hnf⟩ := List.mem_filter.mp he_f
    have hne_em : e ≠ em := by
      intro h; subst h; simp only [hems, hemd, beq_self_eq_true, Bool.and_self, Bool.not_true] at hnf; cases hnf
    have hns := hs.noSockets e he
    refine ⟨e, he, hne_em, rfl,
      unDetach4_detachAux4 (fun k => (hns k).1),
      unDetach4_detachAux4 (fun k => (hns k).2), ?_, ?_⟩
    · obtain ⟨nd, hnd, sl, hsrc, hpol⟩ := hs.srcPol e he
      by_cases h1 : nd.id = uid
      · have := hs.wf.nodup nd hnd u hu (h1.trans huid.symm); subst this
        cases sl with
        | p0 => exact False.elim (hne_em (hs.srcUniq e he em hem (hsrc.trans (by rw [huid, hems]))))
        | p1 => exact Or.inl ⟨by dsimp only; rw [hsrc, huid]; unfold detachAux4; simp, hpol⟩
        | p2 => exact Or.inr (Or.inl ⟨by dsimp only; rw [hsrc, huid]; unfold detachAux4; simp, hpol⟩)
      · by_cases h2 : nd.id = vid
        · have := hs.wf.nodup nd hnd v hv (h2.trans hvid.symm); subst this
          cases sl with
          | p0 => exact False.elim (outPort_not_inPort hpol hvp0)
          | p1 => exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; rw [hsrc, hvid]; unfold detachAux4; simp [hne.symm], hpol⟩))
          | p2 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only; rw [hsrc, hvid]; unfold detachAux4; simp [hne.symm], hpol⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨nd, List.mem_filter.mpr ⟨hnd, by simp [h1, h2]⟩, sl, ?_, hpol⟩)))
          dsimp only; rw [hsrc]; exact hdet_ne nd.id sl h1 h2
    · rcases hs.dstPol e he with hrt | ⟨nd, hnd, sl, hdst, hpol⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; rw [hrt]; rfl)))))
      · by_cases h1 : nd.id = uid
        · have := hs.wf.nodup nd hnd u hu (h1.trans huid.symm); subst this
          cases sl with
          | p0 => exact False.elim (outPort_not_inPort hup0 hpol)
          | p1 => exact Or.inl ⟨by dsimp only; rw [hdst, huid]; unfold detachAux4; simp, hpol⟩
          | p2 => exact Or.inr (Or.inl ⟨by dsimp only; rw [hdst, huid]; unfold detachAux4; simp, hpol⟩)
        · by_cases h2 : nd.id = vid
          · have := hs.wf.nodup nd hnd v hv (h2.trans hvid.symm); subst this
            cases sl with
            | p0 => exact False.elim (hne_em (hs.dstUniq e he em hem (hdst.trans (by rw [hvid, hemd]))))
            | p1 => exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; rw [hdst, hvid]; unfold detachAux4; simp [hne.symm], hpol⟩))
            | p2 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only; rw [hdst, hvid]; unfold detachAux4; simp [hne.symm], hpol⟩)))
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨nd, List.mem_filter.mpr ⟨hnd, by simp [h1, h2]⟩, sl, ?_, hpol⟩))))
            dsimp only; rw [hdst]; exact hdet_ne nd.id sl h1 h2
  refine ⟨hbn, hbn_nodup, hbw_spec, ?_, ?_⟩
  · intro a ha b hb hseq
    obtain ⟨e1, h1, _, rfl, hu1, _, _, _⟩ := hbw_spec a ha
    obtain ⟨e2, h2, _, rfl, hu2, _, _, _⟩ := hbw_spec b hb
    have h12 := hs.srcUniq e1 h1 e2 h2 (hu1.symm.trans ((congrArg (unDetach4 uid vid) hseq).trans hu2))
    subst h12; rfl
  · intro a ha b hb hdeq
    obtain ⟨e1, h1, _, rfl, _, hu1, _, _⟩ := hbw_spec a ha
    obtain ⟨e2, h2, _, rfl, _, hu2, _, _⟩ := hbw_spec b hb
    have h12 := hs.dstUniq e1 h1 e2 h2 (hu1.symm.trans ((congrArg (unDetach4 uid vid) hdeq).trans hu2))
    subst h12; rfl

/-- Helper: `stepFamStage1` preserves `Stage1Struct _ (fun i => i < 4)` across ALL 9 core rules! -/
private theorem stepFamStage1_struct {net : FamNet} (hs : FamNetStruct net)
    (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign) :
    Stage1Struct (stepFamStage1 net uid vid B_fam ord) (fun i => i < 4) := by
  unfold stepFamStage1
  cases hfu : findFamNode net.nodes uid with
  | none =>
    exact ⟨hs.wf, fun e he => Or.inr (hs.srcPol e he), fun e he => Or.inr (hs.dstPol e he), hs.srcUniq, hs.dstUniq⟩
  | some u =>
    cases hfv : findFamNode net.nodes vid with
    | none =>
      exact ⟨hs.wf, fun e he => Or.inr (hs.srcPol e he), fun e he => Or.inr (hs.dstPol e he), hs.srcUniq, hs.dstUniq⟩
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none =>
        exact ⟨hs.wf, fun e he => Or.inr (hs.srcPol e he), fun e he => Or.inr (hs.dstPol e he), hs.srcUniq, hs.dstUniq⟩
      | some em =>
        obtain ⟨hu, hup⟩ := list_find?_mem_pred hfu
        obtain ⟨hv, hvp⟩ := list_find?_mem_pred hfv
        obtain ⟨hem, hemp⟩ := list_find?_mem_pred hfm
        have huid : u.id = uid := beq_iff_eq.mp hup
        have hvid : v.id = vid := beq_iff_eq.mp hvp
        simp only [Bool.and_eq_true, beq_iff_eq] at hemp
        have huc := hs.wf.core u hu; have hvc := hs.wf.core v hv
        -- Helper: build `Stage1Struct` from a small list of new nodes (`id ≥ net.nextId`) and new wires!
        have hmk : ∀ (newNs : List FamNode) (newWs : List FamWire) (nNext : Nat),
            (∀ x ∈ newNs, net.nextId ≤ x.id ∧ x.id < nNext ∧ isCoreTag x.tag) →
            (∀ x ∈ newNs, ∀ y ∈ newNs, x.id = y.id → x = y) →
            net.nextId ≤ nNext →
            u.tag ≠ v.tag →
            isOutPort u.tag .p0 → isInPort v.tag .p0 →
            (∀ w ∈ newWs, (∃ s < 4, w.src = .sock s) ∨ ∃ nd ∈ newNs, ∃ sl, w.src = .node nd.id sl ∧ isOutPort nd.tag sl) →
            (∀ w ∈ newWs, (∃ s < 4, w.dst = .sock s) ∨ ∃ nd ∈ newNs, ∃ sl, w.dst = .node nd.id sl ∧ isInPort nd.tag sl) →
            (∀ w1 ∈ newWs, ∀ w2 ∈ newWs, w1.src = w2.src → w1 = w2) →
            (∀ w1 ∈ newWs, ∀ w2 ∈ newWs, w1.dst = w2.dst → w1 = w2) →
            (∀ w ∈ newWs, (w.src = .sock 0 → ¬ isOutPort u.tag .p1) ∧ (w.src = .sock 1 → ¬ isOutPort u.tag .p2) ∧
                          (w.src = .sock 2 → ¬ isOutPort v.tag .p1) ∧ (w.src = .sock 3 → ¬ isOutPort v.tag .p2)) →
            (∀ w ∈ newWs, (w.dst = .sock 0 → ¬ isInPort u.tag .p1) ∧ (w.dst = .sock 1 → ¬ isInPort u.tag .p2) ∧
                          (w.dst = .sock 2 → ¬ isInPort v.tag .p1) ∧ (w.dst = .sock 3 → ¬ isInPort v.tag .p2)) →
            Stage1Struct ⟨newNs ++ removeFamNodes uid vid net.nodes,
              newWs ++ remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
              nNext, net.nextFanId, net.eventClock + 1⟩ (fun i => i < 4) := by
          intro newNs newWs nNext hnewN_r hnewN_nd hnext_le hut_ne hup0 hvp0 hnewW_sp hnewW_dp hnewW_su hnewW_du hdisj_s hdisj_d
          have hne_uv : uid ≠ vid := fun h => hut_ne (by have := hs.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); rw [this])
          obtain ⟨hbn, hbn_nd, hbw, hbw_su, hbw_du⟩ :=
            baseNodes_baseWires_spec hs hu hv huid hvid hne_uv hup0 hvp0 hem hemp.1 hemp.2
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
          · intro a ha b hb hab
            rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
            · exact hnewN_nd a ha1 b hb1 hab
            · have := (hnewN_r a ha1).1; have := (hbn b hb2).2.2.2; omega
            · have := (hbn a ha2).2.2.2; have := (hnewN_r b hb1).1; omega
            · exact hbn_nd a ha2 b hb2 hab
          · intro a ha; rcases List.mem_append.mp ha with h1 | h2
            · exact (hnewN_r a h1).2.2
            · exact hs.wf.core a (hbn a h2).1
          · intro a ha; rcases List.mem_append.mp ha with h1 | h2
            · exact (hnewN_r a h1).2.1
            · dsimp only; have := (hbn a h2).2.2.2; omega
          · intro e he; rcases List.mem_append.mp he with h1 | h2
            · rcases hnewW_sp e h1 with hsock | ⟨nd, hnd, sl, h3, h4⟩
              · exact Or.inl hsock
              · exact Or.inr ⟨nd, List.mem_append.mpr (Or.inl hnd), sl, h3, h4⟩
            · obtain ⟨_, _, _, _, _, _, hsp, _⟩ := hbw e h2
              rcases hsp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨nd, hnd, sl, h3, h4⟩
              · exact Or.inl ⟨0, by omega, h⟩
              · exact Or.inl ⟨1, by omega, h⟩
              · exact Or.inl ⟨2, by omega, h⟩
              · exact Or.inl ⟨3, by omega, h⟩
              · exact Or.inr ⟨nd, List.mem_append.mpr (Or.inr hnd), sl, h3, h4⟩
          · intro e he; rcases List.mem_append.mp he with h1 | h2
            · rcases hnewW_dp e h1 with hsock | ⟨nd, hnd, sl, h3, h4⟩
              · exact Or.inl hsock
              · exact Or.inr (Or.inr ⟨nd, List.mem_append.mpr (Or.inl hnd), sl, h3, h4⟩)
            · obtain ⟨_, _, _, _, _, _, _, hdp⟩ := hbw e h2
              rcases hdp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | hrt | ⟨nd, hnd, sl, h3, h4⟩
              · exact Or.inl ⟨0, by omega, h⟩
              · exact Or.inl ⟨1, by omega, h⟩
              · exact Or.inl ⟨2, by omega, h⟩
              · exact Or.inl ⟨3, by omega, h⟩
              · exact Or.inr (Or.inl hrt)
              · exact Or.inr (Or.inr ⟨nd, List.mem_append.mpr (Or.inr hnd), sl, h3, h4⟩)
          · have hcross : ∀ a ∈ newWs, ∀ b ∈ remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires), a.src ≠ b.src := by
              intro a ha b hb hseq
              obtain ⟨_, _, _, _, _, _, hsp, _⟩ := hbw b hb
              rcases hsp with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨nd, hnd, sl, h, _⟩
              · exact (hdisj_s a ha).1 (hseq.trans h) hp
              · exact (hdisj_s a ha).2.1 (hseq.trans h) hp
              · exact (hdisj_s a ha).2.2.1 (hseq.trans h) hp
              · exact (hdisj_s a ha).2.2.2 (hseq.trans h) hp
              · rcases hnewW_sp a ha with ⟨s, _, hs1⟩ | ⟨nd1, hnd1, _, hs1, _⟩
                · rw [hs1, h] at hseq; cases hseq
                · rw [hs1, h] at hseq; injection hseq with hi; have := (hnewN_r nd1 hnd1).1; have := (hbn nd hnd).2.2.2; omega
            intro a ha b hb hseq
            rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
            · exact hnewW_su a ha1 b hb1 hseq
            · exact False.elim (hcross a ha1 b hb2 hseq)
            · exact False.elim (hcross b hb1 a ha2 hseq.symm)
            · exact hbw_su a ha2 b hb2 hseq
          · have hcross : ∀ a ∈ newWs, ∀ b ∈ remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires), a.dst ≠ b.dst := by
              intro a ha b hb hdeq
              obtain ⟨_, _, _, _, _, _, _, hdp⟩ := hbw b hb
              rcases hdp with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ | hrt | ⟨nd, hnd, sl, h, _⟩
              · exact (hdisj_d a ha).1 (hdeq.trans h) hp
              · exact (hdisj_d a ha).2.1 (hdeq.trans h) hp
              · exact (hdisj_d a ha).2.2.1 (hdeq.trans h) hp
              · exact (hdisj_d a ha).2.2.2 (hdeq.trans h) hp
              · rcases hnewW_dp a ha with ⟨s, _, hd1⟩ | ⟨nd1, _, _, hd1, _⟩ <;> (rw [hd1, hrt] at hdeq; cases hdeq)
              · rcases hnewW_dp a ha with ⟨s, _, hd1⟩ | ⟨nd1, hnd1, _, hd1, _⟩
                · rw [hd1, h] at hdeq; cases hdeq
                · rw [hd1, h] at hdeq; injection hdeq with hi; have := (hnewN_r nd1 hnd1).1; have := (hbn nd hnd).2.2.2; omega
            intro a ha b hb hdeq
            rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
            · exact hnewW_du a ha1 b hb1 hdeq
            · exact False.elim (hcross a ha1 b hb2 hdeq)
            · exact False.elim (hcross b hb1 a ha2 hdeq.symm)
            · exact hbw_du a ha2 b hb2 hdeq
        -- Dispatch over the 9 core `(u.tag, v.tag)` pairs (non-core tags impossible by `huc`, `hvc`)!
        dsimp only
        cases hut : u.tag with
        | negTag _ =>
          exact ⟨hs.wf, fun e he => Or.inr (hs.srcPol e he), fun e he => Or.inr (hs.dstPol e he), hs.srcUniq, hs.dstUniq⟩
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ =>
            cases pt <;> exact ⟨hs.wf, fun e he => Or.inr (hs.srcPol e he), fun e he => Or.inr (hs.dstPol e he), hs.srcUniq, hs.dstUniq⟩
          | negTag nt =>
            rw [hut] at huc; rw [hvt] at hvc
            cases pt <;> (try cases huc) <;> cases nt <;> (try cases hvc) <;> dsimp only
            · -- `lam, app`
              exact hmk [] [⟨.sock 2, .sock 0, B_fam.inv⟩, ⟨.sock 1, .sock 3, B_fam⟩] net.nextId
                (fun _ h => nomatch h) (fun _ h => nomatch h) (Nat.le_refl _) (by rw [hut, hvt]; decide)
                (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact Or.inl ⟨_, by omega, rfl⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact Or.inl ⟨_, by omega, rfl⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `lam, eraNeg`
              exact hmk
                [⟨net.nextId, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 1, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩]
                [⟨.node net.nextId .p0, .sock 0, HomeoFam.idFam⟩, ⟨.sock 1, .node (net.nextId + 1) .p0, HomeoFam.idFam⟩]
                (net.nextId + 2)
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩)
                (by intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega))
                (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Or.inr ⟨_, List.mem_cons_self, .p0, rfl, trivial⟩; exact Or.inl ⟨1, by omega, rfl⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Or.inl ⟨0, by omega, rfl⟩; exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .p0, rfl, trivial⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `lam, dupNeg`
              let pNew := CurvePt.addOne (CurvePt.apply em.weight.inv v.fanPt)
              exact hmk
                [⟨net.nextId, .posTag .lam, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 1, .posTag .lam, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 2, .posTag .dupPos, v.fanId, pNew, v.reflKey⟩,
                 ⟨net.nextId + 3, .negTag .dupNeg, v.fanId, pNew, v.reflKey⟩]
                [⟨.node net.nextId .p0, .sock 2, em.weight⟩, ⟨.node (net.nextId + 1) .p0, .sock 3, em.weight⟩,
                 ⟨.node (net.nextId + 2) .p0, .sock 0, HomeoFam.idFam⟩, ⟨.sock 1, .node (net.nextId + 3) .p0, HomeoFam.idFam⟩,
                 ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, HomeoFam.idFam⟩, ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, HomeoFam.idFam⟩,
                 ⟨.node (net.nextId + 3) .p1, .node net.nextId .p2, HomeoFam.idFam⟩, ⟨.node (net.nextId + 3) .p2, .node (net.nextId + 1) .p2, HomeoFam.idFam⟩]
                (net.nextId + 4)
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩)
                (by intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega))
                (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals first
                      | exact Or.inl ⟨_, by omega, rfl⟩
                      | exact Or.inr ⟨_, List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl, trivial⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals first
                      | exact Or.inl ⟨_, by omega, rfl⟩
                      | exact Or.inr ⟨_, List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl, trivial⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (try rfl) <;> (try cases h) <;> (dsimp only at h; injection h with hi hs; first | omega | cases hs))
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (try rfl) <;> (try cases h) <;> (dsimp only at h; injection h with hi hs; first | omega | cases hs))
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `eraPos, app`
              exact hmk
                [⟨net.nextId, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 1, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩]
                [⟨.sock 2, .node net.nextId .p0, HomeoFam.idFam⟩, ⟨.node (net.nextId + 1) .p0, .sock 3, HomeoFam.idFam⟩]
                (net.nextId + 2)
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩)
                (by intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega))
                (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Or.inl ⟨2, by omega, rfl⟩; exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .p0, rfl, trivial⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Or.inr ⟨_, List.mem_cons_self, .p0, rfl, trivial⟩; exact Or.inl ⟨3, by omega, rfl⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `eraPos, eraNeg`
              exact hmk [] [] net.nextId (fun _ h => nomatch h) (fun _ h => nomatch h) (Nat.le_refl _)
                (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
                (fun _ h => nomatch h) (fun _ h => nomatch h)
            · -- `eraPos, dupNeg`
              exact hmk
                [⟨net.nextId, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 1, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩]
                [⟨.node net.nextId .p0, .sock 2, HomeoFam.idFam⟩, ⟨.node (net.nextId + 1) .p0, .sock 3, HomeoFam.idFam⟩]
                (net.nextId + 2)
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩)
                (by intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega))
                (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Or.inr ⟨_, List.mem_cons_self, .p0, rfl, trivial⟩; exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .p0, rfl, trivial⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact Or.inl ⟨_, by omega, rfl⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> (dsimp only at h; injection h with hi; omega))
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `dupPos, app`
              let pNew := CurvePt.apply em.weight u.fanPt
              exact hmk
                [⟨net.nextId, .negTag .app, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 1, .negTag .app, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 2, .negTag .dupNeg, u.fanId, pNew, u.reflKey⟩,
                 ⟨net.nextId + 3, .posTag .dupPos, u.fanId, pNew, u.reflKey⟩]
                [⟨.sock 0, .node net.nextId .p0, em.weight⟩, ⟨.sock 1, .node (net.nextId + 1) .p0, em.weight⟩,
                 ⟨.sock 2, .node (net.nextId + 2) .p0, HomeoFam.idFam⟩, ⟨.node (net.nextId + 3) .p0, .sock 3, HomeoFam.idFam⟩,
                 ⟨.node (net.nextId + 2) .p1, .node net.nextId .p1, HomeoFam.idFam⟩, ⟨.node (net.nextId + 2) .p2, .node (net.nextId + 1) .p1, HomeoFam.idFam⟩,
                 ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, HomeoFam.idFam⟩, ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, HomeoFam.idFam⟩]
                (net.nextId + 4)
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩)
                (by intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega))
                (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals first
                      | exact Or.inl ⟨_, by omega, rfl⟩
                      | exact Or.inr ⟨_, List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl, trivial⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals first
                      | exact Or.inl ⟨_, by omega, rfl⟩
                      | exact Or.inr ⟨_, List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, trivial⟩
                      | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl, trivial⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (try rfl) <;> (try cases h) <;> (dsimp only at h; injection h with hi hs; first | omega | cases hs))
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (try rfl) <;> (try cases h) <;> (dsimp only at h; injection h with hi hs; first | omega | cases hs))
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `dupPos, eraNeg`
              exact hmk
                [⟨net.nextId, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩,
                 ⟨net.nextId + 1, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩]
                [⟨.sock 0, .node net.nextId .p0, HomeoFam.idFam⟩, ⟨.sock 1, .node (net.nextId + 1) .p0, HomeoFam.idFam⟩]
                (net.nextId + 2)
                (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩)
                (by intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega))
                (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact Or.inl ⟨_, by omega, rfl⟩)
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact Or.inr ⟨_, List.mem_cons_self, .p0, rfl, trivial⟩; exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .p0, rfl, trivial⟩)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> (dsimp only at h; injection h with hi; omega))
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isOutPort])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isInPort])
            · -- `dupPos, dupNeg` (`ANN` vs `COMM`)
              have hcomm : ∀ (pHigh : Bool),
                  let pN := CurvePt.apply em.weight.inv v.fanPt
                  let pP := CurvePt.apply em.weight u.fanPt
                  Stage1Struct
                    ⟨⟨net.nextId, .negTag .dupNeg, v.fanId, pN, v.reflKey⟩ ::
                     ⟨net.nextId + 1, .negTag .dupNeg, v.fanId, pN, if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey⟩ ::
                     ⟨net.nextId + 2, .posTag .dupPos, u.fanId, pP, u.reflKey⟩ ::
                     ⟨net.nextId + 3, .posTag .dupPos, u.fanId, pP, if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey⟩ ::
                       removeFamNodes uid vid net.nodes,
                     ⟨.sock 0, .node net.nextId .p0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node (net.nextId + 1) .p0, HomeoFam.idFam⟩ ::
                     ⟨.node (net.nextId + 2) .p0, .sock 2, HomeoFam.idFam⟩ :: ⟨.node (net.nextId + 3) .p0, .sock 3, HomeoFam.idFam⟩ ::
                     ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, em.weight⟩ :: ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, em.weight⟩ ::
                     ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, em.weight⟩ :: ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, em.weight⟩ ::
                       remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
                     net.nextId + 4, net.nextFanId, net.eventClock + 1⟩ (fun i => i < 4) := by
                intro pHigh pN pP
                refine hmk
                  [⟨net.nextId, .negTag .dupNeg, v.fanId, pN, v.reflKey⟩,
                   ⟨net.nextId + 1, .negTag .dupNeg, v.fanId, pN, if pHigh then conjRefl u.reflKey v.reflKey else v.reflKey⟩,
                   ⟨net.nextId + 2, .posTag .dupPos, u.fanId, pP, u.reflKey⟩,
                   ⟨net.nextId + 3, .posTag .dupPos, u.fanId, pP, if pHigh then u.reflKey else conjRefl v.reflKey u.reflKey⟩]
                  [⟨.sock 0, .node net.nextId .p0, HomeoFam.idFam⟩, ⟨.sock 1, .node (net.nextId + 1) .p0, HomeoFam.idFam⟩,
                   ⟨.node (net.nextId + 2) .p0, .sock 2, HomeoFam.idFam⟩, ⟨.node (net.nextId + 3) .p0, .sock 3, HomeoFam.idFam⟩,
                   ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, em.weight⟩, ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, em.weight⟩,
                   ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, em.weight⟩, ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, em.weight⟩]
                  (net.nextId + 4) ?_ ?_ (by omega) (by rw [hut, hvt]; decide) (by rw [hut]; trivial) (by rw [hvt]; trivial) ?_ ?_ ?_ ?_ ?_ ?_
                · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, trivial⟩
                · intro x hx y hy h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> (try rfl) <;> (dsimp only at h; omega)
                · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals first
                    | exact Or.inl ⟨_, by omega, rfl⟩
                    | exact Or.inr ⟨_, List.mem_cons_self, _, rfl, trivial⟩
                    | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, trivial⟩
                    | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, trivial⟩
                    | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl, trivial⟩
                · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals first
                    | exact Or.inl ⟨_, by omega, rfl⟩
                    | exact Or.inr ⟨_, List.mem_cons_self, _, rfl, trivial⟩
                    | exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, trivial⟩
                    | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, trivial⟩
                    | exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), _, rfl, trivial⟩
                · intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (try rfl) <;> (try cases h) <;> (dsimp only at h; injection h with hi hs; first | omega | cases hs)
                · intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (try rfl) <;> (try cases h) <;> (dsimp only at h; injection h with hi hs; first | omega | cases hs)
                · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hut, hvt, isOutPort]
                · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hut, hvt, isInPort]
              cases ord with
              | eq =>
                exact hmk [] [⟨.sock 0, .sock 2, em.weight⟩, ⟨.sock 1, .sock 3, em.weight⟩] net.nextId
                  (fun _ h => nomatch h) (fun _ h => nomatch h) (Nat.le_refl _) (by rw [hut, hvt]; decide)
                  (by rw [hut]; trivial) (by rw [hvt]; trivial)
                  (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact Or.inl ⟨_, by omega, rfl⟩)
                  (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> exact Or.inl ⟨_, by omega, rfl⟩)
                  (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                  (by intro a ha b hb h; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> (try rfl) <;> cases h)
                  (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isOutPort])
                  (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> simp [hut, hvt, isInPort])
              | lt => exact hcomm false
              | gt => exact hcomm true

theorem stepFamNet_struct {net : FamNet} (hs : FamNetStruct net)
    (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign) :
    FamNetStruct (stepFamNet net uid vid B_fam ord) :=
  contractFamSockets4_struct (stepFamStage1_struct hs uid vid B_fam ord)

/-! ### Stage-1 `GermInvariant` Preservation Across ALL 9 Core `OpNet` Rules (`[机证]`) -/

private theorem twalk_transport_cast {G : TGraph} {u1 u2 v1 v2 : G.V}
    (hu : u1 = u2) (hv : v1 = v2) (p : TWalk G u1 v1) :
    ∃ q : TWalk G u2 v2, ∀ (x : G.E u1), q.transport (hu ▸ x) = (hv ▸ p.transport x) := by
  subst hu; subst hv; exact ⟨p, fun _ => rfl⟩

private theorem expV_cast_eq_t {r0 : UnitR} {u v : ExpV} (h : u = v) (ht : u.t = v.t) (g : Germ r0 u.t) :
    (h ▸ g : Germ r0 v.t) = (ht ▸ g : Germ r0 v.t) := by
  subst h; rfl

private theorem germ_cast_symm_cancel {r0 : UnitR} {a b : PReal} (h : a = b) (g : Germ r0 a) :
    (h.symm ▸ (h ▸ g : Germ r0 b) : Germ r0 a) = g := by
  subst h; rfl

private theorem germ_cast_trans {r0 : UnitR} {a b c : PReal} (h1 : a = b) (h2 : b = c) (g : Germ r0 a) :
    (h2 ▸ (h1 ▸ g : Germ r0 b) : Germ r0 c) = ((h1.trans h2) ▸ g : Germ r0 c) := by
  subst h1; subst h2; rfl

private theorem germHomeo_cast_arg {F : HomeoFam} {r0 : UnitR} {a b : PReal} (h : a = b) (g : Germ r0 a) :
    germHomeo F (h ▸ g : Germ r0 b) = (congrArg (F.atR r0).fwd h ▸ germHomeo F g) := by
  subst h; rfl

private theorem germAddOne_cast_arg {r0 : UnitR} {a b : PReal} (h : a = b) (g : Germ r0 a) :
    germAddOne (h ▸ g : Germ r0 b) = (congrArg PReal.one.add h ▸ germAddOne g) := by
  subst h; rfl

private theorem germSubOne_cast_arg {r0 : UnitR} {a b : PReal} (h : a = b) (ha : PReal.one.lt a) (hb : PReal.one.lt b)
    (g : Germ r0 a) :
    germSubOne hb (h ▸ g : Germ r0 b) = ((by subst h; rfl : PReal.sub a PReal.one ha = PReal.sub b PReal.one hb) ▸ germSubOne ha g) := by
  subst h; rfl

private theorem germ_cast_apply_eq {r0 : UnitR} {a b c : PReal} (h1 : a = b) (h2 : a = c) (h3 : b = c) (g : Germ r0 a) :
    (h3 ▸ (h1 ▸ g : Germ r0 b) : Germ r0 c) = (h2 ▸ g : Germ r0 c) := by
  subst h1; subst h3; rfl

private theorem germ_cast_nested3 {r0 : UnitR} {a b c d : PReal}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : a = d) (g : Germ r0 a) :
    (h4 ▸ g : Germ r0 d) = (h3 ▸ (h2 ▸ (h1 ▸ g : Germ r0 b) : Germ r0 c) : Germ r0 d) := by
  subst h1; subst h2; subst h3; rfl

private theorem exp_twalk_cast {net : FamNet} {r0 : UnitR} {u1 u2 v1 v2 : ExpV}
    (hu : u1 = u2) (hv : v1 = v2) (p : TWalk (expandedGraph net r0) u1 v1) :
    ∃ q : TWalk (expandedGraph net r0) u2 v2,
      ∀ (x : Germ r0 u2.t), (q.transport x : Germ r0 v2.t) =
        (congrArg ExpV.t hv ▸ (p.transport (congrArg ExpV.t hu.symm ▸ x : Germ r0 u1.t) : Germ r0 v1.t) : Germ r0 v2.t) := by
  subst hu; subst hv; exact ⟨p, fun _ => rfl⟩

private theorem expMark_congr {net : FamNet} {r0 : UnitR} {x y : ExpV} (h : x = y) {m : Germ r0 y.t}
    (hm : expMark net r0 y = some m) :
    expMark net r0 x = some (congrArg ExpV.t h.symm ▸ m : Germ r0 x.t) := by
  subst h; exact hm

private theorem pushTail_idFam {r0 : UnitR} {t : PReal} {S : TailS} (hS : TailValid t S) :
    pushTail (HomeoFam.idFam.atR r0) t S = S :=
  pushTail_id hS

/-- Helper: transport across a single `ExpEdge.wire` with arbitrary endpoint equalities. -/
private theorem exp_wire_walk {net : FamNet} {r0 : UnitR} {e : FamWire} (he : e ∈ net.wires)
    {t : PReal} {S : TailS} (hS : TailValid t S) {u v : ExpV}
    (hu : (⟨e.src, t, S, hS⟩ : ExpV) = u)
    (hv : (⟨e.dst, (e.weight.atR r0).fwd t, pushTail (e.weight.atR r0) t S, pushTail_valid _ _ _⟩ : ExpV) = v) :
    ∃ p : TWalk (expandedGraph net r0) u v,
      ∀ (x : Germ r0 u.t), p.transport x =
        ((show (e.weight.atR r0).fwd t = v.t from congrArg ExpV.t hv) ▸
          germHomeo e.weight ((show u.t = t from congrArg ExpV.t hu.symm) ▸ x : Germ r0 t) : Germ r0 v.t) := by
  subst hu; subst hv
  exact ⟨TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.wire (r0 := r0) e he t S hS) (.nil _), fun _ => rfl⟩

/-- Helper: backward transport across a single `ExpEdge.wire` with arbitrary endpoint equalities. -/
private theorem exp_wire_bwd_walk {net : FamNet} {r0 : UnitR} {e : FamWire} (he : e ∈ net.wires)
    {y : PReal} {S : TailS} (hS : TailValid y S) {u v : ExpV}
    (hu : (⟨e.dst, y, S, hS⟩ : ExpV) = u)
    (hv : (⟨e.src, (e.weight.atR r0).bwd y, pushTail (e.weight.atR r0).inv y S, pushTail_valid (e.weight.atR r0).inv y S⟩ : ExpV) = v) :
    ∃ p : TWalk (expandedGraph net r0) u v,
      ∀ (x : Germ r0 u.t), p.transport x =
        ((show (e.weight.atR r0).bwd y = v.t from congrArg ExpV.t hv) ▸
          germHomeo e.weight.inv ((show u.t = y from congrArg ExpV.t hu.symm) ▸ x : Germ r0 y) : Germ r0 v.t) := by
  subst hu; subst hv
  let t := (e.weight.atR r0).bwd y
  let St := pushTail (e.weight.atR r0).inv y S
  have hSt : TailValid t St := pushTail_valid (e.weight.atR r0).inv y S
  let edge : ExpEdge net r0 := .wire e he t St hSt
  have hdst : edge.dst = ⟨e.dst, y, S, hS⟩ := ExpV.ext rfl ((e.weight.atR r0).fwd_bwd y) (pushTail_fwd_bwd _ hS)
  obtain ⟨p, hp⟩ := twalk_transport_cast (G := expandedGraph net r0) hdst rfl (TWalk.bwdStep (G := expandedGraph net r0) edge (.nil _))
  refine ⟨p, fun x => ?_⟩
  have hx := hp ((hdst.symm ▸ x : Germ r0 edge.dst.t))
  rw [expV_cast_eq_t hdst (congrArg ExpV.t hdst), expV_cast_eq_t hdst.symm (congrArg ExpV.t hdst.symm),
      germ_cast_symm_cancel] at hx
  rw [hx]; dsimp only [TWalk.transport, expandedGraph, ExpEdge.bwd]
  have hcast : ∀ {a : PReal} (hab : a = y) (hbf : (e.weight.atR r0).bwd a = t) (g : Germ r0 y),
      (hbf ▸ germHomeo e.weight.inv (hab.symm ▸ g : Germ r0 a) : Germ r0 t) = germHomeo e.weight.inv g := by
    intro a hab; subst hab; intro _ _; rfl
  exact hcast ((e.weight.atR r0).fwd_bwd y) ((e.weight.atR r0).bwd_fwd t) x

/-- Helper: `u.fanPass.rev` or `u.fanPush` walk from `(u.p_{slot}, t, S)` to `(u.p0, t, consIf t (u.fanPt r0) slot S)`. -/
private theorem exp_fan_in_walk {net : FamNet} {r0 : UnitR} {u : FamNode}
    (hu : u ∈ net.nodes) (hfan : u.tag = .posTag .dupPos ∨ u.tag = .negTag .dupNeg)
    (slot : Bool) (t : PReal) (S : TailS) (hS : TailValid t S) :
    ∃ p : TWalk (expandedGraph net r0)
      ⟨.node u.id (if slot then .p2 else .p1), t, S, hS⟩
      ⟨.node u.id .p0, t, consIf t (u.fanPt.fn r0) slot S, consIf_valid t _ slot hS⟩,
      ∀ x, p.transport x = x := by
  by_cases hle : t.le (u.fanPt.fn r0)
  · have hdst : (ExpEdge.fanPush u hu hfan slot t S hS hle).dst =
        ⟨.node u.id .p0, t, consIf t (u.fanPt.fn r0) slot S, consIf_valid t _ slot hS⟩ :=
      ExpV.ext rfl rfl (by dsimp only [ExpEdge.dst, consIf]; rw [if_pos hle])
    obtain ⟨p, hp⟩ := twalk_transport_cast (G := expandedGraph net r0) rfl hdst
      (TWalk.fwdStep (G := expandedGraph net r0) (ExpEdge.fanPush u hu hfan slot t S hS hle) (.nil _))
    exact ⟨p, fun x => by rw [hp x, expV_cast_eq_t hdst rfl]; rfl⟩
  · have hgt : (u.fanPt.fn r0).lt t := PReal.not_le_iff_lt.mp hle
    have hsrc : (ExpEdge.fanPass u hu hfan slot t S hS hgt).src =
        ⟨.node u.id .p0, t, consIf t (u.fanPt.fn r0) slot S, consIf_valid t _ slot hS⟩ :=
      ExpV.ext rfl rfl (by dsimp only [ExpEdge.src, consIf]; rw [if_neg hle])
    obtain ⟨p, hp⟩ := twalk_transport_cast (G := expandedGraph net r0) rfl hsrc
      (TWalk.bwdStep (G := expandedGraph net r0) (ExpEdge.fanPass u hu hfan slot t S hS hgt) (.nil _))
    exact ⟨p, fun x => by rw [hp x, expV_cast_eq_t hsrc rfl]; rfl⟩

/-- Helper: reverse of `exp_fan_in_walk`, from `(u.p0, t, consIf t (u.fanPt r0) slot S)` to `(u.p_{slot}, t, S)`. -/
private theorem exp_fan_out_walk {net : FamNet} {r0 : UnitR} {u : FamNode}
    (hu : u ∈ net.nodes) (hfan : u.tag = .posTag .dupPos ∨ u.tag = .negTag .dupNeg)
    (slot : Bool) (t : PReal) (S : TailS) (hS : TailValid t S) :
    ∃ p : TWalk (expandedGraph net r0)
      ⟨.node u.id .p0, t, consIf t (u.fanPt.fn r0) slot S, consIf_valid t _ slot hS⟩
      ⟨.node u.id (if slot then .p2 else .p1), t, S, hS⟩,
      ∀ x, p.transport x = x := by
  obtain ⟨p, hp⟩ := exp_fan_in_walk (r0 := r0) hu hfan slot t S hS
  refine ⟨p.rev, fun x => ?_⟩
  have h1 := TWalk.transport_rev_fwd p x; rwa [hp x] at h1

/-- Helper: backward `lamInt` walk from `(u.p_{slot}, t, S)` (`1 < t`) to `(u.p0, t - 1, pushSubOne t ht S)`. -/
private theorem exp_lam_bwd_walk {net : FamNet} {r0 : UnitR} {u : FamNode}
    (hu : u ∈ net.nodes) (htag : u.tag = .posTag .lam)
    (slot : Bool) {t : PReal} (ht : PReal.one.lt t) (S : TailS) (hS : TailValid t S) :
    ∃ p : TWalk (expandedGraph net r0)
      ⟨.node u.id (if slot then .p2 else .p1), t, S, hS⟩
      ⟨.node u.id .p0, PReal.sub t PReal.one ht, pushSubOne t ht S, pushSubOne_valid t ht S⟩,
      ∀ x, p.transport x = germSubOne ht x := by
  let t' := PReal.sub t PReal.one ht
  let S' := pushSubOne t ht S
  have hS' : TailValid t' S' := pushSubOne_valid t ht S
  let edge : ExpEdge net r0 := .lamInt u hu htag slot t' S' hS'
  have hdst : edge.dst = ⟨.node u.id (if slot then .p2 else .p1), t, S, hS⟩ :=
    ExpV.ext rfl (preal_one_add_sub_one ht) (pushAddOne_pushSubOne ht hS)
  obtain ⟨p, hp⟩ := twalk_transport_cast (G := expandedGraph net r0) hdst rfl (TWalk.bwdStep (G := expandedGraph net r0) edge (.nil _))
  refine ⟨p, fun x => ?_⟩
  have hx := hp (hdst.symm ▸ x : Germ r0 edge.dst.t)
  rw [expV_cast_eq_t hdst (congrArg ExpV.t hdst), expV_cast_eq_t hdst.symm (congrArg ExpV.t hdst.symm),
      germ_cast_symm_cancel] at hx
  rw [hx]; dsimp only [TWalk.transport, expandedGraph, ExpEdge.bwd]
  have hcast : ∀ {a : PReal} (hab : a = t) (ha : PReal.one.lt a)
      (hsub : PReal.sub a PReal.one ha = t') (g : Germ r0 t),
      (hsub ▸ germSubOne ha (hab.symm ▸ g : Germ r0 a) : Germ r0 t') = germSubOne ht g := by
    intro a hab; subst hab; intro _ _ _; rfl
  exact hcast (preal_one_add_sub_one ht) (PReal.lt_add_right PReal.one t') (preal_add_one_sub_one t') x

/-- Helper: `unDetach4V uid vid` on any `ExpV`. -/
private def unDetach4V (uid vid : Nat) (x : ExpV) : ExpV :=
  ⟨unDetach4 uid vid x.ep, x.t, x.S, x.htail⟩

/-- Shared `baseWires` & `baseNodes` edge-mapping helper for ALL 9 Stage-1 rules! -/
private theorem base_wire_walk_of_old {net : FamNet} {r0 : UnitR} (hs : FamNetStruct net)
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hup0 : isOutPort u.tag .p0) (hvp0 : isInPort v.tag .p0)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0)
    (f : ExpV → ExpV) (R : (x : ExpV) → Germ r0 (f x).t → Germ r0 x.t)
    (hf_old : ∀ x : ExpV, (∀ nid sl, x.ep = .node nid sl → nid < net.nextId) → f x = unDetach4V uid vid x)
    (hR_old : ∀ (x : ExpV) (hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId) (g : Germ r0 (f x).t),
      R x g = (congrArg ExpV.t (hf_old x hok) ▸ g : Germ r0 x.t))
    {ew' : FamWire} (hew' : ew' ∈ remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires))
    (t : PReal) (S : TailS) (hS : TailValid t S) :
    ∃ p : TWalk (expandedGraph net r0) (f ⟨ew'.src, t, S, hS⟩)
      (f ⟨ew'.dst, (ew'.weight.atR r0).fwd t, pushTail (ew'.weight.atR r0) t S, pushTail_valid _ _ _⟩),
      ∀ g, germHomeo ew'.weight (R ⟨ew'.src, t, S, hS⟩ g) =
        R ⟨ew'.dst, (ew'.weight.atR r0).fwd t, pushTail (ew'.weight.atR r0) t S, pushTail_valid _ _ _⟩ (p.transport g) := by
  obtain ⟨hbn, _, hbw, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  obtain ⟨e, he, _, heq, hus, hud, hsp, hdp⟩ := hbw ew' hew'
  have hok_s : ∀ nid sl, ew'.src = .node nid sl → nid < net.nextId := by
    intro nid sl h; rcases hsp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨nd, hnd, _, h1, _⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; injection h with hi; rw [← hi]; exact (hbn nd hnd).2.2.2
  have hok_d : ∀ nid sl, ew'.dst = .node nid sl → nid < net.nextId := by
    intro nid sl h; rcases hdp with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | h1 | ⟨nd, hnd, _, h1, _⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h
    · rw [h1] at h; injection h with hi; rw [← hi]; exact (hbn nd hnd).2.2.2
  let src' : ExpV := ⟨ew'.src, t, S, hS⟩
  let dst' : ExpV := ⟨ew'.dst, (ew'.weight.atR r0).fwd t, pushTail (ew'.weight.atR r0) t S, pushTail_valid _ _ _⟩
  have hfs : f src' = ⟨e.src, t, S, hS⟩ := (hf_old src' hok_s).trans (ExpV.ext hus rfl rfl)
  have hwe : ew'.weight = e.weight := by simpa using congrArg FamWire.weight heq
  have hfd : f dst' = ⟨e.dst, (e.weight.atR r0).fwd t, pushTail (e.weight.atR r0) t S, pushTail_valid _ _ _⟩ :=
    (hf_old dst' hok_d).trans (ExpV.ext hud (by dsimp only [unDetach4V, dst']; rw [hwe]) (by dsimp only [unDetach4V, dst']; rw [hwe]))
  obtain ⟨p, hp⟩ := exp_wire_walk (r0 := r0) he hS hfs.symm hfd.symm
  refine ⟨p, fun g => ?_⟩
  rw [hR_old src' hok_s g, hR_old dst' hok_d (p.transport g), hp g]
  have hcast_eq : ∀ (W1 W2 : HomeoFam) (hW : W1 = W2) (a b c : PReal)
      (h1 : a = t) (h2 : b = (W1.atR r0).fwd t) (h3 : b = (W2.atR r0).fwd t) (x : Germ r0 a),
      germHomeo W1 (h1 ▸ x : Germ r0 t) = (h2 ▸ (h3.symm ▸ germHomeo W2 (h1 ▸ x : Germ r0 t) : Germ r0 b) : Germ r0 ((W1.atR r0).fwd t)) := by
    intro W1 W2 hW; subst hW; intro a b c h1 h2 h3 x; subst h1; subst h2; rfl
  exact hcast_eq ew'.weight e.weight hwe (f src').t (f dst').t ((e.weight.atR r0).fwd t)
    (congrArg ExpV.t (hf_old src' hok_s)) (congrArg ExpV.t (hf_old dst' hok_d)) (congrArg ExpV.t hfd) g

/-- Shared `baseNodes` internal-edge walk helper for ALL 9 Stage-1 rules! -/
private theorem base_node_edge_of_old {net net' : FamNet} {r0 : UnitR} (hs : FamNetStruct net)
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hup0 : isOutPort u.tag .p0) (hvp0 : isInPort v.tag .p0)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0)
    (f : ExpV → ExpV) (R : (x : ExpV) → Germ r0 (f x).t → Germ r0 x.t)
    (hf_old : ∀ x : ExpV, (∀ nid sl, x.ep = .node nid sl → nid < net.nextId) → f x = unDetach4V uid vid x)
    (hR_old : ∀ (x : ExpV) (hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId) (g : Germ r0 (f x).t),
      R x g = (congrArg ExpV.t (hf_old x hok) ▸ g : Germ r0 x.t))
    {nd : FamNode} (hnd : nd ∈ removeFamNodes uid vid net.nodes) :
    (∀ hnd' htag slot t S hS,
      ∃ p : TWalk (expandedGraph net r0) (f (ExpEdge.lamInt (net := net') (r0 := r0) nd hnd' htag slot t S hS).src)
        (f (ExpEdge.lamInt (net := net') (r0 := r0) nd hnd' htag slot t S hS).dst),
        ∀ g, germAddOne (R _ g) = R _ (p.transport g)) ∧
    (∀ hnd' htag slot t S hS hgt,
      ∃ p : TWalk (expandedGraph net r0) (f (ExpEdge.appInt (net := net') (r0 := r0) nd hnd' htag slot t S hS hgt).src)
        (f (ExpEdge.appInt (net := net') (r0 := r0) nd hnd' htag slot t S hS hgt).dst),
        ∀ g, R _ g = R _ (p.transport g)) ∧
    (∀ hnd' hfan slot t S hS hgt,
      ∃ p : TWalk (expandedGraph net r0) (f (ExpEdge.fanPass (net := net') (r0 := r0) nd hnd' hfan slot t S hS hgt).src)
        (f (ExpEdge.fanPass (net := net') (r0 := r0) nd hnd' hfan slot t S hS hgt).dst),
        ∀ g, R _ g = R _ (p.transport g)) ∧
    (∀ hnd' hfan slot t S hS hle,
      ∃ p : TWalk (expandedGraph net r0) (f (ExpEdge.fanPush (net := net') (r0 := r0) nd hnd' hfan slot t S hS hle).src)
        (f (ExpEdge.fanPush (net := net') (r0 := r0) nd hnd' hfan slot t S hS hle).dst),
        ∀ g, R _ g = R _ (p.transport g)) := by
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  obtain ⟨hnd_m, _, _, hnd_lt⟩ := hbn nd hnd
  have hok : ∀ sl nid sl', (PortEndpoint.node nd.id sl) = .node nid sl' → nid < net.nextId := by
    intro _ _ _ h; injection h with hi; exact hi ▸ hnd_lt
  have hfs_eq : ∀ sl t S hS, f ⟨.node nd.id sl, t, S, hS⟩ = ⟨.node nd.id sl, t, S, hS⟩ :=
    fun sl t S hS => hf_old ⟨.node nd.id sl, t, S, hS⟩ (hok sl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnd' htag slot t S hS
    let e0 : ExpEdge net r0 := .lamInt nd hnd_m htag slot t S hS
    obtain ⟨p, hp⟩ := exp_twalk_cast
      (hfs_eq .p0 t S hS).symm (hfs_eq (if slot then .p2 else .p1) _ _ _).symm (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
    refine ⟨p, fun g => ?_⟩
    change germAddOne (R ⟨.node nd.id .p0, t, S, hS⟩ g) = R ⟨.node nd.id (if slot then .p2 else .p1), PReal.one.add t, pushAddOne t S, pushAddOne_valid t S⟩ (p.transport g)
    rw [hR_old ⟨.node nd.id .p0, t, S, hS⟩ (hok .p0) g,
        hR_old ⟨.node nd.id (if slot then .p2 else .p1), PReal.one.add t, pushAddOne t S, pushAddOne_valid t S⟩ (hok (if slot then .p2 else .p1)) (p.transport g),
        hp g, germ_cast_symm_cancel]; rfl
  · intro hnd' htag slot t S hS hgt
    let e0 : ExpEdge net r0 := .appInt nd hnd_m htag slot t S hS hgt
    obtain ⟨p, hp⟩ := exp_twalk_cast
      (hfs_eq .p0 t S hS).symm (hfs_eq (if slot then .p2 else .p1) t S hS).symm (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
    refine ⟨p, fun g => ?_⟩
    change R ⟨.node nd.id .p0, t, S, hS⟩ g = R ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩ (p.transport g)
    rw [hR_old ⟨.node nd.id .p0, t, S, hS⟩ (hok .p0) g,
        hR_old ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩ (hok (if slot then .p2 else .p1)) (p.transport g),
        hp g, germ_cast_symm_cancel]; rfl
  · intro hnd' hfan slot t S hS hgt
    let e0 : ExpEdge net r0 := .fanPass nd hnd_m hfan slot t S hS hgt
    obtain ⟨p, hp⟩ := exp_twalk_cast
      (hfs_eq .p0 t S hS).symm (hfs_eq (if slot then .p2 else .p1) t S hS).symm (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
    refine ⟨p, fun g => ?_⟩
    change R ⟨.node nd.id .p0, t, S, hS⟩ g = R ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩ (p.transport g)
    rw [hR_old ⟨.node nd.id .p0, t, S, hS⟩ (hok .p0) g,
        hR_old ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩ (hok (if slot then .p2 else .p1)) (p.transport g),
        hp g, germ_cast_symm_cancel]; rfl
  · intro hnd' hfan slot t S hS hle
    let e0 : ExpEdge net r0 := .fanPush nd hnd_m hfan slot t S hS hle
    obtain ⟨p, hp⟩ := exp_twalk_cast
      (hfs_eq (if slot then .p2 else .p1) t S hS).symm (hfs_eq .p0 t _ _).symm (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
    refine ⟨p, fun g => ?_⟩
    change R ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩ g = R ⟨.node nd.id .p0, t, consAt (nd.fanPt.fn r0) slot S, consAt_valid hle slot hS⟩ (p.transport g)
    rw [hR_old ⟨.node nd.id (if slot then .p2 else .p1), t, S, hS⟩ (hok (if slot then .p2 else .p1)) g,
        hR_old ⟨.node nd.id .p0, t, consAt (nd.fanPt.fn r0) slot S, consAt_valid hle slot hS⟩ (hok .p0) (p.transport g),
        hp g, germ_cast_symm_cancel]; rfl

/-- Rule Group 1: All 5 ERA rules preserve `GermInvariant` (uniformly via `idFam` dead-end collapse). -/
private theorem stepStage1_era_preserves {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hup0 : isOutPort u.tag .p0) (hvp0 : isInPort v.tag .p0)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0)
    (newNs : List FamNode) (newWs : List FamWire) (nNext : Nat)
    (hnewN_era : ∀ nd ∈ newNs, (nd.tag = .posTag .eraPos ∨ nd.tag = .negTag .eraNeg) ∧ net.nextId ≤ nd.id)
    (mapEp : PortEndpoint → PortEndpoint)
    (hmap_old : ∀ ep, (∀ nid sl, ep = .node nid sl → nid < net.nextId) → mapEp ep = unDetach4 uid vid ep)
    (hnewW_id : ∀ w ∈ newWs, w.weight = HomeoFam.idFam ∧ mapEp w.src = mapEp w.dst) :
    GermInvariant (expandedGraph ⟨newNs ++ removeFamNodes uid vid net.nodes,
      newWs ++ remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
      nNext, net.nextFanId, net.eventClock + 1⟩ r0) := by
  let net' : FamNet := ⟨newNs ++ removeFamNodes uid vid net.nodes,
    newWs ++ remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
    nNext, net.nextFanId, net.eventClock + 1⟩
  let f : ExpV → ExpV := fun x => ⟨mapEp x.ep, x.t, x.S, x.htail⟩
  have hf_old : ∀ x : ExpV, (∀ nid sl, x.ep = .node nid sl → nid < net.nextId) → f x = unDetach4V uid vid x :=
    fun x hok => ExpV.ext (hmap_old x.ep hok) rfl rfl
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  apply localReplacement_exists_preserves_germInvariant (G := expandedGraph net r0) (G' := expandedGraph net' r0)
    hI f (fun _ g => g) (fun _ g => g) (fun _ _ => rfl)
  · intro e'
    cases e' with
    | wire ew hew t S hS =>
      rcases List.mem_append.mp hew with hnew | hbase
      · obtain ⟨hw, hep⟩ := hnewW_id ew hnew
        have hdst_eq : f (ExpEdge.wire (r0 := r0) ew hew t S hS).src = f (ExpEdge.wire (r0 := r0) ew hew t S hS).dst :=
          ExpV.ext hep (by dsimp only [f, ExpEdge.src, ExpEdge.dst]; rw [hw]; rfl) (by dsimp only [f, ExpEdge.src, ExpEdge.dst]; rw [hw]; exact (pushTail_id hS).symm)
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) hdst_eq
        refine ⟨p, fun g => ?_⟩
        rw [hp g, expV_cast_eq_t hdst_eq (congrArg ExpV.t hdst_eq)]
        have hwf_id : ∀ (W : HomeoFam) (hW : W = HomeoFam.idFam) (ht : t = (W.atR r0).fwd t) (x : Germ r0 t),
            germHomeo W x = (ht ▸ x : Germ r0 ((W.atR r0).fwd t)) := by
          intro W hW; subst hW; intro _ x; exact germHomeo_id x
        exact hwf_id ew.weight hw (congrArg ExpV.t hdst_eq) g
      · exact base_wire_walk_of_old hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) hf_old
          (fun _ _ _ => rfl) hbase t S hS
    | lamInt nd hnd htag slot t S hS =>
      rcases List.mem_append.mp hnd with h1 | h2
      · rcases (hnewN_era nd h1).1 with h | h <;> (rw [h] at htag; cases htag)
      · exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) hf_old (fun _ _ _ => rfl) h2).1 hnd htag slot t S hS
    | appInt nd hnd htag slot t S hS hgt =>
      rcases List.mem_append.mp hnd with h1 | h2
      · rcases (hnewN_era nd h1).1 with h | h <;> (rw [h] at htag; cases htag)
      · exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) hf_old (fun _ _ _ => rfl) h2).2.1 hnd htag slot t S hS hgt
    | fanPass nd hnd hfan slot t S hS hgt =>
      rcases List.mem_append.mp hnd with h1 | h2
      · rcases (hnewN_era nd h1).1 with h | h <;> rcases hfan with hf | hf <;> (rw [h] at hf; cases hf)
      · exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) hf_old (fun _ _ _ => rfl) h2).2.2.1 hnd hfan slot t S hS hgt
    | fanPush nd hnd hfan slot t S hS hle =>
      rcases List.mem_append.mp hnd with h1 | h2
      · rcases (hnewN_era nd h1).1 with h | h <;> rcases hfan with hf | hf <;> (rw [h] at hf; cases hf)
      · exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) hf_old (fun _ _ _ => rfl) h2).2.2.2 hnd hfan slot t S hS hle
  · intro x ⟨ht1, nd, hnd, hep⟩
    rcases List.mem_append.mp hnd with h1 | h2
    · rcases (hnewN_era nd h1).1 with h | h <;> rcases hep with ⟨htg, _⟩ | ⟨htg, _⟩ <;> (rw [h] at htg; cases htg)
    · have hlt := (hbn nd h2).2.2.2
      have hfx : f x = x := by
        refine (hf_old x ?_).trans (ExpV.ext ?_ rfl rfl)
        · intro nid sl heq; rcases hep with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h] at heq; injection heq with hi; exact hi ▸ hlt)
        · dsimp only [unDetach4V]; rcases hep with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)
      rw [hfx]; exact ⟨ht1, nd, (hbn nd h2).1, hep⟩
  · intro x y ⟨_, ndx, hndx, hepx⟩ ⟨_, ndy, hndy, hepy⟩ hfeq
    have hfx : f x = x := by
      rcases List.mem_append.mp hndx with h1 | h2
      · rcases (hnewN_era ndx h1).1 with h | h <;> rcases hepx with ⟨htg, _⟩ | ⟨htg, _⟩ <;> (rw [h] at htg; cases htg)
      · have hlt := (hbn ndx h2).2.2.2
        refine (hf_old x ?_).trans (ExpV.ext ?_ rfl rfl)
        · intro nid sl heq; rcases hepx with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h] at heq; injection heq with hi; exact hi ▸ hlt)
        · dsimp only [unDetach4V]; rcases hepx with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)
    have hfy : f y = y := by
      rcases List.mem_append.mp hndy with h1 | h2
      · rcases (hnewN_era ndy h1).1 with h | h <;> rcases hepy with ⟨htg, _⟩ | ⟨htg, _⟩ <;> (rw [h] at htg; cases htg)
      · have hlt := (hbn ndy h2).2.2.2
        refine (hf_old y ?_).trans (ExpV.ext ?_ rfl rfl)
        · intro nid sl heq; rcases hepy with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h] at heq; injection heq with hi; exact hi ▸ hlt)
        · dsimp only [unDetach4V]; rcases hepy with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)
    rwa [hfx, hfy] at hfeq
  · intro x m' hm'
    have hex : expHasMark net' r0 x := by
      unfold expandedGraph expMark at hm'; dsimp only at hm'; split at hm'; assumption; cases hm'
    have ⟨nd, hnd, hfan, hep, ht, hS⟩ := hex
    rcases List.mem_append.mp hnd with h1 | h2
    · rcases (hnewN_era nd h1).1 with h | h <;> rcases hfan with hf | hf <;> (rw [h] at hf; cases hf)
    · have hfx : f x = x := (hf_old x (fun nid _ h => by rw [hep] at h; injection h with hi; exact hi ▸ (hbn nd h2).2.2.2)).trans
        (ExpV.ext (by dsimp only [unDetach4V]; rw [hep]; rfl) rfl rfl)
      unfold expandedGraph expMark at hm'; dsimp only at hm'; rw [dif_pos hex] at hm'
      have hspec := Classical.choose_spec hex
      have hch_b : Classical.choose hex ∈ removeFamNodes uid vid net.nodes := by
        rcases List.mem_append.mp hspec.1 with h1 | h2
        · rcases (hnewN_era _ h1).1 with h | h <;> rcases hspec.2.1 with hf | hf <;> (rw [h] at hf; cases hf)
        · exact h2
      have hch_eq : Classical.choose hex = nd :=
        hs.wf.nodup _ (hbn _ hch_b).1 nd (hbn nd h2).1 (by have := hspec.2.2.1.symm.trans hep; injection this)
      injection hm' with hm'_eq
      refine ⟨m', ?_, rfl⟩
      change expMark net r0 (f x) = some m'
      have hm_eq := expMark_eq_some_of_node hs.wf (hbn nd h2).1 hfan hep ht hS
      have hc := expMark_congr hfx hm_eq
      rw [hc, ← hm'_eq]; congr 1
      have hmk : ∀ (n1 n2 : FamNode) (h12 : n1 = n2) (h1 : n1.fanPt.fn r0 = x.t) (h2 : n2.fanPt.fn r0 = x.t),
          Germ.mk n1.fanPt.fn (n1.fanPt.cont r0) h1 = Germ.mk n2.fanPt.fn (n2.fanPt.cont r0) h2 := by
        intro n1 n2 h12; subst h12; intro _ _; rfl
      exact hmk nd _ hch_eq.symm ht.symm hspec.2.2.2.1.symm

/-- Rule 6: `ANN` (`dupPos_dupNeg` with `W(p_u) = p_v`) preserves `GermInvariant`! -/
private theorem stepStage1_ann_preserves {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0)
    (heq_pt : (em.weight.atR r0).fwd (u.fanPt.fn r0) = v.fanPt.fn r0) :
    GermInvariant (expandedGraph ⟨removeFamNodes uid vid net.nodes,
      ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ ::
        remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
      net.nextId, net.nextFanId, net.eventClock + 1⟩ r0) := by
  let net' : FamNet := ⟨removeFamNodes uid vid net.nodes,
    ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ ::
      remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
    net.nextId, net.nextFanId, net.eventClock + 1⟩
  have hup0 : isOutPort u.tag .p0 := by rw [hut]; trivial
  have hvp0 : isInPort v.tag .p0 := by rw [hvt]; trivial
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  let f : ExpV → ExpV := unDetach4V uid vid
  apply localReplacement_exists_preserves_germInvariant (G := expandedGraph net r0) (G' := expandedGraph net' r0)
    hI f (fun _ g => g) (fun _ g => g) (fun _ _ => rfl)
  · intro e'
    cases e' with
    | wire ew hew t S hS =>
      have hslot_walk : ∀ (slot : Bool),
          ∃ p : TWalk (expandedGraph net r0)
            ⟨.node uid (if slot then .p2 else .p1), t, S, hS⟩
            ⟨.node vid (if slot then .p2 else .p1), (em.weight.atR r0).fwd t, pushTail (em.weight.atR r0) t S, pushTail_valid _ _ _⟩,
            ∀ g, germHomeo em.weight g = p.transport g := by
        intro slot
        have h1 := exp_fan_in_walk (r0 := r0) hu (Or.inl hut) slot t S hS
        rw [huid] at h1
        have h2 : ∃ p : TWalk (expandedGraph net r0)
            ⟨.node uid .p0, t, consIf t (u.fanPt.fn r0) slot S, consIf_valid t _ slot hS⟩
            ⟨.node vid .p0, (em.weight.atR r0).fwd t,
              consIf ((em.weight.atR r0).fwd t) (v.fanPt.fn r0) slot (pushTail (em.weight.atR r0) t S),
              consIf_valid _ _ slot (pushTail_valid _ _ _)⟩,
            ∀ g, p.transport g = germHomeo em.weight g := by
          have hdst : (⟨em.dst, (em.weight.atR r0).fwd t, pushTail (em.weight.atR r0) t (consIf t (u.fanPt.fn r0) slot S),
              pushTail_valid _ _ _⟩ : ExpV) =
              ⟨.node vid .p0, (em.weight.atR r0).fwd t,
                consIf ((em.weight.atR r0).fwd t) (v.fanPt.fn r0) slot (pushTail (em.weight.atR r0) t S),
                consIf_valid _ _ slot (pushTail_valid _ _ _)⟩ :=
            ExpV.ext hemd rfl (by dsimp only; rw [pushTail_consIf, heq_pt])
          obtain ⟨p, hp⟩ := exp_wire_walk (r0 := r0) hem (consIf_valid t _ slot hS)
            (u := ⟨.node uid .p0, t, consIf t (u.fanPt.fn r0) slot S, consIf_valid t _ slot hS⟩)
            (ExpV.ext hems rfl rfl) hdst
          exact ⟨p, fun g => hp g⟩
        have h3 := exp_fan_out_walk (r0 := r0) hv (Or.inr hvt) slot ((em.weight.atR r0).fwd t)
          (pushTail (em.weight.atR r0) t S) (pushTail_valid _ _ _)
        rw [hvid] at h3
        obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
        obtain ⟨p123, hp123⟩ := twalk_comp_ex ⟨p12, hp12⟩ h3
        exact ⟨p123, fun g => (hp123 g).symm⟩
      rcases List.mem_cons.mp hew with rfl | hew1
      · exact hslot_walk false
      · rcases List.mem_cons.mp hew1 with rfl | hbase
        · exact hslot_walk true
        · exact base_wire_walk_of_old hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g)
            (fun _ _ => rfl) (fun _ _ _ => rfl) hbase t S hS
    | lamInt nd hnd htag slot t S hS =>
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).1 hnd htag slot t S hS
    | appInt nd hnd htag slot t S hS hgt =>
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).2.1 hnd htag slot t S hS hgt
    | fanPass nd hnd hfan slot t S hS hgt =>
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).2.2.1 hnd hfan slot t S hS hgt
    | fanPush nd hnd hfan slot t S hS hle =>
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).2.2.2 hnd hfan slot t S hS hle
  · intro x ⟨ht1, nd, hnd, hep⟩
    have hfx : f x = x := ExpV.ext (by dsimp only [f, unDetach4V]; rcases hep with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)) rfl rfl
    rw [hfx]; exact ⟨ht1, nd, (hbn nd hnd).1, hep⟩
  · intro x y ⟨_, _, _, hepx⟩ ⟨_, _, _, hepy⟩ hfeq
    have hfx : f x = x := ExpV.ext (by dsimp only [f, unDetach4V]; rcases hepx with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)) rfl rfl
    have hfy : f y = y := ExpV.ext (by dsimp only [f, unDetach4V]; rcases hepy with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)) rfl rfl
    rwa [hfx, hfy] at hfeq
  · intro x m' hm'
    have hex : expHasMark net' r0 x := by unfold expandedGraph expMark at hm'; dsimp only at hm'; split at hm'; assumption; cases hm'
    have ⟨nd, hnd, hfan, hep, ht, hS⟩ := hex
    have hfx : f x = x := ExpV.ext (by dsimp only [f, unDetach4V]; rw [hep]; rfl) rfl rfl
    unfold expandedGraph expMark at hm'; dsimp only at hm'; rw [dif_pos hex] at hm'
    have hspec := Classical.choose_spec hex
    have hch_eq : Classical.choose hex = nd :=
      hs.wf.nodup _ (hbn _ hspec.1).1 nd (hbn nd hnd).1 (by have := hspec.2.2.1.symm.trans hep; injection this)
    injection hm' with hm'_eq
    refine ⟨m', ?_, rfl⟩
    change expMark net r0 (f x) = some m'
    have hm_eq := expMark_eq_some_of_node hs.wf (hbn nd hnd).1 hfan hep ht hS
    have hc := expMark_congr hfx hm_eq
    rw [hc, ← hm'_eq]; congr 1
    have hmk : ∀ (n1 n2 : FamNode) (h12 : n1 = n2) (h1 : n1.fanPt.fn r0 = x.t) (h2 : n2.fanPt.fn r0 = x.t),
        Germ.mk n1.fanPt.fn (n1.fanPt.cont r0) h1 = Germ.mk n2.fanPt.fn (n2.fanPt.cont r0) h2 := by
      intro n1 n2 h12; subst h12; intro _ _; rfl
    exact hmk nd _ hch_eq.symm ht.symm hspec.2.2.2.1.symm

set_option maxHeartbeats 800000 in
/-- Rule 7: `COMM` (`dupPos_dupNeg` with `W(p_u) ≠ p_v`) preserves `GermInvariant`! -/
private theorem stepStage1_comm_preserves {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0)
    (hne_pt : (em.weight.atR r0).fwd (u.fanPt.fn r0) ≠ v.fanPt.fn r0)
    (rkN1 rkP1 : List Nat) :
    let pN := CurvePt.apply em.weight.inv v.fanPt
    let pP := CurvePt.apply em.weight u.fanPt
    let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
    GermInvariant (expandedGraph
      ⟨⟨cn0, .negTag .dupNeg, v.fanId, pN, v.reflKey⟩ ::
       ⟨cn1, .negTag .dupNeg, v.fanId, pN, rkN1⟩ ::
       ⟨cp0, .posTag .dupPos, u.fanId, pP, u.reflKey⟩ ::
       ⟨cp1, .posTag .dupPos, u.fanId, pP, rkP1⟩ :: removeFamNodes uid vid net.nodes,
       ⟨.sock 0, .node cn0 .p0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node cn1 .p0, HomeoFam.idFam⟩ ::
       ⟨.node cp0 .p0, .sock 2, HomeoFam.idFam⟩ :: ⟨.node cp1 .p0, .sock 3, HomeoFam.idFam⟩ ::
       ⟨.node cn0 .p1, .node cp0 .p1, em.weight⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, em.weight⟩ ::
       ⟨.node cn1 .p1, .node cp0 .p2, em.weight⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, em.weight⟩ ::
         remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
       net.nextId + 4, net.nextFanId, net.eventClock + 1⟩ r0) := by
  intro pN pP cn0 cn1 cp0 cp1
  let w := em.weight
  let W0 := w.atR r0
  let p_u := u.fanPt.fn r0
  let p_v := v.fanPt.fn r0
  have hup0 : isOutPort u.tag .p0 := by rw [hut]; trivial
  have hvp0 : isInPort v.tag .p0 := by rw [hvt]; trivial
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  have hpN_ne_pu : pN.fn r0 ≠ p_u := fun h => hne_pt (by have := congrArg W0.fwd h; rw [← this]; exact W0.fwd_bwd p_v)
  let Ncn0 : FamNode := ⟨cn0, .negTag .dupNeg, v.fanId, pN, v.reflKey⟩
  let Ncn1 : FamNode := ⟨cn1, .negTag .dupNeg, v.fanId, pN, rkN1⟩
  let Ncp0 : FamNode := ⟨cp0, .posTag .dupPos, u.fanId, pP, u.reflKey⟩
  let Ncp1 : FamNode := ⟨cp1, .posTag .dupPos, u.fanId, pP, rkP1⟩
  let net' : FamNet :=
    ⟨Ncn0 :: Ncn1 :: Ncp0 :: Ncp1 :: removeFamNodes uid vid net.nodes,
     ⟨.sock 0, .node cn0 .p0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node cn1 .p0, HomeoFam.idFam⟩ ::
     ⟨.node cp0 .p0, .sock 2, HomeoFam.idFam⟩ :: ⟨.node cp1 .p0, .sock 3, HomeoFam.idFam⟩ ::
     ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
     ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ ::
       remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
     net.nextId + 4, net.nextFanId, net.eventClock + 1⟩
  -- Vertex map `f` and fiber bijection `R / Rinv`!
  let f : ExpV → ExpV := fun x =>
    if x.ep = .node cn0 .p0 then ⟨.node vid .p0, W0.fwd x.t, pushTail W0 x.t (consIf x.t p_u false x.S), pushTail_valid _ _ _⟩
    else if x.ep = .node cn1 .p0 then ⟨.node vid .p0, W0.fwd x.t, pushTail W0 x.t (consIf x.t p_u true x.S), pushTail_valid _ _ _⟩
    else if x.ep = .node cp0 .p0 then ⟨.node uid .p0, W0.bwd x.t, pushTail W0.inv x.t (consIf x.t p_v false x.S), pushTail_valid W0.inv _ _⟩
    else if x.ep = .node cp1 .p0 then ⟨.node uid .p0, W0.bwd x.t, pushTail W0.inv x.t (consIf x.t p_v true x.S), pushTail_valid W0.inv _ _⟩
    else if x.ep = .node cn0 .p1 then ⟨.node uid .p0, x.t, consIf x.t p_u false (consIf x.t (pN.fn r0) false x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cn0 .p2 then ⟨.node uid .p0, x.t, consIf x.t p_u false (consIf x.t (pN.fn r0) true x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cn1 .p1 then ⟨.node uid .p0, x.t, consIf x.t p_u true (consIf x.t (pN.fn r0) false x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cn1 .p2 then ⟨.node uid .p0, x.t, consIf x.t p_u true (consIf x.t (pN.fn r0) true x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cp0 .p1 then ⟨.node vid .p0, x.t, consIf x.t p_v false (consIf x.t (pP.fn r0) false x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cp0 .p2 then ⟨.node vid .p0, x.t, consIf x.t p_v false (consIf x.t (pP.fn r0) true x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cp1 .p1 then ⟨.node vid .p0, x.t, consIf x.t p_v true (consIf x.t (pP.fn r0) false x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else if x.ep = .node cp1 .p2 then ⟨.node vid .p0, x.t, consIf x.t p_v true (consIf x.t (pP.fn r0) true x.S), consIf_valid _ _ _ (consIf_valid _ _ _ x.htail)⟩
    else unDetach4V uid vid x
  have hft_cn : ∀ x : ExpV, (x.ep = .node cn0 .p0 ∨ x.ep = .node cn1 .p0) → (f x).t = W0.fwd x.t := by
    intro x h; dsimp only [f]
    rcases h with h0 | h1
    · rw [if_pos h0]
    · rw [if_neg (by rw [h1]; intro h; injection h with hi; omega), if_pos h1]
  have hft_cp : ∀ x : ExpV, (x.ep = .node cp0 .p0 ∨ x.ep = .node cp1 .p0) → (f x).t = W0.bwd x.t := by
    intro x h; dsimp only [f]
    rcases h with h0 | h1
    · rw [if_neg (by rw [h0]; intro h; injection h with hi; omega),
          if_neg (by rw [h0]; intro h; injection h with hi; omega), if_pos h0]
    · rw [if_neg (by rw [h1]; intro h; injection h with hi; omega),
          if_neg (by rw [h1]; intro h; injection h with hi; omega),
          if_neg (by rw [h1]; intro h; injection h with hi; omega), if_pos h1]
  have hft_id : ∀ x : ExpV, ¬ (x.ep = .node cn0 .p0 ∨ x.ep = .node cn1 .p0) →
      ¬ (x.ep = .node cp0 .p0 ∨ x.ep = .node cp1 .p0) → (f x).t = x.t := by
    intro x hn1 hn2; dsimp only [f]
    rw [if_neg (fun h => hn1 (Or.inl h)), if_neg (fun h => hn1 (Or.inr h)),
        if_neg (fun h => hn2 (Or.inl h)), if_neg (fun h => hn2 (Or.inr h))]
    split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; rfl
  let R : (x : ExpV) → Germ r0 (f x).t → Germ r0 x.t := fun x g =>
    if h1 : x.ep = .node cn0 .p0 ∨ x.ep = .node cn1 .p0 then
      (W0.bwd_fwd x.t ▸ germHomeo w.inv (hft_cn x h1 ▸ g : Germ r0 (W0.fwd x.t)) : Germ r0 x.t)
    else if h2 : x.ep = .node cp0 .p0 ∨ x.ep = .node cp1 .p0 then
      (W0.fwd_bwd x.t ▸ germHomeo w (hft_cp x h2 ▸ g : Germ r0 (W0.bwd x.t)) : Germ r0 x.t)
    else (hft_id x h1 h2 ▸ g : Germ r0 x.t)
  let Rinv : (x : ExpV) → Germ r0 x.t → Germ r0 (f x).t := fun x g =>
    if h1 : x.ep = .node cn0 .p0 ∨ x.ep = .node cn1 .p0 then
      ((hft_cn x h1).symm ▸ germHomeo w g : Germ r0 (f x).t)
    else if h2 : x.ep = .node cp0 .p0 ∨ x.ep = .node cp1 .p0 then
      ((hft_cp x h2).symm ▸ germHomeo w.inv g : Germ r0 (f x).t)
    else ((hft_id x h1 h2).symm ▸ g : Germ r0 (f x).t)
  have hR_Rinv : ∀ x y, R x (Rinv x y) = y := by
    intro x y; dsimp only [R, Rinv]
    by_cases h1 : x.ep = .node cn0 .p0 ∨ x.ep = .node cn1 .p0
    · rw [dif_pos h1, dif_pos h1, germ_cast_symm_cancel]; exact germHomeo_bwd_fwd w y
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : x.ep = .node cp0 .p0 ∨ x.ep = .node cp1 .p0
      · rw [dif_pos h2, dif_pos h2, germ_cast_symm_cancel]; exact germHomeo_fwd_bwd w y
      · rw [dif_neg h2, dif_neg h2, germ_cast_symm_cancel]
  have hf_old : ∀ x : ExpV, (∀ nid sl, x.ep = .node nid sl → nid < net.nextId) → f x = unDetach4V uid vid x := by
    intro x hok; dsimp only [f]
    repeat (rw [if_neg (by intro h; have := hok _ _ h; omega)])
  have hR_old : ∀ (x : ExpV) (hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId) (g : Germ r0 (f x).t),
      R x g = (congrArg ExpV.t (hf_old x hok) ▸ g : Germ r0 x.t) := by
    intro x hok g; dsimp only [R]
    have hn1 : ¬ (x.ep = .node cn0 .p0 ∨ x.ep = .node cn1 .p0) := by rintro (h | h) <;> (have := hok _ _ h; omega)
    have hn2 : ¬ (x.ep = .node cp0 .p0 ∨ x.ep = .node cp1 .p0) := by rintro (h | h) <;> (have := hok _ _ h; omega)
    rw [dif_neg hn1, dif_neg hn2]
  -- Helper lemmas for `f` and `R` on the 4 new nodes!
  have hf_cn0 : ∀ i : Bool, ∀ t S hS,
      f ⟨.node (if i then cn1 else cn0) .p0, t, S, hS⟩ =
        ⟨.node vid .p0, W0.fwd t, pushTail W0 t (consIf t p_u i S), pushTail_valid _ _ _⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    · rw [if_pos rfl]
    · rw [if_neg (by intro h; injection h with hi; omega), if_pos rfl]
  have hf_cp0 : ∀ j : Bool, ∀ t S hS,
      f ⟨.node (if j then cp1 else cp0) .p0, t, S, hS⟩ =
        ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t (consIf t p_v j S), pushTail_valid W0.inv _ _⟩ := by
    intro j t S hS; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    · rw [if_neg (by intro h; injection h with hi; omega), if_neg (by intro h; injection h with hi; omega), if_pos rfl]
    · rw [if_neg (by intro h; injection h with hi; omega), if_neg (by intro h; injection h with hi; omega),
          if_neg (by intro h; injection h with hi; omega), if_pos rfl]
  have hf_cnAux : ∀ i j : Bool, ∀ t S hS,
      f ⟨.node (if i then cn1 else cn0) (if j then .p2 else .p1), t, S, hS⟩ =
        ⟨.node uid .p0, t, consIf t p_u i (consIf t (pN.fn r0) j S), consIf_valid _ _ _ (consIf_valid _ _ _ hS)⟩ := by
    intro i j t S hS; cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos rfl] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)])
  have hf_cpAux : ∀ j i : Bool, ∀ t S hS,
      f ⟨.node (if j then cp1 else cp0) (if i then .p2 else .p1), t, S, hS⟩ =
        ⟨.node vid .p0, t, consIf t p_v j (consIf t (pP.fn r0) i S), consIf_valid _ _ _ (consIf_valid _ _ _ hS)⟩ := by
    intro j i t S hS; cases j <;> cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos rfl] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)])
  have hR_cn0 : ∀ i : Bool, ∀ t S hS g,
      R ⟨.node (if i then cn1 else cn0) .p0, t, S, hS⟩ g =
        (W0.bwd_fwd t ▸ germHomeo w.inv ((show (f _).t = W0.fwd t from congrArg ExpV.t (hf_cn0 i t S hS)) ▸ g : Germ r0 (W0.fwd t)) : Germ r0 t) := by
    intro i t S hS g; dsimp only [R]
    have h1 : (PortEndpoint.node (if i then cn1 else cn0) .p0 = .node cn0 .p0 ∨
               PortEndpoint.node (if i then cn1 else cn0) .p0 = .node cn1 .p0) := by cases i; exact Or.inl rfl; exact Or.inr rfl
    rw [dif_pos h1]
  have hR_cp0 : ∀ j : Bool, ∀ t S hS g,
      R ⟨.node (if j then cp1 else cp0) .p0, t, S, hS⟩ g =
        (W0.fwd_bwd t ▸ germHomeo w ((show (f _).t = W0.bwd t from congrArg ExpV.t (hf_cp0 j t S hS)) ▸ g : Germ r0 (W0.bwd t)) : Germ r0 t) := by
    intro j t S hS g; dsimp only [R]
    have hn1 : ¬ (PortEndpoint.node (if j then cp1 else cp0) .p0 = .node cn0 .p0 ∨
                  PortEndpoint.node (if j then cp1 else cp0) .p0 = .node cn1 .p0) := by
      cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (rintro (h | h) <;> (injection h with hi; omega))
    have h2 : (PortEndpoint.node (if j then cp1 else cp0) .p0 = .node cp0 .p0 ∨
               PortEndpoint.node (if j then cp1 else cp0) .p0 = .node cp1 .p0) := by cases j; exact Or.inl rfl; exact Or.inr rfl
    rw [dif_neg hn1, dif_pos h2]
  have hR_cnAux : ∀ i j : Bool, ∀ t S hS g,
      R ⟨.node (if i then cn1 else cn0) (if j then .p2 else .p1), t, S, hS⟩ g =
        ((show (f _).t = t from congrArg ExpV.t (hf_cnAux i j t S hS)) ▸ g : Germ r0 t) := by
    intro i j t S hS g; dsimp only [R]
    have hn1 : ¬ (PortEndpoint.node (if i then cn1 else cn0) (if j then .p2 else .p1) = .node cn0 .p0 ∨
                  PortEndpoint.node (if i then cn1 else cn0) (if j then .p2 else .p1) = .node cn1 .p0) := by
      cases i <;> cases j <;> (rintro (h | h) <;> (injection h with _ hs; cases hs))
    have hn2 : ¬ (PortEndpoint.node (if i then cn1 else cn0) (if j then .p2 else .p1) = .node cp0 .p0 ∨
                  PortEndpoint.node (if i then cn1 else cn0) (if j then .p2 else .p1) = .node cp1 .p0) := by
      cases i <;> cases j <;> (rintro (h | h) <;> (injection h with _ hs; cases hs))
    rw [dif_neg hn1, dif_neg hn2]
  have hR_cpAux : ∀ j i : Bool, ∀ t S hS g,
      R ⟨.node (if j then cp1 else cp0) (if i then .p2 else .p1), t, S, hS⟩ g =
        ((show (f _).t = t from congrArg ExpV.t (hf_cpAux j i t S hS)) ▸ g : Germ r0 t) := by
    intro j i t S hS g; dsimp only [R]
    have hn1 : ¬ (PortEndpoint.node (if j then cp1 else cp0) (if i then .p2 else .p1) = .node cn0 .p0 ∨
                  PortEndpoint.node (if j then cp1 else cp0) (if i then .p2 else .p1) = .node cn1 .p0) := by
      cases j <;> cases i <;> (rintro (h | h) <;> (injection h with _ hs; cases hs))
    have hn2 : ¬ (PortEndpoint.node (if j then cp1 else cp0) (if i then .p2 else .p1) = .node cp0 .p0 ∨
                  PortEndpoint.node (if j then cp1 else cp0) (if i then .p2 else .p1) = .node cp1 .p0) := by
      cases j <;> cases i <;> (rintro (h | h) <;> (injection h with _ hs; cases hs))
    rw [dif_neg hn1, dif_neg hn2]
  -- Main `localReplacement_exists_preserves_germInvariant`!
  apply localReplacement_exists_preserves_germInvariant (G := expandedGraph net r0) (G' := expandedGraph net' r0)
    hI f R Rinv hR_Rinv
  · intro e'
    cases e' with
    | wire ew hew t S hS =>
      have hSockCn : ∀ i : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨if i then .sock 1 else .sock 0, t, S, hS⟩)
            (f ⟨.node (if i then cn1 else cn0) .p0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid _ _ _⟩),
            ∀ g, germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g) := by
        intro i
        have hok_s : ∀ nid sl, (if i then PortEndpoint.sock 1 else .sock 0) = .node nid sl → nid < net.nextId := by
          intro _ _ h; cases i <;> cases h
        have hfs : f ⟨if i then .sock 1 else .sock 0, t, S, hS⟩ = ⟨.node uid (if i then .p2 else .p1), t, S, hS⟩ := by
          rw [hf_old _ hok_s]; cases i <;> rfl
        have hfd : f ⟨.node (if i then cn1 else cn0) .p0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid _ _ _⟩ =
            ⟨.node vid .p0, W0.fwd t, pushTail W0 t (consIf t p_u i S), pushTail_valid _ _ _⟩ := by
          rw [hf_cn0]; exact ExpV.ext rfl rfl (by rw [pushTail_idFam hS]; rfl)
        have h1 := exp_fan_in_walk (r0 := r0) hu (Or.inl hut) i t S hS
        rw [huid] at h1
        have h2 := exp_wire_walk (r0 := r0) hem (consIf_valid t p_u i hS)
          (u := ⟨.node uid .p0, t, consIf t p_u i S, consIf_valid t p_u i hS⟩)
          (v := ⟨.node vid .p0, W0.fwd t, pushTail W0 t (consIf t p_u i S), pushTail_valid _ _ _⟩)
          (ExpV.ext hems rfl rfl) (ExpV.ext hemd rfl rfl)
        obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p12
        refine ⟨p, fun g => ?_⟩
        rw [hR_old ⟨if i then .sock 1 else .sock 0, t, S, hS⟩ hok_s g,
            hR_cn0 i ((HomeoFam.idFam.atR r0).fwd t) (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S) (p.transport g),
            germHomeo_id, hp g, hp12, germ_cast_trans]
        have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.fwd t from congrArg ExpV.t (hf_cn0 i _ _ _)) = rfl := rfl
        rw [hsub]; exact (germHomeo_bwd_fwd w _).symm
      have hCpSock : ∀ j : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if j then cp1 else cp0) .p0, t, S, hS⟩)
            (f ⟨if j then .sock 3 else .sock 2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid _ _ _⟩),
            ∀ g, germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g) := by
        intro j
        have hok_d : ∀ nid sl, (if j then PortEndpoint.sock 3 else .sock 2) = .node nid sl → nid < net.nextId := by
          intro _ _ h; cases j <;> cases h
        have hfs := hf_cp0 j t S hS
        have hfd : f ⟨if j then .sock 3 else .sock 2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid _ _ _⟩ =
            ⟨.node vid (if j then .p2 else .p1), t, S, hS⟩ := by
          rw [hf_old _ hok_d]; exact ExpV.ext (by cases j <;> rfl) rfl (pushTail_idFam hS)
        have h1 := exp_wire_walk (r0 := r0) hem (pushTail_valid W0.inv t (consIf t p_v j S))
          (u := ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t (consIf t p_v j S), pushTail_valid W0.inv _ _⟩)
          (v := ⟨.node vid .p0, t, consIf t p_v j S, consIf_valid t p_v j hS⟩)
          (ExpV.ext hems rfl rfl)
          (ExpV.ext hemd (W0.fwd_bwd t) (pushTail_fwd_bwd W0 (consIf_valid t p_v j hS)))
        have h2 := exp_fan_out_walk (r0 := r0) hv (Or.inr hvt) j t S hS
        rw [hvid] at h2
        obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p12
        refine ⟨p, fun g => ?_⟩
        rw [hR_cp0 j t S hS g, hR_old ⟨if j then .sock 3 else .sock 2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid _ _ _⟩ hok_d (p.transport g), germHomeo_id, hp g, hp12, germ_cast_trans]
      have hCross : ∀ i j : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if i then cn1 else cn0) (if j then .p2 else .p1), t, S, hS⟩)
            (f ⟨.node (if j then cp1 else cp0) (if i then .p2 else .p1), W0.fwd t, pushTail W0 t S, pushTail_valid _ _ _⟩),
            ∀ g, germHomeo w (R _ g) = R _ (p.transport g) := by
        intro i j
        have hfs := hf_cnAux i j t S hS
        have hfd := hf_cpAux j i (W0.fwd t) (pushTail W0 t S) (pushTail_valid _ _ _)
        have htail_eq : pushTail W0 t (consIf t p_u i (consIf t (pN.fn r0) j S)) =
            consIf (W0.fwd t) p_v j (consIf (W0.fwd t) (pP.fn r0) i (pushTail W0 t S)) := by
          rw [pushTail_consIf, pushTail_consIf]
          have hpn : W0.fwd (pN.fn r0) = p_v := W0.fwd_bwd p_v
          rw [hpn]; exact consIf_comm hne_pt i j _
        obtain ⟨p1, hp1⟩ := exp_wire_walk (r0 := r0) hem (consIf_valid _ _ _ (consIf_valid _ _ _ hS))
          (u := ⟨.node uid .p0, t, consIf t p_u i (consIf t (pN.fn r0) j S), consIf_valid _ _ _ (consIf_valid _ _ _ hS)⟩)
          (v := ⟨.node vid .p0, W0.fwd t, consIf (W0.fwd t) p_v j (consIf (W0.fwd t) (pP.fn r0) i (pushTail W0 t S)), consIf_valid _ _ _ (consIf_valid _ _ _ (pushTail_valid _ _ _))⟩)
          (ExpV.ext hems rfl rfl) (ExpV.ext hemd rfl htail_eq)
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_cnAux i j t S hS g, hR_cpAux j i (W0.fwd t) (pushTail W0 t S) (pushTail_valid _ _ _) (p.transport g), hp g, hp1, germ_cast_trans]
      rcases List.mem_cons.mp hew with rfl | hew1; · exact hSockCn false
      rcases List.mem_cons.mp hew1 with rfl | hew2; · exact hSockCn true
      rcases List.mem_cons.mp hew2 with rfl | hew3; · exact hCpSock false
      rcases List.mem_cons.mp hew3 with rfl | hew4; · exact hCpSock true
      rcases List.mem_cons.mp hew4 with rfl | hew5; · exact hCross false false
      rcases List.mem_cons.mp hew5 with rfl | hew6; · exact hCross false true
      rcases List.mem_cons.mp hew6 with rfl | hew7; · exact hCross true false
      rcases List.mem_cons.mp hew7 with rfl | hbase; · exact hCross true true
      exact base_wire_walk_of_old hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase t S hS
    | lamInt nd hnd htag slot t S hS =>
      rcases List.mem_cons.mp hnd with rfl | h1; · cases htag
      rcases List.mem_cons.mp h1 with rfl | h2; · cases htag
      rcases List.mem_cons.mp h2 with rfl | h3; · cases htag
      rcases List.mem_cons.mp h3 with rfl | hbase; · cases htag
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).1 hnd htag slot t S hS
    | appInt nd hnd htag slot t S hS hgt =>
      rcases List.mem_cons.mp hnd with rfl | h1; · cases htag
      rcases List.mem_cons.mp h1 with rfl | h2; · cases htag
      rcases List.mem_cons.mp h2 with rfl | h3; · cases htag
      rcases List.mem_cons.mp h3 with rfl | hbase; · cases htag
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.1 hnd htag slot t S hS hgt
    | fanPass nd hnd hfan slot t S hS hgt =>
      have hCnPass : ∀ i : Bool, (pN.fn r0).lt t →
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if i then cn1 else cn0) .p0, t, S, hS⟩)
            (f ⟨.node (if i then cn1 else cn0) (if slot then .p2 else .p1), t, S, hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro i hgt'
        have hfs := hf_cn0 i t S hS
        have hfd : f ⟨.node (if i then cn1 else cn0) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node uid .p0, t, consIf t p_u i S, consIf_valid _ _ _ hS⟩ := by
          rw [hf_cnAux i slot t S hS]
          exact ExpV.ext rfl rfl (congrArg (consIf t p_u i) (by unfold consIf; rw [if_neg (PReal.lt_implies_not_le hgt')]))
        obtain ⟨p1, hp1⟩ := exp_wire_bwd_walk (r0 := r0) hem (pushTail_valid W0 t (consIf t p_u i S))
          (u := ⟨.node vid .p0, W0.fwd t, pushTail W0 t (consIf t p_u i S), pushTail_valid _ _ _⟩)
          (v := ⟨.node uid .p0, t, consIf t p_u i S, consIf_valid _ _ _ hS⟩)
          (ExpV.ext hemd rfl rfl)
          (ExpV.ext hems (W0.bwd_fwd t) (pushTail_bwd_fwd W0 (consIf_valid t p_u i hS)))
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_cn0 i t S hS g, hR_cnAux i slot t S hS (p.transport g), hp g, hp1, germ_cast_trans]
      have hCpPass : ∀ j : Bool, (pP.fn r0).lt t →
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if j then cp1 else cp0) .p0, t, S, hS⟩)
            (f ⟨.node (if j then cp1 else cp0) (if slot then .p2 else .p1), t, S, hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro j hgt'
        have hfs := hf_cp0 j t S hS
        have hfd : f ⟨.node (if j then cp1 else cp0) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node vid .p0, t, consIf t p_v j S, consIf_valid _ _ _ hS⟩ := by
          rw [hf_cpAux j slot t S hS]
          exact ExpV.ext rfl rfl (congrArg (consIf t p_v j) (by unfold consIf; rw [if_neg (PReal.lt_implies_not_le hgt')]))
        obtain ⟨p1, hp1⟩ := exp_wire_walk (r0 := r0) hem (pushTail_valid W0.inv t (consIf t p_v j S))
          (u := ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t (consIf t p_v j S), pushTail_valid W0.inv _ _⟩)
          (v := ⟨.node vid .p0, t, consIf t p_v j S, consIf_valid _ _ _ hS⟩)
          (ExpV.ext hems rfl rfl)
          (ExpV.ext hemd (W0.fwd_bwd t) (pushTail_fwd_bwd W0 (consIf_valid t p_v j hS)))
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_cp0 j t S hS g, hR_cpAux j slot t S hS (p.transport g), hp g, hp1, germ_cast_trans]
      rcases List.mem_cons.mp hnd with rfl | h1; · exact hCnPass false hgt
      rcases List.mem_cons.mp h1 with rfl | h2; · exact hCnPass true hgt
      rcases List.mem_cons.mp h2 with rfl | h3; · exact hCpPass false hgt
      rcases List.mem_cons.mp h3 with rfl | hbase; · exact hCpPass true hgt
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.2.1 hnd hfan slot t S hS hgt
    | fanPush nd hnd hfan slot t S hS hle =>
      have hCnPush : ∀ i : Bool, ∀ hle' : t.le (pN.fn r0),
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if i then cn1 else cn0) (if slot then .p2 else .p1), t, S, hS⟩)
            (f ⟨.node (if i then cn1 else cn0) .p0, t, consAt (pN.fn r0) slot S, consAt_valid hle' slot hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro i hle'
        have hfs : f ⟨.node (if i then cn1 else cn0) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node uid .p0, t, consIf t p_u i (consAt (pN.fn r0) slot S), consIf_valid _ _ _ (consAt_valid hle' slot hS)⟩ := by
          rw [hf_cnAux i slot t S hS]
          exact ExpV.ext rfl rfl (congrArg (consIf t p_u i) (by unfold consIf; rw [if_pos hle']))
        have hfd := hf_cn0 i t (consAt (pN.fn r0) slot S) (consAt_valid hle' slot hS)
        obtain ⟨p1, hp1⟩ := exp_wire_walk (r0 := r0) hem (consIf_valid t p_u i (consAt_valid hle' slot hS))
          (u := ⟨.node uid .p0, t, consIf t p_u i (consAt (pN.fn r0) slot S), consIf_valid _ _ _ (consAt_valid hle' slot hS)⟩)
          (v := ⟨.node vid .p0, W0.fwd t, pushTail W0 t (consIf t p_u i (consAt (pN.fn r0) slot S)), pushTail_valid _ _ _⟩)
          (ExpV.ext hems rfl rfl) (ExpV.ext hemd rfl rfl)
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_cnAux i slot t S hS g, hR_cn0 i t (consAt (pN.fn r0) slot S) (consAt_valid hle' slot hS) (p.transport g), hp g, hp1, germ_cast_trans]
        have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.fwd t from congrArg ExpV.t hfd) = rfl := rfl
        rw [hsub]; exact (germHomeo_bwd_fwd w _).symm
      have hCpPush : ∀ j : Bool, ∀ hle' : t.le (pP.fn r0),
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if j then cp1 else cp0) (if slot then .p2 else .p1), t, S, hS⟩)
            (f ⟨.node (if j then cp1 else cp0) .p0, t, consAt (pP.fn r0) slot S, consAt_valid hle' slot hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro j hle'
        have hfs : f ⟨.node (if j then cp1 else cp0) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node vid .p0, t, consIf t p_v j (consAt (pP.fn r0) slot S), consIf_valid _ _ _ (consAt_valid hle' slot hS)⟩ := by
          rw [hf_cpAux j slot t S hS]
          exact ExpV.ext rfl rfl (congrArg (consIf t p_v j) (by unfold consIf; rw [if_pos hle']))
        have hfd := hf_cp0 j t (consAt (pP.fn r0) slot S) (consAt_valid hle' slot hS)
        obtain ⟨p1, hp1⟩ := exp_wire_bwd_walk (r0 := r0) hem (consIf_valid t p_v j (consAt_valid hle' slot hS))
          (u := ⟨.node vid .p0, t, consIf t p_v j (consAt (pP.fn r0) slot S), consIf_valid _ _ _ (consAt_valid hle' slot hS)⟩)
          (v := ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t (consIf t p_v j (consAt (pP.fn r0) slot S)), pushTail_valid W0.inv _ _⟩)
          (ExpV.ext hemd rfl rfl) (ExpV.ext hems rfl rfl)
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_cpAux j slot t S hS g, hR_cp0 j t (consAt (pP.fn r0) slot S) (consAt_valid hle' slot hS) (p.transport g), hp g, hp1, germ_cast_trans]
        have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.bwd t from congrArg ExpV.t hfd) = rfl := rfl
        rw [hsub]; exact (germHomeo_fwd_bwd w _).symm
      rcases List.mem_cons.mp hnd with rfl | h1; · exact hCnPush false hle
      rcases List.mem_cons.mp h1 with rfl | h2; · exact hCnPush true hle
      rcases List.mem_cons.mp h2 with rfl | h3; · exact hCpPush false hle
      rcases List.mem_cons.mp h3 with rfl | hbase; · exact hCpPush true hle
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.2.2 hnd hfan slot t S hS hle
  · -- Free ends: none on `cn0..cp1` (all are fans), only on `baseNodes`!
    intro x ⟨ht1, nd, hnd, hep⟩
    rcases List.mem_cons.mp hnd with rfl | h1; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    rcases List.mem_cons.mp h1 with rfl | h2; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    rcases List.mem_cons.mp h2 with rfl | h3; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    rcases List.mem_cons.mp h3 with rfl | hbase; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    have hlt := (hbn nd hbase).2.2.2
    have hfx : f x = x := (hf_old x (fun _ _ h => by rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hi ▸ hlt))).trans
      (ExpV.ext (by dsimp only [unDetach4V]; rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1]; rfl)) rfl rfl)
    rw [hfx]; exact ⟨ht1, nd, (hbn nd hbase).1, hep⟩
  · -- Free-end injectivity (identity on baseNodes free ends)!
    intro x y ⟨_, ndx, hndx, hepx⟩ ⟨_, ndy, hndy, hepy⟩ hfeq
    have hfx_eq : ∀ z : ExpV, ∀ nd ∈ net'.nodes,
        ((nd.tag = .negTag .app ∧ (z.ep = .node nd.id .p0 ∨ z.ep = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ z.ep = .node nd.id .p2)) →
        f z = z := by
      intro z nd hnd hep
      rcases List.mem_cons.mp hnd with rfl | h1; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      rcases List.mem_cons.mp h1 with rfl | h2; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      rcases List.mem_cons.mp h2 with rfl | h3; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      rcases List.mem_cons.mp h3 with rfl | hbase; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      have hlt := (hbn nd hbase).2.2.2
      refine (hf_old z (fun _ _ h => by rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hi ▸ hlt))).trans ?_
      exact ExpV.ext (by dsimp only [unDetach4V]; rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1]; rfl)) rfl rfl
    rw [hfx_eq x ndx hndx hepx, hfx_eq y ndy hndy hepy] at hfeq; exact hfeq
  · -- Marks: `cn_i.p0` maps to `v.p0` (`germHomeo w.inv`), `cp_j.p0` maps to `u.p0` (`germHomeo w`), baseNodes unchanged!
    intro x m' hm'
    have hex : expHasMark net' r0 x := by unfold expandedGraph expMark at hm'; dsimp only at hm'; split at hm'; assumption; cases hm'
    unfold expandedGraph expMark at hm'; dsimp only at hm'; rw [dif_pos hex] at hm'
    have hspec := Classical.choose_spec hex
    let ch := Classical.choose hex
    have hch_mem : ch ∈ net'.nodes := hspec.1
    have hch_fan := hspec.2.1
    have hch_ep : x.ep = .node ch.id .p0 := hspec.2.2.1
    have hch_t : x.t = ch.fanPt.fn r0 := hspec.2.2.2.1
    have hch_S : x.S x.t = [] := hspec.2.2.2.2
    injection hm' with hm'_eq
    have hCnMark : ∀ i : Bool, ch.id = (if i then cn1 else cn0) → ch.fanPt = pN →
        ∃ m, (expandedGraph net r0).mark (f x) = some m ∧ R x m = m' := by
      intro i hid hfp
      have hx_ep : x.ep = .node (if i then cn1 else cn0) .p0 := hid ▸ hch_ep
      have hfx : f x = ⟨.node vid .p0, W0.fwd x.t, pushTail W0 x.t (consIf x.t p_u i x.S), pushTail_valid _ _ _⟩ := by
        cases x with | mk ep t S hS => dsimp only at hx_ep ⊢; rw [hx_ep]; exact hf_cn0 i t S hS
      have hft_pv : (f x).t = p_v := by
        rw [hfx]; dsimp only; rw [hch_t, hfp]; exact W0.fwd_bwd p_v
      have hfS_nil : (f x).S (f x).t = [] := by
        rw [hfx]; dsimp only; unfold pushTail
        rw [if_pos (PReal.le_refl _), W0.bwd_fwd, consIf_at_ne (by rw [hch_t, hfp]; exact hpN_ne_pu), hch_S]
      have hmv := expMark_eq_some_of_node hs.wf hv (Or.inr hvt)
        (by rw [hfx]; dsimp only; rw [hvid]) hft_pv hfS_nil
      refine ⟨Germ.mk v.fanPt.fn (v.fanPt.cont r0) hft_pv.symm, hmv, ?_⟩
      rw [← hm'_eq]
      cases x with | mk ep t S hS =>
        change ep = _ at hx_ep; subst hx_ep; rw [hR_cn0 i t S hS]
        have hmk_eq : ∀ (p1 : CurvePt) (hp1 : p1 = pN) (h1 : p1.fn r0 = t),
            (W0.bwd_fwd t ▸ germHomeo w.inv ((show (f _).t = W0.fwd t from congrArg ExpV.t (hf_cn0 i t S hS)) ▸ Germ.mk v.fanPt.fn (v.fanPt.cont r0) hft_pv.symm) : Germ r0 t) =
            Germ.mk p1.fn (p1.cont r0) h1 := by
          intro p1 hp1; subst hp1; intro h1
          rw [germ_cast_mk]; change (W0.bwd_fwd t ▸ Germ.mk _ _ _ : Germ r0 t) = _; rw [germ_cast_mk]; rfl
        exact hmk_eq ch.fanPt hfp hch_t.symm
    have hCpMark : ∀ j : Bool, ch.id = (if j then cp1 else cp0) → ch.fanPt = pP →
        ∃ m, (expandedGraph net r0).mark (f x) = some m ∧ R x m = m' := by
      intro j hid hfp
      have hx_ep : x.ep = .node (if j then cp1 else cp0) .p0 := hid ▸ hch_ep
      have hfx : f x = ⟨.node uid .p0, W0.bwd x.t, pushTail W0.inv x.t (consIf x.t p_v j x.S), pushTail_valid W0.inv _ _⟩ := by
        cases x with | mk ep t S hS => change ep = _ at hx_ep; subst hx_ep; exact hf_cp0 j t S hS
      have hft_pu : (f x).t = p_u := by
        rw [hfx]; dsimp only; rw [hch_t, hfp]; exact W0.bwd_fwd p_u
      have hfS_nil : (f x).S (f x).t = [] := by
        rw [hfx]; dsimp only; unfold pushTail; dsimp only [Homeo0.inv]
        rw [if_pos (PReal.le_refl _), W0.fwd_bwd, consIf_at_ne (by rw [hch_t, hfp]; exact hne_pt), hch_S]
      have hmu := expMark_eq_some_of_node hs.wf hu (Or.inl hut)
        (by rw [hfx]; dsimp only; rw [huid]) hft_pu hfS_nil
      refine ⟨Germ.mk u.fanPt.fn (u.fanPt.cont r0) hft_pu.symm, hmu, ?_⟩
      rw [← hm'_eq]
      cases x with | mk ep t S hS =>
        change ep = _ at hx_ep; subst hx_ep; rw [hR_cp0 j t S hS]
        have hmk_eq : ∀ (p1 : CurvePt) (hp1 : p1 = pP) (h1 : p1.fn r0 = t),
            (W0.fwd_bwd t ▸ germHomeo w ((show (f _).t = W0.bwd t from congrArg ExpV.t (hf_cp0 j t S hS)) ▸ Germ.mk u.fanPt.fn (u.fanPt.cont r0) hft_pu.symm) : Germ r0 t) =
            Germ.mk p1.fn (p1.cont r0) h1 := by
          intro p1 hp1; subst hp1; intro h1
          rw [germ_cast_mk]; change (W0.fwd_bwd t ▸ Germ.mk _ _ _ : Germ r0 t) = _; rw [germ_cast_mk]; rfl
        exact hmk_eq ch.fanPt hfp hch_t.symm
    rcases List.mem_cons.mp hch_mem with h0 | h1
    · exact hCnMark false (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    rcases List.mem_cons.mp h1 with h0 | h2
    · exact hCnMark true (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    rcases List.mem_cons.mp h2 with h0 | h3
    · exact hCpMark false (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    rcases List.mem_cons.mp h3 with h0 | hbase
    · exact hCpMark true (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    · have hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId := fun _ _ h => by
        rw [hch_ep] at h; injection h with hi; exact hi ▸ (hbn ch hbase).2.2.2
      have hfx : f x = x := (hf_old x hok).trans (ExpV.ext (by dsimp only [unDetach4V]; rw [hch_ep]; rfl) rfl rfl)
      have hm_eq := expMark_eq_some_of_node hs.wf (hbn ch hbase).1 hch_fan hch_ep hch_t hch_S
      refine ⟨(congrArg ExpV.t hfx.symm ▸ m' : Germ r0 (f x).t), ?_, ?_⟩
      · change expMark net r0 (f x) = _; rw [expMark_congr hfx hm_eq, ← hm'_eq]
      · rw [hR_old x hok, germ_cast_symm_cancel]

set_option maxHeartbeats 800000 in
/-- Rule 8: `PA` (`dupPos_app`) preserves `GermInvariant` (deriving `W(p_u) > 1` unconditionally from `GermInvariant`!) -/
private theorem stepStage1_pa_preserves {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0) :
    let pNew := CurvePt.apply em.weight u.fanPt
    let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
    GermInvariant (expandedGraph
      ⟨⟨a0, .negTag .app, 0, CurvePt.const PReal.one, []⟩ ::
       ⟨a1, .negTag .app, 0, CurvePt.const PReal.one, []⟩ ::
       ⟨fN, .negTag .dupNeg, u.fanId, pNew, u.reflKey⟩ ::
       ⟨fP, .posTag .dupPos, u.fanId, pNew, u.reflKey⟩ :: removeFamNodes uid vid net.nodes,
       ⟨.sock 0, .node a0 .p0, em.weight⟩ :: ⟨.sock 1, .node a1 .p0, em.weight⟩ ::
       ⟨.sock 2, .node fN .p0, HomeoFam.idFam⟩ :: ⟨.node fP .p0, .sock 3, HomeoFam.idFam⟩ ::
       ⟨.node fN .p1, .node a0 .p1, HomeoFam.idFam⟩ :: ⟨.node fN .p2, .node a1 .p1, HomeoFam.idFam⟩ ::
       ⟨.node a0 .p2, .node fP .p1, HomeoFam.idFam⟩ :: ⟨.node a1 .p2, .node fP .p2, HomeoFam.idFam⟩ ::
         remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
       net.nextId + 4, net.nextFanId, net.eventClock + 1⟩ r0) := by
  intro pNew a0 a1 fN fP
  let w := em.weight
  let W0 := w.atR r0
  let p_u := u.fanPt.fn r0
  have hup0 : isOutPort u.tag .p0 := by rw [hut]; trivial
  have hvp0 : isInPort v.tag .p0 := by rw [hvt]; trivial
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  -- CRITICAL DERIVED FACT (`[机证]`): `1 < W0(p_u)`! (If `W0(p_u) ≤ 1`, `em` connects marked `u.p0` to free `v.p0`!)
  have hpNew_gt1 : PReal.one.lt (pNew.fn r0) := by
    apply PReal.not_le_iff_lt.mp; intro hle
    let edge : ExpEdge net r0 := .wire em hem p_u emptyTail (emptyTail_valid p_u)
    have hmu := expMark_eq_some_of_node hs.wf hu (Or.inl hut) (v := edge.src) (hems.trans (by rw [huid])) rfl rfl
    have hfv : (expandedGraph net r0).isFree edge.dst := ⟨hle, v, hv, Or.inl ⟨hvt, Or.inl (hemd.trans (by rw [hvid]))⟩⟩
    exact hI.free_no_mark edge.dst edge.src _ hfv hmu ⟨TWalk.bwdStep (G := expandedGraph net r0) edge (.nil _)⟩
  let Na0 : FamNode := ⟨a0, .negTag .app, 0, CurvePt.const PReal.one, []⟩
  let Na1 : FamNode := ⟨a1, .negTag .app, 0, CurvePt.const PReal.one, []⟩
  let NfN : FamNode := ⟨fN, .negTag .dupNeg, u.fanId, pNew, u.reflKey⟩
  let NfP : FamNode := ⟨fP, .posTag .dupPos, u.fanId, pNew, u.reflKey⟩
  let net' : FamNet :=
    ⟨Na0 :: Na1 :: NfN :: NfP :: removeFamNodes uid vid net.nodes,
     ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
     ⟨.sock 2, .node fN .p0, HomeoFam.idFam⟩ :: ⟨.node fP .p0, .sock 3, HomeoFam.idFam⟩ ::
     ⟨.node fN .p1, .node a0 .p1, HomeoFam.idFam⟩ :: ⟨.node fN .p2, .node a1 .p1, HomeoFam.idFam⟩ ::
     ⟨.node a0 .p2, .node fP .p1, HomeoFam.idFam⟩ :: ⟨.node a1 .p2, .node fP .p2, HomeoFam.idFam⟩ ::
       remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
     net.nextId + 4, net.nextFanId, net.eventClock + 1⟩
  let f : ExpV → ExpV := fun x =>
    if (x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t then
      ⟨.node uid .p0, W0.bwd x.t, pushTail W0.inv x.t x.S, pushTail_valid W0.inv _ _⟩
    else if x.ep = .node fN .p0 then ⟨.node vid .p1, x.t, x.S, x.htail⟩
    else if x.ep = .node fP .p0 then ⟨.node vid .p2, x.t, x.S, x.htail⟩
    else if x.ep = .node a0 .p0 then ⟨.node vid .p0, x.t, consIf x.t (pNew.fn r0) false x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node a1 .p0 then ⟨.node vid .p0, x.t, consIf x.t (pNew.fn r0) true x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node a0 .p1 ∨ x.ep = .node fN .p1 then ⟨.node vid .p1, x.t, consIf x.t (pNew.fn r0) false x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node a1 .p1 ∨ x.ep = .node fN .p2 then ⟨.node vid .p1, x.t, consIf x.t (pNew.fn r0) true x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node a0 .p2 ∨ x.ep = .node fP .p1 then ⟨.node vid .p2, x.t, consIf x.t (pNew.fn r0) false x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node a1 .p2 ∨ x.ep = .node fP .p2 then ⟨.node vid .p2, x.t, consIf x.t (pNew.fn r0) true x.S, consIf_valid _ _ _ x.htail⟩
    else unDetach4V uid vid x
  have hft_hi : ∀ x : ExpV, ((x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t) → (f x).t = W0.bwd x.t := by
    intro x h; dsimp only [f]; rw [if_pos h]
  have hft_id : ∀ x : ExpV, ¬ ((x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t) → (f x).t = x.t := by
    intro x hn; dsimp only [f]; rw [if_neg hn]
    split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; rfl
  let R : (x : ExpV) → Germ r0 (f x).t → Germ r0 x.t := fun x g =>
    if h : (x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t then
      (W0.fwd_bwd x.t ▸ germHomeo w (hft_hi x h ▸ g : Germ r0 (W0.bwd x.t)) : Germ r0 x.t)
    else (hft_id x h ▸ g : Germ r0 x.t)
  let Rinv : (x : ExpV) → Germ r0 x.t → Germ r0 (f x).t := fun x g =>
    if h : (x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t then
      ((hft_hi x h).symm ▸ germHomeo w.inv g : Germ r0 (f x).t)
    else ((hft_id x h).symm ▸ g : Germ r0 (f x).t)
  have hR_Rinv : ∀ x y, R x (Rinv x y) = y := by
    intro x y; dsimp only [R, Rinv]
    by_cases h : (x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t
    · rw [dif_pos h, dif_pos h, germ_cast_symm_cancel]; exact germHomeo_fwd_bwd w y
    · rw [dif_neg h, dif_neg h, germ_cast_symm_cancel]
  have hf_old : ∀ x : ExpV, (∀ nid sl, x.ep = .node nid sl → nid < net.nextId) → f x = unDetach4V uid vid x := by
    intro x hok; dsimp only [f]
    rw [if_neg (by rintro ⟨h | h, _⟩ <;> (have := hok _ _ h; omega))]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
  have hR_old : ∀ (x : ExpV) (hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId) (g : Germ r0 (f x).t),
      R x g = (congrArg ExpV.t (hf_old x hok) ▸ g : Germ r0 x.t) := by
    intro x hok g; dsimp only [R]
    rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (have := hok _ _ h; omega))]
  have hf_a0 : ∀ i : Bool, ∀ t S hS, f ⟨.node (if i then a1 else a0) .p0, t, S, hS⟩ =
      ⟨.node vid .p0, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos rfl] | rw [if_neg (by rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))] | rw [if_neg (by intro h; injection h with hi; omega)])
  have hf_a1 : ∀ i : Bool, ∀ t S hS, f ⟨.node (if i then a1 else a0) .p1, t, S, hS⟩ =
      ⟨.node vid .p1, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inl rfl)] | rw [if_neg (by rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_fN_aux : ∀ i : Bool, ∀ t S hS, f ⟨.node fN (if i then .p2 else .p1), t, S, hS⟩ =
      ⟨.node vid .p1, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inr rfl)] | rw [if_neg (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_a2 : ∀ i : Bool, ∀ t S hS, f ⟨.node (if i then a1 else a0) .p2, t, S, hS⟩ =
      ⟨.node vid .p2, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    · rw [if_neg (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by rintro (h | h) <;> (injection h with _ hs; cases hs)),
          if_neg (by rintro (h | h) <;> (injection h with hi hs; dsimp only [a0, a1, fN, fP] at hi; first | omega | cases hs)),
          if_pos (Or.inl rfl)]
    · rw [if_neg (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by intro h; injection h with _ hs; cases hs),
          if_neg (by rintro (h | h) <;> (injection h with _ hs; cases hs)),
          if_neg (by rintro (h | h) <;> (injection h with hi hs; dsimp only [a0, a1, fN, fP] at hi; first | omega | cases hs)),
          if_neg (by rintro (h | h) <;> (injection h with hi hs; dsimp only [a0, a1, fP] at hi; first | omega | cases hs)),
          if_pos (Or.inl rfl)]
  have hf_fP_aux : ∀ i : Bool, ∀ t S hS, f ⟨.node fP (if i then .p2 else .p1), t, S, hS⟩ =
      ⟨.node vid .p2, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inr rfl)] | rw [if_neg (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_fan0_hi : ∀ (isP : Bool) (t : PReal) (ht : PReal.one.lt t) S hS,
      f ⟨.node (if isP then fP else fN) .p0, t, S, hS⟩ =
        ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩ := by
    intro isP t ht S hS; cases isP <;> (dsimp only [f]; rw [if_pos ⟨by simp, ht⟩])
  have hf_fan0_lo : ∀ (isP : Bool) (t : PReal) (hle : ¬ PReal.one.lt t) S hS,
      f ⟨.node (if isP then fP else fN) .p0, t, S, hS⟩ =
        ⟨.node vid (if isP then .p2 else .p1), t, S, hS⟩ := by
    intro isP t hle S hS; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    · rw [if_neg (fun h => hle h.2), if_pos rfl]
    · rw [if_neg (fun h => hle h.2), if_neg (by intro h; injection h with hi; omega), if_pos rfl]
  have hR_fan0_hi : ∀ (isP : Bool) (t : PReal) (ht : PReal.one.lt t) S hS g,
      R ⟨.node (if isP then fP else fN) .p0, t, S, hS⟩ g =
        (W0.fwd_bwd t ▸ germHomeo w ((show (f _).t = W0.bwd t from congrArg ExpV.t (hf_fan0_hi isP t ht S hS)) ▸ g : Germ r0 (W0.bwd t)) : Germ r0 t) := by
    intro isP t ht S hS g; dsimp only [R]; rw [dif_pos ⟨by cases isP <;> simp, ht⟩]
  have hR_nonHi : ∀ (x : ExpV) (hn : ¬ ((x.ep = .node fN .p0 ∨ x.ep = .node fP .p0) ∧ PReal.one.lt x.t)) g,
      R x g = (hft_id x hn ▸ g : Germ r0 x.t) := fun x hn g => by dsimp only [R]; rw [dif_neg hn]
  -- Shared walk between `v.p_{1/2}` and `(u.p0, W0.bwd t, ...)` when `t > 1`!
  have hV_to_U : ∀ (slot : Bool) (t : PReal) (ht : PReal.one.lt t) (S : TailS) (hS : TailValid t S),
      ∃ p : TWalk (expandedGraph net r0)
        ⟨.node vid (if slot then .p2 else .p1), t, S, hS⟩
        ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩,
        ∀ g, p.transport g = germHomeo w.inv g := by
    intro slot t ht S hS
    have h1 : ∃ p : TWalk (expandedGraph net r0) ⟨.node vid (if slot then .p2 else .p1), t, S, hS⟩ ⟨.node vid .p0, t, S, hS⟩,
        ∀ g, p.transport g = g := by
      let e0 : ExpEdge net r0 := .appInt v hv hvt slot t S hS ht
      have hed : e0.dst = ⟨.node vid (if slot then .p2 else .p1), t, S, hS⟩ := ExpV.ext (by dsimp only [e0, ExpEdge.dst]; rw [hvid]) rfl rfl
      have hes : e0.src = ⟨.node vid .p0, t, S, hS⟩ := ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [hvid]) rfl rfl
      obtain ⟨p, hp⟩ := exp_twalk_cast hed hes (TWalk.bwdStep (G := expandedGraph net r0) e0 (.nil _))
      exact ⟨p, fun g => by rw [hp g]; rfl⟩
    have h2 := exp_wire_bwd_walk (r0 := r0) hem hS
      (u := ⟨.node vid .p0, t, S, hS⟩) (v := ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩)
      (ExpV.ext hemd rfl rfl) (ExpV.ext hems rfl rfl)
    obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
    exact ⟨p12, fun g => hp12 g⟩
  have hU_to_V : ∀ (slot : Bool) (t : PReal) (ht : PReal.one.lt t) (S : TailS) (hS : TailValid t S),
      ∃ p : TWalk (expandedGraph net r0)
        ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩
        ⟨.node vid (if slot then .p2 else .p1), t, S, hS⟩,
        ∀ g, p.transport g = (W0.fwd_bwd t ▸ germHomeo w g : Germ r0 t) := by
    intro slot t ht S hS
    have h1 := exp_wire_walk (r0 := r0) hem (pushTail_valid W0.inv t S)
      (u := ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩)
      (v := ⟨.node vid .p0, t, S, hS⟩)
      (ExpV.ext hems rfl rfl) (ExpV.ext hemd (W0.fwd_bwd t) (pushTail_fwd_bwd W0 hS))
    have h2 : ∃ p : TWalk (expandedGraph net r0) ⟨.node vid .p0, t, S, hS⟩ ⟨.node vid (if slot then .p2 else .p1), t, S, hS⟩,
        ∀ g, p.transport g = g := by
      let e0 : ExpEdge net r0 := .appInt v hv hvt slot t S hS ht
      have hes : e0.src = ⟨.node vid .p0, t, S, hS⟩ := ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [hvid]) rfl rfl
      have hed : e0.dst = ⟨.node vid (if slot then .p2 else .p1), t, S, hS⟩ := ExpV.ext (by dsimp only [e0, ExpEdge.dst]; rw [hvid]) rfl rfl
      obtain ⟨p, hp⟩ := exp_twalk_cast hes hed (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
      exact ⟨p, fun g => by rw [hp g]; rfl⟩
    obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
    exact ⟨p12, fun g => hp12 g⟩
  apply localReplacement_exists_preserves_germInvariant (G := expandedGraph net r0) (G' := expandedGraph net' r0)
    hI f R Rinv hR_Rinv
  · intro e'
    cases e' with
    | wire ew hew t S hS =>
      have hSockA : ∀ i : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨if i then .sock 1 else .sock 0, t, S, hS⟩)
            (f ⟨.node (if i then a1 else a0) .p0, W0.fwd t, pushTail W0 t S, pushTail_valid _ _ _⟩),
            ∀ g, germHomeo w (R _ g) = R _ (p.transport g) := by
        intro i
        have hok_s : ∀ nid sl, (if i then PortEndpoint.sock 1 else .sock 0) = .node nid sl → nid < net.nextId := by
          intro _ _ h; cases i <;> cases h
        have hfs : f ⟨if i then .sock 1 else .sock 0, t, S, hS⟩ = ⟨.node uid (if i then .p2 else .p1), t, S, hS⟩ := by
          rw [hf_old _ hok_s]; cases i <;> rfl
        have hfd := hf_a0 i (W0.fwd t) (pushTail W0 t S) (pushTail_valid _ _ _)
        have h1 := exp_fan_in_walk (r0 := r0) hu (Or.inl hut) i t S hS
        rw [huid] at h1
        have h2 := exp_wire_walk (r0 := r0) hem (consIf_valid t p_u i hS)
          (u := ⟨.node uid .p0, t, consIf t p_u i S, consIf_valid t p_u i hS⟩)
          (v := ⟨.node vid .p0, W0.fwd t, consIf (W0.fwd t) (pNew.fn r0) i (pushTail W0 t S), consIf_valid _ _ _ (pushTail_valid _ _ _)⟩)
          (ExpV.ext hems rfl rfl) (ExpV.ext hemd rfl (pushTail_consIf W0 t p_u i S))
        obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p12
        refine ⟨p, fun g => ?_⟩
        rw [hR_old ⟨if i then .sock 1 else .sock 0, t, S, hS⟩ hok_s g,
            hR_nonHi _ (by cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))),
            hp g, hp12, germ_cast_trans]
      rcases List.mem_cons.mp hew with rfl | hew1; · exact hSockA false
      rcases List.mem_cons.mp hew1 with rfl | hew2; · exact hSockA true
      rcases List.mem_cons.mp hew2 with rfl | hew3
      · -- `.sock 2 --id--> fN.p0`
        have hok_s : ∀ nid sl, PortEndpoint.sock 2 = .node nid sl → nid < net.nextId := fun _ _ h => by cases h
        have hfs : f ⟨.sock 2, t, S, hS⟩ = ⟨.node vid .p1, t, S, hS⟩ := by rw [hf_old _ hok_s]; rfl
        by_cases ht : PReal.one.lt t
        · have hfd : f ⟨.node fN .p0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ =
              ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩ := by
            have h0 := hf_fan0_hi false t ht (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
            simp only [Bool.false_eq_true, ↓reduceIte] at h0
            change f ⟨.node fN .p0, t, _, _⟩ = _
            rw [h0]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
          obtain ⟨p1, hp1⟩ := hV_to_U false t ht S hS
          obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
          refine ⟨p, fun g => ?_⟩
          have hR_d := hR_fan0_hi false t ht (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S) (p.transport g)
          change R ⟨.node fN .p0, t, _, _⟩ (p.transport g) = _ at hR_d
          change germHomeo HomeoFam.idFam (R ⟨.sock 2, t, S, hS⟩ g) = R ⟨.node fN .p0, t, _, _⟩ (p.transport g)
          rw [hR_old ⟨.sock 2, t, S, hS⟩ hok_s g, germHomeo_id, hR_d, hp g, hp1, germ_cast_trans]
          have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.bwd t from congrArg ExpV.t (hf_fan0_hi false t ht _ _)) = rfl := rfl
          rw [hsub]; exact (germHomeo_fwd_bwd w _).symm
        · have hfd : f ⟨.node fN .p0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ =
              ⟨.node vid .p1, t, S, hS⟩ := by
            have h0 := hf_fan0_lo false t ht (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
            simp only [Bool.false_eq_true, ↓reduceIte] at h0
            change f ⟨.node fN .p0, t, _, _⟩ = _
            rw [h0]; exact ExpV.ext rfl rfl (pushTail_idFam hS)
          obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) (hfs.trans hfd.symm)
          refine ⟨p, fun g => ?_⟩
          change germHomeo HomeoFam.idFam (R ⟨.sock 2, t, S, hS⟩ g) = R _ (p.transport g)
          rw [hR_old ⟨.sock 2, t, S, hS⟩ hok_s g, hR_nonHi _ (fun h => ht h.2), hp g, germHomeo_id,
              expV_cast_eq_t (hfs.trans hfd.symm) (congrArg ExpV.t (hfs.trans hfd.symm)), germ_cast_trans]
      rcases List.mem_cons.mp hew3 with rfl | hew4
      · -- `fP.p0 --id--> .sock 3`
        have hok_d : ∀ nid sl, PortEndpoint.sock 3 = .node nid sl → nid < net.nextId := fun _ _ h => by cases h
        let d3 : ExpV := ⟨.sock 3, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩
        have hfd : f d3 = ⟨.node vid .p2, t, S, hS⟩ := by rw [hf_old d3 hok_d]; exact ExpV.ext rfl rfl (pushTail_idFam hS)
        by_cases ht : PReal.one.lt t
        · have hfs : f ⟨.node fP .p0, t, S, hS⟩ = ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩ :=
            hf_fan0_hi true t ht S hS
          obtain ⟨p1, hp1⟩ := hU_to_V true t ht S hS
          obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
          refine ⟨p, fun g => ?_⟩
          have hR_s := hR_fan0_hi true t ht S hS g
          change R ⟨.node fP .p0, t, S, hS⟩ g = _ at hR_s
          change germHomeo HomeoFam.idFam (R ⟨.node fP .p0, t, S, hS⟩ g) = R d3 (p.transport g)
          rw [hR_s, hR_old d3 hok_d (p.transport g), germHomeo_id, hp g, hp1]
        · have hfs : f ⟨.node fP .p0, t, S, hS⟩ = ⟨.node vid .p2, t, S, hS⟩ := hf_fan0_lo true t ht S hS
          obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) (hfs.trans hfd.symm)
          refine ⟨p, fun g => ?_⟩
          change germHomeo HomeoFam.idFam (R ⟨.node fP .p0, t, S, hS⟩ g) = R d3 (p.transport g)
          rw [hR_nonHi _ (fun h => ht h.2), hR_old d3 hok_d (p.transport g), hp g, germHomeo_id,
              expV_cast_eq_t (hfs.trans hfd.symm) (congrArg ExpV.t (hfs.trans hfd.symm))]
      rcases List.mem_cons.mp hew4 with rfl | hew5
      · -- `fN.p1 --id--> a0.p1` (nil walk!)
        have heq : f ⟨.node fN .p1, t, S, hS⟩ = f ⟨.node a0 .p1, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_fN_aux false t S hS; have h2 := hf_a1 false t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
          change f ⟨.node fN .p1, t, S, hS⟩ = f ⟨.node a0 .p1, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      rcases List.mem_cons.mp hew5 with rfl | hew6
      · -- `fN.p2 --id--> a1.p1` (nil walk!)
        have heq : f ⟨.node fN .p2, t, S, hS⟩ = f ⟨.node a1 .p1, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_fN_aux true t S hS; have h2 := hf_a1 true t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [↓reduceIte] at h1 h2
          change f ⟨.node fN .p2, t, S, hS⟩ = f ⟨.node a1 .p1, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      rcases List.mem_cons.mp hew6 with rfl | hew7
      · -- `a0.p2 --id--> fP.p1` (nil walk!)
        have heq : f ⟨.node a0 .p2, t, S, hS⟩ = f ⟨.node fP .p1, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_a2 false t S hS; have h2 := hf_fP_aux false t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
          change f ⟨.node a0 .p2, t, S, hS⟩ = f ⟨.node fP .p1, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      rcases List.mem_cons.mp hew7 with rfl | hbase
      · -- `a1.p2 --id--> fP.p2` (nil walk!)
        have heq : f ⟨.node a1 .p2, t, S, hS⟩ = f ⟨.node fP .p2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_a2 true t S hS; have h2 := hf_fP_aux true t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [↓reduceIte] at h1 h2
          change f ⟨.node a1 .p2, t, S, hS⟩ = f ⟨.node fP .p2, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      exact base_wire_walk_of_old hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase t S hS
    | lamInt nd hnd htag slot t S hS =>
      rcases List.mem_cons.mp hnd with rfl | h1; · cases htag
      rcases List.mem_cons.mp h1 with rfl | h2; · cases htag
      rcases List.mem_cons.mp h2 with rfl | h3; · cases htag
      rcases List.mem_cons.mp h3 with rfl | hbase; · cases htag
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).1 hnd htag slot t S hS
    | appInt nd hnd htag slot t S hS hgt =>
      have hAi : ∀ i : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if i then a1 else a0) .p0, t, S, hS⟩)
            (f ⟨.node (if i then a1 else a0) (if slot then .p2 else .p1), t, S, hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro i
        have hfs := hf_a0 i t S hS
        have hfd : f ⟨.node (if i then a1 else a0) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node vid (if slot then .p2 else .p1), t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
          cases slot; exact hf_a1 i t S hS; exact hf_a2 i t S hS
        let e0 : ExpEdge net r0 := .appInt v hv hvt slot t (consIf t (pNew.fn r0) i S) (consIf_valid _ _ _ hS) hgt
        have hes0 : e0.src = ⟨.node vid .p0, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ :=
          ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [hvid]) rfl rfl
        have hed0 : e0.dst = ⟨.node vid (if slot then .p2 else .p1), t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ :=
          ExpV.ext (by dsimp only [e0, ExpEdge.dst]; rw [hvid]) rfl rfl
        obtain ⟨p, hp⟩ := exp_twalk_cast (hes0.trans hfs.symm) (hed0.trans hfd.symm) (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
        refine ⟨p, fun g => ?_⟩
        rw [hR_nonHi _ (by cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))),
            hR_nonHi _ (by cases i <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
            hp g]
        dsimp only [TWalk.transport, expandedGraph, ExpEdge.fwd, e0, id]
        exact germ_cast_nested3 _ _ _ _ _
      rcases List.mem_cons.mp hnd with rfl | h1; · exact hAi false
      rcases List.mem_cons.mp h1 with rfl | h2; · exact hAi true
      rcases List.mem_cons.mp h2 with rfl | h3; · cases htag
      rcases List.mem_cons.mp h3 with rfl | hbase; · cases htag
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.1 hnd htag slot t S hS hgt
    | fanPass nd hnd hfan slot t S hS hgt =>
      have hFPass : ∀ isP : Bool, (pNew.fn r0).lt t →
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if isP then fP else fN) .p0, t, S, hS⟩)
            (f ⟨.node (if isP then fP else fN) (if slot then .p2 else .p1), t, S, hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro isP hgt'
        have ht1 : PReal.one.lt t := PReal.lt_trans hpNew_gt1 hgt'
        have hfs := hf_fan0_hi isP t ht1 S hS
        have hfd : f ⟨.node (if isP then fP else fN) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node vid (if isP then .p2 else .p1), t, S, hS⟩ := by
          cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [hf_fN_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_neg (PReal.lt_implies_not_le hgt')])
          · rw [hf_fP_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_neg (PReal.lt_implies_not_le hgt')])
        obtain ⟨p1, hp1⟩ := hU_to_V isP t ht1 S hS
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_fan0_hi isP t ht1 S hS g,
            hR_nonHi _ (by cases isP <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
            hp g, hp1, germ_cast_trans]
      rcases List.mem_cons.mp hnd with rfl | h1; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h1 with rfl | h2; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h2 with rfl | h3; · exact hFPass false hgt
      rcases List.mem_cons.mp h3 with rfl | hbase; · exact hFPass true hgt
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.2.1 hnd hfan slot t S hS hgt
    | fanPush nd hnd hfan slot t S hS hle =>
      have hFPush : ∀ isP : Bool, ∀ hle' : t.le (pNew.fn r0),
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if isP then fP else fN) (if slot then .p2 else .p1), t, S, hS⟩)
            (f ⟨.node (if isP then fP else fN) .p0, t, consAt (pNew.fn r0) slot S, consAt_valid hle' slot hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro isP hle'
        have hfs : f ⟨.node (if isP then fP else fN) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node vid (if isP then .p2 else .p1), t, consAt (pNew.fn r0) slot S, consAt_valid hle' slot hS⟩ := by
          cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [hf_fN_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle'])
          · rw [hf_fP_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle'])
        by_cases ht1 : PReal.one.lt t
        · have hfd := hf_fan0_hi isP t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS)
          obtain ⟨p1, hp1⟩ := hV_to_U isP t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS)
          obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
          refine ⟨p, fun g => ?_⟩
          have hR_d := hR_fan0_hi isP t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS) (p.transport g)
          rw [hR_nonHi _ (by cases isP <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
              hR_d, hp g, hp1, germ_cast_trans]
          have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.bwd t from congrArg ExpV.t hfd) = rfl := rfl
          rw [hsub]; exact (germHomeo_fwd_bwd w _).symm
        · have hfd := hf_fan0_lo isP t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS)
          obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) (hfs.trans hfd.symm)
          refine ⟨p, fun g => ?_⟩
          rw [hR_nonHi _ (by cases isP <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
              hR_nonHi _ (fun h => ht1 h.2), hp g,
              expV_cast_eq_t (hfs.trans hfd.symm) (congrArg ExpV.t (hfs.trans hfd.symm)), germ_cast_trans]
      rcases List.mem_cons.mp hnd with rfl | h1; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h1 with rfl | h2; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h2 with rfl | h3; · exact hFPush false hle
      rcases List.mem_cons.mp h3 with rfl | hbase; · exact hFPush true hle
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.2.2 hnd hfan slot t S hS hle
  · -- Free ends: `a0/a1.p0/p1` (`t ≤ 1 < pNew`) map to `v.p0/p1` with `consAt pNew i S`; baseNodes unchanged!
    intro x ⟨ht1, nd, hnd, hep⟩
    have hle_pNew : x.t.le (pNew.fn r0) := PReal.le_trans ht1 (PReal.lt_implies_le hpNew_gt1)
    rcases List.mem_cons.mp hnd with rfl | h1
    · rcases hep with ⟨_, h0 | h0⟩ | ⟨h, _⟩
      · cases x with | mk ep t S hS =>
          dsimp only [Na0] at h0 ht1 ⊢; subst h0
          have hf0 := hf_a0 false t S hS; simp only [Bool.false_eq_true, ↓reduceIte] at hf0
          rw [hf0]; exact ⟨ht1, v, hv, Or.inl ⟨hvt, Or.inl (by dsimp only; rw [hvid])⟩⟩
      · cases x with | mk ep t S hS =>
          dsimp only [Na0] at h0 ht1 ⊢; subst h0
          have hf0 := hf_a1 false t S hS; simp only [Bool.false_eq_true, ↓reduceIte] at hf0
          rw [hf0]; exact ⟨ht1, v, hv, Or.inl ⟨hvt, Or.inr (by dsimp only; rw [hvid])⟩⟩
      · cases h
    rcases List.mem_cons.mp h1 with rfl | h2
    · rcases hep with ⟨_, h0 | h0⟩ | ⟨h, _⟩
      · cases x with | mk ep t S hS =>
          dsimp only [Na1] at h0 ht1 ⊢; subst h0
          have hf0 := hf_a0 true t S hS; simp only [↓reduceIte] at hf0
          rw [hf0]; exact ⟨ht1, v, hv, Or.inl ⟨hvt, Or.inl (by dsimp only; rw [hvid])⟩⟩
      · cases x with | mk ep t S hS =>
          dsimp only [Na1] at h0 ht1 ⊢; subst h0
          have hf0 := hf_a1 true t S hS; simp only [↓reduceIte] at hf0
          rw [hf0]; exact ⟨ht1, v, hv, Or.inl ⟨hvt, Or.inr (by dsimp only; rw [hvid])⟩⟩
      · cases h
    rcases List.mem_cons.mp h2 with rfl | h3; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    rcases List.mem_cons.mp h3 with rfl | hbase; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    have hlt := (hbn nd hbase).2.2.2
    have hfx : f x = x := (hf_old x (fun _ _ h => by rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hi ▸ hlt))).trans
      (ExpV.ext (by dsimp only [unDetach4V]; rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1]; rfl)) rfl rfl)
    rw [hfx]; exact ⟨ht1, nd, (hbn nd hbase).1, hep⟩
  · -- Free-end injectivity (`consAt_inj` separates `a0` from `a1`, and `vid ∉ baseNodes` separates from baseNodes)!
    intro x y ⟨hx1, ndx, hndx, hepx⟩ ⟨hy1, ndy, hndy, hepy⟩ hfeq
    have hcls : ∀ (z : ExpV) (hz1 : z.t.le PReal.one), ∀ nd ∈ net'.nodes,
        ((nd.tag = .negTag .app ∧ (z.ep = .node nd.id .p0 ∨ z.ep = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ z.ep = .node nd.id .p2)) →
        (∃ (i s : Bool), z.ep = .node (if i then a1 else a0) (if s then .p1 else .p0) ∧
          f z = ⟨.node vid (if s then .p1 else .p0), z.t, consAt (pNew.fn r0) i z.S, consAt_valid (PReal.le_trans hz1 (PReal.lt_implies_le hpNew_gt1)) i z.htail⟩) ∨
        (f z = z ∧ ∀ sl, z.ep ≠ .node vid sl) := by
      intro z hz1 nd hnd hep
      have hle : z.t.le (pNew.fn r0) := PReal.le_trans hz1 (PReal.lt_implies_le hpNew_gt1)
      rcases List.mem_cons.mp hnd with rfl | h1
      · rcases hep with ⟨_, h0 | h0⟩ | ⟨h, _⟩
        · refine Or.inl ⟨false, false, h0, ?_⟩
          cases z with | mk ep t S hS =>
            dsimp only [Na0] at h0 hle ⊢; subst h0
            have hf0 := hf_a0 false t S hS; simp only [Bool.false_eq_true, ↓reduceIte] at hf0
            rw [hf0]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle])
        · refine Or.inl ⟨false, true, h0, ?_⟩
          cases z with | mk ep t S hS =>
            dsimp only [Na0] at h0 hle ⊢; subst h0
            have hf0 := hf_a1 false t S hS; simp only [Bool.false_eq_true, ↓reduceIte] at hf0
            rw [hf0]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle])
        · cases h
      rcases List.mem_cons.mp h1 with rfl | h2
      · rcases hep with ⟨_, h0 | h0⟩ | ⟨h, _⟩
        · refine Or.inl ⟨true, false, h0, ?_⟩
          cases z with | mk ep t S hS =>
            dsimp only [Na1] at h0 hle ⊢; subst h0
            have hf0 := hf_a0 true t S hS; simp only [↓reduceIte] at hf0
            rw [hf0]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle])
        · refine Or.inl ⟨true, true, h0, ?_⟩
          cases z with | mk ep t S hS =>
            dsimp only [Na1] at h0 hle ⊢; subst h0
            have hf0 := hf_a1 true t S hS; simp only [↓reduceIte] at hf0
            rw [hf0]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle])
        · cases h
      rcases List.mem_cons.mp h2 with rfl | h3; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      rcases List.mem_cons.mp h3 with rfl | hbase; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      obtain ⟨_, _, hnv, hlt⟩ := hbn nd hbase
      refine Or.inr ⟨(hf_old z (fun _ _ h => by rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hi ▸ hlt))).trans
          (ExpV.ext (by dsimp only [unDetach4V]; rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1]; rfl)) rfl rfl), fun sl h => ?_⟩
      rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hnv hi)
    rcases hcls x hx1 ndx hndx hepx with ⟨ix, sx, hxep, hfx⟩ | ⟨hfx, hxn⟩ <;>
    rcases hcls y hy1 ndy hndy hepy with ⟨iy, sy, hyep, hfy⟩ | ⟨hfy, hyn⟩
    · rw [hfx, hfy] at hfeq
      have hep_eq := congrArg ExpV.ep hfeq; have ht_eq := congrArg ExpV.t hfeq; have hS_eq := congrArg ExpV.S hfeq
      dsimp only at hep_eq ht_eq hS_eq
      have hs : sx = sy := by cases sx <;> cases sy <;> (try rfl) <;> (injection hep_eq with _ hs'; cases hs')
      obtain ⟨hi, hS'⟩ := consAt_inj hS_eq
      subst hs; subst hi; exact ExpV.ext (hxep.trans hyep.symm) ht_eq hS'
    · rw [hfx, hfy] at hfeq; exact False.elim (hyn _ (congrArg ExpV.ep hfeq).symm)
    · rw [hfx, hfy] at hfeq; exact False.elim (hxn _ (congrArg ExpV.ep hfeq))
    · rwa [hfx, hfy] at hfeq
  · -- Marks: `fN.p0` & `fP.p0` at `t = pNew(r0) > 1` map to `u.p0` (`germHomeo w`); baseNodes unchanged!
    intro x m' hm'
    have hex : expHasMark net' r0 x := by unfold expandedGraph expMark at hm'; dsimp only at hm'; split at hm'; assumption; cases hm'
    unfold expandedGraph expMark at hm'; dsimp only at hm'; rw [dif_pos hex] at hm'
    have hspec := Classical.choose_spec hex
    let ch := Classical.choose hex
    have hch_mem : ch ∈ net'.nodes := hspec.1
    have hch_fan : ch.tag = .posTag .dupPos ∨ ch.tag = .negTag .dupNeg := hspec.2.1
    have hch_ep : x.ep = .node ch.id .p0 := hspec.2.2.1
    have hch_t : x.t = ch.fanPt.fn r0 := hspec.2.2.2.1
    have hch_S : x.S x.t = [] := hspec.2.2.2.2
    injection hm' with hm'_eq
    have hFMark : ∀ isP : Bool, ch.id = (if isP then fP else fN) → ch.fanPt = pNew →
        ∃ m, (expandedGraph net r0).mark (f x) = some m ∧ R x m = m' := by
      intro isP hid hfp
      have hx_ep : x.ep = .node (if isP then fP else fN) .p0 := hid ▸ hch_ep
      have hxt_gt1 : PReal.one.lt x.t := by rw [hch_t, hfp]; exact hpNew_gt1
      have hfx : f x = ⟨.node uid .p0, W0.bwd x.t, pushTail W0.inv x.t x.S, pushTail_valid W0.inv _ _⟩ := by
        cases x with | mk ep t S hS => change ep = _ at hx_ep; subst hx_ep; exact hf_fan0_hi isP t hxt_gt1 S hS
      have hft_pu : (f x).t = p_u := by rw [hfx]; dsimp only; rw [hch_t, hfp]; exact W0.bwd_fwd p_u
      have hfS_nil : (f x).S (f x).t = [] := by
        rw [hfx]; dsimp only; unfold pushTail; dsimp only [Homeo0.inv]
        rw [if_pos (PReal.le_refl _), W0.fwd_bwd, hch_S]
      have hmu := expMark_eq_some_of_node hs.wf hu (Or.inl hut)
        (by rw [hfx]; dsimp only; rw [huid]) hft_pu hfS_nil
      refine ⟨Germ.mk u.fanPt.fn (u.fanPt.cont r0) hft_pu.symm, hmu, ?_⟩
      rw [← hm'_eq]
      cases x with | mk ep t S hS =>
        change ep = _ at hx_ep; subst hx_ep; rw [hR_fan0_hi isP t hxt_gt1 S hS]
        have hmk_eq : ∀ (p1 : CurvePt) (hp1 : p1 = pNew) (h1 : p1.fn r0 = t),
            (W0.fwd_bwd t ▸ germHomeo w ((show (f _).t = W0.bwd t from congrArg ExpV.t (hf_fan0_hi isP t hxt_gt1 S hS)) ▸ Germ.mk u.fanPt.fn (u.fanPt.cont r0) hft_pu.symm) : Germ r0 t) =
            Germ.mk p1.fn (p1.cont r0) h1 := by
          intro p1 hp1; subst hp1; intro h1
          rw [germ_cast_mk]; change (W0.fwd_bwd t ▸ Germ.mk _ _ _ : Germ r0 t) = _; rw [germ_cast_mk]; rfl
        exact hmk_eq ch.fanPt hfp hch_t.symm
    rcases List.mem_cons.mp hch_mem with h0 | h1; · rw [h0] at hch_fan; rcases hch_fan with h | h <;> cases h
    rcases List.mem_cons.mp h1 with h0 | h2; · rw [h0] at hch_fan; rcases hch_fan with h | h <;> cases h
    rcases List.mem_cons.mp h2 with h0 | h3; · exact hFMark false (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    rcases List.mem_cons.mp h3 with h0 | hbase; · exact hFMark true (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    · have hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId := fun _ _ h => by
        rw [hch_ep] at h; injection h with hi; exact hi ▸ (hbn ch hbase).2.2.2
      have hfx : f x = x := (hf_old x hok).trans (ExpV.ext (by dsimp only [unDetach4V]; rw [hch_ep]; rfl) rfl rfl)
      have hm_eq := expMark_eq_some_of_node hs.wf (hbn ch hbase).1 hch_fan hch_ep hch_t hch_S
      refine ⟨(congrArg ExpV.t hfx.symm ▸ m' : Germ r0 (f x).t), ?_, ?_⟩
      · change expMark net r0 (f x) = _; rw [expMark_congr hfx hm_eq, ← hm'_eq]
      · rw [hR_old x hok, germ_cast_symm_cancel]

set_option maxHeartbeats 800000 in
/-- Rule 9: `LN` (`lam_dupNeg`) preserves `GermInvariant`! -/
private theorem stepStage1_ln_preserves {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    {uid vid : Nat} {u v : FamNode} {em : FamWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0) :
    let pNew := CurvePt.addOne (CurvePt.apply em.weight.inv v.fanPt)
    let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
    GermInvariant (expandedGraph
      ⟨⟨l0, .posTag .lam, 0, CurvePt.const PReal.one, []⟩ ::
       ⟨l1, .posTag .lam, 0, CurvePt.const PReal.one, []⟩ ::
       ⟨fP, .posTag .dupPos, v.fanId, pNew, v.reflKey⟩ ::
       ⟨fN, .negTag .dupNeg, v.fanId, pNew, v.reflKey⟩ :: removeFamNodes uid vid net.nodes,
       ⟨.node l0 .p0, .sock 2, em.weight⟩ :: ⟨.node l1 .p0, .sock 3, em.weight⟩ ::
       ⟨.node fP .p0, .sock 0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node fN .p0, HomeoFam.idFam⟩ ::
       ⟨.node l0 .p1, .node fP .p1, HomeoFam.idFam⟩ :: ⟨.node l1 .p1, .node fP .p2, HomeoFam.idFam⟩ ::
       ⟨.node fN .p1, .node l0 .p2, HomeoFam.idFam⟩ :: ⟨.node fN .p2, .node l1 .p2, HomeoFam.idFam⟩ ::
         remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
       net.nextId + 4, net.nextFanId, net.eventClock + 1⟩ r0) := by
  intro pNew l0 l1 fP fN
  let w := em.weight
  let W0 := w.atR r0
  let p_v := v.fanPt.fn r0
  let p_bwd := W0.bwd p_v
  have hup0 : isOutPort u.tag .p0 := by rw [hut]; trivial
  have hvp0 : isInPort v.tag .p0 := by rw [hvt]; trivial
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  have hpNew_gt1 : PReal.one.lt (pNew.fn r0) := PReal.lt_add_right PReal.one p_bwd
  let Nl0 : FamNode := ⟨l0, .posTag .lam, 0, CurvePt.const PReal.one, []⟩
  let Nl1 : FamNode := ⟨l1, .posTag .lam, 0, CurvePt.const PReal.one, []⟩
  let NfP : FamNode := ⟨fP, .posTag .dupPos, v.fanId, pNew, v.reflKey⟩
  let NfN : FamNode := ⟨fN, .negTag .dupNeg, v.fanId, pNew, v.reflKey⟩
  let net' : FamNet :=
    ⟨Nl0 :: Nl1 :: NfP :: NfN :: removeFamNodes uid vid net.nodes,
     ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
     ⟨.node fP .p0, .sock 0, HomeoFam.idFam⟩ :: ⟨.sock 1, .node fN .p0, HomeoFam.idFam⟩ ::
     ⟨.node l0 .p1, .node fP .p1, HomeoFam.idFam⟩ :: ⟨.node l1 .p1, .node fP .p2, HomeoFam.idFam⟩ ::
     ⟨.node fN .p1, .node l0 .p2, HomeoFam.idFam⟩ :: ⟨.node fN .p2, .node l1 .p2, HomeoFam.idFam⟩ ::
       remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
     net.nextId + 4, net.nextFanId, net.eventClock + 1⟩
  let f : ExpV → ExpV := fun x =>
    if h : (x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t then
      ⟨.node vid .p0, W0.fwd (PReal.sub x.t PReal.one h.2),
        pushTail W0 (PReal.sub x.t PReal.one h.2) (pushSubOne x.t h.2 x.S), pushTail_valid _ _ _⟩
    else if x.ep = .node fP .p0 then ⟨.node uid .p1, x.t, x.S, x.htail⟩
    else if x.ep = .node fN .p0 then ⟨.node uid .p2, x.t, x.S, x.htail⟩
    else if x.ep = .node l0 .p0 then ⟨.node uid .p0, x.t, consIf x.t p_bwd false x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node l1 .p0 then ⟨.node uid .p0, x.t, consIf x.t p_bwd true x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node l0 .p1 ∨ x.ep = .node fP .p1 then ⟨.node uid .p1, x.t, consIf x.t (pNew.fn r0) false x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node l1 .p1 ∨ x.ep = .node fP .p2 then ⟨.node uid .p1, x.t, consIf x.t (pNew.fn r0) true x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node l0 .p2 ∨ x.ep = .node fN .p1 then ⟨.node uid .p2, x.t, consIf x.t (pNew.fn r0) false x.S, consIf_valid _ _ _ x.htail⟩
    else if x.ep = .node l1 .p2 ∨ x.ep = .node fN .p2 then ⟨.node uid .p2, x.t, consIf x.t (pNew.fn r0) true x.S, consIf_valid _ _ _ x.htail⟩
    else unDetach4V uid vid x
  have hft_hi : ∀ (x : ExpV) (h : (x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t),
      (f x).t = W0.fwd (PReal.sub x.t PReal.one h.2) := by
    intro x h; dsimp only [f]; rw [dif_pos h]
  have hft_id : ∀ (x : ExpV) (hn : ¬ ((x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t)),
      (f x).t = x.t := by
    intro x hn; dsimp only [f]; rw [dif_neg hn]
    split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; split; rfl; rfl
  have hback_t : ∀ {t : PReal} (ht : PReal.one.lt t), PReal.one.add (W0.bwd (W0.fwd (PReal.sub t PReal.one ht))) = t :=
    fun ht => by rw [W0.bwd_fwd, preal_one_add_sub_one ht]
  let R : (x : ExpV) → Germ r0 (f x).t → Germ r0 x.t := fun x g =>
    if h : (x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t then
      (hback_t h.2 ▸ germAddOne (germHomeo w.inv (hft_hi x h ▸ g : Germ r0 (W0.fwd (PReal.sub x.t PReal.one h.2)))) : Germ r0 x.t)
    else (hft_id x h ▸ g : Germ r0 x.t)
  let Rinv : (x : ExpV) → Germ r0 x.t → Germ r0 (f x).t := fun x g =>
    if h : (x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t then
      ((hft_hi x h).symm ▸ germHomeo w (germSubOne h.2 g) : Germ r0 (f x).t)
    else ((hft_id x h).symm ▸ g : Germ r0 (f x).t)
  have hga_of_eq : ∀ {a b : PReal} (hab : a = b) (g1 : Germ r0 a) (g2 : Germ r0 b),
      (hab ▸ g1 : Germ r0 b) = g2 →
      (congrArg PReal.one.add hab ▸ germAddOne g1 : Germ r0 (PReal.one.add b)) = germAddOne g2 := by
    intro a b hab; subst hab; intro _ _ h; exact congrArg germAddOne h
  have hR_Rinv : ∀ x y, R x (Rinv x y) = y := by
    intro x y; dsimp only [R, Rinv]
    by_cases h : (x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t
    · rw [dif_pos h, dif_pos h, germ_cast_symm_cancel]
      have h1 := hga_of_eq (W0.bwd_fwd (PReal.sub x.t PReal.one h.2)) _ _ (germHomeo_bwd_fwd w (germSubOne h.2 y))
      have h2 := congrArg (fun z : Germ r0 (PReal.one.add (PReal.sub x.t PReal.one h.2)) => (preal_one_add_sub_one h.2 ▸ z : Germ r0 x.t)) h1
      dsimp only at h2; rw [germ_cast_trans, germAddOne_subOne h.2 y] at h2; exact h2
    · rw [dif_neg h, dif_neg h, germ_cast_symm_cancel]
  have hf_old : ∀ x : ExpV, (∀ nid sl, x.ep = .node nid sl → nid < net.nextId) → f x = unDetach4V uid vid x := by
    intro x hok; dsimp only [f]
    rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (have := hok _ _ h; omega))]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by intro h; have := hok _ _ h; omega)]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
    rw [if_neg (by rintro (h | h) <;> (have := hok _ _ h; omega))]
  have hR_old : ∀ (x : ExpV) (hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId) (g : Germ r0 (f x).t),
      R x g = (congrArg ExpV.t (hf_old x hok) ▸ g : Germ r0 x.t) := by
    intro x hok g; dsimp only [R]; rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (have := hok _ _ h; omega))]
  have hf_l0 : ∀ i : Bool, ∀ t S hS, f ⟨.node (if i then l1 else l0) .p0, t, S, hS⟩ =
      ⟨.node uid .p0, t, consIf t p_bwd i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos rfl] | rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))] | rw [if_neg (by intro h; injection h with hi; omega)])
  have hf_l1 : ∀ i : Bool, ∀ t S hS, f ⟨.node (if i then l1 else l0) .p1, t, S, hS⟩ =
      ⟨.node uid .p1, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inl rfl)] | rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_fP_aux : ∀ i : Bool, ∀ t S hS, f ⟨.node fP (if i then .p2 else .p1), t, S, hS⟩ =
      ⟨.node uid .p1, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inr rfl)] | rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_l2 : ∀ i : Bool, ∀ t S hS, f ⟨.node (if i then l1 else l0) .p2, t, S, hS⟩ =
      ⟨.node uid .p2, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inl rfl)] | rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_fN_aux : ∀ i : Bool, ∀ t S hS, f ⟨.node fN (if i then .p2 else .p1), t, S, hS⟩ =
      ⟨.node uid .p2, t, consIf t (pNew.fn r0) i S, consIf_valid _ _ _ hS⟩ := by
    intro i t S hS; cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    all_goals repeat (first | rw [if_pos (Or.inr rfl)] | rw [dif_neg (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))] | rw [if_neg (by intro h; injection h with hi hs; first | omega | cases hs)] | rw [if_neg (by rintro (h | h) <;> (injection h with hi hs; first | omega | cases hs))])
  have hf_fan0_hi : ∀ (isN : Bool) (t : PReal) (ht : PReal.one.lt t) S hS,
      f ⟨.node (if isN then fN else fP) .p0, t, S, hS⟩ =
        ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one ht),
          pushTail W0 (PReal.sub t PReal.one ht) (pushSubOne t ht S), pushTail_valid _ _ _⟩ := by
    intro isN t ht S hS; cases isN <;> (dsimp only [f]; rw [dif_pos ⟨by simp, ht⟩])
  have hf_fan0_lo : ∀ (isN : Bool) (t : PReal) (hle : ¬ PReal.one.lt t) S hS,
      f ⟨.node (if isN then fN else fP) .p0, t, S, hS⟩ =
        ⟨.node uid (if isN then .p2 else .p1), t, S, hS⟩ := by
    intro isN t hle S hS; cases isN <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [f]
    · rw [dif_neg (fun h => hle h.2), if_pos rfl]
    · rw [dif_neg (fun h => hle h.2), if_neg (by intro h; injection h with hi; omega), if_pos rfl]
  have hR_fan0_hi : ∀ (isN : Bool) (t : PReal) (ht : PReal.one.lt t) S hS g,
      R ⟨.node (if isN then fN else fP) .p0, t, S, hS⟩ g =
        (hback_t ht ▸ germAddOne (germHomeo w.inv ((show (f _).t = W0.fwd (PReal.sub t PReal.one ht) from congrArg ExpV.t (hf_fan0_hi isN t ht S hS)) ▸ g : Germ r0 (W0.fwd (PReal.sub t PReal.one ht)))) : Germ r0 t) := by
    intro isN t ht S hS g; dsimp only [R]; rw [dif_pos ⟨by cases isN <;> simp, ht⟩]
  have hR_nonHi : ∀ (x : ExpV) (hn : ¬ ((x.ep = .node fP .p0 ∨ x.ep = .node fN .p0) ∧ PReal.one.lt x.t)) g,
      R x g = (hft_id x hn ▸ g : Germ r0 x.t) := fun x hn g => by dsimp only [R]; rw [dif_neg hn]
  -- Shared walks between `u.p_{1/2}` and `(v.p0, W0.fwd (t - 1), ...)` when `t > 1`!
  have hU_to_V : ∀ (slot : Bool) (t : PReal) (ht : PReal.one.lt t) (S : TailS) (hS : TailValid t S),
      ∃ p : TWalk (expandedGraph net r0)
        ⟨.node uid (if slot then .p2 else .p1), t, S, hS⟩
        ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one ht),
          pushTail W0 (PReal.sub t PReal.one ht) (pushSubOne t ht S), pushTail_valid _ _ _⟩,
        ∀ g, p.transport g = germHomeo w (germSubOne ht g) := by
    intro slot t ht S hS
    have h1 := exp_lam_bwd_walk (r0 := r0) hu hut slot ht S hS
    rw [huid] at h1
    have h2 := exp_wire_walk (r0 := r0) hem (pushSubOne_valid t ht S)
      (u := ⟨.node uid .p0, PReal.sub t PReal.one ht, pushSubOne t ht S, pushSubOne_valid t ht S⟩)
      (v := ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one ht), pushTail W0 (PReal.sub t PReal.one ht) (pushSubOne t ht S), pushTail_valid _ _ _⟩)
      (ExpV.ext hems rfl rfl) (ExpV.ext hemd rfl rfl)
    obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
    exact ⟨p12, fun g => hp12 g⟩
  have hV_to_U : ∀ (slot : Bool) (t : PReal) (ht : PReal.one.lt t) (S : TailS) (hS : TailValid t S),
      ∃ p : TWalk (expandedGraph net r0)
        ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one ht),
          pushTail W0 (PReal.sub t PReal.one ht) (pushSubOne t ht S), pushTail_valid _ _ _⟩
        ⟨.node uid (if slot then .p2 else .p1), t, S, hS⟩,
        ∀ g, p.transport g = (hback_t ht ▸ germAddOne (germHomeo w.inv g) : Germ r0 t) := by
    intro slot t ht S hS
    let t' := PReal.sub t PReal.one ht
    let S' := pushSubOne t ht S
    have h1 := exp_wire_bwd_walk (r0 := r0) hem (pushTail_valid W0 t' S')
      (u := ⟨.node vid .p0, W0.fwd t', pushTail W0 t' S', pushTail_valid W0 t' S'⟩)
      (v := ⟨.node uid .p0, t', S', pushSubOne_valid t ht S⟩)
      (ExpV.ext hemd rfl rfl)
      (ExpV.ext hems (W0.bwd_fwd t') (pushTail_bwd_fwd W0 (pushSubOne_valid t ht S)))
    have h2 : ∃ p : TWalk (expandedGraph net r0)
        ⟨.node uid .p0, t', S', pushSubOne_valid t ht S⟩
        ⟨.node uid (if slot then .p2 else .p1), t, S, hS⟩,
        ∀ g, p.transport g = (preal_one_add_sub_one ht ▸ germAddOne g : Germ r0 t) := by
      let e0 : ExpEdge net r0 := .lamInt u hu hut slot t' S' (pushSubOne_valid t ht S)
      have hes : e0.src = ⟨.node uid .p0, t', S', pushSubOne_valid t ht S⟩ :=
        ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [huid]) rfl rfl
      have hdst : e0.dst = ⟨.node uid (if slot then .p2 else .p1), t, S, hS⟩ :=
        ExpV.ext (by dsimp only [e0, ExpEdge.dst]; rw [huid]) (preal_one_add_sub_one ht) (pushAddOne_pushSubOne ht hS)
      obtain ⟨p, hp⟩ := exp_twalk_cast hes hdst (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
      exact ⟨p, fun g => by rw [hp g]; rfl⟩
    obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
    refine ⟨p12, fun g => ?_⟩
    rw [hp12, germAddOne_cast_arg, germ_cast_trans]
  apply localReplacement_exists_preserves_germInvariant (G := expandedGraph net r0) (G' := expandedGraph net' r0)
    hI f R Rinv hR_Rinv
  · intro e'
    cases e' with
    | wire ew hew t S hS =>
      have hLSock : ∀ i : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if i then l1 else l0) .p0, t, S, hS⟩)
            (f ⟨if i then .sock 3 else .sock 2, W0.fwd t, pushTail W0 t S, pushTail_valid _ _ _⟩),
            ∀ g, germHomeo w (R _ g) = R _ (p.transport g) := by
        intro i
        have hok_d : ∀ nid sl, (if i then PortEndpoint.sock 3 else .sock 2) = .node nid sl → nid < net.nextId := by
          intro _ _ h; cases i <;> cases h
        have hfs := hf_l0 i t S hS
        have hfd : f ⟨if i then .sock 3 else .sock 2, W0.fwd t, pushTail W0 t S, pushTail_valid _ _ _⟩ =
            ⟨.node vid (if i then .p2 else .p1), W0.fwd t, pushTail W0 t S, pushTail_valid _ _ _⟩ := by
          rw [hf_old _ hok_d]; cases i <;> rfl
        have h1 := exp_wire_walk (r0 := r0) hem (consIf_valid t p_bwd i hS)
          (u := ⟨.node uid .p0, t, consIf t p_bwd i S, consIf_valid t p_bwd i hS⟩)
          (v := ⟨.node vid .p0, W0.fwd t, consIf (W0.fwd t) p_v i (pushTail W0 t S), consIf_valid _ _ _ (pushTail_valid _ _ _)⟩)
          (ExpV.ext hems rfl rfl)
          (ExpV.ext hemd rfl (by dsimp only; rw [pushTail_consIf, W0.fwd_bwd]))
        have h2 := exp_fan_out_walk (r0 := r0) hv (Or.inr hvt) i (W0.fwd t) (pushTail W0 t S) (pushTail_valid _ _ _)
        rw [hvid] at h2
        obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p12
        refine ⟨p, fun g => ?_⟩
        rw [hR_nonHi _ (by cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))),
            hR_old ⟨if i then .sock 3 else .sock 2, W0.fwd t, pushTail W0 t S, pushTail_valid _ _ _⟩ hok_d (p.transport g), hp g, hp12, germ_cast_trans]
      rcases List.mem_cons.mp hew with rfl | hew1; · exact hLSock false
      rcases List.mem_cons.mp hew1 with rfl | hew2; · exact hLSock true
      rcases List.mem_cons.mp hew2 with rfl | hew3
      · -- `fP.p0 --id--> .sock 0`
        have hok_d : ∀ nid sl, PortEndpoint.sock 0 = .node nid sl → nid < net.nextId := fun _ _ h => by cases h
        let d0 : ExpV := ⟨.sock 0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩
        have hfd : f d0 = ⟨.node uid .p1, t, S, hS⟩ := by rw [hf_old d0 hok_d]; exact ExpV.ext rfl rfl (pushTail_idFam hS)
        by_cases ht : PReal.one.lt t
        · have hfs : f ⟨.node fP .p0, t, S, hS⟩ = ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one ht), pushTail W0 (PReal.sub t PReal.one ht) (pushSubOne t ht S), pushTail_valid _ _ _⟩ :=
            hf_fan0_hi false t ht S hS
          obtain ⟨p1, hp1⟩ := hV_to_U false t ht S hS
          obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
          refine ⟨p, fun g => ?_⟩
          have hR_s := hR_fan0_hi false t ht S hS g
          change R ⟨.node fP .p0, t, S, hS⟩ g = _ at hR_s
          change germHomeo HomeoFam.idFam (R ⟨.node fP .p0, t, S, hS⟩ g) = R d0 (p.transport g)
          rw [hR_s, hR_old d0 hok_d (p.transport g), germHomeo_id, hp g, hp1]
        · have hfs : f ⟨.node fP .p0, t, S, hS⟩ = ⟨.node uid .p1, t, S, hS⟩ := hf_fan0_lo false t ht S hS
          obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) (hfs.trans hfd.symm)
          refine ⟨p, fun g => ?_⟩
          change germHomeo HomeoFam.idFam (R ⟨.node fP .p0, t, S, hS⟩ g) = R d0 (p.transport g)
          rw [hR_nonHi _ (fun h => ht h.2), hR_old d0 hok_d (p.transport g), hp g, germHomeo_id,
              expV_cast_eq_t (hfs.trans hfd.symm) (congrArg ExpV.t (hfs.trans hfd.symm))]
      rcases List.mem_cons.mp hew3 with rfl | hew4
      · -- `.sock 1 --id--> fN.p0`
        have hok_s : ∀ nid sl, PortEndpoint.sock 1 = .node nid sl → nid < net.nextId := fun _ _ h => by cases h
        have hfs : f ⟨.sock 1, t, S, hS⟩ = ⟨.node uid .p2, t, S, hS⟩ := by rw [hf_old _ hok_s]; rfl
        by_cases ht : PReal.one.lt t
        · have hfd : f ⟨.node fN .p0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ =
              ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one ht), pushTail W0 (PReal.sub t PReal.one ht) (pushSubOne t ht S), pushTail_valid _ _ _⟩ := by
            have h0 := hf_fan0_hi true t ht (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
            simp only [↓reduceIte] at h0
            change f ⟨.node fN .p0, t, _, _⟩ = _
            rw [h0]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
          obtain ⟨p1, hp1⟩ := hU_to_V true t ht S hS
          obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
          refine ⟨p, fun g => ?_⟩
          have hR_d := hR_fan0_hi true t ht (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S) (p.transport g)
          change R ⟨.node fN .p0, t, _, _⟩ (p.transport g) = _ at hR_d
          change germHomeo HomeoFam.idFam (R ⟨.sock 1, t, S, hS⟩ g) = R ⟨.node fN .p0, t, _, _⟩ (p.transport g)
          rw [hR_old ⟨.sock 1, t, S, hS⟩ hok_s g, germHomeo_id, hR_d, hp g, hp1, germ_cast_trans]
          have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.fwd (PReal.sub t PReal.one ht) from congrArg ExpV.t (hf_fan0_hi true t ht _ _)) = rfl := rfl
          rw [hsub]
          have hft : (f ⟨.sock 1, t, S, hS⟩).t = t := congrArg ExpV.t hfs
          have hbw := germHomeo_bwd_fwd w (germSubOne ht (hft ▸ g : Germ r0 t))
          have hga := hga_of_eq (W0.bwd_fwd (PReal.sub t PReal.one ht)) _ _ hbw
          have hga2 := congrArg (fun z : Germ r0 (PReal.one.add (PReal.sub t PReal.one ht)) => (preal_one_add_sub_one ht ▸ z : Germ r0 t)) hga
          dsimp only at hga2; rw [germ_cast_trans, germAddOne_subOne ht] at hga2; exact hga2.symm
        · have hfd : f ⟨.node fN .p0, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ =
              ⟨.node uid .p2, t, S, hS⟩ := by
            have h0 := hf_fan0_lo true t ht (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
            simp only [↓reduceIte] at h0
            change f ⟨.node fN .p0, t, _, _⟩ = _
            rw [h0]; exact ExpV.ext rfl rfl (pushTail_idFam hS)
          obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) (hfs.trans hfd.symm)
          refine ⟨p, fun g => ?_⟩
          change germHomeo HomeoFam.idFam (R ⟨.sock 1, t, S, hS⟩ g) = R _ (p.transport g)
          rw [hR_old ⟨.sock 1, t, S, hS⟩ hok_s g, hR_nonHi _ (fun h => ht h.2), hp g, germHomeo_id,
              expV_cast_eq_t (hfs.trans hfd.symm) (congrArg ExpV.t (hfs.trans hfd.symm)), germ_cast_trans]
      rcases List.mem_cons.mp hew4 with rfl | hew5
      · -- `l0.p1 --id--> fP.p1` (nil)
        have heq : f ⟨.node l0 .p1, t, S, hS⟩ = f ⟨.node fP .p1, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_l1 false t S hS; have h2 := hf_fP_aux false t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
          change f ⟨.node l0 .p1, t, S, hS⟩ = f ⟨.node fP .p1, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      rcases List.mem_cons.mp hew5 with rfl | hew6
      · -- `l1.p1 --id--> fP.p2` (nil)
        have heq : f ⟨.node l1 .p1, t, S, hS⟩ = f ⟨.node fP .p2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_l1 true t S hS; have h2 := hf_fP_aux true t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [↓reduceIte] at h1 h2
          change f ⟨.node l1 .p1, t, S, hS⟩ = f ⟨.node fP .p2, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      rcases List.mem_cons.mp hew6 with rfl | hew7
      · -- `fN.p1 --id--> l0.p2` (nil)
        have heq : f ⟨.node fN .p1, t, S, hS⟩ = f ⟨.node l0 .p2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_fN_aux false t S hS; have h2 := hf_l2 false t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
          change f ⟨.node fN .p1, t, S, hS⟩ = f ⟨.node l0 .p2, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      rcases List.mem_cons.mp hew7 with rfl | hbase
      · -- `fN.p2 --id--> l1.p2` (nil)
        have heq : f ⟨.node fN .p2, t, S, hS⟩ = f ⟨.node l1 .p2, (HomeoFam.idFam.atR r0).fwd t, pushTail (HomeoFam.idFam.atR r0) t S, pushTail_valid (HomeoFam.idFam.atR r0) t S⟩ := by
          have h1 := hf_fN_aux true t S hS; have h2 := hf_l2 true t (pushTail (HomeoFam.idFam.atR r0) t S) (pushTail_valid (HomeoFam.idFam.atR r0) t S)
          simp only [↓reduceIte] at h1 h2
          change f ⟨.node fN .p2, t, S, hS⟩ = f ⟨.node l1 .p2, t, _, _⟩
          rw [h1, h2]; exact ExpV.ext rfl rfl (by dsimp only; rw [pushTail_idFam hS])
        obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) heq
        refine ⟨p, fun g => ?_⟩
        change germHomeo HomeoFam.idFam (R _ g) = R _ (p.transport g)
        rw [hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hR_nonHi _ (by rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs)),
            hp g, germHomeo_id, expV_cast_eq_t heq (congrArg ExpV.t heq), germ_cast_trans]
      exact base_wire_walk_of_old hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase t S hS
    | lamInt nd hnd htag slot t S hS =>
      have hLi : ∀ i : Bool,
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if i then l1 else l0) .p0, t, S, hS⟩)
            (f ⟨.node (if i then l1 else l0) (if slot then .p2 else .p1), PReal.one.add t, pushAddOne t S, pushAddOne_valid t S⟩),
            ∀ g, germAddOne (R _ g) = R _ (p.transport g) := by
        intro i
        have hfs := hf_l0 i t S hS
        have hfd : f ⟨.node (if i then l1 else l0) (if slot then .p2 else .p1), PReal.one.add t, pushAddOne t S, pushAddOne_valid t S⟩ =
            ⟨.node uid (if slot then .p2 else .p1), PReal.one.add t,
              consIf (PReal.one.add t) (pNew.fn r0) i (pushAddOne t S), consIf_valid _ _ _ (pushAddOne_valid t S)⟩ := by
          cases slot; exact hf_l1 i _ _ _; exact hf_l2 i _ _ _
        let e0 : ExpEdge net r0 := .lamInt u hu hut slot t (consIf t p_bwd i S) (consIf_valid t p_bwd i hS)
        have hes0 : e0.src = ⟨.node uid .p0, t, consIf t p_bwd i S, consIf_valid t p_bwd i hS⟩ :=
          ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [huid]) rfl rfl
        have hed0 : e0.dst = ⟨.node uid (if slot then .p2 else .p1), PReal.one.add t, consIf (PReal.one.add t) (pNew.fn r0) i (pushAddOne t S), consIf_valid _ _ _ (pushAddOne_valid t S)⟩ :=
          ExpV.ext (by dsimp only [e0, ExpEdge.dst]; rw [huid]) rfl (pushAddOne_consIf t p_bwd i S)
        obtain ⟨p, hp⟩ := exp_twalk_cast (hes0.trans hfs.symm) (hed0.trans hfd.symm) (TWalk.fwdStep (G := expandedGraph net r0) e0 (.nil _))
        refine ⟨p, fun g => ?_⟩
        rw [hR_nonHi _ (by cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (rintro ⟨h | h, _⟩ <;> (injection h with hi; omega))),
            hR_nonHi _ (by cases i <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
            hp g]
        dsimp only [TWalk.transport, expandedGraph, ExpEdge.fwd, e0]
        rw [germAddOne_cast_arg]
        exact germ_cast_nested3 _ _ _ _ _
      rcases List.mem_cons.mp hnd with rfl | h1; · exact hLi false
      rcases List.mem_cons.mp h1 with rfl | h2; · exact hLi true
      rcases List.mem_cons.mp h2 with rfl | h3; · cases htag
      rcases List.mem_cons.mp h3 with rfl | hbase; · cases htag
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).1 hnd htag slot t S hS
    | appInt nd hnd htag slot t S hS hgt =>
      rcases List.mem_cons.mp hnd with rfl | h1; · cases htag
      rcases List.mem_cons.mp h1 with rfl | h2; · cases htag
      rcases List.mem_cons.mp h2 with rfl | h3; · cases htag
      rcases List.mem_cons.mp h3 with rfl | hbase; · cases htag
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.1 hnd htag slot t S hS hgt
    | fanPass nd hnd hfan slot t S hS hgt =>
      have hFPass : ∀ isN : Bool, (pNew.fn r0).lt t →
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if isN then fN else fP) .p0, t, S, hS⟩)
            (f ⟨.node (if isN then fN else fP) (if slot then .p2 else .p1), t, S, hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro isN hgt'
        have ht1 : PReal.one.lt t := PReal.lt_trans hpNew_gt1 hgt'
        have hfs := hf_fan0_hi isN t ht1 S hS
        have hfd : f ⟨.node (if isN then fN else fP) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node uid (if isN then .p2 else .p1), t, S, hS⟩ := by
          cases isN <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [hf_fP_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_neg (PReal.lt_implies_not_le hgt')])
          · rw [hf_fN_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_neg (PReal.lt_implies_not_le hgt')])
        obtain ⟨p1, hp1⟩ := hV_to_U isN t ht1 S hS
        obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
        refine ⟨p, fun g => ?_⟩
        rw [hR_fan0_hi isN t ht1 S hS g,
            hR_nonHi _ (by cases isN <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
            hp g, hp1, germ_cast_trans]
      rcases List.mem_cons.mp hnd with rfl | h1; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h1 with rfl | h2; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h2 with rfl | h3; · exact hFPass false hgt
      rcases List.mem_cons.mp h3 with rfl | hbase; · exact hFPass true hgt
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.2.1 hnd hfan slot t S hS hgt
    | fanPush nd hnd hfan slot t S hS hle =>
      have hFPush : ∀ isN : Bool, ∀ hle' : t.le (pNew.fn r0),
          ∃ p : TWalk (expandedGraph net r0)
            (f ⟨.node (if isN then fN else fP) (if slot then .p2 else .p1), t, S, hS⟩)
            (f ⟨.node (if isN then fN else fP) .p0, t, consAt (pNew.fn r0) slot S, consAt_valid hle' slot hS⟩),
            ∀ g, R _ g = R _ (p.transport g) := by
        intro isN hle'
        have hfs : f ⟨.node (if isN then fN else fP) (if slot then .p2 else .p1), t, S, hS⟩ =
            ⟨.node uid (if isN then .p2 else .p1), t, consAt (pNew.fn r0) slot S, consAt_valid hle' slot hS⟩ := by
          cases isN <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [hf_fP_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle'])
          · rw [hf_fN_aux slot t S hS]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle'])
        by_cases ht1 : PReal.one.lt t
        · have hfd := hf_fan0_hi isN t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS)
          obtain ⟨p1, hp1⟩ := hU_to_V isN t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS)
          obtain ⟨p, hp⟩ := exp_twalk_cast hfs.symm hfd.symm p1
          refine ⟨p, fun g => ?_⟩
          have hR_d := hR_fan0_hi isN t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS) (p.transport g)
          rw [hR_nonHi _ (by cases isN <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
              hR_d, hp g, hp1, germ_cast_trans]
          have hsub : (congrArg ExpV.t hfd.symm).trans (show (f _).t = W0.fwd (PReal.sub t PReal.one ht1) from congrArg ExpV.t hfd) = rfl := rfl
          rw [hsub]
          have hft : (f ⟨.node (if isN then fN else fP) (if slot then .p2 else .p1), t, S, hS⟩).t = t := congrArg ExpV.t hfs
          have h1 := hga_of_eq (W0.bwd_fwd (PReal.sub t PReal.one ht1)) _ _ (germHomeo_bwd_fwd w (germSubOne ht1 (hft ▸ g : Germ r0 t)))
          have h2 := congrArg (fun z : Germ r0 (PReal.one.add (PReal.sub t PReal.one ht1)) => (preal_one_add_sub_one ht1 ▸ z : Germ r0 t)) h1
          dsimp only at h2; rw [germ_cast_trans, germAddOne_subOne ht1] at h2; exact h2.symm
        · have hfd := hf_fan0_lo isN t ht1 (consAt (pNew.fn r0) slot S) (consAt_valid hle' slot hS)
          obtain ⟨p, hp⟩ := twalk_nil_eq (G := expandedGraph net r0) (hfs.trans hfd.symm)
          refine ⟨p, fun g => ?_⟩
          rw [hR_nonHi _ (by cases isN <;> cases slot <;> (rintro ⟨h | h, _⟩ <;> (injection h with _ hs; cases hs))),
              hR_nonHi _ (fun h => ht1 h.2), hp g,
              expV_cast_eq_t (hfs.trans hfd.symm) (congrArg ExpV.t (hfs.trans hfd.symm)), germ_cast_trans]
      rcases List.mem_cons.mp hnd with rfl | h1; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h1 with rfl | h2; · rcases hfan with h | h <;> cases h
      rcases List.mem_cons.mp h2 with rfl | h3; · exact hFPush false hle
      rcases List.mem_cons.mp h3 with rfl | hbase; · exact hFPush true hle
      exact (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f R hf_old hR_old hbase).2.2.2 hnd hfan slot t S hS hle
  · -- Free ends: `l0/l1.p2` (`t ≤ 1 < pNew`) map to `u.p2` with `consAt pNew i S`; baseNodes unchanged!
    intro x ⟨ht1, nd, hnd, hep⟩
    rcases List.mem_cons.mp hnd with rfl | h1
    · rcases hep with ⟨h, _⟩ | ⟨_, h0⟩; · cases h
      cases x with | mk ep t S hS =>
        dsimp only [Nl0] at h0 ht1 ⊢; subst h0
        have hf0 := hf_l2 false t S hS; simp only [Bool.false_eq_true, ↓reduceIte] at hf0
        rw [hf0]; exact ⟨ht1, u, hu, Or.inr ⟨hut, by dsimp only; rw [huid]⟩⟩
    rcases List.mem_cons.mp h1 with rfl | h2
    · rcases hep with ⟨h, _⟩ | ⟨_, h0⟩; · cases h
      cases x with | mk ep t S hS =>
        dsimp only [Nl1] at h0 ht1 ⊢; subst h0
        have hf0 := hf_l2 true t S hS; simp only [↓reduceIte] at hf0
        rw [hf0]; exact ⟨ht1, u, hu, Or.inr ⟨hut, by dsimp only; rw [huid]⟩⟩
    rcases List.mem_cons.mp h2 with rfl | h3; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    rcases List.mem_cons.mp h3 with rfl | hbase; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    have hlt := (hbn nd hbase).2.2.2
    have hfx : f x = x := (hf_old x (fun _ _ h => by rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hi ▸ hlt))).trans
      (ExpV.ext (by dsimp only [unDetach4V]; rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1]; rfl)) rfl rfl)
    rw [hfx]; exact ⟨ht1, nd, (hbn nd hbase).1, hep⟩
  · -- Free-end injectivity!
    intro x y ⟨hx1, ndx, hndx, hepx⟩ ⟨hy1, ndy, hndy, hepy⟩ hfeq
    have hcls : ∀ (z : ExpV) (hz1 : z.t.le PReal.one), ∀ nd ∈ net'.nodes,
        ((nd.tag = .negTag .app ∧ (z.ep = .node nd.id .p0 ∨ z.ep = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ z.ep = .node nd.id .p2)) →
        (∃ (i : Bool), z.ep = .node (if i then l1 else l0) .p2 ∧
          f z = ⟨.node uid .p2, z.t, consAt (pNew.fn r0) i z.S, consAt_valid (PReal.le_trans hz1 (PReal.lt_implies_le hpNew_gt1)) i z.htail⟩) ∨
        (f z = z ∧ ∀ sl, z.ep ≠ .node uid sl) := by
      intro z hz1 nd hnd hep
      have hle : z.t.le (pNew.fn r0) := PReal.le_trans hz1 (PReal.lt_implies_le hpNew_gt1)
      rcases List.mem_cons.mp hnd with rfl | h1
      · rcases hep with ⟨h, _⟩ | ⟨_, h0⟩; · cases h
        refine Or.inl ⟨false, h0, ?_⟩
        cases z with | mk ep t S hS =>
          dsimp only [Nl0] at h0 hle ⊢; subst h0
          have hf0 := hf_l2 false t S hS; simp only [Bool.false_eq_true, ↓reduceIte] at hf0
          rw [hf0]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle])
      rcases List.mem_cons.mp h1 with rfl | h2
      · rcases hep with ⟨h, _⟩ | ⟨_, h0⟩; · cases h
        refine Or.inl ⟨true, h0, ?_⟩
        cases z with | mk ep t S hS =>
          dsimp only [Nl1] at h0 hle ⊢; subst h0
          have hf0 := hf_l2 true t S hS; simp only [↓reduceIte] at hf0
          rw [hf0]; exact ExpV.ext rfl rfl (by dsimp only; unfold consIf; rw [if_pos hle])
      rcases List.mem_cons.mp h2 with rfl | h3; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      rcases List.mem_cons.mp h3 with rfl | hbase; · rcases hep with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      obtain ⟨_, hnu, _, hlt⟩ := hbn nd hbase
      refine Or.inr ⟨(hf_old z (fun _ _ h => by rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hi ▸ hlt))).trans
          (ExpV.ext (by dsimp only [unDetach4V]; rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1]; rfl)) rfl rfl), fun sl h => ?_⟩
      rcases hep with ⟨_, h1 | h1⟩ | ⟨_, h1⟩ <;> (rw [h1] at h; injection h with hi; exact hnu hi)
    rcases hcls x hx1 ndx hndx hepx with ⟨ix, hxep, hfx⟩ | ⟨hfx, hxn⟩ <;>
    rcases hcls y hy1 ndy hndy hepy with ⟨iy, hyep, hfy⟩ | ⟨hfy, hyn⟩
    · rw [hfx, hfy] at hfeq
      injection hfeq with _ ht_eq hS_eq
      obtain ⟨hi, hS'⟩ := consAt_inj hS_eq
      subst hi; exact ExpV.ext (hxep.trans hyep.symm) ht_eq hS'
    · rw [hfx, hfy] at hfeq; exact False.elim (hyn _ (congrArg ExpV.ep hfeq).symm)
    · rw [hfx, hfy] at hfeq; exact False.elim (hxn _ (congrArg ExpV.ep hfeq))
    · rwa [hfx, hfy] at hfeq
  · -- Marks: `fP.p0` & `fN.p0` at `t = 1 + W0.bwd p_v > 1` map to `v.p0` (`germAddOne ∘ germHomeo w.inv`); baseNodes unchanged!
    intro x m' hm'
    have hex : expHasMark net' r0 x := by unfold expandedGraph expMark at hm'; dsimp only at hm'; split at hm'; assumption; cases hm'
    unfold expandedGraph expMark at hm'; dsimp only at hm'; rw [dif_pos hex] at hm'
    have hspec := Classical.choose_spec hex
    let ch := Classical.choose hex
    have hch_mem : ch ∈ net'.nodes := hspec.1
    have hch_fan : ch.tag = .posTag .dupPos ∨ ch.tag = .negTag .dupNeg := hspec.2.1
    have hch_ep : x.ep = .node ch.id .p0 := hspec.2.2.1
    have hch_t : x.t = ch.fanPt.fn r0 := hspec.2.2.2.1
    have hch_S : x.S x.t = [] := hspec.2.2.2.2
    injection hm' with hm'_eq
    have hFMark : ∀ isN : Bool, ch.id = (if isN then fN else fP) → ch.fanPt = pNew →
        ∃ m, (expandedGraph net r0).mark (f x) = some m ∧ R x m = m' := by
      intro isN hid hfp
      have hx_ep : x.ep = .node (if isN then fN else fP) .p0 := hid ▸ hch_ep
      have hxt_gt1 : PReal.one.lt x.t := by rw [hch_t, hfp]; exact hpNew_gt1
      have hfx : f x = ⟨.node vid .p0, W0.fwd (PReal.sub x.t PReal.one hxt_gt1),
          pushTail W0 (PReal.sub x.t PReal.one hxt_gt1) (pushSubOne x.t hxt_gt1 x.S), pushTail_valid _ _ _⟩ := by
        cases x with | mk ep t S hS => change ep = _ at hx_ep; subst hx_ep; exact hf_fan0_hi isN t hxt_gt1 S hS
      have hsub_eq : PReal.sub x.t PReal.one hxt_gt1 = p_bwd :=
        PReal.add_cancel_left (x := PReal.one) (by rw [preal_one_add_sub_one hxt_gt1, hch_t, hfp]; rfl)
      have hft_pv : (f x).t = p_v := by rw [hfx]; dsimp only; rw [hsub_eq]; exact W0.fwd_bwd p_v
      have hfS_nil : (f x).S (f x).t = [] := by
        rw [hfx]; dsimp only; unfold pushTail pushSubOne
        rw [if_pos (PReal.le_refl _), W0.bwd_fwd, if_pos (PReal.le_refl _), preal_one_add_sub_one hxt_gt1, hch_S]
      have hmv := expMark_eq_some_of_node hs.wf hv (Or.inr hvt)
        (by rw [hfx]; dsimp only; rw [hvid]) hft_pv hfS_nil
      refine ⟨Germ.mk v.fanPt.fn (v.fanPt.cont r0) hft_pv.symm, hmv, ?_⟩
      rw [← hm'_eq]
      cases x with | mk ep t S hS =>
        change ep = _ at hx_ep; change PReal.one.lt t at hxt_gt1; subst hx_ep; rw [hR_fan0_hi isN t hxt_gt1 S hS]
        have hmk_eq : ∀ (p1 : CurvePt) (hp1 : p1 = pNew) (h1 : p1.fn r0 = t),
            (hback_t hxt_gt1 ▸ germAddOne (germHomeo w.inv ((show (f _).t = W0.fwd (PReal.sub t PReal.one hxt_gt1) from congrArg ExpV.t (hf_fan0_hi isN t hxt_gt1 S hS)) ▸ Germ.mk v.fanPt.fn (v.fanPt.cont r0) hft_pv.symm)) : Germ r0 t) =
            Germ.mk p1.fn (p1.cont r0) h1 := by
          intro p1 hp1; subst hp1; intro h1
          rw [germ_cast_mk]; change (hback_t hxt_gt1 ▸ Germ.mk _ _ _ : Germ r0 t) = _; rw [germ_cast_mk]; rfl
        exact hmk_eq ch.fanPt hfp hch_t.symm
    rcases List.mem_cons.mp hch_mem with h0 | h1; · rw [h0] at hch_fan; rcases hch_fan with h | h <;> cases h
    rcases List.mem_cons.mp h1 with h0 | h2; · rw [h0] at hch_fan; rcases hch_fan with h | h <;> cases h
    rcases List.mem_cons.mp h2 with h0 | h3; · exact hFMark false (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    rcases List.mem_cons.mp h3 with h0 | hbase; · exact hFMark true (congrArg FamNode.id h0) (congrArg FamNode.fanPt h0)
    · have hok : ∀ nid sl, x.ep = .node nid sl → nid < net.nextId := fun _ _ h => by
        rw [hch_ep] at h; injection h with hi; exact hi ▸ (hbn ch hbase).2.2.2
      have hfx : f x = x := (hf_old x hok).trans (ExpV.ext (by dsimp only [unDetach4V]; rw [hch_ep]; rfl) rfl rfl)
      have hm_eq := expMark_eq_some_of_node hs.wf (hbn ch hbase).1 hch_fan hch_ep hch_t hch_S
      refine ⟨(congrArg ExpV.t hfx.symm ▸ m' : Germ r0 (f x).t), ?_, ?_⟩
      · change expMark net r0 (f x) = _; rw [expMark_congr hfx hm_eq, ← hm'_eq]
      · rw [hR_old x hok, germ_cast_symm_cancel]

private def addEdgesLiftWalk {G : TGraph} {AddEdge : Type}
    {asrc adst : AddEdge → G.V}
    {afwd : (a : AddEdge) → G.E (asrc a) → G.E (adst a)}
    {abwd : (a : AddEdge) → G.E (adst a) → G.E (asrc a)}
    {habwd_fwd : ∀ a x, abwd a (afwd a x) = x}
    {hafwd_bwd : ∀ a y, afwd a (abwd a y) = y}
    {consumed : G.V → Prop} {u v : G.V} :
    TWalk G u v → TWalk (addEdgesGraph G AddEdge asrc adst afwd abwd habwd_fwd hafwd_bwd consumed) u v
  | .nil x => TWalk.nil (G := addEdgesGraph G AddEdge asrc adst afwd abwd habwd_fwd hafwd_bwd consumed) x
  | .fwdStep e p => TWalk.fwdStep (G := addEdgesGraph G AddEdge asrc adst afwd abwd habwd_fwd hafwd_bwd consumed) (Sum.inl e) (addEdgesLiftWalk p)
  | .bwdStep e p => TWalk.bwdStep (G := addEdgesGraph G AddEdge asrc adst afwd abwd habwd_fwd hafwd_bwd consumed) (Sum.inl e) (addEdgesLiftWalk p)

private theorem addEdgesLiftWalk_transport {G : TGraph} {AddEdge : Type}
    {asrc adst : AddEdge → G.V}
    {afwd : (a : AddEdge) → G.E (asrc a) → G.E (adst a)}
    {abwd : (a : AddEdge) → G.E (adst a) → G.E (asrc a)}
    {habwd_fwd : ∀ a x, abwd a (afwd a x) = x}
    {hafwd_bwd : ∀ a y, afwd a (abwd a y) = y}
    {consumed : G.V → Prop} {u v : G.V} (p : TWalk G u v) (x : G.E u) :
    (addEdgesLiftWalk (AddEdge := AddEdge) (asrc := asrc) (adst := adst) (afwd := afwd) (abwd := abwd)
      (habwd_fwd := habwd_fwd) (hafwd_bwd := hafwd_bwd) (consumed := consumed) p).transport x = p.transport x := by
  induction p with
  | nil _ => rfl
  | fwdStep e _ ih => exact ih (G.fwd e x)
  | bwdStep e _ ih => exact ih (G.bwd e x)

/-- Helper for `BETA` (`lam_app`): the 3 disjoint low-region added edges consuming `v.p1`, `u.p2`, and `v.p0` free ends! -/
private inductive BetaAddEdge (r0 : UnitR) (B_fam : HomeoFam) where
  | varLow (t : PReal) (ht : t.le PReal.one) (S : TailS) (hS : TailValid t S)
  | bodyLow1 (t : PReal) (ht : t.le PReal.one) (S : TailS) (hS : TailValid t S)
  | bodyLow2 (t : PReal) (hgt : PReal.one.lt t) (hle : ((B_fam.atR r0).fwd t).le PReal.one) (S : TailS) (hS : TailValid t S)

/-- Rule 10 (Core Rule 6): `BETA` (`lam_app`) preserves `GermInvariant` via 2-step `consumeFreeEnds` + `localReplacement`! -/
private theorem stepStage1_beta_preserves {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    {uid vid : Nat} {u v : FamNode} {em : FamWire} {B_fam : HomeoFam}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes)
    (huid : u.id = uid) (hvid : v.id = vid) (hne : uid ≠ vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hem : em ∈ net.wires) (hems : em.src = .node uid .p0) (hemd : em.dst = .node vid .p0)
    (hHR : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (B_fam.atR r).bwd y = PReal.one.add ((em.weight.atR r).bwd y)) :
    GermInvariant (expandedGraph ⟨removeFamNodes uid vid net.nodes,
      ⟨.sock 2, .sock 0, B_fam.inv⟩ :: ⟨.sock 1, .sock 3, B_fam⟩ ::
        remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
      net.nextId, net.nextFanId, net.eventClock + 1⟩ r0) := by
  let w := em.weight
  let W0 := w.atR r0
  let B0 := B_fam.atR r0
  have hup0 : isOutPort u.tag .p0 := by rw [hut]; trivial
  have hvp0 : isInPort v.tag .p0 := by rw [hvt]; trivial
  obtain ⟨hbn, _, _, _, _⟩ := baseNodes_baseWires_spec hs hu hv huid hvid hne hup0 hvp0 hem hems hemd
  let G := expandedGraph net r0
  -- Step 1: Consume the 3 low-region free-end families (`v.p1`, `u.p2`, `v.p0`) via `consumeFreeEnds_preserves_germInvariant`!
  let asrc : BetaAddEdge r0 B_fam → G.V
    | .varLow t _ S hS => ⟨.node vid .p1, t, S, hS⟩
    | .bodyLow1 t _ S hS => ⟨.node uid .p2, t, S, hS⟩
    | .bodyLow2 t _ _ S hS => ⟨.node uid .p2, t, S, hS⟩
  let adst : BetaAddEdge r0 B_fam → G.V
    | .varLow t _ S _ => ⟨.node uid .p1, B0.bwd t, pushTail B0.inv t S, pushTail_valid B0.inv _ _⟩
    | .bodyLow1 t _ S _ => ⟨.node vid .p2, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩
    | .bodyLow2 t _ _ S _ => ⟨.node vid .p2, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩
  let afwd : (a : BetaAddEdge r0 B_fam) → G.E (asrc a) → G.E (adst a)
    | .varLow _ _ _ _ => germHomeo B_fam.inv
    | .bodyLow1 _ _ _ _ => germHomeo B_fam
    | .bodyLow2 _ _ _ _ _ => germHomeo B_fam
  let abwd : (a : BetaAddEdge r0 B_fam) → G.E (adst a) → G.E (asrc a)
    | .varLow t _ _ _ => fun g => (B0.fwd_bwd t ▸ germHomeo B_fam g : Germ r0 t)
    | .bodyLow1 t _ _ _ => fun g => (B0.bwd_fwd t ▸ germHomeo B_fam.inv g : Germ r0 t)
    | .bodyLow2 t _ _ _ _ => fun g => (B0.bwd_fwd t ▸ germHomeo B_fam.inv g : Germ r0 t)
  have habwd_fwd : ∀ a x, abwd a (afwd a x) = x := by
    intro a x; cases a with
    | varLow _ _ _ _ => exact germHomeo_fwd_bwd B_fam x
    | bodyLow1 _ _ _ _ => exact germHomeo_bwd_fwd B_fam x
    | bodyLow2 _ _ _ _ _ => exact germHomeo_bwd_fwd B_fam x
  have hafwd_bwd : ∀ a y, afwd a (abwd a y) = y := by
    intro a y; cases a with
    | varLow t _ _ _ =>
      dsimp only [afwd, abwd]; rw [germHomeo_cast_arg]; exact germHomeo_bwd_fwd B_fam y
    | bodyLow1 t _ _ _ =>
      dsimp only [afwd, abwd]; rw [germHomeo_cast_arg]; exact germHomeo_fwd_bwd B_fam y
    | bodyLow2 t _ _ _ _ =>
      dsimp only [afwd, abwd]; rw [germHomeo_cast_arg]; exact germHomeo_fwd_bwd B_fam y
  let owner : BetaAddEdge r0 B_fam → G.V
    | .varLow t _ S hS => ⟨.node vid .p1, t, S, hS⟩
    | .bodyLow1 t _ S hS => ⟨.node uid .p2, t, S, hS⟩
    | .bodyLow2 t hgt _ S hS =>
        ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one hgt),
          pushTail W0 (PReal.sub t PReal.one hgt) (pushSubOne t hgt S), pushTail_valid _ _ _⟩
  let consumed : G.V → Prop := fun x =>
    x.ep = .node vid .p1 ∨ x.ep = .node uid .p2 ∨ x.ep = .node vid .p0
  have hGplus : GermInvariant (addEdgesGraph G (BetaAddEdge r0 B_fam) asrc adst afwd abwd habwd_fwd hafwd_bwd consumed) := by
    apply consumeFreeEnds_preserves_germInvariant G hI (BetaAddEdge r0 B_fam) asrc adst afwd abwd habwd_fwd hafwd_bwd consumed owner
    · intro a; cases a with
      | varLow t ht S hS => exact ⟨ht, v, hv, Or.inl ⟨hvt, Or.inr (by dsimp only [owner]; rw [hvid])⟩⟩
      | bodyLow1 t ht S hS => exact ⟨ht, u, hu, Or.inr ⟨hut, by dsimp only [owner]; rw [huid]⟩⟩
      | bodyLow2 t hgt hle S hS =>
        have hsub_le : (PReal.sub t PReal.one hgt).le (W0.bwd PReal.one) := by
          have htb : t.le (B0.bwd PReal.one) := by
            have := (B0.bwd_le_iff (B0.fwd t) PReal.one).mpr hle; rwa [B0.bwd_fwd] at this
          rw [hHR r0 PReal.one (PReal.le_refl _)] at htb
          apply PReal.not_lt_iff_le.mp; intro hlt
          have := PReal.add_lt_add_left (x := PReal.one) hlt
          rw [preal_one_add_sub_one hgt] at this
          exact PReal.lt_irrefl _ (PReal.lt_of_lt_of_le this htb)
        have hW_le1 : (W0.fwd (PReal.sub t PReal.one hgt)).le PReal.one := by
          have := (W0.fwd_le_iff _ _).mpr hsub_le; rwa [W0.fwd_bwd] at this
        exact ⟨hW_le1, v, hv, Or.inl ⟨hvt, Or.inl (by dsimp only [owner]; rw [hvid])⟩⟩
    · intro a; cases a with
      | varLow _ _ _ _ => exact Or.inl rfl
      | bodyLow1 _ _ _ _ => exact Or.inr (Or.inl rfl)
      | bodyLow2 _ _ _ _ => exact Or.inr (Or.inr rfl)
    · intro a; cases a with
      | varLow _ _ _ _ => exact TConn.refl G _
      | bodyLow1 _ _ _ _ => exact TConn.refl G _
      | bodyLow2 t hgt _ S hS =>
        obtain ⟨p1, _⟩ := exp_lam_bwd_walk (r0 := r0) hu hut true hgt S hS
        rw [huid] at p1
        obtain ⟨p2, _⟩ := exp_wire_walk (r0 := r0) hem (pushSubOne_valid t hgt S)
          (u := ⟨.node uid .p0, PReal.sub t PReal.one hgt, pushSubOne t hgt S, pushSubOne_valid t hgt S⟩)
          (v := ⟨.node vid .p0, W0.fwd (PReal.sub t PReal.one hgt), pushTail W0 (PReal.sub t PReal.one hgt) (pushSubOne t hgt S), pushTail_valid _ _ _⟩)
          (ExpV.ext hems rfl rfl) (ExpV.ext hemd rfl rfl)
        exact TConn.symm ⟨p1.append p2⟩
    · intro a1 a2 heq
      cases a1 with
      | varLow t1 ht1 S1 hS1 =>
        cases a2 with
        | varLow t2 ht2 S2 hS2 =>
          have ht : t1 = t2 := congrArg ExpV.t heq; have hS : S1 = S2 := congrArg ExpV.S heq
          subst ht; subst hS; rfl
        | bodyLow1 _ _ _ _ => have h := congrArg ExpV.ep heq; injection h with hi; exact False.elim (hne hi.symm)
        | bodyLow2 _ _ _ _ _ => have h := congrArg ExpV.ep heq; injection h with _ hs; cases hs
      | bodyLow1 t1 ht1 S1 hS1 =>
        cases a2 with
        | varLow _ _ _ _ => have h := congrArg ExpV.ep heq; injection h with hi; exact False.elim (hne hi)
        | bodyLow1 t2 ht2 S2 hS2 =>
          have ht : t1 = t2 := congrArg ExpV.t heq; have hS : S1 = S2 := congrArg ExpV.S heq
          subst ht; subst hS; rfl
        | bodyLow2 _ _ _ _ _ => have h := congrArg ExpV.ep heq; injection h with hi; exact False.elim (hne hi)
      | bodyLow2 t1 hgt1 hle1 S1 hS1 =>
        cases a2 with
        | varLow _ _ _ _ => have h := congrArg ExpV.ep heq; injection h with _ hs; cases hs
        | bodyLow1 _ _ _ _ => have h := congrArg ExpV.ep heq; injection h with hi; exact False.elim (hne hi.symm)
        | bodyLow2 t2 hgt2 hle2 S2 hS2 =>
          have hWt : W0.fwd (PReal.sub t1 PReal.one hgt1) = W0.fwd (PReal.sub t2 PReal.one hgt2) := congrArg ExpV.t heq
          have hsub_eq : PReal.sub t1 PReal.one hgt1 = PReal.sub t2 PReal.one hgt2 := by
            have := congrArg W0.bwd hWt; rwa [W0.bwd_fwd, W0.bwd_fwd] at this
          have ht : t1 = t2 := by
            have := congrArg PReal.one.add hsub_eq; rwa [preal_one_add_sub_one hgt1, preal_one_add_sub_one hgt2] at this
          subst ht
          have hS_eq : pushTail W0 (PReal.sub t1 PReal.one hgt1) (pushSubOne t1 hgt1 S1) =
              pushTail W0 (PReal.sub t1 PReal.one hgt1) (pushSubOne t1 hgt1 S2) := congrArg ExpV.S heq
          have hps : pushSubOne t1 hgt1 S1 = pushSubOne t1 hgt1 S2 := by
            have := congrArg (pushTail W0.inv (W0.fwd (PReal.sub t1 PReal.one hgt1))) hS_eq
            rwa [pushTail_bwd_fwd W0 (pushSubOne_valid t1 hgt1 S1), pushTail_bwd_fwd W0 (pushSubOne_valid t1 hgt1 S2)] at this
          have hS : S1 = S2 := by
            have := congrArg (pushAddOne (PReal.sub t1 PReal.one hgt1)) hps
            rwa [pushAddOne_pushSubOne hgt1 hS1, pushAddOne_pushSubOne hgt1 hS2] at this
          subst hS; rfl
  -- Step 2: Map `expandedGraph net' r0` into `Gplus` via `unDetach4V uid vid`!
  let Gplus := addEdgesGraph G (BetaAddEdge r0 B_fam) asrc adst afwd abwd habwd_fwd hafwd_bwd consumed
  let liftG : ∀ {a b : ExpV}, TWalk G a b → TWalk Gplus a b :=
    fun p => addEdgesLiftWalk p
  have hliftG_tr : ∀ {a b : ExpV} (p : TWalk G a b) (x : Germ r0 a.t), (liftG p).transport x = p.transport x :=
    fun p x => addEdgesLiftWalk_transport p x
  let net' : FamNet := ⟨removeFamNodes uid vid net.nodes,
    ⟨.sock 2, .sock 0, B_fam.inv⟩ :: ⟨.sock 1, .sock 3, B_fam⟩ ::
      remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid net.wires),
    net.nextId, net.nextFanId, net.eventClock + 1⟩
  let f : ExpV → ExpV := unDetach4V uid vid
  apply localReplacement_exists_preserves_germInvariant (G := Gplus) (G' := expandedGraph net' r0)
    hGplus f (fun _ g => g) (fun _ g => g) (fun _ _ => rfl)
  · intro e'
    cases e' with
    | wire ew hew t S hS =>
      rcases List.mem_cons.mp hew with rfl | hew1
      · -- Wire 1: `.sock 2 --B_fam.inv--> .sock 0` (`v.p1 --B_fam.inv--> u.p1`)!
        by_cases ht : PReal.one.lt t
        · -- High region (`t > 1`): walk `v.appInt.rev → em.rev → u.lamInt` in `G`!
          have hs_eq : B0.bwd t = PReal.one.add (W0.bwd t) := hHR r0 t (PReal.lt_implies_le ht)
          have h1 : ∃ p : TWalk G ⟨.node vid .p1, t, S, hS⟩ ⟨.node vid .p0, t, S, hS⟩, ∀ g, p.transport g = g := by
            let e0 : ExpEdge net r0 := .appInt v hv hvt false t S hS ht
            have hed : e0.dst = ⟨.node vid .p1, t, S, hS⟩ := ExpV.ext (by dsimp only [e0, ExpEdge.dst]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hvid]) rfl rfl
            have hes : e0.src = ⟨.node vid .p0, t, S, hS⟩ := ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [hvid]) rfl rfl
            obtain ⟨p, hp⟩ := exp_twalk_cast hed hes (TWalk.bwdStep (G := G) e0 (.nil _))
            exact ⟨p, fun g => by rw [hp g]; rfl⟩
          have h2 := exp_wire_bwd_walk (r0 := r0) hem hS
            (u := ⟨.node vid .p0, t, S, hS⟩) (v := ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩)
            (ExpV.ext hemd rfl rfl) (ExpV.ext hems rfl rfl)
          have h3 : ∃ p : TWalk G
              ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩
              ⟨.node uid .p1, B0.bwd t, pushTail B0.inv t S, pushTail_valid B0.inv _ _⟩,
              ∀ g, p.transport g = (hs_eq.symm ▸ germAddOne g : Germ r0 (B0.bwd t)) := by
            let e0 : ExpEdge net r0 := .lamInt u hu hut false (W0.bwd t) (pushTail W0.inv t S) (pushTail_valid W0.inv _ _)
            have htail_eq : pushAddOne (W0.bwd t) (pushTail W0.inv t S) = pushTail B0.inv t S := by
              have hhs : PReal.one.lt (B0.bwd t) := hs_eq.symm ▸ PReal.lt_add_right PReal.one _
              have hpb := pushTail_bridge_high (hHR r0) (s := B0.bwd t) (by rw [B0.fwd_bwd]; exact ht) hhs (pushTail B0.inv t S)
              rw [pushTail_fwd_bwd B0 hS] at hpb
              have hsub : PReal.sub (B0.bwd t) PReal.one hhs = W0.bwd t :=
                PReal.add_cancel_left (x := PReal.one) (by rw [preal_one_add_sub_one hhs, hs_eq])
              have h1' := congrArg (pushTail W0.inv t) hpb
              have htv_sub : TailValid (PReal.sub (B0.bwd t) PReal.one hhs) (pushSubOne (B0.bwd t) hhs (pushTail B0.inv t S)) :=
                pushSubOne_valid _ _ _
              have hWt : W0.fwd (PReal.sub (B0.bwd t) PReal.one hhs) = t := by rw [hsub, W0.fwd_bwd]
              have h1'' : pushTail W0.inv t S = pushSubOne (B0.bwd t) hhs (pushTail B0.inv t S) := by
                have hstep : pushTail W0.inv (W0.fwd (PReal.sub (B0.bwd t) PReal.one hhs))
                    (pushTail W0 (PReal.sub (B0.bwd t) PReal.one hhs) (pushSubOne (B0.bwd t) hhs (pushTail B0.inv t S))) =
                    pushSubOne (B0.bwd t) hhs (pushTail B0.inv t S) := pushTail_bwd_fwd W0 htv_sub
                rw [hWt] at hstep; exact h1'.trans hstep
              have h2' : pushAddOne (W0.bwd t) (pushTail W0.inv t S) =
                  pushAddOne (PReal.sub (B0.bwd t) PReal.one hhs) (pushSubOne (B0.bwd t) hhs (pushTail B0.inv t S)) := by
                rw [hsub, h1'']
              rw [pushAddOne_pushSubOne hhs (pushTail_valid B0.inv _ _)] at h2'
              exact h2'
            have hes : e0.src = ⟨.node uid .p0, W0.bwd t, pushTail W0.inv t S, pushTail_valid W0.inv _ _⟩ :=
              ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [huid]) rfl rfl
            have hdst : e0.dst = ⟨.node uid .p1, B0.bwd t, pushTail B0.inv t S, pushTail_valid B0.inv _ _⟩ :=
              ExpV.ext (by dsimp only [e0, ExpEdge.dst]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [huid]) hs_eq.symm htail_eq
            obtain ⟨p, hp⟩ := exp_twalk_cast hes hdst (TWalk.fwdStep (G := G) e0 (.nil _))
            exact ⟨p, fun g => by rw [hp g]; rfl⟩
          obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
          obtain ⟨p123, hp123⟩ := twalk_comp_ex ⟨p12, hp12⟩ h3
          refine ⟨liftG p123, fun g => ?_⟩
          rw [hliftG_tr p123 g, hp123 g]
          -- Show `germHomeo B_fam.inv g = hs_eq.symm ▸ germAddOne (germHomeo w.inv g)` via `germHomeo_bridge_high`!
          obtain ⟨hhs, heq_W, hgb⟩ := germHomeo_bridge_high hHR (r0 := r0) (s := B0.bwd t) (by rw [B0.fwd_bwd]; exact ht)
          have hsub : PReal.sub (B0.bwd t) PReal.one hhs = W0.bwd t :=
            PReal.add_cancel_left (x := PReal.one) (by rw [preal_one_add_sub_one hhs, hs_eq])
          have hgb1 := hgb (germHomeo B_fam.inv g)
          have hfb : germHomeo B_fam (germHomeo B_fam.inv g) = (B0.fwd_bwd t).symm ▸ g := by
            have h1 := congrArg (fun z : Germ r0 t => ((B0.fwd_bwd t).symm ▸ z : Germ r0 (B0.fwd (B0.bwd t)))) (germHomeo_fwd_bwd B_fam g)
            dsimp only at h1; rw [germ_cast_symm_cancel] at h1; exact h1
          rw [hfb] at hgb1
          have hinv_w := congrArg (germHomeo w.inv) hgb1
          rw [germHomeo_cast_arg, germHomeo_cast_arg] at hinv_w
          have hbw_w := germHomeo_bwd_fwd w (germSubOne hhs (germHomeo B_fam.inv g))
          have hsub_eq_g : germSubOne hhs (germHomeo B_fam.inv g) = (hsub.symm ▸ germHomeo w.inv g : Germ r0 (PReal.sub (B0.bwd t) PReal.one hhs)) := by
            have h1' := congrArg (fun z : Germ r0 (W0.bwd (B0.fwd (B0.bwd t))) => ((congrArg W0.bwd (B0.fwd_bwd t) ▸ z : Germ r0 (W0.bwd t)))) hinv_w
            dsimp only at h1'; rw [germ_cast_trans, germ_cast_trans] at h1'
            have h2' : ((congrArg W0.bwd heq_W).trans (congrArg W0.bwd (B0.fwd_bwd t)) ▸ germHomeo w.inv (germHomeo w (germSubOne hhs (germHomeo B_fam.inv g))) : Germ r0 (W0.bwd t)) =
                (hsub ▸ germSubOne hhs (germHomeo B_fam.inv g) : Germ r0 (W0.bwd t)) := by
              have htmp := congrArg (fun z : Germ r0 (PReal.sub (B0.bwd t) PReal.one hhs) => (hsub ▸ z : Germ r0 (W0.bwd t))) hbw_w
              dsimp only at htmp; rw [germ_cast_trans] at htmp; exact htmp
            rw [h2'] at h1'
            have h3' := congrArg (fun z : Germ r0 (W0.bwd t) => (hsub.symm ▸ z : Germ r0 (PReal.sub (B0.bwd t) PReal.one hhs))) h1'
            dsimp only [W0, HomeoFam.inv, Homeo0.inv] at h3' ⊢
            rw [germ_cast_symm_cancel] at h3'; exact h3'
          have hadd_g := congrArg germAddOne hsub_eq_g
          rw [germAddOne_cast_arg] at hadd_g
          have h4' := congrArg (fun z : Germ r0 (PReal.one.add (PReal.sub (B0.bwd t) PReal.one hhs)) => (preal_one_add_sub_one hhs ▸ z : Germ r0 (B0.bwd t))) hadd_g
          dsimp only at h4'; rw [germAddOne_subOne hhs, germ_cast_trans] at h4'; exact h4'
        · -- Low region (`t ≤ 1`): 1-step `BetaAddEdge.varLow` in `Gplus`!
          have ht_le : t.le PReal.one := PReal.not_lt_iff_le.mp ht
          exact ⟨TWalk.fwdStep (G := Gplus) (Sum.inr (BetaAddEdge.varLow t ht_le S hS)) (.nil _), fun _ => rfl⟩
      rcases List.mem_cons.mp hew1 with rfl | hbase
      · -- Wire 2: `.sock 1 --B_fam--> .sock 3` (`u.p2 --B_fam--> v.p2`)!
        by_cases hy : PReal.one.lt (B0.fwd t)
        · -- High region (`B0(t) > 1`): walk `u.lamInt.rev → em → v.appInt` in `G`!
          obtain ⟨hs_t, heq_W, hgb⟩ := germHomeo_bridge_high hHR (r0 := r0) hy
          have h1 := exp_lam_bwd_walk (r0 := r0) hu hut true hs_t S hS
          rw [huid] at h1
          have h2 : ∃ p : TWalk G
              ⟨.node uid .p0, PReal.sub t PReal.one hs_t, pushSubOne t hs_t S, pushSubOne_valid t hs_t S⟩
              ⟨.node vid .p0, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩,
              ∀ g, p.transport g = (heq_W ▸ germHomeo w g : Germ r0 (B0.fwd t)) := by
            have hdst : (⟨em.dst, W0.fwd (PReal.sub t PReal.one hs_t),
                pushTail W0 (PReal.sub t PReal.one hs_t) (pushSubOne t hs_t S), pushTail_valid _ _ _⟩ : ExpV) =
                ⟨.node vid .p0, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩ :=
              ExpV.ext hemd heq_W (pushTail_bridge_high (hHR r0) hy hs_t S).symm
            obtain ⟨p, hp⟩ := exp_wire_walk (r0 := r0) hem (pushSubOne_valid t hs_t S)
              (u := ⟨.node uid .p0, PReal.sub t PReal.one hs_t, pushSubOne t hs_t S, pushSubOne_valid t hs_t S⟩)
              (ExpV.ext hems rfl rfl) hdst
            exact ⟨p, fun g => hp g⟩
          have h3 : ∃ p : TWalk G
              ⟨.node vid .p0, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩
              ⟨.node vid .p2, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩,
              ∀ g, p.transport g = g := by
            let e0 : ExpEdge net r0 := .appInt v hv hvt true (B0.fwd t) (pushTail B0 t S) (pushTail_valid _ _ _) hy
            have hes : e0.src = ⟨.node vid .p0, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩ :=
              ExpV.ext (by dsimp only [e0, ExpEdge.src]; rw [hvid]) rfl rfl
            have hed : e0.dst = ⟨.node vid .p2, B0.fwd t, pushTail B0 t S, pushTail_valid _ _ _⟩ :=
              ExpV.ext (by dsimp only [e0, ExpEdge.dst]; simp only [↓reduceIte]; rw [hvid]) rfl rfl
            obtain ⟨p, hp⟩ := exp_twalk_cast hes hed (TWalk.fwdStep (G := G) e0 (.nil _))
            exact ⟨p, fun g => by rw [hp g]; rfl⟩
          obtain ⟨p12, hp12⟩ := twalk_comp_ex h1 h2
          obtain ⟨p123, hp123⟩ := twalk_comp_ex ⟨p12, hp12⟩ h3
          refine ⟨liftG p123, fun g => ?_⟩
          rw [hliftG_tr p123 g, hp123 g]; exact (hgb g).symm
        · -- Low region (`B0(t) ≤ 1`): split on `1 < t` vs `t ≤ 1`!
          have hy_le : (B0.fwd t).le PReal.one := PReal.not_lt_iff_le.mp hy
          by_cases ht : PReal.one.lt t
          · exact ⟨TWalk.fwdStep (G := Gplus) (Sum.inr (BetaAddEdge.bodyLow2 t ht hy_le S hS)) (.nil _), fun _ => rfl⟩
          · exact ⟨TWalk.fwdStep (G := Gplus) (Sum.inr (BetaAddEdge.bodyLow1 t (PReal.not_lt_iff_le.mp ht) S hS)) (.nil _), fun _ => rfl⟩
      · obtain ⟨p, hp⟩ := base_wire_walk_of_old hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g)
          (fun _ _ => rfl) (fun _ _ _ => rfl) hbase t S hS
        exact ⟨liftG p, fun g => by rw [hliftG_tr p g]; exact hp g⟩
    | lamInt nd hnd htag slot t S hS =>
      obtain ⟨p, hp⟩ := (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).1 hnd htag slot t S hS
      exact ⟨liftG p, fun g => by rw [hliftG_tr p g]; exact hp g⟩
    | appInt nd hnd htag slot t S hS hgt =>
      obtain ⟨p, hp⟩ := (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).2.1 hnd htag slot t S hS hgt
      exact ⟨liftG p, fun g => by rw [hliftG_tr p g]; exact hp g⟩
    | fanPass nd hnd hfan slot t S hS hgt =>
      obtain ⟨p, hp⟩ := (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).2.2.1 hnd hfan slot t S hS hgt
      exact ⟨liftG p, fun g => by rw [hliftG_tr p g]; exact hp g⟩
    | fanPush nd hnd hfan slot t S hS hle =>
      obtain ⟨p, hp⟩ := (base_node_edge_of_old (net' := net') hs hu hv huid hvid hne hup0 hvp0 hem hems hemd f (fun _ g => g) (fun _ _ => rfl) (fun _ _ _ => rfl) hnd).2.2.2 hnd hfan slot t S hS hle
      exact ⟨liftG p, fun g => by rw [hliftG_tr p g]; exact hp g⟩
  · -- Free ends: every baseNode free end is unconsumed (since `nd.id ≠ uid` and `nd.id ≠ vid`)!
    intro x ⟨ht1, nd, hnd, hep⟩
    obtain ⟨hnd_m, hnu, hnv, _⟩ := hbn nd hnd
    have hfx : f x = x := ExpV.ext (by dsimp only [f, unDetach4V]; rcases hep with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)) rfl rfl
    rw [hfx]
    refine ⟨⟨ht1, nd, hnd_m, hep⟩, ?_⟩
    rintro (h1 | h1 | h1) <;>
    rcases hep with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h] at h1; injection h1 with hi; first | exact hnu hi | exact hnv hi)
  · intro x y ⟨_, _, _, hepx⟩ ⟨_, _, _, hepy⟩ hfeq
    have hfx : f x = x := ExpV.ext (by dsimp only [f, unDetach4V]; rcases hepx with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)) rfl rfl
    have hfy : f y = y := ExpV.ext (by dsimp only [f, unDetach4V]; rcases hepy with ⟨_, h | h⟩ | ⟨_, h⟩ <;> (rw [h]; rfl)) rfl rfl
    rwa [hfx, hfy] at hfeq
  · intro x m' hm'
    have hex : expHasMark net' r0 x := by unfold expandedGraph expMark at hm'; dsimp only at hm'; split at hm'; assumption; cases hm'
    have ⟨nd, hnd, hfan, hep, ht, hS⟩ := hex
    have hfx : f x = x := ExpV.ext (by dsimp only [f, unDetach4V]; rw [hep]; rfl) rfl rfl
    unfold expandedGraph expMark at hm'; dsimp only at hm'; rw [dif_pos hex] at hm'
    have hspec := Classical.choose_spec hex
    have hch_eq : Classical.choose hex = nd :=
      hs.wf.nodup _ (hbn _ hspec.1).1 nd (hbn nd hnd).1 (by have := hspec.2.2.1.symm.trans hep; injection this)
    injection hm' with hm'_eq
    refine ⟨m', ?_, rfl⟩
    change expMark net r0 (f x) = some m'
    have hm_eq := expMark_eq_some_of_node hs.wf (hbn nd hnd).1 hfan hep ht hS
    have hc := expMark_congr hfx hm_eq
    rw [hc, ← hm'_eq]; congr 1
    have hmk : ∀ (n1 n2 : FamNode) (h12 : n1 = n2) (h1 : n1.fanPt.fn r0 = x.t) (h2 : n2.fanPt.fn r0 = x.t),
        Germ.mk n1.fanPt.fn (n1.fanPt.cont r0) h1 = Germ.mk n2.fanPt.fn (n2.fanPt.cont r0) h2 := by
      intro n1 n2 h12; subst h12; intro _ _; rfl
    exact hmk nd _ hch_eq.symm ht.symm hspec.2.2.2.1.symm

/-- **Pillar 1 Complete Step-Preservation Theorem (`[机证]`)**:
    ONE full concrete `OpNet` reduction step (`stepFamNet` = 9-rule Stage 1 + 4-socket Stage 2)
    preserves BOTH `FamNetStruct` AND `GermInvariant (expandedGraph net r0)` for EVERY `r0 : UnitR`! -/
theorem theorem_stepFamStage1_germInvariant {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign)
    (hBeta_HR : ∀ u v em, findFamNode net.nodes uid = some u → findFamNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      ∀ (r : UnitR) (y : PReal), PReal.one.le y → (B_fam.atR r).bwd y = PReal.one.add ((em.weight.atR r).bwd y))
    (hPN_ord : ∀ u v em, findFamNode net.nodes uid = some u → findFamNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      ord = cmpPReal ((em.weight.atR r0).fwd (u.fanPt.fn r0)) (v.fanPt.fn r0)) :
    GermInvariant (expandedGraph (stepFamStage1 net uid vid B_fam ord) r0) := by
  unfold stepFamStage1
  cases hfu : findFamNode net.nodes uid with
  | none => exact hI
  | some u =>
    cases hfv : findFamNode net.nodes vid with
    | none => exact hI
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hI
      | some em =>
        obtain ⟨hu, hup⟩ := list_find?_mem_pred hfu
        obtain ⟨hv, hvp⟩ := list_find?_mem_pred hfv
        obtain ⟨hem, hemp⟩ := list_find?_mem_pred hfm
        have huid : u.id = uid := beq_iff_eq.mp hup
        have hvid : v.id = vid := beq_iff_eq.mp hvp
        simp only [Bool.and_eq_true, beq_iff_eq] at hemp
        have huc := hs.wf.core u hu; have hvc := hs.wf.core v hv
        dsimp only
        cases hut : u.tag with
        | negTag _ => exact hI
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hI
          | negTag nt =>
            have hne : uid ≠ vid := fun h => by
              have := hs.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm))
              rw [this, hvt] at hut; cases hut
            rw [hut] at huc; rw [hvt] at hvc
            cases pt <;> (try cases huc) <;> cases nt <;> (try cases hvc) <;> dsimp only
            · -- `lam_app` (`beta`)
              exact stepStage1_beta_preserves hs r0 hI hu hv huid hvid hne hut hvt hem hemp.1 hemp.2
                (hBeta_HR u v em hfu hfv hfm hut hvt)
            · -- `lam_eraNeg`
              let e1 := net.nextId; let e2 := net.nextId + 1
              exact stepStage1_era_preserves hs r0 hI hu hv huid hvid hne (by rw [hut]; trivial) (by rw [hvt]; trivial) hem hemp.1 hemp.2
                [⟨e1, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩, ⟨e2, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩]
                [⟨.node e1 .p0, .sock 0, HomeoFam.idFam⟩, ⟨.sock 1, .node e2 .p0, HomeoFam.idFam⟩] (net.nextId + 2)
                (by intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl; exact ⟨Or.inl rfl, Nat.le_refl _⟩; exact ⟨Or.inr rfl, by dsimp only; omega⟩)
                (fun ep => if ep = .node e1 .p0 then .node uid .p1 else if ep = .node e2 .p0 then .node uid .p2 else unDetach4 uid vid ep)
                (by intro ep hok; dsimp only; rw [if_neg (fun h => by have := hok _ _ h; omega), if_neg (fun h => by have := hok _ _ h; omega)])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact ⟨rfl, by simp [unDetach4]⟩
                    · exact ⟨rfl, by simp [unDetach4, e1, e2]⟩)
            · -- `lam_dupNeg` (`LN`)
              exact stepStage1_ln_preserves hs r0 hI hu hv huid hvid hne hut hvt hem hemp.1 hemp.2
            · -- `eraPos_app`
              let e1 := net.nextId; let e2 := net.nextId + 1
              exact stepStage1_era_preserves hs r0 hI hu hv huid hvid hne (by rw [hut]; trivial) (by rw [hvt]; trivial) hem hemp.1 hemp.2
                [⟨e1, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩, ⟨e2, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩]
                [⟨.sock 2, .node e1 .p0, HomeoFam.idFam⟩, ⟨.node e2 .p0, .sock 3, HomeoFam.idFam⟩] (net.nextId + 2)
                (by intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl; exact ⟨Or.inr rfl, Nat.le_refl _⟩; exact ⟨Or.inl rfl, by dsimp only; omega⟩)
                (fun ep => if ep = .node e1 .p0 then .node vid .p1 else if ep = .node e2 .p0 then .node vid .p2 else unDetach4 uid vid ep)
                (by intro ep hok; dsimp only; rw [if_neg (fun h => by have := hok _ _ h; omega), if_neg (fun h => by have := hok _ _ h; omega)])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact ⟨rfl, by simp [unDetach4]⟩
                    · exact ⟨rfl, by simp [unDetach4, e1, e2]⟩)
            · -- `eraPos_eraNeg`
              exact stepStage1_era_preserves hs r0 hI hu hv huid hvid hne (by rw [hut]; trivial) (by rw [hvt]; trivial) hem hemp.1 hemp.2
                [] [] net.nextId (fun _ h => nomatch h) (unDetach4 uid vid) (fun _ _ => rfl) (fun _ h => nomatch h)
            · -- `eraPos_dupNeg`
              let e1 := net.nextId; let e2 := net.nextId + 1
              exact stepStage1_era_preserves hs r0 hI hu hv huid hvid hne (by rw [hut]; trivial) (by rw [hvt]; trivial) hem hemp.1 hemp.2
                [⟨e1, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩, ⟨e2, .posTag .eraPos, 0, CurvePt.const PReal.one, []⟩]
                [⟨.node e1 .p0, .sock 2, HomeoFam.idFam⟩, ⟨.node e2 .p0, .sock 3, HomeoFam.idFam⟩] (net.nextId + 2)
                (by intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl; exact ⟨Or.inl rfl, Nat.le_refl _⟩; exact ⟨Or.inl rfl, by dsimp only; omega⟩)
                (fun ep => if ep = .node e1 .p0 then .node vid .p1 else if ep = .node e2 .p0 then .node vid .p2 else unDetach4 uid vid ep)
                (by intro ep hok; dsimp only; rw [if_neg (fun h => by have := hok _ _ h; omega), if_neg (fun h => by have := hok _ _ h; omega)])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact ⟨rfl, by simp [unDetach4]⟩
                    · exact ⟨rfl, by simp [unDetach4, e1, e2]⟩)
            · -- `dupPos_app` (`PA`)
              exact stepStage1_pa_preserves hs r0 hI hu hv huid hvid hne hut hvt hem hemp.1 hemp.2
            · -- `dupPos_eraNeg`
              let e1 := net.nextId; let e2 := net.nextId + 1
              exact stepStage1_era_preserves hs r0 hI hu hv huid hvid hne (by rw [hut]; trivial) (by rw [hvt]; trivial) hem hemp.1 hemp.2
                [⟨e1, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩, ⟨e2, .negTag .eraNeg, 0, CurvePt.const PReal.one, []⟩]
                [⟨.sock 0, .node e1 .p0, HomeoFam.idFam⟩, ⟨.sock 1, .node e2 .p0, HomeoFam.idFam⟩] (net.nextId + 2)
                (by intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl; exact ⟨Or.inr rfl, Nat.le_refl _⟩; exact ⟨Or.inr rfl, by dsimp only; omega⟩)
                (fun ep => if ep = .node e1 .p0 then .node uid .p1 else if ep = .node e2 .p0 then .node uid .p2 else unDetach4 uid vid ep)
                (by intro ep hok; dsimp only; rw [if_neg (fun h => by have := hok _ _ h; omega), if_neg (fun h => by have := hok _ _ h; omega)])
                (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact ⟨rfl, by simp [unDetach4]⟩
                    · exact ⟨rfl, by simp [unDetach4, e1, e2]⟩)
            · -- `dupPos_dupNeg` (`ANN` vs `COMM`)
              have hord := hPN_ord u v em hfu hfv hfm hut hvt
              cases ord with
              | eq =>
                have heq_pt : (em.weight.atR r0).fwd (u.fanPt.fn r0) = v.fanPt.fn r0 := by
                  unfold cmpPReal at hord
                  rcases PReal.lt_trich ((em.weight.atR r0).fwd (u.fanPt.fn r0)) (v.fanPt.fn r0) with h1 | h2 | h3
                  · rw [if_pos h1] at hord; cases hord
                  · exact h2
                  · rw [if_neg (fun h => PReal.lt_irrefl _ (PReal.lt_trans h h3)), if_pos h3] at hord; cases hord
                exact stepStage1_ann_preserves hs r0 hI hu hv huid hvid hne hut hvt hem hemp.1 hemp.2 heq_pt
              | lt =>
                have hne_pt : (em.weight.atR r0).fwd (u.fanPt.fn r0) ≠ v.fanPt.fn r0 := by
                  intro heq; unfold cmpPReal at hord
                  rw [heq, if_neg (PReal.lt_irrefl _), if_neg (PReal.lt_irrefl _)] at hord; cases hord
                exact stepStage1_comm_preserves hs r0 hI hu hv huid hvid hne hut hvt hem hemp.1 hemp.2 hne_pt _ _
              | gt =>
                have hne_pt : (em.weight.atR r0).fwd (u.fanPt.fn r0) ≠ v.fanPt.fn r0 := by
                  intro heq; unfold cmpPReal at hord
                  rw [heq, if_neg (PReal.lt_irrefl _), if_neg (PReal.lt_irrefl _)] at hord; cases hord
                exact stepStage1_comm_preserves hs r0 hI hu hv huid hvid hne hut hvt hem hemp.1 hemp.2 hne_pt _ _

theorem theorem_stepFamNet_germInvariant {net : FamNet} (hs : FamNetStruct net) (r0 : UnitR)
    (hI : GermInvariant (expandedGraph net r0))
    (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign)
    (hBeta_HR : ∀ u v em, findFamNode net.nodes uid = some u → findFamNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      ∀ (r : UnitR) (y : PReal), PReal.one.le y → (B_fam.atR r).bwd y = PReal.one.add ((em.weight.atR r).bwd y))
    (hPN_ord : ∀ u v em, findFamNode net.nodes uid = some u → findFamNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      ord = cmpPReal ((em.weight.atR r0).fwd (u.fanPt.fn r0)) (v.fanPt.fn r0)) :
    GermInvariant (expandedGraph (stepFamNet net uid vid B_fam ord) r0) :=
  contractFamSockets4_preserves_germInvariant _ r0
    (theorem_stepFamStage1_germInvariant hs r0 hI uid vid B_fam ord hBeta_HR hPN_ord)


/-! ============================================================================
    SECTION 5D: Lockstep Homotopy (`EndpointSync` / `runAlgSched_lockstep`) &
                Unconditional Raw-AST `Germs` + `OnlineRankReuse` Soundness on `OpNet`
    ============================================================================ -/

/-- Self-contained pairwise list synchronization relation (zero external imports). -/
inductive SyncList {α β : Type} (P : α → β → Prop) : List α → List β → Prop where
  | nil : SyncList P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : P a b → SyncList P as bs → SyncList P (a :: as) (b :: bs)

private theorem SyncList.map_eq {α β γ : Type} {P : α → β → Prop} {f : α → γ} {g : β → γ}
    {as : List α} {bs : List β} (h : SyncList P as bs) (hfg : ∀ a b, P a b → f a = g b) :
    as.map f = bs.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hfg _ _ hab, ih]

private theorem SyncList.map_rel {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {as : List α} {bs : List β}
    (h : SyncList P as bs) (hfg : ∀ a b, P a b → Q (f a) (g b)) :
    SyncList Q (as.map f) (bs.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

private theorem SyncList.map_right {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop}
    {g : β → γ} {as : List α} {bs : List β}
    (h : SyncList P as bs) (hg : ∀ a b, P a b → Q a (g b)) :
    SyncList Q as (bs.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hg _ _ hab) ih

private theorem SyncList.filter_rel {α β : Type} {P : α → β → Prop}
    {p : α → Bool} {q : β → Bool} {as : List α} {bs : List β}
    (h : SyncList P as bs) (hpq : ∀ a b, P a b → p a = q b) :
    SyncList P (as.filter p) (bs.filter q) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    simp only [List.filter_cons, hpq _ _ hab]
    split
    · exact .cons hab ih
    · exact ih

private theorem SyncList.find?_rel {α β : Type} {P : α → β → Prop}
    {p : α → Bool} {q : β → Bool} {as : List α} {bs : List β}
    (h : SyncList P as bs) (hpq : ∀ a b, P a b → p a = q b) :
    (as.find? p = none ∧ bs.find? q = none) ∨
    ∃ a b, as.find? p = some a ∧ bs.find? q = some b ∧ P a b := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hab _ ih =>
    simp only [List.find?_cons, hpq _ _ hab]
    cases q _
    · exact ih
    · exact Or.inr ⟨_, _, rfl, rfl, hab⟩

private def NodeSync {A : NetAlg} (R : RealizableHighRayAlg A) (r : UnitR)
    (na : AlgNode A) (nf : FamNode) : Prop :=
  na.id = nf.id ∧ na.tag = nf.tag ∧ na.fanId = nf.fanId ∧ na.reflKey = nf.reflKey ∧
  R.validP na.fanPt ∧ R.realP na.fanPt = nf.fanPt.fn r

private def WireSync {A : NetAlg} (R : RealizableHighRayAlg A) (r : UnitR)
    (ea : AlgWire A) (ef : FamWire) : Prop :=
  ea.src = ef.src ∧ ea.dst = ef.dst ∧
  R.validW ea.weight ∧ R.realW ea.weight = ef.weight.atR r

/-- Exact endpoint synchronization between a concrete `AlgNet A` and a homotopy `FamNet` at `r : UnitR`. -/
structure EndpointSync {A : NetAlg} (R : RealizableHighRayAlg A)
    (netA : AlgNet A) (netF : FamNet) (r : UnitR) : Prop where
  hNextId    : netA.nextId = netF.nextId
  hNextFanId : netA.nextFanId = netF.nextFanId
  hClock     : netA.eventClock = netF.eventClock
  hNodes     : SyncList (NodeSync R r) netA.nodes netF.nodes
  hWires     : SyncList (WireSync R r) netA.wires netF.wires

theorem endpointSync_topo {A : NetAlg} {R : RealizableHighRayAlg A}
    {netA : AlgNet A} {netF : FamNet} {r : UnitR}
    (hs : EndpointSync R netA netF r) :
    netA.topo = netF.topo := by
  unfold AlgNet.topo FamNet.topo
  have hn := hs.hNodes.map_eq (f := fun nd => (⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩ : TopoNode))
    (g := fun nd => (⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩ : TopoNode))
    (fun a b ⟨h1, h2, h3, h4, _, _⟩ => by dsimp only; rw [h1, h2, h3, h4])
  have hw := hs.hWires.map_eq (f := fun w => (⟨w.src, w.dst⟩ : TopoWire))
    (g := fun w => (⟨w.src, w.dst⟩ : TopoWire))
    (fun a b ⟨h1, h2, _, _⟩ => by dsimp only; rw [h1, h2])
  rw [hn, hw, hs.hNextId, hs.hNextFanId, hs.hClock]

theorem algActivePairs_eq_of_topo {A0 A1 : NetAlg} {net0 : AlgNet A0} {net1 : AlgNet A1}
    (ht : net0.topo = net1.topo) :
    algActivePairs net0 = algActivePairs net1 := by
  have hfind : ∀ (nid : Nat),
      (findAlgNode net0.nodes nid).map (fun nd => nd.tag) =
      (findAlgNode net1.nodes nid).map (fun nd => nd.tag) := by
    intro nid
    have hns : net0.nodes.map (fun nd => (⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩ : TopoNode)) =
        net1.nodes.map (fun nd => (⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩ : TopoNode)) :=
      congrArg TopoNet.nodes ht
    have haux : ∀ (A : NetAlg) (ns : List (AlgNode A)),
        (findAlgNode ns nid).map (fun nd => nd.tag) =
        ((ns.map fun nd => (⟨nd.id, nd.tag, nd.fanId, nd.reflKey⟩ : TopoNode)).find?
          (fun tn => tn.id == nid)).map (fun tn => tn.tag) := by
      intro A ns
      induction ns with
      | nil => rfl
      | cons nd tl ih =>
        simp only [findAlgNode, List.map_cons, List.find?_cons]
        cases nd.id == nid
        · exact ih
        · rfl
    rw [haux A0 net0.nodes, haux A1 net1.nodes, hns]
  have hws : net0.wires.map (fun w => (⟨w.src, w.dst⟩ : TopoWire)) =
      net1.wires.map (fun w => (⟨w.src, w.dst⟩ : TopoWire)) :=
    congrArg TopoNet.wires ht
  have hstep : ∀ {A : NetAlg} (net : AlgNet A),
      algActivePairs net =
      ((net.wires.map fun w => (⟨w.src, w.dst⟩ : TopoWire)).filterMap fun tw =>
        match tw.src, tw.dst with
        | .node uid .p0, .node vid .p0 =>
          match ((findAlgNode net.nodes uid).map (fun nd => nd.tag) : Option NodeTag),
                ((findAlgNode net.nodes vid).map (fun nd => nd.tag) : Option NodeTag) with
          | some (.posTag pt), some (.negTag nt) => some (⟨uid, vid, ruleOfPair pt nt⟩ : AlgActivePair)
          | _, _ => none
        | _, _ => none) := by
    intro A net
    unfold algActivePairs
    generalize net.wires = ws
    induction ws with
    | nil => rfl
    | cons w tl ih =>
      simp only [List.map_cons, List.filterMap_cons, ih]
      cases w.src with
      | root => rfl
      | sock _ => rfl
      | node uid slu =>
        cases slu with
        | p1 => rfl
        | p2 => rfl
        | p0 =>
          cases w.dst with
          | root => rfl
          | sock _ => rfl
          | node vid slv =>
            cases slv with
            | p1 => rfl
            | p2 => rfl
            | p0 =>
              dsimp only
              cases h1 : findAlgNode net.nodes uid with
              | none => simp
              | some u =>
                cases h2 : findAlgNode net.nodes vid with
                | none => simp
                | some v =>
                  simp only [Option.map]
                  cases u.tag with
                  | negTag _ => rfl
                  | posTag pt =>
                    cases v.tag with
                    | posTag _ => rfl
                    | negTag nt => rfl
  rw [hstep net0, hstep net1, hws]
  have hfn : (fun tw : TopoWire =>
      match tw.src, tw.dst with
      | .node uid .p0, .node vid .p0 =>
        match ((findAlgNode net0.nodes uid).map (fun nd : AlgNode A0 => nd.tag) : Option NodeTag),
              ((findAlgNode net0.nodes vid).map (fun nd : AlgNode A0 => nd.tag) : Option NodeTag) with
        | some (.posTag pt), some (.negTag nt) => some (⟨uid, vid, ruleOfPair pt nt⟩ : AlgActivePair)
        | _, _ => none
      | _, _ => none) =
    (fun tw : TopoWire =>
      match tw.src, tw.dst with
      | .node uid .p0, .node vid .p0 =>
        match ((findAlgNode net1.nodes uid).map (fun nd : AlgNode A1 => nd.tag) : Option NodeTag),
              ((findAlgNode net1.nodes vid).map (fun nd : AlgNode A1 => nd.tag) : Option NodeTag) with
        | some (.posTag pt), some (.negTag nt) => some (⟨uid, vid, ruleOfPair pt nt⟩ : AlgActivePair)
        | _, _ => none
      | _, _ => none) := by
    funext tw; cases tw.src with
    | root => rfl
    | sock _ => rfl
    | node uid slu =>
      cases slu with
      | p1 => rfl
      | p2 => rfl
      | p0 =>
        cases tw.dst with
        | root => rfl
        | sock _ => rfl
        | node vid slv =>
          cases slv with
          | p1 => rfl
          | p2 => rfl
          | p0 => dsimp only; rw [hfind uid, hfind vid]
  rw [hfn]

-- Compiler base-case synchronization (`translateAlg` ↔ `translateFam`)

private structure CompileSync {A : NetAlg} (R : RealizableHighRayAlg A)
    (X_fam : HomeoFam) (r : UnitR)
    (stA : AlgCompileState A) (stF : AlgCompileState (famShiftAlg X_fam)) : Prop where
  hNextId    : stA.nextId = stF.nextId
  hNextFanId : stA.nextFanId = stF.nextFanId
  hNodes     : SyncList (fun na nf =>
    na.id = nf.id ∧ na.tag = nf.tag ∧ na.fanId = nf.fanId ∧ na.reflKey = nf.reflKey ∧
    R.validP na.fanPt ∧ R.realP na.fanPt = nf.fanPt.fn r) stA.nodes stF.nodes
  hWires     : SyncList (fun ea ef =>
    ea.src = ef.src ∧ ea.dst = ef.dst ∧
    R.validW ea.weight ∧ R.realW ea.weight = ef.weight.atR r) stA.wires stF.wires

private def PlugSync {A : NetAlg} (R : RealizableHighRayAlg A)
    {X_fam : HomeoFam} (r : UnitR) :
    AlgPlug A → AlgPlug (famShiftAlg X_fam) → Prop
  | .port epA wA, .port epF wF => epA = epF ∧ R.validW wA ∧ R.realW wA = wF.atR r
  | .var kA, .var kF => kA = kF
  | _, _ => False

private theorem compileSync_addNode {A : NetAlg} {R : RealizableHighRayAlg A}
    {X_fam : HomeoFam} {r : UnitR}
    {stA : AlgCompileState A} {stF : AlgCompileState (famShiftAlg X_fam)}
    (hs : CompileSync R X_fam r stA stF) (tag : NodeTag) (fanId : Nat) (reflKey : List Nat) :
    CompileSync R X_fam r (stA.addNode tag fanId reflKey).1 (stF.addNode tag fanId reflKey).1 ∧
    (stA.addNode tag fanId reflKey).2 = (stF.addNode tag fanId reflKey).2 := by
  refine ⟨⟨?_, ?_, ?_, hs.hWires⟩, hs.hNextId⟩
  · dsimp only [AlgCompileState.addNode]; rw [hs.hNextId]
  · dsimp only [AlgCompileState.addNode]; rw [hs.hNextFanId]
  · dsimp only [AlgCompileState.addNode]
    exact .cons ⟨hs.hNextId, rfl, rfl, rfl, R.hInitP_v, R.hInitP⟩ hs.hNodes

private theorem compileSync_addWire {A : NetAlg} {R : RealizableHighRayAlg A}
    {X_fam : HomeoFam} {r : UnitR}
    {stA : AlgCompileState A} {stF : AlgCompileState (famShiftAlg X_fam)}
    (hs : CompileSync R X_fam r stA stF) (src dst : PortEndpoint)
    {wA : A.W} {wF : HomeoFam} (hv : R.validW wA) (hr : R.realW wA = wF.atR r) :
    CompileSync R X_fam r (stA.addWire src dst wA) (stF.addWire src dst wF) :=
  ⟨hs.hNextId, hs.hNextFanId, hs.hNodes, .cons ⟨rfl, rfl, hv, hr⟩ hs.hWires⟩

private theorem wireVarUsesAlg_sync {A : NetAlg} {R : RealizableHighRayAlg A}
    {X_fam : HomeoFam} {r : UnitR} (hXr : X_fam.atR r = R.baseX)
    (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) :
    ∀ {stA : AlgCompileState A} {stF : AlgCompileState (famShiftAlg X_fam)},
      CompileSync R X_fam r stA stF →
      CompileSync R X_fam r (wireVarUsesAlg srcEp uses stA) (wireVarUsesAlg srcEp uses stF) := by
  induction uses generalizing srcEp with
  | nil =>
    intro stA stF hs
    unfold wireVarUsesAlg
    obtain ⟨hs1, hid⟩ := compileSync_addNode hs (.negTag .eraNeg) 0 []
    rcases hA : stA.addNode (.negTag .eraNeg) 0 [] with ⟨st1A, idA⟩
    rcases hF : stF.addNode (.negTag .eraNeg) 0 [] with ⟨st1F, idF⟩
    rw [hA, hF] at hs1 hid; dsimp only at hs1 hid; rw [hid]
    exact compileSync_addWire hs1 srcEp (.node idF .p0) R.hIdW_v R.hIdW
  | cons u rest ih =>
    intro stA stF hs
    rcases u with ⟨ep1, k1⟩
    cases rest with
    | nil =>
      unfold wireVarUsesAlg
      have hsh : R.realW (A.shiftW k1) = (iterCompFam X_fam.inv k1).atR r := by
        rw [R.hShift k1, iterCompFam_atR]
        have hinv : X_fam.inv.atR r = R.baseX.inv := by rw [← hXr]; rfl
        rw [hinv]
      exact compileSync_addWire hs srcEp ep1 (R.hShift_v k1) hsh
    | cons u2 rest2 =>
      unfold wireVarUsesAlg; dsimp only
      have hfid : stA.nextFanId = stF.nextFanId := hs.hNextFanId
      rw [hfid]
      obtain ⟨hs1, hid⟩ := compileSync_addNode hs (.negTag .dupNeg) stF.nextFanId [stF.nextFanId]
      rcases hA : stA.addNode (.negTag .dupNeg) stF.nextFanId [stF.nextFanId] with ⟨st1A, idA⟩
      rcases hF : stF.addNode (.negTag .dupNeg) stF.nextFanId [stF.nextFanId] with ⟨st1F, idF⟩
      rw [hA, hF] at hs1 hid; dsimp only at hs1 hid ⊢; rw [hid]
      have hs2 := compileSync_addWire (wF := HomeoFam.idFam) hs1 srcEp (.node idF .p0) R.hIdW_v R.hIdW
      have hsh : R.realW (A.shiftW k1) = (iterCompFam X_fam.inv k1).atR r := by
        rw [R.hShift k1, iterCompFam_atR]
        have hinv : X_fam.inv.atR r = R.baseX.inv := by rw [← hXr]; rfl
        rw [hinv]
      have hs3 := compileSync_addWire hs2 (.node idF .p1) ep1 (R.hShift_v k1) hsh
      exact ih (.node idF .p2) hs3

private theorem compileAlgRec_sync {A : NetAlg} {R : RealizableHighRayAlg A}
    {X_fam : HomeoFam} {r : UnitR} (hXr : X_fam.atR r = R.baseX) (t : UTLC) :
    ∀ {stA : AlgCompileState A} {stF : AlgCompileState (famShiftAlg X_fam)},
      CompileSync R X_fam r stA stF →
      let rA := compileAlgRec t stA
      let rF := compileAlgRec t stF
      PlugSync R r rA.1 rF.1 ∧ rA.2.1 = rF.2.1 ∧ CompileSync R X_fam r rA.2.2 rF.2.2 := by
  induction t with
  | var k =>
    intro stA stF hs
    exact ⟨rfl, rfl, hs⟩
  | lam body ih =>
    intro stA stF hs
    unfold compileAlgRec; dsimp only
    obtain ⟨hs1, hlid⟩ := compileSync_addNode hs (.posTag .lam) 0 []
    rcases hnA : stA.addNode (.posTag .lam) 0 [] with ⟨st1A, lidA⟩
    rcases hnF : stF.addNode (.posTag .lam) 0 [] with ⟨st1F, lidF⟩
    rw [hnA, hnF] at hs1 hlid; dsimp only at hs1 hlid ⊢
    obtain ⟨hpB, henvB, hs2⟩ := ih hs1
    rcases hbA : compileAlgRec body st1A with ⟨plA, envA, st2A⟩
    rcases hbF : compileAlgRec body st1F with ⟨plF, envF, st2F⟩
    rw [hbA, hbF] at hpB henvB hs2; dsimp only at hpB henvB hs2 ⊢
    subst hlid; subst henvB
    cases plA with
    | port epA wA =>
      cases plF with
      | port epF wF =>
        obtain ⟨hep, hv, hr⟩ := hpB; subst hep
        exact ⟨⟨rfl, R.hIdW_v, R.hIdW⟩, rfl, wireVarUsesAlg_sync hXr _ _ (compileSync_addWire hs2 epA (.node lidA .p2) hv hr)⟩
      | var _ => exact False.elim hpB
    | var kA =>
      cases plF with
      | port _ _ => exact False.elim hpB
      | var kF =>
        dsimp only [PlugSync] at hpB; subst hpB
        exact ⟨⟨rfl, R.hIdW_v, R.hIdW⟩, rfl, wireVarUsesAlg_sync hXr _ _ hs2⟩
  | app fn arg ihFn ihArg =>
    intro stA stF hs
    unfold compileAlgRec; dsimp only
    obtain ⟨hs1, haid⟩ := compileSync_addNode hs (.negTag .app) 0 []
    rcases hnA : stA.addNode (.negTag .app) 0 [] with ⟨st1A, aidA⟩
    rcases hnF : stF.addNode (.negTag .app) 0 [] with ⟨st1F, aidF⟩
    rw [hnA, hnF] at hs1 haid; dsimp only at hs1 haid ⊢
    obtain ⟨hpFn, henvFn, hs2⟩ := ihFn hs1
    rcases hfA : compileAlgRec fn st1A with ⟨plFnA, envFnA, st2A⟩
    rcases hfF : compileAlgRec fn st1F with ⟨plFnF, envFnF, st2F⟩
    rw [hfA, hfF] at hpFn henvFn hs2; dsimp only at hpFn henvFn hs2 ⊢
    obtain ⟨hpArg, henvArg, hs3⟩ := ihArg hs2
    rcases haA : compileAlgRec arg st2A with ⟨plArgA, envArgA, st3A⟩
    rcases haF : compileAlgRec arg st2F with ⟨plArgF, envArgF, st3F⟩
    rw [haA, haF] at hpArg henvArg hs3; dsimp only at hpArg henvArg hs3 ⊢
    subst haid; subst henvFn; subst henvArg
    cases plFnA with
    | port ep1A w1A =>
      cases plFnF with
      | port ep1F w1F =>
        obtain ⟨hep1, hv1, hr1⟩ := hpFn; subst hep1
        have hs4 := compileSync_addWire hs3 ep1A (.node aidA .p0) hv1 hr1
        cases plArgA with
        | port ep2A w2A =>
          cases plArgF with
          | port ep2F w2F =>
            obtain ⟨hep2, hv2, hr2⟩ := hpArg; subst hep2
            exact ⟨⟨rfl, R.hIdW_v, R.hIdW⟩, rfl, compileSync_addWire hs4 ep2A (.node aidA .p1) hv2 hr2⟩
          | var _ => exact False.elim hpArg
        | var k2A =>
          cases plArgF with
          | port _ _ => exact False.elim hpArg
          | var k2F =>
            dsimp only [PlugSync] at hpArg; subst hpArg
            exact ⟨⟨rfl, R.hIdW_v, R.hIdW⟩, rfl, hs4⟩
      | var _ => exact False.elim hpFn
    | var k1A =>
      cases plFnF with
      | port _ _ => exact False.elim hpFn
      | var k1F =>
        dsimp only [PlugSync] at hpFn; subst hpFn
        cases plArgA with
        | port ep2A w2A =>
          cases plArgF with
          | port ep2F w2F =>
            obtain ⟨hep2, hv2, hr2⟩ := hpArg; subst hep2
            exact ⟨⟨rfl, R.hIdW_v, R.hIdW⟩, rfl, compileSync_addWire hs3 ep2A (.node aidA .p1) hv2 hr2⟩
          | var _ => exact False.elim hpArg
        | var k2A =>
          cases plArgF with
          | port _ _ => exact False.elim hpArg
          | var k2F =>
            dsimp only [PlugSync] at hpArg; subst hpArg
            exact ⟨⟨rfl, R.hIdW_v, R.hIdW⟩, rfl, hs3⟩

theorem translateAlg_endpointSync {A : NetAlg} (R : RealizableHighRayAlg A)
    {X_fam : HomeoFam} {r : UnitR} (hXr : X_fam.atR r = R.baseX) (ct : ClosedTerm) :
    EndpointSync R (translateAlg A ct) (translateFam X_fam ct) r := by
  have hs0 : CompileSync R X_fam r (⟨[], [], 0, 1⟩ : AlgCompileState A) (⟨[], [], 0, 1⟩ : AlgCompileState (famShiftAlg X_fam)) :=
    ⟨rfl, rfl, .nil, .nil⟩
  obtain ⟨hpl, _, hst⟩ := compileAlgRec_sync hXr ct.term hs0
  unfold translateFam algNetToFamNet translateAlg; dsimp only
  rcases hA : compileAlgRec (A := A) ct.term ⟨[], [], 0, 1⟩ with ⟨plA, envA, stA⟩
  rcases hF : compileAlgRec (A := famShiftAlg X_fam) ct.term ⟨[], [], 0, 1⟩ with ⟨plF, envF, stF⟩
  rw [hA, hF] at hpl hst; dsimp only at hpl hst ⊢
  cases plA with
  | port epA wA =>
    cases plF with
    | port epF wF =>
      dsimp only at hpl ⊢
      obtain ⟨hep, hv, hr⟩ := hpl; subst hep
      have hfin := compileSync_addWire hst epA .root hv hr
      exact ⟨hfin.hNextId, hfin.hNextFanId, rfl,
        hfin.hNodes.map_right (Q := NodeSync R r)
          (g := fun nd : AlgNode (famShiftAlg X_fam) => (⟨nd.id, nd.tag, nd.fanId, nd.fanPt, nd.reflKey⟩ : FamNode))
          (fun _ _ h => h),
        hfin.hWires.map_right (Q := WireSync R r)
          (g := fun w : AlgWire (famShiftAlg X_fam) => (⟨w.src, w.dst, w.weight⟩ : FamWire))
          (fun _ _ h => h)⟩
    | var _ => exact False.elim hpl
  | var _ =>
    cases plF with
    | port _ _ => exact False.elim hpl
    | var _ =>
      dsimp only
      exact ⟨hst.hNextId, hst.hNextFanId, rfl,
        hst.hNodes.map_right (Q := NodeSync R r)
          (g := fun nd : AlgNode (famShiftAlg X_fam) => (⟨nd.id, nd.tag, nd.fanId, nd.fanPt, nd.reflKey⟩ : FamNode))
          (fun _ _ h => h),
        hst.hWires.map_right (Q := WireSync R r)
          (g := fun w : AlgWire (famShiftAlg X_fam) => (⟨w.src, w.dst, w.weight⟩ : FamWire))
          (fun _ _ h => h)⟩

-- Socket contraction & single-step synchronization

private theorem contractOneSocket_sync {A : NetAlg} {R : RealizableHighRayAlg A} {r : UnitR}
    (sid : Nat) {wsA : List (AlgWire A)} {wsF : List FamWire}
    (hs : SyncList (WireSync R r) wsA wsF) :
    SyncList (WireSync R r) (contractOneSocket sid wsA) (contractOneFamSocket sid wsF) := by
  unfold contractOneSocket contractOneFamSocket
  have hrest := hs.filter_rel (p := fun e : AlgWire A => e.src != .sock sid && e.dst != .sock sid)
    (q := fun e : FamWire => e.src != .sock sid && e.dst != .sock sid)
    (fun _ _ ⟨h1, h2, _, _⟩ => by dsimp only; rw [h1, h2])
  have hinc := hs.find?_rel (p := fun e : AlgWire A => e.dst == .sock sid)
    (q := fun e : FamWire => e.dst == .sock sid) (fun _ _ ⟨_, h2, _, _⟩ => by dsimp only; rw [h2])
  have hout := hs.find?_rel (p := fun e : AlgWire A => e.src == .sock sid)
    (q := fun e : FamWire => e.src == .sock sid) (fun _ _ ⟨h1, _, _, _⟩ => by dsimp only; rw [h1])
  rcases hinc with ⟨hiA, hiF⟩ | ⟨e1A, e1F, hiA, hiF, h1s, _, h1v, h1r⟩
  · dsimp only; rw [hiA, hiF]; exact hrest
  · dsimp only; rw [hiA, hiF]
    rcases hout with ⟨hoA, hoF⟩ | ⟨e2A, e2F, hoA, hoF, _, h2d, h2v, h2r⟩
    · rw [hoA, hoF]; exact hrest
    · rw [hoA, hoF]; dsimp only
      rw [h1s]
      split
      · exact hrest
      · exact .cons ⟨rfl, h2d, R.hComp_v h1v h2v, by rw [R.hComp h1v h2v, h1r, h2r]; rfl⟩ hrest

private theorem contractSockets4_sync {A : NetAlg} {R : RealizableHighRayAlg A} {r : UnitR}
    {wsA : List (AlgWire A)} {wsF : List FamWire}
    (hs : SyncList (WireSync R r) wsA wsF) :
    SyncList (WireSync R r) (contractSockets4 wsA) (contractFamSockets4 wsF) :=
  contractOneSocket_sync 3 (contractOneSocket_sync 2 (contractOneSocket_sync 1 (contractOneSocket_sync 0 hs)))

private def activePNOut (netF : FamNet) (uid vid : Nat) (ord : TriSign) : Option TriSign :=
  match findFamNode netF.nodes uid, findFamNode netF.nodes vid,
        netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some _ =>
    match u.tag, v.tag with
    | .posTag .dupPos, .negTag .dupNeg => some ord
    | _, _ => none
  | _, _, _ => none

private theorem stepStage1_sync {A : NetAlg} {R : RealizableHighRayAlg A} {r : UnitR}
    {netA : AlgNet A} {netF : FamNet} (hs : EndpointSync R netA netF r)
    (uid vid : Nat) (B_fam : HomeoFam) (ord : TriSign)
    (hBeta : ∀ uA vA emA uF vF emF,
      findAlgNode netA.nodes uid = some uA → findAlgNode netA.nodes vid = some vA →
      netA.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emA →
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .lam → vF.tag = .negTag .app →
      R.realW (A.betaBridge netA.eventClock emA.weight) = B_fam.atR r)
    (hPN : ∀ uF vF emF,
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .dupPos → vF.tag = .negTag .dupNeg →
      ord = cmpPReal ((emF.weight.atR r).fwd (uF.fanPt.fn r)) (vF.fanPt.fn r)) :
    EndpointSync R (stepStage1 netA uid vid).1 (stepFamStage1 netF uid vid B_fam ord) r ∧
    (stepStage1 netA uid vid).2 = activePNOut netF uid vid ord := by
  unfold stepStage1 stepFamStage1 activePNOut
  have hfu := hs.hNodes.find?_rel (p := fun nd => nd.id == uid) (q := fun nd => nd.id == uid)
    (fun _ _ h => by dsimp only; rw [h.1])
  have hfv := hs.hNodes.find?_rel (p := fun nd => nd.id == vid) (q := fun nd => nd.id == vid)
    (fun _ _ h => by dsimp only; rw [h.1])
  have hfm := hs.hWires.find?_rel
    (p := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
    (q := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
    (fun _ _ h => by dsimp only; rw [h.1, h.2.1])
  rcases hfu with ⟨huA, huF⟩ | ⟨uA, uF, huA, huF, _, hut, hufid, hurk, hupv, hupr⟩
  · unfold findAlgNode findFamNode; rw [huA, huF]; exact ⟨hs, rfl⟩
  rcases hfv with ⟨hvA, hvF⟩ | ⟨vA, vF, hvA, hvF, _, hvt, hvfid, hvrk, hvpv, hvpr⟩
  · unfold findAlgNode findFamNode; rw [huA, huF, hvA, hvF]; exact ⟨hs, rfl⟩
  rcases hfm with ⟨hmA, hmF⟩ | ⟨emA, emF, hmA, hmF, _, _, hmwv, hmwr⟩
  · unfold findAlgNode findFamNode; rw [huA, huF, hvA, hvF, hmA, hmF]; exact ⟨hs, rfl⟩
  unfold findAlgNode findFamNode
  rw [huA, huF, hvA, hvF, hmA, hmF]
  dsimp only
  have hbn : SyncList (NodeSync R r) (removeAlgNodes uid vid netA.nodes) (removeFamNodes uid vid netF.nodes) :=
    hs.hNodes.filter_rel (fun _ _ h => by rw [h.1])
  have hbw : SyncList (WireSync R r)
      (remapWires (detachAux4 uid vid) (removeMainWire uid vid netA.wires))
      (remapFamWires (detachAux4 uid vid) (removeMainFamWire uid vid netF.wires)) :=
    (hs.hWires.filter_rel (fun _ _ h => by rw [h.1, h.2.1])).map_rel
      (fun _ _ ⟨h1, h2, hv, hr⟩ => ⟨by dsimp only; rw [h1], by dsimp only; rw [h2], hv, hr⟩)
  have hnid := hs.hNextId; have hnfid := hs.hNextFanId; have hclk := hs.hClock
  have hidN : ∀ id tag, NodeSync R r ⟨id, tag, 0, A.initPt, []⟩ ⟨id, tag, 0, CurvePt.const PReal.one, []⟩ :=
    fun _ _ => ⟨rfl, rfl, rfl, rfl, R.hInitP_v, R.hInitP⟩
  have hidW : ∀ s d, WireSync R r ⟨s, d, A.idW⟩ ⟨s, d, HomeoFam.idFam⟩ :=
    fun _ _ => ⟨rfl, rfl, R.hIdW_v, R.hIdW⟩
  have hwW : ∀ s d, WireSync R r ⟨s, d, emA.weight⟩ ⟨s, d, emF.weight⟩ :=
    fun _ _ => ⟨rfl, rfl, hmwv, hmwr⟩
  rw [hut, hvt]
  cases huTag : uF.tag with
  | negTag _ => exact ⟨hs, rfl⟩
  | posTag pt =>
    cases hvTag : vF.tag with
    | posTag p2 => cases pt <;> cases p2 <;> exact ⟨hs, rfl⟩
    | negTag nt =>
      cases pt <;> cases nt
      all_goals try exact ⟨hs, rfl⟩
      · -- `lam, app` (`BETA`)
        have hBr := hBeta uA vA emA uF vF emF huA hvA hmA huF hvF hmF huTag hvTag
        have hBv := R.hBeta_v netA.eventClock hmwv
        have hBinv_r : R.realW (A.invW (A.betaBridge netA.eventClock emA.weight)) = B_fam.inv.atR r := by
          rw [R.hInv hBv, hBr]; rfl
        exact ⟨⟨hnid, hnfid, by rw [hclk], hbn,
          .cons ⟨rfl, rfl, R.hInv_v hBv, hBinv_r⟩ (.cons ⟨rfl, rfl, hBv, hBr⟩ hbw)⟩, rfl⟩
      · -- `lam, eraNeg`
        refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
        · rw [hnid]; exact .cons (hidN _ _) (.cons (hidN _ _) hbn)
        · rw [hnid]; exact .cons (hidW _ _) (.cons (hidW _ _) hbw)
      · -- `lam, dupNeg` (`LN`)
        have hpv : R.validP (A.lnPt emA.weight vA.fanPt) := R.hLn_v hmwv hvpv
        have hpr : R.realP (A.lnPt emA.weight vA.fanPt) =
            (CurvePt.addOne (CurvePt.apply emF.weight.inv vF.fanPt)).fn r := by
          rw [R.hLn hmwv hvpv, hmwr, hvpr]; rfl
        refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
        · rw [hnid]
          exact .cons (hidN _ _) (.cons (hidN _ _)
            (.cons ⟨rfl, rfl, hvfid, hvrk, hpv, hpr⟩
              (.cons ⟨rfl, rfl, hvfid, hvrk, hpv, hpr⟩ hbn)))
        · rw [hnid]
          exact .cons (hwW _ _) (.cons (hwW _ _)
            (.cons (hidW _ _) (.cons (hidW _ _)
              (.cons (hidW _ _) (.cons (hidW _ _)
                (.cons (hidW _ _) (.cons (hidW _ _) hbw)))))))
      · -- `eraPos, app`
        refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
        · rw [hnid]; exact .cons (hidN _ _) (.cons (hidN _ _) hbn)
        · rw [hnid]; exact .cons (hidW _ _) (.cons (hidW _ _) hbw)
      · -- `eraPos, eraNeg`
        exact ⟨⟨hnid, hnfid, by rw [hclk], hbn, hbw⟩, rfl⟩
      · -- `eraPos, dupNeg`
        refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
        · rw [hnid]; exact .cons (hidN _ _) (.cons (hidN _ _) hbn)
        · rw [hnid]; exact .cons (hidW _ _) (.cons (hidW _ _) hbw)
      · -- `dupPos, app` (`PA`)
        have hpv : R.validP (A.actPt emA.weight uA.fanPt) := R.hAct_v hmwv hupv
        have hpr : R.realP (A.actPt emA.weight uA.fanPt) = (CurvePt.apply emF.weight uF.fanPt).fn r := by
          rw [R.hAct hmwv hupv, hmwr, hupr]; rfl
        refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
        · rw [hnid]
          exact .cons (hidN _ _) (.cons (hidN _ _)
            (.cons ⟨rfl, rfl, hufid, hurk, hpv, hpr⟩
              (.cons ⟨rfl, rfl, hufid, hurk, hpv, hpr⟩ hbn)))
        · rw [hnid]
          exact .cons (hwW _ _) (.cons (hwW _ _)
            (.cons (hidW _ _) (.cons (hidW _ _)
              (.cons (hidW _ _) (.cons (hidW _ _)
                (.cons (hidW _ _) (.cons (hidW _ _) hbw)))))))
      · -- `dupPos, eraNeg`
        refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
        · rw [hnid]; exact .cons (hidN _ _) (.cons (hidN _ _) hbn)
        · rw [hnid]; exact .cons (hidW _ _) (.cons (hidW _ _) hbw)
      · -- `dupPos, dupNeg` (`ANN` vs `COMM`)
        have hord_eq : A.cmpPt (A.actPt emA.weight uA.fanPt) vA.fanPt = ord := by
          rw [R.hCmp (R.hAct_v hmwv hupv) hvpv, R.hAct hmwv hupv, hmwr, hupr, hvpr]
          exact (hPN uF vF emF huF hvF hmF huTag hvTag).symm
        dsimp only
        rw [hord_eq]
        cases ord with
        | eq =>
          exact ⟨⟨hnid, hnfid, by rw [hclk], hbn, .cons (hwW _ _) (.cons (hwW _ _) hbw)⟩, rfl⟩
        | lt =>
          have hpNv := R.hInvAct_v hmwv hvpv
          have hpNr : R.realP (A.invActPt emA.weight vA.fanPt) = (CurvePt.apply emF.weight.inv vF.fanPt).fn r := by
            rw [R.hInvAct hmwv hvpv, hmwr, hvpr]; rfl
          have hpPv := R.hAct_v hmwv hupv
          have hpPr : R.realP (A.actPt emA.weight uA.fanPt) = (CurvePt.apply emF.weight uF.fanPt).fn r := by
            rw [R.hAct hmwv hupv, hmwr, hupr]; rfl
          refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
          · rw [hnid, hurk, hvrk, hufid, hvfid]
            exact .cons ⟨rfl, rfl, rfl, rfl, hpNv, hpNr⟩
              (.cons ⟨rfl, rfl, rfl, rfl, hpNv, hpNr⟩
                (.cons ⟨rfl, rfl, rfl, rfl, hpPv, hpPr⟩
                  (.cons ⟨rfl, rfl, rfl, rfl, hpPv, hpPr⟩ hbn)))
          · rw [hnid]
            exact .cons (hidW _ _) (.cons (hidW _ _)
              (.cons (hidW _ _) (.cons (hidW _ _)
                (.cons (hwW _ _) (.cons (hwW _ _)
                  (.cons (hwW _ _) (.cons (hwW _ _) hbw)))))))
        | gt =>
          have hpNv := R.hInvAct_v hmwv hvpv
          have hpNr : R.realP (A.invActPt emA.weight vA.fanPt) = (CurvePt.apply emF.weight.inv vF.fanPt).fn r := by
            rw [R.hInvAct hmwv hvpv, hmwr, hvpr]; rfl
          have hpPv := R.hAct_v hmwv hupv
          have hpPr : R.realP (A.actPt emA.weight uA.fanPt) = (CurvePt.apply emF.weight uF.fanPt).fn r := by
            rw [R.hAct hmwv hupv, hmwr, hupr]; rfl
          refine ⟨⟨by rw [hnid], hnfid, by rw [hclk], ?_, ?_⟩, rfl⟩
          · rw [hnid, hurk, hvrk, hufid, hvfid]
            exact .cons ⟨rfl, rfl, rfl, rfl, hpNv, hpNr⟩
              (.cons ⟨rfl, rfl, rfl, rfl, hpNv, hpNr⟩
                (.cons ⟨rfl, rfl, rfl, rfl, hpPv, hpPr⟩
                  (.cons ⟨rfl, rfl, rfl, rfl, hpPv, hpPr⟩ hbn)))
          · rw [hnid]
            exact .cons (hidW _ _) (.cons (hidW _ _)
              (.cons (hidW _ _) (.cons (hidW _ _)
                (.cons (hwW _ _) (.cons (hwW _ _)
                  (.cons (hwW _ _) (.cons (hwW _ _) hbw)))))))

private theorem stepAlgNet_lockstep {A0 A1 : NetAlg}
    (R0 : RealizableHighRayAlg A0) (R1 : RealizableHighRayAlg A1)
    {net0 : AlgNet A0} {net1 : AlgNet A1} {netF : FamNet}
    (hStr : FamNetStruct netF)
    (hInv : ∀ r0 : UnitR, GermInvariant (expandedGraph netF r0))
    (hs0 : EndpointSync R0 net0 netF UnitR.zero)
    (hs1 : EndpointSync R1 net1 netF UnitR.one)
    (uid vid : Nat) :
    ∃ netF' : FamNet,
      FamNetStruct netF' ∧
      (∀ r0 : UnitR, GermInvariant (expandedGraph netF' r0)) ∧
      EndpointSync R0 (stepAlgNet net0 uid vid).1 netF' UnitR.zero ∧
      EndpointSync R1 (stepAlgNet net1 uid vid).1 netF' UnitR.one ∧
      (stepAlgNet net0 uid vid).2 = (stepAlgNet net1 uid vid).2 := by
  let B_fam : HomeoFam :=
    match findAlgNode net0.nodes uid, findAlgNode net0.nodes vid,
          net0.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0),
          net1.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0),
          netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
    | some u0, some v0, some em0, some em1, some emF =>
      match u0.tag, v0.tag with
      | .posTag .lam, .negTag .app =>
        homotopyBridgeFam
          (R0.realW (A0.betaBridge net0.eventClock em0.weight)).inv
          (R1.realW (A1.betaBridge net1.eventClock em1.weight)).inv
          emF.weight
      | _, _ => HomeoFam.idFam
    | _, _, _, _, _ => HomeoFam.idFam
  let ord : TriSign :=
    match findFamNode netF.nodes uid, findFamNode netF.nodes vid,
          netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
    | some uF, some vF, some emF =>
      cmpPReal ((emF.weight.atR UnitR.zero).fwd (uF.fanPt.fn UnitR.zero)) (vF.fanPt.fn UnitR.zero)
    | _, _, _ => .eq
  -- Helper: extract synced endpoints whenever `findFamNode` / `find?` succeeds!
  have hsync_find_u0 : ∀ uF, findFamNode netF.nodes uid = some uF →
      ∃ u0, findAlgNode net0.nodes uid = some u0 ∧ NodeSync R0 UnitR.zero u0 uF := by
    intro uF huF
    rcases hs0.hNodes.find?_rel (p := fun nd => nd.id == uid) (q := fun nd => nd.id == uid)
        (fun _ _ h => by dsimp only; rw [h.1]) with ⟨_, hnone⟩ | ⟨u0, uF', h0, hF', hrel⟩
    · unfold findFamNode at huF; rw [hnone] at huF; cases huF
    · unfold findFamNode at huF; rw [hF'] at huF; injection huF with heq; subst heq
      exact ⟨u0, h0, hrel⟩
  have hsync_find_v0 : ∀ vF, findFamNode netF.nodes vid = some vF →
      ∃ v0, findAlgNode net0.nodes vid = some v0 ∧ NodeSync R0 UnitR.zero v0 vF := by
    intro vF hvF
    rcases hs0.hNodes.find?_rel (p := fun nd => nd.id == vid) (q := fun nd => nd.id == vid)
        (fun _ _ h => by dsimp only; rw [h.1]) with ⟨_, hnone⟩ | ⟨v0, vF', h0, hF', hrel⟩
    · unfold findFamNode at hvF; rw [hnone] at hvF; cases hvF
    · unfold findFamNode at hvF; rw [hF'] at hvF; injection hvF with heq; subst heq
      exact ⟨v0, h0, hrel⟩
  have hsync_find_em0 : ∀ emF,
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      ∃ em0, net0.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em0 ∧
        WireSync R0 UnitR.zero em0 emF := by
    intro emF hmF
    rcases hs0.hWires.find?_rel
        (p := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
        (q := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
        (fun _ _ h => by dsimp only; rw [h.1, h.2.1]) with ⟨_, hnone⟩ | ⟨em0, emF', h0, hF', hrel⟩
    · rw [hnone] at hmF; cases hmF
    · rw [hF'] at hmF; injection hmF with heq; subst heq; exact ⟨em0, h0, hrel⟩
  have hsync_find_em1 : ∀ emF,
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      ∃ em1, net1.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em1 ∧
        WireSync R1 UnitR.one em1 emF := by
    intro emF hmF
    rcases hs1.hWires.find?_rel
        (p := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
        (q := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)
        (fun _ _ h => by dsimp only; rw [h.1, h.2.1]) with ⟨_, hnone⟩ | ⟨em1, emF', h1, hF', hrel⟩
    · rw [hnone] at hmF; cases hmF
    · rw [hF'] at hmF; injection hmF with heq; subst heq; exact ⟨em1, h1, hrel⟩
  have hBeta_fam : ∀ uF vF emF,
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .lam → vF.tag = .negTag .app →
      ∃ em0 em1,
        net0.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em0 ∧
        net1.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em1 ∧
        WireSync R0 UnitR.zero em0 emF ∧ WireSync R1 UnitR.one em1 emF ∧
        B_fam = homotopyBridgeFam
          (R0.realW (A0.betaBridge net0.eventClock em0.weight)).inv
          (R1.realW (A1.betaBridge net1.eventClock em1.weight)).inv
          emF.weight := by
    intro uF vF emF huF hvF hmF hut hvt
    obtain ⟨u0, hu0, _, hut0, _⟩ := hsync_find_u0 uF huF
    obtain ⟨v0, hv0, _, hvt0, _⟩ := hsync_find_v0 vF hvF
    obtain ⟨em0, hm0, hw0⟩ := hsync_find_em0 emF hmF
    obtain ⟨em1, hm1, hw1⟩ := hsync_find_em1 emF hmF
    refine ⟨em0, em1, hm0, hm1, hw0, hw1, ?_⟩
    dsimp only [B_fam]; rw [hu0, hv0, hm0, hm1, hmF]; dsimp only; rw [hut0, hvt0, hut, hvt]
  have hBeta_HR : ∀ uF vF emF,
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .lam → vF.tag = .negTag .app →
      ∀ (r : UnitR) (y : PReal), PReal.one.le y →
        (B_fam.atR r).bwd y = PReal.one.add ((emF.weight.atR r).bwd y) := by
    intro uF vF emF huF hvF hmF hut hvt
    obtain ⟨em0, em1, _, _, _, _, hBeq⟩ := hBeta_fam uF vF emF huF hvF hmF hut hvt
    rw [hBeq]
    exact (homotopyBridgeFam_spec _ _ emF.weight).1
  have hPN_all : ∀ uF vF emF,
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .dupPos → vF.tag = .negTag .dupNeg →
      ∀ r : UnitR, ord = cmpPReal ((emF.weight.atR r).fwd (uF.fanPt.fn r)) (vF.fanPt.fn r) := by
    intro uF vF emF huF hvF hmF hut hvt r
    dsimp only [ord]; rw [huF, hvF, hmF]
    obtain ⟨hu_m, hup⟩ := list_find?_mem_pred huF
    obtain ⟨hv_m, hvp⟩ := list_find?_mem_pred hvF
    obtain ⟨hem_m, hemp⟩ := list_find?_mem_pred hmF
    simp only [Bool.and_eq_true, beq_iff_eq] at hemp
    have huid : uF.id = uid := beq_iff_eq.mp hup
    have hvid : vF.id = vid := beq_iff_eq.mp hvp
    exact (theorem_pn_rigidity_constant hStr.wf hInv hu_m hv_m hut hvt hem_m
      (by rw [huid]; exact hemp.1) (by rw [hvid]; exact hemp.2) r).symm
  have hBeta0 : ∀ u0 v0 em0 uF vF emF,
      findAlgNode net0.nodes uid = some u0 → findAlgNode net0.nodes vid = some v0 →
      net0.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em0 →
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .lam → vF.tag = .negTag .app →
      R0.realW (A0.betaBridge net0.eventClock em0.weight) = B_fam.atR UnitR.zero := by
    intro u0 v0 em0 uF vF emF _ _ hm0 huF hvF hmF hut hvt
    obtain ⟨em0', em1', hm0', _, hw0, _, hBeq⟩ := hBeta_fam uF vF emF huF hvF hmF hut hvt
    rw [hm0] at hm0'; injection hm0' with h0eq; subst h0eq
    rw [hBeq]
    have hspec := (homotopyBridgeFam_spec
      (R0.realW (A0.betaBridge net0.eventClock em0.weight)).inv
      (R1.realW (A1.betaBridge net1.eventClock em1'.weight)).inv
      emF.weight).2.1
    apply Homeo0.ext_bwd; intro y
    have hbwd := hspec (fun z hz => by
      change (R0.realW (A0.betaBridge net0.eventClock em0.weight)).bwd z = PReal.one.add ((emF.weight.atR UnitR.zero).bwd z)
      rw [← hw0.2.2.2]
      exact R0.hBeta_HR net0.eventClock hw0.2.2.1 z hz) y
    exact hbwd.symm
  have hBeta1 : ∀ u1 v1 em1 uF vF emF,
      findAlgNode net1.nodes uid = some u1 → findAlgNode net1.nodes vid = some v1 →
      net1.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em1 →
      findFamNode netF.nodes uid = some uF → findFamNode netF.nodes vid = some vF →
      netF.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some emF →
      uF.tag = .posTag .lam → vF.tag = .negTag .app →
      R1.realW (A1.betaBridge net1.eventClock em1.weight) = B_fam.atR UnitR.one := by
    intro u1 v1 em1 uF vF emF _ _ hm1 huF hvF hmF hut hvt
    obtain ⟨em0', em1', _, hm1', _, hw1, hBeq⟩ := hBeta_fam uF vF emF huF hvF hmF hut hvt
    rw [hm1] at hm1'; injection hm1' with h1eq; subst h1eq
    rw [hBeq]
    have hspec := (homotopyBridgeFam_spec
      (R0.realW (A0.betaBridge net0.eventClock em0'.weight)).inv
      (R1.realW (A1.betaBridge net1.eventClock em1.weight)).inv
      emF.weight).2.2
    apply Homeo0.ext_bwd; intro y
    have hbwd := hspec (fun z hz => by
      change (R1.realW (A1.betaBridge net1.eventClock em1.weight)).bwd z = PReal.one.add ((emF.weight.atR UnitR.one).bwd z)
      rw [← hw1.2.2.2]
      exact R1.hBeta_HR net1.eventClock hw1.2.2.1 z hz) y
    exact hbwd.symm
  obtain ⟨hSync0_1, hPN0⟩ := stepStage1_sync hs0 uid vid B_fam ord hBeta0 (fun u v e hu hv hm ht1 ht2 => hPN_all u v e hu hv hm ht1 ht2 UnitR.zero)
  obtain ⟨hSync1_1, hPN1⟩ := stepStage1_sync hs1 uid vid B_fam ord hBeta1 (fun u v e hu hv hm ht1 ht2 => hPN_all u v e hu hv hm ht1 ht2 UnitR.one)
  refine ⟨stepFamNet netF uid vid B_fam ord,
    stepFamNet_struct hStr uid vid B_fam ord,
    fun r0 => theorem_stepFamNet_germInvariant hStr r0 (hInv r0) uid vid B_fam ord hBeta_HR
      (fun u v e hu hv hm ht1 ht2 => hPN_all u v e hu hv hm ht1 ht2 r0),
    ⟨hSync0_1.hNextId, hSync0_1.hNextFanId, hSync0_1.hClock, hSync0_1.hNodes, contractSockets4_sync hSync0_1.hWires⟩,
    ⟨hSync1_1.hNextId, hSync1_1.hNextFanId, hSync1_1.hClock, hSync1_1.hNodes, contractSockets4_sync hSync1_1.hWires⟩,
    hPN0.trans hPN1.symm⟩

private theorem runAlgSched_lockstep {A0 A1 : NetAlg}
    (R0 : RealizableHighRayAlg A0) (R1 : RealizableHighRayAlg A1)
    (sched : List (Nat × Nat)) :
    ∀ {net0 : AlgNet A0} {net1 : AlgNet A1} {netF : FamNet},
      FamNetStruct netF →
      (∀ r0 : UnitR, GermInvariant (expandedGraph netF r0)) →
      EndpointSync R0 net0 netF UnitR.zero →
      EndpointSync R1 net1 netF UnitR.one →
      ∃ netF' : FamNet,
        FamNetStruct netF' ∧
        (∀ r0 : UnitR, GermInvariant (expandedGraph netF' r0)) ∧
        EndpointSync R0 (runAlgSched net0 sched).1 netF' UnitR.zero ∧
        EndpointSync R1 (runAlgSched net1 sched).1 netF' UnitR.one ∧
        (runAlgSched net0 sched).2 = (runAlgSched net1 sched).2 := by
  induction sched with
  | nil =>
    intro net0 net1 netF hStr hInv hs0 hs1
    exact ⟨netF, hStr, hInv, hs0, hs1, rfl⟩
  | cons pair rest ih =>
    intro net0 net1 netF hStr hInv hs0 hs1
    rcases pair with ⟨uid, vid⟩
    obtain ⟨netF1, hStr1, hInv1, hs0_1, hs1_1, hpn⟩ :=
      stepAlgNet_lockstep R0 R1 hStr hInv hs0 hs1 uid vid
    obtain ⟨netF', hStr', hInv', hs0', hs1', htr⟩ := ih hStr1 hInv1 hs0_1 hs1_1
    refine ⟨netF', hStr', hInv', hs0', hs1', ?_⟩
    unfold runAlgSched; dsimp only
    rw [hpn, htr]

/-- **PILLAR 1 MASTER CAPSTONE (`[机证]`, 100% UNCONDITIONAL FULL-UTLC RAW-AST `Germs` SOUNDNESS)**:
    For ANY two `RealizableHighRayAlg` algebras `A0, A1`, ANY closed UTLC term `ct : ClosedTerm`,
    and ANY finite reduction schedule `sched : List (Nat × Nat)`:
    1. Every single `PN` (`dupPos_dupNeg`) decision along the entire execution trace is IDENTICAL;
    2. The final discrete interaction net topology (`TopoNet`: node IDs, tags, fanIds, reflKeys,
       wire endpoints, clocks) is IDENTICAL;
    3. The set of remaining active pairs (`algActivePairs`) is IDENTICAL!
    Zero `H_base`, zero `RankReuseSound`, zero extra hypotheses — 100% closed! -/
theorem theorem_opnet_germs_low_region_unobservability {A0 A1 : NetAlg}
    (R0 : RealizableHighRayAlg A0) (R1 : RealizableHighRayAlg A1)
    (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    (runAlgSched (translateAlg A0 ct) sched).2 = (runAlgSched (translateAlg A1 ct) sched).2 ∧
    (runAlgSched (translateAlg A0 ct) sched).1.topo = (runAlgSched (translateAlg A1 ct) sched).1.topo ∧
    algActivePairs (runAlgSched (translateAlg A0 ct) sched).1 =
      algActivePairs (runAlgSched (translateAlg A1 ct) sched).1 := by
  let X_fam : HomeoFam := homotopyBridgeFam R0.baseX.inv R1.baseX.inv HomeoFam.idFam
  have hX_spec := homotopyBridgeFam_spec R0.baseX.inv R1.baseX.inv HomeoFam.idFam
  have hX_HR : ∀ (r : UnitR) (y : PReal), PReal.one.le y → (X_fam.atR r).bwd y = PReal.one.add y :=
    fun r y hy => hX_spec.1 r y hy
  have hX0 : X_fam.atR UnitR.zero = R0.baseX :=
    Homeo0.ext_bwd (fun y => hX_spec.2.1 (fun z hz => R0.hBaseX z hz) y)
  have hX1 : X_fam.atR UnitR.one = R1.baseX :=
    Homeo0.ext_bwd (fun y => hX_spec.2.2 (fun z hz => R1.hBaseX z hz) y)
  obtain ⟨C0⟩ := theorem_translateFam_initNetCert X_fam ct
  have hStr0 : FamNetStruct (translateFam X_fam ct) := initNetCert_famNetStruct C0
  have hInv0 : ∀ r0 : UnitR, GermInvariant (expandedGraph (translateFam X_fam ct) r0) :=
    theorem_translateFam_germInvariant X_fam hX_HR ct
  have hs0 : EndpointSync R0 (translateAlg A0 ct) (translateFam X_fam ct) UnitR.zero :=
    translateAlg_endpointSync R0 hX0 ct
  have hs1 : EndpointSync R1 (translateAlg A1 ct) (translateFam X_fam ct) UnitR.one :=
    translateAlg_endpointSync R1 hX1 ct
  obtain ⟨_, _, _, hsf0, hsf1, htr⟩ := runAlgSched_lockstep R0 R1 sched hStr0 hInv0 hs0 hs1
  have htopo : (runAlgSched (translateAlg A0 ct) sched).1.topo =
      (runAlgSched (translateAlg A1 ct) sched).1.topo :=
    (endpointSync_topo hsf0).trans (endpointSync_topo hsf1).symm
  exact ⟨htr, htopo, algActivePairs_eq_of_topo htopo⟩

/-- **PILLAR 1 COROLLARY A (`[机证]`) — Unconditional `OnlineRankReuse` (`PrefixAlt/Rank.md`) Soundness on `OpNet`**:
    The computable `ValidStack` + `PrefixAlt/Rank.md` (`e = F(0) + 1`) online generator-reuse machine
    is 100% observationally identical to BOTH `Pure-F+` Beta-Free (`[w]X`) AND `Pure-F+` Native Beta (`wX / [w]X`)
    on EVERY closed UTLC term and EVERY reduction schedule! -/
theorem theorem_opnet_unconditional_onlineRankReuse_sound (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    ((runAlgSched (translateAlg rankReuseStackAlg ct) sched).2 =
       (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).2 ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.topo =
       (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).1.topo) ∧
    ((runAlgSched (translateAlg rankReuseStackAlg ct) sched).2 =
       (runAlgSched (translateAlg pureNativeBetaAlg ct) sched).2 ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.topo =
       (runAlgSched (translateAlg pureNativeBetaAlg ct) sched).1.topo) := by
  have h1 := theorem_opnet_germs_low_region_unobservability rankReuseStack_realizable pureBetaFree_realizable ct sched
  have h2 := theorem_opnet_germs_low_region_unobservability rankReuseStack_realizable pureNativeBeta_realizable ct sched
  exact ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩

/-- **PILLAR 1 COROLLARY B (`[机证]`) — Unconditional Conservative `max_ts + 1` Soundness on `OpNet`**! -/
theorem theorem_opnet_unconditional_maxTsReuse_sound (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    ((runAlgSched (translateAlg maxTsStackAlg ct) sched).2 =
       (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).2 ∧
     (runAlgSched (translateAlg maxTsStackAlg ct) sched).1.topo =
       (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).1.topo) ∧
    ((runAlgSched (translateAlg maxTsStackAlg ct) sched).2 =
       (runAlgSched (translateAlg rankReuseStackAlg ct) sched).2 ∧
     (runAlgSched (translateAlg maxTsStackAlg ct) sched).1.topo =
       (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.topo) := by
  have h1 := theorem_opnet_germs_low_region_unobservability maxTsStack_realizable pureBetaFree_realizable ct sched
  have h2 := theorem_opnet_germs_low_region_unobservability maxTsStack_realizable rankReuseStack_realizable ct sched
  exact ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩

/-- **PILLAR 1 COROLLARY C (`[机证]`) — Unconditional `Pure-F+` Beta-Free ≡ Native Beta Equivalence on `OpNet`**! -/
theorem theorem_opnet_unconditional_betaFree_eq_nativeBeta (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).2 =
      (runAlgSched (translateAlg pureNativeBetaAlg ct) sched).2 ∧
    (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).1.topo =
      (runAlgSched (translateAlg pureNativeBetaAlg ct) sched).1.topo := by
  have h := theorem_opnet_germs_low_region_unobservability pureBetaFree_realizable pureNativeBeta_realizable ct sched
  exact ⟨h.1, h.2.1⟩


/-! ============================================================================
    SECTION 6: PILLAR 2 — Beta-Free Low-Region Erasure, Concrete `OpNet` Linear
               DAG/Alphabet Bounds, Exact `W_ext_reuse` / `V_dag` RangeTable
               Width Decompositions, & Single-Hypothesis Boss-1 Bridge
    ============================================================================ -/

/-! ### Section 6A: Beta-Free Low-Region Bridge Feedback Erasure (`[机证]`) -/

/-- **`[机证]` Exact Low-Region Feedback Erasure of Beta-Free Bridges `[w]X`**:
    For ANY base shift `X : Homeo0` and ANY bridge payload `w : Homeo0`:
    1. On the low region `t ≤ 1`, `(betaFreeBridge X w).fwd t = X.fwd t` (independent of `w`);
    2. On the dual low region `y ≤ X(1)`, `(betaFreeBridge X w).bwd y = X.bwd y` (independent of `w`);
    3. Hence ANY two payloads `w1, w2` produce identical low-region transport on `(0, 1]`! -/
theorem theorem_betaFree_erases_low_region_bridge_feedback (X w : Homeo0) :
    (∀ t : PReal, t.le PReal.one → (betaFreeBridge X w).fwd t = X.fwd t) ∧
    (∀ y : PReal, y.le (X.fwd PReal.one) → (betaFreeBridge X w).bwd y = X.bwd y) ∧
    (∀ w2 : Homeo0, ∀ t : PReal, t.le PReal.one →
      (betaFreeBridge X w).fwd t = (betaFreeBridge X w2).fwd t) := by
  have hfwd : ∀ (w0 : Homeo0) (t : PReal), t.le PReal.one → (betaFreeBridge X w0).fwd t = X.fwd t := by
    intro w0 t ht
    unfold betaFreeBridge Homeo0.comp Homeo0.lift; dsimp only
    rw [dif_neg (fun hgt => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt ht))]
  refine ⟨hfwd w, ?_, fun w2 t ht => (hfwd w t ht).trans (hfwd w2 t ht).symm⟩
  intro y hy
  have hle1 : (X.bwd y).le PReal.one := by
    have := (X.bwd_le_iff y (X.fwd PReal.one)).mpr hy
    rwa [X.bwd_fwd] at this
  unfold betaFreeBridge Homeo0.comp Homeo0.lift; dsimp only
  rw [dif_neg (fun hgt => PReal.lt_irrefl _ (PReal.lt_of_lt_of_le hgt hle1))]

/-! ### Section 6B: Concrete `OpNet` Linear Node/Wire Growth & Alphabet Bounds (`[机证]`) -/

/-- Local allocation dominance: `PrefixAlt/Rank.md` NEVER allocates a larger generator than `max_ts + 1`. -/
theorem theorem_rank_dominates_maxTs_alloc (w u : List Letter) :
    allocBetaRank w ≤ allocMaxTs w ∧ allocLNRank u ≤ allocMaxTs u := by
  constructor
  · unfold allocBetaRank allocMaxTs
    have := wordBound_fst_le_maxIdx (invWord w)
    rw [maxIdx_invWord] at this; omega
  · unfold allocLNRank allocMaxTs
    have := wordBound_fst_le_maxIdx u; omega

/-- Maximum generator index present across all node `fanPt`s and wire weights of a word-based `AlgNet`. -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

private theorem listMaxNat_mem {xs : List Nat} {a : Nat} (ha : a ∈ xs) : a ≤ listMaxNat xs := by
  induction xs with
  | nil => cases ha
  | cons x tl ih =>
    simp only [listMaxNat]
    rcases List.mem_cons.mp ha with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

private theorem listMaxNat_le_iff {xs : List Nat} {B : Nat} :
    listMaxNat xs ≤ B ↔ ∀ a ∈ xs, a ≤ B := by
  induction xs with
  | nil => simp [listMaxNat]
  | cons x tl ih =>
    simp only [listMaxNat, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

def stackNetMaxIdx {A : NetAlg} (getW : A.W → List Letter) (getP : A.P → List Letter) (net : AlgNet A) : Nat :=
  max (listMaxNat (net.nodes.map fun nd => maxIdx (getP nd.fanPt)))
      (listMaxNat (net.wires.map fun e => maxIdx (getW e.weight)))

private theorem stackNetMaxIdx_le_iff {A : NetAlg} {getW : A.W → List Letter} {getP : A.P → List Letter}
    {net : AlgNet A} {B : Nat} :
    stackNetMaxIdx getW getP net ≤ B ↔
      (∀ nd ∈ net.nodes, maxIdx (getP nd.fanPt) ≤ B) ∧
      (∀ e ∈ net.wires, maxIdx (getW e.weight) ≤ B) := by
  unfold stackNetMaxIdx
  rw [Nat.max_le, listMaxNat_le_iff, listMaxNat_le_iff]
  constructor
  · rintro ⟨hn, hw⟩
    exact ⟨fun nd hnd => hn _ (List.mem_map.mpr ⟨nd, hnd, rfl⟩),
           fun e he => hw _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
  · rintro ⟨hn, hw⟩
    refine ⟨?_, ?_⟩
    · intro a ha; obtain ⟨nd, hnd, rfl⟩ := List.mem_map.mp ha; exact hn nd hnd
    · intro a ha; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hw e he

private theorem maxIdx_shiftWord (k : Nat) : maxIdx (shiftWord k) ≤ 1 := by
  induction k with
  | zero => simp [shiftWord, maxIdx]
  | succ m ih =>
    unfold shiftWord at ih ⊢; rw [List.replicate_succ]
    simp only [maxIdx, Letter.idx]; omega

/-- Generic word-algebra max-index invariant covering BOTH `rankReuseStackAlg` and `maxTsStackAlg`! -/
private theorem wordAlg_translate_maxIdx_le_one {A : NetAlg}
    (getW : A.W → List Letter) (getP : A.P → List Letter)
    (hIdW : getW A.idW = [])
    (hInitP : getP A.initPt = [])
    (hShift : ∀ k, getW (A.shiftW k) = shiftWord k)
    (ct : ClosedTerm) :
    stackNetMaxIdx getW getP (translateAlg A ct) ≤ 1 := by
  let hStInv : AlgCompileState A → Prop := fun st =>
    (∀ nd ∈ st.nodes, maxIdx (getP nd.fanPt) ≤ 1) ∧
    (∀ e ∈ st.wires, maxIdx (getW e.weight) ≤ 1)
  have hAddN : ∀ st tag fid rk, hStInv st → hStInv (st.addNode tag fid rk).1 := by
    intro st tag fid rk ⟨hn, hw⟩
    refine ⟨fun nd hnd => ?_, hw⟩
    rcases List.mem_cons.mp hnd with rfl | hm
    · change maxIdx (getP A.initPt) ≤ 1; rw [hInitP]; simp [maxIdx]
    · exact hn nd hm
  have hAddW : ∀ st src dst w, hStInv st → maxIdx (getW w) ≤ 1 → hStInv (st.addWire src dst w) := by
    intro st src dst w ⟨hn, hw⟩ hw1
    refine ⟨hn, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hm; exact hw1; exact hw e hm
  have hIdLe : maxIdx (getW A.idW) ≤ 1 := by rw [hIdW]; simp [maxIdx]
  have hShLe : ∀ k, maxIdx (getW (A.shiftW k)) ≤ 1 := fun k => by
    rw [hShift k]; exact maxIdx_shiftWord k
  have hWireUses : ∀ src uses st, hStInv st → hStInv (wireVarUsesAlg src uses st) := by
    intro src uses; induction uses generalizing src with
    | nil =>
      intro st hst; unfold wireVarUsesAlg
      exact hAddW _ _ _ _ (hAddN st _ _ _ hst) hIdLe
    | cons u rest ih =>
      intro st hst; rcases u with ⟨ep1, k1⟩
      cases rest with
      | nil => unfold wireVarUsesAlg; exact hAddW st src ep1 _ hst (hShLe k1)
      | cons u2 rest2 =>
        unfold wireVarUsesAlg
        exact ih _ _ (hAddW _ _ _ _ (hAddW _ _ _ _ (hAddN st _ _ _ hst) hIdLe) (hShLe k1))
  have hComp : ∀ t st, hStInv st →
      let r := compileAlgRec t st
      (match r.1 with | .port _ w => maxIdx (getW w) ≤ 1 | .var _ => True) ∧ hStInv r.2.2 := by
    intro t; induction t with
    | var k => intro st hst; exact ⟨trivial, hst⟩
    | lam body ih =>
      intro st hst; unfold compileAlgRec
      obtain ⟨hpl, hst2⟩ := ih _ (hAddN st _ _ _ hst)
      dsimp only at hpl hst2 ⊢
      have hst3 : hStInv (match (compileAlgRec body (st.addNode (.posTag .lam) 0 []).1).1 with
          | .port ep w => ((compileAlgRec body (st.addNode (.posTag .lam) 0 []).1).2.1,
              (compileAlgRec body (st.addNode (.posTag .lam) 0 []).1).2.2.addWire ep (.node (st.addNode (.posTag .lam) 0 []).2 .p2) w)
          | .var k => ((k, .node (st.addNode (.posTag .lam) 0 []).2 .p2, 0) :: (compileAlgRec body (st.addNode (.posTag .lam) 0 []).1).2.1,
              (compileAlgRec body (st.addNode (.posTag .lam) 0 []).1).2.2)).2 := by
        cases h : (compileAlgRec body (st.addNode (.posTag .lam) 0 []).1).1 <;> rw [h] at hpl
        · exact hAddW _ _ _ _ hst2 hpl
        · exact hst2
      exact ⟨hIdLe, hWireUses _ _ _ hst3⟩
    | app fn arg ihFn ihArg =>
      intro st hst; unfold compileAlgRec
      obtain ⟨hplF, hst2⟩ := ihFn _ (hAddN st _ _ _ hst)
      obtain ⟨hplA, hst3⟩ := ihArg _ hst2
      dsimp only at hplF hst2 hplA hst3 ⊢
      have hst4 : hStInv (match (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).1 with
          | .port ep w => ((compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.1,
              (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.2.addWire ep (.node (st.addNode (.negTag .app) 0 []).2 .p0) w)
          | .var k => ((k, .node (st.addNode (.negTag .app) 0 []).2 .p0, 0) :: (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.1,
              (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.2)).2 := by
        cases h : (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).1 <;> rw [h] at hplF
        · exact hAddW _ _ _ _ hst3 hplF
        · exact hst3
      have hst5 : hStInv (match (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).1 with
          | .port ep w => ((compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.1,
              (match (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).1 with
                | .port ep w => ((compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.1,
                    (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.2.addWire ep (.node (st.addNode (.negTag .app) 0 []).2 .p0) w)
                | .var k => ((k, .node (st.addNode (.negTag .app) 0 []).2 .p0, 0) :: (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.1,
                    (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.2)).2.addWire ep (.node (st.addNode (.negTag .app) 0 []).2 .p1) w)
          | .var k => ((k, .node (st.addNode (.negTag .app) 0 []).2 .p1, 0) :: (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.1,
              (match (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).1 with
                | .port ep w => ((compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.1,
                    (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.2.addWire ep (.node (st.addNode (.negTag .app) 0 []).2 .p0) w)
                | .var k => ((k, .node (st.addNode (.negTag .app) 0 []).2 .p0, 0) :: (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.1,
                    (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).2.2)).2)).2 := by
        cases h : (compileAlgRec arg (compileAlgRec fn (st.addNode (.negTag .app) 0 []).1).2.2).1 <;> rw [h] at hplA
        · exact hAddW _ _ _ _ hst4 hplA
        · exact hst4
      exact ⟨hIdLe, hst5⟩
  obtain ⟨hpl, hstF⟩ := hComp ct.term ⟨[], [], 0, 1⟩ (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h))
  apply stackNetMaxIdx_le_iff.mpr
  unfold translateAlg; dsimp only
  cases h : (compileAlgRec (A := A) ct.term ⟨[], [], 0, 1⟩).1 <;> rw [h] at hpl
  · exact hAddW _ _ _ _ hstF hpl
  · exact hstF

private theorem wordAlg_step_maxIdx_succ {A : NetAlg}
    (getW : A.W → List Letter) (getP : A.P → List Letter)
    (hIdW : getW A.idW = [])
    (hCompW : ∀ u v, getW (A.compW u v) = getW u ++ getW v)
    (hInvW : ∀ u, getW (A.invW u) = invWord (getW u))
    (hInitP : getP A.initPt = [])
    (hActP : ∀ w p, getP (A.actPt w p) = getP p ++ getW w)
    (hInvActP : ∀ w p, getP (A.invActPt w p) = getP p ++ invWord (getW w))
    (hBetaLe : ∀ ev w, maxIdx (getW (A.betaBridge ev w)) ≤ maxIdx (getW w) + 1)
    (hLnLe : ∀ w p, maxIdx (getP (A.lnPt w p)) ≤ max (maxIdx (getP p)) (maxIdx (getW w)) + 1)
    (net : AlgNet A) (uid vid : Nat) :
    stackNetMaxIdx getW getP (stepAlgNet net uid vid).1 ≤
      stackNetMaxIdx getW getP net + 1 := by
  let M := stackNetMaxIdx getW getP net
  have hM := stackNetMaxIdx_le_iff.mp (Nat.le_refl M)
  have hId0 : maxIdx (getW A.idW) = 0 := by rw [hIdW]; rfl
  have hInit0 : maxIdx (getP A.initPt) = 0 := by rw [hInitP]; rfl
  have hContractOne : ∀ sid (ws : List (AlgWire A)),
      (∀ e ∈ ws, maxIdx (getW e.weight) ≤ M + 1) →
      ∀ e ∈ contractOneSocket sid ws, maxIdx (getW e.weight) ≤ M + 1 := by
    intro sid ws hws e he
    unfold contractOneSocket at he; dsimp only at he
    cases hinc : ws.find? (fun w => w.dst == .sock sid) with
    | none => rw [hinc] at he; exact hws e (List.mem_filter.mp he).1
    | some e1 =>
      rw [hinc] at he
      cases hout : ws.find? (fun w => w.src == .sock sid) with
      | none => rw [hout] at he; exact hws e (List.mem_filter.mp he).1
      | some e2 =>
        rw [hout] at he; dsimp only at he
        split at he
        · exact hws e (List.mem_filter.mp he).1
        · rcases List.mem_cons.mp he with rfl | hr
          · dsimp only; rw [hCompW, maxIdx_append]
            have h1 := hws e1 (list_find?_mem_pred hinc).1
            have h2 := hws e2 (list_find?_mem_pred hout).1
            omega
          · exact hws e (List.mem_filter.mp hr).1
  have hContract4 : ∀ (ws : List (AlgWire A)),
      (∀ e ∈ ws, maxIdx (getW e.weight) ≤ M + 1) →
      ∀ e ∈ contractSockets4 ws, maxIdx (getW e.weight) ≤ M + 1 :=
    fun ws h => hContractOne 3 _ (hContractOne 2 _ (hContractOne 1 _ (hContractOne 0 ws h)))
  apply stackNetMaxIdx_le_iff.mpr
  unfold stepAlgNet; dsimp only
  suffices hSt1 : (∀ nd ∈ (stepStage1 net uid vid).1.nodes, maxIdx (getP nd.fanPt) ≤ M + 1) ∧
      (∀ e ∈ (stepStage1 net uid vid).1.wires, maxIdx (getW e.weight) ≤ M + 1) by
    exact ⟨hSt1.1, hContract4 _ hSt1.2⟩
  unfold stepStage1
  cases hfu : findAlgNode net.nodes uid with
  | none => exact ⟨fun nd h => Nat.le_succ_of_le (hM.1 nd h), fun e h => Nat.le_succ_of_le (hM.2 e h)⟩
  | some u =>
    cases hfv : findAlgNode net.nodes vid with
    | none => exact ⟨fun nd h => Nat.le_succ_of_le (hM.1 nd h), fun e h => Nat.le_succ_of_le (hM.2 e h)⟩
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact ⟨fun nd h => Nat.le_succ_of_le (hM.1 nd h), fun e h => Nat.le_succ_of_le (hM.2 e h)⟩
      | some em =>
        dsimp only
        have huM : maxIdx (getP u.fanPt) ≤ M := hM.1 u (list_find?_mem_pred hfu).1
        have hvM : maxIdx (getP v.fanPt) ≤ M := hM.1 v (list_find?_mem_pred hfv).1
        have hemM : maxIdx (getW em.weight) ≤ M := hM.2 em (list_find?_mem_pred hfm).1
        have hbn : ∀ nd ∈ removeAlgNodes uid vid net.nodes, maxIdx (getP nd.fanPt) ≤ M + 1 :=
          fun nd h => Nat.le_succ_of_le (hM.1 nd (List.mem_filter.mp h).1)
        have hbw : ∀ e ∈ remapWires (detachAux4 uid vid) (removeMainWire uid vid net.wires), maxIdx (getW e.weight) ≤ M + 1 := by
          intro e he; obtain ⟨e0, h0, rfl⟩ := List.mem_map.mp he
          exact Nat.le_succ_of_le (hM.2 e0 (List.mem_filter.mp h0).1)
        have hActM : maxIdx (getP (A.actPt em.weight u.fanPt)) ≤ M + 1 := by
          rw [hActP, maxIdx_append]; omega
        have hInvActM : maxIdx (getP (A.invActPt em.weight v.fanPt)) ≤ M + 1 := by
          rw [hInvActP, maxIdx_append, maxIdx_invWord]; omega
        cases huTag : u.tag with
        | negTag _ => exact ⟨fun nd h => Nat.le_succ_of_le (hM.1 nd h), fun e h => Nat.le_succ_of_le (hM.2 e h)⟩
        | posTag pt =>
          cases hvTag : v.tag with
          | posTag p2 => cases pt <;> cases p2 <;> exact ⟨fun nd h => Nat.le_succ_of_le (hM.1 nd h), fun e h => Nat.le_succ_of_le (hM.2 e h)⟩
          | negTag nt =>
            cases pt <;> cases nt
            all_goals try exact ⟨fun nd h => Nat.le_succ_of_le (hM.1 nd h), fun e h => Nat.le_succ_of_le (hM.2 e h)⟩
            · -- `lam, app`
              refine ⟨hbn, fun e he => ?_⟩
              rcases List.mem_cons.mp he with rfl | h1
              · dsimp only; rw [hInvW, maxIdx_invWord]
                exact Nat.le_trans (hBetaLe net.eventClock em.weight) (by omega)
              rcases List.mem_cons.mp h1 with rfl | h2
              · exact Nat.le_trans (hBetaLe net.eventClock em.weight) (by omega)
              · exact hbw e h2
            · -- `lam, eraNeg`
              refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
              · rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbn nd h2
              · rcases List.mem_cons.mp he with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbw e h2
            · -- `lam, dupNeg`
              have hLnM : maxIdx (getP (A.lnPt em.weight v.fanPt)) ≤ M + 1 :=
                Nat.le_trans (hLnLe em.weight v.fanPt) (by omega)
              refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
              · rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · exact hLnM
                rcases List.mem_cons.mp h3 with rfl | h4; · exact hLnM
                exact hbn nd h4
              · rcases List.mem_cons.mp he with rfl | h1; · exact Nat.le_succ_of_le hemM
                rcases List.mem_cons.mp h1 with rfl | h2; · exact Nat.le_succ_of_le hemM
                rcases List.mem_cons.mp h2 with rfl | h3; · dsimp only; omega
                rcases List.mem_cons.mp h3 with rfl | h4; · dsimp only; omega
                rcases List.mem_cons.mp h4 with rfl | h5; · dsimp only; omega
                rcases List.mem_cons.mp h5 with rfl | h6; · dsimp only; omega
                rcases List.mem_cons.mp h6 with rfl | h7; · dsimp only; omega
                rcases List.mem_cons.mp h7 with rfl | h8; · dsimp only; omega
                exact hbw e h8
            · -- `eraPos, app`
              refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
              · rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbn nd h2
              · rcases List.mem_cons.mp he with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbw e h2
            · -- `eraPos, eraNeg`
              exact ⟨hbn, hbw⟩
            · -- `eraPos, dupNeg`
              refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
              · rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbn nd h2
              · rcases List.mem_cons.mp he with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbw e h2
            · -- `dupPos, app`
              refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
              · rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                rcases List.mem_cons.mp h2 with rfl | h3; · exact hActM
                rcases List.mem_cons.mp h3 with rfl | h4; · exact hActM
                exact hbn nd h4
              · rcases List.mem_cons.mp he with rfl | h1; · exact Nat.le_succ_of_le hemM
                rcases List.mem_cons.mp h1 with rfl | h2; · exact Nat.le_succ_of_le hemM
                rcases List.mem_cons.mp h2 with rfl | h3; · dsimp only; omega
                rcases List.mem_cons.mp h3 with rfl | h4; · dsimp only; omega
                rcases List.mem_cons.mp h4 with rfl | h5; · dsimp only; omega
                rcases List.mem_cons.mp h5 with rfl | h6; · dsimp only; omega
                rcases List.mem_cons.mp h6 with rfl | h7; · dsimp only; omega
                rcases List.mem_cons.mp h7 with rfl | h8; · dsimp only; omega
                exact hbw e h8
            · -- `dupPos, eraNeg`
              refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
              · rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbn nd h2
              · rcases List.mem_cons.mp he with rfl | h1; · dsimp only; omega
                rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                exact hbw e h2
            · -- `dupPos, dupNeg`
              dsimp only
              cases A.cmpPt (A.actPt em.weight u.fanPt) v.fanPt
              · -- `lt`
                refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
                · rcases List.mem_cons.mp hnd with rfl | h1; · exact hInvActM
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact hInvActM
                  rcases List.mem_cons.mp h2 with rfl | h3; · exact hActM
                  rcases List.mem_cons.mp h3 with rfl | h4; · exact hActM
                  exact hbn nd h4
                · rcases List.mem_cons.mp he with rfl | h1; · dsimp only; omega
                  rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                  rcases List.mem_cons.mp h2 with rfl | h3; · dsimp only; omega
                  rcases List.mem_cons.mp h3 with rfl | h4; · dsimp only; omega
                  rcases List.mem_cons.mp h4 with rfl | h5; · exact Nat.le_succ_of_le hemM
                  rcases List.mem_cons.mp h5 with rfl | h6; · exact Nat.le_succ_of_le hemM
                  rcases List.mem_cons.mp h6 with rfl | h7; · exact Nat.le_succ_of_le hemM
                  rcases List.mem_cons.mp h7 with rfl | h8; · exact Nat.le_succ_of_le hemM
                  exact hbw e h8
              · -- `eq`
                refine ⟨hbn, fun e he => ?_⟩
                rcases List.mem_cons.mp he with rfl | h1; · exact Nat.le_succ_of_le hemM
                rcases List.mem_cons.mp h1 with rfl | h2; · exact Nat.le_succ_of_le hemM
                exact hbw e h2
              · -- `gt`
                refine ⟨fun nd hnd => ?_, fun e he => ?_⟩
                · rcases List.mem_cons.mp hnd with rfl | h1; · exact hInvActM
                  rcases List.mem_cons.mp h1 with rfl | h2; · exact hInvActM
                  rcases List.mem_cons.mp h2 with rfl | h3; · exact hActM
                  rcases List.mem_cons.mp h3 with rfl | h4; · exact hActM
                  exact hbn nd h4
                · rcases List.mem_cons.mp he with rfl | h1; · dsimp only; omega
                  rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                  rcases List.mem_cons.mp h2 with rfl | h3; · dsimp only; omega
                  rcases List.mem_cons.mp h3 with rfl | h4; · dsimp only; omega
                  rcases List.mem_cons.mp h4 with rfl | h5; · exact Nat.le_succ_of_le hemM
                  rcases List.mem_cons.mp h5 with rfl | h6; · exact Nat.le_succ_of_le hemM
                  rcases List.mem_cons.mp h6 with rfl | h7; · exact Nat.le_succ_of_le hemM
                  rcases List.mem_cons.mp h7 with rfl | h8; · exact Nat.le_succ_of_le hemM
                  exact hbw e h8

/-- **`[机证]` Exact Linear Alphabet Bound on Concrete `OpNet`**:
    Starting from ANY closed UTLC term `ct` and executing ANY `u = sched.length` reduction steps,
    the maximum generator index `d` in BOTH `rankReuseStackAlg` and `maxTsStackAlg` satisfies `d ≤ 1 + u`! -/
theorem theorem_runAlgSched_alphabet_linear_bound (ct : ClosedTerm) (sched : List (Nat × Nat)) :
    stackNetMaxIdx id id (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1 ≤ 1 + sched.length ∧
    stackNetMaxIdx id id (runAlgSched (translateAlg maxTsStackAlg ct) sched).1 ≤ 1 + sched.length := by
  have hRankStep : ∀ (net : AlgNet rankReuseStackAlg) uid vid,
      stackNetMaxIdx id id (stepAlgNet net uid vid).1 ≤ stackNetMaxIdx id id net + 1 :=
    fun net uid vid => wordAlg_step_maxIdx_succ (A := rankReuseStackAlg) id id rfl (fun _ _ => rfl) (fun _ => rfl)
      rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ w => by
        dsimp only [rankReuseStackAlg, id, maxIdx, Letter.idx]
        have := (theorem_rank_dominates_maxTs_alloc w w).1
        unfold allocMaxTs at this; omega)
      (fun w p => by
        let w' : List Letter := w; let p' : List Letter := p
        change maxIdx ((p' ++ invWord w') ++ [Letter.neg (allocLNRank (p' ++ invWord w'))]) ≤
          max (maxIdx p') (maxIdx w') + 1
        have h1 : maxIdx ((p' ++ invWord w') ++ [Letter.neg (allocLNRank (p' ++ invWord w'))]) =
            max (maxIdx (p' ++ invWord w')) (allocLNRank (p' ++ invWord w')) := by
          rw [maxIdx_append]; simp [maxIdx, Letter.idx]
        rw [h1]
        have h2 := (theorem_rank_dominates_maxTs_alloc w' (p' ++ invWord w')).2
        unfold allocMaxTs at h2
        rw [maxIdx_append, maxIdx_invWord] at h2 ⊢; omega)
      net uid vid
  have hMaxStep : ∀ (net : AlgNet maxTsStackAlg) uid vid,
      stackNetMaxIdx id id (stepAlgNet net uid vid).1 ≤ stackNetMaxIdx id id net + 1 :=
    fun net uid vid => wordAlg_step_maxIdx_succ (A := maxTsStackAlg) id id rfl (fun _ _ => rfl) (fun _ => rfl)
      rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ w => by dsimp only [maxTsStackAlg, id, maxIdx, Letter.idx, allocMaxTs]; omega)
      (fun w p => by
        let w' : List Letter := w; let p' : List Letter := p
        change maxIdx ((p' ++ invWord w') ++ [Letter.neg (allocMaxTs (p' ++ invWord w'))]) ≤
          max (maxIdx p') (maxIdx w') + 1
        have h1 : maxIdx ((p' ++ invWord w') ++ [Letter.neg (allocMaxTs (p' ++ invWord w'))]) =
            max (maxIdx (p' ++ invWord w')) (allocMaxTs (p' ++ invWord w')) := by
          rw [maxIdx_append]; simp [maxIdx, Letter.idx]
        rw [h1]; unfold allocMaxTs; rw [maxIdx_append, maxIdx_invWord]; omega)
      net uid vid
  have hIter : ∀ (A : NetAlg) (getW : A.W → List Letter) (getP : A.P → List Letter)
      (hStep : ∀ net u v, stackNetMaxIdx getW getP (stepAlgNet net u v).1 ≤ stackNetMaxIdx getW getP net + 1)
      (sc : List (Nat × Nat)) (net : AlgNet A),
      stackNetMaxIdx getW getP (runAlgSched net sc).1 ≤ stackNetMaxIdx getW getP net + sc.length := by
    intro A getW getP hStep sc
    induction sc with
    | nil => intro net; exact Nat.le_refl _
    | cons p rest ih =>
      intro net; rcases p with ⟨u, v⟩
      unfold runAlgSched; dsimp only
      have h1 := ih (stepAlgNet net u v).1
      have h2 := hStep net u v
      simp only [List.length_cons]; omega
  have hInitR := wordAlg_translate_maxIdx_le_one (A := rankReuseStackAlg) id id rfl rfl (fun _ => rfl) ct
  have hInitM := wordAlg_translate_maxIdx_le_one (A := maxTsStackAlg) id id rfl rfl (fun _ => rfl) ct
  exact ⟨Nat.le_trans (hIter _ id id hRankStep sched (translateAlg rankReuseStackAlg ct)) (by omega),
         Nat.le_trans (hIter _ id id hMaxStep sched (translateAlg maxTsStackAlg ct)) (by omega)⟩

/-- **`[机证]` Exact Concrete `OpNet` Linear Node & Wire Growth Bounds**:
    Every concrete `stepAlgNet` adds at most `+4` nodes and `+8` wires (with `contractSockets4`
    non-increasing wire count), so after `u` steps: `nodes ≤ n0 + 4u`, `wires ≤ w0 + 8u`! -/
private theorem filter_length_le {α : Type} (p : α → Bool) (l : List α) : (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih => simp only [List.filter_cons]; split <;> simp <;> omega

private theorem contractOneSocket_length_le {A : NetAlg} (sid : Nat) (ws : List (AlgWire A)) :
    (contractOneSocket sid ws).length ≤ ws.length := by
  unfold contractOneSocket; dsimp only
  cases hinc : ws.find? (fun e => e.dst == .sock sid) with
  | none => exact filter_length_le _ ws
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == .sock sid) with
    | none => exact filter_length_le _ ws
    | some e2 =>
      dsimp only; split
      · exact filter_length_le _ ws
      · -- `e1 ∈ ws` has `e1.dst = .sock sid`, so `e1` is filtered OUT of `rest`, making `rest.length + 1 ≤ ws.length`!
        obtain ⟨hm1, hp1⟩ := list_find?_mem_pred hinc
        have hlt : (ws.filter fun e => e.src != .sock sid && e.dst != .sock sid).length < ws.length := by
          have hfalse : (e1.src != .sock sid && e1.dst != .sock sid) = false := by
            have hd : e1.dst = .sock sid := beq_iff_eq.mp hp1
            rw [hd]; simp
          clear hinc hout hp1 e2
          induction ws with
          | nil => cases hm1
          | cons a tl ih =>
            simp only [List.filter_cons]
            rcases List.mem_cons.mp hm1 with rfl | htl
            · rw [hfalse]; simp only [List.length_cons]
              exact Nat.lt_succ_of_le (filter_length_le _ tl)
            · have := ih htl
              cases (a.src != .sock sid && a.dst != .sock sid) <;>
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
        simp only [List.length_cons]; omega

theorem theorem_stepAlgNet_size_delta {A : NetAlg} (net : AlgNet A) (uid vid : Nat) :
    (stepAlgNet net uid vid).1.nodes.length ≤ net.nodes.length + 4 ∧
    (stepAlgNet net uid vid).1.wires.length ≤ net.wires.length + 8 := by
  unfold stepAlgNet; dsimp only
  have hc4 : ∀ ws : List (AlgWire A), (contractSockets4 ws).length ≤ ws.length := fun ws =>
    Nat.le_trans (contractOneSocket_length_le 3 _)
      (Nat.le_trans (contractOneSocket_length_le 2 _)
        (Nat.le_trans (contractOneSocket_length_le 1 _) (contractOneSocket_length_le 0 ws)))
  suffices h1 : (stepStage1 net uid vid).1.nodes.length ≤ net.nodes.length + 4 ∧
      (stepStage1 net uid vid).1.wires.length ≤ net.wires.length + 8 by
    exact ⟨h1.1, Nat.le_trans (hc4 _) h1.2⟩
  have hbn : (removeAlgNodes uid vid net.nodes).length ≤ net.nodes.length := filter_length_le _ _
  have hbw : (remapWires (detachAux4 uid vid) (removeMainWire uid vid net.wires)).length ≤ net.wires.length := by
    unfold remapWires; rw [List.length_map]; exact filter_length_le _ _
  unfold stepStage1
  cases hfu : findAlgNode net.nodes uid with
  | none => dsimp only; exact ⟨by omega, by omega⟩
  | some u =>
    cases hfv : findAlgNode net.nodes vid with
    | none => dsimp only; exact ⟨by omega, by omega⟩
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => dsimp only; exact ⟨by omega, by omega⟩
      | some em =>
        rcases u with ⟨_, utag, _, upt, _⟩
        rcases v with ⟨_, vtag, _, vpt, _⟩
        dsimp only
        cases utag with
        | negTag _ => cases vtag <;> (dsimp only; exact ⟨by omega, by omega⟩)
        | posTag pt =>
          cases vtag with
          | posTag p2 => cases pt <;> cases p2 <;> (dsimp only; exact ⟨by omega, by omega⟩)
          | negTag nt =>
            cases pt <;> cases nt
            all_goals try (dsimp only; exact ⟨by (try simp only [List.length_cons]); omega, by (try simp only [List.length_cons]); omega⟩)
            · simp only
              cases A.cmpPt (A.actPt em.weight upt) vpt <;>
                exact ⟨by (try simp only [List.length_cons]); omega, by (try simp only [List.length_cons]); omega⟩

theorem theorem_runAlgSched_size_linear {A : NetAlg} (net : AlgNet A) (sched : List (Nat × Nat)) :
    (runAlgSched net sched).1.nodes.length ≤ net.nodes.length + 4 * sched.length ∧
    (runAlgSched net sched).1.wires.length ≤ net.wires.length + 8 * sched.length := by
  induction sched generalizing net with
  | nil => exact ⟨by simp [runAlgSched], by simp [runAlgSched]⟩
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    unfold runAlgSched; dsimp only
    have h1 := ih (stepAlgNet net u v).1
    have h2 := theorem_stepAlgNet_size_delta net u v
    simp only [List.length_cons]; omega


/-! ### Section 6C: Exact RangeTable `W_ext_reuse` / `V_dag` Width Decompositions (`[机证]`) -/

/-- A single RangeTable record `(p, lo, hi, q, vTurns)` over boundary alphabet `{0..d, ∞}` (represented as `< d + 2`). -/
structure RangeRec where
  p      : List Nat
  lo     : Nat
  hi     : Nat
  q      : List Nat
  vTurns : Nat
  deriving DecidableEq, Repr

abbrev RangeTable := List RangeRec

/-- Deduplicate a list with decidable equality (preserving order of last occurrences). -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

private theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a tl ih =>
    simp only [dedupList]
    by_cases hm : a ∈ tl
    · rw [if_pos hm, ih, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hm) id⟩
    · rw [if_neg hm, List.mem_cons, List.mem_cons, ih]

private theorem dedupList_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    simp only [dedupList]; split <;> simp <;> omega

private inductive NoDupList {α : Type} : List α → Prop where
  | nil : NoDupList []
  | cons {a : α} {l : List α} : a ∉ l → NoDupList l → NoDupList (a :: l)

private theorem dedupList_noDup {α : Type} [DecidableEq α] (l : List α) : NoDupList (dedupList l) := by
  induction l with
  | nil => exact .nil
  | cons a tl ih =>
    simp only [dedupList]
    by_cases hm : a ∈ tl
    · rw [if_pos hm]; exact ih
    · rw [if_neg hm]; exact .cons (fun h => hm (mem_dedupList.mp h)) ih

private theorem noDupList_filter {α : Type} {p : α → Bool} {l : List α} (h : NoDupList l) :
    NoDupList (l.filter p) := by
  induction h with
  | nil => exact .nil
  | cons hna _ ih =>
    simp only [List.filter_cons]
    split
    · exact .cons (fun hm => hna (List.mem_filter.mp hm).1) ih
    · exact ih

private theorem noDupList_map_inj {α β : Type} {f : α → β} {l : List α}
    (h : NoDupList (l.map f)) : NoDupList l := by
  induction l with
  | nil => exact .nil
  | cons a tl ih =>
    cases h with
    | cons hna htl =>
      exact .cons (fun hm => hna (List.mem_map.mpr ⟨a, hm, rfl⟩)) (ih htl)

private theorem noDup_nat_lt_length_le : ∀ (M : Nat) (l : List Nat),
    NoDupList l → (∀ x ∈ l, x < M) → l.length ≤ M := by
  intro M; induction M with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => exact Nat.le_refl 0
    | cons a _ => exact False.elim (Nat.not_lt_zero a (hlt a (List.Mem.head _)))
  | succ m ih =>
    intro l hnd hlt
    let l' := l.filter (fun x => x != m)
    have hnd' : NoDupList l' := noDupList_filter hnd
    have hlt' : ∀ x ∈ l', x < m := by
      intro x hx
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
      have hxm := hlt x hm
      have hne' : x ≠ m := bne_iff_ne.mp hne
      omega
    have hih := ih l' hnd' hlt'
    have hdiff : l.length ≤ l'.length + 1 := by
      dsimp only [l']
      clear hlt hlt' hih hnd' l'
      induction hnd with
      | nil => simp
      | @cons a tl hna hnd_tl ih_tl =>
        simp only [List.filter_cons]
        by_cases ham : a = m
        · subst ham
          have hkeep : tl.filter (fun x => x != a) = tl := by
            clear ih_tl hnd_tl
            induction tl with
            | nil => rfl
            | cons b bs ihb =>
              have hba : b ≠ a := fun h => hna (h ▸ List.Mem.head bs)
              have hna' : a ∉ bs := fun h => hna (List.Mem.tail b h)
              simp only [List.filter_cons, bne_iff_ne.mpr hba, ↓reduceIte, ihb hna']
          simp [hkeep]
        · have hne : (a != m) = true := bne_iff_ne.mpr ham
          rw [hne]; simp only [↓reduceIte, List.length_cons]; omega
    omega

/-- **General Fiber Pigeonhole Theorem (`[机证]`)**:
    If every element `x ∈ l` has a secondary coordinate `g x < M` and `(f x, g x)` is duplicate-free
    across `l`, then `l.length ≤ M * (dedupList (l.map f)).length`! -/
private theorem fiber_pigeonhole_bound {α β : Type} [DecidableEq β]
    (f : α → β) (g : α → Nat) (M : Nat) (l : List α)
    (hnd : NoDupList (l.map fun x => (f x, g x)))
    (hlt : ∀ x ∈ l, g x < M) :
    l.length ≤ M * (dedupList (l.map f)).length := by
  have hfiber : ∀ (k : β), (l.filter fun x => decide (f x = k)).length ≤ M := by
    intro k
    have hnd_g : NoDupList ((l.filter fun x => decide (f x = k)).map g) := by
      clear hlt
      induction l with
      | nil => exact .nil
      | cons a tl ih =>
        cases hnd with
        | cons hna htl =>
          simp only [List.filter_cons]
          by_cases hfk : f a = k
          · simp only [hfk, decide_true]
            refine .cons ?_ (ih htl)
            intro hm
            obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hm
            obtain ⟨hbtl, hfb⟩ := List.mem_filter.mp hb
            have hfb' : f b = k := of_decide_eq_true hfb
            exact hna (List.mem_map.mpr ⟨b, hbtl, by dsimp only; rw [hfb', hfk, hgb]⟩)
          · simp only [hfk, decide_false]; exact ih htl
    have hlt_g : ∀ y ∈ (l.filter fun x => decide (f x = k)).map g, y < M := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hlt x (List.mem_filter.mp hx).1
    have hlen := noDup_nat_lt_length_le M _ hnd_g hlt_g
    rwa [List.length_map] at hlen
  have hpart : ∀ (ks : List β) (xs : List α), NoDupList ks →
      (∀ x ∈ xs, f x ∈ ks) →
      (∀ k ∈ ks, (xs.filter fun x => decide (f x = k)).length ≤ M) →
      xs.length ≤ M * ks.length := by
    intro ks; induction ks with
    | nil =>
      intro xs _ hall _
      cases xs with
      | nil => exact Nat.le_refl 0
      | cons a _ => exact False.elim (List.not_mem_nil (hall a (List.Mem.head _)))
    | cons k ktl ih =>
      intro xs hnd_k hall hfib
      cases hnd_k with
      | cons hnk hnd_ktl =>
        let xsK := xs.filter (fun x => decide (f x = k))
        let xsRest := xs.filter (fun x => !decide (f x = k))
        have hsplit : xs.length = xsK.length + xsRest.length := by
          clear ih hnk hnd_ktl hall hfib
          induction xs with
          | nil => rfl
          | cons a tl iha =>
            dsimp only [xsK, xsRest] at iha ⊢
            simp only [List.filter_cons]
            cases decide (f a = k) <;> simp <;> omega
        have hallRest : ∀ x ∈ xsRest, f x ∈ ktl := by
          intro x hx
          obtain ⟨hm, hne⟩ := List.mem_filter.mp hx
          rcases List.mem_cons.mp (hall x hm) with heq | hmem
          · rw [heq] at hne; simp at hne
          · exact hmem
        have hfibRest : ∀ k' ∈ ktl, (xsRest.filter fun x => decide (f x = k')).length ≤ M := by
          intro k' hk'
          have hsub : (xsRest.filter fun x => decide (f x = k')).length ≤ (xs.filter fun x => decide (f x = k')).length := by
            dsimp only [xsRest]
            clear ih hnk hnd_ktl hall hfib hallRest hsplit xsK xsRest
            induction xs with
            | nil => exact Nat.le_refl 0
            | cons a tl iha =>
              simp only [List.filter_cons]
              cases h1 : decide (f a = k) <;> cases h2 : decide (f a = k') <;>
                simp only [h2, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.filter_cons, List.length_cons] <;> omega
          exact Nat.le_trans hsub (hfib k' (List.Mem.tail k hk'))
        have hK := hfib k (List.Mem.head ktl)
        have hR := ih xsRest hnd_ktl hallRest hfibRest
        dsimp only [xsK, xsRest] at hsplit hR
        rw [hsplit, List.length_cons, Nat.mul_succ]; omega
  exact hpart (dedupList (l.map f)) l (dedupList_noDup _)
    (fun x hx => mem_dedupList.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    (fun k _ => hfiber k)

/-- Exact RangeTable metrics matching `wrange_redteam_forensics.py` & `wext_extremal_breaker.py`! -/
def RangeRec.extKey (r : RangeRec) : List Nat × Nat := (r.p, r.lo)
def RangeRec.isRP (r : RangeRec) : Bool := !(r.p.isEmpty && r.q.isEmpty)

def W_range (T : RangeTable) : Nat := T.length
def W_ext (T : RangeTable) : Nat := (dedupList (T.map RangeRec.extKey)).length
def V_dag (T : RangeTable) : Nat := (T.filter RangeRec.isRP).length
def W_ext_rp (T : RangeTable) : Nat := (dedupList ((T.filter RangeRec.isRP).map RangeRec.extKey)).length

/-- Well-formedness of a canonical RangeTable over alphabet `{0..d, ∞}` (size `B = d + 2`):
    all boundary endpoints lie in `0 .. d + 1` and each `(p, lo, hi)` triple appears at most once. -/
structure WFRangeTable (d : Nat) (T : RangeTable) : Prop where
  hLo   : ∀ r ∈ T, r.lo < d + 2
  hHi   : ∀ r ∈ T, r.hi < d + 2
  hUniq : NoDupList (T.map fun r => (r.extKey, r.hi))

/-- **`[机证]` Exact RangeTable Width Bound 1 (`W_ext ≤ W_range ≤ (d + 2) * W_ext`)**! -/
theorem theorem_wrange_le_d_plus_2_mul_wext {d : Nat} {T : RangeTable} (hwf : WFRangeTable d T) :
    W_ext T ≤ W_range T ∧ W_range T ≤ (d + 2) * W_ext T := by
  constructor
  · unfold W_ext W_range
    exact Nat.le_trans (dedupList_length_le _) (by rw [List.length_map]; exact Nat.le_refl _)
  · unfold W_range W_ext
    exact fiber_pigeonhole_bound RangeRec.extKey RangeRec.hi (d + 2) T hwf.hUniq hwf.hHi

private theorem noDupList_map_filter {α β : Type} {f : α → β} {p : α → Bool} {l : List α}
    (h : NoDupList (l.map f)) : NoDupList ((l.filter p).map f) := by
  induction l with
  | nil => exact .nil
  | cons a tl ih =>
    cases h with
    | cons hna htl =>
      simp only [List.filter_cons]
      split
      · simp only [List.map_cons]
        refine .cons ?_ (ih htl)
        intro hm; obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
        exact hna (List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, hfb⟩)
      · exact ih htl

/-- **`[机证]` Exact RangeTable Width Bound 2 (`W_range ≤ (d + 2)^2 + V_dag` AND `V_dag ≤ (d + 2) * W_ext_rp`)**! -/
theorem theorem_wrange_le_Bsq_plus_vdag_and_rp {d : Nat} {T : RangeTable} (hwf : WFRangeTable d T) :
    V_dag T ≤ W_range T ∧
    V_dag T ≤ (d + 2) * W_ext_rp T ∧
    W_range T ≤ (d + 2) * (d + 2) + V_dag T ∧
    W_range T ≤ (d + 2) * (d + 2) + (d + 2) * W_ext_rp T := by
  let rp := T.filter RangeRec.isRP
  let base := T.filter (fun r => !r.isRP)
  have hsplit : T.length = base.length + rp.length := by
    clear hwf
    induction T with
    | nil => rfl
    | cons a tl ih =>
      dsimp only [base, rp] at ih ⊢
      simp only [List.filter_cons]
      cases a.isRP <;> simp <;> omega
  have hV_le_W : V_dag T ≤ W_range T := filter_length_le _ T
  have hV_le_rp : V_dag T ≤ (d + 2) * W_ext_rp T :=
    fiber_pigeonhole_bound RangeRec.extKey RangeRec.hi (d + 2) rp
      (noDupList_map_filter hwf.hUniq) (fun r hr => hwf.hHi r (List.mem_filter.mp hr).1)
  have hBase_le : base.length ≤ (d + 2) * (d + 2) := by
    have h1 := fiber_pigeonhole_bound RangeRec.extKey RangeRec.hi (d + 2) base
      (noDupList_map_filter hwf.hUniq) (fun r hr => hwf.hHi r (List.mem_filter.mp hr).1)
    have hkeys : (dedupList (base.map RangeRec.extKey)).length ≤ d + 2 := by
      have hnd_lo : NoDupList ((dedupList (base.map RangeRec.extKey)).map Prod.snd) := by
        have hndK := dedupList_noDup (base.map RangeRec.extKey)
        have hp_nil : ∀ k ∈ dedupList (base.map RangeRec.extKey), k.1 = [] := by
          intro k hk
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (mem_dedupList.mp hk)
          have hnrp := (List.mem_filter.mp hr).2
          unfold RangeRec.isRP at hnrp
          simp only [Bool.not_not, Bool.and_eq_true] at hnrp
          cases hp : r.p with
          | nil => unfold RangeRec.extKey; exact hp
          | cons _ _ => rw [hp] at hnrp; simp [List.isEmpty] at hnrp
        have hnd_gen : ∀ (ks : List (List Nat × Nat)), NoDupList ks → (∀ k ∈ ks, k.1 = []) →
            NoDupList (ks.map Prod.snd) := by
          intro ks; induction ks with
          | nil => intro _ _; exact .nil
          | cons k ktl ih =>
            intro hnd' hp'
            cases hnd' with
            | cons hnk htl =>
              simp only [List.map_cons]
              refine .cons ?_ (ih htl (fun k' hk' => hp' k' (List.Mem.tail k hk')))
              intro hm
              obtain ⟨k', hk', hsnd⟩ := List.mem_map.mp hm
              have hk1 := hp' k (List.Mem.head ktl)
              have hk'1 := hp' k' (List.Mem.tail k hk')
              have heq : k' = k := by cases k; cases k'; dsimp only at hk1 hk'1 hsnd; rw [hk1, hk'1, hsnd]
              exact hnk (heq ▸ hk')
        exact hnd_gen _ hndK hp_nil
      have hlt_lo : ∀ x ∈ (dedupList (base.map RangeRec.extKey)).map Prod.snd, x < d + 2 := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (mem_dedupList.mp hk)
        exact hwf.hLo r (List.mem_filter.mp hr).1
      have hlen := noDup_nat_lt_length_le (d + 2) _ hnd_lo hlt_lo
      rwa [List.length_map] at hlen
    exact Nat.le_trans h1 (Nat.mul_le_mul_left (d + 2) hkeys)
  refine ⟨hV_le_W, hV_le_rp, ?_, ?_⟩
  · unfold W_range V_dag; dsimp only [rp] at hsplit; omega
  · unfold W_range; unfold V_dag at hV_le_rp; dsimp only [rp] at hsplit; omega

/-- Aggregate multi-node `K_range` / `V_dag_sum` / `sum_W_ext` bounds across any collection of active DAG tables! -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def K_range (Ts : List RangeTable) : Nat := sumList (Ts.map W_range)
def sum_W_ext (Ts : List RangeTable) : Nat := sumList (Ts.map W_ext)
def V_dag_sum (Ts : List RangeTable) : Nat := sumList (Ts.map V_dag)
def sum_W_ext_rp (Ts : List RangeTable) : Nat := sumList (Ts.map W_ext_rp)

/-- **`[机证]` Exact Aggregate DAG Storage Bounds (`K_range ≤ (d+2)*sum_W_ext`, `K_range ≤ G_act*(d+2)^2 + V_dag_sum`)**! -/
theorem theorem_krange_aggregate_bounds {d : Nat} (Ts : List RangeTable)
    (hwf : ∀ T ∈ Ts, WFRangeTable d T) :
    K_range Ts ≤ (d + 2) * sum_W_ext Ts ∧
    K_range Ts ≤ Ts.length * ((d + 2) * (d + 2)) + V_dag_sum Ts ∧
    K_range Ts ≤ Ts.length * ((d + 2) * (d + 2)) + (d + 2) * sum_W_ext_rp Ts := by
  induction Ts with
  | nil => simp [K_range, sum_W_ext, V_dag_sum, sum_W_ext_rp, sumList]
  | cons T rest ih =>
    have hT := hwf T (List.Mem.head rest)
    have hR := ih (fun T' hT' => hwf T' (List.Mem.tail T hT'))
    have h1 := (theorem_wrange_le_d_plus_2_mul_wext hT).2
    have h2 := theorem_wrange_le_Bsq_plus_vdag_and_rp hT
    simp only [K_range, sum_W_ext, V_dag_sum, sum_W_ext_rp, List.map_cons, sumList, List.length_cons] at hR ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul, Nat.mul_add (d + 2) (W_ext_rp T)]; omega

/-! ### Section 6D: Unconditional Single-Hypothesis Boss-1 Bridge (`[机证]`) -/

/-- Exact upper bound on the quadratic RangeTable composition work of `u` OpNet steps
    (at most `8` DAG table compositions per step, each costing `≤ (W_max + 1)^2 * (d + 2)`). -/
def opNetRangeTableWorkBound (u d W_max : Nat) : Nat :=
  8 * u * ((W_max + 1) * (W_max + 1)) * (d + 2)

/-- **PILLAR 2 CAPSTONE — UNCONDITIONAL SINGLE-HYPOTHESIS BOSS-1 BRIDGE (`[机证]`)**:
    For EVERY closed UTLC term `ct : ClosedTerm` and EVERY reduction schedule `sched : List (Nat × Nat)`
    of length `u := sched.length`:
    1. **Unconditional Soundness (`RankReuseSound` DISCHARGED!)**:
       `rankReuseStackAlg` executes with the EXACT SAME `PN` trace and final `TopoNet` as BOTH
       `pureBetaFreeAlg` (`[w]X`) AND `pureNativeBetaAlg` (`wX / [w]X`)!
    2. **Unconditional Linear Alphabet & Net-Size Bounds**:
       `d := stackNetMaxIdx id id finalRank ≤ 1 + u`,
       `finalRank.nodes.length ≤ initNodes + 4 * u`,
       `finalRank.wires.length ≤ initWires + 8 * u`!
    3. **Exact Single-Hypothesis Reduction to `W_ext_reuse` (Equivalently `V_dag_max`)**:
       For ANY trace of well-formed RangeTables `Ts` over alphabet `d ≤ 1 + u` (`G_act := Ts.length`),
       - IF `∀ T ∈ Ts, W_ext T ≤ W_ext_max`, THEN every table has width `W_range T ≤ (u + 3) * W_ext_max`,
         total table storage satisfies `K_range Ts ≤ G_act * ((u + 3) * W_ext_max)`, AND
         total `u`-step RangeTable work is bounded by
         `opNetRangeTableWorkBound u d ((u + 3) * W_ext_max) ≤ 8 * u * (((u + 3) * W_ext_max + 1) ^ 2) * (u + 3)`;
       - IF `∀ T ∈ Ts, V_dag T ≤ V_dag_max`, THEN every table has width `W_range T ≤ (u + 3)^2 + V_dag_max`,
         total table storage satisfies `K_range Ts ≤ G_act * ((u + 3)^2 + V_dag_max)`, AND
         total `u`-step RangeTable work is bounded by
         `opNetRangeTableWorkBound u d ((u + 3)^2 + V_dag_max) ≤ 8 * u * (((u + 3)^2 + V_dag_max + 1) ^ 2) * (u + 3)`!

    Therefore `W_ext_reuse ≤ poly(n + u)` (equivalently `V_dag_max ≤ poly(n + u)`) is NOW THE
    **SOLE REMAINING OPEN HYPOTHESIS** separating concrete `OpNet(u)` from `DetPolyRAM(n + u)`! -/
theorem theorem_boss1_single_hypothesis_bridge (ct : ClosedTerm) (sched : List (Nat × Nat))
    (Ts : List RangeTable) (W_ext_max V_dag_max : Nat)
    (hwf : ∀ T ∈ Ts, WFRangeTable (stackNetMaxIdx id id (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1) T)
    (hExt : ∀ T ∈ Ts, W_ext T ≤ W_ext_max)
    (hVdag : ∀ T ∈ Ts, V_dag T ≤ V_dag_max) :
    let u := sched.length
    let d := stackNetMaxIdx id id (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1
    -- (1) Unconditional `RankReuse` = `Pure-F+` Beta-Free = `Pure-F+` Native Beta soundness:
    ((runAlgSched (translateAlg rankReuseStackAlg ct) sched).2 =
       (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).2 ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.topo =
       (runAlgSched (translateAlg pureBetaFreeAlg ct) sched).1.topo ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).2 =
       (runAlgSched (translateAlg pureNativeBetaAlg ct) sched).2 ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.topo =
       (runAlgSched (translateAlg pureNativeBetaAlg ct) sched).1.topo) ∧
    -- (2) Unconditional linear alphabet & concrete net-size bounds:
    (d ≤ 1 + u ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.nodes.length ≤
       (translateAlg rankReuseStackAlg ct).nodes.length + 4 * u ∧
     (runAlgSched (translateAlg rankReuseStackAlg ct) sched).1.wires.length ≤
       (translateAlg rankReuseStackAlg ct).wires.length + 8 * u) ∧
    -- (3) Exact `W_ext_reuse` → `W_range` / `K_range` / `DetPolyRAM` work bound:
    ((∀ T ∈ Ts, W_range T ≤ (u + 3) * W_ext_max) ∧
     K_range Ts ≤ Ts.length * ((u + 3) * W_ext_max) ∧
     opNetRangeTableWorkBound u d ((u + 3) * W_ext_max) ≤
       8 * u * (((u + 3) * W_ext_max + 1) * ((u + 3) * W_ext_max + 1)) * (u + 3)) ∧
    -- (4) Exact `V_dag_max` → `W_range` / `K_range` / `DetPolyRAM` work bound:
    ((∀ T ∈ Ts, W_range T ≤ (u + 3) * (u + 3) + V_dag_max) ∧
     K_range Ts ≤ Ts.length * ((u + 3) * (u + 3) + V_dag_max) ∧
     opNetRangeTableWorkBound u d ((u + 3) * (u + 3) + V_dag_max) ≤
       8 * u * (((u + 3) * (u + 3) + V_dag_max + 1) * ((u + 3) * (u + 3) + V_dag_max + 1)) * (u + 3)) := by
  intro u d
  have hSound := theorem_opnet_unconditional_onlineRankReuse_sound ct sched
  have hd : d ≤ 1 + u := (theorem_runAlgSched_alphabet_linear_bound ct sched).1
  have hSize := theorem_runAlgSched_size_linear (translateAlg rankReuseStackAlg ct) sched
  have hd2 : d + 2 ≤ u + 3 := by omega
  have hW_ext : ∀ T ∈ Ts, W_range T ≤ (u + 3) * W_ext_max := fun T hT =>
    Nat.le_trans (theorem_wrange_le_d_plus_2_mul_wext (hwf T hT)).2
      (Nat.mul_le_mul hd2 (hExt T hT))
  have hW_vdag : ∀ T ∈ Ts, W_range T ≤ (u + 3) * (u + 3) + V_dag_max := fun T hT => by
    have h1 := (theorem_wrange_le_Bsq_plus_vdag_and_rp (hwf T hT)).2.2.1
    have hsq : (d + 2) * (d + 2) ≤ (u + 3) * (u + 3) := Nat.mul_le_mul hd2 hd2
    have hv := hVdag T hT
    dsimp only [d] at hsq
    omega
  have hSumBound : ∀ (B : Nat) (xs : List RangeTable), (∀ T ∈ xs, W_range T ≤ B) → K_range xs ≤ xs.length * B := by
    intro B xs
    induction xs with
    | nil => intro _; simp [K_range, sumList]
    | cons T rest ih =>
      intro hall
      have h1 := hall T (List.Mem.head rest)
      have h2 := ih (fun T' hT' => hall T' (List.Mem.tail T hT'))
      simp only [K_range, List.map_cons, sumList, List.length_cons] at h2 ⊢
      rw [Nat.succ_mul]; omega
  refine ⟨⟨hSound.1.1, hSound.1.2, hSound.2.1, hSound.2.2⟩,
    ⟨hd, hSize.1, hSize.2⟩,
    ⟨hW_ext, hSumBound _ Ts hW_ext, Nat.mul_le_mul_left _ hd2⟩,
    ⟨hW_vdag, hSumBound _ Ts hW_vdag, Nat.mul_le_mul_left _ hd2⟩⟩

end S8S10.GermsOpNetSoundness
