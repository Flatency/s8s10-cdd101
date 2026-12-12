/-!
# Pure-$F^+$ Lambdascope Total Bijection & SafeRope Soundness
# (`LambdascopeFPlusSoundness.lean` — Module 9)

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of Sprint 15D's
Pure-$F^+$ Lambdascope complemented dyadic-point model (`gc_safe_rope_lambdascope.py`):

1. **Complemented Dyadic-Point Model $\Psi(s, \text{stk} \cdot 1^\infty) \in \mathbb{Q}_{>0}$:**
   - Exact dyadic rational type `DyadicQ` (`num / 2^exp`) with rational equality `DyadicQ.eq`
     and strict order `DyadicQ.lt` (zero `Mathlib` dependencies).
   - Canonical trailing-`true`-stripped points `CanonPoint` with `stripOnes`, proving
     `psi_normalize` and exact injectivity `psi_injective`.
2. **Total Bijection `bshift` & Exact Thompson-$F$ Semantics:**
   - `evalBShift : BShiftOp → CanonPoint → CanonPoint` is **total** (no `Option.none`!),
     bijective with `bshiftInv op = ⟨op.m, -op.k⟩` (`evalBShift_inv_right`, `evalBShift_inv_left`),
     satisfies the exact Thompson-$F$ piecewise-linear formula (`evalStepFwd_psi_formula`),
     and matches the O(1) `leadZeros` / `replicate` fast implementation
     (`evalBShiftFastFwd_eq_iter`, `evalBShiftFastBwd_eq_iter`).
3. **Exact Strict Order-Preservation:**
   - `evalBShift_lt_iff` and `evalLSRope_lt_iff`: every `bshift` and every 5-kind `LSRope`
     strictly preserves the dyadic rational order on $\Psi$.
4. **Total `_push_shift` Commutation & Coalescing Laws (Zero Croissants, Zero Branch B):**
   - `bshift_coalesce`: same-site merging and opposite-direction cancellation for ALL `k1 k2 : Int`.
   - `thompson_F_relation`: defining relation `f_{m1} (f_{m2} x) = f_{m2+1} (f_{m1} x)` for `m1 < m2`.
   - `push_shift_commute_lt` & `push_shift_commute_gt`: total disjoint head-on commutation.
5. **5-Kind `LSRope` (`id | bshift | cat | rev | lift`) & `lift(child, d)` Equivariance:**
   - `evalLSRope_rev_inv_right` / `evalLSRope_rev_inv_left`: total exact inverse cancellation.
   - `evalLSRope_lift_equivariant`, `evalLSRope_lift_below`, `evalLSRope_lift_bshift`,
     `evalLSRope_lift_cat`, `evalLSRope_lift_rev`, `evalLSRope_lift_lift`.
6. **Universal `beta` Dichotomy Theorem (Sprint 15D):**
   - `lift_del0_commute`: for any `r` satisfying `FixesSlotZero (evalLSRope r)`,
     `cat (lift r 1) del0` and `cat del0 r` have identical total semantics.
   - `universal_beta_dichotomy` & `universal_beta_dichotomy_syntactic`: for any minimal Ore pair
     `(L, R)` (`PushOnly L`, `PullOnly R`, `FixesSlotZero (evalLSRope L) ∨ FixesSlotZero (evalLSRope R)`),
     evaluating `w = cat L R` at `(0, [])` decides in $O(1)$ whether
     `cat (cat (lift L 1) del0) R` equals `cat del0 w` (slot `= 0`) or `cat (lift w 1) del0`
     (slot `≥ 1`)!
-/

namespace S8S10.LambdascopeFPlus

/-! ## 1. Exact Dyadic Rationals `DyadicQ` -/

/-- Exact dyadic rational `num / 2^exp` (`Init`-only `Nat` arithmetic). -/
structure DyadicQ where
  num : Nat
  exp : Nat
  deriving Repr, DecidableEq

/-- Exact rational equality `a.num / 2^a.exp = b.num / 2^b.exp`. -/
def DyadicQ.eq (a b : DyadicQ) : Prop :=
  a.num * 2 ^ b.exp = b.num * 2 ^ a.exp

/-- Exact rational strict order `a.num / 2^a.exp < b.num / 2^b.exp`. -/
def DyadicQ.lt (a b : DyadicQ) : Prop :=
  a.num * 2 ^ b.exp < b.num * 2 ^ a.exp

/-- Exact rational non-strict order `a.num / 2^a.exp ≤ b.num / 2^b.exp`. -/
def DyadicQ.le (a b : DyadicQ) : Prop :=
  a.num * 2 ^ b.exp ≤ b.num * 2 ^ a.exp

theorem pow2_pos (e : Nat) : 0 < 2 ^ e :=
  Nat.pow_pos (by decide : 0 < 2)

theorem DyadicQ.eq_refl (a : DyadicQ) : a.eq a := rfl

theorem DyadicQ.eq_symm {a b : DyadicQ} (h : a.eq b) : b.eq a := h.symm

theorem DyadicQ.eq_trans {a b c : DyadicQ} (hab : a.eq b) (hbc : b.eq c) : a.eq c := by
  unfold DyadicQ.eq at *
  have hmul : a.num * 2 ^ c.exp * 2 ^ b.exp = c.num * 2 ^ a.exp * 2 ^ b.exp := by
    calc a.num * 2 ^ c.exp * 2 ^ b.exp
        = (a.num * 2 ^ b.exp) * 2 ^ c.exp := by ac_rfl
      _ = (b.num * 2 ^ a.exp) * 2 ^ c.exp := by rw [hab]
      _ = (b.num * 2 ^ c.exp) * 2 ^ a.exp := by ac_rfl
      _ = (c.num * 2 ^ b.exp) * 2 ^ a.exp := by rw [hbc]
      _ = c.num * 2 ^ a.exp * 2 ^ b.exp := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (pow2_pos b.exp) hmul

theorem DyadicQ.lt_irrefl (a : DyadicQ) : ¬ a.lt a := Nat.lt_irrefl _

theorem DyadicQ.lt_asymm {a b : DyadicQ} (h : a.lt b) : ¬ b.lt a := Nat.not_lt_of_gt h

theorem DyadicQ.lt_trans {a b c : DyadicQ} (hab : a.lt b) (hbc : b.lt c) : a.lt c := by
  unfold DyadicQ.lt at *
  have h1 : a.num * 2 ^ b.exp * 2 ^ c.exp < b.num * 2 ^ a.exp * 2 ^ c.exp :=
    Nat.mul_lt_mul_of_pos_right hab (pow2_pos c.exp)
  have h2 : b.num * 2 ^ c.exp * 2 ^ a.exp < c.num * 2 ^ b.exp * 2 ^ a.exp :=
    Nat.mul_lt_mul_of_pos_right hbc (pow2_pos a.exp)
  have heq1 : b.num * 2 ^ a.exp * 2 ^ c.exp = b.num * 2 ^ c.exp * 2 ^ a.exp := by ac_rfl
  have h3 : a.num * 2 ^ c.exp * 2 ^ b.exp < c.num * 2 ^ a.exp * 2 ^ b.exp := by
    have : a.num * 2 ^ b.exp * 2 ^ c.exp < c.num * 2 ^ b.exp * 2 ^ a.exp :=
      Nat.lt_trans h1 (heq1 ▸ h2)
    have hl : a.num * 2 ^ c.exp * 2 ^ b.exp = a.num * 2 ^ b.exp * 2 ^ c.exp := by ac_rfl
    have hr : c.num * 2 ^ a.exp * 2 ^ b.exp = c.num * 2 ^ b.exp * 2 ^ a.exp := by ac_rfl
    rw [hl, hr]; exact this
  exact Nat.lt_of_mul_lt_mul_right h3

theorem DyadicQ.lt_trichotomy (a b : DyadicQ) : a.lt b ∨ a.eq b ∨ b.lt a := by
  unfold DyadicQ.lt DyadicQ.eq
  omega

theorem DyadicQ.lt_congr {a a' b b' : DyadicQ} (ha : a.eq a') (hb : b.eq b') :
    a.lt b ↔ a'.lt b' := by
  suffices h : ∀ x x' y y' : DyadicQ, x.eq x' → y.eq y' → x.lt y → x'.lt y' from
    ⟨h a a' b b' ha hb, h a' a b' b ha.symm hb.symm⟩
  intro x x' y y' hx hy hxy
  unfold DyadicQ.eq at hx hy
  unfold DyadicQ.lt at hxy ⊢
  have h1 : x.num * 2 ^ y.exp * (2 ^ x'.exp * 2 ^ y'.exp) <
      y.num * 2 ^ x.exp * (2 ^ x'.exp * 2 ^ y'.exp) :=
    Nat.mul_lt_mul_of_pos_right hxy (Nat.mul_pos (pow2_pos _) (pow2_pos _))
  have hl : x.num * 2 ^ y.exp * (2 ^ x'.exp * 2 ^ y'.exp) =
      (x'.num * 2 ^ y'.exp) * (2 ^ x.exp * 2 ^ y.exp) := by
    calc x.num * 2 ^ y.exp * (2 ^ x'.exp * 2 ^ y'.exp)
        = (x.num * 2 ^ x'.exp) * (2 ^ y.exp * 2 ^ y'.exp) := by ac_rfl
      _ = (x'.num * 2 ^ x.exp) * (2 ^ y.exp * 2 ^ y'.exp) := by rw [hx]
      _ = (x'.num * 2 ^ y'.exp) * (2 ^ x.exp * 2 ^ y.exp) := by ac_rfl
  have hr : y.num * 2 ^ x.exp * (2 ^ x'.exp * 2 ^ y'.exp) =
      (y'.num * 2 ^ x'.exp) * (2 ^ x.exp * 2 ^ y.exp) := by
    calc y.num * 2 ^ x.exp * (2 ^ x'.exp * 2 ^ y'.exp)
        = (y.num * 2 ^ y'.exp) * (2 ^ x.exp * 2 ^ x'.exp) := by ac_rfl
      _ = (y'.num * 2 ^ y.exp) * (2 ^ x.exp * 2 ^ x'.exp) := by rw [hy]
      _ = (y'.num * 2 ^ x'.exp) * (2 ^ x.exp * 2 ^ y.exp) := by ac_rfl
  rw [hl, hr] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

/-! ## 2. Complemented Bit-Stream Model $\Psi(s, \text{stk} \cdot 1^\infty)$ & Canonical Points -/

/-- Exact numerator of the complemented dyadic fraction `0.(stk · 1^∞) = fracNum stk / 2 ^ stk.length`.
    `fracNum [] = 1`, giving `0.([] · 1^∞) = 1` and `Psi(s, []) = s + 1`. -/
def fracNum : List Bool → Nat
  | [] => 1
  | false :: rest => fracNum rest
  | true :: rest => 2 ^ rest.length + fracNum rest

theorem fracNum_pos (stk : List Bool) : 1 ≤ fracNum stk := by
  induction stk with
  | nil => exact Nat.le_refl 1
  | cons b rest ih =>
    have hp := pow2_pos rest.length
    cases b <;> simp [fracNum] <;> omega

theorem fracNum_le_pow (stk : List Bool) : fracNum stk ≤ 2 ^ stk.length := by
  induction stk with
  | nil => simp [fracNum]
  | cons b rest ih =>
    cases b <;> simp only [fracNum, List.length_cons, Nat.pow_succ] <;> omega

/-- Exact semantic interpretation `Psi(s, stk · 1^∞) = s + fracNum stk / 2 ^ stk.length ∈ (s, s + 1]`. -/
def psiRaw (s : Nat) (stk : List Bool) : DyadicQ :=
  ⟨s * 2 ^ stk.length + fracNum stk, stk.length⟩

theorem psiRaw_pos (s : Nat) (stk : List Bool) : 1 ≤ (psiRaw s stk).num := by
  have h := fracNum_pos stk
  simp only [psiRaw]
  omega

/-- Strip all trailing `true` bits from a bitstring (`trail_ones = 0`). -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

@[simp] theorem stripOnes_nil : stripOnes [] = [] := rfl

@[simp] theorem stripOnes_cons_false (rest : List Bool) :
    stripOnes (false :: rest) = false :: stripOnes rest := rfl

theorem stripOnes_idem (stk : List Bool) : stripOnes (stripOnes stk) = stripOnes stk := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp [stripOnes, ih]
    · simp only [stripOnes]
      cases h : stripOnes rest with
      | nil => rfl
      | cons c cs =>
        rw [h] at ih
        simp [stripOnes, ih]

theorem stripOnes_eq_nil_iff (stk : List Bool) :
    stripOnes stk = [] ↔ fracNum stk = 2 ^ stk.length := by
  induction stk with
  | nil => simp [stripOnes, fracNum]
  | cons b rest ih =>
    cases b
    · simp only [stripOnes, fracNum, List.length_cons, Nat.pow_succ]
      have hle := fracNum_le_pow rest
      have hpos := pow2_pos rest.length
      constructor
      · intro h; cases h
      · intro h; omega
    · simp only [stripOnes, fracNum, List.length_cons, Nat.pow_succ]
      cases h : stripOnes rest with
      | nil =>
        have hfn := ih.mp h
        simp only [true_iff]
        omega
      | cons c cs =>
        have hne : fracNum rest ≠ 2 ^ rest.length := fun heq => by
          have := ih.mpr heq; rw [h] at this; cases this
        constructor
        · intro hc; cases hc
        · intro heq; omega

/-- Stripping trailing `true`s preserves the exact dyadic rational value `fracNum stk / 2 ^ stk.length`. -/
theorem fracNum_stripOnes_eq (stk : List Bool) :
    fracNum (stripOnes stk) * 2 ^ stk.length = fracNum stk * 2 ^ (stripOnes stk).length := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp only [stripOnes, fracNum, List.length_cons, Nat.pow_succ]
      calc fracNum (stripOnes rest) * (2 ^ rest.length * 2)
          = (fracNum (stripOnes rest) * 2 ^ rest.length) * 2 := by ac_rfl
        _ = (fracNum rest * 2 ^ (stripOnes rest).length) * 2 := by rw [ih]
        _ = fracNum rest * (2 ^ (stripOnes rest).length * 2) := by ac_rfl
    · simp only [stripOnes, fracNum, List.length_cons, Nat.pow_succ]
      cases h : stripOnes rest with
      | nil =>
        have hfn := (stripOnes_eq_nil_iff rest).mp h
        simp only [fracNum, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
        rw [hfn]
        omega
      | cons c cs =>
        rw [h] at ih
        have hlen_c : (true :: c :: cs).length = (c :: cs).length + 1 := rfl
        simp only [fracNum]
        rw [hlen_c, Nat.pow_succ]
        have h1 : (2 ^ (c :: cs).length + fracNum (c :: cs)) * (2 ^ rest.length * 2) =
            2 ^ (c :: cs).length * (2 ^ rest.length * 2) +
              (fracNum (c :: cs) * 2 ^ rest.length) * 2 := by
          rw [Nat.add_mul]
          ac_rfl
        rw [h1, ih]
        have h2 : (2 ^ rest.length + fracNum rest) * (2 ^ (c :: cs).length * 2) =
            2 ^ (c :: cs).length * (2 ^ rest.length * 2) +
              (fracNum rest * 2 ^ (c :: cs).length) * 2 := by
          rw [Nat.add_mul]
          ac_rfl
        rw [h2]

theorem psiRaw_stripOnes_eq (s : Nat) (stk : List Bool) :
    (psiRaw s (stripOnes stk)).eq (psiRaw s stk) := by
  unfold DyadicQ.eq psiRaw
  simp only []
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : s * 2 ^ (stripOnes stk).length * 2 ^ stk.length =
      s * 2 ^ stk.length * 2 ^ (stripOnes stk).length := by ac_rfl
  rw [h1, fracNum_stripOnes_eq stk]

/-- Canonical complemented dyadic point `(slot, stk)` with no trailing `true` bits (`stripOnes stk = stk`). -/
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving DecidableEq

@[ext] theorem CanonPoint.ext {a b : CanonPoint} (hs : a.slot = b.slot) (hstk : a.stk = b.stk) :
    a = b := by
  cases a; cases b; simp at hs hstk; subst hs; subst hstk; rfl

/-- The canonical origin point `(0, [])`, corresponding to $\Psi(0, 1^\infty) = 1$. -/
def CanonPoint.zero : CanonPoint := ⟨0, [], rfl⟩

/-- Normalize any raw `(s, stk)` pair into a `CanonPoint`. -/
def normalize (s : Nat) (stk : List Bool) : CanonPoint :=
  ⟨s, stripOnes stk, stripOnes_idem stk⟩

theorem normalize_canon (x : CanonPoint) : normalize x.slot x.stk = x := by
  cases x with | mk s stk h => exact CanonPoint.ext rfl h

/-- Semantic interpretation $\Psi$ of a `CanonPoint` in $\mathbb{Q}_{>0}$. -/
def psi (x : CanonPoint) : DyadicQ :=
  psiRaw x.slot x.stk

theorem psi_normalize (s : Nat) (stk : List Bool) :
    (psi (normalize s stk)).eq (psiRaw s stk) :=
  psiRaw_stripOnes_eq s stk

theorem canon_of_cons_false {rest : List Bool} (h : stripOnes (false :: rest) = false :: rest) :
    stripOnes rest = rest := by
  simp [stripOnes] at h
  exact h

theorem canon_of_cons_true {rest : List Bool} (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    injection h with _ hrest
    refine ⟨?_, ?_⟩
    · intro hc
      rw [hc] at hrest
      cases hrest
    · exact hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool} (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

/-- Exact order comparison between slots: if `x.slot < y.slot`, then `psi x < psi y`. -/
theorem psi_lt_of_slot_lt {x y : CanonPoint} (h : x.slot < y.slot) :
    (psi x).lt (psi y) := by
  unfold DyadicQ.lt psi psiRaw
  simp only []
  have hfx := fracNum_le_pow x.stk
  have hfy := fracNum_pos y.stk
  have hpx := pow2_pos x.stk.length
  have hstep : (x.slot + 1) ≤ y.slot := h
  have h1 : (x.slot * 2 ^ x.stk.length + fracNum x.stk) * 2 ^ y.stk.length ≤
      ((x.slot + 1) * 2 ^ x.stk.length) * 2 ^ y.stk.length := by
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : ((x.slot + 1) * 2 ^ x.stk.length) * 2 ^ y.stk.length ≤
      (y.slot * 2 ^ y.stk.length) * 2 ^ x.stk.length := by
    have : (x.slot + 1) * (2 ^ x.stk.length * 2 ^ y.stk.length) ≤
        y.slot * (2 ^ x.stk.length * 2 ^ y.stk.length) :=
      Nat.mul_le_mul_right _ hstep
    have hl : (x.slot + 1) * 2 ^ x.stk.length * 2 ^ y.stk.length =
        (x.slot + 1) * (2 ^ x.stk.length * 2 ^ y.stk.length) := by ac_rfl
    have hr : y.slot * 2 ^ y.stk.length * 2 ^ x.stk.length =
        y.slot * (2 ^ x.stk.length * 2 ^ y.stk.length) := by ac_rfl
    rw [hl, hr]; exact this
  have h3 : (y.slot * 2 ^ y.stk.length) * 2 ^ x.stk.length <
      (y.slot * 2 ^ y.stk.length + fracNum y.stk) * 2 ^ x.stk.length := by
    rw [Nat.add_mul]
    have hpos : 0 < fracNum y.stk * 2 ^ x.stk.length := Nat.mul_pos hfy hpx
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3

/-- **Exact Injectivity of $\Psi$ on Canonical Points:**
    Distinct `CanonPoint`s map to distinct dyadic rationals. -/
theorem psi_injective {x y : CanonPoint} (h : (psi x).eq (psi y)) : x = y := by
  have hslot : x.slot = y.slot := by
    by_cases hlt : x.slot < y.slot
    · have := psi_lt_of_slot_lt hlt
      unfold DyadicQ.lt at this; unfold DyadicQ.eq at h; omega
    · by_cases hgt : y.slot < x.slot
      · have := psi_lt_of_slot_lt hgt
        unfold DyadicQ.lt at this; unfold DyadicQ.eq at h; omega
      · omega
  have hfrac : fracNum x.stk * 2 ^ y.stk.length = fracNum y.stk * 2 ^ x.stk.length := by
    unfold DyadicQ.eq psi psiRaw at h
    simp only [] at h
    rw [hslot, Nat.add_mul, Nat.add_mul] at h
    have hc : y.slot * 2 ^ x.stk.length * 2 ^ y.stk.length =
        y.slot * 2 ^ y.stk.length * 2 ^ x.stk.length := by ac_rfl
    rw [hc] at h
    omega
  have hstk : x.stk = y.stk := by
    rcases x with ⟨sx, u, hu⟩
    rcases y with ⟨sy, v, hv⟩
    simp only [] at hfrac ⊢
    clear h hslot sx sy
    induction u generalizing v with
    | nil =>
      simp only [fracNum, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at hfrac
      have hnil := (stripOnes_eq_nil_iff v).mpr hfrac.symm
      rw [hv] at hnil
      exact hnil.symm
    | cons bu ru ih =>
      cases v with
      | nil =>
        simp only [fracNum, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.one_mul] at hfrac
        have hnil := (stripOnes_eq_nil_iff (bu :: ru)).mpr hfrac
        rw [hu] at hnil
        cases hnil
      | cons bv rv =>
        cases bu <;> cases bv
        · have hu' := canon_of_cons_false hu
          have hv' := canon_of_cons_false hv
          simp only [fracNum, List.length_cons, Nat.pow_succ] at hfrac
          have h2 : fracNum ru * 2 ^ rv.length * 2 = fracNum rv * 2 ^ ru.length * 2 := by
            have hl : fracNum ru * (2 ^ rv.length * 2) = fracNum ru * 2 ^ rv.length * 2 := by ac_rfl
            have hr : fracNum rv * (2 ^ ru.length * 2) = fracNum rv * 2 ^ ru.length * 2 := by ac_rfl
            rw [← hl, ← hr]; exact hfrac
          have hsub := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h2
          rw [ih hu' rv hv' hsub]
        · simp only [fracNum, List.length_cons, Nat.pow_succ] at hfrac
          have hle := fracNum_le_pow ru
          have hpos := fracNum_pos rv
          have hpru := pow2_pos ru.length
          have hL : fracNum ru * (2 ^ rv.length * 2) ≤ 2 ^ ru.length * (2 ^ rv.length * 2) :=
            Nat.mul_le_mul_right _ hle
          have hR : 2 ^ ru.length * (2 ^ rv.length * 2) <
              (2 ^ rv.length + fracNum rv) * (2 ^ ru.length * 2) := by
            rw [Nat.add_mul]
            have hc : 2 ^ ru.length * (2 ^ rv.length * 2) = 2 ^ rv.length * (2 ^ ru.length * 2) := by
              ac_rfl
            have hpos2 : 0 < fracNum rv * (2 ^ ru.length * 2) :=
              Nat.mul_pos hpos (Nat.mul_pos hpru (by decide : 0 < 2))
            omega
          omega
        · simp only [fracNum, List.length_cons, Nat.pow_succ] at hfrac
          have hle := fracNum_le_pow rv
          have hpos := fracNum_pos ru
          have hprv := pow2_pos rv.length
          have hR : fracNum rv * (2 ^ ru.length * 2) ≤ 2 ^ rv.length * (2 ^ ru.length * 2) :=
            Nat.mul_le_mul_right _ hle
          have hL : 2 ^ rv.length * (2 ^ ru.length * 2) <
              (2 ^ ru.length + fracNum ru) * (2 ^ rv.length * 2) := by
            rw [Nat.add_mul]
            have hc : 2 ^ rv.length * (2 ^ ru.length * 2) = 2 ^ ru.length * (2 ^ rv.length * 2) := by
              ac_rfl
            have hpos2 : 0 < fracNum ru * (2 ^ rv.length * 2) :=
              Nat.mul_pos hpos (Nat.mul_pos hprv (by decide : 0 < 2))
            omega
          omega
        · have hu' := (canon_of_cons_true hu).2
          have hv' := (canon_of_cons_true hv).2
          simp only [fracNum, List.length_cons, Nat.pow_succ] at hfrac
          rw [Nat.add_mul, Nat.add_mul] at hfrac
          have hc : 2 ^ ru.length * (2 ^ rv.length * 2) =
              2 ^ rv.length * (2 ^ ru.length * 2) := by ac_rfl
          rw [hc] at hfrac
          have h2 : fracNum ru * 2 ^ rv.length * 2 = fracNum rv * 2 ^ ru.length * 2 := by
            have hl : fracNum ru * (2 ^ rv.length * 2) = fracNum ru * 2 ^ rv.length * 2 := by ac_rfl
            have hr : fracNum rv * (2 ^ ru.length * 2) = fracNum rv * 2 ^ ru.length * 2 := by ac_rfl
            omega
          have hsub := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h2
          rw [ih hu' rv hv' hsub]
  exact CanonPoint.ext hslot hstk

/-! ## 3. Unit Thompson-$F$ Generator `f_m` & Exact Inverse `f_m^{-1}` -/

/-- Exact action of the Thompson's group $F$ generator $f_m$ (`bshift m +1`) on `CanonPoint`.
    Total function — never fails! -/
def evalStepFwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else
      ⟨s + 1, stk, hcan⟩

/-- Exact action of the inverse generator $f_m^{-1}$ (`bshift m -1`) on `CanonPoint`.
    Total function — never fails! -/
def evalStepBwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by intro hc; cases hc)⟩
    else
      ⟨s - 1, stk, hcan⟩

/-! ### Clean Non-Unfolding Equation Lemmas for `evalStepFwd` and `evalStepBwd` -/

theorem evalStepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp [evalStepFwd, h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hcan : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hcan⟩ = ⟨m, rest, canon_of_cons_false hcan⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hcan : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hcan⟩ = ⟨m + 1, rest, (canon_of_cons_true hcan).2⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [evalStepFwd, h1, h2]

theorem evalStepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp [evalStepBwd, h]

theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hcan⟩ = ⟨m, false :: stk, canon_cons_false hcan⟩ := by
  simp [evalStepBwd]

theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hcan : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

/-- Exact unit right-inverse: `f_m^{-1} (f_m x) = x`. -/
theorem evalStepBwd_evalStepFwd (m : Nat) (x : CanonPoint) :
    evalStepBwd m (evalStepFwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt, evalStepBwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepBwd_eq]
        · have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt1 (by omega : m + 1 < s + 1)]
      exact CanonPoint.ext (by simp) rfl

/-- Exact unit left-inverse: `f_m (f_m^{-1} x) = x`. -/
theorem evalStepFwd_evalStepBwd (m : Nat) (x : CanonPoint) :
    evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepBwd_lt hlt, evalStepFwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [evalStepBwd_gt1 hgt, evalStepFwd_gt (by omega : m < s - 1)]
        exact CanonPoint.ext (by simp; omega) rfl

/-- **Exact Thompson-$F$ Piecewise-Linear Formula for $f_m$ on $\Psi$:**
    - `x.slot < m`: `psi (f_m x) = psi x`.
    - `x.slot = m`: `psi (f_m x) + m = 2 * psi x` (i.e. `m + 2 * (psi x - m)`).
    - `x.slot > m`: `psi (f_m x) = psi x + 1`. -/
theorem evalStepFwd_psi_formula (m : Nat) (x : CanonPoint) :
    (x.slot < m → (psi (evalStepFwd m x)).eq (psi x)) ∧
    (x.slot = m →
      ((psi (evalStepFwd m x)).num + m * 2 ^ (psi (evalStepFwd m x)).exp) * 2 ^ (psi x).exp =
        (2 * (psi x).num) * 2 ^ (psi (evalStepFwd m x)).exp) ∧
    (m < x.slot →
      (psi (evalStepFwd m x)).eq ⟨(psi x).num + 2 ^ (psi x).exp, (psi x).exp⟩) := by
  rcases x with ⟨s, stk, hcan⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    simp only [] at hlt
    rw [evalStepFwd_lt hlt]
    exact DyadicQ.eq_refl _
  · intro heq
    simp only [] at heq
    subst s
    cases stk with
    | nil =>
      rw [evalStepFwd_eq_nil]
      simp [psi, psiRaw, fracNum]
      omega
    | cons b rest =>
      cases b
      · rw [evalStepFwd_eq_false]
        simp only [psi, psiRaw, fracNum, List.length_cons, Nat.pow_succ]
        have ha : m * 2 ^ rest.length + fracNum rest + m * 2 ^ rest.length =
            2 * m * 2 ^ rest.length + fracNum rest := by
          rw [Nat.two_mul, Nat.add_mul]; omega
        rw [ha]
        have hb : 2 * (m * (2 ^ rest.length * 2) + fracNum rest) =
            4 * m * 2 ^ rest.length + 2 * fracNum rest := by
          rw [Nat.mul_add]
          have : 2 * (m * (2 ^ rest.length * 2)) = 4 * m * 2 ^ rest.length := by
            calc 2 * (m * (2 ^ rest.length * 2))
                = (2 * 2) * m * 2 ^ rest.length := by ac_rfl
              _ = 4 * m * 2 ^ rest.length := rfl
          omega
        rw [hb, Nat.add_mul, Nat.add_mul]
        have hL1 : 2 * m * 2 ^ rest.length * (2 ^ rest.length * 2) =
            4 * m * 2 ^ rest.length * 2 ^ rest.length := by
          calc 2 * m * 2 ^ rest.length * (2 ^ rest.length * 2)
              = (2 * 2) * m * 2 ^ rest.length * 2 ^ rest.length := by ac_rfl
            _ = 4 * m * 2 ^ rest.length * 2 ^ rest.length := rfl
        have hL2 : fracNum rest * (2 ^ rest.length * 2) =
            2 * fracNum rest * 2 ^ rest.length := by ac_rfl
        rw [hL1, hL2]
      · rw [evalStepFwd_eq_true]
        simp only [psi, psiRaw, fracNum, List.length_cons, Nat.pow_succ]
        have ha : (m + 1) * 2 ^ rest.length + fracNum rest + m * 2 ^ rest.length =
            (2 * m + 1) * 2 ^ rest.length + fracNum rest := by
          rw [Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]; omega
        rw [ha]
        have hb : 2 * (m * (2 ^ rest.length * 2) + (2 ^ rest.length + fracNum rest)) =
            (4 * m + 2) * 2 ^ rest.length + 2 * fracNum rest := by
          rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
          have : 2 * (m * (2 ^ rest.length * 2)) = 4 * m * 2 ^ rest.length := by
            calc 2 * (m * (2 ^ rest.length * 2))
                = (2 * 2) * m * 2 ^ rest.length := by ac_rfl
              _ = 4 * m * 2 ^ rest.length := rfl
          omega
        rw [hb]
        have hL : ((2 * m + 1) * 2 ^ rest.length + fracNum rest) * (2 ^ rest.length * 2) =
            (2 * m + 1) * 2 ^ rest.length * (2 ^ rest.length * 2) +
              fracNum rest * (2 ^ rest.length * 2) := Nat.add_mul _ _ _
        have hR : ((4 * m + 2) * 2 ^ rest.length + 2 * fracNum rest) * 2 ^ rest.length =
            (4 * m + 2) * 2 ^ rest.length * 2 ^ rest.length +
              2 * fracNum rest * 2 ^ rest.length := Nat.add_mul _ _ _
        rw [hL, hR]
        have hL1 : (2 * m + 1) * 2 ^ rest.length * (2 ^ rest.length * 2) =
            (4 * m + 2) * 2 ^ rest.length * 2 ^ rest.length := by
          have : (2 * m + 1) * 2 = 4 * m + 2 := by omega
          calc (2 * m + 1) * 2 ^ rest.length * (2 ^ rest.length * 2)
              = ((2 * m + 1) * 2) * 2 ^ rest.length * 2 ^ rest.length := by ac_rfl
            _ = (4 * m + 2) * 2 ^ rest.length * 2 ^ rest.length := by rw [this]
        have hL2 : fracNum rest * (2 ^ rest.length * 2) =
            2 * fracNum rest * 2 ^ rest.length := by ac_rfl
        rw [hL1, hL2]
  · intro hgt
    simp only [] at hgt
    rw [evalStepFwd_gt hgt]
    unfold DyadicQ.eq psi psiRaw
    simp only []
    have hsum : (s + 1) * 2 ^ stk.length + fracNum stk =
        s * 2 ^ stk.length + fracNum stk + 2 ^ stk.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsum]

/-- **Strict Order Preservation of `evalStepFwd m`:**
    `psi x < psi y → psi (f_m x) < psi (f_m y)`. -/
theorem evalStepFwd_strictMono (m : Nat) {x y : CanonPoint} (h : (psi x).lt (psi y)) :
    (psi (evalStepFwd m x)).lt (psi (evalStepFwd m y)) := by
  have hx := evalStepFwd_psi_formula m x
  have hy := evalStepFwd_psi_formula m y
  have hslot_le : x.slot ≤ y.slot := by
    by_cases hgt : y.slot < x.slot
    · exact absurd (psi_lt_of_slot_lt hgt) (DyadicQ.lt_asymm h)
    · omega
  have hslot_lt_m : ∀ z : CanonPoint, z.slot < m → (evalStepFwd m z).slot < m := by
    rintro ⟨s, stk, hcan⟩ hz; simp only [] at hz; rw [evalStepFwd_lt hz]; exact hz
  have hslot_eq_m : ∀ z : CanonPoint, z.slot = m →
      m ≤ (evalStepFwd m z).slot ∧ (evalStepFwd m z).slot ≤ m + 1 := by
    rintro ⟨s, stk, hcan⟩ hz
    simp only [] at hz; subst s
    cases stk with
    | nil => rw [evalStepFwd_eq_nil]; simp
    | cons b rest =>
      cases b
      · rw [evalStepFwd_eq_false]; simp
      · rw [evalStepFwd_eq_true]; simp
  have hslot_gt_m : ∀ z : CanonPoint, m < z.slot → m + 1 < (evalStepFwd m z).slot := by
    rintro ⟨s, stk, hcan⟩ hz; simp only [] at hz; rw [evalStepFwd_gt hz]; simp; omega
  by_cases hxm : x.slot < m
  · by_cases hym : y.slot < m
    · exact (DyadicQ.lt_congr (hx.1 hxm).symm (hy.1 hym).symm).mp h
    · by_cases hyem : y.slot = m
      · exact psi_lt_of_slot_lt (Nat.lt_of_lt_of_le (hslot_lt_m x hxm) (hslot_eq_m y hyem).1)
      · have hygm : m < y.slot := by omega
        exact psi_lt_of_slot_lt (Nat.lt_trans (hslot_lt_m x hxm)
          (Nat.lt_trans (by omega : m < m + 1) (hslot_gt_m y hygm)))
  · by_cases hxem : x.slot = m
    · by_cases hyem : y.slot = m
      · have hfx := hx.2.1 hxem
        have hfy := hy.2.1 hyem
        unfold DyadicQ.lt at h ⊢
        let fx := psi (evalStepFwd m x)
        let fy := psi (evalStepFwd m y)
        let px := psi x
        let py := psi y
        change fx.num * 2 ^ fy.exp < fy.num * 2 ^ fx.exp
        change px.num * 2 ^ py.exp < py.num * 2 ^ px.exp at h
        change (fx.num + m * 2 ^ fx.exp) * 2 ^ px.exp = 2 * px.num * 2 ^ fx.exp at hfx
        change (fy.num + m * 2 ^ fy.exp) * 2 ^ py.exp = 2 * py.num * 2 ^ fy.exp at hfy
        have hmul : (fx.num + m * 2 ^ fx.exp) * 2 ^ fy.exp * (2 ^ px.exp * 2 ^ py.exp) <
            (fy.num + m * 2 ^ fy.exp) * 2 ^ fx.exp * (2 ^ px.exp * 2 ^ py.exp) := by
          have hL : (fx.num + m * 2 ^ fx.exp) * 2 ^ fy.exp * (2 ^ px.exp * 2 ^ py.exp) =
              ((fx.num + m * 2 ^ fx.exp) * 2 ^ px.exp) * (2 ^ fy.exp * 2 ^ py.exp) := by ac_rfl
          have hR : (fy.num + m * 2 ^ fy.exp) * 2 ^ fx.exp * (2 ^ px.exp * 2 ^ py.exp) =
              ((fy.num + m * 2 ^ fy.exp) * 2 ^ py.exp) * (2 ^ fx.exp * 2 ^ px.exp) := by ac_rfl
          rw [hL, hR, hfx, hfy]
          have hL2 : 2 * px.num * 2 ^ fx.exp * (2 ^ fy.exp * 2 ^ py.exp) =
              (px.num * 2 ^ py.exp) * (2 * 2 ^ fx.exp * 2 ^ fy.exp) := by ac_rfl
          have hR2 : 2 * py.num * 2 ^ fy.exp * (2 ^ fx.exp * 2 ^ px.exp) =
              (py.num * 2 ^ px.exp) * (2 * 2 ^ fx.exp * 2 ^ fy.exp) := by ac_rfl
          rw [hL2, hR2]
          exact Nat.mul_lt_mul_of_pos_right h
            (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (pow2_pos _)) (pow2_pos _))
        have hred := Nat.lt_of_mul_lt_mul_right hmul
        rw [Nat.add_mul, Nat.add_mul] at hred
        have hcm : m * 2 ^ fx.exp * 2 ^ fy.exp = m * 2 ^ fy.exp * 2 ^ fx.exp := by ac_rfl
        omega
      · have hygm : m < y.slot := by omega
        exact psi_lt_of_slot_lt (Nat.lt_of_le_of_lt (hslot_eq_m x hxem).2 (hslot_gt_m y hygm))
    · have hxgm : m < x.slot := by omega
      have hygm : m < y.slot := by omega
      have hfx := hx.2.2 hxgm
      have hfy := hy.2.2 hygm
      apply (DyadicQ.lt_congr hfx.symm hfy.symm).mp
      unfold DyadicQ.lt at h ⊢
      simp only []
      rw [Nat.add_mul, Nat.add_mul]
      have hc : 2 ^ (psi x).exp * 2 ^ (psi y).exp = 2 ^ (psi y).exp * 2 ^ (psi x).exp := by ac_rfl
      omega

theorem evalStepFwd_lt_iff (m : Nat) (x y : CanonPoint) :
    (psi (evalStepFwd m x)).lt (psi (evalStepFwd m y)) ↔ (psi x).lt (psi y) := by
  constructor
  · intro h
    rcases DyadicQ.lt_trichotomy (psi x) (psi y) with hlt | heq | hgt
    · exact hlt
    · have := psi_injective heq; subst this; exact absurd h (DyadicQ.lt_irrefl _)
    · exact absurd (evalStepFwd_strictMono m hgt) (DyadicQ.lt_asymm h)
  · exact evalStepFwd_strictMono m

theorem evalStepBwd_lt_iff (m : Nat) (x y : CanonPoint) :
    (psi (evalStepBwd m x)).lt (psi (evalStepBwd m y)) ↔ (psi x).lt (psi y) := by
  rw [← evalStepFwd_lt_iff m (evalStepBwd m x) (evalStepBwd m y),
      evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd]

/-! ## 4. Signed `BShiftOp`, Total Bijection, Coalescing & Thompson-$F$ Commutation -/

/-- Iterate `evalStepFwd m` `k` times. -/
def iterStepFwd (m : Nat) : Nat → CanonPoint → CanonPoint
  | 0, x => x
  | k + 1, x => evalStepFwd m (iterStepFwd m k x)

/-- Iterate `evalStepBwd m` `k` times. -/
def iterStepBwd (m : Nat) : Nat → CanonPoint → CanonPoint
  | 0, x => x
  | k + 1, x => evalStepBwd m (iterStepBwd m k x)

theorem iterStepFwd_add (m k1 k2 : Nat) (x : CanonPoint) :
    iterStepFwd m k2 (iterStepFwd m k1 x) = iterStepFwd m (k1 + k2) x := by
  induction k2 with
  | zero => rfl
  | succ k2 ih =>
    change evalStepFwd m (iterStepFwd m k2 (iterStepFwd m k1 x)) =
      evalStepFwd m (iterStepFwd m (k1 + k2) x)
    rw [ih]

theorem iterStepBwd_add (m k1 k2 : Nat) (x : CanonPoint) :
    iterStepBwd m k2 (iterStepBwd m k1 x) = iterStepBwd m (k1 + k2) x := by
  induction k2 with
  | zero => rfl
  | succ k2 ih =>
    change evalStepBwd m (iterStepBwd m k2 (iterStepBwd m k1 x)) =
      evalStepBwd m (iterStepBwd m (k1 + k2) x)
    rw [ih]

theorem iterStepFwd_succ_inner (m k : Nat) (x : CanonPoint) :
    iterStepFwd m (k + 1) x = iterStepFwd m k (evalStepFwd m x) := by
  have h := iterStepFwd_add m 1 k x
  rw [Nat.add_comm 1 k] at h
  exact h.symm

theorem iterStepBwd_succ_inner (m k : Nat) (x : CanonPoint) :
    iterStepBwd m (k + 1) x = iterStepBwd m k (evalStepBwd m x) := by
  have h := iterStepBwd_add m 1 k x
  rw [Nat.add_comm 1 k] at h
  exact h.symm

theorem iterStepBwd_iterStepFwd (m k : Nat) (x : CanonPoint) :
    iterStepBwd m k (iterStepFwd m k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd]
    rw [iterStepBwd_succ_inner, evalStepBwd_evalStepFwd, ih]

theorem iterStepFwd_iterStepBwd (m k : Nat) (x : CanonPoint) :
    iterStepFwd m k (iterStepBwd m k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepBwd]
    rw [iterStepFwd_succ_inner, evalStepFwd_evalStepBwd, ih]

theorem iterStepFwd_lt_iff (m k : Nat) (x y : CanonPoint) :
    (psi (iterStepFwd m k x)).lt (psi (iterStepFwd m k y)) ↔ (psi x).lt (psi y) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterStepFwd, evalStepFwd_lt_iff, ih]

theorem iterStepBwd_lt_iff (m k : Nat) (x y : CanonPoint) :
    (psi (iterStepBwd m k x)).lt (psi (iterStepBwd m k y)) ↔ (psi x).lt (psi y) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterStepBwd, evalStepBwd_lt_iff, ih]

/-- Pure-$F^+$ signed bracket shift `bshift(m, k)` representing $f_m^k$ for ANY `m : Nat`
    and ANY `k : Int` (totally valid without any `m + k ≥ 0` precondition!). -/
structure BShiftOp where
  m : Nat
  k : Int
  deriving Repr, DecidableEq

/-- Exact inverse of `bshift(m, k)` is `bshift(m, -k)`. -/
def bshiftInv (op : BShiftOp) : BShiftOp :=
  ⟨op.m, -op.k⟩

@[simp] theorem bshiftInv_inv (op : BShiftOp) : bshiftInv (bshiftInv op) = op := by
  cases op; simp [bshiftInv]

/-- Total evaluation of `BShiftOp` on `CanonPoint` (ZERO `Option.none`!). -/
def evalBShift (op : BShiftOp) (x : CanonPoint) : CanonPoint :=
  if 0 ≤ op.k then iterStepFwd op.m op.k.toNat x
  else iterStepBwd op.m (-op.k).toNat x

/-- **Theorem (Totality & Exact Bijection of `bshift`):**
    `evalBShift` is a total bijection with exact two-sided inverse `bshiftInv`. -/
theorem evalBShift_inv_right (op : BShiftOp) (x : CanonPoint) :
    evalBShift (bshiftInv op) (evalBShift op x) = x := by
  rcases op with ⟨m, k⟩
  unfold evalBShift bshiftInv
  simp only []
  by_cases hk : 0 ≤ k
  · by_cases hk0 : k = 0
    · subst hk0; simp [iterStepFwd]
    · have hneg : ¬ (0 ≤ -k) := by omega
      simp only [hk, hneg, ↓reduceIte, Int.neg_neg]
      exact iterStepBwd_iterStepFwd m k.toNat x
  · have hneg : 0 ≤ -k := by omega
    simp only [hk, hneg, ↓reduceIte]
    exact iterStepFwd_iterStepBwd m (-k).toNat x

theorem evalBShift_inv_left (op : BShiftOp) (x : CanonPoint) :
    evalBShift op (evalBShift (bshiftInv op) x) = x := by
  have := evalBShift_inv_right (bshiftInv op) x
  simpa [bshiftInv_inv] using this

/-- **Theorem (Exact Order-Preservation of `bshift` on $\Psi$):** -/
theorem evalBShift_lt_iff (op : BShiftOp) (x y : CanonPoint) :
    (psi (evalBShift op x)).lt (psi (evalBShift op y)) ↔ (psi x).lt (psi y) := by
  unfold evalBShift
  split
  · exact iterStepFwd_lt_iff _ _ _ _
  · exact iterStepBwd_lt_iff _ _ _ _

/-- **Theorem (`_push_shift` Same-Site Coalescing & Cancellation):**
    For ALL `m : Nat` and ALL signed shifts `k1 k2 : Int`,
    `evalBShift ⟨m, k2⟩ (evalBShift ⟨m, k1⟩ x) = evalBShift ⟨m, k1 + k2⟩ x`.
    Unifies same-direction merging AND opposite-direction cancellation with ZERO guards! -/
theorem bshift_coalesce (m : Nat) (k1 k2 : Int) (x : CanonPoint) :
    evalBShift ⟨m, k2⟩ (evalBShift ⟨m, k1⟩ x) = evalBShift ⟨m, k1 + k2⟩ x := by
  have hFB : ∀ (a b : Nat) (z : CanonPoint),
      iterStepBwd m b (iterStepFwd m a z) =
        if b ≤ a then iterStepFwd m (a - b) z else iterStepBwd m (b - a) z := by
    intro a b z
    split
    · next hle =>
      have ha : (a - b) + b = a := by omega
      have hsplit := iterStepFwd_add m (a - b) b z
      rw [ha] at hsplit
      rw [← hsplit, iterStepBwd_iterStepFwd]
    · next hgt =>
      have hb : a + (b - a) = b := by omega
      have hsplit := iterStepBwd_add m a (b - a) (iterStepFwd m a z)
      rw [hb] at hsplit
      rw [← hsplit, iterStepBwd_iterStepFwd]
  have hBF : ∀ (a b : Nat) (z : CanonPoint),
      iterStepFwd m b (iterStepBwd m a z) =
        if a ≤ b then iterStepFwd m (b - a) z else iterStepBwd m (a - b) z := by
    intro a b z
    split
    · next hle =>
      have hb : a + (b - a) = b := by omega
      have hsplit := iterStepFwd_add m a (b - a) (iterStepBwd m a z)
      rw [hb] at hsplit
      rw [← hsplit, iterStepFwd_iterStepBwd]
    · next hgt =>
      have ha : (a - b) + b = a := by omega
      have hsplit := iterStepBwd_add m (a - b) b z
      rw [ha] at hsplit
      rw [← hsplit, iterStepFwd_iterStepBwd]
  unfold evalBShift
  simp only []
  by_cases h1 : 0 ≤ k1 <;> by_cases h2 : 0 ≤ k2
  · have h12 : 0 ≤ k1 + k2 := by omega
    simp only [h1, h2, h12, ↓reduceIte]
    rw [iterStepFwd_add]
    have hnat : k1.toNat + k2.toNat = (k1 + k2).toNat := by omega
    rw [hnat]
  · simp only [h1, h2, ↓reduceIte]
    rw [hFB]
    by_cases h12 : 0 ≤ k1 + k2
    · have hle : (-k2).toNat ≤ k1.toNat := by omega
      have hnat : k1.toNat - (-k2).toNat = (k1 + k2).toNat := by omega
      simp [h12, hle, hnat]
    · have hgt : ¬ (-k2).toNat ≤ k1.toNat := by omega
      have hnat : (-k2).toNat - k1.toNat = (-(k1 + k2)).toNat := by omega
      simp [h12, hgt, hnat]
  · simp only [h1, h2, ↓reduceIte]
    rw [hBF]
    by_cases h12 : 0 ≤ k1 + k2
    · have hle : (-k1).toNat ≤ k2.toNat := by omega
      have hnat : k2.toNat - (-k1).toNat = (k1 + k2).toNat := by omega
      simp [h12, hle, hnat]
    · have hgt : ¬ (-k1).toNat ≤ k2.toNat := by omega
      have hnat : (-k1).toNat - k2.toNat = (-(k1 + k2)).toNat := by omega
      simp [h12, hgt, hnat]
  · have h12 : ¬ (0 ≤ k1 + k2) := by omega
    simp only [h1, h2, h12, ↓reduceIte]
    rw [iterStepBwd_add]
    have hnat : (-k1).toNat + (-k2).toNat = (-(k1 + k2)).toNat := by omega
    rw [hnat]

/-! ### Exact O(1) `leadZeros` Fast Formula Equivalence (`gc_safe_rope_lambdascope.py` L633–642) -/

/-- Number of leading `false` bits in `stk`. -/
def leadZeros : List Bool → Nat
  | [] => 0
  | false :: rest => 1 + leadZeros rest
  | true :: _ => 0

/-- O(1) closed-form forward shift from `gc_safe_rope_lambdascope.py` lines 638–642 (normalized). -/
def evalBShiftFastFwd (m k : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    let lz := leadZeros x.stk
    if k ≤ lz then
      normalize m (x.stk.drop k)
    else
      normalize (m + k - lz) (x.stk.drop (lz + 1))
  else
    ⟨x.slot + k, x.stk, x.canon⟩

/-- O(1) closed-form backward shift from `gc_safe_rope_lambdascope.py` lines 635–637 (normalized). -/
def evalBShiftFastBwd (m k : Nat) (x : CanonPoint) : CanonPoint :=
  if k = 0 then x
  else if x.slot < m then x
  else if x.slot ≤ m + k then
    let r := x.slot - m
    if r = 0 then
      normalize m (List.replicate k false ++ x.stk)
    else
      normalize m (List.replicate (k - r) false ++ true :: x.stk)
  else
    ⟨x.slot - k, x.stk, x.canon⟩

/-- **Exact Equivalence of O(1) `leadZeros` Fast Forward Shift and Iterated `f_m^k`:** -/
theorem evalBShiftFastFwd_eq_iter (m k : Nat) (x : CanonPoint) :
    evalBShiftFastFwd m k x = iterStepFwd m k x := by
  induction k generalizing x with
  | zero =>
    unfold evalBShiftFastFwd iterStepFwd
    by_cases hlt : x.slot < m
    · simp [hlt]
    · by_cases heq : x.slot = m
      · rw [if_neg hlt, if_pos heq]
        simp only [Nat.zero_le, ↓reduceIte, List.drop_zero, ← heq, normalize_canon]
      · simp [hlt, heq]
  | succ k ih =>
    rw [iterStepFwd_succ_inner, ← ih]
    rcases x with ⟨s, stk, hcan⟩
    by_cases hlt : s < m
    · rw [evalStepFwd_lt hlt]
      simp [evalBShiftFastFwd, hlt]
    · by_cases heq : s = m
      · subst s
        cases stk with
        | nil =>
          rw [evalStepFwd_eq_nil]
          have h1 : ¬ m + 1 < m := by omega
          have h2 : m + 1 ≠ m := by omega
          unfold evalBShiftFastFwd
          simp only [Nat.lt_irrefl, ↓reduceIte, leadZeros,
            List.drop_nil, h1, h2]
          exact CanonPoint.ext (by simp [normalize]; omega) rfl
        | cons b rest =>
          cases b
          · rw [evalStepFwd_eq_false]
            unfold evalBShiftFastFwd
            simp only [Nat.lt_irrefl, ↓reduceIte, leadZeros, List.drop_succ_cons]
            by_cases hle : k ≤ leadZeros rest
            · have hle' : k + 1 ≤ 1 + leadZeros rest := by omega
              simp [hle, hle']
            · have hle' : ¬ (k + 1 ≤ leadZeros rest + 1) := by omega
              have hsub : m + (k + 1) - (leadZeros rest + 1) = m + k - leadZeros rest := by omega
              have hcomm : 1 + leadZeros rest = leadZeros rest + 1 := Nat.add_comm _ _
              simp only [hcomm, hle, hle', ↓reduceIte, hsub]
          · rw [evalStepFwd_eq_true]
            have h1 : ¬ m + 1 < m := by omega
            have h2 : m + 1 ≠ m := by omega
            have hcan' := (canon_of_cons_true hcan).2
            unfold evalBShiftFastFwd
            simp only [Nat.lt_irrefl, ↓reduceIte, leadZeros,
              List.drop_succ_cons, List.drop_zero, h1, h2, Nat.sub_zero]
            exact CanonPoint.ext (by simp [normalize]; omega) (by simp [normalize, hcan'])
      · have hgt : m < s := by omega
        rw [evalStepFwd_gt hgt]
        have h1 : ¬ s + 1 < m := by omega
        have h2 : s + 1 ≠ m := by omega
        unfold evalBShiftFastFwd
        simp only [hlt, heq, h1, h2, ↓reduceIte]
        exact CanonPoint.ext (by simp; omega) rfl

/-- **Exact Equivalence of O(1) `replicate` Fast Backward Shift and Iterated `f_m^{-k}`:** -/
theorem evalBShiftFastBwd_eq_iter (m k : Nat) (x : CanonPoint) :
    evalBShiftFastBwd m k x = iterStepBwd m k x := by
  induction k generalizing x with
  | zero => simp [evalBShiftFastBwd, iterStepBwd]
  | succ k ih =>
    rw [iterStepBwd_succ_inner, ← ih]
    rcases x with ⟨s, stk, hcan⟩
    by_cases hk0 : k = 0
    · subst hk0
      unfold evalBShiftFastBwd
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      by_cases hlt : s < m
      · rw [evalStepBwd_lt hlt]; simp [hlt]
      · by_cases heq : s = m
        · subst s
          rw [evalStepBwd_eq]
          simp only [Nat.lt_irrefl, Nat.le_add_right, Nat.sub_self, ↓reduceIte]
          exact CanonPoint.ext rfl (by simp [normalize, hcan])
        · by_cases heq1 : s = m + 1
          · subst s
            have h1 : ¬ m + 1 < m := by omega
            have h3 : m + 1 - m = 1 := by omega
            cases stk with
            | nil =>
              rw [evalStepBwd_eq1_nil]
              simp only [h1, Nat.le_refl, h3, Nat.one_ne_zero, ↓reduceIte,
                Nat.sub_self, List.replicate_zero, List.nil_append]
              exact CanonPoint.ext rfl (by simp [normalize, stripOnes])
            | cons b rest =>
              rw [evalStepBwd_eq1_cons]
              simp only [h1, Nat.le_refl, h3, Nat.one_ne_zero, ↓reduceIte,
                Nat.sub_self, List.replicate_zero, List.nil_append]
              exact CanonPoint.ext rfl (by
                simp only [normalize]
                exact canon_cons_true_of_ne_nil hcan (by intro hc; cases hc))
          · have hgt : m + 1 < s := by omega
            have hle : ¬ s ≤ m + 1 := by omega
            rw [evalStepBwd_gt1 hgt]
            simp [hlt, hle]
    · by_cases hlt : s < m
      · rw [evalStepBwd_lt hlt]
        simp [evalBShiftFastBwd, hk0, hlt]
      · by_cases heq : s = m
        · subst s
          rw [evalStepBwd_eq]
          unfold evalBShiftFastBwd
          have hne0 : k + 1 ≠ 0 := by omega
          simp only [hne0, hk0, Nat.lt_irrefl, Nat.le_add_right, Nat.sub_self, ↓reduceIte]
          have hrep : ∀ n : Nat, List.replicate (n + 1) false ++ stk =
              List.replicate n false ++ (false :: stk) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn =>
              simp only [List.replicate_succ, List.cons_append]
              exact congrArg (false :: ·) ihn
          rw [hrep]
        · by_cases heq1 : s = m + 1
          · subst s
            have hne0 : k + 1 ≠ 0 := by omega
            have h1 : ¬ m + 1 < m := by omega
            have h2 : m + 1 ≤ m + (k + 1) := by omega
            have h3 : m + 1 - m = 1 := by omega
            have h4 : k + 1 - 1 = k := by omega
            cases stk with
            | nil =>
              rw [evalStepBwd_eq1_nil]
              unfold evalBShiftFastBwd
              simp only [hne0, hk0, h1, h2, h3, Nat.one_ne_zero, h4, Nat.lt_irrefl,
                Nat.le_add_right, Nat.sub_self, ↓reduceIte, List.append_nil]
              have hstrip : ∀ n : Nat,
                  stripOnes (List.replicate n false ++ [true]) =
                    stripOnes (List.replicate n false) := by
                intro n
                induction n with
                | zero => rfl
                | succ n ihn => simp [List.replicate_succ, ihn]
              exact CanonPoint.ext rfl (by simp [normalize, hstrip])
            | cons b rest =>
              rw [evalStepBwd_eq1_cons]
              unfold evalBShiftFastBwd
              simp only [hne0, hk0, h1, h2, h3, Nat.one_ne_zero, h4, Nat.lt_irrefl,
                Nat.le_add_right, Nat.sub_self, ↓reduceIte]
          · have hgt1 : m + 1 < s := by omega
            rw [evalStepBwd_gt1 hgt1]
            unfold evalBShiftFastBwd
            have hne0 : k + 1 ≠ 0 := by omega
            by_cases hle : s ≤ m + (k + 1)
            · have h1 : ¬ s - 1 < m := by omega
              have h2 : s - 1 ≤ m + k := by omega
              have h3 : s - m ≠ 0 := by omega
              have h4 : s - 1 - m ≠ 0 := by omega
              have h5 : k + 1 - (s - m) = k - (s - 1 - m) := by omega
              simp [hk0, hlt, hle, h1, h2, h3, h4, h5]
            · have h1 : ¬ s - 1 < m := by omega
              have h2 : ¬ s - 1 ≤ m + k := by omega
              simp only [hne0, hk0, hlt, hle, h1, h2, ↓reduceIte]
              exact CanonPoint.ext (by simp; omega) rfl

/-! ### Thompson's Group $F$ Defining Relation & Total `_push_shift` Commutation Laws -/

/-- **Thompson's Group $F$ Defining Relation:**
    For `m1 < m2`, `f_{m1} (f_{m2} x) = f_{m2 + 1} (f_{m1} x)`. -/
theorem thompson_F_relation {m1 m2 : Nat} (hlt : m1 < m2) (x : CanonPoint) :
    evalStepFwd m1 (evalStepFwd m2 x) = evalStepFwd (m2 + 1) (evalStepFwd m1 x) := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases h1 : s < m1
  · rw [evalStepFwd_lt (by omega : s < m2), evalStepFwd_lt h1,
        evalStepFwd_lt (by omega : s < m2 + 1)]
  · by_cases he1 : s = m1
    · subst s
      rw [evalStepFwd_lt hlt]
      cases stk with
      | nil =>
        rw [evalStepFwd_eq_nil, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepFwd_lt (by omega : m1 < m2 + 1)]
        · rw [evalStepFwd_eq_true, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
    · by_cases h2 : s < m2
      · rw [evalStepFwd_lt h2, evalStepFwd_gt (by omega : m1 < s),
            evalStepFwd_lt (by omega : s + 1 < m2 + 1)]
      · by_cases he2 : s = m2
        · subst s
          rw [evalStepFwd_gt hlt]
          cases stk with
          | nil =>
            rw [evalStepFwd_eq_nil, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_nil]
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false, evalStepFwd_gt hlt, evalStepFwd_eq_false]
            · rw [evalStepFwd_eq_true, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_true]
        · have hgt2 : m2 < s := by omega
          rw [evalStepFwd_gt hgt2, evalStepFwd_gt (by omega : m1 < s + 1),
              evalStepFwd_gt (by omega : m1 < s), evalStepFwd_gt (by omega : m2 + 1 < s + 1)]

/-- Unit mixed-direction commutation (Case `m1 < m2`):
    `f_{m2} (f_{m1}^{-1} x) = f_{m1}^{-1} (f_{m2 + 1} x)`. -/
theorem unit_commute_lt {m1 m2 : Nat} (hlt : m1 < m2) (x : CanonPoint) :
    evalStepFwd m2 (evalStepBwd m1 x) = evalStepBwd m1 (evalStepFwd (m2 + 1) x) := by
  have h := thompson_F_relation hlt (evalStepBwd m1 x)
  rw [evalStepFwd_evalStepBwd] at h
  have h2 := congrArg (evalStepBwd m1) h
  rw [evalStepBwd_evalStepFwd] at h2
  exact h2

/-- Unit mixed-direction commutation (Case `m2 < m1`):
    `f_{m2} (f_{m1}^{-1} x) = f_{m1 + 1}^{-1} (f_{m2} x)`. -/
theorem unit_commute_gt {m1 m2 : Nat} (hlt : m2 < m1) (x : CanonPoint) :
    evalStepFwd m2 (evalStepBwd m1 x) = evalStepBwd (m1 + 1) (evalStepFwd m2 x) := by
  have h := thompson_F_relation hlt (evalStepBwd m1 x)
  rw [evalStepFwd_evalStepBwd] at h
  have h2 := congrArg (evalStepBwd (m1 + 1)) h.symm
  rw [evalStepBwd_evalStepFwd] at h2
  exact h2

theorem evalStepFwd_iterStepBwd_lt {m1 m2 : Nat} (hlt : m1 < m2) (k1 : Nat) (x : CanonPoint) :
    evalStepFwd m2 (iterStepBwd m1 k1 x) = iterStepBwd m1 k1 (evalStepFwd (m2 + k1) x) := by
  induction k1 generalizing m2 x with
  | zero => simp [iterStepBwd]
  | succ k1 ih =>
    simp only [iterStepBwd]
    rw [unit_commute_lt hlt, ih (by omega : m1 < m2 + 1)]
    have h : m2 + 1 + k1 = m2 + (k1 + 1) := by omega
    rw [h]

theorem iterStepFwd_iterStepBwd_lt {m1 m2 : Nat} (hlt : m1 < m2) (k1 k2 : Nat) (x : CanonPoint) :
    iterStepFwd m2 k2 (iterStepBwd m1 k1 x) = iterStepBwd m1 k1 (iterStepFwd (m2 + k1) k2 x) := by
  induction k2 with
  | zero => rfl
  | succ k2 ih =>
    simp only [iterStepFwd]
    rw [ih, evalStepFwd_iterStepBwd_lt hlt]

theorem evalStepFwd_iterStepBwd_gt {m1 m2 : Nat} (hlt : m2 < m1) (k1 : Nat) (x : CanonPoint) :
    evalStepFwd m2 (iterStepBwd m1 k1 x) = iterStepBwd (m1 + 1) k1 (evalStepFwd m2 x) := by
  induction k1 generalizing x with
  | zero => rfl
  | succ k1 ih =>
    simp only [iterStepBwd]
    rw [unit_commute_gt hlt, ih]

theorem iterStepFwd_iterStepBwd_gt {m1 m2 : Nat} (hlt : m2 < m1) (k1 k2 : Nat) (x : CanonPoint) :
    iterStepFwd m2 k2 (iterStepBwd m1 k1 x) = iterStepBwd (m1 + k2) k1 (iterStepFwd m2 k2 x) := by
  induction k2 with
  | zero => rfl
  | succ k2 ih =>
    simp only [iterStepFwd]
    rw [ih, evalStepFwd_iterStepBwd_gt (by omega : m2 < m1 + k2)]
    have h : m1 + k2 + 1 = m1 + (k2 + 1) := by omega
    rw [h]

/-- **Theorem (`_push_shift` Total Disjoint Commutation, Case `m1 < m2`):**
    Matches `gc_safe_rope_lambdascope.py` lines 438–439 with ZERO guards and ZERO croissants:
    `evalBShift ⟨m2, k2⟩ (evalBShift ⟨m1, -k1⟩ x) = evalBShift ⟨m1, -k1⟩ (evalBShift ⟨m2 + k1, k2⟩ x)`. -/
theorem push_shift_commute_lt {m1 m2 : Nat} (hlt : m1 < m2) (k1 k2 : Nat) (x : CanonPoint) :
    evalBShift ⟨m2, (k2 : Int)⟩ (evalBShift ⟨m1, -(k1 : Int)⟩ x) =
      evalBShift ⟨m1, -(k1 : Int)⟩ (evalBShift ⟨m2 + k1, (k2 : Int)⟩ x) := by
  unfold evalBShift
  by_cases hk1 : k1 = 0
  · subst hk1; simp [iterStepFwd]
  · have hneg : ¬ (0 ≤ -(k1 : Int)) := by omega
    have hpos : (0 : Int) ≤ (k2 : Int) := Int.natCast_nonneg k2
    simp only [hneg, hpos, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
    exact iterStepFwd_iterStepBwd_lt hlt k1 k2 x

/-- **Theorem (`_push_shift` Total Disjoint Commutation, Case `m2 < m1`):**
    Matches `gc_safe_rope_lambdascope.py` lines 440–441 with ZERO guards and ZERO croissants:
    `evalBShift ⟨m2, k2⟩ (evalBShift ⟨m1, -k1⟩ x) = evalBShift ⟨m1 + k2, -k1⟩ (evalBShift ⟨m2, k2⟩ x)`. -/
theorem push_shift_commute_gt {m1 m2 : Nat} (hlt : m2 < m1) (k1 k2 : Nat) (x : CanonPoint) :
    evalBShift ⟨m2, (k2 : Int)⟩ (evalBShift ⟨m1, -(k1 : Int)⟩ x) =
      evalBShift ⟨m1 + k2, -(k1 : Int)⟩ (evalBShift ⟨m2, (k2 : Int)⟩ x) := by
  unfold evalBShift
  by_cases hk1 : k1 = 0
  · subst hk1; simp [iterStepFwd]
  · have hneg : ¬ (0 ≤ -(k1 : Int)) := by omega
    have hpos : (0 : Int) ≤ (k2 : Int) := Int.natCast_nonneg k2
    simp only [hneg, hpos, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
    exact iterStepFwd_iterStepBwd_gt hlt k1 k2 x

/-! ## 5. 5-Kind `LSRope` AST, `lift` Equivariance & Universal `beta` Dichotomy -/

/-- Exact 5-kind Pure-$F^+$ Lambdascope `LSSafeRope` AST (`gc_safe_rope_lambdascope.py` L259):
    `id | bshift | cat | rev | lift` (ZERO croissants, ZERO `all_safe` bit!). -/
inductive LSRope where
  | id
  | bshift (op : BShiftOp)
  | cat (l r : LSRope)
  | rev (child : LSRope)
  | lift (child : LSRope) (d : Nat)
  deriving Repr, DecidableEq

/-- Directional total evaluator for `LSRope` (`isRev = false` forward, `isRev = true` inverse). -/
def evalLSRopeDir : LSRope → Bool → CanonPoint → CanonPoint
  | .id, _, x => x
  | .bshift op, false, x => evalBShift op x
  | .bshift op, true, x => evalBShift (bshiftInv op) x
  | .cat l r, false, x => evalLSRopeDir r false (evalLSRopeDir l false x)
  | .cat l r, true, x => evalLSRopeDir l true (evalLSRopeDir r true x)
  | .rev child, isRev, x => evalLSRopeDir child (!isRev) x
  | .lift child d, isRev, x =>
    if x.slot < d then x
    else
      let y := evalLSRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩
      ⟨y.slot + d, y.stk, y.canon⟩

/-- Total forward evaluation of `LSRope` on `CanonPoint`. -/
def evalLSRope (r : LSRope) (x : CanonPoint) : CanonPoint :=
  evalLSRopeDir r false x

@[simp] theorem evalLSRope_id (x : CanonPoint) : evalLSRope .id x = x := rfl

@[simp] theorem evalLSRope_bshift (op : BShiftOp) (x : CanonPoint) :
    evalLSRope (.bshift op) x = evalBShift op x := rfl

@[simp] theorem evalLSRope_cat (l r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat l r) x = evalLSRope r (evalLSRope l x) := rfl

/-- **Exact Total Bijection of `LSRope` & `rev`:** -/
theorem evalLSRopeDir_inv (r : LSRope) (isRev : Bool) (x : CanonPoint) :
    evalLSRopeDir r (!isRev) (evalLSRopeDir r isRev x) = x := by
  induction r generalizing isRev x with
  | id => rfl
  | bshift op =>
    cases isRev
    · simp only [evalLSRopeDir, Bool.not_false]
      exact evalBShift_inv_right op x
    · simp only [evalLSRopeDir, Bool.not_true]
      exact evalBShift_inv_left op x
  | cat l r ihl ihr =>
    cases isRev
    · simp only [evalLSRopeDir, Bool.not_false]
      have h1 := ihr false (evalLSRopeDir l false x)
      simp only [Bool.not_false] at h1
      rw [h1]
      exact ihl false x
    · simp only [evalLSRopeDir, Bool.not_true]
      have h1 := ihl true (evalLSRopeDir r true x)
      simp only [Bool.not_true] at h1
      rw [h1]
      exact ihr true x
  | rev child ih =>
    simp only [evalLSRopeDir]
    exact ih (!isRev) x
  | lift child d ih =>
    simp only [evalLSRopeDir]
    by_cases hlt : x.slot < d
    · simp [hlt]
    · have hnot : ¬ ((evalLSRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by
        omega
      simp only [hlt, hnot, ↓reduceIte, Nat.add_sub_cancel]
      have hinv := ih isRev ⟨x.slot - d, x.stk, x.canon⟩
      apply CanonPoint.ext
      · simp only [hinv]; omega
      · simp only [hinv]

theorem evalLSRope_rev_inv_right (r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat r (.rev r)) x = x :=
  evalLSRopeDir_inv r false x

theorem evalLSRope_rev_inv_left (r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat (.rev r) r) x = x := by
  simpa [evalLSRope, evalLSRopeDir] using evalLSRopeDir_inv r true x

/-- Adding a constant `d` to both slots preserves strict dyadic order `psi`. -/
theorem psi_add_slot_lt_iff (d : Nat) (a b : CanonPoint) :
    (psi ⟨a.slot + d, a.stk, a.canon⟩).lt (psi ⟨b.slot + d, b.stk, b.canon⟩) ↔
      (psi a).lt (psi b) := by
  unfold DyadicQ.lt psi psiRaw
  simp only [Nat.add_mul]
  have hc : d * 2 ^ a.stk.length * 2 ^ b.stk.length =
      d * 2 ^ b.stk.length * 2 ^ a.stk.length := by ac_rfl
  rw [hc]
  omega

/-- **Exact Strict Order-Preservation of EVERY 5-Kind `LSRope`:** -/
theorem evalLSRopeDir_lt_iff (r : LSRope) (isRev : Bool) (x y : CanonPoint) :
    (psi (evalLSRopeDir r isRev x)).lt (psi (evalLSRopeDir r isRev y)) ↔ (psi x).lt (psi y) := by
  induction r generalizing isRev x y with
  | id => rfl
  | bshift op =>
    cases isRev <;> simp [evalLSRopeDir, evalBShift_lt_iff]
  | cat l r ihl ihr =>
    cases isRev
    · simp only [evalLSRopeDir]
      rw [ihr false, ihl false]
    · simp only [evalLSRopeDir]
      rw [ihl true, ihr true]
  | rev child ih =>
    simp only [evalLSRopeDir]
    exact ih (!isRev) x y
  | lift child d ih =>
    simp only [evalLSRopeDir]
    by_cases hx : x.slot < d <;> by_cases hy : y.slot < d
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceIte]
      have h1 : (psi x).lt (psi y) := psi_lt_of_slot_lt (by omega)
      let y' := evalLSRopeDir child isRev ⟨y.slot - d, y.stk, y.canon⟩
      have h2 : (psi x).lt (psi ⟨y'.slot + d, y'.stk, y'.canon⟩) :=
        psi_lt_of_slot_lt (by simp; omega)
      exact ⟨fun _ => h1, fun _ => h2⟩
    · simp only [hx, hy, ↓reduceIte]
      have h1 : (psi y).lt (psi x) := psi_lt_of_slot_lt (by omega)
      let x' := evalLSRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩
      have h2 : (psi y).lt (psi ⟨x'.slot + d, x'.stk, x'.canon⟩) :=
        psi_lt_of_slot_lt (by simp; omega)
      exact ⟨fun hc => absurd hc (DyadicQ.lt_asymm h2), fun hc => absurd hc (DyadicQ.lt_asymm h1)⟩
    · simp only [hx, hy, ↓reduceIte]
      rw [psi_add_slot_lt_iff, ih isRev]
      have hx' : x = ⟨(x.slot - d) + d, x.stk, x.canon⟩ := CanonPoint.ext (by simp; omega) rfl
      have hy' : y = ⟨(y.slot - d) + d, y.stk, y.canon⟩ := CanonPoint.ext (by simp; omega) rfl
      have hsub := psi_add_slot_lt_iff d ⟨x.slot - d, x.stk, x.canon⟩ ⟨y.slot - d, y.stk, y.canon⟩
      simp only [] at hsub
      rw [← hx', ← hy'] at hsub
      exact hsub.symm

theorem evalLSRope_lt_iff (r : LSRope) (x y : CanonPoint) :
    (psi (evalLSRope r x)).lt (psi (evalLSRope r y)) ↔ (psi x).lt (psi y) :=
  evalLSRopeDir_lt_iff r false x y

/-! ### `lift(child, d)` Equivariance & Homomorphism Laws -/

/-- **Theorem (`lift(child, d)` Equivariance):**
    Evaluating `lift(r, d)` at `(s + d, stk)` equals `(s' + d, stk')` where
    `(s', stk') = eval r (s, stk)`. -/
theorem evalLSRope_lift_equivariant (r : LSRope) (d s : Nat) (stk : List Bool)
    (hcan : stripOnes stk = stk) :
    let y := evalLSRope r ⟨s, stk, hcan⟩
    evalLSRope (.lift r d) ⟨s + d, stk, hcan⟩ = ⟨y.slot + d, y.stk, y.canon⟩ := by
  have hnot : ¬ (s + d < d) := by omega
  simp [evalLSRope, evalLSRopeDir, hnot]

/-- Below the lift threshold (`x.slot < d`), `lift(r, d)` is the identity. -/
theorem evalLSRope_lift_below (r : LSRope) (d : Nat) (x : CanonPoint) (hlt : x.slot < d) :
    evalLSRope (.lift r d) x = x := by
  simp [evalLSRope, evalLSRopeDir, hlt]

theorem evalStepFwd_lift (m d : Nat) (x : CanonPoint) :
    evalStepFwd (m + d) x =
      if x.slot < d then x
      else
        let y := evalStepFwd m ⟨x.slot - d, x.stk, x.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases hd : s < d
  · simp only [hd, ↓reduceIte]
    exact evalStepFwd_lt (by omega : s < m + d) stk hcan
  · simp only [hd, ↓reduceIte]
    by_cases hlt : s - d < m
    · rw [evalStepFwd_lt (by omega : s < m + d), evalStepFwd_lt hlt]
      exact CanonPoint.ext (by simp; omega) rfl
    · by_cases heq : s - d = m
      · have hs : s = m + d := by omega
        subst s
        have hsd : m + d - d = m := Nat.add_sub_cancel m d
        rw [hsd]
        cases stk with
        | nil =>
          rw [evalStepFwd_eq_nil, evalStepFwd_eq_nil]
          exact CanonPoint.ext (by simp; omega) rfl
        | cons b rest =>
          cases b
          · rw [evalStepFwd_eq_false, evalStepFwd_eq_false]
          · rw [evalStepFwd_eq_true, evalStepFwd_eq_true]
            exact CanonPoint.ext (by simp; omega) rfl
      · have hgt : m < s - d := by omega
        rw [evalStepFwd_gt (by omega : m + d < s), evalStepFwd_gt hgt]
        exact CanonPoint.ext (by simp; omega) rfl

theorem evalStepBwd_lift (m d : Nat) (x : CanonPoint) :
    evalStepBwd (m + d) x =
      if x.slot < d then x
      else
        let y := evalStepBwd m ⟨x.slot - d, x.stk, x.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  have hinj : ∀ a b : CanonPoint, evalStepFwd (m + d) a = evalStepFwd (m + d) b → a = b := by
    intro a b h
    have := congrArg (evalStepBwd (m + d)) h
    rwa [evalStepBwd_evalStepFwd, evalStepBwd_evalStepFwd] at this
  apply hinj
  rw [evalStepFwd_evalStepBwd, evalStepFwd_lift]
  by_cases hd : x.slot < d
  · simp [hd]
  · have hnot : ¬ ((evalStepBwd m ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by omega
    simp only [hd, hnot, ↓reduceIte, Nat.add_sub_cancel]
    have hinv := evalStepFwd_evalStepBwd m ⟨x.slot - d, x.stk, x.canon⟩
    apply CanonPoint.ext
    · simp only [hinv]; omega
    · simp only [hinv]

/-- **`lift` on a `bshift` equals shifting its generator index by `+d`:** -/
theorem evalLSRope_lift_bshift (m : Nat) (k : Int) (d : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.bshift ⟨m, k⟩) d) x = evalLSRope (.bshift ⟨m + d, k⟩) x := by
  have hiterF : ∀ n z, iterStepFwd (m + d) n z =
      if z.slot < d then z
      else
        let y := iterStepFwd m n ⟨z.slot - d, z.stk, z.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
    intro n
    induction n with
    | zero =>
      intro z
      by_cases hd : z.slot < d
      · simp [iterStepFwd, hd]
      · simp only [iterStepFwd, hd, ↓reduceIte]
        exact CanonPoint.ext (by simp; omega) rfl
    | succ n ih =>
      intro z
      simp only [iterStepFwd]
      rw [ih, evalStepFwd_lift]
      by_cases hd : z.slot < d
      · simp [hd]
      · have hnot : ¬ ((iterStepFwd m n ⟨z.slot - d, z.stk, z.canon⟩).slot + d < d) := by omega
        simp only [hd, hnot, ↓reduceIte, Nat.add_sub_cancel]
  have hiterB : ∀ n z, iterStepBwd (m + d) n z =
      if z.slot < d then z
      else
        let y := iterStepBwd m n ⟨z.slot - d, z.stk, z.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
    intro n
    induction n with
    | zero =>
      intro z
      by_cases hd : z.slot < d
      · simp [iterStepBwd, hd]
      · simp only [iterStepBwd, hd, ↓reduceIte]
        exact CanonPoint.ext (by simp; omega) rfl
    | succ n ih =>
      intro z
      simp only [iterStepBwd]
      rw [ih, evalStepBwd_lift]
      by_cases hd : z.slot < d
      · simp [hd]
      · have hnot : ¬ ((iterStepBwd m n ⟨z.slot - d, z.stk, z.canon⟩).slot + d < d) := by omega
        simp only [hd, hnot, ↓reduceIte, Nat.add_sub_cancel]
  simp only [evalLSRope, evalLSRopeDir, evalBShift]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    exact (hiterF k.toNat x).symm
  · simp only [hk, ↓reduceIte]
    exact (hiterB (-k).toNat x).symm

/-- `lift` distributes over `cat`, `rev`, and nested `lift`. -/
theorem evalLSRope_lift_cat (a b : LSRope) (d : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.cat a b) d) x = evalLSRope (.cat (.lift a d) (.lift b d)) x := by
  simp only [evalLSRope, evalLSRopeDir]
  by_cases hd : x.slot < d
  · simp [hd]
  · have hnot : ¬ ((evalLSRopeDir a false ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by omega
    simp [hd, hnot]

theorem evalLSRope_lift_rev (a : LSRope) (d : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.rev a) d) x = evalLSRope (.rev (.lift a d)) x := rfl

theorem evalLSRope_lift_lift (a : LSRope) (d1 d2 : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.lift a d1) d2) x = evalLSRope (.lift a (d1 + d2)) x := by
  simp only [evalLSRope, evalLSRopeDir]
  by_cases h2 : x.slot < d2
  · have h12 : x.slot < d1 + d2 := by omega
    simp [h2, h12]
  · by_cases h1 : x.slot - d2 < d1
    · have h12 : x.slot < d1 + d2 := by omega
      simp only [h2, h1, h12, ↓reduceIte]
      exact CanonPoint.ext (by simp; omega) rfl
    · have h12 : ¬ x.slot < d1 + d2 := by omega
      have hsub : x.slot - d2 - d1 = x.slot - (d1 + d2) := by omega
      simp only [h2, h1, h12, ↓reduceIte, hsub]
      exact CanonPoint.ext (by simp; omega) rfl

/-! ### Universal `beta` Dichotomy Theorem (Sprint 15D Section 1.3) -/

/-- Lambdascope `DEL_0` forward delimiter: `mk_bshift(0, 1, True)` = $f_0^{-1}$
    (`gc_safe_rope_lambdascope.py` L1087). -/
def del0 : LSRope := .bshift ⟨0, -1⟩

theorem evalLSRope_del0 (x : CanonPoint) : evalLSRope del0 x = evalStepBwd 0 x := rfl

/-- Predicate: every `bshift` generator inside `r` has effective index `≥ 1`. -/
def AllGe1 : LSRope → Prop
  | .id => True
  | .bshift op => 1 ≤ op.m
  | .cat l r => AllGe1 l ∧ AllGe1 r
  | .rev child => AllGe1 child
  | .lift child d => 1 ≤ d ∨ AllGe1 child

/-- Semantic characterization: `f` fixes every point in slot `0` and maps `slot ≥ 1` into `slot ≥ 1`. -/
def FixesSlotZero (f : CanonPoint → CanonPoint) : Prop :=
  (∀ x : CanonPoint, x.slot = 0 → f x = x) ∧
  (∀ x : CanonPoint, 1 ≤ x.slot → 1 ≤ (f x).slot)

/-- Every `AllGe1` rope satisfies `FixesSlotZero` (in both forward and reverse directions). -/
theorem allGe1_fixesSlotZero_dir (r : LSRope) (hr : AllGe1 r) (isRev : Bool) :
    FixesSlotZero (evalLSRopeDir r isRev) := by
  induction r generalizing isRev with
  | id => exact ⟨fun _ _ => rfl, fun _ h => h⟩
  | bshift op =>
    have hm : 1 ≤ op.m := hr
    have hF : ∀ x : CanonPoint, x.slot = 0 → evalStepFwd op.m x = x := by
      rintro ⟨s, stk, hcan⟩ hx; simp only [] at hx; rw [evalStepFwd_lt (by omega : s < op.m)]
    have hF1 : ∀ x : CanonPoint, 1 ≤ x.slot → 1 ≤ (evalStepFwd op.m x).slot := by
      rintro ⟨s, stk, hcan⟩ hx; simp only [] at hx
      by_cases hlt : s < op.m
      · rw [evalStepFwd_lt hlt]; exact hx
      · by_cases heq : s = op.m
        · subst s
          cases stk with
          | nil => rw [evalStepFwd_eq_nil]; simp
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false]; simp; omega
            · rw [evalStepFwd_eq_true]; simp
        · rw [evalStepFwd_gt (by omega : op.m < s)]; simp
    have hB : ∀ x : CanonPoint, x.slot = 0 → evalStepBwd op.m x = x := by
      rintro ⟨s, stk, hcan⟩ hx; simp only [] at hx; rw [evalStepBwd_lt (by omega : s < op.m)]
    have hB1 : ∀ x : CanonPoint, 1 ≤ x.slot → 1 ≤ (evalStepBwd op.m x).slot := by
      rintro ⟨s, stk, hcan⟩ hx; simp only [] at hx
      by_cases hlt : s < op.m
      · rw [evalStepBwd_lt hlt]; exact hx
      · by_cases heq : s = op.m
        · subst s; rw [evalStepBwd_eq]; simp; omega
        · by_cases heq1 : s = op.m + 1
          · subst s
            cases stk with
            | nil => rw [evalStepBwd_eq1_nil]; simp; omega
            | cons b rest => rw [evalStepBwd_eq1_cons]; simp; omega
          · rw [evalStepBwd_gt1 (by omega : op.m + 1 < s)]; simp; omega
    have hiterF : ∀ n, FixesSlotZero (iterStepFwd op.m n) := by
      intro n; induction n with
      | zero => exact ⟨fun _ _ => rfl, fun _ h => h⟩
      | succ n ih => exact ⟨fun x hx => by simp [iterStepFwd, ih.1 x hx, hF x hx],
                            fun x hx => hF1 _ (ih.2 x hx)⟩
    have hiterB : ∀ n, FixesSlotZero (iterStepBwd op.m n) := by
      intro n; induction n with
      | zero => exact ⟨fun _ _ => rfl, fun _ h => h⟩
      | succ n ih => exact ⟨fun x hx => by simp [iterStepBwd, ih.1 x hx, hB x hx],
                            fun x hx => hB1 _ (ih.2 x hx)⟩
    cases isRev
    · simp only [evalLSRopeDir, evalBShift]
      split
      · exact hiterF _
      · exact hiterB _
    · simp only [evalLSRopeDir, evalBShift, bshiftInv]
      split
      · exact hiterF _
      · exact hiterB _
  | cat l r ihl ihr =>
    rcases hr with ⟨hl, hr'⟩
    have fl := ihl hl isRev
    have fr := ihr hr' isRev
    cases isRev
    · exact ⟨fun x hx => by simp [evalLSRopeDir, fl.1 x hx, fr.1 x hx],
             fun x hx => fr.2 _ (fl.2 x hx)⟩
    · exact ⟨fun x hx => by simp [evalLSRopeDir, fr.1 x hx, fl.1 x hx],
             fun x hx => fl.2 _ (fr.2 x hx)⟩
  | rev child ih =>
    exact ih hr (!isRev)
  | lift child d ih =>
    rcases hr with hd | hc
    · refine ⟨?_, ?_⟩
      · intro x hx
        have hlt : x.slot < d := by omega
        simp [evalLSRopeDir, hlt]
      · intro x hx
        simp only [evalLSRopeDir]
        split
        · exact hx
        · simp; omega
    · cases d with
      | zero =>
        have fc := ih hc isRev
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [evalLSRopeDir, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          have hfx := fc.1 x hx
          apply CanonPoint.ext <;> simp [hfx]
        · intro x hx
          simp only [evalLSRopeDir, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          exact fc.2 x hx
      | succ d' =>
        refine ⟨?_, ?_⟩
        · intro x hx
          have hlt : x.slot < d' + 1 := by omega
          simp [evalLSRopeDir, hlt]
        · intro x hx
          simp only [evalLSRopeDir]
          split
          · exact hx
          · simp; omega

/-- **Key Algebraic Commutation with `del0`:**
    For ANY `r : LSRope` satisfying `FixesSlotZero (evalLSRope r)` (in particular any `AllGe1 r`),
    `cat (lift r 1) del0` and `cat del0 r` are pointwise identical on EVERY `CanonPoint`! -/
theorem lift_del0_commute (r : LSRope) (hr : FixesSlotZero (evalLSRope r)) (x : CanonPoint) :
    evalLSRope (.cat (.lift r 1) del0) x = evalLSRope (.cat del0 r) x := by
  simp only [evalLSRope_cat, evalLSRope_del0]
  rcases x with ⟨s, stk, hcan⟩
  cases s with
  | zero =>
    rw [evalLSRope_lift_below r 1 ⟨0, stk, hcan⟩ (by simp)]
    rw [evalStepBwd_eq 0]
    exact (hr.1 _ rfl).symm
  | succ s' =>
    cases s' with
    | zero =>
      have h1 := evalLSRope_lift_equivariant r 1 0 stk hcan
      simp only [Nat.zero_add] at h1
      rw [h1, hr.1 ⟨0, stk, hcan⟩ rfl]
      cases stk with
      | nil =>
        rw [evalStepBwd_eq1_nil 0]
        exact (hr.1 _ rfl).symm
      | cons b rest =>
        rw [evalStepBwd_eq1_cons 0]
        exact (hr.1 _ rfl).symm
    | succ s'' =>
      have h2 := evalLSRope_lift_equivariant r 1 (s'' + 1) stk hcan
      rw [h2]
      have hy : 1 ≤ (evalLSRope r ⟨s'' + 1, stk, hcan⟩).slot :=
        hr.2 ⟨s'' + 1, stk, hcan⟩ (by simp)
      rw [evalStepBwd_gt1 (by omega : 0 + 1 < (evalLSRope r ⟨s'' + 1, stk, hcan⟩).slot + 1),
          evalStepBwd_gt1 (by omega : 0 + 1 < s'' + 1 + 1)]
      exact CanonPoint.ext (by simp) rfl

/-- Pure-$F^+$ positive (push-only) ropes: compositions of `bshift m k` (`k ≥ 0`) and `lift`. -/
inductive PushOnly : LSRope → Prop where
  | id : PushOnly .id
  | bshift {m : Nat} {k : Int} (hk : 0 ≤ k) : PushOnly (.bshift ⟨m, k⟩)
  | cat {l r : LSRope} (hl : PushOnly l) (hr : PushOnly r) : PushOnly (.cat l r)
  | lift {child : LSRope} {d : Nat} (hc : PushOnly child) : PushOnly (.lift child d)

/-- Pure-$F^+$ negative (pull-only) ropes: compositions of `bshift m k` (`k ≤ 0`) and `lift`. -/
inductive PullOnly : LSRope → Prop where
  | id : PullOnly .id
  | bshift {m : Nat} {k : Int} (hk : k ≤ 0) : PullOnly (.bshift ⟨m, k⟩)
  | cat {l r : LSRope} (hl : PullOnly l) (hr : PullOnly r) : PullOnly (.cat l r)
  | lift {child : LSRope} {d : Nat} (hc : PullOnly child) : PullOnly (.lift child d)

theorem evalStepFwd_slot_le (m : Nat) (x : CanonPoint) : x.slot ≤ (evalStepFwd m x).slot := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases h1 : s < m
  · rw [evalStepFwd_lt h1]; exact Nat.le_refl _
  · by_cases h2 : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil]; simp
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false]; simp
        · rw [evalStepFwd_eq_true]; simp
    · rw [evalStepFwd_gt (by omega : m < s)]; simp

theorem evalStepFwd_nil_stk (m s : Nat) : (evalStepFwd m ⟨s, [], rfl⟩).stk = [] := by
  by_cases h1 : s < m
  · rw [evalStepFwd_lt h1]
  · by_cases h2 : s = m
    · subst s; rw [evalStepFwd_eq_nil]
    · rw [evalStepFwd_gt (by omega : m < s)]

theorem evalStepBwd_slot_zero (m : Nat) (x : CanonPoint) (hx : x.slot = 0) :
    (evalStepBwd m x).slot = 0 := by
  rcases x with ⟨s, stk, hcan⟩
  simp only [] at hx; subst s
  cases m with
  | zero => rw [evalStepBwd_eq]
  | succ m' => rw [evalStepBwd_lt (by omega : 0 < m' + 1)]

theorem pushOnly_slot_le_and_nil {r : LSRope} (hr : PushOnly r) :
    (∀ x : CanonPoint, x.slot ≤ (evalLSRope r x).slot) ∧
    (∀ s : Nat, (evalLSRope r ⟨s, [], rfl⟩).stk = []) := by
  induction hr with
  | id => exact ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩
  | @bshift m k hk =>
    have hiter : ∀ n, (∀ x, x.slot ≤ (iterStepFwd m n x).slot) ∧
        (∀ s, (iterStepFwd m n ⟨s, [], rfl⟩).stk = []) := by
      intro n; induction n with
      | zero => exact ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩
      | succ n ih =>
        refine ⟨fun x => Nat.le_trans (ih.1 x) (evalStepFwd_slot_le m _), fun s => ?_⟩
        simp only [iterStepFwd]
        have hstk := ih.2 s
        have heq : iterStepFwd m n ⟨s, [], rfl⟩ = ⟨(iterStepFwd m n ⟨s, [], rfl⟩).slot, [], rfl⟩ :=
          CanonPoint.ext rfl hstk
        rw [heq]
        exact evalStepFwd_nil_stk m _
    simpa [evalLSRope, evalLSRopeDir, evalBShift, hk] using hiter k.toNat
  | cat _ _ ihl ihr =>
    refine ⟨fun x => Nat.le_trans (ihl.1 x) (ihr.1 _), fun s => ?_⟩
    simp only [evalLSRope_cat]
    have h1 := ihl.2 s
    have heq : evalLSRope _ ⟨s, [], rfl⟩ = ⟨(evalLSRope _ ⟨s, [], rfl⟩).slot, [], rfl⟩ :=
      CanonPoint.ext rfl h1
    rw [heq]
    exact ihr.2 _
  | @lift child d _ ih =>
    refine ⟨?_, ?_⟩
    · intro x
      simp only [evalLSRope, evalLSRopeDir]
      by_cases hd : x.slot < d
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        have h := ih.1 ⟨x.slot - d, x.stk, x.canon⟩
        simp only [evalLSRope] at h
        omega
    · intro s
      simp only [evalLSRope, evalLSRopeDir]
      split
      · rfl
      · exact ih.2 (s - d)

theorem pullOnly_preserves_slot_zero {r : LSRope} (hr : PullOnly r) :
    ∀ x : CanonPoint, x.slot = 0 → (evalLSRope r x).slot = 0 := by
  induction hr with
  | id => intro _ hx; exact hx
  | @bshift m k hk =>
    intro x hx
    simp only [evalLSRope, evalLSRopeDir, evalBShift]
    by_cases hk0 : k = 0
    · subst hk0; simp [iterStepFwd, hx]
    · have hneg : ¬ (0 ≤ k) := by omega
      simp only [hneg, ↓reduceIte]
      have hiter : ∀ n, (iterStepBwd m n x).slot = 0 := by
        intro n; induction n with
        | zero => exact hx
        | succ n ih => exact evalStepBwd_slot_zero m _ ih
      exact hiter (-k).toNat
  | cat _ _ ihl ihr =>
    intro x hx
    exact ihr _ (ihl x hx)
  | @lift child d _ ih =>
    intro x hx
    simp only [evalLSRope, evalLSRopeDir]
    cases d with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      exact ih x hx
    | succ d' =>
      simp [hx]

/-- Any `PushOnly` rope mapping `(0, [])` into slot `0` must satisfy `FixesSlotZero`! -/
theorem pushOnly_zero_slot_implies_fixesSlotZero {r : LSRope} (hr : PushOnly r)
    (h0 : (evalLSRope r CanonPoint.zero).slot = 0) :
    FixesSlotZero (evalLSRope r) := by
  induction hr with
  | id => exact ⟨fun _ _ => rfl, fun _ h => h⟩
  | @bshift m k hk =>
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨fun x _ => by simp [evalLSRope, evalLSRopeDir, evalBShift, iterStepFwd],
             fun x hx => by simpa [evalLSRope, evalLSRopeDir, evalBShift, iterStepFwd] using hx⟩
    · have hm1 : 1 ≤ m := by
        by_cases hm0 : m = 0
        · subst hm0
          have hge1 : 1 ≤ (iterStepFwd 0 k.toNat CanonPoint.zero).slot := by
            cases hk' : k.toNat with
            | zero => omega
            | succ n =>
              rw [iterStepFwd_succ_inner]
              have hstep : evalStepFwd 0 CanonPoint.zero = ⟨1, [], rfl⟩ := evalStepFwd_eq_nil 0
              rw [hstep]
              have hle : ∀ j z, z.slot ≤ (iterStepFwd 0 j z).slot := by
                intro j; induction j with
                | zero => intro _; exact Nat.le_refl _
                | succ j ihj => intro z; exact Nat.le_trans (ihj z) (evalStepFwd_slot_le 0 _)
              have := hle n ⟨1, [], rfl⟩
              exact this
          simp only [evalLSRope, evalLSRopeDir, evalBShift, hk, ↓reduceIte] at h0
          omega
        · omega
      exact allGe1_fixesSlotZero_dir (.bshift ⟨m, k⟩) hm1 false
  | @cat l r hl hr' ihl ihr =>
    simp only [evalLSRope_cat] at h0
    have hl_le := (pushOnly_slot_le_and_nil hl).1 CanonPoint.zero
    have hr_le := (pushOnly_slot_le_and_nil hr').1 (evalLSRope l CanonPoint.zero)
    have hl0 : (evalLSRope l CanonPoint.zero).slot = 0 := by omega
    have hlstk : (evalLSRope l CanonPoint.zero).stk = [] :=
      (pushOnly_slot_le_and_nil hl).2 0
    have hleq : evalLSRope l CanonPoint.zero = CanonPoint.zero :=
      CanonPoint.ext hl0 hlstk
    rw [hleq] at h0
    have fl := ihl hl0
    have fr := ihr h0
    exact ⟨fun x hx => by simp [evalLSRope_cat, fl.1 x hx, fr.1 x hx],
           fun x hx => fr.2 _ (fl.2 x hx)⟩
  | @lift child d hc ih =>
    cases d with
    | zero =>
      have hc0 : (evalLSRope child CanonPoint.zero).slot = 0 := by
        simpa [evalLSRope, evalLSRopeDir, CanonPoint.zero] using h0
      have fc := ih hc0
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [evalLSRope, evalLSRopeDir, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        have hfx := fc.1 x hx
        apply CanonPoint.ext <;> simp [evalLSRope] at hfx <;> simp [hfx]
      · intro x hx
        simp only [evalLSRope, evalLSRopeDir, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        exact fc.2 x hx
    | succ d' =>
      refine ⟨?_, ?_⟩
      · intro x hx
        have hlt : x.slot < d' + 1 := by omega
        simp [evalLSRope, evalLSRopeDir, hlt]
      · intro x hx
        simp only [evalLSRope, evalLSRopeDir]
        split
        · exact hx
        · simp; omega

/-- **Universal $O(1)$ Lambdascope `beta` Dichotomy Theorem (Sprint 15D Section 1.3):**
    For ANY minimal Ore decomposition `w = cat L R` (`PushOnly L`, `PullOnly R`, and
    Ore minimality `FixesSlotZero (evalLSRope L) ∨ FixesSlotZero (evalLSRope R)` — implied
    in particular by `AllGe1 L ∨ AllGe1 R`), let the exact Lambdascope `beta` wire be
      `w_beta := cat (cat (lift L 1) del0) R`.
    Then evaluating `w` at the single origin point `(0, [])` decides the exact $O(1)$ formula:
    - If `(evalLSRope w (0, [])).slot = 0`, then `w_beta` is pointwise identical to `cat del0 w`!
    - If `(evalLSRope w (0, [])).slot ≥ 1`, then `w_beta` is pointwise identical to `cat (lift w 1) del0`! -/
theorem universal_beta_dichotomy
    (L R : LSRope)
    (hL : PushOnly L) (hR : PullOnly R)
    (hMin : FixesSlotZero (evalLSRope L) ∨ FixesSlotZero (evalLSRope R)) :
    let w := LSRope.cat L R
    let w_beta := LSRope.cat (LSRope.cat (LSRope.lift L 1) del0) R
    let w_dich :=
      if (evalLSRope w CanonPoint.zero).slot = 0
      then LSRope.cat del0 w
      else LSRope.cat (LSRope.lift w 1) del0
    ∀ x : CanonPoint, evalLSRope w_beta x = evalLSRope w_dich x := by
  intro w w_beta w_dich x
  dsimp only [w_beta, w_dich, w]
  split
  · next hslot0 =>
    have hFixL : FixesSlotZero (evalLSRope L) := by
      rcases hMin with hFL | hFR
      · exact hFL
      · have hL0 : (evalLSRope L CanonPoint.zero).slot = 0 := by
          by_cases hgt : 1 ≤ (evalLSRope L CanonPoint.zero).slot
          · have := hFR.2 _ hgt
            simp only [evalLSRope_cat] at hslot0
            omega
          · omega
        exact pushOnly_zero_slot_implies_fixesSlotZero hL hL0
    simp only [evalLSRope_cat]
    have hcomm := lift_del0_commute L hFixL x
    simp only [evalLSRope_cat] at hcomm
    rw [hcomm]
  · next hslotNe0 =>
    have hFixR : FixesSlotZero (evalLSRope R) := by
      rcases hMin with hFL | hFR
      · exfalso
        have hL0 : evalLSRope L CanonPoint.zero = CanonPoint.zero := hFL.1 _ rfl
        have hR0 : (evalLSRope R CanonPoint.zero).slot = 0 :=
          pullOnly_preserves_slot_zero hR CanonPoint.zero rfl
        simp only [evalLSRope_cat, hL0] at hslotNe0
        exact hslotNe0 hR0
      · exact hFR
    simp only [evalLSRope_cat]
    rw [evalLSRope_lift_cat, evalLSRope_cat]
    have hcomm := lift_del0_commute R hFixR (evalLSRope (.lift L 1) x)
    simp only [evalLSRope_cat] at hcomm
    exact hcomm.symm

/-- Corollary for syntactic Ore minimality (`AllGe1 L ∨ AllGe1 R`). -/
theorem universal_beta_dichotomy_syntactic
    (L R : LSRope)
    (hL : PushOnly L) (hR : PullOnly R)
    (hMin : AllGe1 L ∨ AllGe1 R) :
    let w := LSRope.cat L R
    let w_beta := LSRope.cat (LSRope.cat (LSRope.lift L 1) del0) R
    let w_dich :=
      if (evalLSRope w CanonPoint.zero).slot = 0
      then LSRope.cat del0 w
      else LSRope.cat (LSRope.lift w 1) del0
    ∀ x : CanonPoint, evalLSRope w_beta x = evalLSRope w_dich x :=
  universal_beta_dichotomy L R hL hR (hMin.imp
    (fun h => allGe1_fixesSlotZero_dir L h false)
    (fun h => allGe1_fixesSlotZero_dir R h false))

end S8S10.LambdascopeFPlus
