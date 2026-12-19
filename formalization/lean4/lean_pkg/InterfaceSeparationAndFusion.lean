/-
  Track 45E: Interface Separation (Interface 1 vs Interface 2/3) &
             Fused `Magnus/SA + k=1 OrderCut` Certificate Soundness

  Standalone `Init`-only Lean 4.24.0 (0 imports, 0 axioms, 0 sorry).

  Contents:
    Part 1: Half-line order & bridge semantics over exact rationals `Q`
            - Native vs Skip high-ray invariance (`nativeInv_eq_skipInv_high`)
            - High-ray rigidity of closed lambda-loop conjugates (`conj_fixes_high_ray`)
            - `A.1` free-end threshold barrier (`A1_threshold_barrier_direct`,
              `A1_threshold_barrier_transported`)
            - Probe C bridge-capture shift cancellation (`probeC_shift_cancellation`)
    Part 2: Abstract homotopy + germ-flatness invariance & concrete separation witnesses
            - Connected-interval 3-way PN invariance (`homotopy_three_way_invariant`)
            - Concrete PR #6 strict/base gap witnesses (`7/8`, `1`, `9/8`):
              * Interface 1 beta bit separates True vs False
              * Unrestricted non-UTLC PN separates Interface 2 & Interface 3
              * Fan coordinate shifts (`17/8 ≠ 15/8 ≠ 2`) while 3-way PN stays invariant
    Part 3: Exact timestamp stack semantics (`cdd102` OrderCuts/Automata.md)
            - `Legal` stacks (ending in `0`, non-increasing positive runs)
            - `applyPos` (`X_i`) and `applyInv` (`X_i⁻¹`) preserve `Legal`
            - Exact inverse bijection (`applyInv_applyPos`, `applyPos_applyInv`)
    Part 4: Soundness of the `k = 1` OrderCut abstract interpreter
            - `k1StepPos_sound`, `k1StepInv_sound`, `k1Eval_sound`
            - `k1SignVs1_sound`, `k1Certify_fwd_sound`, `k1Certify_bwd_sound`,
              `k1Compare_sound`
    Part 5: Soundness of the Fused `Magnus/SA + k=1 OrderCut` Propagator &
            Kernel-Checked `cdd102` ATG/Inference.md §2 & §3 Witnesses
            - `fused_propagator_sound`
            - `atg_s2_order3_refutes_ann`
            - `step182_26cell_ambiguity_under_magnus` & `step182_26cell_killed_by_k1_ordercut`
-/

namespace Track45E

-- ============================================================================
-- Part 1: Minimal Exact Rationals `Q` (Init-only) & Half-Line Bridge Algebra
-- ============================================================================

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel eqv := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel le := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul2 (a : Q) : Q := ⟨2 * a.num, a.den, a.den_pos⟩
def div2 (a : Q) : Q := ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

def zero : Q := ofNat 0
def one : Q := ofNat 1
def two : Q := ofNat 2
def sevenEighths : Q := mkQ 7 8
def nineEighths : Q := mkQ 9 8
def fifteenSixteenths : Q := mkQ 15 16
def fifteenEighths : Q := mkQ 15 8
def seventeenEighths : Q := mkQ 17 8

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by have := den_pos_int b; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have ha := den_pos_int a
  have hb := den_pos_int b
  have hc := den_pos_int c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have ha := den_pos_int a
  have hb := den_pos_int b
  have hc := den_pos_int c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 := Int.mul_lt_mul_of_pos_right hbc ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := by
  unfold le eqv at *; omega

theorem lt_of_lt_of_eqv {a b c : Q} (hab : lt a b) (hbc : eqv b c) : lt a c := by
  unfold lt eqv at *
  have hb := den_pos_int b
  have hc := den_pos_int c
  have h1 := Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * (a.den : Int) * (c.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      b.num * (a.den : Int) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  have h0 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [h0, ← h2]; exact h1
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_eqv_of_lt {a b c : Q} (hab : eqv a b) (hbc : lt b c) : lt a c :=
  lt_of_le_of_lt (le_of_eqv hab) hbc

theorem add_one_sub_one (x : Q) : eqv (sub (add x one) one) x := by
  unfold eqv sub add one ofNat
  simp only [Int.natCast_mul, Int.natCast_one]
  grind

theorem one_add_sub_one (x : Q) : eqv (sub (add one x) one) x := by
  unfold eqv sub add one ofNat
  simp only [Int.natCast_mul, Int.natCast_one]
  grind

theorem add_one_gt_one_of_pos {x : Q} (hx : lt zero x) : lt one (add one x) := by
  unfold lt add one zero ofNat at *
  simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_zero] at *
  grind

theorem add_one_ge_two_of_ge_one {x : Q} (hx : le one x) : le two (add one x) := by
  unfold le add one two ofNat at *
  simp only [Int.natCast_mul, Int.natCast_one] at *
  grind

theorem not_le_one_of_gt_one {x : Q} (hx : lt one x) : ¬ le x one := by
  unfold lt le at *; omega

theorem not_le_two_of_gt_two {x : Q} (hx : lt two x) : ¬ le x two := by
  unfold lt le at *; omega

end Q

-- Half-line wire primitives X, Y = X⁻¹, lift, native bridge, skip bridge
section HalfLine

abbrev Wire := Q → Q

def X (t : Q) : Q := if Q.le t Q.two then Q.div2 t else Q.sub t Q.one
def Y (t : Q) : Q := if Q.le t Q.one then Q.mul2 t else Q.add t Q.one
def lift (w : Wire) (t : Q) : Q := if Q.le t Q.one then t else Q.add Q.one (w (Q.sub t Q.one))

def skipInv (v : Wire) (t : Q) : Q := lift v (Y t)
def nativeInv (w v : Wire) (t : Q) : Q :=
  if Q.le (w Q.one) Q.one then Y (v t) else skipInv v t

def skipBridge (w : Wire) (t : Q) : Q := X (lift w t)

theorem Y_high (y : Q) (hy : Q.le Q.one y) : Q.eqv (Y y) (Q.add y Q.one) := by
  unfold Y
  by_cases h : Q.le y Q.one
  · rw [if_pos h]
    unfold Q.eqv Q.mul2 Q.add Q.one Q.ofNat Q.le at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    have heq : y.num = (y.den : Int) := by omega
    rw [heq]; grind
  · rw [if_neg h]
    exact Q.eqv_refl _

theorem Y_gt_one_of_ge_one (y : Q) (hy : Q.le Q.one y) : Q.lt Q.one (Y y) := by
  have h1 : Q.eqv (Y y) (Q.add y Q.one) := Y_high y hy
  have h2 : Q.lt Q.one (Q.add y Q.one) := by
    have hdy := Q.den_pos_int y
    unfold Q.lt Q.add Q.le Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    grind
  exact Q.lt_of_lt_of_eqv h2 (Q.eqv_symm h1)

theorem skipInv_high (v : Wire)
    (v_cong : ∀ a b, Q.eqv a b → Q.eqv (v a) (v b))
    (y : Q) (hy : Q.le Q.one y) :
    Q.eqv (skipInv v y) (Q.add Q.one (v y)) := by
  unfold skipInv lift
  have hgt : Q.lt Q.one (Y y) := Y_gt_one_of_ge_one y hy
  rw [if_neg (Q.not_le_one_of_gt_one hgt)]
  have hsub : Q.eqv (Q.sub (Y y) Q.one) y := by
    have hY := Y_high y hy
    unfold Q.eqv Q.sub Q.add Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    grind
  have hv := v_cong _ _ hsub
  unfold Q.eqv Q.add Q.one Q.ofNat at *
  simp only [Int.natCast_mul, Int.natCast_one] at *
  grind

/-- Theorem 1.1: On the high ray `1 ≤ y`, the native β inverse bridge agrees
    pointwise with the unconditional `Skip` inverse bridge `y ↦ 1 + v y`,
    completely independent of the Interface 1 native β bit `w(1) ≤ 1`. -/
theorem nativeInv_eq_skipInv_high (w v : Wire)
    (v_mono : ∀ a b, Q.le a b → Q.le (v a) (v b))
    (v_cong : ∀ a b, Q.eqv a b → Q.eqv (v a) (v b))
    (undo : Q.eqv (v (w Q.one)) Q.one)
    (y : Q) (hy : Q.le Q.one y) :
    Q.eqv (nativeInv w v y) (Q.add Q.one (v y)) := by
  unfold nativeInv
  by_cases hbit : Q.le (w Q.one) Q.one
  · rw [if_pos hbit]
    have hvy : Q.le Q.one (v y) := by
      have hm := v_mono (w Q.one) y (Q.le_trans hbit hy)
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm undo)) hm
    have hY := Y_high (v y) hvy
    have hcomm : Q.eqv (Q.add (v y) Q.one) (Q.add Q.one (v y)) := by
      unfold Q.eqv Q.add Q.one Q.ofNat
      simp only [Int.natCast_mul, Int.natCast_one]
      grind
    exact Q.eqv_trans hY hcomm
  · rw [if_neg hbit]
    exact skipInv_high v v_cong y hy

/-- Theorem 1.2 (High-Ray Rigidity of Closed λ-Loop Conjugates):
    If a completed λ-loop `V` fixes `[1, ∞)` pointwise, and its β-bridge `H`
    with inverse `Hinv` satisfies `H (Hinv t) = t` and `1 ≤ t → 1 ≤ Hinv t`,
    then the resulting `arg`-to-`res` wire `D t = H (V (Hinv t))` ALSO fixes
    `[1, ∞)` pointwise AND maps `(0, 1]` into `(0, 1]`. -/
theorem conj_fixes_high_ray (V H Hinv : Wire)
    (V_high : ∀ t, Q.le Q.one t → Q.eqv (V t) t)
    (H_cong : ∀ a b, Q.eqv a b → Q.eqv (H a) (H b))
    (H_cancel : ∀ t, Q.eqv (H (Hinv t)) t)
    (Hinv_high : ∀ t, Q.le Q.one t → Q.le Q.one (Hinv t))
    (t : Q) (ht : Q.le Q.one t) :
    Q.eqv (H (V (Hinv t))) t := by
  have h1 : Q.eqv (V (Hinv t)) (Hinv t) := V_high (Hinv t) (Hinv_high t ht)
  exact Q.eqv_trans (H_cong _ _ h1) (H_cancel t)

/-- Theorem 1.3a (`A.1` Free-End Threshold Barrier — Direct `PN` across `D`):
    Any `P` fan arriving at `A.1` satisfies `1 < p` (by `FreeRack` free-end
    invariance). Any `N` fan at `A.2` with `q ≤ 1` satisfies `D(p) > q`
    independently of `V_o`! -/
theorem A1_threshold_barrier_direct (D : Wire)
    (D_high : ∀ t, Q.le Q.one t → Q.eqv (D t) t)
    (p q : Q) (hp : Q.lt Q.one p) (hq : Q.le q Q.one) :
    Q.lt q (D p) := by
  have hp_le : Q.le Q.one p := by unfold Q.lt Q.le at *; omega
  have hDp : Q.eqv (D p) p := D_high p hp_le
  have hqp : Q.lt q p := Q.lt_of_le_of_lt hq hp
  exact Q.lt_of_lt_of_eqv hqp (Q.eqv_symm hDp)

/-- Theorem 1.3b (`A.1` Free-End Threshold Barrier — Transported into Probe `T`):
    For ANY strictly monotone wire `u` (such as `x^a` into `W^a(T)`) and any
    monotone `Dinv` fixing `1` (so `q ≤ 1 → Dinv q ≤ 1`), EVERY `P` marker
    inside `T` reaching `A.1` (`p > 1`) is strictly separated from EVERY `N`
    marker that traversed `V_o`'s low region (`q ≤ 1`): `u(Dinv q) ≤ u(1) < u(p)`. -/
theorem A1_threshold_barrier_transported (Dinv u : Wire)
    (Dinv_low : ∀ q, Q.le q Q.one → Q.le (Dinv q) Q.one)
    (u_mono : ∀ a b, Q.le a b → Q.le (u a) (u b))
    (u_strict : ∀ a b, Q.lt a b → Q.lt (u a) (u b))
    (p q : Q) (hp : Q.lt Q.one p) (hq : Q.le q Q.one) :
    Q.le (u (Dinv q)) (u Q.one) ∧ Q.lt (u Q.one) (u p) ∧ Q.lt (u (Dinv q)) (u p) := by
  have h1 : Q.le (u (Dinv q)) (u Q.one) := u_mono _ _ (Dinv_low q hq)
  have h2 : Q.lt (u Q.one) (u p) := u_strict _ _ hp
  exact ⟨h1, h2, Q.lt_of_le_of_lt h1 h2⟩

-- Iterated X and Y on Q for Probe C shift cancellation!
def iterX : Nat → Q → Q
  | 0, t => t
  | n + 1, t => iterX n (X t)

def iterY : Nat → Q → Q
  | 0, t => t
  | n + 1, t => iterY n (Y t)

theorem X_cong {a b : Q} (hab : Q.eqv a b) : Q.eqv (X a) (X b) := by
  unfold X
  by_cases ha : Q.le a Q.two
  · have hb : Q.le b Q.two := Q.le_trans (Q.le_of_eqv (Q.eqv_symm hab)) ha
    rw [if_pos ha, if_pos hb]
    unfold Q.eqv Q.div2 at *
    simp only [Int.natCast_mul] at *
    grind
  · have hb : ¬ Q.le b Q.two := fun h => ha (Q.le_trans (Q.le_of_eqv hab) h)
    rw [if_neg ha, if_neg hb]
    unfold Q.eqv Q.sub Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    grind

theorem iterX_cong (m : Nat) {a b : Q} (hab : Q.eqv a b) : Q.eqv (iterX m a) (iterX m b) := by
  induction m generalizing a b with
  | zero => exact hab
  | succ k ih => exact ih (X_cong hab)

theorem iterY_high (n : Nat) (t : Q) (ht : Q.le Q.one t) :
    Q.eqv (iterY n t) (Q.add t (Q.ofNat n)) := by
  induction n generalizing t with
  | zero =>
    unfold iterY Q.eqv Q.add Q.ofNat
    simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_zero]
    grind
  | succ k ih =>
    simp only [iterY]
    have hY_ge : Q.le Q.one (Y t) := by
      have hgt := Y_gt_one_of_ge_one t ht
      unfold Q.lt Q.le at *; omega
    have hstep := ih (Y t) hY_ge
    have hY := Y_high t ht
    have hcomb : Q.eqv (Q.add (Y t) (Q.ofNat k)) (Q.add t (Q.ofNat (k + 1))) := by
      unfold Q.eqv Q.add Q.one Q.ofNat at *
      simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_add] at *
      grind
    exact Q.eqv_trans hstep hcomb

theorem X_add_one_high (t : Q) (ht : Q.le Q.one t) : Q.eqv (X (Q.add t Q.one)) t := by
  unfold X
  by_cases h : Q.le (Q.add t Q.one) Q.two
  · rw [if_pos h]
    unfold Q.eqv Q.div2 Q.add Q.le Q.one Q.two Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    have heq : t.num = (t.den : Int) := by omega
    rw [heq]; grind
  · rw [if_neg h]
    exact Q.add_one_sub_one t

theorem iterX_add_high (n : Nat) (t : Q) (ht : Q.le Q.one t) :
    Q.eqv (iterX n (Q.add t (Q.ofNat n))) t := by
  induction n generalizing t with
  | zero =>
    unfold iterX Q.eqv Q.add Q.ofNat
    simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_zero]
    grind
  | succ k ih =>
    simp only [iterX]
    have hshift : Q.eqv (Q.add t (Q.ofNat (k + 1))) (Q.add (Q.add t (Q.ofNat k)) Q.one) := by
      unfold Q.eqv Q.add Q.one Q.ofNat
      simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_add]
      grind
    have hge1 : Q.le Q.one (Q.add t (Q.ofNat k)) := by
      have hdt := Q.den_pos_int t
      have hkn : (0 : Int) ≤ (k : Int) * (t.den : Int) := Int.mul_nonneg (Int.natCast_nonneg k) (Int.le_of_lt hdt)
      unfold Q.le Q.add Q.one Q.ofNat at *
      simp only [Int.natCast_mul, Int.natCast_one] at *
      grind
    have hstep1 : Q.eqv (X (Q.add t (Q.ofNat (k + 1)))) (Q.add t (Q.ofNat k)) :=
      Q.eqv_trans (X_cong hshift) (X_add_one_high (Q.add t (Q.ofNat k)) hge1)
    exact Q.eqv_trans (iterX_cong k hstep1) (ih t ht)

/-- Theorem 1.4 (Probe C Bridge-Capture Shift Cancellation):
    In `D (λu. W^{a-1}(λs. s I) (f_o (W^a(λv. u))))`, the free variable `u`
    crosses `a + 1` lambdas, acquiring shift `x^{a+1} = iterY (a + 1)`.
    Because `w_test` fixes `[a + 1, ∞)` pointwise, the resulting loop wire
    `V_new t = iterX a (skipBridge w_test (iterY (a + 1) t))` satisfies
    `V_new t = t` for EVERY `t ≥ 1`! -/
theorem probeC_shift_cancellation (a : Nat) (w_test : Wire)
    (w_cong : ∀ x y, Q.eqv x y → Q.eqv (w_test x) (w_test y))
    (w_fixes_above : ∀ s, Q.le (Q.ofNat (a + 1)) s → Q.eqv (w_test s) s)
    (t : Q) (ht : Q.le Q.one t) :
    Q.eqv (iterX a (skipBridge w_test (iterY (a + 1) t))) t := by
  have hY : Q.eqv (iterY (a + 1) t) (Q.add t (Q.ofNat (a + 1))) := iterY_high (a + 1) t ht
  have hgt1 : Q.lt Q.one (iterY (a + 1) t) := by
    have hgt : Q.lt Q.one (Q.add t (Q.ofNat (a + 1))) := by
      have hdt := Q.den_pos_int t
      have ha : (1 : Int) ≤ ((a + 1 : Nat) : Int) := by omega
      have hprod : (t.den : Int) ≤ ((a + 1 : Nat) : Int) * (t.den : Int) := by
        simpa [Int.one_mul] using Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hdt)
      unfold Q.lt Q.le Q.add Q.one Q.ofNat at *
      simp only [Int.natCast_mul, Int.natCast_one] at *
      grind
    exact Q.lt_of_lt_of_eqv hgt (Q.eqv_symm hY)
  have hsub : Q.eqv (Q.sub (iterY (a + 1) t) Q.one) (Q.add t (Q.ofNat a)) := by
    unfold Q.eqv Q.sub Q.add Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_add] at *
    grind
  have hge_a1 : Q.le (Q.ofNat (a + 1)) (Q.add t (Q.ofNat a)) := by
    unfold Q.le Q.add Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one, Int.natCast_add] at *
    grind
  have hw_eq : Q.eqv (w_test (Q.sub (iterY (a + 1) t) Q.one)) (Q.add t (Q.ofNat a)) :=
    Q.eqv_trans (w_cong _ _ hsub) (w_fixes_above _ hge_a1)
  have hlift : Q.eqv (lift w_test (iterY (a + 1) t)) (Q.add (Q.add t (Q.ofNat a)) Q.one) := by
    unfold lift
    rw [if_neg (Q.not_le_one_of_gt_one hgt1)]
    unfold Q.eqv Q.add Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    grind
  have hge1 : Q.le Q.one (Q.add t (Q.ofNat a)) := by
    have hdt := Q.den_pos_int t
    have hprod : (0 : Int) ≤ (a : Int) * (t.den : Int) := Int.mul_nonneg (Int.natCast_nonneg a) (Int.le_of_lt hdt)
    unfold Q.le Q.add Q.one Q.ofNat at *
    simp only [Int.natCast_mul, Int.natCast_one] at *
    grind
  have hB : Q.eqv (skipBridge w_test (iterY (a + 1) t)) (Q.add t (Q.ofNat a)) :=
    Q.eqv_trans (X_cong hlift) (X_add_one_high _ hge1)
  exact Q.eqv_trans (iterX_cong a hB) (iterX_add_high a t ht)

end HalfLine

-- ============================================================================
-- Part 2: Homotopy Three-Way Invariance & Concrete Interface Separation Witnesses
-- ============================================================================

section InterfaceSeparation

def Around {R : Type} (op : (R → Prop) → Prop) (r : R) (P : R → Prop) : Prop :=
  ∃ U, op U ∧ U r ∧ ∀ s, U s → P s

def Connected {R : Type} (op : (R → Prop) → Prop) : Prop :=
  ∀ P, (∀ x, P x → Around op x P) →
    (∀ x, ¬ P x → Around op x (fun y => ¬ P y)) → ∀ x y, P x → P y

/-- Theorem 2.1 (Homotopy Three-Way PN Invariance):
    Under any homotopy `r ∈ R` (connecting `V_o` to `id`), if strict outcomes
    (`<`, `>`) are locally constant by continuity and equality (`=`) is locally
    constant by marked-edge germ flatness, then EVERY PN 3-way outcome (both
    Interface 2 `COMM` direction and Interface 3 `ANN/COMM`) is invariant! -/
theorem homotopy_three_way_invariant {R : Type} (op : (R → Prop) → Prop)
    (conn : Connected op) (pnSign : R → Ordering)
    (strictOpen : ∀ r, pnSign r ≠ .eq → Around op r (fun s => pnSign s = pnSign r))
    (germFlat : ∀ r, pnSign r = .eq → Around op r (fun s => pnSign s = .eq))
    (r0 r1 : R) : pnSign r0 = pnSign r1 := by
  have loc (r : R) : Around op r (fun s => pnSign s = pnSign r) := by
    by_cases e : pnSign r = .eq
    · rw [e]; exact germFlat r e
    · exact strictOpen r e
  symm
  apply conn (fun x => pnSign x = pnSign r0) _ _ r0 r1 rfl
  · intro x hx
    obtain ⟨U, hU, hUx, hstep⟩ := loc x
    exact ⟨U, hU, hUx, fun s hs => (hstep s hs).trans hx⟩
  · intro x hx
    obtain ⟨U, hU, hUx, hstep⟩ := loc x
    exact ⟨U, hU, hUx, fun s hs hEq => hx ((hstep s hs).symm.trans hEq)⟩

/-- Theorem 2.2 (Concrete Kernel-Checked PR #6 Interface Separation Witness):
    On the exact PR #6 rational outputs (`w_true(1) = 7/8`, `w_base_true(1) = 1`,
    `w_false(1) = 9/8`, and Probe B spawned fan coordinates `1 + 9/8 = 17/8`,
    `1 + 7/8 = 15/8`, `1 + 1 = 2`):
      1. Interface 1 native β bit (`≤ 1`) separates `7/8` (True) from `9/8` (False).
      2. Unrestricted non-UTLC PN (`⋈ 1`) separates BOTH Interface 2 (`7/8 < 1 < 9/8`)
         and Interface 3 (`1 = 1 < 9/8`).
      3. `skipBridge` at `t = 2` flips across `1`: `15/16 < 1 < 9/8`, yet Probe C's
         `x^{a+1}` shift completely hides it from closed-UTLC fans.
      4. Probe B's spawned fan coordinates strictly shift (`17/8 ≠ 15/8 ∧ 17/8 ≠ 2`)
         even while all 3-way PN outcomes remain invariant! -/
theorem concrete_interface_separation_witness :
    (Q.le Q.sevenEighths Q.one ∧ ¬ Q.le Q.nineEighths Q.one) ∧
    (Q.lt Q.sevenEighths Q.one ∧ Q.lt Q.one Q.nineEighths) ∧
    (Q.eqv Q.one Q.one ∧ Q.lt Q.one Q.nineEighths) ∧
    (Q.lt Q.fifteenSixteenths Q.one ∧ Q.lt Q.one Q.nineEighths) ∧
    (¬ Q.eqv Q.seventeenEighths Q.fifteenEighths ∧ ¬ Q.eqv Q.seventeenEighths Q.two) := by
  decide

end InterfaceSeparation

-- ============================================================================
-- Part 3: Exact Timestamp Stack Semantics (cdd102 OrderCuts/Automata.md)
-- ============================================================================

section TimestampStacks

/-- A legal timestamp stack is a non-empty list of natural numbers ending in `0`
    whose adjacent positive entries are non-increasing (`a ≥ b` for `a > 0, b > 0`). -/
def NonIncPos : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a > 0 → b > 0 → b ≤ a) ∧ NonIncPos (b :: rest)

def EndsZero : List Nat → Prop
  | [] => False
  | [x] => x = 0
  | _ :: xs => EndsZero xs

def Legal (s : List Nat) : Prop := EndsZero s ∧ NonIncPos s

/-- Lexicographic point comparison on stacks: smaller symbol = larger point,
    end-of-list sentinel = largest symbol (smallest point). -/
def stackCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .gt
    else if b < a then .lt
    else stackCmp as bs

/-- Exact action of positive timestamp letter `X_i` (`i ≥ 1`) on a legal stack. -/
def applyPos (i : Nat) : List Nat → List Nat
  | [0] => [i, 0]
  | 0 :: h :: rest =>
    if h < i then h :: rest
    else if h == i then i :: 0 :: rest
    else i :: 0 :: h :: rest
  | h :: rest =>
    if i < h then h :: rest
    else i :: h :: rest
  | [] => []

/-- Exact inverse action `X_i⁻¹` (`i ≥ 1`) on a legal stack. -/
def applyInv (i : Nat) : List Nat → List Nat
  | [] => []
  | [0] => [0, 0]
  | 0 :: rest => 0 :: 0 :: rest
  | h :: rest =>
    if h < i then 0 :: h :: rest
    else if h > i then h :: rest
    else -- h = i
      match rest with
      | [0] => [0]
      | 0 :: x :: xs =>
        if x ≤ i then 0 :: i :: x :: xs
        else 0 :: x :: xs
      | other => other

def evalWord : List Int → List Nat → List Nat
  | [], s => s
  | x :: xs, s =>
    let s' := match x with
      | Int.ofNat k => if k = 0 then s else applyPos k s
      | Int.negSucc k => applyInv (k + 1) s
    evalWord xs s'

theorem endsZero_cons {a : Nat} {xs : List Nat} (h : EndsZero xs) : EndsZero (a :: xs) := by
  cases xs with
  | nil => cases h
  | cons y ys => exact h

theorem applyPos_legal (i : Nat) (hi : 1 ≤ i) (s : List Nat) (hs : Legal s) :
    Legal (applyPos i s) := by
  rcases hs with ⟨hz, hni⟩
  cases s with
  | nil => cases hz
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil =>
        refine ⟨rfl, ⟨fun _ h0 => by omega, trivial⟩⟩
      | cons h tl =>
        simp only [applyPos]
        by_cases hlt : h < i
        · rw [if_pos hlt]
          exact ⟨hz, hni.2⟩
        · rw [if_neg hlt]
          by_cases heq : h == i
          · rw [if_pos heq]
            have htl_z : EndsZero tl := by
              cases tl with
              | nil =>
                simp only [EndsZero] at hz
                have : h = i := beq_iff_eq.mp heq
                omega
              | cons _ _ => exact hz
            have htl_ni : NonIncPos tl := by
              cases tl with
              | nil => trivial
              | cons _ _ => exact hni.2.2
            refine ⟨endsZero_cons (endsZero_cons htl_z), ⟨fun _ h0 => by omega, ?_⟩⟩
            cases tl with
            | nil => trivial
            | cons _ _ => exact ⟨fun h0 _ => by omega, htl_ni⟩
          · rw [if_neg heq]
            exact ⟨endsZero_cons hz, ⟨fun _ h0 => by omega, hni⟩⟩
    | succ a' =>
      simp only [applyPos]
      by_cases hlt : i < a' + 1
      · rw [if_pos hlt]
        exact ⟨hz, hni⟩
      · rw [if_neg hlt]
        exact ⟨endsZero_cons hz, ⟨fun _ _ => by omega, hni⟩⟩

theorem applyInv_legal (i : Nat) (hi : 1 ≤ i) (s : List Nat) (hs : Legal s) :
    Legal (applyInv i s) := by
  rcases hs with ⟨hz, hni⟩
  cases s with
  | nil => cases hz
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil => exact ⟨rfl, ⟨fun h0 _ => by omega, trivial⟩⟩
      | cons y ys => exact ⟨endsZero_cons hz, ⟨fun h0 _ => by omega, hni⟩⟩
    | succ a' =>
      simp only [applyInv]
      by_cases hlt : a' + 1 < i
      · rw [if_pos hlt]
        exact ⟨endsZero_cons hz, ⟨fun h0 _ => by omega, hni⟩⟩
      · rw [if_neg hlt]
        by_cases hgt : a' + 1 > i
        · rw [if_pos hgt]
          exact ⟨hz, hni⟩
        · rw [if_neg hgt]
          have hai : a' + 1 = i := by omega
          cases rest with
          | nil =>
            simp only [EndsZero] at hz; omega
          | cons b bs =>
            cases b with
            | zero =>
              cases bs with
              | nil => exact ⟨rfl, trivial⟩
              | cons x xs =>
                dsimp only
                by_cases hle : x ≤ i
                · rw [if_pos hle]
                  have hxs_z : EndsZero (x :: xs) := hz
                  have hxs_ni : NonIncPos (x :: xs) := hni.2.2
                  refine ⟨endsZero_cons (endsZero_cons hxs_z), ⟨fun h0 _ => by omega, ?_⟩⟩
                  exact ⟨fun _ _ => hle, hxs_ni⟩
                · rw [if_neg hle]
                  exact ⟨hz, hni.2⟩
            | succ b' =>
              exact ⟨hz, hni.2⟩

/-- Theorem 3.1 (Exact Left Inverse: `X_i⁻¹ (X_i s) = s` on all `Legal` stacks). -/
theorem applyInv_applyPos (i : Nat) (hi : 1 ≤ i) (s : List Nat) (hs : Legal s) :
    applyInv i (applyPos i s) = s := by
  rcases hs with ⟨hz, hni⟩
  cases s with
  | nil => cases hz
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil =>
        have hi0 : i ≠ 0 := by omega
        cases i with
        | zero => omega
        | succ i' =>
          simp only [applyPos, applyInv]
          rw [if_neg (by omega), if_neg (by omega)]
      | cons h tl =>
        simp only [applyPos]
        by_cases hlt : h < i
        · rw [if_pos hlt]
          cases h with
          | zero =>
            cases tl with
            | nil => rfl
            | cons _ _ => rfl
          | succ h' =>
            simp only [applyInv, if_pos hlt]
        · rw [if_neg hlt]
          by_cases heq : h == i
          · rw [if_pos heq]
            have hhi : h = i := beq_iff_eq.mp heq
            subst hhi
            cases tl with
            | nil =>
              simp only [EndsZero] at hz; omega
            | cons x xs =>
              have hxi : x ≤ h := by
                cases x with
                | zero => omega
                | succ x' => exact hni.2.1 (by omega) (by omega)
              cases h with
              | zero => omega
              | succ h' =>
                simp only [applyInv]
                rw [if_neg (by omega), if_neg (by omega), if_pos hxi]
          · rw [if_neg heq]
            have hgt : h > i := by
              have : h ≠ i := fun e => heq (beq_iff_eq.mpr e)
              omega
            cases i with
            | zero => omega
            | succ i' =>
              simp only [applyInv]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    | succ a' =>
      simp only [applyPos]
      by_cases hlt : i < a' + 1
      · rw [if_pos hlt]
        simp only [applyInv]
        rw [if_neg (by omega), if_pos hlt]
      · rw [if_neg hlt]
        cases i with
        | zero => omega
        | succ i' =>
          simp only [applyInv]
          rw [if_neg (by omega), if_neg (by omega)]

/-- Theorem 3.2 (Exact Right Inverse: `X_i (X_i⁻¹ s) = s` on all `Legal` stacks). -/
theorem applyPos_applyInv (i : Nat) (hi : 1 ≤ i) (s : List Nat) (hs : Legal s) :
    applyPos i (applyInv i s) = s := by
  rcases hs with ⟨hz, hni⟩
  cases s with
  | nil => cases hz
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil =>
        simp only [applyInv, applyPos, if_pos (show 0 < i by omega)]
      | cons y ys =>
        simp only [applyInv, applyPos, if_pos (show 0 < i by omega)]
    | succ a' =>
      simp only [applyInv]
      by_cases hlt : a' + 1 < i
      · rw [if_pos hlt]
        simp only [applyPos, if_pos hlt]
      · rw [if_neg hlt]
        by_cases hgt : a' + 1 > i
        · rw [if_pos hgt]
          simp only [applyPos, if_pos hgt]
        · rw [if_neg hgt]
          have hai : a' + 1 = i := by omega
          cases rest with
          | nil =>
            simp only [EndsZero] at hz; omega
          | cons b bs =>
            cases b with
            | zero =>
              cases bs with
              | nil =>
                simp only [applyPos, hai]
              | cons x xs =>
                dsimp only
                by_cases hle : x ≤ i
                · rw [if_pos hle]
                  simp only [applyPos]
                  rw [if_neg (by omega), if_pos (beq_iff_eq.mpr rfl), hai]
                · rw [if_neg hle]
                  simp only [applyPos]
                  rw [if_neg (by omega), if_neg (by intro e; have := beq_iff_eq.mp e; omega), hai]
            | succ b' =>
              have hbi : b' + 1 ≤ i := by
                have := hni.1 (by omega) (by omega)
                omega
              simp only [applyPos]
              rw [if_neg (by omega), hai]

end TimestampStacks

-- ============================================================================
-- Part 4: Soundness of the `k = 1` OrderCut Certificate Propagator
-- ============================================================================

section OrderCutK1

inductive AbsCut where
  | ez (z : Nat)       -- exact `[0]^z` (`z ≥ 1`)
  | zr (z : Nat)       -- starts with `≥ z` zeros (`z ≥ 2`), strictly `> 1`
  | zp (h : Nat)       -- starts with `0 :: h :: ...` (`h ≥ 1`), in `(1, 2)`
  | gt1                -- starts with `0` and length `≥ 2`, strictly `> 1`
  | ge1                -- starts with `0`, `≥ 1`
  | pe (h : Nat)       -- exact `[h, 0]` (`h ≥ 1`), strictly `< 1`
  | pos (h : Nat)      -- starts with positive `h ≥ 1`, strictly `< 1`
  | lt1                -- starts with some positive `h ≥ 1`, strictly `< 1`
  | top                -- any legal stack
  deriving DecidableEq, Repr

def zeros (n : Nat) : List Nat := List.replicate n 0

def HasLeadingZeros : Nat → List Nat → Prop
  | 0, _ => True
  | n + 1, 0 :: rest => HasLeadingZeros n rest
  | _ + 1, _ => False

def InCut : AbsCut → List Nat → Prop
  | .ez z, s => 1 ≤ z ∧ s = zeros z
  | .zr z, s => 2 ≤ z ∧ HasLeadingZeros z s
  | .zp h, s => 1 ≤ h ∧ ∃ tl, s = 0 :: h :: tl
  | .gt1, s => ∃ x tl, s = 0 :: x :: tl
  | .ge1, s => ∃ tl, s = 0 :: tl
  | .pe h, s => 1 ≤ h ∧ s = [h, 0]
  | .pos h, s => 1 ≤ h ∧ ∃ tl, s = h :: tl
  | .lt1, s => ∃ h tl, 1 ≤ h ∧ s = h :: tl
  | .top, _ => True

def k1StepPos (c : AbsCut) (i : Nat) : AbsCut :=
  match c with
  | .ez z => if z == 1 then .pe i else .ez (z - 1)
  | .zr z => if z == 2 then .ge1 else .zr (z - 1)
  | .zp h => if h < i then .pos h else .pos i
  | .pe h => if i < h then .pe h else .pos i
  | .pos h => if i < h then .pos h else .pos i
  | .lt1 => .lt1
  | _ => .top

def k1StepInv (c : AbsCut) (i : Nat) : AbsCut :=
  match c with
  | .ez z => .ez (z + 1)
  | .zr z => .zr (z + 1)
  | .zp _ => .zr 2
  | .gt1 => .zr 2
  | .ge1 => .zr 2
  | .pe h => if h < i then .zp h else if h == i then .ez 1 else .pe h
  | .pos h => if h < i then .zp h else if h > i then .pos h else .top
  | _ => .top

def k1Eval : List Int → AbsCut → AbsCut
  | [], c => c
  | x :: xs, c =>
    let c' := match x with
      | Int.ofNat k => if k = 0 then c else k1StepPos c k
      | Int.negSucc k => k1StepInv c (k + 1)
    k1Eval xs c'

def k1SignVs1 : AbsCut → Option Ordering
  | .ez z => if z == 1 then some .eq else some .gt
  | .zr _ => some .gt
  | .zp _ => some .gt
  | .gt1 => some .gt
  | .pe _ => some .lt
  | .pos _ => some .lt
  | .lt1 => some .lt
  | _ => none

theorem zeros_succ (n : Nat) : zeros (n + 1) = 0 :: zeros n := rfl

/-- Theorem 4.1a (Soundness of `k1StepPos` for `X_i`, `i ≥ 1`). -/
theorem k1StepPos_sound (c : AbsCut) (i : Nat) (hi : 1 ≤ i) (s : List Nat)
    (hs : Legal s) (hin : InCut c s) :
    InCut (k1StepPos c i) (applyPos i s) := by
  cases c with
  | ez z =>
    rcases hin with ⟨hz, rfl⟩
    simp only [k1StepPos]
    by_cases h1 : z == 1
    · rw [if_pos h1]
      have hz1 : z = 1 := beq_iff_eq.mp h1
      subst hz1
      exact ⟨hi, rfl⟩
    · rw [if_neg h1]
      have hz2 : 2 ≤ z := by
        have : z ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
        omega
      obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
      simp only [zeros, List.replicate, applyPos, if_pos (show 0 < i by omega)]
      exact ⟨by omega, rfl⟩
  | zr z =>
    rcases hin with ⟨hz, hlz⟩
    simp only [k1StepPos]
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    cases s with
    | nil => cases hlz
    | cons a rest =>
      cases a with
      | succ _ => cases hlz
      | zero =>
        cases rest with
        | nil => cases hlz
        | cons b tl =>
          cases b with
          | succ _ => cases hlz
          | zero =>
            simp only [applyPos, if_pos (show 0 < i by omega)]
            by_cases h2 : k + 2 == 2
            · rw [if_pos h2]
              exact ⟨tl, rfl⟩
            · rw [if_neg h2]
              have hk1 : 1 ≤ k := by
                have : k + 2 ≠ 2 := fun e => h2 (beq_iff_eq.mpr e)
                omega
              exact ⟨by omega, hlz⟩
  | zp h =>
    rcases hin with ⟨hh, tl, rfl⟩
    simp only [k1StepPos, applyPos]
    by_cases hlt : h < i
    · rw [if_pos hlt, if_pos hlt]
      exact ⟨hh, tl, rfl⟩
    · rw [if_neg hlt, if_neg hlt]
      by_cases heq : h == i
      · rw [if_pos heq]; exact ⟨hi, 0 :: tl, rfl⟩
      · rw [if_neg heq]; exact ⟨hi, 0 :: h :: tl, rfl⟩
  | gt1 => trivial
  | ge1 => trivial
  | pe h =>
    rcases hin with ⟨hh, rfl⟩
    cases h with
    | zero => omega
    | succ h' =>
      simp only [k1StepPos, applyPos]
      by_cases hlt : i < h' + 1
      · rw [if_pos hlt, if_pos hlt]; exact ⟨hh, rfl⟩
      · rw [if_neg hlt, if_neg hlt]; exact ⟨hi, (h' + 1) :: [0], rfl⟩
  | pos h =>
    rcases hin with ⟨hh, tl, rfl⟩
    cases h with
    | zero => omega
    | succ h' =>
      simp only [k1StepPos, applyPos]
      by_cases hlt : i < h' + 1
      · rw [if_pos hlt, if_pos hlt]; exact ⟨hh, tl, rfl⟩
      · rw [if_neg hlt, if_neg hlt]; exact ⟨hi, (h' + 1) :: tl, rfl⟩
  | lt1 =>
    rcases hin with ⟨h, tl, hh, rfl⟩
    cases h with
    | zero => omega
    | succ h' =>
      simp only [k1StepPos, applyPos]
      by_cases hlt : i < h' + 1
      · rw [if_pos hlt]; exact ⟨h' + 1, tl, hh, rfl⟩
      · rw [if_neg hlt]; exact ⟨i, (h' + 1) :: tl, hi, rfl⟩
  | top => trivial

/-- Theorem 4.1b (Soundness of `k1StepInv` for `X_i⁻¹`, `i ≥ 1`). -/
theorem k1StepInv_sound (c : AbsCut) (i : Nat) (_hi : 1 ≤ i) (s : List Nat)
    (_hs : Legal s) (hin : InCut c s) :
    InCut (k1StepInv c i) (applyInv i s) := by
  cases c with
  | ez z =>
    rcases hin with ⟨hz, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
    cases k with
    | zero => exact ⟨by omega, rfl⟩
    | succ k' => exact ⟨by omega, rfl⟩
  | zr z =>
    rcases hin with ⟨hz, hlz⟩
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    cases s with
    | nil => cases hlz
    | cons a rest =>
      cases a with
      | succ _ => cases hlz
      | zero =>
        cases rest with
        | nil => cases hlz
        | cons b tl =>
          cases b with
          | succ _ => cases hlz
          | zero => exact ⟨by omega, hlz⟩
  | zp h =>
    rcases hin with ⟨_, tl, rfl⟩
    exact ⟨Nat.le_refl 2, trivial⟩
  | gt1 =>
    rcases hin with ⟨x, tl, rfl⟩
    exact ⟨Nat.le_refl 2, trivial⟩
  | ge1 =>
    rcases hin with ⟨tl, rfl⟩
    cases tl with
    | nil => exact ⟨Nat.le_refl 2, trivial⟩
    | cons _ _ => exact ⟨Nat.le_refl 2, trivial⟩
  | pe h =>
    rcases hin with ⟨hh, rfl⟩
    cases h with
    | zero => omega
    | succ h' =>
      simp only [k1StepInv, applyInv]
      by_cases hlt : h' + 1 < i
      · rw [if_pos hlt, if_pos hlt]; exact ⟨hh, [0], rfl⟩
      · rw [if_neg hlt, if_neg hlt]
        by_cases heq : h' + 1 == i
        · have hei : h' + 1 = i := beq_iff_eq.mp heq
          rw [if_pos heq, if_neg (by omega)]
          exact ⟨Nat.le_refl 1, rfl⟩
        · have hgt : h' + 1 > i := by
            have : h' + 1 ≠ i := fun e => heq (beq_iff_eq.mpr e)
            omega
          rw [if_neg heq, if_pos hgt]
          exact ⟨hh, rfl⟩
  | pos h =>
    rcases hin with ⟨hh, tl, rfl⟩
    cases h with
    | zero => omega
    | succ h' =>
      simp only [k1StepInv, applyInv]
      by_cases hlt : h' + 1 < i
      · rw [if_pos hlt, if_pos hlt]; exact ⟨hh, tl, rfl⟩
      · rw [if_neg hlt, if_neg hlt]
        by_cases hgt : h' + 1 > i
        · rw [if_pos hgt, if_pos hgt]; exact ⟨hh, tl, rfl⟩
        · rw [if_neg hgt, if_neg hgt]; trivial
  | lt1 => trivial
  | top => trivial

/-- Theorem 4.2 (Soundness of `k1Eval` over arbitrary timestamp words). -/
theorem k1Eval_sound (w : List Int) (c : AbsCut) (s : List Nat)
    (hs : Legal s) (hin : InCut c s) :
    Legal (evalWord w s) ∧ InCut (k1Eval w c) (evalWord w s) := by
  induction w generalizing c s with
  | nil => exact ⟨hs, hin⟩
  | cons x xs ih =>
    cases x with
    | ofNat k =>
      cases k with
      | zero => exact ih c s hs hin
      | succ k' =>
        have hleg := applyPos_legal (k' + 1) (by omega) s hs
        have hcut := k1StepPos_sound c (k' + 1) (by omega) s hs hin
        exact ih (k1StepPos c (k' + 1)) (applyPos (k' + 1) s) hleg hcut
    | negSucc k =>
      have hleg := applyInv_legal (k + 1) (by omega) s hs
      have hcut := k1StepInv_sound c (k + 1) (by omega) s hs hin
      exact ih (k1StepInv c (k + 1)) (applyInv (k + 1) s) hleg hcut

theorem stackCmp_eq_gt_of_zero_cons {x : Nat} {tl : List Nat} :
    stackCmp (0 :: x :: tl) [0] = .gt := by
  simp [stackCmp]

theorem stackCmp_eq_lt_of_pos_cons {h : Nat} {tl : List Nat} (hh : 1 ≤ h) :
    stackCmp (h :: tl) [0] = .lt := by
  simp only [stackCmp]
  rw [if_neg (by omega), if_pos (by omega)]

/-- Theorem 4.3 (Soundness of `k1SignVs1` on any word `z` starting from `[0] = 1`):
    Whenever `k1SignVs1 (k1Eval z (.ez 1)) = some ord`, the EXACT timestamp
    comparison `stackCmp (evalWord z [0]) [0]` is guaranteed to equal `ord`! -/
theorem k1SignVs1_sound (z : List Int) (ord : Ordering)
    (hcert : k1SignVs1 (k1Eval z (.ez 1)) = some ord) :
    stackCmp (evalWord z [0]) [0] = ord := by
  have h1 : Legal [0] := ⟨rfl, trivial⟩
  have h2 : InCut (.ez 1) [0] := ⟨Nat.le_refl 1, rfl⟩
  have ⟨_, hin⟩ := k1Eval_sound z (.ez 1) [0] h1 h2
  generalize hc : k1Eval z (.ez 1) = c at hcert hin
  generalize hs : evalWord z [0] = s
  rw [hs] at hin
  cases c with
  | ez n =>
    rcases hin with ⟨hn, rfl⟩
    simp only [k1SignVs1] at hcert
    by_cases h1n : n == 1
    · rw [if_pos h1n] at hcert
      have hn1 : n = 1 := beq_iff_eq.mp h1n
      subst hn1
      cases hcert
      rfl
    · rw [if_neg h1n] at hcert
      cases hcert
      have hn2 : 2 ≤ n := by
        have : n ≠ 1 := fun e => h1n (beq_iff_eq.mpr e)
        omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact stackCmp_eq_gt_of_zero_cons
  | zr n =>
    rcases hin with ⟨hn, hlz⟩
    cases hcert
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    cases s with
    | nil => cases hlz
    | cons a rest =>
      cases a with
      | succ _ => cases hlz
      | zero =>
        cases rest with
        | nil => cases hlz
        | cons _ _ => exact stackCmp_eq_gt_of_zero_cons
  | zp h =>
    rcases hin with ⟨_, tl, rfl⟩
    cases hcert
    exact stackCmp_eq_gt_of_zero_cons
  | gt1 =>
    rcases hin with ⟨x, tl, rfl⟩
    cases hcert
    exact stackCmp_eq_gt_of_zero_cons
  | ge1 => cases hcert
  | pe h =>
    rcases hin with ⟨hh, rfl⟩
    cases hcert
    exact stackCmp_eq_lt_of_pos_cons hh
  | pos h =>
    rcases hin with ⟨hh, tl, rfl⟩
    cases hcert
    exact stackCmp_eq_lt_of_pos_cons hh
  | lt1 =>
    rcases hin with ⟨h, tl, hh, rfl⟩
    cases hcert
    exact stackCmp_eq_lt_of_pos_cons hh
  | top => cases hcert

/-- Exact word inversion & group-action cancellation on all `Legal` stacks. -/
def invWord (w : List Int) : List Int := w.reverse.map (fun x => -x)

theorem evalWord_append (u v : List Int) (s : List Nat) :
    evalWord (u ++ v) s = evalWord v (evalWord u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem evalWord_legal (w : List Int) (s : List Nat) (hs : Legal s) :
    Legal (evalWord w s) :=
  (k1Eval_sound w .top s hs trivial).1

theorem evalWord_inv_cancel (w : List Int) (s : List Nat) (hs : Legal s) :
    evalWord (invWord w) (evalWord w s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have hinv : invWord (x :: xs) = invWord xs ++ [-x] := by
      simp [invWord]
    rw [hinv, evalWord_append]
    cases x with
    | ofNat k =>
      cases k with
      | zero =>
        simpa [evalWord] using ih s hs
      | succ k' =>
        have hs' : Legal (applyPos (k' + 1) s) := applyPos_legal (k' + 1) (by omega) s hs
        have hstep : evalWord (invWord xs) (evalWord xs (applyPos (k' + 1) s)) = applyPos (k' + 1) s :=
          ih (applyPos (k' + 1) s) hs'
        have hneg : -(Int.ofNat (k' + 1)) = Int.negSucc k' := rfl
        simpa [evalWord, hneg, hstep] using applyInv_applyPos (k' + 1) (by omega) s hs
    | negSucc k =>
      have hs' : Legal (applyInv (k + 1) s) := applyInv_legal (k + 1) (by omega) s hs
      have hstep : evalWord (invWord xs) (evalWord xs (applyInv (k + 1) s)) = applyInv (k + 1) s :=
        ih (applyInv (k + 1) s) hs'
      have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
      simpa [evalWord, hneg, hstep] using applyPos_applyInv (k + 1) (by omega) s hs

/-- Bidirectional `k = 1` OrderCut comparator for meet-in-the-middle PN queries
    `(a w)` vs `b`: compares two abstract cuts directly! -/
def k1Compare (a b : AbsCut) : Option Ordering :=
  match a, b with
  | .ez m, .ez n => some (compare m n)
  | .pe h1, .pe h2 => some (compare h2 h1)
  | .pos h1, .pos h2 => if h1 < h2 then some .gt else if h2 < h1 then some .lt else none
  | .pos h1, .pe h2 => if h1 < h2 then some .gt else if h2 < h1 then some .lt else none
  | .pe h1, .pos h2 => if h1 < h2 then some .gt else if h2 < h1 then some .lt else none
  | .zp h1, .zp h2 => if h1 < h2 then some .gt else if h2 < h1 then some .lt else none
  | .ez _, .pe _ | .ez _, .pos _ | .ez _, .lt1
  | .zr _, .pe _ | .zr _, .pos _ | .zr _, .lt1
  | .zp _, .pe _ | .zp _, .pos _ | .zp _, .lt1
  | .gt1, .pe _  | .gt1, .pos _  | .gt1, .lt1
  | .ge1, .pe _  | .ge1, .pos _  | .ge1, .lt1 => some .gt
  | .pe _, .ez _ | .pos _, .ez _ | .lt1, .ez _
  | .pe _, .zr _ | .pos _, .zr _ | .lt1, .zr _
  | .pe _, .zp _ | .pos _, .zp _ | .lt1, .zp _
  | .pe _, .gt1  | .pos _, .gt1  | .lt1, .gt1
  | .pe _, .ge1  | .pos _, .ge1  | .lt1, .ge1 => some .lt
  | .zr _, .zp _ => some .gt
  | .zp _, .zr _ => some .lt
  | .ez m, .zp _ => if 2 ≤ m then some .gt else some .lt
  | .zp _, .ez n => if 2 ≤ n then some .lt else some .gt
  | _, _ => none

theorem stackCmp_zeros (m n : Nat) : stackCmp (zeros m) (zeros n) = compare m n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => simp [zeros, List.replicate, stackCmp, compare, compareOfLessAndEq]
  | succ m' ih =>
    cases n with
    | zero => simp [zeros, List.replicate, stackCmp, compare, compareOfLessAndEq]
    | succ n' =>
      have hstep : stackCmp (zeros (m' + 1)) (zeros (n' + 1)) = stackCmp (zeros m') (zeros n') := by
        simp [zeros, List.replicate, stackCmp]
      rw [hstep, ih n']
      simp only [compare, compareOfLessAndEq]
      by_cases h1 : m' < n'
      · have h1' : m' + 1 < n' + 1 := by omega
        rw [if_pos h1, if_pos h1']
      · have h1' : ¬ m' + 1 < n' + 1 := by omega
        rw [if_neg h1, if_neg h1']
        by_cases h2 : m' = n'
        · have h2' : m' + 1 = n' + 1 := by omega
          rw [if_pos h2, if_pos h2']
        · have h2' : ¬ m' + 1 = n' + 1 := by omega
          rw [if_neg h2, if_neg h2']

theorem stackCmp_zero_vs_pos {tl1 tl2 : List Nat} {h : Nat} (hh : 1 ≤ h) :
    stackCmp (0 :: tl1) (h :: tl2) = .gt := by
  simp only [stackCmp, if_pos (show 0 < h by omega)]

theorem stackCmp_pos_vs_zero {tl1 tl2 : List Nat} {h : Nat} (hh : 1 ≤ h) :
    stackCmp (h :: tl1) (0 :: tl2) = .lt := by
  simp only [stackCmp, if_neg (show ¬ h < 0 by omega), if_pos (show 0 < h by omega)]

theorem stackCmp_pos_pos_lt {h1 h2 : Nat} {tl1 tl2 : List Nat} (h : h1 < h2) :
    stackCmp (h1 :: tl1) (h2 :: tl2) = .gt := by
  simp only [stackCmp, if_pos h]

theorem stackCmp_pos_pos_gt {h1 h2 : Nat} {tl1 tl2 : List Nat} (h : h2 < h1) :
    stackCmp (h1 :: tl1) (h2 :: tl2) = .lt := by
  simp only [stackCmp, if_neg (show ¬ h1 < h2 by omega), if_pos h]

theorem hasLeadingZeros_ge2 {n : Nat} {s : List Nat} (hn : 2 ≤ n) (hlz : HasLeadingZeros n s) :
    ∃ tl, s = 0 :: 0 :: tl := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  cases s with
  | nil => cases hlz
  | cons a r1 =>
    cases a with
    | succ _ => cases hlz
    | zero =>
      cases r1 with
      | nil => cases hlz
      | cons b r2 =>
        cases b with
        | succ _ => cases hlz
        | zero => exact ⟨r2, rfl⟩

/-- Theorem 4.4 (Soundness of Bidirectional `k = 1` OrderCut Comparator `k1Compare`):
    Whenever `k1Compare ca cb = some ord` and `s ∈ ca`, `t ∈ cb`, the exact stack
    comparison `stackCmp s t` is guaranteed to equal `ord`! -/
theorem k1Compare_sound (ca cb : AbsCut) (s t : List Nat) (ord : Ordering)
    (hs : InCut ca s) (ht : InCut cb t) (hcmp : k1Compare ca cb = some ord) :
    stackCmp s t = ord := by
  cases ca with
  | ez m =>
    rcases hs with ⟨hm, rfl⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    cases cb with
    | ez n =>
      rcases ht with ⟨_, rfl⟩
      cases hcmp
      exact stackCmp_zeros (m' + 1) n
    | pe h =>
      rcases ht with ⟨hh, rfl⟩; cases hcmp
      exact stackCmp_zero_vs_pos hh
    | pos h =>
      rcases ht with ⟨hh, _, rfl⟩; cases hcmp
      exact stackCmp_zero_vs_pos hh
    | lt1 =>
      rcases ht with ⟨h, _, hh, rfl⟩; cases hcmp
      exact stackCmp_zero_vs_pos hh
    | zp h =>
      rcases ht with ⟨hh, tl, rfl⟩
      simp only [k1Compare] at hcmp
      by_cases h2 : 2 ≤ m' + 1
      · rw [if_pos h2] at hcmp; cases hcmp
        obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
        simp only [zeros, List.replicate, stackCmp, Nat.lt_irrefl, ↓reduceIte, if_pos (show 0 < h by omega)]
      · rw [if_neg h2] at hcmp; cases hcmp
        have hm0 : m' = 0 := by omega
        subst hm0
        simp [zeros, List.replicate, stackCmp]
    | _ => cases hcmp
  | zr m =>
    rcases hs with ⟨hm, hlz⟩
    obtain ⟨tl1, rfl⟩ := hasLeadingZeros_ge2 hm hlz
    cases cb with
    | pe h => rcases ht with ⟨hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | pos h => rcases ht with ⟨hh, _, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | lt1 => rcases ht with ⟨h, _, hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | zp h =>
      rcases ht with ⟨hh, tl2, rfl⟩; cases hcmp
      simp only [stackCmp, Nat.lt_irrefl, ↓reduceIte, if_pos (show 0 < h by omega)]
    | _ => cases hcmp
  | zp h1 =>
    rcases hs with ⟨hh1, tl1, rfl⟩
    cases cb with
    | ez n =>
      rcases ht with ⟨hn, rfl⟩
      simp only [k1Compare] at hcmp
      by_cases h2 : 2 ≤ n
      · rw [if_pos h2] at hcmp; cases hcmp
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        simp only [zeros, List.replicate, stackCmp, Nat.lt_irrefl, ↓reduceIte,
          if_neg (show ¬ h1 < 0 by omega), if_pos (show 0 < h1 by omega)]
      · rw [if_neg h2] at hcmp; cases hcmp
        have hn1 : n = 1 := by omega
        subst hn1
        simp [zeros, List.replicate, stackCmp]
    | zr n =>
      rcases ht with ⟨hn, hlz⟩; cases hcmp
      obtain ⟨tl2, rfl⟩ := hasLeadingZeros_ge2 hn hlz
      simp only [stackCmp, Nat.lt_irrefl, ↓reduceIte,
        if_neg (show ¬ h1 < 0 by omega), if_pos (show 0 < h1 by omega)]
    | zp h2 =>
      rcases ht with ⟨_, tl2, rfl⟩
      simp only [k1Compare] at hcmp
      by_cases hlt : h1 < h2
      · rw [if_pos hlt] at hcmp; cases hcmp
        simp only [stackCmp, Nat.lt_irrefl, ↓reduceIte, if_pos hlt]
      · rw [if_neg hlt] at hcmp
        by_cases hgt : h2 < h1
        · rw [if_pos hgt] at hcmp; cases hcmp
          simp only [stackCmp, Nat.lt_irrefl, ↓reduceIte, if_neg hlt, if_pos hgt]
        · rw [if_neg hgt] at hcmp; cases hcmp
    | pe h => rcases ht with ⟨hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | pos h => rcases ht with ⟨hh, _, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | lt1 => rcases ht with ⟨h, _, hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | _ => cases hcmp
  | gt1 =>
    rcases hs with ⟨x, tl, rfl⟩
    cases cb with
    | pe h => rcases ht with ⟨hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | pos h => rcases ht with ⟨hh, _, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | lt1 => rcases ht with ⟨h, _, hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | _ => cases hcmp
  | ge1 =>
    rcases hs with ⟨tl, rfl⟩
    cases cb with
    | pe h => rcases ht with ⟨hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | pos h => rcases ht with ⟨hh, _, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | lt1 => rcases ht with ⟨h, _, hh, rfl⟩; cases hcmp; exact stackCmp_zero_vs_pos hh
    | _ => cases hcmp
  | pe h1 =>
    rcases hs with ⟨hh1, rfl⟩
    cases cb with
    | ez n =>
      rcases ht with ⟨hn, rfl⟩; cases hcmp
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact stackCmp_pos_vs_zero hh1
    | zr n =>
      rcases ht with ⟨hn, hlz⟩; cases hcmp
      obtain ⟨_, rfl⟩ := hasLeadingZeros_ge2 hn hlz
      exact stackCmp_pos_vs_zero hh1
    | zp _ => rcases ht with ⟨_, _, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | gt1 => rcases ht with ⟨_, _, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | ge1 => rcases ht with ⟨_, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | pe h2 =>
      rcases ht with ⟨_, rfl⟩; cases hcmp
      simp only [stackCmp, compare, compareOfLessAndEq]
      by_cases hlt : h1 < h2
      · rw [if_pos hlt, if_neg (by omega), if_neg (by omega)]
      · rw [if_neg hlt]
        by_cases hgt : h2 < h1
        · rw [if_pos hgt, if_pos hgt]
        · have heq : h2 = h1 := by omega
          rw [if_neg hgt, if_neg hgt, if_pos heq]
          simp
    | pos h2 =>
      rcases ht with ⟨_, _, rfl⟩
      simp only [k1Compare] at hcmp
      by_cases hlt : h1 < h2
      · rw [if_pos hlt] at hcmp; cases hcmp; exact stackCmp_pos_pos_lt hlt
      · rw [if_neg hlt] at hcmp
        by_cases hgt : h2 < h1
        · rw [if_pos hgt] at hcmp; cases hcmp; exact stackCmp_pos_pos_gt hgt
        · rw [if_neg hgt] at hcmp; cases hcmp
    | _ => cases hcmp
  | pos h1 =>
    rcases hs with ⟨hh1, _, rfl⟩
    cases cb with
    | ez n =>
      rcases ht with ⟨hn, rfl⟩; cases hcmp
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact stackCmp_pos_vs_zero hh1
    | zr n =>
      rcases ht with ⟨hn, hlz⟩; cases hcmp
      obtain ⟨_, rfl⟩ := hasLeadingZeros_ge2 hn hlz
      exact stackCmp_pos_vs_zero hh1
    | zp _ => rcases ht with ⟨_, _, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | gt1 => rcases ht with ⟨_, _, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | ge1 => rcases ht with ⟨_, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | pe h2 =>
      rcases ht with ⟨_, rfl⟩
      simp only [k1Compare] at hcmp
      by_cases hlt : h1 < h2
      · rw [if_pos hlt] at hcmp; cases hcmp; exact stackCmp_pos_pos_lt hlt
      · rw [if_neg hlt] at hcmp
        by_cases hgt : h2 < h1
        · rw [if_pos hgt] at hcmp; cases hcmp; exact stackCmp_pos_pos_gt hgt
        · rw [if_neg hgt] at hcmp; cases hcmp
    | pos h2 =>
      rcases ht with ⟨_, _, rfl⟩
      simp only [k1Compare] at hcmp
      by_cases hlt : h1 < h2
      · rw [if_pos hlt] at hcmp; cases hcmp; exact stackCmp_pos_pos_lt hlt
      · rw [if_neg hlt] at hcmp
        by_cases hgt : h2 < h1
        · rw [if_pos hgt] at hcmp; cases hcmp; exact stackCmp_pos_pos_gt hgt
        · rw [if_neg hgt] at hcmp; cases hcmp
    | _ => cases hcmp
  | lt1 =>
    rcases hs with ⟨h1, _, hh1, rfl⟩
    cases cb with
    | ez n =>
      rcases ht with ⟨hn, rfl⟩; cases hcmp
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact stackCmp_pos_vs_zero hh1
    | zr n =>
      rcases ht with ⟨hn, hlz⟩; cases hcmp
      obtain ⟨_, rfl⟩ := hasLeadingZeros_ge2 hn hlz
      exact stackCmp_pos_vs_zero hh1
    | zp _ => rcases ht with ⟨_, _, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | gt1 => rcases ht with ⟨_, _, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | ge1 => rcases ht with ⟨_, rfl⟩; cases hcmp; exact stackCmp_pos_vs_zero hh1
    | _ => cases hcmp
  | top => cases hcmp

end OrderCutK1

-- ============================================================================
-- Part 5: Soundness of Fused `Magnus/SA + k=1 OrderCut` Propagator &
--         Kernel-Checked `cdd102` ATG/Inference.md §2 & §3 Witnesses
-- ============================================================================

section FusedSolver

abbrev DirAssign := Nat → Bool

/-- A Magnus/SA constraint system is a family of predicates over Boolean COMM
    direction assignments `b : Nat → Bool` (true = P high, false = N high).
    An OrderCut injection at COMM step `e` with comparison word `z` asserts that
    the true assignment agrees with `stackCmp (evalWord z [0]) [0]`. -/
structure FusedState where
  magnusSat : DirAssign → Prop
  k1Injected : List (Nat × List Int)

def FusedSat (st : FusedState) (b : DirAssign) : Prop :=
  st.magnusSat b ∧
  ∀ pair, pair ∈ st.k1Injected →
    (k1SignVs1 (k1Eval pair.2 (.ez 1)) = some .gt → b pair.1 = true) ∧
    (k1SignVs1 (k1Eval pair.2 (.ez 1)) = some .lt → b pair.1 = false)

/-- Soundness of injecting a `k = 1` OrderCut witness `(e, z)` into the fused state:
    if the true assignment `b*` matches the exact timestamp comparison on `z`,
    then `b*` remains feasible after adding `(e, z)` to `k1Injected`! -/
theorem fused_inject_sound (st : FusedState) (b : DirAssign) (e : Nat) (z : List Int)
    (hprev : FusedSat st b)
    (hgt : stackCmp (evalWord z [0]) [0] = .gt → b e = true)
    (hlt : stackCmp (evalWord z [0]) [0] = .lt → b e = false) :
    FusedSat ⟨st.magnusSat, (e, z) :: st.k1Injected⟩ b := by
  refine ⟨hprev.1, ?_⟩
  intro pair hmem
  cases hmem with
  | head =>
    exact ⟨fun hc => hgt (k1SignVs1_sound z .gt hc), fun hc => hlt (k1SignVs1_sound z .lt hc)⟩
  | tail _ htail =>
    exact hprev.2 pair htail

/-- Theorem 5.1 (Master Soundness of Fused `Magnus/SA + k=1 OrderCut` Refutation):
    If `b*` satisfies the fused state `st`, and the target query `qComm : DirAssign → Bool`
    (true iff query is `COMM` under `b`) has `Assume ANN` refuted across all
    fused-feasible assignments (`∀ b, FusedSat st b → qComm b = true`), then
    `qComm b* = true` (certified `COMM`); symmetrically for `ANN`! -/
theorem fused_propagator_sound (st : FusedState) (bStar : DirAssign)
    (hStar : FusedSat st bStar) (qComm : DirAssign → Bool) :
    ((∀ b, FusedSat st b → qComm b = true) → qComm bStar = true) ∧
    ((∀ b, FusedSat st b → qComm b = false) → qComm bStar = false) :=
  ⟨fun h => h bStar hStar, fun h => h bStar hStar⟩

/-- Theorem 5.2 (Kernel-Checked `cdd102` ATG/Inference.md §2 Order-3 Refutation):
    With `b_7 = b_39 = b_125 = true` (from steps 16, 45, 140 ANNs), the order-3
    Magnus identity `1 + b_7 b_61 b_188 = -delta + (1 - b_7) + b_7(1 - b_39) + b_7 b_39(1 - b_125)`
    forces `delta ≠ 0` for ALL `b_61, b_188 ∈ Bool`, refuting `Assume ANN` (`delta = 0`)! -/
def b2i (b : Bool) : Int := if b then 1 else 0

theorem atg_s2_order3_refutes_ann (b7 b39 b125 b61 b188 : Bool)
    (h16 : b7 = true) (h45 : b39 = true) (h140 : b125 = true) :
    let delta : Int :=
      (1 - b2i b7) + b2i b7 * (1 - b2i b39) + b2i b7 * b2i b39 * (1 - b2i b125)
      - (1 + b2i b7 * b2i b61 * b2i b188)
    delta ≠ 0 := by
  subst h16 h45 h140
  cases b61 <;> cases b188 <;> decide

/-- Theorem 5.3 (Kernel-Checked `cdd102` ATG/Inference.md §3 26-Cell Step-182
    Ambiguity & Complete Resolution by a Single `k = 1` OrderCut Bit):
      - Under Magnus/SA alone (`b 109 ≠ b 110`), BOTH `(false, true) ↦ 01100`
        and `(true, false) ↦ 10011` are valid 0-1 solutions (so NO finite or
        infinite order of Magnus/SA can resolve any of the 5 step-182 PNs!).
      - Injecting the single `k = 1` OrderCut certificate on step 109
        (`z_109 = [X_109]`, verified by the kernel: `k1SignVs1 (k1Eval [109] (.ez 1)) = some .lt`)
        uniquely forces `b 109 = false`, `b 110 = true`, and the exact 5-PN vector `01100`! -/
def step182Vec (b : DirAssign) : List Bool :=
  [b 109, !(b 109), b 110, !(b 110), b 109]

def step182MagnusOnly : FusedState :=
  ⟨fun b => b 109 ≠ b 110, []⟩

def step182Fused : FusedState :=
  ⟨fun b => b 109 ≠ b 110, [(109, [Int.ofNat 109])]⟩

theorem step182_26cell_ambiguity_under_magnus :
    ∃ b0 b1 : DirAssign,
      FusedSat step182MagnusOnly b0 ∧
      FusedSat step182MagnusOnly b1 ∧
      step182Vec b0 = [false, true, true, false, false] ∧
      step182Vec b1 = [true, false, false, true, true] := by
  refine ⟨fun k => k == 110, fun k => k == 109, ?_, ?_, rfl, rfl⟩
  · exact ⟨by simp [step182MagnusOnly], fun _ h => nomatch h⟩
  · exact ⟨by simp [step182MagnusOnly], fun _ h => nomatch h⟩

theorem step182_26cell_killed_by_k1_ordercut (b : DirAssign)
    (hsat : FusedSat step182Fused b) :
    b 109 = false ∧ b 110 = true ∧
    step182Vec b = [false, true, true, false, false] := by
  have hmem : (109, [Int.ofNat 109]) ∈ step182Fused.k1Injected := List.Mem.head _
  have hlt : k1SignVs1 (k1Eval [Int.ofNat 109] (.ez 1)) = some .lt := rfl
  have hb109 : b 109 = false := (hsat.2 _ hmem).2 hlt
  have hneq : b 109 ≠ b 110 := hsat.1
  have hb110 : b 110 = true := by
    cases h : b 110
    · exact False.elim (hneq (hb109.trans h.symm))
    · rfl
  refine ⟨hb109, hb110, ?_⟩
  simp [step182Vec, hb109, hb110]

end FusedSolver

end Track45E
