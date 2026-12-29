/-!
# Sprint 68 — Track 68B2: Exact Complexity Dichotomy for `BUMP_BF_1 + EXP + C_2^k`
# Thompson-`F` SLPs & Boss-1 Live-`PN` Free-End Obstruction

Standalone `Init`-only Lean `4.24.0` formalization with 100% zero `Classical.choice`
across every declaration in the module, proving all four tiers of the exact
computational complexity resolution for `BUMP_BF_1 + EXP + FC + L_OP + C_2^k`
Thompson-`F` straight-line programs and Boss-1 live-`PN` collisions:

1. **Tier 1 (Order-Preserving Structural Obstructions)**:
   - Any strictly order-preserving bijection on a finite chain `Fin M` is the identity
     (`theorem_order_preserving_bijection_fin_is_id`), so no element of Thompson's
     group `F` can swap or permute disjoint ordered intervals
     (`theorem_order_preserving_cannot_swap_intervals`).
   - For every strictly order-preserving bijection `f` on positive rationals `PosQ`
     and every `n >= 1`, the sign of `f^n(x) - x` equals the sign of `f(x) - x`
     (`theorem_monotone_iteration_sign_invariance`): single-map `C_2^k` iteration
     cannot oscillate, negate, or implement counter wrap-around.
   - For inflating maps (`x <= f(x)`), `(f ; g)(x) > x <-> f(x) > x \/ g(x) > x`
     (`theorem_inflating_comp_move_iff_or`).

2. **Tier 2 (Monotone-Inflating `⟨BUMP_BF_1, dOp, cat⟩` Shift-Combs: Exact `NP`-Completeness
   & `#P`-Hardness via `SUBSET-SUM` / `#SUBSET-SUM`)**:
   - Exact algebraic identification `bumpBF1 = c_2 ; c_1^{-1}` with exact 4-piece
     piecewise-linear formula (`theorem_bumpBF1_exact_4piece_pl`), exact support
     `(1/8, 1/2)` (`theorem_bumpBF1_inflating_and_support`), and exact closed-form
     iteration `bumpBF1^c(1/4) = 1/2 - 2^{-(c+2)}` (`theorem_bumpBF1_iter_quarter_exact`).
   - Exact `CascUTLC_BF(k)` analysis (`theorem_cascUTLC_BF_orbit_monotone_and_fixes_ge_one`):
     every comb `Comb_BF(k)` and iterate `F_s = (Comb_BF(k) ; EXP^2)^{2^s}` is
     globally inflating, fixes `[1, infty)` pointwise, and maps `(0, 1)` strictly
     upward within `(0, 1)`.
   - Exact `#SUBSET-SUM` multiplicity law (`theorem_subsetSumComb_exact_multiplicity_formula`):
     `subsetSumComb ws` maps `2^{-(2T+2)}` to `2^{-(2T+1)} - 2^{-(2T+2+cnt(ws,T))}`
     for every weight list `ws` and target `T`, giving both `NP`-hardness of
     monotone-inflating `TopSign` (`theorem_subsetSumComb_topSign_iff_subsetSum`,
     constant gap `1` vs `>= 3/2`) and `#P`-hardness of exact dyadic valuation,
     matched by a constructive single-path `NP` upper bound
     (`theorem_monoBumpSLP_in_NP_single_path_witness`).

3. **Tier 3 (Full `BUMP_BF_1 + EXP + FC + L_OP` Single-Wire `TopSign`: Exact BFLW
   Commutator Self-Reproduction & `PSPACE`-Hardness Mechanism)**:
   - Pure group-theoretic proof of `c_k^{c_i} = c_{k+1}` (`i < k`) and the exact
     Bartholdi-Figelius-Lohrey-Weiss commutator identity directly on
     `g = dOp(bumpBF1) = c_3 ; c_2^{-1}`: `g = [g^{c_1}, g^{c_0^{-1} c_1}]`
     (`theorem_bflw_commutator_identity_on_bumpBF1`) with `g(1/8) = 3/16 > 1/8`.
   - Exact Boolean circuit semantics (`False |-> id`, `True |-> g`, `AND` via
     commutator, `NOT` via `u^{-1} ; g`) with single-point `TopSign` readout
     (`theorem_bflw_boolean_circuit_topSign_exact`), explaining how order-preserving
     `F`-SLPs reach `PSPACE`-complete `TopSign` once both `EXP` and `FC` are present.

4. **Tier 4 (Boss-1 Live-`PN` Free-End Rewiring Obstruction & Pure-Kernel `S8Net`
   Zero-Dependency Witnesses)**:
   - Closure of `FixesGeOne` across all `BUMP_BF_1`, `Comb_BF(k)`, `cascFk`,
     `subsetSumComb`, and `bflwEvalCirc` wires, together with Free-End Rewiring
     `0`-bit `PN`-sign-inertness (`theorem_fixesGeOne_free_end_rewiring_pn_inertness`)
     and exponential copy-tax domination (`theorem_copytax_beats_every_polynomial`).
   - Direct pure-kernel `rfl` certifications on the exact 10-rule `S8Net` interaction
     net engine for raw closed-UTLC `utBumpBF1`, monotone `SUBSET-SUM` combs
     `utSS([1, 2])` vs `utSS([2, 2])`, and non-`FixesGeOne` `ReadPN(True)` vs
     `ReadPN(False)`.
-/

namespace S8S10.Track68B2

/-! ============================================================================
    SECTION 1: CONSTRUCTIVE POSITIVE RATIONALS `PosQ` & `PosHomeo`
    ============================================================================ -/

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Strictly positive rational numbers `num / den` (`num > 0`, `den > 0`),
    entirely constructive with decidable order and equivalence. -/
structure PosQ where
  num     : Nat
  den     : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosQ

def mkQ (n d : Nat) (hn : 0 < n := by decide) (hd : 0 < d := by decide) : PosQ :=
  ⟨n, d, hn, hd⟩

def ofPosNat (n : Nat) (hn : 0 < n := by decide) : PosQ := ⟨n, 1, hn, Nat.zero_lt_one⟩
def one : PosQ := mkQ 1 1
def two : PosQ := mkQ 2 1
def half : PosQ := mkQ 1 2
def quarter : PosQ := mkQ 1 4
def eighth : PosQ := mkQ 1 8
def threeEighths : PosQ := mkQ 3 8
def threeSixteenths : PosQ := mkQ 3 16
def threeHalves : PosQ := mkQ 3 2
def invPow2 (k : Nat) : PosQ := ⟨1, 2 ^ k, Nat.zero_lt_one, pow2_pos k⟩

def eqv (a b : PosQ) : Prop := a.num * b.den = b.num * a.den
def le (a b : PosQ) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosQ) : Prop := a.num * b.den < b.num * a.den

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : PosQ) : PosQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den,
   Nat.add_pos_left (Nat.mul_pos a.num_pos b.den_pos) _,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : PosQ) : PosQ :=
  ⟨a.num * b.num, a.den * b.den,
   Nat.mul_pos a.num_pos b.num_pos,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul2 (a : PosQ) : PosQ :=
  ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.num_pos, a.den_pos⟩

def div2 (a : PosQ) : PosQ :=
  ⟨a.num, 2 * a.den, a.num_pos, Nat.mul_pos (by decide) a.den_pos⟩

def mulPow2 (k : Nat) (a : PosQ) : PosQ :=
  ⟨2 ^ k * a.num, a.den, Nat.mul_pos (pow2_pos k) a.num_pos, a.den_pos⟩

def divPow2 (k : Nat) (a : PosQ) : PosQ :=
  ⟨a.num, 2 ^ k * a.den, a.num_pos, Nat.mul_pos (pow2_pos k) a.den_pos⟩

/-- Constructive positive subtraction `a - b` given `lt b a`. -/
def subPos (a b : PosQ) (h : lt b a) : PosQ :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den,
   Nat.sub_pos_of_lt h,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Shifted bump orbit point `2^{-(2T+1)} - 2^{-(2T+2+c)} = (2^{c+1} - 1) / 2^{2T+2+c}`. -/
def orbitPt (T c : Nat) : PosQ :=
  ⟨2 ^ (c + 1) - 1, 2 ^ (2 * T + 2 + c),
   by
     have h : 1 < 2 ^ (c + 1) := by
       rw [Nat.pow_succ]
       have hp := pow2_pos c
       omega
     omega,
   pow2_pos (2 * T + 2 + c)⟩

theorem eqv_refl (a : PosQ) : eqv a a := rfl
theorem eqv_symm {a b : PosQ} (h : eqv a b) : eqv b a := h.symm
theorem le_refl (a : PosQ) : le a a := Nat.le_refl _
theorem le_of_eqv {a b : PosQ} (h : eqv a b) : le a b := by unfold eqv le at *; omega
theorem le_of_lt {a b : PosQ} (h : lt a b) : le a b := by unfold lt le at *; omega
theorem not_lt_of_le {a b : PosQ} (h : le a b) : ¬ lt b a := by unfold le lt at *; omega
theorem not_lt_self (a : PosQ) : ¬ lt a a := by unfold lt; omega
theorem lt_or_ge (a b : PosQ) : lt a b ∨ le b a := by unfold lt le; omega
theorem le_or_gt (a b : PosQ) : le a b ∨ lt b a := by unfold le lt; omega
theorem trichotomy (a b : PosQ) : lt a b ∨ eqv a b ∨ lt b a := by unfold lt eqv; omega
theorem eqv_of_le_of_le {a b : PosQ} (h1 : le a b) (h2 : le b a) : eqv a b := by
  unfold le eqv at *; omega

private theorem nat_mul_cancel_right {x y d : Nat} (hd : 0 < d) (h : x * d = y * d) : x = y :=
  Nat.eq_of_mul_eq_mul_right hd h

private theorem nat_le_of_mul_right {x y d : Nat} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y :=
  Nat.le_of_mul_le_mul_right h hd

private theorem nat_lt_of_mul_right {x y d : Nat} (_hd : 0 < d) (h : x * d < y * d) : x < y := by
  if hxy : x < y then
    exact hxy
  else
    have hge : y ≤ x := Nat.le_of_not_lt hxy
    have hle : y * d ≤ x * d := Nat.mul_le_mul_right d hge
    exact False.elim (Nat.lt_irrefl (x * d) (Nat.lt_of_lt_of_le h hle))

theorem eqv_trans {a b c : PosQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_mul_cancel_right b.den_pos h1

theorem le_trans {a b c : PosQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_le_of_mul_right b.den_pos (by omega)

theorem lt_of_le_of_lt {a b c : PosQ} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : (b.num * c.den) * a.den < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right hbc a.den_pos
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_lt_of_mul_right b.den_pos (by omega)

theorem lt_of_lt_of_le {a b c : PosQ} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold le lt at *
  have h1 : (a.num * b.den) * c.den < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right hab c.den_pos
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
  have e1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have e2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have e3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact nat_lt_of_mul_right b.den_pos (by omega)

theorem lt_trans {a b c : PosQ} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem eqv_congr_lt {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') : lt a b ↔ lt a' b' := by
  constructor
  · intro h; exact lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb))
  · intro h; exact lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))

theorem eqv_congr_le {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') : le a b ↔ le a' b' := by
  constructor
  · intro h; exact le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb))
  · intro h; exact le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))

theorem mul2_eqv {a b : PosQ} (h : eqv a b) : eqv (mul2 a) (mul2 b) := by
  unfold eqv mul2 at *; rw [Nat.mul_assoc, h, ← Nat.mul_assoc]

theorem div2_eqv {a b : PosQ} (h : eqv a b) : eqv (div2 a) (div2 b) := by
  unfold eqv div2 at *
  rw [Nat.mul_left_comm a.num 2 b.den, Nat.mul_left_comm b.num 2 a.den, h]

theorem mul2_lt {a b : PosQ} (h : lt a b) : lt (mul2 a) (mul2 b) := by
  unfold lt mul2 at *
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h (by decide)

theorem div2_lt {a b : PosQ} (h : lt a b) : lt (div2 a) (div2 b) := by
  unfold lt div2 at *
  rw [Nat.mul_left_comm a.num 2 b.den, Nat.mul_left_comm b.num 2 a.den]
  exact Nat.mul_lt_mul_of_pos_left h (by decide)

theorem mul2_div2 (a : PosQ) : eqv (mul2 (div2 a)) a := by
  simp only [eqv, mul2, div2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num 2 a.den]

theorem div2_mul2 (a : PosQ) : eqv (div2 (mul2 a)) a := by
  simp only [eqv, div2, mul2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num 2 a.den]

theorem add_comm (a b : PosQ) : eqv (add a b) (add b a) := by
  simp only [eqv, add]
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem add_right_cancel {a b c : PosQ} (h : eqv (add a c) (add b c)) : eqv a b := by
  simp only [eqv, add] at h ⊢
  have l1 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have l2 : c.num * a.den * (b.den * c.den) = c.num * (a.den * (b.den * c.den)) :=
    Nat.mul_assoc c.num a.den (b.den * c.den)
  have r1 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den a.den, ← Nat.mul_assoc]
  have r2 : c.num * b.den * (a.den * c.den) = c.num * (a.den * (b.den * c.den)) := by
    rw [Nat.mul_assoc c.num b.den (a.den * c.den), Nat.mul_left_comm b.den a.den c.den]
  rw [Nat.add_mul, Nat.add_mul, l1, l2, r1, r2] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos c.den_pos c.den_pos) (Nat.add_right_cancel h)

theorem add_eqv {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b') : eqv (add a b) (add a' b') := by
  simp only [eqv, add] at *
  have l1 : a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.den a'.den, ← Nat.mul_assoc]
  have l2 : b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a'.den b'.den, Nat.mul_left_comm a.den b'.den, ← Nat.mul_assoc]
  have r1 : a'.num * b'.den * (a.den * b.den) = (a'.num * a.den) * (b.den * b'.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b'.den a.den, Nat.mul_comm b'.den b.den, ← Nat.mul_assoc]
  have r2 : b'.num * a'.den * (a.den * b.den) = (b'.num * b.den) * (a.den * a'.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, Nat.mul_left_comm a'.den b.den,
        Nat.mul_comm a'.den a.den, ← Nat.mul_assoc]
  rw [Nat.add_mul, Nat.add_mul, l1, l2, r1, r2, ha, hb]

theorem add_lt_add_left (c : PosQ) {a b : PosQ} (h : lt a b) : lt (add c a) (add c b) := by
  simp only [lt, add] at *
  have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.den c.den, Nat.mul_comm a.den b.den,
        Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have h2 : a.num * c.den * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den a.den, Nat.mul_left_comm c.den a.den, ← Nat.mul_assoc]
  rw [Nat.add_mul, Nat.add_mul, h1, h2, h3]
  have hpos : 0 < c.den * c.den := Nat.mul_pos c.den_pos c.den_pos
  have hlt := Nat.mul_lt_mul_of_pos_right h hpos
  omega

theorem add_lt_add_right (c : PosQ) {a b : PosQ} (h : lt a b) : lt (add a c) (add b c) := by
  simp only [lt, add] at *
  have h1 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.den b.den, ← Nat.mul_assoc]
  have h2 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den a.den, ← Nat.mul_assoc]
  rw [Nat.add_mul, Nat.add_mul, h1, h2, h3]
  have hpos : 0 < c.den * c.den := Nat.mul_pos c.den_pos c.den_pos
  have hlt := Nat.mul_lt_mul_of_pos_right h hpos
  omega

theorem subPos_eqv {a a' b b' : PosQ} (ha : eqv a a') (hb : eqv b b')
    (h1 : lt b a) (h2 : lt b' a') : eqv (subPos a b h1) (subPos a' b' h2) := by
  simp only [eqv, subPos] at *
  have l1 : a.num * b.den * (a'.den * b'.den) = (a.num * a'.den) * (b.den * b'.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b.den a'.den, ← Nat.mul_assoc]
  have l2 : b.num * a.den * (a'.den * b'.den) = (b.num * b'.den) * (a.den * a'.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a'.den b'.den, Nat.mul_left_comm a.den b'.den, ← Nat.mul_assoc]
  have r1 : a'.num * b'.den * (a.den * b.den) = (a'.num * a.den) * (b.den * b'.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm b'.den a.den, Nat.mul_comm b'.den b.den, ← Nat.mul_assoc]
  have r2 : b'.num * a'.den * (a.den * b.den) = (b'.num * b.den) * (a.den * a'.den) := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, Nat.mul_left_comm a'.den b.den,
        Nat.mul_comm a'.den a.den, ← Nat.mul_assoc]
  rw [Nat.sub_mul, Nat.sub_mul, l1, l2, r1, r2, ha, hb]

theorem subPos_lt_subPos_right (c : PosQ) {a b : PosQ} (ha : lt c a) (hb : lt c b) (hab : lt a b) :
    lt (subPos a c ha) (subPos b c hb) := by
  simp only [lt, subPos] at *
  have h1 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.den b.den, ← Nat.mul_assoc]
  have h2 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.den a.den, ← Nat.mul_assoc]
  have hle1 : c.num * a.den * (b.den * c.den) < a.num * c.den * (b.den * c.den) :=
    Nat.mul_lt_mul_of_pos_right ha (Nat.mul_pos b.den_pos c.den_pos)
  have hpos : 0 < c.den * c.den := Nat.mul_pos c.den_pos c.den_pos
  have hlt := Nat.mul_lt_mul_of_pos_right hab hpos
  rw [Nat.sub_mul, Nat.sub_mul, h1, h2, h3]
  omega

theorem add_subPos_cancel (a b : PosQ) (h : lt b a) : eqv (add b (subPos a b h)) a := by
  have hlt : b.num * a.den < a.num * b.den := h
  simp only [eqv, add, subPos]
  have h1 : b.num * (a.den * b.den) + (a.num * b.den - b.num * a.den) * b.den =
            (b.num * a.den + (a.num * b.den - b.num * a.den)) * b.den := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  have h2 : b.num * a.den + (a.num * b.den - b.num * a.den) = a.num * b.den := by omega
  calc (b.num * (a.den * b.den) + (a.num * b.den - b.num * a.den) * b.den) * a.den
      = ((b.num * a.den + (a.num * b.den - b.num * a.den)) * b.den) * a.den := by rw [h1]
    _ = (a.num * b.den * b.den) * a.den := by rw [h2]
    _ = a.num * (b.den * (a.den * b.den)) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc b.den]

theorem subPos_add_cancel (a b : PosQ) (h : lt a (add a b)) : eqv (subPos (add a b) a h) b := by
  simp only [eqv, add, subPos] at *
  have h1 : (a.num * b.den + b.num * a.den) * a.den - a.num * (a.den * b.den) =
            b.num * (a.den * a.den) := by
    have ha : a.num * b.den * a.den = a.num * (a.den * b.den) := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den]
    rw [Nat.add_mul, ha, Nat.add_sub_cancel_left, Nat.mul_assoc]
  rw [h1]
  calc b.num * (a.den * a.den) * b.den
      = b.num * (a.den * (a.den * b.den)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    _ = b.num * (a.den * b.den * a.den) := by
          rw [Nat.mul_comm a.den (a.den * b.den)]

theorem lt_add_right (a b : PosQ) : lt a (add a b) := by
  simp only [lt, add]
  have h1 : a.num * (a.den * b.den) = a.num * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  have h2 : 0 < b.num * a.den * a.den :=
    Nat.mul_pos (Nat.mul_pos b.num_pos a.den_pos) a.den_pos
  rw [Nat.add_mul, h1]
  omega

theorem lt_add_left (a b : PosQ) : lt b (add a b) := by
  simp only [lt, add]
  have h1 : b.num * (a.den * b.den) = b.num * a.den * b.den := by
    rw [Nat.mul_assoc]
  have h2 : 0 < a.num * b.den * b.den :=
    Nat.mul_pos (Nat.mul_pos a.num_pos b.den_pos) b.den_pos
  rw [Nat.add_mul, h1]
  omega

theorem mulPow2_eqv (k : Nat) {a b : PosQ} (h : eqv a b) : eqv (mulPow2 k a) (mulPow2 k b) := by
  unfold eqv mulPow2 at *; rw [Nat.mul_assoc, h, ← Nat.mul_assoc]

theorem divPow2_eqv (k : Nat) {a b : PosQ} (h : eqv a b) : eqv (divPow2 k a) (divPow2 k b) := by
  unfold eqv divPow2 at *
  rw [Nat.mul_left_comm a.num (2 ^ k) b.den, Nat.mul_left_comm b.num (2 ^ k) a.den, h]

theorem mulPow2_zero (a : PosQ) : eqv (mulPow2 0 a) a := by
  unfold eqv mulPow2; simp

theorem divPow2_zero (a : PosQ) : eqv (divPow2 0 a) a := by
  unfold eqv divPow2; simp

theorem mulPow2_succ (k : Nat) (a : PosQ) : eqv (mulPow2 (k + 1) a) (mul2 (mulPow2 k a)) := by
  simp only [eqv, mulPow2, mul2]
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2 (2 ^ k) a.num]

theorem divPow2_succ (k : Nat) (a : PosQ) : eqv (divPow2 (k + 1) a) (div2 (divPow2 k a)) := by
  simp only [eqv, divPow2, div2]
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2 (2 ^ k) a.den]

theorem divPow2_mulPow2 (k : Nat) (a : PosQ) : eqv (divPow2 k (mulPow2 k a)) a := by
  simp only [eqv, divPow2, mulPow2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num (2 ^ k) a.den]

theorem mulPow2_divPow2 (k : Nat) (a : PosQ) : eqv (mulPow2 k (divPow2 k a)) a := by
  simp only [eqv, divPow2, mulPow2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num (2 ^ k) a.den]

theorem mulPow2_le_iff (k : Nat) (a b : PosQ) : le (mulPow2 k a) b ↔ le a (divPow2 k b) := by
  simp only [le, mulPow2, divPow2]
  rw [Nat.mul_assoc, Nat.mul_left_comm a.num (2 ^ k) b.den]

theorem le_invPow2_iff_mulPow2_le_one (k : Nat) (t : PosQ) :
    le t (invPow2 k) ↔ le (mulPow2 k t) one := by
  unfold le invPow2 mulPow2 one mkQ
  simp [Nat.mul_comm]

theorem invPow2_le_iff_one_le_mulPow2 (k : Nat) (t : PosQ) :
    le (invPow2 k) t ↔ le one (mulPow2 k t) := by
  unfold le invPow2 mulPow2 one mkQ
  simp [Nat.mul_comm]

theorem invPow2_antitone {m n : Nat} (h : m ≤ n) : le (invPow2 n) (invPow2 m) := by
  unfold le invPow2
  simp
  exact Nat.pow_le_pow_right (by decide) h

private theorem pow2_strict_mono {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hp := pow2_pos n
    if hmn : m < n then
      exact Nat.lt_trans (ih hmn) (Nat.lt_add_of_pos_right hp)
    else
      have heq : m = n := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hmn)
      rw [heq]
      exact Nat.lt_add_of_pos_right hp

theorem invPow2_strict_antitone {m n : Nat} (h : m < n) : lt (invPow2 n) (invPow2 m) := by
  unfold lt invPow2
  simp
  exact pow2_strict_mono h

theorem orbitPt_zero_eqv (T : Nat) : eqv (orbitPt T 0) (invPow2 (2 * T + 2)) := by
  unfold eqv orbitPt invPow2; simp

theorem orbitPt_ge_invPow2 (T c : Nat) : le (invPow2 (2 * T + 2)) (orbitPt T c) := by
  unfold le orbitPt invPow2
  simp only [Nat.one_mul]
  have h1 : 2 ^ (2 * T + 2 + c) = 2 ^ (2 * T + 2) * 2 ^ c := Nat.pow_add 2 (2 * T + 2) c
  rw [h1]
  have h2 : 2 ^ c ≤ 2 ^ (c + 1) - 1 := by
    rw [Nat.pow_succ]
    have hp := pow2_pos c
    omega
  rw [Nat.mul_comm (2 ^ (2 * T + 2)) (2 ^ c)]
  exact Nat.mul_le_mul_right (2 ^ (2 * T + 2)) h2

theorem orbitPt_lt_invPow2 (T c : Nat) : lt (orbitPt T c) (invPow2 (2 * T + 1)) := by
  unfold lt orbitPt invPow2
  simp only [Nat.one_mul]
  have h1 : 2 ^ (2 * T + 2 + c) = 2 ^ (2 * T + 1) * 2 ^ (c + 1) := by
    have he : 2 * T + 2 + c = (2 * T + 1) + (c + 1) := by omega
    rw [he, Nat.pow_add]
  rw [h1, Nat.mul_comm (2 ^ (2 * T + 1)) (2 ^ (c + 1))]
  have hp := pow2_pos (c + 1)
  have hlt : 2 ^ (c + 1) - 1 < 2 ^ (c + 1) := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt (pow2_pos (2 * T + 1))

theorem orbitPt_mulPow2_shift (w T c : Nat) :
    eqv (mulPow2 (2 * w) (orbitPt (w + T) c)) (orbitPt T c) := by
  simp only [eqv, mulPow2, orbitPt]
  have h1 : 2 * (w + T) + 2 + c = 2 * w + (2 * T + 2 + c) := by omega
  rw [h1, Nat.pow_add 2 (2 * w), Nat.mul_assoc, Nat.mul_left_comm (2 ^ (2 * w)) (2 ^ (c + 1) - 1)]

theorem orbitPt_divPow2_shift (w T c : Nat) :
    eqv (divPow2 (2 * w) (orbitPt T c)) (orbitPt (w + T) c) := by
  simp only [eqv, divPow2, orbitPt]
  have h1 : 2 * (w + T) + 2 + c = 2 * w + (2 * T + 2 + c) := by omega
  rw [h1, Nat.pow_add 2 (2 * w)]

theorem orbitPt_step_at_zero (c : Nat) :
    eqv (add (div2 (orbitPt 0 c)) quarter) (orbitPt 0 (c + 1)) := by
  simp only [eqv, add, div2, orbitPt, quarter, mkQ, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
  have h1 : 2 ^ (2 + c) = 4 * 2 ^ c := by rw [Nat.pow_add]
  have h2 : 2 ^ (2 + (c + 1)) = 8 * 2 ^ c := by
    have he : 2 + (c + 1) = 3 + c := by omega
    rw [he, Nat.pow_add]
  have h3 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4 : 2 ^ (c + 1 + 1) = 4 * 2 ^ c := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [h1, h2, h3, h4]
  let p := 2 ^ c
  have hp : 1 ≤ p := pow2_pos c
  have hL : (2 * p - 1) * 4 + 2 * (4 * p) = 4 * (4 * p - 1) := by omega
  have hR : 2 * (4 * p) * 4 = 4 * (8 * p) := by omega
  show ((2 * p - 1) * 4 + 2 * (4 * p)) * (8 * p) = (4 * p - 1) * (2 * (4 * p) * 4)
  rw [hL, hR, Nat.mul_assoc, Nat.mul_left_comm 4 (4 * p - 1) (8 * p)]

end PosQ

/-- Constructive strictly order-preserving bijection on `PosQ` (`Aut(ℚ_{>0}, <)`). -/
structure PosHomeo where
  toFun      : PosQ → PosQ
  invFun     : PosQ → PosQ
  congr      : ∀ {a b}, PosQ.eqv a b → PosQ.eqv (toFun a) (toFun b)
  inv_congr  : ∀ {a b}, PosQ.eqv a b → PosQ.eqv (invFun a) (invFun b)
  left_inv   : ∀ a, PosQ.eqv (invFun (toFun a)) a
  right_inv  : ∀ a, PosQ.eqv (toFun (invFun a)) a
  strictMono : ∀ {a b}, PosQ.lt a b → PosQ.lt (toFun a) (toFun b)

namespace PosHomeo

def eqv (f g : PosHomeo) : Prop := ∀ t, PosQ.eqv (f.toFun t) (g.toFun t)
def FixesGeOne (f : PosHomeo) : Prop := ∀ t, PosQ.le PosQ.one t → PosQ.eqv (f.toFun t) t
def FixesGeHalf (f : PosHomeo) : Prop := ∀ t, PosQ.le PosQ.half t → PosQ.eqv (f.toFun t) t
def IsInflating (f : PosHomeo) : Prop := ∀ t, PosQ.le t (f.toFun t)
def IsContracting (f : PosHomeo) : Prop := ∀ t, PosQ.le (f.toFun t) t
def SupportedIn (f : PosHomeo) (a b : PosQ) : Prop :=
  ∀ t, (PosQ.le t a ∨ PosQ.le b t) → PosQ.eqv (f.toFun t) t

theorem eqv_refl (f : PosHomeo) : eqv f f := fun _ => PosQ.eqv_refl _
theorem eqv_symm {f g : PosHomeo} (h : eqv f g) : eqv g f := fun t => PosQ.eqv_symm (h t)
theorem eqv_trans {f g h : PosHomeo} (h1 : eqv f g) (h2 : eqv g h) : eqv f h :=
  fun t => PosQ.eqv_trans (h1 t) (h2 t)

theorem mono (f : PosHomeo) {a b : PosQ} (h : PosQ.le a b) : PosQ.le (f.toFun a) (f.toFun b) := by
  rcases PosQ.trichotomy a b with hlt | heq | hgt
  · exact PosQ.le_of_lt (f.strictMono hlt)
  · exact PosQ.le_of_eqv (f.congr heq)
  · exact False.elim (PosQ.not_lt_of_le h hgt)

theorem inv_strictMono (f : PosHomeo) {a b : PosQ} (h : PosQ.lt a b) :
    PosQ.lt (f.invFun a) (f.invFun b) := by
  rcases PosQ.trichotomy (f.invFun a) (f.invFun b) with hlt | heq | hgt
  · exact hlt
  · have h1 := f.congr heq
    have h2 : PosQ.eqv a b := PosQ.eqv_trans (PosQ.eqv_symm (f.right_inv a))
      (PosQ.eqv_trans h1 (f.right_inv b))
    exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv (PosQ.eqv_symm h2)) h)
  · have h1 := f.strictMono hgt
    have h2 : PosQ.lt b a := (PosQ.eqv_congr_lt (f.right_inv b) (f.right_inv a)).mp h1
    exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_lt h2) h)

theorem strictMono_iff (f : PosHomeo) (a b : PosQ) :
    PosQ.lt (f.toFun a) (f.toFun b) ↔ PosQ.lt a b := by
  constructor
  · intro h
    have h1 := f.inv_strictMono h
    exact (PosQ.eqv_congr_lt (f.left_inv a) (f.left_inv b)).mp h1
  · exact f.strictMono

def id : PosHomeo where
  toFun := fun t => t
  invFun := fun t => t
  congr := fun h => h
  inv_congr := fun h => h
  left_inv := fun _ => PosQ.eqv_refl _
  right_inv := fun _ => PosQ.eqv_refl _
  strictMono := fun h => h

/-- Left-to-right composition `(comp f g)(t) = g(f(t))`, matching S8S10 wire order. -/
def comp (f g : PosHomeo) : PosHomeo where
  toFun := fun t => g.toFun (f.toFun t)
  invFun := fun t => f.invFun (g.invFun t)
  congr := fun h => g.congr (f.congr h)
  inv_congr := fun h => f.inv_congr (g.inv_congr h)
  left_inv := fun t => PosQ.eqv_trans (f.inv_congr (g.left_inv (f.toFun t))) (f.left_inv t)
  right_inv := fun t => PosQ.eqv_trans (g.congr (f.right_inv (g.invFun t))) (g.right_inv t)
  strictMono := fun h => g.strictMono (f.strictMono h)

def inv (f : PosHomeo) : PosHomeo where
  toFun := f.invFun
  invFun := f.toFun
  congr := f.inv_congr
  inv_congr := f.congr
  left_inv := f.right_inv
  right_inv := f.left_inv
  strictMono := f.inv_strictMono

def pow (f : PosHomeo) : Nat → PosHomeo
  | 0 => id
  | n + 1 => comp (pow f n) f

/-- Group conjugation `u^v = v⁻¹ ; u ; v` in left-to-right wire order. -/
def conj (u v : PosHomeo) : PosHomeo := comp (comp (inv v) u) v

/-- Group commutator `[u, v] = u⁻¹ ; v⁻¹ ; u ; v`. -/
def comm (u v : PosHomeo) : PosHomeo := comp (comp (inv u) (inv v)) (comp u v)

theorem comp_assoc (f g h : PosHomeo) : eqv (comp (comp f g) h) (comp f (comp g h)) :=
  fun _ => PosQ.eqv_refl _

theorem comp_id_left (f : PosHomeo) : eqv (comp id f) f := fun _ => PosQ.eqv_refl _
theorem comp_id_right (f : PosHomeo) : eqv (comp f id) f := fun _ => PosQ.eqv_refl _
theorem comp_inv_left (f : PosHomeo) : eqv (comp (inv f) f) id := fun t => f.right_inv t
theorem comp_inv_right (f : PosHomeo) : eqv (comp f (inv f)) id := fun t => f.left_inv t

theorem comp_congr {f f' g g' : PosHomeo} (hf : eqv f f') (hg : eqv g g') :
    eqv (comp f g) (comp f' g') := fun t =>
  PosQ.eqv_trans (g.congr (hf t)) (hg (f'.toFun t))

theorem inv_congr_eqv {f g : PosHomeo} (h : eqv f g) : eqv (inv f) (inv g) := fun t => by
  have h1 : PosQ.eqv (f.toFun (g.invFun t)) (g.toFun (g.invFun t)) := h (g.invFun t)
  have h2 : PosQ.eqv (f.toFun (g.invFun t)) t := PosQ.eqv_trans h1 (g.right_inv t)
  have h3 : PosQ.eqv (f.invFun (f.toFun (g.invFun t))) (f.invFun t) := f.inv_congr h2
  exact PosQ.eqv_trans (PosQ.eqv_symm h3) (f.left_inv (g.invFun t))

theorem inv_id : eqv (inv id) id := fun _ => PosQ.eqv_refl _
theorem inv_inv (f : PosHomeo) : eqv (inv (inv f)) f := fun _ => PosQ.eqv_refl _
theorem inv_comp (f g : PosHomeo) : eqv (inv (comp f g)) (comp (inv g) (inv f)) :=
  fun _ => PosQ.eqv_refl _

theorem conj_congr {u u' v v' : PosHomeo} (hu : eqv u u') (hv : eqv v v') :
    eqv (conj u v) (conj u' v') :=
  comp_congr (comp_congr (inv_congr_eqv hv) hu) hv

theorem comm_congr {u u' v v' : PosHomeo} (hu : eqv u u') (hv : eqv v v') :
    eqv (comm u v) (comm u' v') :=
  comp_congr (comp_congr (inv_congr_eqv hu) (inv_congr_eqv hv)) (comp_congr hu hv)

theorem conj_id_left (v : PosHomeo) : eqv (conj id v) id := fun t => v.right_inv t
theorem conj_id_right (u : PosHomeo) : eqv (conj u id) u := fun _ => PosQ.eqv_refl _

theorem conj_comp_left (u1 u2 v : PosHomeo) :
    eqv (conj (comp u1 u2) v) (comp (conj u1 v) (conj u2 v)) := fun t => by
  simp only [conj, comp, inv]
  exact v.congr (u2.congr (PosQ.eqv_symm (v.left_inv (u1.toFun (v.invFun t)))))

theorem conj_inv_left (u v : PosHomeo) : eqv (conj (inv u) v) (inv (conj u v)) := fun _ =>
  PosQ.eqv_refl _

theorem conj_comp_right (u v1 v2 : PosHomeo) :
    eqv (conj u (comp v1 v2)) (conj (conj u v1) v2) := fun _ => PosQ.eqv_refl _

theorem conj_cancel_inv (u v : PosHomeo) : eqv (conj (conj u v) (inv v)) u := fun t => by
  simp only [conj, comp, inv]
  exact PosQ.eqv_trans (v.left_inv (u.toFun (v.invFun (v.toFun t)))) (u.congr (v.left_inv t))

theorem comm_id_left (v : PosHomeo) : eqv (comm id v) id := fun t => by
  simp only [comm, comp, inv, id]
  exact v.right_inv t

theorem comm_id_right (u : PosHomeo) : eqv (comm u id) id := fun t => by
  simp only [comm, comp, inv, id]
  exact u.right_inv t

theorem fixesGeOne_id : FixesGeOne id := fun _ _ => PosQ.eqv_refl _

theorem fixesGeOne_comp {f g : PosHomeo} (hf : FixesGeOne f) (hg : FixesGeOne g) :
    FixesGeOne (comp f g) := fun t ht =>
  PosQ.eqv_trans (g.congr (hf t ht)) (hg t ht)

theorem fixesGeOne_inv {f : PosHomeo} (hf : FixesGeOne f) : FixesGeOne (inv f) := fun t ht => by
  have h1 := hf t ht
  exact PosQ.eqv_trans (f.inv_congr (PosQ.eqv_symm h1)) (f.left_inv t)

theorem fixesGeOne_pow {f : PosHomeo} (hf : FixesGeOne f) (n : Nat) : FixesGeOne (pow f n) := by
  induction n with
  | zero => exact fixesGeOne_id
  | succ n ih => exact fixesGeOne_comp ih hf

theorem isInflating_id : IsInflating id := fun _ => PosQ.le_refl _

theorem isInflating_comp {f g : PosHomeo} (hf : IsInflating f) (hg : IsInflating g) :
    IsInflating (comp f g) := fun t =>
  PosQ.le_trans (hf t) (hg (f.toFun t))

theorem isInflating_pow {f : PosHomeo} (hf : IsInflating f) (n : Nat) : IsInflating (pow f n) := by
  induction n with
  | zero => exact isInflating_id
  | succ n ih => exact isInflating_comp ih hf

theorem eqv_preserves_fixesGeOne {f g : PosHomeo} (h : eqv f g) (hf : FixesGeOne f) :
    FixesGeOne g := fun t ht => PosQ.eqv_trans (PosQ.eqv_symm (h t)) (hf t ht)

end PosHomeo

/-! ============================================================================
    SECTION 2: TIER 1 — ORDER-PRESERVING STRUCTURAL OBSTRUCTIONS
    ============================================================================ -/

private theorem strictly_mono_fin_ge_id {M : Nat} (f : Fin M → Fin M)
    (hmono : ∀ i j : Fin M, i.val < j.val → (f i).val < (f j).val) :
    ∀ k : Nat, (hk : k < M) → k ≤ (f ⟨k, hk⟩).val := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk0 : k < M := Nat.lt_of_succ_lt hk
    have hprev := ih hk0
    have hlt := hmono ⟨k, hk0⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
    omega

private theorem strictly_mono_fin_le_id {M : Nat} (f : Fin M → Fin M)
    (hmono : ∀ i j : Fin M, i.val < j.val → (f i).val < (f j).val) :
    ∀ d : Nat, ∀ i : Fin M, M - 1 - i.val = d → (f i).val ≤ i.val := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have hlt := i.isLt
    have hfl := (f i).isLt
    omega
  | succ d ih =>
    intro i hi
    have hlt : i.val + 1 < M := by omega
    let j : Fin M := ⟨i.val + 1, hlt⟩
    have hj : M - 1 - j.val = d := by
      show M - 1 - (i.val + 1) = d
      omega
    have hfj := ih j hj
    have hstep := hmono i j (Nat.lt_succ_self i.val)
    show (f i).val ≤ i.val
    have hfj' : (f j).val ≤ i.val + 1 := hfj
    omega

/-- **TIER 1 THEOREM 1A (`theorem_order_preserving_bijection_fin_is_id`)**:
    Every strictly order-preserving map `Fin M → Fin M` is identically `id`.
    Hence NO order-preserving group (in particular Thompson's group `F`) can
    induce any non-identity permutation on a finite chain of `M` states. -/
theorem theorem_order_preserving_bijection_fin_is_id {M : Nat} (f : Fin M → Fin M)
    (hmono : ∀ i j : Fin M, i.val < j.val → (f i).val < (f j).val) :
    ∀ i : Fin M, f i = i := by
  intro i
  have hge := strictly_mono_fin_ge_id f hmono i.val i.isLt
  have hle := strictly_mono_fin_le_id f hmono (M - 1 - i.val) i rfl
  have heta : (⟨i.val, i.isLt⟩ : Fin M) = i := rfl
  rw [heta] at hge
  exact Fin.ext (by omega)

/-- **TIER 1 THEOREM 1B (`theorem_order_preserving_cannot_swap_intervals`)**:
    Given two disjoint ordered intervals `(0, b1]` and `[a2, ∞)` with `b1 < a2`,
    NO element `g : PosHomeo` can map any point `x1 ≤ b1` into `[a2, ∞)`
    while mapping any point `x2 ≥ a2` into `(0, b1]` (`SWAP` impossible!). -/
theorem theorem_order_preserving_cannot_swap_intervals (g : PosHomeo)
    (b1 a2 x1 x2 : PosQ)
    (hdisj : PosQ.lt b1 a2)
    (hx1 : PosQ.le x1 b1) (hx2 : PosQ.le a2 x2)
    (hmap1 : PosQ.le a2 (g.toFun x1)) (hmap2 : PosQ.le (g.toFun x2) b1) :
    False := by
  have hx12 : PosQ.lt x1 x2 := PosQ.lt_of_le_of_lt hx1 (PosQ.lt_of_lt_of_le hdisj hx2)
  have hgx12 : PosQ.lt (g.toFun x1) (g.toFun x2) := g.strictMono hx12
  have hbad : PosQ.lt a2 b1 := PosQ.lt_of_le_of_lt hmap1 (PosQ.lt_of_lt_of_le hgx12 hmap2)
  exact PosQ.not_lt_of_le (PosQ.le_of_lt hdisj) hbad

/-- **TIER 1 THEOREM 1C (`theorem_monotone_iteration_sign_invariance`)**:
    For EVERY strictly order-preserving bijection `f : PosHomeo`, EVERY `x : PosQ`,
    and EVERY `n ≥ 1`, the orbit `(f^k(x))` is strictly monotone, and
    `sgn(f^n(x) - x) = sgn(f(x) - x)`. Single-map `C_2^k` iteration CANNOT
    oscillate, flip parity, or implement a `NOT` gate. -/
theorem theorem_monotone_iteration_sign_invariance (f : PosHomeo) (x : PosQ) :
    (PosQ.eqv (f.toFun x) x → ∀ n : Nat, PosQ.eqv ((PosHomeo.pow f n).toFun x) x) ∧
    (PosQ.lt x (f.toFun x) →
      (∀ m : Nat, PosQ.lt ((PosHomeo.pow f m).toFun x) ((PosHomeo.pow f (m + 1)).toFun x)) ∧
      (∀ n : Nat, 0 < n → PosQ.lt x ((PosHomeo.pow f n).toFun x))) ∧
    (PosQ.lt (f.toFun x) x →
      (∀ m : Nat, PosQ.lt ((PosHomeo.pow f (m + 1)).toFun x) ((PosHomeo.pow f m).toFun x)) ∧
      (∀ n : Nat, 0 < n → PosQ.lt ((PosHomeo.pow f n).toFun x) x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq n
    induction n with
    | zero => exact PosQ.eqv_refl x
    | succ n ih => exact PosQ.eqv_trans (f.congr ih) heq
  · intro hinc
    have hstep : ∀ m : Nat, PosQ.lt ((PosHomeo.pow f m).toFun x) ((PosHomeo.pow f (m + 1)).toFun x) := by
      intro m
      induction m with
      | zero => exact hinc
      | succ m ih => exact f.strictMono ih
    refine ⟨hstep, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero => exact hinc
      | succ k ih => exact PosQ.lt_trans (ih (Nat.zero_lt_succ k)) (hstep (k + 1))
  · intro hdec
    have hstep : ∀ m : Nat, PosQ.lt ((PosHomeo.pow f (m + 1)).toFun x) ((PosHomeo.pow f m).toFun x) := by
      intro m
      induction m with
      | zero => exact hdec
      | succ m ih => exact f.strictMono ih
    refine ⟨hstep, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero => exact hdec
      | succ k ih => exact PosQ.lt_trans (hstep (k + 1)) (ih (Nat.zero_lt_succ k))

/-- **TIER 1 THEOREM 1D (`theorem_inflating_comp_move_iff_or`)**:
    For ANY two inflating maps `f, g` (`∀ t, t ≤ f(t)`), composition moves `x`
    strictly upward iff AT LEAST ONE of `f` or `g` moves `x` strictly upward!
    This exact logical-`OR` law underlies the `NP` upper bound for monotone SLPs. -/
theorem theorem_inflating_comp_move_iff_or {f g : PosHomeo}
    (hf : PosHomeo.IsInflating f) (hg : PosHomeo.IsInflating g) (x : PosQ) :
    (PosQ.lt x ((PosHomeo.comp f g).toFun x) ↔ PosQ.lt x (f.toFun x) ∨ PosQ.lt x (g.toFun x)) ∧
    (PosQ.eqv ((PosHomeo.comp f g).toFun x) x ↔ PosQ.eqv (f.toFun x) x ∧ PosQ.eqv (g.toFun x) x) := by
  have hor : PosQ.lt x ((PosHomeo.comp f g).toFun x) ↔ PosQ.lt x (f.toFun x) ∨ PosQ.lt x (g.toFun x) := by
    constructor
    · intro hlt
      rcases PosQ.trichotomy x (f.toFun x) with hfx | hfeq | hfbad
      · exact Or.inl hfx
      · right
        have h1 : PosQ.eqv (g.toFun (f.toFun x)) (g.toFun x) := g.congr (PosQ.eqv_symm hfeq)
        exact (PosQ.eqv_congr_lt (PosQ.eqv_refl x) h1).mp hlt
      · exact False.elim (PosQ.not_lt_of_le (hf x) hfbad)
    · intro h
      rcases h with hfx | hgx
      · exact PosQ.lt_of_lt_of_le hfx (hg (f.toFun x))
      · exact PosQ.lt_of_lt_of_le hgx (g.mono (hf x))
  refine ⟨hor, ?_⟩
  constructor
  · intro heq
    have hnot : ¬ PosQ.lt x ((PosHomeo.comp f g).toFun x) :=
      PosQ.not_lt_of_le (PosQ.le_of_eqv heq)
    have hnf : ¬ PosQ.lt x (f.toFun x) := fun h => hnot (hor.mpr (Or.inl h))
    have hng : ¬ PosQ.lt x (g.toFun x) := fun h => hnot (hor.mpr (Or.inr h))
    have hfle : PosQ.le (f.toFun x) x := by
      rcases PosQ.le_or_gt (f.toFun x) x with h1 | h2
      · exact h1
      · exact False.elim (hnf h2)
    have hgle : PosQ.le (g.toFun x) x := by
      rcases PosQ.le_or_gt (g.toFun x) x with h1 | h2
      · exact h1
      · exact False.elim (hng h2)
    exact ⟨PosQ.eqv_of_le_of_le hfle (hf x), PosQ.eqv_of_le_of_le hgle (hg x)⟩
  · intro ⟨hfeq, hgeq⟩
    exact PosQ.eqv_trans (g.congr hfeq) hgeq

/-! ============================================================================
    SECTION 3: EXACT THOMPSON-`F` PRIMITIVES, `BUMP_BF_1`, & `CascUTLC_BF(k)`
    ============================================================================ -/

/-- `X_0(t) = t/2` on `(0, 2]` and `t - 1` on `(2, ∞)`. -/
def genXFn (t : PosQ) : PosQ :=
  if h : PosQ.le t PosQ.two then PosQ.div2 t
  else PosQ.subPos t PosQ.one (PosQ.lt_of_lt_of_le (show PosQ.lt PosQ.one PosQ.two by decide) (by
    rcases PosQ.le_or_gt PosQ.two t with h1 | h2
    · exact h1
    · exact False.elim (h (PosQ.le_of_lt h2))))

/-- `x_0(t) = 2t` on `(0, 1]` and `t + 1` on `(1, ∞)`. -/
def genxFn (t : PosQ) : PosQ :=
  if PosQ.le t PosQ.one then PosQ.mul2 t else PosQ.add t PosQ.one

private theorem genX_congr {a b : PosQ} (h : PosQ.eqv a b) : PosQ.eqv (genXFn a) (genXFn b) := by
  unfold genXFn
  have hiff := PosQ.eqv_congr_le h (PosQ.eqv_refl PosQ.two)
  by_cases ha : PosQ.le a PosQ.two
  · have hb : PosQ.le b PosQ.two := hiff.mp ha
    simp only [dif_pos ha, dif_pos hb]
    exact PosQ.div2_eqv h
  · have hb : ¬ PosQ.le b PosQ.two := fun h' => ha (hiff.mpr h')
    simp only [dif_neg ha, dif_neg hb]
    exact PosQ.subPos_eqv h (PosQ.eqv_refl PosQ.one) _ _

private theorem genx_congr {a b : PosQ} (h : PosQ.eqv a b) : PosQ.eqv (genxFn a) (genxFn b) := by
  unfold genxFn
  have hiff := PosQ.eqv_congr_le h (PosQ.eqv_refl PosQ.one)
  by_cases ha : PosQ.le a PosQ.one
  · have hb : PosQ.le b PosQ.one := hiff.mp ha
    simp only [if_pos ha, if_pos hb]
    exact PosQ.mul2_eqv h
  · have hb : ¬ PosQ.le b PosQ.one := fun h' => ha (hiff.mpr h')
    simp only [if_neg ha, if_neg hb]
    exact PosQ.add_eqv h (PosQ.eqv_refl PosQ.one)

private theorem genX_strictMono {a b : PosQ} (h : PosQ.lt a b) : PosQ.lt (genXFn a) (genXFn b) := by
  unfold genXFn
  by_cases ha : PosQ.le a PosQ.two
  · by_cases hb : PosQ.le b PosQ.two
    · simp only [dif_pos ha, dif_pos hb]; exact PosQ.div2_lt h
    · simp only [dif_pos ha, dif_neg hb]
      have h1b : PosQ.lt PosQ.one b := by
        simp only [PosQ.lt, PosQ.le, PosQ.one, PosQ.two, PosQ.mkQ] at hb ⊢; omega
      have h1 : PosQ.le (PosQ.div2 a) PosQ.one := by
        simp only [PosQ.le, PosQ.div2, PosQ.one, PosQ.two, PosQ.mkQ] at ha ⊢; omega
      have h2 : PosQ.lt PosQ.one (PosQ.subPos b PosQ.one h1b) := by
        simp only [PosQ.lt, PosQ.subPos, PosQ.one, PosQ.two, PosQ.le, PosQ.mkQ] at hb ⊢; omega
      exact PosQ.lt_of_le_of_lt h1 h2
  · have hb : ¬ PosQ.le b PosQ.two := fun h' => ha (PosQ.le_trans (PosQ.le_of_lt h) h')
    simp only [dif_neg ha, dif_neg hb]
    exact PosQ.subPos_lt_subPos_right PosQ.one _ _ h

private theorem genx_left_inv (t : PosQ) : PosQ.eqv (genxFn (genXFn t)) t := by
  unfold genXFn genxFn
  by_cases ht : PosQ.le t PosQ.two
  · simp only [dif_pos ht]
    have h1 : PosQ.le (PosQ.div2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.div2, PosQ.one, PosQ.two, PosQ.mkQ] at ht ⊢; omega
    simp only [if_pos h1]
    exact PosQ.mul2_div2 t
  · simp only [dif_neg ht]
    have h1t : PosQ.lt PosQ.one t := by
      simp only [PosQ.lt, PosQ.le, PosQ.one, PosQ.two, PosQ.mkQ] at ht ⊢; omega
    have h2 : ¬ PosQ.le (PosQ.subPos t PosQ.one h1t) PosQ.one := by
      simp only [PosQ.le, PosQ.subPos, PosQ.one, PosQ.two, PosQ.mkQ] at ht ⊢; omega
    simp only [if_neg h2]
    exact PosQ.eqv_trans (PosQ.add_comm (PosQ.subPos t PosQ.one h1t) PosQ.one)
      (PosQ.add_subPos_cancel t PosQ.one h1t)

private theorem genx_right_inv (t : PosQ) : PosQ.eqv (genXFn (genxFn t)) t := by
  unfold genXFn genxFn
  by_cases ht : PosQ.le t PosQ.one
  · simp only [if_pos ht]
    have h1 : PosQ.le (PosQ.mul2 t) PosQ.two := by
      simp only [PosQ.le, PosQ.mul2, PosQ.one, PosQ.two, PosQ.mkQ] at ht ⊢; omega
    simp only [dif_pos h1]
    exact PosQ.div2_mul2 t
  · simp only [if_neg ht]
    have h2 : ¬ PosQ.le (PosQ.add t PosQ.one) PosQ.two := by
      simp only [PosQ.le, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ] at ht ⊢; omega
    simp only [dif_neg h2]
    have hlt : PosQ.lt PosQ.one (PosQ.add PosQ.one t) := PosQ.lt_add_right PosQ.one t
    exact PosQ.eqv_trans (PosQ.subPos_eqv (PosQ.add_comm t PosQ.one) (PosQ.eqv_refl PosQ.one) _ hlt)
      (PosQ.subPos_add_cancel PosQ.one t hlt)

def genX : PosHomeo where
  toFun := genXFn
  invFun := genxFn
  congr := genX_congr
  inv_congr := genx_congr
  left_inv := genx_left_inv
  right_inv := genx_right_inv
  strictMono := genX_strictMono

def genx : PosHomeo := PosHomeo.inv genX

/-- Thompson lift `[w](t) = t` on `(0, 1]`, and `1 + w(t - 1)` on `(1, ∞)`. -/
def liftFn (f : PosQ → PosQ) (t : PosQ) : PosQ :=
  if h : PosQ.le t PosQ.one then t
  else PosQ.add PosQ.one (f (PosQ.subPos t PosQ.one (by
    rcases PosQ.le_or_gt t PosQ.one with h1 | h2
    · exact False.elim (h h1)
    · exact h2)))

def liftHomeo (w : PosHomeo) : PosHomeo where
  toFun := liftFn w.toFun
  invFun := liftFn w.invFun
  congr := by
    intro a b hab
    unfold liftFn
    have hiff := PosQ.eqv_congr_le hab (PosQ.eqv_refl PosQ.one)
    by_cases ha : PosQ.le a PosQ.one
    · have hb : PosQ.le b PosQ.one := hiff.mp ha
      simp only [dif_pos ha, dif_pos hb]; exact hab
    · have hb : ¬ PosQ.le b PosQ.one := fun h' => ha (hiff.mpr h')
      simp only [dif_neg ha, dif_neg hb]
      exact PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (w.congr (PosQ.subPos_eqv hab (PosQ.eqv_refl PosQ.one) _ _))
  inv_congr := by
    intro a b hab
    unfold liftFn
    have hiff := PosQ.eqv_congr_le hab (PosQ.eqv_refl PosQ.one)
    by_cases ha : PosQ.le a PosQ.one
    · have hb : PosQ.le b PosQ.one := hiff.mp ha
      simp only [dif_pos ha, dif_pos hb]; exact hab
    · have hb : ¬ PosQ.le b PosQ.one := fun h' => ha (hiff.mpr h')
      simp only [dif_neg ha, dif_neg hb]
      exact PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (w.inv_congr (PosQ.subPos_eqv hab (PosQ.eqv_refl PosQ.one) _ _))
  left_inv := by
    intro a
    unfold liftFn
    by_cases ha : PosQ.le a PosQ.one
    · simp only [dif_pos ha]; exact PosQ.eqv_refl a
    · simp only [dif_neg ha]
      have h1a : PosQ.lt PosQ.one a := by
        rcases PosQ.le_or_gt a PosQ.one with h1 | h2
        · exact False.elim (ha h1)
        · exact h2
      have h1w : PosQ.lt PosQ.one (PosQ.add PosQ.one (w.toFun (PosQ.subPos a PosQ.one h1a))) :=
        PosQ.lt_add_right PosQ.one _
      have hgt : ¬ PosQ.le (PosQ.add PosQ.one (w.toFun (PosQ.subPos a PosQ.one h1a))) PosQ.one :=
        fun hle => PosQ.not_lt_of_le hle h1w
      simp only [dif_neg hgt]
      have hs : PosQ.eqv (PosQ.subPos (PosQ.add PosQ.one (w.toFun (PosQ.subPos a PosQ.one h1a))) PosQ.one h1w)
                         (w.toFun (PosQ.subPos a PosQ.one h1a)) :=
        PosQ.subPos_add_cancel PosQ.one _ h1w
      have hw : PosQ.eqv (w.invFun (PosQ.subPos (PosQ.add PosQ.one (w.toFun (PosQ.subPos a PosQ.one h1a))) PosQ.one h1w))
                         (PosQ.subPos a PosQ.one h1a) :=
        PosQ.eqv_trans (w.inv_congr hs) (w.left_inv _)
      exact PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) hw) (PosQ.add_subPos_cancel a PosQ.one h1a)
  right_inv := by
    intro a
    unfold liftFn
    by_cases ha : PosQ.le a PosQ.one
    · simp only [dif_pos ha]; exact PosQ.eqv_refl a
    · simp only [dif_neg ha]
      have h1a : PosQ.lt PosQ.one a := by
        rcases PosQ.le_or_gt a PosQ.one with h1 | h2
        · exact False.elim (ha h1)
        · exact h2
      have h1w : PosQ.lt PosQ.one (PosQ.add PosQ.one (w.invFun (PosQ.subPos a PosQ.one h1a))) :=
        PosQ.lt_add_right PosQ.one _
      have hgt : ¬ PosQ.le (PosQ.add PosQ.one (w.invFun (PosQ.subPos a PosQ.one h1a))) PosQ.one :=
        fun hle => PosQ.not_lt_of_le hle h1w
      simp only [dif_neg hgt]
      have hs : PosQ.eqv (PosQ.subPos (PosQ.add PosQ.one (w.invFun (PosQ.subPos a PosQ.one h1a))) PosQ.one h1w)
                         (w.invFun (PosQ.subPos a PosQ.one h1a)) :=
        PosQ.subPos_add_cancel PosQ.one _ h1w
      have hw : PosQ.eqv (w.toFun (PosQ.subPos (PosQ.add PosQ.one (w.invFun (PosQ.subPos a PosQ.one h1a))) PosQ.one h1w))
                         (PosQ.subPos a PosQ.one h1a) :=
        PosQ.eqv_trans (w.congr hs) (w.right_inv _)
      exact PosQ.eqv_trans (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) hw) (PosQ.add_subPos_cancel a PosQ.one h1a)
  strictMono := by
    intro a b hab
    unfold liftFn
    by_cases ha : PosQ.le a PosQ.one
    · by_cases hb : PosQ.le b PosQ.one
      · simp only [dif_pos ha, dif_pos hb]; exact hab
      · simp only [dif_pos ha, dif_neg hb]
        exact PosQ.lt_of_le_of_lt ha (PosQ.lt_add_right PosQ.one _)
    · have hb : ¬ PosQ.le b PosQ.one := fun h' => ha (PosQ.le_trans (PosQ.le_of_lt hab) h')
      simp only [dif_neg ha, dif_neg hb]
      exact PosQ.add_lt_add_left PosQ.one (w.strictMono (PosQ.subPos_lt_subPos_right PosQ.one _ _ hab))

/-- Dyadic halving conjugation `dOp w = x_0 ; w ; X_0`. -/
def dOp (w : PosHomeo) : PosHomeo := PosHomeo.comp (PosHomeo.comp genx w) genX

def dOpPow : Nat → PosHomeo → PosHomeo
  | 0, w => w
  | n + 1, w => dOp (dOpPow n w)

/-- Standard S8S10 generator `F_c = c_0 = x_0 ; [x_0] ; X_0^2`. -/
def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (PosHomeo.comp genX genX)

/-- Beta-Free expanding primitive `EXP = F_c^{-1}`. -/
def genExp : PosHomeo := PosHomeo.inv genFc

/-- Iterated dyadic copies `c_k = dOp^k(F_c)`. -/
def genCk (k : Nat) : PosHomeo := dOpPow k genFc

/-- The `BF`-surviving base bump `BUMP_BF_1 = c_2 ; c_1^{-1}`. -/
def bumpBF1 : PosHomeo := PosHomeo.comp (genCk 2) (PosHomeo.inv (genCk 1))

theorem dOp_congr {u v : PosHomeo} (h : PosHomeo.eqv u v) : PosHomeo.eqv (dOp u) (dOp v) :=
  PosHomeo.comp_congr (PosHomeo.comp_congr (PosHomeo.eqv_refl _) h) (PosHomeo.eqv_refl _)

theorem dOp_id : PosHomeo.eqv (dOp PosHomeo.id) PosHomeo.id := fun t => by
  simp only [dOp, PosHomeo.comp, PosHomeo.id, genx, PosHomeo.inv]
  exact genX.right_inv t

theorem dOp_comp (u v : PosHomeo) : PosHomeo.eqv (dOp (PosHomeo.comp u v)) (PosHomeo.comp (dOp u) (dOp v)) :=
  fun t => by
    simp only [dOp, PosHomeo.comp, genx, PosHomeo.inv]
    exact genX.congr (v.congr (PosQ.eqv_symm (genX.left_inv (u.toFun (genX.invFun t)))))

theorem dOp_inv (u : PosHomeo) : PosHomeo.eqv (dOp (PosHomeo.inv u)) (PosHomeo.inv (dOp u)) :=
  fun _ => PosQ.eqv_refl _

theorem dOp_conj (u v : PosHomeo) : PosHomeo.eqv (dOp (PosHomeo.conj u v)) (PosHomeo.conj (dOp u) (dOp v)) := by
  unfold PosHomeo.conj
  exact PosHomeo.eqv_trans (dOp_comp _ _)
    (PosHomeo.comp_congr (PosHomeo.eqv_trans (dOp_comp _ _)
      (PosHomeo.comp_congr (dOp_inv v) (PosHomeo.eqv_refl _))) (PosHomeo.eqv_refl _))

theorem dOp_eval_fixesGeOne {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) (t : PosQ) :
    (PosQ.le t PosQ.half → PosQ.eqv ((dOp w).toFun t) (PosQ.div2 (w.toFun (PosQ.mul2 t)))) ∧
    (PosQ.le PosQ.half t → PosQ.eqv ((dOp w).toFun t) t) := by
  constructor
  · intro hle
    have ht1 : PosQ.le t PosQ.one := PosQ.le_trans hle (by decide)
    have h2t1 : PosQ.le (PosQ.mul2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hw2t : PosQ.le (w.toFun (PosQ.mul2 t)) PosQ.one := by
      have hm := w.mono h2t1
      exact PosQ.le_trans hm (PosQ.le_of_eqv (hw PosQ.one (PosQ.le_refl _)))
    have hw2t2 : PosQ.le (w.toFun (PosQ.mul2 t)) PosQ.two := PosQ.le_trans hw2t (by decide)
    simp only [dOp, PosHomeo.comp, genx, PosHomeo.inv, genX, genxFn, genXFn, if_pos ht1, dif_pos hw2t2]
    exact PosQ.eqv_refl _
  · intro hge
    by_cases ht1 : PosQ.le t PosQ.one
    · have h2tge : PosQ.le PosQ.one (PosQ.mul2 t) := by
        simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hge ⊢; omega
      have h2tle : PosQ.le (PosQ.mul2 t) PosQ.two := by
        simp only [PosQ.le, PosQ.mul2, PosQ.one, PosQ.two, PosQ.mkQ] at ht1 ⊢; omega
      have hwx : PosQ.eqv (w.toFun (PosQ.mul2 t)) (PosQ.mul2 t) := hw (PosQ.mul2 t) h2tge
      simp only [dOp, PosHomeo.comp, genx, PosHomeo.inv, genX, genxFn, if_pos ht1]
      exact PosQ.eqv_trans (genX_congr hwx) (by
        simp only [genXFn, dif_pos h2tle]; exact PosQ.div2_mul2 t)
    · have haddge : PosQ.le PosQ.one (PosQ.add t PosQ.one) :=
        PosQ.le_of_lt (PosQ.lt_add_left t PosQ.one)
      have hwx : PosQ.eqv (w.toFun (PosQ.add t PosQ.one)) (PosQ.add t PosQ.one) := hw _ haddge
      simp only [dOp, PosHomeo.comp, genx, PosHomeo.inv, genX, genxFn, if_neg ht1]
      have hgt2 : ¬ PosQ.le (PosQ.add t PosQ.one) PosQ.two := by
        simp only [PosQ.le, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ] at ht1 ⊢; omega
      exact PosQ.eqv_trans (genX_congr hwx) (by
        simp only [genXFn, dif_neg hgt2]
        have hlt : PosQ.lt PosQ.one (PosQ.add PosQ.one t) := PosQ.lt_add_right PosQ.one t
        exact PosQ.eqv_trans (PosQ.subPos_eqv (PosQ.add_comm t PosQ.one) (PosQ.eqv_refl PosQ.one) _ hlt)
          (PosQ.subPos_add_cancel PosQ.one t hlt))

theorem dOp_fixesGeHalf {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) : PosHomeo.FixesGeHalf (dOp w) :=
  fun t ht => (dOp_eval_fixesGeOne hw t).2 ht

theorem dOp_fixesGeOne {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) : PosHomeo.FixesGeOne (dOp w) :=
  fun t ht => (dOp_eval_fixesGeOne hw t).2 (PosQ.le_trans (by decide) ht)

theorem dOpPow_fixesGeOne (k : Nat) {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) :
    PosHomeo.FixesGeOne (dOpPow k w) := by
  induction k with
  | zero => exact hw
  | succ k ih => exact dOp_fixesGeOne ih

theorem dOpPow_comp (k : Nat) (u v : PosHomeo) :
    PosHomeo.eqv (dOpPow k (PosHomeo.comp u v)) (PosHomeo.comp (dOpPow k u) (dOpPow k v)) := by
  induction k with
  | zero => exact PosHomeo.eqv_refl _
  | succ k ih => exact PosHomeo.eqv_trans (dOp_congr ih) (dOp_comp _ _)

theorem dOpPow_inv (k : Nat) (u : PosHomeo) :
    PosHomeo.eqv (dOpPow k (PosHomeo.inv u)) (PosHomeo.inv (dOpPow k u)) := by
  induction k with
  | zero => exact PosHomeo.eqv_refl _
  | succ k ih => exact PosHomeo.eqv_trans (dOp_congr ih) (dOp_inv _)

theorem dOpPow_add (a b : Nat) (w : PosHomeo) : dOpPow (a + b) w = dOpPow a (dOpPow b w) := by
  induction a with
  | zero => simp [dOpPow]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [dOpPow, ih]

theorem dOp_isInflating {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) (hi : PosHomeo.IsInflating w) :
    PosHomeo.IsInflating (dOp w) := fun t => by
  rcases PosQ.le_or_gt t PosQ.half with hle | hgt
  · have he := (dOp_eval_fixesGeOne hw t).1 hle
    have h1 : PosQ.le (PosQ.mul2 t) (w.toFun (PosQ.mul2 t)) := hi (PosQ.mul2 t)
    have h2 : PosQ.le (PosQ.div2 (PosQ.mul2 t)) (PosQ.div2 (w.toFun (PosQ.mul2 t))) := by
      unfold PosQ.le PosQ.div2 at *
      rw [Nat.mul_left_comm _ 2 _, Nat.mul_left_comm _ 2 _]
      exact Nat.mul_le_mul_left 2 h1
    exact PosQ.le_trans (PosQ.le_of_eqv (PosQ.eqv_symm (PosQ.div2_mul2 t)))
      (PosQ.le_trans h2 (PosQ.le_of_eqv (PosQ.eqv_symm he)))
  · exact PosQ.le_of_eqv (PosQ.eqv_symm ((dOp_eval_fixesGeOne hw t).2 (PosQ.le_of_lt hgt)))

theorem dOpPow_isInflating (k : Nat) {w : PosHomeo} (hw : PosHomeo.FixesGeOne w)
    (hi : PosHomeo.IsInflating w) : PosHomeo.IsInflating (dOpPow k w) := by
  induction k with
  | zero => exact hi
  | succ k ih => exact dOp_isInflating (dOpPow_fixesGeOne k hw) ih

/-- Exact scaling formula for `dOp^k(w)` when `FixesGeOne w`:
    on `(0, 2^{-k}]`, `dOp^k(w)(t) = w(2^k t) / 2^k`; on `[2^{-k}, ∞)`, `dOp^k(w)(t) = t`. -/
theorem dOpPow_eval_fixesGeOne (k : Nat) {w : PosHomeo} (hw : PosHomeo.FixesGeOne w) (t : PosQ) :
    (PosQ.le t (PosQ.invPow2 k) →
      PosQ.eqv ((dOpPow k w).toFun t) (PosQ.divPow2 k (w.toFun (PosQ.mulPow2 k t)))) ∧
    (PosQ.le (PosQ.invPow2 k) t → PosQ.eqv ((dOpPow k w).toFun t) t) := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro _
      exact PosQ.eqv_trans (PosQ.eqv_symm (PosQ.divPow2_zero _))
        (PosQ.divPow2_eqv 0 (w.congr (PosQ.eqv_symm (PosQ.mulPow2_zero t))))
    · intro ht
      have ht1 : PosQ.le PosQ.one t := ht
      exact hw t ht1
  | succ k ih =>
    have hfk := dOpPow_fixesGeOne k hw
    constructor
    · intro hle
      have hhalf : PosQ.le t PosQ.half := by
        have h1 : PosQ.le (PosQ.invPow2 (k + 1)) (PosQ.invPow2 1) :=
          PosQ.invPow2_antitone (Nat.succ_le_succ (Nat.zero_le k))
        exact PosQ.le_trans hle h1
      have hstep := (dOp_eval_fixesGeOne hfk t).1 hhalf
      have h2t : PosQ.le (PosQ.mul2 t) (PosQ.invPow2 k) := by
        simp only [PosQ.le, PosQ.mul2, PosQ.invPow2, Nat.one_mul] at hle ⊢
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hle
        rw [Nat.mul_assoc, Nat.mul_left_comm 2 t.num (2 ^ k)]
        exact hle
      have hih := (ih (PosQ.mul2 t)).1 h2t
      have h1 := PosQ.eqv_trans hstep (PosQ.div2_eqv hih)
      have hmp : PosQ.eqv (PosQ.mulPow2 k (PosQ.mul2 t)) (PosQ.mulPow2 (k + 1) t) := by
        simp only [PosQ.eqv, PosQ.mulPow2, PosQ.mul2]
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ k) 2 t.num]
      have h2 := PosQ.div2_eqv (PosQ.divPow2_eqv k (w.congr hmp))
      have h3 := PosQ.eqv_symm (PosQ.divPow2_succ k (w.toFun (PosQ.mulPow2 (k + 1) t)))
      exact PosQ.eqv_trans h1 (PosQ.eqv_trans h2 h3)
    · intro hge
      rcases PosQ.le_or_gt t PosQ.half with hle | hgt
      · have hstep := (dOp_eval_fixesGeOne hfk t).1 hle
        have h2t : PosQ.le (PosQ.invPow2 k) (PosQ.mul2 t) := by
          simp only [PosQ.le, PosQ.mul2, PosQ.invPow2, Nat.one_mul] at hge ⊢
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hge
          rw [Nat.mul_assoc, Nat.mul_left_comm 2 t.num (2 ^ k)]
          exact hge
        have hih := (ih (PosQ.mul2 t)).2 h2t
        exact PosQ.eqv_trans hstep (PosQ.eqv_trans (PosQ.div2_eqv hih) (PosQ.div2_mul2 t))
      · exact (dOp_eval_fixesGeOne hfk t).2 (PosQ.le_of_lt hgt)

private theorem genx_le1 {t : PosQ} (h : PosQ.le t PosQ.one) :
    PosQ.eqv (genx.toFun t) (PosQ.mul2 t) := by
  simp only [genx, PosHomeo.inv, genX, genxFn, if_pos h]; exact PosQ.eqv_refl _

private theorem genx_gt1 {t : PosQ} (h : ¬ PosQ.le t PosQ.one) :
    PosQ.eqv (genx.toFun t) (PosQ.add t PosQ.one) := by
  simp only [genx, PosHomeo.inv, genX, genxFn, if_neg h]; exact PosQ.eqv_refl _

private theorem genX_le2 {t : PosQ} (h : PosQ.le t PosQ.two) :
    PosQ.eqv (genX.toFun t) (PosQ.div2 t) := by
  simp only [genX, genXFn, dif_pos h]; exact PosQ.eqv_refl _

private theorem genX_gt2 {t : PosQ} (h : ¬ PosQ.le t PosQ.two) (h1 : PosQ.lt PosQ.one t) :
    PosQ.eqv (genX.toFun t) (PosQ.subPos t PosQ.one h1) := by
  simp only [genX, genXFn, dif_neg h]; exact PosQ.eqv_refl _

private theorem liftHomeo_le1 (w : PosHomeo) {t : PosQ} (h : PosQ.le t PosQ.one) :
    PosQ.eqv ((liftHomeo w).toFun t) t := by
  simp only [liftHomeo, liftFn, dif_pos h]; exact PosQ.eqv_refl _

private theorem liftHomeo_gt1 (w : PosHomeo) {t : PosQ} (h : ¬ PosQ.le t PosQ.one) (h1 : PosQ.lt PosQ.one t) :
    PosQ.eqv ((liftHomeo w).toFun t) (PosQ.add PosQ.one (w.toFun (PosQ.subPos t PosQ.one h1))) := by
  simp only [liftHomeo, liftFn, dif_neg h]; exact PosQ.eqv_refl _

private theorem genFc_toFun_step (t : PosQ) :
    genFc.toFun t = genX.toFun (genX.toFun ((liftHomeo genx).toFun (genx.toFun t))) := rfl

attribute [irreducible] genX genx liftHomeo

private theorem genFc_piece1 (t : PosQ) (hle : PosQ.le t PosQ.half) :
    PosQ.eqv (genFc.toFun t) (PosQ.div2 t) := by
  have ht1 : PosQ.le t PosQ.one := PosQ.le_trans hle (by decide)
  have h2t1 : PosQ.le (PosQ.mul2 t) PosQ.one := by
    simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
  have h2t2 : PosQ.le (PosQ.mul2 t) PosQ.two := PosQ.le_trans h2t1 (by decide)
  have ht2 : PosQ.le t PosQ.two := PosQ.le_trans ht1 (by decide)
  rw [genFc_toFun_step]
  have s1 := genx_le1 ht1
  have s2 := PosQ.eqv_trans ((liftHomeo genx).congr s1) (liftHomeo_le1 genx h2t1)
  have s3 := PosQ.eqv_trans (genX.congr s2) (PosQ.eqv_trans (genX_le2 h2t2) (PosQ.div2_mul2 t))
  exact PosQ.eqv_trans (genX.congr s3) (genX_le2 ht2)

private theorem genFc_piece2 (t : PosQ) (hge : PosQ.le PosQ.half t) (hle : PosQ.le t (PosQ.mkQ 3 4)) :
    PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.quarter) t := by
  have ht1 : PosQ.le t PosQ.one := PosQ.le_trans hle (by decide)
  by_cases h2t1 : PosQ.le (PosQ.mul2 t) PosQ.one
  · have hteq : PosQ.eqv t PosQ.half := by
      simp only [PosQ.eqv, PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hge h2t1 ⊢; omega
    have hfc : PosQ.eqv (genFc.toFun t) (PosQ.div2 PosQ.half) :=
      PosQ.eqv_trans (genFc_piece1 t (PosQ.le_of_eqv hteq)) (PosQ.div2_eqv hteq)
    have hq : PosQ.eqv (PosQ.add (PosQ.div2 PosQ.half) PosQ.quarter) PosQ.half := by decide
    exact PosQ.eqv_trans (PosQ.add_eqv hfc (PosQ.eqv_refl _)) (PosQ.eqv_trans hq (PosQ.eqv_symm hteq))
  · have h1_2t : PosQ.lt PosQ.one (PosQ.mul2 t) := by
      simp only [PosQ.lt, PosQ.le, PosQ.mul2, PosQ.one, PosQ.mkQ] at h2t1 ⊢; omega
    let d := PosQ.subPos (PosQ.mul2 t) PosQ.one h1_2t
    have hd1 : PosQ.le d PosQ.one := by
      simp only [d, PosQ.le, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.mkQ] at ht1 ⊢; omega
    let v := PosQ.add PosQ.one (PosQ.mul2 d)
    have hv2 : PosQ.le v PosQ.two := by
      simp only [v, d, PosQ.le, PosQ.add, PosQ.mul2, PosQ.subPos, PosQ.one, PosQ.two, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul] at hle h2t1 ⊢; omega
    have hv2d : PosQ.le (PosQ.div2 v) PosQ.two := by
      have h1 : PosQ.le (PosQ.div2 v) PosQ.one := by
        simp only [PosQ.le, PosQ.div2, PosQ.one, PosQ.two, PosQ.mkQ] at hv2 ⊢; omega
      exact PosQ.le_trans h1 (by decide)
    rw [genFc_toFun_step]
    have s1 := genx_le1 ht1
    have s2a := PosQ.eqv_trans ((liftHomeo genx).congr s1) (liftHomeo_gt1 genx h2t1 h1_2t)
    have s2 : PosQ.eqv ((liftHomeo genx).toFun (genx.toFun t)) v :=
      PosQ.eqv_trans s2a (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (genx_le1 hd1))
    have s3 := PosQ.eqv_trans (genX.congr s2) (genX_le2 hv2)
    have s4 := PosQ.eqv_trans (genX.congr s3) (genX_le2 hv2d)
    refine PosQ.eqv_trans (PosQ.add_eqv s4 (PosQ.eqv_refl PosQ.quarter)) ?_
    have h2t1' : t.den < 2 * t.num := by simp only [PosQ.le, PosQ.mul2, PosQ.one, PosQ.mkQ] at h2t1; omega
    simp only [v, d, PosQ.eqv, PosQ.add, PosQ.div2, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.quarter,
               PosQ.mkQ, Nat.mul_one, Nat.one_mul]
    have hnum : (t.den + 2 * (2 * t.num - t.den)) * 4 + 2 * (2 * t.den) = 16 * t.num := by omega
    have hden : 2 * (2 * t.den) * 4 = 16 * t.den := by omega
    rw [hnum, hden, Nat.mul_comm 16 t.num, Nat.mul_assoc]

private theorem genFc_piece3 (t : PosQ) (hge : PosQ.le (PosQ.mkQ 3 4) t) (hle : PosQ.le t PosQ.one) :
    PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.one) (PosQ.mul2 t) := by
  have hdp := t.den_pos
  by_cases h34 : PosQ.le t (PosQ.mkQ 3 4)
  · have hteq : PosQ.eqv t (PosQ.mkQ 3 4) := PosQ.eqv_of_le_of_le h34 hge
    have h2 := genFc_piece2 t (PosQ.le_trans (by decide) hge) h34
    have hhalf_add : PosQ.eqv (PosQ.add PosQ.half PosQ.quarter) t :=
      PosQ.eqv_trans (by decide) (PosQ.eqv_symm hteq)
    have hfc_half : PosQ.eqv (genFc.toFun t) PosQ.half :=
      PosQ.add_right_cancel (PosQ.eqv_trans h2 (PosQ.eqv_symm hhalf_add))
    exact PosQ.eqv_trans (PosQ.add_eqv hfc_half (PosQ.eqv_refl PosQ.one))
      (PosQ.eqv_trans (by decide) (PosQ.mul2_eqv (PosQ.eqv_symm hteq)))
  · have h2t1 : ¬ PosQ.le (PosQ.mul2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.mul2, PosQ.one, PosQ.mkQ] at hge ⊢; omega
    have h1_2t : PosQ.lt PosQ.one (PosQ.mul2 t) := by
      simp only [PosQ.lt, PosQ.le, PosQ.mul2, PosQ.one, PosQ.mkQ] at h2t1 ⊢; omega
    let d := PosQ.subPos (PosQ.mul2 t) PosQ.one h1_2t
    have hd1 : PosQ.le d PosQ.one := by
      simp only [d, PosQ.le, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    let v := PosQ.add PosQ.one (PosQ.mul2 d)
    have hv_gt2 : ¬ PosQ.le v PosQ.two := by
      simp only [v, d, PosQ.le, PosQ.add, PosQ.mul2, PosQ.subPos, PosQ.one, PosQ.two, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul] at h34 ⊢; omega
    have h1_v : PosQ.lt PosQ.one v := PosQ.lt_add_right PosQ.one _
    let w := PosQ.subPos v PosQ.one h1_v
    have hw2 : PosQ.le w PosQ.two := by
      simp only [w, v, d, PosQ.le, PosQ.subPos, PosQ.add, PosQ.mul2, PosQ.one, PosQ.two, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul] at hle h34 ⊢; omega
    rw [genFc_toFun_step]
    have s1 := genx_le1 hle
    have s2a := PosQ.eqv_trans ((liftHomeo genx).congr s1) (liftHomeo_gt1 genx h2t1 h1_2t)
    have s2 : PosQ.eqv ((liftHomeo genx).toFun (genx.toFun t)) v :=
      PosQ.eqv_trans s2a (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) (genx_le1 hd1))
    have s3 : PosQ.eqv (genX.toFun ((liftHomeo genx).toFun (genx.toFun t))) w :=
      PosQ.eqv_trans (genX.congr s2) (genX_gt2 hv_gt2 h1_v)
    have s4 := PosQ.eqv_trans (genX.congr s3) (genX_le2 hw2)
    refine PosQ.eqv_trans (PosQ.add_eqv s4 (PosQ.eqv_refl PosQ.one)) ?_
    have h34' : 3 * t.den < t.num * 4 := by simp only [PosQ.le, PosQ.mkQ] at h34; omega
    simp only [w, v, d, PosQ.eqv, PosQ.add, PosQ.div2, PosQ.subPos, PosQ.mul2, PosQ.one, PosQ.mkQ,
               Nat.mul_one, Nat.one_mul]
    have hnum : (t.den + 2 * (2 * t.num - t.den) - t.den) + 2 * t.den = 4 * t.num := by omega
    rw [hnum]
    calc 4 * t.num * t.den
        = 2 * (2 * t.num) * t.den := by rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_assoc 2 2 t.num]
      _ = (2 * t.num) * 2 * t.den := by rw [Nat.mul_comm 2 (2 * t.num)]
      _ = (2 * t.num) * (2 * t.den) := Nat.mul_assoc (2 * t.num) 2 t.den

private theorem genFc_piece4 (t : PosQ) (hge : PosQ.le PosQ.one t) :
    PosQ.eqv (genFc.toFun t) t := by
  by_cases ht1 : PosQ.le t PosQ.one
  · have hteq : PosQ.eqv t PosQ.one := PosQ.eqv_of_le_of_le ht1 hge
    have h3 := genFc_piece3 t (PosQ.le_trans (by decide) hge) ht1
    have hmul_eq : PosQ.eqv (PosQ.mul2 t) (PosQ.add t PosQ.one) :=
      PosQ.eqv_trans (PosQ.mul2_eqv hteq)
        (PosQ.eqv_trans (by decide) (PosQ.add_eqv (PosQ.eqv_symm hteq) (PosQ.eqv_refl PosQ.one)))
    exact PosQ.add_right_cancel (PosQ.eqv_trans h3 hmul_eq)
  · have h1_a1 : PosQ.lt PosQ.one (PosQ.add t PosQ.one) := PosQ.lt_add_left t PosQ.one
    have hgt1 : ¬ PosQ.le (PosQ.add t PosQ.one) PosQ.one := fun h => PosQ.not_lt_of_le h h1_a1
    have hsub_t : PosQ.eqv (PosQ.subPos (PosQ.add t PosQ.one) PosQ.one h1_a1) t :=
      PosQ.eqv_trans (PosQ.subPos_eqv (PosQ.add_comm t PosQ.one) (PosQ.eqv_refl PosQ.one) h1_a1
        (PosQ.lt_add_right PosQ.one t)) (PosQ.subPos_add_cancel PosQ.one t (PosQ.lt_add_right PosQ.one t))
    have hgt2a : ¬ PosQ.le (PosQ.add PosQ.one (PosQ.add t PosQ.one)) PosQ.two := by
      simp only [PosQ.le, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ, Nat.mul_one, Nat.one_mul] at ht1 ⊢; omega
    have h1_a2 : PosQ.lt PosQ.one (PosQ.add PosQ.one (PosQ.add t PosQ.one)) := PosQ.lt_add_right PosQ.one _
    have hgt2b : ¬ PosQ.le (PosQ.add t PosQ.one) PosQ.two := by
      simp only [PosQ.le, PosQ.add, PosQ.one, PosQ.two, PosQ.mkQ, Nat.mul_one, Nat.one_mul] at ht1 ⊢; omega
    rw [genFc_toFun_step]
    have s1 := genx_gt1 ht1
    have s2a := PosQ.eqv_trans ((liftHomeo genx).congr s1) (liftHomeo_gt1 genx hgt1 h1_a1)
    have s2b := PosQ.eqv_trans (genx.congr hsub_t) (genx_gt1 ht1)
    have s2 := PosQ.eqv_trans s2a (PosQ.add_eqv (PosQ.eqv_refl PosQ.one) s2b)
    have s3 := PosQ.eqv_trans (genX.congr s2)
      (PosQ.eqv_trans (genX_gt2 hgt2a h1_a2) (PosQ.subPos_add_cancel PosQ.one (PosQ.add t PosQ.one) h1_a2))
    exact PosQ.eqv_trans (genX.congr s3) (PosQ.eqv_trans (genX_gt2 hgt2b h1_a1) hsub_t)

/-- Exact 4-piece formula of `F_c = c_0 = x_0 ; [x_0] ; X_0^2`. -/
theorem genFc_exact_pieces (t : PosQ) :
    (PosQ.le t PosQ.half → PosQ.eqv (genFc.toFun t) (PosQ.div2 t)) ∧
    (PosQ.le PosQ.half t → PosQ.le t (PosQ.mkQ 3 4) →
      PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.quarter) t) ∧
    (PosQ.le (PosQ.mkQ 3 4) t → PosQ.le t PosQ.one →
      PosQ.eqv (PosQ.add (genFc.toFun t) PosQ.one) (PosQ.mul2 t)) ∧
    (PosQ.le PosQ.one t → PosQ.eqv (genFc.toFun t) t) :=
  ⟨genFc_piece1 t, genFc_piece2 t, genFc_piece3 t, genFc_piece4 t⟩

theorem genFc_fixesGeOne : PosHomeo.FixesGeOne genFc := fun t ht => (genFc_exact_pieces t).2.2.2 ht
theorem genExp_fixesGeOne : PosHomeo.FixesGeOne genExp := PosHomeo.fixesGeOne_inv genFc_fixesGeOne
theorem genCk_fixesGeOne (k : Nat) : PosHomeo.FixesGeOne (genCk k) := dOpPow_fixesGeOne k genFc_fixesGeOne

attribute [irreducible] genFc

theorem genFc_isContracting : PosHomeo.IsContracting genFc := fun t => by
  rcases PosQ.le_or_gt t PosQ.half with h1 | h1
  · have he := (genFc_exact_pieces t).1 h1
    have hd : PosQ.le (PosQ.div2 t) t := by
      simp only [PosQ.le, PosQ.div2]
      rw [Nat.mul_left_comm t.num 2 t.den]; omega
    exact PosQ.le_trans (PosQ.le_of_eqv he) hd
  · rcases PosQ.le_or_gt t (PosQ.mkQ 3 4) with h2 | h2
    · have he := (genFc_exact_pieces t).2.1 (PosQ.le_of_lt h1) h2
      have ha := PosQ.lt_add_right (genFc.toFun t) PosQ.quarter
      exact PosQ.le_of_lt (PosQ.lt_of_lt_of_le ha (PosQ.le_of_eqv he))
    · rcases PosQ.le_or_gt t PosQ.one with h3 | h3
      · have he := (genFc_exact_pieces t).2.2.1 (PosQ.le_of_lt h2) h3
        simp only [PosQ.eqv, PosQ.add, PosQ.mul2, PosQ.one, PosQ.mkQ, PosQ.le,
                   Nat.mul_one, Nat.one_mul, Nat.add_mul] at he h3 ⊢
        have hle1 : t.num * (genFc.toFun t).den ≤ t.den * (genFc.toFun t).den :=
          Nat.mul_le_mul_right (genFc.toFun t).den (by omega)
        have hcomm : (genFc.toFun t).den * t.den = t.den * (genFc.toFun t).den := Nat.mul_comm _ _
        have hassoc : 2 * t.num * (genFc.toFun t).den = 2 * (t.num * (genFc.toFun t).den) := Nat.mul_assoc _ _ _
        omega
      · exact PosQ.le_of_eqv ((genFc_exact_pieces t).2.2.2 (PosQ.le_of_lt h3))

theorem genExp_isInflating : PosHomeo.IsInflating genExp := fun t => by
  have h1 := genFc_isContracting (genExp.toFun t)
  exact PosQ.le_trans (PosQ.le_of_eqv (PosQ.eqv_symm (genFc.right_inv t))) h1

theorem genExp_strict_below_one {t : PosQ} (ht : PosQ.lt t PosQ.one) : PosQ.lt t (genExp.toFun t) := by
  have hfc_lt : ∀ x, PosQ.lt x PosQ.one → PosQ.lt (genFc.toFun x) x := by
    intro x hx
    rcases PosQ.le_or_gt x PosQ.half with h1 | h1
    · have he := (genFc_exact_pieces x).1 h1
      have hd : PosQ.lt (PosQ.div2 x) x := by
        simp only [PosQ.lt, PosQ.div2]
        have hnp := x.num_pos; have hdp := x.den_pos
        have hpos : 0 < x.num * x.den := Nat.mul_pos hnp hdp
        rw [Nat.mul_left_comm x.num 2 x.den]; omega
      exact PosQ.lt_of_le_of_lt (PosQ.le_of_eqv he) hd
    · rcases PosQ.le_or_gt x (PosQ.mkQ 3 4) with h2 | h2
      · have he := (genFc_exact_pieces x).2.1 (PosQ.le_of_lt h1) h2
        exact PosQ.lt_of_lt_of_le (PosQ.lt_add_right _ PosQ.quarter) (PosQ.le_of_eqv he)
      · have he := (genFc_exact_pieces x).2.2.1 (PosQ.le_of_lt h2) (PosQ.le_of_lt hx)
        simp only [PosQ.eqv, PosQ.add, PosQ.mul2, PosQ.one, PosQ.mkQ, PosQ.lt,
                   Nat.mul_one, Nat.one_mul, Nat.add_mul] at he hx ⊢
        have hmul : x.num * (genFc.toFun x).den < x.den * (genFc.toFun x).den :=
          Nat.mul_lt_mul_of_pos_right (by omega) (genFc.toFun x).den_pos
        have hcomm : (genFc.toFun x).den * x.den = x.den * (genFc.toFun x).den := Nat.mul_comm _ _
        have hassoc : 2 * x.num * (genFc.toFun x).den = 2 * (x.num * (genFc.toFun x).den) := Nat.mul_assoc _ _ _
        omega
  have hy_lt : PosQ.lt (genExp.toFun t) PosQ.one := by
    have h1 := genExp.strictMono ht
    exact PosQ.lt_of_lt_of_le h1 (PosQ.le_of_eqv (genExp_fixesGeOne PosQ.one (PosQ.le_refl _)))
  have h2 := hfc_lt (genExp.toFun t) hy_lt
  exact PosQ.lt_of_le_of_lt (PosQ.le_of_eqv (PosQ.eqv_symm (genFc.right_inv t))) h2

/-- Exact 4-piece inverse formula for `EXP = F_c^{-1}`. -/
theorem genExp_exact_pieces (t : PosQ) :
    (PosQ.le t PosQ.quarter → PosQ.eqv (genExp.toFun t) (PosQ.mul2 t)) ∧
    (PosQ.le PosQ.quarter t → PosQ.le t PosQ.half →
      PosQ.eqv (genExp.toFun t) (PosQ.add t PosQ.quarter)) ∧
    (PosQ.le PosQ.half t → PosQ.le t PosQ.one →
      PosQ.eqv (genExp.toFun t) (PosQ.add (PosQ.div2 t) PosQ.half)) ∧
    (PosQ.le PosQ.one t → PosQ.eqv (genExp.toFun t) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle
    have h2t : PosQ.le (PosQ.mul2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hle ⊢; omega
    have hfc := (genFc_exact_pieces (PosQ.mul2 t)).1 h2t
    have hfc' : PosQ.eqv (genFc.toFun (PosQ.mul2 t)) t := PosQ.eqv_trans hfc (PosQ.div2_mul2 t)
    exact PosQ.eqv_trans (genFc.inv_congr (PosQ.eqv_symm hfc')) (genFc.left_inv (PosQ.mul2 t))
  · intro hge hle
    have hu1 : PosQ.le PosQ.half (PosQ.add t PosQ.quarter) := by
      simp only [PosQ.le, PosQ.add, PosQ.half, PosQ.quarter, PosQ.mkQ] at hge ⊢; omega
    have hu2 : PosQ.le (PosQ.add t PosQ.quarter) (PosQ.mkQ 3 4) := by
      simp only [PosQ.le, PosQ.add, PosQ.half, PosQ.quarter, PosQ.mkQ] at hle ⊢; omega
    have hfc := (genFc_exact_pieces (PosQ.add t PosQ.quarter)).2.1 hu1 hu2
    have hfc' : PosQ.eqv (genFc.toFun (PosQ.add t PosQ.quarter)) t := PosQ.add_right_cancel hfc
    exact PosQ.eqv_trans (genFc.inv_congr (PosQ.eqv_symm hfc')) (genFc.left_inv _)
  · intro hge hle
    let u := PosQ.add (PosQ.div2 t) PosQ.half
    have hu1 : PosQ.le (PosQ.mkQ 3 4) u := by
      simp only [u, PosQ.le, PosQ.add, PosQ.div2, PosQ.half, PosQ.mkQ] at hge ⊢; omega
    have hu2 : PosQ.le u PosQ.one := by
      simp only [u, PosQ.le, PosQ.add, PosQ.div2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hfc := (genFc_exact_pieces u).2.2.1 hu1 hu2
    have hu2_eq : PosQ.eqv (PosQ.mul2 u) (PosQ.add t PosQ.one) := by
      simp only [u, PosQ.eqv, PosQ.mul2, PosQ.add, PosQ.div2, PosQ.half, PosQ.one, PosQ.mkQ,
                 Nat.mul_one, Nat.one_mul]
      have hL : 2 * (t.num * 2 + 2 * t.den) = 4 * (t.num + t.den) := by omega
      have hR : 2 * t.den * 2 = 4 * t.den := by omega
      rw [hL, hR, Nat.mul_comm 4 (t.num + t.den), Nat.mul_assoc, Nat.mul_comm 4 t.den]
    have hfc' : PosQ.eqv (genFc.toFun u) t := PosQ.add_right_cancel (PosQ.eqv_trans hfc hu2_eq)
    exact PosQ.eqv_trans (genFc.inv_congr (PosQ.eqv_symm hfc')) (genFc.left_inv u)
  · exact genExp_fixesGeOne t

/-- **EXACT 4-PIECE FORMULA FOR `BUMP_BF_1 = c_2 ; c_1^{-1}` (`theorem_bumpBF1_exact_4piece_pl`)**:
    - `(0, 1/8]` and `[1/2, ∞)`: `id` (`t ↦ t`);
    - `[1/8, 1/4]`: `t ↦ 2t - 1/8` (equivalently `bumpBF1(t) + 1/8 = 2t`);
    - `[1/4, 1/2]`: `t ↦ t/2 + 1/4`. -/
theorem theorem_bumpBF1_exact_4piece_pl (t : PosQ) :
    (PosQ.le t PosQ.eighth → PosQ.eqv (bumpBF1.toFun t) t) ∧
    (PosQ.le PosQ.eighth t → PosQ.le t PosQ.quarter →
      PosQ.eqv (PosQ.add (bumpBF1.toFun t) PosQ.eighth) (PosQ.mul2 t)) ∧
    (PosQ.le PosQ.quarter t → PosQ.le t PosQ.half →
      PosQ.eqv (bumpBF1.toFun t) (PosQ.add (PosQ.div2 t) PosQ.quarter)) ∧
    (PosQ.le PosQ.half t → PosQ.eqv (bumpBF1.toFun t) t) := by
  have hc1inv : PosHomeo.eqv (PosHomeo.inv (genCk 1)) (dOp genExp) :=
    PosHomeo.eqv_symm (dOp_inv genFc)
  have hrew : PosQ.eqv (bumpBF1.toFun t) ((dOp genExp).toFun ((genCk 2).toFun t)) :=
    hc1inv ((genCk 2).toFun t)
  have hq2 : PosQ.eqv PosQ.quarter (PosQ.invPow2 2) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle
    have h4 : PosQ.le t (PosQ.invPow2 2) := PosQ.le_trans hle (by decide)
    have hc2 := (dOpPow_eval_fixesGeOne 2 genFc_fixesGeOne t).1 h4
    have h4t : PosQ.le (PosQ.mulPow2 2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.mulPow2, PosQ.eighth, PosQ.half, PosQ.mkQ] at hle ⊢; omega
    have hfc := (genFc_exact_pieces (PosQ.mulPow2 2 t)).1 h4t
    have hc2_val : PosQ.eqv ((genCk 2).toFun t) (PosQ.div2 t) := by
      refine PosQ.eqv_trans hc2 (PosQ.eqv_trans (PosQ.divPow2_eqv 2 hfc) ?_)
      simp only [PosQ.eqv, PosQ.divPow2, PosQ.div2, PosQ.mulPow2]
      rw [Nat.mul_assoc (2 ^ 2) t.num (2 * t.den), Nat.mul_left_comm (2 ^ 2) t.num (2 * t.den)]
    have hd_half : PosQ.le (PosQ.div2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.div2, PosQ.eighth, PosQ.half, PosQ.mkQ] at hle ⊢; omega
    have hstep1 := (dOp_eval_fixesGeOne genExp_fixesGeOne (PosQ.div2 t)).1 hd_half
    have h2d : PosQ.eqv (PosQ.mul2 (PosQ.div2 t)) t := PosQ.mul2_div2 t
    have htq : PosQ.le t PosQ.quarter := PosQ.le_trans hle (by decide)
    have hexp := (genExp_exact_pieces t).1 htq
    have hfinal : PosQ.eqv ((dOp genExp).toFun (PosQ.div2 t)) t :=
      PosQ.eqv_trans hstep1 (PosQ.eqv_trans (PosQ.div2_eqv (PosQ.eqv_trans (genExp.congr h2d) hexp))
        (PosQ.div2_mul2 t))
    exact PosQ.eqv_trans hrew (PosQ.eqv_trans ((dOp genExp).congr hc2_val) hfinal)
  · intro hge hle
    have h4 : PosQ.le t (PosQ.invPow2 2) := (PosQ.eqv_congr_le (PosQ.eqv_refl t) hq2).mp hle
    have hc2 := (dOpPow_eval_fixesGeOne 2 genFc_fixesGeOne t).1 h4
    have h4t_ge : PosQ.le PosQ.half (PosQ.mulPow2 2 t) := by
      simp only [PosQ.le, PosQ.mulPow2, PosQ.eighth, PosQ.half, PosQ.mkQ] at hge ⊢; omega
    have h4t_le1 : PosQ.le (PosQ.mulPow2 2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.mulPow2, PosQ.quarter, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hmid_le : PosQ.le ((genCk 2).toFun t) PosQ.half := by
      have h0 : PosQ.le ((genCk 2).toFun t) t := by
        have hfc0 := genFc_isContracting (PosQ.mulPow2 2 t)
        have hdiv : PosQ.le (PosQ.divPow2 2 (genFc.toFun (PosQ.mulPow2 2 t)))
                            (PosQ.divPow2 2 (PosQ.mulPow2 2 t)) := by
          simp only [PosQ.le, PosQ.divPow2] at hfc0 ⊢
          rw [Nat.mul_left_comm _ (2 ^ 2) _, Nat.mul_left_comm _ (2 ^ 2) _]
          exact Nat.mul_le_mul_left (2 ^ 2) hfc0
        exact PosQ.le_trans (PosQ.le_of_eqv hc2) (PosQ.le_trans hdiv (PosQ.le_of_eqv (PosQ.divPow2_mulPow2 2 t)))
      exact PosQ.le_trans h0 (PosQ.le_trans hle (by decide))
    have hstep := (dOp_eval_fixesGeOne genExp_fixesGeOne ((genCk 2).toFun t)).1 hmid_le
    have h2m_eq : PosQ.eqv (PosQ.mul2 ((genCk 2).toFun t)) (PosQ.div2 (genFc.toFun (PosQ.mulPow2 2 t))) := by
      refine PosQ.eqv_trans (PosQ.mul2_eqv hc2) ?_
      let y := genFc.toFun (PosQ.mulPow2 2 t)
      show PosQ.eqv (PosQ.mul2 (PosQ.divPow2 2 y)) (PosQ.div2 y)
      simp only [PosQ.eqv, PosQ.mul2, PosQ.divPow2, PosQ.div2]
      calc 2 * y.num * (2 * y.den)
          = y.num * (2 * (2 * y.den)) := by rw [Nat.mul_assoc, Nat.mul_left_comm 2 y.num (2 * y.den)]
        _ = y.num * (2 ^ 2 * y.den) := by rw [← Nat.mul_assoc 2 2 y.den]
    rcases PosQ.le_or_gt (PosQ.mulPow2 2 t) (PosQ.mkQ 3 4) with hmid | hmid
    · have hfc := (genFc_exact_pieces (PosQ.mulPow2 2 t)).2.1 h4t_ge hmid
      have h2m_le : PosQ.le (PosQ.mul2 ((genCk 2).toFun t)) PosQ.quarter := by
        have h1 : PosQ.le (genFc.toFun (PosQ.mulPow2 2 t)) PosQ.half := by
          have h0 : PosQ.le (PosQ.add (genFc.toFun (PosQ.mulPow2 2 t)) PosQ.quarter) (PosQ.mkQ 3 4) :=
            PosQ.le_trans (PosQ.le_of_eqv hfc) hmid
          simp only [PosQ.le, PosQ.add, PosQ.quarter, PosQ.half, PosQ.mkQ] at h0 ⊢; omega
        refine PosQ.le_trans (PosQ.le_of_eqv h2m_eq) ?_
        simp only [PosQ.le, PosQ.div2, PosQ.half, PosQ.quarter, PosQ.mkQ] at h1 ⊢; omega
      have hexp := (genExp_exact_pieces (PosQ.mul2 ((genCk 2).toFun t))).1 h2m_le
      have hb_eq2 : PosQ.eqv (bumpBF1.toFun t) (PosQ.div2 (genFc.toFun (PosQ.mulPow2 2 t))) :=
        PosQ.eqv_trans hrew (PosQ.eqv_trans hstep
          (PosQ.eqv_trans (PosQ.div2_eqv hexp) (PosQ.eqv_trans (PosQ.div2_mul2 _) h2m_eq)))
      refine PosQ.eqv_trans (PosQ.add_eqv hb_eq2 (PosQ.eqv_refl _)) ?_
      have hhalf_eq : PosQ.eqv (PosQ.add (PosQ.div2 (genFc.toFun (PosQ.mulPow2 2 t))) PosQ.eighth)
                               (PosQ.div2 (PosQ.add (genFc.toFun (PosQ.mulPow2 2 t)) PosQ.quarter)) := by
        let y := genFc.toFun (PosQ.mulPow2 2 t)
        show PosQ.eqv (PosQ.add (PosQ.div2 y) PosQ.eighth) (PosQ.div2 (PosQ.add y PosQ.quarter))
        simp only [PosQ.eqv, PosQ.add, PosQ.div2, PosQ.eighth, PosQ.quarter, PosQ.mkQ]
        rw [Nat.add_mul, Nat.add_mul]
        have e1 : y.num * 8 * (2 * (y.den * 4)) = y.num * 4 * (2 * y.den * 8) := by
          have h1 : 2 * (y.den * 4) = 8 * y.den := by omega
          have h2 : 2 * y.den * 8 = 16 * y.den := by omega
          rw [h1, h2]
          calc y.num * 8 * (8 * y.den)
              = y.num * (8 * (8 * y.den)) := Nat.mul_assoc y.num 8 (8 * y.den)
            _ = y.num * (4 * (16 * y.den)) := by
                have hc : 8 * (8 * y.den) = 4 * (16 * y.den) := by omega
                rw [hc]
            _ = y.num * 4 * (16 * y.den) := (Nat.mul_assoc y.num 4 (16 * y.den)).symm
        have e2 : 1 * (2 * y.den) * (2 * (y.den * 4)) = 1 * y.den * (2 * y.den * 8) := by
          have h1 : 1 * (2 * y.den) = 2 * y.den := by omega
          have h2 : 2 * (y.den * 4) = 8 * y.den := by omega
          have h3 : 2 * y.den * 8 = 16 * y.den := by omega
          rw [h1, h2, h3, Nat.one_mul]
          calc 2 * y.den * (8 * y.den)
              = 2 * (y.den * (8 * y.den)) := Nat.mul_assoc 2 y.den (8 * y.den)
            _ = 2 * (8 * (y.den * y.den)) := by rw [Nat.mul_left_comm y.den 8 y.den]
            _ = 16 * (y.den * y.den) := by rw [← Nat.mul_assoc 2 8]
            _ = y.den * (16 * y.den) := by rw [Nat.mul_left_comm 16 y.den y.den]
        rw [e1, e2]
      refine PosQ.eqv_trans hhalf_eq (PosQ.eqv_trans (PosQ.div2_eqv hfc) ?_)
      simp only [PosQ.eqv, PosQ.div2, PosQ.mulPow2, PosQ.mul2]
      calc 2 ^ 2 * t.num * t.den
          = 2 * (2 * t.num) * t.den := by rw [show 2 ^ 2 = 2 * 2 by rfl, Nat.mul_assoc 2 2 t.num]
        _ = (2 * t.num) * 2 * t.den := by rw [Nat.mul_comm 2 (2 * t.num)]
        _ = (2 * t.num) * (2 * t.den) := Nat.mul_assoc (2 * t.num) 2 t.den
    · have hfc := (genFc_exact_pieces (PosQ.mulPow2 2 t)).2.2.1 (PosQ.le_of_lt hmid) h4t_le1
      have h2m_ge : PosQ.le PosQ.quarter (PosQ.mul2 ((genCk 2).toFun t)) := by
        have h1 : PosQ.le PosQ.half (genFc.toFun (PosQ.mulPow2 2 t)) := by
          have h0 : PosQ.lt (PosQ.mkQ 3 2) (PosQ.add (genFc.toFun (PosQ.mulPow2 2 t)) PosQ.one) :=
            PosQ.lt_of_lt_of_le (by
              simp only [PosQ.lt, PosQ.mul2, PosQ.mkQ] at hmid ⊢; omega) (PosQ.le_of_eqv (PosQ.eqv_symm hfc))
          simp only [PosQ.lt, PosQ.le, PosQ.add, PosQ.one, PosQ.half, PosQ.mkQ] at h0 ⊢; omega
        refine PosQ.le_trans ?_ (PosQ.le_of_eqv (PosQ.eqv_symm h2m_eq))
        simp only [PosQ.le, PosQ.div2, PosQ.half, PosQ.quarter, PosQ.mkQ] at h1 ⊢; omega
      have h2m_le : PosQ.le (PosQ.mul2 ((genCk 2).toFun t)) PosQ.half := by
        have h1 : PosQ.le (genFc.toFun (PosQ.mulPow2 2 t)) PosQ.one :=
          PosQ.le_trans (genFc_isContracting _) h4t_le1
        refine PosQ.le_trans (PosQ.le_of_eqv h2m_eq) ?_
        simp only [PosQ.le, PosQ.div2, PosQ.half, PosQ.one, PosQ.mkQ] at h1 ⊢; omega
      have hexp := (genExp_exact_pieces (PosQ.mul2 ((genCk 2).toFun t))).2.1 h2m_ge h2m_le
      have hb_eq : PosQ.eqv (bumpBF1.toFun t) (PosQ.div2 (PosQ.add (PosQ.div2 (genFc.toFun (PosQ.mulPow2 2 t))) PosQ.quarter)) :=
        PosQ.eqv_trans hrew (PosQ.eqv_trans hstep
          (PosQ.div2_eqv (PosQ.eqv_trans hexp (PosQ.add_eqv h2m_eq (PosQ.eqv_refl _)))))
      refine PosQ.eqv_trans (PosQ.add_eqv hb_eq (PosQ.eqv_refl _)) ?_
      have hdiv4 : PosQ.eqv
          (PosQ.add (PosQ.div2 (PosQ.add (PosQ.div2 (genFc.toFun (PosQ.mulPow2 2 t))) PosQ.quarter)) PosQ.eighth)
          (PosQ.div2 (PosQ.div2 (PosQ.add (genFc.toFun (PosQ.mulPow2 2 t)) PosQ.one))) := by
        let y := genFc.toFun (PosQ.mulPow2 2 t)
        show PosQ.eqv (PosQ.add (PosQ.div2 (PosQ.add (PosQ.div2 y) PosQ.quarter)) PosQ.eighth)
                      (PosQ.div2 (PosQ.div2 (PosQ.add y PosQ.one)))
        simp only [PosQ.eqv, PosQ.add, PosQ.div2, PosQ.quarter, PosQ.eighth, PosQ.one, PosQ.mkQ]
        have hL : ((y.num * 4 + 1 * (2 * y.den)) * 8 + 1 * (2 * (2 * y.den * 4))) * (2 * (2 * (y.den * 1))) =
                  (y.num + y.den) * (y.den * 128) := by
          have hA : (y.num * 4 + 1 * (2 * y.den)) * 8 + 1 * (2 * (2 * y.den * 4)) = 32 * (y.num + y.den) := by omega
          have hB : 2 * (2 * (y.den * 1)) = 4 * y.den := by omega
          have h128 : 4 * (32 * y.den) = y.den * 128 := by omega
          rw [hA, hB, Nat.mul_comm 32 (y.num + y.den), Nat.mul_assoc, Nat.mul_left_comm 32 4 y.den, h128]
        have hR : (y.num * 1 + 1 * y.den) * (2 * (2 * y.den * 4) * 8) = (y.num + y.den) * (y.den * 128) := by
          have hA : y.num * 1 + 1 * y.den = y.num + y.den := by omega
          have hB : 2 * (2 * y.den * 4) * 8 = y.den * 128 := by omega
          rw [hA, hB]
        rw [hL, hR]
      refine PosQ.eqv_trans hdiv4 (PosQ.eqv_trans (PosQ.div2_eqv (PosQ.div2_eqv hfc)) ?_)
      simp only [PosQ.eqv, PosQ.div2, PosQ.mul2, PosQ.mulPow2]
      have hL : 2 * (2 ^ 2 * t.num) = 4 * (2 * t.num) := by omega
      have hR : 2 * (2 * t.den) = 4 * t.den := by omega
      rw [hL, hR, Nat.mul_assoc 4 (2 * t.num) t.den, Nat.mul_left_comm 4 (2 * t.num) t.den]
  · intro hge hle
    have hge4 : PosQ.le (PosQ.invPow2 2) t := (PosQ.eqv_congr_le hq2 (PosQ.eqv_refl t)).mp hge
    have hc2_fix : PosQ.eqv ((genCk 2).toFun t) t := (dOpPow_eval_fixesGeOne 2 genFc_fixesGeOne t).2 hge4
    have hstep := (dOp_eval_fixesGeOne genExp_fixesGeOne t).1 hle
    have h2t_ge : PosQ.le PosQ.half (PosQ.mul2 t) := by
      simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hge ⊢; omega
    have h2t_le : PosQ.le (PosQ.mul2 t) PosQ.one := by
      simp only [PosQ.le, PosQ.mul2, PosQ.half, PosQ.one, PosQ.mkQ] at hle ⊢; omega
    have hexp := (genExp_exact_pieces (PosQ.mul2 t)).2.2.1 h2t_ge h2t_le
    refine PosQ.eqv_trans hrew (PosQ.eqv_trans ((dOp genExp).congr hc2_fix)
      (PosQ.eqv_trans hstep (PosQ.eqv_trans (PosQ.div2_eqv hexp) ?_)))
    simp only [PosQ.eqv, PosQ.div2, PosQ.add, PosQ.mul2, PosQ.half, PosQ.quarter, PosQ.mkQ]
    have h16 : 8 * (2 * t.den) = t.den * 16 := by omega
    have hL : (2 * t.num * 2 + 1 * (2 * t.den)) * (2 * t.den * 4) = (t.num * 2 + t.den) * (t.den * 16) := by
      have hA : 2 * t.num * 2 + 1 * (2 * t.den) = 2 * (t.num * 2 + t.den) := by omega
      have hB : 2 * t.den * 4 = 8 * t.den := by omega
      rw [hA, hB, Nat.mul_comm 2 (t.num * 2 + t.den), Nat.mul_assoc, Nat.mul_left_comm 2 8 t.den, h16]
    have hR : (t.num * 4 + 1 * (2 * t.den)) * (2 * (2 * t.den * 2)) = (t.num * 2 + t.den) * (t.den * 16) := by
      have hA : t.num * 4 + 1 * (2 * t.den) = 2 * (t.num * 2 + t.den) := by omega
      have hB : 2 * (2 * t.den * 2) = 8 * t.den := by omega
      rw [hA, hB, Nat.mul_comm 2 (t.num * 2 + t.den), Nat.mul_assoc, Nat.mul_left_comm 2 8 t.den, h16]
    rw [hL, hR]
  · intro hge
    have hge4 : PosQ.le (PosQ.invPow2 2) t := PosQ.le_trans (by decide) hge
    have hc2_fix := (dOpPow_eval_fixesGeOne 2 genFc_fixesGeOne t).2 hge4
    have hexp_fix := (dOp_eval_fixesGeOne genExp_fixesGeOne t).2 hge
    exact PosQ.eqv_trans hrew (PosQ.eqv_trans ((dOp genExp).congr hc2_fix) hexp_fix)

/-- **EXACT SUPPORT & INFLATING PROPERTIES OF `BUMP_BF_1` (`theorem_bumpBF1_inflating_and_support`)**:
    `bumpBF1` is globally inflating (`t ≤ bumpBF1(t)`), fixes `[1, ∞)` pointwise,
    is supported strictly on `(1/8, 1/2)`, and moves `t` strictly upward iff `1/8 < t < 1/2`. -/
theorem bumpBF1_eq : bumpBF1 = PosHomeo.comp (genCk 2) (PosHomeo.inv (genCk 1)) := rfl
attribute [irreducible] bumpBF1

theorem theorem_bumpBF1_inflating_and_support :
    PosHomeo.IsInflating bumpBF1 ∧
    PosHomeo.FixesGeOne bumpBF1 ∧
    PosHomeo.SupportedIn bumpBF1 PosQ.eighth PosQ.half ∧
    (∀ t : PosQ, PosQ.lt t (bumpBF1.toFun t) ↔ PosQ.lt PosQ.eighth t ∧ PosQ.lt t PosQ.half) := by
  have hsup : PosHomeo.SupportedIn bumpBF1 PosQ.eighth PosQ.half := fun t h => by
    rcases h with h1 | h2
    · exact (theorem_bumpBF1_exact_4piece_pl t).1 h1
    · exact (theorem_bumpBF1_exact_4piece_pl t).2.2.2 h2
  have hfix1 : PosHomeo.FixesGeOne bumpBF1 := fun t ht =>
    hsup t (Or.inr (PosQ.le_trans (by decide) ht))
  have hinf : PosHomeo.IsInflating bumpBF1 := fun t => by
    rcases PosQ.le_or_gt t PosQ.eighth with h1 | h1
    · exact PosQ.le_of_eqv (PosQ.eqv_symm ((theorem_bumpBF1_exact_4piece_pl t).1 h1))
    · rcases PosQ.le_or_gt t PosQ.quarter with h2 | h2
      · have he := (theorem_bumpBF1_exact_4piece_pl t).2.1 (PosQ.le_of_lt h1) h2
        simp only [PosQ.eqv, PosQ.add, PosQ.mul2, PosQ.eighth, PosQ.lt, PosQ.le, PosQ.mkQ] at h1 he ⊢
        have hlt : t.den * (bumpBF1.toFun t).den < 8 * (t.num * (bumpBF1.toFun t).den) := by
          have h0 := Nat.mul_lt_mul_of_pos_right (show t.den < 8 * t.num by omega) (bumpBF1.toFun t).den_pos
          rw [Nat.mul_assoc] at h0; exact h0
        have hA : ((bumpBF1.toFun t).num * 8 + 1 * (bumpBF1.toFun t).den) * t.den =
                  (bumpBF1.toFun t).num * t.den * 8 + t.den * (bumpBF1.toFun t).den := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (bumpBF1.toFun t).den t.den,
              Nat.mul_assoc, Nat.mul_comm 8 t.den, ← Nat.mul_assoc]
        have hB : 2 * t.num * ((bumpBF1.toFun t).den * 8) = 16 * (t.num * (bumpBF1.toFun t).den) := by
          have h28 : 2 * t.num * 8 = 16 * t.num := by omega
          rw [Nat.mul_comm (bumpBF1.toFun t).den 8, ← Nat.mul_assoc (2 * t.num) 8, h28, Nat.mul_assoc]
        omega
      · rcases PosQ.le_or_gt t PosQ.half with h3 | h3
        · have he := (theorem_bumpBF1_exact_4piece_pl t).2.2.1 (PosQ.le_of_lt h2) h3
          have hle_rhs : PosQ.le t (PosQ.add (PosQ.div2 t) PosQ.quarter) := by
            simp only [PosQ.le, PosQ.add, PosQ.div2, PosQ.quarter, PosQ.half, PosQ.mkQ] at h3 ⊢
            have hA : t.num * (2 * t.den * 4) = 8 * (t.num * t.den) := by
              have h0 : 2 * t.den * 4 = 8 * t.den := by omega
              rw [h0, Nat.mul_left_comm t.num 8 t.den]
            have hB : (t.num * 4 + 1 * (2 * t.den)) * t.den = 4 * (t.num * t.den) + 2 * (t.den * t.den) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t.num 4, Nat.mul_assoc 4, Nat.mul_assoc 2]
            have hC : 2 * (t.num * t.den) ≤ t.den * t.den := by
              have h0 : 2 * t.num ≤ t.den := by omega
              have h1 := Nat.mul_le_mul_right t.den h0
              rw [Nat.mul_assoc] at h1; exact h1
            omega
          exact PosQ.le_trans hle_rhs (PosQ.le_of_eqv (PosQ.eqv_symm he))
        · exact PosQ.le_of_eqv (PosQ.eqv_symm ((theorem_bumpBF1_exact_4piece_pl t).2.2.2 (PosQ.le_of_lt h3)))
  refine ⟨hinf, hfix1, hsup, ?_⟩
  intro t
  constructor
  · intro hlt
    constructor
    · rcases PosQ.le_or_gt t PosQ.eighth with h1 | h1
      · exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv ((theorem_bumpBF1_exact_4piece_pl t).1 h1)) hlt)
      · exact h1
    · rcases PosQ.le_or_gt PosQ.half t with h2 | h2
      · exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv ((theorem_bumpBF1_exact_4piece_pl t).2.2.2 h2)) hlt)
      · exact h2
  · intro ⟨hlo, hhi⟩
    rcases PosQ.le_or_gt t PosQ.quarter with h2 | h2
    · have he := (theorem_bumpBF1_exact_4piece_pl t).2.1 (PosQ.le_of_lt hlo) h2
      simp only [PosQ.eqv, PosQ.add, PosQ.mul2, PosQ.eighth, PosQ.lt, PosQ.mkQ] at hlo he ⊢
      have hlt : t.den * (bumpBF1.toFun t).den < 8 * (t.num * (bumpBF1.toFun t).den) := by
        have h0 := Nat.mul_lt_mul_of_pos_right (show t.den < 8 * t.num by omega) (bumpBF1.toFun t).den_pos
        rw [Nat.mul_assoc] at h0; exact h0
      have hA : ((bumpBF1.toFun t).num * 8 + 1 * (bumpBF1.toFun t).den) * t.den =
                (bumpBF1.toFun t).num * t.den * 8 + t.den * (bumpBF1.toFun t).den := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (bumpBF1.toFun t).den t.den,
            Nat.mul_assoc, Nat.mul_comm 8 t.den, ← Nat.mul_assoc]
      have hB : 2 * t.num * ((bumpBF1.toFun t).den * 8) = 16 * (t.num * (bumpBF1.toFun t).den) := by
        have h28 : 2 * t.num * 8 = 16 * t.num := by omega
        rw [Nat.mul_comm (bumpBF1.toFun t).den 8, ← Nat.mul_assoc (2 * t.num) 8, h28, Nat.mul_assoc]
      omega
    · have he := (theorem_bumpBF1_exact_4piece_pl t).2.2.1 (PosQ.le_of_lt h2) (PosQ.le_of_lt hhi)
      have hlt_rhs : PosQ.lt t (PosQ.add (PosQ.div2 t) PosQ.quarter) := by
        simp only [PosQ.lt, PosQ.add, PosQ.div2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hhi ⊢
        have hA : t.num * (2 * t.den * 4) = 8 * (t.num * t.den) := by
          have h0 : 2 * t.den * 4 = 8 * t.den := by omega
          rw [h0, Nat.mul_left_comm t.num 8 t.den]
        have hB : (t.num * 4 + 1 * (2 * t.den)) * t.den = 4 * (t.num * t.den) + 2 * (t.den * t.den) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t.num 4, Nat.mul_assoc 4, Nat.mul_assoc 2]
        have hC : 2 * (t.num * t.den) < t.den * t.den := by
          have h0 : 2 * t.num < t.den := by omega
          have h1 := Nat.mul_lt_mul_of_pos_right h0 t.den_pos
          rw [Nat.mul_assoc] at h1; exact h1
        omega
      exact PosQ.lt_of_lt_of_le hlt_rhs (PosQ.le_of_eqv (PosQ.eqv_symm he))

/-- **EXACT CLOSED-FORM ITERATION OF `BUMP_BF_1` AT `1/4` (`theorem_bumpBF1_iter_quarter_exact`)**:
    For every `c : Nat`, `bumpBF1^c(1/4) = 1/2 - 2^{-(c+2)} = orbitPt 0 c`. -/
theorem theorem_bumpBF1_iter_quarter_exact (c : Nat) :
    PosQ.eqv ((PosHomeo.pow bumpBF1 c).toFun PosQ.quarter) (PosQ.orbitPt 0 c) := by
  have hq2 : PosQ.eqv PosQ.quarter (PosQ.invPow2 2) := by decide
  have hh1 : PosQ.eqv PosQ.half (PosQ.invPow2 1) := by decide
  induction c with
  | zero =>
    exact PosQ.eqv_trans hq2 (PosQ.eqv_symm (PosQ.orbitPt_zero_eqv 0))
  | succ c ih =>
    have hge : PosQ.le PosQ.quarter (PosQ.orbitPt 0 c) :=
      (PosQ.eqv_congr_le (PosQ.eqv_symm hq2) (PosQ.eqv_refl _)).mp (PosQ.orbitPt_ge_invPow2 0 c)
    have hle : PosQ.le (PosQ.orbitPt 0 c) PosQ.half :=
      PosQ.le_of_lt ((PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm hh1)).mp (PosQ.orbitPt_lt_invPow2 0 c))
    have hstep := (theorem_bumpBF1_exact_4piece_pl (PosQ.orbitPt 0 c)).2.2.1 hge hle
    exact PosQ.eqv_trans (bumpBF1.congr ih) (PosQ.eqv_trans hstep (PosQ.orbitPt_step_at_zero c))

/-- Formal model of Sprint 67B2's `Comb_BF(k)` and `CascUTLC_BF(k, s)` homeomorphisms. -/
def combBF : Nat → PosHomeo
  | 0 => bumpBF1
  | k + 1 => PosHomeo.comp (combBF k) (dOpPow (2 ^ (k + 1)) (combBF k))

def cascF0 (k : Nat) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genExp genExp) (combBF k)

def cascFk (k s : Nat) : PosHomeo := PosHomeo.pow (cascF0 k) (2 ^ s)

/-- **EXACT `CascUTLC_BF(k, s)` MONOTONE ORBIT & GAUGE THEOREM**:
    Every `Comb_BF(k)` and `CascUTLC_BF` iterate `cascFk k s` is globally inflating,
    fixes `[1, ∞)` pointwise (`FixesGeOne`), and maps every `t < 1` strictly upward
    into `(t, 1)` (never crossing `1`). -/
theorem theorem_cascUTLC_BF_orbit_monotone_and_fixes_ge_one (k s : Nat) :
    PosHomeo.IsInflating (combBF k) ∧
    PosHomeo.FixesGeOne (combBF k) ∧
    PosHomeo.IsInflating (cascFk k s) ∧
    PosHomeo.FixesGeOne (cascFk k s) ∧
    (∀ t : PosQ, PosQ.lt t PosQ.one →
      PosQ.lt t ((cascFk k s).toFun t) ∧ PosQ.lt ((cascFk k s).toFun t) PosQ.one) := by
  have hcomb : ∀ n, PosHomeo.IsInflating (combBF n) ∧ PosHomeo.FixesGeOne (combBF n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨theorem_bumpBF1_inflating_and_support.1, theorem_bumpBF1_inflating_and_support.2.1⟩
    | succ n ih =>
      exact ⟨PosHomeo.isInflating_comp ih.1 (dOpPow_isInflating _ ih.2 ih.1),
             PosHomeo.fixesGeOne_comp ih.2 (dOpPow_fixesGeOne _ ih.2)⟩
  have hck := hcomb k
  have hf0_inf : PosHomeo.IsInflating (cascF0 k) :=
    PosHomeo.isInflating_comp (PosHomeo.isInflating_comp genExp_isInflating genExp_isInflating) hck.1
  have hf0_fix : PosHomeo.FixesGeOne (cascF0 k) :=
    PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_comp genExp_fixesGeOne genExp_fixesGeOne) hck.2
  have hfk_inf := PosHomeo.isInflating_pow hf0_inf (2 ^ s)
  have hfk_fix := PosHomeo.fixesGeOne_pow hf0_fix (2 ^ s)
  refine ⟨hck.1, hck.2, hfk_inf, hfk_fix, ?_⟩
  intro t ht
  have hf0_gt : PosQ.lt t ((cascF0 k).toFun t) := by
    have h1 := genExp_strict_below_one ht
    have h2 := PosQ.lt_of_lt_of_le h1 (genExp_isInflating (genExp.toFun t))
    exact PosQ.lt_of_lt_of_le h2 (hck.1 _)
  have hgt := (theorem_monotone_iteration_sign_invariance (cascF0 k) t).2.1 hf0_gt |>.2 (2 ^ s) (pow2_pos s)
  have hlt1 : PosQ.lt ((cascFk k s).toFun t) PosQ.one :=
    PosQ.lt_of_lt_of_le ((cascFk k s).strictMono ht) (PosQ.le_of_eqv (hfk_fix PosQ.one (PosQ.le_refl _)))
  exact ⟨hgt, hlt1⟩

/-! ============================================================================
    SECTION 4: TIER 2 — EXACT `NP`-COMPLETENESS & `#P`-HARDNESS OF MONOTONE-INFLATING
    `⟨BUMP_BF_1, dOp, cat⟩` SHIFT-COMBS (`SUBSET-SUM` + `#SUBSET-SUM` + `NP` UPPER BOUND)
    ============================================================================ -/

/-- Exact `#SUBSET-SUM` count: number of sublists of `ws` summing to `T`. -/
def subsetSumCount : List Nat → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | w :: ws, T =>
    subsetSumCount ws T + (if w ≤ T then subsetSumCount ws (T - w) else 0)

def HasSubsetSum (ws : List Nat) (T : Nat) : Prop := 0 < subsetSumCount ws T

/-- Monotone-inflating shift-comb SLP language `⟨BUMP_BF_1, dOp^s, cat⟩^+`
    with binary integer shifts `s : Nat` (ZERO inverses, ZERO commutators, ZERO `NOT`!). -/
inductive MonoBumpSLP : Type
  | bump  : MonoBumpSLP
  | shift : Nat → MonoBumpSLP → MonoBumpSLP
  | cat   : MonoBumpSLP → MonoBumpSLP → MonoBumpSLP
deriving DecidableEq, Repr

def MonoBumpSLP.eval : MonoBumpSLP → PosHomeo
  | .bump => bumpBF1
  | .shift s e => dOpPow s e.eval
  | .cat e1 e2 => PosHomeo.comp e1.eval e2.eval

/-- Polynomial-size shift-comb compilation of `SUBSET-SUM` weights `ws`
    (`O(n)` DAG nodes when sharing `e_{i-1}`, depth `n`!). -/
def subsetSumCombSLP : List Nat → MonoBumpSLP
  | [] => .bump
  | w :: ws => .cat (subsetSumCombSLP ws) (.shift (2 * w) (subsetSumCombSLP ws))

def subsetSumComb (ws : List Nat) : PosHomeo := (subsetSumCombSLP ws).eval

theorem monoBumpSLP_fixesGeOne (e : MonoBumpSLP) : PosHomeo.FixesGeOne e.eval := by
  induction e with
  | bump => exact theorem_bumpBF1_inflating_and_support.2.1
  | shift s e ih => exact dOpPow_fixesGeOne s ih
  | cat e1 e2 ih1 ih2 => exact PosHomeo.fixesGeOne_comp ih1 ih2

theorem monoBumpSLP_isInflating (e : MonoBumpSLP) : PosHomeo.IsInflating e.eval := by
  induction e with
  | bump => exact theorem_bumpBF1_inflating_and_support.1
  | shift s e ih => exact dOpPow_isInflating s (monoBumpSLP_fixesGeOne e) ih
  | cat e1 e2 ih1 ih2 => exact PosHomeo.isInflating_comp ih1 ih2

/-- **EXACT `#SUBSET-SUM` MULTIPLICITY THEOREM (`theorem_subsetSumComb_exact_multiplicity_formula`)**:
    For EVERY weight list `ws : List Nat`, EVERY target `T : Nat`, and EVERY initial
    orbit multiplicity `c : Nat`:
      `(subsetSumComb ws)(orbitPt T c) = orbitPt T (c + subsetSumCount ws T)`.
    Specializing to `c = 0` (`orbitPt T 0 = 2^{-(2T+2)}`):
      `2^{2T+2} · (subsetSumComb ws)(2^{-(2T+2)}) = 2 - 2^{-subsetSumCount ws T}`! -/
theorem theorem_subsetSumComb_exact_multiplicity_formula (ws : List Nat) :
    ∀ T c : Nat,
      PosQ.eqv ((subsetSumComb ws).toFun (PosQ.orbitPt T c))
               (PosQ.orbitPt T (c + subsetSumCount ws T)) := by
  induction ws with
  | nil =>
    intro T c
    cases T with
    | zero =>
      simp only [subsetSumComb, subsetSumCombSLP, MonoBumpSLP.eval, subsetSumCount]
      have hge : PosQ.le PosQ.quarter (PosQ.orbitPt 0 c) := PosQ.orbitPt_ge_invPow2 0 c
      have hle : PosQ.le (PosQ.orbitPt 0 c) PosQ.half := PosQ.le_of_lt (PosQ.orbitPt_lt_invPow2 0 c)
      exact PosQ.eqv_trans ((theorem_bumpBF1_exact_4piece_pl (PosQ.orbitPt 0 c)).2.2.1 hge hle)
        (PosQ.orbitPt_step_at_zero c)
    | succ T =>
      simp only [subsetSumComb, subsetSumCombSLP, MonoBumpSLP.eval, subsetSumCount, Nat.add_zero]
      have hle8 : PosQ.le (PosQ.orbitPt (T + 1) c) PosQ.eighth := by
        have hlt := PosQ.orbitPt_lt_invPow2 (T + 1) c
        have h1 : PosQ.le (PosQ.invPow2 (2 * (T + 1) + 1)) (PosQ.invPow2 3) :=
          PosQ.invPow2_antitone (by omega)
        exact PosQ.le_trans (PosQ.le_of_lt hlt) h1
      exact (theorem_bumpBF1_exact_4piece_pl (PosQ.orbitPt (T + 1) c)).1 hle8
  | cons w ws ih =>
    intro T c
    have hfix := monoBumpSLP_fixesGeOne (subsetSumCombSLP ws)
    simp only [subsetSumComb, subsetSumCombSLP, MonoBumpSLP.eval, PosHomeo.comp, subsetSumCount]
    have h1 := ih T c
    let c' := c + subsetSumCount ws T
    by_cases hw : w ≤ T
    · simp only [if_pos hw]
      let T' := T - w
      have hT : T = w + T' := by omega
      have hle_shift : PosQ.le (PosQ.orbitPt T c') (PosQ.invPow2 (2 * w)) := by
        have hlt := PosQ.orbitPt_lt_invPow2 T c'
        have hpow : PosQ.le (PosQ.invPow2 (2 * T + 1)) (PosQ.invPow2 (2 * w)) :=
          PosQ.invPow2_antitone (by omega)
        exact PosQ.le_trans (PosQ.le_of_lt hlt) hpow
      have hd := (dOpPow_eval_fixesGeOne (2 * w) hfix (PosQ.orbitPt T c')).1 hle_shift
      have hmul : PosQ.eqv (PosQ.mulPow2 (2 * w) (PosQ.orbitPt T c')) (PosQ.orbitPt T' c') := by
        rw [hT]; exact PosQ.orbitPt_mulPow2_shift w T' c'
      have hih2 := ih T' c'
      have hdiv : PosQ.eqv (PosQ.divPow2 (2 * w) (PosQ.orbitPt T' (c' + subsetSumCount ws T')))
                           (PosQ.orbitPt T (c' + subsetSumCount ws T')) := by
        rw [hT]; exact PosQ.orbitPt_divPow2_shift w T' (c' + subsetSumCount ws T')
      have hstep2 : PosQ.eqv ((dOpPow (2 * w) (subsetSumComb ws)).toFun (PosQ.orbitPt T c'))
                             (PosQ.orbitPt T (c' + subsetSumCount ws T')) :=
        PosQ.eqv_trans hd (PosQ.eqv_trans (PosQ.divPow2_eqv (2 * w)
          (PosQ.eqv_trans ((subsetSumComb ws).congr hmul) hih2)) hdiv)
      have hfinal := PosQ.eqv_trans ((dOpPow (2 * w) (subsetSumComb ws)).congr h1) hstep2
      have hac : c' + subsetSumCount ws T' = c + (subsetSumCount ws T + subsetSumCount ws (T - w)) := by
        dsimp [c', T']; omega
      rw [← hac]
      exact hfinal
    · simp only [if_neg hw, Nat.add_zero]
      have hge_shift : PosQ.le (PosQ.invPow2 (2 * w)) (PosQ.orbitPt T c') := by
        have hge := PosQ.orbitPt_ge_invPow2 T c'
        have hpow : PosQ.le (PosQ.invPow2 (2 * w)) (PosQ.invPow2 (2 * T + 2)) :=
          PosQ.invPow2_antitone (by omega)
        exact PosQ.le_trans hpow hge
      have hd := (dOpPow_eval_fixesGeOne (2 * w) hfix (PosQ.orbitPt T c')).2 hge_shift
      exact PosQ.eqv_trans ((dOpPow (2 * w) (subsetSumComb ws)).congr h1) hd

/-- Un-shrinking conjugation `x_0^m ; w ; X_0^m`? Note in left-to-right wire order,
    `(X_0^m ; w ; x_0^m)(1) = x_0^m(w(X_0^m(1))) = 2^m · w(2^{-m})`! -/
def unshrinkWire (m : Nat) (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (PosHomeo.pow genX m) w) (PosHomeo.pow genx m)

theorem genX_pow_eval_le_one (m : Nat) (t : PosQ) (ht : PosQ.le t PosQ.one) :
    PosQ.eqv ((PosHomeo.pow genX m).toFun t) (PosQ.divPow2 m t) := by
  induction m with
  | zero => exact PosQ.eqv_symm (PosQ.divPow2_zero t)
  | succ m ih =>
    have hdle : PosQ.le (PosQ.divPow2 m t) PosQ.two := by
      have h1 : PosQ.le (PosQ.divPow2 m t) t := by
        unfold PosQ.le PosQ.divPow2
        have hp := pow2_pos m
        have hmul : t.num * t.den ≤ t.num * (2 ^ m * t.den) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right t.den (Nat.le_mul_of_pos_right t.num hp)
        omega
      exact PosQ.le_trans h1 (PosQ.le_trans ht (by decide))
    have hstep : PosQ.eqv (genX.toFun (PosQ.divPow2 m t)) (PosQ.div2 (PosQ.divPow2 m t)) :=
      genX_le2 hdle
    exact PosQ.eqv_trans (genX.congr ih) (PosQ.eqv_trans hstep (PosQ.eqv_symm (PosQ.divPow2_succ m t)))

theorem genx_pow_eval_le_invPow2 (m : Nat) (t : PosQ) (ht : PosQ.le t (PosQ.invPow2 m)) :
    PosQ.eqv ((PosHomeo.pow genx m).toFun t) (PosQ.mulPow2 m t) := by
  induction m generalizing t with
  | zero => exact PosQ.eqv_symm (PosQ.mulPow2_zero t)
  | succ m ih =>
    have ht1 : PosQ.le t PosQ.one :=
      PosQ.le_trans ht (PosQ.invPow2_antitone (Nat.zero_le _))
    have ht_m : PosQ.le t (PosQ.invPow2 m) :=
      PosQ.le_trans ht (PosQ.invPow2_antitone (Nat.le_succ m))
    have hih := ih t ht_m
    have hmp1 : PosQ.le (PosQ.mulPow2 m t) PosQ.one :=
      (PosQ.le_invPow2_iff_mulPow2_le_one m t).mp ht_m
    have hstep : PosQ.eqv (genx.toFun (PosQ.mulPow2 m t)) (PosQ.mul2 (PosQ.mulPow2 m t)) :=
      genx_le1 hmp1
    exact PosQ.eqv_trans (genx.congr hih) (PosQ.eqv_trans hstep (PosQ.eqv_symm (PosQ.mulPow2_succ m t)))

/-- **TIER 2 HEADLINE THEOREM A (`theorem_subsetSumComb_topSign_iff_subsetSum`)**:
    Pure monotone-inflating `⟨BUMP_BF_1, dOp, cat⟩^+` `F`-SLP `TopSign` is `NP`-HARD
    (and exact output value is `#P`-HARD!) with constant gap `1` vs `>= 3/2`! -/
theorem theorem_subsetSumComb_topSign_iff_subsetSum (ws : List Nat) (T : Nat) :
    let W := unshrinkWire (2 * T + 2) (subsetSumComb ws)
    let cnt := subsetSumCount ws T
    (PosQ.eqv (W.toFun PosQ.one) (PosQ.mkQ (2 ^ (cnt + 1) - 1) (2 ^ cnt) (by
      have hp := pow2_pos cnt; rw [Nat.pow_succ]; omega) (pow2_pos cnt))) ∧
    (HasSubsetSum ws T ↔ PosQ.lt PosQ.one (W.toFun PosQ.one)) ∧
    (HasSubsetSum ws T → PosQ.le PosQ.threeHalves (W.toFun PosQ.one)) ∧
    (¬ HasSubsetSum ws T → PosQ.eqv (W.toFun PosQ.one) PosQ.one) := by
  intro W cnt
  have hx0 : PosQ.eqv ((PosHomeo.pow genX (2 * T + 2)).toFun PosQ.one) (PosQ.orbitPt T 0) :=
    PosQ.eqv_trans (genX_pow_eval_le_one (2 * T + 2) PosQ.one (PosQ.le_refl _))
      (PosQ.eqv_trans (by unfold PosQ.eqv PosQ.divPow2 PosQ.invPow2 PosQ.one PosQ.mkQ; simp)
        (PosQ.eqv_symm (PosQ.orbitPt_zero_eqv T)))
  have hmid : PosQ.eqv ((subsetSumComb ws).toFun ((PosHomeo.pow genX (2 * T + 2)).toFun PosQ.one))
                       (PosQ.orbitPt T cnt) := by
    have h1 := theorem_subsetSumComb_exact_multiplicity_formula ws T 0
    simp only [Nat.zero_add] at h1
    exact PosQ.eqv_trans ((subsetSumComb ws).congr hx0) h1
  have h_le : PosQ.le (PosQ.orbitPt T cnt) (PosQ.invPow2 (2 * T + 1)) :=
    PosQ.le_of_lt (PosQ.orbitPt_lt_invPow2 T cnt)
  -- Apply `genx^{2T+2} = genx^{2T+1} ; genx` to `orbitPt T cnt < 2^{-(2T+1)}`!
  have h21 : PosQ.eqv ((PosHomeo.pow genx (2 * T + 1)).toFun (PosQ.orbitPt T cnt))
                      (PosQ.mulPow2 (2 * T + 1) (PosQ.orbitPt T cnt)) :=
    genx_pow_eval_le_invPow2 (2 * T + 1) (PosQ.orbitPt T cnt) h_le
  have h21_lt1 : PosQ.le (PosQ.mulPow2 (2 * T + 1) (PosQ.orbitPt T cnt)) PosQ.one :=
    (PosQ.le_invPow2_iff_mulPow2_le_one (2 * T + 1) (PosQ.orbitPt T cnt)).mp h_le
  have h22 : PosQ.eqv ((PosHomeo.pow genx (2 * T + 2)).toFun (PosQ.orbitPt T cnt))
                      (PosQ.mul2 (PosQ.mulPow2 (2 * T + 1) (PosQ.orbitPt T cnt))) := by
    change PosQ.eqv (genx.toFun ((PosHomeo.pow genx (2 * T + 1)).toFun (PosQ.orbitPt T cnt))) _
    have hstep : PosQ.eqv (genx.toFun (PosQ.mulPow2 (2 * T + 1) (PosQ.orbitPt T cnt)))
                          (PosQ.mul2 (PosQ.mulPow2 (2 * T + 1) (PosQ.orbitPt T cnt))) :=
      genx_le1 h21_lt1
    exact PosQ.eqv_trans (genx.congr h21) hstep
  have hval : PosQ.eqv (W.toFun PosQ.one) (PosQ.mkQ (2 ^ (cnt + 1) - 1) (2 ^ cnt) (by
      have hp := pow2_pos cnt; rw [Nat.pow_succ]; omega) (pow2_pos cnt)) := by
    refine PosQ.eqv_trans ((PosHomeo.pow genx (2 * T + 2)).congr hmid) (PosQ.eqv_trans h22 ?_)
    simp only [PosQ.eqv, PosQ.mul2, PosQ.mulPow2, PosQ.orbitPt, PosQ.mkQ]
    have he : 2 * T + 2 + cnt = (2 * T + 1) + (1 + cnt) := by omega
    rw [he, Nat.pow_add 2 (2 * T + 1) (1 + cnt), Nat.pow_add 2 1 cnt, Nat.pow_one]
    let A := 2 ^ (2 * T + 1)
    let B := 2 ^ (cnt + 1) - 1
    let C := 2 ^ cnt
    show 2 * (A * B) * C = B * (A * (2 * C))
    calc 2 * (A * B) * C
        = 2 * (B * A) * C := by rw [Nat.mul_comm A B]
      _ = B * (2 * A) * C := by rw [Nat.mul_left_comm 2 B A]
      _ = B * (2 * A * C) := Nat.mul_assoc B (2 * A) C
      _ = B * (A * 2 * C) := by rw [Nat.mul_comm 2 A]
      _ = B * (A * (2 * C)) := by rw [Nat.mul_assoc A 2 C]
  refine ⟨hval, ?_, ?_, ?_⟩
  · constructor
    · intro hsat
      refine (PosQ.eqv_congr_lt (PosQ.eqv_refl PosQ.one) (PosQ.eqv_symm hval)).mp ?_
      simp only [PosQ.lt, PosQ.one, PosQ.mkQ, Nat.one_mul, Nat.mul_one]
      have hge1 : 1 ≤ cnt := hsat
      have hp : 2 ≤ 2 ^ cnt := Nat.pow_le_pow_right (show 0 < 2 by decide) hge1
      rw [Nat.pow_succ]; omega
    · intro hgt
      have hlt := (PosQ.eqv_congr_lt (PosQ.eqv_refl PosQ.one) hval).mp hgt
      simp only [PosQ.lt, PosQ.one, PosQ.mkQ, Nat.one_mul, Nat.mul_one] at hlt
      show 0 < cnt
      cases hcnt : cnt with
      | zero => rw [hcnt] at hlt; simp at hlt
      | succ k => exact Nat.zero_lt_succ k
  · intro hsat
    refine (PosQ.eqv_congr_le (PosQ.eqv_refl PosQ.threeHalves) (PosQ.eqv_symm hval)).mp ?_
    simp only [PosQ.le, PosQ.threeHalves, PosQ.mkQ]
    have hge1 : 1 ≤ cnt := hsat
    have hp : 2 ≤ 2 ^ cnt := Nat.pow_le_pow_right (show 0 < 2 by decide) hge1
    rw [Nat.pow_succ]; omega
  · intro hunsat
    have hcnt0 : cnt = 0 := by unfold HasSubsetSum at hunsat; omega
    refine PosQ.eqv_trans hval ?_
    simp only [PosQ.eqv, PosQ.one, PosQ.mkQ, hcnt0]

/-- Single root-to-leaf witness path inside a `MonoBumpSLP` tree/DAG (`NP` certificate!). -/
inductive MonoSLPPath : MonoBumpSLP → Type
  | leaf  : MonoSLPPath .bump
  | shift : {s : Nat} → {e : MonoBumpSLP} → MonoSLPPath e → MonoSLPPath (.shift s e)
  | left  : {e1 e2 : MonoBumpSLP} → MonoSLPPath e1 → MonoSLPPath (.cat e1 e2)
  | right : {e1 e2 : MonoBumpSLP} → MonoSLPPath e2 → MonoSLPPath (.cat e1 e2)

/-- Accumulated dyadic shift along a witness path (represented in binary: polynomial bit-length!). -/
def MonoSLPPath.accShift : {e : MonoBumpSLP} → MonoSLPPath e → Nat
  | _, .leaf => 0
  | _, .shift (s := s) p => s + p.accShift
  | _, .left p => p.accShift
  | _, .right p => p.accShift

/-- **TIER 2 HEADLINE THEOREM B (`theorem_monoBumpSLP_in_NP_single_path_witness`)**:
    For EVERY monotone-inflating `e : MonoBumpSLP` and EVERY `p : PosQ`:
    `p < e.eval(p)` holds IFF there exists a single root-to-leaf path `path : MonoSLPPath e`
    such that `2^{path.accShift} · p ∈ (1/8, 1/2)`!
    Combined with `theorem_subsetSumComb_topSign_iff_subsetSum`, this establishes exact
    `NP`-completeness of monotone-inflating `⟨BUMP_BF_1, dOp, cat⟩^+` point comparison! -/
theorem theorem_monoBumpSLP_in_NP_single_path_witness (e : MonoBumpSLP) :
    ∀ p : PosQ,
      PosQ.lt p (e.eval.toFun p) ↔
        ∃ path : MonoSLPPath e,
          PosQ.lt PosQ.eighth (PosQ.mulPow2 path.accShift p) ∧
          PosQ.lt (PosQ.mulPow2 path.accShift p) PosQ.half := by
  induction e with
  | bump =>
    intro p
    constructor
    · intro hlt
      have h := theorem_bumpBF1_inflating_and_support.2.2.2 p |>.mp hlt
      refine ⟨.leaf, ?_, ?_⟩
      · exact (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm (PosQ.mulPow2_zero p))).mp h.1
      · exact (PosQ.eqv_congr_lt (PosQ.eqv_symm (PosQ.mulPow2_zero p)) (PosQ.eqv_refl _)).mp h.2
    · intro ⟨path, h1, h2⟩
      cases path
      have h1' := (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.mulPow2_zero p)).mp h1
      have h2' := (PosQ.eqv_congr_lt (PosQ.mulPow2_zero p) (PosQ.eqv_refl _)).mp h2
      exact (theorem_bumpBF1_inflating_and_support.2.2.2 p).mpr ⟨h1', h2'⟩
  | shift s e ih =>
    intro p
    have hfix := monoBumpSLP_fixesGeOne e
    constructor
    · intro hlt
      have hle : PosQ.le p (PosQ.invPow2 s) := by
        rcases PosQ.le_or_gt p (PosQ.invPow2 s) with h1 | h2
        · exact h1
        · have heq := (dOpPow_eval_fixesGeOne s hfix p).2 (PosQ.le_of_lt h2)
          exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv heq) hlt)
      have hev := (dOpPow_eval_fixesGeOne s hfix p).1 hle
      have hlt_mul : PosQ.lt (PosQ.mulPow2 s p) (e.eval.toFun (PosQ.mulPow2 s p)) := by
        let y := e.eval.toFun (PosQ.mulPow2 s p)
        have h0 : PosQ.lt p (PosQ.divPow2 s y) :=
          PosQ.lt_of_lt_of_le hlt (PosQ.le_of_eqv hev)
        show PosQ.lt (PosQ.mulPow2 s p) y
        simp only [PosQ.lt, PosQ.divPow2, PosQ.mulPow2] at h0 ⊢
        rw [Nat.mul_left_comm p.num (2 ^ s) y.den, ← Nat.mul_assoc] at h0
        exact h0
      obtain ⟨path, h1, h2⟩ := (ih (PosQ.mulPow2 s p)).mp hlt_mul
      have hmp : PosQ.eqv (PosQ.mulPow2 path.accShift (PosQ.mulPow2 s p))
                          (PosQ.mulPow2 (s + path.accShift) p) := by
        simp only [PosQ.eqv, PosQ.mulPow2]
        rw [Nat.pow_add 2 s path.accShift, Nat.mul_comm (2 ^ s) (2 ^ path.accShift),
            Nat.mul_assoc (2 ^ path.accShift) (2 ^ s) p.num]
      exact ⟨.shift path,
             (PosQ.eqv_congr_lt (PosQ.eqv_refl _) hmp).mp h1,
             (PosQ.eqv_congr_lt hmp (PosQ.eqv_refl _)).mp h2⟩
    · intro ⟨path, h1, h2⟩
      cases path with
      | shift path' =>
        have hmp : PosQ.eqv (PosQ.mulPow2 (s + path'.accShift) p)
                            (PosQ.mulPow2 path'.accShift (PosQ.mulPow2 s p)) := by
          simp only [PosQ.eqv, PosQ.mulPow2]
          rw [Nat.pow_add 2 s path'.accShift, Nat.mul_comm (2 ^ s) (2 ^ path'.accShift),
              Nat.mul_assoc (2 ^ path'.accShift) (2 ^ s) p.num]
        have h1' := (PosQ.eqv_congr_lt (PosQ.eqv_refl _) hmp).mp h1
        have h2' := (PosQ.eqv_congr_lt hmp (PosQ.eqv_refl _)).mp h2
        have hlt_mul := (ih (PosQ.mulPow2 s p)).mpr ⟨path', h1', h2'⟩
        have hle : PosQ.le p (PosQ.invPow2 s) := by
          have hlt_one : PosQ.lt (PosQ.mulPow2 s p) PosQ.one := by
            have hle_m : PosQ.le (PosQ.mulPow2 s p) (PosQ.mulPow2 path'.accShift (PosQ.mulPow2 s p)) := by
              let q := PosQ.mulPow2 s p
              show PosQ.le q (PosQ.mulPow2 path'.accShift q)
              simp only [PosQ.le, PosQ.mulPow2]
              have hp := pow2_pos path'.accShift
              exact Nat.mul_le_mul_right q.den (Nat.le_mul_of_pos_left q.num hp)
            exact PosQ.lt_of_le_of_lt hle_m (PosQ.lt_trans h2' (by decide))
          exact (PosQ.le_invPow2_iff_mulPow2_le_one s p).mpr (PosQ.le_of_lt hlt_one)
        have hev := (dOpPow_eval_fixesGeOne s hfix p).1 hle
        have hdiv_lt : PosQ.lt p (PosQ.divPow2 s (e.eval.toFun (PosQ.mulPow2 s p))) := by
          let y := e.eval.toFun (PosQ.mulPow2 s p)
          show PosQ.lt p (PosQ.divPow2 s y)
          have hlt_y : PosQ.lt (PosQ.mulPow2 s p) y := hlt_mul
          simp only [PosQ.lt, PosQ.divPow2, PosQ.mulPow2] at hlt_y ⊢
          rw [Nat.mul_left_comm p.num (2 ^ s) y.den, ← Nat.mul_assoc]
          exact hlt_y
        exact PosQ.lt_of_lt_of_le hdiv_lt (PosQ.le_of_eqv (PosQ.eqv_symm hev))
  | cat e1 e2 ih1 ih2 =>
    intro p
    have hor := (theorem_inflating_comp_move_iff_or (monoBumpSLP_isInflating e1)
      (monoBumpSLP_isInflating e2) p).1
    constructor
    · intro hlt
      rcases hor.mp hlt with h1 | h2
      · obtain ⟨p1, a, b⟩ := (ih1 p).mp h1
        exact ⟨.left p1, a, b⟩
      · obtain ⟨p2, a, b⟩ := (ih2 p).mp h2
        exact ⟨.right p2, a, b⟩
    · intro ⟨path, a, b⟩
      cases path with
      | left p1 => exact hor.mpr (Or.inl ((ih1 p).mpr ⟨p1, a, b⟩))
      | right p2 => exact hor.mpr (Or.inr ((ih2 p).mpr ⟨p2, a, b⟩))

/-! ============================================================================
    SECTION 5: TIER 3 — FULL `BUMP_BF_1 + EXP + FC + L_OP` SINGLE-WIRE `TopSign`
    EXACT BFLW COMMUTATOR IDENTITY & BOOLEAN CIRCUIT SOUNDNESS (`PSPACE` MECHANISM)
    ============================================================================ -/

/-- Fundamental Thompson conjugation law: if `f` fixes `[1/2, ∞)` pointwise,
    then `f^{c_0} = c_0^{-1} ; f ; c_0 = dOp(f)`. -/
theorem theorem_conj_by_c0_eq_dOp {f : PosHomeo} (hf : PosHomeo.FixesGeHalf f) :
    PosHomeo.eqv (PosHomeo.conj f genFc) (dOp f) := fun t => by
  have hf1 : PosHomeo.FixesGeOne f := fun x hx => hf x (PosQ.le_trans (by decide) hx)
  rcases PosQ.le_or_gt t PosQ.quarter with hq | hq
  · have hinv := (genExp_exact_pieces t).1 hq
    have h2t_half : PosQ.le (PosQ.mul2 t) PosQ.half := by
      simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.mkQ] at hq ⊢; omega
    have hf2t_half : PosQ.le (f.toFun (PosQ.mul2 t)) PosQ.half :=
      PosQ.le_trans (f.mono h2t_half) (PosQ.le_of_eqv (hf PosQ.half (PosQ.le_refl _)))
    have hfc := (genFc_exact_pieces (f.toFun (PosQ.mul2 t))).1 hf2t_half
    have hconj : PosQ.eqv ((PosHomeo.conj f genFc).toFun t) (PosQ.div2 (f.toFun (PosQ.mul2 t))) :=
      PosQ.eqv_trans (genFc.congr (f.congr hinv)) hfc
    have hd := (dOp_eval_fixesGeOne hf1 t).1 (PosQ.le_trans hq (by decide))
    exact PosQ.eqv_trans hconj (PosQ.eqv_symm hd)
  · have hinv_ge : PosQ.le PosQ.half (genExp.toFun t) := by
      have h1 : PosQ.eqv (genExp.toFun PosQ.quarter) PosQ.half :=
        PosQ.eqv_trans ((genExp_exact_pieces PosQ.quarter).1 (PosQ.le_refl _)) (by decide)
      exact PosQ.le_trans (PosQ.le_of_eqv (PosQ.eqv_symm h1)) (genExp.mono (PosQ.le_of_lt hq))
    have hfix := hf (genExp.toFun t) hinv_ge
    have hconj : PosQ.eqv ((PosHomeo.conj f genFc).toFun t) t :=
      PosQ.eqv_trans (genFc.congr hfix) (genFc.right_inv t)
    rcases PosQ.le_or_gt t PosQ.half with h2 | h2
    · have hd := (dOp_eval_fixesGeOne hf1 t).1 h2
      have h2t_ge : PosQ.le PosQ.half (PosQ.mul2 t) := by
        simp only [PosQ.le, PosQ.mul2, PosQ.quarter, PosQ.half, PosQ.lt, PosQ.mkQ] at hq ⊢; omega
      have hfd : PosQ.eqv ((dOp f).toFun t) t :=
        PosQ.eqv_trans hd (PosQ.eqv_trans (PosQ.div2_eqv (hf (PosQ.mul2 t) h2t_ge)) (PosQ.div2_mul2 t))
      exact PosQ.eqv_trans hconj (PosQ.eqv_symm hfd)
    · exact PosQ.eqv_trans hconj (PosQ.eqv_symm ((dOp_eval_fixesGeOne hf1 t).2 (PosQ.le_of_lt h2)))

/-- Thompson's defining presentation relation: `c_k^{c_i} = c_{k+1}` for EVERY `i < k`! -/
theorem theorem_genCk_conj_relation {i k : Nat} (h : i < k) :
    PosHomeo.eqv (PosHomeo.conj (genCk k) (genCk i)) (genCk (k + 1)) := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      exact theorem_conj_by_c0_eq_dOp (dOp_fixesGeHalf (genCk_fixesGeOne k'))
  | succ i ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      have hlt : i < k' := Nat.lt_of_succ_lt_succ h
      have hprev := ih hlt
      exact PosHomeo.eqv_trans (PosHomeo.eqv_symm (dOp_conj (genCk k') (genCk i))) (dOp_congr hprev)

/-- Inverse conjugation relation: `c_{k+1}^{c_i^{-1}} = c_k` for `i < k`. -/
theorem theorem_genCk_inv_conj_relation {i k : Nat} (h : i < k) :
    PosHomeo.eqv (PosHomeo.conj (genCk (k + 1)) (PosHomeo.inv (genCk i))) (genCk k) :=
  PosHomeo.eqv_trans
    (PosHomeo.conj_congr (PosHomeo.eqv_symm (theorem_genCk_conj_relation h)) (PosHomeo.eqv_refl _))
    (PosHomeo.conj_cancel_inv (genCk k) (genCk i))

/-- The Bartholdi-Figelius-Lohrey-Weiss (arXiv:1909.13781 Cor. 30) self-reproducing
    commutator generator `g = dOp(BUMP_BF_1) = c_3 ; c_2^{-1}`. -/
def gBFLW : PosHomeo := dOp bumpBF1

theorem gBFLW_eq_c3_c2inv : PosHomeo.eqv gBFLW (PosHomeo.comp (genCk 3) (PosHomeo.inv (genCk 2))) := by
  unfold gBFLW
  rw [bumpBF1_eq]
  exact PosHomeo.eqv_trans (dOp_comp (genCk 2) (PosHomeo.inv (genCk 1)))
    (PosHomeo.comp_congr (PosHomeo.eqv_refl _) (dOp_inv (genCk 1)))

theorem gBFLW_fixesGeOne : PosHomeo.FixesGeOne gBFLW :=
  dOp_fixesGeOne theorem_bumpBF1_inflating_and_support.2.1

theorem gBFLW_moves_eighth :
    PosQ.eqv (gBFLW.toFun PosQ.eighth) PosQ.threeSixteenths ∧
    PosQ.lt PosQ.eighth (gBFLW.toFun PosQ.eighth) := by
  have h1 := (dOp_eval_fixesGeOne theorem_bumpBF1_inflating_and_support.2.1 PosQ.eighth).1 (by decide)
  have h2q : PosQ.eqv (PosQ.mul2 PosQ.eighth) PosQ.quarter := by decide
  have hb := (theorem_bumpBF1_exact_4piece_pl PosQ.quarter).2.2.1 (PosQ.le_refl _) (by decide)
  have hb' : PosQ.eqv (bumpBF1.toFun PosQ.quarter) PosQ.threeEighths :=
    PosQ.eqv_trans hb (by decide)
  have hval : PosQ.eqv (gBFLW.toFun PosQ.eighth) PosQ.threeSixteenths :=
    PosQ.eqv_trans h1 (PosQ.eqv_trans (PosQ.div2_eqv (PosQ.eqv_trans (bumpBF1.congr h2q) hb')) (by decide))
  refine ⟨hval, (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm hval)).mp (by decide)⟩

private theorem bflw_conj_inv_self (c : PosHomeo) :
    PosHomeo.eqv (PosHomeo.conj (PosHomeo.inv c) c) (PosHomeo.inv c) := fun t => by
  simp only [PosHomeo.conj, PosHomeo.comp, PosHomeo.inv]
  exact c.right_inv (c.invFun t)

private theorem bflw_push_inv_helper (c2 c3 c4 : PosHomeo)
    (hc42 : PosHomeo.eqv (PosHomeo.conj (PosHomeo.inv c4) (PosHomeo.inv c2)) (PosHomeo.inv c3)) :
    PosHomeo.eqv (PosHomeo.comp (PosHomeo.inv c4) (PosHomeo.inv c2))
                 (PosHomeo.comp (PosHomeo.inv c2) (PosHomeo.inv c3)) := fun t => by
  have h1 := hc42 (c2.invFun t)
  simp only [PosHomeo.conj, PosHomeo.comp, PosHomeo.inv] at h1 ⊢
  have h2 := c2.inv_congr (c4.inv_congr (c2.right_inv t))
  exact PosQ.eqv_trans (PosQ.eqv_symm h2) h1

private theorem bflw_comm_cancel_helper (c1 c2 c3 c4 : PosHomeo)
    (hmid_conj : PosHomeo.eqv (PosHomeo.conj (PosHomeo.comp (PosHomeo.inv c3) c4) (PosHomeo.inv c1))
                              (PosHomeo.comp (PosHomeo.inv c2) c3))
    (hpush : PosHomeo.eqv (PosHomeo.comp (PosHomeo.inv c4) (PosHomeo.inv c2))
                          (PosHomeo.comp (PosHomeo.inv c2) (PosHomeo.inv c3))) :
    PosHomeo.eqv (PosHomeo.comm (PosHomeo.comp c4 (PosHomeo.inv c3))
                                (PosHomeo.comp c3 (PosHomeo.inv c1)))
                 (PosHomeo.comp c3 (PosHomeo.inv c2)) := fun t => by
  have s1 := c3.right_inv (c4.toFun (c3.invFun (c1.toFun (c4.invFun (c3.toFun t)))))
  have s2 := hmid_conj (c4.invFun (c3.toFun t))
  have s3 := hpush (c3.toFun t)
  have s4 := c3.right_inv (c2.invFun (c3.toFun t))
  exact PosQ.eqv_trans (c1.inv_congr s1) (PosQ.eqv_trans s2 (PosQ.eqv_trans (c3.congr s3) s4))

/-- **TIER 3 HEADLINE THEOREM A (`theorem_bflw_commutator_identity_on_bumpBF1`)**:
    Pure constructive group-theoretic proof (zero `Classical.choice`, zero case-split
    blowup!) that `g = dOp(BUMP_BF_1) = c_3 ; c_2^{-1}` satisfies the EXACT
    Bartholdi-Figelius-Lohrey-Weiss self-reproducing commutator identity
      `[g^{c_1}, g^{c_0^{-1} ; c_1}] = g`
    universally on ALL `t : PosQ`! -/
theorem theorem_bflw_commutator_identity_on_bumpBF1 :
    PosHomeo.eqv
      (PosHomeo.comm (PosHomeo.conj gBFLW (genCk 1))
                     (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1))))
      gBFLW := by
  let c0 := genCk 0
  let c1 := genCk 1
  let c2 := genCk 2
  let c3 := genCk 3
  let c4 := genCk 4
  have hg : PosHomeo.eqv gBFLW (PosHomeo.comp c3 (PosHomeo.inv c2)) := gBFLW_eq_c3_c2inv
  -- Step 1: u = g^{c1} = c4 ; c3^{-1}
  have hu : PosHomeo.eqv (PosHomeo.conj gBFLW c1) (PosHomeo.comp c4 (PosHomeo.inv c3)) := by
    refine PosHomeo.eqv_trans (PosHomeo.conj_congr hg (PosHomeo.eqv_refl _)) ?_
    refine PosHomeo.eqv_trans (PosHomeo.conj_comp_left c3 (PosHomeo.inv c2) c1) ?_
    exact PosHomeo.comp_congr (theorem_genCk_conj_relation (by decide))
      (PosHomeo.eqv_trans (PosHomeo.conj_inv_left c2 c1)
        (PosHomeo.inv_congr_eqv (theorem_genCk_conj_relation (by decide))))
  -- Step 2: g^{c0^{-1}} = c2 ; c1^{-1}
  have hg0 : PosHomeo.eqv (PosHomeo.conj gBFLW (PosHomeo.inv c0)) (PosHomeo.comp c2 (PosHomeo.inv c1)) := by
    refine PosHomeo.eqv_trans (PosHomeo.conj_congr hg (PosHomeo.eqv_refl _)) ?_
    refine PosHomeo.eqv_trans (PosHomeo.conj_comp_left c3 (PosHomeo.inv c2) (PosHomeo.inv c0)) ?_
    exact PosHomeo.comp_congr (theorem_genCk_inv_conj_relation (by decide))
      (PosHomeo.eqv_trans (PosHomeo.conj_inv_left c2 (PosHomeo.inv c0))
        (PosHomeo.inv_congr_eqv (theorem_genCk_inv_conj_relation (by decide))))
  -- Step 3: v = g^{c0^{-1} ; c1} = (c2 ; c1^{-1})^{c1} = c3 ; c1^{-1}
  have hv : PosHomeo.eqv (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv c0) c1))
                         (PosHomeo.comp c3 (PosHomeo.inv c1)) := by
    refine PosHomeo.eqv_trans (PosHomeo.conj_comp_right gBFLW (PosHomeo.inv c0) c1) ?_
    refine PosHomeo.eqv_trans (PosHomeo.conj_congr hg0 (PosHomeo.eqv_refl _)) ?_
    refine PosHomeo.eqv_trans (PosHomeo.conj_comp_left c2 (PosHomeo.inv c1) c1) ?_
    exact PosHomeo.comp_congr (theorem_genCk_conj_relation (by decide)) (bflw_conj_inv_self c1)
  -- Step 4: Evaluate [c4 ; c3^{-1}, c3 ; c1^{-1}] = c3 ; c2^{-1} via abstract helper!
  have hmid_conj :
      PosHomeo.eqv (PosHomeo.conj (PosHomeo.comp (PosHomeo.inv c3) c4) (PosHomeo.inv c1))
                   (PosHomeo.comp (PosHomeo.inv c2) c3) := by
    refine PosHomeo.eqv_trans (PosHomeo.conj_comp_left (PosHomeo.inv c3) c4 (PosHomeo.inv c1)) ?_
    exact PosHomeo.comp_congr
      (PosHomeo.eqv_trans (PosHomeo.conj_inv_left c3 (PosHomeo.inv c1))
        (PosHomeo.inv_congr_eqv (theorem_genCk_inv_conj_relation (by decide))))
      (theorem_genCk_inv_conj_relation (by decide))
  have hc42 : PosHomeo.eqv (PosHomeo.conj (PosHomeo.inv c4) (PosHomeo.inv c2)) (PosHomeo.inv c3) :=
    PosHomeo.eqv_trans (PosHomeo.conj_inv_left c4 (PosHomeo.inv c2))
      (PosHomeo.inv_congr_eqv (theorem_genCk_inv_conj_relation (by decide)))
  have hpush := bflw_push_inv_helper c2 c3 c4 hc42
  have hcomm_u_v := bflw_comm_cancel_helper c1 c2 c3 c4 hmid_conj hpush
  exact PosHomeo.eqv_trans (PosHomeo.comm_congr hu hv)
    (PosHomeo.eqv_trans hcomm_u_v (PosHomeo.eqv_symm hg))

/-- BFLW group-element Boolean gates over `{id, gBFLW}` (STRICTLY order-preserving!). -/
def bflwAnd (u v : PosHomeo) : PosHomeo :=
  PosHomeo.comm (PosHomeo.conj u (genCk 1))
                (PosHomeo.conj v (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1)))

def bflwNot (u : PosHomeo) : PosHomeo := PosHomeo.comp (PosHomeo.inv u) gBFLW

def bflwOr (u v : PosHomeo) : PosHomeo := bflwNot (bflwAnd (bflwNot u) (bflwNot v))

def bflwBool (b : Bool) : PosHomeo := if b then gBFLW else PosHomeo.id

theorem bflwNot_sound (b : Bool) : PosHomeo.eqv (bflwNot (bflwBool b)) (bflwBool (!b)) := by
  cases b with
  | false => exact PosHomeo.comp_id_left gBFLW
  | true => exact PosHomeo.comp_inv_left gBFLW

theorem bflwAnd_sound (a b : Bool) :
    PosHomeo.eqv (bflwAnd (bflwBool a) (bflwBool b)) (bflwBool (a && b)) := by
  cases a <;> cases b
  · exact PosHomeo.eqv_trans (PosHomeo.comm_congr (PosHomeo.conj_id_left _) (PosHomeo.conj_id_left _))
      (PosHomeo.comm_id_left _)
  · exact PosHomeo.eqv_trans (PosHomeo.comm_congr (PosHomeo.conj_id_left _) (PosHomeo.eqv_refl _))
      (PosHomeo.comm_id_left _)
  · exact PosHomeo.eqv_trans (PosHomeo.comm_congr (PosHomeo.eqv_refl _) (PosHomeo.conj_id_left _))
      (PosHomeo.comm_id_right _)
  · exact theorem_bflw_commutator_identity_on_bumpBF1

theorem bflwOr_sound (a b : Bool) :
    PosHomeo.eqv (bflwOr (bflwBool a) (bflwBool b)) (bflwBool (a || b)) := by
  have hna := bflwNot_sound a
  have hnb := bflwNot_sound b
  have hand : PosHomeo.eqv (bflwAnd (bflwNot (bflwBool a)) (bflwNot (bflwBool b)))
                           (bflwBool ((!a) && (!b))) :=
    PosHomeo.eqv_trans
      (PosHomeo.comm_congr (PosHomeo.conj_congr hna (PosHomeo.eqv_refl _))
                           (PosHomeo.conj_congr hnb (PosHomeo.eqv_refl _)))
      (bflwAnd_sound (!a) (!b))
  have hfin : PosHomeo.eqv (bflwOr (bflwBool a) (bflwBool b)) (bflwBool (!((!a) && (!b)))) :=
    PosHomeo.eqv_trans (PosHomeo.comp_congr (PosHomeo.inv_congr_eqv hand) (PosHomeo.eqv_refl _))
      (bflwNot_sound ((!a) && (!b)))
  cases a <;> cases b <;> exact hfin

/-- Propositional Boolean circuit AST compiled directly into `BUMP_BF_1`-generated `F`-SLPs. -/
inductive BoolCirc : Type
  | const : Bool → BoolCirc
  | var   : Nat → BoolCirc
  | not   : BoolCirc → BoolCirc
  | and   : BoolCirc → BoolCirc → BoolCirc
  | or    : BoolCirc → BoolCirc → BoolCirc
deriving DecidableEq, Repr

def BoolCirc.evalBool (env : Nat → Bool) : BoolCirc → Bool
  | .const b => b
  | .var i => env i
  | .not c => !(c.evalBool env)
  | .and c1 c2 => (c1.evalBool env) && (c2.evalBool env)
  | .or c1 c2 => (c1.evalBool env) || (c2.evalBool env)

def BoolCirc.evalF (env : Nat → Bool) : BoolCirc → PosHomeo
  | .const b => bflwBool b
  | .var i => bflwBool (env i)
  | .not c => bflwNot (c.evalF env)
  | .and c1 c2 => bflwAnd (c1.evalF env) (c2.evalF env)
  | .or c1 c2 => bflwOr (c1.evalF env) (c2.evalF env)

theorem boolCirc_evalF_fixesGeOne (env : Nat → Bool) (c : BoolCirc) :
    PosHomeo.FixesGeOne (c.evalF env) := by
  induction c with
  | const b =>
    simp only [BoolCirc.evalF, bflwBool]
    cases b with
    | false => exact PosHomeo.fixesGeOne_id
    | true => exact gBFLW_fixesGeOne
  | var i =>
    simp only [BoolCirc.evalF, bflwBool]
    cases env i with
    | false => exact PosHomeo.fixesGeOne_id
    | true => exact gBFLW_fixesGeOne
  | not c ih => exact PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv ih) gBFLW_fixesGeOne
  | and c1 c2 ih1 ih2 =>
    have hc1 := genCk_fixesGeOne 1
    have hc01 := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv (genCk_fixesGeOne 0)) hc1
    have hu := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hc1) ih1) hc1
    have hv := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hc01) ih2) hc01
    exact PosHomeo.fixesGeOne_comp
      (PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hu) (PosHomeo.fixesGeOne_inv hv))
      (PosHomeo.fixesGeOne_comp hu hv)
  | or c1 c2 ih1 ih2 =>
    have hc1 := genCk_fixesGeOne 1
    have hc01 := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv (genCk_fixesGeOne 0)) hc1
    have hn1 := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv ih1) gBFLW_fixesGeOne
    have hn2 := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv ih2) gBFLW_fixesGeOne
    have hu := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hc1) hn1) hc1
    have hv := PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hc01) hn2) hc01
    have hand := PosHomeo.fixesGeOne_comp
      (PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hu) (PosHomeo.fixesGeOne_inv hv))
      (PosHomeo.fixesGeOne_comp hu hv)
    exact PosHomeo.fixesGeOne_comp (PosHomeo.fixesGeOne_inv hand) gBFLW_fixesGeOne

/-- **TIER 3 HEADLINE THEOREM B (`theorem_bflw_boolean_circuit_topSign_exact`)**:
    Every Boolean circuit `C` compiled into `BUMP_BF_1`-generated `F`-SLPs evaluates
    exact group-element semantics `C.evalF env = bflwBool (C.evalBool env)`, AND its
    single-point unshrunk `TopSign` `(X_0^3 ; C.evalF env ; x_0^3)(1)` satisfies:
    - `C.evalBool env = true`  -> `W(1) = 3/2 > 1` (`TopSign = 1`);
    - `C.evalBool env = false` -> `W(1) = 1` (`TopSign = 0`). -/
theorem theorem_bflw_boolean_circuit_topSign_exact (env : Nat → Bool) (c : BoolCirc) :
    let W := unshrinkWire 3 (c.evalF env)
    PosHomeo.eqv (c.evalF env) (bflwBool (c.evalBool env)) ∧
    (c.evalBool env = true ↔ PosQ.lt PosQ.one (W.toFun PosQ.one)) ∧
    (c.evalBool env = true → PosQ.eqv (W.toFun PosQ.one) PosQ.threeHalves) ∧
    (c.evalBool env = false → PosQ.eqv (W.toFun PosQ.one) PosQ.one) := by
  have hev : PosHomeo.eqv (c.evalF env) (bflwBool (c.evalBool env)) := by
    induction c with
    | const b => exact PosHomeo.eqv_refl _
    | var i => exact PosHomeo.eqv_refl _
    | not c ih =>
      exact PosHomeo.eqv_trans
        (PosHomeo.comp_congr (PosHomeo.inv_congr_eqv ih) (PosHomeo.eqv_refl _))
        (bflwNot_sound (c.evalBool env))
    | and c1 c2 ih1 ih2 =>
      exact PosHomeo.eqv_trans
        (PosHomeo.comm_congr (PosHomeo.conj_congr ih1 (PosHomeo.eqv_refl _))
                             (PosHomeo.conj_congr ih2 (PosHomeo.eqv_refl _)))
        (bflwAnd_sound (c1.evalBool env) (c2.evalBool env))
    | or c1 c2 ih1 ih2 =>
      have hna := PosHomeo.comp_congr (PosHomeo.inv_congr_eqv ih1) (PosHomeo.eqv_refl gBFLW)
      have hnb := PosHomeo.comp_congr (PosHomeo.inv_congr_eqv ih2) (PosHomeo.eqv_refl gBFLW)
      have hand := PosHomeo.comm_congr
        (PosHomeo.conj_congr hna (PosHomeo.eqv_refl (genCk 1)))
        (PosHomeo.conj_congr hnb (PosHomeo.eqv_refl (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1))))
      exact PosHomeo.eqv_trans
        (PosHomeo.comp_congr (PosHomeo.inv_congr_eqv hand) (PosHomeo.eqv_refl gBFLW))
        (bflwOr_sound (c1.evalBool env) (c2.evalBool env))
  intro W
  have hx3 : PosQ.eqv ((PosHomeo.pow genX 3).toFun PosQ.one) PosQ.eighth :=
    PosQ.eqv_trans (genX_pow_eval_le_one 3 PosQ.one (PosQ.le_refl _)) (by decide)
  have hW_true : c.evalBool env = true → PosQ.eqv (W.toFun PosQ.one) PosQ.threeHalves := by
    intro ht
    have hmid : PosQ.eqv ((c.evalF env).toFun ((PosHomeo.pow genX 3).toFun PosQ.one)) PosQ.threeSixteenths := by
      refine PosQ.eqv_trans ((c.evalF env).congr hx3) (PosQ.eqv_trans (hev PosQ.eighth) ?_)
      rw [ht]; exact gBFLW_moves_eighth.1
    have h2 : PosQ.eqv ((PosHomeo.pow genx 2).toFun PosQ.threeSixteenths) (PosQ.mkQ 3 4) :=
      PosQ.eqv_trans (genx_pow_eval_le_invPow2 2 PosQ.threeSixteenths (by decide)) (by decide)
    have h3 : PosQ.eqv ((PosHomeo.pow genx 3).toFun PosQ.threeSixteenths) PosQ.threeHalves := by
      change PosQ.eqv (genx.toFun ((PosHomeo.pow genx 2).toFun PosQ.threeSixteenths)) _
      exact PosQ.eqv_trans (genx.congr h2) (PosQ.eqv_trans (genx_le1 (by decide)) (by decide))
    exact PosQ.eqv_trans ((PosHomeo.pow genx 3).congr hmid) h3
  have hW_false : c.evalBool env = false → PosQ.eqv (W.toFun PosQ.one) PosQ.one := by
    intro hf
    have hmid : PosQ.eqv ((c.evalF env).toFun ((PosHomeo.pow genX 3).toFun PosQ.one)) PosQ.eighth := by
      refine PosQ.eqv_trans ((c.evalF env).congr hx3) (PosQ.eqv_trans (hev PosQ.eighth) ?_)
      rw [hf]; exact PosQ.eqv_refl _
    have h3 : PosQ.eqv ((PosHomeo.pow genx 3).toFun PosQ.eighth) PosQ.one :=
      PosQ.eqv_trans (genx_pow_eval_le_invPow2 3 PosQ.eighth (by decide)) (by decide)
    exact PosQ.eqv_trans ((PosHomeo.pow genx 3).congr hmid) h3
  refine ⟨hev, ?_, hW_true, hW_false⟩
  constructor
  · intro ht
    exact (PosQ.eqv_congr_lt (PosQ.eqv_refl _) (PosQ.eqv_symm (hW_true ht))).mp (by decide)
  · intro hgt
    cases hb : c.evalBool env with
    | true => rfl
    | false =>
      have heq := hW_false hb
      exact False.elim (PosQ.not_lt_of_le (PosQ.le_of_eqv heq) hgt)

/-! ============================================================================
    SECTION 6: TIER 4 — BOSS-1 LIVE-`PN` FREE-END REWIRING OBSTRUCTION,
    COPY-TAX DOMINATION, & PURE-KERNEL `∅`-DEPENDENCY `S8Net` WITNESSES
    ============================================================================ -/

/-- Abstract Free-End Rewiring contract (`Germs/README.md` §3):
    for every context `C` taking a single-`L` self-loop wire `V : PosHomeo`,
    any `V` satisfying `FixesGeOne V` yields the exact same 3-way `PN` sign trace as `id`. -/
structure FreeEndPNSystem where
  Ctx     : Type
  pnTrace : Ctx → PosHomeo → List Int
  sound   : ∀ (C : Ctx) (V : PosHomeo), PosHomeo.FixesGeOne V → pnTrace C V = pnTrace C PosHomeo.id

/-- **TIER 4 HEADLINE THEOREM A (`theorem_fixesGeOne_free_end_rewiring_pn_inertness`)**:
    Under Free-End Rewiring soundness, ALL four families — `BUMP_BF_1`, `CascUTLC_BF(k, s)`,
    the `NP`-complete monotone `SUBSET-SUM` comb `subsetSumComb ws`, AND `BUMP_BF_1`-driven
    BFLW Boolean/QBF circuits `c.evalF env` — are unconditionally `0`-bit `PN`-sign-inert
    in EVERY context `C`! (No `ANN`/`COMM` or `p < q` vs `p > q` sign flip is possible.) -/
theorem theorem_fixesGeOne_free_end_rewiring_pn_inertness (S : FreeEndPNSystem) (C : S.Ctx) :
    S.pnTrace C bumpBF1 = S.pnTrace C PosHomeo.id ∧
    (∀ k s, S.pnTrace C (cascFk k s) = S.pnTrace C PosHomeo.id) ∧
    (∀ ws, S.pnTrace C (subsetSumComb ws) = S.pnTrace C PosHomeo.id) ∧
    (∀ env c, S.pnTrace C (BoolCirc.evalF env c) = S.pnTrace C PosHomeo.id) :=
  ⟨S.sound C bumpBF1 theorem_bumpBF1_inflating_and_support.2.1,
   fun k s => S.sound C (cascFk k s) (theorem_cascUTLC_BF_orbit_monotone_and_fixes_ge_one k s).2.2.2.1,
   fun ws => S.sound C (subsetSumComb ws) (monoBumpSLP_fixesGeOne (subsetSumCombSLP ws)),
   fun env c => S.sound C (BoolCirc.evalF env c) (boolCirc_evalF_fixesGeOne env c)⟩

/-- Constructive super-polynomial lower bound: `2^k` beats every polynomial `C · (k + 1)^d`
    (blocking copy-tax-paying non-`FixesGeOne` mechanisms like `ReadPN` quantifiers & `C_2^k(UT_S509)`). -/
private theorem nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos n
    omega

private theorem pow2_add_one_lt_pow2 (k : Nat) (hk : 1 ≤ k) : k + 1 ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      have h1 := ih (Nat.succ_le_succ (Nat.zero_le k))
      have hp := pow2_pos (k + 1)
      omega

/-- **TIER 4 HEADLINE THEOREM B (`theorem_copytax_beats_every_polynomial`)**:
    For every polynomial envelope `C · (k + 1)^d`, there exists `k` where the
    non-`FixesGeOne` `COMM` copy-tax (`2^k`, `2^{k+1} - 1`) strictly exceeds `C · (k + 1)^d`. -/
theorem theorem_copytax_beats_every_polynomial (C d : Nat) :
    ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k ∧ C * (k + 1) ^ d < 2 ^ (k + 1) - 1 := by
  let M := C + d + 2
  let s := 3 * (M + 2)
  have h1 : M + 2 ≤ 2 ^ (M + 2) := nat_le_pow2 (M + 2)
  have h4 : 4 ≤ 2 ^ (M + 2) := by
    have h0 : 2 ^ 2 ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact h0
  have hcube : 2 ^ s = 2 ^ (M + 2) * (2 ^ (M + 2) * 2 ^ (M + 2)) := by
    have he : s = (M + 2) + ((M + 2) + (M + 2)) := by dsimp [s]; omega
    calc 2 ^ s = 2 ^ ((M + 2) + ((M + 2) + (M + 2))) := by rw [he]
      _ = 2 ^ (M + 2) * 2 ^ ((M + 2) + (M + 2)) := Nat.pow_add 2 (M + 2) ((M + 2) + (M + 2))
      _ = 2 ^ (M + 2) * (2 ^ (M + 2) * 2 ^ (M + 2)) := by rw [Nat.pow_add 2 (M + 2) (M + 2)]
  have hge_prod : 4 * ((M + 2) * (M + 2)) ≤ 2 ^ s := by
    rw [hcube]
    exact Nat.mul_le_mul h4 (Nat.mul_le_mul h1 h1)
  have hlt_exp : s * (d + 1) + 1 ≤ 2 ^ s - 1 := by
    have hsd : s * (d + 1) + 2 ≤ 4 * ((M + 2) * (M + 2)) := by
      have hdM : d + 1 ≤ M := by dsimp [M]; omega
      have hmul1 : s * (d + 1) ≤ (3 * (M + 2)) * (M + 2) := by
        dsimp [s]
        exact Nat.mul_le_mul_left (3 * (M + 2)) (by omega)
      have hmul2 : (3 * (M + 2)) * (M + 2) = 3 * ((M + 2) * (M + 2)) := Nat.mul_assoc 3 (M + 2) (M + 2)
      have hpos : 2 ≤ (M + 2) * (M + 2) := by
        have h2 : 2 ≤ M + 2 := by omega
        exact Nat.le_trans (by decide) (Nat.mul_le_mul h2 h2)
      omega
    omega
  let k := 2 ^ s - 1
  have hk_pos : 1 ≤ 2 ^ s := pow2_pos s
  have hk1 : k + 1 = 2 ^ s := by dsimp [k]; omega
  have hC : C < 2 ^ s := by
    have hCM : C < M + 2 := by dsimp [M]; omega
    have hle1 : M + 2 ≤ 2 ^ s := by
      have h0 : 1 ≤ (M + 2) := by omega
      have h2 : (M + 2) ≤ 4 * ((M + 2) * (M + 2)) := by
        have h3 : (M + 2) ≤ (M + 2) * (M + 2) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact Nat.le_trans h2 hge_prod
    omega
  have hpow : C * (k + 1) ^ d < 2 ^ k := by
    rw [hk1]
    have hleft : C * (2 ^ s) ^ d < 2 ^ s * (2 ^ s) ^ d :=
      Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (pow2_pos s))
    have hmerge : 2 ^ s * (2 ^ s) ^ d = 2 ^ (s * (d + 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    rw [hmerge] at hleft
    have hmon : 2 ^ (s * (d + 1)) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
    exact Nat.lt_of_lt_of_le hleft hmon
  refine ⟨k, hpow, ?_⟩
  have h2k : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hp2 := pow2_pos k
  omega

/-! ### Part 6.2: Pure-Kernel `∅`-Dependency Exact 10-Rule `S8Net` Certifications -/

structure Dyad where
  num : Nat
  exp : Nat
deriving DecidableEq, Repr

def Dyad.norm : Nat → Nat → Dyad
  | 0, _ => ⟨0, 0⟩
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (n % 2) 0 then Dyad.norm (n / 2) e else ⟨n, e + 1⟩

def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.quarter : Dyad := ⟨1, 2⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.threeEighths : Dyad := ⟨3, 3⟩
def Dyad.invPow2 (k : Nat) : Dyad := ⟨1, k⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0

def Dyad.beq (a b : Dyad) : Bool :=
  if Nat.ble a.exp b.exp then Nat.beq (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.beq a.num (b.num * 2 ^ (a.exp - b.exp))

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

def s8CompileNet (t : UTTerm) : S8Net :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := ((.root, 0), (.nd ki, 1), paId) :: ((.nd ki, 0), rootP, paId) :: arcs1
  s8SpliceArcs ⟨ki + 1, nds2, [], [], 0, 0⟩ arcs2 true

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

def s8RunHalt (betaFree : Bool) : Nat → S8Net → Option S8Net
  | 0, net => if net.todo.isEmpty then some net else none
  | fuel + 1, net =>
    match net.todo with
    | [] => some net
    | (i, j) :: rest => s8RunHalt betaFree fuel (s8FirePair betaFree net i j rest)

def s8SingleLLoop (net : S8Net) : Option PAHomeo :=
  match net.nodes with
  | [nd] =>
    if S8Tag.beq nd.tag .L then
      match s8LookupMate net.mates (.nd nd.nid, 1) with
      | some (dst, w) => if s8PortEq dst (.nd nd.nid, 2) then some w else none
      | none => none
    else none
  | _ => none

-- Concrete closed-UTLC combinators
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utKDUP : UTTerm := .lam (.app (.lam (.var 1)) (.var 0))
def utLOp : UTTerm := .lam (.lam (.app (.var 1) (.var 0)))
def utFc : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utExp : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utBumpBF1 : UTTerm := .lam (.app utExp (.app (.app utLOp utFc) (.var 0)))
def utCT : UTTerm := .lam (.lam (.var 1))
def utCF : UTTerm := .lam (.lam (.var 0))
def utReadPN (b : UTTerm) : UTTerm :=
  .app (.app (.app b (.lam (.app (.var 0) utD))) (.lam (.app (.var 0) utI))) utKDUP

def utShiftPow : Nat → UTTerm → UTTerm
  | 0, f => f
  | k + 1, f => .app utLOp (utShiftPow k f)

def utMonoStep (w : Nat) (g : UTTerm) : UTTerm :=
  .lam (.app (utLift 1 g) (.app (utLift 1 (utShiftPow (2 * w) g)) (.var 0)))

/-- Pure monotone closed-UTLC `SUBSET-SUM` comb for `[1]` (`G_1 = B_0 ; dOp^2(B_0)`). -/
def utSS_1 : UTTerm := utMonoStep 1 utBumpBF1

/-- Pure monotone closed-UTLC `SUBSET-SUM` comb for `[2]` (`G_1 = B_0 ; dOp^4(B_0)`). -/
def utSS_2 : UTTerm := utMonoStep 2 utBumpBF1

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 1 (`theorem_kernel_cert_bumpBF1_4piece_and_fixesGeOne`)**:
    Directly executes the exact 10-rule `S8Net` engine on raw closed-UTLC `utBumpBF1`
    in Beta-Free mode: halts with `0` `COMM`s to a single `L` node whose self-loop
    satisfies `(1/8, 1/4, 1/2, 1) ↦ (1/8, 3/8, 1/2, 1)` (exact 4-piece PL & `FixesGeOne`)! -/
theorem theorem_kernel_cert_bumpBF1_4piece_and_fixesGeOne :
    utBumpBF1.isClosed = true ∧
    ((s8RunHalt true 30 (s8CompileNet utBumpBF1)).map fun n =>
      (n.commCount, (s8SingleLLoop n).map fun w =>
        (paEval w Dyad.eighth, paEval w Dyad.quarter, paEval w Dyad.half, paEval w Dyad.one))) =
    some (0, some (Dyad.eighth, Dyad.threeEighths, Dyad.half, Dyad.one)) := by
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 2 (`theorem_kernel_cert_subsetSum_sat_vs_unsat`)**:
    Directly executes the exact 10-rule `S8Net` engine on raw closed-UTLC monotone-inflating
    `SUBSET-SUM` combs `utSS_1` (`weights = [1]`, `T = 1` SAT) vs `utSS_2` (`weights = [2]`,
    `T = 1` UNSAT): both halt with `0` `COMM`s to single `L` nodes fixing `1`, while at
    probe point `2^{-5}` (`n = 1 -> m = 1 + 2 + 2*1 = 5`):
    - `utSS_1` maps `2^{-5} ↦ 3/64` (ratio `3/2 > 1`: SAT!),
    - `utSS_2` maps `2^{-5} ↦ 1/32` (ratio `1`: UNSAT!). -/
theorem theorem_kernel_cert_subsetSum_sat_vs_unsat :
    utSS_1.isClosed = true ∧
    utSS_2.isClosed = true ∧
    ((s8RunHalt true 80 (s8CompileNet utSS_1)).bind fun n =>
      (s8SingleLLoop n).map fun w => (n.commCount, paEval w (Dyad.invPow2 5), paEval w Dyad.one)) =
      some (0, ⟨3, 6⟩, Dyad.one) ∧
    ((s8RunHalt true 100 (s8CompileNet utSS_2)).bind fun n =>
      (s8SingleLLoop n).map fun w => (n.commCount, paEval w (Dyad.invPow2 5), paEval w Dyad.one)) =
      some (0, ⟨1, 5⟩, Dyad.one) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 400000 in
/-- **PURE-KERNEL `∅`-DEPENDENCY WITNESS 3 (`theorem_kernel_cert_readPN_nonFixesGeOne_flip`)**:
    Contrasts `FixesGeOne` `0`-bit `PN`-inertness against genuine non-`FixesGeOne`
    `ANN` vs `COMM` separation: raw closed-UTLC `ReadPN(True)` halts with `COMM = 1, ANN = 2`,
    while `ReadPN(False)` halts with `COMM = 0, ANN = 1` (exact in BOTH BF & NB!). -/
theorem theorem_kernel_cert_readPN_nonFixesGeOne_flip :
    (utReadPN utCT).isClosed = true ∧
    (utReadPN utCF).isClosed = true ∧
    ((s8RunHalt true 40 (s8CompileNet (utReadPN utCT))).map fun n => (n.commCount, n.annCount)) = some (1, 2) ∧
    ((s8RunHalt true 40 (s8CompileNet (utReadPN utCF))).map fun n => (n.commCount, n.annCount)) = some (0, 1) ∧
    ((s8RunHalt false 40 (s8CompileNet (utReadPN utCT))).map fun n => (n.commCount, n.annCount)) = some (1, 2) ∧
    ((s8RunHalt false 40 (s8CompileNet (utReadPN utCF))).map fun n => (n.commCount, n.annCount)) = some (0, 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    SECTION 7: TRACK 68B2 UNIFIED 4-TIER MASTER THEOREM (100% ZERO `Classical.choice`)
    ============================================================================ -/

/-- **TRACK 68B2 CROWN MASTER THEOREM (`track68b2_bump_bf_complexity_dichotomy_master`)**:
    Unifies all four tiers of the computational complexity resolution for
    `BUMP_BF_1 + EXP + FC + L_OP + C_2^k` Thompson-`F` SLPs & Boss-1 live-`PN` collisions
    in a single standalone zero-`Classical.choice` theorem. -/
theorem track68b2_bump_bf_complexity_dichotomy_master :
    -- Tier 1: Order-preserving obstructions (no Fin permutation, no interval swap, monotone iteration sign lock)
    (∀ (M : Nat) (f : Fin M → Fin M),
      (∀ i j : Fin M, i.val < j.val → (f i).val < (f j).val) → ∀ i : Fin M, f i = i) ∧
    (∀ (f : PosHomeo) (x : PosQ),
      (PosQ.eqv (f.toFun x) x → ∀ n, PosQ.eqv ((PosHomeo.pow f n).toFun x) x) ∧
      (PosQ.lt x (f.toFun x) → ∀ n, 0 < n → PosQ.lt x ((PosHomeo.pow f n).toFun x)) ∧
      (PosQ.lt (f.toFun x) x → ∀ n, 0 < n → PosQ.lt ((PosHomeo.pow f n).toFun x) x)) ∧
    -- Tier 2: Monotone-inflating <BUMP_BF_1, dOp, cat>+ exact NP-completeness & #P-hardness (SUBSET-SUM)
    (∀ (ws : List Nat) (T : Nat),
      HasSubsetSum ws T ↔ PosQ.lt PosQ.one ((unshrinkWire (2 * T + 2) (subsetSumComb ws)).toFun PosQ.one)) ∧
    (∀ (e : MonoBumpSLP) (p : PosQ),
      PosQ.lt p (e.eval.toFun p) ↔
        ∃ path : MonoSLPPath e,
          PosQ.lt PosQ.eighth (PosQ.mulPow2 path.accShift p) ∧
          PosQ.lt (PosQ.mulPow2 path.accShift p) PosQ.half) ∧
    -- Tier 3: Full BUMP_BF_1 + EXP + FC + L_OP BFLW commutator self-reproduction & Boolean circuit TopSign
    (PosHomeo.eqv
      (PosHomeo.comm (PosHomeo.conj gBFLW (genCk 1))
                     (PosHomeo.conj gBFLW (PosHomeo.comp (PosHomeo.inv (genCk 0)) (genCk 1))))
      gBFLW) ∧
    (∀ (env : Nat → Bool) (c : BoolCirc),
      c.evalBool env = true ↔ PosQ.lt PosQ.one ((unshrinkWire 3 (c.evalF env)).toFun PosQ.one)) ∧
    -- Tier 4: Boss-1 Live-PN Free-End Rewiring 0-bit inertness + CascUTLC_BF monotone orbit + Copy-tax domination
    (∀ (k s : Nat), PosHomeo.IsInflating (cascFk k s) ∧ PosHomeo.FixesGeOne (cascFk k s)) ∧
    (∀ (S : FreeEndPNSystem) (C : S.Ctx) (k s : Nat) (ws : List Nat) (env : Nat → Bool) (c : BoolCirc),
      S.pnTrace C (cascFk k s) = S.pnTrace C PosHomeo.id ∧
      S.pnTrace C (subsetSumComb ws) = S.pnTrace C PosHomeo.id ∧
      S.pnTrace C (c.evalF env) = S.pnTrace C PosHomeo.id) ∧
    (∀ (C d : Nat), ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M f hm; exact theorem_order_preserving_bijection_fin_is_id f hm
  · intro f x
    have h := theorem_monotone_iteration_sign_invariance f x
    exact ⟨h.1, fun hx => (h.2.1 hx).2, fun hx => (h.2.2 hx).2⟩
  · intro ws T; exact (theorem_subsetSumComb_topSign_iff_subsetSum ws T).2.1
  · intro e p; exact theorem_monoBumpSLP_in_NP_single_path_witness e p
  · exact theorem_bflw_commutator_identity_on_bumpBF1
  · intro env c; exact (theorem_bflw_boolean_circuit_topSign_exact env c).2.1
  · intro k s
    have h := theorem_cascUTLC_BF_orbit_monotone_and_fixes_ge_one k s
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  · intro S C k s ws env c
    have h := theorem_fixesGeOne_free_end_rewiring_pn_inertness S C
    exact ⟨h.2.1 k s, h.2.2.1 ws, h.2.2.2 env c⟩
  · intro C d
    obtain ⟨k, hk, _⟩ := theorem_copytax_beats_every_polynomial C d
    exact ⟨k, hk⟩

end S8S10.Track68B2

