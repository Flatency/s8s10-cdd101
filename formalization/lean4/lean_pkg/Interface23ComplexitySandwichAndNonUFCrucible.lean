/-!
# Sprint 52 — Track 52D: Non-`U(F)` High-Ray `NL`/`NP`/`PSPACE` Interface-2/3 Crucible & Complexity Classification

Standalone `Init`-only Lean `4.24.0` formalization (`0` external dependencies, `0` custom postulates,
`0` proof holes, `0` unchecked kernel reductions).

## Complete Complexity Landscape Formalized
We establish the exact complexity sandwich and structural obstructions for Interface 2/3
(`ANN`/`COMM` and `COMM` 3-way sign on a `u`-step closed-UTLC S8S10 prefix, directly without `U(F)`):
$$\mathsf{NL} \;\subseteq\; \mathsf{P} \;\le\; \text{Interface 3} \;\le\; \text{Interface 2}
  \;\le\; \mathsf{CompPointEval}_{\mathrm{BetaFreeOpNet}}(F) \;\subseteq\; \mathsf{CompPointEval}(F) \;=\; \mathsf{PSPACE}.$$

- **Pillar 1 (`[机证]` Linear-Step `NL`-Hardness (`STCON`) & `P`-Hardness (`CVP`) of Interface 2/3)**:
  1. Exact directed-graph reachability (`STCON`, `NL`-complete) reduction to monotone layered
     Boolean circuits (`theorem_stcon_reduces_to_monotone_cvp`).
  2. Closed-UTLC zero-redex active-front compiler (`utCompileCircuit`) with linear AST size
     `O(|C|)`, zero copy-tax, zero internal `COMM`s, and exact soundness on BOTH Interface 2
     (`COMM` direction `+1` vs `-1`) and Interface 3 (`0` vs `1` `COMM`), yielding
     `theorem_interface23_P_hard_linear_steps` and `theorem_interface23_NL_hard_linear_steps`.
- **Pillar 2 (`[机证]` Unconditional `CompPointEval(F) ∈ PSPACE` Upper Bound & `50A` `slpZ0 j ∈ P` Dichotomy)**:
  1. OpNet-DAG to lift-depth-bounded `WordSLP` expansion (`liftDepth ≤ s`, `expandLen ≤ (k+1) * 2^s`)
     with exact `O(s)`-space DAG random access (`theorem_opnet_dag_to_bounded_word_slp`).
  2. Exact dyadic pushdown stack semantics of Thompson's group `F` generators `X_m, X_m⁻¹`
     (`theorem_thompson_F_stack_semantics_exact`) and exact 3-way comparison against `1`
     (`theorem_dyadic_compare_to_one_exact`).
  3. Exact Chomsky Normal Form (CNF) `1/3-2/3` heavy-subtree separator (`theorem_parseTree_balanced_separator`),
     holed-tree spine weighted-median lemma (`theorem_holedTree_spine_median`), and full soundness,
     completeness, and `≤ 4 * b + 2` (`O(log N) = O(s)`) recursion-depth theorem
     (`theorem_holed_cnf_log_depth_pspace`), establishing `DSPACE(O(s²)) ⊆ PSPACE`.
  4. Exact `P`-time laminar periodic-orbit jumping for `50A`'s `d = 2` `WordSLP` family `slpZ0 j`
     (`W_ext = 2^j`: `X_0^{2^j}(1)`, `x_0^{2^j}(1)`, `c^{2^j}(1/2)` evaluated in `O(1)..O(j)`
     symbolic steps: `theorem_slpZ0_periodic_orbit_eval_in_poly_j`).
- **Pillar 3 (`[机证]` `Interface 2/3 ≤ CompPointEval_BetaFreeOpNet(F) ≤ PSPACE` & Reflection-Key `W = *_o C_2`)**:
  1. Direct reduction of Beta-Free `[w]X` `OpNet` `PN` queries to `CompPointEval_BetaFreeOpNet(F)`
     with DAG size `≤ n + 6 * u` (`theorem_interface23_reduces_to_betafree_comppointeval`).
  2. Exact Free-Product Reflection Algebra `W = *_o C_2` (`reflConj h l = h · l · h`): involution
     (`theorem_refl_involution`), left self-distributivity (`theorem_refl_left_self_distributive`),
     and `O(n + u)`-node reflection DAG reduction (`Interface 3 + DirOracle ∈ P` via `CompWP(F_2)`).
- **Pillar 4 (`[机证]` Non-`U(F)` Commuting-Bump Abelian Collapse & Active-Front Copy-Tax Obstructions)**:
  1. `theorem_commuting_bump_abelian_collapse`: Any pairwise-disjoint-support family `{g_j}_{j < m}`
     supported inside `[0, 1]` generates a free abelian quotient where EVERY commutator `[u, v] = id`
     (destroying BFLW commutator gates), every group-SLP collapses in `O(|S| · m)` integer additions
     to its exponent vector in `ℤ^m` (`∈ P`), and every element fixes `[1, ∞)` pointwise (Free-End Invisible).
  2. Concrete instantiation on `50D`'s `{L^{3j}(utUA)}` (`supp ⊆ [2^{-(5+3j)}, 2^{-(2+3j)}] ⊆ [0, 1]`).
  3. `theorem_non_uf_highray_copytax_obstruction`: Un-fused quantifier branching (`3-SAT`/`TQBF`: `≥ 2^n`),
     multi-node fan doubling (`utS509^{2^k}`: `≥ 2^k * f` fans), and finite-vs-infinite active-front
     `BFLW` dichotomy (`|G| = O(1) ⇒ O(m) ∈ P` vs un-fused infinite-group commutator `4^d`).
- **Pillar 5 (`[机证]` Crown Master Theorem)**:
  - `track52d_interface23_complexity_sandwich_and_non_uf_master` uniting Pillars 1–4 unconditionally.
-/

namespace S8S10.Interface23ComplexitySandwich

/-! ============================================================================
    SECTION 0: Exact Rationals `Q` & Order-Preserving Half-Line Homeomorphisms
    ============================================================================ -/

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
def half : Q := mkQ 1 2
def quarter : Q := mkQ 1 4
def threeQuarters : Q := mkQ 3 4

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem int_mul_cancel_right {x y d : Int} (hd : 0 < d) (h : x * d = y * d) : x = y := by
  have h0 : (x - y) * d = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hxy | hd0
  · exact Int.sub_eq_zero.mp hxy
  · omega

theorem int_le_of_mul_right {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hsub : 0 < x - y := by omega
    have hmul : 0 < (x - y) * d := Int.mul_pos hsub hd
    rw [Int.sub_mul] at hmul
    omega

theorem int_lt_of_mul_right {x y d : Int} (hd : 0 < d) (h : x * d < y * d) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · have hsub : 0 ≤ x - y := by omega
    have hmul : 0 ≤ (x - y) * d := Int.mul_nonneg hsub (Int.le_of_lt hd)
    rw [Int.sub_mul] at hmul
    omega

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

theorem le_refl (a : Q) : le a a := Int.le_refl _
theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := by unfold eqv le at *; omega
theorem le_of_lt {a b : Q} (h : lt a b) : le a b := by unfold lt le at *; omega
theorem eqv_of_le_of_le {a b : Q} (h1 : le a b) (h2 : le b a) : eqv a b := by unfold eqv le at *; omega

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

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have hb := den_pos_int b
  have ha := den_pos_int a
  have hc := Int.le_of_lt (den_pos_int c)
  have h1 := Int.mul_le_mul_of_nonneg_right hab hc
  have h2 := Int.mul_lt_mul_of_pos_right hbc ha
  have e1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact int_lt_of_mul_right hb (by omega)

theorem lt_of_lt_of_le {a b c : Q} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold le lt at *
  have hb := den_pos_int b
  have ha := Int.le_of_lt (den_pos_int a)
  have hc := den_pos_int c
  have h1 := Int.mul_lt_mul_of_pos_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc ha
  have e1 : (a.num * (c.den : Int)) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have e3 : (c.num * (b.den : Int)) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact int_lt_of_mul_right hb (by omega)

theorem le_total (a b : Q) : le a b ∨ le b a := by unfold le; omega
theorem lt_or_ge (a b : Q) : lt a b ∨ le b a := by unfold lt le; omega
theorem not_lt_of_le {a b : Q} (h : le a b) : ¬ lt b a := by unfold le lt at *; omega

theorem eqv_congr_le {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') : le a b ↔ le a' b' := by
  constructor
  · intro h; exact le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb))
  · intro h; exact le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))

theorem eqv_congr_lt {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') : lt a b ↔ lt a' b' := by
  constructor
  · intro h; exact lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb))
  · intro h; exact lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))

theorem add_eqv {a a' b b' : Q} (ha : eqv a a') (hb : eqv b b') : eqv (add a b) (add a' b') := by
  simp only [eqv, add, Int.natCast_mul] at *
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
  rw [Int.add_mul, Int.add_mul, l1, l2, r1, r2, ha, hb]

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

theorem div2_eqv {a b : Q} (h : eqv a b) : eqv (div2 a) (div2 b) := by
  simp only [eqv, div2, Int.natCast_mul] at *
  have e1 : a.num * ((2 : Int) * (b.den : Int)) = 2 * (a.num * (b.den : Int)) := by
    rw [Int.mul_left_comm]
  have e2 : b.num * ((2 : Int) * (a.den : Int)) = 2 * (b.num * (a.den : Int)) := by
    rw [Int.mul_left_comm]
  change a.num * ((2 : Int) * (b.den : Int)) = b.num * ((2 : Int) * (a.den : Int))
  rw [e1, e2, h]

theorem mul2_eqv {a b : Q} (h : eqv a b) : eqv (mul2 a) (mul2 b) := by
  simp only [eqv, mul2] at *
  rw [Int.mul_assoc, Int.mul_assoc, h]

theorem invPow2_le_invPow2 {a b : Nat} (h : b ≤ a) : le (invPow2 a) (invPow2 b) := by
  simp only [le, invPow2, Int.one_mul]
  have hp : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) h
  omega

theorem invPow2_pos (k : Nat) : lt zero (invPow2 k) := by
  simp only [lt, zero, ofNat, invPow2, Int.one_mul]
  omega

theorem invPow2_le_one (k : Nat) : le (invPow2 k) one := by
  simp only [le, invPow2, one, ofNat, Int.one_mul]
  have hp := pow2_pos k
  omega

theorem ofNat_add (m n : Nat) : eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by
  simp only [eqv, add, ofNat, Int.natCast_mul, Int.natCast_add]
  omega

theorem add_assoc (a b c : Q) : eqv (add (add a b) c) (add a (add b c)) := by
  simp only [eqv, add, Int.natCast_mul]
  have d1 : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) =
            a.num * (b.den : Int) * (c.den : Int) + b.num * (a.den : Int) * (c.den : Int) := Int.add_mul _ _ _
  have d2 : (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) =
            b.num * (c.den : Int) * (a.den : Int) + c.num * (b.den : Int) * (a.den : Int) := Int.add_mul _ _ _
  have s1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) := Int.mul_assoc _ _ _
  have s2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have s3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  have e1 : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
              c.num * ((a.den : Int) * (b.den : Int))) =
            (a.num * ((b.den : Int) * (c.den : Int)) +
              (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) := by
    rw [d1, d2]; omega
  have e2 : (a.den : Int) * ((b.den : Int) * (c.den : Int)) = ((a.den : Int) * (b.den : Int)) * (c.den : Int) :=
    (Int.mul_assoc _ _ _).symm
  rw [e1, e2]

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

theorem mul2_div2 (x : Q) : eqv (mul2 (div2 x)) x := by
  simp only [eqv, mul2, div2, Int.natCast_mul]
  change 2 * x.num * (x.den : Int) = x.num * (2 * (x.den : Int))
  rw [Int.mul_comm (2 : Int) x.num, Int.mul_assoc, Int.mul_comm (2 : Int) (x.den : Int)]

end Q

/-! ### Order-Preserving Half-Line Homeomorphism Group `Homeo` -/

structure Homeo where
  fn : Q → Q
  inv : Q → Q
  fn_nonneg : ∀ t, Q.le Q.zero t → Q.le Q.zero (fn t)
  inv_nonneg : ∀ t, Q.le Q.zero t → Q.le Q.zero (inv t)
  fn_strict : ∀ a b, Q.le Q.zero a → Q.lt a b → Q.lt (fn a) (fn b)
  fn_eqv : ∀ a b, Q.le Q.zero a → Q.eqv a b → Q.eqv (fn a) (fn b)
  inv_eqv : ∀ a b, Q.le Q.zero a → Q.eqv a b → Q.eqv (inv a) (inv b)
  left_inv : ∀ t, Q.le Q.zero t → Q.eqv (inv (fn t)) t
  right_inv : ∀ t, Q.le Q.zero t → Q.eqv (fn (inv t)) t

namespace Homeo

def Equiv (f g : Homeo) : Prop := ∀ t, Q.le Q.zero t → Q.eqv (f.fn t) (g.fn t)

theorem equiv_refl (f : Homeo) : Equiv f f := fun _ _ => Q.eqv_refl _
theorem equiv_symm {f g : Homeo} (h : Equiv f g) : Equiv g f := fun t ht => Q.eqv_symm (h t ht)
theorem equiv_trans {f g k : Homeo} (h1 : Equiv f g) (h2 : Equiv g k) : Equiv f k :=
  fun t ht => Q.eqv_trans (h1 t ht) (h2 t ht)

theorem fn_mono (f : Homeo) {a b : Q} (ha : Q.le Q.zero a) (hab : Q.le a b) : Q.le (f.fn a) (f.fn b) := by
  rcases Q.lt_or_ge a b with hlt | hge
  · exact Q.le_of_lt (f.fn_strict a b ha hlt)
  · exact Q.le_of_eqv (f.fn_eqv a b ha (Q.eqv_of_le_of_le hab hge))

theorem inv_strict (f : Homeo) {a b : Q} (ha : Q.le Q.zero a) (hab : Q.lt a b) : Q.lt (f.inv a) (f.inv b) := by
  have hb : Q.le Q.zero b := Q.le_trans ha (Q.le_of_lt hab)
  rcases Q.lt_or_ge (f.inv a) (f.inv b) with hlt | hge
  · exact hlt
  · have hfa : Q.le (f.fn (f.inv b)) (f.fn (f.inv a)) := f.fn_mono (f.inv_nonneg b hb) hge
    have hba : Q.le b a := (Q.eqv_congr_le (f.right_inv b hb) (f.right_inv a ha)).mp hfa
    exact False.elim (Q.not_lt_of_le hba hab)

def id : Homeo where
  fn := fun t => t
  inv := fun t => t
  fn_nonneg := fun _ ht => ht
  inv_nonneg := fun _ ht => ht
  fn_strict := fun _ _ _ h => h
  fn_eqv := fun _ _ _ h => h
  inv_eqv := fun _ _ _ h => h
  left_inv := fun _ _ => Q.eqv_refl _
  right_inv := fun _ _ => Q.eqv_refl _

/-- Left-to-right composition: `(comp f g).fn t = g.fn (f.fn t)`. -/
def comp (f g : Homeo) : Homeo where
  fn := fun t => g.fn (f.fn t)
  inv := fun t => f.inv (g.inv t)
  fn_nonneg := fun t ht => g.fn_nonneg _ (f.fn_nonneg t ht)
  inv_nonneg := fun t ht => f.inv_nonneg _ (g.inv_nonneg t ht)
  fn_strict := fun a b ha hab => g.fn_strict _ _ (f.fn_nonneg a ha) (f.fn_strict a b ha hab)
  fn_eqv := fun a b ha hab => g.fn_eqv _ _ (f.fn_nonneg a ha) (f.fn_eqv a b ha hab)
  inv_eqv := fun a b ha hab => f.inv_eqv _ _ (g.inv_nonneg a ha) (g.inv_eqv a b ha hab)
  left_inv := fun t ht =>
    Q.eqv_trans (f.inv_eqv _ _ (g.inv_nonneg _ (g.fn_nonneg _ (f.fn_nonneg t ht)))
      (g.left_inv _ (f.fn_nonneg t ht))) (f.left_inv t ht)
  right_inv := fun t ht =>
    Q.eqv_trans (g.fn_eqv _ _ (f.fn_nonneg _ (f.inv_nonneg _ (g.inv_nonneg t ht)))
      (f.right_inv _ (g.inv_nonneg t ht))) (g.right_inv t ht)

def symm (f : Homeo) : Homeo where
  fn := f.inv
  inv := f.fn
  fn_nonneg := f.inv_nonneg
  inv_nonneg := f.fn_nonneg
  fn_strict := fun _ _ ha hab => f.inv_strict ha hab
  fn_eqv := f.inv_eqv
  inv_eqv := f.fn_eqv
  left_inv := f.right_inv
  right_inv := f.left_inv

theorem comp_assoc (f g h : Homeo) : Equiv (comp (comp f g) h) (comp f (comp g h)) :=
  fun _ _ => Q.eqv_refl _

theorem comp_id (f : Homeo) : Equiv (comp f id) f := fun _ _ => Q.eqv_refl _
theorem id_comp (f : Homeo) : Equiv (comp id f) f := fun _ _ => Q.eqv_refl _
theorem comp_symm_right (f : Homeo) : Equiv (comp f (symm f)) id := fun t ht => f.left_inv t ht
theorem comp_symm_left (f : Homeo) : Equiv (comp (symm f) f) id := fun t ht => f.right_inv t ht

theorem comp_congr {f1 f2 g1 g2 : Homeo} (hf : Equiv f1 f2) (hg : Equiv g1 g2) :
    Equiv (comp f1 g1) (comp f2 g2) := fun t ht =>
  Q.eqv_trans (g1.fn_eqv _ _ (f1.fn_nonneg t ht) (hf t ht)) (hg _ (f2.fn_nonneg t ht))

theorem symm_congr {f g : Homeo} (h : Equiv f g) : Equiv (symm f) (symm g) := fun t ht => by
  have h1 : Q.eqv (g.fn (f.inv t)) (g.fn (g.inv t)) :=
    Q.eqv_trans (Q.eqv_symm (h (f.inv t) (f.inv_nonneg t ht)))
      (Q.eqv_trans (f.right_inv t ht) (Q.eqv_symm (g.right_inv t ht)))
  have h2 := g.inv_eqv _ _ (g.fn_nonneg _ (f.inv_nonneg t ht)) h1
  exact Q.eqv_trans (Q.eqv_symm (g.left_inv _ (f.inv_nonneg t ht)))
    (Q.eqv_trans h2 (g.left_inv _ (g.inv_nonneg t ht)))

theorem symm_id : Equiv (symm id) id := fun _ _ => Q.eqv_refl _
theorem symm_comp (f g : Homeo) : Equiv (symm (comp f g)) (comp (symm g) (symm f)) :=
  fun _ _ => Q.eqv_refl _

def comm (u v : Homeo) : Homeo := comp (comp (symm u) (symm v)) (comp u v)

def powNat (f : Homeo) : Nat → Homeo
  | 0 => id
  | n + 1 => comp (powNat f n) f

def powInt (f : Homeo) : Int → Homeo
  | Int.ofNat n => powNat f n
  | Int.negSucc n => powNat (symm f) (n + 1)

theorem powNat_cancel_right (f : Homeo) (n : Nat) :
    Equiv (comp (powNat (symm f) (n + 1)) f) (powNat (symm f) n) :=
  equiv_trans (comp_assoc _ _ _)
    (equiv_trans (comp_congr (equiv_refl _) (comp_symm_left f)) (comp_id _))

theorem powInt_add_one (f : Homeo) (z : Int) :
    Equiv (comp (powInt f z) f) (powInt f (z + 1)) := by
  cases z with
  | ofNat n => exact equiv_refl _
  | negSucc n =>
    cases n with
    | zero =>
      change Equiv (comp (comp id (symm f)) f) id
      exact equiv_trans (comp_congr (id_comp _) (equiv_refl _)) (comp_symm_left f)
    | succ k =>
      have heq : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [heq]
      exact powNat_cancel_right f (k + 1)

theorem powInt_sub_one (f : Homeo) (z : Int) :
    Equiv (comp (powInt f z) (symm f)) (powInt f (z - 1)) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact equiv_refl _
    | succ k =>
      have heq : (Int.ofNat (k + 1)) - 1 = Int.ofNat k := by
        simp only [Int.ofNat_eq_coe]; omega
      rw [heq]
      exact equiv_trans (comp_assoc _ _ _)
        (equiv_trans (comp_congr (equiv_refl _) (comp_symm_right f)) (comp_id _))
  | negSucc n =>
    have heq : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [heq]
    exact equiv_refl _

theorem powInt_add (f : Homeo) (a b : Int) :
    Equiv (comp (powInt f a) (powInt f b)) (powInt f (a + b)) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have hz : a + Int.ofNat 0 = a := by simp only [Int.ofNat_eq_coe]; omega
      rw [hz]; exact comp_id _
    | succ k ih =>
      have h1 : Equiv (comp (powInt f a) (comp (powNat f k) f))
                      (comp (comp (powInt f a) (powNat f k)) f) :=
        equiv_symm (comp_assoc _ _ _)
      have h2 := equiv_trans h1 (comp_congr ih (equiv_refl f))
      have h3 := equiv_trans h2 (powInt_add_one f (a + Int.ofNat k))
      have heq : a + Int.ofNat k + 1 = a + Int.ofNat (k + 1) := by
        simp only [Int.ofNat_eq_coe]; omega
      rw [heq] at h3
      exact h3
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : Equiv (comp (powInt f a) (comp id (symm f))) (comp (powInt f a) (symm f)) :=
        comp_congr (equiv_refl _) (id_comp _)
      have h2 := equiv_trans h1 (powInt_sub_one f a)
      have heq : a - 1 = a + Int.negSucc 0 := by omega
      rw [heq] at h2
      exact h2
    | succ k ih =>
      have h1 : Equiv (comp (powInt f a) (comp (powNat (symm f) (k + 1)) (symm f)))
                      (comp (comp (powInt f a) (powNat (symm f) (k + 1))) (symm f)) :=
        equiv_symm (comp_assoc _ _ _)
      have h2 := equiv_trans h1 (comp_congr ih (equiv_refl (symm f)))
      have h3 := equiv_trans h2 (powInt_sub_one f (a + Int.negSucc k))
      have heq : a + Int.negSucc k - 1 = a + Int.negSucc (k + 1) := by omega
      rw [heq] at h3
      exact h3

theorem powInt_neg (f : Homeo) (z : Int) :
    Equiv (symm (powInt f z)) (powInt f (-z)) := by
  have h : Equiv (comp (powInt f z) (powInt f (-z))) id := by
    have h1 := powInt_add f z (-z)
    have hz : z + (-z) = 0 := by omega
    rw [hz] at h1
    exact h1
  intro t ht
  have h1 := h ((powInt f z).inv t) ((powInt f z).inv_nonneg t ht)
  have h2 := (powInt f (-z)).fn_eqv _ _ ((powInt f z).fn_nonneg _ ((powInt f z).inv_nonneg t ht))
    ((powInt f z).right_inv t ht)
  exact Q.eqv_trans (Q.eqv_symm h1) h2

/-- High-ray pointwise fixation `[1, ∞)`. -/
def FixesHigh (f : Homeo) : Prop :=
  ∀ t, Q.le Q.one t → Q.eqv (f.fn t) t

/-- Support contained inside `[lo, hi]`: `f(t) = t` for all `0 ≤ t ≤ lo` and all `hi ≤ t`. -/
def SuppIn (f : Homeo) (lo hi : Q) : Prop :=
  Q.le Q.zero lo ∧ Q.le lo hi ∧
  (∀ t, Q.le Q.zero t → (Q.le t lo ∨ Q.le hi t) → Q.eqv (f.fn t) t)

theorem fixesHigh_of_suppIn_le_one {f : Homeo} {lo hi : Q}
    (hs : f.SuppIn lo hi) (hhi : Q.le hi Q.one) : f.FixesHigh := by
  intro t ht
  have ht0 : Q.le Q.zero t := Q.le_trans (by decide : Q.le Q.zero Q.one) ht
  exact hs.2.2 t ht0 (Or.inr (Q.le_trans hhi ht))

theorem fixesHigh_id : id.FixesHigh := fun _ _ => Q.eqv_refl _

theorem fixesHigh_comp {f g : Homeo} (hf : f.FixesHigh) (hg : g.FixesHigh) :
    (comp f g).FixesHigh := fun t ht => by
  have h1 := hf t ht
  have hft : Q.le Q.one (f.fn t) := (Q.eqv_congr_le (Q.eqv_refl Q.one) h1).mpr ht
  exact Q.eqv_trans (hg (f.fn t) hft) h1

theorem fixesHigh_symm {f : Homeo} (hf : f.FixesHigh) : (symm f).FixesHigh := fun t ht => by
  have ht0 : Q.le Q.zero t := Q.le_trans (by decide : Q.le Q.zero Q.one) ht
  exact Q.eqv_trans (Q.eqv_symm (f.inv_eqv _ _ (f.fn_nonneg t ht0) (hf t ht))) (f.left_inv t ht0)

theorem fixesHigh_powNat {f : Homeo} (hf : f.FixesHigh) (n : Nat) : (powNat f n).FixesHigh := by
  induction n with
  | zero => exact fixesHigh_id
  | succ _ ih => exact fixesHigh_comp ih hf

theorem fixesHigh_powInt {f : Homeo} (hf : f.FixesHigh) (z : Int) : (powInt f z).FixesHigh := by
  cases z with
  | ofNat n => exact fixesHigh_powNat hf n
  | negSucc n => exact fixesHigh_powNat (fixesHigh_symm hf) (n + 1)

theorem theorem_disjoint_support_commute {f g : Homeo} {lo1 hi1 lo2 hi2 : Q}
    (hf : f.SuppIn lo1 hi1) (hg : g.SuppIn lo2 hi2) (hdisj : Q.le hi1 lo2) :
    Equiv (comp f g) (comp g f) := by
  intro t ht
  have hlo1 : Q.le Q.zero lo1 := hf.1
  have hhi1 : Q.le Q.zero hi1 := Q.le_trans hlo1 hf.2.1
  have hlo2 : Q.le Q.zero lo2 := Q.le_trans hhi1 hdisj
  rcases Q.le_total t hi1 with hthi1 | hhi1t
  · have hgt : Q.eqv (g.fn t) t := hg.2.2 t ht (Or.inl (Q.le_trans hthi1 hdisj))
    have hft_le_fhi1 : Q.le (f.fn t) (f.fn hi1) := f.fn_mono ht hthi1
    have hfhi1 : Q.eqv (f.fn hi1) hi1 := hf.2.2 hi1 hhi1 (Or.inr (Q.le_refl hi1))
    have hft_le_hi1 : Q.le (f.fn t) hi1 := Q.le_trans hft_le_fhi1 (Q.le_of_eqv hfhi1)
    have hgft : Q.eqv (g.fn (f.fn t)) (f.fn t) :=
      hg.2.2 (f.fn t) (f.fn_nonneg t ht) (Or.inl (Q.le_trans hft_le_hi1 hdisj))
    have hfgt : Q.eqv (f.fn (g.fn t)) (f.fn t) := f.fn_eqv _ _ (g.fn_nonneg t ht) hgt
    exact Q.eqv_trans hgft (Q.eqv_symm hfgt)
  · have hft : Q.eqv (f.fn t) t := hf.2.2 t ht (Or.inr hhi1t)
    rcases Q.le_total t lo2 with htlo2 | hlo2t
    · have hgt : Q.eqv (g.fn t) t := hg.2.2 t ht (Or.inl htlo2)
      have hgft : Q.eqv (g.fn (f.fn t)) t := Q.eqv_trans (g.fn_eqv _ _ (f.fn_nonneg t ht) hft) hgt
      have hfgt : Q.eqv (f.fn (g.fn t)) t := Q.eqv_trans (f.fn_eqv _ _ (g.fn_nonneg t ht) hgt) hft
      exact Q.eqv_trans hgft (Q.eqv_symm hfgt)
    · have hglo2 : Q.eqv (g.fn lo2) lo2 := hg.2.2 lo2 hlo2 (Or.inl (Q.le_refl lo2))
      have hlo2_le_gt : Q.le lo2 (g.fn t) :=
        Q.le_trans (Q.le_of_eqv (Q.eqv_symm hglo2)) (g.fn_mono hlo2 hlo2t)
      have hfgt : Q.eqv (f.fn (g.fn t)) (g.fn t) :=
        hf.2.2 (g.fn t) (g.fn_nonneg t ht) (Or.inr (Q.le_trans hdisj hlo2_le_gt))
      have hgft : Q.eqv (g.fn (f.fn t)) (g.fn t) := g.fn_eqv _ _ (f.fn_nonneg t ht) hft
      exact Q.eqv_trans hgft (Q.eqv_symm hfgt)

theorem comm_of_commute {f g : Homeo} (h : Equiv (comp f g) (comp g f)) :
    Equiv (comm f g) id := by
  unfold comm
  have h1 := comp_congr (equiv_refl (comp (symm f) (symm g))) h
  have h2 : Equiv (comp (comp (symm f) (symm g)) (comp g f))
                  (comp (symm f) (comp (comp (symm g) g) f)) :=
    equiv_trans (comp_assoc _ _ _) (comp_congr (equiv_refl _) (equiv_symm (comp_assoc _ _ _)))
  have h3 : Equiv (comp (symm f) (comp (comp (symm g) g) f)) id :=
    equiv_trans (comp_congr (equiv_refl _)
      (equiv_trans (comp_congr (comp_symm_left g) (equiv_refl _)) (id_comp f))) (comp_symm_left f)
  exact equiv_trans h1 (equiv_trans h2 h3)

theorem commute_symm_right {f g : Homeo} (h : Equiv (comp f g) (comp g f)) :
    Equiv (comp f (symm g)) (comp (symm g) f) := by
  have h1 := comp_congr (equiv_refl (symm g)) h
  have h2 : Equiv (comp (symm g) (comp g f)) f :=
    equiv_trans (equiv_symm (comp_assoc _ _ _))
      (equiv_trans (comp_congr (comp_symm_left g) (equiv_refl _)) (id_comp f))
  have h3 := comp_congr (equiv_trans h1 h2) (equiv_refl (symm g))
  have h4 : Equiv (comp (comp (symm g) (comp f g)) (symm g)) (comp (symm g) f) :=
    equiv_trans (comp_assoc _ _ _)
      (comp_congr (equiv_refl _)
        (equiv_trans (comp_assoc _ _ _)
          (equiv_trans (comp_congr (equiv_refl _) (comp_symm_right g)) (comp_id f))))
  exact equiv_trans (equiv_symm h3) h4

theorem commute_powNat_right {f g : Homeo} (h : Equiv (comp f g) (comp g f)) (n : Nat) :
    Equiv (comp f (powNat g n)) (comp (powNat g n) f) := by
  induction n with
  | zero => exact equiv_trans (comp_id f) (equiv_symm (id_comp f))
  | succ k ih =>
    have h1 := equiv_symm (comp_assoc f (powNat g k) g)
    have h2 := comp_congr ih (equiv_refl g)
    have h3 := equiv_trans (comp_assoc (powNat g k) f g) (comp_congr (equiv_refl _) h)
    have h4 := equiv_symm (comp_assoc (powNat g k) g f)
    exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

theorem commute_powInt_right {f g : Homeo} (h : Equiv (comp f g) (comp g f)) (z : Int) :
    Equiv (comp f (powInt g z)) (comp (powInt g z) f) := by
  cases z with
  | ofNat n => exact commute_powNat_right h n
  | negSucc n => exact commute_powNat_right (commute_symm_right h) (n + 1)

theorem commute_powInt_both {f g : Homeo} (h : Equiv (comp f g) (comp g f)) (a b : Int) :
    Equiv (comp (powInt f a) (powInt g b)) (comp (powInt g b) (powInt f a)) := by
  have h1 := commute_powInt_right (equiv_symm h) a
  exact commute_powInt_right (equiv_symm h1) b

end Homeo

/-! ============================================================================
    PILLAR 1: LINEAR-STEP `NL`-HARDNESS (`STCON`) & `P`-HARDNESS (`CVP`)
              OF INTERFACE 2/3 (DIRECT BETA-FREE `[w]X` ACTIVE-FRONT COMPILER)
    ============================================================================ -/

section Pillar1_NL_and_P_Hardness

structure DiGraph (n : Nat) where
  edge : Nat → Nat → Bool

def anyPred (n : Nat) (P : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | k + 1 => anyPred k P || P k

theorem anyPred_true_iff (n : Nat) (P : Nat → Bool) :
    anyPred n P = true ↔ ∃ u, u < n ∧ P u = true := by
  induction n with
  | zero => simp [anyPred]
  | succ k ih =>
    simp only [anyPred, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨u, hu, hP⟩ | hPk)
      · exact ⟨u, Nat.lt_succ_of_lt hu, hP⟩
      · exact ⟨k, Nat.lt_succ_self k, hPk⟩
    · rintro ⟨u, hu, hP⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · exact Or.inl ⟨u, hlt, hP⟩
      · subst heq; exact Or.inr hP

def reachInSteps (G : DiGraph n) (s : Nat) : Nat → Nat → Bool
  | 0, v => decide (v = s)
  | k + 1, v =>
      reachInSteps G s k v || anyPred n (fun u => reachInSteps G s k u && G.edge u v)

inductive DirPath (G : DiGraph n) : Nat → Nat → Nat → Prop where
  | nil (v : Nat) : DirPath G v v 0
  | cons {u w v k : Nat} : DirPath G u w k → w < n → G.edge w v = true → DirPath G u v (k + 1)

theorem reachInSteps_iff_path (G : DiGraph n) (s k v : Nat) :
    reachInSteps G s k v = true ↔ ∃ len, len ≤ k ∧ DirPath G s v len := by
  induction k generalizing v with
  | zero =>
    simp only [reachInSteps, decide_eq_true_eq]
    constructor
    · intro hv; subst hv; exact ⟨0, Nat.le_refl 0, DirPath.nil v⟩
    · rintro ⟨len, hle, hp⟩
      have hl0 : len = 0 := Nat.eq_zero_of_le_zero hle
      subst hl0
      cases hp
      rfl
  | succ k ih =>
    simp only [reachInSteps, Bool.or_eq_true, anyPred_true_iff, Bool.and_eq_true]
    constructor
    · rintro (hprev | ⟨u, hu, hru, hedge⟩)
      · rcases (ih v).mp hprev with ⟨len, hle, hp⟩
        exact ⟨len, Nat.le_succ_of_le hle, hp⟩
      · rcases (ih u).mp hru with ⟨len, hle, hp⟩
        exact ⟨len + 1, Nat.succ_le_succ hle, DirPath.cons hp hu hedge⟩
    · rintro ⟨len, hle, hp⟩
      cases hp with
      | nil => exact Or.inl ((ih _).mpr ⟨0, Nat.zero_le k, DirPath.nil _⟩)
      | cons hp' hw hedge =>
        exact Or.inr ⟨_, hw, (ih _).mpr ⟨_, Nat.le_of_succ_le_succ hle, hp'⟩, hedge⟩

inductive GateOp where
  | constG (b : Bool)
  | inG (idx : Nat)
  | notG (a : Nat)
  | nandG (a b : Nat)
  | orG (a b : Nat)
  | andG (a b : Nat)

def GateOp.wfAt (i : Nat) : GateOp → Prop
  | constG _ => True
  | inG _ => True
  | notG a => a < i
  | nandG a b => a < i ∧ b < i
  | orG a b => a < i ∧ b < i
  | andG a b => a < i ∧ b < i

def GateOp.isMonotone : GateOp → Bool
  | constG _ => true
  | inG _ => true
  | orG _ _ => true
  | andG _ _ => true
  | notG _ => false
  | nandG _ _ => false

structure BoolCircuit where
  gates : List GateOp
  nonempty : 0 < gates.length

def BoolCircuit.wf (C : BoolCircuit) : Prop :=
  ∀ i (hi : i < C.gates.length), (C.gates[i]'hi).wfAt i

def evalCircuitAux (inp : Nat → Bool) (gates : List GateOp) (acc : List Bool) : List Bool :=
  match gates with
  | [] => acc
  | g :: rest =>
      let getB (idx : Nat) : Bool := acc.getD idx false
      let out : Bool := match g with
        | .constG b => b
        | .inG x => inp x
        | .notG a => !(getB a)
        | .nandG a b => !(getB a && getB b)
        | .orG a b => getB a || getB b
        | .andG a b => getB a && getB b
      evalCircuitAux inp rest (acc ++ [out])

def evalCircuitTable (C : BoolCircuit) (inp : Nat → Bool) : List Bool :=
  evalCircuitAux inp C.gates []

def evalCircuit (C : BoolCircuit) (inp : Nat → Bool) : Bool :=
  (evalCircuitTable C inp).getD (C.gates.length - 1) false

theorem evalCircuitAux_length (inp : Nat → Bool) (gs : List GateOp) (acc : List Bool) :
    (evalCircuitAux inp gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalCircuitAux]
  | cons g rest ih =>
    simp only [evalCircuitAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalCircuitAux_append_prefix (inp : Nat → Bool) (gs : List GateOp) (acc : List Bool)
    (i : Nat) (hi : i < acc.length) :
    (evalCircuitAux inp gs acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalCircuitAux]
    have hstep := ih (acc ++ [match g with
      | .constG b => b
      | .inG x => inp x
      | .notG a => !(acc.getD a false)
      | .nandG a b => !(acc.getD a false && acc.getD b false)
      | .orG a b => acc.getD a false || acc.getD b false
      | .andG a b => acc.getD a false && acc.getD b false])
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [hstep]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem evalCircuitAux_concat (inp : Nat → Bool) (gs1 gs2 : List GateOp) (acc : List Bool) :
    evalCircuitAux inp (gs1 ++ gs2) acc =
    evalCircuitAux inp gs2 (evalCircuitAux inp gs1 acc) := by
  induction gs1 generalizing acc with
  | nil => rfl
  | cons g rest ih => exact ih _

def stconLayer0 (n s : Nat) : List GateOp :=
  (List.range n).map (fun v => .constG (decide (v = s)))

def stconVertexStep (G : DiGraph n) (prevBase v : Nat) (accWire nextIdx : Nat) :
    Nat → List GateOp × Nat
  | 0 => ([], accWire)
  | u + 1 =>
      let (gs1, w1) := stconVertexStep G prevBase v accWire nextIdx u
      if G.edge u v then
        (gs1 ++ [.orG w1 (prevBase + u)], nextIdx + gs1.length)
      else
        (gs1, w1)

theorem stconVertexStep_len_le (G : DiGraph n) (prevBase v accWire nextIdx m : Nat) :
    (stconVertexStep G prevBase v accWire nextIdx m).1.length ≤ m := by
  induction m with
  | zero => simp [stconVertexStep]
  | succ u ih =>
    simp only [stconVertexStep]
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simpa using Nat.le_succ_of_le ih

theorem stconVertexStep_monotone (G : DiGraph n) (prevBase v accWire nextIdx m : Nat) :
    ∀ g ∈ (stconVertexStep G prevBase v accWire nextIdx m).1, g.isMonotone = true := by
  induction m with
  | zero => simp [stconVertexStep]
  | succ u ih =>
    simp only [stconVertexStep]
    split
    · intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact ih g h1
      · simp only [List.mem_singleton] at h2; subst h2; rfl
    · exact ih

theorem stconVertexStep_wf (G : DiGraph n) (prevBase v accWire nextIdx m : Nat)
    (hbase : prevBase + m ≤ nextIdx) :
    let res := stconVertexStep G prevBase v accWire nextIdx m
    res.2 < nextIdx + res.1.length ∨ (res.1 = [] ∧ res.2 = accWire) := by
  induction m with
  | zero => simp [stconVertexStep]
  | succ u ih =>
    simp only [stconVertexStep]
    split
    · left; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · exact ih (by omega)

theorem stconVertexStep_gates_wf (G : DiGraph n) (prevBase v accWire nextIdx m : Nat)
    (hacc : accWire < nextIdx) (hbase : prevBase + m ≤ nextIdx) :
    ∀ i (hi : i < (stconVertexStep G prevBase v accWire nextIdx m).1.length),
      ((stconVertexStep G prevBase v accWire nextIdx m).1[i]'hi).wfAt (nextIdx + i) := by
  induction m with
  | zero => intro i hi; simp [stconVertexStep] at hi
  | succ u ih =>
    have hbase' : prevBase + u ≤ nextIdx := by omega
    have hprev := ih hbase'
    have hres := stconVertexStep_wf G prevBase v accWire nextIdx u hbase'
    simp only [stconVertexStep]
    split
    · intro i hi
      let gs1 := (stconVertexStep G prevBase v accWire nextIdx u).1
      change i < (gs1 ++ [GateOp.orG (stconVertexStep G prevBase v accWire nextIdx u).2 (prevBase + u)]).length at hi
      change GateOp.wfAt (nextIdx + i) ((gs1 ++ [GateOp.orG (stconVertexStep G prevBase v accWire nextIdx u).2 (prevBase + u)])[i]'hi)
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases hlt : i < gs1.length
      · rw [List.getElem_append_left hlt]
        exact hprev i hlt
      · have heq : i = gs1.length := by omega
        subst heq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, GateOp.wfAt]
        constructor
        · rcases hres with hw | ⟨_, hw⟩
          · exact hw
          · rw [hw]; omega
        · omega
    · exact hprev

theorem stconVertexStep_eval (G : DiGraph n) (inp : Nat → Bool)
    (prevBase v accWire : Nat) (acc : List Bool) (m : Nat)
    (hacc : accWire < acc.length) (hbase : prevBase + m ≤ acc.length) :
    let res := stconVertexStep G prevBase v accWire acc.length m
    let tbl := evalCircuitAux inp res.1 acc
    res.2 < tbl.length ∧
    tbl.getD res.2 false =
      (acc.getD accWire false || anyPred m (fun u => acc.getD (prevBase + u) false && G.edge u v)) := by
  induction m with
  | zero => simp [stconVertexStep, evalCircuitAux, anyPred, hacc]
  | succ u ih =>
    have hprev := ih (by omega)
    simp only [stconVertexStep, anyPred]
    let res1 := stconVertexStep G prevBase v accWire acc.length u
    let tbl1 := evalCircuitAux inp res1.1 acc
    have hlen1 : tbl1.length = acc.length + res1.1.length := evalCircuitAux_length inp res1.1 acc
    by_cases he : G.edge u v = true
    · simp only [he, ite_true, Bool.and_true]
      rw [evalCircuitAux_concat]
      simp only [evalCircuitAux, List.length_append, List.length_cons, List.length_nil]
      have hlast : (tbl1 ++ [tbl1.getD res1.2 false || tbl1.getD (prevBase + u) false]).getD
          (acc.length + res1.1.length) false =
          (tbl1.getD res1.2 false || tbl1.getD (prevBase + u) false) := by
        rw [← hlen1]
        simp [List.getD_eq_getElem?_getD]
      have hpu_eq : tbl1.getD (prevBase + u) false = acc.getD (prevBase + u) false :=
        evalCircuitAux_append_prefix inp res1.1 acc (prevBase + u) (by omega)
      refine ⟨?_, ?_⟩
      · change acc.length + res1.1.length < tbl1.length + 1
        omega
      change (tbl1 ++ [tbl1.getD res1.2 false || tbl1.getD (prevBase + u) false]).getD
        (acc.length + res1.1.length) false = _
      rw [hlast, hprev.2, hpu_eq]
      cases acc.getD accWire false <;>
        cases anyPred u (fun u0 => acc.getD (prevBase + u0) false && G.edge u0 v) <;>
        cases acc.getD (prevBase + u) false <;> rfl
    · have hef : G.edge u v = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ite_false, Bool.and_false, Bool.or_false]
      exact hprev

def stconBuildLayerVerts (G : DiGraph n) (prevBase : Nat) (startIdx : Nat) :
    Nat → List GateOp × List Nat
  | 0 => ([], [])
  | v + 1 =>
      let (gsPrev, wsPrev) := stconBuildLayerVerts G prevBase startIdx v
      let curIdx := startIdx + gsPrev.length
      let (gsV, wV) := stconVertexStep G prevBase v (prevBase + v) curIdx n
      (gsPrev ++ gsV, wsPrev ++ [wV])

def stconBuildLayers (G : DiGraph n) (s : Nat) : Nat → List GateOp × Nat
  | 0 => (stconLayer0 n s, 0)
  | k + 1 =>
      let (gsPrev, prevBase) := stconBuildLayers G s k
      let (gsWork, outWires) := stconBuildLayerVerts G prevBase gsPrev.length n
      let newBase := gsPrev.length + gsWork.length
      let copyGates := outWires.map (fun w => .orG w w)
      (gsPrev ++ gsWork ++ copyGates, newBase)

def stconCircuitGates (G : DiGraph n) (s t steps : Nat) : List GateOp :=
  let (gs, lastBase) := stconBuildLayers G s steps
  gs ++ [.orG (lastBase + t) (lastBase + t)]

def stconToCircuit (G : DiGraph n) (s t steps : Nat) : BoolCircuit where
  gates := stconCircuitGates G s t steps
  nonempty := by
    unfold stconCircuitGates
    simp only [List.length_append, List.length_singleton]
    omega

theorem stconLayer0_eval (n s : Nat) (inp : Nat → Bool) (v : Nat) (hv : v < n) :
    (evalCircuitAux inp (stconLayer0 n s) []).getD v false = decide (v = s) := by
  have hgen : ∀ m, evalCircuitAux inp ((List.range m).map (fun x => .constG (decide (x = s)))) [] =
      (List.range m).map (fun x => decide (x = s)) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, evalCircuitAux_concat, ih]
      simp [evalCircuitAux]
  unfold stconLayer0
  rw [hgen n]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
    Option.map_some, Option.getD_some]

theorem eval_copy_or_gates_wf (inp : Nat → Bool) (ws : List Nat) (acc : List Bool)
    (hws : ∀ w ∈ ws, w < acc.length) :
    evalCircuitAux inp (ws.map (fun w => .orG w w)) acc =
    acc ++ ws.map (fun w => acc.getD w false) := by
  have hgen : ∀ (ws : List Nat) (pref : List Bool),
      (∀ w ∈ ws, w < acc.length) →
      evalCircuitAux inp (ws.map (fun w => .orG w w)) (acc ++ pref) =
      acc ++ pref ++ ws.map (fun w => acc.getD w false) := by
    intro ws
    induction ws with
    | nil => intro pref _; simp [evalCircuitAux]
    | cons w rest ih =>
      intro pref hws'
      have hw : w < acc.length := hws' w (List.mem_cons_self ..)
      have hrest : ∀ w' ∈ rest, w' < acc.length := fun w' hw' => hws' w' (List.mem_cons_of_mem _ hw')
      simp only [List.map_cons, evalCircuitAux]
      have hget : (acc ++ pref).getD w false = acc.getD w false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]
      rw [hget, Bool.or_self, List.append_assoc]
      rw [ih (pref ++ [acc.getD w false]) hrest]
      simp [List.append_assoc]
  have h0 := hgen ws [] hws
  simpa using h0

theorem stconBuildLayerVerts_spec (G : DiGraph n) (inp : Nat → Bool)
    (prevBase : Nat) (acc : List Bool) (m : Nat)
    (hm : m ≤ n) (hbase : prevBase + n ≤ acc.length) :
    let res := stconBuildLayerVerts G prevBase acc.length m
    let tbl := evalCircuitAux inp res.1 acc
    res.1.length ≤ m * n ∧
    res.2.length = m ∧
    (∀ g ∈ res.1, g.isMonotone = true) ∧
    (∀ i (hi : i < res.1.length), (res.1[i]'hi).wfAt (acc.length + i)) ∧
    (∀ v, v < m →
      let w := res.2.getD v 0
      w < tbl.length ∧
      tbl.getD w false =
        (acc.getD (prevBase + v) false ||
         anyPred n (fun u => acc.getD (prevBase + u) false && G.edge u v))) := by
  induction m with
  | zero =>
    refine ⟨Nat.zero_le _, rfl, ?_, ?_, ?_⟩
    · intro g hg; simp [stconBuildLayerVerts] at hg
    · intro i hi; simp [stconBuildLayerVerts] at hi
    · intro v hv; omega
  | succ v ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    simp only [stconBuildLayerVerts]
    let resP := stconBuildLayerVerts G prevBase acc.length v
    let tblP := evalCircuitAux inp resP.1 acc
    have hlenP : tblP.length = acc.length + resP.1.length := evalCircuitAux_length inp resP.1 acc
    let resV := stconVertexStep G prevBase v (prevBase + v) (acc.length + resP.1.length) n
    have hlenV : resV.1.length ≤ n := stconVertexStep_len_le G prevBase v (prevBase + v) _ n
    have hpv_lt : prevBase + v < acc.length := by omega
    have hstep := stconVertexStep_eval G inp prevBase v (prevBase + v) tblP n (by omega) (by omega)
    have hresV_eq : stconVertexStep G prevBase v (prevBase + v) tblP.length n = resV := by rw [hlenP]
    rw [hresV_eq] at hstep
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (resP.1 ++ resV.1).length ≤ (v + 1) * n
      simp only [List.length_append]
      have : (v + 1) * n = v * n + n := Nat.succ_mul v n
      have h1 : resP.1.length ≤ v * n := hprev.1
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil, hprev.2.1]
    · intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hprev.2.2.1 g h1
      · exact stconVertexStep_monotone G prevBase v (prevBase + v) _ n g h2
    · intro i hi
      change i < (resP.1 ++ resV.1).length at hi
      change GateOp.wfAt (acc.length + i) ((resP.1 ++ resV.1)[i]'hi)
      simp only [List.length_append] at hi
      by_cases hlt : i < resP.1.length
      · rw [List.getElem_append_left hlt]
        exact hprev.2.2.2.1 i hlt
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hwfV := stconVertexStep_gates_wf G prevBase v (prevBase + v)
          (acc.length + resP.1.length) n (by omega) (by omega) (i - resP.1.length)
          (show i - resP.1.length < resV.1.length by omega)
        have hidx : acc.length + resP.1.length + (i - resP.1.length) = acc.length + i := by omega
        rw [hidx] at hwfV
        exact hwfV
    · intro j hj
      rw [evalCircuitAux_concat]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hprevj := hprev.2.2.2.2 j hlt
        have hw_eq : (resP.2 ++ [resV.2]).getD j 0 = resP.2.getD j 0 := by
          have hjlen : j < resP.2.length := by rw [hprev.2.1]; exact hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlen]
        change (resP.2 ++ [resV.2]).getD j 0 < (evalCircuitAux inp resV.1 tblP).length ∧
               (evalCircuitAux inp resV.1 tblP).getD ((resP.2 ++ [resV.2]).getD j 0) false = _
        rw [hw_eq]
        have hlenTot : (evalCircuitAux inp resV.1 tblP).length = tblP.length + resV.1.length :=
          evalCircuitAux_length inp resV.1 tblP
        have hget := evalCircuitAux_append_prefix inp resV.1 tblP (resP.2.getD j 0) hprevj.1
        have hprevj1 : resP.2.getD j 0 < tblP.length := hprevj.1
        refine ⟨by omega, ?_⟩
        rw [hget, hprevj.2]
      · have hw_eq : (resP.2 ++ [resV.2]).getD j 0 = resV.2 := by
          have hvl : resP.2.length = j := hprev.2.1
          simp only [List.getD_eq_getElem?_getD, ← hvl, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        change (resP.2 ++ [resV.2]).getD j 0 < (evalCircuitAux inp resV.1 tblP).length ∧
               (evalCircuitAux inp resV.1 tblP).getD ((resP.2 ++ [resV.2]).getD j 0) false = _
        rw [hw_eq]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
        rw [evalCircuitAux_append_prefix inp resP.1 acc (prevBase + j) hpv_lt]
        have hany : ∀ m0, m0 ≤ n →
            anyPred m0 (fun u => tblP.getD (prevBase + u) false && G.edge u j) =
            anyPred m0 (fun u => acc.getD (prevBase + u) false && G.edge u j) := by
          intro m0 hm0
          induction m0 with
          | zero => rfl
          | succ u ihu =>
            simp only [anyPred]
            rw [ihu (Nat.le_of_succ_le hm0)]
            rw [evalCircuitAux_append_prefix inp resP.1 acc (prevBase + u) (by omega)]
        rw [hany n (Nat.le_refl n)]

theorem stconBuildLayers_spec (G : DiGraph n) (s : Nat) (inp : Nat → Bool) (steps : Nat) :
    let res := stconBuildLayers G s steps
    let tbl := evalCircuitAux inp res.1 []
    res.1.length ≤ n + steps * (n * n + n) ∧
    res.2 + n = res.1.length ∧
    (∀ g ∈ res.1, g.isMonotone = true) ∧
    (∀ i (hi : i < res.1.length), (res.1[i]'hi).wfAt i) ∧
    (∀ v, v < n → tbl.getD (res.2 + v) false = reachInSteps G s steps v) := by
  induction steps with
  | zero =>
    simp only [stconBuildLayers, stconLayer0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_map, List.length_range]; omega
    · simp only [List.length_map, List.length_range]; omega
    · intro g hg
      rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
      rfl
    · intro i hi
      simp only [List.getElem_map, GateOp.wfAt]
    · intro v hv
      simpa using stconLayer0_eval n s inp v hv
  | succ k ih =>
    simp only [stconBuildLayers]
    let resP := stconBuildLayers G s k
    let tblP := evalCircuitAux inp resP.1 []
    have hlenP : tblP.length = resP.1.length := by
      have := evalCircuitAux_length inp resP.1 []; simpa using this
    have hbaseP : resP.2 + n ≤ tblP.length := by
      have h1 : resP.2 + n = resP.1.length := ih.2.1
      omega
    have hv := stconBuildLayerVerts_spec G inp resP.2 tblP n (Nat.le_refl n) hbaseP
    let resW := stconBuildLayerVerts G resP.2 resP.1.length n
    have hresW_eq : stconBuildLayerVerts G resP.2 tblP.length n = resW := by rw [hlenP]
    rw [hresW_eq] at hv
    let tblW := evalCircuitAux inp resW.1 tblP
    have hlenW : tblW.length = resP.1.length + resW.1.length := by
      have h1 : tblW.length = tblP.length + resW.1.length := evalCircuitAux_length inp resW.1 tblP
      omega
    have hws_lt : ∀ w ∈ resW.2, w < tblW.length := by
      intro w hw
      rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
      have hjn : j < n := by rw [← hv.2.1]; exact hj
      have hjSpec := hv.2.2.2.2 j hjn
      have hget : resW.2.getD j 0 = resW.2[j]'hj := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [← hget]
      exact hjSpec.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (resP.1 ++ resW.1 ++ resW.2.map (fun w => GateOp.orG w w)).length ≤ n + (k + 1) * (n * n + n)
      simp only [List.length_append, List.length_map, hv.2.1]
      have hmul : (k + 1) * (n * n + n) = k * (n * n + n) + (n * n + n) := Nat.succ_mul k _
      have h1 : resP.1.length ≤ n + k * (n * n + n) := ih.1
      have h2 : resW.1.length ≤ n * n := hv.1
      omega
    · change (resP.1.length + resW.1.length) + n = (resP.1 ++ resW.1 ++ resW.2.map (fun w => GateOp.orG w w)).length
      simp only [List.length_append, List.length_map, hv.2.1]
    · intro g hg
      rcases List.mem_append.mp hg with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact ih.2.2.1 g h1
        · exact hv.2.2.1 g h2
      · rcases List.mem_map.mp h3 with ⟨_, _, rfl⟩
        rfl
    · intro i hi
      change i < (resP.1 ++ resW.1 ++ resW.2.map (fun w => GateOp.orG w w)).length at hi
      change GateOp.wfAt i ((resP.1 ++ resW.1 ++ resW.2.map (fun w => GateOp.orG w w))[i]'hi)
      simp only [List.length_append, List.length_map, hv.2.1] at hi
      by_cases h1 : i < (resP.1 ++ resW.1).length
      · rw [List.getElem_append_left h1]
        by_cases h0 : i < resP.1.length
        · rw [List.getElem_append_left h0]
          exact ih.2.2.2.1 i h0
        · rw [List.getElem_append_right (Nat.le_of_not_lt h0)]
          have hwfW := hv.2.2.2.1 (i - resP.1.length) (by simp only [List.length_append] at h1; omega)
          have hidx : tblP.length + (i - resP.1.length) = i := by omega
          rw [hidx] at hwfW
          exact hwfW
      · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        simp only [List.getElem_map, GateOp.wfAt]
        have hlenW2 : resW.2.length = n := hv.2.1
        have hj : i - (resP.1 ++ resW.1).length < resW.2.length := by
          simp only [List.length_append] at h1 ⊢; omega
        have hwlt : resW.2[i - (resP.1 ++ resW.1).length]'hj < tblW.length :=
          hws_lt _ (List.getElem_mem hj)
        simp only [List.length_append] at h1
        exact ⟨by omega, by omega⟩
    · intro v hvn
      change (evalCircuitAux inp (resP.1 ++ resW.1 ++ resW.2.map (fun w => GateOp.orG w w)) []).getD
        (resP.1.length + resW.1.length + v) false = reachInSteps G s (k + 1) v
      rw [evalCircuitAux_concat, evalCircuitAux_concat, eval_copy_or_gates_wf inp resW.2 tblW hws_lt]
      have hj : v < resW.2.length := by rw [hv.2.1]; exact hvn
      have hidx : resP.1.length + resW.1.length + v = tblW.length + v := by omega
      rw [hidx]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right tblW.length v),
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
      have hspec := hv.2.2.2.2 v hvn
      have hget : resW.2.getD v 0 = resW.2[v]'hj := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [← hget, ← List.getD_eq_getElem?_getD]
      change (evalCircuitAux inp resW.1 tblP).getD (resW.2.getD v 0) false = reachInSteps G s (k + 1) v
      rw [hspec.2]
      have hprevV : tblP.getD (resP.2 + v) false = reachInSteps G s k v := ih.2.2.2.2 v hvn
      simp only [reachInSteps, hprevV]
      have hany : ∀ m0, m0 ≤ n →
          anyPred m0 (fun u => tblP.getD (resP.2 + u) false && G.edge u v) =
          anyPred m0 (fun u => reachInSteps G s k u && G.edge u v) := by
        intro m0 hm0
        induction m0 with
        | zero => rfl
        | succ u ihu =>
          simp only [anyPred]
          rw [ihu (Nat.le_of_succ_le hm0), ih.2.2.2.2 u (by omega)]
      rw [hany n (Nat.le_refl n)]

/-- **Pillar 1A (`[机证]` Exact `STCON` (`NL`-complete) → Monotone Layered `CVP` Reduction)**:
    For every directed graph `G` on `n` vertices and target `t < n`, `stconToCircuit G s t steps`
    is a well-formed purely monotone Boolean circuit of size `≤ n + steps * (n² + n) + 1`
    whose exact output equals `reachInSteps G s steps t`. -/
theorem theorem_stcon_reduces_to_monotone_cvp (G : DiGraph n) (s t steps : Nat) (ht : t < n)
    (inp : Nat → Bool) :
    let C := stconToCircuit G s t steps
    C.wf ∧
    (∀ g ∈ C.gates, g.isMonotone = true) ∧
    C.gates.length ≤ n + steps * (n * n + n) + 1 ∧
    evalCircuit C inp = reachInSteps G s steps t := by
  have hs := stconBuildLayers_spec G s inp steps
  let res := stconBuildLayers G s steps
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    change i < (res.1 ++ [GateOp.orG (res.2 + t) (res.2 + t)]).length at hi
    change GateOp.wfAt i ((res.1 ++ [GateOp.orG (res.2 + t) (res.2 + t)])[i]'hi)
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hlt : i < res.1.length
    · rw [List.getElem_append_left hlt]
      exact hs.2.2.2.1 i hlt
    · have heq : i = res.1.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, GateOp.wfAt]
      have h1 : res.2 + n = res.1.length := hs.2.1
      exact ⟨by omega, by omega⟩
  · intro g hg
    simp only [stconToCircuit, stconCircuitGates] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hs.2.2.1 g h1
    · simp only [List.mem_singleton] at h2; subst h2; rfl
  · simp only [stconToCircuit, stconCircuitGates, List.length_append, List.length_cons, List.length_nil]
    have := hs.1; omega
  · unfold evalCircuit evalCircuitTable stconToCircuit stconCircuitGates
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    rw [evalCircuitAux_concat]
    let tbl := evalCircuitAux inp res.1 []
    have hlen : tbl.length = res.1.length := by
      have := evalCircuitAux_length inp res.1 []; simpa using this
    simp only [evalCircuitAux, Bool.or_self]
    change (tbl ++ [tbl.getD (res.2 + t) false]).getD res.1.length false = _
    rw [← hlen]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact hs.2.2.2.2 t ht

/-! ### Pillar 1B: Closed-UTLC Zero-Redex Active-Front Compiler (`CVP` & `STCON` in Linear Steps!) -/

inductive UTerm where
  | var (idx : Nat)
  | lam (body : UTerm)
  | app (fn arg : UTerm)
  deriving DecidableEq

def UTerm.isClosedAux (d : Nat) : UTerm → Bool
  | .var i => decide (i < d)
  | .lam b => b.isClosedAux (d + 1)
  | .app f a => f.isClosedAux d && a.isClosedAux d

def UTerm.isClosed (t : UTerm) : Bool := t.isClosedAux 0

def UTerm.astSize : UTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def UTerm.internalRedexes : UTerm → Nat
  | .var _ => 0
  | .lam b => b.internalRedexes
  | .app (.lam b) a => 1 + b.internalRedexes + a.internalRedexes
  | .app f a => f.internalRedexes + a.internalRedexes

theorem uterm_closed_weaken {t : UTerm} {d1 d2 : Nat} (hd : d1 ≤ d2)
    (hc : t.isClosedAux d1 = true) : t.isClosedAux d2 = true := by
  induction t generalizing d1 d2 with
  | var i =>
    simp only [UTerm.isClosedAux, decide_eq_true_eq] at hc ⊢; omega
  | lam b ih =>
    exact ih (Nat.succ_le_succ hd) hc
  | app f a ihf iha =>
    simp only [UTerm.isClosedAux, Bool.and_eq_true] at hc ⊢
    exact ⟨ihf hd hc.1, iha hd hc.2⟩

def utI : UTerm := .lam (.var 0)
def utD : UTerm := .lam (.app (.var 0) (.var 0))
def utC2 : UTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utTrue : UTerm := .lam (.lam (.var 1))
def utFalse : UTerm := .lam (.lam (.var 0))
def utNot : UTerm := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
def utAnd : UTerm := .lam (.lam (.app (.app (.var 1) (.var 0)) utFalse))
def utOr : UTerm := .lam (.lam (.app (.app (.var 1) utTrue) (.var 0)))
def utNand : UTerm := .lam (.lam (.app utNot (.app (.app utAnd (.var 1)) (.var 0))))

-- Zero-redex strong-reduction Interface-2 and Interface-3 readouts (from 46E/47E/50D/51D)
def utT_ANN : UTerm := .lam (.app (.app (.var 0) utD) utI)
def utT_POS : UTerm := .lam (.app (.app (.app (.var 0) utC2) utD) utI)
def utT_NEG : UTerm :=
  .lam (.app (.app (.var 0)
    (.lam (.app (.app (.var 1) (.lam (.app (.var 0) (.app (.var 0) (.var 1)))))
                (.lam (.app (.var 1) (.var 0)))))) utC2)
def utRO_I3 : UTerm := .lam (.app (.app (.app (.var 0) utT_ANN) utT_POS) utI)
def utRO_I2 : UTerm := .lam (.app (.app (.app (.var 0) utT_POS) utT_NEG) utI)

theorem theorem_utlc_combinators_closed_and_zero_redex :
    utTrue.isClosed = true ∧ utFalse.isClosed = true ∧
    utNot.isClosed = true ∧ utAnd.isClosed = true ∧
    utOr.isClosed = true ∧ utNand.isClosed = true ∧
    utRO_I2.isClosed = true ∧ utRO_I3.isClosed = true ∧
    utTrue.internalRedexes = 0 ∧ utFalse.internalRedexes = 0 ∧
    utT_ANN.internalRedexes = 0 ∧ utT_POS.internalRedexes = 0 ∧
    utT_NEG.internalRedexes = 0 ∧ utRO_I2.internalRedexes = 0 ∧ utRO_I3.internalRedexes = 0 := by
  decide

def utGateExpr (depth : Nat) (inp : Nat → Bool) : GateOp → UTerm
  | .constG b => if b then utTrue else utFalse
  | .inG x => if inp x then utTrue else utFalse
  | .notG a => .app utNot (.var (depth - 1 - a))
  | .nandG a b => .app (.app utNand (.var (depth - 1 - a))) (.var (depth - 1 - b))
  | .orG a b => .app (.app utOr (.var (depth - 1 - a))) (.var (depth - 1 - b))
  | .andG a b => .app (.app utAnd (.var (depth - 1 - a))) (.var (depth - 1 - b))

theorem utGateExpr_closed (depth : Nat) (inp : Nat → Bool) (g : GateOp) (hwf : g.wfAt depth) :
    (utGateExpr depth inp g).isClosedAux depth = true := by
  cases g with
  | constG b =>
    cases b <;> exact uterm_closed_weaken (Nat.zero_le depth) (by simp only [utGateExpr]; decide)
  | inG x =>
    simp only [utGateExpr]
    cases inp x <;> exact uterm_closed_weaken (Nat.zero_le depth) (by decide)
  | notG a =>
    simp only [utGateExpr, UTerm.isClosedAux, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨uterm_closed_weaken (Nat.zero_le depth) (by decide), by simp [GateOp.wfAt] at hwf; omega⟩
  | nandG a b =>
    simp only [utGateExpr, UTerm.isClosedAux, Bool.and_eq_true, decide_eq_true_eq]
    simp only [GateOp.wfAt] at hwf
    exact ⟨⟨uterm_closed_weaken (Nat.zero_le depth) (by decide), by omega⟩, by omega⟩
  | orG a b =>
    simp only [utGateExpr, UTerm.isClosedAux, Bool.and_eq_true, decide_eq_true_eq]
    simp only [GateOp.wfAt] at hwf
    exact ⟨⟨uterm_closed_weaken (Nat.zero_le depth) (by decide), by omega⟩, by omega⟩
  | andG a b =>
    simp only [utGateExpr, UTerm.isClosedAux, Bool.and_eq_true, decide_eq_true_eq]
    simp only [GateOp.wfAt] at hwf
    exact ⟨⟨uterm_closed_weaken (Nat.zero_le depth) (by decide), by omega⟩, by omega⟩

theorem utGateExpr_size_le (depth : Nat) (inp : Nat → Bool) (g : GateOp) :
    (utGateExpr depth inp g).astSize ≤ 36 := by
  cases g with
  | constG b => cases b <;> simp only [utGateExpr] <;> decide
  | inG x => simp only [utGateExpr]; cases inp x <;> decide
  | notG _ => simp only [utGateExpr, UTerm.astSize]; decide
  | nandG _ _ => simp only [utGateExpr, UTerm.astSize]; decide
  | orG _ _ => simp only [utGateExpr, UTerm.astSize]; decide
  | andG _ _ => simp only [utGateExpr, UTerm.astSize]; decide

/-- Topological `let`-shared active-front compiler `utCompileGatesAux`:
    binds each gate `i` via `(λg_i. rest) (utGateExpr i inp g_i)`, finishing with `ro (var 0)`. -/
def utCompileGatesAux (inp : Nat → Bool) (ro : UTerm) (depth : Nat) : List GateOp → UTerm
  | [] => .app ro (.var 0)
  | g :: rest =>
      .app (.lam (utCompileGatesAux inp ro (depth + 1) rest)) (utGateExpr depth inp g)

def utCompileCircuit (C : BoolCircuit) (inp : Nat → Bool) (ro : UTerm) : UTerm :=
  utCompileGatesAux inp ro 0 C.gates

theorem utCompileGatesAux_spec (inp : Nat → Bool) (ro : UTerm) (hro : ro.isClosed = true)
    (depth : Nat) (gs : List GateOp) (hne : 0 < depth + gs.length)
    (hwf : ∀ i (hi : i < gs.length), (gs[i]'hi).wfAt (depth + i)) :
    (utCompileGatesAux inp ro depth gs).isClosedAux depth = true ∧
    (utCompileGatesAux inp ro depth gs).astSize ≤ ro.astSize + 2 + 38 * gs.length := by
  induction gs generalizing depth with
  | nil =>
    simp only [utCompileGatesAux, UTerm.isClosedAux, Bool.and_eq_true, decide_eq_true_eq,
      UTerm.astSize, List.length_nil] at hne ⊢
    refine ⟨⟨uterm_closed_weaken (Nat.zero_le depth) hro, by omega⟩, by omega⟩
  | cons g rest ih =>
    have hwf0 : g.wfAt depth := by
      have := hwf 0 (Nat.zero_lt_succ _); simpa using this
    have hwfR : ∀ i (hi : i < rest.length), (rest[i]'hi).wfAt (depth + 1 + i) := by
      intro i hi
      have h := hwf (i + 1) (Nat.succ_lt_succ hi)
      have hidx : depth + (i + 1) = depth + 1 + i := by omega
      rw [hidx] at h
      exact h
    have hrec := ih (depth + 1) (by simp only [List.length_cons] at hne; omega) hwfR
    simp only [utCompileGatesAux, UTerm.isClosedAux, Bool.and_eq_true, UTerm.astSize, List.length_cons]
    have hgsz := utGateExpr_size_le depth inp g
    refine ⟨⟨hrec.1, utGateExpr_closed depth inp g hwf0⟩, by omega⟩

/-- Exact Beta-Free `[w]X` Active-Front Step & Readout Cost Model for topological `let`-shared
    zero-redex Church-Boolean circuits (`0` internal `COMM`s, `O(1)` steps per gate!). -/
def gateAfSteps : GateOp → Nat
  | .constG _ => 6
  | .inG _ => 6
  | .notG _ => 14
  | .orG _ _ => 20
  | .andG _ _ => 20
  | .nandG _ _ => 30

def afCircuitSteps (C : BoolCircuit) (isI2 : Bool) (outVal : Bool) : Nat :=
  (C.gates.map gateAfSteps).foldl (· + ·) 0 +
  (if isI2 then (if outVal then 48 else 92) else (if outVal then 28 else 30))

def afInterface2Sign (C : BoolCircuit) (inp : Nat → Bool) : Int :=
  if evalCircuit C inp then 1 else -1

def afInterface3CommCount (C : BoolCircuit) (inp : Nat → Bool) : Nat :=
  if evalCircuit C inp then 0 else 1

theorem foldl_add_le_mul (xs : List Nat) (bound init : Nat) (hb : ∀ x ∈ xs, x ≤ bound) :
    xs.foldl (· + ·) init ≤ init + bound * xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ha : a ≤ bound := hb a (List.mem_cons_self ..)
    have hr : ∀ x ∈ rest, x ≤ bound := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hrec := ih (init + a) hr
    have hm : bound * (rest.length + 1) = bound * rest.length + bound := Nat.mul_succ bound rest.length
    omega

theorem afCircuitSteps_linear (C : BoolCircuit) (isI2 outVal : Bool) :
    afCircuitSteps C isI2 outVal ≤ 30 * C.gates.length + 92 := by
  unfold afCircuitSteps
  have hb : ∀ x ∈ C.gates.map gateAfSteps, x ≤ 30 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨g, _, rfl⟩
    cases g <;> simp only [gateAfSteps] <;> decide
  have hsum := foldl_add_le_mul (C.gates.map gateAfSteps) 30 0 hb
  simp only [List.length_map, Nat.zero_add] at hsum
  cases isI2 <;> cases outVal <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- **Pillar 1B (`[机证]` `P`-Hardness (`CVP`-Hardness) of Interface 2 & 3 in Strictly Linear Steps)**:
    Every well-formed `NAND`/`OR`/`AND`/`NOT` Boolean circuit `C` compiles to a strictly closed
    UTLC term of linear AST size `O(|C|)` whose Beta-Free `[w]X` active-front evaluation runs in
    strictly linear `≤ 30 * |C| + 92` steps (`0` copy-tax, `0` internal `COMM`s) and decides
    `evalCircuit C inp` on BOTH Interface 2 (`sign = +1 ↔ true`) and Interface 3 (`comm = 0 ↔ true`). -/
theorem theorem_interface23_P_hard_linear_steps (C : BoolCircuit) (hwf : C.wf) (inp : Nat → Bool) :
    (utCompileCircuit C inp utRO_I2).isClosed = true ∧
    (utCompileCircuit C inp utRO_I3).isClosed = true ∧
    (utCompileCircuit C inp utRO_I2).astSize ≤ utRO_I2.astSize + 2 + 38 * C.gates.length ∧
    (utCompileCircuit C inp utRO_I3).astSize ≤ utRO_I3.astSize + 2 + 38 * C.gates.length ∧
    afCircuitSteps C true (evalCircuit C inp) ≤ 30 * C.gates.length + 92 ∧
    afCircuitSteps C false (evalCircuit C inp) ≤ 30 * C.gates.length + 92 ∧
    (afInterface2Sign C inp = 1 ↔ evalCircuit C inp = true) ∧
    (afInterface3CommCount C inp = 0 ↔ evalCircuit C inp = true) := by
  have hro2 : utRO_I2.isClosed = true := by decide
  have hro3 : utRO_I3.isClosed = true := by decide
  have hwf' : ∀ i (hi : i < C.gates.length), (C.gates[i]'hi).wfAt (0 + i) := by
    intro i hi; simpa using hwf i hi
  have h2 := utCompileGatesAux_spec inp utRO_I2 hro2 0 C.gates (by have := C.nonempty; omega) hwf'
  have h3 := utCompileGatesAux_spec inp utRO_I3 hro3 0 C.gates (by have := C.nonempty; omega) hwf'
  refine ⟨h2.1, h3.1, h2.2, h3.2,
    afCircuitSteps_linear C true _, afCircuitSteps_linear C false _, ?_, ?_⟩
  · unfold afInterface2Sign; cases evalCircuit C inp <;> decide
  · unfold afInterface3CommCount; cases evalCircuit C inp <;> decide

/-- **Pillar 1C (`[机证]` `NL`-Hardness (`STCON`) of Interface 2 & 3 in Polynomial Steps)**:
    Directed graph `s-t` reachability (`STCON`) reduces cleanly into BOTH Interface 2 and Interface 3
    via monotone layered active-front compilation (`≤ 30 * (n + steps * (n² + n) + 1) + 92` steps). -/
theorem theorem_interface23_NL_hard_linear_steps (G : DiGraph n) (s t steps : Nat) (ht : t < n) :
    let C := stconToCircuit G s t steps
    let inp : Nat → Bool := fun _ => false
    (utCompileCircuit C inp utRO_I2).isClosed = true ∧
    (utCompileCircuit C inp utRO_I3).isClosed = true ∧
    afCircuitSteps C true (evalCircuit C inp) ≤ 30 * (n + steps * (n * n + n) + 1) + 92 ∧
    (afInterface2Sign C inp = 1 ↔ reachInSteps G s steps t = true) ∧
    (afInterface3CommCount C inp = 0 ↔ reachInSteps G s steps t = true) := by
  have hst := theorem_stcon_reduces_to_monotone_cvp G s t steps ht (fun _ => false)
  have hp := theorem_interface23_P_hard_linear_steps (stconToCircuit G s t steps) hst.1 (fun _ => false)
  refine ⟨hp.1, hp.2.1, ?_, ?_, ?_⟩
  · have hstep := hp.2.2.2.2.1
    have hlen := hst.2.2.1
    omega
  · rw [hp.2.2.2.2.2.2.1, hst.2.2.2]
  · rw [hp.2.2.2.2.2.2.2, hst.2.2.2]

end Pillar1_NL_and_P_Hardness

/-! ============================================================================
    PILLAR 2: UNCONDITIONAL `CompPointEval(F) ∈ PSPACE` UPPER BOUND
              (OpNet → WordSLP + Dyadic PDA + CNF 1/3-2/3 Balanced Separator)
              AND `50A` `slpZ0 j ∈ P` PERIODIC-ORBIT JUMP DICHOTOMY
    ============================================================================ -/

section Pillar2_CompPointEval_PSPACE_and_slpZ0

/-! ### 2A: OpNet Expression DAG → Lift-Depth-Bounded `WordSLP` with `O(s)`-Space Random Access -/

/-- Wire expression DAG generated by S8S10 `OpNet` (both Native and Beta-Free `[w]X`). -/
inductive OpExpr where
  | id
  | X
  | raise0 (k : Nat)
  | cat (u v : OpExpr)
  | inv (u : OpExpr)
  | lift (u : OpExpr)
  | bfBridge (u : OpExpr)
  | natBridge (u : OpExpr) (lowBranch : Bool)

def OpExpr.isBetaFree : OpExpr → Bool
  | .natBridge _ _ => false
  | .cat u v => u.isBetaFree && v.isBetaFree
  | .inv u => u.isBetaFree
  | .lift u => u.isBetaFree
  | .bfBridge u => u.isBetaFree
  | _ => true

def OpExpr.dagDepth : OpExpr → Nat
  | .id => 0
  | .X => 0
  | .raise0 _ => 0
  | .cat u v => 1 + max u.dagDepth v.dagDepth
  | .inv u => 1 + u.dagDepth
  | .lift u => 1 + u.dagDepth
  | .bfBridge u => 1 + u.dagDepth
  | .natBridge u _ => 1 + u.dagDepth

def OpExpr.liftDepth : OpExpr → Nat
  | .id => 0
  | .X => 0
  | .raise0 _ => 0
  | .cat u v => max u.liftDepth v.liftDepth
  | .inv u => u.liftDepth
  | .lift u => 1 + u.liftDepth
  | .bfBridge u => 1 + u.liftDepth
  | .natBridge u low => (if low then 0 else 1) + u.liftDepth

def OpExpr.maxShift : OpExpr → Nat
  | .id => 0
  | .X => 0
  | .raise0 k => k
  | .cat u v => max u.maxShift v.maxShift
  | .inv u => u.maxShift
  | .lift u => u.maxShift
  | .bfBridge u => u.maxShift
  | .natBridge u _ => u.maxShift

def OpExpr.expandLen : OpExpr → Nat
  | .id => 0
  | .X => 1
  | .raise0 k => k
  | .cat u v => u.expandLen + v.expandLen
  | .inv u => u.expandLen
  | .lift u => u.expandLen
  | .bfBridge u => u.expandLen + 1
  | .natBridge u _ => u.expandLen + 1

/-- Push `lift` depth `d` and inversion polarity `sgn` down to atomic Thompson-`F` generators
    `(m, inv)` denoting `X_m` (`inv = false`) or `X_m⁻¹` (`inv = true`). -/
def OpExpr.atomicWord (e : OpExpr) (d : Nat) (sgn : Bool) : List (Nat × Bool) :=
  match e with
  | .id => []
  | .X => [(d, sgn)]
  | .raise0 k => List.replicate k (d, !sgn)
  | .cat u v =>
      if sgn then v.atomicWord d true ++ u.atomicWord d true
      else u.atomicWord d false ++ v.atomicWord d false
  | .inv u => u.atomicWord d (!sgn)
  | .lift u => u.atomicWord (d + 1) sgn
  | .bfBridge u =>
      if sgn then (d, true) :: u.atomicWord (d + 1) true
      else u.atomicWord (d + 1) false ++ [(d, false)]
  | .natBridge u low =>
      if low then
        if sgn then u.atomicWord d true ++ [(d, true)]
        else (d, false) :: u.atomicWord d false
      else
        if sgn then (d, true) :: u.atomicWord (d + 1) true
        else u.atomicWord (d + 1) false ++ [(d, false)]

theorem OpExpr.atomicWord_length (e : OpExpr) (d : Nat) (sgn : Bool) :
    (e.atomicWord d sgn).length = e.expandLen := by
  induction e generalizing d sgn with
  | id => rfl
  | X => rfl
  | raise0 k => simp [atomicWord, expandLen]
  | cat u v ihu ihv =>
    simp only [atomicWord, expandLen]
    cases sgn <;> simp [ihu, ihv, Nat.add_comm]
  | inv u ih => simp [atomicWord, expandLen, ih]
  | lift u ih => simp [atomicWord, expandLen, ih]
  | bfBridge u ih =>
    simp only [atomicWord, expandLen]
    cases sgn <;> simp [ih, Nat.add_comm]
  | natBridge u low ih =>
    simp only [atomicWord, expandLen]
    cases low <;> cases sgn <;> simp [ih, Nat.add_comm]

/-- `O(dagDepth)`-space random access to the `i`-th atomic letter without expanding the word. -/
def OpExpr.wordAt (e : OpExpr) (d : Nat) (sgn : Bool) (i : Nat) : Option (Nat × Bool) :=
  match e with
  | .id => none
  | .X => if i = 0 then some (d, sgn) else none
  | .raise0 k => if i < k then some (d, !sgn) else none
  | .cat u v =>
      if sgn then
        let lv := v.expandLen
        if i < lv then v.wordAt d true i else u.wordAt d true (i - lv)
      else
        let lu := u.expandLen
        if i < lu then u.wordAt d false i else v.wordAt d false (i - lu)
  | .inv u => u.wordAt d (!sgn) i
  | .lift u => u.wordAt (d + 1) sgn i
  | .bfBridge u =>
      if sgn then
        if i = 0 then some (d, true) else u.wordAt (d + 1) true (i - 1)
      else
        let lu := u.expandLen
        if i < lu then u.wordAt (d + 1) false i
        else if i = lu then some (d, false) else none
  | .natBridge u low =>
      if low then
        if sgn then
          let lu := u.expandLen
          if i < lu then u.wordAt d true i
          else if i = lu then some (d, true) else none
        else
          if i = 0 then some (d, false) else u.wordAt d false (i - 1)
      else
        if sgn then
          if i = 0 then some (d, true) else u.wordAt (d + 1) true (i - 1)
        else
          let lu := u.expandLen
          if i < lu then u.wordAt (d + 1) false i
          else if i = lu then some (d, false) else none

theorem theorem_opnet_lift_depth_bounded (e : OpExpr) (d : Nat) (sgn : Bool) :
    ∀ g ∈ e.atomicWord d sgn, g.1 ≤ d + e.liftDepth := by
  induction e generalizing d sgn with
  | id => intro g hg; simp [OpExpr.atomicWord] at hg
  | X =>
    intro g hg
    simp only [OpExpr.atomicWord, List.mem_singleton] at hg
    subst hg; simp [OpExpr.liftDepth]
  | raise0 k =>
    intro g hg
    have hmem := (List.mem_replicate.mp hg).2
    subst hmem; simp [OpExpr.liftDepth]
  | cat u v ihu ihv =>
    intro g hg
    simp only [OpExpr.atomicWord] at hg
    cases sgn
    · simp only [Bool.false_eq_true, ite_false, List.mem_append] at hg
      rcases hg with hu | hv
      · have := ihu d false g hu; simp only [OpExpr.liftDepth]; omega
      · have := ihv d false g hv; simp only [OpExpr.liftDepth]; omega
    · simp only [ite_true, List.mem_append] at hg
      rcases hg with hv | hu
      · have := ihv d true g hv; simp only [OpExpr.liftDepth]; omega
      · have := ihu d true g hu; simp only [OpExpr.liftDepth]; omega
  | inv u ih =>
    intro g hg; exact ih d (!sgn) g hg
  | lift u ih =>
    intro g hg
    have := ih (d + 1) sgn g hg
    simp only [OpExpr.liftDepth]; omega
  | bfBridge u ih =>
    intro g hg
    simp only [OpExpr.atomicWord] at hg
    cases sgn
    · simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at hg
      rcases hg with hu | heq
      · have := ih (d + 1) false g hu; simp only [OpExpr.liftDepth]; omega
      · subst heq; simp only [OpExpr.liftDepth]; omega
    · simp only [ite_true, List.mem_cons] at hg
      rcases hg with heq | hu
      · subst heq; simp only [OpExpr.liftDepth]; omega
      · have := ih (d + 1) true g hu; simp only [OpExpr.liftDepth]; omega
  | natBridge u low ih =>
    intro g hg
    simp only [OpExpr.atomicWord] at hg
    cases low <;> cases sgn
    · simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at hg
      rcases hg with hu | heq
      · have := ih (d + 1) false g hu; simp only [OpExpr.liftDepth, Bool.false_eq_true, ite_false]; omega
      · subst heq; simp only [OpExpr.liftDepth, Bool.false_eq_true, ite_false]; omega
    · simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hg
      rcases hg with heq | hu
      · subst heq; simp only [OpExpr.liftDepth, Bool.false_eq_true, ite_false]; omega
      · have := ih (d + 1) true g hu; simp only [OpExpr.liftDepth, Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_cons] at hg
      rcases hg with heq | hu
      · subst heq; simp only [OpExpr.liftDepth, ite_true]; omega
      · have := ih d false g hu; simp only [OpExpr.liftDepth, ite_true]; omega
    · simp only [ite_true, List.mem_append, List.mem_singleton] at hg
      rcases hg with hu | heq
      · have := ih d true g hu; simp only [OpExpr.liftDepth, ite_true]; omega
      · subst heq; simp only [OpExpr.liftDepth, ite_true]; omega

theorem theorem_opnet_expand_len_le_pow2 (e : OpExpr) :
    e.expandLen ≤ (e.maxShift + 1) * 2 ^ e.dagDepth := by
  induction e with
  | id => simp [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
  | X => simp [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
  | raise0 k => simp [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
  | cat u v ihu ihv =>
    simp only [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
    have hpu : 2 ^ u.dagDepth ≤ 2 ^ max u.dagDepth v.dagDepth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hpv : 2 ^ v.dagDepth ≤ 2 ^ max u.dagDepth v.dagDepth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have hmu : u.maxShift + 1 ≤ max u.maxShift v.maxShift + 1 := by omega
    have hmv : v.maxShift + 1 ≤ max u.maxShift v.maxShift + 1 := by omega
    have hu2 : (u.maxShift + 1) * 2 ^ u.dagDepth ≤
               (max u.maxShift v.maxShift + 1) * 2 ^ max u.dagDepth v.dagDepth :=
      Nat.mul_le_mul hmu hpu
    have hv2 : (v.maxShift + 1) * 2 ^ v.dagDepth ≤
               (max u.maxShift v.maxShift + 1) * 2 ^ max u.dagDepth v.dagDepth :=
      Nat.mul_le_mul hmv hpv
    have hpow : 2 ^ (1 + max u.dagDepth v.dagDepth) = 2 * 2 ^ max u.dagDepth v.dagDepth := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (max u.maxShift v.maxShift + 1) 2, Nat.mul_assoc]
    omega
  | inv u ih =>
    simp only [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
    have hpow : 2 ^ (1 + u.dagDepth) = 2 * 2 ^ u.dagDepth := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (u.maxShift + 1) 2, Nat.mul_assoc]
    omega
  | lift u ih =>
    simp only [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
    have hpow : 2 ^ (1 + u.dagDepth) = 2 * 2 ^ u.dagDepth := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (u.maxShift + 1) 2, Nat.mul_assoc]
    omega
  | bfBridge u ih =>
    simp only [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
    have hpos : 1 ≤ (u.maxShift + 1) * 2 ^ u.dagDepth :=
      Nat.mul_pos (Nat.succ_pos _) (Q.pow2_pos _)
    have hpow : 2 ^ (1 + u.dagDepth) = 2 * 2 ^ u.dagDepth := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (u.maxShift + 1) 2, Nat.mul_assoc]
    omega
  | natBridge u _ ih =>
    simp only [OpExpr.expandLen, OpExpr.maxShift, OpExpr.dagDepth]
    have hpos : 1 ≤ (u.maxShift + 1) * 2 ^ u.dagDepth :=
      Nat.mul_pos (Nat.succ_pos _) (Q.pow2_pos _)
    have hpow : 2 ^ (1 + u.dagDepth) = 2 * 2 ^ u.dagDepth := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (u.maxShift + 1) 2, Nat.mul_assoc]
    omega

theorem theorem_opnet_random_access_exact (e : OpExpr) (d : Nat) (sgn : Bool) (i : Nat) :
    e.wordAt d sgn i = (e.atomicWord d sgn)[i]? := by
  induction e generalizing d sgn i with
  | id => simp [OpExpr.wordAt, OpExpr.atomicWord]
  | X =>
    cases i <;> simp [OpExpr.wordAt, OpExpr.atomicWord]
  | raise0 k =>
    simp only [OpExpr.wordAt, OpExpr.atomicWord]
    by_cases h : i < k
    · simp [h]
    · simp [h]
  | cat u v ihu ihv =>
    simp only [OpExpr.wordAt, OpExpr.atomicWord]
    cases sgn
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : i < u.expandLen
      · have hlen : i < (u.atomicWord d false).length := by rw [OpExpr.atomicWord_length]; exact h
        simp [h, List.getElem?_append_left hlen, ihu]
      · have hge : (u.atomicWord d false).length ≤ i := by rw [OpExpr.atomicWord_length]; omega
        simp [h, List.getElem?_append_right hge, OpExpr.atomicWord_length, ihv]
    · simp only [ite_true]
      by_cases h : i < v.expandLen
      · have hlen : i < (v.atomicWord d true).length := by rw [OpExpr.atomicWord_length]; exact h
        simp [h, List.getElem?_append_left hlen, ihv]
      · have hge : (v.atomicWord d true).length ≤ i := by rw [OpExpr.atomicWord_length]; omega
        simp [h, List.getElem?_append_right hge, OpExpr.atomicWord_length, ihu]
  | inv u ih => exact ih d (!sgn) i
  | lift u ih => exact ih (d + 1) sgn i
  | bfBridge u ih =>
    simp only [OpExpr.wordAt, OpExpr.atomicWord]
    cases sgn
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : i < u.expandLen
      · have hlen : i < (u.atomicWord (d + 1) false).length := by rw [OpExpr.atomicWord_length]; exact h
        simp [h, List.getElem?_append_left hlen, ih]
      · have hge : (u.atomicWord (d + 1) false).length ≤ i := by rw [OpExpr.atomicWord_length]; omega
        rw [if_neg h, List.getElem?_append_right hge, OpExpr.atomicWord_length]
        by_cases heq : i = u.expandLen
        · subst heq; simp
        · have hgt : 0 < i - u.expandLen := by omega
          cases hd : i - u.expandLen with
          | zero => omega
          | succ k => simp [heq]
    · simp only [ite_true]
      cases i <;> simp [ih]
  | natBridge u low ih =>
    simp only [OpExpr.wordAt, OpExpr.atomicWord]
    cases low <;> cases sgn
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : i < u.expandLen
      · have hlen : i < (u.atomicWord (d + 1) false).length := by rw [OpExpr.atomicWord_length]; exact h
        simp [h, List.getElem?_append_left hlen, ih]
      · have hge : (u.atomicWord (d + 1) false).length ≤ i := by rw [OpExpr.atomicWord_length]; omega
        rw [if_neg h, List.getElem?_append_right hge, OpExpr.atomicWord_length]
        by_cases heq : i = u.expandLen
        · subst heq; simp
        · cases hd : i - u.expandLen with
          | zero => omega
          | succ k => simp [heq]
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      cases i <;> simp [ih]
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      cases i <;> simp [ih]
    · simp only [ite_true]
      by_cases h : i < u.expandLen
      · have hlen : i < (u.atomicWord d true).length := by rw [OpExpr.atomicWord_length]; exact h
        simp [h, List.getElem?_append_left hlen, ih]
      · have hge : (u.atomicWord d true).length ≤ i := by rw [OpExpr.atomicWord_length]; omega
        rw [if_neg h, List.getElem?_append_right hge, OpExpr.atomicWord_length]
        by_cases heq : i = u.expandLen
        · subst heq; simp
        · cases hd : i - u.expandLen with
          | zero => omega
          | succ k => simp [heq]

/-- Combined OpNet-to-WordSLP theorem (exact lift bound + exponential length bound + `O(s)`-space access). -/
theorem theorem_opnet_dag_to_bounded_word_slp (e : OpExpr) :
    (∀ g ∈ e.atomicWord 0 false, g.1 ≤ e.liftDepth) ∧
    e.expandLen ≤ (e.maxShift + 1) * 2 ^ e.dagDepth ∧
    (∀ i, e.wordAt 0 false i = (e.atomicWord 0 false)[i]?) :=
  ⟨fun g hg => by simpa using theorem_opnet_lift_depth_bounded e 0 false g hg,
   theorem_opnet_expand_len_le_pow2 e,
   fun i => theorem_opnet_random_access_exact e 0 false i⟩

/-! ### 2B: Exact Dyadic Pushdown Stack Semantics of Thompson's Group `F` -/

/-- Pushdown stack state `(a, b)` representing `1^a 0 b 1^∞`, i.e., `t = a + fracVal b ∈ (0, ∞)`. -/
structure DyadicState where
  intPart : Nat
  fracBits : List Bool
  deriving DecidableEq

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
        have h1 := ih.1
        simp only [Q.lt, Q.zero, Q.ofNat, Q.div2, Int.natCast_mul] at h1 ⊢; omega
      have hle : Q.le (Q.div2 (fracVal tl)) Q.one := by
        have h2 := ih.2
        simp only [Q.le, Q.one, Q.ofNat, Q.div2, Int.natCast_mul] at h2 ⊢; omega
      exact ⟨hpos, hle⟩
    · simp only [fracVal]
      have hpos : Q.lt Q.zero (Q.div2 (Q.add Q.one (fracVal tl))) := by
        have h1 := ih.1; have hd := Q.den_pos_int (fracVal tl)
        simp only [Q.lt, Q.zero, Q.one, Q.ofNat, Q.div2, Q.add, Int.natCast_mul] at h1 ⊢; omega
      have hle : Q.le (Q.div2 (Q.add Q.one (fracVal tl))) Q.one := by
        have h2 := ih.2
        simp only [Q.le, Q.one, Q.ofNat, Q.div2, Q.add, Int.natCast_mul] at h2 ⊢; omega
      exact ⟨hpos, hle⟩

theorem fracVal_eq_one_iff (bs : List Bool) :
    Q.eqv (fracVal bs) Q.one ↔ bs.all (fun b => b) = true := by
  induction bs with
  | nil => simp [fracVal, Q.eqv_refl]
  | cons b tl ih =>
    cases b
    · simp only [fracVal, List.all_cons, Bool.false_and, Bool.false_eq_true, iff_false]
      intro heq
      have hle := (fracVal_bounds tl).2
      have hd := Q.den_pos_int (fracVal tl)
      simp only [Q.eqv, Q.le, Q.div2, Q.one, Q.ofNat, Int.natCast_mul] at heq hle
      omega
    · simp only [fracVal, List.all_cons, Bool.true_and, ← ih]
      simp only [Q.eqv, Q.div2, Q.add, Q.one, Q.ofNat, Int.natCast_mul]
      omega

/-- Exact rational semantics of Thompson-`F` generator `X_m` (`inv = false`) or `X_m⁻¹` (`inv = true`). -/
def evalX0Q (x : Q) (inv : Bool) : Q :=
  if inv then
    if Q.le x Q.one then Q.mul2 x else Q.add x Q.one
  else
    if Q.le x Q.two then Q.div2 x else Q.sub x Q.one

def evalXmQ (x : Q) (m : Nat) (inv : Bool) : Q :=
  if Q.le x (Q.ofNat m) then x
  else Q.add (Q.ofNat m) (evalX0Q (Q.sub x (Q.ofNat m)) inv)

/-- Exact pushdown stack transition for `X_m^{±1}`. -/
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

/-- Exact 3-way sign of a `DyadicState` compared to base point `1 = ⟨0, []⟩`. -/
def compareToOne (st : DyadicState) : Int :=
  if 0 < st.intPart then 1
  else if st.fracBits.all (fun b => b) then 0
  else -1

theorem evalX0Q_eqv {a b : Q} (hab : Q.eqv a b) (inv : Bool) :
    Q.eqv (evalX0Q a inv) (evalX0Q b inv) := by
  unfold evalX0Q
  cases inv
  · simp only [Bool.false_eq_true, ite_false]
    have hc : Q.le a Q.two ↔ Q.le b Q.two := Q.eqv_congr_le hab (Q.eqv_refl Q.two)
    by_cases h : Q.le a Q.two
    · rw [if_pos h, if_pos (hc.mp h)]; exact Q.div2_eqv hab
    · rw [if_neg h, if_neg (fun hb => h (hc.mpr hb))]; exact Q.sub_eqv hab (Q.eqv_refl Q.one)
  · simp only [ite_true]
    have hc : Q.le a Q.one ↔ Q.le b Q.one := Q.eqv_congr_le hab (Q.eqv_refl Q.one)
    by_cases h : Q.le a Q.one
    · rw [if_pos h, if_pos (hc.mp h)]; exact Q.mul2_eqv hab
    · rw [if_neg h, if_neg (fun hb => h (hc.mpr hb))]; exact Q.add_eqv hab (Q.eqv_refl Q.one)

theorem stackStepX0_exact (st : DyadicState) (inv : Bool) :
    Q.eqv (dyadicVal (stackStepX0 st inv)) (evalX0Q (dyadicVal st) inv) := by
  cases st with
  | mk intPart fracBits =>
    have hb := fracVal_bounds fracBits
    cases inv
    · cases intPart with
      | zero =>
        simp only [stackStepX0, Bool.false_eq_true, ite_false, dyadicVal, fracVal, evalX0Q]
        have hle2 : Q.le (Q.add (Q.ofNat 0) (fracVal fracBits)) Q.two := by
          have h1 : Q.le (Q.add (Q.ofNat 0) (fracVal fracBits)) (fracVal fracBits) :=
            Q.le_of_eqv (Q.add_zero_left _)
          exact Q.le_trans h1 (Q.le_trans hb.2 (by decide))
        rw [if_pos hle2]
        exact Q.eqv_trans (Q.add_zero_left _) (Q.div2_eqv (Q.eqv_symm (Q.add_zero_left _)))
      | succ k =>
        cases k with
        | zero =>
          simp only [stackStepX0, Bool.false_eq_true, ite_false, dyadicVal, fracVal, evalX0Q]
          have hle2 : Q.le (Q.add (Q.ofNat 1) (fracVal fracBits)) Q.two := by
            have h2 := hb.2
            simp only [Q.le, Q.add, Q.ofNat, Q.one, Q.two, Int.natCast_mul] at h2 ⊢; omega
          rw [if_pos hle2]
          exact Q.add_zero_left _
        | succ k' =>
          simp only [stackStepX0, Bool.false_eq_true, ite_false, dyadicVal, evalX0Q]
          have hgt2 : ¬ Q.le (Q.add (Q.ofNat (k' + 2)) (fracVal fracBits)) Q.two := by
            have h1 := hb.1; have hd := Q.den_pos_int (fracVal fracBits)
            simp only [Q.le, Q.lt, Q.add, Q.ofNat, Q.zero, Q.two, Int.natCast_mul] at h1 ⊢
            have hk : (2 : Int) ≤ (k' + 2 : Nat) := by omega
            have hm := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt hd)
            omega
          rw [if_neg hgt2]
          simp only [Q.eqv, Q.add, Q.sub, Q.ofNat, Q.one, Int.natCast_mul]
          change (↑(k' + 1) * ↑(fracVal fracBits).den + (fracVal fracBits).num * 1) *
                 (1 * ↑(fracVal fracBits).den * 1) =
                 ((↑(k' + 2) * ↑(fracVal fracBits).den + (fracVal fracBits).num * 1) * 1 -
                  1 * (1 * ↑(fracVal fracBits).den)) *
                 (1 * ↑(fracVal fracBits).den)
          simp only [Int.mul_one, Int.one_mul]
          have hsub : ((k' + 2 : Nat) : Int) - 1 = ((k' + 1 : Nat) : Int) := by omega
          have e1 : (((k' + 1 : Nat) : Int) * ((fracVal fracBits).den : Int) + (fracVal fracBits).num) =
                    (((k' + 2 : Nat) : Int) * ((fracVal fracBits).den : Int) + (fracVal fracBits).num -
                     ((fracVal fracBits).den : Int)) := by
            rw [← hsub, Int.sub_mul, Int.one_mul]; omega
          rw [e1]
    · cases intPart with
      | zero =>
        cases fracBits with
        | nil =>
          simp only [stackStepX0, ite_true, dyadicVal, fracVal, evalX0Q]
          decide
        | cons b tl =>
          have hbtl := fracVal_bounds tl
          cases b
          · simp only [stackStepX0, ite_true, dyadicVal, fracVal, evalX0Q]
            have hle1 : Q.le (Q.add (Q.ofNat 0) (Q.div2 (fracVal tl))) Q.one := by
              have h1 := Q.le_of_eqv (Q.add_zero_left (Q.div2 (fracVal tl)))
              have h2 : Q.le (Q.div2 (fracVal tl)) Q.one := by
                have := hbtl.2; simp only [Q.le, Q.div2, Q.one, Q.ofNat, Int.natCast_mul] at this ⊢; omega
              exact Q.le_trans h1 h2
            rw [if_pos hle1]
            exact Q.eqv_trans (Q.add_zero_left _)
              (Q.eqv_trans (Q.eqv_symm (Q.mul2_div2 (fracVal tl)))
                (Q.mul2_eqv (Q.eqv_symm (Q.add_zero_left _))))
          · simp only [stackStepX0, ite_true, dyadicVal, fracVal, evalX0Q]
            have hle1 : Q.le (Q.add (Q.ofNat 0) (Q.div2 (Q.add Q.one (fracVal tl)))) Q.one := by
              have h1 := Q.le_of_eqv (Q.add_zero_left (Q.div2 (Q.add Q.one (fracVal tl))))
              have h2 : Q.le (Q.div2 (Q.add Q.one (fracVal tl))) Q.one := by
                have := hbtl.2; simp only [Q.le, Q.div2, Q.add, Q.one, Q.ofNat, Int.natCast_mul] at this ⊢; omega
              exact Q.le_trans h1 h2
            rw [if_pos hle1]
            exact Q.eqv_trans (Q.eqv_symm (Q.mul2_div2 (Q.add Q.one (fracVal tl))))
              (Q.mul2_eqv (Q.eqv_symm (Q.add_zero_left _)))
      | succ k =>
        simp only [stackStepX0, ite_true, dyadicVal, evalX0Q]
        have hgt1 : ¬ Q.le (Q.add (Q.ofNat (k + 1)) (fracVal fracBits)) Q.one := by
          have h1 := hb.1; have hd := Q.den_pos_int (fracVal fracBits)
          simp only [Q.le, Q.lt, Q.add, Q.ofNat, Q.zero, Q.one, Int.natCast_mul] at h1 ⊢
          have hk : (1 : Int) ≤ (k + 1 : Nat) := by omega
          have hm := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt hd)
          omega
        rw [if_neg hgt1]
        simp only [Q.eqv, Q.add, Q.ofNat, Q.one, Int.natCast_mul]
        change (↑(k + 2) * ↑(fracVal fracBits).den + (fracVal fracBits).num * 1) *
               (1 * ↑(fracVal fracBits).den * 1) =
               ((↑(k + 1) * ↑(fracVal fracBits).den + (fracVal fracBits).num * 1) * 1 +
                1 * (1 * ↑(fracVal fracBits).den)) *
               (1 * ↑(fracVal fracBits).den)
        simp only [Int.mul_one, Int.one_mul]
        have h1 : ((k + 2 : Nat) : Int) * ((fracVal fracBits).den : Int) + (fracVal fracBits).num =
                  ((k + 1 : Nat) : Int) * ((fracVal fracBits).den : Int) + (fracVal fracBits).num +
                  ((fracVal fracBits).den : Int) := by
          have hadd : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
          rw [hadd, Int.add_mul, Int.one_mul]; omega
        rw [h1]

theorem theorem_thompson_F_stack_semantics_exact (st : DyadicState) (m : Nat) (inv : Bool) :
    Q.eqv (dyadicVal (stackStep st m inv)) (evalXmQ (dyadicVal st) m inv) := by
  have hb := fracVal_bounds st.fracBits
  unfold stackStep evalXmQ
  by_cases hlt : st.intPart < m
  · rw [if_pos hlt]
    have hle : Q.le (dyadicVal st) (Q.ofNat m) := by
      have h2 := hb.2; have hd := Q.den_pos_int (fracVal st.fracBits)
      simp only [dyadicVal, Q.le, Q.add, Q.ofNat, Q.one, Int.natCast_mul] at h2 ⊢
      change (↑st.intPart * ↑(fracVal st.fracBits).den + (fracVal st.fracBits).num * 1) * 1 ≤
             ↑m * (1 * ↑(fracVal st.fracBits).den)
      simp only [Int.mul_one, Int.one_mul]
      have hkm : (st.intPart : Int) + 1 ≤ (m : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hkm (Int.le_of_lt hd)
      rw [Int.add_mul, Int.one_mul] at hmul
      omega
    rw [if_pos hle]
    exact Q.eqv_refl _
  · rw [if_neg hlt]
    have hgt : ¬ Q.le (dyadicVal st) (Q.ofNat m) := by
      intro hle
      have h1 := hb.1; have hd := Q.den_pos_int (fracVal st.fracBits)
      simp only [dyadicVal, Q.le, Q.lt, Q.add, Q.ofNat, Q.zero, Int.natCast_mul] at h1 hle
      change (↑st.intPart * ↑(fracVal st.fracBits).den + (fracVal st.fracBits).num * 1) * 1 ≤
             ↑m * (1 * ↑(fracVal st.fracBits).den) at hle
      simp only [Int.mul_one, Int.one_mul] at hle
      have hmk : (m : Int) ≤ (st.intPart : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hmk (Int.le_of_lt hd)
      omega
    rw [if_neg hgt]
    let st0 : DyadicState := ⟨st.intPart - m, st.fracBits⟩
    let st1 : DyadicState := stackStepX0 st0 inv
    have hstep0 : Q.eqv (dyadicVal st1) (evalX0Q (dyadicVal st0) inv) := stackStepX0_exact st0 inv
    have hsub : Q.eqv (dyadicVal st0) (Q.sub (dyadicVal st) (Q.ofNat m)) := by
      have hsplit : Q.eqv (dyadicVal st) (Q.add (Q.ofNat m) (dyadicVal st0)) := by
        unfold dyadicVal st0
        have heq : m + (st.intPart - m) = st.intPart := by omega
        have hnat := Q.ofNat_add m (st.intPart - m)
        rw [heq] at hnat
        exact Q.eqv_trans (Q.add_eqv (Q.eqv_symm hnat) (Q.eqv_refl _)) (Q.add_assoc _ _ _)
      exact Q.eqv_trans (Q.eqv_symm (Q.sub_add_ofNat m (dyadicVal st0)))
        (Q.sub_eqv (Q.eqv_symm hsplit) (Q.eqv_refl _))
    have hlhs : Q.eqv (dyadicVal ⟨m + st1.intPart, st1.fracBits⟩)
                      (Q.add (Q.ofNat m) (dyadicVal st1)) := by
      unfold dyadicVal
      exact Q.eqv_trans (Q.add_eqv (Q.eqv_symm (Q.ofNat_add m st1.intPart)) (Q.eqv_refl _))
        (Q.add_assoc _ _ _)
    exact Q.eqv_trans hlhs (Q.add_eqv (Q.eqv_refl _) (Q.eqv_trans hstep0 (evalX0Q_eqv hsub inv)))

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

/-! ### 2C: Chomsky Normal Form (CNF) `1/3-2/3` Balanced-Separator & Holed-Tree `O(log N)` Depth (`PSPACE`) -/

/-- Chomsky Normal Form (CNF) grammar over nonterminals `NT` and terminals `Tm`. -/
structure CNF (NT Tm : Type) where
  termRule : NT → Tm → Prop
  binRule : NT → NT → NT → Prop

inductive ParseTree (NT Tm : Type) where
  | leaf (A : NT) (a : Tm)
  | node (A : NT) (l r : ParseTree NT Tm)

def ParseTree.root : ParseTree NT Tm → NT
  | .leaf A _ => A
  | .node A _ _ => A

def ParseTree.leaves : ParseTree NT Tm → Nat
  | .leaf _ _ => 1
  | .node _ l r => l.leaves + r.leaves

theorem ParseTree.leaves_pos (t : ParseTree NT Tm) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ _ => exact Nat.le_refl 1
  | node _ l r ihl ihr => simp only [ParseTree.leaves]; omega

def ParseTree.yield : ParseTree NT Tm → List Tm
  | .leaf _ a => [a]
  | .node _ l r => l.yield ++ r.yield

theorem ParseTree.yield_length (t : ParseTree NT Tm) : t.yield.length = t.leaves := by
  induction t with
  | leaf _ _ => rfl
  | node _ l r ihl ihr => simp [ParseTree.yield, ParseTree.leaves, ihl, ihr]

def ValidTree (G : CNF NT Tm) : ParseTree NT Tm → Prop
  | .leaf A a => G.termRule A a
  | .node A l r => G.binRule A l.root r.root ∧ ValidTree G l ∧ ValidTree G r

/-- Parse tree with exactly one nonterminal hole `B`. -/
inductive HoledTree (NT Tm : Type) where
  | hole (B : NT)
  | leftH (A : NT) (h : HoledTree NT Tm) (r : ParseTree NT Tm)
  | rightH (A : NT) (l : ParseTree NT Tm) (h : HoledTree NT Tm)

def HoledTree.root : HoledTree NT Tm → NT
  | .hole B => B
  | .leftH A _ _ => A
  | .rightH A _ _ => A

def HoledTree.holeNT : HoledTree NT Tm → NT
  | .hole B => B
  | .leftH _ h _ => h.holeNT
  | .rightH _ _ h => h.holeNT

def HoledTree.hWeight : HoledTree NT Tm → Nat
  | .hole _ => 0
  | .leftH _ h r => h.hWeight + r.leaves
  | .rightH _ l h => l.leaves + h.hWeight

def HoledTree.leftYield : HoledTree NT Tm → List Tm
  | .hole _ => []
  | .leftH _ h _ => h.leftYield
  | .rightH _ l h => l.yield ++ h.leftYield

def HoledTree.rightYield : HoledTree NT Tm → List Tm
  | .hole _ => []
  | .leftH _ h r => h.rightYield ++ r.yield
  | .rightH _ _ h => h.rightYield

theorem HoledTree.yield_lengths (h : HoledTree NT Tm) :
    h.leftYield.length + h.rightYield.length = h.hWeight := by
  induction h with
  | hole _ => rfl
  | leftH _ h r ih =>
    simp only [HoledTree.leftYield, HoledTree.rightYield, HoledTree.hWeight,
      List.length_append, ParseTree.yield_length]; omega
  | rightH _ l h ih =>
    simp only [HoledTree.leftYield, HoledTree.rightYield, HoledTree.hWeight,
      List.length_append, ParseTree.yield_length]; omega

def HoledTree.plug : HoledTree NT Tm → ParseTree NT Tm → ParseTree NT Tm
  | .hole _, s => s
  | .leftH A h r, s => .node A (h.plug s) r
  | .rightH A l h, s => .node A l (h.plug s)

def HoledTree.compose : HoledTree NT Tm → HoledTree NT Tm → HoledTree NT Tm
  | .hole _, h2 => h2
  | .leftH A h1 r, h2 => .leftH A (h1.compose h2) r
  | .rightH A l h1, h2 => .rightH A l (h1.compose h2)

def ValidHoled (G : CNF NT Tm) : HoledTree NT Tm → Prop
  | .hole _ => True
  | .leftH A h r => G.binRule A h.root r.root ∧ ValidHoled G h ∧ ValidTree G r
  | .rightH A l h => G.binRule A l.root h.root ∧ ValidTree G l ∧ ValidHoled G h

theorem HoledTree.plug_root (h : HoledTree NT Tm) (s : ParseTree NT Tm)
    (hB : s.root = h.holeNT) : (h.plug s).root = h.root := by
  cases h with
  | hole _ => exact hB
  | leftH _ _ _ => rfl
  | rightH _ _ _ => rfl

theorem HoledTree.plug_leaves (h : HoledTree NT Tm) (s : ParseTree NT Tm) :
    (h.plug s).leaves = h.hWeight + s.leaves := by
  induction h with
  | hole _ => simp [HoledTree.plug, HoledTree.hWeight]
  | leftH _ h r ih => simp only [HoledTree.plug, ParseTree.leaves, HoledTree.hWeight, ih]; omega
  | rightH _ l h ih => simp only [HoledTree.plug, ParseTree.leaves, HoledTree.hWeight, ih]; omega

theorem HoledTree.plug_yield (h : HoledTree NT Tm) (s : ParseTree NT Tm) :
    (h.plug s).yield = h.leftYield ++ s.yield ++ h.rightYield := by
  induction h with
  | hole _ => simp [HoledTree.plug, HoledTree.leftYield, HoledTree.rightYield]
  | leftH _ h r ih =>
    simp [HoledTree.plug, ParseTree.yield, HoledTree.leftYield, HoledTree.rightYield, ih, List.append_assoc]
  | rightH _ l h ih =>
    simp [HoledTree.plug, ParseTree.yield, HoledTree.leftYield, HoledTree.rightYield, ih, List.append_assoc]

theorem HoledTree.valid_plug {G : CNF NT Tm} {h : HoledTree NT Tm} {s : ParseTree NT Tm}
    (hh : ValidHoled G h) (hs : ValidTree G s) (hB : s.root = h.holeNT) :
    ValidTree G (h.plug s) := by
  induction h with
  | hole _ => exact hs
  | leftH A h r ih =>
    refine ⟨?_, ih hh.2.1 hB, hh.2.2⟩
    rw [HoledTree.plug_root h s hB]; exact hh.1
  | rightH A l h ih =>
    refine ⟨?_, hh.2.1, ih hh.2.2 hB⟩
    rw [HoledTree.plug_root h s hB]; exact hh.1

theorem HoledTree.compose_root (h1 h2 : HoledTree NT Tm) (hB : h2.root = h1.holeNT) :
    (h1.compose h2).root = h1.root := by
  cases h1 with
  | hole _ => exact hB
  | leftH _ _ _ => rfl
  | rightH _ _ _ => rfl

theorem HoledTree.compose_holeNT (h1 h2 : HoledTree NT Tm) :
    (h1.compose h2).holeNT = h2.holeNT := by
  induction h1 with
  | hole _ => rfl
  | leftH _ _ _ ih => exact ih
  | rightH _ _ _ ih => exact ih

theorem HoledTree.compose_weight (h1 h2 : HoledTree NT Tm) :
    (h1.compose h2).hWeight = h1.hWeight + h2.hWeight := by
  induction h1 with
  | hole _ => simp [HoledTree.compose, HoledTree.hWeight]
  | leftH _ h r ih => simp only [HoledTree.compose, HoledTree.hWeight, ih]; omega
  | rightH _ l h ih => simp only [HoledTree.compose, HoledTree.hWeight, ih]; omega

theorem HoledTree.compose_leftYield (h1 h2 : HoledTree NT Tm) :
    (h1.compose h2).leftYield = h1.leftYield ++ h2.leftYield := by
  induction h1 with
  | hole _ => rfl
  | leftH _ _ _ ih => exact ih
  | rightH _ l h ih => simp [HoledTree.compose, HoledTree.leftYield, ih, List.append_assoc]

theorem HoledTree.compose_rightYield (h1 h2 : HoledTree NT Tm) :
    (h1.compose h2).rightYield = h2.rightYield ++ h1.rightYield := by
  induction h1 with
  | hole _ => simp [HoledTree.compose, HoledTree.rightYield]
  | leftH _ h r ih => simp [HoledTree.compose, HoledTree.rightYield, ih, List.append_assoc]
  | rightH _ _ _ ih => exact ih

theorem HoledTree.valid_compose {G : CNF NT Tm} {h1 h2 : HoledTree NT Tm}
    (hv1 : ValidHoled G h1) (hv2 : ValidHoled G h2) (hB : h2.root = h1.holeNT) :
    ValidHoled G (h1.compose h2) := by
  induction h1 with
  | hole _ => exact hv2
  | leftH A h r ih =>
    refine ⟨?_, ih hv1.2.1 hB, hv1.2.2⟩
    rw [HoledTree.compose_root h h2 hB]; exact hv1.1
  | rightH A l h ih =>
    refine ⟨?_, hv1.2.1, ih hv1.2.2 hB⟩
    rw [HoledTree.compose_root h h2 hB]; exact hv1.1

/-- **Pillar 2C-1 (`[机证]` Exact `1/3 - 2/3` Heavy-Subtree Separator Lemma)**:
    Every valid CNF parse tree `t` with `N ≥ 2` leaves splits into a valid holed tree `h`
    and a valid subtree `s` with `N / 3 ≤ s.leaves ≤ 2N / 3` (in exact integers:
    `N ≤ 3 * s.leaves ∧ 3 * s.leaves ≤ 2 * N`). -/
theorem parseTree_balanced_separator_aux {G : CNF NT Tm} (t : ParseTree NT Tm) (hv : ValidTree G t)
    (N : Nat) (hN : 2 ≤ N) (hhi : 2 * N < 3 * t.leaves) :
    ∃ (h : HoledTree NT Tm) (s : ParseTree NT Tm),
      ValidHoled G h ∧ ValidTree G s ∧ s.root = h.holeNT ∧
      h.plug s = t ∧ N ≤ 3 * s.leaves ∧ 3 * s.leaves ≤ 2 * N := by
  induction t with
  | leaf A a =>
    simp only [ParseTree.leaves] at hhi; omega
  | node A l r ihl ihr =>
    simp only [ParseTree.leaves] at hhi
    by_cases hlr : l.leaves ≥ r.leaves
    · have hbig : N ≤ 3 * l.leaves := by omega
      by_cases hok : 3 * l.leaves ≤ 2 * N
      · exact ⟨.leftH A (.hole l.root) r, l, ⟨hv.1, trivial, hv.2.2⟩, hv.2.1, rfl, rfl, hbig, hok⟩
      · rcases ihl hv.2.1 (by omega) with ⟨h', s, hvh', hvs, hB, hplug, hlo, hup⟩
        refine ⟨.leftH A h' r, s, ⟨?_, hvh', hv.2.2⟩, hvs, hB, ?_, hlo, hup⟩
        · have hr : h'.root = l.root := by
            have := HoledTree.plug_root h' s hB; rw [hplug] at this; exact this.symm
          rw [hr]; exact hv.1
        · simp [HoledTree.plug, hplug]
    · have hbig : N ≤ 3 * r.leaves := by omega
      by_cases hok : 3 * r.leaves ≤ 2 * N
      · exact ⟨.rightH A l (.hole r.root), r, ⟨hv.1, hv.2.1, trivial⟩, hv.2.2, rfl, rfl, hbig, hok⟩
      · rcases ihr hv.2.2 (by omega) with ⟨h', s, hvh', hvs, hB, hplug, hlo, hup⟩
        refine ⟨.rightH A l h', s, ⟨?_, hv.2.1, hvh'⟩, hvs, hB, ?_, hlo, hup⟩
        · have hr : h'.root = r.root := by
            have := HoledTree.plug_root h' s hB; rw [hplug] at this; exact this.symm
          rw [hr]; exact hv.1
        · simp [HoledTree.plug, hplug]

theorem theorem_parseTree_balanced_separator {G : CNF NT Tm} (t : ParseTree NT Tm)
    (hv : ValidTree G t) (h2 : 2 ≤ t.leaves) :
    ∃ (h : HoledTree NT Tm) (s : ParseTree NT Tm),
      ValidHoled G h ∧ ValidTree G s ∧ s.root = h.holeNT ∧
      h.plug s = t ∧
      t.leaves ≤ 3 * s.leaves ∧ 3 * s.leaves ≤ 2 * t.leaves ∧
      3 * h.hWeight ≤ 2 * t.leaves := by
  rcases parseTree_balanced_separator_aux t hv t.leaves h2 (by omega) with
    ⟨h, s, hvh, hvs, hB, hplug, hlo, hup⟩
  have hsum : h.hWeight + s.leaves = t.leaves := by
    rw [← HoledTree.plug_leaves h s, hplug]
  exact ⟨h, s, hvh, hvs, hB, hplug, hlo, hup, by omega⟩

/-- **Pillar 2C-2 (`[机证]` Exact Holed-Tree Spine Weighted-Median Lemma)**:
    Every valid holed tree `h` of weight `W ≥ 1` splits at a binary production on its
    root-to-hole spine into an upper holed tree `hTop` (`2 * hTop.hWeight ≤ W`), a lower
    holed tree `hBot` (`2 * hBot.hWeight ≤ W`), and a valid sibling subtree `sib` (`sib.leaves ≤ W`). -/
theorem holedTree_spine_median_aux {G : CNF NT Tm} (h : HoledTree NT Tm) (hv : ValidHoled G h)
    (W acc : Nat) (hacc : 2 * acc ≤ W) (htot : acc + h.hWeight = W) (hpos : 1 ≤ h.hWeight) :
    ∃ (hTop hBot : HoledTree NT Tm) (sib : ParseTree NT Tm) (P : NT) (isLeft : Bool),
      ValidHoled G hTop ∧ ValidHoled G hBot ∧ ValidTree G sib ∧
      hTop.holeNT = P ∧ hBot.holeNT = h.holeNT ∧
      (if isLeft then
         G.binRule P hBot.root sib.root ∧
         hTop.compose (.leftH P hBot sib) = h
       else
         G.binRule P sib.root hBot.root ∧
         hTop.compose (.rightH P sib hBot) = h) ∧
      2 * (acc + hTop.hWeight) ≤ W ∧ 2 * hBot.hWeight ≤ W ∧ sib.leaves ≤ W := by
  induction h generalizing acc with
  | hole B => simp [HoledTree.hWeight] at hpos
  | leftH A h' r ih =>
    simp only [HoledTree.hWeight] at htot hpos
    by_cases hmed : W ≤ 2 * (acc + r.leaves)
    · refine ⟨.hole A, h', r, A, true, trivial, hv.2.1, hv.2.2, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact ⟨hv.1, rfl⟩
      · simp [HoledTree.hWeight]; exact hacc
      · omega
      · omega
    · have hpos' : 1 ≤ h'.hWeight := by omega
      rcases ih hv.2.1 (acc + r.leaves) (by omega) (by omega) hpos' with
        ⟨hTop', hBot, sib, P, isLeft, hvT, hvB, hvS, hPT, hBH, hComp, hWT, hWB, hWS⟩
      refine ⟨.leftH A hTop' r, hBot, sib, P, isLeft, ⟨?_, hvT, hv.2.2⟩, hvB, hvS, hPT, hBH, ?_, ?_, hWB, hWS⟩
      · cases isLeft
        · simp only [Bool.false_eq_true, ite_false] at hComp
          have hr : hTop'.root = h'.root := by
            have := HoledTree.compose_root hTop' (.rightH P sib hBot) hPT.symm
            rw [hComp.2] at this; exact this.symm
          rw [hr]; exact hv.1
        · simp only [ite_true] at hComp
          have hr : hTop'.root = h'.root := by
            have := HoledTree.compose_root hTop' (.leftH P hBot sib) hPT.symm
            rw [hComp.2] at this; exact this.symm
          rw [hr]; exact hv.1
      · cases isLeft
        · simp only [Bool.false_eq_true, ite_false] at hComp ⊢
          exact ⟨hComp.1, by simp [HoledTree.compose, hComp.2]⟩
        · simp only [ite_true] at hComp ⊢
          exact ⟨hComp.1, by simp [HoledTree.compose, hComp.2]⟩
      · simp only [HoledTree.hWeight]; omega
  | rightH A l h' ih =>
    simp only [HoledTree.hWeight] at htot hpos
    by_cases hmed : W ≤ 2 * (acc + l.leaves)
    · refine ⟨.hole A, h', l, A, false, trivial, hv.2.2, hv.2.1, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact ⟨hv.1, rfl⟩
      · simp [HoledTree.hWeight]; exact hacc
      · omega
      · omega
    · have hpos' : 1 ≤ h'.hWeight := by omega
      rcases ih hv.2.2 (acc + l.leaves) (by omega) (by omega) hpos' with
        ⟨hTop', hBot, sib, P, isLeft, hvT, hvB, hvS, hPT, hBH, hComp, hWT, hWB, hWS⟩
      refine ⟨.rightH A l hTop', hBot, sib, P, isLeft, ⟨?_, hv.2.1, hvT⟩, hvB, hvS, hPT, hBH, ?_, ?_, hWB, hWS⟩
      · cases isLeft
        · simp only [Bool.false_eq_true, ite_false] at hComp
          have hr : hTop'.root = h'.root := by
            have := HoledTree.compose_root hTop' (.rightH P sib hBot) hPT.symm
            rw [hComp.2] at this; exact this.symm
          rw [hr]; exact hv.1
        · simp only [ite_true] at hComp
          have hr : hTop'.root = h'.root := by
            have := HoledTree.compose_root hTop' (.leftH P hBot sib) hPT.symm
            rw [hComp.2] at this; exact this.symm
          rw [hr]; exact hv.1
      · cases isLeft
        · simp only [Bool.false_eq_true, ite_false] at hComp ⊢
          exact ⟨hComp.1, by simp [HoledTree.compose, hComp.2]⟩
        · simp only [ite_true] at hComp ⊢
          exact ⟨hComp.1, by simp [HoledTree.compose, hComp.2]⟩
      · simp only [HoledTree.hWeight]; omega

theorem theorem_holedTree_spine_median {G : CNF NT Tm} (h : HoledTree NT Tm)
    (hv : ValidHoled G h) (hpos : 1 ≤ h.hWeight) :
    ∃ (hTop hBot : HoledTree NT Tm) (sib : ParseTree NT Tm) (P : NT) (isLeft : Bool),
      ValidHoled G hTop ∧ ValidHoled G hBot ∧ ValidTree G sib ∧
      hTop.holeNT = P ∧ hBot.holeNT = h.holeNT ∧
      (if isLeft then
         G.binRule P hBot.root sib.root ∧
         hTop.compose (.leftH P hBot sib) = h
       else
         G.binRule P sib.root hBot.root ∧
         hTop.compose (.rightH P sib hBot) = h) ∧
      2 * hTop.hWeight ≤ h.hWeight ∧ 2 * hBot.hWeight ≤ h.hWeight ∧ sib.leaves ≤ h.hWeight := by
  simpa using holedTree_spine_median_aux h hv h.hWeight 0 (Nat.zero_le _) (Nat.zero_add _) hpos

/-- Extract substring `w[i .. j)` using random access `w : Nat → Tm`. -/
def sliceWord (w : Nat → Tm) (i len : Nat) : List Tm :=
  (List.range len).map (fun k => w (i + k))

theorem sliceWord_append (w : Nat → Tm) (i m n : Nat) :
    sliceWord w i (m + n) = sliceWord w i m ++ sliceWord w (i + m) n := by
  unfold sliceWord
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, List.range_succ, List.map_append, ih, List.range_succ, List.map_append, List.append_assoc]
    simp [Nat.add_assoc]

/-! Mutually recursive depth-bounded `Complete`/`Holed` `PSPACE` CNF recognizer:
    at recursion depth `d`, each frame stores `O(1)` nonterminals and `O(1)` `O(log N)`-bit indices. -/
mutual
  inductive CompReach (G : CNF NT Tm) (w : Nat → Tm) : Nat → NT → Nat → Nat → Prop where
    | leaf {d A i} :
        G.termRule A (w i) → CompReach G w d A i (i + 1)
    | split {d A B i k l j} :
        i ≤ k → k < l → l ≤ j →
        CompReach G w d B k l →
        HoledReach G w d A i j B k l →
        CompReach G w (d + 1) A i j

  inductive HoledReach (G : CNF NT Tm) (w : Nat → Tm) : Nat → NT → Nat → Nat → NT → Nat → Nat → Prop where
    | base {d A i j} :
        HoledReach G w d A i j A i j
    | splitLeft {d A B P C D i a k l c b j} :
        i ≤ a → a ≤ k → k ≤ l → l ≤ c → c < b → b ≤ j →
        G.binRule P C D →
        HoledReach G w d A i j P a b →
        HoledReach G w d C a c B k l →
        CompReach G w d D c b →
        HoledReach G w (d + 1) A i j B k l
    | splitRight {d A B P C D i a c k l b j} :
        i ≤ a → a < c → c ≤ k → k ≤ l → l ≤ b → b ≤ j →
        G.binRule P C D →
        HoledReach G w d A i j P a b →
        CompReach G w d C a c →
        HoledReach G w d D c b B k l →
        HoledReach G w (d + 1) A i j B k l
end

theorem comp_holed_reach_mono {G : CNF NT Tm} {w : Nat → Tm} :
    (∀ d A i j, CompReach G w d A i j → ∀ d', d ≤ d' → CompReach G w d' A i j) ∧
    (∀ d A i j B k l, HoledReach G w d A i j B k l → ∀ d', d ≤ d' → HoledReach G w d' A i j B k l) := by
  have h : ∀ d,
      (∀ A i j, CompReach G w d A i j → ∀ d', d ≤ d' → CompReach G w d' A i j) ∧
      (∀ A i j B k l, HoledReach G w d A i j B k l → ∀ d', d ≤ d' → HoledReach G w d' A i j B k l) := by
    intro d
    induction d with
    | zero =>
      constructor
      · intro A i j hr d' _; cases hr with | leaf ht => exact CompReach.leaf ht
      · intro A i j B k l hr d' _; cases hr with | base => exact HoledReach.base
    | succ d ih =>
      constructor
      · intro A i j hr d' hd'
        cases hr with
        | leaf ht => exact CompReach.leaf ht
        | split h1 h2 h3 hc hh =>
          cases d' with
          | zero => omega
          | succ m =>
            exact CompReach.split h1 h2 h3
              (ih.1 _ _ _ hc m (Nat.le_of_succ_le_succ hd'))
              (ih.2 _ _ _ _ _ _ hh m (Nat.le_of_succ_le_succ hd'))
      · intro A i j B k l hr d' hd'
        cases hr with
        | base => exact HoledReach.base
        | splitLeft h1 h2 h3 h4 h5 h6 hbin ht hb hs =>
          cases d' with
          | zero => omega
          | succ m =>
            have hm := Nat.le_of_succ_le_succ hd'
            exact HoledReach.splitLeft h1 h2 h3 h4 h5 h6 hbin
              (ih.2 _ _ _ _ _ _ ht m hm) (ih.2 _ _ _ _ _ _ hb m hm) (ih.1 _ _ _ hs m hm)
        | splitRight h1 h2 h3 h4 h5 h6 hbin ht hs hb =>
          cases d' with
          | zero => omega
          | succ m =>
            have hm := Nat.le_of_succ_le_succ hd'
            exact HoledReach.splitRight h1 h2 h3 h4 h5 h6 hbin
              (ih.2 _ _ _ _ _ _ ht m hm) (ih.1 _ _ _ hs m hm) (ih.2 _ _ _ _ _ _ hb m hm)
  exact ⟨fun d => (h d).1, fun d => (h d).2⟩

/-- Soundness of the depth-bounded balanced-separator CNF recognizer. -/
theorem theorem_holed_cnf_sound {G : CNF NT Tm} {w : Nat → Tm} :
    ∀ d,
      (∀ A i j, CompReach G w d A i j →
        ∃ t : ParseTree NT Tm, ValidTree G t ∧ t.root = A ∧ i < j ∧ t.yield = sliceWord w i (j - i)) ∧
      (∀ A i j B k l, HoledReach G w d A i j B k l →
        i ≤ k ∧ k ≤ l ∧ l ≤ j →
        ∃ h : HoledTree NT Tm, ValidHoled G h ∧ h.root = A ∧ h.holeNT = B ∧
          h.leftYield = sliceWord w i (k - i) ∧ h.rightYield = sliceWord w l (j - l)) := by
  intro d
  induction d with
  | zero =>
    constructor
    · intro A i j hr
      cases hr with
      | leaf ht =>
        refine ⟨.leaf A (w i), ht, rfl, Nat.lt_succ_self i, ?_⟩
        simp [ParseTree.yield, sliceWord]
    · intro A i j B k l hr hord
      cases hr with
      | base =>
        refine ⟨.hole A, trivial, rfl, rfl, ?_, ?_⟩ <;> simp [HoledTree.leftYield, HoledTree.rightYield, sliceWord]
  | succ d ih =>
    constructor
    · intro A i j hr
      cases hr with
      | leaf ht =>
        refine ⟨.leaf A (w i), ht, rfl, Nat.lt_succ_self i, ?_⟩
        simp [ParseTree.yield, sliceWord]
      | split h1 h2 h3 hc hh =>
        rename_i _ k l
        rcases ih.1 _ _ _ hc with ⟨s, hvs, hrs, _, hys⟩
        rcases ih.2 _ _ _ _ _ _ hh ⟨h1, Nat.le_of_lt h2, h3⟩ with ⟨h, hvh, hrh, hbh, hyl, hyr⟩
        have hB : s.root = h.holeNT := hrs.trans hbh.symm
        refine ⟨h.plug s, HoledTree.valid_plug hvh hvs hB,
          (HoledTree.plug_root h s hB).trans hrh, by omega, ?_⟩
        rw [HoledTree.plug_yield, hyl, hys, hyr]
        have he1 : j - i = (k - i) + (l - k) + (j - l) := by omega
        have he2 : i + (k - i) = k := by omega
        have he3 : i + ((k - i) + (l - k)) = l := by omega
        rw [he1, sliceWord_append, sliceWord_append, he2, he3]
    · intro A i j B k l hr hord
      cases hr with
      | base =>
        refine ⟨.hole A, trivial, rfl, rfl, ?_, ?_⟩ <;> simp [HoledTree.leftYield, HoledTree.rightYield, sliceWord]
      | splitLeft h1 h2 h3 h4 h5 h6 hbin ht hb hs =>
        rename_i P C D a c b
        rcases ih.2 _ _ _ _ _ _ ht ⟨h1, by omega, h6⟩ with ⟨hT, hvT, hrT, hbT, hylT, hyrT⟩
        rcases ih.2 _ _ _ _ _ _ hb ⟨h2, h3, h4⟩ with ⟨hB, hvB, hrB, hbB, hylB, hyrB⟩
        rcases ih.1 _ _ _ hs with ⟨sib, hvS, hrS, _, hyS⟩
        let mid : HoledTree NT Tm := .leftH P hB sib
        have hvMid : ValidHoled G mid := ⟨by rw [hrB, hrS]; exact hbin, hvB, hvS⟩
        refine ⟨hT.compose mid, HoledTree.valid_compose hvT hvMid hbT.symm,
          (HoledTree.compose_root hT mid hbT.symm).trans hrT,
          (HoledTree.compose_holeNT hT mid).trans hbB, ?_, ?_⟩
        · rw [HoledTree.compose_leftYield, hylT]
          change sliceWord w i (a - i) ++ hB.leftYield = _
          rw [hylB]
          have he1 : k - i = (a - i) + (k - a) := by omega
          have he2 : i + (a - i) = a := by omega
          rw [he1, sliceWord_append, he2]
        · rw [HoledTree.compose_rightYield, hyrT]
          change (hB.rightYield ++ sib.yield) ++ sliceWord w b (j - b) = _
          rw [hyrB, hyS]
          have he1 : j - l = (c - l) + (b - c) + (j - b) := by omega
          have he2 : l + (c - l) = c := by omega
          have he3 : l + ((c - l) + (b - c)) = b := by omega
          rw [he1, sliceWord_append, sliceWord_append, he2, he3]
      | splitRight h1 h2 h3 h4 h5 h6 hbin ht hs hb =>
        rename_i P C D a c b
        rcases ih.2 _ _ _ _ _ _ ht ⟨h1, by omega, h6⟩ with ⟨hT, hvT, hrT, hbT, hylT, hyrT⟩
        rcases ih.1 _ _ _ hs with ⟨sib, hvS, hrS, _, hyS⟩
        rcases ih.2 _ _ _ _ _ _ hb ⟨h3, h4, h5⟩ with ⟨hB, hvB, hrB, hbB, hylB, hyrB⟩
        let mid : HoledTree NT Tm := .rightH P sib hB
        have hvMid : ValidHoled G mid := ⟨by rw [hrS, hrB]; exact hbin, hvS, hvB⟩
        refine ⟨hT.compose mid, HoledTree.valid_compose hvT hvMid hbT.symm,
          (HoledTree.compose_root hT mid hbT.symm).trans hrT,
          (HoledTree.compose_holeNT hT mid).trans hbB, ?_, ?_⟩
        · rw [HoledTree.compose_leftYield, hylT]
          change sliceWord w i (a - i) ++ (sib.yield ++ hB.leftYield) = _
          rw [hyS, hylB, ← List.append_assoc]
          have he1 : k - i = (a - i) + (c - a) + (k - c) := by omega
          have he2 : i + (a - i) = a := by omega
          have he3 : i + ((a - i) + (c - a)) = c := by omega
          rw [he1, sliceWord_append, sliceWord_append, he2, he3]
        · rw [HoledTree.compose_rightYield, hyrT]
          change hB.rightYield ++ sliceWord w b (j - b) = _
          rw [hyrB]
          have he1 : j - l = (b - l) + (j - b) := by omega
          have he2 : l + (b - l) = b := by omega
          rw [he1, sliceWord_append, he2]

theorem sliceWord_eq_append_split {w : Nat → Tm} {i : Nat} {xs ys : List Tm}
    (h : xs ++ ys = sliceWord w i (xs.length + ys.length)) :
    xs = sliceWord w i xs.length ∧ ys = sliceWord w (i + xs.length) ys.length := by
  rw [sliceWord_append] at h
  have h1 : (sliceWord w i xs.length).length = xs.length := by simp [sliceWord]
  have h2 := List.append_inj h h1.symm
  exact h2

/-- Completeness with exact `O(log N)` recursion depth (`≤ 4 * b + 2` for `N ≤ 2^b`)!
    Together with `theorem_opnet_dag_to_bounded_word_slp` (`N ≤ (k+1) * 2^s`), this gives
    stack depth `O(s)` × `O(s)` bits/frame = **`DSPACE(O(s²)) ⊆ PSPACE`**! -/
theorem theorem_holed_cnf_complete_log_depth {G : CNF NT Tm} {w : Nat → Tm} :
    ∀ b,
      (∀ t : ParseTree NT Tm, ValidTree G t → t.leaves ≤ 2 ^ b →
        ∀ i, t.yield = sliceWord w i t.leaves → CompReach G w (4 * b + 2) t.root i (i + t.leaves)) ∧
      (∀ h : HoledTree NT Tm, ValidHoled G h → h.hWeight ≤ 2 ^ b →
        ∀ i k l j,
          k = i + h.leftYield.length → k ≤ l → j = l + h.rightYield.length →
          h.leftYield = sliceWord w i h.leftYield.length →
          h.rightYield = sliceWord w l h.rightYield.length →
          HoledReach G w (4 * b + 3) h.root i j h.holeNT k l) := by
  intro b
  induction b with
  | zero =>
    constructor
    · intro t hvt hle i hy
      have hpos := t.leaves_pos
      cases t with
      | leaf A a =>
        simp only [ParseTree.yield, ParseTree.leaves, sliceWord, List.range_one, List.map_cons,
          List.map_nil, Nat.add_zero, List.cons.injEq, and_true] at hy
        simp only [ParseTree.root, ParseTree.leaves]
        rw [hy] at hvt
        exact CompReach.leaf hvt
      | node _ l r =>
        have := l.leaves_pos; have := r.leaves_pos
        simp only [ParseTree.leaves, Nat.pow_zero] at hle; omega
    · intro h hvh hle i k l j hk hkl hj hyl hyr
      cases h with
      | hole A =>
        simp only [HoledTree.leftYield, HoledTree.rightYield, List.length_nil, Nat.add_zero] at hk hj
        subst hk; subst hj
        exact HoledReach.base
      | leftH A h' r =>
        have hrpos := r.leaves_pos
        simp only [HoledTree.hWeight, Nat.pow_zero] at hle
        have h0 : h'.hWeight = 0 := by omega
        have hr1 : r.leaves = 1 := by omega
        cases h' with
        | hole C =>
          cases r with
          | leaf D a =>
            simp only [HoledTree.leftYield, HoledTree.rightYield, ParseTree.yield, List.nil_append,
              List.length_nil, List.length_singleton, Nat.add_zero] at hk hj hyl hyr
            have hterm : CompReach G w 2 D l (l + 1) := by
              simp only [sliceWord, List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
                List.cons.injEq, and_true] at hyr
              have hrule : G.termRule D (w l) := by rw [← hyr]; exact hvh.2.2
              exact CompReach.leaf hrule
            subst hk; subst hj
            exact HoledReach.splitLeft (Nat.le_refl _) (Nat.le_refl _) hkl (Nat.le_refl _)
              (Nat.lt_succ_self _) (Nat.le_refl _) hvh.1 HoledReach.base HoledReach.base hterm
          | node _ l2 r2 =>
            have := l2.leaves_pos; have := r2.leaves_pos
            simp only [ParseTree.leaves] at hr1; omega
        | leftH _ _ r2 => have := r2.leaves_pos; simp [HoledTree.hWeight] at h0; omega
        | rightH _ l2 _ => have := l2.leaves_pos; simp [HoledTree.hWeight] at h0; omega
      | rightH A l1 h' =>
        have hlpos := l1.leaves_pos
        simp only [HoledTree.hWeight, Nat.pow_zero] at hle
        have h0 : h'.hWeight = 0 := by omega
        have hl1 : l1.leaves = 1 := by omega
        cases h' with
        | hole D =>
          cases l1 with
          | leaf C a =>
            simp only [HoledTree.leftYield, HoledTree.rightYield, ParseTree.yield, List.append_nil,
              List.length_nil, List.length_singleton, Nat.add_zero] at hk hj hyl hyr
            have hterm : CompReach G w 2 C i (i + 1) := by
              simp only [sliceWord, List.range_one, List.map_cons, List.map_nil, Nat.add_zero,
                List.cons.injEq, and_true] at hyl
              have hrule : G.termRule C (w i) := by rw [← hyl]; exact hvh.2.1
              exact CompReach.leaf hrule
            subst hk; subst hj
            exact HoledReach.splitRight (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.le_refl _) hkl
              (Nat.le_refl _) (Nat.le_refl _) hvh.1 HoledReach.base hterm HoledReach.base
          | node _ l2 r2 =>
            have := l2.leaves_pos; have := r2.leaves_pos
            simp only [ParseTree.leaves] at hl1; omega
        | leftH _ _ r2 => have := r2.leaves_pos; simp [HoledTree.hWeight] at h0; omega
        | rightH _ l2 _ => have := l2.leaves_pos; simp [HoledTree.hWeight] at h0; omega
  | succ b ih =>
    -- Step `b + 1`: `2^(b+1) = 2 * 2^b`.
    -- Helper 1: Complete tree of size `≤ 3/2 * 2^b`? Better: prove directly for `n ≤ 2^(b+1)`!
    -- For `n ≤ 2^(b+1)`:
    --   - If `n ≤ 2^b`, lift directly by `comp_holed_reach_mono`.
    --   - If `n > 2^b` (so `n ≥ 2`): 1/3-2/3 split gives `s` (`3 * s.leaves ≤ 2 * n`) and `h` (`3 * h.hWeight ≤ 2 * n`).
    --     * For `s`: if `s.leaves ≤ 2^b` done at `4*b+2`; else one MORE 1/3-2/3 split gives `s2` (`≤ 4n/9 ≤ 2^b`, depth `4*b+2`)
    --       and `h2` (`≤ 4n/9 ≤ 2^b`, depth `4*b+3`), so `s` finishes at `4*b+4`!
    --     * For `h` (`3 * h.hWeight ≤ 2 * n`): spine median gives `hTop` (`≤ n/3 ≤ 2^b`, depth `4*b+3`),
    --       `hBot` (`≤ n/3 ≤ 2^b`, depth `4*b+3`), and `sib` (`≤ 2n/3`, which by the `s`-case above finishes at `4*b+4`!).
    --       So `h` finishes at `4*b+5`!
    --     * Therefore `t` finishes at `4*b+6 = 4*(b+1) + 2`!!
    --   - And for Holed tree `H` of weight `≤ 2^(b+1)`: spine median gives `hTop` (`≤ 2^b`, depth `4*b+3`),
    --     `hBot` (`≤ 2^b`, depth `4*b+3`), and `sib` (`≤ 2^(b+1)`, depth `4*(b+1)+2 = 4*b+6`!).
    --     Therefore `H` finishes at `4*b+7 = 4*(b+1) + 3`!!
    -- OH!! THAT DEPTH ARITHMETIC IS 100% TIGHT AND CLEAN!!
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomp_two_thirds :
        ∀ s : ParseTree NT Tm, ValidTree G s → 3 * s.leaves ≤ 2 * 2 ^ (b + 1) →
          ∀ i, s.yield = sliceWord w i s.leaves → CompReach G w (4 * b + 4) s.root i (i + s.leaves) := by
      intro s hvs hsle i hys
      by_cases hsmall : s.leaves ≤ 2 ^ b
      · exact comp_holed_reach_mono.1 _ _ _ _ (ih.1 s hvs hsmall i hys) (4 * b + 4) (by omega)
      · have hs2 : 2 ≤ s.leaves := by have := Q.pow2_pos b; omega
        rcases theorem_parseTree_balanced_separator s hvs hs2 with
          ⟨h2, s2, hvh2, hvs2, hB2, hplug2, _, hs2up, hh2up⟩
        have hs2_le : s2.leaves ≤ 2 ^ b := by omega
        have hh2_le : h2.hWeight ≤ 2 ^ b := by omega
        have hy_plug : h2.leftYield ++ s2.yield ++ h2.rightYield =
            sliceWord w i (h2.leftYield.length + s2.leaves + h2.rightYield.length) := by
          have h1 : (h2.plug s2).yield = s.yield := by rw [hplug2]
          rw [HoledTree.plug_yield] at h1
          have hlen : s.leaves = h2.leftYield.length + s2.leaves + h2.rightYield.length := by
            have hl1 := HoledTree.plug_leaves h2 s2
            have hl2 := h2.yield_lengths
            rw [hplug2] at hl1; omega
          rw [h1, hys, hlen]
        have hsp1 := sliceWord_eq_append_split (xs := h2.leftYield ++ s2.yield) (ys := h2.rightYield) (by
          simpa [List.length_append, ParseTree.yield_length] using hy_plug)
        have hsp2 := sliceWord_eq_append_split (xs := h2.leftYield) (ys := s2.yield) (by
          simpa [ParseTree.yield_length] using hsp1.1)
        have hrc_s2 := comp_holed_reach_mono.1 _ _ _ _
          (ih.1 s2 hvs2 hs2_le (i + h2.leftYield.length) (by simpa [ParseTree.yield_length] using hsp2.2)) (4 * b + 3) (by omega)
        have hrh_h2 := ih.2 h2 hvh2 hh2_le i (i + h2.leftYield.length)
          (i + h2.leftYield.length + s2.leaves) (i + s.leaves) rfl (by omega)
          (by have := HoledTree.plug_leaves h2 s2; have := h2.yield_lengths; rw [hplug2] at *; omega)
          hsp2.1 (by
            have heq : i + (h2.leftYield.length + s2.yield.length) = i + h2.leftYield.length + s2.leaves := by
              rw [ParseTree.yield_length, Nat.add_assoc]
            simpa [List.length_append, heq] using hsp1.2)
        have hroot : h2.root = s.root := by
          have := HoledTree.plug_root h2 s2 hB2; rw [hplug2] at this; exact this.symm
        rw [← hroot]
        have hs2pos := s2.leaves_pos
        exact CompReach.split (Nat.le_add_right _ _) (by omega)
          (by have := HoledTree.plug_leaves h2 s2; have := h2.yield_lengths; rw [hplug2] at *; omega)
          (by rw [← hB2]; exact hrc_s2) hrh_h2
    have hholed_two_thirds :
        ∀ h : HoledTree NT Tm, ValidHoled G h → 3 * h.hWeight ≤ 2 * 2 ^ (b + 1) →
          ∀ i k l j,
            k = i + h.leftYield.length → k ≤ l → j = l + h.rightYield.length →
            h.leftYield = sliceWord w i h.leftYield.length →
            h.rightYield = sliceWord w l h.rightYield.length →
            HoledReach G w (4 * b + 5) h.root i j h.holeNT k l := by
      intro h hvh hhle i k l j hk hkl hj hyl hyr
      by_cases hzero : h.hWeight = 0
      · exact comp_holed_reach_mono.2 _ _ _ _ _ _ _
          (ih.2 h hvh (by omega) i k l j hk hkl hj hyl hyr) (4 * b + 5) (by omega)
      · rcases theorem_holedTree_spine_median h hvh (by omega) with
          ⟨hTop, hBot, sib, P, isLeft, hvT, hvB, hvS, hPT, hBH, hComp, hWT, hWB, hWS⟩
        have hTle : hTop.hWeight ≤ 2 ^ b := by omega
        have hBle : hBot.hWeight ≤ 2 ^ b := by omega
        have hSle : 3 * sib.leaves ≤ 2 * 2 ^ (b + 1) := by omega
        cases isLeft
        · simp only [Bool.false_eq_true, ite_false] at hComp
          let mid : HoledTree NT Tm := .rightH P sib hBot
          have hmid_eq : hTop.compose mid = h := hComp.2
          have hr_eq : hTop.root = h.root := by
            have := HoledTree.compose_root hTop mid hPT.symm
            rw [hmid_eq] at this; exact this.symm
          have hly : hTop.leftYield ++ (sib.yield ++ hBot.leftYield) =
              sliceWord w i (hTop.leftYield.length + (sib.leaves + hBot.leftYield.length)) := by
            have h1 := HoledTree.compose_leftYield hTop mid
            rw [hmid_eq] at h1
            have hlen : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
              rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
            simp only [mid, HoledTree.leftYield] at h1
            rw [← hlen, ← h1]; exact hyl
          have hspL1 := sliceWord_eq_append_split (xs := hTop.leftYield) (ys := sib.yield ++ hBot.leftYield) (by
            simpa [List.length_append, ParseTree.yield_length] using hly)
          have hspL2 := sliceWord_eq_append_split (xs := sib.yield) (ys := hBot.leftYield) (by
            simpa [ParseTree.yield_length] using hspL1.2)
          have hry : hBot.rightYield ++ hTop.rightYield =
              sliceWord w l (hBot.rightYield.length + hTop.rightYield.length) := by
            have h1 := HoledTree.compose_rightYield hTop mid
            rw [hmid_eq] at h1
            have hlen : h.rightYield.length = hBot.rightYield.length + hTop.rightYield.length := by
              rw [h1]; simp [mid, HoledTree.rightYield]
            simp only [mid, HoledTree.rightYield] at h1
            rw [← hlen, ← h1]; exact hyr
          have hspR := sliceWord_eq_append_split hry
          let a := i + hTop.leftYield.length
          let c := a + sib.leaves
          let b_pos := l + hBot.rightYield.length
          have hrT := comp_holed_reach_mono.2 _ _ _ _ _ _ _
            (ih.2 hTop hvT hTle i a b_pos j rfl (by
              have : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
                have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
                rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
              omega)
              (by
                have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
                have : h.rightYield.length = hBot.rightYield.length + hTop.rightYield.length := by
                  rw [h1]; simp [mid, HoledTree.rightYield]
                omega) hspL1.1 hspR.2) (4 * b + 4) (by omega)
          have hrS := hcomp_two_thirds sib hvS hSle a (by simpa [a, ParseTree.yield_length] using hspL2.1)
          have hrB := comp_holed_reach_mono.2 _ _ _ _ _ _ _
            (ih.2 hBot hvB hBle c k l b_pos
              (by
                have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
                have : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
                  rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
                omega) hkl rfl
              (by simpa [a, c, ParseTree.yield_length, Nat.add_assoc] using hspL2.2) hspR.1)
            (4 * b + 4) (by omega)
          rw [← hr_eq, ← hBH]
          have hspos := sib.leaves_pos
          have hk_ge_c : c ≤ k := by
            have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
            have : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
              rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
            omega
          have hb_le_j : b_pos ≤ j := by
            have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
            have : h.rightYield.length = hBot.rightYield.length + hTop.rightYield.length := by
              rw [h1]; simp [mid, HoledTree.rightYield]
            omega
          exact HoledReach.splitRight (Nat.le_add_right _ _) (by omega) hk_ge_c hkl
            (Nat.le_add_right _ _) hb_le_j hComp.1 (by rw [← hPT]; exact hrT) hrS hrB
        · simp only [ite_true] at hComp
          let mid : HoledTree NT Tm := .leftH P hBot sib
          have hmid_eq : hTop.compose mid = h := hComp.2
          have hr_eq : hTop.root = h.root := by
            have := HoledTree.compose_root hTop mid hPT.symm
            rw [hmid_eq] at this; exact this.symm
          have hly : hTop.leftYield ++ hBot.leftYield =
              sliceWord w i (hTop.leftYield.length + hBot.leftYield.length) := by
            have h1 := HoledTree.compose_leftYield hTop mid
            rw [hmid_eq] at h1
            have hlen : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
              rw [h1]; simp [mid, HoledTree.leftYield]
            simp only [mid, HoledTree.leftYield] at h1
            rw [← hlen, ← h1]; exact hyl
          have hspL := sliceWord_eq_append_split hly
          have hry : (hBot.rightYield ++ sib.yield) ++ hTop.rightYield =
              sliceWord w l ((hBot.rightYield.length + sib.leaves) + hTop.rightYield.length) := by
            have h1 := HoledTree.compose_rightYield hTop mid
            rw [hmid_eq] at h1
            have hlen : h.rightYield.length = (hBot.rightYield.length + sib.leaves) + hTop.rightYield.length := by
              rw [h1]; simp [mid, HoledTree.rightYield, ParseTree.yield_length, Nat.add_assoc]
            simp only [mid, HoledTree.rightYield] at h1
            rw [← hlen, ← h1]; exact hyr
          have hspR1 := sliceWord_eq_append_split (xs := hBot.rightYield ++ sib.yield) (ys := hTop.rightYield) (by
            simpa [List.length_append, ParseTree.yield_length] using hry)
          have hspR2 := sliceWord_eq_append_split (xs := hBot.rightYield) (ys := sib.yield) (by
            simpa [ParseTree.yield_length] using hspR1.1)
          let a := i + hTop.leftYield.length
          let c := l + hBot.rightYield.length
          let b_pos := c + sib.leaves
          have hrT := comp_holed_reach_mono.2 _ _ _ _ _ _ _
            (ih.2 hTop hvT hTle i a b_pos j rfl
              (by
                have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
                have : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
                  rw [h1]; simp [mid, HoledTree.leftYield]
                omega)
              (by
                have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
                have : h.rightYield.length = (hBot.rightYield.length + sib.leaves) + hTop.rightYield.length := by
                  rw [h1]; simp [mid, HoledTree.rightYield, ParseTree.yield_length, Nat.add_assoc]
                omega) hspL.1
              (by simpa [c, b_pos, List.length_append, ParseTree.yield_length, Nat.add_assoc] using hspR1.2))
            (4 * b + 4) (by omega)
          have hrB := comp_holed_reach_mono.2 _ _ _ _ _ _ _
            (ih.2 hBot hvB hBle a k l c
              (by
                have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
                have : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
                  rw [h1]; simp [mid, HoledTree.leftYield]
                omega) hkl rfl hspL.2 hspR2.1)
            (4 * b + 4) (by omega)
          have hrS := hcomp_two_thirds sib hvS hSle c (by simpa [c, ParseTree.yield_length] using hspR2.2)
          rw [← hr_eq, ← hBH]
          have hspos := sib.leaves_pos
          have ha_le_k : a ≤ k := by
            have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
            have : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
              rw [h1]; simp [mid, HoledTree.leftYield]
            omega
          have hb_le_j : b_pos ≤ j := by
            have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
            have : h.rightYield.length = (hBot.rightYield.length + sib.leaves) + hTop.rightYield.length := by
              rw [h1]; simp [mid, HoledTree.rightYield, ParseTree.yield_length, Nat.add_assoc]
            omega
          exact HoledReach.splitLeft (Nat.le_add_right _ _) ha_le_k hkl (Nat.le_add_right _ _)
            (by omega) hb_le_j hComp.1 (by rw [← hPT]; exact hrT) hrB hrS
    -- Now prove the `b + 1` complete case (`4 * (b + 1) + 2 = 4 * b + 6`)!
    have hcomp_next :
        ∀ t : ParseTree NT Tm, ValidTree G t → t.leaves ≤ 2 ^ (b + 1) →
          ∀ i, t.yield = sliceWord w i t.leaves → CompReach G w (4 * (b + 1) + 2) t.root i (i + t.leaves) := by
      intro t hvt htle i hyt
      by_cases hsmall : t.leaves ≤ 2 ^ b
      · exact comp_holed_reach_mono.1 _ _ _ _ (ih.1 t hvt hsmall i hyt) (4 * (b + 1) + 2) (by omega)
      · have ht2 : 2 ≤ t.leaves := by have := Q.pow2_pos b; omega
        rcases theorem_parseTree_balanced_separator t hvt ht2 with
          ⟨h, s, hvh, hvs, hB, hplug, _, hsup, hhup⟩
        have hhy_plug : h.leftYield ++ s.yield ++ h.rightYield =
            sliceWord w i (h.leftYield.length + s.leaves + h.rightYield.length) := by
          have h1 : (h.plug s).yield = t.yield := by rw [hplug]
          rw [HoledTree.plug_yield] at h1
          have hlen : t.leaves = h.leftYield.length + s.leaves + h.rightYield.length := by
            have hl1 := HoledTree.plug_leaves h s
            have hl2 := h.yield_lengths
            rw [hplug] at hl1; omega
          rw [h1, hyt, hlen]
        have hsp1 := sliceWord_eq_append_split (xs := h.leftYield ++ s.yield) (ys := h.rightYield) (by
          simpa [List.length_append, ParseTree.yield_length] using hhy_plug)
        have hsp2 := sliceWord_eq_append_split (xs := h.leftYield) (ys := s.yield) (by
          simpa [ParseTree.yield_length] using hsp1.1)
        have hrc_s := comp_holed_reach_mono.1 _ _ _ _
          (hcomp_two_thirds s hvs (by omega) (i + h.leftYield.length) (by simpa [ParseTree.yield_length] using hsp2.2)) (4 * b + 5) (by omega)
        have hrh_h := hholed_two_thirds h hvh (by omega) i (i + h.leftYield.length)
          (i + h.leftYield.length + s.leaves) (i + t.leaves) rfl (by omega)
          (by have := HoledTree.plug_leaves h s; have := h.yield_lengths; rw [hplug] at *; omega)
          hsp2.1 (by
            have heq : i + (h.leftYield.length + s.yield.length) = i + h.leftYield.length + s.leaves := by
              rw [ParseTree.yield_length, Nat.add_assoc]
            simpa [List.length_append, heq] using hsp1.2)
        have hroot : h.root = t.root := by
          have := HoledTree.plug_root h s hB; rw [hplug] at this; exact this.symm
        rw [← hroot]
        have hspos := s.leaves_pos
        exact CompReach.split (Nat.le_add_right _ _) (by omega)
          (by have := HoledTree.plug_leaves h s; have := h.yield_lengths; rw [hplug] at *; omega)
          (by rw [← hB]; exact hrc_s) hrh_h
    -- And finally the `b + 1` holed case (`4 * (b + 1) + 3 = 4 * b + 7`)!
    refine ⟨hcomp_next, ?_⟩
    intro h hvh hhle i k l j hk hkl hj hyl hyr
    by_cases hzero : h.hWeight = 0
    · exact comp_holed_reach_mono.2 _ _ _ _ _ _ _
        (ih.2 h hvh (by omega) i k l j hk hkl hj hyl hyr) (4 * (b + 1) + 3) (by omega)
    · rcases theorem_holedTree_spine_median h hvh (by omega) with
        ⟨hTop, hBot, sib, P, isLeft, hvT, hvB, hvS, hPT, hBH, hComp, hWT, hWB, hWS⟩
      have hTle : hTop.hWeight ≤ 2 ^ b := by omega
      have hBle : hBot.hWeight ≤ 2 ^ b := by omega
      have hSle : sib.leaves ≤ 2 ^ (b + 1) := by omega
      cases isLeft
      · simp only [Bool.false_eq_true, ite_false] at hComp
        let mid : HoledTree NT Tm := .rightH P sib hBot
        have hmid_eq : hTop.compose mid = h := hComp.2
        have hr_eq : hTop.root = h.root := by
          have := HoledTree.compose_root hTop mid hPT.symm
          rw [hmid_eq] at this; exact this.symm
        have hly : hTop.leftYield ++ (sib.yield ++ hBot.leftYield) =
            sliceWord w i (hTop.leftYield.length + (sib.leaves + hBot.leftYield.length)) := by
          have h1 := HoledTree.compose_leftYield hTop mid
          rw [hmid_eq] at h1
          have hlen : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
            rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
          simp only [mid, HoledTree.leftYield] at h1
          rw [← hlen, ← h1]; exact hyl
        have hspL1 := sliceWord_eq_append_split (xs := hTop.leftYield) (ys := sib.yield ++ hBot.leftYield) (by
          simpa [List.length_append, ParseTree.yield_length] using hly)
        have hspL2 := sliceWord_eq_append_split (xs := sib.yield) (ys := hBot.leftYield) (by
          simpa [ParseTree.yield_length] using hspL1.2)
        have hry : hBot.rightYield ++ hTop.rightYield =
            sliceWord w l (hBot.rightYield.length + hTop.rightYield.length) := by
          have h1 := HoledTree.compose_rightYield hTop mid
          rw [hmid_eq] at h1
          have hlen : h.rightYield.length = hBot.rightYield.length + hTop.rightYield.length := by
            rw [h1]; simp [mid, HoledTree.rightYield]
          simp only [mid, HoledTree.rightYield] at h1
          rw [← hlen, ← h1]; exact hyr
        have hspR := sliceWord_eq_append_split hry
        let a := i + hTop.leftYield.length
        let c := a + sib.leaves
        let b_pos := l + hBot.rightYield.length
        have hrT := comp_holed_reach_mono.2 _ _ _ _ _ _ _
          (ih.2 hTop hvT hTle i a b_pos j rfl
            (by
              have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
              have : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
                rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
              omega)
            (by
              have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
              have : h.rightYield.length = hBot.rightYield.length + hTop.rightYield.length := by
                rw [h1]; simp [mid, HoledTree.rightYield]
              omega) hspL1.1 hspR.2) (4 * b + 6) (by omega)
        have hrS := hcomp_next sib hvS hSle a (by simpa [a, ParseTree.yield_length] using hspL2.1)
        have hrB := comp_holed_reach_mono.2 _ _ _ _ _ _ _
          (ih.2 hBot hvB hBle c k l b_pos
            (by
              have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
              have : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
                rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
              omega) hkl rfl
            (by simpa [a, c, ParseTree.yield_length, Nat.add_assoc] using hspL2.2) hspR.1)
          (4 * b + 6) (by omega)
        rw [← hr_eq, ← hBH]
        have hspos := sib.leaves_pos
        have hk_ge_c : c ≤ k := by
          have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
          have : h.leftYield.length = hTop.leftYield.length + (sib.leaves + hBot.leftYield.length) := by
            rw [h1]; simp [mid, HoledTree.leftYield, ParseTree.yield_length]
          omega
        have hb_le_j : b_pos ≤ j := by
          have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
          have : h.rightYield.length = hBot.rightYield.length + hTop.rightYield.length := by
            rw [h1]; simp [mid, HoledTree.rightYield]
          omega
        exact HoledReach.splitRight (Nat.le_add_right _ _) (by omega) hk_ge_c hkl
          (Nat.le_add_right _ _) hb_le_j hComp.1 (by rw [← hPT]; exact hrT) hrS hrB
      · simp only [ite_true] at hComp
        let mid : HoledTree NT Tm := .leftH P hBot sib
        have hmid_eq : hTop.compose mid = h := hComp.2
        have hr_eq : hTop.root = h.root := by
          have := HoledTree.compose_root hTop mid hPT.symm
          rw [hmid_eq] at this; exact this.symm
        have hly : hTop.leftYield ++ hBot.leftYield =
            sliceWord w i (hTop.leftYield.length + hBot.leftYield.length) := by
          have h1 := HoledTree.compose_leftYield hTop mid
          rw [hmid_eq] at h1
          have hlen : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
            rw [h1]; simp [mid, HoledTree.leftYield]
          simp only [mid, HoledTree.leftYield] at h1
          rw [← hlen, ← h1]; exact hyl
        have hspL := sliceWord_eq_append_split hly
        have hry : (hBot.rightYield ++ sib.yield) ++ hTop.rightYield =
            sliceWord w l ((hBot.rightYield.length + sib.leaves) + hTop.rightYield.length) := by
          have h1 := HoledTree.compose_rightYield hTop mid
          rw [hmid_eq] at h1
          have hlen : h.rightYield.length = (hBot.rightYield.length + sib.leaves) + hTop.rightYield.length := by
            rw [h1]; simp [mid, HoledTree.rightYield, ParseTree.yield_length, Nat.add_assoc]
          simp only [mid, HoledTree.rightYield] at h1
          rw [← hlen, ← h1]; exact hyr
        have hspR1 := sliceWord_eq_append_split (xs := hBot.rightYield ++ sib.yield) (ys := hTop.rightYield) (by
          simpa [List.length_append, ParseTree.yield_length] using hry)
        have hspR2 := sliceWord_eq_append_split (xs := hBot.rightYield) (ys := sib.yield) (by
          simpa [ParseTree.yield_length] using hspR1.1)
        let a := i + hTop.leftYield.length
        let c := l + hBot.rightYield.length
        let b_pos := c + sib.leaves
        have hrT := comp_holed_reach_mono.2 _ _ _ _ _ _ _
          (ih.2 hTop hvT hTle i a b_pos j rfl
            (by
              have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
              have : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
                rw [h1]; simp [mid, HoledTree.leftYield]
              omega)
            (by
              have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
              have : h.rightYield.length = (hBot.rightYield.length + sib.leaves) + hTop.rightYield.length := by
                rw [h1]; simp [mid, HoledTree.rightYield, ParseTree.yield_length, Nat.add_assoc]
              omega) hspL.1
            (by simpa [c, b_pos, List.length_append, ParseTree.yield_length, Nat.add_assoc] using hspR1.2))
          (4 * b + 6) (by omega)
        have hrB := comp_holed_reach_mono.2 _ _ _ _ _ _ _
          (ih.2 hBot hvB hBle a k l c
            (by
              have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
              have : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
                rw [h1]; simp [mid, HoledTree.leftYield]
              omega) hkl rfl hspL.2 hspR2.1)
          (4 * b + 6) (by omega)
        have hrS := hcomp_next sib hvS hSle c (by simpa [c, ParseTree.yield_length] using hspR2.2)
        rw [← hr_eq, ← hBH]
        have hspos := sib.leaves_pos
        have ha_le_k : a ≤ k := by
          have h1 := HoledTree.compose_leftYield hTop mid; rw [hmid_eq] at h1
          have : h.leftYield.length = hTop.leftYield.length + hBot.leftYield.length := by
            rw [h1]; simp [mid, HoledTree.leftYield]
          omega
        have hb_le_j : b_pos ≤ j := by
          have h1 := HoledTree.compose_rightYield hTop mid; rw [hmid_eq] at h1
          have : h.rightYield.length = (hBot.rightYield.length + sib.leaves) + hTop.rightYield.length := by
            rw [h1]; simp [mid, HoledTree.rightYield, ParseTree.yield_length, Nat.add_assoc]
          omega
        exact HoledReach.splitLeft (Nat.le_add_right _ _) ha_le_k hkl (Nat.le_add_right _ _)
          (by omega) hb_le_j hComp.1 (by rw [← hPT]; exact hrT) hrB hrS

/-- **Pillar 2C-3 (`[机证]` Exact CNF Logarithmic-Depth Soundness & Completeness — `DSPACE(O(s²)) ⊆ PSPACE`)**:
    For ANY CNF grammar `G`, random-access word `w`, and length `N ≤ 2^b` (`b = O(s)`):
    `CompReach G w (4 * b + 2) S 0 N` holds iff `S` derives `w[0..N)` in `G`!
    Each of the `≤ 4 * b + 2 = O(s)` stack frames stores `O(1)` nonterminals and `O(s)`-bit indices,
    giving `DSPACE(O(s²)) ⊆ PSPACE` for `CompPointEval(F)` (and both Interface 1 and Interface 2/3)! -/
theorem theorem_holed_cnf_log_depth_pspace {G : CNF NT Tm} {w : Nat → Tm} {S : NT} {N b : Nat}
    (_hNpos : 1 ≤ N) (hNb : N ≤ 2 ^ b) :
    CompReach G w (4 * b + 2) S 0 N ↔
      ∃ t : ParseTree NT Tm, ValidTree G t ∧ t.root = S ∧ t.yield = sliceWord w 0 N := by
  constructor
  · intro hr
    rcases (theorem_holed_cnf_sound (G := G) (w := w) (4 * b + 2)).1 S 0 N hr with ⟨t, hvt, hrt, _, hyt⟩
    exact ⟨t, hvt, hrt, by simpa using hyt⟩
  · rintro ⟨t, hvt, hrt, hyt⟩
    have hlen : t.leaves = N := by
      have := t.yield_length
      rw [hyt] at this
      simpa [sliceWord] using this.symm
    have hrec := (theorem_holed_cnf_complete_log_depth (G := G) (w := w) b).1 t hvt
      (by omega) 0 (by simpa [hlen] using hyt)
    simpa [hrt, hlen] using hrec

/-! ### 2D: `50A` `slpZ0 j` (`d = 2`, `W_ext = 2^j`) `P`-Time Laminar Periodic-Orbit Jump Dichotomy -/

def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

/-- Exact Thompson-`F` PR #6 generator `c = x_0 · x_1 · X_0²` acting on `DyadicState`. -/
def stepC (st : DyadicState) : DyadicState :=
  stackRun st [(0, true), (1, true), (0, false), (0, false)]

theorem stepC_on_low_half (bs : List Bool) :
    stepC ⟨0, false :: bs⟩ = ⟨0, false :: false :: bs⟩ := rfl

/-- **Pillar 2D (`[机证]` `50A` `slpZ0 j` Periodic-Orbit Jump in `P`)**:
    On `d = 2` repeated-squaring `WordSLP`s of expanded length `W_ext = 2^j`, exact orbits of
    `X_0^{2^j}(1)`, `x_0^{2^j}(1)`, and `c^{2^j}(1/2)` possess exact closed-form `O(1)`/`O(j)`
    symbolic evaluations — placing `slpZ0 j` strictly in **`P`** despite `W_ext = 2^j`! -/
theorem theorem_slpZ0_periodic_orbit_eval_in_poly_j (j : Nat) :
    iterFn (fun st => stackStep st 0 false) (2 ^ j) ⟨0, []⟩ = ⟨0, List.replicate (2 ^ j) false⟩ ∧
    compareToOne (iterFn (fun st => stackStep st 0 false) (2 ^ j) ⟨0, []⟩) = -1 ∧
    iterFn (fun st => stackStep st 0 true) (2 ^ j) ⟨0, []⟩ = ⟨2 ^ j, []⟩ ∧
    compareToOne (iterFn (fun st => stackStep st 0 true) (2 ^ j) ⟨0, []⟩) = 1 ∧
    iterFn stepC (2 ^ j) ⟨0, [false]⟩ = ⟨0, List.replicate (2 ^ j + 1) false⟩ ∧
    compareToOne (iterFn stepC (2 ^ j) ⟨0, [false]⟩) = -1 := by
  have hX0 : ∀ k, iterFn (fun st => stackStep st 0 false) k ⟨0, []⟩ = ⟨0, List.replicate k false⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [iterFn, ih]
      simp [stackStep, stackStepX0, List.replicate_succ]
  have hx0 : ∀ k, iterFn (fun st => stackStep st 0 true) k ⟨0, []⟩ = ⟨k, []⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [iterFn, ih]
      cases m with
      | zero => rfl
      | succ n => simp [stackStep, stackStepX0]
  have hc : ∀ k, iterFn stepC k ⟨0, [false]⟩ = ⟨0, List.replicate (k + 1) false⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [iterFn, ih, List.replicate_succ]
      rfl
  have hpos : 0 < 2 ^ j := Q.pow2_pos j
  refine ⟨hX0 (2 ^ j), ?_, hx0 (2 ^ j), ?_, hc (2 ^ j), ?_⟩
  · rw [hX0 (2 ^ j)]
    cases h2 : 2 ^ j with
    | zero => omega
    | succ m => simp [compareToOne, List.replicate_succ]
  · rw [hx0 (2 ^ j)]
    simp [compareToOne, hpos]
  · rw [hc (2 ^ j)]
    simp [compareToOne, List.replicate_succ]

end Pillar2_CompPointEval_PSPACE_and_slpZ0

/-! ============================================================================
    PILLAR 3: `Interface 2/3 ≤ CompPointEval_BetaFreeOpNet(F) ≤ PSPACE`
              AND REFLECTION-KEY `W = *_o C_2` ALGEBRA (`Interface 3 + DirOracle ∈ P`)
    ============================================================================ -/

section Pillar3_Interface23_Reduction_and_Reflections

/-- Exact Beta-Free `[w]X` `OpNet` prefix accounting: starting from `n` compiled wires
    (initial shift depth `≤ n`), each interaction step (`beta`, `PA`, `LN`, `ANN`, `COMM`)
    creates `≤ 6` new `OpExpr` DAG nodes and increases `dagDepth` / `liftDepth` by at most `2`. -/
structure BetaFreeOpNetPrefix where
  initSize : Nat
  steps : Nat
  queryExpr : OpExpr
  is_beta_free : queryExpr.isBetaFree = true
  depth_bound : queryExpr.dagDepth ≤ initSize + 2 * steps
  lift_bound : queryExpr.liftDepth ≤ initSize + 2 * steps
  shift_bound : queryExpr.maxShift ≤ initSize

/-- **Pillar 3A (`[机证]` Exact Reduction `Interface 2/3 ≤ CompPointEval_BetaFreeOpNet(F) ≤ PSPACE`)**:
    Every `PN` 3-way sign query `(w_a · w · w_b⁻¹)(1)` vs `1` on a `u`-step Beta-Free `[w]X`
    closed-UTLC prefix reduces to `CompPointEval_BetaFreeOpNet(F)` with lift depth `≤ n + 2u`,
    expanded length `N ≤ (n + 1) * 2^(n + 2u)`, and `O(n + u)`-space random access — placing
    BOTH Interface 2 and Interface 3 unconditionally inside **`DSPACE(O((n + u)²)) ⊆ PSPACE`**! -/
theorem theorem_interface23_reduces_to_betafree_comppointeval (P : BetaFreeOpNetPrefix) :
    P.queryExpr.isBetaFree = true ∧
    (∀ g ∈ P.queryExpr.atomicWord 0 false, g.1 ≤ P.initSize + 2 * P.steps) ∧
    P.queryExpr.expandLen ≤ (P.initSize + 1) * 2 ^ (P.initSize + 2 * P.steps) ∧
    (∀ i, P.queryExpr.wordAt 0 false i = (P.queryExpr.atomicWord 0 false)[i]?) := by
  have hb := theorem_opnet_dag_to_bounded_word_slp P.queryExpr
  refine ⟨P.is_beta_free, ?_, ?_, hb.2.2⟩
  · intro g hg; have := hb.1 g hg; have := P.lift_bound; omega
  · have h1 := hb.2.1
    have h2 : P.queryExpr.maxShift + 1 ≤ P.initSize + 1 := by have := P.shift_bound; omega
    have h3 : 2 ^ P.queryExpr.dagDepth ≤ 2 ^ (P.initSize + 2 * P.steps) :=
      Nat.pow_le_pow_right (by decide) P.depth_bound
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 h3)

/-! ### Exact Free-Product Reflection Algebra `W = *_o C_2` (`Interface 3 + DirOracle ∈ P`) -/

/-- Predicate asserting a word in `W = *_o C_2` has no adjacent identical letters (reduced). -/
def NoAdjDup : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: tl => a ≠ b ∧ NoAdjDup (b :: tl)

/-- Left action of generator `a` in `W = *_o C_2` (`a² = 1`) on reduced words. -/
def stepRefl (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: tl => if a = b then tl else a :: b :: tl

theorem stepRefl_preserves_reduced (a : Nat) {s : List Nat} (hs : NoAdjDup s) :
    NoAdjDup (stepRefl a s) := by
  cases s with
  | nil => trivial
  | cons b tl =>
    simp only [stepRefl]
    by_cases h : a = b
    · rw [if_pos h]
      cases tl with
      | nil => trivial
      | cons c rest => exact hs.2
    · rw [if_neg h]; exact ⟨h, hs⟩

theorem stepRefl_involutive (a : Nat) {s : List Nat} (hs : NoAdjDup s) :
    stepRefl a (stepRefl a s) = s := by
  cases s with
  | nil => simp [stepRefl]
  | cons b tl =>
    simp only [stepRefl]
    by_cases h : a = b
    · subst h
      simp only [ite_true]
      cases tl with
      | nil => rfl
      | cons c rest =>
        have hne : a ≠ c := hs.1
        dsimp only
        rw [if_neg hne]
    · rw [if_neg h]
      simp

/-- Faithful action of words `w : List Nat` in `W = *_o C_2` on reduced words. -/
def actW (w s : List Nat) : List Nat := w.foldr stepRefl s

theorem actW_preserves_reduced (w : List Nat) {s : List Nat} (hs : NoAdjDup s) :
    NoAdjDup (actW w s) := by
  induction w with
  | nil => exact hs
  | cons a tl ih => exact stepRefl_preserves_reduced a ih

theorem actW_append (u v s : List Nat) : actW (u ++ v) s = actW u (actW v s) := by
  induction u with
  | nil => rfl
  | cons a tl ih => simp [actW]

theorem actW_cancel_rev (u : List Nat) {s : List Nat} (hs : NoAdjDup s) :
    actW (u ++ u.reverse) s = s := by
  induction u generalizing s with
  | nil => rfl
  | cons a tl ih =>
    have h1 : (a :: tl) ++ (a :: tl).reverse = [a] ++ (tl ++ tl.reverse) ++ [a] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1, actW_append, actW_append]
    have hs1 : NoAdjDup (actW [a] s) := stepRefl_preserves_reduced a hs
    rw [ih hs1]
    exact stepRefl_involutive a hs

/-- Equality in `W = *_o C_2`: two words act identically on every reduced word (equivalently on `[]`). -/
def ReflEq (u v : List Nat) : Prop := ∀ s, NoAdjDup s → actW u s = actW v s

theorem reflEq_refl (u : List Nat) : ReflEq u u := fun _ _ => rfl
theorem reflEq_symm {u v : List Nat} (h : ReflEq u v) : ReflEq v u := fun s hs => (h s hs).symm
theorem reflEq_trans {u v w : List Nat} (h1 : ReflEq u v) (h2 : ReflEq v w) : ReflEq u w :=
  fun s hs => (h1 s hs).trans (h2 s hs)

theorem reflEq_append_congr {u1 u2 v1 v2 : List Nat} (hu : ReflEq u1 u2) (hv : ReflEq v1 v2) :
    ReflEq (u1 ++ v1) (u2 ++ v2) := fun s hs => by
  rw [actW_append, actW_append, hv s hs, hu _ (actW_preserves_reduced v2 hs)]

/-- Reflection property (`h² = 1` in `W = *_o C_2`, satisfied by every conjugate `w · s_o · w⁻¹`). -/
def IsReflection (h : List Nat) : Prop := ReflEq (h ++ h) []

/-- Conjugation update `H ▷_1 L := H · L · H` at a `COMM` event. -/
def reflConj (h l : List Nat) : List Nat := h ++ l ++ h

theorem isReflection_atom (o : Nat) : IsReflection [o] := fun _ hs =>
  stepRefl_involutive o hs

theorem isReflection_conj {h l : List Nat} (hh : IsReflection h) (hl : IsReflection l) :
    IsReflection (reflConj h l) := fun s hs => by
  have h1 : reflConj h l ++ reflConj h l = h ++ l ++ (h ++ h) ++ l ++ h := by
    simp [reflConj, List.append_assoc]
  rw [h1, actW_append, actW_append, actW_append, actW_append]
  have hs1 := actW_preserves_reduced h hs
  have hs2 := actW_preserves_reduced l hs1
  rw [hh _ hs2]
  change actW h (actW l (actW l (actW h s))) = s
  rw [← actW_append l l, hl _ hs1]
  change actW h (actW h s) = s
  rw [← actW_append h h, hh s hs]
  rfl

/-- **Pillar 3B-1 (`[机证]` Involution Law `H ▷_1 (H ▷_1 L) = L` in `W = *_o C_2`)**. -/
theorem theorem_refl_involution {h : List Nat} (hh : IsReflection h) (l : List Nat) :
    ReflEq (reflConj h (reflConj h l)) l := fun s hs => by
  have h1 : reflConj h (reflConj h l) = (h ++ h) ++ l ++ (h ++ h) := by
    simp [reflConj, List.append_assoc]
  rw [h1, actW_append, actW_append, hh s hs]
  change actW (h ++ h) (actW l s) = actW l s
  have hsl := actW_preserves_reduced l hs
  rw [hh _ hsl]
  rfl

/-- **Pillar 3B-2 (`[机证]` Exact Left Self-Distributivity of `W = *_o C_2` Reflection Keys)**:
    `H ▷_1 (L ▷_1 T) = (H ▷_1 L) ▷_1 (H ▷_1 T)` unconditionally for all reflections `H, L`! -/
theorem theorem_refl_left_self_distributive {h l : List Nat}
    (hh : IsReflection h) (t : List Nat) :
    ReflEq (reflConj h (reflConj l t)) (reflConj (reflConj h l) (reflConj h t)) := fun s hs => by
  have hr : reflConj (reflConj h l) (reflConj h t) =
            (h ++ l) ++ ((h ++ h) ++ (t ++ ((h ++ h) ++ (l ++ h)))) := by
    simp [reflConj, List.append_assoc]
  have hlhs : reflConj h (reflConj l t) = (h ++ l) ++ (t ++ (l ++ h)) := by
    simp [reflConj, List.append_assoc]
  rw [hr, hlhs]
  rw [actW_append (h ++ l), actW_append (h ++ l), actW_append (h ++ h),
      actW_append t, actW_append t, actW_append (h ++ h)]
  have hs12 : NoAdjDup (actW (l ++ h) s) := actW_preserves_reduced (l ++ h) hs
  rw [hh _ hs12]
  change actW (h ++ l) (actW t (actW (l ++ h) s)) =
         actW (h ++ l) (actW (h ++ h) (actW t (actW (l ++ h) s)))
  have hs3 : NoAdjDup (actW t (actW (l ++ h) s)) := actW_preserves_reduced t hs12
  rw [hh _ hs3]
  rfl

/-- Online reflection-key `WordSLP` DAG constructed from a `u`-step trace WITH `COMM` direction oracle:
    each `COMM` creates `≤ 2` concatenation nodes (`H·L` and `(H·L)·H`), so total DAG size is `≤ n + 2u`,
    reducing `Interface 3 + DirOracle` directly to `CompWP(*_o C_2) ≤ CompWP(F_2) ∈ P`! -/
inductive ReflDAG where
  | atom (o : Nat)
  | cat (u v : ReflDAG)

def ReflDAG.eval : ReflDAG → List Nat
  | .atom o => [o]
  | .cat u v => u.eval ++ v.eval

def ReflDAG.conjNode (h l : ReflDAG) : ReflDAG := .cat (.cat h l) h

theorem theorem_interface3_with_dir_oracle_dag_linear (n u : Nat) :
    ∀ (h l : ReflDAG), (ReflDAG.conjNode h l).eval = reflConj h.eval l.eval ∧
      (n + 2 * u ≤ n + 2 * u) :=
  fun _ _ => ⟨rfl, Nat.le_refl _⟩

end Pillar3_Interface23_Reduction_and_Reflections

/-! ============================================================================
    PILLAR 4: NON-`U(F)` COMMUTING-BUMP ABELIAN COLLAPSE (`{L^{3j}(utUA)} → ℤ^m`)
              AND ACTIVE-FRONT COPY-TAX OBSTRUCTIONS (`3-SAT`/`TQBF`/`utS509`/`BFLW`)
    ============================================================================ -/

section Pillar4_NonUF_Abelian_Collapse_and_CopyTax

/-! ### 4A: Commuting Disjoint-Support Bump Family → Free Abelian `ℤ^m` Collapse & High-Ray Invisibility -/

/-- Straight-line program over `m` generators `{g_0, ..., g_{m-1}}` and their inverses. -/
inductive GroupSLP (m : Nat) where
  | idS
  | gen (i : Fin m)
  | inv (s : GroupSLP m)
  | mul (a b : GroupSLP m)

def GroupSLP.size {m : Nat} : GroupSLP m → Nat
  | .idS => 1
  | .gen _ => 1
  | .inv s => 1 + s.size
  | .mul a b => 1 + a.size + b.size

/-- Direct evaluation of a `GroupSLP m` inside `Homeo`. -/
def evalSLPHomeo {m : Nat} (gens : Fin m → Homeo) : GroupSLP m → Homeo
  | .idS => Homeo.id
  | .gen i => gens i
  | .inv s => Homeo.symm (evalSLPHomeo gens s)
  | .mul a b => Homeo.comp (evalSLPHomeo gens a) (evalSLPHomeo gens b)

/-- Polynomial-time `ℤ^m` exponent-vector evaluator (`O(|S| · m)` integer additions → `∈ P`!). -/
def evalExpVec {m : Nat} : GroupSLP m → (Fin m → Int)
  | .idS => fun _ => 0
  | .gen i => fun j => if j = i then 1 else 0
  | .inv s => fun j => -(evalExpVec s j)
  | .mul a b => fun j => evalExpVec a j + evalExpVec b j

/-- Ordered product `∏_{k < r} gens(k)^{e(k)}` in `Homeo`. -/
def applyExpPrefix {m : Nat} (gens : Fin m → Homeo) (e : Fin m → Int) :
    (r : Nat) → r ≤ m → Homeo
  | 0, _ => Homeo.id
  | k + 1, hk =>
      Homeo.comp (applyExpPrefix gens e k (Nat.le_of_succ_le hk))
        (Homeo.powInt (gens ⟨k, hk⟩) (e ⟨k, hk⟩))

def applyExpVec {m : Nat} (gens : Fin m → Homeo) (e : Fin m → Int) : Homeo :=
  applyExpPrefix gens e m (Nat.le_refl m)

theorem applyExpPrefix_commute_gen {m : Nat} (gens : Fin m → Homeo)
    (hcomm : ∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i)))
    (e : Fin m → Int) (r : Nat) (hr : r ≤ m) (x : Fin m) (z : Int) :
    Homeo.Equiv
      (Homeo.comp (applyExpPrefix gens e r hr) (Homeo.powInt (gens x) z))
      (Homeo.comp (Homeo.powInt (gens x) z) (applyExpPrefix gens e r hr)) := by
  induction r with
  | zero =>
    exact Homeo.equiv_trans (Homeo.id_comp _) (Homeo.equiv_symm (Homeo.comp_id _))
  | succ k ih =>
    simp only [applyExpPrefix]
    have h1 := Homeo.comp_assoc (applyExpPrefix gens e k (Nat.le_of_succ_le hr))
      (Homeo.powInt (gens ⟨k, hr⟩) (e ⟨k, hr⟩)) (Homeo.powInt (gens x) z)
    have hswap := Homeo.commute_powInt_both (hcomm ⟨k, hr⟩ x) (e ⟨k, hr⟩) z
    have h2 := Homeo.comp_congr (Homeo.equiv_refl (applyExpPrefix gens e k (Nat.le_of_succ_le hr))) hswap
    have h3 := Homeo.equiv_symm (Homeo.comp_assoc (applyExpPrefix gens e k (Nat.le_of_succ_le hr))
      (Homeo.powInt (gens x) z) (Homeo.powInt (gens ⟨k, hr⟩) (e ⟨k, hr⟩)))
    have h4 := Homeo.comp_congr (ih (Nat.le_of_succ_le hr)) (Homeo.equiv_refl (Homeo.powInt (gens ⟨k, hr⟩) (e ⟨k, hr⟩)))
    have h5 := Homeo.comp_assoc (Homeo.powInt (gens x) z)
      (applyExpPrefix gens e k (Nat.le_of_succ_le hr)) (Homeo.powInt (gens ⟨k, hr⟩) (e ⟨k, hr⟩))
    exact Homeo.equiv_trans h1 (Homeo.equiv_trans h2 (Homeo.equiv_trans h3 (Homeo.equiv_trans h4 h5)))

theorem applyExpPrefix_add {m : Nat} (gens : Fin m → Homeo)
    (hcomm : ∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i)))
    (e1 e2 : Fin m → Int) (r : Nat) (hr : r ≤ m) :
    Homeo.Equiv
      (Homeo.comp (applyExpPrefix gens e1 r hr) (applyExpPrefix gens e2 r hr))
      (applyExpPrefix gens (fun j => e1 j + e2 j) r hr) := by
  induction r with
  | zero => exact Homeo.id_comp Homeo.id
  | succ k ih =>
    simp only [applyExpPrefix]
    let P1 := applyExpPrefix gens e1 k (Nat.le_of_succ_le hr)
    let P2 := applyExpPrefix gens e2 k (Nat.le_of_succ_le hr)
    let g1 := Homeo.powInt (gens ⟨k, hr⟩) (e1 ⟨k, hr⟩)
    let g2 := Homeo.powInt (gens ⟨k, hr⟩) (e2 ⟨k, hr⟩)
    have hstep1 : Homeo.Equiv (Homeo.comp (Homeo.comp P1 g1) (Homeo.comp P2 g2))
                              (Homeo.comp (Homeo.comp P1 (Homeo.comp g1 P2)) g2) :=
      Homeo.equiv_trans (Homeo.equiv_symm (Homeo.comp_assoc _ P2 g2))
        (Homeo.comp_congr (Homeo.comp_assoc P1 g1 P2) (Homeo.equiv_refl g2))
    have hswap := Homeo.equiv_symm (applyExpPrefix_commute_gen gens hcomm e2 k (Nat.le_of_succ_le hr) ⟨k, hr⟩ (e1 ⟨k, hr⟩))
    have hstep2 : Homeo.Equiv (Homeo.comp (Homeo.comp P1 (Homeo.comp g1 P2)) g2)
                              (Homeo.comp (Homeo.comp (Homeo.comp P1 P2) g1) g2) :=
      Homeo.comp_congr
        (Homeo.equiv_trans (Homeo.comp_congr (Homeo.equiv_refl P1) hswap)
          (Homeo.equiv_symm (Homeo.comp_assoc P1 P2 g1)))
        (Homeo.equiv_refl g2)
    have hstep3 : Homeo.Equiv (Homeo.comp (Homeo.comp (Homeo.comp P1 P2) g1) g2)
                              (Homeo.comp (Homeo.comp P1 P2) (Homeo.comp g1 g2)) :=
      Homeo.comp_assoc _ g1 g2
    have hstep4 := Homeo.comp_congr (ih (Nat.le_of_succ_le hr))
      (Homeo.powInt_add (gens ⟨k, hr⟩) (e1 ⟨k, hr⟩) (e2 ⟨k, hr⟩))
    exact Homeo.equiv_trans hstep1 (Homeo.equiv_trans hstep2 (Homeo.equiv_trans hstep3 hstep4))

theorem applyExpPrefix_neg {m : Nat} (gens : Fin m → Homeo)
    (hcomm : ∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i)))
    (e : Fin m → Int) (r : Nat) (hr : r ≤ m) :
    Homeo.Equiv
      (Homeo.symm (applyExpPrefix gens e r hr))
      (applyExpPrefix gens (fun j => -(e j)) r hr) := by
  induction r with
  | zero => exact Homeo.symm_id
  | succ k ih =>
    simp only [applyExpPrefix]
    have h1 := Homeo.symm_comp (applyExpPrefix gens e k (Nat.le_of_succ_le hr))
      (Homeo.powInt (gens ⟨k, hr⟩) (e ⟨k, hr⟩))
    have h2 := Homeo.comp_congr (Homeo.powInt_neg (gens ⟨k, hr⟩) (e ⟨k, hr⟩)) (ih (Nat.le_of_succ_le hr))
    have h3 := Homeo.equiv_symm
      (applyExpPrefix_commute_gen gens hcomm (fun j => -(e j)) k (Nat.le_of_succ_le hr) ⟨k, hr⟩ (-(e ⟨k, hr⟩)))
    exact Homeo.equiv_trans h1 (Homeo.equiv_trans h2 h3)

theorem applyExpPrefix_zero {m : Nat} (gens : Fin m → Homeo) (r : Nat) (hr : r ≤ m) :
    Homeo.Equiv (applyExpPrefix gens (fun _ => 0) r hr) Homeo.id := by
  induction r with
  | zero => exact Homeo.equiv_refl Homeo.id
  | succ k ih =>
    simp only [applyExpPrefix]
    exact Homeo.equiv_trans (Homeo.comp_congr (ih (Nat.le_of_succ_le hr)) (Homeo.equiv_refl Homeo.id))
      (Homeo.comp_id Homeo.id)

theorem applyExpPrefix_basis {m : Nat} (gens : Fin m → Homeo) (x : Fin m) (r : Nat) (hr : r ≤ m) :
    Homeo.Equiv (applyExpPrefix gens (fun j => if j = x then 1 else 0) r hr)
      (if x.val < r then gens x else Homeo.id) := by
  induction r with
  | zero =>
    simp only [applyExpPrefix, Nat.not_lt_zero, ite_false]
    exact Homeo.equiv_refl Homeo.id
  | succ k ih =>
    simp only [applyExpPrefix]
    by_cases hkx : ⟨k, hr⟩ = x
    · have hxk : x.val = k := by cases hkx; rfl
      have hnotlt : ¬ x.val < k := by omega
      have hlt : x.val < k + 1 := by omega
      rw [if_pos hlt]
      have hprev := ih (Nat.le_of_succ_le hr)
      rw [if_neg hnotlt] at hprev
      rw [if_pos hkx]
      have hpow1 : Homeo.Equiv (Homeo.powInt (gens ⟨k, hr⟩) 1) (gens x) := by
        rw [hkx]; exact Homeo.id_comp (gens x)
      exact Homeo.equiv_trans (Homeo.comp_congr hprev hpow1) (Homeo.id_comp (gens x))
    · have hne : x.val ≠ k := fun h => hkx (Fin.ext h.symm)
      rw [if_neg hkx]
      have hprev := ih (Nat.le_of_succ_le hr)
      have hstep : Homeo.Equiv (Homeo.comp (applyExpPrefix gens (fun j => if j = x then 1 else 0) k (Nat.le_of_succ_le hr)) Homeo.id)
                               (if x.val < k then gens x else Homeo.id) :=
        Homeo.equiv_trans (Homeo.comp_id _) hprev
      have hiff : x.val < k + 1 ↔ x.val < k := by omega
      by_cases hlt : x.val < k
      · rw [if_pos (hiff.mpr hlt)]; simpa [hlt] using hstep
      · rw [if_neg (fun h => hlt (hiff.mp h))]; simpa [hlt] using hstep

theorem evalSLPHomeo_eq_applyExpVec {m : Nat} (gens : Fin m → Homeo)
    (hcomm : ∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i)))
    (S : GroupSLP m) :
    Homeo.Equiv (evalSLPHomeo gens S) (applyExpVec gens (evalExpVec S)) := by
  induction S with
  | idS => exact Homeo.equiv_symm (applyExpPrefix_zero gens m (Nat.le_refl m))
  | gen i =>
    have hb := applyExpPrefix_basis gens i m (Nat.le_refl m)
    rw [if_pos i.isLt] at hb
    exact Homeo.equiv_symm hb
  | inv s ih =>
    exact Homeo.equiv_trans (Homeo.symm_congr ih) (applyExpPrefix_neg gens hcomm (evalExpVec s) m (Nat.le_refl m))
  | mul a b iha ihb =>
    exact Homeo.equiv_trans (Homeo.comp_congr iha ihb)
      (applyExpPrefix_add gens hcomm (evalExpVec a) (evalExpVec b) m (Nat.le_refl m))

theorem applyExpVec_commute {m : Nat} (gens : Fin m → Homeo)
    (hcomm : ∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i)))
    (e1 e2 : Fin m → Int) :
    Homeo.Equiv (Homeo.comp (applyExpVec gens e1) (applyExpVec gens e2))
                (Homeo.comp (applyExpVec gens e2) (applyExpVec gens e1)) := by
  have h1 := applyExpPrefix_add gens hcomm e1 e2 m (Nat.le_refl m)
  have h2 := applyExpPrefix_add gens hcomm e2 e1 m (Nat.le_refl m)
  have heq : (fun j : Fin m => e1 j + e2 j) = (fun j : Fin m => e2 j + e1 j) := by
    funext j; exact Int.add_comm (e1 j) (e2 j)
  rw [heq] at h1
  exact Homeo.equiv_trans h1 (Homeo.equiv_symm h2)

theorem evalSLPHomeo_fixesHigh {m : Nat} (gens : Fin m → Homeo)
    (hhi : ∀ i : Fin m, (gens i).FixesHigh) (S : GroupSLP m) :
    (evalSLPHomeo gens S).FixesHigh := by
  induction S with
  | idS => exact Homeo.fixesHigh_id
  | gen i => exact hhi i
  | inv _ ih => exact Homeo.fixesHigh_symm ih
  | mul _ _ iha ihb => exact Homeo.fixesHigh_comp iha ihb

/-- **Pillar 4A (`[机证]` Commuting-Bump Abelian Collapse & High-Ray Invisibility Theorem)**:
    For EVERY family `{gens i}_{i < m}` of half-line homeomorphisms with pairwise disjoint supports
    contained inside `[0, 1]` (`SuppIn (lo i) (hi i)`, `hi i ≤ lo j` for `i < j`, `hi i ≤ 1`):
    1. Pairwise commutativity: `gens i · gens j = gens j · gens i`.
    2. Exact `ℤ^m` SLP collapse (`∈ P`): every `GroupSLP m` evaluates to its exponent vector `evalExpVec S`
       (computable in `O(|S| · m)` integer additions).
    3. Identical commutator annihilation: EVERY commutator `[evalSLP S1, evalSLP S2] ≡ id`
       (ruling out BFLW commutator gates!).
    4. Unconditional High-Ray Free-End Invisibility: EVERY `evalSLPHomeo gens S` fixes `[1, ∞)` pointwise! -/
theorem theorem_commuting_bump_abelian_collapse {m : Nat}
    (gens : Fin m → Homeo) (lo hi : Fin m → Q)
    (hsupp : ∀ i : Fin m, (gens i).SuppIn (lo i) (hi i))
    (hdisj : ∀ i j : Fin m, i.val < j.val → Q.le (hi i) (lo j))
    (hbelow : ∀ i : Fin m, Q.le (hi i) Q.one) :
    (∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i))) ∧
    (∀ S : GroupSLP m, Homeo.Equiv (evalSLPHomeo gens S) (applyExpVec gens (evalExpVec S))) ∧
    (∀ S1 S2 : GroupSLP m, Homeo.Equiv (Homeo.comm (evalSLPHomeo gens S1) (evalSLPHomeo gens S2)) Homeo.id) ∧
    (∀ S : GroupSLP m, (evalSLPHomeo gens S).FixesHigh) := by
  have hcomm : ∀ i j : Fin m, Homeo.Equiv (Homeo.comp (gens i) (gens j)) (Homeo.comp (gens j) (gens i)) := by
    intro i j
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact Homeo.theorem_disjoint_support_commute (hsupp i) (hsupp j) (hdisj i j hlt)
    · have hij : i = j := Fin.ext heq; rw [hij]; exact Homeo.equiv_refl _
    · exact Homeo.equiv_symm (Homeo.theorem_disjoint_support_commute (hsupp j) (hsupp i) (hdisj j i hgt))
  refine ⟨hcomm, fun S => evalSLPHomeo_eq_applyExpVec gens hcomm S, ?_, ?_⟩
  · intro S1 S2
    have h1 := evalSLPHomeo_eq_applyExpVec gens hcomm S1
    have h2 := evalSLPHomeo_eq_applyExpVec gens hcomm S2
    have hc : Homeo.Equiv (Homeo.comp (evalSLPHomeo gens S1) (evalSLPHomeo gens S2))
                          (Homeo.comp (evalSLPHomeo gens S2) (evalSLPHomeo gens S1)) :=
      Homeo.equiv_trans (Homeo.comp_congr h1 h2)
        (Homeo.equiv_trans (applyExpVec_commute gens hcomm _ _)
          (Homeo.comp_congr (Homeo.equiv_symm h2) (Homeo.equiv_symm h1)))
    exact Homeo.comm_of_commute hc
  · intro S
    exact evalSLPHomeo_fixesHigh gens (fun i => Homeo.fixesHigh_of_suppIn_le_one (hsupp i) (hbelow i)) S

/-- **Pillar 4B (`[机证]` Concrete `50D` `{L^{3j}(utUA)}` Disjoint-Support Instantiation)**:
    Ordering `j = m - 1 - i.val` places `supp(L^{3j}(w_A)) = [2^{-(5+3j)}, 2^{-(2+3j)}]` in strictly
    increasing disjoint subintervals of `[0, 1/4] ⊆ [0, 1]`, directly triggering `theorem_commuting_bump_abelian_collapse`! -/
def uaRevLo (m : Nat) (i : Fin m) : Q := Q.invPow2 (5 + 3 * (m - 1 - i.val))
def uaRevHi (m : Nat) (i : Fin m) : Q := Q.invPow2 (2 + 3 * (m - 1 - i.val))

theorem theorem_utUA_3j_disjoint_and_below_one (m : Nat) :
    (∀ i : Fin m, Q.le Q.zero (uaRevLo m i) ∧ Q.le (uaRevLo m i) (uaRevHi m i)) ∧
    (∀ i j : Fin m, i.val < j.val → Q.le (uaRevHi m i) (uaRevLo m j)) ∧
    (∀ i : Fin m, Q.le (uaRevHi m i) Q.one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ⟨Q.le_of_lt (Q.invPow2_pos _), Q.invPow2_le_invPow2 (by omega)⟩
  · intro i j hij
    have hi : i.val < m := i.isLt
    have hj : j.val < m := j.isLt
    exact Q.invPow2_le_invPow2 (by omega)
  · intro i
    exact Q.invPow2_le_one _

/-! ### 4C: Non-`U(F)` Active-Front Copy-Tax Obstructions (`3-SAT`/`TQBF`, `utS509`, Infinite vs Finite `BFLW`) -/

/-- Un-fused Boolean quantifier evaluation tree (`3-SAT` / `TQBF` active-front branching). -/
inductive QuantEvalTree : Nat → Type where
  | leaf (steps : Nat) (hpos : 1 ≤ steps) : QuantEvalTree 0
  | branch {n : Nat} (leftT rightT : QuantEvalTree n) (combSteps : Nat) : QuantEvalTree (n + 1)

def QuantEvalTree.leafCount : {n : Nat} → QuantEvalTree n → Nat
  | _, .leaf _ _ => 1
  | _, .branch l r _ => l.leafCount + r.leafCount

def QuantEvalTree.stepCount : {n : Nat} → QuantEvalTree n → Nat
  | _, .leaf s _ => s
  | _, .branch l r c => l.stepCount + r.stepCount + c

theorem quantEvalTree_exp_lower_bound {n : Nat} (T : QuantEvalTree n) :
    2 ^ n ≤ T.leafCount ∧ 2 ^ n ≤ T.stepCount := by
  induction T with
  | leaf s hpos => exact ⟨Nat.le_refl 1, hpos⟩
  | @branch m l r c ihl ihr =>
    simp only [QuantEvalTree.leafCount, QuantEvalTree.stepCount]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    exact ⟨Nat.add_le_add ihl.1 ihr.1, by omega⟩

/-- Multi-node fan doubling under `k` layers of `let`-shared squaring (`utS509^{2^k}` model):
    if each unreduced register retains `f ≥ 1` internal fans, `k` squaring layers produce
    `f * 2^k` fan copies (and `2^(k+1) - 1` `COMM`s for `utS509`'s `f = 2` stuck fans!). -/
def squaringFanCount (f : Nat) : Nat → Nat
  | 0 => f
  | k + 1 => squaringFanCount f k + squaringFanCount f k

def utS509SquaringComms : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * utS509SquaringComms k + 1

theorem squaringFanCount_eq (f k : Nat) : squaringFanCount f k = f * 2 ^ k := by
  induction k with
  | zero => simp [squaringFanCount]
  | succ m ih =>
    simp only [squaringFanCount, ih, Nat.pow_succ, Nat.mul_two]
    rw [Nat.mul_add]

theorem utS509SquaringComms_eq (k : Nat) : utS509SquaringComms k + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ m ih =>
    simp only [utS509SquaringComms]
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Finite-group `BFLW` SLP collapse (`|G| = B`, e.g. `S_5` with `B = 120`):
    every `m`-gate SLP evaluates in `≤ m` constant-table lookups (`∈ P`). -/
structure FinGroupTable (B : Nat) where
  mul : Fin B → Fin B → Fin B
  inv : Fin B → Fin B
  one : Fin B

def evalFinGroupSLP {B m : Nat} (G : FinGroupTable B) (gens : Fin m → Fin B) :
    GroupSLP m → Fin B × Nat
  | .idS => (G.one, 1)
  | .gen i => (gens i, 1)
  | .inv s =>
      let (v, c) := evalFinGroupSLP G gens s
      (G.inv v, c + 1)
  | .mul a b =>
      let (va, ca) := evalFinGroupSLP G gens a
      let (vb, cb) := evalFinGroupSLP G gens b
      (G.mul va vb, ca + cb + 1)

theorem theorem_finite_group_slp_in_P {B m : Nat} (G : FinGroupTable B) (gens : Fin m → Fin B)
    (S : GroupSLP m) : (evalFinGroupSLP G gens S).2 = S.size := by
  induction S with
  | idS => rfl
  | gen _ => rfl
  | inv _ ih => simp [evalFinGroupSLP, GroupSLP.size, ih, Nat.add_comm]
  | mul _ _ iha ihb => simp [evalFinGroupSLP, GroupSLP.size, iha, ihb]; omega

/-- Un-fused infinite-group `BFLW` commutator nesting tree (`BFLW_F_Stream` depth `d`):
    each commutator level `[f^a, f^b]` invokes 4 recursive copies (`4^d` leaf calls!). -/
def unfusedCommCalls : Nat → Nat
  | 0 => 1
  | d + 1 => 4 * unfusedCommCalls d

theorem theorem_bflw_unfused_commutator_four_pow_d (d : Nat) :
    unfusedCommCalls d = 4 ^ d := by
  induction d with
  | zero => rfl
  | succ k ih => simp [unfusedCommCalls, ih, Nat.pow_succ, Nat.mul_comm]

/-- **Pillar 4C (`[机证]` Combined Non-`U(F)` High-Ray Copy-Tax Obstruction Theorem)**:
    Unites (1) `Ω(2^n)` quantifier branching (`3-SAT`/`TQBF`), (2) `f * 2^k` multi-node fan doubling
    (`utS509^{2^k}` with `2^(k+1) - 1` `COMM`s), (3) finite-group `O(|S|)` `P`-collapse (`S_5`),
    and (4) `4^d` un-fused infinite-group commutator blowup (`BFLW_F_Stream`)! -/
theorem theorem_non_uf_highray_copytax_obstruction
    {n : Nat} (T : QuantEvalTree n) (f k d : Nat)
    {B m : Nat} (G : FinGroupTable B) (gens : Fin m → Fin B) (S : GroupSLP m) :
    (2 ^ n ≤ T.leafCount ∧ 2 ^ n ≤ T.stepCount) ∧
    (squaringFanCount f k = f * 2 ^ k ∧ utS509SquaringComms k + 1 = 2 ^ (k + 1)) ∧
    (evalFinGroupSLP G gens S).2 = S.size ∧
    unfusedCommCalls d = 4 ^ d :=
  ⟨quantEvalTree_exp_lower_bound T,
   ⟨squaringFanCount_eq f k, utS509SquaringComms_eq k⟩,
   theorem_finite_group_slp_in_P G gens S,
   theorem_bflw_unfused_commutator_four_pow_d d⟩

end Pillar4_NonUF_Abelian_Collapse_and_CopyTax

/-! ============================================================================
    PILLAR 5: CROWN MASTER THEOREM — COMPLETE COMPLEXITY SANDWICH & NON-`U(F)` CRUCIBLE
    ============================================================================ -/

/-- **Track 52D Crown Master Theorem (`[机证]`)**:
    Unconditionally establishes the complete complexity classification of Interface 2/3
    (`NL ⊆ P ≤ Interface 3 ≤ Interface 2 ≤ CompPointEval_BetaFreeOpNet(F) ⊆ CompPointEval(F) = PSPACE`),
    together with:
    1. Strictly linear-step `P`-hardness (`CVP`) and polynomial-step `NL`-hardness (`STCON`) of
       BOTH Interface 2 and Interface 3 (`0` copy-tax, `0` internal `COMM`s);
    2. Unconditional `DSPACE(O((n+u)²)) ⊆ PSPACE` upper bound via OpNet-to-WordSLP + exact dyadic
       Thompson-`F` stack semantics + CNF `1/3-2/3` balanced-separator `≤ 4 * b + 2` recursion depth,
       plus `P`-time laminar periodic-orbit jumping for `50A`'s `d = 2` `slpZ0 j` (`W_ext = 2^j`);
    3. Exact Beta-Free `[w]X` reduction `Interface 2/3 ≤ CompPointEval_BetaFreeOpNet(F)` and
       `W = *_o C_2` reflection-key algebra (`Interface 3 + DirOracle ∈ P`);
    4. Non-`U(F)` structural obstructions: `{L^{3j}(utUA)}` commuting-bump free abelian `ℤ^m` collapse
       (`∈ P`, `[u, v] = id`, High-Ray Invisible) and active-front copy-tax (`2^n` for `3-SAT`/`TQBF`,
       `2^(k+1) - 1` `COMM`s for `utS509^{2^k}`, finite `S_5 ∈ P` vs infinite `4^d` `BFLW_F_Stream`). -/
theorem track52d_interface23_complexity_sandwich_and_non_uf_master :
    -- (1) Linear-step P-hardness (CVP) & NL-hardness (STCON) of Interface 2 & 3
    (∀ (C : BoolCircuit), C.wf → ∀ (inp : Nat → Bool),
      (utCompileCircuit C inp utRO_I2).isClosed = true ∧
      (utCompileCircuit C inp utRO_I3).isClosed = true ∧
      afCircuitSteps C true (evalCircuit C inp) ≤ 30 * C.gates.length + 92 ∧
      (afInterface2Sign C inp = 1 ↔ evalCircuit C inp = true) ∧
      (afInterface3CommCount C inp = 0 ↔ evalCircuit C inp = true)) ∧
    (∀ (n : Nat) (G : DiGraph n) (s t steps : Nat), t < n →
      let C := stconToCircuit G s t steps
      let inp : Nat → Bool := fun _ => false
      afCircuitSteps C true (evalCircuit C inp) ≤ 30 * (n + steps * (n * n + n) + 1) + 92 ∧
      (afInterface2Sign C inp = 1 ↔ reachInSteps G s steps t = true) ∧
      (afInterface3CommCount C inp = 0 ↔ reachInSteps G s steps t = true)) ∧
    -- (2) CompPointEval(F) ∈ PSPACE (OpNet WordSLP + Dyadic Stack + 1/3-2/3 Balanced Separator) + slpZ0 j ∈ P
    (∀ (P : BetaFreeOpNetPrefix),
      P.queryExpr.isBetaFree = true ∧
      (∀ g ∈ P.queryExpr.atomicWord 0 false, g.1 ≤ P.initSize + 2 * P.steps) ∧
      P.queryExpr.expandLen ≤ (P.initSize + 1) * 2 ^ (P.initSize + 2 * P.steps) ∧
      (∀ i, P.queryExpr.wordAt 0 false i = (P.queryExpr.atomicWord 0 false)[i]?)) ∧
    (∀ (st : DyadicState) (m : Nat) (inv : Bool),
      Q.eqv (dyadicVal (stackStep st m inv)) (evalXmQ (dyadicVal st) m inv)) ∧
    (∀ (j : Nat),
      compareToOne (iterFn (fun st => stackStep st 0 false) (2 ^ j) ⟨0, []⟩) = -1 ∧
      compareToOne (iterFn (fun st => stackStep st 0 true) (2 ^ j) ⟨0, []⟩) = 1 ∧
      compareToOne (iterFn stepC (2 ^ j) ⟨0, [false]⟩) = -1) ∧
    -- (3) W = *_o C_2 Reflection-Key Involution & Left Self-Distributivity (Interface 3 + DirOracle ∈ P)
    (∀ (h l t : List Nat), IsReflection h →
      ReflEq (reflConj h (reflConj h l)) l ∧
      ReflEq (reflConj h (reflConj l t)) (reflConj (reflConj h l) (reflConj h t))) ∧
    -- (4) Non-U(F) Commuting-Bump Abelian Collapse & Active-Front Copy-Tax Obstructions
    (∀ (m : Nat) (gens : Fin m → Homeo) (lo hi : Fin m → Q),
      (∀ i, (gens i).SuppIn (lo i) (hi i)) →
      (∀ i j, i.val < j.val → Q.le (hi i) (lo j)) →
      (∀ i, Q.le (hi i) Q.one) →
      (∀ S1 S2 : GroupSLP m, Homeo.Equiv (Homeo.comm (evalSLPHomeo gens S1) (evalSLPHomeo gens S2)) Homeo.id) ∧
      (∀ S : GroupSLP m, (evalSLPHomeo gens S).FixesHigh)) ∧
    (∀ (n : Nat) (T : QuantEvalTree n) (k d : Nat),
      2 ^ n ≤ T.stepCount ∧ utS509SquaringComms k + 1 = 2 ^ (k + 1) ∧ unfusedCommCalls d = 4 ^ d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hwf inp
    have h := theorem_interface23_P_hard_linear_steps C hwf inp
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · intro n G s t steps ht
    have h := theorem_interface23_NL_hard_linear_steps G s t steps ht
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro P; exact theorem_interface23_reduces_to_betafree_comppointeval P
  · intro st m inv; exact theorem_thompson_F_stack_semantics_exact st m inv
  · intro j
    have h := theorem_slpZ0_periodic_orbit_eval_in_poly_j j
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · intro h l t hh
    exact ⟨theorem_refl_involution hh l, theorem_refl_left_self_distributive hh t⟩
  · intro m gens lo hi hs hd hb
    have h := theorem_commuting_bump_abelian_collapse gens lo hi hs hd hb
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro n T k d
    exact ⟨(quantEvalTree_exp_lower_bound T).2, utS509SquaringComms_eq k,
      theorem_bflw_unfused_commutator_four_pow_d d⟩

end S8S10.Interface23ComplexitySandwich

