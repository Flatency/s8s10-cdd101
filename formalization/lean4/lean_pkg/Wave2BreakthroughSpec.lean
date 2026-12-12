import LambdascopeFPlusSoundness
import ThompsonAbelianizationAndGrafting
import BKAlgebraBounds
import BKModelHierarchySpec

/-!
# Wave 2 Track C: P3b Loop-Stabilizer Reduction, Thompson Order-Preserving Orbit Collapse & EAL–Tarjan–Poly Complexity Bridge
# (`Wave2BreakthroughSpec.lean`)

Machine-verified (`Init`-only + read-only imports of `LambdascopeFPlusSoundness`,
`ThompsonAbelianizationAndGrafting`, `BKAlgebraBounds`, and `BKModelHierarchySpec`;
zero `sorry`, zero custom axioms) Lean 4.24.0 formalization establishing:

1. **Part 1 — Exact Loop-Stabilizer Reduction (`P3b` Algebraic Foundation `[机证]`):**
   - Linear-length canonical point realizer `pointGenWord : CanonPoint → List Gen4`
     (`(pointGenWord p).length ≤ p.slot + 2 * p.stk.length + 2`) satisfying
     `evalWord4_pointGenWord : evalWord4 (pointGenWord p) CanonPoint.zero = p`.
   - Exact **On-the-Fly Collision ↔ Stabilizer Equivalence (`loop_stabilizer_iff_eval_eq`)**:
     for every `r : LSRope` and `p q : CanonPoint`,
     `evalLSRope r p = q ↔ evalWord4 (pointGenWord p ++ compileLSRope r ++ invWord4 (pointGenWord q)) CanonPoint.zero = CanonPoint.zero`,
     together with stabilizer subgroup laws, conjugation isomorphism, and exact DPDA bridge.

2. **Part 2 — Thompson Order-Preserving `Pow` & Monotone Orbit Fixed-Point Collapse (`P3b` Orbit Jump `[机证]`):**
   - Defines iterated powers `ropePow`, `wordPow`, binary-squaring `ropeSqPow`, and conjugation `ropeConj`.
   - Proves strict linear order `cpLt` on `CanonPoint`, strict order-preservation `evalLSRope_strict_mono`,
     and total bijectivity `evalLSRope_bijective`.
   - Proves **Stabilizer Fixed-Point Exponent Collapse (`ropePow_fixpoint_collapse`)** and the
     **No-Nontrivial-Cycle / Torsion-Free Orbit Trichotomy (`ropePow_no_nontrivial_cycle`)**:
     for every `e > 0`, `evalLSRope (ropePow r e) p = p ↔ evalLSRope r p = p` (arbitrary `e = 2^k`
     collapses to `O(1)` fixed-point verification, with strictly monotone non-repeating orbits elsewhere).
   - Proves `ropePow_bshift_exact`, `ropePow_del0_exact`, `ropePow_lift_commute`, and
     `ropePow_conj_exact` (`(a · r · a⁻¹)^e = a · r^e · a⁻¹`) + `ropePow_conj_fixpoint_collapse`.

3. **Part 3 — Complexity Hierarchy Algebraic Bridge (`EAL <= Tarjan-DS3 <= Poly` `[机证]`):**
   - Defines the true Péter–Ackermann function `ack` (pure structural recursion via `iterAck`)
     and computable inverse Ackermann function `invAck : Nat → Nat`.
   - Proves exact closed forms (`ack 1`, `ack 2`, `ack 3`), tower growth `2 ^ (2 ^ k) ≤ ack k k` (`k ≥ 4`),
     monotonicity `invAck_mono`, exact inverse identity `invAck (ack k k) = k`, and universal upper
     bound `invAck N ≤ Nat.log2 N` (with concrete and asymptotic separations vs `Nat.log2`).
   - Defines `ds3Cost` and proves the algebraic complexity bridge:
     `linearCost ≤ ds3Cost ≤ nearLinearCost 1 ≤ nearLinearCost 2 ≤ polyCost`, Bit-RAM compatibility,
     and strict asymptotic separation of `P3a` quadratic `cq * u^2` above `ds3Cost`.
-/

namespace Wave2Breakthrough

open S8S10.LambdascopeFPlus
open S8S10.ThompsonAbelianizationAndGrafting
open BKAlgebraBounds
open BKModelHierarchy

/-! ============================================================================
    PART 1 — Exact Loop-Stabilizer Reduction (`P3b` Algebraic Foundation)
    ============================================================================ -/

/-- Build stack `stk` starting at `⟨1, [], rfl⟩` into `⟨1, stk, hcan⟩` in at most `2 * stk.length` generators.
    Key algebraic moves:
    - prepending `false` at slot `1`: `x_1⁻¹ = evalStepBwd 1` maps `⟨1, rest⟩ ↦ ⟨1, false :: rest⟩`;
    - prepending `true` before non-empty `rest`: `x_0` (`⟨1, rest⟩ ↦ ⟨2, rest⟩`) followed by
      `x_1⁻¹` (`⟨2, b :: bs⟩ ↦ ⟨1, true :: b :: bs⟩`). -/
def buildAtOne : List Bool → List Gen4
  | [] => []
  | false :: rest => buildAtOne rest ++ [.x1b]
  | true :: rest => buildAtOne rest ++ [.x0f, .x1b]

/-- Build stack `stk` starting at `CanonPoint.zero = ⟨0, [], rfl⟩` into `⟨0, stk, hcan⟩`. -/
def buildAtZero : List Bool → List Gen4
  | [] => []
  | false :: rest => buildAtZero rest ++ [.x0b]
  | true :: rest => [.x0f] ++ buildAtOne rest ++ [.x0b]

/-- Canonical linear-length point realizer in `{x_0^{±1}, x_1^{±1}}` mapping `CanonPoint.zero` to `p`. -/
def pointGenWord (p : CanonPoint) : List Gen4 :=
  if p.slot = 0 then buildAtZero p.stk
  else [.x0f] ++ buildAtOne p.stk ++ repeatWord [.x0f] (p.slot - 1)

theorem pointGenWord_zero : pointGenWord CanonPoint.zero = [] := rfl

theorem buildAtOne_length_le (stk : List Bool) :
    (buildAtOne stk).length ≤ 2 * stk.length := by
  induction stk with
  | nil => simp [buildAtOne]
  | cons b rest ih =>
    cases b <;> simp [buildAtOne] <;> omega

theorem buildAtZero_length_le (stk : List Bool) :
    (buildAtZero stk).length ≤ 2 * stk.length + 2 := by
  induction stk with
  | nil => simp [buildAtZero]
  | cons b rest ih =>
    cases b
    · simp [buildAtZero]; omega
    · have h1 := buildAtOne_length_le rest
      simp [buildAtZero]
      omega

theorem pointGenWord_length_le (p : CanonPoint) :
    (pointGenWord p).length ≤ p.slot + 2 * p.stk.length + 2 := by
  unfold pointGenWord
  by_cases h0 : p.slot = 0
  · simp only [h0, ↓reduceIte]
    have hbz := buildAtZero_length_le p.stk
    omega
  · simp only [h0, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      repeatWord_length]
    have h1 := buildAtOne_length_le p.stk
    omega

theorem evalWord4_buildAtOne (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalWord4 (buildAtOne stk) ⟨1, [], rfl⟩ = ⟨1, stk, hcan⟩ := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · have hrest := canon_of_cons_false hcan
      simp only [buildAtOne, evalWord4_append, ih hrest, evalWord4_cons, evalWord4_nil, evalGen4]
      rw [evalStepBwd_eq 1 rest hrest]
    · have hc := canon_of_cons_true hcan
      have hne : rest ≠ [] := hc.1
      have hrest : stripOnes rest = rest := hc.2
      simp only [buildAtOne, evalWord4_append, ih hrest, evalWord4_cons, evalWord4_nil, evalGen4]
      cases rest with
      | nil => exact absurd rfl hne
      | cons c cs =>
        rw [evalStepFwd_gt (by omega : 0 < 1) (c :: cs) hrest,
            evalStepBwd_eq1_cons 1 c cs hrest]

theorem evalWord4_buildAtZero (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalWord4 (buildAtZero stk) CanonPoint.zero = ⟨0, stk, hcan⟩ := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · have hrest := canon_of_cons_false hcan
      simp only [buildAtZero, evalWord4_append, ih hrest, evalWord4_cons, evalWord4_nil, evalGen4]
      rw [evalStepBwd_eq 0 rest hrest]
    · have hc := canon_of_cons_true hcan
      have hne : rest ≠ [] := hc.1
      have hrest : stripOnes rest = rest := hc.2
      simp only [buildAtZero, evalWord4_append, evalWord4_cons, evalWord4_nil, evalGen4]
      change evalStepBwd 0 (evalWord4 (buildAtOne rest) (evalStepFwd 0 CanonPoint.zero)) =
        ⟨0, true :: rest, hcan⟩
      have hstep0 : evalStepFwd 0 CanonPoint.zero = ⟨1, [], rfl⟩ := evalStepFwd_eq_nil 0
      rw [hstep0, evalWord4_buildAtOne rest hrest]
      cases rest with
      | nil => exact absurd rfl hne
      | cons c cs =>
        rw [evalStepBwd_eq1_cons 0 c cs hrest]

private theorem evalWord4_repeat_x0f_pos (k r : Nat) (stk : List Bool)
    (hcan : stripOnes stk = stk) :
    evalWord4 (repeatWord [.x0f] k) ⟨r + 1, stk, hcan⟩ = ⟨r + 1 + k, stk, hcan⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatWord, evalWord4_append, ih, evalWord4_cons, evalWord4_nil, evalGen4]
    rw [evalStepFwd_gt (by omega : 0 < r + 1 + k)]
    exact CanonPoint.ext (by simp; omega) rfl

/-- **Canonical Point-Realizer Theorem (`evalWord4_pointGenWord` `[机证]`):**
    For EVERY `p : CanonPoint`, `evalWord4 (pointGenWord p) CanonPoint.zero = p`. -/
theorem evalWord4_pointGenWord (p : CanonPoint) :
    evalWord4 (pointGenWord p) CanonPoint.zero = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold pointGenWord
  simp only []
  cases s with
  | zero =>
    simp only [↓reduceIte]
    exact evalWord4_buildAtZero stk hcan
  | succ s' =>
    have hne : s' + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, evalWord4_append, evalWord4_cons, evalWord4_nil, evalGen4]
    have hstep0 : evalStepFwd 0 CanonPoint.zero = ⟨1, [], rfl⟩ := evalStepFwd_eq_nil 0
    change evalWord4 (repeatWord [.x0f] (s' + 1 - 1))
        (evalWord4 (buildAtOne stk) (evalStepFwd 0 CanonPoint.zero)) = ⟨s' + 1, stk, hcan⟩
    rw [hstep0, evalWord4_buildAtOne stk hcan]
    have hsub : s' + 1 - 1 = s' := by omega
    rw [hsub]
    have hrep := evalWord4_repeat_x0f_pos s' 0 stk hcan
    simp only [Nat.zero_add] at hrep
    rw [hrep]
    exact CanonPoint.ext (by simp; omega) rfl

/-- Point stabilizer predicate for `Gen4` words. -/
def Stabilizes (x : CanonPoint) (w : List Gen4) : Prop :=
  evalWord4 w x = x

/-- Point stabilizer predicate for `LSRope`s. -/
def StabilizesRope (x : CanonPoint) (r : LSRope) : Prop :=
  evalLSRope r x = x

/-- Closed collision loop word `pointGenWord p ++ compileLSRope r ++ invWord4 (pointGenWord q)`. -/
def collisionLoopWord (p : CanonPoint) (r : LSRope) (q : CanonPoint) : List Gen4 :=
  pointGenWord p ++ compileLSRope r ++ invWord4 (pointGenWord q)

/-- **On-the-Fly Collision ↔ Stabilizer Equivalence (`loop_stabilizer_iff_eval_eq` `[机证]`):**
    Testing `evalLSRope r p = q` is equivalent to testing whether the closed loop word
    `pointGenWord p ++ compileLSRope r ++ invWord4 (pointGenWord q)` lies in `Stab_F(CanonPoint.zero)`. -/
theorem loop_stabilizer_iff_eval_eq (r : LSRope) (p q : CanonPoint) :
    evalLSRope r p = q ↔
      evalWord4 (pointGenWord p ++ compileLSRope r ++ invWord4 (pointGenWord q)) CanonPoint.zero =
        CanonPoint.zero := by
  have hL : evalWord4 (pointGenWord p ++ compileLSRope r ++ invWord4 (pointGenWord q)) CanonPoint.zero =
      evalWord4 (invWord4 (pointGenWord q)) (evalLSRope r p) := by
    rw [evalWord4_append, evalWord4_append, evalWord4_pointGenWord p, evalWord4_compileLSRope r]
  rw [hL]
  constructor
  · intro heq
    rw [heq]
    have hq := evalWord4_pointGenWord q
    calc evalWord4 (invWord4 (pointGenWord q)) q
        = evalWord4 (invWord4 (pointGenWord q)) (evalWord4 (pointGenWord q) CanonPoint.zero) := by
          rw [hq]
      _ = CanonPoint.zero := evalWord4_inv_left (pointGenWord q) CanonPoint.zero
  · intro hstab
    have h1 := congrArg (evalWord4 (pointGenWord q)) hstab
    rw [evalWord4_inv_right (pointGenWord q) (evalLSRope r p), evalWord4_pointGenWord q] at h1
    exact h1

theorem loop_stabilizer_iff_stabilizes (r : LSRope) (p q : CanonPoint) :
    evalLSRope r p = q ↔ Stabilizes CanonPoint.zero (collisionLoopWord p r q) :=
  loop_stabilizer_iff_eval_eq r p q

/-- Point-stabilizer conjugation isomorphism: `Stab_F(p)` is conjugate to `Stab_F(CanonPoint.zero)`. -/
theorem stabilizer_conj_iff (p : CanonPoint) (w : List Gen4) :
    Stabilizes p w ↔
      Stabilizes CanonPoint.zero (pointGenWord p ++ w ++ invWord4 (pointGenWord p)) := by
  unfold Stabilizes
  have hL : evalWord4 (pointGenWord p ++ w ++ invWord4 (pointGenWord p)) CanonPoint.zero =
      evalWord4 (invWord4 (pointGenWord p)) (evalWord4 w p) := by
    rw [evalWord4_append, evalWord4_append, evalWord4_pointGenWord p]
  rw [hL]
  constructor
  · intro h
    rw [h]
    have hp := evalWord4_pointGenWord p
    have hinv := evalWord4_inv_left (pointGenWord p) CanonPoint.zero
    rwa [hp] at hinv
  · intro h
    have h1 := congrArg (evalWord4 (pointGenWord p)) h
    rw [evalWord4_inv_right, evalWord4_pointGenWord p] at h1
    exact h1

/-- Stabilizer subgroup closure laws (identity, inverse, concatenation). -/
theorem stabilizer_subgroup_laws (x : CanonPoint) :
    Stabilizes x [] ∧
    (∀ w, Stabilizes x w → Stabilizes x (invWord4 w)) ∧
    (∀ w1 w2, Stabilizes x w1 → Stabilizes x w2 → Stabilizes x (w1 ++ w2)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro w hw
    unfold Stabilizes at hw ⊢
    have hinv := evalWord4_inv_left w x
    rwa [hw] at hinv
  · intro w1 w2 hw1 hw2
    unfold Stabilizes at hw1 hw2 ⊢
    rw [evalWord4_append, hw1, hw2]

/-- Exact 1-way constant-state DPDA equivalence for collision-loop stabilizer membership. -/
theorem loop_stabilizer_zero_dpda (r : LSRope) (p q : CanonPoint) :
    evalLSRope r p = q ↔
      decodeCP (dpdaRun (collisionLoopWord p r q) (encodeCP CanonPoint.zero)) = CanonPoint.zero := by
  rw [loop_stabilizer_iff_eval_eq, dpdaRun_eq_evalWord4]
  rfl

/-! ============================================================================
    PART 2 — Thompson Order-Preserving `Pow` & Monotone Orbit Fixed-Point Collapse
    ============================================================================ -/

/-- Canonical strict linear order on `CanonPoint` induced by $\Psi : \mathrm{CanonPoint} \to \mathbb{Q}_{>0}$. -/
def cpLt (x y : CanonPoint) : Prop :=
  (psi x).lt (psi y)

/-- Canonical non-strict linear order on `CanonPoint`. -/
def cpLe (x y : CanonPoint) : Prop :=
  (psi x).le (psi y)

theorem cpLt_irrefl (x : CanonPoint) : ¬ cpLt x x :=
  DyadicQ.lt_irrefl (psi x)

theorem cpLt_asymm {x y : CanonPoint} (h : cpLt x y) : ¬ cpLt y x :=
  DyadicQ.lt_asymm h

theorem cpLt_trans {x y z : CanonPoint} (hxy : cpLt x y) (hyz : cpLt y z) : cpLt x z :=
  DyadicQ.lt_trans hxy hyz

theorem cpLt_trichotomy (x y : CanonPoint) : cpLt x y ∨ x = y ∨ cpLt y x := by
  rcases DyadicQ.lt_trichotomy (psi x) (psi y) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (psi_injective heq))
  · exact Or.inr (Or.inr hgt)

theorem cpLt_of_slot_lt {x y : CanonPoint} (h : x.slot < y.slot) : cpLt x y :=
  psi_lt_of_slot_lt h

theorem cpLt_iff_cpLe_and_ne {x y : CanonPoint} :
    cpLt x y ↔ cpLe x y ∧ x ≠ y := by
  unfold cpLt cpLe DyadicQ.lt DyadicQ.le
  constructor
  · intro h
    refine ⟨Nat.le_of_lt h, fun heq => ?_⟩
    subst heq
    exact Nat.lt_irrefl _ h
  · rintro ⟨hle, hne⟩
    have hneq : ¬ (psi x).eq (psi y) := fun heq => hne (psi_injective heq)
    unfold DyadicQ.eq at hneq
    omega

theorem cpLe_iff_cpLt_or_eq {x y : CanonPoint} :
    cpLe x y ↔ cpLt x y ∨ x = y := by
  unfold cpLe cpLt DyadicQ.le DyadicQ.lt
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (psi_injective heq)
  · rintro (hlt | rfl)
    · exact Nat.le_of_lt hlt
    · exact Nat.le_refl _

/-- **Exact Strict Order-Preservation of `evalStepFwd` and `evalLSRope` (`[机证]`):** -/
theorem evalStepFwd_strict_mono (m : Nat) {x y : CanonPoint} (h : cpLt x y) :
    cpLt (evalStepFwd m x) (evalStepFwd m y) :=
  evalStepFwd_strictMono m h

theorem evalLSRope_strict_mono (r : LSRope) (x y : CanonPoint) :
    cpLt (evalLSRope r x) (evalLSRope r y) ↔ cpLt x y :=
  evalLSRope_lt_iff r x y

theorem evalLSRope_le_iff (r : LSRope) (x y : CanonPoint) :
    cpLe (evalLSRope r x) (evalLSRope r y) ↔ cpLe x y := by
  rw [cpLe_iff_cpLt_or_eq, cpLe_iff_cpLt_or_eq, evalLSRope_strict_mono]
  constructor
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · right
      have h1 := congrArg (evalLSRope (.rev r)) heq
      have hix : evalLSRope (.rev r) (evalLSRope r x) = x := by
        simpa [evalLSRope_cat] using evalLSRope_rev_inv_right r x
      have hiy : evalLSRope (.rev r) (evalLSRope r y) = y := by
        simpa [evalLSRope_cat] using evalLSRope_rev_inv_right r y
      rwa [hix, hiy] at h1
  · rintro (hlt | rfl)
    · exact Or.inl hlt
    · exact Or.inr rfl

/-- **Exact Bijectivity of EVERY `LSRope` on `CanonPoint` (`[机证]`):** -/
theorem evalLSRope_inv_eq (r : LSRope) (x y : CanonPoint) :
    evalLSRope r x = y ↔ x = evalLSRope (.rev r) y := by
  constructor
  · intro h
    subst h
    have hi := evalLSRope_rev_inv_right r x
    simpa [evalLSRope_cat] using hi.symm
  · intro h
    subst h
    have hi := evalLSRope_rev_inv_left r y
    simpa [evalLSRope_cat] using hi

theorem evalLSRope_inj (r : LSRope) {x y : CanonPoint}
    (h : evalLSRope r x = evalLSRope r y) : x = y := by
  have h1 := congrArg (evalLSRope (.rev r)) h
  have hix : evalLSRope (.rev r) (evalLSRope r x) = x := by
    simpa [evalLSRope_cat] using evalLSRope_rev_inv_right r x
  have hiy : evalLSRope (.rev r) (evalLSRope r y) = y := by
    simpa [evalLSRope_cat] using evalLSRope_rev_inv_right r y
  rwa [hix, hiy] at h1

theorem evalLSRope_surj (r : LSRope) : Function.Surjective (evalLSRope r) := by
  intro y
  refine ⟨evalLSRope (.rev r) y, ?_⟩
  simpa [evalLSRope_cat] using evalLSRope_rev_inv_left r y

theorem evalLSRope_bijective (r : LSRope) :
    Function.Injective (evalLSRope r) ∧ Function.Surjective (evalLSRope r) :=
  ⟨fun _ _ h => evalLSRope_inj r h, evalLSRope_surj r⟩

/-- Iterated `LSRope` power `r^e` via `.cat`. -/
def ropePow (r : LSRope) : Nat → LSRope
  | 0 => .id
  | e + 1 => .cat (ropePow r e) r

/-- Iterated `List Gen4` power `w^e`. -/
def wordPow (w : List Gen4) : Nat → List Gen4
  | 0 => []
  | e + 1 => wordPow w e ++ w

/-- Binary-squaring `LSRope` power (`O(log e)` DAG recursion depth). -/
def ropeSqPow (r : LSRope) : Nat → LSRope
  | 0 => .id
  | 1 => r
  | n + 2 =>
    let half := ropeSqPow r ((n + 2) / 2)
    if (n + 2) % 2 = 0 then .cat half half
    else .cat (.cat half half) r

/-- Two-sided conjugation `a · r · a⁻¹` in `LSRope` (left-to-right semantics). -/
def ropeConj (a r : LSRope) : LSRope :=
  .cat (.cat a r) (.rev a)

@[simp] theorem evalLSRope_ropePow_zero (r : LSRope) (x : CanonPoint) :
    evalLSRope (ropePow r 0) x = x := rfl

@[simp] theorem evalLSRope_ropePow_succ (r : LSRope) (e : Nat) (x : CanonPoint) :
    evalLSRope (ropePow r (e + 1)) x = evalLSRope r (evalLSRope (ropePow r e) x) := rfl

theorem evalLSRope_ropePow_succ_inner (r : LSRope) (e : Nat) (x : CanonPoint) :
    evalLSRope (ropePow r (e + 1)) x = evalLSRope (ropePow r e) (evalLSRope r x) := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    simp only [evalLSRope_ropePow_succ] at ih ⊢
    rw [ih]

theorem evalLSRope_ropePow_add (r : LSRope) (a b : Nat) (x : CanonPoint) :
    evalLSRope (ropePow r (a + b)) x = evalLSRope (.cat (ropePow r a) (ropePow r b)) x := by
  induction b generalizing x with
  | zero => simp [ropePow]
  | succ b ih =>
    simp only [evalLSRope_cat, evalLSRope_ropePow_succ] at ih ⊢
    rw [← Nat.add_assoc, evalLSRope_ropePow_succ, ih]

theorem evalLSRope_ropePow_mul (r : LSRope) (a b : Nat) (x : CanonPoint) :
    evalLSRope (ropePow r (a * b)) x = evalLSRope (ropePow (ropePow r a) b) x := by
  induction b generalizing x with
  | zero => simp [ropePow]
  | succ b ih =>
    rw [Nat.mul_succ, evalLSRope_ropePow_add, evalLSRope_cat, ih, evalLSRope_ropePow_succ]

theorem evalWord4_wordPow_compile (r : LSRope) (e : Nat) (x : CanonPoint) :
    evalWord4 (wordPow (compileLSRope r) e) x = evalLSRope (ropePow r e) x := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    simp only [wordPow, evalWord4_append, ih, evalWord4_compileLSRope, evalLSRope_ropePow_succ]

theorem evalLSRope_sqRope_eq_ropePow (r : LSRope) (d : Nat) (x : CanonPoint) :
    evalLSRope (sqRope r d) x = evalLSRope (ropePow r (2 ^ d)) x := by
  induction d generalizing x with
  | zero =>
    simp [sqRope, ropePow]
  | succ d ih =>
    simp only [sqRope, evalLSRope_cat, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    rw [hpow, evalLSRope_ropePow_add, evalLSRope_cat]

theorem evalLSRope_ropeSqPow_eq (r : LSRope) (e : Nat) (x : CanonPoint) :
    evalLSRope (ropeSqPow r e) x = evalLSRope (ropePow r e) x := by
  match e with
  | 0 => simp [ropeSqPow, ropePow]
  | 1 => simp [ropeSqPow, ropePow]
  | n + 2 =>
    have ih := fun z => evalLSRope_ropeSqPow_eq r ((n + 2) / 2) z
    by_cases heven : (n + 2) % 2 = 0
    · simp only [ropeSqPow, heven, ↓reduceIte, evalLSRope_cat]
      rw [ih x, ih _, ← evalLSRope_cat, ← evalLSRope_ropePow_add]
      have hdiv : (n + 2) / 2 + (n + 2) / 2 = n + 2 := by omega
      rw [hdiv]
    · simp only [ropeSqPow, heven, ↓reduceIte, evalLSRope_cat]
      rw [ih x, ih _]
      have hadd := evalLSRope_ropePow_add r ((n + 2) / 2) ((n + 2) / 2) x
      simp only [evalLSRope_cat] at hadd
      have hdiv : (n + 2) / 2 + (n + 2) / 2 + 1 = n + 2 := by omega
      rw [← hadd, ← evalLSRope_ropePow_succ, hdiv]
termination_by e

/-- **Stabilizer Fixed-Point Exponent Collapse (`ropePow_fixpoint_collapse` `[机证]`):**
    If `evalLSRope r p = p`, then `evalLSRope (ropePow r e) p = p` for EVERY exponent `e : Nat`
    (`O(1)` evaluation collapse independent of `e = 2^k`!). -/
theorem ropePow_fixpoint_collapse (r : LSRope) (p : CanonPoint)
    (hfix : evalLSRope r p = p) (e : Nat) :
    evalLSRope (ropePow r e) p = p := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [evalLSRope_ropePow_succ, ih, hfix]

theorem sqRope_fixpoint_collapse (r : LSRope) (p : CanonPoint)
    (hfix : evalLSRope r p = p) (d : Nat) :
    evalLSRope (sqRope r d) p = p := by
  rw [evalLSRope_sqRope_eq_ropePow]
  exact ropePow_fixpoint_collapse r p hfix (2 ^ d)

theorem ropePow_strict_mono (r : LSRope) (e : Nat) (x y : CanonPoint) :
    cpLt (evalLSRope (ropePow r e) x) (evalLSRope (ropePow r e) y) ↔ cpLt x y := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [evalLSRope_ropePow_succ, evalLSRope_strict_mono, ih]

/-- **Strictly Monotone Increasing Orbit (`ropePow_orbit_inc` `[机证]`):** -/
theorem ropePow_orbit_inc {r : LSRope} {p : CanonPoint}
    (hinc : cpLt p (evalLSRope r p)) :
    ∀ {e1 e2 : Nat}, e1 < e2 →
      cpLt (evalLSRope (ropePow r e1) p) (evalLSRope (ropePow r e2) p) := by
  have hstep : ∀ e : Nat, cpLt (evalLSRope (ropePow r e) p) (evalLSRope (ropePow r (e + 1)) p) := by
    intro e
    rw [evalLSRope_ropePow_succ_inner, ropePow_strict_mono]
    exact hinc
  intro e1 e2 hlt
  induction hlt with
  | refl => exact hstep e1
  | @step m _ ih => exact cpLt_trans ih (hstep m)

/-- **Strictly Monotone Decreasing Orbit (`ropePow_orbit_dec` `[机证]`):** -/
theorem ropePow_orbit_dec {r : LSRope} {p : CanonPoint}
    (hdec : cpLt (evalLSRope r p) p) :
    ∀ {e1 e2 : Nat}, e1 < e2 →
      cpLt (evalLSRope (ropePow r e2) p) (evalLSRope (ropePow r e1) p) := by
  have hstep : ∀ e : Nat, cpLt (evalLSRope (ropePow r (e + 1)) p) (evalLSRope (ropePow r e) p) := by
    intro e
    rw [evalLSRope_ropePow_succ_inner, ropePow_strict_mono]
    exact hdec
  intro e1 e2 hlt
  induction hlt with
  | refl => exact hstep e1
  | @step m _ ih => exact cpLt_trans (hstep m) ih

/-- **Torsion-Free No-Nontrivial-Cycle Theorem (`ropePow_no_nontrivial_cycle` `[机证]`):**
    For EVERY `e > 0`, `evalLSRope (ropePow r e) p = p ↔ evalLSRope r p = p`!
    No point in `CanonPoint` can have finite orbit size `≥ 2` under any `LSRope`. -/
theorem ropePow_no_nontrivial_cycle (r : LSRope) (p : CanonPoint) {e : Nat} (he : 0 < e) :
    evalLSRope (ropePow r e) p = p ↔ evalLSRope r p = p := by
  constructor
  · intro heq
    rcases cpLt_trichotomy p (evalLSRope r p) with hinc | hfix | hdec
    · have hlt := ropePow_orbit_inc hinc he
      rw [heq] at hlt
      exact absurd hlt (cpLt_irrefl p)
    · exact hfix.symm
    · have hlt := ropePow_orbit_dec hdec he
      rw [heq] at hlt
      exact absurd hlt (cpLt_irrefl p)
  · intro hfix
    exact ropePow_fixpoint_collapse r p hfix e

/-- If `p` is NOT fixed by `r`, then all orbit points `r^e(p)` (`e : Nat`) are pairwise distinct. -/
theorem ropePow_orbit_inj_of_ne {r : LSRope} {p : CanonPoint} (hne : evalLSRope r p ≠ p)
    {e1 e2 : Nat} (heq : evalLSRope (ropePow r e1) p = evalLSRope (ropePow r e2) p) :
    e1 = e2 := by
  by_cases he : e1 = e2
  · exact he
  · rcases Nat.lt_or_gt_of_ne he with h12 | h21
    · rcases cpLt_trichotomy p (evalLSRope r p) with hinc | hfix | hdec
      · have hlt := ropePow_orbit_inc hinc h12
        rw [heq] at hlt
        exact absurd hlt (cpLt_irrefl _)
      · exact absurd hfix.symm hne
      · have hlt := ropePow_orbit_dec hdec h12
        rw [heq] at hlt
        exact absurd hlt (cpLt_irrefl _)
    · rcases cpLt_trichotomy p (evalLSRope r p) with hinc | hfix | hdec
      · have hlt := ropePow_orbit_inc hinc h21
        rw [heq] at hlt
        exact absurd hlt (cpLt_irrefl _)
      · exact absurd hfix.symm hne
      · have hlt := ropePow_orbit_dec hdec h21
        rw [heq] at hlt
        exact absurd hlt (cpLt_irrefl _)

/-- **Monotone Shift Compression (`ropePow_bshift_exact` `[机证]`):**
    Iterated single-site shifts compress algebraically to integer multiplication of shift `e * k`
    (evaluated in `O(1)`/`O(log(e*|k|))` arithmetic via `evalBShiftFastFwd`/`evalBShiftFastBwd`). -/
theorem ropePow_bshift_exact (m : Nat) (k : Int) (e : Nat) (x : CanonPoint) :
    evalLSRope (ropePow (.bshift ⟨m, k⟩) e) x = evalLSRope (.bshift ⟨m, (e : Int) * k⟩) x := by
  induction e generalizing x with
  | zero =>
    simp [ropePow, evalLSRope, evalLSRopeDir, evalBShift, iterStepFwd]
  | succ e ih =>
    rw [evalLSRope_ropePow_succ, ih]
    simp only [evalLSRope_bshift]
    rw [bshift_coalesce]
    have hsucc : ((e + 1 : Nat) : Int) = (e : Int) + 1 := by omega
    have hmul : (e : Int) * k + k = ((e + 1 : Nat) : Int) * k := by
      rw [hsucc, Int.add_mul, Int.one_mul]
    rw [hmul]

theorem ropePow_del0_exact (e : Nat) :
    evalLSRope (ropePow del0 e) CanonPoint.zero = zeroRayPoint e [] rfl := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [evalLSRope_ropePow_succ, ih, evalLSRope_del0_zeroRay]

theorem ropePow_x0f_exact (e : Nat) :
    evalLSRope (ropePow (.bshift ⟨0, 1⟩) e) CanonPoint.zero = ⟨e, [], rfl⟩ := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [evalLSRope_ropePow_succ, ih]
    simp only [evalLSRope_bshift, evalBShift]
    cases e with
    | zero => exact evalStepFwd_eq_nil 0
    | succ e' => exact evalStepFwd_gt (by omega : 0 < e' + 1) [] rfl

/-- **`lift`–`ropePow` Exact Semantic Commutation (`ropePow_lift_commute` `[机证]`):** -/
theorem ropePow_lift_commute (r : LSRope) (d e : Nat) (x : CanonPoint) :
    evalLSRope (.lift (ropePow r e) d) x = evalLSRope (ropePow (.lift r d) e) x := by
  induction e generalizing x with
  | zero =>
    simp only [ropePow, evalLSRope, evalLSRopeDir]
    split
    · rfl
    · exact CanonPoint.ext (by simp; omega) rfl
  | succ e ih =>
    rw [ropePow, evalLSRope_lift_cat, evalLSRope_cat, ih]
    rfl

/-- **Conjugate Orbit Compression (`ropePow_conj_exact` `[机证]`):**
    `(a · r · a⁻¹)^e` acts semantically identically to `a · r^e · a⁻¹` for ALL `a, r, e, x`! -/
theorem ropePow_conj_exact (a r : LSRope) (e : Nat) (x : CanonPoint) :
    evalLSRope (ropePow (ropeConj a r) e) x = evalLSRope (ropeConj a (ropePow r e)) x := by
  induction e generalizing x with
  | zero =>
    simp only [ropePow, ropeConj, evalLSRope_id, evalLSRope_cat]
    have hi := evalLSRope_rev_inv_right a x
    simpa [evalLSRope_cat] using hi.symm
  | succ e ih =>
    rw [evalLSRope_ropePow_succ, ih]
    simp only [ropeConj, evalLSRope_cat, evalLSRope_ropePow_succ]
    have hi : evalLSRope a (evalLSRope (.rev a) (evalLSRope (ropePow r e) (evalLSRope a x))) =
        evalLSRope (ropePow r e) (evalLSRope a x) := by
      simpa [evalLSRope_cat] using evalLSRope_rev_inv_left a _
    rw [hi]

/-- Conjugate fixed-point collapse across `e = 2^k` conjugations (as in `RC2^k_NOT_C2g`). -/
theorem ropePow_conj_fixpoint_collapse (a r : LSRope) (p : CanonPoint)
    (hfix : evalLSRope r (evalLSRope a p) = evalLSRope a p) (e : Nat) :
    evalLSRope (ropePow (ropeConj a r) e) p = p := by
  rw [ropePow_conj_exact]
  simp only [ropeConj, evalLSRope_cat]
  rw [ropePow_fixpoint_collapse r (evalLSRope a p) hfix e]
  simpa [evalLSRope_cat] using evalLSRope_rev_inv_right a p

theorem ropePow_conj_target_equiv (a r : LSRope) (e : Nat) (p q : CanonPoint) :
    evalLSRope (ropePow (ropeConj a r) e) p = q ↔
      evalLSRope (ropePow r e) (evalLSRope a p) = evalLSRope a q := by
  rw [ropePow_conj_exact]
  simp only [ropeConj, evalLSRope_cat]
  rw [evalLSRope_inv_eq (.rev a) (evalLSRope (ropePow r e) (evalLSRope a p)) q]
  have hrev2 : ∀ z : CanonPoint, evalLSRope (.rev (.rev a)) z = evalLSRope a z := fun _ => rfl
  rw [hrev2 q]

/-- **Fast Closed-Form `bshift` Orbit Jump (`ropePow_bshift_fast_jump` `[机证]`):**
    Power iteration `ropePow (.bshift ⟨m, k⟩) e` evaluates directly via `O(1)`/`O(log)` closed-form
    `evalBShiftFastFwd` / `evalBShiftFastBwd` without unfolding `e` unit steps. -/
theorem ropePow_bshift_fast_jump (m : Nat) (k : Int) (e : Nat) (x : CanonPoint) :
    evalLSRope (ropePow (.bshift ⟨m, k⟩) e) x =
      if 0 ≤ k then evalBShiftFastFwd m (e * k.toNat) x
      else evalBShiftFastBwd m (e * (-k).toNat) x := by
  rw [ropePow_bshift_exact]
  simp only [evalLSRope_bshift, evalBShift]
  by_cases hk : 0 ≤ k
  · have hmul : 0 ≤ (e : Int) * k := Int.mul_nonneg (Int.natCast_nonneg e) hk
    have hnat : ((e : Int) * k).toNat = e * k.toNat := by
      have hk_eq : k = (k.toNat : Int) := by omega
      have h_eq : (e : Int) * k = ((e * k.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, ← hk_eq]
      rw [h_eq, Int.toNat_natCast]
    rw [if_pos hmul, if_pos hk, hnat]
    exact (evalBShiftFastFwd_eq_iter m (e * k.toNat) x).symm
  · by_cases he0 : e = 0
    · subst he0
      have h0 : (0 : Int) ≤ ((0 : Nat) : Int) * k := by simp
      rw [if_pos h0, if_neg hk, Nat.zero_mul]
      simp [iterStepFwd, evalBShiftFastBwd]
    · have hkneg : k < 0 := by omega
      have hepos : (0 : Int) < e := by omega
      have hmul_neg : (e : Int) * k < 0 := Int.mul_neg_of_pos_of_neg hepos hkneg
      have hnot : ¬ (0 ≤ (e : Int) * k) := by omega
      have hnat : (-((e : Int) * k)).toNat = e * (-k).toNat := by
        have hk_eq : -k = ((-k).toNat : Int) := by omega
        have h_eq : -((e : Int) * k) = ((e * (-k).toNat : Nat) : Int) := by
          rw [← Int.mul_neg, Int.natCast_mul, ← hk_eq]
        rw [h_eq, Int.toNat_natCast]
      rw [if_neg hnot, if_neg hk, hnat]
      exact (evalBShiftFastBwd_eq_iter m (e * (-k).toNat) x).symm

/-- **UpRay Stabilizer Collapse & Infinite Orbit Dichotomy on `[F, F]` Witnesses (`[机证]`):**
    1. `g01` and `subsetProd 0 bs` collapse to identity for ALL exponents `e` on `UpRay 1` / `UpRay bs.length`.
    2. On the witness point `⟨0, [false], rfl⟩` in `(0, 1)`, `g01^e` generates pairwise distinct orbit points. -/
theorem g01_ropePow_fixes_upRay1 (e : Nat) :
    QueryObsEquiv (UpRay 1) (ropePow g01 e) .id := by
  intro x hx
  exact ropePow_fixpoint_collapse g01 x (g01_fixes_slot_ge_1 x hx) e

theorem subsetProd_ropePow_fixes_upRay (bs : List Bool) (e : Nat) :
    QueryObsEquiv (UpRay bs.length) (ropePow (subsetProd 0 bs) e) .id := by
  intro x hx
  exact ropePow_fixpoint_collapse (subsetProd 0 bs) x (subsetProd_fixes_upRay bs x hx) e

theorem g01_ropePow_orbit_infinite {e1 e2 : Nat}
    (heq : evalLSRope (ropePow g01 e1) ⟨0, [false], rfl⟩ =
           evalLSRope (ropePow g01 e2) ⟨0, [false], rfl⟩) :
    e1 = e2 :=
  ropePow_orbit_inj_of_ne g01_nontrivial heq

/-- Syntactic DAG depth of an `LSRope`. -/
def ropeDepth : LSRope → Nat
  | .id => 0
  | .bshift _ => 0
  | .cat a b => 1 + max (ropeDepth a) (ropeDepth b)
  | .rev a => 1 + ropeDepth a
  | .lift a _ => 1 + ropeDepth a

/-- **`ropeSqPow` Logarithmic Depth Bound (`ropeDepth_ropeSqPow_le` `[机证]`):** -/
theorem ropeDepth_ropeSqPow_le (r : LSRope) (e : Nat) :
    ropeDepth (ropeSqPow r e) ≤ ropeDepth r + 2 * (Nat.log2 e + 1) := by
  match e with
  | 0 => simp [ropeSqPow, ropeDepth]
  | 1 => simp [ropeSqPow]
  | n + 2 =>
    have ih := ropeDepth_ropeSqPow_le r ((n + 2) / 2)
    have hlog : Nat.log2 (n + 2) = Nat.log2 ((n + 2) / 2) + 1 := by
      rw [Nat.log2_def]
      exact if_pos (by omega : 2 ≤ n + 2)
    by_cases heven : (n + 2) % 2 = 0
    · simp only [ropeSqPow, heven, ↓reduceIte, ropeDepth]
      omega
    · simp only [ropeSqPow, heven, ↓reduceIte, ropeDepth]
      omega

/-! ============================================================================
    PART 3 — Complexity Hierarchy Algebraic Bridge (`EAL <= Tarjan-DS3 <= Poly`)
    ============================================================================ -/

/-- Pure structurally-recursive iteration helper for the Péter–Ackermann function. -/
def iterAck (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | m + 1 => f (iterAck f m)

/-- Exact two-argument Péter–Ackermann function `A(k, m)` via pure structural recursion. -/
def ack : Nat → Nat → Nat
  | 0, m => m + 1
  | k + 1, m => iterAck (ack k) m

@[simp] theorem ack_zero (m : Nat) : ack 0 m = m + 1 := rfl

@[simp] theorem ack_succ_zero (k : Nat) : ack (k + 1) 0 = ack k 1 := rfl

@[simp] theorem ack_succ_succ (k m : Nat) : ack (k + 1) (m + 1) = ack k (ack (k + 1) m) := rfl

theorem ack_gt_right (k : Nat) : ∀ m : Nat, m < ack k m := by
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    induction m with
    | zero =>
      rw [ack_succ_zero]
      exact Nat.lt_trans (Nat.zero_lt_one) (ih 1)
    | succ m ihm =>
      rw [ack_succ_succ]
      have h1 : m + 1 ≤ ack (k + 1) m := ihm
      have h2 : ack (k + 1) m < ack k (ack (k + 1) m) := ih _
      omega

theorem ack_ge_add_one (k m : Nat) : m + 1 ≤ ack k m :=
  ack_gt_right k m

theorem ack_mono_right_step (k : Nat) : ∀ m : Nat, ack k m < ack k (m + 1) := by
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [ack_succ_succ]
    exact ack_gt_right k (ack (k + 1) m)

theorem ack_strict_mono_right (k : Nat) {m1 m2 : Nat} (h : m1 < m2) :
    ack k m1 < ack k m2 := by
  induction h with
  | refl => exact ack_mono_right_step k m1
  | @step m _ ih => exact Nat.lt_trans ih (ack_mono_right_step k m)

theorem ack_mono_right (k : Nat) {m1 m2 : Nat} (h : m1 ≤ m2) :
    ack k m1 ≤ ack k m2 := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (ack_strict_mono_right k hlt)

theorem ack_ge_add_two {k : Nat} (hk : 1 ≤ k) (m : Nat) : m + 2 ≤ ack k m := by
  cases k with
  | zero => omega
  | succ k' =>
    induction m with
    | zero =>
      rw [ack_succ_zero]
      have h := ack_ge_add_one k' 1
      omega
    | succ m ihm =>
      rw [ack_succ_succ]
      have h := ack_ge_add_one k' (ack (k' + 1) m)
      omega

theorem ack_succ_le_left (k m : Nat) : ack k (m + 1) ≤ ack (k + 1) m := by
  cases m with
  | zero => exact Nat.le_refl _
  | succ m' =>
    rw [ack_succ_succ]
    apply ack_mono_right k
    exact ack_ge_add_two (by omega : 1 ≤ k + 1) m'

theorem ack_lt_succ_left (k m : Nat) : ack k m < ack (k + 1) m :=
  Nat.lt_of_lt_of_le (ack_mono_right_step k m) (ack_succ_le_left k m)

theorem ack_mono_left {k1 k2 : Nat} (hk : k1 ≤ k2) (m : Nat) : ack k1 m ≤ ack k2 m := by
  induction hk with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_lt_succ_left k m))

theorem ack_diag_strict_mono {k1 k2 : Nat} (h : k1 < k2) : ack k1 k1 < ack k2 k2 := by
  have h1 : ack k1 k1 < ack k2 k1 := by
    cases h with
    | refl => exact ack_lt_succ_left k1 k1
    | @step m hm =>
      exact Nat.lt_of_le_of_lt (ack_mono_left (Nat.le_of_lt hm) k1) (ack_lt_succ_left m k1)
  have h2 : ack k2 k1 < ack k2 k2 := ack_strict_mono_right k2 h
  exact Nat.lt_trans h1 h2

theorem ack_one (m : Nat) : ack 1 m = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ack_succ_succ, ih, ack_zero]

theorem ack_two (m : Nat) : ack 2 m = 2 * m + 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ack_succ_succ, ih, ack_one]
    omega

theorem ack_three_add_three (m : Nat) : ack 3 m + 3 = 2 ^ (m + 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [ack_succ_succ, ack_two]
    have hpow : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Nat.pow_succ]
      omega
    have hmul2 : 2 * ack 3 m + 3 + 3 = 2 * (ack 3 m + 3) := by omega
    rw [hmul2, ih, hpow]

theorem ack_four_one : ack 4 1 = 65533 := by
  have h40 : ack 4 0 = 13 := by
    rw [ack_succ_zero]
    have h3 := ack_three_add_three 1
    have h2 : 2 ^ (1 + 3) = 16 := by decide
    omega
  rw [ack_succ_succ, h40]
  have h3 := ack_three_add_three 13
  have h2 : 2 ^ (13 + 3) = 65536 := by decide
  omega

private theorem pow2_succ_le_pow2_pow2 (m : Nat) : 2 ^ (m + 1) ≤ 2 ^ (2 ^ m) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    omega

theorem ack_four_tower_lower {m : Nat} (hm : 1 ≤ m) : 2 ^ (2 ^ m) ≤ ack 4 m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [ack_four_one]
      decide
    | succ m' =>
      have ihm := ih (by omega : 1 ≤ m' + 1)
      rw [ack_succ_succ]
      change 2 ^ (2 ^ (m' + 2)) ≤ ack 3 (ack 4 (m' + 1))
      have h3 := ack_three_add_three (ack 4 (m' + 1))
      have hpow := pow2_succ_le_pow2_pow2 (m' + 1)
      have hexp : 2 ^ (m' + 2) + 3 ≤ ack 4 (m' + 1) + 3 := by
        have h1 : m' + 1 + 1 = m' + 2 := by omega
        rw [h1] at hpow
        omega
      have hpow_le : 2 ^ (2 ^ (m' + 2) + 3) ≤ 2 ^ (ack 4 (m' + 1) + 3) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      have h8 : 2 ^ (2 ^ (m' + 2) + 3) = 8 * 2 ^ (2 ^ (m' + 2)) := by
        rw [Nat.pow_add, show 2 ^ 3 = 8 by decide]
        ac_rfl
      have hge1 : 1 ≤ 2 ^ (2 ^ (m' + 2)) := Nat.two_pow_pos _
      omega

theorem ack_diag_tower_lower {k : Nat} (hk : 4 ≤ k) : 2 ^ (2 ^ k) ≤ ack k k :=
  Nat.le_trans (ack_four_tower_lower (by omega : 1 ≤ k)) (ack_mono_left hk k)

/-- Bounded search returning the least `k` such that `N ≤ ack k k`. -/
def invAckSearch (N : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc => if N ≤ ack acc acc then acc else invAckSearch N fuel (acc + 1)

/-- **True Inverse-Ackermann Function `invAck N = min { k | N ≤ A(k, k) }` (`[机证]`):** -/
def invAck (N : Nat) : Nat :=
  invAckSearch N N 0

private theorem invAckSearch_spec (N fuel acc : Nat) (hbound : N ≤ ack (acc + fuel) (acc + fuel)) :
    N ≤ ack (invAckSearch N fuel acc) (invAckSearch N fuel acc) ∧
    (∀ j : Nat, acc ≤ j → j < invAckSearch N fuel acc → ack j j < N) := by
  induction fuel generalizing acc with
  | zero =>
    simp only [invAckSearch, Nat.add_zero] at hbound ⊢
    exact ⟨hbound, fun j hj1 hj2 => by omega⟩
  | succ fuel ih =>
    simp only [invAckSearch]
    by_cases hle : N ≤ ack acc acc
    · rw [if_pos hle]
      exact ⟨hle, fun j hj1 hj2 => by omega⟩
    · rw [if_neg hle]
      have hbound' : N ≤ ack (acc + 1 + fuel) (acc + 1 + fuel) := by
        have heq : acc + 1 + fuel = acc + (fuel + 1) := by omega
        rwa [heq]
      obtain ⟨hsp, hmin⟩ := ih (acc + 1) hbound'
      refine ⟨hsp, fun j hj1 hj2 => ?_⟩
      by_cases hja : j = acc
      · subst hja; omega
      · exact hmin j (by omega) hj2

theorem invAck_spec (N : Nat) : N ≤ ack (invAck N) (invAck N) := by
  unfold invAck
  exact (invAckSearch_spec N N 0 (by simpa using Nat.le_of_lt (ack_gt_right N N))).1

theorem invAck_minimal (N k : Nat) (hk : k < invAck N) : ack k k < N := by
  unfold invAck at hk
  exact (invAckSearch_spec N N 0 (by simpa using Nat.le_of_lt (ack_gt_right N N))).2
    k (Nat.zero_le k) hk

theorem invAck_le_iff (N k : Nat) : invAck N ≤ k ↔ N ≤ ack k k := by
  constructor
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact invAck_spec N
    · exact Nat.le_trans (invAck_spec N) (Nat.le_of_lt (ack_diag_strict_mono hlt))
  · intro hle
    by_cases hle' : invAck N ≤ k
    · exact hle'
    · have hk : k < invAck N := by omega
      have hlt := invAck_minimal N k hk
      omega

theorem invAck_mono {a b : Nat} (h : a ≤ b) : invAck a ≤ invAck b :=
  (invAck_le_iff a (invAck b)).mpr (Nat.le_trans h (invAck_spec b))

theorem invAck_ack_diag (k : Nat) : invAck (ack k k) = k := by
  have h1 : invAck (ack k k) ≤ k := (invAck_le_iff (ack k k) k).mpr (Nat.le_refl _)
  have h2 : ¬ invAck (ack k k) < k := fun hlt => by
    have hlt2 := ack_diag_strict_mono hlt
    have hsp := invAck_spec (ack k k)
    omega
  omega

/-- **Universal Upper Bound `invAck N ≤ Nat.log2 N` (`[机证]`):** -/
theorem invAck_le_log2 (N : Nat) : invAck N ≤ Nat.log2 N := by
  match N with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | n + 8 =>
    have hge8 : 8 ≤ n + 8 := by omega
    have hk3 : 3 ≤ Nat.log2 (n + 8) := by
      by_cases hle : 3 ≤ Nat.log2 (n + 8)
      · exact hle
      · have hk2 : Nat.log2 (n + 8) + 1 ≤ 3 := by omega
        have hn : n + 8 < 2 ^ (Nat.log2 (n + 8) + 1) :=
          (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        have hp : 2 ^ (Nat.log2 (n + 8) + 1) ≤ 2 ^ 3 :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hk2
        omega
    have hn_lt : n + 8 < 2 ^ (Nat.log2 (n + 8) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have h3 : ack 3 (Nat.log2 (n + 8)) + 3 = 2 ^ (Nat.log2 (n + 8) + 3) :=
      ack_three_add_three (Nat.log2 (n + 8))
    have hpow4 : 2 ^ (Nat.log2 (n + 8) + 3) = 4 * 2 ^ (Nat.log2 (n + 8) + 1) := by
      rw [show Nat.log2 (n + 8) + 3 = (Nat.log2 (n + 8) + 1) + 2 by omega, Nat.pow_add,
          show 2 ^ 2 = 4 by decide]
      ac_rfl
    have h16 : 16 ≤ 2 ^ (Nat.log2 (n + 8) + 1) := by
      have : (16 : Nat) = 2 ^ 4 := by decide
      rw [this]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hbound3 : n + 8 ≤ ack 3 (Nat.log2 (n + 8)) := by omega
    have hbound : n + 8 ≤ ack (Nat.log2 (n + 8)) (Nat.log2 (n + 8)) :=
      Nat.le_trans hbound3 (ack_mono_left hk3 (Nat.log2 (n + 8)))
    exact (invAck_le_iff (n + 8) (Nat.log2 (n + 8))).mpr hbound

theorem invAck_strict_gap_examples :
    invAck 61 = 3 ∧ Nat.log2 61 = 5 ∧ invAck 65533 = 4 ∧ Nat.log2 65533 = 15 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · have h61 : ack 3 3 = 61 := by decide
    rw [← h61]
    exact invAck_ack_diag 3
  · have h41_le : ack 4 1 ≤ ack 4 4 := ack_mono_right 4 (by decide : 1 ≤ 4)
    have hle : invAck 65533 ≤ 4 := (invAck_le_iff 65533 4).mpr (by rw [ack_four_one] at h41_le; exact h41_le)
    have h3 : ¬ invAck 65533 ≤ 3 := by
      intro h
      have hle3 := (invAck_le_iff 65533 3).mp h
      have h61 : ack 3 3 = 61 := by decide
      omega
    omega

theorem invAck_exponentially_below_log2 {k : Nat} (hk : 4 ≤ k) :
    invAck (ack k k) = k ∧ 2 ^ k ≤ Nat.log2 (ack k k) := by
  refine ⟨invAck_ack_diag k, ?_⟩
  have hpow := ack_diag_tower_lower hk
  have hy_pos : ack k k ≠ 0 := by have := Nat.two_pow_pos (2 ^ k); omega
  have hlt : ack k k < 2 ^ (Nat.log2 (ack k k) + 1) :=
    (Nat.log2_lt hy_pos).mp (Nat.lt_succ_self _)
  by_cases hle : 2 ^ k ≤ Nat.log2 (ack k k)
  · exact hle
  · have h1 : Nat.log2 (ack k k) + 1 ≤ 2 ^ k := by omega
    have h2 : 2 ^ (Nat.log2 (ack k k) + 1) ≤ 2 ^ (2 ^ k) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) h1
    omega

/-- **Davenport–Schinzel Order-3 / Tarjan Inverse-Ackermann Cost Bound (`ds3Cost`):**
    `c * (1 + n + u) * (α(2 + n + u) + 1)`. -/
def ds3Cost (c : Nat) : CostBound :=
  fun n u => c * (1 + n + u) * (invAck (2 + n + u) + 1)

theorem ds3Cost_mono_arg {c n1 u1 n2 u2 : Nat} (hn : n1 ≤ n2) (hu : u1 ≤ u2) :
    ds3Cost c n1 u1 ≤ ds3Cost c n2 u2 := by
  unfold ds3Cost
  have h1 : c * (1 + n1 + u1) ≤ c * (1 + n2 + u2) := Nat.mul_le_mul_left c (by omega)
  have h2 : invAck (2 + n1 + u1) + 1 ≤ invAck (2 + n2 + u2) + 1 :=
    Nat.succ_le_succ (invAck_mono (by omega))
  exact Nat.mul_le_mul h1 h2

theorem linearCost_le_ds3Cost (c n u : Nat) :
    linearCost c n u ≤ ds3Cost c n u := by
  unfold linearCost ds3Cost
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem ds3Cost_le_nearLinearCost1 (c n u : Nat) :
    ds3Cost c n u ≤ nearLinearCost c 1 n u := by
  unfold ds3Cost nearLinearCost
  rw [Nat.pow_one]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (invAck_le_log2 (2 + n + u)))

theorem nearLinearCost_mono_exp {c k1 k2 n u : Nat} (hk : k1 ≤ k2) :
    nearLinearCost c k1 n u ≤ nearLinearCost c k2 n u := by
  unfold nearLinearCost
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (Nat.succ_pos _) hk

/-- **Complete Algebraic Complexity Hierarchy Bridge (`EAL <= Tarjan-DS3 <= LS10 <= Poly` `[机证]`):**
    Links EAL (`linearCost`), Tarjan inverse-Ackermann / DS(3) (`ds3Cost`),
    Model W1 `O((n+u) log(n+u))` (`nearLinearCost c 1`), Model W2 `LS10` `O((n+u) log^2(n+u))`
    (`nearLinearCost c 2`), and cubic polynomial bound (`polyCost (c * 4) 3`). -/
theorem eal_ds3_ls10_poly_bridge (c n u : Nat) :
    linearCost c n u ≤ ds3Cost c n u ∧
    ds3Cost c n u ≤ nearLinearCost c 1 n u ∧
    nearLinearCost c 1 n u ≤ nearLinearCost c 2 n u ∧
    nearLinearCost c 2 n u ≤ polyCost (c * 4) 3 n u := by
  refine ⟨linearCost_le_ds3Cost c n u, ds3Cost_le_nearLinearCost1 c n u,
    nearLinearCost_mono_exp (by decide : 1 ≤ 2), ?_⟩
  simpa using nearLinearCost_le_polyCost c 2 n u

theorem ds3Cost_bitRAM_bridge (c n u : Nat) :
    bitRAMOfWordCost n u (ds3Cost c n u) ≤ nearLinearCost c 2 n u := by
  have h1 := Nat.mul_le_mul_right (Nat.log2 (2 + n + u) + 1) (ds3Cost_le_nearLinearCost1 c n u)
  have h2 : bitRAMOfWordCost n u (nearLinearCost c 1 n u) = nearLinearCost c 2 n u :=
    nearLinear_word_to_bitRAM c 1 n u
  unfold bitRAMOfWordCost at h2 ⊢
  omega

private theorem pow2_log2_le_local {k : Nat} (hk : 0 < k) :
    2 ^ Nat.log2 k ≤ k := by
  rw [Nat.log2_def]
  split
  · next h =>
    have hrec : 2 ^ Nat.log2 (k / 2) ≤ k / 2 := pow2_log2_le_local (by omega)
    rw [Nat.pow_succ]
    omega
  · next h =>
    have : k = 1 := by omega
    subst this
    decide

private theorem log2_mono_le_local {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    Nat.log2 a ≤ Nat.log2 b := by
  by_cases h : Nat.log2 a ≤ Nat.log2 b
  · exact h
  · have h1 : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
    have hb_lt : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    have hp_le : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) h1
    have ha_ge : 2 ^ Nat.log2 a ≤ a := pow2_log2_le_local ha
    omega

/-- **Explicit Separation of `P3a` Quadratic `Bit-SLP` Cost Above `ds3Cost` & `EAL` (`[机证]`):**
    For any constants `c` and `cq > 0`, `ds3Cost c n u < cq * u ^ 2` for all `n ≤ u` and `u ≥ U`. -/
theorem quadratic_strictly_exceeds_ds3Cost (c cq : Nat) (hcq : 0 < cq) :
    ∃ U : Nat, ∀ n u : Nat, n ≤ u → U ≤ u → ds3Cost c n u < cq * u ^ 2 := by
  rcases pow2_eventually_beats_linear (3 * c) (9 * c) with ⟨K0, hK0⟩
  refine ⟨max 2 (2 ^ K0), fun n u hnu hUu => ?_⟩
  have hu2 : 2 ≤ u := Nat.le_trans (Nat.le_max_left 2 _) hUu
  have hupow : 2 ^ K0 ≤ u := Nat.le_trans (Nat.le_max_right 2 _) hUu
  have hu_pos : 0 < u := by omega
  have hK_le : K0 ≤ Nat.log2 u := by
    by_cases hle : K0 ≤ Nat.log2 u
    · exact hle
    · have h1 : Nat.log2 u + 1 ≤ K0 := by omega
      have hlt : u < 2 ^ (Nat.log2 u + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have hp : 2 ^ (Nat.log2 u + 1) ≤ 2 ^ K0 := Nat.pow_le_pow_right (by decide : 0 < 2) h1
      omega
  have hbeat : 3 * c * Nat.log2 u + 9 * c < 2 ^ Nat.log2 u := hK0 (Nat.log2 u) hK_le
  have hpowu : 2 ^ Nat.log2 u ≤ u := pow2_log2_le_local hu_pos
  have hlin : 3 * c * (Nat.log2 u + 3) < cq * u := by
    have h1 : 3 * c * (Nat.log2 u + 3) = 3 * c * Nat.log2 u + 9 * c := by
      rw [Nat.mul_add]; omega
    have h2 : u ≤ cq * u := Nat.le_mul_of_pos_left u hcq
    omega
  have hlog : Nat.log2 (2 + n + u) ≤ Nat.log2 u + 2 := by
    have hle4 : 2 + n + u ≤ 4 * u := by omega
    have hm := log2_mono_le_local (by omega : 0 < 2 + n + u) hle4
    have h4u : Nat.log2 (4 * u) ≤ Nat.log2 u + 2 := by
      have hlt : 4 * u < 2 ^ (Nat.log2 u + 3) := by
        have hlt_u : u < 2 ^ (Nat.log2 u + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        have hpow : 2 ^ (Nat.log2 u + 3) = 4 * 2 ^ (Nat.log2 u + 1) := by
          rw [show Nat.log2 u + 3 = (Nat.log2 u + 1) + 2 by omega, Nat.pow_add,
              show 2 ^ 2 = 4 by decide]
          ac_rfl
        omega
      have hlt2 : Nat.log2 (4 * u) < Nat.log2 u + 3 := (Nat.log2_lt (by omega)).mpr hlt
      omega
    exact Nat.le_trans hm h4u
  have hds : ds3Cost c n u ≤ c * (3 * u) * (Nat.log2 u + 3) := by
    have h1 := ds3Cost_le_nearLinearCost1 c n u
    unfold nearLinearCost at h1
    rw [Nat.pow_one] at h1
    have h2 : c * (1 + n + u) ≤ c * (3 * u) := Nat.mul_le_mul_left c (by omega)
    have h3 : Nat.log2 (2 + n + u) + 1 ≤ Nat.log2 u + 3 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 h3)
  have hmul : c * (3 * u) * (Nat.log2 u + 3) < cq * u ^ 2 := by
    have hL : c * (3 * u) * (Nat.log2 u + 3) = (3 * c * (Nat.log2 u + 3)) * u := by ac_rfl
    have hR : cq * u ^ 2 = (cq * u) * u := by rw [Nat.pow_two]; ac_rfl
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right hlin hu_pos
  exact Nat.lt_of_le_of_lt hds hmul

private theorem nat_lt_of_sq_lt {x y : Nat} (h : x * x < y * y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hyx : y ≤ x := by omega
    have hmul : y * y ≤ x * x := Nat.mul_le_mul hyx hyx
    omega

/-- **Explicit Separation of `P3a` Anti-RLE `Ω(u^{1.58})` / `Ω(u^{1.5})` Barrier Above `ds3Cost` (`[机证]`):**
    Whenever a lower bound `B` satisfies `u ^ 3 ≤ B ^ 2` (i.e., `B ≥ u^{1.5}`, covering both
    anti-RLE `Ω(u^{1.58})` on `Comm4_Sq`/`SqAltF0F1` and `Ω(u^2)` on `RC2^k_NOT_C2g + MultiQuery`),
    `ds3Cost c n u < cq * B` for all `n ≤ u` and `u ≥ U`. -/
theorem super15_strictly_exceeds_ds3Cost (c cq : Nat) (hcq : 0 < cq) :
    ∃ U : Nat, ∀ n u B : Nat, n ≤ u → U ≤ u → u ^ 3 ≤ B ^ 2 → ds3Cost c n u < cq * B := by
  rcases pow2_eventually_beats_linear (6 * c) (12 * c) with ⟨H0, hH0⟩
  refine ⟨max 2 (2 ^ (2 * H0)), fun n u B hnu hUu hanti => ?_⟩
  have hu2 : 2 ≤ u := Nat.le_trans (Nat.le_max_left 2 _) hUu
  have hupow : 2 ^ (2 * H0) ≤ u := Nat.le_trans (Nat.le_max_right 2 _) hUu
  have hu_pos : 0 < u := by omega
  have hm_ge : 2 * H0 ≤ Nat.log2 u := by
    by_cases hle : 2 * H0 ≤ Nat.log2 u
    · exact hle
    · have h1 : Nat.log2 u + 1 ≤ 2 * H0 := by omega
      have hlt : u < 2 ^ (Nat.log2 u + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have hp : 2 ^ (Nat.log2 u + 1) ≤ 2 ^ (2 * H0) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) h1
      omega
  have hH_le : H0 ≤ Nat.log2 u / 2 := by omega
  have hbeat : 6 * c * (Nat.log2 u / 2) + 12 * c < 2 ^ (Nat.log2 u / 2) :=
    hH0 (Nat.log2 u / 2) hH_le
  have hlin : 3 * c * (Nat.log2 u + 3) < 2 ^ (Nat.log2 u / 2) := by
    have hmul : 3 * c * (Nat.log2 u + 3) ≤ 6 * c * (Nat.log2 u / 2) + 12 * c := by
      have hm2 : Nat.log2 u ≤ 2 * (Nat.log2 u / 2) + 1 := by omega
      have h1 : Nat.log2 u + 3 ≤ 2 * (Nat.log2 u / 2) + 4 := by omega
      have h2 := Nat.mul_le_mul_left (3 * c) h1
      have h3 : 3 * c * (2 * (Nat.log2 u / 2) + 4) = 6 * c * (Nat.log2 u / 2) + 12 * c := by
        rw [Nat.mul_add]
        have ha : 3 * c * (2 * (Nat.log2 u / 2)) = 6 * c * (Nat.log2 u / 2) := by
          rw [show (6 : Nat) = 3 * 2 by decide]; ac_rfl
        omega
      omega
    omega
  have hsq_half : (2 ^ (Nat.log2 u / 2)) * (2 ^ (Nat.log2 u / 2)) ≤ u := by
    rw [← Nat.pow_add]
    have hexp : Nat.log2 u / 2 + Nat.log2 u / 2 ≤ Nat.log2 u := by omega
    have hp : 2 ^ (Nat.log2 u / 2 + Nat.log2 u / 2) ≤ 2 ^ Nat.log2 u :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    exact Nat.le_trans hp (pow2_log2_le_local hu_pos)
  have hsq_lin : (3 * c * (Nat.log2 u + 3)) * (3 * c * (Nat.log2 u + 3)) < u := by
    have hlt_sq : (3 * c * (Nat.log2 u + 3)) * (3 * c * (Nat.log2 u + 3)) <
        (2 ^ (Nat.log2 u / 2)) * (2 ^ (Nat.log2 u / 2)) := by
      have hpos : 0 < 2 ^ (Nat.log2 u / 2) := Nat.two_pow_pos _
      have h1 : (3 * c * (Nat.log2 u + 3)) * (3 * c * (Nat.log2 u + 3)) ≤
          (2 ^ (Nat.log2 u / 2)) * (3 * c * (Nat.log2 u + 3)) :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hlin)
      have h2 : (2 ^ (Nat.log2 u / 2)) * (3 * c * (Nat.log2 u + 3)) <
          (2 ^ (Nat.log2 u / 2)) * (2 ^ (Nat.log2 u / 2)) :=
        Nat.mul_lt_mul_of_pos_left hlin hpos
      exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_lt_of_le hlt_sq hsq_half
  have hlog : Nat.log2 (2 + n + u) ≤ Nat.log2 u + 2 := by
    have hle4 : 2 + n + u ≤ 4 * u := by omega
    have hm := log2_mono_le_local (by omega : 0 < 2 + n + u) hle4
    have h4u : Nat.log2 (4 * u) ≤ Nat.log2 u + 2 := by
      have hlt : 4 * u < 2 ^ (Nat.log2 u + 3) := by
        have hlt_u : u < 2 ^ (Nat.log2 u + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        have hpow : 2 ^ (Nat.log2 u + 3) = 4 * 2 ^ (Nat.log2 u + 1) := by
          rw [show Nat.log2 u + 3 = (Nat.log2 u + 1) + 2 by omega, Nat.pow_add,
              show 2 ^ 2 = 4 by decide]
          ac_rfl
        omega
      have hlt2 : Nat.log2 (4 * u) < Nat.log2 u + 3 := (Nat.log2_lt (by omega)).mpr hlt
      omega
    exact Nat.le_trans hm h4u
  have hds : ds3Cost c n u ≤ c * (3 * u) * (Nat.log2 u + 3) := by
    have h1 := ds3Cost_le_nearLinearCost1 c n u
    unfold nearLinearCost at h1
    rw [Nat.pow_one] at h1
    have h2 : c * (1 + n + u) ≤ c * (3 * u) := Nat.mul_le_mul_left c (by omega)
    have h3 : Nat.log2 (2 + n + u) + 1 ≤ Nat.log2 u + 3 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul h2 h3)
  have hu2_pos : 0 < u * u := Nat.mul_pos hu_pos hu_pos
  have hprod_sq : (c * (3 * u) * (Nat.log2 u + 3)) * (c * (3 * u) * (Nat.log2 u + 3)) <
      u * (u * u) := by
    have hL : (c * (3 * u) * (Nat.log2 u + 3)) * (c * (3 * u) * (Nat.log2 u + 3)) =
        ((3 * c * (Nat.log2 u + 3)) * (3 * c * (Nat.log2 u + 3))) * (u * u) := by ac_rfl
    rw [hL]
    exact Nat.mul_lt_mul_of_pos_right hsq_lin hu2_pos
  have hB2 : u * (u * u) ≤ (cq * B) * (cq * B) := by
    have hu3 : u ^ 3 = u * (u * u) := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
    have hB_sq : B ^ 2 = B * B := Nat.pow_two B
    have hcq_le : B * B ≤ (cq * B) * (cq * B) := by
      have h1 : B ≤ cq * B := Nat.le_mul_of_pos_left B hcq
      exact Nat.mul_le_mul h1 h1
    omega
  have hlt_prod : c * (3 * u) * (Nat.log2 u + 3) < cq * B :=
    nat_lt_of_sq_lt (Nat.lt_of_lt_of_le hprod_sq hB2)
  exact Nat.lt_of_le_of_lt hds hlt_prod

end Wave2Breakthrough
