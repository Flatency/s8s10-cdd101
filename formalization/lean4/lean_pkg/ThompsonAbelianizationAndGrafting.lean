import LambdascopeFPlusSoundness
import BranchSkeletonF2Bound

/-!
# Thompson-$F$ Abelianization & Exact `PatTrie` Grafting Ceilings
# (`ThompsonAbelianizationAndGrafting.lean` — Module 14: Sprint 17C Theorems G1, G2 & G3)

Self-contained, `Init`-only, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of
Sprint 17C's algebraic and combinatorial foundations for Conjecture D3-B in Pure-$F^+$,
building directly on Module 9 (`S8S10.LambdascopeFPlus`) and Module 11
(`S8S10.BranchSkeletonF2Bound`):

1. **Part 1 — Cannon–Floyd–Parry Thompson-$F$ Abelianization $\Phi : \mathrm{LSRope} \to \mathbb{Z} \times \mathbb{Z}$:**
   - Defines `phiAlpha0 : LSRope → Int` ($\log_2$ slope at $0^+$) and
     `phiTailShift : LSRope → Int` (asymptotic tail shift), packaged as `phi : LSRope → Int × Int`.
   - Proves exact group homomorphism laws (`phi_id`, `phi_cat`, `phi_rev`, `phi_lift`,
     `phi_lift_pos`) and commutator vanishing (`phi_commutator_zero`:
     `phi (commutator a b) = (0, 0)` for ALL `a b : LSRope`).
   - Proves **Exact Semantic Faithfulness at Both Endpoints**:
     * `phiTailShift_semantic`: for every `r : LSRope`, there exists `S : Nat` such that for
       all `s ≥ S`, `(evalLSRope r ⟨s, [], rfl⟩).slot = ((s : Int) + phiTailShift r).toNat`.
     * `phiAlpha0_semantic` & `phiAlpha0_leadZeros`: for every `r : LSRope`, for sufficiently
       many leading `false` bits `0^n` near $0^+$, `evalLSRope r` shifts the leading-zero count
       by EXACTLY `-phiAlpha0 r`.
   - Derives **Semantic Invariance** (`phi_semantic_invariant`: semantically identical ropes
     have identical `phi`, so $\Phi$ descends to Thompson's group $F$ itself) AND proves
     **`F01_cpt` Membership Implies `phi = (0, 0)`** (`f01_cpt_implies_phi_zero`)!

2. **Part 2 — Sprint 17C Theorems G1a–G1c (Exact `PatTrie` Grafting & Zero-Slack Sub-Additivity):**
   - Defines `PatTrie.graft (t : PatTrie) (f : List Bool → PatTrie) : PatTrie` replacing each
     leaf `w` of `t` with `(f w).prepend e`.
   - Proves **G1a** (`graft_leaves`, `graft_leafCount`, `graft_skeleton_prepend`).
   - Proves **Zero-Slack Horton–Strahler Sub-Additivity (`theorem_G1c_branchRank_subadd`)**:
     `(t.graft f).branchRank ≤ t.branchRank + maxLeafRank t f` (strictly zero slack — NOT `+ 1`!).
   - Proves **Exact `F2_bound` Grafting Sub-Additivity (`theorem_G1c_f2Bound_subadd`,
     `theorem_G1c_f2Bound_single_leaf`, `theorem_G1c_f2Bound_no_ext_split`)**:
     exact invariance when unilateral, and `f2Bound (t.graft f) ≤ f2Bound t + maxLeafExtAlt t f`
     in the bilateral case (using the exact identity `combineAlt (a0 + M) (a1 + M) = combineAlt a0 a1 + M`).

3. **Part 3 — Sprint 17C Theorem G2b (Cold Bilateral Grafting Depth $\Gamma$ Ceiling):**
   - Defines inductive cold bilateral grafting depth `BilateralDepth : PatTrie → Nat → Prop`
     (including single-site unary combs `unaryComb k` at depth `0`).
   - Proves **Theorem G2b (`theorem_G2b_bilateral_depth_ceiling`)**:
     `BilateralDepth t Γ → t.branchRank ≤ 2 ^ Γ ∧ f2Bound t ≤ 2 ^ (Γ + 1) - 1`.
   - Proves **Constructive Exact Tightness at $\Gamma = 0$ and $\Gamma = 1$**
     (`theorem_G2b_tight_gamma0`, `theorem_G2b_tight_gamma1`: simultaneous attainment of
     `branchRank = 2` and `f2Bound = 3` at $\Gamma = 1$!).
-/

namespace S8S10.ThompsonAbelianizationAndGrafting

open S8S10.LambdascopeFPlus
open S8S10.PatriciaBitAltRank
open S8S10.BranchSkeletonF2Bound

/-! ============================================================================
    PART 1 — Cannon–Floyd–Parry Thompson-$F$ Abelianization $\Phi : F \to \mathbb{Z}^2$
    ============================================================================ -/

/-- Exact $\log_2$ slope at $0^+$ (`α_0(r)`):
    - `bshift ⟨0, k⟩` acts by `2^k` near `0^+`, contributing `k`;
    - `bshift ⟨m, k⟩` with `m ≥ 1` fixes `(0, 1]`, contributing `0`;
    - `lift child d` with `d > 0` fixes `(0, d]`, contributing `0`; when `d = 0`, `phiAlpha0 child`. -/
def phiAlpha0 : LSRope → Int
  | .id => 0
  | .bshift op => if op.m = 0 then op.k else 0
  | .cat l r => phiAlpha0 l + phiAlpha0 r
  | .rev child => -phiAlpha0 child
  | .lift child d => if d = 0 then phiAlpha0 child else 0

/-- Exact asymptotic tail shift (`sh(r)`):
    - `bshift ⟨m, k⟩` shifts sufficiently large slots by `+k` for ALL `m`;
    - `lift child d` preserves the asymptotic tail shift `phiTailShift child`. -/
def phiTailShift : LSRope → Int
  | .id => 0
  | .bshift op => op.k
  | .cat l r => phiTailShift l + phiTailShift r
  | .rev child => -phiTailShift child
  | .lift child _ => phiTailShift child

/-- Cannon–Floyd–Parry Thompson-$F$ abelianization $\Phi(r) = (\alpha_0(r), \mathrm{sh}(r)) \in \mathbb{Z}^2$. -/
def phi (r : LSRope) : Int × Int :=
  (phiAlpha0 r, phiTailShift r)

/-- Group commutator `[a, b] = a · b · a⁻¹ · b⁻¹` in `LSRope`. -/
def commutator (a b : LSRope) : LSRope :=
  .cat (.cat a b) (.cat (.rev a) (.rev b))

/-! ### 1.1 Exact Group Homomorphism Laws & Commutator Vanishing -/

@[simp] theorem phi_id : phi .id = (0, 0) := rfl

@[simp] theorem phi_cat (a b : LSRope) :
    phi (.cat a b) = ((phi a).1 + (phi b).1, (phi a).2 + (phi b).2) := rfl

@[simp] theorem phi_rev (a : LSRope) :
    phi (.rev a) = (-(phi a).1, -(phi a).2) := rfl

@[simp] theorem phi_lift (a : LSRope) (d : Nat) :
    phi (.lift a d) = (if d = 0 then (phi a).1 else 0, (phi a).2) := rfl

theorem phi_lift_pos (a : LSRope) {d : Nat} (hd : 0 < d) :
    phi (.lift a d) = (0, (phi a).2) := by
  have hne : d ≠ 0 := by omega
  simp [phi_lift, hne]

/-- **Commutator Vanishing (`phi_commutator_zero`)**:
    For ALL `a b : LSRope`, `phi (commutator a b) = (0, 0)`. -/
theorem phi_commutator_zero (a b : LSRope) :
    phi (commutator a b) = (0, 0) := by
  simp only [commutator, phi_cat, phi_rev, Prod.mk.injEq]
  omega

/-- `del0 = bshift ⟨0, -1⟩` has `phi del0 = (-1, -1) ≠ (0, 0)` (outside `[F, F]`). -/
theorem phi_del0 : phi del0 = (-1, -1) := rfl

/-! ### 1.2 Exact Semantic Faithfulness at the Right Endpoint (`phiTailShift_semantic`) -/

private def phiTailShiftDir (r : LSRope) (isRev : Bool) : Int :=
  if isRev then -phiTailShift r else phiTailShift r

private theorem iterStepFwd_tail (m k s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk)
    (hgt : m < s) :
    iterStepFwd m k ⟨s, stk, hcan⟩ = ⟨s + k, stk, hcan⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd, ih]
    rw [evalStepFwd_gt (by omega : m < s + k)]
    exact CanonPoint.ext (by simp; omega) rfl

private theorem iterStepBwd_tail (m k s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk)
    (hgt : m + k < s) :
    iterStepBwd m k ⟨s, stk, hcan⟩ = ⟨s - k, stk, hcan⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepBwd]
    rw [ih (by omega : m + k < s)]
    rw [evalStepBwd_gt1 (by omega : m + 1 < s - k)]
    exact CanonPoint.ext (by simp; omega) rfl

/-- Directed asymptotic tail-shift faithfulness for EVERY `LSRope`, direction `isRev`, and `stk`. -/
theorem phiTailShift_semantic_dir (r : LSRope) (isRev : Bool) :
    ∃ S : Nat, ∀ (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk),
      S ≤ s →
      0 ≤ (s : Int) + phiTailShiftDir r isRev ∧
      evalLSRopeDir r isRev ⟨s, stk, hcan⟩ =
        ⟨((s : Int) + phiTailShiftDir r isRev).toNat, stk, hcan⟩ := by
  induction r generalizing isRev with
  | id =>
    refine ⟨0, fun s stk hcan _ => ⟨by simp [phiTailShiftDir, phiTailShift], ?_⟩⟩
    simp [evalLSRopeDir, phiTailShiftDir, phiTailShift]
  | bshift op =>
    rcases op with ⟨m, k⟩
    refine ⟨m + 1 + k.natAbs, fun s stk hcan hs => ?_⟩
    cases isRev
    · simp only [evalLSRopeDir, evalBShift, phiTailShiftDir, phiTailShift,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hk : 0 ≤ k
      · simp only [hk, ↓reduceIte]
        have hgt : m < s := by omega
        rw [iterStepFwd_tail m k.toNat s stk hcan hgt]
        refine ⟨by omega, CanonPoint.ext (by simp; omega) rfl⟩
      · simp only [hk, ↓reduceIte]
        have hgt : m + (-k).toNat < s := by omega
        rw [iterStepBwd_tail m (-k).toNat s stk hcan hgt]
        refine ⟨by omega, CanonPoint.ext (by simp; omega) rfl⟩
    · simp only [evalLSRopeDir, evalBShift, bshiftInv, phiTailShiftDir, phiTailShift, ↓reduceIte]
      by_cases hk : 0 ≤ -k
      · simp only [hk, ↓reduceIte]
        have hgt : m < s := by omega
        rw [iterStepFwd_tail m (-k).toNat s stk hcan hgt]
        refine ⟨by omega, CanonPoint.ext (by simp; omega) rfl⟩
      · simp only [hk, ↓reduceIte]
        have hgt : m + (- -k).toNat < s := by omega
        rw [iterStepBwd_tail m (- -k).toNat s stk hcan hgt]
        refine ⟨by omega, CanonPoint.ext (by simp; omega) rfl⟩
  | cat l r ihl ihr =>
    cases isRev
    · rcases ihl false with ⟨Sl, hl⟩
      rcases ihr false with ⟨Sr, hr⟩
      refine ⟨max Sl (Sr + (phiTailShift l).natAbs), fun s stk hcan hs => ?_⟩
      have hsl : Sl ≤ s := by omega
      rcases hl s stk hcan hsl with ⟨hnn1, heq1⟩
      let s1 : Nat := ((s : Int) + phiTailShift l).toNat
      have hs1_ge : Sr ≤ s1 := by
        simp only [s1]
        omega
      rcases hr s1 stk hcan hs1_ge with ⟨hnn2, heq2⟩
      simp only [evalLSRopeDir]
      simp only [phiTailShiftDir, Bool.false_eq_true, ↓reduceIte] at hnn1 heq1
      rw [heq1]
      change 0 ≤ (s : Int) + phiTailShiftDir (.cat l r) false ∧
        evalLSRopeDir r false ⟨s1, stk, hcan⟩ = _
      rw [heq2]
      simp only [phiTailShiftDir, phiTailShift, Bool.false_eq_true, ↓reduceIte] at hnn2 ⊢
      refine ⟨by simp only [s1] at hnn2; omega, CanonPoint.ext ?_ rfl⟩
      simp only [s1] at hnn2 ⊢
      omega
    · rcases ihr true with ⟨Sr, hr⟩
      rcases ihl true with ⟨Sl, hl⟩
      refine ⟨max Sr (Sl + (phiTailShift r).natAbs), fun s stk hcan hs => ?_⟩
      have hsr : Sr ≤ s := by omega
      rcases hr s stk hcan hsr with ⟨hnn1, heq1⟩
      let s1 : Nat := ((s : Int) + -phiTailShift r).toNat
      have hs1_ge : Sl ≤ s1 := by
        simp only [s1]
        omega
      rcases hl s1 stk hcan hs1_ge with ⟨hnn2, heq2⟩
      simp only [evalLSRopeDir]
      simp only [phiTailShiftDir, ↓reduceIte] at hnn1 heq1
      rw [heq1]
      change 0 ≤ (s : Int) + phiTailShiftDir (.cat l r) true ∧
        evalLSRopeDir l true ⟨s1, stk, hcan⟩ = _
      rw [heq2]
      simp only [phiTailShiftDir, phiTailShift, ↓reduceIte] at hnn2 ⊢
      refine ⟨by simp only [s1] at hnn2; omega, CanonPoint.ext ?_ rfl⟩
      simp only [s1] at hnn2 ⊢
      omega
  | rev child ih =>
    rcases ih (!isRev) with ⟨Sc, hc⟩
    refine ⟨Sc, fun s stk hcan hs => ?_⟩
    have hphi : phiTailShiftDir (.rev child) isRev = phiTailShiftDir child (!isRev) := by
      cases isRev <;> simp [phiTailShiftDir, phiTailShift]
    rw [hphi]
    simpa [evalLSRopeDir] using hc s stk hcan hs
  | lift child d ih =>
    rcases ih isRev with ⟨Sc, hc⟩
    refine ⟨Sc + d, fun s stk hcan hs => ?_⟩
    have hnot : ¬ s < d := by omega
    have hsd : Sc ≤ s - d := by omega
    rcases hc (s - d) stk hcan hsd with ⟨hnn, heq⟩
    have hphi : phiTailShiftDir (.lift child d) isRev = phiTailShiftDir child isRev := by
      cases isRev <;> simp [phiTailShiftDir, phiTailShift]
    rw [hphi]
    simp only [evalLSRopeDir, hnot, ↓reduceIte]
    rw [heq]
    refine ⟨by omega, CanonPoint.ext ?_ rfl⟩
    simp only []
    omega

/-- **Theorem 1A (`phiTailShift_semantic`)**:
    For every `r : LSRope`, there exists `S : Nat` such that for all `s ≥ S`,
    `(evalLSRope r ⟨s, [], rfl⟩).slot = ((s : Int) + phiTailShift r).toNat`! -/
theorem phiTailShift_semantic (r : LSRope) :
    ∃ S : Nat, ∀ s : Nat, S ≤ s →
      0 ≤ (s : Int) + phiTailShift r ∧
      (evalLSRope r ⟨s, [], rfl⟩).slot = ((s : Int) + phiTailShift r).toNat := by
  rcases phiTailShift_semantic_dir r false with ⟨S, hS⟩
  refine ⟨S, fun s hs => ?_⟩
  rcases hS s [] rfl hs with ⟨hnn, heq⟩
  simp only [phiTailShiftDir, Bool.false_eq_true, ↓reduceIte] at hnn heq
  exact ⟨hnn, by simp [evalLSRope, heq]⟩

/-! ### 1.3 Exact Semantic Faithfulness at the Left Endpoint $0^+$ (`phiAlpha0_semantic`) -/

theorem stripOnes_replicate_false_append (n : Nat) (tail : List Bool)
    (ht : stripOnes tail = tail) :
    stripOnes (List.replicate n false ++ tail) = List.replicate n false ++ tail := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    simp [List.replicate_succ, ih]

/-- Canonical dyadic point `(0, 0^n ++ tail)` lying in `(0, 2^{-n}]` near `0^+`. -/
def zeroRayPoint (n : Nat) (tail : List Bool) (ht : stripOnes tail = tail) : CanonPoint :=
  ⟨0, List.replicate n false ++ tail, stripOnes_replicate_false_append n tail ht⟩

theorem leadZeros_replicate_false (n : Nat) :
    leadZeros (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leadZeros, ih]; omega

private def phiAlpha0Dir (r : LSRope) (isRev : Bool) : Int :=
  if isRev then -phiAlpha0 r else phiAlpha0 r

private theorem iterStepFwd_zero_ray (k n : Nat) (tail : List Bool) (ht : stripOnes tail = tail)
    (hle : k ≤ n) :
    iterStepFwd 0 k (zeroRayPoint n tail ht) = zeroRayPoint (n - k) tail ht := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd]
    rw [ih (by omega : k ≤ n)]
    have hpos : n - k = (n - (k + 1)) + 1 := by omega
    have hpt : zeroRayPoint (n - k) tail ht =
        ⟨0, false :: (List.replicate (n - (k + 1)) false ++ tail),
          stripOnes_replicate_false_append ((n - (k + 1)) + 1) tail ht⟩ :=
      CanonPoint.ext rfl (by simp [zeroRayPoint, hpos, List.replicate_succ])
    rw [hpt, evalStepFwd_eq_false]
    rfl

private theorem iterStepBwd_zero_ray (k n : Nat) (tail : List Bool) (ht : stripOnes tail = tail) :
    iterStepBwd 0 k (zeroRayPoint n tail ht) = zeroRayPoint (n + k) tail ht := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepBwd]
    rw [ih]
    unfold zeroRayPoint
    rw [evalStepBwd_eq]
    exact CanonPoint.ext rfl (by
      simp only []
      have hadd : n + (k + 1) = (n + k) + 1 := by omega
      rw [hadd, List.replicate_succ, List.cons_append])

private theorem iterStepFwd_pos_zero_ray {m : Nat} (hm : 0 < m) (k n : Nat)
    (tail : List Bool) (ht : stripOnes tail = tail) :
    iterStepFwd m k (zeroRayPoint n tail ht) = zeroRayPoint n tail ht := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd]
    rw [ih]
    unfold zeroRayPoint
    exact evalStepFwd_lt hm _ _

private theorem iterStepBwd_pos_zero_ray {m : Nat} (hm : 0 < m) (k n : Nat)
    (tail : List Bool) (ht : stripOnes tail = tail) :
    iterStepBwd m k (zeroRayPoint n tail ht) = zeroRayPoint n tail ht := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepBwd]
    rw [ih]
    unfold zeroRayPoint
    exact evalStepBwd_lt hm _ _

/-- Directed $0^+$-endpoint faithfulness for EVERY `LSRope`, direction `isRev`, and canonical `tail`. -/
theorem phiAlpha0_semantic_dir (r : LSRope) (isRev : Bool) :
    ∃ N : Nat, ∀ (n : Nat) (tail : List Bool) (ht : stripOnes tail = tail),
      N ≤ n →
      0 ≤ (n : Int) - phiAlpha0Dir r isRev ∧
      evalLSRopeDir r isRev (zeroRayPoint n tail ht) =
        zeroRayPoint ((n : Int) - phiAlpha0Dir r isRev).toNat tail ht := by
  induction r generalizing isRev with
  | id =>
    refine ⟨0, fun n tail ht _ => ⟨by simp [phiAlpha0Dir, phiAlpha0], ?_⟩⟩
    simp [evalLSRopeDir, phiAlpha0Dir, phiAlpha0]
  | bshift op =>
    rcases op with ⟨m, k⟩
    by_cases hm : m = 0
    · subst hm
      refine ⟨k.natAbs, fun n tail ht hn => ?_⟩
      cases isRev
      · simp only [evalLSRopeDir, evalBShift, phiAlpha0Dir, phiAlpha0,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hk : 0 ≤ k
        · simp only [hk, ↓reduceIte]
          have hle : k.toNat ≤ n := by omega
          rw [iterStepFwd_zero_ray k.toNat n tail ht hle]
          have hsub : n - k.toNat = ((n : Int) - k).toNat := by omega
          exact ⟨by omega, by rw [hsub]⟩
        · simp only [hk, ↓reduceIte]
          rw [iterStepBwd_zero_ray (-k).toNat n tail ht]
          have hadd : n + (-k).toNat = ((n : Int) - k).toNat := by omega
          exact ⟨by omega, by rw [hadd]⟩
      · simp only [evalLSRopeDir, evalBShift, bshiftInv, phiAlpha0Dir, phiAlpha0, ↓reduceIte]
        by_cases hk : 0 ≤ -k
        · simp only [hk, ↓reduceIte]
          have hle : (-k).toNat ≤ n := by omega
          rw [iterStepFwd_zero_ray (-k).toNat n tail ht hle]
          have hsub : n - (-k).toNat = ((n : Int) - -k).toNat := by omega
          exact ⟨by omega, by rw [hsub]⟩
        · simp only [hk, ↓reduceIte]
          rw [iterStepBwd_zero_ray (- -k).toNat n tail ht]
          have hadd : n + (- -k).toNat = ((n : Int) - -k).toNat := by omega
          exact ⟨by omega, by rw [hadd]⟩
    · have hpos : 0 < m := by omega
      refine ⟨0, fun n tail ht _ => ?_⟩
      have hphi0 : phiAlpha0Dir (.bshift ⟨m, k⟩) isRev = 0 := by
        cases isRev <;> simp [phiAlpha0Dir, phiAlpha0, hm]
      rw [hphi0]
      refine ⟨by omega, ?_⟩
      simp only [Int.sub_zero, Int.toNat_natCast]
      cases isRev
      · simp only [evalLSRopeDir, evalBShift]
        split
        · exact iterStepFwd_pos_zero_ray hpos _ n tail ht
        · exact iterStepBwd_pos_zero_ray hpos _ n tail ht
      · simp only [evalLSRopeDir, evalBShift, bshiftInv]
        split
        · exact iterStepFwd_pos_zero_ray hpos _ n tail ht
        · exact iterStepBwd_pos_zero_ray hpos _ n tail ht
  | cat l r ihl ihr =>
    cases isRev
    · rcases ihl false with ⟨Nl, hl⟩
      rcases ihr false with ⟨Nr, hr⟩
      refine ⟨max Nl (Nr + (phiAlpha0 l).natAbs), fun n tail ht hn => ?_⟩
      have hnl : Nl ≤ n := by omega
      rcases hl n tail ht hnl with ⟨hnn1, heq1⟩
      let n1 : Nat := ((n : Int) - phiAlpha0 l).toNat
      have hn1_ge : Nr ≤ n1 := by
        simp only [n1]
        omega
      rcases hr n1 tail ht hn1_ge with ⟨hnn2, heq2⟩
      simp only [evalLSRopeDir]
      simp only [phiAlpha0Dir, Bool.false_eq_true, ↓reduceIte] at hnn1 heq1
      rw [heq1]
      change 0 ≤ (n : Int) - phiAlpha0Dir (.cat l r) false ∧
        evalLSRopeDir r false (zeroRayPoint n1 tail ht) = _
      rw [heq2]
      simp only [phiAlpha0Dir, phiAlpha0, Bool.false_eq_true, ↓reduceIte] at hnn2 ⊢
      have hcomb : ((n1 : Int) - phiAlpha0 r).toNat =
          ((n : Int) - (phiAlpha0 l + phiAlpha0 r)).toNat := by
        simp only [n1] at hnn2 ⊢; omega
      exact ⟨by simp only [n1] at hnn2; omega, by rw [hcomb]⟩
    · rcases ihr true with ⟨Nr, hr⟩
      rcases ihl true with ⟨Nl, hl⟩
      refine ⟨max Nr (Nl + (phiAlpha0 r).natAbs), fun n tail ht hn => ?_⟩
      have hnr : Nr ≤ n := by omega
      rcases hr n tail ht hnr with ⟨hnn1, heq1⟩
      let n1 : Nat := ((n : Int) - -phiAlpha0 r).toNat
      have hn1_ge : Nl ≤ n1 := by
        simp only [n1]
        omega
      rcases hl n1 tail ht hn1_ge with ⟨hnn2, heq2⟩
      simp only [evalLSRopeDir]
      simp only [phiAlpha0Dir, ↓reduceIte] at hnn1 heq1
      rw [heq1]
      change 0 ≤ (n : Int) - phiAlpha0Dir (.cat l r) true ∧
        evalLSRopeDir l true (zeroRayPoint n1 tail ht) = _
      rw [heq2]
      simp only [phiAlpha0Dir, phiAlpha0, ↓reduceIte] at hnn2 ⊢
      have hcomb : ((n1 : Int) - -phiAlpha0 l).toNat =
          ((n : Int) - -(phiAlpha0 l + phiAlpha0 r)).toNat := by
        simp only [n1] at hnn2 ⊢; omega
      exact ⟨by simp only [n1] at hnn2; omega, by rw [hcomb]⟩
  | rev child ih =>
    rcases ih (!isRev) with ⟨Nc, hc⟩
    refine ⟨Nc, fun n tail ht hn => ?_⟩
    have hphi : phiAlpha0Dir (.rev child) isRev = phiAlpha0Dir child (!isRev) := by
      cases isRev <;> simp [phiAlpha0Dir, phiAlpha0]
    rw [hphi]
    simpa [evalLSRopeDir] using hc n tail ht hn
  | lift child d ih =>
    by_cases hd : d = 0
    · subst hd
      rcases ih isRev with ⟨Nc, hc⟩
      refine ⟨Nc, fun n tail ht hn => ?_⟩
      have hphi : phiAlpha0Dir (.lift child 0) isRev = phiAlpha0Dir child isRev := by
        cases isRev <;> simp [phiAlpha0Dir, phiAlpha0]
      rw [hphi]
      rcases hc n tail ht hn with ⟨hnn, heq⟩
      refine ⟨hnn, ?_⟩
      simp only [evalLSRopeDir, zeroRayPoint, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        Nat.add_zero]
      exact heq
    · have hpos : 0 < d := by omega
      refine ⟨0, fun n tail ht _ => ?_⟩
      have hphi0 : phiAlpha0Dir (.lift child d) isRev = 0 := by
        cases isRev <;> simp [phiAlpha0Dir, phiAlpha0, hd]
      rw [hphi0]
      refine ⟨by omega, ?_⟩
      simp [evalLSRopeDir, zeroRayPoint, hpos]

/-- **Theorem 1B (`phiAlpha0_semantic`)**:
    For every `r : LSRope`, there exists `N : Nat` such that for all `n ≥ N`,
    `evalLSRope r` maps the $0^+$-ray point `⟨0, 0^n⟩` to `⟨0, 0^{n - phiAlpha0 r}⟩`! -/
theorem phiAlpha0_semantic (r : LSRope) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      0 ≤ (n : Int) - phiAlpha0 r ∧
      evalLSRope r (zeroRayPoint n [] rfl) =
        zeroRayPoint ((n : Int) - phiAlpha0 r).toNat [] rfl := by
  rcases phiAlpha0_semantic_dir r false with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n [] rfl hn with ⟨hnn, heq⟩
  simp only [phiAlpha0Dir, Bool.false_eq_true, ↓reduceIte] at hnn heq
  exact ⟨hnn, heq⟩

/-- Corollary: `evalLSRope r` shifts `leadZeros` of `0^n` by EXACTLY `-phiAlpha0 r`. -/
theorem phiAlpha0_leadZeros (r : LSRope) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      0 ≤ (n : Int) - phiAlpha0 r ∧
      leadZeros (evalLSRope r (zeroRayPoint n [] rfl)).stk =
        ((n : Int) - phiAlpha0 r).toNat := by
  rcases phiAlpha0_semantic r with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hnn, heq⟩
  refine ⟨hnn, ?_⟩
  rw [heq]
  simp [zeroRayPoint, leadZeros_replicate_false]

/-! ### 1.4 Semantic Well-Definedness & `F01_cpt` Kernel Theorem -/

/-- **Theorem 1C (`phi_semantic_invariant`)**:
    If two `LSRope`s define the same bijection on `CanonPoint`, they have IDENTICAL
    abelianization `phi r1 = phi r2` (so $\Phi$ descends to a well-defined homomorphism
    on Thompson's group $F$)! -/
theorem phi_semantic_invariant {r1 r2 : LSRope}
    (heq : ∀ x : CanonPoint, evalLSRope r1 x = evalLSRope r2 x) :
    phi r1 = phi r2 := by
  rcases phiAlpha0_leadZeros r1 with ⟨N1, hN1⟩
  rcases phiAlpha0_leadZeros r2 with ⟨N2, hN2⟩
  rcases phiTailShift_semantic r1 with ⟨S1, hS1⟩
  rcases phiTailShift_semantic r2 with ⟨S2, hS2⟩
  let n := max N1 N2
  have ha1 := hN1 n (Nat.le_max_left N1 N2)
  have ha2 := hN2 n (Nat.le_max_right N1 N2)
  have halz : leadZeros (evalLSRope r1 (zeroRayPoint n [] rfl)).stk =
      leadZeros (evalLSRope r2 (zeroRayPoint n [] rfl)).stk := by
    rw [heq]
  rw [ha1.2, ha2.2] at halz
  have halpha : phiAlpha0 r1 = phiAlpha0 r2 := by omega
  let s := max S1 S2
  have hs1 := hS1 s (Nat.le_max_left S1 S2)
  have hs2 := hS2 s (Nat.le_max_right S1 S2)
  have hslot : (evalLSRope r1 ⟨s, [], rfl⟩).slot = (evalLSRope r2 ⟨s, [], rfl⟩).slot := by
    rw [heq]
  rw [hs1.2, hs2.2] at hslot
  have hsh : phiTailShift r1 = phiTailShift r2 := by omega
  exact Prod.ext halpha hsh

/-- Predicate: `r` fixes all integer points with `slot ≥ 1` (`ts ≤ 1`). -/
def FixesTailFrom1 (r : LSRope) : Prop :=
  ∀ s : Nat, 1 ≤ s → evalLSRope r ⟨s, [], rfl⟩ = ⟨s, [], rfl⟩

/-- Predicate: `r` fixes a dyadic neighborhood of `0^+`. -/
def FixesZeroNbhd (r : LSRope) : Prop :=
  ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
    evalLSRope r (zeroRayPoint n [] rfl) = zeroRayPoint n [] rfl

/-- Unit-interval compactly supported subgroup $F_{(0,1)}^{\mathrm{cpt}}$ membership:
    fixes all points with `slot ≥ 1` AND fixes a neighborhood of `0^+`. -/
def InF01Cpt (r : LSRope) : Prop :=
  FixesTailFrom1 r ∧ FixesZeroNbhd r

/-- **Theorem 1D (`f01_cpt_implies_phi_zero`)**:
    Every `r ∈ F_{(0,1)}^{cpt}` lies in $\ker(\Phi) = [F, F]$, i.e. `phi r = (0, 0)`! -/
theorem f01_cpt_implies_phi_zero {r : LSRope} (h : InF01Cpt r) :
    phi r = (0, 0) := by
  rcases h with ⟨htail, ⟨N0, hzero⟩⟩
  rcases phiTailShift_semantic r with ⟨S, hS⟩
  rcases phiAlpha0_leadZeros r with ⟨N, hN⟩
  let s := max S 1
  have hs1 := hS s (Nat.le_max_left S 1)
  have hfix_s := htail s (Nat.le_max_right S 1)
  have hslot : s = ((s : Int) + phiTailShift r).toNat := by
    have := congrArg CanonPoint.slot hfix_s
    simpa [hs1.2] using this.symm
  have hsh0 : phiTailShift r = 0 := by omega
  let n := max N N0
  have hn1 := hN n (Nat.le_max_left N N0)
  have hfix_n := hzero n (Nat.le_max_right N N0)
  have hlz : n = ((n : Int) - phiAlpha0 r).toNat := by
    have := congrArg (fun p : CanonPoint => leadZeros p.stk) hfix_n
    simp only [] at this
    rw [hn1.2] at this
    simp only [zeroRayPoint, List.append_nil, leadZeros_replicate_false] at this
    exact this.symm
  have ha0 : phiAlpha0 r = 0 := by omega
  exact Prod.ext ha0 hsh0

/-! ============================================================================
    PART 2 — Sprint 17C Theorems G1a–G1c: Exact `PatTrie` Grafting & Sub-Additivity
    ============================================================================ -/

/-- Graft `f : List Bool → PatTrie` onto every leaf of `t`, accumulating the root-to-leaf
    bitstring prefix `pfx`. Each leaf `e` is replaced by `(f (pfx ++ e)).prepend e`. -/
def graftAt (pfx : List Bool) : PatTrie → (List Bool → PatTrie) → PatTrie
  | .leaf e, f => (f (pfx ++ e)).prepend e
  | .branch e l r, f =>
    .branch e (graftAt (pfx ++ e ++ [false]) l f) (graftAt (pfx ++ e ++ [true]) r f)

/-- Top-level `PatTrie` leaf-grafting `t[ℓ ← f ℓ]`. -/
def graft (t : PatTrie) (f : List Bool → PatTrie) : PatTrie :=
  graftAt [] t f

/-! ### 2.1 Theorem G1a: Exact Leaf, Leaf-Count & Skeleton Identities under Grafting -/

theorem graftAt_leaves (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie) :
    (graftAt pfx t f).leaves =
      t.leaves.flatMap (fun w => (f (pfx ++ w)).leaves.map (w ++ ·)) := by
  induction t generalizing pfx with
  | leaf e =>
    simp [graftAt, PatTrie.leaves, PatTrie.prepend_leaves]
  | branch e l r ihl ihr =>
    simp only [graftAt, PatTrie.leaves, List.flatMap_append, List.flatMap_map]
    rw [ihl, ihr]
    congr 1
    · simp only [List.map_flatMap, List.map_map, Function.comp_def, List.append_assoc,
        List.cons_append, List.nil_append]
    · simp only [List.map_flatMap, List.map_map, Function.comp_def, List.append_assoc,
        List.cons_append, List.nil_append]

/-- **Theorem G1a (Leaves)**: `(graft t f).leaves` is the exact leaf-concatenation grafting. -/
theorem theorem_G1a_graft_leaves (t : PatTrie) (f : List Bool → PatTrie) :
    (graft t f).leaves = t.leaves.flatMap (fun w => (f w).leaves.map (w ++ ·)) := by
  simpa [graft] using graftAt_leaves [] t f

private theorem length_flatMap_map_leaves (ws : List (List Bool)) (f : List Bool → PatTrie) :
    (ws.flatMap (fun w => (f w).leaves.map (w ++ ·))).length =
      (ws.map (fun w => (f w).leafCount)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [List.flatMap_cons, List.length_append, List.length_map, PatTrie.leaves_length, ih]

/-- **Theorem G1a (Leaf Count)**: `|graft t f| = ∑_{w ∈ leaves(t)} |f w|`. -/
theorem theorem_G1a_graft_leafCount (t : PatTrie) (f : List Bool → PatTrie) :
    (graft t f).leafCount = (t.leaves.map (fun w => (f w).leafCount)).sum := by
  rw [← PatTrie.leaves_length, theorem_G1a_graft_leaves, length_flatMap_map_leaves]

@[simp] theorem skeleton_prepend (p : List Bool) (u : PatTrie) :
    skeleton (u.prepend p) = skeleton u := by
  cases u <;> rfl

@[simp] theorem f2Bound_prepend (p : List Bool) (u : PatTrie) :
    f2Bound (u.prepend p) = f2Bound u := by
  cases u <;> rfl

theorem graftAt_skeleton (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie) :
    skeleton (graftAt pfx t f) =
      match t with
      | .leaf e => skeleton (f (pfx ++ e))
      | .branch e l r =>
        .branch [] (skeleton (graftAt (pfx ++ e ++ [false]) l f))
                   (skeleton (graftAt (pfx ++ e ++ [true]) r f)) := by
  cases t <;> simp [graftAt, skeleton]

/-! ### 2.2 Zero-Slack Horton–Strahler Sub-Additivity (`theorem_G1c_branchRank_subadd`) -/

/-- Maximum `branchRank` among grafted leaf tries `(f (pfx ++ w))`. -/
def maxLeafRankAt (pfx : List Bool) : PatTrie → (List Bool → PatTrie) → Nat
  | .leaf e, f => (f (pfx ++ e)).branchRank
  | .branch e l r, f =>
    max (maxLeafRankAt (pfx ++ e ++ [false]) l f)
        (maxLeafRankAt (pfx ++ e ++ [true]) r f)

/-- Maximum `branchRank` over all leaf-grafted tries `f w` (`w ∈ t.leaves`). -/
def maxLeafRank (t : PatTrie) (f : List Bool → PatTrie) : Nat :=
  maxLeafRankAt [] t f

theorem maxLeafRankAt_le_iff (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie) (r : Nat) :
    maxLeafRankAt pfx t f ≤ r ↔ ∀ w ∈ t.leaves, (f (pfx ++ w)).branchRank ≤ r := by
  induction t generalizing pfx with
  | leaf e => simp [maxLeafRankAt, PatTrie.leaves]
  | branch e l r' ihl ihr =>
    simp only [maxLeafRankAt, PatTrie.leaves, List.mem_append, List.mem_map, Nat.max_le, ihl, ihr]
    constructor
    · rintro ⟨hl, hr⟩ w (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · have h := hl u hu
        simpa [List.append_assoc] using h
      · have h := hr u hu
        simpa [List.append_assoc] using h
    · intro h
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have hw := h (e ++ false :: u) (Or.inl ⟨u, hu, rfl⟩)
        simpa [List.append_assoc] using hw
      · have hw := h (e ++ true :: u) (Or.inr ⟨u, hu, rfl⟩)
        simpa [List.append_assoc] using hw

theorem maxLeafRank_le_iff (t : PatTrie) (f : List Bool → PatTrie) (r : Nat) :
    maxLeafRank t f ≤ r ↔ ∀ w ∈ t.leaves, (f w).branchRank ≤ r := by
  simpa [maxLeafRank] using maxLeafRankAt_le_iff [] t f r

/-- Core zero-slack inductive engine for Horton–Strahler sub-additivity. -/
theorem graftAt_branchRank_le (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie)
    (rB : Nat) (hB : maxLeafRankAt pfx t f ≤ rB) :
    (graftAt pfx t f).branchRank ≤ t.branchRank + rB := by
  induction t generalizing pfx with
  | leaf e =>
    simp only [graftAt, PatTrie.prepend_branchRank, PatTrie.branchRank, Nat.zero_add]
    exact hB
  | branch e l r ihl ihr =>
    simp only [maxLeafRankAt, Nat.max_le] at hB
    have hl := ihl (pfx ++ e ++ [false]) hB.1
    have hr := ihr (pfx ++ e ++ [true]) hB.2
    simp only [graftAt, PatTrie.branchRank]
    split <;> split <;> omega

/-- **Theorem G1b / G1c — Zero-Slack Horton–Strahler Sub-Additivity (`theorem_G1c_branchRank_subadd`)**:
    `branchRank (graft t f) ≤ branchRank t + maxLeafRank t f` (STRICTLY zero slack — NOT `+ 1`!). -/
theorem theorem_G1c_branchRank_subadd (t : PatTrie) (f : List Bool → PatTrie) :
    (graft t f).branchRank ≤ t.branchRank + maxLeafRank t f :=
  graftAt_branchRank_le [] t f (maxLeafRank t f) (Nat.le_refl _)

/-! ### 2.3 Exact `F2_bound` Grafting Sub-Additivity (`theorem_G1c_f2Bound_subadd`) -/

/-- Maximum skeleton-leaf bit-alternation `max_skel_alt(u)` inside a trie `u`:
    `0` for a leaf, `max A0_skel A1_skel` for a branching trie. -/
def skelMaxAlt : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r => max ((skeleton l).maxAltFrom false) ((skeleton r).maxAltFrom true)

theorem skelMaxAlt_le_f2Bound (u : PatTrie) : skelMaxAlt u ≤ f2Bound u := by
  cases u with
  | leaf _ => exact Nat.le_refl 0
  | branch _ l r =>
    simp only [skelMaxAlt, f2Bound, combineAlt_eq_ite]
    omega

/-- Extension alternation contribution of a grafted leaf trie `u`:
    `0` if `u` is a leaf (no extension split), `skelMaxAlt u + 1` if `u` branches (`|u| ≥ 2`). -/
def leafExtAlt : PatTrie → Nat
  | .leaf _ => 0
  | .branch e l r => skelMaxAlt (.branch e l r) + 1

theorem leafExtAlt_eq_zero_of_leafCount_one {u : PatTrie} (h : u.leafCount = 1) :
    leafExtAlt u = 0 := by
  cases u with
  | leaf _ => rfl
  | branch _ l r =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [PatTrie.leafCount] at h
    omega

theorem leafExtAlt_le_f2Bound_succ (u : PatTrie) :
    leafExtAlt u ≤ f2Bound u + 1 := by
  cases u with
  | leaf _ => simp [leafExtAlt, f2Bound]
  | branch e l r =>
    have h := skelMaxAlt_le_f2Bound (.branch e l r)
    simp only [leafExtAlt]
    omega

theorem skeleton_maxAltFrom_le_leafExtAlt (u : PatTrie) (prev : Bool) :
    (skeleton u).maxAltFrom prev ≤ leafExtAlt u := by
  cases u with
  | leaf _ => simp [skeleton, PatTrie.maxAltFrom, bitAltFrom, leafExtAlt]
  | branch e l r =>
    simp only [skeleton, PatTrie.maxAltFrom, bitAltFrom, lastBit, Nat.zero_add,
      leafExtAlt, skelMaxAlt]
    cases prev <;> simp <;> omega

/-- Maximum `leafExtAlt (f (pfx ++ w))` over all leaves `w` of `t`. -/
def maxLeafExtAltAt (pfx : List Bool) : PatTrie → (List Bool → PatTrie) → Nat
  | .leaf e, f => leafExtAlt (f (pfx ++ e))
  | .branch e l r, f =>
    max (maxLeafExtAltAt (pfx ++ e ++ [false]) l f)
        (maxLeafExtAltAt (pfx ++ e ++ [true]) r f)

/-- Maximum extension-alternation contribution `max_{w ∈ leaves(t)} leafExtAlt (f w)`. -/
def maxLeafExtAlt (t : PatTrie) (f : List Bool → PatTrie) : Nat :=
  maxLeafExtAltAt [] t f

theorem maxLeafExtAltAt_le_iff (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie) (M : Nat) :
    maxLeafExtAltAt pfx t f ≤ M ↔ ∀ w ∈ t.leaves, leafExtAlt (f (pfx ++ w)) ≤ M := by
  induction t generalizing pfx with
  | leaf e => simp [maxLeafExtAltAt, PatTrie.leaves]
  | branch e l r' ihl ihr =>
    simp only [maxLeafExtAltAt, PatTrie.leaves, List.mem_append, List.mem_map, Nat.max_le, ihl, ihr]
    constructor
    · rintro ⟨hl, hr⟩ w (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simpa [List.append_assoc] using hl u hu
      · simpa [List.append_assoc] using hr u hu
    · intro h
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · simpa [List.append_assoc] using h (e ++ false :: u) (Or.inl ⟨u, hu, rfl⟩)
      · simpa [List.append_assoc] using h (e ++ true :: u) (Or.inr ⟨u, hu, rfl⟩)

theorem maxLeafExtAlt_le_iff (t : PatTrie) (f : List Bool → PatTrie) (M : Nat) :
    maxLeafExtAlt t f ≤ M ↔ ∀ w ∈ t.leaves, leafExtAlt (f w) ≤ M := by
  simpa [maxLeafExtAlt] using maxLeafExtAltAt_le_iff [] t f M

/-- Core inductive bound on `(skeleton (graftAt pfx t f)).maxAltFrom prev`. -/
theorem graftAt_skeleton_maxAltFrom_le (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie)
    (prev : Bool) (M : Nat) (hM : maxLeafExtAltAt pfx t f ≤ M) :
    (skeleton (graftAt pfx t f)).maxAltFrom prev ≤ (skeleton t).maxAltFrom prev + M := by
  induction t generalizing pfx prev with
  | leaf e =>
    simp only [graftAt, skeleton_prepend, skeleton, PatTrie.maxAltFrom, bitAltFrom,
      Nat.zero_add]
    exact Nat.le_trans (skeleton_maxAltFrom_le_leafExtAlt (f (pfx ++ e)) prev) hM
  | branch e l r ihl ihr =>
    simp only [maxLeafExtAltAt, Nat.max_le] at hM
    have hl := ihl (pfx ++ e ++ [false]) false hM.1
    have hr := ihr (pfx ++ e ++ [true]) true hM.2
    simp only [graftAt, skeleton, PatTrie.maxAltFrom, bitAltFrom, lastBit, Nat.zero_add]
    omega

/-- Exact shift identity for `combineAlt`: adding a constant `M` to both arguments adds `M`. -/
theorem combineAlt_add_const (a0 a1 M : Nat) :
    combineAlt (a0 + M) (a1 + M) = combineAlt a0 a1 + M := by
  rw [combineAlt_eq_ite, combineAlt_eq_ite]
  split <;> split <;> omega

/-- **Theorem G1c (Unilateral Right / Single-Leaf Base)**:
    when `t = .leaf e` (`|t| = 1`), `f2Bound (graft t f) = f2Bound (f e)`. -/
theorem theorem_G1c_f2Bound_single_leaf (e : List Bool) (f : List Bool → PatTrie) :
    f2Bound (graft (.leaf e) f) = f2Bound (f e) := by
  simp [graft, graftAt]

/-- **Theorem G1c (Unilateral Left / No Extension Split)**:
    when every grafted trie `f w` is a single leaf (`(f w).leafCount = 1`),
    grafting preserves `skeleton`, `branchRank`, and `f2Bound` EXACTLY! -/
theorem graftAt_skeleton_of_leaf_graft (pfx : List Bool) (t : PatTrie) (f : List Bool → PatTrie)
    (h : ∀ w ∈ t.leaves, (f (pfx ++ w)).leafCount = 1) :
    skeleton (graftAt pfx t f) = skeleton t := by
  induction t generalizing pfx with
  | leaf e =>
    have h1 := h e (by simp [PatTrie.leaves])
    simp only [graftAt, skeleton_prepend]
    cases hf : f (pfx ++ e) with
    | leaf _ => rfl
    | branch _ l r =>
      rw [hf] at h1
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp only [PatTrie.leafCount] at h1
      omega
  | branch e l r ihl ihr =>
    simp only [graftAt, skeleton]
    congr 1
    · apply ihl
      intro u hu
      have hw := h (e ++ false :: u) (by
        simp only [PatTrie.leaves, List.mem_append, List.mem_map]
        exact Or.inl ⟨u, hu, rfl⟩)
      simpa [List.append_assoc] using hw
    · apply ihr
      intro u hu
      have hw := h (e ++ true :: u) (by
        simp only [PatTrie.leaves, List.mem_append, List.mem_map]
        exact Or.inr ⟨u, hu, rfl⟩)
      simpa [List.append_assoc] using hw

theorem f2Bound_eq_skeleton (t : PatTrie) : f2Bound (skeleton t) = f2Bound t := by
  cases t with
  | leaf _ => rfl
  | branch _ l r => simp [skeleton, f2Bound]

theorem theorem_G1c_f2Bound_no_ext_split (t : PatTrie) (f : List Bool → PatTrie)
    (h : ∀ w ∈ t.leaves, (f w).leafCount = 1) :
    f2Bound (graft t f) = f2Bound t := by
  rw [← f2Bound_eq_skeleton (graft t f), ← f2Bound_eq_skeleton t]
  have hsk := graftAt_skeleton_of_leaf_graft [] t f (by simpa using h)
  rw [graft, hsk]

/-- **Theorem G1c — Exact `F2_bound` Grafting Sub-Additivity (`theorem_G1c_f2Bound_subadd`)**:
    For every branching trie `t = .branch e l r` and arbitrary grafting map `f`:
      `f2Bound (graft t f) ≤ f2Bound t + maxLeafExtAlt t f`,
    where `maxLeafExtAlt t f = max_{w ∈ leaves(t)} (if |f w| ≥ 2 then skelMaxAlt (f w) + 1 else 0)`! -/
theorem theorem_G1c_f2Bound_subadd (e : List Bool) (l r : PatTrie) (f : List Bool → PatTrie) :
    f2Bound (graft (.branch e l r) f) ≤
      f2Bound (.branch e l r) + maxLeafExtAlt (.branch e l r) f := by
  let M := maxLeafExtAlt (.branch e l r) f
  have hM : maxLeafExtAltAt [] (.branch e l r) f ≤ M := Nat.le_refl M
  simp only [maxLeafExtAltAt, List.nil_append, Nat.max_le] at hM
  have hl := graftAt_skeleton_maxAltFrom_le (e ++ [false]) l f false M hM.1
  have hr := graftAt_skeleton_maxAltFrom_le (e ++ [true]) r f true M hM.2
  simp only [graft, graftAt, List.nil_append, f2Bound]
  calc combineAlt
        ((skeleton (graftAt (e ++ [false]) l f)).maxAltFrom false)
        ((skeleton (graftAt (e ++ [true]) r f)).maxAltFrom true)
      ≤ combineAlt ((skeleton l).maxAltFrom false + M)
                   ((skeleton r).maxAltFrom true + M) := combineAlt_mono hl hr
    _ = combineAlt ((skeleton l).maxAltFrom false) ((skeleton r).maxAltFrom true) + M :=
        combineAlt_add_const _ _ M

/-! ============================================================================
    PART 3 — Sprint 17C Theorem G2b: Cold Bilateral Grafting Depth $\Gamma$ Ceiling
    ============================================================================ -/

/-- Single-site left-leaning unary comb (`<x_m>` domain partition `{1, 01, ..., 0^{k-1}1, 0^k}`). -/
def unaryComb : Nat → PatTrie
  | 0 => .leaf []
  | k + 1 => .branch [] (unaryComb k) (.leaf [])

theorem unaryComb_branchRank_le_one (k : Nat) : (unaryComb k).branchRank ≤ 1 := by
  induction k with
  | zero => simp [unaryComb, PatTrie.branchRank]
  | succ k ih =>
    simp only [unaryComb, PatTrie.branchRank]
    split <;> omega

theorem unaryComb_skeleton_maxAltFrom_false (k : Nat) :
    (skeleton (unaryComb k)).maxAltFrom false ≤ 1 := by
  induction k with
  | zero => simp [unaryComb, skeleton, PatTrie.maxAltFrom, bitAltFrom]
  | succ k ih =>
    simp [unaryComb, skeleton, PatTrie.maxAltFrom, bitAltFrom, lastBit]
    omega

theorem unaryComb_f2Bound_le_one (k : Nat) : f2Bound (unaryComb k) ≤ 1 := by
  cases k with
  | zero => simp [unaryComb, f2Bound]
  | succ k =>
    have h0 := unaryComb_skeleton_maxAltFrom_false k
    simp only [unaryComb, f2Bound, skeleton, PatTrie.maxAltFrom, bitAltFrom, combineAlt_eq_ite]
    split <;> omega

/-- **Inductive Cold Bilateral Grafting Depth `BilateralDepth t Γ` (Sprint 17C Theorem G2b):**
    - `atom`: atomic `bshift` / single-site comb tries (`branchRank ≤ 1`, `f2Bound ≤ 1`) have `Γ = 0`.
    - `mono`: depth `≤ Γ` weakens to any `Γ' ≥ Γ`.
    - `uniLeft`: grafting single-leaf tries (`|f w| = 1`, no extension split) keeps depth `Γ`.
    - `uniRight`: grafting onto a single-leaf trie (`|t| = 1`) keeps depth `Γ`.
    - `bilateral`: bilateral grafting of depth-`Γ` tries onto a depth-`Γ` trie has depth `Γ + 1`. -/
inductive BilateralDepth : PatTrie → Nat → Prop where
  | atom {t : PatTrie} (hbr : t.branchRank ≤ 1) (hf2 : f2Bound t ≤ 1) :
      BilateralDepth t 0
  | mono {t : PatTrie} {g1 g2 : Nat} (h : BilateralDepth t g1) (hle : g1 ≤ g2) :
      BilateralDepth t g2
  | uniLeft {t : PatTrie} {f : List Bool → PatTrie} {g : Nat}
      (ht : BilateralDepth t g)
      (hf : ∀ w ∈ t.leaves, (f w).leafCount = 1) :
      BilateralDepth (graft t f) g
  | uniRight {t : PatTrie} {f : List Bool → PatTrie} {g : Nat}
      (ht : t.leafCount = 1)
      (hf : ∀ w ∈ t.leaves, BilateralDepth (f w) g) :
      BilateralDepth (graft t f) g
  | bilateral {t : PatTrie} {f : List Bool → PatTrie} {g : Nat}
      (ht : BilateralDepth t g)
      (hf : ∀ w ∈ t.leaves, BilateralDepth (f w) g) :
      BilateralDepth (graft t f) (g + 1)

theorem unaryComb_bilateralDepth_zero (k : Nat) :
    BilateralDepth (unaryComb k) 0 :=
  BilateralDepth.atom (unaryComb_branchRank_le_one k) (unaryComb_f2Bound_le_one k)

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    omega

/-- **Theorem G2b (`theorem_G2b_bilateral_depth_ceiling`)**:
    Every `PatTrie` of cold bilateral grafting depth `Γ` satisfies:
      `t.branchRank ≤ 2 ^ Γ`   AND   `f2Bound t ≤ 2 ^ (Γ + 1) - 1`! -/
theorem theorem_G2b_bilateral_depth_ceiling {t : PatTrie} {g : Nat}
    (h : BilateralDepth t g) :
    t.branchRank ≤ 2 ^ g ∧ f2Bound t ≤ 2 ^ (g + 1) - 1 := by
  induction h with
  | atom hbr hf2 =>
    exact ⟨hbr, hf2⟩
  | mono _ hle ih =>
    have hp1 : 2 ^ _ ≤ 2 ^ _ := pow2_mono hle
    have hp2 : 2 ^ (_ + 1) ≤ 2 ^ (_ + 1) := pow2_mono (Nat.add_le_add_right hle 1)
    exact ⟨Nat.le_trans ih.1 hp1, by omega⟩
  | @uniLeft t f g _ hf ih =>
    refine ⟨?_, ?_⟩
    · have hzero : maxLeafRank t f ≤ 0 := by
        rw [maxLeafRank_le_iff]
        intro w hw
        have hc := hf w hw
        cases hfw : f w with
        | leaf _ => exact Nat.le_refl 0
        | branch _ l r =>
          rw [hfw] at hc
          have hl := l.leafCount_pos
          have hr := r.leafCount_pos
          simp only [PatTrie.leafCount] at hc
          omega
      have hsub := theorem_G1c_branchRank_subadd t f
      omega
    · rw [theorem_G1c_f2Bound_no_ext_split t f hf]
      exact ih.2
  | @uniRight t f g ht _ ih =>
    cases t with
    | leaf e =>
      have he : e ∈ (PatTrie.leaf e).leaves := by simp [PatTrie.leaves]
      have hfe := ih e he
      refine ⟨?_, ?_⟩
      · simpa [graft, graftAt] using hfe.1
      · rw [theorem_G1c_f2Bound_single_leaf]
        exact hfe.2
    | branch _ l r =>
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp only [PatTrie.leafCount] at ht
      omega
  | @bilateral t f g _ _ iht ihf =>
    have hpos : 1 ≤ 2 ^ (g + 1) := Nat.pow_pos (by decide : 0 < 2)
    have hpow2 : 2 ^ (g + 1 + 1) = 2 ^ (g + 1) * 2 := Nat.pow_succ 2 (g + 1)
    refine ⟨?_, ?_⟩
    · have hmlr : maxLeafRank t f ≤ 2 ^ g := by
        rw [maxLeafRank_le_iff]
        intro w hw
        exact (ihf w hw).1
      have hsub := theorem_G1c_branchRank_subadd t f
      rw [Nat.pow_succ]
      omega
    · cases t with
      | leaf e =>
        have he : e ∈ (PatTrie.leaf e).leaves := by simp [PatTrie.leaves]
        have hfe := (ihf e he).2
        rw [theorem_G1c_f2Bound_single_leaf]
        omega
      | branch e l r =>
        have hmext : maxLeafExtAlt (.branch e l r) f ≤ 2 ^ (g + 1) := by
          rw [maxLeafExtAlt_le_iff]
          intro w hw
          have hf2w := (ihf w hw).2
          have hle := leafExtAlt_le_f2Bound_succ (f w)
          omega
        have hsub := theorem_G1c_f2Bound_subadd e l r f
        omega

/-! ### 3.1 Constructive Exact Tightness of Theorem G2b at $\Gamma = 0$ and $\Gamma = 1$ -/

/-- Exact tightness at $\Gamma = 0$: `completeTrie 1` attains `branchRank = 1 = 2^0`
    and `f2Bound = 1 = 2^1 - 1`. -/
theorem theorem_G2b_tight_gamma0 :
    BilateralDepth (completeTrie 1) 0 ∧
    (completeTrie 1).branchRank = 2 ^ 0 ∧
    f2Bound (completeTrie 1) = 2 ^ (0 + 1) - 1 := by
  refine ⟨BilateralDepth.atom (by decide) (by decide), by decide, by decide⟩

/-- Explicit 6-leaf $\Gamma = 1$ tightness witness:
    grafts `u0 = (0, (10, 11))` onto `[false]` and `u1 = ((00, 01), 1)` onto `[true]`
    of `completeTrie 1`, attaining BOTH `branchRank = 2 = 2^1` AND `f2Bound = 3 = 2^2 - 1`
    simultaneously! -/
def gamma1LeafMap : List Bool → PatTrie
  | [false] => .branch [] (.leaf []) (.branch [] (.leaf []) (.leaf []))
  | _       => .branch [] (.branch [] (.leaf []) (.leaf [])) (.leaf [])

def gamma1Witness : PatTrie :=
  graft (completeTrie 1) gamma1LeafMap

theorem theorem_G2b_tight_gamma1 :
    BilateralDepth gamma1Witness 1 ∧
    gamma1Witness.branchRank = 2 ^ 1 ∧
    f2Bound gamma1Witness = 2 ^ (1 + 1) - 1 := by
  refine ⟨?_, by decide, by decide⟩
  unfold gamma1Witness
  apply BilateralDepth.bilateral
  · exact BilateralDepth.atom (by decide) (by decide)
  · intro w hw
    simp only [completeTrie, PatTrie.leaves, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact BilateralDepth.atom (by decide) (by decide)
    · exact BilateralDepth.atom (by decide) (by decide)

end S8S10.ThompsonAbelianizationAndGrafting
