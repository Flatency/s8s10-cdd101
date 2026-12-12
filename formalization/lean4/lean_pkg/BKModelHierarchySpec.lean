import LambdascopeFPlusSoundness
import PatriciaBitAltRank
import BranchSkeletonF2Bound
import ThompsonAbelianizationAndGrafting
import BKAlgebraBounds

/-!
# Computational Model Spectrum, Polarized Query Soundness & Bit-Width Separation
# (`BKModelHierarchySpec.lean` — Track 4 Lean 4.24.0 Formalization)

Machine-verified (`Init`-only + read-only imports of upstream `sprint_18` modules
`LambdascopeFPlusSoundness`, `PatriciaBitAltRank`, `BranchSkeletonF2Bound`,
`ThompsonAbelianizationAndGrafting`, and `BKAlgebraBounds`; zero `sorry`, zero custom axioms)
formalization supporting Addendum 2 Section 4.4:

1. **Part 1 — Polarized Minimal Sufficient Statistic & One-Sided Query Soundness:**
   - Defines `QueryObsEquiv Q r1 r2`, `UpRay m`, `LowPrefix m`, `SlotBand d m`, and `PreservesSet Q ctx`.
   - Proves context congruence under `Q`-preserving pre-contexts and arbitrary post-contexts
     (`queryObsEquiv_context_congr`), lift invariance (`lift_preserves_upRay`,
     `one_sided_lifted_context_indistinguishable`, `lift_left_invisible_on_lowPrefix`,
     `lift_right_invisible_on_lowPrefix`), and `AllGe1` upper-ray preservation (`allGe1_preserves_upRay1`).
   - Proves the **One-Sided Collapse vs Two-Sided Exposure Dichotomy**
     (`g01_one_sided_upRay1_collapse`, `g01_allGe1_upRay1_collapse`, `g01_two_sided_conj2_exposes`):
     `g01 ∈ [F, F] \ {id}` is 100% indistinguishable from `id` under all `1`-lifted / `AllGe1`
     pre-contexts on `UpRay 1`, yet two-sided conjugation by `x_0^{-2}` exposes `g01` on `⟨1, []⟩ ∈ UpRay 1`.
   - Proves **Query-Projected Entropy Collapse vs Eager State Explosion**
     (`subsetProd_fixes_upRay`, `lift_subsetProd_lowPrefix_collapse`, `lift_subsetProd_band_distinguishes`):
     all `2^m` distinct `[F, F]` elements `subsetProd 0 bs` collapse to `1` observable class
     on `UpRay m`, while remaining `2^m`-distinguishable on `LowPrefix m`
     (and symmetrically for `lift (subsetProd 0 bs) d` on `LowPrefix d` vs `SlotBand d m`).

2. **Part 2 — Kirchhoff Gauge Invariance, CFP Core Projection & Bennett Depth vs $K(g)$:**
   - Proves gauge invariance of Kirchhoff 0-coboundaries (`kirchhoff_gauge_coboundary_preserved`,
     `kirchhoff_path_gauge_shift`, `kirchhoff_loop_zero_gauge_invariant`,
     `kirchhoff_same_endpoints_zero_path_entropy`).
   - Defines canonical CFP commutator core `cfpCore r ∈ [F, F]` and proves exact semantic
     reconstruction (`cfpCore_phi_zero`, `cfpReconstruct_semantic_eq`).
   - Formalizes `compileLSRope` word-length bounds (`compileBShift_length_le`), exponential
     generator expansion of `sqRope` (`compileLSRope_sqRope_length`, `dpdaTrace_sqRope_unit_length`),
     and exact DPDA decoding execution equivalence (`dpdaRun_compileLSRope_exact`), separating
     compact DAG/SLP description size from uncompressed generator-word decoding time.

3. **Part 3 — Concrete `LSRope` Bit-Length Explosion, Model Hierarchy & Impossibility:**
   - Proves concrete `LSRope` squaring bit-explosion (`evalLSRope_sqRope_del0`: `stk.length = 2 ^ d`
     from `d`-step DAG `sqRope del0 d`), plus abstract squaring & double-squaring recurrences.
   - Formalizes `FixedWordCapable`, `StrictLCOIN_InlineCapable`, and `StrictLCOIN_HeaderCapable`.
   - Proves **Fixed-Word RAM Impossibility** (`fixedWord_fails_sqRope_del0`) and
     **Strict LCOIN (`Model W3`) Unconditional Impossibility** (`strictLCOIN_fails_doubleExp_family`):
     for any family with `u(d) ≤ A * 4^d` and `bitLen(d) ≥ 2^(2^d)` (such as `SqAltF0F1`),
     even `Nat.log2 (bitLen d)` exceeds `C_w * (Nat.log2 (2 + n + u d) + 1)` for large `d`.
   - Proves **Eager State-Space Exponential Lower Bound vs Lazy Linear Circuit Size**
     (`eager_state_space_exponential_lower_bound`, `subsetProd_ropeAstSize_le`): any semantically
     faithful eager representation on `{subsetProd 0 bs | bs.length = m}` requires `≥ 2^m` states,
     whereas `ropeAstSize (subsetProd 0 bs) ≤ (ropeAstSize g01 + 2) * m + 1`.
   - Packages the abstract `CostBound` hierarchy (`LinearBound ≤ NearLinearBound ≤ PolyBound`),
     `step_factorization_bound`, and cold-trie `BilateralDepth` / `f2Bound` sandwich bridge.
-/

namespace BKModelHierarchy

open S8S10.LambdascopeFPlus
open S8S10.PatriciaBitAltRank
open S8S10.BranchSkeletonF2Bound
open S8S10.ThompsonAbelianizationAndGrafting
open BKAlgebraBounds

/-! ============================================================================
    PART 1 — Polarized Minimal Sufficient Statistic & One-Sided Query Soundness
    ============================================================================ -/

/-- Upper-ray query domain `[m, ∞)`: all points with `slot ≥ m`. -/
def UpRay (m : Nat) (x : CanonPoint) : Prop :=
  m ≤ x.slot

/-- Lower-prefix query domain `[0, m)`: all points with `slot < m`. -/
def LowPrefix (m : Nat) (x : CanonPoint) : Prop :=
  x.slot < m

/-- Bounded slot band `[d, d + m)`. -/
def SlotBand (d m : Nat) (x : CanonPoint) : Prop :=
  d ≤ x.slot ∧ x.slot < d + m

/-- One-sided / query-projected observational equivalence on `LSRope` relative to query set `Q`. -/
def QueryObsEquiv (Q : CanonPoint → Prop) (r1 r2 : LSRope) : Prop :=
  ∀ x : CanonPoint, Q x → evalLSRope r1 x = evalLSRope r2 x

theorem queryObsEquiv_refl (Q : CanonPoint → Prop) (r : LSRope) :
    QueryObsEquiv Q r r :=
  fun _ _ => rfl

theorem queryObsEquiv_symm {Q : CanonPoint → Prop} {r1 r2 : LSRope}
    (h : QueryObsEquiv Q r1 r2) : QueryObsEquiv Q r2 r1 :=
  fun x hx => (h x hx).symm

theorem queryObsEquiv_trans {Q : CanonPoint → Prop} {r1 r2 r3 : LSRope}
    (h12 : QueryObsEquiv Q r1 r2) (h23 : QueryObsEquiv Q r2 r3) :
    QueryObsEquiv Q r1 r3 :=
  fun x hx => (h12 x hx).trans (h23 x hx)

theorem queryObsEquiv_mono {Q1 Q2 : CanonPoint → Prop} {r1 r2 : LSRope}
    (hsub : ∀ x, Q1 x → Q2 x) (h : QueryObsEquiv Q2 r1 r2) :
    QueryObsEquiv Q1 r1 r2 :=
  fun x hx => h x (hsub x hx)

/-- A rope `r` preserves a query domain `Q` iff it maps `Q` into `Q`. -/
def PreservesSet (Q : CanonPoint → Prop) (r : LSRope) : Prop :=
  ∀ x : CanonPoint, Q x → Q (evalLSRope r x)

/-- **Context Congruence under Polarized Query Domains:**
    If `r1` and `r2` agree on `Q`, then they remain indistinguishable under ANY
    `Q`-preserving pre-context `ctxL` and ANY arbitrary post-context `ctxR`. -/
theorem queryObsEquiv_context_congr {Q : CanonPoint → Prop} {r1 r2 : LSRope}
    (heq : QueryObsEquiv Q r1 r2) (ctxL ctxR : LSRope)
    (hpre : PreservesSet Q ctxL) :
    QueryObsEquiv Q (.cat (.cat ctxL r1) ctxR) (.cat (.cat ctxL r2) ctxR) := by
  intro x hx
  simp only [evalLSRope_cat]
  rw [heq (evalLSRope ctxL x) (hpre x hx)]

/-- Every `m`-lifted rope `.lift ctx m` preserves the upper-ray domain `UpRay m`. -/
theorem lift_preserves_upRay (ctx : LSRope) (m : Nat) :
    PreservesSet (UpRay m) (.lift ctx m) := by
  intro x hx
  unfold UpRay at hx ⊢
  have hnot : ¬ x.slot < m := by omega
  simp only [evalLSRope, evalLSRopeDir, hnot, ↓reduceIte]
  omega

/-- Every `AllGe1` rope preserves `UpRay 1`. -/
theorem allGe1_preserves_upRay1 {r : LSRope} (hr : AllGe1 r) :
    PreservesSet (UpRay 1) r := by
  intro x hx
  exact (allGe1_fixesSlotZero_dir r hr false).2 x hx

/-- **One-Sided Shifted Context Soundness (`UpRay m`):**
    If two edges `r1, r2` agree on `[m, ∞)`, then under ANY `m`-lifted pre-context
    `lift ctxL m` and ANY post-context `ctxR`, they are observationally indistinguishable on `[m, ∞)`. -/
theorem one_sided_lifted_context_indistinguishable {m : Nat} {r1 r2 : LSRope}
    (hagree : QueryObsEquiv (UpRay m) r1 r2) (ctxL ctxR : LSRope) :
    QueryObsEquiv (UpRay m)
      (.cat (.cat (.lift ctxL m) r1) ctxR)
      (.cat (.cat (.lift ctxL m) r2) ctxR) :=
  queryObsEquiv_context_congr hagree (.lift ctxL m) ctxR (lift_preserves_upRay ctxL m)

/-- **Lower-Prefix Lift Invisibility:**
    An `m`-lifted component `.lift g m` is identical to `.id` on `LowPrefix m`,
    so prepending `.lift g m` before ANY `r` is invisible on `LowPrefix m`,
    and appending `.lift g m` after any `LowPrefix m`-preserving `r` is also invisible. -/
theorem lift_equiv_id_on_lowPrefix (g : LSRope) (m : Nat) :
    QueryObsEquiv (LowPrefix m) (.lift g m) .id :=
  fun x hx => evalLSRope_lift_below g m x hx

theorem lift_left_invisible_on_lowPrefix (g r : LSRope) (m : Nat) :
    QueryObsEquiv (LowPrefix m) (.cat (.lift g m) r) r := by
  intro x hx
  simp only [evalLSRope_cat, evalLSRope_lift_below g m x hx]

theorem lift_right_invisible_on_lowPrefix {r : LSRope} (g : LSRope) (m : Nat)
    (hpre : PreservesSet (LowPrefix m) r) :
    QueryObsEquiv (LowPrefix m) (.cat r (.lift g m)) r := by
  intro x hx
  simp only [evalLSRope_cat]
  exact evalLSRope_lift_below g m (evalLSRope r x) (hpre x hx)

/-- **One-Sided Collapse vs Two-Sided Exposure Dichotomy on `g01 ∈ [F, F] \ {id}`:**
    1. `g01` is indistinguishable from `.id` under ALL `1`-lifted and `AllGe1` pre-contexts
       and arbitrary post-contexts on `UpRay 1`.
    2. Yet conjugating `g01` by two-sided `x_0^{-2}` (`bshift ⟨0, -2⟩`) exposes `g01 ≠ id`
       at `⟨1, [], rfl⟩ ∈ UpRay 1`! -/
theorem g01_one_sided_upRay1_collapse (ctxL ctxR : LSRope) :
    QueryObsEquiv (UpRay 1)
      (.cat (.cat (.lift ctxL 1) g01) ctxR)
      (.cat (.cat (.lift ctxL 1) .id) ctxR) := by
  apply one_sided_lifted_context_indistinguishable
  intro x hx
  exact g01_fixes_slot_ge_1 x hx

theorem g01_allGe1_upRay1_collapse {ctxL : LSRope} (hge1 : AllGe1 ctxL) (ctxR : LSRope) :
    QueryObsEquiv (UpRay 1)
      (.cat (.cat ctxL g01) ctxR)
      (.cat (.cat ctxL .id) ctxR) := by
  apply queryObsEquiv_context_congr _ ctxL ctxR (allGe1_preserves_upRay1 hge1)
  intro x hx
  exact g01_fixes_slot_ge_1 x hx

/-- Two-sided `x_0^{-2}` conjugate of `g01` in `[F, F]`. -/
def g01Conj2 : LSRope :=
  .cat (.bshift ⟨0, -2⟩) (.cat g01 (.bshift ⟨0, 2⟩))

theorem g01Conj2_phi_zero : phi g01Conj2 = (0, 0) := by
  decide

theorem g01_two_sided_conj2_exposes :
    UpRay 1 ⟨1, [], rfl⟩ ∧
    evalLSRope g01Conj2 ⟨1, [], rfl⟩ = ⟨2, [false], rfl⟩ ∧
    evalLSRope g01Conj2 ⟨1, [], rfl⟩ ≠ evalLSRope .id ⟨1, [], rfl⟩ := by
  refine ⟨?_, by decide, by decide⟩
  unfold UpRay
  exact Nat.le_refl 1

/-- Every `slotBump k` preserves point slots (`evalLSRope` leaves every slot index fixed). -/
theorem slotBump_preserves_slot (k : Nat) (x : CanonPoint) :
    (evalLSRope (slotBump k) x).slot = x.slot := by
  by_cases h : x.slot = k
  · subst h
    unfold slotBump
    have hev := evalLSRope_lift_equivariant g01 x.slot 0 x.stk x.canon
    simp only [Nat.zero_add] at hev
    rw [hev]
    have h0 : (evalLSRope g01 ⟨0, x.stk, x.canon⟩).slot = 0 := by
      cases hs : (evalLSRope g01 ⟨0, x.stk, x.canon⟩).slot with
      | zero => rfl
      | succ s' =>
        have hge1 : 1 ≤ (evalLSRope g01 ⟨0, x.stk, x.canon⟩).slot := by omega
        have hfix := g01_fixes_slot_ge_1 (evalLSRope g01 ⟨0, x.stk, x.canon⟩) hge1
        have hback : evalLSRope (.rev g01) (evalLSRope g01 ⟨0, x.stk, x.canon⟩) = ⟨0, x.stk, x.canon⟩ := by
          simpa [evalLSRope_cat] using evalLSRope_rev_inv_right g01 ⟨0, x.stk, x.canon⟩
        have hfix_rev : evalLSRope (.rev g01) (evalLSRope g01 ⟨0, x.stk, x.canon⟩) =
            evalLSRope g01 ⟨0, x.stk, x.canon⟩ := by
          have h4 : evalLSRope (.rev g01) (evalLSRope g01 (evalLSRope g01 ⟨0, x.stk, x.canon⟩)) =
              evalLSRope g01 ⟨0, x.stk, x.canon⟩ :=
            evalLSRope_rev_inv_right g01 (evalLSRope g01 ⟨0, x.stk, x.canon⟩)
          rw [hfix] at h4
          exact h4
        rw [hback] at hfix_rev
        have hslot := congrArg CanonPoint.slot hfix_rev
        dsimp only at hslot
        omega
    dsimp only
    omega
  · rw [slotBump_fixes_ne k x h]

/-- Every `subsetProd off bs` preserves point slots (`LowPrefix` and `UpRay` invariant). -/
theorem subsetProd_preserves_slot (off : Nat) (bs : List Bool) (x : CanonPoint) :
    (evalLSRope (subsetProd off bs) x).slot = x.slot := by
  induction bs generalizing off x with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · exact ih (off + 1) x
    · simp only [subsetProd, evalLSRope_cat]
      rw [ih (off + 1), slotBump_preserves_slot]

/-- **Query-Projected Collapse of `2^m` `[F, F]` Elements on `UpRay m`:**
    All `2^m` distinct elements `subsetProd 0 bs ∈ [F, F]` act as the identity on `UpRay m`
    (`0` bits of query-projected entropy on `[m, ∞)`), even though they form `2^m` pairwise
    distinct elements on `LowPrefix m`! -/
theorem subsetProd_fixes_ge (off : Nat) (bs : List Bool) (x : CanonPoint)
    (hge : off + bs.length ≤ x.slot) :
    evalLSRope (subsetProd off bs) x = x := by
  induction bs generalizing off with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · exact ih (off + 1) (by simp at hge; omega)
    · simp only [subsetProd, evalLSRope_cat]
      rw [slotBump_fixes_ne off x (by simp at hge; omega)]
      exact ih (off + 1) (by simp at hge; omega)

theorem subsetProd_fixes_upRay (bs : List Bool) :
    QueryObsEquiv (UpRay bs.length) (subsetProd 0 bs) .id := by
  intro x hx
  exact subsetProd_fixes_ge 0 bs x (by simpa [UpRay] using hx)

/-- Symmetric Band Collapse: `lift (subsetProd 0 bs) d` collapses to `id` on `LowPrefix d`
    while distinguishing all `2^m` bitvectors on `SlotBand d m`. -/
theorem lift_subsetProd_lowPrefix_collapse (d : Nat) (bs : List Bool) :
    QueryObsEquiv (LowPrefix d) (.lift (subsetProd 0 bs) d) .id :=
  lift_equiv_id_on_lowPrefix (subsetProd 0 bs) d

theorem lift_subsetProd_band_distinguishes (d : Nat) {a b : List Bool}
    (hlen : a.length = b.length) (hne : a ≠ b) :
    ∃ x : CanonPoint, SlotBand d a.length x ∧
      evalLSRope (.lift (subsetProd 0 a) d) x ≠ evalLSRope (.lift (subsetProd 0 b) d) x := by
  obtain ⟨x0, hx0⟩ := subsetProd_distinguishes hlen hne
  have hx0_lt : x0.slot < a.length := by
    by_cases hlt : x0.slot < a.length
    · exact hlt
    · have h1 := subsetProd_fixes_ge 0 a x0 (by omega)
      have h2 := subsetProd_fixes_ge 0 b x0 (by omega)
      exact False.elim (hx0 (by rw [h1, h2]))
  refine ⟨⟨x0.slot + d, x0.stk, x0.canon⟩, ⟨by simp, by simp; omega⟩, ?_⟩
  have ha := evalLSRope_lift_equivariant (subsetProd 0 a) d x0.slot x0.stk x0.canon
  have hb := evalLSRope_lift_equivariant (subsetProd 0 b) d x0.slot x0.stk x0.canon
  have hx0eq : (⟨x0.slot, x0.stk, x0.canon⟩ : CanonPoint) = x0 := rfl
  dsimp only at ha hb
  rw [hx0eq] at ha hb
  rw [ha, hb]
  intro heq
  apply hx0
  have hs := congrArg CanonPoint.slot heq
  have hstk := congrArg CanonPoint.stk heq
  dsimp only at hs hstk
  exact CanonPoint.ext (by omega) hstk

/-! ============================================================================
    PART 2 — Kirchhoff Gauge Invariance, CFP Core & Bennett Depth vs K(g)
    ============================================================================ -/

/-- Gauge transformation of a weighted `DepthEdge` by vertex box-depth shifts `δ : V → Int`. -/
def gaugeTransformEdge {V : Type} (δ : V → Int) (e : DepthEdge V) : DepthEdge V :=
  ⟨e.src, e.dst, e.sh + (δ e.dst - δ e.src)⟩

/-- Gauge transformation preserves the Kirchhoff 0-coboundary law (`d' = d + δ`). -/
theorem kirchhoff_gauge_coboundary_preserved {V : Type} (d δ : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src) (e : DepthEdge V) :
    (gaugeTransformEdge δ e).sh = (d e.dst + δ e.dst) - (d e.src + δ e.src) := by
  simp only [gaugeTransformEdge, hk e]
  omega

/-- Any path remains valid under `gaugeTransformEdge δ`. -/
theorem netPath_gaugeTransform {V : Type} (δ : V → Int)
    {es : List (DepthEdge V)} {u w : V} (hp : NetPath es u w) :
    NetPath (es.map (gaugeTransformEdge δ)) u w := by
  induction hp with
  | empty v => exact .empty v
  | cons e es hs hd _ ih =>
    exact .cons (gaugeTransformEdge δ e) (es.map (gaugeTransformEdge δ)) hs hd ih

/-- Exact telescoping of `pathShift` under any coboundary gauge shift `δ`. -/
theorem kirchhoff_path_gauge_shift {V : Type} (d δ : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src)
    {es : List (DepthEdge V)} {u w : V} (hp : NetPath es u w) :
    pathShift (es.map (gaugeTransformEdge δ)) = (d w + δ w) - (d u + δ u) := by
  induction hp with
  | empty v => simp [pathShift]
  | @cons u m w e es hs hd _ ih =>
    simp only [List.map_cons, pathShift]
    rw [kirchhoff_gauge_coboundary_preserved d δ hk e, hs, hd, ih]
    omega

/-- **Zero-Gauge-Redundancy on Kirchhoff Loops (`kirchhoff_loop_zero_gauge_invariant`):**
    Under ANY Kirchhoff 0-coboundary potential `d` and ANY arbitrary vertex re-gauging `δ`,
    every closed cycle `NetPath es v v` has identically zero tail-shift `0` (0 bits of loop shift entropy). -/
theorem kirchhoff_loop_zero_gauge_invariant {V : Type} (d δ : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src)
    {es : List (DepthEdge V)} {v : V} (hc : NetPath es v v) :
    pathShift es = 0 ∧ pathShift (es.map (gaugeTransformEdge δ)) = 0 := by
  refine ⟨kirchhoff_cycle_zero d hk hc, ?_⟩
  rw [kirchhoff_path_gauge_shift d δ hk hc]
  omega

/-- **Zero Path-Choice Tail-Shift Entropy (`kirchhoff_same_endpoints_zero_path_entropy`):**
    Any two Kirchhoff paths between the same endpoints `u, w` have identical `pathShift`. -/
theorem kirchhoff_same_endpoints_zero_path_entropy {V : Type} (d : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src)
    {es1 es2 : List (DepthEdge V)} {u w : V}
    (hp1 : NetPath es1 u w) (hp2 : NetPath es2 u w) :
    pathShift es1 = pathShift es2 := by
  rw [kirchhoff_path_conservation d hk hp1, kirchhoff_path_conservation d hk hp2]

/-- `phi` gauge invariance under `lift`: tail shift `sh` is preserved for all `d`,
    while `α_0` is annihilated for all `d > 0`. -/
theorem phi_lift_tail_invariant (r : LSRope) (d : Nat) :
    (phi (.lift r d)).2 = (phi r).2 := by
  simp [phi_lift]

theorem phi_lift_pos_alpha0_zero (r : LSRope) {d : Nat} (hd : 0 < d) :
    (phi (.lift r d)).1 = 0 := by
  rw [phi_lift_pos r hd]

/-- Canonical CFP commutator core projection of an arbitrary `LSRope`:
    `cfpCore r = bshift(0, -α_0(r)) · r · bshift(1, α_0(r) - sh(r)) ∈ [F, F]`. -/
def cfpCore (r : LSRope) : LSRope :=
  .cat (.bshift ⟨0, -(phi r).1⟩) (.cat r (.bshift ⟨1, (phi r).1 - (phi r).2⟩))

/-- Exact reconstruction of `r` from `cfpCore r` and its 2-integer abelianization `phi r`. -/
def cfpReconstruct (r : LSRope) : LSRope :=
  .cat (.bshift ⟨0, (phi r).1⟩) (.cat (cfpCore r) (.bshift ⟨1, (phi r).2 - (phi r).1⟩))

theorem cfpCore_phi_zero (r : LSRope) :
    phi (cfpCore r) = (0, 0) := by
  simp only [cfpCore, phi, phiAlpha0, phiTailShift, ↓reduceIte,
    (by decide : (1 : Nat) ≠ 0), Prod.mk.injEq]
  omega

theorem cfpReconstruct_semantic_eq (r : LSRope) (x : CanonPoint) :
    evalLSRope (cfpReconstruct r) x = evalLSRope r x := by
  simp only [cfpReconstruct, cfpCore, evalLSRope_cat, evalLSRope_bshift]
  have h0 : evalBShift ⟨0, -(phi r).1⟩ (evalBShift ⟨0, (phi r).1⟩ x) = x := by
    simpa [bshiftInv] using evalBShift_inv_right ⟨0, (phi r).1⟩ x
  rw [h0]
  have hneg : -( (phi r).1 - (phi r).2 ) = (phi r).2 - (phi r).1 := by omega
  rw [← hneg]
  simpa [bshiftInv] using evalBShift_inv_right ⟨1, (phi r).1 - (phi r).2⟩ (evalLSRope r x)

/-- Iterated `cat`-squaring DAG family: `sqRope base d` has DAG size `d + 1`,
    yet unfolds to `2 ^ d` copies of `base`. -/
def sqRope (base : LSRope) : Nat → LSRope
  | 0 => base
  | d + 1 => .cat (sqRope base d) (sqRope base d)

/-- Exact compiled word length of `sqRope base d` over `{x_0^{±1}, x_1^{±1}}` (exponential `2 ^ d`). -/
theorem compileLSRope_sqRope_length (base : LSRope) (d : Nat) :
    (compileLSRope (sqRope base d)).length = (compileLSRope base).length * 2 ^ d := by
  induction d with
  | zero => simp [sqRope]
  | succ d ih =>
    simp only [sqRope, compileLSRope, List.length_append, ih, Nat.pow_succ]
    rw [← Nat.two_mul, ← Nat.mul_assoc]
    ac_rfl

/-- Exact generator-word length bound on `genFwd m`, `genBwd m`, and `compileBShift op`. -/
theorem genFwd_length_le : ∀ m : Nat, (genFwd m).length ≤ 2 * m + 1
  | 0 => by decide
  | 1 => by decide
  | m' + 2 => by
    simp only [genFwd, List.length_append, List.length_cons, List.length_nil]
    have hih := genFwd_length_le (m' + 1)
    omega

theorem genBwd_length_le (m : Nat) :
    (genBwd m).length ≤ 2 * m + 1 := by
  unfold genBwd invWord4
  simp only [List.length_map, List.length_reverse]
  exact genFwd_length_le m

theorem repeatWord_length (w : List Gen4) (k : Nat) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih =>
    simp only [repeatWord, List.length_append, ih, Nat.succ_mul]

theorem compileBShift_length_le (op : BShiftOp) :
    (compileBShift op).length ≤ op.k.natAbs * (2 * op.m + 1) := by
  unfold compileBShift
  by_cases hk : 0 ≤ op.k
  · simp only [hk, ↓reduceIte, repeatWord_length]
    have hnat : op.k.toNat = op.k.natAbs := by omega
    rw [hnat]
    exact Nat.mul_le_mul_left _ (genFwd_length_le op.m)
  · simp only [hk, ↓reduceIte, repeatWord_length]
    have hnat : (-op.k).toNat = op.k.natAbs := by omega
    rw [hnat]
    exact Nat.mul_le_mul_left _ (genBwd_length_le op.m)

theorem liftGen4_length_le (d : Nat) (g : Gen4) :
    (liftGen4 d g).length ≤ 2 * d + 3 := by
  cases g with
  | x0f => exact Nat.le_trans (genFwd_length_le d) (by omega)
  | x0b => exact Nat.le_trans (genBwd_length_le d) (by omega)
  | x1f => exact Nat.le_trans (genFwd_length_le (d + 1)) (by omega)
  | x1b => exact Nat.le_trans (genBwd_length_le (d + 1)) (by omega)

theorem liftWord4_length_le (d : Nat) (w : List Gen4) :
    (liftWord4 d w).length ≤ (2 * d + 3) * w.length := by
  induction w with
  | nil => simp [liftWord4]
  | cons g gs ih =>
    simp only [liftWord4, List.length_append, List.length_cons]
    have hg := liftGen4_length_le d g
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Total syntactic AST node count of an `LSRope`. -/
def ropeAstSize : LSRope → Nat
  | .id => 1
  | .bshift _ => 1
  | .cat a b => 1 + ropeAstSize a + ropeAstSize b
  | .rev a => 1 + ropeAstSize a
  | .lift a _ => 1 + ropeAstSize a

/-- **DPDA Decoding Equivalence & Compact-DAG vs Decoding-Time Separation:**
    Every `LSRope` `r` compiles to `w = compileLSRope r` executed bit-for-bit by the 2-state
    3-symbol DPDA in `w.length` steps; on `sqRope (.bshift ⟨0, 1⟩) d`, a `d`-level shared DAG
    has `compileLSRope` DPDA trace length `2 ^ d` (Bennett logical depth separation). -/
theorem dpdaRun_compileLSRope_exact (r : LSRope) (x : CanonPoint) :
    decodeCP (dpdaRun (compileLSRope r) (encodeCP x)) = evalLSRope r x := by
  rw [dpdaRun_eq_evalWord4, evalWord4_compileLSRope]

theorem dpdaTrace_sqRope_unit_length (d : Nat) :
    (compileLSRope (sqRope (.bshift ⟨0, 1⟩) d)).length = 2 ^ d := by
  have h := compileLSRope_sqRope_length (.bshift ⟨0, 1⟩) d
  have hbase : (compileLSRope (.bshift ⟨0, 1⟩)).length = 1 := by decide
  rw [hbase, Nat.one_mul] at h
  exact h

/-! ============================================================================
    PART 3 — Bit-Length Explosion, Model Hierarchy & Impossibility Theorems
    ============================================================================ -/

/-- **Concrete `LSRope` Squaring Bit-Explosion (`evalLSRope_sqRope_del0`):**
    Evaluating the `d`-step squaring DAG `sqRope del0 d` on `CanonPoint.zero` produces
    `zeroRayPoint (2 ^ d) [] rfl`, whose stack length is EXACTLY `2 ^ d` bits! -/
theorem evalLSRope_del0_zeroRay (k : Nat) :
    evalLSRope del0 (zeroRayPoint k [] rfl) = zeroRayPoint (k + 1) [] rfl := by
  simp only [evalLSRope_del0, zeroRayPoint, List.append_nil]
  rw [evalStepBwd_eq 0]
  exact CanonPoint.ext rfl (by simp [List.replicate_succ])

theorem evalLSRope_sqRope_del0_shift (d k : Nat) :
    evalLSRope (sqRope del0 d) (zeroRayPoint k [] rfl) = zeroRayPoint (k + 2 ^ d) [] rfl := by
  induction d generalizing k with
  | zero =>
    simpa [sqRope] using evalLSRope_del0_zeroRay k
  | succ d ih =>
    simp only [sqRope, evalLSRope_cat]
    rw [ih k, ih (k + 2 ^ d)]
    have hpow : k + 2 ^ d + 2 ^ d = k + 2 ^ (d + 1) := by
      rw [Nat.pow_succ]; omega
    rw [hpow]

theorem evalLSRope_sqRope_del0 (d : Nat) :
    evalLSRope (sqRope del0 d) CanonPoint.zero = zeroRayPoint (2 ^ d) [] rfl ∧
    (evalLSRope (sqRope del0 d) CanonPoint.zero).stk.length = 2 ^ d := by
  have h0 : CanonPoint.zero = zeroRayPoint 0 [] rfl := rfl
  have hev := evalLSRope_sqRope_del0_shift d 0
  rw [Nat.zero_add, ← h0] at hev
  refine ⟨hev, ?_⟩
  rw [hev]
  simp [zeroRayPoint]

/-- Abstract squaring recurrence lower bound: `2 * b d ≤ b (d + 1) → b0 * 2 ^ d ≤ b d`. -/
theorem squaring_recurrence_lower_bound {b : Nat → Nat} {b0 : Nat}
    (hbase : b0 ≤ b 0) (hstep : ∀ d, 2 * b d ≤ b (d + 1)) (d : Nat) :
    b0 * 2 ^ d ≤ b d := by
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have h1 : 2 * (b0 * 2 ^ d) ≤ 2 * b d := Nat.mul_le_mul_left 2 ih
    have h2 := Nat.le_trans h1 (hstep d)
    have heq : 2 * (b0 * 2 ^ d) = b0 * 2 ^ (d + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    omega

/-- Double-exponential squaring recurrence: `2 ≤ L 0` and `L d * L d ≤ L (d + 1)` gives `2^(2^d) ≤ L d`. -/
theorem double_squaring_lower_bound {L : Nat → Nat}
    (hbase : 2 ≤ L 0) (hstep : ∀ d, L d * L d ≤ L (d + 1)) (d : Nat) :
    2 ^ (2 ^ d) ≤ L d := by
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hmul : 2 ^ (2 ^ d) * 2 ^ (2 ^ d) ≤ L d * L d := Nat.mul_le_mul ih ih
    have hpow : 2 ^ (2 ^ d) * 2 ^ (2 ^ d) = 2 ^ (2 ^ (d + 1)) := by
      rw [← Nat.pow_add, Nat.pow_succ]
      congr 1; omega
    rw [hpow] at hmul
    exact Nat.le_trans hmul (hstep d)

/-! ### Machine-Model Resource Budgets & Unconditional Impossibility Theorems -/

/-- Logarithmic machine word width `w = c_w * (⌊log_2(2 + n + u)⌋ + 1)` bits. -/
def logWordWidth (c_w n u : Nat) : Nat :=
  c_w * (Nat.log2 (2 + n + u) + 1)

/-- Fixed-word RAM (`w = O(1)` bits per cell, total constant bit capacity `B_fixed` per item). -/
def FixedWordCapable (B_fixed bitLen : Nat) : Prop :=
  bitLen ≤ B_fixed

/-- `Model W3` (Strict LCOIN) inline bit capacity: `C_w` words of `logWordWidth c_w n u` bits. -/
def StrictLCOIN_InlineCapable (C_w c_w n u bitLen : Nat) : Prop :=
  bitLen ≤ C_w * logWordWidth c_w n u

/-- `Model W3` (Strict LCOIN) header-only capacity: storing even `Nat.log2 bitLen` in `C_w` log-words. -/
def StrictLCOIN_HeaderCapable (C_w c_w n u bitLen : Nat) : Prop :=
  Nat.log2 bitLen ≤ C_w * logWordWidth c_w n u

/-- **Fixed-Word RAM Impossibility on `sqRope del0 d`:**
    No fixed constant bit-width `B_fixed` can store even a single coordinate bitstring
    produced by `sqRope del0 d`. -/
theorem fixedWord_fails_sqRope_del0 (B_fixed : Nat) :
    ∃ d : Nat, ¬ FixedWordCapable B_fixed (evalLSRope (sqRope del0 d) CanonPoint.zero).stk.length := by
  refine ⟨B_fixed + 1, ?_⟩
  unfold FixedWordCapable
  rw [(evalLSRope_sqRope_del0 (B_fixed + 1)).2]
  have hlt : B_fixed + 1 < 2 ^ (B_fixed + 1) := Nat.lt_pow_self (by decide : 1 < 2)
  omega

private theorem sq_lt_pow2_of_add_five (k : Nat) :
    (k + 5) * (k + 5) < 2 ^ (k + 5) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2k : 2 * (k + 5) + 1 ≤ (k + 5) * (k + 5) := by
      have h3k : 3 * (k + 5) ≤ (k + 5) * (k + 5) := Nat.mul_le_mul_right (k + 5) (by omega)
      omega
    have heq : k + 1 + 5 = (k + 5) + 1 := by omega
    rw [heq]
    have hstep : ((k + 5) + 1) * ((k + 5) + 1) = (k + 5) * (k + 5) + (2 * (k + 5) + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have hpow : 2 ^ ((k + 5) + 1) = 2 * 2 ^ (k + 5) := by
      rw [Nat.pow_succ]
      omega
    omega

private theorem sq_lt_pow2_of_ge_five {n : Nat} (hn : 5 ≤ n) :
    n * n < 2 ^ n := by
  have heq : n = (n - 5) + 5 := by omega
  rw [heq]
  exact sq_lt_pow2_of_add_five (n - 5)

/-- Elementary growth lemma: `2 ^ d` eventually strictly exceeds any linear `a * d + b`. -/
theorem pow2_eventually_beats_linear (a b : Nat) :
    ∃ D : Nat, ∀ d : Nat, D ≤ d → a * d + b < 2 ^ d := by
  refine ⟨max 5 (a + b + 1), fun d hd => ?_⟩
  have h5 : 5 ≤ d := Nat.le_trans (Nat.le_max_left 5 _) hd
  have hab : a + b + 1 ≤ d := Nat.le_trans (Nat.le_max_right 5 _) hd
  have hd_pos : 0 < d := by omega
  have hb_le : b ≤ b * d := Nat.le_mul_of_pos_right b hd_pos
  have hlin : a * d + b ≤ (a + b) * d := by
    rw [Nat.add_mul]
    omega
  have hmul : (a + b) * d < d * d :=
    Nat.mul_lt_mul_of_pos_right (by omega : a + b < d) hd_pos
  exact Nat.lt_of_le_of_lt hlin (Nat.lt_trans hmul (sq_lt_pow2_of_ge_five h5))

private theorem pow2_le_implies_le_log2 {k y : Nat} (hk : 2 ^ k ≤ y) :
    k ≤ Nat.log2 y := by
  have hy_pos : y ≠ 0 := by
    have hp := Nat.two_pow_pos k
    omega
  have hlt : y < 2 ^ (Nat.log2 y + 1) :=
    (Nat.log2_lt hy_pos).mp (Nat.lt_succ_self _)
  by_cases hle : k ≤ Nat.log2 y
  · exact hle
  · have hk_ge : Nat.log2 y + 1 ≤ k := by omega
    have hpow : 2 ^ (Nat.log2 y + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk_ge
    omega

/-- **`Model W3` (Strict LCOIN) Unconditional Impossibility Theorem:**
    For ANY reduction family `(u, bitLen)` with `u d ≤ A * 4 ^ d` and `2 ^ (2 ^ d) ≤ bitLen d`
    (as realized by `SqAltF0F1(d)`), EVERY constant `StrictLCOIN` log-word budget `(C_w, c_w)`
    is exceeded even by the bit-length header `Nat.log2 (bitLen d)` for all sufficiently large `d`! -/
theorem strictLCOIN_fails_doubleExp_family (C_w c_w A n : Nat) (u bitLen : Nat → Nat)
    (hu : ∀ d, u d ≤ A * 4 ^ d) (hb : ∀ d, 2 ^ (2 ^ d) ≤ bitLen d) :
    ∃ D : Nat, ∀ d : Nat, D ≤ d → ¬ StrictLCOIN_HeaderCapable C_w c_w n (u d) (bitLen d) := by
  let K := 2 + n + A
  let linA := C_w * c_w * 2
  let linB := C_w * c_w * (Nat.log2 K + 2)
  rcases pow2_eventually_beats_linear linA linB with ⟨D, hD⟩
  refine ⟨D, fun d hd hcap => ?_⟩
  have h4eq : 4 ^ d = 2 ^ (2 * d) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
  have hud : 2 + n + u d < 2 ^ (Nat.log2 K + 1 + 2 * d) := by
    have hK_pos : K ≠ 0 := by simp [K]
    have hlogK : K < 2 ^ (Nat.log2 K + 1) :=
      (Nat.log2_lt hK_pos).mp (Nat.lt_succ_self _)
    have h4pos : 0 < 2 ^ (2 * d) := Nat.two_pow_pos (2 * d)
    have h1 : 2 + n + u d ≤ K * 2 ^ (2 * d) := by
      have hu' : u d ≤ A * 2 ^ (2 * d) := by simpa [h4eq] using hu d
      have h2n : 2 + n ≤ (2 + n) * 2 ^ (2 * d) := Nat.le_mul_of_pos_right _ h4pos
      simp only [K]
      rw [Nat.add_mul]
      omega
    have h2 : K * 2 ^ (2 * d) < 2 ^ (Nat.log2 K + 1) * 2 ^ (2 * d) :=
      Nat.mul_lt_mul_of_pos_right hlogK h4pos
    have hpow : 2 ^ (Nat.log2 K + 1) * 2 ^ (2 * d) = 2 ^ (Nat.log2 K + 1 + 2 * d) := by
      rw [← Nat.pow_add]
    omega
  have hlog_u : Nat.log2 (2 + n + u d) ≤ Nat.log2 K + 1 + 2 * d :=
    Nat.le_of_lt ((Nat.log2_lt (by omega)).mpr hud)
  have hbudget : C_w * logWordWidth c_w n (u d) ≤ linA * d + linB := by
    unfold logWordWidth
    have hstep1 : Nat.log2 (2 + n + u d) + 1 ≤ 2 * d + (Nat.log2 K + 2) := by omega
    have hstep2 : c_w * (Nat.log2 (2 + n + u d) + 1) ≤ c_w * (2 * d + (Nat.log2 K + 2)) :=
      Nat.mul_le_mul_left c_w hstep1
    have hstep3 : C_w * (c_w * (Nat.log2 (2 + n + u d) + 1)) ≤
        C_w * (c_w * (2 * d + (Nat.log2 K + 2))) :=
      Nat.mul_le_mul_left C_w hstep2
    have heq : C_w * (c_w * (2 * d + (Nat.log2 K + 2))) = linA * d + linB := by
      simp only [linA, linB]
      rw [Nat.mul_add, Nat.mul_add]
      ac_rfl
    omega
  have hlog_b : 2 ^ d ≤ Nat.log2 (bitLen d) := pow2_le_implies_le_log2 (hb d)
  have hcontra := hD d hd
  unfold StrictLCOIN_HeaderCapable at hcap
  omega

theorem strictLCOIN_inline_implies_header (C_w c_w n u bitLen : Nat) :
    StrictLCOIN_InlineCapable C_w c_w n u bitLen →
    StrictLCOIN_HeaderCapable C_w c_w n u bitLen := by
  intro h
  exact Nat.le_trans (Nat.log2_le_self bitLen) h

/-! ### Eager State-Space Exponential Lower Bound vs Lazy Linear Circuit Size -/

/-- Enumerate all `2 ^ m` bitvectors of length `m`. -/
def allBitVecs : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBitVecs m).map (false :: ·) ++ (allBitVecs m).map (true :: ·)

theorem allBitVecs_length (m : Nat) :
    (allBitVecs m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [allBitVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allBitVecs_mem_length {m : Nat} {bs : List Bool} (h : bs ∈ allBitVecs m) :
    bs.length = m := by
  induction m generalizing bs with
  | zero =>
    simp only [allBitVecs, List.mem_singleton] at h
    subst h; rfl
  | succ m ih =>
    simp only [allBitVecs, List.mem_append, List.mem_map] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [ih hu]
    · simp [ih hu]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hnodup : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnodup.2 fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfab⟩
    have heq := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfab
    subst heq
    exact hnodup.1 hb

theorem allBitVecs_nodup (m : Nat) :
    (allBitVecs m).Nodup := by
  induction m with
  | zero => simp [allBitVecs]
  | succ m ih =>
    simp only [allBitVecs]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj ih (fun x _ y _ h => by injection h)
    · exact nodup_map_of_inj ih (fun x _ y _ h => by injection h)
    · intro a ha b hb heq
      rw [List.mem_map] at ha hb
      rcases ha with ⟨x, _, rfl⟩
      rcases hb with ⟨y, _, rfl⟩
      cases heq

private theorem nodup_erase_mem_lt {xs : List Nat} {B : Nat}
    (hnodup : xs.Nodup) (hlt : ∀ x ∈ xs, x < B + 1) :
    ∀ y ∈ xs.erase B, y < B := by
  intro y hy
  have hy_xs : y ∈ xs := List.mem_of_mem_erase hy
  have hy_lt : y < B + 1 := hlt y hy_xs
  have hne : y ≠ B := by
    intro heq
    subst heq
    exact (List.Nodup.not_mem_erase hnodup) hy
  omega

private theorem nodup_lt_length_le :
    ∀ (B : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < B) → xs.length ≤ B := by
  intro B
  induction B with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => simp
    | cons x _ =>
      have := hlt x (List.mem_cons_self ..)
      omega
  | succ B ih =>
    intro xs hnodup hlt
    by_cases hmem : B ∈ xs
    · have hlen := List.length_erase_of_mem hmem
      have hnd := List.Nodup.erase B hnodup
      have hsub := nodup_erase_mem_lt hnodup hlt
      have ih' := ih (xs.erase B) hnd hsub
      omega
    · have hsub : ∀ x ∈ xs, x < B := by
        intro x hx
        have := hlt x hx
        have hne : x ≠ B := fun heq => hmem (heq ▸ hx)
        omega
      exact Nat.le_trans (ih xs hnodup hsub) (Nat.le_succ B)

/-- **Eager State-Space Exponential Lower Bound vs Lazy Linear Circuit Size (`[机证]`):**
    1. Any semantically faithful state encoder `encodeState : LSRope → Nat` taking values `< B`
       on `{subsetProd 0 bs | bs.length = m}` MUST satisfy `2 ^ m ≤ B`.
    2. Meanwhile, the lazy `LSRope` AST size of `subsetProd 0 bs` is strictly linear:
       `ropeAstSize (subsetProd 0 bs) ≤ (ropeAstSize g01 + 2) * m + 1`! -/
theorem eager_state_space_exponential_lower_bound (m B : Nat) (encodeState : LSRope → Nat)
    (hbound : ∀ bs : List Bool, bs.length = m → encodeState (subsetProd 0 bs) < B)
    (hsound : ∀ a b : List Bool, a.length = m → b.length = m →
      encodeState (subsetProd 0 a) = encodeState (subsetProd 0 b) →
      ∀ x : CanonPoint, evalLSRope (subsetProd 0 a) x = evalLSRope (subsetProd 0 b) x) :
    2 ^ m ≤ B := by
  let f : List Bool → Nat := fun bs => encodeState (subsetProd 0 bs)
  have hinj : ∀ a ∈ allBitVecs m, ∀ b ∈ allBitVecs m, f a = f b → a = b := by
    intro a ha b hb hfab
    by_cases heq : a = b
    · exact heq
    · have hla := allBitVecs_mem_length ha
      have hlb := allBitVecs_mem_length hb
      obtain ⟨x, hx⟩ := subsetProd_distinguishes (hla.trans hlb.symm) heq
      exact False.elim (hx (hsound a b hla hlb hfab x))
  have hnd : ((allBitVecs m).map f).Nodup := nodup_map_of_inj (allBitVecs_nodup m) hinj
  have hlt : ∀ y ∈ (allBitVecs m).map f, y < B := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨bs, hbs, rfl⟩
    exact hbound bs (allBitVecs_mem_length hbs)
  have hle := nodup_lt_length_le B ((allBitVecs m).map f) hnd hlt
  rwa [List.length_map, allBitVecs_length] at hle

theorem subsetProd_ropeAstSize_le (off : Nat) (bs : List Bool) :
    ropeAstSize (subsetProd off bs) ≤ (ropeAstSize g01 + 2) * bs.length + 1 := by
  induction bs generalizing off with
  | nil => simp [subsetProd, ropeAstSize]
  | cons b rest ih =>
    cases b
    · have h := ih (off + 1)
      simp only [subsetProd, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · have h := ih (off + 1)
      simp only [subsetProd, slotBump, ropeAstSize, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-! ### Abstract Complexity Hierarchy & Cold-Trie Grafting Bridge -/

abbrev CostBound := Nat → Nat → Nat

def linearCost (c : Nat) : CostBound :=
  fun n u => c * (1 + n + u)

def nearLinearCost (c k : Nat) : CostBound :=
  fun n u => c * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) ^ k

def polyCost (c k : Nat) : CostBound :=
  fun n u => c * (1 + n + u) ^ k

theorem linearCost_le_nearLinearCost (c n u : Nat) :
    linearCost c n u ≤ nearLinearCost c 0 n u := by
  simp [linearCost, nearLinearCost]

theorem nearLinearCost_le_polyCost (c k n u : Nat) :
    nearLinearCost c k n u ≤ polyCost (c * 2 ^ k) (k + 1) n u := by
  unfold nearLinearCost polyCost
  have hlog : Nat.log2 (2 + n + u) + 1 ≤ 2 * (1 + n + u) := by
    by_cases h0 : n + u = 0
    · have hn : n = 0 := by omega
      have hu : u = 0 := by omega
      subst hn; subst hu; decide
    · have hle : Nat.log2 (2 + n + u) ≤ 2 + n + u := Nat.log2_le_self _
      omega
  have hpow : (Nat.log2 (2 + n + u) + 1) ^ k ≤ (2 * (1 + n + u)) ^ k :=
    Nat.pow_le_pow_left hlog k
  calc c * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) ^ k
      ≤ c * (1 + n + u) * (2 * (1 + n + u)) ^ k := Nat.mul_le_mul_left _ hpow
    _ = c * (1 + n + u) * (2 ^ k * (1 + n + u) ^ k) := by rw [Nat.mul_pow]
    _ = (c * 2 ^ k) * (1 + n + u) ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Abstract Step-Factorization Bound linking `S8S10.RAMCost.factorize_prefix_ram_work`
    to Model W1/W2/W3 per-step metadata work `Tstep n u`. -/
theorem step_factorization_bound {initBits steps stepTime I0 B0 R Tstep n u : Nat}
    (hInit : initBits ≤ I0)
    (hSteps : steps ≤ B0 * n + R * u)
    (hTime : stepTime ≤ steps * Tstep) :
    initBits + stepTime ≤ I0 + (B0 * n + R * u) * Tstep := by
  have hmul : steps * Tstep ≤ (B0 * n + R * u) * Tstep :=
    Nat.mul_le_mul_right Tstep hSteps
  omega

/-- Word-RAM to Bit-RAM translation: charging `logWordWidth 1 n u` bit-ops per word operation
    preserves `NearLinearCost` (shifting polylog exponent `k ↦ k + 1`). -/
def bitRAMOfWordCost (n u wordCost : Nat) : Nat :=
  wordCost * (Nat.log2 (2 + n + u) + 1)

theorem wordCost_le_bitRAM (n u wordCost : Nat) :
    wordCost ≤ bitRAMOfWordCost n u wordCost := by
  unfold bitRAMOfWordCost
  exact Nat.le_mul_of_pos_right wordCost (Nat.succ_pos _)

theorem nearLinear_word_to_bitRAM (c k n u : Nat) :
    bitRAMOfWordCost n u (nearLinearCost c k n u) = nearLinearCost c (k + 1) n u := by
  unfold bitRAMOfWordCost nearLinearCost
  rw [Nat.pow_succ]
  ac_rfl

/-- Cold-trie bilateral grafting ceiling bridging `BilateralDepth` (Module 14),
    `BranchSkeletonF2Bound` (Module 11), and Sauer–Shelah `PatTrie` leaf bound (Module 8). -/
theorem cold_trie_grafting_sandwich {t : PatTrie} {g : Nat} (hb : BilateralDepth t g) :
    t.branchRank ≤ f2Bound t ∧ f2Bound t ≤ e2Bound t ∧
    t.branchRank ≤ 2 ^ g ∧ f2Bound t ≤ 2 ^ (g + 1) - 1 := by
  obtain ⟨h1, h2⟩ := theorem_F2_chain t
  obtain ⟨h3, h4⟩ := theorem_G2b_bilateral_depth_ceiling hb
  exact ⟨h1, h2, h3, h4⟩

theorem cold_trie_binom_ceiling {t : PatTrie} {g D : Nat}
    (hb : BilateralDepth t g) (hd : t.trieDepth ≤ D) :
    2 ^ t.branchRank ≤ t.leafCount ∧ t.leafCount ≤ binomSum D (2 ^ g) := by
  obtain ⟨hbr, _⟩ := theorem_G2b_bilateral_depth_ceiling hb
  have hlow := theorem_D2_lower t
  have hup := theorem_D2_upper t
  have h1 := Nat.le_trans hup (binomSum_mono_left hd)
  have h2 := Nat.le_trans h1 (binomSum_mono_right hbr)
  exact ⟨hlow, h2⟩

end BKModelHierarchy
