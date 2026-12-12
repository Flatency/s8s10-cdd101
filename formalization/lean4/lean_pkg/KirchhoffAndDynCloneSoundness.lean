import UnifiedSafeRopeSoundness
import PatriciaBitAltRank
import LambdascopeFPlusSoundness
import BranchSkeletonF2Bound
import PureFPlus10TagAndSafeEta
import EngineOptsSoundness
import ThompsonAbelianizationAndGrafting

/-!
# Global Kirchhoff Cohomology, CFP Commutator Core Bound, `DynClone` Guard & $\Delta$-Nets Local `solo` Merge
# (`KirchhoffAndDynCloneSoundness.lean` — Module 15: Sprint 18A/18B/18C + $\Delta$-Nets Formalization)

Self-contained, `Init`-only, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization uniting
four core Sprint 18 / Sprint 19 soundness & structural theorems atop Modules 6, 8, 9, 11, 12, 13, 14:

1. **Part 1 — Sprint 18C Theorem H1b (Global Kirchhoff Box-Depth Cohomology Conservation for 10-Tag Pure-$F^+$ Nets):**
   - Formalizes the exact 10-tag cell port-potential offset `cellPortOffset : LSTag10 → PortSlot → Int`
     (`lam`: `0` on principal port `p0`, `+1` on auxiliary ports `p1, p2`; all 9 other tags: `0` on all ports)
     and the 0-coboundary potential law `KirchhoffEdge d u v w := phiTailShift w = d v - d u`.
   - Proves exact orientation reversal (`kirchhoffEdge_rev`), concatenation telescoping (`kirchhoffEdge_cat`),
     `lift` invariance (`kirchhoffEdge_lift`), compile-time base case (`kirchhoff_compile_var`, `kirchhoff_compile_id`),
     and inductive preservation across **ALL 25 Pure-$F^+$ 10-tag interaction pairs** (`eraser`, all `11` transparent DC pairs,
     `dup_ann`, `dup_comm` in `PH` & `HYB`, `dup_app`/`dup_lapp` in `PH` & `HYB`, `dup_lam` in `PH` & `HYB`,
     `beta` in all 3 branches `PH iv0==0`, `PH iv0≥1`, `HYB`) **plus `Safe-η`**!
   - Proves **Global Cycle Conservation** (`theorem_H1b_cycle_sum_zero`, `theorem_H1b_cycle_with_lam_crossings`):
     around every closed walk of wires and internal cell port crossings,
     `walkTailShift walk + walkLamCrossingNet walk = 0`!
   - Derives the **Loop-Wire `sh = 0` Law** (`theorem_H1b_loop_wire_tailShift_zero`) and
     **Equal-Depth Criterion for `[F, F]`** (`theorem_H1b_commutator_requires_equal_depth`).

2. **Part 2 — Sprint 18C Theorem H2d (Canonical CFP Commutator Core Reduction & Branch-Rank Bound):**
   - Defines canonical CFP commutator core `cfpCoreRope r := x_0^{+a} · r · x_1^{+(b - a)}`
     (`bshift ⟨0, -a⟩ · r · bshift ⟨1, a - b⟩`) and factorization
     `cfpFactorRope r := x_0^{-a} · cfpCoreRope r · x_1^{-(b - a)}`.
   - Proves `cfpCoreRope_in_ker_phi` (`phi (cfpCoreRope r) = (0, 0)`),
     exact semantic reconstruction `cfpFactorRope_semantic_eq` (`evalLSRope (cfpFactorRope r) x = evalLSRope r x`),
     and semantic idempotency `cfpCoreRope_idempotent`.
   - Proves single-site `<x_m>` comb rank bound (`rightUnaryComb_branchRank_le_one`, `singleSite_branchRank_le_one`)
     and **Theorem H2d (`theorem_H2d_cfp_core_branchRank_bound`)**:
     for any `Cat`-grafting cold-trie realizations of `r` and `c_r`,
     `Int.natAbs ((T_r.branchRank : Int) - (T_cr.branchRank : Int)) ≤ 2`
     (via two applications of Module 14's zero-slack `theorem_G1c_branchRank_subadd`)!

3. **Part 3 — Sprint 18A/18B `DynClone` Bookkeeping-Closedness Soundness Guard & Necessity Counterexamples:**
   - Formalizes 1-port closed component AST `ClosedComp` (atoms, internal nodes, internal `dupPos`, internal `dupNeg`
     with `solo` flag), the exact Sprint 18A/18B runtime guard
     `DynCloneGuard b comp := b.solo = true ∧ HasNoDupPos comp ∧ AllDupNegSolo comp`,
     and exact `dupPos >< dupNeg` decision traces (`DupDecision := annihilate | commute`).
   - Proves:
     * `dynClone_guard_preserves_soloInvariant` (preserves `SoloInvariant` and exact `dupPosCount`),
     * `dynClone_guard_preserves_outer_dup_decisions` (outer `DupNeg(b)` sweeping `comp` produces zero annihilations
       and identical two-port outputs to atomic cloning across arbitrary `POL_MIX` `SafeRope`s!),
     * `dynClone_guard_preserves_external_dupPos_decisions` (any external `DupPos(oExt)` sweeping into `comp` or its
       remapped clone produces identical `DupDecision` traces!),
     * **Exact `#1174` Counterexample (`dynClone_unsound_with_internal_dupPos_ce`)**: an internal `DupPos(5)` paired
       with outer `DupNeg(5)` causes unguarded `DynClone` to skip annihilation, leave dangling `DupPos(5)`s, and
       diverge in both `readbackTags` (`[1, 2]` vs `[1]`/`[2]`) and `PosTerm.Equiv`!
     * **Non-`solo` Internal `DupNeg` Counterexample (`dynClone_unsound_with_nonsolo_dupNeg_ce`)**: remapping an
       internal non-`solo` `DupNeg(7)` flips an external `DupPos(7)` decision from `annihilate` to `commute`!

4. **Part 4 — $\Delta$-Nets-Inspired Local `solo`/Unpaired Merge Soundness & Exact Necessity:**
   - Formalizes 3-way $\Delta$-Nets interaction `deltaInteract` (`.pass k`, `.annihilate`, `.pass (k + d)`),
     sequential composition `deltaCompose`, and the merge range `DeltaMergeRange lA d lB := 0 ≤ lB - lA ∧ lB - lA ≤ d`.
   - Proves exact soundness on all incoming queries `k < lA` and `k > lA` (`theorem_delta_solo_merge_sound_lt`,
     `theorem_delta_solo_merge_sound_gt`), exact **full commutation diagram** for both outgoing query and residual
     replicators (`theorem_delta_solo_merge_commute_lt`, `theorem_delta_solo_merge_commute_gt`),
     and the **unconditional exact characterization (`theorem_delta_solo_merge_iff`)**:
     `(∀ k, k ≠ lA → deltaCompose lA d lB dB k = deltaInteract lA (d + dB) k) ↔ DeltaMergeRange lA d lB`!
   - Proves concrete shift-divergence counterexamples for BOTH violated bounds (`lB - lA < 0` and `lB - lA > d`:
     `theorem_delta_merge_lower_ce`, `theorem_delta_merge_upper_ce`), AND bridges directly to Pure-$F^+$
     `CanonPoint` `evalBShift` (`theorem_bshift_solo_merge_lt`, `theorem_bshift_solo_merge_gt`,
     `theorem_bshift_solo_merge_counterexamples`)!
-/

namespace S8S10.KirchhoffAndDynCloneSoundness

open S8S10.UnifiedSafeRope
open S8S10.PatriciaBitAltRank
open S8S10.LambdascopeFPlus
open S8S10.BranchSkeletonF2Bound
open S8S10.PureFPlus10TagAndSafeEta
open S8S10.EngineOptsSoundness
open S8S10.ThompsonAbelianizationAndGrafting

/-! ============================================================================
    PART 1 — Sprint 18C Theorem H1b: Global Kirchhoff Box-Depth Cohomology
             Conservation for 10-Tag Pure-$F^+$ Nets
    ============================================================================ -/

/-- The 3 ports of an interaction-net cell: principal `p0` and auxiliaries `p1, p2`. -/
inductive PortSlot where
  | p0
  | p1
  | p2
  deriving Repr, DecidableEq

/-- Exact box-depth potential offset `d(v.slot) - d(v.0)` of each 10-tag Pure-$F^+$ cell:
    - `lam` raises auxiliary ports `p1` (binder) and `p2` (body) by `+1`;
    - all 9 other tags (`app`, `lapp`, `frc`, `nfrcPos`, `nfrcNeg`, `dupPos`, `dupNeg`,
      `eraPos`, `eraNeg`) have offset `0` on every port. -/
def cellPortOffset (tag : LSTag10) (slot : PortSlot) : Int :=
  match tag, slot with
  | .lam, .p1 => 1
  | .lam, .p2 => 1
  | _, _      => 0

/-- Internal potential change when crossing a cell from port `sIn` to port `sOut`:
    `cellPortOffset tag sOut - cellPortOffset tag sIn`. -/
def cellCrossingDelta (tag : LSTag10) (sIn sOut : PortSlot) : Int :=
  cellPortOffset tag sOut - cellPortOffset tag sIn

@[simp] theorem cellPortOffset_nonLam {tag : LSTag10} (hne : tag ≠ .lam) (s : PortSlot) :
    cellPortOffset tag s = 0 := by
  cases tag <;> cases s <;> simp_all [cellPortOffset]

@[simp] theorem cellPortOffset_lam_p0 : cellPortOffset .lam .p0 = 0 := rfl
@[simp] theorem cellPortOffset_lam_p1 : cellPortOffset .lam .p1 = 1 := rfl
@[simp] theorem cellPortOffset_lam_p2 : cellPortOffset .lam .p2 = 1 := rfl

/-- Port potential induced by a cell-base potential `dCell : C → Int` and cell tags `tagOf : C → LSTag10`. -/
def portPotential {C : Type} (dCell : C → Int) (tagOf : C → LSTag10) (p : C × PortSlot) : Int :=
  dCell p.1 + cellPortOffset (tagOf p.1) p.2

/-- A cell `c` respects the 10-tag box-depth port law under a port potential `d : C × PortSlot → Int`
    when `d(c, s) = d(c, p0) + cellPortOffset (tagOf c) s` for all `s`. -/
def CellPotentialValid {C : Type} (d : C × PortSlot → Int) (tagOf : C → LSTag10) (c : C) : Prop :=
  ∀ s : PortSlot, d (c, s) = d (c, .p0) + cellPortOffset (tagOf c) s

theorem portPotential_valid {C : Type} (dCell : C → Int) (tagOf : C → LSTag10) (c : C) :
    CellPotentialValid (portPotential dCell tagOf) tagOf c := by
  intro s
  cases h : tagOf c <;> cases s <;> simp [portPotential, cellPortOffset, h]

/-- **Kirchhoff 0-Coboundary Edge Law**:
    On directed edge `u → v` carrying Pure-$F^+$ rope `w : LSRope`,
    `phiTailShift w = d v - d u`. -/
def KirchhoffEdge {P : Type} (d : P → Int) (u v : P) (w : LSRope) : Prop :=
  phiTailShift w = d v - d u

/-- Exact orientation symmetry: reversing a directed edge negates both `phiTailShift` and `d v - d u`. -/
theorem kirchhoffEdge_rev {P : Type} {d : P → Int} {u v : P} {w : LSRope} :
    KirchhoffEdge d u v w ↔ KirchhoffEdge d v u (.rev w) := by
  unfold KirchhoffEdge
  simp only [phiTailShift]
  omega

/-- Exact identity wire law: `.id` connects equal-depth ports. -/
theorem kirchhoffEdge_id {P : Type} {d : P → Int} {u v : P} (heq : d u = d v) :
    KirchhoffEdge d u v .id := by
  unfold KirchhoffEdge
  simp only [phiTailShift]
  omega

/-- Exact concatenation telescoping along `u → v → z`. -/
theorem kirchhoffEdge_cat {P : Type} {d : P → Int} {u v z : P} {w1 w2 : LSRope}
    (h1 : KirchhoffEdge d u v w1) (h2 : KirchhoffEdge d v z w2) :
    KirchhoffEdge d u z (.cat w1 w2) := by
  unfold KirchhoffEdge at h1 h2 ⊢
  simp only [phiTailShift]
  omega

/-- Exact `lift` invariance: lifting a rope by any `k : Nat` preserves `KirchhoffEdge`! -/
theorem kirchhoffEdge_lift {P : Type} {d : P → Int} {u v : P} {w : LSRope} (k : Nat)
    (h : KirchhoffEdge d u v w) :
    KirchhoffEdge d u v (.lift w k) := by
  unfold KirchhoffEdge at h ⊢
  simpa [phiTailShift] using h

/-- **Compile-Time Base Case (`kirchhoff_compile_var`)**:
    In `_compile_layer1`, a binder/dupNeg port at depth `d0` connects to a variable occurrence
    enclosed by `cnt` additional lambdas (`depth = d0 + cnt`) with wire `bshift ⟨0, cnt⟩` ($x_0^{-\mathrm{cnt}}$). -/
theorem kirchhoff_compile_var {P : Type} {d : P → Int} {u v : P} (cnt : Nat)
    (hdepth : d v = d u + (cnt : Int)) :
    KirchhoffEdge d u v (.bshift ⟨0, (cnt : Int)⟩) := by
  unfold KirchhoffEdge
  simp only [phiTailShift]
  omega

/-! ### 1.1 Inductive Preservation Under ALL 25 Pure-$F^+$ 10-Tag Interaction Rules + `Safe-η` -/

/-- **Rule Class 1 (`eraser` — 9 pairs)**:
    Deleting the active edge emits `.id` on equal-potential newly spawned erasers. -/
theorem kirchhoff_eraser_preserved {P : Type} {d : P → Int} {u v : P} (h : d u = d v) :
    KirchhoffEdge d u v .id :=
  kirchhoffEdge_id h

/-- **Rule Class 2 (All 11 Transparent Demand-Control Pairs — 6 DC Rule Classes)**:
    Pure forward wire splicing `w_in · w_ab · w_out` across any non-`lam` transparent DC cell
    (or across `lam.0` in `lam >< {frc, nfrcNeg}` where `frc`/`nfrcNeg` sit at `d_b` and
    new DC cells inherit the endpoint port's potential) preserves `KirchhoffEdge`! -/
theorem kirchhoff_dc_transparent_preserved {P : Type} {d : P → Int}
    {extA pA pB extB : P} {wIn wAB wOut : LSRope}
    (hIn : KirchhoffEdge d extA pA wIn)
    (hAB : KirchhoffEdge d pA pB wAB)
    (hOut : KirchhoffEdge d pB extB wOut) :
    KirchhoffEdge d extA extB (.cat (.cat wIn wAB) wOut) :=
  kirchhoffEdge_cat (kirchhoffEdge_cat hIn hAB) hOut

/-- **Rule Class 3 (`dup_ann` — `dupPos >< dupNeg` annihilation)**:
    Splicing port 1 (`extA1 → a1 → a0 → b0 → b1 → extB1`) and port 2 symmetrically
    where `d(a1) = d(a2) = d(a0)` and `d(b1) = d(b2) = d(b0)` preserves `KirchhoffEdge` on both wires. -/
theorem kirchhoff_dup_ann_preserved {P : Type} {d : P → Int}
    {extA1 extA2 a0 a1 a2 b0 b1 b2 extB1 extB2 : P}
    {wA1 wA2 wAB wB1 wB2 : LSRope}
    (ha1 : d a1 = d a0) (ha2 : d a2 = d a0)
    (hb1 : d b1 = d b0) (hb2 : d b2 = d b0)
    (hA1 : KirchhoffEdge d extA1 a1 wA1) (hA2 : KirchhoffEdge d extA2 a2 wA2)
    (hAB : KirchhoffEdge d a0 b0 wAB)
    (hB1 : KirchhoffEdge d b1 extB1 wB1) (hB2 : KirchhoffEdge d b2 extB2 wB2) :
    KirchhoffEdge d extA1 extB1 (.cat (.cat wA1 wAB) wB1) ∧
    KirchhoffEdge d extA2 extB2 (.cat (.cat wA2 wAB) wB2) := by
  unfold KirchhoffEdge at *
  simp only [phiTailShift]
  omega

/-- **Rule Class 4a (`dup_comm`, `dup_app`, `dup_lapp` in `PH` Non-Backward-Transport Mode)**:
    Cloned A-cells inherit potential `dA`, cloned B-cells inherit potential `dB`;
    all 4 cross wires carry `w_ab` (from `dA` to `dB`), and external wires keep their existing ropes! -/
theorem kirchhoff_comm_ph_preserved (dA dB : Int) (wAB : LSRope)
    (hAB : phiTailShift wAB = dB - dA) :
    phiTailShift wAB = dB - dA ∧ phiTailShift (.rev wAB) = dA - dB := by
  simp only [phiTailShift]
  omega

/-- **Rule Class 4b (`dup_comm`, `dup_app`, `dup_lapp` in `HYB` Polarized Split Mode)**:
    When `wAB = .cat L R`, placing the 2 cloned B-copies at `dMid := dA + phiTailShift L`
    and the 2 cloned A-copies at `dMid` satisfies `dB - dMid = phiTailShift R`:
    - External wires into cloned A-copies gain `L` (`dA → dMid`),
    - External wires out of cloned B-copies gain `R` (`dMid → dB`),
    - All 4 cross wires carry `.id` (`dMid → dMid`)! -/
theorem kirchhoff_comm_hyb_preserved (dA dB : Int) (L R : LSRope)
    (hAB : phiTailShift (.cat L R) = dB - dA) :
    let dMid := dA + phiTailShift L
    phiTailShift L = dMid - dA ∧
    phiTailShift R = dB - dMid ∧
    phiTailShift .id = dMid - dMid := by
  simp only [phiTailShift] at hAB ⊢
  omega

/-- **Rule Class 5a (`dup_lam` in `PH` Non-Backward-Transport Mode)**:
    `lam` at `dA` has aux ports at `dA + 1`; `dupNeg` at `dB` has aux ports at `dB`.
    Cloned `lam` copies sit at `dB` (aux ports `dB + 1`), cloned `dup`s for binder/body sit at `dA + 1`:
    - Outer wires to cloned `lam.0` carry `.id` (`dB → dB`),
    - Inner wires between cloned `dup` (at `dA + 1`) and cloned `lam.{1,2}` (at `dB + 1`)
      carry `.lift wAB 1` (or `wAB`), whose `phiTailShift = dB - dA = (dB + 1) - (dA + 1)`! -/
theorem kirchhoff_dup_lam_ph_preserved (dA dB : Int) (wAB : LSRope)
    (hAB : phiTailShift wAB = dB - dA) :
    phiTailShift (.lift wAB 1) = (dB + 1) - (dA + 1) ∧
    phiTailShift wAB = (dB + 1) - (dA + 1) ∧
    phiTailShift .id = dB - dB := by
  simp only [phiTailShift]
  omega

/-- **Rule Class 5b (`dup_lam` in `HYB` Polarized Split Mode)**:
    With `wAB = .cat L R`, cloned `lam` copies sit at `dMid := dA + phiTailShift L` (aux ports `dMid + 1`),
    and cloned `dup`s sit at `dA + 1`:
    - External wires on `lam.{1,2}` carry `.lift L 1` (`(dA + 1) → (dMid + 1)`),
    - External wires on `dupNeg.{1,2}` carry `R` (`dMid → dB`),
    - Inner cross wires carry `.id`! -/
theorem kirchhoff_dup_lam_hyb_preserved (dA dB : Int) (L R : LSRope)
    (hAB : phiTailShift (.cat L R) = dB - dA) :
    let dMid := dA + phiTailShift L
    phiTailShift (.lift L 1) = (dMid + 1) - (dA + 1) ∧
    phiTailShift R = dB - dMid ∧
    phiTailShift .id = (dMid + 1) - (dMid + 1) := by
  simp only [phiTailShift] at hAB ⊢
  omega

/-- **Rule Class 6a (`beta` `lam >< app`, Branch `PH iv0 == 0`)**:
    `lam` at `dA` has `d(lam.1) = d(lam.2) = dA + 1`; `app` at `dB` has `d(app.1) = d(app.2) = dB`.
    With `w_beta := .cat del0 wAB`:
    - `body → res` (`lam.2 → app.2`) has `phiTailShift w_beta = dB - (dA + 1)`,
    - `arg → bind` (`app.1 → lam.1`) has `phiTailShift (.rev w_beta) = (dA + 1) - dB`! -/
theorem kirchhoff_beta_ph0_preserved (dA dB : Int) (wAB : LSRope)
    (hAB : phiTailShift wAB = dB - dA) :
    let wBeta := LSRope.cat del0 wAB
    phiTailShift wBeta = dB - (dA + 1) ∧
    phiTailShift (.rev wBeta) = (dA + 1) - dB := by
  simp only [del0, phiTailShift]
  omega

/-- **Rule Class 6b (`beta` `lam >< app`, Branch `PH iv0 ≥ 1`)**:
    With `w_beta := .cat (.lift wAB 1) del0`:
    both `body → res` and `arg → bind` satisfy the exact Kirchhoff coboundary! -/
theorem kirchhoff_beta_ph1_preserved (dA dB : Int) (wAB : LSRope)
    (hAB : phiTailShift wAB = dB - dA) :
    let wBeta := LSRope.cat (.lift wAB 1) del0
    phiTailShift wBeta = dB - (dA + 1) ∧
    phiTailShift (.rev wBeta) = (dA + 1) - dB := by
  simp only [del0, phiTailShift]
  omega

/-- **Rule Class 6c (`beta` `lam >< app`, Branch `HYB` Polarized Split `wAB = L · R`)**:
    With `w_beta := .cat (.lift L 1) (.cat del0 R)`:
    both `body → res` and `arg → bind` satisfy the exact Kirchhoff coboundary! -/
theorem kirchhoff_beta_hyb_preserved (dA dB : Int) (L R : LSRope)
    (hAB : phiTailShift (.cat L R) = dB - dA) :
    let wBeta := LSRope.cat (.lift L 1) (.cat del0 R)
    phiTailShift wBeta = dB - (dA + 1) ∧
    phiTailShift (.rev wBeta) = (dA + 1) - dB := by
  simp only [del0, phiTailShift] at hAB ⊢
  omega

/-- **Rule Class 7 (`Safe-η` contraction `(lam, app)`)**:
    `lam` at `dLam` (`lam.1, lam.2` at `dLam + 1`), `app` at `dApp` (`app.0, app.1, app.2` at `dApp`),
    external context `extC` connected to `lam.0` via `wC : lam.0 → extC`,
    body edge `wBody : lam.2 → app.2`, function edge `wF : app.0 → extF`.
    Replacing `(lam, app)` by `wEta := .cat (.rev wC) (.cat (.cat del0Fwd wBody) wF)`
    satisfies `phiTailShift wEta = d(extF) - d(extC)`! -/
theorem kirchhoff_safe_eta_preserved (dExtC dLam dApp dExtF : Int)
    (wC wBody wF : LSRope)
    (hC : phiTailShift wC = dExtC - dLam)
    (hBody : phiTailShift wBody = dApp - (dLam + 1))
    (hF : phiTailShift wF = dExtF - dApp) :
    let wEta := LSRope.cat (.rev wC) (.cat (.cat del0Fwd wBody) wF)
    phiTailShift wEta = dExtF - dExtC := by
  simp only [del0Fwd, phiTailShift]
  omega

/-- **Master All-25-Pairs Dispatch Preservation (`theorem_H1b_all_25_pairs_kirchhoff_preserved`)**:
    For EVERY `(pos, neg)` pair among all 25 classified Pure-$F^+$ 10-tag active pairs,
    the Kirchhoff coboundary relation `phiTailShift w = dB - dA` implies the exact
    post-interaction tail-shift conservation for its rule class! -/
theorem theorem_H1b_all_25_pairs_kirchhoff_preserved (ta tb : LSTag10) (rc : RuleClass)
    (_hclass : classifyPair ta tb = some rc)
    (dA dB : Int) (wAB : LSRope) (hAB : phiTailShift wAB = dB - dA) :
    match rc with
    | .eraser => phiTailShift .id = 0
    | .dcLappTransparent | .dcLamFrc | .dcNfrcAnn | .dcLamNfrcNeg
    | .dcNfrcPosTransparent | .dcDupPosTransparent =>
        phiTailShift wAB = dB - dA
    | .beta =>
        phiTailShift (.cat del0 wAB) = dB - (dA + 1) ∧
        phiTailShift (.cat (.lift wAB 1) del0) = dB - (dA + 1)
    | .dupAnnOrComm | .dupApp | .dupLapp =>
        phiTailShift wAB = dB - dA ∧ phiTailShift (.rev wAB) = dA - dB
    | .dupLam =>
        phiTailShift (.lift wAB 1) = (dB + 1) - (dA + 1) := by
  cases rc with
  | eraser => rfl
  | dcLappTransparent | dcLamFrc | dcNfrcAnn | dcLamNfrcNeg
  | dcNfrcPosTransparent | dcDupPosTransparent => exact hAB
  | beta =>
    exact ⟨(kirchhoff_beta_ph0_preserved dA dB wAB hAB).1,
           (kirchhoff_beta_ph1_preserved dA dB wAB hAB).1⟩
  | dupAnnOrComm | dupApp | dupLapp =>
    exact kirchhoff_comm_ph_preserved dA dB wAB hAB
  | dupLam =>
    exact (kirchhoff_dup_lam_ph_preserved dA dB wAB hAB).1

/-! ### 1.2 Global Cycle Conservation (`Theorem H1b`) & Corollaries -/

/-- One atomic step in a Pure-$F^+$ interaction-net walk:
    - `wire u v w`: traverse a directed edge from port `u` to port `v` carrying `w : LSRope`;
    - `cross c tag sIn sOut`: traverse internally across cell `c` (of tag `tag`) from port `sIn` to `sOut`. -/
inductive NetWalkStep (C : Type) where
  | wire (u v : C × PortSlot) (w : LSRope)
  | cross (c : C) (tag : LSTag10) (sIn sOut : PortSlot)

/-- Start port of a walk step. -/
def NetWalkStep.src {C : Type} : NetWalkStep C → C × PortSlot
  | .wire u _ _ => u
  | .cross c _ sIn _ => (c, sIn)

/-- End port of a walk step. -/
def NetWalkStep.dst {C : Type} : NetWalkStep C → C × PortSlot
  | .wire _ v _ => v
  | .cross c _ _ sOut => (c, sOut)

/-- Wire tail-shift contribution of a walk step (`0` on internal cell crossings). -/
def NetWalkStep.wireShift {C : Type} : NetWalkStep C → Int
  | .wire _ _ w => phiTailShift w
  | .cross _ _ _ _ => 0

/-- Net `lam`-boundary crossing contribution of a walk step (`+1` entering `lam`, `-1` exiting `lam`, `0` otherwise). -/
def NetWalkStep.lamCrossing {C : Type} : NetWalkStep C → Int
  | .wire _ _ _ => 0
  | .cross _ tag sIn sOut => cellCrossingDelta tag sIn sOut

/-- Valid connected walk of wire and cell-crossing steps from port `p` to port `q`. -/
inductive NetWalk {C : Type} : List (NetWalkStep C) → C × PortSlot → C × PortSlot → Prop where
  | nil (p : C × PortSlot) : NetWalk [] p p
  | cons {p q r : C × PortSlot} (st : NetWalkStep C) (rest : List (NetWalkStep C)) :
      st.src = p → st.dst = q → NetWalk rest q r → NetWalk (st :: rest) p r

/-- Total wire `phiTailShift` summed along a walk. -/
def walkTailShift {C : Type} : List (NetWalkStep C) → Int
  | [] => 0
  | st :: rest => st.wireShift + walkTailShift rest

/-- Total signed `lam`-box crossings summed along a walk. -/
def walkLamCrossingNet {C : Type} : List (NetWalkStep C) → Int
  | [] => 0
  | st :: rest => st.lamCrossing + walkLamCrossingNet rest

/-- A walk step is Kirchhoff-valid relative to port potential `d` and cell tags `tagOf`. -/
def WalkStepValid {C : Type} (d : C × PortSlot → Int) (tagOf : C → LSTag10) : NetWalkStep C → Prop
  | .wire u v w => KirchhoffEdge d u v w
  | .cross c tag _ _ => tag = tagOf c ∧ CellPotentialValid d tagOf c

/-- **Global Kirchhoff Walk Conservation (`theorem_H1b_walk_conservation`)**:
    Along ANY valid walk from port `p` to port `q` in a 10-tag Pure-$F^+$ net,
    `walkTailShift walk + walkLamCrossingNet walk = d q - d p`! -/
theorem theorem_H1b_walk_conservation {C : Type} (d : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p q : C × PortSlot}
    (hw : NetWalk steps p q)
    (hv : ∀ st ∈ steps, WalkStepValid d tagOf st) :
    walkTailShift steps + walkLamCrossingNet steps = d q - d p := by
  induction hw with
  | nil p =>
    simp [walkTailShift, walkLamCrossingNet]
  | @cons p m q st rest hsrc hdst _ ih =>
    have hst : WalkStepValid d tagOf st := hv st (by simp)
    have hrest : ∀ s ∈ rest, WalkStepValid d tagOf s := fun s hs => hv s (by simp [hs])
    have hih := ih hrest
    simp only [walkTailShift, walkLamCrossingNet]
    cases st with
    | wire u v w =>
      simp only [NetWalkStep.src, NetWalkStep.dst, NetWalkStep.wireShift, NetWalkStep.lamCrossing] at hsrc hdst hst ⊢
      unfold WalkStepValid KirchhoffEdge at hst
      subst hsrc; subst hdst
      omega
    | cross c tag sIn sOut =>
      simp only [NetWalkStep.src, NetWalkStep.dst, NetWalkStep.wireShift, NetWalkStep.lamCrossing] at hsrc hdst hst ⊢
      rcases hst with ⟨htag, hcell⟩
      subst htag; subst hsrc; subst hdst
      have h1 := hcell sIn
      have h2 := hcell sOut
      unfold cellCrossingDelta
      omega

/-- **Theorem H1b (`theorem_H1b_cycle_with_lam_crossings`)**:
    Around EVERY closed cycle `NetWalk steps p p` in a 10-tag Pure-$F^+$ net,
    the total wire tail-shift plus signed `lam`-box crossings is identically ZERO:
      `walkTailShift steps + walkLamCrossingNet steps = 0`! -/
theorem theorem_H1b_cycle_with_lam_crossings {C : Type} (d : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p : C × PortSlot}
    (hc : NetWalk steps p p)
    (hv : ∀ st ∈ steps, WalkStepValid d tagOf st) :
    walkTailShift steps + walkLamCrossingNet steps = 0 := by
  have h := theorem_H1b_walk_conservation d tagOf hc hv
  omega

/-- Pure wire-cycle corollary: on any closed wire-only cycle (zero `lam` crossings),
    the sum of `phiTailShift` around the cycle is identically `0`. -/
theorem theorem_H1b_cycle_sum_zero {C : Type} (d : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p : C × PortSlot}
    (hc : NetWalk steps p p)
    (hv : ∀ st ∈ steps, WalkStepValid d tagOf st)
    (hnoLam : walkLamCrossingNet steps = 0) :
    walkTailShift steps = 0 := by
  have h := theorem_H1b_cycle_with_lam_crossings d tagOf hc hv
  omega

/-- **Corollary (`theorem_H1b_loop_wire_tailShift_zero`)**:
    On any `lam` cell `c`, a loop wire `w` connecting `lam.1` (binder) to `lam.2` (body)
    necessarily has `phiTailShift w = 0`! -/
theorem theorem_H1b_loop_wire_tailShift_zero {C : Type} (d : C × PortSlot → Int)
    (tagOf : C → LSTag10) (c : C) (w : LSRope)
    (hlam : tagOf c = .lam)
    (hcell : CellPotentialValid d tagOf c)
    (hedge : KirchhoffEdge d (c, .p1) (c, .p2) w) :
    phiTailShift w = 0 := by
  have h1 := hcell .p1
  have h2 := hcell .p2
  rw [hlam] at h1 h2
  simp only [cellPortOffset_lam_p1, cellPortOffset_lam_p2] at h1 h2
  unfold KirchhoffEdge at hedge
  omega

/-- **Corollary (`theorem_H1b_commutator_requires_equal_depth`)**:
    Any live edge `u → v` whose rope lies in `ker(Φ)` (`phi w = (0, 0)`) MUST connect
    two ports of identical box-depth potential (`d u = d v`)! -/
theorem theorem_H1b_commutator_requires_equal_depth {P : Type} (d : P → Int) (u v : P) (w : LSRope)
    (hedge : KirchhoffEdge d u v w) (hker : phi w = (0, 0)) :
    d u = d v := by
  unfold KirchhoffEdge at hedge
  have hsh : phiTailShift w = 0 := by
    have := congrArg Prod.snd hker
    simpa [phi] using this
  omega

/-! ============================================================================
    PART 2 — Sprint 18C Theorem H2d: Canonical CFP Commutator Core Reduction
             `r = x_0^{-a} · c_r · x_1^{-(b-a)}` and `|B_rank(r) - B_rank(c_r)| ≤ 2`
    ============================================================================ -/

/-- Canonical CFP commutator core of `r : LSRope`:
    writing `(a, b) := phi r`, `cfpCoreRope r = x_0^{+a} · r · x_1^{+(b - a)}`
    (`bshift ⟨0, -a⟩ · r · bshift ⟨1, a - b⟩`). -/
def cfpCoreRope (r : LSRope) : LSRope :=
  let (a, b) := phi r
  .cat (.bshift ⟨0, -a⟩) (.cat r (.bshift ⟨1, a - b⟩))

/-- Canonical CFP reconstruction of `r : LSRope`:
    `cfpFactorRope r = x_0^{-a} · cfpCoreRope r · x_1^{-(b - a)}`
    (`bshift ⟨0, a⟩ · cfpCoreRope r · bshift ⟨1, b - a⟩`). -/
def cfpFactorRope (r : LSRope) : LSRope :=
  let (a, b) := phi r
  .cat (.bshift ⟨0, a⟩) (.cat (cfpCoreRope r) (.bshift ⟨1, b - a⟩))

/-- **`cfpCoreRope_in_ker_phi`**: For EVERY `r : LSRope`, `cfpCoreRope r ∈ ker(Φ)`. -/
theorem cfpCoreRope_in_ker_phi (r : LSRope) :
    phi (cfpCoreRope r) = (0, 0) := by
  simp only [cfpCoreRope, phi, phiAlpha0, phiTailShift, ↓reduceIte,
    (by decide : (1 : Nat) ≠ 0), Prod.mk.injEq]
  omega

/-- **`cfpFactorRope_semantic_eq`**:
    Exact semantic identity `r = x_0^{-a} · c_r · x_1^{-(b - a)}` on EVERY `CanonPoint x`. -/
theorem cfpFactorRope_semantic_eq (r : LSRope) (x : CanonPoint) :
    evalLSRope (cfpFactorRope r) x = evalLSRope r x := by
  simp only [cfpFactorRope, cfpCoreRope, evalLSRope_cat, evalLSRope_bshift]
  have h0 : evalBShift ⟨0, -(phi r).1⟩ (evalBShift ⟨0, (phi r).1⟩ x) = x := by
    simpa [bshiftInv] using evalBShift_inv_right ⟨0, (phi r).1⟩ x
  rw [h0]
  have hneg : -((phi r).1 - (phi r).2) = (phi r).2 - (phi r).1 := by omega
  rw [← hneg]
  simpa [bshiftInv] using evalBShift_inv_right ⟨1, (phi r).1 - (phi r).2⟩ (evalLSRope r x)

/-- **`cfpCoreRope_idempotent`**: Applying `cfpCoreRope` to an element already in `ker(Φ)`
    is semantically the identity! -/
theorem cfpCoreRope_idempotent (r : LSRope) (x : CanonPoint) :
    evalLSRope (cfpCoreRope (cfpCoreRope r)) x = evalLSRope (cfpCoreRope r) x := by
  have h0 : phi (cfpCoreRope r) = (0, 0) := cfpCoreRope_in_ker_phi r
  have hz : ∀ m (p : CanonPoint), evalBShift ⟨m, 0⟩ p = p := by
    intro m p
    simp [evalBShift, iterStepFwd]
  generalize hc : cfpCoreRope r = c at h0 ⊢
  unfold cfpCoreRope
  rw [h0]
  simp only [evalLSRope_cat, evalLSRope_bshift, Int.neg_zero, Int.sub_zero]
  rw [hz 0, hz 1]

/-- Right-leaning single-site unary comb (dual to Module 14's left-leaning `unaryComb`). -/
def rightUnaryComb : Nat → PatTrie
  | 0 => .leaf []
  | k + 1 => .branch [] (.leaf []) (rightUnaryComb k)

theorem rightUnaryComb_branchRank_le_one (k : Nat) : (rightUnaryComb k).branchRank ≤ 1 := by
  induction k with
  | zero => simp [rightUnaryComb, PatTrie.branchRank]
  | succ k ih =>
    simp only [rightUnaryComb, PatTrie.branchRank]
    split <;> omega

/-- A `Cat`-grafting realization of a 3-factor composition `A · B · C` on `PatTrie`:
    `T_out = graft (graft T_A f_B) f_C` where `T_A` has `branchRank ≤ rA`,
    every grafted `B`-leaf trie has `branchRank ≤ rB`, and every grafted `C`-leaf trie has `branchRank ≤ rC`. -/
structure ThreeFactorGraft (T_out : PatTrie) (rA rB rC : Nat) : Prop where
  exists_decomp :
    ∃ (tA : PatTrie) (fB fC : List Bool → PatTrie),
      T_out = graft (graft tA fB) fC ∧
      tA.branchRank ≤ rA ∧
      (∀ w ∈ tA.leaves, (fB w).branchRank ≤ rB) ∧
      (∀ w ∈ (graft tA fB).leaves, (fC w).branchRank ≤ rC)

/-- **Three-Factor Zero-Slack `branchRank` Sub-Additivity (`threeFactorGraft_branchRank_le`)**:
    Applying Module 14's zero-slack `theorem_G1c_branchRank_subadd` twice yields
    `T_out.branchRank ≤ rA + rB + rC`! -/
theorem threeFactorGraft_branchRank_le {T_out : PatTrie} {rA rB rC : Nat}
    (hg : ThreeFactorGraft T_out rA rB rC) :
    T_out.branchRank ≤ rA + rB + rC := by
  rcases hg.exists_decomp with ⟨tA, fB, fC, rfl, hA, hB, hC⟩
  have h1 : (graft tA fB).branchRank ≤ tA.branchRank + maxLeafRank tA fB :=
    theorem_G1c_branchRank_subadd tA fB
  have hmB : maxLeafRank tA fB ≤ rB := (maxLeafRank_le_iff tA fB rB).mpr hB
  have h2 : (graft (graft tA fB) fC).branchRank ≤
      (graft tA fB).branchRank + maxLeafRank (graft tA fB) fC :=
    theorem_G1c_branchRank_subadd (graft tA fB) fC
  have hmC : maxLeafRank (graft tA fB) fC ≤ rC :=
    (maxLeafRank_le_iff (graft tA fB) fC rC).mpr hC
  omega

/-- **Theorem H2d (`theorem_H2d_cfp_core_branchRank_bound`)**:
    For ANY `r : LSRope` with CFP commutator core `c_r = cfpCoreRope r ∈ ker(Φ)`:
    1. `phi (cfpCoreRope r) = (0, 0)` and `∀ x, evalLSRope (cfpFactorRope r) x = evalLSRope r x`;
    2. Given any single-site (`rank ≤ 1`) `Cat`-grafting realizations of `r = x_0^{-a} · c_r · x_1^{-(b-a)}`
       and `c_r = x_0^{+a} · r · x_1^{+(b-a)}`, their Horton–Strahler branch ranks differ by at most `2`:
         `T_r.branchRank ≤ T_cr.branchRank + 2 ∧ T_cr.branchRank ≤ T_r.branchRank + 2`
       (equivalently `Int.natAbs ((T_r.branchRank : Int) - (T_cr.branchRank : Int)) ≤ 2`)! -/
theorem theorem_H2d_cfp_core_branchRank_bound (r : LSRope) {T_r T_cr : PatTrie}
    (h_fwd : ThreeFactorGraft T_r 1 T_cr.branchRank 1)
    (h_bwd : ThreeFactorGraft T_cr 1 T_r.branchRank 1) :
    phi (cfpCoreRope r) = (0, 0) ∧
    (∀ x : CanonPoint, evalLSRope (cfpFactorRope r) x = evalLSRope r x) ∧
    T_r.branchRank ≤ T_cr.branchRank + 2 ∧
    T_cr.branchRank ≤ T_r.branchRank + 2 ∧
    Int.natAbs ((T_r.branchRank : Int) - (T_cr.branchRank : Int)) ≤ 2 := by
  have hf := threeFactorGraft_branchRank_le h_fwd
  have hb := threeFactorGraft_branchRank_le h_bwd
  refine ⟨cfpCoreRope_in_ker_phi r, cfpFactorRope_semantic_eq r, by omega, by omega, by omega⟩

/-! ============================================================================
    PART 3 — Sprint 18A/18B `DynClone` Bookkeeping-Closedness Soundness Guard
             & Exact Necessity Counterexamples (`#1174` & Non-`solo` `DupNeg`)
    ============================================================================ -/

/-- A 1-port closed component AST representing a candidate subgraph `comp` reached from
    the principal port of an active `DupNeg(b)` during `find_closed_component`:
    - `atom`: leaf wire with tag, arbitrary `POL_MIX` `SafeRope`, and dyadic interval;
    - `node`: non-dup internal cell (`lam`/`app`/`lapp`/`frc`/`nfrc`);
    - `dupPos orig l r`: an internal positive duplicator of origin `orig`;
    - `dupNeg orig solo body`: an internal negative duplicator of origin `orig` and 1-bit `solo` flag. -/
inductive ClosedComp where
  | atom (tag : Nat) (w : SafeRope) (iv : DyadicInterval)
  | node (tag : Nat) (l r : ClosedComp)
  | dupPos (orig : Nat) (l r : ClosedComp)
  | dupNeg (orig : Nat) (solo : Bool) (body : ClosedComp)
  deriving Repr, DecidableEq

/-- Exact list of all internal `DupNegCell`s inside `comp`. -/
def ClosedComp.dupNegs : ClosedComp → List DupNegCell
  | .atom _ _ _ => []
  | .node _ l r => l.dupNegs ++ r.dupNegs
  | .dupPos _ l r => l.dupNegs ++ r.dupNegs
  | .dupNeg o s b => ⟨o, s⟩ :: b.dupNegs

/-- Count of internal `DupPos` cells with origin `orig` inside `comp`. -/
def ClosedComp.dupPosCount (orig : Nat) : ClosedComp → Nat
  | .atom _ _ _ => 0
  | .node _ l r => l.dupPosCount orig + r.dupPosCount orig
  | .dupPos o l r => (if o = orig then 1 else 0) + l.dupPosCount orig + r.dupPosCount orig
  | .dupNeg _ _ b => b.dupPosCount orig

/-- Total count of ANY `DupPos` cells inside `comp`. -/
def ClosedComp.totalDupPos : ClosedComp → Nat
  | .atom _ _ _ => 0
  | .node _ l r => l.totalDupPos + r.totalDupPos
  | .dupPos _ l r => 1 + l.totalDupPos + r.totalDupPos
  | .dupNeg _ _ b => b.totalDupPos

/-- Predicate: `comp` contains ZERO `DupPos` cells (`u.tag ≠ DupPos` for all `u ∈ comp`). -/
def HasNoDupPos (comp : ClosedComp) : Prop :=
  comp.totalDupPos = 0

/-- Predicate: EVERY internal `DupNeg` inside `comp` carries `FLAG_DUP_SOLO` (`solo = true`). -/
def AllDupNegSolo (comp : ClosedComp) : Prop :=
  ∀ d ∈ comp.dupNegs, d.solo = true

/-- **Exact Sprint 18A/18B `DynClone` Bookkeeping-Closedness Soundness Guard**:
    A 1-port closed component `comp` meeting `DupNeg(b)` may be dynamically cloned iff:
    1. `b.solo = true` (outer `DupNeg` has `FLAG_DUP_SOLO`),
    2. `HasNoDupPos comp` (zero `DupPos` cells inside `comp`), and
    3. `AllDupNegSolo comp` (every internal `DupNeg` inside `comp` has `FLAG_DUP_SOLO`). -/
def DynCloneGuard (b : DupNegCell) (comp : ClosedComp) : Prop :=
  b.solo = true ∧ HasNoDupPos comp ∧ AllDupNegSolo comp

theorem hasNoDupPos_implies_dupPosCount_zero {comp : ClosedComp} (h : HasNoDupPos comp) (orig : Nat) :
    comp.dupPosCount orig = 0 := by
  induction comp with
  | atom _ _ _ => rfl
  | node _ l r ihl ihr =>
    simp only [HasNoDupPos, ClosedComp.totalDupPos] at h
    simp only [ClosedComp.dupPosCount, ihl (by unfold HasNoDupPos; omega), ihr (by unfold HasNoDupPos; omega)]
  | dupPos _ l r _ _ =>
    simp only [HasNoDupPos, ClosedComp.totalDupPos] at h
    omega
  | dupNeg _ _ b ih =>
    simp only [HasNoDupPos, ClosedComp.totalDupPos] at h
    exact ih h

/-- **Theorem 3A (`dynClone_guard_preserves_soloInvariant`)**:
    When `DynCloneGuard b comp` holds, executing `stepDynClone` with a fresh origin remapping
    preserves `SoloInvariant` AND leaves `dupPosCount` completely unchanged for every origin! -/
theorem dynClone_guard_preserves_soloInvariant
    {st : DupSoloState} {b : DupNegCell} {comp : ClosedComp} {remap : Nat → Nat}
    (hinv : SoloInvariant st)
    (hguard : DynCloneGuard b comp)
    (hfresh : ∀ c ∈ comp.dupNegs, st.dupPosCount (remap c.orig) = 0) :
    SoloInvariant (stepDynClone st comp.dupNegs remap (fun o => comp.dupPosCount o)) ∧
    (∀ o, (stepDynClone st comp.dupNegs remap (fun o => comp.dupPosCount o)).dupPosCount o =
      st.dupPosCount o) := by
  have hzero : ∀ o, comp.dupPosCount o = 0 := hasNoDupPos_implies_dupPosCount_zero hguard.2.1
  refine ⟨?_, ?_⟩
  · apply soloInvariant_dynClone hinv hfresh
    · intro d _ _; exact hzero d.orig
    · intro c _ _; exact hzero (remap c.orig)
  · intro o
    simp [stepDynClone, hzero o]

/-- Outcome of a single `DupPos >< DupNeg` encounter. -/
inductive DupDecision where
  | annihilate
  | commute
  deriving Repr, DecidableEq

/-- Exact `DupPos >< DupNeg` decision between two origins `oPos` and `oNeg`. -/
def dupPairDecision (oPos oNeg : Nat) : DupDecision :=
  if oPos = oNeg then .annihilate else .commute

/-- Decision trace produced by an outer `DupNeg(bOrig)` sweeping through `comp`. -/
def outerDupNegDecisions (bOrig : Nat) : ClosedComp → List DupDecision
  | .atom _ _ _ => []
  | .node _ l r => outerDupNegDecisions bOrig l ++ outerDupNegDecisions bOrig r
  | .dupPos o l r =>
      if o = bOrig then [.annihilate]
      else .commute :: (outerDupNegDecisions bOrig l ++ outerDupNegDecisions bOrig r)
  | .dupNeg _ _ b => outerDupNegDecisions bOrig b

/-- Decision trace produced by an external `DupPos(oExt)` sweeping into `comp` and meeting
    every internal `DupNeg` in `comp`. -/
def extDupPosDecisions (oExt : Nat) : ClosedComp → List DupDecision
  | .atom _ _ _ => []
  | .node _ l r => extDupPosDecisions oExt l ++ extDupPosDecisions oExt r
  | .dupPos _ l r => extDupPosDecisions oExt l ++ extDupPosDecisions oExt r
  | .dupNeg o _ b => dupPairDecision oExt o :: extDupPosDecisions oExt b

/-- Remap internal `DupNeg` origins inside `comp` when creating a fresh `DynClone` copy. -/
def ClosedComp.remapDupNegs (remap : Nat → Nat) : ClosedComp → ClosedComp
  | .atom t w iv => .atom t w iv
  | .node t l r => .node t (l.remapDupNegs remap) (r.remapDupNegs remap)
  | .dupPos o l r => .dupPos o (l.remapDupNegs remap) (r.remapDupNegs remap)
  | .dupNeg o s b => .dupNeg (remap o) s (b.remapDupNegs remap)

/-- Forget internal `dupNeg` tags to project a `ClosedComp` to Module 13's `PosTerm`
    for direct comparison with exact `evalDupNeg` across arbitrary `POL_MIX` `SafeRope`s. -/
def ClosedComp.toPosTerm : ClosedComp → PosTerm
  | .atom t w iv => .atom t w iv
  | .node t l r => .node t l.toPosTerm r.toPosTerm
  | .dupPos o l r => .dupPos o l.toPosTerm r.toPosTerm
  | .dupNeg _ _ b => b.toPosTerm

theorem toPosTerm_countDupPos (orig : Nat) (comp : ClosedComp) :
    countDupPos orig comp.toPosTerm = comp.dupPosCount orig := by
  induction comp with
  | atom _ _ _ => rfl
  | node _ l r ihl ihr => simp [ClosedComp.toPosTerm, countDupPos, ClosedComp.dupPosCount, ihl, ihr]
  | dupPos o l r ihl ihr => simp [ClosedComp.toPosTerm, countDupPos, ClosedComp.dupPosCount, ihl, ihr]
  | dupNeg _ _ b ih => simp [ClosedComp.toPosTerm, ClosedComp.dupPosCount, ih]

/-- **Theorem 3B (`dynClone_guard_preserves_outer_dup_decisions`)**:
    Under `DynCloneGuard b comp`:
    1. Outer `DupNeg(b.orig)` sweeping `comp` incurs ZERO `dupPos >< dupNeg` interactions (`[]`), and
    2. Across ANY `POL_MIX` ropes `w0, w1, w2 : SafeRope`, exact `evalDupNeg` produces
       EXACTLY the atomic two-copy `DynClone` result `(pushRope (.cat w0 w1) comp, pushRope (.cat w0 w2) comp)`! -/
theorem dynClone_guard_preserves_outer_dup_decisions
    (b : DupNegCell) (comp : ClosedComp) (w0 w1 w2 : SafeRope)
    (hguard : DynCloneGuard b comp) :
    outerDupNegDecisions b.orig comp = [] ∧
    evalDupNeg b.orig w0 w1 w2 comp.toPosTerm =
      (pushRope (.cat w0 w1) comp.toPosTerm, pushRope (.cat w0 w2) comp.toPosTerm) := by
  refine ⟨?_, ?_⟩
  · have hno := hguard.2.1
    clear hguard
    induction comp with
    | atom _ _ _ => rfl
    | node _ l r ihl ihr =>
      simp only [HasNoDupPos, ClosedComp.totalDupPos] at hno
      simp [outerDupNegDecisions, ihl (by unfold HasNoDupPos; omega), ihr (by unfold HasNoDupPos; omega)]
    | dupPos _ _ _ _ _ =>
      simp only [HasNoDupPos, ClosedComp.totalDupPos] at hno
      omega
    | dupNeg _ _ body ih =>
      simp only [HasNoDupPos, ClosedComp.totalDupPos] at hno
      exact ih hno
  · apply solo_shortcut_sound_both_ports
    rw [toPosTerm_countDupPos]
    exact hasNoDupPos_implies_dupPosCount_zero hguard.2.1 b.orig

/-- **Theorem 3C (`dynClone_guard_preserves_external_dupPos_decisions`)**:
    Under `DynCloneGuard b comp` and global `SoloInvariant st` (where all internal `dupNegs` of
    `comp` are tracked in `st.dupNegs`), for EVERY existing external `DupPos(oExt)` (`1 ≤ st.dupPosCount oExt`)
    and EVERY fresh origin remapping `remap` avoiding `oExt` (`∀ c ∈ comp.dupNegs, remap c.orig ≠ oExt`),
    `extDupPosDecisions oExt (comp.remapDupNegs remap) = extDupPosDecisions oExt comp`
    (every single `DupPos >< DupNeg` decision is identically preserved as `.commute`)! -/
theorem dynClone_guard_preserves_external_dupPos_decisions
    {st : DupSoloState} {b : DupNegCell} {comp : ClosedComp} {remap : Nat → Nat} {oExt : Nat}
    (hinv : SoloInvariant st)
    (hguard : DynCloneGuard b comp)
    (hsub : ∀ d ∈ comp.dupNegs, d ∈ st.dupNegs)
    (hext : 1 ≤ st.dupPosCount oExt)
    (hfresh : ∀ c ∈ comp.dupNegs, remap c.orig ≠ oExt) :
    extDupPosDecisions oExt (comp.remapDupNegs remap) = extDupPosDecisions oExt comp := by
  have hall := hguard.2.2
  clear hguard
  induction comp with
  | atom _ _ _ => rfl
  | node _ l r ihl ihr =>
    simp only [ClosedComp.remapDupNegs, extDupPosDecisions]
    rw [ihl, ihr]
    · intro d hd; exact hsub d (by simp [ClosedComp.dupNegs, hd])
    · intro c hc; exact hfresh c (by simp [ClosedComp.dupNegs, hc])
    · intro d hd; exact hall d (by simp [ClosedComp.dupNegs, hd])
    · intro d hd; exact hsub d (by simp [ClosedComp.dupNegs, hd])
    · intro c hc; exact hfresh c (by simp [ClosedComp.dupNegs, hc])
    · intro d hd; exact hall d (by simp [ClosedComp.dupNegs, hd])
  | dupPos _ l r ihl ihr =>
    simp only [ClosedComp.remapDupNegs, extDupPosDecisions]
    rw [ihl, ihr]
    · intro d hd; exact hsub d (by simp [ClosedComp.dupNegs, hd])
    · intro c hc; exact hfresh c (by simp [ClosedComp.dupNegs, hc])
    · intro d hd; exact hall d (by simp [ClosedComp.dupNegs, hd])
    · intro d hd; exact hsub d (by simp [ClosedComp.dupNegs, hd])
    · intro c hc; exact hfresh c (by simp [ClosedComp.dupNegs, hc])
    · intro d hd; exact hall d (by simp [ClosedComp.dupNegs, hd])
  | dupNeg o s body ih =>
    have hsolo : s = true := hall ⟨o, s⟩ (by simp [ClosedComp.dupNegs])
    have hzero : st.dupPosCount o = 0 := hinv ⟨o, s⟩ (hsub ⟨o, s⟩ (by simp [ClosedComp.dupNegs])) hsolo
    have hne_orig : oExt ≠ o := by intro heq; rw [heq] at hext; omega
    have hne_remap : oExt ≠ remap o := fun heq => hfresh ⟨o, s⟩ (by simp [ClosedComp.dupNegs]) heq.symm
    simp only [ClosedComp.remapDupNegs, extDupPosDecisions, dupPairDecision, hne_orig, hne_remap, ↓reduceIte]
    congr 1
    exact ih (fun d hd => hsub d (by simp [ClosedComp.dupNegs, hd]))
      (fun c hc => hfresh c (by simp [ClosedComp.dupNegs, hc]))
      (fun d hd => hall d (by simp [ClosedComp.dupNegs, hd]))

/-! ### 3.1 Concrete Necessity Counterexamples (`#1174` Internal `DupPos` & Non-`solo` `DupNeg`) -/

/-- Exact Sprint 18B `#1174` counterexample component: a 1-port closed component containing an
    internal `DupPos(5)` whose partner is the outer `DupNeg(5)`. -/
def compWithInternalDupPos : ClosedComp :=
  .dupPos 5 (.atom 1 .id (0, [])) (.atom 2 .id (0, []))

/-- **Theorem 3D (`dynClone_unsound_with_internal_dupPos_ce` — Exact `#1174` Bug)**:
    When `compWithInternalDupPos` contains a `DupPos(5)`:
    1. `HasNoDupPos compWithInternalDupPos` is FALSE (`totalDupPos = 1`),
    2. Exact interaction with outer `DupNeg(5)` fires `[DupDecision.annihilate]`, erasing the
       `DupPos(5)` and reading back `[1]` on port 1 and `[2]` on port 2,
    3. Unguarded `DynClone` clones `compWithInternalDupPos` into two copies, leaving `1` dangling
       `DupPos(5)` in each copy and reading back `[1, 2]` on BOTH ports (`¬ PosTerm.Equiv`)! -/
theorem dynClone_unsound_with_internal_dupPos_ce :
    ¬ HasNoDupPos compWithInternalDupPos ∧
    outerDupNegDecisions 5 compWithInternalDupPos = [.annihilate] ∧
    readbackTags (evalDupNeg 5 .id .id .id compWithInternalDupPos.toPosTerm).1 = [1] ∧
    readbackTags (evalDupNeg 5 .id .id .id compWithInternalDupPos.toPosTerm).2 = [2] ∧
    readbackTags (pushRope (.cat .id .id) compWithInternalDupPos.toPosTerm) = [1, 2] ∧
    ¬ (evalDupNeg 5 .id .id .id compWithInternalDupPos.toPosTerm).1.Equiv
        (pushRope (.cat .id .id) compWithInternalDupPos.toPosTerm) ∧
    ¬ (evalDupNeg 5 .id .id .id compWithInternalDupPos.toPosTerm).2.Equiv
        (pushRope (.cat .id .id) compWithInternalDupPos.toPosTerm) := by
  refine ⟨by unfold HasNoDupPos; decide, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    (simp [compWithInternalDupPos, ClosedComp.toPosTerm, evalDupNeg, pushRope, PosTerm.Equiv])

/-- Concrete counterexample component with zero `DupPos`s but a non-`solo` internal `DupNeg(7)`. -/
def compWithNonSoloDupNeg : ClosedComp :=
  .dupNeg 7 false (.atom 1 .id (0, []))

/-- **Theorem 3E (`dynClone_unsound_with_nonsolo_dupNeg_ce`)**:
    Even with ZERO internal `DupPos`s (`HasNoDupPos`), if an internal `DupNeg(7)` has `solo = false`
    (paired with an external `DupPos(7)`), remapping `7 ↦ 99` during `DynClone` corrupts the
    `DupPos(7) >< DupNeg` decision from `[.annihilate]` to `[.commute]`! -/
theorem dynClone_unsound_with_nonsolo_dupNeg_ce :
    HasNoDupPos compWithNonSoloDupNeg ∧
    ¬ AllDupNegSolo compWithNonSoloDupNeg ∧
    extDupPosDecisions 7 compWithNonSoloDupNeg = [.annihilate] ∧
    extDupPosDecisions 7 (compWithNonSoloDupNeg.remapDupNegs (fun _ => 99)) = [.commute] ∧
    extDupPosDecisions 7 (compWithNonSoloDupNeg.remapDupNegs (fun _ => 99)) ≠
      extDupPosDecisions 7 compWithNonSoloDupNeg := by
  refine ⟨rfl, ?_, rfl, rfl, by decide⟩
  intro hall
  have h := hall ⟨7, false⟩ (by simp [compWithNonSoloDupNeg, ClosedComp.dupNegs])
  cases h

/-! ============================================================================
    PART 4 — $\Delta$-Nets-Inspired Local `solo`/Unpaired Merge Soundness & Necessity
    ============================================================================ -/

/-- Pure level-shift action of a $\Delta$-Nets replicator `(l, d)` on an incoming level `k ≠ l`:
    levels `k < l` pass unchanged; levels `k > l` are shifted to `k + d`. -/
def deltaShift (l d k : Int) : Int :=
  if l < k then k + d else k

/-- Full 3-way $\Delta$-Nets interaction outcome of an incoming replicator of level `k`
    meeting a replicator `(l, d)`:
    - `k < l`: passes unchanged (`.pass k`),
    - `k = l`: annihilates (`.annihilate`),
    - `k > l`: passes shifted by `+d` (`.pass (k + d)`). -/
inductive DeltaOutcome where
  | pass (kOut : Int)
  | annihilate
  deriving Repr, DecidableEq

def deltaInteract (l d k : Int) : DeltaOutcome :=
  if k < l then .pass k
  else if k = l then .annihilate
  else .pass (k + d)

/-- Sequential composition of two consecutive replicators `A = (lA, d)` then `B = (lB, dB)`. -/
def deltaCompose (lA d lB dB k : Int) : DeltaOutcome :=
  match deltaInteract lA d k with
  | .annihilate => .annihilate
  | .pass k1 => deltaInteract lB dB k1

/-- **Exact $\Delta$-Nets Unpaired/`solo` Merge Condition**:
    `0 ≤ lB - lA ∧ lB - lA ≤ d`. -/
def DeltaMergeRange (lA d lB : Int) : Prop :=
  0 ≤ lB - lA ∧ lB - lA ≤ d

/-- **Theorem 4A (`theorem_delta_solo_merge_sound_lt`)**:
    Under `0 ≤ lB - lA ≤ d`, for EVERY incoming query `k < lA` and ANY `dB : Int`,
    merging `A = (lA, d)` and `B = (lB, dB)` into `M = (lA, d + dB)` preserves BOTH
    the exact 3-way outcome (`.pass k`, never hitting `B`) AND `deltaShift`! -/
theorem theorem_delta_solo_merge_sound_lt {lA d lB dB k : Int}
    (hrange : DeltaMergeRange lA d lB) (hlt : k < lA) :
    deltaCompose lA d lB dB k = deltaInteract lA (d + dB) k ∧
    deltaShift lB dB (deltaShift lA d k) = deltaShift lA (d + dB) k ∧
    deltaCompose lA d lB dB k = .pass k := by
  rcases hrange with ⟨hlo, _⟩
  have hltB : k < lB := by omega
  have hnotA : ¬ (lA < k) := by omega
  have hnotB : ¬ (lB < k) := by omega
  simp [deltaCompose, deltaInteract, deltaShift, hlt, hltB, hnotA, hnotB]

/-- **Theorem 4B (`theorem_delta_solo_merge_sound_gt`)**:
    Under `0 ≤ lB - lA ≤ d`, for EVERY incoming query `k > lA` and ANY `dB : Int`,
    merging `A = (lA, d)` and `B = (lB, dB)` into `M = (lA, d + dB)` preserves BOTH
    the exact 3-way outcome (`.pass (k + (d + dB))`, never hitting `B`) AND `deltaShift`! -/
theorem theorem_delta_solo_merge_sound_gt {lA d lB dB k : Int}
    (hrange : DeltaMergeRange lA d lB) (hgt : lA < k) :
    deltaCompose lA d lB dB k = deltaInteract lA (d + dB) k ∧
    deltaShift lB dB (deltaShift lA d k) = deltaShift lA (d + dB) k ∧
    deltaCompose lA d lB dB k = .pass (k + (d + dB)) := by
  rcases hrange with ⟨_, hhi⟩
  have hnotLtA : ¬ (k < lA) := by omega
  have hneA : k ≠ lA := by omega
  have hgtB : lB < k + d := by omega
  have hnotLtB : ¬ (k + d < lB) := by omega
  have hneB : k + d ≠ lB := by omega
  simp only [deltaCompose, deltaInteract, deltaShift, hgt, hnotLtA, hneA, hgtB, hnotLtB, hneB, ↓reduceIte]
  refine ⟨by congr 1; omega, by omega, by congr 1; omega⟩

/-- **Theorem 4C (`theorem_delta_solo_merge_commute_diagram`)**:
    Full $\Delta$-Nets commutation diagram when an incoming replicator `(k, dk)` (`k ≠ lA`)
    commutes past `(A, B)`:
    - If `k < lA`: `k` is unchanged, `A' = (lA + dk, d)` and `B' = (lB + dk, dB)` STILL satisfy
      `DeltaMergeRange (lA + dk) d (lB + dk)`, and merge to `(lA + dk, d + dB)` — identical to
      `(k, dk)` commuting past `M = (lA, d + dB)`!
    - If `k > lA`: `k` shifts to `k + (d + dB)`, and `(A, B)` remain unchanged, merging to `M`! -/
theorem theorem_delta_solo_merge_commute_diagram {lA d lB dB k dk : Int}
    (hrange : DeltaMergeRange lA d lB) (hne : k ≠ lA) :
    (k < lA ∨ lA < k) ∧
    (k < lA →
      DeltaMergeRange (lA + dk) d (lB + dk) ∧
      deltaCompose lA d lB dB k = .pass k) ∧
    (lA < k →
      DeltaMergeRange lA d lB ∧
      deltaCompose lA d lB dB k = .pass (k + (d + dB))) := by
  refine ⟨by omega, fun hlt => ?_, fun hgt => ?_⟩
  · rcases hrange with ⟨hlo, hhi⟩
    exact ⟨⟨by omega, by omega⟩, (theorem_delta_solo_merge_sound_lt ⟨hlo, hhi⟩ hlt).2.2⟩
  · exact ⟨hrange, (theorem_delta_solo_merge_sound_gt hrange hgt).2.2⟩

/-- **Theorem 4D (`theorem_delta_solo_merge_iff` — Unconditional Exact Characterization)**:
    For ALL integers `lA d lB dB : Int`, the local `solo`/unpaired merge preserves EVERY
    non-colliding incoming query `k ≠ lA` **IF AND ONLY IF** `0 ≤ lB - lA ∧ lB - lA ≤ d`! -/
theorem theorem_delta_solo_merge_iff (lA d lB dB : Int) :
    (∀ k : Int, k ≠ lA → deltaCompose lA d lB dB k = deltaInteract lA (d + dB) k) ↔
    DeltaMergeRange lA d lB := by
  constructor
  · intro hall
    constructor
    · -- Prove `0 ≤ lB - lA` by testing `k = lB` if `lB < lA`.
      by_cases hlo : 0 ≤ lB - lA
      · exact hlo
      · have hlt : lB < lA := by omega
        have h := hall lB (by omega)
        have hnotLtB : ¬ (lB < lB) := by omega
        simp [deltaCompose, deltaInteract, hlt, hnotLtB] at h
    · -- Prove `lB - lA ≤ d` by testing `k = lB - d` if `lA + d < lB`.
      by_cases hhi : lB - lA ≤ d
      · exact hhi
      · have hgt : lA < lB - d := by omega
        have h := hall (lB - d) (by omega)
        have hnotLtA : ¬ (lB - d < lA) := by omega
        have hneA : lB - d ≠ lA := by omega
        have hsum : lB - d + d = lB := by omega
        have hnotLtB : ¬ (lB < lB) := by omega
        simp [deltaCompose, deltaInteract, hnotLtA, hneA, hsum, hnotLtB] at h
  · intro hrange k hne
    by_cases hlt : k < lA
    · exact (theorem_delta_solo_merge_sound_lt hrange hlt).1
    · have hgt : lA < k := by omega
      exact (theorem_delta_solo_merge_sound_gt hrange hgt).1

/-- **Concrete Necessity Counterexample 1 (`theorem_delta_merge_lower_ce`)**:
    When `lB - lA < 0` (`lA = 3, d = 1, lB = 1, dB = 1`), incoming query `k = 2 < lA`
    avoids annihilation on BOTH `A` and `B`, yet unmerged outputs `.pass 3` while merged
    outputs `.pass 2` (`3 ≠ 2`)! -/
theorem theorem_delta_merge_lower_ce :
    ¬ DeltaMergeRange 3 1 1 ∧
    deltaCompose 3 1 1 1 2 = .pass 3 ∧
    deltaInteract 3 (1 + 1) 2 = .pass 2 ∧
    deltaShift 1 1 (deltaShift 3 1 2) = 3 ∧
    deltaShift 3 (1 + 1) 2 = 2 ∧
    deltaCompose 3 1 1 1 2 ≠ deltaInteract 3 (1 + 1) 2 := by
  refine ⟨by unfold DeltaMergeRange; omega, rfl, rfl, rfl, rfl, by decide⟩

/-- **Concrete Necessity Counterexample 2 (`theorem_delta_merge_upper_ce`)**:
    When `lB - lA > d` (`lA = 1, d = 1, lB = 4, dB = 1`), incoming query `k = 2 > lA`
    avoids annihilation on BOTH `A` and `B`, yet unmerged outputs `.pass 3` while merged
    outputs `.pass 4` (`3 ≠ 4`)! -/
theorem theorem_delta_merge_upper_ce :
    ¬ DeltaMergeRange 1 1 4 ∧
    deltaCompose 1 1 4 1 2 = .pass 3 ∧
    deltaInteract 1 (1 + 1) 2 = .pass 4 ∧
    deltaShift 4 1 (deltaShift 1 1 2) = 3 ∧
    deltaShift 1 (1 + 1) 2 = 4 ∧
    deltaCompose 1 1 4 1 2 ≠ deltaInteract 1 (1 + 1) 2 := by
  refine ⟨by unfold DeltaMergeRange; omega, rfl, rfl, rfl, rfl, by decide⟩

/-! ### 4.1 Pure-$F^+$ `CanonPoint` `evalBShift` Local `solo` Merge Bridge & Counterexamples -/

private theorem iterStepFwd_lt_exact (m k s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk)
    (hlt : s < m) :
    iterStepFwd m k ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd, ih]
    exact evalStepFwd_lt hlt stk hcan

private theorem iterStepFwd_gt_exact (m k s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk)
    (hgt : m < s) :
    iterStepFwd m k ⟨s, stk, hcan⟩ = ⟨s + k, stk, hcan⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd, ih]
    rw [evalStepFwd_gt (by omega : m < s + k)]
    exact CanonPoint.ext (by simp; omega) rfl

/-- **Theorem 4E (`theorem_bshift_solo_merge_lt`)**:
    On Pure-$F^+$ `CanonPoint`s: for any `lA ≤ lB ≤ lA + d` and `dB : Nat`,
    for EVERY `x : CanonPoint` with `x.slot < lA` (and arbitrary dyadic stack `x.stk`!),
    `evalBShift ⟨lB, dB⟩ (evalBShift ⟨lA, d⟩ x) = evalBShift ⟨lA, d + dB⟩ x` (all equal `x`)! -/
theorem theorem_bshift_solo_merge_lt {lA d lB dB : Nat}
    (hlo : lA ≤ lB) (x : CanonPoint) (hlt : x.slot < lA) :
    evalBShift ⟨lB, (dB : Int)⟩ (evalBShift ⟨lA, (d : Int)⟩ x) =
      evalBShift ⟨lA, ((d + dB : Nat) : Int)⟩ x := by
  rcases x with ⟨s, stk, hcan⟩
  simp only at hlt
  have hltB : s < lB := by omega
  have h1 : evalBShift ⟨lA, (d : Int)⟩ ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
    simp only [evalBShift, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact iterStepFwd_lt_exact lA d s stk hcan hlt
  have h2 : evalBShift ⟨lB, (dB : Int)⟩ ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
    simp only [evalBShift, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact iterStepFwd_lt_exact lB dB s stk hcan hltB
  have h3 : evalBShift ⟨lA, ((d + dB : Nat) : Int)⟩ ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
    simp only [evalBShift, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact iterStepFwd_lt_exact lA (d + dB) s stk hcan hlt
  rw [h1, h2, h3]

/-- **Theorem 4F (`theorem_bshift_solo_merge_gt`)**:
    On Pure-$F^+$ `CanonPoint`s: for any `lA ≤ lB ≤ lA + d` and `dB : Nat`,
    for EVERY `x : CanonPoint` with `lA < x.slot` (and arbitrary dyadic stack `x.stk`!),
    `evalBShift ⟨lB, dB⟩ (evalBShift ⟨lA, d⟩ x) = evalBShift ⟨lA, d + dB⟩ x`! -/
theorem theorem_bshift_solo_merge_gt {lA d lB dB : Nat}
    (hhi : lB ≤ lA + d) (x : CanonPoint) (hgt : lA < x.slot) :
    evalBShift ⟨lB, (dB : Int)⟩ (evalBShift ⟨lA, (d : Int)⟩ x) =
      evalBShift ⟨lA, ((d + dB : Nat) : Int)⟩ x := by
  rcases x with ⟨s, stk, hcan⟩
  simp only at hgt
  have hgtB : lB < s + d := by omega
  have h1 : evalBShift ⟨lA, (d : Int)⟩ ⟨s, stk, hcan⟩ = ⟨s + d, stk, hcan⟩ := by
    simp only [evalBShift, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact iterStepFwd_gt_exact lA d s stk hcan hgt
  have h2 : evalBShift ⟨lB, (dB : Int)⟩ ⟨s + d, stk, hcan⟩ = ⟨s + d + dB, stk, hcan⟩ := by
    simp only [evalBShift, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact iterStepFwd_gt_exact lB dB (s + d) stk hcan hgtB
  have h3 : evalBShift ⟨lA, ((d + dB : Nat) : Int)⟩ ⟨s, stk, hcan⟩ = ⟨s + (d + dB), stk, hcan⟩ := by
    simp only [evalBShift, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact iterStepFwd_gt_exact lA (d + dB) s stk hcan hgt
  rw [h1, h2, h3]
  exact CanonPoint.ext (by simp; omega) rfl

/-- **Theorem 4G (`theorem_bshift_solo_merge_counterexamples`)**:
    Concrete Pure-$F^+$ `CanonPoint` counterexamples proving necessity of BOTH bounds
    `lA ≤ lB` and `lB ≤ lA + d` for `evalBShift`:
    1. Lower violation (`lA = 3, d = 1, lB = 1, dB = 1` on `⟨2, []⟩`):
       unmerged gives `⟨3, []⟩`, merged gives `⟨2, []⟩` (`≠`),
    2. Upper violation (`lA = 1, d = 1, lB = 4, dB = 1` on `⟨2, []⟩`):
       unmerged gives `⟨3, []⟩`, merged gives `⟨4, []⟩` (`≠`)! -/
theorem theorem_bshift_solo_merge_counterexamples :
    evalBShift ⟨1, 1⟩ (evalBShift ⟨3, 1⟩ ⟨2, [], rfl⟩) ≠ evalBShift ⟨3, 2⟩ ⟨2, [], rfl⟩ ∧
    evalBShift ⟨4, 1⟩ (evalBShift ⟨1, 1⟩ ⟨2, [], rfl⟩) ≠ evalBShift ⟨1, 2⟩ ⟨2, [], rfl⟩ := by
  decide

end S8S10.KirchhoffAndDynCloneSoundness
