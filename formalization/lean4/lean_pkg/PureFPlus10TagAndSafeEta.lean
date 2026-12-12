import LambdascopeFPlusSoundness

/-!
# Pure-$F^+$ 10-Tag Demand-Control Transparency & Exact `Safe-η` Soundness
# (`PureFPlus10TagAndSafeEta.lean` — Module 12: Sprint 16C Formalization)

Self-contained, `Init`-only, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of
Sprint 16C's Pure-$F^+$ 10-tag Lambdascope algebra (`ls10_fused_proto.py`), building
directly on Module 9 (`S8S10.LambdascopeFPlus`):

1. **Exact 10-Tag Pure-$F^+$ Polarity Table & Exhaustive 25-Pair Partition:**
   - Formalizes all 10 tags (`lam`, `app`, `lapp`, `frc`, `nfrcPos`, `nfrcNeg`,
     `dupPos`, `dupNeg`, `eraPos`, `eraNeg`), their polarities (5 `pos` × 5 `neg` = 25 pairs),
     and verifies exhaustive classification (`9` eraser + `11` transparent demand-control +
     `1` `beta` + `4` `dup` = `25` pairs, zero unhandled pairs).
2. **Exact Thompson-$F$ `lapp >< dupNeg` Commutation Identities:**
   - Proves the exact `lapp >< dupNeg` Thompson-$F$ identity in diagrammatic rope `cat` order
     ($f_1^{-1} \cdot f_0 = f_0 \cdot f_2^{-1}$, i.e.
     `evalBShift ⟨0, 1⟩ (evalBShift ⟨1, -1⟩ x) = evalBShift ⟨2, -1⟩ (evalBShift ⟨0, 1⟩ x)`),
     the inverse-inverse identity $f_1^{-1} \circ f_0^{-1} = f_0^{-1} \circ f_2^{-1}$,
     and the general shifted identity for all `m2 < m1, k1, k2`.
   - Proves both Polarized fast-path and `POL_MIX` Non-Backward-Transport soundness of
     `lapp >< dupNeg` on EVERY `CanonPoint`.
   - Includes an explicit counterexample (`thompson_order_counterexample`) distinguishing
     rope `cat` order (`a · b`) from reversed functional order (`a ∘ b`).
3. **Zero-Eval Demand-Control Functoriality (All 6 Rules / 11 Transparent Pairs):**
   - Proves that all 6 demand-control tags (`lapp`, `frc`, `nfrcPos`, `nfrcNeg`, `eraPos`, `eraNeg`)
     act as the identity functor on `CanonPoint` (do not shift slots).
   - Proves exact end-to-end `evalLSRope` preservation on EVERY `CanonPoint` across ALL 6
     zero-eval demand-control interaction rules (11 transparent pairs) for ARBITRARY (`POL_MIX`)
     wire ropes `w_ab` with **zero shifts and zero evals**.
4. **Exact Pure-$F^+$ `Safe-η` Theorem & Sub-Unit Necessity:**
   - Defines `del0Fwd = LSRope.bshift ⟨0, 1⟩` ($f_0$) and `del0Bwd = LSRope.bshift ⟨0, -1⟩` ($f_0^{-1}$).
   - **Exact Unit-Shift Equivalence on `[1, ∞)` (`theorem_del0Fwd_unit_shift_ge1`)**:
     `∀ p : CanonPoint, 1 ≤ p.slot → evalLSRope del0Fwd p = ⟨p.slot + 1, p.stk, p.canon⟩`.
   - **Exact Necessary-and-Sufficient Characterization (`theorem_del0Fwd_unit_shift_iff`)**:
     `evalLSRope del0Fwd p = ⟨p.slot + 1, p.stk, p.canon⟩ ↔ ¬ IsSubUnit p`
     (where `IsSubUnit p ↔ (psi p).lt (psi CanonPoint.zero)`, i.e. $\Psi(p) \in (0, 1)$).
   - **Exact Sub-Unit Obstruction Counterexample (`theorem_sub_unit_counterexample`)**:
     At `p_half = ⟨0, [false], rfl⟩` ($\Psi = 1/2$), `evalLSRope del0Fwd p_half = ⟨0, [], rfl⟩`
     ($\Psi = 1$) ≠ `⟨1, [false], rfl⟩` ($\Psi = 3/2$), machine-checking WHY the 1-bit
     `not has_sub_unit_dup` guard is strictly necessary!
   - **Exact Pure-$F^+$ `Safe-η` Soundness Theorem (`theorem_pure_fplus_safe_eta_sound`)**:
     Under `FixesSlotZero (evalLSRope w_body)` and non-sub-unit queries (`p.slot ≥ 1`),
     contracting `(lam, app)` via `w_merged = cat del0Fwd w_body` satisfies the runtime
     `beta`-commutation guard, exact `del0Bwd` inverse cancellation, exact `lift`–`del0Fwd`
     conjugacy, AND exact end-to-end semantics on EVERY `p` with `p.slot ≥ 1`!
-/

namespace S8S10.PureFPlus10TagAndSafeEta

open S8S10.LambdascopeFPlus

/-! ## 1. 10-Tag Pure-$F^+$ Polarity System & Exhaustive 25-Pair Partition -/

/-- Port / cell polarity in S8S10 10-tag interaction nets. -/
inductive Pol where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- Exact 10-tag Pure-$F^+$ Lambdascope cell set (`ls10_fused_proto.py` L47–48). -/
inductive LSTag10 where
  | lam
  | app
  | lapp
  | frc
  | nfrcPos
  | nfrcNeg
  | dupPos
  | dupNeg
  | eraPos
  | eraNeg
  deriving Repr, DecidableEq

/-- Principal-port polarity of each of the 10 tags (5 `pos`, 5 `neg`). -/
def tagPol : LSTag10 → Pol
  | .lam     => .pos
  | .lapp    => .pos
  | .nfrcPos => .pos
  | .eraPos  => .pos
  | .dupPos  => .pos
  | .app     => .neg
  | .frc     => .neg
  | .nfrcNeg => .neg
  | .eraNeg  => .neg
  | .dupNeg  => .neg

/-- All 5 positive tags. -/
def posTags : List LSTag10 := [.lam, .lapp, .nfrcPos, .eraPos, .dupPos]

/-- All 5 negative tags. -/
def negTags : List LSTag10 := [.app, .frc, .nfrcNeg, .eraNeg, .dupNeg]

/-- Interaction rule family for each `(pos, neg)` active pair in `LS10FusedNet`. -/
inductive RuleClass where
  | eraser
  | dcLappTransparent     -- `lapp >< {app, frc, nfrcNeg}` (3 pairs)
  | dcLamFrc              -- `lam >< frc` (1 pair)
  | dcNfrcAnn             -- `nfrcPos >< nfrcNeg` (1 pair)
  | dcLamNfrcNeg          -- `lam >< nfrcNeg` (1 pair)
  | dcNfrcPosTransparent  -- `nfrcPos >< {app, frc, dupNeg}` (3 pairs)
  | dcDupPosTransparent   -- `dupPos >< {frc, nfrcNeg}` (2 pairs)
  | beta                  -- `lam >< app` (1 pair)
  | dupAnnOrComm          -- `dupPos >< dupNeg` (1 pair)
  | dupApp                -- `dupPos >< app` (1 pair)
  | dupLam                -- `lam >< dupNeg` (1 pair)
  | dupLapp               -- `lapp >< dupNeg` (1 pair)
  deriving Repr, DecidableEq

/-- Exact 25-pair dispatch table matching `LS10FusedNet.step_pair` (`ls10_fused_proto.py` L2305–2585). -/
def classifyPair (ta tb : LSTag10) : Option RuleClass :=
  match ta, tb with
  | .eraPos, .app     => some .eraser
  | .eraPos, .frc     => some .eraser
  | .eraPos, .nfrcNeg => some .eraser
  | .eraPos, .eraNeg  => some .eraser
  | .eraPos, .dupNeg  => some .eraser
  | .lam,    .eraNeg  => some .eraser
  | .lapp,   .eraNeg  => some .eraser
  | .nfrcPos,.eraNeg  => some .eraser
  | .dupPos, .eraNeg  => some .eraser
  | .lapp,   .app     => some .dcLappTransparent
  | .lapp,   .frc     => some .dcLappTransparent
  | .lapp,   .nfrcNeg => some .dcLappTransparent
  | .lam,    .frc     => some .dcLamFrc
  | .nfrcPos,.nfrcNeg => some .dcNfrcAnn
  | .lam,    .nfrcNeg => some .dcLamNfrcNeg
  | .nfrcPos,.app     => some .dcNfrcPosTransparent
  | .nfrcPos,.frc     => some .dcNfrcPosTransparent
  | .nfrcPos,.dupNeg  => some .dcNfrcPosTransparent
  | .dupPos, .frc     => some .dcDupPosTransparent
  | .dupPos, .nfrcNeg => some .dcDupPosTransparent
  | .lam,    .app     => some .beta
  | .dupPos, .dupNeg  => some .dupAnnOrComm
  | .dupPos, .app     => some .dupApp
  | .lam,    .dupNeg  => some .dupLam
  | .lapp,   .dupNeg  => some .dupLapp
  | _,       _        => none

/-- Whether a rule belongs to the 6 zero-eval transparent demand-control rule blocks. -/
def RuleClass.isZeroEvalDC : RuleClass → Bool
  | .dcLappTransparent    => true
  | .dcLamFrc             => true
  | .dcNfrcAnn            => true
  | .dcLamNfrcNeg         => true
  | .dcNfrcPosTransparent => true
  | .dcDupPosTransparent  => true
  | _                     => false

/-- **Theorem (Exhaustive 25-Pair Coverage):**
    Every `(pos, neg)` active pair in the 10-tag Pure-$F^+$ system is handled by `classifyPair`. -/
theorem all_25_pos_neg_pairs_classified (ta tb : LSTag10)
    (ha : tagPol ta = .pos) (hb : tagPol tb = .neg) :
    (classifyPair ta tb).isSome = true := by
  cases ta <;> cases tb <;> simp [tagPol] at ha hb <;> rfl

/-- Exact pair counts across the 25 `(pos, neg)` pairs:
    9 eraser + 11 zero-eval transparent DC + 1 `beta` + 4 `dup` = 25 total. -/
theorem pair_partition_counts :
    let all25 := posTags.flatMap (fun a => negTags.map (fun b => (a, b)))
    all25.length = 25 ∧
    (all25.filter (fun p => classifyPair p.1 p.2 == some .eraser)).length = 9 ∧
    (all25.filter (fun p =>
      match classifyPair p.1 p.2 with
      | some rc => rc.isZeroEvalDC
      | none => false)).length = 11 ∧
    (all25.filter (fun p => classifyPair p.1 p.2 == some .beta)).length = 1 ∧
    (all25.filter (fun p =>
      match classifyPair p.1 p.2 with
      | some .dupAnnOrComm | some .dupApp | some .dupLam | some .dupLapp => true
      | _ => false)).length = 4 := by
  decide

/-! ## 2. Exact Thompson-$F$ `lapp >< dupNeg` Commutation & Transport Soundness -/

/-- **Theorem (Exact Thompson-$F$ `lapp >< dupNeg` Identity — Rope `cat` Order):**
    In diagrammatic rope concatenation (`cat a b` applies `a` first, then `b`),
      `f_1^{-1} · f_0 = f_0 · f_2^{-1}`
    holds identically on EVERY `CanonPoint` `x`!
    Equivalently:
      `evalBShift ⟨0, 1⟩ (evalBShift ⟨1, -1⟩ x) = evalBShift ⟨2, -1⟩ (evalBShift ⟨0, 1⟩ x)`. -/
theorem lapp_dupNeg_thompson_cat (x : CanonPoint) :
    evalLSRope (.cat (.bshift ⟨1, -1⟩) (.bshift ⟨0, 1⟩)) x =
      evalLSRope (.cat (.bshift ⟨0, 1⟩) (.bshift ⟨2, -1⟩)) x := by
  simp only [evalLSRope_cat, evalLSRope_bshift]
  simpa using push_shift_commute_gt (by decide : 0 < 1) 1 1 x

/-- Equivalent function-application form of the `lapp >< dupNeg` Thompson-$F$ identity. -/
theorem lapp_dupNeg_thompson_evalBShift (x : CanonPoint) :
    evalBShift ⟨0, 1⟩ (evalBShift ⟨1, -1⟩ x) =
      evalBShift ⟨2, -1⟩ (evalBShift ⟨0, 1⟩ x) :=
  lapp_dupNeg_thompson_cat x

/-- **Theorem (Inverse-Inverse Thompson-$F$ Relation):**
    `evalBShift ⟨1, -1⟩ (evalBShift ⟨0, -1⟩ x) = evalBShift ⟨0, -1⟩ (evalBShift ⟨2, -1⟩ x)`
    (i.e. `f_1^{-1} ∘ f_0^{-1} = f_0^{-1} ∘ f_2^{-1}`) on EVERY `CanonPoint` `x`! -/
theorem thompson_bwd_commute_0_1 (x : CanonPoint) :
    evalBShift ⟨1, -1⟩ (evalBShift ⟨0, -1⟩ x) =
      evalBShift ⟨0, -1⟩ (evalBShift ⟨2, -1⟩ x) := by
  have h1 : evalStepFwd 0 (evalStepFwd 1 (evalStepBwd 1 (evalStepBwd 0 x))) = x := by
    rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd]
  have h2 : evalStepFwd 0 (evalStepFwd 1 (evalStepBwd 0 (evalStepBwd 2 x))) = x := by
    rw [thompson_F_relation (by decide : 0 < 1)]
    rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd]
  have hcomb : evalStepFwd 0 (evalStepFwd 1 (evalStepBwd 1 (evalStepBwd 0 x))) =
      evalStepFwd 0 (evalStepFwd 1 (evalStepBwd 0 (evalStepBwd 2 x))) :=
    h1.trans h2.symm
  have hstep1 := congrArg (evalStepBwd 0) hcomb
  rw [evalStepBwd_evalStepFwd, evalStepBwd_evalStepFwd] at hstep1
  have hstep2 := congrArg (evalStepBwd 1) hstep1
  rw [evalStepBwd_evalStepFwd, evalStepBwd_evalStepFwd] at hstep2
  exact hstep2

/-- General `lapp >< dupNeg` Thompson-$F$ commutation in rope `cat` order for all `m2 < m1`. -/
theorem lapp_dupNeg_thompson_general {m1 m2 : Nat} (hlt : m2 < m1) (k1 k2 : Nat) (x : CanonPoint) :
    evalLSRope (.cat (.bshift ⟨m1, -(k1 : Int)⟩) (.bshift ⟨m2, (k2 : Int)⟩)) x =
      evalLSRope (.cat (.bshift ⟨m2, (k2 : Int)⟩) (.bshift ⟨m1 + k2, -(k1 : Int)⟩)) x := by
  simp only [evalLSRope_cat, evalLSRope_bshift]
  exact push_shift_commute_gt hlt k1 k2 x

/-- **Order-Sensitivity Witness:**
    Reversing the rope composition order (`f_1^{-1} ∘ f_0` vs `f_0 ∘ f_2^{-1}`) fails at
    `x = ⟨2, [], rfl⟩` ($\Psi = 3$), confirming that diagrammatic `cat` order (`f_1^{-1} · f_0`)
    is the exact group identity in `LambdascopeFPlus`. -/
theorem thompson_order_counterexample :
    evalBShift ⟨1, -1⟩ (evalBShift ⟨0, 1⟩ ⟨2, [], rfl⟩) ≠
      evalBShift ⟨0, 1⟩ (evalBShift ⟨2, -1⟩ ⟨2, [], rfl⟩) := by
  intro h
  have hL : evalBShift ⟨1, -1⟩ (evalBShift ⟨0, 1⟩ ⟨2, [], rfl⟩) = ⟨2, [], rfl⟩ := by
    decide
  have hR : evalBShift ⟨0, 1⟩ (evalBShift ⟨2, -1⟩ ⟨2, [], rfl⟩) = ⟨3, [false], rfl⟩ := by
    decide
  rw [hL, hR] at h
  cases h

/-- **`lapp >< dupNeg` Soundness — `POL_MIX` Non-Backward-Transport Path (`ls10_fused_proto.py` L2566–2584):**
    For ANY arbitrary (`POL_MIX`) rope `w_ab` and ANY `b_iv : CanonPoint`:
    setting `jb := evalLSRope (.rev w_ab) b_iv`, `w_ext_b := w_ab`, `w_ext_a := .id`, `w_inner := .id`
    preserves BOTH the transported `dupNeg` coordinate (`evalLSRope w_ab jb = b_iv`) AND
    the exact end-to-end wire semantics on EVERY `CanonPoint` `x`! -/
theorem lapp_dupNeg_pol_mix_sound (w_ab : LSRope) (b_iv : CanonPoint) :
    let jb := evalLSRope (.rev w_ab) b_iv
    let w_ext_a : LSRope := .id
    let w_inner : LSRope := .id
    let w_ext_b : LSRope := w_ab
    evalLSRope w_ext_b jb = b_iv ∧
    (∀ x : CanonPoint,
      evalLSRope (.cat w_ext_a (.cat w_inner w_ext_b)) x = evalLSRope w_ab x) := by
  refine ⟨?_, fun _ => rfl⟩
  exact evalLSRope_rev_inv_left w_ab b_iv

/-- **`lapp >< dupNeg` Soundness — Polarized Fast Path (`ls10_fused_proto.py` L2559–2565):**
    For ANY split `w_ab = cat wL wR` and ANY `b_iv : CanonPoint`, pushing `b_iv` backward across `wR`
    to `jb = evalLSRope (.rev wR) b_iv` while placing `w_ext_a = wL`, `w_inner = .id`, `w_ext_b = wR`
    preserves BOTH `dup` coordinate transport AND exact end-to-end semantics on EVERY `CanonPoint`! -/
theorem lapp_dupNeg_polarized_sound (wL wR : LSRope) (b_iv : CanonPoint) :
    let jb := evalLSRope (.rev wR) b_iv
    evalLSRope wR jb = b_iv ∧
    (∀ x : CanonPoint,
      evalLSRope (.cat wL (.cat .id wR)) x = evalLSRope (.cat wL wR) x) := by
  refine ⟨evalLSRope_rev_inv_left wR b_iv, fun _ => rfl⟩

/-! ## 3. Zero-Eval Demand-Control Functoriality (All 6 Rules / 11 Transparent Pairs) -/

/-- Exact `+1` slot lift applied when crossing a `lam` cell from principal port (`lam.0`)
    to auxiliary ports (`lam.1` binder / `lam.2` body). -/
def shiftSlotUp (p : CanonPoint) : CanonPoint :=
  ⟨p.slot + 1, p.stk, p.canon⟩

/-- Semantic port-transport functor of each of the 10 Pure-$F^+$ tags on `CanonPoint`:
    ONLY `lam` shifts slot indices by `+1`; all 4 demand-control tags (`lapp`, `frc`,
    `nfrcPos`, `nfrcNeg`), both erasers (`eraPos`, `eraNeg`), `app`, and `dupPos`/`dupNeg`
    act as the **identity functor** on `CanonPoint`! -/
def tagAuxFunctor : LSTag10 → CanonPoint → CanonPoint
  | .lam => shiftSlotUp
  | _    => id

/-- **Lemma (Demand-Control Identity Functor):**
    Every demand-control / eraser tag (`lapp`, `frc`, `nfrcPos`, `nfrcNeg`, `eraPos`, `eraNeg`)
    acts as the identity functor on EVERY `CanonPoint` (zero slot shifts!). -/
theorem demandControl_is_identity_functor (t : LSTag10)
    (ht : t = .lapp ∨ t = .frc ∨ t = .nfrcPos ∨ t = .nfrcNeg ∨ t = .eraPos ∨ t = .eraNeg)
    (x : CanonPoint) :
    tagAuxFunctor t x = x := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **Rule 1 (`lapp >< {app, frc, nfrcNeg}` — 3 transparent pairs, `ls10_fused_proto.py` L2317–2327):**
    Wiring `ext_a0 --id--> an.1`, `ext_a1 --id--> an.0`, `an.2 --w_ab--> cn.0`, `cn.(1+j) --id--> ext_bj`
    preserves exact end-to-end `evalLSRope` semantics on EVERY `CanonPoint` for ARBITRARY `POL_MIX` `w_ab`
    with ZERO shifts and ZERO evals! -/
theorem dc_rule1_lapp_transparent (tb : LSTag10)
    (htb : tb = .app ∨ tb = .frc ∨ tb = .nfrcNeg)
    (w_ab : LSRope) (x : CanonPoint) :
    let prePath := tagAuxFunctor tb (evalLSRope w_ab (tagAuxFunctor .lapp x))
    let postPath := tagAuxFunctor tb (evalLSRope (.cat .id (.cat w_ab .id)) (tagAuxFunctor .app x))
    postPath = prePath ∧ postPath = evalLSRope w_ab x := by
  rcases htb with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **Rule 2 (`lam >< frc` — 1 transparent pair, `ls10_fused_proto.py` L2329–2337):**
    Wiring `ln.0 --w_ab--> ext_b0`, `ext_a0 --id--> ln.1`, `ext_a1 --id--> ln.2`
    preserves exact end-to-end semantics from `ext_b0` through `rev w_ab` and `lam` (`shiftSlotUp`)
    to `ext_a0`/`ext_a1` on EVERY `CanonPoint` for ARBITRARY `POL_MIX` `w_ab`! -/
theorem dc_rule2_lam_frc_transparent (w_ab : LSRope) (x : CanonPoint) :
    let prePath  := tagAuxFunctor .lam (evalLSRope (.rev w_ab) (tagAuxFunctor .frc x))
    let postPath := evalLSRope .id (tagAuxFunctor .lam (evalLSRope (.rev w_ab) x))
    postPath = prePath ∧ postPath = shiftSlotUp (evalLSRope (.rev w_ab) x) :=
  ⟨rfl, rfl⟩

/-- **Rule 3 (`nfrcPos >< nfrcNeg` — 1 transparent pair, `ls10_fused_proto.py` L2339–2344):**
    Annihilating `nfrcPos >< nfrcNeg` wires `ext_a0 --w_ab--> ext_b0` directly, preserving
    exact end-to-end `evalLSRope` semantics on EVERY `CanonPoint` for ARBITRARY `POL_MIX` `w_ab`! -/
theorem dc_rule3_nfrc_ann_transparent (w_ab : LSRope) (x : CanonPoint) :
    let prePath  := tagAuxFunctor .nfrcNeg (evalLSRope w_ab (tagAuxFunctor .nfrcPos x))
    let postPath := evalLSRope w_ab x
    postPath = prePath :=
  rfl

/-- **Rule 4 (`lam >< nfrcNeg` — 1 transparent pair, `ls10_fused_proto.py` L2346–2357):**
    Commuting `lam >< nfrcNeg` routes `w_ab` onto `c0.0 --w_ab--> ext_b0` and wires `f0n`/`f1n`
    with `.id`, preserving exact end-to-end semantics on EVERY `CanonPoint` for ARBITRARY `POL_MIX` `w_ab`! -/
theorem dc_rule4_lam_nfrcNeg_transparent (w_ab : LSRope) (x : CanonPoint) :
    let prePath  := tagAuxFunctor .lam (evalLSRope (.rev w_ab) (tagAuxFunctor .nfrcNeg x))
    let postArg  := tagAuxFunctor .nfrcPos (evalLSRope .id (tagAuxFunctor .lam (evalLSRope (.rev w_ab) x)))
    let postBody := tagAuxFunctor .nfrcNeg (evalLSRope .id (tagAuxFunctor .lam (evalLSRope (.rev w_ab) x)))
    postArg = prePath ∧ postBody = prePath :=
  ⟨rfl, rfl⟩

/-- **Rule 5 (`nfrcPos >< {app, frc, dupNeg}` — 3 transparent pairs, `ls10_fused_proto.py` L2359–2370):**
    Commuting `nfrcPos >< tb` routes `w_ab` onto `ext_a0 --w_ab--> c0.0` (leaving `b.iv` completely
    untouched — ZERO evals!) and wires `c0.(j+1) --id--> fj.1`, `fj.0 --id--> ext_bj`, preserving
    exact end-to-end semantics on EVERY `CanonPoint` for ARBITRARY `POL_MIX` `w_ab`! -/
theorem dc_rule5_nfrcPos_transparent (tb : LSTag10)
    (htb : tb = .app ∨ tb = .frc ∨ tb = .dupNeg)
    (w_ab : LSRope) (x : CanonPoint) :
    let prePath  := tagAuxFunctor tb (evalLSRope w_ab (tagAuxFunctor .nfrcPos x))
    let postPos  := tagAuxFunctor .nfrcPos (evalLSRope .id (tagAuxFunctor tb (evalLSRope w_ab x)))
    let postNeg  := tagAuxFunctor .nfrcNeg (evalLSRope .id (tagAuxFunctor tb (evalLSRope w_ab x)))
    postPos = prePath ∧ postNeg = prePath ∧ postPos = evalLSRope w_ab x := by
  rcases htb with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- **Rule 6 (`dupPos >< {frc, nfrcNeg}` — 2 transparent pairs, `ls10_fused_proto.py` L2372–2383):**
    Commuting `dupPos >< tb` routes `w_ab` onto `f0.0 --w_ab--> ext_b0` (leaving `a.iv` completely
    untouched — ZERO evals!) and wires `ext_aj --id--> cj.0`, `cj.1 --id--> f0.(1+j)`, preserving
    exact end-to-end semantics on EVERY `CanonPoint` for ARBITRARY `POL_MIX` `w_ab`! -/
theorem dc_rule6_dupPos_transparent (tb : LSTag10)
    (htb : tb = .frc ∨ tb = .nfrcNeg)
    (w_ab : LSRope) (x : CanonPoint) :
    let prePath  := tagAuxFunctor tb (evalLSRope w_ab (tagAuxFunctor .dupPos x))
    let postPath := evalLSRope w_ab (tagAuxFunctor .dupPos (evalLSRope .id (tagAuxFunctor tb x)))
    postPath = prePath ∧ postPath = evalLSRope w_ab x := by
  rcases htb with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **Unified Theorem (Zero-Eval 10-Tag Demand-Control Functoriality):**
    Routing ANY arbitrary (`POL_MIX`) `LSRope` `w_ab` transparently through ALL 6 demand-control
    rules (all 11 transparent `(pos, neg)` pairs) preserves exact end-to-end `evalLSRope` semantics
    on EVERY `CanonPoint` with ZERO shifts and ZERO evals! -/
theorem theorem_zero_eval_dc_functoriality (w_ab : LSRope) (x : CanonPoint) :
    (∀ tb, tb = .app ∨ tb = .frc ∨ tb = .nfrcNeg →
      tagAuxFunctor tb (evalLSRope (.cat .id (.cat w_ab .id)) (tagAuxFunctor .app x)) =
        tagAuxFunctor tb (evalLSRope w_ab (tagAuxFunctor .lapp x))) ∧
    (evalLSRope .id (tagAuxFunctor .lam (evalLSRope (.rev w_ab) x)) =
      tagAuxFunctor .lam (evalLSRope (.rev w_ab) (tagAuxFunctor .frc x))) ∧
    (evalLSRope w_ab x =
      tagAuxFunctor .nfrcNeg (evalLSRope w_ab (tagAuxFunctor .nfrcPos x))) ∧
    (tagAuxFunctor .nfrcPos (evalLSRope .id (tagAuxFunctor .lam (evalLSRope (.rev w_ab) x))) =
      tagAuxFunctor .lam (evalLSRope (.rev w_ab) (tagAuxFunctor .nfrcNeg x))) ∧
    (∀ tb, tb = .app ∨ tb = .frc ∨ tb = .dupNeg →
      tagAuxFunctor .nfrcPos (evalLSRope .id (tagAuxFunctor tb (evalLSRope w_ab x))) =
        tagAuxFunctor tb (evalLSRope w_ab (tagAuxFunctor .nfrcPos x))) ∧
    (∀ tb, tb = .frc ∨ tb = .nfrcNeg →
      evalLSRope w_ab (tagAuxFunctor .dupPos (evalLSRope .id (tagAuxFunctor tb x))) =
        tagAuxFunctor tb (evalLSRope w_ab (tagAuxFunctor .dupPos x))) := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
  · intro tb htb; exact (dc_rule1_lapp_transparent tb htb w_ab x).1
  · intro tb htb; exact (dc_rule5_nfrcPos_transparent tb htb w_ab x).1
  · intro tb htb; exact (dc_rule6_dupPos_transparent tb htb w_ab x).1

/-! ## 4. Exact Pure-$F^+$ `Safe-η` Theorem & Sub-Unit Obstruction -/

/-- Forward unit delimiter `del0Fwd = bshift(0, +1)` = $f_0$ (`mk_bshift(0, 1, False)`). -/
def del0Fwd : LSRope := .bshift ⟨0, 1⟩

/-- Backward unit delimiter `del0Bwd = bshift(0, -1)` = $f_0^{-1}$ (`mk_bshift(0, 1, True)` = `del0`). -/
def del0Bwd : LSRope := .bshift ⟨0, -1⟩

theorem del0Bwd_eq_del0 : del0Bwd = del0 := rfl

theorem evalLSRope_del0Fwd (x : CanonPoint) :
    evalLSRope del0Fwd x = evalStepFwd 0 x := rfl

theorem evalLSRope_del0Bwd (x : CanonPoint) :
    evalLSRope del0Bwd x = evalStepBwd 0 x := rfl

/-- Exact two-sided inverse cancellation between `del0Fwd` ($f_0$) and `del0Bwd` ($f_0^{-1}$). -/
theorem del0Fwd_del0Bwd_inv (x : CanonPoint) :
    evalLSRope (.cat del0Fwd del0Bwd) x = x ∧
    evalLSRope (.cat del0Bwd del0Fwd) x = x := by
  exact ⟨evalStepBwd_evalStepFwd 0 x, evalStepFwd_evalStepBwd 0 x⟩

/-- **Exact Unit-Shift Equivalence on `[1, ∞)`:**
    For EVERY `CanonPoint` `p` with `p.slot ≥ 1`, `del0Fwd` ($f_0$) acts as the EXACT `+1` slot shift
    `⟨p.slot + 1, p.stk, p.canon⟩`! -/
theorem theorem_del0Fwd_unit_shift_ge1 (p : CanonPoint) (hge : 1 ≤ p.slot) :
    evalLSRope del0Fwd p = shiftSlotUp p := by
  rcases p with ⟨s, stk, hcan⟩
  simp only [] at hge
  rw [evalLSRope_del0Fwd, evalStepFwd_gt (by omega : 0 < s)]
  rfl

/-- At the integer boundary `p = ⟨0, [], rfl⟩` ($\Psi = 1$), `del0Fwd` also acts as exact `+1` shift. -/
theorem del0Fwd_zero_eq_shiftSlotUp :
    evalLSRope del0Fwd CanonPoint.zero = shiftSlotUp CanonPoint.zero := by
  rw [evalLSRope_del0Fwd]
  exact evalStepFwd_eq_nil 0

/-- Sub-unit predicate: `p` lies strictly in `(0, 1)` (`p.slot = 0 ∧ p.stk ≠ []`). -/
def IsSubUnit (p : CanonPoint) : Prop :=
  p.slot = 0 ∧ p.stk ≠ []

/-- Exact semantic equivalence: `IsSubUnit p ↔ Ψ(p) < 1` (where `Ψ(CanonPoint.zero) = 1`). -/
theorem isSubUnit_iff_psi_lt_one (p : CanonPoint) :
    IsSubUnit p ↔ (psi p).lt (psi CanonPoint.zero) := by
  rcases p with ⟨s, stk, hcan⟩
  unfold IsSubUnit DyadicQ.lt psi psiRaw CanonPoint.zero
  simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.zero_add, fracNum]
  constructor
  · rintro ⟨rfl, hne⟩
    have hle := fracNum_le_pow stk
    have hne_pow : fracNum stk ≠ 2 ^ stk.length := by
      intro heq
      have hnil := (stripOnes_eq_nil_iff stk).mpr heq
      rw [hcan] at hnil
      exact hne hnil
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    omega
  · intro hlt
    simp only [Nat.one_mul] at hlt
    have hpos := fracNum_pos stk
    have hp := pow2_pos stk.length
    have hs0 : s = 0 := by
      by_cases h : 1 ≤ s
      · have hge : 1 * 2 ^ stk.length ≤ s * 2 ^ stk.length := Nat.mul_le_mul_right _ h
        omega
      · omega
    subst hs0
    simp only [Nat.zero_mul, Nat.zero_add] at hlt
    refine ⟨rfl, ?_⟩
    intro hnil
    subst hnil
    simp [fracNum] at hlt

/-- **Exact Necessary-and-Sufficient Guard Characterization (`theorem_del0Fwd_unit_shift_iff`):**
    `evalLSRope del0Fwd p = shiftSlotUp p` holds IF AND ONLY IF `¬ IsSubUnit p`
    (equivalently `1 ≤ p.slot ∨ p.stk = []`, i.e., $\Psi(p) \ge 1$)! -/
theorem theorem_del0Fwd_unit_shift_iff (p : CanonPoint) :
    evalLSRope del0Fwd p = shiftSlotUp p ↔ ¬ IsSubUnit p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold IsSubUnit
  simp only []
  cases s with
  | zero =>
    cases stk with
    | nil =>
      constructor
      · intro _ h; exact h.2 rfl
      · intro _; exact del0Fwd_zero_eq_shiftSlotUp
    | cons b rest =>
      constructor
      · intro heq _
        cases b
        · rw [evalLSRope_del0Fwd, evalStepFwd_eq_false] at heq
          have hslot := congrArg CanonPoint.slot heq
          simp [shiftSlotUp] at hslot
        · rw [evalLSRope_del0Fwd, evalStepFwd_eq_true] at heq
          have hstk := congrArg CanonPoint.stk heq
          simp only [shiftSlotUp] at hstk
          have hlen := congrArg List.length hstk
          simp at hlen
      · intro hnot
        exact absurd ⟨rfl, by intro hc; cases hc⟩ hnot
  | succ s' =>
    constructor
    · intro _ h; cases h.1
    · intro _; exact theorem_del0Fwd_unit_shift_ge1 ⟨s' + 1, stk, hcan⟩ (by simp)

/-- The canonical sub-unit counterexample `p_half = ⟨0, [false], rfl⟩` ($\Psi = 1/2 \in (0, 1)$). -/
def pHalf : CanonPoint := ⟨0, [false], rfl⟩

/-- **Theorem (Exact Sub-Unit Obstruction Counterexample on `(0, 1)`):**
    At `pHalf = ⟨0, [false], rfl⟩` ($\Psi = 1/2 \in (0, 1)$):
    1. `psi pHalf = ⟨1, 1⟩` ($1/2$) and `IsSubUnit pHalf`,
    2. `evalLSRope del0Fwd pHalf = ⟨0, [], rfl⟩` ($\Psi = 1$, the exact level-0 dup origin!),
    3. `evalLSRope del0Fwd pHalf ≠ ⟨1, [false], rfl⟩` ($\Psi = 3/2 = \Psi(p_{\mathrm{half}}) + 1$),
    machine-checking WHY the 1-bit `not has_sub_unit_dup` guard is strictly necessary for soundness! -/
theorem theorem_sub_unit_counterexample :
    psi pHalf = ⟨1, 1⟩ ∧
    IsSubUnit pHalf ∧
    evalLSRope del0Fwd pHalf = CanonPoint.zero ∧
    evalLSRope del0Fwd pHalf ≠ shiftSlotUp pHalf := by
  refine ⟨rfl, ⟨rfl, by decide⟩, rfl, ?_⟩
  intro h
  have hslot := congrArg CanonPoint.slot h
  cases hslot

/-- Helper: if `FixesSlotZero (evalLSRope r)`, then `evalLSRope (.rev r)` also fixes `CanonPoint.zero`. -/
theorem rev_fixes_zero_of_fixesSlotZero (r : LSRope) (hr : FixesSlotZero (evalLSRope r)) :
    evalLSRope (.rev r) CanonPoint.zero = CanonPoint.zero := by
  have h1 : evalLSRope r CanonPoint.zero = CanonPoint.zero := hr.1 CanonPoint.zero rfl
  have h2 := congrArg (evalLSRope (.rev r)) h1
  have hinv := evalLSRope_rev_inv_right r CanonPoint.zero
  simp only [evalLSRope_cat] at hinv
  rw [hinv] at h2
  exact h2.symm

/-- **Helper (`del0Fwd`–`lift` Commuting Square):**
    For ANY `w_body : LSRope` satisfying `FixesSlotZero (evalLSRope w_body)`,
    `cat del0Fwd (lift w_body 1)` and `cat w_body del0Fwd` are pointwise identical on EVERY `CanonPoint`! -/
theorem del0Fwd_lift_commute (w_body : LSRope) (hFix : FixesSlotZero (evalLSRope w_body))
    (x : CanonPoint) :
    evalLSRope (.cat del0Fwd (.lift w_body 1)) x =
      evalLSRope (.cat w_body del0Fwd) x := by
  have hcomm := lift_del0_commute w_body hFix (evalLSRope del0Fwd x)
  simp only [evalLSRope_cat, evalLSRope_del0, evalLSRope_del0Fwd] at hcomm
  rw [evalStepBwd_evalStepFwd] at hcomm
  have h2 := congrArg (evalStepFwd 0) hcomm
  rw [evalStepFwd_evalStepBwd] at h2
  simpa [evalLSRope_cat, evalLSRope_del0Fwd] using h2

/-- **Theorem (Exact Pure-$F^+$ `Safe-η` Soundness Theorem — Sprint 16C Section 1.2):**
    Given an η-redex `lam(w_c, w_arg, w_body) + app(w_f)` with `w_arg = w_body`,
    contracted wire `w_merged := LSRope.cat del0Fwd w_body`, and full spliced wire
    `w_new := LSRope.cat (LSRope.cat (.rev w_c) w_merged) w_f`:
    Under the two exact guards:
    - **(Guard 1 — `beta`-Commutation):** `FixesSlotZero (evalLSRope w_body)`,
    - **(Guard 2 — Non-Sub-Unit Queries):** `1 ≤ p.slot` (or `¬ IsSubUnit`),
    ALL FOUR exact soundness invariants hold:
    1. **Runtime Guard Passes:** `(evalLSRope (.cat (.rev w_body) del0Bwd) CanonPoint.zero).slot = 0`
       (matching `check_ls_safe_eta_wire` in `ls10_fused_proto.py` L1366–1368).
    2. **Exact `beta` Cancellation:** `evalLSRope (.cat del0Bwd w_merged) x = evalLSRope w_body x`
       for EVERY `x : CanonPoint`.
    3. **Exact `lift` Conjugacy:** `evalLSRope (.cat del0Fwd (.lift w_body 1)) x = evalLSRope (.cat w_body del0Fwd) x`
       for EVERY `x : CanonPoint`.
    4. **Exact End-to-End Pointwise η-Contraction Equivalence:**
       - For EVERY `p : CanonPoint` with `1 ≤ p.slot`,
         `evalLSRope w_merged p = evalLSRope w_body (shiftSlotUp p)`!
       - For EVERY outer point `p : CanonPoint` whose incoming coordinate `q = evalLSRope (.rev w_c) p`
         satisfies `1 ≤ q.slot`,
         `evalLSRope w_new p = evalLSRope w_f (evalLSRope w_body (shiftSlotUp (evalLSRope (.rev w_c) p)))`! -/
theorem theorem_pure_fplus_safe_eta_sound
    (w_body w_c w_f : LSRope)
    (hFix : FixesSlotZero (evalLSRope w_body)) :
    let w_merged := LSRope.cat del0Fwd w_body
    let w_new := LSRope.cat (LSRope.cat (.rev w_c) w_merged) w_f
    (evalLSRope (.cat (.rev w_body) del0Bwd) CanonPoint.zero).slot = 0 ∧
    (∀ x : CanonPoint, evalLSRope (.cat del0Bwd w_merged) x = evalLSRope w_body x) ∧
    (∀ x : CanonPoint,
      evalLSRope (.cat del0Fwd (.lift w_body 1)) x = evalLSRope (.cat w_body del0Fwd) x) ∧
    (∀ p : CanonPoint, 1 ≤ p.slot →
      evalLSRope w_merged p = evalLSRope w_body (shiftSlotUp p)) ∧
    (∀ p : CanonPoint, 1 ≤ (evalLSRope (.rev w_c) p).slot →
      evalLSRope w_new p =
        evalLSRope w_f (evalLSRope w_body (shiftSlotUp (evalLSRope (.rev w_c) p)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalLSRope_cat, rev_fixes_zero_of_fixesSlotZero w_body hFix, evalLSRope_del0Bwd]
    rfl
  · intro x
    simp only [evalLSRope_cat]
    have hinv := (del0Fwd_del0Bwd_inv x).2
    simp only [evalLSRope_cat] at hinv
    rw [hinv]
  · intro x
    exact del0Fwd_lift_commute w_body hFix x
  · intro p hp
    simp only [evalLSRope_cat, theorem_del0Fwd_unit_shift_ge1 p hp]
  · intro p hq
    simp only [evalLSRope_cat, theorem_del0Fwd_unit_shift_ge1 _ hq]

/-- **Necessity of the Sub-Unit Guard for `Safe-η`:**
    Even when `w_body = w_arg = w_c = w_f = .id` (satisfying Guard 1 trivially!),
    evaluating `w_merged = cat del0Fwd .id` at the sub-unit point `pHalf = ⟨0, [false], rfl⟩`
    disagrees with the uncontracted η-redex semantics `evalLSRope .id (shiftSlotUp pHalf)`. -/
theorem theorem_safe_eta_requires_sub_unit_guard :
    FixesSlotZero (evalLSRope .id) ∧
    evalLSRope (.cat del0Fwd .id) pHalf ≠ evalLSRope .id (shiftSlotUp pHalf) := by
  refine ⟨⟨fun _ _ => rfl, fun _ h => h⟩, ?_⟩
  simpa [evalLSRope_cat, evalLSRope_id] using theorem_sub_unit_counterexample.2.2.2

end S8S10.PureFPlus10TagAndSafeEta
