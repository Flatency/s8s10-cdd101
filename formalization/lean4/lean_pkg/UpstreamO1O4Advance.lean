import S8S10.NativeNoRootLambdaCopyCoverage
import S8S10.ConservativeHeadAcceptance
import S8S10.FrozenBetaSimulation
import S8S10.BilateralPortAncestry
import S8S10.CommCopiedBinding
import S8S10.CommRowSourceHistory
import S8S10.CommHistoryCompatibility
import S8S10.OmegaCommHistories
import S8S10.TwoCommReadbackExample
import S8S10.ReferenceIteration

/-!
# Upstream `O1` (`StableBindings`) and `O4` (Inverse Standard β Closure) Drop-In Extensions

This module imports read-only upstream `S8S10` `.olean`s and strictly advances both
remaining reference obligations (`O1` and `O4`) in `NativeNoRootLambdaCopyCoverage.contract_iff`:

1. **Strict `O4` Expansion — Unconditional `UnpairedFrontier` & Sharpened `contract_iff`**:
   - Defines `UnpairedFrontier t`: closed terms admitting an unpaired (`pairing = none`)
     native prefix under `allLAPP` to `NativeFanFreeCleanup.front`.
   - Proves every `UnpairedFrontier t` yields `OrdinaryHalt`, `FrozenHalt R t`, and
     `frontier R t` for EVERY `R : Reader`.
   - Proves `UnpairedFrontier` strictly subsumes `Affine`, `LampingCommCriterion.Covered`,
     and `ConservativeHeadAcceptance.Covered`, and is closed under arbitrary identity spines
     `IdentitySpineDriver.spine k` and discarded closed arguments `DiscardedSourceHistories.program`.
   - Sharpens `NativeFanFreeCleanup.expansion_iff` and `NativeNoRootLambdaCopyCoverage.contract_iff`
     with `¬ UnpairedFrontier t`.
   - Exhibits the infinite parametric strict-separation family
     `selfConstFamily k = (λx.x)^k (λz. (λx. x x) (λ_. z))`, proving EVERY member is in
     `UnpairedFrontier` yet strictly outside `Affine ∪ LampingCommCriterion.Covered ∪
     ConservativeHeadAcceptance.Covered`.

2. **Strict `O4` Expansion Beyond `UnpairedFrontier` — Duplicating Closed Values with Genuine Fans**:
   - Exhibits `selfId = (λx. x x) (λy. y)` and the parametric Church-identity family
     `churchId n = (λf. λx. f^n x) (λy. y)` (`n ≥ 2`), proving every member is closed,
     non-affine, and strictly outside `LampingCommCriterion.Covered` and
     `ConservativeHeadAcceptance.Covered`.
   - Completely discharges `selfId` and `churchId 2` under BOTH `SourceBindingAgreement.Read`
     and `LampingCommCriterion.reader OmegaCommHistories.base` (confirmed `CommRowSourceHistory`
     reports), proving `FrozenHalt`, `frontier`, and exact β-normal readback `λy. y`.

3. **Strict `O1` (`StableBindings`) Expansion — Arbitrary-Depth Delayed Nested COMM Cascades**:
   - Extends `CommCopiedBinding.two_rows_binding` to arbitrary-depth `DelayedCommCascade`,
     allowing arbitrary non-consuming intervening native traces between consecutive COMM steps,
     preserving `Lineage.history`, `BilateralPortAncestry.origin`, physical `.dupNeg` residency,
     and composed source lexical wire tracking.
   - Proves compositional `SiteStable` and `StableBindings` closure lemmas: input-family union
     closure, vacuous closure on `Separated` inputs, confirmed COMM / ANN site stability, and
     arbitrary-depth `RowCascade` site stability discharging `SiteStable (LampingCommCriterion.reader P)`.
   - Exhibits the concrete bilateral 2-level nested COMM witness `church22 = numeral 2 (numeral 2)`
     under `allLAPP` (47 steps, 2 nested COMMs separated by 12 intervening steps, 6 ANNs, normal form
     `numeral 4`), proving strict separation from upstream `O1` base families, bilateral depth-2
     `Origin.grid` ancestry, and confirmed `CommRowSourceHistory` stability at BOTH COMM #1 (depth 0)
     and nested COMM #2 (depth 1).
-/

namespace S8S10.PortOrigin.UpstreamO1O4Advance

open Schedule (Trace Steps Terminal)
open SourceTableSemantics (Reader Fires Justifies)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open ReachableSourceReference (FrozenHalt ExpansionClosed closedInputs)
open LampingReferenceTraces (AnyFire)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading)
open NativeReferenceCoverage (remainingScopes frontier)
open NativeNoRootLambdaCopyCoverage (hasRootLambdaCopy)
open LampingReportAgreement (StableBindings Ready)
open SourceDecisionView (Site Inputs)
open BindingReportSupport (OffDiagonal)
open CommHistoryCompatibility (confirmed)

/-! ## Section 1: Strict `O4` Expansion — Unconditional `UnpairedFrontier` & Sharpened `contract_iff` -/

/-- A closed term admits an unpaired conservative prefix (`allLAPP`) reaching the
    `NativeFanFreeCleanup.front` (eraser-only or fan-free) frontier. -/
def UnpairedFrontier (t : Term) : Prop :=
  t.Closed ∧ ∃ fs r, Trace AnyFire fs (refInit allLAPP t) r ∧
    (∀ f ∈ fs, f.action.pairing = none) ∧ NativeFanFreeCleanup.front r.net = true

private theorem trace_pairing_const {o : Oracle} {b : Bool} (hconst : ∀ r p n, o r p n = b)
    (tr : Trace (RefFire o) es r s) : ∀ f ∈ es, ∀ d, f.action.pairing = some d → d = b := by
  induction tr with
  | nil => simp
  | cons edge _ ih =>
    intro f mem d hd
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (SourceTableReference.recorded edge hd).symm.trans (hconst ..)
    · exact ih f tail d hd

/-- Every `UnpairedFrontier` term admits a uniform ordinary (fan-decision-free) halt
    under every oracle with a single explicit step bound. -/
theorem UnpairedFrontier.ordinary (h : UnpairedFrontier t) :
    ∃ n, ∀ o, FrozenExpansionTransfer.OrdinaryHalt o t n := by
  obtain ⟨ct, fs, r, pre, plain, check⟩ := h
  obtain ⟨gs, z, le, stop, all, _⟩ := NativeFanFreeCleanup.common_halt ct pre plain check
  have plainAll : ∀ f ∈ fs ++ gs, f.action.pairing = none := by
    intro f mem
    cases hpair : f.action.pairing with
    | none => rfl
    | some d =>
      have hF : d = false :=
        trace_pairing_const (fun _ _ _ => rfl) (all (FixedReference.oracle false)) f mem d hpair
      have hT : d = true :=
        trace_pairing_const (fun _ _ _ => rfl) (all (FixedReference.oracle true)) f mem d hpair
      exact Bool.noConfusion (hF.symm.trans hT)
  refine ⟨fs.length + (if NativeFrozenCleanup.onlyErasing r.net then r.net.wires.length else 6 * r.net.nodes.length),
    fun o => ⟨fs ++ gs, z, all o, (ref_terminal_iff o z).mp ((ReferenceCertificate.stopped_iff o z).mp stop),
      plainAll, by simpa [List.length_append] using Nat.add_le_add_left le fs.length⟩⟩

/-- Conversely, any ordinary halt under one oracle places a closed term in `UnpairedFrontier`. -/
theorem UnpairedFrontier.of_ordinary (ct : t.Closed)
    (h : FrozenExpansionTransfer.OrdinaryHalt o t n) : UnpairedFrontier t := by
  obtain ⟨fs, z, tr, stop, plain, _⟩ := h
  have onlyErase : ErasureRegion.OnlyErasing z.net := fun i j a b active => (stop i j a b active).elim
  exact ⟨ct, fs, z, LampingReferenceTraces.forget tr, plain,
    NativeFanFreeCleanup.front_iff.mpr (.inl onlyErase)⟩

/-- Every `UnpairedFrontier` term halts conservatively under EVERY partial source reader `R`. -/
theorem UnpairedFrontier.halt (h : UnpairedFrontier t) (R : Reader) : FrozenHalt R t := by
  obtain ⟨ct, fs, r, pre, plain, check⟩ := h
  obtain ⟨gs, z, _, stop, _, reports⟩ := NativeFanFreeCleanup.common_halt ct pre plain check
  exact ⟨fs ++ gs, z, reports R, stop⟩

/-- Every `UnpairedFrontier` term reaches `NativeReferenceCoverage.frontier R t` for EVERY `R`. -/
theorem UnpairedFrontier.frontier (h : UnpairedFrontier t) (R : Reader) : frontier R t :=
  (NativeFanFreeCleanup.frozen_halt_iff R h.1).mp (h.halt R)

/-- `UnpairedFrontier` subsumes all closed affine terms. -/
theorem UnpairedFrontier.of_affine (ct : t.Closed) (aff : t.Affine) : UnpairedFrontier t :=
  ⟨ct, [], refInit allLAPP t, .nil, by simp,
    NativeFanFreeCleanup.front_iff.mpr (.inr (aff.fanFree allLAPP))⟩

/-- `UnpairedFrontier` subsumes all `LampingCommCriterion.Covered` terms. -/
theorem UnpairedFrontier.of_lampingCovered (h : LampingCommCriterion.Covered t) :
    UnpairedFrontier t := by
  obtain ⟨ct, _, all⟩ := h.native
  exact UnpairedFrontier.of_ordinary ct (all (FixedReference.oracle false))

/-- `UnpairedFrontier` subsumes all `ConservativeHeadAcceptance.Covered` terms. -/
theorem UnpairedFrontier.of_headCovered (h : ConservativeHeadAcceptance.Covered t) :
    UnpairedFrontier t := by
  obtain ⟨v, k, cv, nf, ctx⟩ := h
  obtain ⟨n, _, body⟩ := IdentitySpineSeeds.normal cv nf allLAPP
  have cert := ctx.certificate cv body
  have ct := ctx.closed cv
  have wf := compileRoot_wellFormed allLAPP _ ct
  obtain ⟨fs, z, tr, stop, plain, _, _⟩ := cert.realize (r := refInit allLAPP t) wf
  exact UnpairedFrontier.of_ordinary ct ⟨fs, z, tr, (ref_terminal_iff _ z).mp stop, plain, Nat.le_refl _⟩

/-- `UnpairedFrontier` is closed under single frozen identity wrappers `(λx. x) t`. -/
theorem UnpairedFrontier.identity_one (h : UnpairedFrontier t) :
    UnpairedFrontier (IdentitySpineDriver.spine 1 t) := by
  obtain ⟨n, all⟩ := h.ordinary
  let o := FixedReference.oracle false
  obtain ⟨fs, u, tr, stop, plain, _⟩ := all o
  have c1 : (IdentitySpineDriver.spine 1 t).Closed := IdentitySpineDriver.closed h.1 1
  have fin := FrozenResidualTransfer.identity_plain_halt h.1 o tr plain ((ref_terminal_iff o u).mpr stop)
  obtain ⟨gs, z, tail, haltZ, obsEq, _⟩ := fin
  have tailPlain : ∀ g ∈ gs, g.action.pairing = none := by
    intro g mem
    have memObs : FrozenResidualTransfer.observation g ∈ fs.map FrozenResidualTransfer.observation :=
      obsEq ▸ List.mem_map_of_mem (f := FrozenResidualTransfer.observation) mem
    obtain ⟨f, hf, hEq⟩ := List.mem_map.mp memObs
    exact (congrArg (fun e : FrozenResidualTransfer.SiteGraph × Action => e.2.pairing) hEq) ▸ plain f hf
  have head := (FrozenHeadBeta.trace o c1).1
  have headPlain : ∀ f ∈ [FrozenHeadBeta.rotationEvent (.var 0) t, FrozenHeadBeta.betaEvent (.var 0) t],
      f.action.pairing = none := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf2
    · rfl
    · obtain rfl := List.mem_singleton.mp hf2; rfl
  have whole := head.append tail
  have wholePlain : ∀ f ∈ [FrozenHeadBeta.rotationEvent (.var 0) t, FrozenHeadBeta.betaEvent (.var 0) t] ++ gs,
      f.action.pairing = none := fun f mem => (List.mem_append.mp mem).elim (headPlain f) (tailPlain f)
  exact UnpairedFrontier.of_ordinary c1 ⟨_, z, whole, (ref_terminal_iff o z).mp haltZ, wholePlain, Nat.le_refl _⟩

/-- `UnpairedFrontier` is closed under arbitrary identity spines `(λx. x)^k t`. -/
theorem UnpairedFrontier.spine (h : UnpairedFrontier t) (k : Nat) :
    UnpairedFrontier (IdentitySpineDriver.spine k t) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.identity_one

/-- `UnpairedFrontier` is closed under arbitrary closed discarded arguments `(λ_. t) a`
    (including divergent `a`, such as `Ω`). -/
theorem UnpairedFrontier.discard (h : UnpairedFrontier t) (ca : a.Closed) :
    UnpairedFrontier (DiscardedSourceHistories.program t a) := by
  obtain ⟨_, all⟩ := h.ordinary
  exact UnpairedFrontier.of_ordinary (DiscardedArgumentReference.closed h.1 ca)
    (FrozenExpansionTransfer.prepend_erased h.1 ca (all (FixedReference.oracle false)))

/-- Drop-in sharpening of `NativeFanFreeCleanup.expansion_iff`: every `UnpairedFrontier` term
    is unconditionally eliminated from the inverse standard β obligation for any reader `R`. -/
theorem expansion_iff_unpaired (R : Reader) :
    ExpansionClosed R ↔ ∀ {t u : Term}, t.Closed → ¬ UnpairedFrontier t →
      t.nextBeta = some u → frontier R u → frontier R t := by
  constructor
  · intro all t u ct _ step pre
    exact (NativeFanFreeCleanup.frozen_halt_iff R ct).mp
      (all ct step ((NativeFanFreeCleanup.frozen_halt_iff R ((Term.nextBeta_sound step).scoped ct)).mpr pre))
  · intro rem t u ct step stop
    by_cases h : UnpairedFrontier t
    · exact h.halt R
    · exact (NativeFanFreeCleanup.frozen_halt_iff R ct).mpr
        (rem ct h step ((NativeFanFreeCleanup.frozen_halt_iff R ((Term.nextBeta_sound step).scoped ct)).mp stop))

/-- Drop-in sharpening of `NativeNoRootLambdaCopyCoverage.contract_iff`:
    replaces `¬ t.Affine → ¬ LampingCommCriterion.Covered t` in `O4` by the strictly stronger
    exclusion `¬ UnpairedFrontier t`. -/
theorem contract_iff_unpaired (D : Reports) : Contract D (reading.observe retained) ↔
    StableBindings (reader D) closedInputs ∧
    (∀ {A t fs r v}, t.Closed → Halt D A t fs r → hasRootLambdaCopy fs = true → ReadsRoot r.net v →
      Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
    (∀ {A t fs r}, t.Closed → Halt D A t fs r → hasRootLambdaCopy fs = true → (¬ ∃ v, ReadsRoot r.net v) →
      remainingScopes t r) ∧
    (∀ {t u}, t.Closed → ¬ UnpairedFrontier t → t.nextBeta = some u →
      frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeNoRootLambdaCopyCoverage.contract_iff]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact (NativeFanFreeCleanup.expansion_iff (reader D)).symm.trans (expansion_iff_unpaired (reader D))

/-! ### Infinite Parametric Strict-Separation Witness Family in `UnpairedFrontier` -/

/-- `λz. (λx. x x) (λ_. z)`: duplicates an erased-binder lambda in a self-application redex. -/
def selfConst : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1)))

/-- Infinite identity-spine family `(λx.x)^k (λz. (λx. x x) (λ_. z))`. -/
def selfConstFamily (k : Nat) : Term := IdentitySpineDriver.spine k selfConst

theorem selfConst_closed : selfConst.Closed := by
  simp [selfConst, Term.Closed, Term.Scoped]

theorem selfConst_step :
    selfConst.nextBeta = some (.lam (.app (.lam (.var 1)) (.lam (.var 1)))) := rfl

theorem selfConst_normalizes : selfConst.NormalFormOf (.lam (.var 0)) :=
  Term.normalizeFor_sound (fuel := 4) (by decide +kernel)

/-- Any self-application `(λx. x x) (λ_. _)` is never typable in `FrozenExpansionTransfer.Typed`. -/
theorem selfApp_lam_not_oldTyped {body : Term} {ctx : Nat → FrozenExpansionTransfer.Ty}
    {τ : FrozenExpansionTransfer.Ty} :
    ¬ FrozenExpansionTransfer.Typed ctx (.app (.lam (.app (.var 0) (.var 0))) (.lam body)) τ := by
  intro ty
  cases ty with
  | app hf _ _ =>
    cases hf with
    | lam hbody usage =>
      rcases usage with rfl | once
      · cases hbody with
        | app hvar _ _ => cases hvar
      · simp [Compiler.lexicalSites] at once

private theorem fb_typed_var_inv {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    {ctx : Nat → Q} {i : Nat} {k : Q} (h : FrozenBetaSimulation.Typed S ctx (.var i) k) :
    ctx i = k := by cases h; rfl

private theorem fb_typed_app_inv {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    {ctx : Nat → Q} {f x : Term} {τ : Q} (h : FrozenBetaSimulation.Typed S ctx (.app f x) τ) :
    ∃ k, S.cod k = τ ∧ FrozenBetaSimulation.Typed S ctx f k ∧
      FrozenBetaSimulation.Typed S ctx x (S.dom k) := by
  cases h with | app hf hx _ => exact ⟨_, rfl, hf, hx⟩

/-- Any self-application `(λx. x x) (λ_. _)` is never typable in `FrozenBetaSimulation.Typed`
    under disjoint fan polarities (`∀ i, S.pos i = 0 ∨ S.neg i = 0`). -/
theorem selfApp_lam_not_separated {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    (apart : ∀ i, S.pos i = 0 ∨ S.neg i = 0) {body : Term} {ctx : Nat → Q} {k : Q} :
    ¬ FrozenBetaSimulation.Typed S ctx (.app (.lam (.app (.var 0) (.var 0))) (.lam body)) k := by
  intro ty
  obtain ⟨k_fn, _, hf, ha⟩ := fb_typed_app_inv ty
  cases hf with
  | lam hbody _ usage =>
    have hneg : 0 < S.neg (S.dom k_fn) := by
      rcases usage with few | pos
      · simp [Compiler.lexicalSites] at few
      · exact pos
    obtain ⟨k_var, _, hfun, harg⟩ := fb_typed_app_inv hbody
    have hdom1 : S.dom k_fn = k_var := fb_typed_var_inv hfun
    have hdom2 : S.dom k_fn = S.dom k_var := fb_typed_var_inv harg
    have hself : S.dom (S.dom k_fn) = S.dom k_fn :=
      (congrArg S.dom hdom1).trans hdom2.symm
    cases ha with
    | lam _ hlam _ =>
      have hpos : 0 < S.pos (S.dom (S.dom k_fn)) := (hlam hneg).1
      rw [hself] at hpos
      rcases apart (S.dom k_fn) with z | z <;> omega

private theorem spine_oldTyped_inv {k : Nat} {t : Term} {ctx : Nat → FrozenExpansionTransfer.Ty}
    {τ : FrozenExpansionTransfer.Ty}
    (ty : FrozenExpansionTransfer.Typed ctx (IdentitySpineDriver.spine k t) τ) :
    ∃ τ', FrozenExpansionTransfer.Typed ctx t τ' := by
  induction k generalizing τ with
  | zero => exact ⟨τ, ty⟩
  | succ k ih =>
    cases ty with
    | app _ ha _ => exact ih ha

private theorem spine_separated_inv {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    {k : Nat} {t : Term} {ctx : Nat → Q} {τ : Q}
    (ty : FrozenBetaSimulation.Typed S ctx (IdentitySpineDriver.spine k t) τ) :
    ∃ τ', FrozenBetaSimulation.Typed S ctx t τ' := by
  induction k generalizing τ with
  | zero => exact ⟨τ, ty⟩
  | succ k ih =>
    cases ty with
    | app _ ha _ => exact ih ha

private theorem spine_not_closed_program {k : Nat} {b a : Term} (cb : b.Closed)
    (h : IdentitySpineDriver.spine k selfConst = DiscardedSourceHistories.program b a) : False := by
  cases k with
  | zero => cases h
  | succ k =>
    simp only [IdentitySpineDriver.spine, IdentitySpineDriver.identity,
      DiscardedSourceHistories.program] at h
    have hb : b = .var 0 := (Term.lam.inj (Term.app.inj h).1).symm
    subst hb
    exact Nat.not_lt_zero 0 cb

theorem selfConstFamily_not_affine (k : Nat) : ¬ (selfConstFamily k).Affine := by
  induction k with
  | zero => simp [selfConstFamily, IdentitySpineDriver.spine, selfConst, Term.Affine, Compiler.lexicalSites]
  | succ k ih =>
    intro aff
    exact ih aff.2

theorem selfConstFamily_not_lampingCovered (k : Nat) :
    ¬ LampingCommCriterion.Covered (selfConstFamily k) := by
  intro cov
  generalize heq : selfConstFamily k = s at cov
  cases cov with
  | previous old =>
    cases old with
    | typed _ ty =>
      rw [← heq] at ty
      obtain ⟨_, hty⟩ := spine_oldTyped_inv ty
      cases hty with
      | lam hinner _ => exact selfApp_lam_not_oldTyped hinner
    | discard body _ => exact spine_not_closed_program body.closed heq
  | separate _ sep =>
    rw [← heq] at sep
    obtain ⟨_, _, _, _, ty, apart⟩ := sep
    obtain ⟨_, hty⟩ := spine_separated_inv ty
    cases hty with
    | lam hinner _ _ => exact selfApp_lam_not_separated apart hinner
  | discard body _ => exact spine_not_closed_program body.native.1 heq

theorem selfConstFamily_not_headCovered (k : Nat) :
    ¬ ConservativeHeadAcceptance.Covered (selfConstFamily k) := by
  rintro ⟨v, n, cv, nf, head⟩
  have hred : ∀ {b s w}, ConservativeHeadAcceptance.Head b s w → b.Closed → b.normal = true →
      ∀ m, s = selfConstFamily m → False := by
    intro b s w ctx
    induction ctx with
    | base =>
      intro _ hnf m hm
      have hnb := (Term.nextBeta_none_iff _).mpr hnf
      rw [hm] at hnb
      cases m with
      | zero => rw [selfConstFamily, IdentitySpineDriver.spine, selfConst_step] at hnb; cases hnb
      | succ m => cases hnb
    | identity prior ih =>
      intro cb hnf m hm
      cases m with
      | zero => cases hm
      | succ m => exact ih cb hnf m (Term.app.inj hm).2
    | discard prior _ _ =>
      intro cb _ m hm
      exact spine_not_closed_program (prior.closed cb) hm.symm
  exact hred head cv nf k rfl

private def selfConstRun :=
  ReferenceDriver.finish? (FixedReference.oracle false) 15 (refInit allLAPP selfConst)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem selfConst_kernel_audit :
    selfConstRun.any (fun s =>
      s.past.all (fun f => f.action.pairing.isNone) &&
      NativeFanFreeCleanup.front s.net &&
      (s.past.length == 12) &&
      (Readback.graphRoot? (graphOf s.net) == some (.lam (.var 0)))) = true := by
  decide +kernel

theorem selfConst_unpairedFrontier : UnpairedFrontier selfConst := by
  cases hrun : selfConstRun with
  | none =>
    have h := selfConst_kernel_audit
    rw [hrun] at h
    cases h
  | some z =>
    have h := selfConst_kernel_audit
    rw [hrun] at h
    simp only [Option.any_some, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨plainPast, frontZ⟩, _⟩, _⟩ := h
    obtain ⟨⟨_, _, steps⟩, _⟩ := ReferenceDriver.sound hrun
    obtain ⟨fs, tr, _⟩ := steps.labels
    have pastEq : z.past = fs.reverse := by
      simpa [refInit] using FixedReference.past_of_trace tr
    have plainFs : ∀ f ∈ fs, f.action.pairing = none := fun f hf =>
      plainPast f (pastEq ▸ List.mem_reverse.mpr hf)
    exact ⟨selfConst_closed, fs, z, LampingReferenceTraces.forget tr, plainFs, frontZ⟩

/-- Every term in the infinite family `selfConstFamily k` is in `UnpairedFrontier`
    (hence conservatively accepted for EVERY reader `R`), yet strictly outside
    `Affine`, `LampingCommCriterion.Covered`, and `ConservativeHeadAcceptance.Covered`. -/
theorem selfConstFamily_strict_o4_advance (k : Nat) (R : Reader) :
    (selfConstFamily k).Closed ∧
    (selfConstFamily k).NormalFormOf (.lam (.var 0)) ∧
    UnpairedFrontier (selfConstFamily k) ∧
    FrozenHalt R (selfConstFamily k) ∧
    frontier R (selfConstFamily k) ∧
    ¬ (selfConstFamily k).Affine ∧
    ¬ LampingCommCriterion.Covered (selfConstFamily k) ∧
    ¬ ConservativeHeadAcceptance.Covered (selfConstFamily k) := by
  have huf : UnpairedFrontier (selfConstFamily k) := selfConst_unpairedFrontier.spine k
  exact ⟨IdentitySpineDriver.closed selfConst_closed k,
    (IdentitySpineComposition.source_nf k).mpr selfConst_normalizes,
    huf, huf.halt R, huf.frontier R,
    selfConstFamily_not_affine k,
    selfConstFamily_not_lampingCovered k,
    selfConstFamily_not_headCovered k⟩

/-! ## Section 2: Strict `O4` Expansion Beyond `UnpairedFrontier` — Duplicating Closed Values (`selfId` & `churchId n`) -/

def idTerm : Term := .lam (.var 0)

/-- `(λx. x x) (λy. y)`: closed non-affine duplicating head-redex with closed normal-form value. -/
def selfId : Term := .app (.lam (.app (.var 0) (.var 0))) idTerm

/-- `iter n f x = f (f (... (f x)))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

/-- Church numeral `λf. λx. f^n x`. -/
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

/-- Church numeral applied to the closed normal form `λy. y`. -/
def churchId (n : Nat) : Term := .app (church n) idTerm

abbrev church2Id : Term := churchId 2

private theorem iter_scoped (n : Nat) (hf : f.Scoped d) (hx : x.Scoped d) : (iter n f x).Scoped d := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

private theorem iter_lexicalSites_1 (n : Nat) :
    (Compiler.lexicalSites 1 (iter n (.var 1) (.var 0))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, Compiler.lexicalSites, ih]

theorem selfId_closed : selfId.Closed := by simp [selfId, idTerm, Term.Closed, Term.Scoped]

theorem selfId_step : selfId.nextBeta = some (.app idTerm idTerm) := rfl

theorem selfId_normalizes : selfId.NormalFormOf idTerm :=
  Term.normalizeFor_sound (fuel := 4) (by decide +kernel)

theorem churchId_closed (n : Nat) : (churchId n).Closed :=
  ⟨iter_scoped n (by decide : 1 < 2) (by decide : 0 < 2), Nat.zero_lt_succ _⟩

theorem church2Id_step :
    church2Id.nextBeta = some (.lam (.app idTerm (.app idTerm (.var 0)))) := rfl

theorem church2Id_normalizes : church2Id.NormalFormOf idTerm :=
  Term.normalizeFor_sound (fuel := 6) (by decide +kernel)

private theorem selfId_not_closed_program {b a : Term} (cb : b.Closed)
    (h : selfId = DiscardedSourceHistories.program b a) : False := by
  have hb : b = .app (.var 0) (.var 0) := (Term.lam.inj (Term.app.inj h).1).symm
  subst hb
  exact Nat.not_lt_zero 0 cb.1

theorem selfId_outside_upstream :
    ¬ selfId.Affine ∧ ¬ LampingCommCriterion.Covered selfId ∧ ¬ ConservativeHeadAcceptance.Covered selfId := by
  refine ⟨by simp [selfId, idTerm, Term.Affine, Compiler.lexicalSites], ?_, ?_⟩
  · intro cov
    generalize heq : selfId = s at cov
    cases cov with
    | previous old =>
      cases old with
      | typed _ ty => rw [← heq] at ty; exact selfApp_lam_not_oldTyped ty
      | discard body _ => exact selfId_not_closed_program body.closed heq
    | separate _ sep =>
      rw [← heq] at sep
      obtain ⟨_, _, _, _, ty, apart⟩ := sep
      exact selfApp_lam_not_separated apart ty
    | discard body _ => exact selfId_not_closed_program body.native.1 heq
  · rintro ⟨v, n, cv, nf, head⟩
    generalize heq : selfId = s at head
    cases head with
    | base =>
      rw [← heq] at nf
      have hnb := (Term.nextBeta_none_iff selfId).mpr nf
      rw [selfId_step] at hnb
      cases hnb
    | identity _ => cases heq
    | discard prior _ => exact selfId_not_closed_program (prior.closed cv) heq

private theorem old_typed_var_inv {ctx : Nat → FrozenExpansionTransfer.Ty} {i : Nat}
    {τ : FrozenExpansionTransfer.Ty} (h : FrozenExpansionTransfer.Typed ctx (.var i) τ) :
    ctx i = τ := by cases h; rfl

private theorem iter_oldTyped_not_atom {n : Nat} (hn : 1 ≤ n)
    {ctx : Nat → FrozenExpansionTransfer.Ty} {τ : FrozenExpansionTransfer.Ty}
    (ty : FrozenExpansionTransfer.Typed ctx (iter n (.var 1) (.var 0)) τ) :
    ctx 1 ≠ .atom := by
  cases n with
  | zero => omega
  | succ n =>
    cases ty with
    | @app _ _ a _ _ hf _ _ =>
      have heq : ctx 1 = .arr a τ := old_typed_var_inv hf
      intro hatom
      rw [hatom] at heq
      cases heq

private theorem iter_separated_dom_eq_cod {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    {n : Nat} (hn : 2 ≤ n) {ctx : Nat → Q} {τ : Q}
    (ty : FrozenBetaSimulation.Typed S ctx (iter n (.var 1) (.var 0)) τ) :
    S.dom (ctx 1) = S.cod (ctx 1) := by
  rcases n with _ | _ | n
  · omega
  · omega
  · obtain ⟨k1, _, hf, harg⟩ := fb_typed_app_inv ty
    have hk1 : ctx 1 = k1 := fb_typed_var_inv hf
    obtain ⟨k2, hcod, hf2, _⟩ := fb_typed_app_inv harg
    have hk2 : ctx 1 = k2 := fb_typed_var_inv hf2
    rw [hk1, ← hcod, ← hk2, hk1]

private theorem churchId_not_closed_program {n : Nat} (hn : 1 ≤ n) {b a : Term} (cb : b.Closed)
    (h : churchId n = DiscardedSourceHistories.program b a) : False := by
  have hb : b = .lam (iter n (.var 1) (.var 0)) := (Term.lam.inj (Term.app.inj h).1).symm
  subst hb
  cases n with
  | zero => omega
  | succ n =>
    have hlt : 1 < 1 := cb.1
    omega

/-- For EVERY `n ≥ 2`, `churchId n = (λf. λx. f^n x) (λy. y)` is closed, non-affine,
    and strictly outside `LampingCommCriterion.Covered` and `ConservativeHeadAcceptance.Covered`. -/
theorem churchId_outside_upstream {n : Nat} (hn : 2 ≤ n) :
    (churchId n).Closed ∧ ¬ (churchId n).Affine ∧
    ¬ LampingCommCriterion.Covered (churchId n) ∧
    ¬ ConservativeHeadAcceptance.Covered (churchId n) := by
  have hcountEq : (Compiler.lexicalSites 0 (.lam (iter n (.var 1) (.var 0)))).length = n := by
    simp only [Compiler.lexicalSites, List.length_map, Nat.zero_add, iter_lexicalSites_1]
  refine ⟨churchId_closed n, ?_, ?_, ?_⟩
  · intro aff
    have hcount : (Compiler.lexicalSites 0 (.lam (iter n (.var 1) (.var 0)))).length ≤ 1 := aff.1.2
    rw [hcountEq] at hcount
    omega
  · intro cov
    generalize heq : churchId n = s at cov
    cases cov with
    | previous old =>
      cases old with
      | typed _ ty =>
        rw [← heq] at ty
        cases ty with
        | app hf _ _ =>
          cases hf with
          | lam hbody usage =>
            rcases usage with rfl | once
            · cases hbody with
              | lam hiter _ => exact iter_oldTyped_not_atom (by omega) hiter rfl
            · rw [hcountEq] at once; omega
      | discard body _ => exact churchId_not_closed_program (by omega) body.closed heq
    | separate _ sep =>
      rw [← heq] at sep
      obtain ⟨Q, S, ctx, τ, ty, apart⟩ := sep
      cases ty with
      | @app _ _ k_fn _ hf ha _ =>
        cases hf with
        | lam hbody _ usage =>
          have hneg : 0 < S.neg (S.dom k_fn) := by
            rcases usage with few | pos
            · rw [hcountEq] at few; omega
            · exact pos
          cases hbody with
          | lam hiter _ _ =>
            have hdomcod : S.dom (S.dom k_fn) = S.cod (S.dom k_fn) := iter_separated_dom_eq_cod hn hiter
            cases ha with
            | lam _ hlam _ =>
              have hsplit := hlam hneg
              have hpos : 0 < S.pos (S.dom (S.dom k_fn)) := hsplit.1
              have hneg2 : 0 < S.neg (S.cod (S.dom k_fn)) := hsplit.2.1
              rw [← hdomcod] at hneg2
              rcases apart (S.dom (S.dom k_fn)) with z | z <;> omega
    | discard body _ => exact churchId_not_closed_program (by omega) body.native.1 heq
  · rintro ⟨v, k, cv, nf, head⟩
    generalize heq : churchId n = s at head
    cases head with
    | base =>
      rw [← heq] at nf
      have hnb := (Term.nextBeta_none_iff (churchId n)).mpr nf
      change some _ = none at hnb
      cases hnb
    | identity _ => cases heq
    | discard prior _ => exact churchId_not_closed_program (by omega) (prior.closed cv) heq

/-! ### Complete Acceptance of `selfId` and `church2Id` under BOTH `SourceBindingAgreement.Read` AND Confirmed `CommRowSourceHistory` -/

private def selfIdRun :=
  ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 10 (refInit allLAPP selfId)

private def church2IdRun :=
  ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 12 (refInit allLAPP church2Id)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem selfId_lex_check :
    selfIdRun.any (fun s => SingleIdentityScheduleAudit.check 1 s.past.reverse) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem selfId_audit_check :
    selfIdRun.map FrozenBetaSimulation.LambdaSpine.audit = some (8, 1, 1, 0, some idTerm) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem church2Id_lex_check :
    church2IdRun.any (fun s => SingleIdentityScheduleAudit.check 1 s.past.reverse) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem church2Id_audit_check :
    church2IdRun.map FrozenBetaSimulation.LambdaSpine.audit = some (10, 1, 1, 0, some idTerm) := by
  decide +kernel

/-- `(λx. x x) (λy. y)` is completely discharged under `SourceBindingAgreement.Read`:
    strictly outside upstream `O4` coverage, reaches `NoActivePair` and `frontier` in 8 steps
    (1 `LAM×DUP−`, 1 `ANN`, 0 `COMM`), and reads the exact β-normal form `λy. y`. -/
theorem selfId_accepted_lexical :
    selfId.nextBeta = some (.app idTerm idTerm) ∧
    selfId.NormalFormOf idTerm ∧
    NativeCoverageTree.Covered (FrozenBetaSimulation.LambdaSpine.lexicalSearch.lookup 1)
      FrontCopyFanHistory.compareRequests (refInit allLAPP selfId) ∧
    FrozenHalt SourceBindingAgreement.Read selfId ∧
    frontier SourceBindingAgreement.Read selfId ∧
    ∃ fs z, Trace (Fires SourceBindingAgreement.Read selfId) fs (refInit allLAPP selfId) z ∧
      NoActivePair nativeSignature z.net ∧ fs.length = 8 ∧ ReadsRoot z.net idTerm := by
  obtain ⟨z, done_, obs⟩ := Option.map_eq_some_iff.mp selfId_audit_check
  obtain ⟨⟨_, _, steps⟩, stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs, tr, _⟩ := steps.labels
  have hist : z.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  have backwards : z.past.reverse = fs := by simp [hist]
  have seen := selfId_lex_check
  rw [done_] at seen
  have ok : FrozenBetaSimulation.LambdaSpine.lexicalSearch.check 1 fs = true := backwards ▸ seen
  have htr : Trace (Fires SourceBindingAgreement.Read selfId) fs (refInit allLAPP selfId) z :=
    (FrozenBetaSimulation.LambdaSpine.lexicalSearch.trace_iff SourceReadJoin.compatible selfId_closed tr).mpr ⟨1, ok⟩
  have hhalt : FrozenHalt SourceBindingAgreement.Read selfId :=
    ⟨fs, z, htr, (ReferenceCertificate.stopped_iff _ z).mpr stop⟩
  obtain ⟨len, _, _, _, root⟩ := (show z.past.length = 8 ∧
      z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = 1 ∧
      z.past.countP (fun f => f.action.pairing == some true) = 1 ∧
      z.past.countP (fun f => f.action.pairing == some false) = 0 ∧
      Readback.graphRoot? (graphOf z.net) = some idTerm from
    by simpa only [FrozenBetaSimulation.LambdaSpine.audit, Prod.mk.injEq] using obs)
  exact ⟨selfId_step, selfId_normalizes,
    (BoundedTableCoverage.check_iff FrozenBetaSimulation.LambdaSpine.lexicalSearch SourceReadJoin.compatible
      selfId_closed tr stop).mp ok,
    hhalt, (NativeFanFreeCleanup.frozen_halt_iff _ selfId_closed).mp hhalt,
    fs, z, htr, (ref_terminal_iff _ z).mp stop, by simpa [hist] using len,
    (Readback.graphRoot_spec _ _).mpr root⟩

/-- `(λf. λx. f (f x)) (λy. y)` (`church2Id`) is completely discharged under `SourceBindingAgreement.Read`:
    strictly outside upstream `O4` coverage, reaches `NoActivePair` and `frontier` in 10 steps
    (1 `LAM×DUP−`, 1 `ANN`, 0 `COMM`), and reads the exact β-normal form `λy. y`. -/
theorem church2Id_accepted_lexical :
    church2Id.nextBeta = some (.lam (.app idTerm (.app idTerm (.var 0)))) ∧
    church2Id.NormalFormOf idTerm ∧
    NativeCoverageTree.Covered (FrozenBetaSimulation.LambdaSpine.lexicalSearch.lookup 1)
      FrontCopyFanHistory.compareRequests (refInit allLAPP church2Id) ∧
    FrozenHalt SourceBindingAgreement.Read church2Id ∧
    frontier SourceBindingAgreement.Read church2Id ∧
    ∃ fs z, Trace (Fires SourceBindingAgreement.Read church2Id) fs (refInit allLAPP church2Id) z ∧
      NoActivePair nativeSignature z.net ∧ fs.length = 10 ∧ ReadsRoot z.net idTerm := by
  obtain ⟨z, done_, obs⟩ := Option.map_eq_some_iff.mp church2Id_audit_check
  obtain ⟨⟨_, _, steps⟩, stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs, tr, _⟩ := steps.labels
  have hist : z.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  have backwards : z.past.reverse = fs := by simp [hist]
  have seen := church2Id_lex_check
  rw [done_] at seen
  have ok : FrozenBetaSimulation.LambdaSpine.lexicalSearch.check 1 fs = true := backwards ▸ seen
  have htr : Trace (Fires SourceBindingAgreement.Read church2Id) fs (refInit allLAPP church2Id) z :=
    (FrozenBetaSimulation.LambdaSpine.lexicalSearch.trace_iff SourceReadJoin.compatible (churchId_closed 2) tr).mpr ⟨1, ok⟩
  have hhalt : FrozenHalt SourceBindingAgreement.Read church2Id :=
    ⟨fs, z, htr, (ReferenceCertificate.stopped_iff _ z).mpr stop⟩
  obtain ⟨len, _, _, _, root⟩ := (show z.past.length = 10 ∧
      z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = 1 ∧
      z.past.countP (fun f => f.action.pairing == some true) = 1 ∧
      z.past.countP (fun f => f.action.pairing == some false) = 0 ∧
      Readback.graphRoot? (graphOf z.net) = some idTerm from
    by simpa only [FrozenBetaSimulation.LambdaSpine.audit, Prod.mk.injEq] using obs)
  exact ⟨church2Id_step, church2Id_normalizes,
    (BoundedTableCoverage.check_iff FrozenBetaSimulation.LambdaSpine.lexicalSearch SourceReadJoin.compatible
      (churchId_closed 2) tr stop).mp ok,
    hhalt, (NativeFanFreeCleanup.frozen_halt_iff _ (churchId_closed 2)).mp hhalt,
    fs, z, htr, (ref_terminal_iff _ z).mp stop, by simpa [hist] using len,
    (Readback.graphRoot_spec _ _).mpr root⟩

/-! ### Discharging `selfId` and `church2Id` under `LampingCommCriterion.reader OmegaCommHistories.base` -/

private def selfIdStart := refInit allLAPP selfId
private def selfIdAt5 := Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) 5 selfIdStart
private def church2IdStart := refInit allLAPP church2Id
private def church2IdAt6 := Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) 6 church2IdStart

private theorem selects_of_tables_any {P : CompletePortLamping.PortMap} {t : Term} (ct : t.Closed)
    {g : Net Tag} {k : CompleteMeetingKeys.Key} {xs : List Source.Addr} {d : Bool}
    (h : (CommHistorySearch.tables P t g k xs).any (fun w => BindingChoice.select w == some d) = true) :
    CompleteKeyDecisions.Selects (CommRowSourceHistory.reports P) t g k d := by
  obtain ⟨w, hmem, hsel⟩ := List.any_eq_true.mp h
  exact ⟨xs, w, (CommHistorySearch.mem_tables ct).mp hmem, beq_iff_eq.mp hsel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem selfId_confirmed_key_check :
    (CompleteMeetingKeys.key selfId selfIdAt5 12 13).any (fun k =>
      (CommHistorySearch.tables OmegaCommHistories.base selfId selfIdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base selfId selfIdStart.net k)
        [] (FiniteSourceHistory.initial selfId) 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem church2Id_confirmed_key_check :
    (CompleteMeetingKeys.key church2Id church2IdAt6 17 18).any (fun k =>
      (CommHistorySearch.tables OmegaCommHistories.base church2Id church2IdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base church2Id church2IdStart.net k)
        [] (FiniteSourceHistory.initial church2Id) 5) = true := by
  decide +kernel

/-- At `selfId`'s unique fan meeting (step 5, pair `(12, 13)`), confirmed `CommRowSourceHistory`
    uniquely justifies `ANN` (`true`) across the entire source reduction tree. -/
theorem selfId_confirmed_ann (b : Bool) :
    Justifies (LampingCommCriterion.reader OmegaCommHistories.base) selfId selfIdAt5 12 13 b ↔ b = true := by
  have ⟨k, hk, hboth⟩ : ∃ k, CompleteMeetingKeys.key selfId selfIdAt5 12 13 = some k ∧
      (CommHistorySearch.tables OmegaCommHistories.base selfId selfIdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) = true ∧
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base selfId selfIdStart.net k)
        [] (FiniteSourceHistory.initial selfId) 4 = true := by
    cases h : CompleteMeetingKeys.key selfId selfIdAt5 12 13 with
    | none => have c := selfId_confirmed_key_check; rw [h] at c; cases c
    | some k =>
      have c := selfId_confirmed_key_check; rw [h] at c
      simp only [Option.any_some, Bool.and_eq_true] at c
      exact ⟨k, rfl, c.1, c.2⟩
  have hinit : selfIdAt5.initialNet = selfIdStart.net := by
    obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests 5 selfIdStart
    exact RefState.initialNet_of_steps pre
  have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
      selfId selfIdStart.net k true :=
    ((CommHistoryCompatibility.finite_ann_iff selfId_closed).mp
      ⟨selects_of_tables_any selfId_closed hboth.1, 4, hboth.2⟩).2
  rw [CompleteKeyDecisions.at_key hk, hinit]
  exact ⟨fun h => BindingReportSupport.unique h hsel, fun e => e ▸ hsel⟩

/-- At `church2Id`'s unique fan meeting (step 6, pair `(17, 18)`), confirmed `CommRowSourceHistory`
    uniquely justifies `ANN` (`true`) across the entire source reduction tree. -/
theorem church2Id_confirmed_ann (b : Bool) :
    Justifies (LampingCommCriterion.reader OmegaCommHistories.base) church2Id church2IdAt6 17 18 b ↔ b = true := by
  have ⟨k, hk, hboth⟩ : ∃ k, CompleteMeetingKeys.key church2Id church2IdAt6 17 18 = some k ∧
      (CommHistorySearch.tables OmegaCommHistories.base church2Id church2IdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) = true ∧
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base church2Id church2IdStart.net k)
        [] (FiniteSourceHistory.initial church2Id) 5 = true := by
    cases h : CompleteMeetingKeys.key church2Id church2IdAt6 17 18 with
    | none => have c := church2Id_confirmed_key_check; rw [h] at c; cases c
    | some k =>
      have c := church2Id_confirmed_key_check; rw [h] at c
      simp only [Option.any_some, Bool.and_eq_true] at c
      exact ⟨k, rfl, c.1, c.2⟩
  have hinit : church2IdAt6.initialNet = church2IdStart.net := by
    obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests 6 church2IdStart
    exact RefState.initialNet_of_steps pre
  have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
      church2Id church2IdStart.net k true :=
    ((CommHistoryCompatibility.finite_ann_iff (churchId_closed 2)).mp
      ⟨selects_of_tables_any (churchId_closed 2) hboth.1, 5, hboth.2⟩).2
  rw [CompleteKeyDecisions.at_key hk, hinit]
  exact ⟨fun h => BindingReportSupport.unique h hsel, fun e => e ▸ hsel⟩

/-- Local site-level stability predicate: `StableBindings R P ↔ ∀ s, SiteStable R s`. -/
def SiteStable (R : Reader) {P : Inputs} (s : Site R P) : Prop :=
  ∃ xs w, R s.term s.state s.positive s.negative xs w ∧ Ready w ∧
    ∀ ys z, R s.term s.state s.positive s.negative ys z → Ready z →
      (BindingChoice.binding z false true ↔ BindingChoice.binding w false true)

theorem stableBindings_iff_siteStable (R : Reader) (P : Inputs) :
    StableBindings R P ↔ ∀ s : Site R P, SiteStable R s := Iff.rfl

private theorem siteStable_of_unique_allows {R : Reader} {P : Inputs} (s : Site R P)
    {d : Bool} (huniq : ∀ b, s.allows b ↔ d = b) : SiteStable R s := by
  obtain ⟨xs, w, hread, hpick⟩ := (huniq d).mpr rfl
  exact ⟨xs, w, hread, (LampingReportAgreement.ready_iff w).mpr (Option.isSome_iff_exists.mpr ⟨d, hpick⟩),
    fun ys z hz hrz => (LampingReportAgreement.all_histories s hread hpick).mp huniq ys z hz
      ((LampingReportAgreement.ready_iff z).mp hrz)⟩

private def selfIdAt (n : Nat) : RefState :=
  Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) n selfIdStart

private def church2IdAt (n : Nat) : RefState :=
  Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) n church2IdStart

private theorem repeat_add (f : α → α) (a b : Nat) (x : α) :
    Nat.repeat f b (Nat.repeat f a x) = Nat.repeat f (a + b) x := by
  induction b with
  | zero => rfl
  | succ b ih => simp [Nat.repeat, ih]

private theorem refFire_past {o : Oracle} {r u : RefState} {f : Frame}
    (h : RefFire o r f u) : u.past = f :: r.past := by cases h; rfl

private theorem repeat_slice_trace (o : Oracle) (s : RefState) (a len : Nat)
    (en : ∀ j, j < len → (ReferenceDriver.next o (Nat.repeat (ReferenceDriver.tick o) (a + j) s)).isSome = true) :
    ∃ fs, Trace (RefFire o) fs (Nat.repeat (ReferenceDriver.tick o) a s)
      (Nat.repeat (ReferenceDriver.tick o) (a + len) s) ∧ fs.length = len := by
  have hsteps : Steps (RefStep o) len (Nat.repeat (ReferenceDriver.tick o) a s)
      (Nat.repeat (ReferenceDriver.tick o) len (Nat.repeat (ReferenceDriver.tick o) a s)) :=
    ReferenceDriver.repeat_steps o len (Nat.repeat (ReferenceDriver.tick o) a s) (fun j hj => by
      rw [repeat_add]
      exact en j hj)
  rw [repeat_add] at hsteps
  obtain ⟨fs, tr, hlen⟩ := hsteps.labels
  exact ⟨fs, tr, hlen⟩

private theorem past_prefix_plain {o : Oracle} {r s : RefState} {fs : List Frame}
    (tr : Trace (RefFire o) fs r s)
    (hall : (s.past.take fs.length).all (fun f => f.action.pairing.isNone) = true) :
    ∀ f ∈ fs, f.action.pairing = none := by
  have hpast := FixedReference.past_of_trace tr
  rw [hpast, List.take_left' (by simp)] at hall
  intro f hf
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hall f (List.mem_reverse.mpr hf))

private def selfIdStep5Check : Bool :=
  match (selfIdAt 6).past with
  | f :: _ => f.positiveId == 12 && f.negativeId == 13 && f.action.pairing == some true
  | [] => false

private def church2IdStep6Check : Bool :=
  match (church2IdAt 7).past with
  | f :: _ => f.positiveId == 17 && f.negativeId == 18 && f.action.pairing == some true
  | [] => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem selfId_confirmed_steps_check :
    (((List.range 8).all fun i => (ReferenceDriver.next FrontCopyFanHistory.compareRequests (selfIdAt i)).isSome) &&
    ((selfIdAt 5).past.all fun f => f.action.pairing.isNone) &&
    (ReferenceDriver.next FrontCopyFanHistory.compareRequests (selfIdAt 8)).isNone &&
    (((selfIdAt 8).past.take 2).all fun f => f.action.pairing.isNone) &&
    (Readback.graphRoot? (graphOf (selfIdAt 8).net) == some idTerm) &&
    selfIdStep5Check) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem church2Id_confirmed_steps_check :
    (((List.range 10).all fun i => (ReferenceDriver.next FrontCopyFanHistory.compareRequests (church2IdAt i)).isSome) &&
    ((church2IdAt 6).past.all fun f => f.action.pairing.isNone) &&
    (ReferenceDriver.next FrontCopyFanHistory.compareRequests (church2IdAt 10)).isNone &&
    (((church2IdAt 10).past.take 3).all fun f => f.action.pairing.isNone) &&
    (Readback.graphRoot? (graphOf (church2IdAt 10).net) == some idTerm) &&
    church2IdStep6Check) = true := by
  decide +kernel

/-- Complete end-to-end discharge of `selfId = (λx. x x) (λy. y)` under upstream's canonical
    confirmed reader `LampingCommCriterion.reader OmegaCommHistories.base`:
    proves `FrozenHalt`, `frontier`, exact β-normal readback `λy. y`, and `SiteStable` at
    the unique `ANN` site `(12, 13)`. -/
theorem selfId_accepted_confirmed :
    let R := LampingCommCriterion.reader OmegaCommHistories.base
    FrozenHalt R selfId ∧ frontier R selfId ∧
    (∃ fs z, Trace (Fires R selfId) fs selfIdStart z ∧
      NoActivePair nativeSignature z.net ∧ fs.length = 8 ∧ ReadsRoot z.net idTerm) ∧
    (∃ s : Site R closedInputs, s.term = selfId ∧ s.state = selfIdAt5 ∧
      s.positive = 12 ∧ s.negative = 13 ∧ SiteStable R s) := by
  dsimp only
  let o := FrontCopyFanHistory.compareRequests
  let R := LampingCommCriterion.reader OmegaCommHistories.base
  have hc := selfId_confirmed_steps_check
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hen, hplain5⟩, hstop8⟩, hplainTail⟩, hroot⟩, hstep5⟩ := hc
  obtain ⟨fs1, tr1, len1⟩ := (ReferenceDriver.repeat_steps o 5 selfIdStart (fun j hj => hen j (by omega))).labels
  have htr1Plain : ∀ f ∈ fs1, f.action.pairing = none := by
    have htake : (selfIdAt 5).past.take fs1.length = (selfIdAt 5).past := by
      have hp := FixedReference.past_of_trace tr1
      have hlen : (selfIdAt 5).past.length = fs1.length := by
        simpa [selfIdAt, selfIdStart, refInit] using congrArg List.length hp
      rw [← hlen, List.take_length]
    exact past_prefix_plain tr1 (by
      change ((selfIdAt 5).past.take fs1.length).all (fun f => f.action.pairing.isNone) = true
      rw [htake]
      exact List.all_eq_true.mpr (fun f hf => Option.isNone_iff_eq_none.mpr (hplain5 f hf)))
  have hrep1 : Trace (Fires R selfId) fs1 selfIdStart (selfIdAt 5) :=
    FrozenExpansionTransfer.report_trace tr1 htr1Plain
  obtain ⟨u6, hnext5⟩ := Option.isSome_iff_exists.mp (hen 5 (by omega))
  have hstep5Step : RefStep o (selfIdAt 5) u6 := ReferenceDriver.next_step hnext5
  have hu6Eq : u6 = selfIdAt 6 := by
    have ht : selfIdAt 6 = ReferenceDriver.tick o (selfIdAt 5) := rfl
    rw [ht]; unfold ReferenceDriver.tick; rw [hnext5]; rfl
  rw [hu6Eq] at hstep5Step
  obtain ⟨f5, hfire5⟩ := hstep5Step
  have hpast6 : (selfIdAt 6).past = f5 :: (selfIdAt 5).past := refFire_past hfire5
  unfold selfIdStep5Check at hstep5
  rw [hpast6] at hstep5
  simp only [Bool.and_eq_true, beq_iff_eq] at hstep5
  obtain ⟨⟨hpos5, hneg5⟩, hpair5⟩ := hstep5
  have hfire5R : Fires R selfId (selfIdAt 5) f5 (selfIdAt 6) :=
    SourceTableSemantics.of_justified hfire5 (fun d hd => by
      have hdeq : d = true := Option.some.inj (hd.symm.trans hpair5)
      rw [hpos5, hneg5, hdeq]
      exact (selfId_confirmed_ann true).mpr rfl)
  obtain ⟨fs2, tr2, len2⟩ := repeat_slice_trace o selfIdStart 6 2 (fun j hj => hen (6 + j) (by omega))
  have htr2Plain : ∀ f ∈ fs2, f.action.pairing = none :=
    past_prefix_plain tr2 (by
      change ((selfIdAt 8).past.take fs2.length).all (fun f => f.action.pairing.isNone) = true
      rw [len2]
      exact List.all_eq_true.mpr (fun f hf => Option.isNone_iff_eq_none.mpr (hplainTail f hf)))
  have hrep2 : Trace (Fires R selfId) fs2 (selfIdAt 6) (selfIdAt 8) :=
    FrozenExpansionTransfer.report_trace tr2 htr2Plain
  have hfull : Trace (Fires R selfId) (fs1 ++ f5 :: fs2) selfIdStart (selfIdAt 8) :=
    hrep1.append (.cons hfire5R hrep2)
  have hterm8 : Terminal (RefStep o) (selfIdAt 8) := ReferenceDriver.next_none.mp hstop8
  have hhalt : FrozenHalt R selfId := ⟨_, _, hfull, (ReferenceCertificate.stopped_iff o _).mpr hterm8⟩
  have hlive5 : HistoryOracle.LiveFan selfIdAt5 12 13 := by
    have hl := SourcePrefixReplay.fan_active hfire5 hpair5
    simpa [hpos5, hneg5, selfIdAt5, selfIdAt] using hl
  let site5 : Site R closedInputs := ⟨allLAPP, selfId, selfId_closed, fs1, selfIdAt5, 12, 13, hrep1, hlive5⟩
  have hstable5 : SiteStable R site5 := siteStable_of_unique_allows site5 (fun b =>
    (selfId_confirmed_ann b).trans eq_comm)
  exact ⟨hhalt, (NativeFanFreeCleanup.frozen_halt_iff R selfId_closed).mp hhalt,
    ⟨fs1 ++ f5 :: fs2, selfIdAt 8, hfull, (ref_terminal_iff o _).mp hterm8,
      by simp [len1, len2], (Readback.graphRoot_spec _ _).mpr hroot⟩,
    ⟨site5, rfl, rfl, rfl, rfl, hstable5⟩⟩

/-- Complete end-to-end discharge of `church2Id = (λf. λx. f (f x)) (λy. y)` under upstream's
    canonical confirmed reader `LampingCommCriterion.reader OmegaCommHistories.base`:
    proves `FrozenHalt`, `frontier`, exact β-normal readback `λy. y`, and `SiteStable` at
    the unique `ANN` site `(17, 18)`. -/
theorem church2Id_accepted_confirmed :
    let R := LampingCommCriterion.reader OmegaCommHistories.base
    FrozenHalt R church2Id ∧ frontier R church2Id ∧
    (∃ fs z, Trace (Fires R church2Id) fs church2IdStart z ∧
      NoActivePair nativeSignature z.net ∧ fs.length = 10 ∧ ReadsRoot z.net idTerm) ∧
    (∃ s : Site R closedInputs, s.term = church2Id ∧ s.state = church2IdAt6 ∧
      s.positive = 17 ∧ s.negative = 18 ∧ SiteStable R s) := by
  dsimp only
  let o := FrontCopyFanHistory.compareRequests
  let R := LampingCommCriterion.reader OmegaCommHistories.base
  have hc := church2Id_confirmed_steps_check
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hen, hplain6⟩, hstop10⟩, hplainTail⟩, hroot⟩, hstep6⟩ := hc
  obtain ⟨fs1, tr1, len1⟩ := (ReferenceDriver.repeat_steps o 6 church2IdStart (fun j hj => hen j (by omega))).labels
  have htr1Plain : ∀ f ∈ fs1, f.action.pairing = none := by
    have htake : (church2IdAt 6).past.take fs1.length = (church2IdAt 6).past := by
      have hp := FixedReference.past_of_trace tr1
      have hlen : (church2IdAt 6).past.length = fs1.length := by
        simpa [church2IdAt, church2IdStart, refInit] using congrArg List.length hp
      rw [← hlen, List.take_length]
    exact past_prefix_plain tr1 (by
      change ((church2IdAt 6).past.take fs1.length).all (fun f => f.action.pairing.isNone) = true
      rw [htake]
      exact List.all_eq_true.mpr (fun f hf => Option.isNone_iff_eq_none.mpr (hplain6 f hf)))
  have hrep1 : Trace (Fires R church2Id) fs1 church2IdStart (church2IdAt 6) :=
    FrozenExpansionTransfer.report_trace tr1 htr1Plain
  obtain ⟨u7, hnext6⟩ := Option.isSome_iff_exists.mp (hen 6 (by omega))
  have hstep6Step : RefStep o (church2IdAt 6) u7 := ReferenceDriver.next_step hnext6
  have hu7Eq : u7 = church2IdAt 7 := by
    have ht : church2IdAt 7 = ReferenceDriver.tick o (church2IdAt 6) := rfl
    rw [ht]; unfold ReferenceDriver.tick; rw [hnext6]; rfl
  rw [hu7Eq] at hstep6Step
  obtain ⟨f6, hfire6⟩ := hstep6Step
  have hpast7 : (church2IdAt 7).past = f6 :: (church2IdAt 6).past := refFire_past hfire6
  unfold church2IdStep6Check at hstep6
  rw [hpast7] at hstep6
  simp only [Bool.and_eq_true, beq_iff_eq] at hstep6
  obtain ⟨⟨hpos6, hneg6⟩, hpair6⟩ := hstep6
  have hfire6R : Fires R church2Id (church2IdAt 6) f6 (church2IdAt 7) :=
    SourceTableSemantics.of_justified hfire6 (fun d hd => by
      have hdeq : d = true := Option.some.inj (hd.symm.trans hpair6)
      rw [hpos6, hneg6, hdeq]
      exact (church2Id_confirmed_ann true).mpr rfl)
  obtain ⟨fs2, tr2, len2⟩ := repeat_slice_trace o church2IdStart 7 3 (fun j hj => hen (7 + j) (by omega))
  have htr2Plain : ∀ f ∈ fs2, f.action.pairing = none :=
    past_prefix_plain tr2 (by
      change ((church2IdAt 10).past.take fs2.length).all (fun f => f.action.pairing.isNone) = true
      rw [len2]
      exact List.all_eq_true.mpr (fun f hf => Option.isNone_iff_eq_none.mpr (hplainTail f hf)))
  have hrep2 : Trace (Fires R church2Id) fs2 (church2IdAt 7) (church2IdAt 10) :=
    FrozenExpansionTransfer.report_trace tr2 htr2Plain
  have hfull : Trace (Fires R church2Id) (fs1 ++ f6 :: fs2) church2IdStart (church2IdAt 10) :=
    hrep1.append (.cons hfire6R hrep2)
  have hterm10 : Terminal (RefStep o) (church2IdAt 10) := ReferenceDriver.next_none.mp hstop10
  have hhalt : FrozenHalt R church2Id := ⟨_, _, hfull, (ReferenceCertificate.stopped_iff o _).mpr hterm10⟩
  have hlive6 : HistoryOracle.LiveFan church2IdAt6 17 18 := by
    have hl := SourcePrefixReplay.fan_active hfire6 hpair6
    simpa [hpos6, hneg6, church2IdAt6, church2IdAt] using hl
  let site6 : Site R closedInputs := ⟨allLAPP, church2Id, churchId_closed 2, fs1, church2IdAt6, 17, 18, hrep1, hlive6⟩
  have hstable6 : SiteStable R site6 := siteStable_of_unique_allows site6 (fun b =>
    (church2Id_confirmed_ann b).trans eq_comm)
  exact ⟨hhalt, (NativeFanFreeCleanup.frozen_halt_iff R (churchId_closed 2)).mp hhalt,
    ⟨fs1 ++ f6 :: fs2, church2IdAt 10, hfull, (ref_terminal_iff o _).mp hterm10,
      by simp [len1, len2], (Readback.graphRoot_spec _ _).mpr hroot⟩,
    ⟨site6, rfl, rfl, rfl, rfl, hstable6⟩⟩

/-! ## Section 3: Strict `O1` (`StableBindings`) Expansion — Arbitrary-Depth Delayed Nested COMM Cascades -/

/-! ### 3A. Arbitrary-Depth Delayed Nested COMM Cascade (Extending `CommCopiedBinding.two_rows_binding`) -/

private theorem bornLabels_lookup_lt {book : Lineage.Labels} {f : Frame} {patch : Net Tag}
    {id : Nat} (hlt : id < f.before.nextId) :
    (Lineage.bornLabels book f patch).lookup id = none := by
  unfold Lineage.bornLabels
  induction patch.nodes with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨n, tag⟩ := hd
    cases h : Lineage.newborn book f patch n with
    | none => simpa [h] using ih
    | some lbl =>
      have hne : (id == f.before.nextId + n) = false := by
        simp [beq_eq_false_iff_ne]; omega
      simpa [h, List.lookup_cons, hne] using ih

private theorem filter_lookup_of_pred {xs : List (Nat × α)} {p : Nat × α → Bool}
    {id : Nat} (hp : ∀ v, p (id, v) = true) :
    (xs.filter p).lookup id = xs.lookup id := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨n, v⟩ := hd
    by_cases eq : id = n
    · subst n
      simp [hp v]
    · have hne : (id == n) = false := by simp [beq_eq_false_iff_ne, eq]
      cases hpn : p (n, v) <;> simp [hpn, List.lookup_cons, hne, ih]

/-- `Lineage.history` preserves the label of any resident node untouched by a `RefFire` step. -/
theorem lineage_lookup_preserved_step {I : Lineage.Input}
    (step : RefFire o r f u) {id : Nat} {tag : Tag}
    (mem : (id, tag) ∈ r.net.nodes) (hp : id ≠ f.positiveId) (hn : id ≠ f.negativeId) :
    (id, tag) ∈ u.net.nodes ∧
    (Lineage.history I u.past).lookup id = (Lineage.history I r.past).lookup id := by
  have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem mem
  cases step with
  | @fire i j a b rhs live rule =>
    have hpi : id ≠ i := hp
    have hnj : id ≠ j := hn
    refine ⟨contract_retains_node mem hpi hnj, ?_⟩
    simp only [Lineage.history, Lineage.transport]
    have hpred : ∀ v : Lineage.Label,
        (fun x : Nat × Lineage.Label => x.1 != i && x.1 != j) (id, v) = true := by
      intro _; simp [hpi, hnj]
    cases hpatch : nativeRhs ((frameOf o r i j a b).action.pairing.getD false)
        (frameOf o r i j a b).action.positive (frameOf o r i j a b).action.negative with
    | none => exact filter_lookup_of_pred hpred
    | some patch =>
      rw [List.lookup_append, bornLabels_lookup_lt hlt, Option.none_or]
      exact filter_lookup_of_pred hpred

/-- `Lineage.history` preserves the label of any resident node across an arbitrary
    non-consuming trace `Trace (RefFire o) fs r s`. -/
theorem lineage_lookup_preserved_trace {I : Lineage.Input}
    (tr : Trace (RefFire o) fs r s) {id : Nat} {tag : Tag}
    (mem : (id, tag) ∈ r.net.nodes)
    (untouched : ∀ f ∈ fs, id ≠ f.positiveId ∧ id ≠ f.negativeId) :
    (id, tag) ∈ s.net.nodes ∧
    (Lineage.history I s.past).lookup id = (Lineage.history I r.past).lookup id := by
  induction tr with
  | nil => exact ⟨mem, rfl⟩
  | cons edge _ ih =>
    have h1 := untouched _ List.mem_cons_self
    obtain ⟨mem1, eq1⟩ := lineage_lookup_preserved_step edge mem h1.1 h1.2
    obtain ⟨mem2, eq2⟩ := ih mem1 (fun f hf => untouched f (List.mem_cons_of_mem _ hf))
    exact ⟨mem2, eq2.trans eq1⟩

/-- `BilateralPortAncestry.origin` is likewise preserved across any non-consuming trace. -/
theorem origin_preserved_trace {base : Nat → Option SourceForkRequests.Request}
    (tr : Trace (RefFire o) fs r s) {id : Nat} {tag : Tag}
    (mem : (id, tag) ∈ r.net.nodes)
    (untouched : ∀ f ∈ fs, id ≠ f.positiveId ∧ id ≠ f.negativeId) :
    (id, tag) ∈ s.net.nodes ∧
    BilateralPortAncestry.origin base s.past id = BilateralPortAncestry.origin base r.past id := by
  induction tr with
  | nil => exact ⟨mem, rfl⟩
  | @cons r' f' u' fs' s' edge _ ih =>
    have h1 := untouched _ List.mem_cons_self
    have hlt : id < r'.net.nextId := Net.lt_nextId_of_mem mem
    cases edge with
    | @fire i j a b rhs live rule =>
      have mem1 : (id, tag) ∈ (contract nativeSignature r'.net i j a b rhs).nodes :=
        contract_retains_node mem h1.1 h1.2
      have hne : ¬ (id = i ∨ id = j) := fun h => h.elim h1.1 h1.2
      have eq1 : BilateralPortAncestry.origin base (frameOf o r' i j a b :: r'.past) id =
          BilateralPortAncestry.origin base r'.past id := by
        simp [BilateralPortAncestry.origin, frameOf, hlt, hne]
      obtain ⟨mem2, eq2⟩ := ih mem1 (fun f hf => untouched f (List.mem_cons_of_mem _ hf))
      exact ⟨mem2, eq2.trans eq1⟩

/-- Compose `CommCopiedBinding.requestCopy` over an ordered list of COMM branch marks
    (left-to-right in execution order). -/
def foldRequestCopy : List Development.Mark → Lineage.Request → Lineage.Request
  | [], orig => orig
  | u :: us, orig => foldRequestCopy us (CommCopiedBinding.requestCopy u orig)

/-- Compose `CommCopiedBinding.copy` over the same ordered list of COMM branch marks. -/
def foldCopy : List Development.Mark → Development.Marked → Development.Marked
  | [], s => s
  | u :: us, s => foldCopy us (CommCopiedBinding.copy u s)

theorem foldRequestCopy_append (us vs : List Development.Mark) (orig : Lineage.Request) :
    foldRequestCopy (us ++ vs) orig = foldRequestCopy vs (foldRequestCopy us orig) := by
  induction us generalizing orig with
  | nil => rfl
  | cons u us ih => exact ih _

theorem foldCopy_append (us vs : List Development.Mark) (s : Development.Marked) :
    foldCopy (us ++ vs) s = foldCopy vs (foldCopy us s) := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => exact ih _

/-- An arbitrary-depth delayed nested COMM cascade: starting from a resident `.dupNeg` fork
    `(r₀, id₀)` with lineage `orig`, any sequence of (non-consuming delay trace + COMM firing
    on the surviving row node, choosing row `k : Bool`) tracks the composed branch marks. -/
inductive DelayedCommCascade (I : Lineage.Input) :
    RefState → Nat → Lineage.Request → List Development.Mark → RefState → Nat → Prop where
  | base {r id orig}
      (resident : (id, .dupNeg) ∈ r.net.nodes)
      (label : (Lineage.history I r.past).lookup id = some (.fork orig)) :
      DelayedCommCascade I r id orig [] r id
  | step {r₀ id₀ orig uses r₁ id₁ mid u ds o₁ o₂ h q} (k : Bool)
      (prior : DelayedCommCascade I r₀ id₀ orig uses r₁ id₁)
      (delay : Trace (RefFire o₁) ds r₁ mid)
      (untouched : ∀ f ∈ ds, id₁ ≠ f.positiveId ∧ id₁ ≠ f.negativeId)
      (fire : RefFire o₂ mid h u)
      (isComm : h.action = CommInstalledPorts.comm)
      (feeds : h.negativeId = id₁)
      (posReq : ((Lineage.history I mid.past).lookup h.positiveId).bind Lineage.Label.request = some q) :
      DelayedCommCascade I r₀ id₀ orig (uses ++ [q.branch k]) u (h.before.nextId + k.toNat)

private theorem mem_of_lookup_some {α : Type} {xs : List (Nat × α)} {n : Nat} {v : α}
    (h : xs.lookup n = some v) : (n, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨m, w⟩ := hd
    by_cases eq : n = m
    · subst m
      simp only [List.lookup_cons_self] at h
      cases h
      exact List.mem_cons_self
    · have hne : (n == m) = false := by simp [beq_eq_false_iff_ne, eq]
      simp only [List.lookup_cons, hne] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Arbitrary-depth generalization of `CommCopiedBinding.two_rows_binding`:
    any `k`-level delayed nested COMM cascade (with arbitrary non-consuming intervening traces)
    preserves `.dupNeg` residency, derives the exact folded fork lineage label, and tracks
    any initial lexical wire `(v, a)` through all `k` composed source copies. -/
theorem DelayedCommCascade.binding_sound {I : Lineage.Input}
    (cas : DelayedCommCascade I r₀ id₀ orig uses rₖ idₖ)
    {s : Development.Marked} {v a : Source.Addr} {j : Bool}
    (vx : RepeatedSource.markAt s v = some (orig.branch j))
    (ab : RepeatedSource.markAt s a = some orig.binder)
    (bound : Source.binderAt s.erase v = some a) :
    let final := foldRequestCopy uses orig
    let copied := foldCopy uses s
    (idₖ, .dupNeg) ∈ rₖ.net.nodes ∧
    (Lineage.history I rₖ.past).lookup idₖ = some (.fork final) ∧
    RepeatedSource.markAt copied v = some (final.branch j) ∧
    RepeatedSource.markAt copied a = some final.binder ∧
    Source.binderAt copied.erase v = some a := by
  induction cas with
  | base resident label =>
    exact ⟨resident, label, vx, ab, bound⟩
  | step k _ delay untouched fire isComm feeds posReq ih =>
    dsimp only
    obtain ⟨res₁, lbl₁, vx₁, ab₁, bound₁⟩ := ih
    obtain ⟨_, lblMid⟩ := lineage_lookup_preserved_trace delay res₁ untouched
    have hforkMid := (congrArg (List.lookup · (Lineage.history I _)) feeds).trans (lblMid.trans lbl₁)
    have hborn := (NativeCommOrigin.offspring fire isComm posReq hforkMid k).1
    have hslot := (CommInstalledPorts.installed_slots fire isComm k j).1
    have hres₂ := mem_of_lookup_some hslot
    obtain ⟨vx₂, ab₂, bound₂⟩ := CommCopiedBinding.copy_binding (Lineage.Request.branch _ k) vx₁ ab₁ bound₁
    refine ⟨hres₂, ?_, ?_, ?_, ?_⟩
    · simpa only [foldRequestCopy_append, foldRequestCopy] using hborn
    · simpa only [foldCopy_append, foldCopy, foldRequestCopy_append, foldRequestCopy,
        CommCopiedBinding.requestCopy_branch] using vx₂
    · simpa only [foldCopy_append, foldCopy, foldRequestCopy_append, foldRequestCopy] using ab₂
    · simpa only [foldCopy_append, foldCopy] using bound₂

/-! ### 3B. Compositional `SiteStable` and `StableBindings` Closure Lemmas -/

/-- Compositional union closure of `StableBindings` across input families. -/
theorem stableBindings_union (R : Reader) {P₁ P₂ : Inputs}
    (h₁ : StableBindings R P₁) (h₂ : StableBindings R P₂) :
    StableBindings R (fun A t => P₁ A t ∨ P₂ A t) := by
  intro s
  rcases s.allowed with a₁ | a₂
  · exact h₁ ⟨s.placement, s.term, a₁, s.frames, s.state, s.positive, s.negative, s.path, s.live⟩
  · exact h₂ ⟨s.placement, s.term, a₂, s.frames, s.state, s.positive, s.negative, s.path, s.live⟩

/-- `StableBindings` holds vacuously for EVERY reader `R` on any input family of closed
    `LampingCommCriterion.Separated` terms (zero reachable live fan/fan pairs). -/
theorem stableBindings_of_separated_inputs (R : Reader) {P : Inputs}
    (hsep : ∀ A t, P A t → t.Closed ∧ LampingCommCriterion.Separated t) :
    StableBindings R P := by
  intro s
  obtain ⟨ct, Q, S, ctx, k, typ, apart⟩ := hsep s.placement s.term s.allowed
  obtain ⟨_, raw⟩ := FiniteNativeReplay.fixed s.path
  obtain ⟨cells, initPaint⟩ := FrozenBetaSimulation.compiled s.placement typ
  obtain ⟨d, here, _⟩ := FrozenBetaSimulation.trace (compileRoot_wellFormed s.placement s.term ct) initPaint raw
  exact (here.no_meeting apart s.live).elim

/-- For confirmed reports, ANY single full (COMM) witness at a site's key immediately
    discharges `SiteStable` and forces `s.allows b ↔ b = false` across ALL histories. -/
theorem siteStable_of_confirmed_comm {D : Reports} {P : Inputs}
    (s : Site (reader (confirmed D)) P) {k : CompleteMeetingKeys.Key}
    (hkey : CompleteMeetingKeys.key s.term s.state s.positive s.negative = some k)
    (hcomm : CompleteKeyDecisions.Selects D s.term s.state.initialNet k false) :
    SiteStable (reader (confirmed D)) s ∧ ∀ b, s.allows b ↔ b = false := by
  have hsel : CompleteKeyDecisions.Selects (confirmed D) s.term s.state.initialNet k false :=
    BindingReportSupport.comm_iff.mpr hcomm
  have huniq : ∀ b, s.allows b ↔ false = b := by
    intro b
    change Justifies (reader (confirmed D)) s.term s.state s.positive s.negative b ↔ false = b
    rw [CompleteKeyDecisions.at_key hkey]
    exact ⟨fun hb => (BindingReportSupport.unique hb hsel).symm, fun e => e ▸ hsel⟩
  exact ⟨siteStable_of_unique_allows s huniq, fun b => (huniq b).trans eq_comm⟩

/-- For confirmed reports, an ANN witness plus absence of off-diagonal counterevidence
    discharges `SiteStable` and forces `s.allows b ↔ b = true` across ALL histories. -/
theorem siteStable_of_confirmed_ann {D : Reports} {P : Inputs}
    (s : Site (reader (confirmed D)) P) {k : CompleteMeetingKeys.Key}
    (hkey : CompleteMeetingKeys.key s.term s.state s.positive s.negative = some k)
    (hann : CompleteKeyDecisions.Selects D s.term s.state.initialNet k true)
    (hclean : ¬ OffDiagonal (D s.term s.state.initialNet k)) :
    SiteStable (reader (confirmed D)) s ∧ ∀ b, s.allows b ↔ b = true := by
  have hsel : CompleteKeyDecisions.Selects (confirmed D) s.term s.state.initialNet k true :=
    BindingReportSupport.ann_iff.mpr ⟨hann, hclean⟩
  have huniq : ∀ b, s.allows b ↔ true = b := by
    intro b
    change Justifies (reader (confirmed D)) s.term s.state s.positive s.negative b ↔ true = b
    rw [CompleteKeyDecisions.at_key hkey]
    exact ⟨fun hb => (BindingReportSupport.unique hb hsel).symm, fun e => e ▸ hsel⟩
  exact ⟨siteStable_of_unique_allows s huniq, fun b => (huniq b).trans eq_comm⟩

/-- An `n`-level compositional `CommRowSourceHistory.Reads` COMM row cascade where each
    level witnesses a full 4-cell COMM birth (`full birth q = true`). -/
inductive RowCascade (P : CompletePortLamping.PortMap) (t : Term) (g : Net Tag) :
    Nat → CompleteMeetingKeys.Key → List Source.Addr → Development.Marked → CompletePortLamping.Ports → Prop where
  | base {p n ps s}
      (leaf : CommRowSourceHistory.rowIndex n = none)
      (head : CommRowSourceHistory.columnIndex p = none)
      (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some s)
      (occupied : CommRowSourceHistory.full s (CompletePortLamping.ports P t g (p, n) ps s) = true) :
      RowCascade P t g 0 (p, n) ps s (CompletePortLamping.ports P t g (p, n) ps s)
  | nextRow {lvl p n ps birth q ds before cut after} (pos : CommRowSourceHistory.Producer) (i : Bool)
      (prior : RowCascade P t g lvl (p, n) ps birth q)
      (later : FiniteSourceHistory.run birth ds = some before)
      (found : CommRowSourceHistory.event t g pos before = some (cut, after))
      (occupied : CommRowSourceHistory.full after
        (CommRowSourceHistory.afterRow t g pos i q birth before after (ds ++ [cut])) = true) :
      RowCascade P t g (lvl + 1) (pos, CommPortBindings.row p n i) (ps ++ ds ++ [cut]) after
        (CommRowSourceHistory.afterRow t g pos i q birth before after (ds ++ [cut]))

theorem RowCascade.full (h : RowCascade P t g lvl nm xs s q) :
    CommRowSourceHistory.full s q = true := by
  cases h <;> assumption

theorem RowCascade.reads (h : RowCascade P t g lvl nm xs s q) :
    CommRowSourceHistory.Reads P t g nm xs s q := by
  induction h with
  | base leaf head legal _ => exact .base leaf head legal
  | nextRow pos i prior later found _ ih =>
    exact .inheritRow pos i ih prior.full later found

theorem RowCascade.depth_eq (h : RowCascade P t g lvl nm xs s q) :
    CommRowSourceHistory.depth nm.2 = lvl := by
  induction h with
  | base leaf _ _ _ => exact CommRowSourceHistory.depth_base leaf
  | nextRow _ _ _ _ _ _ ih => rw [CommRowSourceHistory.depth_row, ih]

/-- Every level `lvl` of a `RowCascade` yields a COMM selection under `CommRowSourceHistory.reports P`. -/
theorem RowCascade.selects_comm (ct : t.Closed) (h : RowCascade P t g lvl nm xs s q) :
    CompleteKeyDecisions.Selects (CommRowSourceHistory.reports P) t g nm false := by
  refine ⟨xs, CompletePortLamping.table s (CompletePortLamping.lexical s) q, ?_,
    (CommRowSourceHistory.full_select s q).mp h.full⟩
  exact (CommRowSourceHistory.lexical_iff ct).mpr ⟨s, q, h.reads, rfl⟩

/-- Every site hitting ANY level `lvl` of a `RowCascade` (including 2-level nested COMM cascades
    and arbitrary depth `lvl`) is immediately `SiteStable` under `LampingCommCriterion.reader P`! -/
theorem RowCascade.siteStable {P : CompletePortLamping.PortMap} {Q : Inputs}
    (s : Site (LampingCommCriterion.reader P) Q) (ct : s.term.Closed)
    {lvl nm xs st q}
    (hkey : CompleteMeetingKeys.key s.term s.state s.positive s.negative = some nm)
    (hc : RowCascade P s.term s.state.initialNet lvl nm xs st q) :
    SiteStable (LampingCommCriterion.reader P) s ∧
    CommRowSourceHistory.depth nm.2 = lvl ∧
    ∀ b, s.allows b ↔ b = false := by
  obtain ⟨hst, hall⟩ := siteStable_of_confirmed_comm s hkey (hc.selects_comm ct)
  exact ⟨hst, hc.depth_eq, hall⟩

/-! ### 3C. Concrete Bilateral 2-Level Nested COMM Witness (`church22 = 2 2 = 4`) Strictly Outside Upstream `O1` Base Families -/

/-- Church `2 2`: `(λf. λx. f (f x)) (λg. λy. g (g y))`, normalizing to Church `4`. -/
def church22 : Term := .app (church 2) (church 2)

theorem church22_eq_numerals :
    church22 = .app (TwoCommReadbackExample.numeral 2) (TwoCommReadbackExample.numeral 2) := rfl

theorem church22_closed : church22.Closed := by
  simp [church22, church, iter, Term.Closed, Term.Scoped]

theorem church22_normalizes : church22.NormalFormOf (TwoCommReadbackExample.numeral 4) :=
  Term.normalizeFor_sound (fuel := 20) (by decide +kernel)

/-- `church22` is strictly outside upstream `O1` base families:
    not affine, not `LampingCommCriterion.Separated`, not `Omega` (it normalizes to `numeral 4`),
    and distinct from `TwoCommReadbackExample.source` (`numeral 2 (numeral 3)` under `eager`). -/
theorem church22_outside_upstream_o1 :
    ¬ church22.Affine ∧
    ¬ LampingCommCriterion.Separated church22 ∧
    church22 ≠ ReferenceExamples.omega ∧
    church22 ≠ TwoCommReadbackExample.source ∧
    allLAPP ≠ TwoCommReadbackExample.eager := by
  refine ⟨by simp [church22, church, iter, Term.Affine, Compiler.lexicalSites], ?_,
    by decide, by decide, ?_⟩
  · rintro ⟨Q, S, ctx, τ, ty, apart⟩
    cases ty with
    | @app _ _ k_fn _ hf ha _ =>
      cases hf with
      | lam hbody _ usage =>
        have hneg : 0 < S.neg (S.dom k_fn) := by
          rcases usage with few | pos
          · simp [iter, Compiler.lexicalSites] at few
          · exact pos
        cases hbody with
        | lam hiter _ _ =>
          have hdomcod : S.dom (S.dom k_fn) = S.cod (S.dom k_fn) :=
            iter_separated_dom_eq_cod (by omega) hiter
          cases ha with
          | lam _ hlam _ =>
            have hsplit := hlam hneg
            have hpos : 0 < S.pos (S.dom (S.dom k_fn)) := hsplit.1
            have hneg2 : 0 < S.neg (S.cod (S.dom k_fn)) := hsplit.2.1
            rw [← hdomcod] at hneg2
            rcases apart (S.dom (S.dom k_fn)) with z | z <;> omega
  · intro heq
    have h0 := congrFun heq []
    cases h0

private def c22O : Oracle := FrontCopyFanHistory.compareRequests
private def c22Start : RefState := refInit allLAPP church22
private def c22At (n : Nat) : RefState := Nat.repeat (ReferenceDriver.tick c22O) n c22Start
private def c22Final := ReferenceDriver.finish? c22O 50 c22Start

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_full_audit :
    c22Final.map FrozenBetaSimulation.LambdaSpine.audit =
      some (47, 4, 6, 2, some (TwoCommReadbackExample.numeral 4)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_comm1_check :
    (CompleteMeetingKeys.key church22 (c22At 12) 21 11).any (fun k =>
      (CommRowSourceHistory.depth k.2 == 0) &&
      (CommHistorySearch.tables OmegaCommHistories.base church22 c22Start.net k [[]]).any
        (fun w => BindingChoice.select w == some false)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_comm2_check :
    (CompleteMeetingKeys.key church22 (c22At 25) 50 41).any (fun k =>
      (CommRowSourceHistory.depth k.2 == 1) &&
      (CommHistorySearch.tables OmegaCommHistories.base church22 c22Start.net k [[], [.body]]).any
        (fun w => BindingChoice.select w == some false)) = true := by
  decide +kernel

private def c22BilateralNestedBool : Bool :=
  let base := SourceForkRequests.lookup allLAPP church22
  let p12 := BilateralPortAncestry.origin base (c22At 12).past 21
  let n12 := BilateralPortAncestry.origin base (c22At 12).past 11
  let p25 := BilateralPortAncestry.origin base (c22At 25).past 50
  let n25 := BilateralPortAncestry.origin base (c22At 25).past 41
  let row26_0 := BilateralPortAncestry.origin base (c22At 26).past 66
  let row26_1 := BilateralPortAncestry.origin base (c22At 26).past 67
  match p12, n12 with
  | some p0, some n0 =>
    (p25 == some (.spread (actionOf .lam .dupNeg false) 2
        (.spread (actionOf .lapp .dupNeg false) 3 (.grid true false p0 n0)))) &&
    (n25 == some (.grid true true p0 n0)) &&
    (match p25, n25 with
     | some p1, some n1 =>
       (row26_0 == some (.grid true false p1 n1)) && (row26_1 == some (.grid true true p1 n1))
     | _, _ => false)
  | _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_bilateral_nested_check : c22BilateralNestedBool = true := by
  decide +kernel

/-- Concrete bilateral 2-level nested COMM witness on `church22` under `allLAPP`:
    1. Full 47-step native execution reaching `NoActivePair` and `ReadsRoot z.net (numeral 4)`
       (4 `LAM×DUP−`, 6 `ANN`, 2 `COMM`).
    2. Bilateral depth-2 `BilateralPortAncestry.Origin.grid` cascade: COMM #1 (`step#12`,
       `(21, 11)`) produces rows `40 = grid true false p₀ n₀` and `41 = grid true true p₀ n₀`;
       across 12 intervening native steps, row `40` spreads through `LAPP×DUP−` and `LAM×DUP−`
       to positive fan `50`, which meets row `41` in COMM #2 (`step#25`, `(50, 41)`), spawning
       depth-2 nested grid rows `66` and `67`.
    3. Both COMM #1 (`depth = 0`) and bilateral nested COMM #2 (`depth = 1`) are uniquely
       justified as `COMM` (`false`) by `LampingCommCriterion.reader OmegaCommHistories.base`. -/
theorem church22_bilateral_nested_comm_witness :
    (∃ fs z, Trace (RefFire c22O) fs c22Start z ∧ NoActivePair nativeSignature z.net ∧
      fs.length = 47 ∧ ReadsRoot z.net (TwoCommReadbackExample.numeral 4)) ∧
    (∃ p0 n0 p1 n1,
      BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 12).past 21 = some p0 ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 12).past 11 = some n0 ∧
      p1 = .spread (actionOf .lam .dupNeg false) 2
        (.spread (actionOf .lapp .dupNeg false) 3 (.grid true false p0 n0)) ∧
      n1 = .grid true true p0 n0 ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 25).past 50 = some p1 ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 25).past 41 = some n1 ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 26).past 66 =
        some (.grid true false p1 n1) ∧
      BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 26).past 67 =
        some (.grid true true p1 n1)) ∧
    (∃ k1, CompleteMeetingKeys.key church22 (c22At 12) 21 11 = some k1 ∧
      CommRowSourceHistory.depth k1.2 = 0 ∧
      ∀ b, Justifies (LampingCommCriterion.reader OmegaCommHistories.base) church22 (c22At 12) 21 11 b ↔ b = false) ∧
    (∃ k2, CompleteMeetingKeys.key church22 (c22At 25) 50 41 = some k2 ∧
      CommRowSourceHistory.depth k2.2 = 1 ∧
      ∀ b, Justifies (LampingCommCriterion.reader OmegaCommHistories.base) church22 (c22At 25) 50 41 b ↔ b = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨z, done_, obs⟩ := Option.map_eq_some_iff.mp c22_full_audit
    obtain ⟨⟨_, _, steps⟩, stop⟩ := ReferenceDriver.sound done_
    obtain ⟨fs, tr, _⟩ := steps.labels
    have hist : z.past = fs.reverse := by simpa [c22Start, refInit] using FixedReference.past_of_trace tr
    obtain ⟨len, _, _, _, root⟩ := (show z.past.length = 47 ∧
        z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = 4 ∧
        z.past.countP (fun f => f.action.pairing == some true) = 6 ∧
        z.past.countP (fun f => f.action.pairing == some false) = 2 ∧
        Readback.graphRoot? (graphOf z.net) = some (TwoCommReadbackExample.numeral 4) from
      by simpa only [FrozenBetaSimulation.LambdaSpine.audit, Prod.mk.injEq] using obs)
    exact ⟨fs, z, tr, (ref_terminal_iff _ z).mp stop, by simpa [hist] using len,
      (Readback.graphRoot_spec _ _).mpr root⟩
  · have h := c22_bilateral_nested_check
    unfold c22BilateralNestedBool at h
    dsimp only at h
    cases hp12 : BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 12).past 21 with
    | none => rw [hp12] at h; cases h
    | some p0 =>
      cases hn12 : BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP church22) (c22At 12).past 11 with
      | none => rw [hp12, hn12] at h; cases h
      | some n0 =>
        rw [hp12, hn12] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hp25, hn25⟩, hrows⟩ := h
        rw [hp25, hn25] at hrows
        simp only [Bool.and_eq_true, beq_iff_eq] at hrows
        exact ⟨p0, n0, _, _, rfl, rfl, rfl, rfl, hp25, hn25, hrows.1, hrows.2⟩
  · cases hk : CompleteMeetingKeys.key church22 (c22At 12) 21 11 with
    | none => have c := c22_comm1_check; rw [hk] at c; cases c
    | some k1 =>
      have c := c22_comm1_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at c
      have hinit : (c22At 12).initialNet = c22Start.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix c22O 12 c22Start
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          church22 c22Start.net k1 false :=
        BindingReportSupport.comm_iff.mpr (selects_of_tables_any church22_closed c.2)
      refine ⟨k1, rfl, c.1, fun b => ?_⟩
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun hb => BindingReportSupport.unique hb hsel, fun e => e ▸ hsel⟩
  · cases hk : CompleteMeetingKeys.key church22 (c22At 25) 50 41 with
    | none => have c := c22_comm2_check; rw [hk] at c; cases c
    | some k2 =>
      have c := c22_comm2_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at c
      have hinit : (c22At 25).initialNet = c22Start.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix c22O 25 c22Start
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          church22 c22Start.net k2 false :=
        BindingReportSupport.comm_iff.mpr (selects_of_tables_any church22_closed c.2)
      refine ⟨k2, rfl, c.1, fun b => ?_⟩
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun hb => BindingReportSupport.unique hb hsel, fun e => e ▸ hsel⟩

/-- Any reachable site hitting either `church22`'s COMM #1 (`step#12`, `(21, 11)`, depth 0)
    or its bilateral nested COMM #2 (`step#25`, `(50, 41)`, depth 1) satisfies `SiteStable`
    under `LampingCommCriterion.reader OmegaCommHistories.base`. -/
theorem church22_comm_sites_stable
    {Q : Inputs} (s : Site (LampingCommCriterion.reader OmegaCommHistories.base) Q)
    (hterm : s.term = church22)
    (hsite : (s.state = c22At 12 ∧ s.positive = 21 ∧ s.negative = 11) ∨
             (s.state = c22At 25 ∧ s.positive = 50 ∧ s.negative = 41)) :
    SiteStable (LampingCommCriterion.reader OmegaCommHistories.base) s ∧
    ∀ b, s.allows b ↔ b = false := by
  obtain ⟨_, _, ⟨_, _, _, h1⟩, ⟨_, _, _, h2⟩⟩ := church22_bilateral_nested_comm_witness
  have hall : ∀ b, s.allows b ↔ false = b := by
    intro b
    change Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      s.term s.state s.positive s.negative b ↔ false = b
    rw [hterm]
    rcases hsite with ⟨hst, hp, hn⟩ | ⟨hst, hp, hn⟩
    · rw [hst, hp, hn]; exact (h1 b).trans eq_comm
    · rw [hst, hp, hn]; exact (h2 b).trans eq_comm
  exact ⟨siteStable_of_unique_allows s hall, fun b => (hall b).trans eq_comm⟩

end S8S10.PortOrigin.UpstreamO1O4Advance
