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
import S8S10.NeededResultSpec
import S8S10.IdentityNativeMeeting
import S8S10.IdentityBetaContext
import S8S10.IdentityOperandReduction
import S8S10.LazyIdentitySpine
import S8S10.LineageSquare
import S8S10.LampingNeededCertificate
import S8S10.FrontCopyFanHistory
import S8S10.FrozenSocketOrigins

/-!
# Sprint 32 Track 32H: Global `O1` Church-Rosser Confluence under `FrontCopyFanHistory.compareRequests` & Growing-`COMM` Parametric `O4` Closure

Candidate 101 (`s8s10-cdd101`) extension module compiling live against read-only upstream
`s8s10-bookkeeping` + `lamping` `.olean`s in Lean 4.24.0.

Closes Sprint 31 Track 31I's two explicit open frontiers:
1. **`O1` Global Multi-Step Strip Lemma, Church-Rosser Confluence & Schedule-Independence under
   `FrontCopyFanHistory.compareRequests`** (Section 2):
   - Bisimulation `CompareBisim t A r s φ` preserving physical nets, wires, `graphOf`,
     `FrontCopyFanHistory.requestAt`, `keyAt`, and `compareRequests` verdicts modulo node bijection `φ`.
   - **`compareRequests_diamond_one`**: unconditional 1-step strong diamond modulo `CompareBisim` for
     ANY closed UTLC term `t`, ANY placement `A`, and ANY two `RefFire FrontCopyFanHistory.compareRequests`
     steps (exploiting native principal-port degree-1 disjointness and local `FrontCopyFanHistory.advance`).
   - **`compareRequests_strip_diamond`**: multi-step `1`-step vs `m`-step strip lemma across arbitrary
     `RefFire FrontCopyFanHistory.compareRequests` traces on ANY closed UTLC term `t`.
   - **`compareRequests_multi_step_confluence`**: full `k`-step vs `m`-step Church-Rosser confluence
     diamond preserving `CompareBisim` (hence physical `graphOf`, `FrontCopyFanHistory.requestAt`,
     `compareRequests` verdicts) AND action multiset permutation!
   - **`compareRequests_global_schedule_independence`** & **`compareRequests_uniform_completion`**:
     UNCONDITIONAL global schedule-independence and uniform termination/completion across ALL
     `RefFire FrontCopyFanHistory.compareRequests` traces on EVERY closed UTLC term `t` and placement `A`!
   - Concrete multi-redex parallel `COMM`-bearing instantiations (`(λx. λy. x y) ((C_2 C_2) I) ((C_2 C_2) I)`
     with 4 COMMs and `λz. z (C_2 C_2) (C_2 C_2)` with 4 COMMs) across left-first, right-first, and
     interleaved schedules directly under `FrontCopyFanHistory.compareRequests`.
2. **`O4` Genuine Growing-`COMM` Parametric Families (`COMM(n) ≥ 2*n` / `3*n` / `6*n`) & Source-Table
   `PortMap` Boundary Analysis** (Sections 3–5):
   - General `OpaqueArgSim` context-substitution lifting theorem (`compareRequests_lift_commWrapper`):
     lifts ANY closed `COMM`-bearing identity-equivalent wrapper `U` across arbitrary closed operands `t`,
     and by induction across `iterWrap U n t` (`∀ n : Nat`) with unboundedly growing `COMM(n) = c * n`!
   - Four parametric `∀ n ≥ 2` (in fact `∀ n ≥ 1`) growing-`COMM` `O4` families:
     * `commIdChain n`: `2 * n` genuine `COMM`s, `9 * n` `ANN`s, `FanFree`, `NoActivePair`,
       `ReadsRoot idTerm`, `CoversNeeded`, `Explained`/`FrozenHalt`/`frontier`, `¬ UnpairedFrontier`,
       plus universal schedule-independence over ALL `compareRequests` schedules!
     * `commIdChainK n`: `2 * n` genuine `COMM`s, `9 * n` `ANN`s, non-identity normal form `kTerm ≠ idTerm`.
     * `selfDoubleChain n`: `3 * n` genuine `COMM`s, `12 * n` `ANN`s, `ReadsRoot idTerm`.
     * `c23IdChainK n`: `6 * n` genuine `COMM`s, `20 * n` `ANN`s, non-identity normal form `kTerm ≠ idTerm`.
   - Exact source-table `PortMap` boundary analysis (Section 5):
     * `multiUsePortMap_agrees_omegaBase_outside_lamDup`: defines `multiUsePortMap` (extending
       `OmegaCommHistories.base` with `lamDup` auxiliary port routing) and proves exact agreement
       outside `lamDup`.
     * `lampingCommCriterion_all_portMaps_row_obstruction`: universal `∀ P : CompletePortLamping.PortMap`
       obstruction proving NO `PortMap` can justify a `COMM`-row contact whose positive producer has
       `old.bind movingBinder = none` because upstream `CommRowSourceHistory.Reads.inheritRow`
       hardcodes `CommRowSourceHistory.event` independent of `P` (`[开放]`).
     * `lampingCommCriterion_justifies_comm_of_table_witness`: positive soundness bridge from any
       upstream `CommHistorySearch.table` witness to `LampingCommCriterion.reader` justification.
-/

namespace S8S10.PortOrigin.UpstreamO1O4GlobalCommConfluence

open Schedule (Trace Steps Terminal MaximalRun)
open SourceTableSemantics (Reader Fires Justifies Explained)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open ReachableSourceReference (FrozenHalt ExpansionClosed closedInputs)
open LampingReferenceTraces (AnyFire)
open NativeReferenceCoverage (frontier)
open LampingReportAgreement (StableBindings Ready)
open SourceDecisionView (Site Inputs)
open CommHistoryCompatibility (confirmed)
open ContractWire ContractWire.Connectivity ContractWirePath
open RepresentativeFire (Names)

/-! ## Section 1: Shared Combinators & Core Helpers -/

/-- Closed identity combinator `λy. y`. -/
def idTerm : Term := .lam (.var 0)

/-- Closed K combinator `λa. λb. a` (`kTerm ≠ idTerm`). -/
def kTerm : Term := .lam (.lam (.var 1))

/-- `iter n f x = f (f (... (f x)))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

/-- Church numeral `λf. λx. f^n x`. -/
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

/-- Church exponentiation `C_m C_n`. -/
def churchExp (m n : Nat) : Term := .app (church m) (church n)

/-- Binary self-application redex `(λx. x x) v`. -/
def selfApp (v : Term) : Term := .app (.lam (.app (.var 0) (.var 0))) v

/-- Non-identity duplicating operand `λf. f (f I)`. -/
def doubleId : Term := .lam (.app (.var 0) (.app (.var 0) idTerm))

/-- Closed `COMM = 2` identity-equivalent combinator `(C_2 C_2) I`. -/
def commId : Term := .app (churchExp 2 2) idTerm

/-- Closed `COMM = 3` identity-equivalent combinator `(λx. x x) (λf. f (f I))`. -/
def selfDouble : Term := selfApp doubleId

/-- Closed `COMM = 6` identity-equivalent combinator `(C_2 C_3) I`. -/
def c23Id : Term := .app (churchExp 2 3) idTerm

/-- Iterated wrapper application `U (U (... (U t)))` (`n` copies of `U`). -/
def iterWrap (U : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => .app U (iterWrap U n t)

/-- Unpaired conservative frontier (matching Sprints 28J, 29I, 31I). -/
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

theorem idTerm_closed : idTerm.Closed := Nat.zero_lt_succ 0

theorem kTerm_closed : kTerm.Closed := by simp [kTerm, Term.Closed, Term.Scoped]

theorem kTerm_ne_idTerm : kTerm ≠ idTerm := by decide

theorem doubleId_closed : doubleId.Closed := by
  simp [doubleId, idTerm, Term.Closed, Term.Scoped]

private theorem iter_scoped (n : Nat) (hf : f.Scoped d) (hx : x.Scoped d) : (iter n f x).Scoped d := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

theorem church_closed (n : Nat) : (church n).Closed :=
  iter_scoped n (by decide : 1 < 2) (by decide : 0 < 2)

theorem churchExp_closed (m n : Nat) : (churchExp m n).Closed :=
  ⟨church_closed m, church_closed n⟩

theorem selfApp_closed {v : Term} (hv : v.Closed) : (selfApp v).Closed :=
  ⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩, hv⟩

theorem commId_closed : commId.Closed := ⟨churchExp_closed 2 2, idTerm_closed⟩

theorem selfDouble_closed : selfDouble.Closed := selfApp_closed doubleId_closed

theorem c23Id_closed : c23Id.Closed := ⟨churchExp_closed 2 3, idTerm_closed⟩

theorem iterWrap_closed {U t : Term} (hU : U.Closed) (ht : t.Closed) (n : Nat) :
    (iterWrap U n t).Closed := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact ⟨hU, ih⟩

theorem coversNeeded_of_fanFree_readsRoot {o : Oracle} {A : Placement} {t v : Term}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hff : FanFree z.net)
    (hread : ReadsRoot z.net v) :
    LampingNeededCertificate.CoversNeeded ct z.net (LampingTerminalPaths.referenceKeys z) := by
  obtain ⟨k, hk⟩ := hread
  have hKeyed : LineageRootObservation.read z.net (LampingTerminalPaths.referenceKeys z) k
      (LampingTerminalPaths.rootCursor Lineage.Request) = some v := by
    rw [FanFreeReadback.fan_free_read (LampingTerminalPaths.referenceKeys z)
      (fun n h => (hff n .dupPos h).1 rfl) (fun n h => (hff n .dupNeg h).2 rfl)]
    exact hk
  have hTerm : Terminal (RefStep o) z := (ref_terminal_iff o z).mpr stop
  have hcert : LampingTerminalPaths.Certificate t z.net (LampingTerminalPaths.referenceKeys z) :=
    (LampingTerminalPaths.halt_iff (LampingTerminalPaths.referenceKeys z) ct tr.steps hTerm).mpr
      ⟨v, k, hKeyed, nf⟩
  exact (LampingNeededCertificate.certificate_iff (LampingTerminalPaths.referenceKeys z) ct tr.steps hTerm).mp hcert

theorem fanFree_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h) (hff : FanFree g) :
    FanFree h := by
  have hpres : ∀ a b : Net Tag, Presentation a b → (FanFree a ↔ FanFree b) := by
    intro a b p
    cases p with
    | rename f inv hl hr =>
      constructor
      · intro hf id tag mem
        obtain ⟨⟨i, tg⟩, hi, hEq⟩ := List.mem_map.mp mem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact hf i tg hi
      · intro hf id tag mem
        exact hf (f id) tag (List.mem_map.mpr ⟨(id, tag), mem, rfl⟩)
    | order ns _ =>
      exact ⟨fun hf id tag mem => hf id tag (ns.mem_iff.mpr mem),
             fun hf id tag mem => hf id tag (ns.mem_iff.mp mem)⟩
    | flip _ _ _ _ => exact Iff.rfl
  let P : Graph Tag → Prop := Quot.lift FanFree (fun a b p => propext (hpres a b p))
  have hP : P (graphOf g) := hff
  rw [heq] at hP
  exact hP

theorem noActivePair_of_graphOf_eq {g h : Net Tag}
    (wg : g.WellFormed nativeSignature [.neg]) (wh : h.WellFormed nativeSignature [.neg])
    (heq : graphOf g = graphOf h) (hstop : NoActivePair nativeSignature g) :
    NoActivePair nativeSignature h := by
  have h1 : FixedReference.state ⟨g, []⟩ wg = FixedReference.state ⟨h, []⟩ wh := Subtype.ext heq
  have ht1 : Terminal (Schedule.Unlabelled (FixedReference.Step false)) (FixedReference.state ⟨g, []⟩ wg) :=
    (FixedReference.terminal_iff wg false).mpr ((ref_terminal_iff _ _).mpr hstop)
  rw [h1] at ht1
  exact (ref_terminal_iff _ _).mp ((FixedReference.terminal_iff wh false).mp ht1)

/-! ## Section 2: `O1` Global Multi-Step Strip, Church-Rosser Diamond & Schedule-Independence under `FrontCopyFanHistory.compareRequests` -/

/-! ### Section 2A: Node-Bijection Helpers & `FrontCopyFanHistory` Step Equations -/

def idNames : Names := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def symmNames (f : Names) : Names := ⟨f.undo, f.name, f.right, f.left⟩

def compNames (f g : Names) : Names :=
  ⟨g.name ∘ f.name, f.undo ∘ g.undo,
   fun i => by simp [f.left, g.left],
   fun i => by simp [f.right, g.right]⟩

private theorem renameEndpoint_id (e : Endpoint) : renameEndpoint idNames.name e = e := by
  cases e <;> rfl

private theorem renameEndpoint_comp (f g : Nat → Nat) (e : Endpoint) :
    renameEndpoint (g ∘ f) e = renameEndpoint g (renameEndpoint f e) := by
  cases e <;> rfl

private theorem renameEndpoint_undo (f : Names) (e : Endpoint) :
    renameEndpoint f.undo (renameEndpoint f.name e) = e := by
  cases e <;> simp [renameEndpoint, f.left]

private theorem renameEndpoint_name_undo (f : Names) (e : Endpoint) :
    renameEndpoint f.name (renameEndpoint f.undo e) = e := by
  cases e <;> simp [renameEndpoint, f.right]

private theorem renameEndpoint_inj (f : Names) : Function.Injective (renameEndpoint f.name) := by
  intro x y h
  simpa only [renameEndpoint_undo] using congrArg (renameEndpoint f.undo) h

private def adjustRange (f : Names) (baseR baseS : Nat) : Nat → Names
  | 0 => f
  | k + 1 =>
    let f' := adjustRange f baseR baseS k
    f'.adjust (f'.name (baseR + k)) (baseS + k)

private theorem adjustRange_spec (f : Names) (baseR baseS n : Nat) :
    (∀ m < baseR, f.name m < baseS → (adjustRange f baseR baseS n).name m = f.name m) ∧
    (∀ j < n, (adjustRange f baseR baseS n).name (baseR + j) = baseS + j) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    let f' := adjustRange f baseR baseS k
    constructor
    · intro m hm hfm
      have hOld := ih.1 m hm hfm
      have h1 : f'.name m ≠ f'.name (baseR + k) := fun h => by
        have := f'.injective h; omega
      have h2 : f'.name m ≠ baseS + k := by rw [hOld]; omega
      exact (f'.adjust_away _ _ m h1 h2).trans hOld
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact f'.adjust_at (baseR + j) (baseS + j)
      · have hjlt : j < k := by omega
        have hPrev := ih.2 j hjlt
        have h1 : f'.name (baseR + j) ≠ f'.name (baseR + k) := fun h => by
          have := f'.injective h; omega
        have h2 : f'.name (baseR + j) ≠ baseS + k := by rw [hPrev]; omega
        exact (f'.adjust_away _ _ (baseR + j) h1 h2).trans hPrev

private theorem contract_hasWire_rename {g h rhs : Net Tag} {i j : Nat} {a b : Tag} {f f' : Names}
    (wfg : g.WellFormed nativeSignature [.neg]) (wfh : h.WellFormed nativeSignature [.neg])
    (liveG : ActiveAt nativeSignature g i j a b)
    (liveH : ActiveAt nativeSignature h (f.name i) (f.name j) a b)
    (typed : ValidRHS nativeSignature a b rhs)
    (hWires : ∀ x y, g.HasWire x y → h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y))
    (hOld : ∀ m tg, (m, tg) ∈ g.nodes → f'.name m = f.name m)
    (hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (g.nextId + k) = h.nextId + k) :
    ∀ x y, (contract nativeSignature g i j a b rhs).HasWire x y →
      (contract nativeSignature h (f.name i) (f.name j) a b rhs).HasWire
        (renameEndpoint f'.name x) (renameEndpoint f'.name y) := by
  let hMapJoint : Joint → Joint := fun
    | .socket k => .socket k
    | .outer e => .outer (renameEndpoint f'.name e)
  have hInj : Function.Injective (renameEndpoint f'.name) := renameEndpoint_inj f'
  have hRenEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires →
      renameEndpoint f'.name e = renameEndpoint f.name e := by
    intro e he
    cases e with
    | pin k => rfl
    | port m s =>
      have hReg := FanNativeWires.Regular.of_wellFormed wfg
      obtain ⟨tg, hm, _⟩ := hReg.declared he
      simp [renameEndpoint, hOld m tg hm]
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i j (nativeSignature.aux a).length e = some x →
      oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (renameEndpoint f.name e) = some (hMapJoint x) := by
    intro e x he hx
    cases e with
    | pin k =>
      simp only [oldEnd, Option.some.injEq] at hx
      subst hx; rfl
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hx
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx
            cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi
          simp [oldEnd] at hx
          cases hx
          simp [renameEndpoint, oldEnd, hMapJoint]
        · by_cases hmj : m = j
          · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            subst hmj
            simp [oldEnd, hmi] at hx
            cases hx
            simp [renameEndpoint, oldEnd, hji, hMapJoint]
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx
            cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
  have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
      newEnd h.nextId e = hMapJoint (newEnd g.nextId e) := by
    intro e he
    cases e with
    | pin k => rfl
    | port k s =>
      have hRegR := FanNativeWires.Regular.of_wellFormed typed
      obtain ⟨tg, hm, _⟩ := hRegR.declared he
      simp [newEnd, hMapJoint, renameEndpoint, hNew k tg hm]
  intro x y hxy
  obtain ⟨hne, walk⟩ := (hasWire_iff wfg liveG typed x y).mp hxy
  apply (hasWire_iff wfh liveH typed _ _).mpr
  refine ⟨fun eq => hne (hInj eq), ?_⟩
  let wsG := staged nativeSignature g i j a rhs
  let wsH := staged nativeSignature h (f.name i) (f.name j) a rhs
  have hEdge : ∀ {u v : Joint}, (u, v) ∈ wsG → Walk wsH (hMapJoint u) (hMapJoint v) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
      change both (oldEnd i j (nativeSignature.aux a).length) (e1, e2) = some (u, v) at hboth
      cases ho1 : oldEnd i j (nativeSignature.aux a).length e1 with
      | none => simp [both, ho1] at hboth
      | some u' =>
        cases ho2 : oldEnd i j (nativeSignature.aux a).length e2 with
        | none => simp [both, ho1, ho2] at hboth
        | some v' =>
          simp [both, ho1, ho2] at hboth
          obtain ⟨rfl, rfl⟩ := hboth
          have hwH : h.HasWire (renameEndpoint f.name e1) (renameEndpoint f.name e2) := hWires e1 e2 (.inl hmem)
          have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) ho1
          have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) ho2
          refine hwH.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
            change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
            (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
              change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
    · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have h1 := hNewEnd (FanNativeWires.end_of_wire (.inl hmem))
      have h2 := hNewEnd (FanNativeWires.end_of_wire (.inr hmem))
      rw [← h1, ← h2]
      exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
  have hWalk : ∀ {u v : Joint}, Walk wsG u v → Walk wsH (hMapJoint u) (hMapJoint v) := by
    intro u v w
    induction w with
    | refl _ => exact .refl _
    | edge m => exact hEdge m
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hWalk walk

private theorem request_preserved_step {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) {m : Nat} {t : Tag}
    (mem : (m, t) ∈ r.net.nodes) (hmp : m ≠ f.positiveId) (hmn : m ≠ f.negativeId) :
    FrontCopyFanHistory.history base u.past m = FrontCopyFanHistory.history base r.past m := by
  cases step with
  | fire _ _ =>
    have hlt : m < r.net.nextId := r.net.lt_nextId_of_mem mem
    simp only [frameOf] at hmp hmn
    simp [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, frameOf, hlt, hmp, hmn]

private theorem request_born_step {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) (k : Nat) :
    FrontCopyFanHistory.history base u.past (r.net.nextId + k) =
      match f.action.pairing with
      | some true => none
      | some false => do
        let p ← FrontCopyFanHistory.history base r.past f.positiveId
        let n ← FrontCopyFanHistory.history base r.past f.negativeId
        FrontCopyFanHistory.born p n k
      | none =>
        if f.action.positive = .dupPos then
          (FrontCopyFanHistory.history base r.past f.positiveId).map ResidualRequests.Descriptor.asFront
        else if f.action.negative = .dupNeg then
          (FrontCopyFanHistory.history base r.past f.negativeId).map ResidualRequests.Descriptor.asFront
        else none := by
  cases step with
  | fire _ _ =>
    have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hsub : r.net.nextId + k - r.net.nextId = k := by omega
    simp only [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, frameOf, hge, ↓reduceIte, hsub]
    rfl

private theorem base_preserved_step {o : Oracle} {r u : RefState} {f : Frame} {t : Term} {A : Placement}
    (step : RefFire o r f u)
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t) :
    (fun id => (SourcePlacementRecovery.fork? u id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id
  have hinit : u.initialNet = r.initialNet := step.initialNet_eq
  have hfk : SourcePlacementRecovery.fork? u id = SourcePlacementRecovery.fork? r id := by
    simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hinit]
  rw [hfk]
  exact congrFun hBase id

private theorem base_of_steps {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (pre : Steps (RefStep o) k (refInit A t) r) :
    (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id
  rw [SourcePlacementRecovery.fork_of_steps ct pre id]
  rfl

private theorem nativeRhs_node_ids_lt {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (rule : nativeRhs bit a b = some rhs) {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) :
    k < rhs.nodes.length := by
  have hAll : ∀ a' b' bit', (nativeRhs bit' a' b').all (fun rhs' =>
      rhs'.nodes.all (fun x => decide (x.1 < rhs'.nodes.length))) = true := by
    intro a' b' bit'
    cases a' <;> cases b' <;> cases bit' <;> decide +kernel
  have hr := hAll a b bit
  rw [rule] at hr
  exact of_decide_eq_true (List.all_eq_true.mp hr (k, tg) hm)

/-! ### Section 2B: Exact History-Preserving Bisimulation (`CompareBisim`) -/

/-- Exact node-bijection bisimulation between two states reachable from `refInit A t`,
    preserving well-formedness, nodes, wires, initial fork table, AND `FrontCopyFanHistory.requestAt`
    on every live node. -/
structure CompareBisim (t : Term) (A : Placement) (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A t
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A t
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes →
    FrontCopyFanHistory.requestAt s (f.name m) = FrontCopyFanHistory.requestAt r m

theorem CompareBisim.refl {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (pre : Steps (RefStep o) k (refInit A t) r) :
    CompareBisim t A r r idNames := by
  have wf := reference_wellFormed pre (compileRoot_wellFormed A t ct)
  have hBase := base_of_steps ct pre
  refine ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
    hBase, hBase, fun _ _ _ => rfl⟩

theorem CompareBisim.graphOf_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : graphOf r.net = graphOf s.net :=
  IdentityOperandReduction.graph_of_forward f h.wfR h.wfS h.nodes h.wires

theorem CompareBisim.compareRequests_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) {m₁ m₂ : Nat} {tg₁ tg₂ : Tag}
    (h1 : (m₁, tg₁) ∈ r.net.nodes) (h2 : (m₂, tg₂) ∈ r.net.nodes) :
    FrontCopyFanHistory.compareRequests s (f.name m₁) (f.name m₂) =
      FrontCopyFanHistory.compareRequests r m₁ m₂ := by
  simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt,
    h.reqs m₁ tg₁ h1, h.reqs m₂ tg₂ h2]

private theorem wires_iff_of_bisim {g h : Net Tag} {f : Names}
    (wg : g.WellFormed nativeSignature [.neg]) (wh : h.WellFormed nativeSignature [.neg])
    (nodes : ∀ m tg, (m, tg) ∈ g.nodes ↔ (f.name m, tg) ∈ h.nodes)
    (wires : ∀ x y, g.HasWire x y → h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)) :
    ∀ x y, h.HasWire x y → g.HasWire (renameEndpoint f.undo x) (renameEndpoint f.undo y) := by
  have hSlot : ∀ x, x ∈ (h.portList nativeSignature [.neg]).map Prod.fst →
      renameEndpoint f.undo x ∈ (g.portList nativeSignature [.neg]).map Prod.fst := by
    intro x hx
    rw [ContractInventory.keys] at hx ⊢
    rcases List.mem_append.mp hx with hpin | hcell
    · obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hpin
      cases x with
      | pin n => exact List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, hEq⟩)
      | port _ _ => cases hEq
    · obtain ⟨⟨n, a⟩, hm, hslot⟩ := List.mem_flatMap.mp hcell
      obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hslot
      cases x with
      | pin _ => cases hEq
      | port i s =>
        obtain ⟨rfl, rfl⟩ := Endpoint.port.inj hEq
        have hmG : (f.undo n, a) ∈ g.nodes := (nodes (f.undo n) a).mpr (by simpa [f.right] using hm)
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(f.undo n, a), hmG,
          List.mem_map.mpr ⟨k, hk, rfl⟩⟩)
  intro x y hxy
  have hxMem := hSlot x ((ContractInventory.declared_ends wh).mem_iff.mp (FanNativeWires.end_of_wire hxy))
  have someWire := (ContractInventory.declared_ends wg).mem_iff.mpr hxMem
  obtain ⟨⟨l, r⟩, old, atX⟩ := List.mem_flatMap.mp someWire
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atX
  have mate : ∀ {a b}, g.HasWire a b → h.HasWire (renameEndpoint f.name a) y → b = renameEndpoint f.undo y := by
    intro a b hab hgot
    have hEq := unique_mate (ends_unique wh) (wires a b hab) hgot
    simpa [renameEndpoint_undo] using congrArg (renameEndpoint f.undo) hEq
  have hxEq : renameEndpoint f.name (renameEndpoint f.undo x) = x := renameEndpoint_name_undo f x
  rcases atX with hEq | hEq
  · rw [hEq] at hxEq
    have hB := mate (.inl old) (hxEq ▸ hxy)
    rw [hEq, ← hB]
    exact .inl old
  · rw [hEq] at hxEq
    have hB := mate (.inr old) (hxEq ▸ hxy)
    rw [hEq, ← hB]
    exact .inr old

theorem CompareBisim.symm {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : CompareBisim t A s r (symmNames f) := by
  refine ⟨h.wfS, h.wfR, ?_, ?_, h.baseS, h.baseR, ?_⟩
  · intro m tg
    have := h.nodes (f.undo m) tg
    simpa [symmNames, f.right] using this.symm
  · exact wires_iff_of_bisim h.wfR h.wfS h.nodes h.wires
  · intro m tg hm
    have hmR : (f.undo m, tg) ∈ r.net.nodes := (h.nodes (f.undo m) tg).mpr (by simpa [f.right] using hm)
    have hReq := h.reqs (f.undo m) tg hmR
    simpa [symmNames, f.right] using hReq.symm

theorem CompareBisim.trans {t : Term} {A : Placement} {r s u : RefState} {f g : Names}
    (h1 : CompareBisim t A r s f) (h2 : CompareBisim t A s u g) :
    CompareBisim t A r u (compNames f g) := by
  refine ⟨h1.wfR, h2.wfS, ?_, ?_, h1.baseR, h2.baseS, ?_⟩
  · intro m tg
    exact (h1.nodes m tg).trans (h2.nodes (f.name m) tg)
  · intro x y hxy
    simpa [compNames, renameEndpoint_comp] using h2.wires _ _ (h1.wires x y hxy)
  · intro m tg hm
    have hmS : (f.name m, tg) ∈ s.net.nodes := (h1.nodes m tg).mp hm
    exact (h2.reqs (f.name m) tg hmS).trans (h1.reqs m tg hm)

/-- Exact 1-step simulation of `RefFire FrontCopyFanHistory.compareRequests` across `CompareBisim`. -/
theorem CompareBisim.step {t : Term} {A : Placement} {r s u : RefState} {f : Names} {fr : Frame}
    (sim : CompareBisim t A r s f)
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u) :
    ∃ frS v f',
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      CompareBisim t A u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.nodes i a).mp live.2.1, (sim.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.wires _ _ live.2.2.2.2.2⟩
    have hCmp : FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests r i j :=
      sim.compareRequests_eq live.2.1 live.2.2.1
    have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs := by
      rw [hCmp]; exact rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests r i j) := by
      rw [hCmp]
    let stepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
      RefFire.fire live rule
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState :=
      ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
       frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    have hNodes' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ v.net.nodes := by
      intro m tg
      change (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      constructor
      · rintro (⟨hm, hmi, hmj⟩ | ⟨k, hk, rfl⟩)
        · rw [hOld m tg hm]
          exact .inl ⟨(sim.nodes m tg).mp hm, fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩
        · rw [hNew k tg hk]
          exact .inr ⟨k, hk, rfl⟩
      · rintro (⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩)
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes :=
            (sim.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hmf : f'.name (f.undo (f'.name m)) = f'.name m := by
            rw [hOld _ tg hmR, f.right]
          have hEqM : m = f.undo (f'.name m) := (f'.injective hmf).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', ?_, ?_⟩
          · intro h; apply hmi; rw [hOld m tg hmR', h]
          · intro h; apply hmj; rw [hOld m tg hmR', h]
        · have hEqM : m = r.net.nextId + k := f'.injective (hEq.trans (hNew k tg hk).symm)
          exact .inr ⟨k, hk, hEqM⟩
    have hWires' := contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A t := base_preserved_step stepS sim.baseS
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_⟩
    intro m tg hmU
    rw [FanExchangeGraph.contract_member] at hmU
    rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
    · rw [hOld m tg hmR]
      change FrontCopyFanHistory.requestAt v (f.name m) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR)
            (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
          request_preserved_step stepR hmR hmi hmj]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR
    · rw [hNew k tg hk]
      change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_born_step stepS k, request_born_step stepR k]
      have hFrS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action =
          (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
      have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past (f.name i) =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i := by
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs i a live.2.1
      have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past (f.name j) =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j := by
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs j b live.2.2.1
      have hPosEq : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
      have hNegEq : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
      have hPosEqR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
      have hNegEqR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
      rw [hPosEq, hNegEq, hPosEqR, hNegEqR, hFrS, hP, hN]

/-- Exact multi-step trace simulation of `RefFire FrontCopyFanHistory.compareRequests` across `CompareBisim`. -/
theorem CompareBisim.trace {t : Term} {A : Placement} {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : CompareBisim t A r s f)
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    ∃ gs v f',
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      CompareBisim t A u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step edge
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

/-! ### Section 2C: Global 1-Step Strong Diamond, Strip Lemma & Church-Rosser Confluence -/

/-- **1-Step Strong Local Diamond from a Common State** under `FrontCopyFanHistory.compareRequests`:
    for ANY well-formed state `r` with initial fork table `SourceForkRequests.lookup A t` and ANY
    two `RefFire FrontCopyFanHistory.compareRequests` steps from `r`, either they fire the exact
    same active pair (yielding identical successor state and action), or they are node-disjoint and
    close in 1 step on each side to `CompareBisim`-bisimilar states with swapped actions! -/
theorem compareRequests_local_diamond {t : Term} {A : Placement} {r u₁ u₂ : RefState} {f₁ f₂ : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (hBaseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r f₁ u₁)
    (e₂ : RefFire FrontCopyFanHistory.compareRequests r f₂ u₂) :
    (u₁ = u₂ ∧ f₁.action = f₂.action) ∨
    ∃ f₂' w₁ f₁' w₂ φ,
      RefFire FrontCopyFanHistory.compareRequests u₁ f₂' w₁ ∧
      RefFire FrontCopyFanHistory.compareRequests u₂ f₁' w₂ ∧
      f₂'.action = f₂.action ∧
      f₁'.action = f₁.action ∧
      CompareBisim t A w₁ w₂ φ := by
  cases e₁ with
  | @fire p₁ n₁ a₁ b₁ rhs₁ live₁ rule₁ =>
    cases e₂ with
    | @fire p₂ n₂ a₂ b₂ rhs₂ live₂ rule₂ =>
      rcases live₁.eq_or_disjoint wfR live₂ with ⟨rfl, rfl, rfl, rfl⟩ | apart
      · obtain rfl := Option.some.inj (rule₁.symm.trans rule₂)
        exact .inl ⟨rfl, rfl⟩
      · right
        have rev : DisjointPair p₂ n₂ p₁ n₁ :=
          ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩
        let step₁ : RefFire FrontCopyFanHistory.compareRequests r
            (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁)
            ⟨contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁,
             frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁ :: r.past⟩ :=
          RefFire.fire live₁ rule₁
        let step₂ : RefFire FrontCopyFanHistory.compareRequests r
            (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂)
            ⟨contract nativeSignature r.net p₂ n₂ a₂ b₂ rhs₂,
             frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂ :: r.past⟩ :=
          RefFire.fire live₂ rule₂
        let u1 : RefState :=
          ⟨contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁,
           frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁ :: r.past⟩
        let u2 : RefState :=
          ⟨contract nativeSignature r.net p₂ n₂ a₂ b₂ rhs₂,
           frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂ :: r.past⟩
        have hBaseU1 : (fun id => (SourcePlacementRecovery.fork? u1 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step₁ hBaseR
        have hBaseU2 : (fun id => (SourcePlacementRecovery.fork? u2 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step₂ hBaseR
        have hReqP2 : FrontCopyFanHistory.requestAt u1 p₂ = FrontCopyFanHistory.requestAt r p₂ := by
          simp only [FrontCopyFanHistory.requestAt, hBaseU1, hBaseR]
          exact request_preserved_step step₁ live₂.2.1 apart.1 apart.2.1
        have hReqN2 : FrontCopyFanHistory.requestAt u1 n₂ = FrontCopyFanHistory.requestAt r n₂ := by
          simp only [FrontCopyFanHistory.requestAt, hBaseU1, hBaseR]
          exact request_preserved_step step₁ live₂.2.2.1 apart.2.2.1 apart.2.2.2
        have hCmp2 : FrontCopyFanHistory.compareRequests u1 p₂ n₂ =
            FrontCopyFanHistory.compareRequests r p₂ n₂ := by
          simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP2, hReqN2]
        have hReqP1 : FrontCopyFanHistory.requestAt u2 p₁ = FrontCopyFanHistory.requestAt r p₁ := by
          simp only [FrontCopyFanHistory.requestAt, hBaseU2, hBaseR]
          exact request_preserved_step step₂ live₁.2.1 rev.1 rev.2.1
        have hReqN1 : FrontCopyFanHistory.requestAt u2 n₁ = FrontCopyFanHistory.requestAt r n₁ := by
          simp only [FrontCopyFanHistory.requestAt, hBaseU2, hBaseR]
          exact request_preserved_step step₂ live₁.2.2.1 rev.2.2.1 rev.2.2.2
        have hCmp1 : FrontCopyFanHistory.compareRequests u2 p₁ n₁ =
            FrontCopyFanHistory.compareRequests r p₁ n₁ := by
          simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP1, hReqN1]
        have live2' : ActiveAt nativeSignature u1.net p₂ n₂ a₂ b₂ := live₂.after_disjoint apart
        have live1' : ActiveAt nativeSignature u2.net p₁ n₁ a₁ b₁ := live₁.after_disjoint rev
        have rule2' : nativeRhs (FrontCopyFanHistory.compareRequests u1 p₂ n₂) a₂ b₂ = some rhs₂ := by
          rw [hCmp2]; exact rule₂
        have rule1' : nativeRhs (FrontCopyFanHistory.compareRequests u2 p₁ n₁) a₁ b₁ = some rhs₁ := by
          rw [hCmp1]; exact rule₁
        let f2' := frameOf FrontCopyFanHistory.compareRequests u1 p₂ n₂ a₂ b₂
        let f1' := frameOf FrontCopyFanHistory.compareRequests u2 p₁ n₁ a₁ b₁
        let w1 : RefState := ⟨contract nativeSignature u1.net p₂ n₂ a₂ b₂ rhs₂, f2' :: u1.past⟩
        let w2 : RefState := ⟨contract nativeSignature u2.net p₁ n₁ a₁ b₁ rhs₁, f1' :: u2.past⟩
        have step2' : RefFire FrontCopyFanHistory.compareRequests u1 f2' w1 := RefFire.fire live2' rule2'
        have step1' : RefFire FrontCopyFanHistory.compareRequests u2 f1' w2 := RefFire.fire live1' rule1'
        have hAct2' : f2'.action = (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).action := by
          change actionOf a₂ b₂ (FrontCopyFanHistory.compareRequests u1 p₂ n₂) =
            actionOf a₂ b₂ (FrontCopyFanHistory.compareRequests r p₂ n₂)
          rw [hCmp2]
        have hAct1' : f1'.action = (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).action := by
          change actionOf a₁ b₁ (FrontCopyFanHistory.compareRequests u2 p₁ n₁) =
            actionOf a₁ b₁ (FrontCopyFanHistory.compareRequests r p₁ n₁)
          rw [hCmp1]
        let P : ResidualAllocation.PairPatch Tag := ⟨p₁, n₁, a₁, b₁, rhs₁⟩
        let Q : ResidualAllocation.PairPatch Tag := ⟨p₂, n₂, a₂, b₂, rhs₂⟩
        have hpt : P.Typed nativeSignature := nativeRhs_valid _ _ _ _ rule₁
        have hqt : Q.Typed nativeSignature := nativeRhs_valid _ _ _ _ rule₂
        obtain ⟨φ, align⟩ := ResidualAllocation.compare nativeSignature r.net P Q live₁ live₂
          (ReachableNodeIds.of_wellFormed wfR) hpt hqt
        have wfU1 := contract_wellFormed wfR live₁ hpt
        have wfU2 := contract_wellFormed wfR live₂ hqt
        have wfW1 := contract_wellFormed wfU1 live2' hqt
        have wfW2 := contract_wellFormed wfU2 live1' hpt
        have hBaseW1 : (fun id => (SourcePlacementRecovery.fork? w1 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step2' hBaseU1
        have hBaseW2 : (fun id => (SourcePlacementRecovery.fork? w2 id).bind SourceForkRequests.fromOrigin) =
            SourceForkRequests.lookup A t := base_preserved_step step1' hBaseU2
        have hNodesW : ∀ m tg, (m, tg) ∈ w1.net.nodes ↔ (φ.name m, tg) ∈ w2.net.nodes := by
          intro m tg
          have hPerm := align.nodes.mem_iff (a := (φ.name m, tg))
          change (φ.name m, tg) ∈ (w1.net.renameNodes φ.name).nodes ↔ (φ.name m, tg) ∈ w2.net.nodes at hPerm
          rw [← hPerm]
          constructor
          · intro hm; exact List.mem_map.mpr ⟨(m, tg), hm, rfl⟩
          · intro hm
            obtain ⟨⟨m', tg'⟩, hm', hEq⟩ := List.mem_map.mp hm
            obtain ⟨hM, rfl⟩ := Prod.mk.inj hEq
            have := φ.injective hM
            subst this; exact hm'
        have hWiresW : ∀ x y, w1.net.HasWire x y →
            w2.net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y) := by
          intro x y hxy
          have hCol := ContractSquare.colorings (p := P) (q := Q) wfR live₁ live₂ apart hpt hqt align
          obtain ⟨hne, hAll⟩ := (WireObservation.wire_iff_colors (ends_unique wfW1) x y).mp hxy
          apply (WireObservation.wire_iff_colors (ends_unique wfW2) _ _).mpr
          refine ⟨fun eq => hne (renameEndpoint_inj φ eq), fun c hc => ?_⟩
          exact hAll (c ∘ renameEndpoint φ.name) ((hCol c).mpr hc)
        have hReqsW : ∀ m tg, (m, tg) ∈ w1.net.nodes →
            FrontCopyFanHistory.requestAt w2 (φ.name m) = FrontCopyFanHistory.requestAt w1 m := by
          intro m tg hm
          change (m, tg) ∈ (contract nativeSignature u1.net p₂ n₂ a₂ b₂ rhs₂).nodes at hm
          rw [FanExchangeGraph.contract_member] at hm
          rcases hm with ⟨hmU1, hmp2, hmn2⟩ | ⟨k, hk, rfl⟩
          · change (m, tg) ∈ (contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁).nodes at hmU1
            rw [FanExchangeGraph.contract_member] at hmU1
            rcases hmU1 with ⟨hmR, hmp1, hmn1⟩ | ⟨k, hk, rfl⟩
            · rw [align.survivor m tg hmR hmp1 hmn1 hmp2 hmn2]
              simp only [FrontCopyFanHistory.requestAt, hBaseW1, hBaseW2]
              have h1 := (request_preserved_step (base := SourceForkRequests.lookup A t) step2'
                (contract_retains_node hmR hmp1 hmn1) hmp2 hmn2).trans
                (request_preserved_step step₁ hmR hmp1 hmn1)
              have h2 := (request_preserved_step (base := SourceForkRequests.lookup A t) step1'
                (contract_retains_node hmR hmp2 hmn2) hmp1 hmn1).trans
                (request_preserved_step step₂ hmR hmp2 hmn2)
              exact h2.trans h1.symm
            · rw [align.first k tg hk]
              simp only [FrontCopyFanHistory.requestAt, hBaseW1, hBaseW2]
              have hBornU1 : (r.net.nextId + k, tg) ∈ u1.net.nodes :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
              have h1 : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) w1.past (r.net.nextId + k) =
                  FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u1.past (r.net.nextId + k) :=
                request_preserved_step step2' hBornU1
                  (r.net.fresh_disjoint live₂.2.1 k).symm (r.net.fresh_disjoint live₂.2.2.1 k).symm
              change FrontCopyFanHistory.history (SourceForkRequests.lookup A t) w2.past (u2.net.nextId + k) = _
              rw [h1, request_born_step step₁ k, request_born_step step1' k]
              have hP1' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u2.past p₁ =
                  FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past p₁ := by
                simpa only [FrontCopyFanHistory.requestAt, hBaseU2, hBaseR] using hReqP1
              have hN1' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u2.past n₁ =
                  FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past n₁ := by
                simpa only [FrontCopyFanHistory.requestAt, hBaseU2, hBaseR] using hReqN1
              have hPId1 : f1'.positiveId = p₁ := rfl
              have hNId1 : f1'.negativeId = n₁ := rfl
              have hPId0 : (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).positiveId = p₁ := rfl
              have hNId0 : (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).negativeId = n₁ := rfl
              rw [hPId1, hNId1, hPId0, hNId0, hAct1', hP1', hN1']
          · change FrontCopyFanHistory.requestAt w2 (φ.name ((P.fire nativeSignature r.net).nextId + k)) = _
            rw [align.second k tg hk]
            simp only [FrontCopyFanHistory.requestAt, hBaseW1, hBaseW2]
            have hBornU2 : (r.net.nextId + k, tg) ∈ u2.net.nodes :=
              List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
            have h2 : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) w2.past (r.net.nextId + k) =
                FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u2.past (r.net.nextId + k) :=
              request_preserved_step step1' hBornU2
                (r.net.fresh_disjoint live₁.2.1 k).symm (r.net.fresh_disjoint live₁.2.2.1 k).symm
            rw [h2, request_born_step step₂ k, request_born_step step2' k]
            have hP2' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u1.past p₂ =
                FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past p₂ := by
              simpa only [FrontCopyFanHistory.requestAt, hBaseU1, hBaseR] using hReqP2
            have hN2' : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) u1.past n₂ =
                FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past n₂ := by
              simpa only [FrontCopyFanHistory.requestAt, hBaseU1, hBaseR] using hReqN2
            have hPId2 : f2'.positiveId = p₂ := rfl
            have hNId2 : f2'.negativeId = n₂ := rfl
            have hPId0 : (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).positiveId = p₂ := rfl
            have hNId0 : (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).negativeId = n₂ := rfl
            rw [hPId2, hNId2, hPId0, hNId0, hAct2', hP2', hN2']
        exact ⟨f2', w1, f1', w2, φ, step2', step1', hAct2', hAct1',
          wfW1, wfW2, hNodesW, hWiresW, hBaseW1, hBaseW2, hReqsW⟩

/-- **1-Step Strong Diamond modulo `CompareBisim`**: given bisimilar states `r₁ ~ r₂` and any two
    `RefFire FrontCopyFanHistory.compareRequests` steps `r₁ → u₁` and `r₂ → u₂`, either they fire
    matching redexes (`u₁ ~ u₂` in 0 steps with equal actions) or they converge in 1 step each to
    bisimilar states `w₁ ~ w₂` with swapped actions. -/
theorem compareRequests_diamond_one {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ f₂ : Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r₁ f₁ u₁)
    (e₂ : RefFire FrontCopyFanHistory.compareRequests r₂ f₂ u₂) :
    (f₁.action = f₂.action ∧ ∃ ψ, CompareBisim t A u₁ u₂ ψ) ∨
    ∃ f₂' w₁ f₁' w₂ ψ,
      RefFire FrontCopyFanHistory.compareRequests u₁ f₂' w₁ ∧
      RefFire FrontCopyFanHistory.compareRequests u₂ f₁' w₂ ∧
      f₂'.action = f₂.action ∧
      f₁'.action = f₁.action ∧
      CompareBisim t A w₁ w₂ ψ := by
  obtain ⟨f₂0, u₂0, ψ0, e₂0, hAct20, hBis0⟩ := bisim.symm.step e₂
  rcases compareRequests_local_diamond bisim.wfR bisim.baseR e₁ e₂0 with ⟨rfl, hAct⟩ |
    ⟨f₂', w₁, f₁0, w₂0, ψ1, st2', st10, hA2', hA10, hBis1⟩
  · exact .inl ⟨hAct.trans hAct20, symmNames ψ0, hBis0.symm⟩
  · obtain ⟨f₁', w₂, ψ2, st1', hA1', hBis2⟩ := hBis0.symm.step st10
    exact .inr ⟨f₂', w₁, f₁', w₂, compNames ψ1 ψ2, st2', st1', hA2'.trans hAct20, hA1'.trans hA10,
      hBis1.trans hBis2⟩

/-- **Multi-Step `1`-Step vs `m`-Step Strip Lemma (`compareRequests_strip_diamond`)**:
    for ANY closed UTLC term `t`, ANY placement `A`, ANY `CompareBisim`-bisimilar states `r₁ ~ r₂`,
    ANY single step `r₁ --f₁--> u₁`, and ANY `m`-step trace `r₂ --fs₂--> u₂` under
    `FrontCopyFanHistory.compareRequests`, there exist closing traces `u₁ --gs₁--> w₁` (`≤ m` steps)
    and `u₂ --gs₂--> w₂` (`≤ 1` step) such that:
    1. `CompareBisim t A w₁ w₂ ψ` (hence identical `graphOf`, `requestAt`, and `compareRequests` modulo `ψ`),
    2. `((f₁ :: gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action)` (exact action multiset!). -/
theorem compareRequests_strip_diamond {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ : Frame} {fs₂ : List Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r₁ f₁ u₁)
    (tr₂ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ r₂ u₂) :
    ∃ gs₁ gs₂ w₁ w₂ ψ,
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
      gs₁.length ≤ fs₂.length ∧
      gs₂.length ≤ 1 ∧
      CompareBisim t A w₁ w₂ ψ ∧
      graphOf w₁.net = graphOf w₂.net ∧
      ((f₁ :: gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) := by
  induction tr₂ generalizing r₁ u₁ f₁ φ with
  | nil =>
    obtain ⟨f₁', w₂, ψ, st1', hAct1', hBis'⟩ := bisim.step e₁
    exact ⟨[], [f₁'], u₁, w₂, ψ, .nil, .cons st1' .nil, Nat.le_refl 0, Nat.le_refl 1,
      hBis', hBis'.graphOf_eq, by simp [hAct1']⟩
  | @cons s₂ f₂ s₂' rest u₂' e₂ tail ih =>
    rcases compareRequests_diamond_one bisim e₁ e₂ with ⟨hAct, ψ0, hBis0⟩ |
      ⟨f₂', v₁, f₁', v₂, ψ0, st2', st1', hA2', hA1', hBis0⟩
    · obtain ⟨gs₁, w₁, ψ1, tr1, hActs1, hBis1⟩ := hBis0.symm.trace tail
      have hLen : gs₁.length = rest.length := by
        have h := congrArg List.length hActs1; simpa using h
      exact ⟨gs₁, [], w₁, u₂', symmNames ψ1, tr1, .nil, by simp [hLen], Nat.zero_le 1,
        hBis1.symm, hBis1.symm.graphOf_eq, by simp [hAct, hActs1]⟩
    · have hId : CompareBisim t A s₂' s₂' idNames := by
        have wf := FixedReference.wellFormed bisim.wfS e₂
        have hb := base_preserved_step e₂ bisim.baseS
        exact ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
          hb, hb, fun _ _ _ => rfl⟩
      obtain ⟨gs1', gs₂, w₂', w₂, ψ2, tr1', tr2', hL1', hL2', hBis2, _, hPerm'⟩ := ih hId st1'
      obtain ⟨gs1Tail, w₁, ψ1, tr1Tail, hActsTail, hBis1⟩ := hBis0.symm.trace tr1'
      have hLenTail : gs1Tail.length = gs1'.length := by
        have h := congrArg List.length hActsTail; simpa using h
      have hBisW := hBis1.symm.trans hBis2
      refine ⟨f₂' :: gs1Tail, gs₂, w₁, w₂, compNames (symmNames ψ1) ψ2,
        .cons st2' tr1Tail, tr2', by simp; omega, hL2', hBisW, hBisW.graphOf_eq, ?_⟩
      simp only [List.map_cons, List.cons_append, List.map_append] at hPerm' ⊢
      rw [hA2', hActsTail]
      have hSwap : (f₁.action :: f₂.action :: gs1'.map Frame.action).Perm
          (f₂.action :: f₁.action :: gs1'.map Frame.action) := List.Perm.swap ..
      rw [hA1'] at hPerm'
      exact hSwap.trans (hPerm'.cons f₂.action)

/-- **Full Multi-Step `k`-Step vs `m`-Step Church-Rosser Confluence Diamond
    (`compareRequests_multi_step_confluence`)**:
    for ANY closed UTLC term `t`, ANY placement `A`, ANY reachable state `r` (under ANY prior oracle `o`),
    and ANY two `RefFire FrontCopyFanHistory.compareRequests` traces `tr₁` (`k` steps) and `tr₂` (`m` steps)
    starting from `r`:
    there exist closing traces `u₁ --gs₁--> w₁` (`≤ m` steps) and `u₂ --gs₂--> w₂` (`≤ k` steps) such that:
    1. `CompareBisim t A w₁ w₂ ψ` (exact bijection preserving nodes, wires, `FrontCopyFanHistory.requestAt`,
       and `FrontCopyFanHistory.compareRequests` verdicts on all live nodes!),
    2. `graphOf w₁.net = graphOf w₂.net` (identical physical interaction graph!),
    3. `((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action)` (exact action multiset!). -/
theorem compareRequests_multi_step_confluence {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {p : Nat} {r u₁ u₂ : RefState} {fs₁ fs₂ : List Frame}
    (pre : Steps (RefStep o) p (refInit A t) r)
    (tr₁ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ r u₁)
    (tr₂ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ r u₂) :
    ∃ gs₁ gs₂ w₁ w₂ ψ,
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
      gs₁.length ≤ fs₂.length ∧
      gs₂.length ≤ fs₁.length ∧
      CompareBisim t A w₁ w₂ ψ ∧
      graphOf w₁.net = graphOf w₂.net ∧
      (∀ m₁ tg₁ m₂ tg₂, (m₁, tg₁) ∈ w₁.net.nodes → (m₂, tg₂) ∈ w₁.net.nodes →
        FrontCopyFanHistory.compareRequests w₂ (ψ.name m₁) (ψ.name m₂) =
          FrontCopyFanHistory.compareRequests w₁ m₁ m₂) ∧
      ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) := by
  suffices hGen : ∀ {r₁ r₂ u₁ u₂ : RefState} {fs₁ fs₂ : List Frame} {φ : Names},
      CompareBisim t A r₁ r₂ φ →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ r₁ u₁ →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ r₂ u₂ →
      ∃ gs₁ gs₂ w₁ w₂ ψ,
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
        gs₁.length ≤ fs₂.length ∧
        gs₂.length ≤ fs₁.length ∧
        CompareBisim t A w₁ w₂ ψ ∧
        ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) by
    obtain ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hPerm⟩ :=
      hGen (CompareBisim.refl ct pre) tr₁ tr₂
    exact ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hBis.graphOf_eq,
      fun _ _ _ _ h1 h2 => hBis.compareRequests_eq h1 h2, hPerm⟩
  intro r₁ r₂ u₁ u₂ fs₁ fs₂ φ bisim tr1 tr2
  induction tr1 generalizing r₂ u₂ fs₂ φ with
  | nil =>
    obtain ⟨gs₁, w₁, ψ, t1, hActs, hBis⟩ := bisim.symm.trace tr2
    have hLen : gs₁.length = fs₂.length := by
      have h := congrArg List.length hActs; simpa using h
    exact ⟨gs₁, [], w₁, u₂, symmNames ψ, t1, .nil, by omega, Nat.le_refl 0, hBis.symm, by simp [hActs]⟩
  | @cons s₁ f₁ s₁' tail₁ _ e₁ trTail₁ ih =>
    obtain ⟨hs₁, hs₂, v₁, v₂, ψ1, trV1, trV2, hL1, hL2, hBis1, _, hPerm1⟩ :=
      compareRequests_strip_diamond bisim e₁ tr2
    have hId1 : CompareBisim t A s₁' s₁' idNames := by
      have wf := FixedReference.wellFormed bisim.wfR e₁
      have hb := base_preserved_step e₁ bisim.baseR
      exact ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
        hb, hb, fun _ _ _ => rfl⟩
    obtain ⟨ks₁, ks₂', w₁, w₂', ψ2, trW1, trW2', hLK1, hLK2, hBis2, hPerm2⟩ := ih hId1 trV1
    obtain ⟨ks₂, w₂, ψ3, trW2, hActsW2, hBis3⟩ := hBis1.trace trW2'
    have hLenKs2 : ks₂.length = ks₂'.length := by
      have h := congrArg List.length hActsW2; simpa using h
    refine ⟨ks₁, hs₂ ++ ks₂, w₁, w₂, compNames ψ2 ψ3, trW1, trV2.append trW2, by omega, by simp; omega,
      hBis2.trans hBis3, ?_⟩
    simp only [List.cons_append, List.map_cons, List.map_append] at hPerm1 hPerm2 ⊢
    rw [hActsW2]
    have hA : (f₁.action :: (tail₁.map Frame.action ++ ks₁.map Frame.action)).Perm
        (f₁.action :: (hs₁.map Frame.action ++ ks₂'.map Frame.action)) := hPerm2.cons f₁.action
    have hB : (f₁.action :: (hs₁.map Frame.action ++ ks₂'.map Frame.action)).Perm
        ((fs₂.map Frame.action ++ hs₂.map Frame.action) ++ ks₂'.map Frame.action) := by
      simpa [List.cons_append] using hPerm1.append_right (ks₂'.map Frame.action)
    simpa [List.append_assoc] using hA.trans hB

/-- **Global `O1` Schedule-Independence for ALL Closed UTLC Terms under `FrontCopyFanHistory.compareRequests`**:
    for EVERY closed UTLC term `t`, EVERY placement `A`, and ANY two halting
    `RefFire FrontCopyFanHistory.compareRequests` traces from `refInit A t`, they MUST agree on:
    1. Physical terminal interaction graph (`graphOf z₁.net = graphOf z₂.net`),
    2. Full `CompareBisim` (preserving `requestAt` and `compareRequests` modulo a node bijection `ψ`),
    3. Exact action multiset permutation (`(fs₁.map Frame.action).Perm (fs₂.map Frame.action)`),
    4. Exact total step count (`fs₁.length = fs₂.length`),
    5. Exact `COMM` step count and exact `ANN` step count,
    6. `FanFree z₁.net ↔ FanFree z₂.net`,
    7. `∀ v, ReadsRoot z₁.net v ↔ ReadsRoot z₂.net v`! -/
theorem compareRequests_global_schedule_independence {t : Term} {A : Placement} (ct : t.Closed)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ (refInit A t) z₁)
    (tr₂ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ (refInit A t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    (∃ ψ, CompareBisim t A z₁ z₂ ψ) ∧
    (fs₁.map Frame.action).Perm (fs₂.map Frame.action) ∧
    fs₁.length = fs₂.length ∧
    fs₁.countP (fun f => f.action.pairing == some false) =
      fs₂.countP (fun f => f.action.pairing == some false) ∧
    fs₁.countP (fun f => f.action.pairing == some true) =
      fs₂.countP (fun f => f.action.pairing == some true) ∧
    (FanFree z₁.net ↔ FanFree z₂.net) ∧
    (∀ v, ReadsRoot z₁.net v ↔ ReadsRoot z₂.net v) := by
  obtain ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, _, _, hBis, hGr, _, hPerm⟩ :=
    compareRequests_multi_step_confluence (o := FrontCopyFanHistory.compareRequests) ct .nil tr₁ tr₂
  have hEmpty1 : gs₁ = [] ∧ w₁ = z₁ := by
    cases t1 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ =>
      cases edge with
      | fire live _ => exact False.elim (stop₁ _ _ _ _ live)
  have hEmpty2 : gs₂ = [] ∧ w₂ = z₂ := by
    cases t2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ =>
      cases edge with
      | fire live _ => exact False.elim (stop₂ _ _ _ _ live)
  rcases hEmpty1 with ⟨rfl, rfl⟩
  rcases hEmpty2 with ⟨rfl, rfl⟩
  simp only [List.append_nil] at hPerm
  have hLen : fs₁.length = fs₂.length := by
    have h := hPerm.length_eq; simpa using h
  have hComm : fs₁.countP (fun f => f.action.pairing == some false) =
      fs₂.countP (fun f => f.action.pairing == some false) := by
    have h := hPerm.countP_eq (fun a => a.pairing == some false)
    simpa [List.countP_map] using h
  have hAnn : fs₁.countP (fun f => f.action.pairing == some true) =
      fs₂.countP (fun f => f.action.pairing == some true) := by
    have h := hPerm.countP_eq (fun a => a.pairing == some true)
    simpa [List.countP_map] using h
  have hFF : FanFree w₁.net ↔ FanFree w₂.net :=
    ⟨fanFree_of_graphOf_eq hGr, fanFree_of_graphOf_eq hGr.symm⟩
  have hRead : ∀ v, ReadsRoot w₁.net v ↔ ReadsRoot w₂.net v := by
    intro v
    have h1 : ReadsRoot w₁.net v ↔ Readback.graphRoot? (graphOf w₁.net) = some v :=
      Readback.graphRoot_spec (graphOf w₁.net) v
    have h2 : ReadsRoot w₂.net v ↔ Readback.graphRoot? (graphOf w₂.net) = some v :=
      Readback.graphRoot_spec (graphOf w₂.net) v
    rw [h1, h2, hGr]
  exact ⟨hGr, ⟨ψ, hBis⟩, hPerm, hLen, hComm, hAnn, hFF, hRead⟩

/-- **Global Uniform Termination & Prefix Completion under `FrontCopyFanHistory.compareRequests`**:
    if ANY trace from `refInit A t` halts in `N` steps, then EVERY trace `trPre` from `refInit A t`
    has length `≤ N` and extends to a halting trace of exact length `N` with identical terminal graph
    and action multiset! -/
theorem compareRequests_uniform_completion {t : Term} {A : Placement} (ct : t.Closed)
    {fs pre : List Frame} {z u : RefState}
    (trHalt : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (trPre : Trace (RefFire FrontCopyFanHistory.compareRequests) pre (refInit A t) u) :
    pre.length ≤ fs.length ∧
    ∃ rest z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) rest u z' ∧
      NoActivePair nativeSignature z'.net ∧
      (pre ++ rest).length = fs.length ∧
      graphOf z'.net = graphOf z.net ∧
      ((pre ++ rest).map Frame.action).Perm (fs.map Frame.action) := by
  obtain ⟨gs₁, gs₂, w₁, w₂, _, t1, t2, _, _, hBis, hGr, _, hPerm⟩ :=
    compareRequests_multi_step_confluence (o := FrontCopyFanHistory.compareRequests) ct .nil trHalt trPre
  have hEmpty1 : gs₁ = [] ∧ w₁ = z := by
    cases t1 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ =>
      cases edge with
      | fire live _ => exact False.elim (stop _ _ _ _ live)
  obtain ⟨rfl, rfl⟩ := hEmpty1
  simp only [List.append_nil] at hPerm
  have hLenEq : (pre ++ gs₂).length = fs.length := by
    have h := hPerm.symm.length_eq
    simpa [List.length_map, List.length_append] using h
  have stop2 : NoActivePair nativeSignature w₂.net :=
    noActivePair_of_graphOf_eq hBis.wfR hBis.wfS hGr stop
  exact ⟨by simp [List.length_append] at hLenEq; omega, gs₂, w₂, t2, stop2, hLenEq, hGr.symm, hPerm.symm⟩

/-! ### Section 2D: Concrete Multi-Redex Parallel `COMM`-Bearing Instantiations (Left-First, Right-First, Interleaved) -/

/-- Fast equivalent of `FrontCopyFanHistory.compareRequests` using a precomputed initial fork table
    `base`, avoiding repeated `SourcePlacementRecovery.fromGraph` recomputation in kernel proofs. -/
def fastCompare (base : Nat → Option SourceForkRequests.Request) (r : RefState) (i j : Nat) : Bool :=
  match FrontCopyFanHistory.history base r.past i, FrontCopyFanHistory.history base r.past j with
  | some p, some n => (p.owner, p.base.cut) == (n.owner, n.base.cut)
  | _, _ => false

private theorem fastCompare_eq_compareRequests {t : Term} {A : Placement} {r : RefState}
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t) (i j : Nat) :
    fastCompare (SourceForkRequests.lookup A t) r i j = FrontCopyFanHistory.compareRequests r i j := by
  simp only [fastCompare, FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt,
    FrontCopyFanHistory.requestAt, hBase]
  cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i <;>
    cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j <;> rfl

/-- Priority-driven deterministic move selector over `PortOrigin.First.moves`, evaluating the
    oracle strictly on `DUP+ × DUP−` fan contacts. -/
def pickBy (sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move)
    (o : Oracle) (r : RefState) : Option RefState := do
  let m ← sel (PortOrigin.First.moves r.net)
  let bit := if m.a == .dupPos && m.b == .dupNeg then o r m.i m.j else false
  let rhs ← nativeRhs bit m.a m.b
  return ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,
    ⟨r.net, m.i, m.j, actionOf m.a m.b bit⟩ :: r.past⟩

/-- Bounded deterministic scheduler under oracle `o`. -/
def runBy (sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move) (o : Oracle) :
    Nat → RefState → Option RefState
  | 0, r => if (PortOrigin.First.moves r.net).isEmpty then some r else none
  | k + 1, r => match pickBy sel o r with
    | none => some r
    | some s => runBy sel o k s

private theorem pickBy_sound {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    {o : Oracle} {r s : RefState} (h : pickBy sel o r = some s) : RefStep o r s := by
  obtain ⟨m, hm, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rhs, choice, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have live := (PortOrigin.First.mem_moves r.net m).mp (hSel _ _ hm)
  by_cases hfan : m.a = .dupPos ∧ m.b = .dupNeg
  · obtain ⟨ha, hb⟩ := hfan
    have hcond : (m.a == .dupPos && m.b == .dupNeg) = true := by simp [ha, hb]
    simp only [hcond, ↓reduceIte] at choice ⊢
    exact ⟨_, RefFire.fire live choice⟩
  · have hcond : (m.a == .dupPos && m.b == .dupNeg) = false := by
      cases h1 : m.a <;> cases h2 : m.b <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at choice ⊢
    have hRhs : nativeRhs (o r m.i m.j) m.a m.b = some rhs := by
      cases ho : o r m.i m.j
      · exact choice
      · exact (oracle_irrelevant_off_fans m.a m.b hfan).symm.trans choice
    have hAct : actionOf m.a m.b false = actionOf m.a m.b (o r m.i m.j) := by
      simp [actionOf, hcond]
    rw [hAct]
    exact ⟨_, RefFire.fire live hRhs⟩

private theorem pickBy_none {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    (hNone : ∀ ms, sel ms = none → ms = [])
    {o : Oracle} {r : RefState} (h : pickBy sel o r = none) : Terminal (RefStep o) r := by
  apply (ref_terminal_iff o r).mpr
  intro i j a b active
  have mem := (PortOrigin.First.mem_moves r.net ⟨i, j, a, b⟩).mpr active
  cases hp : sel (PortOrigin.First.moves r.net) with
  | none => rw [hNone _ hp] at mem; cases mem
  | some m =>
    have live := (PortOrigin.First.mem_moves r.net m).mp (hSel _ _ hp)
    obtain ⟨rhs, rule⟩ := Option.isSome_iff_exists.mp
      (nativeRhs_total _ _ live.2.2.2.1 live.2.2.2.2.1
        (if m.a == .dupPos && m.b == .dupNeg then o r m.i m.j else false))
    simp [pickBy, hp] at h
    exact h rhs (by simpa using rule)

theorem runBy_sound {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    (hNone : ∀ ms, sel ms = none → ms = [])
    {o : Oracle} {fuel : Nat} {r z : RefState} (found : runBy sel o fuel r = some z) :
    ∃ fs, Trace (RefFire o) fs r z ∧ fs.length ≤ fuel ∧ NoActivePair nativeSignature z.net ∧
      z.past = fs.reverse ++ r.past := by
  have hSteps : (∃ n ≤ fuel, Steps (RefStep o) n r z) ∧ Terminal (RefStep o) z := by
    induction fuel generalizing r with
    | zero =>
      unfold runBy at found
      split at found
      · rename_i hemp; cases found
        refine ⟨⟨0, Nat.le_refl _, .nil⟩, (ref_terminal_iff o z).mpr fun i j a b act => ?_⟩
        have mem := (PortOrigin.First.mem_moves z.net ⟨i, j, a, b⟩).mpr act
        rw [List.isEmpty_iff.mp hemp] at mem; cases mem
      · cases found
    | succ fuel ih =>
      unfold runBy at found
      split at found
      · rename_i hnone; cases found
        exact ⟨⟨0, Nat.zero_le _, .nil⟩, pickBy_none hSel hNone hnone⟩
      · rename_i s hsome
        obtain ⟨⟨n, hle, tail⟩, stop⟩ := ih found
        exact ⟨⟨n + 1, by omega, .cons (pickBy_sound hSel hsome) tail⟩, stop⟩
  obtain ⟨⟨n, hle, steps⟩, stop⟩ := hSteps
  obtain ⟨fs, tr, hlen⟩ := steps.labels
  exact ⟨fs, tr, hlen ▸ hle, (ref_terminal_iff o z).mp stop, FixedReference.past_of_trace tr⟩

private theorem trace_fastCompare_to_compareRequests {t : Term} {A : Placement}
    {fs : List Frame} {r z : RefState}
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t)
    (tr : Trace (RefFire (fastCompare (SourceForkRequests.lookup A t))) fs r z) :
    Trace (RefFire FrontCopyFanHistory.compareRequests) fs r z := by
  induction tr with
  | nil => exact .nil
  | @cons s f v _ _ edge _ ih =>
    have hStep : RefFire FrontCopyFanHistory.compareRequests s f v := by
      cases edge with
      | @fire i j a b rhs live rule =>
        have hEq := fastCompare_eq_compareRequests hBase i j
        have hFr : frameOf (fastCompare (SourceForkRequests.lookup A t)) s i j a b =
            frameOf FrontCopyFanHistory.compareRequests s i j a b := by
          simp [frameOf, hEq]
        rw [hFr]
        exact RefFire.fire live (hEq ▸ rule)
    exact .cons hStep (ih (base_preserved_step hStep hBase))

theorem runBy_fastCompare_sound {sel : List PortOrigin.Trace.Move → Option PortOrigin.Trace.Move}
    (hSel : ∀ ms m, sel ms = some m → m ∈ ms)
    (hNone : ∀ ms, sel ms = none → ms = [])
    {t : Term} {A : Placement} (ct : t.Closed) {fuel : Nat} {z : RefState}
    (found : runBy sel (fastCompare (SourceForkRequests.lookup A t)) fuel (refInit A t) = some z) :
    ∃ fs, Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) z ∧
      fs.length ≤ fuel ∧ NoActivePair nativeSignature z.net ∧
      z.past = fs.reverse := by
  obtain ⟨fs, trFast, hle, stop, past⟩ := runBy_sound hSel hNone found
  have hBase0 := base_of_steps (o := FrontCopyFanHistory.compareRequests) ct (A := A) (k := 0) .nil
  exact ⟨fs, trace_fastCompare_to_compareRequests hBase0 trFast, hle, stop, by simpa [refInit] using past⟩

/-- Left-first selector (picks the first enabled move). -/
def selHead (ms : List PortOrigin.Trace.Move) : Option PortOrigin.Trace.Move := ms.head?

/-- Right-first selector (picks the last enabled move). -/
def selLast (ms : List PortOrigin.Trace.Move) : Option PortOrigin.Trace.Move := ms.getLast?

/-- Eager-COMM selector (prioritizes `DUP+ × DUP−` fan interactions, else head). -/
def selFan (ms : List PortOrigin.Trace.Move) : Option PortOrigin.Trace.Move :=
  (ms.find? fun m => m.a == .dupPos && m.b == .dupNeg).orElse fun _ => ms.head?

private theorem selHead_mem (ms : List PortOrigin.Trace.Move) (m : PortOrigin.Trace.Move)
    (h : selHead ms = some m) : m ∈ ms := List.mem_of_mem_head? h

private theorem selHead_none (ms : List PortOrigin.Trace.Move) (h : selHead ms = none) : ms = [] := by
  cases ms <;> simp_all [selHead]

private theorem selLast_mem (ms : List PortOrigin.Trace.Move) (m : PortOrigin.Trace.Move)
    (h : selLast ms = some m) : m ∈ ms := List.mem_of_getLast? h

private theorem selLast_none (ms : List PortOrigin.Trace.Move) (h : selLast ms = none) : ms = [] := by
  cases ms with
  | nil => rfl
  | cons x xs => simp [selLast] at h

private theorem selFan_mem (ms : List PortOrigin.Trace.Move) (m : PortOrigin.Trace.Move)
    (h : selFan ms = some m) : m ∈ ms := by
  unfold selFan at h
  cases hf : ms.find? (fun m => m.a == .dupPos && m.b == .dupNeg) with
  | some m' => simp [Option.orElse, hf] at h; subst h; exact List.mem_of_find?_eq_some hf
  | none => simp [Option.orElse, hf] at h; exact List.mem_of_mem_head? h

private theorem selFan_none (ms : List PortOrigin.Trace.Move) (h : selFan ms = none) : ms = [] := by
  cases ms with
  | nil => rfl
  | cons x xs =>
    unfold selFan at h
    cases hf : (x :: xs).find? (fun m => m.a == .dupPos && m.b == .dupNeg) <;>
      simp [Option.orElse, hf] at h

/-- Parallel two-redex `COMM`-bearing application `(λx. λy. x y) ((C_2 C_2) I) ((C_2 C_2) I)`
    (`4` genuine `COMM`s, `18` `ANN`s, normalizes to `I`). -/
def parAppComm : Term :=
  .app (.app (.lam (.lam (.app (.var 1) (.var 0)))) commId) commId

/-- Parallel Church-pair of two independent `C_2 C_2` redexes `λz. z (C_2 C_2) (C_2 C_2)`
    (`4` genuine `COMM`s, `12` `ANN`s, normalizes to `λz. z C_4 C_4`). -/
def parPairC22 : Term :=
  .lam (.app (.app (.var 0) (churchExp 2 2)) (churchExp 2 2))

theorem parAppComm_closed : parAppComm.Closed :=
  ⟨⟨⟨Nat.lt_succ_self 1, Nat.zero_lt_succ 1⟩, commId_closed⟩, commId_closed⟩

private theorem scoped_mono {t : Term} {d e : Nat} (h : t.Scoped d) (hle : d ≤ e) : t.Scoped e := by
  induction t generalizing d e with
  | var i => exact Nat.lt_of_lt_of_le h hle
  | lam b ih => exact ih h (Nat.add_le_add_right hle 1)
  | app f a ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩

theorem parPairC22_closed : parPairC22.Closed :=
  ⟨⟨Nat.zero_lt_succ 0, scoped_mono (churchExp_closed 2 2) (Nat.zero_le 1)⟩,
   scoped_mono (churchExp_closed 2 2) (Nat.zero_le 1)⟩

private def isFanFreeNet (g : Net Tag) : Bool :=
  g.nodes.all fun nt => nt.2 != .dupPos && nt.2 != .dupNeg

private theorem fanFree_of_isFanFreeNet {g : Net Tag} (h : isFanFreeNet g = true) : FanFree g := by
  intro id tag hmem
  have hAll := List.all_eq_true.mp h (id, tag) hmem
  simp only [Bool.and_eq_true, bne_iff_ne] at hAll
  exact hAll

private def threeScheduleAudit (t v : Term) (fuel steps comms anns : Nat) (checkFF : Bool) : Bool :=
  let o := fastCompare (SourceForkRequests.lookup allLAPP t)
  match runBy selHead o fuel (refInit allLAPP t),
        runBy selLast o fuel (refInit allLAPP t),
        runBy selFan o fuel (refInit allLAPP t) with
  | some s1, some s2, some s3 =>
    let a1 := s1.past.reverse.map Frame.action
    let a2 := s2.past.reverse.map Frame.action
    let a3 := s3.past.reverse.map Frame.action
    (s1.past.length == steps) &&
    (s1.past.countP (fun f => f.action.pairing == some false) == comms) &&
    (s1.past.countP (fun f => f.action.pairing == some true) == anns) &&
    (a1 != a2) && (a1 != a3) && (a2 != a3) &&
    (!checkFF || isFanFreeNet s1.net) &&
    (Readback.graphRoot? (graphOf s1.net) == some v)
  | _, _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem parAppComm_three_audit :
    threeScheduleAudit parAppComm idTerm 120 98 4 18 true = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem parPairC22_three_audit :
    threeScheduleAudit parPairC22 (.lam (.app (.app (.var 0) (church 4)) (church 4))) 120 100 4 12 false = true := by
  decide +kernel

/-- **Concrete Multi-Redex Parallel `COMM` Schedule-Independence (`parAppComm`)**:
    On `(λx. λy. x y) ((C_2 C_2) I) ((C_2 C_2) I)`, three pairwise-distinct schedules (left-first,
    right-first, eager-COMM) execute directly under `FrontCopyFanHistory.compareRequests`, and
    `compareRequests_global_schedule_independence` certifies that ALL THREE (and EVERY other halting
    schedule!) produce the exact same terminal `graphOf`, exact `CompareBisim`, identical action
    multiset (`98` steps, `4` genuine `COMM`s, `18` `ANN`s), `FanFree`, and `ReadsRoot idTerm`! -/
theorem parAppComm_parallel_schedule_independence :
    ∃ (fs1 fs2 fs3 : List Frame) (z1 z2 z3 : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs1 (refInit allLAPP parAppComm) z1 ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs2 (refInit allLAPP parAppComm) z2 ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs3 (refInit allLAPP parAppComm) z3 ∧
      NoActivePair nativeSignature z1.net ∧
      NoActivePair nativeSignature z2.net ∧
      NoActivePair nativeSignature z3.net ∧
      fs1.map Frame.action ≠ fs2.map Frame.action ∧
      fs1.map Frame.action ≠ fs3.map Frame.action ∧
      fs2.map Frame.action ≠ fs3.map Frame.action ∧
      graphOf z1.net = graphOf z2.net ∧
      graphOf z2.net = graphOf z3.net ∧
      (fs1.map Frame.action).Perm (fs2.map Frame.action) ∧
      (fs2.map Frame.action).Perm (fs3.map Frame.action) ∧
      fs1.length = 98 ∧ fs2.length = 98 ∧ fs3.length = 98 ∧
      fs1.countP (fun f => f.action.pairing == some false) = 4 ∧
      fs2.countP (fun f => f.action.pairing == some false) = 4 ∧
      fs3.countP (fun f => f.action.pairing == some false) = 4 ∧
      fs1.countP (fun f => f.action.pairing == some true) = 18 ∧
      fs2.countP (fun f => f.action.pairing == some true) = 18 ∧
      fs3.countP (fun f => f.action.pairing == some true) = 18 ∧
      FanFree z1.net ∧ FanFree z2.net ∧ FanFree z3.net ∧
      ReadsRoot z1.net idTerm ∧ ReadsRoot z2.net idTerm ∧ ReadsRoot z3.net idTerm := by
  have hA := parAppComm_three_audit
  unfold threeScheduleAudit at hA
  dsimp only at hA
  cases h1 : runBy selHead (fastCompare (SourceForkRequests.lookup allLAPP parAppComm)) 120 (refInit allLAPP parAppComm) with
  | none => rw [h1] at hA; cases hA
  | some s1 =>
    cases h2 : runBy selLast (fastCompare (SourceForkRequests.lookup allLAPP parAppComm)) 120 (refInit allLAPP parAppComm) with
    | none => rw [h1, h2] at hA; cases hA
    | some s2 =>
      cases h3 : runBy selFan (fastCompare (SourceForkRequests.lookup allLAPP parAppComm)) 120 (refInit allLAPP parAppComm) with
      | none => rw [h1, h2, h3] at hA; cases hA
      | some s3 =>
        rw [h1, h2, h3] at hA
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, bne_iff_ne, beq_iff_eq] at hA
        obtain ⟨⟨⟨⟨⟨⟨⟨hLen1, hComm1⟩, hAnn1⟩, hNe12⟩, hNe13⟩, hNe23⟩, hFF1Or⟩, hRb1⟩ := hA
        have hFF1 : isFanFreeNet s1.net = true := hFF1Or.resolve_left (by decide)
        obtain ⟨fs1, tr1, _, stop1, past1⟩ := runBy_fastCompare_sound selHead_mem selHead_none parAppComm_closed h1
        obtain ⟨fs2, tr2, _, stop2, past2⟩ := runBy_fastCompare_sound selLast_mem selLast_none parAppComm_closed h2
        obtain ⟨fs3, tr3, _, stop3, past3⟩ := runBy_fastCompare_sound selFan_mem selFan_none parAppComm_closed h3
        have rev1 : s1.past.reverse = fs1 := by simpa using congrArg List.reverse past1
        have rev2 : s2.past.reverse = fs2 := by simpa using congrArg List.reverse past2
        have rev3 : s3.past.reverse = fs3 := by simpa using congrArg List.reverse past3
        rw [rev1] at hNe12 hNe13
        rw [rev2] at hNe12 hNe23
        rw [rev3] at hNe13 hNe23
        have hL1 : fs1.length = 98 := by
          have := congrArg List.length rev1; simp [hLen1] at this; exact this.symm
        have hC1 : fs1.countP (fun f => f.action.pairing == some false) = 4 := by
          rw [← rev1, List.countP_reverse]; exact hComm1
        have hAn1 : fs1.countP (fun f => f.action.pairing == some true) = 18 := by
          rw [← rev1, List.countP_reverse]; exact hAnn1
        have ff1 : FanFree s1.net := fanFree_of_isFanFreeNet hFF1
        have rb1 : ReadsRoot s1.net idTerm := (Readback.graphRoot_spec (graphOf s1.net) idTerm).mpr hRb1
        -- Apply GLOBAL O1 schedule-independence!
        obtain ⟨hGr12, _, hP12, hL12, hC12, hAn12, hFF12, hRb12⟩ :=
          compareRequests_global_schedule_independence parAppComm_closed tr1 tr2 stop1 stop2
        obtain ⟨hGr23, _, hP23, hL23, hC23, hAn23, hFF23, hRb23⟩ :=
          compareRequests_global_schedule_independence parAppComm_closed tr2 tr3 stop2 stop3
        exact ⟨fs1, fs2, fs3, s1, s2, s3, tr1, tr2, tr3, stop1, stop2, stop3,
          hNe12, hNe13, hNe23, hGr12, hGr23, hP12, hP23,
          hL1, hL12.symm.trans hL1, hL23.symm.trans (hL12.symm.trans hL1),
          hC1, hC12.symm.trans hC1, hC23.symm.trans (hC12.symm.trans hC1),
          hAn1, hAn12.symm.trans hAn1, hAn23.symm.trans (hAn12.symm.trans hAn1),
          ff1, hFF12.mp ff1, hFF23.mp (hFF12.mp ff1),
          rb1, (hRb12 idTerm).mp rb1, (hRb23 idTerm).mp ((hRb12 idTerm).mp rb1)⟩

/-- **Concrete Multi-Redex Parallel Pair `COMM` Schedule-Independence (`parPairC22`)**:
    On `λz. z (C_2 C_2) (C_2 C_2)`, three pairwise-distinct schedules (left-first, right-first,
    eager-COMM) execute directly under `FrontCopyFanHistory.compareRequests`, certified by
    `compareRequests_global_schedule_independence` to converge to identical `graphOf`, identical
    action multiset (`100` steps, `4` genuine `COMM`s, `12` `ANN`s), and `ReadsRoot (λz. z C_4 C_4)`! -/
theorem parPairC22_parallel_schedule_independence :
    let nf := Term.lam (.app (.app (.var 0) (church 4)) (church 4))
    ∃ (fs1 fs2 fs3 : List Frame) (z1 z2 z3 : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs1 (refInit allLAPP parPairC22) z1 ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs2 (refInit allLAPP parPairC22) z2 ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs3 (refInit allLAPP parPairC22) z3 ∧
      NoActivePair nativeSignature z1.net ∧
      NoActivePair nativeSignature z2.net ∧
      NoActivePair nativeSignature z3.net ∧
      fs1.map Frame.action ≠ fs2.map Frame.action ∧
      fs1.map Frame.action ≠ fs3.map Frame.action ∧
      fs2.map Frame.action ≠ fs3.map Frame.action ∧
      graphOf z1.net = graphOf z2.net ∧
      graphOf z2.net = graphOf z3.net ∧
      (fs1.map Frame.action).Perm (fs2.map Frame.action) ∧
      (fs2.map Frame.action).Perm (fs3.map Frame.action) ∧
      fs1.length = 100 ∧ fs2.length = 100 ∧ fs3.length = 100 ∧
      fs1.countP (fun f => f.action.pairing == some false) = 4 ∧
      fs2.countP (fun f => f.action.pairing == some false) = 4 ∧
      fs3.countP (fun f => f.action.pairing == some false) = 4 ∧
      fs1.countP (fun f => f.action.pairing == some true) = 12 ∧
      fs2.countP (fun f => f.action.pairing == some true) = 12 ∧
      fs3.countP (fun f => f.action.pairing == some true) = 12 ∧
      ReadsRoot z1.net nf ∧ ReadsRoot z2.net nf ∧ ReadsRoot z3.net nf := by
  dsimp only
  have hA := parPairC22_three_audit
  unfold threeScheduleAudit at hA
  dsimp only at hA
  cases h1 : runBy selHead (fastCompare (SourceForkRequests.lookup allLAPP parPairC22)) 120 (refInit allLAPP parPairC22) with
  | none => rw [h1] at hA; cases hA
  | some s1 =>
    cases h2 : runBy selLast (fastCompare (SourceForkRequests.lookup allLAPP parPairC22)) 120 (refInit allLAPP parPairC22) with
    | none => rw [h1, h2] at hA; cases hA
    | some s2 =>
      cases h3 : runBy selFan (fastCompare (SourceForkRequests.lookup allLAPP parPairC22)) 120 (refInit allLAPP parPairC22) with
      | none => rw [h1, h2, h3] at hA; cases hA
      | some s3 =>
        rw [h1, h2, h3] at hA
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_false, true_or, and_true, bne_iff_ne, beq_iff_eq] at hA
        obtain ⟨⟨⟨⟨⟨⟨hLen1, hComm1⟩, hAnn1⟩, hNe12⟩, hNe13⟩, hNe23⟩, hRb1⟩ := hA
        obtain ⟨fs1, tr1, _, stop1, past1⟩ := runBy_fastCompare_sound selHead_mem selHead_none parPairC22_closed h1
        obtain ⟨fs2, tr2, _, stop2, past2⟩ := runBy_fastCompare_sound selLast_mem selLast_none parPairC22_closed h2
        obtain ⟨fs3, tr3, _, stop3, past3⟩ := runBy_fastCompare_sound selFan_mem selFan_none parPairC22_closed h3
        have rev1 : s1.past.reverse = fs1 := by simpa using congrArg List.reverse past1
        have rev2 : s2.past.reverse = fs2 := by simpa using congrArg List.reverse past2
        have rev3 : s3.past.reverse = fs3 := by simpa using congrArg List.reverse past3
        rw [rev1] at hNe12 hNe13
        rw [rev2] at hNe12 hNe23
        rw [rev3] at hNe13 hNe23
        have hL1 : fs1.length = 100 := by
          have := congrArg List.length rev1; simp [hLen1] at this; exact this.symm
        have hC1 : fs1.countP (fun f => f.action.pairing == some false) = 4 := by
          rw [← rev1, List.countP_reverse]; exact hComm1
        have hAn1 : fs1.countP (fun f => f.action.pairing == some true) = 12 := by
          rw [← rev1, List.countP_reverse]; exact hAnn1
        have rb1 : ReadsRoot s1.net (.lam (.app (.app (.var 0) (church 4)) (church 4))) :=
          (Readback.graphRoot_spec (graphOf s1.net) _).mpr hRb1
        obtain ⟨hGr12, _, hP12, hL12, hC12, hAn12, _, hRb12⟩ :=
          compareRequests_global_schedule_independence parPairC22_closed tr1 tr2 stop1 stop2
        obtain ⟨hGr23, _, hP23, hL23, hC23, hAn23, _, hRb23⟩ :=
          compareRequests_global_schedule_independence parPairC22_closed tr2 tr3 stop2 stop3
        exact ⟨fs1, fs2, fs3, s1, s2, s3, tr1, tr2, tr3, stop1, stop2, stop3,
          hNe12, hNe13, hNe23, hGr12, hGr23, hP12, hP23,
          hL1, hL12.symm.trans hL1, hL23.symm.trans (hL12.symm.trans hL1),
          hC1, hC12.symm.trans hC1, hC23.symm.trans (hC12.symm.trans hC1),
          hAn1, hAn12.symm.trans hAn1, hAn23.symm.trans (hAn12.symm.trans hAn1),
          rb1, (hRb12 _).mp rb1, (hRb23 _).mp ((hRb12 _).mp rb1)⟩

/-! ## Section 3: `O4` General `OpaqueArgSim` Context-Substitution & Growing-`COMM` Wrapper Lifting -/

open Compiler (Builder emit useLocations bindTree)
open Compiler.IdentityOperandEmission (Relocation Fragments InFragment mapNode mapWire mapUse Placements)
open Compiler.BinderUsePartition (layout)

/-! ### Section 3A: Source-Path Shift Homomorphism for `FrontCopyFanHistory` -/

/-- Prefix a source address with `.arg :: ·` (descent into the operand of `.app U t`). -/
def shiftAddr (p : Source.Addr) : Source.Addr := .arg :: p

theorem shiftAddr_injective : Function.Injective shiftAddr :=
  fun _ _ h => (List.cons.inj h).2

/-- Prefix every source address inside a `GroupedRequestOrigins.History` with `.arg`. -/
def shiftHistory : GroupedRequestOrigins.History → GroupedRequestOrigins.History
  | .source p => .source (shiftAddr p)
  | .copy o sites b => .copy (shiftHistory o) (sites.map shiftAddr) (shiftHistory b)

private theorem list_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hxy, htl⟩ := List.cons.inj h
      rw [hf hxy, ih htl]

theorem shiftHistory_injective : Function.Injective shiftHistory := by
  intro h₁ h₂ eq
  induction h₁ generalizing h₂ with
  | source p₁ =>
    cases h₂ with
    | source p₂ => exact congrArg _ (shiftAddr_injective (GroupedRequestOrigins.History.source.inj eq))
    | copy => cases eq
  | copy o₁ s₁ b₁ iho ihb =>
    cases h₂ with
    | source => cases eq
    | copy o₂ s₂ b₂ =>
      obtain ⟨ho, hs, hb⟩ := GroupedRequestOrigins.History.copy.inj eq
      rw [iho ho, list_map_inj shiftAddr_injective hs, ihb hb]

/-- Prefix every source address inside a `SourceForkRequests.Request` with `.arg`. -/
def shiftRequest (q : SourceForkRequests.Request) : SourceForkRequests.Request :=
  ⟨shiftAddr q.owner, shiftAddr q.cut, q.left.map shiftAddr, q.right.map shiftAddr⟩

/-- Prefix every source address inside a `ResidualRequests.Descriptor` with `.arg`. -/
def shiftDescriptor (d : ResidualRequests.Descriptor) : ResidualRequests.Descriptor :=
  ⟨shiftRequest d.base, shiftHistory d.owner, d.front⟩

private theorem shiftHistory_beq (a b : GroupedRequestOrigins.History) :
    (shiftHistory a == shiftHistory b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr; simp [shiftHistory_injective.eq_iff]

private theorem shiftAddrList_beq (a b : List Source.Addr) :
    (a.map shiftAddr == b.map shiftAddr) = (a == b) := by
  apply Bool.eq_iff_iff.mpr; simp [(list_map_inj shiftAddr_injective).eq_iff]

private theorem shiftDescriptor_objectBase (outer inner : ResidualRequests.Descriptor) :
    (shiftDescriptor outer).objectBase (shiftDescriptor inner) =
      shiftHistory (outer.objectBase inner) := by
  unfold ResidualRequests.Descriptor.objectBase GroupedRequestOrigins.History.intervalBase
  cases h : inner.owner with
  | source p => simp [shiftDescriptor, shiftHistory, h]
  | copy o sites b =>
    simp only [shiftDescriptor, shiftRequest, shiftHistory, h, ← List.map_append,
      shiftHistory_beq, shiftAddrList_beq]
    split <;> simp [shiftHistory]

theorem shiftDescriptor_copied (outer inner : ResidualRequests.Descriptor) (side : Bool) :
    FrontCopyFanHistory.copied (shiftDescriptor outer) (shiftDescriptor inner) side =
      shiftDescriptor (FrontCopyFanHistory.copied outer inner side) := by
  unfold FrontCopyFanHistory.copied
  rw [shiftDescriptor_objectBase]
  cases side <;> rfl

theorem shiftDescriptor_born (outer inner : ResidualRequests.Descriptor) (slot : Nat) :
    FrontCopyFanHistory.born (shiftDescriptor outer) (shiftDescriptor inner) slot =
      (FrontCopyFanHistory.born outer inner slot).map shiftDescriptor := by
  cases slot with
  | zero => simp [FrontCopyFanHistory.born, shiftDescriptor_copied]
  | succ s =>
    cases s with
    | zero => simp [FrontCopyFanHistory.born, shiftDescriptor_copied]
    | succ s =>
      cases s with
      | zero => rfl
      | succ s =>
        cases s with
        | zero => rfl
        | succ _ => rfl

theorem shiftDescriptor_key_beq (d₁ d₂ : ResidualRequests.Descriptor) :
    (((shiftDescriptor d₁).owner, (shiftDescriptor d₁).base.cut) ==
     ((shiftDescriptor d₂).owner, (shiftDescriptor d₂).base.cut)) =
    ((d₁.owner, d₁.base.cut) == (d₂.owner, d₂.base.cut)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Prod.mk.injEq, shiftDescriptor, shiftRequest,
    shiftHistory_injective.eq_iff, shiftAddr_injective.eq_iff]

/-! ### Section 3B: Compiler Header & Fork Relocation for `.app U t` -/

def rootBuilder : Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩

/-- Builder state immediately after emitting the function `U` of `.app U t` under `allLAPP`. -/
def appFnHeader (U : Term) : Builder :=
  let b1 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
  (emit allLAPP [.fn] (.port 1 2) b1 U).1

def entryU (delta : Nat) : Endpoint → Endpoint
  | .port 0 _ => .port 1 1
  | .port n s => .port (n + delta) s
  | .pin k => .pin k

private theorem bindTreeAux_bounds (fuel : Nat) (s : Builder) (src : Endpoint) (xs : List Endpoint)
    (hb : xs.length ≤ fuel) (hinv : ∀ z ∈ s.nodes, z.1 < s.next) :
    let out := Compiler.bindTreeAux fuel s src xs hb
    (∀ z ∈ out.nodes, z.1 < out.next) ∧ s.next ≤ out.next ∧
    (∀ z ∈ out.nodes, z ∈ s.nodes ∨ s.next ≤ z.1) := by
  induction fuel generalizing s src xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)
    refine ⟨?_, Nat.le_succ _, ?_⟩
    · intro z hz; rcases List.mem_cons.mp hz with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
    · intro z hz; rcases List.mem_cons.mp hz with rfl | old
      · exact .inr (Nat.le_refl _)
      · exact .inl old
  | succ fuel ih =>
    cases xs with
    | nil =>
      refine ⟨?_, Nat.le_succ _, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | old
        · exact Nat.lt_succ_self _
        · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
      · intro z hz; rcases List.mem_cons.mp hz with rfl | old
        · exact .inr (Nat.le_refl _)
        · exact .inl old
    | cons a xs =>
      cases xs with
      | nil => exact ⟨hinv, Nat.le_refl _, fun _ h => .inl h⟩
      | cons b rest =>
        simp only [List.length_cons] at hb
        let s' := (s.cell .dupNeg).link src (.port s.next 0)
        have hinv' : ∀ z ∈ s'.nodes, z.1 < s'.next := by
          intro z hz; rcases List.mem_cons.mp hz with rfl | old
          · exact Nat.lt_succ_self _
          · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
        have hl : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length ≤ fuel := by simp; omega
        have hr : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length ≤ fuel := by simp; omega
        have h1 := ih s' (.port s.next 1) ((a :: b :: rest).take ((a :: b :: rest).length / 2)) hl hinv'
        have h2 := ih _ (.port s.next 2) ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) hr h1.1
        refine ⟨h2.1, Nat.le_trans (Nat.le_succ _) (Nat.le_trans h1.2.1 h2.2.1), ?_⟩
        intro z hz
        rcases h2.2.2 z hz with hIn1 | hGe1
        · rcases h1.2.2 z hIn1 with hInS' | hGeS'
          · rcases List.mem_cons.mp hInS' with rfl | old
            · exact .inr (Nat.le_refl _)
            · exact .inl old
          · exact .inr (Nat.le_trans (Nat.le_succ _) hGeS')
        · exact .inr (Nat.le_trans (Nat.le_succ _) (Nat.le_trans h1.2.1 hGe1))

private theorem emit_bounds (A : Placement) (p : Source.Addr) (sink : Endpoint) (s : Builder) (t : Term)
    (hinv : ∀ z ∈ s.nodes, z.1 < s.next) :
    let out := (emit A p sink s t).1
    (∀ z ∈ out.nodes, z.1 < out.next) ∧ s.next ≤ out.next ∧
    (∀ z ∈ out.nodes, z ∈ s.nodes ∨ s.next ≤ z.1) := by
  induction t generalizing p sink s with
  | var _ => exact ⟨hinv, Nat.le_refl _, fun _ h => .inl h⟩
  | lam b ih =>
    let s' := (s.cell .lam).link sink (.port s.next 0)
    have hinv' : ∀ z ∈ s'.nodes, z.1 < s'.next := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
    have hB := ih (p ++ [.body]) (.port s.next 2) s' hinv'
    let sinks := Compiler.binderSinks (emit A (p ++ [.body]) (.port s.next 2) s' b).2
    have hT := bindTreeAux_bounds sinks.length (emit A (p ++ [.body]) (.port s.next 2) s' b).1
      (.port s.next 1) sinks (Nat.le_refl _) hB.1
    refine ⟨hT.1, Nat.le_trans (Nat.le_succ _) (Nat.le_trans hB.2.1 hT.2.1), ?_⟩
    intro z hz
    rcases hT.2.2 z hz with hInB | hGeB
    · rcases hB.2.2 z hInB with hInS' | hGeS'
      · rcases List.mem_cons.mp hInS' with rfl | old
        · exact .inr (Nat.le_refl _)
        · exact .inl old
      · exact .inr (Nat.le_trans (Nat.le_succ _) hGeS')
    · exact .inr (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hB.2.1 hGeB))
  | app f a ihf iha =>
    let active := A p
    let s' := (s.cell (if active then .app else .lapp)).link sink (.port s.next (if active then 2 else 0))
    have hinv' : ∀ z ∈ s'.nodes, z.1 < s'.next := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
    have hF := ihf (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' hinv'
    have hA := iha (p ++ [.arg]) (.port s.next 1) (emit A (p ++ [.fn]) _ s' f).1 hF.1
    refine ⟨hA.1, Nat.le_trans (Nat.le_succ _) (Nat.le_trans hF.2.1 hA.2.1), ?_⟩
    intro z hz
    rcases hA.2.2 z hz with hInF | hGeF
    · rcases hF.2.2 z hInF with hInS' | hGeS'
      · rcases List.mem_cons.mp hInS' with rfl | old
        · exact .inr (Nat.le_refl _)
        · exact .inl old
      · exact .inr (Nat.le_trans (Nat.le_succ _) hGeS')
    · exact .inr (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hF.2.1 hGeF))

private theorem appFnHeader_bounds (U : Term) :
    (∀ z ∈ (appFnHeader U).nodes, z.1 < (appFnHeader U).next) ∧ 2 ≤ (appFnHeader U).next := by
  let b1 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
  have h1 : ∀ z ∈ b1.nodes, z.1 < b1.next := by
    intro z hz; simp [b1, rootBuilder, Builder.cell, Builder.link] at hz
    rcases hz with rfl | rfl <;> decide
  have hb := emit_bounds allLAPP [.fn] (.port 1 2) b1 U h1
  exact ⟨hb.1, hb.2.1⟩

private theorem lookup_none_of_lt_next (A : Placement) (id : Nat) (p : Source.Addr) (sink : Endpoint)
    (s : Builder) (t : Term) (hinv : ∀ z ∈ s.nodes, z.1 < s.next)
    (hlt : id < s.next) (hnot : (id, Tag.dupNeg) ∉ s.nodes) :
    Compiler.CompiledForks.lookup A id p sink s t = none := by
  induction t generalizing p sink s with
  | var _ => rfl
  | lam b ih =>
    let s' := (s.cell .lam).link sink (.port s.next 0)
    have hinv' : ∀ z ∈ s'.nodes, z.1 < s'.next := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
    have hnot' : (id, Tag.dupNeg) ∉ s'.nodes := by
      intro hm; rcases List.mem_cons.mp hm with hEq | old
      · cases hEq
      · exact hnot old
    have hB := emit_bounds A (p ++ [.body]) (.port s.next 2) s' b hinv'
    have hnotAlloc : (id, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated
        (emit A (p ++ [.body]) (.port s.next 2) s' b).1 (emit A p sink s (.lam b)).1 := by
      intro hm
      let b0 := (emit A (p ++ [.body]) (.port s.next 2) s' b).1
      let sinks := Compiler.binderSinks (emit A (p ++ [.body]) (.port s.next 2) s' b).2
      have hSpec := Compiler.BinderUsePartition.layout_spec b0.next sinks
      have hAllocEq : Compiler.BinderUsePartition.allocated b0 (emit A p sink s (.lam b)).1 =
          (layout b0.next sinks).nodes := by
        simpa [List.map_id] using Compiler.BinderUsePartition.allocated_eq (fun e : Endpoint => e) b0 (.port s.next 1) sinks
      rw [hAllocEq] at hm
      have hMemId : id ∈ ((layout b0.next sinks).nodes.map Prod.fst).reverse :=
        List.mem_reverse.mpr (List.mem_map.mpr ⟨(id, .dupNeg), hm, rfl⟩)
      rw [hSpec.2.2, List.mem_range'] at hMemId
      obtain ⟨j, _, hEqJ⟩ := hMemId
      have hB2 := hB.2.1
      change s'.next ≤ b0.next at hB2
      simp only [s', Builder.cell, Builder.link] at hB2
      omega
    unfold Compiler.CompiledForks.lookup
    dsimp only
    rw [if_neg hnotAlloc]
    have hIH := ih (p ++ [.body]) (.port s.next 2) s' hinv' (by simp [s', Builder.cell, Builder.link]; omega) hnot'
    change Option.map _ (Compiler.CompiledForks.lookup A id (p ++ [.body]) (.port s.next 2) s' b) = none
    rw [hIH]; rfl
  | app f a ihf iha =>
    let active := A p
    let s' := (s.cell (if active then .app else .lapp)).link sink (.port s.next (if active then 2 else 0))
    have hinv' : ∀ z ∈ s'.nodes, z.1 < s'.next := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | old
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hinv z old) (Nat.lt_succ_self _)
    have hnot' : (id, Tag.dupNeg) ∉ s'.nodes := by
      intro hm; rcases List.mem_cons.mp hm with hEq | old
      · have hTag := (Prod.mk.inj hEq).2; cases hact : active <;> simp [hact] at hTag
      · exact hnot old
    have hF := emit_bounds A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f hinv'
    have hnotF : (id, Tag.dupNeg) ∉ (emit A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f).1.nodes := by
      intro hm
      rcases hF.2.2 _ hm with hIn | hGe
      · exact hnot' hIn
      · simp [s', Builder.cell, Builder.link] at hGe; omega
    unfold Compiler.CompiledForks.lookup
    dsimp only
    rw [if_neg hnotF]
    have hIdLtF : id < (emit A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f).1.next := by
      have hF2 := hF.2.1
      have hS' : s'.next = s.next + 1 := rfl
      omega
    have hIH := iha (p ++ [.arg]) (.port s.next 1) _ hF.1 hIdLtF hnotF
    change Option.map _ (Compiler.CompiledForks.lookup A id (p ++ [.arg]) (.port s.next 1)
      (emit A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f).1 a) = none
    rw [hIH]; rfl

private theorem sourceForkLookup_app_header_eq (U t : Term) {m : Nat} (hm : m < (appFnHeader U).next) :
    SourceForkRequests.lookup allLAPP (.app U t) m =
      SourceForkRequests.lookup allLAPP (.app U idTerm) m := by
  unfold SourceForkRequests.lookup Compiler.CompiledForks.rootLookup Compiler.CompiledForks.lookup
  dsimp only [allLAPP]
  by_cases hIn : (m, Tag.dupNeg) ∈ (appFnHeader U).nodes
  · have hIn' : (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes := hIn
    change (if (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes then _ else _ : Option Compiler.CompiledForks.Origin).bind _ =
      (if (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes then _ else _ : Option Compiler.CompiledForks.Origin).bind _
    rw [if_pos hIn', if_pos hIn']
  · have hIn' : (m, Tag.dupNeg) ∉ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes := hIn
    change (if (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes then _ else _ : Option Compiler.CompiledForks.Origin).bind _ =
      (if (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes then _ else _ : Option Compiler.CompiledForks.Origin).bind _
    rw [if_neg hIn', if_neg hIn']
    have h1 := lookup_none_of_lt_next allLAPP m [.arg] (.port 1 1) (appFnHeader U) t (appFnHeader_bounds U).1 hm hIn
    have h2 := lookup_none_of_lt_next allLAPP m [.arg] (.port 1 1) (appFnHeader U) idTerm (appFnHeader_bounds U).1 hm hIn
    change (Option.map _ (Compiler.CompiledForks.lookup allLAPP m [.arg] (.port 1 1) (appFnHeader U) t)).bind _ =
      (Option.map _ (Compiler.CompiledForks.lookup allLAPP m [.arg] (.port 1 1) (appFnHeader U) idTerm)).bind _
    rw [h1, h2]

private theorem useLocations_map_fst_eq (A B : Placement) (p q : Source.Addr) (src1 src2 : Endpoint)
    (x y : Builder) (depth : Nat) (t : Term) :
    (useLocations B q src2 y depth t).map Prod.fst =
      (useLocations A p src1 x depth t).map Prod.fst :=
  (Compiler.location_paths t B q src2 y depth).trans (Compiler.location_paths t A p src1 x depth).symm

private theorem range'_append_split {a k₁ k₂ : Nat} {xs ys : List Nat}
    (hlen : xs.length = k₁) (heq : xs ++ ys = List.range' a (k₁ + k₂)) :
    xs = List.range' a k₁ ∧ ys = List.range' (a + k₁) k₂ := by
  have hsplit : ∀ (m a k₂ : Nat), List.range' a (m + k₂) = List.range' a m ++ List.range' (a + m) k₂ := by
    intro m; induction m with
    | zero => intro a k₂; simp [List.range']
    | succ m ih =>
      intro a k₂; rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append, ih (a + 1) k₂]
      simp [Nat.add_assoc, Nat.add_comm 1 m]
  rw [hsplit k₁ a k₂] at heq
  exact List.append_inj heq (by simp [hlen])

private theorem balanced_tree_shift {α β γ : Type} (f : α → γ) (g : β → γ)
    {t1 : Compiler.BinderUsePartition.Tree α} {t2 : Compiler.BinderUsePartition.Tree β}
    {s1 delta : Nat} (hb1 : t1.Balanced) (hb2 : t2.Balanced)
    (huses : t1.uses.map f = t2.uses.map g)
    (hids1 : (t1.nodes.map Prod.fst).reverse = List.range' s1 t1.nodes.length)
    (hids2 : (t2.nodes.map Prod.fst).reverse = List.range' (s1 + delta) t2.nodes.length) :
    t1.nodes.length = t2.nodes.length ∧
    (∀ id, ((t1.find id).map (fun p => (p.1.uses.map f, p.2.uses.map f))) =
           ((t2.find (id + delta)).map (fun p => (p.1.uses.map g, p.2.uses.map g)))) := by
  induction t1 generalizing t2 s1 with
  | erase n1 =>
    cases t2 with
    | erase n2 => exact ⟨rfl, fun _ => rfl⟩
    | leaf _ => simp [Compiler.BinderUsePartition.Tree.uses] at huses
    | fork _ l2 _ =>
      have hpos := hb2.1; have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen; omega
  | leaf x1 =>
    cases t2 with
    | erase _ => simp [Compiler.BinderUsePartition.Tree.uses] at huses
    | leaf x2 => exact ⟨rfl, fun _ => rfl⟩
    | fork _ l2 r2 =>
      have hposL := hb2.1; have hposR := hb2.2.1; have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen; omega
  | fork n1 l1 r1 ihl ihr =>
    cases t2 with
    | erase _ =>
      have hpos := hb1.1; have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen; simp [hlen.1] at hpos
    | leaf _ =>
      have hposL := hb1.1; have hposR := hb1.2.1; have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen; omega
    | fork n2 l2 r2 =>
      have hlenTot : l1.uses.length + r1.uses.length = l2.uses.length + r2.uses.length := by
        simpa [Compiler.BinderUsePartition.Tree.uses] using congrArg List.length huses
      have hlenL : l1.uses.length = l2.uses.length := by rw [hb1.2.2.1, hb2.2.2.1, hlenTot]
      have hSplitUses : l1.uses.map f = l2.uses.map g ∧ r1.uses.map f = r2.uses.map g := by
        simp only [Compiler.BinderUsePartition.Tree.uses, List.map_append] at huses
        exact List.append_inj huses (by simp [hlenL])
      have hN1 : n1 = s1 ∧
          (l1.nodes.map Prod.fst).reverse = List.range' (s1 + 1) l1.nodes.length ∧
          (r1.nodes.map Prod.fst).reverse = List.range' (s1 + 1 + l1.nodes.length) r1.nodes.length := by
        simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
          List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.length_append, List.length_cons, List.length_nil] at hids1
        have hStep : List.range' s1 (r1.nodes.length + l1.nodes.length + 1) =
            s1 :: List.range' (s1 + 1) (l1.nodes.length + r1.nodes.length) := by
          rw [Nat.add_comm r1.nodes.length l1.nodes.length, List.range'_succ]
        rw [hStep] at hids1
        obtain ⟨hn1, hrest⟩ := List.cons.inj hids1
        have hsp := range'_append_split (by simp) hrest
        exact ⟨hn1, hsp.1, hsp.2⟩
      have hN2 : n2 = s1 + delta ∧
          (l2.nodes.map Prod.fst).reverse = List.range' (s1 + delta + 1) l2.nodes.length ∧
          (r2.nodes.map Prod.fst).reverse = List.range' (s1 + delta + 1 + l2.nodes.length) r2.nodes.length := by
        simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
          List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.length_append, List.length_cons, List.length_nil] at hids2
        have hStep : List.range' (s1 + delta) (r2.nodes.length + l2.nodes.length + 1) =
            (s1 + delta) :: List.range' (s1 + delta + 1) (l2.nodes.length + r2.nodes.length) := by
          rw [Nat.add_comm r2.nodes.length l2.nodes.length, List.range'_succ]
        rw [hStep] at hids2
        obtain ⟨hn2, hrest⟩ := List.cons.inj hids2
        have hsp := range'_append_split (by simp) hrest
        exact ⟨hn2, hsp.1, hsp.2⟩
      have hL := ihl hb1.2.2.2.1 hb2.2.2.2.1 hSplitUses.1 hN1.2.1
        (by simpa [show s1 + 1 + delta = s1 + delta + 1 by omega] using hN2.2.1)
      have hR := ihr hb1.2.2.2.2 hb2.2.2.2.2 hSplitUses.2 hN1.2.2
        (by simpa [hL.1, show s1 + 1 + l2.nodes.length + delta = s1 + delta + 1 + l2.nodes.length by omega] using hN2.2.2)
      refine ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, hL.1, hR.1], fun id => ?_⟩
      simp only [Compiler.BinderUsePartition.Tree.find, hN1.1, hN2.1]
      by_cases heq : s1 = id
      · subst heq; simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq]; exact hSplitUses
      · have hne2 : ¬ (s1 + delta = id + delta) := by omega
        simp only [if_neg heq, if_neg hne2]
        have hLf := hL.2 id; have hRf := hR.2 id
        cases hl1 : l1.find id with
        | some p1 =>
          rw [hl1] at hLf; cases hl2 : l2.find (id + delta) with
          | none => rw [hl2] at hLf; cases hLf
          | some p2 => rw [hl2] at hLf; simpa [Option.orElse] using hLf
        | none =>
          rw [hl1] at hLf; cases hl2 : l2.find (id + delta) with
          | some p2 => rw [hl2] at hLf; cases hLf
          | none => simpa [Option.orElse] using hRf

private theorem bind_fromOrigin_under (edge : Branch) (opt : Option Compiler.CompiledForks.Origin) :
    (opt.map (fun d => { d with owner := edge :: d.owner })).bind SourceForkRequests.fromOrigin =
      (opt.bind SourceForkRequests.fromOrigin).map (fun q =>
        ⟨edge :: q.owner, edge :: q.cut, q.left.map (edge :: ·), q.right.map (edge :: ·)⟩) := by
  cases opt with
  | none => rfl
  | some d =>
    unfold SourceForkRequests.fromOrigin SourceForkRequests.absolute
    cases d.right.uses <;> simp [List.map_map, Function.comp_def]

private theorem lookup_relocate_fromOrigin_general {a b x y : Builder} {delta : Nat} {ep : Endpoint → Endpoint}
    {sink src : Endpoint} {A B : Placement} {p q : Source.Addr}
    (ren : Relocation a b (· + delta) ep) (t : Term) (id : Nat)
    (paths : Placements A B p q) (rel : Fragments a b (· + delta) ep sink x y)
    (held : InFragment sink a.next x.next src)
    (hDelta : b.next = a.next + delta)
    (hNotA : (id, Tag.dupNeg) ∉ a.nodes) (hNotB : (id + delta, Tag.dupNeg) ∉ b.nodes) :
    (Compiler.CompiledForks.lookup B (id + delta) q (ep src) y t).bind SourceForkRequests.fromOrigin =
      (Compiler.CompiledForks.lookup A id p src x t).bind SourceForkRequests.fromOrigin := by
  have fromOrigin_of_fst : ∀ (o1 o2 : Compiler.CompiledForks.Origin),
      o1.owner = o2.owner →
      o1.left.uses.map Prod.fst = o2.left.uses.map Prod.fst →
      o1.right.uses.map Prod.fst = o2.right.uses.map Prod.fst →
      SourceForkRequests.fromOrigin o1 = SourceForkRequests.fromOrigin o2 := by
    intro o1 o2 hown hl hr
    have habs : ∀ (u1 u2 : List (Source.Addr × Endpoint)), u1.map Prod.fst = u2.map Prod.fst →
        SourceForkRequests.absolute o1 u1 = SourceForkRequests.absolute o2 u2 := by
      intro u1 u2 hu; unfold SourceForkRequests.absolute; rw [hown]
      have hmap : ∀ (u : List (Source.Addr × Endpoint)),
          u.map (fun x => o2.owner ++ .body :: x.1) = (u.map Prod.fst).map (fun x => o2.owner ++ .body :: x) := by
        intro u; simp [List.map_map, Function.comp_def]
      rw [hmap u1, hu, ← hmap u2]
    unfold SourceForkRequests.fromOrigin
    cases h1 : o1.right.uses with
    | nil =>
      rw [h1] at hr; cases h2 : o2.right.uses with | nil => rfl | cons _ _ => rw [h2] at hr; cases hr
    | cons a1 t1 =>
      rw [h1] at hr; cases h2 : o2.right.uses with
      | nil => rw [h2] at hr; cases hr
      | cons a2 t2 =>
        rw [h2] at hr; obtain ⟨ha, _⟩ := List.cons.inj hr
        simp only [List.head?_cons, Option.map_some, Option.some.injEq]
        rw [hown, ha, habs _ _ hl, habs (a1 :: t1) (a2 :: t2) hr]
  induction t generalizing p q src x y with
  | var _ => rfl
  | lam body ih =>
    have hport : ∀ s, ep (.port x.next s) = .port y.next s := by
      intro s; obtain ⟨k, _, _, hx, hy, _⟩ := rel; rw [hx, hy, ren.portAt]
    have hNextEq : y.next = x.next + delta := by obtain ⟨k, _, _, hx, hy, _⟩ := rel; omega
    let x' := (x.cell .lam).link src (.port x.next 0)
    let y' := (y.cell .lam).link (ep src) (.port y.next 0)
    have hrel' : Fragments a b (· + delta) ep sink x' y' := by
      obtain ⟨k, ns, ws, hx, hy, xn, yn, xw, yw, ids, ends⟩ := rel
      refine ⟨k + 1, (x.next, .lam) :: ns, (src, .port x.next 0) :: ws,
        congrArg (· + 1) hx, congrArg (· + 1) hy, by simp [x', Builder.cell, Builder.link, xn],
        by simp [y', Builder.cell, Builder.link, yn, mapNode, hx, hy, ren.nodeAt],
        by simp [x', Builder.cell, Builder.link, xw],
        by simp [y', Builder.cell, Builder.link, yw, mapWire, hx, hy, ren.portAt], ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | old
        · exact ⟨by simp [hx], Nat.lt_succ_self _⟩
        · exact ⟨(ids z old).1, Nat.lt_trans (ids z old).2 (Nat.lt_succ_self _)⟩
      · intro w hw; rcases List.mem_cons.mp hw with rfl | old
        · refine ⟨?_, .inr ⟨x.next, 0, rfl, by omega, by simp [x', Builder.cell, Builder.link]⟩⟩
          rcases held with rfl | ⟨i, s, rfl, lo, hi⟩
          · exact .inl rfl
          · exact .inr ⟨i, s, rfl, lo, Nat.lt_trans hi (Nat.lt_succ_self _)⟩
        · refine ⟨?_, ?_⟩
          · rcases (ends w old).1 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, Nat.lt_trans hi (Nat.lt_succ_self _)⟩
          · rcases (ends w old).2 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, Nat.lt_trans hi (Nat.lt_succ_self _)⟩
    have hfresh2 : InFragment sink a.next x'.next (.port x.next 2) := by
      obtain ⟨k, _, _, hx, _⟩ := rel
      exact .inr ⟨x.next, 2, rfl, by omega, by simp [x', Builder.cell, Builder.link]⟩
    have hren' : Relocation x' y' (· + delta) ep := by
      obtain ⟨k, _, _, hx, hy, _⟩ := hrel'
      exact ⟨fun j => by rw [hx, hy]; have := ren.nodeAt (k + j); omega,
             fun j s => by rw [hx, hy, Nat.add_assoc, Nat.add_assoc]; exact ren.portAt (k + j) s⟩
    have hEmitB := Compiler.IdentityOperandEmission.emit_relocate hren'
      (A := A) (B := B) (p := p ++ [.body]) (q := q ++ [.body])
      (fun ds => by simpa [List.append_assoc] using paths (.body :: ds)) body (.port x.next 2)
    have hBodyNext : (emit B (q ++ [.body]) (.port y.next 2) y' body).1.next =
        (emit A (p ++ [.body]) (.port x.next 2) x' body).1.next + delta := by
      obtain ⟨k2, _, _, hx2, hy2, _⟩ := hEmitB.1
      rw [hport 2] at hy2
      have hx' : y'.next = x'.next + delta := by simp [x', y', Builder.cell, Builder.link, hNextEq]; omega
      omega
    have hUsesEq : (useLocations B (q ++ [.body]) (.port y.next 2) y' 0 body).map Prod.fst =
        (useLocations A (p ++ [.body]) (.port x.next 2) x' 0 body).map Prod.fst :=
      useLocations_map_fst_eq A B _ _ _ _ _ _ 0 body
    let bX := (emit A (p ++ [.body]) (.port x.next 2) x' body).1
    let bY := (emit B (q ++ [.body]) (.port y.next 2) y' body).1
    let sX := useLocations A (p ++ [.body]) (.port x.next 2) x' 0 body
    let sY := useLocations B (q ++ [.body]) (.port y.next 2) y' 0 body
    let outX := (emit A p src x (.lam body)).1
    let outY := (emit B q (ep src) y (.lam body)).1
    have hAllocX : Compiler.BinderUsePartition.allocated bX outX = (layout bX.next sX).nodes := by
      have hproj : sX.map Prod.snd = Compiler.binderSinks (emit A (p ++ [.body]) (.port x.next 2) x' body).2 :=
        Compiler.binder_locations ..
      have hEq : bindTree bX (.port x.next 1) (sX.map Prod.snd) = outX := by rw [hproj]; rfl
      rw [← hEq]; exact Compiler.BinderUsePartition.allocated_eq Prod.snd bX (.port x.next 1) sX
    have hAllocY : Compiler.BinderUsePartition.allocated bY outY = (layout bY.next sY).nodes := by
      have hproj : sY.map Prod.snd = Compiler.binderSinks (emit B (q ++ [.body]) (.port y.next 2) y' body).2 :=
        Compiler.binder_locations ..
      have hEq : bindTree bY (.port y.next 1) (sY.map Prod.snd) = outY := by rw [hproj]; rfl
      rw [← hEq]; exact Compiler.BinderUsePartition.allocated_eq Prod.snd bY (.port y.next 1) sY
    have hSpecX := Compiler.BinderUsePartition.layout_spec bX.next sX
    have hSpecY := Compiler.BinderUsePartition.layout_spec bY.next sY
    have hShiftTree := balanced_tree_shift Prod.fst Prod.fst hSpecX.2.1 hSpecY.2.1
      (by rw [hSpecX.1, hSpecY.1]; exact hUsesEq.symm)
      hSpecX.2.2 (by rw [← hBodyNext]; exact hSpecY.2.2)
    have hFindMem : ∀ {α : Type} (tr : Compiler.BinderUsePartition.Tree α) (k : Nat),
        (∃ p, tr.find k = some p) → (k, Tag.dupNeg) ∈ tr.nodes := by
      intro α tr k; induction tr with
      | erase _ => rintro ⟨_, h⟩; cases h
      | leaf _ => rintro ⟨_, h⟩; cases h
      | fork n l r ihl ihr =>
        rintro ⟨p, h⟩; simp only [Compiler.BinderUsePartition.Tree.find] at h
        by_cases hn : n = k
        · subst hn; simp [Compiler.BinderUsePartition.Tree.nodes]
        · simp only [if_neg hn] at h
          cases hl : l.find k with
          | some pl => simp [Compiler.BinderUsePartition.Tree.nodes, ihl ⟨pl, hl⟩]
          | none => rw [hl] at h; simp [Compiler.BinderUsePartition.Tree.nodes, ihr ⟨p, by simpa [Option.orElse] using h⟩]
    have hBornIff : (id + delta, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bY outY ↔
        (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bX outX := by
      rw [hAllocX, hAllocY]
      constructor
      · intro hY
        have hfindY : ((layout bY.next sY).find (id + delta)).isSome = true := by
          obtain ⟨l, r, hf, _⟩ := Compiler.BinderUsePartition.fork_at Prod.snd bY (.port y.next 1) sY (id + delta)
            (by rw [Compiler.BinderUsePartition.allocated_eq]; exact hY)
          simp [hf]
        have hEq := hShiftTree.2 id
        cases hfX : (layout bX.next sX).find id with
        | none =>
          rw [hfX] at hEq
          cases hfY : (layout bY.next sY).find (id + delta) with
          | none => simp [hfY] at hfindY
          | some _ => rw [hfY] at hEq; cases hEq
        | some lr => exact hFindMem (layout bX.next sX) id ⟨lr, hfX⟩
      · intro hX
        have hfindX : ((layout bX.next sX).find id).isSome = true := by
          obtain ⟨l, r, hf, _⟩ := Compiler.BinderUsePartition.fork_at Prod.snd bX (.port x.next 1) sX id
            (by rw [Compiler.BinderUsePartition.allocated_eq]; exact hX)
          simp [hf]
        have hEq := hShiftTree.2 id
        cases hfY : (layout bY.next sY).find (id + delta) with
        | none =>
          rw [hfY] at hEq
          cases hfX : (layout bX.next sX).find id with
          | none => simp [hfX] at hfindX
          | some _ => rw [hfX] at hEq; cases hEq
        | some lr => exact hFindMem (layout bY.next sY) (id + delta) ⟨lr, hfY⟩
    unfold Compiler.CompiledForks.lookup
    dsimp only
    by_cases hBornX : (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bX outX
    · have hBornY : (id + delta, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bY outY := hBornIff.mpr hBornX
      rw [if_pos hBornY, if_pos hBornX]
      have hFindEq := hShiftTree.2 id
      cases hfX : (layout bX.next sX).find id with
      | none =>
        rw [hfX] at hFindEq
        cases hfY : (layout bY.next sY).find (id + delta) with
        | none => rfl
        | some _ => rw [hfY] at hFindEq; cases hFindEq
      | some lrX =>
        rw [hfX] at hFindEq
        cases hfY : (layout bY.next sY).find (id + delta) with
        | none => rw [hfY] at hFindEq; cases hFindEq
        | some lrY =>
          rw [hfY] at hFindEq
          obtain ⟨hL, hR⟩ := Prod.mk.inj (Option.some.inj hFindEq)
          exact fromOrigin_of_fst _ _ rfl hL.symm hR.symm
    · have hBornY : (id + delta, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated bY outY := fun h => hBornX (hBornIff.mp h)
      rw [if_neg hBornY, if_neg hBornX]
      have hRec := ih (p := p ++ [.body]) (q := q ++ [.body]) (src := .port x.next 2) (x := x') (y := y')
        (fun ds => by simpa [List.append_assoc] using paths (.body :: ds)) hrel' hfresh2
      rw [hport 2] at hRec
      exact (bind_fromOrigin_under .body _).trans ((congrArg (Option.map _) hRec).trans (bind_fromOrigin_under .body _).symm)
  | app f arg ihf iha =>
    have hTag : A p = B q := by simpa using paths []
    have hport : ∀ s, ep (.port x.next s) = .port y.next s := by
      intro s; obtain ⟨k, _, _, hx, hy, _⟩ := rel; rw [hx, hy, ren.portAt]
    let d := A p
    let tag' := if d then Tag.app else .lapp
    let kSink := if d then 2 else 0
    let kFn := if d then 0 else 2
    let x' := (x.cell tag').link src (.port x.next kSink)
    let y' := (y.cell tag').link (ep src) (.port y.next kSink)
    have hrel' : Fragments a b (· + delta) ep sink x' y' := by
      obtain ⟨k, ns, ws, hx, hy, xn, yn, xw, yw, ids, ends⟩ := rel
      refine ⟨k + 1, (x.next, tag') :: ns, (src, .port x.next kSink) :: ws,
        congrArg (· + 1) hx, congrArg (· + 1) hy, by simp [x', Builder.cell, Builder.link, xn],
        by simp [y', Builder.cell, Builder.link, yn, mapNode, hx, hy, ren.nodeAt],
        by simp [x', Builder.cell, Builder.link, xw],
        by simp [y', Builder.cell, Builder.link, yw, mapWire, hx, hy, ren.portAt], ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | old
        · exact ⟨by simp [hx], Nat.lt_succ_self _⟩
        · exact ⟨(ids z old).1, Nat.lt_trans (ids z old).2 (Nat.lt_succ_self _)⟩
      · intro w hw; rcases List.mem_cons.mp hw with rfl | old
        · refine ⟨?_, .inr ⟨x.next, kSink, rfl, by omega, by simp [x', Builder.cell, Builder.link]⟩⟩
          rcases held with rfl | ⟨i, s, rfl, lo, hi⟩
          · exact .inl rfl
          · exact .inr ⟨i, s, rfl, lo, Nat.lt_trans hi (Nat.lt_succ_self _)⟩
        · refine ⟨?_, ?_⟩
          · rcases (ends w old).1 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, Nat.lt_trans hi (Nat.lt_succ_self _)⟩
          · rcases (ends w old).2 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, Nat.lt_trans hi (Nat.lt_succ_self _)⟩
    have hfreshFn : InFragment sink a.next x'.next (.port x.next kFn) := by
      obtain ⟨k, _, _, hx, _⟩ := rel
      exact .inr ⟨x.next, kFn, rfl, by omega, by simp [x', Builder.cell, Builder.link]⟩
    have hren' : Relocation x' y' (· + delta) ep := by
      obtain ⟨k, _, _, hx, hy, _⟩ := hrel'
      exact ⟨fun j => by rw [hx, hy]; have := ren.nodeAt (k + j); omega,
             fun j s => by rw [hx, hy, Nat.add_assoc, Nat.add_assoc]; exact ren.portAt (k + j) s⟩
    have hEmitF := Compiler.IdentityOperandEmission.emit_relocate hren'
      (A := A) (B := B) (p := p ++ [.fn]) (q := q ++ [.fn])
      (fun ds => by simpa [List.append_assoc] using paths (.fn :: ds)) f (.port x.next kFn)
    let fX := (emit A (p ++ [.fn]) (.port x.next kFn) x' f).1
    let fY := (emit B (q ++ [.fn]) (.port y.next kFn) y' f).1
    have hRelF : Fragments a b (· + delta) ep sink fX fY := by
      obtain ⟨k1, ns1, ws1, hx1, hy1, xn1, yn1, xw1, yw1, ids1, ends1⟩ := hrel'
      obtain ⟨k2, ns2, ws2, hx2, hy2, xn2, yn2, xw2, yw2, ids2, ends2⟩ := hEmitF.1
      rw [hport kFn] at hy2 yn2 yw2
      change fX.next = x'.next + k2 at hx2
      change fY.next = y'.next + k2 at hy2
      refine ⟨k1 + k2, ns2 ++ ns1, ws2 ++ ws1, by omega, by omega,
        by simp [fX, xn2, xn1, List.append_assoc],
        by simp [fY, yn2, yn1, List.map_append, List.append_assoc],
        by simp [fX, xw2, xw1, List.append_assoc],
        by simp [fY, yw2, yw1, List.map_append, List.append_assoc], ?_, ?_⟩
      · intro z hz; rcases List.mem_append.mp hz with h2 | h1
        · exact ⟨by have := (ids2 z h2).1; omega, (ids2 z h2).2⟩
        · exact ⟨(ids1 z h1).1, by have := (ids1 z h1).2; omega⟩
      · intro w hw; rcases List.mem_append.mp hw with h2 | h1
        · have hxLt : x.next < x'.next := Nat.lt_succ_self _
          have haLeX : a.next ≤ x.next := by obtain ⟨k0, _, _, hx0, _⟩ := rel; omega
          constructor
          · rcases (ends2 w h2).1 with h | ⟨i, s, h, lo, hi⟩
            · rw [h]; exact .inr ⟨x.next, kFn, rfl, haLeX, by omega⟩
            · exact .inr ⟨i, s, h, by omega, hi⟩
          · rcases (ends2 w h2).2 with h | ⟨i, s, h, lo, hi⟩
            · rw [h]; exact .inr ⟨x.next, kFn, rfl, haLeX, by omega⟩
            · exact .inr ⟨i, s, h, by omega, hi⟩
        · constructor
          · rcases (ends1 w h1).1 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, by omega⟩
          · rcases (ends1 w h1).2 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, by omega⟩
    have hInFIff : (id + delta, Tag.dupNeg) ∈ fY.nodes ↔ (id, Tag.dupNeg) ∈ fX.nodes := by
      obtain ⟨_, ns, _, _, _, xn, yn, _, _, _, _⟩ := hRelF
      rw [xn, yn, List.mem_append, List.mem_append]
      constructor
      · rintro (hMap | hB)
        · obtain ⟨⟨m, tg⟩, hm, hEq⟩ := List.mem_map.mp hMap
          simp only [mapNode, Prod.mk.injEq] at hEq
          obtain ⟨hM, rfl⟩ := hEq
          have : m = id := by omega
          subst this; exact .inl hm
        · exact False.elim (hNotB hB)
      · rintro (hNs | hA)
        · exact .inl (List.mem_map.mpr ⟨(id, .dupNeg), hNs, rfl⟩)
        · exact False.elim (hNotA hA)
    have hfreshArg : InFragment sink a.next fX.next (.port x.next 1) := by
      obtain ⟨k0, _, _, hx0, _⟩ := rel
      obtain ⟨k1, _, _, hx1, _⟩ := hrel'
      obtain ⟨k2, _, _, hx2, _⟩ := hEmitF.1
      change fX.next = x'.next + k2 at hx2
      have hxLt : x.next < x'.next := Nat.lt_succ_self _
      exact .inr ⟨x.next, 1, rfl, by omega, by omega⟩
    unfold Compiler.CompiledForks.lookup
    dsimp only
    simp only [← hTag]
    by_cases hInX : (id, Tag.dupNeg) ∈ fX.nodes
    · have hInY : (id + delta, Tag.dupNeg) ∈ fY.nodes := hInFIff.mpr hInX
      rw [if_pos hInY, if_pos hInX]
      have hRec := ihf (p := p ++ [.fn]) (q := q ++ [.fn]) (src := .port x.next kFn) (x := x') (y := y')
        (fun ds => by simpa [List.append_assoc] using paths (.fn :: ds)) hrel' hfreshFn
      rw [hport kFn] at hRec
      exact (bind_fromOrigin_under .fn _).trans ((congrArg (Option.map _) hRec).trans (bind_fromOrigin_under .fn _).symm)
    · have hInY : (id + delta, Tag.dupNeg) ∉ fY.nodes := fun h => hInX (hInFIff.mp h)
      rw [if_neg hInY, if_neg hInX]
      have hRec := iha (p := p ++ [.arg]) (q := q ++ [.arg]) (src := .port x.next 1) (x := fX) (y := fY)
        (fun ds => by simpa [List.append_assoc] using paths (.arg :: ds)) hRelF hfreshArg
      rw [hport 1] at hRec
      exact (bind_fromOrigin_under .arg _).trans ((congrArg (Option.map _) hRec).trans (bind_fromOrigin_under .arg _).symm)

private theorem sourceForkLookup_app_arg_shift (U t : Term) {m : Nat} (hm : 0 < m) :
    SourceForkRequests.lookup allLAPP (.app U t) (m + ((appFnHeader U).next - 1)) =
      (SourceForkRequests.lookup allLAPP t m).map shiftRequest := by
  let B := (appFnHeader U).next
  let delta := B - 1
  have hB2 := (appFnHeader_bounds U).2
  have hNotB : (m + delta, Tag.dupNeg) ∉ (appFnHeader U).nodes := by
    intro hmem; have := (appFnHeader_bounds U).1 _ hmem; omega
  have hNotA : (m, Tag.dupNeg) ∉ rootBuilder.nodes := by
    intro hmem; simp [rootBuilder] at hmem
  have ren : Relocation rootBuilder (appFnHeader U) (· + delta) (entryU delta) := by
    constructor
    · intro k; change 1 + k + delta = B + k; omega
    · intro k s; change entryU delta (.port (1 + k) s) = .port (B + k) s; simp [entryU]; omega
  have hRel : Fragments rootBuilder (appFnHeader U) (· + delta) (entryU delta) (.port 0 0)
      rootBuilder (appFnHeader U) :=
    ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
  have hL := lookup_relocate_fromOrigin_general ren t m (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) hRel (.inl rfl) (by change B = 1 + delta; omega) hNotA hNotB
  unfold SourceForkRequests.lookup Compiler.CompiledForks.rootLookup
  change ((if (m + delta, Tag.dupNeg) ∈ (appFnHeader U).nodes then _ else
      (Compiler.CompiledForks.lookup allLAPP (m + delta) [.arg] (.port 1 1) (appFnHeader U) t).map _).bind _) = _
  rw [if_neg hNotB]
  exact (bind_fromOrigin_under .arg _).trans (by simpa [entryU, shiftRequest, shiftAddr] using congrArg (Option.map shiftRequest) hL)

/-! ### Section 3C: General Shifted Trace Simulation (`CompareSimShift`) -/

structure CompareSimShift (inner outer : Term) (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP inner
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP outer
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes → SoleFanAncestry.Fan tg →
    FrontCopyFanHistory.requestAt s (f.name m) = (FrontCopyFanHistory.requestAt r m).map shiftDescriptor

private theorem CompareSimShift.step {inner outer : Term} {r s u : RefState} {f : Names} {fr : Frame}
    (sim : CompareSimShift inner outer r s f)
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u) :
    ∃ frS v f',
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      CompareSimShift inner outer u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.nodes i a).mp live.2.1, (sim.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.wires _ _ live.2.2.2.2.2⟩
    have hCmp : FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · left; obtain ⟨rfl, rfl⟩ := hfan
        have hp := sim.reqs i .dupPos live.2.1 (.inl rfl)
        have hn := sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
        simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hp, hn]
        cases FrontCopyFanHistory.requestAt r i with
        | none => rfl
        | some dp =>
          cases FrontCopyFanHistory.requestAt r j with
          | none => rfl
          | some dn => exact shiftDescriptor_key_beq dp dn
      · exact .inr hfan
    have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs := by
      rcases hCmp with hEq | hNonFan
      · rw [hEq]; exact rule
      · have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
          intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        rw [hIndep _ (FrontCopyFanHistory.compareRequests r i j)]; exact rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests r i j) := by
      rcases hCmp with hEq | hNonFan
      · rw [hEq]
      · unfold actionOf
        have hbf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        simp [hbf]
    let stepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
      RefFire.fire live rule
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState :=
      ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
       frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    have hNodes' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ v.net.nodes := by
      intro m tg
      change (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      constructor
      · rintro (⟨hm, hmi, hmj⟩ | ⟨k, hk, rfl⟩)
        · rw [hOld m tg hm]
          exact .inl ⟨(sim.nodes m tg).mp hm, fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩
        · rw [hNew k tg hk]; exact .inr ⟨k, hk, rfl⟩
      · rintro (⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩)
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes :=
            (sim.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hmf : f'.name (f.undo (f'.name m)) = f'.name m := by rw [hOld _ tg hmR, f.right]
          have hEqM : m = f.undo (f'.name m) := (f'.injective hmf).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR', h]), fun h => hmj (by rw [hOld m tg hmR', h])⟩
        · exact .inr ⟨k, hk, f'.injective (hEq.trans (hNew k tg hk).symm)⟩
    have hWires' := contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP outer := base_preserved_step stepS sim.baseS
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_⟩
    intro m tg hmU hfan
    rw [FanExchangeGraph.contract_member] at hmU
    rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
    · rw [hOld m tg hmR]
      change FrontCopyFanHistory.requestAt v (f.name m) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR)
            (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
          request_preserved_step stepR hmR hmi hmj]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hfan
    · rw [hNew k tg hk]
      change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_born_step stepS k, request_born_step stepR k]
      have hFrS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action =
          (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
      rw [hFrS]
      cases hpair : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.pairing with
      | some bit =>
        cases bit with
        | true => rfl
        | false =>
          have hAB : a = .dupPos ∧ b = .dupNeg := by
            simp only [frameOf, actionOf] at hpair
            split at hpair
            · rename_i h; simpa [Bool.and_eq_true, beq_iff_eq] using h
            · cases hpair
          obtain ⟨rfl, rfl⟩ := hAB
          have hP := sim.reqs i .dupPos live.2.1 (.inl rfl)
          have hN := sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
          simp only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] at hP hN
          have hPIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) Tag.dupPos Tag.dupNeg).positiveId = f.name i := rfl
          have hNIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) Tag.dupPos Tag.dupNeg).negativeId = f.name j := rfl
          have hPIdR : (frameOf FrontCopyFanHistory.compareRequests r i j Tag.dupPos Tag.dupNeg).positiveId = i := rfl
          have hNIdR : (frameOf FrontCopyFanHistory.compareRequests r i j Tag.dupPos Tag.dupNeg).negativeId = j := rfl
          rw [hPIdS, hNIdS, hPIdR, hNIdR, hP, hN]
          cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past i with
          | none => rfl
          | some dp =>
            cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past j with
            | none => rfl
            | some dn => exact shiftDescriptor_born dp dn k
      | none =>
        simp only [frameOf, actionOf]
        by_cases ha : a = .dupPos
        · subst ha
          have hP := sim.reqs i .dupPos live.2.1 (.inl rfl)
          simp only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] at hP
          simp only [↓reduceIte, hP, Option.map_map]; rfl
        · by_cases hb : b = .dupNeg
          · subst hb
            have hN := sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
            simp only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] at hN
            simp only [ha, ↓reduceIte, hN, Option.map_map]; rfl
          · simp [ha, hb]

private theorem CompareSimShift.trace {inner outer : Term} {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : CompareSimShift inner outer r s f)
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    ∃ gs v f',
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      CompareSimShift inner outer u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step edge
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

/-! ### Section 3D: General `OpaqueArgSim` Context-Substitution Machinery -/

def isArgId (t : Term) (B n : Nat) : Prop :=
  ∃ m tg, 0 < m ∧ (m, tg) ∈ (compileRoot allLAPP t).nodes ∧ n = m + (B - 1)

def mapStubEnd (fn : Nat → Nat) (B : Nat) (e_t : Endpoint) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n k => if n = B then e_t else .port (fn n) k

def shiftArgEnd (delta : Nat) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n k => .port (n + delta) k

private theorem ends_reverse_perm (ws : List Wire) :
    (FanNativeWires.ends ws.reverse).Perm (FanNativeWires.ends ws) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [List.reverse_cons, FanNativeWires.ends, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact (ih.append_right _).trans List.perm_append_comm

private theorem root_arg_endpoint {t : Term} (ct : t.Closed) :
    ∃ root_i root_s tg_r,
      0 < root_i ∧ (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes ∧
      (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s) := by
  let g := compileRoot allLAPP t
  have wf := compileRoot_wellFormed allLAPP t ct
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have ext := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder t
  have h0 : (0, Tag.nfrcNeg) ∈ g.nodes := List.mem_reverse.mpr (ext.nodes (by simp [rootBuilder]))
  have hPin0 : g.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (ext.wires (by simp [rootBuilder])))
  have hDecl : Endpoint.port 0 0 ∈ (g.portList nativeSignature [.neg]).map Prod.fst := by
    rw [ContractInventory.keys]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(0, .nfrcNeg), h0, List.mem_map.mpr ⟨0, by decide, rfl⟩⟩)
  have hEnd := (ContractInventory.declared_ends wf).mem_iff.mpr hDecl
  obtain ⟨⟨u, v⟩, hw, hAt⟩ := List.mem_flatMap.mp hEnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hAt
  have hPair : ∃ e, g.HasWire (.port 0 0) e := by
    rcases hAt with rfl | rfl
    · exact ⟨v, .inl hw⟩
    · exact ⟨u, .inr hw⟩
  obtain ⟨e, he⟩ := hPair
  cases e with
  | pin k =>
    cases k with
    | zero =>
      have := unique_mate (ends_unique wf) hPin0 he.symm
      cases this
    | succ k' =>
      have hkDecl := (ContractInventory.declared_ends wf).mem_iff.mp (FanNativeWires.end_of_wire he.symm)
      rw [ContractInventory.keys] at hkDecl
      rcases List.mem_append.mp hkDecl with hp | hc
      · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hp
        simp at hj; subst hj; cases hEq
      · obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hc
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp hs; cases hEq
  | port n s =>
    obtain ⟨tg, htg, hSlot⟩ := reg.declared (FanNativeWires.end_of_wire he.symm)
    have hnPos : 0 < n := by
      cases n with
      | succ _ => exact Nat.zero_lt_succ _
      | zero =>
        have hEqTag := reg.tag_eq htg h0
        subst hEqTag
        cases s with
        | zero => exact False.elim (no_loop (ends_unique wf) he)
        | succ s' =>
          cases s' with
          | zero =>
            have := unique_mate (ends_unique wf) hPin0.symm he.symm
            cases this
          | succ s'' => simp [Tag.aux] at hSlot
    exact ⟨n, s, tg, hnPos, htg, he⟩

/-- Invariant relating a `B`-avoiding reduction of `(.app U idTerm)` to the corresponding
    reduction of `(.app U t)` for ANY closed operand `t` (leaving `t` completely untouched). -/
structure OpaqueArgSim (U t : Term) (root_i root_s : Nat) (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  stubLive : ((appFnHeader U).next, Tag.lam) ∈ r.net.nodes
  stubLoop : r.net.HasWire (.port (appFnHeader U).next 1) (.port (appFnHeader U).next 2)
  nodesNonArg : ∀ m tg, ((m, tg) ∈ r.net.nodes ∧ m ≠ (appFnHeader U).next) ↔
    ((f.name m, tg) ∈ s.net.nodes ∧ ¬ isArgId t (appFnHeader U).next (f.name m))
  nodesArg : ∀ m tg, 0 < m → (m, tg) ∈ (compileRoot allLAPP t).nodes →
    (m + ((appFnHeader U).next - 1), tg) ∈ s.net.nodes
  wiresExt : ∀ x y, r.net.HasWire x y →
    x ≠ .port (appFnHeader U).next 1 → x ≠ .port (appFnHeader U).next 2 →
    y ≠ .port (appFnHeader U).next 1 → y ≠ .port (appFnHeader U).next 2 →
    s.net.HasWire
      (mapStubEnd f.name (appFnHeader U).next (.port (root_i + ((appFnHeader U).next - 1)) root_s) x)
      (mapStubEnd f.name (appFnHeader U).next (.port (root_i + ((appFnHeader U).next - 1)) root_s) y)
  wiresArg : ∀ x y, (compileRoot allLAPP t).HasWire x y →
    (∀ k, x ≠ .port 0 k) → (∀ k, y ≠ .port 0 k) →
    s.net.HasWire (shiftArgEnd ((appFnHeader U).next - 1) x) (shiftArgEnd ((appFnHeader U).next - 1) y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP (.app U idTerm)
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP (.app U t)
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ (appFnHeader U).next →
    FrontCopyFanHistory.requestAt s (f.name m) = FrontCopyFanHistory.requestAt r m
  reqsArg : ∀ m tg, 0 < m → (m, tg) ∈ (compileRoot allLAPP t).nodes →
    FrontCopyFanHistory.requestAt s (m + ((appFnHeader U).next - 1)) =
      (FrontCopyFanHistory.requestAt (refInit allLAPP t) m).map shiftDescriptor

private theorem contract_hasWire_opaque {g h rhs : Net Tag} {i j B root_i root_s delta : Nat}
    {a b : Tag} {f f' : Names} {e_t : Endpoint}
    (he_t : e_t = .port (root_i + delta) root_s)
    (wfg : g.WellFormed nativeSignature [.neg]) (wfh : h.WellFormed nativeSignature [.neg])
    (liveG : ActiveAt nativeSignature g i j a b)
    (liveH : ActiveAt nativeSignature h (f.name i) (f.name j) a b)
    (typed : ValidRHS nativeSignature a b rhs)
    (hBi : B ≠ i) (hBj : B ≠ j)
    (hEtFi : root_i + delta ≠ f.name i) (hEtFj : root_i + delta ≠ f.name j)
    (hEtNotImg : ∀ m tg, (m, tg) ∈ g.nodes → m ≠ B → f.name m ≠ root_i + delta)
    (hEtLtH : root_i + delta < h.nextId)
    (hStubLoop : g.HasWire (.port B 1) (.port B 2))
    (hWiresExt : ∀ x y, g.HasWire x y →
      x ≠ .port B 1 → x ≠ .port B 2 → y ≠ .port B 1 → y ≠ .port B 2 →
      h.HasWire (mapStubEnd f.name B e_t x) (mapStubEnd f.name B e_t y))
    (hOld : ∀ m tg, (m, tg) ∈ g.nodes → m ≠ B → f'.name m = f.name m)
    (hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (g.nextId + k) = h.nextId + k)
    (hBMem : (B, Tag.lam) ∈ g.nodes) :
    ∀ x y, (contract nativeSignature g i j a b rhs).HasWire x y →
      x ≠ .port B 1 → x ≠ .port B 2 → y ≠ .port B 1 → y ≠ .port B 2 →
      (contract nativeSignature h (f.name i) (f.name j) a b rhs).HasWire
        (mapStubEnd f'.name B e_t x) (mapStubEnd f'.name B e_t y) := by
  let g' := contract nativeSignature g i j a b rhs
  let h' := contract nativeSignature h (f.name i) (f.name j) a b rhs
  let hMapJoint : Joint → Joint := fun
    | .socket k => .socket k
    | .outer e => .outer (mapStubEnd f'.name B e_t e)
  have hMapNe : ∀ {x y : Endpoint}, g'.HasWire x y →
      x ≠ .port B 1 → x ≠ .port B 2 → y ≠ .port B 1 → y ≠ .port B 2 →
      mapStubEnd f'.name B e_t x ≠ mapStubEnd f'.name B e_t y := by
    intro x y hxy hx1 hx2 hy1 hy2 hEq
    have hne : x ≠ y := fun eq => no_loop (ends_unique (contract_wellFormed wfg liveG typed)) (eq ▸ hxy)
    cases x with
    | pin k1 =>
      cases y with
      | pin k2 => simp [mapStubEnd] at hEq; exact hne (congrArg _ hEq)
      | port m2 s2 =>
        by_cases h2B : m2 = B <;> simp [mapStubEnd, h2B, he_t] at hEq
    | port m1 s1 =>
      have hxDecl := (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wfg liveG typed)).declared
        (FanNativeWires.end_of_wire hxy)
      cases y with
      | pin k2 =>
        by_cases h1B : m1 = B <;> simp [mapStubEnd, h1B, he_t] at hEq
      | port m2 s2 =>
        have hyDecl := (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wfg liveG typed)).declared
          (FanNativeWires.end_of_wire hxy.symm)
        by_cases h1B : m1 = B
        · subst h1B
          by_cases h2B : m2 = m1
          · subst h2B
            obtain ⟨tg1, hm1, hs1⟩ := hxDecl
            obtain ⟨tg2, hm2, hs2⟩ := hyDecl
            have hLam1 : tg1 = .lam := (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wfg liveG typed)).tag_eq
              hm1 (contract_retains_node hBMem hBi hBj)
            have hLam2 : tg2 = .lam := (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wfg liveG typed)).tag_eq
              hm2 (contract_retains_node hBMem hBi hBj)
            subst hLam1; subst hLam2
            have hs1' : s1 = 0 := by
              simp [Tag.aux] at hs1
              match s1 with | 0 => rfl | 1 => exact (hx1 rfl).elim | 2 => exact (hx2 rfl).elim | _ + 3 => omega
            have hs2' : s2 = 0 := by
              simp [Tag.aux] at hs2
              match s2 with | 0 => rfl | 1 => exact (hy1 rfl).elim | 2 => exact (hy2 rfl).elim | _ + 3 => omega
            exact hne (by rw [hs1', hs2'])
          · simp only [mapStubEnd, ↓reduceIte, h2B, he_t, Endpoint.port.injEq] at hEq
            obtain ⟨tg2, hm2, _⟩ := hyDecl
            rw [FanExchangeGraph.contract_member] at hm2
            rcases hm2 with ⟨hm2G, _, _⟩ | ⟨k, hk, rfl⟩
            · rw [hOld m2 tg2 hm2G h2B] at hEq; exact hEtNotImg m2 tg2 hm2G h2B hEq.1.symm
            · rw [hNew k tg2 hk] at hEq; omega
        · by_cases h2B : m2 = B
          · subst h2B
            simp only [mapStubEnd, h1B, ↓reduceIte, he_t, Endpoint.port.injEq] at hEq
            obtain ⟨tg1, hm1, _⟩ := hxDecl
            rw [FanExchangeGraph.contract_member] at hm1
            rcases hm1 with ⟨hm1G, _, _⟩ | ⟨k, hk, rfl⟩
            · rw [hOld m1 tg1 hm1G h1B] at hEq; exact hEtNotImg m1 tg1 hm1G h1B hEq.1
            · rw [hNew k tg1 hk] at hEq; omega
          · simp only [mapStubEnd, h1B, h2B, ↓reduceIte, Endpoint.port.injEq] at hEq
            exact hne (by rw [f'.injective hEq.1, hEq.2])
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      e ≠ .port B 1 → e ≠ .port B 2 →
      oldEnd i j (nativeSignature.aux a).length e = some x →
      oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (mapStubEnd f.name B e_t e) = some (hMapJoint x) := by
    intro e x he h1 h2 hx
    cases e with
    | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
    | port m s =>
      by_cases hmB : m = B
      · subst hmB
        have hs0 : s = 0 := by
          obtain ⟨tg, hm, hslot⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
          have hLam : tg = .lam := (FanNativeWires.Regular.of_wellFormed wfg).tag_eq hm hBMem
          subst hLam; simp [Tag.aux] at hslot
          match s with | 0 => rfl | 1 => exact (h1 rfl).elim | 2 => exact (h2 rfl).elim | _ + 3 => omega
        subst hs0
        simp [oldEnd, hBi, hBj] at hx
        subst hx
        simp only [mapStubEnd, ↓reduceIte, he_t, hMapJoint]
        cases root_s <;> simp [oldEnd, hEtFi, hEtFj]
      · cases s with
        | zero =>
          by_cases hmi : m = i
          · subst hmi; simp [oldEnd] at hx
          · by_cases hmj : m = j
            · subst hmj; simp [oldEnd, hmi] at hx
            · have hf1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
              have hf2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
              simp [oldEnd, hmi, hmj] at hx; cases hx
              obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
              simp [mapStubEnd, hmB, oldEnd, hf1, hf2, hMapJoint, hOld m tg hm hmB]
        | succ s' =>
          by_cases hmi : m = i
          · subst hmi; simp [oldEnd] at hx; cases hx; simp [mapStubEnd, hmB, oldEnd, hMapJoint]
          · by_cases hmj : m = j
            · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
              subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [mapStubEnd, hmB, oldEnd, hji, hMapJoint]
            · have hf1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
              have hf2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
              simp [oldEnd, hmi, hmj] at hx; cases hx
              obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
              simp [mapStubEnd, hmB, oldEnd, hf1, hf2, hMapJoint, hOld m tg hm hmB]
  have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
      newEnd h.nextId e = hMapJoint (newEnd g.nextId e) := by
    intro e he; cases e with
    | pin k => rfl
    | port k s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed typed).declared he
      have hFreshNeB : g.nextId + k ≠ B := (g.fresh_disjoint hBMem k).symm
      simp [newEnd, hMapJoint, mapStubEnd, hFreshNeB, hNew k tg hm]
  let SafeJoint : Joint → Prop := fun
    | .socket _ => True
    | .outer e => e ≠ .port B 1 ∧ e ≠ .port B 2
  let wsG := staged nativeSignature g i j a rhs
  let wsH := staged nativeSignature h (f.name i) (f.name j) a rhs
  have hEdgeSafe : ∀ {u v : Joint}, (u, v) ∈ wsG →
      (SafeJoint u ↔ SafeJoint v) ∧ (SafeJoint u → Walk wsH (hMapJoint u) (hMapJoint v)) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
      change both (oldEnd i j (nativeSignature.aux a).length) (e1, e2) = some (u, v) at hboth
      cases ho1 : oldEnd i j (nativeSignature.aux a).length e1 with
      | none => simp [both, ho1] at hboth
      | some u' =>
        cases ho2 : oldEnd i j (nativeSignature.aux a).length e2 with
        | none => simp [both, ho1, ho2] at hboth
        | some v' =>
          simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
          have hPairBad : (e1 = .port B 1 ∨ e1 = .port B 2) ↔ (e2 = .port B 1 ∨ e2 = .port B 2) := by
            constructor
            · rintro (rfl | rfl)
              · exact .inr (unique_mate (ends_unique wfg) (.inl hmem) hStubLoop)
              · exact .inl (unique_mate (ends_unique wfg) (.inl hmem) hStubLoop.symm)
            · rintro (rfl | rfl)
              · exact .inr (unique_mate (ends_unique wfg) (.inr hmem) hStubLoop)
              · exact .inl (unique_mate (ends_unique wfg) (.inr hmem) hStubLoop.symm)
          have hSafeE : ∀ {e : Endpoint} {z : Joint}, oldEnd i j (nativeSignature.aux a).length e = some z →
              (SafeJoint z ↔ ¬ (e = .port B 1 ∨ e = .port B 2)) := by
            intro e z hz
            cases z with
            | socket k =>
              simp only [SafeJoint, true_iff]
              rintro (rfl | rfl) <;> simp [oldEnd, hBi, hBj] at hz
            | outer e' =>
              have hEq : e = e' := by
                cases e with
                | pin _ => simp [oldEnd] at hz; exact hz
                | port m s =>
                  cases s with
                  | zero =>
                    by_cases hmi : m = i
                    · simp [oldEnd, hmi] at hz
                    · by_cases hmj : m = j
                      · simp [oldEnd, hmj] at hz
                      · simp [oldEnd, hmi, hmj] at hz; exact hz
                  | succ s' =>
                    by_cases hmi : m = i
                    · simp [oldEnd, hmi] at hz
                    · by_cases hmj : m = j
                      · subst hmj; simp [oldEnd, hmi] at hz
                      · simp [oldEnd, hmi, hmj] at hz; exact hz
              subst hEq; simp [SafeJoint, not_or]
          have hIff : SafeJoint u' ↔ SafeJoint v' := by rw [hSafeE ho1, hSafeE ho2, hPairBad]
          refine ⟨hIff, fun hSu => ?_⟩
          have hN1 := not_or.mp ((hSafeE ho1).mp hSu)
          have hN2 := not_or.mp ((hSafeE ho2).mp (hIff.mp hSu))
          have hwH := hWiresExt e1 e2 (.inl hmem) hN1.1 hN1.2 hN2.1 hN2.2
          have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) hN1.1 hN1.2 ho1
          have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) hN2.1 hN2.2 ho2
          refine hwH.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
            change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
            (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
              change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
    · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hSafeNew : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires → SafeJoint (newEnd g.nextId e) := by
        intro e he; cases e with
        | pin _ => trivial
        | port k _ =>
          have hNe := (g.fresh_disjoint hBMem k).symm
          exact ⟨fun h => hNe (Endpoint.port.inj h).1, fun h => hNe (Endpoint.port.inj h).1⟩
      have hs1 := hSafeNew (FanNativeWires.end_of_wire (.inl hmem))
      have hs2 := hSafeNew (FanNativeWires.end_of_wire (.inr hmem))
      refine ⟨⟨fun _ => hs2, fun _ => hs1⟩, fun _ => ?_⟩
      rw [← hNewEnd (FanNativeWires.end_of_wire (.inl hmem)), ← hNewEnd (FanNativeWires.end_of_wire (.inr hmem))]
      exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
  have hWalk : ∀ {u v : Joint}, Walk wsG u v → (SafeJoint u ↔ SafeJoint v) ∧ (SafeJoint u → Walk wsH (hMapJoint u) (hMapJoint v)) := by
    intro u v w
    induction w with
    | refl _ => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | edge m => exact hEdgeSafe m
    | symm _ ih => exact ⟨ih.1.symm, fun hv => (ih.2 (ih.1.mpr hv)).symm⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun hu => (ih1.2 hu).trans (ih2.2 (ih1.1.mp hu))⟩
  intro x y hxy hx1 hx2 hy1 hy2
  obtain ⟨_, walk⟩ := (hasWire_iff wfg liveG typed x y).mp hxy
  apply (hasWire_iff wfh liveH typed _ _).mpr
  exact ⟨hMapNe hxy hx1 hx2 hy1 hy2, (hWalk walk).2 ⟨hx1, hx2⟩⟩

private theorem OpaqueArgSim.init {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {root_i root_s : Nat} {tg_r : Tag} (hRootPos : 0 < root_i)
    (_hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (hRootWire : (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s)) :
    OpaqueArgSim U t root_i root_s
      (refInit allLAPP (.app U idTerm)) (refInit allLAPP (.app U t)) idNames := by
  let B := (appFnHeader U).next
  let delta := B - 1
  have hB2 := (appFnHeader_bounds U).2
  have hBLt := (appFnHeader_bounds U).1
  have wfR := compileRoot_wellFormed allLAPP (.app U idTerm) ⟨hU, idTerm_closed⟩
  have wfS := compileRoot_wellFormed allLAPP (.app U t) ⟨hU, ct⟩
  have ren : Relocation rootBuilder (appFnHeader U) (· + delta) (entryU delta) := by
    constructor
    · intro k; change 1 + k + delta = B + k; omega
    · intro k s; change entryU delta (.port (1 + k) s) = .port (B + k) s; simp [entryU]; omega
  have hFragT := (Compiler.IdentityOperandEmission.emit_relocate ren (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) t (.port 0 0)).1
  obtain ⟨kt, nsT, wsT, hxT, hyT, xnT, ynT, xwT, ywT, idsT, endsT⟩ := hFragT
  have hRNodes : (compileRoot allLAPP (.app U idTerm)).nodes =
      ((B, Tag.lam) :: (appFnHeader U).nodes).reverse := rfl
  have hRWires : (compileRoot allLAPP (.app U idTerm)).wires =
      ((.port B 1, .port B 2) :: (.port 1 1, .port B 0) :: (appFnHeader U).wires).reverse := rfl
  have hTNodes : (compileRoot allLAPP t).nodes = (nsT ++ rootBuilder.nodes).reverse := congrArg List.reverse xnT
  have hSNodes : (compileRoot allLAPP (.app U t)).nodes =
      (nsT.map (mapNode (· + delta)) ++ (appFnHeader U).nodes).reverse := congrArg List.reverse ynT
  have hTWires : (compileRoot allLAPP t).wires = (wsT ++ rootBuilder.wires).reverse := congrArg List.reverse xwT
  have hSWires : (compileRoot allLAPP (.app U t)).wires =
      (wsT.map (mapWire (entryU delta)) ++ (appFnHeader U).wires).reverse := congrArg List.reverse ywT
  have hNodupH : (FanNativeWires.ends ((.port B 1, .port B 2) :: (.port 1 1, .port B 0) :: (appFnHeader U).wires)).Nodup := by
    have hUnique := ends_unique wfR
    rw [hRWires] at hUnique
    exact (ends_reverse_perm _).nodup_iff.mp hUnique
  have hNotBInH : ∀ s < 3, Endpoint.port B s ∉ List.flatMap (fun w : Wire => [w.1, w.2]) (appFnHeader U).wires := by
    intro s hs hIn
    have hN := hNodupH
    simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hN
    match s with
    | 0 => exact hN.2.2.2.1 hIn
    | 1 => exact hN.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIn)))
    | 2 => exact hN.2.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIn))
    | _ + 3 => omega
  have hHeaderWiresBounds : ∀ w ∈ (appFnHeader U).wires,
      (∀ n s, w.1 = .port n s → n < B) ∧ (∀ n s, w.2 = .port n s → n < B) := by
    intro w hw
    have hwInR : w ∈ (compileRoot allLAPP (.app U idTerm)).wires := by
      rw [hRWires, List.mem_reverse]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    constructor <;> intro n s hEq
    · have hD1 := (FanNativeWires.Regular.of_wellFormed wfR).declared (hEq ▸ FanNativeWires.end_of_wire (.inl hwInR))
      obtain ⟨tg, hm, hsl⟩ := hD1
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hEqB | hInH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqB
        simp [Tag.aux] at hsl
        exact False.elim (hNotBInH s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact hBLt _ hInH
    · have hD2 := (FanNativeWires.Regular.of_wellFormed wfR).declared (hEq ▸ FanNativeWires.end_of_wire (.inr hwInR))
      obtain ⟨tg, hm, hsl⟩ := hD2
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hEqB | hInH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqB
        simp [Tag.aux] at hsl
        exact False.elim (hNotBInH s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact hBLt _ hInH
  have hBaseR := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U idTerm) ⟨hU, idTerm_closed⟩ (k := 0) .nil
  have hBaseS := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U t) ⟨hU, ct⟩ (k := 0) .nil
  have hArgIff : ∀ m tg, 0 < m → ((m, tg) ∈ (compileRoot allLAPP t).nodes ↔ (m, tg) ∈ nsT) := by
    intro m tg hm
    rw [hTNodes, List.mem_reverse, List.mem_append]
    simp [rootBuilder, show m ≠ 0 by omega]
  have hNotArgOfLt : ∀ m, m < B → ¬ isArgId t B m := by
    intro m hm ⟨k, tg, hk, _, hEq⟩; omega
  refine ⟨wfR, wfS, ?_, ?_, ?_, ?_, ?_, ?_, hBaseR, hBaseS, ?_, ?_⟩
  · change (B, Tag.lam) ∈ (compileRoot allLAPP (.app U idTerm)).nodes
    rw [hRNodes, List.mem_reverse]; exact List.mem_cons_self
  · change (compileRoot allLAPP (.app U idTerm)).HasWire (.port B 1) (.port B 2)
    exact .inl (by rw [hRWires, List.mem_reverse]; exact List.mem_cons_self)
  · intro m tg
    change ((m, tg) ∈ (compileRoot allLAPP (.app U idTerm)).nodes ∧ m ≠ B) ↔
      ((m, tg) ∈ (compileRoot allLAPP (.app U t)).nodes ∧ ¬ isArgId t B m)
    rw [hRNodes, hSNodes, List.mem_reverse, List.mem_reverse, List.mem_cons, List.mem_append]
    constructor
    · rintro ⟨hEq | hH, hne⟩
      · exact False.elim (hne (Prod.mk.inj hEq).1)
      · exact ⟨.inr hH, hNotArgOfLt m (hBLt _ hH)⟩
    · rintro ⟨hMap | hH, hNotA⟩
      · obtain ⟨⟨k, tg'⟩, hk, hEq⟩ := List.mem_map.mp hMap
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hkPos : 0 < k := by have := (idsT _ hk).1; simp [rootBuilder] at this; omega
        exact False.elim (hNotA ⟨k, tg', hkPos, (hArgIff k tg' hkPos).mpr hk, rfl⟩)
      · exact ⟨.inr hH, Nat.ne_of_lt (hBLt _ hH)⟩
  · intro m tg hm hmem
    change (m + delta, tg) ∈ (compileRoot allLAPP (.app U t)).nodes
    rw [hSNodes, List.mem_reverse, List.mem_append]
    exact .inl (List.mem_map.mpr ⟨(m, tg), (hArgIff m tg hm).mp hmem, rfl⟩)
  · intro x y hxy hx1 hx2 hy1 hy2
    change (compileRoot allLAPP (.app U idTerm)).HasWire x y at hxy
    change (compileRoot allLAPP (.app U t)).HasWire _ _
    have hOneDir : ∀ {u v : Endpoint}, (u, v) ∈ (compileRoot allLAPP (.app U idTerm)).wires →
        u ≠ .port B 1 → u ≠ .port B 2 → v ≠ .port B 1 → v ≠ .port B 2 →
        (compileRoot allLAPP (.app U t)).HasWire
          (mapStubEnd idNames.name B (.port (root_i + delta) root_s) u)
          (mapStubEnd idNames.name B (.port (root_i + delta) root_s) v) := by
      intro u v hw hu1 hu2 hv1 hv2
      rw [hRWires, List.mem_reverse, List.mem_cons, List.mem_cons] at hw
      rcases hw with hLoop | hStub | hH
      · exact False.elim (hu1 (Prod.mk.inj hLoop).1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hStub
        have h1neB : (1 : Nat) ≠ B := by omega
        simp only [mapStubEnd, h1neB, ↓reduceIte, idNames]
        have hW0 : (.port 0 0, .port root_i root_s) ∈ wsT ∨ (.port root_i root_s, .port 0 0) ∈ wsT := by
          rcases hRootWire with hm | hm
          · rw [hTWires, List.mem_reverse, List.mem_append] at hm
            exact .inl (hm.resolve_right (by simp [rootBuilder]))
          · rw [hTWires, List.mem_reverse, List.mem_append] at hm
            exact .inr (hm.resolve_right (by simp [rootBuilder]))
        rcases hW0 with hm | hm
        · refine .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(.port 0 0, .port root_i root_s), hm, by simp [mapWire, entryU, Nat.ne_of_gt hRootPos]⟩)
        · refine .inr (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(.port root_i root_s, .port 0 0), hm, by simp [mapWire, entryU, Nat.ne_of_gt hRootPos]⟩)
      · have hb := hHeaderWiresBounds (u, v) hH
        have hIdE : ∀ e, (∀ n s, e = .port n s → n < B) →
            mapStubEnd idNames.name B (.port (root_i + delta) root_s) e = e := by
          intro e he; cases e with
          | pin _ => rfl
          | port n s => simp [mapStubEnd, Nat.ne_of_lt (he n s rfl), idNames]
        rw [hIdE u hb.1, hIdE v hb.2]
        exact .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hH)
    exact hxy.elim (fun m => hOneDir m hx1 hx2 hy1 hy2) (fun m => (hOneDir m hy1 hy2 hx1 hx2).symm)
  · intro x y hxy hx0 hy0
    change (compileRoot allLAPP (.app U t)).HasWire _ _
    have hOneDir : ∀ {u v : Endpoint}, (u, v) ∈ (compileRoot allLAPP t).wires →
        (∀ k, u ≠ .port 0 k) → (∀ k, v ≠ .port 0 k) →
        (compileRoot allLAPP (.app U t)).HasWire (shiftArgEnd delta u) (shiftArgEnd delta v) := by
      intro u v hw hu0 hv0
      rw [hTWires, List.mem_reverse, List.mem_append] at hw
      have hInWs : (u, v) ∈ wsT := hw.resolve_right (by simp [rootBuilder]; intro _ hv; exact hv0 1 hv)
      have hEqE : ∀ e, (∀ k, e ≠ .port 0 k) → entryU delta e = shiftArgEnd delta e := by
        intro e he; cases e with
        | pin _ => rfl
        | port n s => cases n with | zero => exact False.elim (he s rfl) | succ _ => rfl
      refine .inl (by
        rw [hSWires, List.mem_reverse, List.mem_append]; left
        exact List.mem_map.mpr ⟨(u, v), hInWs, by simp [mapWire, hEqE u hu0, hEqE v hv0]⟩)
    exact hxy.elim (fun m => hOneDir m hx0 hy0) (fun m => (hOneDir m hy0 hx0).symm)
  · intro m tg hm hne
    change (m, tg) ∈ (compileRoot allLAPP (.app U idTerm)).nodes at hm
    rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
    have hInH : (m, tg) ∈ (appFnHeader U).nodes := hm.resolve_left (fun h => hne (Prod.mk.inj h).1)
    have hLt : m < B := hBLt _ hInH
    unfold FrontCopyFanHistory.requestAt
    rw [hBaseR, hBaseS]
    simp only [FrontCopyFanHistory.history, refInit, idNames]
    rw [sourceForkLookup_app_header_eq U t hLt]
  · intro m tg hm _
    have hBaseT := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
    unfold FrontCopyFanHistory.requestAt
    rw [hBaseS, hBaseT]
    simp only [FrontCopyFanHistory.history, refInit]
    rw [sourceForkLookup_app_arg_shift U t hm]
    cases SourceForkRequests.lookup allLAPP t m <;> rfl

private theorem OpaqueArgSim.step {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s u : RefState} {f : Names} {fr : Frame}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : OpaqueArgSim U t root_i root_s r s f)
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u)
    (hAvoidP : fr.positiveId ≠ (appFnHeader U).next)
    (hAvoidN : fr.negativeId ≠ (appFnHeader U).next) :
    ∃ frS v f',
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      OpaqueArgSim U t root_i root_s u v f' := by
  let B := (appFnHeader U).next
  let delta := B - 1
  cases edge with
  | @fire i j a b rhs live rule =>
    have hiB : i ≠ (appFnHeader U).next := hAvoidP
    have hjB : j ≠ (appFnHeader U).next := hAvoidN
    have hiS := (sim.nodesNonArg i a).mp ⟨live.2.1, hiB⟩
    have hjS := (sim.nodesNonArg j b).mp ⟨live.2.2.1, hjB⟩
    have hwS : s.net.HasWire (.port (f.name i) 0) (.port (f.name j) 0) := by
      have hw := sim.wiresExt (.port i 0) (.port j 0) live.2.2.2.2.2
        (fun h => hiB (Endpoint.port.inj h).1) (fun h => hiB (Endpoint.port.inj h).1)
        (fun h => hjB (Endpoint.port.inj h).1) (fun h => hjB (Endpoint.port.inj h).1)
      simpa [mapStubEnd, hiB, hjB] using hw
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), hiS.1, hjS.1, live.2.2.2.1, live.2.2.2.2.1, hwS⟩
    have hCmp : FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests r i j := by
      simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt,
        sim.reqs i a live.2.1 hiB, sim.reqs j b live.2.2.1 hjB]
    have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs := by
      rw [hCmp]; exact rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests r i j) := by rw [hCmp]
    let stepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
      RefFire.fire live rule
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState :=
      ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
       frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ B → f'.name m = f.name m := fun m tg hm hne =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodesNonArg m tg).mp ⟨hm, hne⟩).1)
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    have hNotArgFresh : ∀ k, ¬ isArgId t B (s.net.nextId + k) := by
      intro k ⟨m, tg, hmPos, hmT, hEq⟩
      have hInS := sim.nodesArg m tg hmPos hmT
      have hLt := s.net.lt_nextId_of_mem hInS
      omega
    have hNodesNonArg' : ∀ m tg,
        ((m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ∧ m ≠ B) ↔
        ((f'.name m, tg) ∈ v.net.nodes ∧ ¬ isArgId t B (f'.name m)) := by
      intro m tg
      change ((m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ∧ m ≠ B) ↔
        ((f'.name m, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes ∧
          ¬ isArgId t B (f'.name m))
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      constructor
      · rintro ⟨⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩, hmB⟩
        · rw [hOld m tg hmR hmB]
          have hS := (sim.nodesNonArg m tg).mp ⟨hmR, hmB⟩
          exact ⟨.inl ⟨hS.1, fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩, hS.2⟩
        · rw [hNew k tg hk]
          exact ⟨.inr ⟨k, hk, rfl⟩, hNotArgFresh k⟩
      · rintro ⟨⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩, hNotA⟩
        · obtain ⟨hmR, hmB⟩ := (sim.nodesNonArg (f.undo (f'.name m)) tg).mpr ⟨by simpa [f.right] using hmS, by simpa [f.right] using hNotA⟩
          have hmf : f'.name (f.undo (f'.name m)) = f'.name m := by rw [hOld _ tg hmR hmB, f.right]
          have hEqM : m = f.undo (f'.name m) := (f'.injective hmf).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          have hmB' : m ≠ B := hEqM.symm ▸ hmB
          refine ⟨.inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR' hmB', h]),
            fun h => hmj (by rw [hOld m tg hmR' hmB', h])⟩, hmB'⟩
        · have hEqM : m = r.net.nextId + k := f'.injective (hEq.trans (hNew k tg hk).symm)
          exact ⟨.inr ⟨k, hk, hEqM⟩, hEqM.symm ▸ (r.net.fresh_disjoint sim.stubLive k).symm⟩
    have hNodesArg' : ∀ m tg, 0 < m → (m, tg) ∈ (compileRoot allLAPP t).nodes →
        (m + delta, tg) ∈ v.net.nodes := by
      intro m tg hm hmem
      have hIsA : isArgId t B (m + delta) := ⟨m, tg, hm, hmem, rfl⟩
      exact contract_retains_node (sim.nodesArg m tg hm hmem)
        (fun h => hiS.2 (h ▸ hIsA)) (fun h => hjS.2 (h ▸ hIsA))
    have hRootIsArg : isArgId t B (root_i + delta) := ⟨root_i, tg_r, hRootPos, hRootMem, rfl⟩
    have hEtFi : root_i + delta ≠ f.name i := fun h => hiS.2 (h ▸ hRootIsArg)
    have hEtFj : root_i + delta ≠ f.name j := fun h => hjS.2 (h ▸ hRootIsArg)
    have hEtNotImg : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ B → f.name m ≠ root_i + delta := fun m tg hm hne hEq =>
      ((sim.nodesNonArg m tg).mp ⟨hm, hne⟩).2 (hEq ▸ hRootIsArg)
    have hEtLtS : root_i + delta < s.net.nextId := s.net.lt_nextId_of_mem (sim.nodesArg root_i tg_r hRootPos hRootMem)
    have hWiresExt' := contract_hasWire_opaque (e_t := .port (root_i + delta) root_s) rfl
      sim.wfR sim.wfS live liveS hTyped hiB.symm hjB.symm hEtFi hEtFj hEtNotImg hEtLtS
      sim.stubLoop sim.wiresExt hOld hNew sim.stubLive
    have hWiresArg' : ∀ x y, (compileRoot allLAPP t).HasWire x y →
        (∀ k, x ≠ .port 0 k) → (∀ k, y ≠ .port 0 k) →
        v.net.HasWire (shiftArgEnd delta x) (shiftArgEnd delta y) := by
      intro x y hxy hx0 hy0
      have hOldW := sim.wiresArg x y hxy hx0 hy0
      have hAway : ∀ e, e ∈ FanNativeWires.ends (compileRoot allLAPP t).wires → (∀ k, e ≠ .port 0 k) →
          (shiftArgEnd delta e).away (f.name i) (f.name j) := by
        intro e he he0; cases e with
        | pin _ => trivial
        | port m k =>
          have hmPos : 0 < m := by cases m with | zero => exact False.elim (he0 k rfl) | succ _ => exact Nat.zero_lt_succ _
          obtain ⟨tg, hmT, _⟩ := (FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed allLAPP t ct)).declared he
          have hIsA : isArgId t B (m + delta) := ⟨m, tg, hmPos, hmT, rfl⟩
          exact ⟨fun h => hiS.2 (h ▸ hIsA), fun h => hjS.2 (h ▸ hIsA)⟩
      exact hOldW.elim
        (fun w => .inl (contract_retains_wire w (hAway x (FanNativeWires.end_of_wire hxy) hx0) (hAway y (FanNativeWires.end_of_wire hxy.symm) hy0)))
        (fun w => .inr (contract_retains_wire w (hAway y (FanNativeWires.end_of_wire hxy.symm) hy0) (hAway x (FanNativeWires.end_of_wire hxy) hx0)))
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP (.app U t) := base_preserved_step stepS sim.baseS
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      contract_retains_node sim.stubLive hiB.symm hjB.symm,
      sim.stubLoop.elim
        (fun w => .inl (contract_retains_wire w ⟨hiB.symm, hjB.symm⟩ ⟨hiB.symm, hjB.symm⟩))
        (fun w => .inr (contract_retains_wire w ⟨hiB.symm, hjB.symm⟩ ⟨hiB.symm, hjB.symm⟩)),
      hNodesNonArg', hNodesArg', hWiresExt', hWiresArg', hBaseR', hBaseS', ?_, ?_⟩
    · intro m tg hmU hmB
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR hmB]
        change FrontCopyFanHistory.requestAt v (f.name m) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_preserved_step stepS ((sim.nodesNonArg m tg).mp ⟨hmR, hmB⟩).1
              (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
            request_preserved_step stepR hmR hmi hmj]
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hmB
      · rw [hNew k tg hk]
        change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_born_step stepS k, request_born_step stepR k]
        have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U t)) s.past (f.name i) =
            FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past i := by
          simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs i a live.2.1 hiB
        have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U t)) s.past (f.name j) =
            FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past j := by
          simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs j b live.2.2.1 hjB
        have hP1 : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
        have hN1 : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
        have hP0 : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hN0 : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        have hFrS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action =
            (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
        rw [hP1, hN1, hP0, hN0, hFrS, hP, hN]
    · intro m tg hm hmem
      have hIsA : isArgId t B (m + delta) := ⟨m, tg, hm, hmem, rfl⟩
      change FrontCopyFanHistory.requestAt v (m + delta) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseS']
      have hNeP : m + delta ≠ (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId := by
        intro h; change m + delta = f.name i at h; exact hiS.2 (h ▸ hIsA)
      have hNeN : m + delta ≠ (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId := by
        intro h; change m + delta = f.name j at h; exact hjS.2 (h ▸ hIsA)
      rw [request_preserved_step stepS (sim.nodesArg m tg hm hmem) hNeP hNeN]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseS] using sim.reqsArg m tg hm hmem

private theorem OpaqueArgSim.trace {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s u : RefState} {f : Names} {fs : List Frame}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : OpaqueArgSim U t root_i root_s r s f)
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u)
    (hAvoid : ∀ fr ∈ fs, fr.positiveId ≠ (appFnHeader U).next ∧ fr.negativeId ≠ (appFnHeader U).next) :
    ∃ gs v f',
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      OpaqueArgSim U t root_i root_s u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | @cons r0 fr r1 rest _ edge _ ih =>
    have hA0 := hAvoid fr List.mem_cons_self
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step ct hRootPos hRootMem edge hA0.1 hA0.2
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ :=
      ih sim1 (fun x hx => hAvoid x (List.mem_cons_of_mem _ hx))
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

private theorem OpaqueArgSim.finish {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s : RefState} {f : Names} {d_stub : Nat}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (hRootWire : (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s))
    (sim : OpaqueArgSim U t root_i root_s r s f)
    (hdNeB : d_stub ≠ (appFnHeader U).next)
    (hdLive : (d_stub, Tag.nfrcNeg) ∈ r.net.nodes)
    (hOnlyTwo : ∀ p ∈ r.net.nodes, p = ((appFnHeader U).next, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg))
    (hPinStub : r.net.HasWire (.pin 0) (.port d_stub 1))
    (hConnStub : r.net.HasWire (.port d_stub 0) (.port (appFnHeader U).next 0)) :
    ∃ φ : Names, CompareSimShift t (.app U t) (refInit allLAPP t) s φ := by
  let B := (appFnHeader U).next
  let delta := B - 1
  let tNet := compileRoot allLAPP t
  have wfT : tNet.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP t ct
  have regT := FanNativeWires.Regular.of_wellFormed wfT
  have extT := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder t
  have h0Mem : (0, Tag.nfrcNeg) ∈ tNet.nodes := List.mem_reverse.mpr (extT.nodes (by simp [rootBuilder]))
  have hPinT : tNet.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (extT.wires (by simp [rootBuilder])))
  let d_full := f.name d_stub
  have hdS := (sim.nodesNonArg d_stub .nfrcNeg).mp ⟨hdLive, hdNeB⟩
  let xs := tNet.nodes.map Prod.fst
  let dst : Nat → Nat := fun m => if m = 0 then d_full else m + delta
  have hXsNodup : xs.Nodup := ReachableNodeIds.of_wellFormed wfT
  have hDstNodup : (xs.map dst).Nodup := by
    have hInjOn : ∀ m1 ∈ xs, ∀ m2 ∈ xs, dst m1 = dst m2 → m1 = m2 := by
      intro m1 hm1 m2 hm2 hEq
      obtain ⟨⟨m1, tg1⟩, hmem1, rfl⟩ := List.mem_map.mp hm1
      obtain ⟨⟨m2, tg2⟩, hmem2, rfl⟩ := List.mem_map.mp hm2
      by_cases h1 : m1 = 0
      · by_cases h2 : m2 = 0
        · exact h1.trans h2.symm
        · subst h1
          simp only [dst, if_pos rfl, if_neg h2] at hEq
          have hIsA : isArgId t B (m2 + delta) := ⟨m2, tg2, Nat.pos_of_ne_zero h2, hmem2, rfl⟩
          exact False.elim (hdS.2 (show isArgId t B d_full from hEq ▸ hIsA))
      · by_cases h2 : m2 = 0
        · subst h2
          simp only [dst, if_neg h1, if_pos rfl] at hEq
          have hIsA : isArgId t B (m1 + delta) := ⟨m1, tg1, Nat.pos_of_ne_zero h1, hmem1, rfl⟩
          exact False.elim (hdS.2 (show isArgId t B d_full from hEq.symm ▸ hIsA))
        · simp only [dst, if_neg h1, if_neg h2] at hEq; omega
    have hMapNodup : ∀ (l : List Nat), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, dst a = dst b → a = b) → (l.map dst).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact .nil
      | cons x l ih =>
        intro hnd hinj
        obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
        intro hmem; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hmem
        exact hx ((hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hEq) ▸ hy)
    exact hMapNodup xs hXsNodup hInjOn
  obtain ⟨φ, hφ⟩ := ResidualAllocation.extend_names xs (fun m => m) dst (by simpa using hXsNodup) hDstNodup
  have hφ0 : φ.name 0 = d_full := hφ 0 (List.mem_map.mpr ⟨(0, .nfrcNeg), h0Mem, rfl⟩)
  have hφPos : ∀ m tg, 0 < m → (m, tg) ∈ tNet.nodes → φ.name m = m + delta := by
    intro m tg hm hmem
    have hEq := hφ m (List.mem_map.mpr ⟨(m, tg), hmem, rfl⟩)
    simpa [dst, Nat.ne_of_gt hm] using hEq
  have hNodes : ∀ m tg, (m, tg) ∈ tNet.nodes ↔ (φ.name m, tg) ∈ s.net.nodes := by
    intro m tg
    constructor
    · intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hTag := regT.tag_eq hm h0Mem
        subst hTag; rw [hφ0]; exact hdS.1
      · rw [hφPos m tg (Nat.pos_of_ne_zero hm0) hm]
        exact sim.nodesArg m tg (Nat.pos_of_ne_zero hm0) hm
    · intro hmS
      by_cases hArg : isArgId t B (φ.name m)
      · obtain ⟨k, tg', hkPos, hkMem, hEqK⟩ := hArg
        have hφK := hφPos k tg' hkPos hkMem
        have hmk : m = k := φ.injective (hEqK.trans hφK.symm)
        subst hmk
        have hInS := sim.nodesArg m tg' hkPos hkMem
        rw [← hφK] at hInS
        have hTag := (FanNativeWires.Regular.of_wellFormed sim.wfS).tag_eq hmS hInS
        subst hTag; exact hkMem
      · have hInR := (sim.nodesNonArg (f.undo (φ.name m)) tg).mpr ⟨by simpa [f.right] using hmS, by simpa [f.right] using hArg⟩
        rcases hOnlyTwo _ hInR.1 with hB | hD
        · exact False.elim (hInR.2 (Prod.mk.inj hB).1)
        · obtain ⟨hUndo, rfl⟩ := Prod.mk.inj hD
          have hEqD : φ.name m = d_full := by rw [← f.right (φ.name m), hUndo]
          have hm0 : m = 0 := φ.injective (hEqD.trans hφ0.symm)
          subst hm0; exact h0Mem
  have hPinS : s.net.HasWire (.pin 0) (.port d_full 1) := by
    have hw := sim.wiresExt (.pin 0) (.port d_stub 1) hPinStub (by simp) (by simp)
      (fun h => hdNeB (Endpoint.port.inj h).1) (fun h => hdNeB (Endpoint.port.inj h).1)
    simpa [mapStubEnd, hdNeB, d_full] using hw
  have hConnS : s.net.HasWire (.port d_full 0) (.port (root_i + delta) root_s) := by
    have hw := sim.wiresExt (.port d_stub 0) (.port (appFnHeader U).next 0) hConnStub
      (fun h => hdNeB (Endpoint.port.inj h).1) (fun h => hdNeB (Endpoint.port.inj h).1)
      (by simp) (by simp)
    simpa [mapStubEnd, hdNeB, d_full, delta] using hw
  have hWires : ∀ x y, tNet.HasWire x y →
      s.net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y) := by
    have hRenNonZero : ∀ e, e ∈ FanNativeWires.ends tNet.wires → (∀ k, e ≠ .port 0 k) →
        renameEndpoint φ.name e = shiftArgEnd delta e := by
      intro e he hne; cases e with
      | pin _ => rfl
      | port m k =>
        obtain ⟨tg, hm, _⟩ := regT.declared he
        have hmPos : 0 < m := by cases m with | zero => exact False.elim (hne k rfl) | succ _ => exact Nat.zero_lt_succ _
        simp [renameEndpoint, shiftArgEnd, hφPos m tg hmPos hm]
    intro x y hxy
    by_cases hx0 : ∃ k, x = .port 0 k
    · obtain ⟨k, rfl⟩ := hx0
      obtain ⟨tg, hm, hS⟩ := regT.declared (FanNativeWires.end_of_wire hxy)
      have hTag := regT.tag_eq hm h0Mem; subst hTag
      simp [Tag.aux] at hS
      match k with
      | 0 =>
        have hy := unique_mate (ends_unique wfT) hxy hRootWire
        subst hy
        simp only [renameEndpoint, hφ0, hφPos root_i tg_r hRootPos hRootMem]
        exact hConnS
      | 1 =>
        have hy := unique_mate (ends_unique wfT) hxy hPinT.symm
        subst hy
        simp only [renameEndpoint, hφ0]
        exact hPinS.symm
      | _ + 2 => omega
    · by_cases hy0 : ∃ k, y = .port 0 k
      · obtain ⟨k, rfl⟩ := hy0
        obtain ⟨tg, hm, hS⟩ := regT.declared (FanNativeWires.end_of_wire hxy.symm)
        have hTag := regT.tag_eq hm h0Mem; subst hTag
        simp [Tag.aux] at hS
        match k with
        | 0 =>
          have hx := unique_mate (ends_unique wfT) hxy.symm hRootWire
          subst hx
          simp only [renameEndpoint, hφ0, hφPos root_i tg_r hRootPos hRootMem]
          exact hConnS.symm
        | 1 =>
          have hx := unique_mate (ends_unique wfT) hxy.symm hPinT.symm
          subst hx
          simp only [renameEndpoint, hφ0]
          exact hPinS
        | _ + 2 => omega
      · have hxN : ∀ k, x ≠ .port 0 k := fun k hk => hx0 ⟨k, hk⟩
        have hyN : ∀ k, y ≠ .port 0 k := fun k hk => hy0 ⟨k, hk⟩
        rw [hRenNonZero x (FanNativeWires.end_of_wire hxy) hxN,
            hRenNonZero y (FanNativeWires.end_of_wire hxy.symm) hyN]
        exact sim.wiresArg x y hxy hxN hyN
  have hBaseT := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
  refine ⟨φ, wfT, sim.wfS, hNodes, hWires, hBaseT, sim.baseS, ?_⟩
  intro m tg hm hfan
  have hmPos : 0 < m := by
    cases m with
    | succ _ => exact Nat.zero_lt_succ _
    | zero =>
      have hTag := regT.tag_eq hm h0Mem
      rcases hfan with rfl | rfl <;> cases hTag
  rw [hφPos m tg hmPos hm]
  exact sim.reqsArg m tg hmPos hm

/-! ### Section 3E: Wrapper Stub Audit & Parametric Growing-`COMM` Lifting Theorems -/

def pickAvoid (avoidId : Nat) (o : Oracle) (r : RefState) : Option RefState := do
  let m ← ((PortOrigin.First.moves r.net).filter (fun m => m.i != avoidId && m.j != avoidId)).head?
  let bit := if m.a == .dupPos && m.b == .dupNeg then o r m.i m.j else false
  let rhs ← nativeRhs bit m.a m.b
  return ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,
    ⟨r.net, m.i, m.j, actionOf m.a m.b bit⟩ :: r.past⟩

def runAvoid (avoidId : Nat) (o : Oracle) : Nat → RefState → RefState
  | 0, r => r
  | k + 1, r => match pickAvoid avoidId o r with
    | none => r
    | some s => runAvoid avoidId o k s

private theorem pickAvoid_sound {avoidId : Nat} {o : Oracle} {r s : RefState}
    (h : pickAvoid avoidId o r = some s) :
    ∃ f, RefFire o r f s ∧ f.positiveId ≠ avoidId ∧ f.negativeId ≠ avoidId := by
  obtain ⟨m, hm, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rhs, choice, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have hMemFilt := List.mem_of_mem_head? hm
  obtain ⟨hMem, hAv⟩ := List.mem_filter.mp hMemFilt
  simp only [Bool.and_eq_true, bne_iff_ne] at hAv
  have live := (PortOrigin.First.mem_moves r.net m).mp hMem
  by_cases hfan : m.a = .dupPos ∧ m.b = .dupNeg
  · obtain ⟨ha, hb⟩ := hfan
    have hcond : (m.a == .dupPos && m.b == .dupNeg) = true := by simp [ha, hb]
    simp only [hcond, ↓reduceIte] at choice ⊢
    exact ⟨_, RefFire.fire live choice, hAv.1, hAv.2⟩
  · have hcond : (m.a == .dupPos && m.b == .dupNeg) = false := by
      cases h1 : m.a <;> cases h2 : m.b <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at choice ⊢
    have hRhs : nativeRhs (o r m.i m.j) m.a m.b = some rhs := by
      cases ho : o r m.i m.j
      · exact choice
      · exact (oracle_irrelevant_off_fans m.a m.b hfan).symm.trans choice
    have hAct : actionOf m.a m.b false = actionOf m.a m.b (o r m.i m.j) := by simp [actionOf, hcond]
    rw [hAct]
    exact ⟨_, RefFire.fire live hRhs, hAv.1, hAv.2⟩

private theorem runAvoid_sound {avoidId : Nat} {o : Oracle} {fuel : Nat} {r : RefState} :
    ∃ fs, Trace (RefFire o) fs r (runAvoid avoidId o fuel r) ∧
      (∀ f ∈ fs, f.positiveId ≠ avoidId ∧ f.negativeId ≠ avoidId) ∧
      (runAvoid avoidId o fuel r).past = fs.reverse ++ r.past := by
  induction fuel generalizing r with
  | zero => exact ⟨[], .nil, by simp, rfl⟩
  | succ fuel ih =>
    unfold runAvoid
    cases hp : pickAvoid avoidId o r with
    | none => exact ⟨[], .nil, by simp, rfl⟩
    | some s =>
      obtain ⟨f, step, hav⟩ := pickAvoid_sound hp
      obtain ⟨fs, tr, havs, hpast⟩ := ih (r := s)
      refine ⟨f :: fs, .cons step tr, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | tl
        · exact hav
        · exact havs x tl
      · have hPastStep : s.past = f :: r.past := by cases step; rfl
        rw [hpast, hPastStep]; simp [List.append_assoc]

def hasWireB (g : Net Tag) (u v : Endpoint) : Bool :=
  g.wires.any fun w => (w.1 == u && w.2 == v) || (w.1 == v && w.2 == u)

private theorem hasWire_of_hasWireB {g : Net Tag} {u v : Endpoint} (h : hasWireB g u v = true) :
    g.HasWire u v := by
  obtain ⟨⟨a, b⟩, hmem, hEq⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl hmem
  · exact .inr hmem

/-- Executable audit verifying that a closed wrapper `U` reduces cleanly on the opaque stub
    `(.app U idTerm)` in `steps` steps (`comms` COMMs, `anns` ANNs) without touching node `B`,
    leaving ONLY the root demand `d_stub` wired directly to the stub `B`. -/
def wrapperStubAudit (U : Term) (fuel steps comms anns d_stub : Nat) : Bool :=
  let B := (appFnHeader U).next
  let o := fastCompare (SourceForkRequests.lookup allLAPP (.app U idTerm))
  let rEnd := runAvoid B o fuel (refInit allLAPP (.app U idTerm))
  (d_stub != B) &&
  (rEnd.past.length == steps) &&
  (rEnd.past.countP (fun f => f.action.pairing == some false) == comms) &&
  (rEnd.past.countP (fun f => f.action.pairing == some true) == anns) &&
  (rEnd.net.nodes.any (fun p => p == (d_stub, Tag.nfrcNeg))) &&
  (rEnd.net.nodes.all (fun p => p == (B, Tag.lam) || p == (d_stub, Tag.nfrcNeg))) &&
  hasWireB rEnd.net (.pin 0) (.port d_stub 1) &&
  hasWireB rEnd.net (.port d_stub 0) (.port B 0)

/-- **Single-Layer Growing-`COMM` Wrapper Lifting Theorem (`compareRequests_lift_commWrapper`)**:
    for ANY closed wrapper `U` passing `wrapperStubAudit U fuel steps comms anns d_stub`, ANY closed
    operand `t`, and ANY `RefFire FrontCopyFanHistory.compareRequests` trace `tr` from `refInit allLAPP t`,
    `(.app U t)` admits a direct `FrontCopyFanHistory.compareRequests` trace adding exact `+ steps`
    total steps, `+ comms` genuine `COMM` steps, `+ anns` `ANN` steps, with identical `graphOf`! -/
theorem compareRequests_lift_commWrapper {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {fuel steps comms anns d_stub : Nat}
    (hAudit : wrapperStubAudit U fuel steps comms anns d_stub = true)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (.app U t)) z' ∧
      fs'.length = steps + fs.length ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        comms + fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        anns + fs.countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net := by
  unfold wrapperStubAudit at hAudit
  dsimp only at hAudit
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at hAudit
  obtain ⟨⟨⟨⟨⟨⟨⟨hdNeB, hLen⟩, hComms⟩, hAnns⟩, ⟨pD, hpDMem, hpDEq⟩⟩, hOnlyTwo⟩, hPinB⟩, hConnB⟩ := hAudit
  let B := (appFnHeader U).next
  let o := fastCompare (SourceForkRequests.lookup allLAPP (.app U idTerm))
  let rEnd := runAvoid B o fuel (refInit allLAPP (.app U idTerm))
  obtain ⟨fsStub, trStubFast, hAvoidStub, hPastStub⟩ := runAvoid_sound (avoidId := B) (o := o) (fuel := fuel)
    (r := refInit allLAPP (.app U idTerm))
  have hBaseStub := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U idTerm) ⟨hU, idTerm_closed⟩ (k := 0) .nil
  have trStub := trace_fastCompare_to_compareRequests hBaseStub trStubFast
  have hRevStub : rEnd.past.reverse = fsStub := by simpa [rEnd, refInit] using congrArg List.reverse hPastStub
  have hStubLen : fsStub.length = steps := by
    have h1 := congrArg List.length hRevStub
    rw [List.length_reverse] at h1
    exact h1.symm.trans hLen
  have hStubComms : fsStub.countP (fun f => f.action.pairing == some false) = comms := by
    rw [← hRevStub, List.countP_reverse]; exact hComms
  have hStubAnns : fsStub.countP (fun f => f.action.pairing == some true) = anns := by
    rw [← hRevStub, List.countP_reverse]; exact hAnns
  obtain ⟨root_i, root_s, tg_r, hRootPos, hRootMem, hRootWire⟩ := root_arg_endpoint ct
  have sim0 := OpaqueArgSim.init hU ct hRootPos hRootMem hRootWire
  obtain ⟨gsPre, sMid, fMid, trPre, hActPre, simMid⟩ := sim0.trace ct hRootPos hRootMem trStub hAvoidStub
  have hdLive : (d_stub, Tag.nfrcNeg) ∈ rEnd.net.nodes := hpDEq ▸ hpDMem
  obtain ⟨φ, simShift⟩ := simMid.finish ct hRootPos hRootMem hRootWire hdNeB hdLive
    (fun p hp => hOnlyTwo p hp) (hasWire_of_hasWireB hPinB) (hasWire_of_hasWireB hConnB)
  obtain ⟨gsTail, z', fZ, trTail, hActTail, simZ⟩ := simShift.trace tr
  have hGraph : graphOf z'.net = graphOf z.net :=
    (IdentityOperandReduction.graph_of_forward fZ simZ.wfR simZ.wfS simZ.nodes simZ.wires).symm
  have hPreLen : gsPre.length = steps := by
    have := congrArg List.length hActPre; simp [hStubLen] at this; exact this
  have hTailLen : gsTail.length = fs.length := by
    have := congrArg List.length hActTail; simp at this; exact this
  have hPreCount : ∀ p : Action → Bool, gsPre.countP (fun f => p f.action) = fsStub.countP (fun f => p f.action) := by
    intro p; have h := congrArg (List.countP p) hActPre; simpa [List.countP_map] using h
  have hTailCount : ∀ p : Action → Bool, gsTail.countP (fun f => p f.action) = fs.countP (fun f => p f.action) := by
    intro p; have h := congrArg (List.countP p) hActTail; simpa [List.countP_map] using h
  refine ⟨gsPre ++ gsTail, z', trPre.append trTail, by simp [hPreLen, hTailLen], ?_, ?_, hGraph⟩
  · rw [List.countP_append, hPreCount (fun a => a.pairing == some false),
      hTailCount (fun a => a.pairing == some false), hStubComms]
  · rw [List.countP_append, hPreCount (fun a => a.pairing == some true),
      hTailCount (fun a => a.pairing == some true), hStubAnns]

/-- **Parametric `∀ n : Nat` Iterated Growing-`COMM` Wrapper Lifting Theorem (`compareRequests_lift_iterWrap`)**:
    iterates `compareRequests_lift_commWrapper` across `iterWrap U n t = U^n t`, scaling the genuine
    `COMM` step count linearly as `comms * n + comm_t` (and `ANN` as `anns * n + ann_t`) directly
    under `FrontCopyFanHistory.compareRequests` while preserving `graphOf`! -/
theorem compareRequests_lift_iterWrap (n : Nat) {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {fuel steps comms anns d_stub : Nat}
    (hAudit : wrapperStubAudit U fuel steps comms anns d_stub = true)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (iterWrap U n t)) z' ∧
      fs'.length = steps * n + fs.length ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        comms * n + fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        anns * n + fs.countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net := by
  induction n with
  | zero => exact ⟨fs, z, tr, by simp, by simp, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨fs1, z1, tr1, hL1, hC1, hA1, hG1⟩ := ih
    obtain ⟨fs2, z2, tr2, hL2, hC2, hA2, hG2⟩ :=
      compareRequests_lift_commWrapper hU (iterWrap_closed hU ct n) hAudit tr1
    refine ⟨fs2, z2, tr2, ?_, ?_, ?_, hG2.trans hG1⟩
    · rw [hL2, hL1, Nat.mul_succ]; omega
    · rw [hC2, hC1, Nat.mul_succ]; omega
    · rw [hA2, hA1, Nat.mul_succ]; omega

/-! ## Section 4: `O4` Genuine Growing-`COMM` Parametric Families (`COMM(n) = 2*n, 3*n, 6*n`) -/

private theorem first_fan_prefix {o : Oracle} {fs : List Frame} {r z : RefState}
    (tr : Trace (RefFire o) fs r z) (hFan : ∃ f ∈ fs, f.action.pairing ≠ none) :
    ∃ (b : Bool) (pre : List Frame) (f : Frame) (u : RefState),
      Trace (RefFire (FixedReference.oracle b)) (pre ++ [f]) r u ∧
      f.action.pairing = some b := by
  induction tr with
  | nil => obtain ⟨_, h, _⟩ := hFan; cases h
  | @cons s f v tail _ edge _ ih =>
    cases hPair : f.action.pairing with
    | some b =>
      have hStep : RefFire (FixedReference.oracle b) s f v := by
        cases edge with
        | @fire i j a c rhs live patch =>
          have ho : o s i j = b := by
            change (actionOf a c (o s i j)).pairing = some b at hPair
            unfold actionOf at hPair
            split at hPair
            · exact Option.some.inj hPair
            · cases hPair
          have hFr : frameOf o s i j a c = frameOf (FixedReference.oracle b) s i j a c := by
            simp [frameOf, FixedReference.oracle, ho]
          rw [hFr]
          exact RefFire.fire live (by simpa [FixedReference.oracle, ho] using patch)
      exact ⟨b, [], f, v, .cons hStep .nil, hPair⟩
    | none =>
      have hFanTail : ∃ g ∈ tail, g.action.pairing ≠ none := by
        obtain ⟨g, hg, hne⟩ := hFan
        rcases List.mem_cons.mp hg with rfl | htl
        · exact False.elim (hne hPair)
        · exact ⟨g, htl, hne⟩
      obtain ⟨b, pre, g, u, trPre, hG⟩ := ih hFanTail
      exact ⟨b, f :: pre, g, u, .cons (FixedReference.switch_nonfan edge hPair (FixedReference.oracle b)) trPre, hG⟩

/-- Universal `¬ UnpairedFrontier` obstruction for ANY closed term `t` whose trace executes
    at least one fan-fan interaction (`ANN` or `COMM`). -/
theorem not_unpairedFrontier_of_any_fan_step {o : Oracle} {t : Term} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire o) fs (refInit allLAPP t) z)
    (hFan : ∃ f ∈ fs, f.action.pairing ≠ none) :
    ¬ UnpairedFrontier t := by
  intro huf
  obtain ⟨b, pre, f, rF, trPre, hfPair⟩ := first_fan_prefix tr hFan
  obtain ⟨_, all⟩ := huf.ordinary
  obtain ⟨gs, u, trU, stopU, plainU, _⟩ := all (FixedReference.oracle b)
  have wf0 : FixedReference.WF (refInit allLAPP t) := compileRoot_wellFormed allLAPP t ct
  have wfU : FixedReference.WF u := FixedReference.wellFormed_trace wf0 trU
  obtain ⟨rest, _, perm⟩ := Schedule.LabelDiamond.completePrefix (E := FixedReference.Step b)
    (FixedReference.labelDiamond b) (FixedReference.project_trace wf0 trU)
    ((FixedReference.terminal_iff wfU b).mpr ((ref_terminal_iff _ u).mpr stopU))
    (FixedReference.project_trace wf0 trPre)
  have hfIn : f.action ∈ ((pre ++ [f]).map Frame.action ++ rest) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨f, List.mem_append_right _ List.mem_cons_self, rfl⟩)
  have hfInGs : f.action ∈ gs.map Frame.action := perm.symm.subset hfIn
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hfInGs
  have hNone := plainU g hg
  rw [hEq, hfPair] at hNone
  cases hNone

/-- Canonical `FanJointWitness.Cells` encoding of a boolean decision `b`. -/
def diagWitness (b : Bool) : FanJointWitness.Cells :=
  let m : Development.Mark := ⟨[], []⟩
  fun i j => some (if b then (if i == j then [(m, m)] else []) else [(m, m)])

private theorem select_diagWitness (b : Bool) : BindingChoice.select (diagWitness b) = some b := by
  cases b <;> decide

/-- Canonical `SourceTableSemantics.Reader` directly expressing `FrontCopyFanHistory.compareRequests`. -/
def frontCopyReader : Reader := fun _ r p n xs rows =>
  xs = [] ∧ rows = diagWitness (FrontCopyFanHistory.compareRequests r p n)

private theorem trace_compareRequests_to_fires {t : Term} {fs : List Frame} {r u : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    Trace (Fires frontCopyReader t) fs r u := by
  induction tr with
  | nil => exact .nil
  | @cons s f v _ _ edge _ ih =>
    refine .cons (SourceTableSemantics.of_justified edge fun b hPair => ?_) ih
    have hEq : FrontCopyFanHistory.compareRequests s f.positiveId f.negativeId = b :=
      SourceTableReference.recorded edge hPair
    exact ⟨[], diagWitness b, ⟨rfl, by rw [hEq]⟩, select_diagWitness b⟩

private theorem reduces_trans {a b c : Term} (h1 : a.Reduces b) (h2 : b.Reduces c) : a.Reduces c := by
  induction h1 with
  | refl _ => exact h2
  | step e _ ih => exact .step e (ih h2)

private theorem reduces_app_fn {f f' a : Term} (h : f.Reduces f') : (Term.app f a).Reduces (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.fn e) ih

private theorem iterWrap_reduces {U t : Term} (hU : U.Reduces idTerm) (n : Nat) :
    (iterWrap U n t).Reduces t := by
  induction n with
  | zero => exact .refl t
  | succ n ih =>
    have h1 : (Term.app U (iterWrap U n t)).Reduces (.app idTerm (iterWrap U n t)) :=
      reduces_app_fn hU
    have h2 : Term.Beta (.app idTerm (iterWrap U n t)) (iterWrap U n t) := by
      simpa [idTerm, Term.instantiate, Term.substitute] using
        Term.Beta.contract (.var 0) (iterWrap U n t)
    exact reduces_trans h1 (.step h2 ih)

theorem iterWrap_normalFormOf {U t v : Term} (hU : U.Reduces idTerm) (nf : t.NormalFormOf v) (n : Nat) :
    (iterWrap U n t).NormalFormOf v :=
  ⟨reduces_trans (iterWrap_reduces hU n) nf.1, nf.2⟩

private def baseFanFreeAudit (t v : Term) (fuel steps comms anns : Nat) : Bool :=
  let o := fastCompare (SourceForkRequests.lookup allLAPP t)
  match runBy selHead o fuel (refInit allLAPP t) with
  | none => false
  | some s =>
    (s.past.length == steps) &&
    (s.past.countP (fun f => f.action.pairing == some false) == comms) &&
    (s.past.countP (fun f => f.action.pairing == some true) == anns) &&
    isFanFreeNet s.net &&
    (Readback.graphRoot? (graphOf s.net) == some v)

/-- **Master Growing-`COMM` Parametric `O4` + Global `O1` Theorem (`direct_growing_comm_o4`)**:
    for ANY closed `COMM`-bearing identity wrapper `U` (`comms > 0`), ANY closed base term `t`
    normalizing to `v`, and EVERY `n ≥ 1` (in particular EVERY `n ≥ 2`!):
    - `iterWrap U n t` halts `FanFree` + `NoActivePair` + `ReadsRoot v` directly under
      `FrontCopyFanHistory.compareRequests` in exact `stepsU * n + stepsT` steps with
      **`commsU * n + commsT ≥ commsU * n ≥ n` genuine `COMM` steps** and
      **`annsU * n + annsT` `ANN` steps**,
    - satisfies upstream `LampingNeededCertificate.CoversNeeded`,
    - satisfies `Explained frontCopyReader`, `FrozenHalt frontCopyReader`, `frontier frontCopyReader`,
    - satisfies `¬ UnpairedFrontier (iterWrap U n t)`,
    - AND by `compareRequests_global_schedule_independence`, **EVERY** halting
      `RefFire FrontCopyFanHistory.compareRequests` schedule on `iterWrap U n t` has the EXACT SAME
      terminal `graphOf`, action multiset, step count, `COMM` count, `ANN` count, `FanFree`, and
      `ReadsRoot v`! -/
theorem direct_growing_comm_o4
    {U t v : Term} (hU : U.Closed) (hURed : U.Reduces idTerm) (ct : t.Closed) (nf : t.NormalFormOf v)
    {fuelU stepsU commsU annsU d_stub fuelT stepsT commsT annsT : Nat}
    (hCommPos : 0 < commsU)
    (hWrapAudit : wrapperStubAudit U fuelU stepsU commsU annsU d_stub = true)
    (hBaseAudit : baseFanFreeAudit t v fuelT stepsT commsT annsT = true)
    (n : Nat) (hn : 1 ≤ n) :
    let tn := iterWrap U n t
    ∃ (ctN : tn.Closed) (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP tn) z ∧
      Explained frontCopyReader tn (refInit allLAPP tn) fs ∧
      FrozenHalt frontCopyReader tn ∧
      frontier frontCopyReader tn ∧
      fs.length = stepsU * n + stepsT ∧
      fs.countP (fun f => f.action.pairing == some false) = commsU * n + commsT ∧
      n ≤ fs.countP (fun f => f.action.pairing == some false) ∧
      fs.countP (fun f => f.action.pairing == some true) = annsU * n + annsT ∧
      FanFree z.net ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net v ∧
      LampingNeededCertificate.CoversNeeded ctN z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ UnpairedFrontier tn ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP tn) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = stepsU * n + stepsT ∧
        fs'.countP (fun f => f.action.pairing == some false) = commsU * n + commsT ∧
        FanFree z'.net ∧
        ReadsRoot z'.net v) := by
  dsimp only
  unfold baseFanFreeAudit at hBaseAudit
  dsimp only at hBaseAudit
  cases hRun : runBy selHead (fastCompare (SourceForkRequests.lookup allLAPP t)) fuelT (refInit allLAPP t) with
  | none => rw [hRun] at hBaseAudit; cases hBaseAudit
  | some s0 =>
    rw [hRun] at hBaseAudit
    simp only [Bool.and_eq_true, beq_iff_eq] at hBaseAudit
    obtain ⟨⟨⟨⟨hLen0, hComm0⟩, hAnn0⟩, hFF0⟩, hRb0⟩ := hBaseAudit
    obtain ⟨fs0, tr0, _, stop0, past0⟩ := runBy_fastCompare_sound selHead_mem selHead_none ct hRun
    have rev0 : s0.past.reverse = fs0 := by simpa using congrArg List.reverse past0
    have hfsLen0 : fs0.length = stepsT := by
      have h := congrArg List.length rev0; simp [hLen0] at h; exact h.symm
    have hfsComm0 : fs0.countP (fun f => f.action.pairing == some false) = commsT := by
      rw [← rev0, List.countP_reverse]; exact hComm0
    have hfsAnn0 : fs0.countP (fun f => f.action.pairing == some true) = annsT := by
      rw [← rev0, List.countP_reverse]; exact hAnn0
    obtain ⟨fs, z, tr, hLen, hComm, hAnn, hGr⟩ :=
      compareRequests_lift_iterWrap n hU ct hWrapAudit tr0
    rw [hfsLen0] at hLen
    rw [hfsComm0] at hComm
    rw [hfsAnn0] at hAnn
    have ctN := iterWrap_closed hU ct n
    have wf0 := reference_compiled_wellFormed ct tr0.steps
    have wfN := reference_compiled_wellFormed ctN tr.steps
    have stopN : NoActivePair nativeSignature z.net := noActivePair_of_graphOf_eq wf0 wfN hGr.symm stop0
    have ffN : FanFree z.net := fanFree_of_graphOf_eq hGr.symm (fanFree_of_isFanFreeNet hFF0)
    have readN : ReadsRoot z.net v := (Readback.graphRoot_spec (graphOf z.net) v).mpr (hGr.symm ▸ hRb0)
    have nfN : (iterWrap U n t).NormalFormOf v := iterWrap_normalFormOf hURed nf n
    have covN := coversNeeded_of_fanFree_readsRoot ctN nfN tr stopN ffN readN
    have trFires : Trace (Fires frontCopyReader (iterWrap U n t)) fs (refInit allLAPP (iterWrap U n t)) z :=
      trace_compareRequests_to_fires tr
    have hExp : Explained frontCopyReader (iterWrap U n t) (refInit allLAPP (iterWrap U n t)) fs :=
      SourceReportSchedules.explained trFires
    have hFH : FrozenHalt frontCopyReader (iterWrap U n t) :=
      (NativeFanFreeCleanup.frozen_halt_iff frontCopyReader ctN).mpr
        ⟨fs, z, trFires, NativeFanFreeCleanup.front_iff.mpr (.inr ffN)⟩
    have hFr : frontier frontCopyReader (iterWrap U n t) :=
      ⟨fs, z, trFires, NativeFanFreeCleanup.front_iff.mpr (.inr ffN)⟩
    have hCommGeN : n ≤ fs.countP (fun f => f.action.pairing == some false) := by
      rw [hComm]
      have h1 : 1 * n ≤ commsU * n := Nat.mul_le_mul_right n hCommPos
      omega
    have hHasFan : ∃ f ∈ fs, f.action.pairing ≠ none := by
      have hPos : 0 < fs.countP (fun f => f.action.pairing == some false) := by omega
      obtain ⟨f, hf, hEq⟩ := List.countP_pos_iff.mp hPos
      exact ⟨f, hf, by rw [beq_iff_eq.mp hEq]; decide⟩
    have hNotUF : ¬ UnpairedFrontier (iterWrap U n t) :=
      not_unpairedFrontier_of_any_fan_step ctN tr hHasFan
    refine ⟨ctN, fs, z, tr, hExp, hFH, hFr, hLen, hComm, hCommGeN, hAnn, ffN, stopN, readN, covN, hNotUF, ?_⟩
    intro fs' z' tr' stop'
    obtain ⟨hGr', _, hPerm', hLen', hComm', _, hFF', hRead'⟩ :=
      compareRequests_global_schedule_independence ctN tr' tr stop' stopN
    exact ⟨hGr', hPerm', hLen'.trans hLen, hComm'.trans hComm, hFF'.mpr ffN, (hRead' v).mpr readN⟩

/-! ### Kernel-Verified Wrapper & Base Audits (Pure C++ Kernel `decide +kernel`) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem commId_wrapper_audit :
    wrapperStubAudit commId 60 47 2 9 83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem selfDouble_wrapper_audit :
    wrapperStubAudit selfDouble 70 55 3 12 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem c23Id_wrapper_audit :
    wrapperStubAudit c23Id 100 89 6 20 161 = true := by decide +kernel

private theorem idTerm_base_audit : baseFanFreeAudit idTerm idTerm 10 2 0 0 = true := by decide +kernel
private theorem kTerm_base_audit : baseFanFreeAudit kTerm kTerm 10 4 0 0 = true := by decide +kernel

private theorem commId_reduces_id : commId.Reduces idTerm :=
  (Term.normalizeFor_sound (fuel := 30) (t := commId) (u := idTerm) (by decide)).1

private theorem selfDouble_reduces_id : selfDouble.Reduces idTerm :=
  (Term.normalizeFor_sound (fuel := 30) (t := selfDouble) (u := idTerm) (by decide)).1

private theorem c23Id_reduces_id : c23Id.Reduces idTerm :=
  (Term.normalizeFor_sound (fuel := 40) (t := c23Id) (u := idTerm) (by decide)).1

/-- Growing-`COMM` parametric family 1: `commIdChain n = ((C_2 C_2) I)^n I` (`2 * n` COMMs, `9 * n` ANNs). -/
def commIdChain (n : Nat) : Term := iterWrap commId n idTerm

/-- Growing-`COMM` parametric family 2: `commIdChainK n = ((C_2 C_2) I)^n K` (`2 * n` COMMs, NF `K ≠ I`). -/
def commIdChainK (n : Nat) : Term := iterWrap commId n kTerm

/-- Growing-`COMM` parametric family 3: `selfDoubleChain n = (selfApp (λf. f (f I)))^n I` (`3 * n` COMMs, `12 * n` ANNs). -/
def selfDoubleChain (n : Nat) : Term := iterWrap selfDouble n idTerm

/-- Growing-`COMM` parametric family 4: `c23IdChainK n = ((C_2 C_3) I)^n K` (`6 * n` COMMs, `20 * n` ANNs, NF `K ≠ I`). -/
def c23IdChainK (n : Nat) : Term := iterWrap c23Id n kTerm

/-- **Headline `O4` Growing-`COMM` Theorem 1 (`commIdChain_growing_comm_o4`, `∀ n ≥ 2`, `COMM(n) = 2 * n ≥ n`)**:
    For every `n ≥ 2`, `commIdChain n = ((C_2 C_2) I)^n I` executes **`2 * n` genuine `COMM` steps**
    and **`9 * n` `ANN` steps** directly under `FrontCopyFanHistory.compareRequests` (total `47 * n + 2`
    steps), halts `FanFree` + `NoActivePair` + `ReadsRoot idTerm` + upstream `CoversNeeded` +
    `Explained`/`FrozenHalt`/`frontier` + `¬ UnpairedFrontier`, AND every halting `compareRequests`
    schedule agrees identically on `graphOf`, action multiset, step count, `COMM` count, `FanFree`,
    and `ReadsRoot idTerm`! -/
theorem commIdChain_growing_comm_o4 (n : Nat) (hn : 2 ≤ n) :
    let tn := commIdChain n
    ∃ (ctN : tn.Closed) (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP tn) z ∧
      Explained frontCopyReader tn (refInit allLAPP tn) fs ∧
      FrozenHalt frontCopyReader tn ∧
      frontier frontCopyReader tn ∧
      fs.length = 47 * n + 2 ∧
      fs.countP (fun f => f.action.pairing == some false) = 2 * n ∧
      n ≤ fs.countP (fun f => f.action.pairing == some false) ∧
      fs.countP (fun f => f.action.pairing == some true) = 9 * n ∧
      FanFree z.net ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm ∧
      LampingNeededCertificate.CoversNeeded ctN z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ UnpairedFrontier tn ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP tn) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = 47 * n + 2 ∧
        fs'.countP (fun f => f.action.pairing == some false) = 2 * n ∧
        FanFree z'.net ∧
        ReadsRoot z'.net idTerm) :=
  direct_growing_comm_o4 commId_closed commId_reduces_id idTerm_closed
    ⟨.refl _, by decide⟩ (by decide) commId_wrapper_audit idTerm_base_audit n (by omega)

/-- **Headline `O4` Growing-`COMM` Theorem 2 (`commIdChainK_growing_comm_o4`, `∀ n ≥ 2`, `COMM(n) = 2 * n`, NF `K ≠ I`)**:
    Non-identity normal form `kTerm ≠ idTerm`, exact `2 * n` genuine `COMM`s, `9 * n` `ANN`s, `47 * n + 4` steps! -/
theorem commIdChainK_growing_comm_o4 (n : Nat) (hn : 2 ≤ n) :
    let tn := commIdChainK n
    kTerm ≠ idTerm ∧
    ∃ (ctN : tn.Closed) (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP tn) z ∧
      Explained frontCopyReader tn (refInit allLAPP tn) fs ∧
      FrozenHalt frontCopyReader tn ∧
      frontier frontCopyReader tn ∧
      fs.length = 47 * n + 4 ∧
      fs.countP (fun f => f.action.pairing == some false) = 2 * n ∧
      n ≤ fs.countP (fun f => f.action.pairing == some false) ∧
      fs.countP (fun f => f.action.pairing == some true) = 9 * n ∧
      FanFree z.net ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net kTerm ∧
      LampingNeededCertificate.CoversNeeded ctN z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ UnpairedFrontier tn ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP tn) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = 47 * n + 4 ∧
        fs'.countP (fun f => f.action.pairing == some false) = 2 * n ∧
        FanFree z'.net ∧
        ReadsRoot z'.net kTerm) :=
  ⟨kTerm_ne_idTerm,
   direct_growing_comm_o4 commId_closed commId_reduces_id kTerm_closed
     ⟨.refl _, by decide⟩ (by decide) commId_wrapper_audit kTerm_base_audit n (by omega)⟩

/-- **Headline `O4` Growing-`COMM` Theorem 3 (`selfDoubleChain_growing_comm_o4`, `∀ n ≥ 2`, `COMM(n) = 3 * n`)**:
    Iterated self-application `COMM`-cascade `selfDoubleChain n` with exact `3 * n` genuine `COMM`s,
    `12 * n` `ANN`s, and `55 * n + 2` steps! -/
theorem selfDoubleChain_growing_comm_o4 (n : Nat) (hn : 2 ≤ n) :
    let tn := selfDoubleChain n
    ∃ (ctN : tn.Closed) (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP tn) z ∧
      Explained frontCopyReader tn (refInit allLAPP tn) fs ∧
      FrozenHalt frontCopyReader tn ∧
      frontier frontCopyReader tn ∧
      fs.length = 55 * n + 2 ∧
      fs.countP (fun f => f.action.pairing == some false) = 3 * n ∧
      n ≤ fs.countP (fun f => f.action.pairing == some false) ∧
      fs.countP (fun f => f.action.pairing == some true) = 12 * n ∧
      FanFree z.net ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm ∧
      LampingNeededCertificate.CoversNeeded ctN z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ UnpairedFrontier tn ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP tn) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = 55 * n + 2 ∧
        fs'.countP (fun f => f.action.pairing == some false) = 3 * n ∧
        FanFree z'.net ∧
        ReadsRoot z'.net idTerm) :=
  direct_growing_comm_o4 selfDouble_closed selfDouble_reduces_id idTerm_closed
    ⟨.refl _, by decide⟩ (by decide) selfDouble_wrapper_audit idTerm_base_audit n (by omega)

/-- **Headline `O4` Growing-`COMM` Theorem 4 (`c23IdChainK_growing_comm_o4`, `∀ n ≥ 2`, `COMM(n) = 6 * n`, NF `K ≠ I`)**:
    Iterated 3-use `COMM`-cascade `c23IdChainK n = ((C_2 C_3) I)^n K` with exact **`6 * n` genuine `COMM`s**,
    **`20 * n` `ANN`s**, `89 * n + 4` steps, and non-identity normal form `kTerm ≠ idTerm`! -/
theorem c23IdChainK_growing_comm_o4 (n : Nat) (hn : 2 ≤ n) :
    let tn := c23IdChainK n
    kTerm ≠ idTerm ∧
    ∃ (ctN : tn.Closed) (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP tn) z ∧
      Explained frontCopyReader tn (refInit allLAPP tn) fs ∧
      FrozenHalt frontCopyReader tn ∧
      frontier frontCopyReader tn ∧
      fs.length = 89 * n + 4 ∧
      fs.countP (fun f => f.action.pairing == some false) = 6 * n ∧
      n ≤ fs.countP (fun f => f.action.pairing == some false) ∧
      fs.countP (fun f => f.action.pairing == some true) = 20 * n ∧
      FanFree z.net ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net kTerm ∧
      LampingNeededCertificate.CoversNeeded ctN z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ UnpairedFrontier tn ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP tn) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = 89 * n + 4 ∧
        fs'.countP (fun f => f.action.pairing == some false) = 6 * n ∧
        FanFree z'.net ∧
        ReadsRoot z'.net kTerm) :=
  ⟨kTerm_ne_idTerm,
   direct_growing_comm_o4 c23Id_closed c23Id_reduces_id kTerm_closed
     ⟨.refl _, by decide⟩ (by decide) c23Id_wrapper_audit kTerm_base_audit n (by omega)⟩

/-! ## Section 5: Source-Table `PortMap` Boundary Analysis (`LampingCommCriterion.reader`) -/

/-- Recover original lambda source address from a `TotalProducerHistory` tree. -/
def lambdaOrigin : TotalProducerHistory.Tree CompiledSiteNames.Name → Option Source.Addr
  | .input (.site p .syntax) => some p
  | .output a slot p _ =>
    if a == actionOf .lam .dupNeg false && (slot == 0 || slot == 1) then lambdaOrigin p
    else none
  | _ => none

/-- Recover compiled fork request from a bare fork or `LAM×DUP−` body-front chain. -/
def forkRequestOf (t : Term) (g : Net Tag) :
    TotalProducerHistory.Tree CompiledSiteNames.Name → Option SourceForkRequests.Request
  | .input name => ProducerForkPorts.request t g (.input name)
  | .output a slot _ n =>
    if a == actionOf .lam .dupNeg false && slot == 3 then forkRequestOf t g n
    else none

/-- Recognize arbitrary-arity `LAM×DUP−` binder (`slot = 2`) or body (`slot = 3`) fronts. -/
def multiUseFront (t : Term) (g : Net Tag) (positive : Bool) :
    TotalProducerHistory.Tree CompiledSiteNames.Name → Option (Source.Addr × SourceForkRequests.Request)
  | .output a slot p n =>
    if a == actionOf .lam .dupNeg false && slot == (if positive then 2 else 3) then do
      let obj ← lambdaOrigin p
      let q ← forkRequestOf t g n
      return (obj, q)
    else none
  | _ => none

def multiUseCandidates (s : Development.Marked) (objOrigin : Source.Addr)
    (q : SourceForkRequests.Request) (branch : Bool) : List Source.Addr :=
  let wanted := if branch then q.right else q.left
  let other := if branch then q.left else q.right
  (FiniteSourceHistory.addresses s).filter fun a =>
    match RepeatedLocalHistory.subtree s a with
    | some (.lam m _) =>
      m.origin == objOrigin &&
      wanted.any (fun u => u ∈ m.copies) &&
      !(other.any (fun u => u ∈ m.copies))
    | _ => false

def multiUseShellArm (s : Development.Marked) (positive : Bool)
    (objOrigin : Source.Addr) (q : SourceForkRequests.Request) (branch : Bool) :
    CompletePortLamping.Arm :=
  let candidates := multiUseCandidates s objOrigin q branch
  if candidates.isEmpty then none
  else if positive then some fun _ a => candidates.contains a
  else some fun v _ => candidates.any fun p => v == p ++ [Branch.body]

/-- Conservative multi-use `PortMap` extension of upstream `OmegaCommHistories.base`. -/
def multiUsePortMap : CompletePortLamping.PortMap := fun t g positive tree xs s i =>
  match multiUseFront t g positive tree with
  | some (obj, q) => multiUseShellArm s positive obj q i
  | none => OmegaCommHistories.base t g positive tree xs s i

theorem multiUsePortMap_agrees_omegaBase_outside_lamDup {t : Term} {g : Net Tag} {pol : Bool}
    {tree : TotalProducerHistory.Tree CompiledSiteNames.Name} {xs : List Source.Addr}
    {s : Development.Marked} {i : Bool}
    (hNone : multiUseFront t g pol tree = none) :
    multiUsePortMap t g pol tree xs s i = OmegaCommHistories.base t g pol tree xs s i := by
  simp [multiUsePortMap, hNone]

/-- **Universal Architectural Obstruction for `LampingCommCriterion.reader P` (`∀ P : PortMap`)**:
    Because upstream `CommRowSourceHistory.Reads.inheritRow` hardcodes
    `CommRowSourceHistory.event t g pos before = (old t g pos).bind (LampingProducerPorts.event g before)`
    independent of the supplied `PortMap` `P`, whenever a `COMM`-row child (`CommPortBindings.row p1 n1 b`)
    meets a positive producer `pos` whose `old.bind movingBinder = none` (e.g., an arity-`≥ 3` fork
    unsupported by `DynamicBinderPorts.decode` or a non-legacy positive producer), **NO `PortMap` `P`
    WHATSOEVER** can make `LampingCommCriterion.reader P` justify ANY decision `d : Bool` at that
    contact! This sharply identifies why upgrading `LampingCommCriterion.reader` to justify arbitrary
    multi-use (`≥ 3`-ary) growing-`COMM` cascades requires extending `CommRowSourceHistory.event` /
    `DynamicBinderPorts.decode` upstream (`[开放]`), not merely swapping the `PortMap` parameter `P`. -/
theorem lampingCommCriterion_all_portMaps_row_obstruction
    (P : CompletePortLamping.PortMap) {t : Term} {r : RefState} {p n : Nat}
    {pos p1 n1 : TotalProducerHistory.Tree CompiledSiteNames.Name} {b d : Bool}
    (hKey : CompleteMeetingKeys.key t r p n = some (pos, CommPortBindings.row p1 n1 b))
    (hNoBinder : (CommRowSourceHistory.old t r.initialNet pos).bind
        (LampingProducerPorts.movingBinder r.initialNet) = none) :
    ¬ Justifies (LampingCommCriterion.reader P) t r p n d := by
  intro hj
  obtain ⟨xs, w, ⟨k, hk, ⟨s, q, hReads, _⟩, _⟩, _⟩ := hj
  obtain rfl := Option.some.inj (hk.symm.trans hKey)
  obtain ⟨_, _, _, _, before, cut, _, _, _, hEv, _, _⟩ := CommRowSourceHistory.row_iff.mp hReads
  unfold CommRowSourceHistory.event LampingProducerPorts.event at hEv
  rw [← Option.bind_assoc, hNoBinder] at hEv
  cases hEv

/-- General sound bridge: any `COMM` contact (`answer = false`) witnessed on a finite source script
    `xs` under `CommHistorySearch.tables P` is unconditionally justified by
    `LampingCommCriterion.reader P` (zero `NoCross` check needed because `BindingReportSupport.comm_iff`
    confirms every anti-diagonal witness directly!). -/
theorem lampingCommCriterion_justifies_comm_of_table_witness
    {P : CompletePortLamping.PortMap} {t : Term} (ct : t.Closed)
    {fs : List Frame} {rEnd : RefState} {o : Oracle}
    (tr : Trace (RefFire o) fs (refInit allLAPP t) rEnd)
    {c : SourceHistoryJoin.Contact} (hc : c ∈ TraceSourceJoin.contacts [] fs)
    {key : CompleteMeetingKeys.Key}
    (hKey : CompleteMeetingKeys.key t c.state c.positive c.negative = some key)
    {xs : List Source.Addr} {w : FanJointWitness.Cells}
    (hwMem : w ∈ CommHistorySearch.tables P t (compileRoot allLAPP t) key xs)
    (hwSel : BindingChoice.select w = some false) :
    Justifies (LampingCommCriterion.reader P) t c.state c.positive c.negative false := by
  have hSelRaw : CompleteKeyDecisions.Selects (CommRowSourceHistory.reports P) t (compileRoot allLAPP t) key false :=
    ⟨xs, w, (CommHistorySearch.mem_tables ct).mp hwMem, hwSel⟩
  have hConf : CompleteKeyDecisions.Selects (CommHistoryCompatibility.confirmed (CommRowSourceHistory.reports P))
      t (compileRoot allLAPP t) key false :=
    BindingReportSupport.comm_iff.mpr hSelRaw
  obtain ⟨_, hPre⟩ := TraceSourceJoin.reached (.nil (s := refInit allLAPP t)) tr c hc
  have hInitEq : c.state.initialNet = compileRoot allLAPP t := RefState.initialNet_of_steps hPre
  exact (CompleteKeyDecisions.at_key hKey).mpr (hInitEq.symm ▸ hConf)

end S8S10.PortOrigin.UpstreamO1O4GlobalCommConfluence
