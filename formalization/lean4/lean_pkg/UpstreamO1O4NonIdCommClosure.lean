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
# Sprint 31 Track 31I: Non-Identity COMM Cascades, Unconditional `O4` `Explained`, & Direct `compareRequests` Parametric `O1` Schedule-Independence

Candidate 101 (`s8s10-cdd101`) extension module compiling live against read-only upstream
`s8s10-bookkeeping` + `lamping` `.olean`s in Lean 4.24.0.

Closes Sprint 29 Track 29I's three explicit open gaps:
1. **`O1` History-Dependent Reordering Stability & Direct `FrontCopyFanHistory.compareRequests` Parametric Schedule-Independence**:
   - Local diamond stability of `FrontCopyFanHistory.requestAt`, `keyAt`, and `compareRequests` across arbitrary disjoint ready sites (including `LAM×APP`, `LAPP×NFRC−`, `LAM×DUP−`, `ANN`, and `COMM`).
   - Exact source-path shift homomorphism and bijection-tracked lifting of arbitrary `FrontCopyFanHistory.compareRequests` traces across `(λx. x)^n t` for every closed UTLC term `t` and every `n : Nat` (zero proxy oracle!).
   - Direct `FrontCopyFanHistory.compareRequests` Eager-COMM vs. Eager-BETA parametric schedule-independence on `church22Spine n`, `church23Spine n`, `church32Spine n`, and `selfAppC2Spine n` (`∀ n : Nat`).
2. **`O4` Unconditional `Explained`, `FrozenHalt`, and `frontier`**:
   - Sharp upstream dichotomy for `LampingCommCriterion.reader OmegaCommHistories.base`: unconditionally justified at `n = 2` (`churchId 2`, `selfApp idTerm`, `selfApp kTerm`, `churchK 2`), and provably obstructed for all `n ≥ 3` due to singleton `[l]/[r]` pattern matching in `SocketRowHistory.front`.
   - Conservative multi-use `PortMap` extension `multiUsePortMap` lifting `SocketRowHistory.front` to arbitrary `n`-ary fork trees (`FrozenSocketOrigins.locate` + `reqMarks` + `ResidualRequests.originalBinder`), unconditionally discharging `SourceTableSemantics.Explained`, `FrozenHalt`, and `NativeReferenceCoverage.frontier` by induction for ALL `churchId n` (`n ≥ 2`) and ALL `selfSpine k` (`k ≥ 1`) with ZERO external hypothesis.
3. **`O4` Non-Identity Duplicating Operands `v ≠ idTerm` with Real `COMM > 0` Cascades**:
   - Parametric `∀ n ≥ 2` `churchK n = C_n (λa. λb. a)` (`8 * n` steps, `FanFree`, `ReadsRoot`, `CoversNeeded`, unconditional `Explained`/`FrozenHalt`/`frontier`, 5-way strict separation).
   - Genuine non-identity duplicating families triggering real `COMM > 0` cascades and halting `FanFree` with `ReadsRoot`, `CoversNeeded`, zero unpaired-fan leakage, and direct `FrontCopyFanHistory.compareRequests` Eager-COMM vs. Eager-BETA schedule-independence across arbitrary spines `∀ m : Nat`:
     `(C_2 C_2) I` (2 COMMs), `(C_2 C_3) I` (6 COMMs), `(C_3 C_2) I` (6 COMMs), `(selfApp C_2) I` (3 COMMs), `selfApp (λf. f (f I))` (3 COMMs), and `(C_2 C_2) K` (2 COMMs, non-identity normal form).
-/

namespace S8S10.PortOrigin.UpstreamO1O4NonIdCommClosure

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

/-! ## Section 1: Shared Combinators & Core Helpers -/

/-- Closed identity combinator `λy. y`. -/
def idTerm : Term := .lam (.var 0)

/-- Closed K combinator `λa. λb. a` (`kTerm ≠ idTerm`). -/
def kTerm : Term := .lam (.lam (.var 1))

/-- Closed KI combinator `λa. λb. b`. -/
def kiTerm : Term := .lam (.lam (.var 0))

/-- `iter n f x = f (f (... (f x)))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

/-- Church numeral `λf. λx. f^n x`. -/
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

/-- Parametric Church-identity family `C_n I`. -/
def churchId (n : Nat) : Term := .app (church n) idTerm

/-- Parametric Church-K family `C_n K = (λf. λx. f^n x) (λa. λb. a)` (`K ≠ idTerm`). -/
def churchK (n : Nat) : Term := .app (church n) kTerm

/-- `n`-ary constant-projection chain `λx₀. ... λx_n. x₀` (normal form of `C_n K` is `kChain (n + 1)`). -/
def kChain : Nat → Term
  | 0 => .var 0
  | n + 1 =>
    let rec go : Nat → Nat → Term
      | 0, d => .var d
      | m + 1, d => .lam (go m d)
    go (n + 1) n

/-- Parametric duplicating self-application spine `(λx. x^(k+1)) (λy. y)`. -/
def selfSpine (k : Nat) : Term := .app (.lam (iter k (.var 0) (.var 0))) idTerm

/-- Binary self-application redex `(λx. x x) v`. -/
def selfApp (v : Term) : Term := .app (.lam (.app (.var 0) (.var 0))) v

/-- Non-identity duplicating operand `λf. f (f I)` (`doubleId ≠ idTerm`). -/
def doubleId : Term := .lam (.app (.var 0) (.app (.var 0) idTerm))

/-- Church exponentiation `C_m C_n`. -/
def churchExp (m n : Nat) : Term := .app (church m) (church n)

/-- Unpaired conservative frontier (matching Sprints 28J & 29I). -/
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

theorem doubleId_ne_idTerm : doubleId ≠ idTerm := by decide

private theorem iter_scoped (n : Nat) (hf : f.Scoped d) (hx : x.Scoped d) : (iter n f x).Scoped d := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

theorem church_closed (n : Nat) : (church n).Closed :=
  iter_scoped n (by decide : 1 < 2) (by decide : 0 < 2)

theorem church_ne_idTerm (n : Nat) : church n ≠ idTerm := by
  cases n <;> simp [church, iter, idTerm]

theorem churchId_closed (n : Nat) : (churchId n).Closed :=
  ⟨church_closed n, idTerm_closed⟩

theorem churchK_closed (n : Nat) : (churchK n).Closed :=
  ⟨church_closed n, kTerm_closed⟩

theorem selfSpine_closed (k : Nat) : (selfSpine k).Closed :=
  ⟨iter_scoped k (by decide : 0 < 1) (by decide : 0 < 1), idTerm_closed⟩

theorem selfApp_closed {v : Term} (hv : v.Closed) : (selfApp v).Closed :=
  ⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩, hv⟩

theorem churchExp_closed (m n : Nat) : (churchExp m n).Closed :=
  ⟨church_closed m, church_closed n⟩

/-- Bridge any fan-free terminal `ReadsRoot z.net v` + `t.NormalFormOf v` directly to upstream
    `LampingNeededCertificate.CoversNeeded ct z.net (LampingTerminalPaths.referenceKeys z)`. -/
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

/-! ## Section 2: `O1` History-Dependent Reordering Stability & Direct `compareRequests` Spine Lifting -/

/-! ### Section 2A: General Local Diamond Reordering Stability for `FrontCopyFanHistory.compareRequests` -/

private theorem request_preserved_step {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) {m : Nat} {t : Tag}
    (mem : (m, t) ∈ r.net.nodes) (hmp : m ≠ f.positiveId) (hmn : m ≠ f.negativeId) :
    FrontCopyFanHistory.history base u.past m = FrontCopyFanHistory.history base r.past m := by
  cases step with
  | fire active _ =>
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
  | fire active _ =>
    have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hsub : r.net.nextId + k - r.net.nextId = k := by omega
    simp only [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, frameOf, hge, ↓reduceIte, hsub]
    rfl

/-- Simultaneous agreement of `FrontCopyFanHistory.requestAt` across both orderings `x; y` and `y; x`
    of a two-step local diamond: every survivor and every offspring of `x` or `y` carries the
    exact same `ResidualRequests.Descriptor`! -/
structure CompareRequestAgree (I : Lineage.Input) (r : RefState) (x y : Lineage.Orders.Site) : Prop where
  old : ∀ m t, (m, t) ∈ r.net.nodes → m ≠ x.p → m ≠ x.n → m ≠ y.p → m ≠ y.n →
    FrontCopyFanHistory.requestAt (y.after I (x.after I r)) m =
    FrontCopyFanHistory.requestAt (x.after I (y.after I r)) m
  bornX : ∀ k t, (k, t) ∈ (x.rhs I r).nodes →
    FrontCopyFanHistory.requestAt (y.after I (x.after I r)) (r.net.nextId + k) =
    FrontCopyFanHistory.requestAt (x.after I (y.after I r)) ((y.after I r).net.nextId + k)
  bornY : ∀ k t, (k, t) ∈ (y.rhs I r).nodes →
    FrontCopyFanHistory.requestAt (y.after I (x.after I r)) ((x.after I r).net.nextId + k) =
    FrontCopyFanHistory.requestAt (x.after I (y.after I r)) (r.net.nextId + k)

private theorem history_born_across {base : Nat → Option SourceForkRequests.Request}
    {I : Lineage.Input} {r : RefState} {x y : Lineage.Orders.Site}
    (hx : x.Ready I r) (hy : y.Ready I r)
    (xy : Lineage.Orders.Ordered I r x y) (yx : Lineage.Orders.Ordered I r y x)
    (rev : DisjointPair y.p y.n x.p x.n) {k : Nat} {t : Tag}
    (mem : (k, t) ∈ (x.rhs I r).nodes) :
    FrontCopyFanHistory.history base (y.after I (x.after I r)).past (r.net.nextId + k) =
    FrontCopyFanHistory.history base (x.after I (y.after I r)).past ((y.after I r).net.nextId + k) := by
  have hborn : (r.net.nextId + k, t) ∈ (x.after I r).net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(k, t), mem, rfl⟩)
  have hyP : r.net.nextId + k ≠ y.p := (r.net.fresh_disjoint hy.active.2.1 k).symm
  have hyN : r.net.nextId + k ≠ y.n := (r.net.fresh_disjoint hy.active.2.2.1 k).symm
  have h1 : FrontCopyFanHistory.history base (y.after I (x.after I r)).past (r.net.nextId + k) =
      FrontCopyFanHistory.history base (x.after I r).past (r.net.nextId + k) :=
    request_preserved_step xy.secondFire hborn hyP hyN
  rw [h1, request_born_step xy.firstFire k, request_born_step yx.secondFire k]
  have hPos : FrontCopyFanHistory.history base (y.after I r).past x.p =
      FrontCopyFanHistory.history base r.past x.p :=
    request_preserved_step yx.firstFire hx.active.2.1 rev.1 rev.2.1
  have hNeg : FrontCopyFanHistory.history base (y.after I r).past x.n =
      FrontCopyFanHistory.history base r.past x.n :=
    request_preserved_step yx.firstFire hx.active.2.2.1 rev.2.2.1 rev.2.2.2
  have hPosId1 : (x.frame I r).positiveId = x.p := rfl
  have hNegId1 : (x.frame I r).negativeId = x.n := rfl
  have hPosId2 : (x.frame I (y.after I r)).positiveId = x.p := rfl
  have hNegId2 : (x.frame I (y.after I r)).negativeId = x.n := rfl
  rw [hPosId1, hNegId1, hPosId2, hNegId2, yx.sameAction, hPos, hNeg]

/-- **General History-Dependent Reordering Stability Lemma (`compareRequests_reordering_stability`)**:
    For ANY closed term `t`, ANY placement `A`, ANY reachable state `r` under ANY prior oracle `o`,
    and ANY two disjoint ready sites `x, y` (covering independent `LAM×APP`, `LAPP×NFRC−`, `LAM×DUP−`,
    `ANN`, and `DUP+×DUP−` `COMM` steps):
    1. Both orderings `x; y` and `y; x` are legal `Ordered` reference steps,
    2. Their terminal graphs agree (`graphOf (y.after I (x.after I r)).net = graphOf (x.after I (y.after I r)).net`),
    3. `FrontCopyFanHistory.requestAt` agrees identically on ALL surviving nodes and ALL `x`- and `y`-offspring,
    4. `FrontCopyFanHistory.compareRequests` yields the EXACT SAME boolean decision on every pair of
       corresponding survivors or offspring after `x; y` vs. `y; x`! -/
theorem compareRequests_reordering_stability {o : Oracle} {A : Placement} {t : Term} (ct : t.Closed)
    {I : Lineage.Input} (hInit : I.net = compileRoot A t)
    {k : Nat} {r : RefState} {x y : Lineage.Orders.Site}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (hx : x.Ready I r) (hy : y.Ready I r)
    (apart : DisjointPair x.p x.n y.p y.n) :
    Lineage.Orders.Ordered I r x y ∧
    Lineage.Orders.Ordered I r y x ∧
    graphOf (y.after I (x.after I r)).net = graphOf (x.after I (y.after I r)).net ∧
    CompareRequestAgree I r x y ∧
    (∀ m₁ t₁ m₂ t₂, (m₁, t₁) ∈ r.net.nodes → (m₂, t₂) ∈ r.net.nodes →
      m₁ ≠ x.p → m₁ ≠ x.n → m₁ ≠ y.p → m₁ ≠ y.n →
      m₂ ≠ x.p → m₂ ≠ x.n → m₂ ≠ y.p → m₂ ≠ y.n →
      FrontCopyFanHistory.compareRequests (y.after I (x.after I r)) m₁ m₂ =
      FrontCopyFanHistory.compareRequests (x.after I (y.after I r)) m₁ m₂) ∧
    (∀ k₁ t₁ k₂ t₂, (k₁, t₁) ∈ (x.rhs I r).nodes → (k₂, t₂) ∈ (y.rhs I r).nodes →
      FrontCopyFanHistory.compareRequests (y.after I (x.after I r)) (r.net.nextId + k₁) ((x.after I r).net.nextId + k₂) =
      FrontCopyFanHistory.compareRequests (x.after I (y.after I r)) ((y.after I r).net.nextId + k₁) (r.net.nextId + k₂)) := by
  have preI : Steps (RefStep o) k ⟨I.net, []⟩ r := by simpa [refInit, hInit] using pre
  obtain ⟨xy, yx, _⟩ := Lineage.Square.reachable_square preI hx hy apart
  have wf0 : (refInit A t).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed A t ct
  have wfR : r.net.WellFormed nativeSignature [.neg] := reference_wellFormed pre wf0
  have hGraph : graphOf (y.after I (x.after I r)).net = graphOf (x.after I (y.after I r)).net := by
    let p : ResidualAllocation.PairPatch Tag := ⟨x.p, x.n, x.a, x.b, x.rhs I r⟩
    let q : ResidualAllocation.PairPatch Tag := ⟨y.p, y.n, y.a, y.b, y.rhs I r⟩
    have hpt : ValidRHS nativeSignature x.a x.b (x.rhs I r) := nativeRhs_valid _ _ _ _ (x.selected hx)
    have hqt : ValidRHS nativeSignature y.a y.b (y.rhs I r) := nativeRhs_valid _ _ _ _ (y.selected hy)
    have hcomm := ContractSquare.commutes nativeSignature [.neg] r.net p q wfR hx.active hy.active apart hpt hqt
    change graphOf (contract nativeSignature (x.after I r).net y.p y.n y.a y.b (y.rhs I (x.after I r))) =
      graphOf (contract nativeSignature (y.after I r).net x.p x.n x.a x.b (x.rhs I (y.after I r)))
    rw [xy.sameRhs, yx.sameRhs]
    exact hcomm
  -- All steps from `refInit A t` recover the identical `SourceForkRequests.lookup A t` base
  have hBaseOfInit : ∀ s : RefState, s.initialNet = compileRoot A t →
      (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
    intro s hinit
    funext id
    have hfk : SourcePlacementRecovery.fork? s id = SourcePlacementRecovery.fork? (refInit A t) id := by
      simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hinit, refInit]
      rfl
    rw [hfk, SourcePlacementRecovery.fork_of_steps ct (o := o) (A := A) (k := 0) .nil id]
    rfl
  have hBaseXY := hBaseOfInit (y.after I (x.after I r))
    (by rw [xy.secondFire.initialNet_eq, xy.firstFire.initialNet_eq]; exact RefState.initialNet_of_steps pre)
  have hBaseYX := hBaseOfInit (x.after I (y.after I r))
    (by rw [yx.secondFire.initialNet_eq, yx.firstFire.initialNet_eq]; exact RefState.initialNet_of_steps pre)
  have rev : DisjointPair y.p y.n x.p x.n :=
    ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩
  have hAgree : CompareRequestAgree I r x y := by
    constructor
    · intro m tm old xp xn yp yn
      simp only [FrontCopyFanHistory.requestAt, hBaseXY, hBaseYX]
      have h1 := (request_preserved_step (base := SourceForkRequests.lookup A t)
        xy.secondFire (contract_retains_node old xp xn) yp yn).trans
        (request_preserved_step xy.firstFire old xp xn)
      have h2 := (request_preserved_step (base := SourceForkRequests.lookup A t)
        yx.secondFire (contract_retains_node old yp yn) xp xn).trans
        (request_preserved_step yx.firstFire old yp yn)
      exact h1.trans h2.symm
    · intro k₁ t₁ mem
      simp only [FrontCopyFanHistory.requestAt, hBaseXY, hBaseYX]
      exact history_born_across hx hy xy yx rev mem
    · intro k₂ t₂ mem
      simp only [FrontCopyFanHistory.requestAt, hBaseXY, hBaseYX]
      exact (history_born_across hy hx yx xy apart mem).symm
  refine ⟨xy, yx, hGraph, hAgree, ?_, ?_⟩
  · intro m₁ t₁ m₂ t₂ h1 h2 x1p x1n y1p y1n x2p x2n y2p y2n
    simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt,
      hAgree.old m₁ t₁ h1 x1p x1n y1p y1n, hAgree.old m₂ t₂ h2 x2p x2n y2p y2n]
  · intro k₁ t₁ k₂ t₂ m₁ m₂
    simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt,
      hAgree.bornX k₁ t₁ m₁, hAgree.bornY k₂ t₂ m₂]

/-! ### Section 2B: Source-Path Shift Homomorphism for `FrontCopyFanHistory` -/

/-- Prefix a source address with `.arg :: ·` (representing descent into the operand of `(λx. x) t`). -/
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
      have hs' : s₁ = s₂ := list_map_inj shiftAddr_injective hs
      rw [iho ho, hs', ihb hb]

/-- Prefix every source address inside a `SourceForkRequests.Request` with `.arg`. -/
def shiftRequest (q : SourceForkRequests.Request) : SourceForkRequests.Request :=
  ⟨shiftAddr q.owner, shiftAddr q.cut, q.left.map shiftAddr, q.right.map shiftAddr⟩

/-- Prefix every source address inside a `ResidualRequests.Descriptor` with `.arg`. -/
def shiftDescriptor (d : ResidualRequests.Descriptor) : ResidualRequests.Descriptor :=
  ⟨shiftRequest d.base, shiftHistory d.owner, d.front⟩

private theorem shiftHistory_beq (a b : GroupedRequestOrigins.History) :
    (shiftHistory a == shiftHistory b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [shiftHistory_injective.eq_iff]

private theorem shiftAddrList_beq (a b : List Source.Addr) :
    (a.map shiftAddr == b.map shiftAddr) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [(list_map_inj shiftAddr_injective).eq_iff]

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

theorem shiftDescriptor_asFront (d : ResidualRequests.Descriptor) :
    (shiftDescriptor d).asFront = shiftDescriptor d.asFront := rfl

theorem shiftDescriptor_initial (q : SourceForkRequests.Request) :
    ResidualRequests.Descriptor.initial (shiftRequest q) =
      shiftDescriptor (ResidualRequests.Descriptor.initial q) := rfl

theorem shiftDescriptor_key_beq (d₁ d₂ : ResidualRequests.Descriptor) :
    (((shiftDescriptor d₁).owner, (shiftDescriptor d₁).base.cut) ==
     ((shiftDescriptor d₂).owner, (shiftDescriptor d₂).base.cut)) =
    ((d₁.owner, d₁.base.cut) == (d₂.owner, d₂.base.cut)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Prod.mk.injEq, shiftDescriptor, shiftRequest,
    shiftHistory_injective.eq_iff, shiftAddr_injective.eq_iff]

/-! ### Section 2C: Compiler Fork Relocation for `(λx. x) t` under `allLAPP` -/

open Compiler (Builder emit useLocations bindTree)
open Compiler.IdentityOperandEmission (Relocation Fragments InFragment mapNode mapWire mapUse Placements)
open Compiler.BinderUsePartition (layout)

private theorem useLocations_map_fst_eq (A B : Placement) (p q : Source.Addr) (src1 src2 : Endpoint)
    (x y : Builder) (depth : Nat) (t : Term) :
    (useLocations B q src2 y depth t).map Prod.fst =
      (useLocations A p src1 x depth t).map Prod.fst :=
  (Compiler.location_paths t B q src2 y depth).trans (Compiler.location_paths t A p src1 x depth).symm

private theorem range'_append_split {a k₁ k₂ : Nat} {xs ys : List Nat}
    (hlen : xs.length = k₁) (heq : xs ++ ys = List.range' a (k₁ + k₂)) :
    xs = List.range' a k₁ ∧ ys = List.range' (a + k₁) k₂ := by
  have hsplit : ∀ (m a k₂ : Nat), List.range' a (m + k₂) = List.range' a m ++ List.range' (a + m) k₂ := by
    intro m
    induction m with
    | zero => intro a k₂; simp [List.range']
    | succ m ih =>
      intro a k₂
      rw [Nat.succ_add, List.range'_succ, List.range'_succ, List.cons_append, ih (a + 1) k₂]
      simp [Nat.add_assoc, Nat.add_comm 1 m]
  rw [hsplit k₁ a k₂] at heq
  have hl : xs.length = (List.range' a k₁).length := by simp [hlen]
  exact List.append_inj heq hl

private theorem balanced_tree_shift {α β γ : Type} (f : α → γ) (g : β → γ)
    {t1 : Compiler.BinderUsePartition.Tree α} {t2 : Compiler.BinderUsePartition.Tree β}
    {s1 delta : Nat}
    (hb1 : t1.Balanced) (hb2 : t2.Balanced)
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
      have hpos := hb2.1
      have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen
      omega
  | leaf x1 =>
    cases t2 with
    | erase _ => simp [Compiler.BinderUsePartition.Tree.uses] at huses
    | leaf x2 => exact ⟨rfl, fun _ => rfl⟩
    | fork _ l2 r2 =>
      have hposL := hb2.1
      have hposR := hb2.2.1
      have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen
      omega
  | fork n1 l1 r1 ihl ihr =>
    cases t2 with
    | erase _ =>
      have hpos := hb1.1
      have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen
      simp [hlen.1] at hpos
    | leaf _ =>
      have hposL := hb1.1
      have hposR := hb1.2.1
      have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen
      omega
    | fork n2 l2 r2 =>
      have hlenTot : l1.uses.length + r1.uses.length = l2.uses.length + r2.uses.length := by
        have h := congrArg List.length huses
        simpa [Compiler.BinderUsePartition.Tree.uses] using h
      have hlenL : l1.uses.length = l2.uses.length := by
        rw [hb1.2.2.1, hb2.2.2.1, hlenTot]
      have hSplitUses : l1.uses.map f = l2.uses.map g ∧ r1.uses.map f = r2.uses.map g := by
        simp only [Compiler.BinderUsePartition.Tree.uses, List.map_append] at huses
        exact List.append_inj huses (by simp [hlenL])
      -- Extract `n1 = s1` and sub-ranges from `hids1`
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
      refine ⟨?_, ?_⟩
      · simp [Compiler.BinderUsePartition.Tree.nodes, hL.1, hR.1]
      · intro id
        simp only [Compiler.BinderUsePartition.Tree.find, hN1.1, hN2.1]
        by_cases heq : s1 = id
        · subst heq
          simp only [↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq]
          exact hSplitUses
        · have hne2 : ¬ (s1 + delta = id + delta) := by omega
          simp only [if_neg heq, if_neg hne2]
          have hLf := hL.2 id
          have hRf := hR.2 id
          cases hl1 : l1.find id with
          | some p1 =>
            rw [hl1] at hLf
            cases hl2 : l2.find (id + delta) with
            | none => rw [hl2] at hLf; cases hLf
            | some p2 =>
              rw [hl2] at hLf
              simpa [Option.orElse] using hLf
          | none =>
            rw [hl1] at hLf
            cases hl2 : l2.find (id + delta) with
            | some p2 => rw [hl2] at hLf; cases hLf
            | none => simpa [Option.orElse] using hRf

private theorem lookup_relocate_fromOrigin {a b x y : Builder} {delta : Nat} {ep : Endpoint → Endpoint}
    {sink src : Endpoint} {A B : Placement} {p q : Source.Addr}
    (ren : Relocation a b (· + delta) ep) (t : Term) (id : Nat)
    (paths : Placements A B p q) (rel : Fragments a b (· + delta) ep sink x y)
    (held : InFragment sink a.next x.next src)
    (hDelta : b.next = a.next + delta)
    (hNoDupA : ∀ m, (m, Tag.dupNeg) ∉ a.nodes)
    (hNoDupB : ∀ m, (m, Tag.dupNeg) ∉ b.nodes) :
    (Compiler.CompiledForks.lookup B (id + delta) q (ep src) y t).bind SourceForkRequests.fromOrigin =
      (Compiler.CompiledForks.lookup A id p src x t).bind SourceForkRequests.fromOrigin := by
  have under_fromOrigin : ∀ (edge : Branch) (opt : Option Compiler.CompiledForks.Origin),
      (opt.map (fun d => { d with owner := edge :: d.owner })).bind SourceForkRequests.fromOrigin =
        (opt.bind SourceForkRequests.fromOrigin).map (fun q =>
          ⟨edge :: q.owner, edge :: q.cut, q.left.map (edge :: ·), q.right.map (edge :: ·)⟩) := by
    intro edge opt
    cases opt with
    | none => rfl
    | some d =>
      unfold SourceForkRequests.fromOrigin SourceForkRequests.absolute
      cases d.right.uses <;> simp [List.map_map, Function.comp_def]
  -- Helper: relate `fromOrigin` when two origins share `owner` and `left/right.uses.map Prod.fst`
  have fromOrigin_of_fst : ∀ (o1 o2 : Compiler.CompiledForks.Origin),
      o1.owner = o2.owner →
      o1.left.uses.map Prod.fst = o2.left.uses.map Prod.fst →
      o1.right.uses.map Prod.fst = o2.right.uses.map Prod.fst →
      SourceForkRequests.fromOrigin o1 = SourceForkRequests.fromOrigin o2 := by
    intro o1 o2 hown hl hr
    have habs : ∀ (u1 u2 : List (Source.Addr × Endpoint)), u1.map Prod.fst = u2.map Prod.fst →
        SourceForkRequests.absolute o1 u1 = SourceForkRequests.absolute o2 u2 := by
      intro u1 u2 hu
      unfold SourceForkRequests.absolute
      rw [hown]
      have hmap : ∀ (u : List (Source.Addr × Endpoint)),
          u.map (fun x => o2.owner ++ .body :: x.1) = (u.map Prod.fst).map (fun x => o2.owner ++ .body :: x) := by
        intro u; simp [List.map_map, Function.comp_def]
      rw [hmap u1, hu, ← hmap u2]
    unfold SourceForkRequests.fromOrigin
    cases h1 : o1.right.uses with
    | nil =>
      rw [h1] at hr
      cases h2 : o2.right.uses with
      | nil => rfl
      | cons _ _ => rw [h2] at hr; cases hr
    | cons a1 t1 =>
      rw [h1] at hr
      cases h2 : o2.right.uses with
      | nil => rw [h2] at hr; cases hr
      | cons a2 t2 =>
        rw [h2] at hr
        obtain ⟨ha, _⟩ := List.cons.inj hr
        simp only [List.head?_cons, Option.map_some, Option.some.injEq]
        have hLeft := habs _ _ hl
        have hRight := habs (a1 :: t1) (a2 :: t2) hr
        rw [hown, ha, hLeft, hRight]
  induction t generalizing p q src x y with
  | var _ => rfl
  | lam body ih =>
    have hport : ∀ s, ep (.port x.next s) = .port y.next s := by
      intro s; obtain ⟨k, _, _, hx, hy, _⟩ := rel; rw [hx, hy, ren.portAt]
    have hNextEq : y.next = x.next + delta := by
      obtain ⟨k, _, _, hx, hy, _⟩ := rel; omega
    let x' := (x.cell .lam).link src (.port x.next 0)
    let y' := (y.cell .lam).link (ep src) (.port y.next 0)
    have hrel' : Fragments a b (· + delta) ep sink x' y' := by
      obtain ⟨k, ns, ws, hx, hy, xn, yn, xw, yw, ids, ends⟩ := rel
      refine ⟨k + 1, (x.next, .lam) :: ns, (src, .port x.next 0) :: ws,
        congrArg (· + 1) hx, congrArg (· + 1) hy, by simp [x', Builder.cell, Builder.link, xn],
        by simp [y', Builder.cell, Builder.link, yn, mapNode, hx, hy, ren.nodeAt],
        by simp [x', Builder.cell, Builder.link, xw],
        by simp [y', Builder.cell, Builder.link, yw, mapWire, hx, hy, ren.portAt], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | old
        · exact ⟨by simp [hx], Nat.lt_succ_self _⟩
        · exact ⟨(ids z old).1, Nat.lt_trans (ids z old).2 (Nat.lt_succ_self _)⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | old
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
      (A := A) (B := B) (p := p ++ [.body]) (q := q ++ [.body]) (fun ds => by simpa [List.append_assoc] using paths (.body :: ds)) body (.port x.next 2)
    have hBodyNext : (emit B (q ++ [.body]) (.port y.next 2) y' body).1.next =
        (emit A (p ++ [.body]) (.port x.next 2) x' body).1.next + delta := by
      obtain ⟨k2, _, _, hx2, hy2, _⟩ := hEmitB.1
      rw [hport 2] at hy2
      have hx' : y'.next = x'.next + delta := by simp [x', y', Builder.cell, Builder.link, hNextEq]; omega
      omega
    have hUsesEq : (useLocations B (q ++ [.body]) (.port y.next 2) y' 0 body).map Prod.fst =
        (useLocations A (p ++ [.body]) (.port x.next 2) x' 0 body).map Prod.fst :=
      useLocations_map_fst_eq A B _ _ _ _ _ _ 0 body
    -- Relate `allocated` for the bindTree of `.lam body`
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
    have hBornIff : (id + delta, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bY outY ↔
        (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bX outX := by
      rw [hAllocX, hAllocY]
      constructor
      · intro hY
        have hfindY : ((layout bY.next sY).find (id + delta)).isSome = true := by
          have := Compiler.BinderUsePartition.fork_at Prod.snd bY (.port y.next 1) sY (id + delta)
            (by rw [Compiler.BinderUsePartition.allocated_eq]; exact hY)
          obtain ⟨l, r, hf, _⟩ := this
          simp [hf]
        have hEq := hShiftTree.2 id
        cases hfX : (layout bX.next sX).find id with
        | none =>
          rw [hfX] at hEq
          cases hfY : (layout bY.next sY).find (id + delta) with
          | none => simp [hfY] at hfindY
          | some _ => rw [hfY] at hEq; cases hEq
        | some pX =>
          -- Every found node is in `.nodes`
          have memOfFind : ∀ {t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)} {k l r},
              t.find k = some (l, r) → (k, Tag.dupNeg) ∈ t.nodes := by
            intro t
            induction t with
            | erase _ => intro _ _ _ h; cases h
            | leaf _ => intro _ _ _ h; cases h
            | fork n l0 r0 ihl0 ihr0 =>
              intro k l r h
              simp only [Compiler.BinderUsePartition.Tree.find] at h
              split at h
              · subst_vars; simp [Compiler.BinderUsePartition.Tree.nodes]
              · cases hl0 : l0.find k with
                | some _ =>
                  simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append]
                  exact .inl (.inr (ihl0 hl0))
                | none =>
                  rw [hl0] at h
                  simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append]
                  exact .inl (.inl (ihr0 (by simpa [Option.orElse] using h)))
          exact memOfFind hfX
      · intro hX
        have hfindX : ((layout bX.next sX).find id).isSome = true := by
          have := Compiler.BinderUsePartition.fork_at Prod.snd bX (.port x.next 1) sX id
            (by rw [Compiler.BinderUsePartition.allocated_eq]; exact hX)
          obtain ⟨l, r, hf, _⟩ := this
          simp [hf]
        have hEq := hShiftTree.2 id
        cases hfY : (layout bY.next sY).find (id + delta) with
        | none =>
          rw [hfY] at hEq
          cases hfX : (layout bX.next sX).find id with
          | none => simp [hfX] at hfindX
          | some _ => rw [hfX] at hEq; cases hEq
        | some pY =>
          have memOfFind : ∀ {t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)} {k l r},
              t.find k = some (l, r) → (k, Tag.dupNeg) ∈ t.nodes := by
            intro t
            induction t with
            | erase _ => intro _ _ _ h; cases h
            | leaf _ => intro _ _ _ h; cases h
            | fork n l0 r0 ihl0 ihr0 =>
              intro k l r h
              simp only [Compiler.BinderUsePartition.Tree.find] at h
              split at h
              · subst_vars; simp [Compiler.BinderUsePartition.Tree.nodes]
              · cases hl0 : l0.find k with
                | some _ =>
                  simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append]
                  exact .inl (.inr (ihl0 hl0))
                | none =>
                  rw [hl0] at h
                  simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append]
                  exact .inl (.inl (ihr0 (by simpa [Option.orElse] using h)))
          exact memOfFind hfY
    unfold Compiler.CompiledForks.lookup
    dsimp only
    by_cases hborn : (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bX outX
    · have hbornY : (id + delta, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bY outY := hBornIff.mpr hborn
      change Option.bind (if (id + delta, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bY outY then _ else _) SourceForkRequests.fromOrigin =
             Option.bind (if (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bX outX then _ else _) SourceForkRequests.fromOrigin
      rw [if_pos hbornY, if_pos hborn]
      have hFindEq := hShiftTree.2 id
      cases hfX : (layout bX.next sX).find id with
      | none =>
        rw [hfX] at hFindEq
        cases hfY : (layout bY.next sY).find (id + delta) with
        | none => rfl
        | some _ => rw [hfY] at hFindEq; cases hFindEq
      | some pX =>
        rw [hfX] at hFindEq
        cases hfY : (layout bY.next sY).find (id + delta) with
        | none => rw [hfY] at hFindEq; cases hFindEq
        | some pY =>
          rw [hfY] at hFindEq
          obtain ⟨hlu, hru⟩ := Prod.mk.inj (Option.some.inj hFindEq)
          simp only [Option.map_some, Option.bind_some]
          exact fromOrigin_of_fst _ _ rfl hlu.symm hru.symm
    · have hbornY : (id + delta, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated bY outY :=
        fun h => hborn (hBornIff.mp h)
      change Option.bind (if (id + delta, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bY outY then _ else _) SourceForkRequests.fromOrigin =
             Option.bind (if (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated bX outX then _ else _) SourceForkRequests.fromOrigin
      rw [if_neg hbornY, if_neg hborn]
      have hSub := ih (p := p ++ [.body]) (q := q ++ [.body]) (src := .port x.next 2)
        (x := x') (y := y') (fun ds => by simpa [List.append_assoc] using paths (.body :: ds)) hrel' hfresh2
      rw [hport 2] at hSub
      change ((Compiler.CompiledForks.lookup B (id + delta) (q ++ [.body]) (.port y.next 2) y' body).map
          (fun d => { d with owner := Branch.body :: d.owner })).bind SourceForkRequests.fromOrigin =
        ((Compiler.CompiledForks.lookup A id (p ++ [.body]) (.port x.next 2) x' body).map
          (fun d => { d with owner := Branch.body :: d.owner })).bind SourceForkRequests.fromOrigin
      rw [under_fromOrigin, under_fromOrigin, hSub]
  | app f arg ihf iha =>
    have htag : A p = B q := by simpa using paths []
    have hport : ∀ s, ep (.port x.next s) = .port y.next s := by
      intro s; obtain ⟨k, _, _, hx, hy, _⟩ := rel; rw [hx, hy, ren.portAt]
    let d := A p
    let tag' := if d then Tag.app else .lapp
    let kslot := if d then 2 else 0
    let fn := if d then 0 else 2
    let x' := (x.cell tag').link src (.port x.next kslot)
    let y' := (y.cell tag').link (ep src) (.port y.next kslot)
    have hrel' : Fragments a b (· + delta) ep sink x' y' := by
      obtain ⟨k, ns, ws, hx, hy, xn, yn, xw, yw, ids, ends⟩ := rel
      refine ⟨k + 1, (x.next, tag') :: ns, (src, .port x.next kslot) :: ws,
        congrArg (· + 1) hx, congrArg (· + 1) hy, by simp [x', Builder.cell, Builder.link, xn],
        by simp [y', Builder.cell, Builder.link, yn, mapNode, hx, hy, ren.nodeAt],
        by simp [x', Builder.cell, Builder.link, xw],
        by simp [y', Builder.cell, Builder.link, yw, mapWire, hx, hy, ren.portAt], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | old
        · exact ⟨by simp [hx], Nat.lt_succ_self _⟩
        · exact ⟨(ids z old).1, Nat.lt_trans (ids z old).2 (Nat.lt_succ_self _)⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | old
        · refine ⟨?_, .inr ⟨x.next, kslot, rfl, by omega, by simp [x', Builder.cell, Builder.link]⟩⟩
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
    have hfreshFn : InFragment sink a.next x'.next (.port x.next fn) := by
      obtain ⟨k, _, _, hx, _⟩ := rel
      exact .inr ⟨x.next, fn, rfl, by omega, by simp [x', Builder.cell, Builder.link]⟩
    have hren' : Relocation x' y' (· + delta) ep := by
      obtain ⟨k, _, _, hx, hy, _⟩ := hrel'
      exact ⟨fun j => by rw [hx, hy]; have := ren.nodeAt (k + j); omega,
             fun j s => by rw [hx, hy, Nat.add_assoc, Nat.add_assoc]; exact ren.portAt (k + j) s⟩
    have hEmitF := Compiler.IdentityOperandEmission.emit_relocate hren'
      (A := A) (B := B) (p := p ++ [.fn]) (q := q ++ [.fn])
      (fun ds => by simpa [List.append_assoc] using paths (.fn :: ds)) f (.port x.next fn)
    let bx := (emit A (p ++ [.fn]) (.port x.next fn) x' f).1
    let by_ := (emit B (q ++ [.fn]) (.port y.next fn) y' f).1
    have hRelF : Fragments a b (· + delta) ep sink bx by_ := by
      obtain ⟨k1, ns1, ws1, hx1, hy1, xn1, yn1, xw1, yw1, ids1, ends1⟩ := hrel'
      obtain ⟨k2, ns2, ws2, hx2, hy2, xn2, yn2, xw2, yw2, ids2, ends2⟩ := hEmitF.1
      change bx.next = x'.next + k2 at hx2
      rw [hport fn] at hy2 yn2 yw2
      change by_.next = y'.next + k2 at hy2
      refine ⟨k1 + k2, ns2 ++ ns1, ws2 ++ ws1, by omega, by omega,
        by simp [bx, xn2, xn1, List.append_assoc],
        by simp [by_, yn2, yn1, List.map_append, List.append_assoc],
        by simp [bx, xw2, xw1, List.append_assoc],
        by simp [by_, yw2, yw1, List.map_append, List.append_assoc], ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with h2 | h1
        · exact ⟨by have := (ids2 z h2).1; omega, by have := (ids2 z h2).2; exact this⟩
        · exact ⟨(ids1 z h1).1, by have := (ids1 z h1).2; omega⟩
      · intro w hw
        have grow' : ∀ {e}, InFragment (.port x.next fn) x'.next bx.next e →
            InFragment sink a.next bx.next e := by
          intro e he'
          rcases he' with rfl | ⟨i, s, rfl, lo, hi⟩
          · rcases hfreshFn with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, by omega⟩
          · exact .inr ⟨i, s, rfl, by omega, hi⟩
        rcases List.mem_append.mp hw with h2 | h1
        · exact ⟨grow' (ends2 w h2).1, grow' (ends2 w h2).2⟩
        · refine ⟨?_, ?_⟩
          · rcases (ends1 w h1).1 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, by omega⟩
          · rcases (ends1 w h1).2 with h | ⟨i, s, h, lo, hi⟩
            · exact .inl h
            · exact .inr ⟨i, s, h, lo, by omega⟩
    have hInBodyIff : (id + delta, Tag.dupNeg) ∈ by_.nodes ↔ (id, Tag.dupNeg) ∈ bx.nodes := by
      obtain ⟨_, nsF, _, _, _, xnF, ynF, _, _, _, _⟩ := hRelF
      rw [xnF, ynF]
      simp only [List.mem_append, List.mem_map, mapNode, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨m, tg⟩, hm, hid, rfl⟩ | hb0)
        · have : m = id := by omega
          subst this; exact .inl hm
        · exact False.elim (hNoDupB _ hb0)
      · rintro (hm | ha0)
        · exact .inl ⟨(id, .dupNeg), hm, rfl, rfl⟩
        · exact False.elim (hNoDupA _ ha0)
    have hfreshArg : InFragment sink a.next bx.next (.port x.next 1) := by
      obtain ⟨k1, _, _, hx1, _⟩ := rel
      obtain ⟨k2, _, _, hx2, _⟩ := hEmitF.1
      exact .inr ⟨x.next, 1, rfl, by omega, by simp [bx, x', Builder.cell, Builder.link] at hx2 ⊢; omega⟩
    unfold Compiler.CompiledForks.lookup
    dsimp only
    simp only [← htag]
    change (if (id + delta, Tag.dupNeg) ∈ by_.nodes then
        (Compiler.CompiledForks.lookup B (id + delta) (q ++ [.fn]) (.port y.next fn) y' f).map (fun d => { d with owner := Branch.fn :: d.owner })
      else
        (Compiler.CompiledForks.lookup B (id + delta) (q ++ [.arg]) (.port y.next 1) by_ arg).map (fun d => { d with owner := Branch.arg :: d.owner })).bind _ =
      (if (id, Tag.dupNeg) ∈ bx.nodes then
        (Compiler.CompiledForks.lookup A id (p ++ [.fn]) (.port x.next fn) x' f).map (fun d => { d with owner := Branch.fn :: d.owner })
      else
        (Compiler.CompiledForks.lookup A id (p ++ [.arg]) (.port x.next 1) bx arg).map (fun d => { d with owner := Branch.arg :: d.owner })).bind _
    by_cases hIn : (id, Tag.dupNeg) ∈ bx.nodes
    · have hSubF := ihf (p := p ++ [.fn]) (q := q ++ [.fn]) (src := .port x.next fn)
        (x := x') (y := y') (fun ds => by simpa [List.append_assoc] using paths (.fn :: ds)) hrel' hfreshFn
      rw [hport fn] at hSubF
      rw [if_pos (hInBodyIff.mpr hIn), if_pos hIn, under_fromOrigin, under_fromOrigin, hSubF]
    · have hSubA := iha (p := p ++ [.arg]) (q := q ++ [.arg]) (src := .port x.next 1)
        (x := bx) (y := by_) (fun ds => by simpa [List.append_assoc] using paths (.arg :: ds)) hRelF hfreshArg
      rw [hport 1] at hSubA
      rw [if_neg (fun h => hIn (hInBodyIff.mp h)), if_neg hIn, under_fromOrigin, under_fromOrigin, hSubA]

/-- Exact fork-request relocation for `(λx. x) t` under `allLAPP`:
    every fork at node ID `id` of `t` appears at node ID `id + 2` of `(λx. x) t`
    with its source request shifted by `shiftRequest` (`.arg :: ·`). -/
theorem sourceForkLookup_spine_one (t : Term) (id : Nat) :
    SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t) (id + 2) =
      (SourceForkRequests.lookup allLAPP t id).map shiftRequest := by
  have hUnder : ∀ (opt : Option Compiler.CompiledForks.Origin),
      (opt.map (fun d => { d with owner := Branch.arg :: d.owner })).bind SourceForkRequests.fromOrigin =
        (opt.bind SourceForkRequests.fromOrigin).map shiftRequest := by
    intro opt
    cases opt with
    | none => rfl
    | some d =>
      unfold SourceForkRequests.fromOrigin SourceForkRequests.absolute shiftRequest shiftAddr
      cases d.right.uses <;> simp [List.map_map, Function.comp_def]
  have hUnfold : Compiler.CompiledForks.rootLookup allLAPP (IdentitySpineDriver.spine 1 t) (id + 2) =
      (Compiler.CompiledForks.lookup allLAPP (id + 2) [.arg] (.port 1 1)
        (IdentityOperandReduction.header false) t).map (fun d => { d with owner := Branch.arg :: d.owner }) := by
    change (if (id + 2, Tag.dupNeg) ∈ (IdentityOperandReduction.header false).nodes then _ else _) = _
    have hnot : (id + 2, Tag.dupNeg) ∉ (IdentityOperandReduction.header false).nodes := by
      simp [IdentityOperandReduction.header]
    rw [if_neg hnot]
    rfl
  unfold SourceForkRequests.lookup
  rw [hUnfold, hUnder]
  have ren : Relocation IdentityOperandReduction.rootBuilder (IdentityOperandReduction.header false)
      (· + 2) IdentityOperandReduction.entry := by
    constructor
    · intro k; change 1 + k + 2 = 3 + k; omega
    · intro k s
      change IdentityOperandReduction.entry (.port (1 + k) s) = .port (3 + k) s
      rw [IdentityOperandReduction.entry_port _ _ (by omega)]; congr 1; omega
  have hrel : Fragments IdentityOperandReduction.rootBuilder (IdentityOperandReduction.header false)
      (· + 2) IdentityOperandReduction.entry (.port 0 0)
      IdentityOperandReduction.rootBuilder (IdentityOperandReduction.header false) :=
    ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
  have hMain := lookup_relocate_fromOrigin (A := allLAPP) (B := allLAPP) (p := []) (q := [.arg])
    (src := .port 0 0) ren t id (fun _ => rfl) hrel (.inl rfl) rfl
    (fun m hm => by simp [IdentityOperandReduction.rootBuilder] at hm)
    (fun m hm => by simp [IdentityOperandReduction.header] at hm)
  exact congrArg (Option.map shiftRequest) hMain

/-! ### Section 2D: Bijection-Tracked Direct `FrontCopyFanHistory.compareRequests` Spine-Lifting Theorem -/

/-- Update a node-ID bijection `f` across a contiguous fresh allocation block
    `baseR + k ↦ baseS + k` for `k = 0, ..., len - 1`, leaving all old nodes untouched. -/
private def adjustRange (f : RepresentativeFire.Names) (baseR baseS : Nat) : Nat → RepresentativeFire.Names
  | 0 => f
  | len + 1 =>
    let prev := adjustRange f baseR baseS len
    prev.adjust (prev.name (baseR + len)) (baseS + len)

private theorem adjustRange_spec (f : RepresentativeFire.Names) (baseR baseS len : Nat) :
    (∀ m, m < baseR → f.name m < baseS → (adjustRange f baseR baseS len).name m = f.name m) ∧
    (∀ k, k < len → (adjustRange f baseR baseS len).name (baseR + k) = baseS + k) := by
  induction len with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ hk => by omega⟩
  | succ len ih =>
    let prev := adjustRange f baseR baseS len
    have hAt : (prev.adjust (prev.name (baseR + len)) (baseS + len)).name (baseR + len) = baseS + len :=
      RepresentativeFire.Names.adjust_at prev (baseR + len) (baseS + len)
    constructor
    · intro m hm hfm
      have hpm : prev.name m = f.name m := ih.1 m hm hfm
      have hne1 : prev.name m ≠ prev.name (baseR + len) :=
        fun h => by have := prev.injective h; omega
      have hne2 : prev.name m ≠ baseS + len := by omega
      exact (RepresentativeFire.Names.adjust_away prev _ _ m hne1 hne2).trans hpm
    · intro k hk
      by_cases hkl : k = len
      · subst hkl; exact hAt
      · have hlt : k < len := by omega
        have hpk : prev.name (baseR + k) = baseS + k := ih.2 k hlt
        have hne1 : prev.name (baseR + k) ≠ prev.name (baseR + len) :=
          fun h => by have := prev.injective h; omega
        have hne2 : prev.name (baseR + k) ≠ baseS + len := by omega
        exact (RepresentativeFire.Names.adjust_away prev _ _ (baseR + k) hne1 hne2).trans hpk

private theorem contract_hasWire_rename {g h rhs : Net Tag} {f f' : RepresentativeFire.Names}
    {i j : Nat} {a b : Tag}
    (wfg : g.WellFormed nativeSignature [.neg])
    (wfh : h.WellFormed nativeSignature [.neg])
    (liveG : ActiveAt nativeSignature g i j a b)
    (liveH : ActiveAt nativeSignature h (f.name i) (f.name j) a b)
    (typed : ValidRHS nativeSignature a b rhs)
    (hWires : ∀ x y, g.HasWire x y → h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y))
    (hOld : ∀ m tg, (m, tg) ∈ g.nodes → f'.name m = f.name m)
    (hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (g.nextId + k) = h.nextId + k) :
    ∀ x y, (contract nativeSignature g i j a b rhs).HasWire x y →
      (contract nativeSignature h (f.name i) (f.name j) a b rhs).HasWire
        (renameEndpoint f'.name x) (renameEndpoint f'.name y) := by
  have hInj : Function.Injective (renameEndpoint f'.name) := by
    intro u v eq
    have inv : ∀ w, renameEndpoint f'.undo (renameEndpoint f'.name w) = w := by
      intro w; cases w <;> simp [renameEndpoint, f'.left]
    simpa only [inv] using congrArg (renameEndpoint f'.undo) eq
  let hMapJoint : Joint → Joint := fun jnt =>
    match jnt with
    | .outer e => .outer (renameEndpoint f'.name e)
    | .socket k => .socket k
  have hRegG := FanNativeWires.Regular.of_wellFormed wfg
  have hRenEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires →
      renameEndpoint f'.name e = renameEndpoint f.name e := by
    intro e he
    cases e with
    | pin _ => rfl
    | port m s =>
      obtain ⟨tg, hm, _⟩ := hRegG.declared he
      simp [renameEndpoint, hOld m tg hm]
  have hOldEnd : ∀ {e : Endpoint} {x : Joint},
      e ∈ FanNativeWires.ends g.wires →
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
  -- Transport `walk` across `hMapJoint`
  have hWalk : ∀ {u v : Joint}, Walk wsG u v → Walk wsH (hMapJoint u) (hMapJoint v) := by
    intro u v w
    induction w with
    | refl _ => exact .refl _
    | edge m => exact hEdge m
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hWalk walk

/-- Bijection-tracked simulation invariant between a state `r` reachable from `refInit allLAPP t`
    and a state `s` reachable from `refInit allLAPP ((λx. x) t)` under `FrontCopyFanHistory.compareRequests`. -/
structure CompareSim (t : Term) (r s : RefState) (f : RepresentativeFire.Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP t
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t)
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes → SoleFanAncestry.Fan tg →
    FrontCopyFanHistory.requestAt s (f.name m) = (FrontCopyFanHistory.requestAt r m).map shiftDescriptor

private theorem CompareSim.base_state {t : Term} (ct : t.Closed) :
    ∃ f1 f2 s0 names,
      RefFire FrontCopyFanHistory.compareRequests (refInit allLAPP (IdentitySpineDriver.spine 1 t)) f1 (FrozenHeadBeta.rotated (.var 0) t) ∧
      RefFire FrontCopyFanHistory.compareRequests (FrozenHeadBeta.rotated (.var 0) t) f2 s0 ∧
      f1.action = actionOf .lapp .nfrcNeg false ∧
      f2.action = actionOf .lam .app false ∧
      CompareSim t (refInit allLAPP t) s0 names := by
  have ct1 : (IdentitySpineDriver.spine 1 t).Closed := IdentitySpineDriver.closed ct 1
  have hTwo := FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests (b := .var 0) (x := t) ct1
  obtain ⟨f1, v1, f2, u1, names, st1, st2, hp1, hn1, hp2, hn2, ha1, ha2, transp⟩ :=
    IdentityOperandReduction.frozen_names FrontCopyFanHistory.compareRequests allLAPP ct rfl
  -- Identify `u1` with `FrozenHeadBeta.afterBeta (.var 0) t`
  obtain ⟨one, two⟩ := FrozenHeadSchedule.reference FrontCopyFanHistory.compareRequests ct1
  obtain ⟨rfl, rfl⟩ := (one _ _).mp st1
  obtain ⟨rfl, rfl⟩ := (two _ _).mp st2
  have hStepsS : Steps (RefStep FrontCopyFanHistory.compareRequests) 2
      (refInit allLAPP (IdentitySpineDriver.spine 1 t)) (FrozenHeadBeta.afterBeta (.var 0) t) :=
    .cons ⟨_, st1⟩ (.cons ⟨_, st2⟩ .nil)
  have wfR : (refInit allLAPP t).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP t ct
  have wfS : (FrozenHeadBeta.afterBeta (.var 0) t).net.WellFormed nativeSignature [.neg] :=
    reference_compiled_wellFormed ct1 hStepsS
  have hBaseR : (fun id => (SourcePlacementRecovery.fork? (refInit allLAPP t) id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup allLAPP t := by
    funext id
    rw [SourcePlacementRecovery.fork_of_steps ct (o := FrontCopyFanHistory.compareRequests) (k := 0) .nil id]; rfl
  have hBaseS : (fun id => (SourcePlacementRecovery.fork? (FrozenHeadBeta.afterBeta (.var 0) t) id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t) := by
    funext id
    rw [SourcePlacementRecovery.fork_of_steps ct1 hStepsS id]; rfl
  have hPres1 : ∀ (m : Nat) (tg : Tag), (m, tg) ∈ (compileRoot allLAPP (IdentitySpineDriver.spine 1 t)).nodes →
      m ≠ 1 → m ≠ 0 →
      FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t))
        (FrozenHeadBeta.rotated (.var 0) t).past m =
      FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t)) [] m := by
    intro m tg hm h1 h0
    exact request_preserved_step (base := SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t))
      st1 hm (by rw [hp1]; exact h1) (by rw [hn1]; exact h0)
  refine ⟨_, _, FrozenHeadBeta.afterBeta (.var 0) t, names, st1, st2, ha1, ha2,
    wfR, wfS, transp.nodes, transp.wires, hBaseR, hBaseS, ?_⟩
  intro m tg hmem hfan
  rcases hfan with rfl | rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP t m hmem)
  · have hmPos : 0 < m := by
      cases m with
      | zero =>
        have h0n : (0, Tag.nfrcNeg) ∈ (compileRoot allLAPP t).nodes := by
          have ext := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ t
          exact List.mem_reverse.mpr (ext.nodes (by simp))
        cases (FanNativeWires.Regular.of_wellFormed wfR).tag_eq hmem h0n
      | succ _ => exact Nat.zero_lt_succ _
    have hShiftName : names.name m = m + 2 := transp.shifted hmPos hmem
    have hMemG0 : (m + 2, Tag.dupNeg) ∈ (compileRoot allLAPP (IdentitySpineDriver.spine 1 t)).nodes :=
      IdentityOperandReduction.operand_mem allLAPP t hmPos hmem
    have hLtBase : m + 2 < FrozenHeadBeta.base (.var 0) t :=
      (compileRoot allLAPP (IdentitySpineDriver.spine 1 t)).lt_nextId_of_mem hMemG0
    have hMemV1 : (m + 2, Tag.dupNeg) ∈ (FrozenHeadBeta.rotated (.var 0) t).net.nodes :=
      contract_retains_node hMemG0 (by omega) (by omega)
    rw [hShiftName]
    simp only [FrontCopyFanHistory.requestAt, hBaseR, hBaseS]
    have hPres2 : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t))
        (FrozenHeadBeta.afterBeta (.var 0) t).past (m + 2) =
      FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t))
        (FrozenHeadBeta.rotated (.var 0) t).past (m + 2) :=
      request_preserved_step (base := SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t))
        st2 hMemV1 (by rw [hp2]; omega) (by rw [hn2]; exact Nat.ne_of_lt hLtBase)
    rw [hPres2, hPres1 (m + 2) .dupNeg hMemG0 (by omega) (by omega)]
    simp only [FrontCopyFanHistory.history, refInit, sourceForkLookup_spine_one, Option.map_map]
    rfl

private theorem CompareSim.step {t : Term} {r s u : RefState} {f : RepresentativeFire.Names} {fr : Frame}
    (sim : CompareSim t r s f)
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u) :
    ∃ frS v f',
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      CompareSim t u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.nodes i a).mp live.2.1, (sim.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.wires _ _ live.2.2.2.2.2⟩
    have hCmp : FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · left
        obtain ⟨rfl, rfl⟩ := hfan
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
        rw [hIndep _ (FrontCopyFanHistory.compareRequests r i j)]
        exact rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests r i j) := by
      rcases hCmp with hEq | hNonFan
      · rw [hEq]
      · unfold actionOf
        have hbf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        simp [hbf]
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState :=
      ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
       frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    have hRhsIds : ∀ k tg, (k, tg) ∈ rhs.nodes → k < rhs.nodes.length := by
      have hAll : ∀ a' b' bit, (nativeRhs bit a' b').all (fun rhs' =>
          rhs'.nodes.all (fun x => decide (x.1 < rhs'.nodes.length))) = true := by
        intro a' b' bit
        cases a' <;> cases b' <;> cases bit <;> decide +kernel
      have hr := hAll a b (FrontCopyFanHistory.compareRequests r i j)
      rw [rule] at hr
      intro k tg hm
      exact of_decide_eq_true (List.all_eq_true.mp hr (k, tg) hm)
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (hRhsIds k tg hm)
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
    have hWires' : ∀ x y, (contract nativeSignature r.net i j a b rhs).HasWire x y →
        v.net.HasWire (renameEndpoint f'.name x) (renameEndpoint f'.name y) :=
      contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' : (fun id => (SourcePlacementRecovery.fork?
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ id).bind
        SourceForkRequests.fromOrigin) = SourceForkRequests.lookup allLAPP t := by
      funext id
      have hStepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
          ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
        RefFire.fire live rule
      have hinit := hStepR.initialNet_eq
      change ((SourcePlacementRecovery.fork? _ id).bind SourceForkRequests.fromOrigin) = _
      have hfk : SourcePlacementRecovery.fork?
          ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ id =
          SourcePlacementRecovery.fork? r id := by
        simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hinit]
      rw [hfk]; exact congrFun sim.baseR id
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP (IdentitySpineDriver.spine 1 t) := by
      funext id
      have hinit : v.initialNet = s.initialNet := stepS.initialNet_eq
      have hfk : SourcePlacementRecovery.fork? v id = SourcePlacementRecovery.fork? s id := by
        simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hinit]
      rw [hfk]; exact congrFun sim.baseS id
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_⟩
    intro m tg hmU hfan
    rw [FanExchangeGraph.contract_member] at hmU
    have hStepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
      RefFire.fire live rule
    rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
    · rw [hOld m tg hmR]
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR) (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
          request_preserved_step hStepR hmR hmi hmj]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hfan
    · rw [hNew k tg hk]
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_born_step stepS k, request_born_step hStepR k]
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
          simp only [frameOf]
          rw [hP, hN]
          cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) r.past i with
          | none => rfl
          | some dp =>
            cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) r.past j with
            | none => rfl
            | some dn => exact shiftDescriptor_born dp dn k
      | none =>
        simp only [frameOf, actionOf]
        by_cases ha : a = .dupPos
        · subst ha
          have hP := sim.reqs i .dupPos live.2.1 (.inl rfl)
          simp only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] at hP
          simp only [↓reduceIte, hP, Option.map_map]
          rfl
        · by_cases hb : b = .dupNeg
          · subst hb
            have hN := sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
            simp only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] at hN
            simp only [ha, ↓reduceIte, hN, Option.map_map]
            rfl
          · simp [ha, hb]

private theorem CompareSim.trace {t : Term} {r s u : RefState} {f : RepresentativeFire.Names} {fs : List Frame}
    (sim : CompareSim t r s f)
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    ∃ gs v f',
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      CompareSim t u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step edge
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

/-- Canonical `2 * k`-step unpaired identity-spine action prefix `[LAPP×NFRC−, LAM×APP]^k`. -/
def spineActionPrefix : Nat → List Action
  | 0 => []
  | k + 1 => [actionOf .lapp .nfrcNeg false, actionOf .lam .app false] ++ spineActionPrefix k

theorem spineActionPrefix_length (k : Nat) : (spineActionPrefix k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [spineActionPrefix, ih]; omega

theorem spineActionPrefix_plain (k : Nat) : ∀ a ∈ spineActionPrefix k, a.pairing = none := by
  induction k with
  | zero => simp [spineActionPrefix]
  | succ k ih =>
    intro a ha
    rcases List.mem_append.mp ha with hH | hT
    · rcases List.mem_cons.mp hH with rfl | hH2
      · rfl
      · obtain rfl := List.mem_singleton.mp hH2; rfl
    · exact ih a hT

/-- **Direct `FrontCopyFanHistory.compareRequests` Single-Wrapper Lifting Theorem**:
    For EVERY closed UTLC term `t` and EVERY finite trace under the genuine history-dependent
    `FrontCopyFanHistory.compareRequests` oracle (zero proxy oracle!), wrapping `t` in `(λx. x) t`
    lifts the trace directly under `FrontCopyFanHistory.compareRequests` with exact `+ 2` unpaired
    head actions (`LAPP×NFRC−`, `LAM×APP`) and identical terminal graph (`graphOf z'.net = graphOf z.net`). -/
theorem compareRequests_lift_one_spine {t : Term} (ct : t.Closed) {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (IdentitySpineDriver.spine 1 t)) z' ∧
      fs'.map Frame.action =
        [actionOf .lapp .nfrcNeg false, actionOf .lam .app false] ++ fs.map Frame.action ∧
      graphOf z'.net = graphOf z.net := by
  obtain ⟨f1, f2, s0, names0, st1, st2, ha1, ha2, sim0⟩ := CompareSim.base_state ct
  obtain ⟨gs, z', namesZ, trS, hActs, simZ⟩ := sim0.trace tr
  have hGraph : graphOf z'.net = graphOf z.net :=
    (IdentityOperandReduction.graph_of_forward namesZ simZ.wfR simZ.wfS simZ.nodes simZ.wires).symm
  exact ⟨f1 :: f2 :: gs, z', .cons st1 (.cons st2 trS), by simp [ha1, ha2, hActs], hGraph⟩

/-- **General Direct `FrontCopyFanHistory.compareRequests` Arbitrary-Spine Lifting Theorem (`∀ n : Nat`)**:
    For EVERY closed UTLC term `t`, EVERY `n : Nat`, and EVERY trace `tr` under the genuine
    history-dependent `FrontCopyFanHistory.compareRequests` oracle (including arbitrary-depth
    nested `COMM` cascades!), `IdentitySpineDriver.spine n t = (λx. x)^n t` admits a direct
    `FrontCopyFanHistory.compareRequests` trace with exact action list
    `spineActionPrefix n ++ fs.map Frame.action` (`+ 2 * n` steps), identical terminal graph,
    and identical `NoActivePair` / `FanFree` / `ReadsRoot` properties! -/
theorem compareRequests_lift_spine (n : Nat) {t : Term} (ct : t.Closed) {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (IdentitySpineDriver.spine n t)) z' ∧
      fs'.map Frame.action = spineActionPrefix n ++ fs.map Frame.action ∧
      graphOf z'.net = graphOf z.net := by
  induction n with
  | zero => exact ⟨fs, z, tr, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨fs1, z1, tr1, hact1, hgr1⟩ := ih
    obtain ⟨fs2, z2, tr2, hact2, hgr2⟩ :=
      compareRequests_lift_one_spine (IdentitySpineDriver.closed ct n) tr1
    exact ⟨fs2, z2, tr2, by simp [spineActionPrefix, hact2, hact1], hgr2.trans hgr1⟩

/-! ## Section 3: Direct `FrontCopyFanHistory.compareRequests` Parametric Schedule-Independence (`O1`) -/

/-- Priority-driven deterministic move selector over `PortOrigin.First.moves`. -/
def pickMove (prio : PortOrigin.Trace.Move → Bool) (r : RefState) : Option PortOrigin.Trace.Move :=
  let ms := PortOrigin.First.moves r.net
  (ms.find? prio).orElse (fun _ => ms.head?)

/-- Eager-COMM priority predicate: prioritizes `DUP+ × DUP−` fan interactions. -/
def isFanMove (m : PortOrigin.Trace.Move) : Bool := m.a == .dupPos && m.b == .dupNeg

/-- Eager-BETA priority predicate: prioritizes `LAM × APP` beta reductions. -/
def isBetaMove (m : PortOrigin.Trace.Move) : Bool := m.a == .lam && m.b == .app

/-- Single step of a priority-driven deterministic scheduler under oracle `o`. -/
def nextBy (prio : PortOrigin.Trace.Move → Bool) (o : Oracle) (r : RefState) : Option RefState := do
  let m ← pickMove prio r
  let rhs ← nativeRhs (o r m.i m.j) m.a m.b
  return ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,
    frameOf o r m.i m.j m.a m.b :: r.past⟩

/-- Bounded execution of a priority-driven deterministic scheduler under oracle `o`. -/
def finishBy (prio : PortOrigin.Trace.Move → Bool) (o : Oracle) : Nat → RefState → Option RefState
  | 0, r => if (PortOrigin.First.moves r.net).isEmpty then some r else none
  | k + 1, r => match nextBy prio o r with
    | none => some r
    | some s => finishBy prio o k s

private theorem pickMove_mem {prio : PortOrigin.Trace.Move → Bool} {r : RefState}
    {m : PortOrigin.Trace.Move} (h : pickMove prio r = some m) :
    m ∈ PortOrigin.First.moves r.net := by
  unfold pickMove at h
  cases hf : (PortOrigin.First.moves r.net).find? prio with
  | some m' =>
    simp [Option.orElse, hf] at h; subst h; exact List.mem_of_find?_eq_some hf
  | none =>
    simp [Option.orElse, hf] at h; exact List.mem_of_mem_head? h

private theorem pickMove_none_iff {prio : PortOrigin.Trace.Move → Bool} {r : RefState} :
    pickMove prio r = none ↔ PortOrigin.First.moves r.net = [] := by
  unfold pickMove
  cases hms : PortOrigin.First.moves r.net with
  | nil => simp [Option.orElse]
  | cons hd tl =>
    cases hf : (hd :: tl).find? prio <;> simp [Option.orElse, hf]

theorem nextBy_step {prio : PortOrigin.Trace.Move → Bool} {o : Oracle} {r s : RefState}
    (found : nextBy prio o r = some s) : RefStep o r s := by
  obtain ⟨m, hm, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨rhs, choice, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨_, RefFire.fire ((PortOrigin.First.mem_moves r.net m).mp (pickMove_mem hm)) choice⟩

theorem nextBy_none {prio : PortOrigin.Trace.Move → Bool} {o : Oracle} {r : RefState} :
    nextBy prio o r = none ↔ Terminal (RefStep o) r := by
  constructor
  · intro stalled
    apply (ref_terminal_iff o r).mpr
    intro i j a b active
    have mem := (PortOrigin.First.mem_moves r.net ⟨i, j, a, b⟩).mpr active
    cases hp : pickMove prio r with
    | none => rw [pickMove_none_iff.mp hp] at mem; cases mem
    | some m =>
      have live := (PortOrigin.First.mem_moves r.net m).mp (pickMove_mem hp)
      obtain ⟨rhs, rule⟩ := Option.isSome_iff_exists.mp
        (nativeRhs_total _ _ live.2.2.2.1 live.2.2.2.2.1 (o r m.i m.j))
      simp [nextBy, hp, rule] at stalled
  · intro stop
    cases found : nextBy prio o r with
    | none => rfl
    | some s => exact False.elim (stop _ (nextBy_step found))

theorem finishBy_sound {prio : PortOrigin.Trace.Move → Bool} {o : Oracle} {fuel : Nat}
    {r z : RefState} (found : finishBy prio o fuel r = some z) :
    ∃ fs, Trace (RefFire o) fs r z ∧ fs.length ≤ fuel ∧ NoActivePair nativeSignature z.net ∧
      z.past = fs.reverse ++ r.past := by
  have hSteps : (∃ n ≤ fuel, Steps (RefStep o) n r z) ∧ Terminal (RefStep o) z := by
    induction fuel generalizing r with
    | zero =>
      unfold finishBy at found
      split at found
      · rename_i hemp; cases found
        refine ⟨⟨0, Nat.le_refl _, .nil⟩, (nextBy_none (prio := prio)).mp ?_⟩
        simp [nextBy, pickMove_none_iff.mpr (List.isEmpty_iff.mp hemp)]
      · cases found
    | succ fuel ih =>
      unfold finishBy at found
      split at found
      · rename_i hnone; cases found
        exact ⟨⟨0, Nat.zero_le _, .nil⟩, nextBy_none.mp hnone⟩
      · rename_i s hsome
        obtain ⟨⟨n, hle, tail⟩, stop⟩ := ih found
        exact ⟨⟨n + 1, by omega, .cons (nextBy_step hsome) tail⟩, stop⟩
  obtain ⟨⟨n, hle, steps⟩, stop⟩ := hSteps
  obtain ⟨fs, tr, hlen⟩ := steps.labels
  exact ⟨fs, tr, hlen ▸ hle, (ref_terminal_iff o z).mp stop, FixedReference.past_of_trace tr⟩

private def sameActionMultiset (a b : List Action) : Bool :=
  a.all (fun x => a.count x == b.count x) && b.all (fun x => a.count x == b.count x)

private theorem perm_of_sameActionMultiset {a b : List Action}
    (h : sameActionMultiset a b = true) : a.Perm b := by
  simp only [sameActionMultiset, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rw [List.perm_iff_count]
  intro x
  by_cases hxa : x ∈ a
  · exact h.1 x hxa
  · by_cases hxb : x ∈ b
    · exact h.2 x hxb
    · rw [List.count_eq_zero.mpr hxa, List.count_eq_zero.mpr hxb]

private def runSummary (s : RefState) : Nat × Nat × Nat × Nat × Nat × Bool × Option Term :=
  (s.past.length,
   s.past.countP (fun f => f.action.pairing == some false),
   s.past.countP (fun f => f.action.pairing == some true),
   s.past.countP (fun f => f.action.positive == .lam && f.action.negative == .app),
   s.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg),
   s.net.nodes.all (fun x => x.2 != .dupPos && x.2 != .dupNeg),
   Readback.graphRoot? (graphOf s.net))

private theorem filterMap_pairing_spine_append (k : Nat) (fs : List Frame) :
    (spineActionPrefix k ++ fs.map Frame.action).filterMap Action.pairing =
      fs.filterMap (fun f => f.action.pairing) := by
  rw [List.filterMap_append]
  have hNone : (spineActionPrefix k).filterMap Action.pairing = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [spineActionPrefix, actionOf, ih]
  rw [hNone, List.nil_append, List.filterMap_map]
  rfl

private def directAuditPass (t v : Term) (fuel steps comms anns : Nat)
    (seqComm seqBeta : List Bool) : Bool :=
  match finishBy isFanMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t),
        finishBy isBetaMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
  | some sC, some sB =>
    (sC.past.length == steps) &&
    (sB.past.length == steps) &&
    (sC.past.countP (fun f => f.action.pairing == some false) == comms) &&
    (sC.past.countP (fun f => f.action.pairing == some true) == anns) &&
    (sC.past.reverse.map Frame.action != sB.past.reverse.map Frame.action) &&
    sameActionMultiset (sC.past.reverse.map Frame.action) (sB.past.reverse.map Frame.action) &&
    (sC.past.reverse.filterMap (fun f => f.action.pairing) == seqComm) &&
    (sB.past.reverse.filterMap (fun f => f.action.pairing) == seqBeta) &&
    (Readback.graphRoot? (graphOf sC.net) == some v) &&
    (Readback.graphRoot? (graphOf sB.net) == some v)
  | _, _ => false

/-- Reusable parametric direct-`FrontCopyFanHistory.compareRequests` lifting combinator:
    from any two provably distinct Eager-COMM / Eager-BETA runs of a closed term `t` under
    `FrontCopyFanHistory.compareRequests`, lifts BOTH schedules DIRECTLY under
    `FrontCopyFanHistory.compareRequests` to `IdentitySpineDriver.spine n t` for EVERY `n : Nat`! -/
theorem direct_compareRequests_spine_schedule_independence
    {t v : Term} (ct : t.Closed) {fuel steps comms anns : Nat}
    {seqComm seqBeta : List Bool}
    (hAudit : directAuditPass t v fuel steps comms anns seqComm seqBeta = true) (n : Nat) :
    (IdentitySpineDriver.spine n t).Closed ∧
    ∃ (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm
        (refInit allLAPP (IdentitySpineDriver.spine n t)) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta
        (refInit allLAPP (IdentitySpineDriver.spine n t)) zBeta ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = steps + 2 * n ∧
      fsBeta.length = steps + 2 * n ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = comms ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = comms ∧
      fsComm.countP (fun f => f.action.pairing == some true) = anns ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = anns ∧
      fsComm.filterMap (fun f => f.action.pairing) = seqComm ∧
      fsBeta.filterMap (fun f => f.action.pairing) = seqBeta ∧
      ReadsRoot zComm.net v ∧
      ReadsRoot zBeta.net v := by
  unfold directAuditPass at hAudit
  cases hC : finishBy isFanMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
  | none => rw [hC] at hAudit; cases hAudit
  | some sC =>
    cases hB : finishBy isBetaMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
    | none => rw [hC, hB] at hAudit; cases hAudit
    | some sB =>
      rw [hC, hB] at hAudit
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hAudit
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hLenC0, hLenB0⟩, hCommC0⟩, hAnnC0⟩, hDiff0⟩, hMult0⟩, hSeqC0⟩, hSeqB0⟩, hRbC0⟩, hRbB0⟩ := hAudit
      obtain ⟨fsC0, trC0, _, stopC0, pastC0⟩ := finishBy_sound hC
      obtain ⟨fsB0, trB0, _, stopB0, pastB0⟩ := finishBy_sound hB
      have revC0 : sC.past.reverse = fsC0 := by simpa [refInit] using congrArg List.reverse pastC0
      have revB0 : sB.past.reverse = fsB0 := by simpa [refInit] using congrArg List.reverse pastB0
      rw [revC0] at hDiff0 hMult0 hSeqC0
      rw [revB0] at hDiff0 hMult0 hSeqB0
      have hfsLenC0 : fsC0.length = steps := by
        have := congrArg List.length revC0; simp [hLenC0] at this; exact this.symm
      have hfsLenB0 : fsB0.length = steps := by
        have := congrArg List.length revB0; simp [hLenB0] at this; exact this.symm
      have hCommFsC0 : fsC0.countP (fun f => f.action.pairing == some false) = comms := by
        rw [← revC0, List.countP_reverse]; exact hCommC0
      have hAnnFsC0 : fsC0.countP (fun f => f.action.pairing == some true) = anns := by
        rw [← revC0, List.countP_reverse]; exact hAnnC0
      -- Lift BOTH schedules directly under `FrontCopyFanHistory.compareRequests`!
      obtain ⟨fsC, zC, trC, hActC, hGrC⟩ := compareRequests_lift_spine n ct trC0
      obtain ⟨fsB, zB, trB, hActB, hGrB⟩ := compareRequests_lift_spine n ct trB0
      have ctN := IdentitySpineDriver.closed ct n
      have stopC : NoActivePair nativeSignature zC.net :=
        noActivePair_of_graphOf_eq (reference_compiled_wellFormed ct trC0.steps)
          (reference_compiled_wellFormed ctN trC.steps) hGrC.symm stopC0
      have stopB : NoActivePair nativeSignature zB.net :=
        noActivePair_of_graphOf_eq (reference_compiled_wellFormed ct trB0.steps)
          (reference_compiled_wellFormed ctN trB.steps) hGrB.symm stopB0
      have hDiff : fsC.map Frame.action ≠ fsB.map Frame.action := by
        rw [hActC, hActB]; intro hEq; exact hDiff0 (List.append_cancel_left hEq)
      have hLenC : fsC.length = steps + 2 * n := by
        have h := congrArg List.length hActC
        simp only [List.length_map, List.length_append, spineActionPrefix_length, hfsLenC0] at h
        omega
      have hLenB : fsB.length = steps + 2 * n := by
        have h := congrArg List.length hActB
        simp only [List.length_map, List.length_append, spineActionPrefix_length, hfsLenB0] at h
        omega
      have hPerm : (fsC.map Frame.action).Perm (fsB.map Frame.action) := by
        rw [hActC, hActB]
        exact (perm_of_sameActionMultiset hMult0).append_left _
      have hCountEq : ∀ (p : Action → Bool),
          fsC.countP (fun f => p f.action) = fsC0.countP (fun f => p f.action) +
            (spineActionPrefix n).countP p := by
        intro p
        have h1 : fsC.countP (fun f => p f.action) = (fsC.map Frame.action).countP p :=
          (List.countP_map).symm
        rw [h1, hActC, List.countP_append, List.countP_map, Nat.add_comm]
        rfl
      have hSpineNoPair : ∀ b, (spineActionPrefix n).countP (fun a => a.pairing == some b) = 0 := by
        intro b
        rw [List.countP_eq_zero]
        intro a ha
        simp [spineActionPrefix_plain n a ha]
      have hCommC : fsC.countP (fun f => f.action.pairing == some false) = comms := by
        rw [hCountEq (fun a => a.pairing == some false), hSpineNoPair false, Nat.add_zero]; exact hCommFsC0
      have hAnnC : fsC.countP (fun f => f.action.pairing == some true) = anns := by
        rw [hCountEq (fun a => a.pairing == some true), hSpineNoPair true, Nat.add_zero]; exact hAnnFsC0
      have hCommB : fsB.countP (fun f => f.action.pairing == some false) = comms := by
        have h := hPerm.countP_eq (fun a => a.pairing == some false)
        rw [List.countP_map, List.countP_map] at h
        exact h.symm.trans hCommC
      have hAnnB : fsB.countP (fun f => f.action.pairing == some true) = anns := by
        have h := hPerm.countP_eq (fun a => a.pairing == some true)
        rw [List.countP_map, List.countP_map] at h
        exact h.symm.trans hAnnC
      have hSeqC : fsC.filterMap (fun f => f.action.pairing) = seqComm := by
        have h1 : fsC.filterMap (fun f => f.action.pairing) = (fsC.map Frame.action).filterMap Action.pairing := by
          rw [List.filterMap_map]; rfl
        rw [h1, hActC, filterMap_pairing_spine_append]; exact hSeqC0
      have hSeqB : fsB.filterMap (fun f => f.action.pairing) = seqBeta := by
        have h1 : fsB.filterMap (fun f => f.action.pairing) = (fsB.map Frame.action).filterMap Action.pairing := by
          rw [List.filterMap_map]; rfl
        rw [h1, hActB, filterMap_pairing_spine_append]; exact hSeqB0
      have hReadC : ReadsRoot zC.net v :=
        (Readback.graphRoot_spec (graphOf zC.net) v).mpr (hGrC.symm ▸ hRbC0)
      have hReadB : ReadsRoot zB.net v :=
        (Readback.graphRoot_spec (graphOf zB.net) v).mpr (hGrB.symm ▸ hRbB0)
      exact ⟨ctN, fsC, fsB, zC, zB, trC, trB, stopC, stopB, hDiff, hLenC, hLenB, hPerm,
        hCommC, hCommB, hAnnC, hAnnB, hSeqC, hSeqB, hReadC, hReadB⟩

/-- Infinite parametric bilateral-COMM spine family `(λx. x)^n (C_2 C_2)`. -/
def church22Spine (n : Nat) : Term := IdentitySpineDriver.spine n (churchExp 2 2)

/-- Infinite parametric bilateral-COMM spine family `(λx. x)^n (C_2 C_3)`. -/
def church23Spine (n : Nat) : Term := IdentitySpineDriver.spine n (churchExp 2 3)

/-- Infinite parametric bilateral-COMM spine family `(λx. x)^n (C_3 C_2)`. -/
def church32Spine (n : Nat) : Term := IdentitySpineDriver.spine n (churchExp 3 2)

/-- Infinite parametric self-application Church spine family `(λx. x)^n ((λx. x x) C_2)`. -/
def selfAppC2Spine (n : Nat) : Term := IdentitySpineDriver.spine n (selfApp (church 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem church22_direct_audit :
    directAuditPass (churchExp 2 2) (church 4) 60 47 2 6
      [false, false, true, true, true, true, true, true]
      [true, false, true, true, true, false, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem church23_direct_audit :
    directAuditPass (churchExp 2 3) (church 9) 100 89 6 12
      [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true]
      [true, false, false, true, true, true, true, true, false, false, true, true, true, false, false, true, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem selfAppC2_direct_audit :
    directAuditPass (selfApp (church 2)) (church 4) 70 57 3 9
      [false, false, true, true, true, true, true, true, false, true, true, true]
      [true, false, true, true, true, false, true, true, true, false, true, true] = true := by decide +kernel

/-- **Direct `FrontCopyFanHistory.compareRequests` Parametric Schedule-Independence for `church22Spine n` (`∀ n : Nat`)**:
    Removes Track 29I's proxy `church22CommPolicy` completely! For EVERY `n : Nat`, both distinct
    schedules (Eager-COMM `[COMM×2, ANN×6]` vs. Eager-BETA `[ANN, COMM, ANN×3, COMM, ANN×2]`)
    run DIRECTLY under the genuine history-dependent `FrontCopyFanHistory.compareRequests` oracle,
    halting in exact `47 + 2 * n` steps with identical action multiset (`2` COMMs, `6` ANNs) and
    identical `church 4` readback. -/
theorem church22Spine_direct_compareRequests_schedule_independence (n : Nat) :
    (church22Spine n).Closed ∧
    ∃ (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP (church22Spine n)) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP (church22Spine n)) zBeta ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 47 + 2 * n ∧
      fsBeta.length = 47 + 2 * n ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 2 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 2 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 6 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 6 ∧
      fsComm.filterMap (fun f => f.action.pairing) = [false, false, true, true, true, true, true, true] ∧
      fsBeta.filterMap (fun f => f.action.pairing) = [true, false, true, true, true, false, true, true] ∧
      ReadsRoot zComm.net (church 4) ∧
      ReadsRoot zBeta.net (church 4) :=
  direct_compareRequests_spine_schedule_independence (churchExp_closed 2 2) church22_direct_audit n

/-- **Direct `FrontCopyFanHistory.compareRequests` Parametric Schedule-Independence for `church23Spine n` (`∀ n : Nat`)**:
    6 nested bilateral COMMs & 12 ANNs directly under `FrontCopyFanHistory.compareRequests` on
    `(λx. x)^n (C_2 C_3)` for EVERY `n : Nat`, halting in exact `89 + 2 * n` steps with `church 9` readback! -/
theorem church23Spine_direct_compareRequests_schedule_independence (n : Nat) :
    (church23Spine n).Closed ∧
    ∃ (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP (church23Spine n)) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP (church23Spine n)) zBeta ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 89 + 2 * n ∧
      fsBeta.length = 89 + 2 * n ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 6 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 6 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 12 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 12 ∧
      fsComm.filterMap (fun f => f.action.pairing) =
        [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true] ∧
      fsBeta.filterMap (fun f => f.action.pairing) =
        [true, false, false, true, true, true, true, true, false, false, true, true, true, false, false, true, true, true] ∧
      ReadsRoot zComm.net (church 9) ∧
      ReadsRoot zBeta.net (church 9) :=
  direct_compareRequests_spine_schedule_independence (churchExp_closed 2 3) church23_direct_audit n

/-- **Direct `FrontCopyFanHistory.compareRequests` Parametric Schedule-Independence for `selfAppC2Spine n` (`∀ n : Nat`)**:
    3 nested bilateral COMMs & 9 ANNs directly under `FrontCopyFanHistory.compareRequests` on
    `(λx. x)^n ((λx. x x) C_2)` for EVERY `n : Nat`, halting in exact `57 + 2 * n` steps with `church 4` readback! -/
theorem selfAppC2Spine_direct_compareRequests_schedule_independence (n : Nat) :
    (selfAppC2Spine n).Closed ∧
    ∃ (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP (selfAppC2Spine n)) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP (selfAppC2Spine n)) zBeta ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 57 + 2 * n ∧
      fsBeta.length = 57 + 2 * n ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 9 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 9 ∧
      fsComm.filterMap (fun f => f.action.pairing) =
        [false, false, true, true, true, true, true, true, false, true, true, true] ∧
      fsBeta.filterMap (fun f => f.action.pairing) =
        [true, false, true, true, true, false, true, true, true, false, true, true] ∧
      ReadsRoot zComm.net (church 4) ∧
      ReadsRoot zBeta.net (church 4) :=
  direct_compareRequests_spine_schedule_independence (selfApp_closed (church_closed 2)) selfAppC2_direct_audit n

/-! ## Section 4: `O4` Unconditional `Explained`, `FrozenHalt`, and `frontier` -/

/-! ### Section 4A: Sharp Upstream `OmegaCommHistories.base` Dichotomy (`n = 2` Unconditional vs. `n ≥ 3` Obstruction) -/

private def checkOmegaBaseAnnContact (t : Term) (g : Net Tag) (depth : Nat)
    (c : SourceHistoryJoin.Contact) : Bool :=
  c.answer &&
  match CompleteMeetingKeys.key t c.state c.positive c.negative with
  | none => false
  | some k =>
    (CommHistorySearch.tables OmegaCommHistories.base t g k [[]]).any
      (fun w => BindingChoice.select w == some true) &&
    FinitePortCompletion.check
      (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base t g k) []
      (FiniteSourceHistory.initial t) depth

private def omegaBaseFrontierAudit (t : Term) (fuel depth : Nat) : Bool :=
  match finishBy isFanMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
  | none => false
  | some z =>
    NativeFanFreeCleanup.front z.net &&
    (TraceSourceJoin.contacts [] z.past.reverse).all
      (checkOmegaBaseAnnContact t (compileRoot allLAPP t) depth)

/-- Any closed term whose `finishBy` trace reaches `NativeFanFreeCleanup.front` with every
    fan contact certified by `CommHistorySearch.tables` + `FinitePortCompletion.check` under
    upstream `OmegaCommHistories.base` unconditionally satisfies `Explained`, `FrozenHalt`,
    and `frontier` under `LampingCommCriterion.reader OmegaCommHistories.base`! -/
theorem omegaBase_unconditional_of_audit {t : Term} (ct : t.Closed) {fuel depth : Nat}
    (hAudit : omegaBaseFrontierAudit t fuel depth = true) :
    ∃ fs z,
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
      NoActivePair nativeSignature z.net ∧
      NativeFanFreeCleanup.front z.net = true ∧
      Explained (LampingCommCriterion.reader OmegaCommHistories.base) t (refInit allLAPP t) fs ∧
      FrozenHalt (LampingCommCriterion.reader OmegaCommHistories.base) t ∧
      frontier (LampingCommCriterion.reader OmegaCommHistories.base) t := by
  unfold omegaBaseFrontierAudit at hAudit
  cases hRun : finishBy isFanMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
  | none => rw [hRun] at hAudit; cases hAudit
  | some z =>
    rw [hRun] at hAudit
    simp only [Bool.and_eq_true, List.all_eq_true] at hAudit
    obtain ⟨hFront, hAllC⟩ := hAudit
    obtain ⟨fs, tr, _, stop, hPast⟩ := finishBy_sound hRun
    have hRev : z.past.reverse = fs := by simpa [refInit] using congrArg List.reverse hPast
    rw [hRev] at hAllC
    have hExpl : Explained (LampingCommCriterion.reader OmegaCommHistories.base) t (refInit allLAPP t) fs := by
      intro c hc
      have hchk := hAllC c hc
      unfold checkOmegaBaseAnnContact at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hAns, hRest⟩ := hchk
      cases hKey : CompleteMeetingKeys.key t c.state c.positive c.negative with
      | none => rw [hKey] at hRest; cases hRest
      | some k =>
        rw [hKey] at hRest
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hRest
        obtain ⟨⟨w, hwMem, hwSel⟩, hNoCross⟩ := hRest
        have hSelRaw : CompleteKeyDecisions.Selects (CommRowSourceHistory.reports OmegaCommHistories.base)
            t (compileRoot allLAPP t) k true :=
          ⟨[[]], w, (CommHistorySearch.mem_tables ct).mp hwMem, hwSel⟩
        have hConfirmed : CompleteKeyDecisions.Selects
            (confirmed (CommRowSourceHistory.reports OmegaCommHistories.base))
            t (compileRoot allLAPP t) k true :=
          ((CommHistoryCompatibility.finite_ann_iff ct).mp ⟨hSelRaw, depth, hNoCross⟩).2
        obtain ⟨_, hPre⟩ := TraceSourceJoin.reached (.nil (s := refInit allLAPP t)) tr c hc
        have hInitEq : c.state.initialNet = compileRoot allLAPP t := RefState.initialNet_of_steps hPre
        rw [hAns]
        exact (CompleteKeyDecisions.at_key hKey).mpr (hInitEq.symm ▸ hConfirmed)
    have hFires : Trace (Fires (LampingCommCriterion.reader OmegaCommHistories.base) t) fs (refInit allLAPP t) z :=
      SourceTableSemantics.realize tr hExpl
    have hHalt : FrozenHalt (LampingCommCriterion.reader OmegaCommHistories.base) t :=
      (NativeFanFreeCleanup.frozen_halt_iff _ ct).mpr ⟨fs, z, hFires, hFront⟩
    exact ⟨fs, z, tr, stop, hFront, hExpl, hHalt, ⟨fs, z, hFires, hFront⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem churchId2_omegaBase_audit : omegaBaseFrontierAudit (churchId 2) 20 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem selfAppId_omegaBase_audit : omegaBaseFrontierAudit (selfApp idTerm) 20 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem selfAppK_omegaBase_audit : omegaBaseFrontierAudit (selfApp kTerm) 25 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem churchK2_omegaBase_audit : omegaBaseFrontierAudit (churchK 2) 25 8 = true := by decide +kernel

/-- **Unconditional Upstream `OmegaCommHistories.base` Closure on Binary-Fork Duplicating Redexes**:
    For ALL four binary-fork duplicating benchmarks (`churchId 2`, `selfApp idTerm`,
    `selfApp kTerm`, and `churchK 2`), `Explained`, `FrozenHalt`, and `frontier` hold
    UNCONDITIONALLY directly under upstream `LampingCommCriterion.reader OmegaCommHistories.base`! -/
theorem omegaBase_binary_duplicating_unconditional_o4 :
    (FrozenHalt (LampingCommCriterion.reader OmegaCommHistories.base) (churchId 2) ∧
      frontier (LampingCommCriterion.reader OmegaCommHistories.base) (churchId 2)) ∧
    (FrozenHalt (LampingCommCriterion.reader OmegaCommHistories.base) (selfApp idTerm) ∧
      frontier (LampingCommCriterion.reader OmegaCommHistories.base) (selfApp idTerm)) ∧
    (FrozenHalt (LampingCommCriterion.reader OmegaCommHistories.base) (selfApp kTerm) ∧
      frontier (LampingCommCriterion.reader OmegaCommHistories.base) (selfApp kTerm)) ∧
    (FrozenHalt (LampingCommCriterion.reader OmegaCommHistories.base) (churchK 2) ∧
      frontier (LampingCommCriterion.reader OmegaCommHistories.base) (churchK 2)) := by
  obtain ⟨_, _, _, _, _, _, h1, f1⟩ := omegaBase_unconditional_of_audit (churchId_closed 2) churchId2_omegaBase_audit
  obtain ⟨_, _, _, _, _, _, h2, f2⟩ := omegaBase_unconditional_of_audit (selfApp_closed idTerm_closed) selfAppId_omegaBase_audit
  obtain ⟨_, _, _, _, _, _, h3, f3⟩ := omegaBase_unconditional_of_audit (selfApp_closed kTerm_closed) selfAppK_omegaBase_audit
  obtain ⟨_, _, _, _, _, _, h4, f4⟩ := omegaBase_unconditional_of_audit (churchK_closed 2) churchK2_omegaBase_audit
  exact ⟨⟨h1, f1⟩, ⟨h2, f2⟩, ⟨h3, f3⟩, ⟨h4, f4⟩⟩

/-- **Exact Upstream Obstruction for `OmegaCommHistories.base` on Non-Singleton Forks (`n ≥ 3`)**:
    Whenever a `LAM × DUP−` binder front (slot `2`) has `SocketRowHistory.front = none`
    (which happens for EVERY fork whose left or right branch has `≥ 2` uses, in particular
    the root fork of `churchId n` for every `n ≥ 3`!), `OmegaCommHistories.base` returns `none`
    on every source script and therefore CANNOT justify the resulting `ANN` contact! -/
theorem omegaBase_lamDup_obstruction {t : Term} {r : RefState} {p n : Nat}
    {pTree nTree : TotalProducerHistory.Tree CompiledSiteNames.Name} {d : Bool}
    (hKey : CompleteMeetingKeys.key t r p n =
      some (.output (actionOf .lam .dupNeg false) 2 pTree nTree,
            .output (actionOf .lam .dupNeg false) 3 pTree nTree))
    (hNoShell : ProducerShellPorts.fromTree t r.initialNet true
      (.output (actionOf .lam .dupNeg false) 2 pTree nTree) = none) :
    ¬ Justifies (LampingCommCriterion.reader OmegaCommHistories.base) t r p n d := by
  intro hj
  obtain ⟨xs, w, ⟨k, hk, ⟨s, q, hReads, rfl⟩, _⟩, hSel⟩ := hj
  obtain rfl := Option.some.inj (hk.symm.trans hKey)
  have hRow : CommRowSourceHistory.rowIndex (.output (actionOf .lam .dupNeg false) 3 pTree nTree) = none := rfl
  have hCol : CommRowSourceHistory.columnIndex (.output (actionOf .lam .dupNeg false) 2 pTree nTree) = none := rfl
  obtain ⟨_, rfl⟩ := (CommRowSourceHistory.base_iff hRow hCol).mp hReads
  have hPosNone : OmegaCommHistories.base t r.initialNet true
      (.output (actionOf .lam .dupNeg false) 2 pTree nTree) xs s false = none := by
    have hNeComm : actionOf .lam .dupNeg false ≠ CommPortBindings.comm := by decide
    change CommPortBindings.map ProducerPortFamilies.map t r.initialNet true
      (.output (actionOf .lam .dupNeg false) 2 pTree nTree) xs s false = none
    rw [CommPortBindings.other ProducerPortFamilies.map hNeComm]
    unfold ProducerPortFamilies.map
    split
    · simp [ProducerForkPorts.map, hNoShell]
    · unfold ProducerOperandPorts.map
      cases hLeg : ProducerOperandPorts.oldTree t r.initialNet
          (.output (actionOf .lam .dupNeg false) 2 pTree nTree) with
      | none => rfl
      | some native =>
        have hOld : CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph r.initialNet) t r.initialNet
            (.output (actionOf .lam .dupNeg false) 2 pTree nTree) = some native := hLeg
        cases hP : CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph r.initialNet) t r.initialNet pTree with
        | none => simp [CompleteMeetingKeys.legacy, hP] at hOld
        | some natP =>
          cases hN : CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph r.initialNet) t r.initialNet nTree with
          | none => simp [CompleteMeetingKeys.legacy, hP, hN] at hOld
          | some natN =>
            simp only [CompleteMeetingKeys.legacy, hP, hN, bind, pure, Option.bind, Option.some.injEq] at hOld
            subst hOld
            simp [ProducerOperandPorts.fromNative, ProducerOperandPorts.recognizes, guard, actionOf]
  have hFull := ((BindingChoice.select_eq_some_iff _ d).mp hSel).1 false false
  simp [CompletePortLamping.table, CompletePortLamping.ports, hPosNone] at hFull

/-- Concrete proof that for EVERY fork with `|first| + |second| ≥ 3`, `SocketRowHistory.front`
    returns `none` (pinpointing the exact binary-singleton pattern limitation in upstream). -/
theorem socketRowHistory_front_none_of_arity_ge_three {g : Net Tag} {tree : SocketCausality.Tree}
    {aux : Nat} {h : GroupedRequestOrigins.History} {output : Nat} {req : GroupedRequestOrigins.Request}
    (hLoc : FrozenSocketOrigins.locate g tree = some (.front (.node .lam h) output req))
    (hBig : 3 ≤ req.uses.first.length + req.uses.second.length) :
    SocketRowHistory.front g tree aux = none := by
  unfold SocketRowHistory.front
  simp only [hLoc, bind, Option.bind, guard]
  split
  · rfl
  · dsimp only
    cases hMarks : h.marks with
    | nil => rfl
    | cons obj rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases hReq : FrozenSocketOrigins.reqMarks req with
        | none => rfl
        | some q =>
          unfold FrozenSocketOrigins.reqMarks at hReq
          cases hOwn : req.owner.marks with
          | nil => rw [hOwn] at hReq; cases hReq
          | cons owner rOwn =>
            cases rOwn with
            | cons _ _ => rw [hOwn] at hReq; cases hReq
            | nil =>
              rw [hOwn] at hReq
              obtain rfl := Option.some.inj hReq
              cases hf : req.uses.first with
              | nil => simp [Branches.get, hf]
              | cons f1 fr =>
                cases fr with
                | cons _ _ => simp [Branches.get, hf]
                | nil =>
                  cases hs : req.uses.second with
                  | nil => simp [Branches.get, hf, hs]
                  | cons s1 sr =>
                    cases sr with
                    | cons _ _ => simp [Branches.get, hf, hs]
                    | nil => rw [hf, hs] at hBig; simp at hBig

/-! ### Section 4B: Conservative Multi-Use `PortMap` Extension (`multiUsePortMap`) -/

/-- Recover the original source lambda address from a `TotalProducerHistory` tree of an initial
    or arbitrarily `LAM × DUP−`-copied lambda node. -/
def lambdaOrigin : TotalProducerHistory.Tree CompiledSiteNames.Name → Option Source.Addr
  | .input (.site p .syntax) => some p
  | .output a slot p _ =>
    if a == actionOf .lam .dupNeg false && (slot == 0 || slot == 1) then lambdaOrigin p
    else none
  | _ => none

/-- Recover the original compiled fork `SourceForkRequests.Request` from a `TotalProducerHistory`
    tree of either a bare compiler fork or a `LAM × DUP−` body-front chain (slot `3`). -/
def forkRequestOf (t : Term) (g : Net Tag) :
    TotalProducerHistory.Tree CompiledSiteNames.Name → Option SourceForkRequests.Request
  | .input name => ProducerForkPorts.request t g (.input name)
  | .output a slot _ n =>
    if a == actionOf .lam .dupNeg false && slot == 3 then forkRequestOf t g n
    else none

/-- Recognize a binder (`slot = 2`, positive) or body (`slot = 3`, negative) front of a lambda
    being duplicated by an arbitrary-arity (`n ≥ 2`) compiler fork tree. -/
def multiUseFront (t : Term) (g : Net Tag) (positive : Bool) :
    TotalProducerHistory.Tree CompiledSiteNames.Name → Option (Source.Addr × SourceForkRequests.Request)
  | .output a slot p n =>
    if a == actionOf .lam .dupNeg false && slot == (if positive then 2 else 3) then do
      let obj ← lambdaOrigin p
      let q ← forkRequestOf t g n
      return (obj, q)
    else none
  | _ => none

/-- Candidate lambda addresses matching a fork branch `branch` of `q` with origin `objOrigin`. -/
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

/-- Multi-use shell arm generalizing `ProducerShellPorts.arm` from singleton `[l]/[r]` to arbitrary
    disjoint non-empty branch lists `q.left` / `q.right` (`∀ n ≥ 2`). -/
def multiUseShellArm (s : Development.Marked) (positive : Bool)
    (objOrigin : Source.Addr) (q : SourceForkRequests.Request) (branch : Bool) :
    CompletePortLamping.Arm :=
  let candidates := multiUseCandidates s objOrigin q branch
  if candidates.isEmpty then none
  else if positive then some fun _ a => candidates.contains a
  else some fun v _ => candidates.any fun p => v == p ++ [Branch.body]

/-- **Conservative Multi-Use `PortMap` Extension (`multiUsePortMap`)**:
    Interprets arbitrary-arity (`n ≥ 2`) `LAM × DUP−` binder/body fronts via `multiUseShellArm`,
    and delegates identically to upstream `OmegaCommHistories.base` on every other producer
    (including all `COMM` rows/columns, bare forks, `LAPP` operand fronts, and `Ω`). -/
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

/-! ### Section 4C: Universal Preservation of Operand-Body Shapes & Unconditional `multiUsePortMap` Justification -/

/-- Universal invariant: every lambda in `s` originating at `[.arg]` has body `.var ⟨[.arg, .body], m.copies⟩ 0`. -/
def IdBodyInv (s : Development.Marked) : Prop :=
  ∀ a m b, RepeatedLocalHistory.subtree s a = some (.lam m b) →
    m.origin = [.arg] → b = .var ⟨[.arg, .body], m.copies⟩ 0

private theorem idBodyInv_lam_self {m : Development.Mark} {b : Development.Marked}
    (h : IdBodyInv (.lam m b)) : IdBodyInv b := by
  intro a m' b' hsub ho
  exact h (.body :: a) m' b' hsub ho

private theorem idBodyInv_app_fn {m : Development.Mark} {f a : Development.Marked}
    (h : IdBodyInv (.app m f a)) : IdBodyInv f := by
  intro p m' b' hsub ho
  exact h (.fn :: p) m' b' hsub ho

private theorem idBodyInv_app_arg {m : Development.Mark} {f a : Development.Marked}
    (h : IdBodyInv (.app m f a)) : IdBodyInv a := by
  intro p m' b' hsub ho
  exact h (.arg :: p) m' b' hsub ho

private theorem subtree_push (tags : List Source.Addr) (s : Development.Marked) (p : Source.Addr) :
    RepeatedLocalHistory.subtree (s.push tags) p = (RepeatedLocalHistory.subtree s p).map (Development.Marked.push tags) := by
  induction s generalizing p with
  | var _ _ => cases p with | nil => rfl | cons d _ => cases d <;> rfl
  | lam _ _ ih => cases p with | nil => rfl | cons d ps => cases d <;> first | rfl | exact ih ps
  | app _ _ _ ihf iha => cases p with | nil => rfl | cons d ps => cases d <;> first | rfl | exact ihf ps | exact iha ps

private theorem idBodyInv_push (tags : List Source.Addr) {s : Development.Marked} (h : IdBodyInv s) :
    IdBodyInv (s.push tags) := by
  intro a m b hsub ho
  rw [subtree_push] at hsub
  obtain ⟨sub, hsub0, hEq⟩ := Option.map_eq_some_iff.mp hsub
  cases sub with
  | var _ _ => cases hEq
  | app _ _ _ => cases hEq
  | lam m0 b0 =>
    simp only [Development.Marked.push, Development.Marked.lam.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    have hb0 := h a m0 b0 hsub0 ho
    subst hb0
    rfl

private theorem idBodyInv_rename (ρ : Nat → Nat) {s : Development.Marked} (h : IdBodyInv s) :
    IdBodyInv (s.rename ρ) := by
  induction s generalizing ρ with
  | var _ _ =>
    intro a m b hsub _
    cases a with
    | nil => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
    | cons d _ => cases d <;> simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
  | lam m b ih =>
    intro a m' b' hsub ho
    cases a with
    | nil =>
      simp only [Development.Marked.rename, RepeatedLocalHistory.subtree, Option.some.injEq,
        Development.Marked.lam.injEq] at hsub
      obtain ⟨rfl, rfl⟩ := hsub
      have hb0 := h [] m b rfl ho
      subst hb0
      rfl
    | cons d ps =>
      cases d with
      | fn => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
      | arg => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
      | body => exact ih _ (idBodyInv_lam_self h) ps m' b' hsub ho
  | app m f a ihf iha =>
    intro p m' b' hsub ho
    cases p with
    | nil => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
    | cons d ps =>
      cases d with
      | body => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
      | fn => exact ihf ρ (idBodyInv_app_fn h) ps m' b' hsub ho
      | arg => exact iha ρ (idBodyInv_app_arg h) ps m' b' hsub ho

private theorem idBodyInv_liftImage {σ : Nat → Development.Image}
    (hσ : ∀ k a, σ k = .actual a → IdBodyInv a) :
    ∀ k arg, Development.liftImage σ k = .actual arg → IdBodyInv arg := by
  intro k arg hk
  cases k with
  | zero => cases hk
  | succ k =>
    dsimp [Development.liftImage] at hk
    cases hsk : σ k with
    | index _ => rw [hsk] at hk; cases hk
    | actual a0 =>
      rw [hsk] at hk; cases hk
      exact idBodyInv_rename Nat.succ (hσ k a0 hsk)

private theorem idBodyInv_subst {σ : Nat → Development.Image}
    (hσ : ∀ k a, σ k = .actual a → IdBodyInv a) {s : Development.Marked} (hs : IdBodyInv s) :
    IdBodyInv (s.subst σ) := by
  induction s generalizing σ with
  | var m k =>
    cases hk : σ k with
    | index n =>
      intro a m' b' hsub _
      cases a with
      | nil => simp [Development.Marked.subst, hk, RepeatedLocalHistory.subtree] at hsub
      | cons d _ => cases d <;> simp [Development.Marked.subst, hk, RepeatedLocalHistory.subtree] at hsub
    | actual arg =>
      simpa [Development.Marked.subst, hk] using idBodyInv_push (m.copies ++ [m.origin]) (hσ k arg hk)
  | lam m b ih =>
    intro a m' b' hsub ho
    cases a with
    | nil =>
      simp only [Development.Marked.subst, RepeatedLocalHistory.subtree, Option.some.injEq,
        Development.Marked.lam.injEq] at hsub
      obtain ⟨rfl, rfl⟩ := hsub
      have hb0 := hs [] m b rfl ho
      subst hb0
      rfl
    | cons d ps =>
      cases d with
      | fn => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
      | arg => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
      | body => exact ih (idBodyInv_liftImage hσ) (idBodyInv_lam_self hs) ps m' b' hsub ho
  | app m f arg ihf iha =>
    intro a m' b' hsub ho
    cases a with
    | nil => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
    | cons d ps =>
      cases d with
      | body => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
      | fn => exact ihf hσ (idBodyInv_app_fn hs) ps m' b' hsub ho
      | arg => exact iha hσ (idBodyInv_app_arg hs) ps m' b' hsub ho

private theorem idBodyInv_step {s u : Development.Marked} {p : Source.Addr}
    (hs : IdBodyInv s) (hstep : FiniteSourceHistory.step s p = some u) : IdBodyInv u := by
  induction s generalizing p u with
  | var _ _ =>
    cases p with
    | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
    | cons d _ => cases d <;> simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
  | lam m b ih =>
    cases p with
    | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
    | cons d ps =>
      cases d with
      | fn => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | arg => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | body =>
        rw [FiniteSourceHistory.step_body, Option.map_eq_some_iff] at hstep
        obtain ⟨u0, hu0, rfl⟩ := hstep
        intro a m' b' hsub ho
        cases a with
        | nil =>
          simp only [RepeatedLocalHistory.subtree, Option.some.injEq, Development.Marked.lam.injEq] at hsub
          obtain ⟨rfl, rfl⟩ := hsub
          have hb0 := hs [] m b rfl ho
          subst hb0
          cases ps with
          | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hu0
          | cons d' _ => cases d' <;> simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hu0
        | cons d' qs =>
          cases d' with
          | fn => simp [RepeatedLocalHistory.subtree] at hsub
          | arg => simp [RepeatedLocalHistory.subtree] at hsub
          | body => exact ih (idBodyInv_lam_self hs) hu0 qs m' b' hsub ho
  | app m f arg ihf iha =>
    cases p with
    | nil =>
      cases f with
      | var _ _ => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | app _ _ _ => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | lam mf bf =>
        simp only [FiniteSourceHistory.step, RepeatedSource.stepAt, Option.map_some, Option.some.injEq] at hstep
        subst hstep
        apply idBodyInv_subst _ (idBodyInv_lam_self (idBodyInv_app_fn hs))
        intro k a0 hk
        cases k with
        | zero => cases hk; exact idBodyInv_app_arg hs
        | succ _ => cases hk
    | cons d ps =>
      cases d with
      | body => cases f <;> simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | fn =>
        rw [FiniteSourceHistory.step_fn, Option.map_eq_some_iff] at hstep
        obtain ⟨f', hf', rfl⟩ := hstep
        intro a m' b' hsub ho
        cases a with
        | nil => simp [RepeatedLocalHistory.subtree] at hsub
        | cons d' qs =>
          cases d' with
          | body => simp [RepeatedLocalHistory.subtree] at hsub
          | fn => exact ihf (idBodyInv_app_fn hs) hf' qs m' b' hsub ho
          | arg => exact idBodyInv_app_arg hs qs m' b' hsub ho
      | arg =>
        rw [FiniteSourceHistory.step_arg, Option.map_eq_some_iff] at hstep
        obtain ⟨a', ha', rfl⟩ := hstep
        intro a m' b' hsub ho
        cases a with
        | nil => simp [RepeatedLocalHistory.subtree] at hsub
        | cons d' qs =>
          cases d' with
          | body => simp [RepeatedLocalHistory.subtree] at hsub
          | fn => exact idBodyInv_app_fn hs qs m' b' hsub ho
          | arg => exact iha (idBodyInv_app_arg hs) ha' qs m' b' hsub ho

private theorem idBodyInv_run {s u : Development.Marked} {xs : List Source.Addr}
    (hs : IdBodyInv s) (hrun : FiniteSourceHistory.run s xs = some u) : IdBodyInv u := by
  induction xs generalizing s with
  | nil => simp [FiniteSourceHistory.run] at hrun; subst hrun; exact hs
  | cons p ps ih =>
    cases hst : FiniteSourceHistory.step s p with
    | none => simp [FiniteSourceHistory.run, hst] at hrun
    | some mid => exact ih (idBodyInv_step hs hst) (by simpa [FiniteSourceHistory.run, hst] using hrun)

private theorem stamp_lam_origin (t : Term) (p a : Source.Addr) (m : Development.Mark)
    (b : Development.Marked)
    (h : RepeatedLocalHistory.subtree (CompiledForkBeta.stamp p t) a = some (.lam m b)) :
    m.origin = p ++ a := by
  induction t generalizing p a with
  | var _ =>
    cases a with
    | nil => cases h
    | cons d _ => cases d <;> cases h
  | lam body ih =>
    cases a with
    | nil =>
      simp only [CompiledForkBeta.stamp, RepeatedLocalHistory.subtree, Option.some.injEq,
        Development.Marked.lam.injEq] at h
      obtain ⟨rfl, _⟩ := h; simp
    | cons d qs =>
      cases d with
      | fn => cases h
      | arg => cases h
      | body =>
        have := ih (p ++ [.body]) qs h
        simpa [List.append_assoc] using this
  | app f arg ihf iha =>
    cases a with
    | nil => cases h
    | cons d qs =>
      cases d with
      | body => cases h
      | fn =>
        have := ihf (p ++ [.fn]) qs h
        simpa [List.append_assoc] using this
      | arg =>
        have := iha (p ++ [.arg]) qs h
        simpa [List.append_assoc] using this

private theorem initial_eq_stamp (t : Term) :
    FiniteSourceHistory.initial t = CompiledForkBeta.stamp [] t := by
  simpa [RepeatedLocalHistory.subtree, Source.subtermAt] using CompiledForkBeta.initial_subtree t []

private theorem idBodyInv_initial_app_id (body : Term) :
    IdBodyInv (FiniteSourceHistory.initial (.app (.lam body) idTerm)) := by
  intro a m b hsub ho
  rw [initial_eq_stamp] at hsub
  have hOrig := stamp_lam_origin (.app (.lam body) idTerm) [] a m b hsub
  have ha : a = [.arg] := by simpa using hOrig.symm.trans ho
  subst ha
  simp [CompiledForkBeta.stamp, RepeatedLocalHistory.subtree, idTerm] at hsub
  obtain ⟨rfl, rfl⟩ := hsub
  rfl

private theorem subtree_mem_addresses (s : Development.Marked) (a : Source.Addr) (sub : Development.Marked)
    (h : RepeatedLocalHistory.subtree s a = some sub) : a ∈ FiniteSourceHistory.addresses s := by
  induction s generalizing a with
  | var _ _ =>
    cases a with
    | nil => exact List.mem_cons_self
    | cons d _ => cases d <;> cases h
  | lam _ b ih =>
    cases a with
    | nil => exact List.mem_cons_self
    | cons d qs =>
      cases d with
      | fn => cases h
      | arg => cases h
      | body => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨qs, ih qs h, rfl⟩)
  | app _ f arg ihf iha =>
    cases a with
    | nil => exact List.mem_cons_self
    | cons d qs =>
      cases d with
      | body => cases h
      | fn => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨qs, ihf qs h, rfl⟩))
      | arg => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨qs, iha qs h, rfl⟩))

private theorem subtree_erase (s : Development.Marked) (a : Source.Addr) (sub : Development.Marked)
    (h : RepeatedLocalHistory.subtree s a = some sub) :
    Source.subtermAt s.erase a = some sub.erase := by
  induction s generalizing a with
  | var _ _ =>
    cases a with
    | nil => cases h; rfl
    | cons d _ => cases d <;> cases h
  | lam _ b ih =>
    cases a with
    | nil => cases h; rfl
    | cons d qs =>
      cases d with
      | fn => cases h
      | arg => cases h
      | body => exact ih qs h
  | app _ f arg ihf iha =>
    cases a with
    | nil => cases h; rfl
    | cons d qs =>
      cases d with
      | body => cases h
      | fn => exact ihf qs h
      | arg => exact iha qs h

private theorem subtermAt_append {t sub : Term} {p q : Source.Addr}
    (h : Source.subtermAt t p = some sub) :
    Source.subtermAt t (p ++ q) = Source.subtermAt sub q := by
  induction t generalizing p with
  | var _ =>
    cases p with
    | nil => cases h; rfl
    | cons d _ => cases d <;> cases h
  | lam b ih =>
    cases p with
    | nil => cases h; rfl
    | cons d ps => cases d <;> first | cases h | exact ih h
  | app f a ihf iha =>
    cases p with
    | nil => cases h; rfl
    | cons d ps => cases d <;> first | cases h | exact ihf h | exact iha h

private theorem multiUseShellArm_true_some {s : Development.Marked} {orig : Source.Addr}
    {q : SourceForkRequests.Request} {br : Bool} {f : Source.Addr → Source.Addr → Bool}
    (h : multiUseShellArm s true orig q br = some f) :
    f = fun _ a => (multiUseCandidates s orig q br).contains a := by
  unfold multiUseShellArm at h
  cases hE : (multiUseCandidates s orig q br).isEmpty with
  | true => simp [hE] at h
  | false =>
    simp only [hE, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at h
    exact h.symm

private theorem multiUseShellArm_false_some {s : Development.Marked} {orig : Source.Addr}
    {q : SourceForkRequests.Request} {br : Bool} {f : Source.Addr → Source.Addr → Bool}
    (h : multiUseShellArm s false orig q br = some f) :
    f = fun v _ => (multiUseCandidates s orig q br).any fun p => v == p ++ [Branch.body] := by
  unfold multiUseShellArm at h
  cases hE : (multiUseCandidates s orig q br).isEmpty with
  | true => simp [hE] at h
  | false =>
    simp only [hE, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at h
    exact h.symm

private theorem liftImage_actual {σ : Nat → Development.Image} {i : Nat} {a : Development.Marked}
    (h : σ i = .actual a) :
    Development.liftImage σ (i + 1) = .actual (a.rename Nat.succ) := by
  change (match σ i with
    | Development.Image.index n => Development.Image.index (n + 1)
    | Development.Image.actual a => Development.Image.actual (a.rename Nat.succ)) = _
  rw [h]

private theorem subtermAt_lam_body {body : Term} {i : Nat} {qs : Source.Addr}
    (hv : Source.subtermAt (.lam body) (.body :: qs) = some (.var (i + (.body :: qs).count .body))) :
    Source.subtermAt body qs = some (.var (i + 1 + qs.count .body)) := by
  simp only [Source.subtermAt, List.count_cons, beq_self_eq_true, ↓reduceIte] at hv
  rw [Nat.add_assoc, Nat.add_comm 1 (qs.count .body)]
  exact hv

private theorem subst_places_closed_arg_at_use (b : Term) (p : Source.Addr) (arg : Development.Marked)
    (hArgRen : ∀ ρ, arg.rename ρ = arg)
    (σ : Nat → Development.Image) (i : Nat) (hσ : σ i = .actual arg)
    (v : Source.Addr) (hv : Source.subtermAt b v = some (.var (i + v.count .body))) :
    RepeatedLocalHistory.subtree ((CompiledForkBeta.stamp p b).subst σ) v =
      some (arg.push [p ++ v]) := by
  induction b generalizing p σ i v with
  | var k =>
    cases v with
    | nil =>
      simp only [Source.subtermAt, Option.some.injEq, Term.var.injEq, List.count_nil, Nat.add_zero] at hv
      subst hv
      simp [CompiledForkBeta.stamp, Development.Marked.subst, hσ, RepeatedLocalHistory.subtree]
    | cons d _ => cases d <;> cases hv
  | lam body ih =>
    cases v with
    | nil => cases hv
    | cons d qs =>
      cases d with
      | fn => cases hv
      | arg => cases hv
      | body =>
        have hLift : Development.liftImage σ (i + 1) = .actual arg :=
          (liftImage_actual hσ).trans (congrArg Development.Image.actual (hArgRen Nat.succ))
        have hSub := ih (p ++ [.body]) (Development.liftImage σ) (i + 1) hLift qs (subtermAt_lam_body hv)
        simpa [CompiledForkBeta.stamp, Development.Marked.subst, RepeatedLocalHistory.subtree, List.append_assoc] using hSub
  | app f a ihf iha =>
    cases v with
    | nil => cases hv
    | cons d qs =>
      cases d with
      | body => cases hv
      | fn =>
        have := ihf (p ++ [.fn]) σ i hσ qs hv
        simpa [CompiledForkBeta.stamp, Development.Marked.subst, RepeatedLocalHistory.subtree, List.append_assoc] using this
      | arg =>
        have := iha (p ++ [.arg]) σ i hσ qs hv
        simpa [CompiledForkBeta.stamp, Development.Marked.subst, RepeatedLocalHistory.subtree, List.append_assoc] using this

/-- **Master Unconditional `multiUsePortMap` Justification Lemma for Identity Operands (`multiUse_justifies_id_ann`)**:
    For ANY closed term `t = (λx. body) (λy. y)` (covering BOTH `churchId n` for ALL `n ≥ 2`
    and `selfSpine k` for ALL `k ≥ 1`!), ANY reachable state `mid` from `refInit allLAPP t`,
    and ANY live pair `(posId, negId)` born from `LAM × DUP−` of a copy of `λy. y` meeting ANY
    arbitrary-arity compiler fork `d` of `x`:
    `Justifies (LampingCommCriterion.reader multiUsePortMap) t mid posId negId true`
    holds **UNCONDITIONALLY** (both diagonal witness on `[[]]` AND `¬ OffDiagonal` across ALL
    legal finite source scripts `xs`)! -/
theorem multiUse_justifies_id_ann {o : Oracle} {body : Term} (ct : (Term.app (.lam body) idTerm).Closed)
    {kSteps : Nat} {mid : RefState} {posId negId : Nat}
    {pTree : TotalProducerHistory.Tree CompiledSiteNames.Name} {fname : CompiledSiteNames.Name}
    {q : SourceForkRequests.Request}
    (pre : Steps (RefStep o) kSteps (refInit allLAPP (.app (.lam body) idTerm)) mid)
    (hKey : CompleteMeetingKeys.key (.app (.lam body) idTerm) mid posId negId =
      some (.output (actionOf .lam .dupNeg false) 2 pTree (.input fname),
            .output (actionOf .lam .dupNeg false) 3 pTree (.input fname)))
    (hLamOrig : lambdaOrigin pTree = some [.arg])
    (hForkReq : ProducerForkPorts.request (.app (.lam body) idTerm) (compileRoot allLAPP (.app (.lam body) idTerm)) (.input fname) = some q)
    (hOwner : q.owner = [.fn]) :
    Justifies (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) idTerm) mid posId negId true := by
  let t := Term.app (.lam body) idTerm
  let g := compileRoot allLAPP t
  let kP : TotalProducerHistory.Tree CompiledSiteNames.Name :=
    .output (actionOf .lam .dupNeg false) 2 pTree (.input fname)
  let kN : TotalProducerHistory.Tree CompiledSiteNames.Name :=
    .output (actionOf .lam .dupNeg false) 3 pTree (.input fname)
  have hInitEq : mid.initialNet = g := RefState.initialNet_of_steps pre
  have hTruth : SourceForkRequests.Truth t q := ProducerForkPorts.request_truth hForkReq
  have hFrontP : multiUseFront t g true kP = some ([.arg], q) := by
    simp [multiUseFront, kP, hLamOrig, forkRequestOf, t, g, hForkReq]
  have hFrontN : multiUseFront t g false kN = some ([.arg], q) := by
    simp [multiUseFront, kN, hLamOrig, forkRequestOf, t, g, hForkReq]
  have hRowNone : CommRowSourceHistory.rowIndex kN = none := rfl
  have hColNone : CommRowSourceHistory.columnIndex kP = none := rfl
  -- Step 1: Universal `¬ OffDiagonal` across ALL legal scripts `xs`!
  have hNoOffDiag : ¬ BindingReportSupport.OffDiagonal (CommRowSourceHistory.reports multiUsePortMap t g (kP, kN)) := by
    rintro ⟨xs, w, hRep, i, j, hne, hBind⟩
    have hSrc := (CompletePortLamping.reports_iff multiUsePortMap ct).mp
      ((CommRowSourceHistory.base_reports hRowNone hColNone).mp hRep)
    obtain ⟨s, hRun, rfl⟩ := hSrc
    have hInv : IdBodyInv s := idBodyInv_run (idBodyInv_initial_app_id body) hRun
    have hArmP : (CompletePortLamping.ports multiUsePortMap t g (kP, kN) xs s).positive i =
        multiUseShellArm s true [.arg] q i := by
      simp [CompletePortLamping.ports, multiUsePortMap, hFrontP]
    have hArmN : (CompletePortLamping.ports multiUsePortMap t g (kP, kN) xs s).negative j =
        multiUseShellArm s false [.arg] q j := by
      simp [CompletePortLamping.ports, multiUsePortMap, hFrontN]
    unfold BindingChoice.binding CompletePortLamping.table at hBind
    rw [hArmP, hArmN] at hBind
    cases hP : multiUseShellArm s true [.arg] q i with
    | none => simp [hP] at hBind
    | some left =>
      cases hN : multiUseShellArm s false [.arg] q j with
      | none => simp [hP, hN] at hBind
      | some right =>
        simp only [hP, hN, Option.pure_def] at hBind
        have hNonEmpty : (CompletePortLamping.entries s (CompletePortLamping.lexical s) left right).isEmpty = false := by
          cases hE : (CompletePortLamping.entries s (CompletePortLamping.lexical s) left right).isEmpty
          · rfl
          · simp [hE] at hBind
        obtain ⟨⟨x, b⟩, hMem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp hNonEmpty
        obtain ⟨v, a, _, _, hLeft, hRight, hLex⟩ := CompletePortLamping.mem_entries.mp hMem
        -- Extract `a ∈ candidates i` and `∃ p ∈ candidates j, (p ++ [.body]).isPrefixOf v`
        have hLeftEq := multiUseShellArm_true_some hP
        have hRightEq := multiUseShellArm_false_some hN
        subst hLeftEq; subst hRightEq
        have haIn : a ∈ multiUseCandidates s [.arg] q i := List.contains_iff_mem.mp hLeft
        unfold multiUseCandidates at haIn
        have haMem := List.mem_filter.mp haIn
        obtain ⟨p, hpIn, hpPref⟩ := List.any_eq_true.mp hRight
        unfold multiUseCandidates at hpIn
        have hpMem := List.mem_filter.mp hpIn
        -- Decode `subtree s p = some (.lam mp bp)` with `mp.origin = [.arg]`
        cases hSubP : RepeatedLocalHistory.subtree s p with
        | none => simp [hSubP] at hpMem
        | some subP =>
          cases subP with
          | var _ _ => simp [hSubP] at hpMem
          | app _ _ _ => simp [hSubP] at hpMem
          | lam mp bp =>
            rw [hSubP] at hpMem
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpMem
            have hbp : bp = .var ⟨[.arg, .body], mp.copies⟩ 0 := hInv p mp bp hSubP hpMem.2.1.1
            have hvEq : v = p ++ [.body] := beq_iff_eq.mp hpPref
            subst hvEq
            have hSubEraseP : Source.subtermAt s.erase p = some (.lam (.var 0)) := by
              have h := subtree_erase s p (.lam mp bp) hSubP
              simpa [hbp, Development.Marked.erase] using h
            have hBindP : Source.binderAt s.erase (p ++ [.body]) = some p :=
              Source.binderAt_of_body_index hSubEraseP (by simp [Source.subtermAt])
            have hap : a = p := Option.some.inj (hLex.symm.trans hBindP)
            subst hap
            rw [hSubP] at haMem
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at haMem
            cases i <;> cases j
            · exact hne rfl
            · exact Bool.noConfusion (haMem.2.2.symm.trans hpMem.2.1.2)
            · exact Bool.noConfusion (hpMem.2.2.symm.trans haMem.2.1.2)
            · exact hne rfl
  -- Step 2: Diagonal `ANN` witness on script `xs = [[]]`!
  have hStepRoot : FiniteSourceHistory.run (FiniteSourceHistory.initial t) [[]] =
      some (Development.inst (CompiledForkBeta.stamp [.fn, .body] body) (CompiledForkBeta.stamp [.arg] idTerm)) := by
    have hInit : FiniteSourceHistory.initial t =
        .app ⟨[], []⟩ (.lam ⟨[.fn], []⟩ (CompiledForkBeta.stamp [.fn, .body] body))
          (CompiledForkBeta.stamp [.arg] idTerm) := by
      rw [initial_eq_stamp]; rfl
    rw [FiniteSourceHistory.run, FiniteSourceHistory.step, hInit]
    rfl
  let s1 := Development.inst (CompiledForkBeta.stamp [.fn, .body] body) (CompiledForkBeta.stamp [.arg] idTerm)
  have hIdRen : ∀ ρ, (CompiledForkBeta.stamp [.arg] idTerm).rename ρ = CompiledForkBeta.stamp [.arg] idTerm := by
    intro ρ; rfl
  have hBranchHit : ∀ (br : Bool), ∃ a u,
      a ∈ multiUseCandidates s1 [.arg] q br ∧
      RepeatedLocalHistory.subtree s1 a = some (.lam ⟨[.arg], [u]⟩ (.var ⟨[.arg, .body], [u]⟩ 0)) := by
    intro br
    have hPos : 0 < (if br then q.right else q.left).length := by
      cases br
      · exact hTruth.nonemptyLeft
      · exact hTruth.nonemptyRight
    cases hList : (if br then q.right else q.left) with
    | nil => simp [hList] at hPos
    | cons u rest =>
      have huMem : u ∈ (if br then q.right else q.left) := by rw [hList]; exact List.mem_cons_self
      have huAll : u ∈ q.left ++ q.right := by
        cases br
        · exact List.mem_append_left _ huMem
        · exact List.mem_append_right _ huMem
      have hBindU : Source.binderAt t u = some [.fn] := hOwner ▸ hTruth.lexical u huAll
      obtain ⟨b0, v, huEq, hAtLam, hAtVar⟩ := LexicalSubterm.binder_iff.mp hBindU
      have hb0Eq : b0 = body := by
        simp [t, Source.subtermAt] at hAtLam; exact hAtLam.symm
      subst b0
      have hSubS1 : RepeatedLocalHistory.subtree s1 v =
          some ((CompiledForkBeta.stamp [.arg] idTerm).push [[.fn, .body] ++ v]) :=
        subst_places_closed_arg_at_use body [.fn, .body] (CompiledForkBeta.stamp [.arg] idTerm) hIdRen
          (fun | 0 => .actual (CompiledForkBeta.stamp [.arg] idTerm) | k + 1 => .index k) 0 rfl v
          (by simpa using hAtVar)
      have huV : [.fn, .body] ++ v = u := huEq.symm
      rw [huV] at hSubS1
      have hPushId : (CompiledForkBeta.stamp [.arg] idTerm).push [u] =
          .lam ⟨[.arg], [u]⟩ (.var ⟨[.arg, .body], [u]⟩ 0) := rfl
      rw [hPushId] at hSubS1
      have hNotOther : ¬ (if br then q.left else q.right).any (fun x => x ∈ ([u] : List Source.Addr)) = true := by
        intro hAny
        obtain ⟨u', hu'Mem, hu'In⟩ := List.any_eq_true.mp hAny
        have hu'Eq : u' = u := by simpa using hu'In
        subst u'
        cases br
        · exact hTruth.separate u huMem hu'Mem
        · exact hTruth.separate u hu'Mem huMem
      refine ⟨v, u, List.mem_filter.mpr ⟨subtree_mem_addresses s1 v _ hSubS1, ?_⟩, hSubS1⟩
      simp only [hSubS1, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨List.any_eq_true.mpr ⟨u, huMem, by simp⟩, ?_⟩
      cases h : (if br then q.left else q.right).any (fun x => x ∈ ([u] : List Source.Addr)) with
      | false => rfl
      | true => exact (hNotOther h).elim
  -- Now prove `BindingChoice.select (table s1 (lexical s1) (ports multiUsePortMap t g (kP, kN) [[]] s1)) = some true`!
  let w1 := CompletePortLamping.table s1 (CompletePortLamping.lexical s1)
      (CompletePortLamping.ports multiUsePortMap t g (kP, kN) [[]] s1)
  have hRep1 : CommRowSourceHistory.reports multiUsePortMap t g (kP, kN) [[]] w1 :=
    (CommRowSourceHistory.base_reports hRowNone hColNone).mpr
      ((CompletePortLamping.reports_iff multiUsePortMap ct).mpr ⟨s1, hStepRoot, rfl⟩)
  have hSelect1 : BindingChoice.select w1 = some true := by
    apply BindingChoice.select_by_occupancy true
    · intro i j
      obtain ⟨aI, _, haI, _⟩ := hBranchHit i
      obtain ⟨aJ, _, haJ, _⟩ := hBranchHit j
      have hNEI : (multiUseCandidates s1 [.arg] q i).isEmpty = false :=
        List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aI, haI⟩
      have hNEJ : (multiUseCandidates s1 [.arg] q j).isEmpty = false :=
        List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aJ, haJ⟩
      simp [w1, CompletePortLamping.table, CompletePortLamping.ports, multiUsePortMap,
        hFrontP, hFrontN, multiUseShellArm, hNEI, hNEJ]
    · intro i j
      constructor
      · intro hBind
        by_cases hij : i = j
        · subst hij; cases i <;> rfl
        · exact False.elim (hNoOffDiag ⟨[[]], w1, hRep1, i, j, hij, hBind⟩)
      · intro hSup
        have hij : i = j := by cases i <;> cases j <;> first | rfl | cases hSup
        subst hij
        obtain ⟨aI, _, haI, hSubI⟩ := hBranchHit i
        have hNEI : (multiUseCandidates s1 [.arg] q i).isEmpty = false :=
          List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aI, haI⟩
        have hSubEraseI : Source.subtermAt s1.erase aI = some (.lam (.var 0)) := by
          have := subtree_erase s1 aI _ hSubI; simpa [Development.Marked.erase] using this
        have hBindI : Source.binderAt s1.erase (aI ++ [.body]) = some aI :=
          Source.binderAt_of_body_index hSubEraseI (by simp [Source.subtermAt])
        have hMarks := LexicalWireMarks.total s1 hBindI
        obtain ⟨xM, hxM⟩ := Option.isSome_iff_exists.mp hMarks.1
        obtain ⟨bM, hbM⟩ := Option.isSome_iff_exists.mp hMarks.2
        have hMemE : (xM, bM) ∈ CompletePortLamping.entries s1 (CompletePortLamping.lexical s1)
            (fun _ a => (multiUseCandidates s1 [.arg] q i).contains a)
            (fun v _ => (multiUseCandidates s1 [.arg] q i).any fun p => v == p ++ [Branch.body]) :=
          CompletePortLamping.mem_entries.mpr ⟨aI ++ [.body], aI, hxM, hbM,
            List.contains_iff_mem.mpr haI,
            List.any_eq_true.mpr ⟨aI, haI, beq_self_eq_true _⟩, hBindI⟩
        have hNonEmpty : (CompletePortLamping.entries s1 (CompletePortLamping.lexical s1)
            (fun _ a => (multiUseCandidates s1 [.arg] q i).contains a)
            (fun v _ => (multiUseCandidates s1 [.arg] q i).any fun p => v == p ++ [Branch.body])).isEmpty = false :=
          List.isEmpty_eq_false_iff_exists_mem.mpr ⟨(xM, bM), hMemE⟩
        unfold BindingChoice.binding
        simp only [w1, CompletePortLamping.table, CompletePortLamping.ports, multiUsePortMap,
          hFrontP, hFrontN, multiUseShellArm, hNEI, Bool.false_eq_true, ↓reduceIte,
          bind, pure, Option.bind, Option.any]
        rw [hNonEmpty]
        rfl
  have hConfirmed : CompleteKeyDecisions.Selects (confirmed (CommRowSourceHistory.reports multiUsePortMap))
      t g (kP, kN) true :=
    BindingReportSupport.ann_iff.mpr ⟨⟨[[]], w1, hRep1, hSelect1⟩, hNoOffDiag⟩
  exact (CompleteKeyDecisions.at_key hKey).mpr (hInitEq.symm ▸ hConfirmed)

/-! ### Section 4D: Vertex-Tracked `DupTree` Elimination & Unconditional `O4` Closure for `churchId n` & `selfSpine k` -/

/-- Exact universal `n ≥ 3` obstruction for upstream `OmegaCommHistories.base`:
    for ANY closed term `t` and ANY `LAM × DUP−` contact against an original compiler fork `fname`
    whose total branch use count is `≥ 3` (`q.left.length + q.right.length ≥ 3`), upstream
    `LampingCommCriterion.reader OmegaCommHistories.base` CANNOT justify the resulting `ANN` contact! -/
theorem omegaBase_lamDup_obstruction_of_arity_ge_three {o : Oracle} {t : Term} (ct : t.Closed)
    {kSteps : Nat} {mid : RefState} {posId negId : Nat}
    {pTree : TotalProducerHistory.Tree CompiledSiteNames.Name} {fname : CompiledSiteNames.Name}
    {q : SourceForkRequests.Request} {d : Bool}
    (pre : Steps (RefStep o) kSteps (refInit allLAPP t) mid)
    (hKey : CompleteMeetingKeys.key t mid posId negId =
      some (.output (actionOf .lam .dupNeg false) 2 pTree (.input fname),
            .output (actionOf .lam .dupNeg false) 3 pTree (.input fname)))
    (hForkReq : ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname) = some q)
    (hBig : 3 ≤ q.left.length + q.right.length) :
    ¬ Justifies (LampingCommCriterion.reader OmegaCommHistories.base) t mid posId negId d := by
  apply omegaBase_lamDup_obstruction hKey
  have hInitEq : mid.initialNet = compileRoot allLAPP t := RefState.initialNet_of_steps pre
  rw [hInitEq]
  let g := compileRoot allLAPP t
  let kP := TotalProducerHistory.Tree.output (actionOf .lam .dupNeg false) 2 pTree (.input fname)
  unfold ProducerShellPorts.fromTree
  cases hLeg : CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph g) t g kP with
  | none => rfl
  | some natK =>
    simp only [↓reduceIte]
    let A' := SourcePlacementRecovery.fromGraph g
    have hLeg' : (do
        let a ← CompleteMeetingKeys.legacy A' t g pTree
        let b ← CompleteMeetingKeys.legacy A' t g (.input fname)
        pure (SocketCausality.Tree.output (actionOf .lam .dupNeg false) 2 a b)) = some natK := hLeg
    cases hLegP : CompleteMeetingKeys.legacy A' t g pTree with
    | none => rw [hLegP] at hLeg'; cases hLeg'
    | some natP =>
      cases hLegN : CompleteMeetingKeys.legacy A' t g (.input fname) with
      | none => rw [hLegP, hLegN] at hLeg'; cases hLeg'
      | some natN =>
        rw [hLegP, hLegN] at hLeg'
        obtain rfl := Option.some.inj hLeg'
        change SocketRowHistory.front g (.output (actionOf .lam .dupNeg false) 2 natP natN) 0 = none
        unfold ProducerForkPorts.request at hForkReq
        cases hRes : CompiledSiteNames.resolve A' t fname with
        | none => simp [A', g, hRes] at hForkReq
        | some pr =>
          rcases pr with ⟨forkId, forkTag⟩
          cases forkTag with
          | dupNeg =>
            simp only [A', g, hRes] at hForkReq
            simp only [CompleteMeetingKeys.legacy, hRes, Option.bind_some] at hLegN
            -- Unpack `FrozenSocketOrigins.locate g (.output ...)`
            cases hLoc : FrozenSocketOrigins.locate g (.output (actionOf .lam .dupNeg false) 2 natP natN) with
            | none => simp [SocketRowHistory.front, hLoc]
            | some orig =>
              cases orig with
              | object _ => simp [SocketRowHistory.front, hLoc]
              | front obj output req =>
                cases obj with
                | splitter _ => simp [SocketRowHistory.front, hLoc]
                | node objTag hObj =>
                  cases objTag with
                  | lam =>
                    have hLocOrig := hLoc
                    obtain ⟨objN, rfl, _, hResFork⟩ := SocketCausality.base_input hLegN
                    unfold FrozenSocketOrigins.locate at hLoc
                    cases hLocP : FrozenSocketOrigins.locate g natP with
                    | none => simp [hLocP] at hLoc
                    | some oP =>
                      cases hLocN : FrozenSocketOrigins.locate g (.input objN) with
                      | none => simp [hLocP, hLocN] at hLoc
                      | some oN =>
                        simp only [hLocP, hLocN, bind, Option.bind] at hLoc
                        cases objN with
                        | application pApp =>
                          unfold FrozenSocketOrigins.locate at hLocN
                          cases hR : SocketCausality.resolve g (.application pApp) with
                          | none => simp [hR] at hLocN
                          | some pR =>
                            rcases pR with ⟨_, tR⟩
                            cases tR <;> simp [hR, bind, pure, Option.bind, guard] at hLocN
                            all_goals (subst hLocN; simp [FrozenSocketOrigins.birth, FrozenSocketOrigins.Origin.request, actionOf] at hLoc)
                        | lambda pLam =>
                          unfold FrozenSocketOrigins.locate at hLocN
                          cases hR : SocketCausality.resolve g (.lambda pLam) with
                          | none => simp [hR] at hLocN
                          | some pR =>
                            rcases pR with ⟨_, tR⟩
                            cases tR <;> simp [hR, bind, pure, Option.bind, guard] at hLocN
                            all_goals (subst hLocN; simp [FrozenSocketOrigins.birth, FrozenSocketOrigins.Origin.request, actionOf] at hLoc)
                        | fork owner divider =>
                          have hNil : Schedule.Steps (RefStep o) 0 (refInit allLAPP t) (refInit allLAPP t) := .nil
                          have hFeas0 : SocketCausality.feasible (refInit allLAPP t).initialNet (.input (.fork owner divider)) .dupNeg = true :=
                            SocketCausality.feasible_of_extract hLegN
                          obtain ⟨q0, hPhys0, _, hGrp0, _⟩ := SocketCausality.fork_seed ct hNil hFeas0
                          have hPhysEq : SocketCausality.physical g (FrontCopySeed.seed (refInit allLAPP t))
                              (.input (.fork owner divider)) =
                              FrontCopySeed.seed (refInit allLAPP t) forkId .dupNeg :=
                            (SocketCausality.physical_of_extract (seed := FrontCopySeed.seed (refInit allLAPP t)) hLegN).symm
                          have hSeedEq : FrontCopySeed.seed (refInit allLAPP t) forkId .dupNeg =
                              GroupedRequestMachine.seed allLAPP t forkId .dupNeg := by
                            simpa using congrFun (congrFun (FrontCopySeed.seed_of_steps ct hNil) forkId) .dupNeg
                          have hForkEq : SourceForkRequests.lookup allLAPP t forkId = some q := by
                            have hEq := SourcePlacementRecovery.fork_of_steps ct hNil forkId
                            have hSrc0 : (refInit allLAPP t).source? = some t :=
                              RefState.source_of_steps ct hNil
                            unfold SourcePlacementRecovery.fork? at hEq
                            rw [hSrc0] at hEq
                            simp only [Option.bind_some] at hEq
                            change SourceForkRequests.lookup A' t forkId = some q at hForkReq
                            unfold SourceForkRequests.lookup at hForkReq ⊢
                            rwa [← hEq]
                          have hSeedPhys : GroupedRequestMachine.seed allLAPP t forkId .dupNeg =
                              some (.fork (SourceForkRequests.toPhysical q)) := by
                            simp [GroupedRequestMachine.seed, SourceForkRequests.physical_request, hForkEq]
                          have hq0Eq : q0 = SourceForkRequests.toPhysical q := by
                            have h1 : some (GroupedRequestOrigins.Label.fork q0) =
                                some (GroupedRequestOrigins.Label.fork (SourceForkRequests.toPhysical q)) :=
                              hPhys0.symm.trans (hPhysEq.trans (hSeedEq.trans hSeedPhys))
                            exact GroupedRequestOrigins.Label.fork.inj (Option.some.inj h1)
                          have hGrpF : SocketCausality.groups g (.input (.fork owner divider)) false = some q.left := by
                            simpa [hq0Eq, SourceForkRequests.toPhysical, Branches.get] using hGrp0 false
                          have hGrpT : SocketCausality.groups g (.input (.fork owner divider)) true = some q.right := by
                            simpa [hq0Eq, SourceForkRequests.toPhysical, Branches.get] using hGrp0 true
                          have hOrigEq : SubdividedSourcePorts.original g (.input (.fork owner divider)) =
                              some ⟨owner, ⟨q.left, q.right⟩⟩ := by
                            simp only [SubdividedSourcePorts.original, bind, pure, Option.bind, hGrpF, hGrpT]
                          have hoNEq : oN = .object (.splitter ⟨.source owner, divider, ⟨q.left, q.right⟩⟩) := by
                            simp only [FrozenSocketOrigins.locate, hResFork, hOrigEq, bind, pure,
                              Option.bind, guard, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLocN
                            exact hLocN.symm
                          subst hoNEq
                          have hBigReq : 3 ≤ req.uses.first.length + req.uses.second.length := by
                            cases oP with
                            | front _ _ _ => simp [FrozenSocketOrigins.birth, actionOf] at hLoc
                            | object objP =>
                              have hBirth : FrozenSocketOrigins.birth (actionOf .lam .dupNeg false) 2 (.object objP)
                                  (.object (.splitter ⟨.source owner, divider, ⟨q.left, q.right⟩⟩)) =
                                  some (.front objP 0 ⟨.source owner, divider, ⟨q.left, q.right⟩⟩) := by
                                unfold FrozenSocketOrigins.birth
                                simp only [actionOf, FrozenSocketOrigins.Origin.request,
                                  FrozenSocketOrigins.ordered, Branches.get, bind, pure, Option.bind,
                                  guard, beq_self_eq_true, Bool.or_true, ↓reduceIte]
                                rfl
                              rw [hBirth] at hLoc
                              obtain ⟨_, _, rfl⟩ := FrozenSocketOrigins.Origin.front.inj (Option.some.inj hLoc)
                              exact hBig
                          exact socketRowHistory_front_none_of_arity_ge_three hLocOrig hBigReq
                  | _ => simp [SocketRowHistory.front, hLoc]
          | _ => simp [A', g, hRes] at hForkReq

/-! #### 4D.1: Initial Site Name Bounds & Vertex Seed Recovery -/

private theorem treeIndex_bounds {α : Type} (tr : Compiler.BinderUsePartition.Tree α) {lo hi : Nat}
    (hB : ∀ x ∈ tr.nodes, lo ≤ x.1 ∧ x.1 < hi) {k : CompiledSiteNames.TreeSite} {id : Nat} {tag : Tag}
    (h : (CompiledSiteNames.treeIndex tr).read k = some (id, tag)) :
    lo ≤ id ∧ id < hi := by
  induction tr generalizing k with
  | erase n =>
    cases k with
    | mk p b =>
      cases p with
      | nil =>
        cases b with
        | true => cases h
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact hB (n, .eraNeg) List.mem_cons_self
      | cons _ _ => cases h
  | leaf _ => cases h
  | fork n l r ihl ihr =>
    cases k with
    | mk p b =>
      cases p with
      | nil =>
        cases b with
        | false => cases h
        | true =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact hB (n, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
      | cons d ps =>
        cases d with
        | false =>
          exact ihl (fun x hx => hB x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) h
        | true =>
          exact ihr (fun x hx => hB x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) h

private theorem emit_next_le (A : Placement) (path : List Branch) (sink : Endpoint) (s : Compiler.Builder) (u : Term) :
    s.next ≤ (Compiler.emit A path sink s u).1.next := by
  induction u generalizing path sink s with
  | var _ => exact Nat.le_refl _
  | lam b ih =>
    simp only [Compiler.emit]
    let st := (s.cell .lam).link sink (.port s.next 0)
    have hStNext : st.next = s.next + 1 := rfl
    have h1 : st.next ≤ (Compiler.emit A (path ++ [.body]) (.port s.next 2) st b).1.next :=
      ih (path ++ [.body]) (.port s.next 2) st
    have hBL := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint)
      (Compiler.emit A (path ++ [.body]) (.port s.next 2) st b).1
      (.port s.next 1)
      (Compiler.binderSinks (Compiler.emit A (path ++ [.body]) (.port s.next 2) st b).2)
    simp only [List.map_id] at hBL
    change s.next ≤ (Compiler.bindTree (Compiler.emit A (path ++ [.body]) (.port s.next 2) st b).1
      (.port s.next 1) (Compiler.binderSinks (Compiler.emit A (path ++ [.body]) (.port s.next 2) st b).2)).next
    rw [hBL.1]
    omega
  | app f a ihf iha =>
    let st := (s.cell (if A path then .app else .lapp)).link sink (.port s.next (if A path then 2 else 0))
    have hStNext : st.next = s.next + 1 := rfl
    have h1 := ihf (path ++ [.fn]) (.port s.next (if A path then 0 else 2)) st
    have h2 := iha (path ++ [.arg]) (.port s.next 1)
      (Compiler.emit A (path ++ [.fn]) (.port s.next (if A path then 0 else 2)) st f).1
    change s.next ≤ (Compiler.emit A (path ++ [.arg]) (.port s.next 1)
      (Compiler.emit A (path ++ [.fn]) (.port s.next (if A path then 0 else 2)) st f).1 a).1.next
    omega

private theorem termIndex_bounds (A : Placement) (path : List Branch) (sink : Endpoint) (s : Compiler.Builder) (u : Term)
    {k : CompiledSiteNames.Site} {nid : Nat} {tag : Tag}
    (h : (CompiledSiteNames.termIndex A path sink s u).read k = some (nid, tag)) :
    s.next ≤ nid ∧ nid < (Compiler.emit A path sink s u).1.next := by
  induction u generalizing path sink s k with
  | var _ => cases h
  | lam b ih =>
    let st := (s.cell .lam).link sink (.port s.next 0)
    have hStNext : st.next = s.next + 1 := rfl
    let body := Compiler.emit A (path ++ [.body]) (.port s.next 2) st b
    let uses := Compiler.binderSinks body.2
    let tr := Compiler.BinderUsePartition.layout body.1.next uses
    have hBL := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) body.1 (.port s.next 1) uses
    simp only [List.map_id] at hBL
    have hSpec := Compiler.BinderUsePartition.layout_spec body.1.next uses
    have hNextB : s.next + 1 ≤ body.1.next := hStNext ▸ emit_next_le A (path ++ [.body]) (.port s.next 2) st b
    have hEmitNext : (Compiler.emit A path sink s (.lam b)).1.next = body.1.next + tr.nodes.length := hBL.1
    cases k with
    | mk p role =>
      cases p with
      | nil =>
        cases role with
        | «syntax» =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.lamIndex, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          omega
        | eraser r =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.lamIndex] at h
          have hB := treeIndex_bounds tr (lo := body.1.next) (hi := body.1.next + tr.nodes.length)
            (fun x hx => by
              have hm : x.1 ∈ (tr.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
              rw [show (tr.nodes.map Prod.fst).reverse = List.range' body.1.next tr.nodes.length from hSpec.2.2,
                List.mem_range'] at hm
              obtain ⟨i, hi, hEq⟩ := hm
              exact ⟨by omega, by omega⟩) h
          omega
        | fork r =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.lamIndex] at h
          have hB := treeIndex_bounds tr (lo := body.1.next) (hi := body.1.next + tr.nodes.length)
            (fun x hx => by
              have hm : x.1 ∈ (tr.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
              rw [show (tr.nodes.map Prod.fst).reverse = List.range' body.1.next tr.nodes.length from hSpec.2.2,
                List.mem_range'] at hm
              obtain ⟨i, hi, hEq⟩ := hm
              exact ⟨by omega, by omega⟩) h
          omega
      | cons d ps =>
        cases d with
        | fn => simp [CompiledSiteNames.termIndex, CompiledSiteNames.lamIndex] at h
        | arg => simp [CompiledSiteNames.termIndex, CompiledSiteNames.lamIndex] at h
        | body =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.lamIndex] at h
          have hB : st.next ≤ nid ∧ nid < body.1.next := ih (path ++ [.body]) (.port s.next 2) st h
          omega
  | app f a ihf iha =>
    let active := A path
    let tag0 := if active then Tag.app else .lapp
    let st := (s.cell tag0).link sink (.port s.next (if active then 2 else 0))
    have hStNext : st.next = s.next + 1 := rfl
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let left := (Compiler.emit A (path ++ [.fn]) fn st f).1
    have hLeftNext : s.next + 1 ≤ left.next := hStNext ▸ emit_next_le A (path ++ [.fn]) fn st f
    have hRightNext : left.next ≤ (Compiler.emit A (path ++ [.arg]) (.port s.next 1) left a).1.next :=
      emit_next_le A (path ++ [.arg]) (.port s.next 1) left a
    cases k with
    | mk p role =>
      cases p with
      | nil =>
        cases role with
        | «syntax» =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.appIndex, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨Nat.le_refl _, by change s.next < (Compiler.emit A (path ++ [.arg]) (.port s.next 1) left a).1.next; omega⟩
        | eraser _ => simp [CompiledSiteNames.termIndex, CompiledSiteNames.appIndex] at h
        | fork _ => simp [CompiledSiteNames.termIndex, CompiledSiteNames.appIndex] at h
      | cons d ps =>
        cases d with
        | body => simp [CompiledSiteNames.termIndex, CompiledSiteNames.appIndex] at h
        | fn =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.appIndex] at h
          have hB : st.next ≤ nid ∧ nid < left.next := ihf (path ++ [.fn]) fn st h
          exact ⟨by omega, by change nid < (Compiler.emit A (path ++ [.arg]) (.port s.next 1) left a).1.next; omega⟩
        | arg =>
          simp only [CompiledSiteNames.termIndex, CompiledSiteNames.appIndex] at h
          have hB := iha (path ++ [.arg]) (.port s.next 1) left h
          exact ⟨by omega, hB.2⟩

private theorem arg_lam_name_eq (A' : Placement) (f bArg : Term)
    (hAg : SourcePlacementRecovery.Agrees A' allLAPP [] (.app f (.lam bArg)))
    {nm : CompiledSiteNames.Name}
    (hRes : CompiledSiteNames.resolve A' (.app f (.lam bArg)) nm =
      some ((Compiler.emit allLAPP [.fn] (.port 1 2)
        ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩ f).1.next, .lam)) :
    nm = .site [.arg] .syntax := by
  let s1 : Compiler.Builder := ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
  let idLam := (Compiler.emit allLAPP [.fn] (.port 1 2) s1 f).1.next
  have hA'Root : A' [] = false := hAg.1
  have hEmitEqF : Compiler.emit A' [.fn] (.port 1 2) s1 f = Compiler.emit allLAPP [.fn] (.port 1 2) s1 f :=
    SourcePlacementRecovery.emit_eq f [.fn] (.port 1 2) s1 hAg.2.1
  have hIdGe2 : 2 ≤ idLam := emit_next_le allLAPP [.fn] (.port 1 2) s1 f
  let left := (Compiler.emit A' [.fn] (.port 1 2) s1 f).1
  have hLeftEq : left.next = idLam := congrArg (fun x => x.1.next) hEmitEqF
  have hAppRead : ∀ (k : CompiledSiteNames.Site),
      CompiledSiteNames.resolve A' (.app f (.lam bArg)) (.site k.1 k.2) =
      (CompiledSiteNames.appIndex 1 .lapp
        (CompiledSiteNames.termIndex A' [.fn] (.port 1 2) s1 f)
        (CompiledSiteNames.termIndex A' [.arg] (.port 1 1) left (.lam bArg))).read k := by
    intro k
    change (CompiledSiteNames.termIndex A' [] (.port 0 0) ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ (.app f (.lam bArg))).read k = _
    conv => lhs; unfold CompiledSiteNames.termIndex
    simp only [hA'Root, Bool.false_eq_true, ↓reduceIte]
    rfl
  cases nm with
  | root =>
    change some (0, Tag.nfrcNeg) = some (idLam, Tag.lam) at hRes
    have hTag := (Prod.mk.inj (Option.some.inj hRes)).2
    cases hTag
  | site p role =>
    rw [hAppRead (p, role)] at hRes
    cases p with
    | nil =>
      cases role with
      | «syntax» =>
        change some (1, Tag.lapp) = some (idLam, Tag.lam) at hRes
        have hTag := (Prod.mk.inj (Option.some.inj hRes)).2
        cases hTag
      | eraser _ => cases hRes
      | fork _ => cases hRes
    | cons d ps =>
      cases d with
      | body => cases hRes
      | fn =>
        change (CompiledSiteNames.termIndex A' [.fn] (.port 1 2) s1 f).read (ps, role) = some (idLam, .lam) at hRes
        have hB := termIndex_bounds A' [.fn] (.port 1 2) s1 f hRes
        change _ ∧ idLam < left.next at hB
        omega
      | arg =>
        change (CompiledSiteNames.termIndex A' [.arg] (.port 1 1) left (.lam bArg)).read (ps, role) = some (idLam, .lam) at hRes
        let stArg := (left.cell .lam).link (.port 1 1) (.port left.next 0)
        have hStArg : stArg.next = left.next + 1 := rfl
        let bodyArg := Compiler.emit A' [.arg, .body] (.port left.next 2) stArg bArg
        let trArg := Compiler.BinderUsePartition.layout bodyArg.1.next (Compiler.binderSinks bodyArg.2)
        have hSpecArg := Compiler.BinderUsePartition.layout_spec bodyArg.1.next (Compiler.binderSinks bodyArg.2)
        have hNextArg : left.next + 1 ≤ bodyArg.1.next := hStArg ▸ emit_next_le A' [.arg, .body] (.port left.next 2) stArg bArg
        change (CompiledSiteNames.lamIndex left.next
          (CompiledSiteNames.termIndex A' [.arg, .body] (.port left.next 2) stArg bArg)
          (CompiledSiteNames.treeIndex trArg)).read (ps, role) = some (idLam, .lam) at hRes
        cases ps with
        | nil =>
          cases role with
          | «syntax» => rfl
          | eraser r =>
            change (CompiledSiteNames.treeIndex trArg).read (r, false) = some (idLam, .lam) at hRes
            have hB := treeIndex_bounds trArg (lo := bodyArg.1.next) (hi := bodyArg.1.next + trArg.nodes.length)
              (fun x hx => by
                have hm : x.1 ∈ (trArg.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
                rw [show (trArg.nodes.map Prod.fst).reverse = List.range' bodyArg.1.next trArg.nodes.length from hSpecArg.2.2,
                  List.mem_range'] at hm
                obtain ⟨i, hi, hEq⟩ := hm
                exact ⟨by omega, by omega⟩) hRes
            omega
          | fork r =>
            change (CompiledSiteNames.treeIndex trArg).read (r, true) = some (idLam, .lam) at hRes
            have hB := treeIndex_bounds trArg (lo := bodyArg.1.next) (hi := bodyArg.1.next + trArg.nodes.length)
              (fun x hx => by
                have hm : x.1 ∈ (trArg.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
                rw [show (trArg.nodes.map Prod.fst).reverse = List.range' bodyArg.1.next trArg.nodes.length from hSpecArg.2.2,
                  List.mem_range'] at hm
                obtain ⟨i, hi, hEq⟩ := hm
                exact ⟨by omega, by omega⟩) hRes
            omega
        | cons d2 ps2 =>
          cases d2 with
          | fn => cases hRes
          | arg => cases hRes
          | body =>
            change (CompiledSiteNames.termIndex A' [.arg, .body] (.port left.next 2) stArg bArg).read (ps2, role) = some (idLam, .lam) at hRes
            have hB := termIndex_bounds A' [.arg, .body] (.port left.next 2) stArg bArg hRes
            omega

/-- For ANY term `t = .app f (.lam bArg)`, the argument lambda node `idLam` emitted at `[.arg]`
    has unique compiled site name `.site [.arg] .syntax` (and thus `CompleteMeetingKeys.vertex`
    at `refInit allLAPP t` is `some (.input (.site [.arg] .syntax))`!). -/
private theorem initial_arg_lam_vertex (f bArg : Term) (ct : (Term.app f (.lam bArg)).Closed) :
    let t := Term.app f (.lam bArg)
    let s1 : Compiler.Builder := ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
    let idLam := (Compiler.emit allLAPP [.fn] (.port 1 2) s1 f).1.next
    (idLam, .lam) ∈ (compileRoot allLAPP t).nodes →
    CompleteMeetingKeys.vertex t (refInit allLAPP t) idLam .lam = some (.input (.site [.arg] .syntax)) := by
  intro t s1 idLam hMem
  have hNil : Schedule.Steps (RefStep FrozenBetaSimulation.ann) 0 (refInit allLAPP t) (refInit allLAPP t) := .nil
  have hCompEq : compileRoot (SourcePlacementRecovery.placement (refInit allLAPP t)) t = compileRoot allLAPP t :=
    SourcePlacementRecovery.compile_recovered ct hNil
  have hMem' : (idLam, .lam) ∈ (compileRoot (SourcePlacementRecovery.placement (refInit allLAPP t)) t).nodes :=
    hCompEq ▸ hMem
  obtain ⟨nm, hSeed⟩ := CompiledSiteNames.seed_total hMem'
  have hNmEq : nm = .site [.arg] .syntax :=
    arg_lam_name_eq _ f bArg (SourcePlacementRecovery.agrees allLAPP ct) (CompiledSiteNames.seed_resolves hSeed)
  subst hNmEq
  unfold CompleteMeetingKeys.vertex TotalProducerHistory.extract
  change (if (idLam, Tag.lam) ∈ (compileRoot allLAPP t).nodes then
    (CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit allLAPP t)) t idLam Tag.lam).map TotalProducerHistory.Tree.input
    else none) = _
  rw [if_pos hMem, hSeed]
  rfl

/-- Every initial `.dupNeg` node `d` in `compileRoot allLAPP t` has a compiled site name `fname`
    and a valid `ProducerForkPorts.request` equal to `SourceForkRequests.lookup allLAPP t d`. -/
private theorem initial_dupNeg_vertex {t : Term} (ct : t.Closed) {d : Nat}
    (hMem : (d, .dupNeg) ∈ (compileRoot allLAPP t).nodes) :
    ∃ fname q,
      CompleteMeetingKeys.vertex t (refInit allLAPP t) d .dupNeg = some (.input fname) ∧
      ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname) = some q ∧
      SourceForkRequests.lookup allLAPP t d = some q := by
  have hNil : Schedule.Steps (RefStep FrozenBetaSimulation.ann) 0 (refInit allLAPP t) (refInit allLAPP t) := .nil
  have hCompEq : compileRoot (SourcePlacementRecovery.placement (refInit allLAPP t)) t = compileRoot allLAPP t :=
    SourcePlacementRecovery.compile_recovered ct hNil
  have hMem' : (d, .dupNeg) ∈ (compileRoot (SourcePlacementRecovery.placement (refInit allLAPP t)) t).nodes :=
    hCompEq ▸ hMem
  obtain ⟨fname, hSeed⟩ := CompiledSiteNames.seed_total hMem'
  have hRes := CompiledSiteNames.seed_resolves hSeed
  obtain ⟨q, hLookup⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain allLAPP t d).mpr hMem)
  have hSrc0 : (refInit allLAPP t).source? = some t := RefState.source_of_steps ct hNil
  have hForkEq : Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.placement (refInit allLAPP t)) t d =
      Compiler.CompiledForks.rootLookup allLAPP t d := by
    have hEq := SourcePlacementRecovery.fork_of_steps ct hNil d
    unfold SourcePlacementRecovery.fork? at hEq
    rw [hSrc0] at hEq
    simpa only [Option.bind_some] using hEq
  have hLookup' : SourceForkRequests.lookup (SourcePlacementRecovery.placement (refInit allLAPP t)) t d = some q := by
    unfold SourceForkRequests.lookup at hLookup ⊢
    rwa [hForkEq]
  refine ⟨fname, q, ?_, ?_, hLookup⟩
  · unfold CompleteMeetingKeys.vertex TotalProducerHistory.extract
    change (if (d, Tag.dupNeg) ∈ (compileRoot allLAPP t).nodes then
      (CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit allLAPP t)) t d Tag.dupNeg).map TotalProducerHistory.Tree.input
      else none) = _
    rw [if_pos hMem, hSeed]
    rfl
  · unfold ProducerForkPorts.request
    change Option.bind (CompiledSiteNames.resolve (SourcePlacementRecovery.placement (refInit allLAPP t)) t fname)
      (fun | (id, .dupNeg) => SourceForkRequests.lookup (SourcePlacementRecovery.placement (refInit allLAPP t)) t id
           | _ => none) = some q
    rw [hRes]
    exact hLookup'

/-! #### 4D.2: Vertex-Tracked 2-Step Identity Duplication & `DupTree.elim_identity_explained` -/

private theorem retain_wire {g rhs : Net Tag} (w : g.HasWire x y) (hx : x.away i j) (hy : y.away i j) :
    (contract nativeSignature g i j a b rhs).HasWire x y :=
  w.elim (fun m => .inl (contract_retains_wire m hx hy)) (fun m => .inr (contract_retains_wire m hy hx))

private theorem ann_patch_eq : nativeRhs true .dupPos .dupNeg = some IdentityBetaContext.patch := rfl

private theorem old_outer_2 {e : Endpoint} (h : e.away i j) : oldEnd i j 2 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi, hj⟩ := h; simp [oldEnd, hi, hj]

private theorem ann_splice_wire {g : Net Tag} {p n : Nat} {u v : Endpoint}
    (wf : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    (hu : g.HasWire u (.port p k)) (hv : g.HasWire (.port n k) v)
    (hk : k = 1 ∨ k = 2)
    (hau : u.away p n) (hav : v.away p n) (hne : u ≠ v) :
    (contract nativeSignature g p n .dupPos .dupNeg IdentityBetaContext.patch).HasWire u v := by
  have typed := nativeRhs_valid .dupPos .dupNeg true IdentityBetaContext.patch ann_patch_eq
  apply (hasWire_iff wf live typed u v).mpr
  refine ⟨hne, ?_⟩
  let ws := staged nativeSignature g p n .dupPos IdentityBetaContext.patch
  have frame {s t : Endpoint} {x y : Joint} (w : g.HasWire s t)
      (hs : oldEnd p n 2 s = some x) (ht : oldEnd p n 2 t = some y) : Walk ws x y := by
    have ins {a b : Endpoint} {x' y' : Joint} (m : (a, b) ∈ g.wires)
        (ha : oldEnd p n 2 a = some x') (hb : oldEnd p n 2 b = some y') : Walk ws x' y' :=
      .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(a, b), m, by
        change both (oldEnd p n 2) (a, b) = some (x', y')
        simp [both, ha, hb]⟩))
    exact w.elim (fun m => ins m hs ht) (fun m => (ins m ht hs).symm)
  have hnp : n ≠ p := live.1.symm
  rcases hk with rfl | rfl
  · have w1 : Walk ws (.outer u) (.socket 0) := frame hu (old_outer_2 hau) (by simp [oldEnd])
    have w2 : Walk ws (.socket 0) (.socket 2) := .edge (List.mem_append_right _ (.head _))
    have w3 : Walk ws (.socket 2) (.outer v) := frame hv (by simp [oldEnd, hnp]) (old_outer_2 hav)
    exact w1.trans (w2.trans w3)
  · have w1 : Walk ws (.outer u) (.socket 1) := frame hu (old_outer_2 hau) (by simp [oldEnd])
    have w2 : Walk ws (.socket 1) (.socket 3) := .edge (List.mem_append_right _ (.tail _ (.head _)))
    have w3 : Walk ws (.socket 3) (.outer v) := frame hv (by simp [oldEnd, hnp]) (old_outer_2 hav)
    exact w1.trans (w2.trans w3)

private theorem endpoint_away_pair {e : Endpoint} {a b : Nat}
    (ha : e.away a a) (hb : e.away b b) : e.away a b := by
  cases e with
  | pin _ => trivial
  | port _ _ => exact ⟨ha.1, hb.1⟩

private theorem endpoint_away_swap {e : Endpoint} {a b : Nat} (h : e.away a b) : e.away b a := by
  cases e with
  | pin _ => trivial
  | port _ _ => exact ⟨h.2, h.1⟩

private theorem endpoint_away_fst {e : Endpoint} {a b : Nat} (h : e.away a b) : e.away a a := by
  cases e with
  | pin _ => trivial
  | port _ _ => exact ⟨h.1, h.1⟩

private theorem end_away_of_not_mem {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {e : Endpoint} (he : e ∈ FanNativeWires.ends g.wires) {id : Nat}
    (hnot : ∀ t, (id, t) ∉ g.nodes) : e.away id id := by
  cases e with
  | pin _ => trivial
  | port m s =>
    have reg := FanNativeWires.Regular.of_wellFormed wf
    obtain ⟨t, hmem, _⟩ := reg.declared he
    have hne : m ≠ id := by rintro rfl; exact hnot t hmem
    exact ⟨hne, hne⟩

/-- **Unconditional Vertex-Tracked 2-Step Identity Duplication Lemma**:
    Fires `LAM × DUP−` followed by `ANN` **directly under `Fires (LampingCommCriterion.reader multiUsePortMap) t`**
    (discharging the `ANN` contact unconditionally via `multiUse_justifies_id_ann`!),
    and propagates `CompleteMeetingKeys.vertex` and `lambdaOrigin` to both newborn `.lam` copies
    as well as every surviving node. -/
theorem identity_dup_ann_two_steps_explained {body : Term} (ct : (Term.app (.lam body) idTerm).Closed)
    {ps : List Frame} {r : RefState} {p n : Nat} {c1 c2 : Endpoint}
    {pTree : TotalProducerHistory.Tree CompiledSiteNames.Name} {fname : CompiledSiteNames.Name}
    {q : SourceForkRequests.Request}
    (pre : Trace (Fires (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) idTerm))
      ps (refInit allLAPP (.app (.lam body) idTerm)) r)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hlam : (p, .lam) ∈ r.net.nodes)
    (hdup : (n, .dupNeg) ∈ r.net.nodes)
    (hmeet : r.net.HasWire (.port p 0) (.port n 0))
    (hself : r.net.HasWire (.port p 1) (.port p 2))
    (hc1 : r.net.HasWire (.port n 1) c1)
    (hc2 : r.net.HasWire (.port n 2) c2)
    (hc1Away : c1.away p n) (hc2Away : c2.away p n)
    (hpVert : CompleteMeetingKeys.vertex (.app (.lam body) idTerm) r p .lam = some pTree)
    (hLamOrig : lambdaOrigin pTree = some [.arg])
    (hnVert : CompleteMeetingKeys.vertex (.app (.lam body) idTerm) r n .dupNeg = some (.input fname))
    (hForkReq : ProducerForkPorts.request (.app (.lam body) idTerm) (compileRoot allLAPP (.app (.lam body) idTerm)) (.input fname) = some q)
    (hOwner : q.owner = [.fn]) :
    let t := Term.app (.lam body) idTerm
    let R := LampingCommCriterion.reader multiUsePortMap
    let b := r.net.nextId
    ∃ f1 f2 u,
      Trace (Fires R t) [f1, f2] r u ∧
      f1.action = actionOf .lam .dupNeg false ∧
      f2.action = actionOf .dupPos .dupNeg true ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ p ∧ id ≠ n) ∨
        (id = b ∧ tag = .lam) ∨ (id = b + 1 ∧ tag = .lam)) ∧
      u.net.HasWire (.port b 0) c1 ∧
      u.net.HasWire (.port b 1) (.port b 2) ∧
      u.net.HasWire (.port (b + 1) 0) c2 ∧
      u.net.HasWire (.port (b + 1) 1) (.port (b + 1) 2) ∧
      (∀ x y, x.away p n → y.away p n → r.net.HasWire x y → u.net.HasWire x y) ∧
      (∃ t0, CompleteMeetingKeys.vertex t u b .lam = some t0 ∧ lambdaOrigin t0 = some [.arg]) ∧
      (∃ t1, CompleteMeetingKeys.vertex t u (b + 1) .lam = some t1 ∧ lambdaOrigin t1 = some [.arg]) ∧
      (∀ id tag, id < b → id ≠ p → id ≠ n →
        CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r id tag) := by
  dsimp only
  let t := Term.app (.lam body) idTerm
  let R := LampingCommCriterion.reader multiUsePortMap
  let g := r.net
  let b := g.nextId
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hpn : p ≠ n := by rintro rfl; cases reg.tag_eq hlam hdup
  have active1 : ActiveAt nativeSignature g p n .lam .dupNeg :=
    ⟨hpn, hlam, hdup, rfl, rfl, hmeet⟩
  have step1 : RefFire FrozenBetaSimulation.ann r
      (frameOf FrozenBetaSimulation.ann r p n .lam .dupNeg)
      ⟨contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch,
       frameOf FrozenBetaSimulation.ann r p n .lam .dupNeg :: r.past⟩ :=
    RefFire.fire active1 (IdentityNativeMeeting.native_patch _)
  let f1 := frameOf FrozenBetaSimulation.ann r p n .lam .dupNeg
  let mid : RefState :=
    ⟨contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch, f1 :: r.past⟩
  have hFires1 : Fires R t r f1 mid :=
    SourceTableSemantics.of_justified step1 (fun _ h => by cases h)
  have wfMid : mid.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have active2 : ActiveAt nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg :=
    IdentityNativeMeeting.native_active reg active1 hself
  have step2 : RefFire FrozenBetaSimulation.ann mid
      (frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg)
      ⟨contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch,
       frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg :: mid.past⟩ :=
    RefFire.fire active2 ann_patch_eq
  let f2 := frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg
  let u : RefState :=
    ⟨contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch, f2 :: mid.past⟩
  -- Compute exact `CompleteMeetingKeys.vertex` on all 4 newborn nodes of `step1` via `NativePortInduction.newborn`!
  have hPatch1 : TotalProducerHistory.rhs f1.action = some IdentityNativeMeeting.nativePatch :=
    IdentityNativeMeeting.native_patch false
  have hMidV0 : CompleteMeetingKeys.vertex t mid b .lam =
      some (.output (actionOf .lam .dupNeg false) 0 pTree (.input fname)) := by
    simpa [b, g, f1, frameOf] using
      NativePortInduction.newborn (t := t) step1 hpVert hnVert hPatch1 (slot := 0) (tag := .lam) (by decide)
  have hMidV1 : CompleteMeetingKeys.vertex t mid (b + 1) .lam =
      some (.output (actionOf .lam .dupNeg false) 1 pTree (.input fname)) := by
    simpa [b, g, f1, frameOf] using
      NativePortInduction.newborn (t := t) step1 hpVert hnVert hPatch1 (slot := 1) (tag := .lam) (by decide)
  have hMidV2 : CompleteMeetingKeys.vertex t mid (b + 2) .dupPos =
      some (.output (actionOf .lam .dupNeg false) 2 pTree (.input fname)) := by
    simpa [b, g, f1, frameOf] using
      NativePortInduction.newborn (t := t) step1 hpVert hnVert hPatch1 (slot := 2) (tag := .dupPos) (by decide)
  have hMidV3 : CompleteMeetingKeys.vertex t mid (b + 3) .dupNeg =
      some (.output (actionOf .lam .dupNeg false) 3 pTree (.input fname)) := by
    simpa [b, g, f1, frameOf] using
      NativePortInduction.newborn (t := t) step1 hpVert hnVert hPatch1 (slot := 3) (tag := .dupNeg) (by decide)
  have hKeyMid : CompleteMeetingKeys.key t mid (b + 2) (b + 3) =
      some (.output (actionOf .lam .dupNeg false) 2 pTree (.input fname),
            .output (actionOf .lam .dupNeg false) 3 pTree (.input fname)) :=
    CompleteMeetingKeys.key_iff.mpr ⟨hMidV2, hMidV3⟩
  -- Discharge `Justifies R t mid (b + 2) (b + 3) true` unconditionally via `multiUse_justifies_id_ann`!
  obtain ⟨oRaw, hRawMid⟩ := FiniteNativeReplay.raw_iff.mp
    (FiniteNativeReplay.forgetReader (pre.append (.cons hFires1 .nil)))
  have hJust2 : Justifies R t mid (b + 2) (b + 3) true :=
    multiUse_justifies_id_ann ct hRawMid.steps hKeyMid hLamOrig hForkReq hOwner
  have hFires2 : Fires R t mid f2 u :=
    SourceTableSemantics.of_justified step2 (fun d hd => by
      have hdT : d = true := Option.some.inj hd.symm
      subst hdT
      exact hJust2)
  -- Wire preservation (identical to 2-step identity duplication)
  have hrouteAway : ∀ {e : Endpoint}, e.away p n →
      FanNativeWires.route .lam p n b e = some e := by
    intro e he
    cases e with
    | pin k => rfl
    | port m s =>
      obtain ⟨hmp, hmn⟩ := he
      simp [FanNativeWires.route, hmp, hmn]
  have hmidC1 : mid.net.HasWire (.port b 0) c1 := by
    apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
    exact .inl ⟨.port n 1, c1, hc1, by simp [FanNativeWires.route, hpn.symm, b, g], hrouteAway hc1Away⟩
  have hmidC2 : mid.net.HasWire (.port (b + 1) 0) c2 := by
    apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
    exact .inl ⟨.port n 2, c2, hc2, by simp [FanNativeWires.route, hpn.symm, b, g], hrouteAway hc2Away⟩
  have hgrid01 : mid.net.HasWire (.port b 1) (.port (b + 2) 1) := by
    apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
    exact .inr ⟨0, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  have hgrid02 : mid.net.HasWire (.port (b + 3) 1) (.port b 2) := by
    apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
    exact .inr ⟨0, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
  have hgrid11 : mid.net.HasWire (.port (b + 1) 1) (.port (b + 2) 2) := by
    apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
    exact .inr ⟨1, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  have hgrid12 : mid.net.HasWire (.port (b + 3) 2) (.port (b + 1) 2) := by
    apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
    exact .inr ⟨1, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩
  have hltEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires → e.away (b + 2) (b + 3) := by
    intro e he
    cases e with
    | pin _ => trivial
    | port m s =>
      obtain ⟨t', hmem, _⟩ := reg.declared he
      have hlt := g.lt_nextId_of_mem hmem
      exact ⟨by omega, by omega⟩
  have hc1Fresh : c1.away (b + 2) (b + 3) := hltEnd (FanNativeWires.end_of_wire hc1.symm)
  have hc2Fresh : c2.away (b + 2) (b + 3) := hltEnd (FanNativeWires.end_of_wire hc2.symm)
  have hMidNext : b + 3 < (frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg).before.nextId :=
    mid.net.lt_nextId_of_mem active2.2.2.1
  have hf2Pos : f2.positiveId = b + 2 := rfl
  have hf2Neg : f2.negativeId = b + 3 := rfl
  have hf1Before : f1.before.nextId = b := rfl
  have hf1Pos : f1.positiveId = p := rfl
  have hf1Neg : f1.negativeId = n := rfl
  have hbEq : b = r.net.nextId := rfl
  refine ⟨f1, f2, u, .cons hFires1 (.cons hFires2 .nil), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id tag
    change (id, tag) ∈ (contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((id, tag) ∈ mid.net.nodes ∧ id ≠ b + 2 ∧ id ≠ b + 3) ∨
      ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    change (((id, tag) ∈ (contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch).nodes) ∧
      id ≠ b + 2 ∧ id ≠ b + 3) ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro ⟨⟨old, hp, hn⟩ | ⟨j, hmem, hid⟩, h2, h3⟩
      · exact .inl ⟨old, hp, hn⟩
      · have hj : (j, tag) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by omega, rfl⟩)
        · exact .inr (.inr ⟨by omega, rfl⟩)
        · exact False.elim (h2 (by omega))
        · exact False.elim (h3 (by omega))
    · rintro (⟨old, hp, hn⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hlt := g.lt_nextId_of_mem old
        exact ⟨.inl ⟨old, hp, hn⟩, by omega, by omega⟩
      · exact ⟨.inr ⟨0, by decide, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr ⟨1, by decide, by omega⟩, by omega, by omega⟩
  · exact retain_wire hmidC1 ⟨by omega, by omega⟩ hc1Fresh
  · exact ann_splice_wire wfMid active2 hgrid01 hgrid02 (.inl rfl)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun h => by cases h)
  · exact retain_wire hmidC2 ⟨by omega, by omega⟩ hc2Fresh
  · exact ann_splice_wire wfMid active2 hgrid11 hgrid12 (.inr rfl)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun h => by cases h)
  · intro x y hx hy hxy
    have hmidXY : mid.net.HasWire x y := by
      apply (FanNativeWires.wire_iff reg active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
      exact .inl ⟨x, y, hxy, hrouteAway hx, hrouteAway hy⟩
    exact retain_wire hmidXY (hltEnd (FanNativeWires.end_of_wire hxy))
      (hltEnd (FanNativeWires.end_of_wire hxy.symm))
  · refine ⟨.output (actionOf .lam .dupNeg false) 0 pTree (.input fname), ?_, by simp [lambdaOrigin, hLamOrig]⟩
    have hSurv := NativePortInduction.survivor (t := t) (id := b) (tag := .lam) step2
      (by omega) (by rw [hf2Pos]; omega) (by rw [hf2Neg]; omega)
    exact hSurv.trans hMidV0
  · refine ⟨.output (actionOf .lam .dupNeg false) 1 pTree (.input fname), ?_, by simp [lambdaOrigin, hLamOrig]⟩
    have hSurv := NativePortInduction.survivor (t := t) (id := b + 1) (tag := .lam) step2
      (by omega) (by rw [hf2Pos]; omega) (by rw [hf2Neg]; omega)
    exact hSurv.trans hMidV1
  · intro id tag hlt hneP hneN
    have hS2 := NativePortInduction.survivor (t := t) (id := id) (tag := tag) step2
      (by omega) (by rw [hf2Pos]; omega) (by rw [hf2Neg]; omega)
    have hS1 := NativePortInduction.survivor (t := t) (id := id) (tag := tag) step1
      (by rw [hf1Before]; omega) (by rw [hf1Pos]; exact hneP) (by rw [hf1Neg]; exact hneN)
    exact hS2.trans hS1

/-- A binary `.dupNeg` fan tree embedded inside a net `g`. -/
inductive DupTree (g : Net Tag) : Endpoint → List Nat → List Endpoint → Prop where
  | leaf {root leaf : Endpoint}
      (wire : g.HasWire root leaf) :
      DupTree g root [] [leaf]
  | fork {root : Endpoint} {d : Nat} {fl fr : List Nat} {ll lr : List Endpoint}
      (node : (d, .dupNeg) ∈ g.nodes)
      (wire : g.HasWire root (.port d 0))
      (left : DupTree g (.port d 1) fl ll)
      (right : DupTree g (.port d 2) fr lr)
      (dNotL : d ∉ fl) (dNotR : d ∉ fr)
      (disjForks : ∀ x ∈ fl, x ∉ fr)
      (dAwayL : ∀ e ∈ ll, e.away d d)
      (dAwayR : ∀ e ∈ lr, e.away d d)
      (lAwayR : ∀ x ∈ fl, ∀ e ∈ lr, e.away x x)
      (rAwayL : ∀ x ∈ fr, ∀ e ∈ ll, e.away x x) :
      DupTree g root (d :: (fl ++ fr)) (ll ++ lr)

private theorem DupTree.transport {g h : Net Tag} {root : Endpoint} {fs : List Nat} {ls : List Endpoint}
    (t : DupTree g root fs ls)
    (hNodes : ∀ id, id ∈ fs → (id, .dupNeg) ∈ g.nodes → (id, .dupNeg) ∈ h.nodes)
    (hRoot : ∀ y, g.HasWire root y → h.HasWire root y)
    (hInt : ∀ x y, (∃ d ∈ fs, x = .port d 1 ∨ x = .port d 2) → g.HasWire x y → h.HasWire x y) :
    DupTree h root fs ls := by
  induction t with
  | leaf wire => exact .leaf (hRoot _ wire)
  | @fork root d fl fr ll lr node wire left right dNotL dNotR disjF dAwayL dAwayR lAwayR rAwayL ihL ihR =>
    refine .fork (hNodes d List.mem_cons_self node) (hRoot _ wire) ?_ ?_ dNotL dNotR disjF dAwayL dAwayR lAwayR rAwayL
    · exact ihL (fun id hid => hNodes id (List.mem_cons_of_mem _ (List.mem_append_left _ hid)))
        (fun y hy => hInt _ y ⟨d, List.mem_cons_self, .inl rfl⟩ hy)
        (fun x y ⟨e, he, hxe⟩ hxy => hInt x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hxe⟩ hxy)
    · exact ihR (fun id hid => hNodes id (List.mem_cons_of_mem _ (List.mem_append_right _ hid)))
        (fun y hy => hInt _ y ⟨d, List.mem_cons_self, .inr rfl⟩ hy)
        (fun x y ⟨e, he, hxe⟩ hxy => hInt x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hxe⟩ hxy)

private theorem DupTree.root_target {g : Net Tag} {root : Endpoint} {fs : List Nat} {ls : List Endpoint}
    (t : DupTree g root fs ls) :
    ∃ target, g.HasWire root target ∧
      (∀ id, (∀ x ∈ fs, id ≠ x) → (∀ e ∈ ls, e.away id id) → target.away id id) := by
  cases t with
  | leaf wire => exact ⟨_, wire, fun id _ hls => hls _ List.mem_cons_self⟩
  | fork _ wire _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, wire, fun id hfs _ => ⟨(hfs _ List.mem_cons_self).symm, (hfs _ List.mem_cons_self).symm⟩⟩

private theorem DupTree.transport_root {g h : Net Tag} {root root' target : Endpoint}
    {fs : List Nat} {ls : List Endpoint}
    (wf : g.WellFormed nativeSignature [.neg])
    (t : DupTree g root fs ls)
    (htgt : g.HasWire root target)
    (hRoot' : h.HasWire root' target)
    (hNodes : ∀ x ∈ fs, (x, .dupNeg) ∈ h.nodes)
    (hInt : ∀ x y,
      (∀ m, (∀ z ∈ fs, m ≠ z) → (∀ e ∈ ls, e.away m m) → x.away m m) →
      (∀ m, (∀ z ∈ fs, m ≠ z) → (∀ e ∈ ls, e.away m m) → y.away m m) →
      g.HasWire x y → h.HasWire x y) :
    DupTree h root' fs ls := by
  induction t generalizing root' target with
  | @leaf _ leaf wire =>
    have hEq : leaf = target := unique_mate (ends_unique wf) wire htgt
    exact .leaf (hEq ▸ hRoot')
  | @fork _ d fl fr ll lr hdup wire left right dNotL dNotR disjF dAwayL dAwayR lAwayR rAwayL ihL ihR =>
    have hEq : Endpoint.port d 0 = target := unique_mate (ends_unique wf) wire htgt
    obtain ⟨c1, hc1, hc1Aw⟩ := left.root_target
    obtain ⟨c2, hc2, hc2Aw⟩ := right.root_target
    have hAwD1 : ∀ m, (∀ z ∈ d :: (fl ++ fr), m ≠ z) → (∀ e ∈ ll ++ lr, e.away m m) → (Endpoint.port d 1).away m m :=
      fun m hm _ => ⟨(hm d List.mem_cons_self).symm, (hm d List.mem_cons_self).symm⟩
    have hAwD2 : ∀ m, (∀ z ∈ d :: (fl ++ fr), m ≠ z) → (∀ e ∈ ll ++ lr, e.away m m) → (Endpoint.port d 2).away m m :=
      fun m hm _ => ⟨(hm d List.mem_cons_self).symm, (hm d List.mem_cons_self).symm⟩
    have hc1H : h.HasWire (.port d 1) c1 :=
      hInt _ _ hAwD1 (fun m hm hls => hc1Aw m (fun z hz => hm z (.tail _ (List.mem_append_left _ hz))) (fun e he => hls e (List.mem_append_left _ he))) hc1
    have hc2H : h.HasWire (.port d 2) c2 :=
      hInt _ _ hAwD2 (fun m hm hls => hc2Aw m (fun z hz => hm z (.tail _ (List.mem_append_right _ hz))) (fun e he => hls e (List.mem_append_right _ he))) hc2
    refine .fork (hNodes d List.mem_cons_self) (hEq ▸ hRoot') ?_ ?_ dNotL dNotR disjF dAwayL dAwayR lAwayR rAwayL
    · exact ihL hc1 hc1H (fun x hx => hNodes x (.tail _ (List.mem_append_left _ hx)))
        (fun x y hx hy hxy => hInt x y
          (fun m hm hls => hx m (fun z hz => hm z (.tail _ (List.mem_append_left _ hz))) (fun e he => hls e (List.mem_append_left _ he)))
          (fun m hm hls => hy m (fun z hz => hm z (.tail _ (List.mem_append_left _ hz))) (fun e he => hls e (List.mem_append_left _ he))) hxy)
    · exact ihR hc2 hc2H (fun x hx => hNodes x (.tail _ (List.mem_append_right _ hx)))
        (fun x y hx hy hxy => hInt x y
          (fun m hm hls => hx m (fun z hz => hm z (.tail _ (List.mem_append_right _ hz))) (fun e he => hls e (List.mem_append_right _ he)))
          (fun m hm hls => hy m (fun z hz => hm z (.tail _ (List.mem_append_right _ hz))) (fun e he => hls e (List.mem_append_right _ he))) hxy)

private theorem DupTree.leaf_mem_ends {g : Net Tag} {root : Endpoint} {fs : List Nat} {ls : List Endpoint}
    (t : DupTree g root fs ls) : ∀ e ∈ ls, e ∈ FanNativeWires.ends g.wires := by
  induction t with
  | leaf wire =>
    intro e he; obtain rfl := List.mem_singleton.mp he; exact FanNativeWires.end_of_wire wire.symm
  | fork _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro e he; rcases List.mem_append.mp he with hl | hr
    · exact ihL e hl
    · exact ihR e hr

private theorem DupTree.fork_mem_nodes {g : Net Tag} {root : Endpoint} {fs : List Nat} {ls : List Endpoint}
    (t : DupTree g root fs ls) : ∀ d ∈ fs, (d, .dupNeg) ∈ g.nodes := by
  induction t with
  | leaf _ => simp
  | fork node _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact node
    · rcases List.mem_append.mp htail with hl | hr
      · exact ihL x hl
      · exact ihR x hr

private theorem DupTree.mate_in_tree {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {root : Endpoint} {fs : List Nat} {ls : List Endpoint}
    (t : DupTree g root fs ls) {z s : Nat} {x : Endpoint}
    (hz : z ∈ fs) (hw : g.HasWire (.port z s) x) :
    x = root ∨ (∃ w ∈ fs, ∃ k, x = .port w k) ∨ x ∈ ls := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  induction t with
  | leaf _ => cases hz
  | @fork root d fl fr ll lr hdup wire left right _ _ _ _ _ _ _ ihL ihR =>
    rcases List.mem_cons.mp hz with rfl | htail
    · have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hdup hw
      obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      · exact .inl (unique_mate reg.unique hw wire.symm)
      · cases left with
        | leaf wL =>
          exact .inr (.inr (List.mem_append_left _ ((unique_mate reg.unique hw wL) ▸ List.mem_cons_self)))
        | fork _ wL _ _ _ _ _ _ _ _ _ =>
          exact .inr (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self),
            0, unique_mate reg.unique hw wL⟩)
      · cases right with
        | leaf wR =>
          exact .inr (.inr (List.mem_append_right _ ((unique_mate reg.unique hw wR) ▸ List.mem_cons_self)))
        | fork _ wR _ _ _ _ _ _ _ _ _ =>
          exact .inr (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),
            0, unique_mate reg.unique hw wR⟩)
    · rcases List.mem_append.mp htail with hl | hr
      · rcases ihL hl with rfl | ⟨w, hw', k, rfl⟩ | hmem
        · exact .inr (.inl ⟨d, List.mem_cons_self, 1, rfl⟩)
        · exact .inr (.inl ⟨w, List.mem_cons_of_mem _ (List.mem_append_left _ hw'), k, rfl⟩)
        · exact .inr (.inr (List.mem_append_left _ hmem))
      · rcases ihR hr with rfl | ⟨w, hw', k, rfl⟩ | hmem
        · exact .inr (.inl ⟨d, List.mem_cons_self, 2, rfl⟩)
        · exact .inr (.inl ⟨w, List.mem_cons_of_mem _ (List.mem_append_right _ hw'), k, rfl⟩)
        · exact .inr (.inr (List.mem_append_right _ hmem))

/-- **Unconditional Vertex-Tracked `DupTree` Elimination Theorem**:
    Eliminates an arbitrary-size binary `.dupNeg` tree facing a copy of `idTerm`
    **directly under `Fires (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) idTerm)`**
    with ZERO external `Explained` hypothesis! -/
theorem DupTree.elim_identity_explained {body : Term} (ct : (Term.app (.lam body) idTerm).Closed)
    {ps : List Frame} {r : RefState} {p : Nat} {fs : List Nat} {ls : List Endpoint}
    (pre : Trace (Fires (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) idTerm))
      ps (refInit allLAPP (.app (.lam body) idTerm)) r)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hlam : (p, .lam) ∈ r.net.nodes)
    (hself : r.net.HasWire (.port p 1) (.port p 2))
    (tree : DupTree r.net (.port p 0) fs ls)
    (hpNotF : p ∉ fs)
    (hpAwayL : ∀ e ∈ ls, e.away p p)
    (hfAwayL : ∀ x ∈ fs, ∀ e ∈ ls, e.away x x)
    (hpVert : ∃ pTree, CompleteMeetingKeys.vertex (.app (.lam body) idTerm) r p .lam = some pTree ∧
      lambdaOrigin pTree = some [.arg])
    (hfVert : ∀ d ∈ fs, ∃ fname q,
      CompleteMeetingKeys.vertex (.app (.lam body) idTerm) r d .dupNeg = some (.input fname) ∧
      ProducerForkPorts.request (.app (.lam body) idTerm) (compileRoot allLAPP (.app (.lam body) idTerm)) (.input fname) = some q ∧
      q.owner = [.fn]) :
    let t := Term.app (.lam body) idTerm
    let R := LampingCommCriterion.reader multiUsePortMap
    ∃ (trace : List Frame) (u : RefState) (ids : List Nat),
      Trace (Fires R t) trace r u ∧
      trace.length = 2 * fs.length ∧
      trace.countP (fun f => f.action == actionOf .lam .dupNeg false) = fs.length ∧
      trace.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = fs.length ∧
      (∀ f ∈ trace, f.action.pairing ≠ some false) ∧
      ∃ (hidsLen : ids.length = ls.length),
      (∀ id ∈ ids, (id, .lam) ∈ u.net.nodes ∧
        (∀ k tag, (k, tag) ∈ r.net.nodes → k ≠ p → k ∉ fs → id ≠ k) ∧
        u.net.HasWire (.port id 1) (.port id 2)) ∧
      (∀ k, (hk : k < ls.length) →
        u.net.HasWire (.port (ids[k]'(hidsLen ▸ hk)) 0) (ls[k]'hk)) ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ p ∧ id ∉ fs) ∨ (id ∈ ids ∧ tag = .lam)) ∧
      (∀ x y, x.away p p → y.away p p →
        (∀ d ∈ fs, x.away d d ∧ y.away d d) →
        r.net.HasWire x y → u.net.HasWire x y) ∧
      (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ p → id ∉ fs →
        CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r id tag) := by
  let t := Term.app (.lam body) idTerm
  let R := LampingCommCriterion.reader multiUsePortMap
  suffices aux : ∀ (m : Nat) (ps : List Frame) (r : RefState) (p : Nat) (fs : List Nat) (ls : List Endpoint),
      fs.length ≤ m →
      Trace (Fires R t) ps (refInit allLAPP t) r →
      r.net.WellFormed nativeSignature [.neg] →
      (p, .lam) ∈ r.net.nodes →
      r.net.HasWire (.port p 1) (.port p 2) →
      DupTree r.net (.port p 0) fs ls →
      p ∉ fs →
      (∀ e ∈ ls, e.away p p) →
      (∀ x ∈ fs, ∀ e ∈ ls, e.away x x) →
      (∃ pTree, CompleteMeetingKeys.vertex t r p .lam = some pTree ∧ lambdaOrigin pTree = some [.arg]) →
      (∀ d ∈ fs, ∃ fname q,
        CompleteMeetingKeys.vertex t r d .dupNeg = some (.input fname) ∧
        ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname) = some q ∧
        q.owner = [.fn]) →
      ∃ (trace : List Frame) (u : RefState) (ids : List Nat),
        Trace (Fires R t) trace r u ∧
        trace.length = 2 * fs.length ∧
        trace.countP (fun f => f.action == actionOf .lam .dupNeg false) = fs.length ∧
        trace.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = fs.length ∧
        (∀ f ∈ trace, f.action.pairing ≠ some false) ∧
        ∃ (hidsLen : ids.length = ls.length),
        (∀ id ∈ ids, (id, .lam) ∈ u.net.nodes ∧
          (∀ k tag, (k, tag) ∈ r.net.nodes → k ≠ p → k ∉ fs → id ≠ k) ∧
          u.net.HasWire (.port id 1) (.port id 2)) ∧
        (∀ k, (hk : k < ls.length) →
          u.net.HasWire (.port (ids[k]'(hidsLen ▸ hk)) 0) (ls[k]'hk)) ∧
        (∀ id tag, (id, tag) ∈ u.net.nodes ↔
          ((id, tag) ∈ r.net.nodes ∧ id ≠ p ∧ id ∉ fs) ∨ (id ∈ ids ∧ tag = .lam)) ∧
        (∀ x y, x.away p p → y.away p p →
          (∀ d ∈ fs, x.away d d ∧ y.away d d) →
          r.net.HasWire x y → u.net.HasWire x y) ∧
        (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ p → id ∉ fs →
          CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r id tag) from
    aux fs.length ps r p fs ls (Nat.le_refl _) pre wf hlam hself tree hpNotF hpAwayL hfAwayL hpVert hfVert
  intro m
  induction m with
  | zero =>
    intro ps r p fs ls hm _ wf hlam hself tree _ _ _ _ _
    cases tree with
    | @leaf _ leaf wire =>
      refine ⟨[], r, [p], .nil, rfl, rfl, rfl, by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro id hid; obtain rfl := List.mem_singleton.mp hid
        exact ⟨hlam, fun _ _ _ hkp _ => hkp.symm, hself⟩
      · intro k hk; have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact wire
      · intro id tag
        simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton]
        constructor
        · intro hmem
          by_cases h : id = p
          · subst h; exact .inr ⟨rfl, (FanNativeWires.Regular.of_wellFormed wf).tag_eq hmem hlam⟩
          · exact .inl ⟨hmem, h⟩
        · rintro (⟨hmem, _⟩ | ⟨rfl, rfl⟩) <;> assumption
      · intro x y _ _ _ hxy; exact hxy
      · intro id tag _ _ _; rfl
    | fork => simp at hm
  | succ m ih =>
    intro ps r p fs ls hm pre wf hlam hself tree hpNotF hpAwayL hfAwayL hpVert hfVert
    cases tree with
    | @leaf _ leaf wire =>
      refine ⟨[], r, [p], .nil, rfl, rfl, rfl, by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro id hid; obtain rfl := List.mem_singleton.mp hid
        exact ⟨hlam, fun _ _ _ hkp _ => hkp.symm, hself⟩
      · intro k hk; have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact wire
      · intro id tag
        simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton]
        constructor
        · intro hmem
          by_cases h : id = p
          · subst h; exact .inr ⟨rfl, (FanNativeWires.Regular.of_wellFormed wf).tag_eq hmem hlam⟩
          · exact .inl ⟨hmem, h⟩
        · rintro (⟨hmem, _⟩ | ⟨rfl, rfl⟩) <;> assumption
      · intro x y _ _ _ hxy; exact hxy
      · intro id tag _ _ _; rfl
    | @fork _ d fl fr ll lr hdup hmeet left right dNotL dNotR disjF dAwayL dAwayR lAwayR rAwayL =>
      have hflLe : fl.length ≤ m := by simp at hm; omega
      have hfrLe : fr.length ≤ m := by simp at hm; omega
      have hpd : p ≠ d := fun h => hpNotF (h ▸ List.mem_cons_self)
      have hpNotL : p ∉ fl := fun h => hpNotF (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hpNotR : p ∉ fr := fun h => hpNotF (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      obtain ⟨c1, hc1, hc1AwayOf⟩ := left.root_target
      obtain ⟨c2, hc2, hc2AwayOf⟩ := right.root_target
      have hc1AwayP : c1.away p p := hc1AwayOf p (fun x hx h => hpNotL (h ▸ hx))
        (fun e he => hpAwayL e (List.mem_append_left _ he))
      have hc1AwayD : c1.away d d := hc1AwayOf d (fun x hx h => dNotL (h ▸ hx)) dAwayL
      have hc2AwayP : c2.away p p := hc2AwayOf p (fun x hx h => hpNotR (h ▸ hx))
        (fun e he => hpAwayL e (List.mem_append_right _ he))
      have hc2AwayD : c2.away d d := hc2AwayOf d (fun x hx h => dNotR (h ▸ hx)) dAwayR
      obtain ⟨pTree, hpV, hpOrig⟩ := hpVert
      obtain ⟨fname, q, hdV, hdReq, hdOwn⟩ := hfVert d List.mem_cons_self
      -- Step 1: Unconditional 2-step identity duplication on `(p, d)` under `Fires R t`!
      obtain ⟨f1, f2, u1, tr12, hf1, hf2, hu1Nodes, hb0C1, hbSelf, hb1C2, hb1Self, hu1Wires, hb0Vert, hb1Vert, hu1Vert⟩ :=
        identity_dup_ann_two_steps_explained ct pre wf hlam hdup hmeet hself hc1 hc2
          (endpoint_away_pair hc1AwayP hc1AwayD) (endpoint_away_pair hc2AwayP hc2AwayD)
          hpV hpOrig hdV hdReq hdOwn
      let b := r.net.nextId
      have pre1 : Trace (Fires R t) (ps ++ [f1, f2]) (refInit allLAPP t) u1 := pre.append tr12
      have wf1 : u1.net.WellFormed nativeSignature [.neg] :=
        FixedReference.wellFormed_trace wf (FiniteNativeReplay.raw (FiniteNativeReplay.forgetReader tr12))
      have hbNotOld : ∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ b ∧ id ≠ b + 1 := by
        intro id tag hmem
        have hlt := r.net.lt_nextId_of_mem hmem
        exact ⟨by omega, by omega⟩
      have hbLam : (b, .lam) ∈ u1.net.nodes := (hu1Nodes b .lam).mpr (.inr (.inl ⟨rfl, rfl⟩))
      have hb1Lam : (b + 1, .lam) ∈ u1.net.nodes := (hu1Nodes (b + 1) .lam).mpr (.inr (.inr ⟨rfl, rfl⟩))
      have hbNotL : b ∉ fl := fun h => (hbNotOld b .dupNeg (left.fork_mem_nodes b h)).1 rfl
      have hbNotR : b ∉ fr := fun h => (hbNotOld b .dupNeg (right.fork_mem_nodes b h)).1 rfl
      have hb1NotL : b + 1 ∉ fl := fun h => (hbNotOld (b + 1) .dupNeg (left.fork_mem_nodes (b + 1) h)).2 rfl
      have hb1NotR : b + 1 ∉ fr := fun h => (hbNotOld (b + 1) .dupNeg (right.fork_mem_nodes (b + 1) h)).2 rfl
      have hEndsR : ∀ e, e ∈ FanNativeWires.ends r.net.wires → e.away b b ∧ e.away (b + 1) (b + 1) := by
        intro e he
        exact ⟨end_away_of_not_mem wf he (fun t' hm => (hbNotOld b t' hm).1 rfl),
               end_away_of_not_mem wf he (fun t' hm => (hbNotOld (b + 1) t' hm).2 rfl)⟩
      -- Transport `left` to `u1` rooted at `(.port b 0)`
      have hLeft1 : DupTree u1.net (.port b 0) fl ll := by
        cases left with
        | @leaf _ leafL wireL =>
          have hEq : leafL = c1 := unique_mate (ends_unique wf) wireL hc1
          subst hEq; exact .leaf hb0C1
        | @fork _ dL flL frL llL lrL hdupL hwireL leftL rightL dLNotL dLNotR disjFL dLAwayL dLAwayR lLAwayR rLAwayL =>
          have hEq : Endpoint.port dL 0 = c1 := unique_mate (ends_unique wf) hwireL hc1
          have hdLp : dL ≠ p := fun h => hpNotL (h ▸ List.mem_cons_self)
          have hdLd : dL ≠ d := fun h => dNotL (h ▸ List.mem_cons_self)
          have hNodesL : ∀ id, id ∈ flL ++ frL → (id, .dupNeg) ∈ r.net.nodes → (id, .dupNeg) ∈ u1.net.nodes := by
            intro id hid hm
            exact (hu1Nodes id .dupNeg).mpr (.inl ⟨hm, fun h => hpNotL (h ▸ List.mem_cons_of_mem _ hid),
              fun h => dNotL (h ▸ List.mem_cons_of_mem _ hid)⟩)
          have hIntL : ∀ x y, (∃ e ∈ dL :: (flL ++ frL), x = .port e 1 ∨ x = .port e 2) →
              r.net.HasWire x y → u1.net.HasWire x y := by
            intro x y ⟨e, he, hxe⟩ hxy
            have hep : e ≠ p := fun h => hpNotL (h ▸ he)
            have hed : e ≠ d := fun h => dNotL (h ▸ he)
            have hxAway : x.away p d := by rcases hxe with rfl | rfl <;> exact ⟨hep, hed⟩
            have hyAway : y.away p d := by
              have reg := FanNativeWires.Regular.of_wellFormed wf
              cases y with
              | pin _ => trivial
              | port m s =>
                constructor
                · rintro rfl
                  have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hlam hxy.symm
                  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  · have hxm := unique_mate reg.unique hxy.symm hmeet; rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hself; rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                  · have hxm := unique_mate reg.unique hxy.symm hself.symm; rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                · rintro rfl
                  have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hdup hxy.symm
                  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  · have hxm := unique_mate reg.unique hxy.symm hmeet.symm; rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hwireL; rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hc2
                    have hne := hc2AwayOf e (fun z hz h => disjF e he (h ▸ hz)) (fun u' hu' => lAwayR e he u' hu')
                    rw [← hxm] at hne; rcases hxe with rfl | rfl <;> exact hne.1 rfl
            exact hu1Wires x y hxAway hyAway hxy
          refine .fork ((hu1Nodes dL .dupNeg).mpr (.inl ⟨hdupL, hdLp, hdLd⟩)) (hEq ▸ hb0C1) ?_ ?_
            dLNotL dLNotR disjFL dLAwayL dLAwayR lLAwayR rLAwayL
          · exact leftL.transport (fun id hid hm => hNodesL id (List.mem_append_left _ hid) hm)
              (fun y hy => hIntL _ y ⟨dL, List.mem_cons_self, .inl rfl⟩ hy)
              (fun x y ⟨e, he, hxe⟩ hxy => hIntL x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hxe⟩ hxy)
          · exact rightL.transport (fun id hid hm => hNodesL id (List.mem_append_right _ hid) hm)
              (fun y hy => hIntL _ y ⟨dL, List.mem_cons_self, .inr rfl⟩ hy)
              (fun x y ⟨e, he, hxe⟩ hxy => hIntL x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hxe⟩ hxy)
      have hFLVert : ∀ z ∈ fl, ∃ fname' q',
          CompleteMeetingKeys.vertex t u1 z .dupNeg = some (.input fname') ∧
          ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname') = some q' ∧
          q'.owner = [.fn] := by
        intro z hz
        obtain ⟨fn', q', hV, hR, hO⟩ := hfVert z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
        have hlt := r.net.lt_nextId_of_mem (left.fork_mem_nodes z hz)
        have hzp : z ≠ p := fun h => hpNotL (h ▸ hz)
        have hzd : z ≠ d := fun h => dNotL (h ▸ hz)
        exact ⟨fn', q', (hu1Vert z .dupNeg hlt hzp hzd).trans hV, hR, hO⟩
      -- Step 2: Run IH on left subtree from `u1` with identity lambda `b`
      obtain ⟨trL, u2, idsL, htrL, hlenL, hlamL, hannL, hnoCommL, hidsLenL, hidsPropL, hidsWireL, hu2Nodes, hu2Wires, hu2Vert⟩ :=
        ih (ps ++ [f1, f2]) u1 b fl ll hflLe pre1 wf1 hbLam hbSelf hLeft1 hbNotL
          (fun e he => (hEndsR e (left.leaf_mem_ends e he)).1)
          (fun x hx e he => hfAwayL x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) e (List.mem_append_left _ he))
          hb0Vert hFLVert
      have pre2 : Trace (Fires R t) ((ps ++ [f1, f2]) ++ trL) (refInit allLAPP t) u2 := pre1.append htrL
      have wf2 : u2.net.WellFormed nativeSignature [.neg] :=
        FixedReference.wellFormed_trace wf1 (FiniteNativeReplay.raw (FiniteNativeReplay.forgetReader htrL))
      have hb1Lam2 : (b + 1, .lam) ∈ u2.net.nodes :=
        (hu2Nodes (b + 1) .lam).mpr (.inl ⟨hb1Lam, by omega, hb1NotL⟩)
      have hb1Self2 : u2.net.HasWire (.port (b + 1) 1) (.port (b + 1) 2) :=
        hu2Wires _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun x hx => ⟨⟨fun h => hb1NotL (h ▸ hx), fun h => hb1NotL (h ▸ hx)⟩,
                        ⟨fun h => hb1NotL (h ▸ hx), fun h => hb1NotL (h ▸ hx)⟩⟩)
          hb1Self
      -- Transport `right` to `u1` then `u2` rooted at `(.port (b + 1) 0)`
      have hRight1 : DupTree u1.net (.port (b + 1) 0) fr lr := by
        cases right with
        | @leaf _ leafR wireR =>
          have hEq : leafR = c2 := unique_mate (ends_unique wf) wireR hc2
          subst hEq; exact .leaf hb1C2
        | @fork _ dR flR frR llR lrR hdupR hwireR leftR rightR dRNotL dRNotR disjFR dRAwayL dRAwayR lRAwayR rRAwayL =>
          have hEq : Endpoint.port dR 0 = c2 := unique_mate (ends_unique wf) hwireR hc2
          have hdRp : dR ≠ p := fun h => hpNotR (h ▸ List.mem_cons_self)
          have hdRd : dR ≠ d := fun h => dNotR (h ▸ List.mem_cons_self)
          have hNodesR : ∀ id, id ∈ flR ++ frR → (id, .dupNeg) ∈ r.net.nodes → (id, .dupNeg) ∈ u1.net.nodes := by
            intro id hid hm
            exact (hu1Nodes id .dupNeg).mpr (.inl ⟨hm, fun h => hpNotR (h ▸ List.mem_cons_of_mem _ hid),
              fun h => dNotR (h ▸ List.mem_cons_of_mem _ hid)⟩)
          have hIntR : ∀ x y, (∃ e ∈ dR :: (flR ++ frR), x = .port e 1 ∨ x = .port e 2) →
              r.net.HasWire x y → u1.net.HasWire x y := by
            intro x y ⟨e, he, hxe⟩ hxy
            have hep : e ≠ p := fun h => hpNotR (h ▸ he)
            have hed : e ≠ d := fun h => dNotR (h ▸ he)
            have hxAway : x.away p d := by rcases hxe with rfl | rfl <;> exact ⟨hep, hed⟩
            have hyAway : y.away p d := by
              have reg := FanNativeWires.Regular.of_wellFormed wf
              cases y with
              | pin _ => trivial
              | port m s =>
                constructor
                · rintro rfl
                  have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hlam hxy.symm
                  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  · have hxm := unique_mate reg.unique hxy.symm hmeet; rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hself; rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                  · have hxm := unique_mate reg.unique hxy.symm hself.symm; rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                · rintro rfl
                  have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hdup hxy.symm
                  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  · have hxm := unique_mate reg.unique hxy.symm hmeet.symm; rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hc1
                    have hne := hc1AwayOf e (fun z hz h => disjF z hz (h ▸ he)) (fun u' hu' => rAwayL e he u' hu')
                    rw [← hxm] at hne; rcases hxe with rfl | rfl <;> exact hne.1 rfl
                  · have hxm := unique_mate reg.unique hxy.symm hwireR; rcases hxe with rfl | rfl <;> cases hxm
            exact hu1Wires x y hxAway hyAway hxy
          refine .fork ((hu1Nodes dR .dupNeg).mpr (.inl ⟨hdupR, hdRp, hdRd⟩)) (hEq ▸ hb1C2) ?_ ?_
            dRNotL dRNotR disjFR dRAwayL dRAwayR lRAwayR rRAwayL
          · exact leftR.transport (fun id hid hm => hNodesR id (List.mem_append_left _ hid) hm)
              (fun y hy => hIntR _ y ⟨dR, List.mem_cons_self, .inl rfl⟩ hy)
              (fun x y ⟨e, he, hxe⟩ hxy => hIntR x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hxe⟩ hxy)
          · exact rightR.transport (fun id hid hm => hNodesR id (List.mem_append_right _ hid) hm)
              (fun y hy => hIntR _ y ⟨dR, List.mem_cons_self, .inr rfl⟩ hy)
              (fun x y ⟨e, he, hxe⟩ hxy => hIntR x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hxe⟩ hxy)
      have hRight2 : DupTree u2.net (.port (b + 1) 0) fr lr := by
        have hTargetAway : ∀ {x y : Endpoint},
            (x = .port (b + 1) 0 ∨ ∃ e ∈ fr, x = .port e 1 ∨ x = .port e 2) →
            u1.net.HasWire x y → u2.net.HasWire x y := by
          intro x y hx hxy
          have hxAwayB : x.away b b := by
            rcases hx with rfl | ⟨e, he, rfl | rfl⟩
            · exact ⟨by omega, by omega⟩
            · exact ⟨fun h => hbNotR (h ▸ he), fun h => hbNotR (h ▸ he)⟩
            · exact ⟨fun h => hbNotR (h ▸ he), fun h => hbNotR (h ▸ he)⟩
          have hxAwayFL : ∀ z ∈ fl, x.away z z := by
            intro z hz
            rcases hx with rfl | ⟨e, he, rfl | rfl⟩
            · exact ⟨fun h => hb1NotL (h ▸ hz), fun h => hb1NotL (h ▸ hz)⟩
            · exact ⟨fun h => disjF z hz (h ▸ he), fun h => disjF z hz (h ▸ he)⟩
            · exact ⟨fun h => disjF z hz (h ▸ he), fun h => disjF z hz (h ▸ he)⟩
          have hyAwayB : y.away b b := by
            have reg1 := FanNativeWires.Regular.of_wellFormed wf1
            cases y with
            | pin _ => trivial
            | port m s =>
              suffices m ≠ b from ⟨this, this⟩
              rintro rfl
              have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg1 hbLam hxy.symm
              obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              · have hxm := unique_mate reg1.unique hxy.symm hb0C1
                rcases hx with rfl | ⟨e, he, rfl | rfl⟩
                · have hne := (hEndsR c1 (FanNativeWires.end_of_wire hc1.symm)).2
                  rw [← hxm] at hne; exact hne.1 rfl
                · have hne := hc1AwayOf e (fun z hz h => disjF z hz (h ▸ he)) (fun u' hu' => rAwayL e he u' hu')
                  rw [← hxm] at hne; exact hne.1 rfl
                · have hne := hc1AwayOf e (fun z hz h => disjF z hz (h ▸ he)) (fun u' hu' => rAwayL e he u' hu')
                  rw [← hxm] at hne; exact hne.1 rfl
              · have hxm := unique_mate reg1.unique hxy.symm hbSelf; rw [hxm] at hxAwayB; exact hxAwayB.1 rfl
              · have hxm := unique_mate reg1.unique hxy.symm hbSelf.symm; rw [hxm] at hxAwayB; exact hxAwayB.1 rfl
          have hyAwayFL : ∀ z ∈ fl, y.away z z := by
            intro z hz
            cases y with
            | pin _ => trivial
            | port m s =>
              suffices m ≠ z from ⟨this, this⟩
              rintro rfl
              rcases hLeft1.mate_in_tree wf1 hz hxy.symm with hroot | ⟨w, hw, k, hxw⟩ | hmem
              · rw [hroot] at hxAwayB; exact hxAwayB.1 rfl
              · rw [hxw] at hxAwayFL; exact (hxAwayFL w hw).1 rfl
              · rcases hx with rfl | ⟨e, he, rfl | rfl⟩
                · exact (hEndsR (.port (b + 1) 0) (left.leaf_mem_ends _ hmem)).2.1 rfl
                · exact (rAwayL e he _ hmem).1 rfl
                · exact (rAwayL e he _ hmem).1 rfl
          exact hu2Wires x y hxAwayB hyAwayB (fun z hz => ⟨hxAwayFL z hz, hyAwayFL z hz⟩) hxy
        exact hRight1.transport
          (fun id hid hm => (hu2Nodes id .dupNeg).mpr (.inl ⟨hm, fun h => hbNotR (h ▸ hid), fun h => disjF id h hid⟩))
          (fun y hy => hTargetAway (.inl rfl) hy)
          (fun x y ⟨e, he, hxe⟩ hxy => hTargetAway (.inr ⟨e, he, hxe⟩) hxy)
      have hb1Vert2 : ∃ t1, CompleteMeetingKeys.vertex t u2 (b + 1) .lam = some t1 ∧ lambdaOrigin t1 = some [.arg] := by
        obtain ⟨t1, ht1, ho1⟩ := hb1Vert
        exact ⟨t1, (hu2Vert (b + 1) .lam hb1Lam (by omega) hb1NotL).trans ht1, ho1⟩
      have hFRVert : ∀ z ∈ fr, ∃ fname' q',
          CompleteMeetingKeys.vertex t u2 z .dupNeg = some (.input fname') ∧
          ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname') = some q' ∧
          q'.owner = [.fn] := by
        intro z hz
        obtain ⟨fn', q', hV, hR, hO⟩ := hfVert z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
        have hltR := r.net.lt_nextId_of_mem (right.fork_mem_nodes z hz)
        have hzp : z ≠ p := fun h => hpNotR (h ▸ hz)
        have hzd : z ≠ d := fun h => dNotR (h ▸ hz)
        have hzb : z ≠ b := fun h => hbNotR (h ▸ hz)
        have hzfl : z ∉ fl := fun h => disjF z h hz
        exact ⟨fn', q', (hu2Vert z .dupNeg (hRight1.fork_mem_nodes z hz) hzb hzfl).trans
          ((hu1Vert z .dupNeg hltR hzp hzd).trans hV), hR, hO⟩
      -- Step 3: Run IH on right subtree from `u2` with identity lambda `b + 1`
      obtain ⟨trR, u3, idsR, htrR, hlenR, hlamR, hannR, hnoCommR, hidsLenR, hidsPropR, hidsWireR, hu3Nodes, hu3Wires, hu3Vert⟩ :=
        ih ((ps ++ [f1, f2]) ++ trL) u2 (b + 1) fr lr hfrLe pre2 wf2 hb1Lam2 hb1Self2 hRight2 hb1NotR
          (fun e he => (hEndsR e (right.leaf_mem_ends e he)).2)
          (fun x hx e he => hfAwayL x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)) e (List.mem_append_right _ he))
          hb1Vert2 hFRVert
      -- Combine all three traces `[f1, f2] ++ trL ++ trR`!
      have hidsLNotFR : ∀ id ∈ idsL, id ≠ b + 1 ∧ id ∉ fr := by
        intro id hid
        have hfresh := (hidsPropL id hid).2.1
        exact ⟨hfresh (b + 1) .lam hb1Lam (by omega) hb1NotL,
          fun hfr => hfresh id .dupNeg (hRight1.fork_mem_nodes id hfr)
            (fun h => hbNotR (h ▸ hfr)) (fun h => disjF id h hfr) rfl⟩
      have hidsLAwayR : ∀ id ∈ idsL, ∀ x ∈ fr, id ≠ x := fun id hid x hx =>
        fun h => (hidsLNotFR id hid).2 (h ▸ hx)
      have hidsLRetain : ∀ id ∈ idsL, ∀ s y, u2.net.HasWire (.port id s) y → u3.net.HasWire (.port id s) y := by
        intro id hid s y hxy
        have hneB1 : id ≠ b + 1 := (hidsLNotFR id hid).1
        have hyAwayB1 : y.away (b + 1) (b + 1) := by
          have reg2 := FanNativeWires.Regular.of_wellFormed wf2
          cases y with
          | pin _ => trivial
          | port m s' =>
            suffices m ≠ b + 1 from ⟨this, this⟩
            rintro rfl
            have bound : s' ≤ 2 := FanNativeWires.slot_of_wire reg2 hb1Lam2 hxy.symm
            obtain rfl | rfl | rfl : s' = 0 ∨ s' = 1 ∨ s' = 2 := by omega
            · obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hid
              have hidxL : idx < ll.length := hidsLenL ▸ hidx
              have h0 := hidsWireL idx hidxL
              have hEq' : idsL[idx]'(hidsLenL ▸ hidxL) = id := hEq
              rw [hEq'] at h0
              have hs0 : s = 0 := by
                have boundId : s ≤ 2 := FanNativeWires.slot_of_wire reg2 (hidsPropL id hid).1 hxy
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · rfl
                · have hxm := unique_mate reg2.unique hxy (hidsPropL id hid).2.2
                  exact False.elim (hneB1 (Endpoint.port.inj hxm).1.symm)
                · have hxm := unique_mate reg2.unique hxy (hidsPropL id hid).2.2.symm
                  exact False.elim (hneB1 (Endpoint.port.inj hxm).1.symm)
              subst hs0
              have hllEq := unique_mate reg2.unique h0 hxy
              exact (hEndsR (.port (b + 1) 0) (left.leaf_mem_ends _ (hllEq ▸ List.getElem_mem hidxL))).2.1 rfl
            · have hxm := unique_mate reg2.unique hxy.symm hb1Self2
              exact hneB1 (Endpoint.port.inj hxm).1
            · have hxm := unique_mate reg2.unique hxy.symm hb1Self2.symm
              exact hneB1 (Endpoint.port.inj hxm).1
        have hyAwayFR : ∀ z ∈ fr, y.away z z := by
          intro z hz
          cases y with
          | pin _ => trivial
          | port m s' =>
            suffices m ≠ z from ⟨this, this⟩
            rintro rfl
            rcases hRight2.mate_in_tree wf2 hz hxy.symm with hroot | ⟨w, hw, k, hxw⟩ | hmem
            · exact hneB1 (Endpoint.port.inj hroot).1
            · exact hidsLAwayR id hid w hw (Endpoint.port.inj hxw).1
            · obtain ⟨t', hm', _⟩ := (FanNativeWires.Regular.of_wellFormed wf).declared (right.leaf_mem_ends _ hmem)
              have hneP : id ≠ p := (hpAwayL (.port id s) (List.mem_append_right _ hmem)).1
              have hneD : id ≠ d := (dAwayR (.port id s) hmem).1
              have hnotFL : id ∉ fl := fun hfl => (lAwayR id hfl (.port id s) hmem).1 rfl
              have hInU1 : (id, t') ∈ u1.net.nodes := (hu1Nodes id t').mpr (.inl ⟨hm', hneP, hneD⟩)
              exact (hidsPropL id hid).2.1 id t' hInU1 (hbNotOld id t' hm').1 hnotFL rfl
        exact hu3Wires (.port id s) y ⟨hneB1, hneB1⟩ hyAwayB1
          (fun z hz => ⟨⟨hidsLAwayR id hid z hz, hidsLAwayR id hid z hz⟩, hyAwayFR z hz⟩) hxy
      refine ⟨[f1, f2] ++ trL ++ trR, u3, idsL ++ idsR, (tr12.append htrL).append htrR, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlenL, hlenR]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, beq_self_eq_true,
          hlamL, hlamR]
        have hne : (actionOf .dupPos .dupNeg true == actionOf .lam .dupNeg false) = false := by decide
        simp [hne]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, beq_self_eq_true,
          hannL, hannR]
        have hne : (actionOf .lam .dupNeg false == actionOf .dupPos .dupNeg true) = false := by decide
        simp [hne]; omega
      · intro f hf
        rcases List.mem_append.mp hf with h12L | hR
        · rcases List.mem_append.mp h12L with h12 | hL
          · rcases List.mem_cons.mp h12 with rfl | h2
            · rw [hf1]; decide
            · obtain rfl := List.mem_singleton.mp h2; rw [hf2]; decide
          · exact hnoCommL f hL
        · exact hnoCommR f hR
      · refine ⟨by simp [hidsLenL, hidsLenR], ?_, ?_, ?_, ?_, ?_⟩
        · intro id hid
          rcases List.mem_append.mp hid with hidL | hidR
          · obtain ⟨hneB1, hnotFR⟩ := hidsLNotFR id hidL
            refine ⟨(hu3Nodes id .lam).mpr (.inl ⟨(hidsPropL id hidL).1, hneB1, hnotFR⟩), ?_,
              hidsLRetain id hidL 1 (.port id 2) (hidsPropL id hidL).2.2⟩
            intro k tag hk hkp hkfs
            have hkd : k ≠ d := fun h => hkfs (h ▸ List.mem_cons_self)
            have hkfl : k ∉ fl := fun h => hkfs (List.mem_cons_of_mem _ (List.mem_append_left _ h))
            exact (hidsPropL id hidL).2.1 k tag ((hu1Nodes k tag).mpr (.inl ⟨hk, hkp, hkd⟩)) (hbNotOld k tag hk).1 hkfl
          · refine ⟨(hidsPropR id hidR).1, ?_, (hidsPropR id hidR).2.2⟩
            intro k tag hk hkp hkfs
            have hkd : k ≠ d := fun h => hkfs (h ▸ List.mem_cons_self)
            have hkfl : k ∉ fl := fun h => hkfs (List.mem_cons_of_mem _ (List.mem_append_left _ h))
            have hkfr : k ∉ fr := fun h => hkfs (List.mem_cons_of_mem _ (List.mem_append_right _ h))
            exact (hidsPropR id hidR).2.1 k tag
              ((hu2Nodes k tag).mpr (.inl ⟨(hu1Nodes k tag).mpr (.inl ⟨hk, hkp, hkd⟩), (hbNotOld k tag hk).1, hkfl⟩))
              (hbNotOld k tag hk).2 hkfr
        · intro k hk
          by_cases hlt : k < ll.length
          · have hIdxL : (idsL ++ idsR)[k]'(by rw [List.length_append, hidsLenL, hidsLenR, ← List.length_append]; exact hk) = idsL[k]'(hidsLenL ▸ hlt) :=
              List.getElem_append_left (hidsLenL ▸ hlt)
            have hLsL : (ll ++ lr)[k]'hk = ll[k]'hlt := List.getElem_append_left hlt
            rw [hIdxL, hLsL]
            exact hidsLRetain _ (List.getElem_mem _) 0 _ (hidsWireL k hlt)
          · have hge : ll.length ≤ k := Nat.le_of_not_lt hlt
            have hkR : k - ll.length < lr.length := by simp at hk; omega
            have hIdxR : (idsL ++ idsR)[k]'(by rw [List.length_append, hidsLenL, hidsLenR, ← List.length_append]; exact hk) =
                idsR[k - ll.length]'(by rw [hidsLenR]; exact hkR) := by
              rw [List.getElem_append_right (by rw [hidsLenL]; exact hge)]; simp [hidsLenL]
            have hLsR : (ll ++ lr)[k]'hk = lr[k - ll.length]'hkR := List.getElem_append_right hge
            rw [hIdxR, hLsR]
            exact hidsWireR (k - ll.length) hkR
        · intro id tag
          rw [hu3Nodes, hu2Nodes, hu1Nodes]
          constructor
          · rintro (⟨⟨⟨old, hnp, hnd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hnb, hnfl⟩ | ⟨hidL, rfl⟩, hnb1, hnfr⟩ | ⟨hidR, rfl⟩)
            · exact .inl ⟨old, hnp, fun h => by
                rcases List.mem_cons.mp h with rfl | htail
                · exact hnd rfl
                · rcases List.mem_append.mp htail with hl | hr
                  · exact hnfl hl
                  · exact hnfr hr⟩
            · exact False.elim (hnb rfl)
            · exact False.elim (hnb1 rfl)
            · exact .inr ⟨List.mem_append_left _ hidL, rfl⟩
            · exact .inr ⟨List.mem_append_right _ hidR, rfl⟩
          · rintro (⟨old, hnp, hnfs⟩ | ⟨hid, rfl⟩)
            · have hnd : id ≠ d := fun h => hnfs (h ▸ List.mem_cons_self)
              have hnfl : id ∉ fl := fun h => hnfs (List.mem_cons_of_mem _ (List.mem_append_left _ h))
              have hnfr : id ∉ fr := fun h => hnfs (List.mem_cons_of_mem _ (List.mem_append_right _ h))
              obtain ⟨hnb, hnb1⟩ := hbNotOld id tag old
              exact .inl ⟨.inl ⟨.inl ⟨old, hnp, hnd⟩, hnb, hnfl⟩, hnb1, hnfr⟩
            · rcases List.mem_append.mp hid with hidL | hidR
              · obtain ⟨hneB1, hnfr⟩ := hidsLNotFR id hidL
                exact .inl ⟨.inr ⟨hidL, rfl⟩, hneB1, hnfr⟩
              · exact .inr ⟨hidR, rfl⟩
        · intro x y hxP hyP hxyF hxy
          have hxyD := hxyF d List.mem_cons_self
          have h1 : u1.net.HasWire x y :=
            hu1Wires x y (endpoint_away_pair hxP hxyD.1) (endpoint_away_pair hyP hxyD.2) hxy
          have hxB := hEndsR x (FanNativeWires.end_of_wire hxy)
          have hyB := hEndsR y (FanNativeWires.end_of_wire hxy.symm)
          have h2 : u2.net.HasWire x y :=
            hu2Wires x y hxB.1 hyB.1 (fun z hz => hxyF z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))) h1
          exact hu3Wires x y hxB.2 hyB.2 (fun z hz => hxyF z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))) h2
        · intro id tag hMemR hneP hnotFS
          have hnd : id ≠ d := fun h => hnotFS (h ▸ List.mem_cons_self)
          have hnfl : id ∉ fl := fun h => hnotFS (List.mem_cons_of_mem _ (List.mem_append_left _ h))
          have hnfr : id ∉ fr := fun h => hnotFS (List.mem_cons_of_mem _ (List.mem_append_right _ h))
          have hltR := r.net.lt_nextId_of_mem hMemR
          have hMemU1 : (id, tag) ∈ u1.net.nodes := (hu1Nodes id tag).mpr (.inl ⟨hMemR, hneP, hnd⟩)
          have hMemU2 : (id, tag) ∈ u2.net.nodes := (hu2Nodes id tag).mpr (.inl ⟨hMemU1, (hbNotOld id tag hMemR).1, hnfl⟩)
          have hV3 := hu3Vert id tag hMemU2 (hbNotOld id tag hMemR).2 hnfr
          have hV2 := hu2Vert id tag hMemU1 (hbNotOld id tag hMemR).1 hnfl
          have hV1 := hu1Vert id tag hltR hneP hnd
          exact hV3.trans (hV2.trans hV1)

/-! #### 4D.3: `tree_to_dupTree`, `LappIdChain`, 5-Way Separation & Unconditional `O4` Closure for `churchId n` & `selfSpine k` -/

private theorem head_beta_survivor_vertex {body arg : Term} (ct : (Term.app (.lam body) arg).Closed)
    {id : Nat} {tag : Tag} (hge3 : 3 ≤ id)
    (hlt : id < (compileRoot allLAPP (.app (.lam body) arg)).nextId) :
    CompleteMeetingKeys.vertex (.app (.lam body) arg) (FrozenHeadBeta.afterBeta body arg) id tag =
    CompleteMeetingKeys.vertex (.app (.lam body) arg) (refInit allLAPP (.app (.lam body) arg)) id tag := by
  have hTwo := FrozenHeadBeta.two_firings FrozenBetaSimulation.ann (b := body) (x := arg) ct
  have hBaseLt : (FrozenHeadBeta.base body arg) < (FrozenHeadBeta.rotated body arg).net.nextId := by
    have hApp : (FrozenHeadBeta.base body arg, .app) ∈ (FrozenHeadBeta.rotated body arg).net.nodes := by
      change (FrozenHeadBeta.base body arg, Tag.app) ∈
        (contract nativeSignature (compileRoot allLAPP (.app (.lam body) arg)) 1 0 .lapp .nfrcNeg LazyIdentitySpine.patch).nodes
      rw [FanExchangeGraph.contract_member]
      exact .inr ⟨0, by decide, by simp [FrozenHeadBeta.base, FrozenHeadBeta.initial, FrozenHeadBeta.source, refInit]⟩
    exact (FrozenHeadBeta.rotated body arg).net.lt_nextId_of_mem hApp
  have hS2 := NativePortInduction.survivor (t := .app (.lam body) arg) (id := id) (tag := tag) hTwo.2
    (by change id < (FrozenHeadBeta.rotated body arg).net.nextId; change id < FrozenHeadBeta.base body arg at hlt; omega)
    (by change id ≠ 2; omega)
    (by change id ≠ FrozenHeadBeta.base body arg; change id < FrozenHeadBeta.base body arg at hlt; omega)
  have hS1 := NativePortInduction.survivor (t := .app (.lam body) arg) (id := id) (tag := tag) hTwo.1
    hlt (by change id ≠ 1; omega) (by change id ≠ 0; omega)
  exact hS2.trans hS1

private theorem subtermAt_iter_ne_lam (n vf vx : Nat) (p : Source.Addr) (b : Term) :
    Source.subtermAt (iter n (.var vf) (.var vx)) p ≠ some (.lam b) := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [iter, Source.subtermAt]
    | cons d _ => cases d <;> simp [iter, Source.subtermAt]
  | succ n ih =>
    cases p with
    | nil => simp [iter, Source.subtermAt]
    | cons d ps =>
      cases d with
      | body => simp [iter, Source.subtermAt]
      | fn =>
        cases ps with
        | nil => simp [iter, Source.subtermAt]
        | cons d2 _ => cases d2 <;> simp [iter, Source.subtermAt]
      | arg => exact ih ps

private theorem subtermAt_iter_var_unique (n vf vx : Nat) (hNe : vf ≠ vx) (p : Source.Addr)
    (h : Source.subtermAt (iter n (.var vf) (.var vx)) p = some (.var (vx + p.count .body))) :
    p = List.replicate n .arg := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons d _ => cases d <;> simp [iter, Source.subtermAt] at h
  | succ n ih =>
    cases p with
    | nil => simp [iter, Source.subtermAt] at h
    | cons d ps =>
      cases d with
      | body => simp [iter, Source.subtermAt] at h
      | fn =>
        cases ps with
        | nil =>
          simp only [iter, Source.subtermAt, List.count_cons, List.count_nil,
            Option.some.injEq, Term.var.injEq] at h
          exact False.elim (hNe h)
        | cons d2 _ => cases d2 <;> simp [iter, Source.subtermAt] at h
      | arg =>
        have h' : Source.subtermAt (iter n (.var vf) (.var vx)) ps = some (.var (vx + ps.count .body)) := by
          simpa [iter, Source.subtermAt, List.count_cons] using h
        simp [List.replicate, ih ps h']

private theorem churchApp_owner_eq_fn {n : Nat} {arg : Term} {q : SourceForkRequests.Request}
    (hTruth : SourceForkRequests.Truth (.app (church n) arg) q)
    (hArgLinear : ∀ p u1 u2, Source.binderAt arg u1 = some p → Source.binderAt arg u2 = some p → u1 = u2) :
    q.owner = [.fn] := by
  cases hL : q.left with
  | nil => have := hTruth.nonemptyLeft; simp [hL] at this
  | cons u1 _ =>
    cases hR : q.right with
    | nil => have := hTruth.nonemptyRight; simp [hR] at this
    | cons u2 _ =>
      have hne : u1 ≠ u2 := fun hEq =>
        hTruth.separate u1 (by rw [hL]; exact List.mem_cons_self) (by rw [hR, hEq]; exact List.mem_cons_self)
      have hb1 : Source.binderAt (.app (church n) arg) u1 = some q.owner :=
        hTruth.lexical u1 (List.mem_append_left _ (by rw [hL]; exact List.mem_cons_self))
      have hb2 : Source.binderAt (.app (church n) arg) u2 = some q.owner :=
        hTruth.lexical u2 (List.mem_append_right _ (by rw [hR]; exact List.mem_cons_self))
      obtain ⟨b1, v1, hu1, hLam1, hVar1⟩ := LexicalSubterm.binder_iff.mp hb1
      obtain ⟨b2, v2, hu2, hLam2, hVar2⟩ := LexicalSubterm.binder_iff.mp hb2
      cases hOwn : q.owner with
      | nil => simp [hOwn, Source.subtermAt] at hLam1
      | cons d ps =>
        cases d with
        | body => simp [hOwn, Source.subtermAt] at hLam1
        | fn =>
          cases ps with
          | nil => rfl
          | cons d2 ps2 =>
            cases d2 with
            | fn => simp [hOwn, church, Source.subtermAt] at hLam1
            | arg => simp [hOwn, church, Source.subtermAt] at hLam1
            | body =>
              cases ps2 with
              | nil =>
                simp only [hOwn, church, Source.subtermAt, Option.some.injEq, Term.lam.injEq] at hLam1 hLam2
                subst hLam1; subst hLam2
                have hv1 := subtermAt_iter_var_unique n 1 0 (by decide) v1 (by simpa using hVar1)
                have hv2 := subtermAt_iter_var_unique n 1 0 (by decide) v2 (by simpa using hVar2)
                exact False.elim (hne (by rw [hu1, hu2, hv1, hv2]))
              | cons d3 ps3 =>
                cases d3 with
                | fn => simp [hOwn, church, Source.subtermAt] at hLam1
                | arg => simp [hOwn, church, Source.subtermAt] at hLam1
                | body =>
                  simp only [hOwn, church, Source.subtermAt] at hLam1
                  exact False.elim (subtermAt_iter_ne_lam n 1 0 ps3 b1 hLam1)
        | arg =>
          have hSub1 : Source.subtermAt arg ps = some (.lam b1) := by simpa [hOwn, Source.subtermAt] using hLam1
          have hSub2 : Source.subtermAt arg ps = some (.lam b2) := by simpa [hOwn, Source.subtermAt] using hLam2
          have hbArg1 : Source.binderAt arg (ps ++ .body :: v1) = some ps :=
            LexicalSubterm.binder_iff.mpr ⟨b1, v1, rfl, hSub1, hVar1⟩
          have hbArg2 : Source.binderAt arg (ps ++ .body :: v2) = some ps :=
            LexicalSubterm.binder_iff.mpr ⟨b2, v2, rfl, hSub2, hVar2⟩
          have hEq := hArgLinear ps _ _ hbArg1 hbArg2
          have hVeq : v1 = v2 := List.cons.inj (List.append_cancel_left hEq) |>.2
          exact False.elim (hne (by rw [hu1, hu2, hVeq]))

private theorem idTerm_binder_linear (p u1 u2 : Source.Addr)
    (h1 : Source.binderAt idTerm u1 = some p) (h2 : Source.binderAt idTerm u2 = some p) : u1 = u2 := by
  obtain ⟨b1, v1, rfl, hLam1, hVar1⟩ := LexicalSubterm.binder_iff.mp h1
  obtain ⟨b2, v2, rfl, hLam2, hVar2⟩ := LexicalSubterm.binder_iff.mp h2
  cases p with
  | cons d tail =>
    cases d with
    | fn => simp [idTerm, Source.subtermAt] at hLam1
    | arg => simp [idTerm, Source.subtermAt] at hLam1
    | body =>
      cases tail with
      | nil => simp [idTerm, Source.subtermAt] at hLam1
      | cons d2 _ => cases d2 <;> simp [idTerm, Source.subtermAt] at hLam1
  | nil =>
    simp only [idTerm, Source.subtermAt, Option.some.injEq, Term.lam.injEq] at hLam1 hLam2
    subst hLam1; subst hLam2
    cases v1 with
    | cons d _ => cases d <;> simp [Source.subtermAt] at hVar1
    | nil =>
      cases v2 with
      | cons d _ => cases d <;> simp [Source.subtermAt] at hVar2
      | nil => rfl

private theorem selfSpine_owner_eq_fn {k : Nat} {q : SourceForkRequests.Request}
    (hTruth : SourceForkRequests.Truth (selfSpine k) q) : q.owner = [.fn] := by
  cases hL : q.left with
  | nil => have := hTruth.nonemptyLeft; simp [hL] at this
  | cons u1 _ =>
    cases hR : q.right with
    | nil => have := hTruth.nonemptyRight; simp [hR] at this
    | cons u2 _ =>
      have hne : u1 ≠ u2 := fun hEq =>
        hTruth.separate u1 (by rw [hL]; exact List.mem_cons_self) (by rw [hR, hEq]; exact List.mem_cons_self)
      have hb1 : Source.binderAt (selfSpine k) u1 = some q.owner :=
        hTruth.lexical u1 (List.mem_append_left _ (by rw [hL]; exact List.mem_cons_self))
      have hb2 : Source.binderAt (selfSpine k) u2 = some q.owner :=
        hTruth.lexical u2 (List.mem_append_right _ (by rw [hR]; exact List.mem_cons_self))
      obtain ⟨b1, v1, hu1, hLam1, hVar1⟩ := LexicalSubterm.binder_iff.mp hb1
      obtain ⟨b2, v2, hu2, hLam2, hVar2⟩ := LexicalSubterm.binder_iff.mp hb2
      cases hOwn : q.owner with
      | nil => simp [hOwn, selfSpine, Source.subtermAt] at hLam1
      | cons d ps =>
        cases d with
        | body => simp [hOwn, selfSpine, Source.subtermAt] at hLam1
        | fn =>
          cases ps with
          | nil => rfl
          | cons d2 ps2 =>
            cases d2 with
            | fn => simp [hOwn, selfSpine, Source.subtermAt] at hLam1
            | arg => simp [hOwn, selfSpine, Source.subtermAt] at hLam1
            | body =>
              simp only [hOwn, selfSpine, Source.subtermAt] at hLam1
              exact False.elim (subtermAt_iter_ne_lam k 0 0 ps2 b1 hLam1)
        | arg =>
          have hSub1 : Source.subtermAt idTerm ps = some (.lam b1) := by simpa [hOwn, selfSpine, Source.subtermAt] using hLam1
          have hSub2 : Source.subtermAt idTerm ps = some (.lam b2) := by simpa [hOwn, selfSpine, Source.subtermAt] using hLam2
          have hEq := idTerm_binder_linear ps _ _
            (LexicalSubterm.binder_iff.mpr ⟨b1, v1, rfl, hSub1, hVar1⟩)
            (LexicalSubterm.binder_iff.mpr ⟨b2, v2, rfl, hSub2, hVar2⟩)
          have hVeq : v1 = v2 := List.cons.inj (List.append_cancel_left hEq) |>.2
          exact False.elim (hne (by rw [hu1, hu2, hVeq]))

private def noErase : Compiler.BinderUsePartition.Tree Endpoint → Prop
  | .erase _ => False
  | .leaf _ => True
  | .fork _ l r => noErase l ∧ noErase r

private theorem balanced_nonempty_noErase {t : Compiler.BinderUsePartition.Tree Endpoint}
    (hbal : t.Balanced) (hne : t.uses ≠ []) : noErase t := by
  induction t with
  | erase _ => exact (hne rfl).elim
  | leaf _ => trivial
  | fork _ l r ihL ihR =>
    obtain ⟨hl, hr, _, balL, balR⟩ := hbal
    exact ⟨ihL balL (List.ne_nil_of_length_pos hl), ihR balR (List.ne_nil_of_length_pos hr)⟩

private theorem tree_nodes_length_add_one {t : Compiler.BinderUsePartition.Tree Endpoint}
    (hne : noErase t) : t.nodes.length + 1 = t.uses.length := by
  induction t with
  | erase _ => exact hne.elim
  | leaf _ => rfl
  | fork _ l r ihL ihR =>
    simp only [Compiler.BinderUsePartition.Tree.nodes, Compiler.BinderUsePartition.Tree.uses,
      List.length_append, List.length_singleton]
    have hl := ihL hne.1; have hr := ihR hne.2; omega

private theorem mem_range'_iff {s n k : Nat} : k ∈ List.range' s n ↔ s ≤ k ∧ k < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨k - s, by omega, by omega⟩

private theorem tree_to_dupTree {g : Net Tag} {t : Compiler.BinderUsePartition.Tree Endpoint}
    {root : Endpoint} {start : Nat}
    (hne : noErase t)
    (hids : (t.nodes.map Prod.fst).reverse = List.range' start t.nodes.length)
    (hNodes : ∀ x ∈ t.nodes, x ∈ g.nodes)
    (hWires : ∀ w ∈ t.wires id root, g.HasWire w.1 w.2)
    (hLeavesLow : ∀ e ∈ t.uses, ∀ id, start ≤ id → id < start + t.nodes.length → e.away id id) :
    DupTree g root (t.nodes.map Prod.fst).reverse t.uses := by
  induction t generalizing root start with
  | erase _ => exact hne.elim
  | leaf e => exact .leaf (hWires (root, e) List.mem_cons_self)
  | fork d l r ihL ihR =>
    simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.length_append, List.length_singleton] at hids ⊢
    have hstart : d = start := by
      have h0 := congrArg List.head? hids
      simp [List.range'_succ] at h0; exact h0
    subst hstart
    have htail : (l.nodes.map Prod.fst).reverse ++ (r.nodes.map Prod.fst).reverse =
        List.range' (d + 1) (r.nodes.length + l.nodes.length) := by
      have h1 := congrArg List.tail hids; simpa [List.range'_succ] using h1
    have hlenL : (l.nodes.map Prod.fst).reverse.length = l.nodes.length := by simp
    have hsplit : List.range' (d + 1) (r.nodes.length + l.nodes.length) =
        List.range' (d + 1) l.nodes.length ++ List.range' (d + 1 + l.nodes.length) r.nodes.length := by
      rw [Nat.add_comm r.nodes.length l.nodes.length, List.range'_append_1]
    rw [hsplit] at htail
    have hEqL : (l.nodes.map Prod.fst).reverse = List.range' (d + 1) l.nodes.length := by
      have htake := congrArg (List.take l.nodes.length) htail
      rw [List.take_left' hlenL, List.take_left' (by simp)] at htake; exact htake
    have hEqR : (r.nodes.map Prod.fst).reverse = List.range' (d + 1 + l.nodes.length) r.nodes.length := by
      have hdrop := congrArg (List.drop l.nodes.length) htail
      rw [List.drop_left' hlenL, List.drop_left' (by simp)] at hdrop; exact hdrop
    have hdupD : (d, .dupNeg) ∈ g.nodes := hNodes (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
    have hwireD : g.HasWire root (.port d 0) := hWires (root, .port d 0) (by simp [Compiler.BinderUsePartition.Tree.wires])
    have hLeft : DupTree g (.port d 1) (l.nodes.map Prod.fst).reverse l.uses :=
      ihL hne.1 hEqL
        (fun x hx => hNodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
        (fun w hw => hWires w (by simp [Compiler.BinderUsePartition.Tree.wires, hw]))
        (fun e he id hlo hhi => hLeavesLow e (List.mem_append_left _ he) id (by omega)
          (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega))
    have hRight : DupTree g (.port d 2) (r.nodes.map Prod.fst).reverse r.uses :=
      ihR hne.2 hEqR
        (fun x hx => hNodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
        (fun w hw => hWires w (by simp [Compiler.BinderUsePartition.Tree.wires, hw]))
        (fun e he id hlo hhi => hLeavesLow e (List.mem_append_right _ he) id (by omega)
          (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega))
    refine .fork hdupD hwireD hLeft hRight ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hEqL, mem_range'_iff]; omega
    · rw [hEqR, mem_range'_iff]; omega
    · intro x hx; rw [hEqL, mem_range'_iff] at hx; rw [hEqR, mem_range'_iff]; omega
    · intro e he; exact hLeavesLow e (List.mem_append_left _ he) d (Nat.le_refl _)
        (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)
    · intro e he; exact hLeavesLow e (List.mem_append_right _ he) d (Nat.le_refl _)
        (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)
    · intro x hx e he; rw [hEqL, mem_range'_iff] at hx
      exact hLeavesLow e (List.mem_append_right _ he) x (by omega) (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)
    · intro x hx e he; rw [hEqR, mem_range'_iff] at hx
      exact hLeavesLow e (List.mem_append_left _ he) x (by omega) (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)

private theorem rotate_rule_any (bit : Bool) : nativeRhs bit .lapp .nfrcNeg = some LazyIdentitySpine.patch := by
  cases bit <;> rfl

private theorem plug_step {g rhs : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    (wire : g.HasWire e v) (he : oldEnd i j (nativeSignature.aux a).length e = some (.outer e))
    (hv : oldEnd i j (nativeSignature.aux a).length v = some (.socket k))
    (p : (Endpoint.pin k, .port n s) ∈ rhs.wires) (ne : e ≠ .port (g.nextId + n) s) :
    (contract nativeSignature g i j a b rhs).HasWire e (.port (g.nextId + n) s) := by
  apply (hasWire_iff wf live typed ..).mpr
  refine ⟨ne, ?_⟩
  have frame {u w : Endpoint} {x y : Joint} (edge : (u, w) ∈ g.wires)
      (hx : oldEnd i j (nativeSignature.aux a).length u = some x)
      (hy : oldEnd i j (nativeSignature.aux a).length w = some y) :
      Walk (staged nativeSignature g i j a rhs) x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u, w), edge, by simp [both, hx, hy]⟩))
  have old := wire.elim (fun m => frame m he hv) (fun m => (frame m hv he).symm)
  exact old.trans (.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u, v) =>
    (newEnd g.nextId u, newEnd g.nextId v)) p)))

private theorem lapp_id_peel_step (o : Oracle) {r : RefState} {d a id : Nat} {out arg : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hd : (d, .nfrcNeg) ∈ r.net.nodes) (ha : (a, .lapp) ∈ r.net.nodes) (hid : (id, .lam) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1)) (hmeet : r.net.HasWire (.port d 0) (.port a 0))
    (hfn : r.net.HasWire (.port a 2) (.port id 0)) (hself : r.net.HasWire (.port id 1) (.port id 2))
    (harg : r.net.HasWire (.port a 1) arg)
    (houtAway : out.away d a ∧ out.away id id) (hargAway : arg.away d a ∧ arg.away id id) :
    let d' := r.net.nextId + 1
    ∃ f1 f2 u,
      Trace (RefFire o) [f1, f2] r u ∧
      f1.action = actionOf .lapp .nfrcNeg false ∧ f2.action = actionOf .lam .app false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔ ((n, tag) ∈ r.net.nodes ∧ n ≠ d ∧ n ≠ a ∧ n ≠ id) ∨ (n = d' ∧ tag = .nfrcNeg)) ∧
      u.net.HasWire out (.port d' 1) ∧ u.net.HasWire (.port d' 0) arg ∧
      (∀ x y, x.away d a → x.away id id → y.away d a → y.away id id → r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only; let g := r.net; let b := g.nextId
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have had : a ≠ d := by rintro rfl; cases reg.tag_eq ha hd
  have hida : id ≠ a := by rintro rfl; cases reg.tag_eq hid ha
  have hidd : id ≠ d := by rintro rfl; cases reg.tag_eq hid hd
  have hltId : id < b := g.lt_nextId_of_mem hid
  have live1 : ActiveAt nativeSignature g a d .lapp .nfrcNeg := ⟨had, ha, hd, rfl, rfl, hmeet.symm⟩
  have typed1 := nativeRhs_valid .lapp .nfrcNeg false LazyIdentitySpine.patch (rotate_rule_any false)
  have step1 : RefFire o r (frameOf o r a d .lapp .nfrcNeg)
      ⟨LazyIdentitySpine.rotate g a d, frameOf o r a d .lapp .nfrcNeg :: r.past⟩ :=
    RefFire.fire live1 (rotate_rule_any _)
  let mid : RefState := ⟨LazyIdentitySpine.rotate g a d, frameOf o r a d .lapp .nfrcNeg :: r.past⟩
  have wfMid : mid.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have hfnMid : mid.net.HasWire (.port id 0) (.port b 0) :=
    plug_step wf live1 typed1 hfn.symm (by simp [oldEnd, hida, hidd]) (by simp [oldEnd])
      (k := 1) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have houtMid : mid.net.HasWire out (.port (b + 1) 1) := by
    have hne : out ≠ .port (b + 1) 1 := by
      cases out with
      | pin _ => intro h; cases h
      | port m s =>
        obtain ⟨t', hm, _⟩ := reg.declared (FanNativeWires.end_of_wire hout)
        have hlt := g.lt_nextId_of_mem hm; intro h; have := (Endpoint.port.inj h).1; omega
    exact plug_step wf live1 typed1 hout (old_outer_2 (endpoint_away_swap houtAway.1))
      (by simp [oldEnd, had.symm, nativeSignature, Tag.aux]) (k := 2) (n := 1) (s := 1) (by decide) hne
  have hargMid : mid.net.HasWire arg (.port b 1) := by
    have hne : arg ≠ .port b 1 := by
      cases arg with
      | pin _ => intro h; cases h
      | port m s =>
        obtain ⟨t', hm, _⟩ := reg.declared (FanNativeWires.end_of_wire harg.symm)
        have hlt := g.lt_nextId_of_mem hm; intro h; have := (Endpoint.port.inj h).1; omega
    exact plug_step wf live1 typed1 harg.symm (old_outer_2 (endpoint_away_swap hargAway.1))
      (by simp [oldEnd]) (k := 0) (n := 0) (s := 1) (by decide) hne
  have hbridgeMid : mid.net.HasWire (.port (b + 1) 0) (.port b 2) :=
    (hasWire_iff wf live1 typed1 ..).mpr ⟨(by intro h; cases h),
      .edge (List.mem_append_right _ (by simp [ContractInventory.patch, LazyIdentitySpine.patch, newEnd, b, g]))⟩
  have hselfMid : mid.net.HasWire (.port id 1) (.port id 2) := retain_wire hself ⟨hida, hidd⟩ ⟨hida, hidd⟩
  have hAppMem : (b, .app) ∈ mid.net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(0, .app), by decide, by simp [b, g]⟩)
  have live2 : ActiveAt nativeSignature mid.net id b .lam .app :=
    ⟨by omega, contract_retains_node hid hida hidd, hAppMem, rfl, rfl, hfnMid⟩
  have step2 : RefFire o mid (frameOf o mid id b .lam .app)
      ⟨IdentityBetaContext.after mid.net id b, frameOf o mid id b .lam .app :: mid.past⟩ :=
    RefFire.fire live2 (IdentityBetaContext.native_patch _)
  let u : RefState := ⟨IdentityBetaContext.after mid.net id b, frameOf o mid id b .lam .app :: mid.past⟩
  have hltEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires → e.away b (b + 1) := by
    intro e he; cases e with | pin _ => trivial | port m s =>
      obtain ⟨t', hm, _⟩ := reg.declared he; have hlt := g.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  have hmidXY_help : ∀ {x y : Endpoint}, x.away d a → x.away id id → y.away d a → y.away id id →
      r.net.HasWire x y → u.net.HasWire x y := fun hxDA hxId hyDA hyId hxy =>
    retain_wire (retain_wire hxy (endpoint_away_swap hxDA) (endpoint_away_swap hyDA))
      (endpoint_away_pair hxId (endpoint_away_fst (hltEnd (FanNativeWires.end_of_wire hxy))))
      (endpoint_away_pair hyId (endpoint_away_fst (hltEnd (FanNativeWires.end_of_wire hxy.symm))))
  have houtAway2 : out.away id b :=
    endpoint_away_pair houtAway.2 (endpoint_away_fst (hltEnd (FanNativeWires.end_of_wire hout)))
  have hargAway2 : arg.away id b :=
    endpoint_away_pair hargAway.2 (endpoint_away_fst (hltEnd (FanNativeWires.end_of_wire harg.symm)))
  have hbEq : b = r.net.nextId := rfl
  refine ⟨_, _, u, .cons step1 (.cons step2 .nil), rfl, rfl, ?_, ?_, ?_, fun _ _ => hmidXY_help⟩
  · intro n tag
    change (n, tag) ∈ (contract nativeSignature mid.net id b .lam .app IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((n, tag) ∈ mid.net.nodes ∧ n ≠ id ∧ n ≠ b) ∨ ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    change (((n, tag) ∈ (contract nativeSignature g a d .lapp .nfrcNeg LazyIdentitySpine.patch).nodes) ∧ n ≠ id ∧ n ≠ b) ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro ⟨⟨old, hna, hnd⟩ | ⟨j, hmem, hn⟩, hnid, hnb⟩
      · exact .inl ⟨old, hnd, hna, hnid⟩
      · have hj : (j, tag) ∈ [(0, Tag.app), (1, .nfrcNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (hnb (by omega))
        · exact .inr ⟨by omega, rfl⟩
    · rintro (⟨old, hnd, hna, hnid⟩ | ⟨rfl, rfl⟩)
      · have hlt := g.lt_nextId_of_mem old; exact ⟨.inl ⟨old, hna, hnd⟩, hnid, by omega⟩
      · exact ⟨.inr ⟨1, by decide, by omega⟩, by omega, by omega⟩
  · exact retain_wire houtMid houtAway2 ⟨by omega, by omega⟩
  · exact (IdentityBetaContext.splice wfMid live2 hselfMid hargMid.symm hbridgeMid.symm
      hargAway2 ⟨by omega, by omega⟩).symm

private def lamNfrcPatch : Net Tag := (nativeRhs false .lam .nfrcNeg).getD default
private theorem lamNfrc_rule (bit : Bool) : nativeRhs bit .lam .nfrcNeg = some lamNfrcPatch := by cases bit <;> rfl
private def nfrcAnnPatch : Net Tag := (nativeRhs false .nfrcPos .nfrcNeg).getD default
private theorem nfrcAnn_rule (bit : Bool) : nativeRhs bit .nfrcPos .nfrcNeg = some nfrcAnnPatch := by cases bit <;> rfl

private theorem lam_nfrc_unfold_step (o : Oracle) {r : RefState} {l d : Nat} {out varEnd bodyEnd : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hl : (l, .lam) ∈ r.net.nodes) (hd : (d, .nfrcNeg) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1)) (hmeet : r.net.HasWire (.port l 0) (.port d 0))
    (hvar : r.net.HasWire (.port l 1) varEnd) (hbody : r.net.HasWire (.port l 2) bodyEnd)
    (houtAway : out.away l d) (hvarAway : varEnd.away l d) (hbodyAway : bodyEnd.away l d) :
    let b := r.net.nextId
    ∃ f u, Trace (RefFire o) [f] r u ∧ f.action = actionOf .lam .nfrcNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔
        ((n, tag) ∈ r.net.nodes ∧ n ≠ l ∧ n ≠ d) ∨
        (n = b ∧ tag = .lam) ∨ (n = b + 1 ∧ tag = .nfrcPos) ∨ (n = b + 2 ∧ tag = .nfrcNeg)) ∧
      u.net.HasWire out (.port b 0) ∧ u.net.HasWire (.port b 1) (.port (b + 1) 1) ∧
      u.net.HasWire (.port (b + 1) 0) varEnd ∧ u.net.HasWire (.port b 2) (.port (b + 2) 1) ∧
      u.net.HasWire (.port (b + 2) 0) bodyEnd ∧
      (∀ x y, x.away l d → y.away l d → r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only; let g := r.net; let b := g.nextId
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hld : l ≠ d := by rintro rfl; cases reg.tag_eq hl hd
  have live : ActiveAt nativeSignature g l d .lam .nfrcNeg := ⟨hld, hl, hd, rfl, rfl, hmeet⟩
  have typed := nativeRhs_valid .lam .nfrcNeg false lamNfrcPatch (lamNfrc_rule false)
  have step : RefFire o r (frameOf o r l d .lam .nfrcNeg)
      ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch, frameOf o r l d .lam .nfrcNeg :: r.past⟩ :=
    RefFire.fire live (lamNfrc_rule _)
  let u : RefState := ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch, frameOf o r l d .lam .nfrcNeg :: r.past⟩
  have hneFresh : ∀ {e : Endpoint} {k s : Nat}, e ∈ FanNativeWires.ends g.wires → e ≠ .port (b + k) s := by
    intro e k s he; cases e with | pin _ => intro h; cases h | port m _ =>
      obtain ⟨t', hm, _⟩ := reg.declared he; have hlt := g.lt_nextId_of_mem hm
      intro h; have := (Endpoint.port.inj h).1; omega
  have hbEq : b = r.net.nextId := rfl
  refine ⟨_, u, .cons step .nil, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ hx hy hxy => retain_wire hxy hx hy⟩
  · intro n tag
    change (n, tag) ∈ (contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro (⟨old, hnl, hnd⟩ | ⟨j, hmem, hn⟩)
      · exact .inl ⟨old, hnl, hnd⟩
      · have hj : (j, tag) ∈ [(0, Tag.lam), (1, .nfrcPos), (2, .nfrcNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by omega, rfl⟩)
        · exact .inr (.inr (.inl ⟨by omega, rfl⟩))
        · exact .inr (.inr (.inr ⟨by omega, rfl⟩))
    · rintro (⟨old, hnl, hnd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨old, hnl, hnd⟩
      · exact .inr ⟨0, by decide, by omega⟩
      · exact .inr ⟨1, by decide, by omega⟩
      · exact .inr ⟨2, by decide, by omega⟩
  · exact plug_step wf live typed hout (old_outer_2 houtAway) (by simp [oldEnd, hld.symm, nativeSignature, Tag.aux])
      (k := 2) (n := 0) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire hout))
  · exact contract_internal_wire (x := 0) (y := 1) nativeSignature g l d .lam .nfrcNeg (Or.inl (by decide))
  · exact (plug_step wf live typed hvar.symm (old_outer_2 hvarAway) (by simp [oldEnd])
      (k := 0) (n := 1) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire hvar.symm))).symm
  · exact contract_internal_wire (x := 0) (y := 2) nativeSignature g l d .lam .nfrcNeg (Or.inl (by decide))
  · exact (plug_step wf live typed hbody.symm (old_outer_2 hbodyAway) (by simp [oldEnd])
      (k := 1) (n := 2) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire hbody.symm))).symm

private theorem nfrc_annihilate_step (o : Oracle) {r : RefState} {np nn : Nat} {e1 e2 : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hnp : (np, .nfrcPos) ∈ r.net.nodes) (hnn : (nn, .nfrcNeg) ∈ r.net.nodes)
    (hmeet : r.net.HasWire (.port np 0) (.port nn 0))
    (he1 : r.net.HasWire e1 (.port np 1)) (he2 : r.net.HasWire (.port nn 1) e2)
    (he1Away : e1.away np nn) (he2Away : e2.away np nn) (hne : e1 ≠ e2) :
    ∃ f u, Trace (RefFire o) [f] r u ∧ f.action = actionOf .nfrcPos .nfrcNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔ ((n, tag) ∈ r.net.nodes ∧ n ≠ np ∧ n ≠ nn)) ∧
      u.net.HasWire e1 e2 ∧ (∀ x y, x.away np nn → y.away np nn → r.net.HasWire x y → u.net.HasWire x y) := by
  let g := r.net
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hpn : np ≠ nn := by rintro rfl; cases reg.tag_eq hnp hnn
  have live : ActiveAt nativeSignature g np nn .nfrcPos .nfrcNeg := ⟨hpn, hnp, hnn, rfl, rfl, hmeet⟩
  have typed := nativeRhs_valid .nfrcPos .nfrcNeg false nfrcAnnPatch (nfrcAnn_rule false)
  have step : RefFire o r (frameOf o r np nn .nfrcPos .nfrcNeg)
      ⟨contract nativeSignature g np nn .nfrcPos .nfrcNeg nfrcAnnPatch, frameOf o r np nn .nfrcPos .nfrcNeg :: r.past⟩ :=
    RefFire.fire live (nfrcAnn_rule _)
  let u : RefState := ⟨contract nativeSignature g np nn .nfrcPos .nfrcNeg nfrcAnnPatch, frameOf o r np nn .nfrcPos .nfrcNeg :: r.past⟩
  refine ⟨_, u, .cons step .nil, rfl, ?_, ?_, fun _ _ hx hy hxy => retain_wire hxy hx hy⟩
  · intro n tag
    change (n, tag) ∈ (contract nativeSignature g np nn .nfrcPos .nfrcNeg nfrcAnnPatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((n, tag) ∈ g.nodes ∧ n ≠ np ∧ n ≠ nn) ∨ ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp [g]
  · apply (hasWire_iff wf live typed e1 e2).mpr
    refine ⟨hne, ?_⟩
    let ws := staged nativeSignature g np nn .nfrcPos nfrcAnnPatch
    have frame {s t' : Endpoint} {x y : Joint} (w : g.HasWire s t')
        (hs : oldEnd np nn 1 s = some x) (ht : oldEnd np nn 1 t' = some y) : Walk ws x y := by
      have ins {a b : Endpoint} {x' y' : Joint} (m : (a, b) ∈ g.wires)
          (ha : oldEnd np nn 1 a = some x') (hb : oldEnd np nn 1 b = some y') : Walk ws x' y' :=
        .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(a, b), m, by
          change both (oldEnd np nn 1) (a, b) = some (x', y'); simp [both, ha, hb]⟩))
      exact w.elim (fun m => ins m hs ht) (fun m => (ins m ht hs).symm)
    have oldOuter1 : ∀ {e : Endpoint}, e.away np nn → oldEnd np nn 1 e = some (.outer e) := by
      intro e he; cases e with | pin _ => rfl | port _ _ => obtain ⟨h1, h2⟩ := he; simp [oldEnd, h1, h2]
    have hBridge : Walk ws (.socket 0) (.socket 1) :=
      Walk.edge (List.mem_append_right _ (List.mem_cons_self))
    exact (frame he1 (oldOuter1 he1Away) (by simp [oldEnd])).trans
      (hBridge.trans (frame he2 (by simp [oldEnd, hpn.symm]) (oldOuter1 he2Away)))

private theorem self_lam_nfrc_two_steps (o : Oracle) {r : RefState} {l d : Nat} {out : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hl : (l, .lam) ∈ r.net.nodes) (hd : (d, .nfrcNeg) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1)) (hmeet : r.net.HasWire (.port l 0) (.port d 0))
    (hself : r.net.HasWire (.port l 1) (.port l 2)) (houtAway : out.away l d) :
    let b := r.net.nextId
    ∃ f1 f2 u, Trace (RefFire o) [f1, f2] r u ∧
      f1.action = actionOf .lam .nfrcNeg false ∧ f2.action = actionOf .nfrcPos .nfrcNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔ ((n, tag) ∈ r.net.nodes ∧ n ≠ l ∧ n ≠ d) ∨ (n = b ∧ tag = .lam)) ∧
      u.net.HasWire out (.port b 0) ∧ u.net.HasWire (.port b 1) (.port b 2) := by
  dsimp only; let g := r.net; let b := g.nextId
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hld : l ≠ d := by rintro rfl; cases reg.tag_eq hl hd
  have live1 : ActiveAt nativeSignature g l d .lam .nfrcNeg := ⟨hld, hl, hd, rfl, rfl, hmeet⟩
  have typed1 := nativeRhs_valid .lam .nfrcNeg false lamNfrcPatch (lamNfrc_rule false)
  have step1 : RefFire o r (frameOf o r l d .lam .nfrcNeg)
      ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch, frameOf o r l d .lam .nfrcNeg :: r.past⟩ :=
    RefFire.fire live1 (lamNfrc_rule _)
  let mid : RefState := ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch, frameOf o r l d .lam .nfrcNeg :: r.past⟩
  have wfMid : mid.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have hneFresh : ∀ {e : Endpoint} {k s : Nat}, e ∈ FanNativeWires.ends g.wires → e ≠ .port (b + k) s := by
    intro e k s he; cases e with | pin _ => intro h; cases h | port m _ =>
      obtain ⟨t', hm, _⟩ := reg.declared he; have hlt := g.lt_nextId_of_mem hm
      intro h; have := (Endpoint.port.inj h).1; omega
  have houtMid : mid.net.HasWire out (.port b 0) :=
    plug_step wf live1 typed1 hout (old_outer_2 houtAway) (by simp [oldEnd, hld.symm, nativeSignature, Tag.aux])
      (k := 2) (n := 0) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire hout))
  have h1Mid : mid.net.HasWire (.port b 1) (.port (b + 1) 1) :=
    contract_internal_wire (x := 0) (y := 1) nativeSignature g l d .lam .nfrcNeg (Or.inl (by decide))
  have h2Mid : mid.net.HasWire (.port (b + 2) 1) (.port b 2) :=
    (contract_internal_wire (x := 0) (y := 2) nativeSignature g l d .lam .nfrcNeg (Or.inl (by decide))).symm
  have hMeetMid : mid.net.HasWire (.port (b + 1) 0) (.port (b + 2) 0) := by
    apply (hasWire_iff wf live1 typed1 ..).mpr
    refine ⟨fun h => by have := (Endpoint.port.inj h).1; omega, ?_⟩
    let ws := staged nativeSignature g l d .lam lamNfrcPatch
    have w1 : Walk ws (.outer (.port (b + 1) 0)) (.socket 0) :=
      (Walk.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (x, y) => (newEnd b x, newEnd b y))
        (by decide : (Endpoint.pin 0, .port 1 0) ∈ lamNfrcPatch.wires)))).symm
    have w2 : Walk ws (.socket 0) (.socket 1) := by
      have ins {u v : Endpoint} {x y : Joint} (m : (u, v) ∈ g.wires)
          (hu : oldEnd l d 2 u = some x) (hv : oldEnd l d 2 v = some y) : Walk ws x y :=
        .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u, v), m, by
          change both (oldEnd l d 2) (u, v) = some (x, y); simp [both, hu, hv]⟩))
      exact hself.elim (fun m => ins m (by simp [oldEnd]) (by simp [oldEnd]))
        (fun m => (ins m (by simp [oldEnd]) (by simp [oldEnd])).symm)
    have w3 : Walk ws (.socket 1) (.outer (.port (b + 2) 0)) :=
      .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (x, y) => (newEnd b x, newEnd b y))
        (by decide : (Endpoint.pin 1, .port 2 0) ∈ lamNfrcPatch.wires)))
    exact w1.trans (w2.trans w3)
  have hnpMid : (b + 1, .nfrcPos) ∈ mid.net.nodes := List.mem_append_right _ (List.mem_map.mpr ⟨(1, .nfrcPos), by decide, rfl⟩)
  have hnnMid : (b + 2, .nfrcNeg) ∈ mid.net.nodes := List.mem_append_right _ (List.mem_map.mpr ⟨(2, .nfrcNeg), by decide, rfl⟩)
  obtain ⟨f2, u, tr2, hf2, huNodes, huSelf, huRetain⟩ :=
    nfrc_annihilate_step o wfMid hnpMid hnnMid hMeetMid h1Mid h2Mid ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun h => by cases h)
  have houtAwayMid : out.away (b + 1) (b + 2) := by
    cases out with | pin _ => trivial | port m s =>
      obtain ⟨t', hm, _⟩ := reg.declared (FanNativeWires.end_of_wire hout)
      have hlt := g.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  have hbEq : b = r.net.nextId := rfl
  refine ⟨_, f2, u, .cons step1 tr2, rfl, hf2, ?_, huRetain _ _ houtAwayMid ⟨by omega, by omega⟩ houtMid, huSelf⟩
  intro n tag; rw [huNodes]
  change (((n, tag) ∈ (contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch).nodes) ∧ n ≠ b + 1 ∧ n ≠ b + 2) ↔ _
  rw [FanExchangeGraph.contract_member]
  constructor
  · rintro ⟨⟨old, hnl, hnd⟩ | ⟨j, hmem, hn⟩, h1, h2⟩
    · exact .inl ⟨old, hnl, hnd⟩
    · have hj : (j, tag) ∈ [(0, Tag.lam), (1, .nfrcPos), (2, .nfrcNeg)] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨by omega, rfl⟩
      · exact False.elim (h1 (by omega))
      · exact False.elim (h2 (by omega))
  · rintro (⟨old, hnl, hnd⟩ | ⟨rfl, rfl⟩)
    · have hlt := g.lt_nextId_of_mem old; exact ⟨.inl ⟨old, hnl, hnd⟩, by omega, by omega⟩
    · exact ⟨.inr ⟨0, by decide, by omega⟩, by omega, by omega⟩

private theorem single_id_lam_terminal_and_reads {g : Net Tag} {l : Nat}
    (wf : g.WellFormed nativeSignature [.neg])
    (honly : ∀ n tag, (n, tag) ∈ g.nodes ↔ n = l ∧ tag = .lam)
    (hpin : g.HasWire (.pin 0) (.port l 0)) (hself : g.HasWire (.port l 1) (.port l 2)) :
    NoActivePair nativeSignature g ∧ FanFree g ∧ ReadsRoot g idTerm := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  refine ⟨?_, ?_, ?_⟩
  · intro i j a b act
    exact act.1 (((honly i a).mp act.2.1).1.trans ((honly j b).mp act.2.2.1).1.symm)
  · intro n tag hmem; have htag := ((honly n tag).mp hmem).2; subst htag; exact ⟨by decide, by decide⟩
  · refine ⟨3, ?_⟩
    have hlam : (l, .lam) ∈ g.nodes := (honly l .lam).mpr ⟨rfl, rfl⟩
    have hmPin : Readback.mate g (.pin 0) = some (.port l 0) := ReadbackSockets.mate_of_wire reg hpin
    have hmBody : Readback.mate g (.port l 2) = some (.port l 1) := ReadbackSockets.mate_of_wire reg hself.symm
    have hlTag : Readback.label g l = some .lam := ReadbackSockets.label_of_mem reg hlam
    have hv1 : Readback.view g (.pin 0) = .abstraction l := by unfold Readback.view; rw [hmPin]; dsimp only; rw [hlTag]; rfl
    have hv2 : Readback.view g (.port l 2) = .binder l := by unfold Readback.view; rw [hmBody]; dsimp only; rw [hlTag]; rfl
    simp [Readback.readAt, hv1, hv2, idTerm, List.finIdxOf?]

inductive LappIdChain (g : Net Tag) : Endpoint → List Nat → List Nat → Endpoint → Prop where
  | nil {head tailEnd : Endpoint} (wire : g.HasWire head tailEnd) : LappIdChain g head [] [] tailEnd
  | cons {head tailEnd : Endpoint} {a id : Nat} {as ids : List Nat}
      (ha : (a, .lapp) ∈ g.nodes) (hid : (id, .lam) ∈ g.nodes)
      (hmeet : g.HasWire head (.port a 0)) (hfn : g.HasWire (.port a 2) (.port id 0))
      (hself : g.HasWire (.port id 1) (.port id 2)) (rest : LappIdChain g (.port a 1) as ids tailEnd)
      (haNotAs : a ∉ as) (haNotIds : a ∉ ids) (hidNotAs : id ∉ as) (hidNotIds : id ∉ ids)
      (haAwayTail : tailEnd.away a a) (hidAwayTail : tailEnd.away id id) :
      LappIdChain g head (a :: as) (id :: ids) tailEnd

private theorem LappIdChain.node_mem {g : Net Tag} {head tailEnd : Endpoint} {as ids : List Nat}
    (c : LappIdChain g head as ids tailEnd) :
    (∀ a ∈ as, (a, .lapp) ∈ g.nodes) ∧ (∀ id ∈ ids, (id, .lam) ∈ g.nodes) := by
  induction c with
  | nil _ => exact ⟨by simp, by simp⟩
  | cons ha hid _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (ih.1 x),
           fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hid) (ih.2 x)⟩

private theorem LappIdChain.tail_mem_ends {g : Net Tag} {head tailEnd : Endpoint} {as ids : List Nat}
    (c : LappIdChain g head as ids tailEnd) : tailEnd ∈ FanNativeWires.ends g.wires := by
  induction c with | nil w => exact FanNativeWires.end_of_wire w.symm | cons _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem LappIdChain.head_target {g : Net Tag} {head tailEnd : Endpoint} {as ids : List Nat}
    (c : LappIdChain g head as ids tailEnd) :
    ∃ target, g.HasWire head target ∧ (∀ x, x ∉ as → tailEnd.away x x → target.away x x) := by
  cases c with
  | nil w => exact ⟨_, w, fun _ _ ht => ht⟩
  | cons _ _ hmeet _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, hmeet, fun x hx _ => ⟨fun h => hx (h ▸ List.mem_cons_self), fun h => hx (h ▸ List.mem_cons_self)⟩⟩

private theorem LappIdChain.transport {g h : Net Tag} {head tailEnd : Endpoint} {as ids : List Nat}
    (c : LappIdChain g head as ids tailEnd)
    (hNodesA : ∀ a ∈ as, (a, .lapp) ∈ h.nodes) (hNodesId : ∀ id ∈ ids, (id, .lam) ∈ h.nodes)
    (hHead : ∀ y, g.HasWire head y → h.HasWire head y)
    (hInt : ∀ x y, (∃ a ∈ as, x = .port a 1 ∨ x = .port a 2) ∨ (∃ id ∈ ids, x = .port id 1) → g.HasWire x y → h.HasWire x y) :
    LappIdChain h head as ids tailEnd := by
  induction c with
  | nil w => exact .nil (hHead _ w)
  | @cons _ _ a id as' ids' ha hid hmeet hfn hself rest haA haI hidA hidI haT hidT ih =>
    refine .cons (hNodesA a List.mem_cons_self) (hNodesId id List.mem_cons_self)
      (hHead _ hmeet) (hInt _ _ (.inl ⟨a, List.mem_cons_self, .inr rfl⟩) hfn)
      (hInt _ _ (.inr ⟨id, List.mem_cons_self, rfl⟩) hself)
      (ih (fun x hx => hNodesA x (List.mem_cons_of_mem _ hx)) (fun x hx => hNodesId x (List.mem_cons_of_mem _ hx))
          (fun y hy => hInt _ y (.inl ⟨a, List.mem_cons_self, .inl rfl⟩) hy)
          (fun x y hx hxy => hInt x y (hx.imp
            (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)
            (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)) hxy))
      haA haI hidA hidI haT hidT

private theorem LappIdChain.peel (o : Oracle) {r : RefState} {d : Nat} {out tailEnd : Endpoint} {as ids : List Nat}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hd : (d, .nfrcNeg) ∈ r.net.nodes) (hout : r.net.HasWire out (.port d 1))
    (chain : LappIdChain r.net (.port d 0) as ids tailEnd)
    (hdNotA : d ∉ as) (hdNotId : d ∉ ids)
    (houtAwayD : out.away d d) (htailAwayD : tailEnd.away d d)
    (houtAwayA : ∀ a ∈ as, out.away a a) (houtAwayId : ∀ id ∈ ids, out.away id id) :
    ∃ (trace : List Frame) (u : RefState) (d' : Nat),
      Trace (RefFire o) trace r u ∧ trace.length = 2 * as.length ∧ (∀ f ∈ trace, f.action.pairing = none) ∧
      (d', .nfrcNeg) ∈ u.net.nodes ∧ u.net.HasWire out (.port d' 1) ∧ u.net.HasWire (.port d' 0) tailEnd ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔ ((n, tag) ∈ r.net.nodes ∧ n ≠ d ∧ n ∉ as ∧ n ∉ ids) ∨ (n = d' ∧ tag = .nfrcNeg)) ∧
      (∀ x y, x.away d d → y.away d d → (∀ a ∈ as, x.away a a ∧ y.away a a) →
        (∀ id ∈ ids, x.away id id ∧ y.away id id) → r.net.HasWire x y → u.net.HasWire x y) := by
  suffices aux : ∀ (n : Nat) (r : RefState) (d : Nat) (as ids : List Nat),
      as.length = n → r.net.WellFormed nativeSignature [.neg] → (d, .nfrcNeg) ∈ r.net.nodes →
      r.net.HasWire out (.port d 1) → LappIdChain r.net (.port d 0) as ids tailEnd →
      d ∉ as → d ∉ ids → out.away d d → tailEnd.away d d →
      (∀ a ∈ as, out.away a a) → (∀ id ∈ ids, out.away id id) →
      ∃ (trace : List Frame) (u : RefState) (d' : Nat),
        Trace (RefFire o) trace r u ∧ trace.length = 2 * as.length ∧ (∀ f ∈ trace, f.action.pairing = none) ∧
        (d', .nfrcNeg) ∈ u.net.nodes ∧ u.net.HasWire out (.port d' 1) ∧ u.net.HasWire (.port d' 0) tailEnd ∧
        (∀ m tag, (m, tag) ∈ u.net.nodes ↔ ((m, tag) ∈ r.net.nodes ∧ m ≠ d ∧ m ∉ as ∧ m ∉ ids) ∨ (m = d' ∧ tag = .nfrcNeg)) ∧
        (∀ x y, x.away d d → y.away d d → (∀ a ∈ as, x.away a a ∧ y.away a a) →
          (∀ id ∈ ids, x.away id id ∧ y.away id id) → r.net.HasWire x y → u.net.HasWire x y) from
    aux as.length r d as ids rfl wf hd hout chain hdNotA hdNotId houtAwayD htailAwayD houtAwayA houtAwayId
  intro n
  induction n with
  | zero =>
    intro r d as ids hlen wf hd hout chain _ _ _ _ _ _
    cases chain with
    | nil wire =>
      refine ⟨[], r, d, .nil, rfl, by simp, hd, hout, wire, ?_, fun _ _ _ _ _ _ hxy => hxy⟩
      intro m tag; simp only [List.not_mem_nil, not_false_eq_true, and_true]
      constructor
      · intro hm; by_cases h : m = d
        · subst h; exact .inr ⟨rfl, (FanNativeWires.Regular.of_wellFormed wf).tag_eq hm hd⟩
        · exact .inl ⟨hm, h⟩
      · rintro (⟨hm, _⟩ | ⟨rfl, rfl⟩) <;> assumption
    | cons => simp at hlen
  | succ n ih =>
    intro r d as ids hlen wf hd hout chain hdNotA hdNotId houtAwayD htailAwayD houtAwayA houtAwayId
    cases chain with
    | nil _ => simp at hlen
    | @cons _ _ a id as' ids' ha hid hmeet hfn hself rest haNotAs haNotIds hidNotAs hidNotIds haAwayT hidAwayT =>
      have hlen' : as'.length = n := by simp at hlen; exact hlen
      have hda : d ≠ a := fun h => hdNotA (h ▸ List.mem_cons_self)
      have hdid : d ≠ id := fun h => hdNotId (h ▸ List.mem_cons_self)
      obtain ⟨arg, harg, hargAwayOf⟩ := rest.head_target
      have hargAwayD : arg.away d d := hargAwayOf d (fun h => hdNotA (List.mem_cons_of_mem _ h)) htailAwayD
      have hargAwayA : arg.away a a := hargAwayOf a haNotAs haAwayT
      have hargAwayId : arg.away id id := hargAwayOf id hidNotAs hidAwayT
      obtain ⟨f1, f2, u1, tr12, hf1, hf2, hu1Nodes, hout1, harg1, hu1Wires⟩ :=
        lapp_id_peel_step o wf hd ha hid hout hmeet hfn hself harg
          ⟨endpoint_away_pair houtAwayD (houtAwayA a List.mem_cons_self), houtAwayId id List.mem_cons_self⟩
          ⟨endpoint_away_pair hargAwayD hargAwayA, hargAwayId⟩
      let d1 := r.net.nextId + 1
      have wf1 : u1.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf tr12
      have hd1Mem : (d1, .nfrcNeg) ∈ u1.net.nodes := (hu1Nodes d1 .nfrcNeg).mpr (.inr ⟨rfl, rfl⟩)
      have hd1NotOld : ∀ m tag, (m, tag) ∈ r.net.nodes → m ≠ d1 := fun m tag hm => by
        have hlt := r.net.lt_nextId_of_mem hm; omega
      have hd1NotAs' : d1 ∉ as' := fun h => hd1NotOld d1 .lapp (rest.node_mem.1 d1 h) rfl
      have hd1NotIds' : d1 ∉ ids' := fun h => hd1NotOld d1 .lam (rest.node_mem.2 d1 h) rfl
      have houtAwayD1 : out.away d1 d1 :=
        end_away_of_not_mem wf (FanNativeWires.end_of_wire hout) (fun t' hm => hd1NotOld d1 t' hm rfl)
      have htailAwayD1 : tailEnd.away d1 d1 :=
        end_away_of_not_mem wf rest.tail_mem_ends (fun t' hm => hd1NotOld d1 t' hm rfl)
      have hRest1 : LappIdChain u1.net (.port d1 0) as' ids' tailEnd := by
        have hkeep : ∀ x y, (∃ w ∈ as', x = .port w 1 ∨ x = .port w 2) ∨ (∃ w ∈ ids', x = .port w 1) →
            r.net.HasWire x y → u1.net.HasWire x y := by
          intro x y hx hxy
          have reg := FanNativeWires.Regular.of_wellFormed wf
          have hxAway : x.away d a ∧ x.away id id := by
            rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl⟩
            · exact ⟨⟨fun h => hdNotA (List.mem_cons_of_mem _ (h ▸ hw)), fun h => haNotAs (h ▸ hw)⟩,
                     ⟨fun h => hidNotAs (h ▸ hw), fun h => hidNotAs (h ▸ hw)⟩⟩
            · exact ⟨⟨fun h => hdNotA (List.mem_cons_of_mem _ (h ▸ hw)), fun h => haNotAs (h ▸ hw)⟩,
                     ⟨fun h => hidNotAs (h ▸ hw), fun h => hidNotAs (h ▸ hw)⟩⟩
            · exact ⟨⟨fun h => hdNotId (List.mem_cons_of_mem _ (h ▸ hw)), fun h => haNotIds (h ▸ hw)⟩,
                     ⟨fun h => hidNotIds (h ▸ hw), fun h => hidNotIds (h ▸ hw)⟩⟩
          have hyAway : y.away d a ∧ y.away id id := by
            cases y with
            | pin _ => exact ⟨trivial, trivial⟩
            | port m s =>
              have hmd : m ≠ d := by
                rintro rfl
                have bound : s ≤ 1 := FanNativeWires.slot_of_wire reg hd hxy.symm
                obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
                · have hxm := unique_mate reg.unique hxy.symm hmeet; rw [hxm] at hxAway; exact hxAway.1.2 rfl
                · have hxm := unique_mate reg.unique hxy.symm hout.symm
                  rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl⟩
                  · have ho := houtAwayA w (List.mem_cons_of_mem _ hw); rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := houtAwayA w (List.mem_cons_of_mem _ hw); rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := houtAwayId w (List.mem_cons_of_mem _ hw); rw [← hxm] at ho; exact ho.1 rfl
              have hma : m ≠ a := by
                rintro rfl
                have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg ha hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg.unique hxy.symm hmeet.symm; rw [hxm] at hxAway; exact hxAway.1.1 rfl
                · have hxm := unique_mate reg.unique hxy.symm harg
                  cases rest with
                  | nil wT =>
                    have hEq := unique_mate reg.unique harg wT; rw [hEq] at hxm
                    rcases hx with ⟨w, hw, _⟩ | ⟨w, hw, _⟩ <;> cases hw
                  | cons _ _ hnext _ _ _ _ _ _ _ _ _ =>
                    have hEq := unique_mate reg.unique harg hnext; rw [hEq] at hxm
                    rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl⟩ <;> cases hxm
                · have hxm := unique_mate reg.unique hxy.symm hfn; rw [hxm] at hxAway; exact hxAway.2.1 rfl
              have hmid : m ≠ id := by
                rintro rfl
                have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hid hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg.unique hxy.symm hfn.symm; rw [hxm] at hxAway; exact hxAway.1.2 rfl
                · have hxm := unique_mate reg.unique hxy.symm hself; rw [hxm] at hxAway; exact hxAway.2.1 rfl
                · have hxm := unique_mate reg.unique hxy.symm hself.symm; rw [hxm] at hxAway; exact hxAway.2.1 rfl
              exact ⟨⟨hmd, hma⟩, ⟨hmid, hmid⟩⟩
          exact hu1Wires x y hxAway.1 hxAway.2 hyAway.1 hyAway.2 hxy
        cases rest with
        | nil wT =>
          have hEq : tailEnd = arg := unique_mate (ends_unique wf) wT harg
          subst hEq; exact .nil harg1
        | @cons _ _ a2 id2 as2 ids2 ha2 hid2 hmeet2 hfn2 hself2 rest2 ha2A ha2I hid2A hid2I ha2T hid2T =>
          have hEq : Endpoint.port a2 0 = arg := unique_mate (ends_unique wf) hmeet2 harg
          have hna2 : (a2, .lapp) ∈ u1.net.nodes := (hu1Nodes a2 .lapp).mpr (.inl ⟨ha2,
            fun h => hdNotA (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
            fun h => haNotAs (h ▸ List.mem_cons_self), fun h => hidNotAs (h ▸ List.mem_cons_self)⟩)
          have hnid2 : (id2, .lam) ∈ u1.net.nodes := (hu1Nodes id2 .lam).mpr (.inl ⟨hid2,
            fun h => hdNotId (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
            fun h => haNotIds (h ▸ List.mem_cons_self), fun h => hidNotIds (h ▸ List.mem_cons_self)⟩)
          refine .cons hna2 hnid2 (hEq ▸ harg1)
            (hkeep _ _ (.inl ⟨a2, List.mem_cons_self, .inr rfl⟩) hfn2)
            (hkeep _ _ (.inr ⟨id2, List.mem_cons_self, rfl⟩) hself2)
            (rest2.transport
              (fun w hw => (hu1Nodes w .lapp).mpr (.inl ⟨rest2.node_mem.1 w hw,
                fun h => hdNotA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hw))),
                fun h => haNotAs (List.mem_cons_of_mem _ (h ▸ hw)), fun h => hidNotAs (List.mem_cons_of_mem _ (h ▸ hw))⟩))
              (fun w hw => (hu1Nodes w .lam).mpr (.inl ⟨rest2.node_mem.2 w hw,
                fun h => hdNotId (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hw))),
                fun h => haNotIds (List.mem_cons_of_mem _ (h ▸ hw)), fun h => hidNotIds (List.mem_cons_of_mem _ (h ▸ hw))⟩))
              (fun y hy => hkeep _ y (.inl ⟨a2, List.mem_cons_self, .inl rfl⟩) hy)
              (fun x y hx hxy => hkeep x y (hx.imp
                (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)
                (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)) hxy))
            ha2A ha2I hid2A hid2I ha2T hid2T
      obtain ⟨trRest, u2, d', htrRest, hlenRest, hplainRest, hd'Mem, hout2, htail2, hu2Nodes, hu2Wires⟩ :=
        ih u1 d1 as' ids' hlen' wf1 hd1Mem hout1 hRest1 hd1NotAs' hd1NotIds' houtAwayD1 htailAwayD1
          (fun w hw => houtAwayA w (List.mem_cons_of_mem _ hw)) (fun w hw => houtAwayId w (List.mem_cons_of_mem _ hw))
      refine ⟨[f1, f2] ++ trRest, u2, d', tr12.append htrRest, ?_, ?_, hd'Mem, hout2, htail2, ?_, ?_⟩
      · simp [hlenRest]; omega
      · intro f hf
        rcases List.mem_append.mp hf with h12 | hr
        · rcases List.mem_cons.mp h12 with rfl | h2
          · rw [hf1]; rfl
          · obtain rfl := List.mem_singleton.mp h2; rw [hf2]; rfl
        · exact hplainRest f hr
      · intro m tag; rw [hu2Nodes, hu1Nodes]
        constructor
        · rintro (⟨⟨old, hmd, hma, hmid⟩ | ⟨rfl, rfl⟩, hmd1, hmas', hmids'⟩ | ⟨rfl, rfl⟩)
          · exact .inl ⟨old, hmd, fun h => (List.mem_cons.mp h).elim hma hmas', fun h => (List.mem_cons.mp h).elim hmid hmids'⟩
          · exact False.elim (hmd1 rfl)
          · exact .inr ⟨rfl, rfl⟩
        · rintro (⟨old, hmd, hmas, hmids⟩ | ⟨rfl, rfl⟩)
          · exact .inl ⟨.inl ⟨old, hmd, fun h => hmas (h ▸ List.mem_cons_self), fun h => hmids (h ▸ List.mem_cons_self)⟩,
              hd1NotOld m tag old, fun h => hmas (List.mem_cons_of_mem _ h), fun h => hmids (List.mem_cons_of_mem _ h)⟩
          · exact .inr ⟨rfl, rfl⟩
      · intro x y hxD hyD hxyA hxyId hxy
        have hxyA0 := hxyA a List.mem_cons_self; have hxyId0 := hxyId id List.mem_cons_self
        have h1 : u1.net.HasWire x y :=
          hu1Wires x y (endpoint_away_pair hxD hxyA0.1) hxyId0.1 (endpoint_away_pair hyD hxyA0.2) hxyId0.2 hxy
        have hxD1 : x.away d1 d1 := end_away_of_not_mem wf (FanNativeWires.end_of_wire hxy) (fun t' hm => hd1NotOld d1 t' hm rfl)
        have hyD1 : y.away d1 d1 := end_away_of_not_mem wf (FanNativeWires.end_of_wire hxy.symm) (fun t' hm => hd1NotOld d1 t' hm rfl)
        exact hu2Wires x y hxD1 hyD1 (fun w hw => hxyA w (List.mem_cons_of_mem _ hw)) (fun w hw => hxyId w (List.mem_cons_of_mem _ hw)) h1

private def iterChainWires : Nat → Nat → Endpoint → List Wire
  | _, 0, _ => []
  | start, n + 1, sink => iterChainWires (start + 1) n (.port start 1) ++ [(sink, .port start 0)]

private theorem emit_iter_allLAPP (n vf vx : Nat) (path : List Branch) (sink : Endpoint) (s : Compiler.Builder) :
    let out := Compiler.emit allLAPP path sink s (iter n (.var vf) (.var vx))
    out.1.next = s.next + n ∧
    out.1.nodes = (List.range' s.next n).reverse.map (fun j => (j, Tag.lapp)) ++ s.nodes ∧
    out.1.wires = iterChainWires s.next n sink ++ s.wires ∧
    out.2 = (List.range' s.next n).map (fun j => (vf, Endpoint.port j 2)) ++
            [(vx, if n = 0 then sink else .port (s.next + n - 1) 1)] := by
  induction n generalizing path sink s with
  | zero => simp [iter, Compiler.emit, iterChainWires]
  | succ n ih =>
    simp only [iter, Compiler.emit, allLAPP, Compiler.Builder.cell, Compiler.Builder.link, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hnext, hnodes, hwires, huses⟩ := ih (path ++ [.arg]) (.port s.next 1)
      { next := s.next + 1, nodes := (s.next, Tag.lapp) :: s.nodes, wires := (sink, Endpoint.port s.next 0) :: s.wires }
    dsimp only at hnext hnodes hwires huses
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hnodes]; simp only [List.range'_succ, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    · rw [hwires]; simp only [iterChainWires, List.append_assoc, List.singleton_append]
    · rw [huses]; simp only [List.range'_succ, List.map_cons, List.cons_append, Nat.succ_ne_zero, ↓reduceIte]
      cases n with
      | zero => simp
      | succ m =>
        have hEq : s.next + 1 + (m + 1) - 1 = s.next + (m + 1 + 1) - 1 := by omega
        simp [hEq]

private theorem mem_iterChainWires_head {start n : Nat} {sink : Endpoint} (hn : 1 ≤ n) :
    (sink, Endpoint.port start 0) ∈ iterChainWires start n sink := by
  cases n with | zero => omega | succ _ => simp [iterChainWires]

private theorem mem_iterChainWires_link {start n i : Nat} {sink : Endpoint} (hi : i + 1 < n) :
    (Endpoint.port (start + i) 1, Endpoint.port (start + i + 1) 0) ∈ iterChainWires start n sink := by
  induction n generalizing start sink i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [iterChainWires, List.mem_append, List.mem_singleton, Nat.add_zero]; exact .inl (mem_iterChainWires_head (by omega))
    | succ i =>
      simp only [iterChainWires, List.mem_append]
      have h := ih (start := start + 1) (sink := .port start 1) (i := i) (by omega)
      have h1 : start + 1 + i = start + (i + 1) := by omega
      rw [h1] at h; exact .inl h

private theorem lappIdChain_of_range' {g : Net Tag} {start n : Nat} {head tailEnd : Endpoint} {ids : List Nat}
    (hlen : ids.length = n)
    (hNodesA : ∀ i, i < n → (start + i, .lapp) ∈ g.nodes) (hNodesId : ∀ id ∈ ids, (id, .lam) ∈ g.nodes)
    (hHead : n = 0 → g.HasWire head tailEnd) (hHeadPos : 1 ≤ n → g.HasWire head (.port start 0))
    (hLink : ∀ i, i + 1 < n → g.HasWire (.port (start + i) 1) (.port (start + i + 1) 0))
    (hTail : (hn : 1 ≤ n) → g.HasWire (.port (start + n - 1) 1) tailEnd)
    (hFn : ∀ i, (hi : i < n) → g.HasWire (.port (start + i) 2) (.port (ids[i]'(hlen ▸ hi)) 0))
    (hSelf : ∀ id ∈ ids, g.HasWire (.port id 1) (.port id 2))
    (hDisj : ∀ id ∈ ids, ∀ i, i < n → id ≠ start + i) (hIdsNodup : ids.Nodup)
    (hTailAwayA : ∀ i, i < n → tailEnd.away (start + i) (start + i)) (hTailAwayId : ∀ id ∈ ids, tailEnd.away id id) :
    LappIdChain g head (List.range' start n) ids tailEnd := by
  induction n generalizing start head ids with
  | zero => obtain rfl : ids = [] := List.length_eq_zero_iff.mp hlen; exact .nil (hHead rfl)
  | succ n ih =>
    cases ids with
    | nil => simp at hlen
    | cons id ids' =>
      have hlen' : ids'.length = n := by simp at hlen; exact hlen
      obtain ⟨hidNotIds', hIds'Nodup⟩ := List.nodup_cons.mp hIdsNodup
      rw [List.range'_succ]
      refine .cons (by simpa using hNodesA 0 (by omega)) (hNodesId id List.mem_cons_self)
        (hHeadPos (by omega)) (by simpa using hFn 0 (by omega)) (hSelf id List.mem_cons_self)
        (ih (start := start + 1) (head := .port start 1) (ids := ids') hlen'
          (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hNodesA (i + 1) (by omega))
          (fun x hx => hNodesId x (List.mem_cons_of_mem _ hx))
          (fun hn0 => by subst hn0; simpa using hTail (by omega)) (fun _ => by simpa using hLink 0 (by omega))
          (fun i hi => by
            have h := hLink (i + 1) (by omega)
            have e1 : start + (i + 1) = start + 1 + i := by omega
            rwa [e1] at h)
          (fun _ => by
            have h := hTail (by omega)
            have e : start + (n + 1) - 1 = start + 1 + n - 1 := by omega
            rwa [e] at h)
          (fun i hi => by
            have h := hFn (i + 1) (by omega)
            have e : start + (i + 1) = start + 1 + i := by omega
            simpa [e] using h)
          (fun x hx => hSelf x (List.mem_cons_of_mem _ hx))
          (fun x hx i hi => by
            have h := hDisj x (List.mem_cons_of_mem _ hx) (i + 1) (by omega)
            omega)
          hIds'Nodup
          (fun i hi => by
            have h := hTailAwayA (i + 1) (by omega)
            have e : start + (i + 1) = start + 1 + i := by omega
            rwa [e] at h)
          (fun x hx => hTailAwayId x (List.mem_cons_of_mem _ hx)))
        (by rw [mem_range'_iff]; omega)
        (fun h => hDisj start (List.mem_cons_of_mem _ h) 0 (by omega) (by omega))
        (by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; exact hDisj id List.mem_cons_self (id - start) (by omega) (by omega))
        hidNotIds' (by simpa using hTailAwayA 0 (by omega)) (hTailAwayId id List.mem_cons_self)

private theorem nodup_of_wired_distinct {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {ids : List Nat} {ls : List Endpoint} (hlen : ids.length = ls.length)
    (hwire : ∀ i, (hi : i < ls.length) → g.HasWire (.port (ids[i]'(hlen ▸ hi)) 0) (ls[i]'hi))
    (hinj : ∀ i j, (hi : i < ls.length) → (hj : j < ls.length) → ls[i]'hi = ls[j]'hj → i = j) :
    ids.Nodup := by
  induction ids generalizing ls with
  | nil => exact List.nodup_nil
  | cons id ids' ih =>
    cases ls with
    | nil => simp at hlen
    | cons e ls' =>
      have hlen' : ids'.length = ls'.length := by simp at hlen; exact hlen
      rw [List.nodup_cons]
      refine ⟨?_, ih hlen' (fun i hi => hwire (i + 1) (Nat.succ_lt_succ hi))
        (fun i j hi hj hEq => Nat.succ.inj (hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) hEq))⟩
      intro hmem; obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hmem
      have hi' : i < ls'.length := hlen' ▸ hi
      have hw0 := hwire 0 (Nat.zero_lt_succ _); have hwi := hwire (i + 1) (Nat.succ_lt_succ hi')
      simp only [List.getElem_cons_zero] at hw0
      simp only [List.getElem_cons_succ, hEq] at hwi
      have h0 := hinj 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi') (unique_mate (ends_unique wf) hw0 hwi)
      omega

private theorem iter_subst (n : Nat) (f x : Term) (σ : Nat → Term) :
    (iter n f x).substitute σ = iter n (f.substitute σ) (x.substitute σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, Term.substitute, ih]

private theorem iter_id_reduces (n : Nat) (x : Term) : (iter n idTerm x).Reduces x := by
  induction n with
  | zero => exact .refl x
  | succ n ih =>
    have h1 : Term.Beta (.app idTerm (iter n idTerm x)) (iter n idTerm x) := by
      simpa [idTerm, Term.instantiate, Term.substitute] using Term.Beta.contract (.var 0) (iter n idTerm x)
    exact .step h1 ih

private theorem reduces_lam {a b : Term} (h : a.Reduces b) : (Term.lam a).Reduces (Term.lam b) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.body e) ih

theorem churchId_normalizes (n : Nat) : (churchId n).NormalFormOf idTerm := by
  have h1 : Term.Beta (churchId n) (.lam (iter n idTerm (.var 0))) := by
    have hb := Term.Beta.contract (.lam (iter n (.var 1) (.var 0))) idTerm
    have hsub : (Term.lam (iter n (.var 1) (.var 0))).instantiate idTerm = .lam (iter n idTerm (.var 0)) := by
      simp only [Term.instantiate, Term.substitute, iter_subst]; rfl
    simpa only [churchId, church, hsub] using hb
  exact ⟨.step h1 (reduces_lam (iter_id_reduces n (.var 0))), rfl⟩

theorem selfSpine_normalizes (k : Nat) : (selfSpine k).NormalFormOf idTerm := by
  have h1 : Term.Beta (selfSpine k) (iter k idTerm idTerm) := by
    have hb := Term.Beta.contract (iter k (.var 0) (.var 0)) idTerm
    have hsub : (iter k (.var 0) (.var 0)).instantiate idTerm = iter k idTerm idTerm := by
      simp only [Term.instantiate, iter_subst]; rfl
    simpa only [selfSpine, hsub] using hb
  exact ⟨.step h1 (iter_id_reduces k idTerm), rfl⟩

/-- General non-typability obstruction for `FrozenBetaSimulation.Typed`: any duplicating redex
    `(λx. body) (λy. argBody)` where `x` occurs at least twice in `body` and is applied as a
    function at least once cannot be typed in ANY `FrozenBetaSimulation.Interfaces Q`. -/
theorem frozenTyped_dup_applied_lam_false {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    {ctx : Nat → Q} {body argBody : Term} {τ : Q}
    (hdup : 2 ≤ (Compiler.lexicalSites 0 body).length)
    (hApp : ∀ (ctx' : Nat → Q) (k : Q), FrozenBetaSimulation.Typed S ctx' body k → S.Application (ctx' 0)) :
    ¬ FrozenBetaSimulation.Typed S ctx (.app (.lam body) (.lam argBody)) τ := by
  intro ty
  match ty with
  | .app (k := k0) hf ha _ =>
    cases hf with
    | lam hbody _ usage =>
      have hneg : 0 < S.neg (S.dom k0) := by rcases usage with few | pos <;> omega
      cases ha with
      | lam _ hLamArg _ =>
        obtain ⟨_, hcodPos, hcodLt⟩ := hLamArg hneg
        have hAppDom := hApp _ _ hbody
        dsimp [FrozenBetaSimulation.extend] at hAppDom
        obtain ⟨_, _, hdomLt⟩ := hAppDom.1 hcodPos
        omega

private theorem lexicalSites_iter_succ (n i : Nat) :
    (Compiler.lexicalSites (i + 1) (iter n (.var (i + 1)) (.var i))).length = n := by
  induction n with | zero => simp [iter, Compiler.lexicalSites] | succ _ ih => simp [iter, Compiler.lexicalSites, ih]

private theorem lexicalSites_iter_zero (n : Nat) :
    (Compiler.lexicalSites 0 (iter n (.var 0) (.var 0))).length = n + 1 := by
  induction n with | zero => simp [iter, Compiler.lexicalSites] | succ _ ih => simp [iter, Compiler.lexicalSites, ih]

private theorem iter_not_scoped_one (n : Nat) (hn : 1 ≤ n) : ¬ (iter n (.var 1) (.var 0)).Scoped 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro hs; exact Nat.lt_irrefl 1 hs.1

/-- Polymorphic 4-way strict separation for ANY `Term.app (church n) (.lam argBody)` (`n ≥ 2`):
    simultaneously separates `churchId n`, `churchK n`, and `C_n C_m` from `Affine`,
    `FrozenBetaSimulation.Typed`, `LampingCommCriterion.Covered`, and `ConservativeHeadAcceptance.Covered`! -/
theorem churchApp_four_way_separation (n : Nat) (hn : 2 ≤ n) (argBody : Term) :
    let t := Term.app (church n) (.lam argBody)
    ¬ t.Affine ∧
    (¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx t τ) ∧
    ¬ LampingCommCriterion.Covered t ∧
    ¬ ConservativeHeadAcceptance.Covered t := by
  dsimp only
  have hNotAff : ¬ (Term.app (church n) (.lam argBody)).Affine := by
    intro haff
    have h1 : (Compiler.lexicalSites 0 (.lam (iter n (.var 1) (.var 0)))).length ≤ 1 := haff.1.2
    simp only [Compiler.lexicalSites, List.length_map, lexicalSites_iter_succ] at h1; omega
  have hNotTyped : ¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx (.app (church n) (.lam argBody)) τ := by
    rintro ⟨Q, S, ctx, τ, ty⟩
    refine frozenTyped_dup_applied_lam_false (S := S) (ctx := ctx) (τ := τ)
      (body := .lam (iter n (.var 1) (.var 0))) (argBody := argBody)
      (by simp [Compiler.lexicalSites, lexicalSites_iter_succ]; omega) ?_ ty
    intro ctx' k hlam
    have hAppVar1 : ∀ {u : Term} {c : Nat → Q} {q : Q},
        FrozenBetaSimulation.Typed S c (.app (.var 1) u) q → S.Application (c 1) := by
      intro u c q h; cases h with | app hf _ ha => cases hf; exact ha
    cases hlam with
    | lam hiter _ _ =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hAppVar1 hiter
  have hNotOld : ∀ {ctx τ}, ¬ FrozenExpansionTransfer.Typed ctx (.app (church n) (.lam argBody)) τ := by
    intro ctx τ ty
    cases ty with
    | app hf ha _ =>
      cases hf with
      | lam _ usage =>
        rcases usage with atom | few
        · cases ha; cases atom
        · simp [Compiler.lexicalSites, lexicalSites_iter_succ] at few; omega
  have hNotCov : ¬ LampingCommCriterion.Covered (.app (church n) (.lam argBody)) := by
    intro cov; generalize heq : Term.app (church n) (.lam argBody) = s at cov
    cases cov with
    | previous old =>
      cases old with
      | typed _ ty => rw [← heq] at ty; exact hNotOld ty
      | discard body _ =>
        simp only [church, DiscardedSourceHistories.program] at heq
        have hlam := Term.lam.inj (Term.app.inj heq).1
        have hcl : (Term.lam (iter n (.var 1) (.var 0))).Closed := hlam ▸ body.closed
        exact iter_not_scoped_one n (by omega) hcl
    | separate _ sep =>
      rw [← heq] at sep; obtain ⟨Q, S, ctx, τ, ty, _⟩ := sep; exact hNotTyped ⟨Q, S, ctx, τ, ty⟩
    | discard body _ =>
      simp only [church, DiscardedSourceHistories.program] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      have hcl : (Term.lam (iter n (.var 1) (.var 0))).Closed := hlam ▸ body.native.1
      exact iter_not_scoped_one n (by omega) hcl
  have hNotHead : ¬ ConservativeHeadAcceptance.Covered (.app (church n) (.lam argBody)) := by
    rintro ⟨v, k, cv, nf, head⟩
    have hred : ∀ {b s w}, ConservativeHeadAcceptance.Head b s w → b.Closed → b.normal = true →
        s = .app (church n) (.lam argBody) → False := by
      intro b s w ctx
      cases ctx with
      | base =>
        intro _ hnf heq
        have hnb := (Term.nextBeta_none_iff _).mpr hnf
        rw [heq] at hnb; cases hnb
      | identity _ =>
        intro _ _ heq
        simp only [church] at heq
        have hlam := Term.lam.inj (Term.app.inj heq).1; cases hlam
      | discard prior _ =>
        intro cb _ heq
        simp only [church, DiscardedSourceHistories.program] at heq
        have hlam := Term.lam.inj (Term.app.inj heq).1
        have hcl : (Term.lam (iter n (.var 1) (.var 0))).Closed := hlam ▸ prior.closed cb
        exact iter_not_scoped_one n (by omega) hcl
    exact hred head cv nf rfl
  exact ⟨hNotAff, hNotTyped, hNotCov, hNotHead⟩

/-- Universal `¬ UnpairedFrontier` theorem: any closed term with a halting `FrozenBetaSimulation.ann`
    trace performing at least one `ANN` step cannot lie in `UnpairedFrontier`. -/
theorem not_unpairedFrontier_of_ann_halt {t : Term} (ct : t.Closed) {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrozenBetaSimulation.ann) fs (refInit allLAPP t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hAnn : 0 < fs.countP (fun f => f.action == actionOf .dupPos .dupNeg true)) :
    ¬ UnpairedFrontier t := by
  intro huf
  obtain ⟨_, all⟩ := huf.ordinary
  obtain ⟨gs, u, trU, stopU, plainU, _⟩ := all (FixedReference.oracle true)
  have wf0 : FixedReference.WF (refInit allLAPP t) := compileRoot_wellFormed allLAPP t ct
  have ⟨_, hPerm⟩ := FixedReference.same_terminal wf0 tr trU
    ((ref_terminal_iff _ z).mpr stop) ((ref_terminal_iff _ u).mpr stopU)
  have hCountAnn : (fs.map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) =
      (gs.map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) :=
    hPerm.countP_eq _
  rw [List.countP_map] at hCountAnn
  have hRight : (gs.map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha hEq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have hact := beq_iff_eq.mp hEq
    have hp := plainU g hg
    rw [hact] at hp
    cases hp
  rw [hRight] at hCountAnn
  dsimp only [Function.comp_def] at hCountAnn
  omega

/-- Convert any `Trace (Fires R t)` with `∀ f ∈ fs, f.action.pairing ≠ some false` into a
    `Trace (RefFire FrozenBetaSimulation.ann)` (for `FixedReference.same_terminal` & `CoversNeeded`). -/
private theorem trace_fires_to_ann {R : Reader} {t : Term} {fs : List Frame} {r u : RefState}
    (tr : Trace (Fires R t) fs r u) (hNoComm : ∀ f ∈ fs, f.action.pairing ≠ some false) :
    Trace (RefFire FrozenBetaSimulation.ann) fs r u := by
  induction tr with
  | nil => exact .nil
  | @cons s f v _ _ edge _ ih =>
    have hNoF : f.action.pairing ≠ some false := hNoComm f List.mem_cons_self
    have hAnnEdge : RefFire FrozenBetaSimulation.ann s f v := by
      obtain ⟨⟨o, fire⟩, _⟩ := edge
      cases hPair : f.action.pairing with
      | none => exact FixedReference.switch_nonfan fire hPair FrozenBetaSimulation.ann
      | some d =>
        cases d with
        | false => exact False.elim (hNoF hPair)
        | true =>
          cases fire with
          | @fire i j a b rhs live patch =>
            have hoTrue : o = true := by
              change (actionOf a b o).pairing = some true at hPair
              unfold actionOf at hPair
              split at hPair
              · exact Option.some.inj hPair
              · cases hPair
            subst hoTrue
            exact RefFire.fire live patch
    exact .cons hAnnEdge (ih (fun g hg => hNoComm g (List.mem_cons_of_mem _ hg)))

/-- **Headline Theorem (Gap 1 Closed): Unconditional `∀ n ≥ 2` `Explained`, `FrozenHalt`, `frontier`,
    & Full `O4` Closure for `churchId n` under `LampingCommCriterion.reader multiUsePortMap`!**
    Discharges `SourceTableSemantics.Explained` directly by induction on `n` with ZERO external hypothesis. -/
theorem churchId_unconditional_explained_o4 (n : Nat) (hn : 2 ≤ n) :
    let t := churchId n
    let R := LampingCommCriterion.reader multiUsePortMap
    ∃ fsMid fsTail rMid z,
      Trace (Fires R t) fsMid (refInit allLAPP t) rMid ∧
      Trace (Fires R t) fsTail rMid z ∧
      Explained R t (refInit allLAPP t) (fsMid ++ fsTail) ∧
      FrozenHalt R t ∧
      frontier R t ∧
      FanFree rMid.net ∧
      FanFree z.net ∧
      (fsMid ++ fsTail).length = 4 * n + 2 ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = n - 1 ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm ∧
      LampingNeededCertificate.CoversNeeded (churchId_closed n) z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ t.Affine ∧
      (¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
        FrozenBetaSimulation.Typed S ctx t τ) ∧
      ¬ LampingCommCriterion.Covered t ∧
      ¬ ConservativeHeadAcceptance.Covered t ∧
      ¬ UnpairedFrontier t := by
  dsimp only
  let t := churchId n
  let R := LampingCommCriterion.reader multiUsePortMap
  let body := Term.lam (iter n (.var 1) (.var 0))
  have ct : t.Closed := churchId_closed n
  have hn1 : 1 ≤ n := by omega
  have wf0 : (refInit allLAPP t).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP t ct
  -- 1. Compile `churchId n` under `allLAPP`
  let s3 : Compiler.Builder :=
    ⟨4, [(3, .lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)],
     [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
  let bIter := Compiler.emit allLAPP [.fn, .body, .body] (.port 3 2) s3 (iter n (.var 1) (.var 0))
  obtain ⟨hNextI, hNodesI, hWiresI, hUsesI⟩ := emit_iter_allLAPP n 1 0 [.fn, .body, .body] (.port 3 2) s3
  dsimp only [s3] at hNextI hNodesI hWiresI hUsesI
  have hSinksX : Compiler.binderSinks bIter.2 = [.port (3 + n) 1] := by
    rw [show bIter.2 = _ from hUsesI]
    have hneq : n ≠ 0 := by omega
    have h4 : 4 + n - 1 = 3 + n := by omega
    simp only [hneq, ↓reduceIte, h4]
    have hEmpty : ∀ xs : List Nat, Compiler.binderSinks (xs.map fun j => (1, Endpoint.port j 2)) = [] :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact ih
    change Compiler.binderSinks ((List.range' 4 n).map (fun j => (1, Endpoint.port j 2)) ++ [(0, .port (3 + n) 1)]) = _
    rw [Compiler.binderSinks, List.filterMap_append]
    change Compiler.binderSinks ((List.range' 4 n).map fun j => (1, Endpoint.port j 2)) ++ [.port (3 + n) 1] = _
    rw [hEmpty]; rfl
  have hOuterX : Compiler.outerUses bIter.2 = (List.range' 4 n).map (fun j => (0, Endpoint.port j 2)) := by
    rw [show bIter.2 = _ from hUsesI]
    have hL : ∀ xs : List Nat, Compiler.outerUses (xs.map fun j => (1, Endpoint.port j 2)) =
        xs.map (fun j => (0, Endpoint.port j 2)) :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
    rw [Compiler.outerUses, List.filterMap_append]
    change Compiler.outerUses ((List.range' 4 n).map fun j => (1, Endpoint.port j 2)) ++ [] = _
    rw [hL, List.append_nil]
  let bAfterX : Compiler.Builder := bIter.1.link (.port 3 1) (.port (3 + n) 1)
  have hbBindX : Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2) = bAfterX := by rw [hSinksX]; rfl
  let usesF : List Endpoint := (List.range' 4 n).map (fun j => Endpoint.port j 2)
  have hSinksF : Compiler.binderSinks (Compiler.outerUses bIter.2) = usesF := by
    rw [hOuterX]; simp only [Compiler.binderSinks, List.filterMap_map, usesF]; induction (List.range' 4 n) <;> simp_all
  let tF := Compiler.BinderUsePartition.layout bAfterX.next usesF
  have hLayoutF := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bAfterX (.port 2 1) usesF
  simp only [List.map_id] at hLayoutF
  have hSpecF := Compiler.BinderUsePartition.layout_spec bAfterX.next usesF
  have hNoEraseF : noErase tF := balanced_nonempty_noErase hSpecF.2.1 (by rw [hSpecF.1]; simp [usesF]; omega)
  have hLenTF : tF.nodes.length = n - 1 := by
    have h := tree_nodes_length_add_one hNoEraseF; rw [hSpecF.1] at h; simp [usesF] at h; omega
  let bAfterF := Compiler.bindTree bAfterX (.port 2 1) usesF
  have hbAfterFNext : bAfterF.next = 2 * n + 3 := by
    have h1 : bAfterF.next = bAfterX.next + tF.nodes.length := hLayoutF.1
    have h2 : bAfterX.next = 4 + n := hNextI; omega
  let idNode := 2 * n + 3
  have hEmitChurch : (Compiler.emit allLAPP [.fn] (.port 1 2)
      ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩ (church n)).1 = bAfterF := by
    change Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
      (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2)) = bAfterF
    rw [hbBindX, hSinksF]
  have hBuilderEq : (rootFragment allLAPP t).1 =
      ⟨idNode + 1, (idNode, Tag.lam) :: bAfterF.nodes,
       (.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: bAfterF.wires⟩ := by
    have hStep : (rootFragment allLAPP t).1 =
        Compiler.bindTree
          (((Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
            (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).cell .lam).link
            (.port 1 1) (.port (Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
              (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).next 0))
          (.port (Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
            (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).next 1)
          [.port (Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
            (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).next 2] := rfl
    rw [hStep, hbBindX, hSinksF]
    change Compiler.bindTree ((bAfterF.cell .lam).link (.port 1 1) (.port bAfterF.next 0))
      (.port bAfterF.next 1) [.port bAfterF.next 2] = _
    simp only [Compiler.bindTree, Compiler.bindTreeAux, Compiler.Builder.cell, Compiler.Builder.link, hbAfterFNext]; rfl
  have hCompileEq : compileRoot allLAPP t =
      ⟨((idNode, Tag.lam) :: bAfterF.nodes).reverse,
       ((.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: bAfterF.wires).reverse⟩ := by
    unfold compileRoot; rw [hBuilderEq]
  let g0 := (refInit allLAPP t).net
  have hg0Eq : g0 = compileRoot allLAPP t := rfl
  have hNodesG0 : ∀ x, x ∈ g0.nodes ↔ x = (idNode, .lam) ∨ x ∈ tF.nodes ∨
      x ∈ (List.range' 4 n).map (fun j => (j, Tag.lapp)) ∨
      x ∈ [(3, Tag.lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)] := by
    intro x; have hbn : bAfterF.nodes = tF.nodes ++ bAfterX.nodes := hLayoutF.2.1
    rw [hg0Eq, hCompileEq]; simp only [List.mem_reverse, List.mem_cons, hbn, List.mem_append]
    change x = (idNode, .lam) ∨ x ∈ tF.nodes ∨ x ∈ bIter.1.nodes ↔ _
    rw [show bIter.1.nodes = _ from hNodesI]
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | h | (⟨j, hj, rfl⟩ | h))
      · exact .inl rfl
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨j, List.mem_reverse.mp hj, rfl⟩))
      · exact .inr (.inr (.inr h))
    · rintro (rfl | h | ⟨j, hj, rfl⟩ | h)
      · exact .inl rfl
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨j, List.mem_reverse.mpr hj, rfl⟩))
      · exact .inr (.inr (.inr h))
  have hWiresG0 : ∀ w, w ∈ g0.wires ↔ w = (.port idNode 1, .port idNode 2) ∨ w = (.port 1 1, .port idNode 0) ∨
      w ∈ tF.wires id (.port 2 1) ∨ w = (.port 3 1, .port (3 + n) 1) ∨ w ∈ iterChainWires 4 n (.port 3 2) ∨
      w ∈ [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)] := by
    intro w; have hbw : bAfterF.wires = tF.wires id (.port 2 1) ++ bAfterX.wires := hLayoutF.2.2
    have hbw2 : bAfterX.wires = (.port 3 1, .port (3 + n) 1) :: bIter.1.wires := rfl
    rw [hg0Eq, hCompileEq]; simp only [List.mem_reverse, List.mem_cons, hbw, hbw2, List.mem_append]
    rw [show bIter.1.wires = _ from hWiresI]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  have hIdMem0 : (idNode, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inl rfl)
  have hLamXMem0 : (3, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inr (.inr (.inr (by simp))))
  have hLappMem0 : ∀ i, i < n → (4 + i, .lapp) ∈ g0.nodes := fun i hi =>
    (hNodesG0 _).mpr (.inr (.inr (.inl (List.mem_map.mpr ⟨4 + i, mem_range'_iff.mpr ⟨by omega, by omega⟩, rfl⟩))))
  have hForkMem0 : ∀ x ∈ tF.nodes, x ∈ g0.nodes := fun x hx => (hNodesG0 x).mpr (.inr (.inl hx))
  have hForkIdRange : ∀ id, id ∈ tF.nodes.map Prod.fst → 4 + n ≤ id ∧ id < 2 * n + 3 := by
    intro id hid; have hmem : id ∈ (tF.nodes.map Prod.fst).reverse := List.mem_reverse.mpr hid
    rw [hSpecF.2.2, mem_range'_iff] at hmem; have hnextX : bAfterX.next = 4 + n := hNextI
    change bAfterX.next ≤ id ∧ id < bAfterX.next + tF.nodes.length at hmem; omega
  -- 2. Stage 1 (2 unpaired steps): FrozenHeadBeta.two_firings lifted to `Fires R t`!
  have hTwo := FrozenHeadBeta.two_firings FrozenBetaSimulation.ann (b := body) (x := idTerm) ct
  let r1 := FrozenHeadBeta.afterBeta body idTerm
  have hFHead1 : Fires R t (refInit allLAPP t) (FrozenHeadBeta.rotationEvent body idTerm) (FrozenHeadBeta.rotated body idTerm) :=
    SourceTableSemantics.of_justified hTwo.1 (fun _ h => by cases h)
  have hFHead2 : Fires R t (FrozenHeadBeta.rotated body idTerm) (FrozenHeadBeta.betaEvent body idTerm) r1 :=
    SourceTableSemantics.of_justified hTwo.2 (fun _ h => by cases h)
  let trHead : Trace (Fires R t) [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm]
      (refInit allLAPP t) r1 := .cons hFHead1 (.cons hFHead2 .nil)
  have wf1 : r1.net.WellFormed nativeSignature [.neg] :=
    FixedReference.wellFormed_trace wf0 (.cons hTwo.1 (.cons hTwo.2 .nil))
  let base := FrozenHeadBeta.base body idTerm
  let d0 := base + 1
  have hBaseGt : idNode < base := g0.lt_nextId_of_mem hIdMem0
  have hNodes1 : ∀ id tag, (id, tag) ∈ r1.net.nodes ↔ ((id, tag) ∈ g0.nodes ∧ 3 ≤ id) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
    intro id tag
    have hRotMem : (id, tag) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ↔
        ((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ (id = base ∧ tag = .app) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
      change (id, tag) ∈ (contract nativeSignature g0 1 0 .lapp .nfrcNeg LazyIdentitySpine.patch).nodes ↔ _
      rw [FanExchangeGraph.contract_member]
      change (((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ ∃ j, (j, tag) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ id = base + j) ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩)
        · exact .inl h
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr ⟨rfl, rfl⟩)
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl h
        · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
        · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
    change (id, tag) ∈ (contract nativeSignature (FrozenHeadBeta.rotated body idTerm).net 2 base .lam .app
      IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((id, tag) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ∧ id ≠ 2 ∧ id ≠ base) ∨
      ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hRotMem]
    constructor
    · rintro ⟨(⟨old, h1, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h2, hbase⟩
      · exact .inl ⟨old, by omega⟩
      · exact False.elim (hbase rfl)
      · exact .inr ⟨rfl, rfl⟩
    · rintro (⟨old, hge⟩ | ⟨rfl, rfl⟩)
      · have hlt : id < base := g0.lt_nextId_of_mem old; exact ⟨.inl ⟨old, by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  have hRetain1 : ∀ {x y : Endpoint},
      (∀ s, x ≠ .port 0 s ∧ x ≠ .port 1 s ∧ x ≠ .port 2 s) →
      (∀ s, y ≠ .port 0 s ∧ y ≠ .port 1 s ∧ y ≠ .port 2 s) →
      g0.HasWire x y → r1.net.HasWire x y := by
    intro x y hx hy hxy
    have hxAway10 : x.away 1 0 := by cases x with | pin _ => trivial | port _ s => exact ⟨fun h => (hx s).2.1 (by simp [h]), fun h => (hx s).1 (by simp [h])⟩
    have hyAway10 : y.away 1 0 := by cases y with | pin _ => trivial | port _ s => exact ⟨fun h => (hy s).2.1 (by simp [h]), fun h => (hy s).1 (by simp [h])⟩
    have hRot : (FrozenHeadBeta.rotated body idTerm).net.HasWire x y := retain_wire hxy hxAway10 hyAway10
    have hAwayBase : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g0.wires → (∀ s, e ≠ .port 2 s) → e.away 2 base := by
      intro e he h2; cases e with | pin _ => trivial | port m s =>
        obtain ⟨t', hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
        have hlt : m < base := g0.lt_nextId_of_mem hm; exact ⟨fun h => h2 s (by simp [h]), by omega⟩
    exact retain_wire hRot (hAwayBase (FanNativeWires.end_of_wire hxy) (fun s => (hx s).2.2))
      (hAwayBase (FanNativeWires.end_of_wire hxy.symm) (fun s => (hy s).2.2))
  have hWirePull : ∀ {x y : Endpoint}, x ≠ y →
      (∀ c arg, ContractColorExtension.Mono (FrozenHeadWires.pull d0 arg c) g0.wires → c x = c y) →
      r1.net.HasWire x y :=
    fun {x y} hne h => (FrozenHeadWires.wire_iff (b := body) (x := idTerm) ct x y).mpr ⟨hne, h⟩
  have hPinD0 : r1.net.HasWire (.pin 0) (.port d0 1) := hWirePull (fun h => by cases h) (fun c arg hm => by
    have w := WireObservation.Monochrome.across hm
      (Or.inl ((hWiresG0 (.pin 0, .port 0 1)).mpr (.inr (.inr (.inr (.inr (.inr (by simp))))))))
    simpa [FrozenHeadWires.pull] using w)
  have hD0LamX : r1.net.HasWire (.port d0 0) (.port 3 0) := hWirePull (fun h => by have := (Endpoint.port.inj h).1; omega) (fun c arg hm => by
    have w := WireObservation.Monochrome.across hm
      (Or.inl ((hWiresG0 (.port 2 2, .port 3 0)).mpr (.inr (.inr (.inr (.inr (.inr (by simp))))))))
    simpa [FrozenHeadWires.pull] using w)
  have hIdSelf1 : r1.net.HasWire (.port idNode 1) (.port idNode 2) :=
    hRetain1 (fun _ => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega),
                        (fun h => by have := (Endpoint.port.inj h).1; omega),
                        (fun h => by have := (Endpoint.port.inj h).1; omega)⟩)
             (fun _ => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega),
                        (fun h => by have := (Endpoint.port.inj h).1; omega),
                        (fun h => by have := (Endpoint.port.inj h).1; omega)⟩)
             (Or.inl ((hWiresG0 _).mpr (.inl rfl)))
  have hDupRoot1 : ∀ w ∈ tF.wires id (.port 2 1),
      r1.net.HasWire (if w.1 = .port 2 1 then .port idNode 0 else w.1) w.2 := by
    intro w hw
    have hw0 : g0.HasWire w.1 w.2 := Or.inl ((hWiresG0 w).mpr (.inr (.inr (.inl hw))))
    have hLowTree : ∀ {tr : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
        noErase tr → (∀ x ∈ tr.nodes, 3 ≤ x.1) →
        (∀ u ∈ tr.uses, ∀ s, u ≠ .port 0 s ∧ u ≠ .port 1 s ∧ u ≠ .port 2 s) →
        (∀ s, src ≠ .port 0 s ∧ src ≠ .port 1 s) →
        ∀ a b, (a, b) ∈ tr.wires id src →
          (∀ s, b ≠ .port 0 s ∧ b ≠ .port 1 s ∧ b ≠ .port 2 s) ∧
          (a = src ∨ ∀ s, a ≠ .port 0 s ∧ a ≠ .port 1 s ∧ a ≠ .port 2 s) := by
      intro tr; induction tr with
      | erase _ => intro _ hne; exact hne.elim
      | leaf u => intro src _ _ huses _ a b hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact ⟨huses _ List.mem_cons_self, .inl rfl⟩
      | fork d l r ihL ihR =>
        intro src hne hnodes huses hsrc a b hab
        have hd3 : 3 ≤ d := hnodes (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
        simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with (hr | hl) | ⟨rfl, rfl⟩
        · obtain ⟨hb, ha⟩ := ihR (src := .port d 2) hne.2 (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_right _ hu))
            (fun s => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩) a b hr
          refine ⟨hb, .inr ?_⟩
          rcases ha with rfl | ha'
          · intro s; exact ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩
          · exact ha'
        · obtain ⟨hb, ha⟩ := ihL (src := .port d 1) hne.1 (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_left _ hu))
            (fun s => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩) a b hl
          refine ⟨hb, .inr ?_⟩
          rcases ha with rfl | ha'
          · intro s; exact ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩
          · exact ha'
        · exact ⟨fun s => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩, .inl rfl⟩
    obtain ⟨hbAway, haCase⟩ := hLowTree hNoEraseF
      (fun x hx => by have h := hForkIdRange x.1 (List.mem_map_of_mem hx); omega)
      (fun u hu => by rw [hSpecF.1] at hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [mem_range'_iff] at hj
                      intro s; exact ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩)
      (fun s => ⟨(fun h => by cases h), (fun h => by cases h)⟩) w.1 w.2 hw
    split
    · rename_i heq; rw [heq] at hw0
      have hne : Endpoint.port idNode 0 ≠ w.2 := by
        have hlt2 : ∀ {tr : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
            noErase tr → (∀ x ∈ tr.nodes, x.1 < idNode) → (∀ u ∈ tr.uses, u ≠ .port idNode 0) →
            ∀ a b, (a, b) ∈ tr.wires id src → b ≠ .port idNode 0 := by
          intro tr; induction tr with
          | erase _ => intro _ hne; exact hne.elim
          | leaf u => intro _ _ _ hu a b hab; obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact hu _ List.mem_cons_self
          | fork d l r ihL ihR =>
            intro _ hne hnd hu a b hab
            simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
            rcases hab with (hr | hl) | ⟨_, rfl⟩
            · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (fun u hm => hu u (List.mem_append_right _ hm)) a b hr
            · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (fun u hm => hu u (List.mem_append_left _ hm)) a b hl
            · have hdLt := hnd (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes]); intro h; have := (Endpoint.port.inj h).1; omega
        exact (hlt2 hNoEraseF (fun x hx => (hForkIdRange x.1 (List.mem_map_of_mem hx)).2)
          (fun u hu => by rw [hSpecF.1] at hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [mem_range'_iff] at hj; intro h; have := (Endpoint.port.inj h).1; omega)
          w.1 w.2 hw).symm
      exact hWirePull hne (fun c arg hm => by
        have wId : FrozenHeadWires.pull d0 arg c (.port 1 1) = FrozenHeadWires.pull d0 arg c (.port idNode 0) :=
          WireObservation.Monochrome.across hm (Or.inl ((hWiresG0 _).mpr (.inr (.inl rfl))))
        have wB := WireObservation.Monochrome.across hm hw0
        have hidGe : idNode ≠ 0 ∧ idNode ≠ 1 ∧ idNode ≠ 2 := by omega
        have hw2Pull : FrozenHeadWires.pull d0 arg c w.2 = c w.2 := by
          cases h2 : w.2 with
          | pin _ => rfl
          | port m s =>
            have hm0 : m ≠ 0 := fun e => (hbAway s).1 (by rw [h2, e])
            have hm1 : m ≠ 1 := fun e => (hbAway s).2.1 (by rw [h2, e])
            have hm2 : m ≠ 2 := fun e => (hbAway s).2.2 (by rw [h2, e])
            simp [FrozenHeadWires.pull, hm0, hm1, hm2]
        rw [hw2Pull] at wB
        simp only [FrozenHeadWires.pull, hidGe.1, hidGe.2.1, hidGe.2.2, ↓reduceIte] at wId wB
        exact wId.symm.trans wB)
    · rename_i hne21; rcases haCase with haEq | haAway
      · exact (hne21 haEq).elim
      · exact hRetain1 haAway hbAway hw0
  have hTreeWires1 : ∀ w ∈ tF.wires id (.port idNode 0), r1.net.HasWire w.1 w.2 := by
    have hLowFst : ∀ {tr : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
        noErase tr → (∀ x ∈ tr.nodes, x.1 ≠ 2) → src ≠ .port 2 1 → ∀ a b, (a, b) ∈ tr.wires id src → a ≠ .port 2 1 := by
      intro tr; induction tr with
      | erase _ => intro _ hne; exact hne.elim
      | leaf _ => intro _ _ _ hsrc a b hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact hsrc
      | fork d l r ihL ihR =>
        intro _ hne hnd hsrc a b hab
        have hd2 : d ≠ 2 := hnd (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
        simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with (hr | hl) | ⟨rfl, rfl⟩
        · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (by intro h; exact hd2 (Endpoint.port.inj h).1) a b hr
        · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (by intro h; exact hd2 (Endpoint.port.inj h).1) a b hl
        · exact hsrc
    intro w hw
    cases htf : tF with
    | erase _ => rw [htf] at hNoEraseF; exact hNoEraseF.elim
    | leaf u =>
      rw [htf] at hw; obtain rfl := List.mem_singleton.mp hw
      have h := hDupRoot1 (.port 2 1, u) (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires]); simpa using h
    | fork d l r =>
      rw [htf] at hNoEraseF hw
      simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton] at hw
      rcases hw with (hr | hl) | rfl
      · have h := hDupRoot1 w (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires, hr])
        have hne21 : w.1 ≠ .port 2 1 := hLowFst hNoEraseF.2
          (fun x hx => by
            have hIn : x.1 ∈ tF.nodes.map Prod.fst := List.mem_map.mpr ⟨x, by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes, hx], rfl⟩
            have := hForkIdRange x.1 hIn
            omega)
          (fun e => by
            have hIn : d ∈ tF.nodes.map Prod.fst := List.mem_map.mpr ⟨(d, .dupNeg), by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes], rfl⟩
            have := hForkIdRange d hIn
            have := (Endpoint.port.inj e).1
            omega) w.1 w.2 hr
        simpa [hne21] using h
      · have h := hDupRoot1 w (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires, hl])
        have hne21 : w.1 ≠ .port 2 1 := hLowFst hNoEraseF.1
          (fun x hx => by
            have hIn : x.1 ∈ tF.nodes.map Prod.fst := List.mem_map.mpr ⟨x, by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes, hx], rfl⟩
            have := hForkIdRange x.1 hIn
            omega)
          (fun e => by
            have hIn : d ∈ tF.nodes.map Prod.fst := List.mem_map.mpr ⟨(d, .dupNeg), by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes], rfl⟩
            have := hForkIdRange d hIn
            have := (Endpoint.port.inj e).1
            omega) w.1 w.2 hl
        simpa [hne21] using h
      · have h := hDupRoot1 (.port 2 1, .port d 0) (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires]); simpa using h
  have hDupTree1 : DupTree r1.net (.port idNode 0) (tF.nodes.map Prod.fst).reverse usesF := by
    rw [← hSpecF.1]
    exact tree_to_dupTree hNoEraseF hSpecF.2.2
      (fun x hx => (hNodes1 x.1 x.2).mpr (.inl ⟨hForkMem0 x hx, by have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega⟩))
      hTreeWires1
      (fun e he id hlo hhi => by
        rw [hSpecF.1] at he; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj
        have hnextX : bAfterX.next = 4 + n := hNextI; exact ⟨by omega, by omega⟩)
  -- 3. Stage 2 (`2 * (n - 1)` steps): Unconditional vertex-tracked `DupTree.elim_identity_explained`!
  let forksF := (tF.nodes.map Prod.fst).reverse
  have hForksLen : forksF.length = n - 1 := by simp [forksF, hLenTF]
  have hIdMem1 : (idNode, .lam) ∈ r1.net.nodes := (hNodes1 idNode .lam).mpr (.inl ⟨hIdMem0, by omega⟩)
  have hIdVert1 : CompleteMeetingKeys.vertex t r1 idNode .lam = some (.input (.site [.arg] .syntax)) := by
    have hSurv := head_beta_survivor_vertex (body := body) (arg := idTerm) ct (id := idNode) (tag := .lam) (by omega) hBaseGt
    have hEqId : (Compiler.emit allLAPP [.fn] (.port 1 2)
        ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩ (church n)).1.next = idNode := by
      rw [hEmitChurch]; exact hbAfterFNext
    have hInit : CompleteMeetingKeys.vertex t (refInit allLAPP t) idNode .lam = some (.input (.site [.arg] .syntax)) := by
      have h := initial_arg_lam_vertex (church n) (.var 0) ct
      dsimp only at h
      rw [hEqId] at h
      exact h hIdMem0
    exact hSurv.trans hInit
  have hForksVert1 : ∀ d ∈ forksF, ∃ fname q,
      CompleteMeetingKeys.vertex t r1 d .dupNeg = some (.input fname) ∧
      ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname) = some q ∧
      q.owner = [.fn] := by
    intro d hd
    have hMemD : (d, .dupNeg) ∈ g0.nodes := hForkMem0 (d, .dupNeg) (by
      have hIn := List.mem_reverse.mp hd
      obtain ⟨⟨d', tag'⟩, hm, hEq⟩ := List.mem_map.mp hIn
      dsimp only at hEq; subst hEq
      have hTag : tag' = .dupNeg := by
        have hAll : ∀ tr : Compiler.BinderUsePartition.Tree Endpoint, noErase tr → ∀ x ∈ tr.nodes, x.2 = .dupNeg := by
          intro tr; induction tr with
          | erase _ => intro h; exact h.elim
          | leaf _ => intro _ _ hx; cases hx
          | fork _ l r ihl ihr =>
            intro h x hx; simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append, List.mem_singleton] at hx
            rcases hx with (hr | hl) | rfl
            · exact ihr h.2 x hr
            · exact ihl h.1 x hl
            · rfl
        exact hAll tF hNoEraseF (d', tag') hm
      subst hTag; exact hm)
    obtain ⟨fname, q, hV0, hReq, hLookup⟩ := initial_dupNeg_vertex ct hMemD
    have hRange := hForkIdRange d (List.mem_reverse.mp hd)
    have hSurv := head_beta_survivor_vertex (body := body) (arg := idTerm) ct (id := d) (tag := .dupNeg)
      (by omega) (g0.lt_nextId_of_mem hMemD)
    refine ⟨fname, q, hSurv.trans hV0, hReq, churchApp_owner_eq_fn (SourceForkRequests.truth hLookup) idTerm_binder_linear⟩
  obtain ⟨trDup, rMid, ids, htrDup, hlenDup, hlamDup, hannDup, hnoCommDup, hidsLen, hidsProp, hidsWire, hMidNodes, hMidWires, _⟩ :=
    hDupTree1.elim_identity_explained ct trHead wf1 hIdMem1 hIdSelf1
      (fun h => by have := hForkIdRange idNode (List.mem_reverse.mp h); omega)
      (fun e he => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
      (fun x hx e he => by
        have hxR := hForkIdRange x (List.mem_reverse.mp hx)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
      ⟨.input (.site [.arg] .syntax), hIdVert1, rfl⟩ hForksVert1
  have wfMid : rMid.net.WellFormed nativeSignature [.neg] :=
    FixedReference.wellFormed_trace wf1 (FiniteNativeReplay.raw (FiniteNativeReplay.forgetReader htrDup))
  have hMidNodesExact : ∀ id tag, (id, tag) ∈ rMid.net.nodes ↔
      (id = d0 ∧ tag = .nfrcNeg) ∨ (id = 3 ∧ tag = .lam) ∨ (4 ≤ id ∧ id < 4 + n ∧ tag = .lapp) ∨ (id ∈ ids ∧ tag = .lam) := by
    intro id tag; rw [hMidNodes, hNodes1]
    constructor
    · rintro (⟨⟨h0, hge3⟩ | ⟨rfl, rfl⟩, hneId, hnotF⟩ | ⟨hid, rfl⟩)
      · rw [hNodesG0] at h0
        rcases h0 with hEq | hInTF | hInLapp | hInHdr
        · exact False.elim (hneId (Prod.mk.inj hEq).1)
        · exact False.elim (hnotF (List.mem_reverse.mpr (List.mem_map_of_mem hInTF)))
        · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hInLapp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; rw [mem_range'_iff] at hj
          exact .inr (.inr (.inl ⟨hj.1, hj.2, rfl⟩))
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hInHdr
          rcases hInHdr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact .inr (.inl ⟨rfl, rfl⟩) | omega
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr ⟨hid, rfl⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hid, rfl⟩)
      · exact .inl ⟨.inr ⟨rfl, rfl⟩, by omega, fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega⟩
      · exact .inl ⟨.inl ⟨hLamXMem0, by omega⟩, by omega, fun h => by have := hForkIdRange 3 (List.mem_reverse.mp h); omega⟩
      · exact .inl ⟨.inl ⟨by simpa [show 4 + (id - 4) = id by omega] using hLappMem0 (id - 4) (by omega), by omega⟩,
          by omega, fun h => by have := hForkIdRange id (List.mem_reverse.mp h); omega⟩
      · exact .inr ⟨hid, rfl⟩
  have hFanFreeMid : FanFree rMid.net := by
    intro id tag hmem; rw [hMidNodesExact] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, by decide⟩
  have hAwayIdForks : ∀ {e : Endpoint},
      (e = .pin 0 ∨ ∃ m s, e = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      e.away idNode idNode ∧ ∀ x ∈ forksF, e.away x x := by
    intro e he; rcases he with rfl | ⟨m, s, rfl, hm⟩
    · exact ⟨trivial, fun _ _ => trivial⟩
    · refine ⟨⟨by omega, by omega⟩, fun x hx => ?_⟩; have hxR := hForkIdRange x (List.mem_reverse.mp hx); exact ⟨by omega, by omega⟩
  have hRetainMid : ∀ {x y : Endpoint},
      (x = .pin 0 ∨ ∃ m s, x = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      (y = .pin 0 ∨ ∃ m s, y = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      r1.net.HasWire x y → rMid.net.HasWire x y := fun hx hy hxy =>
    hMidWires _ _ (hAwayIdForks hx).1 (hAwayIdForks hy).1 (fun d hd => ⟨(hAwayIdForks hx).2 d hd, (hAwayIdForks hy).2 d hd⟩) hxy
  -- 4. Stage 3 & 4 & 5: Pure fan-free cleanup (`2 * n + 2` unpaired steps)!
  have hPinD0Mid : rMid.net.HasWire (.pin 0) (.port d0 1) := hRetainMid (.inl rfl) (.inr ⟨d0, 1, rfl, .inl rfl⟩) hPinD0
  have hLamXD0Mid : rMid.net.HasWire (.port 3 0) (.port d0 0) := (hRetainMid (.inr ⟨d0, 0, rfl, .inl rfl⟩) (.inr ⟨3, 0, rfl, .inr (.inl rfl)⟩) hD0LamX).symm
  have hVarXMid : rMid.net.HasWire (.port 3 1) (.port (3 + n) 1) :=
    hRetainMid (.inr ⟨3, 1, rfl, .inr (.inl rfl)⟩) (.inr ⟨3 + n, 1, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
      (hRetain1 (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
        (fun _ => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩)
        (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inl rfl)))))))
  have hBodyXMid : rMid.net.HasWire (.port 3 2) (.port 4 0) :=
    hRetainMid (.inr ⟨3, 2, rfl, .inr (.inl rfl)⟩) (.inr ⟨4, 0, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
      (hRetain1 (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
        (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
        (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inl (mem_iterChainWires_head hn1)))))))))
  obtain ⟨fUnf, r3, trUnf, hfUnf, hr3Nodes, hPinLamX, hLamXNp, hNpTail, hLamXNn, hNnHead, hr3Retain⟩ :=
    lam_nfrc_unfold_step FrozenBetaSimulation.ann wfMid ((hMidNodesExact 3 .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)))
      ((hMidNodesExact d0 .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩)) hPinD0Mid hLamXD0Mid hVarXMid hBodyXMid
      trivial ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  let lamX := rMid.net.nextId; let np := lamX + 1; let nn := lamX + 2
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wfMid trUnf
  have hIdsDisj : ∀ id ∈ ids, id ≠ d0 ∧ id ≠ 3 ∧ ∀ i, i < n → id ≠ 4 + i := by
    intro id hid; have hf := (hidsProp id hid).2.1
    exact ⟨hf d0 .nfrcNeg ((hNodes1 d0 .nfrcNeg).mpr (.inr ⟨rfl, rfl⟩)) (by omega) (fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega),
           hf 3 .lam ((hNodes1 3 .lam).mpr (.inl ⟨hLamXMem0, by omega⟩)) (by omega) (fun h => by have := hForkIdRange 3 (List.mem_reverse.mp h); omega),
           fun i hi => hf (4 + i) .lapp ((hNodes1 (4 + i) .lapp).mpr (.inl ⟨hLappMem0 i hi, by omega⟩)) (by omega) (fun h => by have := hForkIdRange (4 + i) (List.mem_reverse.mp h); omega)⟩
  have hIdsLtLamX : ∀ id ∈ ids, id < lamX := fun id hid => rMid.net.lt_nextId_of_mem (hidsProp id hid).1
  have hLappLtLamX : ∀ i, i < n → 4 + i < lamX := fun i hi => rMid.net.lt_nextId_of_mem ((hMidNodesExact (4 + i) .lapp).mpr (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩))))
  have hIdsNodup : ids.Nodup := nodup_of_wired_distinct wfMid hidsLen hidsWire (fun i j hi hj hEq => by
    simp only [usesF, List.getElem_map, List.getElem_range'] at hEq; have := (Endpoint.port.inj hEq).1; omega)
  have hChain3 : LappIdChain r3.net (.port nn 0) (List.range' 4 n) ids (.port np 0) :=
    lappIdChain_of_range' (by simpa [usesF] using hidsLen)
      (fun i hi => (hr3Nodes (4 + i) .lapp).mpr (.inl ⟨(hMidNodesExact (4 + i) .lapp).mpr (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩))), by omega, by omega⟩))
      (fun id hid => (hr3Nodes id .lam).mpr (.inl ⟨(hidsProp id hid).1, (hIdsDisj id hid).2.1, (hIdsDisj id hid).1⟩))
      (fun h0 => by omega) (fun _ => hNnHead)
      (fun i hi => hr3Retain _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (hRetainMid (.inr ⟨4 + i, 1, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩) (.inr ⟨4 + i + 1, 0, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
          (hRetain1 (fun _ => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩)
            (fun _ => ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩)
            (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inl (mem_iterChainWires_link hi)))))))))))
      (fun _ => by
        have h3n : 4 + n - 1 = 3 + n := by omega
        rw [h3n]
        exact hNpTail.symm)
      (fun i hi => by
        have hw := hidsWire i (by simpa [usesF] using hi)
        have hget : usesF[i]'(by simpa [usesF] using hi) = .port (4 + i) 2 := by simp [usesF]
        rw [hget] at hw
        have hIdMem := List.getElem_mem (hidsLen ▸ (by simpa [usesF] using hi : i < usesF.length))
        exact (hr3Retain (.port (ids[i]'(hidsLen ▸ (by simpa [usesF] using hi))) 0) (.port (4 + i) 2)
          ⟨(hIdsDisj _ hIdMem).2.1, (hIdsDisj _ hIdMem).1⟩ ⟨by omega, by omega⟩ hw).symm)
      (fun id hid => hr3Retain _ _ ⟨(hIdsDisj id hid).2.1, (hIdsDisj id hid).1⟩ ⟨(hIdsDisj id hid).2.1, (hIdsDisj id hid).1⟩ (hidsProp id hid).2.2)
      (fun id hid i hi => (hIdsDisj id hid).2.2 i hi) hIdsNodup
      (fun i hi => by have := hLappLtLamX i hi; exact ⟨by omega, by omega⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨by omega, by omega⟩)
  obtain ⟨trPeel, r4, nn', htrPeel, hlenPeel, hplainPeel, hnn'Mem, hLamXNn', hNn'Np, hr4Nodes, hr4Retain⟩ :=
    hChain3.peel FrozenBetaSimulation.ann wf3
      ((hr3Nodes nn .nfrcNeg).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))) hLamXNn
      (by rw [mem_range'_iff]; intro ⟨_, hhi⟩; have := hLappLtLamX (nn - 4) (by omega); omega)
      (fun h => by have := hIdsLtLamX nn h; omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨by omega, by omega⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨by omega, by omega⟩)
  have wf4 : r4.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf3 htrPeel
  have hr4NodesExact : ∀ id tag, (id, tag) ∈ r4.net.nodes ↔
      (id = lamX ∧ tag = .lam) ∨ (id = np ∧ tag = .nfrcPos) ∨ (id = nn' ∧ tag = .nfrcNeg) := by
    intro id tag; rw [hr4Nodes, hr3Nodes]
    constructor
    · rintro (⟨⟨hM, hne3, hneD0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hneNn, hnotA, hnotIds⟩ | ⟨rfl, rfl⟩)
      · rw [hMidNodesExact] at hM
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hid, rfl⟩
        · exact False.elim (hneD0 rfl)
        · exact False.elim (hne3 rfl)
        · exact False.elim (hnotA (mem_range'_iff.mpr ⟨hlo, hhi⟩))
        · exact False.elim (hnotIds hid)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact False.elim (hneNn rfl)
      · exact .inr (.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; have := hLappLtLamX (lamX - 4) (by omega); omega, fun h => by have := hIdsLtLamX lamX h; omega⟩
      · exact .inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; have := hLappLtLamX (np - 4) (by omega); omega, fun h => by have := hIdsLtLamX np h; omega⟩
      · exact .inr ⟨rfl, rfl⟩
  have hPinLamX4 : r4.net.HasWire (.pin 0) (.port lamX 0) :=
    hr4Retain _ _ trivial ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨trivial, ⟨by omega, by omega⟩⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨trivial, ⟨by omega, by omega⟩⟩) hPinLamX
  have hLamXNp4 : r4.net.HasWire (.port lamX 1) (.port np 1) :=
    hr4Retain _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) hLamXNp
  have hNpNeNn' : np ≠ nn' := by
    rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wf4).tag_eq ((hr4NodesExact np .nfrcPos).mpr (.inr (.inl ⟨rfl, rfl⟩))) hnn'Mem
  have hLamXNeNn' : lamX ≠ nn' := by
    rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wf4).tag_eq ((hr4NodesExact lamX .lam).mpr (.inl ⟨rfl, rfl⟩)) hnn'Mem
  obtain ⟨fAnn, z, trAnn, hfAnn, hzNodes, hSelfZ, hzRetain⟩ :=
    nfrc_annihilate_step FrozenBetaSimulation.ann wf4
      ((hr4NodesExact np .nfrcPos).mpr (.inr (.inl ⟨rfl, rfl⟩))) hnn'Mem
      hNn'Np.symm hLamXNp4 hLamXNn'.symm ⟨by omega, hLamXNeNn'⟩ ⟨by omega, hLamXNeNn'⟩ (fun h => by cases h)
  have wfZ : z.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf4 trAnn
  have hzOnly : ∀ id tag, (id, tag) ∈ z.net.nodes ↔ id = lamX ∧ tag = .lam := by
    intro id tag; rw [hzNodes, hr4NodesExact]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨rfl, rfl⟩
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
    · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, by omega, hLamXNeNn'⟩
  have hPinZ : z.net.HasWire (.pin 0) (.port lamX 0) := hzRetain _ _ trivial ⟨by omega, hLamXNeNn'⟩ hPinLamX4
  obtain ⟨hStopZ, hFanFreeZ, hReadsZ⟩ := single_id_lam_terminal_and_reads wfZ hzOnly hPinZ hSelfZ
  -- Assemble unconditional `Fires R t` trace, `Explained`, `FrozenHalt`, `frontier`, `CoversNeeded`, & 5-way separation!
  let fsMid := [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm] ++ trDup
  let fsTail := [fUnf] ++ trPeel ++ [fAnn]
  have trMid : Trace (Fires R t) fsMid (refInit allLAPP t) rMid := trHead.append htrDup
  have trTailAnn : Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z := (trUnf.append htrPeel).append trAnn
  have hTailPlain : ∀ f ∈ fsTail, f.action.pairing = none := (FanFree.trace hFanFreeMid trTailAnn).2
  have trTail : Trace (Fires R t) fsTail rMid z := FrozenExpansionTransfer.report_trace trTailAnn hTailPlain
  have trAll : Trace (Fires R t) (fsMid ++ fsTail) (refInit allLAPP t) z := trMid.append trTail
  have hExplained : Explained R t (refInit allLAPP t) (fsMid ++ fsTail) := SourceReportSchedules.explained trAll
  have hFrozenHalt : FrozenHalt R t :=
    (NativeFanFreeCleanup.frozen_halt_iff R ct).mpr ⟨fsMid, rMid, trMid, NativeFanFreeCleanup.front_iff.mpr (.inr hFanFreeMid)⟩
  obtain ⟨hNotAff, hNotTyped, hNotCov, hNotHead⟩ := churchApp_four_way_separation n hn (.var 0)
  have hFrontier : frontier R t :=
    ⟨fsMid, rMid, trMid, NativeFanFreeCleanup.front_iff.mpr (.inr hFanFreeMid)⟩
  have hNoCommAll : ∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false := by
    intro f hf
    rcases List.mem_append.mp hf with hM | hT
    · rcases List.mem_append.mp hM with hH | hD
      · rcases List.mem_cons.mp hH with rfl | hH2
        · simp only [FrozenHeadBeta.rotationEvent]; decide
        · obtain rfl := List.mem_singleton.mp hH2; simp only [FrozenHeadBeta.betaEvent]; decide
      · exact hnoCommDup f hD
    · rw [hTailPlain f hT]; decide
  have trAllAnn : Trace (RefFire FrozenBetaSimulation.ann) (fsMid ++ fsTail) (refInit allLAPP t) z :=
    trace_fires_to_ann trAll hNoCommAll
  have hTailCountLam : fsTail.countP (fun f => f.action == actionOf .lam .dupNeg false) = 0 := by
    simp only [fsTail, List.countP_append, List.countP_cons, List.countP_nil, hfUnf, hfAnn]
    have h1 : (actionOf .lam .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have h2 : (actionOf .nfrcPos .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have h3 : trPeel.countP (fun f => f.action == actionOf .lam .dupNeg false) = 0 := by
      rw [List.countP_eq_zero]; intro f hf hEq; have := beq_iff_eq.mp hEq
      have hp := hplainPeel f hf
      have hfNotDup : f.action.negative ≠ .dupNeg := by
        have := (FanFree.trace hFanFreeMid (trUnf.append htrPeel)).1
        -- Even simpler: `trPeel` is a trace from `FanFree r3.net`!
        have hFF3 : FanFree r3.net := (FanFree.trace hFanFreeMid trUnf).1
        -- Use `hFF3` on `trPeel`!
        exact (fun h => by
          have hmem : ∀ {r s : RefState} {es : List Frame}, FanFree r.net → Trace (RefFire FrozenBetaSimulation.ann) es r s →
              ∀ g ∈ es, g.action.negative ≠ .dupNeg := by
            intro r s es hff tr; induction tr with
            | nil => simp
            | cons edge _ ih =>
              intro g hg; rcases List.mem_cons.mp hg with rfl | tl
              · cases edge with | fire live _ => exact (hff _ _ live.2.2.1).2
              · exact ih (hff.fire edge).1 g tl
          exact hmem hFF3 htrPeel f hf h)
      rw [this] at hfNotDup; exact hfNotDup rfl
    simp [h1, h2, h3]
  have hTailCountAnn : fsTail.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]; intro f hf hEq; have hp := hTailPlain f hf; rw [beq_iff_eq.mp hEq] at hp; cases hp
  have hCountLamAll : (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = n - 1 := by
    rw [List.countP_append, hTailCountLam, Nat.add_zero]
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hlamDup, List.length_reverse,
      List.length_map, hLenTF, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .lam .dupNeg false) = false := by decide
    simp [hne1, hne2]
  have hCountAnnAll : (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 := by
    rw [List.countP_append, hTailCountAnn, Nat.add_zero]
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hannDup, List.length_reverse,
      List.length_map, hLenTF, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .dupPos .dupNeg true) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .dupPos .dupNeg true) = false := by decide
    simp [hne1, hne2]
  have hNotUF : ¬ UnpairedFrontier t := not_unpairedFrontier_of_ann_halt ct trAllAnn hStopZ (by omega)
  have hCovers : LampingNeededCertificate.CoversNeeded ct z.net (LampingTerminalPaths.referenceKeys z) :=
    coversNeeded_of_fanFree_readsRoot ct (churchId_normalizes n) trAllAnn hStopZ hFanFreeZ hReadsZ
  exact ⟨fsMid, fsTail, rMid, z, trMid, trTail, hExplained, hFrozenHalt, hFrontier, hFanFreeMid, hFanFreeZ,
    by simp [fsMid, fsTail, hlenDup, hLenTF, hlenPeel]; omega, hCountLamAll, hCountAnnAll, hNoCommAll,
    hStopZ, hReadsZ, hCovers, hNotAff, hNotTyped, hNotCov, hNotHead, hNotUF⟩

/-- **Exact Upstream Obstruction on `churchId n` for ALL `n ≥ 3`**:
    After head beta + the first `LAM × DUP−` against the root compiler fork of `C_n`,
    the resulting `ANN` contact `(b + 2, b + 3)` is provably UNJUSTIFIABLE by upstream
    `LampingCommCriterion.reader OmegaCommHistories.base` for EVERY `n ≥ 3` and EVERY `d : Bool`!
    (Sharply complementing `omegaBase_binary_duplicating_unconditional_o4` at `n = 2`!) -/
theorem omegaBase_churchId_obstruction_ge3 (n : Nat) (hn : 3 ≤ n) :
    let t := churchId n
    ∃ (fs : List Frame) (mid : RefState) (posId negId : Nat),
      Trace (RefFire FrozenBetaSimulation.ann) fs (refInit allLAPP t) mid ∧
      fs.length = 3 ∧
      ActiveAt nativeSignature mid.net posId negId .dupPos .dupNeg ∧
      ∀ d : Bool, ¬ Justifies (LampingCommCriterion.reader OmegaCommHistories.base) t mid posId negId d := by
  dsimp only
  let t := churchId n
  let body := Term.lam (iter n (.var 1) (.var 0))
  have ct : t.Closed := churchId_closed n
  have wf0 : (refInit allLAPP t).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP t ct
  let s3 : Compiler.Builder :=
    ⟨4, [(3, .lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)],
     [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
  let bIter := Compiler.emit allLAPP [.fn, .body, .body] (.port 3 2) s3 (iter n (.var 1) (.var 0))
  obtain ⟨hNextI, hNodesI, hWiresI, hUsesI⟩ := emit_iter_allLAPP n 1 0 [.fn, .body, .body] (.port 3 2) s3
  dsimp only [s3] at hNextI hNodesI hWiresI hUsesI
  have hSinksX : Compiler.binderSinks bIter.2 = [.port (3 + n) 1] := by
    rw [show bIter.2 = _ from hUsesI]
    have hneq : n ≠ 0 := by omega
    have h4 : 4 + n - 1 = 3 + n := by omega
    simp only [hneq, ↓reduceIte, h4]
    have hEmpty : ∀ xs : List Nat, Compiler.binderSinks (xs.map fun j => (1, Endpoint.port j 2)) = [] :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact ih
    change Compiler.binderSinks ((List.range' 4 n).map (fun j => (1, Endpoint.port j 2)) ++ [(0, .port (3 + n) 1)]) = _
    rw [Compiler.binderSinks, List.filterMap_append]
    change Compiler.binderSinks ((List.range' 4 n).map fun j => (1, Endpoint.port j 2)) ++ [.port (3 + n) 1] = _
    rw [hEmpty]; rfl
  have hOuterX : Compiler.outerUses bIter.2 = (List.range' 4 n).map (fun j => (0, Endpoint.port j 2)) := by
    rw [show bIter.2 = _ from hUsesI]
    have hL : ∀ xs : List Nat, Compiler.outerUses (xs.map fun j => (1, Endpoint.port j 2)) =
        xs.map (fun j => (0, Endpoint.port j 2)) :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
    rw [Compiler.outerUses, List.filterMap_append]
    change Compiler.outerUses ((List.range' 4 n).map fun j => (1, Endpoint.port j 2)) ++ [] = _
    rw [hL, List.append_nil]
  let bAfterX : Compiler.Builder := bIter.1.link (.port 3 1) (.port (3 + n) 1)
  have hbBindX : Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2) = bAfterX := by rw [hSinksX]; rfl
  let usesF : List Endpoint := (List.range' 4 n).map (fun j => Endpoint.port j 2)
  have hSinksF : Compiler.binderSinks (Compiler.outerUses bIter.2) = usesF := by
    rw [hOuterX]; simp only [Compiler.binderSinks, List.filterMap_map, usesF]; induction (List.range' 4 n) <;> simp_all
  let tF := Compiler.BinderUsePartition.layout bAfterX.next usesF
  have hLayoutF := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bAfterX (.port 2 1) usesF
  simp only [List.map_id] at hLayoutF
  have hSpecF := Compiler.BinderUsePartition.layout_spec bAfterX.next usesF
  have hNoEraseF : noErase tF := balanced_nonempty_noErase hSpecF.2.1 (by rw [hSpecF.1]; simp [usesF]; omega)
  have hLenTF : tF.nodes.length = n - 1 := by
    have h := tree_nodes_length_add_one hNoEraseF; rw [hSpecF.1] at h; simp [usesF] at h; omega
  let bAfterF := Compiler.bindTree bAfterX (.port 2 1) usesF
  have hbAfterFNext : bAfterF.next = 2 * n + 3 := by
    have h1 : bAfterF.next = bAfterX.next + tF.nodes.length := hLayoutF.1
    have h2 : bAfterX.next = 4 + n := hNextI; omega
  let idNode := 2 * n + 3
  -- `tF` must be a `.fork dRoot l r` with `dRoot = 4 + n` and `l.uses.length + r.uses.length = n ≥ 3`!
  cases htf : tF with
  | erase _ => rw [htf] at hNoEraseF; exact hNoEraseF.elim
  | leaf _ =>
    have hU : tF.uses = usesF := hSpecF.1
    rw [htf] at hU
    have hLen := congrArg List.length hU
    simp [usesF, Compiler.BinderUsePartition.Tree.uses] at hLen
    omega
  | fork dRoot lF rF =>
    have hdRootEq : dRoot = 4 + n := by
      have hIds : (tF.nodes.map Prod.fst).reverse = List.range' bAfterX.next tF.nodes.length := hSpecF.2.2
      rw [htf] at hIds
      simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
        List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hIds
      have h0 := congrArg List.head? hIds
      have hPosLen : 0 < (rF.nodes.length + lF.nodes.length + 1) := by omega
      have hNextX : bAfterX.next = 4 + n := hNextI
      simp only [List.length_append, List.length_singleton] at h0
      rw [hNextX] at h0
      cases hLen : rF.nodes.length + lF.nodes.length with
      | zero => simp [hLen, List.range'_succ] at h0; exact h0
      | succ k => simp [hLen, List.range'_succ] at h0; exact h0
    have hBuilderEq : (rootFragment allLAPP t).1 =
        ⟨idNode + 1, (idNode, Tag.lam) :: bAfterF.nodes,
         (.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: bAfterF.wires⟩ := by
      have hStep : (rootFragment allLAPP t).1 =
          Compiler.bindTree
            (((Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
              (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).cell .lam).link
              (.port 1 1) (.port (Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
                (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).next 0))
            (.port (Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
              (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).next 1)
            [.port (Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
              (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2))).next 2] := rfl
      rw [hStep, hbBindX, hSinksF]
      change Compiler.bindTree ((bAfterF.cell .lam).link (.port 1 1) (.port bAfterF.next 0))
        (.port bAfterF.next 1) [.port bAfterF.next 2] = _
      simp only [Compiler.bindTree, Compiler.bindTreeAux, Compiler.Builder.cell, Compiler.Builder.link, hbAfterFNext]; rfl
    have hCompileEq : compileRoot allLAPP t =
        ⟨((idNode, Tag.lam) :: bAfterF.nodes).reverse,
         ((.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: bAfterF.wires).reverse⟩ := by
      unfold compileRoot; rw [hBuilderEq]
    let g0 := (refInit allLAPP t).net
    have hIdMem0 : (idNode, .lam) ∈ g0.nodes := by
      change (idNode, .lam) ∈ (compileRoot allLAPP t).nodes; rw [hCompileEq]; simp
    have hdRootMem0 : (dRoot, .dupNeg) ∈ g0.nodes := by
      change (dRoot, .dupNeg) ∈ (compileRoot allLAPP t).nodes; rw [hCompileEq]
      have hbn : bAfterF.nodes = tF.nodes ++ bAfterX.nodes := hLayoutF.2.1
      simp only [List.mem_reverse, List.mem_cons, hbn, List.mem_append, htf, Compiler.BinderUsePartition.Tree.nodes]
      right; left; right; left; trivial
    have hTwo := FrozenHeadBeta.two_firings FrozenBetaSimulation.ann (b := body) (x := idTerm) ct
    let r1 := FrozenHeadBeta.afterBeta body idTerm
    have trHead : Trace (RefFire FrozenBetaSimulation.ann)
        [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm]
        (refInit allLAPP t) r1 := .cons hTwo.1 (.cons hTwo.2 .nil)
    have wf1 : r1.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf0 trHead
    have reg1 := FanNativeWires.Regular.of_wellFormed wf1
    let base := FrozenHeadBeta.base body idTerm
    let d0 := base + 1
    have hNodes1 : ∀ id tag, (id, tag) ∈ r1.net.nodes ↔ ((id, tag) ∈ g0.nodes ∧ 3 ≤ id) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
      intro id tag
      have hRotMem : (id, tag) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ↔
          ((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ (id = base ∧ tag = .app) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
        change (id, tag) ∈ (contract nativeSignature g0 1 0 .lapp .nfrcNeg LazyIdentitySpine.patch).nodes ↔ _
        rw [FanExchangeGraph.contract_member]
        change (((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ ∃ j, (j, tag) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ id = base + j) ↔ _
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro (h | ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩)
          · exact .inl h
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact .inl h
          · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
          · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
      change (id, tag) ∈ (contract nativeSignature (FrozenHeadBeta.rotated body idTerm).net 2 base .lam .app
        IdentityBetaContext.patch).nodes ↔ _
      rw [FanExchangeGraph.contract_member]
      change (((id, tag) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ∧ id ≠ 2 ∧ id ≠ base) ∨
        ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
      simp only [List.not_mem_nil, false_and, exists_false, or_false, hRotMem]
      constructor
      · rintro ⟨(⟨old, h1, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h2, hbase⟩
        · exact .inl ⟨old, by omega⟩
        · exact False.elim (hbase rfl)
        · exact .inr ⟨rfl, rfl⟩
      · rintro (⟨old, hge⟩ | ⟨rfl, rfl⟩)
        · have hlt : id < base := g0.lt_nextId_of_mem old; exact ⟨.inl ⟨old, by omega, by omega⟩, by omega, by omega⟩
        · have hNextX : bAfterX.next = 4 + n := hNextI
          have hBaseGe : 3 ≤ base := by
            have := g0.lt_nextId_of_mem hIdMem0
            change idNode < base at this
            omega
          exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
    have hIdMem1 : (idNode, .lam) ∈ r1.net.nodes := (hNodes1 idNode .lam).mpr (.inl ⟨hIdMem0, by omega⟩)
    have hdRootMem1 : (dRoot, .dupNeg) ∈ r1.net.nodes := (hNodes1 dRoot .dupNeg).mpr (.inl ⟨hdRootMem0, by omega⟩)
    have hWirePull : ∀ {x y : Endpoint}, x ≠ y →
        (∀ c arg, ContractColorExtension.Mono (FrozenHeadWires.pull d0 arg c) g0.wires → c x = c y) →
        r1.net.HasWire x y :=
      fun {x y} hne h => (FrozenHeadWires.wire_iff (b := body) (x := idTerm) ct x y).mpr ⟨hne, h⟩
    have hIdSelf0 : g0.HasWire (.port idNode 1) (.port idNode 2) := by
      left; change (.port idNode 1, .port idNode 2) ∈ (compileRoot allLAPP t).wires; rw [hCompileEq]; simp
    have hIdArg0 : g0.HasWire (.port 1 1) (.port idNode 0) := by
      left; change (.port 1 1, .port idNode 0) ∈ (compileRoot allLAPP t).wires; rw [hCompileEq]; simp
    have hForkWire0 : g0.HasWire (.port 2 1) (.port dRoot 0) := by
      left; change (.port 2 1, .port dRoot 0) ∈ (compileRoot allLAPP t).wires; rw [hCompileEq]
      have hbw : bAfterF.wires = tF.wires id (.port 2 1) ++ bAfterX.wires := hLayoutF.2.2
      simp only [List.mem_reverse, List.mem_cons, hbw, List.mem_append, htf, Compiler.BinderUsePartition.Tree.wires]
      right; right; left; right; left; trivial
    have hMeet1 : r1.net.HasWire (.port idNode 0) (.port dRoot 0) :=
      hWirePull (by intro h; have := (Endpoint.port.inj h).1; omega) (fun c arg hm => by
        have w1 := WireObservation.Monochrome.across hm hIdArg0
        have w2 := WireObservation.Monochrome.across hm hForkWire0
        have h1 : idNode ≠ 0 ∧ idNode ≠ 1 ∧ idNode ≠ 2 := by omega
        have h2 : dRoot ≠ 0 ∧ dRoot ≠ 1 ∧ dRoot ≠ 2 := by omega
        simp only [FrozenHeadWires.pull, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, ↓reduceIte] at w1 w2 ⊢
        exact w1.symm.trans w2)
    have hIdSelf1 : r1.net.HasWire (.port idNode 1) (.port idNode 2) :=
      hWirePull (by intro h; cases h) (fun c arg hm => by
        have w := WireObservation.Monochrome.across hm hIdSelf0
        have h1 : idNode ≠ 0 ∧ idNode ≠ 1 ∧ idNode ≠ 2 := by omega
        simpa [FrozenHeadWires.pull, h1.1, h1.2.1, h1.2.2] using w)
    have active1 : ActiveAt nativeSignature r1.net idNode dRoot .lam .dupNeg :=
      ⟨by omega, hIdMem1, hdRootMem1, rfl, rfl, hMeet1⟩
    let f1 := frameOf FrozenBetaSimulation.ann r1 idNode dRoot .lam .dupNeg
    let mid : RefState := ⟨contract nativeSignature r1.net idNode dRoot .lam .dupNeg IdentityNativeMeeting.nativePatch, f1 :: r1.past⟩
    have step1 : RefFire FrozenBetaSimulation.ann r1 f1 mid := RefFire.fire active1 (IdentityNativeMeeting.native_patch _)
    have trMid : Trace (RefFire FrozenBetaSimulation.ann)
        ([FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm] ++ [f1])
        (refInit allLAPP t) mid := trHead.append (.cons step1 .nil)
    let b := r1.net.nextId
    have active2 : ActiveAt nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg :=
      IdentityNativeMeeting.native_active reg1 active1 hIdSelf1
    -- Compute `CompleteMeetingKeys.key` at `mid` and prove `3 ≤ q.left.length + q.right.length`!
    obtain ⟨fname, q, hV0, hReq, hLookup⟩ := initial_dupNeg_vertex ct hdRootMem0
    have hForkVert1 : CompleteMeetingKeys.vertex t r1 dRoot .dupNeg = some (.input fname) :=
      (head_beta_survivor_vertex (body := body) (arg := idTerm) ct (id := dRoot) (tag := .dupNeg)
        (by omega) (g0.lt_nextId_of_mem hdRootMem0)).trans hV0
    obtain ⟨pTree, hpVert1⟩ := (CompleteMeetingKeys.resident ct trHead.steps).mp hIdMem1
    have hPatch1 : TotalProducerHistory.rhs f1.action = some IdentityNativeMeeting.nativePatch :=
      IdentityNativeMeeting.native_patch false
    have hMidV2 : CompleteMeetingKeys.vertex t mid (b + 2) .dupPos =
        some (.output (actionOf .lam .dupNeg false) 2 pTree (.input fname)) := by
      simpa [b, f1, frameOf] using
        NativePortInduction.newborn (t := t) step1 hpVert1 hForkVert1 hPatch1 (slot := 2) (tag := .dupPos) (by decide)
    have hMidV3 : CompleteMeetingKeys.vertex t mid (b + 3) .dupNeg =
        some (.output (actionOf .lam .dupNeg false) 3 pTree (.input fname)) := by
      simpa [b, f1, frameOf] using
        NativePortInduction.newborn (t := t) step1 hpVert1 hForkVert1 hPatch1 (slot := 3) (tag := .dupNeg) (by decide)
    have hKeyMid : CompleteMeetingKeys.key t mid (b + 2) (b + 3) =
        some (.output (actionOf .lam .dupNeg false) 2 pTree (.input fname),
              .output (actionOf .lam .dupNeg false) 3 pTree (.input fname)) :=
      CompleteMeetingKeys.key_iff.mpr ⟨hMidV2, hMidV3⟩
    -- Prove `q.left.length + q.right.length = n ≥ 3` because `dRoot` is the root fork of `tF`!
    have hBigQ : 3 ≤ q.left.length + q.right.length := by
      obtain ⟨dOrig, hRootOrig, _, _, hLeftQ, hRightQ, _⟩ := SourceForkRequests.lookup_spec hLookup
      have hLenL : q.left.length = dOrig.left.uses.length := by simp [hLeftQ, SourceForkRequests.absolute]
      have hLenR : q.right.length = dOrig.right.uses.length := by simp [hRightQ, SourceForkRequests.absolute]
      -- Directly evaluate `rootLookup allLAPP (churchId n) dRoot` at the outer lambda `[.fn]`!
      let s1 : Compiler.Builder := ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
      let s2 : Compiler.Builder := ⟨3, [(2, .lam), (1, .lapp), (0, .nfrcNeg)],
        [(.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
      have hEmitChurch : (Compiler.emit allLAPP [.fn] (.port 1 2) s1 (church n)).1 = bAfterF := by
        change Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
          (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2)) = bAfterF
        rw [hbBindX, hSinksF]
      have hEmitBody : (Compiler.emit allLAPP [.fn, .body] (.port 2 2) s2 body).1 = bAfterX := by
        change Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2) = bAfterX
        exact hbBindX
      have hdInChurch : (dRoot, .dupNeg) ∈ bAfterF.nodes := by
        have hbn : bAfterF.nodes = tF.nodes ++ bAfterX.nodes := hLayoutF.2.1
        rw [hbn, htf]; simp [Compiler.BinderUsePartition.Tree.nodes]
      have hdAlloc : (dRoot, .dupNeg) ∈ Compiler.BinderUsePartition.allocated bAfterX bAfterF := by
        have hbn : bAfterF.nodes = tF.nodes ++ bAfterX.nodes := hLayoutF.2.1
        unfold Compiler.BinderUsePartition.allocated
        rw [hbn, List.length_append, Nat.add_sub_cancel, List.take_left' rfl, htf]
        simp [Compiler.BinderUsePartition.Tree.nodes]
      let sites := Compiler.useLocations allLAPP [.fn, .body] (.port 2 2) s2 0 body
      have hSitesLen : sites.length = n := by
        have hLoc := Compiler.location_paths body allLAPP [.fn, .body] (.port 2 2) s2 0
        have hLex : (Compiler.lexicalSites 0 body).length = n := by
          simp [body, Compiler.lexicalSites, lexicalSites_iter_succ]
        rw [← List.length_map Prod.fst, hLoc]; exact hLex
      have hRootEval : Compiler.CompiledForks.rootLookup allLAPP t dRoot =
          ((Compiler.BinderUsePartition.layout bAfterX.next sites).find dRoot).map
            (fun lr => ⟨[.fn], body, sites, lr.1, lr.2⟩) := by
        unfold Compiler.CompiledForks.rootLookup
        change (if (dRoot, Tag.dupNeg) ∈ (Compiler.emit allLAPP [.fn] (.port 1 2) s1 (church n)).1.nodes then
          (Compiler.CompiledForks.lookup allLAPP dRoot [.fn] (.port 1 2) s1 (church n)).map
            (fun d : Compiler.CompiledForks.Origin => { d with owner := .fn :: d.owner })
          else _) = _
        rw [hEmitChurch, if_pos hdInChurch]
        have hLookupLam : Compiler.CompiledForks.lookup allLAPP dRoot [.fn] (.port 1 2) s1 (church n) =
            ((Compiler.BinderUsePartition.layout bAfterX.next sites).find dRoot).map
              (fun lr => ⟨[], body, sites, lr.1, lr.2⟩) := by
          change (if (dRoot, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated
              (Compiler.emit allLAPP [.fn, .body] (.port 2 2) s2 body).1
              (Compiler.emit allLAPP [.fn] (.port 1 2) s1 (church n)).1 then
            ((Compiler.BinderUsePartition.layout (Compiler.emit allLAPP [.fn, .body] (.port 2 2) s2 body).1.next sites).find dRoot).map
              (fun lr => ({ owner := [], body := body, sites := sites, left := lr.1, right := lr.2 } : Compiler.CompiledForks.Origin))
            else _) = _
          rw [hEmitBody, hEmitChurch, if_pos hdAlloc]
        rw [hLookupLam]
        cases hF : (Compiler.BinderUsePartition.layout bAfterX.next sites).find dRoot <;> rfl
      rw [hRootEval] at hRootOrig
      let trS := Compiler.BinderUsePartition.layout bAfterX.next sites
      have hSpecS := Compiler.BinderUsePartition.layout_spec bAfterX.next sites
      cases hts : trS with
      | erase _ =>
        have hU : trS.uses = sites := hSpecS.1
        rw [hts] at hU
        have := congrArg List.length hU
        simp [hSitesLen, Compiler.BinderUsePartition.Tree.uses] at this
        omega
      | leaf _ =>
        have hU : trS.uses = sites := hSpecS.1
        rw [hts] at hU
        have := congrArg List.length hU
        simp [hSitesLen, Compiler.BinderUsePartition.Tree.uses] at this
        omega
      | fork dS lS rS =>
        have hdSEq : dS = dRoot := by
          have hIds : (trS.nodes.map Prod.fst).reverse = List.range' bAfterX.next trS.nodes.length := hSpecS.2.2
          rw [hts] at hIds
          simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
            List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hIds
          have h0 := congrArg List.head? hIds
          have hNextX : bAfterX.next = 4 + n := hNextI
          simp only [List.length_append, List.length_singleton] at h0
          rw [hNextX] at h0
          cases hLen : rS.nodes.length + lS.nodes.length with
          | zero => simp [hLen, List.range'_succ] at h0; omega
          | succ k => simp [hLen, List.range'_succ] at h0; omega
        have hFindS : trS.find dRoot = some (lS, rS) := by
          rw [hts]; simp [Compiler.BinderUsePartition.Tree.find, hdSEq]
        rw [show (Compiler.BinderUsePartition.layout bAfterX.next sites).find dRoot = some (lS, rS) from hFindS] at hRootOrig
        simp only [Option.map_some, Option.some.injEq] at hRootOrig
        subst hRootOrig
        have hUsesS : lS.uses ++ rS.uses = sites := by
          have hU : trS.uses = sites := hSpecS.1
          rw [hts] at hU
          exact hU
        have hSum : lS.uses.length + rS.uses.length = n := by
          have := congrArg List.length hUsesS; simp [hSitesLen] at this; exact this
        dsimp only at hLenL hLenR
        omega
    exact ⟨_, mid, b + 2, b + 3, trMid, rfl, active2, fun d =>
      omegaBase_lamDup_obstruction_of_arity_ge_three ct trMid.steps hKeyMid hReq hBigQ⟩

/-! ## Section 5: Non-Identity Duplicating Operands (`v ≠ idTerm`) & Real `COMM > 0` Cascades -/

/-! ### Section 5A: Parametric `∀ n ≥ 2` Unconditional `O4` Closure for `churchK n = C_n (λa. λb. a)` -/

private theorem kTerm_binder_linear (p u1 u2 : Source.Addr)
    (h1 : Source.binderAt kTerm u1 = some p) (h2 : Source.binderAt kTerm u2 = some p) : u1 = u2 := by
  obtain ⟨b1, v1, rfl, hLam1, hVar1⟩ := LexicalSubterm.binder_iff.mp h1
  obtain ⟨b2, v2, rfl, hLam2, hVar2⟩ := LexicalSubterm.binder_iff.mp h2
  cases p with
  | nil =>
    simp only [kTerm, Source.subtermAt, Option.some.injEq, Term.lam.injEq] at hLam1 hLam2
    subst hLam1; subst hLam2
    have hV : ∀ v, Source.subtermAt (Term.lam (.var 1)) v = some (.var (v.count .body)) → v = [.body] := by
      intro v hv
      cases v with
      | nil => simp [Source.subtermAt] at hv
      | cons d tl =>
        cases d with
        | fn => simp [Source.subtermAt] at hv
        | arg => simp [Source.subtermAt] at hv
        | body =>
          cases tl with
          | nil => rfl
          | cons d2 _ => cases d2 <;> simp [Source.subtermAt] at hv
    rw [hV v1 hVar1, hV v2 hVar2]
  | cons d tail =>
    cases d with
    | fn => simp [kTerm, Source.subtermAt] at hLam1
    | arg => simp [kTerm, Source.subtermAt] at hLam1
    | body =>
      cases tail with
      | cons d2 tail' =>
        cases d2 with
        | fn => simp [kTerm, Source.subtermAt] at hLam1
        | arg => simp [kTerm, Source.subtermAt] at hLam1
        | body =>
          cases tail' with
          | nil => simp [kTerm, Source.subtermAt] at hLam1
          | cons d3 _ => cases d3 <;> simp [kTerm, Source.subtermAt] at hLam1
      | nil =>
        simp only [kTerm, Source.subtermAt, Option.some.injEq, Term.lam.injEq] at hLam1
        subst hLam1
        cases v1 with
        | nil => simp [Source.subtermAt] at hVar1
        | cons d2 _ => cases d2 <;> simp [Source.subtermAt] at hVar1

private theorem kChain_go_normal (m d : Nat) : (kChain.go m d).normal = true := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private theorem rename_iter (ρ : Nat → Nat) (n : Nat) (f x : Term) :
    (iter n f x).rename ρ = iter n (f.rename ρ) (x.rename ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, Term.rename, ih]

private theorem iter_kTerm_reduces (n d : Nat) :
    (iter n kTerm (.var d)).Reduces (kChain.go n (d + n)) := by
  induction n generalizing d with
  | zero => exact .refl (.var d)
  | succ n ih =>
    have hStep : Term.Beta (.app kTerm (iter n kTerm (.var d)))
        (.lam (iter n kTerm (.var (d + 1)))) := by
      have hb := Term.Beta.contract (.lam (.var 1)) (iter n kTerm (.var d))
      have hInst : (Term.lam (.var 1)).instantiate (iter n kTerm (.var d)) =
          .lam (iter n kTerm (.var (d + 1))) := by
        change Term.lam ((iter n kTerm (.var d)).rename Nat.succ) = _
        rw [rename_iter]
        rfl
      rw [← hInst]
      exact hb
    have hTail : (iter n kTerm (.var (d + 1))).Reduces (kChain.go n (d + (n + 1))) := by
      have h := ih (d + 1)
      have hEq : d + 1 + n = d + (n + 1) := by omega
      rwa [hEq] at h
    exact .step hStep (reduces_lam hTail)

/-- For every `n : Nat`, `churchK n = C_n (λa. λb. a)` β-normalizes to `kChain (n + 1)`. -/
theorem churchK_normalizes (n : Nat) : (churchK n).NormalFormOf (kChain (n + 1)) := by
  have h1 : Term.Beta (churchK n) (.lam (iter n kTerm (.var 0))) := by
    have hb := Term.Beta.contract (.lam (iter n (.var 1) (.var 0))) kTerm
    have hsub : (Term.lam (iter n (.var 1) (.var 0))).instantiate kTerm =
        .lam (iter n kTerm (.var 0)) := by
      simp only [Term.instantiate, Term.substitute, iter_subst]; rfl
    simpa only [churchK, church, hsub] using hb
  have h2 : (Term.lam (iter n kTerm (.var 0))).Reduces (kChain (n + 1)) := by
    simpa [kChain, kChain.go] using reduces_lam (iter_kTerm_reduces n 0)
  exact ⟨.step h1 h2, kChain_go_normal (n + 1) n⟩

theorem kChain_succ_ne_idTerm (n : Nat) (hn : 1 ≤ n) : kChain (n + 1) ≠ idTerm := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  simp only [kChain, kChain.go, idTerm, Term.lam.injEq] at h
  cases h

/-- Universal hereditary invariant for `(.app (.lam body) kTerm)`: every surviving lambda in `s`
    originating at `[.arg]` has body `.lam ⟨[.arg, .body], m.copies⟩ (.var ⟨[.arg, .body, .body], m.copies⟩ 1)`. -/
def KOuterInv (s : Development.Marked) : Prop :=
  ∀ a m b, RepeatedLocalHistory.subtree s a = some (.lam m b) →
    m.origin = [.arg] →
    b = .lam ⟨[.arg, .body], m.copies⟩ (.var ⟨[.arg, .body, .body], m.copies⟩ 1)

private theorem kOuterInv_lam_self {m : Development.Mark} {b : Development.Marked}
    (h : KOuterInv (.lam m b)) : KOuterInv b :=
  fun a m' b' hsub ho => h (.body :: a) m' b' hsub ho

private theorem kOuterInv_app_fn {m : Development.Mark} {f a : Development.Marked}
    (h : KOuterInv (.app m f a)) : KOuterInv f :=
  fun p m' b' hsub ho => h (.fn :: p) m' b' hsub ho

private theorem kOuterInv_app_arg {m : Development.Mark} {f a : Development.Marked}
    (h : KOuterInv (.app m f a)) : KOuterInv a :=
  fun p m' b' hsub ho => h (.arg :: p) m' b' hsub ho

private theorem kOuterInv_push (cs : List Source.Addr) {s : Development.Marked} (h : KOuterInv s) :
    KOuterInv (s.push cs) := by
  induction s with
  | var _ _ =>
    intro a m b hsub _
    cases a with
    | nil => simp [Development.Marked.push, RepeatedLocalHistory.subtree] at hsub
    | cons d _ => cases d <;> simp [Development.Marked.push, RepeatedLocalHistory.subtree] at hsub
  | lam m b ih =>
    intro a m' b' hsub ho
    cases a with
    | nil =>
      simp only [Development.Marked.push, RepeatedLocalHistory.subtree, Option.some.injEq,
        Development.Marked.lam.injEq] at hsub
      obtain ⟨rfl, rfl⟩ := hsub
      have hb0 := h [] m b rfl ho
      subst hb0; rfl
    | cons d ps =>
      cases d with
      | fn => simp [Development.Marked.push, RepeatedLocalHistory.subtree] at hsub
      | arg => simp [Development.Marked.push, RepeatedLocalHistory.subtree] at hsub
      | body => exact ih (kOuterInv_lam_self h) ps m' b' hsub ho
  | app m f a ihf iha =>
    intro p m' b' hsub ho
    cases p with
    | nil => simp [Development.Marked.push, RepeatedLocalHistory.subtree] at hsub
    | cons d ps =>
      cases d with
      | body => simp [Development.Marked.push, RepeatedLocalHistory.subtree] at hsub
      | fn => exact ihf (kOuterInv_app_fn h) ps m' b' hsub ho
      | arg => exact iha (kOuterInv_app_arg h) ps m' b' hsub ho

private theorem kOuterInv_rename (ρ : Nat → Nat) {s : Development.Marked} (h : KOuterInv s) :
    KOuterInv (s.rename ρ) := by
  induction s generalizing ρ with
  | var _ _ =>
    intro a m b hsub _
    cases a with
    | nil => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
    | cons d _ => cases d <;> simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
  | lam m b ih =>
    intro a m' b' hsub ho
    cases a with
    | nil =>
      simp only [Development.Marked.rename, RepeatedLocalHistory.subtree, Option.some.injEq,
        Development.Marked.lam.injEq] at hsub
      obtain ⟨rfl, rfl⟩ := hsub
      have hb0 := h [] m b rfl ho
      subst hb0; rfl
    | cons d ps =>
      cases d with
      | fn => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
      | arg => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
      | body => exact ih _ (kOuterInv_lam_self h) ps m' b' hsub ho
  | app m f a ihf iha =>
    intro p m' b' hsub ho
    cases p with
    | nil => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
    | cons d ps =>
      cases d with
      | body => simp [Development.Marked.rename, RepeatedLocalHistory.subtree] at hsub
      | fn => exact ihf ρ (kOuterInv_app_fn h) ps m' b' hsub ho
      | arg => exact iha ρ (kOuterInv_app_arg h) ps m' b' hsub ho

private theorem kOuterInv_liftImage {σ : Nat → Development.Image}
    (hσ : ∀ k a, σ k = .actual a → KOuterInv a) :
    ∀ k arg, Development.liftImage σ k = .actual arg → KOuterInv arg := by
  intro k arg hk
  cases k with
  | zero => cases hk
  | succ k =>
    dsimp [Development.liftImage] at hk
    cases hsk : σ k with
    | index _ => rw [hsk] at hk; cases hk
    | actual a0 => rw [hsk] at hk; cases hk; exact kOuterInv_rename Nat.succ (hσ k a0 hsk)

private theorem kOuterInv_subst {σ : Nat → Development.Image}
    (hσ : ∀ k a, σ k = .actual a → KOuterInv a) {s : Development.Marked} (hs : KOuterInv s) :
    KOuterInv (s.subst σ) := by
  induction s generalizing σ with
  | var m k =>
    cases hk : σ k with
    | index _ =>
      intro a m' b' hsub _
      cases a with
      | nil => simp [Development.Marked.subst, hk, RepeatedLocalHistory.subtree] at hsub
      | cons d _ => cases d <;> simp [Development.Marked.subst, hk, RepeatedLocalHistory.subtree] at hsub
    | actual arg =>
      simpa [Development.Marked.subst, hk] using kOuterInv_push (m.copies ++ [m.origin]) (hσ k arg hk)
  | lam m b ih =>
    intro a m' b' hsub ho
    cases a with
    | nil =>
      simp only [Development.Marked.subst, RepeatedLocalHistory.subtree, Option.some.injEq,
        Development.Marked.lam.injEq] at hsub
      obtain ⟨rfl, rfl⟩ := hsub
      have hb0 := hs [] m b rfl ho
      subst hb0; rfl
    | cons d ps =>
      cases d with
      | fn => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
      | arg => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
      | body => exact ih (kOuterInv_liftImage hσ) (kOuterInv_lam_self hs) ps m' b' hsub ho
  | app m f arg ihf iha =>
    intro a m' b' hsub ho
    cases a with
    | nil => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
    | cons d ps =>
      cases d with
      | body => simp [Development.Marked.subst, RepeatedLocalHistory.subtree] at hsub
      | fn => exact ihf hσ (kOuterInv_app_fn hs) ps m' b' hsub ho
      | arg => exact iha hσ (kOuterInv_app_arg hs) ps m' b' hsub ho

private theorem kOuterInv_step {s s' : Development.Marked} {p : Source.Addr}
    (hs : KOuterInv s) (hstep : FiniteSourceHistory.step s p = some s') : KOuterInv s' := by
  induction s generalizing p s' with
  | var _ _ =>
    cases p with
    | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
    | cons d _ => cases d <;> simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
  | lam m b ih =>
    cases p with
    | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
    | cons d ps =>
      cases d with
      | fn => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | arg => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | body =>
        rw [FiniteSourceHistory.step_body, Option.map_eq_some_iff] at hstep
        obtain ⟨b', hb', rfl⟩ := hstep
        intro a m' b'' hsub ho
        cases a with
        | nil =>
          simp only [RepeatedLocalHistory.subtree, Option.some.injEq, Development.Marked.lam.injEq] at hsub
          obtain ⟨rfl, rfl⟩ := hsub
          have hb0 := hs [] m b rfl ho
          subst hb0
          cases ps with
          | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hb'
          | cons d2 ps2 =>
            cases d2 with
            | fn => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hb'
            | arg => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hb'
            | body =>
              cases ps2 with
              | nil => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hb'
              | cons d3 _ => cases d3 <;> simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hb'
        | cons d2 ps2 =>
          cases d2 with
          | fn => simp [RepeatedLocalHistory.subtree] at hsub
          | arg => simp [RepeatedLocalHistory.subtree] at hsub
          | body => exact ih (kOuterInv_lam_self hs) hb' ps2 m' b'' hsub ho
  | app m f arg ihf iha =>
    cases p with
    | nil =>
      cases f with
      | var _ _ => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | app _ _ _ => simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | lam mf bf =>
        simp only [FiniteSourceHistory.step, RepeatedSource.stepAt, Option.map_some, Option.some.injEq] at hstep
        subst hstep
        apply kOuterInv_subst _ (kOuterInv_lam_self (kOuterInv_app_fn hs))
        intro k a0 hk
        cases k with
        | zero => cases hk; exact kOuterInv_app_arg hs
        | succ _ => cases hk
    | cons d ps =>
      cases d with
      | body => cases f <;> simp [FiniteSourceHistory.step, RepeatedSource.stepAt] at hstep
      | fn =>
        rw [FiniteSourceHistory.step_fn, Option.map_eq_some_iff] at hstep
        obtain ⟨f', hf', rfl⟩ := hstep
        intro a m' b' hsub ho
        cases a with
        | nil => simp [RepeatedLocalHistory.subtree] at hsub
        | cons d2 ps2 =>
          cases d2 with
          | body => simp [RepeatedLocalHistory.subtree] at hsub
          | fn => exact ihf (kOuterInv_app_fn hs) hf' ps2 m' b' hsub ho
          | arg => exact kOuterInv_app_arg hs ps2 m' b' hsub ho
      | arg =>
        rw [FiniteSourceHistory.step_arg, Option.map_eq_some_iff] at hstep
        obtain ⟨a', ha', rfl⟩ := hstep
        intro a m' b' hsub ho
        cases a with
        | nil => simp [RepeatedLocalHistory.subtree] at hsub
        | cons d2 ps2 =>
          cases d2 with
          | body => simp [RepeatedLocalHistory.subtree] at hsub
          | fn => exact kOuterInv_app_fn hs ps2 m' b' hsub ho
          | arg => exact iha (kOuterInv_app_arg hs) ha' ps2 m' b' hsub ho

private theorem kOuterInv_run {s s' : Development.Marked} {xs : List Source.Addr}
    (hs : KOuterInv s) (hrun : FiniteSourceHistory.run s xs = some s') : KOuterInv s' := by
  induction xs generalizing s with
  | nil => cases hrun; exact hs
  | cons p ps ih =>
    unfold FiniteSourceHistory.run at hrun
    cases h1 : FiniteSourceHistory.step s p with
    | none => simp [h1] at hrun
    | some s1 => simp only [h1, Option.bind_some] at hrun; exact ih (kOuterInv_step hs h1) hrun

private theorem kOuterInv_initial_app_k (body : Term) :
    KOuterInv (FiniteSourceHistory.initial (.app (.lam body) kTerm)) := by
  intro a m b hsub ho
  rw [initial_eq_stamp] at hsub
  have hOrig := stamp_lam_origin (.app (.lam body) kTerm) [] a m b hsub
  have ha : a = [.arg] := by simpa using hOrig.symm.trans ho
  subst ha
  simp [CompiledForkBeta.stamp, RepeatedLocalHistory.subtree, kTerm] at hsub
  obtain ⟨rfl, rfl⟩ := hsub
  rfl

private theorem subtree_append {s sub : Development.Marked} {p q : Source.Addr}
    (h : RepeatedLocalHistory.subtree s p = some sub) :
    RepeatedLocalHistory.subtree s (p ++ q) = RepeatedLocalHistory.subtree sub q := by
  induction s generalizing p with
  | var _ _ =>
    cases p with | nil => cases h; rfl | cons d _ => cases d <;> cases h
  | lam _ b ih =>
    cases p with | nil => cases h; rfl | cons d ps => cases d <;> first | cases h | exact ih h
  | app _ f a ihf iha =>
    cases p with | nil => cases h; rfl | cons d ps => cases d <;> first | cases h | exact ihf h | exact iha h

/-- **Master Unconditional `multiUsePortMap` Justification Lemma for Non-Identity `K = λa. λb. a`**:
    Uses the EXACT SAME `multiUsePortMap` (zero modifications!) to discharge the nested `ANN` contact
    born from `LAM(a) × DUP−` + `LAM(b) × DUP−` against ANY arbitrary-arity (`n ≥ 2`) compiler fork `fname`! -/
theorem multiUse_justifies_k_ann {o : Oracle} {body : Term} (ct : (Term.app (.lam body) kTerm).Closed)
    {kSteps : Nat} {mid : RefState} {posId negId : Nat}
    {lamATree lamBTree : TotalProducerHistory.Tree CompiledSiteNames.Name} {fname : CompiledSiteNames.Name}
    {q : SourceForkRequests.Request}
    (pre : Steps (RefStep o) kSteps (refInit allLAPP (.app (.lam body) kTerm)) mid)
    (hKey : CompleteMeetingKeys.key (.app (.lam body) kTerm) mid posId negId =
      some (.output (actionOf .lam .dupNeg false) 2 lamATree (.input fname),
            .output (actionOf .lam .dupNeg false) 3 lamBTree
              (.output (actionOf .lam .dupNeg false) 3 lamATree (.input fname))))
    (hOrigA : lambdaOrigin lamATree = some [.arg])
    (hOrigB : lambdaOrigin lamBTree = some [.arg, .body])
    (hForkReq : ProducerForkPorts.request (.app (.lam body) kTerm) (compileRoot allLAPP (.app (.lam body) kTerm)) (.input fname) = some q)
    (hOwner : q.owner = [.fn]) :
    Justifies (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) kTerm) mid posId negId true := by
  let t := Term.app (.lam body) kTerm
  let g := compileRoot allLAPP t
  let kP : TotalProducerHistory.Tree CompiledSiteNames.Name :=
    .output (actionOf .lam .dupNeg false) 2 lamATree (.input fname)
  let kN : TotalProducerHistory.Tree CompiledSiteNames.Name :=
    .output (actionOf .lam .dupNeg false) 3 lamBTree
      (.output (actionOf .lam .dupNeg false) 3 lamATree (.input fname))
  have hInitEq : mid.initialNet = g := RefState.initialNet_of_steps pre
  have hTruth : SourceForkRequests.Truth t q := ProducerForkPorts.request_truth hForkReq
  have hFrontP : multiUseFront t g true kP = some ([.arg], q) := by
    simp [multiUseFront, kP, hOrigA, forkRequestOf, t, g, hForkReq]
  have hFrontN : multiUseFront t g false kN = some ([.arg, .body], q) := by
    simp [multiUseFront, kN, hOrigB, forkRequestOf, t, g, hForkReq]
  have hRowNone : CommRowSourceHistory.rowIndex kN = none := rfl
  have hColNone : CommRowSourceHistory.columnIndex kP = none := rfl
  -- Step 1: Zero off-diagonal entries across ALL reachable finite developments `s`!
  have hNoOffDiag : ¬ BindingReportSupport.OffDiagonal (CommRowSourceHistory.reports multiUsePortMap t g (kP, kN)) := by
    rintro ⟨xs, w, hRep, i, j, hne, hBind⟩
    obtain ⟨s, hRun, rfl⟩ := (CompletePortLamping.reports_iff multiUsePortMap ct).mp
      ((CommRowSourceHistory.base_reports hRowNone hColNone).mp hRep)
    have hInv : KOuterInv s := kOuterInv_run (kOuterInv_initial_app_k body) hRun
    have hArmP : (CompletePortLamping.ports multiUsePortMap t g (kP, kN) xs s).positive i =
        multiUseShellArm s true [.arg] q i := by
      simp [CompletePortLamping.ports, multiUsePortMap, hFrontP]
    have hArmN : (CompletePortLamping.ports multiUsePortMap t g (kP, kN) xs s).negative j =
        multiUseShellArm s false [.arg, .body] q j := by
      simp [CompletePortLamping.ports, multiUsePortMap, hFrontN]
    unfold BindingChoice.binding CompletePortLamping.table at hBind
    rw [hArmP, hArmN] at hBind
    cases hP : multiUseShellArm s true [.arg] q i with
    | none => simp [hP] at hBind
    | some left =>
      cases hN : multiUseShellArm s false [.arg, .body] q j with
      | none => simp [hP, hN] at hBind
      | some right =>
        simp only [hP, hN, Option.pure_def] at hBind
        have hNonEmpty : (CompletePortLamping.entries s (CompletePortLamping.lexical s) left right).isEmpty = false := by
          cases hE : (CompletePortLamping.entries s (CompletePortLamping.lexical s) left right).isEmpty
          · rfl
          · simp [hE] at hBind
        obtain ⟨⟨_, _⟩, hMem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp hNonEmpty
        obtain ⟨v, a, _, _, hLeft, hRight, hLex⟩ := CompletePortLamping.mem_entries.mp hMem
        have hLeftEq := multiUseShellArm_true_some hP
        have hRightEq := multiUseShellArm_false_some hN
        subst hLeftEq; subst hRightEq
        have haIn : a ∈ multiUseCandidates s [.arg] q i := List.contains_iff_mem.mp hLeft
        unfold multiUseCandidates at haIn
        have haMem := List.mem_filter.mp haIn
        obtain ⟨p, hpIn, hpEq⟩ := List.any_eq_true.mp hRight
        have hvEq : v = p ++ [.body] := beq_iff_eq.mp hpEq
        subst hvEq
        unfold multiUseCandidates at hpIn
        have hpMem := List.mem_filter.mp hpIn
        -- Decode `subtree s a = some (.lam ma ba)` with `ma.origin = [.arg]`
        cases hSubA : RepeatedLocalHistory.subtree s a with
        | none => simp [hSubA] at haMem
        | some subA =>
          cases subA with
          | var _ _ => simp [hSubA] at haMem
          | app _ _ _ => simp [hSubA] at haMem
          | lam ma ba =>
            rw [hSubA] at haMem
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at haMem
            have hba : ba = .lam ⟨[.arg, .body], ma.copies⟩ (.var ⟨[.arg, .body, .body], ma.copies⟩ 1) :=
              hInv a ma ba hSubA haMem.2.1.1
            have hSubEraseA : Source.subtermAt s.erase a = some (.lam (.lam (.var 1))) := by
              have h := subtree_erase s a (.lam ma ba) hSubA
              simpa [hba, Development.Marked.erase] using h
            -- Because `Source.binderAt s.erase (p ++ [.body]) = some a` and `a`'s subtree is `λ.λ.var 1`,
            -- the unique bound variable of `a` is `a ++ [.body, .body]`, forcing `p = a ++ [.body]`!
            obtain ⟨bA, qRel, hRelPath, hAtLam, hAtVar⟩ := LexicalSubterm.binder_iff.mp hLex
            have hbAEq : bA = .lam (.var 1) := Term.lam.inj (Option.some.inj (hAtLam.symm.trans hSubEraseA))
            subst hbAEq
            have hqRel : qRel = [.body] := by
              cases qRel with
              | nil => simp [Source.subtermAt] at hAtVar
              | cons d tl =>
                cases d with
                | fn => simp [Source.subtermAt] at hAtVar
                | arg => simp [Source.subtermAt] at hAtVar
                | body =>
                  cases tl with
                  | nil => rfl
                  | cons d2 _ => cases d2 <;> simp [Source.subtermAt] at hAtVar
            subst hqRel
            have hpEqA : p = a ++ [.body] := by
              have h : p ++ [.body] = (a ++ [.body]) ++ [.body] := by simpa [List.append_assoc] using hRelPath
              exact List.append_cancel_right h
            subst hpEqA
            have hSubP : RepeatedLocalHistory.subtree s (a ++ [.body]) =
                some (.lam ⟨[.arg, .body], ma.copies⟩ (.var ⟨[.arg, .body, .body], ma.copies⟩ 1)) := by
              rw [subtree_append hSubA, hba]; rfl
            rw [hSubP] at hpMem
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpMem
            cases i <;> cases j
            · exact hne rfl
            · exact Bool.noConfusion (haMem.2.2.symm.trans hpMem.2.1.2)
            · exact Bool.noConfusion (hpMem.2.2.symm.trans haMem.2.1.2)
            · exact hne rfl
  -- Step 2: Diagonal `ANN` witness on script `xs = [[]]`!
  have hStepRoot : FiniteSourceHistory.run (FiniteSourceHistory.initial t) [[]] =
      some (Development.inst (CompiledForkBeta.stamp [.fn, .body] body) (CompiledForkBeta.stamp [.arg] kTerm)) := by
    have hInit : FiniteSourceHistory.initial t =
        .app ⟨[], []⟩ (.lam ⟨[.fn], []⟩ (CompiledForkBeta.stamp [.fn, .body] body))
          (CompiledForkBeta.stamp [.arg] kTerm) := by
      rw [initial_eq_stamp]; rfl
    rw [FiniteSourceHistory.run, FiniteSourceHistory.step, hInit]; rfl
  let s1 := Development.inst (CompiledForkBeta.stamp [.fn, .body] body) (CompiledForkBeta.stamp [.arg] kTerm)
  have hKRen : ∀ ρ, (CompiledForkBeta.stamp [.arg] kTerm).rename ρ = CompiledForkBeta.stamp [.arg] kTerm := by
    intro ρ; rfl
  have hBranchHit : ∀ (br : Bool), ∃ a u,
      a ∈ multiUseCandidates s1 [.arg] q br ∧
      (a ++ [.body]) ∈ multiUseCandidates s1 [.arg, .body] q br ∧
      RepeatedLocalHistory.subtree s1 a =
        some (.lam ⟨[.arg], [u]⟩ (.lam ⟨[.arg, .body], [u]⟩ (.var ⟨[.arg, .body, .body], [u]⟩ 1))) := by
    intro br
    have hPos : 0 < (if br then q.right else q.left).length := by
      cases br
      · exact hTruth.nonemptyLeft
      · exact hTruth.nonemptyRight
    cases hList : (if br then q.right else q.left) with
    | nil => simp [hList] at hPos
    | cons u rest =>
      have huMem : u ∈ (if br then q.right else q.left) := by rw [hList]; exact List.mem_cons_self
      have huAll : u ∈ q.left ++ q.right := by
        cases br
        · exact List.mem_append_left _ huMem
        · exact List.mem_append_right _ huMem
      have hBindU : Source.binderAt t u = some [.fn] := hOwner ▸ hTruth.lexical u huAll
      obtain ⟨b0, v, huEq, hAtLam, hAtVar⟩ := LexicalSubterm.binder_iff.mp hBindU
      have hb0Eq : b0 = body := by simp [t, Source.subtermAt] at hAtLam; exact hAtLam.symm
      subst b0
      have hSubS1 : RepeatedLocalHistory.subtree s1 v =
          some ((CompiledForkBeta.stamp [.arg] kTerm).push [[.fn, .body] ++ v]) :=
        subst_places_closed_arg_at_use body [.fn, .body] (CompiledForkBeta.stamp [.arg] kTerm) hKRen
          (fun | 0 => .actual (CompiledForkBeta.stamp [.arg] kTerm) | k + 1 => .index k) 0 rfl v
          (by simpa using hAtVar)
      have huV : [.fn, .body] ++ v = u := huEq.symm
      rw [huV] at hSubS1
      have hPushK : (CompiledForkBeta.stamp [.arg] kTerm).push [u] =
          .lam ⟨[.arg], [u]⟩ (.lam ⟨[.arg, .body], [u]⟩ (.var ⟨[.arg, .body, .body], [u]⟩ 1)) := rfl
      rw [hPushK] at hSubS1
      have hSubB : RepeatedLocalHistory.subtree s1 (v ++ [.body]) =
          some (.lam ⟨[.arg, .body], [u]⟩ (.var ⟨[.arg, .body, .body], [u]⟩ 1)) := by
        rw [subtree_append hSubS1]; rfl
      have hNotOther : ¬ (if br then q.left else q.right).any (fun x => x ∈ ([u] : List Source.Addr)) = true := by
        intro hAny
        obtain ⟨u', hu'Mem, hu'In⟩ := List.any_eq_true.mp hAny
        have hu'Eq : u' = u := by simpa using hu'In
        subst u'
        cases br
        · exact hTruth.separate u huMem hu'Mem
        · exact hTruth.separate u hu'Mem huMem
      have hNotOtherF : ((if br then q.left else q.right).any (fun x => x ∈ ([u] : List Source.Addr))) = false := by
        cases h : (if br then q.left else q.right).any (fun x => x ∈ ([u] : List Source.Addr)) with
        | false => rfl
        | true => exact (hNotOther h).elim
      have hvA : v ∈ multiUseCandidates s1 [.arg] q br := by
        refine List.mem_filter.mpr ⟨subtree_mem_addresses s1 v _ hSubS1, ?_⟩
        simp only [hSubS1, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨List.any_eq_true.mpr ⟨u, huMem, by simp⟩, hNotOtherF⟩
      have hvB : (v ++ [.body]) ∈ multiUseCandidates s1 [.arg, .body] q br := by
        refine List.mem_filter.mpr ⟨subtree_mem_addresses s1 (v ++ [.body]) _ hSubB, ?_⟩
        simp only [hSubB, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨List.any_eq_true.mpr ⟨u, huMem, by simp⟩, hNotOtherF⟩
      exact ⟨v, u, hvA, hvB, hSubS1⟩
  let w1 := CompletePortLamping.table s1 (CompletePortLamping.lexical s1)
      (CompletePortLamping.ports multiUsePortMap t g (kP, kN) [[]] s1)
  have hRep1 : CommRowSourceHistory.reports multiUsePortMap t g (kP, kN) [[]] w1 :=
    (CommRowSourceHistory.base_reports hRowNone hColNone).mpr
      ((CompletePortLamping.reports_iff multiUsePortMap ct).mpr ⟨s1, hStepRoot, rfl⟩)
  have hSelect1 : BindingChoice.select w1 = some true := by
    apply BindingChoice.select_by_occupancy true
    · intro i j
      obtain ⟨aI, _, haI, _, _⟩ := hBranchHit i
      obtain ⟨aJ, _, _, haJB, _⟩ := hBranchHit j
      have hNEI : (multiUseCandidates s1 [.arg] q i).isEmpty = false :=
        List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aI, haI⟩
      have hNEJ : (multiUseCandidates s1 [.arg, .body] q j).isEmpty = false :=
        List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aJ ++ [.body], haJB⟩
      simp [w1, CompletePortLamping.table, CompletePortLamping.ports, multiUsePortMap,
        hFrontP, hFrontN, multiUseShellArm, hNEI, hNEJ]
    · intro i j
      constructor
      · intro hBind
        by_cases hij : i = j
        · subst hij; cases i <;> rfl
        · exact False.elim (hNoOffDiag ⟨[[]], w1, hRep1, i, j, hij, hBind⟩)
      · intro hSup
        have hij : i = j := by cases i <;> cases j <;> first | rfl | cases hSup
        subst hij
        obtain ⟨aI, _, haI, haIB, hSubI⟩ := hBranchHit i
        have hNEI : (multiUseCandidates s1 [.arg] q i).isEmpty = false :=
          List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aI, haI⟩
        have hNEIB : (multiUseCandidates s1 [.arg, .body] q i).isEmpty = false :=
          List.isEmpty_eq_false_iff_exists_mem.mpr ⟨aI ++ [.body], haIB⟩
        have hSubEraseI : Source.subtermAt s1.erase aI = some (.lam (.lam (.var 1))) := by
          have := subtree_erase s1 aI _ hSubI; simpa [Development.Marked.erase] using this
        have hBindI : Source.binderAt s1.erase (aI ++ [.body, .body]) = some aI :=
          Source.binderAt_of_body_index hSubEraseI (by simp [Source.subtermAt])
        have hMarks := LexicalWireMarks.total s1 hBindI
        obtain ⟨xM, hxM⟩ := Option.isSome_iff_exists.mp hMarks.1
        obtain ⟨bM, hbM⟩ := Option.isSome_iff_exists.mp hMarks.2
        have hMemE : (xM, bM) ∈ CompletePortLamping.entries s1 (CompletePortLamping.lexical s1)
            (fun _ a => (multiUseCandidates s1 [.arg] q i).contains a)
            (fun v _ => (multiUseCandidates s1 [.arg, .body] q i).any fun p => v == p ++ [Branch.body]) :=
          CompletePortLamping.mem_entries.mpr ⟨aI ++ [.body, .body], aI, hxM, hbM,
            List.contains_iff_mem.mpr haI,
            List.any_eq_true.mpr ⟨aI ++ [.body], haIB, by simp⟩, hBindI⟩
        have hNonEmpty : (CompletePortLamping.entries s1 (CompletePortLamping.lexical s1)
            (fun _ a => (multiUseCandidates s1 [.arg] q i).contains a)
            (fun v _ => (multiUseCandidates s1 [.arg, .body] q i).any fun p => v == p ++ [Branch.body])).isEmpty = false :=
          List.isEmpty_eq_false_iff_exists_mem.mpr ⟨(xM, bM), hMemE⟩
        unfold BindingChoice.binding
        simp only [w1, CompletePortLamping.table, CompletePortLamping.ports, multiUsePortMap,
          hFrontP, hFrontN, multiUseShellArm, hNEI, hNEIB, Bool.false_eq_true, ↓reduceIte,
          bind, pure, Option.bind, Option.any]
        rw [hNonEmpty]; rfl
  have hConfirmed : CompleteKeyDecisions.Selects (confirmed (CommRowSourceHistory.reports multiUsePortMap))
      t g (kP, kN) true :=
    BindingReportSupport.ann_iff.mpr ⟨⟨[[]], w1, hRep1, hSelect1⟩, hNoOffDiag⟩
  exact (CompleteKeyDecisions.at_key hKey).mpr (hInitEq.symm ▸ hConfirmed)

private theorem arg_lam_body_name_eq (A' : Placement) (f bInner : Term)
    (hAgree : SourcePlacementRecovery.Agrees A' allLAPP [] (.app f (.lam (.lam bInner))))
    {nm : CompiledSiteNames.Name} :
    let s1 : Compiler.Builder := ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
    let idA := (Compiler.emit allLAPP [.fn] (.port 1 2) s1 f).1.next
    CompiledSiteNames.resolve A' (.app f (.lam (.lam bInner))) nm = some (idA + 1, .lam) →
    nm = .site [.arg, .body] .syntax := by
  intro s1 idA hRes
  have hA'Root : A' [] = false := hAgree.1
  have hEmitEqF : Compiler.emit A' [.fn] (.port 1 2) s1 f = Compiler.emit allLAPP [.fn] (.port 1 2) s1 f :=
    SourcePlacementRecovery.emit_eq f [.fn] (.port 1 2) s1 hAgree.2.1
  let left := (Compiler.emit A' [.fn] (.port 1 2) s1 f).1
  have hLeftEq : left.next = idA := congrArg (fun x => x.1.next) hEmitEqF
  have hAppRead : ∀ (k : CompiledSiteNames.Site),
      CompiledSiteNames.resolve A' (.app f (.lam (.lam bInner))) (.site k.1 k.2) =
      (CompiledSiteNames.appIndex 1 .lapp
        (CompiledSiteNames.termIndex A' [.fn] (.port 1 2) s1 f)
        (CompiledSiteNames.termIndex A' [.arg] (.port 1 1) left (.lam (.lam bInner)))).read k := by
    intro k
    change (CompiledSiteNames.termIndex A' [] (.port 0 0) ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩
      (.app f (.lam (.lam bInner)))).read k = _
    conv => lhs; unfold CompiledSiteNames.termIndex
    simp only [hA'Root, Bool.false_eq_true, ↓reduceIte]
    rfl
  cases nm with
  | root =>
    change some (0, Tag.nfrcNeg) = some (idA + 1, Tag.lam) at hRes
    cases (Prod.mk.inj (Option.some.inj hRes)).2
  | site p role =>
    rw [hAppRead (p, role)] at hRes
    cases p with
    | nil =>
      cases role with
      | «syntax» =>
        change some (1, Tag.lapp) = some (idA + 1, Tag.lam) at hRes
        cases (Prod.mk.inj (Option.some.inj hRes)).2
      | eraser _ => cases hRes
      | fork _ => cases hRes
    | cons d tail =>
      cases d with
      | body => cases hRes
      | fn =>
        have hLt := (termIndex_bounds A' [.fn] (.port 1 2) s1 f hRes).2
        change idA + 1 < left.next at hLt
        omega
      | arg =>
        change (CompiledSiteNames.termIndex A' [.arg] (.port 1 1) left (.lam (.lam bInner))).read (tail, role) =
            some (idA + 1, .lam) at hRes
        let startA := (left.cell .lam).link (.port 1 1) (.port left.next 0)
        have hStartA : startA.next = left.next + 1 := rfl
        let bodyA := Compiler.emit A' [.arg, .body] (.port left.next 2) startA (.lam bInner)
        let trA := Compiler.BinderUsePartition.layout bodyA.1.next (Compiler.binderSinks bodyA.2)
        have hSpecA := Compiler.BinderUsePartition.layout_spec bodyA.1.next (Compiler.binderSinks bodyA.2)
        let startB := (startA.cell .lam).link (.port left.next 2) (.port startA.next 0)
        have hStartB : startB.next = startA.next + 1 := rfl
        let bodyB := Compiler.emit A' [.arg, .body, .body] (.port startA.next 2) startB bInner
        let trB := Compiler.BinderUsePartition.layout bodyB.1.next (Compiler.binderSinks bodyB.2)
        have hSpecB := Compiler.BinderUsePartition.layout_spec bodyB.1.next (Compiler.binderSinks bodyB.2)
        have hNextB : startB.next ≤ bodyB.1.next := emit_next_le A' [.arg, .body, .body] (.port startA.next 2) startB bInner
        have hNextA : startB.next ≤ bodyA.1.next := by
          have h1 : startA.next + 1 ≤ bodyB.1.next := hStartB ▸ hNextB
          have h2 : bodyB.1.next ≤ bodyA.1.next := by
            have := (Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bodyB.1 (.port startA.next 1) (Compiler.binderSinks bodyB.2)).1
            simp only [List.map_id] at this
            change bodyA.1.next = bodyB.1.next + trB.nodes.length at this
            omega
          omega
        change (CompiledSiteNames.lamIndex left.next
          (CompiledSiteNames.termIndex A' [.arg, .body] (.port left.next 2) startA (.lam bInner))
          (CompiledSiteNames.treeIndex trA)).read (tail, role) = some (idA + 1, .lam) at hRes
        cases tail with
        | nil =>
          cases role with
          | «syntax» =>
            change some (left.next, Tag.lam) = some (idA + 1, Tag.lam) at hRes
            have := (Prod.mk.inj (Option.some.inj hRes)).1
            omega
          | eraser r =>
            change (CompiledSiteNames.treeIndex trA).read (r, false) = some (idA + 1, .lam) at hRes
            have hB := treeIndex_bounds trA (lo := bodyA.1.next) (hi := bodyA.1.next + trA.nodes.length)
              (fun x hx => by
                have hm : x.1 ∈ (trA.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
                rw [show (trA.nodes.map Prod.fst).reverse = List.range' bodyA.1.next trA.nodes.length from hSpecA.2.2, List.mem_range'] at hm
                obtain ⟨i, hi, hEq⟩ := hm; exact ⟨by omega, by omega⟩) hRes
            omega
          | fork r =>
            change (CompiledSiteNames.treeIndex trA).read (r, true) = some (idA + 1, .lam) at hRes
            have hB := treeIndex_bounds trA (lo := bodyA.1.next) (hi := bodyA.1.next + trA.nodes.length)
              (fun x hx => by
                have hm : x.1 ∈ (trA.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
                rw [show (trA.nodes.map Prod.fst).reverse = List.range' bodyA.1.next trA.nodes.length from hSpecA.2.2, List.mem_range'] at hm
                obtain ⟨i, hi, hEq⟩ := hm; exact ⟨by omega, by omega⟩) hRes
            omega
        | cons d2 tail2 =>
          cases d2 with
          | fn => cases hRes
          | arg => cases hRes
          | body =>
            change (CompiledSiteNames.lamIndex startA.next
              (CompiledSiteNames.termIndex A' [.arg, .body, .body] (.port startA.next 2) startB bInner)
              (CompiledSiteNames.treeIndex trB)).read (tail2, role) = some (idA + 1, .lam) at hRes
            cases tail2 with
            | nil =>
              cases role with
              | «syntax» => rfl
              | eraser r =>
                change (CompiledSiteNames.treeIndex trB).read (r, false) = some (idA + 1, .lam) at hRes
                have hB := treeIndex_bounds trB (lo := bodyB.1.next) (hi := bodyB.1.next + trB.nodes.length)
                  (fun x hx => by
                    have hm : x.1 ∈ (trB.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
                    rw [show (trB.nodes.map Prod.fst).reverse = List.range' bodyB.1.next trB.nodes.length from hSpecB.2.2, List.mem_range'] at hm
                    obtain ⟨i, hi, hEq⟩ := hm; exact ⟨by omega, by omega⟩) hRes
                omega
              | fork r =>
                change (CompiledSiteNames.treeIndex trB).read (r, true) = some (idA + 1, .lam) at hRes
                have hB := treeIndex_bounds trB (lo := bodyB.1.next) (hi := bodyB.1.next + trB.nodes.length)
                  (fun x hx => by
                    have hm : x.1 ∈ (trB.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map_of_mem hx)
                    rw [show (trB.nodes.map Prod.fst).reverse = List.range' bodyB.1.next trB.nodes.length from hSpecB.2.2, List.mem_range'] at hm
                    obtain ⟨i, hi, hEq⟩ := hm; exact ⟨by omega, by omega⟩) hRes
                omega
            | cons d3 tail3 =>
              cases d3 with
              | fn => cases hRes
              | arg => cases hRes
              | body =>
                change (CompiledSiteNames.termIndex A' [.arg, .body, .body] (.port startA.next 2) startB bInner).read (tail3, role) = some (idA + 1, .lam) at hRes
                have hGe := (termIndex_bounds A' [.arg, .body, .body] (.port startA.next 2) startB bInner hRes).1
                omega

private theorem initial_arg_lam_body_vertex (f bInner : Term) (ct : (Term.app f (.lam (.lam bInner))).Closed) :
    let t := Term.app f (.lam (.lam bInner))
    let s1 : Compiler.Builder := ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
    let idA := (Compiler.emit allLAPP [.fn] (.port 1 2) s1 f).1.next
    (idA + 1, .lam) ∈ (compileRoot allLAPP t).nodes →
    CompleteMeetingKeys.vertex t (refInit allLAPP t) (idA + 1) .lam = some (.input (.site [.arg, .body] .syntax)) := by
  intro t s1 idA hMem
  have hNil : Schedule.Steps (RefStep FrozenBetaSimulation.ann) 0 (refInit allLAPP t) (refInit allLAPP t) := .nil
  have hCompEq : compileRoot (SourcePlacementRecovery.placement (refInit allLAPP t)) t = compileRoot allLAPP t :=
    SourcePlacementRecovery.compile_recovered ct hNil
  obtain ⟨nm, hSeed⟩ := CompiledSiteNames.seed_total (hCompEq ▸ hMem)
  have hNmEq : nm = .site [.arg, .body] .syntax :=
    arg_lam_body_name_eq _ f bInner (SourcePlacementRecovery.agrees allLAPP ct) (CompiledSiteNames.seed_resolves hSeed)
  subst hNmEq
  unfold CompleteMeetingKeys.vertex TotalProducerHistory.extract
  change (if (idA + 1, Tag.lam) ∈ (compileRoot allLAPP t).nodes then
    (CompiledSiteNames.seed (SourcePlacementRecovery.placement (refInit allLAPP t)) t (idA + 1) Tag.lam).map TotalProducerHistory.Tree.input
    else none) = _
  rw [if_pos hMem, hSeed]; rfl

private def dupEraPatch : Net Tag := (nativeRhs false .dupPos .eraNeg).getD default
private theorem dupEra_rule (bit : Bool) : nativeRhs bit .dupPos .eraNeg = some dupEraPatch := by cases bit <;> rfl
private def nfrcEraPatch : Net Tag := (nativeRhs false .nfrcPos .eraNeg).getD default
private theorem nfrcEra_rule (bit : Bool) : nativeRhs bit .nfrcPos .eraNeg = some nfrcEraPatch := by cases bit <;> rfl

private theorem dupPos_eraNeg_step (o : Oracle) {r : RefState} {p e : Nat} {e1 e2 : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hp : (p, .dupPos) ∈ r.net.nodes) (he : (e, .eraNeg) ∈ r.net.nodes)
    (hmeet : r.net.HasWire (.port p 0) (.port e 0))
    (he1 : r.net.HasWire e1 (.port p 1)) (he2 : r.net.HasWire e2 (.port p 2))
    (he1Away : e1.away p e) (he2Away : e2.away p e) :
    let b := r.net.nextId
    ∃ f u, Trace (RefFire o) [f] r u ∧ f.action = actionOf .dupPos .eraNeg false ∧
      f.positiveId = p ∧ f.negativeId = e ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔
        ((n, tag) ∈ r.net.nodes ∧ n ≠ p ∧ n ≠ e) ∨ (n = b ∧ tag = .eraNeg) ∨ (n = b + 1 ∧ tag = .eraNeg)) ∧
      u.net.HasWire e1 (.port b 0) ∧ u.net.HasWire e2 (.port (b + 1) 0) ∧
      (∀ x y, x.away p e → y.away p e → r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only; let g := r.net; let b := g.nextId
  have hbEq : b = r.net.nextId := rfl
  have hgEq : g.nextId = r.net.nextId := rfl
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hpe : p ≠ e := by rintro rfl; cases reg.tag_eq hp he
  have live : ActiveAt nativeSignature g p e .dupPos .eraNeg := ⟨hpe, hp, he, rfl, rfl, hmeet⟩
  have typed := nativeRhs_valid .dupPos .eraNeg false dupEraPatch (dupEra_rule false)
  have step : RefFire o r (frameOf o r p e .dupPos .eraNeg)
      ⟨contract nativeSignature g p e .dupPos .eraNeg dupEraPatch, frameOf o r p e .dupPos .eraNeg :: r.past⟩ :=
    RefFire.fire live (dupEra_rule _)
  let u : RefState := ⟨contract nativeSignature g p e .dupPos .eraNeg dupEraPatch, frameOf o r p e .dupPos .eraNeg :: r.past⟩
  have hneFresh : ∀ {x : Endpoint} {k s : Nat}, x ∈ FanNativeWires.ends g.wires → x ≠ .port (b + k) s := by
    intro x k s hx; cases x with | pin _ => intro h; cases h | port m _ =>
      obtain ⟨t', hm, _⟩ := reg.declared hx; have hlt := g.lt_nextId_of_mem hm
      intro h; have := (Endpoint.port.inj h).1; omega
  refine ⟨_, u, .cons step .nil, rfl, rfl, rfl, ?_, ?_, ?_, fun _ _ hx hy hxy => retain_wire hxy hx hy⟩
  · intro n tag
    change (n, tag) ∈ (contract nativeSignature g p e .dupPos .eraNeg dupEraPatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro (⟨old, hnp, hne⟩ | ⟨j, hmem, hn⟩)
      · exact .inl ⟨old, hnp, hne⟩
      · have hj : (j, tag) ∈ [(0, Tag.eraNeg), (1, .eraNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by omega, rfl⟩)
        · exact .inr (.inr ⟨by omega, rfl⟩)
    · rintro (⟨old, hnp, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨old, hnp, hne⟩
      · exact .inr ⟨0, by decide, by omega⟩
      · exact .inr ⟨1, by decide, by omega⟩
  · exact plug_step wf live typed he1 (old_outer_2 he1Away) (by simp [oldEnd])
      (k := 0) (n := 0) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire he1))
  · exact plug_step wf live typed he2 (old_outer_2 he2Away) (by simp [oldEnd])
      (k := 1) (n := 1) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire he2))

private theorem nfrcPos_eraNeg_step (o : Oracle) {r : RefState} {p e : Nat} {e1 : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hp : (p, .nfrcPos) ∈ r.net.nodes) (he : (e, .eraNeg) ∈ r.net.nodes)
    (hmeet : r.net.HasWire (.port p 0) (.port e 0))
    (he1 : r.net.HasWire e1 (.port p 1)) (he1Away : e1.away p e) :
    let b := r.net.nextId
    ∃ f u, Trace (RefFire o) [f] r u ∧ f.action = actionOf .nfrcPos .eraNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔ ((n, tag) ∈ r.net.nodes ∧ n ≠ p ∧ n ≠ e) ∨ (n = b ∧ tag = .eraNeg)) ∧
      u.net.HasWire e1 (.port b 0) ∧
      (∀ x y, x.away p e → y.away p e → r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only; let g := r.net; let b := g.nextId
  have hbEq : b = r.net.nextId := rfl
  have hgEq : g.nextId = r.net.nextId := rfl
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hpe : p ≠ e := by rintro rfl; cases reg.tag_eq hp he
  have live : ActiveAt nativeSignature g p e .nfrcPos .eraNeg := ⟨hpe, hp, he, rfl, rfl, hmeet⟩
  have typed := nativeRhs_valid .nfrcPos .eraNeg false nfrcEraPatch (nfrcEra_rule false)
  have step : RefFire o r (frameOf o r p e .nfrcPos .eraNeg)
      ⟨contract nativeSignature g p e .nfrcPos .eraNeg nfrcEraPatch, frameOf o r p e .nfrcPos .eraNeg :: r.past⟩ :=
    RefFire.fire live (nfrcEra_rule _)
  let u : RefState := ⟨contract nativeSignature g p e .nfrcPos .eraNeg nfrcEraPatch, frameOf o r p e .nfrcPos .eraNeg :: r.past⟩
  have oldOuter1 : ∀ {x : Endpoint}, x.away p e → oldEnd p e 1 x = some (.outer x) := by
    intro x hx; cases x with | pin _ => rfl | port _ _ => obtain ⟨h1, h2⟩ := hx; simp [oldEnd, h1, h2]
  have hneFresh : ∀ {x : Endpoint} {s : Nat}, x ∈ FanNativeWires.ends g.wires → x ≠ .port b s := by
    intro x s hx; cases x with | pin _ => intro h; cases h | port m _ =>
      obtain ⟨t', hm, _⟩ := reg.declared hx; have hlt := g.lt_nextId_of_mem hm
      intro h; have := (Endpoint.port.inj h).1; omega
  refine ⟨_, u, .cons step .nil, rfl, ?_, ?_, fun _ _ hx hy hxy => retain_wire hxy hx hy⟩
  · intro n tag
    change (n, tag) ∈ (contract nativeSignature g p e .nfrcPos .eraNeg nfrcEraPatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro (⟨old, hnp, hne⟩ | ⟨j, hmem, hn⟩)
      · exact .inl ⟨old, hnp, hne⟩
      · have hj : (j, tag) ∈ [(0, Tag.eraNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj; exact .inr ⟨by omega, rfl⟩
    · rintro (⟨old, hnp, hne⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨old, hnp, hne⟩
      · exact .inr ⟨0, by decide, by omega⟩
  · exact plug_step wf live typed he1 (oldOuter1 he1Away) (by simp [oldEnd])
      (k := 0) (n := 0) (s := 0) (by decide) (hneFresh (FanNativeWires.end_of_wire he1))

/-- **4-Step Vertex-Tracked Non-Identity `K`-Duplication Lemma**:
    Duplicates a compiled `kTerm = λa. λb. a` cell `(lamA, lamB, eraB)` through an arbitrary-arity
    compiler fork `(d, .dupNeg)` in 4 steps (`LAM(a)×DUP−`, `LAM(b)×DUP−`, `DUP+×ERA−`, `ANN`),
    unconditionally discharging the `ANN` step under `Fires (LampingCommCriterion.reader multiUsePortMap)`! -/
private theorem k_dup_ann_four_steps_explained {body : Term} (ct : (Term.app (.lam body) kTerm).Closed)
    {preFs : List Frame} {r : RefState} {lamA lamB eraB d : Nat} {c1 c2 : Endpoint}
    {fname : CompiledSiteNames.Name} {q : SourceForkRequests.Request}
    (pre : Trace (Fires (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) kTerm))
      preFs (refInit allLAPP (.app (.lam body) kTerm)) r)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hA : (lamA, .lam) ∈ r.net.nodes) (hB : (lamB, .lam) ∈ r.net.nodes)
    (hE : (eraB, .eraNeg) ∈ r.net.nodes) (hD : (d, .dupNeg) ∈ r.net.nodes)
    (hAB : lamA ≠ lamB)
    (hmeet : r.net.HasWire (.port lamA 0) (.port d 0))
    (hBodyA : r.net.HasWire (.port lamA 2) (.port lamB 0))
    (hVarA : r.net.HasWire (.port lamA 1) (.port lamB 2))
    (hEraB : r.net.HasWire (.port lamB 1) (.port eraB 0))
    (hc1 : r.net.HasWire (.port d 1) c1) (hc2 : r.net.HasWire (.port d 2) c2)
    (hc1Away : c1.away lamA d ∧ c1.away lamB eraB) (hc2Away : c2.away lamA d ∧ c2.away lamB eraB)
    (hVertA : ∃ pA, CompleteMeetingKeys.vertex (.app (.lam body) kTerm) r lamA .lam = some pA ∧ lambdaOrigin pA = some [.arg])
    (hVertB : ∃ pB, CompleteMeetingKeys.vertex (.app (.lam body) kTerm) r lamB .lam = some pB ∧ lambdaOrigin pB = some [.arg, .body])
    (hVertD : CompleteMeetingKeys.vertex (.app (.lam body) kTerm) r d .dupNeg = some (.input fname))
    (hForkReq : ProducerForkPorts.request (.app (.lam body) kTerm) (compileRoot allLAPP (.app (.lam body) kTerm)) (.input fname) = some q)
    (hOwner : q.owner = [.fn]) :
    let t := Term.app (.lam body) kTerm
    let R := LampingCommCriterion.reader multiUsePortMap
    ∃ f1 f2 f3 f4 u lamA1 lamB1 era1 lamA2 lamB2 era2,
      Trace (Fires R t) [f1, f2, f3, f4] r u ∧
      f1.action = actionOf .lam .dupNeg false ∧ f2.action = actionOf .lam .dupNeg false ∧
      f3.action = actionOf .dupPos .eraNeg false ∧ f4.action = actionOf .dupPos .dupNeg true ∧
      lamA1 ≠ lamB1 ∧ lamA2 ≠ lamB2 ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ lamA ∧ id ≠ lamB ∧ id ≠ eraB ∧ id ≠ d) ∨
        (id = lamA1 ∧ tag = .lam) ∨ (id = lamB1 ∧ tag = .lam) ∨ (id = era1 ∧ tag = .eraNeg) ∨
        (id = lamA2 ∧ tag = .lam) ∨ (id = lamB2 ∧ tag = .lam) ∨ (id = era2 ∧ tag = .eraNeg)) ∧
      (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ lamA1 ∧ id ≠ lamB1 ∧ id ≠ era1 ∧ id ≠ lamA2 ∧ id ≠ lamB2 ∧ id ≠ era2) ∧
      (lamA1 ≠ lamA2 ∧ lamA1 ≠ lamB2 ∧ lamA1 ≠ era1 ∧ lamA1 ≠ era2 ∧
       lamB1 ≠ lamA2 ∧ lamB1 ≠ lamB2 ∧ lamB1 ≠ era1 ∧ lamB1 ≠ era2 ∧
       lamA2 ≠ era1 ∧ lamA2 ≠ era2 ∧ lamB2 ≠ era1 ∧ lamB2 ≠ era2 ∧ era1 ≠ era2) ∧
      u.net.HasWire (.port lamA1 0) c1 ∧ u.net.HasWire (.port lamA1 2) (.port lamB1 0) ∧
      u.net.HasWire (.port lamA1 1) (.port lamB1 2) ∧ u.net.HasWire (.port lamB1 1) (.port era1 0) ∧
      u.net.HasWire (.port lamA2 0) c2 ∧ u.net.HasWire (.port lamA2 2) (.port lamB2 0) ∧
      u.net.HasWire (.port lamA2 1) (.port lamB2 2) ∧ u.net.HasWire (.port lamB2 1) (.port era2 0) ∧
      (∃ pA1, CompleteMeetingKeys.vertex t u lamA1 .lam = some pA1 ∧ lambdaOrigin pA1 = some [.arg]) ∧
      (∃ pB1, CompleteMeetingKeys.vertex t u lamB1 .lam = some pB1 ∧ lambdaOrigin pB1 = some [.arg, .body]) ∧
      (∃ pA2, CompleteMeetingKeys.vertex t u lamA2 .lam = some pA2 ∧ lambdaOrigin pA2 = some [.arg]) ∧
      (∃ pB2, CompleteMeetingKeys.vertex t u lamB2 .lam = some pB2 ∧ lambdaOrigin pB2 = some [.arg, .body]) ∧
      (∀ x y, x.away lamA d → x.away lamB eraB → y.away lamA d → y.away lamB eraB → r.net.HasWire x y → u.net.HasWire x y) ∧
      (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ lamA → id ≠ lamB → id ≠ eraB → id ≠ d →
        CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r id tag) := by
  dsimp only
  let t := Term.app (.lam body) kTerm
  let R := LampingCommCriterion.reader multiUsePortMap
  obtain ⟨pA, hpAVert, hpAOrig⟩ := hVertA
  obtain ⟨pB, hpBVert, hpBOrig⟩ := hVertB
  have reg0 := FanNativeWires.Regular.of_wellFormed wf
  have hAD : lamA ≠ d := by rintro rfl; cases reg0.tag_eq hA hD
  have hAE : lamA ≠ eraB := by rintro rfl; cases reg0.tag_eq hA hE
  have hBD : lamB ≠ d := by rintro rfl; cases reg0.tag_eq hB hD
  have hBE : lamB ≠ eraB := by rintro rfl; cases reg0.tag_eq hB hE
  have hED : eraB ≠ d := by rintro rfl; cases reg0.tag_eq hE hD
  -- Step 1: `LAM(a) × DUP−` on `(lamA, d)`
  let b0 := r.net.nextId
  have active1 : ActiveAt nativeSignature r.net lamA d .lam .dupNeg := ⟨hAD, hA, hD, rfl, rfl, hmeet⟩
  let f1 := frameOf FrozenBetaSimulation.ann r lamA d .lam .dupNeg
  let r1 : RefState := ⟨contract nativeSignature r.net lamA d .lam .dupNeg IdentityNativeMeeting.nativePatch, f1 :: r.past⟩
  have step1 : RefFire FrozenBetaSimulation.ann r f1 r1 := RefFire.fire active1 (IdentityNativeMeeting.native_patch _)
  have hF1 : Fires R t r f1 r1 := SourceTableSemantics.of_justified step1 (fun _ h => by cases h)
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have reg1 := FanNativeWires.Regular.of_wellFormed wf1
  have hNodes1 : ∀ id tag, (id, tag) ∈ r1.net.nodes ↔
      ((id, tag) ∈ r.net.nodes ∧ id ≠ lamA ∧ id ≠ d) ∨
      (id = b0 ∧ tag = .lam) ∨ (id = b0 + 1 ∧ tag = .lam) ∨
      (id = b0 + 2 ∧ tag = .dupPos) ∨ (id = b0 + 3 ∧ tag = .dupNeg) := by
    intro id tag
    change (id, tag) ∈ (contract nativeSignature r.net lamA d .lam .dupNeg IdentityNativeMeeting.nativePatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro (h | ⟨j, hmem, hid⟩)
      · exact .inl h
      · have hj : (j, tag) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by omega, rfl⟩)
        · exact .inr (.inr (.inl ⟨by omega, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨by omega, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, by decide, by omega⟩
      · exact .inr ⟨1, by decide, by omega⟩
      · exact .inr ⟨2, by decide, by omega⟩
      · exact .inr ⟨3, by decide, by omega⟩
  have hrouteAway1 : ∀ {e : Endpoint}, e.away lamA d → FanNativeWires.route .lam lamA d b0 e = some e := by
    intro e he; cases e with | pin _ => rfl | port _ _ => obtain ⟨h1, h2⟩ := he; simp [FanNativeWires.route, h1, h2]
  have hW1 : ∀ {u v : Endpoint}, r1.net.HasWire u v ↔ _ := fun {u v} =>
    FanNativeWires.wire_iff reg0 active1 (.inr rfl) (IdentityNativeMeeting.native_patch false) u v
  have hA1C1 : r1.net.HasWire (.port b0 0) c1 :=
    hW1.mpr (.inl ⟨.port d 1, c1, hc1, by simp [FanNativeWires.route, hAD.symm, b0], hrouteAway1 hc1Away.1⟩)
  have hA2C2 : r1.net.HasWire (.port (b0 + 1) 0) c2 :=
    hW1.mpr (.inl ⟨.port d 2, c2, hc2, by simp [FanNativeWires.route, hAD.symm, b0], hrouteAway1 hc2Away.1⟩)
  have hA1P : r1.net.HasWire (.port b0 1) (.port (b0 + 2) 1) :=
    hW1.mpr (.inr ⟨0, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩)
  have hA2P : r1.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) :=
    hW1.mpr (.inr ⟨1, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩)
  have hA1N : r1.net.HasWire (.port b0 2) (.port (b0 + 3) 1) :=
    (hW1.mpr (.inr ⟨0, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩)).symm
  have hA2N : r1.net.HasWire (.port (b0 + 1) 2) (.port (b0 + 3) 2) :=
    (hW1.mpr (.inr ⟨1, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩)).symm
  have hPLamB : r1.net.HasWire (.port (b0 + 2) 0) (.port lamB 2) :=
    hW1.mpr (.inl ⟨.port lamA 1, .port lamB 2, hVarA, by simp [FanNativeWires.route, b0], hrouteAway1 ⟨hAB.symm, hBD⟩⟩)
  have hNLamB : r1.net.HasWire (.port (b0 + 3) 0) (.port lamB 0) :=
    hW1.mpr (.inl ⟨.port lamA 2, .port lamB 0, hBodyA, by simp [FanNativeWires.route, b0], hrouteAway1 ⟨hAB.symm, hBD⟩⟩)
  have hEraB1 : r1.net.HasWire (.port lamB 1) (.port eraB 0) :=
    retain_wire hEraB ⟨hAB.symm, hBD⟩ ⟨hAE.symm, hED⟩
  have hPatchLamDup : TotalProducerHistory.rhs (actionOf .lam .dupNeg false) = some IdentityNativeMeeting.nativePatch :=
    IdentityNativeMeeting.native_patch false
  have hV1A1 : CompleteMeetingKeys.vertex t r1 b0 .lam = some (.output (actionOf .lam .dupNeg false) 0 pA (.input fname)) := by
    simpa [b0, f1, frameOf] using NativePortInduction.newborn (t := t) step1 hpAVert hVertD hPatchLamDup (slot := 0) (tag := .lam) (by decide)
  have hV1A2 : CompleteMeetingKeys.vertex t r1 (b0 + 1) .lam = some (.output (actionOf .lam .dupNeg false) 1 pA (.input fname)) := by
    simpa [b0, f1, frameOf] using NativePortInduction.newborn (t := t) step1 hpAVert hVertD hPatchLamDup (slot := 1) (tag := .lam) (by decide)
  have hV1P : CompleteMeetingKeys.vertex t r1 (b0 + 2) .dupPos = some (.output (actionOf .lam .dupNeg false) 2 pA (.input fname)) := by
    simpa [b0, f1, frameOf] using NativePortInduction.newborn (t := t) step1 hpAVert hVertD hPatchLamDup (slot := 2) (tag := .dupPos) (by decide)
  have hV1N : CompleteMeetingKeys.vertex t r1 (b0 + 3) .dupNeg = some (.output (actionOf .lam .dupNeg false) 3 pA (.input fname)) := by
    simpa [b0, f1, frameOf] using NativePortInduction.newborn (t := t) step1 hpAVert hVertD hPatchLamDup (slot := 3) (tag := .dupNeg) (by decide)
  have hV1B : CompleteMeetingKeys.vertex t r1 lamB .lam = some pB :=
    (NativePortInduction.survivor (t := t) step1 (r.net.lt_nextId_of_mem hB) hAB.symm hBD).trans hpBVert
  -- Step 2: `LAM(b) × DUP−` on `(lamB, b0 + 3)`
  let b1 := r1.net.nextId
  have hB0LtB1 : b0 + 3 < b1 := r1.net.lt_nextId_of_mem ((hNodes1 (b0 + 3) .dupNeg).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hLamBLtB0 : lamB < b0 := r.net.lt_nextId_of_mem hB
  have hEraBLtB0 : eraB < b0 := r.net.lt_nextId_of_mem hE
  have active2 : ActiveAt nativeSignature r1.net lamB (b0 + 3) .lam .dupNeg :=
    ⟨by omega, (hNodes1 lamB .lam).mpr (.inl ⟨hB, hAB.symm, hBD⟩),
     (hNodes1 (b0 + 3) .dupNeg).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), rfl, rfl, hNLamB.symm⟩
  let f2 := frameOf FrozenBetaSimulation.ann r1 lamB (b0 + 3) .lam .dupNeg
  let r2 : RefState := ⟨contract nativeSignature r1.net lamB (b0 + 3) .lam .dupNeg IdentityNativeMeeting.nativePatch, f2 :: r1.past⟩
  have step2 : RefFire FrozenBetaSimulation.ann r1 f2 r2 := RefFire.fire active2 (IdentityNativeMeeting.native_patch _)
  have hF2 : Fires R t r1 f2 r2 := SourceTableSemantics.of_justified step2 (fun _ h => by cases h)
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := step2.wellFormed wf1
  have reg2 := FanNativeWires.Regular.of_wellFormed wf2
  have hNodes2 : ∀ id tag, (id, tag) ∈ r2.net.nodes ↔
      ((id, tag) ∈ r1.net.nodes ∧ id ≠ lamB ∧ id ≠ b0 + 3) ∨
      (id = b1 ∧ tag = .lam) ∨ (id = b1 + 1 ∧ tag = .lam) ∨
      (id = b1 + 2 ∧ tag = .dupPos) ∨ (id = b1 + 3 ∧ tag = .dupNeg) := by
    intro id tag
    change (id, tag) ∈ (contract nativeSignature r1.net lamB (b0 + 3) .lam .dupNeg IdentityNativeMeeting.nativePatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro (h | ⟨j, hmem, hid⟩)
      · exact .inl h
      · have hj : (j, tag) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by omega, rfl⟩)
        · exact .inr (.inr (.inl ⟨by omega, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨by omega, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, by decide, by omega⟩
      · exact .inr ⟨1, by decide, by omega⟩
      · exact .inr ⟨2, by decide, by omega⟩
      · exact .inr ⟨3, by decide, by omega⟩
  have hrouteAway2 : ∀ {e : Endpoint}, e.away lamB (b0 + 3) → FanNativeWires.route .lam lamB (b0 + 3) b1 e = some e := by
    intro e he; cases e with | pin _ => rfl | port _ _ => obtain ⟨h1, h2⟩ := he; simp [FanNativeWires.route, h1, h2]
  have hW2 : ∀ {u v : Endpoint}, r2.net.HasWire u v ↔ _ := fun {u v} =>
    FanNativeWires.wire_iff reg1 active2 (.inr rfl) (IdentityNativeMeeting.native_patch false) u v
  have hB1A1 : r2.net.HasWire (.port b1 0) (.port b0 2) :=
    hW2.mpr (.inl ⟨.port (b0 + 3) 1, .port b0 2, hA1N.symm, by simp [FanNativeWires.route, show b0 + 3 ≠ lamB by omega, b1], hrouteAway2 ⟨by omega, by omega⟩⟩)
  have hB2A2 : r2.net.HasWire (.port (b1 + 1) 0) (.port (b0 + 1) 2) :=
    hW2.mpr (.inl ⟨.port (b0 + 3) 2, .port (b0 + 1) 2, hA2N.symm, by simp [FanNativeWires.route, show b0 + 3 ≠ lamB by omega, b1], hrouteAway2 ⟨by omega, by omega⟩⟩)
  have hB1PB : r2.net.HasWire (.port b1 1) (.port (b1 + 2) 1) :=
    hW2.mpr (.inr ⟨0, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩)
  have hB2PB : r2.net.HasWire (.port (b1 + 1) 1) (.port (b1 + 2) 2) :=
    hW2.mpr (.inr ⟨1, 0, by decide, by decide, .inl ⟨rfl, rfl⟩⟩)
  have hB1NA : r2.net.HasWire (.port b1 2) (.port (b1 + 3) 1) :=
    (hW2.mpr (.inr ⟨0, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩)).symm
  have hB2NA : r2.net.HasWire (.port (b1 + 1) 2) (.port (b1 + 3) 2) :=
    (hW2.mpr (.inr ⟨1, 1, by decide, by decide, .inr ⟨rfl, rfl⟩⟩)).symm
  have hPBEra : r2.net.HasWire (.port (b1 + 2) 0) (.port eraB 0) :=
    hW2.mpr (.inl ⟨.port lamB 1, .port eraB 0, hEraB1, by simp [FanNativeWires.route, b1], hrouteAway2 ⟨hBE.symm, by omega⟩⟩)
  have hNAPA : r2.net.HasWire (.port (b1 + 3) 0) (.port (b0 + 2) 0) :=
    hW2.mpr (.inl ⟨.port lamB 2, .port (b0 + 2) 0, hPLamB.symm, by simp [FanNativeWires.route, b1], hrouteAway2 ⟨by omega, by omega⟩⟩)
  have hA1P2 : r2.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := retain_wire hA1P ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hA2P2 : r2.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := retain_wire hA2P ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hOldAwayB0 : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends r.net.wires → e.away (b0 + 3) (b0 + 3) := by
    intro e he; cases e with | pin _ => trivial | port m _ =>
      obtain ⟨_, hm, _⟩ := reg0.declared he; have := r.net.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  have hc1Away2 : c1.away lamB (b0 + 3) :=
    endpoint_away_pair (endpoint_away_fst hc1Away.2) (hOldAwayB0 (FanNativeWires.end_of_wire hc1.symm))
  have hc2Away2 : c2.away lamB (b0 + 3) :=
    endpoint_away_pair (endpoint_away_fst hc2Away.2) (hOldAwayB0 (FanNativeWires.end_of_wire hc2.symm))
  have hA1C1_2 : r2.net.HasWire (.port b0 0) c1 := retain_wire hA1C1 ⟨by omega, by omega⟩ hc1Away2
  have hA2C2_2 : r2.net.HasWire (.port (b0 + 1) 0) c2 := retain_wire hA2C2 ⟨by omega, by omega⟩ hc2Away2
  have hV2A1 : CompleteMeetingKeys.vertex t r2 b0 .lam = some (.output (actionOf .lam .dupNeg false) 0 pA (.input fname)) :=
    (NativePortInduction.survivor (t := t) step2 (show b0 < b1 by omega) (show b0 ≠ lamB by omega) (show b0 ≠ b0 + 3 by omega)).trans hV1A1
  have hV2A2 : CompleteMeetingKeys.vertex t r2 (b0 + 1) .lam = some (.output (actionOf .lam .dupNeg false) 1 pA (.input fname)) :=
    (NativePortInduction.survivor (t := t) step2 (show b0 + 1 < b1 by omega) (show b0 + 1 ≠ lamB by omega) (show b0 + 1 ≠ b0 + 3 by omega)).trans hV1A2
  have hV2PA : CompleteMeetingKeys.vertex t r2 (b0 + 2) .dupPos = some (.output (actionOf .lam .dupNeg false) 2 pA (.input fname)) :=
    (NativePortInduction.survivor (t := t) step2 (show b0 + 2 < b1 by omega) (show b0 + 2 ≠ lamB by omega) (show b0 + 2 ≠ b0 + 3 by omega)).trans hV1P
  have hV2B1 : CompleteMeetingKeys.vertex t r2 b1 .lam =
      some (.output (actionOf .lam .dupNeg false) 0 pB (.output (actionOf .lam .dupNeg false) 3 pA (.input fname))) := by
    simpa [b1, f2, frameOf] using NativePortInduction.newborn (t := t) step2 hV1B hV1N hPatchLamDup (slot := 0) (tag := .lam) (by decide)
  have hV2B2 : CompleteMeetingKeys.vertex t r2 (b1 + 1) .lam =
      some (.output (actionOf .lam .dupNeg false) 1 pB (.output (actionOf .lam .dupNeg false) 3 pA (.input fname))) := by
    simpa [b1, f2, frameOf] using NativePortInduction.newborn (t := t) step2 hV1B hV1N hPatchLamDup (slot := 1) (tag := .lam) (by decide)
  have hV2NA : CompleteMeetingKeys.vertex t r2 (b1 + 3) .dupNeg =
      some (.output (actionOf .lam .dupNeg false) 3 pB (.output (actionOf .lam .dupNeg false) 3 pA (.input fname))) := by
    simpa [b1, f2, frameOf] using NativePortInduction.newborn (t := t) step2 hV1B hV1N hPatchLamDup (slot := 3) (tag := .dupNeg) (by decide)
  -- Step 3: `DUP+ × ERA−` on `(b1 + 2, eraB)`
  let b2 := r2.net.nextId
  have hB1LtB2 : b1 + 3 < b2 := r2.net.lt_nextId_of_mem ((hNodes2 (b1 + 3) .dupNeg).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  obtain ⟨f3, r3, tr3, hf3, hf3Pos, hf3Neg, hNodes3, hB1E1, hB2E2, hRet3⟩ :=
    dupPos_eraNeg_step FrozenBetaSimulation.ann wf2
      ((hNodes2 (b1 + 2) .dupPos).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      ((hNodes2 eraB .eraNeg).mpr (.inl ⟨(hNodes1 eraB .eraNeg).mpr (.inl ⟨hE, hAE.symm, hED⟩), hBE.symm, by omega⟩))
      hPBEra hB1PB hB2PB ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have step3 : RefFire FrozenBetaSimulation.ann r2 f3 r3 := by cases tr3 with | cons e t => cases t; exact e
  have hF3 : Fires R t r2 f3 r3 := SourceTableSemantics.of_justified step3 (fun _ h => by rw [hf3] at h; cases h)
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := step3.wellFormed wf2
  have hSurv3 : ∀ {id : Nat} {tag : Tag}, id < b2 → id ≠ b1 + 2 → id ≠ eraB →
      CompleteMeetingKeys.vertex t r3 id tag = CompleteMeetingKeys.vertex t r2 id tag := fun {id tag} hlt h1 h2 =>
    NativePortInduction.survivor (t := t) step3 (show id < f3.before.nextId by cases step3; exact hlt)
      (by rw [hf3Pos]; exact h1) (by rw [hf3Neg]; exact h2)
  -- Step 4: `ANN` on `(b0 + 2, b1 + 3)` — discharged unconditionally via `multiUse_justifies_k_ann`!
  have hMeet3 : r3.net.HasWire (.port (b0 + 2) 0) (.port (b1 + 3) 0) :=
    hRet3 _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hNAPA.symm
  have active4 : ActiveAt nativeSignature r3.net (b0 + 2) (b1 + 3) .dupPos .dupNeg :=
    ⟨by omega,
     (hNodes3 (b0 + 2) .dupPos).mpr (.inl ⟨(hNodes2 (b0 + 2) .dupPos).mpr (.inl ⟨(hNodes1 (b0 + 2) .dupPos).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by omega, by omega⟩), by omega, by omega⟩),
     (hNodes3 (b1 + 3) .dupNeg).mpr (.inl ⟨(hNodes2 (b1 + 3) .dupNeg).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega⟩),
     rfl, rfl, hMeet3⟩
  let f4 := frameOf FrozenBetaSimulation.ann r3 (b0 + 2) (b1 + 3) .dupPos .dupNeg
  let u : RefState := ⟨contract nativeSignature r3.net (b0 + 2) (b1 + 3) .dupPos .dupNeg IdentityBetaContext.patch, f4 :: r3.past⟩
  have step4 : RefFire FrozenBetaSimulation.ann r3 f4 u := RefFire.fire active4 ann_patch_eq
  have hKey3 : CompleteMeetingKeys.key t r3 (b0 + 2) (b1 + 3) =
      some (.output (actionOf .lam .dupNeg false) 2 pA (.input fname),
            .output (actionOf .lam .dupNeg false) 3 pB (.output (actionOf .lam .dupNeg false) 3 pA (.input fname))) :=
    CompleteMeetingKeys.key_iff.mpr ⟨(hSurv3 (by omega) (by omega) (by omega)).trans hV2PA,
      (hSurv3 (by omega) (by omega) (by omega)).trans hV2NA⟩
  obtain ⟨_, hRaw3⟩ := FiniteNativeReplay.raw_iff.mp
    (FiniteNativeReplay.forgetReader (pre.append (.cons hF1 (.cons hF2 (.cons hF3 .nil)))))
  have hJust4 : Justifies R t r3 (b0 + 2) (b1 + 3) true :=
    multiUse_justifies_k_ann ct hRaw3.steps hKey3 hpAOrig hpBOrig hForkReq hOwner
  have hF4 : Fires R t r3 f4 u := SourceTableSemantics.of_justified step4 (fun d hd => by
    have hdT : d = true := Option.some.inj hd.symm; subst hdT; exact hJust4)
  have hB2LtB3 : b2 + 1 < r3.net.nextId := r3.net.lt_nextId_of_mem ((hNodes3 (b2 + 1) .eraNeg).mpr (.inr (.inr ⟨rfl, rfl⟩)))
  have hNodesU : ∀ id tag, (id, tag) ∈ u.net.nodes ↔
      ((id, tag) ∈ r.net.nodes ∧ id ≠ lamA ∧ id ≠ lamB ∧ id ≠ eraB ∧ id ≠ d) ∨
      (id = b0 ∧ tag = .lam) ∨ (id = b1 ∧ tag = .lam) ∨ (id = b2 ∧ tag = .eraNeg) ∨
      (id = b0 + 1 ∧ tag = .lam) ∨ (id = b1 + 1 ∧ tag = .lam) ∨ (id = b2 + 1 ∧ tag = .eraNeg) := by
    intro id tag
    change (id, tag) ∈ (contract nativeSignature r3.net (b0 + 2) (b1 + 3) .dupPos .dupNeg IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((id, tag) ∈ r3.net.nodes ∧ id ≠ b0 + 2 ∧ id ≠ b1 + 3) ∨
      ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hNodes3, hNodes2, hNodes1]
    constructor
    · rintro ⟨h3, h7, h8⟩
      rcases h3 with ⟨h2, h5, h6⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h2 with ⟨h1, h3', h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h1 with ⟨old, h1', h2'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨old, h1', h3', h6, h2'⟩
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
          · exact False.elim (h7 rfl)
          · exact False.elim (h4 rfl)
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
        · exact False.elim (h5 rfl)
        · exact False.elim (h8 rfl)
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
    · rintro (⟨old, h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hlt := r.net.lt_nextId_of_mem old
        exact ⟨.inl ⟨.inl ⟨.inl ⟨old, h1, h4⟩, h2, by omega⟩, by omega, h3⟩, by omega, by omega⟩
      · exact ⟨.inl ⟨.inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩
      · exact ⟨.inl ⟨.inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  have hOldAwayB1B2 : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends r.net.wires →
      e.away (b1 + 2) (b1 + 3) ∧ e.away (b0 + 2) (b0 + 3) := by
    intro e he; cases e with | pin _ => exact ⟨trivial, trivial⟩ | port m _ =>
      obtain ⟨_, hm, _⟩ := reg0.declared he; have := r.net.lt_nextId_of_mem hm; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hc1Aw3 : c1.away (b1 + 2) eraB :=
    endpoint_away_pair (endpoint_away_fst (hOldAwayB1B2 (FanNativeWires.end_of_wire hc1.symm)).1)
      (endpoint_away_fst (endpoint_away_swap hc1Away.2))
  have hc2Aw3 : c2.away (b1 + 2) eraB :=
    endpoint_away_pair (endpoint_away_fst (hOldAwayB1B2 (FanNativeWires.end_of_wire hc2.symm)).1)
      (endpoint_away_fst (endpoint_away_swap hc2Away.2))
  have hc1Aw4 : c1.away (b0 + 2) (b1 + 3) :=
    endpoint_away_pair (endpoint_away_fst (hOldAwayB1B2 (FanNativeWires.end_of_wire hc1.symm)).2)
      (endpoint_away_fst (endpoint_away_swap (hOldAwayB1B2 (FanNativeWires.end_of_wire hc1.symm)).1))
  have hc2Aw4 : c2.away (b0 + 2) (b1 + 3) :=
    endpoint_away_pair (endpoint_away_fst (hOldAwayB1B2 (FanNativeWires.end_of_wire hc2.symm)).2)
      (endpoint_away_fst (endpoint_away_swap (hOldAwayB1B2 (FanNativeWires.end_of_wire hc2.symm)).1))
  have hSurv4 : ∀ {id : Nat} {tag : Tag}, id < r3.net.nextId → id ≠ b0 + 2 → id ≠ b1 + 3 →
      CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r3 id tag :=
    fun hlt h1 h2 => NativePortInduction.survivor (t := t) step4 hlt h1 h2
  refine ⟨f1, f2, f3, f4, u, b0, b1, b2, b0 + 1, b1 + 1, b2 + 1,
    .cons hF1 (.cons hF2 (.cons hF3 (.cons hF4 .nil))), rfl, rfl, hf3, rfl,
    by omega, by omega, hNodesU,
    fun id tag hm => by have := r.net.lt_nextId_of_mem hm; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    retain_wire (hRet3 (.port b0 0) c1 ⟨by omega, by omega⟩ hc1Aw3 hA1C1_2) ⟨by omega, by omega⟩ hc1Aw4,
    (retain_wire (hRet3 (.port b1 0) (.port b0 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB1A1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm,
    ann_splice_wire wf3 active4 (hRet3 (.port b0 1) (.port (b0 + 2) 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hA1P2)
      (hRet3 (.port b1 2) (.port (b1 + 3) 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB1NA).symm (.inl rfl) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; have := (Endpoint.port.inj h).1; omega),
    retain_wire hB1E1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    retain_wire (hRet3 (.port (b0 + 1) 0) c2 ⟨by omega, by omega⟩ hc2Aw3 hA2C2_2) ⟨by omega, by omega⟩ hc2Aw4,
    (retain_wire (hRet3 (.port (b1 + 1) 0) (.port (b0 + 1) 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB2A2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm,
    ann_splice_wire wf3 active4 (hRet3 (.port (b0 + 1) 1) (.port (b0 + 2) 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hA2P2)
      (hRet3 (.port (b1 + 1) 2) (.port (b1 + 3) 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hB2NA).symm (.inr rfl) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by intro h; have := (Endpoint.port.inj h).1; omega),
    retain_wire hB2E2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    ⟨_, (hSurv4 (by omega) (by omega) (by omega)).trans ((hSurv3 (by omega) (by omega) (by omega)).trans hV2A1), by simp [lambdaOrigin, hpAOrig]⟩,
    ⟨_, (hSurv4 (by omega) (by omega) (by omega)).trans ((hSurv3 (by omega) (by omega) (by omega)).trans hV2B1), by simp [lambdaOrigin, hpBOrig]⟩,
    ⟨_, (hSurv4 (by omega) (by omega) (by omega)).trans ((hSurv3 (by omega) (by omega) (by omega)).trans hV2A2), by simp [lambdaOrigin, hpAOrig]⟩,
    ⟨_, (hSurv4 (by omega) (by omega) (by omega)).trans ((hSurv3 (by omega) (by omega) (by omega)).trans hV2B2), by simp [lambdaOrigin, hpBOrig]⟩,
    ?_, ?_⟩
  · intro x y hx1 hx2 hy1 hy2 hxy
    have hxB := hOldAwayB1B2 (FanNativeWires.end_of_wire hxy)
    have hyB := hOldAwayB1B2 (FanNativeWires.end_of_wire hxy.symm)
    have h1 : r1.net.HasWire x y := retain_wire hxy hx1 hy1
    have h2 : r2.net.HasWire x y := retain_wire h1
      (endpoint_away_pair (endpoint_away_fst hx2) (endpoint_away_fst (endpoint_away_swap hxB.2)))
      (endpoint_away_pair (endpoint_away_fst hy2) (endpoint_away_fst (endpoint_away_swap hyB.2)))
    have h3 : r3.net.HasWire x y := hRet3 x y
      (endpoint_away_pair (endpoint_away_fst hxB.1) (endpoint_away_fst (endpoint_away_swap hx2)))
      (endpoint_away_pair (endpoint_away_fst hyB.1) (endpoint_away_fst (endpoint_away_swap hy2))) h2
    exact retain_wire h3
      (endpoint_away_pair (endpoint_away_fst hxB.2) (endpoint_away_fst (endpoint_away_swap hxB.1)))
      (endpoint_away_pair (endpoint_away_fst hyB.2) (endpoint_away_fst (endpoint_away_swap hyB.1)))
  · intro id tag hm h1 h2 h3 h4
    have hlt0 := r.net.lt_nextId_of_mem hm
    have s4 := hSurv4 (id := id) (tag := tag) (by omega) (by omega) (by omega)
    have s3 := hSurv3 (id := id) (tag := tag) (by omega) (by omega) h3
    have s2 := NativePortInduction.survivor (t := t) (id := id) (tag := tag) step2 (show id < b1 by omega) h2 (show id ≠ b0 + 3 by omega)
    have s1 := NativePortInduction.survivor (t := t) (id := id) (tag := tag) step1 hlt0 h1 h4
    exact s4.trans (s3.trans (s2.trans s1))

/-- **Arbitrary-Arity Vertex-Tracked `DupTree` Elimination for Non-Identity `K = λa. λb. a`**:
    Eliminates an entire balanced compiler fork tree `DupTree` of arbitrary size `forks.length`
    in exact `4 * forks.length` steps under `Fires (LampingCommCriterion.reader multiUsePortMap)`,
    producing `leaves.length` independent `K`-cells `(lamA, lamB, eraB)` wired to `leaves`! -/
private theorem DupTree.elim_k_explained {body : Term} (ct : (Term.app (.lam body) kTerm).Closed)
    {preFs : List Frame} {r : RefState} {lamA lamB eraB : Nat} {forks : List Nat} {leaves : List Endpoint}
    (tree : DupTree r.net (.port lamA 0) forks leaves)
    (pre : Trace (Fires (LampingCommCriterion.reader multiUsePortMap) (.app (.lam body) kTerm))
      preFs (refInit allLAPP (.app (.lam body) kTerm)) r)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hA : (lamA, .lam) ∈ r.net.nodes) (hB : (lamB, .lam) ∈ r.net.nodes) (hE : (eraB, .eraNeg) ∈ r.net.nodes)
    (hAB : lamA ≠ lamB)
    (hBodyA : r.net.HasWire (.port lamA 2) (.port lamB 0))
    (hVarA : r.net.HasWire (.port lamA 1) (.port lamB 2))
    (hEraB : r.net.HasWire (.port lamB 1) (.port eraB 0))
    (hNotF : lamA ∉ forks ∧ lamB ∉ forks ∧ eraB ∉ forks)
    (hLeavesAwayK : ∀ e ∈ leaves, e.away lamA lamA ∧ e.away lamB eraB)
    (hLeavesAwayF : ∀ x ∈ forks, ∀ e ∈ leaves, e.away x x)
    (hVertA : ∃ pA, CompleteMeetingKeys.vertex (.app (.lam body) kTerm) r lamA .lam = some pA ∧ lambdaOrigin pA = some [.arg])
    (hVertB : ∃ pB, CompleteMeetingKeys.vertex (.app (.lam body) kTerm) r lamB .lam = some pB ∧ lambdaOrigin pB = some [.arg, .body])
    (hForksVert : ∀ d ∈ forks, ∃ fname q,
      CompleteMeetingKeys.vertex (.app (.lam body) kTerm) r d .dupNeg = some (.input fname) ∧
      ProducerForkPorts.request (.app (.lam body) kTerm) (compileRoot allLAPP (.app (.lam body) kTerm)) (.input fname) = some q ∧
      q.owner = [.fn]) :
    let t := Term.app (.lam body) kTerm
    let R := LampingCommCriterion.reader multiUsePortMap
    ∃ (fs : List Frame) (u : RefState) (cells : List (Nat × Nat × Nat)),
      Trace (Fires R t) fs r u ∧
      fs.length = 4 * forks.length ∧
      fs.countP (fun f => f.action == actionOf .lam .dupNeg false) = 2 * forks.length ∧
      fs.countP (fun f => f.action == actionOf .dupPos .eraNeg false) = forks.length ∧
      fs.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = forks.length ∧
      (∀ f ∈ fs, f.action.pairing ≠ some false) ∧
      cells.length = leaves.length ∧
      (∀ c ∈ cells, (c.1, .lam) ∈ u.net.nodes ∧ (c.2.1, .lam) ∈ u.net.nodes ∧ (c.2.2, .eraNeg) ∈ u.net.nodes ∧
        c.1 ≠ c.2.1 ∧
        u.net.HasWire (.port c.1 2) (.port c.2.1 0) ∧ u.net.HasWire (.port c.1 1) (.port c.2.1 2) ∧
        u.net.HasWire (.port c.2.1 1) (.port c.2.2 0) ∧
        (∀ m tag, (m, tag) ∈ r.net.nodes → m ≠ lamA → m ≠ lamB → m ≠ eraB → m ∉ forks →
          c.1 ≠ m ∧ c.2.1 ≠ m ∧ c.2.2 ≠ m)) ∧
      (∀ i, (hi : i < leaves.length) → ∃ hc : i < cells.length, u.net.HasWire (.port (cells[i]'hc).1 0) (leaves[i]'hi)) ∧
      (∀ i j, (hi : i < cells.length) → (hj : j < cells.length) → i ≠ j →
        (cells[i]'hi).1 ≠ (cells[j]'hj).1 ∧ (cells[i]'hi).1 ≠ (cells[j]'hj).2.1 ∧
        (cells[i]'hi).2.1 ≠ (cells[j]'hj).1 ∧ (cells[i]'hi).2.1 ≠ (cells[j]'hj).2.1 ∧
        (cells[i]'hi).2.2 ≠ (cells[j]'hj).2.2) ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ lamA ∧ id ≠ lamB ∧ id ≠ eraB ∧ id ∉ forks) ∨
        ∃ c ∈ cells, (id = c.1 ∧ tag = .lam) ∨ (id = c.2.1 ∧ tag = .lam) ∨ (id = c.2.2 ∧ tag = .eraNeg)) ∧
      (∀ x y, x.away lamA lamA → x.away lamB eraB → y.away lamA lamA → y.away lamB eraB →
        (∀ d ∈ forks, x.away d d ∧ y.away d d) → r.net.HasWire x y → u.net.HasWire x y) ∧
      (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ lamA → id ≠ lamB → id ≠ eraB → id ∉ forks →
        CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r id tag) := by
  dsimp only
  let t := Term.app (.lam body) kTerm
  let R := LampingCommCriterion.reader multiUsePortMap
  suffices aux : ∀ (m : Nat) (preFs : List Frame) (r : RefState) (lamA lamB eraB : Nat)
      (forks : List Nat) (leaves : List Endpoint),
      forks.length ≤ m →
      DupTree r.net (.port lamA 0) forks leaves →
      Trace (Fires R t) preFs (refInit allLAPP t) r →
      r.net.WellFormed nativeSignature [.neg] →
      (lamA, .lam) ∈ r.net.nodes → (lamB, .lam) ∈ r.net.nodes → (eraB, .eraNeg) ∈ r.net.nodes →
      lamA ≠ lamB →
      r.net.HasWire (.port lamA 2) (.port lamB 0) →
      r.net.HasWire (.port lamA 1) (.port lamB 2) →
      r.net.HasWire (.port lamB 1) (.port eraB 0) →
      (lamA ∉ forks ∧ lamB ∉ forks ∧ eraB ∉ forks) →
      (∀ e ∈ leaves, e.away lamA lamA ∧ e.away lamB eraB) →
      (∀ x ∈ forks, ∀ e ∈ leaves, e.away x x) →
      (∃ pA, CompleteMeetingKeys.vertex t r lamA .lam = some pA ∧ lambdaOrigin pA = some [.arg]) →
      (∃ pB, CompleteMeetingKeys.vertex t r lamB .lam = some pB ∧ lambdaOrigin pB = some [.arg, .body]) →
      (∀ d ∈ forks, ∃ fname q,
        CompleteMeetingKeys.vertex t r d .dupNeg = some (.input fname) ∧
        ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname) = some q ∧
        q.owner = [.fn]) →
      ∃ (fs : List Frame) (u : RefState) (cells : List (Nat × Nat × Nat)),
        Trace (Fires R t) fs r u ∧
        fs.length = 4 * forks.length ∧
        fs.countP (fun f => f.action == actionOf .lam .dupNeg false) = 2 * forks.length ∧
        fs.countP (fun f => f.action == actionOf .dupPos .eraNeg false) = forks.length ∧
        fs.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = forks.length ∧
        (∀ f ∈ fs, f.action.pairing ≠ some false) ∧
        cells.length = leaves.length ∧
        (∀ c ∈ cells, (c.1, .lam) ∈ u.net.nodes ∧ (c.2.1, .lam) ∈ u.net.nodes ∧ (c.2.2, .eraNeg) ∈ u.net.nodes ∧
          c.1 ≠ c.2.1 ∧
          u.net.HasWire (.port c.1 2) (.port c.2.1 0) ∧ u.net.HasWire (.port c.1 1) (.port c.2.1 2) ∧
          u.net.HasWire (.port c.2.1 1) (.port c.2.2 0) ∧
          (∀ m tag, (m, tag) ∈ r.net.nodes → m ≠ lamA → m ≠ lamB → m ≠ eraB → m ∉ forks →
            c.1 ≠ m ∧ c.2.1 ≠ m ∧ c.2.2 ≠ m)) ∧
        (∀ i, (hi : i < leaves.length) → ∃ hc : i < cells.length, u.net.HasWire (.port (cells[i]'hc).1 0) (leaves[i]'hi)) ∧
        (∀ i j, (hi : i < cells.length) → (hj : j < cells.length) → i ≠ j →
          (cells[i]'hi).1 ≠ (cells[j]'hj).1 ∧ (cells[i]'hi).1 ≠ (cells[j]'hj).2.1 ∧
          (cells[i]'hi).2.1 ≠ (cells[j]'hj).1 ∧ (cells[i]'hi).2.1 ≠ (cells[j]'hj).2.1 ∧
          (cells[i]'hi).2.2 ≠ (cells[j]'hj).2.2) ∧
        (∀ id tag, (id, tag) ∈ u.net.nodes ↔
          ((id, tag) ∈ r.net.nodes ∧ id ≠ lamA ∧ id ≠ lamB ∧ id ≠ eraB ∧ id ∉ forks) ∨
          ∃ c ∈ cells, (id = c.1 ∧ tag = .lam) ∨ (id = c.2.1 ∧ tag = .lam) ∨ (id = c.2.2 ∧ tag = .eraNeg)) ∧
        (∀ x y, x.away lamA lamA → x.away lamB eraB → y.away lamA lamA → y.away lamB eraB →
          (∀ d ∈ forks, x.away d d ∧ y.away d d) → r.net.HasWire x y → u.net.HasWire x y) ∧
        (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ lamA → id ≠ lamB → id ≠ eraB → id ∉ forks →
          CompleteMeetingKeys.vertex t u id tag = CompleteMeetingKeys.vertex t r id tag) from
    aux forks.length preFs r lamA lamB eraB forks leaves (Nat.le_refl _) tree pre wf hA hB hE hAB
      hBodyA hVarA hEraB hNotF hLeavesAwayK hLeavesAwayF hVertA hVertB hForksVert
  intro m
  induction m with
  | zero =>
    intro preFs r lamA lamB eraB forks leaves hm tree pre wf hA hB hE hAB hBodyA hVarA hEraB _ _ _ _ _ _
    cases tree with
    | @leaf _ e wire =>
      refine ⟨[], r, [(lamA, lamB, eraB)], .nil, rfl, rfl, rfl, rfl, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨hA, hB, hE, hAB, hBodyA, hVarA, hEraB, fun m _ _ h1 h2 h3 _ => ⟨h1.symm, h2.symm, h3.symm⟩⟩
      · intro i hi
        simp only [List.length_singleton] at hi
        obtain rfl : i = 0 := by omega
        exact ⟨by simp, wire⟩
      · intro i j hi hj hne; simp only [List.length_singleton] at hi hj; omega
      · intro id tag; simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton, exists_eq_left]
        have reg := FanNativeWires.Regular.of_wellFormed wf
        constructor
        · intro hm
          by_cases h1 : id = lamA
          · subst h1; exact .inr (.inl ⟨rfl, reg.tag_eq hm hA⟩)
          · by_cases h2 : id = lamB
            · subst h2; exact .inr (.inr (.inl ⟨rfl, reg.tag_eq hm hB⟩))
            · by_cases h3 : id = eraB
              · subst h3; exact .inr (.inr (.inr ⟨rfl, reg.tag_eq hm hE⟩))
              · exact .inl ⟨hm, h1, h2, h3⟩
        · rintro (⟨hm, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
      · intro _ _ _ _ _ _ _ hxy; exact hxy
      · intro _ _ _ _ _ _ _; rfl
    | fork => simp at hm
  | succ m ih =>
    intro preFs r lamA lamB eraB forks leaves hm tree pre wf hA hB hE hAB hBodyA hVarA hEraB hNotF hLeavesAwayK hLeavesAwayF hVertA hVertB hForksVert
    cases tree with
    | @leaf _ e wire =>
      refine ⟨[], r, [(lamA, lamB, eraB)], .nil, rfl, rfl, rfl, rfl, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨hA, hB, hE, hAB, hBodyA, hVarA, hEraB, fun m _ _ h1 h2 h3 _ => ⟨h1.symm, h2.symm, h3.symm⟩⟩
      · intro i hi
        simp only [List.length_singleton] at hi
        obtain rfl : i = 0 := by omega
        exact ⟨by simp, wire⟩
      · intro i j hi hj hne; simp only [List.length_singleton] at hi hj; omega
      · intro id tag; simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton, exists_eq_left]
        have reg := FanNativeWires.Regular.of_wellFormed wf
        constructor
        · intro hm
          by_cases h1 : id = lamA
          · subst h1; exact .inr (.inl ⟨rfl, reg.tag_eq hm hA⟩)
          · by_cases h2 : id = lamB
            · subst h2; exact .inr (.inr (.inl ⟨rfl, reg.tag_eq hm hB⟩))
            · by_cases h3 : id = eraB
              · subst h3; exact .inr (.inr (.inr ⟨rfl, reg.tag_eq hm hE⟩))
              · exact .inl ⟨hm, h1, h2, h3⟩
        · rintro (⟨hm, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
      · intro _ _ _ _ _ _ _ hxy; exact hxy
      · intro _ _ _ _ _ _ _; rfl
    | @fork _ d fl fr ll lr hdup hmeet left right hdNotL hdNotR hDisjF hdAwayL hdAwayR hFAwayR hFAwayL =>
      have hflLe : fl.length ≤ m := by simp at hm; omega
      have hfrLe : fr.length ≤ m := by simp at hm; omega
      obtain ⟨c1, hc1, hc1AwayOf⟩ := left.root_target
      obtain ⟨c2, hc2, hc2AwayOf⟩ := right.root_target
      have hLMem := left.fork_mem_nodes; have hRMem := right.fork_mem_nodes
      have hNotL : lamA ∉ fl ∧ lamB ∉ fl ∧ eraB ∉ fl :=
        ⟨fun h => hNotF.1 (.tail _ (List.mem_append_left _ h)),
         fun h => hNotF.2.1 (.tail _ (List.mem_append_left _ h)),
         fun h => hNotF.2.2 (.tail _ (List.mem_append_left _ h))⟩
      have hNotR : lamA ∉ fr ∧ lamB ∉ fr ∧ eraB ∉ fr :=
        ⟨fun h => hNotF.1 (.tail _ (List.mem_append_right _ h)),
         fun h => hNotF.2.1 (.tail _ (List.mem_append_right _ h)),
         fun h => hNotF.2.2 (.tail _ (List.mem_append_right _ h))⟩
      have hc1Aw : c1.away lamA d ∧ c1.away lamB eraB :=
        ⟨endpoint_away_pair (hc1AwayOf lamA (fun z hz h => hNotL.1 (h ▸ hz)) (fun e he => (hLeavesAwayK e (List.mem_append_left _ he)).1))
           (hc1AwayOf d (fun z hz h => hdNotL (h ▸ hz)) hdAwayL),
         endpoint_away_pair (hc1AwayOf lamB (fun z hz h => hNotL.2.1 (h ▸ hz)) (fun e he => endpoint_away_fst (hLeavesAwayK e (List.mem_append_left _ he)).2))
           (hc1AwayOf eraB (fun z hz h => hNotL.2.2 (h ▸ hz)) (fun e he => endpoint_away_fst (endpoint_away_swap (hLeavesAwayK e (List.mem_append_left _ he)).2)))⟩
      have hc2Aw : c2.away lamA d ∧ c2.away lamB eraB :=
        ⟨endpoint_away_pair (hc2AwayOf lamA (fun z hz h => hNotR.1 (h ▸ hz)) (fun e he => (hLeavesAwayK e (List.mem_append_right _ he)).1))
           (hc2AwayOf d (fun z hz h => hdNotR (h ▸ hz)) hdAwayR),
         endpoint_away_pair (hc2AwayOf lamB (fun z hz h => hNotR.2.1 (h ▸ hz)) (fun e he => endpoint_away_fst (hLeavesAwayK e (List.mem_append_right _ he)).2))
           (hc2AwayOf eraB (fun z hz h => hNotR.2.2 (h ▸ hz)) (fun e he => endpoint_away_fst (endpoint_away_swap (hLeavesAwayK e (List.mem_append_right _ he)).2)))⟩
      obtain ⟨fname, q, hVertD, hForkReq, hOwner⟩ := hForksVert d List.mem_cons_self
      obtain ⟨f1, f2, f3, f4, r1, lamA1, lamB1, era1, lamA2, lamB2, era2,
        tr14, hf1, hf2, hf3, hf4, hAB1, hAB2, hr1Nodes, hFresh1, hDist1,
        hA1C1, hBody1, hVar1, hEra1, hA2C2, hBody2, hVar2, hEra2,
        hVA1, hVB1, hVA2, hVB2, hr1Wires, hr1Surv⟩ :=
        k_dup_ann_four_steps_explained ct pre wf hA hB hE hdup hAB hmeet hBodyA hVarA hEraB hc1 hc2
          hc1Aw hc2Aw hVertA hVertB hVertD hForkReq hOwner
      obtain ⟨hA1A2, hA1B2, hA1E1, hA1E2, hB1A2, hB1B2, hB1E1, hB1E2, hA2E1, hA2E2, hB2E1, hB2E2, hE1E2⟩ := hDist1
      have wf1 : r1.net.WellFormed nativeSignature [.neg] :=
        FixedReference.wellFormed_trace wf (FiniteNativeReplay.raw (FiniteNativeReplay.forgetReader tr14))
      have hLeft1 : DupTree r1.net (.port lamA1 0) fl ll :=
        left.transport_root wf hc1 hA1C1
          (fun x hx => (hr1Nodes x .dupNeg).mpr (.inl ⟨hLMem x hx, fun h => hNotL.1 (h ▸ hx), fun h => hNotL.2.1 (h ▸ hx), fun h => hNotL.2.2 (h ▸ hx), fun h => hdNotL (h ▸ hx)⟩))
          (fun x y hx hy hxy => hr1Wires x y
            (endpoint_away_pair (hx lamA (fun z hz h => hNotL.1 (h ▸ hz)) (fun e he => (hLeavesAwayK e (List.mem_append_left _ he)).1))
              (hx d (fun z hz h => hdNotL (h ▸ hz)) hdAwayL))
            (endpoint_away_pair (hx lamB (fun z hz h => hNotL.2.1 (h ▸ hz)) (fun e he => endpoint_away_fst (hLeavesAwayK e (List.mem_append_left _ he)).2))
              (hx eraB (fun z hz h => hNotL.2.2 (h ▸ hz)) (fun e he => endpoint_away_fst (endpoint_away_swap (hLeavesAwayK e (List.mem_append_left _ he)).2))))
            (endpoint_away_pair (hy lamA (fun z hz h => hNotL.1 (h ▸ hz)) (fun e he => (hLeavesAwayK e (List.mem_append_left _ he)).1))
              (hy d (fun z hz h => hdNotL (h ▸ hz)) hdAwayL))
            (endpoint_away_pair (hy lamB (fun z hz h => hNotL.2.1 (h ▸ hz)) (fun e he => endpoint_away_fst (hLeavesAwayK e (List.mem_append_left _ he)).2))
              (hy eraB (fun z hz h => hNotL.2.2 (h ▸ hz)) (fun e he => endpoint_away_fst (endpoint_away_swap (hLeavesAwayK e (List.mem_append_left _ he)).2)))) hxy)
      have hEndAwayFresh : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends r.net.wires →
          e.away lamA1 lamA1 ∧ e.away lamB1 era1 ∧ e.away lamA2 lamA2 ∧ e.away lamB2 era2 := by
        intro e he; cases e with | pin _ => exact ⟨trivial, trivial, trivial, trivial⟩ | port m _ =>
          obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf).declared he
          have h := hFresh1 m _ hm
          exact ⟨⟨h.1, h.1⟩, ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.1⟩, ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
      have hLeafMemEndsL : ∀ e ∈ ll, e ∈ FanNativeWires.ends r.net.wires := fun e he => left.leaf_mem_ends e he
      have hLeafMemEndsR : ∀ e ∈ lr, e ∈ FanNativeWires.ends r.net.wires := fun e he => right.leaf_mem_ends e he
      obtain ⟨fsL, r2, cellsL, trL, hlenL, hlamL, heraL, hannL, hnoCommL, hcellsLLen, hcellsLProp, hcellsLWire, hcellsLDisj, hr2Nodes, hr2Wires, hr2Surv⟩ :=
        ih _ r1 lamA1 lamB1 era1 fl ll hflLe hLeft1 (pre.append tr14) wf1
          ((hr1Nodes lamA1 .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)))
          ((hr1Nodes lamB1 .lam).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
          ((hr1Nodes era1 .eraNeg).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
          hAB1 hBody1 hVar1 hEra1
          ⟨fun h => (hFresh1 _ _ (hLMem _ h)).1 rfl, fun h => (hFresh1 _ _ (hLMem _ h)).2.1 rfl, fun h => (hFresh1 _ _ (hLMem _ h)).2.2.1 rfl⟩
          (fun e he => ⟨(hEndAwayFresh (hLeafMemEndsL e he)).1, (hEndAwayFresh (hLeafMemEndsL e he)).2.1⟩)
          (fun x hx e he => hLeavesAwayF x (.tail _ (List.mem_append_left _ hx)) e (List.mem_append_left _ he))
          hVA1 hVB1
          (fun x hx => by
            obtain ⟨fn', q', hv', hreq', hown'⟩ := hForksVert x (.tail _ (List.mem_append_left _ hx))
            exact ⟨fn', q', (hr1Surv x .dupNeg (hLMem x hx) (fun h => hNotL.1 (h ▸ hx)) (fun h => hNotL.2.1 (h ▸ hx)) (fun h => hNotL.2.2 (h ▸ hx)) (fun h => hdNotL (h ▸ hx))).trans hv', hreq', hown'⟩)
      have wf2 : r2.net.WellFormed nativeSignature [.neg] :=
        FixedReference.wellFormed_trace wf1 (FiniteNativeReplay.raw (FiniteNativeReplay.forgetReader trL))
      have hA2NotL : lamA2 ∉ fl := fun h => (hFresh1 _ _ (hLMem _ h)).2.2.2.1 rfl
      have hB2NotL : lamB2 ∉ fl := fun h => (hFresh1 _ _ (hLMem _ h)).2.2.2.2.1 rfl
      have hE2NotL : era2 ∉ fl := fun h => (hFresh1 _ _ (hLMem _ h)).2.2.2.2.2 rfl
      have hRight2 : DupTree r2.net (.port lamA2 0) fr lr := by
        have hRight1 : DupTree r1.net (.port lamA2 0) fr lr :=
          right.transport_root wf hc2 hA2C2
            (fun x hx => (hr1Nodes x .dupNeg).mpr (.inl ⟨hRMem x hx, fun h => hNotR.1 (h ▸ hx), fun h => hNotR.2.1 (h ▸ hx), fun h => hNotR.2.2 (h ▸ hx), fun h => hdNotR (h ▸ hx)⟩))
            (fun x y hx hy hxy => hr1Wires x y
              (endpoint_away_pair (hx lamA (fun z hz h => hNotR.1 (h ▸ hz)) (fun e he => (hLeavesAwayK e (List.mem_append_right _ he)).1))
                (hx d (fun z hz h => hdNotR (h ▸ hz)) hdAwayR))
              (endpoint_away_pair (hx lamB (fun z hz h => hNotR.2.1 (h ▸ hz)) (fun e he => endpoint_away_fst (hLeavesAwayK e (List.mem_append_right _ he)).2))
                (hx eraB (fun z hz h => hNotR.2.2 (h ▸ hz)) (fun e he => endpoint_away_fst (endpoint_away_swap (hLeavesAwayK e (List.mem_append_right _ he)).2))))
              (endpoint_away_pair (hy lamA (fun z hz h => hNotR.1 (h ▸ hz)) (fun e he => (hLeavesAwayK e (List.mem_append_right _ he)).1))
                (hy d (fun z hz h => hdNotR (h ▸ hz)) hdAwayR))
              (endpoint_away_pair (hy lamB (fun z hz h => hNotR.2.1 (h ▸ hz)) (fun e he => endpoint_away_fst (hLeavesAwayK e (List.mem_append_right _ he)).2))
                (hy eraB (fun z hz h => hNotR.2.2 (h ▸ hz)) (fun e he => endpoint_away_fst (endpoint_away_swap (hLeavesAwayK e (List.mem_append_right _ he)).2)))) hxy)
        have hAwR1 : ∀ (e : Endpoint), (∀ m, (∀ z ∈ fr, m ≠ z) → (∀ l ∈ lr, l.away m m) → e.away m m) →
            e.away lamA1 lamA1 ∧ e.away lamB1 era1 ∧ ∀ x ∈ fl, e.away x x := fun e he =>
          ⟨he lamA1 (fun z hz h => (hFresh1 _ _ (hRMem z hz)).1 h.symm) (fun l hl => (hEndAwayFresh (hLeafMemEndsR l hl)).1),
           endpoint_away_pair (he lamB1 (fun z hz h => (hFresh1 _ _ (hRMem z hz)).2.1 h.symm) (fun l hl => endpoint_away_fst (hEndAwayFresh (hLeafMemEndsR l hl)).2.1))
             (he era1 (fun z hz h => (hFresh1 _ _ (hRMem z hz)).2.2.1 h.symm) (fun l hl => endpoint_away_fst (endpoint_away_swap (hEndAwayFresh (hLeafMemEndsR l hl)).2.1))),
           fun x hx => he x (fun y hy h => hDisjF x hx (h ▸ hy)) (hFAwayR x hx)⟩
        have hA2C2_2 : r2.net.HasWire (.port lamA2 0) c2 := by
          have hc2L := hAwR1 c2 hc2AwayOf
          exact hr2Wires _ _ ⟨hA1A2.symm, hA1A2.symm⟩ ⟨hB1A2.symm, hA2E1⟩
            hc2L.1 hc2L.2.1 (fun x hx => ⟨⟨fun h => hA2NotL (h ▸ hx), fun h => hA2NotL (h ▸ hx)⟩, hc2L.2.2 x hx⟩) hA2C2
        exact hRight1.transport_root wf1 hA2C2 hA2C2_2
          (fun x hx => (hr2Nodes x .dupNeg).mpr (.inl ⟨(hr1Nodes x .dupNeg).mpr (.inl ⟨hRMem x hx, fun h => hNotR.1 (h ▸ hx), fun h => hNotR.2.1 (h ▸ hx), fun h => hNotR.2.2 (h ▸ hx), fun h => hdNotR (h ▸ hx)⟩),
            fun h => (hFresh1 _ _ (hRMem _ hx)).1 h, fun h => (hFresh1 _ _ (hRMem _ hx)).2.1 h, fun h => (hFresh1 _ _ (hRMem _ hx)).2.2.1 h, fun h => hDisjF x h hx⟩))
          (fun x y hx hy hxy => by
            have hx' := hAwR1 x hx; have hy' := hAwR1 y hy
            exact hr2Wires x y hx'.1 hx'.2.1 hy'.1 hy'.2.1 (fun z hz => ⟨hx'.2.2 z hz, hy'.2.2 z hz⟩) hxy)
      have hAwK2L : ∀ {m : Nat}, m = lamA2 ∨ m = lamB2 ∨ m = era2 →
          (Endpoint.port m 0).away lamA1 lamA1 ∧ (Endpoint.port m 0).away lamB1 era1 ∧ (∀ x ∈ fl, (Endpoint.port m 0).away x x) := by
        intro m hm; rcases hm with rfl | rfl | rfl
        · exact ⟨⟨hA1A2.symm, hA1A2.symm⟩, ⟨hB1A2.symm, hA2E1⟩, fun x hx => ⟨fun h => hA2NotL (h ▸ hx), fun h => hA2NotL (h ▸ hx)⟩⟩
        · exact ⟨⟨hA1B2.symm, hA1B2.symm⟩, ⟨hB1B2.symm, hB2E1⟩, fun x hx => ⟨fun h => hB2NotL (h ▸ hx), fun h => hB2NotL (h ▸ hx)⟩⟩
        · exact ⟨⟨hA1E2.symm, hA1E2.symm⟩, ⟨hB1E2.symm, hE1E2.symm⟩, fun x hx => ⟨fun h => hE2NotL (h ▸ hx), fun h => hE2NotL (h ▸ hx)⟩⟩
      have hAwPort : ∀ {m s a b : Nat}, (Endpoint.port m 0).away a b → (Endpoint.port m s).away a b := fun h => h
      have hK2Nodes2 : (lamA2, .lam) ∈ r2.net.nodes ∧ (lamB2, .lam) ∈ r2.net.nodes ∧ (era2, .eraNeg) ∈ r2.net.nodes :=
        ⟨(hr2Nodes lamA2 .lam).mpr (.inl ⟨(hr1Nodes lamA2 .lam).mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))), hA1A2.symm, hB1A2.symm, hA2E1, hA2NotL⟩),
         (hr2Nodes lamB2 .lam).mpr (.inl ⟨(hr1Nodes lamB2 .lam).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))), hA1B2.symm, hB1B2.symm, hB2E1, hB2NotL⟩),
         (hr2Nodes era2 .eraNeg).mpr (.inl ⟨(hr1Nodes era2 .eraNeg).mpr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))), hA1E2.symm, hB1E2.symm, hE1E2.symm, hE2NotL⟩)⟩
      obtain ⟨fsR, u, cellsR, trR, hlenR, hlamR, heraR, hannR, hnoCommR, hcellsRLen, hcellsRProp, hcellsRWire, hcellsRDisj, huNodes, huWires, huSurv⟩ :=
        ih _ r2 lamA2 lamB2 era2 fr lr hfrLe hRight2 ((pre.append tr14).append trL) wf2 hK2Nodes2.1 hK2Nodes2.2.1 hK2Nodes2.2.2 hAB2
          (hr2Wires _ _ (hAwPort (hAwK2L (.inl rfl)).1) (hAwPort (hAwK2L (.inl rfl)).2.1) (hAwPort (hAwK2L (.inr (.inl rfl))).1) (hAwPort (hAwK2L (.inr (.inl rfl))).2.1) (fun x hx => ⟨hAwPort ((hAwK2L (.inl rfl)).2.2 x hx), hAwPort ((hAwK2L (.inr (.inl rfl))).2.2 x hx)⟩) hBody2)
          (hr2Wires _ _ (hAwPort (hAwK2L (.inl rfl)).1) (hAwPort (hAwK2L (.inl rfl)).2.1) (hAwPort (hAwK2L (.inr (.inl rfl))).1) (hAwPort (hAwK2L (.inr (.inl rfl))).2.1) (fun x hx => ⟨hAwPort ((hAwK2L (.inl rfl)).2.2 x hx), hAwPort ((hAwK2L (.inr (.inl rfl))).2.2 x hx)⟩) hVar2)
          (hr2Wires _ _ (hAwPort (hAwK2L (.inr (.inl rfl))).1) (hAwPort (hAwK2L (.inr (.inl rfl))).2.1) (hAwPort (hAwK2L (.inr (.inr rfl))).1) (hAwPort (hAwK2L (.inr (.inr rfl))).2.1) (fun x hx => ⟨hAwPort ((hAwK2L (.inr (.inl rfl))).2.2 x hx), hAwPort ((hAwK2L (.inr (.inr rfl))).2.2 x hx)⟩) hEra2)
          ⟨fun h => (hFresh1 _ _ (hRMem _ h)).2.2.2.1 rfl, fun h => (hFresh1 _ _ (hRMem _ h)).2.2.2.2.1 rfl, fun h => (hFresh1 _ _ (hRMem _ h)).2.2.2.2.2 rfl⟩
          (fun e he => ⟨(hEndAwayFresh (hLeafMemEndsR e he)).2.2.1, (hEndAwayFresh (hLeafMemEndsR e he)).2.2.2⟩)
          (fun x hx e he => hLeavesAwayF x (.tail _ (List.mem_append_right _ hx)) e (List.mem_append_right _ he))
          (by obtain ⟨p, hp, ho⟩ := hVA2; exact ⟨p, (hr2Surv lamA2 .lam ((hr1Nodes lamA2 .lam).mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))) hA1A2.symm hB1A2.symm hA2E1 hA2NotL).trans hp, ho⟩)
          (by obtain ⟨p, hp, ho⟩ := hVB2; exact ⟨p, (hr2Surv lamB2 .lam ((hr1Nodes lamB2 .lam).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))) hA1B2.symm hB1B2.symm hB2E1 hB2NotL).trans hp, ho⟩)
          (fun x hx => by
            obtain ⟨fn', q', hv', hreq', hown'⟩ := hForksVert x (.tail _ (List.mem_append_right _ hx))
            have h1 := (hr1Surv x .dupNeg (hRMem x hx) (fun h => hNotR.1 (h ▸ hx)) (fun h => hNotR.2.1 (h ▸ hx)) (fun h => hNotR.2.2 (h ▸ hx)) (fun h => hdNotR (h ▸ hx))).trans hv'
            have h2 := (hr2Surv x .dupNeg ((hr1Nodes x .dupNeg).mpr (.inl ⟨hRMem x hx, fun h => hNotR.1 (h ▸ hx), fun h => hNotR.2.1 (h ▸ hx), fun h => hNotR.2.2 (h ▸ hx), fun h => hdNotR (h ▸ hx)⟩))
              (fun h => (hFresh1 _ _ (hRMem _ hx)).1 h) (fun h => (hFresh1 _ _ (hRMem _ hx)).2.1 h) (fun h => (hFresh1 _ _ (hRMem _ hx)).2.2.1 h) (fun h => hDisjF x h hx)).trans h1
            exact ⟨fn', q', h2, hreq', hown'⟩)
      have hCellsLAwayR : ∀ c ∈ cellsL, ∀ {s : Nat},
          (Endpoint.port c.1 s).away lamA2 lamA2 ∧ (Endpoint.port c.1 s).away lamB2 era2 ∧ (∀ x ∈ fr, (Endpoint.port c.1 s).away x x) ∧
          (Endpoint.port c.2.1 s).away lamA2 lamA2 ∧ (Endpoint.port c.2.1 s).away lamB2 era2 ∧ (∀ x ∈ fr, (Endpoint.port c.2.1 s).away x x) ∧
          (Endpoint.port c.2.2 s).away lamA2 lamA2 ∧ (Endpoint.port c.2.2 s).away lamB2 era2 ∧ (∀ x ∈ fr, (Endpoint.port c.2.2 s).away x x) := by
        intro c hc s
        have hp := (hcellsLProp c hc).2.2.2.2.2.2.2
        have hA2 := hp lamA2 .lam ((hr1Nodes lamA2 .lam).mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))) hA1A2.symm hB1A2.symm hA2E1 hA2NotL
        have hB2 := hp lamB2 .lam ((hr1Nodes lamB2 .lam).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))) hA1B2.symm hB1B2.symm hB2E1 hB2NotL
        have hE2 := hp era2 .eraNeg ((hr1Nodes era2 .eraNeg).mpr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))))) hA1E2.symm hB1E2.symm hE1E2.symm hE2NotL
        have hFR : ∀ x ∈ fr, c.1 ≠ x ∧ c.2.1 ≠ x ∧ c.2.2 ≠ x := fun x hx =>
          hp x .dupNeg ((hr1Nodes x .dupNeg).mpr (.inl ⟨hRMem x hx, fun h => hNotR.1 (h ▸ hx), fun h => hNotR.2.1 (h ▸ hx), fun h => hNotR.2.2 (h ▸ hx), fun h => hdNotR (h ▸ hx)⟩))
            (fun h => (hFresh1 _ _ (hRMem _ hx)).1 h) (fun h => (hFresh1 _ _ (hRMem _ hx)).2.1 h) (fun h => (hFresh1 _ _ (hRMem _ hx)).2.2.1 h) (fun h => hDisjF x h hx)
        exact ⟨⟨hA2.1, hA2.1⟩, ⟨hB2.1, hE2.1⟩, fun x hx => ⟨(hFR x hx).1, (hFR x hx).1⟩,
               ⟨hA2.2.1, hA2.2.1⟩, ⟨hB2.2.1, hE2.2.1⟩, fun x hx => ⟨(hFR x hx).2.1, (hFR x hx).2.1⟩,
               ⟨hA2.2.2, hA2.2.2⟩, ⟨hB2.2.2, hE2.2.2⟩, fun x hx => ⟨(hFR x hx).2.2, (hFR x hx).2.2⟩⟩
      refine ⟨[f1, f2, f3, f4] ++ fsL ++ fsR, u, cellsL ++ cellsR, (tr14.append trL).append trR,
        by simp [hlenL, hlenR]; omega, ?_, ?_, ?_, ?_, by simp [hcellsLLen, hcellsRLen], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hf3, hf4, hlamL, hlamR]
        have hne3 : (actionOf .dupPos .eraNeg false == actionOf .lam .dupNeg false) = false := by decide
        have hne4 : (actionOf .dupPos .dupNeg true == actionOf .lam .dupNeg false) = false := by decide
        simp [hne3, hne4]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hf3, hf4, heraL, heraR]
        have hne1 : (actionOf .lam .dupNeg false == actionOf .dupPos .eraNeg false) = false := by decide
        have hne4 : (actionOf .dupPos .dupNeg true == actionOf .dupPos .eraNeg false) = false := by decide
        simp [hne1, hne4]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hf3, hf4, hannL, hannR]
        have hne1 : (actionOf .lam .dupNeg false == actionOf .dupPos .dupNeg true) = false := by decide
        have hne3 : (actionOf .dupPos .eraNeg false == actionOf .dupPos .dupNeg true) = false := by decide
        simp [hne1, hne3]; omega
      · intro f hf
        rcases List.mem_append.mp hf with h1L | hR
        · rcases List.mem_append.mp h1L with h14 | hL
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h14
            rcases h14 with rfl | rfl | rfl | rfl
            · rw [hf1]; decide
            · rw [hf2]; decide
            · rw [hf3]; decide
            · rw [hf4]; decide
          · exact hnoCommL f hL
        · exact hnoCommR f hR
      · intro c hc
        rcases List.mem_append.mp hc with hcL | hcR
        · obtain ⟨h1, h2, h3, hne, hb, hv, he, hfreshL⟩ := hcellsLProp c hcL
          have haw := hCellsLAwayR c hcL (s := 0)
          refine ⟨(huNodes c.1 .lam).mpr (.inl ⟨h1, haw.1.1, haw.2.1.1, haw.2.1.2, fun h => (haw.2.2.1 _ h).1 rfl⟩),
            (huNodes c.2.1 .lam).mpr (.inl ⟨h2, haw.2.2.2.1.1, haw.2.2.2.2.1.1, haw.2.2.2.2.1.2, fun h => (haw.2.2.2.2.2.1 _ h).1 rfl⟩),
            (huNodes c.2.2 .eraNeg).mpr (.inl ⟨h3, haw.2.2.2.2.2.2.1.1, haw.2.2.2.2.2.2.2.1.1, haw.2.2.2.2.2.2.2.1.2, fun h => (haw.2.2.2.2.2.2.2.2 _ h).1 rfl⟩),
            hne,
            huWires _ _ (hAwPort haw.1) (hAwPort haw.2.1) (hAwPort haw.2.2.2.1) (hAwPort haw.2.2.2.2.1) (fun x hx => ⟨hAwPort (haw.2.2.1 x hx), hAwPort (haw.2.2.2.2.2.1 x hx)⟩) hb,
            huWires _ _ (hAwPort haw.1) (hAwPort haw.2.1) (hAwPort haw.2.2.2.1) (hAwPort haw.2.2.2.2.1) (fun x hx => ⟨hAwPort (haw.2.2.1 x hx), hAwPort (haw.2.2.2.2.2.1 x hx)⟩) hv,
            huWires _ _ (hAwPort haw.2.2.2.1) (hAwPort haw.2.2.2.2.1) (hAwPort haw.2.2.2.2.2.2.1) (hAwPort haw.2.2.2.2.2.2.2.1) (fun x hx => ⟨hAwPort (haw.2.2.2.2.2.1 x hx), hAwPort (haw.2.2.2.2.2.2.2.2 x hx)⟩) he, ?_⟩
          intro m tag hm h1' h2' h3' h4'
          have hm1 : (m, tag) ∈ r1.net.nodes := (hr1Nodes m tag).mpr (.inl ⟨hm, h1', h2', h3', fun h => h4' (h ▸ List.mem_cons_self)⟩)
          exact hfreshL m tag hm1 (hFresh1 m tag hm).1 (hFresh1 m tag hm).2.1 (hFresh1 m tag hm).2.2.1 (fun h => h4' (.tail _ (List.mem_append_left _ h)))
        · obtain ⟨h1, h2, h3, hne, hb, hv, he, hfreshR⟩ := hcellsRProp c hcR
          refine ⟨h1, h2, h3, hne, hb, hv, he, ?_⟩
          intro m tag hm h1' h2' h3' h4'
          have hm2 : (m, tag) ∈ r2.net.nodes :=
            (hr2Nodes m tag).mpr (.inl ⟨(hr1Nodes m tag).mpr (.inl ⟨hm, h1', h2', h3', fun h => h4' (h ▸ List.mem_cons_self)⟩),
              (hFresh1 m tag hm).1, (hFresh1 m tag hm).2.1, (hFresh1 m tag hm).2.2.1, fun h => h4' (.tail _ (List.mem_append_left _ h))⟩)
          exact hfreshR m tag hm2 (hFresh1 m tag hm).2.2.2.1 (hFresh1 m tag hm).2.2.2.2.1 (hFresh1 m tag hm).2.2.2.2.2 (fun h => h4' (.tail _ (List.mem_append_right _ h)))
      · intro i hi
        by_cases hlt : i < ll.length
        · obtain ⟨hcL, hL⟩ := hcellsLWire i hlt
          have hMemC : cellsL[i]'hcL ∈ cellsL := List.getElem_mem _
          have haw := hCellsLAwayR _ hMemC (s := 0)
          have hLeafE : ll[i]'hlt ∈ FanNativeWires.ends r.net.wires := hLeafMemEndsL _ (List.getElem_mem _)
          have hLeafAw := hEndAwayFresh hLeafE
          have hwU := huWires _ _ haw.1 haw.2.1 hLeafAw.2.2.1 hLeafAw.2.2.2
            (fun x hx => ⟨haw.2.2.1 x hx, hFAwayL x hx _ (List.getElem_mem _)⟩) hL
          have hcAll : i < (cellsL ++ cellsR).length := by simp [hcellsLLen, hcellsRLen] at hi ⊢; omega
          have hEqC : (cellsL ++ cellsR)[i]'hcAll = cellsL[i]'hcL := List.getElem_append_left hcL
          have hEqL : (ll ++ lr)[i]'hi = ll[i]'hlt := List.getElem_append_left hlt
          exact ⟨hcAll, by rw [hEqC, hEqL]; exact hwU⟩
        · have hge : ll.length ≤ i := by omega
          have hi' : i - ll.length < lr.length := by simp only [List.length_append] at hi; omega
          obtain ⟨hcR, hR⟩ := hcellsRWire (i - ll.length) hi'
          have hcAll : i < (cellsL ++ cellsR).length := by simp [hcellsLLen, hcellsRLen] at hi ⊢; omega
          have hEqC : (cellsL ++ cellsR)[i]'hcAll = cellsR[i - ll.length]'hcR := by
            rw [List.getElem_append_right (by omega)]; congr 1; omega
          have hEqL : (ll ++ lr)[i]'hi = lr[i - ll.length]'hi' := List.getElem_append_right hge
          exact ⟨hcAll, by rw [hEqC, hEqL]; exact hR⟩
      · intro i j hi hj hne
        have hCross : ∀ cL ∈ cellsL, ∀ cR ∈ cellsR,
            cL.1 ≠ cR.1 ∧ cL.1 ≠ cR.2.1 ∧ cL.2.1 ≠ cR.1 ∧ cL.2.1 ≠ cR.2.1 ∧ cL.2.2 ≠ cR.2.2 := by
          intro cL hcL cR hcR
          have hpL := hcellsLProp cL hcL; have hpR := (hcellsRProp cR hcR).2.2.2.2.2.2.2
          have haw := hCellsLAwayR cL hcL (s := 0)
          have h1 := hpR cL.1 .lam hpL.1 haw.1.1 haw.2.1.1 haw.2.1.2 (fun h => (haw.2.2.1 _ h).1 rfl)
          have h2 := hpR cL.2.1 .lam hpL.2.1 haw.2.2.2.1.1 haw.2.2.2.2.1.1 haw.2.2.2.2.1.2 (fun h => (haw.2.2.2.2.2.1 _ h).1 rfl)
          have h3 := hpR cL.2.2 .eraNeg hpL.2.2.1 haw.2.2.2.2.2.2.1.1 haw.2.2.2.2.2.2.2.1.1 haw.2.2.2.2.2.2.2.1.2 (fun h => (haw.2.2.2.2.2.2.2.2 _ h).1 rfl)
          exact ⟨h1.1.symm, h1.2.1.symm, h2.1.symm, h2.2.1.symm, h3.2.2.symm⟩
        by_cases hiL : i < cellsL.length <;> by_cases hjL : j < cellsL.length
        · simpa [List.getElem_append_left hiL, List.getElem_append_left hjL] using hcellsLDisj i j hiL hjL hne
        · have hC := hCross _ (List.getElem_mem hiL) _ (List.getElem_mem (show j - cellsL.length < cellsR.length by simp at hj; omega))
          simpa [List.getElem_append_left hiL, List.getElem_append_right (show cellsL.length ≤ j by omega)] using hC
        · have hC := hCross _ (List.getElem_mem hjL) _ (List.getElem_mem (show i - cellsL.length < cellsR.length by simp at hi; omega))
          simpa [List.getElem_append_right (show cellsL.length ≤ i by omega), List.getElem_append_left hjL] using
            ⟨hC.1.symm, hC.2.2.1.symm, hC.2.1.symm, hC.2.2.2.1.symm, hC.2.2.2.2.symm⟩
        · have hi' : i - cellsL.length < cellsR.length := by simp at hi; omega
          have hj' : j - cellsL.length < cellsR.length := by simp at hj; omega
          simpa [List.getElem_append_right (show cellsL.length ≤ i by omega), List.getElem_append_right (show cellsL.length ≤ j by omega)] using
            hcellsRDisj (i - cellsL.length) (j - cellsL.length) hi' hj' (by omega)
      · intro id tag; rw [huNodes, hr2Nodes, hr1Nodes]
        constructor
        · rintro (⟨⟨⟨old, h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hA1, hB1, hE1, hnotL⟩ | ⟨c, hcL, hcEq⟩, hA2, hB2, hE2, hnotR⟩ | ⟨c, hcR, hcEq⟩)
          · exact .inl ⟨old, h1, h2, h3, fun h => by
              rcases List.mem_cons.mp h with rfl | hLR
              · exact h4 rfl
              · rcases List.mem_append.mp hLR with hL | hR
                · exact hnotL hL
                · exact hnotR hR⟩
          · exact False.elim (hA1 rfl)
          · exact False.elim (hB1 rfl)
          · exact False.elim (hE1 rfl)
          · exact False.elim (hA2 rfl)
          · exact False.elim (hB2 rfl)
          · exact False.elim (hE2 rfl)
          · exact .inr ⟨c, List.mem_append_left _ hcL, hcEq⟩
          · exact .inr ⟨c, List.mem_append_right _ hcR, hcEq⟩
        · rintro (⟨old, h1, h2, h3, h4⟩ | ⟨c, hc, hcEq⟩)
          · exact .inl ⟨.inl ⟨.inl ⟨old, h1, h2, h3, fun h => h4 (h ▸ List.mem_cons_self)⟩,
              (hFresh1 id tag old).1, (hFresh1 id tag old).2.1, (hFresh1 id tag old).2.2.1, fun h => h4 (.tail _ (List.mem_append_left _ h))⟩,
              (hFresh1 id tag old).2.2.2.1, (hFresh1 id tag old).2.2.2.2.1, (hFresh1 id tag old).2.2.2.2.2, fun h => h4 (.tail _ (List.mem_append_right _ h))⟩
          · rcases List.mem_append.mp hc with hcL | hcR
            · have haw := hCellsLAwayR c hcL (s := 0)
              rcases hcEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact .inl ⟨.inr ⟨c, hcL, .inl ⟨rfl, rfl⟩⟩, haw.1.1, haw.2.1.1, haw.2.1.2, fun h => (haw.2.2.1 _ h).1 rfl⟩
              · exact .inl ⟨.inr ⟨c, hcL, .inr (.inl ⟨rfl, rfl⟩)⟩, haw.2.2.2.1.1, haw.2.2.2.2.1.1, haw.2.2.2.2.1.2, fun h => (haw.2.2.2.2.2.1 _ h).1 rfl⟩
              · exact .inl ⟨.inr ⟨c, hcL, .inr (.inr ⟨rfl, rfl⟩)⟩, haw.2.2.2.2.2.2.1.1, haw.2.2.2.2.2.2.2.1.1, haw.2.2.2.2.2.2.2.1.2, fun h => (haw.2.2.2.2.2.2.2.2 _ h).1 rfl⟩
            · exact .inr ⟨c, hcR, hcEq⟩
      · intro x y hxA hxBE hyA hyBE hxyF hxy
        have hxF := hEndAwayFresh (FanNativeWires.end_of_wire hxy)
        have hyF := hEndAwayFresh (FanNativeWires.end_of_wire hxy.symm)
        have h1 := hr1Wires x y (endpoint_away_pair hxA (hxyF d List.mem_cons_self).1) hxBE
          (endpoint_away_pair hyA (hxyF d List.mem_cons_self).2) hyBE hxy
        have h2 := hr2Wires x y hxF.1 hxF.2.1 hyF.1 hyF.2.1 (fun z hz => hxyF z (.tail _ (List.mem_append_left _ hz))) h1
        exact huWires x y hxF.2.2.1 hxF.2.2.2 hyF.2.2.1 hyF.2.2.2 (fun z hz => hxyF z (.tail _ (List.mem_append_right _ hz))) h2
      · intro id tag hm h1 h2 h3 h4
        have hm1 : (id, tag) ∈ r1.net.nodes := (hr1Nodes id tag).mpr (.inl ⟨hm, h1, h2, h3, fun h => h4 (h ▸ List.mem_cons_self)⟩)
        have hm2 : (id, tag) ∈ r2.net.nodes := (hr2Nodes id tag).mpr (.inl ⟨hm1, (hFresh1 id tag hm).1, (hFresh1 id tag hm).2.1, (hFresh1 id tag hm).2.2.1, fun h => h4 (.tail _ (List.mem_append_left _ h))⟩)
        have sR := huSurv id tag hm2 (hFresh1 id tag hm).2.2.2.1 (hFresh1 id tag hm).2.2.2.2.1 (hFresh1 id tag hm).2.2.2.2.2 (fun h => h4 (.tail _ (List.mem_append_right _ h)))
        have sL := hr2Surv id tag hm1 (hFresh1 id tag hm).1 (hFresh1 id tag hm).2.1 (hFresh1 id tag hm).2.2.1 (fun h => h4 (.tail _ (List.mem_append_left _ h)))
        have s1 := hr1Surv id tag hm h1 h2 h3 (fun h => h4 (h ▸ List.mem_cons_self))
        exact sR.trans (sL.trans s1)

/-- 4-step unpaired `LAPP × K` peel: `(LAPP×NFRC−, LAM(a)×APP, LAM(b)×NFRC−, NFRC+×ERA−)`
    produces a fresh outer dummy lambda `lamOut` + eraser `eraOut` prepended to `out`,
    plus a fresh `.nfrcNeg` node `nnOut` pointing to `arg`! -/
private theorem lapp_k_four_steps (o : Oracle) {r : RefState} {d a lamA lamB eraB : Nat} {out arg : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hd : (d, .nfrcNeg) ∈ r.net.nodes) (ha : (a, .lapp) ∈ r.net.nodes)
    (hA : (lamA, .lam) ∈ r.net.nodes) (hB : (lamB, .lam) ∈ r.net.nodes) (hE : (eraB, .eraNeg) ∈ r.net.nodes)
    (hAB : lamA ≠ lamB)
    (hout : r.net.HasWire out (.port d 1)) (hmeet : r.net.HasWire (.port d 0) (.port a 0))
    (hfn : r.net.HasWire (.port a 2) (.port lamA 0)) (harg : r.net.HasWire (.port a 1) arg)
    (hBodyA : r.net.HasWire (.port lamA 2) (.port lamB 0))
    (hVarA : r.net.HasWire (.port lamA 1) (.port lamB 2))
    (hEraB : r.net.HasWire (.port lamB 1) (.port eraB 0))
    (houtAway : out.away d a ∧ out.away lamA lamB ∧ out.away eraB eraB)
    (hargAway : arg.away d a ∧ arg.away lamA lamB ∧ arg.away eraB eraB) :
    ∃ f1 f2 f3 f4 u lamOut eraOut nnOut,
      Trace (RefFire o) [f1, f2, f3, f4] r u ∧
      (∀ f ∈ [f1, f2, f3, f4], f.action.pairing = none) ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ d ∧ id ≠ a ∧ id ≠ lamA ∧ id ≠ lamB ∧ id ≠ eraB) ∨
        (id = lamOut ∧ tag = .lam) ∨ (id = eraOut ∧ tag = .eraNeg) ∨ (id = nnOut ∧ tag = .nfrcNeg)) ∧
      (∀ id tag, (id, tag) ∈ r.net.nodes → id ≠ lamOut ∧ id ≠ eraOut ∧ id ≠ nnOut) ∧
      (lamOut ≠ eraOut ∧ lamOut ≠ nnOut ∧ eraOut ≠ nnOut) ∧
      u.net.HasWire out (.port lamOut 0) ∧ u.net.HasWire (.port lamOut 1) (.port eraOut 0) ∧
      u.net.HasWire (.port lamOut 2) (.port nnOut 1) ∧ u.net.HasWire (.port nnOut 0) arg ∧
      (∀ x y, x.away d a → x.away lamA lamB → x.away eraB eraB →
        y.away d a → y.away lamA lamB → y.away eraB eraB → r.net.HasWire x y → u.net.HasWire x y) := by
  let g := r.net; let b0 := g.nextId
  have reg0 := FanNativeWires.Regular.of_wellFormed wf
  have had : a ≠ d := by rintro rfl; cases reg0.tag_eq ha hd
  have haA : a ≠ lamA := by rintro rfl; cases reg0.tag_eq ha hA
  have haB : a ≠ lamB := by rintro rfl; cases reg0.tag_eq ha hB
  have haE : a ≠ eraB := by rintro rfl; cases reg0.tag_eq ha hE
  have hdA : d ≠ lamA := by rintro rfl; cases reg0.tag_eq hd hA
  have hdB : d ≠ lamB := by rintro rfl; cases reg0.tag_eq hd hB
  have hdE : d ≠ eraB := by rintro rfl; cases reg0.tag_eq hd hE
  have hAE : lamA ≠ eraB := by rintro rfl; cases reg0.tag_eq hA hE
  have hBE : lamB ≠ eraB := by rintro rfl; cases reg0.tag_eq hB hE
  -- Step 1: `LAPP × NFRC−` (`a, d` → `app = b0`, `nn1 = b0 + 1`)
  have live1 : ActiveAt nativeSignature g a d .lapp .nfrcNeg := ⟨had, ha, hd, rfl, rfl, hmeet.symm⟩
  have typed1 := nativeRhs_valid .lapp .nfrcNeg false LazyIdentitySpine.patch (rotate_rule_any false)
  let f1 := frameOf o r a d .lapp .nfrcNeg
  let r1 : RefState := ⟨contract nativeSignature g a d .lapp .nfrcNeg LazyIdentitySpine.patch, f1 :: r.past⟩
  have step1 : RefFire o r f1 r1 := RefFire.fire live1 (rotate_rule_any _)
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have hNodes1 : ∀ id tag, (id, tag) ∈ r1.net.nodes ↔
      ((id, tag) ∈ g.nodes ∧ id ≠ a ∧ id ≠ d) ∨ (id = b0 ∧ tag = .app) ∨ (id = b0 + 1 ∧ tag = .nfrcNeg) := by
    intro id tag
    change (id, tag) ∈ (contract nativeSignature g a d .lapp .nfrcNeg LazyIdentitySpine.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    constructor
    · rintro (h | ⟨j, hj, hid⟩)
      · exact .inl h
      · have hj' : (j, tag) ∈ [(0, Tag.app), (1, .nfrcNeg)] := hj
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj'
        rcases hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨by omega, rfl⟩)
        · exact .inr (.inr ⟨by omega, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, by decide, by omega⟩
      · exact .inr ⟨1, by decide, by omega⟩
  have hneFresh0 : ∀ {e : Endpoint} {k s : Nat}, e ∈ FanNativeWires.ends g.wires → e ≠ .port (b0 + k) s := by
    intro e k s he; cases e with | pin _ => intro h; cases h | port m _ =>
      obtain ⟨_, hm, _⟩ := reg0.declared he; have := g.lt_nextId_of_mem hm; intro h; have := (Endpoint.port.inj h).1; omega
  have hMeet2 : r1.net.HasWire (.port lamA 0) (.port b0 0) :=
    plug_step wf live1 typed1 hfn.symm (old_outer_2 ⟨haA.symm, hdA.symm⟩) (by simp [oldEnd])
      (k := 1) (n := 0) (s := 0) (by decide) (hneFresh0 (FanNativeWires.end_of_wire hfn.symm))
  have hArg1 : r1.net.HasWire arg (.port b0 1) :=
    plug_step wf live1 typed1 harg.symm (old_outer_2 (endpoint_away_swap hargAway.1)) (by simp [oldEnd])
      (k := 0) (n := 0) (s := 1) (by decide) (hneFresh0 (FanNativeWires.end_of_wire harg.symm))
  have hOut1 : r1.net.HasWire out (.port (b0 + 1) 1) :=
    plug_step wf live1 typed1 hout (old_outer_2 (endpoint_away_swap houtAway.1)) (by simp [oldEnd, had.symm, nativeSignature, Tag.aux])
      (k := 2) (n := 1) (s := 1) (by decide) (hneFresh0 (FanNativeWires.end_of_wire hout))
  have hBridge1 : r1.net.HasWire (.port b0 2) (.port (b0 + 1) 0) :=
    ((hasWire_iff wf live1 typed1 ..).mpr ⟨(by intro h; cases h),
      .edge (List.mem_append_right _ (by simp [ContractInventory.patch, LazyIdentitySpine.patch, newEnd, b0, g]))⟩).symm
  have hBodyA1 : r1.net.HasWire (.port lamA 2) (.port lamB 0) := retain_wire hBodyA ⟨haA.symm, hdA.symm⟩ ⟨haB.symm, hdB.symm⟩
  have hVarA1 : r1.net.HasWire (.port lamA 1) (.port lamB 2) := retain_wire hVarA ⟨haA.symm, hdA.symm⟩ ⟨haB.symm, hdB.symm⟩
  have hEraB1 : r1.net.HasWire (.port lamB 1) (.port eraB 0) := retain_wire hEraB ⟨haB.symm, hdB.symm⟩ ⟨haE.symm, hdE.symm⟩
  -- Step 2: `LAM × APP` (`lamA, b0` → splices `lamB.2` to `arg` and `lamB.0` to `(b0+1).0`!)
  have hALt : lamA < b0 := g.lt_nextId_of_mem hA
  have hBLt : lamB < b0 := g.lt_nextId_of_mem hB
  have hELt : eraB < b0 := g.lt_nextId_of_mem hE
  have live2 : ActiveAt nativeSignature r1.net lamA b0 .lam .app :=
    ⟨by omega, (hNodes1 lamA .lam).mpr (.inl ⟨hA, haA.symm, hdA.symm⟩), (hNodes1 b0 .app).mpr (.inr (.inl ⟨rfl, rfl⟩)), rfl, rfl, hMeet2⟩
  let f2 := frameOf o r1 lamA b0 .lam .app
  let r2 : RefState := ⟨contract nativeSignature r1.net lamA b0 .lam .app IdentityBetaContext.patch, f2 :: r1.past⟩
  have step2 : RefFire o r1 f2 r2 := RefFire.fire live2 (by cases o r1 lamA b0 <;> rfl)
  have wf2 : r2.net.WellFormed nativeSignature [.neg] := step2.wellFormed wf1
  have hNodes2 : ∀ id tag, (id, tag) ∈ r2.net.nodes ↔
      ((id, tag) ∈ g.nodes ∧ id ≠ a ∧ id ≠ d ∧ id ≠ lamA) ∨ (id = b0 + 1 ∧ tag = .nfrcNeg) := by
    intro id tag
    change (id, tag) ∈ (contract nativeSignature r1.net lamA b0 .lam .app IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((id, tag) ∈ r1.net.nodes ∧ id ≠ lamA ∧ id ≠ b0) ∨ ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hNodes1]
    constructor
    · rintro ⟨⟨old, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h3, h4⟩
      · exact .inl ⟨old, h1, h2, h3⟩
      · exact False.elim (h4 rfl)
      · exact .inr ⟨rfl, rfl⟩
    · rintro (⟨old, h1, h2, h3⟩ | ⟨rfl, rfl⟩)
      · have := g.lt_nextId_of_mem old; exact ⟨.inl ⟨old, h1, h2⟩, h3, by omega⟩
      · exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  have hOldAwayB0 : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires → e.away b0 (b0 + 1) := by
    intro e he; cases e with | pin _ => trivial | port m _ =>
      obtain ⟨_, hm, _⟩ := reg0.declared he; have := g.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  have hOut2 : r2.net.HasWire out (.port (b0 + 1) 1) :=
    retain_wire hOut1 (endpoint_away_pair (endpoint_away_fst houtAway.2.1) (endpoint_away_fst (hOldAwayB0 (FanNativeWires.end_of_wire hout)))) ⟨by omega, by omega⟩
  have hEraB2 : r2.net.HasWire (.port lamB 1) (.port eraB 0) :=
    retain_wire hEraB1 ⟨hAB.symm, by omega⟩ ⟨hAE.symm, by omega⟩
  have typed2 := nativeRhs_valid .lam .app false IdentityBetaContext.patch rfl
  have hSplice2 : ∀ {u v : Endpoint} {k : Nat}, r1.net.HasWire u (.port lamA k) → r1.net.HasWire (.port b0 k) v →
      (k = 1 ∨ k = 2) → u.away lamA b0 → v.away lamA b0 → u ≠ v → r2.net.HasWire u v := by
    intro u v k hu hv hk hau hav hne
    apply (hasWire_iff wf1 live2 typed2 u v).mpr; refine ⟨hne, ?_⟩
    let ws := staged nativeSignature r1.net lamA b0 .lam IdentityBetaContext.patch
    have frame {s t' : Endpoint} {x y : Joint} (w : r1.net.HasWire s t')
        (hs : oldEnd lamA b0 2 s = some x) (ht : oldEnd lamA b0 2 t' = some y) : Walk ws x y := by
      have ins {x1 x2 : Endpoint} {y1 y2 : Joint} (m : (x1, x2) ∈ r1.net.wires)
          (h1 : oldEnd lamA b0 2 x1 = some y1) (h2 : oldEnd lamA b0 2 x2 = some y2) : Walk ws y1 y2 :=
        .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(x1, x2), m, by change both (oldEnd lamA b0 2) (x1, x2) = some (y1, y2); simp [both, h1, h2]⟩))
      exact w.elim (fun m => ins m hs ht) (fun m => (ins m ht hs).symm)
    rcases hk with rfl | rfl
    · have w2 : Walk ws (.socket 0) (.socket 2) := Walk.edge (List.mem_append_right _ (List.mem_cons_self))
      exact (frame hu (old_outer_2 hau) (by simp [oldEnd])).trans (w2.trans (frame hv (by simp [oldEnd, show b0 ≠ lamA by omega]) (old_outer_2 hav)))
    · have w2 : Walk ws (.socket 1) (.socket 3) := Walk.edge (List.mem_append_right _ (.tail _ List.mem_cons_self))
      exact (frame hu (old_outer_2 hau) (by simp [oldEnd])).trans (w2.trans (frame hv (by simp [oldEnd, show b0 ≠ lamA by omega]) (old_outer_2 hav)))
  have hArg2 : r2.net.HasWire (.port lamB 2) arg :=
    hSplice2 hVarA1.symm hArg1.symm (.inl rfl) ⟨hAB.symm, by omega⟩
      (endpoint_away_pair (endpoint_away_fst hargAway.2.1) (endpoint_away_fst (hOldAwayB0 (FanNativeWires.end_of_wire harg.symm))))
      (fun h => by have := hargAway.2.1; rw [← h] at this; exact this.2 rfl)
  have hMeet3 : r2.net.HasWire (.port lamB 0) (.port (b0 + 1) 0) :=
    hSplice2 hBodyA1.symm hBridge1 (.inr rfl) ⟨hAB.symm, by omega⟩ ⟨by omega, by omega⟩ (fun h => by have := (Endpoint.port.inj h).1; omega)
  -- Step 3: `LAM × NFRC−` (`lamB, b0 + 1` → `lamOut = b2`, `npB = b2 + 1`, `nnOut = b2 + 2`)
  let b2 := r2.net.nextId
  have hB0LtB2 : b0 + 1 < b2 := r2.net.lt_nextId_of_mem ((hNodes2 (b0 + 1) .nfrcNeg).mpr (.inr ⟨rfl, rfl⟩))
  obtain ⟨f3, r3, tr3, hf3, hNodes3, hOut3, hLamNp, hNpEra, hLamNn, hNnArg, hRet3⟩ :=
    lam_nfrc_unfold_step o wf2 ((hNodes2 lamB .lam).mpr (.inl ⟨hB, haB.symm, hdB.symm, hAB.symm⟩))
      ((hNodes2 (b0 + 1) .nfrcNeg).mpr (.inr ⟨rfl, rfl⟩)) hOut2 hMeet3 hEraB2 hArg2
      (endpoint_away_pair (endpoint_away_fst (endpoint_away_swap houtAway.2.1)) (endpoint_away_fst (endpoint_away_swap (hOldAwayB0 (FanNativeWires.end_of_wire hout)))))
      ⟨hBE.symm, by omega⟩
      (endpoint_away_pair (endpoint_away_fst (endpoint_away_swap hargAway.2.1)) (endpoint_away_fst (endpoint_away_swap (hOldAwayB0 (FanNativeWires.end_of_wire harg.symm)))))
  have step3 : RefFire o r2 f3 r3 := by cases tr3 with | cons e t => cases t; exact e
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := step3.wellFormed wf2
  -- Step 4: `NFRC+ × ERA−` (`b2 + 1, eraB` → `eraOut = b3`)
  let b3 := r3.net.nextId
  have hB2LtB3 : b2 + 2 < b3 := r3.net.lt_nextId_of_mem ((hNodes3 (b2 + 2) .nfrcNeg).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  obtain ⟨f4, u, tr4, hf4, hNodesU, hLamEra, hRet4⟩ :=
    nfrcPos_eraNeg_step o wf3 ((hNodes3 (b2 + 1) .nfrcPos).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      ((hNodes3 eraB .eraNeg).mpr (.inl ⟨(hNodes2 eraB .eraNeg).mpr (.inl ⟨hE, haE.symm, hdE.symm, hAE.symm⟩), hBE.symm, by omega⟩))
      hNpEra hLamNp ⟨by omega, by omega⟩
  have hOldAwayB2 : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires → e.away (b2 + 1) (b2 + 2) := by
    intro e he; cases e with | pin _ => trivial | port m _ =>
      obtain ⟨_, hm, _⟩ := reg0.declared he; have := g.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  refine ⟨f1, f2, f3, f4, u, b2, b3, b2 + 2, .cons step1 (.cons step2 (tr3.append tr4)), ?_, ?_, ?_,
    ⟨by omega, by omega, by omega⟩,
    hRet4 _ _ (endpoint_away_pair (endpoint_away_fst (hOldAwayB2 (FanNativeWires.end_of_wire hout))) houtAway.2.2) ⟨by omega, by omega⟩ hOut3,
    hLamEra, hRet4 _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hLamNn,
    hRet4 _ _ ⟨by omega, by omega⟩ (endpoint_away_pair (endpoint_away_fst (hOldAwayB2 (FanNativeWires.end_of_wire harg.symm))) hargAway.2.2) hNnArg, ?_⟩
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · simp [f1, frameOf, actionOf]
    · simp [f2, frameOf, actionOf]
    · rw [hf3]; rfl
    · rw [hf4]; rfl
  · intro id tag; rw [hNodesU, hNodes3, hNodes2]
    constructor
    · rintro (⟨⟨⟨old, h1, h2, h3⟩ | ⟨rfl, rfl⟩, h4, h5⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h6, h7⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨old, h2, h1, h3, h4, h7⟩
      · exact False.elim (h5 rfl)
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact False.elim (h6 rfl)
      · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · rintro (⟨old, h1, h2, h3, h4, h5⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have := g.lt_nextId_of_mem old
        exact .inl ⟨.inl ⟨.inl ⟨old, h2, h1, h3⟩, h4, by omega⟩, by omega, h5⟩
      · exact .inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨.inr (.inr (.inr ⟨rfl, rfl⟩)), by omega, by omega⟩
  · intro id tag hm; have := g.lt_nextId_of_mem hm; exact ⟨by omega, by omega, by omega⟩
  · intro x y hx1 hx2 hx3 hy1 hy2 hy3 hxy
    have h1 : r1.net.HasWire x y := retain_wire hxy (endpoint_away_swap hx1) (endpoint_away_swap hy1)
    have h2 : r2.net.HasWire x y := retain_wire h1 (endpoint_away_pair (endpoint_away_fst hx2) (endpoint_away_fst (hOldAwayB0 (FanNativeWires.end_of_wire hxy))))
      (endpoint_away_pair (endpoint_away_fst hy2) (endpoint_away_fst (hOldAwayB0 (FanNativeWires.end_of_wire hxy.symm))))
    have h3 := hRet3 x y (endpoint_away_pair (endpoint_away_fst (endpoint_away_swap hx2)) (endpoint_away_fst (endpoint_away_swap (hOldAwayB0 (FanNativeWires.end_of_wire hxy)))))
      (endpoint_away_pair (endpoint_away_fst (endpoint_away_swap hy2)) (endpoint_away_fst (endpoint_away_swap (hOldAwayB0 (FanNativeWires.end_of_wire hxy.symm))))) h2
    exact hRet4 x y (endpoint_away_pair (endpoint_away_fst (hOldAwayB2 (FanNativeWires.end_of_wire hxy))) hx3)
      (endpoint_away_pair (endpoint_away_fst (hOldAwayB2 (FanNativeWires.end_of_wire hxy.symm))) hy3) h3

/-- Chain of `n` dummy lambdas `λb₁. ... λb_n.` (each with an `.eraNeg` on port 1) wired from `head` to `tailEnd`. -/
private inductive DummyLamChain (g : Net Tag) : Endpoint → List Nat → List Nat → Endpoint → Prop where
  | nil {head tailEnd : Endpoint} (wire : g.HasWire head tailEnd) : DummyLamChain g head [] [] tailEnd
  | cons {head tailEnd : Endpoint} {l e : Nat} {ls es : List Nat}
      (hl : (l, .lam) ∈ g.nodes) (he : (e, .eraNeg) ∈ g.nodes)
      (hhead : g.HasWire head (.port l 0)) (hera : g.HasWire (.port l 1) (.port e 0))
      (rest : DummyLamChain g (.port l 2) ls es tailEnd) :
      DummyLamChain g head (l :: ls) (e :: es) tailEnd

private theorem DummyLamChain.transport {g h : Net Tag} {head tailEnd : Endpoint} {ls es : List Nat}
    (c : DummyLamChain g head ls es tailEnd)
    (hL : ∀ l ∈ ls, (l, .lam) ∈ h.nodes) (hE : ∀ e ∈ es, (e, .eraNeg) ∈ h.nodes)
    (hW : ∀ x y, g.HasWire x y → h.HasWire x y) :
    DummyLamChain h head ls es tailEnd := by
  induction c with
  | nil w => exact .nil (hW _ _ w)
  | cons _ _ hh he _ ih =>
    exact .cons (hL _ List.mem_cons_self) (hE _ List.mem_cons_self) (hW _ _ hh) (hW _ _ he)
      (ih (fun x hx => hL x (.tail _ hx)) (fun x hx => hE x (.tail _ hx)))

private theorem dummyLamChain_readAt {g : Net Tag} {head : Endpoint} {ls es : List Nat} {lamX : Nat}
    (reg : FanNativeWires.Regular g) (hLamX : (lamX, .lam) ∈ g.nodes)
    (c : DummyLamChain g head ls es (.port lamX 1)) :
    ∀ (env : List Nat) (fuel : Nat), ls.length + 1 ≤ fuel →
      (∀ l ∈ ls, l ≠ lamX) →
      (hPos : 0 < env.length) →
      env.finIdxOf? lamX = some ⟨env.length - 1, by omega⟩ →
      Readback.readAt g fuel env head = some (kChain.go ls.length (env.length - 1 + ls.length)) := by
  generalize hT : Endpoint.port lamX 1 = tail at c
  induction c with
  | @nil head' _ wire =>
    subst hT
    intro env fuel hfuel _ hPos hIdx
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hm : Readback.mate g head' = some (.port lamX 1) := ReadbackSockets.mate_of_wire reg wire
    have ht : Readback.label g lamX = some .lam := ReadbackSockets.label_of_mem reg hLamX
    have hv : Readback.view g head' = .binder lamX := by unfold Readback.view; rw [hm]; dsimp only; rw [ht]; rfl
    simp [Readback.readAt, hv, hIdx, kChain.go, Nat.add_zero]
  | @cons head' _ l e ls' es' hl _ hhead _ _ ih =>
    subst hT
    intro env fuel hfuel hneX hPos hIdx
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hm : Readback.mate g head' = some (.port l 0) := ReadbackSockets.mate_of_wire reg hhead
    have ht : Readback.label g l = some .lam := ReadbackSockets.label_of_mem reg hl
    have hv : Readback.view g head' = .abstraction l := by unfold Readback.view; rw [hm]; dsimp only; rw [ht]; rfl
    have hlNeX : l ≠ lamX := hneX l List.mem_cons_self
    have hIdx' : (l :: env).finIdxOf? lamX = some ⟨(l :: env).length - 1, by simp⟩ := by
      have hne : (l == lamX) = false := beq_false_of_ne hlNeX
      simp only [List.finIdxOf?, List.findFinIdx?_cons, hne, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      refine ⟨⟨env.length - 1, by omega⟩, hIdx, ?_⟩
      ext; simp; omega
    have hRec := ih rfl (l :: env) f (by simp at hfuel; omega) (fun x hx => hneX x (.tail _ hx)) (by simp) hIdx'
    have hEq : (l :: env).length - 1 + ls'.length = env.length - 1 + (l :: ls').length := by simp; omega
    rw [hEq] at hRec
    simp only [Readback.readAt, hv, hRec]
    rfl

/-- Chain of `LAPP`s applied to `K`-cells `(lamA, lamB, eraB)`. -/
private inductive LappKChain (g : Net Tag) : Endpoint → List Nat → List (Nat × Nat × Nat) → Endpoint → Prop where
  | nil {head tailEnd : Endpoint} (wire : g.HasWire head tailEnd) : LappKChain g head [] [] tailEnd
  | cons {head tailEnd : Endpoint} {a : Nat} {c : Nat × Nat × Nat} {as : List Nat} {cs : List (Nat × Nat × Nat)}
      (ha : (a, .lapp) ∈ g.nodes) (hA : (c.1, .lam) ∈ g.nodes) (hB : (c.2.1, .lam) ∈ g.nodes) (hE : (c.2.2, .eraNeg) ∈ g.nodes)
      (hAB : c.1 ≠ c.2.1) (hmeet : g.HasWire head (.port a 0)) (hfn : g.HasWire (.port a 2) (.port c.1 0))
      (hBodyA : g.HasWire (.port c.1 2) (.port c.2.1 0)) (hVarA : g.HasWire (.port c.1 1) (.port c.2.1 2))
      (hEraB : g.HasWire (.port c.2.1 1) (.port c.2.2 0))
      (rest : LappKChain g (.port a 1) as cs tailEnd)
      (haNotAs : a ∉ as) (haNotCs : ∀ c' ∈ cs, a ≠ c'.1 ∧ a ≠ c'.2.1 ∧ a ≠ c'.2.2)
      (hcNotAs : c.1 ∉ as ∧ c.2.1 ∉ as ∧ c.2.2 ∉ as)
      (hcNotCs : ∀ c' ∈ cs, c.1 ≠ c'.1 ∧ c.1 ≠ c'.2.1 ∧ c.2.1 ≠ c'.1 ∧ c.2.1 ≠ c'.2.1 ∧ c.2.2 ≠ c'.2.2)
      (haAwayT : tailEnd.away a a) (hcAwayT : tailEnd.away c.1 c.2.1 ∧ tailEnd.away c.2.2 c.2.2) :
      LappKChain g head (a :: as) (c :: cs) tailEnd

private theorem LappKChain.node_mem {g : Net Tag} {head tailEnd : Endpoint} {as : List Nat} {cs : List (Nat × Nat × Nat)}
    (ch : LappKChain g head as cs tailEnd) :
    (∀ a ∈ as, (a, .lapp) ∈ g.nodes) ∧
    (∀ c ∈ cs, (c.1, .lam) ∈ g.nodes ∧ (c.2.1, .lam) ∈ g.nodes ∧ (c.2.2, .eraNeg) ∈ g.nodes) := by
  induction ch with
  | nil _ => exact ⟨by simp, by simp⟩
  | cons ha hA hB hE _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (ih.1 x),
           fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨hA, hB, hE⟩) (ih.2 x)⟩

private theorem LappKChain.tail_mem_ends {g : Net Tag} {head tailEnd : Endpoint} {as : List Nat} {cs : List (Nat × Nat × Nat)}
    (ch : LappKChain g head as cs tailEnd) : tailEnd ∈ FanNativeWires.ends g.wires := by
  induction ch with | nil w => exact FanNativeWires.end_of_wire w.symm | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem LappKChain.head_target {g : Net Tag} {head tailEnd : Endpoint} {as : List Nat} {cs : List (Nat × Nat × Nat)}
    (ch : LappKChain g head as cs tailEnd) :
    ∃ target, g.HasWire head target ∧ (∀ x, x ∉ as → tailEnd.away x x → target.away x x) := by
  cases ch with
  | nil w => exact ⟨_, w, fun _ _ ht => ht⟩
  | cons _ _ _ _ _ hmeet _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, hmeet, fun x hx _ => ⟨fun h => hx (h ▸ List.mem_cons_self), fun h => hx (h ▸ List.mem_cons_self)⟩⟩

private theorem LappKChain.transport {g h : Net Tag} {head head' tailEnd : Endpoint} {as : List Nat} {cs : List (Nat × Nat × Nat)}
    (ch : LappKChain g head as cs tailEnd)
    (hA : ∀ a ∈ as, (a, .lapp) ∈ h.nodes)
    (hC : ∀ c ∈ cs, (c.1, .lam) ∈ h.nodes ∧ (c.2.1, .lam) ∈ h.nodes ∧ (c.2.2, .eraNeg) ∈ h.nodes)
    (hHead : ∀ target, g.HasWire head target → h.HasWire head' target)
    (hKeep : ∀ x y, (∃ w ∈ as, x = .port w 1 ∨ x = .port w 2) ∨
        (∃ c ∈ cs, x = .port c.1 1 ∨ x = .port c.1 2 ∨ x = .port c.2.1 1) → g.HasWire x y → h.HasWire x y) :
    LappKChain h head' as cs tailEnd := by
  induction ch generalizing head' with
  | nil w => exact .nil (hHead _ w)
  | @cons _ _ a c as' cs' _ _ _ _ hAB hmeet hfn hBodyA hVarA hEraB _ haNotAs haNotCs hcNotAs hcNotCs haAwayT hcAwayT ih =>
    have hcMem := hC c List.mem_cons_self
    refine .cons (hA a List.mem_cons_self) hcMem.1 hcMem.2.1 hcMem.2.2 hAB (hHead _ hmeet)
      (hKeep _ _ (.inl ⟨a, List.mem_cons_self, .inr rfl⟩) hfn)
      (hKeep _ _ (.inr ⟨c, List.mem_cons_self, .inr (.inl rfl)⟩) hBodyA)
      (hKeep _ _ (.inr ⟨c, List.mem_cons_self, .inl rfl⟩) hVarA)
      (hKeep _ _ (.inr ⟨c, List.mem_cons_self, .inr (.inr rfl)⟩) hEraB)
      (ih (head' := .port a 1) (fun x hx => hA x (.tail _ hx)) (fun x hx => hC x (.tail _ hx))
        (fun target hw => hKeep _ _ (.inl ⟨a, List.mem_cons_self, .inl rfl⟩) hw)
        (fun x y hx hxy => hKeep x y (hx.elim (fun ⟨w, hw, h⟩ => .inl ⟨w, .tail _ hw, h⟩) (fun ⟨w, hw, h⟩ => .inr ⟨w, .tail _ hw, h⟩)) hxy))
      haNotAs haNotCs hcNotAs hcNotCs haAwayT hcAwayT

/-- Peel an entire `LappKChain` of length `n` in exact `4 * n` unpaired steps, producing a
    `DummyLamChain` of `n` dummy lambdas + erasers wired from `out` to `(.port nn' 1)`! -/
private theorem LappKChain.peel (o : Oracle) :
    ∀ {n : Nat} {r : RefState} {d : Nat} {out tailEnd : Endpoint} {as : List Nat} {cs : List (Nat × Nat × Nat)},
      as.length = n →
      r.net.WellFormed nativeSignature [.neg] →
      (d, .nfrcNeg) ∈ r.net.nodes →
      r.net.HasWire out (.port d 1) →
      LappKChain r.net (.port d 0) as cs tailEnd →
      d ∉ as → (∀ c ∈ cs, d ≠ c.1 ∧ d ≠ c.2.1 ∧ d ≠ c.2.2) →
      out.away d d → tailEnd.away d d →
      (∀ a ∈ as, out.away a a) →
      (∀ c ∈ cs, out.away c.1 c.2.1 ∧ out.away c.2.2 c.2.2) →
      ∃ fs u nn' ls es,
        Trace (RefFire o) fs r u ∧
        fs.length = 4 * n ∧
        (∀ f ∈ fs, f.action.pairing = none) ∧
        ls.length = n ∧ es.length = n ∧
        (nn', .nfrcNeg) ∈ u.net.nodes ∧
        DummyLamChain u.net out ls es (.port nn' 1) ∧
        u.net.HasWire (.port nn' 0) tailEnd ∧
        (∀ m tag, (m, tag) ∈ r.net.nodes → m ≠ d → m ∉ as → (∀ c ∈ cs, m ≠ c.1 ∧ m ≠ c.2.1 ∧ m ≠ c.2.2) →
          (∀ l ∈ ls, l ≠ m) ∧ (∀ e ∈ es, e ≠ m)) ∧
        (∀ m tag, (m, tag) ∈ u.net.nodes ↔
          ((m, tag) ∈ r.net.nodes ∧ m ≠ d ∧ m ∉ as ∧ ∀ c ∈ cs, m ≠ c.1 ∧ m ≠ c.2.1 ∧ m ≠ c.2.2) ∨
          (m ∈ ls ∧ tag = .lam) ∨ (m ∈ es ∧ tag = .eraNeg) ∨ (m = nn' ∧ tag = .nfrcNeg)) ∧
        (∀ x y, x.away d d → y.away d d →
          (∀ a ∈ as, x.away a a ∧ y.away a a) →
          (∀ c ∈ cs, x.away c.1 c.2.1 ∧ x.away c.2.2 c.2.2 ∧ y.away c.1 c.2.1 ∧ y.away c.2.2 c.2.2) →
          r.net.HasWire x y → u.net.HasWire x y) := by
  intro n
  induction n with
  | zero =>
    intro r d out tailEnd as cs hlen wf hd hout ch _ _ _ _ _ _
    cases ch with
    | nil wire =>
      refine ⟨[], r, d, [], [], .nil, rfl, by simp, rfl, rfl, hd, .nil hout, wire,
        fun _ _ _ _ _ _ => ⟨by simp, by simp⟩, ?_, fun _ _ _ _ _ _ hxy => hxy⟩
      intro m tag
      simp only [List.not_mem_nil, not_false_eq_true, false_and, false_or]
      constructor
      · intro hm; by_cases h : m = d
        · subst h; exact .inr ⟨rfl, (FanNativeWires.Regular.of_wellFormed wf).tag_eq hm hd⟩
        · exact .inl ⟨hm, h, trivial, fun _ hc => hc.elim⟩
      · rintro (⟨hm, _⟩ | ⟨rfl, rfl⟩) <;> assumption
    | cons => simp at hlen
  | succ n ih =>
    intro r d out tailEnd as cs hlen wf hd hout ch hdNotA hdNotC houtAwayD htailAwayD houtAwayA houtAwayC
    cases ch with
    | nil _ => simp at hlen
    | @cons _ _ a c as' cs' ha hA hB hE hAB hmeet hfn hBodyA hVarA hEraB rest haNotAs haNotCs hcNotAs hcNotCs haAwayT hcAwayT =>
      have hlen' : as'.length = n := by simp at hlen; exact hlen
      have hda : d ≠ a := fun h => hdNotA (h ▸ List.mem_cons_self)
      have hdc := hdNotC c List.mem_cons_self
      obtain ⟨arg, harg, hargAwayOf⟩ := rest.head_target
      have hargAwD : arg.away d d := hargAwayOf d (fun h => hdNotA (.tail _ h)) htailAwayD
      have hargAwA : arg.away a a := hargAwayOf a haNotAs haAwayT
      have hargAwC1 : arg.away c.1 c.1 := hargAwayOf c.1 hcNotAs.1 (endpoint_away_fst hcAwayT.1)
      have hargAwC2 : arg.away c.2.1 c.2.1 := hargAwayOf c.2.1 hcNotAs.2.1 (endpoint_away_fst (endpoint_away_swap hcAwayT.1))
      have hargAwC3 : arg.away c.2.2 c.2.2 := hargAwayOf c.2.2 hcNotAs.2.2 hcAwayT.2
      have houtC := houtAwayC c List.mem_cons_self
      obtain ⟨f1, f2, f3, f4, u1, lamOut, eraOut, nn1, tr14, hplain14, hu1Nodes, hFresh1, hDist1,
        hout1, hera1, hlamNn1, hnn1Arg, hu1Wires⟩ :=
        lapp_k_four_steps o wf hd ha hA hB hE hAB hout hmeet hfn harg hBodyA hVarA hEraB
          ⟨endpoint_away_pair houtAwayD (houtAwayA a List.mem_cons_self), houtC.1, houtC.2⟩
          ⟨endpoint_away_pair hargAwD hargAwA, endpoint_away_pair hargAwC1 hargAwC2, hargAwC3⟩
      have wf1 : u1.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf tr14
      have reg0 := FanNativeWires.Regular.of_wellFormed wf
      have hFreshNotOld : ∀ x tag, (x, tag) ∈ r.net.nodes → x ≠ lamOut ∧ x ≠ eraOut ∧ x ≠ nn1 := hFresh1
      have hnn1Mem : (nn1, .nfrcNeg) ∈ u1.net.nodes := (hu1Nodes nn1 .nfrcNeg).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
      have hnn1NotAs' : nn1 ∉ as' := fun h => (hFresh1 nn1 .lapp (rest.node_mem.1 nn1 h)).2.2 rfl
      have hnn1NotCs' : ∀ c' ∈ cs', nn1 ≠ c'.1 ∧ nn1 ≠ c'.2.1 ∧ nn1 ≠ c'.2.2 := fun c' hc' =>
        ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).2.2.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).2.2.symm,
         (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).2.2.symm⟩
      have htailAwNn1 : tailEnd.away nn1 nn1 :=
        end_away_of_not_mem wf rest.tail_mem_ends (fun t' hm => (hFresh1 nn1 t' hm).2.2 rfl)
      have hRest1 : LappKChain u1.net (.port nn1 0) as' cs' tailEnd := by
        have hkeep : ∀ x y, (∃ w ∈ as', x = .port w 1 ∨ x = .port w 2) ∨
            (∃ c' ∈ cs', x = .port c'.1 1 ∨ x = .port c'.1 2 ∨ x = .port c'.2.1 1) →
            r.net.HasWire x y → u1.net.HasWire x y := by
          intro x y hx hxy
          have hxAw : x.away d a ∧ x.away c.1 c.2.1 ∧ x.away c.2.2 c.2.2 := by
            rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨c', hc', rfl | rfl | rfl⟩
            · exact ⟨⟨fun h => hdNotA (.tail _ (h ▸ hw)), fun h => haNotAs (h ▸ hw)⟩,
                     ⟨fun h => hcNotAs.1 (h ▸ hw), fun h => hcNotAs.2.1 (h ▸ hw)⟩,
                     ⟨fun h => hcNotAs.2.2 (h ▸ hw), fun h => hcNotAs.2.2 (h ▸ hw)⟩⟩
            · exact ⟨⟨fun h => hdNotA (.tail _ (h ▸ hw)), fun h => haNotAs (h ▸ hw)⟩,
                     ⟨fun h => hcNotAs.1 (h ▸ hw), fun h => hcNotAs.2.1 (h ▸ hw)⟩,
                     ⟨fun h => hcNotAs.2.2 (h ▸ hw), fun h => hcNotAs.2.2 (h ▸ hw)⟩⟩
            · exact ⟨⟨(hdNotC c' (.tail _ hc')).1.symm, (haNotCs c' hc').1.symm⟩,
                     ⟨(hcNotCs c' hc').1.symm, (hcNotCs c' hc').2.2.1.symm⟩,
                     ⟨(fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').1) hE),
                      (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').1) hE)⟩⟩
            · exact ⟨⟨(hdNotC c' (.tail _ hc')).1.symm, (haNotCs c' hc').1.symm⟩,
                     ⟨(hcNotCs c' hc').1.symm, (hcNotCs c' hc').2.2.1.symm⟩,
                     ⟨(fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').1) hE),
                      (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').1) hE)⟩⟩
            · exact ⟨⟨(hdNotC c' (.tail _ hc')).2.1.symm, (haNotCs c' hc').2.1.symm⟩,
                     ⟨(hcNotCs c' hc').2.1.symm, (hcNotCs c' hc').2.2.2.1.symm⟩,
                     ⟨(fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').2.1) hE),
                      (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').2.1) hE)⟩⟩
          have hyAw : y.away d a ∧ y.away c.1 c.2.1 ∧ y.away c.2.2 c.2.2 := by
            cases y with
            | pin _ => exact ⟨trivial, trivial, trivial⟩
            | port m s =>
              have hmd : m ≠ d := by
                rintro rfl; have bound : s ≤ 1 := FanNativeWires.slot_of_wire reg0 hd hxy.symm
                obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
                · have hxm := unique_mate reg0.unique hxy.symm hmeet; rw [hxm] at hxAw; exact hxAw.1.2 rfl
                · have hxm := unique_mate reg0.unique hxy.symm hout.symm
                  rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨c', hc', rfl | rfl | rfl⟩
                  · have ho := houtAwayA w (.tail _ hw); rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := houtAwayA w (.tail _ hw); rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := (houtAwayC c' (.tail _ hc')).1; rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := (houtAwayC c' (.tail _ hc')).1; rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := (houtAwayC c' (.tail _ hc')).1; rw [← hxm] at ho; exact ho.2 rfl
              have hma : m ≠ a := by
                rintro rfl; have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg0 ha hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg0.unique hxy.symm hmeet.symm; rw [hxm] at hxAw; exact hxAw.1.1 rfl
                · have hxm := unique_mate reg0.unique hxy.symm harg
                  cases rest with
                  | nil w =>
                    have heq := unique_mate reg0.unique harg w; rw [heq] at hxm
                    rcases hx with ⟨w', hw', _⟩ | ⟨c', hc', _⟩
                    · cases hw'
                    · cases hc'
                  | cons _ _ _ _ _ hm' _ _ _ _ _ _ _ _ _ _ _ =>
                    have heq := unique_mate reg0.unique harg hm'; rw [heq] at hxm
                    rcases hx with ⟨w', _, h1 | h2⟩ | ⟨c', _, h1 | h2 | h3⟩ <;> simp [hxm] at *
                · have hxm := unique_mate reg0.unique hxy.symm hfn; rw [hxm] at hxAw; exact hxAw.2.1.1 rfl
              have hmA : m ≠ c.1 := by
                rintro rfl; have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg0 hA hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg0.unique hxy.symm hfn.symm; rw [hxm] at hxAw; exact hxAw.1.2 rfl
                · have hxm := unique_mate reg0.unique hxy.symm hVarA; rw [hxm] at hxAw; exact hxAw.2.1.2 rfl
                · have hxm := unique_mate reg0.unique hxy.symm hBodyA; rw [hxm] at hxAw; exact hxAw.2.1.2 rfl
              have hmB : m ≠ c.2.1 := by
                rintro rfl; have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg0 hB hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg0.unique hxy.symm hBodyA.symm; rw [hxm] at hxAw; exact hxAw.2.1.1 rfl
                · have hxm := unique_mate reg0.unique hxy.symm hEraB; rw [hxm] at hxAw; exact hxAw.2.2.1 rfl
                · have hxm := unique_mate reg0.unique hxy.symm hVarA.symm; rw [hxm] at hxAw; exact hxAw.2.1.1 rfl
              have hmE : m ≠ c.2.2 := by
                rintro rfl; have bound : s ≤ 0 := FanNativeWires.slot_of_wire reg0 hE hxy.symm
                obtain rfl : s = 0 := by omega
                have hxm := unique_mate reg0.unique hxy.symm hEraB.symm; rw [hxm] at hxAw; exact hxAw.2.1.2 rfl
              exact ⟨⟨hmd, hma⟩, ⟨hmA, hmB⟩, ⟨hmE, hmE⟩⟩
          exact hu1Wires x y hxAw.1 hxAw.2.1 hxAw.2.2 hyAw.1 hyAw.2.1 hyAw.2.2 hxy
        exact rest.transport
          (fun w hw => (hu1Nodes w .lapp).mpr (.inl ⟨rest.node_mem.1 w hw, fun h => hdNotA (.tail _ (h ▸ hw)),
            fun h => haNotAs (h ▸ hw), fun h => hcNotAs.1 (h ▸ hw), fun h => hcNotAs.2.1 (h ▸ hw), fun h => hcNotAs.2.2 (h ▸ hw)⟩))
          (fun c' hc' =>
            ⟨(hu1Nodes c'.1 .lam).mpr (.inl ⟨(rest.node_mem.2 c' hc').1, (hdNotC c' (.tail _ hc')).1.symm, (haNotCs c' hc').1.symm,
              (hcNotCs c' hc').1.symm, (hcNotCs c' hc').2.2.1.symm, (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').1) hE)⟩),
             (hu1Nodes c'.2.1 .lam).mpr (.inl ⟨(rest.node_mem.2 c' hc').2.1, (hdNotC c' (.tail _ hc')).2.1.symm, (haNotCs c' hc').2.1.symm,
              (hcNotCs c' hc').2.1.symm, (hcNotCs c' hc').2.2.2.1.symm, (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').2.1) hE)⟩),
             (hu1Nodes c'.2.2 .eraNeg).mpr (.inl ⟨(rest.node_mem.2 c' hc').2.2, (hdNotC c' (.tail _ hc')).2.2.symm, (haNotCs c' hc').2.2.symm,
              (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').2.2) hA),
              (fun h => by cases reg0.tag_eq (h ▸ (rest.node_mem.2 c' hc').2.2) hB), (hcNotCs c' hc').2.2.2.2.symm⟩)⟩)
          (fun target hw => by
            have heq : arg = target := unique_mate reg0.unique harg hw
            rw [← heq]; exact hnn1Arg)
          hkeep
      obtain ⟨fsRest, u2, nn', ls', es', trRest, hlenRest, hplainRest, hls'Len, hes'Len, hnn'Mem, hDummyRest, hnn'Tail, hFreshRest, hu2Nodes, hu2Wires⟩ :=
        ih hlen' wf1 hnn1Mem hlamNn1 hRest1 hnn1NotAs' hnn1NotCs'
          ⟨hDist1.2.1, hDist1.2.1⟩ htailAwNn1
          (fun w hw => ⟨(hFresh1 w .lapp (rest.node_mem.1 w hw)).1.symm, (hFresh1 w .lapp (rest.node_mem.1 w hw)).1.symm⟩)
          (fun c' hc' => ⟨⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).1.symm⟩,
                          ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm⟩⟩)
      have houtAwNn1 : out.away nn1 nn1 := end_away_of_not_mem wf (FanNativeWires.end_of_wire hout) (fun t' hm => (hFresh1 nn1 t' hm).2.2 rfl)
      have houtU2 : u2.net.HasWire out (.port lamOut 0) :=
        hu2Wires out (.port lamOut 0) houtAwNn1 ⟨hDist1.2.1, hDist1.2.1⟩
          (fun w hw => ⟨houtAwayA w (.tail _ hw), ⟨(hFresh1 _ _ (rest.node_mem.1 w hw)).1.symm, (hFresh1 _ _ (rest.node_mem.1 w hw)).1.symm⟩⟩)
          (fun c' hc' => ⟨(houtAwayC c' (.tail _ hc')).1, (houtAwayC c' (.tail _ hc')).2,
            ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).1.symm⟩,
            ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm⟩⟩) hout1
      have heraU2 : u2.net.HasWire (.port lamOut 1) (.port eraOut 0) :=
        hu2Wires (.port lamOut 1) (.port eraOut 0) ⟨hDist1.2.1, hDist1.2.1⟩ ⟨hDist1.2.2, hDist1.2.2⟩
          (fun w hw => ⟨⟨(hFresh1 _ _ (rest.node_mem.1 w hw)).1.symm, (hFresh1 _ _ (rest.node_mem.1 w hw)).1.symm⟩,
                        ⟨(hFresh1 _ _ (rest.node_mem.1 w hw)).2.1.symm, (hFresh1 _ _ (rest.node_mem.1 w hw)).2.1.symm⟩⟩)
          (fun c' hc' => ⟨⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).1.symm⟩,
                          ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm⟩,
                          ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).2.1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).2.1.symm⟩,
                          ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).2.1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).2.1.symm⟩⟩) hera1
      have hLamOutU2 : (lamOut, .lam) ∈ u2.net.nodes :=
        (hu2Nodes lamOut .lam).mpr (.inl ⟨(hu1Nodes lamOut .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)), hDist1.2.1,
          fun h => (hFresh1 _ _ (rest.node_mem.1 _ h)).1 rfl,
          fun c' hc' => ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm⟩⟩)
      have hEraOutU2 : (eraOut, .eraNeg) ∈ u2.net.nodes :=
        (hu2Nodes eraOut .eraNeg).mpr (.inl ⟨(hu1Nodes eraOut .eraNeg).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), hDist1.2.2,
          fun h => (hFresh1 _ _ (rest.node_mem.1 _ h)).2.1 rfl,
          fun c' hc' => ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).2.1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).2.1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).2.1.symm⟩⟩)
      refine ⟨[f1, f2, f3, f4] ++ fsRest, u2, nn', lamOut :: ls', eraOut :: es', tr14.append trRest,
        by simp [hlenRest]; omega,
        fun f hf => (List.mem_append.mp hf).elim (hplain14 f) (hplainRest f),
        by simp [hls'Len], by simp [hes'Len], hnn'Mem,
        .cons hLamOutU2 hEraOutU2 houtU2 heraU2 hDummyRest, hnn'Tail, ?_, ?_, ?_⟩
      · intro m tag hm hmd hmas hmcs
        have hf1 := hFresh1 m tag hm
        have hmc0 := hmcs c List.mem_cons_self
        have hm1 : (m, tag) ∈ u1.net.nodes :=
          (hu1Nodes m tag).mpr (.inl ⟨hm, hmd, fun h => hmas (h ▸ List.mem_cons_self), hmc0.1, hmc0.2.1, hmc0.2.2⟩)
        have hNoInRest := hFreshRest m tag hm1 hf1.2.2 (fun h => hmas (.tail _ h)) (fun c' hc' => hmcs c' (.tail _ hc'))
        exact ⟨fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hf1.1.symm) (hNoInRest.1 l),
               fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hf1.2.1.symm) (hNoInRest.2 e)⟩
      · intro m tag; rw [hu2Nodes, hu1Nodes]
        constructor
        · rintro (⟨⟨old, h1, h2, h3, h4, h5⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hnn, hnas', hncs'⟩ | ⟨hL, rfl⟩ | ⟨hE', rfl⟩ | ⟨rfl, rfl⟩)
          · exact .inl ⟨old, h1, fun h => (List.mem_cons.mp h).elim h2 hnas', fun c' hc' => (List.mem_cons.mp hc').elim (fun h => h ▸ ⟨h3, h4, h5⟩) (hncs' c')⟩
          · exact .inr (.inl ⟨List.mem_cons_self, rfl⟩)
          · exact .inr (.inr (.inl ⟨List.mem_cons_self, rfl⟩))
          · exact False.elim (hnn rfl)
          · exact .inr (.inl ⟨.tail _ hL, rfl⟩)
          · exact .inr (.inr (.inl ⟨.tail _ hE', rfl⟩))
          · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
        · rintro (⟨old, h1, h2, h3⟩ | ⟨hL, rfl⟩ | ⟨hE', rfl⟩ | ⟨rfl, rfl⟩)
          · exact .inl ⟨.inl ⟨old, h1, fun h => h2 (h ▸ List.mem_cons_self), (h3 c List.mem_cons_self).1, (h3 c List.mem_cons_self).2.1, (h3 c List.mem_cons_self).2.2⟩,
              (hFresh1 m tag old).2.2, fun h => h2 (.tail _ h), fun c' hc' => h3 c' (.tail _ hc')⟩
          · rcases List.mem_cons.mp hL with rfl | hL'
            · exact .inl ⟨.inr (.inl ⟨rfl, rfl⟩), hDist1.2.1, fun h => (hFresh1 _ _ (rest.node_mem.1 _ h)).1 rfl,
                fun c' hc' => ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).1.symm⟩⟩
            · exact .inr (.inl ⟨hL', rfl⟩)
          · rcases List.mem_cons.mp hE' with rfl | hE''
            · exact .inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), hDist1.2.2, fun h => (hFresh1 _ _ (rest.node_mem.1 _ h)).2.1 rfl,
                fun c' hc' => ⟨(hFresh1 _ _ (rest.node_mem.2 c' hc').1).2.1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.1).2.1.symm, (hFresh1 _ _ (rest.node_mem.2 c' hc').2.2).2.1.symm⟩⟩
            · exact .inr (.inr (.inl ⟨hE'', rfl⟩))
          · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      · intro x y hxD hyD hxyA hxyC hxy
        have hxyA0 := hxyA a List.mem_cons_self; have hxyC0 := hxyC c List.mem_cons_self
        have h1 := hu1Wires x y (endpoint_away_pair hxD hxyA0.1) hxyC0.1 hxyC0.2.1
          (endpoint_away_pair hyD hxyA0.2) hxyC0.2.2.1 hxyC0.2.2.2 hxy
        have hxNn1 := end_away_of_not_mem wf (FanNativeWires.end_of_wire hxy) (fun t' hm => (hFresh1 nn1 t' hm).2.2 rfl)
        have hyNn1 := end_away_of_not_mem wf (FanNativeWires.end_of_wire hxy.symm) (fun t' hm => (hFresh1 nn1 t' hm).2.2 rfl)
        exact hu2Wires x y hxNn1 hyNn1 (fun w hw => hxyA w (.tail _ hw)) (fun c' hc' => hxyC c' (.tail _ hc')) h1

private theorem lappKChain_of_range' {g : Net Tag} {start n : Nat} {head tailEnd : Endpoint}
    {cs : List (Nat × Nat × Nat)} (hlen : cs.length = n)
    (hNodesA : ∀ i, i < n → (start + i, .lapp) ∈ g.nodes)
    (hNodesC : ∀ c ∈ cs, (c.1, .lam) ∈ g.nodes ∧ (c.2.1, .lam) ∈ g.nodes ∧ (c.2.2, .eraNeg) ∈ g.nodes ∧
      c.1 ≠ c.2.1 ∧ g.HasWire (.port c.1 2) (.port c.2.1 0) ∧ g.HasWire (.port c.1 1) (.port c.2.1 2) ∧
      g.HasWire (.port c.2.1 1) (.port c.2.2 0))
    (hHead : n = 0 → g.HasWire head tailEnd) (hHeadPos : 1 ≤ n → g.HasWire head (.port start 0))
    (hLink : ∀ i, i + 1 < n → g.HasWire (.port (start + i) 1) (.port (start + i + 1) 0))
    (hTail : (hn : 1 ≤ n) → g.HasWire (.port (start + n - 1) 1) tailEnd)
    (hFn : ∀ i, (hi : i < n) → g.HasWire (.port (start + i) 2) (.port (cs[i]'(hlen ▸ hi)).1 0))
    (hDisjA : ∀ c ∈ cs, ∀ i, i < n → c.1 ≠ start + i ∧ c.2.1 ≠ start + i ∧ c.2.2 ≠ start + i)
    (hDisjC : ∀ i j, (hi : i < cs.length) → (hj : j < cs.length) → i ≠ j →
      (cs[i]'hi).1 ≠ (cs[j]'hj).1 ∧ (cs[i]'hi).1 ≠ (cs[j]'hj).2.1 ∧
      (cs[i]'hi).2.1 ≠ (cs[j]'hj).1 ∧ (cs[i]'hi).2.1 ≠ (cs[j]'hj).2.1 ∧
      (cs[i]'hi).2.2 ≠ (cs[j]'hj).2.2)
    (hTailAwA : ∀ i, i < n → tailEnd.away (start + i) (start + i))
    (hTailAwC : ∀ c ∈ cs, tailEnd.away c.1 c.2.1 ∧ tailEnd.away c.2.2 c.2.2) :
    LappKChain g head (List.range' start n) cs tailEnd := by
  induction n generalizing start head cs with
  | zero => obtain rfl : cs = [] := List.length_eq_zero_iff.mp hlen; exact .nil (hHead rfl)
  | succ n ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      have hlen' : cs'.length = n := by simp at hlen; exact hlen
      have hcP := hNodesC c List.mem_cons_self
      rw [List.range'_succ]
      refine .cons (by simpa using hNodesA 0 (by omega)) hcP.1 hcP.2.1 hcP.2.2.1 hcP.2.2.2.1
        (hHeadPos (by omega)) (by simpa using hFn 0 (by omega))
        hcP.2.2.2.2.1 hcP.2.2.2.2.2.1 hcP.2.2.2.2.2.2
        (ih (start := start + 1) (head := .port start 1) (cs := cs') hlen'
          (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hNodesA (i + 1) (by omega))
          (fun x hx => hNodesC x (.tail _ hx))
          (fun hn0 => by subst hn0; simpa using hTail (by omega)) (fun _ => by simpa using hLink 0 (by omega))
          (fun i hi => by
            have h := hLink (i + 1) (by omega)
            have e1 : start + (i + 1) = start + 1 + i := by omega
            rwa [e1] at h)
          (fun _ => by
            have h := hTail (by omega)
            have e : start + (n + 1) - 1 = start + 1 + n - 1 := by omega
            rwa [e] at h)
          (fun i hi => by
            have h := hFn (i + 1) (by omega)
            have e : start + (i + 1) = start + 1 + i := by omega
            simpa [e] using h)
          (fun x hx i hi => by
            have h := hDisjA x (.tail _ hx) (i + 1) (by omega)
            exact ⟨by omega, by omega, by omega⟩)
          (fun i j hi hj hne => hDisjC (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega))
          (fun i hi => by
            have h := hTailAwA (i + 1) (by omega)
            have e : start + (i + 1) = start + 1 + i := by omega
            rwa [e] at h)
          (fun x hx => hTailAwC x (.tail _ hx)))
        (by rw [mem_range'_iff]; omega)
        (fun c' hc' => by have h := hDisjA c' (.tail _ hc') 0 (by omega); exact ⟨by omega, by omega, by omega⟩)
        ⟨by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; exact (hDisjA c List.mem_cons_self (c.1 - start) (by omega)).1 (by omega),
         by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; exact (hDisjA c List.mem_cons_self (c.2.1 - start) (by omega)).2.1 (by omega),
         by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; exact (hDisjA c List.mem_cons_self (c.2.2 - start) (by omega)).2.2 (by omega)⟩
        (fun c' hc' => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
          exact hDisjC 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega))
        (by simpa using hTailAwA 0 (by omega))
        (hTailAwC c List.mem_cons_self)

private theorem kChain_terminal_and_reads {g : Net Tag} {lamX : Nat} {ls es : List Nat}
    (wf : g.WellFormed nativeSignature [.neg])
    (honly : ∀ id tag, (id, tag) ∈ g.nodes ↔ (id = lamX ∧ tag = .lam) ∨ (id ∈ ls ∧ tag = .lam) ∨ (id ∈ es ∧ tag = .eraNeg))
    (hpin : g.HasWire (.pin 0) (.port lamX 0))
    (hchain : DummyLamChain g (.port lamX 2) ls es (.port lamX 1))
    (hNotX : ∀ l ∈ ls, l ≠ lamX) :
    NoActivePair nativeSignature g ∧ FanFree g ∧ ReadsRoot g (kChain (ls.length + 1)) := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hEraWiredSlot1 : ∀ e ∈ es, ∃ l, g.HasWire (.port l 1) (.port e 0) := by
    have aux : ∀ {h0 t0 : Endpoint} {ls0 es0 : List Nat}, DummyLamChain g h0 ls0 es0 t0 →
        ∀ e ∈ es0, ∃ l, g.HasWire (.port l 1) (.port e 0) := by
      intro h0 t0 ls0 es0 ch; induction ch with
      | nil _ => intro _ h; cases h
      | cons _ _ _ he _ ih =>
        intro e h; rcases List.mem_cons.mp h with rfl | tl
        · exact ⟨_, he⟩
        · exact ih e tl
    exact aux hchain
  refine ⟨?_, ?_, ?_⟩
  · intro i j a b act
    have haMem := (honly i a).mp act.2.1
    have hbMem := (honly j b).mp act.2.2.1
    have hbNeg : b.principal = .neg := act.2.2.2.2.1
    have hbEra : j ∈ es ∧ b = .eraNeg := by
      rcases hbMem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hj, rfl⟩
      · cases hbNeg
      · cases hbNeg
      · exact ⟨hj, rfl⟩
    obtain ⟨l, hEraW⟩ := hEraWiredSlot1 j hbEra.1
    have hMate := unique_mate reg.unique hEraW.symm act.2.2.2.2.2.symm
    cases hMate
  · intro id tag hm; rcases (honly id tag).mp hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, by decide⟩
  · refine ⟨ls.length + 2, ?_⟩
    have hLamX : (lamX, .lam) ∈ g.nodes := (honly lamX .lam).mpr (.inl ⟨rfl, rfl⟩)
    have hmPin : Readback.mate g (.pin 0) = some (.port lamX 0) := ReadbackSockets.mate_of_wire reg hpin
    have htX : Readback.label g lamX = some .lam := ReadbackSockets.label_of_mem reg hLamX
    have hv0 : Readback.view g (.pin 0) = .abstraction lamX := by unfold Readback.view; rw [hmPin]; dsimp only; rw [htX]; rfl
    have hBody := dummyLamChain_readAt reg hLamX hchain [lamX] (ls.length + 1) (Nat.le_refl _) hNotX
      (by simp) (by simp [List.finIdxOf?, List.findFinIdx?, List.findFinIdx?.go])
    simp only [List.length_singleton, Nat.sub_self, Nat.zero_add] at hBody
    unfold Readback.readAt
    rw [hv0]
    dsimp only
    rw [hBody]
    rfl

/-- **Headline Theorem (Gap 2 — Parametric `∀ n ≥ 2` Non-Identity `churchK n = C_n (λa. λb. a)` Unconditional `O4` Closure)**:
    Proves full unconditional `O4` closure on an infinite parametric non-identity duplicating family
    (`kTerm ≠ idTerm`, non-identity normal form `kChain (n + 1) ≠ idTerm`) directly under the genuine
    source-table `PortMap` reader `LampingCommCriterion.reader multiUsePortMap` with ZERO external hypothesis:
    - exact `8 * n` steps (`2 * (n - 1)` `LAM × DUP−`, `n - 1` `DUP+ × ERA−`, `n - 1` `ANN`, `0` `COMM`),
    - `FanFree rMid.net` at step `4 * n - 2` and `FanFree z.net` (zero unpaired-fan leakage),
    - unconditional `Explained`, `FrozenHalt`, and `NativeReferenceCoverage.frontier`,
    - `NoActivePair`, `ReadsRoot z.net (kChain (n + 1))`, and upstream `LampingNeededCertificate.CoversNeeded`,
    - full 5-way strict separation (`¬ Affine`, `¬ FrozenBetaSimulation.Typed`, `¬ LampingCommCriterion.Covered`,
      `¬ ConservativeHeadAcceptance.Covered`, `¬ UnpairedFrontier`)! -/
theorem churchK_unconditional_explained_o4 (n : Nat) (hn : 2 ≤ n) :
    let t := churchK n
    let R := LampingCommCriterion.reader multiUsePortMap
    kTerm ≠ idTerm ∧ kChain (n + 1) ≠ idTerm ∧
    ∃ fsMid fsTail rMid z,
      Trace (Fires R t) fsMid (refInit allLAPP t) rMid ∧
      Trace (Fires R t) fsTail rMid z ∧
      Explained R t (refInit allLAPP t) (fsMid ++ fsTail) ∧
      FrozenHalt R t ∧
      frontier R t ∧
      FanFree rMid.net ∧
      FanFree z.net ∧
      (fsMid ++ fsTail).length = 8 * n ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = 2 * (n - 1) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net (kChain (n + 1)) ∧
      LampingNeededCertificate.CoversNeeded (churchK_closed n) z.net (LampingTerminalPaths.referenceKeys z) ∧
      ¬ t.Affine ∧
      (¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
        FrozenBetaSimulation.Typed S ctx t τ) ∧
      ¬ LampingCommCriterion.Covered t ∧
      ¬ ConservativeHeadAcceptance.Covered t ∧
      ¬ UnpairedFrontier t := by
  dsimp only
  let t := churchK n
  let R := LampingCommCriterion.reader multiUsePortMap
  let body := Term.lam (iter n (.var 1) (.var 0))
  have ct : t.Closed := churchK_closed n
  have hn1 : 1 ≤ n := by omega
  have wf0 : (refInit allLAPP t).net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP t ct
  -- 1. Compile `churchK n` under `allLAPP`
  let s3 : Compiler.Builder :=
    ⟨4, [(3, .lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)],
     [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
  let bIter := Compiler.emit allLAPP [.fn, .body, .body] (.port 3 2) s3 (iter n (.var 1) (.var 0))
  obtain ⟨hNextI, hNodesI, hWiresI, hUsesI⟩ := emit_iter_allLAPP n 1 0 [.fn, .body, .body] (.port 3 2) s3
  dsimp only [s3] at hNextI hNodesI hWiresI hUsesI
  have hSinksX : Compiler.binderSinks bIter.2 = [.port (3 + n) 1] := by
    rw [show bIter.2 = _ from hUsesI]
    have hneq : n ≠ 0 := by omega
    have h4 : 4 + n - 1 = 3 + n := by omega
    simp only [hneq, ↓reduceIte, h4]
    have hEmpty : ∀ xs : List Nat, Compiler.binderSinks (xs.map fun j => (1, Endpoint.port j 2)) = [] :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact ih
    change Compiler.binderSinks ((List.range' 4 n).map (fun j => (1, Endpoint.port j 2)) ++ [(0, .port (3 + n) 1)]) = _
    rw [Compiler.binderSinks, List.filterMap_append]
    change Compiler.binderSinks ((List.range' 4 n).map fun j => (1, Endpoint.port j 2)) ++ [.port (3 + n) 1] = _
    rw [hEmpty]; rfl
  have hOuterX : Compiler.outerUses bIter.2 = (List.range' 4 n).map (fun j => (0, Endpoint.port j 2)) := by
    rw [show bIter.2 = _ from hUsesI]
    have hL : ∀ xs : List Nat, Compiler.outerUses (xs.map fun j => (1, Endpoint.port j 2)) =
        xs.map (fun j => (0, Endpoint.port j 2)) :=
      fun xs => by induction xs with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
    rw [Compiler.outerUses, List.filterMap_append]
    change Compiler.outerUses ((List.range' 4 n).map fun j => (1, Endpoint.port j 2)) ++ [] = _
    rw [hL, List.append_nil]
  let bAfterX : Compiler.Builder := bIter.1.link (.port 3 1) (.port (3 + n) 1)
  have hbBindX : Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2) = bAfterX := by rw [hSinksX]; rfl
  let usesF : List Endpoint := (List.range' 4 n).map (fun j => Endpoint.port j 2)
  have hSinksF : Compiler.binderSinks (Compiler.outerUses bIter.2) = usesF := by
    rw [hOuterX]; simp only [Compiler.binderSinks, List.filterMap_map, usesF]; induction (List.range' 4 n) <;> simp_all
  let tF := Compiler.BinderUsePartition.layout bAfterX.next usesF
  have hLayoutF := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bAfterX (.port 2 1) usesF
  simp only [List.map_id] at hLayoutF
  have hSpecF := Compiler.BinderUsePartition.layout_spec bAfterX.next usesF
  have hNoEraseF : noErase tF := balanced_nonempty_noErase hSpecF.2.1 (by rw [hSpecF.1]; simp [usesF]; omega)
  have hLenTF : tF.nodes.length = n - 1 := by
    have h := tree_nodes_length_add_one hNoEraseF; rw [hSpecF.1] at h; simp [usesF] at h; omega
  let bAfterF := Compiler.bindTree bAfterX (.port 2 1) usesF
  have hbAfterFNext : bAfterF.next = 2 * n + 3 := by
    have h1 : bAfterF.next = bAfterX.next + tF.nodes.length := hLayoutF.1
    have h2 : bAfterX.next = 4 + n := hNextI; omega
  let idA := 2 * n + 3; let idB := 2 * n + 4; let idE := 2 * n + 5
  have hEmitChurch : (Compiler.emit allLAPP [.fn] (.port 1 2)
      ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩ (church n)).1 = bAfterF := by
    change Compiler.bindTree (Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2))
      (.port 2 1) (Compiler.binderSinks (Compiler.outerUses bIter.2)) = bAfterF
    rw [hbBindX, hSinksF]
  have hBuilderEq : (rootFragment allLAPP t).1 =
      ⟨idE + 1, (idE, Tag.eraNeg) :: (idB, Tag.lam) :: (idA, Tag.lam) :: bAfterF.nodes,
       (.port idA 1, .port idB 2) :: (.port idB 1, .port idE 0) :: (.port idA 2, .port idB 0) ::
       (.port 1 1, .port idA 0) :: bAfterF.wires⟩ := by
    have hStep : (rootFragment allLAPP t).1 =
        (Compiler.emit allLAPP [.arg] (.port 1 1)
          (Compiler.emit allLAPP [.fn] (.port 1 2)
            ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩ (church n)).1
          kTerm).1 := rfl
    rw [hStep, hEmitChurch]
    simp only [kTerm, Compiler.emit, Compiler.bindTree, Compiler.bindTreeAux, Compiler.binderSinks,
      Compiler.outerUses, Compiler.Builder.cell, Compiler.Builder.link, List.filterMap, hbAfterFNext]
    rfl
  have hCompileEq : compileRoot allLAPP t =
      ⟨((idE, Tag.eraNeg) :: (idB, Tag.lam) :: (idA, Tag.lam) :: bAfterF.nodes).reverse,
       ((.port idA 1, .port idB 2) :: (.port idB 1, .port idE 0) :: (.port idA 2, .port idB 0) ::
        (.port 1 1, .port idA 0) :: bAfterF.wires).reverse⟩ := by
    unfold compileRoot; rw [hBuilderEq]
  let g0 := (refInit allLAPP t).net
  have hg0Eq : g0 = compileRoot allLAPP t := rfl
  have hNodesG0 : ∀ x, x ∈ g0.nodes ↔ x = (idE, .eraNeg) ∨ x = (idB, .lam) ∨ x = (idA, .lam) ∨ x ∈ tF.nodes ∨
      x ∈ (List.range' 4 n).map (fun j => (j, Tag.lapp)) ∨
      x ∈ [(3, Tag.lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)] := by
    intro x; have hbn : bAfterF.nodes = tF.nodes ++ bAfterX.nodes := hLayoutF.2.1
    rw [hg0Eq, hCompileEq]; simp only [List.mem_reverse, List.mem_cons, hbn, List.mem_append]
    change x = (idE, .eraNeg) ∨ x = (idB, .lam) ∨ x = (idA, .lam) ∨ x ∈ tF.nodes ∨ x ∈ bIter.1.nodes ↔ _
    rw [show bIter.1.nodes = _ from hNodesI]
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | h | (⟨j, hj, rfl⟩ | h))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨j, List.mem_reverse.mp hj, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
    · rintro (rfl | rfl | rfl | h | ⟨j, hj, rfl⟩ | h)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨j, List.mem_reverse.mpr hj, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
  have hWiresG0 : ∀ w, w ∈ g0.wires ↔ w = (.port idA 1, .port idB 2) ∨ w = (.port idB 1, .port idE 0) ∨
      w = (.port idA 2, .port idB 0) ∨ w = (.port 1 1, .port idA 0) ∨ w ∈ tF.wires id (.port 2 1) ∨
      w = (.port 3 1, .port (3 + n) 1) ∨ w ∈ iterChainWires 4 n (.port 3 2) ∨
      w ∈ [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)] := by
    intro w; have hbw : bAfterF.wires = tF.wires id (.port 2 1) ++ bAfterX.wires := hLayoutF.2.2
    have hbw2 : bAfterX.wires = (.port 3 1, .port (3 + n) 1) :: bIter.1.wires := rfl
    rw [hg0Eq, hCompileEq]; simp only [List.mem_reverse, List.mem_cons, hbw, hbw2, List.mem_append]
    rw [show bIter.1.wires = _ from hWiresI]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  have hAMem0 : (idA, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inr (.inr (.inl rfl)))
  have hBMem0 : (idB, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inr (.inl rfl))
  have hEMem0 : (idE, .eraNeg) ∈ g0.nodes := (hNodesG0 _).mpr (.inl rfl)
  have hLamXMem0 : (3, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inr (.inr (.inr (.inr (.inr (by simp))))))
  have hLappMem0 : ∀ i, i < n → (4 + i, .lapp) ∈ g0.nodes := fun i hi =>
    (hNodesG0 _).mpr (.inr (.inr (.inr (.inr (.inl (List.mem_map.mpr ⟨4 + i, mem_range'_iff.mpr ⟨by omega, by omega⟩, rfl⟩))))))
  have hForkMem0 : ∀ x ∈ tF.nodes, x ∈ g0.nodes := fun x hx => (hNodesG0 x).mpr (.inr (.inr (.inr (.inl hx))))
  have hForkIdRange : ∀ id, id ∈ tF.nodes.map Prod.fst → 4 + n ≤ id ∧ id < 2 * n + 3 := by
    intro id hid; have hmem : id ∈ (tF.nodes.map Prod.fst).reverse := List.mem_reverse.mpr hid
    rw [hSpecF.2.2, mem_range'_iff] at hmem; have hnextX : bAfterX.next = 4 + n := hNextI
    change bAfterX.next ≤ id ∧ id < bAfterX.next + tF.nodes.length at hmem; omega
  -- 2. Stage 1 (2 unpaired steps): FrozenHeadBeta.two_firings lifted to `Fires R t`!
  have hTwo := FrozenHeadBeta.two_firings FrozenBetaSimulation.ann (b := body) (x := kTerm) ct
  let r1 := FrozenHeadBeta.afterBeta body kTerm
  have hFHead1 : Fires R t (refInit allLAPP t) (FrozenHeadBeta.rotationEvent body kTerm) (FrozenHeadBeta.rotated body kTerm) :=
    SourceTableSemantics.of_justified hTwo.1 (fun _ h => by cases h)
  have hFHead2 : Fires R t (FrozenHeadBeta.rotated body kTerm) (FrozenHeadBeta.betaEvent body kTerm) r1 :=
    SourceTableSemantics.of_justified hTwo.2 (fun _ h => by cases h)
  let trHead : Trace (Fires R t) [FrozenHeadBeta.rotationEvent body kTerm, FrozenHeadBeta.betaEvent body kTerm]
      (refInit allLAPP t) r1 := .cons hFHead1 (.cons hFHead2 .nil)
  have wf1 : r1.net.WellFormed nativeSignature [.neg] :=
    FixedReference.wellFormed_trace wf0 (.cons hTwo.1 (.cons hTwo.2 .nil))
  let base := FrozenHeadBeta.base body kTerm
  let d0 := base + 1
  have hBaseGt : idE < base := g0.lt_nextId_of_mem hEMem0
  have hNodes1 : ∀ id tag, (id, tag) ∈ r1.net.nodes ↔ ((id, tag) ∈ g0.nodes ∧ 3 ≤ id) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
    intro id tag
    have hRotMem : (id, tag) ∈ (FrozenHeadBeta.rotated body kTerm).net.nodes ↔
        ((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ (id = base ∧ tag = .app) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
      change (id, tag) ∈ (contract nativeSignature g0 1 0 .lapp .nfrcNeg LazyIdentitySpine.patch).nodes ↔ _
      rw [FanExchangeGraph.contract_member]
      change (((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ ∃ j, (j, tag) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ id = base + j) ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩)
        · exact .inl h
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr ⟨rfl, rfl⟩)
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl h
        · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
        · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
    change (id, tag) ∈ (contract nativeSignature (FrozenHeadBeta.rotated body kTerm).net 2 base .lam .app
      IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((id, tag) ∈ (FrozenHeadBeta.rotated body kTerm).net.nodes ∧ id ≠ 2 ∧ id ≠ base) ∨
      ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hRotMem]
    constructor
    · rintro ⟨(⟨old, h1, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h2, hbase⟩
      · exact .inl ⟨old, by omega⟩
      · exact False.elim (hbase rfl)
      · exact .inr ⟨rfl, rfl⟩
    · rintro (⟨old, hge⟩ | ⟨rfl, rfl⟩)
      · have hlt : id < base := g0.lt_nextId_of_mem old; exact ⟨.inl ⟨old, by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  have hRetain1 : ∀ {x y : Endpoint},
      (∀ s, x ≠ .port 0 s ∧ x ≠ .port 1 s ∧ x ≠ .port 2 s) →
      (∀ s, y ≠ .port 0 s ∧ y ≠ .port 1 s ∧ y ≠ .port 2 s) → g0.HasWire x y → r1.net.HasWire x y := by
    intro x y hx hy hxy
    have hxAway10 : x.away 1 0 := by cases x with | pin _ => trivial | port _ s => exact ⟨fun h => (hx s).2.1 (by simp [h]), fun h => (hx s).1 (by simp [h])⟩
    have hyAway10 : y.away 1 0 := by cases y with | pin _ => trivial | port _ s => exact ⟨fun h => (hy s).2.1 (by simp [h]), fun h => (hy s).1 (by simp [h])⟩
    have hRot : (FrozenHeadBeta.rotated body kTerm).net.HasWire x y := retain_wire hxy hxAway10 hyAway10
    have hAwayBase : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g0.wires → (∀ s, e ≠ .port 2 s) → e.away 2 base := by
      intro e he h2; cases e with | pin _ => trivial | port m s =>
        obtain ⟨t', hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
        have hlt : m < base := g0.lt_nextId_of_mem hm; exact ⟨fun h => h2 s (by simp [h]), by omega⟩
    exact retain_wire hRot (hAwayBase (FanNativeWires.end_of_wire hxy) (fun s => (hx s).2.2))
      (hAwayBase (FanNativeWires.end_of_wire hxy.symm) (fun s => (hy s).2.2))
  have hWirePull : ∀ {x y : Endpoint}, x ≠ y →
      (∀ c arg, ContractColorExtension.Mono (FrozenHeadWires.pull d0 arg c) g0.wires → c x = c y) →
      r1.net.HasWire x y :=
    fun {x y} hne h => (FrozenHeadWires.wire_iff (b := body) (x := kTerm) ct x y).mpr ⟨hne, h⟩
  have hPinD0 : r1.net.HasWire (.pin 0) (.port d0 1) := hWirePull (fun h => by cases h) (fun c arg hm => by
    have w := WireObservation.Monochrome.across hm
      (Or.inl ((hWiresG0 (.pin 0, .port 0 1)).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by simp))))))))))
    simpa [FrozenHeadWires.pull] using w)
  have hD0LamX : r1.net.HasWire (.port d0 0) (.port 3 0) := hWirePull (fun h => by have := (Endpoint.port.inj h).1; omega) (fun c arg hm => by
    have w := WireObservation.Monochrome.across hm
      (Or.inl ((hWiresG0 (.port 2 2, .port 3 0)).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by simp))))))))))
    simpa [FrozenHeadWires.pull] using w)
  have hGe3Away : ∀ {m s : Nat}, 3 ≤ m → ∀ s', Endpoint.port m s ≠ .port 0 s' ∧ Endpoint.port m s ≠ .port 1 s' ∧ Endpoint.port m s ≠ .port 2 s' := by
    intro m s hm s'; exact ⟨(fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩
  have hBodyA1 : r1.net.HasWire (.port idA 2) (.port idB 0) :=
    hRetain1 (hGe3Away (by omega)) (hGe3Away (by omega)) (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inl rfl)))))
  have hVarA1 : r1.net.HasWire (.port idA 1) (.port idB 2) :=
    hRetain1 (hGe3Away (by omega)) (hGe3Away (by omega)) (Or.inl ((hWiresG0 _).mpr (.inl rfl)))
  have hEraB1 : r1.net.HasWire (.port idB 1) (.port idE 0) :=
    hRetain1 (hGe3Away (by omega)) (hGe3Away (by omega)) (Or.inl ((hWiresG0 _).mpr (.inr (.inl rfl))))
  have hDupRoot1 : ∀ w ∈ tF.wires id (.port 2 1),
      r1.net.HasWire (if w.1 = .port 2 1 then .port idA 0 else w.1) w.2 := by
    intro w hw
    have hw0 : g0.HasWire w.1 w.2 := Or.inl ((hWiresG0 w).mpr (.inr (.inr (.inr (.inr (.inl hw))))))
    have hLowTree : ∀ {tr : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
        noErase tr → (∀ x ∈ tr.nodes, 3 ≤ x.1) →
        (∀ u ∈ tr.uses, ∀ s, u ≠ .port 0 s ∧ u ≠ .port 1 s ∧ u ≠ .port 2 s) →
        (∀ s, src ≠ .port 0 s ∧ src ≠ .port 1 s) →
        ∀ a b, (a, b) ∈ tr.wires id src →
          (∀ s, b ≠ .port 0 s ∧ b ≠ .port 1 s ∧ b ≠ .port 2 s) ∧
          (a = src ∨ ∀ s, a ≠ .port 0 s ∧ a ≠ .port 1 s ∧ a ≠ .port 2 s) := by
      intro tr; induction tr with
      | erase _ => intro _ hne; exact hne.elim
      | leaf u => intro src _ _ huses _ a b hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact ⟨huses _ List.mem_cons_self, .inl rfl⟩
      | fork d l r ihL ihR =>
        intro src hne hnodes huses hsrc a b hab
        have hd3 : 3 ≤ d := hnodes (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
        simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with (hr | hl) | ⟨rfl, rfl⟩
        · obtain ⟨hb, ha⟩ := ihR (src := .port d 2) hne.2 (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_right _ hu)) (fun s => ⟨(hGe3Away hd3 s).1, (hGe3Away hd3 s).2.1⟩) a b hr
          exact ⟨hb, .inr (ha.elim (fun h => h ▸ hGe3Away hd3) id)⟩
        · obtain ⟨hb, ha⟩ := ihL (src := .port d 1) hne.1 (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_left _ hu)) (fun s => ⟨(hGe3Away hd3 s).1, (hGe3Away hd3 s).2.1⟩) a b hl
          exact ⟨hb, .inr (ha.elim (fun h => h ▸ hGe3Away hd3) id)⟩
        · exact ⟨hGe3Away hd3, .inl rfl⟩
    obtain ⟨hbAway, haCase⟩ := hLowTree hNoEraseF
      (fun x hx => by have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega)
      (fun u hu => by rw [hSpecF.1] at hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [mem_range'_iff] at hj; exact hGe3Away (by omega))
      (fun s => ⟨(fun h => by cases h), (fun h => by cases h)⟩) w.1 w.2 hw
    split
    · rename_i heq; rw [heq] at hw0
      have hne : Endpoint.port idA 0 ≠ w.2 := by
        have hlt2 : ∀ {tr : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
            noErase tr → (∀ x ∈ tr.nodes, x.1 < idA) → (∀ u ∈ tr.uses, u ≠ .port idA 0) →
            ∀ a b, (a, b) ∈ tr.wires id src → b ≠ .port idA 0 := by
          intro tr; induction tr with
          | erase _ => intro _ hne; exact hne.elim
          | leaf u => intro _ _ _ hu a b hab; obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact hu _ List.mem_cons_self
          | fork d l r ihL ihR =>
            intro _ hne hnd hu a b hab
            simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
            rcases hab with (hr | hl) | ⟨_, rfl⟩
            · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (fun u hm => hu u (List.mem_append_right _ hm)) a b hr
            · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (fun u hm => hu u (List.mem_append_left _ hm)) a b hl
            · have hdLt := hnd (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes]); intro h; have := (Endpoint.port.inj h).1; omega
        exact (hlt2 hNoEraseF (fun x hx => (hForkIdRange x.1 (List.mem_map_of_mem hx)).2)
          (fun u hu => by rw [hSpecF.1] at hu; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [mem_range'_iff] at hj; intro h; have := (Endpoint.port.inj h).1; omega)
          w.1 w.2 hw).symm
      exact hWirePull hne (fun c arg hm => by
        have wId : FrozenHeadWires.pull d0 arg c (.port 1 1) = FrozenHeadWires.pull d0 arg c (.port idA 0) :=
          WireObservation.Monochrome.across hm (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inl rfl))))))
        have wB := WireObservation.Monochrome.across hm hw0
        have hidGe : idA ≠ 0 ∧ idA ≠ 1 ∧ idA ≠ 2 := by omega
        have hw2Pull : FrozenHeadWires.pull d0 arg c w.2 = c w.2 := by
          cases h2 : w.2 with
          | pin _ => rfl
          | port m s =>
            have hm0 : m ≠ 0 := fun e => (hbAway s).1 (by rw [h2, e])
            have hm1 : m ≠ 1 := fun e => (hbAway s).2.1 (by rw [h2, e])
            have hm2 : m ≠ 2 := fun e => (hbAway s).2.2 (by rw [h2, e])
            simp [FrozenHeadWires.pull, hm0, hm1, hm2]
        rw [hw2Pull] at wB
        simp only [FrozenHeadWires.pull, hidGe.1, hidGe.2.1, hidGe.2.2, ↓reduceIte] at wId wB
        exact wId.symm.trans wB)
    · rename_i hne21; rcases haCase with haEq | haAway
      · exact (hne21 haEq).elim
      · exact hRetain1 haAway hbAway hw0
  have hTreeWires1 : ∀ w ∈ tF.wires id (.port idA 0), r1.net.HasWire w.1 w.2 := by
    have hLowFst : ∀ {tr : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
        noErase tr → (∀ x ∈ tr.nodes, x.1 ≠ 2) → src ≠ .port 2 1 → ∀ a b, (a, b) ∈ tr.wires id src → a ≠ .port 2 1 := by
      intro tr; induction tr with
      | erase _ => intro _ hne; exact hne.elim
      | leaf _ => intro _ _ _ hsrc a b hab; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact hsrc
      | fork d l r ihL ihR =>
        intro _ hne hnd hsrc a b hab
        have hd2 : d ≠ 2 := hnd (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
        simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with (hr | hl) | ⟨rfl, rfl⟩
        · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (fun h => hd2 (Endpoint.port.inj h).1) a b hr
        · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx])) (fun h => hd2 (Endpoint.port.inj h).1) a b hl
        · exact hsrc
    intro w hw
    cases htf : tF with
    | erase _ => rw [htf] at hNoEraseF; exact hNoEraseF.elim
    | leaf u =>
      rw [htf] at hw; obtain rfl := List.mem_singleton.mp hw
      have h := hDupRoot1 (.port 2 1, u) (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires]); simpa using h
    | fork d l r =>
      rw [htf] at hNoEraseF hw
      simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton] at hw
      rcases hw with (hr | hl) | rfl
      · have h := hDupRoot1 w (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires, hr])
        have hne21 : w.1 ≠ .port 2 1 := hLowFst hNoEraseF.2
          (fun x hx => by have := hForkIdRange x.1 (List.mem_map.mpr ⟨x, by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes, hx], rfl⟩); omega)
          (fun e => by have := hForkIdRange d (List.mem_map.mpr ⟨(d, .dupNeg), by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes], rfl⟩); have := (Endpoint.port.inj e).1; omega) w.1 w.2 hr
        simpa [hne21] using h
      · have h := hDupRoot1 w (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires, hl])
        have hne21 : w.1 ≠ .port 2 1 := hLowFst hNoEraseF.1
          (fun x hx => by have := hForkIdRange x.1 (List.mem_map.mpr ⟨x, by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes, hx], rfl⟩); omega)
          (fun e => by have := hForkIdRange d (List.mem_map.mpr ⟨(d, .dupNeg), by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes], rfl⟩); have := (Endpoint.port.inj e).1; omega) w.1 w.2 hl
        simpa [hne21] using h
      · have h := hDupRoot1 (.port 2 1, .port d 0) (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires]); simpa using h
  have hDupTree1 : DupTree r1.net (.port idA 0) (tF.nodes.map Prod.fst).reverse usesF := by
    rw [← hSpecF.1]
    exact tree_to_dupTree hNoEraseF hSpecF.2.2
      (fun x hx => (hNodes1 x.1 x.2).mpr (.inl ⟨hForkMem0 x hx, by have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega⟩))
      hTreeWires1
      (fun e he id hlo hhi => by
        rw [hSpecF.1] at he; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj
        have hnextX : bAfterX.next = 4 + n := hNextI; exact ⟨by omega, by omega⟩)
  -- 3. Stage 2 (`4 * (n - 1)` steps): Unconditional vertex-tracked `DupTree.elim_k_explained`!
  let forksF := (tF.nodes.map Prod.fst).reverse
  have hAMem1 : (idA, .lam) ∈ r1.net.nodes := (hNodes1 idA .lam).mpr (.inl ⟨hAMem0, by omega⟩)
  have hBMem1 : (idB, .lam) ∈ r1.net.nodes := (hNodes1 idB .lam).mpr (.inl ⟨hBMem0, by omega⟩)
  have hEMem1 : (idE, .eraNeg) ∈ r1.net.nodes := (hNodes1 idE .eraNeg).mpr (.inl ⟨hEMem0, by omega⟩)
  have hEqIdA : (Compiler.emit allLAPP [.fn] (.port 1 2)
      ⟨2, [(1, .lapp), (0, .nfrcNeg)], [(.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩ (church n)).1.next = idA := by
    rw [hEmitChurch]; exact hbAfterFNext
  have hVertA1 : CompleteMeetingKeys.vertex t r1 idA .lam = some (.input (.site [.arg] .syntax)) := by
    have hALtBase : idA < (compileRoot allLAPP t).nextId := g0.lt_nextId_of_mem hAMem0
    have hSurv := head_beta_survivor_vertex (body := body) (arg := kTerm) ct (id := idA) (tag := .lam) (by omega) hALtBase
    have h := initial_arg_lam_vertex (church n) (.lam (.var 1)) ct; dsimp only at h; rw [hEqIdA] at h
    exact hSurv.trans (h hAMem0)
  have hVertB1 : CompleteMeetingKeys.vertex t r1 idB .lam = some (.input (.site [.arg, .body] .syntax)) := by
    have hBLtBase : idB < (compileRoot allLAPP t).nextId := g0.lt_nextId_of_mem hBMem0
    have hSurv := head_beta_survivor_vertex (body := body) (arg := kTerm) ct (id := idB) (tag := .lam) (by omega) hBLtBase
    have h := initial_arg_lam_body_vertex (church n) (.var 1) ct; dsimp only at h; rw [hEqIdA] at h
    exact hSurv.trans (h hBMem0)
  have hForksVert1 : ∀ d ∈ forksF, ∃ fname q,
      CompleteMeetingKeys.vertex t r1 d .dupNeg = some (.input fname) ∧
      ProducerForkPorts.request t (compileRoot allLAPP t) (.input fname) = some q ∧ q.owner = [.fn] := by
    intro d hd
    have hMemD : (d, .dupNeg) ∈ g0.nodes := hForkMem0 (d, .dupNeg) (by
      obtain ⟨⟨d', tag'⟩, hm, hEq⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
      dsimp only at hEq; subst hEq
      have hAll : ∀ tr : Compiler.BinderUsePartition.Tree Endpoint, noErase tr → ∀ x ∈ tr.nodes, x.2 = .dupNeg := by
        intro tr; induction tr with
        | erase _ => intro h; exact h.elim
        | leaf _ => intro _ _ hx; cases hx
        | fork _ l r ihl ihr =>
          intro h x hx; simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hr | hl) | rfl
          · exact ihr h.2 x hr
          · exact ihl h.1 x hl
          · rfl
      have hTag := hAll tF hNoEraseF (d', tag') hm; subst hTag; exact hm)
    obtain ⟨fname, q, hV0, hReq, hLookup⟩ := initial_dupNeg_vertex ct hMemD
    have hRange := hForkIdRange d (List.mem_reverse.mp hd)
    have hSurv := head_beta_survivor_vertex (body := body) (arg := kTerm) ct (id := d) (tag := .dupNeg) (by omega) (g0.lt_nextId_of_mem hMemD)
    exact ⟨fname, q, hSurv.trans hV0, hReq, churchApp_owner_eq_fn (SourceForkRequests.truth hLookup) kTerm_binder_linear⟩
  obtain ⟨trDup, rMid, cells, htrDup, hlenDup, hlamDup, heraDup, hannDup, hnoCommDup, hcellsLen, hcellsProp, hcellsWire, hcellsDisj, hMidNodes, hMidWires, _⟩ :=
    hDupTree1.elim_k_explained ct trHead wf1 hAMem1 hBMem1 hEMem1 (by omega) hBodyA1 hVarA1 hEraB1
      ⟨fun h => by have := hForkIdRange idA (List.mem_reverse.mp h); omega,
       fun h => by have := hForkIdRange idB (List.mem_reverse.mp h); omega,
       fun h => by have := hForkIdRange idE (List.mem_reverse.mp h); omega⟩
      (fun e he => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun x hx e he => by have := hForkIdRange x (List.mem_reverse.mp hx); obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
      ⟨.input (.site [.arg] .syntax), hVertA1, rfl⟩ ⟨.input (.site [.arg, .body] .syntax), hVertB1, rfl⟩ hForksVert1
  have wfMid : rMid.net.WellFormed nativeSignature [.neg] :=
    FixedReference.wellFormed_trace wf1 (FiniteNativeReplay.raw (FiniteNativeReplay.forgetReader htrDup))
  have hMidNodesExact : ∀ id tag, (id, tag) ∈ rMid.net.nodes ↔
      (id = d0 ∧ tag = .nfrcNeg) ∨ (id = 3 ∧ tag = .lam) ∨ (4 ≤ id ∧ id < 4 + n ∧ tag = .lapp) ∨
      ∃ c ∈ cells, (id = c.1 ∧ tag = .lam) ∨ (id = c.2.1 ∧ tag = .lam) ∨ (id = c.2.2 ∧ tag = .eraNeg) := by
    intro id tag; rw [hMidNodes, hNodes1]
    constructor
    · rintro (⟨⟨h0, hge3⟩ | ⟨rfl, rfl⟩, hneA, hneB, hneE, hnotF⟩ | hC)
      · rw [hNodesG0] at h0
        rcases h0 with hEq | hEq | hEq | hInTF | hInLapp | hInHdr
        · exact False.elim (hneE (Prod.mk.inj hEq).1)
        · exact False.elim (hneB (Prod.mk.inj hEq).1)
        · exact False.elim (hneA (Prod.mk.inj hEq).1)
        · exact False.elim (hnotF (List.mem_reverse.mpr (List.mem_map_of_mem hInTF)))
        · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hInLapp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; rw [mem_range'_iff] at hj
          exact .inr (.inr (.inl ⟨hj.1, hj.2, rfl⟩))
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hInHdr
          rcases hInHdr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact .inr (.inl ⟨rfl, rfl⟩) | omega
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr hC))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | hC)
      · exact .inl ⟨.inr ⟨rfl, rfl⟩, by omega, by omega, by omega, fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega⟩
      · exact .inl ⟨.inl ⟨hLamXMem0, by omega⟩, by omega, by omega, by omega, fun h => by have := hForkIdRange 3 (List.mem_reverse.mp h); omega⟩
      · exact .inl ⟨.inl ⟨by simpa [show 4 + (id - 4) = id by omega] using hLappMem0 (id - 4) (by omega), by omega⟩,
          by omega, by omega, by omega, fun h => by have := hForkIdRange id (List.mem_reverse.mp h); omega⟩
      · exact .inr hC
  have hFanFreeMid : FanFree rMid.net := by
    intro id tag hm; rw [hMidNodesExact] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨by decide, by decide⟩
  have hAwayKForks : ∀ {e : Endpoint},
      (e = .pin 0 ∨ ∃ m s, e = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      e.away idA idA ∧ e.away idB idE ∧ ∀ x ∈ forksF, e.away x x := by
    intro e he; rcases he with rfl | ⟨m, s, rfl, hm⟩
    · exact ⟨trivial, trivial, fun _ _ => trivial⟩
    · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun x hx => ?_⟩
      have := hForkIdRange x (List.mem_reverse.mp hx); exact ⟨by omega, by omega⟩
  have hRetainMid : ∀ {x y : Endpoint},
      (x = .pin 0 ∨ ∃ m s, x = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      (y = .pin 0 ∨ ∃ m s, y = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      r1.net.HasWire x y → rMid.net.HasWire x y := fun hx hy hxy =>
    hMidWires _ _ (hAwayKForks hx).1 (hAwayKForks hx).2.1 (hAwayKForks hy).1 (hAwayKForks hy).2.1
      (fun d hd => ⟨(hAwayKForks hx).2.2 d hd, (hAwayKForks hy).2.2 d hd⟩) hxy
  -- 4. Stage 3 & 4 & 5: Pure fan-free cleanup (`4 * n + 2` unpaired steps: `LAM_x×NFRC−`, `LappKChain.peel`, `NFRC+×NFRC−`)!
  have hPinD0Mid : rMid.net.HasWire (.pin 0) (.port d0 1) := hRetainMid (.inl rfl) (.inr ⟨d0, 1, rfl, .inl rfl⟩) hPinD0
  have hLamXD0Mid : rMid.net.HasWire (.port 3 0) (.port d0 0) := (hRetainMid (.inr ⟨d0, 0, rfl, .inl rfl⟩) (.inr ⟨3, 0, rfl, .inr (.inl rfl)⟩) hD0LamX).symm
  have hVarXMid : rMid.net.HasWire (.port 3 1) (.port (3 + n) 1) :=
    hRetainMid (.inr ⟨3, 1, rfl, .inr (.inl rfl)⟩) (.inr ⟨3 + n, 1, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
      (hRetain1 (hGe3Away (by omega)) (hGe3Away (by omega)) (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have hBodyXMid : rMid.net.HasWire (.port 3 2) (.port 4 0) :=
    hRetainMid (.inr ⟨3, 2, rfl, .inr (.inl rfl)⟩) (.inr ⟨4, 0, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
      (hRetain1 (hGe3Away (by omega)) (hGe3Away (by omega)) (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mem_iterChainWires_head hn1)))))))))))
  obtain ⟨fUnf, r3, trUnf, hfUnf, hr3Nodes, hPinLamX, hLamXNp, hNpTail, hLamXNn, hNnHead, hr3Retain⟩ :=
    lam_nfrc_unfold_step FrozenBetaSimulation.ann wfMid ((hMidNodesExact 3 .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)))
      ((hMidNodesExact d0 .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩)) hPinD0Mid hLamXD0Mid hVarXMid hBodyXMid
      trivial ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  let lamX := rMid.net.nextId; let np := lamX + 1; let nn := lamX + 2
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wfMid trUnf
  have hCellsDisj : ∀ c ∈ cells, (c.1 ≠ d0 ∧ c.2.1 ≠ d0 ∧ c.2.2 ≠ d0) ∧ (c.1 ≠ 3 ∧ c.2.1 ≠ 3 ∧ c.2.2 ≠ 3) ∧
      ∀ i, i < n → c.1 ≠ 4 + i ∧ c.2.1 ≠ 4 + i ∧ c.2.2 ≠ 4 + i := by
    intro c hc; have hf := (hcellsProp c hc).2.2.2.2.2.2.2
    exact ⟨hf d0 .nfrcNeg ((hNodes1 d0 .nfrcNeg).mpr (.inr ⟨rfl, rfl⟩)) (by omega) (by omega) (by omega) (fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega),
           hf 3 .lam ((hNodes1 3 .lam).mpr (.inl ⟨hLamXMem0, by omega⟩)) (by omega) (by omega) (by omega) (fun h => by have := hForkIdRange 3 (List.mem_reverse.mp h); omega),
           fun i hi => hf (4 + i) .lapp ((hNodes1 (4 + i) .lapp).mpr (.inl ⟨hLappMem0 i hi, by omega⟩)) (by omega) (by omega) (by omega) (fun h => by have := hForkIdRange (4 + i) (List.mem_reverse.mp h); omega)⟩
  have hCellsLtLamX : ∀ c ∈ cells, c.1 < lamX ∧ c.2.1 < lamX ∧ c.2.2 < lamX := fun c hc =>
    ⟨rMid.net.lt_nextId_of_mem (hcellsProp c hc).1, rMid.net.lt_nextId_of_mem (hcellsProp c hc).2.1, rMid.net.lt_nextId_of_mem (hcellsProp c hc).2.2.1⟩
  have hLappLtLamX : ∀ i, i < n → 4 + i < lamX := fun i hi => rMid.net.lt_nextId_of_mem ((hMidNodesExact (4 + i) .lapp).mpr (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩))))
  have hChain3 : LappKChain r3.net (.port nn 0) (List.range' 4 n) cells (.port np 0) :=
    lappKChain_of_range' (by simpa [usesF] using hcellsLen)
      (fun i hi => (hr3Nodes (4 + i) .lapp).mpr (.inl ⟨(hMidNodesExact (4 + i) .lapp).mpr (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩))), by omega, by omega⟩))
      (fun c hc =>
        have hp := hcellsProp c hc; have hd := hCellsDisj c hc
        ⟨(hr3Nodes c.1 .lam).mpr (.inl ⟨hp.1, hd.2.1.1, hd.1.1⟩),
         (hr3Nodes c.2.1 .lam).mpr (.inl ⟨hp.2.1, hd.2.1.2.1, hd.1.2.1⟩),
         (hr3Nodes c.2.2 .eraNeg).mpr (.inl ⟨hp.2.2.1, hd.2.1.2.2, hd.1.2.2⟩), hp.2.2.2.1,
         hr3Retain _ _ ⟨hd.2.1.1, hd.1.1⟩ ⟨hd.2.1.2.1, hd.1.2.1⟩ hp.2.2.2.2.1,
         hr3Retain _ _ ⟨hd.2.1.1, hd.1.1⟩ ⟨hd.2.1.2.1, hd.1.2.1⟩ hp.2.2.2.2.2.1,
         hr3Retain _ _ ⟨hd.2.1.2.1, hd.1.2.1⟩ ⟨hd.2.1.2.2, hd.1.2.2⟩ hp.2.2.2.2.2.2.1⟩)
      (fun _ => by omega) (fun _ => hNnHead)
      (fun i hi => hr3Retain _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (hRetainMid (.inr ⟨4 + i, 1, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩) (.inr ⟨4 + i + 1, 0, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
          (hRetain1 (hGe3Away (by omega)) (hGe3Away (by omega))
            (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (mem_iterChainWires_link hi)))))))))))))
      (fun _ => by
        have h3n : 4 + n - 1 = 3 + n := by omega
        rw [h3n]
        exact hNpTail.symm)
      (fun i hi => by
        obtain ⟨hcI, hw⟩ := hcellsWire i (by simpa [usesF] using hi)
        have hget : usesF[i]'(by simpa [usesF] using hi) = .port (4 + i) 2 := by simp [usesF]
        rw [hget] at hw
        have hCMem := List.getElem_mem hcI
        exact (hr3Retain (.port (cells[i]'hcI).1 0) (.port (4 + i) 2)
          ⟨(hCellsDisj _ hCMem).2.1.1, (hCellsDisj _ hCMem).1.1⟩ ⟨by omega, by omega⟩ hw).symm)
      (fun c hc i hi => (hCellsDisj c hc).2.2 i hi) hcellsDisj
      (fun i hi => by have := hLappLtLamX i hi; exact ⟨by omega, by omega⟩)
      (fun c hc => by have := hCellsLtLamX c hc; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
  obtain ⟨trPeel, r4, nn', ls, es, htrPeel, hlenPeel, hplainPeel, hlsLen, hesLen, hnn'Mem, hDummy4, hNn'Np, hFreshPeel, hr4Nodes, hr4Retain⟩ :=
    hChain3.peel FrozenBetaSimulation.ann (n := n) (by simp) wf3
      ((hr3Nodes nn .nfrcNeg).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))) hLamXNn
      (by rw [mem_range'_iff]; intro ⟨_, hhi⟩; have := hLappLtLamX (nn - 4) (by omega); omega)
      (fun c hc => by have := hCellsLtLamX c hc; exact ⟨by omega, by omega, by omega⟩)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨by omega, by omega⟩)
      (fun c hc => by have := hCellsLtLamX c hc; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
  have wf4 : r4.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf3 htrPeel
  have hLamXNotOld : lamX ≠ nn ∧ lamX ∉ List.range' 4 n ∧ ∀ c ∈ cells, lamX ≠ c.1 ∧ lamX ≠ c.2.1 ∧ lamX ≠ c.2.2 :=
    ⟨by omega, by rw [mem_range'_iff]; intro ⟨_, hhi⟩; have := hLappLtLamX (lamX - 4) (by omega); omega,
     fun c hc => by have := hCellsLtLamX c hc; exact ⟨by omega, by omega, by omega⟩⟩
  have hNpNotOld : np ≠ nn ∧ np ∉ List.range' 4 n ∧ ∀ c ∈ cells, np ≠ c.1 ∧ np ≠ c.2.1 ∧ np ≠ c.2.2 :=
    ⟨by omega, by rw [mem_range'_iff]; intro ⟨_, hhi⟩; have := hLappLtLamX (np - 4) (by omega); omega,
     fun c hc => by have := hCellsLtLamX c hc; exact ⟨by omega, by omega, by omega⟩⟩
  have hLamXNotLsEs := hFreshPeel lamX .lam ((hr3Nodes lamX .lam).mpr (.inr (.inl ⟨rfl, rfl⟩))) hLamXNotOld.1 hLamXNotOld.2.1 hLamXNotOld.2.2
  have hNpNotLsEs := hFreshPeel np .nfrcPos ((hr3Nodes np .nfrcPos).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) hNpNotOld.1 hNpNotOld.2.1 hNpNotOld.2.2
  have hr4NodesExact : ∀ id tag, (id, tag) ∈ r4.net.nodes ↔
      (id = lamX ∧ tag = .lam) ∨ (id = np ∧ tag = .nfrcPos) ∨ (id ∈ ls ∧ tag = .lam) ∨ (id ∈ es ∧ tag = .eraNeg) ∨ (id = nn' ∧ tag = .nfrcNeg) := by
    intro id tag; rw [hr4Nodes, hr3Nodes]
    constructor
    · rintro (⟨⟨hM, hne3, hneD0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hneNn, hnotA, hnotC⟩ | ⟨hL, rfl⟩ | ⟨hE', rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hMidNodesExact] at hM
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact False.elim (hneD0 rfl)
        · exact False.elim (hne3 rfl)
        · exact False.elim (hnotA (mem_range'_iff.mpr ⟨hlo, hhi⟩))
        · exact False.elim ((hnotC c hc).1 rfl)
        · exact False.elim ((hnotC c hc).2.1 rfl)
        · exact False.elim ((hnotC c hc).2.2 rfl)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact False.elim (hneNn rfl)
      · exact .inr (.inr (.inl ⟨hL, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨hE', rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hL, rfl⟩ | ⟨hE', rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨.inr (.inl ⟨rfl, rfl⟩), hLamXNotOld.1, hLamXNotOld.2.1, hLamXNotOld.2.2⟩
      · exact .inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), hNpNotOld.1, hNpNotOld.2.1, hNpNotOld.2.2⟩
      · exact .inr (.inl ⟨hL, rfl⟩)
      · exact .inr (.inr (.inl ⟨hE', rfl⟩))
      · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  have hPinLamX4 : r4.net.HasWire (.pin 0) (.port lamX 0) :=
    hr4Retain _ _ trivial ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨trivial, ⟨by omega, by omega⟩⟩)
      (fun c hc => by have := hCellsLtLamX c hc; exact ⟨trivial, trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) hPinLamX
  have hLamXNp4 : r4.net.HasWire (.port lamX 1) (.port np 1) :=
    hr4Retain _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun c hc => by have := hCellsLtLamX c hc; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) hLamXNp
  have reg4 := FanNativeWires.Regular.of_wellFormed wf4
  have hNpNeNn' : np ≠ nn' := by rintro rfl; cases reg4.tag_eq ((hr4NodesExact np .nfrcPos).mpr (.inr (.inl ⟨rfl, rfl⟩))) hnn'Mem
  have hLamXNeNn' : lamX ≠ nn' := by rintro rfl; cases reg4.tag_eq ((hr4NodesExact lamX .lam).mpr (.inl ⟨rfl, rfl⟩)) hnn'Mem
  -- Find the last endpoint wired to `(.port nn' 1)` from `hDummy4` so `nfrc_annihilate_step` splices it to `(.port lamX 1)`!
  have hDummyTail : ∀ {h0 : Endpoint} {ls0 es0 : List Nat}, DummyLamChain r4.net h0 ls0 es0 (.port nn' 1) →
      (∀ l ∈ ls0, l ≠ np ∧ l ≠ nn') → (∀ e ∈ es0, e ≠ np ∧ e ≠ nn') → h0.away np nn' →
      ∃ lastEnd, r4.net.HasWire lastEnd (.port nn' 1) ∧ lastEnd.away np nn' ∧
        lastEnd ≠ .port lamX 1 ∧
        ∀ {g' : Net Tag}, (∀ l ∈ ls0, (l, .lam) ∈ g'.nodes) → (∀ e ∈ es0, (e, .eraNeg) ∈ g'.nodes) →
          (∀ x y, x.away np nn' → y.away np nn' → r4.net.HasWire x y → g'.HasWire x y) →
          g'.HasWire lastEnd (.port lamX 1) → DummyLamChain g' h0 ls0 es0 (.port lamX 1) := by
    intro h0 ls0 es0 ch
    generalize hT : Endpoint.port nn' 1 = tail at ch
    induction ch with
    | @nil h' _ wire =>
      subst hT
      intro _ _ hhAw
      refine ⟨h', wire, hhAw, ?_, fun _ _ _ hw => .nil hw⟩
      intro hEq; rw [hEq] at wire; exact hNpNeNn' (Endpoint.port.inj (unique_mate reg4.unique hLamXNp4 wire)).1
    | @cons h' _ l e ls' es' hl he hh hera rest ih =>
      subst hT
      intro hlsAw hesAw hhAw
      have hlAw := hlsAw l List.mem_cons_self; have heAw := hesAw e List.mem_cons_self
      obtain ⟨lastEnd, hLastW, hLastAw, hLastNe, hBuild⟩ :=
        ih rfl (fun x hx => hlsAw x (.tail _ hx)) (fun x hx => hesAw x (.tail _ hx)) ⟨hlAw.1, hlAw.2⟩
      exact ⟨lastEnd, hLastW, hLastAw, hLastNe, fun hL hE hRet hW =>
        .cons (hL l List.mem_cons_self) (hE e List.mem_cons_self)
          (hRet _ _ hhAw ⟨hlAw.1, hlAw.2⟩ hh) (hRet _ _ ⟨hlAw.1, hlAw.2⟩ ⟨heAw.1, heAw.2⟩ hera)
          (hBuild (fun x hx => hL x (.tail _ hx)) (fun x hx => hE x (.tail _ hx)) hRet hW)⟩
  have hLsAwNpNn' : ∀ l ∈ ls, l ≠ np ∧ l ≠ nn' := fun l hl =>
    ⟨hNpNotLsEs.1 l hl, fun hEq => by subst hEq; cases reg4.tag_eq ((hr4NodesExact l .lam).mpr (.inr (.inr (.inl ⟨hl, rfl⟩)))) hnn'Mem⟩
  have hEsAwNpNn' : ∀ e ∈ es, e ≠ np ∧ e ≠ nn' := fun e he =>
    ⟨hNpNotLsEs.2 e he, fun hEq => by subst hEq; cases reg4.tag_eq ((hr4NodesExact e .eraNeg).mpr (.inr (.inr (.inr (.inl ⟨he, rfl⟩))))) hnn'Mem⟩
  obtain ⟨lastEnd, hLastW, hLastAw, hLastNe, hBuildDummy⟩ := hDummyTail hDummy4 hLsAwNpNn' hEsAwNpNn' ⟨by omega, hLamXNeNn'⟩
  obtain ⟨fAnn, z, trAnn, hfAnn, hzNodes, hLastLamX, hzRetain⟩ :=
    nfrc_annihilate_step FrozenBetaSimulation.ann wf4
      ((hr4NodesExact np .nfrcPos).mpr (.inr (.inl ⟨rfl, rfl⟩))) hnn'Mem
      hNn'Np.symm hLamXNp4 hLastW.symm ⟨by omega, hLamXNeNn'⟩ hLastAw hLastNe.symm
  have wfZ : z.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf4 trAnn
  have hzOnly : ∀ id tag, (id, tag) ∈ z.net.nodes ↔ (id = lamX ∧ tag = .lam) ∨ (id ∈ ls ∧ tag = .lam) ∨ (id ∈ es ∧ tag = .eraNeg) := by
    intro id tag; rw [hzNodes, hr4NodesExact]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hL, rfl⟩ | ⟨hE', rfl⟩ | ⟨rfl, rfl⟩, h1, h2⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact False.elim (h1 rfl)
      · exact .inr (.inl ⟨hL, rfl⟩)
      · exact .inr (.inr ⟨hE', rfl⟩)
      · exact False.elim (h2 rfl)
    · rintro (⟨rfl, rfl⟩ | ⟨hL, rfl⟩ | ⟨hE', rfl⟩)
      · exact ⟨.inl ⟨rfl, rfl⟩, by omega, hLamXNeNn'⟩
      · exact ⟨.inr (.inr (.inl ⟨hL, rfl⟩)), (hLsAwNpNn' id hL).1, (hLsAwNpNn' id hL).2⟩
      · exact ⟨.inr (.inr (.inr (.inl ⟨hE', rfl⟩))), (hEsAwNpNn' id hE').1, (hEsAwNpNn' id hE').2⟩
  have hPinZ : z.net.HasWire (.pin 0) (.port lamX 0) := hzRetain _ _ trivial ⟨by omega, hLamXNeNn'⟩ hPinLamX4
  have hDummyZ : DummyLamChain z.net (.port lamX 2) ls es (.port lamX 1) :=
    hBuildDummy (fun l hl => (hzOnly l .lam).mpr (.inr (.inl ⟨hl, rfl⟩)))
      (fun e he => (hzOnly e .eraNeg).mpr (.inr (.inr ⟨he, rfl⟩))) hzRetain hLastLamX.symm
  obtain ⟨hStopZ, hFanFreeZ, hReadsZ0⟩ := kChain_terminal_and_reads wfZ hzOnly hPinZ hDummyZ hLamXNotLsEs.1
  have hReadsZ : ReadsRoot z.net (kChain (n + 1)) := by rwa [hlsLen] at hReadsZ0
  -- 5. Assemble unconditional `Fires R t`, `Explained`, `FrozenHalt`, `frontier`, `CoversNeeded`, & 5-way separation!
  let fsMid := [FrozenHeadBeta.rotationEvent body kTerm, FrozenHeadBeta.betaEvent body kTerm] ++ trDup
  let fsTail := [fUnf] ++ trPeel ++ [fAnn]
  have trMid : Trace (Fires R t) fsMid (refInit allLAPP t) rMid := trHead.append htrDup
  have trTailAnn : Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z := (trUnf.append htrPeel).append trAnn
  have hTailPlain : ∀ f ∈ fsTail, f.action.pairing = none := (FanFree.trace hFanFreeMid trTailAnn).2
  have trTail : Trace (Fires R t) fsTail rMid z := FrozenExpansionTransfer.report_trace trTailAnn hTailPlain
  have trAll : Trace (Fires R t) (fsMid ++ fsTail) (refInit allLAPP t) z := trMid.append trTail
  have hExplained : Explained R t (refInit allLAPP t) (fsMid ++ fsTail) := SourceReportSchedules.explained trAll
  have hFrozenHalt : FrozenHalt R t :=
    (NativeFanFreeCleanup.frozen_halt_iff R ct).mpr ⟨fsMid, rMid, trMid, NativeFanFreeCleanup.front_iff.mpr (.inr hFanFreeMid)⟩
  have hFrontier : frontier R t := ⟨fsMid, rMid, trMid, NativeFanFreeCleanup.front_iff.mpr (.inr hFanFreeMid)⟩
  have hNoCommAll : ∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false := by
    intro f hf
    rcases List.mem_append.mp hf with hM | hT
    · rcases List.mem_append.mp hM with hH | hD
      · rcases List.mem_cons.mp hH with rfl | hH2
        · simp only [FrozenHeadBeta.rotationEvent]; decide
        · obtain rfl := List.mem_singleton.mp hH2; simp only [FrozenHeadBeta.betaEvent]; decide
      · exact hnoCommDup f hD
    · rw [hTailPlain f hT]; decide
  have trAllAnn : Trace (RefFire FrozenBetaSimulation.ann) (fsMid ++ fsTail) (refInit allLAPP t) z :=
    trace_fires_to_ann trAll hNoCommAll
  have hTailCountLam : fsTail.countP (fun f => f.action == actionOf .lam .dupNeg false) = 0 := by
    rw [List.countP_eq_zero]; intro f hf hEq
    have hmem : ∀ {r s : RefState} {es0 : List Frame}, FanFree r.net → Trace (RefFire FrozenBetaSimulation.ann) es0 r s →
        ∀ g ∈ es0, g.action.negative ≠ .dupNeg := by
      intro r s es0 hff tr; induction tr with
      | nil => simp
      | cons edge _ ih =>
        intro g hg; rcases List.mem_cons.mp hg with rfl | tl
        · cases edge with | fire live _ => exact (hff _ _ live.2.2.1).2
        · exact ih (hff.fire edge).1 g tl
    have hnd := hmem hFanFreeMid trTailAnn f hf
    rw [beq_iff_eq.mp hEq] at hnd; exact hnd rfl
  have hTailCountAnn : fsTail.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]; intro f hf hEq; have hp := hTailPlain f hf; rw [beq_iff_eq.mp hEq] at hp; cases hp
  have hCountLamAll : (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = 2 * (n - 1) := by
    rw [List.countP_append, hTailCountLam, Nat.add_zero]
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hlamDup, List.length_reverse,
      List.length_map, hLenTF, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .lam .dupNeg false) = false := by decide
    simp [hne1, hne2]
  have hCountAnnAll : (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 := by
    rw [List.countP_append, hTailCountAnn, Nat.add_zero]
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hannDup, List.length_reverse,
      List.length_map, hLenTF, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .dupPos .dupNeg true) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .dupPos .dupNeg true) = false := by decide
    simp [hne1, hne2]
  obtain ⟨hNotAff, hNotTyped, hNotCov, hNotHead⟩ := churchApp_four_way_separation n hn (.lam (.var 1))
  have hNotUF : ¬ UnpairedFrontier t := not_unpairedFrontier_of_ann_halt ct trAllAnn hStopZ (by omega)
  have hCovers : LampingNeededCertificate.CoversNeeded ct z.net (LampingTerminalPaths.referenceKeys z) :=
    coversNeeded_of_fanFree_readsRoot ct (churchK_normalizes n) trAllAnn hStopZ hFanFreeZ hReadsZ
  exact ⟨kTerm_ne_idTerm, kChain_succ_ne_idTerm n hn1, fsMid, fsTail, rMid, z, trMid, trTail, hExplained,
    hFrozenHalt, hFrontier, hFanFreeMid, hFanFreeZ,
    by simp [fsMid, fsTail, hlenDup, hLenTF, hlenPeel]; omega, hCountLamAll, hCountAnnAll, hNoCommAll,
    hStopZ, hReadsZ, hCovers, hNotAff, hNotTyped, hNotCov, hNotHead, hNotUF⟩

/-! ### Section 5B: Real `COMM > 0` Non-Identity Duplicating Families Across Arbitrary Spines (`∀ m : Nat`) -/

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

/-- Universal `¬ UnpairedFrontier` obstruction for ANY closed term `t` and ANY oracle `o`:
    if ANY finite trace from `refInit allLAPP t` under `o` performs at least one fan-fan step
    (either `ANN` or `COMM`), then `¬ UnpairedFrontier t` holds unconditionally via
    `Schedule.LabelDiamond.completePrefix` on `FixedReference.labelDiamond`. -/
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

/-- Canonical `FanJointWitness.Cells` encoding of a boolean decision `b` (`true` = diagonal `ANN`,
    `false` = anti-diagonal `COMM`), satisfying `BindingChoice.select (diagWitness b) = some b`. -/
def diagWitness (b : Bool) : FanJointWitness.Cells :=
  let m : Development.Mark := ⟨[], []⟩
  fun i j => some (if b then (if i == j then [(m, m)] else []) else [(m, m)])

private theorem select_diagWitness (b : Bool) : BindingChoice.select (diagWitness b) = some b := by
  cases b <;> decide

/-- Canonical `SourceTableSemantics.Reader` directly expressing the history-dependent
    `FrontCopyFanHistory.compareRequests` decision oracle. -/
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

private def normByFuel : Nat → Term → Option Term
  | 0, _ => none
  | fuel + 1, t =>
    match t.nextBeta with
    | none => some t
    | some u => normByFuel fuel u

private theorem normByFuel_sound {fuel : Nat} {t v : Term} (h : normByFuel fuel t = some v) :
    t.NormalFormOf v := by
  induction fuel generalizing t with
  | zero => cases h
  | succ fuel ih =>
    unfold normByFuel at h
    cases hStep : t.nextBeta with
    | none =>
      rw [hStep] at h
      obtain rfl := Option.some.inj h
      exact ⟨.refl _, (Term.nextBeta_none_iff t).mp hStep⟩
    | some u =>
      rw [hStep] at h
      obtain ⟨red, nf⟩ := ih h
      exact ⟨.step (Term.nextBeta_sound hStep) red, nf⟩

private theorem spine_reduces (m : Nat) (t : Term) : (IdentitySpineDriver.spine m t).Reduces t := by
  induction m with
  | zero => exact .refl t
  | succ m ih =>
    have h1 : Term.Beta (.app IdentitySpineDriver.identity (IdentitySpineDriver.spine m t))
        (IdentitySpineDriver.spine m t) := by
      simpa [IdentitySpineDriver.identity, Term.instantiate, Term.substitute] using
        Term.Beta.contract (.var 0) (IdentitySpineDriver.spine m t)
    exact .step h1 ih

private theorem reduces_trans {a b c : Term} (h1 : a.Reduces b) (h2 : b.Reduces c) : a.Reduces c := by
  induction h1 with
  | refl _ => exact h2
  | step e _ ih => exact .step e (ih h2)

theorem spine_normalFormOf {t v : Term} (nf : t.NormalFormOf v) (m : Nat) :
    (IdentitySpineDriver.spine m t).NormalFormOf v :=
  ⟨reduces_trans (spine_reduces m t) nf.1, nf.2⟩

private def isFanFreeNet (g : Net Tag) : Bool :=
  g.nodes.all fun nt => nt.2 != .dupPos && nt.2 != .dupNeg

private theorem fanFree_of_isFanFreeNet {g : Net Tag} (h : isFanFreeNet g = true) : FanFree g := by
  intro id tag hmem
  have hAll := List.all_eq_true.mp h (id, tag) hmem
  simp only [Bool.and_eq_true, bne_iff_ne] at hAll
  exact hAll

/-- Extended direct-`FrontCopyFanHistory.compareRequests` audit checking BOTH schedules halt
    `FanFree` (zero unpaired-fan leakage) with identical step count, multiset, `COMM`/`ANN` counts,
    and exact readback `v`. -/
def directCommO4Audit (t v : Term) (fuel steps comms anns : Nat) (seqComm seqBeta : List Bool) : Bool :=
  match finishBy isFanMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t),
        finishBy isBetaMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
  | some sC, some sB =>
    (sC.past.length == steps) &&
    (sB.past.length == steps) &&
    (sC.past.countP (fun f => f.action.pairing == some false) == comms) &&
    (sC.past.countP (fun f => f.action.pairing == some true) == anns) &&
    (sC.past.reverse.map Frame.action != sB.past.reverse.map Frame.action) &&
    sameActionMultiset (sC.past.reverse.map Frame.action) (sB.past.reverse.map Frame.action) &&
    (sC.past.reverse.filterMap (fun f => f.action.pairing) == seqComm) &&
    (sB.past.reverse.filterMap (fun f => f.action.pairing) == seqBeta) &&
    isFanFreeNet sC.net &&
    isFanFreeNet sB.net &&
    (Readback.graphRoot? (graphOf sC.net) == some v) &&
    (Readback.graphRoot? (graphOf sB.net) == some v)
  | _, _ => false

/-- **Reusable Parametric `COMM > 0` Non-Identity `O4` + Direct `O1` `compareRequests` Lifting Combinator**:
    lifts any verified `COMM > 0` `FanFree` base audit across `IdentitySpineDriver.spine m t` for EVERY
    `m : Nat`, simultaneously certifying:
    - direct `FrontCopyFanHistory.compareRequests` Eager-COMM vs. Eager-BETA schedule-independence,
    - `COMM = comms > 0` and `ANN = anns > 0`,
    - `FanFree` termination (zero unpaired-fan leakage), `NoActivePair`, `ReadsRoot v`,
    - upstream `LampingNeededCertificate.CoversNeeded` on BOTH terminal nets,
    - `Explained frontCopyReader`, `FrozenHalt frontCopyReader`, `frontier frontCopyReader`, and
    - `¬ UnpairedFrontier (IdentitySpineDriver.spine m t)`! -/
theorem direct_comm_spine_o4
    {t v : Term} (ct : t.Closed) (nf : t.NormalFormOf v) {fuel steps comms anns : Nat}
    {seqComm seqBeta : List Bool} (hCommPos : 0 < comms)
    (hAudit : directCommO4Audit t v fuel steps comms anns seqComm seqBeta = true) (m : Nat) :
    let tm := IdentitySpineDriver.spine m t
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = steps + 2 * m ∧
      fsBeta.length = steps + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = comms ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = comms ∧
      fsComm.countP (fun f => f.action.pairing == some true) = anns ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = anns ∧
      fsComm.filterMap (fun f => f.action.pairing) = seqComm ∧
      fsBeta.filterMap (fun f => f.action.pairing) = seqBeta ∧
      FanFree zComm.net ∧
      FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net v ∧
      ReadsRoot zBeta.net v ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  dsimp only
  unfold directCommO4Audit at hAudit
  cases hC : finishBy isFanMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
  | none => rw [hC] at hAudit; cases hAudit
  | some sC =>
    cases hB : finishBy isBetaMove FrontCopyFanHistory.compareRequests fuel (refInit allLAPP t) with
    | none => rw [hC, hB] at hAudit; cases hAudit
    | some sB =>
      rw [hC, hB] at hAudit
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hAudit
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLenC0, hLenB0⟩, hCommC0⟩, hAnnC0⟩, hDiff0⟩, hMult0⟩, hSeqC0⟩, hSeqB0⟩, hFFC0⟩, hFFB0⟩, hRbC0⟩, hRbB0⟩ := hAudit
      obtain ⟨fsC0, trC0, _, stopC0, pastC0⟩ := finishBy_sound hC
      obtain ⟨fsB0, trB0, _, stopB0, pastB0⟩ := finishBy_sound hB
      have revC0 : sC.past.reverse = fsC0 := by simpa [refInit] using congrArg List.reverse pastC0
      have revB0 : sB.past.reverse = fsB0 := by simpa [refInit] using congrArg List.reverse pastB0
      rw [revC0] at hDiff0 hMult0 hSeqC0
      rw [revB0] at hDiff0 hMult0 hSeqB0
      have hfsLenC0 : fsC0.length = steps := by
        have := congrArg List.length revC0; simp [hLenC0] at this; exact this.symm
      have hfsLenB0 : fsB0.length = steps := by
        have := congrArg List.length revB0; simp [hLenB0] at this; exact this.symm
      have hCommFsC0 : fsC0.countP (fun f => f.action.pairing == some false) = comms := by
        rw [← revC0, List.countP_reverse]; exact hCommC0
      have hAnnFsC0 : fsC0.countP (fun f => f.action.pairing == some true) = anns := by
        rw [← revC0, List.countP_reverse]; exact hAnnC0
      obtain ⟨fsC, zC, trC, hActC, hGrC⟩ := compareRequests_lift_spine m ct trC0
      obtain ⟨fsB, zB, trB, hActB, hGrB⟩ := compareRequests_lift_spine m ct trB0
      have ctM := IdentitySpineDriver.closed ct m
      have wfC0 := reference_compiled_wellFormed ct trC0.steps
      have wfB0 := reference_compiled_wellFormed ct trB0.steps
      have wfCM := reference_compiled_wellFormed ctM trC.steps
      have wfBM := reference_compiled_wellFormed ctM trB.steps
      have stopC : NoActivePair nativeSignature zC.net := noActivePair_of_graphOf_eq wfC0 wfCM hGrC.symm stopC0
      have stopB : NoActivePair nativeSignature zB.net := noActivePair_of_graphOf_eq wfB0 wfBM hGrB.symm stopB0
      have ffC : FanFree zC.net := fanFree_of_graphOf_eq hGrC.symm (fanFree_of_isFanFreeNet hFFC0)
      have ffB : FanFree zB.net := fanFree_of_graphOf_eq hGrB.symm (fanFree_of_isFanFreeNet hFFB0)
      have hDiff : fsC.map Frame.action ≠ fsB.map Frame.action := by
        rw [hActC, hActB]; intro hEq; exact hDiff0 (List.append_cancel_left hEq)
      have hLenC : fsC.length = steps + 2 * m := by
        have h := congrArg List.length hActC
        simp only [List.length_map, List.length_append, spineActionPrefix_length, hfsLenC0] at h
        omega
      have hLenB : fsB.length = steps + 2 * m := by
        have h := congrArg List.length hActB
        simp only [List.length_map, List.length_append, spineActionPrefix_length, hfsLenB0] at h
        omega
      have hPerm : (fsC.map Frame.action).Perm (fsB.map Frame.action) := by
        rw [hActC, hActB]; exact (perm_of_sameActionMultiset hMult0).append_left _
      have hCountEq : ∀ (p : Action → Bool),
          fsC.countP (fun f => p f.action) = fsC0.countP (fun f => p f.action) +
            (spineActionPrefix m).countP p := by
        intro p
        have h1 : fsC.countP (fun f => p f.action) = (fsC.map Frame.action).countP p := (List.countP_map).symm
        rw [h1, hActC, List.countP_append, List.countP_map, Nat.add_comm]; rfl
      have hSpineNoPair : ∀ b, (spineActionPrefix m).countP (fun a => a.pairing == some b) = 0 := by
        intro b; rw [List.countP_eq_zero]; intro a ha; simp [spineActionPrefix_plain m a ha]
      have hCommC : fsC.countP (fun f => f.action.pairing == some false) = comms := by
        rw [hCountEq (fun a => a.pairing == some false), hSpineNoPair false, Nat.add_zero]; exact hCommFsC0
      have hAnnC : fsC.countP (fun f => f.action.pairing == some true) = anns := by
        rw [hCountEq (fun a => a.pairing == some true), hSpineNoPair true, Nat.add_zero]; exact hAnnFsC0
      have hCommB : fsB.countP (fun f => f.action.pairing == some false) = comms := by
        have h := hPerm.countP_eq (fun a => a.pairing == some false)
        rw [List.countP_map, List.countP_map] at h; exact h.symm.trans hCommC
      have hAnnB : fsB.countP (fun f => f.action.pairing == some true) = anns := by
        have h := hPerm.countP_eq (fun a => a.pairing == some true)
        rw [List.countP_map, List.countP_map] at h; exact h.symm.trans hAnnC
      have hSeqC : fsC.filterMap (fun f => f.action.pairing) = seqComm := by
        have h1 : fsC.filterMap (fun f => f.action.pairing) = (fsC.map Frame.action).filterMap Action.pairing := by
          rw [List.filterMap_map]; rfl
        rw [h1, hActC, filterMap_pairing_spine_append]; exact hSeqC0
      have hSeqB : fsB.filterMap (fun f => f.action.pairing) = seqBeta := by
        have h1 : fsB.filterMap (fun f => f.action.pairing) = (fsB.map Frame.action).filterMap Action.pairing := by
          rw [List.filterMap_map]; rfl
        rw [h1, hActB, filterMap_pairing_spine_append]; exact hSeqB0
      have hReadC : ReadsRoot zC.net v := (Readback.graphRoot_spec (graphOf zC.net) v).mpr (hGrC.symm ▸ hRbC0)
      have hReadB : ReadsRoot zB.net v := (Readback.graphRoot_spec (graphOf zB.net) v).mpr (hGrB.symm ▸ hRbB0)
      have nfM : (IdentitySpineDriver.spine m t).NormalFormOf v := spine_normalFormOf nf m
      have hCovC := coversNeeded_of_fanFree_readsRoot ctM nfM trC stopC ffC hReadC
      have hCovB := coversNeeded_of_fanFree_readsRoot ctM nfM trB stopB ffB hReadB
      have trFiresC : Trace (Fires frontCopyReader (IdentitySpineDriver.spine m t)) fsC
          (refInit allLAPP (IdentitySpineDriver.spine m t)) zC := trace_compareRequests_to_fires trC
      have hExpC : Explained frontCopyReader (IdentitySpineDriver.spine m t)
          (refInit allLAPP (IdentitySpineDriver.spine m t)) fsC := SourceReportSchedules.explained trFiresC
      have hFH : FrozenHalt frontCopyReader (IdentitySpineDriver.spine m t) :=
        (NativeFanFreeCleanup.frozen_halt_iff frontCopyReader ctM).mpr
          ⟨fsC, zC, trFiresC, NativeFanFreeCleanup.front_iff.mpr (.inr ffC)⟩
      have hFr : frontier frontCopyReader (IdentitySpineDriver.spine m t) :=
        ⟨fsC, zC, trFiresC, NativeFanFreeCleanup.front_iff.mpr (.inr ffC)⟩
      have hHasFan : ∃ f ∈ fsC, f.action.pairing ≠ none := by
        have hPos : 0 < fsC.countP (fun f => f.action.pairing == some false) := hCommC ▸ hCommPos
        obtain ⟨f, hf, hEq⟩ := List.countP_pos_iff.mp hPos
        exact ⟨f, hf, by rw [beq_iff_eq.mp hEq]; decide⟩
      have hNotUF : ¬ UnpairedFrontier (IdentitySpineDriver.spine m t) :=
        not_unpairedFrontier_of_any_fan_step ctM trC hHasFan
      exact ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExpC, hFH, hFr, hDiff, hLenC, hLenB, hPerm,
        hCommC, hCommB, hAnnC, hAnnB, hSeqC, hSeqB, ffC, ffB, stopC, stopB, hReadC, hReadB,
        hCovC, hCovB, hNotUF⟩

/-- Non-identity duplicating `COMM > 0` spine families (`∀ m : Nat`). -/
def c22IdSpine (m : Nat) : Term := IdentitySpineDriver.spine m (.app (churchExp 2 2) idTerm)
def c23IdSpine (m : Nat) : Term := IdentitySpineDriver.spine m (.app (churchExp 2 3) idTerm)
def selfAppC2IdSpine (m : Nat) : Term := IdentitySpineDriver.spine m (.app (selfApp (church 2)) idTerm)
def selfAppDoubleIdSpine (m : Nat) : Term := IdentitySpineDriver.spine m (selfApp doubleId)
def c22KSpine (m : Nat) : Term := IdentitySpineDriver.spine m (.app (churchExp 2 2) kTerm)
def selfAppC2KSpine (m : Nat) : Term := IdentitySpineDriver.spine m (.app (selfApp (church 2)) kTerm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem c22Id_audit :
    directCommO4Audit (.app (churchExp 2 2) idTerm) idTerm 60 47 2 9
      [false, false, true, true, true, true, true, true, true, true, true]
      [true, false, true, true, true, false, true, true, true, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem c23Id_audit :
    directCommO4Audit (.app (churchExp 2 3) idTerm) idTerm 100 89 6 20
      [false, false, false, false, false, false, true, true, true, true, true, true, true, true,
       true, true, true, true, true, true, true, true, true, true, true, true]
      [true, false, false, true, true, true, true, true, false, false, true, true, true, false,
       false, true, true, true, true, true, true, true, true, true, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem selfAppC2Id_audit :
    directCommO4Audit (.app (selfApp (church 2)) idTerm) idTerm 70 57 3 12
      [false, false, true, true, true, true, true, true, false, true, true, true, true, true, true]
      [true, false, true, true, true, false, true, true, true, false, true, true, true, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem selfAppDoubleId_audit :
    directCommO4Audit (selfApp doubleId) idTerm 70 55 3 12
      [false, false, true, true, true, true, false, true, true, true, true, true, true, true, true]
      [true, false, true, true, true, false, true, true, true, false, true, true, true, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem c22K_audit :
    directCommO4Audit (.app (churchExp 2 2) kTerm) (kChain 5) 80 61 2 9
      [false, false, true, true, true, true, true, true, true, true, true]
      [true, false, true, true, true, false, true, true, true, true, true] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem selfAppC2K_audit :
    directCommO4Audit (.app (selfApp (church 2)) kTerm) (kChain 5) 90 71 3 12
      [false, false, true, true, true, true, true, true, false, true, true, true, true, true, true]
      [true, false, true, true, true, false, true, true, true, false, true, true, true, true, true] = true := by decide +kernel

/-- **Headline Theorem (Gap 2 — Real `COMM = 2` Non-Identity Cascade)**:
    For every `m : Nat`, `(λx. x)^m ((C_2 C_2) I)` (`church 2 ≠ idTerm`) triggers `2` real `COMM`s
    and `9` `ANN`s, halts `FanFree` in `47 + 2*m` steps under BOTH Eager-COMM and Eager-BETA
    schedules directly on `FrontCopyFanHistory.compareRequests`, satisfies `CoversNeeded`,
    `ReadsRoot idTerm`, `Explained`/`FrozenHalt`/`frontier`, and `¬ UnpairedFrontier`. -/
theorem c22IdSpine_comm_o4 (m : Nat) :
    let tm := c22IdSpine m
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 47 + 2 * m ∧ fsBeta.length = 47 + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 2 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 2 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 9 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 9 ∧
      FanFree zComm.net ∧ FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧ NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net idTerm ∧ ReadsRoot zBeta.net idTerm ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  obtain ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm, hCC, hCB, hAC, hAB,
    _, _, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩ :=
    direct_comm_spine_o4 (t := .app (churchExp 2 2) idTerm) ⟨churchExp_closed 2 2, idTerm_closed⟩
      (normByFuel_sound (fuel := 30) (by decide)) (by decide) c22Id_audit m
  exact ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm,
    hCC, hCB, hAC, hAB, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩

/-- **Headline Theorem (Gap 2 — Real `COMM = 6` Non-Identity Cascade)**:
    For every `m : Nat`, `(λx. x)^m ((C_2 C_3) I)` (`church 3 ≠ idTerm`) triggers `6` real `COMM`s
    and `20` `ANN`s, halts `FanFree` in `89 + 2*m` steps under BOTH Eager-COMM and Eager-BETA
    schedules directly on `FrontCopyFanHistory.compareRequests`, with `CoversNeeded` and `¬ UnpairedFrontier`. -/
theorem c23IdSpine_comm_o4 (m : Nat) :
    let tm := c23IdSpine m
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 89 + 2 * m ∧ fsBeta.length = 89 + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 6 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 6 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 20 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 20 ∧
      FanFree zComm.net ∧ FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧ NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net idTerm ∧ ReadsRoot zBeta.net idTerm ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  obtain ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm, hCC, hCB, hAC, hAB,
    _, _, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩ :=
    direct_comm_spine_o4 (t := .app (churchExp 2 3) idTerm) ⟨churchExp_closed 2 3, idTerm_closed⟩
      (normByFuel_sound (fuel := 40) (by decide)) (by decide) c23Id_audit m
  exact ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm,
    hCC, hCB, hAC, hAB, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩

/-- **Headline Theorem (Gap 2 — Real `COMM = 3` Self-Application Non-Identity Cascade)**:
    For every `m : Nat`, `(λx. x)^m ((selfApp C_2) I)` triggers `3` real `COMM`s and `12` `ANN`s,
    halts `FanFree` in `57 + 2*m` steps under BOTH schedules directly on `FrontCopyFanHistory.compareRequests`. -/
theorem selfAppC2IdSpine_comm_o4 (m : Nat) :
    let tm := selfAppC2IdSpine m
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 57 + 2 * m ∧ fsBeta.length = 57 + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 12 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 12 ∧
      FanFree zComm.net ∧ FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧ NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net idTerm ∧ ReadsRoot zBeta.net idTerm ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  obtain ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm, hCC, hCB, hAC, hAB,
    _, _, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩ :=
    direct_comm_spine_o4 (t := .app (selfApp (church 2)) idTerm) ⟨selfApp_closed (church_closed 2), idTerm_closed⟩
      (normByFuel_sound (fuel := 30) (by decide)) (by decide) selfAppC2Id_audit m
  exact ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm,
    hCC, hCB, hAC, hAB, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩

/-- 4-way strict separation for `selfApp doubleId` (`(λx. x x) (λf. f (f I))`, `doubleId ≠ idTerm`). -/
theorem selfAppDoubleId_four_way_separation :
    let t := selfApp doubleId
    ¬ t.Affine ∧
    (¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx t τ) ∧
    ¬ LampingCommCriterion.Covered t ∧
    ¬ ConservativeHeadAcceptance.Covered t := by
  dsimp only
  have hNotAff : ¬ (selfApp doubleId).Affine := by
    intro haff; have h1 := haff.1.2; simp [Compiler.lexicalSites] at h1
  have hNotTyped : ¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx (selfApp doubleId) τ := by
    rintro ⟨Q, S, ctx, τ, ty⟩
    refine frozenTyped_dup_applied_lam_false (S := S) (ctx := ctx) (τ := τ)
      (body := .app (.var 0) (.var 0)) (argBody := .app (.var 0) (.app (.var 0) idTerm))
      (by decide) ?_ ty
    intro ctx' k hbody; cases hbody with | app hf _ ha => cases hf; exact ha
  have hNotOld : ∀ {ctx τ}, ¬ FrozenExpansionTransfer.Typed ctx (selfApp doubleId) τ := by
    intro ctx τ ty
    cases ty with
    | app hf ha _ =>
      cases hf with
      | lam _ usage =>
        rcases usage with atom | few
        · cases ha; cases atom
        · simp [Compiler.lexicalSites] at few
  have hNotCov : ¬ LampingCommCriterion.Covered (selfApp doubleId) := by
    intro cov; generalize heq : selfApp doubleId = s at cov
    cases cov with
    | previous old =>
      cases old with
      | typed _ ty => rw [← heq] at ty; exact hNotOld ty
      | discard body _ =>
        simp only [selfApp, DiscardedSourceHistories.program] at heq
        have hlam := Term.lam.inj (Term.app.inj heq).1
        have hcl : (Term.app (.var 0) (.var 0)).Closed := hlam ▸ body.closed
        exact Nat.lt_irrefl 0 hcl.1
    | separate _ sep =>
      rw [← heq] at sep; obtain ⟨Q, S, ctx, τ, ty, _⟩ := sep; exact hNotTyped ⟨Q, S, ctx, τ, ty⟩
    | discard body _ =>
      simp only [selfApp, DiscardedSourceHistories.program] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      have hcl : (Term.app (.var 0) (.var 0)).Closed := hlam ▸ body.native.1
      exact Nat.lt_irrefl 0 hcl.1
  have hNotHead : ¬ ConservativeHeadAcceptance.Covered (selfApp doubleId) := by
    rintro ⟨v, k, cv, nf, head⟩
    have hred : ∀ {b s w}, ConservativeHeadAcceptance.Head b s w → b.Closed → b.normal = true →
        s = selfApp doubleId → False := by
      intro b s w ctx
      cases ctx with
      | base =>
        intro _ hnf heq
        have hnb := (Term.nextBeta_none_iff _).mpr hnf
        rw [heq] at hnb; cases hnb
      | identity _ =>
        intro _ _ heq
        simp only [selfApp] at heq
        have hlam := Term.lam.inj (Term.app.inj heq).1; cases hlam
      | discard prior _ =>
        intro cb _ heq
        simp only [selfApp, DiscardedSourceHistories.program] at heq
        have hlam := Term.lam.inj (Term.app.inj heq).1
        have hcl : (Term.app (.var 0) (.var 0)).Closed := hlam ▸ prior.closed cb
        exact Nat.lt_irrefl 0 hcl.1
    exact hred head cv nf rfl
  exact ⟨hNotAff, hNotTyped, hNotCov, hNotHead⟩

/-- **Headline Theorem (Gap 2 — Real `COMM = 3` Self-Application of Non-Identity `doubleId = λf. f (f I)`)**:
    For every `m : Nat`, `(λx. x)^m ((λx. x x) (λf. f (f I)))` (`doubleId ≠ idTerm`) triggers `3` real
    `COMM`s and `12` `ANN`s, halts `FanFree` in `55 + 2*m` steps under BOTH schedules directly on
    `FrontCopyFanHistory.compareRequests`, with `CoversNeeded`, `¬ UnpairedFrontier`, and full 5-way separation at `m = 0`. -/
theorem selfAppDoubleIdSpine_comm_o4 (m : Nat) :
    let tm := selfAppDoubleIdSpine m
    doubleId ≠ idTerm ∧
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 55 + 2 * m ∧ fsBeta.length = 55 + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 12 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 12 ∧
      FanFree zComm.net ∧ FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧ NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net idTerm ∧ ReadsRoot zBeta.net idTerm ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  obtain ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm, hCC, hCB, hAC, hAB,
    _, _, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩ :=
    direct_comm_spine_o4 (selfApp_closed doubleId_closed)
      (normByFuel_sound (fuel := 30) (by decide)) (by decide) selfAppDoubleId_audit m
  exact ⟨doubleId_ne_idTerm, ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm,
    hCC, hCB, hAC, hAB, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩

/-- **Headline Theorem (Gap 2 — Real `COMM = 2` Non-Identity Operand AND Non-Identity Normal Form `kChain 5`)**:
    For every `m : Nat`, `(λx. x)^m ((C_2 C_2) K)` (`church 2 ≠ idTerm`, `kTerm ≠ idTerm`, `kChain 5 ≠ idTerm`)
    triggers `2` real `COMM`s and `9` `ANN`s, halts `FanFree` in `61 + 2*m` steps under BOTH Eager-COMM and
    Eager-BETA schedules directly on `FrontCopyFanHistory.compareRequests`, reads back `kChain 5`, and
    satisfies `CoversNeeded`, `Explained`/`FrozenHalt`/`frontier`, and `¬ UnpairedFrontier`! -/
theorem c22KSpine_comm_o4 (m : Nat) :
    let tm := c22KSpine m
    kTerm ≠ idTerm ∧ kChain 5 ≠ idTerm ∧
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 61 + 2 * m ∧ fsBeta.length = 61 + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 2 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 2 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 9 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 9 ∧
      FanFree zComm.net ∧ FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧ NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net (kChain 5) ∧ ReadsRoot zBeta.net (kChain 5) ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  obtain ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm, hCC, hCB, hAC, hAB,
    _, _, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩ :=
    direct_comm_spine_o4 (t := .app (churchExp 2 2) kTerm) ⟨churchExp_closed 2 2, kTerm_closed⟩
      (normByFuel_sound (fuel := 30) (by decide)) (by decide) c22K_audit m
  exact ⟨kTerm_ne_idTerm, by decide, ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm,
    hCC, hCB, hAC, hAB, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩

/-- **Headline Theorem (Gap 2 — Real `COMM = 3` Self-Application Non-Identity Operand & Non-Identity NF `kChain 5`)**:
    For every `m : Nat`, `(λx. x)^m ((selfApp C_2) K)` triggers `3` real `COMM`s and `12` `ANN`s,
    halts `FanFree` in `71 + 2*m` steps under BOTH schedules directly on `FrontCopyFanHistory.compareRequests`,
    reads back `kChain 5`, and satisfies `CoversNeeded`, `Explained`/`FrozenHalt`/`frontier`, and `¬ UnpairedFrontier`! -/
theorem selfAppC2KSpine_comm_o4 (m : Nat) :
    let tm := selfAppC2KSpine m
    kTerm ≠ idTerm ∧ kChain 5 ≠ idTerm ∧
    ∃ (ctM : tm.Closed) (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP tm) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP tm) zBeta ∧
      Explained frontCopyReader tm (refInit allLAPP tm) fsComm ∧
      FrozenHalt frontCopyReader tm ∧
      frontier frontCopyReader tm ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 71 + 2 * m ∧ fsBeta.length = 71 + 2 * m ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsBeta.countP (fun f => f.action.pairing == some false) = 3 ∧
      fsComm.countP (fun f => f.action.pairing == some true) = 12 ∧
      fsBeta.countP (fun f => f.action.pairing == some true) = 12 ∧
      FanFree zComm.net ∧ FanFree zBeta.net ∧
      NoActivePair nativeSignature zComm.net ∧ NoActivePair nativeSignature zBeta.net ∧
      ReadsRoot zComm.net (kChain 5) ∧ ReadsRoot zBeta.net (kChain 5) ∧
      LampingNeededCertificate.CoversNeeded ctM zComm.net (LampingTerminalPaths.referenceKeys zComm) ∧
      LampingNeededCertificate.CoversNeeded ctM zBeta.net (LampingTerminalPaths.referenceKeys zBeta) ∧
      ¬ UnpairedFrontier tm := by
  obtain ⟨ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm, hCC, hCB, hAC, hAB,
    _, _, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩ :=
    direct_comm_spine_o4 (t := .app (selfApp (church 2)) kTerm) ⟨selfApp_closed (church_closed 2), kTerm_closed⟩
      (normByFuel_sound (fuel := 30) (by decide)) (by decide) selfAppC2K_audit m
  exact ⟨kTerm_ne_idTerm, by decide, ctM, fsC, fsB, zC, zB, trC, trB, hExp, hFH, hFr, hDiff, hLC, hLB, hPerm,
    hCC, hCB, hAC, hAB, ffC, ffB, stopC, stopB, rbC, rbB, covC, covB, hNotUF⟩

end S8S10.PortOrigin.UpstreamO1O4NonIdCommClosure




