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

/-!
# Sprint 29 Track 29I: Parametric `O1` & `O4` Closure for General Duplicating Families

Candidate 101 (`s8s10-cdd101`) extension module compiling live against read-only upstream
`s8s10-bookkeeping` + `lamping` `.olean`s.
-/

namespace S8S10.PortOrigin.UpstreamO1O4GeneralDuplicating

open Schedule (Trace Steps Terminal MaximalRun)
open SourceTableSemantics (Reader Fires Justifies)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open ReachableSourceReference (FrozenHalt ExpansionClosed closedInputs)
open LampingReferenceTraces (AnyFire)
open NativeReferenceCoverage (frontier)
open LampingReportAgreement (StableBindings Ready)
open SourceDecisionView (Site Inputs)
open CommHistoryCompatibility (confirmed)
open ContractWire ContractWire.Connectivity ContractWirePath

/-! ## Section 1: Shared Definitions & Source Normalization / Neededness Alignment -/

/-- Closed identity combinator `λy. y`. -/
def idTerm : Term := .lam (.var 0)

/-- `iter n f x = f (f (... (f x)))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

/-- Church numeral `λf. λx. f^n x`. -/
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

/-- Parametric Church-identity family `C_n I = (λf. λx. f^n x) (λy. y)`. -/
def churchId (n : Nat) : Term := .app (church n) idTerm

/-- Parametric duplicating self-application spine `(λx. x^(k+1)) (λy. y)`.
    At `k = 1`, `selfSpine 1 = (λx. x x) (λy. y)` (`selfApp idTerm`). -/
def selfSpine (k : Nat) : Term := .app (.lam (iter k (.var 0) (.var 0))) idTerm

/-- Binary self-application redex `(λx. x x) v`. -/
def selfApp (v : Term) : Term := .app (.lam (.app (.var 0) (.var 0))) v

theorem selfSpine_one_eq_selfApp : selfSpine 1 = selfApp idTerm := rfl

/-- Unpaired conservative frontier (matching Sprint 28J `UnpairedFrontier`). -/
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

private theorem iter_scoped (n : Nat) (hf : f.Scoped d) (hx : x.Scoped d) : (iter n f x).Scoped d := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

theorem churchId_closed (n : Nat) : (churchId n).Closed :=
  ⟨iter_scoped n (by decide : 1 < 2) (by decide : 0 < 2), Nat.zero_lt_succ _⟩

theorem selfSpine_closed (k : Nat) : (selfSpine k).Closed :=
  ⟨iter_scoped k (by decide : 0 < 1) (by decide : 0 < 1), Nat.zero_lt_succ _⟩

private theorem iter_subst (n : Nat) (f x : Term) (σ : Nat → Term) :
    (iter n f x).substitute σ = iter n (f.substitute σ) (x.substitute σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, Term.substitute, ih]

private theorem iter_id_reduces (n : Nat) (x : Term) : (iter n idTerm x).Reduces x := by
  induction n with
  | zero => exact .refl x
  | succ n ih =>
    have hstep : Term.Beta (.app idTerm (iter n idTerm x)) (iter n idTerm x) := by
      have hb := Term.Beta.contract (.var 0) (iter n idTerm x)
      simpa [idTerm, Term.instantiate, Term.substitute] using hb
    exact .step hstep ih

private theorem reduces_lam {a b : Term} (h : a.Reduces b) : (Term.lam a).Reduces (Term.lam b) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.body e) ih

/-- For every `n : Nat`, `churchId n` β-normalizes to `idTerm`. -/
theorem churchId_normalizes (n : Nat) : (churchId n).NormalFormOf idTerm := by
  have h1 : Term.Beta (churchId n) (.lam (iter n idTerm (.var 0))) := by
    have hb := Term.Beta.contract (.lam (iter n (.var 1) (.var 0))) idTerm
    have hsub : (Term.lam (iter n (.var 1) (.var 0))).instantiate idTerm =
        .lam (iter n idTerm (.var 0)) := by
      simp only [Term.instantiate, Term.substitute, iter_subst]
      rfl
    simpa only [churchId, church, hsub] using hb
  exact ⟨.step h1 (reduces_lam (iter_id_reduces n (.var 0))), rfl⟩

/-- For every `k : Nat`, `selfSpine k` β-normalizes to `idTerm`. -/
theorem selfSpine_normalizes (k : Nat) : (selfSpine k).NormalFormOf idTerm := by
  have h1 : Term.Beta (selfSpine k) (iter k idTerm idTerm) := by
    have hb := Term.Beta.contract (iter k (.var 0) (.var 0)) idTerm
    have hsub : (iter k (.var 0) (.var 0)).instantiate idTerm =
        iter k idTerm idTerm := by
      simp only [Term.instantiate, iter_subst]
      rfl
    simpa only [selfSpine, hsub] using hb
  exact ⟨.step h1 (iter_id_reduces k idTerm), rfl⟩

/-- Parametric `NeededResultSpec` alignment for `churchId n` (`∀ n : Nat`). -/
theorem churchId_needed_result (n : Nat) :
    ∃ h : Lamping.Lambda.HasNF (LampingProjection.encode (churchId n)),
      NeededResultSpec.result (churchId_closed n) h = LampingProjection.encode idTerm :=
  (NeededResultSpec.graph_result_iff (churchId_closed n)).mp
    ((LampingProjection.lampingResult_iff (churchId_closed n)).mpr (churchId_normalizes n))

/-- Parametric `NeededResultSpec` alignment for `selfSpine k` (`∀ k : Nat`). -/
theorem selfSpine_needed_result (k : Nat) :
    ∃ h : Lamping.Lambda.HasNF (LampingProjection.encode (selfSpine k)),
      NeededResultSpec.result (selfSpine_closed k) h = LampingProjection.encode idTerm :=
  (NeededResultSpec.graph_result_iff (selfSpine_closed k)).mp
    ((LampingProjection.lampingResult_iff (selfSpine_closed k)).mpr (selfSpine_normalizes k))

/-! ## Section 2: Parametric 2-Step Identity-Fan Duplication & Arbitrary `DupTree` Elimination -/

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

/-- Core 2-step Identity-Fan Duplication Lemma. -/
theorem identity_dup_ann_two_steps {r : RefState} {p n : Nat} {c1 c2 : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hlam : (p, .lam) ∈ r.net.nodes)
    (hdup : (n, .dupNeg) ∈ r.net.nodes)
    (hmeet : r.net.HasWire (.port p 0) (.port n 0))
    (hself : r.net.HasWire (.port p 1) (.port p 2))
    (hc1 : r.net.HasWire (.port n 1) c1)
    (hc2 : r.net.HasWire (.port n 2) c2)
    (hc1Away : c1.away p n) (hc2Away : c2.away p n) :
    let b := r.net.nextId
    ∃ f1 f2 u,
      Trace (RefFire FrozenBetaSimulation.ann) [f1, f2] r u ∧
      f1.action = actionOf .lam .dupNeg false ∧
      f2.action = actionOf .dupPos .dupNeg true ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ p ∧ id ≠ n) ∨
        (id = b ∧ tag = .lam) ∨ (id = b + 1 ∧ tag = .lam)) ∧
      u.net.HasWire (.port b 0) c1 ∧
      u.net.HasWire (.port b 1) (.port b 2) ∧
      u.net.HasWire (.port (b + 1) 0) c2 ∧
      u.net.HasWire (.port (b + 1) 1) (.port (b + 1) 2) ∧
      (∀ x y, x.away p n → y.away p n → r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only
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
  let mid : RefState :=
    ⟨contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch,
     frameOf FrozenBetaSimulation.ann r p n .lam .dupNeg :: r.past⟩
  have wfMid : mid.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have active2 : ActiveAt nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg :=
    IdentityNativeMeeting.native_active reg active1 hself
  have step2 : RefFire FrozenBetaSimulation.ann mid
      (frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg)
      ⟨contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch,
       frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg :: mid.past⟩ :=
    RefFire.fire active2 ann_patch_eq
  let u : RefState :=
    ⟨contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch,
     frameOf FrozenBetaSimulation.ann mid (b + 2) (b + 3) .dupPos .dupNeg :: mid.past⟩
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
      obtain ⟨t, hmem, _⟩ := reg.declared he
      have hlt := g.lt_nextId_of_mem hmem
      exact ⟨by omega, by omega⟩
  have hc1Fresh : c1.away (b + 2) (b + 3) := hltEnd (FanNativeWires.end_of_wire hc1.symm)
  have hc2Fresh : c2.away (b + 2) (b + 3) := hltEnd (FanNativeWires.end_of_wire hc2.symm)
  have hbEq : b = r.net.nextId := rfl
  refine ⟨_, _, u, .cons step1 (.cons step2 .nil), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem endpoint_away_pair {e : Endpoint} {a b : Nat}
    (ha : e.away a a) (hb : e.away b b) : e.away a b := by
  cases e with
  | pin _ => trivial
  | port m s => exact ⟨ha.1, hb.1⟩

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
  | leaf wire =>
    exact ⟨_, wire, fun id _ hls => hls _ List.mem_cons_self⟩
  | fork _ wire _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, wire, fun id hfs _ => ⟨(hfs _ List.mem_cons_self).symm, (hfs _ List.mem_cons_self).symm⟩⟩

private theorem DupTree.leaf_mem_ends {g : Net Tag} {root : Endpoint} {fs : List Nat} {ls : List Endpoint}
    (t : DupTree g root fs ls) : ∀ e ∈ ls, e ∈ FanNativeWires.ends g.wires := by
  induction t with
  | leaf wire =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact FanNativeWires.end_of_wire wire.symm
  | fork _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro e he
    rcases List.mem_append.mp he with hl | hr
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

/-- Parametric Arbitrary-Size Binary `.dupNeg`-Tree Elimination Theorem:
    When a self-wired identity lambda `(p, .lam)` faces a `DupTree` with `fs.length` forks
    and leaves `ls`, firing `2 * fs.length` steps under `ann` (`fs.length` `LAM × DUP−` +
    `fs.length` `ANN`, `0` `COMM`) eliminates `p` and EVERY fork in `fs`, introduces ZERO
    residual fans, and attaches a dedicated self-wired identity lambda to EVERY leaf
    `e ∈ ls` while retaining all other nodes and away wires untouched. -/
theorem DupTree.elim_identity {r : RefState} {p : Nat} {fs : List Nat} {ls : List Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hlam : (p, .lam) ∈ r.net.nodes)
    (hself : r.net.HasWire (.port p 1) (.port p 2))
    (tree : DupTree r.net (.port p 0) fs ls)
    (hpNotF : p ∉ fs)
    (hpAwayL : ∀ e ∈ ls, e.away p p)
    (hfAwayL : ∀ x ∈ fs, ∀ e ∈ ls, e.away x x) :
    ∃ (trace : List Frame) (u : RefState) (ids : List Nat),
      Trace (RefFire FrozenBetaSimulation.ann) trace r u ∧
      trace.length = 2 * fs.length ∧
      trace.countP (fun f => f.action == actionOf .lam .dupNeg false) = fs.length ∧
      trace.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = fs.length ∧
      (∀ f ∈ trace, f.action.pairing ≠ some false) ∧
      ∃ (hidsLen : ids.length = ls.length),
      (∀ id ∈ ids, (id, .lam) ∈ u.net.nodes ∧
        (∀ k t, (k, t) ∈ r.net.nodes → k ≠ p → k ∉ fs → id ≠ k) ∧
        u.net.HasWire (.port id 1) (.port id 2)) ∧
      (∀ k, (hk : k < ls.length) →
        u.net.HasWire (.port (ids[k]'(hidsLen ▸ hk)) 0) (ls[k]'hk)) ∧
      (∀ id tag, (id, tag) ∈ u.net.nodes ↔
        ((id, tag) ∈ r.net.nodes ∧ id ≠ p ∧ id ∉ fs) ∨ (id ∈ ids ∧ tag = .lam)) ∧
      (∀ x y, x.away p p → y.away p p →
        (∀ d ∈ fs, x.away d d ∧ y.away d d) →
        r.net.HasWire x y → u.net.HasWire x y) := by
  suffices aux : ∀ (m : Nat) (r : RefState) (p : Nat) (fs : List Nat) (ls : List Endpoint),
      fs.length ≤ m →
      r.net.WellFormed nativeSignature [.neg] →
      (p, .lam) ∈ r.net.nodes →
      r.net.HasWire (.port p 1) (.port p 2) →
      DupTree r.net (.port p 0) fs ls →
      p ∉ fs →
      (∀ e ∈ ls, e.away p p) →
      (∀ x ∈ fs, ∀ e ∈ ls, e.away x x) →
      ∃ (trace : List Frame) (u : RefState) (ids : List Nat),
        Trace (RefFire FrozenBetaSimulation.ann) trace r u ∧
        trace.length = 2 * fs.length ∧
        trace.countP (fun f => f.action == actionOf .lam .dupNeg false) = fs.length ∧
        trace.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = fs.length ∧
        (∀ f ∈ trace, f.action.pairing ≠ some false) ∧
        ∃ (hidsLen : ids.length = ls.length),
        (∀ id ∈ ids, (id, .lam) ∈ u.net.nodes ∧
          (∀ k t, (k, t) ∈ r.net.nodes → k ≠ p → k ∉ fs → id ≠ k) ∧
          u.net.HasWire (.port id 1) (.port id 2)) ∧
        (∀ k, (hk : k < ls.length) →
          u.net.HasWire (.port (ids[k]'(hidsLen ▸ hk)) 0) (ls[k]'hk)) ∧
        (∀ id tag, (id, tag) ∈ u.net.nodes ↔
          ((id, tag) ∈ r.net.nodes ∧ id ≠ p ∧ id ∉ fs) ∨ (id ∈ ids ∧ tag = .lam)) ∧
        (∀ x y, x.away p p → y.away p p →
          (∀ d ∈ fs, x.away d d ∧ y.away d d) →
          r.net.HasWire x y → u.net.HasWire x y) from
    aux fs.length r p fs ls (Nat.le_refl _) wf hlam hself tree hpNotF hpAwayL hfAwayL
  intro m
  induction m with
  | zero =>
    intro r p fs ls hm wf hlam hself tree _ _ _
    cases tree with
    | @leaf _ leaf wire =>
      refine ⟨[], r, [p], .nil, rfl, rfl, rfl, by simp, rfl, ?_, ?_, ?_, ?_⟩
      · intro id hid
        obtain rfl := List.mem_singleton.mp hid
        exact ⟨hlam, fun _ _ _ hkp _ => hkp.symm, hself⟩
      · intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact wire
      · intro id tag
        simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton]
        constructor
        · intro hmem
          by_cases h : id = p
          · subst h
            have reg := FanNativeWires.Regular.of_wellFormed wf
            exact .inr ⟨rfl, reg.tag_eq hmem hlam⟩
          · exact .inl ⟨hmem, h⟩
        · rintro (⟨hmem, _⟩ | ⟨rfl, rfl⟩)
          · exact hmem
          · exact hlam
      · intro x y _ _ _ hxy; exact hxy
    | fork => simp at hm
  | succ m ih =>
    intro r p fs ls hm wf hlam hself tree hpNotF hpAwayL hfAwayL
    cases tree with
    | @leaf _ leaf wire =>
      refine ⟨[], r, [p], .nil, rfl, rfl, rfl, by simp, rfl, ?_, ?_, ?_, ?_⟩
      · intro id hid
        obtain rfl := List.mem_singleton.mp hid
        exact ⟨hlam, fun _ _ _ hkp _ => hkp.symm, hself⟩
      · intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact wire
      · intro id tag
        simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_singleton]
        constructor
        · intro hmem
          by_cases h : id = p
          · subst h
            have reg := FanNativeWires.Regular.of_wellFormed wf
            exact .inr ⟨rfl, reg.tag_eq hmem hlam⟩
          · exact .inl ⟨hmem, h⟩
        · rintro (⟨hmem, _⟩ | ⟨rfl, rfl⟩)
          · exact hmem
          · exact hlam
      · intro x y _ _ _ hxy; exact hxy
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
      -- Step 1: 2-step identity duplication on (p, d)
      obtain ⟨f1, f2, u1, tr12, hf1, hf2, hu1Nodes, hb0C1, hbSelf, hb1C2, hb1Self, hu1Wires⟩ :=
        identity_dup_ann_two_steps wf hlam hdup hmeet hself hc1 hc2
          (endpoint_away_pair hc1AwayP hc1AwayD) (endpoint_away_pair hc2AwayP hc2AwayD)
      let b := r.net.nextId
      have wf1 : u1.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf tr12
      have hbNotOld : ∀ id t, (id, t) ∈ r.net.nodes → id ≠ b ∧ id ≠ b + 1 := by
        intro id t hmem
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
        exact ⟨end_away_of_not_mem wf he (fun t hm => (hbNotOld b t hm).1 rfl),
               end_away_of_not_mem wf he (fun t hm => (hbNotOld (b + 1) t hm).2 rfl)⟩
      -- Transport `left` to `u1` rooted at `(.port b 0)`
      have hLeft1 : DupTree u1.net (.port b 0) fl ll := by
        cases left with
        | @leaf _ leafL wireL =>
          have hEq : leafL = c1 := unique_mate (ends_unique wf) wireL hc1
          subst hEq
          exact .leaf hb0C1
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
                  · have hxm := unique_mate reg.unique hxy.symm hmeet
                    rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hself
                    rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                  · have hxm := unique_mate reg.unique hxy.symm hself.symm
                    rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                · rintro rfl
                  have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hdup hxy.symm
                  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  · have hxm := unique_mate reg.unique hxy.symm hmeet.symm
                    rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hwireL
                    rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hc2
                    have hne := hc2AwayOf e (fun z hz h => disjF e he (h ▸ hz))
                      (fun u hu => lAwayR e he u hu)
                    rw [← hxm] at hne
                    rcases hxe with rfl | rfl <;> exact hne.1 rfl
            exact hu1Wires x y hxAway hyAway hxy
          refine .fork ((hu1Nodes dL .dupNeg).mpr (.inl ⟨hdupL, hdLp, hdLd⟩)) (hEq ▸ hb0C1) ?_ ?_
            dLNotL dLNotR disjFL dLAwayL dLAwayR lLAwayR rLAwayL
          · exact leftL.transport (fun id hid hm => hNodesL id (List.mem_append_left _ hid) hm)
              (fun y hy => hIntL _ y ⟨dL, List.mem_cons_self, .inl rfl⟩ hy)
              (fun x y ⟨e, he, hxe⟩ hxy => hIntL x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hxe⟩ hxy)
          · exact rightL.transport (fun id hid hm => hNodesL id (List.mem_append_right _ hid) hm)
              (fun y hy => hIntL _ y ⟨dL, List.mem_cons_self, .inr rfl⟩ hy)
              (fun x y ⟨e, he, hxe⟩ hxy => hIntL x y ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), hxe⟩ hxy)
      -- Step 2: Run IH on left subtree from `u1` with identity lambda `b`
      obtain ⟨trL, u2, idsL, htrL, hlenL, hlamL, hannL, hnoCommL, hidsLenL, hidsPropL, hidsWireL, hu2Nodes, hu2Wires⟩ :=
        ih u1 b fl ll hflLe wf1 hbLam hbSelf hLeft1 hbNotL
          (fun e he => (hEndsR e (left.leaf_mem_ends e he)).1)
          (fun x hx e he => hfAwayL x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) e (List.mem_append_left _ he))
      have wf2 : u2.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf1 htrL
      have hb1Lam2 : (b + 1, .lam) ∈ u2.net.nodes :=
        (hu2Nodes (b + 1) .lam).mpr (.inl ⟨hb1Lam, by omega, hb1NotL⟩)
      have hb1Self2 : u2.net.HasWire (.port (b + 1) 1) (.port (b + 1) 2) :=
        hu2Wires _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun x hx => ⟨⟨fun h => hb1NotL (h ▸ hx), fun h => hb1NotL (h ▸ hx)⟩,
                        ⟨fun h => hb1NotL (h ▸ hx), fun h => hb1NotL (h ▸ hx)⟩⟩)
          hb1Self
      -- Transport `right` to `u2` rooted at `(.port (b + 1) 0)`
      have hRight1 : DupTree u1.net (.port (b + 1) 0) fr lr := by
        cases right with
        | @leaf _ leafR wireR =>
          have hEq : leafR = c2 := unique_mate (ends_unique wf) wireR hc2
          subst hEq
          exact .leaf hb1C2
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
                  · have hxm := unique_mate reg.unique hxy.symm hmeet
                    rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hself
                    rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                  · have hxm := unique_mate reg.unique hxy.symm hself.symm
                    rcases hxe with rfl | rfl <;> exact hep (Endpoint.port.inj hxm).1
                · rintro rfl
                  have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hdup hxy.symm
                  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  · have hxm := unique_mate reg.unique hxy.symm hmeet.symm
                    rcases hxe with rfl | rfl <;> cases hxm
                  · have hxm := unique_mate reg.unique hxy.symm hc1
                    have hne := hc1AwayOf e (fun z hz h => disjF z hz (h ▸ he))
                      (fun u hu => rAwayL e he u hu)
                    rw [← hxm] at hne
                    rcases hxe with rfl | rfl <;> exact hne.1 rfl
                  · have hxm := unique_mate reg.unique hxy.symm hwireR
                    rcases hxe with rfl | rfl <;> cases hxm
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
                · have hne := hc1AwayOf e (fun z hz h => disjF z hz (h ▸ he)) (fun u hu => rAwayL e he u hu)
                  rw [← hxm] at hne; exact hne.1 rfl
                · have hne := hc1AwayOf e (fun z hz h => disjF z hz (h ▸ he)) (fun u hu => rAwayL e he u hu)
                  rw [← hxm] at hne; exact hne.1 rfl
              · have hxm := unique_mate reg1.unique hxy.symm hbSelf
                rw [hxm] at hxAwayB; exact hxAwayB.1 rfl
              · have hxm := unique_mate reg1.unique hxy.symm hbSelf.symm
                rw [hxm] at hxAwayB; exact hxAwayB.1 rfl
          have hyAwayFL : ∀ z ∈ fl, y.away z z := by
            intro z hz
            have reg1 := FanNativeWires.Regular.of_wellFormed wf1
            cases y with
            | pin _ => trivial
            | port m s =>
              suffices m ≠ z from ⟨this, this⟩
              rintro rfl
              rcases hx with rfl | ⟨e, he, hxe⟩
              · have hym := unique_mate reg1.unique hxy hb1C2
                have hne := hc2AwayOf m (fun w hw h => disjF m hz (h ▸ hw)) (fun u hu => lAwayR m hz u hu)
                rw [← hym] at hne; exact hne.1 rfl
              · rcases hLeft1.mate_in_tree wf1 hz hxy.symm with hxEq | ⟨w, hw, k, hxEq⟩ | hxMem
                · rcases hxe with rfl | rfl <;> exact hbNotR ((Endpoint.port.inj hxEq).1 ▸ he)
                · rcases hxe with rfl | rfl <;> exact disjF w hw ((Endpoint.port.inj hxEq).1 ▸ he)
                · have haway := rAwayL e he x hxMem
                  rcases hxe with rfl | rfl <;> exact haway.1 rfl
          exact hu2Wires x y hxAwayB hyAwayB (fun z hz => ⟨hxAwayFL z hz, hyAwayFL z hz⟩) hxy
        exact hRight1.transport
          (fun id hid hm => (hu2Nodes id .dupNeg).mpr (.inl ⟨hm, fun h => hbNotR (h ▸ hid), fun h => disjF id h hid⟩))
          (fun y hy => hTargetAway (.inl rfl) hy)
          (fun x y ⟨e, he, hxe⟩ hxy => hTargetAway (.inr ⟨e, he, hxe⟩) hxy)
      -- Step 3: Run IH on right subtree from `u2` with identity lambda `b + 1`
      obtain ⟨trR, u3, idsR, htrR, hlenR, hlamR, hannR, hnoCommR, hidsLenR, hidsPropR, hidsWireR, hu3Nodes, hu3Wires⟩ :=
        ih u2 (b + 1) fr lr hfrLe wf2 hb1Lam2 hb1Self2 hRight2 hb1NotR
          (fun e he => (hEndsR e (right.leaf_mem_ends e he)).2)
          (fun x hx e he => hfAwayL x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)) e (List.mem_append_right _ he))
      -- Assemble tr12 ++ trL ++ trR
      have htrFull : Trace (RefFire FrozenBetaSimulation.ann) ([f1, f2] ++ (trL ++ trR)) r u3 :=
        tr12.append (htrL.append htrR)
      have hidsLNotFR : ∀ id ∈ idsL, id ≠ b + 1 ∧ id ∉ fr := by
        intro id hid
        obtain ⟨_, hfresh, _⟩ := hidsPropL id hid
        exact ⟨hfresh (b + 1) .lam hb1Lam (by omega) hb1NotL,
               fun h => hfresh id .dupNeg (hRight1.fork_mem_nodes id h)
                 (fun hEq => hbNotR (hEq ▸ h)) (fun hL => disjF id hL h) rfl⟩
      have hidsLAwayR : ∀ id ∈ idsL, id ≠ b + 1 ∧ ∀ z ∈ fr, id ≠ z := fun id hid =>
        ⟨(hidsLNotFR id hid).1, fun z hz h => (hidsLNotFR id hid).2 (h ▸ hz)⟩
      have hllAwayR : ∀ e ∈ ll, e.away (b + 1) (b + 1) ∧ ∀ z ∈ fr, e.away z z := fun e he =>
        ⟨(hEndsR e (left.leaf_mem_ends e he)).2, fun z hz => rAwayL z hz e he⟩
      refine ⟨[f1, f2] ++ (trL ++ trR), u3, idsL ++ idsR, htrFull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlenL, hlenR]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hlamL, hlamR]
        have hne : (actionOf .dupPos .dupNeg true == actionOf .lam .dupNeg false) = false := by decide
        simp [hne]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hannL, hannR]
        have hne : (actionOf .lam .dupNeg false == actionOf .dupPos .dupNeg true) = false := by decide
        simp [hne]; omega
      · intro f hf
        rcases List.mem_append.mp hf with h12 | hLR
        · rcases List.mem_cons.mp h12 with rfl | h2
          · rw [hf1]; decide
          · obtain rfl := List.mem_singleton.mp h2; rw [hf2]; decide
        · rcases List.mem_append.mp hLR with hL | hR
          · exact hnoCommL f hL
          · exact hnoCommR f hR
      · simp [hidsLenL, hidsLenR]
      · intro id hid
        rcases List.mem_append.mp hid with hidL | hidR
        · obtain ⟨hmem2, hfreshL, hself2⟩ := hidsPropL id hidL
          obtain ⟨hneB1, hneFR⟩ := hidsLAwayR id hidL
          refine ⟨(hu3Nodes id .lam).mpr (.inl ⟨hmem2, hneB1, (hidsLNotFR id hidL).2⟩), ?_, ?_⟩
          · intro k t hk hkp hkfs
            have hk1 : (k, t) ∈ u1.net.nodes := (hu1Nodes k t).mpr (.inl ⟨hk, hkp, fun h => hkfs (h ▸ List.mem_cons_self)⟩)
            exact hfreshL k t hk1 (hbNotOld k t hk).1 (fun h => hkfs (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
          · exact hu3Wires _ _ ⟨hneB1, hneB1⟩ ⟨hneB1, hneB1⟩
              (fun z hz => ⟨⟨hneFR z hz, hneFR z hz⟩, ⟨hneFR z hz, hneFR z hz⟩⟩) hself2
        · obtain ⟨hmem3, hfreshR, hself3⟩ := hidsPropR id hidR
          refine ⟨hmem3, ?_, hself3⟩
          intro k t hk hkp hkfs
          have hk1 : (k, t) ∈ u1.net.nodes := (hu1Nodes k t).mpr (.inl ⟨hk, hkp, fun h => hkfs (h ▸ List.mem_cons_self)⟩)
          have hk2 : (k, t) ∈ u2.net.nodes := (hu2Nodes k t).mpr (.inl ⟨hk1, (hbNotOld k t hk).1,
            fun h => hkfs (List.mem_cons_of_mem _ (List.mem_append_left _ h))⟩)
          exact hfreshR k t hk2 (hbNotOld k t hk).2 (fun h => hkfs (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      · intro k hk
        by_cases hkl : k < ll.length
        · have hkl' : k < idsL.length := by omega
          have hEqId : (idsL ++ idsR)[k]'(by simp [hidsLenL, hidsLenR] at hk ⊢; omega) = idsL[k]'hkl' :=
            List.getElem_append_left hkl'
          have hEqLs : (ll ++ lr)[k]'hk = ll[k]'hkl := List.getElem_append_left hkl
          rw [hEqId, hEqLs]
          have hidMem : idsL[k]'hkl' ∈ idsL := List.getElem_mem hkl'
          have heMem : ll[k]'hkl ∈ ll := List.getElem_mem hkl
          obtain ⟨hneB1, hneFR⟩ := hidsLAwayR _ hidMem
          obtain ⟨heB1, heFR⟩ := hllAwayR _ heMem
          exact hu3Wires _ _ ⟨hneB1, hneB1⟩ heB1
            (fun z hz => ⟨⟨hneFR z hz, hneFR z hz⟩, heFR z hz⟩) (hidsWireL k hkl)
        · have hkr : k - ll.length < lr.length := by simp at hk; omega
          have hkr' : k - idsL.length < idsR.length := by omega
          have hEqId : (idsL ++ idsR)[k]'(by simp [hidsLenL, hidsLenR] at hk ⊢; omega) = idsR[k - idsL.length]'hkr' :=
            List.getElem_append_right (by omega)
          have hEqLs : (ll ++ lr)[k]'hk = lr[k - ll.length]'hkr := List.getElem_append_right (by omega)
          rw [hEqId, hEqLs]
          simpa [hidsLenL] using hidsWireR (k - ll.length) hkr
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

/-! ### 2B. Connecting `Compiler.BinderUsePartition.layout` to `DupTree`, Spine Peeling, and Parametric `O4` Closure -/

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
    have hl := ihL hne.1
    have hr := ihR hne.2
    omega

private theorem tree_nodes_dupNeg {t : Compiler.BinderUsePartition.Tree Endpoint}
    (hne : noErase t) : ∀ x ∈ t.nodes, x.2 = .dupNeg := by
  induction t with
  | erase _ => exact hne.elim
  | leaf _ => simp [Compiler.BinderUsePartition.Tree.nodes]
  | fork _ l r ihL ihR =>
    intro x hx
    simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hr | hl) | rfl
    · exact ihR hne.2 x hr
    · exact ihL hne.1 x hl
    · rfl

private theorem mem_range'_iff {s n k : Nat} : k ∈ List.range' s n ↔ s ≤ k ∧ k < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨k - s, by omega, by omega⟩

private theorem endpoint_away_swap {e : Endpoint} {a b : Nat} (h : e.away a b) : e.away b a := by
  cases e with
  | pin _ => trivial
  | port _ _ => exact ⟨h.2, h.1⟩

private theorem endpoint_away_fst {e : Endpoint} {a b : Nat} (h : e.away a b) : e.away a a := by
  cases e with
  | pin _ => trivial
  | port _ _ => exact ⟨h.1, h.1⟩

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
  | leaf e =>
    exact .leaf (hWires (root, e) List.mem_cons_self)
  | fork d l r ihL ihR =>
    simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.length_append, List.length_singleton] at hids ⊢
    have hstart : d = start := by
      have h0 := congrArg List.head? hids
      simp [List.range'_succ] at h0
      exact h0
    subst hstart
    have htail : (l.nodes.map Prod.fst).reverse ++ (r.nodes.map Prod.fst).reverse =
        List.range' (d + 1) (r.nodes.length + l.nodes.length) := by
      have h1 := congrArg List.tail hids
      simpa [List.range'_succ] using h1
    have hlenL : (l.nodes.map Prod.fst).reverse.length = l.nodes.length := by simp
    have hsplit : List.range' (d + 1) (r.nodes.length + l.nodes.length) =
        List.range' (d + 1) l.nodes.length ++ List.range' (d + 1 + l.nodes.length) r.nodes.length := by
      rw [Nat.add_comm r.nodes.length l.nodes.length, List.range'_append_1]
    rw [hsplit] at htail
    have hEqL : (l.nodes.map Prod.fst).reverse = List.range' (d + 1) l.nodes.length := by
      have htake := congrArg (List.take l.nodes.length) htail
      rw [List.take_left' hlenL, List.take_left' (by simp)] at htake
      exact htake
    have hEqR : (r.nodes.map Prod.fst).reverse = List.range' (d + 1 + l.nodes.length) r.nodes.length := by
      have hdrop := congrArg (List.drop l.nodes.length) htail
      rw [List.drop_left' hlenL, List.drop_left' (by simp)] at hdrop
      exact hdrop
    have hdupD : (d, .dupNeg) ∈ g.nodes :=
      hNodes (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
    have hwireD : g.HasWire root (.port d 0) :=
      hWires (root, .port d 0) (by simp [Compiler.BinderUsePartition.Tree.wires])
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
    · intro x hx
      rw [hEqL, mem_range'_iff] at hx
      rw [hEqR, mem_range'_iff]; omega
    · intro e he
      exact hLeavesLow e (List.mem_append_left _ he) d (Nat.le_refl _)
        (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)
    · intro e he
      exact hLeavesLow e (List.mem_append_right _ he) d (Nat.le_refl _)
        (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)
    · intro x hx e he
      rw [hEqL, mem_range'_iff] at hx
      exact hLeavesLow e (List.mem_append_right _ he) x (by omega)
        (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)
    · intro x hx e he
      rw [hEqR, mem_range'_iff] at hx
      exact hLeavesLow e (List.mem_append_left _ he) x (by omega)
        (by simp [Compiler.BinderUsePartition.Tree.nodes]; omega)

/-! ### 2C. Unpaired Spine Peeling (`LAPP × NFRC−` + `LAM × APP`), `LAM × NFRC−`, `NFRC+ × NFRC−`, and 1-Node Readback -/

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

/-- 2-step unpaired reduction of a frozen application `(a : .lapp)` facing `(d : .nfrcNeg)`
    whose function is a self-wired identity lambda `(id : .lam)`:
    fires `LAPP × NFRC−` then `LAM × APP`, replacing `(d, a, id)` with a single fresh
    `(d' : .nfrcNeg)` wired between `out` and `arg`. -/
theorem lapp_id_peel_step (o : Oracle) {r : RefState} {d a id : Nat} {out arg : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hd : (d, .nfrcNeg) ∈ r.net.nodes)
    (ha : (a, .lapp) ∈ r.net.nodes)
    (hid : (id, .lam) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1))
    (hmeet : r.net.HasWire (.port d 0) (.port a 0))
    (hfn : r.net.HasWire (.port a 2) (.port id 0))
    (hself : r.net.HasWire (.port id 1) (.port id 2))
    (harg : r.net.HasWire (.port a 1) arg)
    (houtAway : out.away d a ∧ out.away id id)
    (hargAway : arg.away d a ∧ arg.away id id) :
    let d' := r.net.nextId + 1
    ∃ f1 f2 u,
      Trace (RefFire o) [f1, f2] r u ∧
      f1.action = actionOf .lapp .nfrcNeg false ∧
      f2.action = actionOf .lam .app false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔
        ((n, tag) ∈ r.net.nodes ∧ n ≠ d ∧ n ≠ a ∧ n ≠ id) ∨ (n = d' ∧ tag = .nfrcNeg)) ∧
      u.net.HasWire out (.port d' 1) ∧
      u.net.HasWire (.port d' 0) arg ∧
      (∀ x y, x.away d a → x.away id id → y.away d a → y.away id id →
        r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only
  let g := r.net
  let b := g.nextId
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
        obtain ⟨t, hm, _⟩ := reg.declared (FanNativeWires.end_of_wire hout)
        have hlt := g.lt_nextId_of_mem hm
        intro h; have := (Endpoint.port.inj h).1; omega
    exact plug_step wf live1 typed1 hout (old_outer_2 (endpoint_away_swap houtAway.1))
      (by simp [oldEnd, had.symm, nativeSignature, Tag.aux]) (k := 2) (n := 1) (s := 1) (by decide) hne
  have hargMid : mid.net.HasWire arg (.port b 1) := by
    have hne : arg ≠ .port b 1 := by
      cases arg with
      | pin _ => intro h; cases h
      | port m s =>
        obtain ⟨t, hm, _⟩ := reg.declared (FanNativeWires.end_of_wire harg.symm)
        have hlt := g.lt_nextId_of_mem hm
        intro h; have := (Endpoint.port.inj h).1; omega
    exact plug_step wf live1 typed1 harg.symm (old_outer_2 (endpoint_away_swap hargAway.1))
      (by simp [oldEnd]) (k := 0) (n := 0) (s := 1) (by decide) hne
  have hbridgeMid : mid.net.HasWire (.port (b + 1) 0) (.port b 2) :=
    (hasWire_iff wf live1 typed1 ..).mpr ⟨(by intro h; cases h),
      .edge (List.mem_append_right _ (by simp [ContractInventory.patch, LazyIdentitySpine.patch, newEnd, b, g]))⟩
  have hselfMid : mid.net.HasWire (.port id 1) (.port id 2) :=
    retain_wire hself ⟨hida, hidd⟩ ⟨hida, hidd⟩
  have hAppMem : (b, .app) ∈ mid.net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(0, .app), by decide, by simp [b, g]⟩)
  have live2 : ActiveAt nativeSignature mid.net id b .lam .app :=
    ⟨by omega, contract_retains_node hid hida hidd, hAppMem, rfl, rfl, hfnMid⟩
  have step2 : RefFire o mid (frameOf o mid id b .lam .app)
      ⟨IdentityBetaContext.after mid.net id b, frameOf o mid id b .lam .app :: mid.past⟩ :=
    RefFire.fire live2 (IdentityBetaContext.native_patch _)
  let u : RefState := ⟨IdentityBetaContext.after mid.net id b, frameOf o mid id b .lam .app :: mid.past⟩
  have hltEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires → e.away b (b + 1) := by
    intro e he
    cases e with
    | pin _ => trivial
    | port m s =>
      obtain ⟨t, hm, _⟩ := reg.declared he
      have hlt := g.lt_nextId_of_mem hm
      exact ⟨by omega, by omega⟩
  have hmidXY_help : ∀ {x y : Endpoint}, x.away d a → x.away id id → y.away d a → y.away id id →
      r.net.HasWire x y → u.net.HasWire x y := by
    intro x y hxDA hxId hyDA hyId hxy
    have hmidXY : mid.net.HasWire x y :=
      retain_wire hxy (endpoint_away_swap hxDA) (endpoint_away_swap hyDA)
    exact retain_wire hmidXY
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
    change (((n, tag) ∈ (contract nativeSignature g a d .lapp .nfrcNeg LazyIdentitySpine.patch).nodes) ∧
      n ≠ id ∧ n ≠ b) ↔ _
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
      · have hlt := g.lt_nextId_of_mem old
        exact ⟨.inl ⟨old, hna, hnd⟩, hnid, by omega⟩
      · exact ⟨.inr ⟨1, by decide, by omega⟩, by omega, by omega⟩
  · exact retain_wire houtMid houtAway2 ⟨by omega, by omega⟩
  · exact (IdentityBetaContext.splice wfMid live2 hselfMid hargMid.symm hbridgeMid.symm
      hargAway2 ⟨by omega, by omega⟩).symm

/-- Unfold `LAM × NFRC−` (1 unpaired step): a lambda `(l, .lam)` facing `(d, .nfrcNeg)`
    becomes `(b, .lam)` wired to `out`, `(b + 1, .nfrcPos)` wired to `(b, 1)` and old `(l, 1)`,
    and `(b + 2, .nfrcNeg)` wired to `(b, 2)` and old `(l, 2)`. -/
private def lamNfrcPatch : Net Tag := (nativeRhs false .lam .nfrcNeg).getD default

private theorem lamNfrc_rule (bit : Bool) : nativeRhs bit .lam .nfrcNeg = some lamNfrcPatch := by
  cases bit <;> rfl

theorem lam_nfrc_unfold_step (o : Oracle) {r : RefState} {l d : Nat} {out varEnd bodyEnd : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hl : (l, .lam) ∈ r.net.nodes)
    (hd : (d, .nfrcNeg) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1))
    (hmeet : r.net.HasWire (.port l 0) (.port d 0))
    (hvar : r.net.HasWire (.port l 1) varEnd)
    (hbody : r.net.HasWire (.port l 2) bodyEnd)
    (houtAway : out.away l d) (hvarAway : varEnd.away l d) (hbodyAway : bodyEnd.away l d) :
    let b := r.net.nextId
    ∃ f u,
      Trace (RefFire o) [f] r u ∧
      f.action = actionOf .lam .nfrcNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔
        ((n, tag) ∈ r.net.nodes ∧ n ≠ l ∧ n ≠ d) ∨
        (n = b ∧ tag = .lam) ∨ (n = b + 1 ∧ tag = .nfrcPos) ∨ (n = b + 2 ∧ tag = .nfrcNeg)) ∧
      u.net.HasWire out (.port b 0) ∧
      u.net.HasWire (.port b 1) (.port (b + 1) 1) ∧
      u.net.HasWire (.port (b + 1) 0) varEnd ∧
      u.net.HasWire (.port b 2) (.port (b + 2) 1) ∧
      u.net.HasWire (.port (b + 2) 0) bodyEnd ∧
      (∀ x y, x.away l d → y.away l d → r.net.HasWire x y → u.net.HasWire x y) := by
  dsimp only
  let g := r.net
  let b := g.nextId
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hld : l ≠ d := by rintro rfl; cases reg.tag_eq hl hd
  have live : ActiveAt nativeSignature g l d .lam .nfrcNeg := ⟨hld, hl, hd, rfl, rfl, hmeet⟩
  have typed := nativeRhs_valid .lam .nfrcNeg false lamNfrcPatch (lamNfrc_rule false)
  have step : RefFire o r (frameOf o r l d .lam .nfrcNeg)
      ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch,
       frameOf o r l d .lam .nfrcNeg :: r.past⟩ :=
    RefFire.fire live (lamNfrc_rule _)
  let u : RefState := ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch,
    frameOf o r l d .lam .nfrcNeg :: r.past⟩
  have hneFresh : ∀ {e : Endpoint} {k s : Nat}, e ∈ FanNativeWires.ends g.wires → e ≠ .port (b + k) s := by
    intro e k s he
    cases e with
    | pin _ => intro h; cases h
    | port m _ =>
      obtain ⟨t, hm, _⟩ := reg.declared he
      have hlt := g.lt_nextId_of_mem hm
      intro h; have := (Endpoint.port.inj h).1; omega
  have hbEq : b = r.net.nextId := rfl
  refine ⟨_, u, .cons step .nil, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro x y hx hy hxy
    exact retain_wire hxy hx hy

/-- Self-wired `LAM × NFRC−` followed by `NFRC+ × NFRC−` (2 unpaired steps):
    normalizes a self-wired identity lambda `(l, .lam)` under `(d, .nfrcNeg)` into a single
    self-wired identity lambda `(b, .lam)` wired to `out` (removing `d` and `l`). -/
private def nfrcAnnPatch : Net Tag := (nativeRhs false .nfrcPos .nfrcNeg).getD default

private theorem nfrcAnn_rule (bit : Bool) : nativeRhs bit .nfrcPos .nfrcNeg = some nfrcAnnPatch := by
  cases bit <;> rfl

theorem nfrc_annihilate_step (o : Oracle) {r : RefState} {np nn : Nat} {e1 e2 : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hnp : (np, .nfrcPos) ∈ r.net.nodes)
    (hnn : (nn, .nfrcNeg) ∈ r.net.nodes)
    (hmeet : r.net.HasWire (.port np 0) (.port nn 0))
    (he1 : r.net.HasWire e1 (.port np 1))
    (he2 : r.net.HasWire (.port nn 1) e2)
    (he1Away : e1.away np nn) (he2Away : e2.away np nn) (hne : e1 ≠ e2) :
    ∃ f u,
      Trace (RefFire o) [f] r u ∧
      f.action = actionOf .nfrcPos .nfrcNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔ ((n, tag) ∈ r.net.nodes ∧ n ≠ np ∧ n ≠ nn)) ∧
      u.net.HasWire e1 e2 ∧
      (∀ x y, x.away np nn → y.away np nn → r.net.HasWire x y → u.net.HasWire x y) := by
  let g := r.net
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hpn : np ≠ nn := by rintro rfl; cases reg.tag_eq hnp hnn
  have live : ActiveAt nativeSignature g np nn .nfrcPos .nfrcNeg := ⟨hpn, hnp, hnn, rfl, rfl, hmeet⟩
  have typed := nativeRhs_valid .nfrcPos .nfrcNeg false nfrcAnnPatch (nfrcAnn_rule false)
  have step : RefFire o r (frameOf o r np nn .nfrcPos .nfrcNeg)
      ⟨contract nativeSignature g np nn .nfrcPos .nfrcNeg nfrcAnnPatch,
       frameOf o r np nn .nfrcPos .nfrcNeg :: r.past⟩ :=
    RefFire.fire live (nfrcAnn_rule _)
  let u : RefState := ⟨contract nativeSignature g np nn .nfrcPos .nfrcNeg nfrcAnnPatch,
    frameOf o r np nn .nfrcPos .nfrcNeg :: r.past⟩
  refine ⟨_, u, .cons step .nil, rfl, ?_, ?_, ?_⟩
  · intro n tag
    change (n, tag) ∈ (contract nativeSignature g np nn .nfrcPos .nfrcNeg nfrcAnnPatch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((n, tag) ∈ g.nodes ∧ n ≠ np ∧ n ≠ nn) ∨ ∃ j, (j, tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp [g]
  · apply (hasWire_iff wf live typed e1 e2).mpr
    refine ⟨hne, ?_⟩
    let ws := staged nativeSignature g np nn .nfrcPos nfrcAnnPatch
    have frame {s t : Endpoint} {x y : Joint} (w : g.HasWire s t)
        (hs : oldEnd np nn 1 s = some x) (ht : oldEnd np nn 1 t = some y) : Walk ws x y := by
      have ins {a b : Endpoint} {x' y' : Joint} (m : (a, b) ∈ g.wires)
          (ha : oldEnd np nn 1 a = some x') (hb : oldEnd np nn 1 b = some y') : Walk ws x' y' :=
        .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(a, b), m, by
          change both (oldEnd np nn 1) (a, b) = some (x', y')
          simp [both, ha, hb]⟩))
      exact w.elim (fun m => ins m hs ht) (fun m => (ins m ht hs).symm)
    have oldOuter1 : ∀ {e : Endpoint}, e.away np nn → oldEnd np nn 1 e = some (.outer e) := by
      intro e he
      cases e with
      | pin _ => rfl
      | port m s => obtain ⟨h1, h2⟩ := he; simp [oldEnd, h1, h2]
    have w1 : Walk ws (.outer e1) (.socket 0) := frame he1 (oldOuter1 he1Away) (by simp [oldEnd])
    have w2 : Walk ws (.socket 0) (.socket 1) := .edge (List.mem_append_right _ (.head _))
    have w3 : Walk ws (.socket 1) (.outer e2) := frame he2 (by simp [oldEnd, hpn.symm]) (oldOuter1 he2Away)
    exact w1.trans (w2.trans w3)
  · intro x y hx hy hxy
    exact retain_wire hxy hx hy

theorem self_lam_nfrc_two_steps (o : Oracle) {r : RefState} {l d : Nat} {out : Endpoint}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hl : (l, .lam) ∈ r.net.nodes)
    (hd : (d, .nfrcNeg) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1))
    (hmeet : r.net.HasWire (.port l 0) (.port d 0))
    (hself : r.net.HasWire (.port l 1) (.port l 2))
    (houtAway : out.away l d) :
    let b := r.net.nextId
    ∃ f1 f2 u,
      Trace (RefFire o) [f1, f2] r u ∧
      f1.action = actionOf .lam .nfrcNeg false ∧
      f2.action = actionOf .nfrcPos .nfrcNeg false ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔
        ((n, tag) ∈ r.net.nodes ∧ n ≠ l ∧ n ≠ d) ∨ (n = b ∧ tag = .lam)) ∧
      u.net.HasWire out (.port b 0) ∧
      u.net.HasWire (.port b 1) (.port b 2) := by
  dsimp only
  let g := r.net
  let b := g.nextId
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have hld : l ≠ d := by rintro rfl; cases reg.tag_eq hl hd
  have live1 : ActiveAt nativeSignature g l d .lam .nfrcNeg := ⟨hld, hl, hd, rfl, rfl, hmeet⟩
  have typed1 := nativeRhs_valid .lam .nfrcNeg false lamNfrcPatch (lamNfrc_rule false)
  have step1 : RefFire o r (frameOf o r l d .lam .nfrcNeg)
      ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch,
       frameOf o r l d .lam .nfrcNeg :: r.past⟩ :=
    RefFire.fire live1 (lamNfrc_rule _)
  let mid : RefState := ⟨contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch,
    frameOf o r l d .lam .nfrcNeg :: r.past⟩
  have wfMid : mid.net.WellFormed nativeSignature [.neg] := step1.wellFormed wf
  have hneFresh : ∀ {e : Endpoint} {k s : Nat}, e ∈ FanNativeWires.ends g.wires → e ≠ .port (b + k) s := by
    intro e k s he
    cases e with
    | pin _ => intro h; cases h
    | port m _ =>
      obtain ⟨t, hm, _⟩ := reg.declared he
      have hlt := g.lt_nextId_of_mem hm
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
          change both (oldEnd l d 2) (u, v) = some (x, y)
          simp [both, hu, hv]⟩))
      exact hself.elim (fun m => ins m (by simp [oldEnd]) (by simp [oldEnd]))
        (fun m => (ins m (by simp [oldEnd]) (by simp [oldEnd])).symm)
    have w3 : Walk ws (.socket 1) (.outer (.port (b + 2) 0)) :=
      .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (x, y) => (newEnd b x, newEnd b y))
        (by decide : (Endpoint.pin 1, .port 2 0) ∈ lamNfrcPatch.wires)))
    exact w1.trans (w2.trans w3)
  have hnpMid : (b + 1, .nfrcPos) ∈ mid.net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(1, .nfrcPos), by decide, rfl⟩)
  have hnnMid : (b + 2, .nfrcNeg) ∈ mid.net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(2, .nfrcNeg), by decide, rfl⟩)
  obtain ⟨f2, u, tr2, hf2, huNodes, huSelf, huRetain⟩ :=
    nfrc_annihilate_step o wfMid hnpMid hnnMid hMeetMid h1Mid h2Mid
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun h => by cases h)
  have houtAwayMid : out.away (b + 1) (b + 2) := by
    cases out with
    | pin _ => trivial
    | port m s =>
      obtain ⟨t, hm, _⟩ := reg.declared (FanNativeWires.end_of_wire hout)
      have hlt := g.lt_nextId_of_mem hm
      exact ⟨by omega, by omega⟩
  have hbEq : b = r.net.nextId := rfl
  refine ⟨_, f2, u, .cons step1 tr2, rfl, hf2, ?_, huRetain _ _ houtAwayMid ⟨by omega, by omega⟩ houtMid, huSelf⟩
  intro n tag
  rw [huNodes]
  change (((n, tag) ∈ (contract nativeSignature g l d .lam .nfrcNeg lamNfrcPatch).nodes) ∧
    n ≠ b + 1 ∧ n ≠ b + 2) ↔ _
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
    · have hlt := g.lt_nextId_of_mem old
      exact ⟨.inl ⟨old, hnl, hnd⟩, by omega, by omega⟩
    · exact ⟨.inr ⟨0, by decide, by omega⟩, by omega, by omega⟩

/-- Any well-formed 1-node net containing only a self-wired `(l, .lam)` attached to `.pin 0`
    is terminal (`NoActivePair`), `FanFree`, and reads `ReadsRoot g idTerm`. -/
theorem single_id_lam_terminal_and_reads {g : Net Tag} {l : Nat}
    (wf : g.WellFormed nativeSignature [.neg])
    (honly : ∀ n tag, (n, tag) ∈ g.nodes ↔ n = l ∧ tag = .lam)
    (hpin : g.HasWire (.pin 0) (.port l 0))
    (hself : g.HasWire (.port l 1) (.port l 2)) :
    NoActivePair nativeSignature g ∧ FanFree g ∧ ReadsRoot g idTerm := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  refine ⟨?_, ?_, ?_⟩
  · intro i j a b act
    have hi := ((honly i a).mp act.2.1).1
    have hj := ((honly j b).mp act.2.2.1).1
    exact act.1 (hi.trans hj.symm)
  · intro n tag hmem
    have htag := ((honly n tag).mp hmem).2
    subst htag; exact ⟨by decide, by decide⟩
  · refine ⟨3, ?_⟩
    have hlam : (l, .lam) ∈ g.nodes := (honly l .lam).mpr ⟨rfl, rfl⟩
    have hmPin : Readback.mate g (.pin 0) = some (.port l 0) := ReadbackSockets.mate_of_wire reg hpin
    have hmBody : Readback.mate g (.port l 2) = some (.port l 1) := ReadbackSockets.mate_of_wire reg hself.symm
    have hlTag : Readback.label g l = some .lam := ReadbackSockets.label_of_mem reg hlam
    have hv1 : Readback.view g (.pin 0) = .abstraction l := by
      unfold Readback.view; rw [hmPin]; dsimp only; rw [hlTag]; rfl
    have hv2 : Readback.view g (.port l 2) = .binder l := by
      unfold Readback.view; rw [hmBody]; dsimp only; rw [hlTag]; rfl
    simp [Readback.readAt, hv1, hv2, idTerm, List.finIdxOf?]

/-! ### 2D. Parametric `LAPP × id` Chain Peeling, `emit_iter_allLAPP`, and Full `O4` Closure for `churchId n` & `selfSpine k` -/

/-- A chain of `LAPP` nodes `as` each applying a self-wired identity lambda `ids[i]` to the
    next link, starting at `head` and terminating at `tailEnd`. -/
inductive LappIdChain (g : Net Tag) : Endpoint → List Nat → List Nat → Endpoint → Prop where
  | nil {head tailEnd : Endpoint} (wire : g.HasWire head tailEnd) :
      LappIdChain g head [] [] tailEnd
  | cons {head tailEnd : Endpoint} {a id : Nat} {as ids : List Nat}
      (ha : (a, .lapp) ∈ g.nodes)
      (hid : (id, .lam) ∈ g.nodes)
      (hmeet : g.HasWire head (.port a 0))
      (hfn : g.HasWire (.port a 2) (.port id 0))
      (hself : g.HasWire (.port id 1) (.port id 2))
      (rest : LappIdChain g (.port a 1) as ids tailEnd)
      (haNotAs : a ∉ as) (haNotIds : a ∉ ids)
      (hidNotAs : id ∉ as) (hidNotIds : id ∉ ids)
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
  induction c with
  | nil w => exact FanNativeWires.end_of_wire w.symm
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem LappIdChain.head_target {g : Net Tag} {head tailEnd : Endpoint} {as ids : List Nat}
    (c : LappIdChain g head as ids tailEnd) :
    ∃ target, g.HasWire head target ∧
      (∀ x, x ∉ as → tailEnd.away x x → target.away x x) := by
  cases c with
  | nil w => exact ⟨_, w, fun _ _ ht => ht⟩
  | cons _ _ hmeet _ _ _ _ _ _ _ _ _ =>
    exact ⟨_, hmeet, fun x hx _ => ⟨fun h => hx (h ▸ List.mem_cons_self), fun h => hx (h ▸ List.mem_cons_self)⟩⟩

private theorem LappIdChain.transport {g h : Net Tag} {head tailEnd : Endpoint} {as ids : List Nat}
    (c : LappIdChain g head as ids tailEnd)
    (hNodesA : ∀ a ∈ as, (a, .lapp) ∈ h.nodes)
    (hNodesId : ∀ id ∈ ids, (id, .lam) ∈ h.nodes)
    (hHead : ∀ y, g.HasWire head y → h.HasWire head y)
    (hInt : ∀ x y, (∃ a ∈ as, x = .port a 1 ∨ x = .port a 2) ∨ (∃ id ∈ ids, x = .port id 1) →
      g.HasWire x y → h.HasWire x y) :
    LappIdChain h head as ids tailEnd := by
  induction c with
  | nil w => exact .nil (hHead _ w)
  | @cons _ _ a id as' ids' ha hid hmeet hfn hself rest haA haI hidA hidI haT hidT ih =>
    refine .cons (hNodesA a List.mem_cons_self) (hNodesId id List.mem_cons_self)
      (hHead _ hmeet)
      (hInt _ _ (.inl ⟨a, List.mem_cons_self, .inr rfl⟩) hfn)
      (hInt _ _ (.inr ⟨id, List.mem_cons_self, rfl⟩) hself)
      (ih (fun x hx => hNodesA x (List.mem_cons_of_mem _ hx))
          (fun x hx => hNodesId x (List.mem_cons_of_mem _ hx))
          (fun y hy => hInt _ y (.inl ⟨a, List.mem_cons_self, .inl rfl⟩) hy)
          (fun x y hx hxy => hInt x y (hx.imp
            (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)
            (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)) hxy))
      haA haI hidA hidI haT hidT

/-- Peeling an `n`-link `LappIdChain` behind `(d, .nfrcNeg)` takes exactly `2 * n` unpaired
    steps (`n` `LAPP × NFRC−` + `n` `LAM × APP`), replacing `(d, as, ids)` with a single
    fresh `(d', .nfrcNeg)` wired between `out` and `tailEnd`. -/
theorem LappIdChain.peel (o : Oracle) {r : RefState} {d : Nat} {out tailEnd : Endpoint}
    {as ids : List Nat}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hd : (d, .nfrcNeg) ∈ r.net.nodes)
    (hout : r.net.HasWire out (.port d 1))
    (chain : LappIdChain r.net (.port d 0) as ids tailEnd)
    (hdNotA : d ∉ as) (hdNotId : d ∉ ids)
    (houtAwayD : out.away d d) (htailAwayD : tailEnd.away d d)
    (houtAwayA : ∀ a ∈ as, out.away a a) (houtAwayId : ∀ id ∈ ids, out.away id id) :
    ∃ (trace : List Frame) (u : RefState) (d' : Nat),
      Trace (RefFire o) trace r u ∧
      trace.length = 2 * as.length ∧
      (∀ f ∈ trace, f.action.pairing = none) ∧
      (d', .nfrcNeg) ∈ u.net.nodes ∧
      u.net.HasWire out (.port d' 1) ∧
      u.net.HasWire (.port d' 0) tailEnd ∧
      (∀ n tag, (n, tag) ∈ u.net.nodes ↔
        ((n, tag) ∈ r.net.nodes ∧ n ≠ d ∧ n ∉ as ∧ n ∉ ids) ∨ (n = d' ∧ tag = .nfrcNeg)) ∧
      (∀ x y, x.away d d → y.away d d →
        (∀ a ∈ as, x.away a a ∧ y.away a a) →
        (∀ id ∈ ids, x.away id id ∧ y.away id id) →
        r.net.HasWire x y → u.net.HasWire x y) := by
  suffices aux : ∀ (n : Nat) (r : RefState) (d : Nat) (as ids : List Nat),
      as.length = n →
      r.net.WellFormed nativeSignature [.neg] →
      (d, .nfrcNeg) ∈ r.net.nodes →
      r.net.HasWire out (.port d 1) →
      LappIdChain r.net (.port d 0) as ids tailEnd →
      d ∉ as → d ∉ ids →
      out.away d d → tailEnd.away d d →
      (∀ a ∈ as, out.away a a) → (∀ id ∈ ids, out.away id id) →
      ∃ (trace : List Frame) (u : RefState) (d' : Nat),
        Trace (RefFire o) trace r u ∧
        trace.length = 2 * as.length ∧
        (∀ f ∈ trace, f.action.pairing = none) ∧
        (d', .nfrcNeg) ∈ u.net.nodes ∧
        u.net.HasWire out (.port d' 1) ∧
        u.net.HasWire (.port d' 0) tailEnd ∧
        (∀ m tag, (m, tag) ∈ u.net.nodes ↔
          ((m, tag) ∈ r.net.nodes ∧ m ≠ d ∧ m ∉ as ∧ m ∉ ids) ∨ (m = d' ∧ tag = .nfrcNeg)) ∧
        (∀ x y, x.away d d → y.away d d →
          (∀ a ∈ as, x.away a a ∧ y.away a a) →
          (∀ id ∈ ids, x.away id id ∧ y.away id id) →
          r.net.HasWire x y → u.net.HasWire x y) from
    aux as.length r d as ids rfl wf hd hout chain hdNotA hdNotId houtAwayD htailAwayD houtAwayA houtAwayId
  intro n
  induction n with
  | zero =>
    intro r d as ids hlen wf hd hout chain _ _ _ _ _ _
    cases chain with
    | nil wire =>
      refine ⟨[], r, d, .nil, rfl, by simp, hd, hout, wire, ?_, ?_⟩
      · intro m tag
        simp only [List.not_mem_nil, not_false_eq_true, and_true]
        constructor
        · intro hm
          by_cases h : m = d
          · subst h; exact .inr ⟨rfl, (FanNativeWires.Regular.of_wellFormed wf).tag_eq hm hd⟩
          · exact .inl ⟨hm, h⟩
        · rintro (⟨hm, _⟩ | ⟨rfl, rfl⟩)
          · exact hm
          · exact hd
      · intro x y _ _ _ _ hxy; exact hxy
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
      have hd1NotOld : ∀ m t, (m, t) ∈ r.net.nodes → m ≠ d1 := fun m t hm => by
        have hlt := r.net.lt_nextId_of_mem hm; omega
      have hd1NotAs' : d1 ∉ as' := fun h => hd1NotOld d1 .lapp (rest.node_mem.1 d1 h) rfl
      have hd1NotIds' : d1 ∉ ids' := fun h => hd1NotOld d1 .lam (rest.node_mem.2 d1 h) rfl
      have houtAwayD1 : out.away d1 d1 :=
        end_away_of_not_mem wf (FanNativeWires.end_of_wire hout) (fun t hm => hd1NotOld d1 t hm rfl)
      have htailAwayD1 : tailEnd.away d1 d1 :=
        end_away_of_not_mem wf rest.tail_mem_ends (fun t hm => hd1NotOld d1 t hm rfl)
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
                · have hxm := unique_mate reg.unique hxy.symm hmeet
                  rw [hxm] at hxAway; exact hxAway.1.2 rfl
                · have hxm := unique_mate reg.unique hxy.symm hout.symm
                  rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl⟩
                  · have ho := houtAwayA w (List.mem_cons_of_mem _ hw); rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := houtAwayA w (List.mem_cons_of_mem _ hw); rw [← hxm] at ho; exact ho.1 rfl
                  · have ho := houtAwayId w (List.mem_cons_of_mem _ hw); rw [← hxm] at ho; exact ho.1 rfl
              have hma : m ≠ a := by
                rintro rfl
                have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg ha hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg.unique hxy.symm hmeet.symm
                  rw [hxm] at hxAway; exact hxAway.1.1 rfl
                · have hxm := unique_mate reg.unique hxy.symm harg
                  cases rest with
                  | nil wT =>
                    have hEq := unique_mate reg.unique harg wT
                    rw [hEq] at hxm
                    rcases hx with ⟨w, hw, _⟩ | ⟨w, hw, _⟩ <;> cases hw
                  | cons _ _ hnext _ _ _ _ _ _ _ _ _ =>
                    have hEq := unique_mate reg.unique harg hnext
                    rw [hEq] at hxm
                    rcases hx with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl⟩ <;> cases hxm
                · have hxm := unique_mate reg.unique hxy.symm hfn
                  rw [hxm] at hxAway; exact hxAway.2.1 rfl
              have hmid : m ≠ id := by
                rintro rfl
                have bound : s ≤ 2 := FanNativeWires.slot_of_wire reg hid hxy.symm
                obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                · have hxm := unique_mate reg.unique hxy.symm hfn.symm
                  rw [hxm] at hxAway; exact hxAway.1.2 rfl
                · have hxm := unique_mate reg.unique hxy.symm hself
                  rw [hxm] at hxAway; exact hxAway.2.1 rfl
                · have hxm := unique_mate reg.unique hxy.symm hself.symm
                  rw [hxm] at hxAway; exact hxAway.2.1 rfl
              exact ⟨⟨hmd, hma⟩, ⟨hmid, hmid⟩⟩
          exact hu1Wires x y hxAway.1 hxAway.2 hyAway.1 hyAway.2 hxy
        cases rest with
        | nil wT =>
          have hEq : tailEnd = arg := unique_mate (ends_unique wf) wT harg
          subst hEq
          exact .nil harg1
        | @cons _ _ a2 id2 as2 ids2 ha2 hid2 hmeet2 hfn2 hself2 rest2 ha2A ha2I hid2A hid2I ha2T hid2T =>
          have hEq : Endpoint.port a2 0 = arg := unique_mate (ends_unique wf) hmeet2 harg
          have hna2 : (a2, .lapp) ∈ u1.net.nodes := (hu1Nodes a2 .lapp).mpr (.inl ⟨ha2,
            fun h => hdNotA (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
            fun h => haNotAs (h ▸ List.mem_cons_self),
            fun h => hidNotAs (h ▸ List.mem_cons_self)⟩)
          have hnid2 : (id2, .lam) ∈ u1.net.nodes := (hu1Nodes id2 .lam).mpr (.inl ⟨hid2,
            fun h => hdNotId (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)),
            fun h => haNotIds (h ▸ List.mem_cons_self),
            fun h => hidNotIds (h ▸ List.mem_cons_self)⟩)
          refine .cons hna2 hnid2 (hEq ▸ harg1)
            (hkeep _ _ (.inl ⟨a2, List.mem_cons_self, .inr rfl⟩) hfn2)
            (hkeep _ _ (.inr ⟨id2, List.mem_cons_self, rfl⟩) hself2)
            (rest2.transport
              (fun w hw => (hu1Nodes w .lapp).mpr (.inl ⟨rest2.node_mem.1 w hw,
                fun h => hdNotA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hw))),
                fun h => haNotAs (List.mem_cons_of_mem _ (h ▸ hw)),
                fun h => hidNotAs (List.mem_cons_of_mem _ (h ▸ hw))⟩))
              (fun w hw => (hu1Nodes w .lam).mpr (.inl ⟨rest2.node_mem.2 w hw,
                fun h => hdNotId (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h ▸ hw))),
                fun h => haNotIds (List.mem_cons_of_mem _ (h ▸ hw)),
                fun h => hidNotIds (List.mem_cons_of_mem _ (h ▸ hw))⟩))
              (fun y hy => hkeep _ y (.inl ⟨a2, List.mem_cons_self, .inl rfl⟩) hy)
              (fun x y hx hxy => hkeep x y (hx.imp
                (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)
                (fun ⟨w, hw, h⟩ => ⟨w, List.mem_cons_of_mem _ hw, h⟩)) hxy))
            ha2A ha2I hid2A hid2I ha2T hid2T
      obtain ⟨trRest, u2, d', htrRest, hlenRest, hplainRest, hd'Mem, hout2, htail2, hu2Nodes, hu2Wires⟩ :=
        ih u1 d1 as' ids' hlen' wf1 hd1Mem hout1 hRest1 hd1NotAs' hd1NotIds' houtAwayD1 htailAwayD1
          (fun w hw => houtAwayA w (List.mem_cons_of_mem _ hw))
          (fun w hw => houtAwayId w (List.mem_cons_of_mem _ hw))
      refine ⟨[f1, f2] ++ trRest, u2, d', tr12.append htrRest, ?_, ?_, hd'Mem, hout2, htail2, ?_, ?_⟩
      · simp [hlenRest]; omega
      · intro f hf
        rcases List.mem_append.mp hf with h12 | hr
        · rcases List.mem_cons.mp h12 with rfl | h2
          · rw [hf1]; rfl
          · obtain rfl := List.mem_singleton.mp h2; rw [hf2]; rfl
        · exact hplainRest f hr
      · intro m tag
        rw [hu2Nodes, hu1Nodes]
        constructor
        · rintro (⟨⟨old, hmd, hma, hmid⟩ | ⟨rfl, rfl⟩, hmd1, hmas', hmids'⟩ | ⟨rfl, rfl⟩)
          · exact .inl ⟨old, hmd, fun h => (List.mem_cons.mp h).elim hma hmas',
              fun h => (List.mem_cons.mp h).elim hmid hmids'⟩
          · exact False.elim (hmd1 rfl)
          · exact .inr ⟨rfl, rfl⟩
        · rintro (⟨old, hmd, hmas, hmids⟩ | ⟨rfl, rfl⟩)
          · exact .inl ⟨.inl ⟨old, hmd, fun h => hmas (h ▸ List.mem_cons_self),
              fun h => hmids (h ▸ List.mem_cons_self)⟩, hd1NotOld m tag old,
              fun h => hmas (List.mem_cons_of_mem _ h), fun h => hmids (List.mem_cons_of_mem _ h)⟩
          · exact .inr ⟨rfl, rfl⟩
      · intro x y hxD hyD hxyA hxyId hxy
        have hxyA0 := hxyA a List.mem_cons_self
        have hxyId0 := hxyId id List.mem_cons_self
        have h1 : u1.net.HasWire x y :=
          hu1Wires x y (endpoint_away_pair hxD hxyA0.1) hxyId0.1 (endpoint_away_pair hyD hxyA0.2) hxyId0.2 hxy
        have hxD1 : x.away d1 d1 :=
          end_away_of_not_mem wf (FanNativeWires.end_of_wire hxy) (fun t hm => hd1NotOld d1 t hm rfl)
        have hyD1 : y.away d1 d1 :=
          end_away_of_not_mem wf (FanNativeWires.end_of_wire hxy.symm) (fun t hm => hd1NotOld d1 t hm rfl)
        exact hu2Wires x y hxD1 hyD1
          (fun w hw => hxyA w (List.mem_cons_of_mem _ hw))
          (fun w hw => hxyId w (List.mem_cons_of_mem _ hw)) h1

/-- Exact compiler emission of `iter n (.var vf) (.var vx)` under `allLAPP`. -/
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
  | zero =>
    simp [iter, Compiler.emit, iterChainWires]
  | succ n ih =>
    simp only [iter, Compiler.emit, allLAPP, Compiler.Builder.cell, Compiler.Builder.link,
      Bool.false_eq_true, ↓reduceIte]
    have h1 := ih (path ++ [.arg]) (.port s.next 1)
      { next := s.next + 1, nodes := (s.next, Tag.lapp) :: s.nodes,
        wires := (sink, Endpoint.port s.next 0) :: s.wires }
    obtain ⟨hnext, hnodes, hwires, huses⟩ := h1
    dsimp only at hnext hnodes hwires huses
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hnodes]
      simp only [List.range'_succ, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
    · rw [hwires]
      simp only [iterChainWires, List.append_assoc, List.singleton_append]
    · rw [huses]
      simp only [List.range'_succ, List.map_cons, List.cons_append, Nat.succ_ne_zero, ↓reduceIte]
      cases n with
      | zero => simp
      | succ m =>
        have hEq : s.next + 1 + (m + 1) - 1 = s.next + (m + 1 + 1) - 1 := by omega
        simp [hEq]

private theorem mem_iterChainWires_head {start n : Nat} {sink : Endpoint} (hn : 1 ≤ n) :
    (sink, Endpoint.port start 0) ∈ iterChainWires start n sink := by
  cases n with
  | zero => omega
  | succ n => simp [iterChainWires]

private theorem mem_iterChainWires_link {start n i : Nat} {sink : Endpoint} (hi : i + 1 < n) :
    (Endpoint.port (start + i) 1, Endpoint.port (start + i + 1) 0) ∈ iterChainWires start n sink := by
  induction n generalizing start sink i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [iterChainWires, List.mem_append, List.mem_singleton, Nat.add_zero]
      exact .inl (mem_iterChainWires_head (by omega))
    | succ i =>
      simp only [iterChainWires, List.mem_append]
      have h := ih (start := start + 1) (sink := .port start 1) (i := i) (by omega)
      have h1 : start + 1 + i = start + (i + 1) := by omega
      rw [h1] at h
      exact .inl h

private theorem lappIdChain_of_range' {g : Net Tag} {start n : Nat} {head tailEnd : Endpoint}
    {ids : List Nat}
    (hlen : ids.length = n)
    (hNodesA : ∀ i, i < n → (start + i, .lapp) ∈ g.nodes)
    (hNodesId : ∀ id ∈ ids, (id, .lam) ∈ g.nodes)
    (hHead : n = 0 → g.HasWire head tailEnd)
    (hHeadPos : 1 ≤ n → g.HasWire head (.port start 0))
    (hLink : ∀ i, i + 1 < n → g.HasWire (.port (start + i) 1) (.port (start + i + 1) 0))
    (hTail : (hn : 1 ≤ n) → g.HasWire (.port (start + n - 1) 1) tailEnd)
    (hFn : ∀ i, (hi : i < n) → g.HasWire (.port (start + i) 2) (.port (ids[i]'(hlen ▸ hi)) 0))
    (hSelf : ∀ id ∈ ids, g.HasWire (.port id 1) (.port id 2))
    (hDisj : ∀ id ∈ ids, ∀ i, i < n → id ≠ start + i)
    (hIdsNodup : ids.Nodup)
    (hTailAwayA : ∀ i, i < n → tailEnd.away (start + i) (start + i))
    (hTailAwayId : ∀ id ∈ ids, tailEnd.away id id) :
    LappIdChain g head (List.range' start n) ids tailEnd := by
  induction n generalizing start head ids with
  | zero =>
    obtain rfl : ids = [] := List.length_eq_zero_iff.mp hlen
    exact .nil (hHead rfl)
  | succ n ih =>
    cases ids with
    | nil => simp at hlen
    | cons id ids' =>
      have hlen' : ids'.length = n := by simp at hlen; exact hlen
      obtain ⟨hidNotIds', hIds'Nodup⟩ := List.nodup_cons.mp hIdsNodup
      rw [List.range'_succ]
      refine .cons (by simpa using hNodesA 0 (by omega)) (hNodesId id List.mem_cons_self)
        (hHeadPos (by omega))
        (by simpa using hFn 0 (by omega))
        (hSelf id List.mem_cons_self)
        (ih (start := start + 1) (head := .port start 1) (ids := ids') hlen'
          (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hNodesA (i + 1) (by omega))
          (fun x hx => hNodesId x (List.mem_cons_of_mem _ hx))
          (fun hn0 => by subst hn0; simpa using hTail (by omega))
          (fun hn1 => by simpa using hLink 0 (by omega))
          (fun i hi => by
            have h := hLink (i + 1) (by omega)
            have e1 : start + (i + 1) = start + 1 + i := by omega
            rwa [e1] at h)
          (fun hn1 => by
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
        hidNotIds'
        (by simpa using hTailAwayA 0 (by omega))
        (hTailAwayId id List.mem_cons_self)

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
      intro hmem
      obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hmem
      have hi' : i < ls'.length := hlen' ▸ hi
      have hw0 : g.HasWire (.port id 0) e := hwire 0 (Nat.zero_lt_succ _)
      have hwi : g.HasWire (.port (ids'[i]'hi) 0) (ls'[i]'hi') := hwire (i + 1) (Nat.succ_lt_succ hi')
      rw [hEq] at hwi
      have hLs := unique_mate (ends_unique wf) hw0 hwi
      have h0 := hinj 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi') hLs
      omega

private theorem fanFree_trace_no_dupNeg {o : Oracle} {r s : RefState} {fs : List Frame}
    (hff : FanFree r.net) (tr : Trace (RefFire o) fs r s) :
    ∀ f ∈ fs, f.action.negative ≠ .dupNeg := by
  induction tr with
  | nil => simp
  | cons edge _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | tail
    · cases edge with
      | fire live _ => exact (hff _ _ live.2.2.1).2
    · exact ih (hff.fire edge).1 f tail

/-- Exact `compileRoot allLAPP (churchId n)` head-beta + `DupTree` + `LAPP`-chain + `NFRC`
    reduction for EVERY `n ≥ 1`: terminates in `4 * n + 2` steps (`n - 1` `LAM × DUP−`,
    `n - 1` `ANN`, `0` `COMM`), reaches `FanFree` at step `2 * n` (zero unpaired-fan leakage),
    and halts at a 1-node net reading `idTerm`. -/
theorem churchId_ann_halt_exact (n : Nat) (hn : 1 ≤ n) :
    ∃ fsMid fsTail rMid z,
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (churchId n)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = 2 * n ∧
      fsTail.length = 2 * n + 2 ∧
      FanFree rMid.net ∧
      (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).length = 4 * n + 2 ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = n - 1 ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm := by
  -- 1. Analyze `compileRoot allLAPP (churchId n)`
  let body := Term.lam (iter n (.var 1) (.var 0))
  have ct : (churchId n).Closed := churchId_closed n
  have wf0 : (refInit allLAPP (churchId n)).net.WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed allLAPP _ ct
  -- Explicit builder trace for `churchId n`
  let s3 : Compiler.Builder :=
    ⟨4, [(3, .lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)],
     [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩
  let bIter := Compiler.emit allLAPP [.fn, .body, .body] (.port 3 2) s3 (iter n (.var 1) (.var 0))
  obtain ⟨hNextI, hNodesI, hWiresI, hUsesI⟩ :=
    emit_iter_allLAPP n 1 0 [.fn, .body, .body] (.port 3 2) s3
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
  have hbBindX : Compiler.bindTree bIter.1 (.port 3 1) (Compiler.binderSinks bIter.2) = bAfterX := by
    rw [hSinksX]; rfl
  let usesF : List Endpoint := (List.range' 4 n).map (fun j => Endpoint.port j 2)
  have hSinksF : Compiler.binderSinks (Compiler.outerUses bIter.2) = usesF := by
    rw [hOuterX]
    simp only [Compiler.binderSinks, List.filterMap_map, usesF]
    induction (List.range' 4 n) <;> simp_all
  let tF := Compiler.BinderUsePartition.layout bAfterX.next usesF
  have hLayoutF := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bAfterX (.port 2 1) usesF
  simp only [List.map_id] at hLayoutF
  have hSpecF := Compiler.BinderUsePartition.layout_spec bAfterX.next usesF
  have hNoEraseF : noErase tF := balanced_nonempty_noErase hSpecF.2.1 (by rw [hSpecF.1]; simp [usesF]; omega)
  have hLenTF : tF.nodes.length = n - 1 := by
    have h := tree_nodes_length_add_one hNoEraseF
    rw [hSpecF.1] at h; simp [usesF] at h; omega
  let bAfterF := Compiler.bindTree bAfterX (.port 2 1) usesF
  have hbAfterFNext : bAfterF.next = 2 * n + 3 := by
    have h1 := hLayoutF.1
    change bAfterF.next = bAfterX.next + tF.nodes.length at h1
    have h2 : bAfterX.next = 4 + n := hNextI
    omega
  let idNode := 2 * n + 3
  -- Relate `compileRoot allLAPP (churchId n)` to `bAfterF` + `idNode`
  have hBuilderEq : (rootFragment allLAPP (churchId n)).1 =
      ⟨idNode + 1,
       (idNode, Tag.lam) :: bAfterF.nodes,
       (.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: bAfterF.wires⟩ := by
    have hStep : (rootFragment allLAPP (churchId n)).1 =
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
    simp only [Compiler.bindTree, Compiler.bindTreeAux, Compiler.Builder.cell, Compiler.Builder.link, hbAfterFNext]
    rfl
  have hCompileEq : compileRoot allLAPP (churchId n) =
      ⟨((idNode, Tag.lam) :: bAfterF.nodes).reverse,
       ((.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: bAfterF.wires).reverse⟩ := by
    unfold compileRoot
    rw [hBuilderEq]
  let g0 := (refInit allLAPP (churchId n)).net
  have hg0Eq : g0 = compileRoot allLAPP (churchId n) := rfl
  have hNodesG0 : ∀ x, x ∈ g0.nodes ↔
      x = (idNode, .lam) ∨ x ∈ tF.nodes ∨
      x ∈ (List.range' 4 n).map (fun j => (j, Tag.lapp)) ∨
      x ∈ [(3, Tag.lam), (2, .lam), (1, .lapp), (0, .nfrcNeg)] := by
    intro x
    have hbn : bAfterF.nodes = tF.nodes ++ bAfterX.nodes := hLayoutF.2.1
    rw [hg0Eq, hCompileEq]
    simp only [List.mem_reverse, List.mem_cons, hbn, List.mem_append]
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
  have hWiresG0 : ∀ w, w ∈ g0.wires ↔
      w = (.port idNode 1, .port idNode 2) ∨ w = (.port 1 1, .port idNode 0) ∨
      w ∈ tF.wires id (.port 2 1) ∨ w = (.port 3 1, .port (3 + n) 1) ∨
      w ∈ iterChainWires 4 n (.port 3 2) ∨
      w ∈ [(.port 2 2, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)] := by
    intro w
    have hbw : bAfterF.wires = tF.wires id (.port 2 1) ++ bAfterX.wires := hLayoutF.2.2
    have hbw2 : bAfterX.wires = (.port 3 1, .port (3 + n) 1) :: bIter.1.wires := rfl
    rw [hg0Eq, hCompileEq]
    simp only [List.mem_reverse, List.mem_cons, hbw, hbw2, List.mem_append]
    rw [show bIter.1.wires = _ from hWiresI]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  have hIdMem0 : (idNode, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inl rfl)
  have hLamXMem0 : (3, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inr (.inr (.inr (by simp))))
  have hLappMem0 : ∀ i, i < n → (4 + i, .lapp) ∈ g0.nodes := fun i hi =>
    (hNodesG0 _).mpr (.inr (.inr (.inl (List.mem_map.mpr ⟨4 + i, mem_range'_iff.mpr ⟨by omega, by omega⟩, rfl⟩))))
  have hForkMem0 : ∀ x ∈ tF.nodes, x ∈ g0.nodes := fun x hx => (hNodesG0 x).mpr (.inr (.inl hx))
  have hForkIdRange : ∀ id, id ∈ tF.nodes.map Prod.fst → 4 + n ≤ id ∧ id < 2 * n + 3 := by
    intro id hid
    have hmem : id ∈ (tF.nodes.map Prod.fst).reverse := List.mem_reverse.mpr hid
    rw [hSpecF.2.2, mem_range'_iff] at hmem
    have hnextX : bAfterX.next = 4 + n := hNextI
    change bAfterX.next ≤ id ∧ id < bAfterX.next + tF.nodes.length at hmem
    omega
  -- 2. Stage 1 (2 steps): FrozenHeadBeta.two_firings on `churchId n`
  have hTwo := FrozenHeadBeta.two_firings FrozenBetaSimulation.ann (b := body) (x := idTerm) ct
  let r1 := FrozenHeadBeta.afterBeta body idTerm
  let trHead : Trace (RefFire FrozenBetaSimulation.ann)
      [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm]
      (refInit allLAPP (churchId n)) r1 :=
    .cons hTwo.1 (.cons hTwo.2 .nil)
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf0 trHead
  let base := FrozenHeadBeta.base body idTerm
  let d0 := base + 1
  have hBaseGt : idNode < base := g0.lt_nextId_of_mem hIdMem0
  have hNodes1 : ∀ id tag, (id, tag) ∈ r1.net.nodes ↔
      ((id, tag) ∈ g0.nodes ∧ 3 ≤ id) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
    intro id tag
    have hRotMem : (id, tag) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ↔
        ((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ (id = base ∧ tag = .app) ∨ (id = d0 ∧ tag = .nfrcNeg) := by
      change (id, tag) ∈ (contract nativeSignature g0 1 0 .lapp .nfrcNeg LazyIdentitySpine.patch).nodes ↔ _
      rw [FanExchangeGraph.contract_member]
      change (((id, tag) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨
        ∃ j, (j, tag) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ id = base + j) ↔ _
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
      · have hlt : id < base := g0.lt_nextId_of_mem old
        exact ⟨.inl ⟨old, by omega, by omega⟩, by omega, by omega⟩
      · exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  -- Helper: retain any wire in `g0` away from {0, 1, 2} into `r1`
  have hRetain1 : ∀ {x y : Endpoint},
      (∀ s, x ≠ .port 0 s ∧ x ≠ .port 1 s ∧ x ≠ .port 2 s) →
      (∀ s, y ≠ .port 0 s ∧ y ≠ .port 1 s ∧ y ≠ .port 2 s) →
      g0.HasWire x y → r1.net.HasWire x y := by
    intro x y hx hy hxy
    have hxAway10 : x.away 1 0 := by cases x with | pin _ => trivial | port m s => exact ⟨fun h => (hx s).2.1 (by simp [h]), fun h => (hx s).1 (by simp [h])⟩
    have hyAway10 : y.away 1 0 := by cases y with | pin _ => trivial | port m s => exact ⟨fun h => (hy s).2.1 (by simp [h]), fun h => (hy s).1 (by simp [h])⟩
    have hRot : (FrozenHeadBeta.rotated body idTerm).net.HasWire x y :=
      retain_wire hxy hxAway10 hyAway10
    have hAwayBase : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g0.wires →
        (∀ s, e ≠ .port 2 s) → e.away 2 base := by
      intro e he h2
      cases e with
      | pin _ => trivial
      | port m s =>
        have reg0 := FanNativeWires.Regular.of_wellFormed wf0
        obtain ⟨t, hm, _⟩ := reg0.declared he
        have hlt : m < base := g0.lt_nextId_of_mem hm
        exact ⟨fun h => h2 s (by simp [h]), by omega⟩
    exact retain_wire hRot
      (hAwayBase (FanNativeWires.end_of_wire hxy) (fun s => (hx s).2.2))
      (hAwayBase (FanNativeWires.end_of_wire hxy.symm) (fun s => (hy s).2.2))
  -- Spliced wires in `r1` via `FrozenHeadWires.wire_iff`
  have hWirePull : ∀ {e f : Endpoint}, e ≠ f →
      (∀ c arg, ContractColorExtension.Mono (FrozenHeadWires.pull d0 arg c) g0.wires → c e = c f) →
      r1.net.HasWire e f := fun {e f} hne h => (FrozenHeadWires.wire_iff (b := body) (x := idTerm) ct e f).mpr ⟨hne, h⟩
  have hPinD0 : r1.net.HasWire (.pin 0) (.port d0 1) := hWirePull (fun h => by cases h) (fun c arg hm => by
    have w := WireObservation.Monochrome.across hm
      (Or.inl ((hWiresG0 (.pin 0, .port 0 1)).mpr (.inr (.inr (.inr (.inr (.inr (by simp))))))))
    simpa [FrozenHeadWires.pull] using w)
  have hD0LamX : r1.net.HasWire (.port d0 0) (.port 3 0) := hWirePull (fun h => by have := (Endpoint.port.inj h).1; omega) (fun c arg hm => by
    have w := WireObservation.Monochrome.across hm
      (Or.inl ((hWiresG0 (.port 2 2, .port 3 0)).mpr (.inr (.inr (.inr (.inr (.inr (by simp))))))))
    simpa [FrozenHeadWires.pull] using w)
  -- `idNode` self-wire & connection to `tF`'s root
  have hIdSelf1 : r1.net.HasWire (.port idNode 1) (.port idNode 2) :=
    hRetain1 (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega⟩)
             (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega⟩)
             (Or.inl ((hWiresG0 _).mpr (.inl rfl)))
  have hDupRoot1 : ∀ w, w ∈ tF.wires id (.port 2 1) →
      r1.net.HasWire (if w.1 = .port 2 1 then .port idNode 0 else w.1) w.2 := by
    intro w hw
    have hw0 : g0.HasWire w.1 w.2 := Or.inl ((hWiresG0 w).mpr (.inr (.inr (.inl hw))))
    -- Every `w.2` in `tF.wires` is a port of a fork (`≥ 4 + n`) or a leaf (`4 .. 3 + n`), hence away from 0, 1, 2!
    have hLowTree : ∀ {t : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
        noErase t →
        (∀ x ∈ t.nodes, 3 ≤ x.1) →
        (∀ u ∈ t.uses, ∀ s, u ≠ .port 0 s ∧ u ≠ .port 1 s ∧ u ≠ .port 2 s) →
        (∀ s, src ≠ .port 0 s ∧ src ≠ .port 1 s) →
        ∀ a b, (a, b) ∈ t.wires id src →
          (∀ s, b ≠ .port 0 s ∧ b ≠ .port 1 s ∧ b ≠ .port 2 s) ∧
          (a = src ∨ ∀ s, a ≠ .port 0 s ∧ a ≠ .port 1 s ∧ a ≠ .port 2 s) := by
      intro t
      induction t with
      | erase _ => intro _ hne; exact hne.elim
      | leaf u =>
        intro src _ _ huses _ a b hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab)
        exact ⟨huses _ List.mem_cons_self, .inl rfl⟩
      | fork d l r ihL ihR =>
        intro src hne hnodes huses hsrc a b hab
        have hd3 : 3 ≤ d := hnodes (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
        simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with (hr | hl) | ⟨rfl, rfl⟩
        · obtain ⟨hb, ha⟩ := ihR (src := .port d 2) hne.2
            (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_right _ hu))
            (fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                       by intro h; have := (Endpoint.port.inj h).1; omega⟩) a b hr
          refine ⟨hb, .inr ?_⟩
          rcases ha with rfl | ha'
          · intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega⟩
          · exact ha'
        · obtain ⟨hb, ha⟩ := ihL (src := .port d 1) hne.1
            (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_left _ hu))
            (fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                       by intro h; have := (Endpoint.port.inj h).1; omega⟩) a b hl
          refine ⟨hb, .inr ?_⟩
          rcases ha with rfl | ha'
          · intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega⟩
          · exact ha'
        · exact ⟨fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                           by intro h; have := (Endpoint.port.inj h).1; omega,
                           by intro h; have := (Endpoint.port.inj h).1; omega⟩, .inl rfl⟩
    obtain ⟨hbAway, haCase⟩ := hLowTree hNoEraseF
      (fun x hx => by have h := hForkIdRange x.1 (List.mem_map_of_mem hx); omega)
      (fun u hu => by
        rw [hSpecF.1] at hu
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        rw [mem_range'_iff] at hj
        intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega⟩)
      (fun s => ⟨(fun h => by cases h), (fun h => by cases h)⟩) w.1 w.2 hw
    split
    · rename_i heq
      rw [heq] at hw0
      have hne : Endpoint.port idNode 0 ≠ w.2 := by
        -- w.2 is either a fork (`< idNode`) or a leaf (`4..3+n < idNode`)
        have hlt2 : ∀ {t : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
            noErase t → (∀ x ∈ t.nodes, x.1 < idNode) →
            (∀ u ∈ t.uses, u ≠ .port idNode 0) →
            ∀ a b, (a, b) ∈ t.wires id src → b ≠ .port idNode 0 := by
          intro t
          induction t with
          | erase _ => intro _ hne; exact hne.elim
          | leaf u =>
            intro _ _ _ hu a b hab
            obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab)
            exact hu _ List.mem_cons_self
          | fork d l r ihL ihR =>
            intro _ hne hnd hu a b hab
            simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
            rcases hab with (hr | hl) | ⟨_, rfl⟩
            · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
                (fun u hm => hu u (List.mem_append_right _ hm)) a b hr
            · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
                (fun u hm => hu u (List.mem_append_left _ hm)) a b hl
            · have hdLt := hnd (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
              intro h; have := (Endpoint.port.inj h).1; omega
        exact (hlt2 hNoEraseF
          (fun x hx => (hForkIdRange x.1 (List.mem_map_of_mem hx)).2)
          (fun u hu => by
            rw [hSpecF.1] at hu
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
            rw [mem_range'_iff] at hj
            intro h; have := (Endpoint.port.inj h).1; omega)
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
    · rename_i hne21
      rcases haCase with haEq | haAway
      · exact (hne21 haEq).elim
      · exact hRetain1 haAway hbAway hw0
  -- Build `DupTree r1.net (.port idNode 0) (tF.nodes.map Prod.fst).reverse usesF`
  have hTreeWires1 : ∀ w ∈ tF.wires id (.port idNode 0), r1.net.HasWire w.1 w.2 := by
    intro w hw
    cases htf : tF with
    | erase _ => rw [htf] at hNoEraseF; exact hNoEraseF.elim
    | leaf u =>
      rw [htf] at hw
      obtain rfl := List.mem_singleton.mp hw
      have h := hDupRoot1 (.port 2 1, u) (by rw [htf]; exact List.mem_cons_self)
      simpa using h
    | fork d l r =>
      rw [htf] at hw
      simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton] at hw
      have hSub : ∀ {t : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
          noErase t → (∀ x ∈ t.nodes, 3 ≤ x.1) → src ≠ .port 2 1 →
          ∀ a b, (a, b) ∈ t.wires id src → a ≠ .port 2 1 := by
        intro t
        induction t with
        | erase _ => intro _ hne; exact hne.elim
        | leaf _ => intro _ _ _ hs a b hab; obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact hs
        | fork d' l' r' ihL ihR =>
          intro src hne hnd hs a b hab
          have hd3 : 3 ≤ d' := hnd (d', .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
          simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
          rcases hab with (hr' | hl') | ⟨rfl, _⟩
          · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
              (by intro e; have := (Endpoint.port.inj e).1; omega) a b hr'
          · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
              (by intro e; have := (Endpoint.port.inj e).1; omega) a b hl'
          · exact hs
      have hd3 : 3 ≤ d := by
        have hdMem : (d, .dupNeg) ∈ tF.nodes := by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes]
        have := hForkIdRange d (List.mem_map_of_mem hdMem); omega
      rcases hw with (hr | hl) | rfl
      · have hwIn : w ∈ tF.wires id (.port 2 1) := by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires, hr]
        have h := hDupRoot1 w hwIn
        have hne21 : w.1 ≠ .port 2 1 :=
          hSub (by rw [htf] at hNoEraseF; exact hNoEraseF.2)
            (fun x hx => by
              have xm : x ∈ tF.nodes := by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes, hx]
              have := hForkIdRange x.1 (List.mem_map_of_mem xm); omega)
            (by intro e; have := (Endpoint.port.inj e).1; omega) w.1 w.2 hr
        simpa [hne21] using h
      · have hwIn : w ∈ tF.wires id (.port 2 1) := by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires, hl]
        have h := hDupRoot1 w hwIn
        have hne21 : w.1 ≠ .port 2 1 :=
          hSub (by rw [htf] at hNoEraseF; exact hNoEraseF.1)
            (fun x hx => by
              have xm : x ∈ tF.nodes := by rw [htf]; simp [Compiler.BinderUsePartition.Tree.nodes, hx]
              have := hForkIdRange x.1 (List.mem_map_of_mem xm); omega)
            (by intro e; have := (Endpoint.port.inj e).1; omega) w.1 w.2 hl
        simpa [hne21] using h
      · have h := hDupRoot1 (.port 2 1, .port d 0) (by rw [htf]; simp [Compiler.BinderUsePartition.Tree.wires])
        simpa using h
  have hDupTree1 : DupTree r1.net (.port idNode 0) (tF.nodes.map Prod.fst).reverse usesF := by
    rw [← hSpecF.1]
    exact tree_to_dupTree hNoEraseF hSpecF.2.2
      (fun x hx => (hNodes1 x.1 x.2).mpr (.inl ⟨hForkMem0 x hx, by
        have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega⟩))
      hTreeWires1
      (fun e he id hlo hhi => by
        rw [hSpecF.1] at he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        rw [mem_range'_iff] at hj
        have hnextX : bAfterX.next = 4 + n := hNextI
        exact ⟨by omega, by omega⟩)
  -- 3. Stage 2 (2 * (n - 1) steps): Eliminate the entire `DupTree` via `DupTree.elim_identity`!
  let forksF := (tF.nodes.map Prod.fst).reverse
  have hForksLen : forksF.length = n - 1 := by simp [forksF, hLenTF]
  have hIdMem1 : (idNode, .lam) ∈ r1.net.nodes := (hNodes1 idNode .lam).mpr (.inl ⟨hIdMem0, by omega⟩)
  obtain ⟨trDup, rMid, ids, htrDup, hlenDup, hlamDup, hannDup, hnoCommDup, hidsLen, hidsProp, hidsWire, hMidNodes, hMidWires⟩ :=
    hDupTree1.elim_identity wf1 hIdMem1 hIdSelf1
      (fun h => by have := hForkIdRange idNode (List.mem_reverse.mp h); omega)
      (fun e he => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
      (fun x hx e he => by
        have hxR := hForkIdRange x (List.mem_reverse.mp hx)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
  have wfMid : rMid.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf1 htrDup
  -- Prove `rMid.net` is 100% `FanFree`!
  have hMidNodesExact : ∀ id tag, (id, tag) ∈ rMid.net.nodes ↔
      (id = d0 ∧ tag = .nfrcNeg) ∨ (id = 3 ∧ tag = .lam) ∨
      (4 ≤ id ∧ id < 4 + n ∧ tag = .lapp) ∨ (id ∈ ids ∧ tag = .lam) := by
    intro id tag
    rw [hMidNodes, hNodes1]
    constructor
    · rintro (⟨⟨h0, hge3⟩ | ⟨rfl, rfl⟩, hneId, hnotF⟩ | ⟨hid, rfl⟩)
      · rw [hNodesG0] at h0
        rcases h0 with hEq | hInTF | hInLapp | hInHdr
        · exact False.elim (hneId (Prod.mk.inj hEq).1)
        · exact False.elim (hnotF (List.mem_reverse.mpr (List.mem_map_of_mem hInTF)))
        · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hInLapp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          rw [mem_range'_iff] at hj
          exact .inr (.inr (.inl ⟨hj.1, hj.2, rfl⟩))
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hInHdr
          rcases hInHdr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · omega
          · omega
          · omega
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr (.inr ⟨hid, rfl⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hid, rfl⟩)
      · exact .inl ⟨.inr ⟨rfl, rfl⟩, by omega, fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega⟩
      · exact .inl ⟨.inl ⟨hLamXMem0, by omega⟩, by omega, fun h => by have := hForkIdRange 3 (List.mem_reverse.mp h); omega⟩
      · exact .inl ⟨.inl ⟨by simpa [show 4 + (id - 4) = id by omega] using hLappMem0 (id - 4) (by omega), by omega⟩,
          by omega, fun h => by have := hForkIdRange id (List.mem_reverse.mp h); omega⟩
      · exact .inr ⟨hid, rfl⟩
  have hFanFreeMid : FanFree rMid.net := by
    intro id tag hmem
    rw [hMidNodesExact] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, by decide⟩
  -- Helper: retain any wire of `r1` with endpoints in `{.pin 0, d0, 3, 4..3+n}` into `rMid`
  have hAwayIdForks : ∀ {e : Endpoint},
      (e = .pin 0 ∨ ∃ m s, e = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      e.away idNode idNode ∧ ∀ x ∈ forksF, e.away x x := by
    intro e he
    rcases he with rfl | ⟨m, s, rfl, hm⟩
    · exact ⟨trivial, fun _ _ => trivial⟩
    · refine ⟨⟨by omega, by omega⟩, fun x hx => ?_⟩
      have hxR := hForkIdRange x (List.mem_reverse.mp hx)
      exact ⟨by omega, by omega⟩
  have hRetainMid : ∀ {x y : Endpoint},
      (x = .pin 0 ∨ ∃ m s, x = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      (y = .pin 0 ∨ ∃ m s, y = .port m s ∧ (m = d0 ∨ m = 3 ∨ (4 ≤ m ∧ m < 4 + n))) →
      r1.net.HasWire x y → rMid.net.HasWire x y := by
    intro x y hx hy hxy
    have hxA := hAwayIdForks hx
    have hyA := hAwayIdForks hy
    exact hMidWires x y hxA.1 hyA.1 (fun d hd => ⟨hxA.2 d hd, hyA.2 d hd⟩) hxy
  -- 4. Stage 3 (1 unpaired step): `LAM × NFRC−` on `(3, d0)` in `rMid`
  have hPinD0Mid : rMid.net.HasWire (.pin 0) (.port d0 1) :=
    hRetainMid (.inl rfl) (.inr ⟨d0, 1, rfl, .inl rfl⟩) hPinD0
  have hLamXD0Mid : rMid.net.HasWire (.port 3 0) (.port d0 0) :=
    (hRetainMid (.inr ⟨d0, 0, rfl, .inl rfl⟩) (.inr ⟨3, 0, rfl, .inr (.inl rfl)⟩) hD0LamX).symm
  have hVarXMid : rMid.net.HasWire (.port 3 1) (.port (3 + n) 1) :=
    hRetainMid (.inr ⟨3, 1, rfl, .inr (.inl rfl)⟩) (.inr ⟨3 + n, 1, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
      (hRetain1 (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
        (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                   by intro h; have := (Endpoint.port.inj h).1; omega,
                   by intro h; have := (Endpoint.port.inj h).1; omega⟩)
        (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inl rfl)))))))
  have hBodyXMid : rMid.net.HasWire (.port 3 2) (.port 4 0) :=
    hRetainMid (.inr ⟨3, 2, rfl, .inr (.inl rfl)⟩) (.inr ⟨4, 0, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
      (hRetain1 (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
        (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)
        (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inl (mem_iterChainWires_head hn)))))))))
  obtain ⟨fUnf, r3, trUnf, hfUnf, hr3Nodes, hPinLamX, hLamXNp, hNpTail, hLamXNn, hNnHead, hr3Retain⟩ :=
    lam_nfrc_unfold_step FrozenBetaSimulation.ann wfMid
      ((hMidNodesExact 3 .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)))
      ((hMidNodesExact d0 .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩))
      hPinD0Mid hLamXD0Mid hVarXMid hBodyXMid
      trivial ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  let lamX := rMid.net.nextId
  let np := lamX + 1
  let nn := lamX + 2
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wfMid trUnf
  have hIdsDisj : ∀ id ∈ ids, id ≠ d0 ∧ id ≠ 3 ∧ ∀ i, i < n → id ≠ 4 + i := by
    intro id hid
    have hf := (hidsProp id hid).2.1
    refine ⟨hf d0 .nfrcNeg ((hNodes1 d0 .nfrcNeg).mpr (.inr ⟨rfl, rfl⟩)) (by omega)
              (fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega),
            hf 3 .lam ((hNodes1 3 .lam).mpr (.inl ⟨hLamXMem0, by omega⟩)) (by omega)
              (fun h => by have := hForkIdRange 3 (List.mem_reverse.mp h); omega),
            fun i hi => hf (4 + i) .lapp ((hNodes1 (4 + i) .lapp).mpr (.inl ⟨hLappMem0 i hi, by omega⟩)) (by omega)
              (fun h => by have := hForkIdRange (4 + i) (List.mem_reverse.mp h); omega)⟩
  have hIdsLtLamX : ∀ id ∈ ids, id < lamX := fun id hid => rMid.net.lt_nextId_of_mem (hidsProp id hid).1
  have hLappLtLamX : ∀ i, i < n → 4 + i < lamX := fun i hi =>
    rMid.net.lt_nextId_of_mem ((hMidNodesExact (4 + i) .lapp).mpr (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩))))
  have hIdsNodup : ids.Nodup :=
    nodup_of_wired_distinct wfMid hidsLen hidsWire (fun i j hi hj hEq => by
      simp only [usesF, List.getElem_map, List.getElem_range'] at hEq
      have := (Endpoint.port.inj hEq).1; omega)
  -- 5. Stage 4 (2 * n unpaired steps): Peel the `n`-link `LappIdChain` behind `nn`!
  have hChain3 : LappIdChain r3.net (.port nn 0) (List.range' 4 n) ids (.port np 0) :=
    lappIdChain_of_range' (by simpa [usesF] using hidsLen)
      (fun i hi => (hr3Nodes (4 + i) .lapp).mpr (.inl ⟨(hMidNodesExact (4 + i) .lapp).mpr
        (.inr (.inr (.inl ⟨by omega, by omega, rfl⟩))), by omega, by omega⟩))
      (fun id hid => (hr3Nodes id .lam).mpr (.inl ⟨(hidsProp id hid).1, (hIdsDisj id hid).2.1, (hIdsDisj id hid).1⟩))
      (fun hn0 => by omega)
      (fun _ => hNnHead)
      (fun i hi => hr3Retain _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (hRetainMid (.inr ⟨4 + i, 1, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
          (.inr ⟨4 + i + 1, 0, rfl, .inr (.inr ⟨by omega, by omega⟩)⟩)
          (hRetain1 (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                               by intro h; have := (Endpoint.port.inj h).1; omega,
                               by intro h; have := (Endpoint.port.inj h).1; omega⟩)
                    (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                               by intro h; have := (Endpoint.port.inj h).1; omega,
                               by intro h; have := (Endpoint.port.inj h).1; omega⟩)
                    (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inl (mem_iterChainWires_link hi)))))))))))
      (fun _ => by
        have hEq : 4 + n - 1 = 3 + n := by omega
        have h : r3.net.HasWire (.port (3 + n) 1) (.port np 0) := hNpTail.symm
        rwa [← hEq] at h)
      (fun i hi => by
        have hiU : i < usesF.length := by simp [usesF]; exact hi
        have hw := (hidsWire i hiU).symm
        simp only [usesF, List.getElem_map, List.getElem_range', Nat.one_mul] at hw
        have hidMem : ids[i]'(hidsLen ▸ hiU) ∈ ids := List.getElem_mem _
        exact hr3Retain _ _ ⟨by omega, by omega⟩ ⟨(hIdsDisj _ hidMem).2.1, (hIdsDisj _ hidMem).1⟩ hw)
      (fun id hid => hr3Retain _ _ ⟨(hIdsDisj id hid).2.1, (hIdsDisj id hid).1⟩
        ⟨(hIdsDisj id hid).2.1, (hIdsDisj id hid).1⟩ (hidsProp id hid).2.2)
      (fun id hid i hi => (hIdsDisj id hid).2.2 i hi)
      hIdsNodup
      (fun i hi => by have hlt := hLappLtLamX i hi; exact ⟨by omega, by omega⟩)
      (fun id hid => by have hlt := hIdsLtLamX id hid; exact ⟨by omega, by omega⟩)
  obtain ⟨trPeel, r4, nn', htrPeel, hlenPeel, hplainPeel, hnn'Mem, hLamXNn', hNn'Np, hr4Nodes, hr4Retain⟩ :=
    hChain3.peel FrozenBetaSimulation.ann wf3
      ((hr3Nodes nn .nfrcNeg).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
      hLamXNn
      (by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; have := hLappLtLamX (nn - 4) (by omega); omega)
      (fun h => by have := hIdsLtLamX nn h; omega)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨by omega, by omega⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨by omega, by omega⟩)
  have wf4 : r4.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf3 htrPeel
  -- 6. Stage 5 (1 unpaired step): `NFRC+ × NFRC−` on `(np, nn')`!
  have hNpMem4 : (np, .nfrcPos) ∈ r4.net.nodes :=
    (hr4Nodes np .nfrcPos).mpr (.inl ⟨(hr3Nodes np .nfrcPos).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))),
      by omega, by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; have := hLappLtLamX (np - 4) (by omega); omega,
      fun h => by have := hIdsLtLamX np h; omega⟩)
  have hPinLamX4 : r4.net.HasWire (.pin 0) (.port lamX 0) :=
    hr4Retain _ _ trivial ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨trivial, ⟨by omega, by omega⟩⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨trivial, ⟨by omega, by omega⟩⟩)
      hPinLamX
  have hLamXNp4 : r4.net.HasWire (.port lamX 1) (.port np 1) :=
    hr4Retain _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun a ha => by rw [mem_range'_iff] at ha; have := hLappLtLamX (a - 4) (by omega); exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun id hid => by have := hIdsLtLamX id hid; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      hLamXNp
  have hLamXNeNn' : lamX ≠ nn' := by
    rintro rfl
    have h1 := (hr4Nodes lamX .lam).mpr (.inl ⟨(hr3Nodes lamX .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)),
      by omega, by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; have := hLappLtLamX (lamX - 4) (by omega); omega,
      fun h => by have := hIdsLtLamX lamX h; omega⟩)
    cases (FanNativeWires.Regular.of_wellFormed wf4).tag_eq h1 hnn'Mem
  obtain ⟨fFin, z, trFin, hfFin, hzNodes, hzSelf, hzRetain⟩ :=
    nfrc_annihilate_step FrozenBetaSimulation.ann wf4 hNpMem4 hnn'Mem hNn'Np.symm hLamXNp4 hLamXNn'.symm
      ⟨by omega, hLamXNeNn'⟩ ⟨by omega, hLamXNeNn'⟩ (fun h => by cases h)
  have wfZ : z.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf4 trFin
  have hzPin : z.net.HasWire (.pin 0) (.port lamX 0) :=
    hzRetain _ _ trivial ⟨by omega, hLamXNeNn'⟩ hPinLamX4
  have hzOnly : ∀ m tag, (m, tag) ∈ z.net.nodes ↔ m = lamX ∧ tag = .lam := by
    intro m tag
    rw [hzNodes, hr4Nodes, hr3Nodes, hMidNodesExact]
    constructor
    · rintro ⟨h4, hneNp, hneNn'⟩
      rcases h4 with ⟨h3, hneNn, hnotA, hnotId⟩ | ⟨rfl, rfl⟩
      · rcases h3 with ⟨hM, hne3, hneD0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hid, rfl⟩
          · exact False.elim (hneD0 rfl)
          · exact False.elim (hne3 rfl)
          · exact False.elim (hnotA (mem_range'_iff.mpr ⟨hlo, hhi⟩))
          · exact False.elim (hnotId hid)
        · exact ⟨rfl, rfl⟩
        · exact False.elim (hneNp rfl)
        · exact False.elim (hneNn rfl)
      · exact False.elim (hneNn' rfl)
    · rintro ⟨rfl, rfl⟩
      exact ⟨.inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega,
        by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; have := hLappLtLamX (lamX - 4) (by omega); omega,
        fun h => by have := hIdsLtLamX lamX h; omega⟩, by omega, hLamXNeNn'⟩
  obtain ⟨hNoAct, _, hReads⟩ := single_id_lam_terminal_and_reads wfZ hzOnly hzPin hzSelf
  -- 7. Assemble `fsMid` (`trHead ++ trDup`, length `2 * n`) and `fsTail` (`trUnf ++ trPeel ++ trFin`, length `2 * n + 2`)
  let fsMid := [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm] ++ trDup
  let fsTail := [fUnf] ++ (trPeel ++ [fFin])
  have htrMid : Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (churchId n)) rMid :=
    trHead.append htrDup
  have htrTail : Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z :=
    trUnf.append (htrPeel.append trFin)
  have hTailPlain : ∀ f ∈ fsTail, f.action.pairing = none := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h23
    · obtain rfl := List.mem_singleton.mp h1; rw [hfUnf]; rfl
    · rcases List.mem_append.mp h23 with h2 | h3
      · exact hplainPeel f h2
      · obtain rfl := List.mem_singleton.mp h3; rw [hfFin]; rfl
  have hTailCountLam : fsTail.countP (fun f => f.action == actionOf .lam .dupNeg false) = 0 := by
    rw [List.countP_eq_zero]
    intro f hf hEq
    have hact := beq_iff_eq.mp hEq
    have hnd := fanFree_trace_no_dupNeg hFanFreeMid htrTail f hf
    rw [hact] at hnd; exact hnd rfl
  have hTailCountAnn : fsTail.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]
    intro f hf hEq
    have hp := hTailPlain f hf
    have hact := beq_iff_eq.mp hEq
    rw [hact] at hp; cases hp
  refine ⟨fsMid, fsTail, rMid, z, htrMid, htrTail, ?_, ?_, hFanFreeMid, hTailPlain, ?_, ?_, ?_, ?_, hNoAct, hReads⟩
  · simp [fsMid, hlenDup, hLenTF]; omega
  · simp [fsTail, hlenPeel]
  · simp [fsMid, fsTail, hlenDup, hLenTF, hlenPeel]; omega
  · simp only [List.countP_append, hTailCountLam, Nat.add_zero]
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hlamDup, List.length_reverse,
      List.length_map, hLenTF, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .lam .dupNeg false) = false := by decide
    simp [hne1, hne2]
  · simp only [List.countP_append, hTailCountAnn, Nat.add_zero]
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hannDup, List.length_reverse,
      List.length_map, hLenTF, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .dupPos .dupNeg true) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .dupPos .dupNeg true) = false := by decide
    simp [hne1, hne2]
  · intro f hf
    rcases List.mem_append.mp hf with hM | hT
    · rcases List.mem_append.mp hM with hH | hD
      · rcases List.mem_cons.mp hH with rfl | hH2
        · simp only [FrozenHeadBeta.rotationEvent]; decide
        · obtain rfl := List.mem_singleton.mp hH2; simp only [FrozenHeadBeta.betaEvent]; decide
      · exact hnoCommDup f hD
    · rw [hTailPlain f hT]; decide

/-! ### Section 2E: Parametric `∀ n ≥ 2` `O4` Closure & 5-Way Strict Separation for `churchId n` -/

private theorem fanFree_of_trace {o : Oracle} {r s : RefState} {fs : List Frame}
    (hff : FanFree r.net) (tr : Trace (RefFire o) fs r s) : FanFree s.net := by
  induction tr with
  | nil => exact hff
  | cons edge _ ih => exact ih (hff.fire edge).1

/-- Any fan-free native halt whose root reads back to the source β-normal form
    automatically satisfies `LampingNeededCertificate.CoversNeeded` against the
    upstream Flatency needed-evaluator graph. -/
theorem coversNeeded_of_fanFree_readsRoot {o : Oracle} {A : Placement} {t v : Term}
    {fs : List Frame} {z : RefState}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    (tr : Trace (RefFire o) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (ff : FanFree z.net)
    (hReads : ReadsRoot z.net v) :
    LampingNeededCertificate.CoversNeeded ct z.net (LampingTerminalPaths.referenceKeys z) := by
  obtain ⟨k, hk⟩ := hReads
  have hKeyed : LineageRootObservation.read z.net (LampingTerminalPaths.referenceKeys z) k
      (LampingTerminalPaths.rootCursor Lineage.Request) = some v := by
    rw [FanFreeReadback.fan_free_read (LampingTerminalPaths.referenceKeys z)
      (fun n h => (ff n .dupPos h).1 rfl) (fun n h => (ff n .dupNeg h).2 rfl)]
    exact hk
  have hTerm : Terminal (RefStep o) z := (ref_terminal_iff o z).mpr stop
  have hCert : LampingTerminalPaths.Certificate t z.net (LampingTerminalPaths.referenceKeys z) :=
    (LampingTerminalPaths.halt_iff (LampingTerminalPaths.referenceKeys z) ct tr.steps hTerm).mpr
      ⟨v, k, hKeyed, nf⟩
  exact (LampingNeededCertificate.certificate_iff (LampingTerminalPaths.referenceKeys z)
    ct tr.steps hTerm).mp hCert

/-- General non-typability obstruction for `FrozenBetaSimulation.Typed` (without even
    requiring disjoint polarities): any duplicating redex `(λx. body) (λy. argBody)` where
    `x` occurs at least twice in `body` and is applied as a function at least once cannot be
    typed in ANY `FrozenBetaSimulation.Interfaces Q`. -/
theorem frozenTyped_dup_applied_lam_false {Q : Type} {S : FrozenBetaSimulation.Interfaces Q}
    {ctx : Nat → Q} {body argBody : Term} {τ : Q}
    (hdup : 2 ≤ (Compiler.lexicalSites 0 body).length)
    (hApp : ∀ (ctx' : Nat → Q) (k : Q),
      FrozenBetaSimulation.Typed S ctx' body k → S.Application (ctx' 0)) :
    ¬ FrozenBetaSimulation.Typed S ctx (.app (.lam body) (.lam argBody)) τ := by
  intro ty
  match ty with
  | .app (k := k0) hf ha _ =>
    cases hf with
    | lam hbody _ usage =>
      have hneg : 0 < S.neg (S.dom k0) := by
        rcases usage with few | pos
        · omega
        · exact pos
      cases ha with
      | lam _ hLamArg _ =>
        obtain ⟨_, hcodPos, hcodLt⟩ := hLamArg hneg
        have hAppDom := hApp _ _ hbody
        dsimp [FrozenBetaSimulation.extend] at hAppDom
        obtain ⟨_, _, hdomLt⟩ := hAppDom.1 hcodPos
        omega

private theorem lexicalSites_iter_succ (n i : Nat) :
    (Compiler.lexicalSites (i + 1) (iter n (.var (i + 1)) (.var i))).length = n := by
  induction n with
  | zero => simp [iter, Compiler.lexicalSites]
  | succ n ih => simp [iter, Compiler.lexicalSites, ih]

private theorem lexicalSites_iter_zero (n : Nat) :
    (Compiler.lexicalSites 0 (iter n (.var 0) (.var 0))).length = n + 1 := by
  induction n with
  | zero => simp [iter, Compiler.lexicalSites]
  | succ n ih => simp [iter, Compiler.lexicalSites, ih]

private theorem iter_not_scoped_one (n : Nat) (hn : 1 ≤ n) :
    ¬ (iter n (.var 1) (.var 0)).Scoped 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro hs
  exact Nat.lt_irrefl 1 hs.1

/-- Every `churchId n` (`n ≥ 2`) is non-affine. -/
theorem churchId_not_affine (n : Nat) (hn : 2 ≤ n) : ¬ (churchId n).Affine := by
  intro haff
  have h1 : (Compiler.lexicalSites 0 (.lam (iter n (.var 1) (.var 0)))).length ≤ 1 := haff.1.2
  simp only [Compiler.lexicalSites, List.length_map, lexicalSites_iter_succ] at h1
  omega

/-- Every `churchId n` (`n ≥ 2`) is untypable in `FrozenBetaSimulation.Typed` for EVERY
    interface system `S` (even without disjoint polarities). -/
theorem churchId_not_frozenTyped (n : Nat) (hn : 2 ≤ n) :
    ¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx (churchId n) τ := by
  rintro ⟨Q, S, ctx, τ, ty⟩
  refine frozenTyped_dup_applied_lam_false (S := S) (ctx := ctx) (τ := τ)
    (body := .lam (iter n (.var 1) (.var 0))) (argBody := .var 0) ?_ ?_ ty
  · simp [Compiler.lexicalSites, lexicalSites_iter_succ]; omega
  · intro ctx' k hlam
    have hAppVar1 : ∀ {t : Term} {c : Nat → Q} {q : Q},
        FrozenBetaSimulation.Typed S c (.app (.var 1) t) q → S.Application (c 1) := by
      intro t c q h
      cases h with
      | app hf _ ha =>
        cases hf
        exact ha
    cases hlam with
    | lam hiter _ _ =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hAppVar1 hiter

/-- Every `churchId n` (`n ≥ 2`) is untypable in `FrozenExpansionTransfer.Typed`. -/
private theorem churchId_not_oldTyped (n : Nat) (hn : 2 ≤ n) {ctx τ} :
    ¬ FrozenExpansionTransfer.Typed ctx (churchId n) τ := by
  intro ty
  cases ty with
  | app hf ha _ =>
    cases hf with
    | lam _ usage =>
      rcases usage with atom | few
      · cases ha; cases atom
      · simp [Compiler.lexicalSites, lexicalSites_iter_succ] at few
        omega

/-- Every `churchId n` (`n ≥ 2`) lies strictly outside `LampingCommCriterion.Covered`. -/
theorem churchId_not_lampingCovered (n : Nat) (hn : 2 ≤ n) :
    ¬ LampingCommCriterion.Covered (churchId n) := by
  intro cov
  generalize heq : churchId n = s at cov
  cases cov with
  | previous old =>
    cases old with
    | typed _ ty =>
      rw [← heq] at ty
      exact churchId_not_oldTyped n hn ty
    | discard body _ =>
      simp only [churchId, church, DiscardedSourceHistories.program] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      have hcl : (Term.lam (iter n (.var 1) (.var 0))).Closed := hlam ▸ body.closed
      exact iter_not_scoped_one n (by omega) hcl
  | separate _ sep =>
    rw [← heq] at sep
    obtain ⟨Q, S, ctx, τ, ty, _⟩ := sep
    exact churchId_not_frozenTyped n hn ⟨Q, S, ctx, τ, ty⟩
  | discard body _ =>
    simp only [churchId, church, DiscardedSourceHistories.program] at heq
    have hlam := Term.lam.inj (Term.app.inj heq).1
    have hcl : (Term.lam (iter n (.var 1) (.var 0))).Closed := hlam ▸ body.native.1
    exact iter_not_scoped_one n (by omega) hcl

/-- Every `churchId n` (`n ≥ 2`) lies strictly outside `ConservativeHeadAcceptance.Covered`. -/
theorem churchId_not_headCovered (n : Nat) (hn : 2 ≤ n) :
    ¬ ConservativeHeadAcceptance.Covered (churchId n) := by
  rintro ⟨v, k, cv, nf, head⟩
  have hred : ∀ {b s w}, ConservativeHeadAcceptance.Head b s w → b.Closed → b.normal = true →
      s = churchId n → False := by
    intro b s w ctx
    cases ctx with
    | base =>
      intro _ hnf heq
      have hnb := (Term.nextBeta_none_iff _).mpr hnf
      rw [heq] at hnb
      cases hnb
    | identity _ =>
      intro _ _ heq
      simp only [churchId, church] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      cases hlam
    | discard prior _ =>
      intro cb _ heq
      simp only [churchId, church, DiscardedSourceHistories.program] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      have hcl : (Term.lam (iter n (.var 1) (.var 0))).Closed := hlam ▸ prior.closed cb
      exact iter_not_scoped_one n (by omega) hcl
  exact hred head cv nf rfl

/-- Every `churchId n` (`n ≥ 2`) lies strictly outside `UnpairedFrontier`:
    any all-ANN run requires `n - 1 ≥ 1` fan annihilations, contradicting an ordinary
    (pairing-free) halt via `FixedReference.same_terminal`. -/
theorem churchId_not_unpairedFrontier (n : Nat) (hn : 2 ≤ n) :
    ¬ UnpairedFrontier (churchId n) := by
  intro huf
  obtain ⟨_, all⟩ := huf.ordinary
  obtain ⟨gs, u, trU, stopU, plainU, _⟩ := all (FixedReference.oracle true)
  obtain ⟨fsMid, fsTail, _, z, trMid, trTail, _, _, _, _, _, _, hAnn, _, stopZ, _⟩ :=
    churchId_ann_halt_exact n (by omega)
  have wf0 : FixedReference.WF (refInit allLAPP (churchId n)) :=
    compileRoot_wellFormed allLAPP (churchId n) (churchId_closed n)
  have ⟨_, hPerm⟩ := FixedReference.same_terminal wf0 (trMid.append trTail) trU
    ((ref_terminal_iff _ z).mpr stopZ) ((ref_terminal_iff _ u).mpr stopU)
  have hCountAnn : ((fsMid ++ fsTail).map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) =
      (gs.map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) :=
    hPerm.countP_eq _
  have hLeft : ((fsMid ++ fsTail).map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) = n - 1 := by
    rw [List.countP_map]; exact hAnn
  have hRight : (gs.map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha hEq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have hact := beq_iff_eq.mp hEq
    have hp := plainU g hg
    rw [hact] at hp
    cases hp
  omega

/-- Universal `ann`-schedule invariance for `churchId n` (`n ≥ 1`):
    EVERY maximal `RefFire FrozenBetaSimulation.ann` trace from `refInit allLAPP (churchId n)`
    terminates in exact step count `4 * n + 2`, with the exact same `n - 1` `LAM×DUP−` steps,
    `n - 1` `ANN` steps, `0` `COMM` steps, identical terminal `graphOf`, and `ReadsRoot u.net idTerm`. -/
theorem churchId_ann_all_maximal (n : Nat) (hn : 1 ≤ n)
    {gs : List Frame} {u : RefState}
    (trU : Trace (RefFire FrozenBetaSimulation.ann) gs (refInit allLAPP (churchId n)) u)
    (stopU : NoActivePair nativeSignature u.net) :
    gs.length = 4 * n + 2 ∧
    gs.countP (fun f => f.action == actionOf .lam .dupNeg false) = n - 1 ∧
    gs.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 ∧
    (∀ f ∈ gs, f.action.pairing ≠ some false) ∧
    ReadsRoot u.net idTerm := by
  obtain ⟨fsMid, fsTail, _, z, trMid, trTail, _, _, _, _, hLen, hLam, hAnn, hNoComm, stopZ, hReadsZ⟩ :=
    churchId_ann_halt_exact n hn
  have wf0 : FixedReference.WF (refInit allLAPP (churchId n)) :=
    compileRoot_wellFormed allLAPP (churchId n) (churchId_closed n)
  have ⟨hGraph, hPerm⟩ := FixedReference.same_terminal wf0 (trMid.append trTail) trU
    ((ref_terminal_iff _ z).mpr stopZ) ((ref_terminal_iff _ u).mpr stopU)
  have hLenEq : gs.length = 4 * n + 2 := by
    have := hPerm.length_eq
    simp only [List.length_map] at this
    omega
  have hLamEq : gs.countP (fun f => f.action == actionOf .lam .dupNeg false) = n - 1 := by
    have := hPerm.countP_eq (fun a => a == actionOf .lam .dupNeg false)
    rw [List.countP_map, List.countP_map] at this
    exact this.symm.trans hLam
  have hAnnEq : gs.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 := by
    have := hPerm.countP_eq (fun a => a == actionOf .dupPos .dupNeg true)
    rw [List.countP_map, List.countP_map] at this
    exact this.symm.trans hAnn
  have hNoCommU : ∀ f ∈ gs, f.action.pairing ≠ some false := by
    intro f hf
    have hmem : f.action ∈ (fsMid ++ fsTail).map Frame.action :=
      hPerm.mem_iff.mpr (List.mem_map_of_mem hf)
    obtain ⟨e, he, hact⟩ := List.mem_map.mp hmem
    rw [← hact]
    exact hNoComm e he
  have hReadsU : ReadsRoot u.net idTerm := by
    have hspecZ : Readback.graphRoot? (graphOf z.net) = some idTerm :=
      (Readback.graphRoot_spec (graphOf z.net) idTerm).mp hReadsZ
    rw [hGraph] at hspecZ
    exact (Readback.graphRoot_spec (graphOf u.net) idTerm).mpr hspecZ
  exact ⟨hLenEq, hLamEq, hAnnEq, hNoCommU, hReadsU⟩

/-- **Main Parametric `O4` Theorem for `churchId n` (`∀ n ≥ 2`)**:
    For every `n ≥ 2`, `churchId n`:
    1. Is closed and β-normalizes to `idTerm` (matching `NeededResultSpec`),
    2. Separates strictly from all 5 upstream/Sprint-28J `O4` classes
       (`Affine`, ALL of `FrozenBetaSimulation.Typed`, `LampingCommCriterion.Covered`,
       `ConservativeHeadAcceptance.Covered`, and `UnpairedFrontier`),
    3. Reaches `FanFree` at step `2 * n` (zero unpaired-fan leakage) and halts at exact
       step `4 * n + 2` with `n - 1` `LAM×DUP−`, `n - 1` `ANN`, `0` `COMM`, `ReadsRoot z.net idTerm`,
       and upstream `LampingNeededCertificate.CoversNeeded`,
    4. For EVERY reader `R : Reader` justifying the `n - 1` `ANN` contacts in the `2 * n`-step
       prefix `fsMid`, yields `FrozenHalt R (churchId n)` and `frontier R (churchId n)`. -/
theorem churchId_parametric_o4 (n : Nat) (hn : 2 ≤ n) :
    (churchId n).Closed ∧
    (churchId n).NormalFormOf idTerm ∧
    ¬ (churchId n).Affine ∧
    (¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx (churchId n) τ) ∧
    ¬ LampingCommCriterion.Covered (churchId n) ∧
    ¬ ConservativeHeadAcceptance.Covered (churchId n) ∧
    ¬ UnpairedFrontier (churchId n) ∧
    ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (churchId n)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = 2 * n ∧
      (fsMid ++ fsTail).length = 4 * n + 2 ∧
      FanFree rMid.net ∧
      FanFree z.net ∧
      (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = n - 1 ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = n - 1 ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm ∧
      LampingNeededCertificate.CoversNeeded (churchId_closed n) z.net
        (LampingTerminalPaths.referenceKeys z) ∧
      (∀ R : Reader, SourceTableSemantics.Explained R (churchId n) (refInit allLAPP (churchId n)) fsMid →
        FrozenHalt R (churchId n) ∧ frontier R (churchId n)) := by
  obtain ⟨fsMid, fsTail, rMid, z, trMid, trTail, hlenMid, _, hFFMid, hPlainTail, hlenAll,
    hLam, hAnn, hNoComm, stopZ, hReadsZ⟩ := churchId_ann_halt_exact n (by omega)
  have hFFZ : FanFree z.net := fanFree_of_trace hFFMid trTail
  have hCovZ : LampingNeededCertificate.CoversNeeded (churchId_closed n) z.net
      (LampingTerminalPaths.referenceKeys z) :=
    coversNeeded_of_fanFree_readsRoot (churchId_closed n) (churchId_normalizes n)
      (trMid.append trTail) stopZ hFFZ hReadsZ
  refine ⟨churchId_closed n, churchId_normalizes n,
    churchId_not_affine n hn, churchId_not_frozenTyped n hn,
    churchId_not_lampingCovered n hn, churchId_not_headCovered n hn,
    churchId_not_unpairedFrontier n hn,
    fsMid, fsTail, rMid, z, trMid, trTail, hlenMid, hlenAll, hFFMid, hFFZ, hPlainTail,
    hLam, hAnn, hNoComm, stopZ, hReadsZ, hCovZ, ?_⟩
  intro R hExpMid
  have htrMidR : Trace (Fires R (churchId n)) fsMid (refInit allLAPP (churchId n)) rMid :=
    SourceTableSemantics.realize trMid hExpMid
  have htrTailR : Trace (Fires R (churchId n)) fsTail rMid z :=
    FrozenExpansionTransfer.report_trace trTail hPlainTail
  have hHalt : FrozenHalt R (churchId n) :=
    ⟨fsMid ++ fsTail, z, htrMidR.append htrTailR,
      (ReferenceCertificate.stopped_iff FrozenBetaSimulation.ann z).mpr
        ((ref_terminal_iff FrozenBetaSimulation.ann z).mpr stopZ)⟩
  exact ⟨hHalt, (NativeFanFreeCleanup.frozen_halt_iff R (churchId_closed n)).mp hHalt⟩

/-! ### Section 2F: Duplicating-Redex Schema `(λx. C[x, x]) v` (`selfSpine k`, `selfApp`, & Identity-Spine Lifting) -/

/-- Exact compiler output of `compileRoot allLAPP (selfSpine k)` for `k ≥ 1`. -/
private theorem selfSpine_compile_g0 (k : Nat) (hk : 1 ≤ k) :
    let usesX := (List.range' 3 k).map (fun j => Endpoint.port j 2) ++ [Endpoint.port (2 + k) 1]
    let tX := Compiler.BinderUsePartition.layout (3 + k) usesX
    let idNode := 3 + 2 * k
    let g0 := (refInit allLAPP (selfSpine k)).net
    noErase tX ∧
    tX.uses = usesX ∧
    (tX.nodes.map Prod.fst).reverse = List.range' (3 + k) tX.nodes.length ∧
    tX.nodes.length = k ∧
    (∀ id ∈ tX.nodes.map Prod.fst, 3 + k ≤ id ∧ id < 3 + 2 * k) ∧
    (∀ p, p ∈ g0.nodes ↔
      p = (idNode, .lam) ∨ p ∈ tX.nodes ∨
      (∃ j, j ∈ List.range' 3 k ∧ p = (j, .lapp)) ∨
      p = (2, .lam) ∨ p = (1, .lapp) ∨ p = (0, .nfrcNeg)) ∧
    (∀ w, w ∈ g0.wires ↔
      w = (.port idNode 1, .port idNode 2) ∨ w = (.port 1 1, .port idNode 0) ∨
      w ∈ tX.wires id (.port 2 1) ∨
      w ∈ iterChainWires 3 k (.port 2 2) ∨
      w = (.port 1 2, .port 2 0) ∨ w = (.port 0 0, .port 1 0) ∨ w = (.pin 0, .port 0 1)) := by
  intro usesX tX idNode g0
  let body := iter k (.var 0) (.var 0)
  let s2 : Compiler.Builder :=
    { next := 3
      nodes := [(2, .lam), (1, .lapp), (0, .nfrcNeg)]
      wires := [(.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)] }
  have hEmitIter := emit_iter_allLAPP k 0 0 [.fn, .body] (.port 2 2) s2
  dsimp only [s2] at hEmitIter
  obtain ⟨hIterNext, hIterNodes, hIterWires, hIterUses⟩ := hEmitIter
  let outIter := Compiler.emit allLAPP [.fn, .body] (.port 2 2) s2 body
  have hOutNext : outIter.1.next = 3 + k := hIterNext
  have hSinksX : Compiler.binderSinks outIter.2 = usesX := by
    rw [show outIter.2 = _ from hIterUses]
    have hk0 : k ≠ 0 := by omega
    have hidx : 3 + k - 1 = 2 + k := by omega
    simp only [hk0, ↓reduceIte, hidx, usesX]
    have hmap : ∀ (l : List Nat), Compiler.binderSinks (l.map (fun j => (0, Endpoint.port j 2))) =
        l.map (fun j => Endpoint.port j 2) := by
      intro l; induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
    rw [Compiler.binderSinks, List.filterMap_append]
    change Compiler.binderSinks ((List.range' 3 k).map (fun j => (0, Endpoint.port j 2))) ++ [.port (2 + k) 1] = _
    rw [hmap]
  have hLayoutX := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) outIter.1 (.port 2 1) usesX
  simp only [List.map_id, hOutNext] at hLayoutX
  have hSpecX := Compiler.BinderUsePartition.layout_spec (3 + k) usesX
  have hNoEraseX : noErase tX := balanced_nonempty_noErase hSpecX.2.1 (by rw [hSpecX.1]; simp [usesX])
  have hLenTX : tX.nodes.length = k := by
    have h1 := tree_nodes_length_add_one hNoEraseX
    rw [hSpecX.1] at h1; simp [usesX] at h1; omega
  let sAfterX := Compiler.bindTree outIter.1 (.port 2 1) usesX
  have hNextAfterX : sAfterX.next = 3 + 2 * k := by
    have h1 := hLayoutX.1
    change sAfterX.next = 3 + k + tX.nodes.length at h1
    omega
  have hForkIdRange : ∀ id ∈ tX.nodes.map Prod.fst, 3 + k ≤ id ∧ id < 3 + 2 * k := by
    intro id hid
    have hmem : id ∈ (tX.nodes.map Prod.fst).reverse := List.mem_reverse.mpr hid
    rw [hSpecX.2.2, mem_range'_iff] at hmem
    change 3 + k ≤ id ∧ id < 3 + k + tX.nodes.length at hmem
    omega
  have hBuilderEq : (rootFragment allLAPP (selfSpine k)).1 =
      ⟨idNode + 1,
       (idNode, Tag.lam) :: sAfterX.nodes,
       (.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: sAfterX.wires⟩ := by
    have hStep : (rootFragment allLAPP (selfSpine k)).1 =
        Compiler.bindTree
          (((Compiler.bindTree outIter.1 (.port 2 1) (Compiler.binderSinks outIter.2)).cell .lam).link
            (.port 1 1) (.port (Compiler.bindTree outIter.1 (.port 2 1) (Compiler.binderSinks outIter.2)).next 0))
          (.port (Compiler.bindTree outIter.1 (.port 2 1) (Compiler.binderSinks outIter.2)).next 1)
          [.port (Compiler.bindTree outIter.1 (.port 2 1) (Compiler.binderSinks outIter.2)).next 2] := rfl
    rw [hStep, hSinksX]
    change Compiler.bindTree ((sAfterX.cell .lam).link (.port 1 1) (.port sAfterX.next 0))
      (.port sAfterX.next 1) [.port sAfterX.next 2] = _
    simp only [Compiler.bindTree, Compiler.bindTreeAux, Compiler.Builder.cell, Compiler.Builder.link, hNextAfterX]
    rfl
  have hCompileEq : compileRoot allLAPP (selfSpine k) =
      ⟨((idNode, Tag.lam) :: sAfterX.nodes).reverse,
       ((.port idNode 1, .port idNode 2) :: (.port 1 1, .port idNode 0) :: sAfterX.wires).reverse⟩ := by
    unfold compileRoot
    rw [hBuilderEq]
  have hNodesG0 : ∀ p, p ∈ g0.nodes ↔
      p = (idNode, .lam) ∨ p ∈ tX.nodes ∨
      (∃ j, j ∈ List.range' 3 k ∧ p = (j, .lapp)) ∨
      p = (2, .lam) ∨ p = (1, .lapp) ∨ p = (0, .nfrcNeg) := by
    intro p
    have hbn : sAfterX.nodes = tX.nodes ++ outIter.1.nodes := hLayoutX.2.1
    change p ∈ (compileRoot allLAPP (selfSpine k)).nodes ↔ _
    rw [hCompileEq]
    simp only [List.mem_reverse, List.mem_cons, hbn, List.mem_append]
    rw [show outIter.1.nodes = _ from hIterNodes]
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | ht | (⟨j, hj, rfl⟩ | rfl | rfl | rfl))
      · exact .inl rfl
      · exact .inr (.inl ht)
      · exact .inr (.inr (.inl ⟨j, hj, rfl⟩))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
    · rintro (rfl | ht | ⟨j, hj, rfl⟩ | rfl | rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inl ht)
      · exact .inr (.inr (.inl ⟨j, hj, rfl⟩))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
  have hWiresG0 : ∀ w, w ∈ g0.wires ↔
      w = (.port idNode 1, .port idNode 2) ∨ w = (.port 1 1, .port idNode 0) ∨
      w ∈ tX.wires id (.port 2 1) ∨
      w ∈ iterChainWires 3 k (.port 2 2) ∨
      w = (.port 1 2, .port 2 0) ∨ w = (.port 0 0, .port 1 0) ∨ w = (.pin 0, .port 0 1) := by
    intro w
    have hbw : sAfterX.wires = tX.wires id (.port 2 1) ++ outIter.1.wires := hLayoutX.2.2
    change w ∈ (compileRoot allLAPP (selfSpine k)).wires ↔ _
    rw [hCompileEq]
    simp only [List.mem_reverse, List.mem_cons, hbw, List.mem_append]
    rw [show outIter.1.wires = _ from hIterWires]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨hNoEraseX, hSpecX.1, hSpecX.2.2, hLenTX, hForkIdRange, hNodesG0, hWiresG0⟩

/-- Stages 1–2 of `selfSpine k` (`k ≥ 1`): head beta + `DupTree` elimination in `2 * k + 2` steps,
    reaching a `FanFree` intermediate state `rMid` with an explicit `k`-link `LappIdChain`
    leading from `d0` to the final identity node `lastId`. -/
private theorem selfSpine_head_and_dup (k : Nat) (hk : 1 ≤ k) :
    ∃ (fsMid : List Frame) (rMid : RefState) (d0 lastId : Nat) (ids : List Nat),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (selfSpine k)) rMid ∧
      fsMid.length = 2 * k + 2 ∧
      FanFree rMid.net ∧
      fsMid.countP (fun f => f.action == actionOf .lam .dupNeg false) = k ∧
      fsMid.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k ∧
      (∀ f ∈ fsMid, f.action.pairing ≠ some false) ∧
      (∀ id t, (id, t) ∈ rMid.net.nodes ↔
        (id = d0 ∧ t = .nfrcNeg) ∨
        (3 ≤ id ∧ id < 3 + k ∧ t = .lapp) ∨
        ((id ∈ ids ∨ id = lastId) ∧ t = .lam)) ∧
      d0 ∉ List.range' 3 k ∧ d0 ∉ ids ∧ lastId ≠ d0 ∧ lastId ∉ ids ∧
      (∀ i, i < k → lastId ≠ 3 + i) ∧
      rMid.net.HasWire (.pin 0) (.port d0 1) ∧
      rMid.net.HasWire (.port lastId 1) (.port lastId 2) ∧
      LappIdChain rMid.net (.port d0 0) (List.range' 3 k) ids (.port lastId 0) := by
  let body := iter k (.var 0) (.var 0)
  have hClosed : (selfSpine k).Closed := selfSpine_closed k
  have hWf0 : (refInit allLAPP (selfSpine k)).net.WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed allLAPP (selfSpine k) hClosed
  let usesX := (List.range' 3 k).map (fun j => Endpoint.port j 2) ++ [Endpoint.port (2 + k) 1]
  have hLenUsesX : usesX.length = k + 1 := by simp [usesX]
  let tX := Compiler.BinderUsePartition.layout (3 + k) usesX
  let idNode : Nat := 3 + 2 * k
  let g0 := (refInit allLAPP (selfSpine k)).net
  obtain ⟨hNoEraseX0, hSpecX10, hSpecX220, hLenTX0, hForkIdRange0, hNodesG0, hWiresG0⟩ :=
    selfSpine_compile_g0 k hk
  have hNoEraseX : noErase tX := hNoEraseX0
  have hSpecX1 : tX.uses = usesX := hSpecX10
  have hSpecX22 : (tX.nodes.map Prod.fst).reverse = List.range' (3 + k) tX.nodes.length := hSpecX220
  have hLenTX : tX.nodes.length = k := hLenTX0
  have hForkIdRange : ∀ id ∈ tX.nodes.map Prod.fst, 3 + k ≤ id ∧ id < 3 + 2 * k := hForkIdRange0
  -- 2. Stage 1 (2 head-beta steps via `FrozenHeadBeta.two_firings`)
  have hTwo := FrozenHeadBeta.two_firings FrozenBetaSimulation.ann (b := body) (x := idTerm) hClosed
  let r1 := FrozenHeadBeta.afterBeta body idTerm
  let trHead : Trace (RefFire FrozenBetaSimulation.ann)
      [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm]
      (refInit allLAPP (selfSpine k)) r1 :=
    .cons hTwo.1 (.cons hTwo.2 .nil)
  have wf1 : r1.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace hWf0 trHead
  let base := FrozenHeadBeta.base body idTerm
  let d0 : Nat := base + 1
  have hIdMem0 : (idNode, .lam) ∈ g0.nodes := (hNodesG0 _).mpr (.inl rfl)
  have hBaseGt : idNode < base := g0.lt_nextId_of_mem hIdMem0
  have hNodes1 : ∀ id t, (id, t) ∈ r1.net.nodes ↔
      (id = d0 ∧ t = .nfrcNeg) ∨ (id ≠ 0 ∧ id ≠ 1 ∧ id ≠ 2 ∧ (id, t) ∈ g0.nodes) := by
    intro id t
    have hRotMem : (id, t) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ↔
        ((id, t) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨ (id = base ∧ t = .app) ∨ (id = d0 ∧ t = .nfrcNeg) := by
      change (id, t) ∈ (contract nativeSignature g0 1 0 .lapp .nfrcNeg LazyIdentitySpine.patch).nodes ↔ _
      rw [FanExchangeGraph.contract_member]
      change (((id, t) ∈ g0.nodes ∧ id ≠ 1 ∧ id ≠ 0) ∨
        ∃ j, (j, t) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ id = base + j) ↔ _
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
    change (id, t) ∈ (contract nativeSignature (FrozenHeadBeta.rotated body idTerm).net 2 base .lam .app
      IdentityBetaContext.patch).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((id, t) ∈ (FrozenHeadBeta.rotated body idTerm).net.nodes ∧ id ≠ 2 ∧ id ≠ base) ∨
      ∃ j, (j, t) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hRotMem]
    constructor
    · rintro ⟨(⟨hm, hne1, hne0⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩), hne2, hneBase⟩
      · exact .inr ⟨hne0, hne1, hne2, hm⟩
      · exact (hneBase rfl).elim
      · exact .inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne0, hne1, hne2, hm⟩)
      · exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
      · have hlt : id < base := g0.lt_nextId_of_mem hm
        exact ⟨.inl ⟨hm, hne1, hne0⟩, hne2, by omega⟩
  have hWirePull : ∀ {u v : Endpoint}, u ≠ v →
      (∀ c arg, ContractColorExtension.Mono (FrozenHeadWires.pull d0 arg c) g0.wires → c u = c v) →
      r1.net.HasWire u v :=
    fun {u v} hne h => (FrozenHeadWires.wire_iff (b := body) (x := idTerm) hClosed u v).mpr ⟨hne, h⟩
  have hRetain1 : ∀ {x y : Endpoint},
      (∀ s, x ≠ .port 0 s ∧ x ≠ .port 1 s ∧ x ≠ .port 2 s) →
      (∀ s, y ≠ .port 0 s ∧ y ≠ .port 1 s ∧ y ≠ .port 2 s) →
      g0.HasWire x y → r1.net.HasWire x y := by
    intro x y hx hy hxy
    have hxAway10 : x.away 1 0 := by cases x with | pin _ => trivial | port m s => exact ⟨fun h => (hx s).2.1 (by simp [h]), fun h => (hx s).1 (by simp [h])⟩
    have hyAway10 : y.away 1 0 := by cases y with | pin _ => trivial | port m s => exact ⟨fun h => (hy s).2.1 (by simp [h]), fun h => (hy s).1 (by simp [h])⟩
    have hRot : (FrozenHeadBeta.rotated body idTerm).net.HasWire x y :=
      retain_wire hxy hxAway10 hyAway10
    have hAwayBase : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g0.wires →
        (∀ s, e ≠ .port 2 s) → e.away 2 base := by
      intro e he h2
      cases e with
      | pin _ => trivial
      | port m s =>
        have reg0 := FanNativeWires.Regular.of_wellFormed hWf0
        obtain ⟨t, hm, _⟩ := reg0.declared he
        have hlt : m < base := g0.lt_nextId_of_mem hm
        exact ⟨fun h => h2 s (by simp [h]), by omega⟩
    exact retain_wire hRot
      (hAwayBase (FanNativeWires.end_of_wire hxy) (fun s => (hx s).2.2))
      (hAwayBase (FanNativeWires.end_of_wire hxy.symm) (fun s => (hy s).2.2))
  have hPinD0 : r1.net.HasWire (.pin 0) (.port d0 1) :=
    hWirePull (by intro h; cases h) (fun c arg hm => by
      have w0 := WireObservation.Monochrome.across hm (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))
      simpa [FrozenHeadWires.pull] using w0)
  have hD0Head : r1.net.HasWire (.port d0 0) (.port 3 0) :=
    hWirePull (by intro h; have := (Endpoint.port.inj h).1; omega) (fun c arg hm => by
      have w2 := WireObservation.Monochrome.across hm (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inl (mem_iterChainWires_head hk)))))))
      simpa [FrozenHeadWires.pull] using w2)
  have hIdSelf1 : r1.net.HasWire (.port idNode 1) (.port idNode 2) :=
    hRetain1 (fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega⟩)
             (fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega,
                        by intro h; have := (Endpoint.port.inj h).1; omega⟩)
             (Or.inl ((hWiresG0 _).mpr (.inl rfl)))
  have hDupRoot1 : ∀ w, w ∈ tX.wires id (.port 2 1) →
      r1.net.HasWire (if w.1 = .port 2 1 then .port idNode 0 else w.1) w.2 := by
    intro w hw
    have hw0 : g0.HasWire w.1 w.2 := Or.inl ((hWiresG0 w).mpr (.inr (.inr (.inl hw))))
    have hLowTree : ∀ {t : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
        noErase t →
        (∀ x ∈ t.nodes, 3 ≤ x.1) →
        (∀ u ∈ t.uses, ∀ s, u ≠ .port 0 s ∧ u ≠ .port 1 s ∧ u ≠ .port 2 s) →
        (∀ s, src ≠ .port 0 s ∧ src ≠ .port 1 s) →
        ∀ a b, (a, b) ∈ t.wires id src →
          (∀ s, b ≠ .port 0 s ∧ b ≠ .port 1 s ∧ b ≠ .port 2 s) ∧
          (a = src ∨ ∀ s, a ≠ .port 0 s ∧ a ≠ .port 1 s ∧ a ≠ .port 2 s) := by
      intro t
      induction t with
      | erase _ => intro _ hne; exact hne.elim
      | leaf u =>
        intro src _ _ huses _ a b hab
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab)
        exact ⟨huses _ List.mem_cons_self, .inl rfl⟩
      | fork d l r ihL ihR =>
        intro src hne hnodes huses hsrc a b hab
        have hd3 : 3 ≤ d := hnodes (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
        simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with (hr | hl) | ⟨rfl, rfl⟩
        · obtain ⟨hb, ha⟩ := ihR (src := .port d 2) hne.2
            (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_right _ hu))
            (fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                       by intro h; have := (Endpoint.port.inj h).1; omega⟩) a b hr
          refine ⟨hb, .inr ?_⟩
          rcases ha with rfl | ha'
          · intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega⟩
          · exact ha'
        · obtain ⟨hb, ha⟩ := ihL (src := .port d 1) hne.1
            (fun x hx => hnodes x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
            (fun u hu => huses u (List.mem_append_left _ hu))
            (fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                       by intro h; have := (Endpoint.port.inj h).1; omega⟩) a b hl
          refine ⟨hb, .inr ?_⟩
          rcases ha with rfl | ha'
          · intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega,
                            by intro h; have := (Endpoint.port.inj h).1; omega⟩
          · exact ha'
        · exact ⟨fun s => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                           by intro h; have := (Endpoint.port.inj h).1; omega,
                           by intro h; have := (Endpoint.port.inj h).1; omega⟩, .inl rfl⟩
    obtain ⟨hbAway, haCase⟩ := hLowTree hNoEraseX
      (fun x hx => by have h := hForkIdRange x.1 (List.mem_map_of_mem hx); omega)
      (fun u hu => by
        rw [hSpecX1] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
          rw [mem_range'_iff] at hj
          intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                          by intro h; have := (Endpoint.port.inj h).1; omega,
                          by intro h; have := (Endpoint.port.inj h).1; omega⟩
        · obtain rfl := List.mem_singleton.mp h2
          intro s; exact ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                          by intro h; have := (Endpoint.port.inj h).1; omega,
                          by intro h; have := (Endpoint.port.inj h).1; omega⟩)
      (fun s => ⟨(fun h => by cases h), (fun h => by cases h)⟩) w.1 w.2 hw
    split
    · rename_i heq
      rw [heq] at hw0
      have hne : Endpoint.port idNode 0 ≠ w.2 := by
        have hlt2 : ∀ {t : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
            noErase t → (∀ x ∈ t.nodes, x.1 < idNode) →
            (∀ u ∈ t.uses, u ≠ .port idNode 0) →
            ∀ a b, (a, b) ∈ t.wires id src → b ≠ .port idNode 0 := by
          intro t
          induction t with
          | erase _ => intro _ hne; exact hne.elim
          | leaf u =>
            intro _ _ _ hu a b hab
            obtain ⟨_, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hab)
            exact hu _ List.mem_cons_self
          | fork d l r ihL ihR =>
            intro _ hne hnd hu a b hab
            simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
            rcases hab with (hr | hl) | ⟨_, rfl⟩
            · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
                (fun u hm => hu u (List.mem_append_right _ hm)) a b hr
            · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
                (fun u hm => hu u (List.mem_append_left _ hm)) a b hl
            · have hdLt := hnd (d, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
              intro h; have := (Endpoint.port.inj h).1; omega
        exact (hlt2 hNoEraseX
          (fun x hx => (hForkIdRange x.1 (List.mem_map_of_mem hx)).2)
          (fun u hu => by
            rw [hSpecX1] at hu
            rcases List.mem_append.mp hu with h1 | h2
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
              rw [mem_range'_iff] at hj
              intro h; have := (Endpoint.port.inj h).1; omega
            · obtain rfl := List.mem_singleton.mp h2
              intro h; have := (Endpoint.port.inj h).1; omega)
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
    · rename_i hne21
      rcases haCase with haEq | haAway
      · exact (hne21 haEq).elim
      · exact hRetain1 haAway hbAway hw0
  have hTreeWires1 : ∀ w ∈ tX.wires id (.port idNode 0), r1.net.HasWire w.1 w.2 := by
    intro w hw
    cases htx : tX with
    | erase _ => rw [htx] at hNoEraseX; exact hNoEraseX.elim
    | leaf u =>
      rw [htx] at hw
      obtain rfl := List.mem_singleton.mp hw
      have h := hDupRoot1 (.port 2 1, u) (by rw [htx]; exact List.mem_singleton_self _)
      simpa using h
    | fork d l r =>
      rw [htx] at hw
      simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton] at hw
      have hSub : ∀ {t : Compiler.BinderUsePartition.Tree Endpoint} {src : Endpoint},
          noErase t → (∀ x ∈ t.nodes, 3 ≤ x.1) → src ≠ .port 2 1 →
          ∀ a b, (a, b) ∈ t.wires id src → a ≠ .port 2 1 := by
        intro t; induction t with
        | erase _ => intro _ hne; exact hne.elim
        | leaf _ => intro _ _ _ hne _ _ hab; obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp hab); exact hne
        | fork fd fl fr ihL ihR =>
          intro _ hne hnd hsrc _ _ hab
          have hfd3 := hnd (fd, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
          simp only [Compiler.BinderUsePartition.Tree.wires, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hab
          rcases hab with (hrr | hll) | ⟨rfl, _⟩
          · exact ihR hne.2 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
              (fun e => by have := (Endpoint.port.inj e).1; omega) _ _ hrr
          · exact ihL hne.1 (fun x hx => hnd x (by simp [Compiler.BinderUsePartition.Tree.nodes, hx]))
              (fun e => by have := (Endpoint.port.inj e).1; omega) _ _ hll
          · exact hsrc
      have hfd : 3 + k ≤ d := (hForkIdRange d (by rw [htx]; simp [Compiler.BinderUsePartition.Tree.nodes])).1
      rcases hw with (hr | hl) | rfl
      · have h := hDupRoot1 w (by rw [htx]; simp [Compiler.BinderUsePartition.Tree.wires, hr])
        have hne : w.1 ≠ .port 2 1 :=
          hSub (by rw [htx] at hNoEraseX; exact hNoEraseX.2)
            (fun x hx => by have := hForkIdRange x.1 (by rw [htx]; simp [Compiler.BinderUsePartition.Tree.nodes, List.mem_map_of_mem hx]); omega)
            (fun e => by have := (Endpoint.port.inj e).1; omega) w.1 w.2 hr
        simpa [hne] using h
      · have h := hDupRoot1 w (by rw [htx]; simp [Compiler.BinderUsePartition.Tree.wires, hl])
        have hne : w.1 ≠ .port 2 1 :=
          hSub (by rw [htx] at hNoEraseX; exact hNoEraseX.1)
            (fun x hx => by have := hForkIdRange x.1 (by rw [htx]; simp [Compiler.BinderUsePartition.Tree.nodes, List.mem_map_of_mem hx]); omega)
            (fun e => by have := (Endpoint.port.inj e).1; omega) w.1 w.2 hl
        simpa [hne] using h
      · have h := hDupRoot1 (.port 2 1, .port d 0) (by rw [htx]; simp [Compiler.BinderUsePartition.Tree.wires])
        simpa using h
  have hDupTree1 : DupTree r1.net (.port idNode 0) (tX.nodes.map Prod.fst).reverse usesX := by
    rw [← hSpecX1]
    exact tree_to_dupTree hNoEraseX hSpecX22
      (fun x hx => (hNodes1 x.1 x.2).mpr (.inr
        ⟨by have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega,
         by have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega,
         by have := hForkIdRange x.1 (List.mem_map_of_mem hx); omega,
         (hNodesG0 x).mpr (.inr (.inl hx))⟩))
      hTreeWires1
      (fun e he id hlo hhi => by
        rw [hSpecX1] at he
        rcases List.mem_append.mp he with h1 | h2'
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
          rw [mem_range'_iff] at hj
          exact ⟨by omega, by omega⟩
        · obtain rfl := List.mem_singleton.mp h2'
          exact ⟨by omega, by omega⟩)
  -- 3. Stage 2 (`2 * k` steps via `DupTree.elim_identity`)
  have hIdNode1 : (idNode, .lam) ∈ r1.net.nodes :=
    (hNodes1 idNode .lam).mpr (.inr ⟨by omega, by omega, by omega, (hNodesG0 _).mpr (.inl rfl)⟩)
  have hIdNotForks : idNode ∉ (tX.nodes.map Prod.fst).reverse := by
    intro hm; rw [List.mem_reverse] at hm; have := hForkIdRange idNode hm; omega
  have hLeavesAwayId : ∀ u ∈ usesX, u.away idNode idNode := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩
    · obtain rfl := List.mem_singleton.mp h2; exact ⟨by omega, by omega⟩
  have hLeavesAwayForks : ∀ f ∈ (tX.nodes.map Prod.fst).reverse, ∀ u ∈ usesX, u.away f f := by
    intro f hf u hu
    rw [List.mem_reverse] at hf; have hfr := hForkIdRange f hf
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩
    · obtain rfl := List.mem_singleton.mp h2; exact ⟨by omega, by omega⟩
  obtain ⟨trDup, rMid, idsAll, htrDup, hlenDup, hlamDup, hannDup, hnoCommDup, hidsLen, hidsProp,
    hidsWire, hMidNodes, hMidWires⟩ :=
    hDupTree1.elim_identity wf1 hIdNode1 hIdSelf1 hIdNotForks hLeavesAwayId hLeavesAwayForks
  have wfMid : rMid.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf1 htrDup
  have hidsLenK : idsAll.length = k + 1 := hidsLen.trans hLenUsesX
  let ids := idsAll.take k
  have hidsLenExact : ids.length = k := by simp [ids, hidsLenK]
  let lastId : Nat := idsAll[k]'(by omega)
  have hLastMem : lastId ∈ idsAll := List.getElem_mem (by omega)
  have hLastProp := hidsProp lastId hLastMem
  have hIdsSub : ∀ id ∈ ids, id ∈ idsAll := fun id hid => List.mem_of_mem_take hid
  have hMidNodesExact : ∀ id t, (id, t) ∈ rMid.net.nodes ↔
      (id = d0 ∧ t = .nfrcNeg) ∨
      (3 ≤ id ∧ id < 3 + k ∧ t = .lapp) ∨
      (id ∈ idsAll ∧ t = .lam) := by
    intro id t
    rw [hMidNodes]
    constructor
    · rintro (⟨h1, hneId, hnotF⟩ | ⟨hid, rfl⟩)
      · rw [hNodes1] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨hne0, hne1, hne2, h0⟩
        · exact .inl ⟨rfl, rfl⟩
        · rw [hNodesG0] at h0
          rcases h0 with heq | ht | ⟨j, hj, heq⟩ | heq | heq | heq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact False.elim (hneId rfl)
          · exact False.elim (hnotF (List.mem_reverse.mpr (List.mem_map.mpr ⟨(id, t), ht, rfl⟩)))
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rw [mem_range'_iff] at hj; exact .inr (.inl ⟨hj.1, hj.2, rfl⟩)
          · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact False.elim (hne2 rfl)
          · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact False.elim (hne1 rfl)
          · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact False.elim (hne0 rfl)
      · exact .inr (.inr ⟨hid, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hid, rfl⟩)
      · refine .inl ⟨(hNodes1 d0 .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩), by omega, ?_⟩
        intro hm; rw [List.mem_reverse] at hm; have := hForkIdRange d0 hm; omega
      · refine .inl ⟨(hNodes1 id .lapp).mpr (.inr ⟨by omega, by omega, by omega,
          (hNodesG0 _).mpr (.inr (.inr (.inl ⟨id, mem_range'_iff.mpr ⟨hlo, hhi⟩, rfl⟩)))⟩),
          by omega, ?_⟩
        intro hm; rw [List.mem_reverse] at hm; have := hForkIdRange id hm; omega
      · exact .inr ⟨hid, rfl⟩
  have hFanFreeMid : FanFree rMid.net := by
    intro id t hm; rw [hMidNodesExact] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, by decide⟩
  have hRetainMid : ∀ {x y : Endpoint},
      (x = .pin 0 ∨ ∃ m s, x = .port m s ∧ (m = d0 ∨ (3 ≤ m ∧ m < 3 + k))) →
      (y = .pin 0 ∨ ∃ m s, y = .port m s ∧ (m = d0 ∨ (3 ≤ m ∧ m < 3 + k))) →
      r1.net.HasWire x y → rMid.net.HasWire x y := by
    intro x y hx hy hxy
    have hAw : ∀ (e : Endpoint), (e = .pin 0 ∨ ∃ m s, e = .port m s ∧ (m = d0 ∨ (3 ≤ m ∧ m < 3 + k))) →
        e.away idNode idNode ∧ ∀ d ∈ (tX.nodes.map Prod.fst).reverse, e.away d d := by
      intro e he
      rcases he with rfl | ⟨m, s, rfl, hm⟩
      · exact ⟨trivial, fun _ _ => trivial⟩
      · refine ⟨?_, fun d hd => ?_⟩
        · rcases hm with rfl | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩
        · rw [List.mem_reverse] at hd; have := hForkIdRange d hd
          rcases hm with rfl | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩
    have hxA := hAw x hx; have hyA := hAw y hy
    exact hMidWires x y hxA.1 hyA.1 (fun d hd => ⟨hxA.2 d hd, hyA.2 d hd⟩) hxy
  have hUsesXGet : ∀ i (hi : i < usesX.length),
      usesX[i]'hi = if h : i < k then Endpoint.port (3 + i) 2 else Endpoint.port (2 + k) 1 := by
    intro i hi; simp only [usesX]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp; exact hik)]; simp [hik]
    · have hiEq : i = k := by simp [usesX] at hi; omega
      subst hiEq; rw [List.getElem_append_right (by simp)]; simp [hik]
  have hIdsAllNodup : idsAll.Nodup :=
    nodup_of_wired_distinct wfMid hidsLen hidsWire (fun i j hi hj hEq => by
      rw [hUsesXGet i hi, hUsesXGet j hj] at hEq
      split at hEq <;> split at hEq
      · have := (Endpoint.port.inj hEq).1; omega
      · have := (Endpoint.port.inj hEq).2; omega
      · have := (Endpoint.port.inj hEq).2; omega
      · simp [usesX] at hi hj; omega)
  have hIdsNodup : ids.Nodup := hIdsAllNodup.sublist (List.take_sublist k idsAll)
  have hLastNotIds : lastId ∉ ids := by
    intro hmem
    obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hmem
    have hik : i < k := by rw [hidsLenExact] at hi; exact hi
    have h1 : idsAll[i]'(by omega) = idsAll[k]'(by omega) := by
      have htake : ids[i]'hi = idsAll[i]'(by omega) := List.getElem_take
      rw [← htake, hEq]
    have hiU : i < usesX.length := by rw [hLenUsesX]; omega
    have hkU : k < usesX.length := by rw [hLenUsesX]; omega
    have hw1 : rMid.net.HasWire (.port (idsAll[i]'(hidsLen ▸ hiU)) 0) (usesX[i]'hiU) := hidsWire i hiU
    have hw2 : rMid.net.HasWire (.port (idsAll[k]'(hidsLen ▸ hkU)) 0) (usesX[k]'hkU) := hidsWire k hkU
    have hw1' : rMid.net.HasWire (.port (idsAll[k]'(hidsLen ▸ hkU)) 0) (usesX[i]'hiU) := by
      simpa [h1] using hw1
    have hU := unique_mate (ends_unique wfMid) hw1' hw2
    rw [hUsesXGet i hiU, hUsesXGet k hkU] at hU
    simp only [hik, ↓reduceDIte, Nat.lt_irrefl] at hU
    have := (Endpoint.port.inj hU).2; omega
  have hIdsAllSplit : ∀ id, id ∈ idsAll ↔ id ∈ ids ∨ id = lastId := by
    intro id; constructor
    · intro hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      by_cases hik : i < k
      · left
        have htake : ids[i]'(by rw [hidsLenExact]; exact hik) = idsAll[i]'hi := List.getElem_take
        rw [← htake]; exact List.getElem_mem _
      · right
        have hiEq : i = k := by omega
        simp [lastId, hiEq]
    · rintro (hm | rfl)
      · exact hIdsSub id hm
      · exact hLastMem
  have hIdsAllDisj : ∀ id ∈ idsAll, id ≠ d0 ∧ ∀ i, i < k → id ≠ 3 + i := by
    intro id hid
    have hf := (hidsProp id hid).2.1
    refine ⟨hf d0 .nfrcNeg ((hNodes1 d0 .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩)) (by omega)
              (fun h => by have := hForkIdRange d0 (List.mem_reverse.mp h); omega),
            fun i hi => hf (3 + i) .lapp ((hNodes1 (3 + i) .lapp).mpr (.inr
              ⟨by omega, by omega, by omega,
               (hNodesG0 _).mpr (.inr (.inr (.inl ⟨3 + i, mem_range'_iff.mpr ⟨by omega, by omega⟩, rfl⟩)))⟩))
              (by omega)
              (fun h => by have := hForkIdRange (3 + i) (List.mem_reverse.mp h); omega)⟩
  have hPinD0Mid : rMid.net.HasWire (.pin 0) (.port d0 1) :=
    hRetainMid (.inl rfl) (.inr ⟨d0, 1, rfl, .inl rfl⟩) hPinD0
  have hD0HeadMid : rMid.net.HasWire (.port d0 0) (.port 3 0) :=
    hRetainMid (.inr ⟨d0, 0, rfl, .inl rfl⟩) (.inr ⟨3, 0, rfl, .inr ⟨by omega, by omega⟩⟩) hD0Head
  have hTailLastMid : rMid.net.HasWire (.port (2 + k) 1) (.port lastId 0) := by
    have hkU : k < usesX.length := by rw [hLenUsesX]; omega
    have hw := (hidsWire k hkU).symm
    rw [hUsesXGet k hkU] at hw; simp only [Nat.lt_irrefl, ↓reduceDIte] at hw; exact hw
  have hChainMid : LappIdChain rMid.net (.port d0 0) (List.range' 3 k) ids (.port lastId 0) :=
    lappIdChain_of_range' hidsLenExact
      (fun i hi => (hMidNodesExact (3 + i) .lapp).mpr (.inr (.inl ⟨by omega, by omega, rfl⟩)))
      (fun id hid => (hidsProp id (hIdsSub id hid)).1)
      (fun hk0 => by omega)
      (fun _ => hD0HeadMid)
      (fun i hi => hRetainMid
        (.inr ⟨3 + i, 1, rfl, .inr ⟨by omega, by omega⟩⟩)
        (.inr ⟨3 + i + 1, 0, rfl, .inr ⟨by omega, by omega⟩⟩)
        (hRetain1 (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                             by intro h; have := (Endpoint.port.inj h).1; omega,
                             by intro h; have := (Endpoint.port.inj h).1; omega⟩)
                  (fun _ => ⟨by intro h; have := (Endpoint.port.inj h).1; omega,
                             by intro h; have := (Endpoint.port.inj h).1; omega,
                             by intro h; have := (Endpoint.port.inj h).1; omega⟩)
                  (Or.inl ((hWiresG0 _).mpr (.inr (.inr (.inr (.inl (mem_iterChainWires_link hi)))))))))
      (fun _ => by rw [show 3 + k - 1 = 2 + k by omega]; exact hTailLastMid)
      (fun i hi => by
        have hiU : i < usesX.length := by rw [hLenUsesX]; omega
        have hw := (hidsWire i hiU).symm
        rw [hUsesXGet i hiU] at hw; simp only [hi, ↓reduceDIte] at hw
        have htake : ids[i]'(hidsLenExact ▸ hi) = idsAll[i]'(hidsLen ▸ hiU) := List.getElem_take
        rw [htake]; exact hw)
      (fun id hid => (hidsProp id (hIdsSub id hid)).2.2)
      (fun id hid i hi => (hIdsAllDisj id (hIdsSub id hid)).2 i hi)
      hIdsNodup
      (fun i hi => ⟨(hIdsAllDisj lastId hLastMem).2 i hi, (hIdsAllDisj lastId hLastMem).2 i hi⟩)
      (fun id hid => ⟨fun h => hLastNotIds (h ▸ hid), fun h => hLastNotIds (h ▸ hid)⟩)
  let fsMid := [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm] ++ trDup
  have hLenFsMid : fsMid.length = 2 * k + 2 := by simp [fsMid, hlenDup, hLenTX]
  have hLamFsMid : fsMid.countP (fun f => f.action == actionOf .lam .dupNeg false) = k := by
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hlamDup, List.length_reverse,
      List.length_map, hLenTX, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .lam .dupNeg false) = false := by decide
    simp [hne1, hne2]
  have hAnnFsMid : fsMid.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k := by
    simp only [fsMid, List.countP_append, List.countP_cons, List.countP_nil, hannDup, List.length_reverse,
      List.length_map, hLenTX, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .dupPos .dupNeg true) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .dupPos .dupNeg true) = false := by decide
    simp [hne1, hne2]
  have hNoCommFsMid : ∀ f ∈ fsMid, f.action.pairing ≠ some false := by
    intro f hf
    rcases List.mem_append.mp hf with hH | hD
    · rcases List.mem_cons.mp hH with rfl | hH2
      · simp only [FrozenHeadBeta.rotationEvent]; decide
      · obtain rfl := List.mem_singleton.mp hH2; simp only [FrozenHeadBeta.betaEvent]; decide
    · exact hnoCommDup f hD
  apply Exists.intro fsMid
  apply Exists.intro rMid
  apply Exists.intro d0
  apply Exists.intro lastId
  apply Exists.intro ids
  exact ⟨trHead.append htrDup, hLenFsMid, hFanFreeMid, hLamFsMid, hAnnFsMid,
    hNoCommFsMid, fun id t => by rw [hMidNodesExact, hIdsAllSplit],
    by rw [mem_range'_iff]; intro ⟨_, _⟩; omega,
    fun h => (hIdsAllDisj d0 (hIdsSub d0 h)).1 rfl,
    (hIdsAllDisj lastId hLastMem).1, hLastNotIds, (hIdsAllDisj lastId hLastMem).2,
    hPinD0Mid, hLastProp.2.2, hChainMid⟩

/-- Exact `compileRoot allLAPP (selfSpine k)` head-beta + `DupTree` + `LAPP`-chain + `NFRC`
    reduction for EVERY `k ≥ 1`: terminates in `4 * k + 4` steps (`k` `LAM × DUP−`,
    `k` `ANN`, `0` `COMM`), reaches `FanFree` at step `2 * k + 2` (zero unpaired-fan leakage),
    and halts at a 1-node net reading `idTerm`. At `k = 1`, `selfSpine 1 = selfApp idTerm`. -/
theorem selfSpine_ann_halt_exact (k : Nat) (hk : 1 ≤ k) :
    ∃ fsMid fsTail rMid z,
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (selfSpine k)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = 2 * k + 2 ∧
      fsTail.length = 2 * k + 2 ∧
      FanFree rMid.net ∧
      (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).length = 4 * k + 4 ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = k ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm := by
  obtain ⟨fsMid, rMid, d0, lastId, ids, htrMid, hlenMid, hFanFreeMid, hLamMid, hAnnMid, hNoCommMid,
    hMidNodesExact, hd0NotRange, hd0NotIds, hLastNeD0, hLastNotIds, hLastNotRange,
    hPinD0Mid, hLastSelfMid, hChainMid⟩ := selfSpine_head_and_dup k hk
  have wf0 : FixedReference.WF (refInit allLAPP (selfSpine k)) :=
    compileRoot_wellFormed allLAPP (selfSpine k) (selfSpine_closed k)
  have wfMid : rMid.net.WellFormed nativeSignature [.neg] :=
    FixedReference.wellFormed_trace wf0 htrMid
  -- Stage 3 (`2 * k` unpaired steps): Peel the `k`-link `LappIdChain` behind `d0`
  obtain ⟨trPeel, r3, dFin, htrPeel, hlenPeel, hplainPeel, hdFinMem, hPinDFin, hDFinLast, hr3Nodes, hr3Retain⟩ :=
    hChainMid.peel FrozenBetaSimulation.ann wfMid
      ((hMidNodesExact d0 .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩))
      hPinD0Mid hd0NotRange hd0NotIds trivial ⟨hLastNeD0, hLastNeD0⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
  have wf3 : r3.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wfMid htrPeel
  -- Stage 4 (2 unpaired steps): `self_lam_nfrc_two_steps` on `(lastId, dFin)`
  have hLastMem3 : (lastId, .lam) ∈ r3.net.nodes :=
    (hr3Nodes lastId .lam).mpr (.inl ⟨(hMidNodesExact lastId .lam).mpr (.inr (.inr ⟨.inr rfl, rfl⟩)),
      hLastNeD0,
      by rw [mem_range'_iff]; intro ⟨hlo, hhi⟩; exact hLastNotRange (lastId - 3) (by omega) (by omega),
      hLastNotIds⟩)
  have hLastSelf3 : r3.net.HasWire (.port lastId 1) (.port lastId 2) :=
    hr3Retain _ _ ⟨hLastNeD0, hLastNeD0⟩ ⟨hLastNeD0, hLastNeD0⟩
      (fun a ha => by
        rw [mem_range'_iff] at ha
        have hne : lastId ≠ a := fun e => hLastNotRange (a - 3) (by omega) (by omega)
        exact ⟨⟨hne, hne⟩, ⟨hne, hne⟩⟩)
      (fun id hid => ⟨⟨fun h => hLastNotIds (h ▸ hid), fun h => hLastNotIds (h ▸ hid)⟩,
                      ⟨fun h => hLastNotIds (h ▸ hid), fun h => hLastNotIds (h ▸ hid)⟩⟩)
      hLastSelfMid
  obtain ⟨fU, fF, z, trFin, hfU, hfF, hzNodes, hzPin, hzSelf⟩ :=
    self_lam_nfrc_two_steps FrozenBetaSimulation.ann wf3 hLastMem3 hdFinMem hPinDFin hDFinLast.symm hLastSelf3 trivial
  have wfZ : z.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf3 trFin
  have hzOnly : ∀ m tag, (m, tag) ∈ z.net.nodes ↔ m = r3.net.nextId ∧ tag = .lam := by
    intro m tag
    rw [hzNodes, hr3Nodes, hMidNodesExact]
    constructor
    · rintro (⟨h3, hneLast, hneDFin⟩ | ⟨rfl, rfl⟩)
      · rcases h3 with ⟨hM, hneD0, hnotA, hnotIds⟩ | ⟨rfl, rfl⟩
        · rcases hM with ⟨rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩ | ⟨hIn | rfl, rfl⟩
          · exact False.elim (hneD0 rfl)
          · exact False.elim (hnotA (mem_range'_iff.mpr ⟨hlo, hhi⟩))
          · exact False.elim (hnotIds hIn)
          · exact False.elim (hneLast rfl)
        · exact False.elim (hneDFin rfl)
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .inr ⟨rfl, rfl⟩
  obtain ⟨hNoAct, _, hReads⟩ := single_id_lam_terminal_and_reads wfZ hzOnly hzPin hzSelf
  let fsTail := trPeel ++ [fU, fF]
  have htrTail : Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z := htrPeel.append trFin
  have hTailPlain : ∀ f ∈ fsTail, f.action.pairing = none := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hplainPeel f h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rw [hfU]; rfl
      · obtain rfl := List.mem_singleton.mp h3; rw [hfF]; rfl
  have hTailCountLam : fsTail.countP (fun f => f.action == actionOf .lam .dupNeg false) = 0 := by
    rw [List.countP_eq_zero]
    intro f hf hEq
    have hact := beq_iff_eq.mp hEq
    have hnd := fanFree_trace_no_dupNeg hFanFreeMid htrTail f hf
    rw [hact] at hnd; exact hnd rfl
  have hTailCountAnn : fsTail.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]
    intro f hf hEq
    have hp := hTailPlain f hf
    have hact := beq_iff_eq.mp hEq
    rw [hact] at hp; cases hp
  have hLenTail : fsTail.length = 2 * k + 2 := by simp [fsTail, hlenPeel]
  have hLenAll : (fsMid ++ fsTail).length = 4 * k + 4 := by simp [fsTail, hlenMid, hlenPeel]; omega
  have hLamAll : (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = k := by
    simp [List.countP_append, hLamMid, hTailCountLam]
  have hAnnAll : (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k := by
    simp [List.countP_append, hAnnMid, hTailCountAnn]
  have hNoCommAll : ∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false := by
    intro f hf
    rcases List.mem_append.mp hf with hM | hT
    · exact hNoCommMid f hM
    · rw [hTailPlain f hT]; decide
  apply Exists.intro fsMid
  apply Exists.intro fsTail
  apply Exists.intro rMid
  apply Exists.intro z
  exact ⟨htrMid, htrTail, hlenMid, hLenTail, hFanFreeMid, hTailPlain,
    hLenAll, hLamAll, hAnnAll, hNoCommAll, hNoAct, hReads⟩

private theorem iter_zero_not_scoped_zero (k : Nat) : ¬ (iter k (.var 0) (.var 0)).Scoped 0 := by
  cases k with
  | zero => intro h; exact Nat.not_lt_zero 0 h
  | succ k => intro h; exact Nat.not_lt_zero 0 h.1

/-- Every `selfSpine k` (`k ≥ 1`) is non-affine. -/
theorem selfSpine_not_affine (k : Nat) (hk : 1 ≤ k) : ¬ (selfSpine k).Affine := by
  intro haff
  have h1 : (Compiler.lexicalSites 0 (iter k (.var 0) (.var 0))).length ≤ 1 := haff.1.2
  rw [lexicalSites_iter_zero] at h1
  omega

/-- Every `selfSpine k` (`k ≥ 1`) is untypable in `FrozenBetaSimulation.Typed` for EVERY
    interface system `S` (even without disjoint polarities). -/
theorem selfSpine_not_frozenTyped (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx (selfSpine k) τ := by
  rintro ⟨Q, S, ctx, τ, ty⟩
  refine frozenTyped_dup_applied_lam_false (S := S) (ctx := ctx) (τ := τ)
    (body := iter k (.var 0) (.var 0)) (argBody := .var 0) ?_ ?_ ty
  · rw [lexicalSites_iter_zero]; omega
  · intro ctx' q hiter
    have hAppVar0 : ∀ {t : Term} {c : Nat → Q} {p : Q},
        FrozenBetaSimulation.Typed S c (.app (.var 0) t) p → S.Application (c 0) := by
      intro t c p h
      cases h with
      | app hf _ ha =>
        cases hf
        exact ha
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hAppVar0 hiter

private theorem selfSpine_not_oldTyped (k : Nat) (hk : 1 ≤ k) {ctx τ} :
    ¬ FrozenExpansionTransfer.Typed ctx (selfSpine k) τ := by
  intro ty
  cases ty with
  | app hf ha _ =>
    cases hf with
    | lam _ usage =>
      rcases usage with atom | few
      · cases ha; cases atom
      · rw [lexicalSites_iter_zero] at few; omega

/-- Every `selfSpine k` (`k ≥ 1`) lies strictly outside `LampingCommCriterion.Covered`. -/
theorem selfSpine_not_lampingCovered (k : Nat) (hk : 1 ≤ k) :
    ¬ LampingCommCriterion.Covered (selfSpine k) := by
  intro cov
  generalize heq : selfSpine k = s at cov
  cases cov with
  | previous old =>
    cases old with
    | typed _ ty => rw [← heq] at ty; exact selfSpine_not_oldTyped k hk ty
    | discard body _ =>
      simp only [selfSpine, DiscardedSourceHistories.program] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      exact iter_zero_not_scoped_zero k (hlam ▸ body.closed)
  | separate _ sep =>
    rw [← heq] at sep
    obtain ⟨Q, S, ctx, τ, ty, _⟩ := sep
    exact selfSpine_not_frozenTyped k hk ⟨Q, S, ctx, τ, ty⟩
  | discard body _ =>
    simp only [selfSpine, DiscardedSourceHistories.program] at heq
    have hlam := Term.lam.inj (Term.app.inj heq).1
    exact iter_zero_not_scoped_zero k (hlam ▸ body.native.1)

/-- Every `selfSpine k` (`k ≥ 1`) lies strictly outside `ConservativeHeadAcceptance.Covered`. -/
theorem selfSpine_not_headCovered (k : Nat) (hk : 1 ≤ k) :
    ¬ ConservativeHeadAcceptance.Covered (selfSpine k) := by
  rintro ⟨v, n, cv, nf, head⟩
  have hred : ∀ {b s w}, ConservativeHeadAcceptance.Head b s w → b.Closed → b.normal = true →
      s = selfSpine k → False := by
    intro b s w ctx
    cases ctx with
    | base =>
      intro _ hnf heq
      have hnb := (Term.nextBeta_none_iff _).mpr hnf
      rw [heq] at hnb
      cases hnb
    | identity _ =>
      intro _ _ heq
      simp only [selfSpine] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      cases hlam
    | discard prior _ =>
      intro cb _ heq
      simp only [selfSpine, DiscardedSourceHistories.program] at heq
      have hlam := Term.lam.inj (Term.app.inj heq).1
      exact iter_zero_not_scoped_zero k (hlam ▸ prior.closed cb)
  exact hred head cv nf rfl

/-- Every `selfSpine k` (`k ≥ 1`) lies strictly outside `UnpairedFrontier`. -/
theorem selfSpine_not_unpairedFrontier (k : Nat) (hk : 1 ≤ k) :
    ¬ UnpairedFrontier (selfSpine k) := by
  intro huf
  obtain ⟨_, all⟩ := huf.ordinary
  obtain ⟨gs, u, trU, stopU, plainU, _⟩ := all (FixedReference.oracle true)
  obtain ⟨fsMid, fsTail, _, z, trMid, trTail, _, _, _, _, _, _, hAnn, _, stopZ, _⟩ :=
    selfSpine_ann_halt_exact k hk
  have wf0 : FixedReference.WF (refInit allLAPP (selfSpine k)) :=
    compileRoot_wellFormed allLAPP (selfSpine k) (selfSpine_closed k)
  have ⟨_, hPerm⟩ := FixedReference.same_terminal wf0 (trMid.append trTail) trU
    ((ref_terminal_iff _ z).mpr stopZ) ((ref_terminal_iff _ u).mpr stopU)
  have hCountAnn := hPerm.countP_eq (fun a => a == actionOf .dupPos .dupNeg true)
  have hLeft : ((fsMid ++ fsTail).map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) = k := by
    rw [List.countP_map]; exact hAnn
  have hRight : (gs.map Frame.action).countP (fun a => a == actionOf .dupPos .dupNeg true) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha hEq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    have hact := beq_iff_eq.mp hEq
    have hp := plainU g hg
    rw [hact] at hp
    cases hp
  omega

/-- Universal `ann`-schedule invariance for `selfSpine k` (`k ≥ 1`):
    EVERY maximal `ann`-trace terminates in `4 * k + 4` steps with `k` `LAM×DUP−`, `k` `ANN`,
    `0` `COMM`, and `ReadsRoot u.net idTerm`. -/
theorem selfSpine_ann_all_maximal (k : Nat) (hk : 1 ≤ k)
    {gs : List Frame} {u : RefState}
    (trU : Trace (RefFire FrozenBetaSimulation.ann) gs (refInit allLAPP (selfSpine k)) u)
    (stopU : NoActivePair nativeSignature u.net) :
    gs.length = 4 * k + 4 ∧
    gs.countP (fun f => f.action == actionOf .lam .dupNeg false) = k ∧
    gs.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k ∧
    (∀ f ∈ gs, f.action.pairing ≠ some false) ∧
    ReadsRoot u.net idTerm := by
  obtain ⟨fsMid, fsTail, _, z, trMid, trTail, _, _, _, _, hLen, hLam, hAnn, hNoComm, stopZ, hReadsZ⟩ :=
    selfSpine_ann_halt_exact k hk
  have wf0 : FixedReference.WF (refInit allLAPP (selfSpine k)) :=
    compileRoot_wellFormed allLAPP (selfSpine k) (selfSpine_closed k)
  have ⟨hGraph, hPerm⟩ := FixedReference.same_terminal wf0 (trMid.append trTail) trU
    ((ref_terminal_iff _ z).mpr stopZ) ((ref_terminal_iff _ u).mpr stopU)
  have hLenEq : gs.length = 4 * k + 4 := by
    have := hPerm.length_eq; simp only [List.length_map] at this; omega
  have hLamEq : gs.countP (fun f => f.action == actionOf .lam .dupNeg false) = k := by
    have := hPerm.countP_eq (fun a => a == actionOf .lam .dupNeg false)
    rw [List.countP_map, List.countP_map] at this; exact this.symm.trans hLam
  have hAnnEq : gs.countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k := by
    have := hPerm.countP_eq (fun a => a == actionOf .dupPos .dupNeg true)
    rw [List.countP_map, List.countP_map] at this; exact this.symm.trans hAnn
  have hNoCommU : ∀ f ∈ gs, f.action.pairing ≠ some false := by
    intro f hf
    obtain ⟨e, he, hact⟩ := List.mem_map.mp (hPerm.mem_iff.mpr (List.mem_map_of_mem hf))
    exact hact ▸ hNoComm e he
  have hReadsU : ReadsRoot u.net idTerm := by
    have hspecZ := (Readback.graphRoot_spec (graphOf z.net) idTerm).mp hReadsZ
    rw [hGraph] at hspecZ
    exact (Readback.graphRoot_spec (graphOf u.net) idTerm).mpr hspecZ
  exact ⟨hLenEq, hLamEq, hAnnEq, hNoCommU, hReadsU⟩

/-- **Main Parametric `O4` Theorem for the Duplicating Self-Application Spine `selfSpine k` (`∀ k ≥ 1`)**:
    Covers `selfApp idTerm = (λx. x x) (λy. y)` at `k = 1` (`8` steps) and every arbitrary-arity
    duplicating self-application spine `(λx. x^(k+1)) (λy. y)` (`4 * k + 4` steps), with
    5-way strict separation, zero unpaired-fan leakage, `ReadsRoot`, `CoversNeeded`, and
    `Explained → FrozenHalt ∧ frontier`. -/
theorem selfSpine_parametric_o4 (k : Nat) (hk : 1 ≤ k) :
    (selfSpine k).Closed ∧
    (selfSpine k).NormalFormOf idTerm ∧
    ¬ (selfSpine k).Affine ∧
    (¬ ∃ (Q : Type) (S : FrozenBetaSimulation.Interfaces Q) (ctx : Nat → Q) (τ : Q),
      FrozenBetaSimulation.Typed S ctx (selfSpine k) τ) ∧
    ¬ LampingCommCriterion.Covered (selfSpine k) ∧
    ¬ ConservativeHeadAcceptance.Covered (selfSpine k) ∧
    ¬ UnpairedFrontier (selfSpine k) ∧
    ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (selfSpine k)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = 2 * k + 2 ∧
      (fsMid ++ fsTail).length = 4 * k + 4 ∧
      FanFree rMid.net ∧
      FanFree z.net ∧
      (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = k ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = k ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm ∧
      LampingNeededCertificate.CoversNeeded (selfSpine_closed k) z.net
        (LampingTerminalPaths.referenceKeys z) ∧
      (∀ R : Reader, SourceTableSemantics.Explained R (selfSpine k) (refInit allLAPP (selfSpine k)) fsMid →
        FrozenHalt R (selfSpine k) ∧ frontier R (selfSpine k)) := by
  obtain ⟨fsMid, fsTail, rMid, z, trMid, trTail, hlenMid, _, hFFMid, hPlainTail, hlenAll,
    hLam, hAnn, hNoComm, stopZ, hReadsZ⟩ := selfSpine_ann_halt_exact k hk
  have hFFZ : FanFree z.net := fanFree_of_trace hFFMid trTail
  have hCovZ := coversNeeded_of_fanFree_readsRoot (selfSpine_closed k) (selfSpine_normalizes k)
    (trMid.append trTail) stopZ hFFZ hReadsZ
  refine ⟨selfSpine_closed k, selfSpine_normalizes k,
    selfSpine_not_affine k hk, selfSpine_not_frozenTyped k hk,
    selfSpine_not_lampingCovered k hk, selfSpine_not_headCovered k hk,
    selfSpine_not_unpairedFrontier k hk,
    fsMid, fsTail, rMid, z, trMid, trTail, hlenMid, hlenAll, hFFMid, hFFZ, hPlainTail,
    hLam, hAnn, hNoComm, stopZ, hReadsZ, hCovZ, ?_⟩
  intro R hExpMid
  have htrMidR : Trace (Fires R (selfSpine k)) fsMid (refInit allLAPP (selfSpine k)) rMid :=
    SourceTableSemantics.realize trMid hExpMid
  have htrTailR : Trace (Fires R (selfSpine k)) fsTail rMid z :=
    FrozenExpansionTransfer.report_trace trTail hPlainTail
  have hHalt : FrozenHalt R (selfSpine k) :=
    ⟨fsMid ++ fsTail, z, htrMidR.append htrTailR,
      (ReferenceCertificate.stopped_iff FrozenBetaSimulation.ann z).mpr
        ((ref_terminal_iff FrozenBetaSimulation.ann z).mpr stopZ)⟩
  exact ⟨hHalt, (NativeFanFreeCleanup.frozen_halt_iff R (selfSpine_closed k)).mp hHalt⟩

/-- Binary self-application corollary `(λx. x x) (λy. y)` (`k = 1`, exact `8` steps). -/
theorem selfApp_id_o4 :
    (selfApp idTerm).Closed ∧
    (selfApp idTerm).NormalFormOf idTerm ∧
    ¬ UnpairedFrontier (selfApp idTerm) ∧
    ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (selfApp idTerm)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = 4 ∧ (fsMid ++ fsTail).length = 8 ∧
      FanFree rMid.net ∧ FanFree z.net ∧ NoActivePair nativeSignature z.net ∧
      ReadsRoot z.net idTerm := by
  have h := selfSpine_parametric_o4 1 (Nat.le_refl 1)
  obtain ⟨hc, hnf, _, _, _, _, hnuf, fsMid, fsTail, rMid, z, tM, tT, lM, lA, ffM, ffZ, _, _, _, _, stZ, rdZ, _, _⟩ := h
  exact ⟨hc, hnf, hnuf, fsMid, fsTail, rMid, z, tM, tT, lM, lA, ffM, ffZ, stZ, rdZ⟩

/-! ### Identity-Spine `O4` Lifting (`(λx. x)^m t`) for Arbitrary Duplicating Kernels -/

private def annPolicy : FrozenResidualTransfer.Policy Unit :=
  ⟨(), fun _ _ => (), fun _ _ => true⟩

private theorem fanFree_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h)
    (hff : FanFree g) : FanFree h := by
  have hpres : ∀ {a b : Net Tag}, Presentation a b → (FanFree a ↔ FanFree b) := by
    intro a b p
    cases p with
    | rename f inv _ r =>
      constructor
      · intro hfa i t hm
        obtain ⟨⟨j, t'⟩, hj, hEq⟩ := List.mem_map.mp hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
        exact hfa j t' hj
      · intro hfb i t hm
        exact hfb (f i) t (List.mem_map.mpr ⟨(i, t), hm, rfl⟩)
    | order ns _ =>
      exact ⟨fun hfa i t hm => hfa i t (ns.mem_iff.mpr hm),
             fun hfb i t hm => hfb i t (ns.mem_iff.mp hm)⟩
    | flip _ _ _ _ => exact Iff.rfl
  let P : Graph Tag → Prop := Quot.lift FanFree (fun _ _ p => propext (hpres p))
  have hP : P (graphOf g) := hff
  rw [heq] at hP
  exact hP

private theorem noActivePair_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h)
    (wfG : g.WellFormed nativeSignature [.neg])
    (stop : NoActivePair nativeSignature g) : NoActivePair nativeSignature h := by
  intro i j a b active
  obtain ⟨rhs, rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 true)
  obtain ⟨p, n, activeG, _, _⟩ :=
    FrozenResidualTransfer.relocate heq.symm (.of_wellFormed wfG)
      (.of_wellFormed (nativeRhs_valid _ _ _ _ rule)) active
  exact stop p n a b activeG

/-- Exact one-step identity-wrapper lifting for any `ann`-normalizing closed term `t`:
    wrapping in `(λx. x) t` adds exactly `+2` unpaired head-beta steps (`rotation + beta`),
    preserving `FanFree` at step `mid + 2`, exact `LAM×DUP−`/`ANN`/`COMM` counts,
    terminal `NoActivePair`, and `ReadsRoot`. -/
theorem ann_halt_identity_one {t v : Term} {mid total d a : Nat}
    (ct : t.Closed)
    (hBase : ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP t) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = mid ∧ (fsMid ++ fsTail).length = total ∧
      FanFree rMid.net ∧ (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧ ReadsRoot z.net v) :
    ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (IdentitySpineDriver.spine 1 t)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = mid + 2 ∧ (fsMid ++ fsTail).length = total + 2 ∧
      FanFree rMid.net ∧ (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧ ReadsRoot z.net v := by
  obtain ⟨fsMid, fsTail, rMid, z, trMid, trTail, hlenMid, hlenAll, hFFMid, hPlainTail,
    hLam, hAnn, hNoComm, stopZ, hReadsZ⟩ := hBase
  have c1 : (IdentitySpineDriver.spine 1 t).Closed := IdentitySpineDriver.closed ct 1
  have hHead := FrozenHeadBeta.trace annPolicy.oracle c1
  have wf0 : FixedReference.WF (refInit allLAPP t) := compileRoot_wellFormed allLAPP t ct
  have wf1 : FixedReference.WF (FrozenHeadBeta.afterBeta (.var 0) t) :=
    FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ c1) hHead.1
  have hRel0 : annPolicy.Related (refInit allLAPP t) (FrozenHeadBeta.afterBeta (.var 0) t) :=
    FrozenResidualTransfer.identity_related annPolicy ct rfl
  obtain ⟨gsMid, rMid', trMid', hObsMid, hRelMid⟩ :=
    annPolicy.replay hRel0 wf1 trMid
  have wfMid' : FixedReference.WF rMid' := FixedReference.wellFormed_trace wf1 trMid'
  obtain ⟨gsTail, z', trTail', hObsTail, hRelZ⟩ :=
    annPolicy.replay hRelMid wfMid' trTail
  have hActMid : gsMid.map Frame.action = fsMid.map Frame.action := by
    have := congrArg (List.map Prod.snd) hObsMid
    simpa [List.map_map, Function.comp_def, FrozenResidualTransfer.observation] using this
  have hActTail : gsTail.map Frame.action = fsTail.map Frame.action := by
    have := congrArg (List.map Prod.snd) hObsTail
    simpa [List.map_map, Function.comp_def, FrozenResidualTransfer.observation] using this
  have hLenMid' : gsMid.length = mid := by
    have := congrArg List.length hActMid; simp at this; omega
  have hLenTail' : gsTail.length = fsTail.length := by
    have := congrArg List.length hActTail; simp at this; exact this
  have hPlainTail' : ∀ g ∈ gsTail, g.action.pairing = none := by
    intro g hg
    have hm : g.action ∈ fsTail.map Frame.action := hActTail ▸ List.mem_map_of_mem hg
    obtain ⟨f, hf, hEq⟩ := List.mem_map.mp hm
    exact hEq ▸ hPlainTail f hf
  have hFFMid' : FanFree rMid'.net := fanFree_of_graphOf_eq hRelMid.1 hFFMid
  have wfZ : FixedReference.WF z := FixedReference.wellFormed_trace wf0 (trMid.append trTail)
  have hStopZ' : NoActivePair nativeSignature z'.net :=
    noActivePair_of_graphOf_eq hRelZ.1 wfZ stopZ
  have hReadsZ' : ReadsRoot z'.net v := by
    have hspec := (Readback.graphRoot_spec (graphOf z.net) v).mp hReadsZ
    rw [hRelZ.1] at hspec
    exact (Readback.graphRoot_spec (graphOf z'.net) v).mpr hspec
  let head := [FrozenHeadBeta.rotationEvent (.var 0) t, FrozenHeadBeta.betaEvent (.var 0) t]
  have htrFullMid : Trace (RefFire FrozenBetaSimulation.ann) (head ++ gsMid)
      (refInit allLAPP (IdentitySpineDriver.spine 1 t)) rMid' :=
    hHead.1.append trMid'
  have hCountEq : ∀ (p : Action → Bool),
      (gsMid ++ gsTail).countP (fun f => p f.action) = (fsMid ++ fsTail).countP (fun f => p f.action) := by
    intro p
    change (gsMid ++ gsTail).countP (p ∘ Frame.action) = (fsMid ++ fsTail).countP (p ∘ Frame.action)
    rw [← List.countP_map, ← List.countP_map, List.map_append, List.map_append, hActMid, hActTail]
  have hLenFullMid : (head ++ gsMid).length = mid + 2 := by simp [head, hLenMid']
  have hLenFullAll : (head ++ gsMid ++ gsTail).length = total + 2 := by
    simp [head, hLenMid', hLenTail']; simp at hlenAll; omega
  have hLamFull : (head ++ gsMid ++ gsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d := by
    rw [List.append_assoc, List.countP_append, hCountEq (fun a => a == actionOf .lam .dupNeg false)]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .lam .dupNeg false) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .lam .dupNeg false) = false := by decide
    simp [head, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent, hne1, hne2, hLam]
  have hAnnFull : (head ++ gsMid ++ gsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a := by
    rw [List.append_assoc, List.countP_append, hCountEq (fun a => a == actionOf .dupPos .dupNeg true)]
    have hne1 : (actionOf .lapp .nfrcNeg false == actionOf .dupPos .dupNeg true) = false := by decide
    have hne2 : (actionOf .lam .app false == actionOf .dupPos .dupNeg true) = false := by decide
    simp [head, FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent, hne1, hne2, hAnn]
  have hNoCommFull : ∀ f ∈ head ++ gsMid ++ gsTail, f.action.pairing ≠ some false := by
    intro f hf
    rw [List.append_assoc] at hf
    rcases List.mem_append.mp hf with hH | hRest
    · rcases List.mem_cons.mp hH with rfl | hH2
      · simp [FrozenHeadBeta.rotationEvent]; decide
      · obtain rfl := List.mem_singleton.mp hH2; simp [FrozenHeadBeta.betaEvent]; decide
    · have hm : f.action ∈ (fsMid ++ fsTail).map Frame.action := by
        rw [List.map_append, ← hActMid, ← hActTail, ← List.map_append]
        exact List.mem_map_of_mem hRest
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp hm
      exact hEq ▸ hNoComm e he
  exact ⟨head ++ gsMid, gsTail, rMid', z', htrFullMid, trTail', hLenFullMid, hLenFullAll,
    hFFMid', hPlainTail', hLamFull, hAnnFull, hNoCommFull, hStopZ', hReadsZ'⟩

/-- Exact `m`-fold identity-spine lifting (`(λx. x)^m t`): adds exactly `2 * m` unpaired steps
    while preserving `FanFree` frontier, exact `LAM×DUP−`/`ANN`/`COMM` counts, `NoActivePair`,
    `ReadsRoot`, and `LampingNeededCertificate.CoversNeeded`. -/
theorem ann_halt_identity_spine (m : Nat) {t v : Term} {mid total d a : Nat}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    (hBase : ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP t) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = mid ∧ (fsMid ++ fsTail).length = total ∧
      FanFree rMid.net ∧ (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧ ReadsRoot z.net v) :
    ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (IdentitySpineDriver.spine m t)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = mid + 2 * m ∧ (fsMid ++ fsTail).length = total + 2 * m ∧
      FanFree rMid.net ∧ FanFree z.net ∧ (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧ ReadsRoot z.net v ∧
      LampingNeededCertificate.CoversNeeded (IdentitySpineDriver.closed ct m) z.net
        (LampingTerminalPaths.referenceKeys z) := by
  have hInd : ∀ k, ∃ (fsMid fsTail : List Frame) (rMid z : RefState),
      Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (IdentitySpineDriver.spine k t)) rMid ∧
      Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
      fsMid.length = mid + 2 * k ∧ (fsMid ++ fsTail).length = total + 2 * k ∧
      FanFree rMid.net ∧ (∀ f ∈ fsTail, f.action.pairing = none) ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d ∧
      (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a ∧
      (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
      NoActivePair nativeSignature z.net ∧ ReadsRoot z.net v := by
    intro k
    induction k with
    | zero => simpa [IdentitySpineDriver.spine] using hBase
    | succ k ih =>
      have h1 := ann_halt_identity_one (IdentitySpineDriver.closed ct k) ih
      obtain ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, pT, cL, cA, nC, stZ, rdZ⟩ := h1
      exact ⟨fsM, fsT, rM, z, tM, tT, by omega, by omega, ffM, pT, cL, cA, nC, stZ, rdZ⟩
  obtain ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, pT, cL, cA, nC, stZ, rdZ⟩ := hInd m
  have ffZ : FanFree z.net := fanFree_of_trace ffM tT
  have nfM : (IdentitySpineDriver.spine m t).NormalFormOf v :=
    (IdentitySpineComposition.source_nf m).mpr nf
  have covZ := coversNeeded_of_fanFree_readsRoot (IdentitySpineDriver.closed ct m) nfM
    (tM.append tT) stZ ffZ rdZ
  exact ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, pT, cL, cA, nC, stZ, rdZ, covZ⟩

/-- Two-parameter duplicating-spine schema `(λx. x)^m (churchId n)` (`n ≥ 2`) and
    `(λx. x)^m (selfSpine k)` (`k ≥ 1`): BOTH halt with exact closed-form step bounds
    (`4*n + 2 + 2*m` and `4*k + 4 + 2*m`), zero unpaired-fan leakage, `ReadsRoot`,
    and `CoversNeeded`, while staying strictly outside `UnpairedFrontier`. -/
theorem duplicating_spine_schema_o4 (m : Nat) :
    (∀ n, 2 ≤ n →
      ¬ UnpairedFrontier (IdentitySpineDriver.spine m (churchId n)) ∧
      ∃ fsMid fsTail rMid z,
        Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (IdentitySpineDriver.spine m (churchId n))) rMid ∧
        Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
        fsMid.length = 2 * n + 2 * m ∧ (fsMid ++ fsTail).length = 4 * n + 2 + 2 * m ∧
        FanFree rMid.net ∧ FanFree z.net ∧ NoActivePair nativeSignature z.net ∧
        ReadsRoot z.net idTerm ∧
        LampingNeededCertificate.CoversNeeded (IdentitySpineDriver.closed (churchId_closed n) m) z.net
          (LampingTerminalPaths.referenceKeys z)) ∧
    (∀ k, 1 ≤ k →
      ¬ UnpairedFrontier (IdentitySpineDriver.spine m (selfSpine k)) ∧
      ∃ fsMid fsTail rMid z,
        Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP (IdentitySpineDriver.spine m (selfSpine k))) rMid ∧
        Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
        fsMid.length = 2 * k + 2 + 2 * m ∧ (fsMid ++ fsTail).length = 4 * k + 4 + 2 * m ∧
        FanFree rMid.net ∧ FanFree z.net ∧ NoActivePair nativeSignature z.net ∧
        ReadsRoot z.net idTerm ∧
        LampingNeededCertificate.CoversNeeded (IdentitySpineDriver.closed (selfSpine_closed k) m) z.net
          (LampingTerminalPaths.referenceKeys z)) := by
  have hNotUf : ∀ {t : Term} {mid total d a : Nat}, t.Closed → 1 ≤ a →
      (∃ fsMid fsTail rMid z,
        Trace (RefFire FrozenBetaSimulation.ann) fsMid (refInit allLAPP t) rMid ∧
        Trace (RefFire FrozenBetaSimulation.ann) fsTail rMid z ∧
        fsMid.length = mid ∧ (fsMid ++ fsTail).length = total ∧
        FanFree rMid.net ∧ FanFree z.net ∧ (∀ f ∈ fsTail, f.action.pairing = none) ∧
        (fsMid ++ fsTail).countP (fun f => f.action == actionOf .lam .dupNeg false) = d ∧
        (fsMid ++ fsTail).countP (fun f => f.action == actionOf .dupPos .dupNeg true) = a ∧
        (∀ f ∈ fsMid ++ fsTail, f.action.pairing ≠ some false) ∧
        NoActivePair nativeSignature z.net ∧ ReadsRoot z.net idTerm) →
      ¬ UnpairedFrontier t := by
    intro t mid total d a ct ha hrun huf
    obtain ⟨_, all⟩ := huf.ordinary
    obtain ⟨gs, u, trU, stopU, plainU, _⟩ := all (FixedReference.oracle true)
    obtain ⟨fsM, fsT, _, z, tM, tT, _, _, _, _, _, _, hAnn, _, stZ, _⟩ := hrun
    have wf0 : FixedReference.WF (refInit allLAPP t) := compileRoot_wellFormed allLAPP t ct
    have ⟨_, hPerm⟩ := FixedReference.same_terminal wf0 (tM.append tT) trU
      ((ref_terminal_iff _ z).mpr stZ) ((ref_terminal_iff _ u).mpr stopU)
    have hCountAnn := hPerm.countP_eq (fun act => act == actionOf .dupPos .dupNeg true)
    have hLeft : ((fsM ++ fsT).map Frame.action).countP (fun act => act == actionOf .dupPos .dupNeg true) = a := by
      rw [List.countP_map]; exact hAnn
    have hRight : (gs.map Frame.action).countP (fun act => act == actionOf .dupPos .dupNeg true) = 0 := by
      rw [List.countP_eq_zero]
      intro act hact hEq
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hact
      have hact' := beq_iff_eq.mp hEq
      have hp := plainU g hg
      rw [hact'] at hp; cases hp
    omega
  constructor
  · intro n hn
    obtain ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, pT, cL, cA, nC, stZ, rdZ, covZ⟩ :=
      ann_halt_identity_spine m (churchId_closed n) (churchId_normalizes n) (by
        obtain ⟨fsM, fsT, rM, z, tM, tT, lM, _, ffM, pT, lA, cL, cA, nC, stZ, rdZ⟩ :=
          churchId_ann_halt_exact n (by omega)
        exact ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, pT, cL, cA, nC, stZ, rdZ⟩)
    refine ⟨hNotUf (IdentitySpineDriver.closed (churchId_closed n) m) (by omega)
      ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, pT, cL, cA, nC, stZ, rdZ⟩,
      fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, stZ, rdZ, covZ⟩
  · intro k hk
    obtain ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, pT, cL, cA, nC, stZ, rdZ, covZ⟩ :=
      ann_halt_identity_spine m (selfSpine_closed k) (selfSpine_normalizes k) (by
        obtain ⟨fsM, fsT, rM, z, tM, tT, lM, _, ffM, pT, lA, cL, cA, nC, stZ, rdZ⟩ :=
          selfSpine_ann_halt_exact k hk
        exact ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, pT, cL, cA, nC, stZ, rdZ⟩)
    refine ⟨hNotUf (IdentitySpineDriver.closed (selfSpine_closed k) m) (by omega)
      ⟨fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, pT, cL, cA, nC, stZ, rdZ⟩,
      fsM, fsT, rM, z, tM, tT, lM, lA, ffM, ffZ, stZ, rdZ, covZ⟩

/-! ## Section 3: Parametric `O1` — Branching Fan-Tree Commutation, Bilateral Diamond & Multi-Step Confluence -/

/-! ### Section 3A: Arbitrary Height-`h` Binary Branching COMM Trees (`CommBranchTree` & `DelayedCommTree`) -/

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
    · subst n; simp [hp v]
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

/-- `BilateralPortAncestry.origin` preserves any resident node untouched by a single `RefFire` step. -/
theorem origin_preserved_step {base : Nat → Option SourceForkRequests.Request}
    (step : RefFire o r f u) {id : Nat} {tag : Tag}
    (mem : (id, tag) ∈ r.net.nodes) (hp : id ≠ f.positiveId) (hn : id ≠ f.negativeId) :
    (id, tag) ∈ u.net.nodes ∧
    BilateralPortAncestry.origin base u.past id = BilateralPortAncestry.origin base r.past id := by
  have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem mem
  cases step with
  | @fire i j a b rhs live rule =>
    have hne : ¬ (id = i ∨ id = j) := fun h => h.elim hp hn
    refine ⟨contract_retains_node mem hp hn, ?_⟩
    simp [BilateralPortAncestry.origin, frameOf, hlt, hne]

/-- `BilateralPortAncestry.origin` is preserved across any non-consuming trace. -/
theorem origin_preserved_trace {base : Nat → Option SourceForkRequests.Request}
    (tr : Trace (RefFire o) fs r s) {id : Nat} {tag : Tag}
    (mem : (id, tag) ∈ r.net.nodes)
    (untouched : ∀ f ∈ fs, id ≠ f.positiveId ∧ id ≠ f.negativeId) :
    (id, tag) ∈ s.net.nodes ∧
    BilateralPortAncestry.origin base s.past id = BilateralPortAncestry.origin base r.past id := by
  induction tr with
  | nil => exact ⟨mem, rfl⟩
  | cons edge _ ih =>
    have h1 := untouched _ List.mem_cons_self
    obtain ⟨mem1, eq1⟩ := origin_preserved_step edge mem h1.1 h1.2
    obtain ⟨mem2, eq2⟩ := ih mem1 (fun f hf => untouched f (List.mem_cons_of_mem _ hf))
    exact ⟨mem2, eq2.trans eq1⟩

/-- Compose `CommCopiedBinding.requestCopy` over an ordered list of COMM branch marks. -/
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

private theorem mem_of_lookup_some {α : Type} {xs : List (Nat × α)} {n : Nat} {v : α}
    (h : xs.lookup n = some v) : (n, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨m, w⟩ := hd
    by_cases eq : n = m
    · subst m; simp only [List.lookup_cons_self] at h; cases h; exact List.mem_cons_self
    · have hne : (n == m) = false := by simp [beq_eq_false_iff_ne, eq]
      simp only [List.lookup_cons, hne] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Arbitrary binary branching fan tree produced by nested bilateral `DUP+ × DUP−` COMM steps
    (simultaneously tracking BOTH row `false` and row `true` offspring along independent
    intervening schedules), strictly generalizing Sprint 28J's linear `DelayedCommCascade`. -/
inductive CommBranchTree where
  | leaf (state : RefState) (id : Nat) (uses : List Development.Mark)
  | branch (mid after : RefState) (frame : Frame) (posReq : Lineage.Request)
      (left right : CommBranchTree)

def CommBranchTree.height : CommBranchTree → Nat
  | .leaf _ _ _ => 0
  | .branch _ _ _ _ l r => max l.height r.height + 1

def CommBranchTree.leafCount : CommBranchTree → Nat
  | .leaf _ _ _ => 1
  | .branch _ _ _ _ l r => l.leafCount + r.leafCount

def CommBranchTree.internalCount : CommBranchTree → Nat
  | .leaf _ _ _ => 0
  | .branch _ _ _ _ l r => l.internalCount + r.internalCount + 1

def CommBranchTree.leaves : CommBranchTree → List (RefState × Nat × List Development.Mark)
  | .leaf r id uses => [(r, id, uses)]
  | .branch _ _ _ _ l r => l.leaves ++ r.leaves

theorem CommBranchTree.leaves_length (t : CommBranchTree) : t.leaves.length = t.leafCount := by
  induction t with
  | leaf _ _ _ => rfl
  | branch _ _ _ _ l r ihl ihr => simp [leaves, leafCount, ihl, ihr]

theorem CommBranchTree.leafCount_eq_internal_add_one (t : CommBranchTree) :
    t.leafCount = t.internalCount + 1 := by
  induction t with
  | leaf _ _ _ => rfl
  | branch _ _ _ _ l r ihl ihr => simp [leafCount, internalCount]; omega

theorem CommBranchTree.leafCount_le_pow_height (t : CommBranchTree) :
    t.leafCount ≤ 2 ^ t.height := by
  induction t with
  | leaf _ _ _ => simp [leafCount, height]
  | branch _ _ _ _ l r ihl ihr =>
    simp only [leafCount, height, Nat.pow_succ, Nat.mul_two]
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    omega

/-- A valid arbitrary-height binary branching COMM tree rooted at `(r, id)` with original fork
    request `orig` and accumulated branch marks `uses`. At every internal `branch`, the surviving
    `.dupNeg` fork waits across an arbitrary non-consuming delay trace `ds`, fires a bilateral COMM
    against a positive fan carrying `q`, and spawns BOTH row `false` (`nextId + 0`) and row `true`
    (`nextId + 1`) subtrees independently. -/
inductive DelayedCommTree (I : Lineage.Input) (orig : Lineage.Request) :
    RefState → Nat → List Development.Mark → CommBranchTree → Prop where
  | leaf {r id uses s ds o}
      (resident : (id, .dupNeg) ∈ r.net.nodes)
      (label : (Lineage.history I r.past).lookup id = some (.fork (foldRequestCopy uses orig)))
      (delay : Trace (RefFire o) ds r s)
      (untouched : ∀ f ∈ ds, id ≠ f.positiveId ∧ id ≠ f.negativeId) :
      DelayedCommTree I orig r id uses (.leaf s id uses)
  | branch {r id uses mid u ds o₁ o₂ h q left right}
      (resident : (id, .dupNeg) ∈ r.net.nodes)
      (label : (Lineage.history I r.past).lookup id = some (.fork (foldRequestCopy uses orig)))
      (delay : Trace (RefFire o₁) ds r mid)
      (untouched : ∀ f ∈ ds, id ≠ f.positiveId ∧ id ≠ f.negativeId)
      (fire : RefFire o₂ mid h u)
      (isComm : h.action = CommInstalledPorts.comm)
      (feeds : h.negativeId = id)
      (posReq : ((Lineage.history I mid.past).lookup h.positiveId).bind Lineage.Label.request = some q)
      (leftTree : DelayedCommTree I orig u (h.before.nextId + 0) (uses ++ [q.branch false]) left)
      (rightTree : DelayedCommTree I orig u (h.before.nextId + 1) (uses ++ [q.branch true]) right) :
      DelayedCommTree I orig r id uses (.branch mid u h q left right)

/-- **Branching Fan-Tree Commutation Soundness (`DelayedCommTree.all_leaves_sound`)**:
    For ANY binary branching COMM tree of arbitrary height `h` with arbitrary non-consuming
    intervening schedules on every branch, EVERY leaf `(rL, idL, usesL) ∈ tree.leaves`
    simultaneously preserves `.dupNeg` residency, derives the exact folded fork lineage label
    `foldRequestCopy usesL orig`, and preserves all composed source lexical wire marks and
    `Source.binderAt` bindings! -/
theorem DelayedCommTree.all_leaves_sound {I : Lineage.Input} {orig : Lineage.Request}
    {r : RefState} {id : Nat} {uses : List Development.Mark} {tree : CommBranchTree}
    (dt : DelayedCommTree I orig r id uses tree)
    {s : Development.Marked} {v a : Source.Addr} {j : Bool}
    (vx : RepeatedSource.markAt s v = some (orig.branch j))
    (ab : RepeatedSource.markAt s a = some orig.binder)
    (bound : Source.binderAt s.erase v = some a) :
    ∀ leaf ∈ tree.leaves,
      let (rL, idL, usesL) := leaf
      let final := foldRequestCopy usesL orig
      let copied := foldCopy usesL s
      (idL, .dupNeg) ∈ rL.net.nodes ∧
      (Lineage.history I rL.past).lookup idL = some (.fork final) ∧
      RepeatedSource.markAt copied v = some (final.branch j) ∧
      RepeatedSource.markAt copied a = some final.binder ∧
      Source.binderAt copied.erase v = some a := by
  have hFoldBind : ∀ (us : List Development.Mark) (orig' : Lineage.Request) (s' : Development.Marked),
      RepeatedSource.markAt s' v = some (orig'.branch j) →
      RepeatedSource.markAt s' a = some orig'.binder →
      Source.binderAt s'.erase v = some a →
      let final := foldRequestCopy us orig'
      let copied := foldCopy us s'
      RepeatedSource.markAt copied v = some (final.branch j) ∧
      RepeatedSource.markAt copied a = some final.binder ∧
      Source.binderAt copied.erase v = some a := by
    intro us
    induction us with
    | nil => intro orig' s' h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons m us ih =>
      intro orig' s' h1 h2 h3
      obtain ⟨vx1, ab1, bd1⟩ := CommCopiedBinding.copy_binding m h1 h2 h3
      rw [← CommCopiedBinding.requestCopy_branch] at vx1
      exact ih (CommCopiedBinding.requestCopy m orig') (CommCopiedBinding.copy m s') vx1 ab1 bd1
  induction dt with
  | leaf resident label delay untouched =>
    intro leaf hleaf
    obtain rfl := List.mem_singleton.mp hleaf
    obtain ⟨resS, lblS⟩ := lineage_lookup_preserved_trace delay resident untouched
    obtain ⟨vxL, abL, bdL⟩ := hFoldBind _ orig s vx ab bound
    exact ⟨resS, lblS.trans label, vxL, abL, bdL⟩
  | branch _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro leaf hleaf
    rcases List.mem_append.mp hleaf with hL | hR
    · exact ihL leaf hL
    · exact ihR leaf hR

/-- Construct a 1-level binary branching COMM tree directly from any bilateral COMM firing
    on a resident `.dupNeg` fork `(r, id)`, spawning BOTH row `false` and row `true` leaves. -/
theorem DelayedCommTree.of_comm_step {I : Lineage.Input} {orig q : Lineage.Request}
    {r mid u : RefState} {id : Nat} {uses : List Development.Mark} {ds : List Frame} {h : Frame}
    {o₁ o₂ : Oracle}
    (resident : (id, .dupNeg) ∈ r.net.nodes)
    (label : (Lineage.history I r.past).lookup id = some (.fork (foldRequestCopy uses orig)))
    (delay : Trace (RefFire o₁) ds r mid)
    (untouched : ∀ f ∈ ds, id ≠ f.positiveId ∧ id ≠ f.negativeId)
    (fire : RefFire o₂ mid h u)
    (isComm : h.action = CommInstalledPorts.comm)
    (feeds : h.negativeId = id)
    (posReq : ((Lineage.history I mid.past).lookup h.positiveId).bind Lineage.Label.request = some q) :
    DelayedCommTree I orig r id uses
      (.branch mid u h q
        (.leaf u (h.before.nextId + 0) (uses ++ [q.branch false]))
        (.leaf u (h.before.nextId + 1) (uses ++ [q.branch true]))) := by
  obtain ⟨_, lblMid⟩ := lineage_lookup_preserved_trace delay resident untouched
  have hforkMid : (Lineage.history I mid.past).lookup h.negativeId = some (.fork (foldRequestCopy uses orig)) :=
    (congrArg (List.lookup · (Lineage.history I mid.past)) feeds).trans (lblMid.trans label)
  have hChild : ∀ (k : Bool),
      (h.before.nextId + k.toNat, .dupNeg) ∈ u.net.nodes ∧
      (Lineage.history I u.past).lookup (h.before.nextId + k.toNat) =
        some (.fork (foldRequestCopy (uses ++ [q.branch k]) orig)) := by
    intro k
    have hborn := (NativeCommOrigin.offspring fire isComm posReq hforkMid k).1
    have hslot := (CommInstalledPorts.installed_slots fire isComm k false).1
    refine ⟨mem_of_lookup_some hslot, ?_⟩
    simpa only [foldRequestCopy_append, foldRequestCopy] using hborn
  exact .branch resident label delay untouched fire isComm feeds posReq
    (.leaf (o := o₂) (hChild false).1 (hChild false).2 .nil (by simp))
    (.leaf (o := o₂) (hChild true).1 (hChild true).2 .nil (by simp))

/-! ### Section 3B: Arbitrary Height-`h` Binary `RowCascadeTree` (`SiteStable` at Every Branch & Depth) -/

/-- Local site-level stability predicate: `StableBindings R P ↔ ∀ s, SiteStable R s`. -/
def SiteStable (R : Reader) {P : Inputs} (s : Site R P) : Prop :=
  ∃ xs w, R s.term s.state s.positive s.negative xs w ∧ Ready w ∧
    ∀ ys z, R s.term s.state s.positive s.negative ys z → Ready z →
      (BindingChoice.binding z false true ↔ BindingChoice.binding w false true)

theorem stableBindings_iff_siteStable (R : Reader) (P : Inputs) :
    StableBindings R P ↔ ∀ s : Site R P, SiteStable R s := Iff.rfl

theorem siteStable_of_unique_allows {R : Reader} {P : Inputs} (s : Site R P)
    {d : Bool} (huniq : ∀ b, s.allows b ↔ d = b) : SiteStable R s := by
  obtain ⟨xs, w, hread, hpick⟩ := (huniq d).mpr rfl
  exact ⟨xs, w, hread, (LampingReportAgreement.ready_iff w).mpr (Option.isSome_iff_exists.mpr ⟨d, hpick⟩),
    fun ys z hz hrz => (LampingReportAgreement.all_histories s hread hpick).mp huniq ys z hz
      ((LampingReportAgreement.ready_iff z).mp hrz)⟩

/-- For confirmed reports, ANY single COMM witness at a site's key immediately discharges
    `SiteStable` and forces `s.allows b ↔ b = false` across ALL histories. -/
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

/-- Arbitrary height-`h` binary tree of confirmed `CommRowSourceHistory.Reads` COMM sites:
    generalizes Sprint 28J's linear `RowCascade` to branching trees where BOTH row offspring
    can independently enter subsequent COMM sites. -/
inductive RowCascadeTree (P : CompletePortLamping.PortMap) (t : Term) (input : Net Tag) :
    Nat → List (Site (LampingCommCriterion.reader P) closedInputs) → Prop where
  | empty : RowCascadeTree P t input 0 []
  | node {hL hR sitesL sitesR}
      (s : Site (LampingCommCriterion.reader P) closedInputs)
      (ht : s.term = t)
      (hinit : s.state.initialNet = input)
      {nm : CompleteMeetingKeys.Key}
      (hkey : CompleteMeetingKeys.key s.term s.state s.positive s.negative = some nm)
      {xs : List Source.Addr} {st : Development.Marked} {q : CompletePortLamping.Ports}
      (hreads : CommRowSourceHistory.Reads P t input nm xs st q)
      (hfull : CommRowSourceHistory.full st q = true)
      (left : RowCascadeTree P t input hL sitesL)
      (right : RowCascadeTree P t input hR sitesR) :
      RowCascadeTree P t input (max hL hR + 1) (s :: (sitesL ++ sitesR))

/-- Every COMM site at every branch and depth `d ≤ h` in a `RowCascadeTree` simultaneously
    satisfies `SiteStable (LampingCommCriterion.reader P) s` and forces `s.allows b ↔ b = false`. -/
theorem RowCascadeTree.all_sites_stable {P : CompletePortLamping.PortMap} {t : Term}
    {input : Net Tag} {h : Nat} {sites : List (Site (LampingCommCriterion.reader P) closedInputs)}
    (tree : RowCascadeTree P t input h sites) :
    ∀ s ∈ sites, SiteStable (LampingCommCriterion.reader P) s ∧ ∀ b, s.allows b ↔ b = false := by
  induction tree with
  | empty => simp
  | @node _ _ _ _ s ht hinit nm hkey xs st q hreads hfull _ _ ihL ihR =>
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | hrest
    · have hcomm0 : CompleteKeyDecisions.Selects (CommRowSourceHistory.reports P) t input nm false := by
        refine ⟨xs, CompletePortLamping.table st (CompletePortLamping.lexical st) q, ?_,
          (CommRowSourceHistory.full_select st q).mp hfull⟩
        exact (CommRowSourceHistory.lexical_iff (ht ▸ s'.allowed)).mpr ⟨st, q, hreads, rfl⟩
      have hcomm : CompleteKeyDecisions.Selects (CommRowSourceHistory.reports P)
          s'.term s'.state.initialNet nm false := by
        rw [ht, hinit]; exact hcomm0
      exact siteStable_of_confirmed_comm s' hkey hcomm
    · rcases List.mem_append.mp hrest with hL | hR
      · exact ihL s' hL
      · exact ihR s' hR

/-! ### Section 3C: Bilateral `DUP+ × DUP−` Origin + Lineage + Graph Local Diamond -/

/-- Bilateral port-ancestry agreement at every surviving node and every patch-local offspring
    slot across a two-step commuting square `y.after (x.after r)` vs `x.after (y.after r)`. -/
structure BilateralOriginAgree (base : Nat → Option SourceForkRequests.Request)
    (I : Lineage.Input) (r : RefState) (x y : Lineage.Orders.Site) : Prop where
  old : ∀ k t, (k, t) ∈ r.net.nodes → k ≠ x.p → k ≠ x.n → k ≠ y.p → k ≠ y.n →
    BilateralPortAncestry.origin base (y.after I (x.after I r)).past k =
    BilateralPortAncestry.origin base (x.after I (y.after I r)).past k
  bornX : ∀ k t, (k, t) ∈ (x.rhs I r).nodes →
    BilateralPortAncestry.origin base (y.after I (x.after I r)).past (r.net.nextId + k) =
    BilateralPortAncestry.origin base (x.after I (y.after I r)).past ((y.after I r).net.nextId + k)
  bornY : ∀ k t, (k, t) ∈ (y.rhs I r).nodes →
    BilateralPortAncestry.origin base (y.after I (x.after I r)).past ((x.after I r).net.nextId + k) =
    BilateralPortAncestry.origin base (x.after I (y.after I r)).past (r.net.nextId + k)

private theorem origin_at_birth {base : Nat → Option SourceForkRequests.Request}
    (f : Frame) (fs : List Frame) (k : Nat) :
    BilateralPortAncestry.origin base (f :: fs) (f.before.nextId + k) =
      match f.action.pairing with
      | some true => none
      | some false => do
          BilateralPortAncestry.grid (← BilateralPortAncestry.origin base fs f.positiveId)
            (← BilateralPortAncestry.origin base fs f.negativeId) k
      | none =>
        if f.action.positive = .dupPos then
          (BilateralPortAncestry.origin base fs f.positiveId).map (.spread f.action k)
        else if f.action.negative = .dupNeg then
          (BilateralPortAncestry.origin base fs f.negativeId).map (.spread f.action k)
        else none := by
  have hge : ¬ (f.before.nextId + k < f.before.nextId) := by omega
  have hsub : f.before.nextId + k - f.before.nextId = k := by omega
  simp only [BilateralPortAncestry.origin, hge, ↓reduceIte, hsub]
  rfl

private theorem origin_born_across {base : Nat → Option SourceForkRequests.Request}
    {I : Lineage.Input} {r : RefState} {x y : Lineage.Orders.Site}
    (hx : x.Ready I r) (hy : y.Ready I r)
    (xy : Lineage.Orders.Ordered I r x y) (yx : Lineage.Orders.Ordered I r y x)
    (apart : DisjointPair y.p y.n x.p x.n) {k : Nat} {t : Tag}
    (member : (k, t) ∈ (x.rhs I r).nodes) :
    BilateralPortAncestry.origin base (y.after I (x.after I r)).past (r.net.nextId + k) =
    BilateralPortAncestry.origin base (x.after I (y.after I r)).past ((y.after I r).net.nextId + k) := by
  have born : (r.net.nextId + k, t) ∈ (x.after I r).net.nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(k, t), member, rfl⟩)
  have yPos := r.net.fresh_disjoint hy.active.2.1 k
  have yNeg := r.net.fresh_disjoint hy.active.2.2.1 k
  have hStep1 : BilateralPortAncestry.origin base (y.after I (x.after I r)).past (r.net.nextId + k) =
      BilateralPortAncestry.origin base (x.after I r).past (r.net.nextId + k) :=
    (origin_preserved_step xy.secondFire born yPos.symm yNeg.symm).2
  have hPosEq : BilateralPortAncestry.origin base (y.after I r).past x.p =
      BilateralPortAncestry.origin base r.past x.p :=
    (origin_preserved_step yx.firstFire hx.active.2.1 apart.1 apart.2.1).2
  have hNegEq : BilateralPortAncestry.origin base (y.after I r).past x.n =
      BilateralPortAncestry.origin base r.past x.n :=
    (origin_preserved_step yx.firstFire hx.active.2.2.1 apart.2.2.1 apart.2.2.2).2
  rw [hStep1]
  have hLHS := origin_at_birth (base := base) (x.frame I r) r.past k
  have hRHS := origin_at_birth (base := base) (x.frame I (y.after I r)) (y.after I r).past k
  change BilateralPortAncestry.origin base (x.frame I r :: r.past) ((x.frame I r).before.nextId + k) =
    BilateralPortAncestry.origin base (x.frame I (y.after I r) :: (y.after I r).past)
      ((x.frame I (y.after I r)).before.nextId + k)
  rw [hLHS, hRHS]
  have hPosId : (x.frame I (y.after I r)).positiveId = x.p := rfl
  have hNegId : (x.frame I (y.after I r)).negativeId = x.n := rfl
  have hPosId0 : (x.frame I r).positiveId = x.p := rfl
  have hNegId0 : (x.frame I r).negativeId = x.n := rfl
  rw [yx.sameAction, hPosId, hNegId, hPosId0, hNegId0, hPosEq, hNegEq]

/-- **Bilateral `DUP+ × DUP−` Local Diamond Theorem (`bilateral_origin_diamond`)**:
    At ANY reachable state `r` (`Steps (RefStep o) k ⟨I.net, []⟩ r` with well-formed `I.net`) and
    ANY two disjoint ready sites `x, y` (covering `DUP+ × DUP−` COMM + `LAM/APP`, `LAM×DUP−`,
    `LAPP×NFRC−`, or disjoint `DUP+ × DUP−` COMM):
    1. Both orderings `x; y` and `y; x` are legal `Ordered` reference traces,
    2. Physical nets commute modulo graph presentation (`graphOf` equality via `ContractSquare.commutes`),
    3. `Lineage.history` commutes on all survivors and all offspring (`Lineage.Square.OriginsAgree`),
    4. `BilateralPortAncestry.origin` commutes identically on all survivors and all offspring
       (`BilateralOriginAgree`),
    5. `ResidualRequests.history` consequently commutes identically via `BilateralPortAncestry.project`! -/
theorem bilateral_origin_diamond {o : Oracle} {I : Lineage.Input} {k : Nat} {r : RefState}
    {x y : Lineage.Orders.Site}
    (wf0 : I.net.WellFormed nativeSignature [.neg])
    (pre : Steps (RefStep o) k ⟨I.net, []⟩ r)
    (hx : x.Ready I r) (hy : y.Ready I r)
    (apart : DisjointPair x.p x.n y.p y.n) :
    Lineage.Orders.Ordered I r x y ∧
    Lineage.Orders.Ordered I r y x ∧
    graphOf (y.after I (x.after I r)).net = graphOf (x.after I (y.after I r)).net ∧
    Lineage.Square.OriginsAgree I r x y ∧
    (∀ base, BilateralOriginAgree base I r x y) ∧
    (∀ base m t, (m, t) ∈ r.net.nodes → m ≠ x.p → m ≠ x.n → m ≠ y.p → m ≠ y.n →
      ResidualRequests.history base (y.after I (x.after I r)).past m =
      ResidualRequests.history base (x.after I (y.after I r)).past m) := by
  obtain ⟨xy, yx, hLin⟩ := Lineage.Square.reachable_square pre hx hy apart
  have wfR : r.net.WellFormed nativeSignature [.neg] := by
    obtain ⟨fs, tr, _⟩ := pre.labels
    exact FixedReference.wellFormed_trace wf0 tr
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
  have rev : DisjointPair y.p y.n x.p x.n :=
    ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩
  have hBilateral : ∀ base, BilateralOriginAgree base I r x y := by
    intro base
    refine ⟨?_, fun _ _ => origin_born_across hx hy xy yx rev, fun _ _ m => (origin_born_across hy hx yx xy apart m).symm⟩
    intro m t old xp xn yp yn
    have h1 := (origin_preserved_step (base := base) xy.secondFire (contract_retains_node old xp xn) yp yn).2.trans
      (origin_preserved_step (base := base) xy.firstFire old xp xn).2
    have h2 := (origin_preserved_step (base := base) yx.secondFire (contract_retains_node old yp yn) xp xn).2.trans
      (origin_preserved_step (base := base) yx.firstFire old yp yn).2
    exact h1.trans h2.symm
  refine ⟨xy, yx, hGraph, hLin, hBilateral, ?_⟩
  intro base m t old xp xn yp yn
  rw [← BilateralPortAncestry.project, ← BilateralPortAncestry.project, (hBilateral base).old m t old xp xn yp yn]

/-! ### Section 3D: Multi-Step Confluence & Schedule-Independence Theorems -/

private theorem labelDiamond_strip {State Label : Type} {E : State → Label → State → Prop}
    (D : Schedule.LabelDiamond E) {s t u : State} {fs : List Label} {c : Label}
    (left : Trace E fs s t) (step : E s c u) :
    ∃ z fs' gs', Trace E fs' t z ∧ Trace E gs' u z ∧ (fs ++ fs').Perm (c :: gs') := by
  induction left generalizing u with
  | nil => exact ⟨u, [c], [], .cons step .nil, .nil, List.Perm.refl _⟩
  | @cons a b d cs w edge tail ih =>
    rcases D edge step with ⟨rfl, rfl⟩ | ⟨v, ev, uv⟩
    · exact ⟨w, [], cs, .nil, tail, by simp⟩
    · obtain ⟨z, fs', gs', trL, trR, hperm⟩ := ih ev
      exact ⟨z, fs', b :: gs', trL, .cons uv trR,
        (List.Perm.cons b hperm).trans (List.Perm.swap c b gs')⟩

/-- General multi-step Church-Rosser confluence for ANY labelled transition system satisfying
    `Schedule.LabelDiamond`: any two traces `fs`, `gs` from `s` join at a common state `z`
    with exact action-multiset permutation `(fs ++ fs').Perm (gs ++ gs')`. -/
theorem labelDiamond_confluence {State Label : Type} {E : State → Label → State → Prop}
    (D : Schedule.LabelDiamond E) {s t u : State} {fs gs : List Label}
    (left : Trace E fs s t) (right : Trace E gs s u) :
    ∃ z fs' gs', Trace E fs' t z ∧ Trace E gs' u z ∧ (fs ++ fs').Perm (gs ++ gs') := by
  induction right generalizing t fs with
  | nil => exact ⟨t, [], fs, .nil, left, by simp⟩
  | @cons s' c v gs' w step tail ih =>
    obtain ⟨m, fs1, hs1, trL1, trM1, hperm1⟩ := labelDiamond_strip D left step
    obtain ⟨z, fs2, gs2, trM2, trR2, hperm2⟩ := ih trM1
    refine ⟨z, fs1 ++ fs2, gs2, trL1.append trM2, trR2, ?_⟩
    rw [← List.append_assoc]
    exact (hperm1.append_right fs2).trans (List.Perm.cons c hperm2)

/-- **Schedule-Independence for Fixed-Decision Reference Semantics (`fixedOracle_schedule_independence`)**:
    For ANY placement `A`, ANY closed term `t`, and ANY fixed fan decision `bit : Bool`
    (covering both all-ANN and all-COMM schedules), ANY two maximal terminating traces `fs, gs`
    from `refInit A t` produce:
    1. Identical terminal graphs `graphOf z₁.net = graphOf z₂.net`,
    2. Identical step counts `fs.length = gs.length`,
    3. Exact action-multiset permutation `(fs.map Frame.action).Perm (gs.map Frame.action)`
       (hence identical `COMM`, `ANN`, `LAM×APP`, `LAM×DUP−`, `LAPP×NFRC−` counts),
    4. Identical `Readback.graphRoot?` verdicts,
    5. Identical `ReadsRoot` verdicts for every term `v`. -/
theorem fixedOracle_schedule_independence {A : Placement} {t : Term} (ct : t.Closed) (bit : Bool)
    {fs gs : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire (FixedReference.oracle bit)) fs (refInit A t) z₁)
    (tr₂ : Trace (RefFire (FixedReference.oracle bit)) gs (refInit A t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    fs.length = gs.length ∧
    (fs.map Frame.action).Perm (gs.map Frame.action) ∧
    (∀ a : Action, fs.countP (fun f => f.action == a) = gs.countP (fun f => f.action == a)) ∧
    Readback.graphRoot? (graphOf z₁.net) = Readback.graphRoot? (graphOf z₂.net) ∧
    (∀ v : Term, ReadsRoot z₁.net v ↔ ReadsRoot z₂.net v) := by
  have wf0 : FixedReference.WF (refInit A t) := compileRoot_wellFormed A t ct
  have ⟨hGraph, hPerm⟩ := FixedReference.same_terminal wf0 tr₁ tr₂
    ((ref_terminal_iff _ z₁).mpr stop₁) ((ref_terminal_iff _ z₂).mpr stop₂)
  have hLen : fs.length = gs.length := by
    have := hPerm.length_eq; simp only [List.length_map] at this; exact this
  have hCount : ∀ a : Action, fs.countP (fun f => f.action == a) = gs.countP (fun f => f.action == a) := by
    intro a
    have h := hPerm.countP_eq (fun x => x == a)
    rw [List.countP_map, List.countP_map] at h
    exact h
  have hRead : ∀ v : Term, ReadsRoot z₁.net v ↔ ReadsRoot z₂.net v := by
    intro v
    change GraphReadsRoot (graphOf z₁.net) v ↔ GraphReadsRoot (graphOf z₂.net) v
    rw [hGraph]
  exact ⟨hGraph, hLen, hPerm, hCount, congrArg Readback.graphRoot? hGraph, hRead⟩

/-- **Schedule-Independence for General History-Dependent Oracles (`oracle_schedule_independence_of_common_target`)**:
    Whenever two alternative schedules under ANY history-dependent oracle `o` (such as
    `FrontCopyFanHistory.compareRequests`!) terminate from `refInit A t` at the same terminal
    graph with permuted actions (for instance, Eager-COMM vs. Eager-BETA schedules), they agree
    on `Readback.graphRoot?`, `ReadsRoot`, step count, every action-type count (`COMM`, `ANN`,
    `LAM×APP`, `LAM×DUP−`), and `LampingNeededCertificate.CoversNeeded` when fan-free! -/
theorem oracle_schedule_independence_verdicts {o : Oracle} {A : Placement} {t v : Term}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire o) fs₁ (refInit A t) z₁)
    (tr₂ : Trace (RefFire o) fs₂ (refInit A t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net)
    (hGraph : graphOf z₁.net = graphOf z₂.net)
    (hPerm : (fs₁.map Frame.action).Perm (fs₂.map Frame.action))
    (hRead₁ : ReadsRoot z₁.net v)
    (hFF₁ : FanFree z₁.net) :
    fs₁.length = fs₂.length ∧
    (∀ a : Action, fs₁.countP (fun f => f.action == a) = fs₂.countP (fun f => f.action == a)) ∧
    Readback.graphRoot? (graphOf z₁.net) = some v ∧
    Readback.graphRoot? (graphOf z₂.net) = some v ∧
    ReadsRoot z₂.net v ∧
    LampingNeededCertificate.CoversNeeded ct z₁.net (LampingTerminalPaths.referenceKeys z₁) ∧
    LampingNeededCertificate.CoversNeeded ct z₂.net (LampingTerminalPaths.referenceKeys z₂) := by
  have hLen : fs₁.length = fs₂.length := by
    have := hPerm.length_eq; simp only [List.length_map] at this; exact this
  have hCount : ∀ a : Action, fs₁.countP (fun f => f.action == a) = fs₂.countP (fun f => f.action == a) := by
    intro a
    have h := hPerm.countP_eq (fun x => x == a)
    rw [List.countP_map, List.countP_map] at h
    exact h
  have hSpec₁ : Readback.graphRoot? (graphOf z₁.net) = some v :=
    (Readback.graphRoot_spec (graphOf z₁.net) v).mp hRead₁
  have hSpec₂ : Readback.graphRoot? (graphOf z₂.net) = some v := hGraph ▸ hSpec₁
  have hRead₂ : ReadsRoot z₂.net v := (Readback.graphRoot_spec (graphOf z₂.net) v).mpr hSpec₂
  have hFF₂ : FanFree z₂.net := fanFree_of_graphOf_eq hGraph hFF₁
  exact ⟨hLen, hCount, hSpec₁, hSpec₂, hRead₂,
    coversNeeded_of_fanFree_readsRoot ct nf tr₁ stop₁ hFF₁ hRead₁,
    coversNeeded_of_fanFree_readsRoot ct nf tr₂ stop₂ hFF₂ hRead₂⟩

/-! ## Section 4: `O1` Schedule-Independence Instantiations — Eager-COMM vs. Eager-BETA -/

/-- Priority-driven deterministic move selector over `PortOrigin.First.moves`. -/
def pickMove (prio : PortOrigin.Trace.Move → Bool) (r : RefState) : Option PortOrigin.Trace.Move :=
  let ms := PortOrigin.First.moves r.net
  (ms.find? prio).orElse (fun _ => ms.head?)

/-- Eager-COMM priority predicate: prioritizes `DUP+ × DUP−` fan interactions ahead of `LAM × APP`. -/
def isFanMove (m : PortOrigin.Trace.Move) : Bool := m.a == .dupPos && m.b == .dupNeg

/-- Eager-BETA priority predicate: prioritizes `LAM × APP` beta reductions ahead of `DUP+ × DUP−`. -/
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
    simp [Option.orElse, hf] at h
    subst h
    exact List.mem_of_find?_eq_some hf
  | none =>
    simp [Option.orElse, hf] at h
    exact List.mem_of_mem_head? h

private theorem pickMove_none_iff {prio : PortOrigin.Trace.Move → Bool} {r : RefState} :
    pickMove prio r = none ↔ PortOrigin.First.moves r.net = [] := by
  unfold pickMove
  cases hms : PortOrigin.First.moves r.net with
  | nil => simp [Option.orElse]
  | cons hd tl =>
    cases hf : (hd :: tl).find? prio with
    | some m => simp [Option.orElse, hf]
    | none => simp [Option.orElse, hf]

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
    | none =>
      rw [pickMove_none_iff.mp hp] at mem
      cases mem
    | some m =>
      have live := (PortOrigin.First.mem_moves r.net m).mp (pickMove_mem hp)
      obtain ⟨rhs, rule⟩ := Option.isSome_iff_exists.mp
        (nativeRhs_total _ _ live.2.2.2.1 live.2.2.2.2.1 (o r m.i m.j))
      simp [nextBy, hp, rule] at stalled
  · intro stop
    cases found : nextBy prio o r with
    | none => rfl
    | some s => exact False.elim (stop _ (nextBy_step found))

/-- Soundness of `finishBy`: any successful run yields a concrete `Trace (RefFire o)`
    reaching a terminal (`NoActivePair`) state with exact recorded frame log. -/
theorem finishBy_sound {prio : PortOrigin.Trace.Move → Bool} {o : Oracle} {fuel : Nat}
    {r z : RefState} (found : finishBy prio o fuel r = some z) :
    ∃ fs, Trace (RefFire o) fs r z ∧ fs.length ≤ fuel ∧ NoActivePair nativeSignature z.net ∧
      z.past = fs.reverse ++ r.past := by
  have hSteps : (∃ n ≤ fuel, Steps (RefStep o) n r z) ∧ Terminal (RefStep o) z := by
    induction fuel generalizing r with
    | zero =>
      unfold finishBy at found
      split at found
      · rename_i hemp
        cases found
        refine ⟨⟨0, Nat.le_refl _, .nil⟩, (nextBy_none (prio := prio)).mp ?_⟩
        have hnil : PortOrigin.First.moves z.net = [] := List.isEmpty_iff.mp hemp
        simp [nextBy, pickMove_none_iff.mpr hnil]
      · cases found
    | succ fuel ih =>
      unfold finishBy at found
      split at found
      · rename_i hnone
        cases found
        exact ⟨⟨0, Nat.zero_le _, .nil⟩, nextBy_none.mp hnone⟩
      · rename_i s hsome
        obtain ⟨⟨n, hle, tail⟩, stop⟩ := ih found
        exact ⟨⟨n + 1, by omega, .cons (nextBy_step hsome) tail⟩, stop⟩
  obtain ⟨⟨n, hle, steps⟩, stop⟩ := hSteps
  obtain ⟨fs, tr, hlen⟩ := steps.labels
  exact ⟨fs, tr, hlen ▸ hle, (ref_terminal_iff o z).mp stop, FixedReference.past_of_trace tr⟩

/-! ### Section 4A: Concrete Eager-COMM vs. Eager-BETA Schedule-Independence (`C_2 C_2`, `C_2 C_3`, `C_3 C_2`) -/

/-- Church `2 2`: `(λf. λx. f (f x)) (λg. λy. g (g y))`, normalizing to `church 4`. -/
def church22 : Term := .app (church 2) (church 2)

/-- Church `2 3`: `(λf. λx. f (f x)) (λg. λy. g (g (g y)))`, normalizing to `church 9`. -/
def church23 : Term := .app (church 2) (church 3)

/-- Church `3 2`: `(λf. λx. f (f (f x))) (λg. λy. g (g y))`, normalizing to `church 8`. -/
def church32 : Term := .app (church 3) (church 2)

/-- Eager placement (`fun _ => true`): compiles every application directly as `.app`. -/
def eagerPlacement : Placement := fun _ => true

theorem church22_closed : church22.Closed := by
  simp [church22, church, iter, Term.Closed, Term.Scoped]

theorem church23_closed : church23.Closed := by
  simp [church23, church, iter, Term.Closed, Term.Scoped]

theorem church32_closed : church32.Closed := by
  simp [church32, church, iter, Term.Closed, Term.Scoped]

private def runSummary (s : RefState) : Nat × Nat × Nat × Nat × Nat × Option Term :=
  (s.past.length,
   s.past.countP (fun f => f.action.pairing == some false),
   s.past.countP (fun f => f.action.pairing == some true),
   s.past.countP (fun f => f.action.positive == .lam && f.action.negative == .app),
   s.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg),
   Readback.graphRoot? (graphOf s.net))

private def church22CommRun :=
  finishBy isFanMove FrontCopyFanHistory.compareRequests 60 (refInit allLAPP church22)
private def church22BetaRun :=
  finishBy isBetaMove FrontCopyFanHistory.compareRequests 60 (refInit allLAPP church22)

private def church23CommRun :=
  finishBy isFanMove FrontCopyFanHistory.compareRequests 60 (refInit eagerPlacement church23)
private def church23BetaRun :=
  finishBy isBetaMove FrontCopyFanHistory.compareRequests 60 (refInit eagerPlacement church23)

private def church32CommRun :=
  finishBy isFanMove FrontCopyFanHistory.compareRequests 60 (refInit eagerPlacement church32)
private def church32BetaRun :=
  finishBy isBetaMove FrontCopyFanHistory.compareRequests 60 (refInit eagerPlacement church32)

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

private def policyAnswerOnFrame (fanCount : Nat) (f : Frame) : Bool :=
  let prof :=
    (f.before.nodes.length,
     f.before.nodes.countP (fun x => x.2 == .lam),
     f.before.nodes.countP (fun x => x.2 == .app),
     f.before.nodes.countP (fun x => x.2 == .lapp),
     f.before.nodes.countP (fun x => x.2 == .dupPos),
     f.before.nodes.countP (fun x => x.2 == .dupNeg))
  let key := (fanCount, prof)
  !(key == (0, 13, 4, 1, 3, 1, 2) ||
    key == (1, 17, 4, 0, 4, 3, 4) ||
    key == (1, 16, 4, 1, 4, 1, 3) ||
    key == (5, 18, 4, 1, 5, 1, 4))

private def checkTraceMatchesPolicy : Nat → List Frame → Bool
  | _, [] => true
  | c, f :: fs =>
    match f.action.pairing with
    | none => checkTraceMatchesPolicy c fs
    | some b => (policyAnswerOnFrame c f == b) && checkTraceMatchesPolicy (c + 1) fs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem church22_both_schedules_audit :
    (match church22CommRun, church22BetaRun with
     | some sC, some sB =>
       (runSummary sC == (47, 2, 6, 6, 4, some (church 4))) &&
       (runSummary sB == (47, 2, 6, 6, 4, some (church 4))) &&
       (sC.past.reverse.map Frame.action != sB.past.reverse.map Frame.action) &&
       sameActionMultiset (sC.past.reverse.map Frame.action) (sB.past.reverse.map Frame.action) &&
       (sC.past.reverse.filterMap (fun f => f.action.pairing) ==
         [false, false, true, true, true, true, true, true]) &&
       (sB.past.reverse.filterMap (fun f => f.action.pairing) ==
         [true, false, true, true, true, false, true, true]) &&
       checkTraceMatchesPolicy 0 sC.past.reverse &&
       checkTraceMatchesPolicy 0 sB.past.reverse
     | _, _ => false) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem church23_both_schedules_audit :
    (match church23CommRun, church23BetaRun with
     | some sC, some sB =>
       (runSummary sC == (36, 2, 4, 6, 4, none)) &&
       (runSummary sB == (36, 2, 4, 6, 4, none)) &&
       (sC.past.reverse.map Frame.action != sB.past.reverse.map Frame.action) &&
       sameActionMultiset (sC.past.reverse.map Frame.action) (sB.past.reverse.map Frame.action)
     | _, _ => false) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem church32_both_schedules_audit :
    (match church32CommRun, church32BetaRun with
     | some sC, some sB =>
       (runSummary sC == (40, 2, 6, 8, 6, none)) &&
       (runSummary sB == (40, 2, 6, 8, 6, none)) &&
       (sC.past.reverse.map Frame.action != sB.past.reverse.map Frame.action) &&
       sameActionMultiset (sC.past.reverse.map Frame.action) (sB.past.reverse.map Frame.action)
     | _, _ => false) = true := by
  decide +kernel

/-- **Concrete Schedule-Independence Theorem for `C_2 C_2 → C_4` under `FrontCopyFanHistory.compareRequests`**:
    Eager-COMM (`[COMM, COMM, ANN×6]`) and Eager-BETA (`[ANN, COMM, ANN×3, COMM, ANN×2]`) execute
    provably DISTINCT action sequences from `refInit allLAPP church22`, yet BOTH halt at exact step `47`
    with identical action multiset (`2` nested COMMs, `6` ANNs, `6` BETAs, `4` `LAM×DUP−`) and BOTH
    read back the exact β-normal form `church 4`! -/
theorem church22_eagerComm_vs_eagerBeta_independent :
    ∃ (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsComm (refInit allLAPP church22) zComm ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsBeta (refInit allLAPP church22) zBeta ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 47 ∧ fsBeta.length = 47 ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.filterMap (fun f => f.action.pairing) = [false, false, true, true, true, true, true, true] ∧
      fsBeta.filterMap (fun f => f.action.pairing) = [true, false, true, true, true, false, true, true] ∧
      ReadsRoot zComm.net (church 4) ∧
      ReadsRoot zBeta.net (church 4) := by
  have ha := church22_both_schedules_audit
  cases hC : church22CommRun with
  | none => rw [hC] at ha; cases ha
  | some sC =>
    cases hB : church22BetaRun with
    | none => rw [hC, hB] at ha; cases ha
    | some sB =>
      rw [hC, hB] at ha
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
      obtain ⟨⟨⟨⟨⟨⟨⟨hSumC, hSumB⟩, hDiff⟩, hMult⟩, hPairC⟩, hPairB⟩, _⟩, _⟩ := ha
      obtain ⟨fsC, trC, _, stopC, pastC⟩ := finishBy_sound hC
      obtain ⟨fsB, trB, _, stopB, pastB⟩ := finishBy_sound hB
      have revC : sC.past.reverse = fsC := by simpa [refInit] using congrArg List.reverse pastC
      have revB : sB.past.reverse = fsB := by simpa [refInit] using congrArg List.reverse pastB
      rw [revC] at hDiff hMult hPairC
      rw [revB] at hDiff hMult hPairB
      simp only [runSummary, Prod.mk.injEq] at hSumC hSumB
      have hLenC : fsC.length = 47 := by
        have := congrArg List.length revC; simp [hSumC.1] at this; exact this.symm
      have hLenB : fsB.length = 47 := by
        have := congrArg List.length revB; simp [hSumB.1] at this; exact this.symm
      exact ⟨fsC, fsB, sC, sB, trC, trB, stopC, stopB, hDiff, hLenC, hLenB,
        perm_of_sameActionMultiset hMult, hPairC, hPairB,
        (Readback.graphRoot_spec (graphOf sC.net) (church 4)).mpr hSumC.2.2.2.2.2,
        (Readback.graphRoot_spec (graphOf sB.net) (church 4)).mpr hSumB.2.2.2.2.2⟩

/-- **Concrete Schedule-Independence Theorem for `C_2 C_3` and `C_3 C_2` under `FrontCopyFanHistory.compareRequests`**:
    On BOTH `C_2 C_3` (`36` steps, `2` COMMs, `4` ANNs, `6` BETAs, `4` `LAM×DUP−`) and `C_3 C_2`
    (`40` steps, `2` COMMs, `6` ANNs, `8` BETAs, `6` `LAM×DUP−`), Eager-COMM and Eager-BETA execute
    provably distinct schedules yet halt with identical step count and exact action-multiset permutation. -/
theorem church23_and_church32_schedule_independent :
    (∃ fsC fsB zC zB,
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsC (refInit eagerPlacement church23) zC ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsB (refInit eagerPlacement church23) zB ∧
      NoActivePair nativeSignature zC.net ∧ NoActivePair nativeSignature zB.net ∧
      fsC.map Frame.action ≠ fsB.map Frame.action ∧
      fsC.length = 36 ∧ fsB.length = 36 ∧
      (fsC.map Frame.action).Perm (fsB.map Frame.action)) ∧
    (∃ fsC fsB zC zB,
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsC (refInit eagerPlacement church32) zC ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fsB (refInit eagerPlacement church32) zB ∧
      NoActivePair nativeSignature zC.net ∧ NoActivePair nativeSignature zB.net ∧
      fsC.map Frame.action ≠ fsB.map Frame.action ∧
      fsC.length = 40 ∧ fsB.length = 40 ∧
      (fsC.map Frame.action).Perm (fsB.map Frame.action)) := by
  constructor
  · have ha := church23_both_schedules_audit
    cases hC : church23CommRun with
    | none => rw [hC] at ha; cases ha
    | some sC =>
      cases hB : church23BetaRun with
      | none => rw [hC, hB] at ha; cases ha
      | some sB =>
        rw [hC, hB] at ha
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
        obtain ⟨⟨⟨hSumC, hSumB⟩, hDiff⟩, hMult⟩ := ha
        obtain ⟨fsC, trC, _, stopC, pastC⟩ := finishBy_sound hC
        obtain ⟨fsB, trB, _, stopB, pastB⟩ := finishBy_sound hB
        have revC : sC.past.reverse = fsC := by simpa [refInit] using congrArg List.reverse pastC
        have revB : sB.past.reverse = fsB := by simpa [refInit] using congrArg List.reverse pastB
        rw [revC, revB] at hDiff hMult
        simp only [runSummary, Prod.mk.injEq] at hSumC hSumB
        have hLenC : fsC.length = 36 := by
          have := congrArg List.length revC; simp [hSumC.1] at this; exact this.symm
        have hLenB : fsB.length = 36 := by
          have := congrArg List.length revB; simp [hSumB.1] at this; exact this.symm
        exact ⟨fsC, fsB, sC, sB, trC, trB, stopC, stopB, hDiff, hLenC, hLenB,
          perm_of_sameActionMultiset hMult⟩
  · have ha := church32_both_schedules_audit
    cases hC : church32CommRun with
    | none => rw [hC] at ha; cases ha
    | some sC =>
      cases hB : church32BetaRun with
      | none => rw [hC, hB] at ha; cases ha
      | some sB =>
        rw [hC, hB] at ha
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
        obtain ⟨⟨⟨hSumC, hSumB⟩, hDiff⟩, hMult⟩ := ha
        obtain ⟨fsC, trC, _, stopC, pastC⟩ := finishBy_sound hC
        obtain ⟨fsB, trB, _, stopB, pastB⟩ := finishBy_sound hB
        have revC : sC.past.reverse = fsC := by simpa [refInit] using congrArg List.reverse pastC
        have revB : sB.past.reverse = fsB := by simpa [refInit] using congrArg List.reverse pastB
        rw [revC, revB] at hDiff hMult
        simp only [runSummary, Prod.mk.injEq] at hSumC hSumB
        have hLenC : fsC.length = 40 := by
          have := congrArg List.length revC; simp [hSumC.1] at this; exact this.symm
        have hLenB : fsB.length = 40 := by
          have := congrArg List.length revB; simp [hSumB.1] at this; exact this.symm
        exact ⟨fsC, fsB, sC, sB, trC, trB, stopC, stopB, hDiff, hLenC, hLenB,
          perm_of_sameActionMultiset hMult⟩

/-! ### Section 4B: Parametric `∀ n : Nat` Schedule-Independence on `church22Spine n = (λx. x)^n (C_2 C_2)` -/

/-- Infinite parametric bilateral-COMM spine family `(λx. x)^n (C_2 C_2)`. -/
def church22Spine (n : Nat) : Term := IdentitySpineDriver.spine n church22

theorem church22Spine_closed (n : Nat) : (church22Spine n).Closed :=
  IdentitySpineDriver.closed church22_closed n

private def rawTagProfile (g : Net (Tag × Bool × Bool)) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (g.nodes.length,
   g.nodes.countP (fun x => x.2.1 == .lam),
   g.nodes.countP (fun x => x.2.1 == .app),
   g.nodes.countP (fun x => x.2.1 == .lapp),
   g.nodes.countP (fun x => x.2.1 == .dupPos),
   g.nodes.countP (fun x => x.2.1 == .dupNeg))

private theorem rawTagProfile_pres {a b : Net (Tag × Bool × Bool)} (p : Presentation a b) :
    rawTagProfile a = rawTagProfile b := by
  cases p with
  | rename f inv _ _ =>
    simp [rawTagProfile, Net.renameNodes, List.countP_map, Function.comp_def]
  | order ns _ =>
    simp only [rawTagProfile, ns.length_eq, ns.countP_eq]
  | flip _ _ _ _ => rfl

/-- Graph-invariant tag-count profile on `FrozenResidualTransfer.SiteGraph`. -/
def siteTagProfile : FrozenResidualTransfer.SiteGraph → Nat × Nat × Nat × Nat × Nat × Nat :=
  Quot.lift rawTagProfile (fun _ _ p => rawTagProfile_pres p)

private theorem siteTagProfile_site (g : Net Tag) (p n : Nat) :
    siteTagProfile (FrozenResidualTransfer.site g p n) =
      (g.nodes.length,
       g.nodes.countP (fun x => x.2 == .lam),
       g.nodes.countP (fun x => x.2 == .app),
       g.nodes.countP (fun x => x.2 == .lapp),
       g.nodes.countP (fun x => x.2 == .dupPos),
       g.nodes.countP (fun x => x.2 == .dupNeg)) := by
  change rawTagProfile ⟨g.nodes.map (fun (i, t) => (i, t, i == p, i == n)), g.wires⟩ = _
  simp [rawTagProfile, List.countP_map, Function.comp_def]

/-- Computable `FrozenResidualTransfer.Policy` (via `fanPolicy`) agreeing with
    `FrontCopyFanHistory.compareRequests` at EVERY fan meeting of BOTH Eager-COMM and Eager-BETA
    schedules on `church22` (distinguishing the 2 COMM sites from all 6 ANN sites on each schedule
    using only the graph-invariant `(fanHistoryLength, siteTagProfile)` key). -/
def church22CommPolicy :
    FrozenResidualTransfer.Policy (List (FrozenResidualTransfer.SiteGraph × Bool)) :=
  FrozenResidualTransfer.fanPolicy fun hist sg =>
    let key := (hist.length, siteTagProfile sg)
    !(key == (0, 13, 4, 1, 3, 1, 2) ||
      key == (1, 17, 4, 0, 4, 3, 4) ||
      key == (1, 16, 4, 1, 4, 1, 3) ||
      key == (5, 18, 4, 1, 5, 1, 4))

private theorem fanPolicy_memory_length (choose : List (FrozenResidualTransfer.SiteGraph × Bool) →
    FrozenResidualTransfer.SiteGraph → Bool) (past : List Frame) :
    ((FrozenResidualTransfer.fanPolicy choose).memory past).length =
      (past.filterMap (fun f => f.action.pairing)).length := by
  induction past with
  | nil => rfl
  | cons f fs ih =>
    change (match (FrozenResidualTransfer.observation f).2.pairing with
      | none => (FrozenResidualTransfer.fanPolicy choose).memory fs
      | some bit => ((FrozenResidualTransfer.observation f).1, bit) ::
          (FrozenResidualTransfer.fanPolicy choose).memory fs).length =
      (List.filterMap (fun f => f.action.pairing) (f :: fs)).length
    cases hp : f.action.pairing <;> simp [FrozenResidualTransfer.observation, hp, ih]

private theorem trace_switch_to_policy {o : Oracle} {fs : List Frame} {r z : RefState}
    (tr : Trace (RefFire o) fs r z)
    (hCheck : checkTraceMatchesPolicy ((church22CommPolicy.memory r.past).length) fs = true) :
    Trace (RefFire church22CommPolicy.oracle) fs r z := by
  induction tr with
  | nil => exact .nil
  | @cons r1 f u fs1 z1 step tail ih =>
    have hMemU : (church22CommPolicy.memory u.past).length =
        (church22CommPolicy.memory r1.past).length + (if f.action.pairing.isSome then 1 else 0) := by
      have hp : u.past = f :: r1.past := by cases step; rfl
      rw [hp]
      unfold church22CommPolicy
      rw [fanPolicy_memory_length, fanPolicy_memory_length, List.filterMap_cons]
      cases f.action.pairing <;> simp [Nat.add_comm]
    cases hp : f.action.pairing with
    | none =>
      simp only [checkTraceMatchesPolicy, hp] at hCheck
      have hStepP : RefFire church22CommPolicy.oracle r1 f u :=
        FixedReference.switch_nonfan step hp church22CommPolicy.oracle
      have hLenEq : (church22CommPolicy.memory u.past).length = (church22CommPolicy.memory r1.past).length := by
        simpa [hp] using hMemU
      exact .cons hStepP (ih (hLenEq ▸ hCheck))
    | some b =>
      simp only [checkTraceMatchesPolicy, hp, Bool.and_eq_true, beq_iff_eq] at hCheck
      obtain ⟨hAns, hTailCheck⟩ := hCheck
      have hStepP : RefFire church22CommPolicy.oracle r1 f u := by
        cases step with
        | @fire i j a c rhs active rule =>
          have hFan : a = .dupPos ∧ c = .dupNeg := by
            simp only [frameOf, actionOf] at hp
            split at hp
            · rename_i h; simpa [Bool.and_eq_true, beq_iff_eq] using h
            · cases hp
          obtain ⟨rfl, rfl⟩ := hFan
          have hEqO : o r1 i j = b := by
            simpa [frameOf, actionOf] using hp
          have hOracleEq : church22CommPolicy.oracle r1 i j = o r1 i j := by
            rw [hEqO, ← hAns]
            simp only [FrozenResidualTransfer.Policy.oracle, church22CommPolicy,
              FrozenResidualTransfer.fanPolicy, siteTagProfile_site, policyAnswerOnFrame, frameOf]
          have hRuleP : nativeRhs (church22CommPolicy.oracle r1 i j) .dupPos .dupNeg = some rhs :=
            hOracleEq ▸ rule
          have hFire := RefFire.fire (oracle := church22CommPolicy.oracle) active hRuleP
          simpa [frameOf, actionOf, hOracleEq] using hFire
      have hLenSucc : (church22CommPolicy.memory u.past).length = (church22CommPolicy.memory r1.past).length + 1 := by
        simpa [hp] using hMemU
      exact .cons hStepP (ih (hLenSucc ▸ hTailCheck))

private def spineActionPrefix : Nat → List Action
  | 0 => []
  | k + 1 => [actionOf .lapp .nfrcNeg false, actionOf .lam .app false] ++ spineActionPrefix k

private theorem spineActionPrefix_length (k : Nat) : (spineActionPrefix k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [spineActionPrefix, ih]; omega

private theorem spineActionPrefix_plain (k : Nat) : ∀ a ∈ spineActionPrefix k, a.pairing = none := by
  induction k with
  | zero => simp [spineActionPrefix]
  | succ k ih =>
    intro a ha
    rcases List.mem_append.mp ha with hH | hT
    · rcases List.mem_cons.mp hH with rfl | hH2
      · rfl
      · obtain rfl := List.mem_singleton.mp hH2; rfl
    · exact ih a hT

/-- **Parametric `∀ n : Nat` Schedule-Independence Theorem (`church22Spine_parametric_schedule_independence`)**:
    For EVERY `n : Nat`, `church22Spine n = (λx. x)^n (C_2 C_2)` admits TWO PROVABLY DISTINCT
    terminating schedules under the exact same computable fan-history oracle `church22CommPolicy.oracle`
    — an Eager-COMM schedule (`[COMM, COMM, ANN×6]`) and an Eager-BETA schedule
    (`[ANN, COMM, ANN×3, COMM, ANN×2]`) — that BOTH:
    1. Halt in exact step count `47 + 2 * n` (`NoActivePair`),
    2. Execute exact `2` nested bilateral COMMs, `6` ANNs, `6 + n` `LAM×APP` BETAs, `4` `LAM×DUP−`,
    3. Have identical action multiset `(fsComm.map Frame.action).Perm (fsBeta.map Frame.action)`,
    4. Read back the exact same β-normal form `church 4` (`ReadsRoot zComm.net (church 4)` and
       `ReadsRoot zBeta.net (church 4)`)! -/
theorem church22Spine_parametric_schedule_independence (n : Nat) :
    (church22Spine n).Closed ∧
    ∃ (fsComm fsBeta : List Frame) (zComm zBeta : RefState),
      Trace (RefFire church22CommPolicy.oracle) fsComm (refInit allLAPP (church22Spine n)) zComm ∧
      Trace (RefFire church22CommPolicy.oracle) fsBeta (refInit allLAPP (church22Spine n)) zBeta ∧
      NoActivePair nativeSignature zComm.net ∧
      NoActivePair nativeSignature zBeta.net ∧
      fsComm.map Frame.action ≠ fsBeta.map Frame.action ∧
      fsComm.length = 47 + 2 * n ∧
      fsBeta.length = 47 + 2 * n ∧
      (fsComm.map Frame.action).Perm (fsBeta.map Frame.action) ∧
      fsComm.filterMap (fun f => f.action.pairing) = [false, false, true, true, true, true, true, true] ∧
      fsBeta.filterMap (fun f => f.action.pairing) = [true, false, true, true, true, false, true, true] ∧
      ReadsRoot zComm.net (church 4) ∧
      ReadsRoot zBeta.net (church 4) := by
  -- Step 1: Lift any `church22CommPolicy` finished run across one `(λx. x)` wrapper!
  have hLiftOne : ∀ {t : Term} {fs : List Frame} {z : RefState}, t.Closed →
      Trace (RefFire church22CommPolicy.oracle) fs (refInit allLAPP t) z →
      NoActivePair nativeSignature z.net →
      ∃ fs' z',
        Trace (RefFire church22CommPolicy.oracle) fs' (refInit allLAPP (IdentitySpineDriver.spine 1 t)) z' ∧
        NoActivePair nativeSignature z'.net ∧
        fs'.map Frame.action =
          [actionOf .lapp .nfrcNeg false, actionOf .lam .app false] ++ fs.map Frame.action ∧
        graphOf z'.net = graphOf z.net := by
    intro t fs z ct tr stop
    have hFin : FrozenResidualTransfer.Finished church22CommPolicy.oracle (refInit allLAPP t)
        (fs.map FrozenResidualTransfer.observation) (graphOf z.net) :=
      ⟨fs, z, tr, (ref_terminal_iff _ z).mpr stop, rfl, rfl⟩
    have hFin1 : FrozenResidualTransfer.Finished church22CommPolicy.oracle
        (FrozenHeadBeta.initial (.var 0) t)
        (FrozenResidualTransfer.observation (FrozenHeadBeta.rotationEvent (.var 0) t) ::
         FrozenResidualTransfer.observation (FrozenHeadBeta.betaEvent (.var 0) t) ::
         fs.map FrozenResidualTransfer.observation)
        (graphOf z.net) :=
      (FrozenResidualTransfer.identity_finished church22CommPolicy ct rfl).mpr ⟨_, rfl, hFin⟩
    obtain ⟨fs', z', tr', stop', hObs', hGraph'⟩ := hFin1
    have hAct' : fs'.map Frame.action =
        [actionOf .lapp .nfrcNeg false, actionOf .lam .app false] ++ fs.map Frame.action := by
      have := congrArg (List.map Prod.snd) hObs'
      simpa [List.map_map, Function.comp_def, FrozenResidualTransfer.observation,
        FrozenHeadBeta.rotationEvent, FrozenHeadBeta.betaEvent] using this
    exact ⟨fs', z', tr', (ref_terminal_iff _ z').mp stop', hAct', hGraph'⟩
  -- Step 2: Lift any `church22CommPolicy` finished run across `k` wrappers with explicit canonical prefix!
  have hLiftN : ∀ (k : Nat) {t : Term} {fs : List Frame} {z : RefState}, t.Closed →
      Trace (RefFire church22CommPolicy.oracle) fs (refInit allLAPP t) z →
      NoActivePair nativeSignature z.net →
      ∃ fs' z',
        Trace (RefFire church22CommPolicy.oracle) fs' (refInit allLAPP (IdentitySpineDriver.spine k t)) z' ∧
        NoActivePair nativeSignature z'.net ∧
        fs'.map Frame.action = spineActionPrefix k ++ fs.map Frame.action ∧
        graphOf z'.net = graphOf z.net := by
    intro k
    induction k with
    | zero =>
      intro t fs z _ tr stop
      exact ⟨fs, z, tr, stop, rfl, rfl⟩
    | succ k ih =>
      intro t fs z ct tr stop
      obtain ⟨fs1, z1, tr1, stop1, hact1, hgr1⟩ := ih ct tr stop
      obtain ⟨fs2, z2, tr2, stop2, hact2, hgr2⟩ := hLiftOne (IdentitySpineDriver.closed ct k) tr1 stop1
      exact ⟨fs2, z2, tr2, stop2, by simp [spineActionPrefix, hact2, hact1], hgr2.trans hgr1⟩
  -- Step 3: Base `church22` Eager-COMM & Eager-BETA traces under `church22CommPolicy.oracle`
  have ha := church22_both_schedules_audit
  cases hC : church22CommRun with
  | none => rw [hC] at ha; cases ha
  | some sC =>
    cases hB : church22BetaRun with
    | none => rw [hC, hB] at ha; cases ha
    | some sB =>
      rw [hC, hB] at ha
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ha
      obtain ⟨⟨⟨⟨⟨⟨⟨hSumC, hSumB⟩, hDiff0⟩, hMult0⟩, hPairC0⟩, hPairB0⟩, hPolC⟩, hPolB⟩ := ha
      obtain ⟨fsC0, trC0, _, stopC0, pastC0⟩ := finishBy_sound hC
      obtain ⟨fsB0, trB0, _, stopB0, pastB0⟩ := finishBy_sound hB
      have revC0 : sC.past.reverse = fsC0 := by simpa [refInit] using congrArg List.reverse pastC0
      have revB0 : sB.past.reverse = fsB0 := by simpa [refInit] using congrArg List.reverse pastB0
      rw [revC0] at hDiff0 hMult0 hPairC0 hPolC
      rw [revB0] at hDiff0 hMult0 hPairB0 hPolB
      have trC0P : Trace (RefFire church22CommPolicy.oracle) fsC0 (refInit allLAPP church22) sC :=
        trace_switch_to_policy trC0 hPolC
      have trB0P : Trace (RefFire church22CommPolicy.oracle) fsB0 (refInit allLAPP church22) sB :=
        trace_switch_to_policy trB0 hPolB
      simp only [runSummary, Prod.mk.injEq] at hSumC hSumB
      have hLenC0 : fsC0.length = 47 := by
        have := congrArg List.length revC0; simp [hSumC.1] at this; exact this.symm
      have hLenB0 : fsB0.length = 47 := by
        have := congrArg List.length revB0; simp [hSumB.1] at this; exact this.symm
      obtain ⟨fsC, zC, trC, stopC, hActC, hGrC⟩ := hLiftN n church22_closed trC0P stopC0
      obtain ⟨fsB, zB, trB, stopB, hActB, hGrB⟩ := hLiftN n church22_closed trB0P stopB0
      have hDiff : fsC.map Frame.action ≠ fsB.map Frame.action := by
        intro hEq
        rw [hActC, hActB] at hEq
        exact hDiff0 (List.append_cancel_left hEq)
      have hLenC : fsC.length = 47 + 2 * n := by
        have := congrArg List.length hActC
        simp [spineActionPrefix_length, hLenC0] at this; omega
      have hLenB : fsB.length = 47 + 2 * n := by
        have := congrArg List.length hActB
        simp [spineActionPrefix_length, hLenB0] at this; omega
      have hPerm : (fsC.map Frame.action).Perm (fsB.map Frame.action) := by
        rw [hActC, hActB]
        exact List.Perm.append_left (spineActionPrefix n) (perm_of_sameActionMultiset hMult0)
      have hPairEmpty : (spineActionPrefix n).filterMap Action.pairing = [] := by
        rw [List.filterMap_eq_nil_iff]
        exact spineActionPrefix_plain n
      have hFilterPair : ∀ (l : List Frame),
          l.filterMap (fun f => f.action.pairing) = (l.map Frame.action).filterMap Action.pairing := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [List.filterMap_cons, ih]
      have hPairC : fsC.filterMap (fun f => f.action.pairing) = [false, false, true, true, true, true, true, true] := by
        rw [hFilterPair, hActC, List.filterMap_append, hPairEmpty, List.nil_append, ← hFilterPair]
        exact hPairC0
      have hPairB : fsB.filterMap (fun f => f.action.pairing) = [true, false, true, true, true, false, true, true] := by
        rw [hFilterPair, hActB, List.filterMap_append, hPairEmpty, List.nil_append, ← hFilterPair]
        exact hPairB0
      have hReadC : ReadsRoot zC.net (church 4) := by
        have hspec := hSumC.2.2.2.2.2
        rw [← hGrC] at hspec
        exact (Readback.graphRoot_spec (graphOf zC.net) (church 4)).mpr hspec
      have hReadB : ReadsRoot zB.net (church 4) := by
        have hspec := hSumB.2.2.2.2.2
        rw [← hGrB] at hspec
        exact (Readback.graphRoot_spec (graphOf zB.net) (church 4)).mpr hspec
      refine ⟨church22Spine_closed n, ?_⟩
      apply Exists.intro fsC
      apply Exists.intro fsB
      apply Exists.intro zC
      apply Exists.intro zB
      exact ⟨trC, trB, stopC, stopB, hDiff, hLenC, hLenB, hPerm, hPairC, hPairB, hReadC, hReadB⟩

end S8S10.PortOrigin.UpstreamO1O4GeneralDuplicating



