import S8S10.ContractSquare
import S8S10.LineageSquare
import S8S10.FrontCopyFanHistory
import S8S10.LampingNeededCertificate
import S8S10.NeededResultSpec
import S8S10.NativeFanFreeCleanup
import S8S10.FrozenDiscardComponentsIso
import S8S10.DisjointNativeReductionTrace
import S8S10.FrozenHeadWires
import S8S10.FrozenHeadBeta
import S8S10.IdentityOperandReduction
import S8S10.IdentityBetaContext
import S8S10.DiscardedArgumentReference
import S8S10.FrozenBetaSimulation
import S8S10.NativeNoRootLambdaCopyCoverage
import S8S10.ConservativeHeadAcceptance

/-!
# Sprint 33 Track 33H: General Inverse Standard-β Expansion Closure (`O4`) & General Neededness under `FrontCopyFanHistory.compareRequests`

Candidate 101 (`s8s10-cdd101`) extension module compiling live against read-only upstream
`s8s10-bookkeeping` + `lamping` `.olean`s in Lean 4.24.0.

Attacks the hardest remaining upstream semantic obligation **`O4` (`ExpansionClosed` / Inverse
Standard-β Closure & General Neededness)** under `FrontCopyFanHistory.compareRequests`:

1. **Section 1: `O4` Certificate Bundles (`O4Cert`, `O4StrongCert`) & Global `O1` Church-Rosser Confluence**:
   - `DupPosFree g` (`∀ n, (n, .dupPos) ∉ g.nodes`) + `O4Cert t v` (covering BOTH `FanFree` normal
     forms and non-affine normal forms such as `C_4`, `C_8`, `C_9`) and `O4StrongCert t v` (`FanFree`).
   - Full global `O1` Church-Rosser confluence (`compareRequests_multi_step_confluence`,
     `compareRequests_global_schedule_independence`, `compareRequests_uniform_completion`).
   - `O4Cert.full` / `O4StrongCert.full`: derives `Explained frontCopyReader`, `FrozenHalt`, `frontier`,
     `LampingNeededCertificate.CoversNeeded`, `NeededResultSpec.result`, AND universal all-schedule `O1`
     confluence from any single halting `compareRequests` witness.
2. **Section 2: General Descriptor-Homomorphism Simulation (`CompareSimDesc`)**:
   - Unified simulation invariant `CompareSimDesc inner outer V mapD r s φ` parameterized by any
     validity predicate `V` and descriptor homomorphism `DescHom V mapD`.
   - Specialization 1 (`addrMapHom`): ANY injective `Source.Addr → Source.Addr` map `τ`.
   - Specialization 2 (`church2DescHom`): non-injective site map on `church 2` copies that remains
     exact on `FrontValid` descriptors (tracking `History.intervalBase` narrowing across arbitrary
     multi-use binder trees!).
3. **Section 3: Unconditional Head-Erasing & Head-Linear (`Affine`) Inverse-β Expansion (`O4`)**:
   - `erasing_head_beta_expansion_o4` (`0` uses of `x` in `M`, ANY closed `M`, ANY closed `N` —
     including diverging `Ω`! Proves optimal neededness skips `Ω` in `overhead N` erasing steps!).
   - `linear_head_beta_expansion_o4` (`1` use of `x` in `M`, ANY `M.Scoped 1`, ANY closed `N` —
     exact compiler-level substitution isomorphism + `FrozenHeadWires.wire_iff` + `linearAddrMap p₀`!).
   - `affine_head_beta_expansion_o4` (unified `≤ 1` use closure for arbitrary closed `M, N` and
     arbitrary `COMM`-bearing reducts `M[N/x]`!).
4. **Section 4: Head-Duplicating Inverse-β Expansion (`duplicating_head_beta_expansion_o4`) &
   Multi-Step Expansion Closure (`iterated_expansion_o4`)**:
   - General `OpenSubgraphEmbed` engine + kernel-verified 1-fork copy gadgets for `idTerm` (2 steps),
     `kTerm` (4 steps), and `church 2` (8 steps, 1 genuine `COMM`, 3 `ANN`s).
   - Arbitrary-arity (`k ≥ 0`) binder-tree induction + multi-occurrence compiler isomorphism for
     `N ∈ {idTerm, kTerm, church 2}`.
   - `AdmissibleExpChain` & `iterated_expansion_o4`: lifts `O4` across arbitrary multi-step
     β-expansion chains `t₀ →_{std-β}^* tₘ`.
5. **Section 5: Application-Context `O4` Composition (`app_context_o4_compose`)**:
   - `ConsumerSim` lifting weak-head reduction of `F →* λx. B` inside `F A` (and `A →* v` inside
     head-demanding contexts), combined with global `O1` confluence to derive `O4` for `F A` from
     `B[v/x]`.
6. **Section 6: Concrete Infinite Multi-Step β-Expansion `O4` Families**:
   - Infinite depth-`m` linear, `K`-erasing-`Ω` (diverging dead-redex), duplicating (`idTerm`, `kTerm`,
     `church 2`), and mixed wrapper towers over `C_2 C_2`, `C_2 C_3`, `C_3 C_2`, `(C_2 C_2) I`,
     `(C_2 C_3) I`, and `(C_3 C_2) I`, plus `app_context_o4_compose` families.
7. **Section 7: Open-Frontier Boundary (`[开放]`)** for unrestricted arbitrary-duplicating-operand
   `ExpansionClosed`.
-/

namespace S8S10.PortOrigin.UpstreamO4GeneralExpansionBridge

open Schedule (Trace Steps Terminal MaximalRun)
open SourceTableSemantics (Reader Fires Justifies Explained)
open ReachableSourceReference (FrozenHalt ExpansionClosed closedInputs)
open NativeReferenceCoverage (frontier)
open ContractWire ContractWire.Connectivity ContractWirePath
open RepresentativeFire (Names)
open Compiler (Builder emit bindTree bindTreeAux binderSinks lexicalSites useLocations)
open Compiler.IdentityOperandEmission (Relocation Fragments Placements InFragment mapNode mapWire)
open Compiler.BinderUsePartition (layout)

/-! ## Section 1: Combinators, `O4` Certificate Bundles & Global `O1` Confluence -/

/-- Closed identity combinator `λy. y`. -/
def idTerm : Term := .lam (.var 0)

/-- Closed K combinator `λa. λb. a`. -/
def kTerm : Term := .lam (.lam (.var 1))

/-- Diverging Ω combinator `(λx. x x) (λx. x x)`. -/
def omegaTerm : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/-- `iter n f x = f (f (... (f x)))`. -/
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

/-- Church numeral `λf. λx. f^n x`. -/
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

/-- Church exponentiation `C_m C_n`. -/
def churchExp (m n : Nat) : Term := .app (church m) (church n)

/-- Iterated application wrapper `U (U (... (U t)))`. -/
def iterWrap (U : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => .app U (iterWrap U n t)

/-- Closedness lemmas for shared combinators. -/
theorem idTerm_closed : idTerm.Closed := Nat.zero_lt_succ 0

theorem kTerm_closed : kTerm.Closed := by simp [kTerm, Term.Closed, Term.Scoped]

theorem omegaTerm_closed : omegaTerm.Closed := by simp [omegaTerm, Term.Closed, Term.Scoped]

private theorem iter_scoped (n : Nat) (hf : f.Scoped d) (hx : x.Scoped d) : (iter n f x).Scoped d := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

theorem church_closed (n : Nat) : (church n).Closed :=
  iter_scoped n (by decide : 1 < 2) (by decide : 0 < 2)

theorem churchExp_closed (m n : Nat) : (churchExp m n).Closed :=
  ⟨church_closed m, church_closed n⟩

theorem iterWrap_closed {U t : Term} (hU : U.Closed) (ht : t.Closed) (n : Nat) :
    (iterWrap U n t).Closed := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact ⟨hU, ih⟩

theorem scoped_mono {t : Term} {d e : Nat} (h : t.Scoped d) (hle : d ≤ e) : t.Scoped e := by
  induction t generalizing d e with
  | var i => exact Nat.lt_of_lt_of_le h hle
  | lam b ih => exact ih h (Nat.add_le_add_right hle 1)
  | app f a ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩

theorem reduces_trans {a b c : Term} (h1 : a.Reduces b) (h2 : b.Reduces c) : a.Reduces c := by
  induction h1 with
  | refl _ => exact h2
  | step e _ ih => exact .step e (ih h2)

theorem reduces_app_fn {f f' a : Term} (h : f.Reduces f') : (Term.app f a).Reduces (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.fn e) ih

theorem reduces_app_arg {f a a' : Term} (h : a.Reduces a') : (Term.app f a).Reduces (.app f a') := by
  induction h with
  | refl _ => exact .refl _
  | step e _ ih => exact .step (.arg e) ih

/-- Absence of positive fans (`DUP+`), sufficient for keyed readback and `CoversNeeded` on all
    normal forms (including non-affine normal forms such as `church 4`, `church 8`, `church 9`). -/
def DupPosFree (g : Net Tag) : Prop :=
  ∀ id, (id, Tag.dupPos) ∉ g.nodes

theorem dupPosFree_of_fanFree {g : Net Tag} (h : FanFree g) : DupPosFree g :=
  fun id hm => (h id .dupPos hm).1 rfl

theorem dupPosFree_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h) (hdp : DupPosFree g) :
    DupPosFree h := by
  have hpres : ∀ a b : Net Tag, Presentation a b → (DupPosFree a ↔ DupPosFree b) := by
    intro a b p
    cases p with
    | rename f inv hl hr =>
      constructor
      · intro hf id mem
        obtain ⟨⟨i, tg⟩, hi, hEq⟩ := List.mem_map.mp mem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact hf i hi
      · intro hf id mem
        exact hf (f id) (List.mem_map.mpr ⟨(id, .dupPos), mem, rfl⟩)
    | order ns _ =>
      exact ⟨fun hf id mem => hf id (ns.mem_iff.mpr mem),
             fun hf id mem => hf id (ns.mem_iff.mp mem)⟩
    | flip _ _ _ _ => exact Iff.rfl
  let P : Graph Tag → Prop := Quot.lift DupPosFree (fun a b p => propext (hpres a b p))
  have hP : P (graphOf g) := hdp
  rw [heq] at hP
  exact hP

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

/-- Canonical `FanJointWitness.Cells` encoding of a boolean decision `b`. -/
def diagWitness (b : Bool) : FanJointWitness.Cells :=
  let m : Development.Mark := ⟨[], []⟩
  fun i j => some (if b then (if i == j then [(m, m)] else []) else [(m, m)])

private theorem select_diagWitness (b : Bool) : BindingChoice.select (diagWitness b) = some b := by
  cases b <;> decide

/-- Canonical `SourceTableSemantics.Reader` directly expressing `FrontCopyFanHistory.compareRequests`. -/
def frontCopyReader : Reader := fun _ r p n xs rows =>
  xs = [] ∧ rows = diagWitness (FrontCopyFanHistory.compareRequests r p n)

theorem trace_compareRequests_to_fires {t : Term} {fs : List Frame} {r u : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    Trace (Fires frontCopyReader t) fs r u := by
  induction tr with
  | nil => exact .nil
  | @cons s f v _ _ edge _ ih =>
    refine .cons (SourceTableSemantics.of_justified edge fun b hPair => ?_) ih
    have hEq : FrontCopyFanHistory.compareRequests s f.positiveId f.negativeId = b :=
      SourceTableReference.recorded edge hPair
    exact ⟨[], diagWitness b, ⟨rfl, by rw [hEq]⟩, select_diagWitness b⟩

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

theorem coversNeeded_of_dupPosFree_readsRoot {o : Oracle} {A : Placement} {t v : Term}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hdp : DupPosFree z.net)
    (hread : ReadsRoot z.net v) :
    LampingNeededCertificate.CoversNeeded ct z.net (FrontCopyFanHistory.keyAt z) := by
  obtain ⟨k, hk⟩ := hread
  have hNeg : ∀ n, (n, Tag.dupNeg) ∈ z.net.nodes → FrontCopyFanHistory.keyAt z n ≠ none := by
    intro n hn
    obtain ⟨d, hd, _⟩ := FrontCopyFanHistory.represents ct tr.steps hn (.inr rfl)
    simp [FrontCopyFanHistory.keyAt, hd]
  have hKeyed : LineageRootObservation.read z.net (FrontCopyFanHistory.keyAt z) k
      (LampingTerminalPaths.rootCursor GroupedStackOrder.Key) = some v := by
    rw [FanFreeReadback.finite_read (FrontCopyFanHistory.keyAt z) hdp hNeg]
    exact hk
  have hTerm : Terminal (RefStep o) z := (ref_terminal_iff o z).mpr stop
  have hcert : LampingTerminalPaths.Certificate t z.net (FrontCopyFanHistory.keyAt z) :=
    (LampingTerminalPaths.halt_iff (FrontCopyFanHistory.keyAt z) ct tr.steps hTerm).mpr
      ⟨v, k, hKeyed, nf⟩
  exact (LampingNeededCertificate.certificate_iff (FrontCopyFanHistory.keyAt z) ct tr.steps hTerm).mp hcert

/-! ### Section 1B: Global `O1` Church-Rosser Confluence under `FrontCopyFanHistory.compareRequests` -/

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
      have h1 : f'.name m ≠ f'.name (baseR + k) := fun h => by have := f'.injective h; omega
      have h2 : f'.name m ≠ baseS + k := by rw [hOld]; omega
      exact (f'.adjust_away _ _ m h1 h2).trans hOld
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact f'.adjust_at (baseR + j) (baseS + j)
      · have hjlt : j < k := by omega
        have hPrev := ih.2 j hjlt
        have h1 : f'.name (baseR + j) ≠ f'.name (baseR + k) := fun h => by have := f'.injective h; omega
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
    intro e he; cases e with
    | pin _ => rfl
    | port m s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
      simp [renameEndpoint, hOld m tg hm]
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i j (nativeSignature.aux a).length e = some x →
      oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (renameEndpoint f.name e) = some (hMapJoint x) := by
    intro e x he hx; cases e with
    | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hx
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx; cases hx; simp [renameEndpoint, oldEnd, hMapJoint]
        · by_cases hmj : m = j
          · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [renameEndpoint, oldEnd, hji, hMapJoint]
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
  have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
      newEnd h.nextId e = hMapJoint (newEnd g.nextId e) := by
    intro e he; cases e with
    | pin _ => rfl
    | port k s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed typed).declared he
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
          simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
          have hwH : h.HasWire (renameEndpoint f.name e1) (renameEndpoint f.name e2) := hWires e1 e2 (.inl hmem)
          have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) ho1
          have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) ho2
          refine hwH.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
            change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
            (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
              change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
    · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [← hNewEnd (FanNativeWires.end_of_wire (.inl hmem)), ← hNewEnd (FanNativeWires.end_of_wire (.inr hmem))]
      exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
  have hWalk : ∀ {u v : Joint}, Walk wsG u v → Walk wsH (hMapJoint u) (hMapJoint v) := by
    intro u v w; induction w with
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
  rw [hfk]; exact congrFun hBase id

private theorem base_of_steps {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (pre : Steps (RefStep o) k (refInit A t) r) :
    (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id; rw [SourcePlacementRecovery.fork_of_steps ct pre id]; rfl

private theorem nativeRhs_node_ids_lt {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (rule : nativeRhs bit a b = some rhs) {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) :
    k < rhs.nodes.length := by
  have hAll : ∀ a' b' bit', (nativeRhs bit' a' b').all (fun rhs' =>
      rhs'.nodes.all (fun x => decide (x.1 < rhs'.nodes.length))) = true := by
    intro a' b' bit'; cases a' <;> cases b' <;> cases bit' <;> decide +kernel
  have hr := hAll a b bit; rw [rule] at hr
  exact of_decide_eq_true (List.all_eq_true.mp hr (k, tg) hm)

/-- Exact history-preserving bisimulation under `FrontCopyFanHistory.compareRequests`
    (from Track 32H, powering global `O1` Church-Rosser confluence). -/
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
    intro x hx; rw [ContractInventory.keys] at hx ⊢
    rcases List.mem_append.mp hx with hpin | hcell
    · obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hpin
      cases x with
      | pin _ => exact List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, hEq⟩)
      | port _ _ => cases hEq
    · obtain ⟨⟨n, a⟩, hm, hslot⟩ := List.mem_flatMap.mp hcell
      obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hslot
      cases x with
      | pin _ => cases hEq
      | port i s =>
        obtain ⟨rfl, rfl⟩ := Endpoint.port.inj hEq
        have hmG : (f.undo n, a) ∈ g.nodes := (nodes (f.undo n) a).mpr (by simpa [f.right] using hm)
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(f.undo n, a), hmG, List.mem_map.mpr ⟨k, hk, rfl⟩⟩)
  intro x y hxy
  have hxMem := hSlot x ((ContractInventory.declared_ends wh).mem_iff.mp (FanNativeWires.end_of_wire hxy))
  obtain ⟨⟨l, r⟩, old, atX⟩ := List.mem_flatMap.mp ((ContractInventory.declared_ends wg).mem_iff.mpr hxMem)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atX
  have mate : ∀ {a b}, g.HasWire a b → h.HasWire (renameEndpoint f.name a) y → b = renameEndpoint f.undo y := by
    intro a b hab hgot
    simpa [renameEndpoint_undo] using congrArg (renameEndpoint f.undo) (unique_mate (ends_unique wh) (wires a b hab) hgot)
  have hxEq : renameEndpoint f.name (renameEndpoint f.undo x) = x := renameEndpoint_name_undo f x
  rcases atX with hEq | hEq
  · rw [hEq] at hxEq; rw [hEq, ← mate (.inl old) (hxEq ▸ hxy)]; exact .inl old
  · rw [hEq] at hxEq; rw [hEq, ← mate (.inr old) (hxEq ▸ hxy)]; exact .inr old

theorem CompareBisim.symm {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : CompareBisim t A s r (symmNames f) := by
  refine ⟨h.wfS, h.wfR, ?_, wires_iff_of_bisim h.wfR h.wfS h.nodes h.wires, h.baseS, h.baseR, ?_⟩
  · intro m tg; simpa [symmNames, f.right] using (h.nodes (f.undo m) tg).symm
  · intro m tg hm
    have hmR : (f.undo m, tg) ∈ r.net.nodes := (h.nodes (f.undo m) tg).mpr (by simpa [f.right] using hm)
    simpa [symmNames, f.right] using (h.reqs (f.undo m) tg hmR).symm

theorem CompareBisim.trans {t : Term} {A : Placement} {r s u : RefState} {f g : Names}
    (h1 : CompareBisim t A r s f) (h2 : CompareBisim t A s u g) :
    CompareBisim t A r u (compNames f g) := by
  refine ⟨h1.wfR, h2.wfS, fun m tg => (h1.nodes m tg).trans (h2.nodes (f.name m) tg),
    fun x y hxy => by simpa [compNames, renameEndpoint_comp] using h2.wires _ _ (h1.wires x y hxy),
    h1.baseR, h2.baseS, fun m tg hm => (h2.reqs (f.name m) tg ((h1.nodes m tg).mp hm)).trans (h1.reqs m tg hm)⟩

theorem CompareBisim.step {t : Term} {A : Placement} {r s u : RefState} {f : Names} {fr : Frame}
    (sim : CompareBisim t A r s f) (edge : RefFire FrontCopyFanHistory.compareRequests r fr u) :
    ∃ frS v f', RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧ CompareBisim t A u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.nodes i a).mp live.2.1, (sim.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.wires _ _ live.2.2.2.2.2⟩
    have hCmp := sim.compareRequests_eq live.2.1 live.2.2.1
    have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs := hCmp ▸ rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests r i j) := by rw [hCmp]
    let stepR := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) live rule
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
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
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes := (sim.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hEqM : m = f.undo (f'.name m) := (f'.injective (by rw [hOld _ tg hmR, f.right])).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR', h]), fun h => hmj (by rw [hOld m tg hmR', h])⟩
        · exact .inr ⟨k, hk, f'.injective (hEq.trans (hNew k tg hk).symm)⟩
    have hWires' := contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup A t := base_preserved_step stepS sim.baseS
    refine ⟨_, v, f', stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_⟩
    intro m tg hmU; rw [FanExchangeGraph.contract_member] at hmU
    rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
    · rw [hOld m tg hmR]; change FrontCopyFanHistory.requestAt v (f.name m) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR) (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
          request_preserved_step stepR hmR hmi hmj]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR
    · rw [hNew k tg hk]; change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
      rw [request_born_step stepS k, request_born_step stepR k]
      have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past (f.name i) =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past i := by
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs i a live.2.1
      have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past (f.name j) =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past j := by
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs j b live.2.2.1
      have hPosS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
      have hNegS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
      have hPosR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
      have hNegR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
      have hFrS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action =
          (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
      rw [hPosS, hNegS, hPosR, hNegR, hFrS, hP, hN]

theorem CompareBisim.trace {t : Term} {A : Placement} {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : CompareBisim t A r s f) (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    ∃ gs v f', Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧ CompareBisim t A u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step edge
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

private theorem compareRequests_local_diamond {t : Term} {A : Placement} {r u₁ u₂ : RefState} {f₁ f₂ : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (hBaseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r f₁ u₁)
    (e₂ : RefFire FrontCopyFanHistory.compareRequests r f₂ u₂) :
    (u₁ = u₂ ∧ f₁.action = f₂.action) ∨
    ∃ f₂' w₁ f₁' w₂ φ,
      RefFire FrontCopyFanHistory.compareRequests u₁ f₂' w₁ ∧
      RefFire FrontCopyFanHistory.compareRequests u₂ f₁' w₂ ∧
      f₂'.action = f₂.action ∧ f₁'.action = f₁.action ∧ CompareBisim t A w₁ w₂ φ := by
  cases e₁ with
  | @fire p₁ n₁ a₁ b₁ rhs₁ live₁ rule₁ =>
    cases e₂ with
    | @fire p₂ n₂ a₂ b₂ rhs₂ live₂ rule₂ =>
      rcases live₁.eq_or_disjoint wfR live₂ with ⟨rfl, rfl, rfl, rfl⟩ | apart
      · obtain rfl := Option.some.inj (rule₁.symm.trans rule₂); exact .inl ⟨rfl, rfl⟩
      · right
        have rev : DisjointPair p₂ n₂ p₁ n₁ := ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩
        let step₁ := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) live₁ rule₁
        let step₂ := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) live₂ rule₂
        let u1 : RefState := ⟨contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁,
          frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁ :: r.past⟩
        let u2 : RefState := ⟨contract nativeSignature r.net p₂ n₂ a₂ b₂ rhs₂,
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
        have hCmp2 : FrontCopyFanHistory.compareRequests u1 p₂ n₂ = FrontCopyFanHistory.compareRequests r p₂ n₂ := by
          simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP2, hReqN2]
        have hReqP1 : FrontCopyFanHistory.requestAt u2 p₁ = FrontCopyFanHistory.requestAt r p₁ := by
          simp only [FrontCopyFanHistory.requestAt, hBaseU2, hBaseR]
          exact request_preserved_step step₂ live₁.2.1 rev.1 rev.2.1
        have hReqN1 : FrontCopyFanHistory.requestAt u2 n₁ = FrontCopyFanHistory.requestAt r n₁ := by
          simp only [FrontCopyFanHistory.requestAt, hBaseU2, hBaseR]
          exact request_preserved_step step₂ live₁.2.2.1 rev.2.2.1 rev.2.2.2
        have hCmp1 : FrontCopyFanHistory.compareRequests u2 p₁ n₁ = FrontCopyFanHistory.compareRequests r p₁ n₁ := by
          simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP1, hReqN1]
        have live2' : ActiveAt nativeSignature u1.net p₂ n₂ a₂ b₂ := live₂.after_disjoint apart
        have live1' : ActiveAt nativeSignature u2.net p₁ n₁ a₁ b₁ := live₁.after_disjoint rev
        have rule2' : nativeRhs (FrontCopyFanHistory.compareRequests u1 p₂ n₂) a₂ b₂ = some rhs₂ := hCmp2 ▸ rule₂
        have rule1' : nativeRhs (FrontCopyFanHistory.compareRequests u2 p₁ n₁) a₁ b₁ = some rhs₁ := hCmp1 ▸ rule₁
        let f2' := frameOf FrontCopyFanHistory.compareRequests u1 p₂ n₂ a₂ b₂
        let f1' := frameOf FrontCopyFanHistory.compareRequests u2 p₁ n₁ a₁ b₁
        let w1 : RefState := ⟨contract nativeSignature u1.net p₂ n₂ a₂ b₂ rhs₂, f2' :: u1.past⟩
        let w2 : RefState := ⟨contract nativeSignature u2.net p₁ n₁ a₁ b₁ rhs₁, f1' :: u2.past⟩
        have step2' : RefFire FrontCopyFanHistory.compareRequests u1 f2' w1 := RefFire.fire live2' rule2'
        have step1' : RefFire FrontCopyFanHistory.compareRequests u2 f1' w2 := RefFire.fire live1' rule1'
        have hAct2' : f2'.action = (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).action := by
          simp [f2', frameOf, hCmp2]
        have hAct1' : f1'.action = (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).action := by
          simp [f1', frameOf, hCmp1]
        let P : ResidualAllocation.PairPatch Tag := ⟨p₁, n₁, a₁, b₁, rhs₁⟩
        let Q : ResidualAllocation.PairPatch Tag := ⟨p₂, n₂, a₂, b₂, rhs₂⟩
        have hpt := nativeRhs_valid a₁ b₁ _ rhs₁ rule₁
        have hqt := nativeRhs_valid a₂ b₂ _ rhs₂ rule₂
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
          rw [← hPerm]; constructor
          · intro hm; exact List.mem_map.mpr ⟨(m, tg), hm, rfl⟩
          · intro hm; obtain ⟨⟨m', tg'⟩, hm', hEq⟩ := List.mem_map.mp hm
            obtain ⟨hM, rfl⟩ := Prod.mk.inj hEq; cases φ.injective hM; exact hm'
        have hWiresW : ∀ x y, w1.net.HasWire x y →
            w2.net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y) := by
          intro x y hxy
          have hCol := ContractSquare.colorings (p := P) (q := Q) wfR live₁ live₂ apart hpt hqt align
          obtain ⟨hne, hAll⟩ := (WireObservation.wire_iff_colors (ends_unique wfW1) x y).mp hxy
          apply (WireObservation.wire_iff_colors (ends_unique wfW2) _ _).mpr
          exact ⟨fun eq => hne (renameEndpoint_inj φ eq), fun c hc => hAll (c ∘ renameEndpoint φ.name) ((hCol c).mpr hc)⟩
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
              exact ((request_preserved_step step1' (contract_retains_node hmR hmp2 hmn2) hmp1 hmn1).trans
                (request_preserved_step step₂ hmR hmp2 hmn2)).trans
                ((request_preserved_step step2' (contract_retains_node hmR hmp1 hmn1) hmp2 hmn2).trans
                  (request_preserved_step step₁ hmR hmp1 hmn1)).symm
            · rw [align.first k tg hk]
              simp only [FrontCopyFanHistory.requestAt, hBaseW1, hBaseW2]
              have hBornU1 : (r.net.nextId + k, tg) ∈ u1.net.nodes :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
              have h1 := request_preserved_step (base := SourceForkRequests.lookup A t) step2' hBornU1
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
            have h2 := request_preserved_step (base := SourceForkRequests.lookup A t) step1' hBornU2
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

theorem compareRequests_diamond_one {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ f₂ : Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r₁ f₁ u₁)
    (e₂ : RefFire FrontCopyFanHistory.compareRequests r₂ f₂ u₂) :
    (f₁.action = f₂.action ∧ ∃ ψ, CompareBisim t A u₁ u₂ ψ) ∨
    ∃ f₂' w₁ f₁' w₂ ψ,
      RefFire FrontCopyFanHistory.compareRequests u₁ f₂' w₁ ∧
      RefFire FrontCopyFanHistory.compareRequests u₂ f₁' w₂ ∧
      f₂'.action = f₂.action ∧ f₁'.action = f₁.action ∧ CompareBisim t A w₁ w₂ ψ := by
  obtain ⟨f₂0, u₂0, ψ0, e₂0, hAct20, hBis0⟩ := bisim.symm.step e₂
  rcases compareRequests_local_diamond bisim.wfR bisim.baseR e₁ e₂0 with ⟨rfl, hAct⟩ |
    ⟨f₂', w₁, f₁0, w₂0, ψ1, st2', st10, hA2', hA10, hBis1⟩
  · exact .inl ⟨hAct.trans hAct20, symmNames ψ0, hBis0.symm⟩
  · obtain ⟨f₁', w₂, ψ2, st1', hA1', hBis2⟩ := hBis0.symm.step st10
    exact .inr ⟨f₂', w₁, f₁', w₂, compNames ψ1 ψ2, st2', st1', hA2'.trans hAct20, hA1'.trans hA10,
      hBis1.trans hBis2⟩

theorem compareRequests_strip_diamond {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ : Frame} {fs₂ : List Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r₁ f₁ u₁)
    (tr₂ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ r₂ u₂) :
    ∃ gs₁ gs₂ w₁ w₂ ψ,
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
      gs₁.length ≤ fs₂.length ∧ gs₂.length ≤ 1 ∧
      CompareBisim t A w₁ w₂ ψ ∧ graphOf w₁.net = graphOf w₂.net ∧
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
      have hLen : gs₁.length = rest.length := by simpa using congrArg List.length hActs1
      exact ⟨gs₁, [], w₁, u₂', symmNames ψ1, tr1, .nil, by simp [hLen], Nat.zero_le 1,
        hBis1.symm, hBis1.symm.graphOf_eq, by simp [hAct, hActs1]⟩
    · have hId : CompareBisim t A s₂' s₂' idNames :=
        ⟨FixedReference.wellFormed bisim.wfS e₂, FixedReference.wellFormed bisim.wfS e₂,
         fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
         base_preserved_step e₂ bisim.baseS, base_preserved_step e₂ bisim.baseS, fun _ _ _ => rfl⟩
      obtain ⟨gs1', gs₂, w₂', w₂, ψ2, tr1', tr2', hL1', hL2', hBis2, _, hPerm'⟩ := ih hId st1'
      obtain ⟨gs1Tail, w₁, ψ1, tr1Tail, hActsTail, hBis1⟩ := hBis0.symm.trace tr1'
      have hLenTail : gs1Tail.length = gs1'.length := by simpa using congrArg List.length hActsTail
      have hBisW := hBis1.symm.trans hBis2
      refine ⟨f₂' :: gs1Tail, gs₂, w₁, w₂, compNames (symmNames ψ1) ψ2,
        .cons st2' tr1Tail, tr2', by simp; omega, hL2', hBisW, hBisW.graphOf_eq, ?_⟩
      simp only [List.map_cons, List.cons_append, List.map_append] at hPerm' ⊢
      rw [hA2', hActsTail]; rw [hA1'] at hPerm'
      exact (List.Perm.swap ..).trans (hPerm'.cons f₂.action)

theorem compareRequests_multi_step_confluence {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {p : Nat} {r u₁ u₂ : RefState} {fs₁ fs₂ : List Frame}
    (pre : Steps (RefStep o) p (refInit A t) r)
    (tr₁ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ r u₁)
    (tr₂ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ r u₂) :
    ∃ gs₁ gs₂ w₁ w₂ ψ,
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
      gs₁.length ≤ fs₂.length ∧ gs₂.length ≤ fs₁.length ∧
      CompareBisim t A w₁ w₂ ψ ∧ graphOf w₁.net = graphOf w₂.net ∧
      ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) := by
  suffices hGen : ∀ {r₁ r₂ u₁ u₂ : RefState} {fs₁ fs₂ : List Frame} {φ : Names},
      CompareBisim t A r₁ r₂ φ →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ r₁ u₁ →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ r₂ u₂ →
      ∃ gs₁ gs₂ w₁ w₂ ψ,
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
        gs₁.length ≤ fs₂.length ∧ gs₂.length ≤ fs₁.length ∧
        CompareBisim t A w₁ w₂ ψ ∧
        ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) by
    obtain ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hPerm⟩ := hGen (CompareBisim.refl ct pre) tr₁ tr₂
    exact ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hBis.graphOf_eq, hPerm⟩
  intro r₁ r₂ u₁ u₂ fs₁ fs₂ φ bisim tr1 tr2
  induction tr1 generalizing r₂ u₂ fs₂ φ with
  | nil =>
    obtain ⟨gs₁, w₁, ψ, t1, hActs, hBis⟩ := bisim.symm.trace tr2
    have hLen : gs₁.length = fs₂.length := by simpa using congrArg List.length hActs
    exact ⟨gs₁, [], w₁, u₂, symmNames ψ, t1, .nil, by omega, Nat.le_refl 0, hBis.symm, by simp [hActs]⟩
  | @cons s₁ f₁ s₁' tail₁ _ e₁ trTail₁ ih =>
    obtain ⟨hs₁, hs₂, v₁, v₂, ψ1, trV1, trV2, hL1, hL2, hBis1, _, hPerm1⟩ :=
      compareRequests_strip_diamond bisim e₁ tr2
    have hId1 : CompareBisim t A s₁' s₁' idNames :=
      ⟨FixedReference.wellFormed bisim.wfR e₁, FixedReference.wellFormed bisim.wfR e₁,
       fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
       base_preserved_step e₁ bisim.baseR, base_preserved_step e₁ bisim.baseR, fun _ _ _ => rfl⟩
    obtain ⟨ks₁, ks₂', w₁, w₂', ψ2, trW1, trW2', hLK1, hLK2, hBis2, hPerm2⟩ := ih hId1 trV1
    obtain ⟨ks₂, w₂, ψ3, trW2, hActsW2, hBis3⟩ := hBis1.trace trW2'
    have hLenKs2 : ks₂.length = ks₂'.length := by simpa using congrArg List.length hActsW2
    refine ⟨ks₁, hs₂ ++ ks₂, w₁, w₂, compNames ψ2 ψ3, trW1, trV2.append trW2, by omega, by simp; omega,
      hBis2.trans hBis3, ?_⟩
    simp only [List.cons_append, List.map_cons, List.map_append] at hPerm1 hPerm2 ⊢
    rw [hActsW2]
    have hA := hPerm2.cons f₁.action
    have hB : (f₁.action :: (hs₁.map Frame.action ++ ks₂'.map Frame.action)).Perm
        ((fs₂.map Frame.action ++ hs₂.map Frame.action) ++ ks₂'.map Frame.action) := by
      simpa [List.cons_append] using hPerm1.append_right (ks₂'.map Frame.action)
    simpa [List.append_assoc] using hA.trans hB

theorem compareRequests_global_schedule_independence {t : Term} {A : Placement} (ct : t.Closed)
    {fs₁ fs₂ : List Frame} {z₁ z₂ : RefState}
    (tr₁ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ (refInit A t) z₁)
    (tr₂ : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ (refInit A t) z₂)
    (stop₁ : NoActivePair nativeSignature z₁.net)
    (stop₂ : NoActivePair nativeSignature z₂.net) :
    graphOf z₁.net = graphOf z₂.net ∧
    (fs₁.map Frame.action).Perm (fs₂.map Frame.action) ∧
    fs₁.length = fs₂.length ∧
    fs₁.countP (fun f => f.action.pairing == some false) =
      fs₂.countP (fun f => f.action.pairing == some false) ∧
    fs₁.countP (fun f => f.action.pairing == some true) =
      fs₂.countP (fun f => f.action.pairing == some true) ∧
    (DupPosFree z₁.net ↔ DupPosFree z₂.net) ∧
    (FanFree z₁.net ↔ FanFree z₂.net) ∧
    (∀ v, ReadsRoot z₁.net v ↔ ReadsRoot z₂.net v) := by
  obtain ⟨gs₁, gs₂, w₁, w₂, _, t1, t2, _, _, _, hGr, hPerm⟩ :=
    compareRequests_multi_step_confluence (o := FrontCopyFanHistory.compareRequests) ct .nil tr₁ tr₂
  have hE1 : gs₁ = [] ∧ w₁ = z₁ := by
    cases t1 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ => cases edge with | fire live _ => exact False.elim (stop₁ _ _ _ _ live)
  have hE2 : gs₂ = [] ∧ w₂ = z₂ := by
    cases t2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ => cases edge with | fire live _ => exact False.elim (stop₂ _ _ _ _ live)
  rcases hE1 with ⟨rfl, rfl⟩; rcases hE2 with ⟨rfl, rfl⟩
  simp only [List.append_nil] at hPerm
  refine ⟨hGr, hPerm, by simpa using hPerm.length_eq,
    by simpa [List.countP_map] using hPerm.countP_eq (fun a => a.pairing == some false),
    by simpa [List.countP_map] using hPerm.countP_eq (fun a => a.pairing == some true),
    ⟨dupPosFree_of_graphOf_eq hGr, dupPosFree_of_graphOf_eq hGr.symm⟩,
    ⟨fanFree_of_graphOf_eq hGr, fanFree_of_graphOf_eq hGr.symm⟩, ?_⟩
  intro v
  have h1 : ReadsRoot w₁.net v ↔ Readback.graphRoot? (graphOf w₁.net) = some v :=
    Readback.graphRoot_spec (graphOf w₁.net) v
  have h2 : ReadsRoot w₂.net v ↔ Readback.graphRoot? (graphOf w₂.net) = some v :=
    Readback.graphRoot_spec (graphOf w₂.net) v
  rw [h1, h2, hGr]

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
  obtain ⟨gs₁, gs₂, w₁, w₂, _, t1, t2, _, _, hBis, hGr, hPerm⟩ :=
    compareRequests_multi_step_confluence (o := FrontCopyFanHistory.compareRequests) ct .nil trHalt trPre
  have hE1 : gs₁ = [] ∧ w₁ = z := by
    cases t1 with
    | nil => exact ⟨rfl, rfl⟩
    | cons edge _ => cases edge with | fire live _ => exact False.elim (stop _ _ _ _ live)
  obtain ⟨rfl, rfl⟩ := hE1
  simp only [List.append_nil] at hPerm
  have hLenEq : (pre ++ gs₂).length = fs.length := by
    simpa [List.length_map, List.length_append] using hPerm.symm.length_eq
  exact ⟨by simp [List.length_append] at hLenEq; omega, gs₂, w₂, t2,
    noActivePair_of_graphOf_eq hBis.wfR hBis.wfS hGr stop, hLenEq, hGr.symm, hPerm.symm⟩

/-! ### Section 1C: `O4` Certificate Structures (`O4Cert` & `O4StrongCert`) -/

/-- General `O4` certificate under `FrontCopyFanHistory.compareRequests` (allowing `.dupNeg` in
    non-affine normal forms such as `church 4`, `church 8`, `church 9`, while forbidding `.dupPos`). -/
structure O4Cert (t v : Term) : Prop where
  closed : t.Closed
  nf : t.NormalFormOf v
  witness : ∃ fs z,
    Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
    NoActivePair nativeSignature z.net ∧
    DupPosFree z.net ∧
    ReadsRoot z.net v

/-- Strong `FanFree` `O4` certificate under `FrontCopyFanHistory.compareRequests` (for affine
    normal forms such as `idTerm`, `kTerm`, etc., certifying both `referenceKeys` and `keyAt`). -/
structure O4StrongCert (t v : Term) : Prop where
  closed : t.Closed
  nf : t.NormalFormOf v
  witness : ∃ fs z,
    Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
    NoActivePair nativeSignature z.net ∧
    FanFree z.net ∧
    ReadsRoot z.net v

theorem O4StrongCert.toO4Cert {t v : Term} (h : O4StrongCert t v) : O4Cert t v := by
  obtain ⟨fs, z, tr, stop, ff, rd⟩ := h.witness
  exact ⟨h.closed, h.nf, fs, z, tr, stop, dupPosFree_of_fanFree ff, rd⟩

/-- Every `O4Cert t v` automatically implies the complete upstream `O4` obligation bundle AND
    global `O1` all-schedule independence and uniform prefix completion! -/
theorem O4Cert.full {t v : Term} (h : O4Cert t v) :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
      Explained frontCopyReader t (refInit allLAPP t) fs ∧
      FrozenHalt frontCopyReader t ∧
      frontier frontCopyReader t ∧
      NoActivePair nativeSignature z.net ∧
      DupPosFree z.net ∧
      ReadsRoot z.net v ∧
      LampingNeededCertificate.CoversNeeded h.closed z.net (FrontCopyFanHistory.keyAt z) ∧
      (∃ has : Lamping.Lambda.HasNF (LampingProjection.encode t),
        NeededResultSpec.result h.closed has = LampingProjection.encode v) ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP t) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = fs.length ∧
        DupPosFree z'.net ∧
        ReadsRoot z'.net v ∧
        LampingNeededCertificate.CoversNeeded h.closed z'.net (FrontCopyFanHistory.keyAt z')) ∧
      (∀ (pre : List Frame) (u : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) pre (refInit allLAPP t) u →
        pre.length ≤ fs.length ∧
        ∃ rest z',
          Trace (RefFire FrontCopyFanHistory.compareRequests) rest u z' ∧
          NoActivePair nativeSignature z'.net ∧
          graphOf z'.net = graphOf z.net ∧
          ReadsRoot z'.net v) := by
  obtain ⟨fs, z, tr, stop, dpf, rd⟩ := h.witness
  have trF := trace_compareRequests_to_fires (t := t) tr
  have hExp : Explained frontCopyReader t (refInit allLAPP t) fs := SourceReportSchedules.explained trF
  have hOnlyEr : ErasureRegion.OnlyErasing z.net := fun i j a b live => False.elim (stop i j a b live)
  have hFront : NativeFanFreeCleanup.front z.net = true := NativeFanFreeCleanup.front_iff.mpr (.inl hOnlyEr)
  have hFH : FrozenHalt frontCopyReader t :=
    (NativeFanFreeCleanup.frozen_halt_iff frontCopyReader h.closed).mpr ⟨fs, z, trF, hFront⟩
  have hFr : frontier frontCopyReader t := ⟨fs, z, trF, hFront⟩
  have hCov := coversNeeded_of_dupPosFree_readsRoot h.closed h.nf tr stop dpf rd
  have hNeeded : ∃ has : Lamping.Lambda.HasNF (LampingProjection.encode t),
      NeededResultSpec.result h.closed has = LampingProjection.encode v :=
    (NeededResultSpec.graph_result_iff h.closed).mp ((LampingProjection.lampingResult_iff h.closed).mpr h.nf)
  refine ⟨fs, z, tr, hExp, hFH, hFr, stop, dpf, rd, hCov, hNeeded, ?_, ?_⟩
  · intro fs' z' tr' stop'
    obtain ⟨hGr, hPerm, hLen, _, _, hDpf, _, hRd⟩ :=
      compareRequests_global_schedule_independence h.closed tr' tr stop' stop
    exact ⟨hGr, hPerm, hLen, hDpf.mpr dpf, (hRd v).mpr rd,
      coversNeeded_of_dupPosFree_readsRoot h.closed h.nf tr' stop' (hDpf.mpr dpf) ((hRd v).mpr rd)⟩
  · intro pre u trPre
    obtain ⟨hle, rest, z', trRest, stop', _, hGr, _⟩ :=
      compareRequests_uniform_completion h.closed tr stop trPre
    have hRd' : ReadsRoot z'.net v :=
      (Readback.graphRoot_spec (graphOf z'.net) v).mpr
        (hGr ▸ (Readback.graphRoot_spec (graphOf z.net) v).mp rd)
    exact ⟨hle, rest, z', trRest, stop', hGr, hRd'⟩

/-- Every `O4StrongCert t v` additionally upgrades `FanFree` and `LampingTerminalPaths.referenceKeys`
    `CoversNeeded` across ALL halting `compareRequests` schedules! -/
theorem O4StrongCert.full {t v : Term} (h : O4StrongCert t v) :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
      Explained frontCopyReader t (refInit allLAPP t) fs ∧
      FrozenHalt frontCopyReader t ∧
      frontier frontCopyReader t ∧
      NoActivePair nativeSignature z.net ∧
      FanFree z.net ∧
      ReadsRoot z.net v ∧
      LampingNeededCertificate.CoversNeeded h.closed z.net (LampingTerminalPaths.referenceKeys z) ∧
      (∃ has : Lamping.Lambda.HasNF (LampingProjection.encode t),
        NeededResultSpec.result h.closed has = LampingProjection.encode v) ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP t) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf z.net ∧
        (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
        fs'.length = fs.length ∧
        FanFree z'.net ∧
        ReadsRoot z'.net v ∧
        LampingNeededCertificate.CoversNeeded h.closed z'.net (LampingTerminalPaths.referenceKeys z')) := by
  obtain ⟨fs, z, tr, stop, ff, rd⟩ := h.witness
  have trF := trace_compareRequests_to_fires (t := t) tr
  have hFront : NativeFanFreeCleanup.front z.net = true := NativeFanFreeCleanup.front_iff.mpr (.inr ff)
  have hFH : FrozenHalt frontCopyReader t :=
    (NativeFanFreeCleanup.frozen_halt_iff frontCopyReader h.closed).mpr ⟨fs, z, trF, hFront⟩
  have hNeeded : ∃ has : Lamping.Lambda.HasNF (LampingProjection.encode t),
      NeededResultSpec.result h.closed has = LampingProjection.encode v :=
    (NeededResultSpec.graph_result_iff h.closed).mp ((LampingProjection.lampingResult_iff h.closed).mpr h.nf)
  refine ⟨fs, z, tr, SourceReportSchedules.explained trF, hFH, ⟨fs, z, trF, hFront⟩,
    stop, ff, rd, coversNeeded_of_fanFree_readsRoot h.closed h.nf tr stop ff rd, hNeeded, ?_⟩
  intro fs' z' tr' stop'
  obtain ⟨hGr, hPerm, hLen, _, _, _, hFF, hRd⟩ :=
    compareRequests_global_schedule_independence h.closed tr' tr stop' stop
  exact ⟨hGr, hPerm, hLen, hFF.mpr ff, (hRd v).mpr rd,
    coversNeeded_of_fanFree_readsRoot h.closed h.nf tr' stop' (hFF.mpr ff) ((hRd v).mpr rd)⟩

/-- Generic `O4Cert` transfer across any exact-`graphOf` trace lifting. -/
theorem O4Cert.of_trace_lift {t t' v : Term} (ct : t.Closed) (hRed : t.Reduces t')
    (h' : O4Cert t' v)
    (hLift : ∀ {fs z}, Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t') z →
      ∃ fs' z', Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP t) z' ∧
        graphOf z'.net = graphOf z.net) :
    O4Cert t v := by
  obtain ⟨fs, z, tr, stop, dpf, rd⟩ := h'.witness
  obtain ⟨fs', z', tr', hGr⟩ := hLift tr
  have wf0 := reference_compiled_wellFormed h'.closed tr.steps
  have wf1 := reference_compiled_wellFormed ct tr'.steps
  exact ⟨ct, ⟨reduces_trans hRed h'.nf.1, h'.nf.2⟩, fs', z', tr',
    noActivePair_of_graphOf_eq wf0 wf1 hGr.symm stop,
    dupPosFree_of_graphOf_eq hGr.symm dpf,
    (Readback.graphRoot_spec (graphOf z'.net) v).mpr (hGr.symm ▸ (Readback.graphRoot_spec (graphOf z.net) v).mp rd)⟩

/-- Generic `O4StrongCert` (`FanFree`) transfer across any exact-`graphOf` trace lifting. -/
theorem O4StrongCert.of_trace_lift {t t' v : Term} (ct : t.Closed) (hRed : t.Reduces t')
    (h' : O4StrongCert t' v)
    (hLift : ∀ {fs z}, Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t') z →
      ∃ fs' z', Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP t) z' ∧
        graphOf z'.net = graphOf z.net) :
    O4StrongCert t v := by
  obtain ⟨fs, z, tr, stop, ff, rd⟩ := h'.witness
  obtain ⟨fs', z', tr', hGr⟩ := hLift tr
  have wf0 := reference_compiled_wellFormed h'.closed tr.steps
  have wf1 := reference_compiled_wellFormed ct tr'.steps
  exact ⟨ct, ⟨reduces_trans hRed h'.nf.1, h'.nf.2⟩, fs', z', tr',
    noActivePair_of_graphOf_eq wf0 wf1 hGr.symm stop,
    fanFree_of_graphOf_eq hGr.symm ff,
    (Readback.graphRoot_spec (graphOf z'.net) v).mpr (hGr.symm ▸ (Readback.graphRoot_spec (graphOf z.net) v).mp rd)⟩

/-! ## Section 2: General Descriptor-Homomorphism Simulation (`CompareSimDesc`) -/

/-- Validity invariant for `FrontCopyFanHistory` descriptors (strengthening `ResidualRequests.Valid`
    to `FrontCopyFanHistory.copied` without the `if inner.front` branch). -/
structure FrontValid (t : Term) (d : ResidualRequests.Descriptor) : Prop where
  lexical : SourceForkRequests.Truth t d.base
  inhabited : ResidualRequests.InhabitedHistory d.owner
  origin : ResidualRequests.originalBinder d.owner = d.base.owner
  wellScoped : ResidualRequests.Scoped t d.owner

theorem FrontValid.initial {A : Placement} {t : Term} {n : Nat} {q : SourceForkRequests.Request}
    (h : SourceForkRequests.lookup A t n = some q) :
    FrontValid t (ResidualRequests.Descriptor.initial q) :=
  ⟨SourceForkRequests.truth h, trivial, rfl, trivial⟩

theorem FrontValid.asFront {t : Term} {d : ResidualRequests.Descriptor} (h : FrontValid t d) :
    FrontValid t d.asFront :=
  ⟨h.lexical, h.inhabited, h.origin, h.wellScoped⟩

private theorem intervalBase_inhabited {o : GroupedRequestOrigins.History} {seg : List Source.Addr}
    {h : GroupedRequestOrigins.History} (ok : ResidualRequests.InhabitedHistory h) :
    ResidualRequests.InhabitedHistory (GroupedRequestOrigins.History.intervalBase o seg h) := by
  cases h with
  | source _ => exact ok
  | copy o' s' b' =>
    change ResidualRequests.InhabitedHistory (if (o' == o && s' == seg) = true then b' else .copy o' s' b')
    split
    · exact ok.2.2
    · exact ok

private theorem intervalBase_origin (o : GroupedRequestOrigins.History) (seg : List Source.Addr)
    (h : GroupedRequestOrigins.History) :
    ResidualRequests.originalBinder (GroupedRequestOrigins.History.intervalBase o seg h) =
      ResidualRequests.originalBinder h := by
  cases h with
  | source _ => rfl
  | copy o' s' b' =>
    change ResidualRequests.originalBinder (if (o' == o && s' == seg) = true then b' else .copy o' s' b') = _
    split <;> rfl

private theorem intervalBase_scoped {t : Term} {o : GroupedRequestOrigins.History} {seg : List Source.Addr}
    {h : GroupedRequestOrigins.History} (ok : ResidualRequests.Scoped t h) :
    ResidualRequests.Scoped t (GroupedRequestOrigins.History.intervalBase o seg h) := by
  cases h with
  | source _ => exact ok
  | copy o' s' b' =>
    change ResidualRequests.Scoped t (if (o' == o && s' == seg) = true then b' else .copy o' s' b')
    split
    · exact ok.2.1
    · exact ok

theorem FrontValid.copied {t : Term} {outer inner : ResidualRequests.Descriptor}
    (hO : FrontValid t outer) (hI : FrontValid t inner) (side : Bool) :
    FrontValid t (FrontCopyFanHistory.copied outer inner side) := by
  refine ⟨hI.lexical, ?_, ?_, ?_⟩
  · refine ⟨hO.inhabited, ?_, intervalBase_inhabited hI.inhabited⟩
    cases side
    · exact hO.lexical.nonemptyLeft
    · exact hO.lexical.nonemptyRight
  · exact (intervalBase_origin ..).trans hI.origin
  · refine ⟨hO.wellScoped, intervalBase_scoped hI.wellScoped, fun s hs => ?_⟩
    rw [hO.origin]
    apply hO.lexical.lexical
    cases side
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ hs

/-- Abstract descriptor homomorphism preserving `FrontCopyFanHistory` dynamics and comparison keys
    on all descriptors satisfying a validity predicate `V`. -/
structure DescHom (V : ResidualRequests.Descriptor → Prop)
    (mapD : ResidualRequests.Descriptor → ResidualRequests.Descriptor) : Prop where
  valid_asFront : ∀ {d}, V d → V d.asFront
  valid_copied : ∀ {p n side}, V p → V n → V (FrontCopyFanHistory.copied p n side)
  map_asFront : ∀ {d}, V d → mapD d.asFront = (mapD d).asFront
  map_copied : ∀ {p n side}, V p → V n →
    mapD (FrontCopyFanHistory.copied p n side) = FrontCopyFanHistory.copied (mapD p) (mapD n) side
  key_beq : ∀ {d₁ d₂}, V d₁ → V d₂ →
    (((mapD d₁).owner, (mapD d₁).base.cut) == ((mapD d₂).owner, (mapD d₂).base.cut)) =
    ((d₁.owner, d₁.base.cut) == (d₂.owner, d₂.base.cut))

theorem DescHom.map_born {V mapD} (H : DescHom V mapD) {p n : ResidualRequests.Descriptor}
    (hp : V p) (hn : V n) (k : Nat) :
    FrontCopyFanHistory.born (mapD p) (mapD n) k = (FrontCopyFanHistory.born p n k).map mapD := by
  match k with
  | 0 => simp [FrontCopyFanHistory.born, H.map_copied hp hn]
  | 1 => simp [FrontCopyFanHistory.born, H.map_copied hp hn]
  | 2 => simp [FrontCopyFanHistory.born, H.map_asFront hp]
  | 3 => simp [FrontCopyFanHistory.born, H.map_asFront hp]
  | _ + 4 => rfl

theorem DescHom.valid_born {V mapD} (H : DescHom V mapD) {p n d : ResidualRequests.Descriptor}
    (hp : V p) (hn : V n) {k : Nat} (hb : FrontCopyFanHistory.born p n k = some d) : V d := by
  match k with
  | 0 => cases hb; exact H.valid_copied hp hn
  | 1 => cases hb; exact H.valid_copied hp hn
  | 2 => cases hb; exact H.valid_asFront hp
  | 3 => cases hb; exact H.valid_asFront hp
  | _ + 4 => cases hb

/-- Unified trace simulation under ANY descriptor homomorphism `DescHom V mapD`, relating
    `RefFire FrontCopyFanHistory.compareRequests` traces on `inner` to `outer` with exact
    action equality and exact `graphOf` equality! -/
structure CompareSimDesc (inner outer : Term)
    (V : ResidualRequests.Descriptor → Prop)
    (mapD : ResidualRequests.Descriptor → ResidualRequests.Descriptor)
    (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP inner
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP outer
  valid : ∀ m tg d, (m, tg) ∈ r.net.nodes → SoleFanAncestry.Fan tg →
    FrontCopyFanHistory.requestAt r m = some d → V d
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes → SoleFanAncestry.Fan tg →
    FrontCopyFanHistory.requestAt s (f.name m) = (FrontCopyFanHistory.requestAt r m).map mapD

theorem CompareSimDesc.step {inner outer : Term} {V mapD} (H : DescHom V mapD)
    {r s u : RefState} {f : Names} {fr : Frame}
    (sim : CompareSimDesc inner outer V mapD r s f)
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u) :
    ∃ frS v f',
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      CompareSimDesc inner outer V mapD u v f' := by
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
        cases hdp : FrontCopyFanHistory.requestAt r i with
        | none => rfl
        | some dp =>
          cases hdn : FrontCopyFanHistory.requestAt r j with
          | none => rfl
          | some dn =>
            exact H.key_beq (sim.valid i .dupPos dp live.2.1 (.inl rfl) hdp)
              (sim.valid j .dupNeg dn live.2.2.1 (.inr rfl) hdn)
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
    let stepR := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) live rule
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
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
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes := (sim.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hEqM : m = f.undo (f'.name m) := (f'.injective (by rw [hOld _ tg hmR, f.right])).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR', h]), fun h => hmj (by rw [hOld m tg hmR', h])⟩
        · exact .inr ⟨k, hk, f'.injective (hEq.trans (hNew k tg hk).symm)⟩
    have hWires' := contract_hasWire_rename sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP outer := base_preserved_step stepS sim.baseS
    refine ⟨_, v, f', stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_, ?_⟩
    · intro m tg d hmU hfan hd
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · simp only [FrontCopyFanHistory.requestAt, hBaseR'] at hd
        rw [request_preserved_step stepR hmR hmi hmj] at hd
        exact sim.valid m tg d hmR hfan (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hd)
      · simp only [FrontCopyFanHistory.requestAt, hBaseR'] at hd
        rw [request_born_step stepR k] at hd
        cases hPair : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.pairing with
        | some b' =>
          cases b' with
          | true => simp [hPair] at hd
          | false =>
            have hab : a = .dupPos ∧ b = .dupNeg := by
              change (actionOf a b _).pairing = some false at hPair
              unfold actionOf at hPair; split at hPair
              · rename_i h; simpa [Bool.and_eq_true, beq_iff_eq] using h
              · cases hPair
            obtain ⟨rfl, rfl⟩ := hab
            simp only [hPair] at hd
            obtain ⟨dp, hdp, hrest⟩ := Option.bind_eq_some_iff.mp hd
            obtain ⟨dn, hdn, hborn⟩ := Option.bind_eq_some_iff.mp hrest
            have hVp := sim.valid i .dupPos dp live.2.1 (.inl rfl)
              (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdp)
            have hVn := sim.valid j .dupNeg dn live.2.2.1 (.inr rfl)
              (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdn)
            exact H.valid_born hVp hVn hborn
        | none =>
          simp only [hPair] at hd
          by_cases ha : a = .dupPos
          · subst ha
            have hCond : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos b).action.positive = .dupPos := rfl
            simp only [hCond, ↓reduceIte] at hd
            obtain ⟨dp, hdp, rfl⟩ := Option.map_eq_some_iff.mp hd
            exact H.valid_asFront (sim.valid i .dupPos dp live.2.1 (.inl rfl)
              (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdp))
          · have hCondA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive ≠ .dupPos := ha
            simp only [hCondA, ↓reduceIte] at hd
            by_cases hb : b = .dupNeg
            · subst hb
              have hCondB : (frameOf FrontCopyFanHistory.compareRequests r i j a .dupNeg).action.negative = .dupNeg := rfl
              simp only [hCondB, ↓reduceIte] at hd
              obtain ⟨dn, hdn, rfl⟩ := Option.map_eq_some_iff.mp hd
              exact H.valid_asFront (sim.valid j .dupNeg dn live.2.2.1 (.inr rfl)
                (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdn))
            · have hCondB : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative ≠ .dupNeg := hb
              simp [hCondB] at hd
    · intro m tg hmU hfan
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR]; change FrontCopyFanHistory.requestAt v (f.name m) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_preserved_step stepS ((sim.nodes m tg).mp hmR) (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
            request_preserved_step stepR hmR hmi hmj]
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hfan
      · rw [hNew k tg hk]; change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_born_step stepS k, request_born_step stepR k]
        have hPosS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
        have hNegS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
        have hPosR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hNegR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        have hFrS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action =
            (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
        rw [hPosS, hNegS, hPosR, hNegR, hFrS]
        cases hPair : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.pairing with
        | some b' =>
          cases b' with
          | true => rfl
          | false =>
            have hab : a = .dupPos ∧ b = .dupNeg := by
              change (actionOf a b _).pairing = some false at hPair
              unfold actionOf at hPair; split at hPair
              · rename_i h; simpa [Bool.and_eq_true, beq_iff_eq] using h
              · cases hPair
            obtain ⟨rfl, rfl⟩ := hab
            have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP outer) s.past (f.name i) =
                (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past i).map mapD := by
              simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs i .dupPos live.2.1 (.inl rfl)
            have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP outer) s.past (f.name j) =
                (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past j).map mapD := by
              simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
            rw [hP, hN]
            cases hdp : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past i with
            | none => rfl
            | some dp =>
              cases hdn : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past j with
              | none => rfl
              | some dn =>
                have hVp := sim.valid i .dupPos dp live.2.1 (.inl rfl)
                  (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdp)
                have hVn := sim.valid j .dupNeg dn live.2.2.1 (.inr rfl)
                  (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdn)
                simpa using H.map_born hVp hVn k
        | none =>
          by_cases ha : a = .dupPos
          · subst ha
            have hCond : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos b).action.positive = .dupPos := rfl
            have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP outer) s.past (f.name i) =
                (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past i).map mapD := by
              simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs i .dupPos live.2.1 (.inl rfl)
            simp only [hCond, ↓reduceIte, hP]
            cases hdp : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past i with
            | none => rfl
            | some dp =>
              have hVp := sim.valid i .dupPos dp live.2.1 (.inl rfl)
                (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdp)
              simp [H.map_asFront hVp]
          · have hCondA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive ≠ .dupPos := ha
            simp only [hCondA, ↓reduceIte]
            by_cases hb : b = .dupNeg
            · subst hb
              have hCondB : (frameOf FrontCopyFanHistory.compareRequests r i j a .dupNeg).action.negative = .dupNeg := rfl
              have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP outer) s.past (f.name j) =
                  (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past j).map mapD := by
                simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
              simp only [hCondB, ↓reduceIte, hN]
              cases hdn : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP inner) r.past j with
              | none => rfl
              | some dn =>
                have hVn := sim.valid j .dupNeg dn live.2.2.1 (.inr rfl)
                  (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hdn)
                simp [H.map_asFront hVn]
            · have hCondB : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative ≠ .dupNeg := hb
              simp [hCondB]

theorem CompareSimDesc.trace {inner outer : Term} {V mapD} (H : DescHom V mapD)
    {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : CompareSimDesc inner outer V mapD r s f)
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u) :
    ∃ gs v f',
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      CompareSimDesc inner outer V mapD u v f' ∧
      graphOf v.net = graphOf u.net := by
  induction tr generalizing s f with
  | nil =>
    exact ⟨[], s, f, .nil, rfl, sim,
      (IdentityOperandReduction.graph_of_forward f sim.wfR sim.wfS sim.nodes sim.wires).symm⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step H edge
    obtain ⟨gs, z, f2, tailS, hActs, sim2, hGr⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2, hGr⟩

/-! ### Section 2B: Specialization 1 — Arbitrary Injective Address Maps (`addrMapHom`) -/

def mapRequest (τ : Source.Addr → Source.Addr) (q : SourceForkRequests.Request) :
    SourceForkRequests.Request :=
  ⟨τ q.owner, τ q.cut, q.left.map τ, q.right.map τ⟩

def mapHistory (τ : Source.Addr → Source.Addr) :
    GroupedRequestOrigins.History → GroupedRequestOrigins.History
  | .source p => .source (τ p)
  | .copy o sites b => .copy (mapHistory τ o) (sites.map τ) (mapHistory τ b)

def mapDescriptor (τ : Source.Addr → Source.Addr) (d : ResidualRequests.Descriptor) :
    ResidualRequests.Descriptor :=
  ⟨mapRequest τ d.base, mapHistory τ d.owner, d.front⟩

private theorem listMap_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hxy, htl⟩ := List.cons.inj h
      rw [hf hxy, ih htl]

theorem mapHistory_injective {τ : Source.Addr → Source.Addr} (hInj : Function.Injective τ) :
    Function.Injective (mapHistory τ) := by
  intro h₁ h₂ heq
  induction h₁ generalizing h₂ with
  | source p₁ =>
    cases h₂ with
    | source p₂ => exact congrArg GroupedRequestOrigins.History.source (hInj (GroupedRequestOrigins.History.source.inj heq))
    | copy _ _ _ => cases heq
  | copy o₁ s₁ b₁ iho ihb =>
    cases h₂ with
    | source _ => cases heq
    | copy o₂ s₂ b₂ =>
      obtain ⟨ho, hs, hb⟩ := GroupedRequestOrigins.History.copy.inj heq
      rw [iho ho, listMap_injective hInj hs, ihb hb]

/-- ANY injective `Source.Addr → Source.Addr` induces a universal `DescHom (fun _ => True) (mapDescriptor τ)`. -/
theorem addrMapHom {τ : Source.Addr → Source.Addr} (hInj : Function.Injective τ) :
    DescHom (fun _ => True) (mapDescriptor τ) where
  valid_asFront _ := trivial
  valid_copied _ _ := trivial
  map_asFront _ := rfl
  map_copied {p n side} _ _ := by
    have hGrp : (mapDescriptor τ p).group side = (p.group side).map τ := by cases side <;> rfl
    have hBase : (mapDescriptor τ p).objectBase (mapDescriptor τ n) = mapHistory τ (p.objectBase n) := by
      unfold ResidualRequests.Descriptor.objectBase
      cases hn : n.owner with
      | source a =>
        simp [mapDescriptor, hn, mapHistory, GroupedRequestOrigins.History.intervalBase]
      | copy o s b =>
        simp only [mapDescriptor, mapRequest, hn, mapHistory, GroupedRequestOrigins.History.intervalBase, ← List.map_append]
        have hEq1 : (mapHistory τ o == mapHistory τ p.owner) = (o == p.owner) :=
          Bool.eq_iff_iff.mpr (by simp [(mapHistory_injective hInj).eq_iff])
        have hEq2 : (s.map τ == (p.base.left ++ p.base.right).map τ) = (s == p.base.left ++ p.base.right) :=
          Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact (listMap_injective hInj).eq_iff)
        rw [hEq1, hEq2]; cases (o == p.owner && s == p.base.left ++ p.base.right) <;> rfl
    show mapDescriptor τ (FrontCopyFanHistory.copied p n side) =
      FrontCopyFanHistory.copied (mapDescriptor τ p) (mapDescriptor τ n) side
    simp only [FrontCopyFanHistory.copied, hGrp, hBase]
    rfl
  key_beq {d₁ d₂} _ _ := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Prod.mk.injEq, mapDescriptor, mapRequest,
      (mapHistory_injective hInj).eq_iff, hInj.eq_iff]

/-! ### Section 2C: Specialization 2 — Duplicated `church 2` Descriptor Homomorphism (`church2DescHom`) -/

/-- Check if `p` is a prefix of `a`, returning the suffix `r` when `a = p ++ r`. -/
def dropPrefix? : Source.Addr → Source.Addr → Option Source.Addr
  | [], a => some a
  | x :: ps, y :: as => if x = y then dropPrefix? ps as else none
  | _ :: _, [] => none

theorem dropPrefix_append (p r : Source.Addr) : dropPrefix? p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons x ps ih => simp [dropPrefix?, ih]

theorem dropPrefix_eq_some_iff {p a r : Source.Addr} :
    dropPrefix? p a = some r ↔ a = p ++ r := by
  induction p generalizing a with
  | nil => simp [dropPrefix?, eq_comm]
  | cons x ps ih =>
    cases a with
    | nil => simp [dropPrefix?]
    | cons y as =>
      by_cases hxy : x = y
      · subst hxy; simp [dropPrefix?, ih]
      · simp [dropPrefix?, hxy, Ne.symm hxy]

/-- First matching prefix in a list `ps` of disjoint leaf sites. -/
def dropAnyPrefix? : List Source.Addr → Source.Addr → Option (Source.Addr × Source.Addr)
  | [], _ => none
  | p :: ps, a => match dropPrefix? p a with
    | some r => some (p, r)
    | none => dropAnyPrefix? ps a

theorem dropAnyPrefix_eq_some_iff {ps : List Source.Addr} {a p r : Source.Addr}
    (hDisj : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, ∀ r₁ r₂, p₁ ++ r₁ = p₂ ++ r₂ → p₁ = p₂) :
    dropAnyPrefix? ps a = some (p, r) ↔ p ∈ ps ∧ a = p ++ r := by
  induction ps with
  | nil => simp [dropAnyPrefix?]
  | cons q qs ih =>
    have hDisj' : ∀ p₁ ∈ qs, ∀ p₂ ∈ qs, ∀ r₁ r₂, p₁ ++ r₁ = p₂ ++ r₂ → p₁ = p₂ :=
      fun p₁ h1 p₂ h2 => hDisj p₁ (.tail _ h1) p₂ (.tail _ h2)
    unfold dropAnyPrefix?
    cases hd : dropPrefix? q a with
    | some r' =>
      have ha : a = q ++ r' := dropPrefix_eq_some_iff.mp hd
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨.head _, ha⟩
      · rintro ⟨hp, ha2⟩
        have hqp : q = p := hDisj q (.head _) p hp r' r (ha.symm.trans ha2)
        subst hqp
        exact ⟨rfl, List.append_cancel_left (ha.symm.trans ha2)⟩
    | none =>
      rw [ih hDisj']
      constructor
      · rintro ⟨hp, ha⟩; exact ⟨.tail _ hp, ha⟩
      · rintro ⟨hp, ha⟩
        rcases List.mem_cons.mp hp with rfl | htl
        · rw [ha, dropPrefix_append] at hd; cases hd
        · exact ⟨htl, ha⟩

/-- Site map for duplicated `church 2` placed at disjoint leaf sites `ps`:
    addresses under any `p_r ∈ ps` (`p_r ++ tail`) map to `.arg :: tail`;
    all other addresses `a` (internal to `M`) map to `.fn :: .body :: a`. -/
def c2Site (ps : List Source.Addr) (a : Source.Addr) : Source.Addr :=
  match dropAnyPrefix? ps a with
  | some (_, r) => .arg :: r
  | none => .fn :: .body :: a

/-- History map for duplicated `church 2` placed at disjoint leaf sites `ps`:
    each leaf copy binder `.source p_r` (`p_r ∈ ps`) maps to the narrowed copy history
    `.copy (.source [.fn]) [.fn :: .body :: p_r] (.source [.arg])` born from the binder tree! -/
def c2History (ps : List Source.Addr) :
    GroupedRequestOrigins.History → GroupedRequestOrigins.History
  | .source a =>
    if a ∈ ps then
      .copy (.source [.fn]) [.fn :: .body :: a] (.source [.arg])
    else
      .source (.fn :: .body :: a)
  | .copy o sites b => .copy (c2History ps o) (sites.map (c2Site ps)) (c2History ps b)

def c2Request (ps : List Source.Addr) (q : SourceForkRequests.Request) :
    SourceForkRequests.Request :=
  ⟨c2Site ps q.owner, c2Site ps q.cut, q.left.map (c2Site ps), q.right.map (c2Site ps)⟩

def c2Descriptor (ps : List Source.Addr) (d : ResidualRequests.Descriptor) :
    ResidualRequests.Descriptor :=
  ⟨c2Request ps d.base, c2History ps d.owner, d.front⟩

/-- Key structural invariant: `c2History ps h` NEVER equals `.source [.fn]`! -/
theorem c2History_ne_source_fn (ps : List Source.Addr) (h : GroupedRequestOrigins.History) :
    c2History ps h ≠ .source [.fn] := by
  cases h with
  | source a =>
    unfold c2History; split
    · intro h; cases h
    · intro h; cases h
  | copy _ _ _ => intro h; cases h

/-- Prefix-disjointness + binder-separation property of leaf sites `ps` in a substituted term `t`:
    1. Distinct sites in `ps` are prefix-free,
    2. If a binder `b` lies inside `p ∈ ps` (`b = p ++ q`), then every use `s` bound at `b` lies
       inside that same `p` (`s = p ++ r`),
    3. If a binder `b` lies outside all `p ∈ ps`, then no use `s` bound at `b` lies inside any `p ∈ ps`. -/
structure LeafSiteSpec (t : Term) (ps : List Source.Addr) : Prop where
  disjoint : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, ∀ r₁ r₂, p₁ ++ r₁ = p₂ ++ r₂ → p₁ = p₂
  inside : ∀ p ∈ ps, ∀ q s, Source.binderAt t s = some (p ++ q) → ∃ r, s = p ++ r
  outside : ∀ b, (∀ p ∈ ps, ∀ q, b ≠ p ++ q) → ∀ s, Source.binderAt t s = some b → ∀ p ∈ ps, ∀ r, s ≠ p ++ r

theorem c2Site_inj_for_binder {t : Term} {ps : List Source.Addr} (spec : LeafSiteSpec t ps)
    {b s₁ s₂ : Source.Addr}
    (h1 : Source.binderAt t s₁ = some b) (h2 : Source.binderAt t s₂ = some b)
    (heq : c2Site ps s₁ = c2Site ps s₂) : s₁ = s₂ := by
  by_cases hb : ∃ p ∈ ps, ∃ q, b = p ++ q
  · obtain ⟨p, hp, q, rfl⟩ := hb
    obtain ⟨r₁, rfl⟩ := spec.inside p hp q s₁ h1
    obtain ⟨r₂, rfl⟩ := spec.inside p hp q s₂ h2
    have hd1 : dropAnyPrefix? ps (p ++ r₁) = some (p, r₁) :=
      (dropAnyPrefix_eq_some_iff spec.disjoint).mpr ⟨hp, rfl⟩
    have hd2 : dropAnyPrefix? ps (p ++ r₂) = some (p, r₂) :=
      (dropAnyPrefix_eq_some_iff spec.disjoint).mpr ⟨hp, rfl⟩
    simp only [c2Site, hd1, hd2, List.cons.injEq, true_and] at heq
    rw [heq]
  · have hOut : ∀ p ∈ ps, ∀ q, b ≠ p ++ q := fun p hp q hEq => hb ⟨p, hp, q, hEq⟩
    have hd1 : dropAnyPrefix? ps s₁ = none := by
      cases h : dropAnyPrefix? ps s₁ with
      | none => rfl
      | some pr =>
        obtain ⟨hp, hs⟩ := (dropAnyPrefix_eq_some_iff spec.disjoint).mp h
        exact False.elim (spec.outside b hOut s₁ h1 pr.1 hp pr.2 hs)
    have hd2 : dropAnyPrefix? ps s₂ = none := by
      cases h : dropAnyPrefix? ps s₂ with
      | none => rfl
      | some pr =>
        obtain ⟨hp, hs⟩ := (dropAnyPrefix_eq_some_iff spec.disjoint).mp h
        exact False.elim (spec.outside b hOut s₂ h2 pr.1 hp pr.2 hs)
    simp only [c2Site, hd1, hd2, List.cons.injEq, true_and] at heq
    exact heq

private theorem c2Site_list_inj {t : Term} {ps : List Source.Addr} (spec : LeafSiteSpec t ps)
    {b : Source.Addr} {s₁ s₂ : List Source.Addr}
    (h1 : ∀ s ∈ s₁, Source.binderAt t s = some b)
    (h2 : ∀ s ∈ s₂, Source.binderAt t s = some b)
    (hMap : s₁.map (c2Site ps) = s₂.map (c2Site ps)) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil => cases s₂ with | nil => rfl | cons _ _ => cases hMap
  | cons x xs ih =>
    cases s₂ with
    | nil => cases hMap
    | cons y ys =>
      obtain ⟨hxy, htl⟩ := List.cons.inj hMap
      rw [c2Site_inj_for_binder spec (h1 x List.mem_cons_self) (h2 y List.mem_cons_self) hxy,
          ih (fun s hs => h1 s (List.mem_cons_of_mem _ hs))
             (fun s hs => h2 s (List.mem_cons_of_mem _ hs)) htl]

theorem c2History_inj_scoped {t : Term} {ps : List Source.Addr} (spec : LeafSiteSpec t ps)
    {h₁ h₂ : GroupedRequestOrigins.History}
    (hs1 : ResidualRequests.Scoped t h₁) (hs2 : ResidualRequests.Scoped t h₂)
    (heq : c2History ps h₁ = c2History ps h₂) : h₁ = h₂ := by
  induction h₁ generalizing h₂ with
  | source a₁ =>
    cases h₂ with
    | source a₂ =>
      unfold c2History at heq
      by_cases h1 : a₁ ∈ ps <;> by_cases h2 : a₂ ∈ ps <;> simp only [h1, h2, ↓reduceIte] at heq
      · obtain ⟨_, hList, _⟩ := GroupedRequestOrigins.History.copy.inj heq
        have hAddr := List.cons.inj hList
        have hEqA : a₁ = a₂ := by simpa using hAddr.1
        rw [hEqA]
      · cases heq
      · cases heq
      · have hEqA := GroupedRequestOrigins.History.source.inj heq
        simp only [List.cons.injEq, true_and] at hEqA
        rw [hEqA]
    | copy o₂ s₂ b₂ =>
      unfold c2History at heq
      by_cases h1 : a₁ ∈ ps
      · simp only [h1, ↓reduceIte] at heq
        obtain ⟨hO, _, _⟩ := GroupedRequestOrigins.History.copy.inj heq
        exact False.elim (c2History_ne_source_fn ps o₂ hO.symm)
      · simp only [h1, ↓reduceIte] at heq; cases heq
  | copy o₁ s₁ b₁ iho ihb =>
    cases h₂ with
    | source a₂ =>
      unfold c2History at heq
      by_cases h2 : a₂ ∈ ps
      · simp only [h2, ↓reduceIte] at heq
        obtain ⟨hO, _, _⟩ := GroupedRequestOrigins.History.copy.inj heq
        exact False.elim (c2History_ne_source_fn ps o₁ hO)
      · simp only [h2, ↓reduceIte] at heq; cases heq
    | copy o₂ s₂ b₂ =>
      unfold c2History at heq
      obtain ⟨hO, hS, hB⟩ := GroupedRequestOrigins.History.copy.inj heq
      have eqO : o₁ = o₂ := iho hs1.1 hs2.1 hO
      have eqB : b₁ = b₂ := ihb hs1.2.1 hs2.2.1 hB
      subst eqO; subst eqB
      rw [c2Site_list_inj spec hs1.2.2 hs2.2.2 hS]

/-- **Duplicated `church 2` Descriptor Homomorphism (`church2DescHom`)**:
    for ANY substituted term `t` and prefix-disjoint leaf sites `ps` satisfying `LeafSiteSpec t ps`,
    `c2Descriptor ps` is an EXACT `DescHom (FrontValid t) (c2Descriptor ps)`! -/
theorem church2DescHom {t : Term} {ps : List Source.Addr} (spec : LeafSiteSpec t ps) :
    DescHom (FrontValid t) (c2Descriptor ps) where
  valid_asFront h := h.asFront
  valid_copied hp hn := hp.copied hn _
  map_asFront _ := rfl
  map_copied {p n side} hp hn := by
    have hGrp : (c2Descriptor ps p).group side = (p.group side).map (c2Site ps) := by cases side <;> rfl
    have hBase : (c2Descriptor ps p).objectBase (c2Descriptor ps n) = c2History ps (p.objectBase n) := by
      unfold ResidualRequests.Descriptor.objectBase
      cases hno : n.owner with
      | source a =>
        simp only [c2Descriptor, c2Request, hno, c2History, GroupedRequestOrigins.History.intervalBase]
        by_cases ha : a ∈ ps
        · simp only [ha, ↓reduceIte]
          have hNe : (GroupedRequestOrigins.History.source [.fn] == c2History ps p.owner) = false :=
            beq_eq_false_iff_ne.mpr (fun h => c2History_ne_source_fn ps p.owner h.symm)
          simp [hNe]
        · simp [ha]
      | copy o s b =>
        have hScN := hn.wellScoped; rw [hno] at hScN
        simp only [c2Descriptor, c2Request, hno, c2History, GroupedRequestOrigins.History.intervalBase, ← List.map_append]
        have hEqO : (c2History ps o == c2History ps p.owner) = (o == p.owner) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          exact ⟨c2History_inj_scoped spec hScN.1 hp.wellScoped, congrArg (c2History ps)⟩
        by_cases ho : o = p.owner
        · subst ho
          simp only [beq_self_eq_true, Bool.true_and] at hEqO ⊢
          have hEqS : (s.map (c2Site ps) == (p.base.left ++ p.base.right).map (c2Site ps)) =
              (s == p.base.left ++ p.base.right) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
            refine ⟨fun hMap => c2Site_list_inj spec hScN.2.2 ?_ hMap, congrArg _⟩
            intro u hu; rw [hp.origin]; exact hp.lexical.lexical u hu
          rw [hEqS]; cases (s == p.base.left ++ p.base.right) <;> rfl
        · have hF : (o == p.owner) = false := beq_eq_false_iff_ne.mpr ho
          rw [hF] at hEqO; rw [hEqO, hF]; rfl
    show c2Descriptor ps (FrontCopyFanHistory.copied p n side) =
      FrontCopyFanHistory.copied (c2Descriptor ps p) (c2Descriptor ps n) side
    simp only [FrontCopyFanHistory.copied, hGrp, hBase]
    rfl
  key_beq {d₁ d₂} h1 h2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Prod.mk.injEq, c2Descriptor, c2Request]
    constructor
    · rintro ⟨hO, hC⟩
      have eqO : d₁.owner = d₂.owner := c2History_inj_scoped spec h1.wellScoped h2.wellScoped hO
      have hB1 : Source.binderAt t d₁.base.cut = some (ResidualRequests.originalBinder d₁.owner) := by
        rw [h1.origin]; exact h1.lexical.lexical d₁.base.cut
          (List.mem_append_right _ (List.mem_of_mem_head? h1.lexical.cutHead))
      have hB2 : Source.binderAt t d₂.base.cut = some (ResidualRequests.originalBinder d₁.owner) := by
        rw [eqO, h2.origin]; exact h2.lexical.lexical d₂.base.cut
          (List.mem_append_right _ (List.mem_of_mem_head? h2.lexical.cutHead))
      exact ⟨eqO, c2Site_inj_for_binder spec hB1 hB2 hC⟩
    · rintro ⟨hO, hC⟩; rw [hO, hC]; exact ⟨rfl, rfl⟩

/-! ## Section 3: Unconditional Head-Erasing & Head-Linear (`Affine`) Inverse-β Expansion (`O4`) -/

/-! ### Section 3A: Compiler Fork-Relocation Helpers & Erasing (`0`-Occurrence) Head-β Expansion -/

def rootBuilder : Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩

def headBetaPrefix : Builder :=
  ⟨3, [(2, .lam), (1, .lapp), (0, .nfrcNeg)],
   [(.port 1 2, .port 2 0), (.port 0 0, .port 1 0), (.pin 0, .port 0 1)]⟩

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
    let sinks := binderSinks (emit A (p ++ [.body]) (.port s.next 2) s' b).2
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
    | erase _ => exact ⟨rfl, fun _ => rfl⟩
    | leaf _ => simp [Compiler.BinderUsePartition.Tree.uses] at huses
    | fork _ l2 _ =>
      have hpos := hb2.1; have hlen := congrArg List.length huses
      simp [Compiler.BinderUsePartition.Tree.uses] at hlen; omega
  | leaf _ =>
    cases t2 with
    | erase _ => simp [Compiler.BinderUsePartition.Tree.uses] at huses
    | leaf _ => exact ⟨rfl, fun _ => rfl⟩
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
      (opt.bind SourceForkRequests.fromOrigin).map (mapRequest (edge :: ·)) := by
  cases opt with
  | none => rfl
  | some d =>
    unfold SourceForkRequests.fromOrigin SourceForkRequests.absolute mapRequest
    cases d.right.uses <;> simp [List.map_map, Function.comp_def]

private theorem fromOrigin_of_fst (o1 o2 : Compiler.CompiledForks.Origin)
    (hown : o1.owner = o2.owner)
    (hl : o1.left.uses.map Prod.fst = o2.left.uses.map Prod.fst)
    (hr : o1.right.uses.map Prod.fst = o2.right.uses.map Prod.fst) :
    SourceForkRequests.fromOrigin o1 = SourceForkRequests.fromOrigin o2 := by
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

private theorem tree_find_mem_nodes {α : Type} (tr : Compiler.BinderUsePartition.Tree α) (k : Nat)
    (h : ∃ p, tr.find k = some p) : (k, Tag.dupNeg) ∈ tr.nodes := by
  induction tr with
  | erase _ => rcases h with ⟨_, h⟩; cases h
  | leaf _ => rcases h with ⟨_, h⟩; cases h
  | fork n l r ihl ihr =>
    rcases h with ⟨p, h⟩; simp only [Compiler.BinderUsePartition.Tree.find] at h
    by_cases hn : n = k
    · subst hn; simp [Compiler.BinderUsePartition.Tree.nodes]
    · simp only [if_neg hn] at h
      cases hl : l.find k with
      | some pl => simp [Compiler.BinderUsePartition.Tree.nodes, ihl ⟨pl, hl⟩]
      | none => rw [hl] at h; simp [Compiler.BinderUsePartition.Tree.nodes, ihr ⟨p, by simpa [Option.orElse] using h⟩]

private theorem lookup_relocate_fromOrigin_general {a b x y : Builder} {delta : Nat} {ep : Endpoint → Endpoint}
    {sink src : Endpoint} {A B : Placement} {p q : Source.Addr}
    (ren : Relocation a b (· + delta) ep) (t : Term) (id : Nat)
    (paths : Placements A B p q) (rel : Fragments a b (· + delta) ep sink x y)
    (held : InFragment sink a.next x.next src)
    (hDelta : b.next = a.next + delta)
    (hNotA : (id, Tag.dupNeg) ∉ a.nodes) (hNotB : (id + delta, Tag.dupNeg) ∉ b.nodes) :
    (Compiler.CompiledForks.lookup B (id + delta) q (ep src) y t).bind SourceForkRequests.fromOrigin =
      (Compiler.CompiledForks.lookup A id p src x t).bind SourceForkRequests.fromOrigin := by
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
      obtain ⟨_, _, _, hx, _⟩ := rel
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
    have hUsesEq := useLocations_map_fst_eq A B (p ++ [.body]) (q ++ [.body]) (.port x.next 2) (.port y.next 2) x' y' 0 body
    let bX := (emit A (p ++ [.body]) (.port x.next 2) x' body).1
    let bY := (emit B (q ++ [.body]) (.port y.next 2) y' body).1
    let sX := useLocations A (p ++ [.body]) (.port x.next 2) x' 0 body
    let sY := useLocations B (q ++ [.body]) (.port y.next 2) y' 0 body
    let outX := (emit A p src x (.lam body)).1
    let outY := (emit B q (ep src) y (.lam body)).1
    have hAllocX : Compiler.BinderUsePartition.allocated bX outX = (layout bX.next sX).nodes := by
      have hproj : sX.map Prod.snd = binderSinks (emit A (p ++ [.body]) (.port x.next 2) x' body).2 :=
        Compiler.binder_locations ..
      have hEq : bindTree bX (.port x.next 1) (sX.map Prod.snd) = outX := by rw [hproj]; rfl
      rw [← hEq]; exact Compiler.BinderUsePartition.allocated_eq Prod.snd bX (.port x.next 1) sX
    have hAllocY : Compiler.BinderUsePartition.allocated bY outY = (layout bY.next sY).nodes := by
      have hproj : sY.map Prod.snd = binderSinks (emit B (q ++ [.body]) (.port y.next 2) y' body).2 :=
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
        | some lr => exact tree_find_mem_nodes (layout bX.next sX) id ⟨lr, hfX⟩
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
        | some lr => exact tree_find_mem_nodes (layout bY.next sY) (id + delta) ⟨lr, hfY⟩
    unfold Compiler.CompiledForks.lookup; dsimp only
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
      intro s; obtain ⟨_, _, _, hx, hy, _⟩ := rel; rw [hx, hy, ren.portAt]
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
      obtain ⟨_, _, _, hx, _⟩ := rel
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
      change fX.next = x'.next + k2 at hx2; change fY.next = y'.next + k2 at hy2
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
          have haLeX : a.next ≤ x.next := by obtain ⟨_, _, _, hx0, _⟩ := rel; omega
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
          have hEqM : m = id := by omega
          subst hEqM
          exact .inl hm
        · exact False.elim (hNotB hB)
      · rintro (hNs | hA)
        · exact .inl (List.mem_map.mpr ⟨(id, .dupNeg), hNs, rfl⟩)
        · exact False.elim (hNotA hA)
    have hfreshArg : InFragment sink a.next fX.next (.port x.next 1) := by
      obtain ⟨_, _, _, hx0, _⟩ := rel
      obtain ⟨_, _, _, hx1, _⟩ := hrel'
      obtain ⟨_, _, _, hx2, _⟩ := hEmitF.1
      change fX.next = x'.next + _ at hx2
      have hxLt : x.next < x'.next := Nat.lt_succ_self _
      exact .inr ⟨x.next, 1, rfl, by omega, by omega⟩
    unfold Compiler.CompiledForks.lookup; dsimp only; simp only [← hTag]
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

/-- Endpoint map shifting `rootBuilder` into `headBetaPrefix` for the body `M` of `(λx. M) N`. -/
def bodyEntry : Endpoint → Endpoint
  | .port 0 _ => .port 2 2
  | .port n s => .port (n + 2) s
  | .pin k => .pin k

theorem sourceForkLookup_headBeta_body_shift {M N : Term} {i : Nat}
    (hMem : (i, Tag.dupNeg) ∈ (compileRoot allLAPP M).nodes) :
    SourceForkRequests.lookup allLAPP (.app (.lam M) N) (i + 2) =
      (SourceForkRequests.lookup allLAPP M i).map (mapRequest (fun p => .fn :: .body :: p)) := by
  have hiPos : 0 < i := by
    cases i with
    | succ _ => exact Nat.zero_lt_succ _
    | zero =>
      have ext := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder M
      have h0 : (0, Tag.nfrcNeg) ∈ (compileRoot allLAPP M).nodes :=
        List.mem_reverse.mpr (ext.nodes (by simp [rootBuilder]))
      have hInv := emit_bounds allLAPP [] (.port 0 0) rootBuilder M (by simp [rootBuilder])
      -- `(0, dupNeg)` can never be in `compileRoot` because `0` is `.nfrcNeg`
      have hNot0 : (0, Tag.dupNeg) ∉ (emit allLAPP [] (.port 0 0) rootBuilder M).1.nodes := by
        intro h; rcases hInv.2.2 _ h with hIn | hGe
        · simp [rootBuilder] at hIn
        · simp [rootBuilder] at hGe
      exact False.elim (hNot0 (List.mem_reverse.mp hMem))
  have ren : Relocation rootBuilder headBetaPrefix (· + 2) bodyEntry := by
    constructor
    · intro k; change 1 + k + 2 = 3 + k; omega
    · intro k s; change bodyEntry (.port (1 + k) s) = .port (3 + k) s; simp [bodyEntry]; omega
  have hRel : Fragments rootBuilder headBetaPrefix (· + 2) bodyEntry (.port 0 0)
      rootBuilder headBetaPrefix := ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
  have hNotA : (i, Tag.dupNeg) ∉ rootBuilder.nodes := by simp [rootBuilder]
  have hNotB : (i + 2, Tag.dupNeg) ∉ headBetaPrefix.nodes := by simp [headBetaPrefix]
  have hL := lookup_relocate_fromOrigin_general ren M i (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.fn, .body]) (fun _ => rfl) hRel (.inl rfl) rfl hNotA hNotB
  have hFragM := (Compiler.IdentityOperandEmission.emit_relocate ren (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.fn, .body]) (fun _ => rfl) M (.port 0 0)).1
  obtain ⟨_, nsM, _, _, _, xnM, ynM, _, _, _, _⟩ := hFragM
  have hInNs : (i, Tag.dupNeg) ∈ nsM := by
    have hm : (i, Tag.dupNeg) ∈ (emit allLAPP [] (.port 0 0) rootBuilder M).1.nodes := List.mem_reverse.mp hMem
    rw [xnM, List.mem_append] at hm
    exact hm.resolve_right hNotA
  have hInBody : (i + 2, Tag.dupNeg) ∈ (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).1.nodes := by
    change (i + 2, Tag.dupNeg) ∈ (emit allLAPP [.fn, .body] (bodyEntry (.port 0 0)) headBetaPrefix M).1.nodes
    rw [ynM, List.mem_append]
    exact .inl (List.mem_map.mpr ⟨(i, .dupNeg), hInNs, rfl⟩)
  have hBindExt := Compiler.CompiledForks.bind_extends (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).1
    (.port 2 1) (binderSinks (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).2)
  have hInLam : (i + 2, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).1.nodes :=
    hBindExt.nodes hInBody
  have hNotAlloc : (i + 2, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated
      (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).1
      (emit allLAPP [.fn] (.port 1 2) ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).1 := by
    intro hA
    have hbM := emit_bounds allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M (by
      intro z hz; simp [headBetaPrefix] at hz; rcases hz with rfl | rfl | rfl <;> decide)
    let b0 := (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).1
    have hLt : i + 2 < b0.next := hbM.1 _ hInBody
    let sinks := binderSinks (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).2
    have hSpec := Compiler.BinderUsePartition.layout_spec b0.next sinks
    have hEqA : Compiler.BinderUsePartition.allocated b0
        (emit allLAPP [.fn] (.port 1 2) ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).1 =
        (layout b0.next sinks).nodes := by
      simpa [List.map_id] using Compiler.BinderUsePartition.allocated_eq (fun e : Endpoint => e) b0 (.port 2 1) sinks
    rw [hEqA] at hA
    have hMemR : i + 2 ∈ ((layout b0.next sinks).nodes.map Prod.fst).reverse :=
      List.mem_reverse.mpr (List.mem_map.mpr ⟨(i + 2, .dupNeg), hA, rfl⟩)
    rw [hSpec.2.2, List.mem_range'] at hMemR
    obtain ⟨_, _, hEq⟩ := hMemR; omega
  unfold SourceForkRequests.lookup Compiler.CompiledForks.rootLookup
  change ((if (i + 2, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).1.nodes then
      (Compiler.CompiledForks.lookup allLAPP (i + 2) [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).map
        (fun d => { d with owner := .fn :: d.owner })
    else _).bind SourceForkRequests.fromOrigin) =
    ((Compiler.CompiledForks.lookup allLAPP i [] (.port 0 0) rootBuilder M).bind
      SourceForkRequests.fromOrigin).map (mapRequest (fun p => .fn :: .body :: p))
  rw [if_pos hInLam, bind_fromOrigin_under]
  have hStepLam : (Compiler.CompiledForks.lookup allLAPP (i + 2) [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).bind SourceForkRequests.fromOrigin =
      ((Compiler.CompiledForks.lookup allLAPP (i + 2) [.fn, .body] (bodyEntry (.port 0 0)) headBetaPrefix M).bind
        SourceForkRequests.fromOrigin).map (mapRequest (Branch.body :: ·)) := by
    change ((if (i + 2, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated
        (emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).1
        (emit allLAPP [.fn] (.port 1 2) ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).1 then _
      else (Compiler.CompiledForks.lookup allLAPP (i + 2) [.fn, .body] (bodyEntry (.port 0 0)) headBetaPrefix M).map
        (fun d => { d with owner := .body :: d.owner })).bind SourceForkRequests.fromOrigin) = _
    rw [if_neg hNotAlloc, bind_fromOrigin_under]
  rw [hStepLam, hL, Option.map_map]
  cases (Compiler.CompiledForks.lookup allLAPP i [] (.port 0 0) rootBuilder M).bind SourceForkRequests.fromOrigin with
  | none => rfl
  | some q => simp [Function.comp_def, mapRequest, List.map_map]

/-- Exact ID-preserving simulation of erasing `FrozenGarbage.net N` inside `afterBeta M N` while
    keeping every node, wire, and `FrontCopyFanHistory.requestAt` of `M` completely untouched! -/
private structure DeadClearSim (M N : Term) (rDead : RefState) (sLive : RefState) (f : Names) : Prop where
  wfD : rDead.net.WellFormed nativeSignature []
  wfS : sLive.net.WellFormed nativeSignature [.neg]
  disj : ∀ m tg₁ k tg₂, (m, tg₁) ∈ rDead.net.nodes → (k, tg₂) ∈ (compileRoot allLAPP M).nodes →
    f.name m ≠ FrozenDiscardComponents.bodyName M N k
  nodes : ∀ n tg, (n, tg) ∈ sLive.net.nodes ↔
    (∃ m, (m, tg) ∈ rDead.net.nodes ∧ f.name m = n) ∨
    (∃ k, (k, tg) ∈ (compileRoot allLAPP M).nodes ∧ FrozenDiscardComponents.bodyName M N k = n)
  wiresDead : ∀ x y, rDead.net.HasWire x y →
    sLive.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  wiresLive : ∀ x y, (compileRoot allLAPP M).HasWire x y →
    sLive.net.HasWire (renameEndpoint (FrozenDiscardComponents.bodyName M N) x)
      (renameEndpoint (FrozenDiscardComponents.bodyName M N) y)
  baseS : (fun id => (SourcePlacementRecovery.fork? sLive id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP (.app (.lam M) N)
  reqsLive : ∀ k, (k, Tag.dupNeg) ∈ (compileRoot allLAPP M).nodes →
    FrontCopyFanHistory.requestAt sLive (FrozenDiscardComponents.bodyName M N k) =
      (FrontCopyFanHistory.requestAt (refInit allLAPP M) k).map (mapDescriptor (fun p => .fn :: .body :: p))

private theorem DeadClearSim.init {M N : Term} (hM : M.Closed) (hN : N.Closed) :
    ∃ φ : Names, DeadClearSim M N (FrozenGarbage.startErase N) (FrozenHeadBeta.afterBeta M N) φ := by
  obtain ⟨fr⟩ := FrozenDiscardComponents.framing hM N
  let gD := FrozenGarbage.net N
  let gM := compileRoot allLAPP M
  have wfD := FrozenGarbage.wellFormed hN
  have wfS := reference_compiled_wellFormed (FrozenDiscardComponents.closedSource hM hN)
    (FrozenHeadBeta.trace FrontCopyFanHistory.compareRequests (FrozenDiscardComponents.closedSource hM hN)).1.steps
  have hBaseS := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP)
    (FrozenDiscardComponents.closedSource hM hN)
    (FrozenHeadBeta.trace FrontCopyFanHistory.compareRequests (FrozenDiscardComponents.closedSource hM hN)).1.steps
  let eOff := FrozenDiscardComponents.eraser M
  let xs := gD.nodes.map Prod.fst
  have hXsNodup : xs.Nodup := ReachableNodeIds.of_wellFormed wfD
  have hDstNodup : (xs.map (· + eOff)).Nodup := by
    have go : ∀ l : List Nat, l.Nodup → (l.map (· + eOff)).Nodup := by
      intro l; induction l with
      | nil => intro _; exact .nil
      | cons x l ih =>
        intro hnd; obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl⟩
        intro hm; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
        exact hx ((Nat.add_right_cancel hEq) ▸ hy)
    exact go xs hXsNodup
  obtain ⟨φ, hφ⟩ := ResidualAllocation.extend_names xs id (· + eOff) (by simpa using hXsNodup) hDstNodup
  have hφAt : ∀ m tg, (m, tg) ∈ gD.nodes → φ.name m = FrozenDiscardComponents.argName M m := fun m tg hm =>
    hφ m (List.mem_map.mpr ⟨(m, tg), hm, rfl⟩)
  have hRenD : ∀ e, e ∈ FanNativeWires.ends gD.wires →
      renameEndpoint φ.name e = renameEndpoint (FrozenDiscardComponents.argName M) e := by
    intro e he; cases e with
    | pin _ => rfl
    | port m s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfD).declared he
      simp [renameEndpoint, hφAt m tg hm]
  have hBodyPos : ∀ k tg, (k, tg) ∈ gM.nodes → k ≠ 0 →
      FrozenDiscardComponents.bodyName M N k = k + 2 ∧ k + 2 < eOff := by
    intro k tg hk hk0
    rw [fr.bodyNodes, List.mem_reverse, List.mem_append] at hk
    rcases hk with hIn | hRoot
    · exact ⟨by simp [FrozenDiscardComponents.bodyName, hk0], (fr.bodyIds _ hIn).2⟩
    · simp [IdentityOperandReduction.rootBuilder, hk0] at hRoot
  have hArgRange : ∀ m tg, (m, tg) ∈ gD.nodes →
      eOff ≤ FrozenDiscardComponents.argName M m ∧ FrozenDiscardComponents.argName M m < FrozenHeadBeta.base M N := by
    intro m tg hm
    rw [fr.argNodes, List.mem_reverse, List.mem_append] at hm
    rcases hm with hIn | hSeed
    · exact ⟨by simp [FrozenDiscardComponents.argName, eOff], (fr.argIds _ hIn).2⟩
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ tg = .eraNeg := by simpa [FrozenGarbage.seed] using hSeed
      exact ⟨by simp [FrozenDiscardComponents.argName, eOff], by simpa [FrozenDiscardComponents.argName] using (FrozenDiscardComponents.eraser_bounds fr).2⟩
  refine ⟨φ, wfD, wfS, ?_, ?_, ?_, ?_, hBaseS, ?_⟩
  · intro m tg1 k tg2 hm hk
    rw [hφAt m tg1 hm]
    have hR := hArgRange m tg1 hm
    by_cases hk0 : k = 0
    · subst hk0; simp [FrozenDiscardComponents.bodyName]; omega
    · have hB := hBodyPos k tg2 hk hk0; omega
  · intro n tg
    rw [FrozenDiscardComponents.nodes fr, or_comm]
    constructor
    · rintro (⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact .inl ⟨m, hm, hφAt m tg hm⟩
      · exact .inr ⟨k, hk, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact .inl ⟨m, hm, (hφAt m tg hm).symm⟩
      · exact .inr ⟨k, hk, rfl⟩
  · intro x y hxy
    rw [hRenD x (FanNativeWires.end_of_wire hxy), hRenD y (FanNativeWires.end_of_wire hxy.symm)]
    exact FrozenDiscardComponents.argWires fr hM hN hxy
  · intro x y hxy
    exact FrozenDiscardComponents.bodyWires fr hM hN hxy
  · intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      have wfM := compileRoot_wellFormed allLAPP M hM
      have ext := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder M
      have h0 : (0, Tag.nfrcNeg) ∈ gM.nodes := List.mem_reverse.mpr (ext.nodes (by simp [rootBuilder]))
      cases (FanNativeWires.Regular.of_wellFormed wfM).tag_eq hk h0
    have hB := hBodyPos k .dupNeg hk hk0
    rw [hB.1]
    have hBaseM := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hM (k := 0) .nil
    have hInitNode : (k + 2, Tag.dupNeg) ∈ (FrozenHeadBeta.initial M N).net.nodes := by
      have hkInBn : (k, Tag.dupNeg) ∈ fr.bn := by
        rw [fr.bodyNodes, List.mem_reverse, List.mem_append] at hk
        exact hk.resolve_right (by simp [IdentityOperandReduction.rootBuilder, hk0])
      rw [fr.allNodes, List.mem_reverse, List.mem_append]
      exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨(k, .dupNeg), hkInBn, rfl⟩)))
    have hLtBase : k + 2 < FrozenHeadBeta.base M N := (FrozenHeadBeta.initial M N).net.lt_nextId_of_mem hInitNode
    have hTwo := FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests
      (FrozenDiscardComponents.closedSource hM hN)
    have hInRot : (k + 2, Tag.dupNeg) ∈ (FrozenHeadBeta.rotated M N).net.nodes :=
      contract_retains_node hInitNode (by omega) (by omega)
    have hPres2 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) N))
      hTwo.2 hInRot (by change k + 2 ≠ 2; omega) (by change k + 2 ≠ FrozenHeadBeta.base M N; omega)
    have hPres1 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) N))
      hTwo.1 hInitNode (by change k + 2 ≠ 1; omega) (by change k + 2 ≠ 0; omega)
    unfold FrontCopyFanHistory.requestAt
    rw [hBaseS, hBaseM]
    change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam M) N))
      (FrozenHeadBeta.afterBeta M N).past (k + 2) = _
    rw [hPres2, hPres1]
    simp only [FrontCopyFanHistory.history, FrozenHeadBeta.initial, refInit]
    rw [sourceForkLookup_headBeta_body_shift hk]
    cases SourceForkRequests.lookup allLAPP M k <;> rfl

private theorem DeadClearSim.step {M N : Term} {o : Oracle} {r u s : RefState} {f : Names} {fr : Frame}
    (hM : M.Closed) (sim : DeadClearSim M N r s f)
    (edge : RefFire o r fr u) (hPlain : fr.action.pairing = none) :
    ∃ frS v f', RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧ DeadClearSim M N u v f' := by
  cases edge with
  | @fire i j a b rhs live rule =>
    have hNotFan : ¬ (a = .dupPos ∧ b = .dupNeg) := by
      rintro ⟨rfl, rfl⟩; simp [frameOf, actionOf] at hPlain
    have hiS : (f.name i, a) ∈ s.net.nodes := (sim.nodes _ _).mpr (.inl ⟨i, live.2.1, rfl⟩)
    have hjS : (f.name j, b) ∈ s.net.nodes := (sim.nodes _ _).mpr (.inl ⟨j, live.2.2.1, rfl⟩)
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), hiS, hjS, live.2.2.2.1, live.2.2.2.2.1, sim.wiresDead _ _ live.2.2.2.2.2⟩
    have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := fun b1 b2 => by
      cases b1 <;> cases b2 <;> first | rfl | exact oracle_irrelevant_off_fans a b hNotFan | exact (oracle_irrelevant_off_fans a b hNotFan).symm
    have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs :=
      (hIndep _ _).trans rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (o r i j) := by
      have hbf : (a == .dupPos && b == .dupNeg) = false := by
        cases a <;> cases b <;> first | rfl | exact (hNotFan ⟨rfl, rfl⟩).elim
      simp [actionOf, hbf]
    let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs,
      frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b :: s.past⟩
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes _ _).mpr (.inl ⟨m, hm, rfl⟩)))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    have hDisj' : ∀ m tg₁ k tg₂, (m, tg₁) ∈ (contract nativeSignature r.net i j a b rhs).nodes →
        (k, tg₂) ∈ (compileRoot allLAPP M).nodes → f'.name m ≠ FrozenDiscardComponents.bodyName M N k := by
      intro m tg1 k tg2 hm hk
      rw [FanExchangeGraph.contract_member] at hm
      rcases hm with ⟨hmR, _, _⟩ | ⟨q, hq, rfl⟩
      · rw [hOld m tg1 hmR]; exact sim.disj m tg1 k tg2 hmR hk
      · rw [hNew q tg1 hq]
        have hInS : (FrozenDiscardComponents.bodyName M N k, tg2) ∈ s.net.nodes :=
          (sim.nodes _ _).mpr (.inr ⟨k, hk, rfl⟩)
        exact (s.net.fresh_disjoint hInS q).symm
    have hNodes' : ∀ n tg, (n, tg) ∈ v.net.nodes ↔
        (∃ m, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ∧ f'.name m = n) ∨
        (∃ k, (k, tg) ∈ (compileRoot allLAPP M).nodes ∧ FrozenDiscardComponents.bodyName M N k = n) := by
      intro n tg
      change (n, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes ↔ _
      rw [FanExchangeGraph.contract_member]
      constructor
      · rintro (⟨hnS, hni, hnj⟩ | ⟨q, hq, rfl⟩)
        · rcases (sim.nodes n tg).mp hnS with ⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩
          · refine .inl ⟨m, contract_retains_node hm (fun h => hni (congrArg f.name h))
              (fun h => hnj (congrArg f.name h)), hOld m tg hm⟩
          · exact .inr ⟨k, hk, rfl⟩
        · exact .inl ⟨r.net.nextId + q, List.mem_append_right _ (List.mem_map.mpr ⟨(q, tg), hq, rfl⟩), hNew q tg hq⟩
      · rintro (⟨m, hm, rfl⟩ | ⟨k, hk, rfl⟩)
        · rw [FanExchangeGraph.contract_member] at hm
          rcases hm with ⟨hmR, hmi, hmj⟩ | ⟨q, hq, rfl⟩
          · rw [hOld m tg hmR]
            exact .inl ⟨(sim.nodes _ _).mpr (.inl ⟨m, hmR, rfl⟩), fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩
          · rw [hNew q tg hq]; exact .inr ⟨q, hq, rfl⟩
        · exact .inl ⟨(sim.nodes _ _).mpr (.inr ⟨k, hk, rfl⟩),
            (sim.disj i a k tg live.2.1 hk).symm, (sim.disj j b k tg live.2.2.1 hk).symm⟩
    have hWiresDead' : ∀ x y, (contract nativeSignature r.net i j a b rhs).HasWire x y →
        v.net.HasWire (renameEndpoint f'.name x) (renameEndpoint f'.name y) := by
      -- exact same Walk lift on boundary [] → [.neg]
      let hMapJoint : Joint → Joint := fun
        | .socket k => .socket k
        | .outer e => .outer (renameEndpoint f'.name e)
      have hRenEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends r.net.wires →
          renameEndpoint f'.name e = renameEndpoint f.name e := by
        intro e he; cases e with
        | pin _ => rfl
        | port m s =>
          obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed sim.wfD).declared he
          simp [renameEndpoint, hOld m tg hm]
      have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends r.net.wires →
          oldEnd i j (nativeSignature.aux a).length e = some x →
          oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (renameEndpoint f.name e) = some (hMapJoint x) := by
        intro e x he hx; cases e with
        | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
        | port m s =>
          cases s with
          | zero =>
            by_cases hmi : m = i
            · subst hmi; simp [oldEnd] at hx
            · by_cases hmj : m = j
              · subst hmj; simp [oldEnd, hmi] at hx
              · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
                have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
                simp [oldEnd, hmi, hmj] at hx; cases hx
                have hEqEnd := hRenEnd he
                simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
                exact (Endpoint.port.inj hEqEnd).1.symm
          | succ s' =>
            by_cases hmi : m = i
            · subst hmi; simp [oldEnd] at hx; cases hx; simp [renameEndpoint, oldEnd, hMapJoint]
            · by_cases hmj : m = j
              · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
                subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [renameEndpoint, oldEnd, hji, hMapJoint]
              · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
                have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
                simp [oldEnd, hmi, hmj] at hx; cases hx
                have hEqEnd := hRenEnd he
                simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
                exact (Endpoint.port.inj hEqEnd).1.symm
      have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
          newEnd s.net.nextId e = hMapJoint (newEnd r.net.nextId e) := by
        intro e he; cases e with
        | pin _ => rfl
        | port k _ =>
          obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed hTyped).declared he
          simp [newEnd, hMapJoint, renameEndpoint, hNew k tg hm]
      intro x y hxy
      obtain ⟨hne, walk⟩ := (hasWire_iff sim.wfD live hTyped x y).mp hxy
      apply (hasWire_iff sim.wfS liveS hTyped _ _).mpr
      refine ⟨fun eq => hne (renameEndpoint_inj f' eq), ?_⟩
      let wsG := staged nativeSignature r.net i j a rhs
      let wsH := staged nativeSignature s.net (f.name i) (f.name j) a rhs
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
              simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
              have hwH := sim.wiresDead e1 e2 (.inl hmem)
              have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) ho1
              have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) ho2
              refine hwH.elim (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
                (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                  change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
        · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          rw [← hNewEnd (FanNativeWires.end_of_wire (.inl hmem)), ← hNewEnd (FanNativeWires.end_of_wire (.inr hmem))]
          exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
      have hWalk : ∀ {u v : Joint}, Walk wsG u v → Walk wsH (hMapJoint u) (hMapJoint v) := by
        intro u v w; induction w with
        | refl _ => exact .refl _
        | edge m => exact hEdge m
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact hWalk walk
    have hWiresLive' : ∀ x y, (compileRoot allLAPP M).HasWire x y →
        v.net.HasWire (renameEndpoint (FrozenDiscardComponents.bodyName M N) x)
          (renameEndpoint (FrozenDiscardComponents.bodyName M N) y) := by
      have wfM := compileRoot_wellFormed allLAPP M hM
      have hAway : ∀ e, e ∈ FanNativeWires.ends (compileRoot allLAPP M).wires →
          (renameEndpoint (FrozenDiscardComponents.bodyName M N) e).away (f.name i) (f.name j) := by
        intro e he; cases e with
        | pin _ => trivial
        | port k _ =>
          obtain ⟨tg, hk, _⟩ := (FanNativeWires.Regular.of_wellFormed wfM).declared he
          exact ⟨(sim.disj i a k tg live.2.1 hk).symm, (sim.disj j b k tg live.2.2.1 hk).symm⟩
      intro x y hxy
      exact (sim.wiresLive x y hxy).elim
        (fun w => .inl (contract_retains_wire w (hAway x (FanNativeWires.end_of_wire hxy)) (hAway y (FanNativeWires.end_of_wire hxy.symm))))
        (fun w => .inr (contract_retains_wire w (hAway y (FanNativeWires.end_of_wire hxy.symm)) (hAway x (FanNativeWires.end_of_wire hxy))))
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP (.app (.lam M) N) := base_preserved_step stepS sim.baseS
    refine ⟨_, v, f', stepS, hActEq, contract_wellFormed sim.wfD live hTyped,
      contract_wellFormed sim.wfS liveS hTyped, hDisj', hNodes', hWiresDead', hWiresLive', hBaseS', ?_⟩
    intro k hk
    have hkS : (FrozenDiscardComponents.bodyName M N k, Tag.dupNeg) ∈ s.net.nodes :=
      (sim.nodes _ _).mpr (.inr ⟨k, hk, rfl⟩)
    have hNe1 : FrozenDiscardComponents.bodyName M N k ≠ (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId :=
      (sim.disj i a k .dupNeg live.2.1 hk).symm
    have hNe2 : FrozenDiscardComponents.bodyName M N k ≠ (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId :=
      (sim.disj j b k .dupNeg live.2.2.1 hk).symm
    change FrontCopyFanHistory.requestAt v (FrozenDiscardComponents.bodyName M N k) = _
    simp only [FrontCopyFanHistory.requestAt, hBaseS']
    rw [request_preserved_step stepS hkS hNe1 hNe2]
    simpa only [FrontCopyFanHistory.requestAt, sim.baseS] using sim.reqsLive k hk

private theorem DeadClearSim.trace {M N : Term} {o : Oracle} {r u s : RefState} {f : Names} {fs : List Frame}
    (hM : M.Closed) (sim : DeadClearSim M N r s f)
    (tr : Trace (RefFire o) fs r u) (hPlain : ∀ fr ∈ fs, fr.action.pairing = none) :
    ∃ gs v f', Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧ DeadClearSim M N u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step hM edge (hPlain _ List.mem_cons_self)
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1 (fun x hx => hPlain x (List.mem_cons_of_mem _ hx))
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

/-- **Erasing Head-β Trace Lifting (`erasing_head_beta_trace_lift`)**:
    for ANY closed body `M` (with arbitrary `COMM`s!), ANY closed operand `N` (even diverging `Ω`!),
    and ANY `FrontCopyFanHistory.compareRequests` trace `tr` on `M`, `(.app (.lam M) N)` admits a
    direct `compareRequests` trace with exact `+ DiscardedArgumentReference.overhead N` steps,
    exact same `COMM` and `ANN` counts, and identical `graphOf`! -/
theorem erasing_head_beta_trace_lift {M N : Term} (hM : M.Closed) (hN : N.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP M) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (.app (.lam M) N)) z' ∧
      fs'.length = DiscardedArgumentReference.overhead N + fs.length ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        fs.countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net := by
  have cSrc := FrozenDiscardComponents.closedSource hM hN
  have trHead := (FrozenHeadBeta.trace FrontCopyFanHistory.compareRequests cSrc).1
  obtain ⟨⟨uG, foundG⟩, allRunsG⟩ := FrozenGarbage.cleanup hN (FixedReference.oracle false)
  obtain ⟨⟨_, _, pathG⟩, normG⟩ := ReferenceDriver.sound foundG
  obtain ⟨vG, fsG, _, hEmptyG, trG, hErasersG⟩ := allRunsG _ (.finite pathG normG)
  have hPlainG : ∀ f ∈ fsG, f.action.pairing = none := by
    have go : ∀ {a b : RefState} {es : List Frame},
        Trace (RefFire (FixedReference.oracle false)) es a b →
        (∀ f ∈ es, f.action.positive = .eraPos ∨ f.action.negative = .eraNeg) →
        ∀ f ∈ es, f.action.pairing = none := by
      intro a b es t; induction t with
      | nil => simp
      | cons edge _ ih =>
        intro hOnly f hf; rcases List.mem_cons.mp hf with rfl | tl
        · cases edge with
          | @fire _ _ pa pb _ _ _ =>
            rcases hOnly _ List.mem_cons_self with h1 | h2
            · change pa = .eraPos at h1; subst h1; rfl
            · change pb = .eraNeg at h2; subst h2; cases pa <;> rfl
        · exact ih (fun x hx => hOnly x (List.mem_cons_of_mem _ hx)) f tl
    exact go trG hErasersG
  have hBalance := ErasureRegion.wire_balance (FrozenGarbage.wellFormed hN)
    (r := FrozenGarbage.startErase N) (fun _ _ _ _ live => .inr (FrozenGarbage.active_eraser hN live).2) trG.steps
  have hLenG : fsG.length = (FrozenGarbage.net N).wires.length := by
    simpa [hEmptyG, FrozenGarbage.startErase] using hBalance
  obtain ⟨φ0, sim0⟩ := DeadClearSim.init hM hN
  obtain ⟨gsErase, sMid, fMid, trErase, hActsErase, simMid⟩ := sim0.trace hM trG hPlainG
  have hLenErase : gsErase.length = (FrozenGarbage.net N).wires.length := by
    have := congrArg List.length hActsErase; simpa [hLenG] using this
  have hPlainErase : ∀ f ∈ gsErase, f.action.pairing = none := by
    intro f hf
    have hIn : f.action ∈ fsG.map Frame.action := hActsErase ▸ List.mem_map_of_mem hf
    obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hIn
    rw [← hEq]; exact hPlainG g hg
  -- Now build `CompareSimDesc` from `refInit allLAPP M` to `sMid`!
  let gM := compileRoot allLAPP M
  have wfM := compileRoot_wellFormed allLAPP M hM
  obtain ⟨fr⟩ := FrozenDiscardComponents.framing hM N
  have hBodyInj : ∀ i a, (i, a) ∈ gM.nodes → ∀ j d, (j, d) ∈ gM.nodes →
      FrozenDiscardComponents.bodyName M N i = FrozenDiscardComponents.bodyName M N j → i = j := by
    have hBodyRange : ∀ {k tg}, (k, tg) ∈ gM.nodes →
        (k = 0 ∧ FrozenDiscardComponents.bodyName M N k = FrozenHeadBeta.base M N + 1) ∨
        (0 < k ∧ FrozenDiscardComponents.bodyName M N k = k + 2 ∧ k + 2 < FrozenDiscardComponents.eraser M) := by
      intro k tg hk
      by_cases z : k = 0
      · subst z; exact .inl ⟨rfl, rfl⟩
      · rw [fr.bodyNodes, List.mem_reverse, List.mem_append] at hk
        rcases hk with ins | bad
        · exact .inr ⟨Nat.pos_of_ne_zero z, by simp [FrozenDiscardComponents.bodyName, z], (fr.bodyIds _ ins).2⟩
        · simp [IdentityOperandReduction.rootBuilder, z] at bad
    intro i a hi j d hj hEq
    have hHigh := (FrozenDiscardComponents.eraser_bounds fr).2
    rcases hBodyRange hi with ⟨rfl, h1⟩ | ⟨_, h1, hlt1⟩ <;>
      rcases hBodyRange hj with ⟨rfl, h2⟩ | ⟨_, h2, hlt2⟩ <;> omega
  let xs := gM.nodes.map Prod.fst
  have hXsNodup : xs.Nodup := ReachableNodeIds.of_wellFormed wfM
  have hDstNodup : (xs.map (FrozenDiscardComponents.bodyName M N)).Nodup := by
    have hInjOn : ∀ a ∈ xs, ∀ b ∈ xs, FrozenDiscardComponents.bodyName M N a = FrozenDiscardComponents.bodyName M N b → a = b := by
      intro a ha b hb hEq
      obtain ⟨⟨_, ta⟩, hma, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨_, tb⟩, hmb, rfl⟩ := List.mem_map.mp hb
      exact hBodyInj _ ta hma _ tb hmb hEq
    have go : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l,
        FrozenDiscardComponents.bodyName M N a = FrozenDiscardComponents.bodyName M N b → a = b) →
        (l.map (FrozenDiscardComponents.bodyName M N)).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact .nil
      | cons x l ih =>
        intro hnd hinj; obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        intro hm; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
        exact hx ((hinj y (.tail _ hy) x (.head _) hEq) ▸ hy)
    exact go xs hXsNodup hInjOn
  obtain ⟨ψ, hψ⟩ := ResidualAllocation.extend_names xs id (FrozenDiscardComponents.bodyName M N)
    (by simpa using hXsNodup) hDstNodup
  have hψAt : ∀ k tg, (k, tg) ∈ gM.nodes → ψ.name k = FrozenDiscardComponents.bodyName M N k := fun k tg hk =>
    hψ k (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
  have hBaseM := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hM (k := 0) .nil
  have hSimMid : CompareSimDesc M (.app (.lam M) N) (fun _ => True)
      (mapDescriptor (fun p => .fn :: .body :: p)) (refInit allLAPP M) sMid ψ := by
    refine ⟨wfM, simMid.wfS, ?_, ?_, hBaseM, simMid.baseS, fun _ _ _ _ _ _ => trivial, ?_⟩
    · intro k tg; constructor
      · intro hk; rw [hψAt k tg hk]; exact (simMid.nodes _ _).mpr (.inr ⟨k, hk, rfl⟩)
      · intro hkS
        rcases (simMid.nodes _ _).mp hkS with ⟨_, hmD, _⟩ | ⟨k', hk', hEq⟩
        · rw [hEmptyG] at hmD; cases hmD
        · have hEqK : k = k' := ψ.injective (hEq.symm.trans (hψAt k' tg hk').symm)
          subst hEqK; exact hk'
    · intro x y hxy
      have hRen : ∀ e, e ∈ FanNativeWires.ends gM.wires →
          renameEndpoint ψ.name e = renameEndpoint (FrozenDiscardComponents.bodyName M N) e := by
        intro e he; cases e with
        | pin _ => rfl
        | port k _ =>
          obtain ⟨tg, hk, _⟩ := (FanNativeWires.Regular.of_wellFormed wfM).declared he
          simp [renameEndpoint, hψAt k tg hk]
      rw [hRen x (FanNativeWires.end_of_wire hxy), hRen y (FanNativeWires.end_of_wire hxy.symm)]
      exact simMid.wiresLive x y hxy
    · intro k tg hk hfan
      rcases hfan with rfl | rfl
      · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP M k hk)
      · rw [hψAt k .dupNeg hk]; exact simMid.reqsLive k hk
  have hInjShift : Function.Injective (fun p : Source.Addr => Branch.fn :: .body :: p) := by
    intro a b h; simpa using h
  obtain ⟨gsTail, z', _, trTail, hActsTail, _, hGr⟩ := hSimMid.trace (addrMapHom hInjShift) tr
  let trPre := trHead.append trErase
  have hPrePlain : ∀ f ∈ [FrozenHeadBeta.rotationEvent M N, FrozenHeadBeta.betaEvent M N] ++ gsErase,
      f.action.pairing = none := by
    intro f hf; rcases List.mem_append.mp hf with hH | hE
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl <;> rfl
    · exact hPlainErase f hE
  have hCountZero : ∀ (p : Action → Bool), (∀ a, a.pairing = none → p a = false) →
      ([FrozenHeadBeta.rotationEvent M N, FrozenHeadBeta.betaEvent M N] ++ gsErase).countP (fun f => p f.action) = 0 := by
    intro p hp; rw [List.countP_eq_zero]
    intro f hf; rw [hp f.action (hPrePlain f hf)]; decide
  have hTailCount : ∀ (p : Action → Bool), gsTail.countP (fun f => p f.action) = fs.countP (fun f => p f.action) := by
    intro p; have h := congrArg (List.countP p) hActsTail; simpa [List.countP_map] using h
  refine ⟨([FrozenHeadBeta.rotationEvent M N, FrozenHeadBeta.betaEvent M N] ++ gsErase) ++ gsTail, z',
    trPre.append trTail, ?_, ?_, ?_, hGr⟩
  · have hLenTail : gsTail.length = fs.length := by simpa using congrArg List.length hActsTail
    have hCost := FrozenGarbage.source_cost hN
    simp only [List.length_append, List.length_cons, List.length_nil, hLenErase, hLenTail,
      DiscardedArgumentReference.overhead] at hCost ⊢
    omega
  · rw [List.countP_append, hCountZero (fun a => a.pairing == some false) (fun a h => by simp [h]),
      Nat.zero_add]
    exact hTailCount (fun a => a.pairing == some false)
  · rw [List.countP_append, hCountZero (fun a => a.pairing == some true) (fun a h => by simp [h]),
      Nat.zero_add]
    exact hTailCount (fun a => a.pairing == some true)

/-- **Erasing (`0`-Occurrence / `K`-Redex) Head-β Inverse Expansion (`erasing_head_beta_expansion_o4`)**:
    for ANY closed body `M` and ANY closed discarded operand `N` (**including diverging `Ω`!**),
    if `M` satisfies `O4Cert M v`, then `(.app (.lam M) N)` AUTOMATICALLY satisfies `O4Cert` with
    the exact same normal form `v` (proving optimal neededness skips diverging `Ω` in `O4`!). -/
theorem erasing_head_beta_expansion_o4 {M N v : Term} (hM : M.Closed) (hN : N.Closed)
    (hO4 : O4Cert M v) :
    O4Cert (.app (.lam M) N) v :=
  O4Cert.of_trace_lift (FrozenDiscardComponents.closedSource hM hN)
    (.step (Term.nextBeta_sound (DiscardedSourceHistories.next hM N)) (.refl _))
    hO4 (fun tr => by
      obtain ⟨fs', z', tr', _, _, _, hGr⟩ := erasing_head_beta_trace_lift hM hN tr
      exact ⟨fs', z', tr', hGr⟩)

/-- Strong (`FanFree`) version of `erasing_head_beta_expansion_o4`. -/
theorem erasing_head_beta_expansion_o4_strong {M N v : Term} (hM : M.Closed) (hN : N.Closed)
    (hO4 : O4StrongCert M v) :
    O4StrongCert (.app (.lam M) N) v :=
  O4StrongCert.of_trace_lift (FrozenDiscardComponents.closedSource hM hN)
    (.step (Term.nextBeta_sound (DiscardedSourceHistories.next hM N)) (.refl _))
    hO4 (fun tr => by
      obtain ⟨fs', z', tr', _, _, _, hGr⟩ := erasing_head_beta_trace_lift hM hN tr
      exact ⟨fs', z', tr', hGr⟩)

/-! ### Section 3B: General Multi-Occurrence Compiler Substitution Isomorphism (`emit_subst_iso`) & Head-Linear / Head-Affine `O4` Expansion -/

/-- Substitution shifting depth `d` for `M.instantiate N` under `d` binders. -/
def substAt (N : Term) : Nat → Nat → Term
  | 0 => fun | 0 => N | k + 1 => .var k
  | d + 1 => Term.liftSubst (substAt N d)

private theorem rename_closed_eq {N : Term} (hN : N.Closed) (ρ : Nat → Nat) : N.rename ρ = N := by
  have go : ∀ (t : Term) (d : Nat) (ρ : Nat → Nat), t.Scoped d → (∀ i < d, ρ i = i) → t.rename ρ = t := by
    intro t; induction t with
    | var i => intro d ρ hsc hfix; exact congrArg Term.var (hfix i hsc)
    | lam b ih =>
      intro d ρ hsc hfix; apply congrArg Term.lam
      apply ih (d + 1) _ hsc
      intro i hi; cases i with
      | zero => rfl
      | succ j => exact congrArg (· + 1) (hfix j (Nat.lt_of_succ_lt_succ hi))
    | app f a ihf iha =>
      intro d ρ hsc hfix; simp only [Term.rename, ihf d ρ hsc.1 hfix, iha d ρ hsc.2 hfix]
  exact go N 0 ρ hN (fun _ h => False.elim (Nat.not_lt_zero _ h))

theorem substAt_lt {N : Term} {d i : Nat} (hi : i < d) : substAt N d i = .var i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ j => simp [substAt, Term.liftSubst, ih (Nat.lt_of_succ_lt_succ hi), Term.rename]

theorem substAt_eq {N : Term} (hN : N.Closed) (d : Nat) : substAt N d d = N := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (substAt N d d).rename Nat.succ = N
    rw [ih, rename_closed_eq hN]

theorem scoped_pred_of_no_uses {M : Term} {d : Nat} (hsc : M.Scoped (d + 1))
    (h0 : lexicalSites d M = []) : M.Scoped d := by
  induction M generalizing d with
  | var i =>
    change i < d + 1 at hsc
    by_cases hid : i = d
    · subst hid; simp [lexicalSites] at h0
    · change i < d; omega
  | lam b ih => exact ih hsc (List.map_eq_nil_iff.mp h0)
  | app f a ihf iha =>
    simp only [lexicalSites, List.append_eq_nil_iff, List.map_eq_nil_iff] at h0
    exact ⟨ihf hsc.1 h0.1, iha hsc.2 h0.2⟩

theorem substitute_eq_self_of_scoped {M : Term} {d : Nat} (hsc : M.Scoped d)
    {σ : Nat → Term} (hfix : ∀ i < d, σ i = .var i) : M.substitute σ = M := by
  induction M generalizing d σ with
  | var i => exact hfix i hsc
  | lam b ih =>
    apply congrArg Term.lam
    apply ih hsc
    intro i hi; cases i with
    | zero => rfl
    | succ j => simp [Term.liftSubst, hfix j (Nat.lt_of_succ_lt_succ hi), Term.rename]
  | app f a ihf iha =>
    simp only [Term.substitute, ihf hsc.1 hfix, iha hsc.2 hfix]

theorem lexicalSites_closed_nil {N : Term} (hN : N.Closed) (i : Nat) : lexicalSites i N = [] := by
  have go : ∀ (t : Term) (d i : Nat), t.Scoped d → d ≤ i → lexicalSites i t = [] := by
    intro t; induction t with
    | var j =>
      intro d i hsc hle
      have hne : j ≠ i := by change j < d at hsc; omega
      simp [lexicalSites, hne]
    | lam b ih =>
      intro d i hsc hle
      simp [lexicalSites, ih (d + 1) (i + 1) hsc (Nat.add_le_add_right hle 1)]
    | app f a ihf iha =>
      intro d i hsc hle; simp [lexicalSites, ihf d i hsc.1 hle, iha d i hsc.2 hle]
  exact go N 0 i hN (Nat.zero_le i)

theorem lexicalSites_substAt_lt {M N : Term} (hN : N.Closed) {d i : Nat}
    (hsc : M.Scoped (d + 1)) (hi : i < d) :
    lexicalSites i (M.substitute (substAt N d)) = lexicalSites i M := by
  induction M generalizing d i with
  | var j =>
    change j < d + 1 at hsc
    by_cases hjd : j = d
    · subst hjd
      rw [Term.substitute, substAt_eq hN j, lexicalSites_closed_nil hN i]
      have hne : j ≠ i := by omega
      simp [lexicalSites, hne]
    · have hlt : j < d := by omega
      rw [Term.substitute, substAt_lt hlt]
  | lam b ih =>
    exact congrArg (List.map (Branch.body :: ·)) (ih hsc (Nat.add_lt_add_right hi 1))
  | app f a ihf iha =>
    simp only [Term.substitute, lexicalSites, ihf hsc.1 hi, iha hsc.2 hi]

private theorem outerUses_filterMap (k : Nat) (us : List (Nat × Endpoint)) :
    (Compiler.outerUses us).filterMap (fun u => if u.1 = k then some u.2 else none) =
      us.filterMap (fun u => if u.1 = k + 1 then some u.2 else none) := by
  induction us with
  | nil => rfl
  | cons u us ihu =>
    cases u with
    | mk idx ep =>
      cases idx with
      | zero =>
        have h1 : Compiler.outerUses ((0, ep) :: us) = Compiler.outerUses us := rfl
        rw [h1, List.filterMap_cons]; simp [ihu]
      | succ idx' =>
        have h1 : Compiler.outerUses ((idx' + 1, ep) :: us) = (idx', ep) :: Compiler.outerUses us := rfl
        rw [h1, List.filterMap_cons, List.filterMap_cons]
        by_cases hEq : idx' = k
        · subst hEq; simp [ihu]
        · simp [hEq, ihu]

private theorem filterMap_uses_length (A : Placement) (p : Source.Addr) (sink : Endpoint)
    (s : Builder) (k : Nat) (t : Term) :
    ((emit A p sink s t).2.filterMap (fun u => if u.1 = k then some u.2 else none)).length =
      (lexicalSites k t).length := by
  induction t generalizing p sink s k with
  | var j => by_cases hjk : j = k <;> simp [emit, lexicalSites, hjk]
  | lam b ih =>
    simp only [emit, lexicalSites, List.length_map, outerUses_filterMap]
    exact ih (p ++ [.body]) (.port s.next 2) ((s.cell .lam).link sink (.port s.next 0)) (k + 1)
  | app f a ihf iha =>
    simp only [emit, lexicalSites, List.filterMap_append, List.length_append, List.length_map]
    rw [ihf, iha]

theorem emit_closed_uses_nil {N : Term} (hN : N.Closed) (A : Placement) (p : Source.Addr)
    (sink : Endpoint) (s : Builder) : (emit A p sink s N).2 = [] := by
  cases he : (emit A p sink s N).2 with
  | nil => rfl
  | cons u us =>
    have hLen := filterMap_uses_length A p sink s u.1 N
    rw [he, lexicalSites_closed_nil hN u.1] at hLen
    simp at hLen

/-- Endpoint relocation of a single fresh copy of `N` (whose compiled fragment from `rootBuilder`
    is `(nsN, wsN)` with size `kN = (emit allLAPP [] (.port 0 0) rootBuilder N).1.next - 1`),
    mapping `.port 0 0 ↦ sink` and `.port (1 + j) s ↦ .port (emb (1 + j)) s`. -/
def mapCopyEnd (emb : Nat → Nat) (sink : Endpoint) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port 0 _ => sink
  | .port n s => .port (emb n) s

/-- Abstract description of `k` disjoint copies of closed `N` (one for each occurrence in
    `lexicalSites d M`) resident in an ambient node/wire space with coloring `c`. -/
structure CopyEntry (N : Term) where
  emb : Nat → Nat
  sink : Endpoint

/-- Freshness predicate: endpoint `e` refers only to pins or node IDs `< lim`. -/
def EndBelow (lim : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n < lim

/-- Builder invariant: all resident node IDs are `< s.next`. -/
def BuilderBelow (s : Builder) : Prop := ∀ z ∈ s.nodes, z.1 < s.next

private theorem builderBelow_cell_link {s : Builder} (h : BuilderBelow s) (tg : Tag) (u v : Endpoint) :
    BuilderBelow ((s.cell tg).link u v) := by
  intro z hz; rcases List.mem_cons.mp hz with rfl | old
  · exact Nat.lt_succ_self _
  · exact Nat.lt_trans (h z old) (Nat.lt_succ_self _)

private theorem emit_new_fragment (A : Placement) (p : Source.Addr) (sink : Endpoint) (s : Builder) (t : Term) :
    ∃ (ns : List (Nat × Tag)) (ws : List Wire),
      let out := (emit A p sink s t).1
      out.nodes = ns ++ s.nodes ∧ out.wires = ws ++ s.wires ∧
      s.next ≤ out.next ∧
      (∀ z ∈ ns, s.next ≤ z.1 ∧ z.1 < out.next) ∧
      (∀ w ∈ ws, InFragment sink s.next out.next w.1 ∧ InFragment sink s.next out.next w.2) ∧
      (∀ u ∈ (emit A p sink s t).2, InFragment sink s.next out.next u.2) := by
  have ren : Relocation s s id id := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have h := Compiler.IdentityOperandEmission.emit_relocate ren (A := A) (B := A) (p := p) (q := p)
    (fun _ => rfl) t sink
  obtain ⟨k, ns, ws, hnx, _, hxn, _, hxw, _, hids, hends⟩ := h.1
  exact ⟨ns, ws, hxn, hxw, by omega, hids, hends, h.2.2⟩

/-- Disjointness of `copies` from each other and from a node-ID range `[lo, hi)`. -/
def CopiesValid (N : Term) (lo hi : Nat) (copies : List (CopyEntry N)) : Prop :=
  let nOut := (emit allLAPP [] (.port 0 0) rootBuilder N).1
  (∀ ce ∈ copies, ∀ i j, 1 ≤ i → i < nOut.next → 1 ≤ j → j < nOut.next → ce.emb i = ce.emb j → i = j) ∧
  (∀ ce ∈ copies, ∀ i, 1 ≤ i → i < nOut.next → ¬ (lo ≤ ce.emb i ∧ ce.emb i < hi)) ∧
  (∀ (r₁ r₂ : Nat) (ce₁ ce₂ : CopyEntry N), r₁ ≠ r₂ → copies[r₁]? = some ce₁ → copies[r₂]? = some ce₂ →
    ∀ i j, 1 ≤ i → i < nOut.next → 1 ≤ j → j < nOut.next → ce₁.emb i ≠ ce₂.emb j)

/-- Any successful `CompiledForks.lookup` refers to a newly allocated `.dupNeg` node in `emit`. -/
private theorem compiledForks_lookup_in_new (A : Placement) (fid : Nat) (p : Source.Addr) (sink : Endpoint)
    (s : Builder) (t : Term) {o : Compiler.CompiledForks.Origin}
    (hs : BuilderBelow s)
    (hlk : Compiler.CompiledForks.lookup A fid p sink s t = some o) :
    s.next ≤ fid ∧ (fid, Tag.dupNeg) ∈ (emit A p sink s t).1.nodes ∧ (fid, Tag.dupNeg) ∉ s.nodes := by
  induction t generalizing p sink s o with
  | var _ => cases hlk
  | lam b ih =>
    let s' := (s.cell .lam).link sink (.port s.next 0)
    let bOut := emit A (p ++ [.body]) (.port s.next 2) s' b
    let out := bindTree bOut.1 (.port s.next 1) (binderSinks bOut.2)
    have hT := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bOut.1 (.port s.next 1) (binderSinks bOut.2)
    simp only [List.map_id] at hT
    have hAllocEq := Compiler.BinderUsePartition.allocated_eq (id : Endpoint → Endpoint) bOut.1 (.port s.next 1) (binderSinks bOut.2)
    simp only [List.map_id] at hAllocEq
    have hBB := emit_bounds A (p ++ [.body]) (.port s.next 2) s' b (builderBelow_cell_link hs .lam _ _)
    dsimp only [Compiler.CompiledForks.lookup] at hlk
    split at hlk
    next born =>
      have hTree : (fid, Tag.dupNeg) ∈ (layout bOut.1.next (binderSinks bOut.2)).nodes := hAllocEq ▸ born
      have hSpec := Compiler.BinderUsePartition.layout_spec bOut.1.next (binderSinks bOut.2)
      have hMem : fid ∈ ((layout bOut.1.next (binderSinks bOut.2)).nodes.map Prod.fst).reverse :=
        List.mem_reverse.mpr (List.mem_map.mpr ⟨(fid, .dupNeg), hTree, rfl⟩)
      rw [hSpec.2.2, List.mem_range'] at hMem
      obtain ⟨_, _, hEq⟩ := hMem
      have hGe : s.next ≤ fid := by have := hBB.2.1; change s.next + 1 ≤ bOut.1.next at this; omega
      refine ⟨hGe, ?_, fun h => by have := hs _ h; omega⟩
      change (fid, Tag.dupNeg) ∈ out.nodes; rw [hT.2.1, List.mem_append]; exact .inl hTree
    next =>
      obtain ⟨o', hsub, _⟩ := Option.map_eq_some_iff.mp hlk
      obtain ⟨hGe, hMem, _⟩ := ih (p ++ [.body]) (.port s.next 2) s' (builderBelow_cell_link hs .lam _ _) hsub
      have hGe0 : s.next ≤ fid := by change s.next + 1 ≤ fid at hGe; omega
      refine ⟨hGe0, ?_, fun h => by have := hs _ h; omega⟩
      change (fid, Tag.dupNeg) ∈ out.nodes; rw [hT.2.1, List.mem_append]; exact .inr hMem
  | app f a ihf iha =>
    let strict := A p
    let s' := (s.cell (if strict then .app else .lapp)).link sink (.port s.next (if strict then 2 else 0))
    let fn := Endpoint.port s.next (if strict then 0 else 2)
    let fOut := (emit A (p ++ [.fn]) fn s' f).1
    have hFB := emit_bounds A (p ++ [.fn]) fn s' f (builderBelow_cell_link hs _ _ _)
    change (if (fid, Tag.dupNeg) ∈ fOut.nodes then
      (Compiler.CompiledForks.lookup A fid (p ++ [.fn]) fn s' f).map _
      else (Compiler.CompiledForks.lookup A fid (p ++ [.arg]) (.port s.next 1) fOut a).map _) = some o at hlk
    split at hlk
    next =>
      obtain ⟨o', hsub, _⟩ := Option.map_eq_some_iff.mp hlk
      obtain ⟨hGe, hMem, _⟩ := ihf (p ++ [.fn]) fn s' (builderBelow_cell_link hs _ _ _) hsub
      have hGe0 : s.next ≤ fid := by change s.next + 1 ≤ fid at hGe; omega
      exact ⟨hGe0, (Compiler.CompiledForks.emit_extends A (p ++ [.arg]) (.port s.next 1) fOut a).nodes hMem,
        fun h => by have := hs _ h; omega⟩
    next =>
      obtain ⟨o', hsub, _⟩ := Option.map_eq_some_iff.mp hlk
      obtain ⟨hGe, hMem, _⟩ := iha (p ++ [.arg]) (.port s.next 1) fOut hFB.1 hsub
      have hGe0 : s.next ≤ fid := by have := hFB.2.1; change s.next + 1 ≤ fOut.next at this; omega
      exact ⟨hGe0, hMem, fun h => by have := hs _ h; omega⟩

/-- Exact compiler-level multi-occurrence substitution isomorphism relating
    `emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))` to `emit allLAPP p sink₂ a₂ M`
    together with `k = (lexicalSites d M).length` disjoint copies of closed `N`! -/
private structure SubstIso (M N : Term) (d : Nat) (q p : Source.Addr)
    (sink₁ sink₂ : Endpoint) (a₁ a₂ : Builder)
    (copies : List (CopyEntry N)) (ι : Nat → Nat) : Prop where
  inj : ∀ x y, a₁.next ≤ x → x < (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.next →
    a₁.next ≤ y → y < (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.next →
    ι x = ι y → x = y
  nodeCov : ∀ n tg,
    (n, tg) ∈ (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.nodes → a₁.next ≤ n →
    ((ι n, tg) ∈ (emit allLAPP p sink₂ a₂ M).1.nodes ∧ a₂.next ≤ ι n ∧ ι n < (emit allLAPP p sink₂ a₂ M).1.next) ∨
    (∃ ce ∈ copies, ∃ j, 1 ≤ j ∧ j < (emit allLAPP [] (.port 0 0) rootBuilder N).1.next ∧
      (j, tg) ∈ (emit allLAPP [] (.port 0 0) rootBuilder N).1.nodes ∧ ι n = ce.emb j)
  nodeSurjM : ∀ m tg, (m, tg) ∈ (emit allLAPP p sink₂ a₂ M).1.nodes → a₂.next ≤ m →
    ∃ n, (n, tg) ∈ (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.nodes ∧ a₁.next ≤ n ∧
      n < (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.next ∧ ι n = m
  nodeSurjN : ∀ ce ∈ copies, ∀ j tg, 1 ≤ j → (j, tg) ∈ (emit allLAPP [] (.port 0 0) rootBuilder N).1.nodes →
    ∃ n, (n, tg) ∈ (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.nodes ∧ a₁.next ≤ n ∧
      n < (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.next ∧ ι n = ce.emb j
  usesOuter : ∀ i < d,
    ((emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).2.filterMap (fun u => if u.1 = i then some u.2 else none)).map
      (fun e => if e = sink₁ then sink₂ else renameEndpoint ι e) =
    (emit allLAPP p sink₂ a₂ M).2.filterMap (fun u => if u.1 = i then some u.2 else none)
  wireMono : ∀ (c₂ : Endpoint → Bool),
    (∀ wsM, (emit allLAPP p sink₂ a₂ M).1.wires = wsM ++ a₂.wires →
      ∀ w ∈ wsM, c₂ w.1 = c₂ w.2) →
    (∀ ce ∈ copies, ∀ wsN, (emit allLAPP [] (.port 0 0) rootBuilder N).1.wires = wsN ++ rootBuilder.wires →
      ∀ w ∈ wsN, c₂ (mapCopyEnd ce.emb ce.sink w.1) = c₂ (mapCopyEnd ce.emb ce.sink w.2)) →
    ∀ ws₁, (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.wires = ws₁ ++ a₁.wires →
      ∀ w ∈ ws₁,
        let pullE : Endpoint → Endpoint := fun e => if e = sink₁ then sink₂ else renameEndpoint ι e
        c₂ (pullE w.1) = c₂ (pullE w.2)
  forkLookup : ∀ n, a₁.next ≤ n → (n, Tag.dupNeg) ∈ (emit allLAPP q sink₁ a₁ (M.substitute (substAt N d))).1.nodes →
    (∃ req, (Compiler.CompiledForks.lookup allLAPP n q sink₁ a₁ (M.substitute (substAt N d))).bind SourceForkRequests.fromOrigin = some req ∧
      (Compiler.CompiledForks.lookup allLAPP (ι n) p sink₂ a₂ M).bind SourceForkRequests.fromOrigin = some req ∧
      (∀ u ∈ req.owner :: req.cut :: req.left ++ req.right, ∀ pr ∈ lexicalSites d M, ∀ r, u ≠ pr ++ r)) ∨
    (∃ (r : Nat) (ce : CopyEntry N) (pr : Source.Addr) (j : Nat) (reqN : SourceForkRequests.Request),
      copies[r]? = some ce ∧ (lexicalSites d M)[r]? = some pr ∧
      1 ≤ j ∧ (j, Tag.dupNeg) ∈ (emit allLAPP [] (.port 0 0) rootBuilder N).1.nodes ∧
      ι n = ce.emb j ∧
      (Compiler.CompiledForks.lookup allLAPP j [] (.port 0 0) rootBuilder N).bind SourceForkRequests.fromOrigin = some reqN ∧
      (Compiler.CompiledForks.lookup allLAPP n q sink₁ a₁ (M.substitute (substAt N d))).bind SourceForkRequests.fromOrigin =
        some (mapRequest (fun u => pr ++ u) reqN))

/-- Reindex a `BinderUsePartition.Tree` from base `s₁` to arbitrary base `s₂` while mapping leaves by `f`. -/
private def reindexTree {α β : Type} (f : α → β) (s₁ s₂ : Nat) :
    Compiler.BinderUsePartition.Tree α → Compiler.BinderUsePartition.Tree β
  | .erase id => .erase (id - s₁ + s₂)
  | .leaf x => .leaf (f x)
  | .fork id l r => .fork (id - s₁ + s₂) (reindexTree f s₁ s₂ l) (reindexTree f s₁ s₂ r)

private theorem reindexTree_nodes_length {α β : Type} (f : α → β) (s₁ s₂ : Nat)
    (t : Compiler.BinderUsePartition.Tree α) :
    (reindexTree f s₁ s₂ t).nodes.length = t.nodes.length := by
  induction t with
  | erase _ => rfl
  | leaf _ => rfl
  | fork _ l r ihl ihr => simp [reindexTree, Compiler.BinderUsePartition.Tree.nodes, ihl, ihr]

private theorem reindexTree_layout {α β : Type} (f : α → β) (s₁ s₂ : Nat) (xs : List α) :
    layout s₂ (xs.map f) = reindexTree f s₁ s₂ (layout s₁ xs) := by
  have hBalanced : ∀ {t₁ : Compiler.BinderUsePartition.Tree α} {t₂ : Compiler.BinderUsePartition.Tree β}
      {k₁ k₂ : Nat},
      s₁ ≤ k₁ → t₁.Balanced → t₂.Balanced →
      t₂.uses = t₁.uses.map f →
      (t₁.nodes.map Prod.fst).reverse = List.range' k₁ t₁.nodes.length →
      (t₂.nodes.map Prod.fst).reverse = List.range' (k₁ - s₁ + s₂) t₂.nodes.length →
      t₂ = reindexTree f s₁ s₂ t₁ := by
    intro t₁; induction t₁ with
    | erase n₁ =>
      intro t₂ k₁ k₂ hle _ hb₂ hu hi₁ hi₂
      cases t₂ with
      | erase n₂ =>
        simp [Compiler.BinderUsePartition.Tree.nodes] at hi₁ hi₂
        subst hi₁; subst hi₂; rfl
      | leaf _ => simp [Compiler.BinderUsePartition.Tree.uses] at hu
      | fork _ l₂ _ =>
        have hpos : 0 < l₂.uses.length := hb₂.1
        have hlen := congrArg List.length hu
        simp only [Compiler.BinderUsePartition.Tree.uses, List.length_append, List.length_nil, List.map_nil] at hlen; omega
    | leaf x₁ =>
      intro t₂ k₁ k₂ _ _ hb₂ hu _ _
      cases t₂ with
      | erase _ => simp [Compiler.BinderUsePartition.Tree.uses] at hu
      | leaf x₂ =>
        simp [Compiler.BinderUsePartition.Tree.uses] at hu; subst hu; rfl
      | fork _ l₂ r₂ =>
        have hposL : 0 < l₂.uses.length := hb₂.1
        have hposR : 0 < r₂.uses.length := hb₂.2.1
        have hlen := congrArg List.length hu
        simp only [Compiler.BinderUsePartition.Tree.uses, List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen; omega
    | fork n₁ l₁ r₁ ihl ihr =>
      intro t₂ k₁ k₂ hle hb₁ hb₂ hu hi₁ hi₂
      cases t₂ with
      | erase _ =>
        have hpos : 0 < l₁.uses.length := hb₁.1
        have hlen := congrArg List.length hu
        simp only [Compiler.BinderUsePartition.Tree.uses, List.length_append, List.length_map, List.length_nil] at hlen; omega
      | leaf _ =>
        have hposL : 0 < l₁.uses.length := hb₁.1
        have hposR : 0 < r₁.uses.length := hb₁.2.1
        have hlen := congrArg List.length hu
        simp only [Compiler.BinderUsePartition.Tree.uses, List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen; omega
      | fork n₂ l₂ r₂ =>
        have hlenTot : l₂.uses.length + r₂.uses.length = l₁.uses.length + r₁.uses.length := by
          simpa [Compiler.BinderUsePartition.Tree.uses] using congrArg List.length hu
        have hlenL : l₂.uses.length = l₁.uses.length := by rw [hb₂.2.2.1, hb₁.2.2.1, hlenTot]
        have hSplit : l₂.uses = l₁.uses.map f ∧ r₂.uses = r₁.uses.map f := by
          simp only [Compiler.BinderUsePartition.Tree.uses, List.map_append] at hu
          exact List.append_inj hu (by simp [hlenL])
        have hN1 : n₁ = k₁ ∧
            (l₁.nodes.map Prod.fst).reverse = List.range' (k₁ + 1) l₁.nodes.length ∧
            (r₁.nodes.map Prod.fst).reverse = List.range' (k₁ + 1 + l₁.nodes.length) r₁.nodes.length := by
          simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
            List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.length_append, List.length_cons, List.length_nil] at hi₁
          have hStep : List.range' k₁ (r₁.nodes.length + l₁.nodes.length + 1) =
              k₁ :: List.range' (k₁ + 1) (l₁.nodes.length + r₁.nodes.length) := by
            rw [Nat.add_comm r₁.nodes.length l₁.nodes.length, List.range'_succ]
          rw [hStep] at hi₁
          obtain ⟨hn1, hrest⟩ := List.cons.inj hi₁
          have hsp := range'_append_split (by simp) hrest
          exact ⟨hn1, hsp.1, hsp.2⟩
        have hN2 : n₂ = k₁ - s₁ + s₂ ∧
            (l₂.nodes.map Prod.fst).reverse = List.range' (k₁ - s₁ + s₂ + 1) l₂.nodes.length ∧
            (r₂.nodes.map Prod.fst).reverse = List.range' (k₁ - s₁ + s₂ + 1 + l₂.nodes.length) r₂.nodes.length := by
          simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.reverse_append,
            List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.length_append, List.length_cons, List.length_nil] at hi₂
          have hStep : List.range' (k₁ - s₁ + s₂) (r₂.nodes.length + l₂.nodes.length + 1) =
              (k₁ - s₁ + s₂) :: List.range' (k₁ - s₁ + s₂ + 1) (l₂.nodes.length + r₂.nodes.length) := by
            rw [Nat.add_comm r₂.nodes.length l₂.nodes.length, List.range'_succ]
          rw [hStep] at hi₂
          obtain ⟨hn2, hrest⟩ := List.cons.inj hi₂
          have hsp := range'_append_split (by simp) hrest
          exact ⟨hn2, hsp.1, hsp.2⟩
        have hL := ihl (t₂ := l₂) (k₁ := k₁ + 1) (k₂ := k₂) (by omega) hb₁.2.2.2.1 hb₂.2.2.2.1 hSplit.1 hN1.2.1
          (by simpa [show (k₁ + 1) - s₁ + s₂ = k₁ - s₁ + s₂ + 1 by omega] using hN2.2.1)
        have hLenLNodes : l₂.nodes.length = l₁.nodes.length := by rw [hL, reindexTree_nodes_length]
        have hR := ihr (t₂ := r₂) (k₁ := k₁ + 1 + l₁.nodes.length) (k₂ := k₂) (by omega) hb₁.2.2.2.2 hb₂.2.2.2.2 hSplit.2 hN1.2.2
          (by simpa [hLenLNodes, show (k₁ + 1 + l₁.nodes.length) - s₁ + s₂ = k₁ - s₁ + s₂ + 1 + l₁.nodes.length by omega] using hN2.2.2)
        rw [hN1.1, hN2.1, hL, hR]; rfl
  have hS1 := Compiler.BinderUsePartition.layout_spec s₁ xs
  have hS2 := Compiler.BinderUsePartition.layout_spec s₂ (xs.map f)
  exact hBalanced (k₁ := s₁) (k₂ := s₂) (Nat.le_refl _) hS1.2.1 hS2.2.1 (by rw [hS1.1, hS2.1])
    hS1.2.2 (by simpa using hS2.2.2)

private theorem reindexTree_nodes {α β : Type} (f : α → β) (s₁ s₂ : Nat)
    (t : Compiler.BinderUsePartition.Tree α) :
    (reindexTree f s₁ s₂ t).nodes = t.nodes.map (fun z => (z.1 - s₁ + s₂, z.2)) := by
  induction t with
  | erase _ => rfl
  | leaf _ => rfl
  | fork _ l r ihl ihr => simp [reindexTree, Compiler.BinderUsePartition.Tree.nodes, ihl, ihr]

private theorem reindexTree_wires {pullE : Endpoint → Endpoint} {s₁ s₂ : Nat}
    (t : Compiler.BinderUsePartition.Tree Endpoint) (src : Endpoint)
    (hIds : ∀ z ∈ t.nodes, s₁ ≤ z.1)
    (hPull : ∀ i k, s₁ ≤ i → pullE (.port i k) = .port (i - s₁ + s₂) k) :
    (reindexTree pullE s₁ s₂ t).wires id (pullE src) = (t.wires id src).map (mapWire pullE) := by
  induction t generalizing src with
  | erase id =>
    have hle : s₁ ≤ id := hIds (id, .eraNeg) List.mem_cons_self
    simp [reindexTree, Compiler.BinderUsePartition.Tree.wires, mapWire, hPull id 0 hle]
  | leaf x => simp [reindexTree, Compiler.BinderUsePartition.Tree.wires, mapWire]
  | fork id l r ihl ihr =>
    have hle : s₁ ≤ id := hIds (id, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
    have hL : ∀ z ∈ l.nodes, s₁ ≤ z.1 := fun z hz => hIds z (by simp [Compiler.BinderUsePartition.Tree.nodes, hz])
    have hR : ∀ z ∈ r.nodes, s₁ ≤ z.1 := fun z hz => hIds z (by simp [Compiler.BinderUsePartition.Tree.nodes, hz])
    simp only [reindexTree, Compiler.BinderUsePartition.Tree.wires, List.map_append, List.map_cons,
      List.map_nil, mapWire]
    rw [← hPull id 0 hle, ← hPull id 1 hle, ← hPull id 2 hle, ihl (.port id 1) hL, ihr (.port id 2) hR]

private theorem reindexTree_find {α β : Type} (f : α → β) (s₁ s₂ : Nat)
    (t : Compiler.BinderUsePartition.Tree α)
    (hIds : ∀ z ∈ t.nodes, s₁ ≤ z.1) (k : Nat) (hk : s₁ ≤ k) :
    (reindexTree f s₁ s₂ t).find (k - s₁ + s₂) =
      (t.find k).map (fun lr => (reindexTree f s₁ s₂ lr.1, reindexTree f s₁ s₂ lr.2)) := by
  induction t with
  | erase _ => rfl
  | leaf _ => rfl
  | fork id l r ihl ihr =>
    have hle : s₁ ≤ id := hIds (id, .dupNeg) (by simp [Compiler.BinderUsePartition.Tree.nodes])
    have hL : ∀ z ∈ l.nodes, s₁ ≤ z.1 := fun z hz => hIds z (by simp [Compiler.BinderUsePartition.Tree.nodes, hz])
    have hR : ∀ z ∈ r.nodes, s₁ ≤ z.1 := fun z hz => hIds z (by simp [Compiler.BinderUsePartition.Tree.nodes, hz])
    simp only [reindexTree, Compiler.BinderUsePartition.Tree.find]
    by_cases heq : id = k
    · subst heq; simp
    · have hne : id - s₁ + s₂ ≠ k - s₁ + s₂ := by omega
      simp only [if_neg heq, if_neg hne, ihl hL, ihr hR]
      cases l.find k <;> rfl

private theorem reindexTree_uses {α β : Type} (f : α → β) (s₁ s₂ : Nat)
    (t : Compiler.BinderUsePartition.Tree α) :
    (reindexTree f s₁ s₂ t).uses = t.uses.map f := by
  induction t with
  | erase _ => rfl
  | leaf _ => rfl
  | fork _ l r ihl ihr => simp [reindexTree, Compiler.BinderUsePartition.Tree.uses, ihl, ihr]

private theorem lexicalSites_disjoint_lt {M : Term} {d i : Nat} (hi : i < d) :
    ∀ u ∈ lexicalSites i M, ∀ pr ∈ lexicalSites d M, ∀ r, u ≠ pr ++ r := by
  induction M generalizing d i with
  | var j =>
    intro u hu pr hpr r
    by_cases hji : j = i
    · subst hji; have hjd : j ≠ d := by omega
      simp [lexicalSites, hjd] at hpr
    · simp [lexicalSites, hji] at hu
  | lam b ih =>
    intro u hu pr hpr r hEq
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hpr
    exact ih (Nat.add_lt_add_right hi 1) u' hu' p' hp' r (List.cons.inj hEq).2
  | app f a ihf iha =>
    intro u hu pr hpr r hEq
    simp only [lexicalSites, List.mem_append, List.mem_map] at hu hpr
    rcases hu with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩ <;> rcases hpr with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · exact ihf hi u' hu' p' hp' r (List.cons.inj hEq).2
    · cases hEq
    · cases hEq
    · exact iha hi u' hu' p' hp' r (List.cons.inj hEq).2

private theorem lexicalSites_not_prefix_self {M : Term} {d : Nat} :
    ∀ p₁ ∈ lexicalSites d M, ∀ p₂ ∈ lexicalSites d M, ∀ r₁ r₂, p₁ ++ r₁ = p₂ ++ r₂ → p₁ = p₂ := by
  induction M generalizing d with
  | var j =>
    intro p₁ h1 p₂ h2 _ _ _
    by_cases hjd : j = d
    · subst hjd; simp [lexicalSites] at h1 h2; rw [h1, h2]
    · simp [lexicalSites, hjd] at h1
  | lam b ih =>
    intro p₁ h1 p₂ h2 r₁ r₂ hEq
    obtain ⟨q₁, hq1, rfl⟩ := List.mem_map.mp h1
    obtain ⟨q₂, hq2, rfl⟩ := List.mem_map.mp h2
    exact congrArg (Branch.body :: ·) (ih q₁ hq1 q₂ hq2 r₁ r₂ (List.cons.inj hEq).2)
  | app f a ihf iha =>
    intro p₁ h1 p₂ h2 r₁ r₂ hEq
    simp only [lexicalSites, List.mem_append, List.mem_map] at h1 h2
    rcases h1 with ⟨q₁, hq1, rfl⟩ | ⟨q₁, hq1, rfl⟩ <;> rcases h2 with ⟨q₂, hq2, rfl⟩ | ⟨q₂, hq2, rfl⟩
    · exact congrArg (Branch.fn :: ·) (ihf q₁ hq1 q₂ hq2 r₁ r₂ (List.cons.inj hEq).2)
    · cases hEq
    · cases hEq
    · exact congrArg (Branch.arg :: ·) (iha q₁ hq1 q₂ hq2 r₁ r₂ (List.cons.inj hEq).2)

private theorem lexicalSites_no_lam_prefix {M : Term} {d : Nat} {a : Source.Addr}
    (hSub : ∃ b, Source.subtermAt M a = some (.lam b)) :
    ∀ pr ∈ lexicalSites d M, ∀ r, a ≠ pr ++ r := by
  induction M generalizing d a with
  | var _ =>
    rcases hSub with ⟨b, hb⟩; cases a with
    | nil => simp [Source.subtermAt] at hb
    | cons _ _ => simp [Source.subtermAt] at hb
  | lam body ih =>
    intro pr hpr r hEq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hpr
    cases a with
    | nil => cases hEq
    | cons e a' =>
      obtain ⟨rfl, hTail⟩ := List.cons.inj hEq
      exact ih hSub p' hp' r hTail
  | app f arg ihf iha =>
    intro pr hpr r hEq
    simp only [lexicalSites, List.mem_append, List.mem_map] at hpr
    cases a with
    | nil => rcases hpr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hEq
    | cons e a' =>
      rcases hpr with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
      · obtain ⟨rfl, hTail⟩ := List.cons.inj hEq; exact ihf hSub p' hp' r hTail
      · obtain ⟨rfl, hTail⟩ := List.cons.inj hEq; exact iha hSub p' hp' r hTail

private theorem emit_covers_range (A : Placement) (p : Source.Addr) (sink : Endpoint) (s : Builder) (t : Term) :
    ∀ k, s.next ≤ k → k < (emit A p sink s t).1.next → ∃ tg, (k, tg) ∈ (emit A p sink s t).1.nodes := by
  induction t generalizing p sink s with
  | var _ => intro k h1 h2; change k < s.next at h2; omega
  | lam b ih =>
    intro k h1 h2
    let s' := (s.cell .lam).link sink (.port s.next 0)
    let bOut := emit A (p ++ [.body]) (.port s.next 2) s' b
    have hT := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) bOut.1 (.port s.next 1) (binderSinks bOut.2)
    simp only [List.map_id] at hT
    have hSpec := Compiler.BinderUsePartition.layout_spec bOut.1.next (binderSinks bOut.2)
    have hBExt := Compiler.CompiledForks.emit_extends A (p ++ [.body]) (.port s.next 2) s' b
    change k < (bindTree bOut.1 (.port s.next 1) (binderSinks bOut.2)).next at h2
    change ∃ tg, (k, tg) ∈ (bindTree bOut.1 (.port s.next 1) (binderSinks bOut.2)).nodes
    rw [hT.1] at h2; rw [hT.2.1]
    by_cases hk0 : k = s.next
    · subst hk0; exact ⟨.lam, List.mem_append_right _ (hBExt.nodes List.mem_cons_self)⟩
    · by_cases hkB : k < bOut.1.next
      · obtain ⟨tg, htg⟩ := ih (p ++ [.body]) (.port s.next 2) s' k (by change s.next + 1 ≤ k; omega) hkB
        exact ⟨tg, List.mem_append_right _ htg⟩
      · have hInRange : k ∈ List.range' bOut.1.next (layout bOut.1.next (binderSinks bOut.2)).nodes.length :=
          List.mem_range'.mpr ⟨k - bOut.1.next, by omega, by omega⟩
        rw [← hSpec.2.2, List.mem_reverse] at hInRange
        obtain ⟨⟨_, tg⟩, htg, rfl⟩ := List.mem_map.mp hInRange
        exact ⟨tg, List.mem_append_left _ htg⟩
  | app f a ihf iha =>
    intro k h1 h2
    let active := A p
    let s' := (s.cell (if active then .app else .lapp)).link sink (.port s.next (if active then 2 else 0))
    let fOut := emit A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f
    have hFExt := Compiler.CompiledForks.emit_extends A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f
    have hAExt := Compiler.CompiledForks.emit_extends A (p ++ [.arg]) (.port s.next 1) fOut.1 a
    by_cases hk0 : k = s.next
    · subst hk0; exact ⟨_, hAExt.nodes (hFExt.nodes List.mem_cons_self)⟩
    · by_cases hkF : k < fOut.1.next
      · obtain ⟨tg, htg⟩ := ihf (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' k (by change s.next + 1 ≤ k; omega) hkF
        exact ⟨tg, hAExt.nodes htg⟩
      · exact iha (p ++ [.arg]) (.port s.next 1) fOut.1 k (by omega) h2

/-- **Master Compiler-Level Multi-Occurrence Substitution Isomorphism (`emit_subst_iso`)**:
    for ANY `M` (`M.Scoped (d + 1)`), ANY closed `N`, and ANY `k = (lexicalSites d M).length`
    valid disjoint copies of `N` matched to `M`'s variable-`d` sinks (with `1 ≤ a₁.next`),
    there exists a node-ID bijection `ι` satisfying `SubstIso M N d q p sink₁ sink₂ a₁ a₂ copies ι`!
    Powers BOTH linear head-β (`k = 1`, Section 3B) AND duplicating head-β (`k ≥ 2`, Section 4)! -/
private theorem emit_subst_iso (M : Term) {N : Term} (hN : N.Closed) :
    ∀ {d : Nat} {q p : Source.Addr} {sink₁ sink₂ : Endpoint} {a₁ a₂ : Builder}
      {copies : List (CopyEntry N)},
      M.Scoped (d + 1) →
      1 ≤ a₁.next →
      BuilderBelow a₁ → BuilderBelow a₂ →
      EndBelow a₁.next sink₁ → EndBelow a₂.next sink₂ →
      CopiesValid N a₂.next (emit allLAPP p sink₂ a₂ M).1.next copies →
      copies.map CopyEntry.sink =
        (emit allLAPP p sink₂ a₂ M).2.filterMap (fun u => if u.1 = d then some u.2 else none) →
      ∃ ι, SubstIso M N d q p sink₁ sink₂ a₁ a₂ copies ι := by
  let nOut := (emit allLAPP [] (.port 0 0) rootBuilder N).1
  have hNInv : BuilderBelow rootBuilder := by
    intro z hz; simp [rootBuilder] at hz; subst hz; decide
  have hNBnds := emit_bounds allLAPP [] (.port 0 0) rootBuilder N hNInv
  induction M with
  | var j =>
    intro d q p sink₁ sink₂ a₁ a₂ copies hsc ha1Pos hb₁ hb₂ hs₁ hs₂ hCV hSinks
    change j < d + 1 at hsc
    by_cases hjd : j = d
    · subst hjd
      have hSub : (Term.var j).substitute (substAt N j) = N := substAt_eq hN j
      simp only [emit, List.filterMap_cons, ↓reduceIte, List.filterMap_nil] at hSinks
      cases copies with
      | nil => simp at hSinks
      | cons ce rest =>
        cases rest with
        | cons _ _ => simp at hSinks
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSinks
          obtain rfl : ce.sink = sink₂ := hSinks
          let delta := a₁.next - 1
          let epN : Endpoint → Endpoint := fun
            | .pin k => .pin k
            | .port 0 _ => sink₁
            | .port k s => .port (k + delta) s
          have renN : Relocation rootBuilder a₁ (· + delta) epN :=
            ⟨fun k => by change 1 + k + delta = a₁.next + k; omega,
             fun k s => by change epN (.port (1 + k) s) = .port (a₁.next + k) s; simp [epN]; omega⟩
          have hEmitN := Compiler.IdentityOperandEmission.emit_relocate renN (A := allLAPP) (B := allLAPP)
            (p := []) (q := q) (fun _ => rfl) N (.port 0 0)
          obtain ⟨kN, nsN, wsN, hnxN, hnyN, hxnN, hynN, hxwN, hywN, hidsN, hendsN⟩ := hEmitN.1
          change nOut.next = 1 + kN at hnxN
          change (emit allLAPP q sink₁ a₁ N).1.next = a₁.next + kN at hnyN
          let ι : Nat → Nat := fun x => ce.emb (x - delta)
          refine ⟨ι, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x y hx1 hx2 hy1 hy2 hEq
            rw [hSub] at hx2 hy2
            have hxLt : x - delta < (emit allLAPP [] (.port 0 0) rootBuilder N).1.next := by change x - delta < nOut.next; omega
            have hyLt : y - delta < (emit allLAPP [] (.port 0 0) rootBuilder N).1.next := by change y - delta < nOut.next; omega
            have h := hCV.1 ce List.mem_cons_self _ _ (by omega) hxLt (by omega) hyLt hEq
            omega
          · intro n tg hn hge
            rw [hSub] at hn
            right
            rw [hynN, List.mem_append] at hn
            rcases hn with hMap | hOld
            · obtain ⟨⟨j0, tg'⟩, hj0, hEq⟩ := List.mem_map.mp hMap
              simp only [mapNode, Prod.mk.injEq] at hEq
              obtain ⟨hJ, htg⟩ := hEq
              subst htg
              have hJb := hidsN (j0, tg') hj0
              change 1 ≤ j0 ∧ j0 < nOut.next at hJb
              refine ⟨ce, List.mem_cons_self, j0, hJb.1, hJb.2, by rw [hxnN, List.mem_append]; exact .inl hj0,
                by simp [ι]; congr 1; omega⟩
            · have := hb₁ _ hOld; omega
          · intro m tg hm hge; have := hb₂ _ hm; omega
          · intro ce' hce' j0 tg hj0 hMemN
            obtain rfl := List.mem_singleton.mp hce'
            have hInNs : (j0, tg) ∈ nsN := by
              rw [hxnN, List.mem_append] at hMemN
              exact hMemN.resolve_right (by intro h; simp [rootBuilder] at h; omega)
            have hJb := hidsN (j0, tg) hInNs
            change 1 ≤ j0 ∧ j0 < nOut.next at hJb
            refine ⟨j0 + delta, ?_, by omega, by rw [hSub]; omega, by simp [ι]⟩
            rw [hSub, hynN, List.mem_append]
            exact .inl (List.mem_map.mpr ⟨(j0, tg), hInNs, rfl⟩)
          · intro i hi
            rw [hSub]
            have hNil := emit_closed_uses_nil hN allLAPP q sink₁ a₁
            have hne : j ≠ i := by omega
            simp [hNil, emit, hne]
          · intro c₂ _ hMonoN ws₁ hW₁ w hw
            rw [hSub] at hW₁
            have hEqW : ws₁ = wsN.map (mapWire epN) := List.append_cancel_right (hW₁.symm.trans hywN)
            subst hEqW
            obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
            have hW0 := hMonoN ce List.mem_cons_self wsN hxwN w0 hw0
            have hEndEq : ∀ e, InFragment (.port 0 0) 1 nOut.next e →
                (if epN e = sink₁ then ce.sink else renameEndpoint ι (epN e)) = mapCopyEnd ce.emb ce.sink e := by
              intro e he; rcases he with rfl | ⟨k, s, rfl, lo, hi⟩
              · simp [epN, mapCopyEnd]
              · have hNe : Endpoint.port (k + delta) s ≠ sink₁ := by
                  intro h; rw [← h] at hs₁; change k + delta < a₁.next at hs₁; omega
                cases k with
                | zero => omega
                | succ k' => simp [epN, hNe, renameEndpoint, ι, mapCopyEnd]
            have hE := hendsN w0 hw0
            dsimp only [mapWire]
            rw [hEndEq w0.1 hE.1, hEndEq w0.2 hE.2]
            exact hW0
          · intro n hge hn
            rw [hSub] at hn ⊢
            right
            rw [hynN, List.mem_append] at hn
            have hMap : (n, Tag.dupNeg) ∈ nsN.map (mapNode (· + delta)) :=
              hn.resolve_right (fun h => by have := hb₁ _ h; omega)
            obtain ⟨⟨j0, tg'⟩, hj0, hEq⟩ := List.mem_map.mp hMap
            simp only [mapNode, Prod.mk.injEq] at hEq
            obtain ⟨hJ, rfl⟩ := hEq
            have hJb := hidsN (j0, .dupNeg) hj0
            change 1 ≤ j0 ∧ j0 < nOut.next at hJb
            have hInN : (j0, Tag.dupNeg) ∈ nOut.nodes := by rw [hxnN, List.mem_append]; exact .inl hj0
            have hDom := (SourceForkRequests.domain allLAPP N j0).mpr (List.mem_reverse.mpr hInN)
            obtain ⟨reqN, hReqN⟩ := Option.isSome_iff_exists.mp hDom
            have hRel0 : Fragments rootBuilder a₁ (· + delta) epN (.port 0 0) rootBuilder a₁ :=
              ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
            have hNotA : (j0, Tag.dupNeg) ∉ rootBuilder.nodes := by intro h; simp [rootBuilder] at h
            have hNotB : (j0 + delta, Tag.dupNeg) ∉ a₁.nodes := fun h => by have := hb₁ _ h; omega
            have hLookupEq := lookup_relocate_fromOrigin_general renN N j0 (A := allLAPP) (B := allLAPP)
              (p := []) (q := q) (fun _ => rfl) hRel0 (.inl rfl) (by change a₁.next = 1 + delta; omega) hNotA hNotB
            have hEqN : n = j0 + delta := hJ.symm
            refine ⟨0, ce, [], j0, reqN, rfl, by simp [lexicalSites], hJb.1, hInN,
              by simp [ι, hEqN], hReqN, ?_⟩
            rw [hEqN]; change (Compiler.CompiledForks.lookup allLAPP (j0 + delta) q (epN (.port 0 0)) a₁ N).bind _ = _
            rw [hLookupEq]
            have hReqN' : (Compiler.CompiledForks.lookup allLAPP j0 [] (.port 0 0) rootBuilder N).bind SourceForkRequests.fromOrigin = some reqN := hReqN
            rw [hReqN']; congr 1; cases reqN; simp [mapRequest]
    · have hlt : j < d := by omega
      have hSub : (Term.var j).substitute (substAt N d) = .var j := substAt_lt hlt
      simp only [emit, List.filterMap_cons, if_neg hjd, List.filterMap_nil] at hSinks
      obtain rfl : copies = [] := List.map_eq_nil_iff.mp hSinks
      refine ⟨id, fun _ _ _ _ _ _ h => h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro n tg hn hge; rw [hSub] at hn; have := hb₁ _ hn; omega
      · intro m tg hm hge; have := hb₂ _ hm; omega
      · intro _ h; cases h
      · intro i hi; rw [hSub]; by_cases hji : j = i <;> simp [emit, hji]
      · intro c₂ _ _ ws₁ hW₁ w hw
        rw [hSub] at hW₁
        have hL := congrArg List.length hW₁
        simp [emit] at hL
        subst hL; cases hw
      · intro n hge hn; rw [hSub] at hn; have := hb₁ _ hn; omega
  | lam body ih =>
    intro d q p sink₁ sink₂ a₁ a₂ copies hsc ha1Pos hb₁ hb₂ hs₁ hs₂ hCV hSinks
    let a1' := (a₁.cell .lam).link sink₁ (.port a₁.next 0)
    let a2' := (a₂.cell .lam).link sink₂ (.port a₂.next 0)
    let b1Out := emit allLAPP (q ++ [.body]) (.port a₁.next 2) a1' (body.substitute (substAt N (d + 1)))
    let b2Out := emit allLAPP (p ++ [.body]) (.port a₂.next 2) a2' body
    let out1 := bindTree b1Out.1 (.port a₁.next 1) (binderSinks b1Out.2)
    let out2 := bindTree b2Out.1 (.port a₂.next 1) (binderSinks b2Out.2)
    have hB1Bnd := emit_bounds allLAPP (q ++ [.body]) (.port a₁.next 2) a1' (body.substitute (substAt N (d + 1)))
      (builderBelow_cell_link hb₁ .lam sink₁ (.port a₁.next 0))
    have hB2Bnd := emit_bounds allLAPP (p ++ [.body]) (.port a₂.next 2) a2' body
      (builderBelow_cell_link hb₂ .lam sink₂ (.port a₂.next 0))
    have hT1 := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) b1Out.1 (.port a₁.next 1) (binderSinks b1Out.2)
    have hT2 := Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) b2Out.1 (.port a₂.next 1) (binderSinks b2Out.2)
    simp only [List.map_id] at hT1 hT2
    have hSinksBody : copies.map CopyEntry.sink =
        b2Out.2.filterMap (fun u => if u.1 = d + 1 then some u.2 else none) :=
      hSinks.trans (outerUses_filterMap d b2Out.2)
    have hCVBody : CopiesValid N a2'.next b2Out.1.next copies := by
      have hLe1 : a₂.next ≤ a2'.next := Nat.le_succ _
      have hLe2 : b2Out.1.next ≤ out2.next := by rw [hT2.1]; exact Nat.le_add_right ..
      exact ⟨hCV.1, fun ce hce i hi1 hi2 hIn => hCV.2.1 ce hce i hi1 hi2
        ⟨by omega, by change ce.emb i < out2.next; omega⟩, hCV.2.2⟩
    obtain ⟨ιB, isoB⟩ := ih (d := d + 1) (q := q ++ [.body]) (p := p ++ [.body])
      (sink₁ := .port a₁.next 2) (sink₂ := .port a₂.next 2) (a₁ := a1') (a₂ := a2') (copies := copies)
      hsc (by change 1 ≤ a₁.next + 1; omega)
      (builderBelow_cell_link hb₁ .lam _ _) (builderBelow_cell_link hb₂ .lam _ _)
      (Nat.lt_succ_self _) (Nat.lt_succ_self _) hCVBody hSinksBody
    let ι : Nat → Nat := fun x =>
      if x = a₁.next then a₂.next
      else if x < b1Out.1.next then ιB x
      else x - b1Out.1.next + b2Out.1.next
    have hA1LtB1 : a₁.next < b1Out.1.next := by have := hB1Bnd.2.1; change a₁.next + 1 ≤ b1Out.1.next at this; omega
    have hA2LtB2 : a₂.next < b2Out.1.next := by have := hB2Bnd.2.1; change a₂.next + 1 ≤ b2Out.1.next at this; omega
    have hBindMap : (binderSinks b1Out.2).map (fun e => if e = .port a₁.next 2 then .port a₂.next 2 else renameEndpoint ιB e) =
        binderSinks b2Out.2 := by
      have h0 := isoB.usesOuter 0 (Nat.zero_lt_succ d)
      have hEqBS : ∀ (us : List (Nat × Endpoint)),
          us.filterMap (fun u => if u.1 = 0 then some u.2 else none) = binderSinks us := by
        intro us; induction us with
        | nil => rfl
        | cons u us ihu => cases u with | mk idx ep => cases idx <;> simp [binderSinks, ihu]
      simpa [hEqBS] using h0
    let pullB : Endpoint → Endpoint := fun e => if e = .port a₁.next 2 then .port a₂.next 2 else renameEndpoint ιB e
    let pullLam : Endpoint → Endpoint := fun e => if e = sink₁ then sink₂ else renameEndpoint ι e
    have hPullAgreeB : ∀ e, InFragment (.port a₁.next 2) a1'.next b1Out.1.next e → pullLam e = pullB e := by
      intro e he; rcases he with rfl | ⟨i, s, rfl, lo, hi⟩
      · have hNe : Endpoint.port a₁.next 2 ≠ sink₁ := by
          intro h; rw [← h] at hs₁; change a₁.next < a₁.next at hs₁; omega
        simp [pullLam, pullB, hNe, renameEndpoint, ι]
      · have hNe1 : Endpoint.port i s ≠ sink₁ := by
          intro h; rw [← h] at hs₁; change i < a₁.next at hs₁; change a₁.next + 1 ≤ i at lo; omega
        have hNe2 : Endpoint.port i s ≠ .port a₁.next 2 := by
          intro h; have := (Endpoint.port.inj h).1; change a₁.next + 1 ≤ i at lo; omega
        have hNeA : i ≠ a₁.next := by change a₁.next + 1 ≤ i at lo; omega
        simp [pullLam, pullB, hNe1, hNe2, renameEndpoint, ι, hNeA, hi]
    obtain ⟨nsB1, wsB1, hnsB1, hwsB1, _, _, _, hUsesB1⟩ :=
      emit_new_fragment allLAPP (q ++ [.body]) (.port a₁.next 2) a1' (body.substitute (substAt N (d + 1)))
    have hBindMapLam : (binderSinks b1Out.2).map pullLam = binderSinks b2Out.2 := by
      have hEq : (binderSinks b1Out.2).map pullLam = (binderSinks b1Out.2).map pullB := by
        apply List.map_congr_left; intro e he
        rcases List.mem_filterMap.mp he with ⟨⟨idx, e'⟩, hm, hEqU⟩
        cases idx with
        | zero => simp at hEqU; subst hEqU; exact hPullAgreeB e' (hUsesB1 (0, e') hm)
        | succ _ => simp at hEqU
      exact hEq.trans hBindMap
    have hTreeEq : layout b2Out.1.next (binderSinks b2Out.2) =
        reindexTree pullLam b1Out.1.next b2Out.1.next (layout b1Out.1.next (binderSinks b1Out.2)) := by
      rw [← hBindMapLam]; exact reindexTree_layout pullLam b1Out.1.next b2Out.1.next (binderSinks b1Out.2)
    have hTreeSpec1 := Compiler.BinderUsePartition.layout_spec b1Out.1.next (binderSinks b1Out.2)
    have hTreeIds1 : ∀ z ∈ (layout b1Out.1.next (binderSinks b1Out.2)).nodes,
        b1Out.1.next ≤ z.1 ∧ z.1 < out1.next := by
      intro z hz
      have hMem : z.1 ∈ ((layout b1Out.1.next (binderSinks b1Out.2)).nodes.map Prod.fst).reverse :=
        List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
      rw [hTreeSpec1.2.2, List.mem_range'] at hMem
      obtain ⟨j, hj, hEq⟩ := hMem; rw [hT1.1]; omega
    have hTreeLenEq : (layout b2Out.1.next (binderSinks b2Out.2)).nodes.length =
        (layout b1Out.1.next (binderSinks b1Out.2)).nodes.length := by
      rw [hTreeEq, reindexTree_nodes_length]
    have hιB_range : ∀ z, a1'.next ≤ z → z < b1Out.1.next →
        (a2'.next ≤ ιB z ∧ ιB z < b2Out.1.next) ∨
        (∃ ce ∈ copies, ∃ j, 1 ≤ j ∧ j < nOut.next ∧ ιB z = ce.emb j) := by
      intro z hz1 hz2
      obtain ⟨tg, htg⟩ := emit_covers_range allLAPP (q ++ [.body]) (.port a₁.next 2) a1'
        (body.substitute (substAt N (d + 1))) z hz1 hz2
      rcases isoB.nodeCov z tg htg hz1 with ⟨_, h1, h2⟩ | ⟨ce, hce, j, hj1, hj2, _, hEq⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨ce, hce, j, hj1, hj2, hEq⟩
    have hA2Out : a₂.next < out2.next := by rw [hT2.1]; omega
    refine ⟨ι, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- inj
      intro x y hx1 hx2 hy1 hy2 hEq
      change x < out1.next at hx2; change y < out1.next at hy2
      have hOut2Le : ∀ z, b1Out.1.next ≤ z → z < out1.next → b2Out.1.next ≤ z - b1Out.1.next + b2Out.1.next ∧
          z - b1Out.1.next + b2Out.1.next < out2.next := by
        intro z h1 h2; rw [hT1.1] at h2; rw [hT2.1, hTreeLenEq]; omega
      by_cases hx0 : x = a₁.next
      · subst hx0
        by_cases hy0 : y = a₁.next
        · exact hy0.symm
        · by_cases hyB : y < b1Out.1.next
          · simp only [ι, ↓reduceIte, hy0, hyB] at hEq
            rcases hιB_range y (by change a₁.next + 1 ≤ y; omega) hyB with ⟨h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · change a₂.next + 1 ≤ ιB y at h1; omega
            · exact False.elim (hCV.2.1 ce hce j hj1 hj2 ⟨by rw [← hC, ← hEq]; exact Nat.le_refl _,
                by rw [← hC, ← hEq]; exact hA2Out⟩)
          · simp only [ι, ↓reduceIte, hy0, hyB] at hEq; omega
      · by_cases hy0 : y = a₁.next
        · subst hy0
          by_cases hxB : x < b1Out.1.next
          · simp only [ι, ↓reduceIte, hx0, hxB] at hEq
            rcases hιB_range x (by change a₁.next + 1 ≤ x; omega) hxB with ⟨h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · change a₂.next + 1 ≤ ιB x at h1; omega
            · exact False.elim (hCV.2.1 ce hce j hj1 hj2 ⟨by rw [← hC, hEq]; exact Nat.le_refl _,
                by rw [← hC, hEq]; exact hA2Out⟩)
          · simp only [ι, ↓reduceIte, hx0, hxB] at hEq; omega
        · by_cases hxB : x < b1Out.1.next <;> by_cases hyB : y < b1Out.1.next
          · simp only [ι, hx0, hy0, hxB, hyB, ↓reduceIte] at hEq
            exact isoB.inj x y (by change a₁.next + 1 ≤ x; omega) hxB (by change a₁.next + 1 ≤ y; omega) hyB hEq
          · simp only [ι, hx0, hy0, hxB, hyB, ↓reduceIte] at hEq
            have hY := hOut2Le y (by omega) hy2
            rcases hιB_range x (by change a₁.next + 1 ≤ x; omega) hxB with ⟨_, h2⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · omega
            · exact False.elim (hCV.2.1 ce hce j hj1 hj2 ⟨by rw [← hC, hEq]; omega, by rw [← hC, hEq]; exact hY.2⟩)
          · simp only [ι, hx0, hy0, hxB, hyB, ↓reduceIte] at hEq
            have hX := hOut2Le x (by omega) hx2
            rcases hιB_range y (by change a₁.next + 1 ≤ y; omega) hyB with ⟨_, h2⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · omega
            · exact False.elim (hCV.2.1 ce hce j hj1 hj2 ⟨by rw [← hC, ← hEq]; omega, by rw [← hC, ← hEq]; exact hX.2⟩)
          · simp only [ι, hx0, hy0, hxB, hyB, ↓reduceIte] at hEq; omega
    · -- nodeCov
      intro n tg hn hge
      change (n, tg) ∈ out1.nodes at hn
      rw [hT1.2.1, List.mem_append] at hn
      rcases hn with hTree | hBody
      · left
        have hTb := hTreeIds1 (n, tg) hTree
        have hNe : n ≠ a₁.next := by omega
        have hNlt : ¬ (n < b1Out.1.next) := by omega
        have hιn : ι n = n - b1Out.1.next + b2Out.1.next := by simp [ι, hNe, hNlt]
        refine ⟨?_, by omega, by change ι n < out2.next; rw [hT2.1, hTreeLenEq]; rw [hT1.1] at hTb; omega⟩
        change (ι n, tg) ∈ out2.nodes; rw [hT2.2.1, List.mem_append]; left
        rw [hTreeEq, reindexTree_nodes, hιn]
        exact List.mem_map.mpr ⟨(n, tg), hTree, rfl⟩
      · have hLtB := hB1Bnd.1 (n, tg) hBody
        by_cases hn0 : n = a₁.next
        · subst hn0
          have hTag : tg = .lam := by
            rcases hB1Bnd.2.2 _ hBody with hIn | hGe
            · rcases List.mem_cons.mp hIn with hEq | hOld
              · exact (Prod.mk.inj hEq).2
              · have := hb₁ _ hOld; omega
            · change a₁.next + 1 ≤ a₁.next at hGe; omega
          subst hTag
          left
          have hB2Ext := Compiler.CompiledForks.emit_extends allLAPP (p ++ [.body]) (.port a₂.next 2) a2' body
          simp only [ι, ↓reduceIte]
          refine ⟨?_, Nat.le_refl _, hA2Out⟩
          change (a₂.next, Tag.lam) ∈ out2.nodes
          rw [hT2.2.1, List.mem_append]; right
          exact hB2Ext.nodes List.mem_cons_self
        · have hLtB' : n < b1Out.1.next := hLtB
          have hιn : ι n = ιB n := by simp [ι, hn0, hLtB']
          rw [hιn]
          rcases isoB.nodeCov n tg hBody (by change a₁.next + 1 ≤ n; omega) with ⟨hM, h1, h2⟩ | hNCase
          · left
            refine ⟨?_, by change a₂.next + 1 ≤ ιB n at h1; omega,
              by change ιB n < b2Out.1.next at h2; change ιB n < out2.next; rw [hT2.1]; omega⟩
            change (ιB n, tg) ∈ out2.nodes; rw [hT2.2.1, List.mem_append]; exact .inr hM
          · exact .inr hNCase
    · -- nodeSurjM
      intro m tg hm hge
      change (m, tg) ∈ out2.nodes at hm
      rw [hT2.2.1, List.mem_append] at hm
      rcases hm with hTree | hBody
      · rw [hTreeEq, reindexTree_nodes] at hTree
        obtain ⟨⟨n, tg'⟩, hnT, hEq⟩ := List.mem_map.mp hTree
        obtain ⟨rfl, htg⟩ := Prod.mk.inj hEq
        subst htg
        have hTb := hTreeIds1 (n, tg') hnT
        refine ⟨n, ?_, by omega, hTb.2, by simp [ι, show n ≠ a₁.next by omega, show ¬ n < b1Out.1.next by omega]⟩
        change (n, tg') ∈ out1.nodes; rw [hT1.2.1, List.mem_append]; exact .inl hnT
      · by_cases hm0 : m = a₂.next
        · subst hm0
          have hTag : tg = .lam := by
            rcases hB2Bnd.2.2 _ hBody with hIn | hGe
            · rcases List.mem_cons.mp hIn with hEq | hOld
              · exact (Prod.mk.inj hEq).2
              · have := hb₂ _ hOld; omega
            · change a₂.next + 1 ≤ a₂.next at hGe; omega
          subst hTag
          have hB1Ext := Compiler.CompiledForks.emit_extends allLAPP (q ++ [.body]) (.port a₁.next 2) a1'
            (body.substitute (substAt N (d + 1)))
          refine ⟨a₁.next, ?_, Nat.le_refl _, by change a₁.next < out1.next; rw [hT1.1]; omega, by simp [ι]⟩
          change (a₁.next, Tag.lam) ∈ out1.nodes; rw [hT1.2.1, List.mem_append]
          exact .inr (hB1Ext.nodes List.mem_cons_self)
        · obtain ⟨n, hnB, hn1, hn2, hEq⟩ := isoB.nodeSurjM m tg hBody (by change a₂.next + 1 ≤ m; omega)
          have hn2' : n < b1Out.1.next := hn2
          refine ⟨n, ?_, by change a₁.next + 1 ≤ n at hn1; omega, by change n < out1.next; rw [hT1.1]; omega,
            by simp [ι, show n ≠ a₁.next by change a₁.next + 1 ≤ n at hn1; omega, hn2', hEq]⟩
          change (n, tg) ∈ out1.nodes; rw [hT1.2.1, List.mem_append]; exact .inr hnB
    · -- nodeSurjN
      intro ce hce j tg hj hMemN
      obtain ⟨n, hnB, hn1, hn2, hEq⟩ := isoB.nodeSurjN ce hce j tg hj hMemN
      have hn2' : n < b1Out.1.next := hn2
      refine ⟨n, ?_, by change a₁.next + 1 ≤ n at hn1; omega, by change n < out1.next; rw [hT1.1]; omega,
        by simp [ι, show n ≠ a₁.next by change a₁.next + 1 ≤ n at hn1; omega, hn2', hEq]⟩
      change (n, tg) ∈ out1.nodes; rw [hT1.2.1, List.mem_append]; exact .inr hnB
    · -- usesOuter
      intro i hi
      change ((Compiler.outerUses b1Out.2).filterMap (fun u => if u.1 = i then some u.2 else none)).map pullLam =
        (Compiler.outerUses b2Out.2).filterMap (fun u => if u.1 = i then some u.2 else none)
      rw [outerUses_filterMap i b1Out.2, outerUses_filterMap i b2Out.2]
      have hEq : (b1Out.2.filterMap (fun u => if u.1 = i + 1 then some u.2 else none)).map pullLam =
          (b1Out.2.filterMap (fun u => if u.1 = i + 1 then some u.2 else none)).map pullB := by
        apply List.map_congr_left; intro e he
        obtain ⟨⟨idx, ep⟩, hm, hEqU⟩ := List.mem_filterMap.mp he
        split at hEqU
        · cases hEqU; exact hPullAgreeB ep (hUsesB1 (idx, ep) hm)
        · cases hEqU
      exact hEq.trans (isoB.usesOuter (i + 1) (Nat.add_lt_add_right hi 1))
    · -- wireMono
      intro c₂ hMonoM hMonoN ws₁ hW₁ w hw
      obtain ⟨_, wsB2, _, hwsB2, _, _, _, _⟩ := emit_new_fragment allLAPP (p ++ [.body]) (.port a₂.next 2) a2' body
      have hW2Full : out2.wires = ((layout b2Out.1.next (binderSinks b2Out.2)).wires id (.port a₂.next 1) ++
          wsB2 ++ [(sink₂, .port a₂.next 0)]) ++ a₂.wires := by
        rw [hT2.2.2, hwsB2]; simp [a2', Builder.cell, Builder.link, List.append_assoc]
      have hAllM := hMonoM _ hW2Full
      have hW1Full : out1.wires = ((layout b1Out.1.next (binderSinks b1Out.2)).wires id (.port a₁.next 1) ++
          wsB1 ++ [(sink₁, .port a₁.next 0)]) ++ a₁.wires := by
        rw [hT1.2.2, hwsB1]; simp [a1', Builder.cell, Builder.link, List.append_assoc]
      have hWs1Eq : ws₁ = (layout b1Out.1.next (binderSinks b1Out.2)).wires id (.port a₁.next 1) ++
          wsB1 ++ [(sink₁, .port a₁.next 0)] := List.append_cancel_right (hW₁.symm.trans hW1Full)
      subst hWs1Eq
      rcases List.mem_append.mp hw with hTB | hHead
      · rcases List.mem_append.mp hTB with hTree | hBody
        · have hPullTree : ∀ i k, b1Out.1.next ≤ i → pullLam (.port i k) = .port (i - b1Out.1.next + b2Out.1.next) k := by
            intro i k hi
            have hNe1 : Endpoint.port i k ≠ sink₁ := by intro h; rw [← h] at hs₁; change i < a₁.next at hs₁; omega
            have hNe2 : i ≠ a₁.next := by omega
            have hNlt : ¬ (i < b1Out.1.next) := by omega
            simp [pullLam, hNe1, renameEndpoint, ι, hNe2, hNlt]
          have hPullSrc : pullLam (.port a₁.next 1) = .port a₂.next 1 := by
            have hNe : Endpoint.port a₁.next 1 ≠ sink₁ := by intro h; rw [← h] at hs₁; change a₁.next < a₁.next at hs₁; omega
            simp [pullLam, hNe, renameEndpoint, ι]
          have hWiresTree := reindexTree_wires (pullE := pullLam) (s₁ := b1Out.1.next) (s₂ := b2Out.1.next)
            (layout b1Out.1.next (binderSinks b1Out.2)) (.port a₁.next 1)
            (fun z hz => (hTreeIds1 z hz).1) hPullTree
          rw [hPullSrc, ← hTreeEq] at hWiresTree
          have hMem2 : mapWire pullLam w ∈ (layout b2Out.1.next (binderSinks b2Out.2)).wires id (.port a₂.next 1) := by
            rw [hWiresTree]; exact List.mem_map.mpr ⟨w, hTree, rfl⟩
          exact hAllM (mapWire pullLam w) (List.mem_append_left _ (List.mem_append_left _ hMem2))
        · have hMonoB2 : ∀ ws, b2Out.1.wires = ws ++ a2'.wires → ∀ u ∈ ws, c₂ u.1 = c₂ u.2 := by
            intro ws hws u hu
            have hEq : ws = wsB2 := List.append_cancel_right (hws.symm.trans hwsB2)
            subst hEq; exact hAllM u (List.mem_append_left _ (List.mem_append_right _ hu))
          obtain ⟨_, wsB1', _, hwsB1', _, _, hendsB1, _⟩ :=
            emit_new_fragment allLAPP (q ++ [.body]) (.port a₁.next 2) a1' (body.substitute (substAt N (d + 1)))
          have hEqWs : wsB1 = wsB1' := List.append_cancel_right (hwsB1.symm.trans hwsB1')
          subst hEqWs
          have hPB := isoB.wireMono c₂ hMonoB2 hMonoN wsB1 hwsB1 w hBody
          have hEnd := hendsB1 w hBody
          change c₂ (pullLam w.1) = c₂ (pullLam w.2)
          rw [hPullAgreeB w.1 hEnd.1, hPullAgreeB w.2 hEnd.2]; exact hPB
      · obtain rfl := List.mem_singleton.mp hHead
        have hNe : Endpoint.port a₁.next 0 ≠ sink₁ := by intro h; rw [← h] at hs₁; change a₁.next < a₁.next at hs₁; omega
        change c₂ (pullLam sink₁) = c₂ (pullLam (.port a₁.next 0))
        simp only [pullLam, ↓reduceIte, hNe, renameEndpoint, ι]
        exact hAllM (sink₂, .port a₂.next 0) (List.mem_append_right _ List.mem_cons_self)
    · -- forkLookup
      intro n hge hn
      change (n, Tag.dupNeg) ∈ out1.nodes at hn
      rw [hT1.2.1, List.mem_append] at hn
      rcases hn with hTree | hBody
      · left
        have hTb := hTreeIds1 (n, .dupNeg) hTree
        have hNe : n ≠ a₁.next := by omega
        have hNlt : ¬ (n < b1Out.1.next) := by omega
        have hιn : ι n = n - b1Out.1.next + b2Out.1.next := by simp [ι, hNe, hNlt]
        have hAlloc1 : (n, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated b1Out.1 out1 := by
          have hEq := Compiler.BinderUsePartition.allocated_eq (id : Endpoint → Endpoint) b1Out.1 (.port a₁.next 1) (binderSinks b1Out.2)
          simp only [List.map_id] at hEq; rw [hEq]; exact hTree
        have hAlloc2 : (ι n, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated b2Out.1 out2 := by
          have hEq := Compiler.BinderUsePartition.allocated_eq (id : Endpoint → Endpoint) b2Out.1 (.port a₂.next 1) (binderSinks b2Out.2)
          simp only [List.map_id] at hEq; rw [hEq, hTreeEq, reindexTree_nodes, hιn]
          exact List.mem_map.mpr ⟨(n, .dupNeg), hTree, rfl⟩
        let sU1 := useLocations allLAPP (q ++ [.body]) (.port a₁.next 2) a1' 0 (body.substitute (substAt N (d + 1)))
        let sU2 := useLocations allLAPP (p ++ [.body]) (.port a₂.next 2) a2' 0 body
        have hFstEq : sU1.map Prod.fst = sU2.map Prod.fst := by
          rw [Compiler.location_paths, Compiler.location_paths]
          exact lexicalSites_substAt_lt hN hsc (Nat.zero_lt_succ d)
        have hSpecU1 := Compiler.BinderUsePartition.layout_spec b1Out.1.next sU1
        have hSpecU2 := Compiler.BinderUsePartition.layout_spec b2Out.1.next sU2
        have hFind1 : ((layout b1Out.1.next sU1).find n).isSome = true := by
          have hEqA : Compiler.BinderUsePartition.allocated b1Out.1 out1 = (layout b1Out.1.next sU1).nodes := by
            have hproj : sU1.map Prod.snd = binderSinks b1Out.2 := Compiler.binder_locations ..
            have hEq : bindTree b1Out.1 (.port a₁.next 1) (sU1.map Prod.snd) = out1 := by rw [hproj]
            rw [← hEq]; exact Compiler.BinderUsePartition.allocated_eq Prod.snd b1Out.1 (.port a₁.next 1) sU1
          obtain ⟨l, r, hf, _⟩ := Compiler.BinderUsePartition.fork_at Prod.snd b1Out.1 (.port a₁.next 1) sU1 n
            (by rw [Compiler.BinderUsePartition.allocated_eq, ← hEqA]; exact hAlloc1)
          simp [hf]
        obtain ⟨lr1, hlr1⟩ := Option.isSome_iff_exists.mp hFind1
        have hTreeU1 := reindexTree_layout Prod.fst b1Out.1.next b1Out.1.next sU1
        have hTreeU2 := reindexTree_layout Prod.fst b2Out.1.next b2Out.1.next sU2
        have hTreeShift := reindexTree_layout (id : Source.Addr → Source.Addr) b1Out.1.next b2Out.1.next (sU1.map Prod.fst)
        simp only [List.map_id] at hTreeShift
        have hF1 : (layout b1Out.1.next (sU1.map Prod.fst)).find n =
            some (reindexTree Prod.fst b1Out.1.next b1Out.1.next lr1.1, reindexTree Prod.fst b1Out.1.next b1Out.1.next lr1.2) := by
          have hIdsU1 : ∀ z ∈ (layout b1Out.1.next sU1).nodes, b1Out.1.next ≤ z.1 := by
            intro z hz
            have hm : z.1 ∈ ((layout b1Out.1.next sU1).nodes.map Prod.fst).reverse :=
              List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
            rw [hSpecU1.2.2, List.mem_range'] at hm; obtain ⟨_, _, hEq⟩ := hm; omega
          rw [hTreeU1]
          have hR := reindexTree_find Prod.fst b1Out.1.next b1Out.1.next (layout b1Out.1.next sU1) hIdsU1 n hTb.1
          simpa [Nat.sub_add_cancel hTb.1, hlr1] using hR
        have hIdsP1 : ∀ z ∈ (layout b1Out.1.next (sU1.map Prod.fst)).nodes, b1Out.1.next ≤ z.1 := by
          intro z hz
          have hm : z.1 ∈ ((layout b1Out.1.next (sU1.map Prod.fst)).nodes.map Prod.fst).reverse :=
            List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
          rw [(Compiler.BinderUsePartition.layout_spec ..).2.2, List.mem_range'] at hm; obtain ⟨_, _, hEq⟩ := hm; omega
        have hF2P : (layout b2Out.1.next (sU2.map Prod.fst)).find (ι n) =
            some (reindexTree id b1Out.1.next b2Out.1.next (reindexTree Prod.fst b1Out.1.next b1Out.1.next lr1.1),
                  reindexTree id b1Out.1.next b2Out.1.next (reindexTree Prod.fst b1Out.1.next b1Out.1.next lr1.2)) := by
          rw [← hFstEq, hTreeShift, hιn]
          have hR := reindexTree_find (id : Source.Addr → Source.Addr) b1Out.1.next b2Out.1.next
            (layout b1Out.1.next (sU1.map Prod.fst)) hIdsP1 n hTb.1
          rw [hR, hF1]; rfl
        have hFind2 : ((layout b2Out.1.next sU2).find (ι n)).isSome = true := by
          have hEqA : Compiler.BinderUsePartition.allocated b2Out.1 out2 = (layout b2Out.1.next sU2).nodes := by
            have hproj : sU2.map Prod.snd = binderSinks b2Out.2 := Compiler.binder_locations ..
            have hEq : bindTree b2Out.1 (.port a₂.next 1) (sU2.map Prod.snd) = out2 := by rw [hproj]
            rw [← hEq]; exact Compiler.BinderUsePartition.allocated_eq Prod.snd b2Out.1 (.port a₂.next 1) sU2
          obtain ⟨l, r, hf, _⟩ := Compiler.BinderUsePartition.fork_at Prod.snd b2Out.1 (.port a₂.next 1) sU2 (ι n)
            (by rw [Compiler.BinderUsePartition.allocated_eq, ← hEqA]; exact hAlloc2)
          simp [hf]
        obtain ⟨lr2, hlr2⟩ := Option.isSome_iff_exists.mp hFind2
        have hIdsU2 : ∀ z ∈ (layout b2Out.1.next sU2).nodes, b2Out.1.next ≤ z.1 := by
          intro z hz
          have hm : z.1 ∈ ((layout b2Out.1.next sU2).nodes.map Prod.fst).reverse :=
            List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
          rw [hSpecU2.2.2, List.mem_range'] at hm; obtain ⟨_, _, hEq⟩ := hm; omega
        have hF2From2 : (layout b2Out.1.next (sU2.map Prod.fst)).find (ι n) =
            some (reindexTree Prod.fst b2Out.1.next b2Out.1.next lr2.1, reindexTree Prod.fst b2Out.1.next b2Out.1.next lr2.2) := by
          rw [hTreeU2]
          have hR := reindexTree_find Prod.fst b2Out.1.next b2Out.1.next (layout b2Out.1.next sU2) hIdsU2 (ι n) (by omega)
          simpa [Nat.sub_add_cancel (show b2Out.1.next ≤ ι n by omega), hlr2] using hR
        have hPairEq := Option.some.inj (hF2From2.symm.trans hF2P)
        have hLeftEq : lr2.1.uses.map Prod.fst = lr1.1.uses.map Prod.fst := by
          have h := congrArg Compiler.BinderUsePartition.Tree.uses (Prod.mk.inj hPairEq).1
          simpa [reindexTree_uses] using h
        have hRightEq : lr2.2.uses.map Prod.fst = lr1.2.uses.map Prod.fst := by
          have h := congrArg Compiler.BinderUsePartition.Tree.uses (Prod.mk.inj hPairEq).2
          simpa [reindexTree_uses] using h
        have hRightNonempty : lr1.2.uses ≠ [] := by
          intro hNil
          obtain ⟨l, r, hf, hSplit⟩ := Compiler.BinderUsePartition.fork_at Prod.snd b1Out.1 (.port a₁.next 1) sU1 n
            (by have hproj : sU1.map Prod.snd = binderSinks b1Out.2 := Compiler.binder_locations ..
                have hEq : bindTree b1Out.1 (.port a₁.next 1) (sU1.map Prod.snd) = out1 := by rw [hproj]
                rw [hEq]; exact hAlloc1)
          rw [hlr1] at hf; obtain rfl := Option.some.inj hf
          have hPos := hSplit.nonemptyRight; rw [hNil] at hPos; exact Nat.not_lt_zero _ hPos
        cases hR1 : lr1.2.uses with
        | nil => exact False.elim (hRightNonempty hR1)
        | cons hd1 tl1 =>
          let o1 : Compiler.CompiledForks.Origin := ⟨[], body.substitute (substAt N (d + 1)), sU1, lr1.1, lr1.2⟩
          let o2 : Compiler.CompiledForks.Origin := ⟨[], body, sU2, lr2.1, lr2.2⟩
          let req : SourceForkRequests.Request :=
            ⟨[], .body :: hd1.1, SourceForkRequests.absolute o1 lr1.1.uses, SourceForkRequests.absolute o1 lr1.2.uses⟩
          have hFrom1 : SourceForkRequests.fromOrigin o1 = some req := by
            simp [SourceForkRequests.fromOrigin, o1, req, hR1]
          have hFrom2 : SourceForkRequests.fromOrigin o2 = some req :=
            (fromOrigin_of_fst o2 o1 rfl hLeftEq hRightEq).trans hFrom1
          refine ⟨req, ?_, ?_, ?_⟩
          · change ((if (n, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated b1Out.1 out1 then
              ((layout b1Out.1.next sU1).find n).map (fun lr => ⟨[], body.substitute (substAt N (d + 1)), sU1, lr.1, lr.2⟩)
              else _).bind SourceForkRequests.fromOrigin) = some req
            rw [if_pos hAlloc1, hlr1]; exact hFrom1
          · change ((if (ι n, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated b2Out.1 out2 then
              ((layout b2Out.1.next sU2).find (ι n)).map (fun lr => ⟨[], body, sU2, lr.1, lr.2⟩)
              else _).bind SourceForkRequests.fromOrigin) = some req
            rw [if_pos hAlloc2, hlr2]; exact hFrom2
          · intro u hu pr hpr r hEq
            obtain ⟨pr', hpr', rfl⟩ := List.mem_map.mp hpr
            have hInBody0 : ∀ x ∈ lr2.1.uses ++ lr2.2.uses, x.1 ∈ lexicalSites 0 body := by
              intro x hx
              obtain ⟨l, r', hf, hSplit⟩ := Compiler.BinderUsePartition.fork_at Prod.snd b2Out.1 (.port a₂.next 1) sU2 (ι n)
                (by have hproj : sU2.map Prod.snd = binderSinks b2Out.2 := Compiler.binder_locations ..
                    have hEq : bindTree b2Out.1 (.port a₂.next 1) (sU2.map Prod.snd) = out2 := by rw [hproj]
                    rw [hEq]; exact hAlloc2)
              rw [hlr2] at hf; obtain rfl := Option.some.inj hf
              obtain ⟨bef, aft, hInt⟩ := hSplit.interval
              have hxIn : x ∈ sU2 := by rw [hInt]; exact List.mem_append_left _ (List.mem_append_right _ hx)
              rw [← Compiler.location_paths body allLAPP (p ++ [.body]) (.port a₂.next 2) a2' 0]
              exact List.mem_map.mpr ⟨x, hxIn, rfl⟩
            have hFrom2' := hFrom2
            simp only [SourceForkRequests.fromOrigin, o2] at hFrom2'
            cases hR2 : lr2.2.uses with
            | nil => rw [hR2] at hFrom2'; cases hFrom2'
            | cons hd2 tl2 =>
              rw [hR2] at hFrom2'
              have hReqEq := Option.some.inj hFrom2'
              rw [← hReqEq] at hu
              simp only [List.mem_cons, List.mem_append, SourceForkRequests.absolute, List.nil_append, List.mem_map] at hu
              rcases hu with (h1 | h2 | ⟨x, hx, h3⟩) | ⟨x, hx, h4⟩
              · rw [h1] at hEq; cases hEq
              · rw [h2] at hEq
                exact lexicalSites_disjoint_lt (Nat.zero_lt_succ d) hd2.1
                  (hInBody0 hd2 (List.mem_append_right _ (by rw [hR2]; exact List.mem_cons_self))) pr' hpr' r (List.cons.inj hEq).2
              · rw [← h3] at hEq
                exact lexicalSites_disjoint_lt (Nat.zero_lt_succ d) x.1
                  (hInBody0 x (List.mem_append_left _ hx)) pr' hpr' r (List.cons.inj hEq).2
              · rw [← h4] at hEq
                exact lexicalSites_disjoint_lt (Nat.zero_lt_succ d) x.1
                  (hInBody0 x (List.mem_append_right _ (by rw [hR2]; exact List.mem_cons.mpr hx))) pr' hpr' r (List.cons.inj hEq).2
      · -- Inside body!
        have hLtB : n < b1Out.1.next := hB1Bnd.1 (n, .dupNeg) hBody
        have hNe : n ≠ a₁.next := by
          intro h; subst h
          rcases hB1Bnd.2.2 _ hBody with hIn | hGe
          · rcases List.mem_cons.mp hIn with hEq | hOld
            · cases hEq
            · have := hb₁ _ hOld; omega
          · change a₁.next + 1 ≤ a₁.next at hGe; omega
        have hιn : ι n = ιB n := by simp [ι, hNe, hLtB]
        have hNotAlloc1 : (n, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated b1Out.1 out1 := by
          intro hA
          have hEq := Compiler.BinderUsePartition.allocated_eq (id : Endpoint → Endpoint) b1Out.1 (.port a₁.next 1) (binderSinks b1Out.2)
          simp only [List.map_id] at hEq; rw [hEq] at hA
          have := (hTreeIds1 _ hA).1; omega
        have hL1 : (Compiler.CompiledForks.lookup allLAPP n q sink₁ a₁ ((Term.lam body).substitute (substAt N d))).bind
            SourceForkRequests.fromOrigin =
            ((Compiler.CompiledForks.lookup allLAPP n (q ++ [.body]) (.port a₁.next 2) a1'
              (body.substitute (substAt N (d + 1)))).bind SourceForkRequests.fromOrigin).map (mapRequest (Branch.body :: ·)) := by
          change ((if (n, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated b1Out.1 out1 then _ else
            (Compiler.CompiledForks.lookup allLAPP n (q ++ [.body]) (.port a₁.next 2) a1'
              (body.substitute (substAt N (d + 1)))).map (fun o => { o with owner := .body :: o.owner })).bind
            SourceForkRequests.fromOrigin) = _
          rw [if_neg hNotAlloc1, bind_fromOrigin_under]
        rcases isoB.forkLookup n (by change a₁.next + 1 ≤ n; omega) hBody with
          ⟨reqB, hLB1, hLB2, hDisjB⟩ | ⟨r, ce, prB, j, reqN, hCR, hPR, hj1, hjMem, hιEq, hLN, hLB1⟩
        · left
          have hLtB2 : ιB n < b2Out.1.next := by
            cases hc : Compiler.CompiledForks.lookup allLAPP (ιB n) (p ++ [.body]) (.port a₂.next 2) a2' body with
            | none => rw [hc] at hLB2; cases hLB2
            | some oB2 =>
              have hInB2 := (compiledForks_lookup_in_new allLAPP (ιB n) (p ++ [.body]) (.port a₂.next 2) a2' body
                (builderBelow_cell_link hb₂ .lam _ _) hc).2.1
              exact hB2Bnd.1 _ hInB2
          have hNotAlloc2 : (ιB n, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated b2Out.1 out2 := by
            intro hA
            have hEq := Compiler.BinderUsePartition.allocated_eq (id : Endpoint → Endpoint) b2Out.1 (.port a₂.next 1) (binderSinks b2Out.2)
            simp only [List.map_id] at hEq; rw [hEq] at hA
            have hSpec2 := Compiler.BinderUsePartition.layout_spec b2Out.1.next (binderSinks b2Out.2)
            have hm : ιB n ∈ ((layout b2Out.1.next (binderSinks b2Out.2)).nodes.map Prod.fst).reverse :=
              List.mem_reverse.mpr (List.mem_map.mpr ⟨(ιB n, .dupNeg), hA, rfl⟩)
            rw [hSpec2.2.2, List.mem_range'] at hm; obtain ⟨_, _, hEq'⟩ := hm; omega
          have hL2 : (Compiler.CompiledForks.lookup allLAPP (ι n) p sink₂ a₂ (.lam body)).bind
              SourceForkRequests.fromOrigin =
              ((Compiler.CompiledForks.lookup allLAPP (ιB n) (p ++ [.body]) (.port a₂.next 2) a2' body).bind
                SourceForkRequests.fromOrigin).map (mapRequest (Branch.body :: ·)) := by
            rw [hιn]
            change ((if (ιB n, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated b2Out.1 out2 then _ else
              (Compiler.CompiledForks.lookup allLAPP (ιB n) (p ++ [.body]) (.port a₂.next 2) a2' body).map
                (fun o => { o with owner := .body :: o.owner })).bind SourceForkRequests.fromOrigin) = _
            rw [if_neg hNotAlloc2, bind_fromOrigin_under]
          refine ⟨mapRequest (Branch.body :: ·) reqB, by rw [hL1, hLB1]; rfl, by rw [hL2, hLB2]; rfl, ?_⟩
          intro u hu pr hpr rr hEq
          obtain ⟨pr', hpr', rfl⟩ := List.mem_map.mp hpr
          simp only [mapRequest, List.mem_cons, List.mem_append, List.mem_map] at hu
          rcases hu with (h1 | h2 | ⟨x, hx, h3⟩) | ⟨x, hx, h4⟩
          · rw [h1] at hEq; exact hDisjB reqB.owner List.mem_cons_self pr' hpr' rr (List.cons.inj hEq).2
          · rw [h2] at hEq; exact hDisjB reqB.cut (List.mem_cons_of_mem _ List.mem_cons_self) pr' hpr' rr (List.cons.inj hEq).2
          · rw [← h3] at hEq; exact hDisjB x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) pr' hpr' rr (List.cons.inj hEq).2
          · rw [← h4] at hEq; exact hDisjB x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) pr' hpr' rr (List.cons.inj hEq).2
        · right
          refine ⟨r, ce, .body :: prB, j, reqN, hCR, ?_, hj1, hjMem, hιn.trans hιEq, hLN, ?_⟩
          · simp only [lexicalSites, List.getElem?_map, hPR]; rfl
          · rw [hL1, hLB1]; simp only [Option.map_some, Option.some.injEq]
            cases reqN; simp [mapRequest, List.map_map, Function.comp_def]
  | app f arg ihf iha =>
    intro d q p sink₁ sink₂ a₁ a₂ copies hsc ha1Pos hb₁ hb₂ hs₁ hs₂ hCV hSinks
    let a1' := (a₁.cell .lapp).link sink₁ (.port a₁.next 0)
    let a2' := (a₂.cell .lapp).link sink₂ (.port a₂.next 0)
    let f1Out := emit allLAPP (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))
    let f2Out := emit allLAPP (p ++ [.fn]) (.port a₂.next 2) a2' f
    let g1Out := emit allLAPP (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d))
    let g2Out := emit allLAPP (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg
    have hF1Bnd := emit_bounds allLAPP (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))
      (builderBelow_cell_link hb₁ .lapp _ _)
    have hF2Bnd := emit_bounds allLAPP (p ++ [.fn]) (.port a₂.next 2) a2' f
      (builderBelow_cell_link hb₂ .lapp _ _)
    have hG1Bnd := emit_bounds allLAPP (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d)) hF1Bnd.1
    have hG2Bnd := emit_bounds allLAPP (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg hF2Bnd.1
    have hA1LtF1 : a₁.next < f1Out.1.next := by have := hF1Bnd.2.1; change a₁.next + 1 ≤ f1Out.1.next at this; omega
    have hA2LtF2 : a₂.next < f2Out.1.next := by have := hF2Bnd.2.1; change a₂.next + 1 ≤ f2Out.1.next at this; omega
    -- Split `copies` into `copiesF ++ copiesA` matching `f2Out.2` and `g2Out.2`!
    let sf := f2Out.2.filterMap (fun u => if u.1 = d then some u.2 else none)
    let sa := g2Out.2.filterMap (fun u => if u.1 = d then some u.2 else none)
    have hSinksApp : copies.map CopyEntry.sink = sf ++ sa := by
      simpa [emit, allLAPP, List.filterMap_append, sf, sa] using hSinks
    let copiesF := copies.take sf.length
    let copiesA := copies.drop sf.length
    have hSplitC : copies = copiesF ++ copiesA := (List.take_append_drop sf.length copies).symm
    have hLenF : copiesF.length = sf.length := by
      have hTot := congrArg List.length hSinksApp
      simp only [List.length_map, List.length_append] at hTot
      simp [copiesF]; omega
    have hMapSplit : copiesF.map CopyEntry.sink = sf ∧ copiesA.map CopyEntry.sink = sa := by
      rw [hSplitC, List.map_append] at hSinksApp
      exact List.append_inj hSinksApp (by simp [hLenF])
    have hSfLen : sf.length = (lexicalSites d f).length :=
      filterMap_uses_length allLAPP (p ++ [.fn]) (.port a₂.next 2) a2' d f
    have hCVF : CopiesValid N a2'.next f2Out.1.next copiesF := by
      refine ⟨fun ce hce => hCV.1 ce (List.mem_of_mem_take hce),
        fun ce hce i hi1 hi2 hIn => hCV.2.1 ce (List.mem_of_mem_take hce) i hi1 hi2
          ⟨by have h1 := hIn.1; change a₂.next + 1 ≤ ce.emb i at h1; omega, Nat.lt_of_lt_of_le hIn.2 hG2Bnd.2.1⟩, ?_⟩
      intro r1 r2 ce1 ce2 hne h1 h2
      have h1' : copies[r1]? = some ce1 := by
        have hlt : r1 < sf.length := by
          have := List.getElem?_eq_some_iff.mp h1; obtain ⟨h, _⟩ := this; rw [hLenF] at h; exact h
        rw [List.getElem?_take_of_lt hlt] at h1; exact h1
      have h2' : copies[r2]? = some ce2 := by
        have hlt : r2 < sf.length := by
          have := List.getElem?_eq_some_iff.mp h2; obtain ⟨h, _⟩ := this; rw [hLenF] at h; exact h
        rw [List.getElem?_take_of_lt hlt] at h2; exact h2
      exact hCV.2.2 r1 r2 ce1 ce2 hne h1' h2'
    have hCVA : CopiesValid N f2Out.1.next g2Out.1.next copiesA := by
      refine ⟨fun ce hce => hCV.1 ce (List.mem_of_mem_drop hce),
        fun ce hce i hi1 hi2 hIn => hCV.2.1 ce (List.mem_of_mem_drop hce) i hi1 hi2
          ⟨by omega, hIn.2⟩, ?_⟩
      intro r1 r2 ce1 ce2 hne h1 h2
      simp only [copiesA, List.getElem?_drop] at h1 h2
      exact hCV.2.2 (sf.length + r1) (sf.length + r2) ce1 ce2 (by omega) h1 h2
    obtain ⟨ιF, isoF⟩ := ihf (d := d) (q := q ++ [.fn]) (p := p ++ [.fn])
      (sink₁ := .port a₁.next 2) (sink₂ := .port a₂.next 2) (a₁ := a1') (a₂ := a2') (copies := copiesF)
      hsc.1 (by change 1 ≤ a₁.next + 1; omega)
      (builderBelow_cell_link hb₁ .lapp _ _) (builderBelow_cell_link hb₂ .lapp _ _)
      (Nat.lt_succ_self _) (Nat.lt_succ_self _) hCVF hMapSplit.1
    obtain ⟨ιA, isoA⟩ := iha (d := d) (q := q ++ [.arg]) (p := p ++ [.arg])
      (sink₁ := .port a₁.next 1) (sink₂ := .port a₂.next 1) (a₁ := f1Out.1) (a₂ := f2Out.1) (copies := copiesA)
      hsc.2 (by omega) hF1Bnd.1 hF2Bnd.1 hA1LtF1 hA2LtF2 hCVA hMapSplit.2
    let ι : Nat → Nat := fun x =>
      if x = a₁.next then a₂.next
      else if x < f1Out.1.next then ιF x
      else ιA x
    have hιF_range : ∀ z, a1'.next ≤ z → z < f1Out.1.next →
        (a2'.next ≤ ιF z ∧ ιF z < f2Out.1.next) ∨
        (∃ ce ∈ copiesF, ∃ j, 1 ≤ j ∧ j < nOut.next ∧ ιF z = ce.emb j) := by
      intro z hz1 hz2
      obtain ⟨tg, htg⟩ := emit_covers_range allLAPP (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d)) z hz1 hz2
      rcases isoF.nodeCov z tg htg hz1 with ⟨_, h1, h2⟩ | ⟨ce, hce, j, hj1, hj2, _, hEq⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨ce, hce, j, hj1, hj2, hEq⟩
    have hιA_range : ∀ z, f1Out.1.next ≤ z → z < g1Out.1.next →
        (f2Out.1.next ≤ ιA z ∧ ιA z < g2Out.1.next) ∨
        (∃ ce ∈ copiesA, ∃ j, 1 ≤ j ∧ j < nOut.next ∧ ιA z = ce.emb j) := by
      intro z hz1 hz2
      obtain ⟨tg, htg⟩ := emit_covers_range allLAPP (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d)) z hz1 hz2
      rcases isoA.nodeCov z tg htg hz1 with ⟨_, h1, h2⟩ | ⟨ce, hce, j, hj1, hj2, _, hEq⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨ce, hce, j, hj1, hj2, hEq⟩
    have hDisjFA : ∀ ce1 ∈ copiesF, ∀ ce2 ∈ copiesA,
        ∀ i j, 1 ≤ i → i < nOut.next → 1 ≤ j → j < nOut.next → ce1.emb i ≠ ce2.emb j := by
      intro ce1 h1 ce2 h2 i j hi1 hi2 hj1 hj2
      obtain ⟨r1, hr1, hGet1⟩ := List.getElem_of_mem h1
      obtain ⟨r2, hr2, hGet2⟩ := List.getElem_of_mem h2
      have h1' : copies[r1]? = some ce1 := by
        have hlt : r1 < sf.length := by rw [← hLenF]; exact hr1
        have := List.getElem?_take_of_lt (l := copies) hlt
        rw [← this, List.getElem?_eq_getElem hr1, hGet1]
      have h2' : copies[sf.length + r2]? = some ce2 := by
        have := List.getElem?_drop (xs := copies) (i := sf.length) (j := r2)
        rw [← this, List.getElem?_eq_getElem hr2, hGet2]
      have hlt : r1 < sf.length := by rw [← hLenF]; exact hr1
      exact hCV.2.2 r1 (sf.length + r2) ce1 ce2 (by omega) h1' h2' i j hi1 hi2 hj1 hj2
    have hA2Out : a₂.next < g2Out.1.next := Nat.lt_of_lt_of_le hA2LtF2 hG2Bnd.2.1
    let pullApp : Endpoint → Endpoint := fun e => if e = sink₁ then sink₂ else renameEndpoint ι e
    let pullF : Endpoint → Endpoint := fun e => if e = .port a₁.next 2 then .port a₂.next 2 else renameEndpoint ιF e
    let pullA : Endpoint → Endpoint := fun e => if e = .port a₁.next 1 then .port a₂.next 1 else renameEndpoint ιA e
    have hPullAgreeF : ∀ e, InFragment (.port a₁.next 2) a1'.next f1Out.1.next e → pullApp e = pullF e := by
      intro e he; rcases he with rfl | ⟨i, s, rfl, lo, hi⟩
      · have hNe : Endpoint.port a₁.next 2 ≠ sink₁ := by intro h; rw [← h] at hs₁; change a₁.next < a₁.next at hs₁; omega
        simp [pullApp, pullF, hNe, renameEndpoint, ι]
      · have hNe1 : Endpoint.port i s ≠ sink₁ := by
          intro h; rw [← h] at hs₁; change i < a₁.next at hs₁; change a₁.next + 1 ≤ i at lo; omega
        have hNe2 : Endpoint.port i s ≠ .port a₁.next 2 := by
          intro h; have := (Endpoint.port.inj h).1; change a₁.next + 1 ≤ i at lo; omega
        simp [pullApp, pullF, hNe1, hNe2, renameEndpoint, ι, show i ≠ a₁.next by change a₁.next + 1 ≤ i at lo; omega, hi]
    have hPullAgreeA : ∀ e, InFragment (.port a₁.next 1) f1Out.1.next g1Out.1.next e → pullApp e = pullA e := by
      intro e he; rcases he with rfl | ⟨i, s, rfl, lo, hi⟩
      · have hNe : Endpoint.port a₁.next 1 ≠ sink₁ := by intro h; rw [← h] at hs₁; change a₁.next < a₁.next at hs₁; omega
        simp [pullApp, pullA, hNe, renameEndpoint, ι]
      · have hNe1 : Endpoint.port i s ≠ sink₁ := by intro h; rw [← h] at hs₁; change i < a₁.next at hs₁; omega
        have hNe2 : Endpoint.port i s ≠ .port a₁.next 1 := by intro h; have := (Endpoint.port.inj h).1; omega
        simp [pullApp, pullA, hNe1, hNe2, renameEndpoint, ι, show i ≠ a₁.next by omega, show ¬ i < f1Out.1.next by omega]
    have hG1Ext := Compiler.CompiledForks.emit_extends allLAPP (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d))
    have hG2Ext := Compiler.CompiledForks.emit_extends allLAPP (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg
    have hF1Ext := Compiler.CompiledForks.emit_extends allLAPP (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))
    have hF2Ext := Compiler.CompiledForks.emit_extends allLAPP (p ++ [.fn]) (.port a₂.next 2) a2' f
    refine ⟨ι, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- inj
      intro x y hx1 hx2 hy1 hy2 hEq
      change x < g1Out.1.next at hx2; change y < g1Out.1.next at hy2
      by_cases hx0 : x = a₁.next
      · subst hx0
        by_cases hy0 : y = a₁.next
        · exact hy0.symm
        · by_cases hyF : y < f1Out.1.next
          · simp only [ι, ↓reduceIte, hy0, hyF] at hEq
            rcases hιF_range y (by change a₁.next + 1 ≤ y; omega) hyF with ⟨h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · change a₂.next + 1 ≤ ιF y at h1; omega
            · exact False.elim (hCV.2.1 ce (List.mem_of_mem_take hce) j hj1 hj2 ⟨by rw [← hC, ← hEq]; exact Nat.le_refl _, by rw [← hC, ← hEq]; exact hA2Out⟩)
          · simp only [ι, ↓reduceIte, hy0, hyF] at hEq
            rcases hιA_range y (by omega) hy2 with ⟨h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · omega
            · exact False.elim (hCV.2.1 ce (List.mem_of_mem_drop hce) j hj1 hj2 ⟨by rw [← hC, ← hEq]; exact Nat.le_refl _, by rw [← hC, ← hEq]; exact hA2Out⟩)
      · by_cases hy0 : y = a₁.next
        · subst hy0
          by_cases hxF : x < f1Out.1.next
          · simp only [ι, ↓reduceIte, hx0, hxF] at hEq
            rcases hιF_range x (by change a₁.next + 1 ≤ x; omega) hxF with ⟨h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · change a₂.next + 1 ≤ ιF x at h1; omega
            · exact False.elim (hCV.2.1 ce (List.mem_of_mem_take hce) j hj1 hj2 ⟨by rw [← hC, hEq]; exact Nat.le_refl _, by rw [← hC, hEq]; exact hA2Out⟩)
          · simp only [ι, ↓reduceIte, hx0, hxF] at hEq
            rcases hιA_range x (by omega) hx2 with ⟨h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hC⟩
            · omega
            · exact False.elim (hCV.2.1 ce (List.mem_of_mem_drop hce) j hj1 hj2 ⟨by rw [← hC, hEq]; exact Nat.le_refl _, by rw [← hC, hEq]; exact hA2Out⟩)
        · by_cases hxF : x < f1Out.1.next <;> by_cases hyF : y < f1Out.1.next
          · simp only [ι, hx0, hy0, hxF, hyF, ↓reduceIte] at hEq
            exact isoF.inj x y (by change a₁.next + 1 ≤ x; omega) hxF (by change a₁.next + 1 ≤ y; omega) hyF hEq
          · simp only [ι, hx0, hy0, hxF, hyF, ↓reduceIte] at hEq
            rcases hιF_range x (by change a₁.next + 1 ≤ x; omega) hxF with ⟨h1, h2⟩ | ⟨ce1, hce1, j1, hj1, hj1', hC1⟩ <;>
              rcases hιA_range y (by omega) hy2 with ⟨h3, h4⟩ | ⟨ce2, hce2, j2, hj2, hj2', hC2⟩
            · omega
            · exact False.elim (hCV.2.1 ce2 (List.mem_of_mem_drop hce2) j2 hj2 hj2' ⟨by rw [← hC2, ← hEq]; change a₂.next + 1 ≤ ιF x at h1; omega, by rw [← hC2, ← hEq]; exact Nat.lt_of_lt_of_le h2 hG2Bnd.2.1⟩)
            · exact False.elim (hCV.2.1 ce1 (List.mem_of_mem_take hce1) j1 hj1 hj1' ⟨by rw [← hC1, hEq]; omega, by rw [← hC1, hEq]; exact h4⟩)
            · exact False.elim (hDisjFA ce1 hce1 ce2 hce2 j1 j2 hj1 hj1' hj2 hj2' (hC1.symm.trans (hEq.trans hC2)))
          · simp only [ι, hx0, hy0, hxF, hyF, ↓reduceIte] at hEq
            rcases hιA_range x (by omega) hx2 with ⟨h1, h2⟩ | ⟨ce1, hce1, j1, hj1, hj1', hC1⟩ <;>
              rcases hιF_range y (by change a₁.next + 1 ≤ y; omega) hyF with ⟨h3, h4⟩ | ⟨ce2, hce2, j2, hj2, hj2', hC2⟩
            · omega
            · exact False.elim (hCV.2.1 ce2 (List.mem_of_mem_take hce2) j2 hj2 hj2' ⟨by rw [← hC2, ← hEq]; omega, by rw [← hC2, ← hEq]; exact h2⟩)
            · exact False.elim (hCV.2.1 ce1 (List.mem_of_mem_drop hce1) j1 hj1 hj1' ⟨by rw [← hC1, hEq]; change a₂.next + 1 ≤ ιF y at h3; omega, by rw [← hC1, hEq]; exact Nat.lt_of_lt_of_le h4 hG2Bnd.2.1⟩)
            · exact False.elim (hDisjFA ce2 hce2 ce1 hce1 j2 j1 hj2 hj2' hj1 hj1' (hC2.symm.trans (hEq.symm.trans hC1)))
          · simp only [ι, hx0, hy0, hxF, hyF, ↓reduceIte] at hEq
            exact isoA.inj x y (by omega) hx2 (by omega) hy2 hEq
    · -- nodeCov
      intro n tg hn hge
      change (n, tg) ∈ g1Out.1.nodes at hn
      rcases hG1Bnd.2.2 _ hn with hInF | hGeF
      · have hLtF := hF1Bnd.1 _ hInF
        by_cases hn0 : n = a₁.next
        · subst hn0
          have hTag : tg = .lapp := by
            rcases hF1Bnd.2.2 _ hInF with hInA | hGeA
            · rcases List.mem_cons.mp hInA with hEq | hOld
              · exact (Prod.mk.inj hEq).2
              · have := hb₁ _ hOld; omega
            · change a₁.next + 1 ≤ a₁.next at hGeA; omega
          subst hTag
          left
          simp only [ι, ↓reduceIte]
          exact ⟨hG2Ext.nodes (hF2Ext.nodes List.mem_cons_self), Nat.le_refl _, hA2Out⟩
        · have hLtF' : n < f1Out.1.next := hLtF
          have hιn : ι n = ιF n := by simp [ι, hn0, hLtF']
          rw [hιn]
          rcases isoF.nodeCov n tg hInF (by change a₁.next + 1 ≤ n; omega) with ⟨hM, h1, h2⟩ | ⟨ce, hce, j, hj1, hj2, hM, hE⟩
          · exact .inl ⟨hG2Ext.nodes hM, by change a₂.next + 1 ≤ ιF n at h1; omega, Nat.lt_of_lt_of_le h2 hG2Bnd.2.1⟩
          · exact .inr ⟨ce, List.mem_of_mem_take hce, j, hj1, hj2, hM, hE⟩
      · have hιn : ι n = ιA n := by simp [ι, show n ≠ a₁.next by omega, show ¬ n < f1Out.1.next by omega]
        rw [hιn]
        rcases isoA.nodeCov n tg hn hGeF with ⟨hM, h1, h2⟩ | ⟨ce, hce, j, hj1, hj2, hM, hE⟩
        · exact .inl ⟨hM, by omega, h2⟩
        · exact .inr ⟨ce, List.mem_of_mem_drop hce, j, hj1, hj2, hM, hE⟩
    · -- nodeSurjM
      intro m tg hm hge
      change (m, tg) ∈ g2Out.1.nodes at hm
      rcases hG2Bnd.2.2 _ hm with hInF | hGeF
      · by_cases hm0 : m = a₂.next
        · subst hm0
          have hTag : tg = .lapp := by
            rcases hF2Bnd.2.2 _ hInF with hInA | hGeA
            · rcases List.mem_cons.mp hInA with hEq | hOld
              · exact (Prod.mk.inj hEq).2
              · have := hb₂ _ hOld; omega
            · change a₂.next + 1 ≤ a₂.next at hGeA; omega
          subst hTag
          exact ⟨a₁.next, hG1Ext.nodes (hF1Ext.nodes List.mem_cons_self), Nat.le_refl _,
            Nat.lt_of_lt_of_le hA1LtF1 hG1Bnd.2.1, by simp [ι]⟩
        · obtain ⟨n, hnF, hn1, hn2, hEq⟩ := isoF.nodeSurjM m tg hInF (by change a₂.next + 1 ≤ m; omega)
          have hn2' : n < f1Out.1.next := hn2
          exact ⟨n, hG1Ext.nodes hnF, by change a₁.next + 1 ≤ n at hn1; omega, Nat.lt_of_lt_of_le hn2 hG1Bnd.2.1,
            by simp [ι, show n ≠ a₁.next by change a₁.next + 1 ≤ n at hn1; omega, hn2', hEq]⟩
      · obtain ⟨n, hnA, hn1, hn2, hEq⟩ := isoA.nodeSurjM m tg hm hGeF
        exact ⟨n, hnA, by omega, hn2, by simp [ι, show n ≠ a₁.next by omega, show ¬ n < f1Out.1.next by omega, hEq]⟩
    · -- nodeSurjN
      intro ce hce j tg hj hMemN
      rw [hSplitC, List.mem_append] at hce
      rcases hce with hF | hA
      · obtain ⟨n, hnF, hn1, hn2, hEq⟩ := isoF.nodeSurjN ce hF j tg hj hMemN
        have hn2' : n < f1Out.1.next := hn2
        exact ⟨n, hG1Ext.nodes hnF, by change a₁.next + 1 ≤ n at hn1; omega, Nat.lt_of_lt_of_le hn2 hG1Bnd.2.1,
          by simp [ι, show n ≠ a₁.next by change a₁.next + 1 ≤ n at hn1; omega, hn2', hEq]⟩
      · obtain ⟨n, hnA, hn1, hn2, hEq⟩ := isoA.nodeSurjN ce hA j tg hj hMemN
        exact ⟨n, hnA, by omega, hn2, by simp [ι, show n ≠ a₁.next by omega, show ¬ n < f1Out.1.next by omega, hEq]⟩
    · -- usesOuter
      intro i hi
      obtain ⟨_, _, _, _, _, _, _, hUsesF1⟩ :=
        emit_new_fragment allLAPP (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))
      obtain ⟨_, _, _, _, _, _, _, hUsesG1⟩ :=
        emit_new_fragment allLAPP (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d))
      change ((f1Out.2 ++ g1Out.2).filterMap (fun u => if u.1 = i then some u.2 else none)).map pullApp =
        (f2Out.2 ++ g2Out.2).filterMap (fun u => if u.1 = i then some u.2 else none)
      rw [List.filterMap_append, List.filterMap_append, List.map_append]
      congr 1
      · have hEq : (f1Out.2.filterMap (fun u => if u.1 = i then some u.2 else none)).map pullApp =
            (f1Out.2.filterMap (fun u => if u.1 = i then some u.2 else none)).map pullF := by
          apply List.map_congr_left; intro e he
          obtain ⟨⟨idx, ep⟩, hm, hEqU⟩ := List.mem_filterMap.mp he
          split at hEqU
          · cases hEqU; exact hPullAgreeF ep (hUsesF1 (idx, ep) hm)
          · cases hEqU
        exact hEq.trans (isoF.usesOuter i hi)
      · have hEq : (g1Out.2.filterMap (fun u => if u.1 = i then some u.2 else none)).map pullApp =
            (g1Out.2.filterMap (fun u => if u.1 = i then some u.2 else none)).map pullA := by
          apply List.map_congr_left; intro e he
          obtain ⟨⟨idx, ep⟩, hm, hEqU⟩ := List.mem_filterMap.mp he
          split at hEqU
          · cases hEqU; exact hPullAgreeA ep (hUsesG1 (idx, ep) hm)
          · cases hEqU
        exact hEq.trans (isoA.usesOuter i hi)
    · -- wireMono
      intro c₂ hMonoM hMonoN ws₁ hW₁ w hw
      obtain ⟨_, wsF1, _, hwsF1, _, _, hendsF1, _⟩ :=
        emit_new_fragment allLAPP (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))
      obtain ⟨_, wsG1, _, hwsG1, _, _, hendsG1, _⟩ :=
        emit_new_fragment allLAPP (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d))
      obtain ⟨_, wsF2, _, hwsF2, _, _, _, _⟩ := emit_new_fragment allLAPP (p ++ [.fn]) (.port a₂.next 2) a2' f
      obtain ⟨_, wsG2, _, hwsG2, _, _, _, _⟩ := emit_new_fragment allLAPP (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg
      have hW2Full : g2Out.1.wires = (wsG2 ++ wsF2 ++ [(sink₂, .port a₂.next 0)]) ++ a₂.wires := by
        rw [hwsG2, hwsF2]; simp [a2', Builder.cell, Builder.link, List.append_assoc]
      have hAllM := hMonoM _ hW2Full
      have hW1Full : g1Out.1.wires = (wsG1 ++ wsF1 ++ [(sink₁, .port a₁.next 0)]) ++ a₁.wires := by
        rw [hwsG1, hwsF1]; simp [a1', Builder.cell, Builder.link, List.append_assoc]
      have hWs1Eq : ws₁ = wsG1 ++ wsF1 ++ [(sink₁, .port a₁.next 0)] := List.append_cancel_right (hW₁.symm.trans hW1Full)
      subst hWs1Eq
      rcases List.mem_append.mp hw with hGF | hHead
      · rcases List.mem_append.mp hGF with hG | hF
        · have hMonoA2 : ∀ ws, g2Out.1.wires = ws ++ f2Out.1.wires → ∀ u ∈ ws, c₂ u.1 = c₂ u.2 := by
            intro ws hws u hu
            have hEq : ws = wsG2 := List.append_cancel_right (hws.symm.trans hwsG2)
            subst hEq; exact hAllM u (List.mem_append_left _ (List.mem_append_left _ hu))
          have hPA := isoA.wireMono c₂ hMonoA2 (fun ce hce => hMonoN ce (List.mem_of_mem_drop hce)) wsG1 hwsG1 w hG
          have hE := hendsG1 w hG
          change c₂ (pullApp w.1) = c₂ (pullApp w.2)
          rw [hPullAgreeA w.1 hE.1, hPullAgreeA w.2 hE.2]; exact hPA
        · have hMonoF2 : ∀ ws, f2Out.1.wires = ws ++ a2'.wires → ∀ u ∈ ws, c₂ u.1 = c₂ u.2 := by
            intro ws hws u hu
            have hEq : ws = wsF2 := List.append_cancel_right (hws.symm.trans hwsF2)
            subst hEq; exact hAllM u (List.mem_append_left _ (List.mem_append_right _ hu))
          have hPF := isoF.wireMono c₂ hMonoF2 (fun ce hce => hMonoN ce (List.mem_of_mem_take hce)) wsF1 hwsF1 w hF
          have hE := hendsF1 w hF
          change c₂ (pullApp w.1) = c₂ (pullApp w.2)
          rw [hPullAgreeF w.1 hE.1, hPullAgreeF w.2 hE.2]; exact hPF
      · obtain rfl := List.mem_singleton.mp hHead
        have hNe : Endpoint.port a₁.next 0 ≠ sink₁ := by intro h; rw [← h] at hs₁; change a₁.next < a₁.next at hs₁; omega
        change c₂ (pullApp sink₁) = c₂ (pullApp (.port a₁.next 0))
        simp only [pullApp, ↓reduceIte, hNe, renameEndpoint, ι]
        exact hAllM (sink₂, .port a₂.next 0) (List.mem_append_right _ List.mem_cons_self)
    · -- forkLookup
      intro n hge hn
      change (n, Tag.dupNeg) ∈ g1Out.1.nodes at hn
      rcases hG1Bnd.2.2 _ hn with hInF | hGeF
      · have hLtF : n < f1Out.1.next := hF1Bnd.1 _ hInF
        have hNe : n ≠ a₁.next := by
          intro h; subst h
          rcases hF1Bnd.2.2 _ hInF with hInA | hGeA
          · rcases List.mem_cons.mp hInA with hEq | hOld
            · cases hEq
            · have := hb₁ _ hOld; omega
          · change a₁.next + 1 ≤ a₁.next at hGeA; omega
        have hιn : ι n = ιF n := by simp [ι, hNe, hLtF]
        have hL1 : (Compiler.CompiledForks.lookup allLAPP n q sink₁ a₁ ((Term.app f arg).substitute (substAt N d))).bind
            SourceForkRequests.fromOrigin =
            ((Compiler.CompiledForks.lookup allLAPP n (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))).bind
              SourceForkRequests.fromOrigin).map (mapRequest (Branch.fn :: ·)) := by
          change ((if (n, Tag.dupNeg) ∈ f1Out.1.nodes then
            (Compiler.CompiledForks.lookup allLAPP n (q ++ [.fn]) (.port a₁.next 2) a1' (f.substitute (substAt N d))).map
              (fun o => { o with owner := .fn :: o.owner }) else _).bind SourceForkRequests.fromOrigin) = _
          rw [if_pos hInF, bind_fromOrigin_under]
        rcases isoF.forkLookup n (by change a₁.next + 1 ≤ n; omega) hInF with
          ⟨reqF, hLF1, hLF2, hDisjF⟩ | ⟨r, ce, prF, j, reqN, hCR, hPR, hj1, hjMem, hιEq, hLN, hLF1⟩
        · left
          have hInF2 : (ιF n, Tag.dupNeg) ∈ f2Out.1.nodes := by
            cases hc : Compiler.CompiledForks.lookup allLAPP (ιF n) (p ++ [.fn]) (.port a₂.next 2) a2' f with
            | none => rw [hc] at hLF2; cases hLF2
            | some oF2 =>
              exact (compiledForks_lookup_in_new allLAPP (ιF n) (p ++ [.fn]) (.port a₂.next 2) a2' f
                (builderBelow_cell_link hb₂ .lapp _ _) hc).2.1
          have hL2 : (Compiler.CompiledForks.lookup allLAPP (ι n) p sink₂ a₂ (.app f arg)).bind
              SourceForkRequests.fromOrigin =
              ((Compiler.CompiledForks.lookup allLAPP (ιF n) (p ++ [.fn]) (.port a₂.next 2) a2' f).bind
                SourceForkRequests.fromOrigin).map (mapRequest (Branch.fn :: ·)) := by
            rw [hιn]
            change ((if (ιF n, Tag.dupNeg) ∈ f2Out.1.nodes then
              (Compiler.CompiledForks.lookup allLAPP (ιF n) (p ++ [.fn]) (.port a₂.next 2) a2' f).map
                (fun o => { o with owner := .fn :: o.owner }) else _).bind SourceForkRequests.fromOrigin) = _
            rw [if_pos hInF2, bind_fromOrigin_under]
          refine ⟨mapRequest (Branch.fn :: ·) reqF, by rw [hL1, hLF1]; rfl, by rw [hL2, hLF2]; rfl, ?_⟩
          intro u hu pr hpr rr hEq
          simp only [lexicalSites, List.mem_append, List.mem_map] at hpr
          simp only [mapRequest, List.mem_cons, List.mem_append, List.mem_map] at hu
          rcases hpr with ⟨pr', hpr', rfl⟩ | ⟨pr', _, rfl⟩
          · rcases hu with (h1 | h2 | ⟨x, hx, h3⟩) | ⟨x, hx, h4⟩
            · rw [h1] at hEq; exact hDisjF reqF.owner List.mem_cons_self pr' hpr' rr (List.cons.inj hEq).2
            · rw [h2] at hEq; exact hDisjF reqF.cut (List.mem_cons_of_mem _ List.mem_cons_self) pr' hpr' rr (List.cons.inj hEq).2
            · rw [← h3] at hEq; exact hDisjF x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) pr' hpr' rr (List.cons.inj hEq).2
            · rw [← h4] at hEq; exact hDisjF x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) pr' hpr' rr (List.cons.inj hEq).2
          · rcases hu with (h1 | h2 | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
            · rw [h1] at hEq; cases hEq
            · rw [h2] at hEq; cases hEq
            · rw [← h3] at hEq; cases hEq
            · rw [← h4] at hEq; cases hEq
        · right
          have hltR : r < sf.length := by
            obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hCR; rw [hLenF] at h; exact h
          have hCR' : copies[r]? = some ce := by rw [← List.getElem?_take_of_lt hltR]; exact hCR
          have hPR' : (lexicalSites d (.app f arg))[r]? = some (.fn :: prF) := by
            have hltL : r < ((lexicalSites d f).map (Branch.fn :: ·)).length := by rw [List.length_map, ← hSfLen]; exact hltR
            change ((lexicalSites d f).map (Branch.fn :: ·) ++ (lexicalSites d arg).map (Branch.arg :: ·))[r]? = _
            rw [List.getElem?_append_left hltL, List.getElem?_map, hPR]; rfl
          refine ⟨r, ce, .fn :: prF, j, reqN, hCR', hPR', hj1, hjMem, hιn.trans hιEq, hLN, ?_⟩
          rw [hL1, hLF1]; simp only [Option.map_some, Option.some.injEq]
          cases reqN; simp [mapRequest, List.map_map, Function.comp_def]
      · -- Inside arg!
        have hNotF1 : (n, Tag.dupNeg) ∉ f1Out.1.nodes := fun h => by
          have hlt : n < f1Out.1.next := hF1Bnd.1 _ h; omega
        have hιn : ι n = ιA n := by simp [ι, show n ≠ a₁.next by omega, show ¬ n < f1Out.1.next by omega]
        have hL1 : (Compiler.CompiledForks.lookup allLAPP n q sink₁ a₁ ((Term.app f arg).substitute (substAt N d))).bind
            SourceForkRequests.fromOrigin =
            ((Compiler.CompiledForks.lookup allLAPP n (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d))).bind
              SourceForkRequests.fromOrigin).map (mapRequest (Branch.arg :: ·)) := by
          change ((if (n, Tag.dupNeg) ∈ f1Out.1.nodes then _ else
            (Compiler.CompiledForks.lookup allLAPP n (q ++ [.arg]) (.port a₁.next 1) f1Out.1 (arg.substitute (substAt N d))).map
              (fun o => { o with owner := .arg :: o.owner })).bind SourceForkRequests.fromOrigin) = _
          rw [if_neg hNotF1, bind_fromOrigin_under]
        rcases isoA.forkLookup n hGeF hn with
          ⟨reqA, hLA1, hLA2, hDisjA⟩ | ⟨r, ce, prA, j, reqN, hCR, hPR, hj1, hjMem, hιEq, hLN, hLA1⟩
        · left
          have hNotF2 : (ιA n, Tag.dupNeg) ∉ f2Out.1.nodes := by
            cases hc : Compiler.CompiledForks.lookup allLAPP (ιA n) (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg with
            | none => rw [hc] at hLA2; cases hLA2
            | some oA2 =>
              exact (compiledForks_lookup_in_new allLAPP (ιA n) (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg hF2Bnd.1 hc).2.2
          have hL2 : (Compiler.CompiledForks.lookup allLAPP (ι n) p sink₂ a₂ (.app f arg)).bind
              SourceForkRequests.fromOrigin =
              ((Compiler.CompiledForks.lookup allLAPP (ιA n) (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg).bind
                SourceForkRequests.fromOrigin).map (mapRequest (Branch.arg :: ·)) := by
            rw [hιn]
            change ((if (ιA n, Tag.dupNeg) ∈ f2Out.1.nodes then _ else
              (Compiler.CompiledForks.lookup allLAPP (ιA n) (p ++ [.arg]) (.port a₂.next 1) f2Out.1 arg).map
                (fun o => { o with owner := .arg :: o.owner })).bind SourceForkRequests.fromOrigin) = _
            rw [if_neg hNotF2, bind_fromOrigin_under]
          refine ⟨mapRequest (Branch.arg :: ·) reqA, by rw [hL1, hLA1]; rfl, by rw [hL2, hLA2]; rfl, ?_⟩
          intro u hu pr hpr rr hEq
          simp only [lexicalSites, List.mem_append, List.mem_map] at hpr
          simp only [mapRequest, List.mem_cons, List.mem_append, List.mem_map] at hu
          rcases hpr with ⟨_, _, rfl⟩ | ⟨pr', hpr', rfl⟩
          · rcases hu with (h1 | h2 | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
            · rw [h1] at hEq; cases hEq
            · rw [h2] at hEq; cases hEq
            · rw [← h3] at hEq; cases hEq
            · rw [← h4] at hEq; cases hEq
          · rcases hu with (h1 | h2 | ⟨x, hx, h3⟩) | ⟨x, hx, h4⟩
            · rw [h1] at hEq; exact hDisjA reqA.owner List.mem_cons_self pr' hpr' rr (List.cons.inj hEq).2
            · rw [h2] at hEq; exact hDisjA reqA.cut (List.mem_cons_of_mem _ List.mem_cons_self) pr' hpr' rr (List.cons.inj hEq).2
            · rw [← h3] at hEq; exact hDisjA x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) pr' hpr' rr (List.cons.inj hEq).2
            · rw [← h4] at hEq; exact hDisjA x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) pr' hpr' rr (List.cons.inj hEq).2
        · right
          have hCR' : copies[sf.length + r]? = some ce := by
            simpa [copiesA, List.getElem?_drop] using hCR
          have hPR' : (lexicalSites d (.app f arg))[sf.length + r]? = some (.arg :: prA) := by
            have hgeL : ((lexicalSites d f).map (Branch.fn :: ·)).length ≤ sf.length + r := by
              rw [List.length_map, ← hSfLen]; exact Nat.le_add_right ..
            change ((lexicalSites d f).map (Branch.fn :: ·) ++ (lexicalSites d arg).map (Branch.arg :: ·))[sf.length + r]? = _
            rw [List.getElem?_append_right hgeL, List.length_map, ← hSfLen, Nat.add_sub_cancel_left,
              List.getElem?_map, hPR]; rfl
          refine ⟨sf.length + r, ce, .arg :: prA, j, reqN, hCR', hPR', hj1, hjMem, hιn.trans hιEq, hLN, ?_⟩
          rw [hL1, hLA1]; simp only [Option.map_some, Option.some.injEq]
          cases reqN; simp [mapRequest, List.map_map, Function.comp_def]

/-- Injective source-address map for `1`-occurrence head-β expansion `(λx. M) N → M[N/x]`:
    strips the unique occurrence prefix `p₀` into `.arg :: ·` and shifts all other addresses
    to `.fn :: .body :: ·`. -/
def linearAddrMap (p₀ : Source.Addr) (a : Source.Addr) : Source.Addr :=
  match dropPrefix? p₀ a with
  | some r => .arg :: r
  | none => .fn :: .body :: a

theorem linearAddrMap_injective (p₀ : Source.Addr) : Function.Injective (linearAddrMap p₀) := by
  intro a b hEq
  unfold linearAddrMap at hEq
  cases ha : dropPrefix? p₀ a <;> cases hb : dropPrefix? p₀ b <;> rw [ha, hb] at hEq
  · exact (List.cons.inj (List.cons.inj hEq).2).2
  · cases hEq
  · cases hEq
  · have htail := (List.cons.inj hEq).2
    rw [dropPrefix_eq_some_iff.mp ha, dropPrefix_eq_some_iff.mp hb, htail]

/-- **Linear (`1`-Occurrence) Head-β Trace Lifting (`linear_head_beta_trace_lift`)**:
    for ANY `M` (`M.Scoped 1`) with `(lexicalSites 0 M).length = 1` and ANY closed `N`,
    after the 2 forced head steps (`rotationEvent`, `betaEvent`), `afterBeta M N` is
    `CompareSimDesc`-isomorphic to `refInit allLAPP (M.instantiate N)` via `linearAddrMap p₀`!
    Therefore EVERY `FrontCopyFanHistory.compareRequests` trace on `M.instantiate N` (with arbitrary
    `COMM` and `ANN` steps!) lifts to `(.app (.lam M) N)` with exact `+ 2` steps, exact same `COMM`
    and `ANN` counts, and identical `graphOf`! -/
theorem linear_head_beta_trace_lift {M N : Term} (hM : M.Scoped 1) (hN : N.Closed)
    (hLin : (lexicalSites 0 M).length = 1)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP (M.instantiate N)) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (.app (.lam M) N)) z' ∧
      fs'.length = 2 + fs.length ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        fs.countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net := by
  obtain ⟨p₀, hp₀⟩ := List.length_eq_one_iff.mp hLin
  have cSrc : (FrozenHeadBeta.source M N).Closed := ⟨hM, hN⟩
  have cInst : (M.instantiate N).Closed := (Term.Beta.contract M N).scoped cSrc
  have hHead := (FrozenHeadBeta.trace FrontCopyFanHistory.compareRequests cSrc).1
  have hTwo := FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests cSrc
  let mOut := emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
  let bOut := bindTree mOut.1 (.port 2 1) (binderSinks mOut.2)
  let fullOut := emit allLAPP [.arg] (.port 1 1) bOut N
  have hPrefInv : BuilderBelow headBetaPrefix := by
    intro z hz; simp [headBetaPrefix] at hz; rcases hz with rfl | rfl | rfl <;> decide
  have hRootInv : BuilderBelow rootBuilder := by
    intro z hz; simp [rootBuilder] at hz; subst hz; decide
  have hMBnds := emit_bounds allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M hPrefInv
  have hSinksLen : (binderSinks mOut.2).length = 1 := by
    have h1 := Compiler.binder_locations M allLAPP [.fn, .body] (.port 2 2) headBetaPrefix
    have h2 := Compiler.location_paths M allLAPP [.fn, .body] (.port 2 2) headBetaPrefix 0
    have hl1 := congrArg List.length h1; have hl2 := congrArg List.length h2
    simp only [List.length_map] at hl1 hl2
    exact hl1.symm.trans (hl2.trans hLin)
  obtain ⟨e₀, he₀⟩ := List.length_eq_one_iff.mp hSinksLen
  have hBOutEq : bOut = mOut.1.link (.port 2 1) e₀ := by simp [bOut, bindTree, bindTreeAux, he₀]
  have hBNext : bOut.next = mOut.1.next := by rw [hBOutEq]; rfl
  have hBNodes : bOut.nodes = mOut.1.nodes := by rw [hBOutEq]; rfl
  have hBWires : bOut.wires = (.port 2 1, e₀) :: mOut.1.wires := by rw [hBOutEq]; rfl
  have hDeltaN : 1 ≤ bOut.next := by have := hMBnds.2.1; change 3 ≤ mOut.1.next at this; omega
  let deltaN := bOut.next - 1
  let ce0 : CopyEntry N := ⟨(· + deltaN), e₀⟩
  have hFiltEq : mOut.2.filterMap (fun u => if u.1 = 0 then some u.2 else none) = [e₀] := by
    have hEqBS : ∀ us : List (Nat × Endpoint), us.filterMap (fun u => if u.1 = 0 then some u.2 else none) = binderSinks us := by
      intro us; induction us with | nil => rfl | cons u us ih => cases u with | mk idx _ => cases idx <;> simp [binderSinks, ih]
    rw [hEqBS, he₀]
  have hCV : CopiesValid N headBetaPrefix.next mOut.1.next [ce0] := by
    refine ⟨fun ce hce i j _ _ _ _ hEq => ?_, fun ce hce i hi1 _ hIn => ?_, fun r1 r2 _ _ hne h1 h2 => ?_⟩
    · obtain rfl := List.mem_singleton.mp hce; exact Nat.add_right_cancel hEq
    · obtain rfl := List.mem_singleton.mp hce; have h2 := hIn.2; change i + deltaN < mOut.1.next at h2; omega
    · cases r1 <;> cases r2 <;> simp_all
  obtain ⟨ι, iso⟩ := emit_subst_iso M hN (d := 0) (q := []) (p := [.fn, .body])
    (sink₁ := .port 0 0) (sink₂ := .port 2 2) (a₁ := rootBuilder) (a₂ := headBetaPrefix)
    (copies := [ce0]) hM (Nat.le_refl 1) hRootInv hPrefInv (by change 0 < 1; omega) (by change 2 < 3; omega) hCV
    (by change [e₀] = mOut.2.filterMap (fun u => if u.1 = 0 then some u.2 else none); exact hFiltEq.symm)
  -- Relocate `N` into `bOut`
  let epArg : Endpoint → Endpoint := fun
    | .pin k => .pin k
    | .port 0 _ => .port 1 1
    | .port k s => .port (k + deltaN) s
  have renArg : Relocation rootBuilder bOut (· + deltaN) epArg :=
    ⟨fun k => by change 1 + k + deltaN = bOut.next + k; omega,
     fun k s => by change epArg (.port (1 + k) s) = .port (bOut.next + k) s; simp [epArg]; omega⟩
  have hEmitArg := Compiler.IdentityOperandEmission.emit_relocate renArg (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) N (.port 0 0)
  obtain ⟨kN, nsN, wsN, hnxN, hnyN, hxnN, hynN, hxwN, hywN, hidsN, hendsN⟩ := hEmitArg.1
  let nOut := (emit allLAPP [] (.port 0 0) rootBuilder N).1
  let instNet := compileRoot allLAPP (M.instantiate N)
  let instOut := (emit allLAPP [] (.port 0 0) rootBuilder (M.instantiate N)).1
  have wfInst := compileRoot_wellFormed allLAPP (M.instantiate N) cInst
  have wfAfter := reference_compiled_wellFormed cSrc hHead.steps
  have hInitNodes : (FrozenHeadBeta.initial M N).net.nodes = fullOut.1.nodes.reverse := rfl
  have hInitWires : (FrozenHeadBeta.initial M N).net.wires = fullOut.1.wires.reverse := rfl
  have hBaseEq : FrozenHeadBeta.base M N = fullOut.1.next := by
    have hAllLt : ∀ z ∈ (FrozenHeadBeta.initial M N).net.nodes, z.1 < fullOut.1.next := by
      intro z hz; rw [hInitNodes, List.mem_reverse] at hz
      have hFB := emit_bounds allLAPP [.arg] (.port 1 1) bOut N (by rw [hBNext, hBNodes]; exact hMBnds.1)
      exact hFB.1 z hz
    have hNextLe : FrozenHeadBeta.base M N ≤ fullOut.1.next := by
      have go : ∀ l : List (Nat × Tag), (∀ z ∈ l, z.1 < fullOut.1.next) → Net.nextId ⟨l, []⟩ ≤ fullOut.1.next := by
        intro l; induction l with
        | nil => intro _; exact Nat.zero_le _
        | cons x xs ih =>
          intro hall
          have h1 := hall x List.mem_cons_self
          have h2 := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          change max (x.1 + 1) (Net.nextId ⟨xs, []⟩) ≤ fullOut.1.next; omega
      exact go (FrozenHeadBeta.initial M N).net.nodes hAllLt
    have hGe : fullOut.1.next ≤ FrozenHeadBeta.base M N := by
      by_cases h0 : fullOut.1.next = 0
      · omega
      · have hLast : fullOut.1.next - 1 < fullOut.1.next := by omega
        have hMemLast : ∃ tg, (fullOut.1.next - 1, tg) ∈ fullOut.1.nodes := by
          by_cases h1 : fullOut.1.next - 1 < 3
          · have hExt1 := Compiler.CompiledForks.emit_extends allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
            have hExt2 := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N
            have : fullOut.1.next - 1 = 0 ∨ fullOut.1.next - 1 = 1 ∨ fullOut.1.next - 1 = 2 := by omega
            rcases this with h | h | h
            · exact ⟨.nfrcNeg, hExt2.nodes (by rw [hBNodes]; exact hExt1.nodes (by simp [headBetaPrefix, h]))⟩
            · exact ⟨.lapp, hExt2.nodes (by rw [hBNodes]; exact hExt1.nodes (by simp [headBetaPrefix, h]))⟩
            · exact ⟨.lam, hExt2.nodes (by rw [hBNodes]; exact hExt1.nodes (by simp [headBetaPrefix, h]))⟩
          · by_cases h2 : fullOut.1.next - 1 < mOut.1.next
            · obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M (fullOut.1.next - 1) (by change 3 ≤ _; omega) h2
              have hExt2 := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N
              exact ⟨tg, hExt2.nodes (by rw [hBNodes]; exact htg)⟩
            · exact emit_covers_range allLAPP [.arg] (.port 1 1) bOut N (fullOut.1.next - 1) (by omega) hLast
        obtain ⟨tg, htg⟩ := hMemLast
        have hLt := (FrozenHeadBeta.initial M N).net.lt_nextId_of_mem (List.mem_reverse.mpr htg)
        change fullOut.1.next - 1 < FrozenHeadBeta.base M N at hLt; omega
    omega
  -- Map `0 ↦ base M N + 1` and `m ≥ 1 ↦ ι m`
  let dst : Nat → Nat := fun m => if m = 0 then FrozenHeadBeta.base M N + 1 else ι m
  have hInstBnds := emit_bounds allLAPP [] (.port 0 0) rootBuilder (M.instantiate N) hRootInv
  have hAfterNode : ∀ n tg, (n, tg) ∈ (FrozenHeadBeta.afterBeta M N).net.nodes ↔
      (n = FrozenHeadBeta.base M N + 1 ∧ tg = .nfrcNeg) ∨
      (3 ≤ n ∧ (n, tg) ∈ (FrozenHeadBeta.initial M N).net.nodes) := by
    intro n tg
    have hBig : 2 < FrozenHeadBeta.base M N := by
      have hExt1 := Compiler.CompiledForks.emit_extends allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
      have hExt2 := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N
      have h2 : (2, Tag.lam) ∈ (FrozenHeadBeta.initial M N).net.nodes :=
        List.mem_reverse.mpr (hExt2.nodes (by rw [hBNodes]; exact hExt1.nodes (by simp [headBetaPrefix])))
      exact (FrozenHeadBeta.initial M N).net.lt_nextId_of_mem h2
    unfold FrozenHeadBeta.afterBeta; rw [FanExchangeGraph.contract_member]
    change ((_ ∧ n ≠ 2 ∧ n ≠ FrozenHeadBeta.base M N) ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    change ((n, tg) ∈ (FrozenHeadBeta.rotated M N).net.nodes ∧ _ ∧ _) ↔ _
    unfold FrozenHeadBeta.rotated; rw [FanExchangeGraph.contract_member]
    change (((_ ∧ n ≠ 1 ∧ n ≠ 0) ∨ ∃ j, (j, tg) ∈ [(0, Tag.app), (1, Tag.nfrcNeg)] ∧ n = FrozenHeadBeta.base M N + j) ∧ _ ∧ _) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨nd, h1, h0⟩ | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩), h2, hb⟩
      · exact .inr ⟨by omega, nd⟩
      · exact False.elim (hb rfl)
      · exact .inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨lo, nd⟩)
      · exact ⟨.inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩, by omega, by omega⟩
      · have hi := (FrozenHeadBeta.initial M N).net.lt_nextId_of_mem nd
        change n < FrozenHeadBeta.base M N at hi
        exact ⟨.inl ⟨nd, by omega, by omega⟩, by omega, by omega⟩
  have hDstRange : ∀ m tg, (m, tg) ∈ instNet.nodes → 1 ≤ m →
      3 ≤ ι m ∧ ι m < FrozenHeadBeta.base M N ∧ (ι m, tg) ∈ (FrozenHeadBeta.initial M N).net.nodes := by
    intro m tg hm hm1
    have hExtArg := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N
    rcases iso.nodeCov m tg (List.mem_reverse.mp hm) hm1 with ⟨hM2, h1, h2⟩ | ⟨ce, hce, j, hj1, hj2, hMN, hEq⟩
    · have hInInit : (ι m, tg) ∈ (FrozenHeadBeta.initial M N).net.nodes :=
        List.mem_reverse.mpr (hExtArg.nodes (by rw [hBNodes]; exact hM2))
      exact ⟨h1, (FrozenHeadBeta.initial M N).net.lt_nextId_of_mem hInInit, hInInit⟩
    · obtain rfl := List.mem_singleton.mp hce
      have hInNsN : (j, tg) ∈ nsN := by
        rw [hxnN, List.mem_append] at hMN
        exact hMN.resolve_right (by intro h; simp [rootBuilder] at h; omega)
      have hInFull : (j + deltaN, tg) ∈ fullOut.1.nodes := by
        rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(j, tg), hInNsN, rfl⟩)
      have hInInit : (ι m, tg) ∈ (FrozenHeadBeta.initial M N).net.nodes := by
        rw [hEq]; exact List.mem_reverse.mpr hInFull
      have h3 : 3 ≤ ι m := by rw [hEq]; change 3 ≤ j + deltaN; have := hMBnds.2.1; change 3 ≤ mOut.1.next at this; omega
      exact ⟨h3, (FrozenHeadBeta.initial M N).net.lt_nextId_of_mem hInInit, hInInit⟩
  have hDstInj : ∀ m₁ tg₁, (m₁, tg₁) ∈ instNet.nodes → ∀ m₂ tg₂, (m₂, tg₂) ∈ instNet.nodes →
      dst m₁ = dst m₂ → m₁ = m₂ := by
    intro m1 tg1 h1 m2 tg2 h2 hEq
    by_cases z1 : m1 = 0 <;> by_cases z2 : m2 = 0
    · exact z1.trans z2.symm
    · subst z1; simp only [dst, ↓reduceIte, z2] at hEq
      have := (hDstRange m2 tg2 h2 (Nat.pos_of_ne_zero z2)).2.1; omega
    · subst z2; simp only [dst, ↓reduceIte, z1] at hEq
      have := (hDstRange m1 tg1 h1 (Nat.pos_of_ne_zero z1)).2.1; omega
    · simp only [dst, z1, z2, ↓reduceIte] at hEq
      exact iso.inj m1 m2 (Nat.pos_of_ne_zero z1) (hInstBnds.1 _ (List.mem_reverse.mp h1))
        (Nat.pos_of_ne_zero z2) (hInstBnds.1 _ (List.mem_reverse.mp h2)) hEq
  let xs := instNet.nodes.map Prod.fst
  have hXsNodup : xs.Nodup := ReachableNodeIds.of_wellFormed wfInst
  have hDstNodup : (xs.map dst).Nodup := by
    have hInjOn : ∀ a ∈ xs, ∀ b ∈ xs, dst a = dst b → a = b := by
      intro a ha b hb hEq
      obtain ⟨⟨_, ta⟩, hma, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨_, tb⟩, hmb, rfl⟩ := List.mem_map.mp hb
      exact hDstInj _ ta hma _ tb hmb hEq
    have go : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, dst a = dst b → a = b) → (l.map dst).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact .nil
      | cons x l ih =>
        intro hnd hinj; obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        intro hm; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
        exact hx ((hinj y (.tail _ hy) x (.head _) hEq) ▸ hy)
    exact go xs hXsNodup hInjOn
  obtain ⟨φ, hφ⟩ := ResidualAllocation.extend_names xs id dst (by simpa using hXsNodup) hDstNodup
  have hφAt : ∀ m tg, (m, tg) ∈ instNet.nodes → φ.name m = dst m := fun m tg hm =>
    hφ m (List.mem_map.mpr ⟨(m, tg), hm, rfl⟩)
  have hInst0 : (0, Tag.nfrcNeg) ∈ instNet.nodes :=
    List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder (M.instantiate N)).nodes (by simp [rootBuilder]))
  have hφ0 : φ.name 0 = FrozenHeadBeta.base M N + 1 := hφAt 0 .nfrcNeg hInst0
  have hNodes : ∀ m tg, (m, tg) ∈ instNet.nodes ↔ (φ.name m, tg) ∈ (FrozenHeadBeta.afterBeta M N).net.nodes := by
    intro m tg; constructor
    · intro hm
      rw [hφAt m tg hm, hAfterNode]
      by_cases hm0 : m = 0
      · subst hm0
        have hTag := (FanNativeWires.Regular.of_wellFormed wfInst).tag_eq hm hInst0
        exact .inl ⟨rfl, hTag⟩
      · have hR := hDstRange m tg hm (Nat.pos_of_ne_zero hm0)
        exact .inr ⟨by simp [dst, hm0]; exact hR.1, by simp [dst, hm0]; exact hR.2.2⟩
    · intro hmA
      rw [hAfterNode] at hmA
      rcases hmA with ⟨hEqB, rfl⟩ | ⟨hGe3, hInInit⟩
      · have hm0 : m = 0 := φ.injective (hEqB.trans hφ0.symm); subst hm0; exact hInst0
      · rw [hInitNodes, List.mem_reverse, hynN, List.mem_append] at hInInit
        rcases hInInit with hArg | hInB
        · obtain ⟨⟨j, tg'⟩, hjNs, hEqJ⟩ := List.mem_map.mp hArg
          obtain ⟨hJ, htg⟩ := Prod.mk.inj hEqJ
          subst htg
          have hjPos : 1 ≤ j := (hidsN (j, tg') hjNs).1
          have hjMemN : (j, tg') ∈ nOut.nodes := by rw [hxnN, List.mem_append]; exact .inl hjNs
          obtain ⟨n, hnI, hn1, _, hιn⟩ := iso.nodeSurjN ce0 List.mem_cons_self j tg' hjPos hjMemN
          have hnNet : (n, tg') ∈ instNet.nodes := List.mem_reverse.mpr hnI
          have hφn : φ.name n = φ.name m := by
            rw [hφAt n tg' hnNet]; change 1 ≤ n at hn1
            simp only [dst, show n ≠ 0 by omega, ↓reduceIte, hιn, ce0]; exact hJ
          have hmn := φ.injective hφn; subst hmn; exact hnNet
        · rw [hBNodes] at hInB
          obtain ⟨n, hnI, hn1, _, hιn⟩ := iso.nodeSurjM (φ.name m) tg hInB hGe3
          have hnNet : (n, tg) ∈ instNet.nodes := List.mem_reverse.mpr hnI
          have hφn : φ.name n = φ.name m := by
            rw [hφAt n tg hnNet]; change 1 ≤ n at hn1
            simp only [dst, show n ≠ 0 by omega, ↓reduceIte, hιn]
          have hmn := φ.injective hφn; subst hmn; exact hnNet
  -- Wire preservation via `FrozenHeadWires.wire_iff` + `iso.wireMono`!
  have hWires : ∀ x y, instNet.HasWire x y →
      (FrozenHeadBeta.afterBeta M N).net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y) := by
    intro x y hxy
    apply (FrozenHeadWires.wire_iff cSrc ..).mpr
    refine ⟨fun h => no_loop (ends_unique wfInst) (renameEndpoint_inj φ h ▸ hxy), ?_⟩
    intro c arg hMonoInit
    let c₂ : Endpoint → Bool := FrozenHeadWires.pull (FrozenHeadBeta.base M N + 1) arg c
    have hMonoAll : ∀ w ∈ fullOut.1.wires, c₂ w.1 = c₂ w.2 := fun w hw =>
      hMonoInit w.1 w.2 (List.mem_reverse.mpr hw)
    have hE0Eq : c₂ e₀ = c₂ (.port 1 1) := by
      have hArgExt := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N
      have hW21 : (.port 2 1, e₀) ∈ fullOut.1.wires := hArgExt.wires (by rw [hBWires]; exact List.mem_cons_self)
      have hC := hMonoAll (.port 2 1, e₀) hW21
      have hEq12 : c₂ (.port 2 1) = c₂ (.port 1 1) := rfl
      exact hC.symm.trans hEq12
    have hMonoM : ∀ wsM, mOut.1.wires = wsM ++ headBetaPrefix.wires → ∀ w ∈ wsM, c₂ w.1 = c₂ w.2 := by
      intro wsM hwsM w hw
      have hArgExt := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N
      exact hMonoAll w (hArgExt.wires (by rw [hBWires]; exact List.mem_cons_of_mem _ (by rw [hwsM]; exact List.mem_append_left _ hw)))
    have hMonoN : ∀ ce ∈ [ce0], ∀ wsN', nOut.wires = wsN' ++ rootBuilder.wires →
        ∀ w ∈ wsN', c₂ (mapCopyEnd ce.emb ce.sink w.1) = c₂ (mapCopyEnd ce.emb ce.sink w.2) := by
      intro ce hce wsN' hwsN' w hw
      obtain rfl := List.mem_singleton.mp hce
      have hEqWs : wsN' = wsN := List.append_cancel_right (hwsN'.symm.trans hxwN)
      subst hEqWs
      have hMapIn : mapWire epArg w ∈ fullOut.1.wires := by
        rw [hywN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have hCW := hMonoAll _ hMapIn
      have hEndC : ∀ e, InFragment (.port 0 0) 1 nOut.next e → c₂ (mapCopyEnd ce0.emb ce0.sink e) = c₂ (epArg e) := by
        intro e he; rcases he with rfl | ⟨k, s, rfl, lo, _⟩
        · exact hE0Eq
        · simp [mapCopyEnd, epArg, ce0, show k ≠ 0 by omega]
      have hE := hendsN w hw
      rw [hEndC w.1 hE.1, hEndC w.2 hE.2]; exact hCW
    obtain ⟨_, wsI, _, hwsI, _, _, hendsI, _⟩ := emit_new_fragment allLAPP [] (.port 0 0) rootBuilder (M.instantiate N)
    have hPullInst : ∀ e, InFragment (.port 0 0) 1 instOut.next e →
        e ∈ FanNativeWires.ends instNet.wires →
        c (renameEndpoint φ.name e) =
          c₂ (if e = .port 0 0 then .port 2 2 else renameEndpoint ι e) := by
      intro e hFrag he
      rcases hFrag with rfl | ⟨m, s, rfl, hm1, _⟩
      · simp [renameEndpoint, hφ0, c₂, FrozenHeadWires.pull]
      · obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfInst).declared he
        have hm0 : m ≠ 0 := by omega
        have hR := hDstRange m tg hm hm1
        have hNe0 : Endpoint.port m s ≠ .port 0 0 := fun h => hm0 (Endpoint.port.inj h).1
        simp only [renameEndpoint, hφAt m tg hm, hNe0, ↓reduceIte, dst, hm0, c₂, FrozenHeadWires.pull,
          show ι m ≠ 0 by omega, show ι m ≠ 1 by omega, show ι m ≠ 2 by omega]
    have hWireIn : ∀ u v, (u, v) ∈ instNet.wires → c (renameEndpoint φ.name u) = c (renameEndpoint φ.name v) := by
      intro u v huv
      have hMem : (u, v) ∈ instOut.wires := List.mem_reverse.mp huv
      rw [hwsI, List.mem_append] at hMem
      rcases hMem with hNew | hRoot
      · have hE := hendsI (u, v) hNew
        rw [hPullInst u hE.1 (FanNativeWires.end_of_wire (.inl huv)),
            hPullInst v hE.2 (FanNativeWires.end_of_wire (.inr huv))]
        exact iso.wireMono c₂ hMonoM hMonoN wsI hwsI (u, v) hNew
      · simp only [rootBuilder, List.mem_singleton, Prod.mk.injEq] at hRoot
        obtain ⟨rfl, rfl⟩ := hRoot
        have hPinW : (.pin 0, .port 0 1) ∈ fullOut.1.wires :=
          (Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut N).wires
            (by rw [hBWires]; exact List.mem_cons_of_mem _ ((Compiler.CompiledForks.emit_extends allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M).wires (by simp [headBetaPrefix])))
        have hCP := hMonoAll (.pin 0, .port 0 1) hPinW
        simpa [c₂, FrozenHeadWires.pull, renameEndpoint, hφ0] using hCP
    exact hxy.elim (fun w => hWireIn x y w) (fun w => (hWireIn y x w).symm)
  -- Request correspondence via `iso.forkLookup` + `linearAddrMap p₀`!
  have hBaseI := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cInst (k := 0) .nil
  have hBaseA := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cSrc hHead.steps
  have hSim : CompareSimDesc (M.instantiate N) (.app (.lam M) N) (fun _ => True)
      (mapDescriptor (linearAddrMap p₀)) (refInit allLAPP (M.instantiate N)) (FrozenHeadBeta.afterBeta M N) φ := by
    refine ⟨wfInst, wfAfter, hNodes, hWires, hBaseI, hBaseA, fun _ _ _ _ _ _ => trivial, ?_⟩
    intro m tg hm hfan
    rcases hfan with rfl | rfl
    · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP (M.instantiate N) m hm)
    · have hm0 : m ≠ 0 := by rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wfInst).tag_eq hm hInst0
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hR := hDstRange m .dupNeg hm hm1
      have hφm : φ.name m = ι m := by rw [hφAt m .dupNeg hm]; simp [dst, hm0]
      have hInRot : (ι m, Tag.dupNeg) ∈ (FrozenHeadBeta.rotated M N).net.nodes :=
        contract_retains_node hR.2.2 (by omega) (by omega)
      have hPres2 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) N))
        hTwo.2 hInRot (by change ι m ≠ 2; omega) (by change ι m ≠ FrozenHeadBeta.base M N; omega)
      have hPres1 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) N))
        hTwo.1 hR.2.2 (by change ι m ≠ 1; omega) (by change ι m ≠ 0; omega)
      rw [hφm]
      unfold FrontCopyFanHistory.requestAt
      rw [hBaseA, hBaseI]
      change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam M) N))
        (FrozenHeadBeta.afterBeta M N).past (ι m) = _
      rw [hPres2, hPres1]
      simp only [FrontCopyFanHistory.history, FrozenHeadBeta.initial, refInit]
      -- Now match `SourceForkRequests.lookup allLAPP (.app (.lam M) N) (ι m)` with `mapRequest (linearAddrMap p₀)`!
      suffices hLk : SourceForkRequests.lookup allLAPP (.app (.lam M) N) (ι m) =
          (SourceForkRequests.lookup allLAPP (M.instantiate N) m).map (mapRequest (linearAddrMap p₀)) by
        rw [hLk]; cases SourceForkRequests.lookup allLAPP (M.instantiate N) m <;> rfl
      rcases iso.forkLookup m hm1 (List.mem_reverse.mp hm) with
        ⟨req, hLInst, hLM, hDisj⟩ | ⟨r, ce, pr, j, reqN, hCR, hPR, hj1, hjMem, hιEq, hLN, hLInst⟩
      · -- Fork inside M!
        have hInM : (ι m, Tag.dupNeg) ∈ mOut.1.nodes := by
          cases hc : Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M with
          | none => rw [hc] at hLM; cases hLM
          | some oM =>
            exact (compiledForks_lookup_in_new allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M hPrefInv hc).2.1
        have hInB : (ι m, Tag.dupNeg) ∈ bOut.nodes := by rw [hBNodes]; exact hInM
        have hNotAlloc : (ι m, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated mOut.1 bOut := by
          rw [hBOutEq]; simp [Compiler.BinderUsePartition.allocated, Builder.link]
        have hLookSrc : SourceForkRequests.lookup allLAPP (.app (.lam M) N) (ι m) =
            some (mapRequest (fun a => .fn :: .body :: a) req) := by
          unfold SourceForkRequests.lookup Compiler.CompiledForks.rootLookup
          change ((if (ι m, Tag.dupNeg) ∈ bOut.nodes then
            (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn] (.port 1 2)
              ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).map
              (fun o => { o with owner := .fn :: o.owner }) else _).bind SourceForkRequests.fromOrigin) = _
          rw [if_pos hInB, bind_fromOrigin_under]
          have hStepLam : (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn] (.port 1 2)
              ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).bind SourceForkRequests.fromOrigin =
              ((Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M).bind
                SourceForkRequests.fromOrigin).map (mapRequest (Branch.body :: ·)) := by
            change ((if (ι m, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated mOut.1 bOut then _ else
              (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M).map
                (fun o => { o with owner := .body :: o.owner })).bind SourceForkRequests.fromOrigin) = _
            rw [if_neg hNotAlloc, bind_fromOrigin_under]
          rw [hStepLam, hLM]; simp only [Option.map_some, Option.some.injEq]
          cases req; simp [mapRequest, List.map_map, Function.comp_def]
        have hLookI : SourceForkRequests.lookup allLAPP (M.instantiate N) m = some req := hLInst
        rw [hLookSrc, hLookI]; simp only [Option.map_some, Option.some.injEq]
        have hMapEq : ∀ u ∈ req.owner :: req.cut :: req.left ++ req.right,
            linearAddrMap p₀ u = .fn :: .body :: u := by
          intro u hu
          have hNoPre : dropPrefix? p₀ u = none := by
            cases hd : dropPrefix? p₀ u with
            | none => rfl
            | some rr =>
              exact False.elim (hDisj u hu p₀ (by rw [hp₀]; exact List.mem_cons_self) rr (dropPrefix_eq_some_iff.mp hd))
          simp [linearAddrMap, hNoPre]
        cases req with
        | mk own cut lt rt =>
          simp only [mapRequest, SourceForkRequests.Request.mk.injEq]
          refine ⟨(hMapEq own List.mem_cons_self).symm,
            (hMapEq cut (List.mem_cons_of_mem _ List.mem_cons_self)).symm, ?_, ?_⟩
          · apply List.map_congr_left; intro u hu
            exact (hMapEq u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hu)))).symm
          · apply List.map_congr_left; intro u hu
            exact (hMapEq u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu)))).symm
      · -- Fork inside N!
        cases r with
        | succ _ => simp at hCR
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hCR
          subst hCR
          have hprEq : pr = p₀ := by rw [hp₀] at hPR; simpa using hPR.symm
          subst hprEq
          have hNotB : (j + deltaN, Tag.dupNeg) ∉ bOut.nodes := by
            intro h; rw [hBNodes] at h; have hLt := hMBnds.1 _ h; change j + deltaN < mOut.1.next at hLt; omega
          have hNotA : (j, Tag.dupNeg) ∉ rootBuilder.nodes := by intro h; simp [rootBuilder] at h
          have hRel0 : Fragments rootBuilder bOut (· + deltaN) epArg (.port 0 0) rootBuilder bOut :=
            ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
          have hLookArg := lookup_relocate_fromOrigin_general renArg N j (A := allLAPP) (B := allLAPP)
            (p := []) (q := [.arg]) (fun _ => rfl) hRel0 (.inl rfl) (by change bOut.next = 1 + deltaN; omega) hNotA hNotB
          have hLookSrc : SourceForkRequests.lookup allLAPP (.app (.lam M) N) (ι m) =
              some (mapRequest (Branch.arg :: ·) reqN) := by
            rw [hιEq]; change SourceForkRequests.lookup allLAPP (.app (.lam M) N) (j + deltaN) = _
            unfold SourceForkRequests.lookup Compiler.CompiledForks.rootLookup
            change ((if (j + deltaN, Tag.dupNeg) ∈ bOut.nodes then _ else
              (Compiler.CompiledForks.lookup allLAPP (j + deltaN) [.arg] (epArg (.port 0 0)) bOut N).map
                (fun o => { o with owner := .arg :: o.owner })).bind SourceForkRequests.fromOrigin) = _
            rw [if_neg hNotB, bind_fromOrigin_under, hLookArg, hLN]; rfl
          have hLookI : SourceForkRequests.lookup allLAPP (M.instantiate N) m =
              some (mapRequest (fun u => pr ++ u) reqN) := hLInst
          rw [hLookSrc, hLookI]; simp only [Option.map_some, Option.some.injEq]
          cases reqN; simp [mapRequest, List.map_map, Function.comp_def, linearAddrMap, dropPrefix_append]
  obtain ⟨gs, z', _, trTail, hActsTail, _, hGr⟩ := hSim.trace (addrMapHom (linearAddrMap_injective p₀)) tr
  have hLenTail : gs.length = fs.length := by simpa using congrArg List.length hActsTail
  have hTailCount : ∀ p : Action → Bool, gs.countP (fun f => p f.action) = fs.countP (fun f => p f.action) := by
    intro p; have h := congrArg (List.countP p) hActsTail; simpa [List.countP_map] using h
  refine ⟨[FrozenHeadBeta.rotationEvent M N, FrozenHeadBeta.betaEvent M N] ++ gs, z',
    hHead.append trTail, by simp [hLenTail]; omega, ?_, ?_, hGr⟩
  · rw [List.countP_append]; change 0 + gs.countP _ = _; rw [Nat.zero_add]
    exact hTailCount (fun a => a.pairing == some false)
  · rw [List.countP_append]; change 0 + gs.countP _ = _; rw [Nat.zero_add]
    exact hTailCount (fun a => a.pairing == some true)

/-- **Linear (`1`-Occurrence) Head-β Inverse Expansion (`linear_head_beta_expansion_o4`)**:
    for ANY `M` (`M.Scoped 1`) with `(lexicalSites 0 M).length = 1` and ANY closed `N`,
    if `M.instantiate N` satisfies `O4Cert (M.instantiate N) v`, then `(.app (.lam M) N)`
    AUTOMATICALLY satisfies `O4Cert` with the exact same normal form `v`! -/
theorem linear_head_beta_expansion_o4 {M N v : Term} (hM : M.Scoped 1) (hN : N.Closed)
    (hLin : (lexicalSites 0 M).length = 1) (hO4 : O4Cert (M.instantiate N) v) :
    O4Cert (.app (.lam M) N) v :=
  O4Cert.of_trace_lift ⟨hM, hN⟩ (.step (.contract M N) (.refl _)) hO4 (fun tr => by
    obtain ⟨fs', z', tr', _, _, _, hGr⟩ := linear_head_beta_trace_lift hM hN hLin tr
    exact ⟨fs', z', tr', hGr⟩)

/-- Strong (`FanFree`) version of `linear_head_beta_expansion_o4`. -/
theorem linear_head_beta_expansion_o4_strong {M N v : Term} (hM : M.Scoped 1) (hN : N.Closed)
    (hLin : (lexicalSites 0 M).length = 1) (hO4 : O4StrongCert (M.instantiate N) v) :
    O4StrongCert (.app (.lam M) N) v :=
  O4StrongCert.of_trace_lift ⟨hM, hN⟩ (.step (.contract M N) (.refl _)) hO4 (fun tr => by
    obtain ⟨fs', z', tr', _, _, _, hGr⟩ := linear_head_beta_trace_lift hM hN hLin tr
    exact ⟨fs', z', tr', hGr⟩)

/-- **Affine (`≤ 1`-Occurrence: Erasing OR Linear) Head-β Inverse Expansion (`affine_head_beta_expansion_o4`)**:
    for ANY `M` (`M.Scoped 1`) with `(lexicalSites 0 M).length ≤ 1` (`0` or `1` occurrence of `x`)
    and ANY closed `N` (even diverging `Ω` when `0` occurrences!), if `M.instantiate N` satisfies
    `O4Cert`, then `(.app (.lam M) N)` AUTOMATICALLY satisfies `O4Cert` with the exact same normal form `v`! -/
theorem affine_head_beta_expansion_o4 {M N v : Term} (hM : M.Scoped 1) (hN : N.Closed)
    (hAff : (lexicalSites 0 M).length ≤ 1) (hO4 : O4Cert (M.instantiate N) v) :
    O4Cert (.app (.lam M) N) v := by
  by_cases h0 : (lexicalSites 0 M).length = 0
  · have hMc : M.Closed := scoped_pred_of_no_uses hM (List.length_eq_zero_iff.mp h0)
    have hInst : M.instantiate N = M := substitute_eq_self_of_scoped hMc (fun _ h => False.elim (Nat.not_lt_zero _ h))
    rw [hInst] at hO4
    exact erasing_head_beta_expansion_o4 hMc hN hO4
  · exact linear_head_beta_expansion_o4 hM hN (by omega) hO4

/-- Strong (`FanFree`) version of `affine_head_beta_expansion_o4`. -/
theorem affine_head_beta_expansion_o4_strong {M N v : Term} (hM : M.Scoped 1) (hN : N.Closed)
    (hAff : (lexicalSites 0 M).length ≤ 1) (hO4 : O4StrongCert (M.instantiate N) v) :
    O4StrongCert (.app (.lam M) N) v := by
  by_cases h0 : (lexicalSites 0 M).length = 0
  · have hMc : M.Closed := scoped_pred_of_no_uses hM (List.length_eq_zero_iff.mp h0)
    have hInst : M.instantiate N = M := substitute_eq_self_of_scoped hMc (fun _ h => False.elim (Nat.not_lt_zero _ h))
    rw [hInst] at hO4
    exact erasing_head_beta_expansion_o4_strong hMc hN hO4
  · exact linear_head_beta_expansion_o4_strong hM hN (by omega) hO4

/-! ## Section 4: Head-Duplicating Inverse-β Expansion (`idTerm`, `kTerm`, `church 2`) & Multi-Step Iteration (`O4`) -/

/-! ### Section 4A: Ambient Contraction Primitives, 1-Fork Copy Gadgets & Binder-Tree Duplication -/

private theorem end_of_hasWire {g : Net Tag} {x y : Endpoint} (h : g.HasWire x y) :
    x ∈ FanNativeWires.ends g.wires :=
  h.elim (fun w => FanNativeWires.end_of_wire (.inl w)) (fun w => FanNativeWires.end_of_wire (.inr w))

private theorem wire_retain {g rhs : Net Tag} {i j : Nat} {a b : Tag} {x y : Endpoint}
    (edge : g.HasWire x y) (hx : x.away i j) (hy : y.away i j) :
    (contract nativeSignature g i j a b rhs).HasWire x y :=
  edge.elim (fun e => Or.inl (contract_retains_wire e hx hy))
    (fun e => Or.inr (contract_retains_wire e hy hx))

private theorem wire_plug {g rhs : Net Tag} {i j k n s : Nat} {a b : Tag} {e v : Endpoint}
    (wf : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    (wire : g.HasWire e v) (he : oldEnd i j (nativeSignature.aux a).length e = some (.outer e))
    (hv : oldEnd i j (nativeSignature.aux a).length v = some (.socket k))
    (p : (.pin k, .port n s) ∈ rhs.wires) (ne : e ≠ .port (g.nextId + n) s) :
    (contract nativeSignature g i j a b rhs).HasWire e (.port (g.nextId + n) s) := by
  apply (ContractWirePath.hasWire_iff wf live typed ..).mpr
  refine ⟨ne, ?_⟩
  have frame {u w : Endpoint} {x y : ContractWire.Joint} (edge : (u, w) ∈ g.wires)
      (hx : oldEnd i j (nativeSignature.aux a).length u = some x)
      (hy : oldEnd i j (nativeSignature.aux a).length w = some y) :
      ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g i j a rhs) x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u, w), edge, by simp [ContractWire.both, hx, hy]⟩))
  have old := wire.elim (fun m => frame m he hv) (fun m => (frame m hv he).symm)
  exact old.trans (.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u, w) =>
    (ContractWire.newEnd g.nextId u, ContractWire.newEnd g.nextId w)) p)))

private theorem wire_splice {g rhs : Net Tag} {i j k₁ k₂ : Nat} {a b : Tag} {e₁ e₂ v₁ v₂ : Endpoint}
    (wf : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    (w1 : g.HasWire e₁ v₁) (w2 : g.HasWire e₂ v₂)
    (he1 : oldEnd i j (nativeSignature.aux a).length e₁ = some (.outer e₁))
    (he2 : oldEnd i j (nativeSignature.aux a).length e₂ = some (.outer e₂))
    (hv1 : oldEnd i j (nativeSignature.aux a).length v₁ = some (.socket k₁))
    (hv2 : oldEnd i j (nativeSignature.aux a).length v₂ = some (.socket k₂))
    (p : (.pin k₁, .pin k₂) ∈ rhs.wires) (ne : e₁ ≠ e₂) :
    (contract nativeSignature g i j a b rhs).HasWire e₁ e₂ := by
  apply (ContractWirePath.hasWire_iff wf live typed ..).mpr
  refine ⟨ne, ?_⟩
  have frame {u w : Endpoint} {x y : ContractWire.Joint} (edge : (u, w) ∈ g.wires)
      (hx : oldEnd i j (nativeSignature.aux a).length u = some x)
      (hy : oldEnd i j (nativeSignature.aux a).length w = some y) :
      ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g i j a rhs) x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u, w), edge, by simp [ContractWire.both, hx, hy]⟩))
  have p1 := w1.elim (fun m => frame m he1 hv1) (fun m => (frame m hv1 he1).symm)
  have p2 := w2.elim (fun m => (frame m he2 hv2).symm) (fun m => frame m hv2 he2)
  have mid : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g i j a rhs) (.socket k₁) (.socket k₂) :=
    .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u, w) =>
      (ContractWire.newEnd g.nextId u, ContractWire.newEnd g.nextId w)) p))
  exact (p1.trans mid).trans p2

private theorem wire_fresh {g rhs : Net Tag} {i j n₁ s₁ n₂ s₂ : Nat} {a b : Tag}
    (wf : g.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    (p : (.port n₁ s₁, .port n₂ s₂) ∈ rhs.wires) (ne : n₁ ≠ n₂ ∨ s₁ ≠ s₂) :
    (contract nativeSignature g i j a b rhs).HasWire (.port (g.nextId + n₁) s₁) (.port (g.nextId + n₂) s₂) := by
  apply (ContractWirePath.hasWire_iff wf live typed ..).mpr
  refine ⟨fun h => by obtain ⟨h1, h2⟩ := Endpoint.port.inj h; omega, ?_⟩
  exact .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u, w) =>
    (ContractWire.newEnd g.nextId u, ContractWire.newEnd g.nextId w)) p))

private theorem oldEnd_outer_of_away {i j k : Nat} {e : Endpoint} (ha : e.away i j) :
    oldEnd i j k e = some (.outer e) := by
  cases e with
  | pin _ => rfl
  | port n s =>
    simp only [Endpoint.away] at ha
    simp [oldEnd, ha.1, ha.2]

private theorem end_ne_fresh {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {e : Endpoint} {n s : Nat} (he : e ∈ FanNativeWires.ends g.wires) :
    e ≠ .port (g.nextId + n) s := by
  cases e with
  | pin _ => intro h; cases h
  | port m sl =>
    obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf).declared he
    have hlt := g.lt_nextId_of_mem hm
    intro h; have := (Endpoint.port.inj h).1; omega

private theorem nextId_le_contract {g rhs : Net Tag} {i j : Nat} {a b : Tag}
    (hNonEmpty : ∃ k tg, (k, tg) ∈ rhs.nodes) :
    g.nextId ≤ (contract nativeSignature g i j a b rhs).nextId := by
  obtain ⟨k, tg, hk⟩ := hNonEmpty
  have hmem : (g.nextId + k, tg) ∈ (contract nativeSignature g i j a b rhs).nodes :=
    (FanExchangeGraph.contract_member ..).mpr (.inr ⟨k, hk, rfl⟩)
  have hlt := (contract nativeSignature g i j a b rhs).lt_nextId_of_mem hmem
  omega

private theorem contract_nextId_le_of_rhs_empty {g : Net Tag} {i j : Nat} {a b : Tag} {ws : List Wire} :
    (contract nativeSignature g i j a b ⟨[], ws⟩).nextId ≤ g.nextId := by
  have hAll : ∀ z ∈ (contract nativeSignature g i j a b ⟨[], ws⟩).nodes, z.1 < g.nextId := by
    intro ⟨n, tg⟩ hz
    rw [FanExchangeGraph.contract_member] at hz
    rcases hz with ⟨hm, _, _⟩ | ⟨_, hNil, _⟩
    · exact g.lt_nextId_of_mem hm
    · cases hNil
  have go : ∀ l : List (Nat × Tag), (∀ z ∈ l, z.1 < g.nextId) → Net.nextId ⟨l, []⟩ ≤ g.nextId := by
    intro l; induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons x xs ih =>
      intro hall
      have h1 := hall x List.mem_cons_self
      have h2 := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      change max (x.1 + 1) (Net.nextId ⟨xs, []⟩) ≤ g.nextId; omega
  exact go _ hAll

private theorem requestAt_advance_step {t : Term} (ct : t.Closed)
    {fs : List Frame} {st st' : RefState} {ev : Frame}
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) st)
    (hStep : RefFire FrontCopyFanHistory.compareRequests st ev st') (n : Nat) :
    FrontCopyFanHistory.requestAt st' n =
      FrontCopyFanHistory.advance (FrontCopyFanHistory.requestAt st) ev n := by
  have hB1 := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct hReach.steps
  have hB2 := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (hReach.append (.cons hStep .nil)).steps
  cases hStep with
  | fire live rule =>
    unfold FrontCopyFanHistory.requestAt
    rw [hB2, hB1]
    rfl

private theorem requestAt_step_old {t : Term} (ct : t.Closed)
    {fs : List Frame} {st st' : RefState} {ev : Frame}
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) st)
    (hStep : RefFire FrontCopyFanHistory.compareRequests st ev st') {n : Nat}
    (hlt : n < ev.before.nextId) (hp : n ≠ ev.positiveId) (hn : n ≠ ev.negativeId) :
    FrontCopyFanHistory.requestAt st' n = FrontCopyFanHistory.requestAt st n := by
  rw [requestAt_advance_step ct hReach hStep]
  simp [FrontCopyFanHistory.advance, hlt, hp, hn]

private theorem actionOf_pairing_nonfan {a b : Tag} (h : ¬ (a = .dupPos ∧ b = .dupNeg)) (bit : Bool) :
    (actionOf a b bit).pairing = none := by
  cases a <;> cases b <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

private theorem requestAt_step_spread_neg {t : Term} (ct : t.Closed)
    {fs : List Frame} {st st' : RefState} {i j slot : Nat} {a : Tag}
    (hNe : a ≠ .dupPos)
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) st)
    (hStep : RefFire FrontCopyFanHistory.compareRequests st
      (frameOf FrontCopyFanHistory.compareRequests st i j a .dupNeg) st') :
    FrontCopyFanHistory.requestAt st' (st.net.nextId + slot) =
      (FrontCopyFanHistory.requestAt st j).map ResidualRequests.Descriptor.asFront := by
  rw [requestAt_advance_step ct hReach hStep]
  have hNotLt : ¬ (st.net.nextId + slot < st.net.nextId) := by omega
  have hPair : (actionOf a .dupNeg (FrontCopyFanHistory.compareRequests st i j)).pairing = none :=
    actionOf_pairing_nonfan (fun h => hNe h.1) _
  have hPos : (actionOf a .dupNeg (FrontCopyFanHistory.compareRequests st i j)).positive = a := rfl
  have hNeg : (actionOf a .dupNeg (FrontCopyFanHistory.compareRequests st i j)).negative = .dupNeg := rfl
  simp [FrontCopyFanHistory.advance, frameOf, hNotLt, hPair, hPos, hNeg, hNe]

private theorem requestAt_step_comm {t : Term} (ct : t.Closed)
    {fs : List Frame} {st st' : RefState} {i j slot : Nat} {dp dn : ResidualRequests.Descriptor}
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) st)
    (hCmp : FrontCopyFanHistory.compareRequests st i j = false)
    (hStep : RefFire FrontCopyFanHistory.compareRequests st
      (frameOf FrontCopyFanHistory.compareRequests st i j .dupPos .dupNeg) st')
    (hp : FrontCopyFanHistory.requestAt st i = some dp)
    (hn : FrontCopyFanHistory.requestAt st j = some dn) :
    FrontCopyFanHistory.requestAt st' (st.net.nextId + slot) = FrontCopyFanHistory.born dp dn slot := by
  rw [requestAt_advance_step ct hReach hStep]
  have hNotLt : ¬ (st.net.nextId + slot < st.net.nextId) := by omega
  have hSub : st.net.nextId + slot - st.net.nextId = slot := Nat.add_sub_cancel_left ..
  simp [FrontCopyFanHistory.advance, frameOf, actionOf, hCmp, hNotLt, hSub, hp, hn]

private theorem oldEnd_neg_socket {i j k s : Nat} (hji : j ≠ i) :
    oldEnd i j k (.port j (s + 1)) = some (.socket (k + s)) := by
  simp [oldEnd, hji]

private theorem oldEnd_pos_socket {i j k s : Nat} :
    oldEnd i j k (.port i (s + 1)) = some (.socket s) := by
  simp [oldEnd]

/-- The three combinator operand shapes for duplicating head-β expansion (`O4`). -/
inductive DupCombinator where
  | id
  | k
  | church2
  deriving DecidableEq, Repr

def DupCombinator.term : DupCombinator → Term
  | .id => idTerm
  | .k => kTerm
  | .church2 => church 2

theorem DupCombinator.closed (C : DupCombinator) : C.term.Closed := by
  cases C with
  | id => exact idTerm_closed
  | k => exact kTerm_closed
  | church2 => exact church_closed 2

def DupCombinator.size : DupCombinator → Nat
  | .id => 1
  | .k => 3
  | .church2 => 5

def DupCombinator.tagAt : DupCombinator → Nat → Tag
  | .id, _ => .lam
  | .k, 1 => .lam
  | .k, 2 => .lam
  | .k, _ => .eraNeg
  | .church2, 1 => .lam
  | .church2, 2 => .lam
  | .church2, 3 => .lapp
  | .church2, 4 => .lapp
  | .church2, _ => .dupNeg

def DupCombinator.owns (C : DupCombinator) (emb : Nat → Nat) (n : Nat) : Prop :=
  ∃ j, 1 ≤ j ∧ j ≤ C.size ∧ n = emb j

/-- Exact compiled node/wire/descriptor invariant for a live copy of `C.term` embedded at `emb`
    with root connected to `rootE` inside an ambient `RefState st`. -/
def CopyLive (C : DupCombinator) (st : RefState) (emb : Nat → Nat) (rootE : Endpoint)
    (c5Desc : Option ResidualRequests.Descriptor) : Prop :=
  match C with
  | .id =>
    (emb 1, Tag.lam) ∈ st.net.nodes ∧
    st.net.HasWire rootE (.port (emb 1) 0) ∧
    st.net.HasWire (.port (emb 1) 1) (.port (emb 1) 2)
  | .k =>
    emb 1 ≠ emb 2 ∧ emb 1 ≠ emb 3 ∧ emb 2 ≠ emb 3 ∧
    (emb 1, Tag.lam) ∈ st.net.nodes ∧ (emb 2, Tag.lam) ∈ st.net.nodes ∧ (emb 3, Tag.eraNeg) ∈ st.net.nodes ∧
    st.net.HasWire rootE (.port (emb 1) 0) ∧
    st.net.HasWire (.port (emb 1) 2) (.port (emb 2) 0) ∧
    st.net.HasWire (.port (emb 2) 1) (.port (emb 3) 0) ∧
    st.net.HasWire (.port (emb 1) 1) (.port (emb 2) 2)
  | .church2 =>
    (∀ i j, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → emb i = emb j → i = j) ∧
    (emb 1, Tag.lam) ∈ st.net.nodes ∧ (emb 2, Tag.lam) ∈ st.net.nodes ∧
    (emb 3, Tag.lapp) ∈ st.net.nodes ∧ (emb 4, Tag.lapp) ∈ st.net.nodes ∧
    (emb 5, Tag.dupNeg) ∈ st.net.nodes ∧
    FrontCopyFanHistory.requestAt st (emb 5) = c5Desc ∧
    st.net.HasWire rootE (.port (emb 1) 0) ∧
    st.net.HasWire (.port (emb 1) 2) (.port (emb 2) 0) ∧
    st.net.HasWire (.port (emb 2) 2) (.port (emb 3) 0) ∧
    st.net.HasWire (.port (emb 3) 1) (.port (emb 4) 0) ∧
    st.net.HasWire (.port (emb 2) 1) (.port (emb 4) 1) ∧
    st.net.HasWire (.port (emb 1) 1) (.port (emb 5) 0) ∧
    st.net.HasWire (.port (emb 5) 1) (.port (emb 3) 2) ∧
    st.net.HasWire (.port (emb 5) 2) (.port (emb 4) 2)

private theorem copyLive_owns_mem {C : DupCombinator} {st : RefState} {emb : Nat → Nat}
    {rootE : Endpoint} {c5Desc : Option ResidualRequests.Descriptor}
    (hL : CopyLive C st emb rootE c5Desc) {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ C.size) :
    (emb j, C.tagAt j) ∈ st.net.nodes := by
  cases C with
  | id =>
    have hj : j = 1 := by simp [DupCombinator.size] at h2; omega
    subst hj; exact hL.1
  | k =>
    simp only [DupCombinator.size] at h2
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact hL.2.2.2.1
    · exact hL.2.2.2.2.1
    · exact hL.2.2.2.2.2.1
  | church2 =>
    simp only [DupCombinator.size] at h2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hL.2.1
    · exact hL.2.2.1
    · exact hL.2.2.2.1
    · exact hL.2.2.2.2.1
    · exact hL.2.2.2.2.2.1

private theorem copyLive_emb_inj {C : DupCombinator} {st : RefState} {emb : Nat → Nat}
    {rootE : Endpoint} {c5Desc : Option ResidualRequests.Descriptor}
    (hL : CopyLive C st emb rootE c5Desc) :
    ∀ i j, 1 ≤ i → i ≤ C.size → 1 ≤ j → j ≤ C.size → emb i = emb j → i = j := by
  cases C with
  | id => intro i j hi1 hi2 hj1 hj2 _; simp [DupCombinator.size] at hi2 hj2; omega
  | k =>
    intro i j hi1 hi2 hj1 hj2 hEq
    simp only [DupCombinator.size] at hi2 hj2
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | rfl | exact False.elim (hL.1 hEq) | exact False.elim (hL.1 hEq.symm) |
        exact False.elim (hL.2.1 hEq) | exact False.elim (hL.2.1 hEq.symm) |
        exact False.elim (hL.2.2.1 hEq) | exact False.elim (hL.2.2.1 hEq.symm)
  | church2 => exact hL.1

private theorem copyLive_root_size (C : DupCombinator) :
    (emit allLAPP [] (.port 0 0) rootBuilder C.term).1.next = C.size + 1 := by
  cases C <;> rfl

/-- Endpoint disjointness from a finite set of node IDs. -/
def EndAwayPred (P : Nat → Prop) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => ¬ P n

/-- Result bundle of duplicating one `CopyLive C` through a single `.dupNeg` fork `f`. -/
private structure CopyStepResult (C : DupCombinator) (st : RefState) (f : Nat)
    (emb : Nat → Nat) (eL eR : Endpoint) (dF : ResidualRequests.Descriptor)
    (c5Desc : Option ResidualRequests.Descriptor) where
  fs : List Frame
  st' : RefState
  embL : Nat → Nat
  embR : Nat → Nat
  tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs st st'
  steps : fs.length = match C with | .id => 2 | .k => 4 | .church2 => 8
  comms : fs.countP (fun x => x.action.pairing == some false) = match C with | .id => 0 | .k => 0 | .church2 => 1
  anns : fs.countP (fun x => x.action.pairing == some true) = match C with | .id => 1 | .k => 1 | .church2 => 3
  freshL : ∀ j, 1 ≤ j → j ≤ C.size → st.net.nextId ≤ embL j
  freshR : ∀ j, 1 ≤ j → j ≤ C.size → st.net.nextId ≤ embR j
  disjLR : ∀ i j, 1 ≤ i → i ≤ C.size → 1 ≤ j → j ≤ C.size → embL i ≠ embR j
  nodes : ∀ n tg, (n, tg) ∈ st'.net.nodes ↔
    ((n, tg) ∈ st.net.nodes ∧ n ≠ f ∧ ¬ C.owns emb n) ∨
    (∃ j, 1 ≤ j ∧ j ≤ C.size ∧ n = embL j ∧ tg = C.tagAt j) ∨
    (∃ j, 1 ≤ j ∧ j ≤ C.size ∧ n = embR j ∧ tg = C.tagAt j)
  liveL : CopyLive C st' embL eL (c5Desc.map fun d5 => FrontCopyFanHistory.copied dF.asFront d5 false)
  liveR : CopyLive C st' embR eR (c5Desc.map fun d5 => FrontCopyFanHistory.copied dF.asFront d5 true)
  extWire : ∀ x y, EndAwayPred (fun m => m = f ∨ C.owns emb m) x →
    EndAwayPred (fun m => m = f ∨ C.owns emb m) y →
    st.net.HasWire x y → st'.net.HasWire x y
  extReq : ∀ n, n < st.net.nextId → n ≠ f → ¬ C.owns emb n →
    FrontCopyFanHistory.requestAt st' n = FrontCopyFanHistory.requestAt st n

/-- 2-step 1-fork copy gadget for `idTerm` (`LAM×DUP−`, `ANN`). -/
private theorem copy_step_id {t : Term} (ct : t.Closed)
    {fs₀ : List Frame} {st : RefState}
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₀ (refInit allLAPP t) st)
    {f : Nat} {emb : Nat → Nat} {eL eR : Endpoint} {dF : ResidualRequests.Descriptor}
    (hfMem : (f, Tag.dupNeg) ∈ st.net.nodes)
    (hfReq : FrontCopyFanHistory.requestAt st f = some dF)
    (hwL : st.net.HasWire (.port f 1) eL) (hwR : st.net.HasWire (.port f 2) eR)
    (hLive : CopyLive .id st emb (.port f 0) none)
    (hNeF : emb 1 ≠ f)
    (heL : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .id emb m) eL)
    (heR : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .id emb m) eR) :
    Nonempty (CopyStepResult .id st f emb eL eR dF none) := by
  have wf0 := reference_compiled_wellFormed ct hReach.steps
  let b0 := st.net.nextId
  have hlt1 : emb 1 < b0 := st.net.lt_nextId_of_mem hLive.1
  have hltF : f < b0 := st.net.lt_nextId_of_mem hfMem
  -- Step 1: (emb 1, .lam) × (f, .dupNeg)
  let rhs1 := (nativeRhs false .lam .dupNeg).getD default
  have hRule1 : ∀ bit, nativeRhs bit .lam .dupNeg = some rhs1 := fun bit => by cases bit <;> rfl
  have hLive1 : ActiveAt nativeSignature st.net (emb 1) f .lam .dupNeg :=
    ⟨hNeF, hLive.1, hfMem, rfl, rfl, hLive.2.1.symm⟩
  have hTyped1 := nativeRhs_valid .lam .dupNeg false rhs1 (hRule1 false)
  let ev1 := frameOf FrontCopyFanHistory.compareRequests st (emb 1) f .lam .dupNeg
  let st1 : RefState := ⟨contract nativeSignature st.net (emb 1) f .lam .dupNeg rhs1, ev1 :: st.past⟩
  have hStep1 : RefFire FrontCopyFanHistory.compareRequests st ev1 st1 := RefFire.fire hLive1 (hRule1 _)
  have wf1 := hStep1.wellFormed wf0
  have hReach1 := hReach.append (.cons hStep1 .nil)
  have hMem1 : ∀ n tg, (n, tg) ∈ st1.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ emb 1 ∧ n ≠ f) ∨
      (n = b0 ∧ tg = .lam) ∨ (n = b0 + 1 ∧ tg = .lam) ∨
      (n = b0 + 2 ∧ tg = .dupPos) ∨ (n = b0 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st.net (emb 1) f .lam .dupNeg rhs1).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] ∧ n = b0 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  have hAwayL : eL.away (emb 1) f := by
    cases eL with | pin _ => trivial | port m _ => exact ⟨fun h => heL (.inr ⟨1, by omega, by decide, h⟩), fun h => heL (.inl h)⟩
  have hAwayR : eR.away (emb 1) f := by
    cases eR with | pin _ => trivial | port m _ => exact ⟨fun h => heR (.inr ⟨1, by omega, by decide, h⟩), fun h => heR (.inl h)⟩
  have hEndL : eL ∈ FanNativeWires.ends st.net.wires := end_of_hasWire hwL.symm
  have hEndR : eR ∈ FanNativeWires.ends st.net.wires := end_of_hasWire hwR.symm
  have hwL1 : st1.net.HasWire eL (.port b0 0) :=
    wire_plug wf0 hLive1 hTyped1 hwL.symm (oldEnd_outer_of_away hAwayL) (by simp [oldEnd, hNeF.symm, nativeSignature, Tag.aux])
      (k := 2) (n := 0) (s := 0) (by decide) (end_ne_fresh wf0 hEndL)
  have hwR1 : st1.net.HasWire eR (.port (b0 + 1) 0) :=
    wire_plug wf0 hLive1 hTyped1 hwR.symm (oldEnd_outer_of_away hAwayR) (by simp [oldEnd, hNeF.symm, nativeSignature, Tag.aux])
      (k := 3) (n := 1) (s := 0) (by decide) (end_ne_fresh wf0 hEndR)
  have hwLoop1 : st1.net.HasWire (.port (b0 + 2) 0) (.port (b0 + 3) 0) := by
    apply (ContractWirePath.hasWire_iff wf0 hLive1 hTyped1 ..).mpr
    refine ⟨by intro h; have := (Endpoint.port.inj h).1; omega, ?_⟩
    have frame {u w : Endpoint} {x y : ContractWire.Joint} (edge : (u, w) ∈ st.net.wires)
        (hx : oldEnd (emb 1) f (nativeSignature.aux .lam).length u = some x)
        (hy : oldEnd (emb 1) f (nativeSignature.aux .lam).length w = some y) :
        ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature st.net (emb 1) f .lam rhs1) x y :=
      .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u, w), edge, by simp [ContractWire.both, hx, hy]⟩))
    have h01 : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature st.net (emb 1) f .lam rhs1) (.socket 0) (.socket 1) :=
      hLive.2.2.elim (fun m => frame m (by simp [oldEnd]) (by simp [oldEnd])) (fun m => (frame m (by simp [oldEnd]) (by simp [oldEnd])).symm)
    have hL2 : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature st.net (emb 1) f .lam rhs1)
        (.outer (.port (b0 + 2) 0)) (.socket 0) :=
      (ContractWire.Connectivity.Walk.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u, w) =>
        (ContractWire.newEnd b0 u, ContractWire.newEnd b0 w)) (show (.pin 0, .port 2 0) ∈ rhs1.wires by decide)))).symm
    have hR3 : ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature st.net (emb 1) f .lam rhs1)
        (.socket 1) (.outer (.port (b0 + 3) 0)) :=
      .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u, w) =>
        (ContractWire.newEnd b0 u, ContractWire.newEnd b0 w)) (show (.pin 1, .port 3 0) ∈ rhs1.wires by decide)))
    exact (hL2.trans h01).trans hR3
  have hw01 : st1.net.HasWire (.port b0 1) (.port (b0 + 2) 1) :=
    wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf0 hLive1 hTyped1 (by decide) (.inl (by omega))
  have hw02 : st1.net.HasWire (.port b0 2) (.port (b0 + 3) 1) :=
    wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf0 hLive1 hTyped1 (by decide) (.inl (by omega))
  have hw11 : st1.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) :=
    wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf0 hLive1 hTyped1 (by decide) (.inl (by omega))
  have hw12 : st1.net.HasWire (.port (b0 + 1) 2) (.port (b0 + 3) 2) :=
    wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf0 hLive1 hTyped1 (by decide) (.inl (by omega))
  -- Requests of `b0 + 2` and `b0 + 3` are BOTH `some dF.asFront`!
  have hReq2 : FrontCopyFanHistory.requestAt st1 (b0 + 2) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach hStep1, hfReq]; rfl
  have hReq3 : FrontCopyFanHistory.requestAt st1 (b0 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach hStep1, hfReq]; rfl
  have hCmp : FrontCopyFanHistory.compareRequests st1 (b0 + 2) (b0 + 3) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq2, hReq3]
  -- Step 2: (b0 + 2, .dupPos) × (b0 + 3, .dupNeg) → ANN!
  let rhs2 := (nativeRhs true .dupPos .dupNeg).getD default
  have hRule2 : nativeRhs (FrontCopyFanHistory.compareRequests st1 (b0 + 2) (b0 + 3)) .dupPos .dupNeg = some rhs2 := by
    rw [hCmp]; rfl
  have hLive2 : ActiveAt nativeSignature st1.net (b0 + 2) (b0 + 3) .dupPos .dupNeg :=
    ⟨by omega, (hMem1 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
     (hMem1 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), rfl, rfl, hwLoop1⟩
  have hTyped2 := nativeRhs_valid .dupPos .dupNeg true rhs2 rfl
  let ev2 := frameOf FrontCopyFanHistory.compareRequests st1 (b0 + 2) (b0 + 3) .dupPos .dupNeg
  let st2 : RefState := ⟨contract nativeSignature st1.net (b0 + 2) (b0 + 3) .dupPos .dupNeg rhs2, ev2 :: st1.past⟩
  have hStep2 : RefFire FrontCopyFanHistory.compareRequests st1 ev2 st2 := RefFire.fire hLive2 hRule2
  have hAw23 : ∀ e : Endpoint, e ∈ FanNativeWires.ends st.net.wires → e.away (b0 + 2) (b0 + 3) := by
    intro e he; cases e with
    | pin _ => trivial
    | port m _ =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
      have := st.net.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  have hMem2 : ∀ n tg, (n, tg) ∈ st2.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ f ∧ ¬ DupCombinator.owns .id emb n) ∨
      (∃ j, 1 ≤ j ∧ j ≤ 1 ∧ n = b0 ∧ tg = .lam) ∨
      (∃ j, 1 ≤ j ∧ j ≤ 1 ∧ n = b0 + 1 ∧ tg = .lam) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st1.net (b0 + 2) (b0 + 3) .dupPos .dupNeg rhs2).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((n, tg) ∈ st1.net.nodes ∧ n ≠ b0 + 2 ∧ n ≠ b0 + 3) ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hMem1]
    constructor
    · rintro ⟨(⟨hm, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩), h3, h4⟩
      · exact .inl ⟨hm, h2, fun ⟨j, hj1, hj2, hEq⟩ => by
          have hj : j = 1 := by simp [DupCombinator.size] at hj2; omega
          subst hj; exact h1 hEq⟩
      · exact .inr (.inl ⟨1, by omega, by omega, rfl, rfl⟩)
      · exact .inr (.inr ⟨1, by omega, by omega, rfl, rfl⟩)
      · exact False.elim (h3 rfl)
      · exact False.elim (h4 rfl)
    · rintro (⟨hm, hf, hown⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩)
      · have hlt := st.net.lt_nextId_of_mem hm
        exact ⟨.inl ⟨hm, fun h => hown ⟨1, by omega, by decide, h⟩, hf⟩, by omega, by omega⟩
      · exact ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩
      · exact ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩
  have hLiveL : CopyLive .id st2 (fun _ => b0) eL none := by
    refine ⟨(hMem2 ..).mpr (.inr (.inl ⟨1, by omega, by omega, rfl, rfl⟩)),
      wire_retain hwL1 (hAw23 eL hEndL) ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    change st2.net.HasWire (.port b0 1) (.port b0 2)
    exact wire_splice (k₁ := 0) (k₂ := 2) wf1 hLive2 hTyped2 hw01 hw02
      (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
      oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide) (by intro h; cases h)
  have hLiveR : CopyLive .id st2 (fun _ => b0 + 1) eR none := by
    refine ⟨(hMem2 ..).mpr (.inr (.inr ⟨1, by omega, by omega, rfl, rfl⟩)),
      wire_retain hwR1 (hAw23 eR hEndR) ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    change st2.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 1) 2)
    exact wire_splice (k₁ := 1) (k₂ := 3) wf1 hLive2 hTyped2 hw11 hw12
      (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
      oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide) (by intro h; cases h)
  refine ⟨⟨[ev1, ev2], st2, fun _ => b0, fun _ => b0 + 1,
    .cons hStep1 (.cons hStep2 .nil), rfl, by simp [ev1, ev2, frameOf, actionOf, hCmp],
    by simp [ev1, ev2, frameOf, actionOf, hCmp],
    fun _ _ _ => Nat.le_refl _, fun _ _ _ => Nat.le_succ _, fun _ _ _ _ _ _ => Nat.ne_of_lt (Nat.lt_succ_self b0),
    hMem2, hLiveL, hLiveR, ?_, ?_⟩⟩
  · -- extWire
    intro x y hx hy hxy
    have hax : x.away (emb 1) f := by
      cases x with | pin _ => trivial | port m _ => exact ⟨fun h => hx (.inr ⟨1, by omega, by decide, h⟩), fun h => hx (.inl h)⟩
    have hay : y.away (emb 1) f := by
      cases y with | pin _ => trivial | port m _ => exact ⟨fun h => hy (.inr ⟨1, by omega, by decide, h⟩), fun h => hy (.inl h)⟩
    exact wire_retain (wire_retain hxy hax hay)
      (hAw23 x (end_of_hasWire hxy)) (hAw23 y (end_of_hasWire hxy.symm))
  · -- extReq
    intro n hlt hnf hnown
    have hne1 : n ≠ emb 1 := fun h => hnown ⟨1, by omega, by decide, h⟩
    have hb1 : b0 ≤ st1.net.nextId := nextId_le_contract ⟨0, .lam, by decide⟩
    rw [requestAt_step_old ct hReach1 hStep2 (by change n < st1.net.nextId; omega) (by change n ≠ b0 + 2; omega) (by change n ≠ b0 + 3; omega),
        requestAt_step_old ct hReach hStep1 hlt hne1 hnf]

/-- 4-step 1-fork copy gadget for `kTerm` (`LAM×DUP−`, `LAM×DUP−`, `DUP+×ERA−`, `ANN`). -/
private theorem copy_step_k {t : Term} (ct : t.Closed)
    {fs₀ : List Frame} {st : RefState}
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₀ (refInit allLAPP t) st)
    {f : Nat} {emb : Nat → Nat} {eL eR : Endpoint} {dF : ResidualRequests.Descriptor}
    (hfMem : (f, Tag.dupNeg) ∈ st.net.nodes)
    (hfReq : FrontCopyFanHistory.requestAt st f = some dF)
    (hwL : st.net.HasWire (.port f 1) eL) (hwR : st.net.HasWire (.port f 2) eR)
    (hLive : CopyLive .k st emb (.port f 0) none)
    (hNeF : ¬ DupCombinator.owns .k emb f)
    (heL : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .k emb m) eL)
    (heR : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .k emb m) eR) :
    Nonempty (CopyStepResult .k st f emb eL eR dF none) := by
  have wf0 := reference_compiled_wellFormed ct hReach.steps
  obtain ⟨h12, h13, h23, hm1, hm2, hm3, hw01, hw12, hw23, hw122⟩ := hLive
  have h1f : emb 1 ≠ f := fun h => hNeF ⟨1, by omega, by decide, h.symm⟩
  have h2f : emb 2 ≠ f := fun h => hNeF ⟨2, by omega, by decide, h.symm⟩
  have h3f : emb 3 ≠ f := fun h => hNeF ⟨3, by omega, by decide, h.symm⟩
  let b0 := st.net.nextId
  have hlt1 : emb 1 < b0 := st.net.lt_nextId_of_mem hm1
  have hlt2 : emb 2 < b0 := st.net.lt_nextId_of_mem hm2
  have hlt3 : emb 3 < b0 := st.net.lt_nextId_of_mem hm3
  have hltF : f < b0 := st.net.lt_nextId_of_mem hfMem
  -- Step 1: (emb 1, .lam) × (f, .dupNeg)
  let rhsLam := (nativeRhs false .lam .dupNeg).getD default
  have hRuleLam : ∀ bit, nativeRhs bit .lam .dupNeg = some rhsLam := fun bit => by cases bit <;> rfl
  have hLive1 : ActiveAt nativeSignature st.net (emb 1) f .lam .dupNeg := ⟨h1f, hm1, hfMem, rfl, rfl, hw01.symm⟩
  have hTypedLam := nativeRhs_valid .lam .dupNeg false rhsLam (hRuleLam false)
  let ev1 := frameOf FrontCopyFanHistory.compareRequests st (emb 1) f .lam .dupNeg
  let st1 : RefState := ⟨contract nativeSignature st.net (emb 1) f .lam .dupNeg rhsLam, ev1 :: st.past⟩
  have hStep1 : RefFire FrontCopyFanHistory.compareRequests st ev1 st1 := RefFire.fire hLive1 (hRuleLam _)
  have wf1 := hStep1.wellFormed wf0
  have hReach1 := hReach.append (.cons hStep1 .nil)
  have hMem1 : ∀ n tg, (n, tg) ∈ st1.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ emb 1 ∧ n ≠ f) ∨
      (n = b0 ∧ tg = .lam) ∨ (n = b0 + 1 ∧ tg = .lam) ∨
      (n = b0 + 2 ∧ tg = .dupPos) ∨ (n = b0 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st.net (emb 1) f .lam .dupNeg rhsLam).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] ∧ n = b0 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b1 := st1.net.nextId
  have hb01 : b0 + 3 < b1 := st1.net.lt_nextId_of_mem ((hMem1 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hAwL0 : eL.away (emb 1) f := by
    cases eL with | pin _ => trivial | port m _ => exact ⟨fun h => heL (.inr ⟨1, by omega, by decide, h⟩), fun h => heL (.inl h)⟩
  have hAwR0 : eR.away (emb 1) f := by
    cases eR with | pin _ => trivial | port m _ => exact ⟨fun h => heR (.inr ⟨1, by omega, by decide, h⟩), fun h => heR (.inl h)⟩
  have hEndL := end_of_hasWire hwL.symm
  have hEndR := end_of_hasWire hwR.symm
  have hwL1 : st1.net.HasWire eL (.port b0 0) :=
    wire_plug wf0 hLive1 hTypedLam hwL.symm (oldEnd_outer_of_away hAwL0) (by simp [oldEnd, h1f.symm, nativeSignature, Tag.aux])
      (k := 2) (n := 0) (s := 0) (by decide) (end_ne_fresh wf0 hEndL)
  have hwR1 : st1.net.HasWire eR (.port (b0 + 1) 0) :=
    wire_plug wf0 hLive1 hTypedLam hwR.symm (oldEnd_outer_of_away hAwR0) (by simp [oldEnd, h1f.symm, nativeSignature, Tag.aux])
      (k := 3) (n := 1) (s := 0) (by decide) (end_ne_fresh wf0 hEndR)
  have hwP1_22 : st1.net.HasWire (.port (emb 2) 2) (.port (b0 + 2) 0) :=
    wire_plug wf0 hLive1 hTypedLam hw122.symm (oldEnd_outer_of_away ⟨h12.symm, h2f⟩) (by simp [oldEnd])
      (k := 0) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwN1_20 : st1.net.HasWire (.port (emb 2) 0) (.port (b0 + 3) 0) :=
    wire_plug wf0 hLive1 hTypedLam hw12.symm (oldEnd_outer_of_away ⟨h12.symm, h2f⟩) (by simp [oldEnd])
      (k := 1) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw23_1 : st1.net.HasWire (.port (emb 2) 1) (.port (emb 3) 0) :=
    wire_retain hw23 ⟨h12.symm, h2f⟩ ⟨h13.symm, h3f⟩
  have hwL1_1 : st1.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hwL1_2 : st1.net.HasWire (.port b0 2) (.port (b0 + 3) 1) := wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hwR1_1 : st1.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hwR1_2 : st1.net.HasWire (.port (b0 + 1) 2) (.port (b0 + 3) 2) := wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hReqP1 : FrontCopyFanHistory.requestAt st1 (b0 + 2) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach hStep1, hfReq]; rfl
  have hReqN1 : FrontCopyFanHistory.requestAt st1 (b0 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach hStep1, hfReq]; rfl
  -- Step 2: (emb 2, .lam) × (b0 + 3, .dupNeg)
  have hLive2 : ActiveAt nativeSignature st1.net (emb 2) (b0 + 3) .lam .dupNeg :=
    ⟨by omega, (hMem1 ..).mpr (.inl ⟨hm2, h12.symm, h2f⟩), (hMem1 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), rfl, rfl, hwN1_20⟩
  let ev2 := frameOf FrontCopyFanHistory.compareRequests st1 (emb 2) (b0 + 3) .lam .dupNeg
  let st2 : RefState := ⟨contract nativeSignature st1.net (emb 2) (b0 + 3) .lam .dupNeg rhsLam, ev2 :: st1.past⟩
  have hStep2 : RefFire FrontCopyFanHistory.compareRequests st1 ev2 st2 := RefFire.fire hLive2 (hRuleLam _)
  have wf2 := hStep2.wellFormed wf1
  have hReach2 := hReach1.append (.cons hStep2 .nil)
  have hMem2 : ∀ n tg, (n, tg) ∈ st2.net.nodes ↔
      ((n, tg) ∈ st1.net.nodes ∧ n ≠ emb 2 ∧ n ≠ b0 + 3) ∨
      (n = b1 ∧ tg = .lam) ∨ (n = b1 + 1 ∧ tg = .lam) ∨
      (n = b1 + 2 ∧ tg = .dupPos) ∨ (n = b1 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st1.net (emb 2) (b0 + 3) .lam .dupNeg rhsLam).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] ∧ n = b1 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b2 := st2.net.nextId
  have hb12 : b1 + 3 < b2 := st2.net.lt_nextId_of_mem ((hMem2 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hAwOld : ∀ e : Endpoint, e ∈ FanNativeWires.ends st.net.wires →
      EndAwayPred (fun m => m = f ∨ DupCombinator.owns .k emb m) e →
      e.away (emb 2) (b0 + 3) := by
    intro e he hp; cases e with
    | pin _ => trivial
    | port m _ =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
      have := st.net.lt_nextId_of_mem hm
      exact ⟨fun h => hp (.inr ⟨2, by omega, by decide, h⟩), by omega⟩
  have hwL2 : st2.net.HasWire eL (.port b0 0) := wire_retain hwL1 (hAwOld eL hEndL heL) ⟨by omega, by omega⟩
  have hwR2 : st2.net.HasWire eR (.port (b0 + 1) 0) := wire_retain hwR1 (hAwOld eR hEndR heR) ⟨by omega, by omega⟩
  have hw12L : st2.net.HasWire (.port b0 2) (.port b1 0) :=
    wire_plug wf1 hLive2 hTypedLam hwL1_2 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 2) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw12R : st2.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0) :=
    wire_plug wf1 hLive2 hTypedLam hwR1_2 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 3) (n := 1) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP2_3 : st2.net.HasWire (.port (emb 3) 0) (.port (b1 + 2) 0) :=
    wire_plug wf1 hLive2 hTypedLam hw23_1.symm (oldEnd_outer_of_away ⟨h23.symm, by omega⟩) (by simp [oldEnd])
      (k := 0) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP1_N2 : st2.net.HasWire (.port (b0 + 2) 0) (.port (b1 + 3) 0) :=
    wire_plug wf1 hLive2 hTypedLam hwP1_22.symm (oldEnd_outer_of_away ⟨by omega, by omega⟩) (by simp [oldEnd])
      (k := 1) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwL1_1_2 : st2.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_retain hwL1_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hwR1_1_2 : st2.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_retain hwR1_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2L_1 : st2.net.HasWire (.port b1 1) (.port (b1 + 2) 1) := wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hw2L_2 : st2.net.HasWire (.port b1 2) (.port (b1 + 3) 1) := wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hw2R_1 : st2.net.HasWire (.port (b1 + 1) 1) (.port (b1 + 2) 2) := wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hw2R_2 : st2.net.HasWire (.port (b1 + 1) 2) (.port (b1 + 3) 2) := wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hReqP1_2 : FrontCopyFanHistory.requestAt st2 (b0 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach1 hStep2 (by change b0 + 2 < b1; omega) (by change b0 + 2 ≠ emb 2; omega) (by change b0 + 2 ≠ b0 + 3; omega)).trans hReqP1
  have hReqN2 : FrontCopyFanHistory.requestAt st2 (b1 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach1 hStep2, hReqN1]; rfl
  -- Step 3: (b1 + 2, .dupPos) × (emb 3, .eraNeg)
  let rhsEra := (nativeRhs false .dupPos .eraNeg).getD default
  have hRuleEra : ∀ bit, nativeRhs bit .dupPos .eraNeg = some rhsEra := fun bit => by cases bit <;> rfl
  have hLive3 : ActiveAt nativeSignature st2.net (b1 + 2) (emb 3) .dupPos .eraNeg :=
    ⟨by omega, (hMem2 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
     (hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inl ⟨hm3, h13.symm, h3f⟩), h23.symm, by omega⟩), rfl, rfl, hwP2_3.symm⟩
  have hTypedEra := nativeRhs_valid .dupPos .eraNeg false rhsEra (hRuleEra false)
  let ev3 := frameOf FrontCopyFanHistory.compareRequests st2 (b1 + 2) (emb 3) .dupPos .eraNeg
  let st3 : RefState := ⟨contract nativeSignature st2.net (b1 + 2) (emb 3) .dupPos .eraNeg rhsEra, ev3 :: st2.past⟩
  have hStep3 : RefFire FrontCopyFanHistory.compareRequests st2 ev3 st3 := RefFire.fire hLive3 (hRuleEra _)
  have wf3 := hStep3.wellFormed wf2
  have hReach3 := hReach2.append (.cons hStep3 .nil)
  have hMem3 : ∀ n tg, (n, tg) ∈ st3.net.nodes ↔
      ((n, tg) ∈ st2.net.nodes ∧ n ≠ b1 + 2 ∧ n ≠ emb 3) ∨
      (n = b2 ∧ tg = .eraNeg) ∨ (n = b2 + 1 ∧ tg = .eraNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st2.net (b1 + 2) (emb 3) .dupPos .eraNeg rhsEra).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.eraNeg), (1, .eraNeg)] ∧ n = b2 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
  let b3 := st3.net.nextId
  have hb23 : b2 + 1 < b3 := st3.net.lt_nextId_of_mem ((hMem3 ..).mpr (.inr (.inr ⟨rfl, rfl⟩)))
  have hAwOld3 : ∀ e : Endpoint, e ∈ FanNativeWires.ends st.net.wires →
      EndAwayPred (fun m => m = f ∨ DupCombinator.owns .k emb m) e →
      e.away (b1 + 2) (emb 3) := by
    intro e he hp; cases e with
    | pin _ => trivial
    | port m _ =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
      have := st.net.lt_nextId_of_mem hm
      exact ⟨by omega, fun h => hp (.inr ⟨3, by omega, by decide, h⟩)⟩
  have hwL3 : st3.net.HasWire eL (.port b0 0) := wire_retain hwL2 (hAwOld3 eL hEndL heL) ⟨by omega, by omega⟩
  have hwR3 : st3.net.HasWire eR (.port (b0 + 1) 0) := wire_retain hwR2 (hAwOld3 eR hEndR heR) ⟨by omega, by omega⟩
  have hw12L_3 : st3.net.HasWire (.port b0 2) (.port b1 0) := wire_retain hw12L ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw12R_3 : st3.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0) := wire_retain hw12R ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23L_3 : st3.net.HasWire (.port b1 1) (.port b2 0) :=
    wire_plug wf2 hLive3 hTypedEra hw2L_1 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (by simp [oldEnd])
      (k := 0) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw23R_3 : st3.net.HasWire (.port (b1 + 1) 1) (.port (b2 + 1) 0) :=
    wire_plug wf2 hLive3 hTypedEra hw2R_1 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (by simp [oldEnd])
      (k := 1) (n := 1) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP1_N2_3 : st3.net.HasWire (.port (b0 + 2) 0) (.port (b1 + 3) 0) := wire_retain hwP1_N2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hwL1_1_3 : st3.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_retain hwL1_1_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hwR1_1_3 : st3.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_retain hwR1_1_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2L_2_3 : st3.net.HasWire (.port b1 2) (.port (b1 + 3) 1) := wire_retain hw2L_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2R_2_3 : st3.net.HasWire (.port (b1 + 1) 2) (.port (b1 + 3) 2) := wire_retain hw2R_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hReqP1_3 : FrontCopyFanHistory.requestAt st3 (b0 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach2 hStep3 (by change b0 + 2 < b2; omega) (by change b0 + 2 ≠ b1 + 2; omega) (by change b0 + 2 ≠ emb 3; omega)).trans hReqP1_2
  have hReqN2_3 : FrontCopyFanHistory.requestAt st3 (b1 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach2 hStep3 (by change b1 + 3 < b2; omega) (by change b1 + 3 ≠ b1 + 2; omega) (by change b1 + 3 ≠ emb 3; omega)).trans hReqN2
  have hCmp : FrontCopyFanHistory.compareRequests st3 (b0 + 2) (b1 + 3) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP1_3, hReqN2_3]
  -- Step 4: (b0 + 2, .dupPos) × (b1 + 3, .dupNeg) → ANN!
  let rhsAnn := (nativeRhs true .dupPos .dupNeg).getD default
  have hRuleAnn : nativeRhs (FrontCopyFanHistory.compareRequests st3 (b0 + 2) (b1 + 3)) .dupPos .dupNeg = some rhsAnn := by
    rw [hCmp]; rfl
  have hLive4 : ActiveAt nativeSignature st3.net (b0 + 2) (b1 + 3) .dupPos .dupNeg :=
    ⟨by omega,
     (hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by omega, by omega⟩), by omega, by omega⟩),
     (hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega⟩), rfl, rfl, hwP1_N2_3⟩
  have hTypedAnn := nativeRhs_valid .dupPos .dupNeg _ rhsAnn hRuleAnn
  let ev4 := frameOf FrontCopyFanHistory.compareRequests st3 (b0 + 2) (b1 + 3) .dupPos .dupNeg
  let st4 : RefState := ⟨contract nativeSignature st3.net (b0 + 2) (b1 + 3) .dupPos .dupNeg rhsAnn, ev4 :: st3.past⟩
  have hStep4 : RefFire FrontCopyFanHistory.compareRequests st3 ev4 st4 := RefFire.fire hLive4 hRuleAnn
  let embL : Nat → Nat := fun j => if j = 1 then b0 else if j = 2 then b1 else b2
  let embR : Nat → Nat := fun j => if j = 1 then b0 + 1 else if j = 2 then b1 + 1 else b2 + 1
  have hAwOld4 : ∀ e : Endpoint, e ∈ FanNativeWires.ends st.net.wires → e.away (b0 + 2) (b1 + 3) := by
    intro e he; cases e with
    | pin _ => trivial
    | port m _ =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
      have := st.net.lt_nextId_of_mem hm; exact ⟨by omega, by omega⟩
  have hMem4 : ∀ n tg, (n, tg) ∈ st4.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ f ∧ ¬ DupCombinator.owns .k emb n) ∨
      (∃ j, 1 ≤ j ∧ j ≤ 3 ∧ n = embL j ∧ tg = DupCombinator.tagAt .k j) ∨
      (∃ j, 1 ≤ j ∧ j ≤ 3 ∧ n = embR j ∧ tg = DupCombinator.tagAt .k j) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st3.net (b0 + 2) (b1 + 3) .dupPos .dupNeg rhsAnn).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((n, tg) ∈ st3.net.nodes ∧ n ≠ b0 + 2 ∧ n ≠ b1 + 3) ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false, hMem3, hMem2, hMem1]
    constructor
    · rintro ⟨(h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h4a, h4b⟩
      · rcases h3 with ⟨(h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩), h3a, h3b⟩
        · rcases h2 with ⟨(⟨hm, hne1, hnf⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩), h2a, h2b⟩
          · exact .inl ⟨hm, hnf, fun ⟨j, hj1, hj2, hEq⟩ => by
              simp only [DupCombinator.size] at hj2
              have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
              rcases this with rfl | rfl | rfl <;> simp_all⟩
          · exact .inr (.inl ⟨1, by omega, by omega, rfl, rfl⟩)
          · exact .inr (.inr ⟨1, by omega, by omega, rfl, rfl⟩)
          · exact False.elim (h4a rfl)
          · exact False.elim (h2b rfl)
        · exact .inr (.inl ⟨2, by omega, by omega, rfl, rfl⟩)
        · exact .inr (.inr ⟨2, by omega, by omega, rfl, rfl⟩)
        · exact False.elim (h3a rfl)
        · exact False.elim (h4b rfl)
      · exact .inr (.inl ⟨3, by omega, by omega, rfl, rfl⟩)
      · exact .inr (.inr ⟨3, by omega, by omega, rfl, rfl⟩)
    · rintro (⟨hm, hnf, hown⟩ | ⟨j, hj1, hj2, hEqN, hEqT⟩ | ⟨j, hj1, hj2, hEqN, hEqT⟩)
      · have hlt := st.net.lt_nextId_of_mem hm
        have hne1 : n ≠ emb 1 := fun h => hown ⟨1, by omega, by decide, h⟩
        have hne2 : n ≠ emb 2 := fun h => hown ⟨2, by omega, by decide, h⟩
        have hne3 : n ≠ emb 3 := fun h => hown ⟨3, by omega, by decide, h⟩
        exact ⟨.inl ⟨.inl ⟨.inl ⟨hm, hne1, hnf⟩, hne2, by omega⟩, by omega, hne3⟩, by omega, by omega⟩
      · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl
        · change n = b0 at hEqN; subst hEqN; subst hEqT
          exact ⟨.inl ⟨.inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
        · change n = b1 at hEqN; subst hEqN; subst hEqT
          exact ⟨.inl ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩, by omega, by omega⟩
        · change n = b2 at hEqN; subst hEqN; subst hEqT
          exact ⟨.inr (.inl ⟨rfl, rfl⟩), by omega, by omega⟩
      · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl
        · change n = b0 + 1 at hEqN; subst hEqN; subst hEqT
          exact ⟨.inl ⟨.inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
        · change n = b1 + 1 at hEqN; subst hEqN; subst hEqT
          exact ⟨.inl ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩, by omega, by omega⟩
        · change n = b2 + 1 at hEqN; subst hEqN; subst hEqT
          exact ⟨.inr (.inr ⟨rfl, rfl⟩), by omega, by omega⟩
  have hLiveL : CopyLive .k st4 embL eL none := by
    refine ⟨by simp [embL]; omega, by simp [embL]; omega, by simp [embL]; omega,
      (hMem4 ..).mpr (.inr (.inl ⟨1, by omega, by omega, rfl, rfl⟩)),
      (hMem4 ..).mpr (.inr (.inl ⟨2, by omega, by omega, rfl, rfl⟩)),
      (hMem4 ..).mpr (.inr (.inl ⟨3, by omega, by omega, rfl, rfl⟩)), ?_, ?_, ?_, ?_⟩
    · change st4.net.HasWire eL (.port b0 0)
      exact wire_retain hwL3 (hAwOld4 eL hEndL) ⟨by omega, by omega⟩
    · change st4.net.HasWire (.port b0 2) (.port b1 0)
      exact wire_retain hw12L_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · change st4.net.HasWire (.port b1 1) (.port b2 0)
      exact wire_retain hw23L_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · change st4.net.HasWire (.port b0 1) (.port b1 2)
      exact wire_splice (k₁ := 0) (k₂ := 2) wf3 hLive4 hTypedAnn hwL1_1_3 hw2L_2_3
        (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
        oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide)
        (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hLiveR : CopyLive .k st4 embR eR none := by
    refine ⟨by simp [embR]; omega, by simp [embR]; omega, by simp [embR]; omega,
      (hMem4 ..).mpr (.inr (.inr ⟨1, by omega, by omega, rfl, rfl⟩)),
      (hMem4 ..).mpr (.inr (.inr ⟨2, by omega, by omega, rfl, rfl⟩)),
      (hMem4 ..).mpr (.inr (.inr ⟨3, by omega, by omega, rfl, rfl⟩)), ?_, ?_, ?_, ?_⟩
    · change st4.net.HasWire eR (.port (b0 + 1) 0)
      exact wire_retain hwR3 (hAwOld4 eR hEndR) ⟨by omega, by omega⟩
    · change st4.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0)
      exact wire_retain hw12R_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · change st4.net.HasWire (.port (b1 + 1) 1) (.port (b2 + 1) 0)
      exact wire_retain hw23R_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · change st4.net.HasWire (.port (b0 + 1) 1) (.port (b1 + 1) 2)
      exact wire_splice (k₁ := 1) (k₂ := 3) wf3 hLive4 hTypedAnn hwR1_1_3 hw2R_2_3
        (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
        oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide)
        (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hb0Eq : b0 = st.net.nextId := rfl
  refine ⟨⟨[ev1, ev2, ev3, ev4], st4, embL, embR,
    .cons hStep1 (.cons hStep2 (.cons hStep3 (.cons hStep4 .nil))), rfl,
    by simp [ev1, ev2, ev3, ev4, frameOf, actionOf, hCmp],
    by simp [ev1, ev2, ev3, ev4, frameOf, actionOf, hCmp],
    fun j hj1 hj2 => by
      simp only [DupCombinator.size] at hj2
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp [embL] <;> change st.net.nextId ≤ _ <;> omega,
    fun j hj1 hj2 => by
      simp only [DupCombinator.size] at hj2
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp [embR] <;> change st.net.nextId ≤ _ <;> omega,
    fun i j hi1 hi2 hj1 hj2 => by
      simp only [DupCombinator.size] at hi2 hj2; simp only [embL, embR]
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases ‹i = 1 ∨ _› with rfl | rfl | rfl <;> rcases ‹j = 1 ∨ _› with rfl | rfl | rfl <;> simp <;> omega,
    hMem4, hLiveL, hLiveR, ?_, ?_⟩⟩
  · -- extWire
    intro x y hx hy hxy
    have hEx := end_of_hasWire hxy
    have hEy := end_of_hasWire hxy.symm
    have hax1 : x.away (emb 1) f := by
      cases x with | pin _ => trivial | port m _ => exact ⟨fun h => hx (.inr ⟨1, by omega, by decide, h⟩), fun h => hx (.inl h)⟩
    have hay1 : y.away (emb 1) f := by
      cases y with | pin _ => trivial | port m _ => exact ⟨fun h => hy (.inr ⟨1, by omega, by decide, h⟩), fun h => hy (.inl h)⟩
    exact wire_retain (wire_retain (wire_retain (wire_retain hxy hax1 hay1)
      (hAwOld x hEx hx) (hAwOld y hEy hy)) (hAwOld3 x hEx hx) (hAwOld3 y hEy hy))
      (hAwOld4 x hEx) (hAwOld4 y hEy)
  · -- extReq
    intro n hlt hnf hnown
    have hne1 : n ≠ emb 1 := fun h => hnown ⟨1, by omega, by decide, h⟩
    have hne2 : n ≠ emb 2 := fun h => hnown ⟨2, by omega, by decide, h⟩
    have hne3 : n ≠ emb 3 := fun h => hnown ⟨3, by omega, by decide, h⟩
    rw [requestAt_step_old ct hReach3 hStep4 (by change n < b3; omega) (by change n ≠ b0 + 2; omega) (by change n ≠ b1 + 3; omega),
        requestAt_step_old ct hReach2 hStep3 (by change n < b2; omega) (by change n ≠ b1 + 2; omega) hne3,
        requestAt_step_old ct hReach1 hStep2 (by change n < b1; omega) hne2 (by change n ≠ b0 + 3; omega),
        requestAt_step_old ct hReach hStep1 hlt hne1 hnf]

private theorem church2_emb_facts (b0 b1 b2 b3 b4 : Nat)
    (h1 : b0 + 4 ≤ b1) (h2 : b1 + 4 ≤ b2) (h3 : b2 + 4 ≤ b3) (h4 : b3 + 4 ≤ b4) :
    let embL : Nat → Nat := fun j =>
      if j = 1 then b0 else if j = 2 then b1 else if j = 3 then b2 else if j = 4 then b3 else b4
    let embR : Nat → Nat := fun j =>
      if j = 1 then b0 + 1 else if j = 2 then b1 + 1 else if j = 3 then b2 + 1 else if j = 4 then b3 + 1 else b4 + 1
    (∀ i j, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → embL i = embL j → i = j) ∧
    (∀ i j, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → embR i = embR j → i = j) ∧
    (∀ i j, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → embL i ≠ embR j) ∧
    (∀ j, 1 ≤ j → j ≤ 5 → b0 ≤ embL j) ∧
    (∀ j, 1 ≤ j → j ≤ 5 → b0 ≤ embR j) := by
  intro embL embR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi1 hi2 hj1 hj2 hEq
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [embL] at hEq <;> omega
  · intro i j hi1 hi2 hj1 hj2 hEq
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [embR] at hEq <;> omega
  · intro i j hi1 hi2 hj1 hj2
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [embL, embR] <;> omega
  · intro j hj1 hj2
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [embL] <;> omega
  · intro j hj1 hj2
    have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [embR] <;> omega

set_option maxHeartbeats 400000 in
/-- Phase 2 (Steps 5–8: 1 genuine `COMM` + 3 `ANN`s) of `copy_step_church2`, keeping `st4` and `b0..b4`
    opaque so elaboration stays O(1) with default heartbeats. -/
private theorem copy_step_church2_phase2 {t : Term} (ct : t.Closed)
    {fs₀ fs4 : List Frame} {st st4 : RefState}
    {f : Nat} {emb : Nat → Nat} {eL eR : Endpoint} {dF d5 : ResidualRequests.Descriptor}
    {b0 b1 b2 b3 b4 : Nat}
    (hTr4 : Trace (RefFire FrontCopyFanHistory.compareRequests) fs4 st st4)
    (hReach4 : Trace (RefFire FrontCopyFanHistory.compareRequests) (fs₀ ++ fs4) (refInit allLAPP t) st4)
    (wf4 : st4.net.WellFormed nativeSignature [.neg])
    (hLen4 : fs4.length = 4)
    (hComm4 : (fs4.filter (fun fr => fr.action.pairing == some false)).length = 0)
    (hAnn4 : (fs4.filter (fun fr => fr.action.pairing == some true)).length = 0)
    (hb0Eq : b0 = st.net.nextId) (hb4Eq : b4 = st4.net.nextId)
    (hb01 : b0 + 4 ≤ b1) (hb12 : b1 + 4 ≤ b2) (hb23 : b2 + 4 ≤ b3) (hb34 : b3 + 4 ≤ b4)
    (hlt5 : emb 5 < b0) (hDiffOwn : dF.owner ≠ d5.owner)
    (hEndL : eL ∈ FanNativeWires.ends st.net.wires)
    (hEndR : eR ∈ FanNativeWires.ends st.net.wires)
    (heL : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) eL)
    (heR : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) eR)
    (hAwayOld : ∀ {e : Endpoint} {u v : Nat}, e ∈ FanNativeWires.ends st.net.wires →
      EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) e →
      (u = f ∨ DupCombinator.owns .church2 emb u ∨ b0 ≤ u) →
      (v = f ∨ DupCombinator.owns .church2 emb v ∨ b0 ≤ v) → e.away u v)
    (hMem4All : ∀ n tg, (n, tg) ∈ st4.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ f ∧ n ≠ emb 1 ∧ n ≠ emb 2 ∧ n ≠ emb 3 ∧ n ≠ emb 4) ∨
      (n = b0 ∧ tg = .lam) ∨ (n = b0 + 1 ∧ tg = .lam) ∨ (n = b0 + 2 ∧ tg = .dupPos) ∨
      (n = b1 ∧ tg = .lam) ∨ (n = b1 + 1 ∧ tg = .lam) ∨ (n = b1 + 2 ∧ tg = .dupPos) ∨
      (n = b2 ∧ tg = .lapp) ∨ (n = b2 + 1 ∧ tg = .lapp) ∨ (n = b2 + 3 ∧ tg = .dupNeg) ∨
      (n = b3 ∧ tg = .lapp) ∨ (n = b3 + 1 ∧ tg = .lapp) ∨ (n = b3 + 2 ∧ tg = .dupNeg) ∨
      (n = b3 + 3 ∧ tg = .dupNeg))
    (hm5_4 : (emb 5, Tag.dupNeg) ∈ st4.net.nodes)
    (hwL4 : st4.net.HasWire eL (.port b0 0)) (hwR4 : st4.net.HasWire eR (.port (b0 + 1) 0))
    (hw12L_4 : st4.net.HasWire (.port b0 2) (.port b1 0))
    (hw12R_4 : st4.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0))
    (hw23L_4 : st4.net.HasWire (.port b1 2) (.port b2 0))
    (hw23R_4 : st4.net.HasWire (.port (b1 + 1) 2) (.port (b2 + 1) 0))
    (hw34L_4 : st4.net.HasWire (.port b2 1) (.port b3 0))
    (hw34R_4 : st4.net.HasWire (.port (b2 + 1) 1) (.port (b3 + 1) 0))
    (hwP2_N4a : st4.net.HasWire (.port (b1 + 2) 0) (.port (b3 + 2) 0))
    (hw5_N4b : st4.net.HasWire (.port (emb 5) 2) (.port (b3 + 3) 0))
    (hw4L_1 : st4.net.HasWire (.port b3 1) (.port (b3 + 2) 1))
    (hw4L_2 : st4.net.HasWire (.port b3 2) (.port (b3 + 3) 1))
    (hw4R_1 : st4.net.HasWire (.port (b3 + 1) 1) (.port (b3 + 2) 2))
    (hw4R_2 : st4.net.HasWire (.port (b3 + 1) 2) (.port (b3 + 3) 2))
    (hwP1_5_4 : st4.net.HasWire (.port (emb 5) 0) (.port (b0 + 2) 0))
    (hw1L_1_4 : st4.net.HasWire (.port b0 1) (.port (b0 + 2) 1))
    (hw1R_1_4 : st4.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2))
    (hw2L_1_4 : st4.net.HasWire (.port b1 1) (.port (b1 + 2) 1))
    (hw2R_1_4 : st4.net.HasWire (.port (b1 + 1) 1) (.port (b1 + 2) 2))
    (hwN3b_5_4 : st4.net.HasWire (.port (emb 5) 1) (.port (b2 + 3) 0))
    (hw3L_2_4 : st4.net.HasWire (.port b2 2) (.port (b2 + 3) 1))
    (hw3R_2_4 : st4.net.HasWire (.port (b2 + 1) 2) (.port (b2 + 3) 2))
    (hReqP1_4 : FrontCopyFanHistory.requestAt st4 (b0 + 2) = some dF.asFront)
    (hReqP2_4 : FrontCopyFanHistory.requestAt st4 (b1 + 2) = some dF.asFront)
    (hReqN3b_4 : FrontCopyFanHistory.requestAt st4 (b2 + 3) = some dF.asFront)
    (hReqN4a_4 : FrontCopyFanHistory.requestAt st4 (b3 + 2) = some dF.asFront)
    (hReqN4b_4 : FrontCopyFanHistory.requestAt st4 (b3 + 3) = some dF.asFront)
    (hReq5_4 : FrontCopyFanHistory.requestAt st4 (emb 5) = some d5)
    (hExtWire4 : ∀ x y,
      EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) x →
      EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) y →
      st.net.HasWire x y → st4.net.HasWire x y)
    (hExtReq4 : ∀ n, n < st.net.nextId → n ≠ f → ¬ DupCombinator.owns .church2 emb n →
      FrontCopyFanHistory.requestAt st4 n = FrontCopyFanHistory.requestAt st n) :
    Nonempty (CopyStepResult .church2 st f emb eL eR dF (some d5)) := by
  let rhsComm := (nativeRhs false .dupPos .dupNeg).getD default
  let rhsAnn := (nativeRhs true .dupPos .dupNeg).getD default
  have hTypedComm := nativeRhs_valid .dupPos .dupNeg false rhsComm rfl
  have hTypedAnn := nativeRhs_valid .dupPos .dupNeg true rhsAnn rfl
  -- Step 5 (GENUINE COMM!): (b0 + 2, .dupPos) × (emb 5, .dupNeg)
  have hCmp5 : FrontCopyFanHistory.compareRequests st4 (b0 + 2) (emb 5) = false := by
    simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP1_4, hReq5_4, Option.map_some]
    apply beq_eq_false_iff_ne.mpr
    intro hEq; exact hDiffOwn (Prod.mk.inj hEq).1
  have hRule5 : nativeRhs (FrontCopyFanHistory.compareRequests st4 (b0 + 2) (emb 5)) .dupPos .dupNeg = some rhsComm := by
    rw [hCmp5]; rfl
  have hLive5 : ActiveAt nativeSignature st4.net (b0 + 2) (emb 5) .dupPos .dupNeg :=
    ⟨by omega,
     (hMem4All ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
     hm5_4, rfl, rfl, hwP1_5_4.symm⟩
  let ev5 := frameOf FrontCopyFanHistory.compareRequests st4 (b0 + 2) (emb 5) .dupPos .dupNeg
  let st5 : RefState := ⟨contract nativeSignature st4.net (b0 + 2) (emb 5) .dupPos .dupNeg rhsComm, ev5 :: st4.past⟩
  have hStep5 : RefFire FrontCopyFanHistory.compareRequests st4 ev5 st5 := RefFire.fire hLive5 hRule5
  have wf5 := hStep5.wellFormed wf4
  have hReach5 := hReach4.append (.cons hStep5 .nil)
  have hMem5 : ∀ n tg, (n, tg) ∈ st5.net.nodes ↔
      ((n, tg) ∈ st4.net.nodes ∧ n ≠ b0 + 2 ∧ n ≠ emb 5) ∨
      (n = b4 ∧ tg = .dupNeg) ∨ (n = b4 + 1 ∧ tg = .dupNeg) ∨
      (n = b4 + 2 ∧ tg = .dupPos) ∨ (n = b4 + 3 ∧ tg = .dupPos) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st4.net (b0 + 2) (emb 5) .dupPos .dupNeg rhsComm).nodes ↔ _
    rw [FanExchangeGraph.contract_member, ← hb4Eq]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.dupNeg), (1, .dupNeg), (2, .dupPos), (3, .dupPos)] ∧ n = b4 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b5 := st5.net.nextId
  have hb45 : b4 + 3 < b5 := st5.net.lt_nextId_of_mem ((hMem5 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hRet5 : ∀ {x y}, st4.net.HasWire x y → x.away (b0 + 2) (emb 5) → y.away (b0 + 2) (emb 5) →
      st5.net.HasWire x y := fun h hx hy =>
    wire_retain (i := b0 + 2) (j := emb 5) (a := .dupPos) (b := .dupNeg) (rhs := rhsComm) h hx hy
  have hwL5 : st5.net.HasWire eL (.port b0 0) :=
    hRet5 hwL4 (hAwayOld hEndL heL (.inr (.inr (by omega))) (.inr (.inl ⟨5, by omega, by decide, rfl⟩))) ⟨by omega, by omega⟩
  have hwR5 : st5.net.HasWire eR (.port (b0 + 1) 0) :=
    hRet5 hwR4 (hAwayOld hEndR heR (.inr (.inr (by omega))) (.inr (.inl ⟨5, by omega, by decide, rfl⟩))) ⟨by omega, by omega⟩
  have hw12L_5 := hRet5 hw12L_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw12R_5 := hRet5 hw12R_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23L_5 := hRet5 hw23L_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23R_5 := hRet5 hw23R_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34L_5 := hRet5 hw34L_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34R_5 := hRet5 hw34R_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw15L_5 : st5.net.HasWire (.port b0 1) (.port b4 0) := by
    rw [hb4Eq]; exact wire_plug wf4 hLive5 hTypedComm hw1L_1_4 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (by simp [oldEnd])
      (k := 0) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw15R_5 : st5.net.HasWire (.port (b0 + 1) 1) (.port (b4 + 1) 0) := by
    rw [hb4Eq]; exact wire_plug wf4 hLive5 hTypedComm hw1R_1_4 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (by simp [oldEnd])
      (k := 1) (n := 1) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP5a_N3b : st5.net.HasWire (.port (b2 + 3) 0) (.port (b4 + 2) 0) := by
    rw [hb4Eq]; exact wire_plug wf4 hLive5 hTypedComm hwN3b_5_4.symm (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 2) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP5b_N4b : st5.net.HasWire (.port (b3 + 3) 0) (.port (b4 + 3) 0) := by
    rw [hb4Eq]; exact wire_plug wf4 hLive5 hTypedComm hw5_N4b.symm (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 3) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw5L_1 : st5.net.HasWire (.port b4 1) (.port (b4 + 2) 1) := by
    rw [hb4Eq]; exact wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf4 hLive5 hTypedComm (by decide) (.inl (by omega))
  have hw5L_2 : st5.net.HasWire (.port b4 2) (.port (b4 + 3) 1) := by
    rw [hb4Eq]; exact wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf4 hLive5 hTypedComm (by decide) (.inl (by omega))
  have hw5R_1 : st5.net.HasWire (.port (b4 + 1) 1) (.port (b4 + 2) 2) := by
    rw [hb4Eq]; exact wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf4 hLive5 hTypedComm (by decide) (.inl (by omega))
  have hw5R_2 : st5.net.HasWire (.port (b4 + 1) 2) (.port (b4 + 3) 2) := by
    rw [hb4Eq]; exact wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf4 hLive5 hTypedComm (by decide) (.inl (by omega))
  have hwP2_N4a_5 := hRet5 hwP2_N4a ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2L_1_5 := hRet5 hw2L_1_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2R_1_5 := hRet5 hw2R_1_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4L_1_5 := hRet5 hw4L_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4R_1_5 := hRet5 hw4R_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw3L_2_5 := hRet5 hw3L_2_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw3R_2_5 := hRet5 hw3R_2_4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4L_2_5 := hRet5 hw4L_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4R_2_5 := hRet5 hw4R_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hReq5L_5 : FrontCopyFanHistory.requestAt st5 b4 = some (FrontCopyFanHistory.copied dF.asFront d5 false) := by
    rw [hb4Eq]; exact requestAt_step_comm ct hReach4 hCmp5 hStep5 hReqP1_4 hReq5_4 (slot := 0)
  have hReq5R_5 : FrontCopyFanHistory.requestAt st5 (b4 + 1) = some (FrontCopyFanHistory.copied dF.asFront d5 true) := by
    rw [hb4Eq]; exact requestAt_step_comm ct hReach4 hCmp5 hStep5 hReqP1_4 hReq5_4 (slot := 1)
  have hReqP5a_5 : FrontCopyFanHistory.requestAt st5 (b4 + 2) = some dF.asFront := by
    rw [hb4Eq]; have h := requestAt_step_comm ct hReach4 hCmp5 hStep5 hReqP1_4 hReq5_4 (slot := 2)
    simpa [FrontCopyFanHistory.born, ResidualRequests.Descriptor.asFront] using h
  have hReqP5b_5 : FrontCopyFanHistory.requestAt st5 (b4 + 3) = some dF.asFront := by
    rw [hb4Eq]; have h := requestAt_step_comm ct hReach4 hCmp5 hStep5 hReqP1_4 hReq5_4 (slot := 3)
    simpa [FrontCopyFanHistory.born, ResidualRequests.Descriptor.asFront] using h
  have hReqP2_5 : FrontCopyFanHistory.requestAt st5 (b1 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach4 hStep5 (by change b1 + 2 < st4.net.nextId; omega) (by change b1 + 2 ≠ b0 + 2; omega) (by change b1 + 2 ≠ emb 5; omega)).trans hReqP2_4
  have hReqN4a_5 : FrontCopyFanHistory.requestAt st5 (b3 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach4 hStep5 (by change b3 + 2 < st4.net.nextId; omega) (by change b3 + 2 ≠ b0 + 2; omega) (by change b3 + 2 ≠ emb 5; omega)).trans hReqN4a_4
  have hReqN3b_5 : FrontCopyFanHistory.requestAt st5 (b2 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach4 hStep5 (by change b2 + 3 < st4.net.nextId; omega) (by change b2 + 3 ≠ b0 + 2; omega) (by change b2 + 3 ≠ emb 5; omega)).trans hReqN3b_4
  have hReqN4b_5 : FrontCopyFanHistory.requestAt st5 (b3 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach4 hStep5 (by change b3 + 3 < st4.net.nextId; omega) (by change b3 + 3 ≠ b0 + 2; omega) (by change b3 + 3 ≠ emb 5; omega)).trans hReqN4b_4
  -- Step 6 (ANN 1): (b1 + 2, .dupPos) × (b3 + 2, .dupNeg)
  have hCmp6 : FrontCopyFanHistory.compareRequests st5 (b1 + 2) (b3 + 2) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP2_5, hReqN4a_5]
  have hRule6 : nativeRhs (FrontCopyFanHistory.compareRequests st5 (b1 + 2) (b3 + 2)) .dupPos .dupNeg = some rhsAnn := by
    rw [hCmp6]; rfl
  have hLive6 : ActiveAt nativeSignature st5.net (b1 + 2) (b3 + 2) .dupPos .dupNeg :=
    ⟨by omega,
     (hMem5 ..).mpr (.inl ⟨(hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))), by omega, by omega⟩),
     (hMem5 ..).mpr (.inl ⟨(hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))))))), by omega, by omega⟩),
     rfl, rfl, hwP2_N4a_5⟩
  let ev6 := frameOf FrontCopyFanHistory.compareRequests st5 (b1 + 2) (b3 + 2) .dupPos .dupNeg
  let st6 : RefState := ⟨contract nativeSignature st5.net (b1 + 2) (b3 + 2) .dupPos .dupNeg rhsAnn, ev6 :: st5.past⟩
  have hStep6 : RefFire FrontCopyFanHistory.compareRequests st5 ev6 st6 := RefFire.fire hLive6 hRule6
  have wf6 := hStep6.wellFormed wf5
  have hReach6 := hReach5.append (.cons hStep6 .nil)
  have hMem6 : ∀ n tg, (n, tg) ∈ st6.net.nodes ↔ (n, tg) ∈ st5.net.nodes ∧ n ≠ b1 + 2 ∧ n ≠ b3 + 2 := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st5.net (b1 + 2) (b3 + 2) .dupPos .dupNeg rhsAnn).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
  let b6 := st6.net.nextId
  have hb46 : b4 + 3 < b6 := st6.net.lt_nextId_of_mem ((hMem6 ..).mpr ⟨(hMem5 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega⟩)
  have hRet6 : ∀ {x y}, st5.net.HasWire x y → x.away (b1 + 2) (b3 + 2) → y.away (b1 + 2) (b3 + 2) →
      st6.net.HasWire x y := fun h hx hy =>
    wire_retain (i := b1 + 2) (j := b3 + 2) (a := .dupPos) (b := .dupNeg) (rhs := rhsAnn) h hx hy
  have hwL6 : st6.net.HasWire eL (.port b0 0) :=
    hRet6 hwL5 (hAwayOld hEndL heL (.inr (.inr (by omega))) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hwR6 : st6.net.HasWire eR (.port (b0 + 1) 0) :=
    hRet6 hwR5 (hAwayOld hEndR heR (.inr (.inr (by omega))) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hw12L_6 := hRet6 hw12L_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw12R_6 := hRet6 hw12R_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23L_6 := hRet6 hw23L_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23R_6 := hRet6 hw23R_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34L_6 := hRet6 hw34L_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34R_6 := hRet6 hw34R_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw15L_6 := hRet6 hw15L_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw15R_6 := hRet6 hw15R_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw24L_6 : st6.net.HasWire (.port b1 1) (.port b3 1) :=
    wire_splice (k₁ := 0) (k₂ := 2) wf5 hLive6 hTypedAnn hw2L_1_5 hw4L_1_5
      (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
      oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw24R_6 : st6.net.HasWire (.port (b1 + 1) 1) (.port (b3 + 1) 1) :=
    wire_splice (k₁ := 1) (k₂ := 3) wf5 hLive6 hTypedAnn hw2R_1_5 hw4R_1_5
      (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
      oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP5a_N3b_6 := hRet6 hwP5a_N3b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hwP5b_N4b_6 := hRet6 hwP5b_N4b ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw5L_1_6 := hRet6 hw5L_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw5L_2_6 := hRet6 hw5L_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw5R_1_6 := hRet6 hw5R_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw5R_2_6 := hRet6 hw5R_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw3L_2_6 := hRet6 hw3L_2_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw3R_2_6 := hRet6 hw3R_2_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4L_2_6 := hRet6 hw4L_2_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4R_2_6 := hRet6 hw4R_2_5 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hReq5L_6 : FrontCopyFanHistory.requestAt st6 b4 = some (FrontCopyFanHistory.copied dF.asFront d5 false) :=
    (requestAt_step_old ct hReach5 hStep6 (by change b4 < b5; omega) (by change b4 ≠ b1 + 2; omega) (by change b4 ≠ b3 + 2; omega)).trans hReq5L_5
  have hReq5R_6 : FrontCopyFanHistory.requestAt st6 (b4 + 1) = some (FrontCopyFanHistory.copied dF.asFront d5 true) :=
    (requestAt_step_old ct hReach5 hStep6 (by change b4 + 1 < b5; omega) (by change b4 + 1 ≠ b1 + 2; omega) (by change b4 + 1 ≠ b3 + 2; omega)).trans hReq5R_5
  have hReqP5a_6 : FrontCopyFanHistory.requestAt st6 (b4 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach5 hStep6 (by change b4 + 2 < b5; omega) (by change b4 + 2 ≠ b1 + 2; omega) (by change b4 + 2 ≠ b3 + 2; omega)).trans hReqP5a_5
  have hReqP5b_6 : FrontCopyFanHistory.requestAt st6 (b4 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach5 hStep6 (by change b4 + 3 < b5; omega) (by change b4 + 3 ≠ b1 + 2; omega) (by change b4 + 3 ≠ b3 + 2; omega)).trans hReqP5b_5
  have hReqN3b_6 : FrontCopyFanHistory.requestAt st6 (b2 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach5 hStep6 (by change b2 + 3 < b5; omega) (by change b2 + 3 ≠ b1 + 2; omega) (by change b2 + 3 ≠ b3 + 2; omega)).trans hReqN3b_5
  have hReqN4b_6 : FrontCopyFanHistory.requestAt st6 (b3 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach5 hStep6 (by change b3 + 3 < b5; omega) (by change b3 + 3 ≠ b1 + 2; omega) (by change b3 + 3 ≠ b3 + 2; omega)).trans hReqN4b_5
  -- Step 7 (ANN 2): (b4 + 2, .dupPos) × (b2 + 3, .dupNeg)
  have hCmp7 : FrontCopyFanHistory.compareRequests st6 (b4 + 2) (b2 + 3) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP5a_6, hReqN3b_6]
  have hRule7 : nativeRhs (FrontCopyFanHistory.compareRequests st6 (b4 + 2) (b2 + 3)) .dupPos .dupNeg = some rhsAnn := by
    rw [hCmp7]; rfl
  have hLive7 : ActiveAt nativeSignature st6.net (b4 + 2) (b2 + 3) .dupPos .dupNeg :=
    ⟨by omega,
     (hMem6 ..).mpr ⟨(hMem5 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by omega, by omega⟩,
     (hMem6 ..).mpr ⟨(hMem5 ..).mpr (.inl ⟨(hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))), by omega, by omega⟩), by omega, by omega⟩,
     rfl, rfl, hwP5a_N3b_6.symm⟩
  let ev7 := frameOf FrontCopyFanHistory.compareRequests st6 (b4 + 2) (b2 + 3) .dupPos .dupNeg
  let st7 : RefState := ⟨contract nativeSignature st6.net (b4 + 2) (b2 + 3) .dupPos .dupNeg rhsAnn, ev7 :: st6.past⟩
  have hStep7 : RefFire FrontCopyFanHistory.compareRequests st6 ev7 st7 := RefFire.fire hLive7 hRule7
  have wf7 := hStep7.wellFormed wf6
  have hReach7 := hReach6.append (.cons hStep7 .nil)
  have hMem7 : ∀ n tg, (n, tg) ∈ st7.net.nodes ↔ (n, tg) ∈ st6.net.nodes ∧ n ≠ b4 + 2 ∧ n ≠ b2 + 3 := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st6.net (b4 + 2) (b2 + 3) .dupPos .dupNeg rhsAnn).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
  let b7 := st7.net.nextId
  have hb47 : b4 + 3 < b7 := st7.net.lt_nextId_of_mem ((hMem7 ..).mpr ⟨(hMem6 ..).mpr ⟨(hMem5 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega⟩, by omega, by omega⟩)
  have hRet7 : ∀ {x y}, st6.net.HasWire x y → x.away (b4 + 2) (b2 + 3) → y.away (b4 + 2) (b2 + 3) →
      st7.net.HasWire x y := fun h hx hy =>
    wire_retain (i := b4 + 2) (j := b2 + 3) (a := .dupPos) (b := .dupNeg) (rhs := rhsAnn) h hx hy
  have hwL7 : st7.net.HasWire eL (.port b0 0) :=
    hRet7 hwL6 (hAwayOld hEndL heL (.inr (.inr (by omega))) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hwR7 : st7.net.HasWire eR (.port (b0 + 1) 0) :=
    hRet7 hwR6 (hAwayOld hEndR heR (.inr (.inr (by omega))) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hw12L_7 := hRet7 hw12L_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw12R_7 := hRet7 hw12R_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23L_7 := hRet7 hw23L_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23R_7 := hRet7 hw23R_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34L_7 := hRet7 hw34L_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34R_7 := hRet7 hw34R_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw24L_7 := hRet7 hw24L_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw24R_7 := hRet7 hw24R_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw15L_7 := hRet7 hw15L_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw15R_7 := hRet7 hw15R_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw53L_7 : st7.net.HasWire (.port b4 1) (.port b2 2) :=
    wire_splice (k₁ := 0) (k₂ := 2) wf6 hLive7 hTypedAnn hw5L_1_6 hw3L_2_6
      (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
      oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw53R_7 : st7.net.HasWire (.port (b4 + 1) 1) (.port (b2 + 1) 2) :=
    wire_splice (k₁ := 1) (k₂ := 3) wf6 hLive7 hTypedAnn hw5R_1_6 hw3R_2_6
      (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
      oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP5b_N4b_7 := hRet7 hwP5b_N4b_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw5L_2_7 := hRet7 hw5L_2_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw5R_2_7 := hRet7 hw5R_2_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4L_2_7 := hRet7 hw4L_2_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw4R_2_7 := hRet7 hw4R_2_6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hReq5L_7 : FrontCopyFanHistory.requestAt st7 b4 = some (FrontCopyFanHistory.copied dF.asFront d5 false) :=
    (requestAt_step_old ct hReach6 hStep7 (by change b4 < b6; omega) (by change b4 ≠ b4 + 2; omega) (by change b4 ≠ b2 + 3; omega)).trans hReq5L_6
  have hReq5R_7 : FrontCopyFanHistory.requestAt st7 (b4 + 1) = some (FrontCopyFanHistory.copied dF.asFront d5 true) :=
    (requestAt_step_old ct hReach6 hStep7 (by change b4 + 1 < b6; omega) (by change b4 + 1 ≠ b4 + 2; omega) (by change b4 + 1 ≠ b2 + 3; omega)).trans hReq5R_6
  have hReqP5b_7 : FrontCopyFanHistory.requestAt st7 (b4 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach6 hStep7 (by change b4 + 3 < b6; omega) (by change b4 + 3 ≠ b4 + 2; omega) (by change b4 + 3 ≠ b2 + 3; omega)).trans hReqP5b_6
  have hReqN4b_7 : FrontCopyFanHistory.requestAt st7 (b3 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach6 hStep7 (by change b3 + 3 < b6; omega) (by change b3 + 3 ≠ b4 + 2; omega) (by change b3 + 3 ≠ b2 + 3; omega)).trans hReqN4b_6
  -- Step 8 (ANN 3): (b4 + 3, .dupPos) × (b3 + 3, .dupNeg)
  have hCmp8 : FrontCopyFanHistory.compareRequests st7 (b4 + 3) (b3 + 3) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP5b_7, hReqN4b_7]
  have hRule8 : nativeRhs (FrontCopyFanHistory.compareRequests st7 (b4 + 3) (b3 + 3)) .dupPos .dupNeg = some rhsAnn := by
    rw [hCmp8]; rfl
  have hLive8 : ActiveAt nativeSignature st7.net (b4 + 3) (b3 + 3) .dupPos .dupNeg :=
    ⟨by omega,
     (hMem7 ..).mpr ⟨(hMem6 ..).mpr ⟨(hMem5 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega⟩, by omega, by omega⟩,
     (hMem7 ..).mpr ⟨(hMem6 ..).mpr ⟨(hMem5 ..).mpr (.inl ⟨(hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))))))))))), by omega, by omega⟩), by omega, by omega⟩, by omega, by omega⟩,
     rfl, rfl, hwP5b_N4b_7.symm⟩
  let ev8 := frameOf FrontCopyFanHistory.compareRequests st7 (b4 + 3) (b3 + 3) .dupPos .dupNeg
  let st8 : RefState := ⟨contract nativeSignature st7.net (b4 + 3) (b3 + 3) .dupPos .dupNeg rhsAnn, ev8 :: st7.past⟩
  have hStep8 : RefFire FrontCopyFanHistory.compareRequests st7 ev8 st8 := RefFire.fire hLive8 hRule8
  let embL : Nat → Nat := fun j =>
    if j = 1 then b0 else if j = 2 then b1 else if j = 3 then b2 else if j = 4 then b3 else b4
  let embR : Nat → Nat := fun j =>
    if j = 1 then b0 + 1 else if j = 2 then b1 + 1 else if j = 3 then b2 + 1 else if j = 4 then b3 + 1 else b4 + 1
  have hMem8 : ∀ n tg, (n, tg) ∈ st8.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ f ∧ ¬ DupCombinator.owns .church2 emb n) ∨
      (∃ j, 1 ≤ j ∧ j ≤ 5 ∧ n = embL j ∧ tg = DupCombinator.tagAt .church2 j) ∨
      (∃ j, 1 ≤ j ∧ j ≤ 5 ∧ n = embR j ∧ tg = DupCombinator.tagAt .church2 j) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st7.net (b4 + 3) (b3 + 3) .dupPos .dupNeg rhsAnn).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((n, tg) ∈ st7.net.nodes ∧ n ≠ b4 + 3 ∧ n ≠ b3 + 3) ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · rw [hMem7, hMem6, hMem5, hMem4All]
      rintro ⟨⟨⟨(hOld | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩), h6a, h6b⟩, h7a, h7b⟩, h8a, h8b⟩
      · rcases hOld with ⟨h4, h5a, h5b⟩
        rcases h4 with ⟨hm, hnf, h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact .inl ⟨hm, hnf, fun ⟨j, hj1, hj2, hEq⟩ => by
            simp only [DupCombinator.size] at hj2
            have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact h1 hEq
            · exact h2 hEq
            · exact h3 hEq
            · exact h4 hEq
            · exact h5b hEq⟩
        · exact .inr (.inl ⟨1, by omega, by omega, rfl, rfl⟩)
        · exact .inr (.inr ⟨1, by omega, by omega, rfl, rfl⟩)
        · exact False.elim (h5a rfl)
        · exact .inr (.inl ⟨2, by omega, by omega, rfl, rfl⟩)
        · exact .inr (.inr ⟨2, by omega, by omega, rfl, rfl⟩)
        · exact False.elim (h6a rfl)
        · exact .inr (.inl ⟨3, by omega, by omega, rfl, rfl⟩)
        · exact .inr (.inr ⟨3, by omega, by omega, rfl, rfl⟩)
        · exact False.elim (h7b rfl)
        · exact .inr (.inl ⟨4, by omega, by omega, rfl, rfl⟩)
        · exact .inr (.inr ⟨4, by omega, by omega, rfl, rfl⟩)
        · exact False.elim (h6b rfl)
        · exact False.elim (h8b rfl)
      · exact .inr (.inl ⟨5, by omega, by omega, rfl, rfl⟩)
      · exact .inr (.inr ⟨5, by omega, by omega, rfl, rfl⟩)
      · exact False.elim (h7a rfl)
      · exact False.elim (h8a rfl)
    · rintro (⟨hm, hnf, hown⟩ | ⟨j, hj1, hj2, hEqN, hEqT⟩ | ⟨j, hj1, hj2, hEqN, hEqT⟩)
      · have hlt : n < b0 := hb0Eq ▸ st.net.lt_nextId_of_mem hm
        have hne1 : n ≠ emb 1 := fun h => hown ⟨1, by omega, by decide, h⟩
        have hne2 : n ≠ emb 2 := fun h => hown ⟨2, by omega, by decide, h⟩
        have hne3 : n ≠ emb 3 := fun h => hown ⟨3, by omega, by decide, h⟩
        have hne4 : n ≠ emb 4 := fun h => hown ⟨4, by omega, by decide, h⟩
        have hne5 : n ≠ emb 5 := fun h => hown ⟨5, by omega, by decide, h⟩
        have h4 : (n, tg) ∈ st4.net.nodes := (hMem4All ..).mpr (.inl ⟨hm, hnf, hne1, hne2, hne3, hne4⟩)
        have h5 : (n, tg) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, hne5⟩)
        have h6 : (n, tg) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
        exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
      · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · rw [hEqN, hEqT]; simp only [embL, DupCombinator.tagAt, ↓reduceIte]
          have h4 : (b0, Tag.lam) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inl ⟨rfl, rfl⟩))
          have h5 : (b0, Tag.lam) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b0, Tag.lam) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embL, DupCombinator.tagAt, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          have h4 : (b1, Tag.lam) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
          have h5 : (b1, Tag.lam) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b1, Tag.lam) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embL, DupCombinator.tagAt, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          have h4 : (b2, Tag.lapp) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))
          have h5 : (b2, Tag.lapp) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b2, Tag.lapp) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embL, DupCombinator.tagAt, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
          have h4 : (b3, Tag.lapp) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))))
          have h5 : (b3, Tag.lapp) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b3, Tag.lapp) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embL, DupCombinator.tagAt, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
          have h5 : (b4, Tag.dupNeg) ∈ st5.net.nodes := (hMem5 ..).mpr (.inr (.inl ⟨rfl, rfl⟩))
          have h6 : (b4, Tag.dupNeg) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
      · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · rw [hEqN, hEqT]; simp only [embR, DupCombinator.tagAt, ↓reduceIte]
          have h4 : (b0 + 1, Tag.lam) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
          have h5 : (b0 + 1, Tag.lam) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b0 + 1, Tag.lam) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embR, DupCombinator.tagAt, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          have h4 : (b1 + 1, Tag.lam) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
          have h5 : (b1 + 1, Tag.lam) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b1 + 1, Tag.lam) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embR, DupCombinator.tagAt, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          have h4 : (b2 + 1, Tag.lapp) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))
          have h5 : (b2 + 1, Tag.lapp) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b2 + 1, Tag.lapp) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embR, DupCombinator.tagAt, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
          have h4 : (b3 + 1, Tag.lapp) ∈ st4.net.nodes := (hMem4All ..).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))))))
          have h5 : (b3 + 1, Tag.lapp) ∈ st5.net.nodes := (hMem5 ..).mpr (.inl ⟨h4, by omega, by omega⟩)
          have h6 : (b3 + 1, Tag.lapp) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
        · rw [hEqN, hEqT]; simp only [embR, DupCombinator.tagAt, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte]
          have h5 : (b4 + 1, Tag.dupNeg) ∈ st5.net.nodes := (hMem5 ..).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
          have h6 : (b4 + 1, Tag.dupNeg) ∈ st6.net.nodes := (hMem6 ..).mpr ⟨h5, by omega, by omega⟩
          exact ⟨(hMem7 ..).mpr ⟨h6, by omega, by omega⟩, by omega, by omega⟩
  have hReq5L_8 : FrontCopyFanHistory.requestAt st8 b4 = some (FrontCopyFanHistory.copied dF.asFront d5 false) :=
    (requestAt_step_old ct hReach7 hStep8 (by change b4 < b7; omega) (by change b4 ≠ b4 + 3; omega) (by change b4 ≠ b3 + 3; omega)).trans hReq5L_7
  have hReq5R_8 : FrontCopyFanHistory.requestAt st8 (b4 + 1) = some (FrontCopyFanHistory.copied dF.asFront d5 true) :=
    (requestAt_step_old ct hReach7 hStep8 (by change b4 + 1 < b7; omega) (by change b4 + 1 ≠ b4 + 3; omega) (by change b4 + 1 ≠ b3 + 3; omega)).trans hReq5R_7
  have hEmbFacts := church2_emb_facts b0 b1 b2 b3 b4 (by omega) (by omega) (by omega) (by omega)
  have hL1 : embL 1 = b0 := rfl
  have hL2 : embL 2 = b1 := rfl
  have hL3 : embL 3 = b2 := rfl
  have hL4 : embL 4 = b3 := rfl
  have hL5 : embL 5 = b4 := rfl
  have hR1 : embR 1 = b0 + 1 := rfl
  have hR2 : embR 2 = b1 + 1 := rfl
  have hR3 : embR 3 = b2 + 1 := rfl
  have hR4 : embR 4 = b3 + 1 := rfl
  have hR5 : embR 5 = b4 + 1 := rfl
  have hRet8 : ∀ {x y}, st7.net.HasWire x y → x.away (b4 + 3) (b3 + 3) → y.away (b4 + 3) (b3 + 3) →
      st8.net.HasWire x y := fun h hx hy =>
    wire_retain (i := b4 + 3) (j := b3 + 3) (a := .dupPos) (b := .dupNeg) (rhs := rhsAnn) h hx hy
  have hLiveL : CopyLive .church2 st8 embL eL (some (FrontCopyFanHistory.copied dF.asFront d5 false)) := by
    refine ⟨hEmbFacts.1,
      (hMem8 ..).mpr (.inr (.inl ⟨1, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inl ⟨2, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inl ⟨3, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inl ⟨4, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inl ⟨5, by omega, by omega, rfl, rfl⟩)),
      hReq5L_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hL1]; exact hRet8 hwL7 (hAwayOld hEndL heL (.inr (.inr (by omega))) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
    · rw [hL1, hL2]; exact hRet8 hw12L_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hL2, hL3]; exact hRet8 hw23L_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hL3, hL4]; exact hRet8 hw34L_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hL2, hL4]; exact hRet8 hw24L_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hL1, hL5]; exact hRet8 hw15L_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hL5, hL3]; exact hRet8 hw53L_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hL5, hL4]
      exact wire_splice (k₁ := 0) (k₂ := 2) wf7 hLive8 hTypedAnn hw5L_2_7 hw4L_2_7
        (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
        oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide)
        (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hLiveR : CopyLive .church2 st8 embR eR (some (FrontCopyFanHistory.copied dF.asFront d5 true)) := by
    refine ⟨hEmbFacts.2.1,
      (hMem8 ..).mpr (.inr (.inr ⟨1, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inr ⟨2, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inr ⟨3, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inr ⟨4, by omega, by omega, rfl, rfl⟩)),
      (hMem8 ..).mpr (.inr (.inr ⟨5, by omega, by omega, rfl, rfl⟩)),
      hReq5R_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR1]; exact hRet8 hwR7 (hAwayOld hEndR heR (.inr (.inr (by omega))) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
    · rw [hR1, hR2]; exact hRet8 hw12R_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hR2, hR3]; exact hRet8 hw23R_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hR3, hR4]; exact hRet8 hw34R_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hR2, hR4]; exact hRet8 hw24R_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hR1, hR5]; exact hRet8 hw15R_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hR5, hR3]; exact hRet8 hw53R_7 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · rw [hR5, hR4]
      exact wire_splice (k₁ := 1) (k₂ := 3) wf7 hLive8 hTypedAnn hw5R_2_7 hw4R_2_7
        (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_outer_of_away ⟨by omega, by omega⟩)
        oldEnd_pos_socket (oldEnd_neg_socket (by omega)) (by decide)
        (by intro h; have := (Endpoint.port.inj h).1; omega)
  refine ⟨⟨fs4 ++ [ev5, ev6, ev7, ev8], st8, embL, embR,
    hTr4.append (.cons hStep5 (.cons hStep6 (.cons hStep7 (.cons hStep8 .nil)))),
    by simp [hLen4],
    by rw [List.countP_append, List.countP_eq_length_filter, hComm4]; simp [ev5, ev6, ev7, ev8, frameOf, actionOf, hCmp5, hCmp6, hCmp7, hCmp8],
    by rw [List.countP_append, List.countP_eq_length_filter, hAnn4]; simp [ev5, ev6, ev7, ev8, frameOf, actionOf, hCmp5, hCmp6, hCmp7, hCmp8],
    fun j hj1 hj2 => hb0Eq ▸ hEmbFacts.2.2.2.1 j hj1 hj2,
    fun j hj1 hj2 => hb0Eq ▸ hEmbFacts.2.2.2.2 j hj1 hj2,
    hEmbFacts.2.2.1,
    hMem8, hLiveL, hLiveR, ?_, ?_⟩⟩
  · -- extWire
    intro x y hx hy hxy
    have hEx := end_of_hasWire hxy
    have hEy := end_of_hasWire hxy.symm
    have r4 := hExtWire4 x y hx hy hxy
    have r5 := hRet5 r4
      (hAwayOld hEx hx (.inr (.inr (by omega))) (.inr (.inl ⟨5, by omega, by decide, rfl⟩)))
      (hAwayOld hEy hy (.inr (.inr (by omega))) (.inr (.inl ⟨5, by omega, by decide, rfl⟩)))
    have r6 := hRet6 r5
      (hAwayOld hEx hx (.inr (.inr (by omega))) (.inr (.inr (by omega))))
      (hAwayOld hEy hy (.inr (.inr (by omega))) (.inr (.inr (by omega))))
    have r7 := hRet7 r6
      (hAwayOld hEx hx (.inr (.inr (by omega))) (.inr (.inr (by omega))))
      (hAwayOld hEy hy (.inr (.inr (by omega))) (.inr (.inr (by omega))))
    exact hRet8 r7
      (hAwayOld hEx hx (.inr (.inr (by omega))) (.inr (.inr (by omega))))
      (hAwayOld hEy hy (.inr (.inr (by omega))) (.inr (.inr (by omega))))
  · -- extReq
    intro n hlt hnf hnown
    have hne5 : n ≠ emb 5 := fun h => hnown ⟨5, by omega, by decide, h⟩
    have hlt0 : n < b0 := hb0Eq ▸ hlt
    rw [requestAt_step_old ct hReach7 hStep8 (by change n < b7; omega) (by change n ≠ b4 + 3; omega) (by change n ≠ b3 + 3; omega),
        requestAt_step_old ct hReach6 hStep7 (by change n < b6; omega) (by change n ≠ b4 + 2; omega) (by change n ≠ b2 + 3; omega),
        requestAt_step_old ct hReach5 hStep6 (by change n < b5; omega) (by change n ≠ b1 + 2; omega) (by change n ≠ b3 + 2; omega),
        requestAt_step_old ct hReach4 hStep5 (by change n < st4.net.nextId; omega) (by change n ≠ b0 + 2; omega) hne5,
        hExtReq4 n hlt hnf hnown]

/-- 8-step 1-fork copy gadget for `church 2` (4 spreads, 1 genuine `COMM`, 3 `ANN`s),
    tracking exact `FrontCopyFanHistory.copied` descriptor narrowing on `church 2`'s internal fork! -/
private theorem copy_step_church2 {t : Term} (ct : t.Closed)
    {fs₀ : List Frame} {st : RefState}
    (hReach : Trace (RefFire FrontCopyFanHistory.compareRequests) fs₀ (refInit allLAPP t) st)
    {f : Nat} {emb : Nat → Nat} {eL eR : Endpoint} {dF d5 : ResidualRequests.Descriptor}
    (hfMem : (f, Tag.dupNeg) ∈ st.net.nodes)
    (hfReq : FrontCopyFanHistory.requestAt st f = some dF)
    (hwL : st.net.HasWire (.port f 1) eL) (hwR : st.net.HasWire (.port f 2) eR)
    (hLive : CopyLive .church2 st emb (.port f 0) (some d5))
    (hNeF : ¬ DupCombinator.owns .church2 emb f)
    (hDiffOwn : dF.owner ≠ d5.owner)
    (heL : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) eL)
    (heR : EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) eR) :
    Nonempty (CopyStepResult .church2 st f emb eL eR dF (some d5)) := by
  have wf0 := reference_compiled_wellFormed ct hReach.steps
  obtain ⟨hInj, hm1, hm2, hm3, hm4, hm5, hReq5, hw01, hw12, hw23, hw34, hw24, hw15, hw53, hw54⟩ := hLive
  have hNe : ∀ i j, 1 ≤ i → i ≤ 5 → 1 ≤ j → j ≤ 5 → i ≠ j → emb i ≠ emb j :=
    fun i j hi1 hi2 hj1 hj2 hne hEq => hne (hInj i j hi1 hi2 hj1 hj2 hEq)
  have hFne : ∀ i, 1 ≤ i → i ≤ 5 → emb i ≠ f := fun i hi1 hi2 h => hNeF ⟨i, hi1, hi2, h.symm⟩
  let b0 := st.net.nextId
  have hlt1 : emb 1 < b0 := st.net.lt_nextId_of_mem hm1
  have hlt2 : emb 2 < b0 := st.net.lt_nextId_of_mem hm2
  have hlt3 : emb 3 < b0 := st.net.lt_nextId_of_mem hm3
  have hlt4 : emb 4 < b0 := st.net.lt_nextId_of_mem hm4
  have hlt5 : emb 5 < b0 := st.net.lt_nextId_of_mem hm5
  have hltF : f < b0 := st.net.lt_nextId_of_mem hfMem
  let rhsLam := (nativeRhs false .lam .dupNeg).getD default
  let rhsLapp := (nativeRhs false .lapp .dupNeg).getD default
  let rhsComm := (nativeRhs false .dupPos .dupNeg).getD default
  let rhsAnn := (nativeRhs true .dupPos .dupNeg).getD default
  have hRuleLam : ∀ bit, nativeRhs bit .lam .dupNeg = some rhsLam := fun bit => by cases bit <;> rfl
  have hRuleLapp : ∀ bit, nativeRhs bit .lapp .dupNeg = some rhsLapp := fun bit => by cases bit <;> rfl
  have hTypedLam := nativeRhs_valid .lam .dupNeg false rhsLam (hRuleLam false)
  have hTypedLapp := nativeRhs_valid .lapp .dupNeg false rhsLapp (hRuleLapp false)
  have hTypedComm := nativeRhs_valid .dupPos .dupNeg false rhsComm rfl
  have hTypedAnn := nativeRhs_valid .dupPos .dupNeg true rhsAnn rfl
  have hEndL := end_of_hasWire hwL.symm
  have hEndR := end_of_hasWire hwR.symm
  -- Helper: endpoint away from any two targets when `e` is old and away from `f, emb 1..5`.
  have hAwayOld : ∀ {e : Endpoint} {u v : Nat}, e ∈ FanNativeWires.ends st.net.wires →
      EndAwayPred (fun m => m = f ∨ DupCombinator.owns .church2 emb m) e →
      (u = f ∨ DupCombinator.owns .church2 emb u ∨ b0 ≤ u) →
      (v = f ∨ DupCombinator.owns .church2 emb v ∨ b0 ≤ v) → e.away u v := by
    intro e u v he hp hu hv; cases e with
    | pin _ => trivial
    | port m _ =>
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
      have hlt := st.net.lt_nextId_of_mem hm
      refine ⟨?_, ?_⟩
      · rintro rfl; rcases hu with rfl | hown | hge
        · exact hp (.inl rfl)
        · exact hp (.inr hown)
        · omega
      · rintro rfl; rcases hv with rfl | hown | hge
        · exact hp (.inl rfl)
        · exact hp (.inr hown)
        · omega
  -- Step 1: (emb 1, .lam) × (f, .dupNeg) → b0+0 (.lam), b0+1 (.lam), b0+2 (.dupPos), b0+3 (.dupNeg)
  have hLive1 : ActiveAt nativeSignature st.net (emb 1) f .lam .dupNeg :=
    ⟨hFne 1 (by omega) (by omega), hm1, hfMem, rfl, rfl, hw01.symm⟩
  let ev1 := frameOf FrontCopyFanHistory.compareRequests st (emb 1) f .lam .dupNeg
  let st1 : RefState := ⟨contract nativeSignature st.net (emb 1) f .lam .dupNeg rhsLam, ev1 :: st.past⟩
  have hStep1 : RefFire FrontCopyFanHistory.compareRequests st ev1 st1 := RefFire.fire hLive1 (hRuleLam _)
  have wf1 := hStep1.wellFormed wf0
  have hReach1 := hReach.append (.cons hStep1 .nil)
  have hMem1 : ∀ n tg, (n, tg) ∈ st1.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ emb 1 ∧ n ≠ f) ∨
      (n = b0 ∧ tg = .lam) ∨ (n = b0 + 1 ∧ tg = .lam) ∨
      (n = b0 + 2 ∧ tg = .dupPos) ∨ (n = b0 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st.net (emb 1) f .lam .dupNeg rhsLam).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] ∧ n = b0 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b1 := st1.net.nextId
  have hb01 : b0 + 3 < b1 := st1.net.lt_nextId_of_mem ((hMem1 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hwL1 : st1.net.HasWire eL (.port b0 0) :=
    wire_plug wf0 hLive1 hTypedLam hwL.symm
      (oldEnd_outer_of_away (hAwayOld hEndL heL (.inr (.inl ⟨1, by omega, by decide, rfl⟩)) (.inl rfl)))
      (by simp [oldEnd, (hFne 1 (by omega) (by omega)).symm, nativeSignature, Tag.aux]) (k := 2) (n := 0) (s := 0) (by decide) (end_ne_fresh wf0 hEndL)
  have hwR1 : st1.net.HasWire eR (.port (b0 + 1) 0) :=
    wire_plug wf0 hLive1 hTypedLam hwR.symm
      (oldEnd_outer_of_away (hAwayOld hEndR heR (.inr (.inl ⟨1, by omega, by decide, rfl⟩)) (.inl rfl)))
      (by simp [oldEnd, (hFne 1 (by omega) (by omega)).symm, nativeSignature, Tag.aux]) (k := 3) (n := 1) (s := 0) (by decide) (end_ne_fresh wf0 hEndR)
  have hwP1_5 : st1.net.HasWire (.port (emb 5) 0) (.port (b0 + 2) 0) :=
    wire_plug wf0 hLive1 hTypedLam hw15.symm
      (oldEnd_outer_of_away ⟨hNe 5 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 5 (by omega) (by omega)⟩)
      (by simp [oldEnd]) (k := 0) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwN1_2 : st1.net.HasWire (.port (emb 2) 0) (.port (b0 + 3) 0) :=
    wire_plug wf0 hLive1 hTypedLam hw12.symm
      (oldEnd_outer_of_away ⟨hNe 2 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 2 (by omega) (by omega)⟩)
      (by simp [oldEnd]) (k := 1) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw1L_1 : st1.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hw1L_2 : st1.net.HasWire (.port b0 2) (.port (b0 + 3) 1) := wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hw1R_1 : st1.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hw1R_2 : st1.net.HasWire (.port (b0 + 1) 2) (.port (b0 + 3) 2) := wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf0 hLive1 hTypedLam (by decide) (.inl (by omega))
  have hw23_1 : st1.net.HasWire (.port (emb 2) 2) (.port (emb 3) 0) :=
    wire_retain hw23 ⟨hNe 2 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 2 (by omega) (by omega)⟩
      ⟨hNe 3 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 3 (by omega) (by omega)⟩
  have hw34_1 : st1.net.HasWire (.port (emb 3) 1) (.port (emb 4) 0) :=
    wire_retain hw34 ⟨hNe 3 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 3 (by omega) (by omega)⟩
      ⟨hNe 4 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 4 (by omega) (by omega)⟩
  have hw24_1 : st1.net.HasWire (.port (emb 2) 1) (.port (emb 4) 1) :=
    wire_retain hw24 ⟨hNe 2 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 2 (by omega) (by omega)⟩
      ⟨hNe 4 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 4 (by omega) (by omega)⟩
  have hw53_1 : st1.net.HasWire (.port (emb 5) 1) (.port (emb 3) 2) :=
    wire_retain hw53 ⟨hNe 5 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 5 (by omega) (by omega)⟩
      ⟨hNe 3 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 3 (by omega) (by omega)⟩
  have hw54_1 : st1.net.HasWire (.port (emb 5) 2) (.port (emb 4) 2) :=
    wire_retain hw54 ⟨hNe 5 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 5 (by omega) (by omega)⟩
      ⟨hNe 4 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 4 (by omega) (by omega)⟩
  have hReqP1_1 : FrontCopyFanHistory.requestAt st1 (b0 + 2) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach hStep1, hfReq]; rfl
  have hReqN1_1 : FrontCopyFanHistory.requestAt st1 (b0 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach hStep1, hfReq]; rfl
  have hReq5_1 : FrontCopyFanHistory.requestAt st1 (emb 5) = some d5 :=
    (requestAt_step_old ct hReach hStep1 hlt5 (hNe 5 1 (by omega) (by omega) (by omega) (by omega) (by omega)) (hFne 5 (by omega) (by omega))).trans hReq5
  -- Step 2: (emb 2, .lam) × (b0 + 3, .dupNeg) → b1+0 (.lam), b1+1 (.lam), b1+2 (.dupPos), b1+3 (.dupNeg)
  have hLive2 : ActiveAt nativeSignature st1.net (emb 2) (b0 + 3) .lam .dupNeg :=
    ⟨by omega, (hMem1 ..).mpr (.inl ⟨hm2, hNe 2 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 2 (by omega) (by omega)⟩),
     (hMem1 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), rfl, rfl, hwN1_2⟩
  let ev2 := frameOf FrontCopyFanHistory.compareRequests st1 (emb 2) (b0 + 3) .lam .dupNeg
  let st2 : RefState := ⟨contract nativeSignature st1.net (emb 2) (b0 + 3) .lam .dupNeg rhsLam, ev2 :: st1.past⟩
  have hStep2 : RefFire FrontCopyFanHistory.compareRequests st1 ev2 st2 := RefFire.fire hLive2 (hRuleLam _)
  have wf2 := hStep2.wellFormed wf1
  have hReach2 := hReach1.append (.cons hStep2 .nil)
  have hMem2 : ∀ n tg, (n, tg) ∈ st2.net.nodes ↔
      ((n, tg) ∈ st1.net.nodes ∧ n ≠ emb 2 ∧ n ≠ b0 + 3) ∨
      (n = b1 ∧ tg = .lam) ∨ (n = b1 + 1 ∧ tg = .lam) ∨
      (n = b1 + 2 ∧ tg = .dupPos) ∨ (n = b1 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st1.net (emb 2) (b0 + 3) .lam .dupNeg rhsLam).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] ∧ n = b1 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b2 := st2.net.nextId
  have hb12 : b1 + 3 < b2 := st2.net.lt_nextId_of_mem ((hMem2 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hwL2 : st2.net.HasWire eL (.port b0 0) :=
    wire_retain hwL1 (hAwayOld hEndL heL (.inr (.inl ⟨2, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hwR2 : st2.net.HasWire eR (.port (b0 + 1) 0) :=
    wire_retain hwR1 (hAwayOld hEndR heR (.inr (.inl ⟨2, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hw12L_2 : st2.net.HasWire (.port b0 2) (.port b1 0) :=
    wire_plug wf1 hLive2 hTypedLam hw1L_2 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 2) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw12R_2 : st2.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0) :=
    wire_plug wf1 hLive2 hTypedLam hw1R_2 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 3) (n := 1) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP2_4 : st2.net.HasWire (.port (emb 4) 1) (.port (b1 + 2) 0) :=
    wire_plug wf1 hLive2 hTypedLam hw24_1.symm
      (oldEnd_outer_of_away ⟨hNe 4 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩)
      (by simp [oldEnd]) (k := 0) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwN2_3 : st2.net.HasWire (.port (emb 3) 0) (.port (b1 + 3) 0) :=
    wire_plug wf1 hLive2 hTypedLam hw23_1.symm
      (oldEnd_outer_of_away ⟨hNe 3 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩)
      (by simp [oldEnd]) (k := 1) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw2L_1 : st2.net.HasWire (.port b1 1) (.port (b1 + 2) 1) := wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hw2L_2 : st2.net.HasWire (.port b1 2) (.port (b1 + 3) 1) := wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hw2R_1 : st2.net.HasWire (.port (b1 + 1) 1) (.port (b1 + 2) 2) := wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hw2R_2 : st2.net.HasWire (.port (b1 + 1) 2) (.port (b1 + 3) 2) := wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf1 hLive2 hTypedLam (by decide) (.inl (by omega))
  have hwP1_5_2 : st2.net.HasWire (.port (emb 5) 0) (.port (b0 + 2) 0) :=
    wire_retain hwP1_5 ⟨hNe 5 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩ ⟨by omega, by omega⟩
  have hw1L_1_2 : st2.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_retain hw1L_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw1R_1_2 : st2.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_retain hw1R_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34_2 : st2.net.HasWire (.port (emb 3) 1) (.port (emb 4) 0) :=
    wire_retain hw34_1 ⟨hNe 3 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
      ⟨hNe 4 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hw53_2 : st2.net.HasWire (.port (emb 5) 1) (.port (emb 3) 2) :=
    wire_retain hw53_1 ⟨hNe 5 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
      ⟨hNe 3 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hw54_2 : st2.net.HasWire (.port (emb 5) 2) (.port (emb 4) 2) :=
    wire_retain hw54_1 ⟨hNe 5 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
      ⟨hNe 4 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hReqP1_2 : FrontCopyFanHistory.requestAt st2 (b0 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach1 hStep2 (by change b0 + 2 < b1; omega) (by change b0 + 2 ≠ emb 2; omega) (by change b0 + 2 ≠ b0 + 3; omega)).trans hReqP1_1
  have hReqP2_2 : FrontCopyFanHistory.requestAt st2 (b1 + 2) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach1 hStep2, hReqN1_1]; rfl
  have hReqN2_2 : FrontCopyFanHistory.requestAt st2 (b1 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach1 hStep2, hReqN1_1]; rfl
  have hReq5_2 : FrontCopyFanHistory.requestAt st2 (emb 5) = some d5 :=
    (requestAt_step_old ct hReach1 hStep2 (by change emb 5 < b1; omega) (hNe 5 2 (by omega) (by omega) (by omega) (by omega) (by omega)) (by change emb 5 ≠ b0 + 3; omega)).trans hReq5_1
  -- Step 3: (emb 3, .lapp) × (b1 + 3, .dupNeg) → b2+0 (.lapp), b2+1 (.lapp), b2+2 (.dupNeg), b2+3 (.dupNeg)
  have hLive3 : ActiveAt nativeSignature st2.net (emb 3) (b1 + 3) .lapp .dupNeg :=
    ⟨by omega,
     (hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inl ⟨hm3, hNe 3 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 3 (by omega) (by omega)⟩),
       hNe 3 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩),
     (hMem2 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), rfl, rfl, hwN2_3⟩
  let ev3 := frameOf FrontCopyFanHistory.compareRequests st2 (emb 3) (b1 + 3) .lapp .dupNeg
  let st3 : RefState := ⟨contract nativeSignature st2.net (emb 3) (b1 + 3) .lapp .dupNeg rhsLapp, ev3 :: st2.past⟩
  have hStep3 : RefFire FrontCopyFanHistory.compareRequests st2 ev3 st3 := RefFire.fire hLive3 (hRuleLapp _)
  have wf3 := hStep3.wellFormed wf2
  have hReach3 := hReach2.append (.cons hStep3 .nil)
  have hMem3 : ∀ n tg, (n, tg) ∈ st3.net.nodes ↔
      ((n, tg) ∈ st2.net.nodes ∧ n ≠ emb 3 ∧ n ≠ b1 + 3) ∨
      (n = b2 ∧ tg = .lapp) ∨ (n = b2 + 1 ∧ tg = .lapp) ∨
      (n = b2 + 2 ∧ tg = .dupNeg) ∨ (n = b2 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st2.net (emb 3) (b1 + 3) .lapp .dupNeg rhsLapp).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lapp), (1, .lapp), (2, .dupNeg), (3, .dupNeg)] ∧ n = b2 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b3 := st3.net.nextId
  have hb23 : b2 + 3 < b3 := st3.net.lt_nextId_of_mem ((hMem3 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hwL3 : st3.net.HasWire eL (.port b0 0) :=
    wire_retain hwL2 (hAwayOld hEndL heL (.inr (.inl ⟨3, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hwR3 : st3.net.HasWire eR (.port (b0 + 1) 0) :=
    wire_retain hwR2 (hAwayOld hEndR heR (.inr (.inl ⟨3, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hw12L_3 : st3.net.HasWire (.port b0 2) (.port b1 0) := wire_retain hw12L_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw12R_3 : st3.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0) := wire_retain hw12R_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23L_3 : st3.net.HasWire (.port b1 2) (.port b2 0) :=
    wire_plug wf2 hLive3 hTypedLapp hw2L_2 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 2) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw23R_3 : st3.net.HasWire (.port (b1 + 1) 2) (.port (b2 + 1) 0) :=
    wire_plug wf2 hLive3 hTypedLapp hw2R_2 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 3) (n := 1) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwN3a_4 : st3.net.HasWire (.port (emb 4) 0) (.port (b2 + 2) 0) :=
    wire_plug wf2 hLive3 hTypedLapp hw34_2.symm
      (oldEnd_outer_of_away ⟨hNe 4 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩)
      (by simp [oldEnd]) (k := 0) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwN3b_5 : st3.net.HasWire (.port (emb 5) 1) (.port (b2 + 3) 0) :=
    wire_plug wf2 hLive3 hTypedLapp hw53_2
      (oldEnd_outer_of_away ⟨hNe 5 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩)
      (by simp [oldEnd]) (k := 1) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw3L_1 : st3.net.HasWire (.port b2 1) (.port (b2 + 2) 1) := wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf2 hLive3 hTypedLapp (by decide) (.inl (by omega))
  have hw3L_2 : st3.net.HasWire (.port b2 2) (.port (b2 + 3) 1) := wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf2 hLive3 hTypedLapp (by decide) (.inl (by omega))
  have hw3R_1 : st3.net.HasWire (.port (b2 + 1) 1) (.port (b2 + 2) 2) := wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf2 hLive3 hTypedLapp (by decide) (.inl (by omega))
  have hw3R_2 : st3.net.HasWire (.port (b2 + 1) 2) (.port (b2 + 3) 2) := wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf2 hLive3 hTypedLapp (by decide) (.inl (by omega))
  have hwP1_5_3 : st3.net.HasWire (.port (emb 5) 0) (.port (b0 + 2) 0) :=
    wire_retain hwP1_5_2 ⟨hNe 5 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩ ⟨by omega, by omega⟩
  have hw1L_1_3 : st3.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_retain hw1L_1_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw1R_1_3 : st3.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_retain hw1R_1_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hwP2_4_3 : st3.net.HasWire (.port (emb 4) 1) (.port (b1 + 2) 0) :=
    wire_retain hwP2_4 ⟨hNe 4 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩ ⟨by omega, by omega⟩
  have hw2L_1_3 : st3.net.HasWire (.port b1 1) (.port (b1 + 2) 1) := wire_retain hw2L_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2R_1_3 : st3.net.HasWire (.port (b1 + 1) 1) (.port (b1 + 2) 2) := wire_retain hw2R_1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw54_3 : st3.net.HasWire (.port (emb 5) 2) (.port (emb 4) 2) :=
    wire_retain hw54_2 ⟨hNe 5 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
      ⟨hNe 4 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hReqP1_3 : FrontCopyFanHistory.requestAt st3 (b0 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach2 hStep3 (by change b0 + 2 < b2; omega) (by change b0 + 2 ≠ emb 3; omega) (by change b0 + 2 ≠ b1 + 3; omega)).trans hReqP1_2
  have hReqP2_3 : FrontCopyFanHistory.requestAt st3 (b1 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach2 hStep3 (by change b1 + 2 < b2; omega) (by change b1 + 2 ≠ emb 3; omega) (by change b1 + 2 ≠ b1 + 3; omega)).trans hReqP2_2
  have hReqN3a_3 : FrontCopyFanHistory.requestAt st3 (b2 + 2) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach2 hStep3, hReqN2_2]; rfl
  have hReqN3b_3 : FrontCopyFanHistory.requestAt st3 (b2 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach2 hStep3, hReqN2_2]; rfl
  have hReq5_3 : FrontCopyFanHistory.requestAt st3 (emb 5) = some d5 :=
    (requestAt_step_old ct hReach2 hStep3 (by change emb 5 < b2; omega) (hNe 5 3 (by omega) (by omega) (by omega) (by omega) (by omega)) (by change emb 5 ≠ b1 + 3; omega)).trans hReq5_2
  -- Step 4: (emb 4, .lapp) × (b2 + 2, .dupNeg) → b3+0 (.lapp), b3+1 (.lapp), b3+2 (.dupNeg), b3+3 (.dupNeg)
  have hLive4 : ActiveAt nativeSignature st3.net (emb 4) (b2 + 2) .lapp .dupNeg :=
    ⟨by omega,
     (hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inl ⟨hm4, hNe 4 1 (by omega) (by omega) (by omega) (by omega) (by omega), hFne 4 (by omega) (by omega)⟩),
       hNe 4 2 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩),
       hNe 4 3 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩),
     (hMem3 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), rfl, rfl, hwN3a_4⟩
  let ev4 := frameOf FrontCopyFanHistory.compareRequests st3 (emb 4) (b2 + 2) .lapp .dupNeg
  let st4 : RefState := ⟨contract nativeSignature st3.net (emb 4) (b2 + 2) .lapp .dupNeg rhsLapp, ev4 :: st3.past⟩
  have hStep4 : RefFire FrontCopyFanHistory.compareRequests st3 ev4 st4 := RefFire.fire hLive4 (hRuleLapp _)
  have wf4 := hStep4.wellFormed wf3
  have hReach4 := hReach3.append (.cons hStep4 .nil)
  have hMem4 : ∀ n tg, (n, tg) ∈ st4.net.nodes ↔
      ((n, tg) ∈ st3.net.nodes ∧ n ≠ emb 4 ∧ n ≠ b2 + 2) ∨
      (n = b3 ∧ tg = .lapp) ∨ (n = b3 + 1 ∧ tg = .lapp) ∨
      (n = b3 + 2 ∧ tg = .dupNeg) ∨ (n = b3 + 3 ∧ tg = .dupNeg) := by
    intro n tg; change (n, tg) ∈ (contract nativeSignature st3.net (emb 4) (b2 + 2) .lapp .dupNeg rhsLapp).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ j, (j, tg) ∈ [(0, Tag.lapp), (1, .lapp), (2, .dupNeg), (3, .dupNeg)] ∧ n = b3 + j) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · exact .inr ⟨2, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
      · exact .inr ⟨3, .inr (.inr (.inr ⟨rfl, rfl⟩)), rfl⟩
  let b4 := st4.net.nextId
  have hb34 : b3 + 3 < b4 := st4.net.lt_nextId_of_mem ((hMem4 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  have hwL4 : st4.net.HasWire eL (.port b0 0) :=
    wire_retain hwL3 (hAwayOld hEndL heL (.inr (.inl ⟨4, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hwR4 : st4.net.HasWire eR (.port (b0 + 1) 0) :=
    wire_retain hwR3 (hAwayOld hEndR heR (.inr (.inl ⟨4, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))) ⟨by omega, by omega⟩
  have hw12L_4 : st4.net.HasWire (.port b0 2) (.port b1 0) := wire_retain hw12L_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw12R_4 : st4.net.HasWire (.port (b0 + 1) 2) (.port (b1 + 1) 0) := wire_retain hw12R_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23L_4 : st4.net.HasWire (.port b1 2) (.port b2 0) := wire_retain hw23L_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw23R_4 : st4.net.HasWire (.port (b1 + 1) 2) (.port (b2 + 1) 0) := wire_retain hw23R_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw34L_4 : st4.net.HasWire (.port b2 1) (.port b3 0) :=
    wire_plug wf3 hLive4 hTypedLapp hw3L_1 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 2) (n := 0) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw34R_4 : st4.net.HasWire (.port (b2 + 1) 1) (.port (b3 + 1) 0) :=
    wire_plug wf3 hLive4 hTypedLapp hw3R_1 (oldEnd_outer_of_away ⟨by omega, by omega⟩) (oldEnd_neg_socket (by omega))
      (k := 3) (n := 1) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hwP2_N4a : st4.net.HasWire (.port (b1 + 2) 0) (.port (b3 + 2) 0) :=
    wire_plug wf3 hLive4 hTypedLapp hwP2_4_3.symm (oldEnd_outer_of_away ⟨by omega, by omega⟩) (by simp [oldEnd])
      (k := 0) (n := 2) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw5_N4b : st4.net.HasWire (.port (emb 5) 2) (.port (b3 + 3) 0) :=
    wire_plug wf3 hLive4 hTypedLapp hw54_3
      (oldEnd_outer_of_away ⟨hNe 5 4 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩)
      (by simp [oldEnd]) (k := 1) (n := 3) (s := 0) (by decide) (by intro h; have := (Endpoint.port.inj h).1; omega)
  have hw4L_1 : st4.net.HasWire (.port b3 1) (.port (b3 + 2) 1) := wire_fresh (n₁ := 0) (s₁ := 1) (n₂ := 2) (s₂ := 1) wf3 hLive4 hTypedLapp (by decide) (.inl (by omega))
  have hw4L_2 : st4.net.HasWire (.port b3 2) (.port (b3 + 3) 1) := wire_fresh (n₁ := 0) (s₁ := 2) (n₂ := 3) (s₂ := 1) wf3 hLive4 hTypedLapp (by decide) (.inl (by omega))
  have hw4R_1 : st4.net.HasWire (.port (b3 + 1) 1) (.port (b3 + 2) 2) := wire_fresh (n₁ := 1) (s₁ := 1) (n₂ := 2) (s₂ := 2) wf3 hLive4 hTypedLapp (by decide) (.inl (by omega))
  have hw4R_2 : st4.net.HasWire (.port (b3 + 1) 2) (.port (b3 + 3) 2) := wire_fresh (n₁ := 1) (s₁ := 2) (n₂ := 3) (s₂ := 2) wf3 hLive4 hTypedLapp (by decide) (.inl (by omega))
  have hwP1_5_4 : st4.net.HasWire (.port (emb 5) 0) (.port (b0 + 2) 0) :=
    wire_retain hwP1_5_3 ⟨hNe 5 4 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩ ⟨by omega, by omega⟩
  have hw1L_1_4 : st4.net.HasWire (.port b0 1) (.port (b0 + 2) 1) := wire_retain hw1L_1_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw1R_1_4 : st4.net.HasWire (.port (b0 + 1) 1) (.port (b0 + 2) 2) := wire_retain hw1R_1_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2L_1_4 : st4.net.HasWire (.port b1 1) (.port (b1 + 2) 1) := wire_retain hw2L_1_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw2R_1_4 : st4.net.HasWire (.port (b1 + 1) 1) (.port (b1 + 2) 2) := wire_retain hw2R_1_3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hwN3b_5_4 : st4.net.HasWire (.port (emb 5) 1) (.port (b2 + 3) 0) :=
    wire_retain hwN3b_5 ⟨hNe 5 4 (by omega) (by omega) (by omega) (by omega) (by omega), by omega⟩ ⟨by omega, by omega⟩
  have hw3L_2_4 : st4.net.HasWire (.port b2 2) (.port (b2 + 3) 1) := wire_retain hw3L_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hw3R_2_4 : st4.net.HasWire (.port (b2 + 1) 2) (.port (b2 + 3) 2) := wire_retain hw3R_2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hReqP1_4 : FrontCopyFanHistory.requestAt st4 (b0 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach3 hStep4 (by change b0 + 2 < b3; omega) (by change b0 + 2 ≠ emb 4; omega) (by change b0 + 2 ≠ b2 + 2; omega)).trans hReqP1_3
  have hReqP2_4 : FrontCopyFanHistory.requestAt st4 (b1 + 2) = some dF.asFront :=
    (requestAt_step_old ct hReach3 hStep4 (by change b1 + 2 < b3; omega) (by change b1 + 2 ≠ emb 4; omega) (by change b1 + 2 ≠ b2 + 2; omega)).trans hReqP2_3
  have hReqN3b_4 : FrontCopyFanHistory.requestAt st4 (b2 + 3) = some dF.asFront :=
    (requestAt_step_old ct hReach3 hStep4 (by change b2 + 3 < b3; omega) (by change b2 + 3 ≠ emb 4; omega) (by change b2 + 3 ≠ b2 + 2; omega)).trans hReqN3b_3
  have hReqN4a_4 : FrontCopyFanHistory.requestAt st4 (b3 + 2) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach3 hStep4, hReqN3a_3]; rfl
  have hReqN4b_4 : FrontCopyFanHistory.requestAt st4 (b3 + 3) = some dF.asFront := by
    rw [requestAt_step_spread_neg ct (by decide) hReach3 hStep4, hReqN3a_3]; rfl
  have hReq5_4 : FrontCopyFanHistory.requestAt st4 (emb 5) = some d5 :=
    (requestAt_step_old ct hReach3 hStep4 (by change emb 5 < b3; omega) (hNe 5 4 (by omega) (by omega) (by omega) (by omega) (by omega)) (by change emb 5 ≠ b2 + 2; omega)).trans hReq5_3
  have hMem4All : ∀ n tg, (n, tg) ∈ st4.net.nodes ↔
      ((n, tg) ∈ st.net.nodes ∧ n ≠ f ∧ n ≠ emb 1 ∧ n ≠ emb 2 ∧ n ≠ emb 3 ∧ n ≠ emb 4) ∨
      (n = b0 ∧ tg = .lam) ∨ (n = b0 + 1 ∧ tg = .lam) ∨ (n = b0 + 2 ∧ tg = .dupPos) ∨
      (n = b1 ∧ tg = .lam) ∨ (n = b1 + 1 ∧ tg = .lam) ∨ (n = b1 + 2 ∧ tg = .dupPos) ∨
      (n = b2 ∧ tg = .lapp) ∨ (n = b2 + 1 ∧ tg = .lapp) ∨ (n = b2 + 3 ∧ tg = .dupNeg) ∨
      (n = b3 ∧ tg = .lapp) ∨ (n = b3 + 1 ∧ tg = .lapp) ∨ (n = b3 + 2 ∧ tg = .dupNeg) ∨
      (n = b3 + 3 ∧ tg = .dupNeg) := by
    intro n tg; constructor
    · rw [hMem4, hMem3, hMem2, hMem1]
      rintro (⟨(⟨(⟨(⟨hm, h1, hnf⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩), h2a, h2b⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩), h3a, h3b⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩), h4a, h4b⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨hm, hnf, h1, h2a, h3a, h4a⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact False.elim (h2b rfl)
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
      · exact False.elim (h3b rfl)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))
      · exact False.elim (h4b rfl)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))))))))))
    · rintro (⟨hm, hnf, h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hlt := st.net.lt_nextId_of_mem hm
        exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inl ⟨hm, h1, hnf⟩), h2, by omega⟩), h3, by omega⟩), h4, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩), by omega, by omega⟩), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), by omega, by omega⟩), by omega, by omega⟩), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inl ⟨(hMem1 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by omega, by omega⟩), by omega, by omega⟩), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), by omega, by omega⟩), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inl ⟨(hMem2 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by omega, by omega⟩), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩))), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inl ⟨(hMem3 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega⟩)
      · exact (hMem4 ..).mpr (.inr (.inl ⟨rfl, rfl⟩))
      · exact (hMem4 ..).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact (hMem4 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      · exact (hMem4 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  have hm5_4 : (emb 5, Tag.dupNeg) ∈ st4.net.nodes :=
    (hMem4All ..).mpr (.inl ⟨hm5, hFne 5 (by omega) (by omega),
      hNe 5 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      hNe 5 2 (by omega) (by omega) (by omega) (by omega) (by omega),
      hNe 5 3 (by omega) (by omega) (by omega) (by omega) (by omega),
      hNe 5 4 (by omega) (by omega) (by omega) (by omega) (by omega)⟩)
  have hTr4 : Trace (RefFire FrontCopyFanHistory.compareRequests) [ev1, ev2, ev3, ev4] st st4 :=
    .cons hStep1 (.cons hStep2 (.cons hStep3 (.cons hStep4 .nil)))
  have hReach4' : Trace (RefFire FrontCopyFanHistory.compareRequests) (fs₀ ++ [ev1, ev2, ev3, ev4]) (refInit allLAPP t) st4 :=
    hReach.append hTr4
  exact copy_step_church2_phase2 ct hTr4 hReach4' wf4 rfl
    (by simp [ev1, ev2, ev3, ev4, frameOf, actionOf])
    (by simp [ev1, ev2, ev3, ev4, frameOf, actionOf])
    rfl rfl (by omega) (by omega) (by omega) (by omega) hlt5 hDiffOwn hEndL hEndR heL heR hAwayOld
    hMem4All hm5_4 hwL4 hwR4 hw12L_4 hw12R_4 hw23L_4 hw23R_4 hw34L_4 hw34R_4
    hwP2_N4a hw5_N4b hw4L_1 hw4L_2 hw4R_1 hw4R_2 hwP1_5_4 hw1L_1_4 hw1R_1_4
    hw2L_1_4 hw2R_1_4 hwN3b_5_4 hw3L_2_4 hw3R_2_4
    hReqP1_4 hReqP2_4 hReqN3b_4 hReqN4a_4 hReqN4b_4 hReq5_4
    (fun x y hx hy hxy => by
      have hEx := end_of_hasWire hxy
      have hEy := end_of_hasWire hxy.symm
      have r1 : st1.net.HasWire x y := wire_retain hxy
        (hAwayOld hEx hx (.inr (.inl ⟨1, by omega, by decide, rfl⟩)) (.inl rfl))
        (hAwayOld hEy hy (.inr (.inl ⟨1, by omega, by decide, rfl⟩)) (.inl rfl))
      have r2 : st2.net.HasWire x y := wire_retain r1
        (hAwayOld hEx hx (.inr (.inl ⟨2, by omega, by decide, rfl⟩)) (.inr (.inr (by omega))))
        (hAwayOld hEy hy (.inr (.inl ⟨2, by omega, by decide, rfl⟩)) (.inr (.inr (by omega))))
      have r3 : st3.net.HasWire x y := wire_retain r2
        (hAwayOld hEx hx (.inr (.inl ⟨3, by omega, by decide, rfl⟩)) (.inr (.inr (by omega))))
        (hAwayOld hEy hy (.inr (.inl ⟨3, by omega, by decide, rfl⟩)) (.inr (.inr (by omega))))
      exact wire_retain r3
        (hAwayOld hEx hx (.inr (.inl ⟨4, by omega, by decide, rfl⟩)) (.inr (.inr (by omega))))
        (hAwayOld hEy hy (.inr (.inl ⟨4, by omega, by decide, rfl⟩)) (.inr (.inr (by omega)))))
    (fun n hlt hnf hnown => by
      have hne1 : n ≠ emb 1 := fun h => hnown ⟨1, by omega, by decide, h⟩
      have hne2 : n ≠ emb 2 := fun h => hnown ⟨2, by omega, by decide, h⟩
      have hne3 : n ≠ emb 3 := fun h => hnown ⟨3, by omega, by decide, h⟩
      have hne4 : n ≠ emb 4 := fun h => hnown ⟨4, by omega, by decide, h⟩
      rw [requestAt_step_old ct hReach3 hStep4 (by change n < b3; omega) hne4 (by change n ≠ b2 + 2; omega),
          requestAt_step_old ct hReach2 hStep3 (by change n < b2; omega) hne3 (by change n ≠ b1 + 3; omega),
          requestAt_step_old ct hReach1 hStep2 (by change n < b1; omega) hne2 (by change n ≠ b0 + 3; omega),
          requestAt_step_old ct hReach hStep1 hlt hne1 hnf])

/-- Exact source request of `church 2`'s unique internal `.dupNeg` fork at `[.arg]`. -/
def church2ArgReq : SourceForkRequests.Request :=
  ⟨[.arg], [.arg, .body, .body, .arg, .fn], [[.arg, .body, .body, .fn]], [[.arg, .body, .body, .arg, .fn]]⟩

/-- Exact expected descriptor of `church 2`'s internal fork when positioned at subtree `tr`
    (with `isRoot = true` before entering the root fork, or `isRoot = false` after entering at least one fork). -/
def church2TreeDesc (isRoot : Bool) (tr : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) :
    ResidualRequests.Descriptor :=
  if isRoot then ResidualRequests.Descriptor.initial church2ArgReq
  else ⟨church2ArgReq, .copy (.source [.fn]) ((tr.uses.map Prod.fst).map (fun p => .fn :: .body :: p)) (.source [.arg]), false⟩

private theorem church2TreeDesc_step (isRoot : Bool)
    (l r : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint))
    (f : Nat) (dF : ResidualRequests.Descriptor) (side : Bool)
    (hOwn : dF.owner = .source [.fn])
    (hL : dF.base.left = (l.uses.map Prod.fst).map (fun p => .fn :: .body :: p))
    (hR : dF.base.right = (r.uses.map Prod.fst).map (fun p => .fn :: .body :: p)) :
    FrontCopyFanHistory.copied dF.asFront (church2TreeDesc isRoot (.fork f l r)) side =
      church2TreeDesc false (if side then r else l) := by
  have hGrp : dF.asFront.group side =
      ((if side then r else l).uses.map Prod.fst).map (fun p => .fn :: .body :: p) := by
    cases side <;> simp [ResidualRequests.Descriptor.asFront, ResidualRequests.Descriptor.group, Branches.get, hL, hR]
  unfold FrontCopyFanHistory.copied church2TreeDesc
  cases isRoot with
  | true =>
    have hObj : dF.asFront.objectBase (ResidualRequests.Descriptor.initial church2ArgReq) = .source [.arg] := rfl
    simp only [↓reduceIte]
    rw [hGrp, hObj]
    simp [ResidualRequests.Descriptor.initial, ResidualRequests.Descriptor.asFront, hOwn]
  | false =>
    have hSeg : (((Compiler.BinderUsePartition.Tree.fork f l r).uses.map Prod.fst).map (fun p => .fn :: .body :: p)) =
        dF.base.left ++ dF.base.right := by
      simp [Compiler.BinderUsePartition.Tree.uses, hL, hR]
    have hObj : dF.asFront.objectBase
        ⟨church2ArgReq, .copy (.source [.fn]) (((Compiler.BinderUsePartition.Tree.fork f l r).uses.map Prod.fst).map (fun p => .fn :: .body :: p)) (.source [.arg]), false⟩ =
        .source [.arg] := by
      simp [ResidualRequests.Descriptor.objectBase, ResidualRequests.Descriptor.asFront,
        GroupedRequestOrigins.History.intervalBase, hOwn, hSeg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hGrp, hObj]
    simp [ResidualRequests.Descriptor.asFront, hOwn]

def copyC5Desc (C : DupCombinator) (isRoot : Bool)
    (tr : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) :
    Option ResidualRequests.Descriptor :=
  match C with
  | .church2 => some (church2TreeDesc isRoot tr)
  | _ => none

def copyLeafDesc (C : DupCombinator) (p : Source.Addr) : Option ResidualRequests.Descriptor :=
  match C with
  | .church2 => some ⟨church2ArgReq, .copy (.source [.fn]) [.fn :: .body :: p] (.source [.arg]), false⟩
  | _ => none

/-- Node IDs owned by a `BinderUsePartition.Tree`. -/
def treeOwns {α : Type} (tr : Compiler.BinderUsePartition.Tree α) (n : Nat) : Prop :=
  ∃ tg, (n, tg) ∈ tr.nodes

/-- Invariant asserting that a fork-only binder subtree `tr` is live in `st` with exact wires
    and source fork requests. -/
private structure TreeLive (st : RefState)
    (tr : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) : Prop where
  noErase : ∀ n tg, (n, tg) ∈ tr.nodes → tg = .dupNeg
  nodesNodup : (tr.nodes.map Prod.fst).Nodup
  nodesLive : ∀ n tg, (n, tg) ∈ tr.nodes → (n, tg) ∈ st.net.nodes
  leavesOld : ∀ x ∈ tr.uses, EndBelow st.net.nextId x.2
  forkWires : ∀ id l r, tr.find id = some (l, r) →
    st.net.HasWire (.port id 1) (l.target Prod.snd) ∧ st.net.HasWire (.port id 2) (r.target Prod.snd)
  forkDesc : ∀ id l r, tr.find id = some (l, r) →
    ∃ dF, FrontCopyFanHistory.requestAt st id = some dF ∧
      dF.owner = .source [.fn] ∧
      dF.base.left = (l.uses.map Prod.fst).map (fun p => .fn :: .body :: p) ∧
      dF.base.right = (r.uses.map Prod.fst).map (fun p => .fn :: .body :: p)
  leavesAway : ∀ x ∈ tr.uses, EndAwayPred (treeOwns tr) x.2

/-- Result bundle of duplicating a live `CopyLive C` through an entire non-empty binder tree `tr`! -/
private structure TreeCopyResult (C : DupCombinator) (st : RefState)
    (tr : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint))
    (emb : Nat → Nat) where
  fs : List Frame
  st' : RefState
  copies : List (CopyEntry C.term)
  trRun : Trace (RefFire FrontCopyFanHistory.compareRequests) fs st st'
  nextLe : st.net.nextId ≤ st'.net.nextId
  sinksMatch : copies.map CopyEntry.sink = tr.uses.map Prod.snd
  lenMatch : copies.length = tr.uses.length
  freshCopies : ∀ ce ∈ copies, ∀ j, 1 ≤ j → j ≤ C.size → st.net.nextId ≤ ce.emb j ∨ C.owns emb (ce.emb j)
  disjCopies : ∀ (r₁ r₂ : Nat) (ce₁ ce₂ : CopyEntry C.term), r₁ ≠ r₂ →
    copies[r₁]? = some ce₁ → copies[r₂]? = some ce₂ →
    ∀ i j, 1 ≤ i → i ≤ C.size → 1 ≤ j → j ≤ C.size → ce₁.emb i ≠ ce₂.emb j
  copiesLive : ∀ (r : Nat) (ce : CopyEntry C.term) (p : Source.Addr) (e : Endpoint),
    copies[r]? = some ce → tr.uses[r]? = some (p, e) →
    CopyLive C st' ce.emb e (copyLeafDesc C p)
  nodes : ∀ n tg, (n, tg) ∈ st'.net.nodes ↔
    ((n, tg) ∈ st.net.nodes ∧ ¬ treeOwns tr n ∧ ¬ C.owns emb n) ∨
    (∃ ce ∈ copies, ∃ j, 1 ≤ j ∧ j ≤ C.size ∧ n = ce.emb j ∧ tg = C.tagAt j)
  extWire : ∀ x y, EndAwayPred (fun m => treeOwns tr m ∨ C.owns emb m) x →
    EndAwayPred (fun m => treeOwns tr m ∨ C.owns emb m) y →
    st.net.HasWire x y → st'.net.HasWire x y
  extReq : ∀ n, n < st.net.nextId → ¬ treeOwns tr n → ¬ C.owns emb n →
    FrontCopyFanHistory.requestAt st' n = FrontCopyFanHistory.requestAt st n

private theorem tree_find_left {α : Type} {f : Nat} {l r : Compiler.BinderUsePartition.Tree α}
    (hnd : ((Compiler.BinderUsePartition.Tree.fork f l r).nodes.map Prod.fst).Nodup)
    {id : Nat} {ll rr : Compiler.BinderUsePartition.Tree α} (hf : l.find id = some (ll, rr)) :
    (Compiler.BinderUsePartition.Tree.fork f l r).find id = some (ll, rr) := by
  have hInL : (id, Tag.dupNeg) ∈ l.nodes := by
    have go : ∀ {t : Compiler.BinderUsePartition.Tree α} {u v}, t.find id = some (u, v) → (id, Tag.dupNeg) ∈ t.nodes := by
      intro t; induction t with
      | erase _ => intro _ _ h; cases h
      | leaf _ => intro _ _ h; cases h
      | fork k a b iha ihb =>
        intro u v h; simp only [Compiler.BinderUsePartition.Tree.find] at h
        split at h
        · obtain rfl : k = id := by assumption
          simp [Compiler.BinderUsePartition.Tree.nodes]
        · cases ha : a.find id with
          | some p => rw [ha] at h; simp [Compiler.BinderUsePartition.Tree.nodes, iha ha]
          | none => rw [ha] at h; simp [Compiler.BinderUsePartition.Tree.nodes, ihb h]
    exact go hf
  have hne : f ≠ id := by
    intro h; subst h
    simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.map_cons, List.map_nil] at hnd
    have hMem : f ∈ l.nodes.map Prod.fst := List.mem_map.mpr ⟨(f, .dupNeg), hInL, rfl⟩
    have hDisj := List.nodup_append.mp hnd
    have hDisj2 := hDisj.2.2 f (List.mem_append_right _ hMem) f List.mem_cons_self
    exact hDisj2 rfl
  simp [Compiler.BinderUsePartition.Tree.find, hne, hf]

private theorem tree_find_right {α : Type} {f : Nat} {l r : Compiler.BinderUsePartition.Tree α}
    (hnd : ((Compiler.BinderUsePartition.Tree.fork f l r).nodes.map Prod.fst).Nodup)
    {id : Nat} {ll rr : Compiler.BinderUsePartition.Tree α} (hf : r.find id = some (ll, rr)) :
    (Compiler.BinderUsePartition.Tree.fork f l r).find id = some (ll, rr) := by
  have hMemOfFind : ∀ {t : Compiler.BinderUsePartition.Tree α} {k a b}, t.find k = some (a, b) → (k, Tag.dupNeg) ∈ t.nodes := by
    intro t; induction t with
    | erase _ => intro _ _ _ h; cases h
    | leaf _ => intro _ _ _ h; cases h
    | fork x a b iha ihb =>
      intro k _ _ h; simp only [Compiler.BinderUsePartition.Tree.find] at h
      split at h
      · subst_vars; simp [Compiler.BinderUsePartition.Tree.nodes]
      · cases ha : a.find k with
        | some _ => rw [ha] at h; simp [Compiler.BinderUsePartition.Tree.nodes, iha ha]
        | none => rw [ha] at h; simp [Compiler.BinderUsePartition.Tree.nodes, ihb h]
  have hInR : id ∈ r.nodes.map Prod.fst := List.mem_map.mpr ⟨(id, .dupNeg), hMemOfFind hf, rfl⟩
  simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.map_cons, List.map_nil] at hnd
  have hDisj := List.nodup_append.mp hnd
  have hDisjLR := List.nodup_append.mp hDisj.1
  have hne : f ≠ id := fun h => hDisj.2.2 id (List.mem_append_left _ hInR) f List.mem_cons_self h.symm
  have hNotL : l.find id = none := by
    cases hl : l.find id with
    | none => rfl
    | some p =>
      have hInL : id ∈ l.nodes.map Prod.fst := List.mem_map.mpr ⟨(id, .dupNeg), hMemOfFind hl, rfl⟩
      exact False.elim (hDisjLR.2.2 id hInR id hInL rfl)
  simp [Compiler.BinderUsePartition.Tree.find, hne, hNotL, hf]

/-- **Unified Binder-Tree Duplication Theorem (`copy_through_tree`)**:
    for ANY `C ∈ {.id, .k, .church2}` and ANY non-empty fork tree `tr` (from `layout`),
    duplicating a live copy `CopyLive C st emb (tr.target Prod.snd)` through `tr` consumes EVERY fork
    in `tr` and yields `k = tr.uses.length` pairwise disjoint live copies at the leaves with exact
    narrowed `FrontCopyFanHistory` descriptors and untouched exterior wires/requests! -/
private theorem copy_through_tree (C : DupCombinator) {t : Term} (ct : t.Closed)
    (tr : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) :
    ∀ {fs₀ : List Frame} {st : RefState} {emb : Nat → Nat} {isRoot : Bool},
      (isRoot = true → ∃ f l r, tr = .fork f l r) →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₀ (refInit allLAPP t) st →
      TreeLive st tr →
      CopyLive C st emb (tr.target Prod.snd) (copyC5Desc C isRoot tr) →
      (∀ n, treeOwns tr n → ¬ C.owns emb n) →
      (∀ x ∈ tr.uses, EndAwayPred (C.owns emb) x.2) →
      Nonempty (TreeCopyResult C st tr emb) := by
  induction tr with
  | erase id =>
    intro fs₀ st emb isRoot _ _ hTree _ _ _
    have hBad := hTree.noErase id .eraNeg (by simp [Compiler.BinderUsePartition.Tree.nodes])
    cases hBad
  | leaf pe =>
    intro fs₀ st emb isRoot hRoot hReach hTree hLive hDisj hLeavesAway
    cases isRoot with
    | true => obtain ⟨_, _, _, h⟩ := hRoot rfl; cases h
    | false =>
      have hNoOwn : ∀ n, ¬ treeOwns (.leaf pe) n := fun _ ⟨_, h⟩ => by cases h
      refine ⟨⟨[], st, [⟨emb, pe.2⟩], .nil, Nat.le_refl _, rfl, rfl,
        fun ce hce j hj1 hj2 => by obtain rfl := List.mem_singleton.mp hce; exact .inr ⟨j, hj1, hj2, rfl⟩,
        fun r1 r2 _ _ hne h1 h2 => by cases r1 <;> cases r2 <;> simp_all,
        ?_, ?_, fun x y _ _ h => h, fun _ _ _ _ => rfl⟩⟩
      · intro r ce p e hcr htr
        cases r with
        | succ _ => simp at hcr
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hcr
          simp only [Compiler.BinderUsePartition.Tree.uses, List.getElem?_cons_zero, Option.some.injEq] at htr
          obtain rfl := hcr; obtain rfl := htr
          cases C <;> simpa [copyC5Desc, copyLeafDesc, church2TreeDesc, Compiler.BinderUsePartition.Tree.uses,
            Compiler.BinderUsePartition.Tree.target] using hLive
      · intro n tg
        constructor
        · intro hm
          by_cases hOwn : C.owns emb n
          · obtain ⟨j, hj1, hj2, rfl⟩ := hOwn
            have hTag := (FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed ct hReach.steps)).tag_eq hm
              (copyLive_owns_mem hLive hj1 hj2)
            exact .inr ⟨⟨emb, pe.2⟩, List.mem_cons_self, j, hj1, hj2, rfl, hTag⟩
          · exact .inl ⟨hm, hNoOwn n, hOwn⟩
        · rintro (⟨hm, _, _⟩ | ⟨ce, hce, j, hj1, hj2, rfl, rfl⟩)
          · exact hm
          · obtain rfl := List.mem_singleton.mp hce; exact copyLive_owns_mem hLive hj1 hj2
  | fork f l r ihl ihr =>
    intro fs₀ st emb isRoot _ hReach hTree hLive hDisj hLeavesAway
    have wf0 := reference_compiled_wellFormed ct hReach.steps
    have hfInTr : (f, Tag.dupNeg) ∈ (Compiler.BinderUsePartition.Tree.fork f l r).nodes := by
      simp [Compiler.BinderUsePartition.Tree.nodes]
    have hfMem : (f, Tag.dupNeg) ∈ st.net.nodes := hTree.nodesLive f .dupNeg hfInTr
    have hFindSelf : (Compiler.BinderUsePartition.Tree.fork f l r).find f = some (l, r) := by
      simp [Compiler.BinderUsePartition.Tree.find]
    obtain ⟨hwL, hwR⟩ := hTree.forkWires f l r hFindSelf
    obtain ⟨dF, hfReq, hdOwn, hdL, hdR⟩ := hTree.forkDesc f l r hFindSelf
    have hNeF : ¬ C.owns emb f := hDisj f ⟨.dupNeg, hfInTr⟩
    have hNdAll := hTree.nodesNodup
    simp only [Compiler.BinderUsePartition.Tree.nodes, List.map_append, List.map_cons, List.map_nil] at hNdAll
    have hNdApp := List.nodup_append.mp hNdAll
    have hNdLR := List.nodup_append.mp hNdApp.1
    have hDisjSub : ∀ n, treeOwns l n → ¬ treeOwns r n := by
      intro n ⟨t1, h1⟩ ⟨t2, h2⟩
      exact hNdLR.2.2 n (List.mem_map.mpr ⟨(n, t2), h2, rfl⟩) n (List.mem_map.mpr ⟨(n, t1), h1, rfl⟩) rfl
    have hFNotL : ¬ treeOwns l f := fun ⟨t1, h1⟩ =>
      hNdApp.2.2 f (List.mem_append_right _ (List.mem_map.mpr ⟨(f, t1), h1, rfl⟩)) f List.mem_cons_self rfl
    have hFNotR : ¬ treeOwns r f := fun ⟨t2, h2⟩ =>
      hNdApp.2.2 f (List.mem_append_left _ (List.mem_map.mpr ⟨(f, t2), h2, rfl⟩)) f List.mem_cons_self rfl
    have hTargetAway : ∀ {sub : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)},
        (∀ n, treeOwns sub n → treeOwns (.fork f l r) n) →
        (∀ x ∈ sub.uses, x ∈ (Compiler.BinderUsePartition.Tree.fork f l r).uses) →
        ¬ treeOwns sub f →
        EndAwayPred (fun m => m = f ∨ C.owns emb m) (sub.target Prod.snd) := by
      intro sub hSubOwn hSubUses hSubF
      cases sub with
      | erase id =>
        have hT : treeOwns (Compiler.BinderUsePartition.Tree.erase id : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) id :=
          ⟨.eraNeg, by simp [Compiler.BinderUsePartition.Tree.nodes]⟩
        exact fun h => h.elim (fun hEq => hSubF (hEq ▸ hT)) (fun hOwn => hDisj id (hSubOwn id hT) hOwn)
      | leaf x =>
        have hxIn : x ∈ (Compiler.BinderUsePartition.Tree.fork f l r).uses :=
          hSubUses x (by simp [Compiler.BinderUsePartition.Tree.uses])
        change EndAwayPred (fun m => m = f ∨ C.owns emb m) x.2
        cases hx2 : x.2 with
        | pin _ => trivial
        | port m sl =>
          rintro (rfl | hOwn)
          · have hA := hTree.leavesAway x hxIn; rw [hx2] at hA; exact hA ⟨.dupNeg, hfInTr⟩
          · have hA := hLeavesAway x hxIn; rw [hx2] at hA; exact hA hOwn
      | fork id a b =>
        have hT : treeOwns (Compiler.BinderUsePartition.Tree.fork id a b : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) id :=
          ⟨.dupNeg, by simp [Compiler.BinderUsePartition.Tree.nodes]⟩
        exact fun h => h.elim (fun hEq => hSubF (hEq ▸ hT)) (fun hOwn => hDisj id (hSubOwn id hT) hOwn)
    have hOwnL : ∀ n, treeOwns l n → treeOwns (.fork f l r) n := fun n ⟨tg, h⟩ =>
      ⟨tg, by simp [Compiler.BinderUsePartition.Tree.nodes, h]⟩
    have hOwnR : ∀ n, treeOwns r n → treeOwns (.fork f l r) n := fun n ⟨tg, h⟩ =>
      ⟨tg, by simp [Compiler.BinderUsePartition.Tree.nodes, h]⟩
    have heL : EndAwayPred (fun m => m = f ∨ C.owns emb m) (l.target Prod.snd) :=
      hTargetAway hOwnL (fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx]) hFNotL
    have heR : EndAwayPred (fun m => m = f ∨ C.owns emb m) (r.target Prod.snd) :=
      hTargetAway hOwnR (fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx]) hFNotR
    -- Step 1: Duplicate `C` through root fork `f`!
    have hStepRes : Nonempty (CopyStepResult C st f emb (l.target Prod.snd) (r.target Prod.snd) dF
        (copyC5Desc C isRoot (.fork f l r))) := by
      cases C with
      | id => exact copy_step_id ct hReach hfMem hfReq hwL hwR hLive (fun h => hNeF ⟨1, by omega, by decide, h.symm⟩) heL heR
      | k => exact copy_step_k ct hReach hfMem hfReq hwL hwR hLive hNeF heL heR
      | church2 =>
        have hDiffOwn : dF.owner ≠ (church2TreeDesc isRoot (.fork f l r)).owner := by
          rw [hdOwn]; cases isRoot <;> simp [church2TreeDesc, ResidualRequests.Descriptor.initial, church2ArgReq]
        exact copy_step_church2 ct hReach hfMem hfReq hwL hwR hLive hNeF hDiffOwn heL heR
    obtain ⟨res0⟩ := hStepRes
    have hReach1 := hReach.append res0.tr
    have wf1 := reference_compiled_wellFormed ct hReach1.steps
    have hNext01 : st.net.nextId ≤ res0.st'.net.nextId := by
      have h1Pos : 1 ≤ C.size := by cases C <;> decide
      have hMemL1 : (res0.embL 1, C.tagAt 1) ∈ res0.st'.net.nodes :=
        (res0.nodes ..).mpr (.inr (.inl ⟨1, Nat.le_refl 1, h1Pos, rfl, rfl⟩))
      have hlt := res0.st'.net.lt_nextId_of_mem hMemL1
      have hge := res0.freshL 1 (Nat.le_refl 1) h1Pos
      omega
    have hEndBelow_mono : ∀ {a b : Nat} {e : Endpoint}, a ≤ b → EndBelow a e → EndBelow b e := by
      intro a b e hle hb; cases e with | pin _ => trivial | port m _ => change m < b; change m < a at hb; omega
    -- Helper: build `TreeLive res0.st' sub` for `sub ∈ {l, r}` after `res0`!
    have mkTreeLive1 : ∀ (sub : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)),
        (∀ z ∈ sub.nodes, z ∈ (Compiler.BinderUsePartition.Tree.fork f l r).nodes) →
        (∀ x ∈ sub.uses, x ∈ (Compiler.BinderUsePartition.Tree.fork f l r).uses) →
        (∀ id a b, sub.find id = some (a, b) → (Compiler.BinderUsePartition.Tree.fork f l r).find id = some (a, b)) →
        (sub.nodes.map Prod.fst).Nodup →
        ¬ treeOwns sub f →
        TreeLive res0.st' sub := by
      intro sub hSubNodes hSubUses hSubFind hSubNd hSubF
      have hSubMemOfFind : ∀ {t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)} {id a b},
          t.find id = some (a, b) →
          (id, Tag.dupNeg) ∈ t.nodes ∧ (∀ z ∈ a.nodes, z ∈ t.nodes) ∧ (∀ z ∈ b.nodes, z ∈ t.nodes) ∧
          (∀ x ∈ a.uses, x ∈ t.uses) ∧ (∀ x ∈ b.uses, x ∈ t.uses) := by
        intro t; induction t with
        | erase _ => intro _ _ _ h; cases h
        | leaf _ => intro _ _ _ h; cases h
        | fork k la rb ihla ihrb =>
          intro id a b h; simp only [Compiler.BinderUsePartition.Tree.find] at h
          split at h
          · obtain rfl : k = id := by assumption
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes],
              fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz],
              fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz],
              fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx],
              fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx]⟩
          · cases hla : la.find id with
            | some p =>
              rw [hla] at h; obtain rfl := Option.some.inj h
              obtain ⟨h1, h2, h3, h4, h5⟩ := ihla hla
              exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, h1],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h2 z hz],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h3 z hz],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h4 x hx],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h5 x hx]⟩
            | none =>
              rw [hla] at h
              obtain ⟨h1, h2, h3, h4, h5⟩ := ihrb h
              exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, h1],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h2 z hz],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h3 z hz],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h4 x hx],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h5 x hx]⟩
      refine ⟨fun n tg hm => hTree.noErase n tg (hSubNodes _ hm), hSubNd, ?_,
        fun x hx => hEndBelow_mono hNext01 (hTree.leavesOld x (hSubUses x hx)), ?_, ?_, ?_⟩
      · intro n tg hm
        have hInAll := hSubNodes _ hm
        exact (res0.nodes n tg).mpr (.inl ⟨hTree.nodesLive n tg hInAll,
          fun hEq => hSubF ⟨tg, hEq ▸ hm⟩, hDisj n ⟨tg, hInAll⟩⟩)
      · intro id a b hFind
        obtain ⟨hidSub, haSub, hbSub, haU, hbU⟩ := hSubMemOfFind hFind
        have hidNeF : id ≠ f := fun hEq => hSubF ⟨.dupNeg, hEq ▸ hidSub⟩
        have hidNotC : ¬ C.owns emb id := hDisj id ⟨.dupNeg, hSubNodes _ hidSub⟩
        have haAw := hTargetAway (fun n ⟨tg, h⟩ => ⟨tg, hSubNodes _ (haSub _ h)⟩) (fun x hx => hSubUses x (haU x hx))
          (fun ⟨tg, h⟩ => hSubF ⟨tg, haSub _ h⟩)
        have hbAw := hTargetAway (fun n ⟨tg, h⟩ => ⟨tg, hSubNodes _ (hbSub _ h)⟩) (fun x hx => hSubUses x (hbU x hx))
          (fun ⟨tg, h⟩ => hSubF ⟨tg, hbSub _ h⟩)
        obtain ⟨hwA, hwB⟩ := hTree.forkWires id a b (hSubFind id a b hFind)
        exact ⟨res0.extWire _ _ (fun h => h.elim hidNeF hidNotC) haAw hwA,
          res0.extWire _ _ (fun h => h.elim hidNeF hidNotC) hbAw hwB⟩
      · intro id a b hFind
        obtain ⟨hidSub, _, _, _, _⟩ := hSubMemOfFind hFind
        obtain ⟨d, hReq, h1, h2, h3⟩ := hTree.forkDesc id a b (hSubFind id a b hFind)
        have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive id .dupNeg (hSubNodes _ hidSub))
        have hReq' := res0.extReq id hlt (fun hEq => hSubF ⟨.dupNeg, hEq ▸ hidSub⟩) (hDisj id ⟨.dupNeg, hSubNodes _ hidSub⟩)
        exact ⟨d, hReq'.trans hReq, h1, h2, h3⟩
      · intro x hx
        have hAw := hTree.leavesAway x (hSubUses x hx)
        cases hx2 : x.2 with
        | pin _ => trivial
        | port m _ => intro ⟨tg, hm⟩; rw [hx2] at hAw; exact hAw ⟨tg, hSubNodes _ hm⟩
    have hNodesL : ∀ z ∈ l.nodes, z ∈ (Compiler.BinderUsePartition.Tree.fork f l r).nodes :=
      fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz]
    have hNodesR : ∀ z ∈ r.nodes, z ∈ (Compiler.BinderUsePartition.Tree.fork f l r).nodes :=
      fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz]
    have hUsesL : ∀ x ∈ l.uses, x ∈ (Compiler.BinderUsePartition.Tree.fork f l r).uses :=
      fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx]
    have hUsesR : ∀ x ∈ r.uses, x ∈ (Compiler.BinderUsePartition.Tree.fork f l r).uses :=
      fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx]
    have hTreeL1 : TreeLive res0.st' l :=
      mkTreeLive1 l hNodesL hUsesL (fun id a b => tree_find_left hTree.nodesNodup) hNdLR.2.1 hFNotL
    have hTreeR1 : TreeLive res0.st' r :=
      mkTreeLive1 r hNodesR hUsesR (fun id a b => tree_find_right hTree.nodesNodup) hNdLR.1 hFNotR
    have hLiveL1 : CopyLive C res0.st' res0.embL (l.target Prod.snd) (copyC5Desc C false l) := by
      cases C with
      | id => exact res0.liveL
      | k => exact res0.liveL
      | church2 =>
        have hEq := church2TreeDesc_step isRoot l r f dF false hdOwn hdL hdR
        simpa [copyC5Desc, hEq] using res0.liveL
    have hLiveR1 : CopyLive C res0.st' res0.embR (r.target Prod.snd) (copyC5Desc C false r) := by
      cases C with
      | id => exact res0.liveR
      | k => exact res0.liveR
      | church2 =>
        have hEq := church2TreeDesc_step isRoot l r f dF true hdOwn hdL hdR
        simpa [copyC5Desc, hEq] using res0.liveR
    -- Step 2: Recurse on left subtree `l`!
    have hDisjL1 : ∀ n, treeOwns l n → ¬ C.owns res0.embL n := by
      intro n ⟨tg, hm⟩ ⟨j, hj1, hj2, hEq⟩
      have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive n tg (hNodesL _ hm))
      have hge := res0.freshL j hj1 hj2; omega
    have hLeavesL1 : ∀ x ∈ l.uses, EndAwayPred (C.owns res0.embL) x.2 := by
      intro x hx; have hb := hTree.leavesOld x (hUsesL x hx)
      cases hx2 : x.2 with
      | pin _ => trivial
      | port m _ =>
        rw [hx2] at hb; change m < st.net.nextId at hb
        rintro ⟨j, hj1, hj2, rfl⟩; have hge := res0.freshL j hj1 hj2; omega
    obtain ⟨resL⟩ := ihl (isRoot := false) (fun h => by cases h) hReach1 hTreeL1 hLiveL1 hDisjL1 hLeavesL1
    have hReach2 := hReach1.append resL.trRun
    have hNext12 := resL.nextLe
    -- Step 3: Lift `TreeLive` for `r` and `CopyLive` for `res0.embR` across `resL`!
    have hLNotEmbR : ∀ j, 1 ≤ j → j ≤ C.size → ¬ treeOwns l (res0.embR j) ∧ ¬ C.owns res0.embL (res0.embR j) := by
      intro j hj1 hj2
      refine ⟨fun ⟨tg, hm⟩ => ?_, fun ⟨i, hi1, hi2, hEq⟩ => res0.disjLR i j hi1 hi2 hj1 hj2 hEq.symm⟩
      have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive _ tg (hNodesL _ hm))
      have hge := res0.freshR j hj1 hj2; omega
    have hRNotEmbL : ∀ n, treeOwns r n → ¬ C.owns res0.embL n := by
      intro n ⟨tg, hm⟩ ⟨j, hj1, hj2, hEq⟩
      have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive n tg (hNodesR _ hm))
      have hge := res0.freshL j hj1 hj2; omega
    have hAwR : ∀ {sub : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)},
        (∀ z ∈ sub.nodes, z ∈ r.nodes) → (∀ x ∈ sub.uses, x ∈ r.uses) →
        EndAwayPred (fun m => treeOwns l m ∨ C.owns res0.embL m) (sub.target Prod.snd) := by
      intro sub hSN hSU; cases sub with
      | erase id =>
        have hInR : treeOwns r id := ⟨.eraNeg, hSN _ (by simp [Compiler.BinderUsePartition.Tree.nodes])⟩
        exact fun h => h.elim (fun hl => hDisjSub id hl hInR) (hRNotEmbL id hInR)
      | fork id _ _ =>
        have hInR : treeOwns r id := ⟨.dupNeg, hSN _ (by simp [Compiler.BinderUsePartition.Tree.nodes])⟩
        exact fun h => h.elim (fun hl => hDisjSub id hl hInR) (hRNotEmbL id hInR)
      | leaf x =>
        have hxR := hSU x (by simp [Compiler.BinderUsePartition.Tree.uses])
        have hxAll := hUsesR x hxR
        have hAw := hTree.leavesAway x hxAll
        have hOld := hTree.leavesOld x hxAll
        change EndAwayPred (fun m => treeOwns l m ∨ C.owns res0.embL m) x.2
        cases hx2 : x.2 with
        | pin _ => trivial
        | port m _ =>
          rw [hx2] at hAw hOld; change m < st.net.nextId at hOld
          rintro (⟨tg, hm⟩ | ⟨j, hj1, hj2, rfl⟩)
          · exact hAw ⟨tg, hNodesL _ hm⟩
          · have hge := res0.freshL j hj1 hj2; omega
    have hTreeR2 : TreeLive resL.st' r := by
      have hSubOfFind : ∀ {t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)} {id a b},
          t.find id = some (a, b) → (id, Tag.dupNeg) ∈ t.nodes ∧ (∀ z ∈ a.nodes, z ∈ t.nodes) ∧
          (∀ z ∈ b.nodes, z ∈ t.nodes) ∧ (∀ x ∈ a.uses, x ∈ t.uses) ∧ (∀ x ∈ b.uses, x ∈ t.uses) := by
        intro t; induction t with
        | erase _ => intro _ _ _ h; cases h
        | leaf _ => intro _ _ _ h; cases h
        | fork k la rb ihla ihrb =>
          intro id a b h; simp only [Compiler.BinderUsePartition.Tree.find] at h
          split at h
          · obtain rfl : k = id := by assumption
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes],
              fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz],
              fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz],
              fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx],
              fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, hx]⟩
          · cases hla : la.find id with
            | some p =>
              rw [hla] at h; obtain rfl := Option.some.inj h
              obtain ⟨h1, h2, h3, h4, h5⟩ := ihla hla
              exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, h1],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h2 z hz],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h3 z hz],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h4 x hx],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h5 x hx]⟩
            | none =>
              rw [hla] at h
              obtain ⟨h1, h2, h3, h4, h5⟩ := ihrb h
              exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, h1],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h2 z hz],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h3 z hz],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h4 x hx],
                fun x hx => by simp [Compiler.BinderUsePartition.Tree.uses, h5 x hx]⟩
      refine ⟨hTreeR1.noErase, hTreeR1.nodesNodup, ?_,
        fun x hx => hEndBelow_mono hNext12 (hTreeR1.leavesOld x hx), ?_, ?_, hTreeR1.leavesAway⟩
      · intro n tg hm
        exact (resL.nodes n tg).mpr (.inl ⟨hTreeR1.nodesLive n tg hm, fun hl => hDisjSub n hl ⟨tg, hm⟩, hRNotEmbL n ⟨tg, hm⟩⟩)
      · intro id a b hFind
        obtain ⟨hidR, haR, hbR, haU, hbU⟩ := hSubOfFind hFind
        obtain ⟨hwA, hwB⟩ := hTreeR1.forkWires id a b hFind
        have hidAw : EndAwayPred (fun m => treeOwns l m ∨ C.owns res0.embL m) (.port id 1) :=
          fun h => h.elim (fun hl => hDisjSub id hl ⟨.dupNeg, hidR⟩) (hRNotEmbL id ⟨.dupNeg, hidR⟩)
        exact ⟨resL.extWire _ _ hidAw (hAwR haR haU) hwA, resL.extWire _ _ hidAw (hAwR hbR hbU) hwB⟩
      · intro id a b hFind
        obtain ⟨hidR, _, _, _, _⟩ := hSubOfFind hFind
        obtain ⟨d, hReq, h1, h2, h3⟩ := hTreeR1.forkDesc id a b hFind
        have hlt := res0.st'.net.lt_nextId_of_mem (hTreeR1.nodesLive id .dupNeg hidR)
        have hReq' := resL.extReq id hlt (fun hl => hDisjSub id hl ⟨.dupNeg, hidR⟩) (hRNotEmbL id ⟨.dupNeg, hidR⟩)
        exact ⟨d, hReq'.trans hReq, h1, h2, h3⟩
    have hTargetRAwayL : EndAwayPred (fun m => treeOwns l m ∨ C.owns res0.embL m) (r.target Prod.snd) :=
      hAwR (fun _ h => h) (fun _ h => h)
    have hLiveR2 : CopyLive C resL.st' res0.embR (r.target Prod.snd) (copyC5Desc C false r) := by
      have hNodeR : ∀ j, 1 ≤ j → j ≤ C.size → (res0.embR j, C.tagAt j) ∈ resL.st'.net.nodes := fun j hj1 hj2 =>
        (resL.nodes ..).mpr (.inl ⟨copyLive_owns_mem hLiveR1 hj1 hj2, (hLNotEmbR j hj1 hj2).1, (hLNotEmbR j hj1 hj2).2⟩)
      have hAwEmbR : ∀ j s, 1 ≤ j → j ≤ C.size → EndAwayPred (fun m => treeOwns l m ∨ C.owns res0.embL m) (.port (res0.embR j) s) :=
        fun j _ hj1 hj2 h => h.elim (hLNotEmbR j hj1 hj2).1 (hLNotEmbR j hj1 hj2).2
      cases C with
      | id =>
        refine ⟨hNodeR 1 (by omega) (by decide),
          resL.extWire _ _ hTargetRAwayL (hAwEmbR 1 0 (by omega) (by decide)) hLiveR1.2.1,
          resL.extWire _ _ (hAwEmbR 1 1 (by omega) (by decide)) (hAwEmbR 1 2 (by omega) (by decide)) hLiveR1.2.2⟩
      | k =>
        refine ⟨hLiveR1.1, hLiveR1.2.1, hLiveR1.2.2.1,
          hNodeR 1 (by omega) (by decide), hNodeR 2 (by omega) (by decide), hNodeR 3 (by omega) (by decide),
          resL.extWire _ _ hTargetRAwayL (hAwEmbR 1 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 1 2 (by omega) (by decide)) (hAwEmbR 2 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 2 1 (by omega) (by decide)) (hAwEmbR 3 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 1 1 (by omega) (by decide)) (hAwEmbR 2 2 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2⟩
      | church2 =>
        have hlt5 := res0.st'.net.lt_nextId_of_mem (copyLive_owns_mem hLiveR1 (j := 5) (by omega) (by decide))
        have hReq5 := (resL.extReq (res0.embR 5) hlt5 (hLNotEmbR 5 (by omega) (by decide)).1 (hLNotEmbR 5 (by omega) (by decide)).2).trans hLiveR1.2.2.2.2.2.2.1
        refine ⟨hLiveR1.1,
          hNodeR 1 (by omega) (by decide), hNodeR 2 (by omega) (by decide), hNodeR 3 (by omega) (by decide),
          hNodeR 4 (by omega) (by decide), hNodeR 5 (by omega) (by decide), hReq5,
          resL.extWire _ _ hTargetRAwayL (hAwEmbR 1 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 1 2 (by omega) (by decide)) (hAwEmbR 2 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 2 2 (by omega) (by decide)) (hAwEmbR 3 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 3 1 (by omega) (by decide)) (hAwEmbR 4 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 2 1 (by omega) (by decide)) (hAwEmbR 4 1 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 1 1 (by omega) (by decide)) (hAwEmbR 5 0 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 5 1 (by omega) (by decide)) (hAwEmbR 3 2 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          resL.extWire _ _ (hAwEmbR 5 2 (by omega) (by decide)) (hAwEmbR 4 2 (by omega) (by decide)) hLiveR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    -- Step 4: Recurse on right subtree `r`!
    have hDisjR2 : ∀ n, treeOwns r n → ¬ C.owns res0.embR n := by
      intro n ⟨tg, hm⟩ ⟨j, hj1, hj2, hEq⟩
      have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive n tg (hNodesR _ hm))
      have hge := res0.freshR j hj1 hj2; omega
    have hLeavesR2 : ∀ x ∈ r.uses, EndAwayPred (C.owns res0.embR) x.2 := by
      intro x hx; have hb := hTree.leavesOld x (hUsesR x hx)
      cases hx2 : x.2 with
      | pin _ => trivial
      | port m _ =>
        rw [hx2] at hb; change m < st.net.nextId at hb
        rintro ⟨j, hj1, hj2, rfl⟩; have hge := res0.freshR j hj1 hj2; omega
    obtain ⟨resR⟩ := ihr (isRoot := false) (fun h => by cases h) hReach2 hTreeR2 hLiveR2 hDisjR2 hLeavesR2
    -- Combine `res0.tr ++ resL.trRun ++ resR.trRun` and `resL.copies ++ resR.copies`!
    have hFreshL : ∀ ce ∈ resL.copies, ∀ j, 1 ≤ j → j ≤ C.size → st.net.nextId ≤ ce.emb j := by
      intro ce hce j hj1 hj2
      rcases resL.freshCopies ce hce j hj1 hj2 with h1 | ⟨i, hi1, hi2, hEq⟩
      · omega
      · rw [hEq]; exact res0.freshL i hi1 hi2
    have hFreshR : ∀ ce ∈ resR.copies, ∀ j, 1 ≤ j → j ≤ C.size → st.net.nextId ≤ ce.emb j := by
      intro ce hce j hj1 hj2
      rcases resR.freshCopies ce hce j hj1 hj2 with h1 | ⟨i, hi1, hi2, hEq⟩
      · omega
      · rw [hEq]; exact res0.freshR i hi1 hi2
    have hDisjCopiesLR : ∀ ce1 ∈ resL.copies, ∀ ce2 ∈ resR.copies,
        ∀ i j, 1 ≤ i → i ≤ C.size → 1 ≤ j → j ≤ C.size → ce1.emb i ≠ ce2.emb j := by
      intro ce1 hce1 ce2 hce2 i j hi1 hi2 hj1 hj2 hEq
      have hMem1 : (ce1.emb i, C.tagAt i) ∈ resL.st'.net.nodes :=
        (resL.nodes ..).mpr (.inr ⟨ce1, hce1, i, hi1, hi2, rfl, rfl⟩)
      have hlt1 := resL.st'.net.lt_nextId_of_mem hMem1
      rcases resR.freshCopies ce2 hce2 j hj1 hj2 with hGe | ⟨k, hk1, hk2, hEq2⟩
      · omega
      · -- `ce2.emb j = res0.embR k` while `ce1.emb i` is either `≥ res0.st'.net.nextId` or `res0.embL m`!
        rcases resL.freshCopies ce1 hce1 i hi1 hi2 with hGe1 | ⟨m, hm1, hm2, hEq1⟩
        · have hMemR : (res0.embR k, C.tagAt k) ∈ res0.st'.net.nodes :=
            (res0.nodes ..).mpr (.inr (.inr ⟨k, hk1, hk2, rfl, rfl⟩))
          have hltR := res0.st'.net.lt_nextId_of_mem hMemR; omega
        · exact res0.disjLR m k hm1 hm2 hk1 hk2 (hEq1.symm.trans (hEq.trans hEq2))
    have hTreeOwnsSplit : ∀ n, treeOwns (.fork f l r) n ↔ n = f ∨ treeOwns l n ∨ treeOwns r n := by
      intro n; constructor
      · rintro ⟨tg, hm⟩
        simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (hr | hl) | hEq
        · exact .inr (.inr ⟨tg, hr⟩)
        · exact .inr (.inl ⟨tg, hl⟩)
        · exact .inl (Prod.mk.inj hEq).1
      · rintro (rfl | ⟨tg, hl⟩ | ⟨tg, hr⟩)
        · exact ⟨.dupNeg, hfInTr⟩
        · exact ⟨tg, hNodesL _ hl⟩
        · exact ⟨tg, hNodesR _ hr⟩
    refine ⟨⟨res0.fs ++ resL.fs ++ resR.fs, resR.st', resL.copies ++ resR.copies,
      (res0.tr.append resL.trRun).append resR.trRun,
      Nat.le_trans hNext01 (Nat.le_trans hNext12 resR.nextLe),
      by simp [Compiler.BinderUsePartition.Tree.uses, resL.sinksMatch, resR.sinksMatch],
      by simp [Compiler.BinderUsePartition.Tree.uses, resL.lenMatch, resR.lenMatch],
      fun ce hce j hj1 hj2 => by
        rcases List.mem_append.mp hce with h1 | h2
        · exact .inl (hFreshL ce h1 j hj1 hj2)
        · exact .inl (hFreshR ce h2 j hj1 hj2),
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · -- disjCopies
      intro r1 r2 ce1 ce2 hne h1 h2 i j hi1 hi2 hj1 hj2
      by_cases hr1 : r1 < resL.copies.length <;> by_cases hr2 : r2 < resL.copies.length
      · rw [List.getElem?_append_left hr1] at h1; rw [List.getElem?_append_left hr2] at h2
        exact resL.disjCopies r1 r2 ce1 ce2 hne h1 h2 i j hi1 hi2 hj1 hj2
      · rw [List.getElem?_append_left hr1] at h1; rw [List.getElem?_append_right (by omega)] at h2
        exact hDisjCopiesLR ce1 (List.mem_of_getElem? h1) ce2 (List.mem_of_getElem? h2) i j hi1 hi2 hj1 hj2
      · rw [List.getElem?_append_right (by omega)] at h1; rw [List.getElem?_append_left hr2] at h2
        exact (hDisjCopiesLR ce2 (List.mem_of_getElem? h2) ce1 (List.mem_of_getElem? h1) j i hj1 hj2 hi1 hi2).symm
      · rw [List.getElem?_append_right (by omega)] at h1; rw [List.getElem?_append_right (by omega)] at h2
        exact resR.disjCopies (r1 - resL.copies.length) (r2 - resL.copies.length) ce1 ce2 (by omega) h1 h2 i j hi1 hi2 hj1 hj2
    · -- copiesLive
      intro idx ce p e hcr htr
      by_cases hIdx : idx < resL.copies.length
      · rw [List.getElem?_append_left hIdx] at hcr
        have hIdxU : idx < l.uses.length := resL.lenMatch ▸ hIdx
        change (l.uses ++ r.uses)[idx]? = some (p, e) at htr
        rw [List.getElem?_append_left hIdxU] at htr
        have hL0 := resL.copiesLive idx ce p e hcr htr
        have hceInL : ce ∈ resL.copies := List.mem_of_getElem? hcr
        have hceNotR : ∀ j, 1 ≤ j → j ≤ C.size → ¬ treeOwns r (ce.emb j) ∧ ¬ C.owns res0.embR (ce.emb j) := by
          intro j hj1 hj2
          refine ⟨fun ⟨tg, hm⟩ => ?_, fun ⟨k, hk1, hk2, hEq⟩ => ?_⟩
          · have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive _ tg (hNodesR _ hm))
            have hge := hFreshL ce hceInL j hj1 hj2; omega
          · rcases resL.freshCopies ce hceInL j hj1 hj2 with hGe | ⟨m, hm1, hm2, hEq1⟩
            · have hlt := res0.st'.net.lt_nextId_of_mem ((res0.nodes ..).mpr (.inr (.inr ⟨k, hk1, hk2, rfl, rfl⟩))); omega
            · exact res0.disjLR m k hm1 hm2 hk1 hk2 (hEq1.symm.trans hEq)
        have hAwCe : ∀ j s, 1 ≤ j → j ≤ C.size → EndAwayPred (fun m => treeOwns r m ∨ C.owns res0.embR m) (.port (ce.emb j) s) :=
          fun j _ hj1 hj2 h => h.elim (hceNotR j hj1 hj2).1 (hceNotR j hj1 hj2).2
        have hAwE : EndAwayPred (fun m => treeOwns r m ∨ C.owns res0.embR m) e := by
          have hxAll : (p, e) ∈ (Compiler.BinderUsePartition.Tree.fork f l r).uses := hUsesL _ (List.mem_of_getElem? htr)
          have hAw := hTree.leavesAway (p, e) hxAll; have hOld := hTree.leavesOld (p, e) hxAll
          cases heC : e with
          | pin _ => trivial
          | port m _ =>
            rw [heC] at hAw hOld; change m < st.net.nextId at hOld
            rintro (⟨tg, hm⟩ | ⟨k, hk1, hk2, rfl⟩)
            · exact hAw ⟨tg, hNodesR _ hm⟩
            · have hge := res0.freshR k hk1 hk2; omega
        have hNodeCe : ∀ j, 1 ≤ j → j ≤ C.size → (ce.emb j, C.tagAt j) ∈ resR.st'.net.nodes := fun j hj1 hj2 =>
          (resR.nodes ..).mpr (.inl ⟨copyLive_owns_mem hL0 hj1 hj2, (hceNotR j hj1 hj2).1, (hceNotR j hj1 hj2).2⟩)
        cases C with
        | id =>
          exact ⟨hNodeCe 1 (by omega) (by decide),
            resR.extWire _ _ hAwE (hAwCe 1 0 (by omega) (by decide)) hL0.2.1,
            resR.extWire _ _ (hAwCe 1 1 (by omega) (by decide)) (hAwCe 1 2 (by omega) (by decide)) hL0.2.2⟩
        | k =>
          exact ⟨hL0.1, hL0.2.1, hL0.2.2.1,
            hNodeCe 1 (by omega) (by decide), hNodeCe 2 (by omega) (by decide), hNodeCe 3 (by omega) (by decide),
            resR.extWire _ _ hAwE (hAwCe 1 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 1 2 (by omega) (by decide)) (hAwCe 2 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 2 1 (by omega) (by decide)) (hAwCe 3 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 1 1 (by omega) (by decide)) (hAwCe 2 2 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2⟩
        | church2 =>
          have hlt5 := resL.st'.net.lt_nextId_of_mem (copyLive_owns_mem hL0 (j := 5) (by omega) (by decide))
          have hReq5 := (resR.extReq (ce.emb 5) hlt5 (hceNotR 5 (by omega) (by decide)).1 (hceNotR 5 (by omega) (by decide)).2).trans hL0.2.2.2.2.2.2.1
          exact ⟨hL0.1,
            hNodeCe 1 (by omega) (by decide), hNodeCe 2 (by omega) (by decide), hNodeCe 3 (by omega) (by decide),
            hNodeCe 4 (by omega) (by decide), hNodeCe 5 (by omega) (by decide), hReq5,
            resR.extWire _ _ hAwE (hAwCe 1 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 1 2 (by omega) (by decide)) (hAwCe 2 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 2 2 (by omega) (by decide)) (hAwCe 3 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 3 1 (by omega) (by decide)) (hAwCe 4 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 2 1 (by omega) (by decide)) (hAwCe 4 1 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 1 1 (by omega) (by decide)) (hAwCe 5 0 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 5 1 (by omega) (by decide)) (hAwCe 3 2 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            resR.extWire _ _ (hAwCe 5 2 (by omega) (by decide)) (hAwCe 4 2 (by omega) (by decide)) hL0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · rw [List.getElem?_append_right (by omega)] at hcr
        change (l.uses ++ r.uses)[idx]? = some (p, e) at htr
        rw [List.getElem?_append_right (by rw [← resL.lenMatch]; omega), ← resL.lenMatch] at htr
        exact resR.copiesLive (idx - resL.copies.length) ce p e hcr htr
    · -- nodes
      intro n tg
      rw [resR.nodes, resL.nodes, res0.nodes]
      constructor
      · rintro (⟨⟨(⟨hm, hnf, hnc⟩ | ⟨j, hj1, hj2, rfl, rfl⟩ | ⟨j, hj1, hj2, rfl, rfl⟩), hnl, hneL⟩ |
          ⟨ce, hce, j, hj1, hj2, rfl, rfl⟩, hnr, hneR⟩ | ⟨ce, hce, j, hj1, hj2, rfl, rfl⟩)
        · exact .inl ⟨hm, fun h => by rcases (hTreeOwnsSplit n).mp h with rfl | hl | hr <;> contradiction, hnc⟩
        · exact False.elim (hneL ⟨j, hj1, hj2, rfl⟩)
        · exact False.elim (hneR ⟨j, hj1, hj2, rfl⟩)
        · exact .inr ⟨ce, List.mem_append_left _ hce, j, hj1, hj2, rfl, rfl⟩
        · exact .inr ⟨ce, List.mem_append_right _ hce, j, hj1, hj2, rfl, rfl⟩
      · rintro (⟨hm, hntr, hnc⟩ | ⟨ce, hce, j, hj1, hj2, rfl, rfl⟩)
        · have hnf : n ≠ f := fun h => hntr ((hTreeOwnsSplit n).mpr (.inl h))
          have hnl : ¬ treeOwns l n := fun h => hntr ((hTreeOwnsSplit n).mpr (.inr (.inl h)))
          have hnr : ¬ treeOwns r n := fun h => hntr ((hTreeOwnsSplit n).mpr (.inr (.inr h)))
          have hlt := st.net.lt_nextId_of_mem hm
          have hneL : ¬ C.owns res0.embL n := fun ⟨j, hj1, hj2, hEq⟩ => by have := res0.freshL j hj1 hj2; omega
          have hneR : ¬ C.owns res0.embR n := fun ⟨j, hj1, hj2, hEq⟩ => by have := res0.freshR j hj1 hj2; omega
          exact .inl ⟨.inl ⟨.inl ⟨hm, hnf, hnc⟩, hnl, hneL⟩, hnr, hneR⟩
        · rcases List.mem_append.mp hce with h1 | h2
          · have hnotR : ¬ treeOwns r (ce.emb j) ∧ ¬ C.owns res0.embR (ce.emb j) := by
              refine ⟨fun ⟨tg', hm⟩ => ?_, fun ⟨k, hk1, hk2, hEq⟩ => ?_⟩
              · have hlt := st.net.lt_nextId_of_mem (hTree.nodesLive _ tg' (hNodesR _ hm))
                have hge := hFreshL ce h1 j hj1 hj2; omega
              · rcases resL.freshCopies ce h1 j hj1 hj2 with hGe | ⟨m, hm1, hm2, hEq1⟩
                · have hlt := res0.st'.net.lt_nextId_of_mem ((res0.nodes ..).mpr (.inr (.inr ⟨k, hk1, hk2, rfl, rfl⟩))); omega
                · exact res0.disjLR m k hm1 hm2 hk1 hk2 (hEq1.symm.trans hEq)
            exact .inl ⟨.inr ⟨ce, h1, j, hj1, hj2, rfl, rfl⟩, hnotR.1, hnotR.2⟩
          · exact .inr ⟨ce, h2, j, hj1, hj2, rfl, rfl⟩
    · -- extWire
      intro x y hx hy hxy
      have hEx := end_of_hasWire hxy
      have hEy := end_of_hasWire hxy.symm
      have hOldE : ∀ e, e ∈ FanNativeWires.ends st.net.wires → EndBelow st.net.nextId e := by
        intro e he; cases e with | pin _ => trivial | port m _ =>
          obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf0).declared he
          exact st.net.lt_nextId_of_mem hm
      have hAw0 : ∀ e, EndAwayPred (fun m => treeOwns (.fork f l r) m ∨ C.owns emb m) e →
          EndAwayPred (fun m => m = f ∨ C.owns emb m) e := by
        intro e hp; cases e with | pin _ => trivial | port m _ =>
          exact fun h => hp (h.elim (fun hEq => .inl ((hTreeOwnsSplit m).mpr (.inl hEq))) .inr)
      have hAwL : ∀ e, e ∈ FanNativeWires.ends st.net.wires →
          EndAwayPred (fun m => treeOwns (.fork f l r) m ∨ C.owns emb m) e →
          EndAwayPred (fun m => treeOwns l m ∨ C.owns res0.embL m) e := by
        intro e he hp; have hb := hOldE e he; cases e with | pin _ => trivial | port m _ =>
          change m < st.net.nextId at hb
          rintro (hl | ⟨j, hj1, hj2, rfl⟩)
          · exact hp (.inl ((hTreeOwnsSplit m).mpr (.inr (.inl hl))))
          · have := res0.freshL j hj1 hj2; omega
      have hAwR : ∀ e, e ∈ FanNativeWires.ends st.net.wires →
          EndAwayPred (fun m => treeOwns (.fork f l r) m ∨ C.owns emb m) e →
          EndAwayPred (fun m => treeOwns r m ∨ C.owns res0.embR m) e := by
        intro e he hp; have hb := hOldE e he; cases e with | pin _ => trivial | port m _ =>
          change m < st.net.nextId at hb
          rintro (hr | ⟨j, hj1, hj2, rfl⟩)
          · exact hp (.inl ((hTreeOwnsSplit m).mpr (.inr (.inr hr))))
          · have := res0.freshR j hj1 hj2; omega
      exact resR.extWire x y (hAwR x hEx hx) (hAwR y hEy hy)
        (resL.extWire x y (hAwL x hEx hx) (hAwL y hEy hy) (res0.extWire x y (hAw0 x hx) (hAw0 y hy) hxy))
    · -- extReq
      intro n hlt hntr hnc
      have hnf : n ≠ f := fun h => hntr ((hTreeOwnsSplit n).mpr (.inl h))
      have hnl : ¬ treeOwns l n := fun h => hntr ((hTreeOwnsSplit n).mpr (.inr (.inl h)))
      have hnr : ¬ treeOwns r n := fun h => hntr ((hTreeOwnsSplit n).mpr (.inr (.inr h)))
      have hneL : ¬ C.owns res0.embL n := fun ⟨j, hj1, hj2, hEq⟩ => by have := res0.freshL j hj1 hj2; omega
      have hneR : ¬ C.owns res0.embR n := fun ⟨j, hj1, hj2, hEq⟩ => by have := res0.freshR j hj1 hj2; omega
      rw [resR.extReq n (by omega) hnr hneR, resL.extReq n (by omega) hnl hneL, res0.extReq n hlt hnf hnc]

/-! ### Section 4B: Head-Duplicating Expansion (`idTerm`, `kTerm`, `church 2`) & Multi-Step Iteration (`O4`) -/

private theorem hasWire_unique {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {x y z : Endpoint} (h1 : g.HasWire x y) (h2 : g.HasWire x z) : y = z := by
  have hUniq : (FanNativeWires.ends g.wires).Nodup := ends_unique wf
  have hMemEnd : ∀ {ws : List Wire} {a b : Endpoint},
      ((a, b) ∈ ws ∨ (b, a) ∈ ws) → a ∈ FanNativeWires.ends ws := by
    intro ws a b hab
    rcases hab with h | h
    · exact List.mem_flatten.mpr ⟨[a, b], List.mem_map.mpr ⟨(a, b), h, rfl⟩, by simp⟩
    · exact List.mem_flatten.mpr ⟨[b, a], List.mem_map.mpr ⟨(b, a), h, rfl⟩, by simp⟩
  have go : ∀ (ws : List Wire), (FanNativeWires.ends ws).Nodup →
      ((x, y) ∈ ws ∨ (y, x) ∈ ws) → ((x, z) ∈ ws ∨ (z, x) ∈ ws) → y = z := by
    intro ws; induction ws with
    | nil => intro _ h1 _; cases h1 with | inl h => cases h | inr h => cases h
    | cons w ws ih =>
      intro hnd h1 h2
      obtain ⟨u, v⟩ := w
      have hCons : FanNativeWires.ends ((u, v) :: ws) = u :: v :: FanNativeWires.ends ws := rfl
      rw [hCons] at hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨huv, huWs⟩, hvWs, hNdWs⟩ := hnd
      simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
      rcases h1 with (⟨rfl, rfl⟩ | h1s) | (⟨rfl, rfl⟩ | h1s)
      · rcases h2 with (⟨_, rfl⟩ | h2s) | (⟨_, hvu⟩ | h2s)
        · rfl
        · exact False.elim (huWs (hMemEnd (.inl h2s)))
        · exact False.elim (huv hvu)
        · exact False.elim (huWs (hMemEnd (.inr h2s)))
      · rcases h2 with (⟨hux, _⟩ | h2s) | (⟨_, hvx⟩ | h2s)
        · subst hux; exact False.elim (huWs (hMemEnd (.inl h1s)))
        · exact ih hNdWs (.inl h1s) (.inl h2s)
        · subst hvx; exact False.elim (hvWs (hMemEnd (.inl h1s)))
        · exact ih hNdWs (.inl h1s) (.inr h2s)
      · rcases h2 with (⟨huv', _⟩ | h2s) | (⟨hzy, _⟩ | h2s)
        · exact False.elim (huv huv'.symm)
        · exact False.elim (hvWs (hMemEnd (.inl h2s)))
        · exact hzy.symm
        · exact False.elim (hvWs (hMemEnd (.inr h2s)))
      · rcases h2 with (⟨hux, _⟩ | h2s) | (⟨_, hvx⟩ | h2s)
        · subst hux; exact False.elim (huWs (hMemEnd (.inr h1s)))
        · exact ih hNdWs (.inr h1s) (.inl h2s)
        · subst hvx; exact False.elim (hvWs (hMemEnd (.inr h1s)))
        · exact ih hNdWs (.inr h1s) (.inr h2s)
  exact go g.wires hUniq h1 h2

/-- Indicator coloring on a well-formed net `g`: returns `true` iff `e = u₀ ∨ g.HasWire u₀ e`.
    Constant on every wire of `g` by `hasWire_unique wf`, allowing `SubstIso.wireMono` to prove
    `g.HasWire` directly without auxiliary wire-translation lemmas! -/
private theorem hasWire_indicator_mono {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    (u₀ : Endpoint) :
    let c : Endpoint → Bool := fun e => decide (e = u₀ ∨ g.HasWire u₀ e)
    ∀ a b, g.HasWire a b → c a = c b := by
  intro c a b hab
  by_cases ha0 : a = u₀
  · subst ha0; simp [c, hab]
  · by_cases hb0 : b = u₀
    · subst hb0; simp [c]; exact .inr hab.symm
    · by_cases hwa : g.HasWire u₀ a
      · exact False.elim (hb0 (hasWire_unique wf hab hwa.symm))
      · by_cases hwb : g.HasWire u₀ b
        · exact False.elim (ha0 (hasWire_unique wf hab.symm hwb.symm))
        · simp [c, ha0, hb0, hwa, hwb]

private theorem copyLive_mono_wires {C : DupCombinator} {st : RefState} {emb : Nat → Nat}
    {sink : Endpoint} {c5Desc : Option ResidualRequests.Descriptor}
    (hLive : CopyLive C st emb sink c5Desc)
    {c : Endpoint → Bool} (hMono : ∀ a b, st.net.HasWire a b → c a = c b) :
    ∀ wsN, (emit allLAPP [] (.port 0 0) rootBuilder C.term).1.wires = wsN ++ rootBuilder.wires →
      ∀ w ∈ wsN, c (mapCopyEnd emb sink w.1) = c (mapCopyEnd emb sink w.2) := by
  intro wsN hwsN w hw
  cases C with
  | id =>
    have hEq : wsN = [(.port 1 1, .port 1 2), (.port 0 0, .port 1 0)] :=
      List.append_cancel_right (hwsN.symm.trans rfl)
    subst hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hMono _ _ hLive.2.2
    · exact hMono _ _ hLive.2.1
  | k =>
    have hEq : wsN = [(.port 1 1, .port 2 2), (.port 2 1, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0)] :=
      List.append_cancel_right (hwsN.symm.trans rfl)
    subst hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.1
  | church2 =>
    have hEq : wsN = [(.port 5 2, .port 4 2), (.port 5 1, .port 3 2), (.port 1 1, .port 5 0),
        (.port 2 1, .port 4 1), (.port 3 1, .port 4 0), (.port 2 2, .port 3 0),
        (.port 1 2, .port 2 0), (.port 0 0, .port 1 0)] :=
      List.append_cancel_right (hwsN.symm.trans rfl)
    subst hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.2.1
    · exact hMono _ _ hLive.2.2.2.2.2.2.2.1

private theorem subtermAt_append {t u : Term} {p q : Source.Addr}
    (hp : Source.subtermAt t p = some u) :
    Source.subtermAt t (p ++ q) = Source.subtermAt u q := by
  induction p generalizing t with
  | nil => simp [Source.subtermAt] at hp; subst hp; rfl
  | cons e p ih =>
    cases t with
    | var _ => cases e <;> cases hp
    | lam b => cases e with | body => exact ih hp | _ => cases hp
    | app f a => cases e with | fn => exact ih hp | arg => exact ih hp | body => cases hp

private theorem subtermAt_substAt_of_mem_lexicalSites {M N : Term} (hN : N.Closed) {d : Nat}
    {p : Source.Addr} (hp : p ∈ lexicalSites d M) :
    Source.subtermAt (M.substitute (substAt N d)) p = some N := by
  induction M generalizing d p with
  | var j =>
    by_cases hjd : j = d
    · subst hjd; simp [lexicalSites] at hp; subst hp
      simp [Term.substitute, substAt_eq hN j, Source.subtermAt]
    · simp [lexicalSites, hjd] at hp
  | lam b ih =>
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact ih hp'
  | app f a ihf iha =>
    simp only [lexicalSites, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · exact ihf hp'
    · exact iha hp'

private theorem subtermAt_scoped_var_lt {t : Term} {d : Nat} (hsc : t.Scoped d)
    {r : Source.Addr} {k : Nat} (hVar : Source.subtermAt t r = some (.var k)) :
    k < d + r.count .body := by
  induction r generalizing t d with
  | nil =>
    simp [Source.subtermAt] at hVar; subst hVar; change k < d at hsc; simp; omega
  | cons e r ih =>
    cases t with
    | var _ => cases e <;> cases hVar
    | lam b =>
      cases e with
      | body =>
        have h := ih (t := b) (d := d + 1) hsc (by simpa [Source.subtermAt] using hVar)
        simp at h ⊢; omega
      | _ => cases hVar
    | app f a =>
      cases e with
      | fn =>
        have h := ih (t := f) hsc.1 (by simpa [Source.subtermAt] using hVar)
        simp at h ⊢; omega
      | arg =>
        have h := ih (t := a) hsc.2 (by simpa [Source.subtermAt] using hVar)
        simp at h ⊢; omega
      | body => cases hVar

private theorem list_append_prefix_cases {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) :
    (∃ t, c = a ++ t ∧ b = t ++ d) ∨ (∃ t, a = c ++ t ∧ d = t ++ b) := by
  induction a generalizing c with
  | nil => exact .inl ⟨c, rfl, by simpa using h⟩
  | cons x xs ih =>
    cases c with
    | nil => exact .inr ⟨x :: xs, rfl, by simpa using h.symm⟩
    | cons y ys =>
      obtain ⟨rfl, htl⟩ := List.cons.inj h
      rcases ih htl with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · exact .inl ⟨t, rfl, rfl⟩
      · exact .inr ⟨t, rfl, rfl⟩

/-- `LeafSiteSpec` holds for EVERY substitution `M.instantiate N` with closed `N` and `ps = lexicalSites 0 M`! -/
private theorem leafSiteSpec_instantiate {M N : Term} (hN : N.Closed) :
    LeafSiteSpec (M.instantiate N) (lexicalSites 0 M) := by
  refine ⟨lexicalSites_not_prefix_self, ?_, ?_⟩
  · intro p _ q s hb
    obtain ⟨_, r', hEq, _, _⟩ := LexicalSubterm.binder_iff.mp hb
    exact ⟨q ++ .body :: r', by rw [hEq, List.append_assoc]⟩
  · intro b hOut s hb p hp r hEq
    obtain ⟨body, q', hsEq, hLam, hVar⟩ := LexicalSubterm.binder_iff.mp hb
    rw [hEq] at hsEq
    have hSubP : Source.subtermAt (M.instantiate N) p = some N := subtermAt_substAt_of_mem_lexicalSites hN hp
    have hSubPR : Source.subtermAt (M.instantiate N) (p ++ r) = some (.var (q'.count .body)) := by
      rw [hsEq, subtermAt_append hLam]; exact hVar
    rw [subtermAt_append hSubP] at hSubPR
    have hLt : q'.count .body < r.count .body := by
      simpa using subtermAt_scoped_var_lt hN hSubPR
    rcases list_append_prefix_cases hsEq with ⟨t, hB, _⟩ | ⟨t, hP, hTail⟩
    · exact hOut p hp t hB
    · cases t with
      | nil => exact hOut p hp [] (by simpa using hP.symm)
      | cons e t' =>
        simp only [List.cons_append, List.cons.injEq] at hTail
        have hCnt := congrArg (List.count Branch.body) hTail.2
        simp only [List.count_append] at hCnt
        omega

/-- Every `.dupNeg` fork in an initial compiled state `refInit allLAPP t` satisfies `FrontValid t`. -/
private theorem frontValid_initial {t : Term} (ct : t.Closed) :
    ∀ n tg d, (n, tg) ∈ (refInit allLAPP t).net.nodes → SoleFanAncestry.Fan tg →
      FrontCopyFanHistory.requestAt (refInit allLAPP t) n = some d → FrontValid t d := by
  intro n tg d hm hfan hreq
  rcases hfan with rfl | rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP t n hm)
  · have hBase := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
    unfold FrontCopyFanHistory.requestAt at hreq
    rw [hBase] at hreq
    simp only [FrontCopyFanHistory.history, refInit, Option.map_eq_some_iff] at hreq
    obtain ⟨q, hq, rfl⟩ := hreq
    exact FrontValid.initial hq

/-- **Duplicating (`k ≥ 2`-Occurrence) Head-β Trace Lifting (`duplicating_head_beta_trace_lift`)**:
    for ANY `C ∈ {.id, .k, .church2}` (`idTerm`, `kTerm`, `church 2`) and ANY `M` (`M.Scoped 1`)
    with `k = (lexicalSites 0 M).length ≥ 2`:
    1. Run the 2 forced head steps `initial M C.term → afterBeta M C.term`,
    2. Run `copy_through_tree` to duplicate `C.term` through `M`'s entire balanced binder tree
       (consuming all `k - 1` forks, with `k - 1` genuine `COMM`s and `3(k - 1)` `ANN`s for `church 2`!),
    3. Match the resulting state with `refInit allLAPP (M.instantiate C.term)` via `emit_subst_iso` +
       `hasWire_indicator_mono` + `addrMapHom` (for `id`/`k`) / `church2DescHom` (for `church 2`)!
    Therefore EVERY `FrontCopyFanHistory.compareRequests` trace on `M.instantiate C.term` lifts to
    `(.app (.lam M) C.term)` with identical `graphOf`! -/
theorem duplicating_head_beta_trace_lift (C : DupCombinator) {M : Term} (hM : M.Scoped 1)
    (hDup : 2 ≤ (lexicalSites 0 M).length)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP (M.instantiate C.term)) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (.app (.lam M) C.term)) z' ∧
      graphOf z'.net = graphOf z.net := by
  have hN : C.term.Closed := C.closed
  have cSrc : (FrozenHeadBeta.source M C.term).Closed := ⟨hM, hN⟩
  have cInst : (M.instantiate C.term).Closed := (Term.Beta.contract M C.term).scoped cSrc
  have hHead := (FrozenHeadBeta.trace FrontCopyFanHistory.compareRequests cSrc).1
  have hTwo := FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests cSrc
  let mOut := emit allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
  let uSites := useLocations allLAPP [.fn, .body] (.port 2 2) headBetaPrefix 0 M
  let trTree := layout mOut.1.next uSites
  let bOut := bindTree mOut.1 (.port 2 1) (binderSinks mOut.2)
  let fullOut := emit allLAPP [.arg] (.port 1 1) bOut C.term
  have hPrefInv : BuilderBelow headBetaPrefix := by
    intro z hz; simp [headBetaPrefix] at hz; rcases hz with rfl | rfl | rfl <;> decide
  have hRootInv : BuilderBelow rootBuilder := by
    intro z hz; simp [rootBuilder] at hz; subst hz; decide
  have hMBnds := emit_bounds allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M hPrefInv
  have hProjU : uSites.map Prod.snd = binderSinks mOut.2 :=
    Compiler.binder_locations M allLAPP [.fn, .body] (.port 2 2) headBetaPrefix
  have hPathsU : uSites.map Prod.fst = lexicalSites 0 M :=
    Compiler.location_paths M allLAPP [.fn, .body] (.port 2 2) headBetaPrefix 0
  have hLenU : 2 ≤ uSites.length := by have := congrArg List.length hPathsU; simp at this; omega
  have hBuildT := Compiler.BinderUsePartition.build_layout Prod.snd mOut.1 (.port 2 1) uSites
  rw [hProjU] at hBuildT
  have hSpecT := Compiler.BinderUsePartition.layout_spec mOut.1.next uSites
  have hAllocEq : Compiler.BinderUsePartition.allocated mOut.1 bOut = trTree.nodes := by
    have h := Compiler.BinderUsePartition.allocated_eq Prod.snd mOut.1 (.port 2 1) uSites
    simpa [hProjU, bOut, trTree] using h
  have hBInv : BuilderBelow bOut := by
    intro z hz; change z ∈ bOut.nodes at hz; rw [hBuildT.2.1, List.mem_append] at hz
    rcases hz with hT | hM'
    · have hm : z.1 ∈ (trTree.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hT, rfl⟩)
      rw [hSpecT.2.2, List.mem_range'] at hm; obtain ⟨j, hj, hEq⟩ := hm
      change z.1 < bOut.next; rw [hBuildT.1]; omega
    · have hlt := hMBnds.1 z hM'; change z.1 < mOut.1.next at hlt; change z.1 < bOut.next; rw [hBuildT.1]; omega
  have hBNextGe : mOut.1.next ≤ bOut.next := by change mOut.1.next ≤ bOut.next; rw [hBuildT.1]; omega
  have hTreeIds : ∀ z ∈ trTree.nodes, mOut.1.next ≤ z.1 ∧ z.1 < bOut.next := by
    intro z hz
    have hm : z.1 ∈ (trTree.nodes.map Prod.fst).reverse := List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
    rw [hSpecT.2.2, List.mem_range'] at hm; obtain ⟨j, hj, hEq⟩ := hm
    rw [hBuildT.1]; omega
  -- Because `uSites.length ≥ 2`, `trTree` is a `.fork f₀ l₀ r₀` (and contains NO `.erase` nodes)!
  have hNoEraseAll : ∀ (t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)),
      t.Balanced → 0 < t.uses.length → ∀ n tg, (n, tg) ∈ t.nodes → tg = .dupNeg := by
    intro t; induction t with
    | erase _ => intro _ hpos; simp [Compiler.BinderUsePartition.Tree.uses] at hpos
    | leaf _ => intro _ _ _ _ h; cases h
    | fork _ la rb ihla ihrb =>
      intro hb _ n tg hm
      simp only [Compiler.BinderUsePartition.Tree.nodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (hr | hl) | hEq
      · exact ihrb hb.2.2.2.2 hb.2.1 n tg hr
      · exact ihla hb.2.2.2.1 hb.1 n tg hl
      · exact (Prod.mk.inj hEq).2
  have hTrIsFork : ∃ f₀ l₀ r₀, trTree = .fork f₀ l₀ r₀ := by
    have hU : trTree.uses = uSites := hSpecT.1
    cases hEq : trTree with
    | erase _ =>
      rw [hEq] at hU; rw [← hU] at hLenU; simp [Compiler.BinderUsePartition.Tree.uses] at hLenU
    | leaf _ =>
      rw [hEq] at hU; simp [Compiler.BinderUsePartition.Tree.uses] at hU
      have := congrArg List.length hU; simp at this; omega
    | fork f₀ l₀ r₀ => exact ⟨f₀, l₀, r₀, rfl⟩
  -- Relocate `C.term` into `bOut`!
  have hBaseM : 3 ≤ mOut.1.next := by have := hMBnds.2.1; exact this
  have hDeltaN : 1 ≤ bOut.next := by omega
  let deltaN := bOut.next - 1
  have hDeltaEq : deltaN = bOut.next - 1 := rfl
  let epArg : Endpoint → Endpoint := fun
    | .pin k => .pin k
    | .port 0 _ => .port 1 1
    | .port k s => .port (k + deltaN) s
  have renArg : Relocation rootBuilder bOut (· + deltaN) epArg :=
    ⟨fun k => by change 1 + k + deltaN = bOut.next + k; omega,
     fun k s => by change epArg (.port (1 + k) s) = .port (bOut.next + k) s; simp [epArg]; omega⟩
  have hEmitArg := Compiler.IdentityOperandEmission.emit_relocate renArg (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) C.term (.port 0 0)
  obtain ⟨kN, nsN, wsN, hnxN, hnyN, hxnN, hynN, hxwN, hywN, hidsN, hendsN⟩ := hEmitArg.1
  let nOut := (emit allLAPP [] (.port 0 0) rootBuilder C.term).1
  have hSizeN : nOut.next = C.size + 1 := copyLive_root_size C
  have hInitNodes : (FrozenHeadBeta.initial M C.term).net.nodes = fullOut.1.nodes.reverse := rfl
  have hInitWires : (FrozenHeadBeta.initial M C.term).net.wires = fullOut.1.wires.reverse := rfl
  have wfInit := compileRoot_wellFormed allLAPP (FrozenHeadBeta.source M C.term) cSrc
  have wfRot := hTwo.1.wellFormed wfInit
  have wfAfter := hTwo.2.wellFormed wfRot
  have hExtArg := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOut C.term
  have hExtBody := Compiler.CompiledForks.emit_extends allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
  have hBig2 : 2 < FrozenHeadBeta.base M C.term := by
    have h2 : (2, Tag.lam) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
      List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_right _ (hExtBody.nodes (by simp [headBetaPrefix]))))
    exact (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem h2
  -- Exact node membership of `afterBeta M C.term`:
  have hAfterNode : ∀ n tg, (n, tg) ∈ (FrozenHeadBeta.afterBeta M C.term).net.nodes ↔
      (n = FrozenHeadBeta.base M C.term + 1 ∧ tg = .nfrcNeg) ∨
      (3 ≤ n ∧ (n, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes) := by
    intro n tg
    unfold FrozenHeadBeta.afterBeta; rw [FanExchangeGraph.contract_member]
    change ((_ ∧ n ≠ 2 ∧ n ≠ FrozenHeadBeta.base M C.term) ∨ ∃ j, (j, tg) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    change ((n, tg) ∈ (FrozenHeadBeta.rotated M C.term).net.nodes ∧ _ ∧ _) ↔ _
    unfold FrozenHeadBeta.rotated; rw [FanExchangeGraph.contract_member]
    change (((_ ∧ n ≠ 1 ∧ n ≠ 0) ∨ ∃ j, (j, tg) ∈ [(0, Tag.app), (1, Tag.nfrcNeg)] ∧ n = FrozenHeadBeta.base M C.term + j) ∧ _ ∧ _) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨nd, h1, h0⟩ | ⟨j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩), h2, hb⟩
      · exact .inr ⟨by omega, nd⟩
      · exact False.elim (hb rfl)
      · exact .inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨lo, nd⟩)
      · exact ⟨.inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩, by omega, by omega⟩
      · have hi := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem nd
        change n < FrozenHeadBeta.base M C.term at hi
        exact ⟨.inl ⟨nd, by omega, by omega⟩, by omega, by omega⟩
  have hAfterNextGt : FrozenHeadBeta.base M C.term + 1 < (FrozenHeadBeta.afterBeta M C.term).net.nextId := by
    have hMem := (hAfterNode (FrozenHeadBeta.base M C.term + 1) .nfrcNeg).mpr (.inl ⟨rfl, rfl⟩)
    exact (FrozenHeadBeta.afterBeta M C.term).net.lt_nextId_of_mem hMem
  -- Helper: any wire of `initial M C.term` whose endpoints are away from `{0, 1, 2}` survives into `afterBeta`!
  have hWireSurviveAfter : ∀ x y, (FrozenHeadBeta.initial M C.term).net.HasWire x y →
      (∀ m s, x = .port m s → 3 ≤ m) → (∀ m s, y = .port m s → 3 ≤ m) →
      (FrozenHeadBeta.afterBeta M C.term).net.HasWire x y := by
    intro x y hxy hx hy
    have hAw1 : ∀ (e : Endpoint), (∀ m s, e = .port m s → 3 ≤ m) → e.away 1 0 := by
      intro e he; cases e with | pin _ => trivial | port m s => have := he m s rfl; exact ⟨by omega, by omega⟩
    have hAw2 : ∀ (e : Endpoint), e ∈ FanNativeWires.ends (FrozenHeadBeta.initial M C.term).net.wires →
        (∀ m s, e = .port m s → 3 ≤ m) → e.away 2 (FrozenHeadBeta.base M C.term) := by
      intro e he h3; cases e with
      | pin _ => trivial
      | port m s =>
        obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfInit).declared he
        have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hm
        have := h3 m s rfl; change m < FrozenHeadBeta.base M C.term at hlt; exact ⟨by omega, by omega⟩
    have hRot : (FrozenHeadBeta.rotated M C.term).net.HasWire x y :=
      wire_retain hxy (hAw1 x hx) (hAw1 y hy)
    exact wire_retain hRot (hAw2 x (end_of_hasWire hxy) hx) (hAw2 y (end_of_hasWire hxy.symm) hy)
  -- Helper: splice across `(.port 2 1, a)` and `(.port 1 1, b)` in `afterBeta` via `FrozenHeadWires.wire_iff`!
  have hAfterSplice : ∀ a b,
      (FrozenHeadBeta.initial M C.term).net.HasWire (.port 2 1) a →
      (FrozenHeadBeta.initial M C.term).net.HasWire (.port 1 1) b →
      (∀ m s, a = .port m s → 3 ≤ m) → (∀ m s, b = .port m s → 3 ≤ m) →
      a ≠ b →
      (FrozenHeadBeta.afterBeta M C.term).net.HasWire a b := by
    intro a b hwa hwb ha3 hb3 hab
    apply (FrozenHeadWires.wire_iff cSrc ..).mpr
    refine ⟨hab, fun c arg hMono => ?_⟩
    have h1 := hwa.elim (fun w => hMono _ _ w) (fun w => (hMono _ _ w).symm)
    have h2 := hwb.elim (fun w => hMono _ _ w) (fun w => (hMono _ _ w).symm)
    have hPull : ∀ e, (∀ m s, e = .port m s → 3 ≤ m) →
        FrozenHeadWires.pull (FrozenHeadBeta.base M C.term + 1) arg c e = c e := by
      intro e he; cases e with
      | pin _ => rfl
      | port m s => have := he m s rfl; simp [FrozenHeadWires.pull, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
    have hEq21 : FrozenHeadWires.pull (FrozenHeadBeta.base M C.term + 1) arg c (.port 2 1) =
        FrozenHeadWires.pull (FrozenHeadBeta.base M C.term + 1) arg c (.port 1 1) := rfl
    rw [← hPull a ha3, ← hPull b hb3, ← h1, hEq21, h2]
  have hAfterRootPin : (FrozenHeadBeta.afterBeta M C.term).net.HasWire (.pin 0) (.port (FrozenHeadBeta.base M C.term + 1) 1) := by
    apply (FrozenHeadWires.wire_iff cSrc ..).mpr
    refine ⟨(by intro h; cases h), fun c arg hMono => ?_⟩
    have hW : (.pin 0, .port 0 1) ∈ (FrozenHeadBeta.initial M C.term).net.wires :=
      List.mem_reverse.mpr (hExtArg.wires (by rw [hBuildT.2.2]; exact List.mem_append_right _ (hExtBody.wires (by simp [headBetaPrefix]))))
    simpa [FrozenHeadWires.pull] using hMono _ _ hW
  have hAfterBodyWire : ∀ e, (FrozenHeadBeta.initial M C.term).net.HasWire (.port 2 2) e →
      (∀ m s, e = .port m s → 3 ≤ m) →
      (FrozenHeadBeta.afterBeta M C.term).net.HasWire (.port (FrozenHeadBeta.base M C.term + 1) 0) e := by
    intro e hwe he3
    apply (FrozenHeadWires.wire_iff cSrc ..).mpr
    refine ⟨?_, fun c arg hMono => ?_⟩
    · intro hEq; rw [← hEq] at hwe
      obtain ⟨_, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfInit).declared (end_of_hasWire hwe.symm)
      have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hm
      change FrozenHeadBeta.base M C.term + 1 < FrozenHeadBeta.base M C.term at hlt; omega
    · have h1 := hwe.elim (fun w => hMono _ _ w) (fun w => (hMono _ _ w).symm)
      have hPullE : FrozenHeadWires.pull (FrozenHeadBeta.base M C.term + 1) arg c e = c e := by
        cases e with | pin _ => rfl | port m s => have := he3 m s rfl; simp [FrozenHeadWires.pull, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
      rw [← hPullE, ← h1]; simp [FrozenHeadWires.pull]
  -- Helper: every leaf sink of `uSites` is either `.port 2 2` or `.port m s` with `3 ≤ m < mOut.1.next`!
  -- Wait: can a leaf sink of `uSites` be `.port 2 2`? ONLY if `M = .var 0`, which has `(lexicalSites 0 M).length = 1 < 2`!
  obtain ⟨_, _, _, _, _, _, _, hUsesM⟩ := emit_new_fragment allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
  have hLeafInM : ∀ x ∈ trTree.uses, ∃ m s, x.2 = .port m s ∧ 3 ≤ m ∧ m < mOut.1.next := by
    intro x hx
    rw [hSpecT.1] at hx
    have hMemS : x.2 ∈ binderSinks mOut.2 := hProjU ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    rcases List.mem_filterMap.mp hMemS with ⟨⟨idx, ep⟩, hmU, hEq⟩
    cases idx with
    | succ _ => simp at hEq
    | zero =>
      simp only [Option.some.injEq] at hEq; subst hEq
      rcases hUsesM (0, x.2) hmU with hRoot22 | ⟨m, s, hEq2, h1, h2⟩
      · -- `x.2 = .port 2 2` implies `M` is `.var 0` (since only `.var` returns `sink` as a use!), contradicting `hDup : 2 ≤ ...`!
        exfalso
        have hNoSink : ∀ (t : Term) (p : Source.Addr) (sink : Endpoint) (s : Builder) (d : Nat),
            BuilderBelow s → EndBelow s.next sink → 2 ≤ (lexicalSites d t).length →
            ∀ u ∈ (emit allLAPP p sink s t).2, u.2 ≠ sink := by
          intro t; induction t with
          | var j => intro _ _ _ d _ _ h2; by_cases h : j = d <;> simp [lexicalSites, h] at h2
          | lam b _ =>
            intro p sink s d hbs hs _ u hu
            obtain ⟨⟨idx, ep'⟩, hmB, hO⟩ := List.mem_filterMap.mp hu
            cases idx with
            | zero => simp at hO
            | succ idx' =>
              simp only [Option.some.injEq] at hO
              obtain ⟨_, rfl⟩ := Prod.mk.inj hO
              obtain ⟨_, _, _, _, _, _, _, hUB⟩ := emit_new_fragment allLAPP (p ++ [.body]) (.port s.next 2) ((s.cell .lam).link sink (.port s.next 0)) b
              rcases hUB _ hmB with hEq2 | ⟨m, sl, hEqM, lo, _⟩
              · intro hEq; dsimp only at hEq2; rw [hEq] at hEq2; rw [hEq2] at hs; change s.next < s.next at hs; omega
              · intro hEq; dsimp only at hEqM; rw [hEq] at hEqM; rw [hEqM] at hs; change m < s.next at hs; change s.next + 1 ≤ m at lo; omega
          | app f a _ _ =>
            intro p sink s d hbs hs _ u hu
            simp only [emit, allLAPP, List.mem_append] at hu
            rcases hu with hF | hA
            · obtain ⟨_, _, _, _, _, _, _, hUF⟩ := emit_new_fragment allLAPP (p ++ [.fn]) (.port s.next 2) ((s.cell .lapp).link sink (.port s.next 0)) f
              rcases hUF _ hF with hEq2 | ⟨m, sl, hEqM, lo, _⟩
              · intro hEq; rw [hEq] at hEq2; rw [hEq2] at hs; change s.next < s.next at hs; omega
              · intro hEq; rw [hEq] at hEqM; rw [hEqM] at hs; change m < s.next at hs; change s.next + 1 ≤ m at lo; omega
            · obtain ⟨_, _, _, _, _, _, _, hUA⟩ := emit_new_fragment allLAPP (p ++ [.arg]) (.port s.next 1)
                (emit allLAPP (p ++ [.fn]) (.port s.next 2) ((s.cell .lapp).link sink (.port s.next 0)) f).1 a
              have hFB := emit_bounds allLAPP (p ++ [.fn]) (.port s.next 2) ((s.cell .lapp).link sink (.port s.next 0)) f
                (builderBelow_cell_link hbs .lapp _ _)
              rcases hUA _ hA with hEq1 | ⟨m, sl, hEqM, lo, _⟩
              · intro hEq; rw [hEq] at hEq1; rw [hEq1] at hs; change s.next < s.next at hs; omega
              · intro hEq; rw [hEq] at hEqM; rw [hEqM] at hs; change m < s.next at hs; have := hFB.2.1; change s.next + 1 ≤ _ at this; omega
        exact hNoSink M [.fn, .body] (.port 2 2) headBetaPrefix 0 hPrefInv (by change 2 < 3; omega) hDup (0, x.2) hmU hRoot22
      · exact ⟨m, s, hEq2, h1, h2⟩
  -- Build `TreeLive (FrozenHeadBeta.afterBeta M C.term) trTree`!
  have hTreeLiveAfter : TreeLive (FrozenHeadBeta.afterBeta M C.term) trTree := by
    have hTreeNodup : (trTree.nodes.map Prod.fst).Nodup := by
      have hRange := hSpecT.2.2
      have hNdR : (List.range' mOut.1.next trTree.nodes.length).Nodup := List.nodup_range'
      rw [← hRange] at hNdR
      have revNd : ∀ {l : List Nat}, l.reverse.Nodup → l.Nodup := by
        intro l; induction l with
        | nil => intro _; exact .nil
        | cons a l ih =>
          intro h; simp only [List.reverse_cons] at h
          have hApp := List.nodup_append.mp h
          refine List.nodup_cons.mpr ⟨fun hm => hApp.2.2 a (List.mem_reverse.mpr hm) a List.mem_cons_self rfl, ih hApp.1⟩
      exact revNd hNdR
    refine ⟨hNoEraseAll trTree hSpecT.2.1 (by rw [hSpecT.1]; omega), hTreeNodup, ?_, ?_, ?_, ?_, ?_⟩
    · intro n tg hm
      have hInInit : (n, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
        List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_left _ hm))
      have hId := hTreeIds (n, tg) hm
      exact (hAfterNode n tg).mpr (.inr ⟨by omega, hInInit⟩)
    · intro x hx
      obtain ⟨m, s, hxm, _, hmlt⟩ := hLeafInM x hx
      rw [hxm]; change m < (FrozenHeadBeta.afterBeta M C.term).net.nextId
      have hMemM : ∃ tg, (m, tg) ∈ mOut.1.nodes := emit_covers_range allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M m
        (by obtain ⟨_, _, hxm', h3, _⟩ := hLeafInM x hx; rw [hxm] at hxm'; obtain ⟨rfl, _⟩ := Endpoint.port.inj hxm'; exact h3) hmlt
      obtain ⟨tg, htg⟩ := hMemM
      have hInInit : (m, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
        List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_right _ htg))
      have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInInit
      change m < FrozenHeadBeta.base M C.term at hlt; omega
    · intro id la rb hFind
      have hWRoot : ∀ (t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) (src : Endpoint),
          (src, t.target Prod.snd) ∈ t.wires Prod.snd src := by
        intro t src; cases t <;> simp [Compiler.BinderUsePartition.Tree.wires, Compiler.BinderUsePartition.Tree.target]
      have hGo : ∀ (t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)) (src : Endpoint) {k u v},
          t.find k = some (u, v) →
          (k, Tag.dupNeg) ∈ t.nodes ∧
          (.port k 1, u.target Prod.snd) ∈ t.wires Prod.snd src ∧
          (.port k 2, v.target Prod.snd) ∈ t.wires Prod.snd src ∧
          (∀ z ∈ u.nodes, z ∈ t.nodes) ∧ (∀ z ∈ v.nodes, z ∈ t.nodes) ∧
          (∀ x ∈ u.uses, x ∈ t.uses) ∧ (∀ x ∈ v.uses, x ∈ t.uses) := by
        intro t; induction t with
        | erase _ => intro _ _ _ _ h; cases h
        | leaf _ => intro _ _ _ _ h; cases h
        | fork x a b iha ihb =>
          intro src k u v h; simp only [Compiler.BinderUsePartition.Tree.find] at h
          split at h
          · obtain rfl : x = k := by assumption
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            refine ⟨by simp [Compiler.BinderUsePartition.Tree.nodes],
              by simp [Compiler.BinderUsePartition.Tree.wires, hWRoot],
              by simp [Compiler.BinderUsePartition.Tree.wires, hWRoot],
              fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz],
              fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, hz],
              fun y hy => by simp [Compiler.BinderUsePartition.Tree.uses, hy],
              fun y hy => by simp [Compiler.BinderUsePartition.Tree.uses, hy]⟩
          · cases ha : a.find k with
            | some p =>
              rw [ha] at h; obtain rfl := Option.some.inj h
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := iha (.port x 1) ha
              exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, h1],
                by simp [Compiler.BinderUsePartition.Tree.wires, h2],
                by simp [Compiler.BinderUsePartition.Tree.wires, h3],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h4 z hz],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h5 z hz],
                fun y hy => by simp [Compiler.BinderUsePartition.Tree.uses, h6 y hy],
                fun y hy => by simp [Compiler.BinderUsePartition.Tree.uses, h7 y hy]⟩
            | none =>
              rw [ha] at h
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ihb (.port x 2) h
              exact ⟨by simp [Compiler.BinderUsePartition.Tree.nodes, h1],
                by simp [Compiler.BinderUsePartition.Tree.wires, h2],
                by simp [Compiler.BinderUsePartition.Tree.wires, h3],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h4 z hz],
                fun z hz => by simp [Compiler.BinderUsePartition.Tree.nodes, h5 z hz],
                fun y hy => by simp [Compiler.BinderUsePartition.Tree.uses, h6 y hy],
                fun y hy => by simp [Compiler.BinderUsePartition.Tree.uses, h7 y hy]⟩
      obtain ⟨hidT, hw1, hw2, haN, hbN, haU, hbU⟩ := hGo trTree (.port 2 1) hFind
      have hid3 : 3 ≤ id := by have := (hTreeIds _ hidT).1; omega
      have hTarget3 : ∀ (sub : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)),
          (∀ z ∈ sub.nodes, z ∈ trTree.nodes) → (∀ x ∈ sub.uses, x ∈ trTree.uses) →
          ∀ m s, sub.target Prod.snd = .port m s → 3 ≤ m := by
        intro sub hSN hSU m s hEq; cases sub with
        | erase k =>
          obtain ⟨rfl, _⟩ := Endpoint.port.inj hEq
          have hmem : (k, Tag.eraNeg) ∈ trTree.nodes := hSN _ (by simp [Compiler.BinderUsePartition.Tree.nodes])
          have := (hTreeIds _ hmem).1; omega
        | fork k _ _ =>
          obtain ⟨rfl, _⟩ := Endpoint.port.inj hEq
          have hmem : (k, Tag.dupNeg) ∈ trTree.nodes := hSN _ (by simp [Compiler.BinderUsePartition.Tree.nodes])
          have := (hTreeIds _ hmem).1; omega
        | leaf x =>
          obtain ⟨m', s', hxm', h3, _⟩ := hLeafInM x (hSU x (by simp [Compiler.BinderUsePartition.Tree.uses]))
          change x.2 = .port m s at hEq; rw [hxm'] at hEq; obtain ⟨rfl, _⟩ := Endpoint.port.inj hEq; exact h3
      have hw1Init : (FrozenHeadBeta.initial M C.term).net.HasWire (.port id 1) (la.target Prod.snd) :=
        .inl (List.mem_reverse.mpr (hExtArg.wires (by rw [hBuildT.2.2]; exact List.mem_append_left _ hw1)))
      have hw2Init : (FrozenHeadBeta.initial M C.term).net.HasWire (.port id 2) (rb.target Prod.snd) :=
        .inl (List.mem_reverse.mpr (hExtArg.wires (by rw [hBuildT.2.2]; exact List.mem_append_left _ hw2)))
      exact ⟨hWireSurviveAfter _ _ hw1Init (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact hid3) (hTarget3 la haN haU),
             hWireSurviveAfter _ _ hw2Init (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact hid3) (hTarget3 rb hbN hbU)⟩
    · -- forkDesc
      intro id la rb hFind
      have hFindInNodes : ∀ {t : Compiler.BinderUsePartition.Tree (Source.Addr × Endpoint)} {k u v},
          t.find k = some (u, v) → (k, Tag.dupNeg) ∈ t.nodes := by
        intro t; induction t with
        | erase _ => intro _ _ _ h; cases h
        | leaf _ => intro _ _ _ h; cases h
        | fork x a b iha ihb =>
          intro k _ _ h; simp only [Compiler.BinderUsePartition.Tree.find] at h
          split at h
          · subst_vars; simp [Compiler.BinderUsePartition.Tree.nodes]
          · cases ha : a.find k with
            | some _ => rw [ha] at h; simp [Compiler.BinderUsePartition.Tree.nodes, iha ha]
            | none => rw [ha] at h; simp [Compiler.BinderUsePartition.Tree.nodes, ihb h]
      have hidT : (id, Tag.dupNeg) ∈ trTree.nodes := hFindInNodes hFind
      have hidBnd := hTreeIds _ hidT
      have hInB : (id, Tag.dupNeg) ∈ bOut.nodes := by rw [hBuildT.2.1]; exact List.mem_append_left _ hidT
      have hInAlloc : (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated mOut.1 bOut := hAllocEq ▸ hidT
      have hInInit : (id, Tag.dupNeg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
        List.mem_reverse.mpr (hExtArg.nodes hInB)
      have hInRot : (id, Tag.dupNeg) ∈ (FrozenHeadBeta.rotated M C.term).net.nodes :=
        contract_retains_node hInInit (by omega) (by omega)
      have hltBase := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInInit
      change id < FrozenHeadBeta.base M C.term at hltBase
      have hBaseA := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cSrc hHead.steps
      have hPres2 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) C.term))
        hTwo.2 hInRot (by change id ≠ 2; omega) (by change id ≠ FrozenHeadBeta.base M C.term; omega)
      have hPres1 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) C.term))
        hTwo.1 hInInit (by change id ≠ 1; omega) (by change id ≠ 0; omega)
      have hReqEq : FrontCopyFanHistory.requestAt (FrozenHeadBeta.afterBeta M C.term) id =
          (SourceForkRequests.lookup allLAPP (.app (.lam M) C.term) id).map ResidualRequests.Descriptor.initial := by
        unfold FrontCopyFanHistory.requestAt; rw [hBaseA]
        change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam M) C.term))
          (FrozenHeadBeta.afterBeta M C.term).past id = _
        rw [hPres2, hPres1]; rfl
      have hOrig : Compiler.CompiledForks.rootLookup allLAPP (.app (.lam M) C.term) id =
          some ⟨[.fn], M, uSites, la, rb⟩ := by
        change (if (id, Tag.dupNeg) ∈ bOut.nodes then
          (Compiler.CompiledForks.lookup allLAPP id [.fn] (.port 1 2)
            ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).map
            (fun o => { o with owner := .fn :: o.owner }) else _) = _
        rw [if_pos hInB]
        change (if (id, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated mOut.1 bOut then
          ((layout mOut.1.next uSites).find id).map (fun lr => (⟨[], M, uSites, lr.1, lr.2⟩ : Compiler.CompiledForks.Origin)) else _).map
          (fun o => { o with owner := .fn :: o.owner }) = _
        rw [if_pos hInAlloc]
        change ((trTree.find id).map (fun lr => (⟨[], M, uSites, lr.1, lr.2⟩ : Compiler.CompiledForks.Origin))).map
          (fun o => { o with owner := .fn :: o.owner }) = _
        rw [hFind]; rfl
      have hRbNonempty : rb.uses ≠ [] := by
        intro hNil
        obtain ⟨_, _, hf, hSplit⟩ := Compiler.BinderUsePartition.fork_at Prod.snd mOut.1 (.port 2 1) uSites id
          (by rw [Compiler.BinderUsePartition.allocated_eq]; exact hidT)
        change trTree.find id = some _ at hf; rw [hFind] at hf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
        have hPos := hSplit.nonemptyRight; rw [hNil] at hPos; exact Nat.not_lt_zero _ hPos
      cases hRb : rb.uses with
      | nil => exact False.elim (hRbNonempty hRb)
      | cons hd tl =>
        let o : Compiler.CompiledForks.Origin := ⟨[.fn], M, uSites, la, rb⟩
        let q : SourceForkRequests.Request :=
          ⟨[.fn], .fn :: .body :: hd.1, SourceForkRequests.absolute o la.uses, SourceForkRequests.absolute o rb.uses⟩
        have hFrom : SourceForkRequests.fromOrigin o = some q := by
          simp [SourceForkRequests.fromOrigin, o, q, hRb]
        refine ⟨ResidualRequests.Descriptor.initial q, ?_, rfl, ?_, ?_⟩
        · rw [hReqEq]; unfold SourceForkRequests.lookup; rw [hOrig]; simp only [Option.bind_some]; rw [hFrom]; rfl
        · simp [ResidualRequests.Descriptor.initial, q, SourceForkRequests.absolute, o, List.map_map, Function.comp_def]
        · simp only [ResidualRequests.Descriptor.initial, q, SourceForkRequests.absolute, o, List.map_map, Function.comp_def]; rw [hRb]; rfl
    · -- leavesAway
      intro x hx
      obtain ⟨m, s, hxm, _, hmlt⟩ := hLeafInM x hx
      rw [hxm]; intro ⟨tg, hm⟩; have := (hTreeIds (m, tg) hm).1; omega
  -- Build initial `CopyLive C (FrozenHeadBeta.afterBeta M C.term) (· + deltaN) (trTree.target Prod.snd) (copyC5Desc C true trTree)`!
  have hCopyLiveAfter : CopyLive C (FrozenHeadBeta.afterBeta M C.term) (· + deltaN)
      (trTree.target Prod.snd) (copyC5Desc C true trTree) := by
    have hMemArg : ∀ j tg, 1 ≤ j → (j, tg) ∈ nOut.nodes →
        (j + deltaN, tg) ∈ (FrozenHeadBeta.afterBeta M C.term).net.nodes := by
      intro j tg hj1 hjMem
      have hInNs : (j, tg) ∈ nsN := by
        rw [hxnN, List.mem_append] at hjMem
        exact hjMem.resolve_right (by intro h; simp [rootBuilder] at h; omega)
      have hInInit : (j + deltaN, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes := by
        rw [hInitNodes, List.mem_reverse]; change (j + deltaN, tg) ∈ (emit allLAPP [.arg] (.port 1 1) bOut C.term).1.nodes
        rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(j, tg), hInNs, rfl⟩)
      exact (hAfterNode _ _).mpr (.inr ⟨by omega, hInInit⟩)
    have hWireArg : ∀ w ∈ wsN,
        (FrozenHeadBeta.initial M C.term).net.HasWire (epArg w.1) (epArg w.2) := by
      intro w hw
      refine .inl ?_; rw [hInitWires, List.mem_reverse]
      change (epArg w.1, epArg w.2) ∈ (emit allLAPP [.arg] (.port 1 1) bOut C.term).1.wires
      rw [hywN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have hRootW : (FrozenHeadBeta.afterBeta M C.term).net.HasWire (trTree.target Prod.snd) (.port (1 + deltaN) 0) := by
      obtain ⟨f₀, l₀, r₀, hTrEq⟩ := hTrIsFork
      have hf0In : (f₀, Tag.dupNeg) ∈ trTree.nodes := by rw [hTrEq]; simp [Compiler.BinderUsePartition.Tree.nodes]
      have hf03 : 3 ≤ f₀ := by have := (hTreeIds _ hf0In).1; omega
      have hW21 : (FrozenHeadBeta.initial M C.term).net.HasWire (.port 2 1) (trTree.target Prod.snd) := by
        have hMemT : (.port 2 1, trTree.target Prod.snd) ∈ trTree.wires Prod.snd (.port 2 1) := by
          rw [hTrEq]; simp [Compiler.BinderUsePartition.Tree.wires, Compiler.BinderUsePartition.Tree.target]
        exact .inl (List.mem_reverse.mpr (hExtArg.wires (by rw [hBuildT.2.2]; exact List.mem_append_left _ hMemT)))
      have hW11 : (FrozenHeadBeta.initial M C.term).net.HasWire (.port 1 1) (.port (1 + deltaN) 0) := by
        have hInWsN : (.port 0 0, .port 1 0) ∈ wsN := by
          have hW0 : (.port 0 0, .port 1 0) ∈ nOut.wires := by cases C <;> decide
          rw [hxwN, List.mem_append] at hW0
          exact hW0.resolve_right (by intro h; simp [rootBuilder] at h)
        exact hWireArg _ hInWsN
      have hNeRoot : trTree.target Prod.snd ≠ .port (1 + deltaN) 0 := by
        rw [hTrEq]; simp only [Compiler.BinderUsePartition.Tree.target]
        intro hEq; have hfEq := (Endpoint.port.inj hEq).1
        have hlt := (hTreeIds _ hf0In).2; omega
      exact hAfterSplice _ _ hW21 hW11
        (fun m _ h => by rw [hTrEq] at h; obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact hf03)
        (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; omega) hNeRoot
    have hArgIntWire : ∀ a sa b sb, 1 ≤ a → 1 ≤ b → (.port a sa, .port b sb) ∈ wsN →
        (FrozenHeadBeta.afterBeta M C.term).net.HasWire (.port (a + deltaN) sa) (.port (b + deltaN) sb) := by
      intro a sa b sb ha hb hw
      cases a with
      | zero => omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          have hInitW : (FrozenHeadBeta.initial M C.term).net.HasWire
              (.port (a' + 1 + deltaN) sa) (.port (b' + 1 + deltaN) sb) := hWireArg _ hw
          exact hWireSurviveAfter _ _ hInitW (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; omega)
            (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; omega)
    cases C with
    | id =>
      have hWsEq : wsN = [(.port 1 1, .port 1 2), (.port 0 0, .port 1 0)] := List.append_cancel_right (hxwN.symm.trans rfl)
      exact ⟨hMemArg 1 .lam (by omega) (by decide), hRootW, hArgIntWire 1 1 1 2 (by omega) (by omega) (by rw [hWsEq]; decide)⟩
    | k =>
      have hWsEq : wsN = [(.port 1 1, .port 2 2), (.port 2 1, .port 3 0), (.port 1 2, .port 2 0), (.port 0 0, .port 1 0)] :=
        List.append_cancel_right (hxwN.symm.trans rfl)
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        hMemArg 1 .lam (by omega) (by decide), hMemArg 2 .lam (by omega) (by decide), hMemArg 3 .eraNeg (by omega) (by decide),
        hRootW,
        hArgIntWire 1 2 2 0 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 2 1 3 0 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 1 1 2 2 (by omega) (by omega) (by rw [hWsEq]; decide)⟩
    | church2 =>
      have hWsEq : wsN = [(.port 5 2, .port 4 2), (.port 5 1, .port 3 2), (.port 1 1, .port 5 0),
          (.port 2 1, .port 4 1), (.port 3 1, .port 4 0), (.port 2 2, .port 3 0),
          (.port 1 2, .port 2 0), (.port 0 0, .port 1 0)] :=
        List.append_cancel_right (hxwN.symm.trans rfl)
      -- Request of `5 + deltaN` in `afterBeta`:
      have hReq5After : FrontCopyFanHistory.requestAt (FrozenHeadBeta.afterBeta M (church 2)) (5 + deltaN) =
          some (church2TreeDesc true trTree) := by
        have hIn5Ns : (5, Tag.dupNeg) ∈ nsN := by
          have h5 : (5, Tag.dupNeg) ∈ nOut.nodes := by decide
          rw [hxnN, List.mem_append] at h5; exact h5.resolve_right (by intro h; simp [rootBuilder] at h)
        have hIn5Init : (5 + deltaN, Tag.dupNeg) ∈ (FrozenHeadBeta.initial M (church 2)).net.nodes := by
          change (5 + deltaN, Tag.dupNeg) ∈ (FrozenHeadBeta.initial M DupCombinator.church2.term).net.nodes
          rw [hInitNodes, List.mem_reverse]; change (5 + deltaN, Tag.dupNeg) ∈ (emit allLAPP [.arg] (.port 1 1) bOut DupCombinator.church2.term).1.nodes
          rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(5, .dupNeg), hIn5Ns, rfl⟩)
        have hIn5Rot : (5 + deltaN, Tag.dupNeg) ∈ (FrozenHeadBeta.rotated M (church 2)).net.nodes :=
          contract_retains_node hIn5Init (by omega) (by omega)
        have hlt5 := (FrozenHeadBeta.initial M (church 2)).net.lt_nextId_of_mem hIn5Init
        change 5 + deltaN < FrozenHeadBeta.base M (church 2) at hlt5
        have hBaseA := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cSrc hHead.steps
        have hPres2 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) (church 2)))
          hTwo.2 hIn5Rot (by change 5 + deltaN ≠ 2; omega) (by change 5 + deltaN ≠ FrozenHeadBeta.base M (church 2); omega)
        have hPres1 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) (church 2)))
          hTwo.1 hIn5Init (by change 5 + deltaN ≠ 1; omega) (by change 5 + deltaN ≠ 0; omega)
        have hNotB : (5 + deltaN, Tag.dupNeg) ∉ bOut.nodes := fun h => by have := hBInv _ h; omega
        have hNotA : (5, Tag.dupNeg) ∉ rootBuilder.nodes := by intro h; simp [rootBuilder] at h
        have hRel0 : Fragments rootBuilder bOut (· + deltaN) epArg (.port 0 0) rootBuilder bOut :=
          ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
        have hLookArg := lookup_relocate_fromOrigin_general renArg (church 2) 5 (A := allLAPP) (B := allLAPP)
          (p := []) (q := [.arg]) (fun _ => rfl) hRel0 (.inl rfl) (by change bOut.next = 1 + deltaN; omega) hNotA hNotB
        have hLook5C2 : (Compiler.CompiledForks.lookup allLAPP 5 [] (.port 0 0) rootBuilder (church 2)).bind
            SourceForkRequests.fromOrigin =
            some ⟨[], [.body, .body, .arg, .fn], [[.body, .body, .fn]], [[.body, .body, .arg, .fn]]⟩ := by decide
        have hLookSrc : SourceForkRequests.lookup allLAPP (.app (.lam M) (church 2)) (5 + deltaN) = some church2ArgReq := by
          unfold SourceForkRequests.lookup
          change ((if (5 + deltaN, Tag.dupNeg) ∈ bOut.nodes then _ else
            (Compiler.CompiledForks.lookup allLAPP (5 + deltaN) [.arg] (epArg (.port 0 0)) bOut (church 2)).map
              (fun o => { o with owner := .arg :: o.owner })).bind SourceForkRequests.fromOrigin) = _
          rw [if_neg hNotB, bind_fromOrigin_under, hLookArg, hLook5C2]; rfl
        change FrontCopyFanHistory.requestAt (FrozenHeadBeta.afterBeta M DupCombinator.church2.term) (5 + deltaN) = _
        unfold FrontCopyFanHistory.requestAt; rw [hBaseA]
        change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam M) (church 2)))
          (FrozenHeadBeta.afterBeta M DupCombinator.church2.term).past (5 + deltaN) = _
        rw [hPres2, hPres1]; simp [FrontCopyFanHistory.history, FrozenHeadBeta.initial, refInit, hLookSrc, church2TreeDesc]
      refine ⟨fun i j _ _ _ _ hEq => by dsimp only at hEq; omega,
        hMemArg 1 .lam (by omega) (by decide), hMemArg 2 .lam (by omega) (by decide),
        hMemArg 3 .lapp (by omega) (by decide), hMemArg 4 .lapp (by omega) (by decide),
        hMemArg 5 .dupNeg (by omega) (by decide), hReq5After, hRootW,
        hArgIntWire 1 2 2 0 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 2 2 3 0 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 3 1 4 0 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 2 1 4 1 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 1 1 5 0 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 5 1 3 2 (by omega) (by omega) (by rw [hWsEq]; decide),
        hArgIntWire 5 2 4 2 (by omega) (by omega) (by rw [hWsEq]; decide)⟩
  -- Run `copy_through_tree` from `afterBeta M C.term` to reach `stFinal`!
  have hDisjTreeArg : ∀ n, treeOwns trTree n → ¬ C.owns (· + deltaN) n := by
    intro n ⟨tg, hm⟩ ⟨j, hj1, _, hEq⟩
    dsimp only at hEq; have := (hTreeIds (n, tg) hm).2; omega
  have hLeavesAwayArg : ∀ x ∈ trTree.uses, EndAwayPred (C.owns (· + deltaN)) x.2 := by
    intro x hx; obtain ⟨m, s, hxm, _, hmlt⟩ := hLeafInM x hx
    rw [hxm]; rintro ⟨j, hj1, _, hEq⟩; dsimp only at hEq; omega
  obtain ⟨resTree⟩ := copy_through_tree C cSrc trTree (isRoot := true) (fun _ => hTrIsFork)
    hHead hTreeLiveAfter hCopyLiveAfter hDisjTreeArg hLeavesAwayArg
  let stFinal := resTree.st'
  have hReachFinal := hHead.append resTree.trRun
  have wfFinal := reference_compiled_wellFormed cSrc hReachFinal.steps
  -- Now apply `emit_subst_iso` with `copies := resTree.copies`!
  have hSinksMatch : resTree.copies.map CopyEntry.sink =
      mOut.2.filterMap (fun u => if u.1 = 0 then some u.2 else none) := by
    have hEqBS : ∀ us : List (Nat × Endpoint), us.filterMap (fun u => if u.1 = 0 then some u.2 else none) = binderSinks us := by
      intro us; induction us with | nil => rfl | cons u us ih => cases u with | mk idx _ => cases idx <;> simp [binderSinks, ih]
    rw [resTree.sinksMatch, hSpecT.1, hProjU, hEqBS]
  have hCopiesFresh : ∀ ce ∈ resTree.copies, ∀ j, 1 ≤ j → j ≤ C.size →
      bOut.next ≤ ce.emb j := by
    intro ce hce j hj1 hj2
    rcases resTree.freshCopies ce hce j hj1 hj2 with hGe | ⟨k, hk1, _, hEq⟩
    · have hArgLt : bOut.next ≤ FrozenHeadBeta.base M C.term := by
        have h1 : (1 + deltaN, C.tagAt 1) ∈ (FrozenHeadBeta.initial M C.term).net.nodes := by
          have h1N : (1, C.tagAt 1) ∈ nOut.nodes := by cases C <;> decide
          have hInNs : (1, C.tagAt 1) ∈ nsN := by
            rw [hxnN, List.mem_append] at h1N; exact h1N.resolve_right (by intro h; simp [rootBuilder] at h)
          rw [hInitNodes, List.mem_reverse]; change (1 + deltaN, C.tagAt 1) ∈ (emit allLAPP [.arg] (.port 1 1) bOut C.term).1.nodes
          rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(1, C.tagAt 1), hInNs, rfl⟩)
        have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem h1
        change 1 + deltaN < FrozenHeadBeta.base M C.term at hlt; omega
      omega
    · dsimp only at hEq; omega
  have hCV : CopiesValid C.term headBetaPrefix.next mOut.1.next resTree.copies := by
    refine ⟨?_, ?_, ?_⟩
    · intro ce hce i j hi1 hi2 hj1 hj2 hEq
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hce
      have hrU : r < trTree.uses.length := resTree.lenMatch ▸ hr
      have hLiveR := resTree.copiesLive r ce (trTree.uses[r]'hrU).1 (trTree.uses[r]'hrU).2
        (by rw [List.getElem?_eq_getElem hr, hget]) (List.getElem?_eq_getElem hrU)
      exact copyLive_emb_inj hLiveR i j hi1 (by rw [hSizeN] at hi2; omega) hj1 (by rw [hSizeN] at hj2; omega) hEq
    · intro ce hce i hi1 hi2 hIn
      have hge := hCopiesFresh ce hce i hi1 (by rw [hSizeN] at hi2; omega)
      have h2 := hIn.2; rw [hBuildT.1] at hge; omega
    · intro r1 r2 ce1 ce2 hne h1 h2 i j hi1 hi2 hj1 hj2
      exact resTree.disjCopies r1 r2 ce1 ce2 hne h1 h2 i j hi1 (by rw [hSizeN] at hi2; omega) hj1 (by rw [hSizeN] at hj2; omega)
  obtain ⟨ι, iso⟩ := emit_subst_iso M hN (d := 0) (q := []) (p := [.fn, .body])
    (sink₁ := .port 0 0) (sink₂ := .port 2 2) (a₁ := rootBuilder) (a₂ := headBetaPrefix)
    (copies := resTree.copies) hM (Nat.le_refl 1) hRootInv hPrefInv
    (by change 0 < 1; omega) (by change 2 < 3; omega) hCV hSinksMatch
  -- Exact node membership of `stFinal`!
  let instNet := compileRoot allLAPP (M.instantiate C.term)
  let instOut := (emit allLAPP [] (.port 0 0) rootBuilder (M.instantiate C.term)).1
  have wfInst := compileRoot_wellFormed allLAPP (M.instantiate C.term) cInst
  have hInstBnds := emit_bounds allLAPP [] (.port 0 0) rootBuilder (M.instantiate C.term) hRootInv
  have hFinalNodes : ∀ n tg, (n, tg) ∈ stFinal.net.nodes ↔
      (n = FrozenHeadBeta.base M C.term + 1 ∧ tg = .nfrcNeg) ∨
      (3 ≤ n ∧ (n, tg) ∈ mOut.1.nodes) ∨
      (∃ ce ∈ resTree.copies, ∃ j, 1 ≤ j ∧ j ≤ C.size ∧ n = ce.emb j ∧ tg = C.tagAt j) := by
    intro n tg
    rw [resTree.nodes, hAfterNode]
    constructor
    · rintro (⟨(⟨rfl, rfl⟩ | ⟨h3, hInInit⟩), hntr, hnc⟩ | hCopy)
      · exact .inl ⟨rfl, rfl⟩
      · rw [hInitNodes, List.mem_reverse, hynN, List.mem_append] at hInInit
        rcases hInInit with hArg | hInB
        · obtain ⟨⟨j, tg'⟩, hjNs, hEqJ⟩ := List.mem_map.mp hArg
          obtain ⟨hJ, rfl⟩ := Prod.mk.inj hEqJ
          have hJb := hidsN (j, tg') hjNs; change 1 ≤ j ∧ j < nOut.next at hJb
          exact False.elim (hnc ⟨j, hJb.1, by omega, hJ.symm⟩)
        · rw [hBuildT.2.1, List.mem_append] at hInB
          rcases hInB with hT | hM'
          · exact False.elim (hntr ⟨tg, hT⟩)
          · exact .inr (.inl ⟨h3, hM'⟩)
      · exact .inr (.inr hCopy)
    · rintro (⟨rfl, rfl⟩ | ⟨h3, hM'⟩ | hCopy)
      · have hntr : ¬ treeOwns trTree (FrozenHeadBeta.base M C.term + 1) := fun ⟨tg', hm⟩ => by
          have hInI : (FrozenHeadBeta.base M C.term + 1, tg') ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
            List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_left _ hm))
          have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInI
          change FrozenHeadBeta.base M C.term + 1 < FrozenHeadBeta.base M C.term at hlt; omega
        have hnc : ¬ C.owns (· + deltaN) (FrozenHeadBeta.base M C.term + 1) := fun ⟨j, hj1, hj2, hEq⟩ => by
          have hMemJ : (j, C.tagAt j) ∈ nOut.nodes := by
            cases C with
            | id => have : j = 1 := (by simp [DupCombinator.size] at hj2; omega); subst this; decide
            | k => simp [DupCombinator.size] at hj2; have : j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases this with rfl | rfl | rfl <;> decide
            | church2 => simp [DupCombinator.size] at hj2; have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := (by omega); rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
          have hInNs : (j, C.tagAt j) ∈ nsN := by
            rw [hxnN, List.mem_append] at hMemJ; exact hMemJ.resolve_right (by intro h; simp [rootBuilder] at h; omega)
          have hInI : (j + deltaN, C.tagAt j) ∈ (FrozenHeadBeta.initial M C.term).net.nodes := by
            rw [hInitNodes, List.mem_reverse]; change (j + deltaN, C.tagAt j) ∈ (emit allLAPP [.arg] (.port 1 1) bOut C.term).1.nodes
            rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(j, C.tagAt j), hInNs, rfl⟩)
          have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInI
          change j + deltaN < FrozenHeadBeta.base M C.term at hlt; dsimp only at hEq; omega
        exact .inl ⟨.inl ⟨rfl, rfl⟩, hntr, hnc⟩
      · have hltM := hMBnds.1 _ hM'; change n < mOut.1.next at hltM
        have hntr : ¬ treeOwns trTree n := fun ⟨tg', hm⟩ => by have := (hTreeIds _ hm).1; omega
        have hnc : ¬ C.owns (· + deltaN) n := fun ⟨j, hj1, _, hEq⟩ => by dsimp only at hEq; omega
        have hInInit : (n, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
          List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_right _ hM'))
        exact .inl ⟨.inr ⟨h3, hInInit⟩, hntr, hnc⟩
      · exact .inr hCopy
  -- Construct `φ : Names` mapping `0 ↦ base M C.term + 1`, `m ≥ 1 ↦ ι m`!
  let dst : Nat → Nat := fun m => if m = 0 then FrozenHeadBeta.base M C.term + 1 else ι m
  have hNeBase : ∀ m tg, (m, tg) ∈ instNet.nodes → 1 ≤ m → ι m ≠ FrozenHeadBeta.base M C.term + 1 := by
    intro m tg hm hm1 hEq
    rcases iso.nodeCov m tg (List.mem_reverse.mp hm) hm1 with ⟨hM2, _, _⟩ | ⟨ce, hce, j, hj1, hj2, _, hEqC⟩
    · have hInI : (ι m, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
        List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_right _ hM2))
      have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInI
      change ι m < FrozenHeadBeta.base M C.term at hlt; omega
    · rcases resTree.freshCopies ce hce j hj1 (by rw [hSizeN] at hj2; omega) with hGe | ⟨k, hk1, hk2, hEqK⟩
      · omega
      · have hMemK : (k, C.tagAt k) ∈ nOut.nodes := by
          cases C with
          | id => have : k = 1 := (by simp [DupCombinator.size] at hk2; omega); subst this; decide
          | k => simp [DupCombinator.size] at hk2; have : k = 1 ∨ k = 2 ∨ k = 3 := (by omega); rcases this with rfl | rfl | rfl <;> decide
          | church2 => simp [DupCombinator.size] at hk2; have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := (by omega); rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        have hInNs : (k, C.tagAt k) ∈ nsN := by
          rw [hxnN, List.mem_append] at hMemK; exact hMemK.resolve_right (by intro h; simp [rootBuilder] at h; omega)
        have hInI : (k + deltaN, C.tagAt k) ∈ (FrozenHeadBeta.initial M C.term).net.nodes := by
          rw [hInitNodes, List.mem_reverse]; change (k + deltaN, C.tagAt k) ∈ (emit allLAPP [.arg] (.port 1 1) bOut C.term).1.nodes
          rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, C.tagAt k), hInNs, rfl⟩)
        have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInI
        change k + deltaN < FrozenHeadBeta.base M C.term at hlt; dsimp only at hEqK; omega
  have hDstInj : ∀ m₁ tg₁, (m₁, tg₁) ∈ instNet.nodes → ∀ m₂ tg₂, (m₂, tg₂) ∈ instNet.nodes →
      dst m₁ = dst m₂ → m₁ = m₂ := by
    intro m1 tg1 h1 m2 tg2 h2 hEq
    by_cases z1 : m1 = 0 <;> by_cases z2 : m2 = 0
    · exact z1.trans z2.symm
    · subst z1; simp only [dst, ↓reduceIte, z2] at hEq
      exact False.elim (hNeBase m2 tg2 h2 (Nat.pos_of_ne_zero z2) hEq.symm)
    · subst z2; simp only [dst, ↓reduceIte, z1] at hEq
      exact False.elim (hNeBase m1 tg1 h1 (Nat.pos_of_ne_zero z1) hEq)
    · simp only [dst, z1, z2, ↓reduceIte] at hEq
      exact iso.inj m1 m2 (Nat.pos_of_ne_zero z1) (hInstBnds.1 _ (List.mem_reverse.mp h1))
        (Nat.pos_of_ne_zero z2) (hInstBnds.1 _ (List.mem_reverse.mp h2)) hEq
  let xs := instNet.nodes.map Prod.fst
  have hXsNodup : xs.Nodup := ReachableNodeIds.of_wellFormed wfInst
  have hDstNodup : (xs.map dst).Nodup := by
    have hInjOn : ∀ a ∈ xs, ∀ b ∈ xs, dst a = dst b → a = b := by
      intro a ha b hb hEq
      obtain ⟨⟨_, ta⟩, hma, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨_, tb⟩, hmb, rfl⟩ := List.mem_map.mp hb
      exact hDstInj _ ta hma _ tb hmb hEq
    have go : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, dst a = dst b → a = b) → (l.map dst).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact .nil
      | cons x l ih =>
        intro hnd hinj; obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        intro hm; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
        exact hx ((hinj y (.tail _ hy) x (.head _) hEq) ▸ hy)
    exact go xs hXsNodup hInjOn
  obtain ⟨φ, hφ⟩ := ResidualAllocation.extend_names xs id dst (by simpa using hXsNodup) hDstNodup
  have hφAt : ∀ m tg, (m, tg) ∈ instNet.nodes → φ.name m = dst m := fun m tg hm =>
    hφ m (List.mem_map.mpr ⟨(m, tg), hm, rfl⟩)
  have hInst0 : (0, Tag.nfrcNeg) ∈ instNet.nodes :=
    List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder (M.instantiate C.term)).nodes (by simp [rootBuilder]))
  have hφ0 : φ.name 0 = FrozenHeadBeta.base M C.term + 1 := hφAt 0 .nfrcNeg hInst0
  have hTagC : ∀ j tg, 1 ≤ j → (j, tg) ∈ nOut.nodes → tg = C.tagAt j := by
    intro j tg hj1 hjMem
    cases C with
    | id =>
      have : (j, tg) ∈ [(1, Tag.lam), (0, .nfrcNeg)] := hjMem
      simp at this; rcases this with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> first | rfl | omega
    | k =>
      have : (j, tg) ∈ [(3, Tag.eraNeg), (2, .lam), (1, .lam), (0, .nfrcNeg)] := hjMem
      simp at this; rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> first | rfl | omega
    | church2 =>
      have : (j, tg) ∈ [(5, Tag.dupNeg), (4, .lapp), (3, .lapp), (2, .lam), (1, .lam), (0, .nfrcNeg)] := hjMem
      simp at this; rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> first | rfl | omega
  have hMemC : ∀ j, 1 ≤ j → j ≤ C.size → (j, C.tagAt j) ∈ nOut.nodes := by
    intro j hj1 hj2; cases C with
    | id => have : j = 1 := (by simp [DupCombinator.size] at hj2; omega); subst this; decide
    | k => simp [DupCombinator.size] at hj2; have : j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases this with rfl | rfl | rfl <;> decide
    | church2 => simp [DupCombinator.size] at hj2; have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := (by omega); rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hNodes : ∀ m tg, (m, tg) ∈ instNet.nodes ↔ (φ.name m, tg) ∈ stFinal.net.nodes := by
    intro m tg; constructor
    · intro hm
      rw [hφAt m tg hm, hFinalNodes]
      by_cases hm0 : m = 0
      · subst hm0
        exact .inl ⟨rfl, (FanNativeWires.Regular.of_wellFormed wfInst).tag_eq hm hInst0⟩
      · simp only [dst, hm0, ↓reduceIte]
        rcases iso.nodeCov m tg (List.mem_reverse.mp hm) (Nat.pos_of_ne_zero hm0) with
          ⟨hM2, h1, _⟩ | ⟨ce, hce, j, hj1, hj2, hMN, hEq⟩
        · exact .inr (.inl ⟨h1, hM2⟩)
        · exact .inr (.inr ⟨ce, hce, j, hj1, by rw [hSizeN] at hj2; omega, hEq, hTagC j tg hj1 hMN⟩)
    · intro hmF
      rw [hFinalNodes] at hmF
      rcases hmF with ⟨hEqB, rfl⟩ | ⟨h3, hInM⟩ | ⟨ce, hce, j, hj1, hj2, hEqC, rfl⟩
      · have hm0 : m = 0 := φ.injective (hEqB.trans hφ0.symm); subst hm0; exact hInst0
      · obtain ⟨n, hnI, hn1, _, hιn⟩ := iso.nodeSurjM (φ.name m) tg hInM h3
        have hnNet : (n, tg) ∈ instNet.nodes := List.mem_reverse.mpr hnI
        have hφn : φ.name n = φ.name m := by
          rw [hφAt n tg hnNet]; change 1 ≤ n at hn1; simp only [dst, show n ≠ 0 by omega, ↓reduceIte, hιn]
        have hmn := φ.injective hφn; subst hmn; exact hnNet
      · obtain ⟨n, hnI, hn1, _, hιn⟩ := iso.nodeSurjN ce hce j (C.tagAt j) hj1 (hMemC j hj1 hj2)
        have hnNet : (n, C.tagAt j) ∈ instNet.nodes := List.mem_reverse.mpr hnI
        have hφn : φ.name n = φ.name m := by
          rw [hφAt n _ hnNet]; change 1 ≤ n at hn1; simp only [dst, show n ≠ 0 by omega, ↓reduceIte, hιn, hEqC]
        have hmn := φ.injective hφn; subst hmn; exact hnNet
  -- Wire preservation in 25 lines via `hasWire_indicator_mono` + `iso.wireMono`!
  have hWires : ∀ x y, instNet.HasWire x y →
      stFinal.net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y) := by
    intro x y hxy
    let u₀ := renameEndpoint φ.name x
    let v₀ := renameEndpoint φ.name y
    let cF : Endpoint → Bool := fun e => decide (e = u₀ ∨ stFinal.net.HasWire u₀ e)
    have hMonoF : ∀ a b, stFinal.net.HasWire a b → cF a = cF b := hasWire_indicator_mono wfFinal u₀
    let c₂ : Endpoint → Bool := fun e => if e = .port 2 2 then cF (.port (FrozenHeadBeta.base M C.term + 1) 0) else cF e
    have hEndM_away : ∀ e, InFragment (.port 2 2) 3 mOut.1.next e →
        e = .port 2 2 ∨ (∃ m s, e = .port m s ∧ 3 ≤ m ∧ m < mOut.1.next) := by
      intro e he; rcases he with rfl | ⟨m, s, rfl, h1, h2⟩
      · exact .inl rfl
      · exact .inr ⟨m, s, rfl, h1, h2⟩
    have hAwTreeArg : ∀ m s, 3 ≤ m → m < mOut.1.next →
        EndAwayPred (fun k => treeOwns trTree k ∨ C.owns (· + deltaN) k) (.port m s) := by
      intro m s h3 hlt; rintro (⟨tg, hm⟩ | ⟨j, hj1, _, hEq⟩)
      · have := (hTreeIds _ hm).1; omega
      · dsimp only at hEq; omega
    have hAwRoot0 : EndAwayPred (fun k => treeOwns trTree k ∨ C.owns (· + deltaN) k)
        (.port (FrozenHeadBeta.base M C.term + 1) 0) := by
      rintro (⟨tg, hm⟩ | ⟨j, hj1, hj2, hEq⟩)
      · have hInI : (FrozenHeadBeta.base M C.term + 1, tg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
          List.mem_reverse.mpr (hExtArg.nodes (by rw [hBuildT.2.1]; exact List.mem_append_left _ hm))
        have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInI
        change FrozenHeadBeta.base M C.term + 1 < FrozenHeadBeta.base M C.term at hlt; omega
      · have hMemJ := hMemC j hj1 hj2
        have hInNs : (j, C.tagAt j) ∈ nsN := by
          rw [hxnN, List.mem_append] at hMemJ; exact hMemJ.resolve_right (by intro h; simp [rootBuilder] at h; omega)
        have hInI : (j + deltaN, C.tagAt j) ∈ (FrozenHeadBeta.initial M C.term).net.nodes := by
          rw [hInitNodes, List.mem_reverse]; change (j + deltaN, C.tagAt j) ∈ (emit allLAPP [.arg] (.port 1 1) bOut C.term).1.nodes
          rw [hynN, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(j, C.tagAt j), hInNs, rfl⟩)
        have hlt := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInI
        change j + deltaN < FrozenHeadBeta.base M C.term at hlt; dsimp only at hEq; omega
    have hAwRoot1 : EndAwayPred (fun k => treeOwns trTree k ∨ C.owns (· + deltaN) k)
        (.port (FrozenHeadBeta.base M C.term + 1) 1) := hAwRoot0
    obtain ⟨_, wsM0, _, hwsM0, _, _, hendsM0, _⟩ := emit_new_fragment allLAPP [.fn, .body] (.port 2 2) headBetaPrefix M
    have hMonoM : ∀ wsM, mOut.1.wires = wsM ++ headBetaPrefix.wires → ∀ w ∈ wsM, c₂ w.1 = c₂ w.2 := by
      intro wsM hwsM w hw
      have hEqW : wsM = wsM0 := List.append_cancel_right (hwsM.symm.trans hwsM0)
      subst hEqW
      have hWInit : (FrozenHeadBeta.initial M C.term).net.HasWire w.1 w.2 :=
        .inl (List.mem_reverse.mpr (hExtArg.wires (by rw [hBuildT.2.2]; exact List.mem_append_right _ (by rw [hwsM0]; exact List.mem_append_left _ hw))))
      have hE := hendsM0 w hw
      rcases hEndM_away w.1 hE.1 with h1 | ⟨m1, s1, h1, h31, hlt1⟩ <;>
        rcases hEndM_away w.2 hE.2 with h2 | ⟨m2, s2, h2, h32, hlt2⟩
      · rw [h1, h2]
      · rw [h1, h2] at hWInit ⊢
        simp only [c₂, ↓reduceIte, show Endpoint.port m2 s2 ≠ .port 2 2 by intro h; have := (Endpoint.port.inj h).1; omega]
        exact hMonoF _ _ (resTree.extWire _ _ hAwRoot0 (hAwTreeArg m2 s2 h32 hlt2)
          (hAfterBodyWire _ hWInit (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact h32)))
      · rw [h1, h2] at hWInit ⊢
        simp only [c₂, ↓reduceIte, show Endpoint.port m1 s1 ≠ .port 2 2 by intro h; have := (Endpoint.port.inj h).1; omega]
        exact (hMonoF _ _ (resTree.extWire _ _ hAwRoot0 (hAwTreeArg m1 s1 h31 hlt1)
          (hAfterBodyWire _ hWInit.symm (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact h31)))).symm
      · rw [h1, h2] at hWInit ⊢
        simp only [c₂, show Endpoint.port m1 s1 ≠ .port 2 2 by intro h; have := (Endpoint.port.inj h).1; omega,
          show Endpoint.port m2 s2 ≠ .port 2 2 by intro h; have := (Endpoint.port.inj h).1; omega, ↓reduceIte]
        exact hMonoF _ _ (resTree.extWire _ _ (hAwTreeArg m1 s1 h31 hlt1) (hAwTreeArg m2 s2 h32 hlt2)
          (hWireSurviveAfter _ _ hWInit
            (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact h31)
            (fun m _ h => by obtain ⟨rfl, _⟩ := Endpoint.port.inj h; exact h32)))
    have hMonoN : ∀ ce ∈ resTree.copies, ∀ wsN', nOut.wires = wsN' ++ rootBuilder.wires →
        ∀ w ∈ wsN', c₂ (mapCopyEnd ce.emb ce.sink w.1) = c₂ (mapCopyEnd ce.emb ce.sink w.2) := by
      intro ce hce wsN' hwsN' w hw
      obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hce
      have hrU : r < trTree.uses.length := resTree.lenMatch ▸ hr
      have hSinkEq : ce.sink = (trTree.uses[r]'hrU).2 := by
        have hM := congrArg (·[r]?) resTree.sinksMatch
        simp only [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hrU, hget] at hM
        exact Option.some.inj hM
      have hLiveR := resTree.copiesLive r ce (trTree.uses[r]'hrU).1 (trTree.uses[r]'hrU).2
        (by rw [List.getElem?_eq_getElem hr, hget]) (List.getElem?_eq_getElem hrU)
      rw [← hSinkEq] at hLiveR
      have hNot22 : ∀ e, InFragment (.port 0 0) 1 nOut.next e → mapCopyEnd ce.emb ce.sink e ≠ .port 2 2 := by
        intro e he; rcases he with rfl | ⟨k, s, rfl, hk1, hk2⟩
        · rw [hSinkEq]
          obtain ⟨m, sl, hxm, h3, _⟩ := hLeafInM _ (List.getElem_mem hrU)
          simp only [mapCopyEnd, hxm]; intro h; have := (Endpoint.port.inj h).1; omega
        · cases k with
          | zero => omega
          | succ k' =>
            simp only [mapCopyEnd]; intro h; have hEq := (Endpoint.port.inj h).1
            have hge := hCopiesFresh ce hce (k' + 1) hk1 (by rw [hSizeN] at hk2; omega)
            rw [hBuildT.1] at hge; omega
      have hEqWs : wsN' = wsN := List.append_cancel_right (hwsN'.symm.trans hxwN)
      have hE := hendsN w (hEqWs ▸ hw)
      simp only [c₂, hNot22 w.1 hE.1, hNot22 w.2 hE.2, ↓reduceIte]
      exact copyLive_mono_wires hLiveR hMonoF wsN' hwsN' w hw
    obtain ⟨_, wsI, _, hwsI, _, _, hendsI, _⟩ := emit_new_fragment allLAPP [] (.port 0 0) rootBuilder (M.instantiate C.term)
    have hPullInst : ∀ e, InFragment (.port 0 0) 1 instOut.next e → e ∈ FanNativeWires.ends instNet.wires →
        cF (renameEndpoint φ.name e) = c₂ (if e = .port 0 0 then .port 2 2 else renameEndpoint ι e) := by
      intro e hFrag he; rcases hFrag with rfl | ⟨m, s, rfl, hm1, _⟩
      · simp [renameEndpoint, hφ0, c₂]
      · obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfInst).declared he
        have hm0 : m ≠ 0 := by omega
        have hNe0 : Endpoint.port m s ≠ .port 0 0 := fun h => hm0 (Endpoint.port.inj h).1
        have hNe2 : ι m ≠ 2 := by
          rcases iso.nodeCov m tg (List.mem_reverse.mp hm) hm1 with ⟨_, h1, _⟩ | ⟨ce, hce, j, hj1, hj2, _, hEq⟩
          · change 3 ≤ ι m at h1; omega
          · have hge := hCopiesFresh ce hce j hj1 (by rw [hSizeN] at hj2; omega); rw [hBuildT.1] at hge; omega
        simp [renameEndpoint, hφAt m tg hm, dst, hm0, hNe0, c₂, hNe2]
    have hCFxy : cF u₀ = cF v₀ := by
      have hWireIn : ∀ a b, (a, b) ∈ instNet.wires → cF (renameEndpoint φ.name a) = cF (renameEndpoint φ.name b) := by
        intro a b hab
        have hMem : (a, b) ∈ instOut.wires := List.mem_reverse.mp hab
        rw [hwsI, List.mem_append] at hMem
        rcases hMem with hNew | hRoot
        · have hE := hendsI (a, b) hNew
          rw [hPullInst a hE.1 (FanNativeWires.end_of_wire (.inl hab)),
              hPullInst b hE.2 (FanNativeWires.end_of_wire (.inr hab))]
          exact iso.wireMono c₂ hMonoM hMonoN wsI hwsI (a, b) hNew
        · simp only [rootBuilder, List.mem_singleton, Prod.mk.injEq] at hRoot
          obtain ⟨rfl, rfl⟩ := hRoot
          simp only [renameEndpoint, hφ0]
          exact hMonoF _ _ (resTree.extWire _ _ trivial hAwRoot1 hAfterRootPin)
      exact hxy.elim (fun w => hWireIn x y w) (fun w => (hWireIn y x w).symm)
    have hU0 : cF u₀ = true := by simp [cF]
    rw [hU0] at hCFxy
    have hOr : v₀ = u₀ ∨ stFinal.net.HasWire u₀ v₀ := of_decide_eq_true hCFxy.symm
    exact hOr.resolve_left (fun h => no_loop (ends_unique wfInst) (renameEndpoint_inj φ h.symm ▸ hxy))
  -- Now split into `C ∈ {.id, .k}` (0 forks in `C.term`, uses `addrMapHom`) vs `C = .church2` (uses `church2DescHom`)!
  have hBaseI := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cInst (k := 0) .nil
  have hBaseF := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cSrc hReachFinal.steps
  have hForkInM : ∀ m req, 1 ≤ m → (m, Tag.dupNeg) ∈ instNet.nodes →
      (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M).bind
        SourceForkRequests.fromOrigin = some req →
      FrontCopyFanHistory.requestAt stFinal (φ.name m) =
        some (ResidualRequests.Descriptor.initial (mapRequest (fun a => .fn :: .body :: a) req)) := by
    intro m req hm1 hm hLM
    have hm0 : m ≠ 0 := by omega
    have hφm : φ.name m = ι m := by rw [hφAt m .dupNeg hm]; simp [dst, hm0]
    have hInM : (ι m, Tag.dupNeg) ∈ mOut.1.nodes := by
      cases hc : Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M with
      | none => rw [hc] at hLM; cases hLM
      | some oM => exact (compiledForks_lookup_in_new allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M hPrefInv hc).2.1
    have hGe3 : 3 ≤ ι m := by
      cases hc : Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M with
      | none => rw [hc] at hLM; cases hLM
      | some oM => exact (compiledForks_lookup_in_new allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M hPrefInv hc).1
    have hLtM : ι m < mOut.1.next := hMBnds.1 _ hInM
    have hInB : (ι m, Tag.dupNeg) ∈ bOut.nodes := by rw [hBuildT.2.1]; exact List.mem_append_right _ hInM
    have hNotAlloc : (ι m, Tag.dupNeg) ∉ Compiler.BinderUsePartition.allocated mOut.1 bOut := by
      rw [hAllocEq]; intro h; have := (hTreeIds _ h).1; omega
    have hInInit : (ι m, Tag.dupNeg) ∈ (FrozenHeadBeta.initial M C.term).net.nodes :=
      List.mem_reverse.mpr (hExtArg.nodes hInB)
    have hInRot : (ι m, Tag.dupNeg) ∈ (FrozenHeadBeta.rotated M C.term).net.nodes :=
      contract_retains_node hInInit (by omega) (by omega)
    have hltBase := (FrozenHeadBeta.initial M C.term).net.lt_nextId_of_mem hInInit
    change ι m < FrozenHeadBeta.base M C.term at hltBase
    have hNotTr : ¬ treeOwns trTree (ι m) := fun ⟨_, h⟩ => by have := (hTreeIds _ h).1; omega
    have hNotC : ¬ C.owns (· + deltaN) (ι m) := fun ⟨j, hj1, _, hEq⟩ => by dsimp only at hEq; omega
    have hPresTree := resTree.extReq (ι m) (by omega) hNotTr hNotC
    have hBaseA := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cSrc hHead.steps
    have hPres2 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) C.term))
      hTwo.2 hInRot (by change ι m ≠ 2; omega) (by change ι m ≠ FrozenHeadBeta.base M C.term; omega)
    have hPres1 := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam M) C.term))
      hTwo.1 hInInit (by change ι m ≠ 1; omega) (by change ι m ≠ 0; omega)
    have hLookSrc : SourceForkRequests.lookup allLAPP (.app (.lam M) C.term) (ι m) =
        some (mapRequest (fun a => .fn :: .body :: a) req) := by
      unfold SourceForkRequests.lookup
      change ((if (ι m, Tag.dupNeg) ∈ bOut.nodes then
        (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn] (.port 1 2)
          ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).map
          (fun o => { o with owner := .fn :: o.owner }) else _).bind SourceForkRequests.fromOrigin) = _
      rw [if_pos hInB, bind_fromOrigin_under]
      have hStepLam : (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn] (.port 1 2)
          ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) (.lam M)).bind SourceForkRequests.fromOrigin =
          ((Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M).bind
            SourceForkRequests.fromOrigin).map (mapRequest (Branch.body :: ·)) := by
        change ((if (ι m, Tag.dupNeg) ∈ Compiler.BinderUsePartition.allocated mOut.1 bOut then _ else
          (Compiler.CompiledForks.lookup allLAPP (ι m) [.fn, .body] (.port 2 2) headBetaPrefix M).map
            (fun o => { o with owner := .body :: o.owner })).bind SourceForkRequests.fromOrigin) = _
        rw [if_neg hNotAlloc, bind_fromOrigin_under]
      rw [hStepLam, hLM]; simp only [Option.map_some, Option.some.injEq]
      cases req; simp [mapRequest, List.map_map, Function.comp_def]
    rw [hφm, hPresTree]
    unfold FrontCopyFanHistory.requestAt; rw [hBaseA]
    change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam M) C.term))
      (FrozenHeadBeta.afterBeta M C.term).past (ι m) = _
    rw [hPres2, hPres1]
    simp [FrontCopyFanHistory.history, FrozenHeadBeta.initial, refInit, hLookSrc]
  have hNoForkCase : (∀ j, (j, Tag.dupNeg) ∉ nOut.nodes) →
      ∃ fs' z', Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (.app (.lam M) C.term)) z' ∧
        graphOf z'.net = graphOf z.net := by
    intro hNoF
    have hShiftInj : Function.Injective (fun a : Source.Addr => .fn :: .body :: a) :=
      fun _ _ h => (List.cons.inj (List.cons.inj h).2).2
    have hSim : CompareSimDesc (M.instantiate C.term) (.app (.lam M) C.term) (fun _ => True)
        (mapDescriptor (fun a => .fn :: .body :: a)) (refInit allLAPP (M.instantiate C.term)) stFinal φ := by
      refine ⟨wfInst, wfFinal, hNodes, hWires, hBaseI, hBaseF, fun _ _ _ _ _ _ => trivial, ?_⟩
      intro m tg hm hfan
      rcases hfan with rfl | rfl
      · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP _ m hm)
      · have hm0 : m ≠ 0 := by rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wfInst).tag_eq hm hInst0
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rcases iso.forkLookup m hm1 (List.mem_reverse.mp hm) with
          ⟨req, hLInst, hLM, _⟩ | ⟨_, _, _, j, _, _, _, _, hjMem, _, _, _⟩
        · have hR1 := hForkInM m req hm1 hm hLM
          have hR0 : FrontCopyFanHistory.requestAt (refInit allLAPP (M.instantiate C.term)) m =
              some (ResidualRequests.Descriptor.initial req) := by
            unfold FrontCopyFanHistory.requestAt; rw [hBaseI]
            change (SourceForkRequests.lookup allLAPP (M.instantiate C.term) m).map ResidualRequests.Descriptor.initial = _
            have hL : SourceForkRequests.lookup allLAPP (M.instantiate C.term) m = some req := hLInst
            rw [hL]; rfl
          rw [hR1, hR0]; rfl
        · exact False.elim (hNoF j hjMem)
    obtain ⟨gs, z', _, trTail, _, _, hGr⟩ := hSim.trace (addrMapHom hShiftInj) tr
    exact ⟨_, z', hReachFinal.append trTail, hGr⟩
  cases C with
  | id =>
    exact hNoForkCase (fun j h => by
      have : (j, Tag.dupNeg) ∈ [(1, Tag.lam), (0, .nfrcNeg)] := h; simp at this)
  | k =>
    exact hNoForkCase (fun j h => by
      have : (j, Tag.dupNeg) ∈ [(3, Tag.eraNeg), (2, .lam), (1, .lam), (0, .nfrcNeg)] := h; simp at this)
  | church2 =>
    let ps := lexicalSites 0 M
    have hSpec : LeafSiteSpec (M.instantiate (church 2)) ps := leafSiteSpec_instantiate (church_closed 2)
    have hSim : CompareSimDesc (M.instantiate (church 2)) (.app (.lam M) (church 2))
        (FrontValid (M.instantiate (church 2))) (c2Descriptor ps)
        (refInit allLAPP (M.instantiate (church 2))) stFinal φ := by
      refine ⟨wfInst, wfFinal, hNodes, hWires, hBaseI, hBaseF, frontValid_initial cInst, ?_⟩
      intro m tg hm hfan
      rcases hfan with rfl | rfl
      · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP _ m hm)
      · have hm0 : m ≠ 0 := by rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wfInst).tag_eq hm hInst0
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rcases iso.forkLookup m hm1 (List.mem_reverse.mp hm) with
          ⟨req, hLInst, hLM, hDisj⟩ | ⟨r, ce, pr, j, reqN, hCR, hPR, _, hjMem, hιEq, hLN, hLInst⟩
        · have hR1 := hForkInM m req hm1 hm hLM
          have hR0 : FrontCopyFanHistory.requestAt (refInit allLAPP (M.instantiate (church 2))) m =
              some (ResidualRequests.Descriptor.initial req) := by
            change FrontCopyFanHistory.requestAt (refInit allLAPP (M.instantiate DupCombinator.church2.term)) m = _
            unfold FrontCopyFanHistory.requestAt; rw [hBaseI]
            change (SourceForkRequests.lookup allLAPP (M.instantiate (church 2)) m).map ResidualRequests.Descriptor.initial = _
            have hL : SourceForkRequests.lookup allLAPP (M.instantiate (church 2)) m = some req := hLInst
            rw [hL]; rfl
          rw [hR1, hR0]
          simp only [Option.map_some, Option.some.injEq]
          have hSiteEq : ∀ u ∈ req.owner :: req.cut :: req.left ++ req.right,
              c2Site ps u = .fn :: .body :: u := by
            intro u hu
            have hNone : dropAnyPrefix? ps u = none := by
              cases hd : dropAnyPrefix? ps u with
              | none => rfl
              | some prr =>
                obtain ⟨hp, huEq⟩ := (dropAnyPrefix_eq_some_iff hSpec.disjoint).mp hd
                exact False.elim (hDisj u hu prr.1 hp prr.2 huEq)
            simp [c2Site, hNone]
          have hOwnNotIn : req.owner ∉ ps := fun hIn => hDisj req.owner List.mem_cons_self req.owner hIn [] (List.append_nil _).symm
          cases req with
          | mk own cut lt rt =>
            simp only [ResidualRequests.Descriptor.initial, c2Descriptor, c2Request, c2History, hOwnNotIn, ↓reduceIte,
              mapRequest, ResidualRequests.Descriptor.mk.injEq, SourceForkRequests.Request.mk.injEq, and_true]
            refine ⟨(hSiteEq own List.mem_cons_self).symm,
              (hSiteEq cut (List.mem_cons_of_mem _ List.mem_cons_self)).symm, ?_, ?_⟩
            · apply List.map_congr_left; intro u hu
              exact (hSiteEq u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hu)))).symm
            · apply List.map_congr_left; intro u hu
              exact (hSiteEq u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hu)))).symm
        · -- Fork inside copy `r` of `church 2` (so `j = 5`!)
          have hj5 : j = 5 := by
            have : (j, Tag.dupNeg) ∈ [(5, Tag.dupNeg), (4, .lapp), (3, .lapp), (2, .lam), (1, .lam), (0, .nfrcNeg)] := hjMem
            simp at this; exact this
          subst hj5
          have hReqN5 : reqN = ⟨[], [.body, .body, .arg, .fn], [[.body, .body, .fn]], [[.body, .body, .arg, .fn]]⟩ := by
            have hC2 : (Compiler.CompiledForks.lookup allLAPP 5 [] (.port 0 0) rootBuilder (church 2)).bind
                SourceForkRequests.fromOrigin =
                some ⟨[], [.body, .body, .arg, .fn], [[.body, .body, .fn]], [[.body, .body, .arg, .fn]]⟩ := by decide
            exact Option.some.inj (hLN.symm.trans hC2)
          subst hReqN5
          have hφm : φ.name m = ce.emb 5 := by rw [hφAt m .dupNeg hm]; simp [dst, hm0, hιEq]
          have hrU : r < trTree.uses.length := by
            obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hCR; rw [resTree.lenMatch] at hlt; exact hlt
          have hUseFst : (trTree.uses[r]'hrU).1 = pr := by
            have hM := congrArg (·[r]?) (by rw [hSpecT.1, hPathsU] : trTree.uses.map Prod.fst = lexicalSites 0 M)
            simp only [List.getElem?_map, List.getElem?_eq_getElem hrU, hPR] at hM
            exact Option.some.inj hM
          have hLiveR := resTree.copiesLive r ce (trTree.uses[r]'hrU).1 (trTree.uses[r]'hrU).2 hCR (List.getElem?_eq_getElem hrU)
          have hR1 : FrontCopyFanHistory.requestAt stFinal (φ.name m) =
              some ⟨church2ArgReq, .copy (.source [.fn]) [.fn :: .body :: pr] (.source [.arg]), false⟩ := by
            rw [hφm, hLiveR.2.2.2.2.2.2.1, hUseFst]; rfl
          have hR0 : FrontCopyFanHistory.requestAt (refInit allLAPP (M.instantiate (church 2))) m =
              some (ResidualRequests.Descriptor.initial (mapRequest (fun u => pr ++ u)
                ⟨[], [.body, .body, .arg, .fn], [[.body, .body, .fn]], [[.body, .body, .arg, .fn]]⟩)) := by
            change FrontCopyFanHistory.requestAt (refInit allLAPP (M.instantiate DupCombinator.church2.term)) m = _
            unfold FrontCopyFanHistory.requestAt; rw [hBaseI]
            change (SourceForkRequests.lookup allLAPP (M.instantiate (church 2)) m).map ResidualRequests.Descriptor.initial = _
            have hL : SourceForkRequests.lookup allLAPP (M.instantiate (church 2)) m = _ := hLInst
            rw [hL]; rfl
          have hPrIn : pr ∈ ps := List.mem_of_getElem? hPR
          have hC2SitePr : ∀ q, c2Site ps (pr ++ q) = .arg :: q := fun q => by
            have hd : dropAnyPrefix? ps (pr ++ q) = some (pr, q) :=
              (dropAnyPrefix_eq_some_iff hSpec.disjoint).mpr ⟨hPrIn, rfl⟩
            simp [c2Site, hd]
          have hC2Pr0 : c2Site ps pr = [.arg] := by simpa using hC2SitePr []
          rw [hR1, hR0]
          simp only [Option.map_some, ResidualRequests.Descriptor.initial, mapRequest,
            List.append_nil, c2Descriptor, c2Request, c2History, hPrIn, ↓reduceIte, church2ArgReq,
            List.map_cons, List.map_nil, hC2Pr0, hC2SitePr]
    obtain ⟨gs, z', _, trTail, _, _, hGr⟩ := hSim.trace (church2DescHom hSpec) tr
    exact ⟨_, z', hReachFinal.append trTail, hGr⟩

/-- **Unified Head-Duplicating Inverse-β Expansion (`duplicating_head_beta_expansion_o4`)**:
    for ANY `C ∈ {.id, .k, .church2}` (`idTerm`, `kTerm`, `church 2`) and ANY `M` (`M.Scoped 1`)
    with ARBITRARY multiplicity `k = (lexicalSites 0 M).length` (`k = 0`, `k = 1`, OR `k ≥ 2`!),
    if `M.instantiate C.term` satisfies `O4Cert`, then `(.app (.lam M) C.term)` AUTOMATICALLY
    satisfies `O4Cert` with the exact same normal form `v`! -/
theorem duplicating_head_beta_expansion_o4 (C : DupCombinator) {M v : Term} (hM : M.Scoped 1)
    (hO4 : O4Cert (M.instantiate C.term) v) :
    O4Cert (.app (.lam M) C.term) v := by
  by_cases hAff : (lexicalSites 0 M).length ≤ 1
  · exact affine_head_beta_expansion_o4 hM C.closed hAff hO4
  · exact O4Cert.of_trace_lift ⟨hM, C.closed⟩ (.step (.contract M C.term) (.refl _)) hO4
      (duplicating_head_beta_trace_lift C hM (by omega))

/-- Strong (`FanFree`) version of `duplicating_head_beta_expansion_o4`. -/
theorem duplicating_head_beta_expansion_o4_strong (C : DupCombinator) {M v : Term} (hM : M.Scoped 1)
    (hO4 : O4StrongCert (M.instantiate C.term) v) :
    O4StrongCert (.app (.lam M) C.term) v := by
  by_cases hAff : (lexicalSites 0 M).length ≤ 1
  · exact affine_head_beta_expansion_o4_strong hM C.closed hAff hO4
  · exact O4StrongCert.of_trace_lift ⟨hM, C.closed⟩ (.step (.contract M C.term) (.refl _)) hO4
      (duplicating_head_beta_trace_lift C hM (by omega))

theorem duplicating_head_beta_expansion_id_o4 {M v : Term} (hM : M.Scoped 1)
    (hO4 : O4Cert (M.instantiate idTerm) v) : O4Cert (.app (.lam M) idTerm) v :=
  duplicating_head_beta_expansion_o4 .id hM hO4

theorem duplicating_head_beta_expansion_k_o4 {M v : Term} (hM : M.Scoped 1)
    (hO4 : O4Cert (M.instantiate kTerm) v) : O4Cert (.app (.lam M) kTerm) v :=
  duplicating_head_beta_expansion_o4 .k hM hO4

theorem duplicating_head_beta_expansion_church2_o4 {M v : Term} (hM : M.Scoped 1)
    (hO4 : O4Cert (M.instantiate (church 2)) v) : O4Cert (.app (.lam M) (church 2)) v :=
  duplicating_head_beta_expansion_o4 .church2 hM hO4

/-- Single admissible inverse standard-β expansion step covered by our certified `O4` closure schemas:
    1. `affine`: ANY closed `N` (even diverging `Ω`!) when `x` occurs `≤ 1` time in `M` (erasing or linear),
    2. `dupComb`: ANY multiplicity `k` (including `k ≥ 2` duplicating!) when `N ∈ {idTerm, kTerm, church 2}`. -/
inductive AdmissibleExpStep : Term → Term → Prop where
  | affine {M N : Term} (hM : M.Scoped 1) (hN : N.Closed) (hAff : (lexicalSites 0 M).length ≤ 1) :
      AdmissibleExpStep (.app (.lam M) N) (M.instantiate N)
  | dupComb (C : DupCombinator) {M : Term} (hM : M.Scoped 1) :
      AdmissibleExpStep (.app (.lam M) C.term) (M.instantiate C.term)

theorem AdmissibleExpStep.beta {t t' : Term} (h : AdmissibleExpStep t t') : Term.Beta t t' := by
  cases h with
  | affine _ _ _ => exact .contract _ _
  | dupComb _ _ => exact .contract _ _

/-- Multi-step admissible standard-β expansion chain `t₀ →_{std-β}^* t_m`. -/
inductive AdmissibleExpChain : Term → Term → Prop where
  | refl (t : Term) : AdmissibleExpChain t t
  | step {t₀ t₁ t₂ : Term} (h : AdmissibleExpStep t₀ t₁) (rest : AdmissibleExpChain t₁ t₂) :
      AdmissibleExpChain t₀ t₂

theorem AdmissibleExpChain.reduces {t₀ t_m : Term} (ch : AdmissibleExpChain t₀ t_m) :
    t₀.Reduces t_m := by
  induction ch with
  | refl t => exact .refl t
  | step h _ ih => exact .step h.beta ih

theorem AdmissibleExpChain.trans {t₀ t₁ t₂ : Term}
    (c1 : AdmissibleExpChain t₀ t₁) (c2 : AdmissibleExpChain t₁ t₂) :
    AdmissibleExpChain t₀ t₂ := by
  induction c1 with
  | refl _ => exact c2
  | step h _ ih => exact .step h (ih c2)

/-- **Iterated Multi-Step Inverse Standard-β Expansion Closure (`iterated_expansion_o4`)**:
    for ANY multi-step chain `t₀ →_{std-β}^* t_m` of affine (erasing/linear) and combinator-duplicating
    head-β expansions, if `t_m` satisfies `O4Cert t_m v`, then `t₀` AUTOMATICALLY satisfies `O4Cert t₀ v`
    with exact same normal form `v` (hence full `FrozenHalt`, `CoversNeeded`, `ReadsRoot`, `frontier`,
    and global `O1` all-schedule confluence)! -/
theorem iterated_expansion_o4 {t₀ t_m v : Term}
    (ch : AdmissibleExpChain t₀ t_m) (hO4 : O4Cert t_m v) :
    O4Cert t₀ v := by
  induction ch with
  | refl _ => exact hO4
  | step h _ ih =>
    cases h with
    | affine hM hN hAff => exact affine_head_beta_expansion_o4 hM hN hAff (ih hO4)
    | dupComb C hM => exact duplicating_head_beta_expansion_o4 C hM (ih hO4)

/-- Strong (`FanFree`) version of `iterated_expansion_o4`. -/
theorem iterated_expansion_o4_strong {t₀ t_m v : Term}
    (ch : AdmissibleExpChain t₀ t_m) (hO4 : O4StrongCert t_m v) :
    O4StrongCert t₀ v := by
  induction ch with
  | refl _ => exact hO4
  | step h _ ih =>
    cases h with
    | affine hM hN hAff => exact affine_head_beta_expansion_o4_strong hM hN hAff (ih hO4)
    | dupComb C hM => exact duplicating_head_beta_expansion_o4_strong C hM (ih hO4)

/-! ## Section 5: Application-Context `O4` Composition (`ConsumerSim` & `app_context_o4_compose`) -/

/-- Lifts an injective address map `τ` on the function subterm `F` (under `Branch.fn`) to all addresses
    of `(.app F A)`, keeping argument addresses (`Branch.arg :: ·`) fixed! -/
def appLiftAddr (τ : Source.Addr → Source.Addr) : Source.Addr → Source.Addr
  | .fn :: a => .fn :: τ a
  | a => a

theorem appLiftAddr_injective {τ : Source.Addr → Source.Addr} (hτ : Function.Injective τ) :
    Function.Injective (appLiftAddr τ) := by
  intro a₁ a₂ h
  cases a₁ with
  | nil =>
    cases a₂ with
    | nil => rfl
    | cons b₂ r₂ => cases b₂ <;> simp [appLiftAddr] at h
  | cons b₁ r₁ =>
    cases b₁ with
    | fn =>
      cases a₂ with
      | nil => simp [appLiftAddr] at h
      | cons b₂ r₂ =>
        cases b₂ with
        | fn => simp [appLiftAddr] at h; rw [hτ h]
        | arg | body => simp [appLiftAddr] at h
    | arg =>
      cases a₂ with
      | nil => simp [appLiftAddr] at h
      | cons b₂ r₂ =>
        cases b₂ with
        | fn => simp [appLiftAddr] at h
        | arg => simp [appLiftAddr] at h; rw [h]
        | body => simp [appLiftAddr] at h
    | body =>
      cases a₂ with
      | nil => simp [appLiftAddr] at h
      | cons b₂ r₂ =>
        cases b₂ with
        | fn => simp [appLiftAddr] at h
        | arg => simp [appLiftAddr] at h
        | body => simp [appLiftAddr] at h; rw [h]

private def rhsRotNfrc : Net Tag := (nativeRhs false .lapp .nfrcNeg).getD default
private def rhsRotApp : Net Tag := (nativeRhs false .lapp .app).getD default

private theorem nativeRhs_lapp_nfrcNeg (bit : Bool) :
    nativeRhs bit .lapp .nfrcNeg = some rhsRotNfrc := by cases bit <;> rfl

private theorem nativeRhs_lapp_app (bit : Bool) :
    nativeRhs bit .lapp .app = some rhsRotApp := by cases bit <;> rfl

private theorem contract_hasWire_rename_nonPin {g h rhs : Net Tag} {i j dR : Nat} {a b : Tag} {f f' : Names}
    (wfg : g.WellFormed nativeSignature [.neg]) (wfh : h.WellFormed nativeSignature [.neg])
    (liveG : ActiveAt nativeSignature g i j a b)
    (liveH : ActiveAt nativeSignature h (f.name i) (f.name j) a b)
    (typed : ValidRHS nativeSignature a b rhs)
    (hdR : (dR, Tag.nfrcNeg) ∈ g.nodes) (hdRPin : g.HasWire (.pin 0) (.port dR 1))
    (hjdR : j ≠ dR)
    (hWires : ∀ x y, g.HasWire x y → x ≠ .pin 0 → y ≠ .pin 0 →
      h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y))
    (hOld : ∀ m tg, (m, tg) ∈ g.nodes → f'.name m = f.name m)
    (hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (g.nextId + k) = h.nextId + k) :
    ∀ x y, (contract nativeSignature g i j a b rhs).HasWire x y → x ≠ .pin 0 → y ≠ .pin 0 →
      (contract nativeSignature h (f.name i) (f.name j) a b rhs).HasWire
        (renameEndpoint f'.name x) (renameEndpoint f'.name y) := by
  have hidR : i ≠ dR := by
    intro hEq; subst hEq
    have hTag := (FanNativeWires.Regular.of_wellFormed wfg).tag_eq liveG.2.1 hdR
    subst hTag; cases liveG.2.2.2.1
  have hdRLt : dR < g.nextId := g.lt_nextId_of_mem hdR
  let hMapJoint : Joint → Joint := fun
    | .socket k => .socket k
    | .outer e => .outer (renameEndpoint f'.name e)
  have hInj : Function.Injective (renameEndpoint f'.name) := renameEndpoint_inj f'
  have hRenEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires →
      renameEndpoint f'.name e = renameEndpoint f.name e := by
    intro e he; cases e with
    | pin _ => rfl
    | port m s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
      simp [renameEndpoint, hOld m tg hm]
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i j (nativeSignature.aux a).length e = some x →
      oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (renameEndpoint f.name e) = some (hMapJoint x) := by
    intro e x he hx; cases e with
    | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hx
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx; cases hx; simp [renameEndpoint, oldEnd, hMapJoint]
        · by_cases hmj : m = j
          · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [renameEndpoint, oldEnd, hji, hMapJoint]
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
  have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
      newEnd h.nextId e = hMapJoint (newEnd g.nextId e) := by
    intro e he; cases e with
    | pin _ => rfl
    | port k s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed typed).declared he
      simp [newEnd, hMapJoint, renameEndpoint, hNew k tg hm]
  let wsG := staged nativeSignature g i j a rhs
  let wsH := staged nativeSignature h (f.name i) (f.name j) a rhs
  let isPin : Joint → Bool := fun z => decide (z = .outer (.pin 0) ∨ z = .outer (.port dR 1))
  have hOldNotPin : ∀ {e : Endpoint} {z : Joint}, oldEnd i j (nativeSignature.aux a).length e = some z →
      e ≠ .pin 0 → e ≠ .port dR 1 → isPin z = false := by
    intro e z hz h1 h2; cases e with
    | pin k =>
      simp only [oldEnd, Option.some.injEq] at hz; subst hz
      simp only [isPin, decide_eq_false_iff_not, not_or]; exact ⟨fun h => h1 (Joint.outer.inj h), by intro h; cases h⟩
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hz
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hz
          · simp [oldEnd, hmi, hmj] at hz; subst hz; simp [isPin]
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hz; subst hz; simp [isPin]
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hz; subst hz; simp [isPin]
          · simp [oldEnd, hmi, hmj] at hz; subst hz
            simp only [isPin, decide_eq_false_iff_not, not_or]
            exact ⟨(by intro h; cases h), fun h => h2 (Joint.outer.inj h)⟩
  have hEdge : ∀ {u v : Joint}, (u, v) ∈ wsG →
      isPin u = isPin v ∧ (isPin u = false → Walk wsH (hMapJoint u) (hMapJoint v)) := by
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
          by_cases h1p : e1 = .pin 0
          · subst h1p
            have h2d : e2 = .port dR 1 := hasWire_unique wfg (.inl hmem) hdRPin
            subst h2d
            simp [oldEnd, hidR.symm, hjdR.symm] at ho1 ho2; subst ho1; subst ho2
            exact ⟨by simp [isPin], fun h => by simp [isPin] at h⟩
          · by_cases h2p : e2 = .pin 0
            · subst h2p
              have h1d : e1 = .port dR 1 := hasWire_unique wfg (.inr hmem) hdRPin
              subst h1d
              simp [oldEnd, hidR.symm, hjdR.symm] at ho1 ho2; subst ho1; subst ho2
              exact ⟨by simp [isPin], fun h => by simp [isPin] at h⟩
            · have h1d : e1 ≠ .port dR 1 := fun h => h2p (hasWire_unique wfg (h ▸ .inl hmem) hdRPin.symm)
              have h2d : e2 ≠ .port dR 1 := fun h => h1p (hasWire_unique wfg (h ▸ .inr hmem) hdRPin.symm)
              have huF := hOldNotPin ho1 h1p h1d
              have hvF := hOldNotPin ho2 h2p h2d
              refine ⟨by rw [huF, hvF], fun _ => ?_⟩
              have hwH := hWires e1 e2 (.inl hmem) h1p h2p
              have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) ho1
              have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) ho2
              exact hwH.elim
                (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                  change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h1, h2]⟩)))
                (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                  change both (oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length) _ = _; simp [both, h2, h1]⟩))).symm)
    · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hNewNotPin : ∀ e, isPin (newEnd g.nextId e) = false := fun e => by
        cases e with
        | pin _ => simp [newEnd, isPin]
        | port k s =>
          simp only [newEnd, isPin, decide_eq_false_iff_not, not_or]
          exact ⟨(by intro h; cases h), fun h => by have := (Endpoint.port.inj (Joint.outer.inj h)).1; omega⟩
      refine ⟨by rw [hNewNotPin e1, hNewNotPin e2], fun _ => ?_⟩
      rw [← hNewEnd (FanNativeWires.end_of_wire (.inl hmem)), ← hNewEnd (FanNativeWires.end_of_wire (.inr hmem))]
      exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(e1, e2), hmem, rfl⟩))
  have hWalk : ∀ {u v : Joint}, Walk wsG u v →
      isPin u = isPin v ∧ (isPin u = false → Walk wsH (hMapJoint u) (hMapJoint v)) := by
    intro u v w; induction w with
    | refl _ => exact ⟨rfl, fun _ => .refl _⟩
    | edge m => exact hEdge m
    | symm _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.trans h)).symm⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun h => (ih1.2 h).trans (ih2.2 (ih1.1.symm.trans h))⟩
  intro x y hxy hx0 hy0
  obtain ⟨hne, walk⟩ := (hasWire_iff wfg liveG typed x y).mp hxy
  have hW := hWalk walk
  have hxNotPin : isPin (.outer x) = false := by
    by_cases hxd : x = .port dR 1
    · subst hxd
      have hTrue : isPin (.outer (.port dR 1)) = true := by simp [isPin]
      rw [hTrue] at hW
      have hOr : y = .pin 0 ∨ y = .port dR 1 := by simpa [isPin] using hW.1.symm
      rcases hOr with rfl | rfl
      · exact False.elim (hy0 rfl)
      · exact False.elim (hne rfl)
    · simp [isPin, hx0, hxd]
  exact (hasWire_iff wfh liveH typed _ _).mpr ⟨fun eq => hne (hInj eq), hW.2 hxNotPin⟩

private theorem contract_hasWire_rotate_app {g h : Net Tag} {i dR : Nat} {f f' : Names}
    (wfg : g.WellFormed nativeSignature [.neg]) (wfh : h.WellFormed nativeSignature [.neg])
    (liveG : ActiveAt nativeSignature g i dR .lapp .nfrcNeg)
    (liveH : ActiveAt nativeSignature h (f.name i) (f.name dR) .lapp .app)
    (hdRPin : g.HasWire (.pin 0) (.port dR 1))
    (hWires : ∀ x y, g.HasWire x y → x ≠ .pin 0 → y ≠ .pin 0 →
      h.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y))
    (hOld : ∀ m tg, (m, tg) ∈ g.nodes → f'.name m = f.name m)
    (hNew0 : f'.name g.nextId = h.nextId) (hNew1 : f'.name (g.nextId + 1) = h.nextId + 1) :
    ∀ x y, (contract nativeSignature g i dR .lapp .nfrcNeg rhsRotNfrc).HasWire x y →
      x ≠ .pin 0 → y ≠ .pin 0 →
      (contract nativeSignature h (f.name i) (f.name dR) .lapp .app rhsRotApp).HasWire
        (renameEndpoint f'.name x) (renameEndpoint f'.name y) := by
  have hTypedN := nativeRhs_valid .lapp .nfrcNeg false rhsRotNfrc (nativeRhs_lapp_nfrcNeg false)
  have hTypedA := nativeRhs_valid .lapp .app false rhsRotApp (nativeRhs_lapp_app false)
  let hMapJoint : Joint → Joint := fun
    | .socket k => .socket k
    | .outer e => .outer (renameEndpoint f'.name e)
  have hInj : Function.Injective (renameEndpoint f'.name) := renameEndpoint_inj f'
  have hRenEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends g.wires →
      renameEndpoint f'.name e = renameEndpoint f.name e := by
    intro e he; cases e with
    | pin _ => rfl
    | port m s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
      simp [renameEndpoint, hOld m tg hm]
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i dR 2 e = some x →
      oldEnd (f.name i) (f.name dR) 2 (renameEndpoint f.name e) = some (hMapJoint x) := by
    intro e x he hx; cases e with
    | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx
        · by_cases hmj : m = dR
          · subst hmj; simp [oldEnd, hmi] at hx
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name dR := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx; cases hx; simp [renameEndpoint, oldEnd, hMapJoint]
        · by_cases hmj : m = dR
          · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [renameEndpoint, oldEnd, hji, hMapJoint]
          · have h1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have h2 : f.name m ≠ f.name dR := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            have hEqEnd := hRenEnd he
            simp [renameEndpoint, oldEnd, h1, h2, hMapJoint]
            exact (Endpoint.port.inj hEqEnd).1.symm
  let wsG := staged nativeSignature g i dR .lapp rhsRotNfrc
  let wsH := staged nativeSignature h (f.name i) (f.name dR) .lapp rhsRotApp
  let isPin3 : Joint → Bool := fun z =>
    decide (z = .outer (.pin 0) ∨ z = .socket 2 ∨ z = .outer (.port (g.nextId + 1) 1))
  have hOldNotPin3 : ∀ {e : Endpoint} {z : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i dR 2 e = some z → e ≠ .pin 0 → e ≠ .port dR 1 → isPin3 z = false := by
    intro e z he hz h1 h2; cases e with
    | pin k =>
      simp only [oldEnd, Option.some.injEq] at hz; subst hz
      simp only [isPin3, decide_eq_false_iff_not, not_or]
      exact ⟨fun h => h1 (Joint.outer.inj h), (by intro h; cases h), (by intro h; cases h)⟩
    | port m s =>
      obtain ⟨tg, hm, hs⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
      have hmlt : m < g.nextId := g.lt_nextId_of_mem hm
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hz
        · by_cases hmj : m = dR
          · subst hmj; simp [oldEnd, hmi] at hz
          · simp [oldEnd, hmi, hmj] at hz; subst hz; simp [isPin3]
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi
          have htg : tg = .lapp := (FanNativeWires.Regular.of_wellFormed wfg).tag_eq hm liveG.2.1
          subst htg; simp [Tag.aux] at hs
          simp [oldEnd] at hz; subst hz
          simp only [isPin3, decide_eq_false_iff_not, not_or]
          exact ⟨(by intro h; cases h), fun h => by have := Joint.socket.inj h; omega, (by intro h; cases h)⟩
        · by_cases hmj : m = dR
          · subst hmj
            have htg : tg = .nfrcNeg := (FanNativeWires.Regular.of_wellFormed wfg).tag_eq hm liveG.2.2.1
            subst htg; simp [Tag.aux] at hs
            have : s' = 0 := by omega
            subst this; exact False.elim (h2 rfl)
          · simp [oldEnd, hmi, hmj] at hz; subst hz
            simp only [isPin3, decide_eq_false_iff_not, not_or]
            exact ⟨(by intro h; cases h), (by intro h; cases h),
              fun h => by have := (Endpoint.port.inj (Joint.outer.inj h)).1; omega⟩
  have hEdge : ∀ {u v : Joint}, (u, v) ∈ wsG →
      isPin3 u = isPin3 v ∧ (isPin3 u = false → Walk wsH (hMapJoint u) (hMapJoint v)) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
      change both (oldEnd i dR 2) (e1, e2) = some (u, v) at hboth
      cases ho1 : oldEnd i dR 2 e1 with
      | none => simp [both, ho1] at hboth
      | some u' =>
        cases ho2 : oldEnd i dR 2 e2 with
        | none => simp [both, ho1, ho2] at hboth
        | some v' =>
          simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
          by_cases h1p : e1 = .pin 0
          · subst h1p
            have h2d : e2 = .port dR 1 := hasWire_unique wfg (.inl hmem) hdRPin
            subst h2d
            simp [oldEnd, liveG.1.symm] at ho1 ho2; subst ho1; subst ho2
            exact ⟨by simp [isPin3], fun h => by simp [isPin3] at h⟩
          · by_cases h2p : e2 = .pin 0
            · subst h2p
              have h1d : e1 = .port dR 1 := hasWire_unique wfg (.inr hmem) hdRPin
              subst h1d
              simp [oldEnd, liveG.1.symm] at ho1 ho2; subst ho1; subst ho2
              exact ⟨by simp [isPin3], fun h => by simp [isPin3] at h⟩
            · have h1d : e1 ≠ .port dR 1 := fun h => h2p (hasWire_unique wfg (h ▸ .inl hmem) hdRPin.symm)
              have h2d : e2 ≠ .port dR 1 := fun h => h1p (hasWire_unique wfg (h ▸ .inr hmem) hdRPin.symm)
              have huF := hOldNotPin3 (FanNativeWires.end_of_wire (.inl hmem)) ho1 h1p h1d
              have hvF := hOldNotPin3 (FanNativeWires.end_of_wire (.inr hmem)) ho2 h2p h2d
              refine ⟨by rw [huF, hvF], fun _ => ?_⟩
              have hwH := hWires e1 e2 (.inl hmem) h1p h2p
              have h1 := hOldEnd (FanNativeWires.end_of_wire (.inl hmem)) ho1
              have h2 := hOldEnd (FanNativeWires.end_of_wire (.inr hmem)) ho2
              exact hwH.elim
                (fun m => Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                  change both (oldEnd (f.name i) (f.name dR) 2) _ = _; simp [both, h1, h2]⟩)))
                (fun m => (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, m, by
                  change both (oldEnd (f.name i) (f.name dR) 2) _ = _; simp [both, h2, h1]⟩))).symm)
    · obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hList : (e1, e2) ∈ [(.pin 0, .port 0 1), (.pin 1, .port 0 0), (.port 1 0, .port 0 2), (.pin 2, .port 1 1)] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hList
      rcases hList with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨by simp [newEnd, isPin3], fun _ => ?_⟩
        refine Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 0, .port 0 1), by decide, ?_⟩))
        simp [newEnd, hMapJoint, renameEndpoint, hNew0]
      · refine ⟨by simp [newEnd, isPin3], fun _ => ?_⟩
        refine Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 1, .port 0 0), by decide, ?_⟩))
        simp [newEnd, hMapJoint, renameEndpoint, hNew0]
      · refine ⟨by simp [newEnd, isPin3], fun _ => ?_⟩
        refine Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.port 1 0, .port 0 2), by decide, ?_⟩))
        simp [newEnd, hMapJoint, renameEndpoint, hNew0, hNew1]
      · exact ⟨by simp [newEnd, isPin3], fun h => by simp [newEnd, isPin3] at h⟩
  have hWalk : ∀ {u v : Joint}, Walk wsG u v →
      isPin3 u = isPin3 v ∧ (isPin3 u = false → Walk wsH (hMapJoint u) (hMapJoint v)) := by
    intro u v w; induction w with
    | refl _ => exact ⟨rfl, fun _ => .refl _⟩
    | edge m => exact hEdge m
    | symm _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.trans h)).symm⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun h => (ih1.2 h).trans (ih2.2 (ih1.1.symm.trans h))⟩
  intro x y hxy hx0 hy0
  obtain ⟨hne, walk⟩ := (hasWire_iff wfg liveG hTypedN x y).mp hxy
  have hW := hWalk walk
  have hxNotPin3 : isPin3 (.outer x) = false := by
    by_cases hx1 : x = .port (g.nextId + 1) 1
    · subst hx1
      have hTrue : isPin3 (.outer (.port (g.nextId + 1) 1)) = true := by simp [isPin3]
      rw [hTrue] at hW
      have hOr : y = .pin 0 ∨ y = .port (g.nextId + 1) 1 := by simpa [isPin3] using hW.1.symm
      rcases hOr with rfl | rfl
      · exact False.elim (hy0 rfl)
      · exact False.elim (hne rfl)
    · simp [isPin3, hx0, hx1]
  exact (hasWire_iff wfh liveH hTypedA _ _).mpr ⟨fun eq => hne (hInj eq), hW.2 hxNotPin3⟩

/-- Node IDs currently owned by the simulated `F`-subgraph inside `F A`. -/
private def ownedBy (r : RefState) (φ : Names) (m : Nat) : Prop :=
  ∃ n tg, (n, tg) ∈ r.net.nodes ∧ m = φ.name n

/-- **Consumer-Replacement Simulation (`ConsumerSim`)**:
    replays weak-head reduction of `F` inside `(.app F A)` by replacing `F`'s root demand node
    `(dR, .nfrcNeg)` with the application consumer node `(cS, .app)` whose auxiliary ports remain
    wired to the untouched argument `A` (`argRoot`) and outer demand (`outDemand`)! -/
private structure ConsumerSim (F A : Term)
    (extNode : Nat → Tag → Prop) (extWire0 : Endpoint → Endpoint → Prop)
    (extReq0 : Nat → Option ResidualRequests.Descriptor)
    (argRoot outDemand : Endpoint)
    (r s : RefState) (φ : Names) (dR cS : Nat) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  dRLive : (dR, .nfrcNeg) ∈ r.net.nodes
  dRPin : r.net.HasWire (.pin 0) (.port dR 1)
  cSLive : (cS, .app) ∈ s.net.nodes
  φdR : φ.name dR = cS
  cSArg : s.net.HasWire (.port cS 1) argRoot
  cSOut : s.net.HasWire (.port cS 2) outDemand
  argExt : EndAwayPred (ownedBy r φ) argRoot
  outExt : EndAwayPred (ownedBy r φ) outDemand
  nodesPart : ∀ m tg, (m, tg) ∈ s.net.nodes ↔
    (m = cS ∧ tg = .app) ∨ (∃ n, n ≠ dR ∧ (n, tg) ∈ r.net.nodes ∧ m = φ.name n) ∨ extNode m tg
  extDisj : ∀ m tg, extNode m tg → ¬ ownedBy r φ m
  wiresInner : ∀ x y, r.net.HasWire x y → x ≠ .pin 0 → y ≠ .pin 0 →
    s.net.HasWire (renameEndpoint φ.name x) (renameEndpoint φ.name y)
  extWires : ∀ x y, extWire0 x y →
    s.net.HasWire x y ∧ EndAwayPred (ownedBy r φ) x ∧ EndAwayPred (ownedBy r φ) y
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP F
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP (.app F A)
  reqsInner : ∀ n tg, (n, tg) ∈ r.net.nodes → SoleFanAncestry.Fan tg →
    FrontCopyFanHistory.requestAt s (φ.name n) =
      (FrontCopyFanHistory.requestAt r n).map (mapDescriptor (Branch.fn :: ·))
  reqsExt : ∀ m tg, extNode m tg → SoleFanAncestry.Fan tg →
    FrontCopyFanHistory.requestAt s m = extReq0 m

private theorem endBelow_of_hasWire {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {x y : Endpoint} (hw : g.HasWire x y) : EndBelow g.nextId x := by
  cases x with
  | pin _ => trivial
  | port m _ =>
    obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf).declared (end_of_hasWire hw)
    exact g.lt_nextId_of_mem hm

private theorem endAway_of_ownedBy {r : RefState} {φ : Names} {i j : Nat} {a b : Tag}
    (hi : (i, a) ∈ r.net.nodes) (hj : (j, b) ∈ r.net.nodes)
    {e : Endpoint} (he : EndAwayPred (ownedBy r φ) e) :
    e.away (φ.name i) (φ.name j) := by
  cases e with
  | pin _ => trivial
  | port m _ => exact ⟨fun h => he ⟨i, a, hi, h⟩, fun h => he ⟨j, b, hj, h⟩⟩

private theorem endAway_ownedBy_step {r r' s : RefState} {φ φ' : Names} {e : Endpoint}
    (hBelow : EndBelow s.net.nextId e) (hAw : EndAwayPred (ownedBy r φ) e)
    (hNodesR' : ∀ n tg, (n, tg) ∈ r'.net.nodes → (n, tg) ∈ r.net.nodes ∨ s.net.nextId ≤ φ'.name n)
    (hOld : ∀ n tg, (n, tg) ∈ r.net.nodes → φ'.name n = φ.name n) :
    EndAwayPred (ownedBy r' φ') e := by
  cases e with
  | pin _ => trivial
  | port m _ =>
    change m < s.net.nextId at hBelow
    rintro ⟨n, tg, hm, rfl⟩
    rcases hNodesR' n tg hm with hInR | hFresh
    · exact hAw ⟨n, tg, hInR, hOld n tg hInR⟩
    · omega

private theorem ConsumerSim.step {F A : Term}
    {extNode : Nat → Tag → Prop} {extWire0 : Endpoint → Endpoint → Prop}
    {extReq0 : Nat → Option ResidualRequests.Descriptor}
    {argRoot outDemand : Endpoint}
    {r s u : RefState} {φ : Names} {dR cS : Nat} {fr : Frame}
    (sim : ConsumerSim F A extNode extWire0 extReq0 argRoot outDemand r s φ dR cS)
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u)
    (hOk : fr.negativeId = dR → fr.action.positive = .lapp) :
    ∃ frS v φ' cS',
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      ConsumerSim F A extNode extWire0 extReq0 argRoot outDemand u v φ'
        (if fr.negativeId = dR then r.net.nextId + 1 else dR) cS' := by
  have hFnInj : Function.Injective (Branch.fn :: ·) := fun _ _ h => (List.cons.inj h).2
  have H := addrMapHom hFnInj
  cases edge with
  | @fire i j a b rhs live rule =>
    have hidR : i ≠ dR := by
      intro hEq; subst hEq
      have hTag := (FanNativeWires.Regular.of_wellFormed sim.wfR).tag_eq live.2.1 sim.dRLive
      subst hTag; cases live.2.2.2.1
    have hiS : (φ.name i, a) ∈ s.net.nodes :=
      (sim.nodesPart _ _).mpr (.inr (.inl ⟨i, hidR, live.2.1, rfl⟩))
    have hWireIJ : s.net.HasWire (.port (φ.name i) 0) (.port (φ.name j) 0) :=
      sim.wiresInner (.port i 0) (.port j 0) live.2.2.2.2.2 (by intro h; cases h) (by intro h; cases h)
    have hNodesR_lt : ∀ n tg, (n, tg) ∈ r.net.nodes → φ.name n < s.net.nextId := by
      intro n tg hn
      by_cases hnd : n = dR
      · subst hnd; rw [sim.φdR]; exact s.net.lt_nextId_of_mem sim.cSLive
      · exact s.net.lt_nextId_of_mem ((sim.nodesPart _ _).mpr (.inr (.inl ⟨n, hnd, hn, rfl⟩)))
    by_cases hjd : j = dR
    · -- Case 2: `(i, .lapp) × (dR, .nfrcNeg)` in `r`, mirrored by `(φ i, .lapp) × (cS, .app)` in `s`!
      subst j
      have ha : a = .lapp := hOk rfl
      subst ha
      have hb : b = .nfrcNeg := (FanNativeWires.Regular.of_wellFormed sim.wfR).tag_eq live.2.2.1 sim.dRLive
      subst hb
      have hRhsEq : rhs = rhsRotNfrc := Option.some.inj (rule.symm.trans (nativeRhs_lapp_nfrcNeg _))
      subst hRhsEq
      have hTypedN := nativeRhs_valid .lapp .nfrcNeg false rhsRotNfrc (nativeRhs_lapp_nfrcNeg false)
      have hTypedA := nativeRhs_valid .lapp .app false rhsRotApp (nativeRhs_lapp_app false)
      have liveS : ActiveAt nativeSignature s.net (φ.name i) cS .lapp .app :=
        ⟨fun h => hidR (φ.injective (h.trans sim.φdR.symm)), hiS, sim.cSLive, rfl, rfl, sim.φdR ▸ hWireIJ⟩
      have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (φ.name i) cS) .lapp .app = some rhsRotApp :=
        nativeRhs_lapp_app _
      let stepR := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) live rule
      let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
      let frS := frameOf FrontCopyFanHistory.compareRequests s (φ.name i) cS .lapp .app
      let v : RefState := ⟨contract nativeSignature s.net (φ.name i) cS .lapp .app rhsRotApp, frS :: s.past⟩
      let φ' := adjustRange φ r.net.nextId s.net.nextId 2
      have hAdj := adjustRange_spec φ r.net.nextId s.net.nextId 2
      have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → φ'.name m = φ.name m := fun m tg hm =>
        hAdj.1 m (r.net.lt_nextId_of_mem hm) (hNodesR_lt m tg hm)
      have hNew0 : φ'.name r.net.nextId = s.net.nextId := hAdj.2 0 (by omega)
      have hNew1 : φ'.name (r.net.nextId + 1) = s.net.nextId + 1 := hAdj.2 1 (by omega)
      have wfU := contract_wellFormed sim.wfR live hTypedN
      have wfV := contract_wellFormed sim.wfS liveS hTypedA
      have hMemU : ∀ n tg, (n, tg) ∈ (contract nativeSignature r.net i dR .lapp .nfrcNeg rhsRotNfrc).nodes ↔
          ((n, tg) ∈ r.net.nodes ∧ n ≠ i ∧ n ≠ dR) ∨
          (n = r.net.nextId ∧ tg = .app) ∨ (n = r.net.nextId + 1 ∧ tg = .nfrcNeg) := by
        intro n tg; rw [FanExchangeGraph.contract_member]
        change (_ ∨ ∃ k, (k, tg) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ n = r.net.nextId + k) ↔ _
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro (h | ⟨k, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
          · exact .inl h
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact .inl h
          · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
          · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
      have hMemV : ∀ m tg, (m, tg) ∈ v.net.nodes ↔
          ((m, tg) ∈ s.net.nodes ∧ m ≠ φ.name i ∧ m ≠ cS) ∨
          (m = s.net.nextId ∧ tg = .app) ∨ (m = s.net.nextId + 1 ∧ tg = .app) := by
        intro m tg; change (m, tg) ∈ (contract nativeSignature s.net (φ.name i) cS .lapp .app rhsRotApp).nodes ↔ _
        rw [FanExchangeGraph.contract_member]
        change (_ ∨ ∃ k, (k, tg) ∈ [(0, Tag.app), (1, .app)] ∧ m = s.net.nextId + k) ↔ _
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        constructor
        · rintro (h | ⟨k, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
          · exact .inl h
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact .inl h
          · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
          · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
      have hNodesR' : ∀ n tg, (n, tg) ∈ (contract nativeSignature r.net i dR .lapp .nfrcNeg rhsRotNfrc).nodes →
          (n, tg) ∈ r.net.nodes ∨ s.net.nextId ≤ φ'.name n := by
        intro n tg hn
        rcases (hMemU n tg).mp hn with ⟨hIn, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl hIn
        · rw [hNew0]; exact .inr (Nat.le_refl _)
        · rw [hNew1]; exact .inr (by omega)
      refine ⟨frS, v, φ', s.net.nextId + 1, stepS, ?_⟩
      simp only [frameOf, ↓reduceIte]
      refine ⟨wfU, wfV, (hMemU ..).mpr (.inr (.inr ⟨rfl, rfl⟩)), ?_, (hMemV ..).mpr (.inr (.inr ⟨rfl, rfl⟩)),
        hNew1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        base_preserved_step stepR sim.baseR, base_preserved_step stepS sim.baseS, ?_, ?_⟩
      · -- dRPin'
        exact wire_plug sim.wfR live hTypedN sim.dRPin (by simp [oldEnd]) (oldEnd_neg_socket (by omega))
          (k := 2) (n := 1) (s := 1) (by decide) (by intro h; cases h)
      · -- cSArg'
        have hAwArg := endAway_of_ownedBy live.2.1 sim.dRLive sim.argExt
        rw [sim.φdR] at hAwArg
        have hArgBelow := endBelow_of_hasWire sim.wfS sim.cSArg.symm
        exact (wire_plug sim.wfS liveS hTypedA sim.cSArg.symm (oldEnd_outer_of_away hAwArg) (oldEnd_neg_socket liveS.1.symm)
          (k := 2) (n := 1) (s := 1) (by decide) (by
            cases argRoot with
            | pin _ => intro h; cases h
            | port m _ => change m < s.net.nextId at hArgBelow; intro h; have := (Endpoint.port.inj h).1; omega)).symm
      · -- cSOut'
        have hAwOut := endAway_of_ownedBy live.2.1 sim.dRLive sim.outExt
        rw [sim.φdR] at hAwOut
        have hOutBelow := endBelow_of_hasWire sim.wfS sim.cSOut.symm
        exact (wire_plug sim.wfS liveS hTypedA sim.cSOut.symm (oldEnd_outer_of_away hAwOut) (oldEnd_neg_socket liveS.1.symm)
          (k := 3) (n := 1) (s := 2) (by decide) (by
            cases outDemand with
            | pin _ => intro h; cases h
            | port m _ => change m < s.net.nextId at hOutBelow; intro h; have := (Endpoint.port.inj h).1; omega)).symm
      · exact endAway_ownedBy_step (endBelow_of_hasWire sim.wfS sim.cSArg.symm) sim.argExt hNodesR' hOld
      · exact endAway_ownedBy_step (endBelow_of_hasWire sim.wfS sim.cSOut.symm) sim.outExt hNodesR' hOld
      · -- nodesPart
        intro m tg; rw [hMemV, sim.nodesPart]
        constructor
        · rintro (⟨(⟨rfl, rfl⟩ | ⟨n, hnd, hn, rfl⟩ | hExt), hmi, hmc⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact False.elim (hmc rfl)
          · refine .inr (.inl ⟨n, ?_, (hMemU n tg).mpr (.inl ⟨hn, fun h => hmi (by rw [h]), hnd⟩), (hOld n tg hn).symm⟩)
            have := r.net.lt_nextId_of_mem hn; omega
          · exact .inr (.inr hExt)
          · exact .inr (.inl ⟨r.net.nextId, by omega, (hMemU ..).mpr (.inr (.inl ⟨rfl, rfl⟩)), hNew0.symm⟩)
          · exact .inl ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨n, hnd', hnU, rfl⟩ | hExt)
          · exact .inr (.inr ⟨rfl, rfl⟩)
          · rcases (hMemU n tg).mp hnU with ⟨hn, hni, hnd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hOld n tg hn]
              exact .inl ⟨.inr (.inl ⟨n, hnd, hn, rfl⟩), fun h => hni (φ.injective h),
                fun h => hnd (φ.injective (h.trans sim.φdR.symm))⟩
            · rw [hNew0]; exact .inr (.inl ⟨rfl, rfl⟩)
            · exact False.elim (hnd' rfl)
          · have hno := sim.extDisj m tg hExt
            exact .inl ⟨.inr (.inr hExt), fun h => hno ⟨i, .lapp, live.2.1, h⟩,
              fun h => hno ⟨dR, .nfrcNeg, sim.dRLive, h.trans sim.φdR.symm⟩⟩
      · -- extDisj
        intro m tg hExt
        have hno := sim.extDisj m tg hExt
        have hlt : m < s.net.nextId := s.net.lt_nextId_of_mem ((sim.nodesPart m tg).mpr (.inr (.inr hExt)))
        rintro ⟨n, tg', hnU, rfl⟩
        rcases hNodesR' n tg' hnU with hIn | hFresh
        · exact hno ⟨n, tg', hIn, hOld n tg' hIn⟩
        · omega
      · -- wiresInner
        have hLiveS' : ActiveAt nativeSignature s.net (φ.name i) (φ.name dR) .lapp .app :=
          ⟨fun h => hidR (φ.injective h), hiS, by rw [sim.φdR]; exact sim.cSLive, rfl, rfl, hWireIJ⟩
        have hCon := contract_hasWire_rotate_app sim.wfR sim.wfS live hLiveS' sim.dRPin sim.wiresInner hOld hNew0 hNew1
        intro x y hxy hx0 hy0
        have hRes := hCon x y hxy hx0 hy0
        rw [sim.φdR] at hRes
        exact hRes
      · -- extWires
        intro x y hxy
        obtain ⟨hw, hax, hay⟩ := sim.extWires x y hxy
        have hbx := endBelow_of_hasWire sim.wfS hw
        have hby := endBelow_of_hasWire sim.wfS hw.symm
        have hAwX := endAway_of_ownedBy live.2.1 sim.dRLive hax; rw [sim.φdR] at hAwX
        have hAwY := endAway_of_ownedBy live.2.1 sim.dRLive hay; rw [sim.φdR] at hAwY
        exact ⟨wire_retain hw hAwX hAwY,
          endAway_ownedBy_step hbx hax hNodesR' hOld, endAway_ownedBy_step hby hay hNodesR' hOld⟩
      · -- reqsInner
        intro n tg hnU hfan
        rcases (hMemU n tg).mp hnU with ⟨hn, hni, hnd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hOld n tg hn]
          have h1 : FrontCopyFanHistory.requestAt v (φ.name n) = FrontCopyFanHistory.requestAt s (φ.name n) := by
            unfold FrontCopyFanHistory.requestAt; rw [base_preserved_step stepS sim.baseS, sim.baseS]
            exact request_preserved_step stepS ((sim.nodesPart _ _).mpr (.inr (.inl ⟨n, hnd, hn, rfl⟩)))
              (fun h => hni (φ.injective h)) (fun h => hnd (φ.injective (h.trans sim.φdR.symm)))
          have h2 : FrontCopyFanHistory.requestAt
              ⟨contract nativeSignature r.net i dR .lapp .nfrcNeg rhsRotNfrc,
               frameOf FrontCopyFanHistory.compareRequests r i dR .lapp .nfrcNeg :: r.past⟩ n =
              FrontCopyFanHistory.requestAt r n := by
            unfold FrontCopyFanHistory.requestAt; rw [base_preserved_step stepR sim.baseR, sim.baseR]
            exact request_preserved_step stepR hn hni hnd
          change FrontCopyFanHistory.requestAt v (φ.name n) =
            (FrontCopyFanHistory.requestAt
              ⟨contract nativeSignature r.net i dR .lapp .nfrcNeg rhsRotNfrc,
               frameOf FrontCopyFanHistory.compareRequests r i dR .lapp .nfrcNeg :: r.past⟩ n).map _
          rw [h1, h2]; exact sim.reqsInner n tg hn hfan
        · cases hfan with | inl h => cases h | inr h => cases h
        · cases hfan with | inl h => cases h | inr h => cases h
      · -- reqsExt
        intro m tg hExt hfan
        have hno := sim.extDisj m tg hExt
        have hmS : (m, tg) ∈ s.net.nodes := (sim.nodesPart m tg).mpr (.inr (.inr hExt))
        have hPres : FrontCopyFanHistory.requestAt v m = FrontCopyFanHistory.requestAt s m := by
          unfold FrontCopyFanHistory.requestAt; rw [base_preserved_step stepS sim.baseS, sim.baseS]
          exact request_preserved_step stepS hmS
            (fun h => hno ⟨i, .lapp, live.2.1, h⟩) (fun h => hno ⟨dR, .nfrcNeg, sim.dRLive, h.trans sim.φdR.symm⟩)
        rw [hPres]; exact sim.reqsExt m tg hExt hfan
    · -- Case 1: `j ≠ dR` (exact same rule `rhs` fires on `(φ i, a) × (φ j, b)` inside `s`!)
      have hjS : (φ.name j, b) ∈ s.net.nodes :=
        (sim.nodesPart _ _).mpr (.inr (.inl ⟨j, hjd, live.2.2.1, rfl⟩))
      have liveS : ActiveAt nativeSignature s.net (φ.name i) (φ.name j) a b :=
        ⟨fun h => live.1 (φ.injective h), hiS, hjS, live.2.2.2.1, live.2.2.2.2.1, hWireIJ⟩
      have hCmp : FrontCopyFanHistory.compareRequests s (φ.name i) (φ.name j) =
          FrontCopyFanHistory.compareRequests r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
        by_cases hfan : a = .dupPos ∧ b = .dupNeg
        · left; obtain ⟨rfl, rfl⟩ := hfan
          have hp := sim.reqsInner i .dupPos live.2.1 (.inl rfl)
          have hn := sim.reqsInner j .dupNeg live.2.2.1 (.inr rfl)
          simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hp, hn]
          cases hdp : FrontCopyFanHistory.requestAt r i with
          | none => rfl
          | some dp =>
            cases hdn : FrontCopyFanHistory.requestAt r j with
            | none => rfl
            | some dn => exact H.key_beq trivial trivial
        · exact .inr hfan
      have ruleS : nativeRhs (FrontCopyFanHistory.compareRequests s (φ.name i) (φ.name j)) a b = some rhs := by
        rcases hCmp with hEq | hNonFan
        · rw [hEq]; exact rule
        · have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
            intro b1 b2; cases b1 <;> cases b2 <;>
              first | rfl | exact oracle_irrelevant_off_fans a b hNonFan | exact (oracle_irrelevant_off_fans a b hNonFan).symm
          rw [hIndep _ (FrontCopyFanHistory.compareRequests r i j)]; exact rule
      have hActEq : (frameOf FrontCopyFanHistory.compareRequests s (φ.name i) (φ.name j) a b).action =
          (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := by
        rcases hCmp with hEq | hNonFan
        · simp [frameOf, hEq]
        · simp only [frameOf, actionOf]
          have hbf : (a == .dupPos && b == .dupNeg) = false := by
            cases a <;> cases b <;> first | rfl | exact False.elim (hNonFan ⟨rfl, rfl⟩)
          simp [hbf]
      let stepR := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) live rule
      let stepS := RefFire.fire (oracle := FrontCopyFanHistory.compareRequests) liveS ruleS
      let frS := frameOf FrontCopyFanHistory.compareRequests s (φ.name i) (φ.name j) a b
      let v : RefState := ⟨contract nativeSignature s.net (φ.name i) (φ.name j) a b rhs, frS :: s.past⟩
      have hTyped := nativeRhs_valid a b _ rhs rule
      let φ' := adjustRange φ r.net.nextId s.net.nextId rhs.nodes.length
      have hAdj := adjustRange_spec φ r.net.nextId s.net.nextId rhs.nodes.length
      have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → φ'.name m = φ.name m := fun m tg hm =>
        hAdj.1 m (r.net.lt_nextId_of_mem hm) (hNodesR_lt m tg hm)
      have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → φ'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
        hAdj.2 k (nativeRhs_node_ids_lt rule hm)
      have wfU := contract_wellFormed sim.wfR live hTyped
      have wfV := contract_wellFormed sim.wfS liveS hTyped
      have hNodesR' : ∀ n tg, (n, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes →
          (n, tg) ∈ r.net.nodes ∨ s.net.nextId ≤ φ'.name n := by
        intro n tg hn
        rw [FanExchangeGraph.contract_member] at hn
        rcases hn with ⟨hIn, _, _⟩ | ⟨k, hk, rfl⟩
        · exact .inl hIn
        · rw [hNew k tg hk]; exact .inr (by omega)
      have hAwCS : cS ≠ φ.name i ∧ cS ≠ φ.name j :=
        ⟨fun h => hidR (φ.injective (sim.φdR.trans h).symm), fun h => hjd (φ.injective (sim.φdR.trans h).symm)⟩
      refine ⟨frS, v, φ', cS, stepS, ?_⟩
      simp only [frameOf, hjd, ↓reduceIte]
      refine ⟨wfU, wfV,
        (FanExchangeGraph.contract_member ..).mpr (.inl ⟨sim.dRLive, hidR.symm, fun h => hjd h.symm⟩),
        wire_retain sim.dRPin trivial ⟨hidR.symm, fun h => hjd h.symm⟩,
        (FanExchangeGraph.contract_member ..).mpr (.inl ⟨sim.cSLive, hAwCS.1, hAwCS.2⟩),
        (hOld dR .nfrcNeg sim.dRLive).trans sim.φdR,
        wire_retain sim.cSArg hAwCS (endAway_of_ownedBy live.2.1 live.2.2.1 sim.argExt),
        wire_retain sim.cSOut hAwCS (endAway_of_ownedBy live.2.1 live.2.2.1 sim.outExt),
        endAway_ownedBy_step (endBelow_of_hasWire sim.wfS sim.cSArg.symm) sim.argExt hNodesR' hOld,
        endAway_ownedBy_step (endBelow_of_hasWire sim.wfS sim.cSOut.symm) sim.outExt hNodesR' hOld,
        ?_, ?_,
        contract_hasWire_rename_nonPin sim.wfR sim.wfS live liveS hTyped sim.dRLive sim.dRPin hjd sim.wiresInner hOld hNew,
        ?_,
        base_preserved_step stepR sim.baseR, base_preserved_step stepS sim.baseS, ?_, ?_⟩
      · -- nodesPart
        intro m tg; change (m, tg) ∈ (contract nativeSignature s.net (φ.name i) (φ.name j) a b rhs).nodes ↔ _
        rw [FanExchangeGraph.contract_member, sim.nodesPart]
        constructor
        · rintro (⟨(⟨rfl, rfl⟩ | ⟨n, hnd, hn, rfl⟩ | hExt), hmi, hmj⟩ | ⟨k, hk, rfl⟩)
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨n, hnd, (FanExchangeGraph.contract_member ..).mpr
              (.inl ⟨hn, fun h => hmi (by rw [h]), fun h => hmj (by rw [h])⟩), (hOld n tg hn).symm⟩)
          · exact .inr (.inr hExt)
          · refine .inr (.inl ⟨r.net.nextId + k, ?_, (FanExchangeGraph.contract_member ..).mpr (.inr ⟨k, hk, rfl⟩),
              (hNew k tg hk).symm⟩)
            have := r.net.lt_nextId_of_mem sim.dRLive; omega
        · rintro (⟨rfl, rfl⟩ | ⟨n, hnd, hnU, rfl⟩ | hExt)
          · exact .inl ⟨.inl ⟨rfl, rfl⟩, hAwCS.1, hAwCS.2⟩
          · rw [FanExchangeGraph.contract_member] at hnU
            rcases hnU with ⟨hn, hni, hnj⟩ | ⟨k, hk, rfl⟩
            · rw [hOld n tg hn]
              exact .inl ⟨.inr (.inl ⟨n, hnd, hn, rfl⟩), fun h => hni (φ.injective h), fun h => hnj (φ.injective h)⟩
            · rw [hNew k tg hk]; exact .inr ⟨k, hk, rfl⟩
          · have hno := sim.extDisj m tg hExt
            exact .inl ⟨.inr (.inr hExt), fun h => hno ⟨i, a, live.2.1, h⟩, fun h => hno ⟨j, b, live.2.2.1, h⟩⟩
      · -- extDisj
        intro m tg hExt
        have hno := sim.extDisj m tg hExt
        have hlt : m < s.net.nextId := s.net.lt_nextId_of_mem ((sim.nodesPart m tg).mpr (.inr (.inr hExt)))
        rintro ⟨n, tg', hnU, rfl⟩
        rcases hNodesR' n tg' hnU with hIn | hFresh
        · exact hno ⟨n, tg', hIn, hOld n tg' hIn⟩
        · omega
      · -- extWires
        intro x y hxy
        obtain ⟨hw, hax, hay⟩ := sim.extWires x y hxy
        have hbx := endBelow_of_hasWire sim.wfS hw
        have hby := endBelow_of_hasWire sim.wfS hw.symm
        exact ⟨wire_retain hw (endAway_of_ownedBy live.2.1 live.2.2.1 hax) (endAway_of_ownedBy live.2.1 live.2.2.1 hay),
          endAway_ownedBy_step hbx hax hNodesR' hOld, endAway_ownedBy_step hby hay hNodesR' hOld⟩
      · -- reqsInner
        intro m tg hmU hfan
        rw [FanExchangeGraph.contract_member] at hmU
        rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
        · rw [hOld m tg hmR]
          have hmS : (φ.name m, tg) ∈ s.net.nodes := by
            by_cases hmd : m = dR
            · subst hmd; cases (FanNativeWires.Regular.of_wellFormed sim.wfR).tag_eq hmR sim.dRLive; cases hfan with | inl h => cases h | inr h => cases h
            · exact (sim.nodesPart _ _).mpr (.inr (.inl ⟨m, hmd, hmR, rfl⟩))
          have h1 : FrontCopyFanHistory.requestAt v (φ.name m) = FrontCopyFanHistory.requestAt s (φ.name m) := by
            unfold FrontCopyFanHistory.requestAt; rw [base_preserved_step stepS sim.baseS, sim.baseS]
            exact request_preserved_step stepS hmS (fun h => hmi (φ.injective h)) (fun h => hmj (φ.injective h))
          have h2 : FrontCopyFanHistory.requestAt
              ⟨contract nativeSignature r.net i j a b rhs,
               frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ m =
              FrontCopyFanHistory.requestAt r m := by
            unfold FrontCopyFanHistory.requestAt; rw [base_preserved_step stepR sim.baseR, sim.baseR]
            exact request_preserved_step stepR hmR hmi hmj
          change FrontCopyFanHistory.requestAt v (φ.name m) =
            (FrontCopyFanHistory.requestAt
              ⟨contract nativeSignature r.net i j a b rhs,
               frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ m).map _
          rw [h1, h2]; exact sim.reqsInner m tg hmR hfan
        · rw [hNew k tg hk]
          let uR : RefState := ⟨contract nativeSignature r.net i j a b rhs,
            frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩
          unfold FrontCopyFanHistory.requestAt
          change FrontCopyFanHistory.history _ v.past (s.net.nextId + k) =
            (FrontCopyFanHistory.history
              (fun id => (SourcePlacementRecovery.fork? uR id).bind SourceForkRequests.fromOrigin)
              uR.past (r.net.nextId + k)).map _
          rw [base_preserved_step stepS sim.baseS, base_preserved_step stepR sim.baseR]
          rw [request_born_step stepS k, request_born_step stepR k]
          have hPosS : frS.positiveId = φ.name i := rfl
          have hNegS : frS.negativeId = φ.name j := rfl
          have hPosR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
          have hNegR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
          change _ = _
          rw [show (frS :: s.past) = (frameOf FrontCopyFanHistory.compareRequests s (φ.name i) (φ.name j) a b) :: s.past from rfl] at *
          rw [hPosS, hNegS, hPosR, hNegR, hActEq]
          cases hPair : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.pairing with
          | some b' =>
            cases b' with
            | true => rfl
            | false =>
              have hab : a = .dupPos ∧ b = .dupNeg := by
                change (actionOf a b _).pairing = some false at hPair
                unfold actionOf at hPair; split at hPair
                · rename_i h; simpa [Bool.and_eq_true, beq_iff_eq] using h
                · cases hPair
              obtain ⟨rfl, rfl⟩ := hab
              have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app F A)) s.past (φ.name i) =
                  (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past i).map (mapDescriptor (Branch.fn :: ·)) := by
                simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqsInner i .dupPos live.2.1 (.inl rfl)
              have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app F A)) s.past (φ.name j) =
                  (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past j).map (mapDescriptor (Branch.fn :: ·)) := by
                simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqsInner j .dupNeg live.2.2.1 (.inr rfl)
              rw [hP, hN]
              cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past i with
              | none => rfl
              | some dp =>
                cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past j with
                | none => rfl
                | some dn => simpa using H.map_born (p := dp) (n := dn) trivial trivial k
          | none =>
            by_cases ha : a = .dupPos
            · subst ha
              have hCond : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos b).action.positive = .dupPos := rfl
              have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app F A)) s.past (φ.name i) =
                  (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past i).map (mapDescriptor (Branch.fn :: ·)) := by
                simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqsInner i .dupPos live.2.1 (.inl rfl)
              simp only [hCond, ↓reduceIte, hP]
              cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past i with
              | none => rfl
              | some dp => simp [H.map_asFront (d := dp) trivial]
            · have hCondA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive ≠ .dupPos := ha
              simp only [hCondA, ↓reduceIte]
              by_cases hb : b = .dupNeg
              · subst hb
                have hCondB : (frameOf FrontCopyFanHistory.compareRequests r i j a .dupNeg).action.negative = .dupNeg := rfl
                have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app F A)) s.past (φ.name j) =
                    (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past j).map (mapDescriptor (Branch.fn :: ·)) := by
                  simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqsInner j .dupNeg live.2.2.1 (.inr rfl)
                simp only [hCondB, ↓reduceIte, hN]
                cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP F) r.past j with
                | none => rfl
                | some dn => simp [H.map_asFront (d := dn) trivial]
              · have hCondB : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative ≠ .dupNeg := hb
                simp [hCondB]
      · -- reqsExt
        intro m tg hExt hfan
        have hno := sim.extDisj m tg hExt
        have hmS : (m, tg) ∈ s.net.nodes := (sim.nodesPart m tg).mpr (.inr (.inr hExt))
        have hPres : FrontCopyFanHistory.requestAt v m = FrontCopyFanHistory.requestAt s m := by
          unfold FrontCopyFanHistory.requestAt; rw [base_preserved_step stepS sim.baseS, sim.baseS]
          exact request_preserved_step stepS hmS
            (fun h => hno ⟨i, a, live.2.1, h⟩) (fun h => hno ⟨j, b, live.2.2.1, h⟩)
        rw [hPres]; exact sim.reqsExt m tg hExt hfan

/-- Weak-head demand discipline: along a trace `fs`, the tracked root demand node `d : .nfrcNeg`
    only ever interacts with `.lapp` (rotating down the left spine, never entering under `.lam`). -/
inductive WHNFDiscipline : Nat → List Frame → Nat → Prop where
  | nil (d : Nat) : WHNFDiscipline d [] d
  | step {d d' : Nat} {fr : Frame} {fs : List Frame}
      (hOk : fr.negativeId = d → fr.action.positive = .lapp)
      (rest : WHNFDiscipline (if fr.negativeId = d then fr.before.nextId + 1 else d) fs d') :
      WHNFDiscipline d (fr :: fs) d'

private theorem ConsumerSim.trace {F A : Term}
    {extNode : Nat → Tag → Prop} {extWire0 : Endpoint → Endpoint → Prop}
    {extReq0 : Nat → Option ResidualRequests.Descriptor}
    {argRoot outDemand : Endpoint}
    {r s u : RefState} {φ : Names} {dR dR' cS : Nat} {fs : List Frame}
    (sim : ConsumerSim F A extNode extWire0 extReq0 argRoot outDemand r s φ dR cS)
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r u)
    (hDisc : WHNFDiscipline dR fs dR') :
    ∃ gs v φ' cS',
      Trace (RefFire FrontCopyFanHistory.compareRequests) gs s v ∧
      ConsumerSim F A extNode extWire0 extReq0 argRoot outDemand u v φ' dR' cS' := by
  induction tr generalizing s φ dR cS with
  | nil =>
    cases hDisc
    exact ⟨[], s, φ, cS, .nil, sim⟩
  | cons edge rest ih =>
    cases hDisc with
    | step hOk hRest =>
      cases edge with
      | fire live rule =>
        obtain ⟨frS, v, φ₁, cS₁, stepS, sim₁⟩ := sim.step (RefFire.fire live rule) hOk
        obtain ⟨gs, w, φ₂, cS₂, trS, sim₂⟩ := ih sim₁ hRest
        exact ⟨frS :: gs, w, φ₂, cS₂, .cons stepS trS, sim₂⟩

/-- **Weak-Head Normal Form Trace (`WHNFTrace F B`)**:
    `F` reduces under `FrontCopyFanHistory.compareRequests` (obeying `WHNFDiscipline`) to a state
    `CompareSimDesc`-isomorphic (under an injective address map `τ`) to `refInit allLAPP (.lam B)`! -/
structure WHNFTrace (F B : Term) : Prop where
  closedF : F.Closed
  scopedB : B.Scoped 1
  reduces : F.Reduces (.lam B)
  witness : ∃ (τ : Source.Addr → Source.Addr) (fsF : List Frame) (stF : RefState) (dF : Nat) (ψ : Names),
    Function.Injective τ ∧
    Trace (RefFire FrontCopyFanHistory.compareRequests) fsF (refInit allLAPP F) stF ∧
    WHNFDiscipline 0 fsF dF ∧
    ψ.name 0 = dF ∧
    CompareSimDesc (.lam B) F (fun _ => True) (mapDescriptor τ) (refInit allLAPP (.lam B)) stF ψ

/-- Reflexivity: any closed abstraction `λx. B` is already in WHNF in 0 steps! -/
theorem whnfTrace_refl {B : Term} (hB : B.Scoped 1) : WHNFTrace (.lam B) B := by
  let idNames : Names := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  have hRenId : ∀ e, renameEndpoint id e = e := fun e => by cases e <;> rfl
  have hMapH : ∀ o, mapHistory id o = o := fun o => by
    induction o with
    | source _ => rfl
    | copy _ _ _ ih1 ih2 => simp only [mapHistory, ih1, ih2, List.map_id]
  refine ⟨hB, hB, .refl _, id, [], refInit allLAPP (.lam B), 0, idNames, fun _ _ h => h, .nil, .nil 0, rfl, ?_⟩
  have wf := compileRoot_wellFormed allLAPP (.lam B) hB
  have hBase := base_of_steps (t := .lam B) (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hB (k := 0) .nil
  refine ⟨wf, wf, fun _ _ => Iff.rfl, fun x y hxy => by simpa only [idNames, hRenId] using hxy,
    hBase, hBase, fun _ _ _ _ _ _ => trivial, fun m _ _ _ => ?_⟩
  change FrontCopyFanHistory.requestAt (refInit allLAPP (.lam B)) m = _
  cases FrontCopyFanHistory.requestAt (refInit allLAPP (.lam B)) m with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.some.injEq]
    cases d with | mk b o f =>
      cases b; simp only [mapDescriptor, mapRequest, hMapH, id_eq, List.map_id]

/-- **Core Application-Head Composition Trace Lift (`app_head_compose_trace_lift`)**:
    for ANY `F →_{whnf}^* λx. B` (`WHNFTrace F B`) and ANY closed `A` (even with arbitrary `COMM`s or `Ω`!),
    EVERY `FrontCopyFanHistory.compareRequests` trace starting from `FrozenHeadBeta.rotated B A`
    lifts directly to `refInit allLAPP (.app F A)` with identical `graphOf`! -/
theorem app_head_compose_trace_lift {F B A : Term} (hF : WHNFTrace F B) (hA : A.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (FrozenHeadBeta.rotated B A) z) :
    ∃ fs' z',
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit allLAPP (.app F A)) z' ∧
      graphOf z'.net = graphOf z.net := by
  obtain ⟨τ, fsF, stF, dF, ψ, hτ, trF, hDisc, hψ0, hSimTarget⟩ := hF.witness
  have cFA : (Term.app F A).Closed := ⟨hF.closedF, hA⟩
  have cBA : (Term.app (.lam B) A).Closed := ⟨hF.scopedB, hA⟩
  -- Step 1: Rotate outer `(1, .lapp) × (0, .nfrcNeg)` on `refInit allLAPP (.app F A)`!
  let appPrefix : Builder := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
  let fOut := emit allLAPP [.fn] (.port 1 2) appPrefix F
  let fullFA := emit allLAPP [.arg] (.port 1 1) fOut.1 A
  let fSingle := (emit allLAPP [] (.port 0 0) rootBuilder F).1
  let aSingle := (emit allLAPP [] (.port 0 0) rootBuilder A).1
  have hRootInv : BuilderBelow rootBuilder := by intro z hz; simp [rootBuilder] at hz; subst hz; decide
  have hAppPrefInv : BuilderBelow appPrefix := by
    intro z hz; simp [appPrefix, rootBuilder, Builder.cell, Builder.link] at hz; rcases hz with rfl | rfl <;> decide
  have hFBnds := emit_bounds allLAPP [.fn] (.port 1 2) appPrefix F hAppPrefInv
  have hF0Bnds := emit_bounds allLAPP [] (.port 0 0) rootBuilder F hRootInv
  have hA0Bnds := emit_bounds allLAPP [] (.port 0 0) rootBuilder A hRootInv
  have hExtF := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2) appPrefix F
  have hExtA := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) fOut.1 A
  have wfFA0 := compileRoot_wellFormed allLAPP (.app F A) cFA
  have wfF0 := compileRoot_wellFormed allLAPP F hF.closedF
  have wfA0 := compileRoot_wellFormed allLAPP A hA
  have hInitFANodes : (refInit allLAPP (.app F A)).net.nodes = fullFA.1.nodes.reverse := rfl
  have hInitFAWires : (refInit allLAPP (.app F A)).net.wires = fullFA.1.wires.reverse := rfl
  have hF0NextGe : 1 ≤ fSingle.next := hF0Bnds.2.1
  have hFNextGe : 2 ≤ fOut.1.next := hFBnds.2.1
  -- Relocate `F` (`m ≥ 1 ↦ m + 1`) and `A` (`m ≥ 1 ↦ m + deltaAFA`) into `refInit allLAPP (.app F A)`!
  let epF : Endpoint → Endpoint := fun
    | .pin k => .pin k
    | .port 0 _ => .port 1 2
    | .port k s => .port (k + 1) s
  have renF : Relocation rootBuilder appPrefix (· + 1) epF :=
    ⟨fun k => by change 1 + k + 1 = 2 + k; omega,
     fun k s => by change epF (.port (1 + k) s) = .port (2 + k) s; simp [epF]; omega⟩
  have hEmitF := Compiler.IdentityOperandEmission.emit_relocate renF (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.fn]) (fun _ => rfl) F (.port 0 0)
  obtain ⟨kF, nsF, wsF, hnxF, hnyF, hxnF, hynF, hxwF, hywF, hidsF, hendsF⟩ := hEmitF.1
  let deltaAFA := fOut.1.next - 1
  have hDeltaAFA : deltaAFA = fOut.1.next - 1 := rfl
  let epAFA : Endpoint → Endpoint := fun
    | .pin k => .pin k
    | .port 0 _ => .port 1 1
    | .port k s => .port (k + deltaAFA) s
  have renAFA : Relocation rootBuilder fOut.1 (· + deltaAFA) epAFA :=
    ⟨fun k => by change 1 + k + deltaAFA = fOut.1.next + k; omega,
     fun k s => by change epAFA (.port (1 + k) s) = .port (fOut.1.next + k) s; simp [epAFA]; omega⟩
  have hEmitAFA := Compiler.IdentityOperandEmission.emit_relocate renAFA (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) A (.port 0 0)
  obtain ⟨kA, nsA, wsA, hnxA, hnyA, hxnA, hynA, hxwA, hywA, hidsA, hendsA⟩ := hEmitAFA.1
  -- Rotate `(1, .lapp) × (0, .nfrcNeg)` on `refInit allLAPP (.app F A)`!
  have hMem1 : (1, Tag.lapp) ∈ (refInit allLAPP (.app F A)).net.nodes :=
    List.mem_reverse.mpr (hExtA.nodes (hExtF.nodes (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link])))
  have hMem0 : (0, Tag.nfrcNeg) ∈ (refInit allLAPP (.app F A)).net.nodes :=
    List.mem_reverse.mpr (hExtA.nodes (hExtF.nodes (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link])))
  have hW01 : (refInit allLAPP (.app F A)).net.HasWire (.port 1 0) (.port 0 0) :=
    .inr (List.mem_reverse.mpr (hExtA.wires (hExtF.wires (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link]))))
  have hLiveRot : ActiveAt nativeSignature (refInit allLAPP (.app F A)).net 1 0 .lapp .nfrcNeg :=
    ⟨by omega, hMem1, hMem0, rfl, rfl, hW01⟩
  have hRuleRot : nativeRhs (FrontCopyFanHistory.compareRequests (refInit allLAPP (.app F A)) 1 0) .lapp .nfrcNeg = some rhsRotNfrc :=
    nativeRhs_lapp_nfrcNeg _
  have hTypedRot := nativeRhs_valid .lapp .nfrcNeg false rhsRotNfrc (nativeRhs_lapp_nfrcNeg false)
  let evRot := frameOf FrontCopyFanHistory.compareRequests (refInit allLAPP (.app F A)) 1 0 .lapp .nfrcNeg
  let rotFA : RefState := ⟨contract nativeSignature (refInit allLAPP (.app F A)).net 1 0 .lapp .nfrcNeg rhsRotNfrc, [evRot]⟩
  have hStepRot : RefFire FrontCopyFanHistory.compareRequests (refInit allLAPP (.app F A)) evRot rotFA :=
    RefFire.fire hLiveRot hRuleRot
  have wfRotFA := hStepRot.wellFormed wfFA0
  let baseFA := (refInit allLAPP (.app F A)).net.nextId
  have hF0Nodes : (compileRoot allLAPP F).nodes = fSingle.nodes.reverse := rfl
  have hF0Wires : (compileRoot allLAPP F).wires = fSingle.wires.reverse := rfl
  have hA0Nodes : (compileRoot allLAPP A).nodes = aSingle.nodes.reverse := rfl
  have hA0Wires : (compileRoot allLAPP A).wires = aSingle.wires.reverse := rfl
  have hAppNext : appPrefix.next = 2 := rfl
  have hFltBase : fOut.1.next ≤ baseFA := by
    by_cases h2 : fOut.1.next = 2
    · have h1 := (refInit allLAPP (.app F A)).net.lt_nextId_of_mem hMem1; omega
    · have hge2 : 2 ≤ fOut.1.next := hFNextGe
      have hSubLt : fOut.1.next - 1 < (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.next := by
        change fOut.1.next - 1 < fOut.1.next; omega
      obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [.fn] (.port 1 2) appPrefix F (fOut.1.next - 1)
        (by rw [hAppNext]; omega) hSubLt
      have hlt : fOut.1.next - 1 < baseFA :=
        (refInit allLAPP (.app F A)).net.lt_nextId_of_mem (List.mem_reverse.mpr (hExtA.nodes htg))
      omega
  have hAltBase : ∀ k, 1 ≤ k → k < aSingle.next → k + deltaAFA < baseFA := by
    intro k hk1 hklt
    obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [] (.port 0 0) rootBuilder A k hk1 hklt
    have hkNs : (k, tg) ∈ nsA := by
      rw [hxnA, List.mem_append] at htg
      exact htg.resolve_right (by intro h; simp [rootBuilder] at h; omega)
    have hInI : (k + deltaAFA, tg) ∈ (refInit allLAPP (.app F A)).net.nodes := by
      rw [hInitFANodes, List.mem_reverse]
      change (k + deltaAFA, tg) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.nodes
      rw [hynA, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, tg), hkNs, rfl⟩)
    exact (refInit allLAPP (.app F A)).net.lt_nextId_of_mem hInI
  have hRotFANodes : ∀ m tg, (m, tg) ∈ rotFA.net.nodes ↔
      ((m, tg) ∈ (refInit allLAPP (.app F A)).net.nodes ∧ m ≠ 1 ∧ m ≠ 0) ∨
      (m = baseFA ∧ tg = .app) ∨ (m = baseFA + 1 ∧ tg = .nfrcNeg) := by
    intro m tg; change (m, tg) ∈ (contract nativeSignature (refInit allLAPP (.app F A)).net 1 0 .lapp .nfrcNeg rhsRotNfrc).nodes ↔ _
    rw [FanExchangeGraph.contract_member]
    change (_ ∨ ∃ k, (k, tg) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ m = baseFA + k) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨k, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl h
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
  -- For ANY closed term `A`, `(.port 0 0)` is wired to `argPartner = .port 1 0` in `compileRoot allLAPP A`!
  have hBindWires : ∀ (s : Builder) (root : Endpoint) (sinks : List Endpoint) (w : Wire),
      w ∈ s.wires → w ∈ (bindTree s root sinks).wires := by
    have go : ∀ (fuel : Nat) (s : Builder) (root : Endpoint) (sinks : List Endpoint) (h : sinks.length ≤ fuel) (w : Wire),
        w ∈ s.wires → w ∈ (bindTreeAux fuel s root sinks h).wires := by
      intro fuel; induction fuel with
      | zero =>
        intro s root sinks h w hw
        cases sinks with
        | nil => simp [bindTreeAux, Builder.cell, Builder.link, hw]
        | cons _ _ => simp at h
      | succ f ih =>
        intro s root sinks h w hw
        cases sinks with
        | nil => simp [bindTreeAux, Builder.cell, Builder.link, hw]
        | cons a rest =>
          cases rest with
          | nil => simp [bindTreeAux, Builder.link, hw]
          | cons b ys =>
            simp only [bindTreeAux]
            exact ih _ _ _ _ w (ih _ _ _ _ w (by simp [Builder.cell, Builder.link, hw]))
    intro s root sinks w hw; exact go sinks.length s root sinks (Nat.le_refl _) w hw
  have hArgPartW : (compileRoot allLAPP A).HasWire (.port 0 0) (.port 1 0) := by
    refine .inl (List.mem_reverse.mpr ?_)
    change (.port 0 0, .port 1 0) ∈ (emit allLAPP [] (.port 0 0) rootBuilder A).1.wires
    cases A with
    | var j => exact False.elim (Nat.not_lt_zero j hA)
    | lam body =>
      simp only [emit]
      apply hBindWires
      exact (Compiler.CompiledForks.emit_extends allLAPP [.body] (.port 1 2)
        ((rootBuilder.cell .lam).link (.port 0 0) (.port 1 0)) body).wires
        (by simp [rootBuilder, Builder.cell, Builder.link])
    | app f' a' =>
      simp only [emit, allLAPP, Bool.false_eq_true, ↓reduceIte]
      apply (Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) _ a').wires
      exact (Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) f').wires
        (by simp [rootBuilder, Builder.cell, Builder.link])
  let argPartner : Endpoint := .port 1 0
  have hArgPartInWsA : (.port 0 0, argPartner) ∈ wsA ∨ (argPartner, .port 0 0) ∈ wsA := by
    rcases hArgPartW with h | h
    · have hm : (.port 0 0, argPartner) ∈ aSingle.wires := List.mem_reverse.mp h
      rw [hxwA, List.mem_append] at hm
      exact .inl (hm.resolve_right (by intro h'; simp [rootBuilder] at h'))
    · have hm : (argPartner, .port 0 0) ∈ aSingle.wires := List.mem_reverse.mp h
      rw [hxwA, List.mem_append] at hm
      exact .inr (hm.resolve_right (by intro h'; simp [rootBuilder] at h'))
  have hArgPartFrag : ∃ m s, argPartner = .port m s ∧ 1 ≤ m ∧ m < aSingle.next := by
    have hE : InFragment (.port 0 0) 1 aSingle.next argPartner :=
      hArgPartInWsA.elim (fun h => (hendsA _ h).2) (fun h => (hendsA _ h).1)
    rcases hE with h0 | hP
    · exact False.elim (no_loop (ends_unique wfA0) (h0 ▸ hArgPartW))
    · exact hP
  obtain ⟨mAP, sAP, hAPEq, hmAP1, hmAPLt⟩ := hArgPartFrag
  let argRootFA : Endpoint := .port (mAP + deltaAFA) sAP
  have hEpAP : epAFA argPartner = argRootFA := by
    rw [hAPEq]; cases mAP with | zero => omega | succ m' => rfl
  have hFAInitArgW : (refInit allLAPP (.app F A)).net.HasWire (.port 1 1) argRootFA := by
    rcases hArgPartInWsA with h | h
    · refine .inl ?_; rw [hInitFAWires, List.mem_reverse]
      change (.port 1 1, argRootFA) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.wires
      rw [hywA, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(.port 0 0, argPartner), h, by simp only [mapWire, hEpAP]; rfl⟩)
    · refine .inr ?_; rw [hInitFAWires, List.mem_reverse]
      change (argRootFA, .port 1 1) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.wires
      rw [hywA, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(argPartner, .port 0 0), h, by simp only [mapWire, hEpAP]; rfl⟩)
  -- Construct `φ₀ : Names` mapping `0 ↦ baseFA`, `m ≥ 1 ↦ m + 1` on `(compileRoot allLAPP F).nodes`!
  let xsF := (compileRoot allLAPP F).nodes.map Prod.fst
  let dstF0 : Nat → Nat := fun m => if m = 0 then baseFA else m + 1
  have hXsFNd : xsF.Nodup := ReachableNodeIds.of_wellFormed wfF0
  have hDstF0Inj : ∀ m₁ ∈ xsF, ∀ m₂ ∈ xsF, dstF0 m₁ = dstF0 m₂ → m₁ = m₂ := by
    intro m1 h1 m2 h2 hEq
    obtain ⟨⟨m1', t1⟩, hm1, hEq1⟩ := List.mem_map.mp h1; subst hEq1
    obtain ⟨⟨m2', t2⟩, hm2, hEq2⟩ := List.mem_map.mp h2; subst hEq2
    have hlt1 := hF0Bnds.1 _ (List.mem_reverse.mp hm1); change m1' < fSingle.next at hlt1
    have hlt2 := hF0Bnds.1 _ (List.mem_reverse.mp hm2); change m2' < fSingle.next at hlt2
    have hOutEq : fOut.1.next = fSingle.next + 1 := by
      change (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.next = (emit allLAPP [] (.port 0 0) rootBuilder F).1.next + 1
      rw [hnxF, hnyF]; change 2 + kF = 1 + kF + 1; omega
    by_cases z1 : m1' = 0 <;> by_cases z2 : m2' = 0
    · exact z1.trans z2.symm
    · subst z1; simp [dstF0, z2] at hEq; omega
    · subst z2; simp [dstF0, z1] at hEq; omega
    · simp [dstF0, z1, z2] at hEq; omega
  have hDstFNd : (xsF.map dstF0).Nodup := by
    have go : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, dstF0 a = dstF0 b → a = b) → (l.map dstF0).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact .nil
      | cons x l ih =>
        intro hnd hinj; obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        intro hm; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
        exact hx ((hinj y (.tail _ hy) x (.head _) hEq) ▸ hy)
    exact go xsF hXsFNd hDstF0Inj
  obtain ⟨φ₀, hφ₀⟩ := ResidualAllocation.extend_names xsF id dstF0 (by simpa using hXsFNd) hDstFNd
  have hφ₀At : ∀ m tg, (m, tg) ∈ (compileRoot allLAPP F).nodes → φ₀.name m = dstF0 m := fun m tg hm =>
    hφ₀ m (List.mem_map.mpr ⟨(m, tg), hm, rfl⟩)
  have hF0Mem0 : (0, Tag.nfrcNeg) ∈ (compileRoot allLAPP F).nodes :=
    List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder F).nodes (by simp [rootBuilder]))
  have hφ₀0 : φ₀.name 0 = baseFA := hφ₀At 0 .nfrcNeg hF0Mem0
  have hOutEq : fOut.1.next = fSingle.next + 1 := by
    change (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.next = (emit allLAPP [] (.port 0 0) rootBuilder F).1.next + 1
    rw [hnxF, hnyF]; change 2 + kF = 1 + kF + 1; omega
  -- Define exterior predicate for `ConsumerSim`: `baseFA + 1` plus relocated `A`!
  let extNode : Nat → Tag → Prop := fun m tg =>
    (m = baseFA + 1 ∧ tg = .nfrcNeg) ∨ (∃ k, 1 ≤ k ∧ (k, tg) ∈ aSingle.nodes ∧ m = k + deltaAFA)
  let extWire0 : Endpoint → Endpoint → Prop := fun x y =>
    (x = .pin 0 ∧ y = .port (baseFA + 1) 1) ∨
    (∃ u v, (u, v) ∈ wsA ∧ u ≠ .port 0 0 ∧ v ≠ .port 0 0 ∧ x = epAFA u ∧ y = epAFA v)
  let extReq0 : Nat → Option ResidualRequests.Descriptor := FrontCopyFanHistory.requestAt rotFA
  have hOwned0 : ∀ m, ownedBy (refInit allLAPP F) φ₀ m → m = baseFA ∨ (2 ≤ m ∧ m < fOut.1.next) := by
    rintro m ⟨n, tg, hn, rfl⟩
    rw [hφ₀At n tg hn]
    by_cases zn : n = 0
    · subst zn; exact .inl rfl
    · simp only [dstF0, zn, ↓reduceIte]
      have hlt := hF0Bnds.1 _ (List.mem_reverse.mp hn); change n < fSingle.next at hlt
      exact .inr ⟨by omega, by omega⟩
  -- Build initial `ConsumerSim F A ... (refInit allLAPP F) rotFA φ₀ 0 baseFA argRootFA (.port (baseFA + 1) 0)`!
  have hSim0 : ConsumerSim F A extNode extWire0 extReq0 argRootFA (.port (baseFA + 1) 0)
      (refInit allLAPP F) rotFA φ₀ 0 baseFA := by
    have hBaseFA0 := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cFA (k := 0) .nil
    have hBaseRot := base_preserved_step hStepRot hBaseFA0
    have hBaseF0 := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hF.closedF (k := 0) .nil
    have hAPBound : mAP + deltaAFA < baseFA := hAltBase mAP hmAP1 hmAPLt
    refine ⟨wfF0, wfRotFA, hF0Mem0,
      .inl (List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder F).wires (by simp [rootBuilder]))),
      (hRotFANodes ..).mpr (.inr (.inl ⟨rfl, rfl⟩)), hφ₀0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hBaseF0, hBaseRot, ?_, fun _ _ _ _ => rfl⟩
    · -- cSArg: `(.port baseFA 1, argRootFA)`
      exact (wire_plug wfFA0 hLiveRot hTypedRot hFAInitArgW.symm
        (oldEnd_outer_of_away (show argRootFA.away 1 0 from ⟨by omega, by omega⟩))
        (by simp [oldEnd]) (k := 0) (n := 0) (s := 1) (by decide)
        (by intro h; have := (Endpoint.port.inj h).1; change mAP + deltaAFA = baseFA at this; omega)).symm
    · -- cSOut: `(.port baseFA 2, .port (baseFA + 1) 0)`
      exact (wire_fresh (n₁ := 1) (s₁ := 0) (n₂ := 0) (s₂ := 2) wfFA0 hLiveRot hTypedRot (by decide) (.inl (by omega))).symm
    · -- argExt
      intro hOwn; rcases hOwned0 _ hOwn with hEq | ⟨_, hlt⟩ <;> omega
    · -- outExt
      intro hOwn; rcases hOwned0 _ hOwn with hEq | ⟨_, hlt⟩ <;> omega
    · -- nodesPart
      intro m tg; rw [hRotFANodes]; constructor
      · rintro (⟨hmI, hm1, hm0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [hInitFANodes, List.mem_reverse] at hmI
          change (m, tg) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.nodes at hmI
          rw [hynA, List.mem_append] at hmI
          rcases hmI with hA' | hF'
          · obtain ⟨⟨k, tg'⟩, hkNs, hEq⟩ := List.mem_map.mp hA'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have hkb := hidsA (k, tg') hkNs
            have hkMem : (k, tg') ∈ aSingle.nodes := by rw [hxnA, List.mem_append]; exact .inl hkNs
            exact .inr (.inr (.inr ⟨k, hkb.1, hkMem, rfl⟩))
          · change (m, tg) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.nodes at hF'
            rw [hynF, List.mem_append] at hF'
            rcases hF' with hFnew | hPref
            · obtain ⟨⟨n, tg'⟩, hnNs, hEq⟩ := List.mem_map.mp hFnew
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
              have hnb := hidsF (n, tg') hnNs
              have hnMem : (n, tg') ∈ (compileRoot allLAPP F).nodes := by
                rw [hF0Nodes, List.mem_reverse]
                change (n, tg') ∈ (emit allLAPP [] (.port 0 0) rootBuilder F).1.nodes
                rw [hxnF, List.mem_append]; exact .inl hnNs
              have hn1 : 1 ≤ n := hnb.1
              refine .inr (.inl ⟨n, by omega, hnMem, ?_⟩)
              rw [hφ₀At n tg' hnMem]; simp [dstF0, show n ≠ 0 by omega]
            · simp [appPrefix, rootBuilder, Builder.cell, Builder.link] at hPref
              rcases hPref with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · rintro (⟨rfl, rfl⟩ | ⟨n, hn0, hnF, rfl⟩ | (⟨rfl, rfl⟩ | ⟨k, hk1, hkA, rfl⟩))
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · rw [hφ₀At n tg hnF]; simp only [dstF0, hn0, ↓reduceIte]
          have hnNs : (n, tg) ∈ nsF := by
            have hm : (n, tg) ∈ (emit allLAPP [] (.port 0 0) rootBuilder F).1.nodes := List.mem_reverse.mp hnF
            rw [hxnF, List.mem_append] at hm
            exact hm.resolve_right (by intro h; simp [rootBuilder] at h; omega)
          have hInF : (n + 1, tg) ∈ fOut.1.nodes := by
            change (n + 1, tg) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.nodes
            rw [hynF, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(n, tg), hnNs, rfl⟩)
          exact .inl ⟨List.mem_reverse.mpr (hExtA.nodes hInF), by omega, by omega⟩
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · have hkNs : (k, tg) ∈ nsA := by
            rw [hxnA, List.mem_append] at hkA
            exact hkA.resolve_right (by intro h; simp [rootBuilder] at h; omega)
          have hInI : (k + deltaAFA, tg) ∈ (refInit allLAPP (.app F A)).net.nodes := by
            rw [hInitFANodes, List.mem_reverse]
            change (k + deltaAFA, tg) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.nodes
            rw [hynA, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, tg), hkNs, rfl⟩)
          exact .inl ⟨hInI, by omega, by omega⟩
    · -- extDisj
      rintro m tg (⟨rfl, rfl⟩ | ⟨k, hk1, hkA, rfl⟩)
      · intro hOwn; rcases hOwned0 _ hOwn with hEq | ⟨_, hlt⟩ <;> omega
      · have hlt := hA0Bnds.1 _ hkA; change k < aSingle.next at hlt
        have hkb := hAltBase k hk1 hlt
        intro hOwn; rcases hOwned0 _ hOwn with hEq | ⟨_, hlt'⟩ <;> omega
    · -- wiresInner
      intro x y hxy hx0 hy0
      have hMemWsF : (x, y) ∈ wsF ∨ (y, x) ∈ wsF := by
        rcases hxy with h | h
        · have hm : (x, y) ∈ (emit allLAPP [] (.port 0 0) rootBuilder F).1.wires := List.mem_reverse.mp h
          rw [hxwF, List.mem_append] at hm
          exact .inl (hm.resolve_right (by intro h'; simp [rootBuilder] at h'; exact hx0 h'.1))
        · have hm : (y, x) ∈ (emit allLAPP [] (.port 0 0) rootBuilder F).1.wires := List.mem_reverse.mp h
          rw [hxwF, List.mem_append] at hm
          exact .inr (hm.resolve_right (by intro h'; simp [rootBuilder] at h'; exact hy0 h'.1))
      have hFragX : InFragment (.port 0 0) 1 fSingle.next x :=
        hMemWsF.elim (fun h => (hendsF _ h).1) (fun h => (hendsF _ h).2)
      have hFragY : InFragment (.port 0 0) 1 fSingle.next y :=
        hMemWsF.elim (fun h => (hendsF _ h).2) (fun h => (hendsF _ h).1)
      have hWInit : (refInit allLAPP (.app F A)).net.HasWire (epF x) (epF y) := by
        rcases hMemWsF with h | h
        · refine .inl (List.mem_reverse.mpr (hExtA.wires ?_))
          change (epF x, epF y) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.wires
          rw [hywF, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(x, y), h, rfl⟩)
        · refine .inr (List.mem_reverse.mpr (hExtA.wires ?_))
          change (epF y, epF x) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.wires
          rw [hywF, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(y, x), h, rfl⟩)
      have hRenF : ∀ e, InFragment (.port 0 0) 1 fSingle.next e → e ∈ FanNativeWires.ends (compileRoot allLAPP F).wires →
          e ≠ .port 0 0 → renameEndpoint φ₀.name e = epF e ∧ (epF e).away 1 0 := by
        intro e hFr he hne0
        rcases hFr with rfl | ⟨m, s, rfl, hm1, _⟩
        · exact False.elim (hne0 rfl)
        · obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfF0).declared he
          cases m with
          | zero => omega
          | succ m' =>
            simp only [renameEndpoint, hφ₀At (m' + 1) tg hm, dstF0, Nat.succ_ne_zero, ↓reduceIte, epF]
            exact ⟨trivial, ⟨by omega, by omega⟩⟩
      by_cases hx00 : x = .port 0 0
      · subst hx00
        have hyne : y ≠ .port 0 0 := fun h => no_loop (ends_unique wfF0) (h ▸ hxy)
        obtain ⟨hRy, hAwY⟩ := hRenF y hFragY (end_of_hasWire hxy.symm) hyne
        rw [hRy]; simp only [renameEndpoint, hφ₀0]
        exact (wire_plug wfFA0 hLiveRot hTypedRot hWInit.symm (oldEnd_outer_of_away hAwY)
          (by change oldEnd 1 0 2 (.port 1 2) = some (.socket 1); simp [oldEnd]) (k := 1) (n := 0) (s := 0) (by decide)
          (by rcases hFragY with rfl | ⟨m, s, rfl, hm1, hmlt⟩
              · exact False.elim (hyne rfl)
              · cases m with | zero => omega | succ m' =>
                  simp only [epF]; intro h; have hEqN := (Endpoint.port.inj h).1
                  change m' + 1 + 1 = baseFA + 0 at hEqN; omega)).symm
      · by_cases hy00 : y = .port 0 0
        · subst hy00
          obtain ⟨hRx, hAwX⟩ := hRenF x hFragX (end_of_hasWire hxy) hx00
          rw [hRx]; simp only [renameEndpoint, hφ₀0]
          exact wire_plug wfFA0 hLiveRot hTypedRot hWInit (oldEnd_outer_of_away hAwX)
            (by change oldEnd 1 0 2 (.port 1 2) = some (.socket 1); simp [oldEnd]) (k := 1) (n := 0) (s := 0) (by decide)
            (by rcases hFragX with rfl | ⟨m, s, rfl, hm1, hmlt⟩
                · exact False.elim (hx00 rfl)
                · cases m with | zero => omega | succ m' =>
                    simp only [epF]; intro h; have hEqN := (Endpoint.port.inj h).1
                    change m' + 1 + 1 = baseFA + 0 at hEqN; omega)
        · obtain ⟨hRx, hAwX⟩ := hRenF x hFragX (end_of_hasWire hxy) hx00
          obtain ⟨hRy, hAwY⟩ := hRenF y hFragY (end_of_hasWire hxy.symm) hy00
          rw [hRx, hRy]; exact wire_retain hWInit hAwX hAwY
    · -- extWires
      rintro x y (⟨rfl, rfl⟩ | ⟨u, v, huv, hu0, hv0, rfl, rfl⟩)
      · have hPin0 : (refInit allLAPP (.app F A)).net.HasWire (.pin 0) (.port 0 1) :=
          .inl (List.mem_reverse.mpr (hExtA.wires (hExtF.wires (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link]))))
        refine ⟨wire_plug wfFA0 hLiveRot hTypedRot hPin0 (by simp [oldEnd]) (oldEnd_neg_socket (by omega))
          (k := 2) (n := 1) (s := 1) (by decide) (by intro h; cases h),
          trivial, fun hOwn => by rcases hOwned0 _ hOwn with hEq | ⟨_, hlt⟩ <;> omega⟩
      · have hEu := (hendsA (u, v) huv).1
        have hEv := (hendsA (u, v) huv).2
        rcases hEu with rfl | ⟨mu, su, rfl, hmu1, hmult⟩; · exact False.elim (hu0 rfl)
        rcases hEv with rfl | ⟨mv, sv, rfl, hmv1, hmvlt⟩; · exact False.elim (hv0 rfl)
        have hWInit : (refInit allLAPP (.app F A)).net.HasWire (epAFA (.port mu su)) (epAFA (.port mv sv)) := by
          refine .inl ?_; rw [hInitFAWires, List.mem_reverse]
          change (epAFA (.port mu su), epAFA (.port mv sv)) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.wires
          rw [hywA, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(.port mu su, .port mv sv), huv, rfl⟩)
        cases mu with
        | zero => change 1 ≤ 0 at hmu1; omega
        | succ mu' =>
          cases mv with
          | zero => change 1 ≤ 0 at hmv1; omega
          | succ mv' =>
            have hbu := hAltBase (mu' + 1) hmu1 hmult
            have hbv := hAltBase (mv' + 1) hmv1 hmvlt
            have hDGe : 1 ≤ deltaAFA := by omega
            refine ⟨wire_retain hWInit (show (Endpoint.port (mu' + 1 + deltaAFA) su).away 1 0 from ⟨by omega, by omega⟩)
              (show (Endpoint.port (mv' + 1 + deltaAFA) sv).away 1 0 from ⟨by omega, by omega⟩),
              fun hOwn => by rcases hOwned0 _ hOwn with hEq | ⟨_, hlt⟩ <;> omega,
              fun hOwn => by rcases hOwned0 _ hOwn with hEq | ⟨_, hlt⟩ <;> omega⟩
    · -- reqsInner
      intro n tg hn hfan
      rcases hfan with rfl | rfl
      · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP F n hn)
      · have hn0 : n ≠ 0 := by rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wfF0).tag_eq hn hF0Mem0
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hφn : φ₀.name n = n + 1 := by rw [hφ₀At n .dupNeg hn]; simp [dstF0, hn0]
        have hnNs : (n, Tag.dupNeg) ∈ nsF := by
          have hm : (n, Tag.dupNeg) ∈ (emit allLAPP [] (.port 0 0) rootBuilder F).1.nodes := List.mem_reverse.mp hn
          rw [hxnF, List.mem_append] at hm
          exact hm.resolve_right (by intro h; simp [rootBuilder] at h)
        have hInF : (n + 1, Tag.dupNeg) ∈ fOut.1.nodes := by
          change (n + 1, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix F).1.nodes
          rw [hynF, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(n, .dupNeg), hnNs, rfl⟩)
        have hInInit : (n + 1, Tag.dupNeg) ∈ (refInit allLAPP (.app F A)).net.nodes :=
          List.mem_reverse.mpr (hExtA.nodes hInF)
        have hPres := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app F A))
          hStepRot hInInit (by change n + 1 ≠ 1; omega) (by change n + 1 ≠ 0; omega)
        have hRel0 : Fragments rootBuilder appPrefix (· + 1) epF (.port 0 0) rootBuilder appPrefix :=
          ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
        have hNotA : (n, Tag.dupNeg) ∉ rootBuilder.nodes := by intro h; simp [rootBuilder] at h
        have hNotB : (n + 1, Tag.dupNeg) ∉ appPrefix.nodes := by
          intro h; simp [appPrefix, rootBuilder, Builder.cell, Builder.link] at h
        have hLookF := lookup_relocate_fromOrigin_general renF F n (A := allLAPP) (B := allLAPP)
          (p := []) (q := [.fn]) (fun _ => rfl) hRel0 (.inl rfl) (by decide) hNotA hNotB
        have hLookFA : SourceForkRequests.lookup allLAPP (.app F A) (n + 1) =
            (SourceForkRequests.lookup allLAPP F n).map (mapRequest (Branch.fn :: ·)) := by
          unfold SourceForkRequests.lookup
          change ((if (n + 1, Tag.dupNeg) ∈ fOut.1.nodes then
            (Compiler.CompiledForks.lookup allLAPP (n + 1) [.fn] (.port 1 2) appPrefix F).map
              (fun o => { o with owner := .fn :: o.owner }) else _).bind SourceForkRequests.fromOrigin) = _
          rw [if_pos hInF, bind_fromOrigin_under, hLookF]; rfl
        rw [hφn]
        unfold FrontCopyFanHistory.requestAt; rw [hBaseRot, hBaseF0]
        change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app F A)) rotFA.past (n + 1) = _
        rw [hPres]
        simp only [FrontCopyFanHistory.history, refInit, hLookFA]
        cases SourceForkRequests.lookup allLAPP F n with
        | none => rfl
        | some q => rfl
  -- Step 2: Run `ConsumerSim.trace` along `trF`, reaching `stFA`!
  obtain ⟨gsF, stFA, φF, cS, trFA, simFA⟩ := hSim0.trace trF hDisc
  have hReachFA : Trace (RefFire FrontCopyFanHistory.compareRequests) (evRot :: gsF) (refInit allLAPP (.app F A)) stFA :=
    .cons hStepRot trFA
  -- Step 3: Bridge `FrozenHeadBeta.rotated B A` to `stFA` via `CompareSimDesc` under `appLiftAddr τ`!
  let rotBA := FrozenHeadBeta.rotated B A
  let bSingle := (emit allLAPP [] (.port 0 0) rootBuilder (.lam B)).1
  let bOutBA := emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)
  let fullBA := emit allLAPP [.arg] (.port 1 1) bOutBA.1 A
  have wfBA0 := compileRoot_wellFormed allLAPP (.app (.lam B) A) cBA
  have hTwoBA := FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests cBA
  have wfRotBA := hTwoBA.1.wellFormed wfBA0
  have wfB0 := compileRoot_wellFormed allLAPP (.lam B) hF.scopedB
  have hBBnds := emit_bounds allLAPP [.fn] (.port 1 2) appPrefix (.lam B) hAppPrefInv
  have hB0Bnds := emit_bounds allLAPP [] (.port 0 0) rootBuilder (.lam B) hRootInv
  have hExtB := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2) appPrefix (.lam B)
  have hExtABA := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bOutBA.1 A
  have hInitBANodes : (FrozenHeadBeta.initial B A).net.nodes = fullBA.1.nodes.reverse := rfl
  have hInitBAWires : (FrozenHeadBeta.initial B A).net.wires = fullBA.1.wires.reverse := rfl
  have hEmitB := Compiler.IdentityOperandEmission.emit_relocate renF (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.fn]) (fun _ => rfl) (.lam B) (.port 0 0)
  obtain ⟨kB, nsB, wsB, hnxB, hnyB, hxnB, hynB, hxwB, hywB, hidsB, hendsB⟩ := hEmitB.1
  have hBNextGe : 2 ≤ bOutBA.1.next := hBBnds.2.1
  let deltaABA := bOutBA.1.next - 1
  have hDeltaABA' : deltaABA = bOutBA.1.next - 1 := rfl
  let epABA : Endpoint → Endpoint := fun
    | .pin k => .pin k
    | .port 0 _ => .port 1 1
    | .port k s => .port (k + deltaABA) s
  have renABA' : Relocation rootBuilder bOutBA.1 (· + deltaABA) epABA :=
    ⟨fun k => by change 1 + k + deltaABA = bOutBA.1.next + k; omega,
     fun k s => by change epABA (.port (1 + k) s) = .port (bOutBA.1.next + k) s; simp [epABA]; omega⟩
  have hEmitABA' := Compiler.IdentityOperandEmission.emit_relocate renABA' (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) A (.port 0 0)
  obtain ⟨kA', nsA', wsA', hnxA', hnyA', hxnA', hynA', hxwA', hywA', hidsA', hendsA'⟩ := hEmitABA'.1
  have hNsAEq : nsA' = nsA := List.append_cancel_right (hxnA'.symm.trans hxnA)
  have hWsAEq : wsA' = wsA := List.append_cancel_right (hxwA'.symm.trans hxwA)
  have hkAEq : kA' = kA := by have := hnxA'.symm.trans hnxA; omega
  let baseBA := FrozenHeadBeta.base B A
  have hBOutEq : bOutBA.1.next = bSingle.next + 1 := by
    change (emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)).1.next = (emit allLAPP [] (.port 0 0) rootBuilder (.lam B)).1.next + 1
    rw [hnxB, hnyB]; change 2 + kB = 1 + kB + 1; omega
  have hBltBaseBA : bOutBA.1.next ≤ baseBA := by
    by_cases h2 : bOutBA.1.next = 2
    · have hMem1BA : (1, Tag.lapp) ∈ (FrozenHeadBeta.initial B A).net.nodes :=
        List.mem_reverse.mpr (hExtABA.nodes (hExtB.nodes (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link])))
      have h1 : 1 < baseBA := (FrozenHeadBeta.initial B A).net.lt_nextId_of_mem hMem1BA; omega
    · have hge2 : 2 ≤ bOutBA.1.next := hBNextGe
      have hSubLt : bOutBA.1.next - 1 < (emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)).1.next := by
        change bOutBA.1.next - 1 < bOutBA.1.next; omega
      obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [.fn] (.port 1 2) appPrefix (.lam B) (bOutBA.1.next - 1)
        (by rw [hAppNext]; omega) hSubLt
      have hlt : bOutBA.1.next - 1 < baseBA :=
        (FrozenHeadBeta.initial B A).net.lt_nextId_of_mem (List.mem_reverse.mpr (hExtABA.nodes htg))
      omega
  have hAltBaseBA : ∀ k, 1 ≤ k → k < aSingle.next → k + deltaABA < baseBA := by
    intro k hk1 hklt
    obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [] (.port 0 0) rootBuilder A k hk1 hklt
    have hkNs : (k, tg) ∈ nsA' := by
      rw [hxnA', List.mem_append] at htg
      exact htg.resolve_right (by intro h; simp [rootBuilder] at h; omega)
    have hInI : (k + deltaABA, tg) ∈ (FrozenHeadBeta.initial B A).net.nodes := by
      rw [hInitBANodes, List.mem_reverse]
      change (k + deltaABA, tg) ∈ (emit allLAPP [.arg] (.port 1 1) bOutBA.1 A).1.nodes
      rw [hynA', List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, tg), hkNs, rfl⟩)
    exact (FrozenHeadBeta.initial B A).net.lt_nextId_of_mem hInI
  have hRotBANodes : ∀ m tg, (m, tg) ∈ rotBA.net.nodes ↔
      (m = baseBA ∧ tg = .app) ∨ (m = baseBA + 1 ∧ tg = .nfrcNeg) ∨
      (∃ n, 1 ≤ n ∧ (n, tg) ∈ bSingle.nodes ∧ m = n + 1) ∨
      (∃ k, 1 ≤ k ∧ (k, tg) ∈ aSingle.nodes ∧ m = k + deltaABA) := by
    intro m tg; unfold rotBA FrozenHeadBeta.rotated; rw [FanExchangeGraph.contract_member]
    change (((m, tg) ∈ (FrozenHeadBeta.initial B A).net.nodes ∧ m ≠ 1 ∧ m ≠ 0) ∨
      ∃ k, (k, tg) ∈ [(0, Tag.app), (1, .nfrcNeg)] ∧ m = baseBA + k) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨hmI, hm1, hm0⟩ | ⟨k, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl⟩)
      · rw [hInitBANodes, List.mem_reverse] at hmI
        change (m, tg) ∈ (emit allLAPP [.arg] (.port 1 1) bOutBA.1 A).1.nodes at hmI
        rw [hynA', List.mem_append] at hmI
        rcases hmI with hA' | hB'
        · obtain ⟨⟨k, tg'⟩, hkNs, hEq⟩ := List.mem_map.mp hA'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          have hkb := hidsA' (k, tg') hkNs
          have hkMem : (k, tg') ∈ aSingle.nodes := by rw [hxnA', List.mem_append]; exact .inl hkNs
          exact .inr (.inr (.inr ⟨k, hkb.1, hkMem, rfl⟩))
        · change (m, tg) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)).1.nodes at hB'
          rw [hynB, List.mem_append] at hB'
          rcases hB' with hBnew | hPref
          · obtain ⟨⟨n, tg'⟩, hnNs, hEq⟩ := List.mem_map.mp hBnew
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have hnb := hidsB (n, tg') hnNs
            have hnMem : (n, tg') ∈ bSingle.nodes := by rw [hxnB, List.mem_append]; exact .inl hnNs
            exact .inr (.inr (.inl ⟨n, hnb.1, hnMem, rfl⟩))
          · simp [appPrefix, rootBuilder, Builder.cell, Builder.link] at hPref
            rcases hPref with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, hn1, hnB, rfl⟩ | ⟨k, hk1, hkA, rfl⟩)
      · exact .inr ⟨0, .inl ⟨rfl, rfl⟩, rfl⟩
      · exact .inr ⟨1, .inr ⟨rfl, rfl⟩, rfl⟩
      · have hnNs : (n, tg) ∈ nsB := by
          rw [hxnB, List.mem_append] at hnB
          exact hnB.resolve_right (by intro h; simp [rootBuilder] at h; omega)
        have hInB : (n + 1, tg) ∈ bOutBA.1.nodes := by
          change (n + 1, tg) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)).1.nodes
          rw [hynB, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(n, tg), hnNs, rfl⟩)
        exact .inl ⟨List.mem_reverse.mpr (hExtABA.nodes hInB), by omega, by omega⟩
      · have hkNs : (k, tg) ∈ nsA' := by
          rw [hxnA', List.mem_append] at hkA
          exact hkA.resolve_right (by intro h; simp [rootBuilder] at h; omega)
        have hInI : (k + deltaABA, tg) ∈ (FrozenHeadBeta.initial B A).net.nodes := by
          rw [hInitBANodes, List.mem_reverse]
          change (k + deltaABA, tg) ∈ (emit allLAPP [.arg] (.port 1 1) bOutBA.1 A).1.nodes
          rw [hynA', List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, tg), hkNs, rfl⟩)
        exact .inl ⟨hInI, by omega, by omega⟩
  -- Build bijection `Φ : Names` from `rotBA.net.nodes` to `stFA.net.nodes`!
  let dstBA : Nat → Nat := fun m =>
    if m = baseBA then cS
    else if m = baseBA + 1 then baseFA + 1
    else if m < bOutBA.1.next then φF.name (ψ.name (m - 1))
    else (m - deltaABA) + deltaAFA
  have hDstBA_inj : ∀ m₁ tg₁, (m₁, tg₁) ∈ rotBA.net.nodes → ∀ m₂ tg₂, (m₂, tg₂) ∈ rotBA.net.nodes →
      dstBA m₁ = dstBA m₂ → m₁ = m₂ := by
    have hInOwn : ∀ n tg, 1 ≤ n → (n, tg) ∈ bSingle.nodes →
        ownedBy stF φF (φF.name (ψ.name n)) ∧ φF.name (ψ.name n) ≠ cS := by
      intro n tg hn1 hnB
      have hnNet : (n, tg) ∈ (compileRoot allLAPP (.lam B)).nodes := List.mem_reverse.mpr hnB
      have hψMem : (ψ.name n, tg) ∈ stF.net.nodes := (hSimTarget.nodes n tg).mp hnNet
      refine ⟨⟨ψ.name n, tg, hψMem, rfl⟩, fun hEq => ?_⟩
      have hnd : ψ.name n = dF := φF.injective (hEq.trans simFA.φdR.symm)
      have hn0 : n = 0 := ψ.injective (hnd.trans hψ0.symm)
      omega
    have hAt : ∀ m tg, (m, tg) ∈ rotBA.net.nodes →
        (m = baseBA ∧ dstBA m = cS) ∨
        (m = baseBA + 1 ∧ dstBA m = baseFA + 1) ∨
        (∃ n, 1 ≤ n ∧ (n, tg) ∈ bSingle.nodes ∧ m = n + 1 ∧ dstBA m = φF.name (ψ.name n)) ∨
        (∃ k, 1 ≤ k ∧ (k, tg) ∈ aSingle.nodes ∧ m = k + deltaABA ∧ dstBA m = k + deltaAFA) := by
      intro m tg hm
      rcases (hRotBANodes m tg).mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, hn1, hnB, rfl⟩ | ⟨k, hk1, hkA, rfl⟩
      · exact .inl ⟨rfl, by simp [dstBA]⟩
      · exact .inr (.inl ⟨rfl, by simp [dstBA]⟩)
      · have hlt := hB0Bnds.1 _ hnB; change n < bSingle.next at hlt
        refine .inr (.inr (.inl ⟨n, hn1, hnB, rfl, ?_⟩))
        simp only [dstBA, show n + 1 ≠ baseBA by omega, show n + 1 ≠ baseBA + 1 by omega,
          show n + 1 < bOutBA.1.next by omega, ↓reduceIte, Nat.add_sub_cancel]
      · have hlt := hA0Bnds.1 _ hkA; change k < aSingle.next at hlt
        have hkb := hAltBaseBA k hk1 hlt
        refine .inr (.inr (.inr ⟨k, hk1, hkA, rfl, ?_⟩))
        simp only [dstBA, show k + deltaABA ≠ baseBA by omega, show k + deltaABA ≠ baseBA + 1 by omega,
          show ¬ k + deltaABA < bOutBA.1.next by omega, ↓reduceIte]
        have : k + deltaABA - deltaABA = k := by omega
        rw [this]
    have hCSOwn : ownedBy stF φF cS := ⟨dF, .nfrcNeg, simFA.dRLive, simFA.φdR.symm⟩
    have hBase1NotOwn : ¬ ownedBy stF φF (baseFA + 1) := simFA.extDisj (baseFA + 1) .nfrcNeg (.inl ⟨rfl, rfl⟩)
    have hArgNotOwn : ∀ k tg, 1 ≤ k → (k, tg) ∈ aSingle.nodes → ¬ ownedBy stF φF (k + deltaAFA) :=
      fun k tg hk1 hkA => simFA.extDisj (k + deltaAFA) tg (.inr ⟨k, hk1, hkA, rfl⟩)
    intro m1 t1 hm1 m2 t2 hm2 hEq
    rcases hAt m1 t1 hm1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨n1, hn1, hb1, rfl, h1⟩ | ⟨k1, hk1, ha1, rfl, h1⟩ <;>
      rcases hAt m2 t2 hm2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨n2, hn2, hb2, rfl, h2⟩ | ⟨k2, hk2, ha2, rfl, h2⟩
    · rfl
    · rw [h1, h2] at hEq; exact False.elim (hBase1NotOwn (hEq ▸ hCSOwn))
    · rw [h1, h2] at hEq; exact False.elim ((hInOwn n2 t2 hn2 hb2).2 hEq.symm)
    · rw [h1, h2] at hEq; exact False.elim (hArgNotOwn k2 t2 hk2 ha2 (hEq ▸ hCSOwn))
    · rw [h1, h2] at hEq; exact False.elim (hBase1NotOwn (hEq.symm ▸ hCSOwn))
    · rfl
    · rw [h1, h2] at hEq; exact False.elim (hBase1NotOwn (hEq ▸ (hInOwn n2 t2 hn2 hb2).1))
    · rw [h1, h2] at hEq; have hlt := hA0Bnds.1 _ ha2; change k2 < aSingle.next at hlt; have := hAltBase k2 hk2 hlt; omega
    · rw [h1, h2] at hEq; exact False.elim ((hInOwn n1 t1 hn1 hb1).2 hEq)
    · rw [h1, h2] at hEq; exact False.elim (hBase1NotOwn (hEq.symm ▸ (hInOwn n1 t1 hn1 hb1).1))
    · rw [h1, h2] at hEq; have := ψ.injective (φF.injective hEq); omega
    · rw [h1, h2] at hEq; exact False.elim (hArgNotOwn k2 t2 hk2 ha2 (hEq ▸ (hInOwn n1 t1 hn1 hb1).1))
    · rw [h1, h2] at hEq; exact False.elim (hArgNotOwn k1 t1 hk1 ha1 (hEq.symm ▸ hCSOwn))
    · rw [h1, h2] at hEq; have hlt := hA0Bnds.1 _ ha1; change k1 < aSingle.next at hlt; have := hAltBase k1 hk1 hlt; omega
    · rw [h1, h2] at hEq; exact False.elim (hArgNotOwn k1 t1 hk1 ha1 (hEq.symm ▸ (hInOwn n2 t2 hn2 hb2).1))
    · rw [h1, h2] at hEq; omega
  let xsBA := rotBA.net.nodes.map Prod.fst
  have hXsBANd : xsBA.Nodup := ReachableNodeIds.of_wellFormed wfRotBA
  have hDstBANd : (xsBA.map dstBA).Nodup := by
    have hInjOn : ∀ a ∈ xsBA, ∀ b ∈ xsBA, dstBA a = dstBA b → a = b := by
      intro a ha b hb hEq
      obtain ⟨⟨_, ta⟩, hma, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨_, tb⟩, hmb, rfl⟩ := List.mem_map.mp hb
      exact hDstBA_inj _ ta hma _ tb hmb hEq
    have go : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, dstBA a = dstBA b → a = b) → (l.map dstBA).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact .nil
      | cons x l ih =>
        intro hnd hinj; obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        intro hm; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hm
        exact hx ((hinj y (.tail _ hy) x (.head _) hEq) ▸ hy)
    exact go xsBA hXsBANd hInjOn
  obtain ⟨Φ, hΦ⟩ := ResidualAllocation.extend_names xsBA id dstBA (by simpa using hXsBANd) hDstBANd
  have hΦAt : ∀ m tg, (m, tg) ∈ rotBA.net.nodes → Φ.name m = dstBA m := fun m tg hm =>
    hΦ m (List.mem_map.mpr ⟨(m, tg), hm, rfl⟩)
  have hΦBase : Φ.name baseBA = cS := by
    rw [hΦAt baseBA .app ((hRotBANodes ..).mpr (.inl ⟨rfl, rfl⟩))]; simp [dstBA]
  have hΦBase1 : Φ.name (baseBA + 1) = baseFA + 1 := by
    rw [hΦAt (baseBA + 1) .nfrcNeg ((hRotBANodes ..).mpr (.inr (.inl ⟨rfl, rfl⟩)))]; simp [dstBA]
  have hΦB : ∀ n tg, 1 ≤ n → (n, tg) ∈ bSingle.nodes → Φ.name (n + 1) = φF.name (ψ.name n) := by
    intro n tg hn1 hnB
    rw [hΦAt (n + 1) tg ((hRotBANodes ..).mpr (.inr (.inr (.inl ⟨n, hn1, hnB, rfl⟩))))]
    have hlt := hB0Bnds.1 _ hnB; change n < bSingle.next at hlt
    simp only [dstBA, show n + 1 ≠ baseBA by omega, show n + 1 ≠ baseBA + 1 by omega,
      show n + 1 < bOutBA.1.next by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hΦA : ∀ k tg, 1 ≤ k → (k, tg) ∈ aSingle.nodes → Φ.name (k + deltaABA) = k + deltaAFA := by
    intro k tg hk1 hkA
    rw [hΦAt (k + deltaABA) tg ((hRotBANodes ..).mpr (.inr (.inr (.inr ⟨k, hk1, hkA, rfl⟩))))]
    have hlt := hA0Bnds.1 _ hkA; change k < aSingle.next at hlt
    have hkb := hAltBaseBA k hk1 hlt
    simp only [dstBA, show k + deltaABA ≠ baseBA by omega, show k + deltaABA ≠ baseBA + 1 by omega,
      show ¬ k + deltaABA < bOutBA.1.next by omega, ↓reduceIte]
    have : k + deltaABA - deltaABA = k := by omega
    rw [this]
  -- Nodes bijection `rotBA.net.nodes ↔ stFA.net.nodes` under `Φ`!
  have hNodesΦ : ∀ m tg, (m, tg) ∈ rotBA.net.nodes ↔ (Φ.name m, tg) ∈ stFA.net.nodes := by
    intro m tg; constructor
    · intro hm
      rw [simFA.nodesPart]
      rcases (hRotBANodes m tg).mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, hn1, hnB, rfl⟩ | ⟨k, hk1, hkA, rfl⟩
      · rw [hΦBase]; exact .inl ⟨rfl, rfl⟩
      · rw [hΦBase1]; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · rw [hΦB n tg hn1 hnB]
        have hψMem : (ψ.name n, tg) ∈ stF.net.nodes := (hSimTarget.nodes n tg).mp (List.mem_reverse.mpr hnB)
        refine .inr (.inl ⟨ψ.name n, fun h => ?_, hψMem, rfl⟩)
        have := ψ.injective (h.trans hψ0.symm); omega
      · rw [hΦA k tg hk1 hkA]; exact .inr (.inr (.inr ⟨k, hk1, hkA, rfl⟩))
    · intro hmS
      rw [simFA.nodesPart] at hmS
      rcases hmS with ⟨hEq, rfl⟩ | ⟨nF, hnFd, hnFM, hEq⟩ | (⟨hEq, rfl⟩ | ⟨k, hk1, hkA, hEq⟩)
      · have hm : m = baseBA := Φ.injective (hEq.trans hΦBase.symm)
        subst hm; exact (hRotBANodes ..).mpr (.inl ⟨rfl, rfl⟩)
      · have hψMem : (ψ.undo nF, tg) ∈ (compileRoot allLAPP (.lam B)).nodes :=
          (hSimTarget.nodes (ψ.undo nF) tg).mpr (by simpa [ψ.right] using hnFM)
        have hne0 : ψ.undo nF ≠ 0 := fun h => hnFd (by rw [← ψ.right nF, h, hψ0])
        have hm : m = ψ.undo nF + 1 := Φ.injective (by rw [hEq, hΦB _ tg (Nat.pos_of_ne_zero hne0) (List.mem_reverse.mp hψMem), ψ.right])
        subst hm; exact (hRotBANodes ..).mpr (.inr (.inr (.inl ⟨_, Nat.pos_of_ne_zero hne0, List.mem_reverse.mp hψMem, rfl⟩)))
      · have hm : m = baseBA + 1 := Φ.injective (hEq.trans hΦBase1.symm)
        subst hm; exact (hRotBANodes ..).mpr (.inr (.inl ⟨rfl, rfl⟩))
      · have hm : m = k + deltaABA := Φ.injective (hEq.trans (hΦA k tg hk1 hkA).symm)
        subst hm; exact (hRotBANodes ..).mpr (.inr (.inr (.inr ⟨k, hk1, hkA, rfl⟩)))
  -- Wire preservation `rotBA.net.HasWire x y → stFA.net.HasWire (renameEndpoint Φ.name x) (renameEndpoint Φ.name y)`
  -- via our indicator coloring trick (`hasWire_indicator_mono`)!
  have hWiresΦ : ∀ x y, rotBA.net.HasWire x y →
      stFA.net.HasWire (renameEndpoint Φ.name x) (renameEndpoint Φ.name y) := by
    intro x y hxy
    have hTypedR := hTypedRot
    have hLiveBA : ActiveAt nativeSignature (FrozenHeadBeta.initial B A).net 1 0 .lapp .nfrcNeg :=
      ⟨by omega,
       List.mem_reverse.mpr (hExtABA.nodes (hExtB.nodes (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link]))),
       List.mem_reverse.mpr (hExtABA.nodes (hExtB.nodes (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link]))),
       rfl, rfl, .inr (List.mem_reverse.mpr (hExtABA.wires (hExtB.wires (by simp [appPrefix, rootBuilder, Builder.cell, Builder.link]))))⟩
    -- Prove every wire of `rotBA` directly by showing every staged edge of `rotBA` preserves indicator coloring on `stFA`!
    let u₀ := renameEndpoint Φ.name x
    let v₀ := renameEndpoint Φ.name y
    let cInd : Endpoint → Bool := fun e => decide (e = u₀ ∨ stFA.net.HasWire u₀ e)
    have hMonoS : ∀ a b, stFA.net.HasWire a b → cInd a = cInd b := hasWire_indicator_mono simFA.wfS u₀
    let cJ : Joint → Bool := fun
      | .socket 0 => cInd (.port cS 1)
      | .socket 1 => cInd (.port cS 0)
      | .socket 2 => cInd (.pin 0)
      | .socket _ => false
      | .outer e => cInd (renameEndpoint Φ.name e)
    obtain ⟨hne, walk⟩ := (hasWire_iff wfBA0 hLiveBA hTypedR x y).mp hxy
    have hEdgeC : ∀ {p q : Joint}, (p, q) ∈ staged nativeSignature (FrozenHeadBeta.initial B A).net 1 0 .lapp rhsRotNfrc →
        cJ p = cJ q := by
      intro p q hpq
      rcases List.mem_append.mp hpq with hold | hnew
      · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
        change both (oldEnd 1 0 2) (e1, e2) = some (p, q) at hboth
        cases ho1 : oldEnd 1 0 2 e1 with
        | none => simp [both, ho1] at hboth
        | some p' =>
          cases ho2 : oldEnd 1 0 2 e2 with
          | none => simp [both, ho1, ho2] at hboth
          | some q' =>
            simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
            have hInBA : (e1, e2) ∈ fullBA.1.wires := List.mem_reverse.mp hmem
            change (e1, e2) ∈ (emit allLAPP [.arg] (.port 1 1) bOutBA.1 A).1.wires at hInBA
            rw [hywA', List.mem_append] at hInBA
            rcases hInBA with hA' | hB'
            · -- Wire from `A`!
              obtain ⟨⟨a1, a2⟩, haMem, hEqA⟩ := List.mem_map.mp hA'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqA
              have hha : (a1, a2) ∈ wsA := hWsAEq ▸ haMem
              have ha1 := (hendsA' (a1, a2) haMem).1
              have ha2 := (hendsA' (a1, a2) haMem).2
              have hMapA : ∀ a, InFragment (.port 0 0) 1 aSingle.next a →
                  ∀ z, oldEnd 1 0 2 (epABA a) = some z →
                  cJ z = cInd (if a = .port 0 0 then .port cS 1 else epAFA a) := by
                intro a ha z hz
                rcases ha with rfl | ⟨k, s, rfl, hk1, hklt⟩
                · simp [epABA, oldEnd] at hz; subst hz; simp [cJ]
                · cases k with
                  | zero => omega
                  | succ k' =>
                    have hkb := hAltBaseBA (k' + 1) hk1 hklt
                    simp [epABA, oldEnd, show k' + 1 + deltaABA ≠ 1 by omega] at hz
                    subst hz
                    obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [] (.port 0 0) rootBuilder A (k' + 1) hk1 hklt
                    simp only [cJ, renameEndpoint, hΦA (k' + 1) tg hk1 htg, epAFA,
                      (show Endpoint.port (k' + 1) s ≠ .port 0 0 by intro h; cases h), ↓reduceIte]
              rw [hMapA a1 ha1 p' ho1, hMapA a2 ha2 q' ho2]
              have hWA0 : (compileRoot allLAPP A).HasWire a1 a2 := by
                refine .inl ?_; rw [hA0Wires, List.mem_reverse]
                change (a1, a2) ∈ (emit allLAPP [] (.port 0 0) rootBuilder A).1.wires
                rw [hxwA, List.mem_append]; exact .inl hha
              by_cases h10 : a1 = .port 0 0
              · subst h10
                have h2ne : a2 ≠ .port 0 0 := fun h => no_loop (ends_unique wfA0) (h ▸ hWA0)
                have h2eq : a2 = argPartner := hasWire_unique wfA0 hWA0 hArgPartW
                subst h2eq; simp only [↓reduceIte, h2ne, hEpAP]; exact hMonoS _ _ simFA.cSArg
              · by_cases h20 : a2 = .port 0 0
                · subst h20
                  have h1eq : a1 = argPartner := hasWire_unique wfA0 hWA0.symm hArgPartW
                  subst h1eq; simp only [h10, ↓reduceIte, hEpAP]; exact (hMonoS _ _ simFA.cSArg).symm
                · simp only [h10, h20, ↓reduceIte]
                  exact hMonoS _ _ (simFA.extWires _ _ (.inr ⟨a1, a2, hha, h10, h20, rfl, rfl⟩)).1
            · -- Wire from `λx. B` or `appPrefix`!
              change (e1, e2) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)).1.wires at hB'
              rw [hywB, List.mem_append] at hB'
              rcases hB' with hBnew | hPref
              · obtain ⟨⟨b1, b2⟩, hbMem, hEqB⟩ := List.mem_map.mp hBnew
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqB
                have hb1 := (hendsB (b1, b2) hbMem).1
                have hb2 := (hendsB (b1, b2) hbMem).2
                have hMapB : ∀ e, InFragment (.port 0 0) 1 bSingle.next e →
                    ∀ z, oldEnd 1 0 2 (epF e) = some z →
                    cJ z = cInd (renameEndpoint φF.name (renameEndpoint ψ.name e)) := by
                  intro e he z hz
                  rcases he with rfl | ⟨n, s, rfl, hn1, hnlt⟩
                  · simp [epF, oldEnd] at hz; subst hz; simp [cJ, renameEndpoint, hψ0, simFA.φdR]
                  · cases n with
                    | zero => omega
                    | succ n' =>
                      simp [epF, oldEnd] at hz
                      subst hz
                      obtain ⟨tg, htg⟩ := emit_covers_range allLAPP [] (.port 0 0) rootBuilder (.lam B) (n' + 1) hn1 hnlt
                      simp only [cJ, renameEndpoint, hΦB (n' + 1) tg hn1 htg]
                rw [hMapB b1 hb1 p' ho1, hMapB b2 hb2 q' ho2]
                have hWB0 : (compileRoot allLAPP (.lam B)).HasWire b1 b2 := by
                  refine .inl (List.mem_reverse.mpr ?_)
                  change (b1, b2) ∈ (emit allLAPP [] (.port 0 0) rootBuilder (.lam B)).1.wires
                  rw [hxwB, List.mem_append]; exact .inl hbMem
                have hWF : stF.net.HasWire (renameEndpoint ψ.name b1) (renameEndpoint ψ.name b2) := hSimTarget.wires b1 b2 hWB0
                have hNotPin : ∀ e, InFragment (.port 0 0) 1 bSingle.next e → renameEndpoint ψ.name e ≠ .pin 0 := by
                  intro e he; rcases he with rfl | ⟨_, _, rfl, _, _⟩ <;> (intro h; cases h)
                exact hMonoS _ _ (simFA.wiresInner _ _ hWF (hNotPin b1 hb1) (hNotPin b2 hb2))
              · simp [appPrefix, rootBuilder, Builder.cell, Builder.link] at hPref
                rcases hPref with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [oldEnd] at ho1
                · simp [oldEnd] at ho1 ho2; subst ho1; subst ho2; simp [cJ, renameEndpoint]
      · -- Patch wire of `rhsRotNfrc`!
        obtain ⟨⟨e1, e2⟩, hmem, hEq⟩ := List.mem_map.mp hnew
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hList : (e1, e2) ∈ [(.pin 0, .port 0 1), (.pin 1, .port 0 0), (.port 1 0, .port 0 2), (.pin 2, .port 1 1)] := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hList
        have hBaseBAEq : (FrozenHeadBeta.initial B A).net.nextId = baseBA := rfl
        rw [hBaseBAEq]
        rcases hList with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [newEnd, cJ, renameEndpoint, Nat.add_zero, hΦBase]
        · simp only [newEnd, cJ, renameEndpoint, Nat.add_zero, hΦBase]
        · simp only [newEnd, cJ, renameEndpoint, Nat.add_zero, hΦBase, hΦBase1]
          exact (hMonoS _ _ simFA.cSOut).symm
        · simp only [newEnd, cJ, renameEndpoint, hΦBase1]
          exact hMonoS _ _ (simFA.extWires _ _ (.inl ⟨rfl, rfl⟩)).1
    have hWalkC : ∀ {p q : Joint}, Walk (staged nativeSignature (FrozenHeadBeta.initial B A).net 1 0 .lapp rhsRotNfrc) p q →
        cJ p = cJ q := by
      intro p q w; induction w with
      | refl _ => rfl
      | edge m => exact hEdgeC m
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have hEqC : cInd u₀ = cInd v₀ := hWalkC walk
    have hU0 : cInd u₀ = true := by simp [cInd]
    rw [hU0] at hEqC
    have hOr : v₀ = u₀ ∨ stFA.net.HasWire u₀ v₀ := of_decide_eq_true hEqC.symm
    exact hOr.resolve_left (fun h => hne (renameEndpoint_inj Φ h.symm))
  -- Build `CompareSimDesc (.app (.lam B) A) (.app F A) (fun _ => True) (mapDescriptor (appLiftAddr τ)) rotBA stFA Φ`!
  have hBaseBA0 := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cBA (k := 0) .nil
  have hBaseRotBA := base_preserved_step hTwoBA.1 hBaseBA0
  have hSimBridge : CompareSimDesc (.app (.lam B) A) (.app F A) (fun _ => True)
      (mapDescriptor (appLiftAddr τ)) rotBA stFA Φ := by
    refine ⟨wfRotBA, simFA.wfS, hNodesΦ, hWiresΦ, hBaseRotBA, simFA.baseS, fun _ _ _ _ _ _ => trivial, ?_⟩
    intro m tg hm hfan
    rcases (hRotBANodes m tg).mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, hn1, hnB, rfl⟩ | ⟨k, hk1, hkA, rfl⟩
    · cases hfan with | inl h => cases h | inr h => cases h
    · cases hfan with | inl h => cases h | inr h => cases h
    · -- Fan inside `λx. B` (at `n + 1`, so `tg = .dupNeg` since `bSingle` has no `.dupPos`!)
      rcases hfan with rfl | rfl
      · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP (.lam B) n (List.mem_reverse.mpr hnB))
      · rw [hΦB n .dupNeg hn1 hnB]
        have hnNet : (n, Tag.dupNeg) ∈ (compileRoot allLAPP (.lam B)).nodes := List.mem_reverse.mpr hnB
        have hψMem : (ψ.name n, Tag.dupNeg) ∈ stF.net.nodes := (hSimTarget.nodes n .dupNeg).mp hnNet
        rw [simFA.reqsInner (ψ.name n) .dupNeg hψMem (.inr rfl), hSimTarget.reqs n .dupNeg hnNet (.inr rfl)]
        -- Match `requestAt rotBA (n + 1)` with `(requestAt (refInit allLAPP (.lam B)) n).map (mapDescriptor (.fn :: ·))`!
        have hnNs : (n, Tag.dupNeg) ∈ nsB := by
          rw [hxnB, List.mem_append] at hnB
          exact hnB.resolve_right (by intro h; simp [rootBuilder] at h)
        have hInB : (n + 1, Tag.dupNeg) ∈ bOutBA.1.nodes := by
          change (n + 1, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2) appPrefix (.lam B)).1.nodes
          rw [hynB, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(n, .dupNeg), hnNs, rfl⟩)
        have hInInitBA : (n + 1, Tag.dupNeg) ∈ (FrozenHeadBeta.initial B A).net.nodes :=
          List.mem_reverse.mpr (hExtABA.nodes hInB)
        have hPresBA := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam B) A))
          hTwoBA.1 hInInitBA (by change n + 1 ≠ 1; omega) (by change n + 1 ≠ 0; omega)
        have hRel0 : Fragments rootBuilder appPrefix (· + 1) epF (.port 0 0) rootBuilder appPrefix :=
          ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
        have hNotA : (n, Tag.dupNeg) ∉ rootBuilder.nodes := by intro h; simp [rootBuilder] at h
        have hNotB : (n + 1, Tag.dupNeg) ∉ appPrefix.nodes := by
          intro h; simp [appPrefix, rootBuilder, Builder.cell, Builder.link] at h
        have hLookB := lookup_relocate_fromOrigin_general renF (.lam B) n (A := allLAPP) (B := allLAPP)
          (p := []) (q := [.fn]) (fun _ => rfl) hRel0 (.inl rfl) (by decide) hNotA hNotB
        have hLookBA : SourceForkRequests.lookup allLAPP (.app (.lam B) A) (n + 1) =
            (SourceForkRequests.lookup allLAPP (.lam B) n).map (mapRequest (Branch.fn :: ·)) := by
          unfold SourceForkRequests.lookup
          change ((if (n + 1, Tag.dupNeg) ∈ bOutBA.1.nodes then
            (Compiler.CompiledForks.lookup allLAPP (n + 1) [.fn] (.port 1 2) appPrefix (.lam B)).map
              (fun o => { o with owner := .fn :: o.owner }) else _).bind SourceForkRequests.fromOrigin) = _
          rw [if_pos hInB, bind_fromOrigin_under, hLookB]; rfl
        have hBaseB0 := base_of_steps (t := .lam B) (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hF.scopedB (k := 0) .nil
        unfold FrontCopyFanHistory.requestAt; rw [hBaseRotBA, hBaseB0]
        change _ = (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam B) A)) rotBA.past (n + 1)).map _
        rw [hPresBA]
        simp only [FrontCopyFanHistory.history, FrozenHeadBeta.initial, refInit, hLookBA]
        cases SourceForkRequests.lookup allLAPP (.lam B) n with
        | none => rfl
        | some q =>
          simp only [Option.map_some, ResidualRequests.Descriptor.initial,
            mapDescriptor, mapRequest, mapHistory, appLiftAddr, List.map_map, Function.comp_def]
    · -- Fan inside `A` (untouched on both sides, fixed by `appLiftAddr τ`!)
      rcases hfan with rfl | rfl
      · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos allLAPP A k (List.mem_reverse.mpr hkA))
      · rw [hΦA k .dupNeg hk1 hkA, simFA.reqsExt (k + deltaAFA) .dupNeg (.inr ⟨k, hk1, hkA, rfl⟩) (.inr rfl)]
        have hkNs : (k, Tag.dupNeg) ∈ nsA := by
          rw [hxnA, List.mem_append] at hkA
          exact hkA.resolve_right (by intro h; simp [rootBuilder] at h)
        have hInInitFA : (k + deltaAFA, Tag.dupNeg) ∈ (refInit allLAPP (.app F A)).net.nodes := by
          rw [hInitFANodes, List.mem_reverse]
          change (k + deltaAFA, Tag.dupNeg) ∈ (emit allLAPP [.arg] (.port 1 1) fOut.1 A).1.nodes
          rw [hynA, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, .dupNeg), hkNs, rfl⟩)
        have hInInitBA : (k + deltaABA, Tag.dupNeg) ∈ (FrozenHeadBeta.initial B A).net.nodes := by
          rw [hInitBANodes, List.mem_reverse]
          change (k + deltaABA, Tag.dupNeg) ∈ (emit allLAPP [.arg] (.port 1 1) bOutBA.1 A).1.nodes
          rw [hynA', List.mem_append]; exact .inl (List.mem_map.mpr ⟨(k, .dupNeg), hNsAEq.symm ▸ hkNs, rfl⟩)
        have hPresFA := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app F A))
          hStepRot hInInitFA (by change k + deltaAFA ≠ 1; omega) (by change k + deltaAFA ≠ 0; omega)
        have hPresBA := request_preserved_step (base := SourceForkRequests.lookup allLAPP (.app (.lam B) A))
          hTwoBA.1 hInInitBA (by change k + deltaABA ≠ 1; omega) (by change k + deltaABA ≠ 0; omega)
        have hNotF : (k + deltaAFA, Tag.dupNeg) ∉ fOut.1.nodes := fun h => by
          have := hFBnds.1 _ h; change k + deltaAFA < fOut.1.next at this; omega
        have hNotB : (k + deltaABA, Tag.dupNeg) ∉ bOutBA.1.nodes := fun h => by
          have := hBBnds.1 _ h; change k + deltaABA < bOutBA.1.next at this; omega
        have hNotR : (k, Tag.dupNeg) ∉ rootBuilder.nodes := by intro h; simp [rootBuilder] at h
        have hRelFA : Fragments rootBuilder fOut.1 (· + deltaAFA) epAFA (.port 0 0) rootBuilder fOut.1 :=
          ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
        have hRelBA : Fragments rootBuilder bOutBA.1 (· + deltaABA) epABA (.port 0 0) rootBuilder bOutBA.1 :=
          ⟨0, [], [], rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp⟩
        have hLookA_FA := lookup_relocate_fromOrigin_general renAFA A k (A := allLAPP) (B := allLAPP)
          (p := []) (q := [.arg]) (fun _ => rfl) hRelFA (.inl rfl) (by change fOut.1.next = 1 + deltaAFA; omega) hNotR hNotF
        have hLookA_BA := lookup_relocate_fromOrigin_general renABA' A k (A := allLAPP) (B := allLAPP)
          (p := []) (q := [.arg]) (fun _ => rfl) hRelBA (.inl rfl) (by change bOutBA.1.next = 1 + deltaABA; omega) hNotR hNotB
        have hLookFA : SourceForkRequests.lookup allLAPP (.app F A) (k + deltaAFA) =
            (SourceForkRequests.lookup allLAPP A k).map (mapRequest (Branch.arg :: ·)) := by
          unfold SourceForkRequests.lookup
          change ((if (k + deltaAFA, Tag.dupNeg) ∈ fOut.1.nodes then _ else
            (Compiler.CompiledForks.lookup allLAPP (k + deltaAFA) [.arg] (epAFA (.port 0 0)) fOut.1 A).map
              (fun o => { o with owner := .arg :: o.owner })).bind SourceForkRequests.fromOrigin) = _
          rw [if_neg hNotF, bind_fromOrigin_under, hLookA_FA]; rfl
        have hLookBA : SourceForkRequests.lookup allLAPP (.app (.lam B) A) (k + deltaABA) =
            (SourceForkRequests.lookup allLAPP A k).map (mapRequest (Branch.arg :: ·)) := by
          unfold SourceForkRequests.lookup
          change ((if (k + deltaABA, Tag.dupNeg) ∈ bOutBA.1.nodes then _ else
            (Compiler.CompiledForks.lookup allLAPP (k + deltaABA) [.arg] (epABA (.port 0 0)) bOutBA.1 A).map
              (fun o => { o with owner := .arg :: o.owner })).bind SourceForkRequests.fromOrigin) = _
          rw [if_neg hNotB, bind_fromOrigin_under, hLookA_BA]; rfl
        have hBaseRotFA := base_preserved_step hStepRot
          (base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) cFA (k := 0) .nil)
        change FrontCopyFanHistory.requestAt rotFA (k + deltaAFA) = _
        unfold FrontCopyFanHistory.requestAt; rw [hBaseRotFA, hBaseRotBA]
        change FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app F A)) rotFA.past (k + deltaAFA) =
          (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app (.lam B) A)) rotBA.past (k + deltaABA)).map _
        rw [hPresFA, hPresBA]
        simp only [FrontCopyFanHistory.history, FrozenHeadBeta.initial, refInit, hLookFA, hLookBA]
        cases SourceForkRequests.lookup allLAPP A k with
        | none => rfl
        | some q =>
          simp only [Option.map_some, ResidualRequests.Descriptor.initial,
            mapDescriptor, mapRequest, mapHistory, appLiftAddr, List.map_map, Function.comp_def]
  -- Step 4: Lift `tr` across `hSimBridge` via `CompareSimDesc.trace (addrMapHom (appLiftAddr_injective hτ))`!
  obtain ⟨gsTail, z', _, trTail, _, _, hGr⟩ := hSimBridge.trace (addrMapHom (appLiftAddr_injective hτ)) tr
  exact ⟨_, z', hReachFA.append trTail, hGr⟩

private theorem reduces_app_left {F F' A : Term} (h : F.Reduces F') :
    (Term.app F A).Reduces (.app F' A) := by
  induction h with
  | refl => exact .refl _
  | step hstep _ ih => exact .step (.fn hstep) ih

private theorem substitute_eq_of_scoped {t : Term} {σ₁ σ₂ : Nat → Term} {d : Nat}
    (ht : t.Scoped d) (hEq : ∀ j, j < d → σ₁ j = σ₂ j) :
    t.substitute σ₁ = t.substitute σ₂ := by
  induction t generalizing d σ₁ σ₂ with
  | var j => exact hEq j ht
  | lam b ih =>
    simp only [Term.substitute]; congr 1
    apply ih ht
    intro j hj
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [Term.liftSubst]
      rw [hEq j' (by omega)]
  | app f a ihf iha =>
    simp only [Term.substitute, ihf ht.1 hEq, iha ht.2 hEq]

private theorem substitute_id_of_scoped {t : Term} {d : Nat} (ht : t.Scoped d) :
    t.substitute Term.var = t := by
  induction t generalizing d with
  | var j => rfl
  | lam b ih =>
    simp only [Term.substitute]; congr 1
    have hLift : Term.liftSubst Term.var = Term.var := by
      funext j; cases j <;> rfl
    rw [hLift]; exact ih ht
  | app f a ihf iha => simp only [Term.substitute, ihf ht.1, iha ht.2]

private theorem substitute_closed_eq {t : Term} (ht : t.Closed) (σ : Nat → Term) :
    t.substitute σ = t := by
  rw [substitute_eq_of_scoped ht (σ₂ := Term.var) (fun j hj => by omega)]
  exact substitute_id_of_scoped ht

/-- **Application-Head `O4` Composition (`app_head_compose_o4`)**:
    if `F` weak-head normalizes under `compareRequests` to closed `λx. B` (`WHNFTrace F B`),
    and `(.app (.lam B) A)` satisfies `O4Cert`, then combining `ConsumerSim` + **Track 32H's global
    `O1` Church-Rosser confluence (`compareRequests_uniform_completion`)** derives `O4Cert (.app F A) w`! -/
theorem app_head_compose_o4 {F B A w : Term} (hF : WHNFTrace F B) (hA : A.Closed)
    (hO4 : O4Cert (.app (.lam B) A) w) :
    O4Cert (.app F A) w := by
  have cFA : (Term.app F A).Closed := ⟨hF.closedF, hA⟩
  have cBA : (Term.app (.lam B) A).Closed := ⟨hF.scopedB, hA⟩
  have hRedFA : (Term.app F A).Reduces (.app (.lam B) A) := reduces_app_left hF.reduces
  obtain ⟨fs, z, tr, stop, dpf, rd⟩ := hO4.witness
  have hRot1 : Trace (RefFire FrontCopyFanHistory.compareRequests)
      [FrozenHeadBeta.rotationEvent B A] (refInit allLAPP (.app (.lam B) A)) (FrozenHeadBeta.rotated B A) :=
    .cons (FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests cBA).1 .nil
  -- Global `O1` Church-Rosser confluence guarantees a halting completion from `FrozenHeadBeta.rotated B A`!
  obtain ⟨_, rest, zRot, trRot, stopRot, _, hGrRot, _⟩ :=
    compareRequests_uniform_completion cBA tr stop hRot1
  obtain ⟨fs', z', tr', hGr'⟩ := app_head_compose_trace_lift hF hA trRot
  have wfZ := reference_compiled_wellFormed cBA tr.steps
  have wfZ' := reference_compiled_wellFormed cFA tr'.steps
  have hGrAll : graphOf z'.net = graphOf z.net := hGr'.trans hGrRot
  exact ⟨cFA, ⟨reduces_trans hRedFA hO4.nf.1, hO4.nf.2⟩, fs', z', tr',
    noActivePair_of_graphOf_eq wfZ wfZ' hGrAll.symm stop,
    dupPosFree_of_graphOf_eq hGrAll.symm dpf,
    (Readback.graphRoot_spec (graphOf z'.net) w).mpr (hGrAll.symm ▸ (Readback.graphRoot_spec (graphOf z.net) w).mp rd)⟩

/-- Strong (`FanFree`) version of `app_head_compose_o4`. -/
theorem app_head_compose_o4_strong {F B A w : Term} (hF : WHNFTrace F B) (hA : A.Closed)
    (hO4 : O4StrongCert (.app (.lam B) A) w) :
    O4StrongCert (.app F A) w := by
  have cFA : (Term.app F A).Closed := ⟨hF.closedF, hA⟩
  have cBA : (Term.app (.lam B) A).Closed := ⟨hF.scopedB, hA⟩
  have hRedFA : (Term.app F A).Reduces (.app (.lam B) A) := reduces_app_left hF.reduces
  obtain ⟨fs, z, tr, stop, ff, rd⟩ := hO4.witness
  have hRot1 : Trace (RefFire FrontCopyFanHistory.compareRequests)
      [FrozenHeadBeta.rotationEvent B A] (refInit allLAPP (.app (.lam B) A)) (FrozenHeadBeta.rotated B A) :=
    .cons (FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests cBA).1 .nil
  obtain ⟨_, rest, zRot, trRot, stopRot, _, hGrRot, _⟩ :=
    compareRequests_uniform_completion cBA tr stop hRot1
  obtain ⟨fs', z', tr', hGr'⟩ := app_head_compose_trace_lift hF hA trRot
  have wfZ := reference_compiled_wellFormed cBA tr.steps
  have wfZ' := reference_compiled_wellFormed cFA tr'.steps
  have hGrAll : graphOf z'.net = graphOf z.net := hGr'.trans hGrRot
  exact ⟨cFA, ⟨reduces_trans hRedFA hO4.nf.1, hO4.nf.2⟩, fs', z', tr',
    noActivePair_of_graphOf_eq wfZ wfZ' hGrAll.symm stop,
    fanFree_of_graphOf_eq hGrAll.symm ff,
    (Readback.graphRoot_spec (graphOf z'.net) w).mpr (hGrAll.symm ▸ (Readback.graphRoot_spec (graphOf z.net) w).mp rd)⟩

/-- Application-head + affine-β `O4` composition: `F →_{whnf}^* λx. B` (`x` affine in `B`) ⇒ `O4 (F A)` from `O4 (B[A/x])`! -/
theorem app_head_beta_affine_compose_o4 {F B A w : Term} (hF : WHNFTrace F B) (hA : A.Closed)
    (hAff : (lexicalSites 0 B).length ≤ 1) (hO4 : O4Cert (B.instantiate A) w) :
    O4Cert (.app F A) w :=
  app_head_compose_o4 hF hA (affine_head_beta_expansion_o4 hF.scopedB hA hAff hO4)

theorem app_head_beta_affine_compose_o4_strong {F B A w : Term} (hF : WHNFTrace F B) (hA : A.Closed)
    (hAff : (lexicalSites 0 B).length ≤ 1) (hO4 : O4StrongCert (B.instantiate A) w) :
    O4StrongCert (.app F A) w :=
  app_head_compose_o4_strong hF hA (affine_head_beta_expansion_o4_strong hF.scopedB hA hAff hO4)

/-- Application-head + combinator-duplicating `O4` composition: `F →_{whnf}^* λx. B` ⇒ `O4 (F C)` from `O4 (B[C/x])`! -/
theorem app_head_beta_dup_compose_o4 {F B w : Term} (C : DupCombinator) (hF : WHNFTrace F B)
    (hO4 : O4Cert (B.instantiate C.term) w) :
    O4Cert (.app F C.term) w :=
  app_head_compose_o4 hF C.closed (duplicating_head_beta_expansion_o4 C hF.scopedB hO4)

theorem app_head_beta_dup_compose_o4_strong {F B w : Term} (C : DupCombinator) (hF : WHNFTrace F B)
    (hO4 : O4StrongCert (B.instantiate C.term) w) :
    O4StrongCert (.app F C.term) w :=
  app_head_compose_o4_strong hF C.closed (duplicating_head_beta_expansion_o4_strong C hF.scopedB hO4)

/-- Head-evaluation body contexts `B` (`B.Scoped 1`) where an argument `A →_{whnf}^* λy. D` reduces cleanly
    after head-β without needing arbitrary non-combinator duplication:
    1. `var0`: `B = x` (`F →* I`, so `B[A/x] = A →* v = B[v/x]`),
    2. `erasing`: `x` unused in `B` (so `B[A/x] = B[v/x]`, even for diverging `A = Ω`!),
    3. `appArg C`: `B = x C` (`F →* λx. x C` for any closed `C`, so `B[A/x] = A C →* v C = B[v/x]`). -/
inductive HeadEvalContext : Term → Prop where
  | var0 : HeadEvalContext (.var 0)
  | erasing {B : Term} (hB : B.Scoped 1) (h0 : (lexicalSites 0 B).length = 0) : HeadEvalContext B
  | appArg {C : Term} (hC : C.Closed) : HeadEvalContext (.app (.var 0) C)

private theorem instantiate_eq_of_zero_sites {B X Y : Term} (hB : B.Scoped 1)
    (h0 : (lexicalSites 0 B).length = 0) :
    B.instantiate X = B.instantiate Y := by
  have go : ∀ (t : Term) (d : Nat) (σ₁ σ₂ : Nat → Term), t.Scoped (d + 1) →
      (lexicalSites d t).length = 0 →
      (∀ j, j < d + 1 → j ≠ d → σ₁ j = σ₂ j) →
      t.substitute σ₁ = t.substitute σ₂ := by
    intro t; induction t with
    | var j =>
      intro d σ₁ σ₂ hsc hlen hEq
      have hjd : j ≠ d := by intro h; subst h; simp [lexicalSites] at hlen
      exact hEq j hsc hjd
    | lam b ih =>
      intro d σ₁ σ₂ hsc hlen hEq
      simp only [Term.substitute]; congr 1
      apply ih (d + 1) _ _ hsc (by simpa [lexicalSites] using hlen)
      intro j hj hne
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [Term.liftSubst]
        rw [hEq j' (by omega) (by omega)]
    | app f a ihf iha =>
      intro d σ₁ σ₂ hsc hlen hEq
      simp only [lexicalSites, List.length_append, List.length_map] at hlen
      simp only [Term.substitute, ihf d σ₁ σ₂ hsc.1 (by omega) hEq, iha d σ₁ σ₂ hsc.2 (by omega) hEq]
  exact go B 0 _ _ hB h0 (fun j hj hne => by omega)

private theorem headEvalContext_affine {B : Term} (hCtx : HeadEvalContext B) :
    (lexicalSites 0 B).length ≤ 1 := by
  cases hCtx with
  | var0 => decide
  | erasing _ h0 => omega
  | @appArg C hC =>
    have hC0 : (lexicalSites 0 C).length = 0 := by
      have go : ∀ (t : Term) (d : Nat), t.Scoped d → (lexicalSites d t).length = 0 := by
        intro t; induction t with
        | var j =>
          intro d hsc; change j < d at hsc
          simp [lexicalSites, show j ≠ d by omega]
        | lam b ih => intro d hsc; simpa [lexicalSites] using ih (d + 1) hsc
        | app f a ihf iha => intro d hsc; simp [lexicalSites, ihf d hsc.1, iha d hsc.2]
      exact go C 0 hC
    simp [lexicalSites, hC0]

/-- **Parallel-Argument / Application-Context `O4` Composition (`app_context_o4_compose`)**:
    if `F` normalizes cleanly under `compareRequests` to a closed abstraction `λx. B` (`WHNFTrace F B`),
    `A` normalizes cleanly under `compareRequests` to `v = λy. D` (`WHNFTrace A D`),
    and `B` is in `HeadEvalContext` (identity, erasing, or head-application `x C`),
    then combining `ConsumerSim` + Section 3 + Track 32H's global `O1` Church-Rosser confluence
    derives `O4Cert (.app F A) w` directly from `O4Cert (B.instantiate (.lam D)) w`! -/
theorem app_context_o4_compose {F B A D w : Term}
    (hF : WHNFTrace F B) (hA : WHNFTrace A D) (hCtx : HeadEvalContext B)
    (hO4 : O4Cert (B.instantiate (.lam D)) w) :
    O4Cert (.app F A) w := by
  have hBody : O4Cert (B.instantiate A) w := by
    cases hCtx with
    | var0 =>
      obtain ⟨τA, fsA, stA, _, ψA, hτA, trA, _, _, hSimA⟩ := hA.witness
      exact O4Cert.of_trace_lift hA.closedF hA.reduces hO4 (fun tr => by
        obtain ⟨gs, z', _, trTail, _, _, hGr⟩ := hSimA.trace (addrMapHom hτA) tr
        exact ⟨_, z', trA.append trTail, hGr⟩)
    | erasing hB h0 =>
      rwa [instantiate_eq_of_zero_sites hB h0 (X := A) (Y := .lam D)]
    | @appArg C hC =>
      have hInstA : (Term.app (.var 0) C).instantiate A = .app A C := by
        simp only [Term.instantiate, Term.substitute, substitute_closed_eq hC]
      have hInstD : (Term.app (.var 0) C).instantiate (.lam D) = .app (.lam D) C := by
        simp only [Term.instantiate, Term.substitute, substitute_closed_eq hC]
      rw [hInstA]; rw [hInstD] at hO4
      exact app_head_compose_o4 hA hC hO4
  exact app_head_beta_affine_compose_o4 hF hA.closedF (headEvalContext_affine hCtx) hBody

/-- Strong (`FanFree`) version of `app_context_o4_compose`. -/
theorem app_context_o4_compose_strong {F B A D w : Term}
    (hF : WHNFTrace F B) (hA : WHNFTrace A D) (hCtx : HeadEvalContext B)
    (hO4 : O4StrongCert (B.instantiate (.lam D)) w) :
    O4StrongCert (.app F A) w := by
  have hBody : O4StrongCert (B.instantiate A) w := by
    cases hCtx with
    | var0 =>
      obtain ⟨τA, fsA, stA, _, ψA, hτA, trA, _, _, hSimA⟩ := hA.witness
      exact O4StrongCert.of_trace_lift hA.closedF hA.reduces hO4 (fun tr => by
        obtain ⟨gs, z', _, trTail, _, _, hGr⟩ := hSimA.trace (addrMapHom hτA) tr
        exact ⟨_, z', trA.append trTail, hGr⟩)
    | erasing hB h0 =>
      rwa [instantiate_eq_of_zero_sites hB h0 (X := A) (Y := .lam D)]
    | @appArg C hC =>
      have hInstA : (Term.app (.var 0) C).instantiate A = .app A C := by
        simp only [Term.instantiate, Term.substitute, substitute_closed_eq hC]
      have hInstD : (Term.app (.var 0) C).instantiate (.lam D) = .app (.lam D) C := by
        simp only [Term.instantiate, Term.substitute, substitute_closed_eq hC]
      rw [hInstA]; rw [hInstD] at hO4
      exact app_head_compose_o4_strong hA hC hO4
  exact app_head_beta_affine_compose_o4_strong hF hA.closedF (headEvalContext_affine hCtx) hBody

/-- Direct `F →_{whnf}^* I` application-context `O4` composition for ANY `O4`-certified argument `A`
    (works even when `A`'s normal form has forks, e.g., `A = C_2 C_2`, `C_2 C_3`, `C_3 C_2`!). -/
theorem app_context_id_o4_compose {F A v : Term} (hF : WHNFTrace F (.var 0)) (hA : O4Cert A v) :
    O4Cert (.app F A) v :=
  app_head_beta_affine_compose_o4 hF hA.closed (by decide) hA

theorem app_context_id_o4_compose_strong {F A v : Term} (hF : WHNFTrace F (.var 0)) (hA : O4StrongCert A v) :
    O4StrongCert (.app F A) v :=
  app_head_beta_affine_compose_o4_strong hF hA.closed (by decide) hA

/-- Direct erasing application-context `O4` composition: if `F →_{whnf}^* λx. B` with `x` unused in `B`
    (e.g. `F →_{whnf}^* K t`), then `O4Cert (.app F A) w` holds for ANY closed `A` — INCLUDING diverging `Ω`! -/
theorem app_context_erasing_o4_compose {F B A v w : Term} (hF : WHNFTrace F B)
    (h0 : (lexicalSites 0 B).length = 0) (hA : A.Closed) (hO4 : O4Cert (B.instantiate v) w) :
    O4Cert (.app F A) w := by
  rw [instantiate_eq_of_zero_sites hF.scopedB h0 (X := v) (Y := A)] at hO4
  exact app_head_beta_affine_compose_o4 hF hA (by omega) hO4

theorem app_context_erasing_o4_compose_strong {F B A v w : Term} (hF : WHNFTrace F B)
    (h0 : (lexicalSites 0 B).length = 0) (hA : A.Closed) (hO4 : O4StrongCert (B.instantiate v) w) :
    O4StrongCert (.app F A) w := by
  rw [instantiate_eq_of_zero_sites hF.scopedB h0 (X := v) (Y := A)] at hO4
  exact app_head_beta_affine_compose_o4_strong hF hA (by omega) hO4

/-- Sound computable WHNF trace runner for concrete `COMM`-bearing closed terms (zero `native_decide`,
    verified purely by Lean's kernel via `decide +kernel`!). -/
private def firstWHNFPair (g : Net Tag) (d : Nat) : Option (Nat × Nat × Tag × Tag) :=
  g.wires.findSome? fun (u, v) =>
    match u, v with
    | .port i 0, .port j 0 =>
      match g.nodes.lookup i, g.nodes.lookup j with
      | some a, some b =>
        if a.principal == .pos && b.principal == .neg && !(j == d && a != .lapp) then
          some (i, j, a, b)
        else if b.principal == .pos && a.principal == .neg && !(i == d && b != .lapp) then
          some (j, i, b, a)
        else none
      | _, _ => none
    | _, _ => none

private def runWHNFState : Nat → RefState → Nat → List Frame × RefState × Nat
  | 0, st, d => ([], st, d)
  | n + 1, st, d =>
    match firstWHNFPair st.net d with
    | none => ([], st, d)
    | some (i, j, a, b) =>
      if i ≠ j then
        let same := FrontCopyFanHistory.compareRequests st i j
        match nativeRhs same a b with
        | none => ([], st, d)
        | some rhs =>
          let ev := frameOf FrontCopyFanHistory.compareRequests st i j a b
          let d' := if j == d then st.net.nextId + 1 else d
          let st' : RefState := ⟨contract nativeSignature st.net i j a b rhs, ev :: st.past⟩
          let (fs, stFinal, dFinal) := runWHNFState n st' d'
          (ev :: fs, stFinal, dFinal)
      else ([], st, d)

private theorem firstWHNFPair_sound {g : Net Tag} {d i j : Nat} {a b : Tag}
    (h : firstWHNFPair g d = some (i, j, a, b)) :
    (i, a) ∈ g.nodes ∧ (j, b) ∈ g.nodes ∧
    a.principal = .pos ∧ b.principal = .neg ∧
    g.HasWire (.port i 0) (.port j 0) ∧
    (j = d → a = .lapp) := by
  have hLookMem : ∀ {ns : List (Nat × Tag)} {k : Nat} {tg : Tag},
      ns.lookup k = some tg → (k, tg) ∈ ns := by
    intro ns; induction ns with
    | nil => intro _ _ h; cases h
    | cons p ps ih =>
      intro k tg h; obtain ⟨k', tg'⟩ := p
      simp only [List.lookup] at h
      split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases h; exact .head _
      · exact .tail _ (ih h)
  obtain ⟨l₁, ⟨u, v⟩, l₂, hWiresEq, hres, _⟩ := List.findSome?_eq_some_iff.mp h
  have hw : (u, v) ∈ g.wires := by rw [hWiresEq]; exact List.mem_append_right _ (.head _)
  cases u with
  | pin _ => simp at hres
  | port p sp =>
    cases sp with
    | succ _ => simp at hres
    | zero =>
      cases v with
      | pin _ => simp at hres
      | port q sq =>
        cases sq with
        | succ _ => simp at hres
        | zero =>
          dsimp only at hres
          cases hp : g.nodes.lookup p with
          | none => rw [hp] at hres; cases hres
          | some tp =>
            rw [hp] at hres
            cases hq : g.nodes.lookup q with
            | none => rw [hq] at hres; cases hres
            | some tq =>
              rw [hq] at hres
              dsimp only at hres
              by_cases hc1 : (tp.principal == .pos && tq.principal == .neg && !(q == d && tp != .lapp)) = true
              · rw [if_pos hc1] at hres
                simp only [Option.some.injEq, Prod.mk.injEq] at hres
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
                  beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc1
                refine ⟨hLookMem hp, hLookMem hq, hc1.1.1, hc1.1.2, .inl hw, fun hjd => ?_⟩
                exact hc1.2.resolve_left (fun h => h hjd)
              · rw [if_neg hc1] at hres
                by_cases hc2 : (tq.principal == .pos && tp.principal == .neg && !(p == d && tq != .lapp)) = true
                · rw [if_pos hc2] at hres
                  simp only [Option.some.injEq, Prod.mk.injEq] at hres
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
                    beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hc2
                  refine ⟨hLookMem hq, hLookMem hp, hc2.1.1, hc2.1.2, .inr hw, fun hjd => ?_⟩
                  exact hc2.2.resolve_left (fun h => h hjd)
                · rw [if_neg hc2] at hres; cases hres

private theorem runWHNFState_sound (fuel : Nat) {st : RefState} {d : Nat}
    (wf : st.net.WellFormed nativeSignature [.neg]) :
    let res := runWHNFState fuel st d
    Trace (RefFire FrontCopyFanHistory.compareRequests) res.1 st res.2.1 ∧
    WHNFDiscipline d res.1 res.2.2 := by
  induction fuel generalizing st d with
  | zero => exact ⟨.nil, .nil d⟩
  | succ n ih =>
    dsimp only [runWHNFState]
    cases hfp : firstWHNFPair st.net d with
    | none => exact ⟨.nil, .nil d⟩
    | some quad =>
      obtain ⟨i, j, a, b⟩ := quad
      dsimp only
      split
      · rename_i hne
        cases hrule : nativeRhs (FrontCopyFanHistory.compareRequests st i j) a b with
        | none => exact ⟨.nil, .nil d⟩
        | some rhs =>
          dsimp only
          obtain ⟨hi, hj, ha, hb, hw, hok⟩ := firstWHNFPair_sound hfp
          have hLive : ActiveAt nativeSignature st.net i j a b := ⟨hne, hi, hj, ha, hb, hw⟩
          have hStep : RefFire FrontCopyFanHistory.compareRequests st
              (frameOf FrontCopyFanHistory.compareRequests st i j a b)
              ⟨contract nativeSignature st.net i j a b rhs,
                frameOf FrontCopyFanHistory.compareRequests st i j a b :: st.past⟩ :=
            RefFire.fire hLive hrule
          have wf' := hStep.wellFormed wf
          have ⟨hTr, hDisc⟩ := ih (d := if j == d then st.net.nextId + 1 else d) wf'
          have hDEq : (if (j == d) = true then st.net.nextId + 1 else d) =
              (if (frameOf FrontCopyFanHistory.compareRequests st i j a b).negativeId = d then
                (frameOf FrontCopyFanHistory.compareRequests st i j a b).before.nextId + 1 else d) := by
            by_cases hjd : j = d <;> simp [frameOf, hjd]
          refine ⟨.cons hStep hTr, .step (fun hjd => ?_) (hDEq ▸ hDisc)⟩
          exact hok hjd
      · exact ⟨.nil, .nil d⟩

private theorem mem_iff_of_nodup_subset_len_eq {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
      ∀ x, x ∈ l₂ ↔ x ∈ l₁ := by
  intro l₁; induction l₁ with
  | nil =>
    intro l₂ _ _ hlen x
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro l₂ hnd hsub hlen x
    obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hnd
    have haIn : a ∈ l₂ := hsub a (.head _)
    have hEraseSub : ∀ y ∈ as, y ∈ l₂.erase a := by
      intro y hy
      have hne : y ≠ a := fun h => haNot (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (.tail _ hy))
    have hEraseLen : as.length = (l₂.erase a).length := by
      rw [List.length_erase_of_mem haIn]; simp only [List.length_cons] at hlen; omega
    have hRec := ih hasNd hEraseSub hEraseLen
    by_cases hxa : x = a
    · subst hxa; exact ⟨fun _ => .head _, fun _ => haIn⟩
    · rw [← List.mem_erase_of_ne hxa, hRec x, List.mem_cons]
      exact ⟨fun h => .inr h, fun h => h.resolve_left hxa⟩

/-- Kernel-checked `WHNFTrace F (.var 0)` builder (`F →_{whnf}^* idTerm`) for any closed `COMM`-bearing `F`! -/
theorem whnfTrace_of_run_id (F : Term) (fuel lamId : Nat)
    (hF : F.Closed) (hRed : F.Reduces idTerm)
    (hCheck :
      (let res := runWHNFState fuel (refInit allLAPP F) 0
       let g := res.2.1.net
       let dF := res.2.2
       (dF != lamId) &&
       (g.nodes == [(lamId, .lam), (dF, .nfrcNeg)] || g.nodes == [(dF, .nfrcNeg), (lamId, .lam)]) &&
       (g.wires.any (fun w => w == (.pin 0, .port dF 1) || w == (.port dF 1, .pin 0))) &&
       (g.wires.any (fun w => w == (.port dF 0, .port lamId 0) || w == (.port lamId 0, .port dF 0))) &&
       (g.wires.any (fun w => w == (.port lamId 1, .port lamId 2) || w == (.port lamId 2, .port lamId 1)))) = true) :
    WHNFTrace F (.var 0) := by
  have wf0 := compileRoot_wellFormed allLAPP F hF
  obtain ⟨hTr, hDisc⟩ := runWHNFState_sound fuel (st := refInit allLAPP F) (d := 0) wf0
  let res := runWHNFState fuel (refInit allLAPP F) 0
  let stF := res.2.1
  let dF := res.2.2
  have wfF := reference_compiled_wellFormed hF hTr.steps
  have wfId := compileRoot_wellFormed allLAPP idTerm idTerm_closed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at hCheck
  obtain ⟨⟨⟨⟨hNe, hNodesEq⟩, ⟨w1, hw1, hEq1⟩⟩, ⟨w2, hw2, hEq2⟩⟩, ⟨w3, hw3, hEq3⟩⟩ := hCheck
  change dF ≠ lamId at hNe
  obtain ⟨ψ, hψ⟩ := ResidualAllocation.extend_names [0, 1] id (fun m => if m = 0 then dF else lamId)
    (by decide) (by simp [hNe])
  have hψ0 : ψ.name 0 = dF := hψ 0 (by decide)
  have hψ1 : ψ.name 1 = lamId := hψ 1 (by decide)
  have hNodes : ∀ m tg, (m, tg) ∈ (compileRoot allLAPP idTerm).nodes ↔ (ψ.name m, tg) ∈ stF.net.nodes := by
    intro m tg
    have hIdN : (compileRoot allLAPP idTerm).nodes = [(0, .nfrcNeg), (1, .lam)] := rfl
    rw [hIdN]
    rcases hNodesEq with hN | hN <;> rw [hN]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inr ⟨hψ0, rfl⟩
        · exact .inl ⟨hψ1, rfl⟩
      · rintro (⟨h1, rfl⟩ | ⟨h0, rfl⟩)
        · exact .inr ⟨ψ.injective (h1.trans hψ1.symm), rfl⟩
        · exact .inl ⟨ψ.injective (h0.trans hψ0.symm), rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl ⟨hψ0, rfl⟩
        · exact .inr ⟨hψ1, rfl⟩
      · rintro (⟨h0, rfl⟩ | ⟨h1, rfl⟩)
        · exact .inl ⟨ψ.injective (h0.trans hψ0.symm), rfl⟩
        · exact .inr ⟨ψ.injective (h1.trans hψ1.symm), rfl⟩
  have hW1 : stF.net.HasWire (.pin 0) (.port dF 1) := by
    rcases hEq1 with rfl | rfl
    · exact .inl hw1
    · exact .inr hw1
  have hW2 : stF.net.HasWire (.port dF 0) (.port lamId 0) := by
    rcases hEq2 with rfl | rfl
    · exact .inl hw2
    · exact .inr hw2
  have hW3 : stF.net.HasWire (.port lamId 1) (.port lamId 2) := by
    rcases hEq3 with rfl | rfl
    · exact .inl hw3
    · exact .inr hw3
  have hWires : ∀ x y, (compileRoot allLAPP idTerm).HasWire x y →
      stF.net.HasWire (renameEndpoint ψ.name x) (renameEndpoint ψ.name y) := by
    have hIdW : (compileRoot allLAPP idTerm).wires =
        [(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 1, .port 1 2)] := rfl
    intro x y hxy
    rcases hxy with hm | hm <;> rw [hIdW] at hm <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [renameEndpoint, hψ0] using hW1
      · simpa [renameEndpoint, hψ0, hψ1] using hW2
      · simpa [renameEndpoint, hψ1] using hW3
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [renameEndpoint, hψ0] using hW1.symm
      · simpa [renameEndpoint, hψ0, hψ1] using hW2.symm
      · simpa [renameEndpoint, hψ1] using hW3.symm
  refine ⟨hF, idTerm_closed, hRed, id, res.1, stF, dF, ψ, fun _ _ h => h, hTr, hDisc, hψ0,
    wfId, wfF, hNodes, hWires,
    base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) idTerm_closed (k := 0) .nil,
    base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hF hTr.steps,
    fun _ _ _ _ _ _ => trivial, fun m tg hm hfan => ?_⟩
  exfalso
  have hIdN : (refInit allLAPP (.lam (.var 0))).net.nodes = [(0, .nfrcNeg), (1, .lam)] := rfl
  rw [hIdN] at hm; simp at hm
  rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hfan with | inl h => cases h | inr h => cases h

/-- Kernel-checked `WHNFTrace F (.lam (.var 1))` builder (`F →_{whnf}^* kTerm`) for any closed `COMM`-bearing `F`! -/
theorem whnfTrace_of_run_k (F : Term) (fuel l1 l2 e3 : Nat)
    (hF : F.Closed) (hRed : F.Reduces kTerm)
    (hCheck :
      (let res := runWHNFState fuel (refInit allLAPP F) 0
       let g := res.2.1.net
       let dF := res.2.2
       (dF != l1 && dF != l2 && dF != e3 && l1 != l2 && l1 != e3 && l2 != e3) &&
       (g.nodes.length == 4) &&
       (g.nodes.any (fun p => p == (dF, Tag.nfrcNeg))) &&
       (g.nodes.any (fun p => p == (l1, Tag.lam))) &&
       (g.nodes.any (fun p => p == (l2, Tag.lam))) &&
       (g.nodes.any (fun p => p == (e3, Tag.eraNeg))) &&
       (g.wires.any (fun w => w == (.pin 0, .port dF 1) || w == (.port dF 1, .pin 0))) &&
       (g.wires.any (fun w => w == (.port dF 0, .port l1 0) || w == (.port l1 0, .port dF 0))) &&
       (g.wires.any (fun w => w == (.port l1 2, .port l2 0) || w == (.port l2 0, .port l1 2))) &&
       (g.wires.any (fun w => w == (.port l2 1, .port e3 0) || w == (.port e3 0, .port l2 1))) &&
       (g.wires.any (fun w => w == (.port l1 1, .port l2 2) || w == (.port l2 2, .port l1 1)))) = true) :
    WHNFTrace F (.lam (.var 1)) := by
  have wf0 := compileRoot_wellFormed allLAPP F hF
  obtain ⟨hTr, hDisc⟩ := runWHNFState_sound fuel (st := refInit allLAPP F) (d := 0) wf0
  let res := runWHNFState fuel (refInit allLAPP F) 0
  let stF := res.2.1
  let dF := res.2.2
  have wfF := reference_compiled_wellFormed hF hTr.steps
  have wfK := compileRoot_wellFormed allLAPP kTerm kTerm_closed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at hCheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hLen⟩,
    ⟨_, hm0, hEq0⟩⟩, ⟨_, hm1, hEq1n⟩⟩, ⟨_, hm2, hEq2n⟩⟩, ⟨_, hm3, hEq3n⟩⟩,
    ⟨w1, hw1, hEq1⟩⟩, ⟨w2, hw2, hEq2⟩⟩, ⟨w3, hw3, hEq3⟩⟩, ⟨w4, hw4, hEq4⟩⟩, ⟨w5, hw5, hEq5⟩⟩ := hCheck
  subst hEq0; subst hEq1n; subst hEq2n; subst hEq3n
  change dF ≠ l1 at h01; change dF ≠ l2 at h02; change dF ≠ e3 at h03
  change stF.net.nodes.length = 4 at hLen
  let dstK : Nat → Nat := fun m => if m = 0 then dF else if m = 1 then l1 else if m = 2 then l2 else e3
  obtain ⟨ψ, hψ⟩ := ResidualAllocation.extend_names [0, 1, 2, 3] id dstK
    (by decide) (by simp [dstK, h01, h02, h03, h12, h13, h23])
  have hψ0 : ψ.name 0 = dF := hψ 0 (by decide)
  have hψ1 : ψ.name 1 = l1 := hψ 1 (by decide)
  have hψ2 : ψ.name 2 = l2 := hψ 2 (by decide)
  have hψ3 : ψ.name 3 = e3 := hψ 3 (by decide)
  have hSub4 : ∀ p ∈ [(dF, Tag.nfrcNeg), (l1, .lam), (l2, .lam), (e3, .eraNeg)], p ∈ stF.net.nodes := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hMemF : ∀ p, p ∈ stF.net.nodes ↔ p ∈ [(dF, Tag.nfrcNeg), (l1, .lam), (l2, .lam), (e3, .eraNeg)] := by
    have hNd4 : ([(dF, Tag.nfrcNeg), (l1, .lam), (l2, .lam), (e3, .eraNeg)] : List (Nat × Tag)).Nodup := by
      simp [h01, h02, h03, h12, h13, h23]
    exact mem_iff_of_nodup_subset_len_eq hNd4 hSub4 (by simp [hLen])
  have hNodes : ∀ m tg, (m, tg) ∈ (compileRoot allLAPP kTerm).nodes ↔ (ψ.name m, tg) ∈ stF.net.nodes := by
    have hKN : (compileRoot allLAPP kTerm).nodes = [(0, .nfrcNeg), (1, .lam), (2, .lam), (3, .eraNeg)] := rfl
    intro m tg; rw [hKN, hMemF]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨hψ0, rfl⟩
      · exact .inr (.inl ⟨hψ1, rfl⟩)
      · exact .inr (.inr (.inl ⟨hψ2, rfl⟩))
      · exact .inr (.inr (.inr ⟨hψ3, rfl⟩))
    · rintro (⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩)
      · exact .inl ⟨ψ.injective (h0.trans hψ0.symm), rfl⟩
      · exact .inr (.inl ⟨ψ.injective (h1.trans hψ1.symm), rfl⟩)
      · exact .inr (.inr (.inl ⟨ψ.injective (h2.trans hψ2.symm), rfl⟩))
      · exact .inr (.inr (.inr ⟨ψ.injective (h3.trans hψ3.symm), rfl⟩))
  have hW1 : stF.net.HasWire (.pin 0) (.port dF 1) := by
    rcases hEq1 with rfl | rfl
    · exact .inl hw1
    · exact .inr hw1
  have hW2 : stF.net.HasWire (.port dF 0) (.port l1 0) := by
    rcases hEq2 with rfl | rfl
    · exact .inl hw2
    · exact .inr hw2
  have hW3 : stF.net.HasWire (.port l1 2) (.port l2 0) := by
    rcases hEq3 with rfl | rfl
    · exact .inl hw3
    · exact .inr hw3
  have hW4 : stF.net.HasWire (.port l2 1) (.port e3 0) := by
    rcases hEq4 with rfl | rfl
    · exact .inl hw4
    · exact .inr hw4
  have hW5 : stF.net.HasWire (.port l1 1) (.port l2 2) := by
    rcases hEq5 with rfl | rfl
    · exact .inl hw5
    · exact .inr hw5
  have hWires : ∀ x y, (compileRoot allLAPP kTerm).HasWire x y →
      stF.net.HasWire (renameEndpoint ψ.name x) (renameEndpoint ψ.name y) := by
    have hKW : (compileRoot allLAPP kTerm).wires =
        [(.pin 0, .port 0 1), (.port 0 0, .port 1 0), (.port 1 2, .port 2 0),
         (.port 2 1, .port 3 0), (.port 1 1, .port 2 2)] := rfl
    intro x y hxy
    rcases hxy with hm | hm <;> rw [hKW] at hm <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [renameEndpoint, hψ0] using hW1
      · simpa [renameEndpoint, hψ0, hψ1] using hW2
      · simpa [renameEndpoint, hψ1, hψ2] using hW3
      · simpa [renameEndpoint, hψ2, hψ3] using hW4
      · simpa [renameEndpoint, hψ1, hψ2] using hW5
    · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [renameEndpoint, hψ0] using hW1.symm
      · simpa [renameEndpoint, hψ0, hψ1] using hW2.symm
      · simpa [renameEndpoint, hψ1, hψ2] using hW3.symm
      · simpa [renameEndpoint, hψ2, hψ3] using hW4.symm
      · simpa [renameEndpoint, hψ1, hψ2] using hW5.symm
  refine ⟨hF, kTerm_closed, hRed, id, res.1, stF, dF, ψ, fun _ _ h => h, hTr, hDisc, hψ0,
    wfK, wfF, hNodes, hWires,
    base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) kTerm_closed (k := 0) .nil,
    base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) hF hTr.steps,
    fun _ _ _ _ _ _ => trivial, fun m tg hm hfan => ?_⟩
  exfalso
  have hKN : (refInit allLAPP (.lam (.lam (.var 1)))).net.nodes = [(0, .nfrcNeg), (1, .lam), (2, .lam), (3, .eraNeg)] := rfl
  rw [hKN] at hm; simp at hm
  rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hfan with | inl h => cases h | inr h => cases h

/-! ## Section 6: Concrete `COMM`-Bearing Seeds & Infinite Multi-Step β-Expansion `O4` Families -/

/-- Bounded leftmost-outermost standard-β evaluator (sound against `Term.Reduces`). -/
private def runBeta : Nat → Term → Term
  | 0, t => t
  | n + 1, t =>
    match t.nextBeta with
    | none => t
    | some t' => runBeta n t'

private theorem runBeta_reduces (fuel : Nat) (t : Term) : t.Reduces (runBeta fuel t) := by
  induction fuel generalizing t with
  | zero => exact .refl t
  | succ n ih =>
    dsimp only [runBeta]
    cases h : t.nextBeta with
    | none => exact .refl t
    | some t' => exact .step (Term.nextBeta_sound h) (ih t')

/-- Computable active-pair finder on a bare interaction net (zero `native_decide`). -/
private def firstActivePair (g : Net Tag) : Option (Nat × Nat × Tag × Tag) :=
  g.wires.findSome? fun (u, v) =>
    match u, v with
    | .port i 0, .port j 0 =>
      match g.nodes.lookup i, g.nodes.lookup j with
      | some a, some b =>
        if a.principal == .pos && b.principal == .neg then some (i, j, a, b)
        else if b.principal == .pos && a.principal == .neg then some (j, i, b, a)
        else none
      | _, _ => none
    | _, _ => none

/-- Bounded full-reduction runner under `FrontCopyFanHistory.compareRequests`. -/
private def runFullState : Nat → RefState → List Frame × RefState
  | 0, st => ([], st)
  | n + 1, st =>
    match firstActivePair st.net with
    | none => ([], st)
    | some (i, j, a, b) =>
      if i ≠ j then
        let same := FrontCopyFanHistory.compareRequests st i j
        match nativeRhs same a b with
        | none => ([], st)
        | some rhs =>
          let ev := frameOf FrontCopyFanHistory.compareRequests st i j a b
          let st' : RefState := ⟨contract nativeSignature st.net i j a b rhs, ev :: st.past⟩
          let (fs, stFinal) := runFullState n st'
          (ev :: fs, stFinal)
      else ([], st)

private theorem firstActivePair_sound {g : Net Tag} {i j : Nat} {a b : Tag}
    (h : firstActivePair g = some (i, j, a, b)) :
    (i, a) ∈ g.nodes ∧ (j, b) ∈ g.nodes ∧
    a.principal = .pos ∧ b.principal = .neg ∧
    g.HasWire (.port i 0) (.port j 0) := by
  have hLookMem : ∀ {ns : List (Nat × Tag)} {k : Nat} {tg : Tag},
      ns.lookup k = some tg → (k, tg) ∈ ns := by
    intro ns; induction ns with
    | nil => intro _ _ h; cases h
    | cons p ps ih =>
      intro k tg h; obtain ⟨k', tg'⟩ := p
      simp only [List.lookup] at h
      split at h
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases h; exact .head _
      · exact .tail _ (ih h)
  obtain ⟨l₁, ⟨u, v⟩, l₂, hWiresEq, hres, _⟩ := List.findSome?_eq_some_iff.mp h
  have hw : (u, v) ∈ g.wires := by rw [hWiresEq]; exact List.mem_append_right _ (.head _)
  cases u with
  | pin _ => simp at hres
  | port p sp =>
    cases sp with
    | succ _ => simp at hres
    | zero =>
      cases v with
      | pin _ => simp at hres
      | port q sq =>
        cases sq with
        | succ _ => simp at hres
        | zero =>
          dsimp only at hres
          cases hp : g.nodes.lookup p with
          | none => rw [hp] at hres; cases hres
          | some tp =>
            rw [hp] at hres
            cases hq : g.nodes.lookup q with
            | none => rw [hq] at hres; cases hres
            | some tq =>
              rw [hq] at hres
              dsimp only at hres
              by_cases hc1 : (tp.principal == .pos && tq.principal == .neg) = true
              · rw [if_pos hc1] at hres
                simp only [Option.some.injEq, Prod.mk.injEq] at hres
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
                simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                exact ⟨hLookMem hp, hLookMem hq, hc1.1, hc1.2, .inl hw⟩
              · rw [if_neg hc1] at hres
                by_cases hc2 : (tq.principal == .pos && tp.principal == .neg) = true
                · rw [if_pos hc2] at hres
                  simp only [Option.some.injEq, Prod.mk.injEq] at hres
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hres
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                  exact ⟨hLookMem hq, hLookMem hp, hc2.1, hc2.2, .inr hw⟩
                · rw [if_neg hc2] at hres; cases hres

private theorem lookup_of_nodup_mem {ns : List (Nat × Tag)} (hnd : (ns.map Prod.fst).Nodup)
    {k : Nat} {tg : Tag} (hm : (k, tg) ∈ ns) : ns.lookup k = some tg := by
  induction ns with
  | nil => cases hm
  | cons p ps ih =>
    obtain ⟨k', tg'⟩ := p
    obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp hnd
    simp only [List.lookup]
    rcases List.mem_cons.mp hm with hEq | hTail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : k ≠ k' := fun h => hNot (h ▸ List.mem_map.mpr ⟨(k, tg), hTail, rfl⟩)
      simp only [beq_eq_false_iff_ne.mpr hne]
      exact ih hRest hTail

private theorem noActivePair_of_firstActivePair_none {g : Net Tag}
    (wf : g.WellFormed nativeSignature [.neg])
    (hNone : firstActivePair g = none) :
    NoActivePair nativeSignature g := by
  have hNd := ReachableNodeIds.of_wellFormed wf
  have hAll := List.findSome?_eq_none_iff.mp hNone
  intro i j a b live
  obtain ⟨_, hi, hj, ha, hb, hw⟩ := live
  change a.principal = .pos at ha
  change b.principal = .neg at hb
  have hli := lookup_of_nodup_mem hNd hi
  have hlj := lookup_of_nodup_mem hNd hj
  rcases hw with hm | hm
  · have hstep := hAll (.port i 0, .port j 0) hm
    dsimp only at hstep
    rw [hli, hlj] at hstep
    simp [ha, hb] at hstep
  · have hstep := hAll (.port j 0, .port i 0) hm
    dsimp only at hstep
    rw [hlj, hli] at hstep
    simp [ha, hb] at hstep

private theorem runFullState_sound (fuel : Nat) {st : RefState}
    (wf : st.net.WellFormed nativeSignature [.neg]) :
    let res := runFullState fuel st
    Trace (RefFire FrontCopyFanHistory.compareRequests) res.1 st res.2 := by
  induction fuel generalizing st with
  | zero => exact .nil
  | succ n ih =>
    dsimp only [runFullState]
    cases hfp : firstActivePair st.net with
    | none => exact .nil
    | some quad =>
      obtain ⟨i, j, a, b⟩ := quad
      dsimp only
      split
      · rename_i hne
        cases hrule : nativeRhs (FrontCopyFanHistory.compareRequests st i j) a b with
        | none => exact .nil
        | some rhs =>
          dsimp only
          obtain ⟨hi, hj, ha, hb, hw⟩ := firstActivePair_sound hfp
          have hLive : ActiveAt nativeSignature st.net i j a b := ⟨hne, hi, hj, ha, hb, hw⟩
          have hStep : RefFire FrontCopyFanHistory.compareRequests st
              (frameOf FrontCopyFanHistory.compareRequests st i j a b)
              ⟨contract nativeSignature st.net i j a b rhs,
                frameOf FrontCopyFanHistory.compareRequests st i j a b :: st.past⟩ :=
            RefFire.fire hLive hrule
          exact .cons hStep (ih (hStep.wellFormed wf))
      · exact .nil

/-- Kernel-checked `O4Cert t nf` builder for any concrete closed term (pure `decide +kernel`,
    zero `native_decide`). -/
theorem o4Cert_of_run (t nf : Term) (betaFuel netFuel readFuel : Nat)
    (ht : t.Closed)
    (hCheck :
      ((runBeta betaFuel t == nf) && nf.normal &&
       (let z := (runFullState netFuel (refInit allLAPP t)).2
        (firstActivePair z.net).isNone &&
        z.net.nodes.all (fun p => p.2 != .dupPos) &&
        (Readback.readAt z.net readFuel [] (.pin 0) == some nf))) = true) :
    O4Cert t nf := by
  have wf0 := compileRoot_wellFormed allLAPP t ht
  have hTr := runFullState_sound netFuel (st := refInit allLAPP t) wf0
  let res := runFullState netFuel (refInit allLAPP t)
  let z := res.2
  have wfZ := reference_compiled_wellFormed ht hTr.steps
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true, bne_iff_ne] at hCheck
  obtain ⟨⟨hBetaEq, hNorm⟩, ⟨hNone, hDpf⟩, hRead⟩ := hCheck
  refine ⟨ht, ⟨hBetaEq ▸ runBeta_reduces betaFuel t, hNorm⟩, res.1, z, hTr,
    noActivePair_of_firstActivePair_none wfZ hNone,
    fun id hm => hDpf (id, .dupPos) hm rfl,
    ⟨readFuel, hRead⟩⟩

/-- Kernel-checked strong (`FanFree`) `O4StrongCert t nf` builder (pure `decide +kernel`). -/
theorem o4StrongCert_of_run (t nf : Term) (betaFuel netFuel readFuel : Nat)
    (ht : t.Closed)
    (hCheck :
      ((runBeta betaFuel t == nf) && nf.normal &&
       (let z := (runFullState netFuel (refInit allLAPP t)).2
        (firstActivePair z.net).isNone &&
        z.net.nodes.all (fun p => p.2 != .dupPos && p.2 != .dupNeg) &&
        (Readback.readAt z.net readFuel [] (.pin 0) == some nf))) = true) :
    O4StrongCert t nf := by
  have wf0 := compileRoot_wellFormed allLAPP t ht
  have hTr := runFullState_sound netFuel (st := refInit allLAPP t) wf0
  let res := runFullState netFuel (refInit allLAPP t)
  let z := res.2
  have wfZ := reference_compiled_wellFormed ht hTr.steps
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true, bne_iff_ne] at hCheck
  obtain ⟨⟨hBetaEq, hNorm⟩, ⟨hNone, hFF⟩, hRead⟩ := hCheck
  refine ⟨ht, ⟨hBetaEq ▸ runBeta_reduces betaFuel t, hNorm⟩, res.1, z, hTr,
    noActivePair_of_firstActivePair_none wfZ hNone,
    fun id tg hm => hFF (id, tg) hm,
    ⟨readFuel, hRead⟩⟩

/-! ### Section 6A: Kernel-Verified `COMM`-Bearing Base Seeds -/

theorem o4_strong_id : O4StrongCert idTerm idTerm :=
  o4StrongCert_of_run idTerm idTerm 1 2 5 idTerm_closed (by decide +kernel)

theorem o4_strong_k : O4StrongCert kTerm kTerm :=
  o4StrongCert_of_run kTerm kTerm 1 4 8 kTerm_closed (by decide +kernel)

theorem o4_strong_lam_id : O4StrongCert (.lam idTerm) (.lam idTerm) :=
  o4StrongCert_of_run (.lam idTerm) (.lam idTerm) 1 5 8 (scoped_mono (e := 1) idTerm_closed (by decide)) (by decide +kernel)

theorem o4_church2 : O4Cert (church 2) (church 2) :=
  o4Cert_of_run (church 2) (church 2) 1 10 15 (church_closed 2) (by decide +kernel)

/-- `C_2 C_2 → church 4` (`2` genuine `COMM`s, `6` `ANN`s, `47` steps). -/
theorem o4_c2_c2 : O4Cert (churchExp 2 2) (church 4) :=
  o4Cert_of_run (churchExp 2 2) (church 4) 30 47 25 (churchExp_closed 2 2) (by decide +kernel)

/-- `C_2 C_3 → church 9` (`6` genuine `COMM`s, `12` `ANN`s, `89` steps). -/
theorem o4_c2_c3 : O4Cert (churchExp 2 3) (church 9) :=
  o4Cert_of_run (churchExp 2 3) (church 9) 50 89 40 (churchExp_closed 2 3) (by decide +kernel)

/-- `C_3 C_2 → church 8` (`6` genuine `COMM`s, `18` `ANN`s, `114` steps). -/
theorem o4_c3_c2 : O4Cert (churchExp 3 2) (church 8) :=
  o4Cert_of_run (churchExp 3 2) (church 8) 50 114 40 (churchExp_closed 3 2) (by decide +kernel)

/-- `(C_2 C_2) I → I` (`FanFree`, `2` genuine `COMM`s, `9` `ANN`s, `47` steps). -/
theorem o4_strong_c2_c2_id : O4StrongCert (.app (churchExp 2 2) idTerm) idTerm :=
  o4StrongCert_of_run (.app (churchExp 2 2) idTerm) idTerm 40 47 20
    ⟨churchExp_closed 2 2, idTerm_closed⟩ (by decide +kernel)

/-- `(C_2 C_3) I → I` (`FanFree`, `6` genuine `COMM`s, `20` `ANN`s, `89` steps). -/
theorem o4_strong_c2_c3_id : O4StrongCert (.app (churchExp 2 3) idTerm) idTerm :=
  o4StrongCert_of_run (.app (churchExp 2 3) idTerm) idTerm 60 89 20
    ⟨churchExp_closed 2 3, idTerm_closed⟩ (by decide +kernel)

/-- `(C_3 C_2) I → I` (`FanFree`, `6` genuine `COMM`s, `25` `ANN`s, `114` steps). -/
theorem o4_strong_c3_c2_id : O4StrongCert (.app (churchExp 3 2) idTerm) idTerm :=
  o4StrongCert_of_run (.app (churchExp 3 2) idTerm) idTerm 60 114 20
    ⟨churchExp_closed 3 2, idTerm_closed⟩ (by decide +kernel)

/-- Kernel-checked `COMM`-bearing `WHNFTrace` seeds for `app_context_o4_compose`. -/
theorem whnf_c2_c2_id_id : WHNFTrace (.app (.app (churchExp 2 2) idTerm) idTerm) (.var 0) :=
  whnfTrace_of_run_id (.app (.app (churchExp 2 2) idTerm) idTerm) 47 15
    ⟨⟨churchExp_closed 2 2, idTerm_closed⟩, idTerm_closed⟩
    (by rw [show idTerm = runBeta 45 (.app (.app (churchExp 2 2) idTerm) idTerm) by decide +kernel]
        exact runBeta_reduces 45 _)
    (by decide +kernel)

theorem whnf_c2_c3_id_id : WHNFTrace (.app (.app (churchExp 2 3) idTerm) idTerm) (.var 0) :=
  whnfTrace_of_run_id (.app (.app (churchExp 2 3) idTerm) idTerm) 89 17
    ⟨⟨churchExp_closed 2 3, idTerm_closed⟩, idTerm_closed⟩
    (by rw [show idTerm = runBeta 65 (.app (.app (churchExp 2 3) idTerm) idTerm) by decide +kernel]
        exact runBeta_reduces 65 _)
    (by decide +kernel)

theorem whnf_c3_c2_id_id : WHNFTrace (.app (.app (churchExp 3 2) idTerm) idTerm) (.var 0) :=
  whnfTrace_of_run_id (.app (.app (churchExp 3 2) idTerm) idTerm) 114 17
    ⟨⟨churchExp_closed 3 2, idTerm_closed⟩, idTerm_closed⟩
    (by rw [show idTerm = runBeta 65 (.app (.app (churchExp 3 2) idTerm) idTerm) by decide +kernel]
        exact runBeta_reduces 65 _)
    (by decide +kernel)

theorem whnf_c2_c2_id_k : WHNFTrace (.app (.app (churchExp 2 2) idTerm) kTerm) (.lam (.var 1)) :=
  whnfTrace_of_run_k (.app (.app (churchExp 2 2) idTerm) kTerm) 47 15 16 17
    ⟨⟨churchExp_closed 2 2, idTerm_closed⟩, kTerm_closed⟩
    (by rw [show kTerm = runBeta 45 (.app (.app (churchExp 2 2) idTerm) kTerm) by decide +kernel]
        exact runBeta_reduces 45 _)
    (by decide +kernel)

/-! ### Section 6B: Infinite Multi-Step β-Expansion `O4` Families (`∀ m : Nat`) -/

private theorem lexicalSites_zero_of_closed {t : Term} (ht : t.Closed) :
    (lexicalSites 0 t).length = 0 := by
  have go : ∀ (u : Term) (d : Nat), u.Scoped d → (lexicalSites d u).length = 0 := by
    intro u; induction u with
    | var j => intro d hsc; change j < d at hsc; simp [lexicalSites, show j ≠ d by omega]
    | lam b ih => intro d hsc; simpa [lexicalSites] using ih (d + 1) hsc
    | app f a ihf iha => intro d hsc; simp [lexicalSites, ihf d hsc.1, iha d hsc.2]
  exact go t 0 ht

/-- **Family A**: Depth-`m` linear identity wrapper tower `I^m t = (λx. x) (... ((λx. x) t))`. -/
def linearTower (m : Nat) (t : Term) : Term := iterWrap idTerm m t

theorem linearTower_chain {t : Term} (ht : t.Closed) (m : Nat) :
    AdmissibleExpChain (linearTower m t) t := by
  induction m with
  | zero => exact .refl t
  | succ m ih =>
    have hStep : AdmissibleExpStep (linearTower (m + 1) t) (linearTower m t) := by
      have hInst : (Term.var 0).instantiate (linearTower m t) = linearTower m t := rfl
      simpa [linearTower, iterWrap, idTerm, hInst] using
        AdmissibleExpStep.affine (M := .var 0) (N := linearTower m t)
          (Nat.zero_lt_succ 0) (iterWrap_closed idTerm_closed ht m) (by decide)
    exact .step hStep ih

theorem o4_linearTower {t v : Term} (h : O4Cert t v) (m : Nat) : O4Cert (linearTower m t) v :=
  iterated_expansion_o4 (linearTower_chain h.closed m) h

theorem o4_strong_linearTower {t v : Term} (h : O4StrongCert t v) (m : Nat) :
    O4StrongCert (linearTower m t) v :=
  iterated_expansion_o4_strong (linearTower_chain h.closed m) h

theorem o4_linearTower_c2_c2 (m : Nat) : O4Cert (linearTower m (churchExp 2 2)) (church 4) :=
  o4_linearTower o4_c2_c2 m

theorem o4_linearTower_c2_c3 (m : Nat) : O4Cert (linearTower m (churchExp 2 3)) (church 9) :=
  o4_linearTower o4_c2_c3 m

theorem o4_linearTower_c3_c2 (m : Nat) : O4Cert (linearTower m (churchExp 3 2)) (church 8) :=
  o4_linearTower o4_c3_c2 m

theorem o4_strong_linearTower_c2_c2_id (m : Nat) :
    O4StrongCert (linearTower m (.app (churchExp 2 2) idTerm)) idTerm :=
  o4_strong_linearTower o4_strong_c2_c2_id m

/-- **Family B**: Depth-`m` `K`-erasing dead-redex `Ω` wrapper tower
    `omegaTower m t = (λx. ... (λx. t) Ω ...) Ω`. Every layer introduces a diverging `Ω`
    operand that optimal neededness must skip in `O4`! -/
def omegaTower : Nat → Term → Term
  | 0, t => t
  | m + 1, t => .app (.lam (omegaTower m t)) omegaTerm

theorem omegaTower_closed {t : Term} (ht : t.Closed) (m : Nat) : (omegaTower m t).Closed := by
  induction m with
  | zero => exact ht
  | succ m ih => exact ⟨scoped_mono (e := 1) ih (by decide), omegaTerm_closed⟩

theorem omegaTower_chain {t : Term} (ht : t.Closed) (m : Nat) :
    AdmissibleExpChain (omegaTower m t) t := by
  induction m with
  | zero => exact .refl t
  | succ m ih =>
    have hCm := omegaTower_closed ht m
    have hInst : (omegaTower m t).instantiate omegaTerm = omegaTower m t :=
      substitute_closed_eq hCm _
    have hStep : AdmissibleExpStep (omegaTower (m + 1) t) (omegaTower m t) := by
      have h0 := AdmissibleExpStep.affine (M := omegaTower m t) (N := omegaTerm)
        (scoped_mono (e := 1) hCm (by decide)) omegaTerm_closed
        (by rw [lexicalSites_zero_of_closed hCm]; decide)
      rwa [hInst] at h0
    exact .step hStep ih

/-- **Optimal Neededness Skips Diverging `Ω` in `O4`**: for ANY `O4`-certified `t →* v` and ANY
    depth `m : Nat`, wrapping `t` inside `m` layers of `K`-erasing diverging `Ω` redexes preserves
    `O4Cert` (and `O4StrongCert`) with exact normal form `v`! -/
theorem o4_omegaTower {t v : Term} (h : O4Cert t v) (m : Nat) : O4Cert (omegaTower m t) v :=
  iterated_expansion_o4 (omegaTower_chain h.closed m) h

theorem o4_strong_omegaTower {t v : Term} (h : O4StrongCert t v) (m : Nat) :
    O4StrongCert (omegaTower m t) v :=
  iterated_expansion_o4_strong (omegaTower_chain h.closed m) h

theorem o4_omegaTower_c2_c2 (m : Nat) : O4Cert (omegaTower m (churchExp 2 2)) (church 4) :=
  o4_omegaTower o4_c2_c2 m

theorem o4_omegaTower_c2_c3 (m : Nat) : O4Cert (omegaTower m (churchExp 2 3)) (church 9) :=
  o4_omegaTower o4_c2_c3 m

theorem o4_omegaTower_c3_c2 (m : Nat) : O4Cert (omegaTower m (churchExp 3 2)) (church 8) :=
  o4_omegaTower o4_c3_c2 m

theorem o4_strong_omegaTower_c2_c2_id (m : Nat) :
    O4StrongCert (omegaTower m (.app (churchExp 2 2) idTerm)) idTerm :=
  o4_strong_omegaTower o4_strong_c2_c2_id m

theorem o4_strong_omegaTower_c2_c3_id (m : Nat) :
    O4StrongCert (omegaTower m (.app (churchExp 2 3) idTerm)) idTerm :=
  o4_strong_omegaTower o4_strong_c2_c3_id m

theorem o4_strong_omegaTower_c3_c2_id (m : Nat) :
    O4StrongCert (omegaTower m (.app (churchExp 3 2) idTerm)) idTerm :=
  o4_strong_omegaTower o4_strong_c3_c2_id m

/-- Explicit upstream-signature corollary: for EVERY depth `m : Nat`, `omegaTower m (C_2 C_2)`
    satisfies upstream `FrozenHalt`, `frontier`, `ReadsRoot (church 4)`, and `CoversNeeded`
    while skipping `m` diverging `Ω` redexes! -/
theorem omegaTower_c2_c2_upstream_o4 (m : Nat) :
    FrozenHalt frontCopyReader (omegaTower m (churchExp 2 2)) ∧
    frontier frontCopyReader (omegaTower m (churchExp 2 2)) ∧
    ∃ fs z,
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs
        (refInit allLAPP (omegaTower m (churchExp 2 2))) z ∧
      ReadsRoot z.net (church 4) ∧
      LampingNeededCertificate.CoversNeeded (omegaTower_closed (churchExp_closed 2 2) m)
        z.net (FrontCopyFanHistory.keyAt z) := by
  obtain ⟨fs, z, tr, _, hFH, hFr, _, _, hRd, hCov, _, _, _⟩ := (o4_omegaTower_c2_c2 m).full
  exact ⟨hFH, hFr, fs, z, tr, hRd, hCov⟩

/-- **Family C1**: Depth-`m` LIVE duplicating `idTerm` tower (`k = 2` uses per layer):
    `dupIdTower (m+1) t = (λx. x (x (dupIdTower m t))) I`. -/
def dupIdTower : Nat → Term → Term
  | 0, t => t
  | m + 1, t => .app (.lam (.app (.var 0) (.app (.var 0) (dupIdTower m t)))) idTerm

theorem dupIdTower_closed {t : Term} (ht : t.Closed) (m : Nat) : (dupIdTower m t).Closed := by
  induction m with
  | zero => exact ht
  | succ m ih => exact ⟨⟨Nat.zero_lt_succ 0, ⟨Nat.zero_lt_succ 0, scoped_mono ih (by decide)⟩⟩, idTerm_closed⟩

theorem dupIdTower_chain {t : Term} (ht : t.Closed) (m : Nat) :
    AdmissibleExpChain (dupIdTower m t) t := by
  induction m with
  | zero => exact .refl t
  | succ m ih =>
    have hCm := dupIdTower_closed ht m
    have hBodySc : (Term.app (.var 0) (.app (.var 0) (dupIdTower m t))).Scoped 1 :=
      ⟨Nat.zero_lt_succ 0, ⟨Nat.zero_lt_succ 0, scoped_mono hCm (by decide)⟩⟩
    have hInst : (Term.app (.var 0) (.app (.var 0) (dupIdTower m t))).instantiate idTerm =
        .app idTerm (.app idTerm (dupIdTower m t)) := by
      simp only [Term.instantiate, Term.substitute, substitute_closed_eq hCm]
    have s1 : AdmissibleExpStep (dupIdTower (m + 1) t) (.app idTerm (.app idTerm (dupIdTower m t))) := by
      have h0 := AdmissibleExpStep.dupComb .id hBodySc
      rwa [DupCombinator.term, hInst] at h0
    have s2 : AdmissibleExpStep (.app idTerm (.app idTerm (dupIdTower m t))) (.app idTerm (dupIdTower m t)) :=
      AdmissibleExpStep.affine (M := .var 0) (N := .app idTerm (dupIdTower m t))
        (Nat.zero_lt_succ 0) ⟨idTerm_closed, hCm⟩ (by decide)
    have s3 : AdmissibleExpStep (.app idTerm (dupIdTower m t)) (dupIdTower m t) :=
      AdmissibleExpStep.affine (M := .var 0) (N := dupIdTower m t)
        (Nat.zero_lt_succ 0) hCm (by decide)
    exact .step s1 (.step s2 (.step s3 ih))

theorem o4_dupIdTower {t v : Term} (h : O4Cert t v) (m : Nat) : O4Cert (dupIdTower m t) v :=
  iterated_expansion_o4 (dupIdTower_chain h.closed m) h

theorem o4_strong_dupIdTower {t v : Term} (h : O4StrongCert t v) (m : Nat) :
    O4StrongCert (dupIdTower m t) v :=
  iterated_expansion_o4_strong (dupIdTower_chain h.closed m) h

theorem o4_dupIdTower_c2_c2 (m : Nat) : O4Cert (dupIdTower m (churchExp 2 2)) (church 4) :=
  o4_dupIdTower o4_c2_c2 m

theorem o4_dupIdTower_c2_c3 (m : Nat) : O4Cert (dupIdTower m (churchExp 2 3)) (church 9) :=
  o4_dupIdTower o4_c2_c3 m

theorem o4_dupIdTower_c3_c2 (m : Nat) : O4Cert (dupIdTower m (churchExp 3 2)) (church 8) :=
  o4_dupIdTower o4_c3_c2 m

theorem o4_strong_dupIdTower_c2_c2_id (m : Nat) :
    O4StrongCert (dupIdTower m (.app (churchExp 2 2) idTerm)) idTerm :=
  o4_strong_dupIdTower o4_strong_c2_c2_id m

/-- **Family C2**: Depth-`m` duplicating `kTerm` tower (`k = 2` uses of `K` per layer):
    `dupKTower (m+1) t = (λk. (λy. dupKTower m t) (k k)) K`. -/
def dupKTower : Nat → Term → Term
  | 0, t => t
  | m + 1, t => .app (.lam (.app (.lam (dupKTower m t)) (.app (.var 0) (.var 0)))) kTerm

theorem dupKTower_closed {t : Term} (ht : t.Closed) (m : Nat) : (dupKTower m t).Closed := by
  induction m with
  | zero => exact ht
  | succ m ih => exact ⟨⟨scoped_mono (e := 2) ih (by decide), ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩⟩, kTerm_closed⟩

theorem dupKTower_chain {t : Term} (ht : t.Closed) (m : Nat) :
    AdmissibleExpChain (dupKTower m t) t := by
  induction m with
  | zero => exact .refl t
  | succ m ih =>
    have hCm := dupKTower_closed ht m
    have hBodySc : (Term.app (.lam (dupKTower m t)) (.app (.var 0) (.var 0))).Scoped 1 :=
      ⟨scoped_mono (e := 2) hCm (by decide), ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩⟩
    have hInst : (Term.app (.lam (dupKTower m t)) (.app (.var 0) (.var 0))).instantiate kTerm =
        .app (.lam (dupKTower m t)) (.app kTerm kTerm) := by
      simp only [Term.instantiate, Term.substitute, substitute_closed_eq hCm]
    have s1 : AdmissibleExpStep (dupKTower (m + 1) t) (.app (.lam (dupKTower m t)) (.app kTerm kTerm)) := by
      have h0 := AdmissibleExpStep.dupComb .k hBodySc
      rwa [DupCombinator.term, hInst] at h0
    have s2 : AdmissibleExpStep (.app (.lam (dupKTower m t)) (.app kTerm kTerm)) (dupKTower m t) := by
      have hInst2 : (dupKTower m t).instantiate (.app kTerm kTerm) = dupKTower m t :=
        substitute_closed_eq hCm _
      have h0 := AdmissibleExpStep.affine (M := dupKTower m t) (N := .app kTerm kTerm)
        (scoped_mono (e := 1) hCm (by decide)) ⟨kTerm_closed, kTerm_closed⟩
        (by rw [lexicalSites_zero_of_closed hCm]; decide)
      rwa [hInst2] at h0
    exact .step s1 (.step s2 ih)

theorem o4_dupKTower {t v : Term} (h : O4Cert t v) (m : Nat) : O4Cert (dupKTower m t) v :=
  iterated_expansion_o4 (dupKTower_chain h.closed m) h

theorem o4_strong_dupKTower {t v : Term} (h : O4StrongCert t v) (m : Nat) :
    O4StrongCert (dupKTower m t) v :=
  iterated_expansion_o4_strong (dupKTower_chain h.closed m) h

theorem o4_dupKTower_c2_c3 (m : Nat) : O4Cert (dupKTower m (churchExp 2 3)) (church 9) :=
  o4_dupKTower o4_c2_c3 m

theorem o4_strong_dupKTower_c2_c3_id (m : Nat) :
    O4StrongCert (dupKTower m (.app (churchExp 2 3) idTerm)) idTerm :=
  o4_strong_dupKTower o4_strong_c2_c3_id m

/-- **Family C3**: Depth-`m` LIVE `COMM`-producing duplicating `church 2` tower (`k = 2` live
    uses of `C_2` per layer, combining `duplicating_head_beta_expansion_o4 .church2` with
    `app_context_id_o4_compose whnf_c2_c2_id_id`!):
    `dupC2Tower (m+1) t = (λc. (((c c) I) I) (dupC2Tower m t)) C_2`.
    Every single layer executes BOTH a live duplicating copy of `church 2` (`1` COMM + `3` ANNs)
    AND a live `((C_2 C_2) I) I` weak-head normalization (`2` COMMs + `9` ANNs)! -/
def dupC2Tower : Nat → Term → Term
  | 0, t => t
  | m + 1, t =>
    .app (.lam (.app (.app (.app (.app (.var 0) (.var 0)) idTerm) idTerm) (dupC2Tower m t))) (church 2)

theorem dupC2Tower_closed {t : Term} (ht : t.Closed) (m : Nat) : (dupC2Tower m t).Closed := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    exact ⟨⟨⟨⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩, scoped_mono idTerm_closed (by decide)⟩,
      scoped_mono idTerm_closed (by decide)⟩, scoped_mono ih (by decide)⟩, church_closed 2⟩

theorem o4_dupC2Tower {t v : Term} (h : O4Cert t v) (m : Nat) : O4Cert (dupC2Tower m t) v := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have hCm := dupC2Tower_closed h.closed m
    have hBodySc : (Term.app (.app (.app (.app (.var 0) (.var 0)) idTerm) idTerm) (dupC2Tower m t)).Scoped 1 :=
      ⟨⟨⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩, scoped_mono idTerm_closed (by decide)⟩,
        scoped_mono idTerm_closed (by decide)⟩, scoped_mono hCm (by decide)⟩
    have hInst :
        (Term.app (.app (.app (.app (.var 0) (.var 0)) idTerm) idTerm) (dupC2Tower m t)).instantiate (church 2) =
        .app (.app (.app (churchExp 2 2) idTerm) idTerm) (dupC2Tower m t) := by
      simp only [Term.instantiate, Term.substitute, substitute_closed_eq idTerm_closed,
        substitute_closed_eq hCm, churchExp]
    have hApp := app_context_id_o4_compose whnf_c2_c2_id_id ih
    rw [← hInst] at hApp
    exact duplicating_head_beta_expansion_church2_o4 hBodySc hApp

theorem o4_strong_dupC2Tower {t v : Term} (h : O4StrongCert t v) (m : Nat) :
    O4StrongCert (dupC2Tower m t) v := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have hCm := dupC2Tower_closed h.closed m
    have hBodySc : (Term.app (.app (.app (.app (.var 0) (.var 0)) idTerm) idTerm) (dupC2Tower m t)).Scoped 1 :=
      ⟨⟨⟨⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩, scoped_mono idTerm_closed (by decide)⟩,
        scoped_mono idTerm_closed (by decide)⟩, scoped_mono hCm (by decide)⟩
    have hInst :
        (Term.app (.app (.app (.app (.var 0) (.var 0)) idTerm) idTerm) (dupC2Tower m t)).instantiate (church 2) =
        .app (.app (.app (churchExp 2 2) idTerm) idTerm) (dupC2Tower m t) := by
      simp only [Term.instantiate, Term.substitute, substitute_closed_eq idTerm_closed,
        substitute_closed_eq hCm, churchExp]
    have hApp := app_context_id_o4_compose_strong whnf_c2_c2_id_id ih
    rw [← hInst] at hApp
    exact duplicating_head_beta_expansion_o4_strong .church2 hBodySc hApp

theorem o4_dupC2Tower_c2_c2 (m : Nat) : O4Cert (dupC2Tower m (churchExp 2 2)) (church 4) :=
  o4_dupC2Tower o4_c2_c2 m

theorem o4_dupC2Tower_c2_c3 (m : Nat) : O4Cert (dupC2Tower m (churchExp 2 3)) (church 9) :=
  o4_dupC2Tower o4_c2_c3 m

theorem o4_dupC2Tower_c3_c2 (m : Nat) : O4Cert (dupC2Tower m (churchExp 3 2)) (church 8) :=
  o4_dupC2Tower o4_c3_c2 m

theorem o4_strong_dupC2Tower_c2_c2_id (m : Nat) :
    O4StrongCert (dupC2Tower m (.app (churchExp 2 2) idTerm)) idTerm :=
  o4_strong_dupC2Tower o4_strong_c2_c2_id m

/-! ### Section 6C: Parallel / Application-Context `O4` Composition Infinite Families -/

/-- Application-context composition where BOTH function `F = ((C_2 C_2) I) I` and argument
    `A = omegaTower m (C_2 C_3)` carry genuine `COMM`s plus depth-`m` diverging `Ω` redexes! -/
theorem o4_app_context_c2c2_omegaTower (m : Nat) :
    O4Cert (.app (.app (.app (churchExp 2 2) idTerm) idTerm) (omegaTower m (churchExp 2 3))) (church 9) :=
  app_context_id_o4_compose whnf_c2_c2_id_id (o4_omegaTower_c2_c3 m)

/-- Application-context composition combining `6`-COMM `F = ((C_2 C_3) I) I` with depth-`m`
    duplicating `I` tower over `6`-COMM `C_3 C_2`! -/
theorem o4_app_context_c2c3_dupIdTower (m : Nat) :
    O4Cert (.app (.app (.app (churchExp 2 3) idTerm) idTerm) (dupIdTower m (churchExp 3 2))) (church 8) :=
  app_context_id_o4_compose whnf_c2_c3_id_id (o4_dupIdTower_c3_c2 m)

/-- Direct `app_context_o4_compose_strong` (`HeadEvalContext.var0`) combining TWO `6`-COMM
    `WHNFTrace`s `((C_2 C_3) I) I` and `((C_3 C_2) I) I` into a `FanFree` `O4StrongCert`! -/
theorem o4_strong_app_context_c2c3_c3c2 :
    O4StrongCert
      (.app (.app (.app (churchExp 2 3) idTerm) idTerm) (.app (.app (churchExp 3 2) idTerm) idTerm))
      idTerm :=
  app_context_o4_compose_strong whnf_c2_c3_id_id whnf_c3_c2_id_id .var0 o4_strong_id

/-- Direct `app_context_o4_compose` (`HeadEvalContext.appArg`) over an infinite depth-`m` `Ω`-tower
    argument `C = omegaTower m (C_3 C_2)` applied to `COMM`-bearing `A = ((C_2 C_2) I) I`! -/
theorem o4_app_context_appArg_tower (m : Nat) :
    O4Cert
      (.app (.lam (.app (.var 0) (omegaTower m (churchExp 3 2))))
        (.app (.app (churchExp 2 2) idTerm) idTerm))
      (church 8) := by
  have hCm := omegaTower_closed (churchExp_closed 3 2) m
  have hF : WHNFTrace (.lam (.app (.var 0) (omegaTower m (churchExp 3 2))))
      (.app (.var 0) (omegaTower m (churchExp 3 2))) :=
    whnfTrace_refl ⟨Nat.zero_lt_succ 0, scoped_mono hCm (by decide)⟩
  have hInst :
      (Term.app (.var 0) (omegaTower m (churchExp 3 2))).instantiate idTerm =
      .app idTerm (omegaTower m (churchExp 3 2)) := by
    simp only [Term.instantiate, Term.substitute, substitute_closed_eq hCm]
  have hBody : O4Cert ((Term.app (.var 0) (omegaTower m (churchExp 3 2))).instantiate idTerm) (church 8) := by
    rw [hInst]
    exact linear_head_beta_expansion_o4 (Nat.zero_lt_succ 0) hCm (by decide) (o4_omegaTower_c3_c2 m)
  exact app_context_o4_compose hF whnf_c2_c2_id_id (.appArg hCm) hBody

/-- Direct `app_head_beta_affine_compose_o4_strong` on `COMM`-bearing `K`-combinator
    `(((C_2 C_2) I) K) I →* λy. I`! -/
theorem o4_strong_app_context_c2c2_k_id :
    O4StrongCert (.app (.app (.app (churchExp 2 2) idTerm) kTerm) idTerm) (.lam idTerm) :=
  app_head_beta_affine_compose_o4_strong whnf_c2_c2_id_k idTerm_closed (by decide) o4_strong_lam_id

/-- **Family D (Mixed Super-Tower)**: interleaves ALL 5 certified expansion & composition schemas
    (linear + `K`-erasing `Ω` + duplicating `I` + duplicating `K` + LIVE duplicating `C_2` +
    `COMM`-bearing `WHNFTrace` application) at every depth `m : Nat`! -/
def mixedSuperTower : Nat → Term → Term
  | 0, t => t
  | m + 1, t =>
    dupC2Tower 1 (dupKTower 1 (dupIdTower 1 (omegaTower 1 (linearTower 1 (mixedSuperTower m t)))))

theorem o4_mixedSuperTower {t v : Term} (h : O4Cert t v) (m : Nat) :
    O4Cert (mixedSuperTower m t) v := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact o4_dupC2Tower (o4_dupKTower (o4_dupIdTower (o4_omegaTower (o4_linearTower ih 1) 1) 1) 1) 1

theorem o4_mixedSuperTower_c2_c3 (m : Nat) :
    O4Cert (mixedSuperTower m (churchExp 2 3)) (church 9) :=
  o4_mixedSuperTower o4_c2_c3 m

theorem o4_strong_mixedSuperTower_c3_c2_id (m : Nat) :
    O4StrongCert (mixedSuperTower m (.app (churchExp 3 2) idTerm)) idTerm := by
  induction m with
  | zero => exact o4_strong_c3_c2_id
  | succ m ih =>
    exact o4_strong_dupC2Tower
      (o4_strong_dupKTower
        (o4_strong_dupIdTower
          (o4_strong_omegaTower
            (o4_strong_linearTower ih 1) 1) 1) 1) 1

/-! ## Section 7: Explicit `[开放]` Open-Frontier Boundary for Unrestricted `ExpansionClosed`

What is **PROVED** live in this module under `FrontCopyFanHistory.compareRequests` (zero `sorry`,
zero `axiom`, zero `native_decide`):
1. **Unrestricted Head-Erasing & Head-Linear (`Head-Affine`, `k ≤ 1`) Inverse-β Expansion**:
   - `erasing_head_beta_expansion_o4` / `_strong` (ANY closed `M` with `0` uses of `x` and ANY
     closed `N`, including diverging `Ω`!),
   - `linear_head_beta_expansion_o4` / `_strong` (ANY closed `M` with `1` use of `x` and ANY
     closed `N`!),
   - `affine_head_beta_expansion_o4` / `_strong` (unified `k ≤ 1` schema).
2. **Head-Duplicating (`k ≥ 2` / arbitrary `k`) Inverse-β Expansion for Closed Combinators**:
   - `duplicating_head_beta_expansion_o4` / `_strong` for `DupCombinator ∈ {idTerm, kTerm, church 2}`,
     covering arbitrary multi-occurrence bodies `M` (`k` copies across arbitrary balanced `.dupNeg`
     binder trees), including genuine `COMM` + `ANN` copy cascades for `church 2`,
   - `iterated_expansion_o4` / `_strong` for arbitrary multi-step `AdmissibleExpChain`s.
3. **Application-Head & Application-Context `O4` Composition**:
   - `ConsumerSim` + `app_head_compose_trace_lift` + `app_head_compose_o4` / `_strong` (combining
     weak-head normalization `WHNFTrace F B` with Track 32H's global `O1` Church-Rosser confluence
     `compareRequests_uniform_completion`),
   - `app_context_o4_compose` / `_strong`, `app_context_id_o4_compose` / `_strong`,
     `app_context_erasing_o4_compose` / `_strong`.
4. **Concrete Infinite Multi-Step β-Expansion `O4` Families (`∀ m : Nat`)**:
   - `linearTower`, `omegaTower` (optimal neededness skips arbitrary depth-`m` diverging `Ω`),
     `dupIdTower`, `dupKTower`, `dupC2Tower` (live `COMM`-bearing `C_2` duplication + WHNF),
     `mixedSuperTower`, and `COMM`-bearing application-context compositions over `C_2 C_2`,
     `C_2 C_3`, `C_3 C_2`, and their `FanFree` identity reductions.

What remains **`[开放]` (Open Frontier)** for **unrestricted** `ExpansionClosed`
(`∀ t t', t →_{std-β} t' → O4 t' → O4 t`):
1. **Unrestricted Arbitrary-Duplicating-Operand (`k ≥ 2`) Expansion**:
   Lifting `O4` from `M[N/x]` to `(λx. M) N` when `x` occurs `k ≥ 2` times in `M` and `N` is an
   **arbitrary** closed term containing internal β-redexes or arbitrary-depth `.dupNeg` fan trees.
   Here `N` cannot be copied statically by a fixed 1-level `CopyStep` template before firing:
   optimal sharing may fire internal β-redexes inside `N` *before* copying (sharing work across
   all `k` sites), OR interleave copying with internal `COMM`/`ANN` cascades across unbounded fan
   depths — requiring a general multi-level fan-copying bisimulation / `O3`-level request-history
   invariant over arbitrary sub-nets `N`.
2. **Unrestricted Non-Head / Internal Standard-β Expansion**:
   Lifting `O4` across internal standard-β steps `t →_{std-β} t'` strictly inside a lambda body
   `λx. C[(λy. M) N]` or inside a non-strict argument position `F C[(λy. M) N]` not driven by a
   `HeadEvalContext` (where the surrounding context may duplicate or erase the internal redex
   dynamically during optimal reduction).
3. **General Non-Affine Readback / `CoversNeeded` for Arbitrary Open-Fork Residual Nets**:
   Our `O4Cert` handles `DupPosFree` halting nets (covering all Church numerals `church n` and
   all `FanFree` affine normal forms), whereas proving `DupPosFree` / keyed-readback termination
   uniformly from `t.HasNF` for *all* strongly normalizing λ-terms without per-seed halting
   witnesses remains the central global `O4` standardization problem.
-/

end S8S10.PortOrigin.UpstreamO4GeneralExpansionBridge
