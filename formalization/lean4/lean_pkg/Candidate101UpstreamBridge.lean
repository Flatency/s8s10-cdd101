import S8S10.RAMPotentialCertificate

/-!
# Candidate 101 (`s8s10-cdd101`) Live Upstream Bridge `B1–B5` to `s8s10-bookkeeping`

This module directly imports the live, unmodified upstream `S8S10.*` modules from
`s8s10-bookkeeping` (`S8S10.RAMPotentialCertificate` and its transitive closure
`S8S10.HardwareCostCertificate`, `S8S10.PrefixCostCertificate`, `S8S10.PhysicalCosts`,
`S8S10.Problem`, `S8S10.Machine`, `S8S10.Native`, `S8S10.Interaction`,
`S8S10.ContractInventory`, `S8S10.ContractWellFormed`, `S8S10.CompilerWellFormed`)
and constructs machine-checked live instances of the five bridge components `B1–B5`:

1. **`B1` (`cand101Impl : S8S10.Implementation CandRecord CandMgr`)**:
   - Concrete 10-tag BipolarAF core record `CandRecord` (per-aux accumulator occupancy
     flags, Pure-$F^+$ polarity/transport mode, inline cache hit flag, local pairing tag)
     and 3-manager absorbing-fusion datatype `CandMgr` (`afL`, `afR`, `afE`).
   - Complete local rule table covering all 6 silent absorbing-fusion rule families
     (S1–S6) and all 26 native commit rule families (C1–C26) matching `S8S10.nativeRhs`.
   - Machine-checked `ValidRHS` (`typed`), `EdgeDecoration` (`decoration`),
     `initialWF`, and `EnabledTotal` (`cand101_enabledTotal`).

2. **`B2` (`cand101_prefixCert : S8S10.PrefixCost.Certificate cand101Impl (fun n => 5 * n) 21`)**:
   - Exact BipolarAF `(w_pure = 4, w_two = 6, rate = 21)` potential lifted via `Quot.lift`
     onto live upstream `Live cand101Impl`.
   - Live upstream corollaries: `cand101_prefix_work_5n_21u`, `cand101_noInfiniteSilent`,
     sharp silent-step bounds `cand101_silent_steps_8u` & `cand101_silent_steps_14u`
     directly on `Trace (LiveFire cand101Impl)`, and componentwise optimality
     `cand101_weights_4_6_21_unique_min` on the live rule table.

3. **`B4` (`cand101CostModel` & `cand101_hwCert : S8S10.HardwareCost.Certificate ...`)**:
   - Injective `BitEncoding CandRecord` (exact width 6) and `BitEncoding CandMgr`
     (`afL`/`afR` width 4, `afE` width 6), plus pigeonhole `BitEncoding.finite_bounded`
     anti-cheating corollaries.
   - Live `HardwareCost.Certificate` at `(W_pure = 40, W_two = 64, rate = 217, width = 6)`,
     yielding unconditional `FixedBitWidth cand101Impl cand101CostModel 6`,
     `HardwareCost.labelDiamond`, and schedule-independent `same_hardware_cost`.

4. **`B5` (`cand101_ramCert_polylog : S8S10.RAMPotential.Certificate ...` & Factorization)**:
   - Explicit non-trivial 4-component `PotentialComponents cand101Impl`
     (`Φ_net = (4, 6)`, `Φ_rope = (16, 24)`, `Φ_query = (12, 22)`, `Φ_memory = (8, 12)`,
     summing to `(40, 64)`).
   - Live `RAMPotential.Certificate` for both `polylogStepRate 217 0` and
     `polylogStepRate 217 c`, plus direct live instantiation of upstream
     `RAMPotential.factorize_prefix_ram_work` and a general `PolyRAM` factorization
     theorem bridging `cand101_prefixCert` (`5n + 21u`) to arbitrary polynomial per-step
     RAM bounds (covering Candidate 101's unbounded-handle `allLAPP` VBF-SLP `PolyRAM`).

5. **`B3` (Refinement Interface & Exact Remaining Proof Obligations)**:
   - Discharges 3 of the 10 fields of `S8S10.Refinement` unconditionally (`enabled`,
     `wiring`, `diamond`), isolates the exact remaining semantic pairing-faithfulness
     obligations in `PairingFaithfulRefinementData`, and proves the live end-to-end
     bridge `cand101_end_to_end_spec` delivering `S8S10.MeetsSpec`, `LinearAmortized`,
     `HardwareLinearAmortized`, `NearLinearRAM`, `PolyRAM`, `completed_sound`, and
     `frozen_all_schedules` modulo `ReferenceAdequate` (`O1–O4`) and `PairingFaithfulRefinementData`.
-/

namespace S8S10.Candidate101Bridge

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential

/-! ============================================================================
    PART 0 — Generic Net Presentation & Skeleton Well-Formedness Helpers
    ============================================================================ -/

section NetHelpers

private theorem sum_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Additive cell weight across all nodes of a concrete net. -/
def netWeight {α : Type} (w : α → Nat) (g : Net α) : Nat :=
  (g.nodes.map fun (_, c) => w c).sum

theorem netWeight_presentation {α : Type} (w : α → Nat) {g h : Net α}
    (pres : Presentation g h) : netWeight w g = netWeight w h := by
  cases pres with
  | rename f inv _ _ =>
    simp [netWeight, Net.renameNodes, List.map_map, Function.comp_def]
  | order ns _ =>
    exact sum_perm (ns.map fun (_, c) => w c)
  | flip _ _ _ _ =>
    rfl

/-- Additive cell weight lifted cleanly to quotiented graphs `Graph α`. -/
def graphWeight {α : Type} (w : α → Nat) : Graph α → Nat :=
  Quot.lift (netWeight w) fun _ _ h => netWeight_presentation w h

/-- Additive cell weight on reachable configurations `Live B`. -/
def liveWeight {R M : Type} {B : Implementation R M} (w : Cell R M → Nat) (g : Live B) : Nat :=
  graphWeight w g.val

theorem netWeight_add {α : Type} (w₁ w₂ : α → Nat) (g : Net α) :
    netWeight (fun c => w₁ c + w₂ c) g = netWeight w₁ g + netWeight w₂ g := by
  rcases g with ⟨nodes, wires⟩
  unfold netWeight
  dsimp only
  induction nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, c⟩
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem graphWeight_add {α : Type} (w₁ w₂ : α → Nat) :
    ∀ q : Graph α, graphWeight (fun c => w₁ c + w₂ c) q = graphWeight w₁ q + graphWeight w₂ q :=
  Quot.ind fun g => netWeight_add w₁ w₂ g

private theorem list_sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x tl ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem nodup_map_iff_inj {α β : Type} {f : α → β} (hf : Function.Injective f)
    (xs : List α) : (xs.map f).Nodup ↔ xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, ih]
    constructor
    · rintro ⟨hnot, hnd⟩
      exact ⟨fun hmem => hnot (List.mem_map_of_mem hmem), hnd⟩
    · rintro ⟨hnot, hnd⟩
      refine ⟨fun hmem => ?_, hnd⟩
      obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
      exact hnot (hf hfx ▸ hx)

private theorem nodup_map_fst_presentation {α : Type} {g h : Net α}
    (pres : Presentation g h) :
    (g.nodes.map Prod.fst).Nodup ↔ (h.nodes.map Prod.fst).Nodup := by
  cases pres with
  | rename f inv hl _ =>
    have hf : Function.Injective f := fun x y hxy => by
      have := congrArg inv hxy
      simpa [hl] using this
    change (g.nodes.map Prod.fst).Nodup ↔ ((g.nodes.map (fun (n, a) => (f n, a))).map Prod.fst).Nodup
    rw [List.map_map]
    have hcomp : ((Prod.fst ∘ fun (x : Nat × α) => (f x.1, x.2)) : Nat × α → Nat) = f ∘ Prod.fst := by
      funext ⟨n, a⟩; rfl
    rw [hcomp, ← List.map_map]
    exact (nodup_map_iff_inj hf _).symm
  | order ns _ =>
    exact (ns.map Prod.fst).nodup_iff
  | flip _ _ _ _ =>
    exact Iff.rfl

/-- Presentation-invariant node-ID uniqueness lifted to `Graph α`. -/
def graphNodesNodup {α : Type} : Graph α → Prop :=
  Quot.lift (fun g => (g.nodes.map Prod.fst).Nodup)
    fun _ _ h => propext (nodup_map_fst_presentation h)

theorem live_nodesNodup {R M : Type} {B : Implementation R M} (g : Live B) :
    graphNodesNodup g.val := by
  obtain ⟨raw, hrep, hwf⟩ := g.has_wellFormed
  rw [← hrep]
  exact ReachableNodeIds.of_wellFormed hwf

/-- Exact additive weight conservation law for a single local contraction:
    `netWeight w (contract ...) + w a + w b = netWeight w g + netWeight w rhs`. -/
theorem netWeight_contract {α : Type} (sig : Signature α) (w : α → Nat)
    {g rhs : Net α} {i j : Nat} {a b : α}
    (ids : (g.nodes.map Prod.fst).Nodup)
    (active : ActiveAt sig g i j a b) :
    netWeight w (contract sig g i j a b rhs) + w a + w b =
      netWeight w g + netWeight w rhs := by
  have hOrd := ContractInventory.ordered ids active
  have hPrior : netWeight w g = w a + w b +
      ((ContractInventory.residents i j g).map fun (_, c) => w c).sum := by
    have hSum := sum_perm (hOrd.map fun (_, c) => w c)
    simpa [netWeight, List.map_cons, List.sum_cons, Nat.add_assoc] using hSum
  have hAfter : netWeight w (contract sig g i j a b rhs) =
      ((ContractInventory.residents i j g).map fun (_, c) => w c).sum + netWeight w rhs := by
    unfold netWeight contract ContractInventory.residents
    dsimp only
    rw [List.map_append, list_sum_append, List.map_map]
    rfl
  omega

/-- Generic lifting of any local additive weight inequality to `LiveFire`. -/
theorem liveWeight_fire_bound {R M : Type} {B : Implementation R M}
    (w : Cell R M → Nat) (cost : Charge → Nat) (credit : Charge → Nat)
    (hLocal : ∀ a b patch, B.rule a b = some patch →
      cost ⟨patch.commit, managerCount patch.rhs⟩ + netWeight w patch.rhs ≤
        w a + w b + credit ⟨patch.commit, managerCount patch.rhs⟩)
    {g h : Live B} {c : Charge} (step : LiveFire B g c h) :
    cost c + liveWeight w h ≤ liveWeight w g + credit c := by
  have hnd : graphNodesNodup g.val := live_nodesNodup g
  rcases g with ⟨gv, _⟩
  rcases h with ⟨hv, _⟩
  change Fire B.toMachine gv c hv at step
  change graphNodesNodup gv at hnd
  change cost c + graphWeight w hv ≤ graphWeight w gv + credit c
  cases step with
  | @fire raw i j a b patch enabled choice =>
    change (raw.nodes.map Prod.fst).Nodup at hnd
    change cost ⟨patch.commit, managerCount patch.rhs⟩ +
        netWeight w (contract (cellSignature R M) raw i j a b patch.rhs) ≤
      netWeight w raw + credit ⟨patch.commit, managerCount patch.rhs⟩
    have hCon := netWeight_contract (cellSignature R M) w (rhs := patch.rhs) hnd enabled
    have hLoc := hLocal a b patch choice
    omega

/-- Generic lifting of any local hardware weight inequality to `LiveMeasuredFire`. -/
theorem liveWeight_measured_bound {R M : Type} {B : Implementation R M}
    (cm : CostModel R M) (w : Cell R M → Nat)
    (credit : HardwareCharge → Nat)
    (hLocal : ∀ a b patch, B.rule a b = some patch →
      let hc := HardwareCharge.ofRule cm a b patch
      hc.computeWork + hc.base.managers + hc.bornBits + netWeight w patch.rhs ≤
        w a + w b + credit hc)
    {g h : Live B} {hc : HardwareCharge} (step : LiveMeasuredFire B cm g hc h) :
    hc.computeWork + hc.base.managers + hc.bornBits + liveWeight w h ≤
      liveWeight w g + credit hc := by
  have hnd : graphNodesNodup g.val := live_nodesNodup g
  rcases g with ⟨gv, _⟩
  rcases h with ⟨hv, _⟩
  change MeasuredFire B.toMachine cm gv hc hv at step
  change graphNodesNodup gv at hnd
  change hc.computeWork + hc.base.managers + hc.bornBits + graphWeight w hv ≤
    graphWeight w gv + credit hc
  cases step with
  | @fire raw i j a b patch enabled choice =>
    change (raw.nodes.map Prod.fst).Nodup at hnd
    have hCon := netWeight_contract (cellSignature R M) w (rhs := patch.rhs) hnd enabled
    have hLoc := hLocal a b patch choice
    change (HardwareCharge.ofRule cm a b patch).computeWork +
        (HardwareCharge.ofRule cm a b patch).base.managers +
        (HardwareCharge.ofRule cm a b patch).bornBits +
        netWeight w (contract (cellSignature R M) raw i j a b patch.rhs) ≤
      netWeight w raw + credit (HardwareCharge.ofRule cm a b patch)
    omega

/-- Signature-preserving label maps preserve `Net.portList` verbatim. -/
theorem mapLabels_portList {α β : Type} (sigA : Signature α) (sigB : Signature β)
    (f : α → β)
    (hPrin : ∀ x, sigB.principal (f x) = sigA.principal x)
    (hAux : ∀ x, sigB.aux (f x) = sigA.aux x)
    (boundary : List Polarity) (g : Net α) :
    (g.mapLabels f).portList sigB boundary = g.portList sigA boundary := by
  unfold Net.portList Net.mapLabels
  dsimp only
  congr 1
  rw [List.flatMap_map]
  congr 1
  funext ⟨id, a⟩
  simp [hPrin a, hAux a]

/-- Signature-preserving label maps preserve `Net.WellFormed` identically. -/
theorem mapLabels_wellFormed_iff {α β : Type} (sigA : Signature α) (sigB : Signature β)
    (f : α → β)
    (hPrin : ∀ x, sigB.principal (f x) = sigA.principal x)
    (hAux : ∀ x, sigB.aux (f x) = sigA.aux x)
    (boundary : List Polarity) (g : Net α) :
    (g.mapLabels f).WellFormed sigB boundary ↔ g.WellFormed sigA boundary := by
  have hPorts := mapLabels_portList sigA sigB f hPrin hAux boundary g
  have hIds : ((g.mapLabels f).nodes.map Prod.fst) = g.nodes.map Prod.fst := by
    unfold Net.mapLabels
    rw [List.map_map]
    rfl
  have hPol : (g.mapLabels f).polarized sigB boundary = g.polarized sigA boundary := by
    unfold Net.polarized
    rw [hPorts]
    rfl
  unfold Net.WellFormed Net.wellFormedB
  rw [hPorts, hIds, hPol]
  rfl

/-- Forget record and manager payloads to the finite `Cell Unit Unit` skeleton. -/
def stripPayload {R M : Type} : Cell R M → Cell Unit Unit
  | .core t _ => .core t ()
  | .manager s _ => .manager s ()

theorem stripPayload_validRHS_iff {R M : Type} (a b : Cell R M) (rhs : Net (Cell R M)) :
    ValidRHS (cellSignature R M) a b rhs ↔
      ValidRHS (cellSignature Unit Unit) (stripPayload a) (stripPayload b)
        (rhs.mapLabels stripPayload) := by
  have hBd : rhsBoundary (cellSignature Unit Unit) (stripPayload a) (stripPayload b) =
      rhsBoundary (cellSignature R M) a b := by
    cases a <;> cases b <;> rfl
  unfold ValidRHS
  rw [hBd]
  exact (mapLabels_wellFormed_iff (cellSignature R M) (cellSignature Unit Unit) stripPayload
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) _ rhs).symm

end NetHelpers

/-! ============================================================================
    PART 1 (`B1`) — Candidate 101 BipolarAF 10-Tag + 3-Manager Machine & Impl
    ============================================================================ -/

/-- Pure-$F^+$ local transport/polarity mode carried by each Candidate 101 core cell. -/
inductive FPlusMode where
  | polPos        -- strictly positive polarized fast-path
  | polNeg        -- strictly negative polarized fast-path
  | polMix        -- mixed-polarity bidirectional transport
  | subUnitGuard  -- sub-unit `Safe-η` guard active (`Ψ ∈ (0, 1)`)
  deriving Repr, DecidableEq, Inhabited

/-- Candidate 101 local core cell record (exact 6-bit injective representation):
    - `acc0`, `acc1`: per-aux-port BipolarAF accumulator occupancy flags.
    - `mode`: Pure-$F^+$ polarity / `Safe-η` guard mode.
    - `cacheHit`: inline `K`-slot cache / `solo` transport fast-path flag.
    - `pairingTag`: local scope-parity summary bit read by `dupPos >< dupNeg`. -/
structure CandRecord where
  acc0       : Bool
  acc1       : Bool
  mode       : FPlusMode
  cacheHit   : Bool
  pairingTag : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Candidate 101 3-manager absorbing-fusion datatype (`afL`, `afR`, `afE`):
    - `afL`: one-sided forward pure manager `M[fwd, ε]` (weight 4, 4 bits).
    - `afR`: one-sided reflected pure manager `M[ε, bwd]` (weight 4, 4 bits).
    - `afE`: two-sided fused exchange manager `M[fwd, bwd]` (weight 6, 6 bits). -/
inductive CandMgr where
  | afL (fwdPol : Bool) (fwdGuard : Bool)
  | afR (bwdPol : Bool) (bwdGuard : Bool)
  | afE (fwdPol : Bool) (fwdGuard : Bool) (bwdPol : Bool) (bwdGuard : Bool)
  deriving Repr, DecidableEq, Inhabited

abbrev CandCell := Cell CandRecord CandMgr

/-- Parametric BipolarAF cell potential (`core = 0`, `afL/afR = wPure`, `afE = wTwo`). -/
def bipolarCellWeight (wPure wTwo : Nat) : CandCell → Nat
  | .core _ _           => 0
  | .manager _ (.afL _ _)     => wPure
  | .manager _ (.afR _ _)     => wPure
  | .manager _ (.afE _ _ _ _) => wTwo

/-- Exact `(w_pure = 4, w_two = 6)` physical BipolarAF potential weight. -/
def physCellPhi : CandCell → Nat := bipolarCellWeight 4 6

/-- Exact `(W_pure = 40, W_two = 64)` hardware-aware BipolarAF potential weight. -/
def hwCellPhi : CandCell → Nat := bipolarCellWeight 40 64

/-- Local `dupPos >< dupNeg` pairing decision read solely from local core records. -/
def cand101PairingBit (rA rB : CandRecord) : Bool :=
  rA.pairingTag == rB.pairingTag

/-- Absorb an incoming positive manager `M+` into a negative core record (S1/S3/S4). -/
def absorbPos (m : CandMgr) (r : CandRecord) : CandRecord :=
  match m with
  | .afL fp fg | .afR fp fg =>
    { acc0 := true, acc1 := r.acc1 || fg,
      mode := if fg then .polMix else r.mode,
      cacheHit := r.cacheHit, pairingTag := xor r.pairingTag fp }
  | .afE fp fg _ _ =>
    { acc0 := true, acc1 := true,
      mode := if fg then .subUnitGuard else .polMix,
      cacheHit := false, pairingTag := xor r.pairingTag fp }

/-- Absorb an incoming negative manager `M-` into a positive core record (S2/S3/S5). -/
def absorbNeg (m : CandMgr) (r : CandRecord) : CandRecord :=
  match m with
  | .afL fp fg | .afR fp fg =>
    { acc0 := true, acc1 := r.acc1 || fg,
      mode := if fg then .polMix else r.mode,
      cacheHit := r.cacheHit, pairingTag := xor r.pairingTag fp }
  | .afE fp fg _ _ =>
    { acc0 := true, acc1 := true,
      mode := if fg then .subUnitGuard else .polMix,
      cacheHit := false, pairingTag := xor r.pairingTag fp }

/-- BipolarAF S6 crossing/fusion of two opposing managers `M+ >< M-`. -/
def fuseManagers (mA mB : CandMgr) : Option (Polarity × CandMgr) :=
  match mA, mB with
  | .afL p1 g1, .afL p2 g2 =>
    some (.pos, .afE p1 g1 p2 g2)
  | .afL p1 g1, .afR p2 g2 =>
    if p1 == p2 && g1 == g2 then none else some (.pos, .afE p1 g1 p2 g2)
  | .afR p1 g1, .afL p2 g2 =>
    if p1 == p2 && g1 == g2 then none else some (.neg, .afE p2 g2 p1 g1)
  | .afR p1 g1, .afR p2 g2 =>
    some (.neg, .afE p2 g2 p1 g1)
  | .afE f1 g1 b1 h1, .afL p2 g2 =>
    some (.pos, .afE (xor f1 p2) (g1 || g2) b1 h1)
  | .afE f1 g1 b1 h1, .afR p2 g2 =>
    some (.pos, .afE f1 g1 (xor b1 p2) (h1 || g2))
  | .afL p1 g1, .afE f2 g2 b2 h2 =>
    some (.neg, .afE f2 g2 (xor b2 p1) (h2 || g1))
  | .afR p1 g1, .afE f2 g2 b2 h2 =>
    some (.neg, .afE (xor f2 p1) (g2 || g1) b2 h2)
  | .afE f1 g1 b1 h1, .afE f2 g2 b2 h2 =>
    some (.pos, .afE (xor f1 b2) (g1 || h2) (xor b1 f2) (h1 || g2))

/-- Fuse two opposing accumulator flags `(l, r)` on an annihilation wire into
    0 managers (`none`), 1 pure manager (`afL`/`afR`), or 1 two-sided manager (`afE`). -/
def fuseAuxFlags (l r : Bool) (pA pB : Bool) : Option CandMgr :=
  match l, r with
  | false, false => none
  | true,  false => some (.afL pA false)
  | false, true  => some (.afR pB false)
  | true,  true  => some (.afE pA false pB false)

/-- Child core record synthesized on native commit rules C1–C26. -/
def childCoreRecord (rA rB : CandRecord) (tag : Tag) : CandRecord :=
  match tag with
  | .eraPos | .eraNeg =>
    { acc0 := false, acc1 := false, mode := .polPos, cacheHit := true, pairingTag := false }
  | _ =>
    { acc0 := false, acc1 := false,
      mode := match rA.mode, rB.mode with
              | .subUnitGuard, _ | _, .subUnitGuard => .subUnitGuard
              | .polMix, _ | _, .polMix => .polMix
              | _, _ => .polPos,
      cacheHit := rA.cacheHit && rB.cacheHit,
      pairingTag := xor rA.pairingTag rB.pairingTag }

/-- Replace occurrences of boundary `pin k` with aux port `(freshId, 1)`. -/
def replacePin (k freshId : Nat) : Endpoint → Endpoint
  | .pin idx => if idx == k then .port freshId 1 else .pin idx
  | e => e

/-- Attach a newly emitted outward-facing manager on boundary `pin k` of an open RHS net. -/
def attachPinMgr (k : Nat) (orient : Polarity) (m : CandMgr)
    (g : Net CandCell) : Net CandCell :=
  let fid := g.nextId
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .pin k) :: g.wires.map fun (u, v) => (replacePin k fid u, replacePin k fid v)⟩

/-- Optional outward-facing manager attachment on boundary `pin k`. -/
def optAttachPinMgr (k : Nat) (orient : Polarity) (om : Option CandMgr)
    (g : Net CandCell) : Net CandCell :=
  match om with
  | none => g
  | some m => attachPinMgr k orient m g

/-- Skeleton version of `attachPinMgr` on `Net (Cell Unit Unit)` for kernel `ValidRHS` checking. -/
def attachPinMgrUnit (k : Nat) (orient : Polarity)
    (g : Net (Cell Unit Unit)) : Net (Cell Unit Unit) :=
  let fid := g.nextId
  ⟨(fid, .manager orient ()) :: g.nodes,
   (.port fid 0, .pin k) :: g.wires.map fun (u, v) => (replacePin k fid u, replacePin k fid v)⟩

def optAttachPinMgrUnit (k : Nat) (orient : Polarity) (emit : Bool)
    (g : Net (Cell Unit Unit)) : Net (Cell Unit Unit) :=
  if emit then attachPinMgrUnit k orient g else g

private theorem fresh_mapLabels {α β : Type} (f : α → β) (g : Net α) :
    (g.mapLabels f).nextId = g.nextId := by
  rcases g with ⟨ns, ws⟩
  unfold Net.nextId Net.mapLabels
  dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    change max (i + 1) _ = max (i + 1) _
    exact congrArg (max (i + 1)) ih

private theorem stripPayload_attachPinMgr (k : Nat) (orient : Polarity) (m : CandMgr)
    (g : Net CandCell) :
    (attachPinMgr k orient m g).mapLabels stripPayload =
      attachPinMgrUnit k orient (g.mapLabels stripPayload) := by
  unfold attachPinMgr attachPinMgrUnit
  dsimp only
  rw [fresh_mapLabels stripPayload g]
  unfold Net.mapLabels
  rfl

private theorem stripPayload_optAttachPinMgr (k : Nat) (orient : Polarity)
    (om : Option CandMgr) (g : Net CandCell) :
    (optAttachPinMgr k orient om g).mapLabels stripPayload =
      optAttachPinMgrUnit k orient om.isSome (g.mapLabels stripPayload) := by
  cases om with
  | none => rfl
  | some m => exact stripPayload_attachPinMgr k orient m g

/-- Compute the exact BipolarAF outward manager orientation on boundary pin `k`
    (dual to the pin's boundary sign, i.e., matching the original auxiliary slot sign). -/
def pinMgrOrient (tagA tagB : Tag) (k : Nat) : Polarity :=
  ((tagA.aux ++ tagB.aux).getD k .pos)

/-- Emit BipolarAF managers onto the boundary pins of a native commit RHS `base`
    following the exact C1–C26 specification from `BipolarAF10TagCertificate.lean`. -/
def decorateCommitRhs (tagA tagB : Tag) (same : Bool) (rA rB : CandRecord)
    (base : Net Tag) : Net CandCell :=
  let g0 : Net CandCell := base.mapLabels (fun t => .core t (childCoreRecord rA rB t))
  let o0 := pinMgrOrient tagA tagB 0
  let o1 := pinMgrOrient tagA tagB 1
  let o2 := pinMgrOrient tagA tagB 2
  let o3 := pinMgrOrient tagA tagB 3
  let pureA := fun (b : Bool) => if b then some (CandMgr.afL rA.pairingTag false) else none
  let pureB := fun (b : Bool) => if b then some (CandMgr.afL rB.pairingTag false) else none
  match tagA, tagB with
  -- C1–C9: Eraser rules emit 0 managers
  | .eraPos, _ | _, .eraNeg => g0
  -- C10–C12: `lapp >< {app, frc, nfrcNeg}` emits ≤ 1 pure manager on pin 1 (`a1`)
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    optAttachPinMgr 1 o1 (pureA rA.acc1) g0
  -- C13: `lam >< frc` emits ≤ 1 pure manager on pin 2 (`b0`)
  | .lam, .frc =>
    optAttachPinMgr 2 o2 (pureB rB.acc0) g0
  -- C14: `nfrcPos >< nfrcNeg` fuses `(a0, b0)` on pin 0 -- pin 1 (≤ 1 `afE`)
  | .nfrcPos, .nfrcNeg =>
    optAttachPinMgr 0 o0 (fuseAuxFlags rA.acc0 rB.acc0 rA.pairingTag rB.pairingTag) g0
  -- C15: `nfrcPos >< frc` emits ≤ 2 pure managers on pins 0, 1
  | .nfrcPos, .frc =>
    optAttachPinMgr 1 o1 (pureB rB.acc0) (optAttachPinMgr 0 o0 (pureA rA.acc0) g0)
  -- C16: `lam >< app` fuses `(a0, b0)` on pin 0 and `(a1, b1)` on pin 1 (≤ 2 `afE`)
  | .lam, .app =>
    optAttachPinMgr 1 o1 (fuseAuxFlags rA.acc1 rB.acc1 rA.pairingTag rB.pairingTag)
      (optAttachPinMgr 0 o0 (fuseAuxFlags rA.acc0 rB.acc0 rA.pairingTag rB.pairingTag) g0)
  -- C17 (ANN) / C23 (COMM): `dupPos >< dupNeg`
  | .dupPos, .dupNeg =>
    if same then
      optAttachPinMgr 1 o1 (fuseAuxFlags rA.acc1 rB.acc1 rA.pairingTag rB.pairingTag)
        (optAttachPinMgr 0 o0 (fuseAuxFlags rA.acc0 rB.acc0 rA.pairingTag rB.pairingTag) g0)
    else
      optAttachPinMgr 3 o3 (pureB rB.acc1)
        (optAttachPinMgr 2 o2 (pureB rB.acc0)
          (optAttachPinMgr 1 o1 (pureA rA.acc1)
            (optAttachPinMgr 0 o0 (pureA rA.acc0) g0)))
  -- C18–C19, C21: `(2-aux pos) >< (1-aux neg)` emits ≤ 3 pure managers on pins 0, 1, 2
  | .dupPos, .frc | .dupPos, .nfrcNeg | .lam, .nfrcNeg =>
    optAttachPinMgr 2 o2 (pureB rB.acc0)
      (optAttachPinMgr 1 o1 (pureA rA.acc1)
        (optAttachPinMgr 0 o0 (pureA rA.acc0) g0))
  -- C20, C22: `(1-aux pos) >< (2-aux neg)` emits ≤ 3 pure managers on pins 0, 1, 2
  | .nfrcPos, .dupNeg | .nfrcPos, .app =>
    optAttachPinMgr 2 o2 (pureB rB.acc1)
      (optAttachPinMgr 1 o1 (pureB rB.acc0)
        (optAttachPinMgr 0 o0 (pureA rA.acc0) g0))
  -- C24–C26: `(2-aux pos) >< (2-aux neg)` emits ≤ 4 pure managers on pins 0, 1, 2, 3
  | .dupPos, .app | .lam, .dupNeg | .lapp, .dupNeg =>
    optAttachPinMgr 3 o3 (pureB rB.acc1)
      (optAttachPinMgr 2 o2 (pureB rB.acc0)
        (optAttachPinMgr 1 o1 (pureA rA.acc1)
          (optAttachPinMgr 0 o0 (pureA rA.acc0) g0)))
  | _, _ => g0

/-- Skeleton counterpart of `decorateCommitRhs` depending only on `(tagA, tagB, same, a0, a1, b0, b1)`. -/
def decorateCommitRhsUnit (tagA tagB : Tag) (same a0 a1 b0 b1 : Bool)
    (base : Net Tag) : Net (Cell Unit Unit) :=
  let g0 : Net (Cell Unit Unit) := base.mapLabels (fun t => .core t ())
  let o0 := pinMgrOrient tagA tagB 0
  let o1 := pinMgrOrient tagA tagB 1
  let o2 := pinMgrOrient tagA tagB 2
  let o3 := pinMgrOrient tagA tagB 3
  match tagA, tagB with
  | .eraPos, _ | _, .eraNeg => g0
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    optAttachPinMgrUnit 1 o1 a1 g0
  | .lam, .frc =>
    optAttachPinMgrUnit 2 o2 b0 g0
  | .nfrcPos, .nfrcNeg =>
    optAttachPinMgrUnit 0 o0 (a0 || b0) g0
  | .nfrcPos, .frc =>
    optAttachPinMgrUnit 1 o1 b0 (optAttachPinMgrUnit 0 o0 a0 g0)
  | .lam, .app =>
    optAttachPinMgrUnit 1 o1 (a1 || b1) (optAttachPinMgrUnit 0 o0 (a0 || b0) g0)
  | .dupPos, .dupNeg =>
    if same then
      optAttachPinMgrUnit 1 o1 (a1 || b1) (optAttachPinMgrUnit 0 o0 (a0 || b0) g0)
    else
      optAttachPinMgrUnit 3 o3 b1
        (optAttachPinMgrUnit 2 o2 b0
          (optAttachPinMgrUnit 1 o1 a1
            (optAttachPinMgrUnit 0 o0 a0 g0)))
  | .dupPos, .frc | .dupPos, .nfrcNeg | .lam, .nfrcNeg =>
    optAttachPinMgrUnit 2 o2 b0
      (optAttachPinMgrUnit 1 o1 a1
        (optAttachPinMgrUnit 0 o0 a0 g0))
  | .nfrcPos, .dupNeg | .nfrcPos, .app =>
    optAttachPinMgrUnit 2 o2 b1
      (optAttachPinMgrUnit 1 o1 b0
        (optAttachPinMgrUnit 0 o0 a0 g0))
  | .dupPos, .app | .lam, .dupNeg | .lapp, .dupNeg =>
    optAttachPinMgrUnit 3 o3 b1
      (optAttachPinMgrUnit 2 o2 b0
        (optAttachPinMgrUnit 1 o1 a1
          (optAttachPinMgrUnit 0 o0 a0 g0)))
  | _, _ => g0

private theorem fuseAuxFlags_isSome (l r pA pB : Bool) :
    (fuseAuxFlags l r pA pB).isSome = (l || r) := by
  cases l <;> cases r <;> rfl

private theorem pureFlag_isSome (b : Bool) (m : CandMgr) :
    (if b then some m else none).isSome = b := by
  cases b <;> rfl

private theorem stripPayload_mapCore (rA rB : CandRecord) (base : Net Tag) :
    (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))).mapLabels stripPayload =
      base.mapLabels (fun t => Cell.core t ()) := by
  rcases base with ⟨ns, ws⟩
  unfold Net.mapLabels
  simp only [List.map_map]
  rfl

private theorem stripPayload_decorateCommitRhs (tagA tagB : Tag) (same : Bool)
    (rA rB : CandRecord) (base : Net Tag) :
    (decorateCommitRhs tagA tagB same rA rB base).mapLabels stripPayload =
      decorateCommitRhsUnit tagA tagB same rA.acc0 rA.acc1 rB.acc0 rB.acc1 base := by
  unfold decorateCommitRhs decorateCommitRhsUnit
  cases tagA <;> cases tagB <;> simp only [
    stripPayload_optAttachPinMgr, stripPayload_mapCore,
    fuseAuxFlags_isSome, pureFlag_isSome]
  cases same <;> simp only [
    Bool.false_eq_true, ↓reduceIte,
    stripPayload_optAttachPinMgr, stripPayload_mapCore,
    fuseAuxFlags_isSome, pureFlag_isSome]

/-- Complete Candidate 101 10-tag BipolarAF + 3-manager (`afL`/`afR`/`afE`) local rule table:
    - Silent rules S1–S5 (`manager >< core` and `core >< manager`)
    - Silent rule S6 (`manager >< manager`)
    - Commit rules C1–C26 (`core >< core`, all 25 `(pos, neg)` pairs with ANN/COMM split) -/
def cand101Rule (a b : CandCell) : Option (Patch CandRecord CandMgr) :=
  match a, b with
  -- S6: `M+ >< M-` crossing and fusion
  | .manager .pos mA, .manager .neg mB =>
    let rhs : Net CandCell :=
      match fuseManagers mA mB with
      | none =>
        ⟨[], [(.pin 0, .pin 1)]⟩
      | some (.pos, m) =>
        ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
      | some (.neg, m) =>
        ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩
    some ⟨rhs, none⟩
  -- S1 / S3_negEra / S4: `M+ >< Core_neg`
  | .manager .pos mA, .core tagB rB =>
    if tagB.principal != .neg then none else
    let rB' := absorbPos mA rB
    let auxWires := (List.range tagB.aux.length).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandCell :=
      match mA with
      | .afL _ _ | .afR _ _ =>
        ⟨[(0, .core tagB rB')], (.port 0 0, .pin 0) :: auxWires⟩
      | .afE _ _ bp bg =>
        if tagB == .eraNeg then
          ⟨[(0, .core .eraNeg rB')], [(.port 0 0, .pin 0)]⟩
        else
          ⟨[(0, .core tagB rB'), (1, .manager .neg (.afR bp bg))],
           (.port 1 0, .pin 0) :: (.port 1 1, .port 0 0) :: auxWires⟩
    some ⟨rhs, none⟩
  -- S2 / S3_posEra / S5: `Core_pos >< M-`
  | .core tagA rA, .manager .neg mB =>
    if tagA.principal != .pos then none else
    let rA' := absorbNeg mB rA
    let k := tagA.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    let rhs : Net CandCell :=
      match mB with
      | .afL _ _ | .afR _ _ =>
        ⟨[(0, .core tagA rA')], (.port 0 0, .pin k) :: auxWires⟩
      | .afE _ _ bp bg =>
        if tagA == .eraPos then
          ⟨[(0, .core .eraPos rA')], [(.port 0 0, .pin 0)]⟩
        else
          ⟨[(0, .core tagA rA'), (1, .manager .pos (.afR bp bg))],
           (.port 1 0, .pin k) :: (.port 1 1, .port 0 0) :: auxWires⟩
    some ⟨rhs, none⟩
  -- C1–C26: `Core_pos >< Core_neg`
  | .core tagA rA, .core tagB rB =>
    if tagA.principal != .pos || tagB.principal != .neg then none else
    let same := cand101PairingBit rA rB
    match nativeRhs same tagA tagB with
    | none => none
    | some base =>
      some ⟨decorateCommitRhs tagA tagB same rA rB base, some (actionOf tagA tagB same)⟩
  | _, _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s6_skeleton_valid :
    ValidRHS (cellSignature Unit Unit) (.manager .pos ()) (.manager .neg ())
      ⟨[], [(.pin 0, .pin 1)]⟩ ∧
    ValidRHS (cellSignature Unit Unit) (.manager .pos ()) (.manager .neg ())
      ⟨[(0, .manager .pos ())], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩ ∧
    ValidRHS (cellSignature Unit Unit) (.manager .pos ()) (.manager .neg ())
      ⟨[(0, .manager .neg ())], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩ := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s1_s4_skeleton_valid (tagB : Tag) (hb : tagB.principal = .neg) :
    let auxWires := (List.range tagB.aux.length).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    ValidRHS (cellSignature Unit Unit) (.manager .pos ()) (.core tagB ())
      ⟨[(0, .core tagB ())], (.port 0 0, .pin 0) :: auxWires⟩ ∧
    ValidRHS (cellSignature Unit Unit) (.manager .pos ()) (.core tagB ())
      ⟨[(0, .core tagB ()), (1, .manager .neg ())],
       (.port 1 0, .pin 0) :: (.port 1 1, .port 0 0) :: auxWires⟩ := by
  cases tagB <;> cases hb <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s2_s5_skeleton_valid (tagA : Tag) (ha : tagA.principal = .pos) :
    let k := tagA.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    ValidRHS (cellSignature Unit Unit) (.core tagA ()) (.manager .neg ())
      ⟨[(0, .core tagA ())], (.port 0 0, .pin k) :: auxWires⟩ ∧
    ValidRHS (cellSignature Unit Unit) (.core tagA ()) (.manager .neg ())
      ⟨[(0, .core tagA ()), (1, .manager .pos ())],
       (.port 1 0, .pin k) :: (.port 1 1, .port 0 0) :: auxWires⟩ := by
  cases tagA <;> cases ha <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem commit_skeleton_valid (tagA tagB : Tag)
    (ha : tagA.principal = .pos) (hb : tagB.principal = .neg)
    (same a0 a1 b0 b1 : Bool) :
    (nativeRhs same tagA tagB).all (fun base =>
      (decorateCommitRhsUnit tagA tagB same a0 a1 b0 b1 base).wellFormedB
        (cellSignature Unit Unit)
        (rhsBoundary (cellSignature Unit Unit) (.core tagA ()) (.core tagB ()))) = true := by
  -- Only `dupPos × dupNeg` depends on `same`; off fans, rewrite `same` to `false`.
  by_cases hfan : tagA = .dupPos ∧ tagB = .dupNeg
  · rcases hfan with ⟨rfl, rfl⟩
    cases same <;> cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel
  · have hIrr := oracle_irrelevant_off_fans tagA tagB hfan
    have hSameEq : ∀ base, decorateCommitRhsUnit tagA tagB same a0 a1 b0 b1 base =
        decorateCommitRhsUnit tagA tagB false a0 a1 b0 b1 base := by
      intro base
      unfold decorateCommitRhsUnit
      cases tagA <;> cases tagB <;> first | rfl | exact False.elim (hfan ⟨rfl, rfl⟩)
    have hNatEq : nativeRhs same tagA tagB = nativeRhs false tagA tagB := by
      cases same
      · rfl
      · exact hIrr.symm
    rw [hNatEq]
    simp only [hSameEq]
    cases tagA <;> cases ha <;> cases tagB <;> cases hb
    -- 25 branches, each unfolding `decorateCommitRhsUnit` and splitting ONLY referenced flags
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel -- lam × app
    · cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- lam × frc
    · cases a0 <;> cases a1 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- lam × nfrcNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- lam × eraNeg
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel -- lam × dupNeg
    · cases a1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- lapp × app
    · cases a1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- lapp × frc
    · cases a1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- lapp × nfrcNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- lapp × eraNeg
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel -- lapp × dupNeg
    · cases a0 <;> cases b0 <;> cases b1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- nfrcPos × app
    · cases a0 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- nfrcPos × frc
    · cases a0 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- nfrcPos × nfrcNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- nfrcPos × eraNeg
    · cases a0 <;> cases b0 <;> cases b1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- nfrcPos × dupNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- eraPos × app
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- eraPos × frc
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- eraPos × nfrcNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- eraPos × eraNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- eraPos × dupNeg
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel -- dupPos × app
    · cases a0 <;> cases a1 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- dupPos × frc
    · cases a0 <;> cases a1 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel -- dupPos × nfrcNeg
    · dsimp only [decorateCommitRhsUnit]; decide +kernel -- dupPos × eraNeg
    · exact False.elim (hfan ⟨rfl, rfl⟩) -- dupPos × dupNeg already handled

/-- **Theorem (`cand101Rule_typed`)**: Every firing entry of `cand101Rule` (S1–S6 and C1–C26,
    across ALL `CandRecord` and `CandMgr` payloads) satisfies upstream `ValidRHS`! -/
theorem cand101Rule_typed (a b : CandCell) (k : Patch CandRecord CandMgr)
    (h : cand101Rule a b = some k) :
    ValidRHS (cellSignature CandRecord CandMgr) a b k.rhs := by
  rw [stripPayload_validRHS_iff]
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [cand101Rule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [cand101Rule] at h
        | neg =>
          simp only [cand101Rule, Option.some.injEq] at h
          subst h
          cases hf : fuseManagers mA mB with
          | none => simpa [hf, Net.mapLabels, stripPayload] using s6_skeleton_valid.1
          | some pm =>
            rcases pm with ⟨orient, m⟩
            cases orient with
            | pos => simpa [hf, Net.mapLabels, stripPayload] using s6_skeleton_valid.2.1
            | neg => simpa [hf, Net.mapLabels, stripPayload] using s6_skeleton_valid.2.2
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [cand101Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mA with
          | afL _ _ | afR _ _ =>
            simpa [Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid tagB hb).1
          | afE _ _ bp bg =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simpa [Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid .eraNeg rfl).1
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid tagB hb).2
        · have hne : (tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [cand101Rule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [cand101Rule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [cand101Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mB with
          | afL _ _ | afR _ _ =>
            simpa [Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid tagA ha).1
          | afE _ _ bp bg =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simpa [Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid .eraPos rfl).1
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid tagA ha).2
        · have hne : (tagA.principal != .pos) = true := by
            cases hp : tagA.principal <;> simp_all
          simp [cand101Rule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
            simp [ha, hb]
          simp only [cand101Rule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (cand101PairingBit rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            dsimp only [stripPayload]
            rw [stripPayload_decorateCommitRhs]
            have hall := commit_skeleton_valid tagA tagB ha hb
              (cand101PairingBit rA rB) rA.acc0 rA.acc1 rB.acc0 rB.acc1
            rw [hnat] at hall
            exact hall
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [cand101Rule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [cand101Rule, hcond] at h

/-- Initial record assignment on the compiled native net `compileRoot A t`. -/
def cand101InitRecord (i : Nat) (tag : Tag) : CandRecord :=
  { acc0 := false
  , acc1 := false
  , mode := match tag with
            | .lam | .app | .lapp | .dupPos | .dupNeg => .polPos
            | _ => .polNeg
  , cacheHit := false
  , pairingTag := i % 2 == 1 }

/-- Initial decorated net for Candidate 101 (`EdgeDecoration.core`, zero initial managers). -/
def cand101Initial (A : Placement) (t : Term) : Net CandCell :=
  let base := compileRoot A t
  ⟨base.nodes.map (fun (i, a) => (i, .core a (cand101InitRecord i a))), base.wires⟩

theorem cand101Initial_wf (A : Placement) (t : Term) (closed : t.Closed) :
    (cand101Initial A t).WellFormed (cellSignature CandRecord CandMgr) [.neg] := by
  have hBase : (compileRoot A t).WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed A t closed
  have hEq : (cand101Initial A t).mapLabels stripPayload =
      (compileRoot A t).mapLabels (fun a => Cell.core a ()) := by
    unfold cand101Initial Net.mapLabels
    simp only [List.map_map]
    rfl
  have h1 := mapLabels_wellFormed_iff (cellSignature CandRecord CandMgr)
    (cellSignature Unit Unit) stripPayload
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) [.neg] (cand101Initial A t)
  have h2 := mapLabels_wellFormed_iff nativeSignature
    (cellSignature Unit Unit) (fun a => Cell.core a ())
    (fun _ => rfl) (fun _ => rfl) [.neg] (compileRoot A t)
  exact h1.mp (hEq ▸ h2.mpr hBase)

/-- **Bridge `B1` (`cand101Impl`)**: Live upstream `S8S10.Implementation CandRecord CandMgr`
    instantiating Candidate 101's 10-tag BipolarAF + 3-manager (`afL`/`afR`/`afE`) machine! -/
def cand101Impl : Implementation CandRecord CandMgr where
  rule := cand101Rule
  typed := cand101Rule_typed
  initial := cand101Initial
  decoration _ _ _ := EdgeDecoration.core cand101InitRecord
  initialWF := cand101Initial_wf

/-- Every polarized `(pos, neg)` active pair in `CandCell` has an explicit rule entry. -/
theorem cand101Rule_total (a b : CandCell)
    (ha : (cellSignature CandRecord CandMgr).principal a = .pos)
    (hb : (cellSignature CandRecord CandMgr).principal b = .neg) :
    ∃ patch, cand101Rule a b = some patch := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => cases ha
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => cases hb
        | neg => exact ⟨_, rfl⟩
      | core tagB rB =>
        have hnb : tagB.principal = .neg := hb
        have hne : (tagB.principal != .neg) = false := by simp [hnb]
        unfold cand101Rule
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
  | core tagA rA =>
    have hpa : tagA.principal = .pos := ha
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => cases hb
      | neg =>
        have hne : (tagA.principal != .pos) = false := by simp [hpa]
        unfold cand101Rule
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
    | core tagB rB =>
      have hnb : tagB.principal = .neg := hb
      have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
        simp [hpa, hnb]
      have hSome := nativeRhs_total tagA tagB hpa hnb (cand101PairingBit rA rB)
      cases hnat : nativeRhs (cand101PairingBit rA rB) tagA tagB with
      | none => simp [hnat] at hSome
      | some base =>
        unfold cand101Rule
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat]
        exact ⟨_, rfl⟩

/-- **`B1` / `B3` Completeness (`cand101_enabledTotal`)**:
    `cand101Impl` unconditionally satisfies upstream `EnabledTotal`. -/
theorem cand101_enabledTotal : EnabledTotal cand101Impl := by
  intro _ _ _ _ _ a b enabled
  exact cand101Rule_total a b enabled.2.2.2.1 enabled.2.2.2.2.1

/-! ============================================================================
    PART 2 (`B2`) — Live Upstream `S8S10.PrefixCost.Certificate` (`(4, 6, 21)`)
    ============================================================================ -/

section PrefixCostBridge

private theorem managerCount_coreMap (f : Nat → Tag → CandRecord) (g : Net Tag) :
    managerCount (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandCell))), g.wires⟩ : Net CandCell) = 0 := by
  unfold managerCount
  dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp [ih]

private theorem managerCount_mapCore (rA rB : CandRecord) (g : Net Tag) :
    managerCount (g.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) = 0 :=
  managerCount_coreMap (fun _ t => childCoreRecord rA rB t) g

private theorem netWeight_coreMap (w : CandCell → Nat)
    (hCore : ∀ t r, w (.core t r) = 0)
    (f : Nat → Tag → CandRecord) (g : Net Tag) :
    netWeight w (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandCell))), g.wires⟩ : Net CandCell) = 0 := by
  unfold netWeight
  dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.sum_cons, hCore, Nat.zero_add]
    exact ih

private theorem managerCount_attachPinMgr (k : Nat) (o : Polarity) (m : CandMgr) (g : Net CandCell) :
    managerCount (attachPinMgr k o m g) = 1 + managerCount g := by
  unfold attachPinMgr managerCount
  simp [Nat.add_comm]

private theorem managerCount_optAttachPinMgr (k : Nat) (o : Polarity) (om : Option CandMgr)
    (g : Net CandCell) :
    managerCount (optAttachPinMgr k o om g) = (if om.isSome then 1 else 0) + managerCount g := by
  cases om with
  | none => simp [optAttachPinMgr]
  | some m => simp [optAttachPinMgr, managerCount_attachPinMgr]

private theorem netWeight_attachPinMgr (w : CandCell → Nat) (k : Nat) (o : Polarity)
    (m : CandMgr) (g : Net CandCell) :
    netWeight w (attachPinMgr k o m g) = w (.manager o m) + netWeight w g := by
  unfold attachPinMgr netWeight
  simp [List.map_cons, List.sum_cons]

private theorem netWeight_optAttachPinMgr (w : CandCell → Nat) (k : Nat) (o : Polarity)
    (om : Option CandMgr) (g : Net CandCell) :
    netWeight w (optAttachPinMgr k o om g) =
      (match om with | none => 0 | some m => w (.manager o m)) + netWeight w g := by
  cases om with
  | none => simp [optAttachPinMgr]
  | some m => simp [optAttachPinMgr, netWeight_attachPinMgr]

private theorem cand101_initial_managerCount (A : Placement) (t : Term) :
    managerCount (cand101Impl.initial A t) = 0 :=
  managerCount_coreMap cand101InitRecord (compileRoot A t)

private theorem cand101_initial_liveWeight (w : CandCell → Nat)
    (hCore : ∀ tag r, w (.core tag r) = 0)
    (A : Placement) (t : Term) (closed : t.Closed) :
    liveWeight w (start cand101Impl A t closed) = 0 :=
  netWeight_coreMap w hCore cand101InitRecord (compileRoot A t)

private theorem optAttachPinMgr_pure_phys (k : Nat) (o : Polarity) (b p : Bool) (g : Net CandCell) :
    managerCount (optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none) g) ≤
      1 + managerCount g ∧
    netWeight physCellPhi (optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none) g) ≤
      4 + netWeight physCellPhi g := by
  cases b <;> simp [optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr,
    physCellPhi, bipolarCellWeight]

private theorem optAttachPinMgr_fuse_phys (k : Nat) (o : Polarity) (l r pA pB : Bool)
    (g : Net CandCell) :
    managerCount (optAttachPinMgr k o (fuseAuxFlags l r pA pB) g) ≤ 1 + managerCount g ∧
    netWeight physCellPhi (optAttachPinMgr k o (fuseAuxFlags l r pA pB) g) ≤
      6 + netWeight physCellPhi g := by
  cases l <;> cases r <;> simp [fuseAuxFlags, optAttachPinMgr, managerCount_attachPinMgr,
    netWeight_attachPinMgr, physCellPhi, bipolarCellWeight]

private theorem phys_pure_step {k : Nat} {o : Polarity} {b p : Bool} {g : Net CandCell}
    {bm pm : Nat} (hm : managerCount g ≤ bm) (hp : netWeight physCellPhi g ≤ pm) :
    managerCount (optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none) g) ≤ 1 + bm ∧
    netWeight physCellPhi (optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none) g) ≤ 4 + pm := by
  have ⟨h1, h2⟩ := optAttachPinMgr_pure_phys k o b p g
  omega

private theorem phys_fuse_step {k : Nat} {o : Polarity} {l r pA pB : Bool} {g : Net CandCell}
    {bm pm : Nat} (hm : managerCount g ≤ bm) (hp : netWeight physCellPhi g ≤ pm) :
    managerCount (optAttachPinMgr k o (fuseAuxFlags l r pA pB) g) ≤ 1 + bm ∧
    netWeight physCellPhi (optAttachPinMgr k o (fuseAuxFlags l r pA pB) g) ≤ 6 + pm := by
  have ⟨h1, h2⟩ := optAttachPinMgr_fuse_phys k o l r pA pB g
  omega

private theorem decorateCommitRhs_phys_bound (tagA tagB : Tag) (same : Bool)
    (rA rB : CandRecord) (base : Net Tag) :
    managerCount (decorateCommitRhs tagA tagB same rA rB base) +
      netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 20 ∧
    netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 16 := by
  have hZM : managerCount (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) ≤ 0 :=
    Nat.le_of_eq (managerCount_mapCore rA rB base)
  have hZP : netWeight physCellPhi (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) ≤ 0 :=
    Nat.le_of_eq (netWeight_coreMap physCellPhi (fun _ _ => rfl) (fun _ t => childCoreRecord rA rB t) base)
  have p1 : ∀ (k : Nat) (o : Polarity) (b p : Bool),
      let g := optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none)
        (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell)))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k o b p
    have ⟨a, c⟩ := phys_pure_step (k := k) (o := o) (b := b) (p := p) hZM hZP
    omega
  have p2 : ∀ (k0 : Nat) (o0 : Polarity) (b0 p0 : Bool) (k1 : Nat) (o1 : Polarity) (b1 p1 : Bool),
      let g := optAttachPinMgr k1 o1 (if b1 then some (CandMgr.afL p1 false) else none)
        (optAttachPinMgr k0 o0 (if b0 then some (CandMgr.afL p0 false) else none)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 b0 p0 k1 o1 b1 p1
    have ⟨a0, c0⟩ := phys_pure_step (k := k0) (o := o0) (b := b0) (p := p0) hZM hZP
    have ⟨a1, c1⟩ := phys_pure_step (k := k1) (o := o1) (b := b1) (p := p1) a0 c0
    omega
  have p3 : ∀ (k0 : Nat) (o0 : Polarity) (b0 p0 : Bool) (k1 : Nat) (o1 : Polarity) (b1 p1 : Bool)
      (k2 : Nat) (o2 : Polarity) (b2 p2 : Bool),
      let g := optAttachPinMgr k2 o2 (if b2 then some (CandMgr.afL p2 false) else none)
        (optAttachPinMgr k1 o1 (if b1 then some (CandMgr.afL p1 false) else none)
          (optAttachPinMgr k0 o0 (if b0 then some (CandMgr.afL p0 false) else none)
            (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell)))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 b0 p0 k1 o1 b1 p1 k2 o2 b2 p2
    have ⟨a0, c0⟩ := phys_pure_step (k := k0) (o := o0) (b := b0) (p := p0) hZM hZP
    have ⟨a1, c1⟩ := phys_pure_step (k := k1) (o := o1) (b := b1) (p := p1) a0 c0
    have ⟨a2, c2⟩ := phys_pure_step (k := k2) (o := o2) (b := b2) (p := p2) a1 c1
    omega
  have p4 : ∀ (k0 : Nat) (o0 : Polarity) (b0 p0 : Bool) (k1 : Nat) (o1 : Polarity) (b1 p1 : Bool)
      (k2 : Nat) (o2 : Polarity) (b2 p2 : Bool) (k3 : Nat) (o3 : Polarity) (b3 p3 : Bool),
      let g := optAttachPinMgr k3 o3 (if b3 then some (CandMgr.afL p3 false) else none)
        (optAttachPinMgr k2 o2 (if b2 then some (CandMgr.afL p2 false) else none)
          (optAttachPinMgr k1 o1 (if b1 then some (CandMgr.afL p1 false) else none)
            (optAttachPinMgr k0 o0 (if b0 then some (CandMgr.afL p0 false) else none)
              (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 b0 p0 k1 o1 b1 p1 k2 o2 b2 p2 k3 o3 b3 p3
    have ⟨a0, c0⟩ := phys_pure_step (k := k0) (o := o0) (b := b0) (p := p0) hZM hZP
    have ⟨a1, c1⟩ := phys_pure_step (k := k1) (o := o1) (b := b1) (p := p1) a0 c0
    have ⟨a2, c2⟩ := phys_pure_step (k := k2) (o := o2) (b := b2) (p := p2) a1 c1
    have ⟨a3, c3⟩ := phys_pure_step (k := k3) (o := o3) (b := b3) (p := p3) a2 c2
    omega
  have f1 : ∀ (k : Nat) (o : Polarity) (l r pA pB : Bool),
      let g := optAttachPinMgr k o (fuseAuxFlags l r pA pB)
        (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell)))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k o l r pA pB
    have ⟨a, c⟩ := phys_fuse_step (k := k) (o := o) (l := l) (r := r) (pA := pA) (pB := pB) hZM hZP
    omega
  have f2 : ∀ (k0 : Nat) (o0 : Polarity) (l0 r0 pA0 pB0 : Bool)
      (k1 : Nat) (o1 : Polarity) (l1 r1 pA1 pB1 : Bool),
      let g := optAttachPinMgr k1 o1 (fuseAuxFlags l1 r1 pA1 pB1)
        (optAttachPinMgr k0 o0 (fuseAuxFlags l0 r0 pA0 pB0)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 l0 r0 pA0 pB0 k1 o1 l1 r1 pA1 pB1
    have ⟨a0, c0⟩ := phys_fuse_step (k := k0) (o := o0) (l := l0) (r := r0) (pA := pA0) (pB := pB0) hZM hZP
    have ⟨a1, c1⟩ := phys_fuse_step (k := k1) (o := o1) (l := l1) (r := r1) (pA := pA1) (pB := pB1) a0 c0
    omega
  unfold decorateCommitRhs
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals try (cases same <;> simp only [Bool.false_eq_true, ↓reduceIte])
  all_goals
    first
    | exact ⟨by omega, by omega⟩
    | exact p1 ..
    | exact p2 ..
    | exact p3 ..
    | exact p4 ..
    | exact f1 ..
    | exact f2 ..

private theorem physCellPhi_mgr_bounds (s : Polarity) (m : CandMgr) :
    4 ≤ physCellPhi (.manager s m) ∧ physCellPhi (.manager s m) ≤ 6 := by
  cases m <;> simp [physCellPhi, bipolarCellWeight]

/-- Local BipolarAF `(4, 6, 21)` accounting inequality AND sharp silent-drop / commit-birth
    bounds across ALL rules S1–S6 and C1–C26 of `cand101Rule`. -/
theorem cand101Rule_phys_bounds (a b : CandCell) (patch : Patch CandRecord CandMgr)
    (h : cand101Rule a b = some patch) :
    (1 + managerCount patch.rhs + netWeight physCellPhi patch.rhs ≤
      physCellPhi a + physCellPhi b + commitCredit 21 ⟨patch.commit, managerCount patch.rhs⟩) ∧
    (patch.commit = none →
      netWeight physCellPhi patch.rhs + 2 ≤ physCellPhi a + physCellPhi b) ∧
    (patch.commit.isSome = true →
      netWeight physCellPhi patch.rhs ≤ physCellPhi a + physCellPhi b + 16) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [cand101Rule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [cand101Rule] at h
        | neg =>
          simp only [cand101Rule, Option.some.injEq] at h
          subst h
          have hA := (physCellPhi_mgr_bounds .pos mA).1
          have hB := (physCellPhi_mgr_bounds .neg mB).1
          cases fuseManagers mA mB with
          | none =>
            simp only [managerCount, netWeight, commitCredit, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, List.countP_nil, List.map_nil, List.sum_nil]
            exact ⟨by omega, fun _ => by omega, fun hc => by cases hc⟩
          | some pm =>
            rcases pm with ⟨orient, m⟩
            have hM := (physCellPhi_mgr_bounds orient m).2
            cases orient <;>
              (simp only [managerCount, netWeight, commitCredit, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
               exact ⟨by omega, fun _ => by omega, fun hc => by cases hc⟩)
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [cand101Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mA with
          | afL _ _ | afR _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ bp bg =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [cand101Rule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [cand101Rule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [cand101Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mB with
          | afL _ _ | afR _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ bp bg =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [cand101Rule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
            simp [ha, hb]
          simp only [cand101Rule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (cand101PairingBit rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            have hB := decorateCommitRhs_phys_bound tagA tagB (cand101PairingBit rA rB) rA rB base
            have hA0 : physCellPhi (.core tagA rA) = 0 := rfl
            have hB0 : physCellPhi (.core tagB rB) = 0 := rfl
            simp only [commitCredit, Option.isSome_some, ↓reduceIte, hA0, hB0, Nat.add_zero]
            exact ⟨by omega, fun hc => Option.noConfusion hc, fun _ => hB.2⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [cand101Rule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [cand101Rule, hcond] at h

/-- **Bridge `B2` (`cand101_prefixCert`)**: Live upstream `S8S10.PrefixCost.Certificate`
    for Candidate 101 at `(w_pure = 4, w_two = 6, budget n = 5 * n, rate = 21)`! -/
def cand101_prefixCert :
    PrefixCost.Certificate cand101Impl (fun n => 5 * n) 21 where
  potential := liveWeight physCellPhi
  initial A t closed := by
    rw [cand101_initial_managerCount, cand101_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    omega
  step edge :=
    liveWeight_fire_bound physCellPhi (fun c => 1 + c.managers) (commitCredit 21)
      (fun a b p hp => (cand101Rule_phys_bounds a b p hp).1) edge

/-- Live upstream prefix bound: `Cost.work + Φ(g) ≤ 5n + 21u` on EVERY finite trace
    (zero termination or scheduling assumption). -/
theorem cand101_prefix_work_5n_21u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live cand101Impl}
    (path : Trace (LiveFire cand101Impl) cs (start cand101Impl A t ct) g) :
    Cost.work (managerCount (cand101Impl.initial A t)) cs +
        cand101_prefixCert.potential g ≤
      5 * (compileRoot A t).nodes.length + 21 * (cs.filterMap Charge.commit).length :=
  cand101_prefixCert.prefix ct path

/-- Live upstream administrative-livelock exclusion: NO reachable live state admits an
    infinite silent run! -/
theorem cand101_noInfiniteSilent (g : Live cand101Impl) :
    ¬ InfiniteRun (SilentStep cand101Impl) g :=
  cand101_prefixCert.noInfiniteSilent g

/-- Count of silent (non-commit) physical steps in a `List Charge`. -/
def silentCount (cs : List Charge) : Nat :=
  (cs.filter fun c => c.commit.isNone).length

private theorem silentCount_cons (c : Charge) (cs : List Charge) :
    silentCount (c :: cs) = (if c.commit.isNone then 1 else 0) + silentCount cs := by
  unfold silentCount
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

private theorem commitCount_cons (c : Charge) (cs : List Charge) :
    ((c :: cs).filterMap Charge.commit).length =
      (if c.commit.isSome then 1 else 0) + (cs.filterMap Charge.commit).length := by
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

/-- Per-step sharp silent-drop / commit-birth inequality on live `LiveFire cand101Impl`. -/
theorem cand101_live_sharp_step {g h : Live cand101Impl} {c : Charge}
    (step : LiveFire cand101Impl g c h) :
    2 * (if c.commit.isNone then 1 else 0) + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (if c.commit.isSome then 1 else 0) := by
  refine liveWeight_fire_bound physCellPhi
    (fun ch => 2 * (if ch.commit.isNone then 1 else 0))
    (fun ch => 16 * (if ch.commit.isSome then 1 else 0)) ?_ step
  intro a b patch hp
  have hB := cand101Rule_phys_bounds a b patch hp
  cases hc : patch.commit with
  | none =>
    have hS := hB.2.1 hc
    simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
    omega
  | some _ =>
    have hC := hB.2.2 (by simp [hc])
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
    omega

/-- Segment sharp silent-step potential telescoping on `Trace (LiveFire cand101Impl)`. -/
theorem cand101_segment_silent_8u {g h : Live cand101Impl} {cs : List Charge}
    (path : Trace (LiveFire cand101Impl) cs g h) :
    2 * silentCount cs + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (cs.filterMap Charge.commit).length := by
  induction path with
  | nil => simp [silentCount]
  | cons edge _ ih =>
    have hStep := cand101_live_sharp_step edge
    rw [silentCount_cons, commitCount_cons]
    omega

/-- **Live Sharp Silent-Step Bounds (`T_silent ≤ 8u` and `T_silent ≤ 14u`)**:
    Every finite trace from `start cand101Impl A t ct` satisfies `silentCount cs ≤ 8 * u`
    (hence `≤ 14 * u`), independent of source size `n` and scheduler! -/
theorem cand101_silent_steps_8u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live cand101Impl}
    (path : Trace (LiveFire cand101Impl) cs (start cand101Impl A t ct) g) :
    silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length := by
  have hSeg := cand101_segment_silent_8u path
  rw [cand101_initial_liveWeight physCellPhi (fun _ _ => rfl)] at hSeg
  omega

theorem cand101_silent_steps_14u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live cand101Impl}
    (path : Trace (LiveFire cand101Impl) cs (start cand101Impl A t ct) g) :
    silentCount cs ≤ 14 * (cs.filterMap Charge.commit).length :=
  Nat.le_trans (cand101_silent_steps_8u ct path) (Nat.mul_le_mul_right _ (by decide))

/-- **Componentwise Optimality on Live `cand101Rule`**:
    Any BipolarAF potential weights `(wPure, wTwo, rate)` satisfying the live
    `PrefixCost.Certificate` step inequality across all entries of `cand101Rule`
    MUST obey `4 ≤ wPure`, `6 ≤ wTwo`, and `21 ≤ rate`! -/
theorem cand101_weights_4_6_21_unique_min {wPure wTwo rate : Nat}
    (hValid : ∀ a b patch, cand101Rule a b = some patch →
      1 + managerCount patch.rhs + netWeight (bipolarCellWeight wPure wTwo) patch.rhs ≤
        bipolarCellWeight wPure wTwo a + bipolarCellWeight wPure wTwo b +
          commitCredit rate ⟨patch.commit, managerCount patch.rhs⟩) :
    4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate := by
  let rFull : CandRecord := ⟨true, true, .polPos, false, true⟩
  let rOpp  : CandRecord := ⟨true, true, .polPos, false, false⟩
  -- Witness 1 (S4 on `afE >< app`): `2 + wPure ≤ wTwo`
  have hS4 : 2 + wPure ≤ wTwo := by
    have h := hValid (.manager .pos (.afE false false false false)) (.core .app rFull) _ rfl
    simpa [managerCount, netWeight, bipolarCellWeight, commitCredit] using h
  -- Witness 2 (S6 on `afL >< afL → afE`): `2 + wTwo ≤ 2 * wPure`
  have hS6 : 2 + wTwo ≤ wPure + wPure := by
    have h := hValid (.manager .pos (.afL false false)) (.manager .neg (.afL false false)) _ rfl
    simpa [managerCount, netWeight, bipolarCellWeight, commitCredit] using h
  -- Witness 3 (C23 COMM `dupPos >< dupNeg` with `rFull`, `rOpp` → 4 pure `afL` managers): `5 + 4 * wPure ≤ rate`
  have hC23 : 5 + 4 * wPure ≤ rate := by
    have hTot := nativeRhs_total .dupPos .dupNeg rfl rfl false
    cases hnat : nativeRhs false .dupPos .dupNeg with
    | none => simp [hnat] at hTot
    | some base =>
      have hRule : cand101Rule (.core .dupPos rFull) (.core .dupNeg rOpp) =
          some ⟨decorateCommitRhs .dupPos .dupNeg false rFull rOpp base,
                some (actionOf .dupPos .dupNeg false)⟩ := by
        simp [cand101Rule, cand101PairingBit, Tag.principal, rFull, rOpp, hnat]
      have h := hValid (.core .dupPos rFull) (.core .dupNeg rOpp) _ hRule
      have hZM := managerCount_mapCore rFull rOpp base
      have hZP : netWeight (bipolarCellWeight wPure wTwo)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rFull rOpp t) : CandCell))) = 0 :=
        netWeight_coreMap (bipolarCellWeight wPure wTwo) (fun _ _ => rfl)
          (fun _ t => childCoreRecord rFull rOpp t) base
      simp only [decorateCommitRhs, rFull, rOpp, Bool.false_eq_true, ↓reduceIte,
        optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr,
        commitCredit, Option.isSome_some] at h
      change 1 + (1 + (1 + (1 + (1 + managerCount (base.mapLabels (fun t => (Cell.core t (childCoreRecord rFull rOpp t) : CandCell))))))) +
          (bipolarCellWeight wPure wTwo (.manager _ (.afL false false)) +
            (bipolarCellWeight wPure wTwo (.manager _ (.afL false false)) +
              (bipolarCellWeight wPure wTwo (.manager _ (.afL true false)) +
                (bipolarCellWeight wPure wTwo (.manager _ (.afL true false)) +
                  netWeight (bipolarCellWeight wPure wTwo) (base.mapLabels (fun t => (Cell.core t (childCoreRecord rFull rOpp t) : CandCell))))))) ≤
        bipolarCellWeight wPure wTwo (.core .dupPos rFull) +
          bipolarCellWeight wPure wTwo (.core .dupNeg rOpp) + rate at h
      rw [hZM, hZP] at h
      simp only [bipolarCellWeight] at h
      omega
  omega

end PrefixCostBridge

/-! ============================================================================
    PART 3 (`B4`) — Injective `BitEncoding`s, `HardwareCost.CostModel` & `Certificate`
    ============================================================================ -/

section HardwareCostBridge

def encodeFPlusMode : FPlusMode → List Bool
  | .polPos       => [false, false]
  | .polNeg       => [false, true]
  | .polMix       => [true,  false]
  | .subUnitGuard => [true,  true]

theorem encodeFPlusMode_inj : Function.Injective encodeFPlusMode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact 6-bit injective `BitEncoding CandRecord`. -/
def candRecordEnc : BitEncoding CandRecord where
  encode r := r.acc0 :: r.acc1 :: r.cacheHit :: r.pairingTag :: encodeFPlusMode r.mode
  injective := by
    rintro ⟨a0, a1, m1, c1, p1⟩ ⟨b0, b1, m2, c2, p2⟩ h
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, hm⟩
    cases encodeFPlusMode_inj hm
    rfl

theorem candRecordEnc_width (r : CandRecord) : candRecordEnc.width r = 6 := by
  rcases r with ⟨a0, a1, m, c, p⟩
  cases m <;> rfl

/-- Exact injective `BitEncoding CandMgr` (`afL`/`afR` = 4 bits, `afE` = 6 bits). -/
def candMgrEnc : BitEncoding CandMgr where
  encode
    | .afL p g       => [false, false, p, g]
    | .afR p g       => [false, true,  p, g]
    | .afE fp fg bp bg => [true, false, fp, fg, bp, bg]
  injective := by
    intro x y h
    cases x <;> cases y <;> cases h
    all_goals rfl

theorem candMgrEnc_width_afL (p g : Bool) : candMgrEnc.width (.afL p g) = 4 := rfl
theorem candMgrEnc_width_afR (p g : Bool) : candMgrEnc.width (.afR p g) = 4 := rfl
theorem candMgrEnc_width_afE (fp fg bp bg : Bool) :
    candMgrEnc.width (.afE fp fg bp bg) = 6 := rfl

theorem candMgrEnc_width_le (m : CandMgr) : candMgrEnc.width m ≤ 6 := by
  cases m <;> simp [BitEncoding.width, candMgrEnc]

/-- Pigeonhole anti-cheating corollaries via live upstream `BitEncoding.finite_bounded`:
    at width 6, `CandRecord` and `CandMgr` represent strictly fewer than `2^7 = 128`
    distinct local states (no unbounded history or unary counter can hide in a cell). -/
theorem candRecord_finite_bounded {xs : List CandRecord} (nd : xs.Nodup) :
    xs.length < 2 ^ 7 :=
  candRecordEnc.finite_bounded 6 nd (fun r _ => by rw [candRecordEnc_width]; exact Nat.le_refl 6)

theorem candMgr_finite_bounded {xs : List CandMgr} (nd : xs.Nodup) :
    xs.length < 2 ^ 7 :=
  candMgrEnc.finite_bounded 6 nd (fun m _ => candMgrEnc_width_le m)

/-- **Bridge `B4` (`cand101CostModel`)**: Live upstream `HardwareCost.CostModel`
    using standard bit-linear step work `1 + cellBits a + cellBits b`. -/
def cand101CostModel : CostModel CandRecord CandMgr :=
  CostModel.bitLinear candRecordEnc candMgrEnc

theorem cand101CostModel_cellBits_core (t : Tag) (r : CandRecord) :
    cand101CostModel.cellBits (.core t r) = 6 :=
  candRecordEnc_width r

theorem cand101CostModel_cellBits_le (c : CandCell) :
    cand101CostModel.cellBits c ≤ 6 := by
  cases c with
  | core t r => rw [cand101CostModel_cellBits_core]; exact Nat.le_refl 6
  | manager _ m => exact candMgrEnc_width_le m

private theorem cand101CostModel_netBits_coreMap (f : Nat → Tag → CandRecord) (g : Net Tag) :
    cand101CostModel.netBits ⟨g.nodes.map (fun (i, a) => (i, .core a (f i a))), g.wires⟩ =
      6 * g.nodes.length := by
  unfold CostModel.netBits
  dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      cand101CostModel_cellBits_core, ih]
    omega

private theorem cand101CostModel_maxCellBits_coreMap (f : Nat → Tag → CandRecord) (g : Net Tag) :
    cand101CostModel.maxCellBits ⟨g.nodes.map (fun (i, a) => (i, .core a (f i a))), g.wires⟩ ≤ 6 := by
  unfold CostModel.maxCellBits
  dsimp only
  induction g.nodes with
  | nil => exact Nat.zero_le 6
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.foldr_cons, cand101CostModel_cellBits_core]
    omega

private theorem cand101CostModel_maxCellBits_le (g : Net CandCell) :
    cand101CostModel.maxCellBits g ≤ 6 := by
  unfold CostModel.maxCellBits
  induction g.nodes with
  | nil => exact Nat.zero_le 6
  | cons hd tl ih =>
    rcases hd with ⟨_, c⟩
    have hc := cand101CostModel_cellBits_le c
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨hc, ih⟩

private theorem cand101CostModel_netBits_attachPinMgr (k : Nat) (o : Polarity) (m : CandMgr)
    (g : Net CandCell) :
    cand101CostModel.netBits (attachPinMgr k o m g) =
      cand101CostModel.cellBits (.manager o m) + cand101CostModel.netBits g := by
  unfold attachPinMgr CostModel.netBits
  simp [List.map_cons, List.sum_cons]

private theorem cand101CostModel_netBits_optAttachPinMgr (k : Nat) (o : Polarity)
    (om : Option CandMgr) (g : Net CandCell) :
    cand101CostModel.netBits (optAttachPinMgr k o om g) =
      (match om with | none => 0 | some m => cand101CostModel.cellBits (.manager o m)) +
        cand101CostModel.netBits g := by
  cases om with
  | none => simp [optAttachPinMgr]
  | some m => simp [optAttachPinMgr, cand101CostModel_netBits_attachPinMgr]

private theorem nativeRhs_nodes_le_4 (same : Bool) (tagA tagB : Tag) (base : Net Tag)
    (h : nativeRhs same tagA tagB = some base) :
    base.nodes.length ≤ 4 := by
  have hall : (nativeRhs same tagA tagB).all (fun n => decide (n.nodes.length ≤ 4)) = true := by
    cases same <;> cases tagA <;> cases tagB <;> decide +kernel
  rw [h] at hall
  simpa using hall

private theorem hw_pure_step {k : Nat} {o : Polarity} {b p : Bool} {g : Net CandCell}
    {tot : Nat}
    (hg : managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ tot) :
    let g' := optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none) g
    managerCount g' + cand101CostModel.netBits g' + netWeight hwCellPhi g' ≤ 45 + tot := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, optAttachPinMgr]
    omega
  | true =>
    simp only [↓reduceIte, optAttachPinMgr]
    rw [managerCount_attachPinMgr, cand101CostModel_netBits_attachPinMgr, netWeight_attachPinMgr]
    have hb : cand101CostModel.cellBits (.manager o (.afL p false)) = 4 := rfl
    have hp : hwCellPhi (.manager o (.afL p false)) = 40 := rfl
    rw [hb, hp]
    omega

private theorem hw_fuse_step {k : Nat} {o : Polarity} {l r pA pB : Bool} {g : Net CandCell}
    {tot : Nat}
    (hg : managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ tot) :
    let g' := optAttachPinMgr k o (fuseAuxFlags l r pA pB) g
    managerCount g' + cand101CostModel.netBits g' + netWeight hwCellPhi g' ≤ 71 + tot := by
  cases l <;> cases r
  · dsimp only [fuseAuxFlags, optAttachPinMgr]; omega
  · dsimp only [fuseAuxFlags, optAttachPinMgr]
    rw [managerCount_attachPinMgr, cand101CostModel_netBits_attachPinMgr, netWeight_attachPinMgr]
    have hb : cand101CostModel.cellBits (.manager o (.afR pB false)) = 4 := rfl
    have hp : hwCellPhi (.manager o (.afR pB false)) = 40 := rfl
    rw [hb, hp]; omega
  · dsimp only [fuseAuxFlags, optAttachPinMgr]
    rw [managerCount_attachPinMgr, cand101CostModel_netBits_attachPinMgr, netWeight_attachPinMgr]
    have hb : cand101CostModel.cellBits (.manager o (.afL pA false)) = 4 := rfl
    have hp : hwCellPhi (.manager o (.afL pA false)) = 40 := rfl
    rw [hb, hp]; omega
  · dsimp only [fuseAuxFlags, optAttachPinMgr]
    rw [managerCount_attachPinMgr, cand101CostModel_netBits_attachPinMgr, netWeight_attachPinMgr]
    have hb : cand101CostModel.cellBits (.manager o (.afE pA false pB false)) = 6 := rfl
    have hp : hwCellPhi (.manager o (.afE pA false pB false)) = 64 := rfl
    rw [hb, hp]; omega

set_option maxHeartbeats 800000 in
private theorem decorateCommitRhs_hw_bound (tagA tagB : Tag) (same : Bool)
    (rA rB : CandRecord) (base : Net Tag) (hLen : base.nodes.length ≤ 4) :
    let rhs := decorateCommitRhs tagA tagB same rA rB base
    managerCount rhs + cand101CostModel.netBits rhs + netWeight hwCellPhi rhs ≤ 204 := by
  have hBase :
      managerCount (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) +
        cand101CostModel.netBits (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) +
        netWeight hwCellPhi (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) ≤ 24 := by
    have hZM := managerCount_mapCore rA rB base
    have hZP := netWeight_coreMap hwCellPhi (fun _ _ => rfl) (fun _ t => childCoreRecord rA rB t) base
    have hCB := cand101CostModel_netBits_coreMap (fun _ t => childCoreRecord rA rB t) base
    change managerCount (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))) +
        cand101CostModel.netBits ⟨base.nodes.map (fun (i, a) => (i, .core a (childCoreRecord rA rB a))), base.wires⟩ +
        netWeight hwCellPhi ⟨base.nodes.map (fun (i, a) => (i, (Cell.core a (childCoreRecord rA rB a) : CandCell))), base.wires⟩ ≤ 24
    rw [hZM, hZP, hCB]
    omega
  have p1 : ∀ (k : Nat) (o : Polarity) (b p : Bool),
      let g := optAttachPinMgr k o (if b then some (CandMgr.afL p false) else none)
        (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell)))
      managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ 204 := by
    intro k o b p
    have h1 := hw_pure_step (k := k) (o := o) (b := b) (p := p) hBase
    omega
  have p2 : ∀ (k0 : Nat) (o0 : Polarity) (b0 p0 : Bool) (k1 : Nat) (o1 : Polarity) (b1 p1 : Bool),
      let g := optAttachPinMgr k1 o1 (if b1 then some (CandMgr.afL p1 false) else none)
        (optAttachPinMgr k0 o0 (if b0 then some (CandMgr.afL p0 false) else none)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))))
      managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ 204 := by
    intro k0 o0 b0 p0 k1 o1 b1 p1
    have h1 := hw_pure_step (k := k0) (o := o0) (b := b0) (p := p0) hBase
    have h2 := hw_pure_step (k := k1) (o := o1) (b := b1) (p := p1) h1
    omega
  have p3 : ∀ (k0 : Nat) (o0 : Polarity) (b0 p0 : Bool) (k1 : Nat) (o1 : Polarity) (b1 p1 : Bool)
      (k2 : Nat) (o2 : Polarity) (b2 p2 : Bool),
      let g := optAttachPinMgr k2 o2 (if b2 then some (CandMgr.afL p2 false) else none)
        (optAttachPinMgr k1 o1 (if b1 then some (CandMgr.afL p1 false) else none)
          (optAttachPinMgr k0 o0 (if b0 then some (CandMgr.afL p0 false) else none)
            (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell)))))
      managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ 204 := by
    intro k0 o0 b0 p0 k1 o1 b1 p1 k2 o2 b2 p2
    have h1 := hw_pure_step (k := k0) (o := o0) (b := b0) (p := p0) hBase
    have h2 := hw_pure_step (k := k1) (o := o1) (b := b1) (p := p1) h1
    have h3 := hw_pure_step (k := k2) (o := o2) (b := b2) (p := p2) h2
    omega
  have p4 : ∀ (k0 : Nat) (o0 : Polarity) (b0 p0 : Bool) (k1 : Nat) (o1 : Polarity) (b1 p1 : Bool)
      (k2 : Nat) (o2 : Polarity) (b2 p2 : Bool) (k3 : Nat) (o3 : Polarity) (b3 p3 : Bool),
      let g := optAttachPinMgr k3 o3 (if b3 then some (CandMgr.afL p3 false) else none)
        (optAttachPinMgr k2 o2 (if b2 then some (CandMgr.afL p2 false) else none)
          (optAttachPinMgr k1 o1 (if b1 then some (CandMgr.afL p1 false) else none)
            (optAttachPinMgr k0 o0 (if b0 then some (CandMgr.afL p0 false) else none)
              (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))))))
      managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ 204 := by
    intro k0 o0 b0 p0 k1 o1 b1 p1 k2 o2 b2 p2 k3 o3 b3 p3
    have h1 := hw_pure_step (k := k0) (o := o0) (b := b0) (p := p0) hBase
    have h2 := hw_pure_step (k := k1) (o := o1) (b := b1) (p := p1) h1
    have h3 := hw_pure_step (k := k2) (o := o2) (b := b2) (p := p2) h2
    have h4 := hw_pure_step (k := k3) (o := o3) (b := b3) (p := p3) h3
    omega
  have f1 : ∀ (k : Nat) (o : Polarity) (l r pA pB : Bool),
      let g := optAttachPinMgr k o (fuseAuxFlags l r pA pB)
        (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell)))
      managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ 204 := by
    intro k o l r pA pB
    have h1 := hw_fuse_step (k := k) (o := o) (l := l) (r := r) (pA := pA) (pB := pB) hBase
    omega
  have f2 : ∀ (k0 : Nat) (o0 : Polarity) (l0 r0 pA0 pB0 : Bool)
      (k1 : Nat) (o1 : Polarity) (l1 r1 pA1 pB1 : Bool),
      let g := optAttachPinMgr k1 o1 (fuseAuxFlags l1 r1 pA1 pB1)
        (optAttachPinMgr k0 o0 (fuseAuxFlags l0 r0 pA0 pB0)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandCell))))
      managerCount g + cand101CostModel.netBits g + netWeight hwCellPhi g ≤ 204 := by
    intro k0 o0 l0 r0 pA0 pB0 k1 o1 l1 r1 pA1 pB1
    have h1 := hw_fuse_step (k := k0) (o := o0) (l := l0) (r := r0) (pA := pA0) (pB := pB0) hBase
    have h2 := hw_fuse_step (k := k1) (o := o1) (l := l1) (r := r1) (pA := pA1) (pB := pB1) h1
    omega
  unfold decorateCommitRhs
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals try (cases same <;> simp only [Bool.false_eq_true, ↓reduceIte])
  all_goals
    first
    | exact Nat.le_trans hBase (by decide)
    | exact p1 ..
    | exact p2 ..
    | exact p3 ..
    | exact p4 ..
    | exact f1 ..
    | exact f2 ..

private theorem hwCellPhi_mgr_margin (s : Polarity) (m : CandMgr) :
    36 + cand101CostModel.cellBits (.manager s m) ≤ hwCellPhi (.manager s m) ∧
    cand101CostModel.cellBits (.manager s m) ≤ 6 ∧
    hwCellPhi (.manager s m) ≤ 64 := by
  cases m <;>
    simp [cand101CostModel, CostModel.bitLinear, CostModel.cellBits,
      candMgrEnc_width_afL, candMgrEnc_width_afR, candMgrEnc_width_afE,
      hwCellPhi, bipolarCellWeight]

/-- Local hardware-cost accounting inequality across ALL rules S1–S6 and C1–C26
    at `(W_pure = 40, W_two = 64, rate = 217)`! -/
theorem cand101Rule_hw_bound (a b : CandCell) (patch : Patch CandRecord CandMgr)
    (h : cand101Rule a b = some patch) :
    let hc := HardwareCharge.ofRule cand101CostModel a b patch
    hc.computeWork + hc.base.managers + hc.bornBits + netWeight hwCellPhi patch.rhs ≤
      hwCellPhi a + hwCellPhi b + commitCredit 217 hc.base := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [cand101Rule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [cand101Rule] at h
        | neg =>
          simp only [cand101Rule, Option.some.injEq] at h
          subst h
          have hA := (hwCellPhi_mgr_margin .pos mA).1
          have hB := (hwCellPhi_mgr_margin .neg mB).1
          have hStep : cand101CostModel.stepWork (.manager .pos mA) (.manager .neg mB) =
              1 + cand101CostModel.cellBits (.manager .pos mA) +
                  cand101CostModel.cellBits (.manager .neg mB) := rfl
          cases fuseManagers mA mB with
          | none =>
            simp only [HardwareCharge.ofRule, hStep, commitCredit, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, managerCount, CostModel.netBits, netWeight,
              List.countP_nil, List.map_nil, List.sum_nil]
            omega
          | some pm =>
            rcases pm with ⟨orient, m⟩
            have ⟨_, hMb, hMp⟩ := hwCellPhi_mgr_margin orient m
            cases orient <;>
              (simp only [HardwareCharge.ofRule, hStep, commitCredit, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, managerCount, CostModel.netBits, netWeight,
                List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
               omega)
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [cand101Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mA with
          | afL fp fg =>
            simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
              CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afL, candRecordEnc_width,
              managerCount, netWeight, hwCellPhi, bipolarCellWeight,
              List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega
          | afR fp fg =>
            simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
              CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afR, candRecordEnc_width,
              managerCount, netWeight, hwCellPhi, bipolarCellWeight,
              List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega
          | afE fp fg bp bg =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
                CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afE, candRecordEnc_width,
                managerCount, netWeight, hwCellPhi, bipolarCellWeight, beq_self_eq_true,
                List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
              omega
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp only [heraB, HardwareCharge.ofRule, commitCredit, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
                CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afE, candMgrEnc_width_afR,
                candRecordEnc_width, managerCount, netWeight, hwCellPhi, bipolarCellWeight,
                List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
              omega
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [cand101Rule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [cand101Rule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [cand101Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mB with
          | afL fp fg =>
            simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
              CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afL, candRecordEnc_width,
              managerCount, netWeight, hwCellPhi, bipolarCellWeight,
              List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega
          | afR fp fg =>
            simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
              CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afR, candRecordEnc_width,
              managerCount, netWeight, hwCellPhi, bipolarCellWeight,
              List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]
            omega
          | afE fp fg bp bg =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
                CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afE, candRecordEnc_width,
                managerCount, netWeight, hwCellPhi, bipolarCellWeight, beq_self_eq_true,
                List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
              omega
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp only [heraB, HardwareCharge.ofRule, commitCredit, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, cand101CostModel, CostModel.bitLinear,
                CostModel.netBits, CostModel.cellBits, candMgrEnc_width_afE, candMgrEnc_width_afR,
                candRecordEnc_width, managerCount, netWeight, hwCellPhi, bipolarCellWeight,
                List.countP_cons, List.countP_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
              omega
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [cand101Rule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
            simp [ha, hb]
          simp only [cand101Rule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (cand101PairingBit rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            have hBaseLen : base.nodes.length ≤ 4 := nativeRhs_nodes_le_4 _ _ _ _ hnat
            have hRhs := decorateCommitRhs_hw_bound tagA tagB (cand101PairingBit rA rB) rA rB base hBaseLen
            have hWork : cand101CostModel.stepWork (.core tagA rA) (.core tagB rB) = 13 := by
              simp [cand101CostModel, CostModel.bitLinear, candRecordEnc_width]
            have hA0 : hwCellPhi (.core tagA rA) = 0 := rfl
            have hB0 : hwCellPhi (.core tagB rB) = 0 := rfl
            simp only [HardwareCharge.ofRule, commitCredit, Option.isSome_some, ↓reduceIte,
              hWork, hA0, hB0, Nat.add_zero]
            omega
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [cand101Rule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [cand101Rule, hcond] at h

/-- **Bridge `B4` (`cand101_hwCert`)**: Live upstream `S8S10.HardwareCost.Certificate`
    for Candidate 101 with `budget n = 6 * n`, `rate = 217`, and `widthBound _ = 6`! -/
def cand101_hwCert :
    HardwareCost.Certificate cand101Impl cand101CostModel (fun n => 6 * n) 217 (fun _ => 6) where
  potential := liveWeight hwCellPhi
  initialWork A t closed := by
    rw [cand101_initial_managerCount, cand101_initial_liveWeight hwCellPhi (fun _ _ => rfl)]
    have hBits := cand101CostModel_netBits_coreMap cand101InitRecord (compileRoot A t)
    change 0 + cand101CostModel.netBits (cand101Initial A t) + 0 ≤ 6 * (compileRoot A t).nodes.length
    unfold cand101Initial
    rw [hBits]
    omega
  stepWork edge :=
    liveWeight_measured_bound cand101CostModel hwCellPhi (fun hc => commitCredit 217 hc.base)
      cand101Rule_hw_bound edge
  initialWidth A t _ :=
    cand101CostModel_maxCellBits_coreMap cand101InitRecord (compileRoot A t)
  stepWidth := by
    intro _ _ _ g h _ _ _ edge
    rcases g with ⟨gv, _⟩
    rcases h with ⟨hv, _⟩
    change MeasuredFire cand101Impl.toMachine cand101CostModel gv _ hv at edge
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      simp only [HardwareCharge.ofRule]
      have ha := cand101CostModel_cellBits_le a
      have hb := cand101CostModel_cellBits_le b
      have hr := cand101CostModel_maxCellBits_le patch.rhs
      omega

/-- Unconditional live `FixedBitWidth 6` theorem (valid on ALL runs, including divergent inputs). -/
theorem cand101_fixedBitWidth : FixedBitWidth cand101Impl cand101CostModel 6 :=
  cand101_hwCert.peakWidth

/-- Schedule-invariant hardware work and peak bit-width inherited from live upstream. -/
theorem cand101_labelDiamond :
    LabelDiamond (LiveMeasuredFire cand101Impl cand101CostModel) :=
  HardwareCost.labelDiamond cand101Impl cand101CostModel

end HardwareCostBridge

/-! ============================================================================
    PART 4 (`B5`) — Live Upstream `S8S10.RAMPotential.Certificate` (4-Component `Ψ`)
                    & Live `factorize_prefix_ram_work` PolyRAM Factorization Bridge
    ============================================================================ -/

section RAMPotentialBridge

/-- Genuine 4-component RAM potential decomposition `Ψ = Φ_net + Φ_rope + Φ_query + Φ_memory`
    matching Candidate 101's 4-layer architecture:
    - `phiNet`    (`4` pure / `6` two):  physical BipolarAF `(4, 6, 21)` potential
    - `phiRope`   (`16` pure / `24` two): rope-bit allocation & handle-copying potential
    - `phiQuery`  (`12` pure / `22` two): local compute / absorption query potential
    - `phiMemory` (`8` pure / `12` two):  inline cache & cell-memory reclamation potential
    Exact sum: `4 + 16 + 12 + 8 = 40` (pure) and `6 + 24 + 22 + 12 = 64` (two-sided). -/
def cand101PotentialComponents : PotentialComponents cand101Impl where
  phiNet    := liveWeight (bipolarCellWeight 4 6)
  phiRope   := liveWeight (bipolarCellWeight 16 24)
  phiQuery  := liveWeight (bipolarCellWeight 12 22)
  phiMemory := liveWeight (bipolarCellWeight 8 12)

theorem cand101PotentialComponents_total_eq (g : Live cand101Impl) :
    cand101PotentialComponents.total g = liveWeight hwCellPhi g := by
  unfold PotentialComponents.total cand101PotentialComponents liveWeight
  have h1 : graphWeight (bipolarCellWeight 4 6) g.val +
      graphWeight (bipolarCellWeight 16 24) g.val =
      graphWeight (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 16 24 c) g.val :=
    (graphWeight_add _ _ g.val).symm
  have h2 : graphWeight (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 16 24 c) g.val +
      graphWeight (bipolarCellWeight 12 22) g.val =
      graphWeight (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 16 24 c +
        bipolarCellWeight 12 22 c) g.val :=
    (graphWeight_add _ _ g.val).symm
  have h3 : graphWeight (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 16 24 c +
      bipolarCellWeight 12 22 c) g.val +
      graphWeight (bipolarCellWeight 8 12) g.val =
      graphWeight (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 16 24 c +
        bipolarCellWeight 12 22 c + bipolarCellWeight 8 12 c) g.val :=
    (graphWeight_add _ _ g.val).symm
  rw [h1, h2, h3]
  congr 1
  funext c
  cases c with
  | core _ _ => rfl
  | manager _ m => cases m <;> rfl

private theorem one_le_polylogFactor (c n u : Nat) : 1 ≤ polylogFactor c n u := by
  unfold polylogFactor
  exact Nat.one_le_pow c (Nat.log2 (2 + n + u) + 1) (Nat.succ_pos _)

/-- **Bridge `B5` (`cand101_ramCert_polylog`)**: Live upstream `S8S10.RAMPotential.Certificate`
    for Candidate 101 at `initBudget n = 6 * n`, `stepRate = polylogStepRate 217 c`,
    and `widthBound _ = 6`, using the explicit 4-component potential `Ψ`. -/
def cand101_ramCert_polylog (c : Nat) :
    RAMPotential.Certificate cand101Impl cand101CostModel
      (fun n => 6 * n) (polylogStepRate 217 c) (fun _ => 6) where
  components := cand101PotentialComponents
  stepRate_mono n _ _ hle := polylogStepRate_mono 217 c n hle
  initialWork A t closed := by
    rw [cand101PotentialComponents_total_eq]
    exact cand101_hwCert.initialWork A t closed
  stepWork {A t} closed {pre g h hc} _ edge := by
    rw [cand101PotentialComponents_total_eq, cand101PotentialComponents_total_eq]
    have hHw : hc.computeWork + hc.base.managers + hc.bornBits + liveWeight hwCellPhi h ≤
        liveWeight hwCellPhi g + commitCredit 217 hc.base := cand101_hwCert.stepWork edge
    have hRate : 217 ≤ polylogStepRate 217 c (compileRoot A t).nodes.length
        (pre.filterMap fun e => e.base.commit).length := by
      unfold polylogStepRate
      have h1 := one_le_polylogFactor c (compileRoot A t).nodes.length
        (pre.filterMap fun e => e.base.commit).length
      calc
        217 = 217 * 1 := (Nat.mul_one 217).symm
        _ ≤ 217 * polylogFactor c _ _ := Nat.mul_le_mul_left 217 h1
    have hCred : commitCredit 217 hc.base ≤
        commitCredit (polylogStepRate 217 c (compileRoot A t).nodes.length
          (pre.filterMap fun e => e.base.commit).length) hc.base := by
      cases hcom : hc.base.commit <;> simp [commitCredit, hcom, hRate]
    omega
  initialWidth := cand101_hwCert.initialWidth
  stepWidth := by
    intro _ _ closed _ _ _ _ hpre edge
    exact cand101_hwCert.stepWidth closed hpre edge

/-- Live constant-rate (`c = 0`) specialization of `cand101_ramCert_polylog`. -/
def cand101_ramCert_linear :
    RAMPotential.Certificate cand101Impl cand101CostModel
      (fun n => 6 * n) (polylogStepRate 217 0) (fun _ => 6) :=
  cand101_ramCert_polylog 0

/-- Direct live instantiation of upstream `S8S10.RAMPotential.factorize_prefix_ram_work`
    combining `cand101_prefixCert` (`B2`: `5n + 21u`) with ANY per-step RAM bound `Tstep n u`
    (covering both `cand101CostModel` and Candidate 101's unbounded-handle `PureFPlus`/`LSRope`
    `allLAPP` VBF-SLP polynomial per-step bounds). -/
theorem cand101_factorized_ram_prefix
    {cm : CostModel CandRecord CandMgr} {I0 : Nat → Nat} {Tstep : Nat → Nat → Nat}
    (hInit : ∀ A t, t.Closed →
      managerCount (cand101Impl.initial A t) + cm.netBits (cand101Impl.initial A t) ≤
        I0 (compileRoot A t).nodes.length)
    (hStep : ∀ {A t} (ct : t.Closed) {hcs} {g : Live cand101Impl},
      Trace (LiveMeasuredFire cand101Impl cm) hcs (start cand101Impl A t ct) g →
      ∀ hc ∈ hcs,
        hc.computeWork + hc.base.managers + hc.bornBits ≤
          Tstep (compileRoot A t).nodes.length
            (hcs.filterMap fun e => e.base.commit).length)
    {A t} (ct : t.Closed) {hcs : List HardwareCharge} {g : Live cand101Impl}
    (path : Trace (LiveMeasuredFire cand101Impl cm) hcs (start cand101Impl A t ct) g) :
    HardwareCost.work (managerCount (cand101Impl.initial A t))
        (cm.netBits (cand101Impl.initial A t)) hcs ≤
      I0 (compileRoot A t).nodes.length +
        (5 * (compileRoot A t).nodes.length +
          21 * (hcs.filterMap fun e => e.base.commit).length) *
        Tstep (compileRoot A t).nodes.length
          (hcs.filterMap fun e => e.base.commit).length :=
  factorize_prefix_ram_work cand101_prefixCert hInit hStep ct path

/-- **General Factorization-to-`PolyRAM` Bridge Theorem** (directly on live upstream types):
    For ANY implementation `B` with a physical `PrefixCost.Certificate` `(budgetPhys, ratePhys)`
    where `budgetPhys n ≤ C0 * (1 + n)` and `I0 n ≤ C0 * (1 + n)`, if every fired step along
    a prefix with `u` commits pays `≤ Cstep * (1 + n + u)^e` (e.g., Candidate 101's `allLAPP`
    VBF-SLP polynomial per-step bound with unbounded `LSRope` handles), then ANY refinement
    `sim : Refinement o B read obs` yields live upstream `S8S10.RAMPotential.PolyRAM o B cm`! -/
theorem factorized_polyRAM_of_prefixCert
    {R M : Type} {o : Oracle} {B : Implementation R M} {cm : CostModel R M}
    {read : Observer R M} {obs : ReferenceObservation}
    {budgetPhys : Nat → Nat} {ratePhys C0 Cstep e : Nat}
    (physCert : PrefixCost.Certificate B budgetPhys ratePhys)
    (sim : Refinement o B read obs)
    (hBudget : ∀ n, budgetPhys n ≤ C0 * (1 + n))
    (hInit : ∀ A t, t.Closed →
      managerCount (B.initial A t) + cm.netBits (B.initial A t) ≤
        C0 * (1 + (compileRoot A t).nodes.length))
    (hStep : ∀ {A t} (ct : t.Closed) {hcs} {g : Live B},
      Trace (LiveMeasuredFire B cm) hcs (start B A t ct) g →
      ∀ hc ∈ hcs,
        hc.computeWork + hc.base.managers + hc.bornBits ≤
          Cstep * (1 + (compileRoot A t).nodes.length +
            (hcs.filterMap fun ev => ev.base.commit).length) ^ e) :
    PolyRAM o B cm := by
  let K : Nat := C0 + (C0 + ratePhys) * Cstep
  refine ⟨K, e + 1, ?_⟩
  intro A t ct u r hcs h ref stop path halt
  have hFact := factorize_prefix_ram_work
    (I0 := fun n => C0 * (1 + n))
    (Tstep := fun n u => Cstep * (1 + n + u) ^ e)
    physCert hInit hStep ct path
  -- Match `hcs` commit count to `u` via upstream `same_hardware_cost` + `sim`
  obtain ⟨fs, refTrace, len⟩ := ref.labels
  obtain ⟨replayFees, g1, replay, commits, rel⟩ := sim.replayTrace refTrace (sim.initial A t ct)
  obtain ⟨endFees, g2, finish, silent, _, endStop⟩ := sim.finish rel stop
  obtain ⟨replayHcs, hReplayMap, replayM⟩ := trace_liftMeasured cm replay
  obtain ⟨finishHcs, hFinishMap, finishM⟩ := trace_liftMeasured cm finish
  have perm := (same_hardware_cost cm path (replayM.append finishM) halt endStop 0 0 0).2.1
  have hFilterMap : ∀ (xs : List HardwareCharge),
      (xs.map HardwareCharge.base).filterMap Charge.commit =
        xs.filterMap (fun ev => ev.base.commit) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases x.base.commit <;> simp [ih]
  have counts := (perm.filterMap (fun ev => ev.base.commit)).length_eq
  rw [← hFilterMap (replayHcs ++ finishHcs), List.map_append, hReplayMap, hFinishMap,
      List.filterMap_append, commits, silent, List.append_nil, List.length_map, len] at counts
  rw [counts] at hFact
  let n := (compileRoot A t).nodes.length
  let N := 1 + n + u
  have hNpos : 1 ≤ N := by dsimp only [N]; omega
  have hPowGe1 : 1 ≤ N ^ e := Nat.one_le_pow e N hNpos
  have hPowGeN : N ≤ N ^ (e + 1) := by
    rw [Nat.pow_succ]
    calc
      N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * N ^ e := Nat.mul_le_mul_left N hPowGe1
      _ = N ^ e * N := Nat.mul_comm _ _
  have h1n_le_N : 1 + n ≤ N := by dsimp only [N]; omega
  have hInitLe : C0 * (1 + n) ≤ C0 * N ^ (e + 1) :=
    Nat.mul_le_mul_left C0 (Nat.le_trans h1n_le_N hPowGeN)
  have hPhysLe : budgetPhys n + ratePhys * u ≤ (C0 + ratePhys) * N := by
    have hb := hBudget n
    have hSum : C0 * (1 + n) + ratePhys * u ≤ (C0 + ratePhys) * (1 + n + u) := by
      calc
        C0 * (1 + n) + ratePhys * u
            ≤ C0 * (1 + n + u) + ratePhys * (1 + n + u) :=
              Nat.add_le_add (Nat.mul_le_mul_left C0 (by omega))
                (Nat.mul_le_mul_left ratePhys (by omega))
        _ = (C0 + ratePhys) * (1 + n + u) := (Nat.add_mul C0 ratePhys _).symm
    exact Nat.le_trans (Nat.add_le_add_right hb _) hSum
  have hProdLe : (budgetPhys n + ratePhys * u) * (Cstep * N ^ e) ≤
      ((C0 + ratePhys) * Cstep) * N ^ (e + 1) := by
    calc
      (budgetPhys n + ratePhys * u) * (Cstep * N ^ e)
          ≤ ((C0 + ratePhys) * N) * (Cstep * N ^ e) := Nat.mul_le_mul_right _ hPhysLe
      _ = ((C0 + ratePhys) * Cstep) * (N ^ e * N) := by ac_rfl
      _ = ((C0 + ratePhys) * Cstep) * N ^ (e + 1) := by rw [Nat.pow_succ]
  have hTotal : C0 * (1 + n) + (budgetPhys n + ratePhys * u) * (Cstep * N ^ e) ≤
      polyBound K (e + 1) n u := by
    calc
      C0 * (1 + n) + (budgetPhys n + ratePhys * u) * (Cstep * N ^ e)
          ≤ C0 * N ^ (e + 1) + ((C0 + ratePhys) * Cstep) * N ^ (e + 1) :=
            Nat.add_le_add hInitLe hProdLe
      _ = K * N ^ (e + 1) := by dsimp only [K]; rw [← Nat.add_mul]
  exact Nat.le_trans hFact hTotal

end RAMPotentialBridge

/-! ============================================================================
    PART 5 (`B3`) — Exact `S8S10.Refinement` Interface & End-to-End Spec Bridge
    ============================================================================ -/

section RefinementBridge

/-- Exact remaining semantic obligations of Bridge `B3` for `cand101Impl`:
    Three of the ten fields of `S8S10.Refinement` (`enabled`, `wiring`, `diamond`)
    are ALREADY discharged unconditionally above (`cand101_enabledTotal`,
    `Live.has_wellFormed`, `PhysicalSquare.live_diamond cand101Impl`).
    This structure isolates the exact irreducible semantic pairing-faithfulness
    obligations linking Candidate 101's local `dupPos >< dupNeg` decision to
    the upstream reference oracle `o` (which itself requires upstream `O1–O4`
    to instantiate `ReferenceAdequate`). -/
structure PairingFaithfulRefinementData (o : Oracle)
    (read : Observer CandRecord CandMgr)
    (obs : ReferenceObservation := bareReferenceObservation) where
  related : RefState → Live cand101Impl → Prop
  corresponds : RefState → Live cand101Impl → Charge → Live cand101Impl → Frame → Prop
  initial : ∀ A t ht, related (refInit A t) (start cand101Impl A t ht)
  forward : ∀ {r g c h}, related r g → LiveFire cand101Impl g c h →
    (c.commit = none ∧ related r h) ∨
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧ corresponds r g c h e ∧ RefFire o r e s ∧ related s h
  replay : ∀ {r e s g}, related r g → RefFire o r e s →
    ∃ cs m c h, Trace (LiveFire cand101Impl) cs g m ∧ cs.filterMap Charge.commit = [] ∧
      related r m ∧ LiveFire cand101Impl m c h ∧ c.commit = some e.action ∧
      corresponds r m c h e ∧ related s h
  finish : ∀ {r g}, related r g → Terminal (RefStep o) r →
    ∃ cs h, Trace (LiveFire cand101Impl) cs g h ∧ cs.filterMap Charge.commit = [] ∧
      related r h ∧ Terminal (RunStep cand101Impl) h
  observe : ∀ {r g}, related r g → Terminal (RunStep cand101Impl) g →
    (∀ v, read g.val v ↔ obs.denotes r v)

/-- **Bridge `B3` Builder**: Assemble a full live upstream `S8S10.Refinement`
    by combining our unconditionally proved `(enabled, wiring, diamond)` with
    `PairingFaithfulRefinementData`. -/
def buildCand101Refinement {o : Oracle} {read : Observer CandRecord CandMgr}
    {obs : ReferenceObservation}
    (data : PairingFaithfulRefinementData o read obs) :
    Refinement o cand101Impl read obs where
  enabled := cand101_enabledTotal
  wiring := Live.has_wellFormed
  related := data.related
  corresponds := data.corresponds
  initial := data.initial
  forward := data.forward
  replay := data.replay
  finish := data.finish
  observe := data.observe
  diamond := PhysicalSquare.live_diamond cand101Impl

/-- Canonical `Interpretation` induced by `PairingFaithfulRefinementData`. -/
def cand101Interpretation {o : Oracle} {read : Observer CandRecord CandMgr}
    {obs : ReferenceObservation}
    (data : PairingFaithfulRefinementData o read obs) :
    Interpretation CandRecord CandMgr where
  represents g net := ∃ (r : RefState) (lg : Live cand101Impl), lg.val = g ∧ graphOf r.net = net ∧ data.related r lg
  site r g c h e := ∃ (lg lh : Live cand101Impl), lg.val = g ∧ lh.val = h ∧ data.corresponds r lg c lh e

/-- **Master Live End-to-End Upstream Bridge Theorem (`cand101_end_to_end_spec`)**:
    Given:
    - upstream `base : ReferenceAdequate meaning o obs` (open obligations `O1–O4`), and
    - semantic pairing faithfulness `data : PairingFaithfulRefinementData o read obs` (`B3`),
    our live-compiled `B1 + B2 + B4 + B5` instances IMMEDIATELY discharge EVERY upstream
    correctness and complexity specification in `s8s10-bookkeeping`:
    1. `S8S10.MeetsSpec meaning o cand101Impl (cand101Interpretation data) read (Cost.linear 21) obs`
    2. `S8S10.LinearAmortized o cand101Impl` (`≤ 21(1 + n + u)` physical work)
    3. `S8S10.HardwareCost.HardwareLinearAmortized o cand101Impl cand101CostModel` (`≤ 217(1 + n + u)`)
    4. `S8S10.HardwareCost.FixedBitWidth cand101Impl cand101CostModel 6`
    5. `S8S10.RAMPotential.NearLinearRAM o cand101Impl cand101CostModel`
    6. `S8S10.RAMPotential.PolyRAM o cand101Impl cand101CostModel`
    7. `completed_sound` & `frozen_all_schedules` (all-schedule soundness & completeness)! -/
theorem cand101_end_to_end_spec
    {meaning : Paired} {o : Oracle} {read : Observer CandRecord CandMgr}
    {obs : ReferenceObservation}
    (base : ReferenceAdequate meaning o obs)
    (data : PairingFaithfulRefinementData o read obs) :
    MeetsSpec meaning o cand101Impl (cand101Interpretation data) read (Cost.linear 21) obs ∧
    LinearAmortized o cand101Impl ∧
    HardwareLinearAmortized o cand101Impl cand101CostModel ∧
    FixedBitWidth cand101Impl cand101CostModel 6 ∧
    NearLinearRAM o cand101Impl cand101CostModel ∧
    PolyRAM o cand101Impl cand101CostModel ∧
    (∀ {A t cs} {h : Live cand101Impl} (ht : t.Closed),
      Trace (LiveFire cand101Impl) cs (start cand101Impl A t ht) h →
      Terminal (RunStep cand101Impl) h →
      (∃ v, read h.val v) ∧ ∀ v, read h.val v → t.NormalFormOf v) ∧
    (∀ {t v} (ht : t.Closed), t.NormalFormOf v →
      ∃ k h, Steps (RunStep cand101Impl) k (start cand101Impl allLAPP t ht) h ∧
        Terminal (RunStep cand101Impl) h ∧ read h.val v ∧
        ∀ outcome, MaximalRun (RunStep cand101Impl) (start cand101Impl allLAPP t ht) outcome →
          outcome = some (k, h)) := by
  let sim := buildCand101Refinement data
  have hLinPhys : LinearAmortized o cand101Impl :=
    cand101_prefixCert.linearAmortized sim (fun n => by omega)
  have hCost21 : CostBound o cand101Impl (Cost.linear 21) :=
    (cand101_prefixCert.costBound sim).weaken (fun n u => by unfold Cost.linear; omega)
  have hMeets : MeetsSpec meaning o cand101Impl (cand101Interpretation data) read (Cost.linear 21) obs :=
    ⟨base, hCost21, sim,
      fun r g hrel => ⟨r, g, rfl, rfl, hrel⟩,
      fun r g c h e hcorr => ⟨g, h, rfl, rfl, hcorr⟩⟩
  have hHwLin : HardwareLinearAmortized o cand101Impl cand101CostModel :=
    cand101_hwCert.hardwareLinearAmortized sim (fun n => by omega)
  have hNearLin : NearLinearRAM o cand101Impl cand101CostModel :=
    (cand101_ramCert_polylog 1).nearLinearRAM sim (fun n => by
      have h1 := one_le_polylogFactor 1 n 0
      calc
        6 * n ≤ 217 * (1 + n) := by omega
        _ = 217 * (1 + n) * 1 := (Nat.mul_one _).symm
        _ ≤ 217 * (1 + n) * polylogFactor 1 n 0 := Nat.mul_le_mul_left _ h1)
  have hPoly : PolyRAM o cand101Impl cand101CostModel := hNearLin.toPoly
  refine ⟨hMeets, hLinPhys, hHwLin, cand101_fixedBitWidth, hNearLin, hPoly, ?_, ?_⟩
  · intro A t cs h ht run stop
    exact completed_sound base sim ht run stop
  · intro t v ht nf
    exact frozen_all_schedules base sim ht nf

end RefinementBridge

end S8S10.Candidate101Bridge
