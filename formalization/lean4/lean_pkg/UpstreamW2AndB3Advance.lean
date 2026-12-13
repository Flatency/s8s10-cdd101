import S8S10.RAMPotentialCertificate
import S8S10.NativeNoRootLambdaCopyCoverage

/-!
# Sprint 27 Track 27D — Model W2 `RAMPotentialW2`, Unbounded-Handle `CandW2Impl` (`B1/B2/B5-W2`),
# `B3` Manager-Erasure Refinement Advance, and `O2/O3` Vacuous Root `LAM × DUP-` Coverage

This module compiles directly against the read-only upstream `s8s10-bookkeeping` `.olean`s
(`S8S10.RAMPotentialCertificate` and `S8S10.NativeNoRootLambdaCopyCoverage`) and delivers:

1. **Part 0 — Presentation-Invariant Weight/Max Lifting & Compiler Node-ID Bounds**:
   - Lifts additive weights (`graphWeight`, `liveWeight`), max handle metrics (`graphMaxVal`,
     `liveMaxVal`), and node-ID uniqueness (`graphNodesNodup`) cleanly across `Quot Presentation`.
   - Proves `compileRoot_id_lt_length`: every compiled node ID in `compileRoot A t` is strictly
     bounded by `(compileRoot A t).nodes.length`.

2. **Part 1 — Model W2 Upstream Extension `S8S10.RAMPotentialW2`**:
   - Generalizes upstream `S8S10.RAMPotential.Certificate` from `widthBound : Nat → Nat` to
     `widthBound : Nat → Nat → Nat` (`w2WidthBound c_w n u = c_w * (Nat.log2 (2 + n + u) + 1)`)
     with horizon-parameterized 4-component potential `PotentialComponentsW2`.
   - Proves `Certificate.ofUpstream` (strictly extending upstream `RAMPotential.Certificate`),
     `Certificate.noInfiniteSilent`, `Certificate.prefixWork`, `Certificate.peakWidthW2`,
     `Certificate.logWidthRAM`, and proves that ANY implementation satisfying
     `RAMPotentialW2.Certificate` yields LIVE upstream `S8S10.RAMPotential.NearLinearRAM`,
     `S8S10.RAMPotential.PolyRAM`, and `S8S10.CostBound`!

3. **Part 2 — Unbounded-Handle `PureFPlus` BipolarAF `candW2Impl` (`B1`, `B2`, `B5-W2`)**:
   - Concrete unbounded-handle `CandW2Record` (`scopeHandle`, `acc0Handle`, `acc1Handle : Nat`)
     and 3-manager `CandW2Mgr` (`afL`, `afR`, `afE` carrying unbounded `Nat` handles), with
     self-delimiting injective `BitEncoding`s (`candW2RecordEnc`, `candW2MgrEnc`) and formal
     anti-truncation theorems (`candW2Record_unbounded`, `candW2Mgr_unbounded`).
   - Live `B1` (`candW2Impl`, `candW2_enabledTotal`), live `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`,
     unique componentwise minimality), live handle-growth invariant (`≤ n + u`), and live `B5-W2`
     (`candW2_ramW2Cert` at `w2WidthBound 14`, `polylogStepRate 597 1`, yielding `LogWidthRAM`,
     `NearLinearRAM` (`c = 1`), and `PolyRAM` (`k = 2`)).

4. **Part 3 — `B3` (`S8S10.Refinement`) Manager-Erasure Advance**:
   - Generalizes upstream `CoreObservation.lean` from `M = Empty` to arbitrary manager-carrying
     nets via presentation-invariant manager-bypassing traversal `followManagers`.
   - Proves `edgeDecoration_readsDecorated_iff` (discharging `observe` unconditionally for
     `readsDecorated ↔ bareReferenceObservation`), `edgeDecoration_active_core_reflects`,
     `manager_chain_has_active_pair`, unconditional non-fan commit matching via
     `oracle_irrelevant_off_fans`, `initial`, and `finish` (using `B2` silent termination).
   - Isolates the minimal structural erasure transport (`CandW2ErasureTransport`) and single
     scalar fan-oracle equation (`CandW2FanOracleFaithful`), feeding into `candW2_end_to_end_w2_spec`.

5. **Part 4 — Upstream `O2/O3` (`hasRootLambdaCopy`) Local Coverage Breakthrough**:
   - Proves `vacuous_lambdaCopy_at_fuel` and `step_vacuous_lambdaCopy`: ANY root-component
     vacuous `LAM × DUP-` (binder wired to `.eraNeg`) preserves `DemandTransparentRead.ReadsRoot`
     exactly at the same fuel, across arbitrary sharing, nesting, and β-steps.
   - Strictly sharpens upstream `NativeNoRootLambdaCopyCoverage.contract_iff` via
     `contract_iff_vacuous_sharpening`, replacing `hasRootLambdaCopy` with
     `hasNonVacuousRootLambdaCopy`, and exhibits a concrete closed UTLC witness
     `(λf. f f) (λ_. λx. x)` strictly outside upstream coverage yet discharged by `halt_ext`.
-/

/-! ============================================================================
    PART 0 — Generic Net Helpers, Max-Handle Lifting & Compiler Node-ID Bounds
    ============================================================================ -/

namespace S8S10.W2Helpers

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential

theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a < 2
    · have hnot : ¬ 2 ≤ a := by omega
      rw [Nat.log2_def, if_neg hnot]
      exact Nat.zero_le _
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have hla : a.log2 = (a / 2).log2 + 1 := by rw [Nat.log2_def, if_pos ha2]
      have hlb : b.log2 = (b / 2).log2 + 1 := by rw [Nat.log2_def, if_pos hb2]
      rw [hla, hlb]
      have hsub := ih (a / 2) (by omega) (b := b / 2) (by omega)
      omega

theorem natBits_length_eq_succ_log2 {n : Nat} (hn : 1 ≤ n) :
    (BitEncoding.natBits n).length = Nat.log2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      by_cases hm : m = 0
      · subst hm
        have h1 : BitEncoding.natBits 1 = [true] := by
          rw [BitEncoding.natBits]; simp [BitEncoding.natBits]
        have h2 : Nat.log2 1 = 0 := by rw [Nat.log2_def]; simp
        simp [h1, h2]
      · have hge2 : 2 ≤ m + 1 := by omega
        have hrec := ih ((m + 1) / 2) (by omega) (by omega)
        have hlm : (m + 1).log2 = ((m + 1) / 2).log2 + 1 := by
          rw [Nat.log2_def, if_pos hge2]
        simp only [BitEncoding.natBits, List.length_cons, hrec, hlm]

theorem natBits_length_le_log2 (n : Nat) :
    (BitEncoding.natBits n).length ≤ Nat.log2 (2 + n) + 1 := by
  cases n with
  | zero => simp [BitEncoding.natBits]
  | succ k =>
    have heq := natBits_length_eq_succ_log2 (n := k + 1) (by omega)
    have hmono := log2_mono (a := k + 1) (b := 2 + (k + 1)) (by omega)
    omega

theorem log2_pow2 (k : Nat) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    rw [Nat.log2_def, if_pos hge2]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [hpow]; omega
    rw [hdiv, ih]

private theorem sum_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem foldr_max_perm {xs ys : List Nat} (p : xs.Perm ys) :
    xs.foldr max 0 = ys.foldr max 0 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp only [List.foldr_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Additive cell weight across all nodes of a concrete net. -/
def netWeight {α : Type} (w : α → Nat) (g : Net α) : Nat :=
  (g.nodes.map fun (_, c) => w c).sum

theorem netWeight_presentation {α : Type} (w : α → Nat) {g h : Net α}
    (pres : Presentation g h) : netWeight w g = netWeight w h := by
  cases pres with
  | rename _ _ _ _ => simp [netWeight, Net.renameNodes, List.map_map, Function.comp_def]
  | order ns _ => exact sum_perm (ns.map fun (_, c) => w c)
  | flip _ _ _ _ => rfl

def graphWeight {α : Type} (w : α → Nat) : Graph α → Nat :=
  Quot.lift (netWeight w) fun _ _ h => netWeight_presentation w h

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

/-- Maximum cell metric across all nodes of a concrete net. -/
def netMaxVal {α : Type} (f : α → Nat) (g : Net α) : Nat :=
  (g.nodes.map fun (_, c) => f c).foldr max 0

theorem netMaxVal_presentation {α : Type} (f : α → Nat) {g h : Net α}
    (pres : Presentation g h) : netMaxVal f g = netMaxVal f h := by
  cases pres with
  | rename _ _ _ _ => simp [netMaxVal, Net.renameNodes, List.map_map, Function.comp_def]
  | order ns _ => exact foldr_max_perm (ns.map fun (_, c) => f c)
  | flip _ _ _ _ => rfl

def graphMaxVal {α : Type} (f : α → Nat) : Graph α → Nat :=
  Quot.lift (netMaxVal f) fun _ _ h => netMaxVal_presentation f h

def liveMaxVal {R M : Type} {B : Implementation R M} (f : Cell R M → Nat) (g : Live B) : Nat :=
  graphMaxVal f g.val

theorem le_netMaxVal_of_mem {α : Type} (f : α → Nat) {g : Net α} {i : Nat} {c : α}
    (hmem : (i, c) ∈ g.nodes) : f c ≤ netMaxVal f g := by
  rcases g with ⟨nodes, wires⟩
  unfold netMaxVal
  dsimp only at hmem ⊢
  induction nodes with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.map_cons, List.foldr_cons]; omega
    · have h := ih htl
      simp only [List.map_cons, List.foldr_cons]; omega

theorem netMaxVal_le_iff {α : Type} (f : α → Nat) (g : Net α) (B : Nat) :
    netMaxVal f g ≤ B ↔ ∀ i c, (i, c) ∈ g.nodes → f c ≤ B := by
  constructor
  · intro h i c hmem
    exact Nat.le_trans (le_netMaxVal_of_mem f hmem) h
  · intro hall
    rcases g with ⟨nodes, wires⟩
    unfold netMaxVal
    dsimp only at hall ⊢
    induction nodes with
    | nil => exact Nat.zero_le B
    | cons hd tl ih =>
      rcases hd with ⟨i, c⟩
      simp only [List.map_cons, List.foldr_cons]
      exact Nat.max_le.mpr ⟨hall i c List.mem_cons_self,
        ih fun j d hj => hall j d (List.mem_cons_of_mem _ hj)⟩

theorem netMaxVal_contract_le {α : Type} (sig : Signature α) (f : α → Nat)
    (g rhs : Net α) (i j : Nat) (a b : α) :
    netMaxVal f (contract sig g i j a b rhs) ≤ max (netMaxVal f g) (netMaxVal f rhs) := by
  rw [netMaxVal_le_iff]
  intro id c hmem
  unfold contract at hmem
  dsimp only at hmem
  rcases List.mem_append.mp hmem with hres | hborn
  · have hmemG := (List.mem_filter.mp hres).1
    exact Nat.le_trans (le_netMaxVal_of_mem f hmemG) (Nat.le_max_left _ _)
  · obtain ⟨⟨k, d⟩, hkd, heq⟩ := List.mem_map.mp hborn
    cases heq
    exact Nat.le_trans (le_netMaxVal_of_mem f hkd) (Nat.le_max_right _ _)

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
      have := congrArg inv hxy; simpa [hl] using this
    change (g.nodes.map Prod.fst).Nodup ↔ ((g.nodes.map (fun (n, a) => (f n, a))).map Prod.fst).Nodup
    rw [List.map_map]
    have hcomp : ((Prod.fst ∘ fun (x : Nat × α) => (f x.1, x.2)) : Nat × α → Nat) = f ∘ Prod.fst := by
      funext ⟨n, a⟩; rfl
    rw [hcomp, ← List.map_map]
    exact (nodup_map_iff_inj hf _).symm
  | order ns _ => exact (ns.map Prod.fst).nodup_iff
  | flip _ _ _ _ => exact Iff.rfl

def graphNodesNodup {α : Type} : Graph α → Prop :=
  Quot.lift (fun g => (g.nodes.map Prod.fst).Nodup)
    fun _ _ h => propext (nodup_map_fst_presentation h)

theorem live_nodesNodup {R M : Type} {B : Implementation R M} (g : Live B) :
    graphNodesNodup g.val := by
  obtain ⟨raw, hrep, hwf⟩ := g.has_wellFormed
  rw [← hrep]
  exact ReachableNodeIds.of_wellFormed hwf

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
    have hCon := netWeight_contract (cellSignature R M) w (rhs := patch.rhs) hnd enabled
    have hLoc := hLocal a b patch choice
    change cost ⟨patch.commit, managerCount patch.rhs⟩ +
        netWeight w (contract (cellSignature R M) raw i j a b patch.rhs) ≤
      netWeight w raw + credit ⟨patch.commit, managerCount patch.rhs⟩
    omega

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

theorem mapLabels_wellFormed_iff {α β : Type} (sigA : Signature α) (sigB : Signature β)
    (f : α → β)
    (hPrin : ∀ x, sigB.principal (f x) = sigA.principal x)
    (hAux : ∀ x, sigB.aux (f x) = sigA.aux x)
    (boundary : List Polarity) (g : Net α) :
    (g.mapLabels f).WellFormed sigB boundary ↔ g.WellFormed sigA boundary := by
  have hPorts := mapLabels_portList sigA sigB f hPrin hAux boundary g
  have hIds : ((g.mapLabels f).nodes.map Prod.fst) = g.nodes.map Prod.fst := by
    unfold Net.mapLabels; rw [List.map_map]; rfl
  have hPol : (g.mapLabels f).polarized sigB boundary = g.polarized sigA boundary := by
    unfold Net.polarized; rw [hPorts]; rfl
  unfold Net.WellFormed Net.wellFormedB
  rw [hPorts, hIds, hPol]
  rfl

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

/-! ### Compiler Node-ID Bound (`compileRoot_id_lt_length`) -/

private def BuilderDense (s : Compiler.Builder) : Prop :=
  s.next = s.nodes.length ∧ ∀ p ∈ s.nodes, p.1 < s.next

private theorem builderDense_cell {s : Compiler.Builder} (h : BuilderDense s) (tag : Tag) :
    BuilderDense (s.cell tag) := by
  rcases h with ⟨hnext, hlt⟩
  refine ⟨by simp [Compiler.Builder.cell, hnext], ?_⟩
  intro p hp
  simp only [Compiler.Builder.cell, List.mem_cons] at hp
  rcases hp with rfl | htl
  · simp [Compiler.Builder.cell]
  · have := hlt p htl; simp [Compiler.Builder.cell]; omega

private theorem builderDense_link {s : Compiler.Builder} (h : BuilderDense s) (a b : Endpoint) :
    BuilderDense (s.link a b) := h

private theorem builderDense_bindTreeAux (fuel : Nat) (s : Compiler.Builder) (src : Endpoint)
    (uses : List Endpoint) (hle : uses.length ≤ fuel) (h : BuilderDense s) :
    BuilderDense (Compiler.bindTreeAux fuel s src uses hle) := by
  induction fuel generalizing s src uses with
  | zero =>
    cases uses with
    | nil => exact builderDense_link (builderDense_cell h .eraNeg) _ _
    | cons _ _ => simp at hle
  | succ fuel ih =>
    cases uses with
    | nil => exact builderDense_link (builderDense_cell h .eraNeg) _ _
    | cons a rest =>
      cases rest with
      | nil => exact builderDense_link h _ _
      | cons b tl =>
        simp only [Compiler.bindTreeAux]
        apply ih
        apply ih
        exact builderDense_link (builderDense_cell h .dupNeg) src (.port s.next 0)

private theorem builderDense_emit (place : Placement) (path : List Branch) (sink : Endpoint)
    (s : Compiler.Builder) (t : Term) (h : BuilderDense s) :
    BuilderDense (Compiler.emit place path sink s t).1 := by
  induction t generalizing path sink s with
  | var _ => exact h
  | lam b ih =>
    simp only [Compiler.emit]
    apply builderDense_bindTreeAux
    apply ih
    exact builderDense_link (builderDense_cell h .lam) sink (.port s.next 0)
  | app f a ihf iha =>
    simp only [Compiler.emit]
    apply iha
    apply ihf
    exact builderDense_link (builderDense_cell h _) _ _

/-- Every node `(i, tag)` emitted by `compileRoot A t` has `i < (compileRoot A t).nodes.length`. -/
theorem compileRoot_id_lt_length (A : Placement) (t : Term) :
    ∀ p ∈ (compileRoot A t).nodes, p.1 < (compileRoot A t).nodes.length := by
  have hInit : BuilderDense ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩ := by
    refine ⟨rfl, ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    decide
  have hEmit := builderDense_emit A [] (.port 0 0) _ t hInit
  rcases hEmit with ⟨hnext, hlt⟩
  intro p hp
  unfold compileRoot rootFragment at hp ⊢
  dsimp only at hp ⊢
  rw [List.length_reverse, ← hnext]
  exact hlt p (List.mem_reverse.mp hp)

end S8S10.W2Helpers

/-! ============================================================================
    PART 1 — Model W2 Upstream `RAMPotentialW2` (`widthBound : Nat → Nat → Nat`)
    ============================================================================ -/

namespace S8S10.RAMPotentialW2

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost (commitCredit)
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.W2Helpers (log2_mono)

/-- Model W2 logarithmic word-width bound `c_w * (Nat.log2 (2 + n + u) + 1)`. -/
def w2WidthBound (c_w : Nat) : Nat → Nat → Nat :=
  fun n u => c_w * (Nat.log2 (2 + n + u) + 1)

theorem w2WidthBound_mono (c_w n : Nat) {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) :
    w2WidthBound c_w n u₁ ≤ w2WidthBound c_w n u₂ := by
  unfold w2WidthBound
  have hlog : Nat.log2 (2 + n + u₁) ≤ Nat.log2 (2 + n + u₂) := log2_mono (by omega)
  exact Nat.mul_le_mul_left c_w (by omega)

/-- Model W2 peak bit-width bound depending on BOTH initial size `n` and commit count `u`. -/
def PeakWidthBoundW2 (B : Implementation R M) (cm : CostModel R M) (W : Nat → Nat → Nat) : Prop :=
  ∀ A t (ht : t.Closed) hcs h,
    Trace (LiveMeasuredFire B cm) hcs (start B A t ht) h →
    peakBits (cm.maxCellBits (B.initial A t)) hcs ≤
      W (compileRoot A t).nodes.length (hcs.filterMap fun e => e.base.commit).length

/-- Model W2 logarithmic word-width RAM class: peak touched cell width is `O(log(2 + n + u))`. -/
def LogWidthRAM (B : Implementation R M) (cm : CostModel R M) : Prop :=
  ∃ c_w, PeakWidthBoundW2 B cm (w2WidthBound c_w)

/-- Horizon-parameterized 4-component RAM potential decomposition
    `Ψ(n, U, g) = Φ_net(n, U, g) + Φ_rope(n, U, g) + Φ_query(n, U, g) + Φ_memory(n, U, g)`
    generalizing upstream `S8S10.RAMPotential.PotentialComponents` to Model W2 (`Θ(log(n+u))` words). -/
structure PotentialComponentsW2 (B : Implementation R M) where
  phiNet    : Nat → Nat → Live B → Nat
  phiRope   : Nat → Nat → Live B → Nat
  phiQuery  : Nat → Nat → Live B → Nat
  phiMemory : Nat → Nat → Live B → Nat

def PotentialComponentsW2.total (Φ : PotentialComponentsW2 B) (n U : Nat) (g : Live B) : Nat :=
  Φ.phiNet n U g + Φ.phiRope n U g + Φ.phiQuery n U g + Φ.phiMemory n U g

/-- Embed any upstream `S8S10.RAMPotential.PotentialComponents` verbatim into `PotentialComponentsW2`. -/
def PotentialComponentsW2.ofUpstream (Φ : PotentialComponents B) : PotentialComponentsW2 B where
  phiNet    _ _ g := Φ.phiNet g
  phiRope   _ _ g := Φ.phiRope g
  phiQuery  _ _ g := Φ.phiQuery g
  phiMemory _ _ g := Φ.phiMemory g

/-- **Model W2 RAM Potential Certificate (`RAMPotentialW2.Certificate`)**:
    Generalizes upstream `S8S10.RAMPotential.Certificate` to `widthBound : Nat → Nat → Nat`
    and horizon-indexed `initBudget : Nat → Nat → Nat` and `PotentialComponentsW2`, enabling
    direct instantiation by unbounded-handle `PureFPlus`/`IN4IN` machines with `Θ(log(n+u))` words. -/
structure Certificate (B : Implementation R M) (cm : CostModel R M)
    (initBudget : Nat → Nat → Nat) (stepRate : Nat → Nat → Nat)
    (widthBound : Nat → Nat → Nat) where
  components : PotentialComponentsW2 B
  initBudget_mono : ∀ n u₁ u₂, u₁ ≤ u₂ → initBudget n u₁ ≤ initBudget n u₂
  stepRate_mono : ∀ n u₁ u₂, u₁ ≤ u₂ → stepRate n u₁ ≤ stepRate n u₂
  widthBound_mono : ∀ n u₁ u₂, u₁ ≤ u₂ → widthBound n u₁ ≤ widthBound n u₂
  initialWork : ∀ A t (closed : t.Closed) (U : Nat),
    managerCount (B.initial A t) + cm.netBits (B.initial A t) +
      components.total (compileRoot A t).nodes.length U (start B A t closed) ≤
        initBudget (compileRoot A t).nodes.length U
  stepWork : ∀ {A t} (closed : t.Closed) {U : Nat} {pre} {g h : Live B} {hc : HardwareCharge},
    Trace (LiveMeasuredFire B cm) pre (start B A t closed) g →
    LiveMeasuredFire B cm g hc h →
    ((pre ++ [hc]).filterMap fun e => e.base.commit).length ≤ U →
    hc.computeWork + hc.base.managers + hc.bornBits +
        components.total (compileRoot A t).nodes.length U h ≤
      components.total (compileRoot A t).nodes.length U g +
        commitCredit (stepRate (compileRoot A t).nodes.length U) hc.base
  initialWidth : ∀ A t, t.Closed →
    cm.maxCellBits (B.initial A t) ≤ widthBound (compileRoot A t).nodes.length 0
  stepWidth : ∀ {A t} (closed : t.Closed) {pre} {g h : Live B} {hc : HardwareCharge},
    Trace (LiveMeasuredFire B cm) pre (start B A t closed) g →
    LiveMeasuredFire B cm g hc h →
    hc.maxTouchBits ≤
      widthBound (compileRoot A t).nodes.length
        ((pre ++ [hc]).filterMap fun e => e.base.commit).length

namespace Certificate

variable {B : Implementation R M} {cm : CostModel R M}
variable {initBudget stepRate widthBound : Nat → Nat → Nat}

/-- Every upstream `S8S10.RAMPotential.Certificate` (`widthBound : Nat → Nat`) embeds cleanly
    into `RAMPotentialW2.Certificate` without loss of strength. -/
def ofUpstream {initB : Nat → Nat} {sRate : Nat → Nat → Nat} {wBound : Nat → Nat}
    (cert : RAMPotential.Certificate B cm initB sRate wBound) :
    Certificate B cm (fun n _ => initB n) sRate (fun n _ => wBound n) where
  components := PotentialComponentsW2.ofUpstream cert.components
  initBudget_mono _ _ _ _ := Nat.le_refl _
  stepRate_mono := cert.stepRate_mono
  widthBound_mono _ _ _ _ := Nat.le_refl _
  initialWork A t ct _ := by
    simpa [PotentialComponentsW2.total, PotentialComponentsW2.ofUpstream, PotentialComponents.total]
      using cert.initialWork A t ct
  stepWork {A t} ct {U pre g h hc} hpre edge hU := by
    have hStep := cert.stepWork ct hpre edge
    have hPreLe : (pre.filterMap fun e => e.base.commit).length ≤ U := by
      have : (pre.filterMap fun e => e.base.commit).length ≤
          ((pre ++ [hc]).filterMap fun e => e.base.commit).length := by
        simp [List.filterMap_append]
      exact Nat.le_trans this hU
    have hMono := cert.stepRate_mono (compileRoot A t).nodes.length _ _ hPreLe
    have hCred : commitCredit (sRate (compileRoot A t).nodes.length
        (pre.filterMap fun e => e.base.commit).length) hc.base ≤
        commitCredit (sRate (compileRoot A t).nodes.length U) hc.base := by
      cases hcom : hc.base.commit <;> simp [commitCredit, hcom, hMono]
    change hc.computeWork + hc.base.managers + hc.bornBits + cert.components.total h ≤
      cert.components.total g + commitCredit (sRate (compileRoot A t).nodes.length U) hc.base
    omega
  initialWidth := cert.initialWidth
  stepWidth {A t} ct {pre g h hc} hpre edge := cert.stepWidth ct hpre edge

private theorem filterMap_commit_cons (hc : HardwareCharge) (hcs : List HardwareCharge) :
    ((hc :: hcs).filterMap fun e => e.base.commit).length =
      (if hc.base.commit.isSome then 1 else 0) +
        (hcs.filterMap fun e => e.base.commit).length := by
  cases h : hc.base.commit <;> simp [h, Nat.add_comm]

private theorem filterMap_base_commit (hcs : List HardwareCharge) :
    (hcs.map HardwareCharge.base).filterMap Charge.commit =
      hcs.filterMap (fun e => e.base.commit) := by
  induction hcs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filterMap_cons]
    cases e.base.commit <;> simp [ih]

/-- Arbitrary finite segment RAM work bound at fixed horizon `U`. -/
theorem segment (cert : Certificate B cm initBudget stepRate widthBound)
    {A t} (ct : t.Closed) {U : Nat} {ps hcs : List HardwareCharge} {g h : Live B}
    (pre : Trace (LiveMeasuredFire B cm) ps (start B A t ct) g)
    (seg : Trace (LiveMeasuredFire B cm) hcs g h)
    (hU : ((ps ++ hcs).filterMap fun e => e.base.commit).length ≤ U) :
    work 0 0 hcs + cert.components.total (compileRoot A t).nodes.length U h ≤
      cert.components.total (compileRoot A t).nodes.length U g +
        (hcs.filterMap fun e => e.base.commit).length *
          stepRate (compileRoot A t).nodes.length U := by
  induction seg generalizing ps with
  | nil => simp [work]
  | @cons g hc m tail h edge rest ih =>
    have hStepU : ((ps ++ [hc]).filterMap fun e => e.base.commit).length ≤ U := by
      have hle : ((ps ++ [hc]).filterMap fun e => e.base.commit).length ≤
          ((ps ++ hc :: tail).filterMap fun e => e.base.commit).length := by
        simp only [List.filterMap_append, List.length_append, List.filterMap_cons, List.filterMap_nil]
        cases hc.base.commit <;> simp
      exact Nat.le_trans hle hU
    have hStep := cert.stepWork ct pre edge hStepU
    have hAssoc : (ps ++ [hc]) ++ tail = ps ++ (hc :: tail) := by simp
    have hRest := ih (pre.append (.cons edge .nil)) (by rwa [hAssoc])
    have hCredit :
        commitCredit (stepRate (compileRoot A t).nodes.length U) hc.base =
          (if hc.base.commit.isSome then 1 else 0) *
            stepRate (compileRoot A t).nodes.length U := by
      cases hcom : hc.base.commit <;> simp [commitCredit, hcom]
    rw [work_cons, filterMap_commit_cons, Nat.add_mul, ← hCredit]
    omega

/-- Silent segments spend only the starting total potential `Ψ(n, U, g)`. -/
theorem silentBound (cert : Certificate B cm initBudget stepRate widthBound)
    {A t} (ct : t.Closed) {ps hcs : List HardwareCharge} {g h : Live B}
    (pre : Trace (LiveMeasuredFire B cm) ps (start B A t ct) g)
    (seg : Trace (LiveMeasuredFire B cm) hcs g h)
    (silent : (hcs.filterMap fun e => e.base.commit) = []) :
    work 0 0 hcs +
        cert.components.total (compileRoot A t).nodes.length
          (ps.filterMap fun e => e.base.commit).length h ≤
      cert.components.total (compileRoot A t).nodes.length
        (ps.filterMap fun e => e.base.commit).length g := by
  have hU : ((ps ++ hcs).filterMap fun e => e.base.commit).length ≤
      (ps.filterMap fun e => e.base.commit).length := by
    simp [List.filterMap_append, silent]
  simpa [silent] using cert.segment ct pre seg hU

private theorem silent_steps_measured {g h : Live B}
    (path : Steps (PrefixCost.SilentStep B) k g h) :
    ∃ hcs, Trace (LiveMeasuredFire B cm) hcs g h ∧
      hcs.length = k ∧
      (hcs.filterMap fun e => e.base.commit) = [] ∧
      k ≤ work 0 0 hcs := by
  induction path with
  | nil => exact ⟨[], .nil, rfl, rfl, by simp [work]⟩
  | cons edge _ ih =>
    obtain ⟨c, fired, hnone⟩ := edge
    obtain ⟨hc, hbase, hstep⟩ := liveFire_liftMeasured cm fired
    obtain ⟨hcs, run, len, silent, hwork⟩ := ih
    have hpos := hstep.computeWork_pos
    have hcn : hc.base.commit = none := by rw [hbase]; exact hnone
    refine ⟨hc :: hcs, .cons hstep run, by simp [len], by simp [hcn, silent], ?_⟩
    rw [work_cons]
    omega

/-- Excludes administrative livelock at EVERY reachable live state under Model W2. -/
theorem noInfiniteSilent (cert : Certificate B cm initBudget stepRate widthBound) (g : Live B) :
    ¬ InfiniteRun (PrefixCost.SilentStep B) g := by
  intro infinite
  obtain ⟨A, t, m, ct, reach⟩ := g.property
  obtain ⟨ps, rawPre, _⟩ := reach.labels
  have livePre : Trace (LiveFire B) ps (start B A t ct) g := by
    clear infinite
    have lift : ∀ {v u : Graph (Cell R M)} {cs},
        Trace (Fire B.toMachine) cs v u →
        ∀ (s : Live B), s.val = v →
        ∀ (hu : ∃ A' t' m', t'.Closed ∧ Steps (PhysStep B.toMachine) m' (graphOf (B.initial A' t')) u),
          Trace (LiveFire B) cs s ⟨u, hu⟩ := by
      intro v u cs tr
      induction tr with
      | nil =>
        intro s hs hu
        have heq : (⟨_, hu⟩ : Live B) = s := Subtype.ext hs.symm
        rw [heq]; exact .nil
      | @cons v c mid rest u step _ ih =>
        intro s hs hu
        subst hs
        obtain ⟨midL, hmid, hlive⟩ := live_admits (s := s) step
        exact .cons hlive (ih midL hmid hu)
    exact lift rawPre (start B A t ct) rfl g.property
  obtain ⟨preHcs, _, preM⟩ := trace_liftMeasured cm livePre
  obtain ⟨h, segSteps⟩ := infinite.prefixOfLength
    (cert.components.total (compileRoot A t).nodes.length (preHcs.filterMap fun e => e.base.commit).length g + 1)
  obtain ⟨segHcs, segRun, _, segSilent, hge⟩ := silent_steps_measured (cm := cm) segSteps
  have hbound := cert.silentBound ct preM segRun segSilent
  omega

/-- Finite-prefix Model W2 RAM work bound (no termination assumption on source or schedule). -/
theorem prefixWork (cert : Certificate B cm initBudget stepRate widthBound)
    {A t} (ct : t.Closed) {hcs : List HardwareCharge} {g : Live B}
    (path : Trace (LiveMeasuredFire B cm) hcs (start B A t ct) g) :
    let n := (compileRoot A t).nodes.length
    let u := (hcs.filterMap fun e => e.base.commit).length
    work (managerCount (B.initial A t)) (cm.netBits (B.initial A t)) hcs +
        cert.components.total n u g ≤
      initBudget n u + u * stepRate n u := by
  have hSeg := cert.segment ct (U := (hcs.filterMap fun e => e.base.commit).length) .nil path (by simp)
  have hInit := cert.initialWork A t ct (hcs.filterMap fun e => e.base.commit).length
  unfold work at hSeg ⊢
  omega

/-- Finite-prefix Model W2 RAM work bound against projected reference steps. -/
theorem referencePrefix (cert : Certificate B cm initBudget stepRate widthBound)
    {read : Observer R M} (sim : Refinement o B read obs)
    {A t} (ct : t.Closed) {hcs : List HardwareCharge} {g : Live B}
    (path : Trace (LiveMeasuredFire B cm) hcs (start B A t ct) g) :
    ∃ fs r, Trace (RefFire o) fs (refInit A t) r ∧
      (hcs.filterMap fun e => e.base.commit) = fs.map Frame.action ∧ sim.related r g ∧
      work (managerCount (B.initial A t)) (cm.netBits (B.initial A t)) hcs +
          cert.components.total (compileRoot A t).nodes.length fs.length g ≤
        initBudget (compileRoot A t).nodes.length fs.length +
          fs.length * stepRate (compileRoot A t).nodes.length fs.length := by
  obtain ⟨fs, r, ref, commits, related⟩ := sim.project (sim.initial A t ct) (trace_toLiveFire path)
  rw [filterMap_base_commit] at commits
  refine ⟨fs, r, ref, commits, related, ?_⟩
  simpa only [commits, List.length_map] using cert.prefixWork ct path

private theorem peakWidthW2_aux (cert : Certificate B cm initBudget stepRate widthBound)
    (ct : t.Closed) {U : Nat} {g h : Live B} {pre hcs : List HardwareCharge}
    (prefixRun : Trace (LiveMeasuredFire B cm) pre (start B A t ct) g)
    (suffixRun : Trace (LiveMeasuredFire B cm) hcs g h)
    (hU : ((pre ++ hcs).filterMap fun e => e.base.commit).length ≤ U) :
    peakBits (cm.maxCellBits (B.initial A t)) hcs ≤ widthBound (compileRoot A t).nodes.length U := by
  induction suffixRun generalizing pre with
  | nil =>
    exact Nat.le_trans (cert.initialWidth A t ct)
      (cert.widthBound_mono _ 0 U (Nat.zero_le U))
  | @cons g hc m tail h edge rest ih =>
    have hStepU : ((pre ++ [hc]).filterMap fun e => e.base.commit).length ≤ U := by
      have hle : ((pre ++ [hc]).filterMap fun e => e.base.commit).length ≤
          ((pre ++ hc :: tail).filterMap fun e => e.base.commit).length := by
        simp only [List.filterMap_append, List.length_append, List.filterMap_cons, List.filterMap_nil]
        cases hc.base.commit <;> simp
      exact Nat.le_trans hle hU
    have hstep := Nat.le_trans (cert.stepWidth ct prefixRun edge)
      (cert.widthBound_mono _ _ U hStepU)
    have hAssoc : (pre ++ [hc]) ++ tail = pre ++ (hc :: tail) := by simp
    have htail := ih (prefixRun.append (.cons edge .nil)) (by rwa [hAssoc])
    simp only [peakBits, List.foldr_cons]
    exact Nat.max_le.mpr ⟨hstep, htail⟩

/-- Every Model W2 certificate unconditionally discharges `PeakWidthBoundW2` on all runs
    (including divergent inputs). -/
theorem peakWidthW2 (cert : Certificate B cm initBudget stepRate widthBound) :
    PeakWidthBoundW2 B cm widthBound := by
  intro A t ct hcs h path
  exact cert.peakWidthW2_aux ct (U := (hcs.filterMap fun e => e.base.commit).length) .nil path (by simp)

/-- Specialization to `w2WidthBound c_w` discharges `LogWidthRAM B cm`. -/
theorem logWidthRAM {c_w : Nat}
    (cert : Certificate B cm initBudget stepRate (w2WidthBound c_w)) :
    LogWidthRAM B cm :=
  ⟨c_w, cert.peakWidthW2⟩

/-- Schedule-independent terminal RAM cost bound via live upstream `HardwareCost.same_hardware_cost`. -/
theorem hardwareCostBound (cert : Certificate B cm initBudget stepRate widthBound)
    {read : Observer R M} (sim : Refinement o B read obs) :
    HardwareCostBound o B cm (fun n u => initBudget n u + u * stepRate n u) := by
  intro A t ct u r hcs h ref stop path halt
  obtain ⟨fs, refTrace, len⟩ := ref.labels
  obtain ⟨replayFees, g, replay, commits, rel⟩ := sim.replayTrace refTrace (sim.initial A t ct)
  obtain ⟨endFees, g', finish, silent, _, endStop⟩ := sim.finish rel stop
  obtain ⟨replayHcs, hReplayMap, replayM⟩ := trace_liftMeasured cm replay
  obtain ⟨finishHcs, hFinishMap, finishM⟩ := trace_liftMeasured cm finish
  have perm := (same_hardware_cost cm path (replayM.append finishM) halt endStop 0 0 0).2.1
  have counts := (perm.filterMap (fun e => e.base.commit)).length_eq
  rw [← filterMap_base_commit (replayHcs ++ finishHcs), List.map_append, hReplayMap, hFinishMap,
      List.filterMap_append, commits, silent, List.append_nil, List.length_map, len] at counts
  have paid := cert.prefixWork ct path
  dsimp only at paid
  rw [counts] at paid
  exact Nat.le_trans (Nat.le_add_right _ _) paid

/-- **LIVE UPSTREAM `S8S10.RAMPotential.NearLinearRAM`** from ANY Model W2 certificate with
    polylogarithmic step rate `polylogStepRate C c`! -/
theorem nearLinearRAM {C c : Nat}
    (cert : Certificate B cm initBudget (polylogStepRate C c) widthBound)
    {read : Observer R M} (sim : Refinement o B read obs)
    (initialNearLinear : ∀ n u, initBudget n u ≤ C * (1 + n) * polylogFactor c n u) :
    NearLinearRAM o B cm := by
  refine ⟨C, c, ?_⟩
  intro A t ct u r hcs h ref stop path halt
  have hbound := cert.hardwareCostBound sim A t ct u r hcs h ref stop path halt
  let n := (compileRoot A t).nodes.length
  have hSum : initBudget n u + u * polylogStepRate C c n u ≤ nearLinearBound C c n u := by
    calc
      initBudget n u + u * (C * polylogFactor c n u)
          ≤ C * (1 + n) * polylogFactor c n u + u * (C * polylogFactor c n u) :=
            Nat.add_le_add_right (initialNearLinear n u) _
      _ = C * (1 + n) * polylogFactor c n u + C * u * polylogFactor c n u := by ac_rfl
      _ = (C * (1 + n) + C * u) * polylogFactor c n u := by rw [← Nat.add_mul]
      _ = C * (1 + n + u) * polylogFactor c n u := by rw [← Nat.mul_add]
  exact Nat.le_trans hbound hSum

/-- **LIVE UPSTREAM `S8S10.RAMPotential.PolyRAM`** from ANY polylog Model W2 certificate. -/
theorem polyRAM_of_nearLinear {C c : Nat}
    (cert : Certificate B cm initBudget (polylogStepRate C c) widthBound)
    {read : Observer R M} (sim : Refinement o B read obs)
    (initialNearLinear : ∀ n u, initBudget n u ≤ C * (1 + n) * polylogFactor c n u) :
    PolyRAM o B cm :=
  (cert.nearLinearRAM sim initialNearLinear).toPoly

/-- **LIVE UPSTREAM `S8S10.RAMPotential.PolyRAM`** directly from ANY polynomial-step Model W2
    certificate (`stepRate n u = C * (1 + n + u)^e`), yielding degree `e + 1`. -/
theorem polyRAM_of_polyRate {C e : Nat}
    (cert : Certificate B cm initBudget (fun n u => C * (1 + n + u) ^ e) widthBound)
    {read : Observer R M} (sim : Refinement o B read obs)
    (initialPoly : ∀ n u, initBudget n u ≤ C * (1 + n) * (1 + n + u) ^ e) :
    PolyRAM o B cm := by
  refine ⟨C, e + 1, ?_⟩
  intro A t ct u r hcs h ref stop path halt
  have hbound := cert.hardwareCostBound sim A t ct u r hcs h ref stop path halt
  let n := (compileRoot A t).nodes.length
  have hSum : initBudget n u + u * (C * (1 + n + u) ^ e) ≤ polyBound C (e + 1) n u := by
    calc
      initBudget n u + u * (C * (1 + n + u) ^ e)
          ≤ C * (1 + n) * (1 + n + u) ^ e + u * (C * (1 + n + u) ^ e) :=
            Nat.add_le_add_right (initialPoly n u) _
      _ = (C * (1 + n) + C * u) * (1 + n + u) ^ e := by
            rw [Nat.add_mul]; ac_rfl
      _ = C * (1 + n + u) * (1 + n + u) ^ e := by rw [← Nat.mul_add]
      _ = C * ((1 + n + u) ^ e * (1 + n + u)) := by ac_rfl
      _ = C * (1 + n + u) ^ (e + 1) := by rw [Nat.pow_succ]
  exact Nat.le_trans hbound hSum

/-- Also discharges the repository's original physical `CostBound`. -/
theorem physicalCostBound (cert : Certificate B cm initBudget stepRate widthBound)
    {read : Observer R M} (sim : Refinement o B read obs) :
    CostBound o B (fun n u => initBudget n u + u * stepRate n u) := by
  intro A t ct u r cs h ref stop path halt
  obtain ⟨hcs, hmap, hpath⟩ := trace_liftMeasured cm path
  have hram := cert.hardwareCostBound sim A t ct u r hcs h ref stop hpath halt
  have hposAll : ∀ {g₁ g₂ : Live B} {xs},
      Trace (LiveMeasuredFire B cm) xs g₁ g₂ → ∀ e ∈ xs, 1 ≤ e.computeWork := by
    intro g₁ g₂ xs tr
    induction tr with
    | nil => intro e he; cases he
    | cons edge _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | htail
      · exact edge.computeWork_pos
      · exact ih e htail
  have hle := base_work_le (managerCount (B.initial A t)) (cm.netBits (B.initial A t)) hcs
    (hposAll hpath)
  rw [hmap] at hle
  exact Nat.le_trans hle hram

end Certificate

end S8S10.RAMPotentialW2

/-! ============================================================================
    PART 2 — Unbounded-Handle `PureFPlus` BipolarAF `candW2Impl` (`B1`, `B2`, `B5-W2`)
    ============================================================================ -/

namespace S8S10.Candidate101W2

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.RAMPotentialW2
open S8S10.W2Helpers

/-- Pure-$F^+$ local transport/polarity mode carried by each Candidate 101 W2 core cell. -/
inductive FPlusMode where
  | polPos
  | polNeg
  | polMix
  | subUnitGuard
  deriving Repr, DecidableEq, Inhabited

/-- **Unbounded-Handle Candidate 101 W2 Core Record (`CandW2Record`)**:
    Carries genuine unbounded `Nat` Pure-$F^+$ DAG handle IDs (`scopeHandle`, `acc0Handle`,
    `acc1Handle`) with NO finite-state truncation! -/
structure CandW2Record where
  acc0        : Bool
  acc1        : Bool
  mode        : FPlusMode
  cacheHit    : Bool
  scopeHandle : Nat
  acc0Handle  : Nat
  acc1Handle  : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **Unbounded-Handle 3-Manager BipolarAF Datatype (`CandW2Mgr`)**:
    `afL`, `afR`, `afE` carry genuine unbounded `Nat` handle IDs. -/
inductive CandW2Mgr where
  | afL (fwdPol fwdGuard : Bool) (fwdHandle : Nat)
  | afR (bwdPol bwdGuard : Bool) (bwdHandle : Nat)
  | afE (fwdPol fwdGuard : Bool) (fwdHandle : Nat) (bwdPol bwdGuard : Bool) (bwdHandle : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev CandW2Cell := Cell CandW2Record CandW2Mgr

/-- Maximum handle value stored in a core record. -/
def recordMaxHandle (r : CandW2Record) : Nat :=
  max r.scopeHandle (max r.acc0Handle r.acc1Handle)

/-- Maximum handle value stored in a manager. -/
def mgrMaxHandle : CandW2Mgr → Nat
  | .afL _ _ h       => h
  | .afR _ _ h       => h
  | .afE _ _ fh _ _ bh => max fh bh

/-- Maximum handle value stored in any cell. -/
def cellMaxHandle : CandW2Cell → Nat
  | .core _ r    => recordMaxHandle r
  | .manager _ m => mgrMaxHandle m

/-- Parametric BipolarAF cell potential (`core = 0`, `afL/afR = wPure`, `afE = wTwo`). -/
def bipolarCellWeight (wPure wTwo : Nat) : CandW2Cell → Nat
  | .core _ _               => 0
  | .manager _ (.afL _ _ _) => wPure
  | .manager _ (.afR _ _ _) => wPure
  | .manager _ (.afE _ _ _ _ _ _) => wTwo

/-- Exact `(w_pure = 4, w_two = 6)` physical BipolarAF potential weight. -/
def physCellPhi : CandW2Cell → Nat := bipolarCellWeight 4 6

/-- Local `dupPos >< dupNeg` Pure-$F^+$ pairing decision comparing unbounded `scopeHandle`s. -/
def candW2PairingBit (rA rB : CandW2Record) : Bool :=
  rA.scopeHandle == rB.scopeHandle

/-- Absorb an incoming positive manager `M+` into a negative core record (S1/S3/S4). -/
def absorbPos (m : CandW2Mgr) (r : CandW2Record) : CandW2Record :=
  match m with
  | .afL _ fg fh | .afR _ fg fh =>
    { acc0 := true, acc1 := r.acc1 || fg,
      mode := if fg then .polMix else r.mode,
      cacheHit := r.cacheHit,
      scopeHandle := max r.scopeHandle fh,
      acc0Handle := fh,
      acc1Handle := r.acc1Handle }
  | .afE _ fg fh _ _ bh =>
    { acc0 := true, acc1 := true,
      mode := if fg then .subUnitGuard else .polMix,
      cacheHit := false,
      scopeHandle := max r.scopeHandle (max fh bh),
      acc0Handle := fh,
      acc1Handle := max r.acc1Handle bh }

/-- Absorb an incoming negative manager `M-` into a positive core record (S2/S3/S5). -/
def absorbNeg (m : CandW2Mgr) (r : CandW2Record) : CandW2Record :=
  match m with
  | .afL _ fg fh | .afR _ fg fh =>
    { acc0 := true, acc1 := r.acc1 || fg,
      mode := if fg then .polMix else r.mode,
      cacheHit := r.cacheHit,
      scopeHandle := max r.scopeHandle fh,
      acc0Handle := fh,
      acc1Handle := r.acc1Handle }
  | .afE _ fg fh _ _ bh =>
    { acc0 := true, acc1 := true,
      mode := if fg then .subUnitGuard else .polMix,
      cacheHit := false,
      scopeHandle := max r.scopeHandle (max fh bh),
      acc0Handle := fh,
      acc1Handle := max r.acc1Handle bh }

/-- BipolarAF S6 crossing/fusion of two opposing managers `M+ >< M-` preserving handle bounds. -/
def fuseManagers (mA mB : CandW2Mgr) : Option (Polarity × CandW2Mgr) :=
  match mA, mB with
  | .afL p1 g1 h1, .afL p2 g2 h2 =>
    some (.pos, .afE p1 g1 h1 p2 g2 h2)
  | .afL p1 g1 h1, .afR p2 g2 h2 =>
    if p1 == p2 && g1 == g2 && h1 == h2 then none else some (.pos, .afE p1 g1 h1 p2 g2 h2)
  | .afR p1 g1 h1, .afL p2 g2 h2 =>
    if p1 == p2 && g1 == g2 && h1 == h2 then none else some (.neg, .afE p2 g2 h2 p1 g1 h1)
  | .afR p1 g1 h1, .afR p2 g2 h2 =>
    some (.neg, .afE p2 g2 h2 p1 g1 h1)
  | .afE f1 g1 fh1 b1 h1 bh1, .afL p2 g2 h2 =>
    some (.pos, .afE (xor f1 p2) (g1 || g2) (max fh1 h2) b1 h1 bh1)
  | .afE f1 g1 fh1 b1 h1 bh1, .afR p2 g2 h2 =>
    some (.pos, .afE f1 g1 fh1 (xor b1 p2) (h1 || g2) (max bh1 h2))
  | .afL p1 g1 h1, .afE f2 g2 fh2 b2 h2 bh2 =>
    some (.neg, .afE f2 g2 fh2 (xor b2 p1) (h2 || g1) (max bh2 h1))
  | .afR p1 g1 h1, .afE f2 g2 fh2 b2 h2 bh2 =>
    some (.neg, .afE (xor f2 p1) (g2 || g1) (max fh2 h1) b2 h2 bh2)
  | .afE f1 g1 fh1 b1 h1 bh1, .afE f2 g2 fh2 b2 h2 bh2 =>
    some (.pos, .afE (xor f1 b2) (g1 || h2) (max fh1 bh2) (xor b1 f2) (h1 || g2) (max bh1 fh2))

/-- Fuse two opposing accumulator flags `(l, r)` + unbounded handles on an annihilation wire. -/
def fuseAuxFlags (l r : Bool) (hA hB : Nat) : Option CandW2Mgr :=
  match l, r with
  | false, false => none
  | true,  false => some (.afL (hA % 2 == 1) false hA)
  | false, true  => some (.afR (hB % 2 == 1) false hB)
  | true,  true  => some (.afE (hA % 2 == 1) false hA (hB % 2 == 1) false hB)

/-- Child core record synthesized on native commit rules C1–C26, allocating a fresh
    handle `max (recordMaxHandle rA) (recordMaxHandle rB) + 1` (growing by at most `+1` per commit!). -/
def childCoreRecord (rA rB : CandW2Record) (tag : Tag) : CandW2Record :=
  let nextH := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  match tag with
  | .eraPos | .eraNeg =>
    { acc0 := false, acc1 := false, mode := .polPos, cacheHit := true,
      scopeHandle := 0, acc0Handle := 0, acc1Handle := 0 }
  | _ =>
    { acc0 := false, acc1 := false,
      mode := match rA.mode, rB.mode with
              | .subUnitGuard, _ | _, .subUnitGuard => .subUnitGuard
              | .polMix, _ | _, .polMix => .polMix
              | _, _ => .polPos,
      cacheHit := rA.cacheHit && rB.cacheHit,
      scopeHandle := nextH,
      acc0Handle := 0,
      acc1Handle := 0 }

def replacePin (k freshId : Nat) : Endpoint → Endpoint
  | .pin idx => if idx == k then .port freshId 1 else .pin idx
  | e => e

def attachPinMgr (k : Nat) (orient : Polarity) (m : CandW2Mgr)
    (g : Net CandW2Cell) : Net CandW2Cell :=
  let fid := g.nextId
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .pin k) :: g.wires.map fun (u, v) => (replacePin k fid u, replacePin k fid v)⟩

def optAttachPinMgr (k : Nat) (orient : Polarity) (om : Option CandW2Mgr)
    (g : Net CandW2Cell) : Net CandW2Cell :=
  match om with
  | none => g
  | some m => attachPinMgr k orient m g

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
    rcases hd with ⟨i, _⟩
    change max (i + 1) _ = max (i + 1) _
    exact congrArg (max (i + 1)) ih

private theorem stripPayload_attachPinMgr (k : Nat) (orient : Polarity) (m : CandW2Mgr)
    (g : Net CandW2Cell) :
    (attachPinMgr k orient m g).mapLabels stripPayload =
      attachPinMgrUnit k orient (g.mapLabels stripPayload) := by
  unfold attachPinMgr attachPinMgrUnit
  dsimp only
  rw [fresh_mapLabels stripPayload g]
  unfold Net.mapLabels
  rfl

private theorem stripPayload_optAttachPinMgr (k : Nat) (orient : Polarity)
    (om : Option CandW2Mgr) (g : Net CandW2Cell) :
    (optAttachPinMgr k orient om g).mapLabels stripPayload =
      optAttachPinMgrUnit k orient om.isSome (g.mapLabels stripPayload) := by
  cases om with
  | none => rfl
  | some m => exact stripPayload_attachPinMgr k orient m g

def pinMgrOrient (tagA tagB : Tag) (k : Nat) : Polarity :=
  ((tagA.aux ++ tagB.aux).getD k .pos)

def decorateCommitRhs (tagA tagB : Tag) (same : Bool) (rA rB : CandW2Record)
    (base : Net Tag) : Net CandW2Cell :=
  let g0 : Net CandW2Cell := base.mapLabels (fun t => .core t (childCoreRecord rA rB t))
  let o0 := pinMgrOrient tagA tagB 0
  let o1 := pinMgrOrient tagA tagB 1
  let o2 := pinMgrOrient tagA tagB 2
  let o3 := pinMgrOrient tagA tagB 3
  let pureA0 := if rA.acc0 then some (CandW2Mgr.afL (rA.acc0Handle % 2 == 1) false rA.acc0Handle) else none
  let pureA1 := if rA.acc1 then some (CandW2Mgr.afL (rA.acc1Handle % 2 == 1) false rA.acc1Handle) else none
  let pureB0 := if rB.acc0 then some (CandW2Mgr.afL (rB.acc0Handle % 2 == 1) false rB.acc0Handle) else none
  let pureB1 := if rB.acc1 then some (CandW2Mgr.afL (rB.acc1Handle % 2 == 1) false rB.acc1Handle) else none
  match tagA, tagB with
  | .eraPos, _ | _, .eraNeg => g0
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    optAttachPinMgr 1 o1 pureA1 g0
  | .lam, .frc =>
    optAttachPinMgr 2 o2 pureB0 g0
  | .nfrcPos, .nfrcNeg =>
    optAttachPinMgr 0 o0 (fuseAuxFlags rA.acc0 rB.acc0 rA.acc0Handle rB.acc0Handle) g0
  | .nfrcPos, .frc =>
    optAttachPinMgr 1 o1 pureB0 (optAttachPinMgr 0 o0 pureA0 g0)
  | .lam, .app =>
    optAttachPinMgr 1 o1 (fuseAuxFlags rA.acc1 rB.acc1 rA.acc1Handle rB.acc1Handle)
      (optAttachPinMgr 0 o0 (fuseAuxFlags rA.acc0 rB.acc0 rA.acc0Handle rB.acc0Handle) g0)
  | .dupPos, .dupNeg =>
    if same then
      optAttachPinMgr 1 o1 (fuseAuxFlags rA.acc1 rB.acc1 rA.acc1Handle rB.acc1Handle)
        (optAttachPinMgr 0 o0 (fuseAuxFlags rA.acc0 rB.acc0 rA.acc0Handle rB.acc0Handle) g0)
    else
      optAttachPinMgr 3 o3 pureB1
        (optAttachPinMgr 2 o2 pureB0
          (optAttachPinMgr 1 o1 pureA1
            (optAttachPinMgr 0 o0 pureA0 g0)))
  | .dupPos, .frc | .dupPos, .nfrcNeg | .lam, .nfrcNeg =>
    optAttachPinMgr 2 o2 pureB0
      (optAttachPinMgr 1 o1 pureA1
        (optAttachPinMgr 0 o0 pureA0 g0))
  | .nfrcPos, .dupNeg | .nfrcPos, .app =>
    optAttachPinMgr 2 o2 pureB1
      (optAttachPinMgr 1 o1 pureB0
        (optAttachPinMgr 0 o0 pureA0 g0))
  | .dupPos, .app | .lam, .dupNeg | .lapp, .dupNeg =>
    optAttachPinMgr 3 o3 pureB1
      (optAttachPinMgr 2 o2 pureB0
        (optAttachPinMgr 1 o1 pureA1
          (optAttachPinMgr 0 o0 pureA0 g0)))
  | _, _ => g0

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

private theorem fuseAuxFlags_isSome (l r : Bool) (hA hB : Nat) :
    (fuseAuxFlags l r hA hB).isSome = (l || r) := by
  cases l <;> cases r <;> rfl

private theorem pureFlag_isSome (b : Bool) (m : CandW2Mgr) :
    (if b then some m else none).isSome = b := by
  cases b <;> rfl

private theorem stripPayload_mapCore (rA rB : CandW2Record) (base : Net Tag) :
    (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))).mapLabels stripPayload =
      base.mapLabels (fun t => Cell.core t ()) := by
  rcases base with ⟨ns, ws⟩
  unfold Net.mapLabels
  simp only [List.map_map]
  rfl

private theorem stripPayload_decorateCommitRhs (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2Record) (base : Net Tag) :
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

/-- Complete unbounded-handle Candidate 101 W2 local rule table (S1–S6 and C1–C26). -/
def candW2Rule (a b : CandW2Cell) : Option (Patch CandW2Record CandW2Mgr) :=
  match a, b with
  | .manager .pos mA, .manager .neg mB =>
    let rhs : Net CandW2Cell :=
      match fuseManagers mA mB with
      | none => ⟨[], [(.pin 0, .pin 1)]⟩
      | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
      | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩
    some ⟨rhs, none⟩
  | .manager .pos mA, .core tagB rB =>
    if tagB.principal != .neg then none else
    let rB' := absorbPos mA rB
    let auxWires := (List.range tagB.aux.length).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandW2Cell :=
      match mA with
      | .afL _ _ _ | .afR _ _ _ =>
        ⟨[(0, .core tagB rB')], (.port 0 0, .pin 0) :: auxWires⟩
      | .afE _ _ _ bp bg bh =>
        if tagB == .eraNeg then
          ⟨[(0, .core .eraNeg rB')], [(.port 0 0, .pin 0)]⟩
        else
          ⟨[(0, .core tagB rB'), (1, .manager .neg (.afR bp bg bh))],
           (.port 1 0, .pin 0) :: (.port 1 1, .port 0 0) :: auxWires⟩
    some ⟨rhs, none⟩
  | .core tagA rA, .manager .neg mB =>
    if tagA.principal != .pos then none else
    let rA' := absorbNeg mB rA
    let k := tagA.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    let rhs : Net CandW2Cell :=
      match mB with
      | .afL _ _ _ | .afR _ _ _ =>
        ⟨[(0, .core tagA rA')], (.port 0 0, .pin k) :: auxWires⟩
      | .afE _ _ _ bp bg bh =>
        if tagA == .eraPos then
          ⟨[(0, .core .eraPos rA')], [(.port 0 0, .pin 0)]⟩
        else
          ⟨[(0, .core tagA rA'), (1, .manager .pos (.afR bp bg bh))],
           (.port 1 0, .pin k) :: (.port 1 1, .port 0 0) :: auxWires⟩
    some ⟨rhs, none⟩
  | .core tagA rA, .core tagB rB =>
    if tagA.principal != .pos || tagB.principal != .neg then none else
    let same := candW2PairingBit rA rB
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
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel
    · cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · cases a0 <;> cases a1 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel
    · cases a1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · cases a1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · cases a1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel
    · cases a0 <;> cases b0 <;> cases b1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · cases a0 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · cases a0 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases a0 <;> cases b0 <;> cases b1 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel
    · cases a0 <;> cases a1 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · cases a0 <;> cases a1 <;> cases b0 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · exact False.elim (hfan ⟨rfl, rfl⟩)

theorem candW2Rule_typed (a b : CandW2Cell) (k : Patch CandW2Record CandW2Mgr)
    (h : candW2Rule a b = some k) :
    ValidRHS (cellSignature CandW2Record CandW2Mgr) a b k.rhs := by
  rw [stripPayload_validRHS_iff]
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2Rule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2Rule] at h
        | neg =>
          simp only [candW2Rule, Option.some.injEq] at h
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
          simp only [candW2Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mA with
          | afL _ _ _ | afR _ _ _ =>
            simpa [Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid tagB hb).1
          | afE _ _ _ bp bg bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simpa [Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid .eraNeg rfl).1
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid tagB hb).2
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2Rule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2Rule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mB with
          | afL _ _ _ | afR _ _ _ =>
            simpa [Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid tagA ha).1
          | afE _ _ _ bp bg bh =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simpa [Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid .eraPos rfl).1
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid tagA ha).2
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2Rule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
            simp [ha, hb]
          simp only [candW2Rule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            dsimp only [stripPayload]
            rw [stripPayload_decorateCommitRhs]
            have hall := commit_skeleton_valid tagA tagB ha hb
              (candW2PairingBit rA rB) rA.acc0 rA.acc1 rB.acc0 rB.acc1
            rw [hnat] at hall
            exact hall
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2Rule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2Rule, hcond] at h

/-- Initial unbounded-handle assignment: each compiled node `(i, tag)` receives its genuine
    unbounded node ID `scopeHandle := i` (`< n`). -/
def candW2InitRecord (i : Nat) (tag : Tag) : CandW2Record :=
  { acc0 := false
  , acc1 := false
  , mode := match tag with
            | .lam | .app | .lapp | .dupPos | .dupNeg => .polPos
            | _ => .polNeg
  , cacheHit := false
  , scopeHandle := i
  , acc0Handle := 0
  , acc1Handle := 0 }

def candW2Initial (A : Placement) (t : Term) : Net CandW2Cell :=
  let base := compileRoot A t
  ⟨base.nodes.map (fun (i, a) => (i, .core a (candW2InitRecord i a))), base.wires⟩

theorem candW2Initial_wf (A : Placement) (t : Term) (closed : t.Closed) :
    (candW2Initial A t).WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] := by
  have hBase := compileRoot_wellFormed A t closed
  have hEq : (candW2Initial A t).mapLabels stripPayload =
      (compileRoot A t).mapLabels (fun a => Cell.core a ()) := by
    unfold candW2Initial Net.mapLabels; simp only [List.map_map]; rfl
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2Record CandW2Mgr)
    (cellSignature Unit Unit) stripPayload
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) [.neg] (candW2Initial A t)
  have h2 := mapLabels_wellFormed_iff nativeSignature
    (cellSignature Unit Unit) (fun a => Cell.core a ())
    (fun _ => rfl) (fun _ => rfl) [.neg] (compileRoot A t)
  exact h1.mp (hEq ▸ h2.mpr hBase)

/-- **Bridge `B1` (`candW2Impl`)**: Live upstream `S8S10.Implementation CandW2Record CandW2Mgr`
    carrying genuine unbounded `Nat` Pure-$F^+$ handles! -/
def candW2Impl : Implementation CandW2Record CandW2Mgr where
  rule := candW2Rule
  typed := candW2Rule_typed
  initial := candW2Initial
  decoration _ _ _ := EdgeDecoration.core candW2InitRecord
  initialWF := candW2Initial_wf

theorem candW2Rule_total (a b : CandW2Cell)
    (ha : (cellSignature CandW2Record CandW2Mgr).principal a = .pos)
    (hb : (cellSignature CandW2Record CandW2Mgr).principal b = .neg) :
    ∃ patch, candW2Rule a b = some patch := by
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
        unfold candW2Rule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  | core tagA rA =>
    have hpa : tagA.principal = .pos := ha
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => cases hb
      | neg =>
        have hne : (tagA.principal != .pos) = false := by simp [hpa]
        unfold candW2Rule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    | core tagB rB =>
      have hnb : tagB.principal = .neg := hb
      have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
      have hSome := nativeRhs_total tagA tagB hpa hnb (candW2PairingBit rA rB)
      cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
      | none => simp [hnat] at hSome
      | some base =>
        unfold candW2Rule; simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat]; exact ⟨_, rfl⟩

theorem candW2_enabledTotal : EnabledTotal candW2Impl := by
  intro _ _ _ _ _ a b enabled
  exact candW2Rule_total a b enabled.2.2.2.1 enabled.2.2.2.2.1

/-! ### Live Bridge `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`, unique minimality) -/

section W2PrefixCost

private theorem managerCount_coreMap (f : Nat → Tag → CandW2Record) (g : Net Tag) :
    managerCount (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2Cell))), g.wires⟩ : Net CandW2Cell) = 0 := by
  unfold managerCount; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨i, a⟩; simp [ih]

private theorem managerCount_mapCore (rA rB : CandW2Record) (g : Net Tag) :
    managerCount (g.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))) = 0 :=
  managerCount_coreMap (fun _ t => childCoreRecord rA rB t) g

private theorem netWeight_coreMap (w : CandW2Cell → Nat)
    (hCore : ∀ t r, w (.core t r) = 0)
    (f : Nat → Tag → CandW2Record) (g : Net Tag) :
    netWeight w (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2Cell))), g.wires⟩ : Net CandW2Cell) = 0 := by
  unfold netWeight; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.sum_cons, hCore, Nat.zero_add]
    exact ih

private theorem managerCount_attachPinMgr (k : Nat) (o : Polarity) (m : CandW2Mgr) (g : Net CandW2Cell) :
    managerCount (attachPinMgr k o m g) = 1 + managerCount g := by
  unfold attachPinMgr managerCount; simp [Nat.add_comm]

private theorem netWeight_attachPinMgr (w : CandW2Cell → Nat) (k : Nat) (o : Polarity)
    (m : CandW2Mgr) (g : Net CandW2Cell) :
    netWeight w (attachPinMgr k o m g) = w (.manager o m) + netWeight w g := by
  unfold attachPinMgr netWeight; simp [List.map_cons, List.sum_cons]

private theorem candW2_initial_managerCount (A : Placement) (t : Term) :
    managerCount (candW2Impl.initial A t) = 0 :=
  managerCount_coreMap candW2InitRecord (compileRoot A t)

private theorem candW2_initial_liveWeight (w : CandW2Cell → Nat)
    (hCore : ∀ tag r, w (.core tag r) = 0)
    (A : Placement) (t : Term) (closed : t.Closed) :
    liveWeight w (start candW2Impl A t closed) = 0 :=
  netWeight_coreMap w hCore candW2InitRecord (compileRoot A t)

private theorem phys_pure_step {k : Nat} {o : Polarity} {b : Bool} {h : Nat} {g : Net CandW2Cell}
    {bm pm : Nat} (hm : managerCount g ≤ bm) (hp : netWeight physCellPhi g ≤ pm) :
    let g' := optAttachPinMgr k o (if b then some (CandW2Mgr.afL (h % 2 == 1) false h) else none) g
    managerCount g' ≤ 1 + bm ∧ netWeight physCellPhi g' ≤ 4 + pm := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, optAttachPinMgr]; omega
  · simp only [↓reduceIte, optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr]
    have hw : physCellPhi (.manager o (.afL (h % 2 == 1) false h)) = 4 := rfl
    rw [hw]; omega

private theorem phys_fuse_step {k : Nat} {o : Polarity} {l r : Bool} {hA hB : Nat} {g : Net CandW2Cell}
    {bm pm : Nat} (hm : managerCount g ≤ bm) (hp : netWeight physCellPhi g ≤ pm) :
    let g' := optAttachPinMgr k o (fuseAuxFlags l r hA hB) g
    managerCount g' ≤ 1 + bm ∧ netWeight physCellPhi g' ≤ 6 + pm := by
  cases l <;> cases r
  · simp only [fuseAuxFlags, optAttachPinMgr]; omega
  · simp only [fuseAuxFlags, optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr]
    have hw : physCellPhi (.manager o (.afR (hB % 2 == 1) false hB)) = 4 := rfl
    rw [hw]; omega
  · simp only [fuseAuxFlags, optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr]
    have hw : physCellPhi (.manager o (.afL (hA % 2 == 1) false hA)) = 4 := rfl
    rw [hw]; omega
  · simp only [fuseAuxFlags, optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr]
    have hw : physCellPhi (.manager o (.afE (hA % 2 == 1) false hA (hB % 2 == 1) false hB)) = 6 := rfl
    rw [hw]; omega

set_option maxHeartbeats 800000 in
private theorem decorateCommitRhs_phys_bound (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2Record) (base : Net Tag) :
    managerCount (decorateCommitRhs tagA tagB same rA rB base) +
      netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 20 ∧
    netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 16 := by
  have hZM : managerCount (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))) ≤ 0 :=
    Nat.le_of_eq (managerCount_mapCore rA rB base)
  have hZP : netWeight physCellPhi (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))) ≤ 0 :=
    Nat.le_of_eq (netWeight_coreMap physCellPhi (fun _ _ => rfl) (fun _ t => childCoreRecord rA rB t) base)
  have p1 : ∀ (k : Nat) (o : Polarity) (b : Bool) (h : Nat),
      let g := optAttachPinMgr k o (if b then some (CandW2Mgr.afL (h % 2 == 1) false h) else none)
        (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell)))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k o b h
    have ⟨a, c⟩ := phys_pure_step (k := k) (o := o) (b := b) (h := h) hZM hZP; omega
  have p2 : ∀ (k0 : Nat) (o0 : Polarity) (b0 : Bool) (h0 : Nat) (k1 : Nat) (o1 : Polarity) (b1 : Bool) (h1 : Nat),
      let g := optAttachPinMgr k1 o1 (if b1 then some (CandW2Mgr.afL (h1 % 2 == 1) false h1) else none)
        (optAttachPinMgr k0 o0 (if b0 then some (CandW2Mgr.afL (h0 % 2 == 1) false h0) else none)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 b0 h0 k1 o1 b1 h1
    have ⟨a0, c0⟩ := phys_pure_step (k := k0) (o := o0) (b := b0) (h := h0) hZM hZP
    have ⟨a1, c1⟩ := phys_pure_step (k := k1) (o := o1) (b := b1) (h := h1) a0 c0; omega
  have p3 : ∀ (k0 : Nat) (o0 : Polarity) (b0 : Bool) (h0 : Nat) (k1 : Nat) (o1 : Polarity) (b1 : Bool) (h1 : Nat)
      (k2 : Nat) (o2 : Polarity) (b2 : Bool) (h2 : Nat),
      let g := optAttachPinMgr k2 o2 (if b2 then some (CandW2Mgr.afL (h2 % 2 == 1) false h2) else none)
        (optAttachPinMgr k1 o1 (if b1 then some (CandW2Mgr.afL (h1 % 2 == 1) false h1) else none)
          (optAttachPinMgr k0 o0 (if b0 then some (CandW2Mgr.afL (h0 % 2 == 1) false h0) else none)
            (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell)))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 b0 h0 k1 o1 b1 h1 k2 o2 b2 h2
    have ⟨a0, c0⟩ := phys_pure_step (k := k0) (o := o0) (b := b0) (h := h0) hZM hZP
    have ⟨a1, c1⟩ := phys_pure_step (k := k1) (o := o1) (b := b1) (h := h1) a0 c0
    have ⟨a2, c2⟩ := phys_pure_step (k := k2) (o := o2) (b := b2) (h := h2) a1 c1; omega
  have p4 : ∀ (k0 : Nat) (o0 : Polarity) (b0 : Bool) (h0 : Nat) (k1 : Nat) (o1 : Polarity) (b1 : Bool) (h1 : Nat)
      (k2 : Nat) (o2 : Polarity) (b2 : Bool) (h2 : Nat) (k3 : Nat) (o3 : Polarity) (b3 : Bool) (h3 : Nat),
      let g := optAttachPinMgr k3 o3 (if b3 then some (CandW2Mgr.afL (h3 % 2 == 1) false h3) else none)
        (optAttachPinMgr k2 o2 (if b2 then some (CandW2Mgr.afL (h2 % 2 == 1) false h2) else none)
          (optAttachPinMgr k1 o1 (if b1 then some (CandW2Mgr.afL (h1 % 2 == 1) false h1) else none)
            (optAttachPinMgr k0 o0 (if b0 then some (CandW2Mgr.afL (h0 % 2 == 1) false h0) else none)
              (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 b0 h0 k1 o1 b1 h1 k2 o2 b2 h2 k3 o3 b3 h3
    have ⟨a0, c0⟩ := phys_pure_step (k := k0) (o := o0) (b := b0) (h := h0) hZM hZP
    have ⟨a1, c1⟩ := phys_pure_step (k := k1) (o := o1) (b := b1) (h := h1) a0 c0
    have ⟨a2, c2⟩ := phys_pure_step (k := k2) (o := o2) (b := b2) (h := h2) a1 c1
    have ⟨a3, c3⟩ := phys_pure_step (k := k3) (o := o3) (b := b3) (h := h3) a2 c2; omega
  have f1 : ∀ (k : Nat) (o : Polarity) (l r : Bool) (hA hB : Nat),
      let g := optAttachPinMgr k o (fuseAuxFlags l r hA hB)
        (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell)))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k o l r hA hB
    have ⟨a, c⟩ := phys_fuse_step (k := k) (o := o) (l := l) (r := r) (hA := hA) (hB := hB) hZM hZP; omega
  have f2 : ∀ (k0 : Nat) (o0 : Polarity) (l0 r0 : Bool) (hA0 hB0 : Nat)
      (k1 : Nat) (o1 : Polarity) (l1 r1 : Bool) (hA1 hB1 : Nat),
      let g := optAttachPinMgr k1 o1 (fuseAuxFlags l1 r1 hA1 hB1)
        (optAttachPinMgr k0 o0 (fuseAuxFlags l0 r0 hA0 hB0)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))))
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro k0 o0 l0 r0 hA0 hB0 k1 o1 l1 r1 hA1 hB1
    have ⟨a0, c0⟩ := phys_fuse_step (k := k0) (o := o0) (l := l0) (r := r0) (hA := hA0) (hB := hB0) hZM hZP
    have ⟨a1, c1⟩ := phys_fuse_step (k := k1) (o := o1) (l := l1) (r := r1) (hA := hA1) (hB := hB1) a0 c0; omega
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

private theorem physCellPhi_mgr_bounds (s : Polarity) (m : CandW2Mgr) :
    4 ≤ physCellPhi (.manager s m) ∧ physCellPhi (.manager s m) ≤ 6 := by
  cases m <;> simp [physCellPhi, bipolarCellWeight]

theorem candW2Rule_phys_bounds (a b : CandW2Cell) (patch : Patch CandW2Record CandW2Mgr)
    (h : candW2Rule a b = some patch) :
    (1 + managerCount patch.rhs + netWeight physCellPhi patch.rhs ≤
      physCellPhi a + physCellPhi b + commitCredit 21 ⟨patch.commit, managerCount patch.rhs⟩) ∧
    (patch.commit = none →
      netWeight physCellPhi patch.rhs + 2 ≤ physCellPhi a + physCellPhi b) ∧
    (patch.commit.isSome = true →
      netWeight physCellPhi patch.rhs ≤ physCellPhi a + physCellPhi b + 16) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2Rule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2Rule] at h
        | neg =>
          simp only [candW2Rule, Option.some.injEq] at h; subst h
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
          simp only [candW2Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mA with
          | afL _ _ _ | afR _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ bp bg bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2Rule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2Rule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mB with
          | afL _ _ _ | afR _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ bp bg bh =>
            by_cases hera : tagA = .eraPos
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2Rule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2Rule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hB := decorateCommitRhs_phys_bound tagA tagB (candW2PairingBit rA rB) rA rB base
            have hA0 : physCellPhi (.core tagA rA) = 0 := rfl
            have hB0 : physCellPhi (.core tagB rB) = 0 := rfl
            simp only [commitCredit, Option.isSome_some, ↓reduceIte, hA0, hB0, Nat.add_zero]
            exact ⟨by omega, fun hc => Option.noConfusion hc, fun _ => hB.2⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2Rule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2Rule, hcond] at h

/-- **Bridge `B2` (`candW2_prefixCert`)**: Live upstream `S8S10.PrefixCost.Certificate`
    at `(w_pure = 4, w_two = 6, budget n = 5 * n, rate = 21)` for unbounded-handle `candW2Impl`. -/
def candW2_prefixCert : PrefixCost.Certificate candW2Impl (fun n => 5 * n) 21 where
  potential := liveWeight physCellPhi
  initial A t closed := by
    rw [candW2_initial_managerCount, candW2_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    omega
  step edge :=
    liveWeight_fire_bound physCellPhi (fun c => 1 + c.managers) (commitCredit 21)
      (fun a b p hp => (candW2Rule_phys_bounds a b p hp).1) edge

theorem candW2_prefix_work_5n_21u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2Impl}
    (path : Trace (LiveFire candW2Impl) cs (start candW2Impl A t ct) g) :
    Cost.work (managerCount (candW2Impl.initial A t)) cs +
        candW2_prefixCert.potential g ≤
      5 * (compileRoot A t).nodes.length + 21 * (cs.filterMap Charge.commit).length :=
  candW2_prefixCert.prefix ct path

theorem candW2_noInfiniteSilent (g : Live candW2Impl) :
    ¬ InfiniteRun (SilentStep candW2Impl) g :=
  candW2_prefixCert.noInfiniteSilent g

def silentCount (cs : List Charge) : Nat :=
  (cs.filter fun c => c.commit.isNone).length

private theorem silentCount_cons (c : Charge) (cs : List Charge) :
    silentCount (c :: cs) = (if c.commit.isNone then 1 else 0) + silentCount cs := by
  unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]

private theorem commitCount_cons (c : Charge) (cs : List Charge) :
    ((c :: cs).filterMap Charge.commit).length =
      (if c.commit.isSome then 1 else 0) + (cs.filterMap Charge.commit).length := by
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

theorem candW2_live_sharp_step {g h : Live candW2Impl} {c : Charge}
    (step : LiveFire candW2Impl g c h) :
    2 * (if c.commit.isNone then 1 else 0) + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (if c.commit.isSome then 1 else 0) := by
  refine liveWeight_fire_bound physCellPhi
    (fun ch => 2 * (if ch.commit.isNone then 1 else 0))
    (fun ch => 16 * (if ch.commit.isSome then 1 else 0)) ?_ step
  intro a b patch hp
  have hB := candW2Rule_phys_bounds a b patch hp
  cases hc : patch.commit with
  | none =>
    have hS := hB.2.1 hc
    simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]; omega
  | some _ =>
    have hC := hB.2.2 (by simp [hc])
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]; omega

theorem candW2_segment_silent_8u {g h : Live candW2Impl} {cs : List Charge}
    (path : Trace (LiveFire candW2Impl) cs g h) :
    2 * silentCount cs + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (cs.filterMap Charge.commit).length := by
  induction path with
  | nil => simp [silentCount]
  | cons edge _ ih =>
    have hStep := candW2_live_sharp_step edge
    rw [silentCount_cons, commitCount_cons]; omega

theorem candW2_silent_steps_8u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2Impl}
    (path : Trace (LiveFire candW2Impl) cs (start candW2Impl A t ct) g) :
    silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length := by
  have hSeg := candW2_segment_silent_8u path
  rw [candW2_initial_liveWeight physCellPhi (fun _ _ => rfl)] at hSeg
  omega

theorem candW2_silent_steps_14u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2Impl}
    (path : Trace (LiveFire candW2Impl) cs (start candW2Impl A t ct) g) :
    silentCount cs ≤ 14 * (cs.filterMap Charge.commit).length :=
  Nat.le_trans (candW2_silent_steps_8u ct path) (Nat.mul_le_mul_right _ (by decide))

theorem candW2_weights_4_6_21_unique_min {wPure wTwo rate : Nat}
    (hValid : ∀ a b patch, candW2Rule a b = some patch →
      1 + managerCount patch.rhs + netWeight (bipolarCellWeight wPure wTwo) patch.rhs ≤
        bipolarCellWeight wPure wTwo a + bipolarCellWeight wPure wTwo b +
          commitCredit rate ⟨patch.commit, managerCount patch.rhs⟩) :
    4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate := by
  let rFull : CandW2Record := ⟨true, true, .polPos, false, 1, 1, 1⟩
  let rOpp  : CandW2Record := ⟨true, true, .polPos, false, 2, 2, 2⟩
  have hS4 : 2 + wPure ≤ wTwo := by
    have h := hValid (.manager .pos (.afE false false 0 false false 0)) (.core .app rFull) _ rfl
    simpa [managerCount, netWeight, bipolarCellWeight, commitCredit] using h
  have hS6 : 2 + wTwo ≤ wPure + wPure := by
    have h := hValid (.manager .pos (.afL false false 0)) (.manager .neg (.afL false false 0)) _ rfl
    simpa [managerCount, netWeight, bipolarCellWeight, commitCredit] using h
  have hC23 : 5 + 4 * wPure ≤ rate := by
    have hTot := nativeRhs_total .dupPos .dupNeg rfl rfl false
    cases hnat : nativeRhs false .dupPos .dupNeg with
    | none => simp [hnat] at hTot
    | some base =>
      have hRule : candW2Rule (.core .dupPos rFull) (.core .dupNeg rOpp) =
          some ⟨decorateCommitRhs .dupPos .dupNeg false rFull rOpp base,
                some (actionOf .dupPos .dupNeg false)⟩ := by
        simp [candW2Rule, candW2PairingBit, Tag.principal, rFull, rOpp, hnat]
      have h := hValid (.core .dupPos rFull) (.core .dupNeg rOpp) _ hRule
      have hZM := managerCount_mapCore rFull rOpp base
      have hZP : netWeight (bipolarCellWeight wPure wTwo)
          (base.mapLabels (fun t => (Cell.core t (childCoreRecord rFull rOpp t) : CandW2Cell))) = 0 :=
        netWeight_coreMap (bipolarCellWeight wPure wTwo) (fun _ _ => rfl)
          (fun _ t => childCoreRecord rFull rOpp t) base
      simp only [decorateCommitRhs, rFull, rOpp, Bool.false_eq_true, ↓reduceIte,
        optAttachPinMgr, managerCount_attachPinMgr, netWeight_attachPinMgr,
        commitCredit, Option.isSome_some] at h
      change 1 + (1 + (1 + (1 + (1 + managerCount (base.mapLabels (fun t => (Cell.core t (childCoreRecord rFull rOpp t) : CandW2Cell))))))) +
          (bipolarCellWeight wPure wTwo (.manager _ (.afL _ false 2)) +
            (bipolarCellWeight wPure wTwo (.manager _ (.afL _ false 2)) +
              (bipolarCellWeight wPure wTwo (.manager _ (.afL _ false 1)) +
                (bipolarCellWeight wPure wTwo (.manager _ (.afL _ false 1)) +
                  netWeight (bipolarCellWeight wPure wTwo) (base.mapLabels (fun t => (Cell.core t (childCoreRecord rFull rOpp t) : CandW2Cell))))))) ≤
        bipolarCellWeight wPure wTwo (.core .dupPos rFull) +
          bipolarCellWeight wPure wTwo (.core .dupNeg rOpp) + rate at h
      rw [hZM, hZP] at h
      simp only [bipolarCellWeight] at h
      omega
  omega

end W2PrefixCost

/-! ### Self-Delimiting Unbounded `BitEncoding`s, Anti-Truncation & `B5-W2` Certificate -/

section W2HardwareAndRAM

/-- Prefix-free bit-doubling encoding: `false ↦ 00`, `true ↦ 01`, terminator `10`. -/
def encDelim : List Bool → List Bool
  | []      => [true, false]
  | b :: bs => false :: b :: encDelim bs

theorem encDelim_length (bs : List Bool) : (encDelim bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp only [encDelim, List.length_cons, ih]; omega

theorem encDelim_prefix_inj {xs ys r₁ r₂ : List Bool}
    (h : encDelim xs ++ r₁ = encDelim ys ++ r₂) : xs = ys ∧ r₁ = r₂ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [encDelim, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.2.2⟩
    | cons b tl =>
      simp [encDelim] at h
  | cons a tl ih =>
    cases ys with
    | nil => simp [encDelim] at h
    | cons b tl' =>
      simp only [encDelim, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.2.2
      exact ⟨congrArg (· :: tl) h.2.1, rfl⟩

def encodeFPlusMode : FPlusMode → List Bool
  | .polPos       => [false, false]
  | .polNeg       => [false, true]
  | .polMix       => [true,  false]
  | .subUnitGuard => [true,  true]

theorem encodeFPlusMode_prefix_inj {m₁ m₂ : FPlusMode} {r₁ r₂ : List Bool}
    (h : encodeFPlusMode m₁ ++ r₁ = encodeFPlusMode m₂ ++ r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  cases m₁ <;> cases m₂ <;> simp [encodeFPlusMode] at h
  all_goals exact ⟨rfl, h⟩

/-- Injective `BitEncoding CandW2Record` encoding all 3 unbounded `Nat` handles without truncation. -/
def candW2RecordEnc : BitEncoding CandW2Record where
  encode r :=
    r.acc0 :: r.acc1 :: r.cacheHit ::
      (encodeFPlusMode r.mode ++
        encDelim (BitEncoding.natBits r.scopeHandle) ++
        encDelim (BitEncoding.natBits r.acc0Handle) ++
        BitEncoding.natBits r.acc1Handle)
  injective := by
    rintro ⟨a0, a1, m1, c1, s1, h01, h11⟩ ⟨b0, b1, m2, c2, s2, h02, h12⟩ h
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, hrest⟩
    simp only [List.append_assoc] at hrest
    obtain ⟨hm, hrest1⟩ := encodeFPlusMode_prefix_inj hrest
    subst hm
    obtain ⟨hs, hrest2⟩ := encDelim_prefix_inj hrest1
    obtain ⟨hh0, hh1⟩ := encDelim_prefix_inj hrest2
    have es := BitEncoding.natBinary.injective hs
    have e0 := BitEncoding.natBinary.injective hh0
    have e1 := BitEncoding.natBinary.injective hh1
    subst es; subst e0; subst e1; rfl

/-- Injective `BitEncoding CandW2Mgr` encoding unbounded `Nat` handles on `afL`, `afR`, `afE`. -/
def candW2MgrEnc : BitEncoding CandW2Mgr where
  encode
    | .afL p g h             => false :: false :: p :: g :: BitEncoding.natBits h
    | .afR p g h             => false :: true  :: p :: g :: BitEncoding.natBits h
    | .afE fp fg fh bp bg bh =>
        true :: false :: fp :: fg :: bp :: bg ::
          (encDelim (BitEncoding.natBits fh) ++ BitEncoding.natBits bh)
  injective := by
    intro x y h
    cases x <;> cases y <;> simp only [List.cons.injEq] at h
    · rcases h with ⟨_, _, rfl, rfl, hh⟩
      exact congrArg _ (BitEncoding.natBinary.injective hh)
    · cases h.2.1
    · cases h.1
    · cases h.2.1
    · rcases h with ⟨_, _, rfl, rfl, hh⟩
      exact congrArg _ (BitEncoding.natBinary.injective hh)
    · cases h.1
    · cases h.1
    · cases h.1
    · rcases h with ⟨_, _, rfl, rfl, rfl, rfl, hrest⟩
      obtain ⟨hfh, hbh⟩ := encDelim_prefix_inj hrest
      have ef := BitEncoding.natBinary.injective hfh
      have eb := BitEncoding.natBinary.injective hbh
      subst ef; subst eb; rfl

/-- **Anti-Truncation Theorem 1**: `CandW2Record` has NO fixed bit-width bound — it genuinely
    supports arbitrarily large unbounded `Nat` handles! -/
theorem candW2Record_unbounded : ∀ w, ∃ r : CandW2Record, w < candW2RecordEnc.width r := by
  intro w
  refine ⟨⟨false, false, .polPos, false, 2 ^ w, 0, 0⟩, ?_⟩
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hlen := natBits_length_eq_succ_log2 h1
  rw [log2_pow2] at hlen
  simp only [BitEncoding.width, candW2RecordEnc, encodeFPlusMode, List.length_cons,
    List.length_append, encDelim_length, hlen]
  omega

/-- **Anti-Truncation Theorem 2**: `CandW2Mgr` has NO fixed bit-width bound! -/
theorem candW2Mgr_unbounded : ∀ w, ∃ m : CandW2Mgr, w < candW2MgrEnc.width m := by
  intro w
  refine ⟨.afL false false (2 ^ w), ?_⟩
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hlen := natBits_length_eq_succ_log2 h1
  rw [log2_pow2] at hlen
  simp only [BitEncoding.width, candW2MgrEnc, List.length_cons, hlen]
  omega

def candW2CostModel : CostModel CandW2Record CandW2Mgr :=
  CostModel.bitLinear candW2RecordEnc candW2MgrEnc

theorem candW2RecordEnc_width_le (r : CandW2Record) :
    candW2RecordEnc.width r ≤ 14 * (Nat.log2 (2 + recordMaxHandle r) + 1) := by
  have hm : (encodeFPlusMode r.mode).length = 2 := by cases r.mode <;> rfl
  have hs := Nat.le_trans (natBits_length_le_log2 r.scopeHandle)
    (Nat.add_le_add_right (log2_mono (a := 2 + r.scopeHandle) (b := 2 + recordMaxHandle r)
      (by unfold recordMaxHandle; omega)) 1)
  have h0 := Nat.le_trans (natBits_length_le_log2 r.acc0Handle)
    (Nat.add_le_add_right (log2_mono (a := 2 + r.acc0Handle) (b := 2 + recordMaxHandle r)
      (by unfold recordMaxHandle; omega)) 1)
  have h1 := Nat.le_trans (natBits_length_le_log2 r.acc1Handle)
    (Nat.add_le_add_right (log2_mono (a := 2 + r.acc1Handle) (b := 2 + recordMaxHandle r)
      (by unfold recordMaxHandle; omega)) 1)
  have hL : 1 ≤ Nat.log2 (2 + recordMaxHandle r) + 1 := Nat.succ_pos _
  simp only [BitEncoding.width, candW2RecordEnc, List.length_cons, List.length_append,
    hm, encDelim_length]
  omega

theorem candW2MgrEnc_width_le (m : CandW2Mgr) :
    candW2MgrEnc.width m ≤ 11 * (Nat.log2 (2 + mgrMaxHandle m) + 1) := by
  cases m with
  | afL p g h | afR p g h =>
    have hh := natBits_length_le_log2 h
    have hL : 1 ≤ Nat.log2 (2 + h) + 1 := Nat.succ_pos _
    simp only [BitEncoding.width, candW2MgrEnc, mgrMaxHandle, List.length_cons]
    omega
  | afE fp fg fh bp bg bh =>
    have hf := Nat.le_trans (natBits_length_le_log2 fh)
      (Nat.add_le_add_right (log2_mono (a := 2 + fh) (b := 2 + max fh bh) (by omega)) 1)
    have hb := Nat.le_trans (natBits_length_le_log2 bh)
      (Nat.add_le_add_right (log2_mono (a := 2 + bh) (b := 2 + max fh bh) (by omega)) 1)
    have hL : 1 ≤ Nat.log2 (2 + max fh bh) + 1 := Nat.succ_pos _
    simp only [BitEncoding.width, candW2MgrEnc, mgrMaxHandle, List.length_cons,
      List.length_append, encDelim_length]
    omega

theorem candW2CostModel_cellBits_le {c : CandW2Cell} {H : Nat} (hH : cellMaxHandle c ≤ H) :
    candW2CostModel.cellBits c ≤ 14 * (Nat.log2 (2 + H) + 1) := by
  have hlog := log2_mono (a := 2 + cellMaxHandle c) (b := 2 + H) (by omega)
  cases c with
  | core _ r =>
    have h := candW2RecordEnc_width_le r
    change candW2RecordEnc.width r ≤ 14 * (Nat.log2 (2 + H) + 1)
    simp only [cellMaxHandle] at hlog
    omega
  | manager _ m =>
    have h := candW2MgrEnc_width_le m
    change candW2MgrEnc.width m ≤ 14 * (Nat.log2 (2 + H) + 1)
    simp only [cellMaxHandle] at hlog
    omega

theorem candW2CostModel_maxCellBits_le {g : Net CandW2Cell} {H : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) :
    candW2CostModel.maxCellBits g ≤ 14 * (Nat.log2 (2 + H) + 1) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.maxCellBits
  rw [netMaxVal_le_iff] at hH
  dsimp only at hH ⊢
  induction nodes with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2CostModel_cellBits_le (hH i c List.mem_cons_self)
    have htl := ih fun j d hj => hH j d (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨hc, htl⟩

theorem candW2CostModel_netBits_le {g : Net CandW2Cell} {H : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) :
    candW2CostModel.netBits g ≤ g.nodes.length * (14 * (Nat.log2 (2 + H) + 1)) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.netBits
  rw [netMaxVal_le_iff] at hH
  dsimp only at hH ⊢
  induction nodes with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2CostModel_cellBits_le (hH i c List.mem_cons_self)
    have htl := ih fun j d hj => hH j d (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### Local Handle-Growth Bounds (Silent: `≤ H`, Commit: `≤ H + 1`) -/

private theorem absorbPos_maxHandle (m : CandW2Mgr) (r : CandW2Record) :
    recordMaxHandle (absorbPos m r) ≤ max (mgrMaxHandle m) (recordMaxHandle r) := by
  cases m <;> simp [absorbPos, recordMaxHandle, mgrMaxHandle] <;> omega

private theorem absorbNeg_maxHandle (m : CandW2Mgr) (r : CandW2Record) :
    recordMaxHandle (absorbNeg m r) ≤ max (mgrMaxHandle m) (recordMaxHandle r) := by
  cases m <;> simp [absorbNeg, recordMaxHandle, mgrMaxHandle] <;> omega

private theorem fuseManagers_maxHandle (mA mB : CandW2Mgr) (o : Polarity) (m : CandW2Mgr)
    (h : fuseManagers mA mB = some (o, m)) :
    mgrMaxHandle m ≤ max (mgrMaxHandle mA) (mgrMaxHandle mB) := by
  cases mA <;> cases mB <;> simp only [fuseManagers] at h
  all_goals try split at h
  all_goals try cases h
  all_goals simp only [mgrMaxHandle]
  all_goals omega

private theorem childCoreRecord_maxHandle (rA rB : CandW2Record) (t : Tag) :
    recordMaxHandle (childCoreRecord rA rB t) ≤ max (recordMaxHandle rA) (recordMaxHandle rB) + 1 := by
  cases t <;> simp [childCoreRecord, recordMaxHandle] <;> omega

private theorem netMaxVal_attachPinMgr (k : Nat) (o : Polarity) (m : CandW2Mgr) (g : Net CandW2Cell) :
    netMaxVal cellMaxHandle (attachPinMgr k o m g) = max (mgrMaxHandle m) (netMaxVal cellMaxHandle g) := rfl

private theorem netMaxVal_optAttachPinMgr_le {k : Nat} {o : Polarity} {om : Option CandW2Mgr}
    {g : Net CandW2Cell} {B : Nat}
    (hg : netMaxVal cellMaxHandle g ≤ B)
    (hm : ∀ m, om = some m → mgrMaxHandle m ≤ B) :
    netMaxVal cellMaxHandle (optAttachPinMgr k o om g) ≤ B := by
  cases om with
  | none => exact hg
  | some m =>
    simp only [optAttachPinMgr, netMaxVal_attachPinMgr]
    exact Nat.max_le.mpr ⟨hm m rfl, hg⟩

set_option maxHeartbeats 800000 in
private theorem decorateCommitRhs_maxHandle_and_nodes (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2Record) (base : Net Tag) (hLen : base.nodes.length ≤ 4) :
    let rhs := decorateCommitRhs tagA tagB same rA rB base
    netMaxVal cellMaxHandle rhs ≤ max (recordMaxHandle rA) (recordMaxHandle rB) + 1 ∧
    rhs.nodes.length ≤ 8 := by
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  let g0 : Net CandW2Cell := base.mapLabels (fun t => .core t (childCoreRecord rA rB t))
  have hBaseH : netMaxVal cellMaxHandle g0 ≤ B := by
    rw [netMaxVal_le_iff]
    intro id c hmem
    unfold g0 Net.mapLabels at hmem
    obtain ⟨⟨j, t⟩, _, heq⟩ := List.mem_map.mp hmem
    cases heq
    exact childCoreRecord_maxHandle rA rB t
  have hBaseL : g0.nodes.length ≤ 4 := by
    simpa [g0, Net.mapLabels] using hLen
  have hPureLe : ∀ (b : Bool) (h : Nat), h ≤ B →
      ∀ m, (if b then some (CandW2Mgr.afL (h % 2 == 1) false h) else none) = some m → mgrMaxHandle m ≤ B := by
    intro b h hh m hm
    cases b <;> simp at hm
    subst hm; simpa [mgrMaxHandle] using hh
  have hFuseLe : ∀ (l r : Bool) (h1 h2 : Nat), h1 ≤ B → h2 ≤ B →
      ∀ m, fuseAuxFlags l r h1 h2 = some m → mgrMaxHandle m ≤ B := by
    intro l r h1 h2 hh1 hh2 m hm
    cases l <;> cases r <;> simp [fuseAuxFlags] at hm
    all_goals subst hm
    all_goals simp [mgrMaxHandle]; omega
  have hStepOpt : ∀ (k : Nat) (o : Polarity) (om : Option CandW2Mgr) (g : Net CandW2Cell) (L : Nat),
      (netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ L) →
      (∀ m, om = some m → mgrMaxHandle m ≤ B) →
      netMaxVal cellMaxHandle (optAttachPinMgr k o om g) ≤ B ∧
        (optAttachPinMgr k o om g).nodes.length ≤ L + 1 := by
    intro k o om g L ⟨hgH, hgL⟩ hm
    refine ⟨netMaxVal_optAttachPinMgr_le hgH hm, ?_⟩
    cases om with
    | none => simp [optAttachPinMgr]; omega
    | some m => simp [optAttachPinMgr, attachPinMgr]; omega
  have hA0 : rA.acc0Handle ≤ B := by dsimp [B, recordMaxHandle]; omega
  have hA1 : rA.acc1Handle ≤ B := by dsimp [B, recordMaxHandle]; omega
  have hB0 : rB.acc0Handle ≤ B := by dsimp [B, recordMaxHandle]; omega
  have hB1 : rB.acc1Handle ≤ B := by dsimp [B, recordMaxHandle]; omega
  have hBase0 : netMaxVal cellMaxHandle g0 ≤ B ∧ g0.nodes.length ≤ 4 := ⟨hBaseH, hBaseL⟩
  have hPA0 := hPureLe rA.acc0 rA.acc0Handle hA0
  have hPA1 := hPureLe rA.acc1 rA.acc1Handle hA1
  have hPB0 := hPureLe rB.acc0 rB.acc0Handle hB0
  have hPB1 := hPureLe rB.acc1 rB.acc1Handle hB1
  have hF0 := hFuseLe rA.acc0 rB.acc0 rA.acc0Handle rB.acc0Handle hA0 hB0
  have hF1 := hFuseLe rA.acc1 rB.acc1 rA.acc1Handle rB.acc1Handle hA1 hB1
  have c1 : ∀ k0 o0 om0, (∀ m, om0 = some m → mgrMaxHandle m ≤ B) →
      let g := optAttachPinMgr k0 o0 om0 g0
      netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ 8 := by
    intro k0 o0 om0 hm0
    have s1 := hStepOpt k0 o0 om0 g0 4 hBase0 hm0; exact ⟨s1.1, by omega⟩
  have c2 : ∀ k0 o0 om0 k1 o1 om1,
      (∀ m, om0 = some m → mgrMaxHandle m ≤ B) → (∀ m, om1 = some m → mgrMaxHandle m ≤ B) →
      let g := optAttachPinMgr k1 o1 om1 (optAttachPinMgr k0 o0 om0 g0)
      netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ 8 := by
    intro k0 o0 om0 k1 o1 om1 hm0 hm1
    have s1 := hStepOpt k0 o0 om0 g0 4 hBase0 hm0
    have s2 := hStepOpt k1 o1 om1 _ 5 s1 hm1; exact ⟨s2.1, by omega⟩
  have c3 : ∀ k0 o0 om0 k1 o1 om1 k2 o2 om2,
      (∀ m, om0 = some m → mgrMaxHandle m ≤ B) → (∀ m, om1 = some m → mgrMaxHandle m ≤ B) →
      (∀ m, om2 = some m → mgrMaxHandle m ≤ B) →
      let g := optAttachPinMgr k2 o2 om2 (optAttachPinMgr k1 o1 om1 (optAttachPinMgr k0 o0 om0 g0))
      netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ 8 := by
    intro k0 o0 om0 k1 o1 om1 k2 o2 om2 hm0 hm1 hm2
    have s1 := hStepOpt k0 o0 om0 g0 4 hBase0 hm0
    have s2 := hStepOpt k1 o1 om1 _ 5 s1 hm1
    have s3 := hStepOpt k2 o2 om2 _ 6 s2 hm2; exact ⟨s3.1, by omega⟩
  have c4 : ∀ k0 o0 om0 k1 o1 om1 k2 o2 om2 k3 o3 om3,
      (∀ m, om0 = some m → mgrMaxHandle m ≤ B) → (∀ m, om1 = some m → mgrMaxHandle m ≤ B) →
      (∀ m, om2 = some m → mgrMaxHandle m ≤ B) → (∀ m, om3 = some m → mgrMaxHandle m ≤ B) →
      let g := optAttachPinMgr k3 o3 om3 (optAttachPinMgr k2 o2 om2 (optAttachPinMgr k1 o1 om1 (optAttachPinMgr k0 o0 om0 g0)))
      netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ 8 := by
    intro k0 o0 om0 k1 o1 om1 k2 o2 om2 k3 o3 om3 hm0 hm1 hm2 hm3
    have s1 := hStepOpt k0 o0 om0 g0 4 hBase0 hm0
    have s2 := hStepOpt k1 o1 om1 _ 5 s1 hm1
    have s3 := hStepOpt k2 o2 om2 _ 6 s2 hm2
    have s4 := hStepOpt k3 o3 om3 _ 7 s3 hm3; exact ⟨s4.1, by omega⟩
  unfold decorateCommitRhs
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals try (cases same <;> simp only [Bool.false_eq_true, ↓reduceIte])
  all_goals
    first
    | exact ⟨hBaseH, Nat.le_trans hBaseL (by decide)⟩
    | (apply c1; first | exact hPA0 | exact hPA1 | exact hPB0 | exact hPB1 | exact hF0 | exact hF1)
    | (apply c2 <;> first | exact hPA0 | exact hPA1 | exact hPB0 | exact hPB1 | exact hF0 | exact hF1)
    | (apply c3 <;> first | exact hPA0 | exact hPA1 | exact hPB0 | exact hPB1 | exact hF0 | exact hF1)
    | (apply c4 <;> first | exact hPA0 | exact hPA1 | exact hPB0 | exact hPB1 | exact hF0 | exact hF1)

private theorem nativeRhs_nodes_le_4 (same : Bool) (tagA tagB : Tag) (base : Net Tag)
    (h : nativeRhs same tagA tagB = some base) :
    base.nodes.length ≤ 4 := by
  have hall : (nativeRhs same tagA tagB).all (fun n => decide (n.nodes.length ≤ 4)) = true := by
    cases same <;> cases tagA <;> cases tagB <;> decide +kernel
  rw [h] at hall
  simpa using hall

/-- Per-rule handle-growth and RHS node-count bounds for ALL S1–S6 and C1–C26 rules! -/
theorem candW2Rule_handle_and_size (a b : CandW2Cell) (patch : Patch CandW2Record CandW2Mgr)
    (h : candW2Rule a b = some patch) :
    (patch.commit = none →
      netMaxVal cellMaxHandle patch.rhs ≤ max (cellMaxHandle a) (cellMaxHandle b) ∧
      patch.rhs.nodes.length ≤ 2 ∧
      managerCount patch.rhs ≤ 1) ∧
    (patch.commit.isSome = true →
      netMaxVal cellMaxHandle patch.rhs ≤ max (cellMaxHandle a) (cellMaxHandle b) + 1 ∧
      patch.rhs.nodes.length ≤ 8 ∧
      managerCount patch.rhs ≤ 4) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2Rule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2Rule] at h
        | neg =>
          simp only [candW2Rule, Option.some.injEq] at h; subst h
          cases hf : fuseManagers mA mB with
          | none =>
            refine ⟨fun _ => ?_, fun hc => by cases hc⟩
            simp [netMaxVal, managerCount]
          | some pm =>
            rcases pm with ⟨orient, m⟩
            have hm := fuseManagers_maxHandle mA mB orient m hf
            cases orient <;>
              (refine ⟨fun _ => ?_, fun hc => by cases hc⟩
               simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                 cellMaxHandle, List.length_cons, List.length_nil, managerCount, List.countP_cons,
                 List.countP_nil, ↓reduceIte]
               omega)
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [candW2Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbPos_maxHandle mA rB
          cases mA with
          | afL _ _ _ | afR _ _ _ =>
            refine ⟨fun _ => ?_, fun hc => by cases hc⟩
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, List.length_cons, List.length_nil, managerCount, List.countP_cons,
              List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            omega
          | afE fp fg fh bp bg bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              refine ⟨fun _ => ?_, fun hc => by cases hc⟩
              simp only [beq_self_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, List.length_cons, List.length_nil,
                managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true]
              omega
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              refine ⟨fun _ => ?_, fun hc => by cases hc⟩
              simp only [heraB, Bool.false_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, mgrMaxHandle, List.length_cons,
                List.length_nil, managerCount, List.countP_cons, List.countP_nil] at habs ⊢
              omega
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2Rule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2Rule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2Rule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbNeg_maxHandle mB rA
          cases mB with
          | afL _ _ _ | afR _ _ _ =>
            refine ⟨fun _ => ?_, fun hc => by cases hc⟩
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, List.length_cons, List.length_nil, managerCount, List.countP_cons,
              List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            omega
          | afE fp fg fh bp bg bh =>
            by_cases hera : tagA = .eraPos
            · subst hera
              refine ⟨fun _ => ?_, fun hc => by cases hc⟩
              simp only [beq_self_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, List.length_cons, List.length_nil,
                managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true]
              omega
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              refine ⟨fun _ => ?_, fun hc => by cases hc⟩
              simp only [heraB, Bool.false_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, mgrMaxHandle, List.length_cons,
                List.length_nil, managerCount, List.countP_cons, List.countP_nil] at habs ⊢
              omega
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2Rule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2Rule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hLen := nativeRhs_nodes_le_4 _ _ _ _ hnat
            have ⟨hMax, hNodes⟩ := decorateCommitRhs_maxHandle_and_nodes tagA tagB
              (candW2PairingBit rA rB) rA rB base hLen
            have hPhys := decorateCommitRhs_phys_bound tagA tagB (candW2PairingBit rA rB) rA rB base
            have hMgr : managerCount (decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base) ≤ 4 := by
              -- Every manager has weight ≥ 4 and total weight ≤ 16!
              have h4 : ∀ g : Net CandW2Cell, 4 * managerCount g ≤ netWeight physCellPhi g := by
                intro g
                rcases g with ⟨ns, ws⟩
                unfold managerCount netWeight
                dsimp only
                induction ns with
                | nil => simp
                | cons hd tl ih =>
                  rcases hd with ⟨_, c⟩
                  cases c with
                  | core t r =>
                    have hw : physCellPhi (.core t r) = 0 := rfl
                    simp only [List.countP_cons, List.map_cons, List.sum_cons, Bool.false_eq_true,
                      ↓reduceIte, hw]
                    omega
                  | manager s m =>
                    have hge := (physCellPhi_mgr_bounds s m).1
                    simp only [List.countP_cons, List.map_cons, List.sum_cons, ↓reduceIte]
                    omega
              have := h4 (decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base)
              omega
            refine ⟨fun hc => Option.noConfusion hc, fun _ => ⟨hMax, hNodes, hMgr⟩⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2Rule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2Rule, hcond] at h

/-- Initial net max handle is bounded by `n = (compileRoot A t).nodes.length`. -/
theorem candW2_initial_maxHandle_le (A : Placement) (t : Term) :
    netMaxVal cellMaxHandle (candW2Initial A t) ≤ (compileRoot A t).nodes.length := by
  rw [netMaxVal_le_iff]
  intro id c hmem
  unfold candW2Initial at hmem
  obtain ⟨⟨j, tag⟩, hj, heq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  have hlt := compileRoot_id_lt_length A t (j, tag) hj
  simp only [cellMaxHandle, recordMaxHandle, candW2InitRecord]
  omega

/-- Single-step max-handle evolution on `LiveMeasuredFire candW2Impl candW2CostModel`:
    silent steps preserve `liveMaxVal cellMaxHandle`, commits increment it by at most `+1`. -/
theorem candW2_step_maxHandle_le {g h : Live candW2Impl} {hc : HardwareCharge}
    (step : LiveMeasuredFire candW2Impl candW2CostModel g hc h) :
    liveMaxVal cellMaxHandle h ≤
      liveMaxVal cellMaxHandle g + (if hc.base.commit.isSome then 1 else 0) := by
  rcases g with ⟨gv, _⟩
  rcases h with ⟨hv, _⟩
  change MeasuredFire candW2Impl.toMachine candW2CostModel gv hc hv at step
  change graphMaxVal cellMaxHandle hv ≤
    graphMaxVal cellMaxHandle gv + (if hc.base.commit.isSome then 1 else 0)
  cases step with
  | @fire raw i j a b patch enabled choice =>
    have ha : cellMaxHandle a ≤ netMaxVal cellMaxHandle raw :=
      le_netMaxVal_of_mem cellMaxHandle enabled.2.1
    have hb : cellMaxHandle b ≤ netMaxVal cellMaxHandle raw :=
      le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
    have hcon := netMaxVal_contract_le (cellSignature CandW2Record CandW2Mgr) cellMaxHandle
      raw patch.rhs i j a b
    have hhs := candW2Rule_handle_and_size a b patch choice
    change netMaxVal cellMaxHandle (contract _ raw i j a b patch.rhs) ≤
      netMaxVal cellMaxHandle raw + (if patch.commit.isSome then 1 else 0)
    cases hcom : patch.commit with
    | none =>
      have hRhs := (hhs.1 hcom).1
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    | some _ =>
      have hRhs := (hhs.2 (by simp [hcom])).1
      simp only [Option.isSome_some, ↓reduceIte]
      omega

/-- **Global Handle-Growth Invariant (`candW2_trace_maxHandle_le`)**:
    Along ANY finite trace from `start candW2Impl A t ct` with `u` commits, every handle
    in the current live graph is bounded by `n + u`! -/
theorem candW2_trace_maxHandle_le {A t} (ct : t.Closed) {pre : List HardwareCharge}
    {g : Live candW2Impl} (path : Trace (LiveMeasuredFire candW2Impl candW2CostModel) pre (start candW2Impl A t ct) g) :
    liveMaxVal cellMaxHandle g ≤
      (compileRoot A t).nodes.length + (pre.filterMap fun e => e.base.commit).length := by
  have hAux : ∀ {s u : Live candW2Impl} {xs : List HardwareCharge},
      Trace (LiveMeasuredFire candW2Impl candW2CostModel) xs s u →
      liveMaxVal cellMaxHandle u ≤
        liveMaxVal cellMaxHandle s + (xs.filterMap fun e => e.base.commit).length := by
    intro s u xs tr
    induction tr with
    | nil => simp
    | @cons s hc m tail u edge _ ih =>
      have h1 := candW2_step_maxHandle_le edge
      cases hcom : hc.base.commit <;> simp [hcom] at h1 ⊢ <;> omega
  have hT := hAux path
  have h0 : liveMaxVal cellMaxHandle (start candW2Impl A t ct) ≤ (compileRoot A t).nodes.length :=
    candW2_initial_maxHandle_le A t
  omega

/-- **4-Component Model W2 Potential (`candW2PotentialComponents`)**:
    - `phiNet    n U g = liveWeight (bipolarCellWeight 4  6)  g * L(n, U)`
    - `phiRope   n U g = liveWeight (bipolarCellWeight 44 66) g * L(n, U)`
    - `phiQuery  n U g = liveWeight (bipolarCellWeight 40 60) g * L(n, U)`
    - `phiMemory n U g = liveWeight (bipolarCellWeight 28 42) g * L(n, U)`
    Exact sum: `29 * liveWeight physCellPhi g * (Nat.log2 (2 + n + U) + 1)`! -/
def candW2PotentialComponents : PotentialComponentsW2 candW2Impl where
  phiNet    n U g := liveWeight (bipolarCellWeight 4  6)  g * (Nat.log2 (2 + n + U) + 1)
  phiRope   n U g := liveWeight (bipolarCellWeight 44 66) g * (Nat.log2 (2 + n + U) + 1)
  phiQuery  n U g := liveWeight (bipolarCellWeight 40 60) g * (Nat.log2 (2 + n + U) + 1)
  phiMemory n U g := liveWeight (bipolarCellWeight 28 42) g * (Nat.log2 (2 + n + U) + 1)

theorem candW2PotentialComponents_total_eq (n U : Nat) (g : Live candW2Impl) :
    candW2PotentialComponents.total n U g =
      29 * liveWeight physCellPhi g * (Nat.log2 (2 + n + U) + 1) := by
  unfold PotentialComponentsW2.total candW2PotentialComponents liveWeight
  dsimp only
  let L := Nat.log2 (2 + n + U) + 1
  change graphWeight (bipolarCellWeight 4 6) g.val * L +
      graphWeight (bipolarCellWeight 44 66) g.val * L +
      graphWeight (bipolarCellWeight 40 60) g.val * L +
      graphWeight (bipolarCellWeight 28 42) g.val * L =
    29 * graphWeight physCellPhi g.val * L
  have hDist :
      graphWeight (bipolarCellWeight 4 6) g.val * L +
      graphWeight (bipolarCellWeight 44 66) g.val * L +
      graphWeight (bipolarCellWeight 40 60) g.val * L +
      graphWeight (bipolarCellWeight 28 42) g.val * L =
      (graphWeight (bipolarCellWeight 4 6) g.val +
       graphWeight (bipolarCellWeight 44 66) g.val +
       graphWeight (bipolarCellWeight 40 60) g.val +
       graphWeight (bipolarCellWeight 28 42) g.val) * L := by
    simp only [Nat.add_mul]
  rw [hDist]
  congr 1
  have h1 := (graphWeight_add (bipolarCellWeight 4 6) (bipolarCellWeight 44 66) g.val).symm
  have h2 := (graphWeight_add (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 44 66 c)
    (bipolarCellWeight 40 60) g.val).symm
  have h3 := (graphWeight_add (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 44 66 c +
    bipolarCellWeight 40 60 c) (bipolarCellWeight 28 42) g.val).symm
  rw [h1, h2, h3]
  have hScale : ∀ q : Graph CandW2Cell,
      graphWeight (fun c => 29 * physCellPhi c) q = 29 * graphWeight physCellPhi q :=
    Quot.ind fun net => by
      rcases net with ⟨ns, ws⟩
      change netWeight (fun c => 29 * physCellPhi c) ⟨ns, ws⟩ = 29 * netWeight physCellPhi ⟨ns, ws⟩
      unfold netWeight
      dsimp only
      induction ns with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨_, c⟩
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  rw [← hScale]
  congr 1
  funext c
  cases c with
  | core _ _ => rfl
  | manager _ m => cases m <;> rfl

/-- **LIVE BRIDGE `B5-W2` (`candW2_ramW2Cert`)**:
    Concrete `RAMPotentialW2.Certificate` for UNBOUNDED-HANDLE `candW2Impl` with:
    - `initBudget n U = 14 * n * (Nat.log2 (2 + n + U) + 1)`
    - `stepRate n U = polylogStepRate 609 1 n U` (`609 * (Nat.log2 (2 + n + U) + 1)`)
    - `widthBound n U = w2WidthBound 14 n U` (`14 * (Nat.log2 (2 + n + U) + 1)`)! -/
def candW2_ramW2Cert :
    RAMPotentialW2.Certificate candW2Impl candW2CostModel
      (fun n U => 14 * n * (Nat.log2 (2 + n + U) + 1))
      (polylogStepRate 609 1)
      (w2WidthBound 14) where
  components := candW2PotentialComponents
  initBudget_mono n u₁ u₂ hle := by
    have hlog := log2_mono (a := 2 + n + u₁) (b := 2 + n + u₂) (by omega)
    exact Nat.mul_le_mul_left (14 * n) (by omega)
  stepRate_mono n _ _ hle := polylogStepRate_mono 609 1 n hle
  widthBound_mono n _ _ hle := w2WidthBound_mono 14 n hle
  initialWork A t ct U := by
    rw [candW2_initial_managerCount, candW2PotentialComponents_total_eq,
      candW2_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    have hMax : netMaxVal cellMaxHandle (candW2Initial A t) ≤ (compileRoot A t).nodes.length + U :=
      Nat.le_trans (candW2_initial_maxHandle_le A t) (Nat.le_add_right _ _)
    have hBits := candW2CostModel_netBits_le hMax
    have hLen : (candW2Initial A t).nodes.length = (compileRoot A t).nodes.length := by
      simp [candW2Initial]
    rw [hLen] at hBits
    have hComm : (compileRoot A t).nodes.length * (14 * (Nat.log2 (2 + ((compileRoot A t).nodes.length + U)) + 1)) =
        14 * (compileRoot A t).nodes.length * (Nat.log2 (2 + (compileRoot A t).nodes.length + U) + 1) := by
      rw [Nat.add_assoc]; ac_rfl
    change 0 + candW2CostModel.netBits (candW2Initial A t) +
        29 * 0 * (Nat.log2 (2 + (compileRoot A t).nodes.length + U) + 1) ≤
      14 * (compileRoot A t).nodes.length * (Nat.log2 (2 + (compileRoot A t).nodes.length + U) + 1)
    omega
  stepWork {A t} ct {U pre g h hc} hpre edge hU := by
    let n := (compileRoot A t).nodes.length
    let L := Nat.log2 (2 + n + U) + 1
    have hLpos : 1 ≤ L := Nat.succ_pos _
    have hMaxG : liveMaxVal cellMaxHandle g ≤ n + (pre.filterMap fun e => e.base.commit).length :=
      candW2_trace_maxHandle_le ct hpre
    have hSharp := candW2_live_sharp_step (liveMeasured_toLiveFire edge)
    rw [candW2PotentialComponents_total_eq, candW2PotentialComponents_total_eq]
    rcases g with ⟨gv, _⟩
    rcases h with ⟨hv, _⟩
    change MeasuredFire candW2Impl.toMachine candW2CostModel gv hc hv at edge
    change graphMaxVal cellMaxHandle gv ≤ n + (pre.filterMap fun e => e.base.commit).length at hMaxG
    change 2 * (if hc.base.commit.isNone then 1 else 0) + graphWeight physCellPhi hv ≤
      graphWeight physCellPhi gv + 16 * (if hc.base.commit.isSome then 1 else 0) at hSharp
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      have haH : cellMaxHandle a ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH : cellMaxHandle b ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have hhs := candW2Rule_handle_and_size a b patch choice
      change netMaxVal cellMaxHandle raw ≤ n + (pre.filterMap fun e => e.base.commit).length at hMaxG
      have hPreLeU : (pre.filterMap fun e => e.base.commit).length ≤ U := by
        have : (pre.filterMap fun e => e.base.commit).length ≤
            ((pre ++ [HardwareCharge.ofRule candW2CostModel a b patch]).filterMap fun e => e.base.commit).length := by
          simp [List.filterMap_append]
        exact Nat.le_trans this hU
      have hAB : max (cellMaxHandle a) (cellMaxHandle b) ≤ n + U := by omega
      have haB : candW2CostModel.cellBits a ≤ 14 * L := by
        have := candW2CostModel_cellBits_le (c := a) (H := n + U) (by omega)
        simpa [L, Nat.add_assoc] using this
      have hbB : candW2CostModel.cellBits b ≤ 14 * L := by
        have := candW2CostModel_cellBits_le (c := b) (H := n + U) (by omega)
        simpa [L, Nat.add_assoc] using this
      have hComp : (HardwareCharge.ofRule candW2CostModel a b patch).computeWork ≤ 29 * L := by
        change 1 + candW2CostModel.cellBits a + candW2CostModel.cellBits b + 0 ≤ 29 * L
        omega
      cases hcom : patch.commit with
      | none =>
        have ⟨hRhsH, hRhsNodes, hRhsMgr⟩ := hhs.1 hcom
        have hRhsBits : candW2CostModel.netBits patch.rhs ≤ 28 * L := by
          have hb1 := candW2CostModel_netBits_le (g := patch.rhs) (H := n + U) (by omega)
          have hb2 : patch.rhs.nodes.length * (14 * (Nat.log2 (2 + (n + U)) + 1)) ≤ 2 * (14 * L) := by
            simpa [L, Nat.add_assoc] using Nat.mul_le_mul_right (14 * (Nat.log2 (2 + (n + U)) + 1)) hRhsNodes
          omega
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_none, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hSharp
        have hPhiDrop : 29 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) * L + 58 * L ≤
            29 * graphWeight physCellPhi (graphOf raw) * L := by
          have hMul := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 29 hSharp)
          calc
            29 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) * L + 58 * L
                = 29 * (2 + graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs))) * L := by
                    simp only [Nat.mul_add, Nat.add_mul]; omega
            _ ≤ 29 * graphWeight physCellPhi (graphOf raw) * L := hMul
        change (HardwareCharge.ofRule candW2CostModel a b patch).computeWork +
            managerCount patch.rhs + candW2CostModel.netBits patch.rhs +
            29 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) * L ≤
          29 * graphWeight physCellPhi (graphOf raw) * L +
            commitCredit (polylogStepRate 609 1 n U) ⟨patch.commit, managerCount patch.rhs⟩
        simp only [commitCredit, hcom, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      | some act =>
        have hPreSuccLeU : (pre.filterMap fun e => e.base.commit).length + 1 ≤ U := by
          simpa [List.filterMap_append, HardwareCharge.ofRule, hcom] using hU
        have ⟨hRhsH, hRhsNodes, hRhsMgr⟩ := hhs.2 (by simp [hcom])
        have hRhsBits : candW2CostModel.netBits patch.rhs ≤ 112 * L := by
          have hb1 := candW2CostModel_netBits_le (g := patch.rhs) (H := n + U) (by omega)
          have hb2 : patch.rhs.nodes.length * (14 * (Nat.log2 (2 + (n + U)) + 1)) ≤ 8 * (14 * L) := by
            simpa [L, Nat.add_assoc] using Nat.mul_le_mul_right (14 * (Nat.log2 (2 + (n + U)) + 1)) hRhsNodes
          omega
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hSharp
        have hPhiGrow : 29 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) * L ≤
            29 * graphWeight physCellPhi (graphOf raw) * L + 464 * L := by
          have hMul := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 29 hSharp)
          calc
            29 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) * L
                ≤ 29 * (graphWeight physCellPhi (graphOf raw) + 16) * L := hMul
            _ = 29 * graphWeight physCellPhi (graphOf raw) * L + 464 * L := by
                  simp only [Nat.mul_add, Nat.add_mul]
        change (HardwareCharge.ofRule candW2CostModel a b patch).computeWork +
            managerCount patch.rhs + candW2CostModel.netBits patch.rhs +
            29 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) * L ≤
          29 * graphWeight physCellPhi (graphOf raw) * L +
            commitCredit (polylogStepRate 609 1 n U) ⟨patch.commit, managerCount patch.rhs⟩
        have hRateEq : commitCredit (polylogStepRate 609 1 n U) ⟨patch.commit, managerCount patch.rhs⟩ = 609 * L := by
          simp [commitCredit, hcom, polylogStepRate, polylogFactor, L]
        rw [hRateEq]
        omega
  initialWidth A t _ := by
    have h := candW2CostModel_maxCellBits_le (candW2_initial_maxHandle_le A t)
    simpa [w2WidthBound, Nat.add_zero] using h
  stepWidth {A t} ct {pre g h hc} hpre edge := by
    let n := (compileRoot A t).nodes.length
    have hMaxG : liveMaxVal cellMaxHandle g ≤ n + (pre.filterMap fun e => e.base.commit).length :=
      candW2_trace_maxHandle_le ct hpre
    rcases g with ⟨gv, _⟩
    rcases h with ⟨hv, _⟩
    change MeasuredFire candW2Impl.toMachine candW2CostModel gv hc hv at edge
    change graphMaxVal cellMaxHandle gv ≤ n + (pre.filterMap fun e => e.base.commit).length at hMaxG
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      change netMaxVal cellMaxHandle raw ≤ n + (pre.filterMap fun e => e.base.commit).length at hMaxG
      have haH : cellMaxHandle a ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH : cellMaxHandle b ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have hhs := candW2Rule_handle_and_size a b patch choice
      let u' := ((pre ++ [HardwareCharge.ofRule candW2CostModel a b patch]).filterMap fun e => e.base.commit).length
      have hUge : (pre.filterMap fun e => e.base.commit).length ≤ u' := by
        simp [u', List.filterMap_append]
      have haB : candW2CostModel.cellBits a ≤ w2WidthBound 14 n u' := by
        have := candW2CostModel_cellBits_le (c := a) (H := n + u') (by omega)
        simpa [w2WidthBound, Nat.add_assoc] using this
      have hbB : candW2CostModel.cellBits b ≤ w2WidthBound 14 n u' := by
        have := candW2CostModel_cellBits_le (c := b) (H := n + u') (by omega)
        simpa [w2WidthBound, Nat.add_assoc] using this
      have hrB : candW2CostModel.maxCellBits patch.rhs ≤ w2WidthBound 14 n u' := by
        cases hcom : patch.commit with
        | none =>
          have hRhs := (hhs.1 hcom).1
          have := candW2CostModel_maxCellBits_le (g := patch.rhs) (H := n + u') (by omega)
          simpa [w2WidthBound, Nat.add_assoc] using this
        | some _ =>
          have hRhs := (hhs.2 (by simp [hcom])).1
          have hSucc : (pre.filterMap fun e => e.base.commit).length + 1 ≤ u' := by
            simp [u', List.filterMap_append, HardwareCharge.ofRule, hcom]
          have := candW2CostModel_maxCellBits_le (g := patch.rhs) (H := n + u') (by omega)
          simpa [w2WidthBound, Nat.add_assoc] using this
      change max (max (candW2CostModel.cellBits a) (candW2CostModel.cellBits b))
          (candW2CostModel.maxCellBits patch.rhs) ≤ w2WidthBound 14 n u'
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨haB, hbB⟩, hrB⟩

/-- Unconditional Model W2 `LogWidthRAM` for unbounded-handle `candW2Impl` (`c_w = 14`). -/
theorem candW2_logWidthRAM : LogWidthRAM candW2Impl candW2CostModel :=
  candW2_ramW2Cert.logWidthRAM

/-- Unconditional Model W2 `PeakWidthBoundW2` at `14 * (Nat.log2 (2 + n + u) + 1)`. -/
theorem candW2_peakWidth_14log : PeakWidthBoundW2 candW2Impl candW2CostModel (w2WidthBound 14) :=
  candW2_ramW2Cert.peakWidthW2

/-- Any `Refinement` of unbounded-handle `candW2Impl` yields LIVE upstream `NearLinearRAM` (`c = 1`)
    AND `PolyRAM` (`k = 2`)! -/
theorem candW2_nearLinearRAM {o : Oracle} {read : Observer CandW2Record CandW2Mgr}
    {obs : ReferenceObservation} (sim : Refinement o candW2Impl read obs) :
    NearLinearRAM o candW2Impl candW2CostModel ∧ PolyRAM o candW2Impl candW2CostModel := by
  have hNL : NearLinearRAM o candW2Impl candW2CostModel :=
    candW2_ramW2Cert.nearLinearRAM sim (fun n u => by
      simp only [polylogFactor, Nat.pow_one]
      have h1 : 14 * n ≤ 609 * (1 + n) := by omega
      exact Nat.mul_le_mul_right _ h1)
  exact ⟨hNL, hNL.toPoly⟩

end W2HardwareAndRAM

end S8S10.Candidate101W2

/-! ============================================================================
    PART 3 — `B3` (`S8S10.Refinement`) Manager-Erasure Advance for `candW2Impl`
    ============================================================================ -/

namespace S8S10.Candidate101W2.RefinementAdvance

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.RAMPotentialW2
open S8S10.W2Helpers
open S8S10.Candidate101W2

/-! ### 3.1 Universal Manager-Bypassing Readback (`followManagers`) for Arbitrary `(R, M)` -/

section ManagerBypassReadback

variable {R M : Type}

private def uniqueOpt : List α → Option α
  | [a] => some a
  | _   => none

private theorem uniqueOpt_single (xs : List α) (a : α) : uniqueOpt xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [uniqueOpt]
  | cons b bs => cases bs <;> simp [uniqueOpt]

private theorem uniqueOpt_perm {xs ys : List α} (h : xs.Perm ys) : uniqueOpt xs = uniqueOpt ys := by
  apply Option.ext
  intro a
  rw [uniqueOpt_single, uniqueOpt_single]
  exact ⟨fun e => (e ▸ h).symm.eq_singleton, fun e => (e ▸ h).eq_singleton⟩

private theorem uniqueOpt_map (f : α → β) (xs : List α) :
    uniqueOpt (xs.map f) = (uniqueOpt xs).map f := by
  cases xs with
  | nil => rfl
  | cons b bs => cases bs <;> rfl

/-- Unique wire mate of an endpoint in a decorated net `Net (Cell R M)`. -/
def cellMate (g : Net (Cell R M)) (sink : Endpoint) : Option Endpoint :=
  uniqueOpt (g.wires.filterMap fun (a, b) =>
    if a = sink then some b else if b = sink then some a else none)

/-- Unique cell label of a node ID in a decorated net `Net (Cell R M)`. -/
def cellLabel (g : Net (Cell R M)) (node : Nat) : Option (Cell R M) :=
  uniqueOpt (g.nodes.filterMap fun (id, c) => if id = node then some c else none)

def coreTagOf : Option (Cell R M) → Option Tag
  | some (.core t _) => some t
  | _                => none

def isManagerOf : Option (Cell R M) → Bool
  | some (.manager _ _) => true
  | _                   => false

/-- Follow a wire across arbitrarily many transparent manager nodes `(port m 0 ↔ port m 1)`
    until reaching a non-manager endpoint (boundary pin or core port). -/
def followManagers (g : Net (Cell R M)) : Nat → Endpoint → Option Endpoint
  | 0, _     => none
  | k + 1, e =>
    match cellMate g e with
    | some (.port m 0) =>
      if isManagerOf (cellLabel g m) then followManagers g k (.port m 1)
      else some (.port m 0)
    | some (.port m 1) =>
      if isManagerOf (cellLabel g m) then followManagers g k (.port m 0)
      else some (.port m 1)
    | res => res

theorem followManagers_mono {g : Net (Cell R M)} {k m : Nat} {e t : Endpoint}
    (h : followManagers g k e = some t) (hle : k ≤ m) :
    followManagers g m e = some t := by
  induction k generalizing m e with
  | zero => cases h
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hlt : k ≤ m := Nat.le_of_succ_le_succ hle
    simp only [followManagers] at h ⊢
    cases hm : cellMate g e with
    | none => simp [hm] at h
    | some ep =>
      simp only [hm] at h ⊢
      cases ep with
      | pin _ => exact h
      | port id slot =>
        cases slot with
        | zero =>
          by_cases hmgr : isManagerOf (cellLabel g id) = true
          · simp only [hmgr, ↓reduceIte] at h ⊢; exact ih h hlt
          · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        | succ s =>
          cases s with
          | zero =>
            by_cases hmgr : isManagerOf (cellLabel g id) = true
            · simp only [hmgr, ↓reduceIte] at h ⊢; exact ih h hlt
            · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
          | succ _ => exact h

theorem followManagers_unique {g : Net (Cell R M)} {k₁ k₂ : Nat} {e t₁ t₂ : Endpoint}
    (h₁ : followManagers g k₁ e = some t₁) (h₂ : followManagers g k₂ e = some t₂) :
    t₁ = t₂ := by
  have a := followManagers_mono h₁ (Nat.le_max_left k₁ k₂)
  have b := followManagers_mono h₂ (Nat.le_max_right k₁ k₂)
  exact Option.some.inj (a.symm.trans b)

private def classifyCore (tag : Option Tag) (n slot : Nat) : Readback.View :=
  match tag, slot with
  | some .lam, 1 => .binder n
  | some .lam, 0 => .abstraction n
  | some .app, 2 => .application (.port n 0) (.port n 1)
  | some .lapp, 0 => .application (.port n 2) (.port n 1)
  | some .dupNeg, 1 | some .dupNeg, 2 => .follow (.port n 0)
  | _, _ => .stuck

def decoratedView (g : Net (Cell R M)) (mFuel : Nat) (sink : Endpoint) : Readback.View :=
  match followManagers g mFuel sink with
  | some (.port n slot) => classifyCore (coreTagOf (cellLabel g n)) n slot
  | _ => .stuck

def decoratedReadAt (g : Net (Cell R M)) (mFuel : Nat) : Nat → List Nat → Endpoint → Option Term
  | 0, _, _ => none
  | k + 1, env, sink =>
    match decoratedView g mFuel sink with
    | .stuck => none
    | .binder n => (env.finIdxOf? n).map fun i => .var i.val
    | .abstraction n => (decoratedReadAt g mFuel k (n :: env) (.port n 2)).map .lam
    | .application fn arg =>
      (decoratedReadAt g mFuel k env fn).bind fun f =>
        (decoratedReadAt g mFuel k env arg).map (.app f)
    | .follow src => decoratedReadAt g mFuel k env src

/-- Manager-bypassing root readback predicate on any `Net (Cell R M)`. -/
def DecoratedReadsRoot (g : Net (Cell R M)) (t : Term) : Prop :=
  ∃ mFuel fuel, decoratedReadAt g mFuel fuel [] (.pin 0) = some t

private theorem rename_ep_inj {f : Nat → Nat} (inj : ∀ {x y}, f x = f y → x = y)
    {x y : Endpoint} (eq : renameEndpoint f x = renameEndpoint f y) : x = y := by
  cases x <;> cases y <;> simp_all [renameEndpoint]
  exact inj eq.1

private theorem cellMate_rename (g : Net (Cell R M)) {f : Nat → Nat}
    (inj : ∀ {x y}, f x = f y → x = y) (e : Endpoint) :
    cellMate (g.renameNodes f) (renameEndpoint f e) = (cellMate g e).map (renameEndpoint f) := by
  simp only [cellMate, Net.renameNodes, ← uniqueOpt_map, List.filterMap_map, List.map_filterMap]
  apply congrArg uniqueOpt
  apply congrArg (fun p => g.wires.filterMap p)
  funext ⟨a, b⟩
  have eqv (x : Endpoint) : renameEndpoint f x = renameEndpoint f e ↔ x = e :=
    ⟨rename_ep_inj inj, congrArg _⟩
  by_cases ha : a = e <;> by_cases hb : b = e <;> simp [eqv, ha, hb]

private theorem cellLabel_rename (g : Net (Cell R M)) {f : Nat → Nat}
    (inj : ∀ {x y}, f x = f y → x = y) (i : Nat) :
    cellLabel (g.renameNodes f) (f i) = cellLabel g i := by
  simp only [cellLabel, Net.renameNodes, List.filterMap_map]
  apply congrArg uniqueOpt
  apply congrArg (fun p => g.nodes.filterMap p)
  funext ⟨j, c⟩
  have eqv : f j = f i ↔ j = i := ⟨inj, congrArg f⟩
  simp [eqv]

private theorem followManagers_transport {g h : Net (Cell R M)} {f : Nat → Nat}
    (hMate : ∀ e, cellMate h (renameEndpoint f e) = (cellMate g e).map (renameEndpoint f))
    (hLbl : ∀ i, cellLabel h (f i) = cellLabel g i) (k : Nat) (e : Endpoint) :
    followManagers h k (renameEndpoint f e) = (followManagers g k e).map (renameEndpoint f) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    simp only [followManagers, hMate]
    cases hm : cellMate g e with
    | none => rfl
    | some ep =>
      cases ep with
      | pin idx => rfl
      | port id slot =>
        cases slot with
        | zero =>
          simp only [Option.map_some, renameEndpoint, hLbl]
          by_cases hmgr : isManagerOf (cellLabel g id) = true
          · simp only [hmgr, ↓reduceIte]
            simpa [renameEndpoint] using ih (.port id 1)
          · simp only [hmgr, Bool.false_eq_true, ↓reduceIte, Option.map_some, renameEndpoint]
        | succ s =>
          cases s with
          | zero =>
            simp only [Option.map_some, renameEndpoint, hLbl]
            by_cases hmgr : isManagerOf (cellLabel g id) = true
            · simp only [hmgr, ↓reduceIte]
              simpa [renameEndpoint] using ih (.port id 0)
            · simp only [hmgr, Bool.false_eq_true, ↓reduceIte, Option.map_some, renameEndpoint]
          | succ _ => rfl

private theorem classifyCore_rename (f : Nat → Nat) (tag : Option Tag) (n slot : Nat) :
    classifyCore tag (f n) slot = (classifyCore tag n slot).rename f := by
  cases tag with
  | none => rfl
  | some t =>
    cases slot with
    | zero => cases t <;> rfl
    | succ s => cases s with
      | zero => cases t <;> rfl
      | succ s => cases s <;> cases t <;> rfl

private theorem decoratedReadAt_transport {g h : Net (Cell R M)} {f : Nat → Nat}
    (inj : ∀ {x y}, f x = f y → x = y)
    (hMate : ∀ e, cellMate h (renameEndpoint f e) = (cellMate g e).map (renameEndpoint f))
    (hLbl : ∀ i, cellLabel h (f i) = cellLabel g i) (mFuel k : Nat) (env : List Nat) (e : Endpoint) :
    decoratedReadAt h mFuel k (env.map f) (renameEndpoint f e) = decoratedReadAt g mFuel k env e := by
  have hView : ∀ ep, decoratedView h mFuel (renameEndpoint f ep) =
      (decoratedView g mFuel ep).rename f := by
    intro ep
    unfold decoratedView
    rw [followManagers_transport hMate hLbl]
    cases followManagers g mFuel ep with
    | none => rfl
    | some p =>
      cases p with
      | pin _ => rfl
      | port n s =>
        simp only [Option.map_some, renameEndpoint, hLbl]
        exact classifyCore_rename f (coreTagOf (cellLabel g n)) n s
  induction k generalizing env e with
  | zero => rfl
  | succ k ih =>
    simp only [decoratedReadAt, hView]
    cases decoratedView g mFuel e with
    | stuck => rfl
    | binder n =>
      have eq := congrArg (Option.map Term.var) (Readback.idx_rename inj env n)
      simpa only [List.idxOf?_eq_map_finIdxOf?_val, Option.map_map, Function.comp_def] using eq
    | abstraction n => exact congrArg (Option.map Term.lam) (ih (n :: env) (.port n 2))
    | application a b => simp only [Readback.View.rename, ih]
    | follow a => exact ih env a

private theorem decoratedReadAt_id_transport {g h : Net (Cell R M)}
    (hMate : ∀ e, cellMate h e = cellMate g e)
    (hLbl : ∀ i, cellLabel h i = cellLabel g i) (mFuel k : Nat) :
    decoratedReadAt h mFuel k [] (.pin 0) = decoratedReadAt g mFuel k [] (.pin 0) := by
  have hid : renameEndpoint id = id := funext fun x => by cases x <;> rfl
  simpa [hid] using decoratedReadAt_transport (f := id) (fun h => h)
    (fun e => by simpa [hid] using hMate e) hLbl mFuel k [] (.pin 0)

/-- `decoratedReadAt` is invariant under `Presentation` (`rename`, `order`, `flip`). -/
theorem decoratedReadAt_presentation {g h : Net (Cell R M)} (p : Presentation g h)
    (mFuel k : Nat) :
    decoratedReadAt g mFuel k [] (.pin 0) = decoratedReadAt h mFuel k [] (.pin 0) := by
  symm
  cases p with
  | rename f inv l _ =>
    have inj {x y} (e : f x = f y) : x = y := by simpa [l] using congrArg inv e
    exact decoratedReadAt_transport inj (cellMate_rename g inj) (cellLabel_rename g inj) mFuel k [] (.pin 0)
  | order nodes wires =>
    exact decoratedReadAt_id_transport
      (fun _ => uniqueOpt_perm (wires.symm.filterMap _))
      (fun _ => uniqueOpt_perm (nodes.symm.filterMap _)) mFuel k
  | flip x y rest eq =>
    apply decoratedReadAt_id_transport (g := g) (h := ⟨g.nodes, (y, x) :: rest⟩) _ (fun _ => rfl) mFuel k
    intro e
    by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [cellMate]

/-- Presentation-invariant manager-bypassing root readback lifted to `Graph (Cell R M)`. -/
def GraphDecoratedReadsRoot (g : Graph (Cell R M)) (t : Term) : Prop :=
  Quot.lift (fun h => DecoratedReadsRoot h t) (fun a b p => by
    apply propext
    simp only [DecoratedReadsRoot, decoratedReadAt_presentation p]) g

/-! ### Exact Correspondence on `EdgeDecoration base raw` -/

private theorem filterMap_pair_swap (sink : Endpoint) (ws : List Wire) :
    (ws.filterMap fun (a, b) =>
      if a = sink then some b else if b = sink then some a else none) =
    (ws.filterMap fun w =>
      if w.1 = sink then some w.2 else if w.2 = sink then some w.1 else none) := rfl

private theorem filterMap_absent_of_not_mem_ends {ws : List Wire} {e : Endpoint}
    (h : e ∉ ws.flatMap fun (u, v) => [u, v]) :
    ws.filterMap (fun (a, b) => if a = e then some b else if b = e then some a else none) = [] := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    rcases w with ⟨a, b⟩
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at h
    rcases h with ⟨⟨ha, hb⟩, htl⟩
    simp [Ne.symm ha, Ne.symm hb, ih htl]

private theorem filterMap_nodes_absent {R M : Type} (xs : List (Nat × Cell R M)) (i : Nat)
    (h : ∀ a, (i, a) ∉ xs) :
    xs.filterMap (fun (id, c) => if id = i then some c else none) = [] := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨id, c⟩
    have hne : id ≠ i := fun eq => h c (eq ▸ List.mem_cons_self)
    simp [hne, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem subdivide_wellFormed_ends_nodup {g : Net (Cell R M)} {x y : Endpoint}
    {pre post : List Wire} {i : Nat} {s : Polarity} {m : M} {rev : Bool}
    (wf : (subdivide g x y pre post i s m rev).WellFormed (cellSignature R M) [.neg]) :
    ((pre ++ [(x, .port i (if rev then 1 else 0)),
              (.port i (if rev then 0 else 1), y)] ++ post).flatMap fun (u, v) => [u, v]).Nodup := by
  unfold Net.WellFormed Net.wellFormedB subdivide at wf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at wf
  cases rev <;> exact wf.1.1.2

private theorem cellLabel_subdivide_self {g : Net (Cell R M)} {x y : Endpoint}
    {pre post : List Wire} {i : Nat} {s : Polarity} {m : M} {rev : Bool}
    (fresh : ∀ a, (i, a) ∉ g.nodes) :
    cellLabel (subdivide g x y pre post i s m rev) i = some (.manager s m) := by
  unfold cellLabel subdivide
  have hNone := filterMap_nodes_absent g.nodes i fresh
  simp [hNone, uniqueOpt]

private theorem cellLabel_subdivide_ne {g : Net (Cell R M)} {x y : Endpoint}
    {pre post : List Wire} {i n : Nat} {s : Polarity} {m : M} {rev : Bool} (hne : n ≠ i) :
    cellLabel (subdivide g x y pre post i s m rev) n = cellLabel g n := by
  unfold cellLabel subdivide
  simp [Ne.symm hne]

private theorem cellMate_subdivide {g : Net (Cell R M)} {x y : Endpoint}
    {pre post : List Wire} (cut : g.wires = pre ++ (x, y) :: post)
    {i : Nat} {s : Polarity} {m : M} {rev : Bool}
    (wf : (subdivide g x y pre post i s m rev).WellFormed (cellSignature R M) [.neg]) :
    let e1 := if rev then 1 else 0
    let e2 := if rev then 0 else 1
    let g' := subdivide g x y pre post i s m rev
    (cellMate g' x = some (.port i e1)) ∧
    (cellMate g' (.port i e2) = some y) ∧
    (cellMate g' y = some (.port i e2)) ∧
    (cellMate g' (.port i e1) = some x) ∧
    (cellMate g x = some y) ∧
    (cellMate g y = some x) ∧
    (∀ e, e ≠ x → e ≠ y → e ≠ .port i 0 → e ≠ .port i 1 → cellMate g' e = cellMate g e) := by
  let e1 := if rev then 1 else 0
  let e2 := if rev then 0 else 1
  have hnd := subdivide_wellFormed_ends_nodup wf
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append] at hnd
  have hdisj := List.nodup_append.mp hnd
  have hmid := List.nodup_append.mp hdisj.1
  have h4 := hmid.2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
  rcases h4 with ⟨⟨hxy1, hxy2, hxy⟩, ⟨hp12, hp1y⟩, hp2y, _⟩
  have hNotPre : ∀ z ∈ [x, .port i e1, .port i e2, y], z ∉ pre.flatMap (fun (u, v) => [u, v]) :=
    fun z hz hmem => hmid.2.2 z hmem z hz rfl
  have hNotPost : ∀ z ∈ [x, .port i e1, .port i e2, y], z ∉ post.flatMap (fun (u, v) => [u, v]) :=
    fun z hz hmem => hdisj.2.2 z (List.mem_append_right _ hz) z hmem rfl
  have hPreEmpty : ∀ z ∈ [x, .port i e1, .port i e2, y],
      pre.filterMap (fun (a, b) => if a = z then some b else if b = z then some a else none) = [] :=
    fun z hz => filterMap_absent_of_not_mem_ends (hNotPre z hz)
  have hPostEmpty : ∀ z ∈ [x, .port i e1, .port i e2, y],
      post.filterMap (fun (a, b) => if a = z then some b else if b = z then some a else none) = [] :=
    fun z hz => filterMap_absent_of_not_mem_ends (hNotPost z hz)
  have hxPre := hPreEmpty x (by simp); have hxPost := hPostEmpty x (by simp)
  have hyPre := hPreEmpty y (by simp); have hyPost := hPostEmpty y (by simp)
  have h1Pre := hPreEmpty (.port i e1) (by simp); have h1Post := hPostEmpty (.port i e1) (by simp)
  have h2Pre := hPreEmpty (.port i e2) (by simp); have h2Post := hPostEmpty (.port i e2) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cellMate subdivide
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy2 hxy ⊢ <;>
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        hxPre, hxPost, ↓reduceIte, Ne.symm hxy2, Ne.symm hxy, List.nil_append, List.append_nil, uniqueOpt]
  · unfold cellMate subdivide
    cases rev <;> simp only [e2, Bool.false_eq_true, ↓reduceIte] at hxy2 hp12 h2Pre h2Post ⊢ <;>
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        h2Pre, h2Post, ↓reduceIte, hxy2, hp12, List.nil_append, List.append_nil, uniqueOpt]
  · unfold cellMate subdivide
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy hp1y hp2y ⊢ <;>
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        hyPre, hyPost, ↓reduceIte, hxy, hp1y, hp2y, List.nil_append, List.append_nil, uniqueOpt]
  · unfold cellMate subdivide
    cases rev <;> simp only [e1, Bool.false_eq_true, ↓reduceIte] at hxy1 hp12 hp1y h1Pre h1Post ⊢ <;>
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        h1Pre, h1Post, ↓reduceIte, hxy1, Ne.symm hp12, Ne.symm hp1y, List.nil_append, List.append_nil, uniqueOpt]
  · unfold cellMate; rw [cut]
    simp only [List.filterMap_append, List.filterMap_cons, hxPre, hxPost, ↓reduceIte,
      List.nil_append, uniqueOpt]
  · unfold cellMate; rw [cut]
    simp only [List.filterMap_append, List.filterMap_cons, hyPre, hyPost, ↓reduceIte, hxy,
      List.nil_append, uniqueOpt]
  · intro e hex hey he0 he1
    have hne1 : .port i e1 ≠ e := by cases rev <;> simp [e1, Ne.symm he0, Ne.symm he1]
    have hne2 : .port i e2 ≠ e := by cases rev <;> simp [e2, Ne.symm he0, Ne.symm he1]
    unfold cellMate subdivide
    rw [cut]
    cases rev <;> simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at hne1 hne2 ⊢ <;>
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        Ne.symm hex, Ne.symm hey, hne1, hne2, ↓reduceIte, List.append_nil]

private theorem edgeDecoration_coreTag_eq {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw) (n : Nat) :
    coreTagOf (cellLabel raw n) = Readback.label base n := by
  induction d with
  | core label =>
    unfold cellLabel Readback.label
    have hEq : (base.nodes.map fun (i, a) => (i, (Cell.core a (label i a) : Cell R M))).filterMap
        (fun (id, c) => if id = n then some c else none) =
        (base.nodes.filterMap fun (id, t) => if id = n then some t else none).map
          (fun t => (Cell.core t (label n t) : Cell R M)) := by
      induction base.nodes with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨i, a⟩
        by_cases h : i = n
        · subst h; simp [ih]
        · simp [h, ih]
    rw [hEq, uniqueOpt_map]
    generalize base.nodes.filterMap (fun (id, t) => if id = n then some t else none) = xs
    cases xs with
    | nil => rfl
    | cons a tl => cases tl <;> rfl
  | @insert g old x y pre post cut i fresh s m rev typed ih =>
    by_cases h : n = i
    · subst h
      rw [cellLabel_subdivide_self fresh]
      have hOldNone : cellLabel g n = none := by
        unfold cellLabel
        rw [filterMap_nodes_absent g.nodes n fresh]; rfl
      rw [← ih, hOldNone]; rfl
    · rw [cellLabel_subdivide_ne h, ih]

private theorem edgeDecoration_followManagers_iff {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw) :
    ∀ e t, (∀ s m, ∀ n k, e = .port n k → (n, .manager s m) ∉ raw.nodes) →
      ((∃ k, followManagers raw k e = some t) ↔ Readback.mate base e = some t) := by
  induction d with
  | core label =>
    intro e t _
    let rawC : Net (Cell R M) :=
      ⟨base.nodes.map (fun (i, a) => (i, Cell.core a (label i a))), base.wires⟩
    have hMate : cellMate rawC e = Readback.mate base e := rfl
    have hNoMgr : ∀ id, isManagerOf (cellLabel rawC id) = false := by
      intro id
      unfold cellLabel
      have hAll : ∀ c ∈ rawC.nodes.filterMap
          (fun (j, c) => if j = id then some c else none),
          ∃ tag r, c = Cell.core tag r := by
        intro c hc
        obtain ⟨⟨j, cell⟩, hj, hif⟩ := List.mem_filterMap.mp hc
        obtain ⟨⟨k, a⟩, _, heq⟩ := List.mem_map.mp hj
        cases heq
        by_cases hji : j = id
        · subst hji; simp only [↓reduceIte, Option.some.injEq] at hif; exact ⟨a, label j a, hif.symm⟩
        · simp [hji] at hif
      generalize hxs : rawC.nodes.filterMap (fun (j, c) => if j = id then some c else none) = xs at hAll ⊢
      cases xs with
      | nil => rfl
      | cons c tl =>
        cases tl with
        | nil =>
          obtain ⟨tag, r, rfl⟩ := hAll c List.mem_cons_self
          rfl
        | cons _ _ => rfl
    change (∃ k, followManagers rawC k e = some t) ↔ Readback.mate base e = some t
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => cases hk
      | succ k =>
        simp only [followManagers, hMate] at hk
        cases hm : Readback.mate base e with
        | none => simp [hm] at hk
        | some ep =>
          simp only [hm] at hk
          cases ep with
          | pin _ => exact hk
          | port id slot =>
            cases slot with
            | zero => simpa [hNoMgr id] using hk
            | succ s => cases s with
              | zero => simpa [hNoMgr id] using hk
              | succ _ => exact hk
    · intro hm
      refine ⟨1, ?_⟩
      simp only [followManagers, hMate, hm]
      cases t with
      | pin _ => rfl
      | port id slot =>
        cases slot with
        | zero => simp [hNoMgr id]
        | succ s => cases s with
          | zero => simp [hNoMgr id]
          | succ _ => rfl
  | @insert g old x y pre post cut i fresh s m rev typed ih =>
    let g' := subdivide g x y pre post i s m rev
    have hM := cellMate_subdivide cut typed
    have hLblSelf : cellLabel g' i = some (.manager s m) := cellLabel_subdivide_self fresh
    have hIsMgrSelf : isManagerOf (cellLabel g' i) = true := by rw [hLblSelf]; rfl
    have hNotIOfOther : ∀ e ep, e ≠ x → e ≠ y → e ≠ .port i 0 → e ≠ .port i 1 →
        cellMate g e = some ep → ep ≠ .port i 0 ∧ ep ≠ .port i 1 := by
      intro e ep hex hey he0 he1 hm
      have hnd := subdivide_wellFormed_ends_nodup typed
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append] at hnd
      have hdisj := List.nodup_append.mp hnd
      have hmid := List.nodup_append.mp hdisj.1
      have h4 := hmid.2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
      have hMemG : ep ∈ (pre ++ post).flatMap (fun (u, v) => [u, v]) := by
        unfold cellMate at hm
        rw [cut, uniqueOpt_single] at hm
        have hIn : ep ∈ (pre ++ (x, y) :: post).filterMap
            (fun (a, b) => if a = e then some b else if b = e then some a else none) := by
          rw [hm]; exact List.mem_cons_self
        obtain ⟨⟨a, b⟩, hab, hcond⟩ := List.mem_filterMap.mp hIn
        have hab' : (a, b) ∈ pre ++ post := by
          rcases List.mem_append.mp hab with hp | hrest
          · exact List.mem_append_left _ hp
          · rcases List.mem_cons.mp hrest with heq | hq
            · cases heq; simp [Ne.symm hex, Ne.symm hey] at hcond
            · exact List.mem_append_right _ hq
        apply List.mem_flatMap.mpr
        refine ⟨(a, b), hab', ?_⟩
        by_cases ha : a = e
        · simp only [ha, ↓reduceIte, Option.some.injEq] at hcond; subst hcond; simp
        · by_cases hb : b = e
          · simp only [ha, hb, ↓reduceIte, Option.some.injEq] at hcond; subst hcond; simp
          · simp [ha, hb] at hcond
      have hNotIn : ∀ z ∈ [x, .port i (if rev then 1 else 0), .port i (if rev then 0 else 1), y],
          z ∉ (pre ++ post).flatMap (fun (u, v) => [u, v]) := by
        intro z hz hmem
        rw [List.flatMap_append] at hmem
        rcases List.mem_append.mp hmem with hpre | hpost
        · exact hmid.2.2 z hpre z hz rfl
        · exact hdisj.2.2 z (List.mem_append_right _ hz) z hpost rfl
      constructor
      · intro h0; subst h0
        cases rev
        · exact hNotIn (.port i 0) (by simp) hMemG
        · exact hNotIn (.port i 0) (by simp) hMemG
      · intro h1; subst h1
        cases rev
        · exact hNotIn (.port i 1) (by simp) hMemG
        · exact hNotIn (.port i 1) (by simp) hMemG
    have hEndNotI : ∀ ep, (ep = x ∨ ep = y) → ep ≠ .port i 0 ∧ ep ≠ .port i 1 := by
      intro ep hep
      have hnd := subdivide_wellFormed_ends_nodup typed
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append] at hnd
      have h4 := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
      rcases h4 with ⟨⟨h1, h2, _⟩, ⟨_, h3⟩, h4', _⟩
      rcases hep with rfl | rfl <;> cases rev
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact ⟨Ne.symm h3, Ne.symm h4'⟩
      · exact ⟨Ne.symm h4', Ne.symm h3⟩
    have hMgrNe : ∀ id, id ≠ i → isManagerOf (cellLabel g' id) = isManagerOf (cellLabel g id) :=
      fun id hne => congrArg isManagerOf (cellLabel_subdivide_ne hne)
    have hStepMatch : ∀ e, e ≠ .port i 0 → e ≠ .port i 1 →
        ∀ k, (e = x ∨ e = y →
              followManagers g' (k + 2) e =
                match cellMate g e with
                | some (.port id 0) =>
                  if isManagerOf (cellLabel g id) then followManagers g' k (.port id 1)
                  else some (.port id 0)
                | some (.port id 1) =>
                  if isManagerOf (cellLabel g id) then followManagers g' k (.port id 0)
                  else some (.port id 1)
                | res => res) ∧
             (e ≠ x ∧ e ≠ y →
              followManagers g' (k + 1) e =
                match cellMate g e with
                | some (.port id 0) =>
                  if isManagerOf (cellLabel g id) then followManagers g' k (.port id 1)
                  else some (.port id 0)
                | some (.port id 1) =>
                  if isManagerOf (cellLabel g id) then followManagers g' k (.port id 0)
                  else some (.port id 1)
                | res => res) := by
      intro e he0 he1 k
      constructor
      · intro hxy
        have hJump : followManagers g' (k + 2) e =
            match cellMate g e with
            | some (.port id 0) =>
              if isManagerOf (cellLabel g' id) then followManagers g' k (.port id 1)
              else some (.port id 0)
            | some (.port id 1) =>
              if isManagerOf (cellLabel g' id) then followManagers g' k (.port id 0)
              else some (.port id 1)
            | res => res := by
          have hM1 : cellMate g' x = some (.port i (if rev then 1 else 0)) := hM.1
          have hM2 : cellMate g' (.port i (if rev then 0 else 1)) = some y := hM.2.1
          have hM3 : cellMate g' y = some (.port i (if rev then 0 else 1)) := hM.2.2.1
          have hM4 : cellMate g' (.port i (if rev then 1 else 0)) = some x := hM.2.2.2.1
          have hM5 : cellMate g x = some y := hM.2.2.2.2.1
          have hM6 : cellMate g y = some x := hM.2.2.2.2.2.1
          rcases hxy with rfl | rfl
          · cases rev
            · simp only [Bool.false_eq_true, ↓reduceIte] at hM1 hM2
              rw [hM5]; simp only [followManagers, hM1, hIsMgrSelf, ↓reduceIte, hM2]
            · simp only [↓reduceIte] at hM1 hM2
              rw [hM5]; simp only [followManagers, hM1, hIsMgrSelf, ↓reduceIte, hM2]
          · cases rev
            · simp only [Bool.false_eq_true, ↓reduceIte] at hM3 hM4
              rw [hM6]; simp only [followManagers, hM3, hIsMgrSelf, ↓reduceIte, hM4]
            · simp only [↓reduceIte] at hM3 hM4
              rw [hM6]; simp only [followManagers, hM3, hIsMgrSelf, ↓reduceIte, hM4]
        rw [hJump]
        have hMateXY : cellMate g e = some y ∨ cellMate g e = some x := by
          rcases hxy with rfl | rfl
          · exact .inl hM.2.2.2.2.1
          · exact .inr hM.2.2.2.2.2.1
        cases hm : cellMate g e with
        | none => rfl
        | some ep =>
          have hepNotI : ep ≠ .port i 0 ∧ ep ≠ .port i 1 := by
            rcases hMateXY with h1 | h2
            · have : ep = y := Option.some.inj (hm.symm.trans h1); exact hEndNotI ep (.inr this)
            · have : ep = x := Option.some.inj (hm.symm.trans h2); exact hEndNotI ep (.inl this)
          cases ep with
          | pin _ => rfl
          | port id slot =>
            cases slot with
            | zero =>
              have hne : id ≠ i := fun eq => hepNotI.1 (eq ▸ rfl)
              simp only [hMgrNe id hne]
            | succ s =>
              cases s with
              | zero =>
                have hne : id ≠ i := fun eq => hepNotI.2 (eq ▸ rfl)
                simp only [hMgrNe id hne]
              | succ _ => rfl
      · rintro ⟨hex, hey⟩
        have hMateEq : cellMate g' e = cellMate g e := hM.2.2.2.2.2.2 e hex hey he0 he1
        simp only [followManagers, hMateEq]
        cases hm : cellMate g e with
        | none => rfl
        | some ep =>
          have hepNotI := hNotIOfOther e ep hex hey he0 he1 hm
          cases ep with
          | pin _ => rfl
          | port id slot =>
            cases slot with
            | zero =>
              have hne : id ≠ i := fun eq => hepNotI.1 (eq ▸ rfl)
              simp only [hMgrNe id hne]
            | succ s =>
              cases s with
              | zero =>
                have hne : id ≠ i := fun eq => hepNotI.2 (eq ▸ rfl)
                simp only [hMgrNe id hne]
              | succ _ => rfl
    have hFwd : ∀ k e t, e ≠ .port i 0 → e ≠ .port i 1 →
        followManagers g k e = some t → ∃ k', followManagers g' k' e = some t := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; cases h
      | succ k ihk =>
        intro e t he0 he1 h
        have hStep := hStepMatch e he0 he1
        simp only [followManagers] at h
        by_cases hxy : e = x ∨ e = y
        · have hNotEp : ∀ ep, cellMate g e = some ep → ep ≠ .port i 0 ∧ ep ≠ .port i 1 := by
            intro ep hm
            rcases hxy with rfl | rfl
            · exact hEndNotI ep (.inr (Option.some.inj (hm.symm.trans hM.2.2.2.2.1)))
            · exact hEndNotI ep (.inl (Option.some.inj (hm.symm.trans hM.2.2.2.2.2.1)))
          cases hm : cellMate g e with
          | none => simp [hm] at h
          | some ep =>
            simp only [hm] at h
            have hne := hNotEp ep hm
            cases ep with
            | pin idx =>
              refine ⟨2, ?_⟩
              rw [(hStep 0).1 hxy, hm]; exact h
            | port id slot =>
              cases slot with
              | zero =>
                by_cases hmgr : isManagerOf (cellLabel g id) = true
                · simp only [hmgr, ↓reduceIte] at h
                  have hidne : id ≠ i := fun eq => hne.1 (eq ▸ rfl)
                  obtain ⟨k', hk'⟩ := ihk (.port id 1) t (by intro eq; cases eq)
                    (by intro eq; cases eq; exact hidne rfl) h
                  refine ⟨k' + 2, ?_⟩
                  rw [(hStep k').1 hxy, hm]; simp only [hmgr, ↓reduceIte]; exact hk'
                · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                  refine ⟨2, ?_⟩
                  rw [(hStep 0).1 hxy, hm]; simp only [hmgr, Bool.false_eq_true, ↓reduceIte]; exact h
              | succ s =>
                cases s with
                | zero =>
                  by_cases hmgr : isManagerOf (cellLabel g id) = true
                  · simp only [hmgr, ↓reduceIte] at h
                    have hidne : id ≠ i := fun eq => hne.2 (eq ▸ rfl)
                    obtain ⟨k', hk'⟩ := ihk (.port id 0) t (by intro eq; cases eq; exact hidne rfl)
                      (by intro eq; cases eq) h
                    refine ⟨k' + 2, ?_⟩
                    rw [(hStep k').1 hxy, hm]; simp only [hmgr, ↓reduceIte]; exact hk'
                  · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                    refine ⟨2, ?_⟩
                    rw [(hStep 0).1 hxy, hm]; simp only [hmgr, Bool.false_eq_true, ↓reduceIte]; exact h
                | succ _ =>
                  refine ⟨2, ?_⟩
                  rw [(hStep 0).1 hxy, hm]; exact h
        · have ⟨hex, hey⟩ : e ≠ x ∧ e ≠ y := not_or.mp hxy
          cases hm : cellMate g e with
          | none => simp [hm] at h
          | some ep =>
            simp only [hm] at h
            have hne := hNotIOfOther e ep hex hey he0 he1 hm
            cases ep with
            | pin idx =>
              refine ⟨1, ?_⟩
              rw [(hStep 0).2 ⟨hex, hey⟩, hm]; exact h
            | port id slot =>
              cases slot with
              | zero =>
                by_cases hmgr : isManagerOf (cellLabel g id) = true
                · simp only [hmgr, ↓reduceIte] at h
                  have hidne : id ≠ i := fun eq => hne.1 (eq ▸ rfl)
                  obtain ⟨k', hk'⟩ := ihk (.port id 1) t (by intro eq; cases eq)
                    (by intro eq; cases eq; exact hidne rfl) h
                  refine ⟨k' + 1, ?_⟩
                  rw [(hStep k').2 ⟨hex, hey⟩, hm]; simp only [hmgr, ↓reduceIte]; exact hk'
                · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                  refine ⟨1, ?_⟩
                  rw [(hStep 0).2 ⟨hex, hey⟩, hm]; simp only [hmgr, Bool.false_eq_true, ↓reduceIte]; exact h
              | succ s =>
                cases s with
                | zero =>
                  by_cases hmgr : isManagerOf (cellLabel g id) = true
                  · simp only [hmgr, ↓reduceIte] at h
                    have hidne : id ≠ i := fun eq => hne.2 (eq ▸ rfl)
                    obtain ⟨k', hk'⟩ := ihk (.port id 0) t (by intro eq; cases eq; exact hidne rfl)
                      (by intro eq; cases eq) h
                    refine ⟨k' + 1, ?_⟩
                    rw [(hStep k').2 ⟨hex, hey⟩, hm]; simp only [hmgr, ↓reduceIte]; exact hk'
                  · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                    refine ⟨1, ?_⟩
                    rw [(hStep 0).2 ⟨hex, hey⟩, hm]; simp only [hmgr, Bool.false_eq_true, ↓reduceIte]; exact h
                | succ _ =>
                  refine ⟨1, ?_⟩
                  rw [(hStep 0).2 ⟨hex, hey⟩, hm]; exact h
    have hBwd : ∀ k e t, e ≠ .port i 0 → e ≠ .port i 1 →
        followManagers g' k e = some t → ∃ k', followManagers g k' e = some t := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro e t he0 he1 h
        by_cases hxy : e = x ∨ e = y
        · have hge2 : 2 ≤ k := by
            cases k with
            | zero => cases h
            | succ k1 =>
              cases k1 with
              | zero =>
                have hM1 : cellMate g' x = some (.port i (if rev then 1 else 0)) := hM.1
                have hM3 : cellMate g' y = some (.port i (if rev then 0 else 1)) := hM.2.2.1
                rcases hxy with rfl | rfl
                · cases rev
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hM1
                    simp [followManagers, hM1, hIsMgrSelf] at h
                  · simp only [↓reduceIte] at hM1
                    simp [followManagers, hM1, hIsMgrSelf] at h
                · cases rev
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hM3
                    simp [followManagers, hM3, hIsMgrSelf] at h
                  · simp only [↓reduceIte] at hM3
                    simp [followManagers, hM3, hIsMgrSelf] at h
              | succ _ => omega
          obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 2 := ⟨k - 2, by omega⟩
          rw [(hStepMatch e he0 he1 k0).1 hxy] at h
          have hNotEp : ∀ ep, cellMate g e = some ep → ep ≠ .port i 0 ∧ ep ≠ .port i 1 := by
            intro ep hm
            rcases hxy with rfl | rfl
            · exact hEndNotI ep (.inr (Option.some.inj (hm.symm.trans hM.2.2.2.2.1)))
            · exact hEndNotI ep (.inl (Option.some.inj (hm.symm.trans hM.2.2.2.2.2.1)))
          cases hm : cellMate g e with
          | none => simp [hm] at h
          | some ep =>
            simp only [hm] at h
            have hne := hNotEp ep hm
            cases ep with
            | pin idx => exact ⟨1, by simpa [followManagers, hm] using h⟩
            | port id slot =>
              cases slot with
              | zero =>
                by_cases hmgr : isManagerOf (cellLabel g id) = true
                · simp only [hmgr, ↓reduceIte] at h
                  have hidne : id ≠ i := fun eq => hne.1 (eq ▸ rfl)
                  obtain ⟨k', hk'⟩ := ihk k0 (by omega) (.port id 1) t
                    (by intro eq; cases eq) (by intro eq; cases eq; exact hidne rfl) h
                  exact ⟨k' + 1, by simp [followManagers, hm, hmgr, hk']⟩
                · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                  exact ⟨1, by simpa [followManagers, hm, hmgr] using h⟩
              | succ s =>
                cases s with
                | zero =>
                  by_cases hmgr : isManagerOf (cellLabel g id) = true
                  · simp only [hmgr, ↓reduceIte] at h
                    have hidne : id ≠ i := fun eq => hne.2 (eq ▸ rfl)
                    obtain ⟨k', hk'⟩ := ihk k0 (by omega) (.port id 0) t
                      (by intro eq; cases eq; exact hidne rfl) (by intro eq; cases eq) h
                    exact ⟨k' + 1, by simp [followManagers, hm, hmgr, hk']⟩
                  · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                    exact ⟨1, by simpa [followManagers, hm, hmgr] using h⟩
                | succ _ => exact ⟨1, by simpa [followManagers, hm] using h⟩
        · have ⟨hex, hey⟩ : e ≠ x ∧ e ≠ y := not_or.mp hxy
          cases k with
          | zero => cases h
          | succ k0 =>
            rw [(hStepMatch e he0 he1 k0).2 ⟨hex, hey⟩] at h
            cases hm : cellMate g e with
            | none => simp [hm] at h
            | some ep =>
              simp only [hm] at h
              have hne := hNotIOfOther e ep hex hey he0 he1 hm
              cases ep with
              | pin idx => exact ⟨1, by simpa [followManagers, hm] using h⟩
              | port id slot =>
                cases slot with
                | zero =>
                  by_cases hmgr : isManagerOf (cellLabel g id) = true
                  · simp only [hmgr, ↓reduceIte] at h
                    have hidne : id ≠ i := fun eq => hne.1 (eq ▸ rfl)
                    obtain ⟨k', hk'⟩ := ihk k0 (by omega) (.port id 1) t
                      (by intro eq; cases eq) (by intro eq; cases eq; exact hidne rfl) h
                    exact ⟨k' + 1, by simp [followManagers, hm, hmgr, hk']⟩
                  · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                    exact ⟨1, by simpa [followManagers, hm, hmgr] using h⟩
                | succ s =>
                  cases s with
                  | zero =>
                    by_cases hmgr : isManagerOf (cellLabel g id) = true
                    · simp only [hmgr, ↓reduceIte] at h
                      have hidne : id ≠ i := fun eq => hne.2 (eq ▸ rfl)
                      obtain ⟨k', hk'⟩ := ihk k0 (by omega) (.port id 0) t
                        (by intro eq; cases eq; exact hidne rfl) (by intro eq; cases eq) h
                      exact ⟨k' + 1, by simp [followManagers, hm, hmgr, hk']⟩
                    · simp only [hmgr, Bool.false_eq_true, ↓reduceIte] at h
                      exact ⟨1, by simpa [followManagers, hm, hmgr] using h⟩
                  | succ _ => exact ⟨1, by simpa [followManagers, hm] using h⟩
    intro e t hNoMgr
    have he0 : e ≠ .port i 0 := fun eq => hNoMgr s m i 0 eq List.mem_cons_self
    have he1 : e ≠ .port i 1 := fun eq => hNoMgr s m i 1 eq List.mem_cons_self
    have hNoMgrG : ∀ s' m' n k, e = .port n k → (n, .manager s' m') ∉ g.nodes :=
      fun s' m' n k eq hmem => hNoMgr s' m' n k eq (List.mem_cons_of_mem _ hmem)
    rw [← ih e t hNoMgrG]
    exact ⟨fun ⟨k, hk⟩ => hBwd k e t he0 he1 hk, fun ⟨k, hk⟩ => hFwd k e t he0 he1 hk⟩

private theorem readbackView_eq_classifyCore (g : Net Tag) (e : Endpoint) :
    Readback.view g e =
      match Readback.mate g e with
      | some (.port n slot) => classifyCore (Readback.label g n) n slot
      | _ => .stuck := by
  unfold Readback.view
  cases Readback.mate g e with
  | none => rfl
  | some ep =>
    cases ep with
    | pin _ => rfl
    | port n slot =>
      cases Readback.label g n with
      | none =>
        cases slot with
        | zero => rfl
        | succ s => cases s <;> rfl
      | some tag =>
        cases tag <;> rcases slot with _ | _ | _ | _ <;> rfl

private theorem edgeDecoration_core_not_manager {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw) {n : Nat} {t : Tag}
    (hLbl : Readback.label base n = some t) :
    ∀ s m, (n, .manager s m) ∉ raw.nodes := by
  induction d with
  | core label =>
    intro s m hmem
    obtain ⟨⟨_, _⟩, _, heq⟩ := List.mem_map.mp hmem
    cases heq
  | @insert g old x y pre post cut i fresh s₀ m₀ rev typed ih =>
    intro s m hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      have hTag := edgeDecoration_coreTag_eq old n
      have hNone : cellLabel g n = none := by
        unfold cellLabel
        rw [filterMap_nodes_absent g.nodes n fresh]; rfl
      rw [hNone] at hTag
      rw [← hTag] at hLbl
      cases hLbl
    · exact ih s m htail

private theorem edgeDecoration_decoratedReadsRoot_iff {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw) (v : Term) :
    DecoratedReadsRoot raw v ↔ ReadsRoot base v := by
  have hChildNoMgr : ∀ n s m, coreTagOf (cellLabel raw n) ≠ none → (n, .manager s m) ∉ raw.nodes := by
    intro n s m hne
    rw [edgeDecoration_coreTag_eq d] at hne
    cases hl : Readback.label base n with
    | none => exact (hne hl).elim
    | some t => exact edgeDecoration_core_not_manager d hl s m
  have hViewMono : ∀ e m₁ m₂ v, m₁ ≤ m₂ → decoratedView raw m₁ e = v → v ≠ .stuck →
      decoratedView raw m₂ e = v := by
    intro e m₁ m₂ v hle hv hne
    unfold decoratedView at hv ⊢
    cases hf : followManagers raw m₁ e with
    | none => simp [hf] at hv; exact (hne hv.symm).elim
    | some ep =>
      rw [followManagers_mono hf hle]
      simpa [hf] using hv
  have hReadAtMono : ∀ m₁ m₂ k env e t, m₁ ≤ m₂ →
      decoratedReadAt raw m₁ k env e = some t → decoratedReadAt raw m₂ k env e = some t := by
    intro m₁ m₂ k
    induction k with
    | zero => intro _ _ _ _ h; cases h
    | succ k ih =>
      intro env e t hle h
      simp only [decoratedReadAt] at h ⊢
      cases hv : decoratedView raw m₁ e with
      | stuck => simp [hv] at h
      | binder n =>
        rw [hViewMono e m₁ m₂ _ hle hv (by intro c; cases c)]
        simpa [hv] using h
      | abstraction n =>
        rw [hViewMono e m₁ m₂ _ hle hv (by intro c; cases c)]
        simp only [hv] at h
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [ih _ _ _ hle hb]
      | application fn arg =>
        rw [hViewMono e m₁ m₂ _ hle hv (by intro c; cases c)]
        simp only [hv] at h
        obtain ⟨f, hf, hrest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hrest
        simp [ih _ _ _ hle hf, ih _ _ _ hle ha]
      | follow src =>
        rw [hViewMono e m₁ m₂ _ hle hv (by intro c; cases c)]
        simp only [hv] at h
        exact ih _ _ _ hle h
  constructor
  · rintro ⟨mFuel, fuel, h⟩
    have hGen : ∀ k env e t,
        (∀ s m n slot, e = .port n slot → (n, .manager s m) ∉ raw.nodes) →
        decoratedReadAt raw mFuel k env e = some t → Readback.readAt base k env e = some t := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; cases h
      | succ k ih =>
        intro env e t hNoMgr h
        simp only [decoratedReadAt] at h
        simp only [Readback.readAt]
        unfold decoratedView at h
        cases hf : followManagers raw mFuel e with
        | none => simp [hf] at h
        | some ep =>
          have hBaseMate : Readback.mate base e = some ep :=
            (edgeDecoration_followManagers_iff d e ep hNoMgr).mp ⟨mFuel, hf⟩
          cases ep with
          | pin _ => simp [hf] at h
          | port n slot =>
            have hViewEq : Readback.view base e = classifyCore (coreTagOf (cellLabel raw n)) n slot := by
              rw [readbackView_eq_classifyCore, hBaseMate, edgeDecoration_coreTag_eq d]
            rw [hViewEq]
            simp only [hf] at h
            have hTagSome : ∀ v, classifyCore (coreTagOf (cellLabel raw n)) n slot = v →
                v ≠ .stuck → coreTagOf (cellLabel raw n) ≠ none := by
              intro v hv hne hnone
              rw [hnone] at hv
              exact hne hv.symm
            cases hc : classifyCore (coreTagOf (cellLabel raw n)) n slot with
            | stuck => simp [hc] at h
            | binder j => simpa [hc] using h
            | abstraction j =>
              dsimp only
              have hne := hTagSome _ hc (by intro c; cases c)
              have hj : j = n := by
                cases hct : coreTagOf (cellLabel raw n) with
                | none => rw [hct] at hc; cases hc
                | some tg =>
                  cases tg <;> rcases slot with _ | _ | _ | _ <;> simp [classifyCore, hct] at hc
                  exact hc.symm
              subst hj
              simp only [hc] at h
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
              have hChild := ih (j :: env) (.port j 2) b (fun s m n' sl eq => by
                cases eq; exact hChildNoMgr j s m hne) hb
              rw [hChild]; rfl
            | application fn arg =>
              dsimp only
              have hne := hTagSome _ hc (by intro c; cases c)
              have hfn : ∀ s m n' sl, fn = .port n' sl → (n', .manager s m) ∉ raw.nodes := by
                intro s m n' sl eq
                have hnid : n' = n := by
                  cases hct : coreTagOf (cellLabel raw n) with
                  | none => exact (hne hct).elim
                  | some tg =>
                    cases tg <;> rcases slot with _ | _ | _ | sl' <;>
                      simp [classifyCore, hct] at hc
                    · rcases hc with ⟨rfl, _⟩; injection eq with h1 _; exact h1.symm
                    · rcases hc with ⟨rfl, _⟩; injection eq with h1 _; exact h1.symm
                rw [hnid]; exact hChildNoMgr n s m hne
              have harg : ∀ s m n' sl, arg = .port n' sl → (n', .manager s m) ∉ raw.nodes := by
                intro s m n' sl eq
                have hnid : n' = n := by
                  cases hct : coreTagOf (cellLabel raw n) with
                  | none => exact (hne hct).elim
                  | some tg =>
                    cases tg <;> rcases slot with _ | _ | _ | sl' <;>
                      simp [classifyCore, hct] at hc
                    · rcases hc with ⟨_, rfl⟩; injection eq with h1 _; exact h1.symm
                    · rcases hc with ⟨_, rfl⟩; injection eq with h1 _; exact h1.symm
                rw [hnid]; exact hChildNoMgr n s m hne
              simp only [hc] at h
              obtain ⟨f, hrf, hrest⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨a, hra, rfl⟩ := Option.map_eq_some_iff.mp hrest
              rw [ih env fn f hfn hrf, ih env arg a harg hra]; rfl
            | follow src =>
              dsimp only
              have hne := hTagSome _ hc (by intro c; cases c)
              have hsrc : ∀ s m n' sl, src = .port n' sl → (n', .manager s m) ∉ raw.nodes := by
                intro s m n' sl eq
                have hnid : n' = n := by
                  cases hct : coreTagOf (cellLabel raw n) with
                  | none => exact (hne hct).elim
                  | some tg =>
                    cases tg <;> rcases slot with _ | _ | _ | sl' <;>
                      simp [classifyCore, hct] at hc
                    · subst hc; injection eq with h1 _; exact h1.symm
                    · subst hc; injection eq with h1 _; exact h1.symm
                rw [hnid]; exact hChildNoMgr n s m hne
              simp only [hc] at h
              exact ih env src t hsrc h
    exact ⟨fuel, hGen fuel [] (.pin 0) v (fun _ _ _ _ eq => by cases eq) h⟩
  · rintro ⟨fuel, h⟩
    have hGen : ∀ k env e t,
        (∀ s m n slot, e = .port n slot → (n, .manager s m) ∉ raw.nodes) →
        Readback.readAt base k env e = some t → ∃ mFuel, decoratedReadAt raw mFuel k env e = some t := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; cases h
      | succ k ih =>
        intro env e t hNoMgr h
        simp only [Readback.readAt, readbackView_eq_classifyCore] at h
        cases hm : Readback.mate base e with
        | none => simp [hm] at h
        | some ep =>
          obtain ⟨m0, hm0⟩ := (edgeDecoration_followManagers_iff d e ep hNoMgr).mpr hm
          cases ep with
          | pin _ => simp [hm] at h
          | port n slot =>
            simp only [hm] at h
            have hViewAt : ∀ mF, m0 ≤ mF →
                decoratedView raw mF e = classifyCore (Readback.label base n) n slot := by
              intro mF hle
              unfold decoratedView
              rw [followManagers_mono hm0 hle]
              dsimp only
              rw [edgeDecoration_coreTag_eq d]
            have hTagSome : ∀ v, classifyCore (Readback.label base n) n slot = v →
                v ≠ .stuck → Readback.label base n ≠ none := by
              intro v hv hne hnone; rw [hnone] at hv; exact hne hv.symm
            cases hc : classifyCore (Readback.label base n) n slot with
            | stuck => simp [hc] at h
            | binder j =>
              refine ⟨m0, ?_⟩
              simp only [decoratedReadAt, hViewAt m0 (Nat.le_refl m0), hc]
              simpa [hc] using h
            | abstraction j =>
              have hne := hTagSome _ hc (by intro c; cases c)
              have hj : j = n := by
                cases hct : Readback.label base n with
                | none => rw [hct] at hc; cases hc
                | some tg =>
                  cases tg <;> rcases slot with _ | _ | _ | _ <;> simp [classifyCore, hct] at hc
                  exact hc.symm
              subst hj
              simp only [hc] at h
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨m1, hm1⟩ := ih (j :: env) (.port j 2) b (fun s m n' sl eq => by
                cases eq; exact hChildNoMgr j s m (by rw [edgeDecoration_coreTag_eq d]; exact hne)) hb
              refine ⟨max m0 m1, ?_⟩
              simp only [decoratedReadAt, hViewAt (max m0 m1) (Nat.le_max_left _ _), hc]
              rw [hReadAtMono m1 (max m0 m1) k (j :: env) (.port j 2) b (Nat.le_max_right _ _) hm1]
              rfl
            | application fn arg =>
              have hne := hTagSome _ hc (by intro c; cases c)
              have hfn : ∀ s m n' sl, fn = .port n' sl → (n', .manager s m) ∉ raw.nodes := by
                intro s m n' sl eq
                have hnid : n' = n := by
                  cases hct : Readback.label base n with
                  | none => exact (hne hct).elim
                  | some tg =>
                    cases tg <;> rcases slot with _ | _ | _ | sl' <;> simp [classifyCore, hct] at hc
                    · rcases hc with ⟨rfl, _⟩; injection eq with h1 _; exact h1.symm
                    · rcases hc with ⟨rfl, _⟩; injection eq with h1 _; exact h1.symm
                rw [hnid]; exact hChildNoMgr n s m (by rw [edgeDecoration_coreTag_eq d]; exact hne)
              have harg : ∀ s m n' sl, arg = .port n' sl → (n', .manager s m) ∉ raw.nodes := by
                intro s m n' sl eq
                have hnid : n' = n := by
                  cases hct : Readback.label base n with
                  | none => exact (hne hct).elim
                  | some tg =>
                    cases tg <;> rcases slot with _ | _ | _ | sl' <;> simp [classifyCore, hct] at hc
                    · rcases hc with ⟨_, rfl⟩; injection eq with h1 _; exact h1.symm
                    · rcases hc with ⟨_, rfl⟩; injection eq with h1 _; exact h1.symm
                rw [hnid]; exact hChildNoMgr n s m (by rw [edgeDecoration_coreTag_eq d]; exact hne)
              simp only [hc] at h
              obtain ⟨f, hrf, hrest⟩ := Option.bind_eq_some_iff.mp h
              obtain ⟨a, hra, rfl⟩ := Option.map_eq_some_iff.mp hrest
              obtain ⟨m1, hm1⟩ := ih env fn f hfn hrf
              obtain ⟨m2, hm2⟩ := ih env arg a harg hra
              let mM := max m0 (max m1 m2)
              refine ⟨mM, ?_⟩
              simp only [decoratedReadAt, hViewAt mM (Nat.le_max_left _ _), hc]
              rw [hReadAtMono m1 mM k env fn f (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hm1,
                  hReadAtMono m2 mM k env arg a (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hm2]
              rfl
            | follow src =>
              have hne := hTagSome _ hc (by intro c; cases c)
              have hsrc : ∀ s m n' sl, src = .port n' sl → (n', .manager s m) ∉ raw.nodes := by
                intro s m n' sl eq
                have hnid : n' = n := by
                  cases hct : Readback.label base n with
                  | none => exact (hne hct).elim
                  | some tg =>
                    cases tg <;> rcases slot with _ | _ | _ | sl' <;> simp [classifyCore, hct] at hc
                    · subst hc; injection eq with h1 _; exact h1.symm
                    · subst hc; injection eq with h1 _; exact h1.symm
                rw [hnid]; exact hChildNoMgr n s m (by rw [edgeDecoration_coreTag_eq d]; exact hne)
              simp only [hc] at h
              obtain ⟨m1, hm1⟩ := ih env src t hsrc h
              refine ⟨max m0 m1, ?_⟩
              simp only [decoratedReadAt, hViewAt (max m0 m1) (Nat.le_max_left _ _), hc]
              exact hReadAtMono m1 (max m0 m1) k env src t (Nat.le_max_right _ _) hm1
    obtain ⟨mFuel, hm⟩ := hGen fuel [] (.pin 0) v (fun _ _ _ _ eq => by cases eq) h
    exact ⟨mFuel, fuel, hm⟩

/-- **Universal Manager-Erasure Observation Theorem (`edgeDecoration_readsDecorated_iff`)**:
    Generalizes upstream `CoreObservation.lean` from `M = Empty` to ARBITRARY manager-carrying
    nets `Cell R M`: whenever `graphOf raw = g` and `EdgeDecoration base raw`, `readsDecorated g v`
    holds IF AND ONLY IF `ReadsRoot base v`! -/
theorem edgeDecoration_readsDecorated_iff {base : Net Tag} {raw : Net (Cell R M)}
    {g : Graph (Cell R M)} (hrep : graphOf raw = g) (d : EdgeDecoration base raw) (v : Term) :
    readsDecorated g v ↔ ReadsRoot base v := by
  constructor
  · rintro ⟨raw', base', hrep', d', hv'⟩
    have hDec' : GraphDecoratedReadsRoot g v := by
      rw [← hrep']
      exact (edgeDecoration_decoratedReadsRoot_iff d' v).mpr hv'
    rw [← hrep] at hDec'
    exact (edgeDecoration_decoratedReadsRoot_iff d v).mp hDec'
  · intro hv
    exact ⟨raw, base, hrep, d, hv⟩

/-! ### 3.2 Active Core Pair Reflection & Chain-Orientation Pigeonhole -/

private theorem cellLabel_of_mem_nodup {g : Net (Cell R M)}
    (nd : (g.nodes.map Prod.fst).Nodup) {i : Nat} {c : Cell R M} (hmem : (i, c) ∈ g.nodes) :
    cellLabel g i = some c := by
  rcases g with ⟨nodes, wires⟩
  unfold cellLabel
  dsimp only at nd hmem ⊢
  suffices h : nodes.filterMap (fun (id, x) => if id = i then some x else none) = [c] by
    rw [h]; rfl
  induction nodes with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨id, x⟩
    obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      have hRestEmpty := filterMap_nodes_absent tl i
        (fun a ha => hNotIn (List.mem_map.mpr ⟨(i, a), ha, rfl⟩))
      simp [hRestEmpty]
    · have hne : id ≠ i := fun eq => hNotIn (eq ▸ List.mem_map.mpr ⟨(i, c), htl, rfl⟩)
      simp [hne, ih hNdTl htl]

private theorem cellMate_of_wire_nodup {g : Net (Cell R M)}
    (nd : (g.wires.flatMap fun (u, v) => [u, v]).Nodup) {u v : Endpoint} (hw : g.HasWire u v) :
    cellMate g u = some v := by
  rcases g with ⟨nodes, wires⟩
  unfold cellMate
  dsimp only [Net.HasWire] at nd hw ⊢
  suffices h : wires.filterMap (fun (a, b) => if a = u then some b else if b = u then some a else none) = [v] by
    rw [h]; rfl
  induction wires with
  | nil => rcases hw with h | h <;> cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at nd
    rcases nd with ⟨⟨hab, haTl⟩, hbTl, hNdTl⟩
    have hHit : (a = u ∧ b = v) ∨ (b = u ∧ a = v) ∨ (u, v) ∈ tl ∨ (v, u) ∈ tl := by
      rcases hw with h1 | h2
      · rcases List.mem_cons.mp h1 with heq | htl
        · cases heq; exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl htl))
      · rcases List.mem_cons.mp h2 with heq | htl
        · cases heq; exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inr htl))
    rcases hHit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | htl | htl
    · have hEmp := filterMap_absent_of_not_mem_ends haTl
      simp [hEmp]
    · have hEmp := filterMap_absent_of_not_mem_ends hbTl
      simp [hab, hEmp]
    · have huMem : u ∈ tl.flatMap (fun (x, y) => [x, y]) :=
        List.mem_flatMap.mpr ⟨(u, v), htl, by simp⟩
      have hau : a ≠ u := fun eq => haTl (eq ▸ huMem)
      have hbu : b ≠ u := fun eq => hbTl (eq ▸ huMem)
      simp [hau, hbu, ih hNdTl (.inl htl)]
    · have huMem : u ∈ tl.flatMap (fun (x, y) => [x, y]) :=
        List.mem_flatMap.mpr ⟨(v, u), htl, by simp⟩
      have hau : a ≠ u := fun eq => haTl (eq ▸ huMem)
      have hbu : b ≠ u := fun eq => hbTl (eq ▸ huMem)
      simp [hau, hbu, ih hNdTl (.inr htl)]

private theorem mem_nodes_of_readback_label {g : Net Tag} {i : Nat} {t : Tag}
    (h : Readback.label g i = some t) : (i, t) ∈ g.nodes := by
  unfold Readback.label at h
  have hmem : t ∈ g.nodes.filterMap (fun (id, tag) => if id = i then some tag else none) := by
    generalize hxs : g.nodes.filterMap (fun (id, tag) => if id = i then some tag else none) = xs at h
    cases xs with
    | nil => cases h
    | cons a tl =>
      cases tl with
      | nil => cases h; exact List.mem_cons_self
      | cons _ _ => cases h
  obtain ⟨⟨id, tag⟩, hIn, hcond⟩ := List.mem_filterMap.mp hmem
  by_cases heq : id = i
  · subst heq; simp at hcond; subst hcond; exact hIn
  · simp [heq] at hcond

private theorem hasWire_of_readback_mate {g : Net Tag} {u v : Endpoint}
    (h : Readback.mate g u = some v) : g.HasWire u v := by
  unfold Readback.mate at h
  have hmem : v ∈ g.wires.filterMap (fun (a, b) => if a = u then some b else if b = u then some a else none) := by
    generalize hxs : g.wires.filterMap (fun (a, b) => if a = u then some b else if b = u then some a else none) = xs at h
    cases xs with
    | nil => cases h
    | cons a tl =>
      cases tl with
      | nil => cases h; exact List.mem_cons_self
      | cons _ _ => cases h
  obtain ⟨⟨a, b⟩, hIn, hcond⟩ := List.mem_filterMap.mp hmem
  by_cases ha : a = u
  · subst ha; simp at hcond; subst hcond; exact .inl hIn
  · by_cases hb : b = u
    · subst hb; simp [ha] at hcond; subst hcond; exact .inr hIn
    · simp [ha, hb] at hcond

/-- **Active Core Pair Reflection (`edgeDecoration_active_core_reflects`)**:
    Any core-core active pair in a well-formed `EdgeDecoration base raw` reflects directly to
    an active pair `(i, j, tagA, tagB)` in the underlying native net `base`! -/
theorem edgeDecoration_active_core_reflects_nodup {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw)
    (hNdNodes : (raw.nodes.map Prod.fst).Nodup)
    (hNdEnds : (raw.wires.flatMap fun (u, v) => [u, v]).Nodup)
    {i j : Nat} {tagA tagB : Tag} {rA rB : R}
    (act : ActiveAt (cellSignature R M) raw i j (.core tagA rA) (.core tagB rB)) :
    ActiveAt nativeSignature base i j tagA tagB := by
  have hLblI := cellLabel_of_mem_nodup hNdNodes act.2.1
  have hLblJ := cellLabel_of_mem_nodup hNdNodes act.2.2.1
  have hBaseLblI : Readback.label base i = some tagA := by
    rw [← edgeDecoration_coreTag_eq d, hLblI]; rfl
  have hBaseLblJ : Readback.label base j = some tagB := by
    rw [← edgeDecoration_coreTag_eq d, hLblJ]; rfl
  have hMemI := mem_nodes_of_readback_label hBaseLblI
  have hMemJ := mem_nodes_of_readback_label hBaseLblJ
  have hMateI := cellMate_of_wire_nodup hNdEnds act.2.2.2.2.2
  have hFollow1 : followManagers raw 1 (.port i 0) = some (.port j 0) := by
    simp [followManagers, hMateI, hLblJ, isManagerOf]
  have hNoMgrI : ∀ s m n k, Endpoint.port i 0 = .port n k → (n, .manager s m) ∉ raw.nodes := by
    intro s m n k eq hmem
    cases eq
    have hBad := cellLabel_of_mem_nodup hNdNodes hmem
    rw [hLblI] at hBad; cases hBad
  have hBaseMate := (edgeDecoration_followManagers_iff d (.port i 0) (.port j 0) hNoMgrI).mp ⟨1, hFollow1⟩
  have hBaseWire := hasWire_of_readback_mate hBaseMate
  exact ⟨act.1, hMemI, hMemJ, act.2.2.2.1, act.2.2.2.2.1, hBaseWire⟩

theorem edgeDecoration_active_core_reflects {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw)
    (wf : raw.WellFormed (cellSignature R M) [.neg])
    {i j : Nat} {tagA tagB : Tag} {rA rB : R}
    (act : ActiveAt (cellSignature R M) raw i j (.core tagA rA) (.core tagB rB)) :
    ActiveAt nativeSignature base i j tagA tagB := by
  unfold Net.WellFormed Net.wellFormedB at wf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at wf
  exact edgeDecoration_active_core_reflects_nodup d wf.1.1.1 wf.1.1.2 act

private theorem nodup_ends_presentation {α : Type} {g h : Net α} (p : Presentation g h) :
    (g.wires.flatMap fun (u, v) => [u, v]).Nodup ↔ (h.wires.flatMap fun (u, v) => [u, v]).Nodup := by
  cases p with
  | rename f inv hl _ =>
    have hf : Function.Injective (renameEndpoint f) := by
      intro x y hxy
      have hinj : ∀ {a b}, f a = f b → a = b := fun e => by simpa [hl] using congrArg inv e
      cases x <;> cases y <;> simp_all [renameEndpoint]
      exact hinj hxy.1
    have hMap : ((g.renameNodes f).wires.flatMap fun (u, v) => [u, v]) =
        (g.wires.flatMap fun (u, v) => [u, v]).map (renameEndpoint f) := by
      unfold Net.renameNodes
      induction g.wires with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨u, v⟩; simp [ih]
    rw [hMap]
    have hNodupMap : ∀ (xs : List Endpoint), (xs.map (renameEndpoint f)).Nodup ↔ xs.Nodup := by
      intro xs
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.nodup_cons, ih]
        constructor
        · rintro ⟨hnot, hnd⟩; exact ⟨fun hm => hnot (List.mem_map_of_mem hm), hnd⟩
        · rintro ⟨hnot, hnd⟩
          refine ⟨fun hm => ?_, hnd⟩
          obtain ⟨z, hz, hfz⟩ := List.mem_map.mp hm
          exact hnot (hf hfz ▸ hz)
    exact (hNodupMap _).symm
  | order _ ws =>
    have hPerm : ∀ {xs ys : List Wire}, xs.Perm ys →
        (xs.flatMap fun (u, v) => [u, v]).Perm (ys.flatMap fun (u, v) => [u, v]) := by
      intro xs ys hp
      induction hp with
      | nil => exact .nil
      | cons a _ ih => exact ih.append_left _
      | swap a b tl =>
        simp only [List.flatMap_cons]
        have hComm : ([b.1, b.2] ++ ([a.1, a.2] ++ tl.flatMap (fun (u, v) => [u, v]))).Perm
            ([a.1, a.2] ++ ([b.1, b.2] ++ tl.flatMap (fun (u, v) => [u, v]))) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right _
        exact hComm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hPerm ws).nodup_iff
  | flip x y rest hw =>
    rw [hw]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    exact (List.Perm.swap y x _).nodup_iff

def graphEndsNodup {α : Type} : Graph α → Prop :=
  Quot.lift (fun g => (g.wires.flatMap fun (u, v) => [u, v]).Nodup)
    fun _ _ p => propext (nodup_ends_presentation p)

end ManagerBypassReadback

/-- **Chain-Orientation Pigeonhole Lemma (`manager_chain_has_active_pair`)**:
    Any non-empty chain of managers sitting on an edge between a `.pos` principal port (left)
    and a `.neg` principal port (right) ALWAYS contains an immediately active silent pair:
    either `Core_pos >< M_0-`, `M_last+ >< Core_neg`, or an adjacent crossing `M_t+ >< M_{t+1}-`! -/
theorem manager_chain_has_active_pair : ∀ (ms : List Polarity), ms ≠ [] →
    ms.head? = some .neg ∨
    ms.getLast? = some .pos ∨
    ∃ (pre post : List Polarity), ms = pre ++ [.pos, .neg] ++ post
  | [], h => (h rfl).elim
  | [.neg], _ => .inl rfl
  | [.pos], _ => .inr (.inl rfl)
  | .neg :: _ :: _, _ => .inl rfl
  | .pos :: .neg :: rest, _ => .inr (.inr ⟨[], rest, rfl⟩)
  | .pos :: .pos :: rest, _ => by
    rcases manager_chain_has_active_pair (.pos :: rest) (by simp) with hhead | hlast | ⟨pre, post, heq⟩
    · simp at hhead
    · refine .inr (.inl ?_)
      simpa using hlast
    · refine .inr (.inr ⟨.pos :: pre, post, ?_⟩)
      simp [heq]

/-! ### 3.3 Unconditional Non-Fan Commit Agreement & `B3` Refinement Builder for `candW2Impl` -/

/-- For ALL 24 non-`(dupPos, dupNeg)` core pairs, `candW2Rule` matches the reference oracle's
    `actionOf` and `nativeRhs (o r i j)` UNCONDITIONALLY (zero oracle faithfulness needed!). -/
theorem candW2Rule_nonFan_exact (o : Oracle) (r : RefState) (i j : Nat)
    (tagA tagB : Tag) (ha : tagA.principal = .pos) (hb : tagB.principal = .neg)
    (hNonFan : ¬ (tagA = .dupPos ∧ tagB = .dupNeg)) (rA rB : CandW2Record) :
    ∃ base,
      nativeRhs (o r i j) tagA tagB = some base ∧
      candW2Rule (.core tagA rA) (.core tagB rB) =
        some ⟨decorateCommitRhs tagA tagB (o r i j) rA rB base,
              some (actionOf tagA tagB (o r i j))⟩ := by
  have hTot := nativeRhs_total tagA tagB ha hb (o r i j)
  cases hnat : nativeRhs (o r i j) tagA tagB with
  | none => simp [hnat] at hTot
  | some base =>
    have hIrr := oracle_irrelevant_off_fans tagA tagB hNonFan
    have hNatEq : nativeRhs (candW2PairingBit rA rB) tagA tagB = some base := by
      cases h1 : candW2PairingBit rA rB <;> cases h2 : o r i j <;> simp_all
    have hActEq : actionOf tagA tagB (candW2PairingBit rA rB) = actionOf tagA tagB (o r i j) := by
      unfold actionOf
      have hbf : (tagA == .dupPos && tagB == .dupNeg) = false := by
        cases tagA <;> cases tagB <;> first | rfl | exact False.elim (hNonFan ⟨rfl, rfl⟩)
      simp [hbf]
    have hDecEq : decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base =
        decorateCommitRhs tagA tagB (o r i j) rA rB base := by
      unfold decorateCommitRhs
      cases tagA <;> cases tagB <;> first | rfl | exact False.elim (hNonFan ⟨rfl, rfl⟩)
    have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
    refine ⟨base, rfl, ?_⟩
    unfold candW2Rule
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hNatEq, hActEq, hDecEq]

/-- Concrete manager-erasure coupling relation `CandW2Related` for Bridge `B3`. -/
def CandW2Related (r : RefState) (g : Live candW2Impl) : Prop :=
  ∃ base raw, graphOf base = graphOf r.net ∧ graphOf raw = g.val ∧ EdgeDecoration base raw

/-- Concrete commit-site correspondence `CandW2Corresponds` for Bridge `B3`. -/
def CandW2Corresponds (r : RefState) (g : Live candW2Impl) (c : Charge)
    (h : Live candW2Impl) (e : Frame) : Prop :=
  e.before = r.net ∧ c.commit = some e.action ∧
    CandW2Related r g ∧ ∃ s, RefFire (fun _ _ _ => e.action.pairing.getD false) r e s ∧ CandW2Related s h

/-- **Field 6 (`initial`) UNCONDITIONALLY `[机证]`** for `candW2Impl`! -/
theorem candW2_initial_related (A : Placement) (t : Term) (ht : t.Closed) :
    CandW2Related (refInit A t) (start candW2Impl A t ht) :=
  ⟨compileRoot A t, candW2Initial A t, rfl, rfl, .core candW2InitRecord⟩

/-- **Field 10 (`observe`) UNCONDITIONALLY `[机证]`** for `candW2Impl` (`readsDecorated ↔ bareReferenceObservation`)! -/
theorem candW2_observe {r : RefState} {g : Live candW2Impl} (rel : CandW2Related r g)
    (v : Term) :
    readsDecorated g.val v ↔ bareReferenceObservation.denotes r v := by
  obtain ⟨base, raw, hbase, hraw, hdec⟩ := rel
  rw [edgeDecoration_readsDecorated_iff hraw hdec v]
  have hGraph : GraphReadsRoot (graphOf base) v ↔ GraphReadsRoot (graphOf r.net) v := by
    rw [hbase]
  exact hGraph

private theorem noActivePair_presentation {g h : Net Tag} (p : Presentation g h) :
    NoActivePair nativeSignature g → NoActivePair nativeSignature h := by
  intro hNo i j a b act
  cases p with
  | rename f inv hl hr =>
    have hInv : ∀ x, inv (f x) = x := hl
    have hF : ∀ x, f (inv x) = x := hr
    have hne : inv i ≠ inv j := fun eq => act.1 (by have := congrArg f eq; simpa [hF] using this)
    have hMemI : (inv i, a) ∈ g.nodes := by
      obtain ⟨⟨k, t⟩, hk, heq⟩ := List.mem_map.mp act.2.1
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simpa [hInv] using hk
    have hMemJ : (inv j, b) ∈ g.nodes := by
      obtain ⟨⟨k, t⟩, hk, heq⟩ := List.mem_map.mp act.2.2.1
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simpa [hInv] using hk
    have hWire : g.HasWire (.port (inv i) 0) (.port (inv j) 0) := by
      have extract : ∀ {u v : Endpoint}, (u, v) ∈ (g.renameNodes f).wires →
          ∃ u0 v0, (u0, v0) ∈ g.wires ∧ renameEndpoint f u0 = u ∧ renameEndpoint f v0 = v := by
        intro u v hm
        obtain ⟨⟨u0, v0⟩, h0, heq⟩ := List.mem_map.mp hm
        cases heq; exact ⟨u0, v0, h0, rfl, rfl⟩
      have invEp : ∀ {e : Endpoint} {n : Nat}, renameEndpoint f e = .port n 0 → e = .port (inv n) 0 := by
        intro e n heq
        cases e with
        | pin _ => cases heq
        | port k s =>
          simp only [renameEndpoint, Endpoint.port.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          simp [hInv]
      rcases act.2.2.2.2.2 with h1 | h2
      · obtain ⟨u0, v0, h0, hu, hv⟩ := extract h1
        rw [invEp hu, invEp hv] at h0; exact .inl h0
      · obtain ⟨u0, v0, h0, hu, hv⟩ := extract h2
        rw [invEp hu, invEp hv] at h0; exact .inr h0
    exact hNo (inv i) (inv j) a b ⟨hne, hMemI, hMemJ, act.2.2.2.1, act.2.2.2.2.1, hWire⟩
  | order ns ws =>
    exact hNo i j a b ⟨act.1, ns.mem_iff.mpr act.2.1, ns.mem_iff.mpr act.2.2.1,
      act.2.2.2.1, act.2.2.2.2.1, act.2.2.2.2.2.elim (fun h1 => .inl (ws.mem_iff.mpr h1))
        (fun h2 => .inr (ws.mem_iff.mpr h2))⟩
  | flip x y rest hw =>
    refine hNo i j a b ⟨act.1, act.2.1, act.2.2.1, act.2.2.2.1, act.2.2.2.2.1, ?_⟩
    have hFlipWire : ∀ u v, (u, v) ∈ (y, x) :: rest → g.HasWire u v := by
      intro u v hm
      rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact .inr (hw ▸ List.mem_cons_self)
      · exact .inl (hw ▸ List.mem_cons_of_mem _ htl)
    rcases act.2.2.2.2.2 with h1 | h2
    · exact hFlipWire _ _ h1
    · exact (hFlipWire _ _ h2).symm

private theorem noActivePair_of_graphEq {g h : Net Tag} (heq : graphOf g = graphOf h) :
    NoActivePair nativeSignature g → NoActivePair nativeSignature h := by
  let P : Graph Tag → Prop :=
    Quot.lift (NoActivePair nativeSignature) (fun a b p =>
      propext ⟨noActivePair_presentation p,
               noActivePair_presentation (RepresentativeLift.presentation_back p)⟩)
  intro hg
  have h1 : P (graphOf g) := hg
  rw [heq] at h1
  exact h1

/-- **THE SINGLE SCALAR ORACLE FAITHFULNESS OBLIGATION (`CandW2FanOracleFaithful`)**:
    Isolates the exact `dupPos >< dupNeg` Pure-$F^+$ pairing equation! -/
def CandW2FanOracleFaithful (o : Oracle) : Prop :=
  ∀ {r : RefState} {base : Net Tag} {raw : Net CandW2Cell} {i j : Nat} {rA rB : CandW2Record},
    graphOf base = graphOf r.net →
    EdgeDecoration base raw →
    ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j (.core .dupPos rA) (.core .dupNeg rB) →
    candW2PairingBit rA rB = o r i j

/-- **Minimal Structural Manager-Erasure Transport Contract (`CandW2ErasureTransport`)**:
    Isolates the remaining `contract`-vs-`EdgeDecoration` structural transport obligations
    (completely independent of `o` on all silent rules and all 24 non-fan commit rules!). -/
structure CandW2ErasureTransport (o : Oracle) : Prop where
  silentPreserves : ∀ {r : RefState} {g h : Live candW2Impl} {c : Charge},
    CandW2Related r g → LiveFire candW2Impl g c h → c.commit = none → CandW2Related r h
  commitSimulates : CandW2FanOracleFaithful o →
    ∀ {r : RefState} {g h : Live candW2Impl} {c : Charge},
      CandW2Related r g → LiveFire candW2Impl g c h → c.commit.isSome = true →
      ∃ e s, c.commit = some e.action ∧ CandW2Corresponds r g c h e ∧ RefFire o r e s ∧ CandW2Related s h
  replayStep : CandW2FanOracleFaithful o →
    ∀ {r e s} {g : Live candW2Impl},
      CandW2Related r g → RefFire o r e s →
      ∃ cs m c h, Trace (LiveFire candW2Impl) cs g m ∧ cs.filterMap Charge.commit = [] ∧
        CandW2Related r m ∧ LiveFire candW2Impl m c h ∧ c.commit = some e.action ∧
        CandW2Corresponds r m c h e ∧ CandW2Related s h

/-- **Field 8 (`finish`) UNCONDITIONALLY `[机证]`** from `B2` (`candW2_prefixCert` / sharp drop ≥ 2) +
    `edgeDecoration_active_core_reflects` + `silentPreserves` (ZERO oracle faithfulness needed!) -/
theorem candW2_finish {o : Oracle}
    (hSilent : ∀ {r : RefState} {g h : Live candW2Impl} {c : Charge},
      CandW2Related r g → LiveFire candW2Impl g c h → c.commit = none → CandW2Related r h)
    {r : RefState} {g : Live candW2Impl}
    (rel : CandW2Related r g) (stop : Terminal (RefStep o) r) :
    ∃ cs h, Trace (LiveFire candW2Impl) cs g h ∧ cs.filterMap Charge.commit = [] ∧
      CandW2Related r h ∧ Terminal (RunStep candW2Impl) h := by
  have hNoPairR : NoActivePair nativeSignature r.net := (ref_terminal_iff o r).mp stop
  suffices hInd : ∀ k (g : Live candW2Impl), liveWeight physCellPhi g ≤ k → CandW2Related r g →
      ∃ cs h, Trace (LiveFire candW2Impl) cs g h ∧ cs.filterMap Charge.commit = [] ∧
        CandW2Related r h ∧ Terminal (RunStep candW2Impl) h from
    hInd (liveWeight physCellPhi g) g (Nat.le_refl _) rel
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro g hPhi hRel
    by_cases hHasSilent : ∃ c g', LiveFire candW2Impl g c g' ∧ c.commit = none
    · obtain ⟨c, g', hStep, hNone⟩ := hHasSilent
      have hSharp := candW2_live_sharp_step hStep
      simp only [hNone, Option.isNone_none, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hSharp
      have hLt : liveWeight physCellPhi g' < k := by omega
      have hRel' := hSilent hRel hStep hNone
      obtain ⟨cs, h, hTr, hSil, hRelH, hTerm⟩ := ih (liveWeight physCellPhi g') hLt g' (Nat.le_refl _) hRel'
      exact ⟨c :: cs, h, .cons hStep hTr, by simp [hNone, hSil], hRelH, hTerm⟩
    · refine ⟨[], g, .nil, rfl, hRel, ?_⟩
      -- No silent step AND no commit step (by `edgeDecoration_active_core_reflects` + `hNoPairR`)!
      intro g' ⟨c, hStep⟩
      cases hcom : c.commit with
      | none => exact hHasSilent ⟨c, g', hStep, hcom⟩
      | some act =>
        obtain ⟨base, raw, hbase, hraw, hdec⟩ := hRel
        obtain ⟨rawW, hrawW, hwfW⟩ := g.has_wellFormed
        have hNdNodesRaw : (raw.nodes.map Prod.fst).Nodup := by
          have h1 : graphNodesNodup g.val := live_nodesNodup g
          rw [← hraw] at h1; exact h1
        have hNdEndsRaw : (raw.wires.flatMap fun (u, v) => [u, v]).Nodup := by
          unfold Net.WellFormed Net.wellFormedB at hwfW
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfW
          have h1 : graphEndsNodup (graphOf rawW) := hwfW.1.1.2
          rw [hrawW, ← hraw] at h1; exact h1
        have hCorePair : ∃ raw' i j tagA rA tagB rB, graphOf raw' = g.val ∧
            ActiveAt (cellSignature CandW2Record CandW2Mgr) raw' i j (.core tagA rA) (.core tagB rB) := by
          rcases g with ⟨gv, _⟩
          rcases g' with ⟨gv', _⟩
          change Fire candW2Impl.toMachine gv c gv' at hStep
          cases hStep with
          | @fire rawF i j a b patch enabled choice =>
            cases a with
            | manager sA mA =>
              cases sA with
              | neg => simp [candW2Impl, candW2Rule] at choice
              | pos =>
                cases b with
                | manager sB mB =>
                  cases sB with
                  | pos => simp [candW2Impl, candW2Rule] at choice
                  | neg => simp [candW2Impl, candW2Rule] at choice; subst choice; simp at hcom
                | core tagB rB =>
                  simp only [candW2Impl, candW2Rule] at choice
                  split at choice
                  · cases choice
                  · cases choice; simp at hcom
            | core tagA rA =>
              cases b with
              | manager sB mB =>
                cases sB with
                | pos => simp [candW2Impl, candW2Rule] at choice
                | neg =>
                  simp only [candW2Impl, candW2Rule] at choice
                  split at choice
                  · cases choice
                  · cases choice; simp at hcom
              | core tagB rB =>
                exact ⟨rawF, i, j, tagA, rA, tagB, rB, rfl, enabled⟩
        obtain ⟨raw', i, j, tagA, rA, tagB, rB, hrep', hact'⟩ := hCorePair
        have hNoCorePairRaw : ∀ i j tagA rA tagB rB,
            ¬ ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB) := by
          intro i0 j0 tA0 rA0 tB0 rB0 hact0
          have hActBase := edgeDecoration_active_core_reflects_nodup hdec hNdNodesRaw hNdEndsRaw hact0
          have hNoBase := noActivePair_of_graphEq hbase.symm hNoPairR
          exact hNoBase i0 j0 tA0 tB0 hActBase
        have hPresCore : ∀ {n1 n2 : Net CandW2Cell}, Presentation n1 n2 →
            (∃ i j tA rA tB rB, ActiveAt (cellSignature CandW2Record CandW2Mgr) n1 i j (.core tA rA) (.core tB rB)) →
            (∃ i j tA rA tB rB, ActiveAt (cellSignature CandW2Record CandW2Mgr) n2 i j (.core tA rA) (.core tB rB)) := by
          intro n1 n2 p ⟨i0, j0, tA0, rA0, tB0, rB0, ha0⟩
          cases p with
          | rename f inv hl hr =>
            have hne : f i0 ≠ f j0 := fun eq => ha0.1 (by have := congrArg inv eq; simpa [hl] using this)
            have hMemI : (f i0, Cell.core tA0 rA0) ∈ (n1.renameNodes f).nodes :=
              List.mem_map.mpr ⟨(i0, .core tA0 rA0), ha0.2.1, rfl⟩
            have hMemJ : (f j0, Cell.core tB0 rB0) ∈ (n1.renameNodes f).nodes :=
              List.mem_map.mpr ⟨(j0, .core tB0 rB0), ha0.2.2.1, rfl⟩
            have hW : (n1.renameNodes f).HasWire (.port (f i0) 0) (.port (f j0) 0) :=
              ha0.2.2.2.2.2.elim
                (fun h1 => .inl (List.mem_map.mpr ⟨(.port i0 0, .port j0 0), h1, rfl⟩))
                (fun h2 => .inr (List.mem_map.mpr ⟨(.port j0 0, .port i0 0), h2, rfl⟩))
            exact ⟨f i0, f j0, tA0, rA0, tB0, rB0, hne, hMemI, hMemJ, ha0.2.2.2.1, ha0.2.2.2.2.1, hW⟩
          | order ns ws =>
            exact ⟨i0, j0, tA0, rA0, tB0, rB0, ha0.1, ns.mem_iff.mp ha0.2.1, ns.mem_iff.mp ha0.2.2.1,
              ha0.2.2.2.1, ha0.2.2.2.2.1,
              ha0.2.2.2.2.2.elim (fun h1 => .inl (ws.mem_iff.mp h1)) (fun h2 => .inr (ws.mem_iff.mp h2))⟩
          | flip x y rest hw =>
            refine ⟨i0, j0, tA0, rA0, tB0, rB0, ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2.1, ha0.2.2.2.2.1, ?_⟩
            have hW : ∀ u v, (u, v) ∈ n1.wires → (Net.mk n1.nodes ((y, x) :: rest)).HasWire u v := by
              intro u v hm
              rw [hw] at hm
              rcases List.mem_cons.mp hm with heq | htl
              · cases heq; exact .inr List.mem_cons_self
              · exact .inl (List.mem_cons_of_mem _ htl)
            exact ha0.2.2.2.2.2.elim (hW _ _) (fun h2 => (hW _ _ h2).symm)
        let HasCore : Graph CandW2Cell → Prop :=
          Quot.lift (fun net => ∃ i j tA rA tB rB,
            ActiveAt (cellSignature CandW2Record CandW2Mgr) net i j (.core tA rA) (.core tB rB))
            (fun _ _ p => propext ⟨hPresCore p, hPresCore (RepresentativeLift.presentation_back p)⟩)
        have hHas : HasCore (graphOf raw') := ⟨i, j, tagA, rA, tagB, rB, hact'⟩
        have hEqG : graphOf raw' = graphOf raw := hrep'.trans hraw.symm
        rw [hEqG] at hHas
        obtain ⟨i0, j0, tA0, rA0, tB0, rB0, hact0⟩ := hHas
        exact hNoCorePairRaw i0 j0 tA0 rA0 tB0 rB0 hact0

/-- **Bridge `B3` Builder for Unbounded-Handle `candW2Impl`**:
    Assembles a FULL LIVE upstream `S8S10.Refinement o candW2Impl readsDecorated bareReferenceObservation`
    with **8/10 fields directly discharged** (`enabled`, `wiring`, `diamond`, `related`, `corresponds`,
    `initial`, `observe`, `finish`) and the remaining `forward`/`replay` factored cleanly into
    `CandW2ErasureTransport o` + the single scalar equation `CandW2FanOracleFaithful o`! -/
def buildCandW2Refinement {o : Oracle}
    (transport : CandW2ErasureTransport o)
    (faithful : CandW2FanOracleFaithful o) :
    Refinement o candW2Impl readsDecorated bareReferenceObservation where
  enabled := candW2_enabledTotal
  wiring := Live.has_wellFormed
  related := CandW2Related
  corresponds := CandW2Corresponds
  initial := candW2_initial_related
  forward {r g c h} rel step := by
    by_cases hcom : c.commit = none
    · exact .inl ⟨hcom, transport.silentPreserves rel step hcom⟩
    · have hSome : c.commit.isSome = true := by
        cases hc : c.commit with
        | none => exact (hcom hc).elim
        | some _ => rfl
      exact .inr (transport.commitSimulates faithful rel step hSome)
  replay rel fire := transport.replayStep faithful rel fire
  finish rel stop := candW2_finish transport.silentPreserves rel stop
  observe rel _ v := candW2_observe rel v
  diamond := PhysicalSquare.live_diamond candW2Impl

/-- Canonical `Interpretation` for unbounded-handle `candW2Impl`. -/
def candW2Interpretation : Interpretation CandW2Record CandW2Mgr where
  represents g net := ∃ base raw, graphOf base = net ∧ graphOf raw = g ∧ EdgeDecoration base raw
  site r g c h e := ∃ (lg lh : Live candW2Impl), lg.val = g ∧ lh.val = h ∧ CandW2Corresponds r lg c lh e

/-- **Master End-to-End Model W2 Upstream Specification (`candW2_end_to_end_w2_spec`)**:
    Given upstream `ReferenceAdequate` (`O1–O4`), `CandW2ErasureTransport`, and the single
    scalar pairing equation `CandW2FanOracleFaithful`, unbounded-handle `candW2Impl` IMMEDIATELY
    discharges:
    1. `S8S10.MeetsSpec meaning o candW2Impl candW2Interpretation readsDecorated (Cost.linear 21)`
    2. `S8S10.LinearAmortized o candW2Impl`
    3. `S8S10.RAMPotentialW2.LogWidthRAM candW2Impl candW2CostModel` (`≤ 14 · (log₂(2 + n + u) + 1)`)
    4. `S8S10.RAMPotential.NearLinearRAM o candW2Impl candW2CostModel` (`c = 1`, `C = 609`)
    5. `S8S10.RAMPotential.PolyRAM o candW2Impl candW2CostModel` (`k = 2`)
    6. `completed_sound` & `frozen_all_schedules`! -/
theorem candW2_end_to_end_w2_spec
    {meaning : Paired} {o : Oracle}
    (base : ReferenceAdequate meaning o bareReferenceObservation)
    (transport : CandW2ErasureTransport o)
    (faithful : CandW2FanOracleFaithful o) :
    MeetsSpec meaning o candW2Impl candW2Interpretation readsDecorated (Cost.linear 21) bareReferenceObservation ∧
    LinearAmortized o candW2Impl ∧
    LogWidthRAM candW2Impl candW2CostModel ∧
    NearLinearRAM o candW2Impl candW2CostModel ∧
    PolyRAM o candW2Impl candW2CostModel ∧
    (∀ {A t cs} {h : Live candW2Impl} (ht : t.Closed),
      Trace (LiveFire candW2Impl) cs (start candW2Impl A t ht) h →
      Terminal (RunStep candW2Impl) h →
      (∃ v, readsDecorated h.val v) ∧ ∀ v, readsDecorated h.val v → t.NormalFormOf v) ∧
    (∀ {t v} (ht : t.Closed), t.NormalFormOf v →
      ∃ k h, Steps (RunStep candW2Impl) k (start candW2Impl allLAPP t ht) h ∧
        Terminal (RunStep candW2Impl) h ∧ readsDecorated h.val v ∧
        ∀ outcome, MaximalRun (RunStep candW2Impl) (start candW2Impl allLAPP t ht) outcome →
          outcome = some (k, h)) := by
  let sim := buildCandW2Refinement transport faithful
  have hLinPhys : LinearAmortized o candW2Impl :=
    candW2_prefixCert.linearAmortized sim (fun n => by omega)
  have hCost21 : CostBound o candW2Impl (Cost.linear 21) :=
    (candW2_prefixCert.costBound sim).weaken (fun n u => by unfold Cost.linear; omega)
  have hMeets : MeetsSpec meaning o candW2Impl candW2Interpretation readsDecorated
      (Cost.linear 21) bareReferenceObservation :=
    ⟨base, hCost21, sim,
      fun r g hrel => hrel,
      fun r g c h e hcorr => ⟨g, h, rfl, rfl, hcorr⟩⟩
  obtain ⟨hNearLin, hPoly⟩ := candW2_nearLinearRAM sim
  refine ⟨hMeets, hLinPhys, candW2_logWidthRAM, hNearLin, hPoly, ?_, ?_⟩
  · intro A t cs h ht run stop
    exact completed_sound base sim ht run stop
  · intro t v ht nf
    exact frozen_all_schedules base sim ht nf

end S8S10.Candidate101W2.RefinementAdvance


/-! ============================================================================
    PART 4 — Upstream `O2/O3` (`hasRootLambdaCopy`) Local Coverage Breakthrough:
             Vacuous Root `LAM × DUP-` Coverage & Strict Sharpening of `contract_iff`
    ============================================================================ -/

namespace S8S10.PortOrigin.VacuousLambdaCopyCoverage

open S8S10
open S8S10.Schedule (Trace Steps Terminal)
open S8S10.FanNativeWires (Regular Grid route)
open S8S10.PortOrigin.NativeOrdinaryComponentRead (classify native_view)
open S8S10.DemandTransparentRead (readAt view)
open S8S10.PortOrigin.RootComponentProjection (RawSocket)
open S8S10.PortOrigin.NativeCopyReadTrace (beta lambdaCopy)
open S8S10.PortOrigin.LampingPublicCriterion (retained)
open S8S10.PortOrigin.ScopedReferenceReading (reading projects)
open S8S10.PortOrigin.NativeReferenceCoverage (remainingScopes frontier)
open S8S10.PortOrigin.CompleteKeySpecification (Halt Contract)
open S8S10.PortOrigin.CompleteKeyReference (Reports reader)

/-- Executable check: frame `f` is a vacuous `LAM × DUP-` step whose lambda binder port
    `(.port f.positiveId 1)` is wired directly to a negative eraser `.eraNeg` (`λ_. M`). -/
def isVacuousLambdaCopy (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  match Readback.mate f.before (.port f.positiveId 1) with
  | some (.port e 0) => Readback.label f.before e == some .eraNeg
  | _ => false

/-- Strictly weaker frame acceptance predicate: accepts every frame accepted by upstream
    `NativeNoRootLambdaCopyCoverage.acceptsFrame` PLUS every vacuous root `LAM × DUP-`. -/
def acceptsFrameExt (f : Frame) : Bool :=
  NativeNoRootLambdaCopyCoverage.acceptsFrame f || isVacuousLambdaCopy f

/-- True iff no frame in `fs` performs a non-vacuous `LAM × DUP-` inside the root component. -/
def noNonVacuousRootLambdaCopy (fs : List Frame) : Bool :=
  fs.all acceptsFrameExt

/-- True iff some frame in `fs` performs a non-vacuous `LAM × DUP-` inside the root component. -/
def hasNonVacuousRootLambdaCopy (fs : List Frame) : Bool :=
  !noNonVacuousRootLambdaCopy fs

theorem hasNonVacuousRootLambdaCopy_iff (fs : List Frame) :
    hasNonVacuousRootLambdaCopy fs = true ↔
      ∃ f ∈ fs, f.positiveId ∈ RootComponentProjection.names f.before ∧
        f.action = lambdaCopy ∧ isVacuousLambdaCopy f = false := by
  unfold hasNonVacuousRootLambdaCopy noNonVacuousRootLambdaCopy acceptsFrameExt
    NativeNoRootLambdaCopyCoverage.acceptsFrame
  simp [List.all_eq_false, and_assoc]

/-! ### 4.1 Exact `LAM × DUP-` Wire & View Preservation for Vacuous Lambdas -/

private def lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[], []⟩

private theorem lam_native_patch (choice : Bool) : nativeRhs choice .lam .dupNeg = some lamPatch := by
  cases choice <;> rfl

private abbrev lamOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .lam .dupNeg lamPatch

private abbrev lamRouted (g : Net Tag) (p n : Nat) :=
  route .lam p n g.nextId

private theorem lam_wires (reg : Regular g) (active : ActiveAt nativeSignature g p n .lam .dupNeg)
    (u v : Endpoint) :
    (lamOutput g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamRouted g p n e = some u ∧ lamRouted g p n d = some v) ∨
        Grid g.nextId u v :=
  FanNativeWires.wire_iff reg active (.inr rfl) (lam_native_patch false) u v

private theorem lam_move (reg : Regular g) (active : ActiveAt nativeSignature g p n .lam .dupNeg)
    (w : g.HasWire e d) (first : lamRouted g p n e = some u) (second : lamRouted g p n d = some v) :
    (lamOutput g p n).HasWire u v :=
  (lam_wires reg active _ _).mpr (.inl ⟨e, d, w, first, second⟩)

private theorem lam_born {g : Net Tag} (m : (i, t) ∈ lamPatch.nodes) :
    (g.nextId + i, t) ∈ (lamOutput g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)

private theorem lam_copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId + b.toNat, Tag.lam) ∈ (lamOutput g p n).nodes := by
  apply lam_born; cases b <;> decide

private theorem lam_body_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 3, Tag.dupNeg) ∈ (lamOutput g p n).nodes := by
  apply lam_born; decide

private theorem lam_body_grid_wire (reg : Regular g)
    (active : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 2)
      (.port (g.nextId + 3) (b.toNat + 1)) :=
  (lam_wires reg active _ _).mpr (.inr ⟨b.toNat, 1, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_layer (reg : Regular g) (w : g.HasWire s (.port i k)) (m : (i, t) ∈ g.nodes) :
    view g s = classify (some t) i k := by
  simp only [native_view, ReadbackSockets.mate_of_wire reg w, ReadbackSockets.label_of_mem reg m]

private theorem lam_unchanged (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    lamRouted g p n (.port i s) = some (.port i s) := by
  simp [lamRouted, route, hp, hn]

private theorem lam_body_route :
    lamRouted g p n (.port p 2) = some (.port (g.nextId + 3) 0) := by
  simp [lamRouted, route]

private theorem lam_arm_route (ne : p ≠ n) (b : Bool) :
    lamRouted g p n (.port n (b.toNat + 1)) = some (.port (g.nextId + b.toNat) 0) := by
  cases b <;> simp [lamRouted, route, Ne.symm ne]

private theorem lam_other_unique (reg : Regular g) (w : g.HasWire x y) (v : g.HasWire x z) : y = z :=
  Option.some.inj ((ReadbackSockets.mate_of_wire reg w).symm.trans (ReadbackSockets.mate_of_wire reg v))

private theorem lam_aux_of (reg : Regular g) (node : (i, t) ∈ g.nodes) (w : g.HasWire s (.port i k))
    (nz : k ≠ 0) : ∃ b : Bool, k = b.toNat + 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm
  have width : t.aux.length ≤ 2 := by cases t <;> decide
  by_cases one : k = 1
  · exact ⟨false, one⟩
  · exact ⟨true, by change k = 2; omega⟩

/-- Two lexical binder stacks agree on every live pre-step lambda ID distinct from `p`. -/
private def EnvRel (bound p : Nat) (env₁ env₂ : List Nat) : Prop :=
  ∀ m, m ≠ p → m < bound → env₁.idxOf? m = env₂.idxOf? m

private theorem envRel_push_same {bound p j : Nat} {env₁ env₂ : List Nat}
    (hrel : EnvRel bound p env₁ env₂) :
    EnvRel bound p (j :: env₁) (j :: env₂) := by
  intro m hmp hlt
  by_cases hjm : j = m
  · simp [hjm, List.idxOf?_cons]
  · simp [List.idxOf?_cons, hjm, hrel m hmp hlt]

private theorem envRel_push_copy {bound p : Nat} (b : Bool) {env₁ env₂ : List Nat}
    (hrel : EnvRel bound p env₁ env₂) :
    EnvRel bound p (p :: env₁) ((bound + b.toNat) :: env₂) := by
  intro m hmp hlt
  have hne1 : p ≠ m := hmp.symm
  have hne2 : bound + b.toNat ≠ m := by omega
  simp [List.idxOf?_cons, hne1, hne2, hrel m hmp hlt]

private def ChildrenGood (P : Endpoint → Prop) : Readback.View → Prop
  | .abstraction n => P (.port n 2)
  | .application f a => P f ∧ P a
  | .follow e => P e
  | _ => True

private theorem lam_valid_children (reg : Regular g) (node : (i, t) ∈ g.nodes)
    (hp : i ≠ p) (hn : i ≠ n) (eraNode : (eraId, .eraNeg) ∈ g.nodes) (s : Nat) :
    ChildrenGood (fun e => RawSocket g e ∧ lamRouted g p n e = some e ∧ e ≠ .port eraId 0)
      (classify (some t) i s) := by
  have good (k : Nat) (le : k ≤ t.aux.length) (hne : Endpoint.port i k ≠ .port eraId 0) :
      RawSocket g (.port i k) ∧ lamRouted g p n (.port i k) = some (.port i k) ∧
        Endpoint.port i k ≠ .port eraId 0 :=
    ⟨⟨t, node, le⟩, lam_unchanged hp hn k, hne⟩
  have neEra : t ≠ .eraNeg → i ≠ eraId := by
    intro hne eq
    subst eq
    have l1 := ReadbackSockets.label_of_mem reg node
    have l2 := ReadbackSockets.label_of_mem reg eraNode
    exact hne (Option.some.inj (l1.symm.trans l2))
  cases t <;> rcases s with _ | _ | _ | s
  all_goals first
    | exact True.intro
    | exact ⟨good _ (by decide) (by intro eq; cases eq; exact neEra (by decide) rfl),
             good _ (by decide) (by intro eq; cases eq)⟩
    | exact ⟨good _ (by decide) (by intro eq; cases eq),
             good _ (by decide) (by intro eq; cases eq)⟩
    | exact good _ (by decide) (by intro eq; cases eq; exact neEra (by decide) rfl)
    | exact good _ (by decide) (by intro eq; cases eq)

/-- **Core Vacuous `LAM × DUP-` Preservation Theorem (`vacuous_lambdaCopy_at_fuel`)**:
    When a lambda `p` whose binder port `(.port p 1)` is wired to an eraser `(eraId, .eraNeg)`
    interacts with a negative fan `n` (`LAM × DUP-`), EVERY successful `DemandTransparentRead.readAt`
    from any routed non-eraser socket is preserved **AT THE EXACT SAME FUEL** and **EXACT SAME TERM**! -/
theorem vacuous_lambdaCopy_at_fuel (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (eraNode : (eraId, .eraNeg) ∈ g.nodes)
    (vac : g.HasWire (.port p 1) (.port eraId 0))
    (fuel : Nat) (env₁ env₂ : List Nat) (e z : Endpoint) (t : Term)
    (hEnv : EnvRel g.nextId p env₁ env₂)
    (valid : RawSocket g e) (notEra : e ≠ .port eraId 0)
    (transport : lamRouted g p n e = some z)
    (hit : readAt g fuel env₁ e = some t) :
    readAt (lamOutput g p n) fuel env₂ z = some t := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lam_native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ e z t with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin i =>
        have s := ReadbackSockets.mate_of_wire reg w
        simp [readAt, native_view, s] at hit
      | port i slot =>
        by_cases obj : i = p
        · subst obj
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := lam_other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.1 w nz
          cases b with
          | false =>
            have eq := lam_other_unique reg w.symm vac
            exact (notEra eq).elim
          | true =>
            have old := lam_layer reg w cut.2.1
            simp [readAt, old, classify] at hit
        · by_cases fan : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.2.1 w nz
            have oldArm : view g e = .follow (.port n 0) := by
              cases b <;> exact lam_layer reg w cut.2.2.1
            have oldLam : view g (.port n 0) = .abstraction p :=
              lam_layer reg cut.2.2.2.2.2.symm cut.2.1
            have newWire := lam_move reg cut w transport (lam_arm_route cut.1 b)
            have newLam : view (lamOutput g p n) z = .abstraction (g.nextId + b.toNat) :=
              lam_layer after newWire (lam_copy_node g p n b)
            have newBodyWire := lam_body_grid_wire reg cut b
            have newBodyFollow : view (lamOutput g p n) (.port (g.nextId + b.toNat) 2) =
                .follow (.port (g.nextId + 3) 0) := by
              have v := lam_layer after newBodyWire (lam_body_front_node g p n)
              cases b <;> exact v
            cases k with
            | zero => simp [readAt, oldArm] at hit
            | succ k' =>
              simp only [readAt, oldArm, oldLam] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hRec := ih k' (by omega) (p :: env₁) ((g.nextId + b.toNat) :: env₂)
                (.port p 2) (.port (g.nextId + 3) 0) body
                (envRel_push_copy b hEnv)
                ⟨.lam, cut.2.1, by decide⟩
                (by intro eq; cases eq)
                lam_body_route
                hBody
              simp only [readAt, newLam, newBodyFollow, hRec, Option.map_some]
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have old := lam_layer reg w live
            have newPort := lam_move reg cut w transport (lam_unchanged obj fan slot)
            have newView := lam_layer after newPort (contract_retains_node live obj fan)
            have sub := lam_valid_children reg live obj fan eraNode slot
            simp only [readAt, old, newView] at hit ⊢
            cases v : classify (some tag) i slot with
            | stuck => simp [v] at hit
            | binder j =>
              have hj : j = i := by
                cases tag <;> rcases slot with _ | _ | _ | _ <;> simp [classify] at v
                exact v.symm
              subst hj
              have hlt : j < g.nextId := g.lt_nextId_of_mem live
              have hIdx := hEnv j obj hlt
              have hMapEq : ∀ (env : List Nat),
                  (env.finIdxOf? j).map (fun ix => Term.var ix.val) = (env.idxOf? j).map Term.var := by
                intro env
                rw [List.idxOf?_eq_map_finIdxOf?_val, Option.map_map]; rfl
              simp only [v] at hit ⊢
              rw [hMapEq env₁] at hit
              rw [hMapEq env₂, ← hIdx]
              exact hit
            | abstraction j =>
              rw [v] at sub
              simp only [v] at hit ⊢
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hRec := ih k (Nat.lt_succ_self k) (j :: env₁) (j :: env₂)
                (.port j 2) (.port j 2) body
                (envRel_push_same hEnv) sub.1 sub.2.2 sub.2.1 hBody
              rw [hRec]; rfl
            | application f a =>
              rw [v] at sub
              simp only [v] at hit ⊢
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              have rFn := ih k (Nat.lt_succ_self k) env₁ env₂ f f fn hEnv sub.1.1 sub.1.2.2 sub.1.2.1 hFn
              have rArg := ih k (Nat.lt_succ_self k) env₁ env₂ a a arg hEnv sub.2.1 sub.2.2.2 sub.2.2.1 hArg
              rw [rFn, rArg]; rfl
            | follow q =>
              rw [v] at sub
              simp only [v] at hit ⊢
              exact ih k (Nat.lt_succ_self k) env₁ env₂ q q t hEnv sub.1 sub.2.2 sub.2.1 hit

/-- **Step-Level Vacuous `LAM × DUP-` Preservation (`step_vacuous_lambdaCopy`)**:
    Any `RefFire` step satisfying `isVacuousLambdaCopy f = true` preserves
    `DemandTransparentRead.ReadsRoot` identically (`0` source β-steps)! -/
theorem step_vacuous_lambdaCopy (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot s.net v := by
  cases fire with
  | @fire i j a b rhs active rule =>
    unfold isVacuousLambdaCopy at vacB
    simp only [frameOf, Bool.and_eq_true, beq_iff_eq] at vacB
    rcases vacB with ⟨hAct, hMate⟩
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
    cases hm : Readback.mate r.net (.port i 1) with
    | none => simp [hm] at hMate
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hMate
      | port eraId slot =>
        cases slot with
        | succ _ => simp [hm] at hMate
        | zero =>
          simp only [hm, beq_iff_eq] at hMate
          have hEraMem : (eraId, .eraNeg) ∈ r.net.nodes := by
            unfold Readback.label at hMate
            have hIn : Tag.eraNeg ∈ r.net.nodes.filterMap (fun (id, t) => if id = eraId then some t else none) := by
              generalize hxs : r.net.nodes.filterMap (fun (id, t) => if id = eraId then some t else none) = xs at hMate
              cases xs with
              | nil => cases hMate
              | cons x tl => cases tl with
                | nil => cases hMate; exact List.mem_cons_self
                | cons _ _ => cases hMate
            obtain ⟨⟨id, t⟩, hmem, hc⟩ := List.mem_filterMap.mp hIn
            by_cases eq : id = eraId
            · subst eq; simp at hc; subst hc; exact hmem
            · simp [eq] at hc
          have hWire : r.net.HasWire (.port i 1) (.port eraId 0) := PassiveReadNormal.mate_wire hm
          obtain ⟨k, hk⟩ := input
          refine ⟨k, vacuous_lambdaCopy_at_fuel wf active hEraMem hWire k [] [] (.pin 0) (.pin 0) v
            (fun _ _ _ => rfl) rfl (by intro eq; cases eq) rfl hk⟩

/-! ### 4.2 Extended Coverage Theorems & Drop-In Strict Sharpening of `contract_iff` -/

theorem step_acceptedExt (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (accepted : acceptsFrameExt f = true) (input : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ DemandTransparentRead.ReadsRoot s.net w := by
  rcases Bool.or_eq_true_iff.mp accepted with hOld | hVac
  · exact NativeNoRootLambdaCopyCoverage.step_accepted wf fire hOld input
  · exact ⟨0, v, .nil, step_vacuous_lambdaCopy wf fire hVac input⟩

theorem trace_acceptedExt (wf : r.net.WellFormed nativeSignature [pol])
    (run : Trace (RefFire o) fs r z) (ok : noNonVacuousRootLambdaCopy fs = true)
    (input : DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ DemandTransparentRead.ReadsRoot z.net w := by
  induction run generalizing v with
  | nil => exact ⟨0, v, .nil, input⟩
  | cons fire _ ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨n, u, first, now⟩ := step_acceptedExt wf fire head input
    obtain ⟨m, w, rest, last⟩ := ih (fire.wellFormed wf) tail now
    exact ⟨n + m, w, NativeResidualBeta.append_steps first rest, last⟩

theorem finite_prefix_ext (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) z)
    (ok : noNonVacuousRootLambdaCopy fs = true) :
    ∃ w, t.Reduces w ∧ DemandTransparentRead.ReadsRoot z.net w ∧
      ∀ v, reading.denotes (retained z) v ↔ v = w := by
  have initRead : DemandTransparentRead.ReadsRoot (refInit A t).net t :=
    ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  obtain ⟨_, w, steps, seen⟩ :=
    trace_acceptedExt (compileRoot_wellFormed A t ct) run ok initRead
  have out := NativePrefixPublicRead.ordinary ct run.steps seen
  exact ⟨w, NativeResidualBeta.reduces steps, seen,
    fun _ => ⟨fun h => reading.unique h out, fun eq => eq ▸ out⟩⟩

theorem halt_ext (ct : t.Closed) (done_ : Halt D A t fs z)
    (ok : noNonVacuousRootLambdaCopy fs = true) :
    ∃ w, ReadsRoot z.net w ∧ t.NormalFormOf w ∧ projects t (retained z) := by
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w, red, raw, _⟩ := finite_prefix_ext ct run ok
  have stop := (ref_terminal_iff o z).mpr done_.2
  have ordinary := (DemandTransparentTerminal.terminal_iff ct run.steps stop).mp raw
  have nf : t.NormalFormOf w := ⟨red, DemandPhase.terminal_normal ct run.steps stop ordinary⟩
  exact ⟨w, ordinary, nf, (NativePrefixPublicRead.projects_iff_normalForm ct run.steps raw).mpr nf⟩

theorem reads_join_ext (ct : t.Closed)
    (left : Trace (RefFire o) fs (refInit A t) r)
    (right : Trace (RefFire q) gs (refInit B t) s)
    (lhs : noNonVacuousRootLambdaCopy fs = true) (rhs : noNonVacuousRootLambdaCopy gs = true)
    (first : reading.denotes (retained r) v) (second : reading.denotes (retained s) w) :
    ∃ z, v.Reduces z ∧ w.Reduces z := by
  obtain ⟨_, red, _, obs⟩ := finite_prefix_ext ct left lhs
  obtain ⟨_, other, _, view⟩ := finite_prefix_ext ct right rhs
  exact ((obs _).mp first ▸ (view _).mp second ▸ red.confluent other)

theorem halts_agree_ext (ct : t.Closed) (left : Halt D A t fs r) (right : Halt E B t gs s)
    (lhs : noNonVacuousRootLambdaCopy fs = true) (rhs : noNonVacuousRootLambdaCopy gs = true) :
    ∃ v, t.NormalFormOf v ∧ (∀ a, reading.denotes (retained r) a ↔ a = v) ∧
      (∀ a, reading.denotes (retained s) a ↔ a = v) := by
  obtain ⟨v, _, nf, pl⟩ := halt_ext ct left lhs
  obtain ⟨w, _, other, pr⟩ := halt_ext ct right rhs
  obtain ⟨a, readA, na⟩ := (ScopedReferenceReading.projects_iff ct).mp pl
  obtain ⟨b, readB, nb⟩ := (ScopedReferenceReading.projects_iff ct).mp pr
  have eqA := na.unique nf
  have eqB := nb.unique nf
  subst a; subst b
  exact ⟨v, nf, fun _ => ⟨fun h => reading.unique h readA, fun eq => eq ▸ readA⟩,
    fun _ => ⟨fun h => reading.unique h readB, fun eq => eq ▸ readB⟩⟩

/-- **DROP-IN STRICT SHARPENING OF UPSTREAM `NativeNoRootLambdaCopyCoverage.contract_iff`**:
    Eliminates ALL vacuous root-component `LAM × DUP-` traces from BOTH Obligations (b) (`O2`)
    and (c) (`O3`), leaving ONLY traces with a genuinely non-vacuous root `LAM × DUP-`
    (`hasNonVacuousRootLambdaCopy fs = true`)! -/
theorem contract_iff_vacuous_sharpening (D : Reports) : Contract D (reading.observe retained) ↔
    LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
    (∀ {A t fs r v}, t.Closed → Halt D A t fs r → hasNonVacuousRootLambdaCopy fs = true →
      ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
    (∀ {A t fs r}, t.Closed → Halt D A t fs r → hasNonVacuousRootLambdaCopy fs = true →
      (¬ ∃ v, ReadsRoot r.net v) → remainingScopes t r) ∧
    (∀ {t u}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
      frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeNoRootLambdaCopyCoverage.contract_iff]
  apply and_congr_right
  intro _
  have hImp : ∀ fs, hasNonVacuousRootLambdaCopy fs = true →
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by
    intro fs h
    rw [hasNonVacuousRootLambdaCopy_iff] at h
    rw [NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy_iff]
    obtain ⟨f, hmem, hroot, hact, _⟩ := h
    exact ⟨f, hmem, hroot, hact⟩
  constructor
  · rintro ⟨ordinary, scopes, expand⟩
    exact ⟨fun ct hd hnv raw => ordinary ct hd (hImp _ hnv) raw,
           fun ct hd hnv miss => scopes ct hd (hImp _ hnv) miss,
           expand⟩
  · rintro ⟨ordinary, scopes, expand⟩
    refine ⟨?_, ?_, expand⟩
    · intro A t fs r v ct hd _ raw
      cases test : noNonVacuousRootLambdaCopy fs with
      | false =>
        have hnv : hasNonVacuousRootLambdaCopy fs = true := by
          simp [hasNonVacuousRootLambdaCopy, test]
        exact ordinary ct hd hnv raw
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_ext ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct run.steps
          ((ref_terminal_iff o _).mpr hd.2) raw).mp proj
    · intro A t fs r ct hd _ miss
      cases test : noNonVacuousRootLambdaCopy fs with
      | false =>
        have hnv : hasNonVacuousRootLambdaCopy fs = true := by
          simp [hasNonVacuousRootLambdaCopy, test]
        exact scopes ct hd hnv miss
      | true =>
        obtain ⟨w, seen, _⟩ := halt_ext ct hd test
        exact (miss ⟨w, seen⟩).elim

/-! ### 4.3 Concrete Witness of Strict Extension Beyond Upstream `NativeNoRootLambdaCopyCoverage` -/

/-- Closed non-affine UTLC witness `(λf. f f) (λ_. λx. x)` whose active-`APP` native trace
    performs a root-component vacuous `LAM × DUP-`. -/
def vacuousWitnessTerm : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.lam (.var 0)))

def allAppPlacement : Placement := fun _ => true

def constFalseOracle : Oracle := fun _ _ _ => false

theorem vacuousWitnessTerm_closed : vacuousWitnessTerm.Closed := by
  simp [vacuousWitnessTerm, Term.Closed, Term.Scoped]

/-- **Strict Extension Witness Theorem (`vacuous_root_lambdaCopy_strict_extension`)**:
    Exhibits an explicit live compiled trace `fs` from `refInit allAppPlacement vacuousWitnessTerm`
    such that:
    1. `NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true` (OUTSIDE upstream coverage!),
    2. `noNonVacuousRootLambdaCopy fs = true` (COVERED by our new `finite_prefix_ext`!),
    3. Reconstructs the exact intermediate source β-reduct `(λ_. λx. x) (λ_. λx. x)` via `finite_prefix_ext`! -/
theorem vacuous_root_lambdaCopy_strict_extension :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire constFalseOracle) fs (refInit allAppPlacement vacuousWitnessTerm) z ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      noNonVacuousRootLambdaCopy fs = true ∧
      ∃ w, vacuousWitnessTerm.Reduces w ∧ DemandTransparentRead.ReadsRoot z.net w ∧
        ∀ v, reading.denotes (retained z) v ↔ v = w := by
  let r0 := refInit allAppPlacement vacuousWitnessTerm
  -- Step 1: beta contraction of `(2, .lam) >< (1, .app)`
  have hAct1 : ActiveAt nativeSignature r0.net 2 1 .lam .app := by
    refine ⟨by decide, by decide, by decide, rfl, rfl, ?_⟩
    unfold Net.HasWire; decide
  have hPatch1 : nativeRhs (constFalseOracle r0 2 1) .lam .app =
      some (⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩ : Net Tag) := rfl
  let f1 := frameOf constFalseOracle r0 2 1 .lam .app
  let r1 : RefState := ⟨contract nativeSignature r0.net 2 1 .lam .app
      ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩, [f1]⟩
  have hStep1 : RefFire constFalseOracle r0 f1 r1 := RefFire.fire hAct1 hPatch1
  -- Step 2: root-component vacuous `LAM × DUP-` of `(5, .lam) >< (4, .dupNeg)`
  have hAct2 : ActiveAt nativeSignature r1.net 5 4 .lam .dupNeg := by
    refine ⟨by decide, by decide, by decide, rfl, rfl, ?_⟩
    unfold Net.HasWire; decide
  have hPatch2 : nativeRhs (constFalseOracle r1 5 4) .lam .dupNeg = some lamPatch :=
    lam_native_patch false
  let f2 := frameOf constFalseOracle r1 5 4 .lam .dupNeg
  let r2 : RefState := ⟨contract nativeSignature r1.net 5 4 .lam .dupNeg lamPatch, [f2, f1]⟩
  have hStep2 : RefFire constFalseOracle r1 f2 r2 := RefFire.fire hAct2 hPatch2
  have hTr : Trace (RefFire constFalseOracle) [f1, f2] r0 r2 :=
    .cons hStep1 (.cons hStep2 .nil)
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy [f1, f2] = true := by
    decide +kernel
  have hCoveredExt : noNonVacuousRootLambdaCopy [f1, f2] = true := by
    decide +kernel
  exact ⟨[f1, f2], r2, hTr, hHasRoot, hCoveredExt,
    finite_prefix_ext vacuousWitnessTerm_closed hTr hCoveredExt⟩

end S8S10.PortOrigin.VacuousLambdaCopyCoverage
