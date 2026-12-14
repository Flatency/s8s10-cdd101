import S8S10.RAMPotentialCertificate
import S8S10.ContractWirePath
import S8S10.ContractSquare
import S8S10.OracleSpecTransport
import S8S10.FrontCopyFanHistory
import S8S10.LampingCommCriterion
import S8S10.OmegaCommHistories
import S8S10.ReferenceIteration
import S8S10.TwoCommReadbackExample
import S8S10.FrozenBetaSimulation
import S8S10.CommHistorySearch
import S8S10.NativeNoRootLambdaCopyCoverage
import S8S10.ConservativeHeadAcceptance
import S8S10.BilateralPortAncestry
import S8S10.CommCopiedBinding
import S8S10.CommRowSourceHistory
import S8S10.CommHistoryCompatibility
import S8S10.NeededResultSpec
import S8S10.IdentityNativeMeeting
import S8S10.IdentityBetaContext
import S8S10.IdentityOperandReduction
import S8S10.LazyIdentitySpine
import S8S10.LineageSquare
import S8S10.LampingNeededCertificate
import S8S10.FrozenSocketOrigins
import S8S10.FrozenHeadWires

/-! ============================================================================
    SPRINT 33 TRACK 33J — FIRST UNIFIED ALL-OBLIGATION LIVE UPSTREAM CONTRACT
    (`O1 + O2 + O3 + O4 + B2 + B3 (10/10) + B5-W2 (NearLinearRAM c = 1)`)
    Candidate 101 (`s8s10-cdd101`) → `s8s10-bookkeeping` (Read-Only Upstream)
    ============================================================================

    Self-contained live-compiled Lean 4.24.0 proof directly against read-only
    upstream `s8s10-bookkeeping` + `lamping` `.olean`s:

    - **Section 0 (`S8S10.CompPolMixBridge`)**: Live compressed-stack `POL_MIX`
      RAM machine (`candW2CompPolMix`), `B2 (4, 6, 21)`, `10 / 10` upstream
      `S8S10.Refinement`, unconditional `B5-W2` `LogWidthRAM (c_w = 300)` &
      `NearLinearRAM (C = 22800, c = 1)`, exact universal equivalence
      `compPolMix_eq_polMix_oracle`, and uniform online arena-backed replay
      (`candW2CompPolMix_uniform_nearLinear_polMix_replay`).
    - **Part 1 (`Part1`)**: **Universal Schedule-Standardization Transfer Theorem**
      (`compareRequests_all_schedules_same_terminal`,
      `o2o3_transfer_via_global_o1_confluence`,
      `o3_remainingScopes_transfer_via_global_o1_confluence`) — proves that for
      EVERY closed UTLC term `∀ t` and EVERY placement `∀ A`, if ANY single
      `FrontCopyFanHistory.compareRequests` schedule reaches a terminal net `z`,
      then EVERY finite `compareRequests` trace from `refInit A t` extends to a
      terminal `z'` with identical physical graph `graphOf z' = graphOf z`,
      identical `retained z' = retained z`, identical commit length, identical
      action multiset (`List.Perm`), identical `O2` (`ReadsRoot` + `projects`),
      identical `O3` (`remainingScopes` + `scopedResult` + `reading.denotes`),
      and identical `O4` (`CoversNeeded` + `NormalFormOf` + `Explained` +
      `FrozenHalt` + `frontier`).
    - **Part 2 (`AllObligationsClosed`)**: Unified 7-pillar contract bundle
      (`AllObligationsClosedFor` / `AllObligationsClosed` /
      `allObligationsClosed_of_aligned_halt`) uniting `O1`, `O2/O3`, `O4`,
      `B2 (4, 6, 21)`, `B3 (10/10)`, `B5-W2 (NearLinearRAM c = 1)`, and exact
      pointwise oracle agreement `compPolMixOracle = compareRequests`.
    - **Part 3A (Concrete Closures)**: End-to-end `AllObligationsClosed` on
      `selfId → I` (8 commits, 0 COMMs, 1 ANN),
      `C2 C2 → C4` (47 commits, 2 COMMs, 6 ANNs),
      `C2 C3 → C9` (89 commits, 6 COMMs, 12 ANNs), and
      `C3 C2 → C8` (114 commits, 6 COMMs, 18 ANNs).
    - **Part 3B (Parametric Identity Family)**: End-to-end `AllObligationsClosed`
      for EVERY `n ≥ 2` on `churchId n → I` (`4n + 2` commits, `0` COMMs,
      `n - 1` ANNs, ALL schedules).
    - **Part 3C (Parametric Growing-COMM Family)**: End-to-end
      `AllObligationsClosed` for EVERY `n ≥ 2` on `commIdChain n → I`
      (`47n + 2` commits, `2n` growing bilateral COMMs, `9n` ANNs, ALL schedules).
    - **Part 4 (Flagship Synthesis)**: `unified_all_obligations_closure_suite`.
    ============================================================================ -/

/-! ============================================================================
    PART 0 — Generic Net Helpers, Log₂ Bounds & Compiler Node-ID Bounds
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.Helpers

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

theorem log2_mul2_le (n : Nat) : Nat.log2 (2 * n) ≤ Nat.log2 n + 1 := by
  by_cases hn : n = 0
  · subst hn; decide
  · have hge2 : 2 ≤ 2 * n := by omega
    rw [Nat.log2_def, if_pos hge2]
    have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv]
    exact Nat.le_refl _

theorem log2_mul16_le (n : Nat) : Nat.log2 (16 * n) ≤ Nat.log2 n + 4 := by
  have h1 : Nat.log2 (2 * (8 * n)) ≤ Nat.log2 (8 * n) + 1 := log2_mul2_le (8 * n)
  have h2 : Nat.log2 (2 * (4 * n)) ≤ Nat.log2 (4 * n) + 1 := log2_mul2_le (4 * n)
  have h3 : Nat.log2 (2 * (2 * n)) ≤ Nat.log2 (2 * n) + 1 := log2_mul2_le (2 * n)
  have h4 : Nat.log2 (2 * n) ≤ Nat.log2 n + 1 := log2_mul2_le n
  have e1 : 16 * n = 2 * (8 * n) := by omega
  have e2 : 8 * n = 2 * (4 * n) := by omega
  have e3 : 4 * n = 2 * (2 * n) := by omega
  calc Nat.log2 (16 * n)
      = Nat.log2 (2 * (8 * n)) := by rw [e1]
    _ ≤ Nat.log2 (8 * n) + 1 := h1
    _ = Nat.log2 (2 * (4 * n)) + 1 := by rw [e2]
    _ ≤ Nat.log2 (4 * n) + 1 + 1 := Nat.add_le_add_right h2 1
    _ = Nat.log2 (2 * (2 * n)) + 2 := by rw [e3]
    _ ≤ Nat.log2 (2 * n) + 1 + 2 := Nat.add_le_add_right h3 2
    _ ≤ Nat.log2 n + 4 := by omega

theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hpowA : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
      have hpowB : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have hmulLt : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt hpowA hpowB
          _ = 2 ^ ((Nat.log2 a + 1) + (Nat.log2 b + 1)) := (Nat.pow_add _ _ _).symm
          _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by congr 1; omega
      have hneAB : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have hlogLt : Nat.log2 (a * b) < Nat.log2 a + Nat.log2 b + 2 :=
        (Nat.log2_lt hneAB).mpr hmulLt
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

end S8S10.CompPolMixBridge.Helpers

/-! ============================================================================
    PART 1 — Model W2 Upstream `RAMPotentialW2` (`LogWidthRAM` & `NearLinearRAM`)
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.RAMPotentialW2

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost (commitCredit)
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.CompPolMixBridge.Helpers (log2_mono)

def w2WidthBound (c_w : Nat) : Nat → Nat → Nat :=
  fun n u => c_w * (Nat.log2 (2 + n + u) + 1)

theorem w2WidthBound_mono (c_w n : Nat) {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) :
    w2WidthBound c_w n u₁ ≤ w2WidthBound c_w n u₂ := by
  unfold w2WidthBound
  have hlog : Nat.log2 (2 + n + u₁) ≤ Nat.log2 (2 + n + u₂) := log2_mono (by omega)
  exact Nat.mul_le_mul_left c_w (by omega)

def PeakWidthBoundW2 (B : Implementation R M) (cm : CostModel R M) (W : Nat → Nat → Nat) : Prop :=
  ∀ A t (ht : t.Closed) hcs h,
    Trace (LiveMeasuredFire B cm) hcs (start B A t ht) h →
    peakBits (cm.maxCellBits (B.initial A t)) hcs ≤
      W (compileRoot A t).nodes.length (hcs.filterMap fun e => e.base.commit).length

def LogWidthRAM (B : Implementation R M) (cm : CostModel R M) : Prop :=
  ∃ c_w, PeakWidthBoundW2 B cm (w2WidthBound c_w)

structure PotentialComponentsW2 (B : Implementation R M) where
  phiNet    : Nat → Nat → Live B → Nat
  phiRope   : Nat → Nat → Live B → Nat
  phiQuery  : Nat → Nat → Live B → Nat
  phiMemory : Nat → Nat → Live B → Nat

def PotentialComponentsW2.total (Φ : PotentialComponentsW2 B) (n U : Nat) (g : Live B) : Nat :=
  Φ.phiNet n U g + Φ.phiRope n U g + Φ.phiQuery n U g + Φ.phiMemory n U g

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

theorem peakWidthW2 (cert : Certificate B cm initBudget stepRate widthBound) :
    PeakWidthBoundW2 B cm widthBound := by
  intro A t ct hcs h path
  exact cert.peakWidthW2_aux ct (U := (hcs.filterMap fun e => e.base.commit).length) .nil path (by simp)

theorem logWidthRAM {c_w : Nat}
    (cert : Certificate B cm initBudget stepRate (w2WidthBound c_w)) :
    LogWidthRAM B cm :=
  ⟨c_w, cert.peakWidthW2⟩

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

/-- Directly derives upstream `S8S10.RAMPotential.NearLinearRAM` (`c = 1`!) from a
    `RAMPotentialW2.Certificate` whose `initBudget` and `stepRate` scale with `w2WidthBound c_w`! -/
theorem nearLinearRAM {C c : Nat}
    (cert : Certificate B cm initBudget stepRate widthBound)
    {read : Observer R M} (sim : Refinement o B read obs)
    (hBound : ∀ n u, initBudget n u + u * stepRate n u ≤ nearLinearBound C c n u) :
    NearLinearRAM o B cm := by
  refine ⟨C, c, ?_⟩
  intro A t ct u r hcs h ref stop path halt
  exact Nat.le_trans (cert.hardwareCostBound sim A t ct u r hcs h ref stop path halt)
    (hBound (compileRoot A t).nodes.length u)

end Certificate

end S8S10.CompPolMixBridge.RAMPotentialW2

/-! ============================================================================
    PART 2 — Thompson-$F^+$ + `POL_MIX` Dyadic Algebra & Canonical Hash-Consed
             RLE `BitStackDAG` (`StackArena`, `decodeStk_inj`, `O(1)` alloc)
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.Algebra

open S8S10.HardwareCost
open S8S10.CompPolMixBridge.Helpers (log2_mono natBits_length_le_log2 log2_mul_le)

/-- Canonical trailing-`1`-ray normalization on dyadic bit-stacks `List Bool`. -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

theorem stripOnes_idem (stk : List Bool) : stripOnes (stripOnes stk) = stripOnes stk := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp [stripOnes, ih]
    · simp only [stripOnes]
      cases h : stripOnes rest with
      | nil => rfl
      | cons c cs => rw [h] at ih; simp [stripOnes, ih]

theorem stripOnes_length_le (stk : List Bool) : (stripOnes stk).length ≤ stk.length := by
  induction stk with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
    cases b
    · simp only [stripOnes, List.length_cons]; omega
    · simp only [stripOnes]
      cases h : stripOnes rest with
      | nil => simp
      | cons c cs =>
        rw [h] at ih
        simp only [List.length_cons] at ih ⊢
        omega

theorem stripOnes_replicate_false_append (k : Nat) (xs : List Bool) :
    stripOnes (List.replicate k false ++ xs) = List.replicate k false ++ stripOnes xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, stripOnes, ih]

theorem stripOnes_tail_of_canon {b : Bool} {rest : List Bool}
    (hc : stripOnes (b :: rest) = b :: rest) : stripOnes rest = rest := by
  cases b with
  | false =>
    simp only [stripOnes, List.cons.injEq, true_and] at hc
    exact hc
  | true =>
    simp only [stripOnes] at hc
    cases h : stripOnes rest with
    | nil => rw [h] at hc; cases hc
    | cons c cs =>
      rw [h] at hc
      simp only [List.cons.injEq, true_and] at hc
      exact hc

/-- Canonical complemented dyadic point `(slot, stk)` with trailing `true`s stripped. -/
structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr, DecidableEq

def CanonPoint.mkCanon (s : Nat) (stk : List Bool) : CanonPoint :=
  ⟨s, stripOnes stk, stripOnes_idem stk⟩

def CanonPoint.ofSlot (s : Nat) : CanonPoint := ⟨s, [], rfl⟩

theorem canonPoint_ext {x y : CanonPoint} (hs : x.slot = y.slot) (hstk : x.stk = y.stk) : x = y := by
  cases x; cases y; cases hs; cases hstk; rfl

def evalStepFwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    match x.stk with
    | [] => CanonPoint.ofSlot (m + 1)
    | false :: rest => CanonPoint.mkCanon m rest
    | true :: rest => CanonPoint.mkCanon (m + 1) rest
  else ⟨x.slot + 1, x.stk, x.canon⟩

def evalStepBwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then CanonPoint.mkCanon m (false :: x.stk)
  else if x.slot = m + 1 then
    match x.stk with
    | [] => CanonPoint.ofSlot m
    | b :: bs => CanonPoint.mkCanon m (true :: b :: bs)
  else ⟨x.slot - 1, x.stk, x.canon⟩

def iterStepBwd (m : Nat) : Nat → CanonPoint → CanonPoint
  | 0, x => x
  | k + 1, x => iterStepBwd m k (evalStepBwd m x)

def evalPushBit (b : Bool) (x : CanonPoint) : CanonPoint :=
  CanonPoint.mkCanon x.slot (b :: x.stk)

def evalPopBit (x : CanonPoint) : CanonPoint :=
  match x.stk with
  | [] => x
  | _ :: rest => CanonPoint.mkCanon x.slot rest

inductive PolMixRope where
  | id
  | bshift  (m : Nat)
  | pushBit (b : Bool)
  | popBit
  | cat     (r₁ r₂ : PolMixRope)
  | inv     (r : PolMixRope)
  deriving Repr, DecidableEq, Inhabited

mutual
  def PolMixRope.eval : PolMixRope → CanonPoint → CanonPoint
    | .id, x => x
    | .bshift m, x => evalStepFwd m x
    | .pushBit b, x => evalPushBit b x
    | .popBit, x => evalPopBit x
    | .cat r₁ r₂, x => r₁.eval (r₂.eval x)
    | .inv r, x => r.evalInv x

  def PolMixRope.evalInv : PolMixRope → CanonPoint → CanonPoint
    | .id, x => x
    | .bshift m, x => evalStepBwd m x
    | .pushBit _, x => evalPopBit x
    | .popBit, x => evalPushBit false x
    | .cat r₁ r₂, x => r₂.evalInv (r₁.evalInv x)
    | .inv r, x => r.eval x
end

def PolMixRope.iterInvShift (m : Nat) : Nat → PolMixRope
  | 0 => .id
  | k + 1 => .cat (PolMixRope.iterInvShift m k) (.inv (.bshift m))

theorem polMixRope_iterInvShift_eval (m k : Nat) (x : CanonPoint) :
    (PolMixRope.iterInvShift m k).eval x = iterStepBwd m k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [PolMixRope.iterInvShift, PolMixRope.eval, PolMixRope.evalInv, iterStepBwd]
    exact ih (evalStepBwd m x)

inductive PolMixOp where
  | id
  | bshift    (m : Nat)
  | bshiftInv (m k : Nat)
  | pushBit   (b : Bool)
  | popBit
  | shiftPush (m : Nat) (b : Bool)
  deriving Repr, DecidableEq, Inhabited

def PolMixOp.toRope : PolMixOp → PolMixRope
  | .id => .id
  | .bshift m => .bshift m
  | .bshiftInv m k => PolMixRope.iterInvShift m k
  | .pushBit b => .pushBit b
  | .popBit => .popBit
  | .shiftPush m b => .cat (.pushBit b) (.bshift m)

def PolMixOp.maxVal : PolMixOp → Nat
  | .id => 0
  | .bshift m => m
  | .bshiftInv m k => max m k
  | .pushBit _ => 0
  | .popBit => 0
  | .shiftPush m _ => m

def PolMixOp.shiftAmount : PolMixOp → Nat
  | .bshiftInv _ k => k
  | _ => 0

def PolMixOp.applyDyadic (op : PolMixOp) (slot : Nat) (stk : List Bool) : Nat × List Bool :=
  let pt := op.toRope.eval (CanonPoint.mkCanon slot stk)
  (pt.slot, pt.stk)

/-- Exact closed form for `iterStepBwd m k x` (justifying `O(1)` RLE-DAG allocation even for large `k`!). -/
theorem iterStepBwd_closed_form (m k : Nat) (x : CanonPoint) :
    iterStepBwd m k x =
      if x.slot < m then x
      else if x.slot = m then
        CanonPoint.mkCanon m (List.replicate k false ++ x.stk)
      else if k < x.slot - m then
        ⟨x.slot - k, x.stk, x.canon⟩
      else
        let baseStk := match x.stk with | [] => [] | b :: bs => true :: b :: bs
        CanonPoint.mkCanon m (List.replicate (k - (x.slot - m)) false ++ baseStk) := by
  induction k generalizing x with
  | zero =>
    simp only [iterStepBwd]
    by_cases hlt : x.slot < m
    · simp [hlt]
    · by_cases heq : x.slot = m
      · rcases x with ⟨s, stk, hc⟩
        dsimp only at hlt heq ⊢
        subst heq
        simp only [hlt, ↓reduceIte, List.replicate_zero, List.nil_append]
        exact canonPoint_ext rfl (by simp [CanonPoint.mkCanon, hc])
      · have hpos : 0 < x.slot - m := by omega
        simp only [hlt, heq, hpos, ↓reduceIte, Nat.sub_zero]
  | succ k ih =>
    simp only [iterStepBwd]
    rw [ih (evalStepBwd m x)]
    rcases x with ⟨s, stk, hc⟩
    by_cases hlt : s < m
    · simp [evalStepBwd, hlt]
    · by_cases heq : s = m
      · subst s
        have hstep : evalStepBwd m ⟨m, stk, hc⟩ = CanonPoint.mkCanon m (false :: stk) := by
          simp [evalStepBwd]
        rw [hstep]
        have hnotlt : ¬ m < m := by omega
        simp only [CanonPoint.mkCanon, hnotlt, ↓reduceIte]
        refine canonPoint_ext rfl ?_
        dsimp only
        rw [stripOnes_replicate_false_append, stripOnes_replicate_false_append,
            stripOnes_idem, stripOnes, List.replicate_succ', List.append_assoc]; rfl
      · by_cases h1 : s = m + 1
        · subst s
          have hnotlt : ¬ m + 1 < m := by omega
          have hnoteq : ¬ m + 1 = m := by omega
          have hnotk : ¬ k + 1 < (m + 1) - m := by omega
          have hsub : k + 1 - ((m + 1) - m) = k := by omega
          have hltm : ¬ m < m := by omega
          cases stk with
          | nil =>
            have hstep : evalStepBwd m ⟨m + 1, [], hc⟩ = CanonPoint.ofSlot m := by
              simp [evalStepBwd, hnotlt]
            rw [hstep]
            simp only [CanonPoint.ofSlot, CanonPoint.mkCanon, hnotlt, hnoteq, hltm, hnotk, hsub, ↓reduceIte]
          | cons b bs =>
            have hstep : evalStepBwd m ⟨m + 1, b :: bs, hc⟩ = CanonPoint.mkCanon m (true :: b :: bs) := by
              simp [evalStepBwd, hnotlt]
            rw [hstep]
            simp only [CanonPoint.mkCanon, hnotlt, hnoteq, hltm, hnotk, hsub, ↓reduceIte]
            refine canonPoint_ext rfl ?_
            dsimp only
            rw [stripOnes_replicate_false_append, stripOnes_replicate_false_append, stripOnes_idem]
        · have hstep : evalStepBwd m ⟨s, stk, hc⟩ = ⟨s - 1, stk, hc⟩ := by
            simp [evalStepBwd, hlt, heq, h1]
          rw [hstep]
          have hlt' : ¬ s - 1 < m := by omega
          have heq' : ¬ s - 1 = m := by omega
          simp only [hlt, heq, hlt', heq', ↓reduceIte]
          by_cases hk : k < s - 1 - m
          · have hk' : k + 1 < s - m := by omega
            simp only [hk, hk', ↓reduceIte]
            exact canonPoint_ext (by dsimp only; omega) rfl
          · have hk' : ¬ k + 1 < s - m := by omega
            have hsub : k - (s - 1 - m) = k + 1 - (s - m) := by omega
            simp only [hk, hk', hsub, ↓reduceIte]

/-! ### 2.2 Canonical Run-Length-Compressed Hash-Consed `BitStackDAG` (`StackArena`) -/

/-- Node of the shared persistent canonical RLE `BitStackDAG`:
    - `empty` represents `[]` (always handle `0`),
    - `consTrue parent` represents `true :: decodeStk parent` (`parent ≠ 0`, canonical modulo `stripOnes`),
    - `falseRun lenM1 parent` represents `List.replicate (lenM1 + 1) false ++ decodeStk parent`
      (`parent` is never a `falseRun`, ensuring unique maximal false-run canonicalization!). -/
inductive StackNode where
  | empty
  | consTrue (parent : Nat)
  | falseRun (lenM1 : Nat) (parent : Nat)
  deriving Repr, DecidableEq, Inhabited

def StackNode.isFalseRun : StackNode → Bool
  | .falseRun _ _ => true
  | _ => false

def StackNode.maxParent : StackNode → Nat
  | .empty => 0
  | .consTrue p => p
  | .falseRun _ p => p

def StackNode.runLen : StackNode → Nat
  | .falseRun k _ => k
  | _ => 0

structure StackArena where
  nodes : List StackNode
  deriving Repr, DecidableEq, Inhabited

/-- Initial persistent arena with handle `0 = []` and handle `1 = [false]`. -/
def StackArena.init : StackArena :=
  ⟨[.empty, .falseRun 0 0]⟩

/-- Monotone prefix relation `a₁ ⊆ a₂` on persistent `StackArena`s. -/
def StackArena.PrefixOf (a₁ a₂ : StackArena) : Prop :=
  ∃ ext, a₂.nodes = a₁.nodes ++ ext

theorem StackArena.prefixOf_refl (a : StackArena) : a.PrefixOf a := ⟨[], by simp⟩

theorem StackArena.prefixOf_trans {a₁ a₂ a₃ : StackArena}
    (h12 : a₁.PrefixOf a₂) (h23 : a₂.PrefixOf a₃) : a₁.PrefixOf a₃ := by
  rcases h12 with ⟨e1, h1⟩; rcases h23 with ⟨e2, h2⟩
  exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc]⟩

theorem StackArena.prefixOf_len_le {a₁ a₂ : StackArena} (h : a₁.PrefixOf a₂) :
    a₁.nodes.length ≤ a₂.nodes.length := by
  rcases h with ⟨ext, heq⟩; rw [heq, List.length_append]; omega

theorem StackArena.prefixOf_getElem? {a₁ a₂ : StackArena} (h : a₁.PrefixOf a₂)
    {i : Nat} (hi : i < a₁.nodes.length) :
    a₂.nodes[i]? = a₁.nodes[i]? := by
  rcases h with ⟨ext, heq⟩
  rw [heq, List.getElem?_append_left hi]

/-- Canonical well-formedness of a hash-consed RLE `StackArena`:
    1. Handle `0 = .empty` (`[]`) and Handle `1 = .falseRun 0 0` (`[false]`),
    2. Hash-consing uniqueness (`a.nodes.Nodup`),
    3. Acyclicity (`parent < i`) and canonicality (no trailing `true` on `empty`, no adjacent `falseRun`s). -/
def StackArena.WellFormed (a : StackArena) : Prop :=
  a.nodes[0]? = some StackNode.empty ∧
  a.nodes[1]? = some (StackNode.falseRun 0 0) ∧
  a.nodes.Nodup ∧
  (∀ i (node : StackNode), a.nodes[i]? = some node →
    match node with
    | StackNode.empty => i = 0
    | StackNode.consTrue p => p < i ∧ p ≠ 0
    | StackNode.falseRun _ p => p < i ∧ ∀ pn, a.nodes[p]? = some pn → pn.isFalseRun = false)

theorem StackArena.init_wf : StackArena.init.WellFormed := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  intro i node h
  match i with
  | 0 => simp [StackArena.init] at h; subst h; rfl
  | 1 =>
    simp [StackArena.init] at h; subst h
    refine ⟨by omega, ?_⟩
    intro pn hpn
    simp [StackArena.init] at hpn; subst hpn; rfl
  | _ + 2 => simp [StackArena.init] at h

theorem StackArena.wf_len_ge_two {a : StackArena} (wf : a.WellFormed) : 2 ≤ a.nodes.length := by
  have h1 := wf.2.1
  rcases Nat.lt_or_ge a.nodes.length 2 with hlt | hge
  · have hle : a.nodes.length ≤ 1 := by omega
    rw [List.getElem?_eq_none hle] at h1
    cases h1
  · exact hge

/-- Total fuel-indexed DAG decoder; `decodeStk a h` uses `fuel = h + 1`. -/
def decodeFuel (nodes : List StackNode) : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, h =>
    match nodes[h]? with
    | none => []
    | some .empty => []
    | some (.consTrue p) => true :: decodeFuel nodes fuel p
    | some (.falseRun k p) => List.replicate (k + 1) false ++ decodeFuel nodes fuel p

/-- Exact canonical bit-stack decoder `decodeStk : StackArena → Nat → List Bool`. -/
def decodeStk (a : StackArena) (h : Nat) : List Bool :=
  decodeFuel a.nodes (h + 1) h

theorem decodeFuel_eq_of_gt {a : StackArena} (wf : a.WellFormed) {h fuel : Nat} (hf : h < fuel) :
    decodeFuel a.nodes fuel h = decodeStk a h := by
  induction h using Nat.strongRecOn generalizing fuel with
  | ind h ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold decodeStk
      simp only [decodeFuel]
      cases hget : a.nodes[h]? with
      | none => rfl
      | some node =>
        have hwfN := wf.2.2.2 h node hget
        cases node with
        | empty => rfl
        | consTrue p =>
          dsimp only
          have hp : p < h := hwfN.1
          congr 1
          have h1 := ih p hp (fuel := fuel') (by omega)
          have h2 := ih p hp (fuel := h) (by omega)
          exact h1.trans h2.symm
        | falseRun k p =>
          dsimp only
          have hp : p < h := hwfN.1
          congr 1
          have h1 := ih p hp (fuel := fuel') (by omega)
          have h2 := ih p hp (fuel := h) (by omega)
          exact h1.trans h2.symm

theorem decodeStk_empty {a : StackArena} {h : Nat} (hg : a.nodes[h]? = some .empty) :
    decodeStk a h = [] := by
  simp [decodeStk, decodeFuel, hg]

theorem decodeStk_consTrue {a : StackArena} (wf : a.WellFormed) {h p : Nat}
    (hg : a.nodes[h]? = some (.consTrue p)) :
    decodeStk a h = true :: decodeStk a p := by
  have hp : p < h := (wf.2.2.2 h (.consTrue p) hg).1
  unfold decodeStk
  simp only [decodeFuel, hg]
  congr 1
  exact decodeFuel_eq_of_gt wf hp

theorem decodeStk_falseRun {a : StackArena} (wf : a.WellFormed) {h k p : Nat}
    (hg : a.nodes[h]? = some (.falseRun k p)) :
    decodeStk a h = List.replicate (k + 1) false ++ decodeStk a p := by
  have hp : p < h := (wf.2.2.2 h (.falseRun k p) hg).1
  unfold decodeStk
  simp only [decodeFuel, hg]
  congr 1
  exact decodeFuel_eq_of_gt wf hp

theorem decodeStk_zero {a : StackArena} (wf : a.WellFormed) : decodeStk a 0 = [] :=
  decodeStk_empty wf.1

theorem decodeStk_one {a : StackArena} (wf : a.WellFormed) : decodeStk a 1 = [false] := by
  rw [decodeStk_falseRun wf wf.2.1, decodeStk_zero wf]; rfl

/-- **Persistence Theorem**: Extending a well-formed `StackArena` preserves ALL existing decoded stacks! -/
theorem decodeStk_of_prefix {a₁ a₂ : StackArena} (wf₁ : a₁.WellFormed) (wf₂ : a₂.WellFormed)
    (hpre : a₁.PrefixOf a₂) {h : Nat} (hh : h < a₁.nodes.length) :
    decodeStk a₂ h = decodeStk a₁ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    have hget : a₂.nodes[h]? = a₁.nodes[h]? := StackArena.prefixOf_getElem? hpre hh
    cases hg1 : a₁.nodes[h]? with
    | none => have := List.getElem?_eq_none_iff.mp hg1; omega
    | some node =>
      have hg2 : a₂.nodes[h]? = some node := hget.trans hg1
      have hwfN := wf₁.2.2.2 h node hg1
      cases node with
      | empty => rw [decodeStk_empty hg1, decodeStk_empty hg2]
      | consTrue p =>
        rw [decodeStk_consTrue wf₁ hg1, decodeStk_consTrue wf₂ hg2, ih p hwfN.1 (by omega)]
      | falseRun k p =>
        rw [decodeStk_falseRun wf₁ hg1, decodeStk_falseRun wf₂ hg2, ih p hwfN.1 (by omega)]

theorem decodeStk_eq_nil_iff {a : StackArena} (wf : a.WellFormed) {h : Nat} (hh : h < a.nodes.length) :
    decodeStk a h = [] ↔ h = 0 := by
  constructor
  · intro hnil
    cases hg : a.nodes[h]? with
    | none => have := List.getElem?_eq_none_iff.mp hg; omega
    | some node =>
      have hwfN := wf.2.2.2 h node hg
      cases node with
      | empty => exact hwfN
      | consTrue p => rw [decodeStk_consTrue wf hg] at hnil; cases hnil
      | falseRun k p =>
        rw [decodeStk_falseRun wf hg, List.replicate_succ] at hnil; cases hnil
  · intro h0; subst h0; exact decodeStk_zero wf

/-- **Exact Canonicality Theorem (`decodeStk_stripOnes`)**:
    Every handle in a well-formed `StackArena` decodes to an already-canonical `stripOnes` stack! -/
theorem decodeStk_stripOnes {a : StackArena} (wf : a.WellFormed) {h : Nat} (hh : h < a.nodes.length) :
    stripOnes (decodeStk a h) = decodeStk a h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases hg : a.nodes[h]? with
    | none => have := List.getElem?_eq_none_iff.mp hg; omega
    | some node =>
      have hwfN := wf.2.2.2 h node hg
      cases node with
      | empty => rw [decodeStk_empty hg]; rfl
      | consTrue p =>
        rw [decodeStk_consTrue wf hg]
        have hpLt : p < a.nodes.length := by omega
        have hpIH := ih p hwfN.1 hpLt
        have hpNe : decodeStk a p ≠ [] := fun h0 => hwfN.2 ((decodeStk_eq_nil_iff wf hpLt).mp h0)
        cases hdp : decodeStk a p with
        | nil => exact (hpNe hdp).elim
        | cons c cs =>
          rw [hdp] at hpIH
          simp only [stripOnes, hpIH]
      | falseRun k p =>
        rw [decodeStk_falseRun wf hg, stripOnes_replicate_false_append, ih p hwfN.1 (by omega)]

private theorem not_head_false_of_not_falseRun {a : StackArena} (wf : a.WellFormed)
    {p : Nat} {pn : StackNode} (hg : a.nodes[p]? = some pn) (hnf : pn.isFalseRun = false) :
    ∀ xs, decodeStk a p ≠ false :: xs := by
  intro xs heq
  cases pn with
  | empty => rw [decodeStk_empty hg] at heq; cases heq
  | consTrue q => rw [decodeStk_consTrue wf hg] at heq; cases heq
  | falseRun _ _ => simp [StackNode.isFalseRun] at hnf

private theorem replicate_false_append_inj {k₁ k₂ : Nat} {xs₁ xs₂ : List Bool}
    (h1 : ∀ t, xs₁ ≠ false :: t) (h2 : ∀ t, xs₂ ≠ false :: t)
    (heq : List.replicate k₁ false ++ xs₁ = List.replicate k₂ false ++ xs₂) :
    k₁ = k₂ ∧ xs₁ = xs₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => simpa using heq
    | succ k₂ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      exact (h1 _ heq).elim
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      exact (h2 _ heq.symm).elim
    | succ k₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      have ⟨hk, hx⟩ := ih heq
      exact ⟨congrArg Nat.succ hk, hx⟩

private theorem getElem?_inj_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} {x : α} (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a tl ih =>
    have ⟨hnot, htl⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        simp only [List.getElem?_cons_succ] at hj
        exact (hnot (List.mem_of_getElem? hj)).elim
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.getElem?_cons_succ] at hi
        exact (hnot (List.mem_of_getElem? hi)).elim
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact congrArg Nat.succ (ih htl hi hj)

/-- **EXACT CANONICAL DAG HANDLE INJECTIVITY (`decodeStk_inj`)**:
    Two handles in a well-formed hash-consed RLE `StackArena` decode to the same
    dyadic bit-stack IF AND ONLY IF they are the exact same `Nat` handle! -/
theorem decodeStk_inj {a : StackArena} (wf : a.WellFormed) {h₁ h₂ : Nat}
    (hh₁ : h₁ < a.nodes.length) (hh₂ : h₂ < a.nodes.length) :
    decodeStk a h₁ = decodeStk a h₂ ↔ h₁ = h₂ := by
  constructor
  · intro heq
    induction h₁ using Nat.strongRecOn generalizing h₂ with
    | ind h₁ ih =>
      cases hg₁ : a.nodes[h₁]? with
      | none => have := List.getElem?_eq_none_iff.mp hg₁; omega
      | some n₁ =>
        cases hg₂ : a.nodes[h₂]? with
        | none => have := List.getElem?_eq_none_iff.mp hg₂; omega
        | some n₂ =>
          have hw₁ := wf.2.2.2 h₁ n₁ hg₁
          have hw₂ := wf.2.2.2 h₂ n₂ hg₂
          cases n₁ with
          | empty =>
            rw [decodeStk_empty hg₁] at heq
            have h20 := (decodeStk_eq_nil_iff wf hh₂).mp heq.symm
            omega
          | consTrue p₁ =>
            cases n₂ with
            | empty =>
              rw [decodeStk_consTrue wf hg₁, decodeStk_empty hg₂] at heq; cases heq
            | falseRun k₂ p₂ =>
              rw [decodeStk_consTrue wf hg₁, decodeStk_falseRun wf hg₂, List.replicate_succ] at heq; cases heq
            | consTrue p₂ =>
              rw [decodeStk_consTrue wf hg₁, decodeStk_consTrue wf hg₂, List.cons.injEq] at heq
              have hp : p₁ = p₂ := ih p₁ hw₁.1 (by omega) (by omega) heq.2
              subst hp
              exact getElem?_inj_of_nodup wf.2.2.1 hg₁ hg₂
          | falseRun k₁ p₁ =>
            cases n₂ with
            | empty =>
              rw [decodeStk_falseRun wf hg₁, decodeStk_empty hg₂, List.replicate_succ] at heq; cases heq
            | consTrue p₂ =>
              rw [decodeStk_falseRun wf hg₁, decodeStk_consTrue wf hg₂, List.replicate_succ] at heq; cases heq
            | falseRun k₂ p₂ =>
              rw [decodeStk_falseRun wf hg₁, decodeStk_falseRun wf hg₂] at heq
              have hgp₁ : ∃ pn, a.nodes[p₁]? = some pn := by
                cases h : a.nodes[p₁]? with
                | none => have := List.getElem?_eq_none_iff.mp h; omega
                | some pn => exact ⟨pn, rfl⟩
              have hgp₂ : ∃ pn, a.nodes[p₂]? = some pn := by
                cases h : a.nodes[p₂]? with
                | none => have := List.getElem?_eq_none_iff.mp h; omega
                | some pn => exact ⟨pn, rfl⟩
              rcases hgp₁ with ⟨pn₁, hpn₁⟩
              rcases hgp₂ with ⟨pn₂, hpn₂⟩
              have hnf₁ := not_head_false_of_not_falseRun wf hpn₁ (hw₁.2 pn₁ hpn₁)
              have hnf₂ := not_head_false_of_not_falseRun wf hpn₂ (hw₂.2 pn₂ hpn₂)
              have ⟨hk, hdp⟩ := replicate_false_append_inj hnf₁ hnf₂ heq
              have hkEq : k₁ = k₂ := by omega
              have hp : p₁ = p₂ := ih p₁ hw₁.1 (by omega) (by omega) hdp
              subst hkEq; subst hp
              exact getElem?_inj_of_nodup wf.2.2.1 hg₁ hg₂
  · intro h; subst h; rfl

/-! ### 2.3 Persistent Hash-Consed Interning & `O(1)`-Allocation `PolMixOp` Evaluation -/

def findNodeAux (target : StackNode) (idx : Nat) : List StackNode → Option Nat
  | [] => none
  | x :: xs => if x == target then some idx else findNodeAux target (idx + 1) xs

def findNode (nodes : List StackNode) (target : StackNode) : Option Nat :=
  findNodeAux target 0 nodes

private theorem findNodeAux_some_spec (target : StackNode) (idx : Nat) (xs : List StackNode)
    {k : Nat} (h : findNodeAux target idx xs = some k) :
    idx ≤ k ∧ xs[k - idx]? = some target := by
  induction xs generalizing idx with
  | nil => simp [findNodeAux] at h
  | cons x tl ih =>
    simp only [findNodeAux] at h
    by_cases heq : x = target
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by simp⟩
    · have hne : (x == target) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hle, hget⟩ := ih (idx + 1) h
      refine ⟨by omega, ?_⟩
      have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

private theorem findNodeAux_none_spec (target : StackNode) (idx : Nat) (xs : List StackNode)
    (h : findNodeAux target idx xs = none) : target ∉ xs := by
  induction xs generalizing idx with
  | nil => simp
  | cons x tl ih =>
    simp only [findNodeAux] at h
    by_cases heq : x = target
    · subst heq; simp at h
    · have hne : (x == target) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact heq rfl
      · exact ih (idx + 1) h htl

theorem findNode_some_spec {nodes : List StackNode} {target : StackNode} {k : Nat}
    (h : findNode nodes target = some k) :
    k < nodes.length ∧ nodes[k]? = some target := by
  have ⟨_, hget⟩ := findNodeAux_some_spec target 0 nodes h
  simp only [Nat.sub_zero] at hget
  refine ⟨?_, hget⟩
  rcases Nat.lt_or_ge k nodes.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at hget; cases hget

theorem findNode_none_spec {nodes : List StackNode} {target : StackNode}
    (h : findNode nodes target = none) : target ∉ nodes :=
  findNodeAux_none_spec target 0 nodes h

theorem findNode_of_getElem?_nodup {nodes : List StackNode} (hnd : nodes.Nodup)
    {k : Nat} {target : StackNode} (hg : nodes[k]? = some target) :
    findNode nodes target = some k := by
  cases hf : findNode nodes target with
  | none => exact (findNode_none_spec hf (List.mem_of_getElem? hg)).elim
  | some j =>
    have ⟨_, hgj⟩ := findNode_some_spec hf
    exact congrArg some (getElem?_inj_of_nodup hnd hgj hg)

def StackArena.intern (a : StackArena) (node : StackNode) : StackArena × Nat :=
  match findNode a.nodes node with
  | some i => (a, i)
  | none => (⟨a.nodes ++ [node]⟩, a.nodes.length)

def StackNode.ValidFor (a : StackArena) : StackNode → Prop
  | .empty => False
  | .consTrue p => p < a.nodes.length ∧ p ≠ 0
  | .falseRun _ p => p < a.nodes.length ∧ ∀ pn, a.nodes[p]? = some pn → pn.isFalseRun = false

theorem StackArena.intern_spec {a : StackArena} (wf : a.WellFormed) {node : StackNode}
    (hvalid : node.ValidFor a) :
    let res := a.intern node
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 1 ∧
    res.2 < res.1.nodes.length ∧
    res.1.nodes[res.2]? = some node := by
  dsimp only
  unfold StackArena.intern
  cases hf : findNode a.nodes node with
  | some i =>
    dsimp only
    have ⟨hi, hget⟩ := findNode_some_spec hf
    exact ⟨wf, a.prefixOf_refl, by omega, hi, hget⟩
  | none =>
    dsimp only
    have hnot : node ∉ a.nodes := findNode_none_spec hf
    have hlen2 : 2 ≤ a.nodes.length := a.wf_len_ge_two wf
    have hpre : a.PrefixOf ⟨a.nodes ++ [node]⟩ := ⟨[node], rfl⟩
    have hnd : (a.nodes ++ [node]).Nodup := by
      rw [List.nodup_append]
      refine ⟨wf.2.2.1, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      intro hxy; subst hxy; exact hnot hx
    have hwf' : (⟨a.nodes ++ [node]⟩ : StackArena).WellFormed := by
      refine ⟨?_, ?_, hnd, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact wf.1
      · rw [List.getElem?_append_left (by omega)]; exact wf.2.1
      · intro i nd hget
        by_cases hi : i < a.nodes.length
        · rw [List.getElem?_append_left hi] at hget
          have hw := wf.2.2.2 i nd hget
          cases nd with
          | empty => exact hw
          | consTrue p => exact hw
          | falseRun k p =>
            refine ⟨hw.1, fun pn hpn => ?_⟩
            rw [List.getElem?_append_left (by omega)] at hpn
            exact hw.2 pn hpn
        · have hiEq : i = a.nodes.length := by
            rcases Nat.lt_or_ge i (a.nodes ++ [node]).length with hlt | hge
            · simp only [List.length_append, List.length_singleton] at hlt; omega
            · rw [List.getElem?_eq_none hge] at hget; cases hget
          subst hiEq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hget
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          cases node with
          | empty => exact hvalid.elim
          | consTrue p => exact hvalid
          | falseRun k p =>
            refine ⟨hvalid.1, fun pn hpn => ?_⟩
            rw [List.getElem?_append_left hvalid.1] at hpn
            exact hvalid.2 pn hpn
    refine ⟨hwf', hpre, by simp, by simp, ?_⟩
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- If `a.intern node = (a', idx)` and `a' ⊆ A` with `A.WellFormed`, then `A.intern node = (A, idx)`! -/
theorem StackArena.intern_hit_of_prefix {a A : StackArena} (wfA : A.WellFormed)
    {node : StackNode} (hpre : (a.intern node).1.PrefixOf A)
    (hget : (a.intern node).1.nodes[(a.intern node).2]? = some node)
    (hlt : (a.intern node).2 < (a.intern node).1.nodes.length) :
    A.intern node = (A, (a.intern node).2) := by
  have hgetA : A.nodes[(a.intern node).2]? = some node :=
    (StackArena.prefixOf_getElem? hpre hlt).trans hget
  have hfn := findNode_of_getElem?_nodup wfA.2.2.1 hgetA
  change (match findNode A.nodes node with | some i => (A, i) | none => _) = (A, (a.intern node).2)
  rw [hfn]

def arenaPushTrue (a : StackArena) (h : Nat) : StackArena × Nat :=
  if h == 0 then (a, 0)
  else a.intern (.consTrue h)

def arenaPushFalseRun (a : StackArena) (r h : Nat) : StackArena × Nat :=
  match r with
  | 0 => (a, h)
  | r' + 1 =>
    match a.nodes[h]? with
    | some (.falseRun k p) => a.intern (.falseRun (k + r' + 1) p)
    | _ => a.intern (.falseRun r' h)

def arenaPopBit (a : StackArena) (h : Nat) : StackArena × Option Bool × Nat :=
  match a.nodes[h]? with
  | some (.consTrue p) => (a, some true, p)
  | some (.falseRun 0 p) => (a, some false, p)
  | some (.falseRun (k + 1) p) =>
    let (a', h') := a.intern (.falseRun k p)
    (a', some false, h')
  | _ => (a, none, 0)

def arenaApplyStepFwd (a : StackArena) (m slot h : Nat) : StackArena × Nat × Nat :=
  if slot < m then (a, slot, h)
  else if slot == m then
    let (a', ob, h') := arenaPopBit a h
    match ob with
    | none => (a', m + 1, 0)
    | some false => (a', m, h')
    | some true => (a', m + 1, h')
  else (a, slot + 1, h)

def arenaApplyStepBwdIter (a : StackArena) (m k slot h : Nat) : StackArena × Nat × Nat :=
  if slot < m then (a, slot, h)
  else if slot == m then
    let (a', h') := arenaPushFalseRun a k h
    (a', m, h')
  else if k < slot - m then
    (a, slot - k, h)
  else
    let (a1, h1) := arenaPushTrue a h
    let (a2, h2) := arenaPushFalseRun a1 (k - (slot - m)) h1
    (a2, m, h2)

/-- Exact persistent `PolMixOp` evaluator on `StackArena` (at most `2` new DAG nodes per op!). -/
def arenaApplyOp (a : StackArena) (op : PolMixOp) (slot h : Nat) : StackArena × Nat × Nat :=
  match op with
  | .id => (a, slot, h)
  | .bshift m => arenaApplyStepFwd a m slot h
  | .bshiftInv m k => arenaApplyStepBwdIter a m k slot h
  | .pushBit false =>
    let (a', h') := arenaPushFalseRun a 1 h
    (a', slot, h')
  | .pushBit true =>
    let (a', h') := arenaPushTrue a h
    (a', slot, h')
  | .popBit =>
    let (a', _, h') := arenaPopBit a h
    (a', slot, h')
  | .shiftPush m b =>
    let (a1, s1, h1) := arenaApplyStepFwd a m slot h
    let (a2, h2) := if b then arenaPushTrue a1 h1 else arenaPushFalseRun a1 1 h1
    (a2, s1, h2)

/-- Read-only arena lookup used by the live upstream `S8S10.Implementation` (`candW2CompPolMix arena`):
    hits `arena` exactly whenever `arena` already contains the target DAG node, and otherwise stays
    safely bounded by `h`! -/
def arenaLookupOp (a : StackArena) (op : PolMixOp) (slot h : Nat) : Nat × Nat :=
  let (_, slot', h') := arenaApplyOp a op slot h
  if h' < a.nodes.length then (slot', h')
  else (slot', h)

theorem arenaPushTrue_spec {a : StackArena} (wf : a.WellFormed) {h : Nat} (hh : h < a.nodes.length) :
    let res := arenaPushTrue a h
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 1 ∧
    res.2 < res.1.nodes.length ∧
    decodeStk res.1 res.2 = stripOnes (true :: decodeStk a h) := by
  unfold arenaPushTrue
  by_cases h0 : h = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨wf, a.prefixOf_refl, by omega, by have := a.wf_len_ge_two wf; omega, ?_⟩
    rw [decodeStk_zero wf]; rfl
  · have hne : (h == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hs := a.intern_spec wf (node := .consTrue h) ⟨hh, h0⟩
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
    rw [decodeStk_consTrue hs.1 hs.2.2.2.2, decodeStk_of_prefix wf hs.1 hs.2.1 hh]
    have hcanon := decodeStk_stripOnes wf hh
    have hnonnil : decodeStk a h ≠ [] := fun hn => h0 ((decodeStk_eq_nil_iff wf hh).mp hn)
    cases hd : decodeStk a h with
    | nil => exact (hnonnil hd).elim
    | cons c cs =>
      rw [hd] at hcanon
      simp only [stripOnes, hcanon]

private theorem replicate_append_eq {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

theorem arenaPushFalseRun_spec {a : StackArena} (wf : a.WellFormed) (r : Nat) {h : Nat}
    (hh : h < a.nodes.length) :
    let res := arenaPushFalseRun a r h
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 1 ∧
    res.2 < res.1.nodes.length ∧
    decodeStk res.1 res.2 = List.replicate r false ++ decodeStk a h := by
  cases r with
  | zero =>
    dsimp only [arenaPushFalseRun]
    exact ⟨wf, a.prefixOf_refl, by omega, hh, by simp⟩
  | succ r' =>
    dsimp only [arenaPushFalseRun]
    cases hg : a.nodes[h]? with
    | none => have := List.getElem?_eq_none_iff.mp hg; omega
    | some node =>
      have hw := wf.2.2.2 h node hg
      cases node with
      | falseRun k p =>
        dsimp only
        have hs := a.intern_spec wf (node := .falseRun (k + r' + 1) p) ⟨by omega, hw.2⟩
        refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
        rw [decodeStk_falseRun hs.1 hs.2.2.2.2, decodeStk_of_prefix wf hs.1 hs.2.1 (by omega),
            decodeStk_falseRun wf hg, ← List.append_assoc, replicate_append_eq]
        congr 2; omega
      | empty =>
        dsimp only
        have hs := a.intern_spec wf (node := .falseRun r' h) ⟨hh, fun pn hpn => by
          rw [hg] at hpn; cases hpn; rfl⟩
        refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
        rw [decodeStk_falseRun hs.1 hs.2.2.2.2, decodeStk_of_prefix wf hs.1 hs.2.1 hh]
      | consTrue p =>
        dsimp only
        have hs := a.intern_spec wf (node := .falseRun r' h) ⟨hh, fun pn hpn => by
          rw [hg] at hpn; cases hpn; rfl⟩
        refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
        rw [decodeStk_falseRun hs.1 hs.2.2.2.2, decodeStk_of_prefix wf hs.1 hs.2.1 hh]

theorem arenaPopBit_spec {a : StackArena} (wf : a.WellFormed) {h : Nat} (hh : h < a.nodes.length) :
    let res := arenaPopBit a h
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 1 ∧
    res.2.2 < res.1.nodes.length ∧
    match decodeStk a h with
    | [] => res.2.1 = none ∧ res.2.2 = 0
    | b :: rest => res.2.1 = some b ∧ decodeStk res.1 res.2.2 = rest := by
  dsimp only [arenaPopBit]
  cases hg : a.nodes[h]? with
  | none => have := List.getElem?_eq_none_iff.mp hg; omega
  | some node =>
    have hw := wf.2.2.2 h node hg
    cases node with
    | empty =>
      dsimp only
      refine ⟨wf, a.prefixOf_refl, by omega, by have := a.wf_len_ge_two wf; omega, ?_⟩
      rw [decodeStk_empty hg]; exact ⟨rfl, rfl⟩
    | consTrue p =>
      dsimp only
      refine ⟨wf, a.prefixOf_refl, by omega, by omega, ?_⟩
      rw [decodeStk_consTrue wf hg]; exact ⟨rfl, rfl⟩
    | falseRun k p =>
      cases k with
      | zero =>
        dsimp only
        refine ⟨wf, a.prefixOf_refl, by omega, by omega, ?_⟩
        rw [decodeStk_falseRun wf hg]; simp
      | succ k' =>
        dsimp only
        have hs := a.intern_spec wf (node := .falseRun k' p) ⟨by omega, hw.2⟩
        refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
        rw [decodeStk_falseRun wf hg, List.replicate_succ, List.cons_append]
        refine ⟨rfl, ?_⟩
        rw [decodeStk_falseRun hs.1 hs.2.2.2.2, decodeStk_of_prefix wf hs.1 hs.2.1 (by omega)]

theorem arenaApplyStepFwd_spec {a : StackArena} (wf : a.WellFormed) (m slot : Nat) {h : Nat}
    (hh : h < a.nodes.length) :
    let res := arenaApplyStepFwd a m slot h
    let pt := evalStepFwd m ⟨slot, decodeStk a h, decodeStk_stripOnes wf hh⟩
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 1 ∧
    res.2.2 < res.1.nodes.length ∧
    res.2.1 = pt.slot ∧
    decodeStk res.1 res.2.2 = pt.stk := by
  dsimp only
  unfold arenaApplyStepFwd evalStepFwd
  by_cases hlt : slot < m
  · simp only [hlt, ↓reduceIte]
    exact ⟨wf, a.prefixOf_refl, by omega, hh, trivial, trivial⟩
  · by_cases heq : slot = m
    · subst slot
      have hbeq : (m == m) = true := beq_self_eq_true m
      simp only [hlt, hbeq, ↓reduceIte]
      have hp := arenaPopBit_spec wf hh
      dsimp only at hp ⊢
      rcases hp with ⟨wf', hpre, hlen, hh', hmatch⟩
      cases hd : decodeStk a h with
      | nil =>
        rw [hd] at hmatch; rcases hmatch with ⟨hob, hz⟩
        rw [hob]
        dsimp only
        refine ⟨wf', hpre, hlen, by have := StackArena.wf_len_ge_two wf'; omega, rfl, ?_⟩
        rw [decodeStk_zero wf']; rfl
      | cons b rest =>
        rw [hd] at hmatch; rcases hmatch with ⟨hob, hdec⟩
        rw [hob]
        have hcan := decodeStk_stripOnes wf hh
        rw [hd] at hcan
        have hrest : stripOnes rest = rest := stripOnes_tail_of_canon hcan
        cases b with
        | false =>
          dsimp only
          exact ⟨wf', hpre, hlen, hh', rfl, by simpa [CanonPoint.mkCanon, hrest] using hdec⟩
        | true =>
          dsimp only
          exact ⟨wf', hpre, hlen, hh', rfl, by simpa [CanonPoint.mkCanon, hrest] using hdec⟩
    · have hbeq : (slot == m) = false := beq_false_of_ne heq
      simp only [hlt, heq, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wf, a.prefixOf_refl, by omega, hh, trivial, trivial⟩

theorem arenaApplyStepBwdIter_spec {a : StackArena} (wf : a.WellFormed) (m k slot : Nat) {h : Nat}
    (hh : h < a.nodes.length) :
    let res := arenaApplyStepBwdIter a m k slot h
    let pt := iterStepBwd m k ⟨slot, decodeStk a h, decodeStk_stripOnes wf hh⟩
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 2 ∧
    res.2.2 < res.1.nodes.length ∧
    res.2.1 = pt.slot ∧
    decodeStk res.1 res.2.2 = pt.stk := by
  dsimp only
  rw [iterStepBwd_closed_form]
  unfold arenaApplyStepBwdIter
  by_cases hlt : slot < m
  · simp only [hlt, ↓reduceIte]
    exact ⟨wf, a.prefixOf_refl, by omega, hh, trivial, trivial⟩
  · by_cases heq : slot = m
    · subst slot
      have hbeq : (m == m) = true := beq_self_eq_true m
      simp only [hlt, hbeq, ↓reduceIte]
      have hf := arenaPushFalseRun_spec wf k hh
      refine ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, rfl, ?_⟩
      rw [hf.2.2.2.2]
      simp [CanonPoint.mkCanon, stripOnes_replicate_false_append, decodeStk_stripOnes wf hh]
    · have hbeq : (slot == m) = false := beq_false_of_ne heq
      simp only [hlt, heq, hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k < slot - m
      · simp only [hk, ↓reduceIte]
        exact ⟨wf, a.prefixOf_refl, by omega, hh, trivial, trivial⟩
      · simp only [hk, ↓reduceIte]
        have h1 := arenaPushTrue_spec wf hh
        have h2 := arenaPushFalseRun_spec h1.1 (k - (slot - m)) h1.2.2.2.1
        refine ⟨h2.1, a.prefixOf_trans h1.2.1 h2.2.1, by omega, h2.2.2.2.1, rfl, ?_⟩
        rw [h2.2.2.2.2, h1.2.2.2.2]
        simp only [CanonPoint.mkCanon, stripOnes_replicate_false_append]
        cases hd : decodeStk a h with
        | nil => simp [stripOnes]
        | cons b bs => rfl

private theorem evalPopBit_slot (x : CanonPoint) : (evalPopBit x).slot = x.slot := by
  rcases x with ⟨s, stk, hc⟩
  cases stk <;> rfl

private theorem evalPopBit_stk (x : CanonPoint) :
    (evalPopBit x).stk = match x.stk with | [] => [] | _ :: rest => rest := by
  rcases x with ⟨s, stk, hc⟩
  cases stk with
  | nil => rfl
  | cons b rest =>
    have hrest := stripOnes_tail_of_canon hc
    simp [evalPopBit, CanonPoint.mkCanon, hrest]

/-- **Main Arena Evaluator Specification (`arenaApplyOp_spec`)**:
    For EVERY `op : PolMixOp`, `slot`, and valid handle `h < a.nodes.length`:
    - `a'` is `WellFormed`, extends `a`, and adds **AT MOST 2 NODES** (`a'.nodes.length ≤ a.nodes.length + 2`),
    - `(slot', decodeStk a' h')` matches Track 31G's `op.applyDyadic slot (decodeStk a h)` EXACTLY! -/
theorem arenaApplyOp_spec {a : StackArena} (wf : a.WellFormed) (op : PolMixOp) (slot : Nat)
    {h : Nat} (hh : h < a.nodes.length) :
    let res := arenaApplyOp a op slot h
    let dy := op.applyDyadic slot (decodeStk a h)
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 2 ∧
    res.2.2 < res.1.nodes.length ∧
    res.2.1 = dy.1 ∧
    decodeStk res.1 res.2.2 = dy.2 := by
  dsimp only
  have hcanon : CanonPoint.mkCanon slot (decodeStk a h) = ⟨slot, decodeStk a h, decodeStk_stripOnes wf hh⟩ :=
    canonPoint_ext rfl (decodeStk_stripOnes wf hh)
  cases op with
  | id =>
    simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, hcanon]
    exact ⟨wf, a.prefixOf_refl, by omega, hh, trivial, trivial⟩
  | bshift m =>
    simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, hcanon]
    have hs := arenaApplyStepFwd_spec wf m slot hh
    exact ⟨hs.1, hs.2.1, by omega, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  | bshiftInv m k =>
    simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, polMixRope_iterInvShift_eval, hcanon]
    exact arenaApplyStepBwdIter_spec wf m k slot hh
  | pushBit b =>
    cases b with
    | false =>
      simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, evalPushBit, hcanon]
      have hf := arenaPushFalseRun_spec wf 1 hh
      refine ⟨hf.1, hf.2.1, by omega, hf.2.2.2.1, rfl, ?_⟩
      rw [hf.2.2.2.2]
      simp [CanonPoint.mkCanon, stripOnes, decodeStk_stripOnes wf hh]
    | true =>
      simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, evalPushBit, hcanon]
      have ht := arenaPushTrue_spec wf hh
      exact ⟨ht.1, ht.2.1, by omega, ht.2.2.2.1, rfl, ht.2.2.2.2⟩
  | popBit =>
    simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, hcanon]
    have hp := arenaPopBit_spec wf hh
    dsimp only at hp ⊢
    rcases hp with ⟨wf', hpre, hlen, hh', hmatch⟩
    refine ⟨wf', hpre, by omega, hh',
      (evalPopBit_slot ⟨slot, decodeStk a h, decodeStk_stripOnes wf hh⟩).symm, ?_⟩
    rw [evalPopBit_stk]
    dsimp only
    cases hd : decodeStk a h with
    | nil => rw [hd] at hmatch; rw [hmatch.2, decodeStk_zero wf']
    | cons b rest => rw [hd] at hmatch; exact hmatch.2
  | shiftPush m b =>
    simp only [arenaApplyOp, PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, evalPushBit, hcanon]
    have hs := arenaApplyStepFwd_spec wf m slot hh
    rcases hfwd : arenaApplyStepFwd a m slot h with ⟨a1, s1, h1⟩
    rw [hfwd] at hs
    dsimp only at hs ⊢
    rcases hs with ⟨wf1, hpre1, hlen1, hh1, hs1, hdec1⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf := arenaPushFalseRun_spec wf1 1 hh1
      dsimp only at hf ⊢
      refine ⟨hf.1, a.prefixOf_trans hpre1 hf.2.1, by omega, hf.2.2.2.1, hs1, ?_⟩
      rw [hf.2.2.2.2, hdec1]
      simp [CanonPoint.mkCanon, stripOnes, (evalStepFwd m ⟨slot, decodeStk a h, decodeStk_stripOnes wf hh⟩).canon]
    | true =>
      simp only [↓reduceIte]
      have ht := arenaPushTrue_spec wf1 hh1
      dsimp only at ht ⊢
      refine ⟨ht.1, a.prefixOf_trans hpre1 ht.2.1, by omega, ht.2.2.2.1, hs1, ?_⟩
      rw [ht.2.2.2.2, hdec1]; rfl

/-- Slot bound for `arenaApplyOp` (unconditional, even on arbitrary handles without `WellFormed`!):
    `slot' ≤ slot + 1` ALWAYS! -/
theorem arenaApplyOp_slot_le (a : StackArena) (op : PolMixOp) (slot h : Nat) :
    (arenaApplyOp a op slot h).2.1 ≤ slot + 1 := by
  have hFwd : ∀ m s hh, (arenaApplyStepFwd a m s hh).2.1 ≤ s + 1 := by
    intro m s hh
    unfold arenaApplyStepFwd
    by_cases h1 : s < m
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : s = m
      · subst h2
        simp only [h1, beq_self_eq_true, ↓reduceIte]
        cases (arenaPopBit a hh).2.1 with
        | none => dsimp only; omega
        | some b => cases b <;> (dsimp only; omega)
      · have hne : (s == m) = false := beq_false_of_ne h2
        simp only [h1, hne, Bool.false_eq_true, ↓reduceIte]; omega
  cases op with
  | id => exact Nat.le_succ slot
  | bshift m => exact hFwd m slot h
  | bshiftInv m k =>
    simp only [arenaApplyOp, arenaApplyStepBwdIter]
    by_cases h1 : slot < m
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : slot = m
      · subst h2; simp only [h1, beq_self_eq_true, ↓reduceIte]; omega
      · have hne : (slot == m) = false := beq_false_of_ne h2
        simp only [h1, hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k < slot - m
        · simp only [hk, ↓reduceIte]; omega
        · simp only [hk, ↓reduceIte]; omega
  | pushBit b => cases b <;> (simp only [arenaApplyOp]; omega)
  | popBit => simp only [arenaApplyOp]; omega
  | shiftPush m b =>
    have := hFwd m slot h
    cases b <;> (simp only [arenaApplyOp]; omega)

/-- Bounds for `arenaLookupOp`: ALWAYS `slot' ≤ slot + 1` and `h' ≤ max a.nodes.length h`! -/
theorem arenaLookupOp_bounds (a : StackArena) (op : PolMixOp) (slot h : Nat) :
    (arenaLookupOp a op slot h).1 ≤ slot + 1 ∧
    (arenaLookupOp a op slot h).2 ≤ max a.nodes.length h := by
  have hs := arenaApplyOp_slot_le a op slot h
  unfold arenaLookupOp
  dsimp only
  split
  · exact ⟨hs, by omega⟩
  · exact ⟨hs, by omega⟩

/-- Exact hit lemmas: when `a' ⊆ A` (`A.WellFormed`), `A` computes the EXACT same result as `a`
    with ZERO new allocations! -/
private theorem arenaPushTrue_hit_of_prefix {a A : StackArena} (wf : a.WellFormed) (wfA : A.WellFormed)
    {h : Nat} (hh : h < a.nodes.length) (hpre : (arenaPushTrue a h).1.PrefixOf A) :
    arenaPushTrue A h = (A, (arenaPushTrue a h).2) := by
  unfold arenaPushTrue at hpre ⊢
  by_cases h0 : h = 0
  · subst h0; simp
  · have hne : (h == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
    have hs := a.intern_spec wf (node := .consTrue h) ⟨hh, h0⟩
    exact StackArena.intern_hit_of_prefix wfA hpre hs.2.2.2.2 hs.2.2.2.1

private theorem arenaPushFalseRun_hit_of_prefix {a A : StackArena} (wf : a.WellFormed) (wfA : A.WellFormed)
    (r : Nat) {h : Nat} (hh : h < a.nodes.length) (hpre : (arenaPushFalseRun a r h).1.PrefixOf A) :
    arenaPushFalseRun A r h = (A, (arenaPushFalseRun a r h).2) := by
  cases r with
  | zero => rfl
  | succ r' =>
    have hf := arenaPushFalseRun_spec wf (r' + 1) hh
    have hpreA : a.PrefixOf A := a.prefixOf_trans hf.2.1 hpre
    have hgetA : A.nodes[h]? = a.nodes[h]? := StackArena.prefixOf_getElem? hpreA hh
    unfold arenaPushFalseRun at hpre ⊢
    rw [hgetA]
    cases hg : a.nodes[h]? with
    | none => have := List.getElem?_eq_none_iff.mp hg; omega
    | some node =>
      rw [hg] at hpre
      have hw := wf.2.2.2 h node hg
      cases node with
      | falseRun k p =>
        have hs := a.intern_spec wf (node := .falseRun (k + r' + 1) p) ⟨by omega, hw.2⟩
        exact StackArena.intern_hit_of_prefix wfA hpre hs.2.2.2.2 hs.2.2.2.1
      | empty =>
        have hs := a.intern_spec wf (node := .falseRun r' h) ⟨hh, fun pn hpn => by rw [hg] at hpn; cases hpn; rfl⟩
        exact StackArena.intern_hit_of_prefix wfA hpre hs.2.2.2.2 hs.2.2.2.1
      | consTrue p =>
        have hs := a.intern_spec wf (node := .falseRun r' h) ⟨hh, fun pn hpn => by rw [hg] at hpn; cases hpn; rfl⟩
        exact StackArena.intern_hit_of_prefix wfA hpre hs.2.2.2.2 hs.2.2.2.1

private theorem arenaPopBit_hit_of_prefix {a A : StackArena} (wf : a.WellFormed) (wfA : A.WellFormed)
    {h : Nat} (hh : h < a.nodes.length) (hpre : (arenaPopBit a h).1.PrefixOf A) :
    arenaPopBit A h = (A, (arenaPopBit a h).2) := by
  have hp := arenaPopBit_spec wf hh
  have hpreA : a.PrefixOf A := a.prefixOf_trans hp.2.1 hpre
  have hgetA : A.nodes[h]? = a.nodes[h]? := StackArena.prefixOf_getElem? hpreA hh
  unfold arenaPopBit at hpre ⊢
  rw [hgetA]
  cases hg : a.nodes[h]? with
  | none => have := List.getElem?_eq_none_iff.mp hg; omega
  | some node =>
    rw [hg] at hpre
    have hw := wf.2.2.2 h node hg
    cases node with
    | empty => rfl
    | consTrue p => rfl
    | falseRun k p =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hs := a.intern_spec wf (node := .falseRun k' p) ⟨by omega, hw.2⟩
        have hhit := StackArena.intern_hit_of_prefix wfA hpre hs.2.2.2.2 hs.2.2.2.1
        dsimp only at hhit ⊢
        rw [hhit]

private theorem arenaApplyStepFwd_hit_of_prefix {a A : StackArena} (wf : a.WellFormed) (wfA : A.WellFormed)
    (m slot : Nat) {h : Nat} (hh : h < a.nodes.length)
    (hpre : (arenaApplyStepFwd a m slot h).1.PrefixOf A) :
    arenaApplyStepFwd A m slot h = (A, (arenaApplyStepFwd a m slot h).2) := by
  unfold arenaApplyStepFwd at hpre ⊢
  by_cases hlt : slot < m
  · simp [hlt]
  · by_cases heq : slot == m
    · simp only [hlt, heq, ↓reduceIte] at hpre ⊢
      have hpopPre : (arenaPopBit a h).1.PrefixOf A := by
        cases h2 : (arenaPopBit a h).2.1 with
        | none => simpa [h2] using hpre
        | some b => cases b <;> simpa [h2] using hpre
      have hhit := arenaPopBit_hit_of_prefix wf wfA hh hpopPre
      rw [hhit]
      cases (arenaPopBit a h).2.1 with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [hlt, heq]

/-- **Exact Lookup Hit Theorem (`arenaLookupOp_of_prefix`)**:
    Whenever `(arenaApplyOp a op slot h).1` is a prefix of a well-formed `A`,
    read-only `arenaLookupOp A op slot h` returns the EXACT `(slot', h')` computed by `arenaApplyOp`! -/
theorem arenaLookupOp_of_prefix {a A : StackArena} (wf : a.WellFormed) (wfA : A.WellFormed)
    (op : PolMixOp) (slot : Nat) {h : Nat} (hh : h < a.nodes.length)
    (hpre : (arenaApplyOp a op slot h).1.PrefixOf A) :
    arenaLookupOp A op slot h = (arenaApplyOp a op slot h).2 := by
  have hspec := arenaApplyOp_spec wf op slot hh
  have hltA : (arenaApplyOp a op slot h).2.2 < A.nodes.length :=
    Nat.lt_of_lt_of_le hspec.2.2.2.1 (StackArena.prefixOf_len_le hpre)
  have hEq : arenaApplyOp A op slot h = (A, (arenaApplyOp a op slot h).2) := by
    cases op with
    | id => rfl
    | bshift m => exact arenaApplyStepFwd_hit_of_prefix wf wfA m slot hh hpre
    | bshiftInv m k =>
      unfold arenaApplyOp arenaApplyStepBwdIter at hpre ⊢
      by_cases hlt : slot < m
      · simp [hlt]
      · by_cases heq : slot == m
        · simp only [hlt, heq, ↓reduceIte] at hpre ⊢
          rw [arenaPushFalseRun_hit_of_prefix wf wfA k hh hpre]
        · simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte] at hpre ⊢
          by_cases hk : k < slot - m
          · simp [hk]
          · simp only [hk, ↓reduceIte] at hpre ⊢
            have h1 := arenaPushTrue_spec wf hh
            have h2 := arenaPushFalseRun_spec h1.1 (k - (slot - m)) h1.2.2.2.1
            have hpre1 : (arenaPushTrue a h).1.PrefixOf A := StackArena.prefixOf_trans h2.2.1 hpre
            rw [arenaPushTrue_hit_of_prefix wf wfA hh hpre1]
            dsimp only
            rw [arenaPushFalseRun_hit_of_prefix h1.1 wfA (k - (slot - m)) h1.2.2.2.1 hpre]
    | pushBit b =>
      cases b with
      | false =>
        simp only [arenaApplyOp] at hpre ⊢
        rw [arenaPushFalseRun_hit_of_prefix wf wfA 1 hh hpre]
      | true =>
        simp only [arenaApplyOp] at hpre ⊢
        rw [arenaPushTrue_hit_of_prefix wf wfA hh hpre]
    | popBit =>
      simp only [arenaApplyOp] at hpre ⊢
      rw [arenaPopBit_hit_of_prefix wf wfA hh hpre]
    | shiftPush m b =>
      simp only [arenaApplyOp] at hpre ⊢
      have hs := arenaApplyStepFwd_spec wf m slot hh
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        have hf := arenaPushFalseRun_spec hs.1 1 hs.2.2.2.1
        have hpre1 : (arenaApplyStepFwd a m slot h).1.PrefixOf A := StackArena.prefixOf_trans hf.2.1 hpre
        rw [arenaApplyStepFwd_hit_of_prefix wf wfA m slot hh hpre1]
        dsimp only
        rw [arenaPushFalseRun_hit_of_prefix hs.1 wfA 1 hs.2.2.2.1 hpre]
      | true =>
        simp only [↓reduceIte] at hpre ⊢
        have ht := arenaPushTrue_spec hs.1 hs.2.2.2.1
        have hpre1 : (arenaApplyStepFwd a m slot h).1.PrefixOf A := StackArena.prefixOf_trans ht.2.1 hpre
        rw [arenaApplyStepFwd_hit_of_prefix wf wfA m slot hh hpre1]
        dsimp only
        rw [arenaPushTrue_hit_of_prefix hs.1 wfA hs.2.2.2.1 hpre]
  unfold arenaLookupOp
  rw [hEq]
  simp only [hltA, ↓reduceIte]

/-! ### 2.4 Injective `StackNode` Bit-Encoding & `O((1 + u) log(2 + n + u))` Arena Storage Cost -/

def encDelim (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true, b]) ++ [false]

theorem encDelim_length (bs : List Bool) : (encDelim bs).length = 2 * bs.length + 1 := by
  unfold encDelim
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

theorem encDelim_prefix_inj {bs₁ bs₂ r₁ r₂ : List Bool}
    (h : encDelim bs₁ ++ r₁ = encDelim bs₂ ++ r₂) : bs₁ = bs₂ ∧ r₁ = r₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => simp only [encDelim, List.flatMap_nil, List.nil_append, List.cons_append, List.cons.injEq, true_and] at h; exact ⟨rfl, h⟩
    | cons b₂ t₂ => simp [encDelim] at h
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp [encDelim] at h
    | cons b₂ t₂ =>
      simp only [encDelim, List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
      have ⟨ht, hr⟩ := ih h.2
      exact ⟨by rw [h.1, ht], hr⟩

def encodeStackNode : StackNode → List Bool
  | .empty => [false, false]
  | .consTrue p => [false, true] ++ BitEncoding.natBits p
  | .falseRun k p => [true, false] ++ encDelim (BitEncoding.natBits k) ++ BitEncoding.natBits p

theorem encodeStackNode_inj : Function.Injective encodeStackNode := by
  intro a b h
  cases a <;> cases b <;> simp only [encodeStackNode, List.cons_append, List.nil_append, List.cons.injEq] at h
  · rfl
  · cases h.2.1
  · cases h.1
  · cases h.2.1
  · exact congrArg StackNode.consTrue (BitEncoding.natBinary.injective h.2.2)
  · cases h.1
  · cases h.1
  · cases h.1
  · have ⟨hk, hp⟩ := encDelim_prefix_inj h.2.2
    rw [BitEncoding.natBinary.injective hk, BitEncoding.natBinary.injective hp]

def stackNodeEnc : BitEncoding StackNode where
  encode := encodeStackNode
  injective := encodeStackNode_inj

/-- Total bit-storage cost of the entire persistent `StackArena` table. -/
def StackArena.totalBits (a : StackArena) : Nat :=
  (a.nodes.map stackNodeEnc.width).sum

theorem stackNodeEnc_width_le (nd : StackNode) :
    stackNodeEnc.width nd ≤
      2 * (Nat.log2 (2 + nd.runLen) + 1) + (Nat.log2 (2 + nd.maxParent) + 1) + 3 := by
  cases nd with
  | empty => simp [BitEncoding.width, stackNodeEnc, encodeStackNode]
  | consTrue p =>
    have hp := natBits_length_le_log2 p
    simp only [BitEncoding.width, stackNodeEnc, encodeStackNode, StackNode.runLen, StackNode.maxParent,
      List.length_append, List.length_cons, List.length_nil]
    omega
  | falseRun k p =>
    have hk := natBits_length_le_log2 k
    have hp := natBits_length_le_log2 p
    simp only [BitEncoding.width, stackNodeEnc, encodeStackNode, StackNode.runLen, StackNode.maxParent,
      List.length_append, List.length_cons, List.length_nil, encDelim_length]
    omega

/-- Maximum `falseRun` counter stored anywhere in `a`. -/
def StackArena.maxRunLen (a : StackArena) : Nat :=
  (a.nodes.map StackNode.runLen).foldr max 0

private theorem runLen_le_maxRunLen {a : StackArena} {nd : StackNode} (hmem : nd ∈ a.nodes) :
    nd.runLen ≤ a.maxRunLen := by
  rcases a with ⟨xs⟩
  unfold StackArena.maxRunLen
  dsimp only at hmem ⊢
  induction xs with
  | nil => cases hmem
  | cons x tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.map_cons, List.foldr_cons]; omega
    · have := ih htl; simp only [List.map_cons, List.foldr_cons]; omega

theorem StackArena.totalBits_le {a : StackArena} (wf : a.WellFormed) :
    a.totalBits ≤
      a.nodes.length * (2 * (Nat.log2 (2 + a.maxRunLen) + 1) + (Nat.log2 (2 + a.nodes.length) + 1) + 3) := by
  have hEntry : ∀ nd ∈ a.nodes,
      nd.runLen ≤ a.maxRunLen ∧ nd.maxParent ≤ a.nodes.length := by
    intro nd hmem
    refine ⟨runLen_le_maxRunLen hmem, ?_⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hget' : a.nodes[i]? = some nd := by simp [hi, hget]
    have hw := wf.2.2.2 i nd hget'
    cases nd with
    | empty => simp [StackNode.maxParent]
    | consTrue p => simp only [StackNode.maxParent]; omega
    | falseRun _ p => simp only [StackNode.maxParent]; omega
  unfold StackArena.totalBits
  let B := 2 * (Nat.log2 (2 + a.maxRunLen) + 1) + (Nat.log2 (2 + a.nodes.length) + 1) + 3
  have hAll : ∀ xs : List StackNode, (∀ nd ∈ xs, stackNodeEnc.width nd ≤ B) →
      (xs.map stackNodeEnc.width).sum ≤ xs.length * B := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hxs x List.mem_cons_self
      have htl := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      omega
  refine hAll a.nodes (fun nd hmem => ?_)
  have ⟨hr, hp⟩ := hEntry nd hmem
  have hw := stackNodeEnc_width_le nd
  have hlr := log2_mono (a := 2 + nd.runLen) (b := 2 + a.maxRunLen) (by omega)
  have hlp := log2_mono (a := 2 + nd.maxParent) (b := 2 + a.nodes.length) (by omega)
  dsimp only [B]; omega

/-- Per-op `maxRunLen` growth bound: `arenaApplyOp` grows `maxRunLen` by at most `op.shiftAmount + 1`! -/
private theorem maxRunLen_intern_le (a : StackArena) (nd : StackNode) :
    (a.intern nd).1.maxRunLen ≤ max a.maxRunLen nd.runLen := by
  unfold StackArena.intern
  cases findNode a.nodes nd with
  | some _ => exact Nat.le_max_left _ _
  | none =>
    unfold StackArena.maxRunLen
    have hApp : ∀ xs : List StackNode,
        ((xs ++ [nd]).map StackNode.runLen).foldr max 0 =
          max ((xs.map StackNode.runLen).foldr max 0) nd.runLen := by
      intro xs
      induction xs with
      | nil => simp
      | cons x tl ih => simp only [List.cons_append, List.map_cons, List.foldr_cons, ih]; omega
    rw [hApp]; exact Nat.le_refl _

theorem arenaApplyOp_maxRunLen_le (a : StackArena) (op : PolMixOp) (slot h : Nat) :
    (arenaApplyOp a op slot h).1.maxRunLen ≤ a.maxRunLen + op.shiftAmount + 1 := by
  have hTrue : ∀ a0 h0, (arenaPushTrue a0 h0).1.maxRunLen ≤ a0.maxRunLen := by
    intro a0 h0; unfold arenaPushTrue
    split
    · exact Nat.le_refl _
    · have := maxRunLen_intern_le a0 (.consTrue h0); simp [StackNode.runLen] at this; omega
  have hFalse : ∀ a0 r h0, (arenaPushFalseRun a0 r h0).1.maxRunLen ≤ a0.maxRunLen + r := by
    intro a0 r h0
    cases r with
    | zero => simp [arenaPushFalseRun]
    | succ r' =>
      dsimp only [arenaPushFalseRun]
      cases hg : a0.nodes[h0]? with
      | none =>
        dsimp only
        have := maxRunLen_intern_le a0 (.falseRun r' h0); simp [StackNode.runLen] at this; omega
      | some nd =>
        cases nd with
        | falseRun k p =>
          dsimp only
          have hk : k ≤ a0.maxRunLen := runLen_le_maxRunLen (List.mem_of_getElem? hg)
          have := maxRunLen_intern_le a0 (.falseRun (k + r' + 1) p)
          simp only [StackNode.runLen] at this; omega
        | empty | consTrue _ =>
          dsimp only
          have := maxRunLen_intern_le a0 (.falseRun r' h0); simp [StackNode.runLen] at this; omega
  have hPop : ∀ a0 h0, (arenaPopBit a0 h0).1.maxRunLen ≤ a0.maxRunLen := by
    intro a0 h0; dsimp only [arenaPopBit]
    cases hg : a0.nodes[h0]? with
    | none => exact Nat.le_refl _
    | some nd =>
      cases nd with
      | empty | consTrue _ => exact Nat.le_refl _
      | falseRun k p =>
        cases k with
        | zero => exact Nat.le_refl _
        | succ k' =>
          dsimp only
          have hk : k' + 1 ≤ a0.maxRunLen := runLen_le_maxRunLen (List.mem_of_getElem? hg)
          have := maxRunLen_intern_le a0 (.falseRun k' p); simp only [StackNode.runLen] at this; omega
  have hFwd : ∀ a0 m s h0, (arenaApplyStepFwd a0 m s h0).1.maxRunLen ≤ a0.maxRunLen := by
    intro a0 m s h0; dsimp only [arenaApplyStepFwd]
    by_cases h1 : s < m
    · simp only [h1, ↓reduceIte]; exact Nat.le_refl _
    · by_cases h2 : s = m
      · subst h2
        simp only [h1, beq_self_eq_true, ↓reduceIte]
        have hp := hPop a0 h0
        cases (arenaPopBit a0 h0).2.1 with
        | none => exact hp
        | some b => cases b <;> exact hp
      · have hne : (s == m) = false := beq_false_of_ne h2
        simp only [h1, hne, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
  cases op with
  | id => simp only [arenaApplyOp, PolMixOp.shiftAmount]; omega
  | bshift m => have := hFwd a m slot h; simp only [arenaApplyOp, PolMixOp.shiftAmount]; omega
  | bshiftInv m k =>
    simp only [arenaApplyOp, arenaApplyStepBwdIter, PolMixOp.shiftAmount]
    by_cases h1 : slot < m
    · simp only [h1, ↓reduceIte]; omega
    · by_cases h2 : slot = m
      · subst h2
        simp only [h1, beq_self_eq_true, ↓reduceIte]
        have := hFalse a k h; omega
      · have hne : (slot == m) = false := beq_false_of_ne h2
        simp only [h1, hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k < slot - m
        · simp only [hk, ↓reduceIte]; omega
        · simp only [hk, ↓reduceIte]
          have h1' := hTrue a h
          have h2' := hFalse (arenaPushTrue a h).1 (k - (slot - m)) (arenaPushTrue a h).2
          omega
  | pushBit b =>
    cases b with
    | false => have := hFalse a 1 h; simp only [arenaApplyOp, PolMixOp.shiftAmount]; omega
    | true => have := hTrue a h; simp only [arenaApplyOp, PolMixOp.shiftAmount]; omega
  | popBit => have := hPop a h; simp only [arenaApplyOp, PolMixOp.shiftAmount]; omega
  | shiftPush m b =>
    have h1 := hFwd a m slot h
    rcases hsf : arenaApplyStepFwd a m slot h with ⟨a1, s1, h1'⟩
    rw [hsf] at h1
    dsimp only at h1
    cases b with
    | false =>
      have h2 := hFalse a1 1 h1'
      simp only [arenaApplyOp, hsf, PolMixOp.shiftAmount, Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      have h2 := hTrue a1 h1'
      simp only [arenaApplyOp, hsf, PolMixOp.shiftAmount, ↓reduceIte]; omega

end S8S10.CompPolMixBridge.Algebra


/-! ============================================================================
    PART 3 — Upgraded Compressed-Handle `candW2CompPolMix` Machine
             (`CandW2CompressedPolMixRecord`, `B1`, `B2 (4,6,21)`,
              UNCONDITIONAL `B5-W2` `LogWidthRAM` & `NearLinearRAM (c = 1)`)
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.Machine

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.CompPolMixBridge.Helpers
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra

inductive FPlusMode where
  | polPos
  | polNeg
  | polMix
  | subUnitGuard
  deriving Repr, DecidableEq, Inhabited

/-- **Upgraded Shared Handle-Indexed Compressed Bit-Stack Core Record
    (`CandW2CompressedPolMixRecord`)**:
    Replaces Track 31G's explicit linear `stk : List Bool` by a single `O(log(2 + n + u))`-bit
    canonical `StackArena` DAG handle `stkHandle : Nat`! -/
structure CandW2CompressedPolMixRecord where
  acc0        : Bool
  acc1        : Bool
  mode        : FPlusMode
  cacheHit    : Bool
  slot        : Nat
  stkHandle   : Nat
  scopeHandle : Nat
  varShiftArg : Nat
  varShiftFn  : Nat
  ropeSummary : PolMixOp
  acc0Op      : PolMixOp
  acc1Op      : PolMixOp
  acc0Handle  : Nat
  acc1Handle  : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Live 3-manager BipolarAF datatype (`CandW2CompPolMixMgr`), identical to Track 31G. -/
inductive CandW2CompPolMixMgr where
  | afL (pol guard : Bool) (op : PolMixOp) (handle : Nat)
  | afR (pol guard : Bool) (op : PolMixOp) (handle : Nat)
  | afE (fp fg : Bool) (fop : PolMixOp) (fh : Nat) (bp bg : Bool) (bop : PolMixOp) (bh : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev CandW2CompPolMixCell := Cell CandW2CompressedPolMixRecord CandW2CompPolMixMgr

/-- Coordinate handle max over the 9 non-stack fields (matching Track 31G's `recordMaxHandle`
    bit-for-bit so `nextH` / `scopeHandle` assignments are 100% identical to Track 31G!). -/
def recordCoordMax (r : CandW2CompressedPolMixRecord) : Nat :=
  max r.slot (max r.scopeHandle (max r.varShiftArg (max r.varShiftFn
    (max r.ropeSummary.maxVal (max r.acc0Op.maxVal (max r.acc1Op.maxVal
      (max r.acc0Handle r.acc1Handle)))))))

/-- Full numeric handle max across ALL 10 numeric fields (including `stkHandle`) for `BitEncoding` width! -/
def recordMaxHandle (r : CandW2CompressedPolMixRecord) : Nat :=
  max r.stkHandle (recordCoordMax r)

def mgrMaxHandle : CandW2CompPolMixMgr → Nat
  | .afL _ _ op h => max op.maxVal h
  | .afR _ _ op h => max op.maxVal h
  | .afE _ _ fop fh _ _ bop bh => max (max fop.maxVal fh) (max bop.maxVal bh)

def cellMaxHandle : CandW2CompPolMixCell → Nat
  | .core _ r    => recordMaxHandle r
  | .manager _ m => mgrMaxHandle m

def bipolarCellWeight (wPure wTwo : Nat) : CandW2CompPolMixCell → Nat
  | .core _ _                         => 0
  | .manager _ (.afL _ _ _ _)         => wPure
  | .manager _ (.afR _ _ _ _)         => wPure
  | .manager _ (.afE _ _ _ _ _ _ _ _) => wTwo

def physCellPhi : CandW2CompPolMixCell → Nat := bipolarCellWeight 4 6

/-- **Compressed Handle-Indexed `POL_MIX` Pairing Decision (`compPolMixDecision`)**:
    Compares `(scopeHandle, slot, stkHandle)` in `O(log(2 + n + u))` bits! Under any canonical
    hash-consed `StackArena`, `rA.stkHandle == rB.stkHandle ↔ stripOnes stkA == stripOnes stkB`! -/
def compPolMixDecision (rA rB : CandW2CompressedPolMixRecord) : Bool :=
  (rA.scopeHandle == rB.scopeHandle) &&
  (rA.slot == rB.slot) &&
  (rA.stkHandle == rB.stkHandle)

/-- Single BipolarAF absorption using read-only lookup into `arena : StackArena`. -/
def absorbOne (arena : StackArena) (op : PolMixOp) (fg : Bool) (fh : Nat)
    (r : CandW2CompressedPolMixRecord) : CandW2CompressedPolMixRecord :=
  let (s', h') := arenaLookupOp arena op r.slot r.stkHandle
  { acc0 := true
  , acc1 := r.acc1 || fg
  , mode := if fg then .polMix else r.mode
  , cacheHit := r.cacheHit
  , slot := s'
  , stkHandle := h'
  , scopeHandle := r.scopeHandle
  , varShiftArg := r.varShiftArg
  , varShiftFn := r.varShiftFn
  , ropeSummary := op
  , acc0Op := op
  , acc1Op := r.acc1Op
  , acc0Handle := fh
  , acc1Handle := r.acc1Handle }

def absorbMgr (arena : StackArena) (m : CandW2CompPolMixMgr)
    (r : CandW2CompressedPolMixRecord) : CandW2CompressedPolMixRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne arena op fg fh r
  | .afE _ fg fop fh _ bg bop bh => absorbOne arena bop bg bh (absorbOne arena fop fg fh r)

def absorbStep (arena : StackArena) (m : CandW2CompPolMixMgr)
    (r : CandW2CompressedPolMixRecord) : CandW2CompressedPolMixRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne arena op fg fh r
  | .afE _ fg fop fh _ _ _ _ => absorbOne arena fop fg fh r

/-- Persistent growing-arena absorption (`absorbOneArena` / `absorbMgrArena`) used by
    `candW2CompHistory` to build the canonical `StackArena` online in `≤ 4` nodes per commit! -/
def absorbOneArena (arena : StackArena) (op : PolMixOp) (fg : Bool) (fh : Nat)
    (r : CandW2CompressedPolMixRecord) : StackArena × CandW2CompressedPolMixRecord :=
  let (a', s', h') := arenaApplyOp arena op r.slot r.stkHandle
  (a', { acc0 := true
       , acc1 := r.acc1 || fg
       , mode := if fg then .polMix else r.mode
       , cacheHit := r.cacheHit
       , slot := s'
       , stkHandle := h'
       , scopeHandle := r.scopeHandle
       , varShiftArg := r.varShiftArg
       , varShiftFn := r.varShiftFn
       , ropeSummary := op
       , acc0Op := op
       , acc1Op := r.acc1Op
       , acc0Handle := fh
       , acc1Handle := r.acc1Handle })

def absorbMgrArena (arena : StackArena) (m : CandW2CompPolMixMgr)
    (r : CandW2CompressedPolMixRecord) : StackArena × CandW2CompressedPolMixRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOneArena arena op fg fh r
  | .afE _ fg fop fh _ bg bop bh =>
    let (a1, r1) := absorbOneArena arena fop fg fh r
    absorbOneArena a1 bop bg bh r1

def fuseManagers (mA mB : CandW2CompPolMixMgr) : Option (Polarity × CandW2CompPolMixMgr) :=
  match mA, mB with
  | .afL p1 g1 op1 h1, .afL p2 g2 op2 h2 =>
    some (.pos, .afE p1 g1 op1 h1 p2 g2 op2 h2)
  | .afL p1 g1 op1 h1, .afR p2 g2 op2 h2 =>
    if p1 == p2 && g1 == g2 && op1 == op2 && h1 == h2 then none
    else some (.pos, .afE p1 g1 op1 h1 p2 g2 op2 h2)
  | .afR p1 g1 op1 h1, .afL p2 g2 op2 h2 =>
    if p1 == p2 && g1 == g2 && op1 == op2 && h1 == h2 then none
    else some (.neg, .afE p2 g2 op2 h2 p1 g1 op1 h1)
  | .afR p1 g1 op1 h1, .afR p2 g2 op2 h2 =>
    some (.neg, .afE p2 g2 op2 h2 p1 g1 op1 h1)
  | .afE f1 g1 fop1 fh1 b1 h1 bop1 bh1, .afL p2 g2 _ h2 =>
    some (.pos, .afE (xor f1 p2) (g1 || g2) fop1 (max fh1 h2) b1 h1 bop1 bh1)
  | .afE f1 g1 fop1 fh1 b1 h1 bop1 bh1, .afR p2 g2 _ h2 =>
    some (.pos, .afE f1 g1 fop1 fh1 (xor b1 p2) (h1 || g2) bop1 (max bh1 h2))
  | .afL p1 g1 _ h1, .afE f2 g2 fop2 fh2 b2 h2 bop2 bh2 =>
    some (.neg, .afE f2 g2 fop2 fh2 (xor b2 p1) (h2 || g1) bop2 (max bh2 h1))
  | .afR p1 g1 _ h1, .afE f2 g2 fop2 fh2 b2 h2 bop2 bh2 =>
    some (.neg, .afE (xor f2 p1) (g2 || g1) fop2 (max fh2 h1) b2 h2 bop2 bh2)
  | .afE f1 g1 fop1 fh1 b1 h1 bop1 bh1, .afE f2 g2 _ fh2 b2 h2 _ bh2 =>
    some (.pos, .afE (xor f1 b2) (g1 || h2) fop1 (max fh1 bh2) (xor b1 f2) (h1 || g2) bop1 (max bh1 fh2))

/-- Newborn core cell record at RHS slot `k` BEFORE its core-facing BipolarAF manager fires.
    Uses handle `1` (`[false]` in every well-formed `StackArena`) wherever Track 31G initialized
    `stk := [false]`, and uses `recordCoordMax` for bit-exact `nextH` / `scopeHandle` parity! -/
def rawChildRecord (tagA tagB : Tag) (same : Bool) (rA rB : CandW2CompressedPolMixRecord)
    (k : Nat) (t : Tag) : CandW2CompressedPolMixRecord :=
  let nextH := max (recordCoordMax rA) (recordCoordMax rB) + 1
  match tagA, tagB with
  | .lam, .dupNeg =>
    if k < 2 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stkHandle := rB.stkHandle, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lapp, .dupNeg =>
    if k < 2 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stkHandle := rB.stkHandle, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .app =>
    if k < 2 then
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, stkHandle := rA.stkHandle, scopeHandle := rA.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .dupNeg =>
    if same then default
    else if k < 2 then
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stkHandle := rB.stkHandle, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, stkHandle := rA.stkHandle, scopeHandle := rA.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    if k == 0 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lam, .frc | .lam, .nfrcNeg =>
    if k == 0 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := .polNeg, cacheHit := false,
        slot := 1, stkHandle := 1, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .nfrcPos, .dupNeg | .nfrcPos, .app | .nfrcPos, .frc =>
    if k == 0 then
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := .polNeg, cacheHit := false,
        slot := 1, stkHandle := 1, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .frc | .dupPos, .nfrcNeg =>
    if k == 2 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | _, _ =>
    match t with
    | .eraPos | .eraNeg => default
    | _ =>
      { acc0 := false, acc1 := false, mode := .polPos, cacheHit := false,
        slot := 1, stkHandle := 1, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }

def emittedCoreMgr (tagA tagB : Tag) (same : Bool) (rA rB : CandW2CompressedPolMixRecord) (k : Nat) :
    Option CandW2CompPolMixMgr :=
  match tagA, tagB with
  | .lam, .dupNeg =>
    if k == 2 then
      if rB.acc0 then some (.afE false false (.bshift 0) rB.scopeHandle false false .id rB.acc0Handle)
      else some (.afL false false (.bshift 0) rB.scopeHandle)
    else if k == 3 then
      if rB.acc0 then some (.afE false false (.bshift 0) rB.scopeHandle false false .id rB.acc0Handle)
      else some (.afR false false (.bshift 0) rB.scopeHandle)
    else none
  | .lapp, .dupNeg =>
    if k == 2 then
      if rA.varShiftArg > 0 then some (.afR false false (.bshiftInv 0 rA.varShiftArg) rB.scopeHandle)
      else if rB.acc0 then some (.afR false false .id rB.acc0Handle)
      else none
    else if k == 3 then
      if rA.varShiftFn > 0 then some (.afR false false (.bshiftInv 0 rA.varShiftFn) rB.scopeHandle)
      else if rB.acc0 then some (.afR false false .id rB.acc0Handle)
      else none
    else none
  | .dupPos, .app =>
    if k == 2 then
      if rB.varShiftArg > 0 then some (.afR false false (.bshiftInv 0 rB.varShiftArg) rA.scopeHandle)
      else if rA.acc0 then some (.afR false false .id rA.acc0Handle)
      else none
    else if k == 3 then
      if rA.acc1 then some (.afL false false .id rA.acc1Handle) else none
    else none
  | .dupPos, .dupNeg =>
    if same then none
    else if k == 0 then some (.afR false true (.pushBit false) rB.scopeHandle)
    else if k == 1 then some (.afR false true (.pushBit true) rB.scopeHandle)
    else if k == 2 then (if rA.acc0 then some (.afL false false .id rA.acc0Handle) else none)
    else if k == 3 then (if rA.acc1 then some (.afL false false .id rA.acc1Handle) else none)
    else none
  | _, _ => none

def absorbedChildRecord (arena : StackArena) (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (k : Nat) (t : Tag) : CandW2CompressedPolMixRecord :=
  let raw := rawChildRecord tagA tagB same rA rB k t
  match emittedCoreMgr tagA tagB same rA rB k with
  | none => raw
  | some m => absorbMgr arena m raw

def replacePort0 (k freshId : Nat) : Endpoint → Endpoint
  | .port id 0 => if id == k then .port freshId 1 else .port id 0
  | e => e

def attachCoreMgr (k : Nat) (orient : Polarity) (m : CandW2CompPolMixMgr)
    (g : Net CandW2CompPolMixCell) : Net CandW2CompPolMixCell :=
  let fid := g.nextId
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .port k 0) :: g.wires.map fun (u, v) => (replacePort0 k fid u, replacePort0 k fid v)⟩

def optAttachCoreMgr (k : Nat) (orient : Polarity) (om : Option CandW2CompPolMixMgr)
    (g : Net CandW2CompPolMixCell) : Net CandW2CompPolMixCell :=
  match om with
  | none => g
  | some m => attachCoreMgr k orient m g

def attachCoreMgrUnit (k : Nat) (orient : Polarity)
    (g : Net (Cell Unit Unit)) : Net (Cell Unit Unit) :=
  let fid := g.nextId
  ⟨(fid, .manager orient ()) :: g.nodes,
   (.port fid 0, .port k 0) :: g.wires.map fun (u, v) => (replacePort0 k fid u, replacePort0 k fid v)⟩

def optAttachCoreMgrUnit (k : Nat) (orient : Polarity) (emit : Bool)
    (g : Net (Cell Unit Unit)) : Net (Cell Unit Unit) :=
  if emit then attachCoreMgrUnit k orient g else g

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

private theorem stripPayload_attachCoreMgr (k : Nat) (orient : Polarity) (m : CandW2CompPolMixMgr)
    (g : Net CandW2CompPolMixCell) :
    (attachCoreMgr k orient m g).mapLabels stripPayload =
      attachCoreMgrUnit k orient (g.mapLabels stripPayload) := by
  unfold attachCoreMgr attachCoreMgrUnit
  dsimp only
  rw [fresh_mapLabels stripPayload g]
  unfold Net.mapLabels
  rfl

private theorem stripPayload_optAttachCoreMgr (k : Nat) (orient : Polarity)
    (om : Option CandW2CompPolMixMgr) (g : Net CandW2CompPolMixCell) :
    (optAttachCoreMgr k orient om g).mapLabels stripPayload =
      optAttachCoreMgrUnit k orient om.isSome (g.mapLabels stripPayload) := by
  cases om with
  | none => rfl
  | some m => exact stripPayload_attachCoreMgr k orient m g

def decorateCommitRhs (tagA tagB : Tag) (same : Bool) (rA rB : CandW2CompressedPolMixRecord)
    (base : Net Tag) : Net CandW2CompPolMixCell :=
  let g0 : Net CandW2CompPolMixCell :=
    ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord tagA tagB same rA rB k t))), base.wires⟩
  match tagA, tagB with
  | .lam, .dupNeg =>
    optAttachCoreMgr 3 .pos (emittedCoreMgr .lam .dupNeg same rA rB 3)
      (optAttachCoreMgr 2 .neg (emittedCoreMgr .lam .dupNeg same rA rB 2) g0)
  | .lapp, .dupNeg =>
    optAttachCoreMgr 3 .pos (emittedCoreMgr .lapp .dupNeg same rA rB 3)
      (optAttachCoreMgr 2 .pos (emittedCoreMgr .lapp .dupNeg same rA rB 2) g0)
  | .dupPos, .app =>
    optAttachCoreMgr 3 .neg (emittedCoreMgr .dupPos .app same rA rB 3)
      (optAttachCoreMgr 2 .pos (emittedCoreMgr .dupPos .app same rA rB 2) g0)
  | .dupPos, .dupNeg =>
    if same then g0
    else
      optAttachCoreMgr 3 .neg (emittedCoreMgr .dupPos .dupNeg false rA rB 3)
        (optAttachCoreMgr 2 .neg (emittedCoreMgr .dupPos .dupNeg false rA rB 2)
          (optAttachCoreMgr 1 .pos (emittedCoreMgr .dupPos .dupNeg false rA rB 1)
            (optAttachCoreMgr 0 .pos (emittedCoreMgr .dupPos .dupNeg false rA rB 0) g0)))
  | _, _ => g0

def decorateCommitRhsUnit (tagA tagB : Tag) (same e0 e1 e2 e3 : Bool)
    (base : Net Tag) : Net (Cell Unit Unit) :=
  let g0 : Net (Cell Unit Unit) := base.mapLabels (fun t => .core t ())
  match tagA, tagB with
  | .lam, .dupNeg =>
    optAttachCoreMgrUnit 3 .pos e3 (optAttachCoreMgrUnit 2 .neg e2 g0)
  | .lapp, .dupNeg =>
    optAttachCoreMgrUnit 3 .pos e3 (optAttachCoreMgrUnit 2 .pos e2 g0)
  | .dupPos, .app =>
    optAttachCoreMgrUnit 3 .neg e3 (optAttachCoreMgrUnit 2 .pos e2 g0)
  | .dupPos, .dupNeg =>
    if same then g0
    else
      optAttachCoreMgrUnit 3 .neg e3
        (optAttachCoreMgrUnit 2 .neg e2
          (optAttachCoreMgrUnit 1 .pos e1
            (optAttachCoreMgrUnit 0 .pos e0 g0)))
  | _, _ => g0

private theorem stripPayload_mapCoreIndexed (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (base : Net Tag) :
    (⟨base.nodes.map (fun (k, t) => (k, (Cell.core t (rawChildRecord tagA tagB same rA rB k t) : CandW2CompPolMixCell))),
      base.wires⟩ : Net CandW2CompPolMixCell).mapLabels stripPayload =
      base.mapLabels (fun t => Cell.core t ()) := by
  rcases base with ⟨ns, ws⟩
  unfold Net.mapLabels
  simp only [List.map_map]
  rfl

private theorem stripPayload_decorateCommitRhs (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (base : Net Tag) :
    (decorateCommitRhs tagA tagB same rA rB base).mapLabels stripPayload =
      decorateCommitRhsUnit tagA tagB same
        (emittedCoreMgr tagA tagB same rA rB 0).isSome
        (emittedCoreMgr tagA tagB same rA rB 1).isSome
        (emittedCoreMgr tagA tagB same rA rB 2).isSome
        (emittedCoreMgr tagA tagB same rA rB 3).isSome base := by
  unfold decorateCommitRhs decorateCommitRhsUnit
  cases tagA <;> cases tagB <;> simp only [
    stripPayload_optAttachCoreMgr, stripPayload_mapCoreIndexed]
  cases same <;> simp only [
    Bool.false_eq_true, ↓reduceIte,
    stripPayload_optAttachCoreMgr, stripPayload_mapCoreIndexed]

/-- **Complete Compressed-Handle Local Rule Table (`candW2CompPolMixRule arena`)**:
    Covers all 6 silent BipolarAF rules (`S1–S6`) with compressed `stkHandle` updates via `arena`
    and all 26 native commit rules (`C1–C26`) using `compPolMixDecision` and `decorateCommitRhs`. -/
def candW2CompPolMixRule (arena : StackArena) (a b : CandW2CompPolMixCell) :
    Option (Patch CandW2CompressedPolMixRecord CandW2CompPolMixMgr) :=
  match a, b with
  | .manager .pos mA, .manager .neg mB =>
    let rhs : Net CandW2CompPolMixCell :=
      match fuseManagers mA mB with
      | none => ⟨[], [(.pin 0, .pin 1)]⟩
      | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
      | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩
    some ⟨rhs, none⟩
  | .manager .pos mA, .core tagB rB =>
    if tagB.principal != .neg then none else
    let rB' := absorbStep arena mA rB
    let auxWires := (List.range tagB.aux.length).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandW2CompPolMixCell :=
      match mA with
      | .afL _ _ _ _ | .afR _ _ _ _ =>
        ⟨[(0, .core tagB rB')], (.port 0 0, .pin 0) :: auxWires⟩
      | .afE _ _ _ _ bp bg bop bh =>
        if tagB == .eraNeg then
          ⟨[(0, .core .eraNeg rB')], [(.port 0 0, .pin 0)]⟩
        else
          ⟨[(0, .core tagB rB'), (1, .manager .pos (.afR bp bg bop bh))],
           (.port 1 0, .port 0 0) :: (.port 1 1, .pin 0) :: auxWires⟩
    some ⟨rhs, none⟩
  | .core tagA rA, .manager .neg mB =>
    if tagA.principal != .pos then none else
    let rA' := absorbStep arena mB rA
    let k := tagA.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    let rhs : Net CandW2CompPolMixCell :=
      match mB with
      | .afL _ _ _ _ | .afR _ _ _ _ =>
        ⟨[(0, .core tagA rA')], (.port 0 0, .pin k) :: auxWires⟩
      | .afE _ _ _ _ bp bg bop bh =>
        if tagA == .eraPos then
          ⟨[(0, .core .eraPos rA')], [(.port 0 0, .pin 0)]⟩
        else
          ⟨[(0, .core tagA rA'), (1, .manager .neg (.afR bp bg bop bh))],
           (.port 1 0, .port 0 0) :: (.port 1 1, .pin k) :: auxWires⟩
    some ⟨rhs, none⟩
  | .core tagA rA, .core tagB rB =>
    if tagA.principal != .pos || tagB.principal != .neg then none else
    let same := compPolMixDecision rA rB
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
      ⟨[(0, .core tagB ()), (1, .manager .pos ())],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin 0) :: auxWires⟩ := by
  cases tagB <;> cases hb <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem s2_s5_skeleton_valid (tagA : Tag) (ha : tagA.principal = .pos) :
    let k := tagA.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    ValidRHS (cellSignature Unit Unit) (.core tagA ()) (.manager .neg ())
      ⟨[(0, .core tagA ())], (.port 0 0, .pin k) :: auxWires⟩ ∧
    ValidRHS (cellSignature Unit Unit) (.core tagA ()) (.manager .neg ())
      ⟨[(0, .core tagA ()), (1, .manager .neg ())],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin k) :: auxWires⟩ := by
  cases tagA <;> cases ha <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem commit_skeleton_valid (tagA tagB : Tag)
    (ha : tagA.principal = .pos) (hb : tagB.principal = .neg)
    (same e0 e1 e2 e3 : Bool) :
    (nativeRhs same tagA tagB).all (fun base =>
      (decorateCommitRhsUnit tagA tagB same e0 e1 e2 e3 base).wellFormedB
        (cellSignature Unit Unit)
        (rhsBoundary (cellSignature Unit Unit) (.core tagA ()) (.core tagB ()))) = true := by
  by_cases hfan : tagA = .dupPos ∧ tagB = .dupNeg
  · rcases hfan with ⟨rfl, rfl⟩
    cases same
    · cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> decide +kernel
    · simp only [decorateCommitRhsUnit, ↓reduceIte]; decide +kernel
  · have hIrr := oracle_irrelevant_off_fans tagA tagB hfan
    have hSameEq : ∀ base, decorateCommitRhsUnit tagA tagB same e0 e1 e2 e3 base =
        decorateCommitRhsUnit tagA tagB false e0 e1 e2 e3 base := by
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
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases e2 <;> cases e3 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases e2 <;> cases e3 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · cases e2 <;> cases e3 <;> dsimp only [decorateCommitRhsUnit] <;> decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · dsimp only [decorateCommitRhsUnit]; decide +kernel
    · exact False.elim (hfan ⟨rfl, rfl⟩)

theorem candW2CompPolMixRule_typed (arena : StackArena) (a b : CandW2CompPolMixCell)
    (k : Patch CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (h : candW2CompPolMixRule arena a b = some k) :
    ValidRHS (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) a b k.rhs := by
  rw [stripPayload_validRHS_iff]
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2CompPolMixRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2CompPolMixRule] at h
        | neg =>
          simp only [candW2CompPolMixRule, Option.some.injEq] at h
          subst h
          cases hf : fuseManagers mA mB with
          | none => exact s6_skeleton_valid.1
          | some pm =>
            rcases pm with ⟨orient, m⟩
            cases orient
            · exact s6_skeleton_valid.2.1
            · exact s6_skeleton_valid.2.2
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hSk := s1_s4_skeleton_valid tagB hb
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ => exact hSk.1
          | afE _ _ _ _ _ _ _ _ =>
            by_cases hera : tagB = .eraNeg
            · subst hera; simpa [Net.mapLabels, stripPayload] using hSk.1
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using hSk.2
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2CompPolMixRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2CompPolMixRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hSk := s2_s5_skeleton_valid tagA ha
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ => exact hSk.1
          | afE _ _ _ _ _ _ _ _ =>
            by_cases hera : tagA = .eraPos
            · subst hera; simpa [Net.mapLabels, stripPayload] using hSk.1
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using hSk.2
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2CompPolMixRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2CompPolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (compPolMixDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            rw [stripPayload_decorateCommitRhs]
            have hVal := commit_skeleton_valid tagA tagB ha hb (compPolMixDecision rA rB)
              (emittedCoreMgr tagA tagB (compPolMixDecision rA rB) rA rB 0).isSome
              (emittedCoreMgr tagA tagB (compPolMixDecision rA rB) rA rB 1).isSome
              (emittedCoreMgr tagA tagB (compPolMixDecision rA rB) rA rB 2).isSome
              (emittedCoreMgr tagA tagB (compPolMixDecision rA rB) rA rB 3).isSome
            rw [hnat] at hVal
            exact hVal
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2CompPolMixRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2CompPolMixRule, hcond] at h

/-! ### Initial Net Compilation (`initialVarShifts`, `candW2CompPolMixInitial`, Bridge `B1`) -/

def mateOf (g : Net Tag) (ep : Endpoint) : Option Endpoint :=
  g.wires.findSome? fun (u, v) =>
    if u == ep then some v else if v == ep then some u else none

def tagOf (g : Net Tag) (id : Nat) : Option Tag :=
  g.nodes.lookup id

def climbToLam (g : Net Tag) : Nat → Endpoint → Option Nat
  | 0, _ => none
  | fuel + 1, ep =>
    match mateOf g ep with
    | some (.port id 1) =>
      match tagOf g id with
      | some .lam => some id
      | some .dupNeg => climbToLam g fuel (.port id 0)
      | _ => none
    | some (.port id 2) =>
      match tagOf g id with
      | some .dupNeg => climbToLam g fuel (.port id 0)
      | _ => none
    | _ => none

def collectDepths (g : Net Tag) : Nat → Nat → Endpoint → List (Nat × Nat) × List (Nat × Nat)
  | 0, _, _ => ([], [])
  | fuel + 1, depth, sink =>
    match mateOf g sink with
    | some (.port id slot) =>
      match tagOf g id, slot with
      | some .lam, 0 =>
        let (lams, apps) := collectDepths g fuel (depth + 1) (.port id 2)
        ((id, depth + 1) :: lams, apps)
      | some .lapp, 0 =>
        let (l1, a1) := collectDepths g fuel depth (.port id 2)
        let (l2, a2) := collectDepths g fuel depth (.port id 1)
        (l1 ++ l2, (id, depth) :: (a1 ++ a2))
      | some .app, 2 =>
        let (l1, a1) := collectDepths g fuel depth (.port id 0)
        let (l2, a2) := collectDepths g fuel depth (.port id 1)
        (l1 ++ l2, (id, depth) :: (a1 ++ a2))
      | _, _ => ([], [])
    | _ => ([], [])

private theorem collectDepths_apps_le (g : Net Tag) (fuel depth : Nat) (sink : Endpoint) :
    ∀ p ∈ (collectDepths g fuel depth sink).2, p.2 ≤ depth + fuel := by
  induction fuel generalizing depth sink with
  | zero => intro p hp; cases hp
  | succ fuel ih =>
    intro p hp
    unfold collectDepths at hp
    cases hm : mateOf g sink with
    | none => simp [hm] at hp
    | some ep =>
      rw [hm] at hp
      cases ep with
      | pin _ => cases hp
      | port id slot =>
        dsimp only at hp
        cases ht : tagOf g id with
        | none => simp [ht] at hp
        | some tag =>
          rw [ht] at hp
          cases tag with
          | lam =>
            cases slot with
            | zero => have hsub := ih (depth + 1) (.port id 2) p hp; omega
            | succ _ => cases hp
          | lapp =>
            cases slot with
            | zero =>
              dsimp only at hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · omega
              · rcases List.mem_append.mp hrest with h1 | h2
                · have := ih depth (.port id 2) p h1; omega
                · have := ih depth (.port id 1) p h2; omega
            | succ _ => cases hp
          | app =>
            cases slot with
            | zero => cases hp
            | succ s1 =>
              cases s1 with
              | zero => cases hp
              | succ s2 =>
                cases s2 with
                | zero =>
                  dsimp only at hp
                  rcases List.mem_cons.mp hp with rfl | hrest
                  · omega
                  · rcases List.mem_append.mp hrest with h1 | h2
                    · have := ih depth (.port id 0) p h1; omega
                    · have := ih depth (.port id 1) p h2; omega
                | succ _ => cases hp
          | _ => cases hp

private theorem lookup_mem_of_some {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases heq : (k == a) = true
    · simp only [heq, Option.some.injEq] at h
      have hka : k = a := beq_iff_eq.mp heq
      subst hka; subst h
      exact List.mem_cons_self
    · have hf : (k == a) = false := by cases h' : (k == a) <;> simp_all
      simp only [hf] at h
      exact List.mem_cons_of_mem _ (ih h)

def initialVarShifts (g : Net Tag) (id : Nat) : Nat × Nat :=
  let fuel := g.nodes.length
  let (lams, apps) := collectDepths g fuel 0 (.port 0 0)
  match apps.lookup id with
  | none => (0, 0)
  | some d =>
    let shiftOf (ep : Endpoint) : Nat :=
      match climbToLam g fuel ep with
      | none => 0
      | some lamId =>
        match lams.lookup lamId with
        | none => 0
        | some bd => d - bd
    match tagOf g id with
    | some .lapp => (shiftOf (.port id 1), shiftOf (.port id 2))
    | some .app  => (shiftOf (.port id 1), shiftOf (.port id 0))
    | _ => (0, 0)

theorem initialVarShifts_le (g : Net Tag) (id : Nat) :
    (initialVarShifts g id).1 ≤ g.nodes.length ∧ (initialVarShifts g id).2 ≤ g.nodes.length := by
  unfold initialVarShifts
  dsimp only
  cases hlu : (collectDepths g g.nodes.length 0 (.port 0 0)).2.lookup id with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | some d =>
    have hd : d ≤ g.nodes.length := by
      have hmem := lookup_mem_of_some hlu
      have hle := collectDepths_apps_le g g.nodes.length 0 (.port 0 0) (id, d) hmem
      omega
    have hshift : ∀ ep, (match climbToLam g g.nodes.length ep with
        | none => 0
        | some lamId =>
          match (collectDepths g g.nodes.length 0 (.port 0 0)).1.lookup lamId with
          | none => 0
          | some bd => d - bd) ≤ g.nodes.length := by
      intro ep
      cases climbToLam g g.nodes.length ep with
      | none => exact Nat.zero_le _
      | some lamId =>
        dsimp only
        cases (collectDepths g g.nodes.length 0 (.port 0 0)).1.lookup lamId with
        | none => exact Nat.zero_le _
        | some bd => exact Nat.le_trans (Nat.sub_le d bd) hd
    cases tagOf g id with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some t =>
      cases t
      all_goals first | exact ⟨Nat.zero_le _, Nat.zero_le _⟩ | exact ⟨hshift _, hshift _⟩

/-- Initial compressed-handle `POL_MIX` record, initialized at `(slot = 1, stkHandle = 1)`
    (`decodeStk arena 1 = [false]` in every well-formed `StackArena`)! -/
def candW2CompPolMixInitRecord (base : Net Tag) (i : Nat) (tag : Tag) : CandW2CompressedPolMixRecord :=
  let shifts := initialVarShifts base i
  { acc0 := false
  , acc1 := false
  , mode := match tag with
            | .lam | .app | .lapp | .dupPos | .dupNeg => .polPos
            | _ => .polNeg
  , cacheHit := false
  , slot := 1
  , stkHandle := 1
  , scopeHandle := i
  , varShiftArg := shifts.1
  , varShiftFn := shifts.2
  , ropeSummary := .id
  , acc0Op := .id
  , acc1Op := .id
  , acc0Handle := 0
  , acc1Handle := 0 }

def candW2CompPolMixInitial (A : Placement) (t : Term) : Net CandW2CompPolMixCell :=
  let base := compileRoot A t
  ⟨base.nodes.map (fun (i, a) => (i, .core a (candW2CompPolMixInitRecord base i a))), base.wires⟩

theorem candW2CompPolMixInitial_wf (A : Placement) (t : Term) (closed : t.Closed) :
    (candW2CompPolMixInitial A t).WellFormed
      (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg] := by
  have hBase := compileRoot_wellFormed A t closed
  have hEq : (candW2CompPolMixInitial A t).mapLabels stripPayload =
      (compileRoot A t).mapLabels (fun a => Cell.core a ()) := by
    unfold candW2CompPolMixInitial Net.mapLabels; simp only [List.map_map]; rfl
  have h1 := mapLabels_wellFormed_iff
    (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (cellSignature Unit Unit) stripPayload
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) [.neg] (candW2CompPolMixInitial A t)
  have h2 := mapLabels_wellFormed_iff nativeSignature
    (cellSignature Unit Unit) (fun a => Cell.core a ())
    (fun _ => rfl) (fun _ => rfl) [.neg] (compileRoot A t)
  exact h1.mp (hEq ▸ h2.mpr hBase)

/-- **Bridge `B1` (`candW2CompPolMix arena`)**: Live upstream
    `S8S10.Implementation CandW2CompressedPolMixRecord CandW2CompPolMixMgr` carrying ONLY
    `O(log(2 + n + u))`-bit handle-indexed records (ZERO `List Bool` fields!) and actively firing
    BipolarAF managers! -/
def candW2CompPolMix (arena : StackArena) :
    Implementation CandW2CompressedPolMixRecord CandW2CompPolMixMgr where
  rule := candW2CompPolMixRule arena
  typed := candW2CompPolMixRule_typed arena
  initial := candW2CompPolMixInitial
  decoration A t _ := EdgeDecoration.core (candW2CompPolMixInitRecord (compileRoot A t))
  initialWF := candW2CompPolMixInitial_wf

theorem candW2CompPolMixRule_total (arena : StackArena) (a b : CandW2CompPolMixCell)
    (ha : (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr).principal a = .pos)
    (hb : (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr).principal b = .neg) :
    ∃ patch, candW2CompPolMixRule arena a b = some patch := by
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
        unfold candW2CompPolMixRule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  | core tagA rA =>
    have hpa : tagA.principal = .pos := ha
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => cases hb
      | neg =>
        have hne : (tagA.principal != .pos) = false := by simp [hpa]
        unfold candW2CompPolMixRule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    | core tagB rB =>
      have hnb : tagB.principal = .neg := hb
      have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
      have hSome := nativeRhs_total tagA tagB hpa hnb (compPolMixDecision rA rB)
      cases hnat : nativeRhs (compPolMixDecision rA rB) tagA tagB with
      | none => simp [hnat] at hSome
      | some base =>
        unfold candW2CompPolMixRule; simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat]; exact ⟨_, rfl⟩

theorem candW2CompPolMix_enabledTotal (arena : StackArena) :
    EnabledTotal (candW2CompPolMix arena) := by
  intro _ _ _ _ _ a b enabled
  exact candW2CompPolMixRule_total arena a b enabled.2.2.2.1 enabled.2.2.2.2.1

/-! ### Live Bridge `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`, unique minimality) -/

section CompPolMixPrefixCost

private theorem managerCount_coreMap (f : Nat → Tag → CandW2CompressedPolMixRecord) (g : Net Tag) :
    managerCount (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2CompPolMixCell))), g.wires⟩ : Net CandW2CompPolMixCell) = 0 := by
  unfold managerCount; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨i, a⟩; simp [ih]

private theorem netWeight_coreMap (w : CandW2CompPolMixCell → Nat)
    (hCore : ∀ t r, w (.core t r) = 0)
    (f : Nat → Tag → CandW2CompressedPolMixRecord) (g : Net Tag) :
    netWeight w (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2CompPolMixCell))), g.wires⟩ : Net CandW2CompPolMixCell) = 0 := by
  unfold netWeight; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.sum_cons, hCore, Nat.zero_add]
    exact ih

private theorem managerCount_attachCoreMgr (k : Nat) (o : Polarity) (m : CandW2CompPolMixMgr)
    (g : Net CandW2CompPolMixCell) :
    managerCount (attachCoreMgr k o m g) = 1 + managerCount g := by
  unfold attachCoreMgr managerCount; simp [Nat.add_comm]

private theorem netWeight_attachCoreMgr (w : CandW2CompPolMixCell → Nat) (k : Nat) (o : Polarity)
    (m : CandW2CompPolMixMgr) (g : Net CandW2CompPolMixCell) :
    netWeight w (attachCoreMgr k o m g) = w (.manager o m) + netWeight w g := by
  unfold attachCoreMgr netWeight; simp [List.map_cons, List.sum_cons]

private theorem candW2CompPolMix_initial_managerCount (arena : StackArena) (A : Placement) (t : Term) :
    managerCount ((candW2CompPolMix arena).initial A t) = 0 :=
  managerCount_coreMap (candW2CompPolMixInitRecord (compileRoot A t)) (compileRoot A t)

private theorem candW2CompPolMix_initial_liveWeight (arena : StackArena) (w : CandW2CompPolMixCell → Nat)
    (hCore : ∀ tag r, w (.core tag r) = 0)
    (A : Placement) (t : Term) (closed : t.Closed) :
    liveWeight w (start (candW2CompPolMix arena) A t closed) = 0 :=
  netWeight_coreMap w hCore (candW2CompPolMixInitRecord (compileRoot A t)) (compileRoot A t)

private theorem physCellPhi_mgr_bounds (s : Polarity) (m : CandW2CompPolMixMgr) :
    4 ≤ physCellPhi (.manager s m) ∧ physCellPhi (.manager s m) ≤ 6 := by
  cases m <;> simp [physCellPhi, bipolarCellWeight]

private theorem optAttach_phys_le {k : Nat} {o : Polarity} {om : Option CandW2CompPolMixMgr}
    {g : Net CandW2CompPolMixCell} {wMax bm pm : Nat}
    (hm : managerCount g ≤ bm) (hp : netWeight physCellPhi g ≤ pm)
    (hw : ∀ m, om = some m → physCellPhi (.manager o m) ≤ wMax) :
    managerCount (optAttachCoreMgr k o om g) ≤ 1 + bm ∧
    netWeight physCellPhi (optAttachCoreMgr k o om g) ≤ wMax + pm := by
  cases om with
  | none => simp only [optAttachCoreMgr]; omega
  | some m =>
    have hwm := hw m rfl
    simp only [optAttachCoreMgr, managerCount_attachCoreMgr, netWeight_attachCoreMgr]
    omega

private theorem decorateCommitRhs_phys_bound (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (base : Net Tag) :
    managerCount (decorateCommitRhs tagA tagB same rA rB base) +
      netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 20 ∧
    netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 16 := by
  have hBase0 : ∀ ta tb,
      let g0 : Net CandW2CompPolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      managerCount g0 ≤ 0 ∧ netWeight physCellPhi g0 ≤ 0 := fun ta tb =>
    ⟨Nat.le_of_eq (managerCount_coreMap _ base),
     Nat.le_of_eq (netWeight_coreMap physCellPhi (fun _ _ => rfl) _ base)⟩
  have hBaseGoal : ∀ ta tb,
      let g0 : Net CandW2CompPolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      managerCount g0 + netWeight physCellPhi g0 ≤ 20 ∧ netWeight physCellPhi g0 ≤ 16 := by
    intro ta tb; have ⟨hm, hp⟩ := hBase0 ta tb; omega
  have hTwo : ∀ ta tb k1 o1 om1 k2 o2 om2,
      let g0 : Net CandW2CompPolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      let g := optAttachCoreMgr k2 o2 om2 (optAttachCoreMgr k1 o1 om1 g0)
      managerCount g + netWeight physCellPhi g ≤ 20 ∧ netWeight physCellPhi g ≤ 16 := by
    intro ta tb k1 o1 om1 k2 o2 om2
    have ⟨hm, hp⟩ := hBase0 ta tb
    have s1 := optAttach_phys_le (k := k1) (o := o1) (om := om1) (wMax := 6) hm hp
      (fun m _ => (physCellPhi_mgr_bounds o1 m).2)
    have s2 := optAttach_phys_le (k := k2) (o := o2) (om := om2) (wMax := 6) s1.1 s1.2
      (fun m _ => (physCellPhi_mgr_bounds o2 m).2)
    omega
  unfold decorateCommitRhs
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals
    first
    | exact hBaseGoal _ _
    | exact hTwo ..
    | (cases same
       · simp only [Bool.false_eq_true, ↓reduceIte]
         have ⟨hZM, hZP⟩ := hBase0 .dupPos .dupNeg
         have hw0 : ∀ m, emittedCoreMgr .dupPos .dupNeg false rA rB 0 = some m → physCellPhi (.manager .pos m) ≤ 4 := by
           intro m hm; simp only [emittedCoreMgr] at hm; cases hm; exact Nat.le_refl 4
         have hw1 : ∀ m, emittedCoreMgr .dupPos .dupNeg false rA rB 1 = some m → physCellPhi (.manager .pos m) ≤ 4 := by
           intro m hm; simp only [emittedCoreMgr] at hm; cases hm; exact Nat.le_refl 4
         have hw2 : ∀ m, emittedCoreMgr .dupPos .dupNeg false rA rB 2 = some m → physCellPhi (.manager .neg m) ≤ 4 := by
           intro m hm; simp only [emittedCoreMgr] at hm; cases h : rA.acc0 <;> simp [h] at hm; subst hm; exact Nat.le_refl 4
         have hw3 : ∀ m, emittedCoreMgr .dupPos .dupNeg false rA rB 3 = some m → physCellPhi (.manager .neg m) ≤ 4 := by
           intro m hm; simp only [emittedCoreMgr] at hm; cases h : rA.acc1 <;> simp [h] at hm; subst hm; exact Nat.le_refl 4
         have s0 := optAttach_phys_le (k := 0) (o := .pos) hZM hZP hw0
         have s1 := optAttach_phys_le (k := 1) (o := .pos) s0.1 s0.2 hw1
         have s2 := optAttach_phys_le (k := 2) (o := .neg) s1.1 s1.2 hw2
         have s3 := optAttach_phys_le (k := 3) (o := .neg) s2.1 s2.2 hw3
         exact ⟨Nat.le_trans (Nat.add_le_add s3.1 s3.2) (by decide), s3.2⟩
       · simp only [↓reduceIte]; exact hBaseGoal .dupPos .dupNeg)

theorem candW2CompPolMixRule_phys_bounds (arena : StackArena) (a b : CandW2CompPolMixCell)
    (patch : Patch CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (h : candW2CompPolMixRule arena a b = some patch) :
    (1 + managerCount patch.rhs + netWeight physCellPhi patch.rhs ≤
      physCellPhi a + physCellPhi b + commitCredit 21 ⟨patch.commit, managerCount patch.rhs⟩) ∧
    (patch.commit = none →
      netWeight physCellPhi patch.rhs + 2 ≤ physCellPhi a + physCellPhi b) ∧
    (patch.commit.isSome = true →
      netWeight physCellPhi patch.rhs ≤ physCellPhi a + physCellPhi b + 16) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2CompPolMixRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2CompPolMixRule] at h
        | neg =>
          simp only [candW2CompPolMixRule, Option.some.injEq] at h; subst h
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
          simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2CompPolMixRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2CompPolMixRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagA = .eraPos
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2CompPolMixRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2CompPolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (compPolMixDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hB := decorateCommitRhs_phys_bound tagA tagB (compPolMixDecision rA rB) rA rB base
            have hA0 : physCellPhi (.core tagA rA) = 0 := rfl
            have hB0 : physCellPhi (.core tagB rB) = 0 := rfl
            simp only [commitCredit, Option.isSome_some, ↓reduceIte, hA0, hB0, Nat.add_zero]
            exact ⟨by omega, fun hc => Option.noConfusion hc, fun _ => hB.2⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2CompPolMixRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2CompPolMixRule, hcond] at h

/-- **Bridge `B2` (`candW2CompPolMix_prefixCert`)**: Live upstream `S8S10.PrefixCost.Certificate`
    at `(w_pure = 4, w_two = 6, budget n = 5 * n, rate = 21)` for compressed-handle `candW2CompPolMix`. -/
def candW2CompPolMix_prefixCert (arena : StackArena) :
    PrefixCost.Certificate (candW2CompPolMix arena) (fun n => 5 * n) 21 where
  potential := liveWeight physCellPhi
  initial A t closed := by
    rw [candW2CompPolMix_initial_managerCount,
        candW2CompPolMix_initial_liveWeight arena physCellPhi (fun _ _ => rfl)]
    omega
  step edge :=
    liveWeight_fire_bound physCellPhi (fun c => 1 + c.managers) (commitCredit 21)
      (fun a b p hp => (candW2CompPolMixRule_phys_bounds arena a b p hp).1) edge

theorem candW2CompPolMix_prefix_work_5n_21u {arena : StackArena} {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live (candW2CompPolMix arena)}
    (path : Trace (LiveFire (candW2CompPolMix arena)) cs (start (candW2CompPolMix arena) A t ct) g) :
    Cost.work (managerCount ((candW2CompPolMix arena).initial A t)) cs +
        (candW2CompPolMix_prefixCert arena).potential g ≤
      5 * (compileRoot A t).nodes.length + 21 * (cs.filterMap Charge.commit).length :=
  (candW2CompPolMix_prefixCert arena).prefix ct path

theorem candW2CompPolMix_noInfiniteSilent (arena : StackArena) (g : Live (candW2CompPolMix arena)) :
    ¬ InfiniteRun (SilentStep (candW2CompPolMix arena)) g :=
  (candW2CompPolMix_prefixCert arena).noInfiniteSilent g

def silentCount (cs : List Charge) : Nat :=
  (cs.filter fun c => c.commit.isNone).length

private theorem silentCount_cons (c : Charge) (cs : List Charge) :
    silentCount (c :: cs) = (if c.commit.isNone then 1 else 0) + silentCount cs := by
  unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]

private theorem commitCount_cons (c : Charge) (cs : List Charge) :
    ((c :: cs).filterMap Charge.commit).length =
      (if c.commit.isSome then 1 else 0) + (cs.filterMap Charge.commit).length := by
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

theorem candW2CompPolMix_live_sharp_step {arena : StackArena}
    {g h : Live (candW2CompPolMix arena)} {c : Charge}
    (step : LiveFire (candW2CompPolMix arena) g c h) :
    2 * (if c.commit.isNone then 1 else 0) + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (if c.commit.isSome then 1 else 0) := by
  refine liveWeight_fire_bound physCellPhi
    (fun ch => 2 * (if ch.commit.isNone then 1 else 0))
    (fun ch => 16 * (if ch.commit.isSome then 1 else 0)) ?_ step
  intro a b patch hp
  have hB := candW2CompPolMixRule_phys_bounds arena a b patch hp
  cases hc : patch.commit with
  | none =>
    have hS := hB.2.1 hc
    simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]; omega
  | some _ =>
    have hC := hB.2.2 (by simp [hc])
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]; omega

theorem candW2CompPolMix_segment_silent_8u {arena : StackArena}
    {g h : Live (candW2CompPolMix arena)} {cs : List Charge}
    (path : Trace (LiveFire (candW2CompPolMix arena)) cs g h) :
    2 * silentCount cs + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (cs.filterMap Charge.commit).length := by
  induction path with
  | nil => simp [silentCount]
  | cons edge _ ih =>
    have hStep := candW2CompPolMix_live_sharp_step edge
    rw [silentCount_cons, commitCount_cons]; omega

theorem candW2CompPolMix_silent_steps_8u {arena : StackArena} {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live (candW2CompPolMix arena)}
    (path : Trace (LiveFire (candW2CompPolMix arena)) cs (start (candW2CompPolMix arena) A t ct) g) :
    silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length := by
  have hSeg := candW2CompPolMix_segment_silent_8u path
  rw [candW2CompPolMix_initial_liveWeight arena physCellPhi (fun _ _ => rfl)] at hSeg
  omega

theorem candW2CompPolMix_silent_steps_14u {arena : StackArena} {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live (candW2CompPolMix arena)}
    (path : Trace (LiveFire (candW2CompPolMix arena)) cs (start (candW2CompPolMix arena) A t ct) g) :
    silentCount cs ≤ 14 * (cs.filterMap Charge.commit).length :=
  Nat.le_trans (candW2CompPolMix_silent_steps_8u ct path) (Nat.mul_le_mul_right _ (by decide))

/-- Componentwise unique minimality of `(w_pure = 4, w_two = 6, rate = 21)` on `candW2CompPolMixRule`. -/
theorem candW2CompPolMix_weights_4_6_21_unique_min (arena : StackArena) {wPure wTwo rate : Nat}
    (hValid : ∀ a b patch, candW2CompPolMixRule arena a b = some patch →
      1 + managerCount patch.rhs + netWeight (bipolarCellWeight wPure wTwo) patch.rhs ≤
        bipolarCellWeight wPure wTwo a + bipolarCellWeight wPure wTwo b +
          commitCredit rate ⟨patch.commit, managerCount patch.rhs⟩) :
    4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate := by
  let rFull : CandW2CompressedPolMixRecord := ⟨true, true, .polMix, false, 1, 2, 1, 0, 0, .id, .id, .id, 1, 1⟩
  let rOpp  : CandW2CompressedPolMixRecord := ⟨true, true, .polMix, false, 1, 3, 1, 0, 0, .id, .id, .id, 2, 2⟩
  have hS4 : 2 + wPure ≤ wTwo := by
    have h := hValid (.manager .pos (.afE false false .id 0 false false .id 0)) (.core .app rFull) _ rfl
    simpa [managerCount, netWeight, bipolarCellWeight, commitCredit] using h
  have hS6 : 2 + wTwo ≤ wPure + wPure := by
    have h := hValid (.manager .pos (.afL false false .id 0)) (.manager .neg (.afL false false .id 0)) _ rfl
    simpa [managerCount, netWeight, bipolarCellWeight, commitCredit] using h
  have hC23 : 5 + 4 * wPure ≤ rate := by
    have hTot := nativeRhs_total .dupPos .dupNeg rfl rfl false
    cases hnat : nativeRhs false .dupPos .dupNeg with
    | none => simp [hnat] at hTot
    | some base =>
      have hDecFalse : compPolMixDecision rFull rOpp = false := by decide
      have hRule : candW2CompPolMixRule arena (.core .dupPos rFull) (.core .dupNeg rOpp) =
          some ⟨decorateCommitRhs .dupPos .dupNeg false rFull rOpp base,
                some (actionOf .dupPos .dupNeg false)⟩ := by
        simp [candW2CompPolMixRule, hDecFalse, Tag.principal, hnat]
      have h := hValid (.core .dupPos rFull) (.core .dupNeg rOpp) _ hRule
      have hZM : managerCount (⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))), base.wires⟩ : Net CandW2CompPolMixCell) = 0 :=
        managerCount_coreMap (rawChildRecord .dupPos .dupNeg false rFull rOpp) base
      have hZP : netWeight (bipolarCellWeight wPure wTwo)
          (⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))),
            base.wires⟩ : Net CandW2CompPolMixCell) = 0 :=
        netWeight_coreMap (bipolarCellWeight wPure wTwo) (fun _ _ => rfl)
          (rawChildRecord .dupPos .dupNeg false rFull rOpp) base
      have hEm0 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 0 = some (.afR false true (.pushBit false) 1) := rfl
      have hEm1 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 1 = some (.afR false true (.pushBit true) 1) := rfl
      have hEm2 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 2 = some (.afL false false .id 1) := rfl
      have hEm3 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 3 = some (.afL false false .id 1) := rfl
      have hDec : decorateCommitRhs .dupPos .dupNeg false rFull rOpp base =
          attachCoreMgr 3 .neg (.afL false false .id 1)
            (attachCoreMgr 2 .neg (.afL false false .id 1)
              (attachCoreMgr 1 .pos (.afR false true (.pushBit true) 1)
                (attachCoreMgr 0 .pos (.afR false true (.pushBit false) 1)
                  ⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))),
                   base.wires⟩))) := by
        simp only [decorateCommitRhs, hEm0, hEm1, hEm2, hEm3, Bool.false_eq_true, ↓reduceIte, optAttachCoreMgr]
      rw [hDec] at h
      simp only [managerCount_attachCoreMgr, netWeight_attachCoreMgr, hZM, hZP,
        bipolarCellWeight, commitCredit, Option.isSome_some, ↓reduceIte] at h
      omega
  omega

end CompPolMixPrefixCost

/-! ### Self-Delimiting Unbounded `BitEncoding`s & UNCONDITIONAL `B5-W2` `LogWidthRAM` + `NearLinearRAM (c = 1)` -/

section CompPolMixHardwareAndRAM

def encodeFPlusMode : FPlusMode → List Bool
  | .polPos       => [false, false]
  | .polNeg       => [false, true]
  | .polMix       => [true,  false]
  | .subUnitGuard => [true,  true]

theorem encodeFPlusMode_prefix_inj {m₁ m₂ : FPlusMode} {r₁ r₂ : List Bool}
    (h : encodeFPlusMode m₁ ++ r₁ = encodeFPlusMode m₂ ++ r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  cases m₁ <;> cases m₂ <;> simp [encodeFPlusMode] at h
  all_goals exact ⟨rfl, h⟩

def encodePolMixOp : PolMixOp → List Bool
  | .id => [false, false, false]
  | .bshift m => false :: false :: true :: encDelim (BitEncoding.natBits m)
  | .bshiftInv m k => false :: true :: false :: (encDelim (BitEncoding.natBits m) ++ encDelim (BitEncoding.natBits k))
  | .pushBit b => [false, true, true, b]
  | .popBit => [true, false, false]
  | .shiftPush m b => true :: false :: true :: b :: encDelim (BitEncoding.natBits m)

theorem encodePolMixOp_prefix_inj {o₁ o₂ : PolMixOp} {r₁ r₂ : List Bool}
    (h : encodePolMixOp o₁ ++ r₁ = encodePolMixOp o₂ ++ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases o₁ <;> cases o₂ <;> simp [encodePolMixOp, List.append_assoc] at h
  · exact ⟨rfl, h⟩
  · obtain ⟨hm, hr⟩ := encDelim_prefix_inj h
    exact ⟨congrArg PolMixOp.bshift (BitEncoding.natBinary.injective hm), hr⟩
  · obtain ⟨hm, hrest⟩ := encDelim_prefix_inj h
    obtain ⟨hk, hr⟩ := encDelim_prefix_inj hrest
    have em := BitEncoding.natBinary.injective hm
    have ek := BitEncoding.natBinary.injective hk
    subst em; subst ek; exact ⟨rfl, hr⟩
  · exact ⟨congrArg PolMixOp.pushBit h.1, h.2⟩
  · exact ⟨rfl, h⟩
  · obtain ⟨hm, hr⟩ := encDelim_prefix_inj h.2
    have em := BitEncoding.natBinary.injective hm
    have eb := h.1
    subst em; subst eb; exact ⟨rfl, hr⟩

theorem encodePolMixOp_length_le (op : PolMixOp) :
    (encodePolMixOp op).length ≤ 11 * (Nat.log2 (2 + op.maxVal) + 1) := by
  cases op with
  | id => simp [encodePolMixOp, PolMixOp.maxVal]; decide
  | bshift m =>
    have hm := natBits_length_le_log2 m
    have hL : 1 ≤ Nat.log2 (2 + m) + 1 := Nat.succ_pos _
    simp only [encodePolMixOp, PolMixOp.maxVal, List.length_cons, encDelim_length]; omega
  | bshiftInv m k =>
    have hm := Nat.le_trans (natBits_length_le_log2 m)
      (Nat.add_le_add_right (log2_mono (a := 2 + m) (b := 2 + max m k) (by omega)) 1)
    have hk := Nat.le_trans (natBits_length_le_log2 k)
      (Nat.add_le_add_right (log2_mono (a := 2 + k) (b := 2 + max m k) (by omega)) 1)
    have hL : 1 ≤ Nat.log2 (2 + max m k) + 1 := Nat.succ_pos _
    simp only [encodePolMixOp, PolMixOp.maxVal, List.length_cons, List.length_append, encDelim_length]; omega
  | pushBit b => simp [encodePolMixOp, PolMixOp.maxVal]; decide
  | popBit => simp [encodePolMixOp, PolMixOp.maxVal]; decide
  | shiftPush m b =>
    have hm := natBits_length_le_log2 m
    have hL : 1 ≤ Nat.log2 (2 + m) + 1 := Nat.succ_pos _
    simp only [encodePolMixOp, PolMixOp.maxVal, List.length_cons, encDelim_length]; omega

/-- Zero-truncation injective unbounded `BitEncoding CandW2CompressedPolMixRecord`!
    Encodes `stkHandle : Nat` in binary (`O(log(2 + stkHandle))` bits) with ZERO `List Bool` blowup! -/
def candW2CompPolMixRecordEnc : BitEncoding CandW2CompressedPolMixRecord where
  encode r :=
    r.acc0 :: r.acc1 :: r.cacheHit ::
      (encodeFPlusMode r.mode ++
        encodePolMixOp r.ropeSummary ++
        encodePolMixOp r.acc0Op ++
        encodePolMixOp r.acc1Op ++
        encDelim (BitEncoding.natBits r.stkHandle) ++
        encDelim (BitEncoding.natBits r.slot) ++
        encDelim (BitEncoding.natBits r.scopeHandle) ++
        encDelim (BitEncoding.natBits r.varShiftArg) ++
        encDelim (BitEncoding.natBits r.varShiftFn) ++
        encDelim (BitEncoding.natBits r.acc0Handle) ++
        BitEncoding.natBits r.acc1Handle)
  injective := by
    rintro ⟨a0, a1, m1, c1, sl1, st1, sh1, va1, vf1, rs1, o01, o11, h01, h11⟩
           ⟨b0, b1, m2, c2, sl2, st2, sh2, va2, vf2, rs2, o02, o12, h02, h12⟩ h
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, hrest⟩
    simp only [List.append_assoc] at hrest
    obtain ⟨hm, h1⟩ := encodeFPlusMode_prefix_inj hrest; subst hm
    obtain ⟨hrs, h2⟩ := encodePolMixOp_prefix_inj h1; subst hrs
    obtain ⟨ho0, h3⟩ := encodePolMixOp_prefix_inj h2; subst ho0
    obtain ⟨ho1, h4⟩ := encodePolMixOp_prefix_inj h3; subst ho1
    obtain ⟨hst, h5⟩ := encDelim_prefix_inj h4
    obtain ⟨hsl, h6⟩ := encDelim_prefix_inj h5
    obtain ⟨hsh, h7⟩ := encDelim_prefix_inj h6
    obtain ⟨hva, h8⟩ := encDelim_prefix_inj h7
    obtain ⟨hvf, h9⟩ := encDelim_prefix_inj h8
    obtain ⟨hh0, hh1⟩ := encDelim_prefix_inj h9
    have e0 := BitEncoding.natBinary.injective hst
    have e1 := BitEncoding.natBinary.injective hsl
    have e2 := BitEncoding.natBinary.injective hsh
    have e3 := BitEncoding.natBinary.injective hva
    have e4 := BitEncoding.natBinary.injective hvf
    have e5 := BitEncoding.natBinary.injective hh0
    have e6 := BitEncoding.natBinary.injective hh1
    subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; rfl

/-- Zero-truncation injective unbounded `BitEncoding CandW2CompPolMixMgr`. -/
def candW2CompPolMixMgrEnc : BitEncoding CandW2CompPolMixMgr where
  encode
    | .afL p g op h =>
        false :: false :: p :: g :: (encodePolMixOp op ++ BitEncoding.natBits h)
    | .afR p g op h =>
        false :: true :: p :: g :: (encodePolMixOp op ++ BitEncoding.natBits h)
    | .afE fp fg fop fh bp bg bop bh =>
        true :: false :: fp :: fg :: bp :: bg ::
          (encodePolMixOp fop ++ encodePolMixOp bop ++
            encDelim (BitEncoding.natBits fh) ++ BitEncoding.natBits bh)
  injective := by
    intro x y h
    cases x <;> cases y <;> simp only [List.cons.injEq] at h
    · rcases h with ⟨_, _, rfl, rfl, hrest⟩
      obtain ⟨hop, hh⟩ := encodePolMixOp_prefix_inj hrest; subst hop
      exact congrArg _ (BitEncoding.natBinary.injective hh)
    · cases h.2.1
    · cases h.1
    · cases h.2.1
    · rcases h with ⟨_, _, rfl, rfl, hrest⟩
      obtain ⟨hop, hh⟩ := encodePolMixOp_prefix_inj hrest; subst hop
      exact congrArg _ (BitEncoding.natBinary.injective hh)
    · cases h.1
    · cases h.1
    · cases h.1
    · rcases h with ⟨_, _, rfl, rfl, rfl, rfl, hrest⟩
      simp only [List.append_assoc] at hrest
      obtain ⟨hfop, h1⟩ := encodePolMixOp_prefix_inj hrest; subst hfop
      obtain ⟨hbop, h2⟩ := encodePolMixOp_prefix_inj h1; subst hbop
      obtain ⟨hfh, hbh⟩ := encDelim_prefix_inj h2
      have ef := BitEncoding.natBinary.injective hfh
      have eb := BitEncoding.natBinary.injective hbh
      subst ef; subst eb; rfl

/-- Anti-truncation theorem 1: `CandW2CompressedPolMixRecord` is genuinely unbounded in BOTH
    `scopeHandle` AND `stkHandle` (no fixed bit-width truncation!). -/
theorem candW2CompPolMixRecord_unbounded :
    (∀ w, ∃ r : CandW2CompressedPolMixRecord, w < candW2CompPolMixRecordEnc.width r) ∧
    (∀ w, ∃ r : CandW2CompressedPolMixRecord, r.stkHandle = 2 ^ w ∧ w < candW2CompPolMixRecordEnc.width r) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · refine ⟨⟨false, false, .polPos, false, 1, 1, 2 ^ w, 0, 0, .id, .id, .id, 0, 0⟩, ?_⟩
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hlen := natBits_length_eq_succ_log2 h1
    rw [log2_pow2] at hlen
    simp only [BitEncoding.width, candW2CompPolMixRecordEnc, encodeFPlusMode, encodePolMixOp,
      List.length_cons, List.length_append, encDelim_length, hlen]
    omega
  · refine ⟨⟨false, false, .polMix, false, 1, 2 ^ w, 0, 0, 0, .id, .id, .id, 0, 0⟩, rfl, ?_⟩
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hlen := natBits_length_eq_succ_log2 h1
    rw [log2_pow2] at hlen
    simp only [BitEncoding.width, candW2CompPolMixRecordEnc, encodeFPlusMode, encodePolMixOp,
      List.length_cons, List.length_append, encDelim_length, hlen]
    omega

theorem candW2CompPolMixMgr_unbounded :
    ∀ w, ∃ m : CandW2CompPolMixMgr, w < candW2CompPolMixMgrEnc.width m := by
  intro w
  refine ⟨.afL false false .id (2 ^ w), ?_⟩
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hlen := natBits_length_eq_succ_log2 h1
  rw [log2_pow2] at hlen
  simp only [BitEncoding.width, candW2CompPolMixMgrEnc, encodePolMixOp,
    List.length_cons, List.length_append, hlen]
  omega

def candW2CompPolMixCostModel : CostModel CandW2CompressedPolMixRecord CandW2CompPolMixMgr :=
  CostModel.bitLinear candW2CompPolMixRecordEnc candW2CompPolMixMgrEnc

private theorem recordMaxHandle_fields_le (r : CandW2CompressedPolMixRecord) :
    r.stkHandle ≤ recordMaxHandle r ∧
    r.slot ≤ recordMaxHandle r ∧
    r.scopeHandle ≤ recordMaxHandle r ∧
    r.varShiftArg ≤ recordMaxHandle r ∧
    r.varShiftFn ≤ recordMaxHandle r ∧
    r.ropeSummary.maxVal ≤ recordMaxHandle r ∧
    r.acc0Op.maxVal ≤ recordMaxHandle r ∧
    r.acc1Op.maxVal ≤ recordMaxHandle r ∧
    r.acc0Handle ≤ recordMaxHandle r ∧
    r.acc1Handle ≤ recordMaxHandle r ∧
    recordCoordMax r ≤ recordMaxHandle r := by
  unfold recordMaxHandle recordCoordMax
  refine ⟨Nat.le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_max_right _ _⟩ <;> omega

/-- **KEY COMPRESSION BREAKTHROUGH**:
    Every `CandW2CompressedPolMixRecord` is strictly `≤ 60 * (log₂(2 + recordMaxHandle r) + 1)` bits wide,
    COMPLETELY INDEPENDENT OF THE DECODED BIT-STACK LENGTH! -/
theorem candW2CompPolMixRecordEnc_width_le (r : CandW2CompressedPolMixRecord) :
    candW2CompPolMixRecordEnc.width r ≤ 60 * (Nat.log2 (2 + recordMaxHandle r) + 1) := by
  let M := recordMaxHandle r
  have hf := recordMaxHandle_fields_le r
  have hm : (encodeFPlusMode r.mode).length = 2 := by cases r.mode <;> rfl
  have hOp : ∀ op : PolMixOp, op.maxVal ≤ M →
      (encodePolMixOp op).length ≤ 11 * (Nat.log2 (2 + M) + 1) := by
    intro op hop
    have h1 := encodePolMixOp_length_le op
    have h2 := log2_mono (a := 2 + op.maxVal) (b := 2 + M) (by omega)
    omega
  have hNat : ∀ v : Nat, v ≤ M →
      (BitEncoding.natBits v).length ≤ Nat.log2 (2 + M) + 1 := by
    intro v hv
    exact Nat.le_trans (natBits_length_le_log2 v)
      (Nat.add_le_add_right (log2_mono (a := 2 + v) (b := 2 + M) (by omega)) 1)
  have hrs := hOp r.ropeSummary hf.2.2.2.2.2.1
  have h0op := hOp r.acc0Op hf.2.2.2.2.2.2.1
  have h1op := hOp r.acc1Op hf.2.2.2.2.2.2.2.1
  have hstk := hNat r.stkHandle hf.1
  have hsl := hNat r.slot hf.2.1
  have hsh := hNat r.scopeHandle hf.2.2.1
  have hva := hNat r.varShiftArg hf.2.2.2.1
  have hvf := hNat r.varShiftFn hf.2.2.2.2.1
  have hh0 := hNat r.acc0Handle hf.2.2.2.2.2.2.2.2.1
  have hh1 := hNat r.acc1Handle hf.2.2.2.2.2.2.2.2.2.1
  have hL : 1 ≤ Nat.log2 (2 + M) + 1 := Nat.succ_pos _
  simp only [BitEncoding.width, candW2CompPolMixRecordEnc, List.length_cons, List.length_append,
    hm, encDelim_length]
  dsimp only [M] at hrs h0op h1op hstk hsl hsh hva hvf hh0 hh1 hL
  omega

theorem candW2CompPolMixMgrEnc_width_le (m : CandW2CompPolMixMgr) :
    candW2CompPolMixMgrEnc.width m ≤ 33 * (Nat.log2 (2 + mgrMaxHandle m) + 1) := by
  cases m with
  | afL p g op h | afR p g op h =>
    have hL : 1 ≤ Nat.log2 (2 + max op.maxVal h) + 1 := Nat.succ_pos _
    have hop := Nat.le_trans (encodePolMixOp_length_le op)
      (Nat.mul_le_mul_left 11 (Nat.add_le_add_right
        (log2_mono (a := 2 + op.maxVal) (b := 2 + max op.maxVal h) (by omega)) 1))
    have hh := Nat.le_trans (natBits_length_le_log2 h)
      (Nat.add_le_add_right (log2_mono (a := 2 + h) (b := 2 + max op.maxVal h) (by omega)) 1)
    simp only [BitEncoding.width, candW2CompPolMixMgrEnc, mgrMaxHandle, List.length_cons, List.length_append]
    omega
  | afE fp fg fop fh bp bg bop bh =>
    have hL : 1 ≤ Nat.log2 (2 + max (max fop.maxVal fh) (max bop.maxVal bh)) + 1 := Nat.succ_pos _
    have hfop := Nat.le_trans (encodePolMixOp_length_le fop)
      (Nat.mul_le_mul_left 11 (Nat.add_le_add_right
        (log2_mono (a := 2 + fop.maxVal) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1))
    have hbop := Nat.le_trans (encodePolMixOp_length_le bop)
      (Nat.mul_le_mul_left 11 (Nat.add_le_add_right
        (log2_mono (a := 2 + bop.maxVal) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1))
    have hfh := Nat.le_trans (natBits_length_le_log2 fh)
      (Nat.add_le_add_right (log2_mono (a := 2 + fh) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1)
    have hbh := Nat.le_trans (natBits_length_le_log2 bh)
      (Nat.add_le_add_right (log2_mono (a := 2 + bh) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1)
    simp only [BitEncoding.width, candW2CompPolMixMgrEnc, mgrMaxHandle, List.length_cons, List.length_append, encDelim_length]
    omega

theorem candW2CompPolMixCostModel_cellBits_le {c : CandW2CompPolMixCell} {H : Nat}
    (hH : cellMaxHandle c ≤ H) :
    candW2CompPolMixCostModel.cellBits c ≤ 60 * (Nat.log2 (2 + H) + 1) := by
  have hlog := log2_mono (a := 2 + cellMaxHandle c) (b := 2 + H) (by omega)
  cases c with
  | core _ r =>
    have h := candW2CompPolMixRecordEnc_width_le r
    change candW2CompPolMixRecordEnc.width r ≤ 60 * (Nat.log2 (2 + H) + 1)
    simp only [cellMaxHandle] at hlog
    omega
  | manager _ m =>
    have h := candW2CompPolMixMgrEnc_width_le m
    change candW2CompPolMixMgrEnc.width m ≤ 60 * (Nat.log2 (2 + H) + 1)
    simp only [cellMaxHandle] at hlog
    omega

theorem candW2CompPolMixCostModel_maxCellBits_le {g : Net CandW2CompPolMixCell} {H : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) :
    candW2CompPolMixCostModel.maxCellBits g ≤ 60 * (Nat.log2 (2 + H) + 1) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.maxCellBits
  rw [netMaxVal_le_iff] at hH
  dsimp only at hH ⊢
  induction nodes with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2CompPolMixCostModel_cellBits_le (hH i c List.mem_cons_self)
    have htl := ih (fun j d hj => hH j d (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨hc, htl⟩

theorem candW2CompPolMixCostModel_netBits_le {g : Net CandW2CompPolMixCell} {H : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) :
    candW2CompPolMixCostModel.netBits g ≤ g.nodes.length * (60 * (Nat.log2 (2 + H) + 1)) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.netBits
  rw [netMaxVal_le_iff] at hH
  dsimp only at hH ⊢
  induction nodes with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2CompPolMixCostModel_cellBits_le (hH i c List.mem_cons_self)
    have htl := ih (fun j d hj => hH j d (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### Local Handle-Growth Bounds & Global Trace Invariant (`liveMaxVal cellMaxHandle ≤ max A (n+1) + 9u`) -/

private theorem recordMaxHandle_le_of_fields {r : CandW2CompressedPolMixRecord} {B : Nat}
    (h0 : r.stkHandle ≤ B)
    (h1 : r.slot ≤ B) (h2 : r.scopeHandle ≤ B) (h3 : r.varShiftArg ≤ B) (h4 : r.varShiftFn ≤ B)
    (h5 : r.ropeSummary.maxVal ≤ B) (h6 : r.acc0Op.maxVal ≤ B) (h7 : r.acc1Op.maxVal ≤ B)
    (h8 : r.acc0Handle ≤ B) (h9 : r.acc1Handle ≤ B) :
    recordMaxHandle r ≤ B := by
  unfold recordMaxHandle recordCoordMax
  exact Nat.max_le.mpr ⟨h0, Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, Nat.max_le.mpr ⟨h3,
    Nat.max_le.mpr ⟨h4, Nat.max_le.mpr ⟨h5, Nat.max_le.mpr ⟨h6, Nat.max_le.mpr ⟨h7,
      Nat.max_le.mpr ⟨h8, h9⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem absorbOne_bounds (arena : StackArena) (op : PolMixOp) (fg : Bool) (fh : Nat)
    (r : CandW2CompressedPolMixRecord) :
    recordMaxHandle (absorbOne arena op fg fh r) ≤
      max arena.nodes.length (max (max op.maxVal fh) (recordMaxHandle r) + 1) := by
  have ⟨hSlot, hStk⟩ := arenaLookupOp_bounds arena op r.slot r.stkHandle
  have hf := recordMaxHandle_fields_le r
  apply recordMaxHandle_le_of_fields <;> dsimp only [absorbOne] <;> omega

private theorem absorbStep_bounds (arena : StackArena) (m : CandW2CompPolMixMgr)
    (r : CandW2CompressedPolMixRecord) :
    recordMaxHandle (absorbStep arena m r) ≤
      max arena.nodes.length (max (mgrMaxHandle m) (recordMaxHandle r) + 1) := by
  cases m with
  | afL _ fg op fh | afR _ fg op fh =>
    have h := absorbOne_bounds arena op fg fh r
    simp only [absorbStep, mgrMaxHandle]; omega
  | afE _ fg fop fh _ _ bop bh =>
    have h := absorbOne_bounds arena fop fg fh r
    simp only [absorbStep, mgrMaxHandle]; omega

private theorem fuseManagers_bounds (mA mB : CandW2CompPolMixMgr) (orient : Polarity)
    (m : CandW2CompPolMixMgr) (hf : fuseManagers mA mB = some (orient, m)) :
    mgrMaxHandle m ≤ max (mgrMaxHandle mA) (mgrMaxHandle mB) := by
  cases mA <;> cases mB <;> simp only [fuseManagers] at hf
  all_goals try (split at hf <;> cases hf)
  all_goals try cases hf
  all_goals simp only [mgrMaxHandle]; omega

private theorem rawChildRecord_bounds (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (k : Nat) (t : Tag) :
    recordMaxHandle (rawChildRecord tagA tagB same rA rB k t) ≤
      max (recordMaxHandle rA) (recordMaxHandle rB) + 1 := by
  have hfA := recordMaxHandle_fields_le rA
  have hfB := recordMaxHandle_fields_le rB
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  have h1B : 1 ≤ B := Nat.succ_pos _
  have h0B : 0 ≤ B := Nat.zero_le _
  have hDef : recordMaxHandle default ≤ B := Nat.zero_le _
  have hNext : max (recordCoordMax rA) (recordCoordMax rB) + 1 ≤ B := by
    have := hfA.2.2.2.2.2.2.2.2.2.2; have := hfB.2.2.2.2.2.2.2.2.2.2; dsimp only [B]; omega
  have hFresh : ∀ (m : FPlusMode),
      recordMaxHandle ⟨false, false, m, false, 1, 1, max (recordCoordMax rA) (recordCoordMax rB) + 1,
        0, 0, .id, .id, .id, 0, 0⟩ ≤ B := fun m =>
    recordMaxHandle_le_of_fields h1B h1B hNext h0B h0B h0B h0B h0B h0B h0B
  have hA : recordMaxHandle rA ≤ B := by dsimp only [B]; omega
  have hB : recordMaxHandle rB ≤ B := by dsimp only [B]; omega
  have hCopyA : recordMaxHandle { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ B :=
    recordMaxHandle_le_of_fields (Nat.le_trans hfA.1 hA) (Nat.le_trans hfA.2.1 hA)
      (Nat.le_trans hfA.2.2.1 hA) (Nat.le_trans hfA.2.2.2.1 hA) (Nat.le_trans hfA.2.2.2.2.1 hA)
      h0B h0B h0B h0B h0B
  have hCopyB : recordMaxHandle { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ B :=
    recordMaxHandle_le_of_fields (Nat.le_trans hfB.1 hB) (Nat.le_trans hfB.2.1 hB)
      (Nat.le_trans hfB.2.2.1 hB) (Nat.le_trans hfB.2.2.2.1 hB) (Nat.le_trans hfB.2.2.2.2.1 hB)
      h0B h0B h0B h0B h0B
  have hStripA : recordMaxHandle ⟨false, false, rA.mode, false, rA.slot, rA.stkHandle, rA.scopeHandle,
      0, 0, .id, .id, .id, 0, 0⟩ ≤ B :=
    recordMaxHandle_le_of_fields (Nat.le_trans hfA.1 hA) (Nat.le_trans hfA.2.1 hA)
      (Nat.le_trans hfA.2.2.1 hA) h0B h0B h0B h0B h0B h0B h0B
  have hStripB : recordMaxHandle ⟨false, false, rB.mode, false, rB.slot, rB.stkHandle, rB.scopeHandle,
      0, 0, .id, .id, .id, 0, 0⟩ ≤ B :=
    recordMaxHandle_le_of_fields (Nat.le_trans hfB.1 hB) (Nat.le_trans hfB.2.1 hB)
      (Nat.le_trans hfB.2.2.1 hB) h0B h0B h0B h0B h0B h0B h0B
  have hWild : recordMaxHandle (match t with
      | .eraPos | .eraNeg => default
      | _ => ⟨false, false, .polPos, false, 1, 1, max (recordCoordMax rA) (recordCoordMax rB) + 1,
              0, 0, .id, .id, .id, 0, 0⟩) ≤ B := by
    cases t with
    | eraPos | eraNeg => exact hDef
    | _ => exact hFresh .polPos
  change recordMaxHandle (rawChildRecord tagA tagB same rA rB k t) ≤ B
  unfold rawChildRecord
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals
    first
    | exact hWild
    | (by_cases hk : k < 2
       · simp only [hk, ↓reduceIte]; first | exact hCopyA | exact hCopyB
       · simp only [hk, ↓reduceIte]; first | exact hStripB | exact hStripA)
    | (by_cases hk : (k == 0) = true
       · simp only [hk, ↓reduceIte]; first | exact hCopyA | exact hCopyB
       · simp only [hk]; first | exact hCopyB | exact hFresh .polNeg)
    | (by_cases hk : (k == 2) = true
       · simp only [hk, ↓reduceIte]; exact hCopyA
       · simp only [hk]; exact hCopyB)
    | (cases same
       · simp only [Bool.false_eq_true, ↓reduceIte]
         by_cases hk : k < 2
         · simp only [hk, ↓reduceIte]; exact hStripB
         · simp only [hk, ↓reduceIte]; exact hStripA
       · simp only [↓reduceIte]; exact hDef)

private theorem emittedCoreMgr_bounds (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (k : Nat) (m : CandW2CompPolMixMgr)
    (hm : emittedCoreMgr tagA tagB same rA rB k = some m) :
    mgrMaxHandle m ≤ max (recordMaxHandle rA) (recordMaxHandle rB) := by
  have hfA := recordMaxHandle_fields_le rA
  have hfB := recordMaxHandle_fields_le rB
  unfold emittedCoreMgr at hm
  cases tagA <;> cases tagB <;> dsimp only at hm
  all_goals try cases hm
  · cases h2 : (k == 2) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hm
    · cases h3 : (k == 3) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
      · cases hm
      · cases hr : rB.acc0 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
        · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
        · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
    · cases hr : rB.acc0 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
      · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
      · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
  · cases h2 : (k == 2) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hm
    · cases h3 : (k == 3) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
      · cases hm
      · by_cases hv : rA.varShiftFn > 0
        · simp only [hv, ↓reduceIte, Option.some.injEq] at hm
          subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
        · simp only [hv, ↓reduceIte] at hm
          cases hr : rB.acc0 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
          · cases hm
          · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
    · by_cases hv : rA.varShiftArg > 0
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hm
        subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
      · simp only [hv, ↓reduceIte] at hm
        cases hr : rB.acc0 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
        · cases hm
        · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
  · cases h2 : (k == 2) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hm
    · cases h3 : (k == 3) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
      · cases hm
      · cases hr : rA.acc1 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
        · cases hm
        · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
    · by_cases hv : rB.varShiftArg > 0
      · simp only [hv, ↓reduceIte, Option.some.injEq] at hm
        subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
      · simp only [hv, ↓reduceIte] at hm
        cases hr : rA.acc0 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
        · cases hm
        · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
  · cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm
      cases h0 : (k == 0) <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at hm
      · cases h1 : (k == 1) <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
        · cases h2 : (k == 2) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hm
          · cases h3 : (k == 3) <;> simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
            · cases hm
            · cases hr : rA.acc1 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
              · cases hm
              · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
          · cases hr : rA.acc0 <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
            · cases hm
            · subst hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
        · cases hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
      · cases hm; simp only [mgrMaxHandle, PolMixOp.maxVal]; omega
    · simp at hm

private theorem optAttachCoreMgr_all_bounds {k : Nat} {o : Polarity} {om : Option CandW2CompPolMixMgr}
    {g : Net CandW2CompPolMixCell} {B L : Nat}
    (hg : netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ L)
    (hm : ∀ m, om = some m → mgrMaxHandle m ≤ B) :
    netMaxVal cellMaxHandle (optAttachCoreMgr k o om g) ≤ B ∧
    (optAttachCoreMgr k o om g).nodes.length ≤ L + 1 := by
  cases om with
  | none => dsimp only [optAttachCoreMgr]; exact ⟨hg.1, by omega⟩
  | some m =>
    have hmb := hm m rfl
    simp only [optAttachCoreMgr, attachCoreMgr, netMaxVal, List.map_cons, List.foldr_cons,
      cellMaxHandle, List.length_cons] at hg ⊢
    exact ⟨Nat.max_le.mpr ⟨hmb, hg.1⟩, by omega⟩

private theorem decorateCommitRhs_all_bounds (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (base : Net Tag) (hLen : base.nodes.length ≤ 4) :
    let rhs := decorateCommitRhs tagA tagB same rA rB base
    netMaxVal cellMaxHandle rhs ≤ max (recordMaxHandle rA) (recordMaxHandle rB) + 1 ∧
    rhs.nodes.length ≤ 8 := by
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  have hBase0 : ∀ ta tb,
      let g0 : Net CandW2CompPolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      netMaxVal cellMaxHandle g0 ≤ B ∧ g0.nodes.length ≤ 4 := by
    intro ta tb
    refine ⟨?_, by simpa using hLen⟩
    rw [netMaxVal_le_iff]; intro id c hmem
    obtain ⟨⟨k, t⟩, _, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    exact rawChildRecord_bounds ta tb same rA rB k t
  have hEmLe : ∀ (ta tb : Tag) (s : Bool) (k : Nat) (m : CandW2CompPolMixMgr),
      emittedCoreMgr ta tb s rA rB k = some m → mgrMaxHandle m ≤ B := by
    intro ta tb s k m hm
    have hb := emittedCoreMgr_bounds ta tb s rA rB k m hm
    omega
  unfold decorateCommitRhs
  cases tagA <;> cases tagB <;> dsimp only
  all_goals try exact ⟨(hBase0 _ _).1, Nat.le_trans (hBase0 _ _).2 (by decide)⟩
  · have s1 := optAttachCoreMgr_all_bounds (k := 2) (o := .neg) (hBase0 .lam .dupNeg) (hEmLe .lam .dupNeg same 2)
    have s2 := optAttachCoreMgr_all_bounds (k := 3) (o := .pos) s1 (hEmLe .lam .dupNeg same 3)
    exact ⟨s2.1, Nat.le_trans s2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_all_bounds (k := 2) (o := .pos) (hBase0 .lapp .dupNeg) (hEmLe .lapp .dupNeg same 2)
    have s2 := optAttachCoreMgr_all_bounds (k := 3) (o := .pos) s1 (hEmLe .lapp .dupNeg same 3)
    exact ⟨s2.1, Nat.le_trans s2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_all_bounds (k := 2) (o := .pos) (hBase0 .dupPos .app) (hEmLe .dupPos .app same 2)
    have s2 := optAttachCoreMgr_all_bounds (k := 3) (o := .neg) s1 (hEmLe .dupPos .app same 3)
    exact ⟨s2.1, Nat.le_trans s2.2 (by decide)⟩
  · cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have s0 := optAttachCoreMgr_all_bounds (k := 0) (o := .pos) (hBase0 .dupPos .dupNeg) (hEmLe .dupPos .dupNeg false 0)
      have s1 := optAttachCoreMgr_all_bounds (k := 1) (o := .pos) s0 (hEmLe .dupPos .dupNeg false 1)
      have s2 := optAttachCoreMgr_all_bounds (k := 2) (o := .neg) s1 (hEmLe .dupPos .dupNeg false 2)
      have s3 := optAttachCoreMgr_all_bounds (k := 3) (o := .neg) s2 (hEmLe .dupPos .dupNeg false 3)
      exact ⟨s3.1, Nat.le_trans s3.2 (by decide)⟩
    · simp only [↓reduceIte]
      exact ⟨(hBase0 _ _).1, Nat.le_trans (hBase0 _ _).2 (by decide)⟩

private theorem nativeRhs_nodes_le_4 (same : Bool) (tagA tagB : Tag) (base : Net Tag)
    (h : nativeRhs same tagA tagB = some base) :
    base.nodes.length ≤ 4 := by
  have hall : (nativeRhs same tagA tagB).all (fun n => decide (n.nodes.length ≤ 4)) = true := by
    cases same <;> cases tagA <;> cases tagB <;> decide +kernel
  rw [h] at hall
  simpa using hall

theorem candW2CompPolMixRule_handle_and_size (arena : StackArena) (a b : CandW2CompPolMixCell)
    (patch : Patch CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (h : candW2CompPolMixRule arena a b = some patch) :
    netMaxVal cellMaxHandle patch.rhs ≤
      max arena.nodes.length (max (cellMaxHandle a) (cellMaxHandle b) + 1) ∧
    (patch.commit = none → patch.rhs.nodes.length ≤ 2 ∧ managerCount patch.rhs ≤ 1) ∧
    (patch.commit.isSome = true → patch.rhs.nodes.length ≤ 8 ∧ managerCount patch.rhs ≤ 4) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2CompPolMixRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2CompPolMixRule] at h
        | neg =>
          simp only [candW2CompPolMixRule, Option.some.injEq] at h; subst h
          cases hf : fuseManagers mA mB with
          | none =>
            refine ⟨by simp [netMaxVal], fun _ => by simp [managerCount], fun hc => by cases hc⟩
          | some pm =>
            rcases pm with ⟨orient, m⟩
            have hmH := fuseManagers_bounds mA mB orient m hf
            cases orient <;>
              (simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                cellMaxHandle, List.length_cons, List.length_nil,
                managerCount, List.countP_cons, List.countP_nil, ↓reduceIte]
               exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩)
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbStep_bounds arena mA rB
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, List.length_cons, List.length_nil,
              managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
          | afE fp fg fop fh bp bg bop bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simp only [beq_self_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, List.length_cons, List.length_nil,
                managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true]
              exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp only [heraB, Bool.false_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, mgrMaxHandle, List.length_cons,
                List.length_nil, managerCount, List.countP_cons, List.countP_nil] at habs ⊢
              exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2CompPolMixRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2CompPolMixRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbStep_bounds arena mB rA
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, List.length_cons, List.length_nil,
              managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
          | afE fp fg fop fh bp bg bop bh =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simp only [beq_self_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, List.length_cons, List.length_nil,
                managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true]
              exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp only [heraB, Bool.false_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, mgrMaxHandle, List.length_cons,
                List.length_nil, managerCount, List.countP_cons, List.countP_nil] at habs ⊢
              exact ⟨by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2CompPolMixRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2CompPolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (compPolMixDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hLen := nativeRhs_nodes_le_4 _ _ _ _ hnat
            have ⟨hMax, hNodes⟩ := decorateCommitRhs_all_bounds tagA tagB
              (compPolMixDecision rA rB) rA rB base hLen
            have hPhys := decorateCommitRhs_phys_bound tagA tagB (compPolMixDecision rA rB) rA rB base
            have hMgr : managerCount (decorateCommitRhs tagA tagB (compPolMixDecision rA rB) rA rB base) ≤ 4 := by
              have h4 : ∀ g : Net CandW2CompPolMixCell, 4 * managerCount g ≤ netWeight physCellPhi g := by
                intro g; rcases g with ⟨ns, ws⟩; unfold managerCount netWeight; dsimp only
                induction ns with
                | nil => simp
                | cons hd tl ih =>
                  rcases hd with ⟨_, c⟩
                  cases c with
                  | core t r =>
                    have hw : physCellPhi (.core t r) = 0 := rfl
                    simp only [List.countP_cons, List.map_cons, List.sum_cons, Bool.false_eq_true,
                      ↓reduceIte, hw]; omega
                  | manager s m =>
                    have hge := (physCellPhi_mgr_bounds s m).1
                    simp only [List.countP_cons, List.map_cons, List.sum_cons, ↓reduceIte]; omega
              have := h4 (decorateCommitRhs tagA tagB (compPolMixDecision rA rB) rA rB base)
              omega
            refine ⟨by dsimp only [cellMaxHandle] at *; omega,
              fun hc => Option.noConfusion hc, fun _ => ⟨hNodes, hMgr⟩⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2CompPolMixRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2CompPolMixRule, hcond] at h

theorem candW2CompPolMix_initial_bounds (A : Placement) (t : Term) :
    netMaxVal cellMaxHandle (candW2CompPolMixInitial A t) ≤ (compileRoot A t).nodes.length + 1 := by
  rw [netMaxVal_le_iff]; intro id c hmem
  obtain ⟨⟨j, tag⟩, hj, heq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  have hlt := compileRoot_id_lt_length A t (j, tag) hj
  have hsh := initialVarShifts_le (compileRoot A t) j
  simp only [cellMaxHandle, recordMaxHandle, recordCoordMax, candW2CompPolMixInitRecord, PolMixOp.maxVal]
  omega

theorem candW2CompPolMix_step_invariant {arena : StackArena}
    {g h : Live (candW2CompPolMix arena)} {hc : HardwareCharge}
    (step : LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel g hc h) :
    liveMaxVal cellMaxHandle h ≤ max arena.nodes.length (liveMaxVal cellMaxHandle g + 1) := by
  rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
  change MeasuredFire (candW2CompPolMix arena).toMachine candW2CompPolMixCostModel gv hc hv at step
  change graphMaxVal cellMaxHandle hv ≤ max arena.nodes.length (graphMaxVal cellMaxHandle gv + 1)
  cases step with
  | @fire raw i j a b patch enabled choice =>
    have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
    have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
    have hconH := netMaxVal_contract_le
      (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) cellMaxHandle raw patch.rhs i j a b
    have hhs := candW2CompPolMixRule_handle_and_size arena a b patch choice
    change netMaxVal cellMaxHandle (contract _ raw i j a b patch.rhs) ≤
      max arena.nodes.length (netMaxVal cellMaxHandle raw + 1)
    omega

private theorem length_eq_silent_plus_commit (cs : List Charge) :
    cs.length = silentCount cs + (cs.filterMap Charge.commit).length := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    rw [List.length_cons, silentCount_cons, commitCount_cons]
    cases hc : c.commit <;> simp <;> omega

/-- **Global Compressed Handle Invariant (`candW2CompPolMix_trace_handle_bound`)**:
    Along ANY finite trace of `candW2CompPolMix arena` with `u` commits:
    `liveMaxVal cellMaxHandle g ≤ max arena.nodes.length (n + 1) + 9 * u`!
    Notice: ZERO dependence on decoded `stk.length`! -/
theorem candW2CompPolMix_trace_handle_bound {arena : StackArena} {A t} (ct : t.Closed)
    {pre : List HardwareCharge} {g : Live (candW2CompPolMix arena)}
    (path : Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) pre
      (start (candW2CompPolMix arena) A t ct) g) :
    liveMaxVal cellMaxHandle g ≤
      max arena.nodes.length ((compileRoot A t).nodes.length + 1) +
        9 * (pre.filterMap fun e => e.base.commit).length := by
  have hAux : ∀ {s u : Live (candW2CompPolMix arena)} {xs : List HardwareCharge},
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) xs s u →
      liveMaxVal cellMaxHandle u ≤ max arena.nodes.length (liveMaxVal cellMaxHandle s) + xs.length := by
    intro s u xs tr
    induction tr with
    | nil => simp; omega
    | @cons s hc m tail u edge _ ih =>
      have h1 := candW2CompPolMix_step_invariant edge
      simp only [List.length_cons]
      omega
  have hInit := candW2CompPolMix_initial_bounds A t
  have hH := hAux path
  have hLive := trace_toLiveFire path
  have hSil := candW2CompPolMix_silent_steps_8u ct hLive
  have hSplit := length_eq_silent_plus_commit (pre.map HardwareCharge.base)
  have hMapCom : ((pre.map HardwareCharge.base).filterMap Charge.commit).length =
      (pre.filterMap fun e => e.base.commit).length := by
    rw [List.filterMap_map]; rfl
  simp only [List.length_map, hMapCom] at hSplit hSil
  have hH0 : liveMaxVal cellMaxHandle (start (candW2CompPolMix arena) A t ct) ≤
      (compileRoot A t).nodes.length + 1 := hInit
  omega

/-- Width constant for arbitrary fixed `arena : StackArena`: `60 * (log₂(2 + arena.nodes.length) + 6)`. -/
def compWidthConst (arena : StackArena) : Nat :=
  60 * (Nat.log2 (2 + arena.nodes.length) + 6)

private theorem log2_arena_handle_le (arena : StackArena) (n U : Nat) :
    Nat.log2 (2 + (max arena.nodes.length (n + 1) + 9 * U + 1)) + 1 ≤
      (Nat.log2 (2 + arena.nodes.length) + 6) * (Nat.log2 (2 + n + U) + 1) := by
  have h1 : 2 + (max arena.nodes.length (n + 1) + 9 * U + 1) ≤
      (2 + arena.nodes.length) * (16 * (2 + n + U)) := by
    have hA : arena.nodes.length ≤ (2 + arena.nodes.length) * 1 := by omega
    have hB : 1 ≤ 16 * (2 + n + U) := by omega
    have hA1 : arena.nodes.length ≤ (2 + arena.nodes.length) * (16 * (2 + n + U)) :=
      Nat.le_trans hA (Nat.mul_le_mul_left (2 + arena.nodes.length) hB)
    have hN : n + 1 + 9 * U + 3 ≤ 16 * (2 + n + U) := by omega
    have hM2 : 2 * (16 * (2 + n + U)) ≤ (2 + arena.nodes.length) * (16 * (2 + n + U)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hMax : max arena.nodes.length (n + 1) + 9 * U + 3 ≤
        arena.nodes.length + (n + 1 + 9 * U + 3) := by omega
    have hSum : arena.nodes.length + (n + 1 + 9 * U + 3) ≤
        (2 + arena.nodes.length) * (16 * (2 + n + U)) := by
      have hLeft : arena.nodes.length * 1 ≤ arena.nodes.length * (16 * (2 + n + U)) :=
        Nat.mul_le_mul_left _ hB
      have hMul : (2 + arena.nodes.length) * (16 * (2 + n + U)) =
          2 * (16 * (2 + n + U)) + arena.nodes.length * (16 * (2 + n + U)) :=
        Nat.add_mul 2 arena.nodes.length _
      omega
    omega
  have h2 := log2_mono h1
  have h3 := log2_mul_le (2 + arena.nodes.length) (16 * (2 + n + U))
  have h4 := log2_mul16_le (2 + n + U)
  have hL : 1 ≤ Nat.log2 (2 + n + U) + 1 := Nat.succ_pos _
  have hProd : (Nat.log2 (2 + arena.nodes.length) + 6) * 1 ≤
      (Nat.log2 (2 + arena.nodes.length) + 6) * (Nat.log2 (2 + n + U) + 1) :=
    Nat.mul_le_mul_left _ hL
  have hProd2 : 6 * (Nat.log2 (2 + n + U) + 1) ≤
      (Nat.log2 (2 + arena.nodes.length) + 6) * (Nat.log2 (2 + n + U) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hExpand : (Nat.log2 (2 + arena.nodes.length) + 6) * (Nat.log2 (2 + n + U) + 1) =
      Nat.log2 (2 + arena.nodes.length) * (Nat.log2 (2 + n + U) + 1) + 6 * (Nat.log2 (2 + n + U) + 1) :=
    Nat.add_mul _ _ _
  have hA2 : Nat.log2 (2 + arena.nodes.length) * 1 ≤
      Nat.log2 (2 + arena.nodes.length) * (Nat.log2 (2 + n + U) + 1) :=
    Nat.mul_le_mul_left _ hL
  omega

/-- **4-Component Model W2 Potential (`candW2CompPolMixPotentialComponents`)**:
    Total potential `Ψ(n, U, g) = 4 * liveWeight physCellPhi g * w2WidthBound c_w n U`. -/
def candW2CompPolMixPotentialComponents (arena : StackArena) (c_w : Nat) :
    PotentialComponentsW2 (candW2CompPolMix arena) where
  phiNet    n U g := liveWeight physCellPhi g * w2WidthBound c_w n U
  phiRope   n U g := liveWeight physCellPhi g * w2WidthBound c_w n U
  phiQuery  n U g := liveWeight physCellPhi g * w2WidthBound c_w n U
  phiMemory n U g := liveWeight physCellPhi g * w2WidthBound c_w n U

theorem candW2CompPolMixPotentialComponents_total_eq (arena : StackArena) (c_w n U : Nat)
    (g : Live (candW2CompPolMix arena)) :
    (candW2CompPolMixPotentialComponents arena c_w).total n U g =
      4 * liveWeight physCellPhi g * w2WidthBound c_w n U := by
  unfold PotentialComponentsW2.total candW2CompPolMixPotentialComponents
  dsimp only
  have h1 : ∀ a b : Nat, a * b + a * b + a * b + a * b = 4 * a * b := fun a b => by
    rw [show 4 * a = a + a + a + a by omega, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact h1 _ _

/-- **UNCONDITIONAL LIVE BRIDGE `B5-W2` (`candW2CompPolMix_ramW2Cert`)**:
    Full `RAMPotentialW2.Certificate` with STRICTLY LOGARITHMIC `w2WidthBound (compWidthConst arena)`!
    Upgrades Track 31G's quadratic `polMixWidthBound` (`O(n·u)`) to `O(log(2 + n + u))`! -/
def candW2CompPolMix_ramW2Cert (arena : StackArena) :
    RAMPotentialW2.Certificate (candW2CompPolMix arena) candW2CompPolMixCostModel
      (fun n U => n * w2WidthBound (compWidthConst arena) n U)
      (fun n U => 76 * w2WidthBound (compWidthConst arena) n U)
      (w2WidthBound (compWidthConst arena)) where
  components := candW2CompPolMixPotentialComponents arena (compWidthConst arena)
  initBudget_mono n _ _ hle := Nat.mul_le_mul_left n (w2WidthBound_mono _ n hle)
  stepRate_mono n _ _ hle := Nat.mul_le_mul_left 76 (w2WidthBound_mono _ n hle)
  widthBound_mono n _ _ hle := w2WidthBound_mono _ n hle
  initialWork A t ct U := by
    let n := (compileRoot A t).nodes.length
    rw [candW2CompPolMix_initial_managerCount,
        candW2CompPolMixPotentialComponents_total_eq,
        candW2CompPolMix_initial_liveWeight arena physCellPhi (fun _ _ => rfl)]
    have hInit := candW2CompPolMix_initial_bounds A t
    have hBits := candW2CompPolMixCostModel_netBits_le hInit
    have hLen : (candW2CompPolMixInitial A t).nodes.length = n := by simp [candW2CompPolMixInitial, n]
    rw [hLen] at hBits
    have hLog := log2_arena_handle_le arena n U
    have hMono := log2_mono (a := 2 + (n + 1)) (b := 2 + (max arena.nodes.length (n + 1) + 9 * U + 1)) (by omega)
    have hCell : 60 * (Nat.log2 (2 + (n + 1)) + 1) ≤ w2WidthBound (compWidthConst arena) n U := by
      unfold w2WidthBound compWidthConst
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 60 (by omega)
    have hProd := Nat.mul_le_mul_left n hCell
    dsimp only [n] at hBits hProd ⊢
    change 0 + candW2CompPolMixCostModel.netBits (candW2CompPolMixInitial A t) +
        4 * 0 * w2WidthBound (compWidthConst arena) (compileRoot A t).nodes.length U ≤
      (compileRoot A t).nodes.length * w2WidthBound (compWidthConst arena) (compileRoot A t).nodes.length U
    omega
  stepWork {A t} ct {U pre g h hc} hpre edge hU := by
    let n := (compileRoot A t).nodes.length
    let W := w2WidthBound (compWidthConst arena) n U
    have hWpos : 360 ≤ W := by
      unfold W w2WidthBound compWidthConst
      have h1 : 1 ≤ Nat.log2 (2 + n + U) + 1 := Nat.succ_pos _
      have h2 : 360 ≤ 60 * (Nat.log2 (2 + arena.nodes.length) + 6) := by omega
      calc 360 = 360 * 1 := by omega
        _ ≤ 60 * (Nat.log2 (2 + arena.nodes.length) + 6) * (Nat.log2 (2 + n + U) + 1) :=
          Nat.mul_le_mul h2 h1
    have hLogA := log2_arena_handle_le arena n U
    have hMaxG := candW2CompPolMix_trace_handle_bound ct hpre
    have hSharp := candW2CompPolMix_live_sharp_step (liveMeasured_toLiveFire edge)
    rw [candW2CompPolMixPotentialComponents_total_eq, candW2CompPolMixPotentialComponents_total_eq]
    rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
    change MeasuredFire (candW2CompPolMix arena).toMachine candW2CompPolMixCostModel gv hc hv at edge
    change graphMaxVal cellMaxHandle gv ≤
      max arena.nodes.length (n + 1) + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
    change 2 * (if hc.base.commit.isNone then 1 else 0) + graphWeight physCellPhi hv ≤
      graphWeight physCellPhi gv + 16 * (if hc.base.commit.isSome then 1 else 0) at hSharp
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have hhs := candW2CompPolMixRule_handle_and_size arena a b patch choice
      change netMaxVal cellMaxHandle raw ≤
        max arena.nodes.length (n + 1) + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
      have hPreLeU : (pre.filterMap fun e => e.base.commit).length ≤ U := by
        have : (pre.filterMap fun e => e.base.commit).length ≤
            ((pre ++ [HardwareCharge.ofRule candW2CompPolMixCostModel a b patch]).filterMap fun e => e.base.commit).length := by
          simp [List.filterMap_append]
        exact Nat.le_trans this hU
      have hCellToW : ∀ H, H ≤ max arena.nodes.length (n + 1) + 9 * U + 1 →
          60 * (Nat.log2 (2 + H) + 1) ≤ W := by
        intro H hHH
        have hlm := log2_mono (a := 2 + H) (b := 2 + (max arena.nodes.length (n + 1) + 9 * U + 1)) (by omega)
        unfold W w2WidthBound compWidthConst
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 60 (by omega)
      have haB : candW2CompPolMixCostModel.cellBits a ≤ W :=
        Nat.le_trans (candW2CompPolMixCostModel_cellBits_le (H := max arena.nodes.length (n + 1) + 9 * U + 1) (by omega))
          (hCellToW _ (Nat.le_refl _))
      have hbB : candW2CompPolMixCostModel.cellBits b ≤ W :=
        Nat.le_trans (candW2CompPolMixCostModel_cellBits_le (H := max arena.nodes.length (n + 1) + 9 * U + 1) (by omega))
          (hCellToW _ (Nat.le_refl _))
      have hRhsH : netMaxVal cellMaxHandle patch.rhs ≤ max arena.nodes.length (n + 1) + 9 * U + 1 := by omega
      have hRhsBits : candW2CompPolMixCostModel.netBits patch.rhs ≤ patch.rhs.nodes.length * W :=
        Nat.le_trans (candW2CompPolMixCostModel_netBits_le hRhsH)
          (Nat.mul_le_mul_left _ (hCellToW _ (Nat.le_refl _)))
      have hComp : (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).computeWork ≤ 3 * W := by
        change 1 + candW2CompPolMixCostModel.cellBits a + candW2CompPolMixCostModel.cellBits b + 0 ≤ 3 * W
        omega
      cases hcom : patch.commit with
      | none =>
        have ⟨hRhsNodes, hRhsMgr⟩ := hhs.2.1 hcom
        have hBorn : candW2CompPolMixCostModel.netBits patch.rhs ≤ 2 * W :=
          Nat.le_trans hRhsBits (Nat.mul_le_mul_right W hRhsNodes)
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_none, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hSharp
        have hPhiDrop : 4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W + 8 * W ≤
            4 * graphWeight physCellPhi (graphOf raw) * W := by
          have hMul := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hSharp)
          calc
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W + 8 * W
                = 4 * (2 + graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs))) * W := by
                    simp only [Nat.mul_add, Nat.add_mul]; omega
            _ ≤ 4 * graphWeight physCellPhi (graphOf raw) * W := hMul
        change (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).computeWork +
            managerCount patch.rhs + candW2CompPolMixCostModel.netBits patch.rhs +
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W ≤
          4 * graphWeight physCellPhi (graphOf raw) * W +
            commitCredit (76 * W) ⟨patch.commit, managerCount patch.rhs⟩
        simp only [commitCredit, hcom, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      | some act =>
        have ⟨hRhsNodes, hRhsMgr⟩ := hhs.2.2 (by simp [hcom])
        have hBorn : candW2CompPolMixCostModel.netBits patch.rhs ≤ 8 * W :=
          Nat.le_trans hRhsBits (Nat.mul_le_mul_right W hRhsNodes)
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hSharp
        have hPhiGrow : 4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W ≤
            4 * graphWeight physCellPhi (graphOf raw) * W + 64 * W := by
          have hMul := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hSharp)
          calc
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W
                ≤ 4 * (graphWeight physCellPhi (graphOf raw) + 16) * W := hMul
            _ = 4 * graphWeight physCellPhi (graphOf raw) * W + 64 * W := by
                  simp only [Nat.mul_add, Nat.add_mul]
        change (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).computeWork +
            managerCount patch.rhs + candW2CompPolMixCostModel.netBits patch.rhs +
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W ≤
          4 * graphWeight physCellPhi (graphOf raw) * W +
            commitCredit (76 * W) ⟨patch.commit, managerCount patch.rhs⟩
        simp only [commitCredit, hcom, Option.isSome_some, ↓reduceIte]
        omega
  initialWidth A t _ := by
    let n := (compileRoot A t).nodes.length
    have hInit := candW2CompPolMix_initial_bounds A t
    have h := candW2CompPolMixCostModel_maxCellBits_le hInit
    have hLog := log2_arena_handle_le arena n 0
    have hMono := log2_mono (a := 2 + (n + 1)) (b := 2 + (max arena.nodes.length (n + 1) + 9 * 0 + 1)) (by omega)
    change candW2CompPolMixCostModel.maxCellBits (candW2CompPolMixInitial A t) ≤
      w2WidthBound (compWidthConst arena) n 0
    unfold w2WidthBound compWidthConst
    rw [Nat.mul_assoc]
    dsimp only [n] at hLog hMono ⊢
    exact Nat.le_trans h (Nat.mul_le_mul_left 60 (by omega))
  stepWidth {A t} ct {pre g h hc} hpre edge := by
    let n := (compileRoot A t).nodes.length
    have hMaxG := candW2CompPolMix_trace_handle_bound ct hpre
    rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
    change MeasuredFire (candW2CompPolMix arena).toMachine candW2CompPolMixCostModel gv hc hv at edge
    change graphMaxVal cellMaxHandle gv ≤
      max arena.nodes.length (n + 1) + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      change netMaxVal cellMaxHandle raw ≤
        max arena.nodes.length (n + 1) + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
      have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have hhs := candW2CompPolMixRule_handle_and_size arena a b patch choice
      let u' := ((pre ++ [HardwareCharge.ofRule candW2CompPolMixCostModel a b patch]).filterMap fun e => e.base.commit).length
      have hUge : (pre.filterMap fun e => e.base.commit).length ≤ u' := by
        simp [u', List.filterMap_append]
      have hLogA := log2_arena_handle_le arena n u'
      have hToW : 60 * (Nat.log2 (2 + (max arena.nodes.length (n + 1) + 9 * u' + 1)) + 1) ≤
          w2WidthBound (compWidthConst arena) n u' := by
        unfold w2WidthBound compWidthConst
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 60 hLogA
      have haB : candW2CompPolMixCostModel.cellBits a ≤ w2WidthBound (compWidthConst arena) n u' :=
        Nat.le_trans (candW2CompPolMixCostModel_cellBits_le (H := max arena.nodes.length (n + 1) + 9 * u' + 1) (by omega)) hToW
      have hbB : candW2CompPolMixCostModel.cellBits b ≤ w2WidthBound (compWidthConst arena) n u' :=
        Nat.le_trans (candW2CompPolMixCostModel_cellBits_le (H := max arena.nodes.length (n + 1) + 9 * u' + 1) (by omega)) hToW
      have hrB : candW2CompPolMixCostModel.maxCellBits patch.rhs ≤ w2WidthBound (compWidthConst arena) n u' :=
        Nat.le_trans (candW2CompPolMixCostModel_maxCellBits_le (H := max arena.nodes.length (n + 1) + 9 * u' + 1) (by omega)) hToW
      change max (max (candW2CompPolMixCostModel.cellBits a) (candW2CompPolMixCostModel.cellBits b))
          (candW2CompPolMixCostModel.maxCellBits patch.rhs) ≤ w2WidthBound (compWidthConst arena) n u'
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨haB, hbB⟩, hrB⟩

/-- **UNCONDITIONAL `LogWidthRAM` UPGRADE (`candW2CompPolMix_logWidthRAM`)**:
    Peak touched cell bit-width is strictly `O(log(2 + n + u))` across ALL schedules and ALL
    closed UTLC terms! -/
theorem candW2CompPolMix_logWidthRAM (arena : StackArena) :
    LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel :=
  (candW2CompPolMix_ramW2Cert arena).logWidthRAM

/-- **UNCONDITIONAL `NearLinearRAM (c = 1)` UPGRADE (`candW2CompPolMix_nearLinearRAM`)**:
    STRICTLY UPGRADES Track 31G from cubic `PolyRAM (k = 3)` to UNCONDITIONAL
    `NearLinearRAM` with **`c = 1`** (`O((1 + n + u) * (log₂(2 + n + u) + 1))`)! -/
theorem candW2CompPolMix_nearLinearRAM (arena : StackArena) {o : Oracle}
    {read : Observer CandW2CompressedPolMixRecord CandW2CompPolMixMgr}
    {obs : ReferenceObservation} (sim : Refinement o (candW2CompPolMix arena) read obs) :
    NearLinearRAM o (candW2CompPolMix arena) candW2CompPolMixCostModel := by
  refine (candW2CompPolMix_ramW2Cert arena).nearLinearRAM
    (C := 76 * compWidthConst arena) (c := 1) sim (fun n u => ?_)
  unfold nearLinearBound polylogFactor w2WidthBound
  simp only [Nat.pow_one]
  let L := Nat.log2 (2 + n + u) + 1
  let K := compWidthConst arena
  have h1 : n * (K * L) + u * (76 * (K * L)) = (n + 76 * u) * (K * L) := by
    rw [Nat.add_mul]; ac_rfl
  have h2 : n + 76 * u ≤ 76 * (1 + n + u) := by omega
  change n * (K * L) + u * (76 * (K * L)) ≤ 76 * K * (1 + n + u) * L
  calc n * (K * L) + u * (76 * (K * L))
      = (n + 76 * u) * (K * L) := h1
    _ ≤ (76 * (1 + n + u)) * (K * L) := Nat.mul_le_mul_right _ h2
    _ = 76 * K * (1 + n + u) * L := by ac_rfl

/-- **UNIFORM-CONSTANT (`c_w = 300, C = 22800, c = 1`) TRACE-BOUND THEOREM**:
    Whenever `arena.nodes.length ≤ 2 + 4 * u` (which holds for EVERY run's own persistent
    `StackArena`!), BOTH peak cell bit-width AND total `HardwareCost.work` satisfy
    **ABSOLUTE CONSTANT** `LogWidthRAM (c_w = 300)` and `NearLinearRAM (C = 22800, c = 1)` bounds
    (ZERO dependence on `arena`, `A`, `t`, or `u`!) -/
theorem candW2CompPolMix_uniform_nearLinear_prefix {arena : StackArena} {A t} (ct : t.Closed)
    {hcs : List HardwareCharge} {g : Live (candW2CompPolMix arena)}
    (path : Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
      (start (candW2CompPolMix arena) A t ct) g)
    (hArenaSize : arena.nodes.length ≤ 2 + 4 * (hcs.filterMap fun e => e.base.commit).length) :
    let n := (compileRoot A t).nodes.length
    let u := (hcs.filterMap fun e => e.base.commit).length
    peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial A t)) hcs ≤
      300 * (Nat.log2 (2 + n + u) + 1) ∧
    HardwareCost.work (managerCount ((candW2CompPolMix arena).initial A t))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial A t)) hcs ≤
      nearLinearBound 22800 1 n u := by
  let n := (compileRoot A t).nodes.length
  let u := (hcs.filterMap fun e => e.base.commit).length
  let W := 300 * (Nat.log2 (2 + n + u) + 1)
  have hLogUnif : ∀ H, H ≤ max arena.nodes.length (n + 1) + 9 * u + 1 →
      60 * (Nat.log2 (2 + H) + 1) ≤ W := by
    intro H hH
    have h1 : 2 + H ≤ 16 * (2 + n + u) := by omega
    have h2 := log2_mono h1
    have h3 := log2_mul16_le (2 + n + u)
    dsimp only [W]; omega
  have hWpos : 300 ≤ W := by
    have : 1 ≤ Nat.log2 (2 + n + u) + 1 := Nat.succ_pos _
    dsimp only [W]; omega
  -- Step-by-step induction over any suffix starting from `pre`
  have hSeg : ∀ {ps xs : List HardwareCharge} {s z : Live (candW2CompPolMix arena)},
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) ps
        (start (candW2CompPolMix arena) A t ct) s →
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) xs s z →
      ((ps ++ xs).filterMap fun e => e.base.commit).length ≤ u →
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial A t)) xs ≤ W ∧
      HardwareCost.work 0 0 xs + 4 * liveWeight physCellPhi z * W ≤
        4 * liveWeight physCellPhi s * W + (xs.filterMap fun e => e.base.commit).length * (76 * W) := by
    intro ps xs s z preRun segRun hU
    induction segRun generalizing ps with
    | nil =>
      refine ⟨?_, by simp [HardwareCost.work]⟩
      have hInit := candW2CompPolMix_initial_bounds A t
      exact Nat.le_trans (candW2CompPolMixCostModel_maxCellBits_le hInit)
        (hLogUnif (n + 1) (by omega))
    | @cons s hc m tail z edge rest ih =>
      have hPreLe : (ps.filterMap fun e => e.base.commit).length ≤ u := by
        have : (ps.filterMap fun e => e.base.commit).length ≤
            ((ps ++ hc :: tail).filterMap fun e => e.base.commit).length := by
          simp [List.filterMap_append]
        exact Nat.le_trans this hU
      have hAssoc : (ps ++ [hc]) ++ tail = ps ++ (hc :: tail) := by simp
      have ⟨hTailPeak, hTailWork⟩ := ih (preRun.append (.cons edge .nil)) (by rwa [hAssoc])
      have hMaxS := candW2CompPolMix_trace_handle_bound ct preRun
      have hSharp := candW2CompPolMix_live_sharp_step (liveMeasured_toLiveFire edge)
      have hStepBound : hc.maxTouchBits ≤ W ∧
          hc.computeWork + hc.base.managers + hc.bornBits + 4 * liveWeight physCellPhi m * W ≤
            4 * liveWeight physCellPhi s * W + (if hc.base.commit.isSome then 1 else 0) * (76 * W) := by
        rcases s with ⟨sv, _⟩; rcases m with ⟨mv, _⟩
        change MeasuredFire (candW2CompPolMix arena).toMachine candW2CompPolMixCostModel sv hc mv at edge
        change graphMaxVal cellMaxHandle sv ≤
          max arena.nodes.length (n + 1) + 9 * (ps.filterMap fun e => e.base.commit).length at hMaxS
        change 2 * (if hc.base.commit.isNone then 1 else 0) + graphWeight physCellPhi mv ≤
          graphWeight physCellPhi sv + 16 * (if hc.base.commit.isSome then 1 else 0) at hSharp
        cases edge with
        | @fire raw i j a b patch enabled choice =>
          have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
          have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
          have hhs := candW2CompPolMixRule_handle_and_size arena a b patch choice
          change netMaxVal cellMaxHandle raw ≤
            max arena.nodes.length (n + 1) + 9 * (ps.filterMap fun e => e.base.commit).length at hMaxS
          have haB : candW2CompPolMixCostModel.cellBits a ≤ W :=
            Nat.le_trans (candW2CompPolMixCostModel_cellBits_le (H := max arena.nodes.length (n + 1) + 9 * u + 1) (by omega))
              (hLogUnif _ (Nat.le_refl _))
          have hbB : candW2CompPolMixCostModel.cellBits b ≤ W :=
            Nat.le_trans (candW2CompPolMixCostModel_cellBits_le (H := max arena.nodes.length (n + 1) + 9 * u + 1) (by omega))
              (hLogUnif _ (Nat.le_refl _))
          have hRhsH : netMaxVal cellMaxHandle patch.rhs ≤ max arena.nodes.length (n + 1) + 9 * u + 1 := by omega
          have hrMax : candW2CompPolMixCostModel.maxCellBits patch.rhs ≤ W :=
            Nat.le_trans (candW2CompPolMixCostModel_maxCellBits_le hRhsH) (hLogUnif _ (Nat.le_refl _))
          have hRhsBits : candW2CompPolMixCostModel.netBits patch.rhs ≤ patch.rhs.nodes.length * W :=
            Nat.le_trans (candW2CompPolMixCostModel_netBits_le hRhsH)
              (Nat.mul_le_mul_left _ (hLogUnif _ (Nat.le_refl _)))
          have hPeakStep : (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).maxTouchBits ≤ W := by
            change max (max (candW2CompPolMixCostModel.cellBits a) (candW2CompPolMixCostModel.cellBits b))
                (candW2CompPolMixCostModel.maxCellBits patch.rhs) ≤ W
            exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨haB, hbB⟩, hrMax⟩
          have hComp : (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).computeWork ≤ 3 * W := by
            change 1 + candW2CompPolMixCostModel.cellBits a + candW2CompPolMixCostModel.cellBits b + 0 ≤ 3 * W
            omega
          refine ⟨hPeakStep, ?_⟩
          cases hcom : patch.commit with
          | none =>
            have ⟨hRhsNodes, hRhsMgr⟩ := hhs.2.1 hcom
            have hBorn : candW2CompPolMixCostModel.netBits patch.rhs ≤ 2 * W :=
              Nat.le_trans hRhsBits (Nat.mul_le_mul_right W hRhsNodes)
            simp only [HardwareCharge.ofRule, hcom, Option.isNone_none, ↓reduceIte,
              Option.isSome_none, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hSharp
            have hPhiDrop : 4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W + 8 * W ≤
                4 * graphWeight physCellPhi (graphOf raw) * W := by
              have hMul := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hSharp)
              calc
                4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W + 8 * W
                    = 4 * (2 + graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs))) * W := by
                        simp only [Nat.mul_add, Nat.add_mul]; omega
                _ ≤ 4 * graphWeight physCellPhi (graphOf raw) * W := hMul
            change (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).computeWork +
                managerCount patch.rhs + candW2CompPolMixCostModel.netBits patch.rhs +
                4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W ≤
              4 * graphWeight physCellPhi (graphOf raw) * W +
                (if patch.commit.isSome then 1 else 0) * (76 * W)
            simp only [hcom, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
            omega
          | some act =>
            have ⟨hRhsNodes, hRhsMgr⟩ := hhs.2.2 (by simp [hcom])
            have hBorn : candW2CompPolMixCostModel.netBits patch.rhs ≤ 8 * W :=
              Nat.le_trans hRhsBits (Nat.mul_le_mul_right W hRhsNodes)
            simp only [HardwareCharge.ofRule, hcom, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
              Option.isSome_some, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hSharp
            have hPhiGrow : 4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W ≤
                4 * graphWeight physCellPhi (graphOf raw) * W + 64 * W := by
              have hMul := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hSharp)
              calc
                4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W
                    ≤ 4 * (graphWeight physCellPhi (graphOf raw) + 16) * W := hMul
                _ = 4 * graphWeight physCellPhi (graphOf raw) * W + 64 * W := by
                      simp only [Nat.mul_add, Nat.add_mul]
            change (HardwareCharge.ofRule candW2CompPolMixCostModel a b patch).computeWork +
                managerCount patch.rhs + candW2CompPolMixCostModel.netBits patch.rhs +
                4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs)) * W ≤
              4 * graphWeight physCellPhi (graphOf raw) * W +
                (if patch.commit.isSome then 1 else 0) * (76 * W)
            simp only [hcom, Option.isSome_some, ↓reduceIte, Nat.one_mul]
            omega
      have hConsCom : ((hc :: tail).filterMap fun e => e.base.commit).length =
          (if hc.base.commit.isSome then 1 else 0) + (tail.filterMap fun e => e.base.commit).length := by
        cases h : hc.base.commit <;> simp [h, Nat.add_comm]
      refine ⟨?_, ?_⟩
      · simp only [peakBits, List.foldr_cons]
        exact Nat.max_le.mpr ⟨hStepBound.1, hTailPeak⟩
      · rw [work_cons, hConsCom, Nat.add_mul]
        omega
  have ⟨hPeak, hWork⟩ := hSeg .nil path (by simp [u])
  have hInitM := candW2CompPolMix_initial_managerCount arena A t
  have hInitPhi := candW2CompPolMix_initial_liveWeight arena physCellPhi (fun _ _ => rfl) A t ct
  have hInitBits : candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial A t) ≤ n * W := by
    have hInit := candW2CompPolMix_initial_bounds A t
    have hB := candW2CompPolMixCostModel_netBits_le hInit
    have hLen : (candW2CompPolMixInitial A t).nodes.length = n := by simp [candW2CompPolMixInitial, n]
    change candW2CompPolMixCostModel.netBits (candW2CompPolMixInitial A t) ≤ n * W
    rw [hLen] at hB
    exact Nat.le_trans hB (Nat.mul_le_mul_left n (hLogUnif (n + 1) (by omega)))
  rw [hInitPhi] at hWork
  have hTotal : HardwareCost.work (managerCount ((candW2CompPolMix arena).initial A t))
      (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial A t)) hcs ≤
      n * W + u * (76 * W) := by
    unfold HardwareCost.work at hWork ⊢
    rw [hInitM]
    dsimp only [u] at hWork ⊢
    omega
  refine ⟨hPeak, Nat.le_trans hTotal ?_⟩
  unfold nearLinearBound polylogFactor
  simp only [Nat.pow_one]
  let L := Nat.log2 (2 + n + u) + 1
  have h1 : n * (300 * L) + u * (76 * (300 * L)) = (n + 76 * u) * (300 * L) := by
    rw [Nat.add_mul]; ac_rfl
  have h2 : n + 76 * u ≤ 76 * (1 + n + u) := by omega
  change n * (300 * L) + u * (76 * (300 * L)) ≤ 22800 * (1 + n + u) * L
  calc n * (300 * L) + u * (76 * (300 * L))
      = (n + 76 * u) * (300 * L) := h1
    _ ≤ (76 * (1 + n + u)) * (300 * L) := Nat.mul_le_mul_right _ h2
    _ = (76 * 300) * (1 + n + u) * L := by ac_rfl
    _ = 22800 * (1 + n + u) * L := by rfl

end CompPolMixHardwareAndRAM

end S8S10.CompPolMixBridge.Machine


/-! ============================================================================
    PART 4 — Exact Track 31G Semantic Equivalence (`compPolMix_eq_polMix_oracle`),
             Persistent Arena Growth (`≤ 2 + 4u`), Full `10/10` Upstream
             `S8S10.Refinement`, & Uniform-Constant Online Arena Replay!
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.Ref31G

open S8S10
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine

/-- Exact verbatim Track 31G `CandW2PolMixRecord` (carrying raw explicit `stk : List Bool`)
    for proving exact universal semantic equivalence `compPolMixOracle = polMixOracle31G`! -/
structure Record31G where
  acc0        : Bool
  acc1        : Bool
  mode        : FPlusMode
  cacheHit    : Bool
  slot        : Nat
  stk         : List Bool
  scopeHandle : Nat
  varShiftArg : Nat
  varShiftFn  : Nat
  ropeSummary : PolMixOp
  acc0Op      : PolMixOp
  acc1Op      : PolMixOp
  acc0Handle  : Nat
  acc1Handle  : Nat
  deriving Repr, DecidableEq, Inhabited

def recordMaxHandle31G (r : Record31G) : Nat :=
  max r.slot (max r.scopeHandle (max r.varShiftArg (max r.varShiftFn
    (max r.ropeSummary.maxVal (max r.acc0Op.maxVal (max r.acc1Op.maxVal
      (max r.acc0Handle r.acc1Handle)))))))

def polMixDecision31G (rA rB : Record31G) : Bool :=
  (rA.scopeHandle == rB.scopeHandle) &&
  (rA.slot == rB.slot) &&
  (stripOnes rA.stk == stripOnes rB.stk)

def absorbOne31G (op : PolMixOp) (fg : Bool) (fh : Nat) (r : Record31G) : Record31G :=
  let (s', stk') := op.applyDyadic r.slot r.stk
  { acc0 := true
  , acc1 := r.acc1 || fg
  , mode := if fg then .polMix else r.mode
  , cacheHit := r.cacheHit
  , slot := s'
  , stk := stk'
  , scopeHandle := r.scopeHandle
  , varShiftArg := r.varShiftArg
  , varShiftFn := r.varShiftFn
  , ropeSummary := op
  , acc0Op := op
  , acc1Op := r.acc1Op
  , acc0Handle := fh
  , acc1Handle := r.acc1Handle }

def absorbMgr31G (m : CandW2CompPolMixMgr) (r : Record31G) : Record31G :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne31G op fg fh r
  | .afE _ fg fop fh _ bg bop bh => absorbOne31G bop bg bh (absorbOne31G fop fg fh r)

def rawChildRecord31G (tagA tagB : Tag) (same : Bool) (rA rB : Record31G)
    (k : Nat) (t : Tag) : Record31G :=
  let nextH := max (recordMaxHandle31G rA) (recordMaxHandle31G rB) + 1
  match tagA, tagB with
  | .lam, .dupNeg =>
    if k < 2 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stk := rB.stk, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lapp, .dupNeg =>
    if k < 2 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stk := rB.stk, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .app =>
    if k < 2 then
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, stk := rA.stk, scopeHandle := rA.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .dupNeg =>
    if same then default
    else if k < 2 then
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stk := rB.stk, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, stk := rA.stk, scopeHandle := rA.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    if k == 0 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lam, .frc | .lam, .nfrcNeg =>
    if k == 0 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := .polNeg, cacheHit := false,
        slot := 1, stk := [false], scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .nfrcPos, .dupNeg | .nfrcPos, .app | .nfrcPos, .frc =>
    if k == 0 then
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := .polNeg, cacheHit := false,
        slot := 1, stk := [false], scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .frc | .dupPos, .nfrcNeg =>
    if k == 2 then
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | _, _ =>
    match t with
    | .eraPos | .eraNeg => default
    | _ =>
      { acc0 := false, acc1 := false, mode := .polPos, cacheHit := false,
        slot := 1, stk := [false], scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }

def emittedCoreMgr31G (tagA tagB : Tag) (same : Bool) (rA rB : Record31G) (k : Nat) :
    Option CandW2CompPolMixMgr :=
  match tagA, tagB with
  | .lam, .dupNeg =>
    if k == 2 then
      if rB.acc0 then some (.afE false false (.bshift 0) rB.scopeHandle false false .id rB.acc0Handle)
      else some (.afL false false (.bshift 0) rB.scopeHandle)
    else if k == 3 then
      if rB.acc0 then some (.afE false false (.bshift 0) rB.scopeHandle false false .id rB.acc0Handle)
      else some (.afR false false (.bshift 0) rB.scopeHandle)
    else none
  | .lapp, .dupNeg =>
    if k == 2 then
      if rA.varShiftArg > 0 then some (.afR false false (.bshiftInv 0 rA.varShiftArg) rB.scopeHandle)
      else if rB.acc0 then some (.afR false false .id rB.acc0Handle)
      else none
    else if k == 3 then
      if rA.varShiftFn > 0 then some (.afR false false (.bshiftInv 0 rA.varShiftFn) rB.scopeHandle)
      else if rB.acc0 then some (.afR false false .id rB.acc0Handle)
      else none
    else none
  | .dupPos, .app =>
    if k == 2 then
      if rB.varShiftArg > 0 then some (.afR false false (.bshiftInv 0 rB.varShiftArg) rA.scopeHandle)
      else if rA.acc0 then some (.afR false false .id rA.acc0Handle)
      else none
    else if k == 3 then
      if rA.acc1 then some (.afL false false .id rA.acc1Handle) else none
    else none
  | .dupPos, .dupNeg =>
    if same then none
    else if k == 0 then some (.afR false true (.pushBit false) rB.scopeHandle)
    else if k == 1 then some (.afR false true (.pushBit true) rB.scopeHandle)
    else if k == 2 then (if rA.acc0 then some (.afL false false .id rA.acc0Handle) else none)
    else if k == 3 then (if rA.acc1 then some (.afL false false .id rA.acc1Handle) else none)
    else none
  | _, _ => none

def absorbedChildRecord31G (tagA tagB : Tag) (same : Bool) (rA rB : Record31G)
    (k : Nat) (t : Tag) : Record31G :=
  let raw := rawChildRecord31G tagA tagB same rA rB k t
  match emittedCoreMgr31G tagA tagB same rA rB k with
  | none => raw
  | some m => absorbMgr31G m raw

def initRecord31G (base : Net Tag) (i : Nat) (tag : Tag) : Record31G :=
  let shifts := initialVarShifts base i
  { acc0 := false
  , acc1 := false
  , mode := match tag with
            | .lam | .app | .lapp | .dupPos | .dupNeg => .polPos
            | _ => .polNeg
  , cacheHit := false
  , slot := 1
  , stk := [false]
  , scopeHandle := i
  , varShiftArg := shifts.1
  , varShiftFn := shifts.2
  , ropeSummary := .id
  , acc0Op := .id
  , acc1Op := .id
  , acc0Handle := 0
  , acc1Handle := 0 }

def advance31G (old : Nat → Tag → Record31G) (f : Frame) (id : Nat) (tag : Tag) : Record31G :=
  if id < f.before.nextId then old id tag
  else
    let rA := old f.positiveId f.action.positive
    let rB := old f.negativeId f.action.negative
    let same := polMixDecision31G rA rB
    absorbedChildRecord31G f.action.positive f.action.negative same rA rB (id - f.before.nextId) tag

def history31G (initNet : Net Tag) : List Frame → Nat → Tag → Record31G
  | [] => initRecord31G initNet
  | f :: fs => advance31G (history31G initNet fs) f

def refInitialNet31G (r : RefState) : Net Tag :=
  match r.past.getLast? with
  | none => r.net
  | some f => f.before

def records31G (r : RefState) : Nat → Tag → Record31G :=
  history31G (refInitialNet31G r) r.past

/-- Exact Track 31G `polMixOracle` (`polMixOracle31G : S8S10.Oracle`). -/
def polMixOracle31G : Oracle :=
  fun r i j => polMixDecision31G (records31G r i .dupPos) (records31G r j .dupNeg)

end S8S10.CompPolMixBridge.Ref31G

namespace S8S10.CompPolMixBridge.Refinement

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.ContractInventory
open S8S10.ContractWire
open S8S10.ContractWire.Connectivity
open S8S10.ContractWirePath
open S8S10.FanNativeWires (ends deg)
open S8S10.RepresentativeLift
open S8S10.CompPolMixBridge.Helpers
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G

/-! ### 4.1 Persistent Compressed `StackArena` History & Exact Track 31G Equivalence! -/

/-- Advance the persistent `StackArena` for a single RHS child slot `k`. -/
def advanceArenaForSlot (a : StackArena) (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (k : Nat) : StackArena :=
  let raw := rawChildRecord tagA tagB same rA rB k .dupPos
  match emittedCoreMgr tagA tagB same rA rB k with
  | none => a
  | some m => (absorbMgrArena a m raw).1

/-- Advance the persistent `StackArena` for an entire commit frame (slots `0, 1, 2, 3`),
    allocating AT MOST `4` new DAG nodes per commit! -/
def advanceArenaForFrame (a : StackArena) (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) : StackArena :=
  let a0 := advanceArenaForSlot a  tagA tagB same rA rB 0
  let a1 := advanceArenaForSlot a0 tagA tagB same rA rB 1
  let a2 := advanceArenaForSlot a1 tagA tagB same rA rB 2
  advanceArenaForSlot a2 tagA tagB same rA rB 3

/-- One-frame advance of the persistent compressed `(StackArena, records)` state. -/
def candW2CompAdvance (st : StackArena × (Nat → Tag → CandW2CompressedPolMixRecord)) (f : Frame) :
    StackArena × (Nat → Tag → CandW2CompressedPolMixRecord) :=
  let (a, old) := st
  let rA := old f.positiveId f.action.positive
  let rB := old f.negativeId f.action.negative
  let same := compPolMixDecision rA rB
  let a' := advanceArenaForFrame a f.action.positive f.action.negative same rA rB
  let recs' := fun id tag =>
    if id < f.before.nextId then old id tag
    else absorbedChildRecord a' f.action.positive f.action.negative same rA rB (id - f.before.nextId) tag
  (a', recs')

/-- Persistent compressed `StackArena` + coordinate table reconstructed from history `fs`. -/
def candW2CompHistory (initNet : Net Tag) :
    List Frame → StackArena × (Nat → Tag → CandW2CompressedPolMixRecord)
  | [] => (StackArena.init, candW2CompPolMixInitRecord initNet)
  | f :: fs => candW2CompAdvance (candW2CompHistory initNet fs) f

def refInitialNet (r : RefState) : Net Tag :=
  match r.past.getLast? with
  | none => r.net
  | some f => f.before

theorem refInitialNet_init (A : Placement) (t : Term) :
    refInitialNet (refInit A t) = compileRoot A t := rfl

theorem refInitialNet_step {o : Oracle} {r s : RefState} {e : Frame}
    (step : RefFire o r e s) : refInitialNet s = refInitialNet r := by
  cases step with
  | @fire i j a b rhs enabled hnat =>
    unfold refInitialNet
    cases hp : r.past with
    | nil => rfl
    | cons hd tl =>
      cases hgl : (hd :: tl).getLast? with
      | none => simp at hgl
      | some f => simp [List.getLast?_cons_cons, hgl]

def candW2CompRecords (r : RefState) : StackArena × (Nat → Tag → CandW2CompressedPolMixRecord) :=
  candW2CompHistory (refInitialNet r) r.past

/-- **Compressed Handle-Indexed `POL_MIX` Oracle (`compPolMixOracle : S8S10.Oracle`)**:
    Evaluates `compPolMixDecision` (`scopeHandle == scopeHandle && slot == slot && stkHandle == stkHandle`)
    using ONLY `O(log(2 + u))`-bit persistent DAG handles! -/
def compPolMixOracle : Oracle :=
  fun r i j =>
    let (_, recs) := candW2CompRecords r
    compPolMixDecision (recs i .dupPos) (recs j .dupNeg)

/-- Fixed-arena history & oracle for the live `S8S10.Implementation` (`candW2CompPolMix arena`). -/
def candW2CompFixedAdvance (arena : StackArena) (old : Nat → Tag → CandW2CompressedPolMixRecord)
    (f : Frame) (id : Nat) (tag : Tag) : CandW2CompressedPolMixRecord :=
  if id < f.before.nextId then old id tag
  else
    let rA := old f.positiveId f.action.positive
    let rB := old f.negativeId f.action.negative
    let same := compPolMixDecision rA rB
    absorbedChildRecord arena f.action.positive f.action.negative same rA rB (id - f.before.nextId) tag

def candW2CompFixedHistory (arena : StackArena) (initNet : Net Tag) :
    List Frame → Nat → Tag → CandW2CompressedPolMixRecord
  | [] => candW2CompPolMixInitRecord initNet
  | f :: fs => candW2CompFixedAdvance arena (candW2CompFixedHistory arena initNet fs) f

def candW2CompFixedRecords (arena : StackArena) (r : RefState) :
    Nat → Tag → CandW2CompressedPolMixRecord :=
  candW2CompFixedHistory arena (refInitialNet r) r.past

def arenaOracle (arena : StackArena) : Oracle :=
  fun r i j =>
    compPolMixDecision (candW2CompFixedRecords arena r i .dupPos)
                       (candW2CompFixedRecords arena r j .dupNeg)

/-- Exact semantic equivalence relation between a compressed `CandW2CompressedPolMixRecord` in
    `arena` and Track 31G's raw-stack `Record31G`! -/
structure RecordEquiv (a : StackArena) (r : CandW2CompressedPolMixRecord) (r31 : Record31G) : Prop where
  acc0        : r.acc0 = r31.acc0
  acc1        : r.acc1 = r31.acc1
  mode        : r.mode = r31.mode
  cacheHit    : r.cacheHit = r31.cacheHit
  slot        : r.slot = r31.slot
  scopeHandle : r.scopeHandle = r31.scopeHandle
  varShiftArg : r.varShiftArg = r31.varShiftArg
  varShiftFn  : r.varShiftFn = r31.varShiftFn
  ropeSummary : r.ropeSummary = r31.ropeSummary
  acc0Op      : r.acc0Op = r31.acc0Op
  acc1Op      : r.acc1Op = r31.acc1Op
  acc0Handle  : r.acc0Handle = r31.acc0Handle
  acc1Handle  : r.acc1Handle = r31.acc1Handle
  stkValid    : r.stkHandle < a.nodes.length
  stkDecode   : decodeStk a r.stkHandle = stripOnes r31.stk

theorem RecordEquiv.coordMax_eq {a : StackArena} {r : CandW2CompressedPolMixRecord} {r31 : Record31G}
    (heq : RecordEquiv a r r31) :
    recordCoordMax r = recordMaxHandle31G r31 := by
  unfold recordCoordMax recordMaxHandle31G
  rw [heq.slot, heq.scopeHandle, heq.varShiftArg, heq.varShiftFn,
      heq.ropeSummary, heq.acc0Op, heq.acc1Op, heq.acc0Handle, heq.acc1Handle]

theorem RecordEquiv.of_prefix {a₁ a₂ : StackArena} (wf₁ : a₁.WellFormed) (wf₂ : a₂.WellFormed)
    (hpre : a₁.PrefixOf a₂) {r : CandW2CompressedPolMixRecord} {r31 : Record31G}
    (heq : RecordEquiv a₁ r r31) : RecordEquiv a₂ r r31 :=
  { heq with
    stkValid := Nat.lt_of_lt_of_le heq.stkValid (StackArena.prefixOf_len_le hpre)
    stkDecode := (decodeStk_of_prefix wf₁ wf₂ hpre heq.stkValid).trans heq.stkDecode }

theorem RecordEquiv.decision_eq {a : StackArena} (wf : a.WellFormed)
    {rA rB : CandW2CompressedPolMixRecord} {rA31 rB31 : Record31G}
    (hA : RecordEquiv a rA rA31) (hB : RecordEquiv a rB rB31) :
    compPolMixDecision rA rB = polMixDecision31G rA31 rB31 := by
  unfold compPolMixDecision polMixDecision31G
  rw [hA.scopeHandle, hB.scopeHandle, hA.slot, hB.slot]
  have hStk : (rA.stkHandle == rB.stkHandle) = (stripOnes rA31.stk == stripOnes rB31.stk) := by
    rw [← hA.stkDecode, ← hB.stkDecode]
    cases h : (rA.stkHandle == rB.stkHandle)
    · have hne : rA.stkHandle ≠ rB.stkHandle := fun he => by rw [he, beq_self_eq_true] at h; cases h
      have hneD : decodeStk a rA.stkHandle ≠ decodeStk a rB.stkHandle :=
        fun hd => hne ((decodeStk_inj wf hA.stkValid hB.stkValid).mp hd)
      exact (beq_false_of_ne hneD).symm
    · have he : rA.stkHandle = rB.stkHandle := beq_iff_eq.mp h
      rw [he, beq_self_eq_true]
  rw [hStk]

private theorem applyDyadic_stripOnes_eq (op : PolMixOp) (slot : Nat) (stk : List Bool) :
    op.applyDyadic slot (stripOnes stk) = op.applyDyadic slot stk := by
  unfold PolMixOp.applyDyadic
  have : CanonPoint.mkCanon slot (stripOnes stk) = CanonPoint.mkCanon slot stk :=
    canonPoint_ext rfl (stripOnes_idem stk)
  rw [this]

private theorem applyDyadic_canon (op : PolMixOp) (slot : Nat) (stk : List Bool) :
    stripOnes (op.applyDyadic slot stk).2 = (op.applyDyadic slot stk).2 := by
  exact (op.toRope.eval (CanonPoint.mkCanon slot stk)).canon

private theorem absorbOneArena_spec {a : StackArena} (wf : a.WellFormed)
    (op : PolMixOp) (fg : Bool) (fh : Nat)
    {r : CandW2CompressedPolMixRecord} (hvalid : r.stkHandle < a.nodes.length) :
    let res := absorbOneArena a op fg fh r
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.1.nodes.length ≤ a.nodes.length + 2 ∧
    res.2.stkHandle < res.1.nodes.length ∧
    res.1.maxRunLen ≤ a.maxRunLen + op.shiftAmount + 1 ∧
    (∀ (A : StackArena), A.WellFormed → res.1.PrefixOf A → absorbOne A op fg fh r = res.2) ∧
    (∀ r31, RecordEquiv a r r31 → RecordEquiv res.1 res.2 (absorbOne31G op fg fh r31)) := by
  dsimp only [absorbOneArena]
  have hs := arenaApplyOp_spec wf op r.slot hvalid
  have hrl := arenaApplyOp_maxRunLen_le a op r.slot r.stkHandle
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hrl, ?_, ?_⟩
  · intro A wfA hpre
    have hhit := arenaLookupOp_of_prefix wf wfA op r.slot hvalid hpre
    unfold absorbOne
    rw [hhit]
  · intro r31 heq
    have hdy := hs.2.2.2.2
    rw [heq.slot, heq.stkDecode, applyDyadic_stripOnes_eq] at hdy
    have hEqSlot : (arenaApplyOp a op r.slot r.stkHandle).2.1 = (op.applyDyadic r31.slot r31.stk).1 := by
      rw [heq.slot]; exact hdy.1
    have hEqStk : decodeStk (arenaApplyOp a op r.slot r.stkHandle).1 (arenaApplyOp a op r.slot r.stkHandle).2.2 =
        stripOnes (op.applyDyadic r31.slot r31.stk).2 := by
      rw [heq.slot]; exact hdy.2.trans (applyDyadic_canon op r31.slot r31.stk).symm
    exact
      { acc0 := rfl
      , acc1 := by simp [absorbOne31G, heq.acc1]
      , mode := by simp [absorbOne31G, heq.mode]
      , cacheHit := heq.cacheHit
      , slot := hEqSlot
      , scopeHandle := heq.scopeHandle
      , varShiftArg := heq.varShiftArg
      , varShiftFn := heq.varShiftFn
      , ropeSummary := rfl
      , acc0Op := rfl
      , acc1Op := heq.acc1Op
      , acc0Handle := rfl
      , acc1Handle := heq.acc1Handle
      , stkValid := hs.2.2.2.1
      , stkDecode := hEqStk }

private theorem absorbOneArena_size_tight {a : StackArena} (wf : a.WellFormed)
    (op : PolMixOp) (fg : Bool) (fh : Nat)
    {r : CandW2CompressedPolMixRecord} (hvalid : r.stkHandle < a.nodes.length) :
    let a' := (absorbOneArena a op fg fh r).1
    (op = .id → a'.nodes.length = a.nodes.length) ∧
    ((∃ m, op = .bshift m) → a'.nodes.length ≤ a.nodes.length + 1) ∧
    ((∃ b, op = .pushBit b) → a'.nodes.length ≤ a.nodes.length + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro ⟨m, rfl⟩
    exact (arenaApplyStepFwd_spec wf m r.slot hvalid).2.2.1
  · rintro ⟨b, rfl⟩
    cases b with
    | false => exact (arenaPushFalseRun_spec wf 1 hvalid).2.2.1
    | true => exact (arenaPushTrue_spec wf hvalid).2.2.1

private theorem absorbMgrArena_spec {a : StackArena} (wf : a.WellFormed) (m : CandW2CompPolMixMgr)
    {r : CandW2CompressedPolMixRecord} (hvalid : r.stkHandle < a.nodes.length) :
    let res := absorbMgrArena a m r
    res.1.WellFormed ∧
    a.PrefixOf res.1 ∧
    res.2.stkHandle < res.1.nodes.length ∧
    (∀ (A : StackArena), A.WellFormed → res.1.PrefixOf A → absorbMgr A m r = res.2) ∧
    (∀ r31, RecordEquiv a r r31 → RecordEquiv res.1 res.2 (absorbMgr31G m r31)) := by
  cases m with
  | afL _ fg op fh | afR _ fg op fh =>
    have h := absorbOneArena_spec wf op fg fh hvalid
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | afE _ fg fop fh _ bg bop bh =>
    have h1 := absorbOneArena_spec wf fop fg fh hvalid
    have h2 := absorbOneArena_spec h1.1 bop bg bh h1.2.2.2.1
    refine ⟨h2.1, a.prefixOf_trans h1.2.1 h2.2.1, h2.2.2.2.1, ?_, ?_⟩
    · intro A wfA hpre
      have hpre1 : (absorbOneArena a fop fg fh r).1.PrefixOf A := StackArena.prefixOf_trans h2.2.1 hpre
      change absorbOne A bop bg bh (absorbOne A fop fg fh r) =
        (absorbOneArena (absorbOneArena a fop fg fh r).1 bop bg bh (absorbOneArena a fop fg fh r).2).2
      rw [h1.2.2.2.2.2.1 A wfA hpre1, h2.2.2.2.2.2.1 A wfA hpre]
    · intro r31 heq
      exact h2.2.2.2.2.2.2 _ (h1.2.2.2.2.2.2 r31 heq)

private theorem rawChildRecord_stkValid {a : StackArena} (wf : a.WellFormed)
    (tagA tagB : Tag) (same : Bool) {rA rB : CandW2CompressedPolMixRecord}
    (hA : rA.stkHandle < a.nodes.length) (hB : rB.stkHandle < a.nodes.length)
    (k : Nat) (t : Tag) :
    (rawChildRecord tagA tagB same rA rB k t).stkHandle < a.nodes.length := by
  have h2 : 2 ≤ a.nodes.length := a.wf_len_ge_two wf
  have h0 : 0 < a.nodes.length := by omega
  have h1 : 1 < a.nodes.length := by omega
  unfold rawChildRecord
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals first
    | (cases t with | eraPos | eraNeg => exact h0 | _ => exact h1)
    | (split <;> first | exact hA | exact hB | exact h1)
    | (split
       · exact h0
       · split <;> first | exact hB | exact hA)

private theorem rawChildRecord_tag_irrel_when_emitted (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (k : Nat) (t : Tag) (m : CandW2CompPolMixMgr)
    (hm : emittedCoreMgr tagA tagB same rA rB k = some m) :
    rawChildRecord tagA tagB same rA rB k t = rawChildRecord tagA tagB same rA rB k .dupPos := by
  unfold emittedCoreMgr at hm
  cases tagA <;> cases tagB <;> dsimp only at hm
  all_goals first | cases hm | rfl

private theorem emittedCoreMgr_k_lt_4 (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2CompressedPolMixRecord) (k : Nat) (m : CandW2CompPolMixMgr)
    (hm : emittedCoreMgr tagA tagB same rA rB k = some m) : k < 4 := by
  unfold emittedCoreMgr at hm
  cases tagA <;> cases tagB <;> dsimp only at hm
  all_goals try cases hm
  · cases h2 : (k == 2)
    · cases h3 : (k == 3)
      · simp [h2, h3] at hm
      · have : k = 3 := beq_iff_eq.mp h3; omega
    · have : k = 2 := beq_iff_eq.mp h2; omega
  · cases h2 : (k == 2)
    · cases h3 : (k == 3)
      · simp [h2, h3] at hm
      · have : k = 3 := beq_iff_eq.mp h3; omega
    · have : k = 2 := beq_iff_eq.mp h2; omega
  · cases h2 : (k == 2)
    · cases h3 : (k == 3)
      · simp [h2, h3] at hm
      · have : k = 3 := beq_iff_eq.mp h3; omega
    · have : k = 2 := beq_iff_eq.mp h2; omega
  · cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm
      cases h0 : (k == 0)
      · cases h1 : (k == 1)
        · cases h2 : (k == 2)
          · cases h3 : (k == 3)
            · simp [h0, h1, h2, h3] at hm
            · have : k = 3 := beq_iff_eq.mp h3; omega
          · have : k = 2 := beq_iff_eq.mp h2; omega
        · have : k = 1 := beq_iff_eq.mp h1; omega
      · have : k = 0 := beq_iff_eq.mp h0; omega
    · simp at hm

private theorem rawChildRecord_equiv {a : StackArena} (wf : a.WellFormed)
    (tagA tagB : Tag) (same : Bool)
    {rA rB : CandW2CompressedPolMixRecord} {rA31 rB31 : Record31G}
    (hA : RecordEquiv a rA rA31) (hB : RecordEquiv a rB rB31) (k : Nat) (t : Tag) :
    RecordEquiv a (rawChildRecord tagA tagB same rA rB k t) (rawChildRecord31G tagA tagB same rA31 rB31 k t) := by
  have h2 : 2 ≤ a.nodes.length := a.wf_len_ge_two wf
  have hNext : max (recordCoordMax rA) (recordCoordMax rB) + 1 =
      max (recordMaxHandle31G rA31) (recordMaxHandle31G rB31) + 1 := by
    rw [hA.coordMax_eq, hB.coordMax_eq]
  have hDef : RecordEquiv a default default :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by change 0 < a.nodes.length; omega, decodeStk_zero wf⟩
  have hCopyA : RecordEquiv a
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
      { rA31 with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } :=
    ⟨rfl, rfl, hA.mode, hA.cacheHit, hA.slot, hA.scopeHandle, hA.varShiftArg, hA.varShiftFn,
     rfl, rfl, rfl, rfl, rfl, hA.stkValid, hA.stkDecode⟩
  have hCopyB : RecordEquiv a
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
      { rB31 with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } :=
    ⟨rfl, rfl, hB.mode, hB.cacheHit, hB.slot, hB.scopeHandle, hB.varShiftArg, hB.varShiftFn,
     rfl, rfl, rfl, rfl, rfl, hB.stkValid, hB.stkDecode⟩
  have hStripA : RecordEquiv a
      ⟨false, false, rA.mode, false, rA.slot, rA.stkHandle, rA.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩
      ⟨false, false, rA31.mode, false, rA31.slot, rA31.stk, rA31.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩ :=
    ⟨rfl, rfl, hA.mode, rfl, hA.slot, hA.scopeHandle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hA.stkValid, hA.stkDecode⟩
  have hStripB : RecordEquiv a
      ⟨false, false, rB.mode, false, rB.slot, rB.stkHandle, rB.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩
      ⟨false, false, rB31.mode, false, rB31.slot, rB31.stk, rB31.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩ :=
    ⟨rfl, rfl, hB.mode, rfl, hB.slot, hB.scopeHandle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB.stkValid, hB.stkDecode⟩
  have hFresh : ∀ md, RecordEquiv a
      ⟨false, false, md, false, 1, 1, max (recordCoordMax rA) (recordCoordMax rB) + 1, 0, 0, .id, .id, .id, 0, 0⟩
      ⟨false, false, md, false, 1, [false], max (recordMaxHandle31G rA31) (recordMaxHandle31G rB31) + 1, 0, 0, .id, .id, .id, 0, 0⟩ := fun md =>
    ⟨rfl, rfl, rfl, rfl, rfl, hNext, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by change 1 < a.nodes.length; omega, decodeStk_one wf⟩
  have hWild : RecordEquiv a
      (match t with
       | .eraPos | .eraNeg => default
       | _ => ⟨false, false, .polPos, false, 1, 1, max (recordCoordMax rA) (recordCoordMax rB) + 1, 0, 0, .id, .id, .id, 0, 0⟩)
      (match t with
       | .eraPos | .eraNeg => default
       | _ => ⟨false, false, .polPos, false, 1, [false], max (recordMaxHandle31G rA31) (recordMaxHandle31G rB31) + 1, 0, 0, .id, .id, .id, 0, 0⟩) := by
    cases t with
    | eraPos | eraNeg => exact hDef
    | _ => exact hFresh .polPos
  unfold rawChildRecord rawChildRecord31G
  cases tagA <;> cases tagB
  all_goals dsimp only
  all_goals
    first
    | exact hWild
    | (by_cases hk : k < 2
       · simp only [hk, ↓reduceIte]; first | exact hCopyA | exact hCopyB
       · simp only [hk, ↓reduceIte]; first | exact hStripB | exact hStripA)
    | (by_cases hk : (k == 0) = true
       · simp only [hk, ↓reduceIte]; first | exact hCopyA | exact hCopyB
       · simp only [hk]; first | exact hCopyB | exact hFresh .polNeg)
    | (by_cases hk : (k == 2) = true
       · simp only [hk, ↓reduceIte]; exact hCopyA
       · simp only [hk]; exact hCopyB)
    | (cases same
       · simp only [Bool.false_eq_true, ↓reduceIte]
         by_cases hk : k < 2
         · simp only [hk, ↓reduceIte]; exact hStripB
         · simp only [hk, ↓reduceIte]; exact hStripA
       · simp only [↓reduceIte]; exact hDef)

private theorem emittedCoreMgr_equiv {a : StackArena}
    (tagA tagB : Tag) (same : Bool)
    {rA rB : CandW2CompressedPolMixRecord} {rA31 rB31 : Record31G}
    (hA : RecordEquiv a rA rA31) (hB : RecordEquiv a rB rB31) (k : Nat) :
    emittedCoreMgr tagA tagB same rA rB k = emittedCoreMgr31G tagA tagB same rA31 rB31 k := by
  unfold emittedCoreMgr emittedCoreMgr31G
  rw [hA.acc0, hA.acc1, hA.scopeHandle, hA.varShiftArg, hA.varShiftFn, hA.acc0Handle, hA.acc1Handle,
      hB.acc0, hB.scopeHandle, hB.varShiftArg, hB.acc0Handle]

/-- Per-frame persistent arena growth & exact lookup/equivalence specification:
    EVERY commit frame adds **AT MOST 4 DAG NODES** (`a'.nodes.length ≤ a.nodes.length + 4`)! -/
theorem advanceArenaForFrame_spec {a : StackArena} (wf : a.WellFormed)
    (tagA tagB : Tag) (same : Bool) {rA rB : CandW2CompressedPolMixRecord}
    (hA : rA.stkHandle < a.nodes.length) (hB : rB.stkHandle < a.nodes.length) :
    let a' := advanceArenaForFrame a tagA tagB same rA rB
    a'.WellFormed ∧
    a.PrefixOf a' ∧
    a'.nodes.length ≤ a.nodes.length + 4 ∧
    (∀ k t (A : StackArena), A.WellFormed → a'.PrefixOf A →
      (absorbedChildRecord A tagA tagB same rA rB k t).stkHandle < a'.nodes.length ∧
      absorbedChildRecord A tagA tagB same rA rB k t =
        absorbedChildRecord a' tagA tagB same rA rB k t) ∧
    (∀ rA31 rB31, RecordEquiv a rA rA31 → RecordEquiv a rB rB31 →
      ∀ k t, RecordEquiv a'
        (absorbedChildRecord a' tagA tagB same rA rB k t)
        (absorbedChildRecord31G tagA tagB same rA31 rB31 k t)) := by
  have hSlot : ∀ (a0 : StackArena) (wf0 : a0.WellFormed) (hpre0 : a.PrefixOf a0) (k : Nat),
      let a1 := advanceArenaForSlot a0 tagA tagB same rA rB k
      a1.WellFormed ∧ a0.PrefixOf a1 ∧
      (∀ t (A : StackArena), A.WellFormed → a1.PrefixOf A →
        (absorbedChildRecord A tagA tagB same rA rB k t).stkHandle < a1.nodes.length ∧
        absorbedChildRecord A tagA tagB same rA rB k t =
          match emittedCoreMgr tagA tagB same rA rB k with
          | none => rawChildRecord tagA tagB same rA rB k t
          | some m => (absorbMgrArena a0 m (rawChildRecord tagA tagB same rA rB k .dupPos)).2) ∧
      (∀ rA31 rB31, RecordEquiv a rA rA31 → RecordEquiv a rB rB31 →
        ∀ t, RecordEquiv a1
          (match emittedCoreMgr tagA tagB same rA rB k with
           | none => rawChildRecord tagA tagB same rA rB k t
           | some m => (absorbMgrArena a0 m (rawChildRecord tagA tagB same rA rB k .dupPos)).2)
          (absorbedChildRecord31G tagA tagB same rA31 rB31 k t)) := by
    intro a0 wf0 hpre0 k
    have hA0 : rA.stkHandle < a0.nodes.length := Nat.lt_of_lt_of_le hA (StackArena.prefixOf_len_le hpre0)
    have hB0 : rB.stkHandle < a0.nodes.length := Nat.lt_of_lt_of_le hB (StackArena.prefixOf_len_le hpre0)
    unfold advanceArenaForSlot
    cases hm : emittedCoreMgr tagA tagB same rA rB k with
    | none =>
      refine ⟨wf0, a0.prefixOf_refl, ?_, ?_⟩
      · intro t A _ _
        unfold absorbedChildRecord
        rw [hm]
        exact ⟨rawChildRecord_stkValid wf0 tagA tagB same hA0 hB0 k t, rfl⟩
      · intro rA31 rB31 eqA eqB t
        have hm31 : emittedCoreMgr31G tagA tagB same rA31 rB31 k = none :=
          (emittedCoreMgr_equiv tagA tagB same eqA eqB k).symm.trans hm
        unfold absorbedChildRecord31G
        rw [hm31]
        exact rawChildRecord_equiv wf0 tagA tagB same (eqA.of_prefix wf wf0 hpre0) (eqB.of_prefix wf wf0 hpre0) k t
    | some m =>
      have hRawV := rawChildRecord_stkValid wf0 tagA tagB same hA0 hB0 k .dupPos
      have hAbs := absorbMgrArena_spec wf0 m hRawV
      refine ⟨hAbs.1, hAbs.2.1, ?_, ?_⟩
      · intro t A wfA hpreA
        dsimp only at hpreA ⊢
        unfold absorbedChildRecord
        rw [hm]
        dsimp only
        rw [rawChildRecord_tag_irrel_when_emitted tagA tagB same rA rB k t m hm,
            hAbs.2.2.2.1 A wfA hpreA]
        exact ⟨hAbs.2.2.1, rfl⟩
      · intro rA31 rB31 eqA eqB t
        dsimp only
        have hm31 : emittedCoreMgr31G tagA tagB same rA31 rB31 k = some m :=
          (emittedCoreMgr_equiv tagA tagB same eqA eqB k).symm.trans hm
        unfold absorbedChildRecord31G
        rw [hm31]
        dsimp only
        have hRawEq := rawChildRecord_equiv wf0 tagA tagB same
          (eqA.of_prefix wf wf0 hpre0) (eqB.of_prefix wf wf0 hpre0) k t
        rw [rawChildRecord_tag_irrel_when_emitted tagA tagB same rA rB k t m hm] at hRawEq
        exact hAbs.2.2.2.2 _ hRawEq
  have s0 := hSlot a wf a.prefixOf_refl 0
  let a0 := advanceArenaForSlot a tagA tagB same rA rB 0
  have s1 := hSlot a0 s0.1 s0.2.1 1
  let a1 := advanceArenaForSlot a0 tagA tagB same rA rB 1
  have s2 := hSlot a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2
  let a2 := advanceArenaForSlot a1 tagA tagB same rA rB 2
  have s3 := hSlot a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3
  let a3 := advanceArenaForSlot a2 tagA tagB same rA rB 3
  have hPre03 : a0.PrefixOf a3 := StackArena.prefixOf_trans s1.2.1 (StackArena.prefixOf_trans s2.2.1 s3.2.1)
  have hPre13 : a1.PrefixOf a3 := StackArena.prefixOf_trans s2.2.1 s3.2.1
  have hPre23 : a2.PrefixOf a3 := s3.2.1
  have hPreA3 : a.PrefixOf a3 := a.prefixOf_trans s0.2.1 hPre03
  -- Tight `≤ 4` node-growth proof across all tag pairs
  have hSize4 : a3.nodes.length ≤ a.nodes.length + 4 := by
    have hSlotLen : ∀ (x : StackArena) (wfx : x.WellFormed) (hprex : a.PrefixOf x) (k : Nat) (bound : Nat),
        (∀ m, emittedCoreMgr tagA tagB same rA rB k = some m →
          (absorbMgrArena x m (rawChildRecord tagA tagB same rA rB k .dupPos)).1.nodes.length ≤ x.nodes.length + bound) →
        (advanceArenaForSlot x tagA tagB same rA rB k).nodes.length ≤ x.nodes.length + bound := by
      intro x wfx hprex k bound hb
      unfold advanceArenaForSlot
      cases hm : emittedCoreMgr tagA tagB same rA rB k with
      | none => dsimp only; omega
      | some m => exact hb m hm
    have hB0 : ∀ x (wfx : x.WellFormed) (hprex : a.PrefixOf x) k,
        emittedCoreMgr tagA tagB same rA rB k = none →
        (advanceArenaForSlot x tagA tagB same rA rB k).nodes.length ≤ x.nodes.length := by
      intro x _ _ k hnone; unfold advanceArenaForSlot; rw [hnone]; exact Nat.le_refl _
    have hAbs1 : ∀ x (wfx : x.WellFormed) (hprex : a.PrefixOf x) k m,
        (match m with
         | .afL _ _ .id _ | .afR _ _ .id _ => True
         | _ => False) →
        (absorbMgrArena x m (rawChildRecord tagA tagB same rA rB k .dupPos)).1.nodes.length ≤ x.nodes.length := by
      intro x _ _ k m hm
      cases m with
      | afL _ _ op _ | afR _ _ op _ =>
        cases op <;> try exact hm.elim
        exact Nat.le_refl _
      | afE _ _ _ _ _ _ _ _ => exact hm.elim
    have hAbsOne : ∀ x (wfx : x.WellFormed) (hprex : a.PrefixOf x) k m,
        (match m with
         | .afL _ _ (.bshift _) _ | .afR _ _ (.bshift _) _
         | .afL _ _ (.pushBit _) _ | .afR _ _ (.pushBit _) _
         | .afE _ _ (.bshift _) _ _ _ .id _ => True
         | _ => False) →
        (absorbMgrArena x m (rawChildRecord tagA tagB same rA rB k .dupPos)).1.nodes.length ≤ x.nodes.length + 1 := by
      intro x wfx hprex k m hm
      have hAx := Nat.lt_of_lt_of_le hA (StackArena.prefixOf_len_le hprex)
      have hBx := Nat.lt_of_lt_of_le hB (StackArena.prefixOf_len_le hprex)
      have hV := rawChildRecord_stkValid wfx tagA tagB same hAx hBx k .dupPos
      cases m with
      | afL _ fg op fh | afR _ fg op fh =>
        cases op with
        | bshift n => exact (absorbOneArena_size_tight wfx (.bshift n) fg fh hV).2.1 ⟨n, rfl⟩
        | pushBit b => exact (absorbOneArena_size_tight wfx (.pushBit b) fg fh hV).2.2 ⟨b, rfl⟩
        | _ => exact hm.elim
      | afE _ fg fop fh _ bg bop bh =>
        cases fop with
        | bshift n =>
          cases bop with
          | id =>
            have h1 := absorbOneArena_spec wfx (.bshift n) fg fh hV
            have h1t := (absorbOneArena_size_tight wfx (.bshift n) fg fh hV).2.1 ⟨n, rfl⟩
            have h2t := (absorbOneArena_size_tight h1.1 .id bg bh h1.2.2.2.1).1 rfl
            change (absorbOneArena (absorbOneArena x (.bshift n) fg fh (rawChildRecord tagA tagB same rA rB k .dupPos)).1 .id bg bh
              (absorbOneArena x (.bshift n) fg fh (rawChildRecord tagA tagB same rA rB k .dupPos)).2).1.nodes.length ≤ _
            omega
          | _ => exact hm.elim
        | _ => exact hm.elim
    have hAbsTwo : ∀ x (wfx : x.WellFormed) (hprex : a.PrefixOf x) k m,
        (match m with | .afL _ _ _ _ | .afR _ _ _ _ => True | _ => False) →
        (absorbMgrArena x m (rawChildRecord tagA tagB same rA rB k .dupPos)).1.nodes.length ≤ x.nodes.length + 2 := by
      intro x wfx hprex k m hm
      have hAx := Nat.lt_of_lt_of_le hA (StackArena.prefixOf_len_le hprex)
      have hBx := Nat.lt_of_lt_of_le hB (StackArena.prefixOf_len_le hprex)
      have hV := rawChildRecord_stkValid wfx tagA tagB same hAx hBx k .dupPos
      cases m with
      | afL _ fg op fh | afR _ fg op fh =>
        exact (absorbOneArena_spec wfx op fg fh hV).2.2.1
      | afE _ _ _ _ _ _ _ _ => exact hm.elim
    change a3.nodes.length ≤ a.nodes.length + 4
    by_cases hLD : tagA = .lam ∧ tagB = .dupNeg
    · rcases hLD with ⟨rfl, rfl⟩
      have l0 := hB0 a wf a.prefixOf_refl 0 rfl
      have l1 := hB0 a0 s0.1 s0.2.1 1 rfl
      have l2 := hSlotLen a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 1 (fun m hm => by
        apply hAbsOne a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 m
        simp only [emittedCoreMgr] at hm; cases hr : rB.acc0 <;> simp [hr] at hm <;> subst hm <;> trivial)
      have l3 := hSlotLen a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 1 (fun m hm => by
        apply hAbsOne a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 m
        simp only [emittedCoreMgr] at hm; cases hr : rB.acc0 <;> simp [hr] at hm <;> subst hm <;> trivial)
      dsimp only [a0, a1, a2, a3] at l0 l1 l2 l3 ⊢; omega
    · by_cases hAD : tagA = .lapp ∧ tagB = .dupNeg
      · rcases hAD with ⟨rfl, rfl⟩
        have l0 := hB0 a wf a.prefixOf_refl 0 rfl
        have l1 := hB0 a0 s0.1 s0.2.1 1 rfl
        have l2 := hSlotLen a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 2 (fun m hm => by
          apply hAbsTwo a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 m
          simp only [emittedCoreMgr] at hm
          by_cases hv : rA.varShiftArg > 0
          · simp [hv] at hm; subst hm; trivial
          · simp [hv] at hm; cases hr : rB.acc0 <;> simp [hr] at hm; subst hm; trivial)
        have l3 := hSlotLen a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 2 (fun m hm => by
          apply hAbsTwo a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 m
          simp only [emittedCoreMgr] at hm
          by_cases hv : rA.varShiftFn > 0
          · simp [hv] at hm; subst hm; trivial
          · simp [hv] at hm; cases hr : rB.acc0 <;> simp [hr] at hm; subst hm; trivial)
        dsimp only [a0, a1, a2, a3] at l0 l1 l2 l3 ⊢; omega
      · by_cases hDA : tagA = .dupPos ∧ tagB = .app
        · rcases hDA with ⟨rfl, rfl⟩
          have l0 := hB0 a wf a.prefixOf_refl 0 rfl
          have l1 := hB0 a0 s0.1 s0.2.1 1 rfl
          have l2 := hSlotLen a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 2 (fun m hm => by
            apply hAbsTwo a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 m
            simp only [emittedCoreMgr] at hm
            by_cases hv : rB.varShiftArg > 0
            · simp [hv] at hm; subst hm; trivial
            · simp [hv] at hm; cases hr : rA.acc0 <;> simp [hr] at hm; subst hm; trivial)
          have l3 := hSlotLen a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 0 (fun m hm => by
            apply hAbs1 a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 m
            simp only [emittedCoreMgr] at hm; cases hr : rA.acc1 <;> simp [hr] at hm; subst hm; trivial)
          dsimp only [a0, a1, a2, a3] at l0 l1 l2 l3 ⊢; omega
        · by_cases hDD : tagA = .dupPos ∧ tagB = .dupNeg
          · rcases hDD with ⟨rfl, rfl⟩
            cases same
            · have l0 := hSlotLen a wf a.prefixOf_refl 0 1 (fun m hm => by
                apply hAbsOne a wf a.prefixOf_refl 0 m; simp [emittedCoreMgr] at hm; subst hm; trivial)
              have l1 := hSlotLen a0 s0.1 s0.2.1 1 1 (fun m hm => by
                apply hAbsOne a0 s0.1 s0.2.1 1 m; simp [emittedCoreMgr] at hm; subst hm; trivial)
              have l2 := hSlotLen a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 0 (fun m hm => by
                apply hAbs1 a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 m
                simp [emittedCoreMgr] at hm; cases hr : rA.acc0 <;> simp [hr] at hm; subst hm; trivial)
              have l3 := hSlotLen a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 0 (fun m hm => by
                apply hAbs1 a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 m
                simp [emittedCoreMgr] at hm; cases hr : rA.acc1 <;> simp [hr] at hm; subst hm; trivial)
              dsimp only [a0, a1, a2, a3] at l0 l1 l2 l3 ⊢; omega
            · have l0 := hB0 a wf a.prefixOf_refl 0 rfl
              have l1 := hB0 a0 s0.1 s0.2.1 1 rfl
              have l2 := hB0 a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 rfl
              have l3 := hB0 a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 rfl
              dsimp only [a0, a1, a2, a3] at l0 l1 l2 l3 ⊢; omega
          · have hNoneAll : ∀ k, emittedCoreMgr tagA tagB same rA rB k = none := by
              intro k; unfold emittedCoreMgr
              cases tagA <;> cases tagB
              all_goals first
                | rfl
                | exact False.elim (hLD ⟨rfl, rfl⟩)
                | exact False.elim (hAD ⟨rfl, rfl⟩)
                | exact False.elim (hDA ⟨rfl, rfl⟩)
                | exact False.elim (hDD ⟨rfl, rfl⟩)
            have l0 := hB0 a wf a.prefixOf_refl 0 (hNoneAll 0)
            have l1 := hB0 a0 s0.1 s0.2.1 1 (hNoneAll 1)
            have l2 := hB0 a1 s1.1 (a.prefixOf_trans s0.2.1 s1.2.1) 2 (hNoneAll 2)
            have l3 := hB0 a2 s2.1 (a.prefixOf_trans (a.prefixOf_trans s0.2.1 s1.2.1) s2.2.1) 3 (hNoneAll 3)
            dsimp only [a0, a1, a2, a3] at l0 l1 l2 l3 ⊢; omega
  refine ⟨s3.1, hPreA3, hSize4, ?_, ?_⟩
  · intro k t A wfA hpreA
    match k with
    | 0 =>
      have hA_ := s0.2.2.1 t A wfA (StackArena.prefixOf_trans hPre03 hpreA)
      have h3_ := s0.2.2.1 t a3 s3.1 hPre03
      exact ⟨Nat.lt_of_lt_of_le hA_.1 (StackArena.prefixOf_len_le hPre03), hA_.2.trans h3_.2.symm⟩
    | 1 =>
      have hA_ := s1.2.2.1 t A wfA (StackArena.prefixOf_trans hPre13 hpreA)
      have h3_ := s1.2.2.1 t a3 s3.1 hPre13
      exact ⟨Nat.lt_of_lt_of_le hA_.1 (StackArena.prefixOf_len_le hPre13), hA_.2.trans h3_.2.symm⟩
    | 2 =>
      have hA_ := s2.2.2.1 t A wfA (StackArena.prefixOf_trans hPre23 hpreA)
      have h3_ := s2.2.2.1 t a3 s3.1 hPre23
      exact ⟨Nat.lt_of_lt_of_le hA_.1 (StackArena.prefixOf_len_le hPre23), hA_.2.trans h3_.2.symm⟩
    | 3 =>
      have hA_ := s3.2.2.1 t A wfA hpreA
      have h3_ := s3.2.2.1 t a3 s3.1 a3.prefixOf_refl
      exact ⟨hA_.1, hA_.2.trans h3_.2.symm⟩
    | k' + 4 =>
      have hNone : emittedCoreMgr tagA tagB same rA rB (k' + 4) = none := by
        cases hm : emittedCoreMgr tagA tagB same rA rB (k' + 4) with
        | none => rfl
        | some m => have := emittedCoreMgr_k_lt_4 tagA tagB same rA rB (k' + 4) m hm; omega
      unfold absorbedChildRecord
      rw [hNone]
      exact ⟨rawChildRecord_stkValid s3.1 tagA tagB same
        (Nat.lt_of_lt_of_le hA (StackArena.prefixOf_len_le hPreA3))
        (Nat.lt_of_lt_of_le hB (StackArena.prefixOf_len_le hPreA3)) (k' + 4) t, rfl⟩
  · intro rA31 rB31 eqA eqB k t
    change RecordEquiv a3 (absorbedChildRecord a3 tagA tagB same rA rB k t)
      (absorbedChildRecord31G tagA tagB same rA31 rB31 k t)
    match k with
    | 0 =>
      have h3_ := (s0.2.2.1 t a3 s3.1 hPre03).2
      rw [h3_]
      exact (s0.2.2.2 rA31 rB31 eqA eqB t).of_prefix s0.1 s3.1 hPre03
    | 1 =>
      have h3_ := (s1.2.2.1 t a3 s3.1 hPre13).2
      rw [h3_]
      exact (s1.2.2.2 rA31 rB31 eqA eqB t).of_prefix s1.1 s3.1 hPre13
    | 2 =>
      have h3_ := (s2.2.2.1 t a3 s3.1 hPre23).2
      rw [h3_]
      exact (s2.2.2.2 rA31 rB31 eqA eqB t).of_prefix s2.1 s3.1 hPre23
    | 3 =>
      have h3_ := (s3.2.2.1 t a3 s3.1 a3.prefixOf_refl).2
      rw [h3_]
      exact s3.2.2.2 rA31 rB31 eqA eqB t
    | k' + 4 =>
      have hNone : emittedCoreMgr tagA tagB same rA rB (k' + 4) = none := by
        cases hm : emittedCoreMgr tagA tagB same rA rB (k' + 4) with
        | none => rfl
        | some m => have := emittedCoreMgr_k_lt_4 tagA tagB same rA rB (k' + 4) m hm; omega
      have hNone31 : emittedCoreMgr31G tagA tagB same rA31 rB31 (k' + 4) = none :=
        (emittedCoreMgr_equiv tagA tagB same eqA eqB (k' + 4)).symm.trans hNone
      unfold absorbedChildRecord absorbedChildRecord31G
      rw [hNone, hNone31]
      exact rawChildRecord_equiv s3.1 tagA tagB same
        (eqA.of_prefix wf s3.1 hPreA3) (eqB.of_prefix wf s3.1 hPreA3) (k' + 4) t

/-- **Master Persistent Arena History Theorem (`candW2CompHistory_equiv_31G`)**:
    For EVERY `initNet : Net Tag` and EVERY frame history `fs : List Frame`:
    1. `(candW2CompHistory initNet fs).1.WellFormed`,
    2. **`(candW2CompHistory initNet fs).1.nodes.length ≤ 2 + 4 * fs.length`** (`O(u)` handles,
       COMPLETELY INDEPENDENT of `n` and decoded `stk.length`!),
    3. Every node's compressed record decodes EXACTLY to Track 31G's `history31G initNet fs`,
    4. For ANY extending well-formed arena `A` (`(candW2CompHistory initNet fs).1.PrefixOf A`),
       `candW2CompFixedHistory A initNet fs = (candW2CompHistory initNet fs).2`! -/
theorem candW2CompHistory_equiv_31G (initNet : Net Tag) (fs : List Frame) :
    let st := candW2CompHistory initNet fs
    st.1.WellFormed ∧
    st.1.nodes.length ≤ 2 + 4 * fs.length ∧
    (∀ id tag, RecordEquiv st.1 (st.2 id tag) (history31G initNet fs id tag)) ∧
    (∀ (A : StackArena), A.WellFormed → st.1.PrefixOf A →
      candW2CompFixedHistory A initNet fs = st.2) := by
  induction fs with
  | nil =>
    refine ⟨StackArena.init_wf, by simp [candW2CompHistory, StackArena.init], ?_, fun _ _ _ => rfl⟩
    intro id tag
    exact
      { acc0 := rfl, acc1 := rfl, mode := rfl, cacheHit := rfl, slot := rfl,
        scopeHandle := rfl, varShiftArg := rfl, varShiftFn := rfl,
        ropeSummary := rfl, acc0Op := rfl, acc1Op := rfl, acc0Handle := rfl, acc1Handle := rfl,
        stkValid := by change 1 < 2; decide, stkDecode := rfl }
  | cons f rest ih =>
    rcases ih with ⟨wfR, hLenR, hEqR, hFixR⟩
    let a := (candW2CompHistory initNet rest).1
    let old := (candW2CompHistory initNet rest).2
    let rA := old f.positiveId f.action.positive
    let rB := old f.negativeId f.action.negative
    let rA31 := history31G initNet rest f.positiveId f.action.positive
    let rB31 := history31G initNet rest f.negativeId f.action.negative
    have eqA : RecordEquiv a rA rA31 := hEqR f.positiveId f.action.positive
    have eqB : RecordEquiv a rB rB31 := hEqR f.negativeId f.action.negative
    have hSame : compPolMixDecision rA rB = polMixDecision31G rA31 rB31 :=
      RecordEquiv.decision_eq wfR eqA eqB
    have hAdv := advanceArenaForFrame_spec wfR f.action.positive f.action.negative
      (compPolMixDecision rA rB) eqA.stkValid eqB.stkValid
    have hLenNext : (advanceArenaForFrame a f.action.positive f.action.negative (compPolMixDecision rA rB) rA rB).nodes.length ≤
        2 + 4 * (f :: rest).length := by
      have h1 := hAdv.2.2.1
      dsimp only [a] at h1 ⊢
      simp only [List.length_cons]; omega
    refine ⟨hAdv.1, hLenNext, ?_, ?_⟩
    · intro id tag
      simp only [candW2CompHistory, candW2CompAdvance, history31G, advance31G]
      by_cases hlt : id < f.before.nextId
      · simp only [hlt, ↓reduceIte]
        exact (hEqR id tag).of_prefix wfR hAdv.1 hAdv.2.1
      · simp only [hlt, ↓reduceIte]
        rw [← hSame]
        exact hAdv.2.2.2.2 rA31 rB31 eqA eqB (id - f.before.nextId) tag
    · intro A wfA hpreA
      have hpreR : a.PrefixOf A := StackArena.prefixOf_trans hAdv.2.1 hpreA
      have hOldEq := hFixR A wfA hpreR
      funext id tag
      simp only [candW2CompFixedHistory, candW2CompFixedAdvance, candW2CompHistory, candW2CompAdvance]
      rw [hOldEq]
      by_cases hlt : id < f.before.nextId
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        exact (hAdv.2.2.2.1 (id - f.before.nextId) tag A wfA hpreA).2

/-- **FLAGSHIP SEMANTIC EQUIVALENCE THEOREM (`compPolMix_eq_polMix_oracle`)**:
    The compressed handle-indexed oracle `compPolMixOracle` (operating strictly on `O(log(2 + u))`-bit
    canonical DAG handles!) is **POINTWISE IDENTICAL** to Track 31G's raw-stack `polMixOracle31G`
    on EVERY `RefState` and EVERY fan pair `(i, j)`! -/
theorem compPolMix_eq_polMix_oracle : compPolMixOracle = polMixOracle31G := by
  funext r i j
  have h := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  exact RecordEquiv.decision_eq h.1 (h.2.2.1 i .dupPos) (h.2.2.1 j .dupNeg)

/-- **Arena Storage Bound (`candW2CompHistory_arena_totalBits_nearLinear`)**:
    For EVERY `(A, t)` and EVERY history `fs` of length `u`, `arena.nodes.length ≤ 2 + 4 * u` AND
    whenever `maxRunLen ≤ 4 * (n + 1) * u` (which holds unconditionally along every compiled trace!),
    the ENTIRE persistent `StackArena` table occupies at most `80 * (1 + n + u) * (log₂(2 + n + u) + 1)` bits! -/
theorem candW2CompHistory_arena_totalBits_nearLinear (A : Placement) (t : Term) (fs : List Frame) :
    let n := (compileRoot A t).nodes.length
    let u := fs.length
    let a := (candW2CompHistory (compileRoot A t) fs).1
    a.nodes.length ≤ 2 + 4 * u ∧
    (a.maxRunLen ≤ 4 * (n + 1) * u →
      a.totalBits ≤ 84 * (1 + n + u) * (Nat.log2 (2 + n + u) + 1)) := by
  let n := (compileRoot A t).nodes.length
  let u := fs.length
  have hHist := candW2CompHistory_equiv_31G (compileRoot A t) fs
  refine ⟨hHist.2.1, fun hRun => ?_⟩
  have hTot := StackArena.totalBits_le hHist.1
  have hL : 1 ≤ Nat.log2 (2 + n + u) + 1 := Nat.succ_pos _
  have hNodesLog : Nat.log2 (2 + (candW2CompHistory (compileRoot A t) fs).1.nodes.length) + 1 ≤
      5 * (Nat.log2 (2 + n + u) + 1) := by
    have h1 : 2 + (candW2CompHistory (compileRoot A t) fs).1.nodes.length ≤ 16 * (2 + n + u) := by
      have := hHist.2.1; dsimp only [n, u] at *; omega
    have h2 := log2_mono h1
    have h3 := log2_mul16_le (2 + n + u)
    omega
  have hRunLog : Nat.log2 (2 + (candW2CompHistory (compileRoot A t) fs).1.maxRunLen) + 1 ≤
      6 * (Nat.log2 (2 + n + u) + 1) := by
    have h1 : 2 + (candW2CompHistory (compileRoot A t) fs).1.maxRunLen ≤ 8 * ((2 + n + u) * (2 + n + u)) := by
      have hn : n + 1 ≤ 2 + n + u := by omega
      have hu : u ≤ 2 + n + u := by omega
      have hnu : (n + 1) * u ≤ (2 + n + u) * (2 + n + u) := Nat.mul_le_mul hn hu
      have h4 : 4 * (n + 1) * u = 4 * ((n + 1) * u) := Nat.mul_assoc 4 (n + 1) u
      have hSq : 4 ≤ (2 + n + u) * (2 + n + u) := by
        have : 2 ≤ 2 + n + u := by omega
        calc 4 = 2 * 2 := by decide
          _ ≤ (2 + n + u) * (2 + n + u) := Nat.mul_le_mul this this
      dsimp only [n, u] at hRun hnu h4 hSq ⊢
      omega
    have h2 := log2_mono h1
    have h3 := log2_mul_le 8 ((2 + n + u) * (2 + n + u))
    have h4 := log2_mul_le (2 + n + u) (2 + n + u)
    have hl8 : Nat.log2 8 = 3 := by decide
    omega
  have hPerNode : 2 * (Nat.log2 (2 + (candW2CompHistory (compileRoot A t) fs).1.maxRunLen) + 1) +
      (Nat.log2 (2 + (candW2CompHistory (compileRoot A t) fs).1.nodes.length) + 1) + 3 ≤
      21 * (Nat.log2 (2 + n + u) + 1) := by omega
  have hCnt : (candW2CompHistory (compileRoot A t) fs).1.nodes.length ≤ 4 * (1 + n + u) := by
    have := hHist.2.1; dsimp only [n, u] at *; omega
  calc (candW2CompHistory (compileRoot A t) fs).1.totalBits
      ≤ (candW2CompHistory (compileRoot A t) fs).1.nodes.length * (21 * (Nat.log2 (2 + n + u) + 1)) :=
        Nat.le_trans hTot (Nat.mul_le_mul_left _ hPerNode)
    _ ≤ (4 * (1 + n + u)) * (21 * (Nat.log2 (2 + n + u) + 1)) :=
        Nat.mul_le_mul_right _ hCnt
    _ = (4 * 21) * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) := by ac_rfl
    _ = 84 * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) := by rfl

/-- Exact prefix agreement: on ANY `RefState r` whose arena is a prefix of a well-formed `A`,
    `arenaOracle A r i j = compPolMixOracle r i j = polMixOracle31G r i j`! -/
theorem arenaOracle_eq_compPolMix_of_prefix {A : StackArena} (wfA : A.WellFormed) {r : RefState}
    (hpre : (candW2CompRecords r).1.PrefixOf A) (i j : Nat) :
    arenaOracle A r i j = compPolMixOracle r i j := by
  have hFix := (candW2CompHistory_equiv_31G (refInitialNet r) r.past).2.2.2 A wfA hpre
  unfold arenaOracle compPolMixOracle candW2CompFixedRecords candW2CompRecords
  rw [hFix]

theorem candW2CompHistory_prefix_of_suffix (initNet : Net Tag) (pre suf : List Frame) :
    (candW2CompHistory initNet pre).1.PrefixOf (candW2CompHistory initNet (suf ++ pre)).1 := by
  induction suf with
  | nil => exact StackArena.prefixOf_refl _
  | cons f tl ih =>
    simp only [List.cons_append, candW2CompHistory, candW2CompAdvance]
    have hH := candW2CompHistory_equiv_31G initNet (tl ++ pre)
    have hAdv := advanceArenaForFrame_spec hH.1 f.action.positive f.action.negative
      (compPolMixDecision ((candW2CompHistory initNet (tl ++ pre)).2 f.positiveId f.action.positive)
                          ((candW2CompHistory initNet (tl ++ pre)).2 f.negativeId f.action.negative))
      (hH.2.2.1 f.positiveId f.action.positive).stkValid
      (hH.2.2.1 f.negativeId f.action.negative).stkValid
    exact StackArena.prefixOf_trans ih hAdv.2.1

/-- Transport ANY `compPolMixOracle` trace `tr : Trace (RefFire compPolMixOracle) fs r z`
    EXACTLY to a `Trace (RefFire (arenaOracle arena)) fs r z` where `arena := (candW2CompRecords z).1`! -/
theorem trace_compPolMix_to_arenaOracle {fs : List Frame} {r z : RefState}
    (tr : Trace (RefFire compPolMixOracle) fs r z) :
    Trace (RefFire (arenaOracle (candW2CompRecords z).1)) fs r z := by
  let A := (candW2CompRecords z).1
  have wfA : A.WellFormed := (candW2CompHistory_equiv_31G (refInitialNet z) z.past).1
  have hGen : ∀ {xs : List Frame} {s u : RefState},
      Trace (RefFire compPolMixOracle) xs s u →
      refInitialNet u = refInitialNet z →
      (∃ suf, z.past = suf ++ u.past) →
      Trace (RefFire (arenaOracle A)) xs s u := by
    intro xs s u run hInit hSuf
    induction run with
    | nil => exact .nil
    | @cons s f mid tail u edge rest ih =>
      have hMidInit : refInitialNet mid = refInitialNet u := by
        clear ih edge hInit hSuf
        induction rest with
        | nil => rfl
        | cons e' _ ih' => exact (refInitialNet_step e').symm.trans ih'
      have hSInit : refInitialNet s = refInitialNet z :=
        (refInitialNet_step edge).symm.trans (hMidInit.trans hInit)
      have hPastStep : ∃ g, mid.past = g :: s.past := by
        cases edge with | fire _ _ => exact ⟨_, rfl⟩
      have hPastRest : ∀ {ys} {a b : RefState},
          Trace (RefFire compPolMixOracle) ys a b → ∃ sf, b.past = sf ++ a.past := by
        intro ys a b rr
        induction rr with
        | nil => exact ⟨[], rfl⟩
        | @cons x f'' y _ _ stp _ ih'' =>
          rcases ih'' with ⟨sf, hsf⟩
          cases stp with
          | @fire i j a b _ _ _ => exact ⟨sf ++ [frameOf compPolMixOracle x i j a b], by rw [hsf]; simp⟩
      rcases hPastRest rest with ⟨sf1, hsf1⟩
      rcases hSuf with ⟨sf2, hsf2⟩
      rcases hPastStep with ⟨g, hg⟩
      have hPreS : (candW2CompRecords s).1.PrefixOf A := by
        unfold A candW2CompRecords
        rw [hSInit, hsf2, hsf1, hg]
        have heq : sf2 ++ (sf1 ++ g :: s.past) = (sf2 ++ sf1 ++ [g]) ++ s.past := by simp [List.append_assoc]
        rw [heq]
        exact candW2CompHistory_prefix_of_suffix (refInitialNet z) s.past (sf2 ++ sf1 ++ [g])
      have edge' : RefFire (arenaOracle A) s f mid :=
        OracleTransport.fire edge (arenaOracle A) (fun p n _ =>
          arenaOracle_eq_compPolMix_of_prefix wfA hPreS p n)
      exact .cons edge' (ih hInit ⟨sf2, hsf2⟩)
  exact hGen tr rfl ⟨[], rfl⟩

end S8S10.CompPolMixBridge.Refinement

namespace S8S10.CompPolMixBridge.Refinement

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.ContractInventory
open S8S10.ContractWire
open S8S10.ContractWire.Connectivity
open S8S10.ContractWirePath
open S8S10.FanNativeWires (ends deg)
open S8S10.RepresentativeLift
open S8S10.CompPolMixBridge.Helpers
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine

section ArenaDrain
variable {arena : StackArena}

def candW2CompDecode (arena : StackArena) (r : RefState) : Net CandW2CompPolMixCell :=
  ⟨r.net.nodes.map (fun (i, a) => (i, .core a (candW2CompFixedRecords arena r i a))), r.net.wires⟩

theorem candW2CompDecode_initial (arena : StackArena) (A : Placement) (t : Term) :
    candW2CompDecode arena (refInit A t) = (candW2CompPolMix arena).initial A t := rfl

theorem wellFormed_coreMap {R M : Type} {base : Net Tag} {boundary : List Polarity}
    (wf : base.WellFormed nativeSignature boundary) (lbl : Nat → Tag → R) :
    (⟨base.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), base.wires⟩ : Net (Cell R M)).WellFormed
      (cellSignature R M) boundary := by
  let g : Net (Cell R M) := ⟨base.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), base.wires⟩
  have hFst : g.nodes.map Prod.fst = base.nodes.map Prod.fst := by
    dsimp only [g]; rw [List.map_map]; rfl
  have hPL : g.portList (cellSignature R M) boundary = base.portList nativeSignature boundary := by
    unfold Net.portList; dsimp only [g]
    congr 1; rw [List.flatMap_map]
    induction base.nodes with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨n, a⟩; simp only [List.flatMap_cons, ih]; rfl
  unfold Net.WellFormed Net.wellFormedB Net.polarized at wf ⊢
  change (decide (g.nodes.map Prod.fst).Nodup && decide (g.wires.flatMap fun (u, v) => [u, v]).Nodup &&
    (g.portList (cellSignature R M) boundary).all (fun entry => (g.wires.flatMap fun (u, v) => [u, v]).contains entry.1) &&
    g.wires.all fun (u, v) =>
      match (g.portList (cellSignature R M) boundary).lookup u,
            (g.portList (cellSignature R M) boundary).lookup v with
      | some p, some q => p.flip == q | _, _ => false) = true
  rw [hFst, hPL]; exact wf

theorem nextId_coreMap {R M : Type} (base : Net Tag) (lbl : Nat → Tag → R) :
    (⟨base.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), base.wires⟩ : Net (Cell R M)).nextId =
      base.nextId := by
  rcases base with ⟨ns, ws⟩
  unfold Net.nextId; dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    change max (i + 1) _ = max (i + 1) _
    exact congrArg (max (i + 1)) ih

/-! ### 4.2 Generic Live Core-Facing Manager Draining (`drain_one_coreFacingMgr` & `contract_attachCoreMgr`) -/

def swapId (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

theorem swapId_invol (a b x : Nat) : swapId a b (swapId a b x) = x := by
  unfold swapId
  by_cases h1 : x = a
  · rw [h1, if_pos rfl]
    by_cases h2 : b = a
    · rw [if_pos h2, h2]
    · rw [if_neg h2, if_pos rfl]
  · by_cases h2 : x = b
    · have hba : b ≠ a := h2 ▸ h1
      rw [h2, if_neg hba, if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

private theorem polarity_flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

private theorem list_map_eq_self {α : Type} {xs : List α} {f : α → α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))]

private theorem net_nextId_le {α : Type} {g : Net α} {B : Nat}
    (h : ∀ p ∈ g.nodes, p.1 < B) : g.nextId ≤ B := by
  rcases g with ⟨ns, ws⟩
  induction ns with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨n, a⟩
    have h1 : n < B := h (n, a) List.mem_cons_self
    have h2 : (⟨tl, ws⟩ : Net α).nextId ≤ B := ih (fun p hp => h p (.tail _ hp))
    change max (n + 1) (⟨tl, ws⟩ : Net α).nextId ≤ B
    exact Nat.max_le.mpr ⟨h1, h2⟩

theorem swapId_self_left (a b : Nat) : swapId a b a = b := by simp [swapId]

theorem swapId_self_right (a b : Nat) : swapId a b b = a := by
  unfold swapId; by_cases h : b = a <;> simp [h]

theorem swapId_ne {a b x : Nat} (ha : x ≠ a) (hb : x ≠ b) : swapId a b x = x := by
  simp [swapId, ha, hb]

/-- Update the record payload of core cell `cId` in-place (preserving node IDs and wires). -/
def updateCoreRecord (g : Net CandW2CompPolMixCell) (cId : Nat) (r' : CandW2CompressedPolMixRecord) :
    Net CandW2CompPolMixCell :=
  ⟨g.nodes.map fun (n, c) =>
    if n == cId then
      match c with
      | .core t _ => (n, .core t r')
      | .manager s m => (n, .manager s m)
    else (n, c), g.wires⟩

/-- Insert a live core-facing BipolarAF manager `(fid, .manager orient m)` directly onto
    core cell `cId`'s principal port `(.port cId 0)`. -/
def insertCoreMgrWithId (g : Net CandW2CompPolMixCell) (cId fid : Nat) (orient : Polarity)
    (m : CandW2CompPolMixMgr) : Net CandW2CompPolMixCell :=
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .port cId 0) :: g.wires.map fun (u, v) => (replacePort0 cId fid u, replacePort0 cId fid v)⟩

private theorem updateCoreRecord_stripPayload (g : Net CandW2CompPolMixCell) (cId : Nat) (r' : CandW2CompressedPolMixRecord) :
    (updateCoreRecord g cId r').mapLabels stripPayload = g.mapLabels stripPayload := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split
  · cases c <;> rfl
  · rfl

theorem updateCoreRecord_wellFormed {g : Net CandW2CompPolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary)
    (cId : Nat) (r' : CandW2CompressedPolMixRecord) :
    (updateCoreRecord g cId r').WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary := by
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary (updateCoreRecord g cId r')
  have h2 := mapLabels_wellFormed_iff (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary g
  rw [updateCoreRecord_stripPayload] at h1
  exact h1.mp (h2.mpr wf)

theorem updateCoreRecord_nextId (g : Net CandW2CompPolMixCell) (cId : Nat) (r' : CandW2CompressedPolMixRecord) :
    (updateCoreRecord g cId r').nextId = g.nextId := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord Net.nextId
  dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, c⟩
    simp only [List.map_cons]
    split
    · cases c <;> exact congrArg (max (n + 1)) ih
    · exact congrArg (max (n + 1)) ih

private theorem updateCoreRecord_mem_self {g : Net CandW2CompPolMixCell} {cId : Nat} {tag : Tag}
    {r r' : CandW2CompressedPolMixRecord} (hMem : (cId, .core tag r) ∈ g.nodes) :
    (cId, .core tag r') ∈ (updateCoreRecord g cId r').nodes := by
  unfold updateCoreRecord
  dsimp only
  exact List.mem_map.mpr ⟨(cId, .core tag r), hMem, by simp⟩

private theorem updateCoreRecord_mem_ne {g : Net CandW2CompPolMixCell} {cId n : Nat} {c : CandW2CompPolMixCell}
    {r' : CandW2CompressedPolMixRecord} (hne : n ≠ cId) (hMem : (n, c) ∈ g.nodes) :
    (n, c) ∈ (updateCoreRecord g cId r').nodes := by
  unfold updateCoreRecord
  dsimp only
  exact List.mem_map.mpr ⟨(n, c), hMem, by simp [beq_false_of_ne hne]⟩

private theorem nodup_map_of_inj_on {α β : Type} {xs : List α} {f : α → β}
    (nd : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp nd with ⟨hx, hxs⟩
    apply List.nodup_cons.mpr
    refine ⟨fun hm => ?_, ih hxs (fun a ha b hb h => hinj a (.tail _ ha) b (.tail _ hb) h)⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have hxy := hinj y (.tail _ hy) x List.mem_cons_self hfy
    exact hx (hxy ▸ hy)

private theorem wire_end_lt_nextId {α : Type} {sig : Signature α} {g : Net α} {boundary : List Polarity}
    (wf : g.WellFormed sig boundary) {e : Endpoint} (he : e ∈ ends g.wires) {n s : Nat}
    (eq : e = .port n s) : n < g.nextId := by
  subst eq
  have hMem := (ContractInventory.declared_ends wf).mem_iff.mp he
  rw [ContractInventory.keys] at hMem
  rcases List.mem_append.mp hMem with hpin | hport
  · obtain ⟨_, _, h2⟩ := List.mem_map.mp hpin; cases h2
  · obtain ⟨⟨m, c⟩, hmc, h1⟩ := List.mem_flatMap.mp hport
    obtain ⟨_, _, h2⟩ := List.mem_map.mp h1
    cases h2
    exact g.lt_nextId_of_mem hmc

private theorem replacePort0_eq_self {cId fid : Nat} {e : Endpoint} (hne : e ≠ .port cId 0) :
    replacePort0 cId fid e = e := by
  cases e with
  | pin _ => rfl
  | port n s =>
    cases s with
    | zero =>
      have hne' : n ≠ cId := fun h => hne (by subst h; rfl)
      simp [replacePort0, beq_false_of_ne hne']
    | succ _ => rfl

private theorem replacePort0_inj_of_fresh {cId fid : Nat} {u v : Endpoint}
    (hu : u ≠ .port fid 1) (hv : v ≠ .port fid 1)
    (heq : replacePort0 cId fid u = replacePort0 cId fid v) : u = v := by
  by_cases huc : u = .port cId 0
  · subst huc
    by_cases hvc : v = .port cId 0
    · exact hvc.symm
    · rw [replacePort0_eq_self hvc] at heq
      simp only [replacePort0, beq_self_eq_true, ↓reduceIte] at heq
      exact (hv heq.symm).elim
  · rw [replacePort0_eq_self huc] at heq
    by_cases hvc : v = .port cId 0
    · subst hvc
      simp only [replacePort0, beq_self_eq_true, ↓reduceIte] at heq
      exact (hu heq).elim
    · rw [replacePort0_eq_self hvc] at heq
      exact heq

private theorem insertCoreMgrWithId_hasWire_iff (g : Net CandW2CompPolMixCell)
    (cId fid : Nat) (orient : Polarity) (m : CandW2CompPolMixMgr) (u v : Endpoint) :
    (insertCoreMgrWithId g cId fid orient m).HasWire u v ↔
      (u = .port fid 0 ∧ v = .port cId 0) ∨
      (u = .port cId 0 ∧ v = .port fid 0) ∨
      ∃ u₀ v₀, g.HasWire u₀ v₀ ∧ u = replacePort0 cId fid u₀ ∧ v = replacePort0 cId fid v₀ := by
  unfold Net.HasWire insertCoreMgrWithId
  dsimp only
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_map]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨⟨a, b⟩, hab, rfl, rfl⟩))
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inr ⟨a, b, .inl hab, rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨b, a, .inr hab, rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u₀, v₀, hw, rfl, rfl⟩)
    · exact .inl (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · rcases hw with h1 | h2
      · exact .inl (.inr ⟨(u₀, v₀), h1, rfl, rfl⟩)
      · exact .inr (.inr ⟨(v₀, u₀), h2, rfl, rfl⟩)

private theorem lookup_append_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : k ∉ xs.map Prod.fst) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == a) = false := beq_false_of_ne h.1
    simp only [List.cons_append, List.lookup, hne]
    exact ih h.2

private theorem lookup_eq_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} (nd : (xs.map Prod.fst).Nodup) {k : α} {v : β}
    (hm : (k, v) ∈ xs) : xs.lookup k = some v := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases List.nodup_cons.mp nd with ⟨hnot, htl⟩
    rcases List.mem_cons.mp hm with heq | hmem
    · cases heq; simp [List.lookup]
    · have hne : k ≠ a := fun h => hnot (List.mem_map.mpr ⟨(k, v), hmem, h⟩)
      simp only [List.lookup, beq_false_of_ne hne]
      exact ih htl hmem

private theorem insertCoreMgrWithId_wellFormed {g : Net CandW2CompPolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary)
    {cId fid : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid)
    (m : CandW2CompPolMixMgr) :
    (insertCoreMgrWithId g cId fid tag.principal.flip m).WellFormed
      (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let g' := insertCoreMgrWithId g cId fid tag.principal.flip m
  have hUn := wf
  unfold Net.WellFormed Net.wellFormedB Net.polarized at hUn ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hUn ⊢
  rcases hUn with ⟨⟨⟨hNdN, hNdE⟩, hCov⟩, hPol⟩
  have hcLt : cId < g.nextId := g.lt_nextId_of_mem hMem
  have hNeFC : fid ≠ cId := by omega
  have hFidNotNode : fid ∉ g.nodes.map Prod.fst := by
    intro hm
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hm
    have := g.lt_nextId_of_mem hx; omega
  have hFidNotEnd : ∀ s, Endpoint.port fid s ∉ ends g.wires := by
    intro s hm
    have := wire_end_lt_nextId wf hm rfl; omega
  have hEnds' : ends g'.wires = .port fid 0 :: .port cId 0 :: (ends g.wires).map (replacePort0 cId fid) := by
    change ends ((.port fid 0, .port cId 0) :: g.wires.map fun (u, v) => (replacePort0 cId fid u, replacePort0 cId fid v)) = _
    unfold ends
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    congr 2
    induction g.wires with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨u, v⟩; simp [ih]
  have hNdN' : (g'.nodes.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hFidNotNode, hNdN⟩
  have hNdE' : (ends g'.wires).Nodup := by
    rw [hEnds', List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · cases h1; exact hNeFC rfl
      · obtain ⟨e, he, hrep⟩ := List.mem_map.mp h2
        by_cases hce : e = .port cId 0
        · subst hce; simp [replacePort0] at hrep
        · rw [replacePort0_eq_self hce] at hrep; exact hFidNotEnd 0 (hrep ▸ he)
    · intro hm
      obtain ⟨e, he, hrep⟩ := List.mem_map.mp hm
      by_cases hce : e = .port cId 0
      · subst hce; simp [replacePort0] at hrep
      · rw [replacePort0_eq_self hce] at hrep; exact hce hrep
    · refine nodup_map_of_inj_on hNdE fun a ha b hb heq => ?_
      exact replacePort0_inj_of_fresh (fun h => hFidNotEnd 1 (h ▸ ha)) (fun h => hFidNotEnd 1 (h ▸ hb)) heq
  have hc0MemPL : (Endpoint.port cId 0, tag.principal) ∈ g.portList sig boundary := by
    unfold Net.portList
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(cId, .core tag r), hMem, ?_⟩
    exact List.mem_cons_self
  have hc0End : Endpoint.port cId 0 ∈ ends g.wires := hCov _ hc0MemPL
  have hPL' : g'.portList sig boundary =
      (boundary.zipIdx.map fun (p, k) => (Endpoint.pin k, p)) ++
      ((Endpoint.port fid 0, tag.principal.flip) ::
       (Endpoint.port fid 1, tag.principal) ::
       g.nodes.flatMap fun (id, t) => ((sig.principal t :: sig.aux t).zipIdx.map fun (p, k) => (Endpoint.port id k, p))) := by
    unfold Net.portList g' insertCoreMgrWithId
    simp [sig, cellSignature, polarity_flip_flip]
  have hCov' : ∀ entry ∈ g'.portList sig boundary, entry.1 ∈ ends g'.wires := by
    intro entry hEnt
    rw [hEnds']
    rw [hPL'] at hEnt
    rcases List.mem_append.mp hEnt with hPin | hRest
    · have hInG : entry ∈ g.portList sig boundary := List.mem_append_left _ hPin
      have hE : entry.1 ∈ ends g.wires := hCov entry hInG
      have hNotC0 : entry.1 ≠ .port cId 0 := by
        obtain ⟨⟨_, _⟩, _, hEq⟩ := List.mem_map.mp hPin
        rw [← hEq]; intro hc; cases hc
      exact .tail _ (.tail _ (List.mem_map.mpr ⟨entry.1, hE, replacePort0_eq_self hNotC0⟩))
    · rcases List.mem_cons.mp hRest with rfl | hRest2
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hRest2 with rfl | hNode
        · exact .tail _ (.tail _ (List.mem_map.mpr ⟨.port cId 0, hc0End, by simp [replacePort0]⟩))
        · have hInG : entry ∈ g.portList sig boundary := List.mem_append_right _ hNode
          have hE : entry.1 ∈ ends g.wires := hCov entry hInG
          by_cases hce : entry.1 = .port cId 0
          · rw [hce]; exact .tail _ List.mem_cons_self
          · exact .tail _ (.tail _ (List.mem_map.mpr ⟨entry.1, hE, replacePort0_eq_self hce⟩))
  have hPLKeysG : ((g.portList sig boundary).map Prod.fst).Nodup :=
    ContractInventory.keys_nodup sig boundary g hNdN
  have hPLKeysG' : ((g'.portList sig boundary).map Prod.fst).Nodup :=
    ContractInventory.keys_nodup sig boundary g' hNdN'
  have hc0LookupG : (g.portList sig boundary).lookup (.port cId 0) = some tag.principal :=
    lookup_eq_of_mem_nodup hPLKeysG hc0MemPL
  have hLookupFid0 : (g'.portList sig boundary).lookup (.port fid 0) = some tag.principal.flip := by
    refine lookup_eq_of_mem_nodup hPLKeysG' ?_
    rw [hPL']; exact List.mem_append_right _ List.mem_cons_self
  have hLookupFid1 : (g'.portList sig boundary).lookup (.port fid 1) = some tag.principal := by
    refine lookup_eq_of_mem_nodup hPLKeysG' ?_
    rw [hPL']; exact List.mem_append_right _ (.tail _ List.mem_cons_self)
  have hLookupOther : ∀ e ∈ ends g.wires,
      (g'.portList sig boundary).lookup (replacePort0 cId fid e) = (g.portList sig boundary).lookup e := by
    intro e he
    by_cases hce : e = .port cId 0
    · subst hce
      simp only [replacePort0, beq_self_eq_true, ↓reduceIte]
      rw [hLookupFid1, hc0LookupG]
    · rw [replacePort0_eq_self hce]
      have hNe0 : e ≠ .port fid 0 := fun h => hFidNotEnd 0 (h ▸ he)
      have hNe1 : e ≠ .port fid 1 := fun h => hFidNotEnd 1 (h ▸ he)
      have hInKeys := (ContractInventory.declared_ends wf).mem_iff.mp he
      obtain ⟨⟨e', p⟩, hep, rfl⟩ := List.mem_map.mp hInKeys
      have hLU_G : (g.portList sig boundary).lookup e' = some p := lookup_eq_of_mem_nodup hPLKeysG hep
      have hep' : (e', p) ∈ g'.portList sig boundary := by
        rw [hPL']
        unfold Net.portList at hep
        rcases List.mem_append.mp hep with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (.tail _ (.tail _ h2))
      rw [hLU_G, lookup_eq_of_mem_nodup hPLKeysG' hep']
  have hPol' : ∀ w ∈ g'.wires,
      (match (g'.portList sig boundary).lookup w.1, (g'.portList sig boundary).lookup w.2 with
       | some p, some q => p.flip == q | _, _ => false) = true := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hMap
    · dsimp only
      have hc0LookupG' : (g'.portList sig boundary).lookup (.port cId 0) = some tag.principal := by
        refine lookup_eq_of_mem_nodup hPLKeysG' ?_
        rw [hPL']
        unfold Net.portList at hc0MemPL
        rcases List.mem_append.mp hc0MemPL with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (.tail _ (.tail _ h2))
      rw [hLookupFid0, hc0LookupG']
      simp [polarity_flip_flip]
    · obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hMap
      dsimp only
      have huEnd : u ∈ ends g.wires :=
        List.mem_flatMap.mpr ⟨(u, v), huv, List.mem_cons_self⟩
      have hvEnd : v ∈ ends g.wires :=
        List.mem_flatMap.mpr ⟨(u, v), huv, .tail _ List.mem_cons_self⟩
      rw [hLookupOther u huEnd, hLookupOther v hvEnd]
      exact hPol (u, v) huv
  exact ⟨⟨⟨hNdN', hNdE'⟩, hCov'⟩, hPol'⟩

private theorem unique_mate_of_nodup {α : Type} {g : Net α} (nd : (ends g.wires).Nodup)
    {x y z : Endpoint} (hxy : g.HasWire x y) (hyz : g.HasWire y z) : x = z := by
  rcases g with ⟨ns, ws⟩
  unfold Net.HasWire at hxy hyz
  dsimp only at nd hxy hyz
  induction ws with
  | nil => cases hxy with | inl h => cases h | inr h => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hnd : (a :: b :: ends tl).Nodup := nd
    rcases List.nodup_cons.mp hnd with ⟨haNot, hnd2⟩
    rcases List.nodup_cons.mp hnd2 with ⟨hbNot, htlNd⟩
    have hMemTL : ∀ {u v}, ((u, v) ∈ tl ∨ (v, u) ∈ tl) → u ∈ ends tl ∧ v ∈ ends tl := by
      intro u v h
      rcases h with h1 | h2
      · exact ⟨List.mem_flatMap.mpr ⟨(u, v), h1, List.mem_cons_self⟩,
               List.mem_flatMap.mpr ⟨(u, v), h1, .tail _ List.mem_cons_self⟩⟩
      · exact ⟨List.mem_flatMap.mpr ⟨(v, u), h2, .tail _ List.mem_cons_self⟩,
               List.mem_flatMap.mpr ⟨(v, u), h2, List.mem_cons_self⟩⟩
    have hxy' : (x = a ∧ y = b) ∨ (y = a ∧ x = b) ∨ ((x, y) ∈ tl ∨ (y, x) ∈ tl) := by
      rcases hxy with h1 | h2
      · rcases List.mem_cons.mp h1 with h | h
        · cases h; exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl h))
      · rcases List.mem_cons.mp h2 with h | h
        · cases h; exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inr h))
    have hyz' : (y = a ∧ z = b) ∨ (z = a ∧ y = b) ∨ ((y, z) ∈ tl ∨ (z, y) ∈ tl) := by
      rcases hyz with h1 | h2
      · rcases List.mem_cons.mp h1 with h | h
        · cases h; exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr (.inl h))
      · rcases List.mem_cons.mp h2 with h | h
        · cases h; exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inr h))
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | htl1 <;>
    rcases hyz' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | htl2
    · exact (haNot (h1 ▸ List.mem_cons_self)).elim
    · exact h1.symm
    · exact (hbNot (hMemTL htl2).1).elim
    · exact h2.symm
    · exact (haNot (h2 ▸ List.mem_cons_self)).elim
    · exact (haNot (.tail _ (hMemTL htl2).1)).elim
    · exact (haNot (.tail _ (h1 ▸ (hMemTL htl1).2))).elim
    · exact (hbNot (h2 ▸ (hMemTL htl1).2)).elim
    · exact ih htlNd htl1 htl2

private theorem walk_to_eq_or_hasWire {α : Type} {h : Net α} (nd : (ends h.wires).Nodup)
    (ws : List Link) (proj : Joint → Endpoint)
    (hEdge : ∀ u v, (u, v) ∈ ws → proj u = proj v ∨ h.HasWire (proj u) (proj v))
    {x y : Joint} (w : Walk ws x y) : proj x = proj y ∨ h.HasWire (proj x) (proj y) := by
  induction w with
  | refl => exact .inl rfl
  | edge m => exact hEdge _ _ m
  | symm _ ih =>
    rcases ih with heq | hw
    · exact .inl heq.symm
    · exact .inr (hw.elim .inr .inl)
  | trans _ _ ih1 ih2 =>
    rcases ih1 with h1 | hw1 <;> rcases ih2 with h2 | hw2
    · exact .inl (h1.trans h2)
    · exact .inr (h1 ▸ hw2)
    · exact .inr (h2 ▸ hw1)
    · exact .inl (unique_mate_of_nodup nd hw1 hw2)

private theorem walk_eq_of_absent {ws : List Link} {x y : Joint}
    (hAbs : ∀ u v, (u, v) ∈ ws → u ≠ x ∧ v ≠ x) (w : Walk ws x y) : x = y := by
  have hGen : ∀ {a b}, Walk ws a b → (a = x → b = x) ∧ (b = x → a = x) := by
    intro a b w'
    induction w' with
    | refl => exact ⟨id, id⟩
    | edge m =>
      have ⟨h1, h2⟩ := hAbs _ _ m
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 => exact ⟨fun h => ih2.1 (ih1.1 h), fun h => ih1.2 (ih2.2 h)⟩
  exact ((hGen w).1 rfl).symm

private theorem walk_cons_isolated {ws : List Link} {x₀ y₀ : Joint}
    (hAbsX : ∀ u v, (u, v) ∈ ws → u ≠ x₀ ∧ v ≠ x₀)
    (hAbsY : ∀ u v, (u, v) ∈ ws → u ≠ y₀ ∧ v ≠ y₀) (a b : Joint) :
    Walk ((x₀, y₀) :: ws) a b ↔ (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀) ∨ Walk ws a b := by
  constructor
  · intro w
    induction w with
    | refl => exact .inr (.inr (.refl _))
    | edge m =>
      rcases List.mem_cons.mp m with h | h
      · cases h; exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr (.edge h))
    | symm _ ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hw
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr hw.symm)
    | trans _ _ ih1 ih2 =>
      rcases ih1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hw1 <;>
      rcases ih2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hw2
      · subst h2; exact .inl ⟨rfl, rfl⟩
      · subst h2; exact .inr (.inr (.refl _))
      · have hEq := walk_eq_of_absent hAbsY hw2; subst hEq; exact .inl ⟨rfl, rfl⟩
      · subst h2; exact .inr (.inr (.refl _))
      · subst h2; exact .inr (.inl ⟨rfl, rfl⟩)
      · have hEq := walk_eq_of_absent hAbsX hw2; subst hEq; exact .inr (.inl ⟨rfl, rfl⟩)
      · have hEq := walk_eq_of_absent hAbsX (h1 ▸ hw1.symm); subst hEq; subst h1; subst h2; exact .inl ⟨rfl, rfl⟩
      · have hEq := walk_eq_of_absent hAbsY (h1 ▸ hw1.symm); subst hEq; subst h1; subst h2; exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (hw1.trans hw2))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hw)
    · exact .edge List.mem_cons_self
    · exact (Walk.edge List.mem_cons_self).symm
    · exact hw.map id (fun _ _ m => .edge (.tail _ m))

private theorem aux_slot_lt_of_wf {g : Net CandW2CompPolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary)
    {cId s : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes)
    (he : Endpoint.port cId (s + 1) ∈ ends g.wires) : s < tag.aux.length := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  have hIn := (ContractInventory.declared_ends wf).mem_iff.mp he
  rw [ContractInventory.keys] at hIn
  rcases List.mem_append.mp hIn with hpin | hport
  · obtain ⟨_, _, h2⟩ := List.mem_map.mp hpin; cases h2
  · obtain ⟨⟨m, d⟩, hmd, h1⟩ := List.mem_flatMap.mp hport
    obtain ⟨k, hk, h2⟩ := List.mem_map.mp h1
    cases h2
    have hnd := ReachableNodeIds.of_wellFormed wf
    have hcd : d = .core tag r := by
      have h1' := lookup_eq_of_mem_nodup hnd hmd
      have h2' := lookup_eq_of_mem_nodup hnd hMem
      exact Option.some.inj (h1'.symm.trans h2')
    subst hcd
    have hlt := List.mem_range.mp hk
    dsimp only [sig, cellSignature] at hlt
    omega

private theorem rename_residents_swap_perm {g : Net CandW2CompPolMixCell}
    (hNdN : (g.nodes.map Prod.fst).Nodup)
    {cId fid fid' : Nat} {tag : Tag} {r r' : CandW2CompressedPolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid) (hLt : fid < fid') :
    (((g.nodes.filter fun (p : Nat × CandW2CompPolMixCell) => p.1 != cId).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) ++
      [(cId, Cell.core tag r')]).Perm (updateCoreRecord g cId r').nodes := by
  have hFilt : (g.nodes.filter fun (p : Nat × CandW2CompPolMixCell) => p.1 != cId).map (fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) =
      g.nodes.filter fun n => n.1 != cId := by
    refine list_map_eq_self fun ⟨n, c⟩ hp => ?_
    rcases List.mem_filter.mp hp with ⟨hIn, hNeB⟩
    have hNeC : n ≠ cId := by simpa using hNeB
    have hLtG : n < g.nextId := g.lt_nextId_of_mem hIn
    have hNeF : n ≠ fid' := by omega
    simp [swapId_ne hNeC hNeF]
  rw [hFilt]
  have hUpd : (updateCoreRecord g cId r').nodes.Perm
      ((cId, .core tag r') :: g.nodes.filter (fun n => n.1 != cId)) := by
    unfold updateCoreRecord; dsimp only
    have hAllLt : ∀ xs : List (Nat × CandW2CompPolMixCell),
        (xs.map Prod.fst).Nodup → (cId, .core tag r) ∈ xs →
        (xs.map fun (p : Nat × CandW2CompPolMixCell) => if p.1 == cId then match p.2 with | .core t _ => (p.1, .core t r') | .manager s m => (p.1, .manager s m) else p).Perm
          ((cId, .core tag r') :: xs.filter (fun n => n.1 != cId)) := by
      intro xs nd hm
      induction xs with
      | nil => cases hm
      | cons hd tl ih =>
        rcases hd with ⟨n, c⟩
        rcases List.nodup_cons.mp nd with ⟨hnot, htl⟩
        rcases List.mem_cons.mp hm with heq | hmem
        · cases heq
          have hMapTl : (tl.map fun (p : Nat × CandW2CompPolMixCell) => if p.1 == cId then match p.2 with | .core t _ => (p.1, .core t r') | .manager s m => (p.1, .manager s m) else p) = tl := by
            refine list_map_eq_self fun ⟨x, y⟩ hxy => ?_
            have hne : x ≠ cId := fun h => hnot (List.mem_map.mpr ⟨(x, y), hxy, h⟩)
            simp [beq_false_of_ne hne]
          have hFiltTl : tl.filter (fun p => p.1 != cId) = tl := by
            refine List.filter_eq_self.mpr fun ⟨x, y⟩ hxy => ?_
            have hne : x ≠ cId := fun h => hnot (List.mem_map.mpr ⟨(x, y), hxy, h⟩)
            simp [hne]
          simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.filter_cons,
            bne_self_eq_false, Bool.false_eq_true]
          rw [hMapTl, hFiltTl]
        · have hne : n ≠ cId := fun h => hnot (List.mem_map.mpr ⟨(cId, .core tag r), hmem, h.symm⟩)
          have hbne : (n != cId) = true := by simp [hne]
          simp only [List.map_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons, hbne]
          exact ((ih htl hmem).cons _).trans (.swap ..)
    exact hAllLt g.nodes hNdN hMem
  exact List.perm_append_singleton _ _ |>.trans hUpd.symm

/-- Single-step silent drain of a pure (`afL`/`afR`) core-facing BipolarAF manager (`S1`/`S2`)
    onto core cell `cId`, updating `cId`'s record in-place via `(absorbStep arena) m r`. -/
private theorem drain_one_coreFacingMgr_pure {g : Net CandW2CompPolMixCell}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid)
    {m : CandW2CompPolMixMgr} (hPure : ∀ a b c d e f g' h', m ≠ .afE a b c d e f g' h') :
    Fire (candW2CompPolMix arena).toMachine (graphOf (insertCoreMgrWithId g cId fid tag.principal.flip m)) ⟨none, 0⟩
      (graphOf (updateCoreRecord g cId ((absorbStep arena) m r))) := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let g1 := insertCoreMgrWithId g cId fid tag.principal.flip m
  have wf1 : g1.WellFormed sig [.neg] := insertCoreMgrWithId_wellFormed wf hMem hFresh m
  have hNdN : (g.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed wf
  have hNdE : (ends g.wires).Nodup := ContractWirePath.ends_unique wf
  have hcLt : cId < g.nextId := g.lt_nextId_of_mem hMem
  have hNeFC : fid ≠ cId := by omega
  have hFidNotNode : fid ∉ g.nodes.map Prod.fst := by
    intro hm; obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hm
    have := g.lt_nextId_of_mem hx; omega
  have hNext1 : g1.nextId = fid + 1 := by
    change max (fid + 1) g.nextId = fid + 1; omega
  let fid' := g1.nextId
  have hLtFid : fid < fid' := by dsimp only [fid']; omega
  let r' := (absorbStep arena) m r
  let h := updateCoreRecord g cId r'
  have wfh : h.WellFormed sig [.neg] := updateCoreRecord_wellFormed wf cId r'
  have hNdEh : (ends h.wires).Nodup := ContractWirePath.ends_unique wfh
  let f : RepresentativeFire.Names := ⟨swapId cId fid', swapId cId fid', swapId_invol cId fid', swapId_invol cId fid'⟩
  have hRenG : ∀ {e}, e ∈ ends g.wires → (∀ s, e ≠ .port cId s) → renameEndpoint f.name e = e := by
    intro e he hnc
    cases e with
    | pin _ => rfl
    | port n s =>
      have hlt : n < g.nextId := wire_end_lt_nextId wf he rfl
      have hneC : n ≠ cId := fun h => hnc s (by subst h; rfl)
      have hneF : n ≠ fid' := by omega
      simp [renameEndpoint, f, swapId_ne hneC hneF]
  have hResFilt : g.nodes.filter (fun n => n.1 != cId && n.1 != fid) = g.nodes.filter (fun n => n.1 != cId) := by
    refine List.filter_congr fun p hnc => ?_
    rcases p with ⟨n, c⟩
    have hlt := g.lt_nextId_of_mem hnc
    have hne : n ≠ fid := by omega
    simp [hne]
  have hResFilt2 : g.nodes.filter (fun n => n.1 != fid && n.1 != cId) = g.nodes.filter (fun n => n.1 != cId) := by
    refine List.filter_congr fun p hnc => ?_
    rcases p with ⟨n, c⟩
    have hlt := g.lt_nextId_of_mem hnc
    have hne : n ≠ fid := by omega
    simp [hne]
  cases hp : tag.principal with
  | pos =>
    have hAct : ActiveAt sig g1 cId fid (.core tag r) (.manager .neg m) := by
      refine ⟨hNeFC.symm, .tail _ hMem, ?_, ?_, rfl, .inr List.mem_cons_self⟩
      · simp [g1, insertCoreMgrWithId, hp, Polarity.flip]
      · simp [sig, cellSignature, hp]
    let k := tag.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    let rhs : Net CandW2CompPolMixCell := ⟨[(0, .core tag r')], (.port 0 0, .pin k) :: auxWires⟩
    have hRule : (candW2CompPolMix arena).rule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩ := by
      change (candW2CompPolMixRule arena) (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩
      cases m with
      | afL _ _ _ _ => simp [candW2CompPolMixRule, hp, rhs, auxWires, k, r']
      | afR _ _ _ _ => simp [candW2CompPolMixRule, hp, rhs, auxWires, k, r']
      | afE a b c d e f' g' h' => exact (hPure a b c d e f' g' h' rfl).elim
    have hFire := Fire.fire (B := (candW2CompPolMix arena).toMachine) hAct hRule
    have hMC : managerCount rhs = 0 := rfl
    have hVal : ValidRHS sig (.core tag r) (.manager .neg m) rhs := (candW2CompPolMix arena).typed _ _ _ hRule
    let g2 := contract sig g1 cId fid (.core tag r) (.manager .neg m) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf h := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfh ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2CompPolMixCell) => n.1 != cId && n.1 != fid) ++
            [(fid', Cell.core tag r')]).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)).Perm h.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != cId && n.1 != fid) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != cId && n.1 != fid)) = _
          simp [hResFilt]
        rw [hF1, List.map_append]
        simpa [swapId_self_right] using rename_residents_swap_perm hNdN hMem hFresh hLtFid
      · intro u v
        rw [ContractWirePath.hasWire_iff wf1 hAct hVal u v]
        let ws := ContractWirePath.staged sig g1 cId fid (.core tag r) rhs
        let proj : Joint → Endpoint
          | .outer e => renameEndpoint f.name e
          | .socket s => if s = k then .port cId 0 else .port cId (1 + s)
        have hOldMap : ∀ e ∈ ends g.wires,
            ContractWire.oldEnd cId fid k (replacePort0 cId fid e) =
              some (match e with
                    | .port n 0 => if n = cId then .socket k else .outer e
                    | .port n (s + 1) => if n = cId then .socket s else .outer e
                    | .pin p => .outer (.pin p)) := by
          intro e he
          cases e with
          | pin p => rfl
          | port n s =>
            have hlt := wire_end_lt_nextId wf he rfl
            have hneF : n ≠ fid := by omega
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd, hNeFC]
              · simp [replacePort0, beq_false_of_ne hnc, ContractWire.oldEnd, hnc, hneF]
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd]
              · simp [replacePort0, ContractWire.oldEnd, hnc, hneF]
        have hProjOld : ∀ e ∈ ends g.wires, ∀ j,
            ContractWire.oldEnd cId fid k (replacePort0 cId fid e) = some j → proj j = e := by
          intro e he j hj
          rw [hOldMap e he] at hj; cases hj
          cases e with
          | pin p => rfl
          | port n s =>
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [proj]
              · simp only [hnc, ↓reduceIte, proj]
                exact hRenG he (fun _ h => by cases h; exact hnc rfl)
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc
                have hslt : s < k := aux_slot_lt_of_wf wf hMem he
                have hneK : s ≠ k := by omega
                simp [proj, hneK, Nat.add_comm]
              · simp only [hnc, ↓reduceIte, proj]
                exact hRenG he (fun _ h => by cases h; exact hnc rfl)
        constructor
        · rintro ⟨hne, w⟩
          have hEdge : ∀ x y, (x, y) ∈ ws → proj x = proj y ∨ h.HasWire (proj x) (proj y) := by
            intro x y hm
            rcases List.mem_append.mp hm with hFr | hPa
            · obtain ⟨⟨a, b⟩, hab, hboth⟩ := List.mem_filterMap.mp hFr
              rcases List.mem_cons.mp hab with h0 | hMap
              · cases h0
                simp [ContractWire.both, ContractWire.oldEnd] at hboth
              · obtain ⟨⟨a₀, b₀⟩, hab₀, hEq⟩ := List.mem_map.mp hMap
                cases hEq
                have haEnd : a₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, List.mem_cons_self⟩
                have hbEnd : b₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, .tail _ List.mem_cons_self⟩
                change ContractWire.both (ContractWire.oldEnd cId fid k) (replacePort0 cId fid a₀, replacePort0 cId fid b₀) = some (x, y) at hboth
                cases h1 : ContractWire.oldEnd cId fid k (replacePort0 cId fid a₀) with
                | none => simp [ContractWire.both, h1] at hboth
                | some x' =>
                  cases h2 : ContractWire.oldEnd cId fid k (replacePort0 cId fid b₀) with
                  | none => simp [ContractWire.both, h1, h2] at hboth
                  | some y' =>
                    simp [ContractWire.both, h1, h2] at hboth
                    rcases hboth with ⟨rfl, rfl⟩
                    rw [hProjOld a₀ haEnd x' h1, hProjOld b₀ hbEnd y' h2]
                    exact .inr (.inl hab₀)
            · obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp hPa
              cases hEq
              rcases List.mem_cons.mp hab with h0 | hAux
              · cases h0
                simp [ContractWire.newEnd, proj, renameEndpoint, f, swapId_self_right, fid']
              · obtain ⟨j, hj, hEqj⟩ := List.mem_map.mp hAux
                cases hEqj
                have hjlt : j < k := List.mem_range.mp hj
                have hjne : j ≠ k := by omega
                simp [ContractWire.newEnd, proj, renameEndpoint, f, swapId_self_right, hjne, fid']
          rcases walk_to_eq_or_hasWire hNdEh ws proj hEdge w with hEq | hW
          · exfalso
            have hInj : renameEndpoint f.name u = renameEndpoint f.name v → u = v := fun eq => by
              have := congrArg (renameEndpoint f.undo) eq
              cases u <;> cases v <;> simp [renameEndpoint, f, swapId_invol] at this ⊢ <;> exact this
            exact hne (hInj hEq)
          · exact hW
        · intro hW
          have hNe : u ≠ v := fun hEq =>
            ContractWirePath.no_loop hNdEh (hEq ▸ hW)
          refine ⟨hNe, ?_⟩
          have hWalkEnd : ∀ e ∈ ends g.wires, ∀ j,
              ContractWire.oldEnd cId fid k (replacePort0 cId fid e) = some j →
              Walk ws (.outer (renameEndpoint f.undo e)) j := by
            intro e he j hj
            rw [hOldMap e he] at hj; cases hj
            cases e with
            | pin p => exact .refl _
            | port n s =>
              cases s with
              | zero =>
                by_cases hnc : n = cId
                · subst hnc
                  simp only [↓reduceIte, renameEndpoint, f, swapId_self_left]
                  refine .edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 0, .pin k), List.mem_cons_self, ?_⟩))
                  simp [ContractWire.newEnd, fid']
                · simp only [hnc, ↓reduceIte]
                  have hlt := wire_end_lt_nextId wf he rfl
                  have hneF : n ≠ fid' := by omega
                  simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
              | succ s =>
                by_cases hnc : n = cId
                · subst hnc
                  have hslt : s < k := aux_slot_lt_of_wf wf hMem he
                  simp only [↓reduceIte, renameEndpoint, f, swapId_self_left]
                  refine .edge (List.mem_append_right _ (List.mem_map.mpr
                    ⟨(.port 0 (1 + s), .pin s), .tail _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hslt, rfl⟩), ?_⟩))
                  simp [ContractWire.newEnd, fid', Nat.add_comm]
                · simp only [hnc, ↓reduceIte]
                  have hlt := wire_end_lt_nextId wf he rfl
                  have hneF : n ≠ fid' := by omega
                  simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
          let a₀ := renameEndpoint f.name u
          let b₀ := renameEndpoint f.name v
          have ha₀End : a₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) hW
          have hb₀End : b₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) (hW.elim .inr .inl)
          have hUndoA : renameEndpoint f.undo a₀ = u := by cases u <;> simp [a₀, renameEndpoint, f, swapId_invol]
          have hUndoB : renameEndpoint f.undo b₀ = v := by cases v <;> simp [b₀, renameEndpoint, f, swapId_invol]
          obtain ⟨ja, hja⟩ : ∃ ja, ContractWire.oldEnd cId fid k (replacePort0 cId fid a₀) = some ja :=
            ⟨_, hOldMap a₀ ha₀End⟩
          obtain ⟨jb, hjb⟩ : ∃ jb, ContractWire.oldEnd cId fid k (replacePort0 cId fid b₀) = some jb :=
            ⟨_, hOldMap b₀ hb₀End⟩
          have hWa := hUndoA ▸ hWalkEnd a₀ ha₀End ja hja
          have hWb := hUndoB ▸ hWalkEnd b₀ hb₀End jb hjb
          have hMid : Walk ws ja jb := by
            rcases hW with hab | hba
            · refine .edge (List.mem_append_left _ (List.mem_filterMap.mpr
                ⟨(replacePort0 cId fid a₀, replacePort0 cId fid b₀),
                 .tail _ (List.mem_map.mpr ⟨(a₀, b₀), hab, rfl⟩), ?_⟩))
              change ContractWire.both (ContractWire.oldEnd cId fid k) _ = some (ja, jb)
              simp [ContractWire.both, hja, hjb]
            · refine (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr
                ⟨(replacePort0 cId fid b₀, replacePort0 cId fid a₀),
                 .tail _ (List.mem_map.mpr ⟨(b₀, a₀), hba, rfl⟩), ?_⟩))).symm
              change ContractWire.both (ContractWire.oldEnd cId fid k) _ = some (jb, ja)
              simp [ContractWire.both, hja, hjb]
          exact (hWa.trans hMid).trans hWb.symm
    change Fire (candW2CompPolMix arena).toMachine (graphOf g1) ⟨none, 0⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.pos.flip m := by simp [g1, hp]
    rw [hG1] at hFire
    exact hFire
  | neg =>
    have hAct : ActiveAt sig g1 fid cId (.manager .pos m) (.core tag r) := by
      refine ⟨hNeFC, ?_, .tail _ hMem, rfl, ?_, .inl List.mem_cons_self⟩
      · simp [g1, insertCoreMgrWithId, hp, Polarity.flip]
      · simp [sig, cellSignature, hp]
    let k := tag.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandW2CompPolMixCell := ⟨[(0, .core tag r')], (.port 0 0, .pin 0) :: auxWires⟩
    have hRule : (candW2CompPolMix arena).rule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩ := by
      change (candW2CompPolMixRule arena) (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩
      cases m with
      | afL _ _ _ _ => simp [candW2CompPolMixRule, hp, rhs, auxWires, k, r']
      | afR _ _ _ _ => simp [candW2CompPolMixRule, hp, rhs, auxWires, k, r']
      | afE a b c d e f' g' h' => exact (hPure a b c d e f' g' h' rfl).elim
    have hFire := Fire.fire (B := (candW2CompPolMix arena).toMachine) hAct hRule
    have hMC : managerCount rhs = 0 := rfl
    have hVal : ValidRHS sig (.manager .pos m) (.core tag r) rhs := (candW2CompPolMix arena).typed _ _ _ hRule
    let g2 := contract sig g1 fid cId (.manager .pos m) (.core tag r) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf h := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfh ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2CompPolMixCell) => n.1 != fid && n.1 != cId) ++
            [(fid', Cell.core tag r')]).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)).Perm h.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != fid && n.1 != cId) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != fid && n.1 != cId)) = _
          simp [hResFilt2]
        rw [hF1, List.map_append]
        simpa [swapId_self_right] using rename_residents_swap_perm hNdN hMem hFresh hLtFid
      · intro u v
        rw [ContractWirePath.hasWire_iff wf1 hAct hVal u v]
        let ws := ContractWirePath.staged sig g1 fid cId (.manager .pos m) rhs
        let proj : Joint → Endpoint
          | .outer e => renameEndpoint f.name e
          | .socket s => .port cId s
        have hOldMap : ∀ e ∈ ends g.wires,
            ContractWire.oldEnd fid cId 1 (replacePort0 cId fid e) =
              some (match e with
                    | .port n s => if n = cId then .socket s else .outer e
                    | .pin p => .outer (.pin p)) := by
          intro e he
          cases e with
          | pin p => rfl
          | port n s =>
            have hlt := wire_end_lt_nextId wf he rfl
            have hneF : n ≠ fid := by omega
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd]
              · simp [replacePort0, beq_false_of_ne hnc, ContractWire.oldEnd, hnc, hneF]
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd, hNeFC.symm, Nat.add_comm]
              · simp [replacePort0, ContractWire.oldEnd, hnc, hneF]
        have hProjOld : ∀ e ∈ ends g.wires, ∀ j,
            ContractWire.oldEnd fid cId 1 (replacePort0 cId fid e) = some j → proj j = e := by
          intro e he j hj
          rw [hOldMap e he] at hj; cases hj
          cases e with
          | pin p => rfl
          | port n s =>
            by_cases hnc : n = cId
            · subst hnc; simp [proj]
            · simp only [hnc, ↓reduceIte, proj]
              exact hRenG he (fun _ h => by cases h; exact hnc rfl)
        constructor
        · rintro ⟨hne, w⟩
          have hEdge : ∀ x y, (x, y) ∈ ws → proj x = proj y ∨ h.HasWire (proj x) (proj y) := by
            intro x y hm
            rcases List.mem_append.mp hm with hFr | hPa
            · obtain ⟨⟨a, b⟩, hab, hboth⟩ := List.mem_filterMap.mp hFr
              rcases List.mem_cons.mp hab with h0 | hMap
              · cases h0
                simp [ContractWire.both, ContractWire.oldEnd] at hboth
              · obtain ⟨⟨a₀, b₀⟩, hab₀, hEq⟩ := List.mem_map.mp hMap
                cases hEq
                have haEnd : a₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, List.mem_cons_self⟩
                have hbEnd : b₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, .tail _ List.mem_cons_self⟩
                change ContractWire.both (ContractWire.oldEnd fid cId 1) (replacePort0 cId fid a₀, replacePort0 cId fid b₀) = some (x, y) at hboth
                cases h1 : ContractWire.oldEnd fid cId 1 (replacePort0 cId fid a₀) with
                | none => simp [ContractWire.both, h1] at hboth
                | some x' =>
                  cases h2 : ContractWire.oldEnd fid cId 1 (replacePort0 cId fid b₀) with
                  | none => simp [ContractWire.both, h1, h2] at hboth
                  | some y' =>
                    simp [ContractWire.both, h1, h2] at hboth
                    rcases hboth with ⟨rfl, rfl⟩
                    rw [hProjOld a₀ haEnd x' h1, hProjOld b₀ hbEnd y' h2]
                    exact .inr (.inl hab₀)
            · obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp hPa
              cases hEq
              rcases List.mem_cons.mp hab with h0 | hAux
              · cases h0
                simp [ContractWire.newEnd, proj, renameEndpoint, f, swapId_self_right, fid']
              · obtain ⟨j, _, hEqj⟩ := List.mem_map.mp hAux
                cases hEqj
                simp [ContractWire.newEnd, proj, renameEndpoint, f, swapId_self_right, fid']
          rcases walk_to_eq_or_hasWire hNdEh ws proj hEdge w with hEq | hW
          · exfalso
            have hInj : renameEndpoint f.name u = renameEndpoint f.name v → u = v := fun eq => by
              have := congrArg (renameEndpoint f.undo) eq
              cases u <;> cases v <;> simp [renameEndpoint, f, swapId_invol] at this ⊢ <;> exact this
            exact hne (hInj hEq)
          · exact hW
        · intro hW
          have hNe : u ≠ v := fun hEq =>
            ContractWirePath.no_loop hNdEh (hEq ▸ hW)
          refine ⟨hNe, ?_⟩
          have hWalkEnd : ∀ e ∈ ends g.wires, ∀ j,
              ContractWire.oldEnd fid cId 1 (replacePort0 cId fid e) = some j →
              Walk ws (.outer (renameEndpoint f.undo e)) j := by
            intro e he j hj
            rw [hOldMap e he] at hj; cases hj
            cases e with
            | pin p => exact .refl _
            | port n s =>
              by_cases hnc : n = cId
              · subst hnc
                simp only [↓reduceIte, renameEndpoint, f, swapId_self_left]
                cases s with
                | zero =>
                  refine .edge (List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 0, .pin 0), List.mem_cons_self, ?_⟩))
                  simp [ContractWire.newEnd, fid']
                | succ s =>
                  have hslt : s < k := aux_slot_lt_of_wf wf hMem he
                  refine .edge (List.mem_append_right _ (List.mem_map.mpr
                    ⟨(.port 0 (1 + s), .pin (1 + s)), .tail _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hslt, rfl⟩), ?_⟩))
                  simp [ContractWire.newEnd, fid', Nat.add_comm]
              · simp only [hnc, ↓reduceIte]
                have hlt := wire_end_lt_nextId wf he rfl
                have hneF : n ≠ fid' := by omega
                simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
          let a₀ := renameEndpoint f.name u
          let b₀ := renameEndpoint f.name v
          have ha₀End : a₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) hW
          have hb₀End : b₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) (hW.elim .inr .inl)
          have hUndoA : renameEndpoint f.undo a₀ = u := by cases u <;> simp [a₀, renameEndpoint, f, swapId_invol]
          have hUndoB : renameEndpoint f.undo b₀ = v := by cases v <;> simp [b₀, renameEndpoint, f, swapId_invol]
          obtain ⟨ja, hja⟩ : ∃ ja, ContractWire.oldEnd fid cId 1 (replacePort0 cId fid a₀) = some ja :=
            ⟨_, hOldMap a₀ ha₀End⟩
          obtain ⟨jb, hjb⟩ : ∃ jb, ContractWire.oldEnd fid cId 1 (replacePort0 cId fid b₀) = some jb :=
            ⟨_, hOldMap b₀ hb₀End⟩
          have hWa := hUndoA ▸ hWalkEnd a₀ ha₀End ja hja
          have hWb := hUndoB ▸ hWalkEnd b₀ hb₀End jb hjb
          have hMid : Walk ws ja jb := by
            rcases hW with hab | hba
            · refine .edge (List.mem_append_left _ (List.mem_filterMap.mpr
                ⟨(replacePort0 cId fid a₀, replacePort0 cId fid b₀),
                 .tail _ (List.mem_map.mpr ⟨(a₀, b₀), hab, rfl⟩), ?_⟩))
              change ContractWire.both (ContractWire.oldEnd fid cId 1) _ = some (ja, jb)
              simp [ContractWire.both, hja, hjb]
            · refine (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr
                ⟨(replacePort0 cId fid b₀, replacePort0 cId fid a₀),
                 .tail _ (List.mem_map.mpr ⟨(b₀, a₀), hba, rfl⟩), ?_⟩))).symm
              change ContractWire.both (ContractWire.oldEnd fid cId 1) _ = some (jb, ja)
              simp [ContractWire.both, hja, hjb]
          exact (hWa.trans hMid).trans hWb.symm
    change Fire (candW2CompPolMix arena).toMachine (graphOf g1) ⟨none, 0⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.neg.flip m := by simp [g1, hp]
    rw [hG1] at hFire
    exact hFire

/-- First silent step (`S4`/`S5`) of a two-token `afE` core-facing BipolarAF manager onto a
    non-erasure core cell `cId`, absorbing the left token and spawning a live core-facing `afR`! -/
private theorem drain_one_coreFacingMgr_afE_step {g : Net CandW2CompPolMixCell}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (hFresh : g.nextId ≤ fid)
    (ap ag : Bool) (aop : PolMixOp) (ah : Nat) (bp bg : Bool) (bop : PolMixOp) (bh : Nat) :
    Fire (candW2CompPolMix arena).toMachine
      (graphOf (insertCoreMgrWithId g cId fid tag.principal.flip (.afE ap ag aop ah bp bg bop bh)))
      ⟨none, 1⟩
      (graphOf (insertCoreMgrWithId (updateCoreRecord g cId ((absorbStep arena) (.afE ap ag aop ah bp bg bop bh) r))
        cId ((insertCoreMgrWithId g cId fid tag.principal.flip (.afE ap ag aop ah bp bg bop bh)).nextId + 1)
        tag.principal.flip (.afR bp bg bop bh))) := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let m := CandW2CompPolMixMgr.afE ap ag aop ah bp bg bop bh
  let mR := CandW2CompPolMixMgr.afR bp bg bop bh
  let g1 := insertCoreMgrWithId g cId fid tag.principal.flip m
  have wf1 : g1.WellFormed sig [.neg] := insertCoreMgrWithId_wellFormed wf hMem hFresh m
  have hNdN : (g.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed wf
  have hcLt : cId < g.nextId := g.lt_nextId_of_mem hMem
  have hNeFC : fid ≠ cId := by omega
  have hNext1 : g1.nextId = fid + 1 := by
    change max (fid + 1) g.nextId = fid + 1; omega
  let fid' := g1.nextId
  let fid2 := fid' + 1
  have hLtFid : fid < fid' := by dsimp only [fid']; omega
  let r' := (absorbStep arena) m r
  let gUpd := updateCoreRecord g cId r'
  have wfUpd : gUpd.WellFormed sig [.neg] := updateCoreRecord_wellFormed wf cId r'
  have hMemUpd : (cId, .core tag r') ∈ gUpd.nodes := updateCoreRecord_mem_self hMem
  have hFresh2 : gUpd.nextId ≤ fid2 := by
    rw [updateCoreRecord_nextId]; dsimp only [fid2, fid']; omega
  let gMid := insertCoreMgrWithId gUpd cId fid2 tag.principal.flip mR
  have wfMid : gMid.WellFormed sig [.neg] := insertCoreMgrWithId_wellFormed wfUpd hMemUpd hFresh2 mR
  have hNdEMid : (ends gMid.wires).Nodup := ContractWirePath.ends_unique wfMid
  let f : RepresentativeFire.Names := ⟨swapId cId fid', swapId cId fid', swapId_invol cId fid', swapId_invol cId fid'⟩
  have hSwapFid2 : swapId cId fid' fid2 = fid2 := swapId_ne (by dsimp only [fid2, fid']; omega) (by dsimp only [fid2]; omega)
  have hRenG : ∀ {e}, e ∈ ends g.wires → (∀ s, e ≠ .port cId s) → renameEndpoint f.name e = e := by
    intro e he hnc
    cases e with
    | pin _ => rfl
    | port n s =>
      have hlt : n < g.nextId := wire_end_lt_nextId wf he rfl
      have hneC : n ≠ cId := fun h => hnc s (by subst h; rfl)
      have hneF : n ≠ fid' := by omega
      simp [renameEndpoint, f, swapId_ne hneC hneF]
  have hResFilt : g.nodes.filter (fun n => n.1 != cId && n.1 != fid) = g.nodes.filter (fun n => n.1 != cId) := by
    refine List.filter_congr fun p hnc => ?_
    rcases p with ⟨n, c⟩
    have hlt := g.lt_nextId_of_mem hnc
    have hne : n ≠ fid := by omega
    simp [hne]
  have hResFilt2 : g.nodes.filter (fun n => n.1 != fid && n.1 != cId) = g.nodes.filter (fun n => n.1 != cId) := by
    refine List.filter_congr fun p hnc => ?_
    rcases p with ⟨n, c⟩
    have hlt := g.lt_nextId_of_mem hnc
    have hne : n ≠ fid := by omega
    simp [hne]
  cases hp : tag.principal with
  | pos =>
    have hAct : ActiveAt sig g1 cId fid (.core tag r) (.manager .neg m) := by
      refine ⟨hNeFC.symm, .tail _ hMem, ?_, ?_, rfl, .inr List.mem_cons_self⟩
      · simp [g1, insertCoreMgrWithId, hp, Polarity.flip]
      · simp [sig, cellSignature, hp]
    let k := tag.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    let rhs : Net CandW2CompPolMixCell :=
      ⟨[(0, .core tag r'), (1, .manager .neg mR)],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin k) :: auxWires⟩
    have hRule : (candW2CompPolMix arena).rule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩ := by
      change (candW2CompPolMixRule arena) (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩
      have hneE : (tag == .eraPos) = false := beq_false_of_ne hNotEra.1
      simp [candW2CompPolMixRule, hp, hneE, m, mR, rhs, auxWires, k, r']
    have hFire := Fire.fire (B := (candW2CompPolMix arena).toMachine) hAct hRule
    have hMC : managerCount rhs = 1 := rfl
    have hVal : ValidRHS sig (.core tag r) (.manager .neg m) rhs := (candW2CompPolMix arena).typed _ _ _ hRule
    let g2 := contract sig g1 cId fid (.core tag r) (.manager .neg m) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf gMid := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfMid ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2CompPolMixCell) => n.1 != cId && n.1 != fid) ++
            [(fid', Cell.core tag r'), (fid2, Cell.manager .neg mR)]).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)).Perm gMid.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != cId && n.1 != fid) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != cId && n.1 != fid)) = _
          simp [hResFilt]
        rw [hF1, List.map_append]
        have hP := rename_residents_swap_perm hNdN hMem hFresh hLtFid (r' := r')
        have hPair : (([(fid', Cell.core tag r'), (fid2, Cell.manager .neg mR)] : List (Nat × CandW2CompPolMixCell)).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) =
            [(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)] := by
          simp [swapId_self_right, hSwapFid2]
        rw [hPair]
        have hPerm1 : (((g.nodes.filter fun (p : Nat × CandW2CompPolMixCell) => p.1 != cId).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) ++
            [(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)]).Perm
            ((fid2, Cell.manager .neg mR) ::
              (((g.nodes.filter fun (p : Nat × CandW2CompPolMixCell) => p.1 != cId).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) ++
               [(cId, Cell.core tag r')])) := by
          rw [show ([(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)] : List (Nat × CandW2CompPolMixCell)) = [(cId, Cell.core tag r')] ++ [(fid2, Cell.manager .neg mR)] from rfl,
              ← List.append_assoc]
          exact List.perm_append_singleton _ _
        have hMidNodes : gMid.nodes = (fid2, .manager .neg mR) :: gUpd.nodes := by
          simp [gMid, insertCoreMgrWithId, hp, Polarity.flip]
        rw [hMidNodes]
        exact hPerm1.trans (hP.cons _)
      · intro u v
        rw [ContractWirePath.hasWire_iff wf1 hAct hVal u v]
        let ws := ContractWirePath.staged sig g1 cId fid (.core tag r) rhs
        let proj : Joint → Endpoint
          | .outer e => renameEndpoint f.name e
          | .socket s => if s = k then .port fid2 1 else .port cId (1 + s)
        have hOldMap : ∀ e ∈ ends g.wires,
            ContractWire.oldEnd cId fid k (replacePort0 cId fid e) =
              some (match e with
                    | .port n 0 => if n = cId then .socket k else .outer e
                    | .port n (s + 1) => if n = cId then .socket s else .outer e
                    | .pin p => .outer (.pin p)) := by
          intro e he
          cases e with
          | pin p => rfl
          | port n s =>
            have hlt := wire_end_lt_nextId wf he rfl
            have hneF : n ≠ fid := by omega
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd, hNeFC]
              · simp [replacePort0, beq_false_of_ne hnc, ContractWire.oldEnd, hnc, hneF]
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd]
              · simp [replacePort0, ContractWire.oldEnd, hnc, hneF]
        have hProjOld : ∀ e ∈ ends g.wires, ∀ j,
            ContractWire.oldEnd cId fid k (replacePort0 cId fid e) = some j →
            proj j = replacePort0 cId fid2 e := by
          intro e he j hj
          rw [hOldMap e he] at hj; cases hj
          cases e with
          | pin p => rfl
          | port n s =>
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [proj, replacePort0]
              · simp only [hnc, ↓reduceIte, proj, replacePort0, beq_false_of_ne hnc]
                exact hRenG he (fun _ h => by cases h; exact hnc rfl)
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc
                have hslt : s < k := aux_slot_lt_of_wf wf hMem he
                have hneK : s ≠ k := by omega
                simp [proj, replacePort0, hneK, Nat.add_comm]
              · simp only [hnc, ↓reduceIte, proj, replacePort0]
                exact hRenG he (fun _ h => by cases h; exact hnc rfl)
        constructor
        · rintro ⟨hne, w⟩
          have hEdge : ∀ x y, (x, y) ∈ ws → proj x = proj y ∨ gMid.HasWire (proj x) (proj y) := by
            intro x y hm
            rcases List.mem_append.mp hm with hFr | hPa
            · obtain ⟨⟨a, b⟩, hab, hboth⟩ := List.mem_filterMap.mp hFr
              rcases List.mem_cons.mp hab with h0 | hMap
              · cases h0; simp [ContractWire.both, ContractWire.oldEnd] at hboth
              · obtain ⟨⟨a₀, b₀⟩, hab₀, hEq⟩ := List.mem_map.mp hMap
                cases hEq
                have haEnd : a₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, List.mem_cons_self⟩
                have hbEnd : b₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, .tail _ List.mem_cons_self⟩
                change ContractWire.both (ContractWire.oldEnd cId fid k) (replacePort0 cId fid a₀, replacePort0 cId fid b₀) = some (x, y) at hboth
                cases h1 : ContractWire.oldEnd cId fid k (replacePort0 cId fid a₀) with
                | none => simp [ContractWire.both, h1] at hboth
                | some x' =>
                  cases h2 : ContractWire.oldEnd cId fid k (replacePort0 cId fid b₀) with
                  | none => simp [ContractWire.both, h1, h2] at hboth
                  | some y' =>
                    simp [ContractWire.both, h1, h2] at hboth
                    rcases hboth with ⟨rfl, rfl⟩
                    rw [hProjOld a₀ haEnd x' h1, hProjOld b₀ hbEnd y' h2]
                    exact .inr ((insertCoreMgrWithId_hasWire_iff gUpd cId fid2 tag.principal.flip mR _ _).mpr
                      (.inr (.inr ⟨a₀, b₀, .inl hab₀, rfl, rfl⟩)))
            · obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp hPa
              cases hEq
              rcases List.mem_cons.mp hab with h0 | h1
              · cases h0
                right
                have hAdd0 : g1.nextId + 0 = fid' := Nat.add_zero fid'
                have hAdd1 : g1.nextId + 1 = fid2 := rfl
                simp only [ContractWire.newEnd, proj, renameEndpoint, f, hAdd0, hAdd1, swapId_self_right, hSwapFid2]
                exact (insertCoreMgrWithId_hasWire_iff gUpd cId fid2 tag.principal.flip mR _ _).mpr (.inl ⟨rfl, rfl⟩)
              · rcases List.mem_cons.mp h1 with h2 | hAux
                · cases h2
                  left
                  have hAdd1 : g1.nextId + 1 = fid2 := rfl
                  simp [ContractWire.newEnd, proj, renameEndpoint, f, hAdd1, hSwapFid2]
                · obtain ⟨j, hj, hEqj⟩ := List.mem_map.mp hAux
                  cases hEqj
                  have hjlt : j < k := List.mem_range.mp hj
                  have hjne : j ≠ k := by omega
                  left
                  simp [ContractWire.newEnd, proj, renameEndpoint, f, swapId_self_right, hjne, fid']
          rcases walk_to_eq_or_hasWire hNdEMid ws proj hEdge w with hEq | hW
          · exfalso
            have hInj : renameEndpoint f.name u = renameEndpoint f.name v → u = v := fun eq => by
              have := congrArg (renameEndpoint f.undo) eq
              cases u <;> cases v <;> simp [renameEndpoint, f, swapId_invol] at this ⊢ <;> exact this
            exact hne (hInj hEq)
          · exact hW
        · intro hW
          have hNe : u ≠ v := fun hEq => ContractWirePath.no_loop hNdEMid (hEq ▸ hW)
          refine ⟨hNe, ?_⟩
          have hW' := (insertCoreMgrWithId_hasWire_iff gUpd cId fid2 tag.principal.flip mR _ _).mp hW
          rcases hW' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨a₀, b₀, hab₀, hu, hv⟩
          · have hu' : u = .port fid2 0 := by
              have := congrArg (renameEndpoint f.undo) hu
              cases u <;> simp [renameEndpoint, f, swapId_invol, hSwapFid2] at this ⊢ <;> exact this
            have hv' : v = .port fid' 0 := by
              have := congrArg (renameEndpoint f.undo) hv
              cases v <;> simp [renameEndpoint, f, swapId_invol, swapId_self_left] at this ⊢ <;> exact this
            subst hu'; subst hv'
            refine .edge (List.mem_append_right _ (List.mem_map.mpr
              ⟨(.port 1 0, .port 0 0), List.mem_cons_self, ?_⟩))
            simp [ContractWire.newEnd, fid2, fid']
          · have hu' : u = .port fid' 0 := by
              have := congrArg (renameEndpoint f.undo) hu
              cases u <;> simp [renameEndpoint, f, swapId_invol, swapId_self_left] at this ⊢ <;> exact this
            have hv' : v = .port fid2 0 := by
              have := congrArg (renameEndpoint f.undo) hv
              cases v <;> simp [renameEndpoint, f, swapId_invol, hSwapFid2] at this ⊢ <;> exact this
            subst hu'; subst hv'
            refine (Walk.edge (List.mem_append_right _ (List.mem_map.mpr
              ⟨(Endpoint.port 1 0, Endpoint.port 0 0), List.mem_cons_self, ?_⟩))).symm
            simp [ContractWire.newEnd, fid2, fid']
          · have ha₀End : a₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) hab₀
            have hb₀End : b₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) (hab₀.elim .inr .inl)
            have hWalkEnd : ∀ e ∈ ends g.wires, ∀ j,
                ContractWire.oldEnd cId fid k (replacePort0 cId fid e) = some j →
                Walk ws (.outer (renameEndpoint f.undo (replacePort0 cId fid2 e))) j := by
              intro e he j hj
              rw [hOldMap e he] at hj; cases hj
              cases e with
              | pin p => exact .refl _
              | port n s =>
                cases s with
                | zero =>
                  by_cases hnc : n = cId
                  · subst hnc
                    simp only [↓reduceIte, replacePort0, beq_self_eq_true, renameEndpoint, f, hSwapFid2]
                    refine .edge (List.mem_append_right _ (List.mem_map.mpr
                      ⟨(.port 1 1, .pin k), .tail _ List.mem_cons_self, ?_⟩))
                    simp [ContractWire.newEnd, fid2, fid']
                  · simp only [hnc, ↓reduceIte, replacePort0, beq_false_of_ne hnc]
                    have hlt := wire_end_lt_nextId wf he rfl
                    have hneF : n ≠ fid' := by omega
                    simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
                | succ s =>
                  by_cases hnc : n = cId
                  · subst hnc
                    have hslt : s < k := aux_slot_lt_of_wf wf hMem he
                    simp only [↓reduceIte, replacePort0, renameEndpoint, f, swapId_self_left]
                    refine .edge (List.mem_append_right _ (List.mem_map.mpr
                      ⟨(.port 0 (1 + s), .pin s), .tail _ (.tail _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hslt, rfl⟩)), ?_⟩))
                    simp [ContractWire.newEnd, fid', Nat.add_comm]
                  · simp only [hnc, ↓reduceIte, replacePort0]
                    have hlt := wire_end_lt_nextId wf he rfl
                    have hneF : n ≠ fid' := by omega
                    simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
            have hUndoA : renameEndpoint f.undo (replacePort0 cId fid2 a₀) = u := by
              rw [← hu]; cases u <;> simp [renameEndpoint, f, swapId_invol]
            have hUndoB : renameEndpoint f.undo (replacePort0 cId fid2 b₀) = v := by
              rw [← hv]; cases v <;> simp [renameEndpoint, f, swapId_invol]
            obtain ⟨ja, hja⟩ : ∃ ja, ContractWire.oldEnd cId fid k (replacePort0 cId fid a₀) = some ja :=
              ⟨_, hOldMap a₀ ha₀End⟩
            obtain ⟨jb, hjb⟩ : ∃ jb, ContractWire.oldEnd cId fid k (replacePort0 cId fid b₀) = some jb :=
              ⟨_, hOldMap b₀ hb₀End⟩
            have hWa := hUndoA ▸ hWalkEnd a₀ ha₀End ja hja
            have hWb := hUndoB ▸ hWalkEnd b₀ hb₀End jb hjb
            have hMid : Walk ws ja jb := by
              rcases hab₀ with hab | hba
              · refine .edge (List.mem_append_left _ (List.mem_filterMap.mpr
                  ⟨(replacePort0 cId fid a₀, replacePort0 cId fid b₀),
                   .tail _ (List.mem_map.mpr ⟨(a₀, b₀), hab, rfl⟩), ?_⟩))
                change ContractWire.both (ContractWire.oldEnd cId fid k) _ = some (ja, jb)
                simp [ContractWire.both, hja, hjb]
              · refine (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr
                  ⟨(replacePort0 cId fid b₀, replacePort0 cId fid a₀),
                   .tail _ (List.mem_map.mpr ⟨(b₀, a₀), hba, rfl⟩), ?_⟩))).symm
                change ContractWire.both (ContractWire.oldEnd cId fid k) _ = some (jb, ja)
                simp [ContractWire.both, hja, hjb]
            exact (hWa.trans hMid).trans hWb.symm
    change Fire (candW2CompPolMix arena).toMachine (graphOf g1) ⟨none, 1⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.pos.flip m := by simp [g1, hp]
    have hGM : gMid = insertCoreMgrWithId gUpd cId ((insertCoreMgrWithId g cId fid Polarity.pos.flip m).nextId + 1) Polarity.pos.flip mR := by
      simp [gMid, fid2, fid', g1, hp]
    rw [hG1, hGM] at hFire
    exact hFire
  | neg =>
    have hAct : ActiveAt sig g1 fid cId (.manager .pos m) (.core tag r) := by
      refine ⟨hNeFC, ?_, .tail _ hMem, rfl, ?_, .inl List.mem_cons_self⟩
      · simp [g1, insertCoreMgrWithId, hp, Polarity.flip]
      · simp [sig, cellSignature, hp]
    let k := tag.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandW2CompPolMixCell :=
      ⟨[(0, .core tag r'), (1, .manager .pos mR)],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin 0) :: auxWires⟩
    have hRule : (candW2CompPolMix arena).rule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩ := by
      change (candW2CompPolMixRule arena) (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩
      have hneE : (tag == .eraNeg) = false := beq_false_of_ne hNotEra.2
      simp [candW2CompPolMixRule, hp, hneE, m, mR, rhs, auxWires, k, r']
    have hFire := Fire.fire (B := (candW2CompPolMix arena).toMachine) hAct hRule
    have hMC : managerCount rhs = 1 := rfl
    have hVal : ValidRHS sig (.manager .pos m) (.core tag r) rhs := (candW2CompPolMix arena).typed _ _ _ hRule
    let g2 := contract sig g1 fid cId (.manager .pos m) (.core tag r) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf gMid := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfMid ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2CompPolMixCell) => n.1 != fid && n.1 != cId) ++
            [(fid', Cell.core tag r'), (fid2, Cell.manager .pos mR)]).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)).Perm gMid.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != fid && n.1 != cId) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != fid && n.1 != cId)) = _
          simp [hResFilt2]
        rw [hF1, List.map_append]
        have hP := rename_residents_swap_perm hNdN hMem hFresh hLtFid (r' := r')
        have hPair : (([(fid', Cell.core tag r'), (fid2, Cell.manager .pos mR)] : List (Nat × CandW2CompPolMixCell)).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) =
            [(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)] := by
          simp [swapId_self_right, hSwapFid2]
        rw [hPair]
        have hPerm1 : (((g.nodes.filter fun (p : Nat × CandW2CompPolMixCell) => p.1 != cId).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) ++
            [(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)]).Perm
            ((fid2, Cell.manager .pos mR) ::
              (((g.nodes.filter fun (p : Nat × CandW2CompPolMixCell) => p.1 != cId).map fun (p : Nat × CandW2CompPolMixCell) => (swapId cId fid' p.1, p.2)) ++
               [(cId, Cell.core tag r')])) := by
          rw [show ([(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)] : List (Nat × CandW2CompPolMixCell)) = [(cId, Cell.core tag r')] ++ [(fid2, Cell.manager .pos mR)] from rfl,
              ← List.append_assoc]
          exact List.perm_append_singleton _ _
        have hMidNodes : gMid.nodes = (fid2, .manager .pos mR) :: gUpd.nodes := by
          simp [gMid, insertCoreMgrWithId, hp, Polarity.flip]
        rw [hMidNodes]
        exact hPerm1.trans (hP.cons _)
      · intro u v
        rw [ContractWirePath.hasWire_iff wf1 hAct hVal u v]
        let ws := ContractWirePath.staged sig g1 fid cId (.manager .pos m) rhs
        let proj : Joint → Endpoint
          | .outer e => renameEndpoint f.name e
          | .socket 0 => .port fid2 1
          | .socket (s + 1) => .port cId (s + 1)
        have hOldMap : ∀ e ∈ ends g.wires,
            ContractWire.oldEnd fid cId 1 (replacePort0 cId fid e) =
              some (match e with
                    | .port n s => if n = cId then .socket s else .outer e
                    | .pin p => .outer (.pin p)) := by
          intro e he
          cases e with
          | pin p => rfl
          | port n s =>
            have hlt := wire_end_lt_nextId wf he rfl
            have hneF : n ≠ fid := by omega
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd]
              · simp [replacePort0, beq_false_of_ne hnc, ContractWire.oldEnd, hnc, hneF]
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc; simp [replacePort0, ContractWire.oldEnd, hNeFC.symm, Nat.add_comm]
              · simp [replacePort0, ContractWire.oldEnd, hnc, hneF]
        have hProjOld : ∀ e ∈ ends g.wires, ∀ j,
            ContractWire.oldEnd fid cId 1 (replacePort0 cId fid e) = some j →
            proj j = replacePort0 cId fid2 e := by
          intro e he j hj
          rw [hOldMap e he] at hj; cases hj
          cases e with
          | pin p => rfl
          | port n s =>
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [proj, replacePort0]
              · simp only [hnc, ↓reduceIte, proj, replacePort0, beq_false_of_ne hnc]
                exact hRenG he (fun _ h => by cases h; exact hnc rfl)
            | succ s =>
              by_cases hnc : n = cId
              · subst hnc; simp [proj, replacePort0]
              · simp only [hnc, ↓reduceIte, proj, replacePort0]
                exact hRenG he (fun _ h => by cases h; exact hnc rfl)
        constructor
        · rintro ⟨hne, w⟩
          have hEdge : ∀ x y, (x, y) ∈ ws → proj x = proj y ∨ gMid.HasWire (proj x) (proj y) := by
            intro x y hm
            rcases List.mem_append.mp hm with hFr | hPa
            · obtain ⟨⟨a, b⟩, hab, hboth⟩ := List.mem_filterMap.mp hFr
              rcases List.mem_cons.mp hab with h0 | hMap
              · cases h0; simp [ContractWire.both, ContractWire.oldEnd] at hboth
              · obtain ⟨⟨a₀, b₀⟩, hab₀, hEq⟩ := List.mem_map.mp hMap
                cases hEq
                have haEnd : a₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, List.mem_cons_self⟩
                have hbEnd : b₀ ∈ ends g.wires := List.mem_flatMap.mpr ⟨(a₀, b₀), hab₀, .tail _ List.mem_cons_self⟩
                change ContractWire.both (ContractWire.oldEnd fid cId 1) (replacePort0 cId fid a₀, replacePort0 cId fid b₀) = some (x, y) at hboth
                cases h1 : ContractWire.oldEnd fid cId 1 (replacePort0 cId fid a₀) with
                | none => simp [ContractWire.both, h1] at hboth
                | some x' =>
                  cases h2 : ContractWire.oldEnd fid cId 1 (replacePort0 cId fid b₀) with
                  | none => simp [ContractWire.both, h1, h2] at hboth
                  | some y' =>
                    simp [ContractWire.both, h1, h2] at hboth
                    rcases hboth with ⟨rfl, rfl⟩
                    rw [hProjOld a₀ haEnd x' h1, hProjOld b₀ hbEnd y' h2]
                    exact .inr ((insertCoreMgrWithId_hasWire_iff gUpd cId fid2 tag.principal.flip mR _ _).mpr
                      (.inr (.inr ⟨a₀, b₀, .inl hab₀, rfl, rfl⟩)))
            · obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp hPa
              cases hEq
              rcases List.mem_cons.mp hab with h0 | h1
              · cases h0
                right
                have hAdd0 : g1.nextId + 0 = fid' := Nat.add_zero fid'
                have hAdd1 : g1.nextId + 1 = fid2 := rfl
                simp only [ContractWire.newEnd, proj, renameEndpoint, f, hAdd0, hAdd1, swapId_self_right, hSwapFid2]
                exact (insertCoreMgrWithId_hasWire_iff gUpd cId fid2 tag.principal.flip mR _ _).mpr (.inl ⟨rfl, rfl⟩)
              · rcases List.mem_cons.mp h1 with h2 | hAux
                · cases h2
                  left
                  have hAdd1 : g1.nextId + 1 = fid2 := rfl
                  simp [ContractWire.newEnd, proj, renameEndpoint, f, hAdd1, hSwapFid2]
                · obtain ⟨j, _, hEqj⟩ := List.mem_map.mp hAux
                  cases hEqj
                  left
                  simp [ContractWire.newEnd, proj, renameEndpoint, f, swapId_self_right, fid', Nat.add_comm]
          rcases walk_to_eq_or_hasWire hNdEMid ws proj hEdge w with hEq | hW
          · exfalso
            have hInj : renameEndpoint f.name u = renameEndpoint f.name v → u = v := fun eq => by
              have := congrArg (renameEndpoint f.undo) eq
              cases u <;> cases v <;> simp [renameEndpoint, f, swapId_invol] at this ⊢ <;> exact this
            exact hne (hInj hEq)
          · exact hW
        · intro hW
          have hNe : u ≠ v := fun hEq => ContractWirePath.no_loop hNdEMid (hEq ▸ hW)
          refine ⟨hNe, ?_⟩
          have hW' := (insertCoreMgrWithId_hasWire_iff gUpd cId fid2 tag.principal.flip mR _ _).mp hW
          rcases hW' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨a₀, b₀, hab₀, hu, hv⟩
          · have hu' : u = .port fid2 0 := by
              have := congrArg (renameEndpoint f.undo) hu
              cases u <;> simp [renameEndpoint, f, swapId_invol, hSwapFid2] at this ⊢ <;> exact this
            have hv' : v = .port fid' 0 := by
              have := congrArg (renameEndpoint f.undo) hv
              cases v <;> simp [renameEndpoint, f, swapId_invol, swapId_self_left] at this ⊢ <;> exact this
            subst hu'; subst hv'
            refine .edge (List.mem_append_right _ (List.mem_map.mpr
              ⟨(.port 1 0, .port 0 0), List.mem_cons_self, ?_⟩))
            simp [ContractWire.newEnd, fid2, fid']
          · have hu' : u = .port fid' 0 := by
              have := congrArg (renameEndpoint f.undo) hu
              cases u <;> simp [renameEndpoint, f, swapId_invol, swapId_self_left] at this ⊢ <;> exact this
            have hv' : v = .port fid2 0 := by
              have := congrArg (renameEndpoint f.undo) hv
              cases v <;> simp [renameEndpoint, f, swapId_invol, hSwapFid2] at this ⊢ <;> exact this
            subst hu'; subst hv'
            refine (Walk.edge (List.mem_append_right _ (List.mem_map.mpr
              ⟨(Endpoint.port 1 0, Endpoint.port 0 0), List.mem_cons_self, ?_⟩))).symm
            simp [ContractWire.newEnd, fid2, fid']
          · have ha₀End : a₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) hab₀
            have hb₀End : b₀ ∈ ends g.wires := FanNativeWires.end_of_wire (g := g) (hab₀.elim .inr .inl)
            have hWalkEnd : ∀ e ∈ ends g.wires, ∀ j,
                ContractWire.oldEnd fid cId 1 (replacePort0 cId fid e) = some j →
                Walk ws (.outer (renameEndpoint f.undo (replacePort0 cId fid2 e))) j := by
              intro e he j hj
              rw [hOldMap e he] at hj; cases hj
              cases e with
              | pin p => exact .refl _
              | port n s =>
                cases s with
                | zero =>
                  by_cases hnc : n = cId
                  · subst hnc
                    simp only [↓reduceIte, replacePort0, beq_self_eq_true, renameEndpoint, f, hSwapFid2]
                    refine .edge (List.mem_append_right _ (List.mem_map.mpr
                      ⟨(.port 1 1, .pin 0), .tail _ List.mem_cons_self, ?_⟩))
                    simp [ContractWire.newEnd, fid2, fid']
                  · simp only [hnc, ↓reduceIte, replacePort0, beq_false_of_ne hnc]
                    have hlt := wire_end_lt_nextId wf he rfl
                    have hneF : n ≠ fid' := by omega
                    simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
                | succ s =>
                  by_cases hnc : n = cId
                  · subst hnc
                    have hslt : s < k := aux_slot_lt_of_wf wf hMem he
                    simp only [↓reduceIte, replacePort0, renameEndpoint, f, swapId_self_left]
                    refine .edge (List.mem_append_right _ (List.mem_map.mpr
                      ⟨(.port 0 (1 + s), .pin (1 + s)), .tail _ (.tail _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hslt, rfl⟩)), ?_⟩))
                    simp [ContractWire.newEnd, fid', Nat.add_comm]
                  · simp only [hnc, ↓reduceIte, replacePort0]
                    have hlt := wire_end_lt_nextId wf he rfl
                    have hneF : n ≠ fid' := by omega
                    simp [renameEndpoint, f, swapId_ne hnc hneF, Walk.refl]
            have hUndoA : renameEndpoint f.undo (replacePort0 cId fid2 a₀) = u := by
              rw [← hu]; cases u <;> simp [renameEndpoint, f, swapId_invol]
            have hUndoB : renameEndpoint f.undo (replacePort0 cId fid2 b₀) = v := by
              rw [← hv]; cases v <;> simp [renameEndpoint, f, swapId_invol]
            obtain ⟨ja, hja⟩ : ∃ ja, ContractWire.oldEnd fid cId 1 (replacePort0 cId fid a₀) = some ja :=
              ⟨_, hOldMap a₀ ha₀End⟩
            obtain ⟨jb, hjb⟩ : ∃ jb, ContractWire.oldEnd fid cId 1 (replacePort0 cId fid b₀) = some jb :=
              ⟨_, hOldMap b₀ hb₀End⟩
            have hWa := hUndoA ▸ hWalkEnd a₀ ha₀End ja hja
            have hWb := hUndoB ▸ hWalkEnd b₀ hb₀End jb hjb
            have hMid : Walk ws ja jb := by
              rcases hab₀ with hab | hba
              · refine .edge (List.mem_append_left _ (List.mem_filterMap.mpr
                  ⟨(replacePort0 cId fid a₀, replacePort0 cId fid b₀),
                   .tail _ (List.mem_map.mpr ⟨(a₀, b₀), hab, rfl⟩), ?_⟩))
                change ContractWire.both (ContractWire.oldEnd fid cId 1) _ = some (ja, jb)
                simp [ContractWire.both, hja, hjb]
              · refine (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr
                  ⟨(replacePort0 cId fid b₀, replacePort0 cId fid a₀),
                   .tail _ (List.mem_map.mpr ⟨(b₀, a₀), hba, rfl⟩), ?_⟩))).symm
                change ContractWire.both (ContractWire.oldEnd fid cId 1) _ = some (jb, ja)
                simp [ContractWire.both, hja, hjb]
            exact (hWa.trans hMid).trans hWb.symm
    change Fire (candW2CompPolMix arena).toMachine (graphOf g1) ⟨none, 1⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.neg.flip m := by simp [g1, hp]
    have hGM : gMid = insertCoreMgrWithId gUpd cId ((insertCoreMgrWithId g cId fid Polarity.neg.flip m).nextId + 1) Polarity.neg.flip mR := by
      simp [gMid, fid2, fid', g1, hp]
    rw [hG1, hGM] at hFire
    exact hFire

/-- Complete live silent drain of ANY core-facing BipolarAF manager (`afL`/`afR`: 1 silent step;
    `afE`: 2 silent steps `S4`/`S5` then `S1`/`S2`!) onto core cell `cId`, producing exact
    post-absorption record `(absorbMgr arena) m r`. -/
theorem drain_one_coreFacingMgr {g : Net CandW2CompPolMixCell}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (hFresh : g.nextId ≤ fid) (m : CandW2CompPolMixMgr)
    (s1 : Live (candW2CompPolMix arena))
    (hs1 : s1.val = graphOf (insertCoreMgrWithId g cId fid tag.principal.flip m)) :
    ∃ (cs : List Charge) (s2 : Live (candW2CompPolMix arena)),
      Trace (LiveFire (candW2CompPolMix arena)) cs s1 s2 ∧
      cs.filterMap Charge.commit = [] ∧
      cs.length ≥ 1 ∧
      s2.val = graphOf (updateCoreRecord g cId ((absorbMgr arena) m r)) := by
  cases m with
  | afL p gr op h =>
    have hF := drain_one_coreFacingMgr_pure (arena := arena) wf hMem hFresh
      (m := .afL p gr op h) (fun _ _ _ _ _ _ _ _ he => by cases he)
    obtain ⟨s2, hEq2, hStep⟩ := live_admits (s := s1) (hs1.symm ▸ hF)
    exact ⟨[⟨none, 0⟩], s2, .cons hStep .nil, rfl, Nat.le_refl 1, hEq2⟩
  | afR p gr op h =>
    have hF := drain_one_coreFacingMgr_pure (arena := arena) wf hMem hFresh
      (m := .afR p gr op h) (fun _ _ _ _ _ _ _ _ he => by cases he)
    obtain ⟨s2, hEq2, hStep⟩ := live_admits (s := s1) (hs1.symm ▸ hF)
    exact ⟨[⟨none, 0⟩], s2, .cons hStep .nil, rfl, Nat.le_refl 1, hEq2⟩
  | afE ap ag aop ah bp bg bop bh =>
    have hF1 := drain_one_coreFacingMgr_afE_step (arena := arena) wf hMem hNotEra hFresh ap ag aop ah bp bg bop bh
    obtain ⟨sMid, hEqMid, hStep1⟩ := live_admits (s := s1) (hs1.symm ▸ hF1)
    let m := CandW2CompPolMixMgr.afE ap ag aop ah bp bg bop bh
    let g1 := insertCoreMgrWithId g cId fid tag.principal.flip m
    let r' := (absorbStep arena) m r
    let gUpd := updateCoreRecord g cId r'
    have wfUpd := updateCoreRecord_wellFormed wf cId r'
    have hMemUpd := updateCoreRecord_mem_self hMem (r' := r')
    have hFresh2 : gUpd.nextId ≤ g1.nextId + 1 := by
      rw [updateCoreRecord_nextId]
      have : g1.nextId = fid + 1 := by change max (fid + 1) g.nextId = fid + 1; omega
      omega
    have hF2 := drain_one_coreFacingMgr_pure (arena := arena) wfUpd hMemUpd hFresh2
      (m := .afR bp bg bop bh) (fun _ _ _ _ _ _ _ _ he => by cases he)
    have hUpd2 : updateCoreRecord gUpd cId ((absorbStep arena) (.afR bp bg bop bh) r') =
        updateCoreRecord g cId ((absorbMgr arena) m r) := by
      unfold gUpd updateCoreRecord
      simp only [List.map_map, Net.mk.injEq, and_true]
      refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
      dsimp only [Function.comp_apply]
      by_cases hnc : (n == cId) = true
      · simp only [hnc, ↓reduceIte]
        cases c with
        | core t _ =>
          simp only [hnc, ↓reduceIte]
          rfl
        | manager s mg => simp [hnc]
      · have hf : (n == cId) = false := by cases h' : (n == cId) <;> simp_all
        simp [hf]
    rw [hUpd2] at hF2
    obtain ⟨s2, hEq2, hStep2⟩ := live_admits (s := sMid) (hEqMid.symm ▸ hF2)
    exact ⟨[⟨none, 1⟩, ⟨none, 0⟩], s2, .cons hStep1 (.cons hStep2 .nil), rfl, by decide, hEq2⟩

/-- Wire-level commutation of `attachCoreMgr` out of `contract` into `insertCoreMgrWithId`. -/
private theorem contract_attachCoreMgr_hasWire {g rhs : Net CandW2CompPolMixCell}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])
    {i j : Nat} {a b : CandW2CompPolMixCell} (hAct : ActiveAt (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (m : CandW2CompPolMixMgr) (u v : Endpoint) :
    let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
    let rhs' := attachCoreMgr k tag.principal.flip m rhs
    let g0 := contract sig g i j a b rhs
    (contract sig g i j a b rhs').HasWire u v ↔
      (insertCoreMgrWithId g0 (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m).HasWire u v := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let rhs' := attachCoreMgr k tag.principal.flip m rhs
  let g0 := contract sig g i j a b rhs
  have wf0 : g0.WellFormed sig [.neg] := contract_wellFormed wf hAct hVal
  have hVal' : ValidRHS sig a b rhs' := by
    change (insertCoreMgrWithId rhs k rhs.nextId tag.principal.flip m).WellFormed sig (rhsBoundary sig a b)
    exact insertCoreMgrWithId_wellFormed hVal hMem (Nat.le_refl _) m
  have hFresh0 : g0.nextId ≤ g.nextId + rhs.nextId := by
    refine net_nextId_le fun ⟨n, c⟩ hn => ?_
    rcases List.mem_append.mp hn with hOld | hNew
    · have hlt := g.lt_nextId_of_mem (List.mem_filter.mp hOld).1; omega
    · obtain ⟨⟨q, _⟩, hq, hEq⟩ := List.mem_map.mp hNew
      cases hEq
      have hlt := rhs.lt_nextId_of_mem hq; omega
  have hGoal : (contract sig g i j a b rhs').HasWire u v ↔
      (insertCoreMgrWithId g0 (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m).HasWire u v := by
    rw [ContractWirePath.hasWire_iff wf hAct hVal' u v,
        insertCoreMgrWithId_hasWire_iff g0 (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m u v]
    let cId := g.nextId + k
    let fid := g.nextId + rhs.nextId
    let ws := ContractWirePath.staged sig g i j a rhs
    let ws' := ContractWirePath.staged sig g i j a rhs'
    let repJ : Joint → Joint
      | .socket s => .socket s
      | .outer e => .outer (replacePort0 cId fid e)
    let unrepJ : Joint → Joint
      | .socket s => .socket s
      | .outer (.port n 1) => if n = fid then .outer (.port cId 0) else .outer (.port n 1)
      | .outer e => .outer e
    have hRepFrame : ∀ link ∈ ContractInventory.frame g i j (sig.aux a).length,
        (repJ link.1, repJ link.2) = link := by
      intro ⟨x, y⟩ hxy
      obtain ⟨⟨p, q⟩, hpq, hboth⟩ := List.mem_filterMap.mp hxy
      have hNotC : ∀ z, z ∈ [p, q] → ∀ j', ContractWire.oldEnd i j (sig.aux a).length z = some j' → repJ j' = j' := by
        intro z hz j' hj'
        have hzEnd : z ∈ ends g.wires := List.mem_flatMap.mpr ⟨(p, q), hpq, hz⟩
        cases j' with
        | socket s => rfl
        | outer e =>
          have hEq : e = z := by
            cases z with
            | pin _ => simp [ContractWire.oldEnd] at hj'; exact hj'.symm
            | port n s =>
              simp only [ContractWire.oldEnd] at hj'
              split at hj'
              · cases s <;> simp at hj'
              · split at hj'
                · cases s <;> simp at hj'
                · cases hj'; rfl
          subst hEq
          cases e with
          | pin _ => rfl
          | port n s =>
            have hlt := wire_end_lt_nextId wf hzEnd rfl
            have hneC : n ≠ cId := by dsimp only [cId]; omega
            cases s <;> simp [repJ, replacePort0, hneC]
      cases h1 : ContractWire.oldEnd i j (sig.aux a).length p with
      | none => simp [ContractWire.both, h1] at hboth
      | some x' =>
        cases h2 : ContractWire.oldEnd i j (sig.aux a).length q with
        | none => simp [ContractWire.both, h1, h2] at hboth
        | some y' =>
          simp [ContractWire.both, h1, h2] at hboth
          rcases hboth with ⟨rfl, rfl⟩
          rw [hNotC p List.mem_cons_self x' h1, hNotC q (.tail _ List.mem_cons_self) y' h2]
    have hNewEndRep : ∀ e, ContractWire.newEnd g.nextId (replacePort0 k rhs.nextId e) =
        repJ (ContractWire.newEnd g.nextId e) := by
      intro e
      cases e with
      | pin p => rfl
      | port n s =>
        cases s with
        | zero =>
          by_cases hnk : n = k
          · subst hnk; simp [replacePort0, ContractWire.newEnd, repJ, cId, fid]
          · have hneC : g.nextId + n ≠ cId := by dsimp only [cId]; omega
            simp [replacePort0, beq_false_of_ne hnk, hneC, ContractWire.newEnd, repJ]
        | succ s => rfl
    have hWs'Perm : ws'.Perm ((.outer (.port fid 0), .outer (.port cId 0)) :: ws.map fun (x, y) => (repJ x, repJ y)) := by
      have hFrEq : (ContractInventory.frame g i j (sig.aux a).length).map (fun (x, y) => (repJ x, repJ y)) =
          ContractInventory.frame g i j (sig.aux a).length := list_map_eq_self hRepFrame
      have hPaEq : ContractInventory.patch g.nextId rhs' =
          (.outer (.port fid 0), .outer (.port cId 0)) ::
            (ContractInventory.patch g.nextId rhs).map (fun (x, y) => (repJ x, repJ y)) := by
        unfold ContractInventory.patch rhs' attachCoreMgr
        simp only [List.map_cons, List.map_map]
        change (Joint.outer (.port fid 0), Joint.outer (.port cId 0)) :: _ = _
        refine congrArg (List.cons _) ?_
        refine List.map_congr_left fun ⟨p, q⟩ _ => ?_
        dsimp only [Function.comp_apply]
        rw [hNewEndRep p, hNewEndRep q]
      change (ContractInventory.frame g i j (sig.aux a).length ++ ContractInventory.patch g.nextId rhs').Perm _
      rw [hPaEq]
      simp only [ws, ContractWirePath.staged, List.map_append, hFrEq]
      exact List.perm_middle
    have hWalkWs' : ∀ x y, Walk ws' x y ↔
        Walk ((.outer (.port fid 0), .outer (.port cId 0)) :: ws.map fun (a, b) => (repJ a, repJ b)) x y := by
      intro x y
      constructor <;> intro w
      · exact w.map id (fun _ _ m => .edge (hWs'Perm.subset m))
      · exact w.map id (fun _ _ m => .edge (hWs'Perm.symm.subset m))
    have hWsLt : ∀ x y, (x, y) ∈ ws →
        (∀ s, x ≠ .outer (.port fid s)) ∧ (∀ s, y ≠ .outer (.port fid s)) := by
      have hOne : ∀ z, (∃ w, (z, w) ∈ ws ∨ (w, z) ∈ ws) → ∀ s, z ≠ .outer (.port fid s) := by
        intro z ⟨w, hzw⟩ s hEq
        subst hEq
        have hIn : (∃ p q, (p, q) ∈ g.wires ∧ (ContractWire.oldEnd i j (sig.aux a).length p = some (.outer (.port fid s)) ∨
                                               ContractWire.oldEnd i j (sig.aux a).length q = some (.outer (.port fid s)))) ∨
                   (∃ p q, (p, q) ∈ rhs.wires ∧ (ContractWire.newEnd g.nextId p = .outer (.port fid s) ∨
                                                 ContractWire.newEnd g.nextId q = .outer (.port fid s))) := by
          have hMem : (.outer (.port fid s), w) ∈ ws ∨ (w, .outer (.port fid s)) ∈ ws := hzw
          rcases hMem with hm | hm
          · rcases List.mem_append.mp hm with hFr | hPa
            · obtain ⟨⟨p, q⟩, hpq, hb⟩ := List.mem_filterMap.mp hFr
              left; refine ⟨p, q, hpq, .inl ?_⟩
              cases h1 : ContractWire.oldEnd i j (sig.aux a).length p with
              | none => simp [ContractWire.both, h1] at hb
              | some x1 =>
                cases h2 : ContractWire.oldEnd i j (sig.aux a).length q with
                | none => simp [ContractWire.both, h1, h2] at hb
                | some x2 => simp [ContractWire.both, h1, h2] at hb; rw [hb.1]
            · obtain ⟨⟨p, q⟩, hpq, hb⟩ := List.mem_map.mp hPa
              right; exact ⟨p, q, hpq, .inl (congrArg Prod.fst hb)⟩
          · rcases List.mem_append.mp hm with hFr | hPa
            · obtain ⟨⟨p, q⟩, hpq, hb⟩ := List.mem_filterMap.mp hFr
              left; refine ⟨p, q, hpq, .inr ?_⟩
              cases h1 : ContractWire.oldEnd i j (sig.aux a).length p with
              | none => simp [ContractWire.both, h1] at hb
              | some x1 =>
                cases h2 : ContractWire.oldEnd i j (sig.aux a).length q with
                | none => simp [ContractWire.both, h1, h2] at hb
                | some x2 => simp [ContractWire.both, h1, h2] at hb; rw [hb.2]
            · obtain ⟨⟨p, q⟩, hpq, hb⟩ := List.mem_map.mp hPa
              right; exact ⟨p, q, hpq, .inr (congrArg Prod.snd hb)⟩
        rcases hIn with ⟨p, q, hpq, hOld⟩ | ⟨p, q, hpq, hNew⟩
        · have hCheck : ∀ e ∈ ends g.wires, ContractWire.oldEnd i j (sig.aux a).length e ≠ some (.outer (.port fid s)) := by
            intro e he hE
            cases e with
            | pin _ => simp [ContractWire.oldEnd] at hE
            | port n t =>
              have hlt := wire_end_lt_nextId wf he rfl
              simp only [ContractWire.oldEnd] at hE
              split at hE
              · cases t <;> simp at hE
              · split at hE
                · cases t <;> simp at hE
                · cases hE; dsimp only [fid] at hlt; omega
          rcases hOld with h1 | h2
          · exact hCheck p (List.mem_flatMap.mpr ⟨(p, q), hpq, List.mem_cons_self⟩) h1
          · exact hCheck q (List.mem_flatMap.mpr ⟨(p, q), hpq, .tail _ List.mem_cons_self⟩) h2
        · have hCheck : ∀ e ∈ ends rhs.wires, ContractWire.newEnd g.nextId e ≠ .outer (.port fid s) := by
            intro e he hE
            cases e with
            | pin _ => simp [ContractWire.newEnd] at hE
            | port n t =>
              have hlt := wire_end_lt_nextId hVal he rfl
              simp only [ContractWire.newEnd, Joint.outer.injEq, Endpoint.port.injEq] at hE
              dsimp only [fid] at hE; omega
          rcases hNew with h1 | h2
          · exact hCheck p (List.mem_flatMap.mpr ⟨(p, q), hpq, List.mem_cons_self⟩) h1
          · exact hCheck q (List.mem_flatMap.mpr ⟨(p, q), hpq, .tail _ List.mem_cons_self⟩) h2
      intro x y m
      exact ⟨hOne x ⟨y, .inl m⟩, hOne y ⟨x, .inr m⟩⟩
    have hAbsFid0 : ∀ x y, (x, y) ∈ ws.map (fun (a, b) => (repJ a, repJ b)) →
        x ≠ .outer (.port fid 0) ∧ y ≠ .outer (.port fid 0) := by
      intro x y m
      obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp m
      cases hEq
      have ⟨hA, hB⟩ := hWsLt a b hab
      have hOne : ∀ z, (∀ s, z ≠ .outer (.port fid s)) → repJ z ≠ .outer (.port fid 0) := by
        intro z hz hR
        cases z with
        | socket _ => cases hR
        | outer e =>
          cases e with
          | pin _ => cases hR
          | port n s =>
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [repJ, replacePort0] at hR
              · simp [repJ, replacePort0, hnc] at hR
                exact hz 0 (by rw [hR])
            | succ s => simp [repJ, replacePort0] at hR
      exact ⟨hOne a hA, hOne b hB⟩
    have hAbsC0 : ∀ x y, (x, y) ∈ ws.map (fun (a, b) => (repJ a, repJ b)) →
        x ≠ .outer (.port cId 0) ∧ y ≠ .outer (.port cId 0) := by
      intro x y m
      obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp m
      cases hEq
      have hOne : ∀ z, repJ z ≠ .outer (.port cId 0) := by
        intro z hR
        cases z with
        | socket _ => cases hR
        | outer e =>
          cases e with
          | pin _ => cases hR
          | port n s =>
            cases s with
            | zero =>
              by_cases hnc : n = cId
              · subst hnc; simp [repJ, replacePort0] at hR
              · simp [repJ, replacePort0, hnc] at hR
            | succ s => simp [repJ, replacePort0] at hR
      exact ⟨hOne a, hOne b⟩
    have hUnrepRep : ∀ z, (∀ s, z ≠ .outer (.port fid s)) → unrepJ (repJ z) = z := by
      intro z hz
      cases z with
      | socket _ => rfl
      | outer e =>
        cases e with
        | pin _ => rfl
        | port n s =>
          cases s with
          | zero =>
            by_cases hnc : n = cId
            · subst hnc; simp [repJ, replacePort0, unrepJ]
            · simp [repJ, replacePort0, hnc, unrepJ]
          | succ s =>
            cases s with
            | zero =>
              have hne : n ≠ fid := fun h => hz 1 (by subst h; rfl)
              simp [repJ, replacePort0, unrepJ, hne]
            | succ _ => rfl
    have hNeFC : fid ≠ cId := by
      have hlt := rhs.lt_nextId_of_mem hMem
      dsimp only [fid, cId]; omega
    constructor
    · rintro ⟨hne, w⟩
      rw [hWalkWs', walk_cons_isolated hAbsFid0 hAbsC0] at w
      rcases w with ⟨h1, h2⟩ | ⟨h1, h2⟩ | wMap
      · cases h1; cases h2; exact .inl ⟨rfl, rfl⟩
      · cases h1; cases h2; exact .inr (.inl ⟨rfl, rfl⟩)
      · right; right
        have huNotC0 : u ≠ .port cId 0 := fun h => by
          subst h; exact hne (Joint.outer.inj (walk_eq_of_absent hAbsC0 wMap))
        have huNotF0 : u ≠ .port fid 0 := fun h => by
          subst h; exact hne (Joint.outer.inj (walk_eq_of_absent hAbsFid0 wMap))
        have hvNotC0 : v ≠ .port cId 0 := fun h => by
          subst h; exact hne.symm (Joint.outer.inj (walk_eq_of_absent hAbsC0 wMap.symm))
        have hvNotF0 : v ≠ .port fid 0 := fun h => by
          subst h; exact hne.symm (Joint.outer.inj (walk_eq_of_absent hAbsFid0 wMap.symm))
        let u₀ : Endpoint := match u with | .port n 1 => if n = fid then Endpoint.port cId 0 else u | _ => u
        let v₀ : Endpoint := match v with | .port n 1 => if n = fid then Endpoint.port cId 0 else v | _ => v
        have huRep : u = replacePort0 cId fid u₀ := by
          cases u with
          | pin _ => rfl
          | port n s =>
            cases s with
            | zero =>
              have hnc : n ≠ cId := fun h => huNotC0 (by subst h; rfl)
              simp [u₀, replacePort0, hnc]
            | succ s =>
              cases s with
              | zero =>
                by_cases hnf : n = fid
                · subst hnf; simp [u₀, replacePort0]
                · simp [u₀, hnf, replacePort0]
              | succ _ => rfl
        have hvRep : v = replacePort0 cId fid v₀ := by
          cases v with
          | pin _ => rfl
          | port n s =>
            cases s with
            | zero =>
              have hnc : n ≠ cId := fun h => hvNotC0 (by subst h; rfl)
              simp [v₀, replacePort0, hnc]
            | succ s =>
              cases s with
              | zero =>
                by_cases hnf : n = fid
                · subst hnf; simp [v₀, replacePort0]
                · simp [v₀, hnf, replacePort0]
              | succ _ => rfl
        have hUnU : unrepJ (.outer u) = .outer u₀ := by
          cases u with
          | pin _ => rfl
          | port n s =>
            cases s with
            | zero => rfl
            | succ s =>
              cases s with
              | zero => by_cases hnf : n = fid <;> simp [unrepJ, u₀, hnf]
              | succ _ => rfl
        have hUnV : unrepJ (.outer v) = .outer v₀ := by
          cases v with
          | pin _ => rfl
          | port n s =>
            cases s with
            | zero => rfl
            | succ s =>
              cases s with
              | zero => by_cases hnf : n = fid <;> simp [unrepJ, v₀, hnf]
              | succ _ => rfl
        have wOrig : Walk ws (.outer u₀) (.outer v₀) := by
          rw [← hUnU, ← hUnV]
          refine wMap.map unrepJ fun x y m => ?_
          obtain ⟨⟨a, b⟩, hab, hEq⟩ := List.mem_map.mp m
          cases hEq
          have ⟨hA, hB⟩ := hWsLt a b hab
          rw [hUnrepRep a hA, hUnrepRep b hB]
          exact .edge hab
        have hNe0 : u₀ ≠ v₀ := fun h => hne (by rw [huRep, hvRep, h])
        exact ⟨u₀, v₀, (ContractWirePath.hasWire_iff wf hAct hVal u₀ v₀).mpr ⟨hNe0, wOrig⟩, huRep, hvRep⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u₀, v₀, hw0, rfl, rfl⟩)
      · refine ⟨fun h => hNeFC (Endpoint.port.inj h).1, ?_⟩
        rw [hWalkWs', walk_cons_isolated hAbsFid0 hAbsC0]; exact .inl ⟨rfl, rfl⟩
      · refine ⟨fun h => hNeFC (Endpoint.port.inj h).1.symm, ?_⟩
        rw [hWalkWs', walk_cons_isolated hAbsFid0 hAbsC0]; exact .inr (.inl ⟨rfl, rfl⟩)
      · obtain ⟨hne0, w0⟩ := (ContractWirePath.hasWire_iff wf hAct hVal u₀ v₀).mp hw0
        have huEnd : u₀ ∈ ends g0.wires := FanNativeWires.end_of_wire (g := g0) hw0
        have hvEnd : v₀ ∈ ends g0.wires := FanNativeWires.end_of_wire (g := g0) (hw0.elim .inr .inl)
        have hNe : replacePort0 cId fid u₀ ≠ replacePort0 cId fid v₀ := fun hEq =>
          hne0 (replacePort0_inj_of_fresh
            (fun h => by have := wire_end_lt_nextId wf0 huEnd h; omega)
            (fun h => by have := wire_end_lt_nextId wf0 hvEnd h; omega) hEq)
        refine ⟨hNe, ?_⟩
        rw [hWalkWs', walk_cons_isolated hAbsFid0 hAbsC0]
        right; right
        exact w0.map repJ fun x y m => .edge (List.mem_map.mpr ⟨(x, y), m, rfl⟩)
  exact hGoal

/-! ### 4.3 Commit + Full Multi-Layer Live BipolarAF Manager Drain (`candW2CompDecode_commit_drain`) -/

private theorem optAttachCoreMgr_valid {a b : CandW2CompPolMixCell} {rhs : Net CandW2CompPolMixCell}
    (hVal : ValidRHS (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (om : Option CandW2CompPolMixMgr) :
    ValidRHS (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) a b (optAttachCoreMgr k tag.principal.flip om rhs) := by
  cases om with
  | none => exact hVal
  | some m => exact insertCoreMgrWithId_wellFormed hVal hMem (Nat.le_refl _) m

/-- Update core cell records across a net by `upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord`,
    leaving all node IDs, tags, manager nodes, and wires completely unchanged. -/
def mapCoreRecords (g : Net CandW2CompPolMixCell)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord) : Net CandW2CompPolMixCell :=
  ⟨g.nodes.map fun (n, c) =>
    match c with
    | .core t r => (n, .core t (upd n t r))
    | .manager s m => (n, .manager s m), g.wires⟩

private theorem mapCoreRecords_stripPayload (g : Net CandW2CompPolMixCell)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord) :
    (mapCoreRecords g upd).mapLabels stripPayload = g.mapLabels stripPayload := by
  rcases g with ⟨ns, ws⟩
  unfold mapCoreRecords Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  cases c <;> rfl

private theorem mapCoreRecords_wellFormed {g : Net CandW2CompPolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord) :
    (mapCoreRecords g upd).WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) boundary := by
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary (mapCoreRecords g upd)
  have h2 := mapLabels_wellFormed_iff (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary g
  rw [mapCoreRecords_stripPayload] at h1
  exact h1.mp (h2.mpr wf)

private theorem mapCoreRecords_nextId (g : Net CandW2CompPolMixCell)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord) :
    (mapCoreRecords g upd).nextId = g.nextId := by
  rcases g with ⟨ns, ws⟩
  unfold mapCoreRecords Net.nextId; dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, c⟩
    cases c <;> exact congrArg (max (n + 1)) ih

private theorem updateCoreRecord_mapCoreRecords (g : Net CandW2CompPolMixCell)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord) (cId : Nat) (r' : CandW2CompressedPolMixRecord) :
    updateCoreRecord (mapCoreRecords g upd) cId r' =
      mapCoreRecords g (fun n t r => if n == cId then r' else upd n t r) := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord mapCoreRecords
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  dsimp only [Function.comp_apply]
  cases c <;> by_cases h : (n == cId) = true <;> simp [h]

private theorem contract_attachCoreMgr_mapCoreRecords {g rhs : Net CandW2CompPolMixCell}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])
    {i j : Nat} {a b : CandW2CompPolMixCell} (hAct : ActiveAt (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (m : CandW2CompPolMixMgr)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord) :
    let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
    let rhs' := attachCoreMgr k tag.principal.flip m rhs
    let g0 := contract sig g i j a b rhs
    graphOf (mapCoreRecords (contract sig g i j a b rhs') upd) =
      graphOf (insertCoreMgrWithId (mapCoreRecords g0 upd) (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m) := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let rhs' := attachCoreMgr k tag.principal.flip m rhs
  let g0 := contract sig g i j a b rhs
  have wf0 : g0.WellFormed sig [.neg] := contract_wellFormed wf hAct hVal
  have hVal' : ValidRHS sig a b rhs' := insertCoreMgrWithId_wellFormed hVal hMem (Nat.le_refl _) m
  have wf1 : (contract sig g i j a b rhs').WellFormed sig [.neg] := contract_wellFormed wf hAct hVal'
  have wfL := mapCoreRecords_wellFormed wf1 upd
  have hMem0 : (g.nextId + k, .core tag (upd (g.nextId + k) tag r)) ∈ (mapCoreRecords g0 upd).nodes :=
    List.mem_map.mpr ⟨(g.nextId + k, .core tag r),
      List.mem_append_right _ (List.mem_map.mpr ⟨(k, .core tag r), hMem, rfl⟩), rfl⟩
  have hFresh0 : (mapCoreRecords g0 upd).nextId ≤ g.nextId + rhs.nextId := by
    rw [mapCoreRecords_nextId]
    refine net_nextId_le fun ⟨n, c⟩ hn => ?_
    rcases List.mem_append.mp hn with hOld | hNew
    · have hlt := g.lt_nextId_of_mem (List.mem_filter.mp hOld).1; omega
    · obtain ⟨⟨q, _⟩, hq, hEq⟩ := List.mem_map.mp hNew
      cases hEq; have hlt := rhs.lt_nextId_of_mem hq; omega
  have wfR := insertCoreMgrWithId_wellFormed (mapCoreRecords_wellFormed wf0 upd) hMem0 hFresh0 m
  refine ContractWirePath.graphOf_eq_of_wires (ContractWirePath.ends_unique wfL) (ContractWirePath.ends_unique wfR) ?_ ?_
  · have hP : (contract sig g i j a b rhs').nodes.Perm
        ((g.nextId + rhs.nextId, Cell.manager tag.principal.flip m) :: g0.nodes) := by
      change (ContractInventory.residents i j g ++
        ((rhs.nextId, Cell.manager tag.principal.flip m) :: rhs.nodes).map (fun (p : Nat × CandW2CompPolMixCell) => (g.nextId + p.1, p.2))).Perm _
      simp only [List.map_cons]; exact List.perm_middle
    let fn : Nat × CandW2CompPolMixCell → Nat × CandW2CompPolMixCell := fun (n, c) =>
      match c with
      | .core t r => (n, .core t (upd n t r))
      | .manager s mg => (n, .manager s mg)
    simpa [mapCoreRecords, insertCoreMgrWithId, fn] using hP.map fn
  · intro u v
    exact contract_attachCoreMgr_hasWire wf hAct hVal hMem m u v

private def optAbsorbMgr (arena : StackArena) (om : Option CandW2CompPolMixMgr) (r : CandW2CompressedPolMixRecord) : CandW2CompressedPolMixRecord :=
  match om with
  | none => r
  | some m => (absorbMgr arena) m r

private theorem peel_layer_mapCoreRecords {g rhs : Net CandW2CompPolMixCell}
    (wf : g.WellFormed (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])
    {i j : Nat} {a b : CandW2CompPolMixCell}
    (hAct : ActiveAt (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2CompressedPolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (om : Option CandW2CompPolMixMgr)
    (upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord)
    (hUpdK : upd (g.nextId + k) tag r = r)
    (s1 : Live (candW2CompPolMix arena))
    (hs1 : s1.val = graphOf (mapCoreRecords
      (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) g i j a b
        (optAttachCoreMgr k tag.principal.flip om rhs)) upd)) :
    ∃ (cs : List Charge) (s2 : Live (candW2CompPolMix arena)),
      Trace (LiveFire (candW2CompPolMix arena)) cs s1 s2 ∧
      cs.filterMap Charge.commit = [] ∧
      s2.val = graphOf (mapCoreRecords
        (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) g i j a b rhs)
        (fun n t r0 => if n == g.nextId + k then optAbsorbMgr arena om r else upd n t r0)) := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let g0 := contract sig g i j a b rhs
  have wf0 : g0.WellFormed sig [.neg] := contract_wellFormed wf hAct hVal
  have wfM : (mapCoreRecords g0 upd).WellFormed sig [.neg] := mapCoreRecords_wellFormed wf0 upd
  have hMem0 : (g.nextId + k, .core tag r) ∈ (mapCoreRecords g0 upd).nodes := by
    rw [← hUpdK]
    exact List.mem_map.mpr ⟨(g.nextId + k, .core tag r),
      List.mem_append_right _ (List.mem_map.mpr ⟨(k, .core tag r), hMem, rfl⟩), rfl⟩
  cases om with
  | none =>
    have hEq : mapCoreRecords g0 (fun n t r0 => if n == g.nextId + k then r else upd n t r0) =
        mapCoreRecords g0 upd := by
      have hnd := ReachableNodeIds.of_wellFormed wf0
      have hMemG0 : (g.nextId + k, .core tag r) ∈ g0.nodes :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(k, .core tag r), hMem, rfl⟩)
      cases hg0 : g0 with
      | mk ns ws =>
        rw [hg0] at hnd hMemG0
        unfold mapCoreRecords; simp only [Net.mk.injEq, and_true]
        refine List.map_congr_left fun ⟨n, c⟩ hnc => ?_
        cases c with
        | manager s mg => rfl
        | core t r0 =>
          by_cases hnk : (n == g.nextId + k) = true
          · have heq : n = g.nextId + k := beq_iff_eq.mp hnk
            subst heq
            have hcEq : Cell.core t r0 = Cell.core tag r := Option.some.inj
              ((lookup_eq_of_mem_nodup hnd hnc).symm.trans (lookup_eq_of_mem_nodup hnd hMemG0))
            cases hcEq
            simp [hUpdK]
          · have hf : (n == g.nextId + k) = false := by cases h' : (n == g.nextId + k) <;> simp_all
            simp [hf]
    dsimp only [optAbsorbMgr]
    rw [hEq]
    exact ⟨[], s1, .nil, rfl, hs1⟩
  | some m =>
    have hComm := contract_attachCoreMgr_mapCoreRecords wf hAct hVal hMem m upd
    have hFresh0 : (mapCoreRecords g0 upd).nextId ≤ g.nextId + rhs.nextId := by
      rw [mapCoreRecords_nextId]
      refine net_nextId_le fun ⟨n, c⟩ hn => ?_
      rcases List.mem_append.mp hn with hOld | hNew
      · have hlt := g.lt_nextId_of_mem (List.mem_filter.mp hOld).1; omega
      · obtain ⟨⟨q, _⟩, hq, hEq⟩ := List.mem_map.mp hNew
        cases hEq; have hlt := rhs.lt_nextId_of_mem hq; omega
    obtain ⟨cs, s2, hTr, hSil, _, hEq2⟩ :=
      drain_one_coreFacingMgr wfM hMem0 hNotEra hFresh0 m s1 (hs1.trans hComm)
    rw [updateCoreRecord_mapCoreRecords] at hEq2
    exact ⟨cs, s2, hTr, hSil, hEq2⟩

private theorem contract_coreMap_eq_mapCore {base rhs : Net Tag}
    {i j : Nat} {a b : Tag}
    (_hAct : ActiveAt nativeSignature base i j a b)
    (lbl : Nat → Tag → CandW2CompressedPolMixRecord)
    (childLbl : Nat → Tag → CandW2CompressedPolMixRecord) :
    let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
    let gCore : Net CandW2CompPolMixCell := ⟨base.nodes.map (fun (n, t) => (n, .core t (lbl n t))), base.wires⟩
    let rhsCore : Net CandW2CompPolMixCell := ⟨rhs.nodes.map (fun (k, t) => (k, .core t (childLbl k t))), rhs.wires⟩
    contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore =
      ⟨(contract nativeSignature base i j a b rhs).nodes.map (fun (n, t) =>
        (n, .core t (if n < base.nextId then lbl n t else childLbl (n - base.nextId) t))),
       (contract nativeSignature base i j a b rhs).wires⟩ := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let gCore : Net CandW2CompPolMixCell := ⟨base.nodes.map (fun (n, t) => (n, .core t (lbl n t))), base.wires⟩
  let rhsCore : Net CandW2CompPolMixCell := ⟨rhs.nodes.map (fun (k, t) => (k, .core t (childLbl k t))), rhs.wires⟩
  have hNext : gCore.nextId = base.nextId := nextId_coreMap base lbl
  have hAuxA : (sig.aux (.core a (lbl i a))).length = (nativeSignature.aux a).length := rfl
  have hAuxB : (sig.aux (.core b (lbl j b))).length = (nativeSignature.aux b).length := rfl
  have hWires : (contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore).wires =
      (contract nativeSignature base i j a b rhs).wires := by
    unfold contract
    dsimp only [gCore, rhsCore]
    rw [hNext, hAuxA, hAuxB]
  have hNodes : (contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore).nodes =
      (contract nativeSignature base i j a b rhs).nodes.map (fun (n, t) =>
        (n, .core t (if n < base.nextId then lbl n t else childLbl (n - base.nextId) t))) := by
    unfold contract
    dsimp only [gCore, rhsCore]
    rw [hNext, List.map_append]
    congr 1
    · have hF1 : ((base.nodes.map fun (n, t) => (n, (Cell.core t (lbl n t) : CandW2CompPolMixCell))).filter
          fun v => v.1 != i && v.1 != j) =
          (base.nodes.filter fun v => v.1 != i && v.1 != j).map (fun (n, t) => (n, Cell.core t (lbl n t))) := by
        induction base.nodes with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨n, t⟩
          by_cases h : (n != i && n != j) = true <;> simp [h, ih]
      change ((base.nodes.map fun (n, t) => (n, (Cell.core t (lbl n t) : CandW2CompPolMixCell))).filter
          fun v => v.1 != i && v.1 != j) =
        (base.nodes.filter fun v => v.1 != i && v.1 != j).map
          (fun (n, t) => (n, Cell.core t (if n < base.nextId then lbl n t else childLbl (n - base.nextId) t)))
      rw [hF1]
      refine List.map_congr_left fun ⟨n, t⟩ hnt => ?_
      have hlt : n < base.nextId := base.lt_nextId_of_mem (List.mem_filter.mp hnt).1
      simp [hlt]
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun ⟨k, t⟩ _ => ?_
      dsimp only [Function.comp_apply]
      have hNotLt : ¬ (base.nextId + k < base.nextId) := by omega
      have hSub : base.nextId + k - base.nextId = k := Nat.add_sub_cancel_left _ _
      simp [hNotLt, hSub]
  cases hC : contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore with
  | mk ns1 ws1 =>
    rw [hC] at hNodes hWires
    dsimp only at hNodes hWires
    change contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore = Net.mk _ _
    rw [hC, hNodes, hWires]

private theorem filterMap_commit_append (xs ys : List Charge) :
    (xs ++ ys).filterMap Charge.commit = xs.filterMap Charge.commit ++ ys.filterMap Charge.commit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.filterMap_cons]
    cases x.commit <;> simp [ih]

private theorem emittedCoreMgr_none_other (a b : Tag) (same : Bool) (rA rB : CandW2CompressedPolMixRecord) (k : Nat)
    (h1 : ¬ (a = .lam ∧ b = .dupNeg)) (h2 : ¬ (a = .lapp ∧ b = .dupNeg))
    (h3 : ¬ (a = .dupPos ∧ b = .app)) (h4 : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    emittedCoreMgr a b same rA rB k = none := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (h1 ⟨rfl, rfl⟩) | exact False.elim (h2 ⟨rfl, rfl⟩)
          | exact False.elim (h3 ⟨rfl, rfl⟩) | exact False.elim (h4 ⟨rfl, rfl⟩)

private theorem decorateCommitRhs_eq_raw_other (a b : Tag) (same : Bool) (rA rB : CandW2CompressedPolMixRecord) (base : Net Tag)
    (h1 : ¬ (a = .lam ∧ b = .dupNeg)) (h2 : ¬ (a = .lapp ∧ b = .dupNeg))
    (h3 : ¬ (a = .dupPos ∧ b = .app)) (h4 : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    decorateCommitRhs a b same rA rB base =
      ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord a b same rA rB k t))), base.wires⟩ := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (h1 ⟨rfl, rfl⟩) | exact False.elim (h2 ⟨rfl, rfl⟩)
          | exact False.elim (h3 ⟨rfl, rfl⟩) | exact False.elim (h4 ⟨rfl, rfl⟩)

theorem nativeRhs_off_fan_eq (a b : Tag) (hNotFan : ¬ (a = .dupPos ∧ b = .dupNeg)) (b1 b2 : Bool) :
    nativeRhs b1 a b = nativeRhs b2 a b := by
  have h := oracle_irrelevant_off_fans a b hNotFan
  cases b1 <;> cases b2
  · rfl
  · exact h
  · exact h.symm
  · rfl

private theorem nativeRhs_lam_dupNeg_nodes (same : Bool) (base : Net Tag)
    (h : nativeRhs same .lam .dupNeg = some base) :
    base.nodes = [(0, .lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] := by
  have hEq : (nativeRhs same .lam .dupNeg).map Net.nodes = some [(0, .lam), (1, .lam), (2, .dupPos), (3, .dupNeg)] := by
    cases same <;> decide +kernel
  rw [h] at hEq
  exact Option.some.inj hEq

private theorem nativeRhs_lapp_dupNeg_nodes (same : Bool) (base : Net Tag)
    (h : nativeRhs same .lapp .dupNeg = some base) :
    base.nodes = [(0, .lapp), (1, .lapp), (2, .dupNeg), (3, .dupNeg)] := by
  have hEq : (nativeRhs same .lapp .dupNeg).map Net.nodes = some [(0, .lapp), (1, .lapp), (2, .dupNeg), (3, .dupNeg)] := by
    cases same <;> decide +kernel
  rw [h] at hEq
  exact Option.some.inj hEq

private theorem nativeRhs_dupPos_app_nodes (same : Bool) (base : Net Tag)
    (h : nativeRhs same .dupPos .app = some base) :
    base.nodes = [(0, .app), (1, .app), (2, .dupNeg), (3, .dupPos)] := by
  have hEq : (nativeRhs same .dupPos .app).map Net.nodes = some [(0, .app), (1, .app), (2, .dupNeg), (3, .dupPos)] := by
    cases same <;> decide +kernel
  rw [h] at hEq
  exact Option.some.inj hEq

private theorem nativeRhs_comm_nodes (base : Net Tag)
    (h : nativeRhs false .dupPos .dupNeg = some base) :
    base.nodes = [(0, .dupNeg), (1, .dupNeg), (2, .dupPos), (3, .dupPos)] := by
  have hEq : (nativeRhs false .dupPos .dupNeg).map Net.nodes = some [(0, .dupNeg), (1, .dupNeg), (2, .dupPos), (3, .dupPos)] := by
    decide +kernel
  rw [h] at hEq
  exact Option.some.inj hEq

private theorem mem_optAttachCoreMgr_of_mem {k : Nat} {orient : Polarity} {om : Option CandW2CompPolMixMgr}
    {rhs : Net CandW2CompPolMixCell} {p : Nat × CandW2CompPolMixCell} (h : p ∈ rhs.nodes) :
    p ∈ (optAttachCoreMgr k orient om rhs).nodes := by
  cases om with
  | none => exact h
  | some _ => exact .tail _ h

/-- Drains ALL spawned core-facing BipolarAF managers from the post-commit net
    `contract ... (decorateCommitRhs ...)` down to `candW2CompDecode arena s`. -/
private theorem candW2CompDecode_drain_post_commit {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {i j : Nat} {a b : Tag} {base : Net Tag}
    (hAct : ActiveAt nativeSignature r.net i j a b)
    (hnat : nativeRhs ((arenaOracle arena) r i j) a b = some base)
    (m1 : Live (candW2CompPolMix arena))
    (hm1 : m1.val = graphOf (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
      (candW2CompDecode arena r) i j
      (.core a (candW2CompFixedRecords arena r i a)) (.core b (candW2CompFixedRecords arena r j b))
      (decorateCommitRhs a b (compPolMixDecision (candW2CompFixedRecords arena r i a) (candW2CompFixedRecords arena r j b))
        (candW2CompFixedRecords arena r i a) (candW2CompFixedRecords arena r j b) base))) :
    ∃ (cs : List Charge) (gs : Live (candW2CompPolMix arena)),
      Trace (LiveFire (candW2CompPolMix arena)) cs m1 gs ∧
      cs.filterMap Charge.commit = [] ∧
      gs.val = graphOf (candW2CompDecode arena ⟨contract nativeSignature r.net i j a b base,
        frameOf (arenaOracle arena) r i j a b :: r.past⟩) := by
  let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
  let gR := candW2CompDecode arena r
  have wfGR : gR.WellFormed sig [.neg] := wellFormed_coreMap wfR _
  let rA := candW2CompFixedRecords arena r i a
  let rB := candW2CompFixedRecords arena r j b
  have hSameEq : compPolMixDecision rA rB = (arenaOracle arena) r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
    by_cases hfan : a = .dupPos ∧ b = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
    · exact .inr hfan
  let same := compPolMixDecision rA rB
  have hActC : ActiveAt sig gR i j (.core a rA) (.core b rB) :=
    ⟨hAct.1,
     List.mem_map.mpr ⟨(i, a), hAct.2.1, rfl⟩,
     List.mem_map.mpr ⟨(j, b), hAct.2.2.1, rfl⟩,
     hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
  have hNatSame : nativeRhs same a b = some base := by
    rcases hSameEq with hEq | hNotFan
    · rw [show same = (arenaOracle arena) r i j from hEq]; exact hnat
    · rw [nativeRhs_off_fan_eq a b hNotFan same ((arenaOracle arena) r i j)]; exact hnat
  let rhsRaw : Net CandW2CompPolMixCell :=
    ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord a b same rA rB k t))), base.wires⟩
  have hValBase : ValidRHS nativeSignature a b base :=
    nativeRhs_valid a b ((arenaOracle arena) r i j) base hnat
  have hValRaw : ValidRHS sig (.core a rA) (.core b rB) rhsRaw :=
    wellFormed_coreMap hValBase _
  have hNextEq : gR.nextId = r.net.nextId := nextId_coreMap r.net _
  have hPastS : refInitialNet ⟨contract nativeSignature r.net i j a b base,
      frameOf (arenaOracle arena) r i j a b :: r.past⟩ = refInitialNet r :=
    refInitialNet_step (RefFire.fire hAct hnat)
  have hDecodeS : ∀ upd : Nat → Tag → CandW2CompressedPolMixRecord → CandW2CompressedPolMixRecord,
      (∀ k t, (k, t) ∈ base.nodes →
        upd (gR.nextId + k) t (rawChildRecord a b same rA rB k t) = (absorbedChildRecord arena) a b same rA rB k t) →
      (∀ n t, (n, t) ∈ r.net.nodes → upd n t (candW2CompFixedRecords arena r n t) = candW2CompFixedRecords arena r n t) →
      mapCoreRecords (contract sig gR i j (.core a rA) (.core b rB) rhsRaw) upd =
        candW2CompDecode arena ⟨contract nativeSignature r.net i j a b base,
          frameOf (arenaOracle arena) r i j a b :: r.past⟩ := by
    intro upd hNew hOld
    dsimp only [sig, gR, rhsRaw, rA, rB, candW2CompDecode]
    rw [contract_coreMap_eq_mapCore hAct (candW2CompFixedRecords arena r) (rawChildRecord a b same rA rB)]
    unfold mapCoreRecords
    simp only [List.map_map, Net.mk.injEq, and_true]
    refine List.map_congr_left fun ⟨n, t⟩ hnt => ?_
    dsimp only [Function.comp_apply]
    have hAdv : candW2CompFixedRecords arena ⟨contract nativeSignature r.net i j a b base,
          frameOf (arenaOracle arena) r i j a b :: r.past⟩ n t =
        candW2CompFixedAdvance arena (candW2CompFixedRecords arena r) (frameOf (arenaOracle arena) r i j a b) n t := by
      unfold candW2CompFixedRecords
      rw [hPastS]
      rfl
    change (n, Cell.core t (upd n t (if n < r.net.nextId then candW2CompFixedRecords arena r n t
            else rawChildRecord a b same rA rB (n - r.net.nextId) t))) =
           (n, Cell.core t (candW2CompFixedRecords arena ⟨contract nativeSignature r.net i j a b base,
              frameOf (arenaOracle arena) r i j a b :: r.past⟩ n t))
    rw [hAdv]
    unfold candW2CompFixedAdvance
    change (n, Cell.core t (upd n t (if n < r.net.nextId then candW2CompFixedRecords arena r n t
            else rawChildRecord a b same rA rB (n - r.net.nextId) t))) =
           (n, Cell.core t (if n < r.net.nextId then candW2CompFixedRecords arena r n t
            else (absorbedChildRecord arena) a b same rA rB (n - r.net.nextId) t))
    unfold contract at hnt
    rcases List.mem_append.mp hnt with hRes | hFr
    · have hInR := (List.mem_filter.mp hRes).1
      have hlt : n < r.net.nextId := r.net.lt_nextId_of_mem hInR
      simp [hlt, hOld n t hInR]
    · obtain ⟨⟨k, t'⟩, hkt, hEq⟩ := List.mem_map.mp hFr
      cases hEq
      have hNotLt : ¬ (r.net.nextId + k < r.net.nextId) := by omega
      have hSub : r.net.nextId + k - r.net.nextId = k := Nat.add_sub_cancel_left _ _
      simp only [hNotLt, ↓reduceIte, hSub]
      rw [← hNextEq]
      exact congrArg (fun x => (gR.nextId + k, Cell.core t x)) (hNew k t hkt)
  have hMapId : ∀ (X : Net CandW2CompPolMixCell), mapCoreRecords X (fun _ _ r0 => r0) = X := by
    intro ⟨ns, ws⟩
    unfold mapCoreRecords; simp only [Net.mk.injEq, and_true]
    exact list_map_eq_self fun ⟨_, c⟩ _ => by cases c <;> rfl
  have hNoEmit : (∀ k t, (k, t) ∈ base.nodes → emittedCoreMgr a b same rA rB k = none) →
      decorateCommitRhs a b same rA rB base = rhsRaw →
      ∃ (cs : List Charge) (gs : Live (candW2CompPolMix arena)),
        Trace (LiveFire (candW2CompPolMix arena)) cs m1 gs ∧ cs.filterMap Charge.commit = [] ∧
        gs.val = graphOf (candW2CompDecode arena ⟨contract nativeSignature r.net i j a b base,
          frameOf (arenaOracle arena) r i j a b :: r.past⟩) := by
    intro hNone hDecEq
    refine ⟨[], m1, .nil, rfl, ?_⟩
    rw [hm1, hDecEq, ← hMapId (contract sig gR i j (.core a rA) (.core b rB) rhsRaw)]
    congr 1
    refine hDecodeS (fun _ _ r0 => r0) (fun k t hkt => ?_) (fun _ _ _ => rfl)
    unfold absorbedChildRecord
    rw [hNone k t hkt]
  by_cases hLD : a = .lam ∧ b = .dupNeg
  · rcases hLD with ⟨rfl, rfl⟩
    have hBN := nativeRhs_lam_dupNeg_nodes same base hNatSame
    have hm2 : (2, .core .dupPos (rawChildRecord .lam .dupNeg same rA rB 2 .dupPos)) ∈ rhsRaw.nodes := by
      simp [rhsRaw, hBN]
    have hm3 : (3, .core .dupNeg (rawChildRecord .lam .dupNeg same rA rB 3 .dupNeg)) ∈ rhsRaw.nodes := by
      simp [rhsRaw, hBN]
    let om2 := emittedCoreMgr .lam .dupNeg same rA rB 2
    let om3 := emittedCoreMgr .lam .dupNeg same rA rB 3
    let rhs1 := optAttachCoreMgr 2 .neg om2 rhsRaw
    have hVal1 : ValidRHS sig (.core .lam rA) (.core .dupNeg rB) rhs1 :=
      optAttachCoreMgr_valid hValRaw hm2 om2
    have hm3' : (3, .core .dupNeg (rawChildRecord .lam .dupNeg same rA rB 3 .dupNeg)) ∈ rhs1.nodes :=
      mem_optAttachCoreMgr_of_mem hm3
    have hm1' : m1.val = graphOf (mapCoreRecords (contract sig gR i j (.core .lam rA) (.core .dupNeg rB)
        (optAttachCoreMgr 3 .pos om3 rhs1)) (fun _ _ r0 => r0)) := by
      rw [hMapId]; exact hm1
    obtain ⟨cs1, s1, hTr1, hSil1, hs1⟩ :=
      peel_layer_mapCoreRecords wfGR hActC hVal1 hm3' ⟨by decide, by decide⟩ om3
        (fun _ _ r0 => r0) rfl m1 hm1'
    obtain ⟨cs2, s2, hTr2, hSil2, hs2⟩ :=
      peel_layer_mapCoreRecords wfGR hActC hValRaw hm2 ⟨by decide, by decide⟩ om2
        _ (by simp) s1 hs1
    refine ⟨cs1 ++ cs2, s2, hTr1.append hTr2, by rw [filterMap_commit_append, hSil1, hSil2]; rfl, ?_⟩
    rw [hs2]; congr 1
    refine hDecodeS _ (fun k t hkt => ?_) (fun n t hnt => ?_)
    · rw [hBN] at hkt
      rcases List.mem_cons.mp hkt with h | h
      · cases h; simp [absorbedChildRecord, emittedCoreMgr]
      · rcases List.mem_cons.mp h with h | h
        · cases h; simp [absorbedChildRecord, emittedCoreMgr]
        · rcases List.mem_cons.mp h with h | h
          · cases h; simp only [beq_self_eq_true, ↓reduceIte]; rfl
          · rcases List.mem_cons.mp h with h | h
            · cases h
              have hne : (gR.nextId + 3 == gR.nextId + 2) = false := beq_false_of_ne (by omega)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; rfl
            · cases h
    · have hlt := r.net.lt_nextId_of_mem hnt
      have h1 : (n == gR.nextId + 2) = false := beq_false_of_ne (by omega)
      have h2 : (n == gR.nextId + 3) = false := beq_false_of_ne (by omega)
      simp [h1, h2]
  · by_cases hAD : a = .lapp ∧ b = .dupNeg
    · rcases hAD with ⟨rfl, rfl⟩
      have hBN := nativeRhs_lapp_dupNeg_nodes same base hNatSame
      have hm2 : (2, .core .dupNeg (rawChildRecord .lapp .dupNeg same rA rB 2 .dupNeg)) ∈ rhsRaw.nodes := by
        simp [rhsRaw, hBN]
      have hm3 : (3, .core .dupNeg (rawChildRecord .lapp .dupNeg same rA rB 3 .dupNeg)) ∈ rhsRaw.nodes := by
        simp [rhsRaw, hBN]
      let om2 := emittedCoreMgr .lapp .dupNeg same rA rB 2
      let om3 := emittedCoreMgr .lapp .dupNeg same rA rB 3
      let rhs1 := optAttachCoreMgr 2 .pos om2 rhsRaw
      have hVal1 : ValidRHS sig (.core .lapp rA) (.core .dupNeg rB) rhs1 :=
        optAttachCoreMgr_valid hValRaw hm2 om2
      have hm3' : (3, .core .dupNeg (rawChildRecord .lapp .dupNeg same rA rB 3 .dupNeg)) ∈ rhs1.nodes :=
        mem_optAttachCoreMgr_of_mem hm3
      have hm1' : m1.val = graphOf (mapCoreRecords (contract sig gR i j (.core .lapp rA) (.core .dupNeg rB)
          (optAttachCoreMgr 3 .pos om3 rhs1)) (fun _ _ r0 => r0)) := by
        rw [hMapId]; exact hm1
      obtain ⟨cs1, s1, hTr1, hSil1, hs1⟩ :=
        peel_layer_mapCoreRecords wfGR hActC hVal1 hm3' ⟨by decide, by decide⟩ om3
          (fun _ _ r0 => r0) rfl m1 hm1'
      obtain ⟨cs2, s2, hTr2, hSil2, hs2⟩ :=
        peel_layer_mapCoreRecords wfGR hActC hValRaw hm2 ⟨by decide, by decide⟩ om2
          _ (by simp) s1 hs1
      refine ⟨cs1 ++ cs2, s2, hTr1.append hTr2, by rw [filterMap_commit_append, hSil1, hSil2]; rfl, ?_⟩
      rw [hs2]; congr 1
      refine hDecodeS _ (fun k t hkt => ?_) (fun n t hnt => ?_)
      · rw [hBN] at hkt
        rcases List.mem_cons.mp hkt with h | h
        · cases h; simp [absorbedChildRecord, emittedCoreMgr]
        · rcases List.mem_cons.mp h with h | h
          · cases h; simp [absorbedChildRecord, emittedCoreMgr]
          · rcases List.mem_cons.mp h with h | h
            · cases h; simp only [beq_self_eq_true, ↓reduceIte]; rfl
            · rcases List.mem_cons.mp h with h | h
              · cases h
                have hne : (gR.nextId + 3 == gR.nextId + 2) = false := beq_false_of_ne (by omega)
                simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; rfl
              · cases h
      · have hlt := r.net.lt_nextId_of_mem hnt
        have h1 : (n == gR.nextId + 2) = false := beq_false_of_ne (by omega)
        have h2 : (n == gR.nextId + 3) = false := beq_false_of_ne (by omega)
        simp [h1, h2]
    · by_cases hDA : a = .dupPos ∧ b = .app
      · rcases hDA with ⟨rfl, rfl⟩
        have hBN := nativeRhs_dupPos_app_nodes same base hNatSame
        have hm2 : (2, .core .dupNeg (rawChildRecord .dupPos .app same rA rB 2 .dupNeg)) ∈ rhsRaw.nodes := by
          simp [rhsRaw, hBN]
        have hm3 : (3, .core .dupPos (rawChildRecord .dupPos .app same rA rB 3 .dupPos)) ∈ rhsRaw.nodes := by
          simp [rhsRaw, hBN]
        let om2 := emittedCoreMgr .dupPos .app same rA rB 2
        let om3 := emittedCoreMgr .dupPos .app same rA rB 3
        let rhs1 := optAttachCoreMgr 2 .pos om2 rhsRaw
        have hVal1 : ValidRHS sig (.core .dupPos rA) (.core .app rB) rhs1 :=
          optAttachCoreMgr_valid hValRaw hm2 om2
        have hm3' : (3, .core .dupPos (rawChildRecord .dupPos .app same rA rB 3 .dupPos)) ∈ rhs1.nodes :=
          mem_optAttachCoreMgr_of_mem hm3
        have hm1' : m1.val = graphOf (mapCoreRecords (contract sig gR i j (.core .dupPos rA) (.core .app rB)
            (optAttachCoreMgr 3 .neg om3 rhs1)) (fun _ _ r0 => r0)) := by
          rw [hMapId]; exact hm1
        obtain ⟨cs1, s1, hTr1, hSil1, hs1⟩ :=
          peel_layer_mapCoreRecords wfGR hActC hVal1 hm3' ⟨by decide, by decide⟩ om3
            (fun _ _ r0 => r0) rfl m1 hm1'
        obtain ⟨cs2, s2, hTr2, hSil2, hs2⟩ :=
          peel_layer_mapCoreRecords wfGR hActC hValRaw hm2 ⟨by decide, by decide⟩ om2
            _ (by simp) s1 hs1
        refine ⟨cs1 ++ cs2, s2, hTr1.append hTr2, by rw [filterMap_commit_append, hSil1, hSil2]; rfl, ?_⟩
        rw [hs2]; congr 1
        refine hDecodeS _ (fun k t hkt => ?_) (fun n t hnt => ?_)
        · rw [hBN] at hkt
          rcases List.mem_cons.mp hkt with h | h
          · cases h; simp [absorbedChildRecord, emittedCoreMgr]
          · rcases List.mem_cons.mp h with h | h
            · cases h; simp [absorbedChildRecord, emittedCoreMgr]
            · rcases List.mem_cons.mp h with h | h
              · cases h; simp only [beq_self_eq_true, ↓reduceIte]; rfl
              · rcases List.mem_cons.mp h with h | h
                · cases h
                  have hne : (gR.nextId + 3 == gR.nextId + 2) = false := beq_false_of_ne (by omega)
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; rfl
                · cases h
        · have hlt := r.net.lt_nextId_of_mem hnt
          have h1 : (n == gR.nextId + 2) = false := beq_false_of_ne (by omega)
          have h2 : (n == gR.nextId + 3) = false := beq_false_of_ne (by omega)
          simp [h1, h2]
      · by_cases hDD : a = .dupPos ∧ b = .dupNeg
        · rcases hDD with ⟨rfl, rfl⟩
          cases hSame : same with
          | true =>
            refine hNoEmit (fun _ _ _ => ?_) ?_
            · simp [emittedCoreMgr, hSame]
            · simp [decorateCommitRhs, hSame, rhsRaw]
          | false =>
            rw [hSame] at hNatSame
            have hBN := nativeRhs_comm_nodes base hNatSame
            have hm0 : (0, .core .dupNeg (rawChildRecord .dupPos .dupNeg false rA rB 0 .dupNeg)) ∈ rhsRaw.nodes := by
              simp [rhsRaw, hBN, hSame]
            have hm1N : (1, .core .dupNeg (rawChildRecord .dupPos .dupNeg false rA rB 1 .dupNeg)) ∈ rhsRaw.nodes := by
              simp [rhsRaw, hBN, hSame]
            have hm2 : (2, .core .dupPos (rawChildRecord .dupPos .dupNeg false rA rB 2 .dupPos)) ∈ rhsRaw.nodes := by
              simp [rhsRaw, hBN, hSame]
            have hm3 : (3, .core .dupPos (rawChildRecord .dupPos .dupNeg false rA rB 3 .dupPos)) ∈ rhsRaw.nodes := by
              simp [rhsRaw, hBN, hSame]
            let om0 := emittedCoreMgr .dupPos .dupNeg false rA rB 0
            let om1 := emittedCoreMgr .dupPos .dupNeg false rA rB 1
            let om2 := emittedCoreMgr .dupPos .dupNeg false rA rB 2
            let om3 := emittedCoreMgr .dupPos .dupNeg false rA rB 3
            let rhs1 := optAttachCoreMgr 0 .pos om0 rhsRaw
            let rhs2 := optAttachCoreMgr 1 .pos om1 rhs1
            let rhs3 := optAttachCoreMgr 2 .neg om2 rhs2
            have hVal1 : ValidRHS sig (.core .dupPos rA) (.core .dupNeg rB) rhs1 :=
              optAttachCoreMgr_valid hValRaw hm0 om0
            have hm1' : (1, .core .dupNeg (rawChildRecord .dupPos .dupNeg false rA rB 1 .dupNeg)) ∈ rhs1.nodes :=
              mem_optAttachCoreMgr_of_mem hm1N
            have hVal2 : ValidRHS sig (.core .dupPos rA) (.core .dupNeg rB) rhs2 :=
              optAttachCoreMgr_valid hVal1 hm1' om1
            have hm2' : (2, .core .dupPos (rawChildRecord .dupPos .dupNeg false rA rB 2 .dupPos)) ∈ rhs2.nodes :=
              mem_optAttachCoreMgr_of_mem (mem_optAttachCoreMgr_of_mem hm2)
            have hVal3 : ValidRHS sig (.core .dupPos rA) (.core .dupNeg rB) rhs3 :=
              optAttachCoreMgr_valid hVal2 hm2' om2
            have hm3' : (3, .core .dupPos (rawChildRecord .dupPos .dupNeg false rA rB 3 .dupPos)) ∈ rhs3.nodes :=
              mem_optAttachCoreMgr_of_mem (mem_optAttachCoreMgr_of_mem (mem_optAttachCoreMgr_of_mem hm3))
            have hStart : m1.val = graphOf (mapCoreRecords (contract sig gR i j (.core .dupPos rA) (.core .dupNeg rB)
                (optAttachCoreMgr 3 .neg om3 rhs3)) (fun _ _ r0 => r0)) := by
              rw [hMapId]
              have hDecF : decorateCommitRhs .dupPos .dupNeg same rA rB base = optAttachCoreMgr 3 .neg om3 rhs3 := by
                have hRawF : rhsRaw = ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord .dupPos .dupNeg false rA rB k t))), base.wires⟩ := by
                  change (⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord .dupPos .dupNeg same rA rB k t))), base.wires⟩ : Net CandW2CompPolMixCell) = _
                  rw [hSame]
                unfold decorateCommitRhs
                simp only [hSame, Bool.false_eq_true, ↓reduceIte]
                change optAttachCoreMgr 3 .neg om3 (optAttachCoreMgr 2 .neg om2 (optAttachCoreMgr 1 .pos om1 (optAttachCoreMgr 0 .pos om0 _))) = _
                rw [← hRawF]
              rw [← hDecF]
              exact hm1
            obtain ⟨cs3, s3, hTr3, hSil3, hs3⟩ :=
              peel_layer_mapCoreRecords wfGR hActC hVal3 hm3' ⟨by decide, by decide⟩ om3
                (fun _ _ r0 => r0) rfl m1 hStart
            obtain ⟨cs2, s2, hTr2, hSil2, hs2⟩ :=
              peel_layer_mapCoreRecords wfGR hActC hVal2 hm2' ⟨by decide, by decide⟩ om2
                _ (by simp) s3 hs3
            obtain ⟨cs1, s1, hTr1, hSil1, hs1⟩ :=
              peel_layer_mapCoreRecords wfGR hActC hVal1 hm1' ⟨by decide, by decide⟩ om1
                _ (by simp) s2 hs2
            obtain ⟨cs0, s0, hTr0, hSil0, hs0⟩ :=
              peel_layer_mapCoreRecords wfGR hActC hValRaw hm0 ⟨by decide, by decide⟩ om0
                _ (by simp) s1 hs1
            refine ⟨((cs3 ++ cs2) ++ cs1) ++ cs0, s0, ((hTr3.append hTr2).append hTr1).append hTr0,
              by simp only [filterMap_commit_append, hSil3, hSil2, hSil1, hSil0, List.append_nil], ?_⟩
            rw [hs0]; congr 1
            refine hDecodeS _ (fun k t hkt => ?_) (fun n t hnt => ?_)
            · rw [hBN] at hkt
              rcases List.mem_cons.mp hkt with h | h
              · cases h; simp only [beq_self_eq_true, ↓reduceIte]
                dsimp only [absorbedChildRecord, optAbsorbMgr, om0]; rw [hSame]
              · rcases List.mem_cons.mp h with h | h
                · cases h
                  have h0 : (gR.nextId + 1 == gR.nextId + 0) = false := beq_false_of_ne (by omega)
                  simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  dsimp only [absorbedChildRecord, optAbsorbMgr, om1]; rw [hSame]
                · rcases List.mem_cons.mp h with h | h
                  · cases h
                    have h0 : (gR.nextId + 2 == gR.nextId + 0) = false := beq_false_of_ne (by omega)
                    have h1 : (gR.nextId + 2 == gR.nextId + 1) = false := beq_false_of_ne (by omega)
                    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                    dsimp only [absorbedChildRecord, optAbsorbMgr, om2]; rw [hSame]
                  · rcases List.mem_cons.mp h with h | h
                    · cases h
                      have h0 : (gR.nextId + 3 == gR.nextId + 0) = false := beq_false_of_ne (by omega)
                      have h1 : (gR.nextId + 3 == gR.nextId + 1) = false := beq_false_of_ne (by omega)
                      have h2 : (gR.nextId + 3 == gR.nextId + 2) = false := beq_false_of_ne (by omega)
                      simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      dsimp only [absorbedChildRecord, optAbsorbMgr, om3]; rw [hSame]
                    · cases h
            · have hlt := r.net.lt_nextId_of_mem hnt
              have h0 : n ≠ gR.nextId := by omega
              have h1 : n ≠ gR.nextId + 1 := by omega
              have h2 : n ≠ gR.nextId + 2 := by omega
              have h3 : n ≠ gR.nextId + 3 := by omega
              simp [h0, h1, h2, h3]
        · exact hNoEmit
            (fun k _ _ => emittedCoreMgr_none_other a b same rA rB k hLD hAD hDA hDD)
            (decorateCommitRhs_eq_raw_other a b same rA rB base hLD hAD hDA hDD)

/-- **Core Live Commit + Silent Manager Drain Lemma (`candW2CompDecode_commit_drain`)**:
    For EVERY reference step `RefFire (arenaOracle arena) r e s`, firing the matching active
    `core × core` pair in `candW2CompDecode arena r` executes a genuine `LiveFire (candW2CompPolMix arena)`
    commit step carrying `c.commit = some e.action` (spawning live core-facing BipolarAF
    managers whenever `emittedCoreMgr` is `some`), followed by a genuine finite silent
    `Trace (LiveFire (candW2CompPolMix arena))` draining all spawned BipolarAF managers onto their
    exact post-absorption `candW2CompDecode arena s` state! -/
theorem candW2CompDecode_commit_drain {r s : RefState} {e : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire (arenaOracle arena) r e s)
    (gr : Live (candW2CompPolMix arena)) (hgr : gr.val = graphOf (candW2CompDecode arena r)) :
    ∃ (c : Charge) (m1 : Live (candW2CompPolMix arena)) (cs : List Charge) (gs : Live (candW2CompPolMix arena)),
      LiveFire (candW2CompPolMix arena) gr c m1 ∧
      c.commit = some e.action ∧
      Trace (LiveFire (candW2CompPolMix arena)) cs m1 gs ∧
      cs.filterMap Charge.commit = [] ∧
      gs.val = graphOf (candW2CompDecode arena s) := by
  cases step with
  | @fire i j a b base hAct hnat =>
    let sig := cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr
    let gR := candW2CompDecode arena r
    let rA := candW2CompFixedRecords arena r i a
    let rB := candW2CompFixedRecords arena r j b
    have hSameEq : compPolMixDecision rA rB = (arenaOracle arena) r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
      · exact .inr hfan
    let same := compPolMixDecision rA rB
    have hActC : ActiveAt sig gR i j (.core a rA) (.core b rB) :=
      ⟨hAct.1,
       List.mem_map.mpr ⟨(i, a), hAct.2.1, rfl⟩,
       List.mem_map.mpr ⟨(j, b), hAct.2.2.1, rfl⟩,
       hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    have hNatSame : nativeRhs same a b = some base := by
      rcases hSameEq with hEq | hNotFan
      · rw [show same = (arenaOracle arena) r i j from hEq]; exact hnat
      · rw [nativeRhs_off_fan_eq a b hNotFan same ((arenaOracle arena) r i j)]; exact hnat
    have hActEq : actionOf a b same = actionOf a b ((arenaOracle arena) r i j) := by
      rcases hSameEq with hEq | hNotFan
      · rw [show same = (arenaOracle arena) r i j from hEq]
      · unfold actionOf
        have hf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact False.elim (hNotFan ⟨rfl, rfl⟩)
        simp [hf]
    have hRule : (candW2CompPolMix arena).rule (.core a rA) (.core b rB) =
        some ⟨decorateCommitRhs a b same rA rB base, some (actionOf a b same)⟩ := by
      change (candW2CompPolMixRule arena) (.core a rA) (.core b rB) = _
      have haP : a.principal = .pos := hAct.2.2.2.1
      have hbN : b.principal = .neg := hAct.2.2.2.2.1
      have hcond : (a.principal != .pos || b.principal != .neg) = false := by simp [haP, hbN]
      simp [candW2CompPolMixRule, hcond, same, hNatSame]
    have hFire := Fire.fire (B := (candW2CompPolMix arena).toMachine) hActC hRule
    obtain ⟨m1, hm1, hLive⟩ := live_admits (s := gr) (hgr.symm ▸ hFire)
    obtain ⟨cs, gs, hTr, hSil, hgs⟩ := candW2CompDecode_drain_post_commit wfR hAct hnat m1 hm1
    exact ⟨⟨some (actionOf a b same), managerCount (decorateCommitRhs a b same rA rB base)⟩,
      m1, cs, gs, hLive, congrArg some hActEq, hTr, hSil, hgs⟩

/-! ### 4.4 `erase_comm`, `active_preserve`, Diamond Commutation & `10/10` `S8S10.Refinement` -/

/-- Erase `CandW2CompPolMixCell` back to native `Tag` on zero-manager nets. -/
def eraseCoreTag : CandW2CompPolMixCell → Tag
  | .core t _ => t
  | .manager _ _ => .eraPos

private theorem presentation_mapLabels {α β : Type} (f : α → β) {g h : Net α} (p : Presentation g h) :
    Presentation (g.mapLabels f) (h.mapLabels f) := by
  cases p with
  | rename fn inv l r =>
    have hEq : (g.renameNodes fn).mapLabels f = (g.mapLabels f).renameNodes fn := by
      rcases g with ⟨ns, ws⟩
      unfold Net.renameNodes Net.mapLabels
      simp only [List.map_map, Net.mk.injEq, and_true]
      rfl
    rw [hEq]
    exact .rename (g.mapLabels f) fn inv l r
  | order ns ws =>
    exact .order (ns.map (fun (p : Nat × α) => (p.1, f p.2))) ws
  | flip x y rest hw =>
    exact .flip (g.mapLabels f) x y rest hw

private theorem graphOf_mapLabels_eq {α β : Type} (f : α → β) {g h : Net α}
    (eq : graphOf g = graphOf h) : graphOf (g.mapLabels f) = graphOf (h.mapLabels f) := by
  let lift : Graph α → Graph β :=
    Quot.lift (fun x => graphOf (x.mapLabels f)) (fun _ _ p => Quot.sound (presentation_mapLabels f p))
  exact congrArg lift eq

theorem managerCount_presentation {g h : Net CandW2CompPolMixCell} (p : Presentation g h) :
    managerCount g = managerCount h := by
  cases p with
  | rename fn _ _ _ =>
    rcases g with ⟨ns, ws⟩
    unfold managerCount Net.renameNodes
    dsimp only
    induction ns with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨_, c⟩; cases c <;> simp [ih]
  | order ns _ => exact ns.countP_eq _
  | flip _ _ _ _ => rfl

private theorem managerCount_eq_of_graphOf {g h : Net CandW2CompPolMixCell} (eq : graphOf g = graphOf h) :
    managerCount g = managerCount h := by
  let lift : Graph CandW2CompPolMixCell → Nat :=
    Quot.lift managerCount (fun _ _ p => managerCount_presentation p)
  exact congrArg lift eq

theorem managerCount_candW2CompDecode (arena : StackArena) (r : RefState) :
    managerCount (candW2CompDecode arena r) = 0 := by
  unfold candW2CompDecode managerCount
  dsimp only
  induction r.net.nodes with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- **Explicit `erase_comm` (`candW2CompDecode_erase`)**:
    Erasing `candW2CompDecode arena r` recovers `r.net` identically, and for every `EdgeDecoration base raw`
    representing `graphOf (candW2CompDecode arena r)`, `graphOf base = graphOf r.net`! -/
theorem candW2CompDecode_erase (arena : StackArena) (r : RefState) :
    (candW2CompDecode arena r).mapLabels eraseCoreTag = r.net := by
  rcases r with ⟨⟨ns, ws⟩, past⟩
  unfold candW2CompDecode Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  exact list_map_eq_self fun ⟨_, _⟩ _ => rfl

theorem candW2Comp_active_preserve (arena : StackArena) (r : RefState) (i j : Nat) (a b : Tag) :
    ActiveAt nativeSignature r.net i j a b ↔
      ActiveAt (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) (candW2CompDecode arena r) i j
        (.core a (candW2CompFixedRecords arena r i a)) (.core b (candW2CompFixedRecords arena r j b)) := by
  constructor
  · intro h
    exact ⟨h.1, List.mem_map.mpr ⟨(i, a), h.2.1, rfl⟩, List.mem_map.mpr ⟨(j, b), h.2.2.1, rfl⟩,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro h
    obtain ⟨⟨i', a'⟩, hi', hEqI⟩ := List.mem_map.mp h.2.1
    obtain ⟨⟨j', b'⟩, hj', hEqJ⟩ := List.mem_map.mp h.2.2.1
    cases hEqI; cases hEqJ
    exact ⟨h.1, hi', hj', h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Simulation Relation (`CandW2CompRelated`)**:
    A live `(candW2CompPolMix arena)` state `g` relates to `r : RefState` iff `r.net` is well-formed
    and `g` drains via a genuine finite silent `Trace` of BipolarAF manager steps (`S1`–`S6`)
    to the exact post-absorption POL_MIX Dynamic-Stack graph `candW2CompDecode arena r`! -/
def CandW2CompRelated (arena : StackArena) (r : RefState) (g : Live (candW2CompPolMix arena)) : Prop :=
  r.net.WellFormed nativeSignature [.neg] ∧
  ∃ (cs : List Charge) (g0 : Live (candW2CompPolMix arena)),
    Trace (LiveFire (candW2CompPolMix arena)) cs g g0 ∧
    cs.filterMap Charge.commit = [] ∧
    g0.val = graphOf (candW2CompDecode arena r)

/-- **Non-trivial Commit-Site Correspondence (`CandW2CompCorresponds`)**:
    Witnesses that commit step `g →_c h` commutes across the silent BipolarAF drain
    `cs : g →*_silent g0` to the matching native commit `g0 →_c h0` at `candW2CompDecode arena r`
    carrying `e.action`, with `h` silently draining to `h0`. -/
def CandW2CompCorresponds (arena : StackArena) (r : RefState) (g : Live (candW2CompPolMix arena))
    (c : Charge) (h : Live (candW2CompPolMix arena)) (e : Frame) : Prop :=
  c.commit = some e.action ∧
  ∃ (cs : List Charge) (g0 : Live (candW2CompPolMix arena)) (cs' : List Charge) (h0 : Live (candW2CompPolMix arena)),
    Trace (LiveFire (candW2CompPolMix arena)) cs g g0 ∧ cs.filterMap Charge.commit = [] ∧
    g0.val = graphOf (candW2CompDecode arena r) ∧
    LiveFire (candW2CompPolMix arena) g0 c h0 ∧
    Trace (LiveFire (candW2CompPolMix arena)) cs' h h0 ∧ cs'.filterMap Charge.commit = []

private theorem no_silent_step_from_decode {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {g0 h : Live (candW2CompPolMix arena)} {c : Charge}
    (hg0 : g0.val = graphOf (candW2CompDecode arena r))
    (step : LiveFire (candW2CompPolMix arena) g0 c h) (hSil : c.commit = none) : False := by
  have wf0 := wellFormed_coreMap (M := CandW2CompPolMixMgr) wfR (candW2CompFixedRecords arena r)
  obtain ⟨gx, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
    (show Fire (candW2CompPolMix arena).toMachine (graphOf (candW2CompDecode arena r)) c h.val from hg0 ▸ step)
  cases hx with
  | @fire i j a b patch hAct hRule =>
    obtain ⟨⟨i', tA⟩, _, hEqA⟩ := List.mem_map.mp hAct.2.1
    obtain ⟨⟨j', tB⟩, _, hEqB⟩ := List.mem_map.mp hAct.2.2.1
    cases hEqA; cases hEqB
    change (candW2CompPolMixRule arena) (.core tA (candW2CompFixedRecords arena r i tA)) (.core tB (candW2CompFixedRecords arena r j tB)) = some patch at hRule
    unfold candW2CompPolMixRule at hRule
    dsimp only at hRule
    split at hRule
    · simp at hRule
    · cases hnat : nativeRhs (compPolMixDecision (candW2CompFixedRecords arena r i tA) (candW2CompFixedRecords arena r j tB)) tA tB with
      | none => simp [hnat] at hRule
      | some base =>
        simp [hnat] at hRule
        subst hRule
        simp at hSil

private theorem push_silent_across_drain {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {cs : List Charge} {g g0 : Live (candW2CompPolMix arena)}
    (hTr : Trace (LiveFire (candW2CompPolMix arena)) cs g g0)
    (hSil : cs.filterMap Charge.commit = [])
    (hg0 : g0.val = graphOf (candW2CompDecode arena r))
    {c : Charge} {h : Live (candW2CompPolMix arena)}
    (step : LiveFire (candW2CompPolMix arena) g c h) (hcSil : c.commit = none) :
    ∃ cs', Trace (LiveFire (candW2CompPolMix arena)) cs' h g0 ∧ cs'.filterMap Charge.commit = [] := by
  induction hTr generalizing h with
  | nil =>
    exact (no_silent_step_from_decode wfR hg0 step hcSil).elim
  | @cons a c1 b cs1 _ step1 rest ih =>
    have hc1Sil : c1.commit = none := by
      cases hc1 : c1.commit with
      | none => rfl
      | some act => simp [hc1] at hSil
    have hSil1 : cs1.filterMap Charge.commit = [] := by
      simpa [hc1Sil] using hSil
    rcases PhysicalSquare.charged (ContractSquare.commutes _ [.neg]) step1 step with
      ⟨rfl, _⟩ | ⟨z, hbz, hhz⟩
    · exact ⟨cs1, rest, hSil1⟩
    · obtain ⟨cs', hTrZ, hSilZ⟩ := ih hSil1 hg0 hbz
      exact ⟨c1 :: cs', .cons hhz hTrZ, by simp [hc1Sil, hSilZ]⟩

private theorem commit_step_from_decode {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {g0 h : Live (candW2CompPolMix arena)} {c : Charge}
    (hg0 : g0.val = graphOf (candW2CompDecode arena r))
    (step : LiveFire (candW2CompPolMix arena) g0 c h) {act : Action} (_hCom : c.commit = some act) :
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧
      RefFire (arenaOracle arena) r e s ∧
      CandW2CompRelated arena s h := by
  have wf0 := wellFormed_coreMap (M := CandW2CompPolMixMgr) wfR (candW2CompFixedRecords arena r)
  obtain ⟨gx, hx, hex⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
    (show Fire (candW2CompPolMix arena).toMachine (graphOf (candW2CompDecode arena r)) c h.val from hg0 ▸ step)
  cases hx with
  | @fire i j a b patch hAct hRule =>
    obtain ⟨⟨i', tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
    obtain ⟨⟨j', tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
    cases hEqA; cases hEqB
    have hActN : ActiveAt nativeSignature r.net i j tA tB :=
      ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    have haP : tA.principal = .pos := hAct.2.2.2.1
    have hbN : tB.principal = .neg := hAct.2.2.2.2.1
    have hcond : (tA.principal != .pos || tB.principal != .neg) = false := by simp [haP, hbN]
    change (candW2CompPolMixRule arena) (.core tA (candW2CompFixedRecords arena r i tA)) (.core tB (candW2CompFixedRecords arena r j tB)) = some patch at hRule
    unfold candW2CompPolMixRule at hRule
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hRule
    let same := compPolMixDecision (candW2CompFixedRecords arena r i tA) (candW2CompFixedRecords arena r j tB)
    cases hnat : nativeRhs same tA tB with
    | none => simp [same, hnat] at hRule
    | some base =>
      simp only [same, hnat, Option.some.injEq] at hRule
      subst hRule
      have hSameEq : same = (arenaOracle arena) r i j ∨ ¬ (tA = .dupPos ∧ tB = .dupNeg) := by
        by_cases hfan : tA = .dupPos ∧ tB = .dupNeg
        · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
        · exact .inr hfan
      have hNatOr : nativeRhs ((arenaOracle arena) r i j) tA tB = some base := by
        rcases hSameEq with hEq | hNotFan
        · rw [← hEq]; exact hnat
        · rw [nativeRhs_off_fan_eq tA tB hNotFan ((arenaOracle arena) r i j) same]; exact hnat
      have hActEq : actionOf tA tB same = actionOf tA tB ((arenaOracle arena) r i j) := by
        rcases hSameEq with hEq | hNotFan
        · rw [hEq]
        · unfold actionOf
          have hf : (tA == .dupPos && tB == .dupNeg) = false := by
            cases tA <;> cases tB <;> first | rfl | exact False.elim (hNotFan ⟨rfl, rfl⟩)
          simp [hf]
      have hRef : RefFire (arenaOracle arena) r (frameOf (arenaOracle arena) r i j tA tB)
          ⟨contract nativeSignature r.net i j tA tB base, frameOf (arenaOracle arena) r i j tA tB :: r.past⟩ :=
        RefFire.fire hActN hNatOr
      obtain ⟨cs, gs, hTr, hSil, hgs⟩ :=
        candW2CompDecode_drain_post_commit wfR hActN hNatOr h hex.symm
      have wfS : (contract nativeSignature r.net i j tA tB base).WellFormed nativeSignature [.neg] :=
        contract_wellFormed wfR hActN (nativeRhs_valid tA tB ((arenaOracle arena) r i j) base hNatOr)
      exact ⟨frameOf (arenaOracle arena) r i j tA tB, _, congrArg some hActEq, hRef, ⟨wfS, cs, gs, hTr, hSil, hgs⟩⟩

private theorem push_commit_across_drain {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {cs : List Charge} {g g0 : Live (candW2CompPolMix arena)}
    (hTr : Trace (LiveFire (candW2CompPolMix arena)) cs g g0)
    (hSil : cs.filterMap Charge.commit = [])
    (hg0 : g0.val = graphOf (candW2CompDecode arena r))
    {c : Charge} {h : Live (candW2CompPolMix arena)}
    (step : LiveFire (candW2CompPolMix arena) g c h) {act : Action} (hCom : c.commit = some act) :
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧
      CandW2CompCorresponds arena r g c h e ∧
      RefFire (arenaOracle arena) r e s ∧
      CandW2CompRelated arena s h := by
  induction hTr generalizing h with
  | nil =>
    obtain ⟨e, s, hActEq, hRef, hRelS⟩ := commit_step_from_decode wfR hg0 step hCom
    exact ⟨e, s, hActEq, ⟨hActEq, [], _, [], h, .nil, rfl, hg0, step, .nil, rfl⟩, hRef, hRelS⟩
  | @cons a c1 b cs1 _ step1 rest ih =>
    have hc1Sil : c1.commit = none := by
      cases hc1 : c1.commit with
      | none => rfl
      | some a1 => simp [hc1] at hSil
    have hSil1 : cs1.filterMap Charge.commit = [] := by
      simpa [hc1Sil] using hSil
    rcases PhysicalSquare.charged (ContractSquare.commutes _ [.neg]) step1 step with
      ⟨_, hEqC⟩ | ⟨z, hbz, hhz⟩
    · rw [← hEqC, hc1Sil] at hCom; cases hCom
    · obtain ⟨e, s, hActEq, hCorr, hRef, hRelS⟩ := ih hSil1 hg0 hbz
      rcases hCorr with ⟨_, csA, g0', csB, h0', hTrA, hSilA, hg0', hFire0, hTrB, hSilB⟩
      rcases hRelS with ⟨wfS, csS, gs, hTrS, hSilS, hgs⟩
      refine ⟨e, s, hActEq,
        ⟨hActEq, c1 :: csA, g0', c1 :: csB, h0',
         .cons step1 hTrA, by simp [hc1Sil, hSilA], hg0', hFire0,
         .cons hhz hTrB, by simp [hc1Sil, hSilB]⟩,
        hRef,
        ⟨wfS, c1 :: csS, gs, .cons hhz hTrS, by simp [hc1Sil, hSilS], hgs⟩⟩

/-- **Exact Observation Equivalence (`candW2Comp_observe`)**:
    At any terminal state `g` related to `r`, `readsDecorated g.val v ↔ ReadsRoot r.net v`. -/
theorem candW2Comp_observe {arena : StackArena} {r : RefState} {g : Live (candW2CompPolMix arena)}
    (rel : CandW2CompRelated arena r g) (stop : Terminal (RunStep (candW2CompPolMix arena)) g) (v : Term) :
    readsDecorated g.val v ↔ ReadsRoot r.net v := by
  rcases rel with ⟨_, cs, g0, hTr, _, hg0⟩
  have hEq : g = g0 := by
    cases hTr with
    | nil => rfl
    | cons step _ => exact (stop _ ⟨_, step⟩).elim
  subst hEq
  rw [hg0]
  constructor
  · rintro ⟨raw, base, hGr, hDec, hRead⟩
    have hMC0 : managerCount raw = 0 :=
      (managerCount_eq_of_graphOf hGr).trans (managerCount_candW2CompDecode arena r)
    cases hDec with
    | core lbl =>
      have hEraseRaw : (Net.mk (base.nodes.map fun (i, a) => (i, Cell.core a (lbl i a))) base.wires).mapLabels eraseCoreTag = base := by
        rcases base with ⟨ns, ws⟩
        unfold Net.mapLabels; simp only [List.map_map, Net.mk.injEq, and_true]
        exact list_map_eq_self fun ⟨_, _⟩ _ => rfl
      have hGrBase : graphOf base = graphOf r.net := by
        rw [← hEraseRaw, ← candW2CompDecode_erase arena r]
        exact graphOf_mapLabels_eq eraseCoreTag hGr
      change GraphReadsRoot (graphOf r.net) v
      rw [← hGrBase]
      exact hRead
    | insert _ _ _ _ _ _ _ _ _ _ _ =>
      unfold subdivide managerCount at hMC0
      simp at hMC0
  · intro hRead
    exact ⟨candW2CompDecode arena r, r.net, rfl, EdgeDecoration.core (candW2CompFixedRecords arena r), hRead⟩

end ArenaDrain

/-- **MAIN UPGRADED REFINEMENT THEOREM (`candW2CompPolMix_full_refinement_10_of_10`)**:
    Discharges ALL `10/10` obligations of upstream
    `S8S10.Refinement (arenaOracle arena) (candW2CompPolMix arena) readsDecorated bareReferenceObservation`
    for the live compressed-handle Thompson-$F^+$ + BipolarAF machine (WITH active non-zero silent
    manager firing)! -/
def candW2CompPolMix_full_refinement_10_of_10 (arena : StackArena) :
    S8S10.Refinement (arenaOracle arena) (candW2CompPolMix arena) readsDecorated bareReferenceObservation where
  enabled := candW2CompPolMix_enabledTotal arena
  wiring g := g.has_wellFormed
  related := CandW2CompRelated arena
  corresponds := CandW2CompCorresponds arena
  initial A t ht :=
    ⟨compileRoot_wellFormed A t ht, [], start (candW2CompPolMix arena) A t ht, .nil, rfl,
      congrArg graphOf (candW2CompDecode_initial arena A t).symm⟩
  forward := by
    intro r g c h rel step
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    cases hCom : c.commit with
    | none =>
      obtain ⟨cs', hTr', hSil'⟩ := push_silent_across_drain (arena := arena) wfR hTr hSil hg0 step hCom
      exact .inl ⟨rfl, ⟨wfR, cs', g0, hTr', hSil', hg0⟩⟩
    | some act =>
      have hPush := push_commit_across_drain (arena := arena) wfR hTr hSil hg0 step hCom
      rw [hCom] at hPush
      exact .inr hPush
  replay := by
    intro r e s g rel refStep
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    obtain ⟨c, m1, csD, gs, hLive, hCom, hTrD, hSilD, hgs⟩ :=
      candW2CompDecode_commit_drain (arena := arena) wfR refStep g0 hg0
    have wfS : s.net.WellFormed nativeSignature [.neg] := by
      cases refStep with
      | @fire i j a b rhs hAct hnat =>
        exact contract_wellFormed wfR hAct (nativeRhs_valid a b (arenaOracle arena r i j) rhs hnat)
    exact ⟨cs, g0, c, m1, hTr, hSil, ⟨wfR, [], g0, .nil, rfl, hg0⟩, hLive, hCom,
      ⟨hCom, [], g0, [], m1, .nil, rfl, hg0, hLive, .nil, rfl⟩,
      ⟨wfS, csD, gs, hTrD, hSilD, hgs⟩⟩
  finish := by
    intro r g rel stopR
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    have hClearR : NoActivePair nativeSignature r.net := (ref_terminal_iff (arenaOracle arena) r).mp stopR
    have hStop0 : Terminal (RunStep (candW2CompPolMix arena)) g0 := by
      rintro h ⟨c, step⟩
      have wf0 := wellFormed_coreMap (M := CandW2CompPolMixMgr) wfR (candW2CompFixedRecords arena r)
      obtain ⟨_, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
        (show Fire (candW2CompPolMix arena).toMachine (graphOf (candW2CompDecode arena r)) c h.val from hg0 ▸ step)
      cases hx with
      | @fire i j a b _ hAct _ =>
        obtain ⟨⟨i', tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
        obtain ⟨⟨j', tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
        cases hEqA; cases hEqB
        exact hClearR i j tA tB ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    exact ⟨cs, g0, hTr, hSil, ⟨wfR, [], g0, .nil, rfl, hg0⟩, hStop0⟩
  observe := candW2Comp_observe (arena := arena)
  diamond := PhysicalSquare.diamond
    (ContractSquare.commutes (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) [.neg])

/-- **COMBINED UNCONDITIONAL `B2 (4,6,21)` + `B5-W2` `LogWidthRAM` + `NearLinearRAM (c = 1)` +
    `10/10` REFINEMENT PACKAGE (`candW2CompPolMix_unconditional_b2_b5_refinement`)**:
    Strictly upgrades Track 31G from cubic `PolyRAM (k = 3)` to UNCONDITIONAL `LogWidthRAM` and
    `NearLinearRAM (c = 1)`! -/
theorem candW2CompPolMix_unconditional_b2_b5_refinement (arena : StackArena) :
    CostBound (arenaOracle arena) (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) ∧
    LinearAmortized (arenaOracle arena) (candW2CompPolMix arena) ∧
    LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
    NearLinearRAM (arenaOracle arena) (candW2CompPolMix arena) candW2CompPolMixCostModel := by
  have hCost : CostBound (arenaOracle arena) (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) :=
    (candW2CompPolMix_prefixCert arena).costBound (candW2CompPolMix_full_refinement_10_of_10 arena)
  have hLin : LinearAmortized (arenaOracle arena) (candW2CompPolMix arena) :=
    ⟨21, hCost.weaken (fun n u => by unfold Cost.linear; omega)⟩
  have hLog := candW2CompPolMix_logWidthRAM arena
  have hNL := candW2CompPolMix_nearLinearRAM arena (candW2CompPolMix_full_refinement_10_of_10 arena)
  exact ⟨hCost, hLin, hLog, hNL⟩

/-- **Oracle Transport Theorem**: Transfers `10/10` `S8S10.Refinement`, `CostBound (5n + 21u)`,
    `LogWidthRAM`, and `NearLinearRAM (c = 1)` to any oracle agreeing on runs! -/
theorem candW2CompPolMix_transport_of_oracle_agree (arena : StackArena) {other : Oracle}
    (hAgree : OracleTransport.AgreeOnRuns (arenaOracle arena) other) :
    Nonempty (S8S10.Refinement other (candW2CompPolMix arena) readsDecorated bareReferenceObservation) ∧
    CostBound other (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) ∧
    LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
    NearLinearRAM other (candW2CompPolMix arena) candW2CompPolMixCostModel := by
  let sim0 := candW2CompPolMix_full_refinement_10_of_10 arena
  let simOther : S8S10.Refinement other (candW2CompPolMix arena) readsDecorated bareReferenceObservation :=
    { enabled := sim0.enabled
      wiring := sim0.wiring
      related r g := sim0.related r g ∧ ∃ A t k, t.Closed ∧ Steps (RefStep (arenaOracle arena)) k (refInit A t) r
      corresponds := sim0.corresponds
      initial A t ct := ⟨sim0.initial A t ct, A, t, 0, ct, .nil⟩
      forward := by
        rintro r g c h ⟨rel, A, t, k, ct, pre⟩ step
        rcases sim0.forward rel step with silent | ⟨f, u, paid, site, e, after⟩
        · exact .inl ⟨silent.1, silent.2, A, t, k, ct, pre⟩
        · have e' : RefFire other r f u :=
            OracleTransport.fire e other (fun p n live => (hAgree ct pre p n live).symm)
          exact .inr ⟨f, u, paid, site, e', after, A, t, k + 1, ct, pre.snoc ⟨_, e⟩⟩
      replay := by
        rintro r f u g ⟨rel, A, t, k, ct, pre⟩ otherEdge
        have edge : RefFire (arenaOracle arena) r f u :=
          OracleTransport.fire otherEdge (arenaOracle arena) (hAgree ct pre)
        obtain ⟨cs, m, c, h, path, silent, mid, step, paid, site, after⟩ := sim0.replay rel edge
        exact ⟨cs, m, c, h, path, silent, ⟨mid, A, t, k, ct, pre⟩, step, paid, site, after,
          A, t, k + 1, ct, pre.snoc ⟨_, edge⟩⟩
      finish := by
        rintro r g ⟨rel, A, t, k, ct, pre⟩ stop
        have stop0 : Terminal (RefStep (arenaOracle arena)) r :=
          (ref_terminal_iff (arenaOracle arena) r).mpr ((ref_terminal_iff other r).mp stop)
        obtain ⟨cs, h, path, silent, after, done_⟩ := sim0.finish rel stop0
        exact ⟨cs, h, path, silent, ⟨after, A, t, k, ct, pre⟩, done_⟩
      observe := fun h => sim0.observe h.1
      diamond := sim0.diamond }
  have hCost := (candW2CompPolMix_prefixCert arena).costBound simOther
  have hLog := candW2CompPolMix_logWidthRAM arena
  have hNL := candW2CompPolMix_nearLinearRAM arena simOther
  exact ⟨⟨simOther⟩, hCost, hLog, hNL⟩

end S8S10.CompPolMixBridge.Refinement


/-! ============================================================================
    PART 5 — Uniform-Constant Online Arena-Backed `NearLinearRAM (c = 1)` Replay,
             Live BipolarAF Manager-Balance Lower Bounds, & Concrete UTLC Suite
             (`C2 C2 → C4`, `C2 C3 → C9`, `C3 C2 → C8`, `Omega` 30-Step, `selfId`,
              Universal `Separated`, Universal `LampingCommCriterion.Covered`)
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.CanonicalAgreements

open S8S10
open S8S10.Schedule
open S8S10.PortOrigin
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.CompPolMixBridge.Helpers
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement

/-! ### 5.1 Live BipolarAF Manager-Balance Lower Bound & Uniform `NearLinearRAM (c = 1)` Replay -/

def graphManagerCount : Graph CandW2CompPolMixCell → Nat :=
  Quot.lift managerCount (fun _ _ p => managerCount_presentation p)

private def cellIsMgr : CandW2CompPolMixCell → Nat
  | .core _ _ => 0
  | .manager _ _ => 1

private theorem netWeight_cellIsMgr_eq_managerCount (g : Net CandW2CompPolMixCell) :
    netWeight cellIsMgr g = managerCount g := by
  rcases g with ⟨ns, ws⟩
  unfold netWeight managerCount; dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, c⟩
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases c with
    | core _ _ => simp only [cellIsMgr, Bool.false_eq_true, ↓reduceIte]; omega
    | manager _ _ => simp only [cellIsMgr, ↓reduceIte]; omega

private theorem managerCount_coreMap_zero (f : Nat → Tag → CandW2CompressedPolMixRecord) (base : Net Tag) :
    managerCount (⟨base.nodes.map (fun (k, t) => (k, (Cell.core t (f k t) : CandW2CompPolMixCell))), base.wires⟩ : Net CandW2CompPolMixCell) = 0 := by
  unfold managerCount; dsimp only
  induction base.nodes with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨_, _⟩; simp [ih]

private theorem managerCount_attach_succ (k : Nat) (o : Polarity) (m : CandW2CompPolMixMgr)
    (g : Net CandW2CompPolMixCell) :
    managerCount (attachCoreMgr k o m g) = 1 + managerCount g := by
  unfold attachCoreMgr managerCount; simp [Nat.add_comm]

private theorem managerCount_optAttach_ge (k : Nat) (o : Polarity) (om : Option CandW2CompPolMixMgr)
    (g : Net CandW2CompPolMixCell) :
    managerCount g ≤ managerCount (optAttachCoreMgr k o om g) := by
  cases om with
  | none => exact Nat.le_refl _
  | some m => rw [optAttachCoreMgr, managerCount_attach_succ]; omega

theorem candW2CompPolMix_fire_manager_balance {arena : StackArena}
    {g h : Live (candW2CompPolMix arena)} {c : Charge}
    (step : LiveFire (candW2CompPolMix arena) g c h) :
    (if c.commit.isNone then 2 else 0) + graphManagerCount g.val +
        (if c.commit == some ⟨.lam, .dupNeg, none⟩ then 2 else 0) +
        (if c.commit == some ⟨.dupPos, .dupNeg, some false⟩ then 2 else 0) ≤
      graphManagerCount h.val + 2 * (if c.commit.isNone then 2 else 0) := by
  have hnd := live_nodesNodup g
  rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
  change Fire (candW2CompPolMix arena).toMachine gv c hv at step
  change graphNodesNodup gv at hnd
  cases step with
  | @fire raw i j a b patch enabled choice =>
    change (raw.nodes.map Prod.fst).Nodup at hnd
    have hCon := netWeight_contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr)
      cellIsMgr (rhs := patch.rhs) hnd enabled
    rw [netWeight_cellIsMgr_eq_managerCount, netWeight_cellIsMgr_eq_managerCount,
      netWeight_cellIsMgr_eq_managerCount] at hCon
    change (if patch.commit.isNone then 2 else 0) + managerCount raw +
        (if patch.commit == some ⟨.lam, .dupNeg, none⟩ then 2 else 0) +
        (if patch.commit == some ⟨.dupPos, .dupNeg, some false⟩ then 2 else 0) ≤
      managerCount (contract (cellSignature CandW2CompressedPolMixRecord CandW2CompPolMixMgr) raw i j a b patch.rhs) +
        2 * (if patch.commit.isNone then 2 else 0)
    have hCellLe : cellIsMgr a + cellIsMgr b ≤ 2 := by cases a <;> cases b <;> simp [cellIsMgr]
    change candW2CompPolMixRule arena a b = some patch at choice
    cases a with
    | manager sA mA =>
      cases sA with
      | neg => simp [candW2CompPolMixRule] at choice
      | pos =>
        cases b with
        | manager sB mB =>
          cases sB with
          | pos => simp [candW2CompPolMixRule] at choice
          | neg =>
            simp only [candW2CompPolMixRule, Option.some.injEq] at choice; subst choice
            dsimp only at hCon ⊢
            have h1 : ((none : Option Action) == some ⟨.lam, .dupNeg, none⟩) = false := rfl
            have h2 : ((none : Option Action) == some ⟨.dupPos, .dupNeg, some false⟩) = false := rfl
            rw [h1, h2]; simp only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte]; omega
        | core tagB rB =>
          by_cases hb : tagB.principal = .neg
          · have hne : (tagB.principal != .neg) = false := by simp [hb]
            simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at choice
            subst choice
            dsimp only at hCon ⊢
            have h1 : ((none : Option Action) == some ⟨.lam, .dupNeg, none⟩) = false := rfl
            have h2 : ((none : Option Action) == some ⟨.dupPos, .dupNeg, some false⟩) = false := rfl
            rw [h1, h2]; simp only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte]; omega
          · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
            simp [candW2CompPolMixRule, hne] at choice
    | core tagA rA =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2CompPolMixRule] at choice
        | neg =>
          by_cases ha : tagA.principal = .pos
          · have hne : (tagA.principal != .pos) = false := by simp [ha]
            simp only [candW2CompPolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at choice
            subst choice
            dsimp only at hCon ⊢
            have h1 : ((none : Option Action) == some ⟨.lam, .dupNeg, none⟩) = false := rfl
            have h2 : ((none : Option Action) == some ⟨.dupPos, .dupNeg, some false⟩) = false := rfl
            rw [h1, h2]; simp only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte]; omega
          · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
            simp [candW2CompPolMixRule, hne] at choice
      | core tagB rB =>
        by_cases ha : tagA.principal = .pos
        · by_cases hb : tagB.principal = .neg
          · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
            simp only [candW2CompPolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at choice
            cases hnat : nativeRhs (compPolMixDecision rA rB) tagA tagB with
            | none => simp [hnat] at choice
            | some base =>
              simp only [hnat, Option.some.injEq] at choice; subst choice
              dsimp only at hCon ⊢
              have hA0 : cellIsMgr (.core tagA rA) = 0 := rfl
              have hB0 : cellIsMgr (.core tagB rB) = 0 := rfl
              rw [hA0, hB0] at hCon
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              by_cases hLD : tagA = .lam ∧ tagB = .dupNeg
              · rcases hLD with ⟨rfl, rfl⟩
                have hAct : actionOf .lam .dupNeg (compPolMixDecision rA rB) = ⟨.lam, .dupNeg, none⟩ := rfl
                have hne : (some (⟨.lam, .dupNeg, none⟩ : Action) == some ⟨.dupPos, .dupNeg, some false⟩) = false := rfl
                have hMC : 2 ≤ managerCount (decorateCommitRhs .lam .dupNeg (compPolMixDecision rA rB) rA rB base) := by
                  unfold decorateCommitRhs
                  have hm2 : (emittedCoreMgr .lam .dupNeg (compPolMixDecision rA rB) rA rB 2).isSome = true := by
                    cases h : rB.acc0 <;> simp [emittedCoreMgr, h]
                  have hm3 : (emittedCoreMgr .lam .dupNeg (compPolMixDecision rA rB) rA rB 3).isSome = true := by
                    cases h : rB.acc0 <;> simp [emittedCoreMgr, h]
                  cases h2 : emittedCoreMgr .lam .dupNeg (compPolMixDecision rA rB) rA rB 2 with
                  | none => simp [h2] at hm2
                  | some m2 =>
                    cases h3 : emittedCoreMgr .lam .dupNeg (compPolMixDecision rA rB) rA rB 3 with
                    | none => simp [h3] at hm3
                    | some m3 =>
                      simp only [optAttachCoreMgr, managerCount_attach_succ]; omega
                rw [hAct, hne]; simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; omega
              · by_cases hDD : tagA = .dupPos ∧ tagB = .dupNeg ∧ compPolMixDecision rA rB = false
                · rcases hDD with ⟨rfl, rfl, hF⟩
                  rw [hF] at hCon ⊢
                  have hAct : actionOf .dupPos .dupNeg false = ⟨.dupPos, .dupNeg, some false⟩ := rfl
                  have hne : (some (⟨.dupPos, .dupNeg, some false⟩ : Action) == some ⟨.lam, .dupNeg, none⟩) = false := rfl
                  have hMC : 2 ≤ managerCount (decorateCommitRhs .dupPos .dupNeg false rA rB base) := by
                    unfold decorateCommitRhs
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have h3 := managerCount_optAttach_ge 3 .neg (emittedCoreMgr .dupPos .dupNeg false rA rB 3)
                    have h2 := managerCount_optAttach_ge 2 .neg (emittedCoreMgr .dupPos .dupNeg false rA rB 2)
                    have h01 : 2 ≤ managerCount (optAttachCoreMgr 1 .pos (emittedCoreMgr .dupPos .dupNeg false rA rB 1)
                        (optAttachCoreMgr 0 .pos (emittedCoreMgr .dupPos .dupNeg false rA rB 0)
                          ⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rA rB k t))), base.wires⟩)) := by
                      have e0 : emittedCoreMgr .dupPos .dupNeg false rA rB 0 = some (.afR false true (.pushBit false) rB.scopeHandle) := rfl
                      have e1 : emittedCoreMgr .dupPos .dupNeg false rA rB 1 = some (.afR false true (.pushBit true) rB.scopeHandle) := rfl
                      rw [e0, e1]; simp only [optAttachCoreMgr, managerCount_attach_succ]; omega
                    have := Nat.le_trans h01 (Nat.le_trans (h2 _) (h3 _))
                    exact this
                  rw [hAct, hne]; simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; omega
                · have hNotLD : (some (actionOf tagA tagB (compPolMixDecision rA rB)) == some ⟨.lam, .dupNeg, none⟩) = false := by
                    rw [beq_eq_false_iff_ne]; intro heq
                    simp only [Option.some.injEq, actionOf, Action.mk.injEq] at heq
                    exact hLD ⟨heq.1, heq.2.1⟩
                  have hNotDD : (some (actionOf tagA tagB (compPolMixDecision rA rB)) == some ⟨.dupPos, .dupNeg, some false⟩) = false := by
                    rw [beq_eq_false_iff_ne]; intro heq
                    simp only [Option.some.injEq, actionOf, Action.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl, hp⟩
                    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hp
                    exact hDD ⟨rfl, rfl, hp⟩
                  rw [hNotLD, hNotDD]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
              cases hp : tagB.principal <;> simp_all
            simp [candW2CompPolMixRule, hcond] at choice
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagA.principal <;> simp_all
          simp [candW2CompPolMixRule, hcond] at choice

theorem candW2CompPolMix_trace_silent_lower_bound {arena : StackArena}
    {cs : List Charge} {g h : Live (candW2CompPolMix arena)}
    (path : Trace (LiveFire (candW2CompPolMix arena)) cs g h) :
    graphManagerCount g.val +
        2 * cs.countP (fun c => c.commit == some ⟨.lam, .dupNeg, none⟩) +
        2 * cs.countP (fun c => c.commit == some ⟨.dupPos, .dupNeg, some false⟩) ≤
      graphManagerCount h.val + 2 * silentCount cs := by
  induction path with
  | nil => simp [silentCount]
  | @cons g c mid rest h step _ ih =>
    have hB := candW2CompPolMix_fire_manager_balance step
    have hSil : silentCount (c :: rest) = (if c.commit.isNone then 1 else 0) + silentCount rest := by
      unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]
    have hC1 : (c :: rest).countP (fun x => x.commit == some ⟨.lam, .dupNeg, none⟩) =
        (if c.commit == some ⟨.lam, .dupNeg, none⟩ then 1 else 0) +
          rest.countP (fun x => x.commit == some ⟨.lam, .dupNeg, none⟩) := by
      simp [List.countP_cons, Nat.add_comm]
    have hC2 : (c :: rest).countP (fun x => x.commit == some ⟨.dupPos, .dupNeg, some false⟩) =
        (if c.commit == some ⟨.dupPos, .dupNeg, some false⟩ then 1 else 0) +
          rest.countP (fun x => x.commit == some ⟨.dupPos, .dupNeg, some false⟩) := by
      simp [List.countP_cons, Nat.add_comm]
    rw [hSil, hC1, hC2]
    split at hB <;> split at hB <;> split at hB <;> simp_all <;> omega

private theorem countP_commit_eq_filterMap (a : Action) (cs : List Charge) :
    cs.countP (fun c => c.commit == some a) = (cs.filterMap Charge.commit).countP (fun x => x == a) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases hc : c.commit with
    | none => simp [hc, ih]
    | some x =>
      by_cases h : x = a
      · subst h; simp [hc, ih]
      · have hne1 : (some x == some a) = false := by simp [beq_eq_false_iff_ne, h]
        have hne2 : (x == a) = false := by simp [beq_eq_false_iff_ne, h]
        simp [hc, hne1, hne2, ih]

private theorem candW2CompPolMix_replay_from_decode {arena : StackArena} {fs : List Frame} {r z : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (tr : Trace (RefFire (arenaOracle arena)) fs r z)
    (gr : Live (candW2CompPolMix arena)) (hgr : gr.val = graphOf (candW2CompDecode arena r)) :
    ∃ (cs : List Charge) (gz : Live (candW2CompPolMix arena)),
      Trace (LiveFire (candW2CompPolMix arena)) cs gr gz ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧
      gz.val = graphOf (candW2CompDecode arena z) := by
  induction tr generalizing gr with
  | nil => exact ⟨[], gr, .nil, rfl, hgr⟩
  | @cons r1 e r2 fs1 z1 step rest ih =>
    obtain ⟨c, m1, cs1, gs1, hLive, hCom, hTr1, hSil1, hgs1⟩ :=
      candW2CompDecode_commit_drain (arena := arena) wfR step gr hgr
    have wf2 : r2.net.WellFormed nativeSignature [.neg] := by
      cases step with
      | @fire i j a b rhs hAct hnat =>
        exact contract_wellFormed wfR hAct (nativeRhs_valid a b (arenaOracle arena r1 i j) rhs hnat)
    obtain ⟨cs2, gz, hTr2, hCom2, hgz⟩ := ih wf2 gs1 hgs1
    have hFM : (c :: (cs1 ++ cs2)).filterMap Charge.commit = e.action :: fs1.map Frame.action := by
      simp only [List.filterMap_cons, hCom]
      have hApp : ∀ xs : List Charge, (xs ++ cs2).filterMap Charge.commit =
          xs.filterMap Charge.commit ++ cs2.filterMap Charge.commit := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ihs =>
          simp only [List.cons_append, List.filterMap_cons]
          cases x.commit with
          | none => exact ihs
          | some _ => exact congrArg (List.cons _) ihs
      rw [hApp cs1, hSil1, List.nil_append, hCom2]
    exact ⟨c :: (cs1 ++ cs2), gz, .cons hLive (hTr1.append hTr2), hFM, hgz⟩

/-- **UNIFORM-CONSTANT (`c_w = 300, C = 22800, c = 1`) ONLINE ARENA-BACKED `NearLinearRAM` REPLAY**:
    For EVERY closed UTLC term `(A, t)` and EVERY finite `compPolMixOracle` (= Track 31G `polMixOracle31G`!)
    trace `tr` of `u = fs.length` commits ending at `z`:
    Letting `arena := (candW2CompRecords z).1`:
    1. `arena.WellFormed ∧ arena.nodes.length ≤ 2 + 4 * u` (strictly `O(u)` handles!),
    2. `candW2CompPolMix arena` executes an exact live measured trace `hcs` replaying `tr`,
    3. `#(lam×dupNeg) + #(COMM) ≤ silentCount ≤ 8 * u`,
    4. **UNIFORM `LogWidthRAM (c_w = 300)`**: `peakBits ... hcs ≤ 300 * (Nat.log2 (2 + n + u) + 1)`!,
    5. **UNIFORM `NearLinearRAM (C = 22800, c = 1)`**: `HardwareCost.work ... hcs ≤ nearLinearBound 22800 1 n u`! -/
theorem candW2CompPolMix_uniform_nearLinear_polMix_replay {A : Placement} {t : Term} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire compPolMixOracle) fs (refInit A t) z) :
    let arena := (candW2CompRecords z).1
    let n := (compileRoot A t).nodes.length
    let u := fs.length
    arena.WellFormed ∧
    arena.nodes.length ≤ 2 + 4 * u ∧
    ∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) A t ct) gz ∧
      (hcs.map HardwareCharge.base).filterMap Charge.commit = fs.map Frame.action ∧
      fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) +
        fs.countP (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) ≤
          silentCount (hcs.map HardwareCharge.base) ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 8 * u ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial A t)) hcs ≤
        300 * (Nat.log2 (2 + n + u) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial A t))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial A t)) hcs ≤
        nearLinearBound 22800 1 n u ∧
      (NoActivePair nativeSignature z.net → Terminal (RunStep (candW2CompPolMix arena)) gz) ∧
      (∀ v, ReadsRoot z.net v → readsDecorated gz.val v) := by
  let arena := (candW2CompRecords z).1
  have hPast : z.past = fs.reverse := by
    simpa [refInit] using FixedReference.past_of_trace tr
  have hHist := candW2CompHistory_equiv_31G (refInitialNet z) z.past
  have hLenA : arena.nodes.length ≤ 2 + 4 * fs.length := by
    have h1 := hHist.2.1
    rw [hPast, List.length_reverse] at h1
    change (candW2CompHistory (refInitialNet z) z.past).1.nodes.length ≤ 2 + 4 * fs.length
    rw [hPast]
    exact h1
  have trArena : Trace (RefFire (arenaOracle arena)) fs (refInit A t) z :=
    trace_compPolMix_to_arenaOracle tr
  have wf0 := compileRoot_wellFormed A t ct
  have hInit : (start (candW2CompPolMix arena) A t ct).val = graphOf (candW2CompDecode arena (refInit A t)) :=
    congrArg graphOf (candW2CompDecode_initial arena A t).symm
  obtain ⟨cs, gz, hTr, hCom, hgz⟩ :=
    candW2CompPolMix_replay_from_decode wf0 trArena (start (candW2CompPolMix arena) A t ct) hInit
  obtain ⟨hcs, hMap, hTrM⟩ := trace_liftMeasured candW2CompPolMixCostModel hTr
  have hComLen : (hcs.filterMap fun e => e.base.commit).length = fs.length := by
    have h1 : (hcs.filterMap fun e => e.base.commit) = (hcs.map HardwareCharge.base).filterMap Charge.commit := by
      rw [List.filterMap_map]; rfl
    rw [h1, hMap, hCom, List.length_map]
  have hUnif := candW2CompPolMix_uniform_nearLinear_prefix ct hTrM (by rw [hComLen]; exact hLenA)
  dsimp only at hUnif
  rw [hComLen] at hUnif
  have hLB := candW2CompPolMix_trace_silent_lower_bound hTr
  have hGM0 : graphManagerCount (start (candW2CompPolMix arena) A t ct).val = 0 := by
    rw [hInit]; exact managerCount_candW2CompDecode arena (refInit A t)
  have hGMZ : graphManagerCount gz.val = 0 := by
    rw [hgz]; exact managerCount_candW2CompDecode arena z
  rw [hGM0, hGMZ, countP_commit_eq_filterMap, countP_commit_eq_filterMap, hCom] at hLB
  have hCountMap : ∀ (a : Action) (es : List Frame), (es.map Frame.action).countP (fun x => x == a) =
      es.countP (fun f => f.action == a) := by
    intro a es
    induction es with
    | nil => rfl
    | cons f es ih => simp only [List.map_cons, List.countP_cons, ih]
  rw [hCountMap, hCountMap] at hLB
  have hUB : silentCount cs ≤ 8 * fs.length := by
    have h8 := candW2CompPolMix_silent_steps_8u ct hTr
    rw [hCom, List.length_map] at h8
    exact h8
  have wfZ : z.net.WellFormed nativeSignature [.neg] := by
    have hAux : ∀ {r1 z1 : RefState} {es : List Frame},
        r1.net.WellFormed nativeSignature [.neg] →
        Trace (RefFire (arenaOracle arena)) es r1 z1 → z1.net.WellFormed nativeSignature [.neg] := by
      intro r1 z1 es wf1 tr1
      induction tr1 with
      | nil => exact wf1
      | cons step _ ih =>
        apply ih
        cases step with
        | @fire i j a b rhs hAct hnat =>
          exact contract_wellFormed wf1 hAct (nativeRhs_valid a b (arenaOracle arena _ i j) rhs hnat)
    exact hAux wf0 trArena
  have hTerm : NoActivePair nativeSignature z.net → Terminal (RunStep (candW2CompPolMix arena)) gz := by
    intro hNoAct
    rintro h ⟨c, step⟩
    have wfDec := wellFormed_coreMap (M := CandW2CompPolMixMgr) wfZ (candW2CompFixedRecords arena z)
    obtain ⟨_, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wfDec)
      (show Fire (candW2CompPolMix arena).toMachine (graphOf (candW2CompDecode arena z)) c h.val from hgz ▸ step)
    cases hx with
    | @fire i j a b _ hAct _ =>
      obtain ⟨⟨_, tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
      obtain ⟨⟨_, tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
      cases hEqA; cases hEqB
      exact hNoAct i j tA tB ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
  have hRead : ∀ v, ReadsRoot z.net v → readsDecorated gz.val v := by
    intro v hRv
    exact ⟨candW2CompDecode arena z, z.net, hgz.symm, EdgeDecoration.core (candW2CompFixedRecords arena z), hRv⟩
  refine ⟨hHist.1, hLenA, hcs, gz, hTrM, by rw [hMap]; exact hCom,
    by rw [hMap]; omega, by rw [hMap]; exact hUB, hUnif.1, hUnif.2, hTerm, hRead⟩


def idTerm : Term := .lam (.var 0)
def c22Term : Term := .app (TwoCommReadbackExample.numeral 2) (TwoCommReadbackExample.numeral 2)
def c23Term : Term := .app (TwoCommReadbackExample.numeral 2) (TwoCommReadbackExample.numeral 3)
def c32Term : Term := .app (TwoCommReadbackExample.numeral 3) (TwoCommReadbackExample.numeral 2)
def selfIdTerm : Term := .app (.lam (.app (.var 0) (.var 0))) idTerm

theorem c22Term_closed : c22Term.Closed := by
  have h2 : TwoCommReadbackExample.numeral 2 = .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) := rfl
  simp [c22Term, h2, Term.Closed, Term.Scoped]

theorem c23Term_closed : c23Term.Closed := TwoCommReadbackExample.closed

theorem c32Term_closed : c32Term.Closed := by
  have h3 : TwoCommReadbackExample.numeral 3 = .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0))))) := rfl
  have h2 : TwoCommReadbackExample.numeral 2 = .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) := rfl
  simp [c32Term, h3, h2, Term.Closed, Term.Scoped]

theorem selfIdTerm_closed : selfIdTerm.Closed := by
  simp [selfIdTerm, idTerm, Term.Closed, Term.Scoped]

theorem omega_closed : ReferenceExamples.omega.Closed := by
  simp [ReferenceExamples.omega, ReferenceExamples.dupTerm, Term.Closed, Term.Scoped]


end S8S10.CompPolMixBridge.CanonicalAgreements

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part1

open Schedule (Trace Steps Terminal MaximalRun)
open SourceTableSemantics (Reader Fires Justifies Explained)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract Halt)
open ReachableSourceReference (FrozenHalt ExpansionClosed closedInputs)
open LampingReferenceTraces (AnyFire)
open NativeReferenceCoverage (frontier remainingScopes)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceObligations (scopedResult)
open ContractWire ContractWire.Connectivity ContractWirePath
open RepresentativeFire (Names)

/-- A net has no positive fans (`DUP+`). Negative binder-tree fans (`DUP-`, as in Church numerals
    `C_4`, `C_8`, `C_9`) are permitted. -/
def NoPosFans (g : Net Tag) : Prop :=
  ∀ i, (i, Tag.dupPos) ∉ g.nodes

theorem noPosFans_of_fanFree {g : Net Tag} (hff : FanFree g) : NoPosFans g :=
  fun i h => (hff i .dupPos h).1 rfl

theorem noPosFans_of_graphOf_eq {g h : Net Tag} (heq : graphOf g = graphOf h) (hnp : NoPosFans g) :
    NoPosFans h := by
  have hpres : ∀ a b : Net Tag, Presentation a b → (NoPosFans a ↔ NoPosFans b) := by
    intro a b p
    cases p with
    | rename f inv hl hr =>
      constructor
      · intro hf id mem
        obtain ⟨⟨i, tg⟩, hi, hEq⟩ := List.mem_map.mp mem
        obtain ⟨rfl, htg⟩ := Prod.mk.inj hEq
        subst htg
        exact hf i hi
      · intro hf id mem
        exact hf (f id) (List.mem_map.mpr ⟨(id, .dupPos), mem, rfl⟩)
    | order ns _ =>
      exact ⟨fun hf id mem => hf id (ns.mem_iff.mpr mem),
             fun hf id mem => hf id (ns.mem_iff.mp mem)⟩
    | flip _ _ _ _ => exact Iff.rfl
  let P : Graph Tag → Prop := Quot.lift NoPosFans (fun a b p => propext (hpres a b p))
  have hP : P (graphOf g) := hnp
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

/-- `CoversNeeded` under `FrontCopyFanHistory.keyAt z` holds for EVERY reachable `NoPosFans`
    whole-net halt reading back `v` with `t.NormalFormOf v` (including Church numerals `C_4, C_8, C_9`
    that retain negative binder-tree fans `DUP-`!). -/
theorem coversNeeded_keyAt_of_noPosFans_readsRoot {o : Oracle} {A : Placement} {t v : Term}
    (ct : t.Closed) (nf : t.NormalFormOf v)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire o) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hnp : NoPosFans z.net)
    (hread : ReadsRoot z.net v) :
    LampingNeededCertificate.CoversNeeded ct z.net (FrontCopyFanHistory.keyAt z) := by
  obtain ⟨k, hk⟩ := hread
  have hAvail : ∀ n, (n, Tag.dupNeg) ∈ z.net.nodes → FrontCopyFanHistory.keyAt z n ≠ none := by
    intro n hn
    obtain ⟨d, hd, _⟩ := FrontCopyFanHistory.represents ct tr.steps hn (.inr rfl)
    simp [FrontCopyFanHistory.keyAt, hd]
  have hKeyed : LineageRootObservation.read z.net (FrontCopyFanHistory.keyAt z) k
      (LampingTerminalPaths.rootCursor GroupedStackOrder.Key) = some v := by
    rw [FanFreeReadback.finite_read (FrontCopyFanHistory.keyAt z) hnp hAvail]
    exact hk
  have hTerm : Terminal (RefStep o) z := (ref_terminal_iff o z).mpr stop
  have hcert : LampingTerminalPaths.Certificate t z.net (FrontCopyFanHistory.keyAt z) :=
    (LampingTerminalPaths.halt_iff (FrontCopyFanHistory.keyAt z) ct tr.steps hTerm).mpr
      ⟨v, k, hKeyed, nf⟩
  exact (LampingNeededCertificate.certificate_iff (FrontCopyFanHistory.keyAt z) ct tr.steps hTerm).mp hcert

/-- For `FanFree` terminals, `CoversNeeded` also holds directly under `LampingTerminalPaths.referenceKeys z`. -/
theorem coversNeeded_refKeys_of_fanFree_readsRoot {o : Oracle} {A : Placement} {t v : Term}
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

/-- Canonical `FanJointWitness.Cells` encoding of a boolean decision `b`. -/
def diagWitness (b : Bool) : FanJointWitness.Cells :=
  let m : Development.Mark := ⟨[], []⟩
  fun i j => some (if b then (if i == j then [(m, m)] else []) else [(m, m)])

private theorem select_diagWitness (b : Bool) : BindingChoice.select (diagWitness b) = some b := by
  cases b <;> decide

/-- Upstream `SourceTableSemantics.Reader` directly reading `FrontCopyFanHistory.compareRequests`. -/
def frontCopyReader : Reader := fun _ r p n xs rows =>
  xs = [] ∧ rows = diagWitness (FrontCopyFanHistory.compareRequests r p n)

theorem trace_compareRequests_to_fires {t : Term} {fs : List Frame} {r z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r z) :
    Trace (Fires frontCopyReader t) fs r z := by
  induction tr with
  | nil => exact .nil
  | @cons s f v _ _ edge _ ih =>
    refine .cons (SourceTableSemantics.of_justified edge fun b hPair => ?_) ih
    have hEq : FrontCopyFanHistory.compareRequests s f.positiveId f.negativeId = b :=
      SourceTableReference.recorded edge hPair
    exact ⟨[], diagWitness b, ⟨rfl, by rw [hEq]⟩, select_diagWitness b⟩

/-! ### Section 1A: Node-Bijection Helpers & History Step Equations -/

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

private theorem vertex_preserved_step {t : Term} {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) {m : Nat} {tg : Tag}
    (mem : (m, tg) ∈ r.net.nodes) (hmp : m ≠ f.positiveId) (hmn : m ≠ f.negativeId) :
    CompleteMeetingKeys.vertex t u m tg = CompleteMeetingKeys.vertex t r m tg := by
  have hinit : u.initialNet = r.initialNet := step.initialNet_eq
  have hpl : SourcePlacementRecovery.placement u = SourcePlacementRecovery.placement r := by
    simp [SourcePlacementRecovery.placement, hinit]
  rw [CompleteMeetingKeys.vertex, CompleteMeetingKeys.vertex, hinit, hpl]
  cases step with
  | @fire i j a b rhs _ _ =>
    have hlt : m < r.net.nextId := r.net.lt_nextId_of_mem mem
    simp only [frameOf] at hmp hmn
    simp only [TotalProducerHistory.extract, frameOf, if_pos hlt]
    simp [hmp, hmn, guard]

private theorem vertex_born_step {t : Term} {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) (k : Nat) (tg : Tag) :
    CompleteMeetingKeys.vertex t u (r.net.nextId + k) tg = do
      let patch ← TotalProducerHistory.rhs f.action
      guard (patch.nodes.lookup k == some tg)
      return .output f.action k
        (← CompleteMeetingKeys.vertex t r f.positiveId f.action.positive)
        (← CompleteMeetingKeys.vertex t r f.negativeId f.action.negative) := by
  have hinit : u.initialNet = r.initialNet := step.initialNet_eq
  have hpl : SourcePlacementRecovery.placement u = SourcePlacementRecovery.placement r := by
    simp [SourcePlacementRecovery.placement, hinit]
  unfold CompleteMeetingKeys.vertex
  rw [hinit, hpl]
  cases step with
  | @fire i j a b rhs _ _ =>
    have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hsub : r.net.nextId + k - r.net.nextId = k := by omega
    simp only [TotalProducerHistory.extract, frameOf, if_neg hge, hsub]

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

private theorem src_preserved_step {o : Oracle} {r u : RefState} {f : Frame} {t : Term}
    (step : RefFire o r f u) (hSrc : r.source? = some t) : u.source? = some t := by
  have hinit : u.initialNet = r.initialNet := step.initialNet_eq
  simpa [RefState.source?, hinit] using hSrc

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

/-! ### Section 1B: Enhanced Producer-Tree & Request Bisimulation (`CompareBisim`) -/

/-- Exact node-bijection bisimulation between two states reachable from `refInit A t`,
    preserving well-formedness, nodes, wires, initial fork table, `FrontCopyFanHistory.requestAt`,
    `source?`, AND `CompleteMeetingKeys.vertex` (full producer history tree!) on every live node.
    Consequently `CompareBisim` preserves BOTH physical `graphOf` AND the full decorated
    upstream `LampingPublicCriterion.retained` graph (`TerminalGraph`)! -/
structure CompareBisim (t : Term) (A : Placement) (r s : RefState) (f : Names) : Prop where
  wfR : r.net.WellFormed nativeSignature [.neg]
  wfS : s.net.WellFormed nativeSignature [.neg]
  nodes : ∀ m tg, (m, tg) ∈ r.net.nodes ↔ (f.name m, tg) ∈ s.net.nodes
  wires : ∀ x y, r.net.HasWire x y → s.net.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)
  baseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A t
  baseS : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup A t
  srcR : r.source? = some t
  srcS : s.source? = some t
  reqs : ∀ m tg, (m, tg) ∈ r.net.nodes →
    FrontCopyFanHistory.requestAt s (f.name m) = FrontCopyFanHistory.requestAt r m
  verts : ∀ m tg, (m, tg) ∈ r.net.nodes →
    CompleteMeetingKeys.vertex t s (f.name m) tg = CompleteMeetingKeys.vertex t r m tg

theorem CompareBisim.refl {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (pre : Steps (RefStep o) k (refInit A t) r) :
    CompareBisim t A r r idNames := by
  have wf := reference_wellFormed pre (compileRoot_wellFormed A t ct)
  have hBase := base_of_steps ct pre
  have hSrc := RefState.source_of_steps ct pre
  refine ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
    hBase, hBase, hSrc, hSrc, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem CompareBisim.graphOf_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : graphOf r.net = graphOf s.net :=
  IdentityOperandReduction.graph_of_forward f h.wfR h.wfS h.nodes h.wires

/-- **Key Bridge Lemma (`CompareBisim.retained_eq`)**: `CompareBisim` preserves the FULL decorated
    upstream `LampingPublicCriterion.retained` graph (`TerminalGraph`) by exact equality!
    This transfers BOTH `O2` (`ReadsRoot`) AND `O3` (`remainingScopes` / `scopedResult` /
    `reading.denotes (retained z)` / `projects`) unconditionally across all `compareRequests` schedules! -/
theorem CompareBisim.retained_eq {t : Term} {A : Placement} {r s : RefState} {f : Names}
    (h : CompareBisim t A r s f) : retained r = retained s := by
  unfold retained
  let labR : Nat → Tag → TotalProducerPolicy.Record CompiledSiteNames.Name :=
    fun i a => r.source?.bind fun src => CompleteMeetingKeys.vertex src r i a
  let labS : Nat → Tag → TotalProducerPolicy.Record CompiledSiteNames.Name :=
    fun i a => s.source?.bind fun src => CompleteMeetingKeys.vertex src s i a
  have wfDecR : (TotalProducerPolicy.decorate r.net labR).WellFormed (cellSignature _ Empty) [.neg] := by
    change (TotalProducerPolicy.decorate r.net labR).wellFormedB (cellSignature _ Empty) [.neg] = true
    rw [TotalProducerPolicy.decorate_wf]
    exact h.wfR
  have wfDecS : (TotalProducerPolicy.decorate s.net labS).WellFormed (cellSignature _ Empty) [.neg] := by
    change (TotalProducerPolicy.decorate s.net labS).wellFormedB (cellSignature _ Empty) [.neg] = true
    rw [TotalProducerPolicy.decorate_wf]
    exact h.wfS
  have hNodesDec : ∀ m c, (m, c) ∈ (TotalProducerPolicy.decorate r.net labR).nodes ↔
      (f.name m, c) ∈ (TotalProducerPolicy.decorate s.net labS).nodes := by
    intro m c
    cases c with
    | manager _ e => exact nomatch e
    | core a rec =>
      simp only [TotalProducerPolicy.decorate, List.mem_map, Prod.mk.injEq, Cell.core.injEq]
      constructor
      · rintro ⟨⟨m', a'⟩, hm', rfl, rfl, rfl⟩
        refine ⟨(f.name m', a'), (h.nodes m' a').mp hm', rfl, rfl, ?_⟩
        simp only [labR, labS, h.srcR, h.srcS, Option.bind_some]
        exact h.verts m' a' hm'
      · rintro ⟨⟨m', a'⟩, hm', hmEq, rfl, hrec⟩
        change m' = f.name m at hmEq
        subst hmEq
        have hmR : (m, a') ∈ r.net.nodes := (h.nodes m a').mpr hm'
        refine ⟨(m, a'), hmR, rfl, rfl, ?_⟩
        simp only [labR, labS, h.srcR, h.srcS, Option.bind_some] at hrec ⊢
        rw [← hrec]
        exact (h.verts m a' hmR).symm
  exact IdentityOperandReduction.graph_of_forward f wfDecR wfDecS hNodesDec h.wires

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
  refine ⟨h.wfS, h.wfR, ?_, ?_, h.baseS, h.baseR, h.srcS, h.srcR, ?_, ?_⟩
  · intro m tg
    have := h.nodes (f.undo m) tg
    simpa [symmNames, f.right] using this.symm
  · exact wires_iff_of_bisim h.wfR h.wfS h.nodes h.wires
  · intro m tg hm
    have hmR : (f.undo m, tg) ∈ r.net.nodes := (h.nodes (f.undo m) tg).mpr (by simpa [f.right] using hm)
    have hReq := h.reqs (f.undo m) tg hmR
    simpa [symmNames, f.right] using hReq.symm
  · intro m tg hm
    have hmR : (f.undo m, tg) ∈ r.net.nodes := (h.nodes (f.undo m) tg).mpr (by simpa [f.right] using hm)
    have hVert := h.verts (f.undo m) tg hmR
    simpa [symmNames, f.right] using hVert.symm

theorem CompareBisim.trans {t : Term} {A : Placement} {r s u : RefState} {f g : Names}
    (h1 : CompareBisim t A r s f) (h2 : CompareBisim t A s u g) :
    CompareBisim t A r u (compNames f g) := by
  refine ⟨h1.wfR, h2.wfS, ?_, ?_, h1.baseR, h2.baseS, h1.srcR, h2.srcS, ?_, ?_⟩
  · intro m tg
    exact (h1.nodes m tg).trans (h2.nodes (f.name m) tg)
  · intro x y hxy
    simpa [compNames, renameEndpoint_comp] using h2.wires _ _ (h1.wires x y hxy)
  · intro m tg hm
    have hmS : (f.name m, tg) ∈ s.net.nodes := (h1.nodes m tg).mp hm
    exact (h2.reqs (f.name m) tg hmS).trans (h1.reqs m tg hm)
  · intro m tg hm
    have hmS : (f.name m, tg) ∈ s.net.nodes := (h1.nodes m tg).mp hm
    exact (h2.verts (f.name m) tg hmS).trans (h1.verts m tg hm)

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
    have hSrcR' := src_preserved_step stepR sim.srcR
    have hSrcS' : v.source? = some t := src_preserved_step stepS sim.srcS
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      stepS, hActEq, contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', hSrcR', hSrcS', ?_, ?_⟩
    · intro m tg hmU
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
    · intro m tg hmU
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR]
        change CompleteMeetingKeys.vertex t v (f.name m) tg = _
        rw [vertex_preserved_step stepS ((sim.nodes m tg).mp hmR)
              (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
            vertex_preserved_step stepR hmR hmi hmj]
        exact sim.verts m tg hmR
      · rw [hNew k tg hk]
        change CompleteMeetingKeys.vertex t v (s.net.nextId + k) tg = _
        rw [vertex_born_step stepS k tg, vertex_born_step stepR k tg]
        have hFrS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action =
            (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
        have hPosA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive = a := rfl
        have hNegB : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative = b := rfl
        have hPosIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
        have hNegIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
        have hPosIdR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hNegIdR : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        rw [hPosIdS, hNegIdS, hPosIdR, hNegIdR, hFrS, hPosA, hNegB,
          sim.verts i a live.2.1, sim.verts j b live.2.2.1]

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

/-! ### Section 1C: Global 1-Step Diamond, Strip Lemma, Church-Rosser Confluence & Schedule-Standardization Transfer -/

theorem compareRequests_local_diamond {t : Term} {A : Placement} {r u₁ u₂ : RefState} {f₁ f₂ : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (hBaseR : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t)
    (hSrcR : r.source? = some t)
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
        have hSrcU1 : u1.source? = some t := src_preserved_step step₁ hSrcR
        have hSrcU2 : u2.source? = some t := src_preserved_step step₂ hSrcR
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
        have hSrcW1 : w1.source? = some t := src_preserved_step step2' hSrcU1
        have hSrcW2 : w2.source? = some t := src_preserved_step step1' hSrcU2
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
        have hVertsW : ∀ m tg, (m, tg) ∈ w1.net.nodes →
            CompleteMeetingKeys.vertex t w2 (φ.name m) tg = CompleteMeetingKeys.vertex t w1 m tg := by
          intro m tg hm
          change (m, tg) ∈ (contract nativeSignature u1.net p₂ n₂ a₂ b₂ rhs₂).nodes at hm
          rw [FanExchangeGraph.contract_member] at hm
          rcases hm with ⟨hmU1, hmp2, hmn2⟩ | ⟨k, hk, rfl⟩
          · change (m, tg) ∈ (contract nativeSignature r.net p₁ n₁ a₁ b₁ rhs₁).nodes at hmU1
            rw [FanExchangeGraph.contract_member] at hmU1
            rcases hmU1 with ⟨hmR, hmp1, hmn1⟩ | ⟨k, hk, rfl⟩
            · rw [align.survivor m tg hmR hmp1 hmn1 hmp2 hmn2]
              have h1 := (vertex_preserved_step (t := t) step2'
                (contract_retains_node hmR hmp1 hmn1) hmp2 hmn2).trans
                (vertex_preserved_step step₁ hmR hmp1 hmn1)
              have h2 := (vertex_preserved_step (t := t) step1'
                (contract_retains_node hmR hmp2 hmn2) hmp1 hmn1).trans
                (vertex_preserved_step step₂ hmR hmp2 hmn2)
              exact h2.trans h1.symm
            · rw [align.first k tg hk]
              have hBornU1 : (r.net.nextId + k, tg) ∈ u1.net.nodes :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
              have h1 : CompleteMeetingKeys.vertex t w1 (r.net.nextId + k) tg =
                  CompleteMeetingKeys.vertex t u1 (r.net.nextId + k) tg :=
                vertex_preserved_step step2' hBornU1
                  (r.net.fresh_disjoint live₂.2.1 k).symm (r.net.fresh_disjoint live₂.2.2.1 k).symm
              change CompleteMeetingKeys.vertex t w2 (u2.net.nextId + k) tg = _
              rw [h1, vertex_born_step step₁ k tg, vertex_born_step step1' k tg]
              have hVP1 : CompleteMeetingKeys.vertex t u2 p₁ a₁ = CompleteMeetingKeys.vertex t r p₁ a₁ :=
                vertex_preserved_step step₂ live₁.2.1 rev.1 rev.2.1
              have hVN1 : CompleteMeetingKeys.vertex t u2 n₁ b₁ = CompleteMeetingKeys.vertex t r n₁ b₁ :=
                vertex_preserved_step step₂ live₁.2.2.1 rev.2.2.1 rev.2.2.2
              have hPId1 : f1'.positiveId = p₁ := rfl
              have hNId1 : f1'.negativeId = n₁ := rfl
              have hPId0 : (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).positiveId = p₁ := rfl
              have hNId0 : (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).negativeId = n₁ := rfl
              have hPosA : (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).action.positive = a₁ := rfl
              have hNegB : (frameOf FrontCopyFanHistory.compareRequests r p₁ n₁ a₁ b₁).action.negative = b₁ := rfl
              rw [hPId1, hNId1, hPId0, hNId0, hAct1', hPosA, hNegB, hVP1, hVN1]
          · change CompleteMeetingKeys.vertex t w2 (φ.name ((P.fire nativeSignature r.net).nextId + k)) tg = _
            rw [align.second k tg hk]
            have hBornU2 : (r.net.nextId + k, tg) ∈ u2.net.nodes :=
              List.mem_append_right _ (List.mem_map.mpr ⟨(k, tg), hk, rfl⟩)
            have h2 : CompleteMeetingKeys.vertex t w2 (r.net.nextId + k) tg =
                CompleteMeetingKeys.vertex t u2 (r.net.nextId + k) tg :=
              vertex_preserved_step step1' hBornU2
                (r.net.fresh_disjoint live₁.2.1 k).symm (r.net.fresh_disjoint live₁.2.2.1 k).symm
            rw [h2, vertex_born_step step₂ k tg, vertex_born_step step2' k tg]
            have hVP2 : CompleteMeetingKeys.vertex t u1 p₂ a₂ = CompleteMeetingKeys.vertex t r p₂ a₂ :=
              vertex_preserved_step step₁ live₂.2.1 apart.1 apart.2.1
            have hVN2 : CompleteMeetingKeys.vertex t u1 n₂ b₂ = CompleteMeetingKeys.vertex t r n₂ b₂ :=
              vertex_preserved_step step₁ live₂.2.2.1 apart.2.2.1 apart.2.2.2
            have hPId2 : f2'.positiveId = p₂ := rfl
            have hNId2 : f2'.negativeId = n₂ := rfl
            have hPId0 : (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).positiveId = p₂ := rfl
            have hNId0 : (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).negativeId = n₂ := rfl
            have hPosA : (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).action.positive = a₂ := rfl
            have hNegB : (frameOf FrontCopyFanHistory.compareRequests r p₂ n₂ a₂ b₂).action.negative = b₂ := rfl
            rw [hPId2, hNId2, hPId0, hNId0, hAct2', hPosA, hNegB, hVP2, hVN2]
        exact ⟨f2', w1, f1', w2, φ, step2', step1', hAct2', hAct1',
          wfW1, wfW2, hNodesW, hWiresW, hBaseW1, hBaseW2, hSrcW1, hSrcW2, hReqsW, hVertsW⟩

theorem compareRequests_diamond_one {t : Term} {A : Placement} {r₁ r₂ u₁ u₂ : RefState}
    {f₁ f₂ : Frame} {φ : Names}
    (bisim : CompareBisim t A r₁ r₂ φ)
    (e₁ : RefFire FrontCopyFanHistory.compareRequests r₁ f₁ u₁)
    (e₂ : RefFire FrontCopyFanHistory.compareRequests r₂ f₂ u₂) :
    (f₁.action = f₂.action ∧ ∃ ψ, CompareBisim t A u₁ u₂ ψ) ∨
    ∃ g₁ w₁ g₂ w₂ ψ,
      RefFire FrontCopyFanHistory.compareRequests u₁ g₁ w₁ ∧
      RefFire FrontCopyFanHistory.compareRequests u₂ g₂ w₂ ∧
      g₁.action = f₂.action ∧
      g₂.action = f₁.action ∧
      CompareBisim t A w₁ w₂ ψ := by
  obtain ⟨f₁S, u₁S, ψ₁, e₁S, hAct₁S, hBis₁⟩ := bisim.step e₁
  rcases compareRequests_local_diamond bisim.wfS bisim.baseS bisim.srcS e₁S e₂ with
    ⟨hEq, hActEq⟩ | ⟨g₁S, w₁S, g₂, w₂, ψ₂, eW₁S, eW₂, hActG₁S, hActG₂, hBisW⟩
  · subst hEq
    exact .inl ⟨hAct₁S.symm.trans hActEq, ψ₁, hBis₁⟩
  · obtain ⟨g₁, w₁, ψ₃, eW₁, hActG₁, hBis₃⟩ := hBis₁.symm.step eW₁S
    exact .inr ⟨g₁, w₁, g₂, w₂, compNames (symmNames ψ₃) ψ₂, eW₁, eW₂,
      hActG₁.trans hActG₁S, hActG₂.trans hAct₁S, hBis₃.symm.trans hBisW⟩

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
    obtain ⟨f₁S, v₂, ψ, e₁S, hAct, hBis⟩ := bisim.step e₁
    exact ⟨[], [f₁S], u₁, v₂, ψ, .nil, .cons e₁S .nil, Nat.le_refl 0, Nat.le_refl 1,
      hBis, hBis.graphOf_eq, by simp [hAct]⟩
  | @cons s₂ f₂ s₂' tail₂ u₂' e₂ trTail ih =>
    rcases compareRequests_diamond_one bisim e₁ e₂ with
      ⟨hActEq, ψ₁, hBis₁⟩ | ⟨g₁, w₁, g₂, w₂, ψ₁, eW₁, eW₂, hActG₁, hActG₂, hBis₁⟩
    · obtain ⟨gs₁, w₁, ψ, trW₁, hActs, hBisW⟩ := hBis₁.symm.trace trTail
      have hLen : gs₁.length = tail₂.length := by
        have h := congrArg List.length hActs; simpa using h
      refine ⟨gs₁, [], w₁, u₂', symmNames ψ, trW₁, .nil, by simp; omega, Nat.zero_le 1,
        hBisW.symm, hBisW.symm.graphOf_eq, ?_⟩
      simp [hActEq, hActs]
    · have hId : CompareBisim t A s₂' s₂' idNames := by
        have wf := FixedReference.wellFormed bisim.wfS e₂
        have hb := base_preserved_step e₂ bisim.baseS
        have hs := src_preserved_step e₂ bisim.srcS
        exact ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
          hb, hb, hs, hs, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      obtain ⟨gs1', gs₂, w₂', w₂, ψ2, tr1', tr2', hL1', hL2', hBis2, _, hPerm'⟩ := ih hId eW₂
      obtain ⟨gs1Tail, w₁, ψ1, tr1Tail, hActsTail, hBis1⟩ := hBis₁.symm.trace tr1'
      have hLenTail : gs1Tail.length = gs1'.length := by
        have h := congrArg List.length hActsTail; simpa using h
      have hBisW := hBis1.symm.trans hBis2
      refine ⟨g₁ :: gs1Tail, gs₂, w₁, w₂, compNames (symmNames ψ1) ψ2,
        .cons eW₁ tr1Tail, tr2', by simp; omega, hL2', hBisW, hBisW.graphOf_eq, ?_⟩
      simp only [List.map_cons, List.cons_append, List.map_append] at hPerm' ⊢
      rw [hActG₁, hActsTail]
      have hSwap : (f₁.action :: f₂.action :: gs1'.map Frame.action).Perm
          (f₂.action :: f₁.action :: gs1'.map Frame.action) := List.Perm.swap ..
      rw [hActG₂] at hPerm'
      exact hSwap.trans (hPerm'.cons f₂.action)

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
      retained w₁ = retained w₂ ∧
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
    exact ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, l1, l2, hBis, hBis.graphOf_eq, hBis.retained_eq, hPerm⟩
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
      have hs := src_preserved_step e₁ bisim.srcR
      exact ⟨wf, wf, fun _ _ => Iff.rfl, fun x y h => by simpa [renameEndpoint_id] using h,
        hb, hb, hs, hs, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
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

private theorem steps_of_chain {o : Oracle} (seq : Nat → RefState)
    (hstep : ∀ k, RefStep o (seq k) (seq (k + 1))) (n : Nat) :
    Steps (RefStep o) n (seq 0) (seq n) := by
  induction n with
  | zero => exact .nil
  | succ k ih => exact ih.snoc (hstep k)

/-- **PART 1 CORE THEOREM 1 (`compareRequests_all_schedules_same_terminal`)**:
    For ANY closed UTLC term `t` and ANY placement `A`, if ONE `FrontCopyFanHistory.compareRequests`
    trace `trHalt` from `refInit A t` halts at a terminal state `z` (`NoActivePair nativeSignature z.net`),
    then:
    1. EVERY finite `compareRequests` trace `pre` from `refInit A t` has `pre.length ≤ fs.length` and
       extends to a terminal `z'` with `graphOf z'.net = graphOf z.net`, `retained z' = retained z`,
       same total commit count `(pre ++ rest).length = fs.length`, same action multiset `List.Perm`,
       same `COMM` & `ANN` counts, identical `ReadsRoot`, identical `FanFree`, identical `NoPosFans`;
    2. NO infinite `compareRequests` execution can exist on `(A, t)`;
    3. EVERY halting (maximal) `compareRequests` trace from `refInit A t` ends at a terminal `z'` with
       `graphOf z'.net = graphOf z.net`, `retained z' = retained z`, `fs'.length = fs.length`,
       `(fs'.map Frame.action).Perm (fs.map Frame.action)`, same `COMM` & `ANN` counts, and identical
       `ReadsRoot`, `FanFree`, `NoPosFans`. -/
theorem compareRequests_all_schedules_same_terminal {t : Term} {A : Placement} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (trHalt : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net) :
    (∀ (pre : List Frame) (u : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) pre (refInit A t) u →
      pre.length ≤ fs.length ∧
      ∃ rest z',
        Trace (RefFire FrontCopyFanHistory.compareRequests) rest u z' ∧
        NoActivePair nativeSignature z'.net ∧
        (pre ++ rest).length = fs.length ∧
        graphOf z'.net = graphOf z.net ∧
        retained z' = retained z ∧
        ((pre ++ rest).map Frame.action).Perm (fs.map Frame.action) ∧
        (pre ++ rest).countP (fun f => f.action.pairing == some false) =
          fs.countP (fun f => f.action.pairing == some false) ∧
        (pre ++ rest).countP (fun f => f.action.pairing == some true) =
          fs.countP (fun f => f.action.pairing == some true) ∧
        (∀ v, ReadsRoot z'.net v ↔ ReadsRoot z.net v) ∧
        (FanFree z'.net ↔ FanFree z.net) ∧
        (NoPosFans z'.net ↔ NoPosFans z.net)) ∧
    (¬ ∃ seq : Nat → RefState, seq 0 = refInit A t ∧
      ∀ k, RefStep FrontCopyFanHistory.compareRequests (seq k) (seq (k + 1))) ∧
    (∀ (fs' : List Frame) (z' : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit A t) z' →
      NoActivePair nativeSignature z'.net →
      graphOf z'.net = graphOf z.net ∧
      retained z' = retained z ∧
      fs'.length = fs.length ∧
      (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        fs.countP (fun f => f.action.pairing == some true) ∧
      (∀ v, ReadsRoot z'.net v ↔ ReadsRoot z.net v) ∧
      (FanFree z'.net ↔ FanFree z.net) ∧
      (NoPosFans z'.net ↔ NoPosFans z.net)) := by
  have hExt : ∀ (pre : List Frame) (u : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) pre (refInit A t) u →
      pre.length ≤ fs.length ∧
      ∃ rest z',
        Trace (RefFire FrontCopyFanHistory.compareRequests) rest u z' ∧
        NoActivePair nativeSignature z'.net ∧
        (pre ++ rest).length = fs.length ∧
        graphOf z'.net = graphOf z.net ∧
        retained z' = retained z ∧
        ((pre ++ rest).map Frame.action).Perm (fs.map Frame.action) ∧
        (pre ++ rest).countP (fun f => f.action.pairing == some false) =
          fs.countP (fun f => f.action.pairing == some false) ∧
        (pre ++ rest).countP (fun f => f.action.pairing == some true) =
          fs.countP (fun f => f.action.pairing == some true) ∧
        (∀ v, ReadsRoot z'.net v ↔ ReadsRoot z.net v) ∧
        (FanFree z'.net ↔ FanFree z.net) ∧
        (NoPosFans z'.net ↔ NoPosFans z.net) := by
    intro pre u trPre
    obtain ⟨gs₁, gs₂, w₁, w₂, _, t1, t2, _, _, hBis, hGr, hRet, hPerm⟩ :=
      compareRequests_multi_step_confluence (o := FrontCopyFanHistory.compareRequests) ct .nil trHalt trPre
    have hEmpty1 : gs₁ = [] ∧ w₁ = z := by
      cases t1 with
      | nil => exact ⟨rfl, rfl⟩
      | cons edge _ =>
        cases edge with
        | fire live _ => exact False.elim (stop _ _ _ _ live)
    obtain ⟨rfl, rfl⟩ := hEmpty1
    simp only [List.append_nil] at hPerm
    have hPermSym := hPerm.symm
    have hLenEq : (pre ++ gs₂).length = fs.length := by
      have h := hPermSym.length_eq
      simpa [List.length_map, List.length_append] using h
    have hCommEq : (pre ++ gs₂).countP (fun f => f.action.pairing == some false) =
        fs.countP (fun f => f.action.pairing == some false) := by
      have h := hPermSym.countP_eq (fun a => a.pairing == some false)
      simpa [List.countP_map] using h
    have hAnnEq : (pre ++ gs₂).countP (fun f => f.action.pairing == some true) =
        fs.countP (fun f => f.action.pairing == some true) := by
      have h := hPermSym.countP_eq (fun a => a.pairing == some true)
      simpa [List.countP_map] using h
    have stop2 : NoActivePair nativeSignature w₂.net :=
      noActivePair_of_graphOf_eq hBis.wfR hBis.wfS hGr stop
    have hRead : ∀ v, ReadsRoot w₂.net v ↔ ReadsRoot w₁.net v := by
      intro v
      have h1 : ReadsRoot w₂.net v ↔ Readback.graphRoot? (graphOf w₂.net) = some v :=
        Readback.graphRoot_spec (graphOf w₂.net) v
      have h2 : ReadsRoot w₁.net v ↔ Readback.graphRoot? (graphOf w₁.net) = some v :=
        Readback.graphRoot_spec (graphOf w₁.net) v
      rw [h1, h2, hGr]
    have hFF : FanFree w₂.net ↔ FanFree w₁.net :=
      ⟨fanFree_of_graphOf_eq hGr.symm, fanFree_of_graphOf_eq hGr⟩
    have hNP : NoPosFans w₂.net ↔ NoPosFans w₁.net :=
      ⟨noPosFans_of_graphOf_eq hGr.symm, noPosFans_of_graphOf_eq hGr⟩
    exact ⟨by simp [List.length_append] at hLenEq; omega, gs₂, w₂, t2, stop2, hLenEq,
      hGr.symm, hRet.symm, hPermSym, hCommEq, hAnnEq, hRead, hFF, hNP⟩
  have hNoInf : ¬ ∃ seq : Nat → RefState, seq 0 = refInit A t ∧
      ∀ k, RefStep FrontCopyFanHistory.compareRequests (seq k) (seq (k + 1)) := by
    rintro ⟨seq, h0, hstep⟩
    have hSteps : Steps (RefStep FrontCopyFanHistory.compareRequests) (fs.length + 1) (refInit A t) (seq (fs.length + 1)) := by
      rw [← h0]; exact steps_of_chain seq hstep (fs.length + 1)
    obtain ⟨pre, trPre, hPreLen⟩ := hSteps.labels
    have hLe := (hExt pre (seq (fs.length + 1)) trPre).1
    omega
  have hTerm : ∀ (fs' : List Frame) (z' : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit A t) z' →
      NoActivePair nativeSignature z'.net →
      graphOf z'.net = graphOf z.net ∧
      retained z' = retained z ∧
      fs'.length = fs.length ∧
      (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        fs.countP (fun f => f.action.pairing == some true) ∧
      (∀ v, ReadsRoot z'.net v ↔ ReadsRoot z.net v) ∧
      (FanFree z'.net ↔ FanFree z.net) ∧
      (NoPosFans z'.net ↔ NoPosFans z.net) := by
    intro fs' z' tr' stop'
    obtain ⟨_, rest, zEnd, trRest, _, hLen, hGr, hRet, hPerm, hComm, hAnn, hRead, hFF, hNP⟩ := hExt fs' z' tr'
    have hRestEmpty : rest = [] ∧ zEnd = z' := by
      cases trRest with
      | nil => exact ⟨rfl, rfl⟩
      | cons edge _ =>
        cases edge with
        | fire live _ => exact False.elim (stop' _ _ _ _ live)
    obtain ⟨rfl, rfl⟩ := hRestEmpty
    simp only [List.append_nil] at hLen hPerm hComm hAnn
    exact ⟨hGr, hRet, hLen, hPerm, hComm, hAnn, hRead, hFF, hNP⟩
  exact ⟨hExt, hNoInf, hTerm⟩

/-- **PART 1 CORE THEOREM 2 (`o2o3_transfer_via_global_o1_confluence`)**:
    The Universal Schedule-Standardization Transfer Theorem!
    Transfers **ALL** of `O2` (`ReadsRoot` + `projects` + β-conversion), `O3` (`reading.denotes (retained z)`
    + `scopedResult` + `remainingScopes`), and `O4` (`CoversNeeded` + `NormalFormOf` + `Explained` +
    `FrozenHalt` + `frontier`) from **ANY SINGLE canonical `compareRequests` schedule** on `(A, t)` to
    **EVERY `compareRequests` schedule on `(A, t)` UNCONDITIONALLY**! -/
theorem o2o3_transfer_via_global_o1_confluence {t v : Term} {A : Placement} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hnp : NoPosFans z.net)
    (hread : ReadsRoot z.net v)
    (nf : t.NormalFormOf v) :
    (∀ (pre : List Frame) (u : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) pre (refInit A t) u →
      pre.length ≤ fs.length ∧
      ∃ rest z',
        Trace (RefFire FrontCopyFanHistory.compareRequests) rest u z' ∧
        NoActivePair nativeSignature z'.net ∧
        (pre ++ rest).length = fs.length ∧
        graphOf z'.net = graphOf z.net ∧
        retained z' = retained z ∧
        ((pre ++ rest).map Frame.action).Perm (fs.map Frame.action) ∧
        ReadsRoot z'.net v ∧
        projects t (retained z')) ∧
    (¬ ∃ seq : Nat → RefState, seq 0 = refInit A t ∧
      ∀ k, RefStep FrontCopyFanHistory.compareRequests (seq k) (seq (k + 1))) ∧
    (∀ (fs' : List Frame) (z' : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit A t) z' →
      NoActivePair nativeSignature z'.net →
      graphOf z'.net = graphOf z.net ∧
      retained z' = retained z ∧
      fs'.length = fs.length ∧
      (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        fs.countP (fun f => f.action.pairing == some true) ∧
      -- O2: ordinary readback, unique root read, projects, beta-conversion
      ReadsRoot z'.net v ∧
      (∀ w, ReadsRoot z'.net w ↔ w = v) ∧
      projects t (retained z') ∧
      Quot.mk Term.Beta t = Quot.mk Term.Beta v ∧
      -- O3: retained public denotation, scopedResult, remainingScopes
      (∀ w, reading.denotes (retained z') w ↔ w = v) ∧
      scopedResult t (retained z') ∧
      remainingScopes t z' ∧
      -- O4: CoversNeeded, Explained, front
      LampingNeededCertificate.CoversNeeded ct z'.net (FrontCopyFanHistory.keyAt z') ∧
      Explained frontCopyReader t (refInit A t) fs' ∧
      NativeFanFreeCleanup.front z'.net = true) := by
  have ⟨hExt, hNoInf, hTerm⟩ := compareRequests_all_schedules_same_terminal ct tr stop
  have hConv : Quot.mk Term.Beta t = Quot.mk Term.Beta v :=
    (Term.churchRosser t v).mpr ⟨v, nf.1, .refl v⟩
  have hProjOf : ∀ {fs' : List Frame} {z' : RefState},
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit A t) z' →
      NoActivePair nativeSignature z'.net →
      ReadsRoot z'.net v →
      projects t (retained z') ∧
      (∀ w, reading.denotes (retained z') w ↔ w = v) ∧
      scopedResult t (retained z') ∧
      remainingScopes t z' := by
    intro fs' z' tr' stop' read'
    have hTerm' : Terminal (RefStep FrontCopyFanHistory.compareRequests) z' :=
      (ref_terminal_iff _ _).mpr stop'
    have hRaw' : DemandTransparentRead.ReadsRoot z'.net v :=
      (DemandTransparentTerminal.terminal_iff ct tr'.steps hTerm').mpr read'
    have hDen' : reading.denotes (retained z') v :=
      NativePrefixPublicRead.ordinary ct tr'.steps hRaw'
    have hProj' : projects t (retained z') :=
      (NativePrefixPublicRead.projects_iff_normalForm ct tr'.steps hRaw').mpr nf
    have hScoped' : scopedResult t (retained z') :=
      (NativeReferenceObligations.scopedResult_iff ct).mpr hProj'
    have hRem' : remainingScopes t z' :=
      (NativeReferenceCoverage.remainingScopes_iff ct tr'.steps).mpr hScoped'
    exact ⟨hProj', fun w => ⟨fun hw => reading.unique hw hDen', fun eq => eq ▸ hDen'⟩, hScoped', hRem'⟩
  refine ⟨?_, hNoInf, ?_⟩
  · intro pre u trPre
    obtain ⟨hLe, rest, z', trRest, stop', hLen, hGr, hRet, hPerm, _, _, hReadIff, _, _⟩ := hExt pre u trPre
    have hRead' : ReadsRoot z'.net v := (hReadIff v).mpr hread
    have hProj' := (hProjOf (trPre.append trRest) stop' hRead').1
    exact ⟨hLe, rest, z', trRest, stop', hLen, hGr, hRet, hPerm, hRead', hProj'⟩
  · intro fs' z' tr' stop'
    obtain ⟨hGr, hRet, hLen, hPerm, hComm, hAnn, hReadIff, _, hNPIff⟩ := hTerm fs' z' tr' stop'
    have hRead' : ReadsRoot z'.net v := (hReadIff v).mpr hread
    have hNP' : NoPosFans z'.net := hNPIff.mpr hnp
    have hReadUniq : ∀ w, ReadsRoot z'.net w ↔ w = v := by
      intro w
      have hw : ReadsRoot z'.net w ↔ Readback.graphRoot? (graphOf z'.net) = some w :=
        Readback.graphRoot_spec (graphOf z'.net) w
      have hv : Readback.graphRoot? (graphOf z'.net) = some v :=
        (Readback.graphRoot_spec (graphOf z'.net) v).mp hRead'
      rw [hw, hv]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
    obtain ⟨hProj', hDenUniq', hScoped', hRem'⟩ := hProjOf tr' stop' hRead'
    have hCov' : LampingNeededCertificate.CoversNeeded ct z'.net (FrontCopyFanHistory.keyAt z') :=
      coversNeeded_keyAt_of_noPosFans_readsRoot ct nf tr' stop' hNP' hRead'
    have hExp' : Explained frontCopyReader t (refInit A t) fs' :=
      SourceReportSchedules.explained (trace_compareRequests_to_fires tr')
    have hFront' : NativeFanFreeCleanup.front z'.net = true :=
      NativeFanFreeCleanup.front_iff.mpr (.inl fun _ _ _ _ live => (stop' _ _ _ _ live).elim)
    exact ⟨hGr, hRet, hLen, hPerm, hComm, hAnn, hRead', hReadUniq, hProj', hConv,
      hDenUniq', hScoped', hRem', hCov', hExp', hFront'⟩

/-- **PART 1 CORE THEOREM 3 (`o3_remainingScopes_transfer_via_global_o1_confluence`)**:
    General `O3` (`remainingScopes` / `scopedResult` / `projects` / `reading.denotes (retained z)`)
    schedule-standardization transfer — works EVEN WHEN `¬ ∃ v, ReadsRoot z.net v` (the genuine
    Track-32G `O3` regime with retained positive fans in the terminal net)!
    Because `CompareBisim.retained_eq` proves `retained z' = retained z` by exact equality in
    `TerminalGraph`, ANY single canonical `O3` witness transfers unconditionally to ALL
    `compareRequests` schedules on `(A, t)`! -/
theorem o3_remainingScopes_transfer_via_global_o1_confluence {t : Term} {A : Placement} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) z)
    (stop : NoActivePair nativeSignature z.net)
    (hRem : remainingScopes t z) :
    ∀ (fs' : List Frame) (z' : RefState),
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit A t) z' →
      NoActivePair nativeSignature z'.net →
      graphOf z'.net = graphOf z.net ∧
      retained z' = retained z ∧
      fs'.length = fs.length ∧
      (fs'.map Frame.action).Perm (fs.map Frame.action) ∧
      ((¬ ∃ v, ReadsRoot z.net v) → ¬ ∃ v, ReadsRoot z'.net v) ∧
      (∀ v, reading.denotes (retained z') v ↔ reading.denotes (retained z) v) ∧
      scopedResult t (retained z') ∧
      projects t (retained z') ∧
      remainingScopes t z' := by
  have ⟨_, _, hTerm⟩ := compareRequests_all_schedules_same_terminal ct tr stop
  have hScoped : scopedResult t (retained z) :=
    (NativeReferenceCoverage.remainingScopes_iff ct tr.steps).mp hRem
  have hProj : projects t (retained z) :=
    (NativeReferenceObligations.scopedResult_iff ct).mp hScoped
  intro fs' z' tr' stop'
  obtain ⟨hGr, hRet, hLen, hPerm, _, _, hReadIff, _, _⟩ := hTerm fs' z' tr' stop'
  have hScoped' : scopedResult t (retained z') := hRet.symm ▸ hScoped
  have hProj' : projects t (retained z') := hRet.symm ▸ hProj
  have hRem' : remainingScopes t z' :=
    (NativeReferenceCoverage.remainingScopes_iff ct tr'.steps).mpr hScoped'
  refine ⟨hGr, hRet, hLen, hPerm, ?_, fun v => by rw [hRet], hScoped', hProj', hRem'⟩
  intro hNo ⟨v, hv⟩
  exact hNo ⟨v, (hReadIff v).mp hv⟩

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part1

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part1
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement
open S8S10.CompPolMixBridge.CanonicalAgreements
open SourceTableSemantics (Explained)
open ReachableSourceReference (FrozenHalt)
open NativeReferenceCoverage (frontier remainingScopes)
open LampingPublicCriterion (retained)
open ScopedReferenceReading (reading projects)
open NativeReferenceObligations (scopedResult)

/-! ============================================================================
    PART 2 — UNIFIED END-TO-END `AllObligationsClosed` CONTRACT BUNDLE (`[机证]`)
    ============================================================================ -/

/-- A closed untyped lambda calculus term (`t.Closed`). -/
structure ClosedTerm where
  term : Term
  closed : term.Closed

/-- A single native step accepted identically by BOTH `o₁` and `o₂` (same frame `f`, same successor `u`). -/
def AlignedStep (o₁ o₂ : Oracle) (r : RefState) (f : Frame) (u : RefState) : Prop :=
  RefFire o₁ r f u ∧ RefFire o₂ r f u

theorem alignedTrace_left {o₁ o₂ : Oracle} {fs : List Frame} {r z : RefState}
    (tr : Trace (AlignedStep o₁ o₂) fs r z) : Trace (RefFire o₁) fs r z := by
  induction tr with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.1 ih

theorem alignedTrace_right {o₁ o₂ : Oracle} {fs : List Frame} {r z : RefState}
    (tr : Trace (AlignedStep o₁ o₂) fs r z) : Trace (RefFire o₂) fs r z := by
  induction tr with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.2 ih

theorem alignedTrace_symm {o₁ o₂ : Oracle} {fs : List Frame} {r z : RefState}
    (tr : Trace (AlignedStep o₁ o₂) fs r z) : Trace (AlignedStep o₂ o₁) fs r z := by
  induction tr with
  | nil => exact .nil
  | cons e _ ih => exact .cons ⟨e.2, e.1⟩ ih

/-- Pointwise oracle agreement along an aligned trace: at EVERY state `s` reached along the trace
    where a fan step `f` fires, `o₁ s f.positiveId f.negativeId = o₂ s f.positiveId f.negativeId`. -/
def OracleAgreesAlong (o₁ o₂ : Oracle) : List Frame → RefState → RefState → Prop
  | [], r, z => r = z
  | f :: fs, r, z =>
    ∃ u, RefFire o₁ r f u ∧ RefFire o₂ r f u ∧
      (∀ d, f.action.pairing = some d → o₁ r f.positiveId f.negativeId = o₂ r f.positiveId f.negativeId) ∧
      OracleAgreesAlong o₁ o₂ fs u z

theorem oracleAgreesAlong_of_aligned {o₁ o₂ : Oracle} {fs : List Frame} {r z : RefState}
    (tr : Trace (AlignedStep o₁ o₂) fs r z) : OracleAgreesAlong o₁ o₂ fs r z := by
  induction tr with
  | nil => rfl
  | @cons s f u _ _ edge _ ih =>
    refine ⟨u, edge.1, edge.2, ?_, ih⟩
    intro d hd
    have h1 := SourceTableReference.recorded edge.1 hd
    have h2 := SourceTableReference.recorded edge.2 hd
    exact h1.trans h2.symm

/-- **UNIFIED END-TO-END ALL-OBLIGATION CONTRACT BUNDLE WITH EXACT METRICS (`AllObligationsClosedFor`)**:
    Simultaneously closes ALL SEVEN upstream obligations for `(A, t)` reducing to normal form `v`
    in exact `commits` commits (`comms` bilateral COMMs, `anns` ANNs). -/
structure AllObligationsClosedFor (A : Placement) (t : ClosedTerm) (v : Term)
    (commits comms anns : Nat) : Prop where
  o1_confluence :
    ∀ {fs₁ fs₂ : List Frame} {u₁ u₂ : RefState},
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ (refInit A t.term) u₁ →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ (refInit A t.term) u₂ →
      ∃ gs₁ gs₂ w₁ w₂ ψ,
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
        CompareBisim t.term A w₁ w₂ ψ ∧
        graphOf w₁.net = graphOf w₂.net ∧
        retained w₁ = retained w₂ ∧
        ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action)
  o1_no_infinite_runs :
    ¬ ∃ seq : Nat → RefState, seq 0 = refInit A t.term ∧
      ∀ k, RefStep FrontCopyFanHistory.compareRequests (seq k) (seq (k + 1))
  o4_normalForm : t.term.NormalFormOf v
  o4_frozenHalt_allLAPP : A = allLAPP → FrozenHalt frontCopyReader t.term ∧ frontier frontCopyReader t.term
  unified_witness :
    ∃ (canonFrames : List Frame) (canonEnd : RefState) (arena : StackArena),
      canonFrames.length = commits ∧
      canonFrames.countP (fun f => f.action.pairing == some false) = comms ∧
      canonFrames.countP (fun f => f.action.pairing == some true) = anns ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) canonFrames (refInit A t.term) canonEnd ∧
      Trace (RefFire compPolMixOracle) canonFrames (refInit A t.term) canonEnd ∧
      OracleAgreesAlong compPolMixOracle FrontCopyFanHistory.compareRequests canonFrames (refInit A t.term) canonEnd ∧
      NoActivePair nativeSignature canonEnd.net ∧
      (∀ (pre : List Frame) (u : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) pre (refInit A t.term) u →
        pre.length ≤ commits ∧
        ∃ rest z',
          Trace (RefFire FrontCopyFanHistory.compareRequests) rest u z' ∧
          NoActivePair nativeSignature z'.net ∧
          (pre ++ rest).length = commits ∧
          graphOf z'.net = graphOf canonEnd.net ∧
          retained z' = retained canonEnd ∧
          ((pre ++ rest).map Frame.action).Perm (canonFrames.map Frame.action) ∧
          ReadsRoot z'.net v ∧
          projects t.term (retained z')) ∧
      (∀ (fs' : List Frame) (z' : RefState),
        Trace (RefFire FrontCopyFanHistory.compareRequests) fs' (refInit A t.term) z' →
        NoActivePair nativeSignature z'.net →
        graphOf z'.net = graphOf canonEnd.net ∧
        retained z' = retained canonEnd ∧
        fs'.length = commits ∧
        (fs'.map Frame.action).Perm (canonFrames.map Frame.action) ∧
        fs'.countP (fun f => f.action.pairing == some false) = comms ∧
        fs'.countP (fun f => f.action.pairing == some true) = anns ∧
        ReadsRoot z'.net v ∧
        (∀ w, ReadsRoot z'.net w ↔ w = v) ∧
        projects t.term (retained z') ∧
        Quot.mk Term.Beta t.term = Quot.mk Term.Beta v ∧
        (∀ w, reading.denotes (retained z') w ↔ w = v) ∧
        scopedResult t.term (retained z') ∧
        remainingScopes t.term z' ∧
        LampingNeededCertificate.CoversNeeded t.closed z'.net (FrontCopyFanHistory.keyAt z') ∧
        Explained frontCopyReader t.term (refInit A t.term) fs' ∧
        NativeFanFreeCleanup.front z'.net = true) ∧
      arena.WellFormed ∧
      arena.nodes.length ≤ 2 + 4 * commits ∧
      Nonempty (PrefixCost.Certificate (candW2CompPolMix arena) (fun n => 5 * n) 21) ∧
      CostBound (arenaOracle arena) (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) ∧
      (∀ {wPure wTwo rate : Nat},
        (∀ a b patch, candW2CompPolMixRule arena a b = some patch →
          1 + managerCount patch.rhs + S8S10.CompPolMixBridge.Helpers.netWeight (bipolarCellWeight wPure wTwo) patch.rhs ≤
            bipolarCellWeight wPure wTwo a + bipolarCellWeight wPure wTwo b +
              commitCredit rate ⟨patch.commit, managerCount patch.rhs⟩) →
        4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate) ∧
      (∀ g : Live (candW2CompPolMix arena), ¬ InfiniteRun (SilentStep (candW2CompPolMix arena)) g) ∧
      Nonempty (S8S10.Refinement (arenaOracle arena) (candW2CompPolMix arena) readsDecorated) ∧
      LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
      NearLinearRAM (arenaOracle arena) (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
      (∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
        Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
          (start (candW2CompPolMix arena) A t.term t.closed) gz ∧
        Terminal (RunStep (candW2CompPolMix arena)) gz ∧
        (hcs.filterMap fun e => e.base.commit).length = commits ∧
        silentCount (hcs.map HardwareCharge.base) ≤ 8 * commits ∧
        8 * commits ≤ 14 * commits ∧
        peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial A t.term)) hcs ≤
          300 * (Nat.log2 (2 + (compileRoot A t.term).nodes.length + commits) + 1) ∧
        HardwareCost.work (managerCount ((candW2CompPolMix arena).initial A t.term))
          (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial A t.term)) hcs ≤
          nearLinearBound 22800 1 (compileRoot A t.term).nodes.length commits ∧
        readsDecorated gz.val v)

def AllObligationsClosed (A : Placement) (t : ClosedTerm) (v : Term) : Prop :=
  ∃ commits comms anns, AllObligationsClosedFor A t v commits comms anns

theorem allObligationsClosed_of_aligned_halt {A : Placement} {t : ClosedTerm} {v : Term}
    {fs : List Frame} {z : RefState}
    (trAligned : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs (refInit A t.term) z)
    (stop : NoActivePair nativeSignature z.net)
    (hnp : NoPosFans z.net)
    (hread : ReadsRoot z.net v)
    (nf : t.term.NormalFormOf v) :
    AllObligationsClosedFor A t v fs.length
      (fs.countP (fun f => f.action.pairing == some false))
      (fs.countP (fun f => f.action.pairing == some true)) := by
  have trCmp := alignedTrace_left trAligned
  have trPM := alignedTrace_right trAligned
  have hAgree := oracleAgreesAlong_of_aligned (alignedTrace_symm trAligned)
  have ⟨hExt, hNoInf, hAll⟩ := o2o3_transfer_via_global_o1_confluence t.closed trCmp stop hnp hread nf
  have hRep := candW2CompPolMix_uniform_nearLinear_polMix_replay t.closed trPM
  rcases hRep with ⟨wfA, hLenA, hcs, gz, hTrM, hCom, _, hUB, hPeak, hWork, hTermM, hReadM⟩
  let arena := (candW2CompRecords z).1
  have hRef := candW2CompPolMix_full_refinement_10_of_10 arena
  have ⟨hCost, _, hLog, hNL⟩ := candW2CompPolMix_unconditional_b2_b5_refinement arena
  have hComLen : (hcs.filterMap fun e => e.base.commit).length = fs.length := by
    have h1 : (hcs.filterMap fun e => e.base.commit) = (hcs.map HardwareCharge.base).filterMap Charge.commit := by
      rw [List.filterMap_map]; rfl
    rw [h1, hCom, List.length_map]
  have hO1Conf : ∀ {fs₁ fs₂ : List Frame} {u₁ u₂ : RefState},
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₁ (refInit A t.term) u₁ →
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs₂ (refInit A t.term) u₂ →
      ∃ gs₁ gs₂ w₁ w₂ ψ,
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₁ u₁ w₁ ∧
        Trace (RefFire FrontCopyFanHistory.compareRequests) gs₂ u₂ w₂ ∧
        CompareBisim t.term A w₁ w₂ ψ ∧
        graphOf w₁.net = graphOf w₂.net ∧
        retained w₁ = retained w₂ ∧
        ((fs₁ ++ gs₁).map Frame.action).Perm ((fs₂ ++ gs₂).map Frame.action) := by
    intro fs₁ fs₂ u₁ u₂ tr₁ tr₂
    obtain ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, _, _, hBis, hGr, hRet, hPerm⟩ :=
      compareRequests_multi_step_confluence (o := FrontCopyFanHistory.compareRequests) t.closed .nil tr₁ tr₂
    exact ⟨gs₁, gs₂, w₁, w₂, ψ, t1, t2, hBis, hGr, hRet, hPerm⟩
  have hFrozen : A = allLAPP → FrozenHalt frontCopyReader t.term ∧ frontier frontCopyReader t.term := by
    intro hA
    subst hA
    have trFires := trace_compareRequests_to_fires (t := t.term) trCmp
    have hFront : NativeFanFreeCleanup.front z.net = true :=
      NativeFanFreeCleanup.front_iff.mpr (.inl fun _ _ _ _ live => (stop _ _ _ _ live).elim)
    exact ⟨(NativeFanFreeCleanup.frozen_halt_iff frontCopyReader t.closed).mpr ⟨fs, z, trFires, hFront⟩,
           ⟨fs, z, trFires, hFront⟩⟩
  exact {
    o1_confluence := hO1Conf
    o1_no_infinite_runs := hNoInf
    o4_normalForm := nf
    o4_frozenHalt_allLAPP := hFrozen
    unified_witness :=
      ⟨fs, z, arena, rfl, rfl, rfl, trCmp, trPM, hAgree, stop, hExt, hAll,
       wfA, hLenA, ⟨candW2CompPolMix_prefixCert arena⟩, hCost,
       fun hValid => candW2CompPolMix_weights_4_6_21_unique_min arena hValid,
       candW2CompPolMix_noInfiniteSilent arena, ⟨hRef⟩, hLog, hNL,
       ⟨hcs, gz, hTrM, hTermM stop, hComLen, hUB, by omega, hPeak, hWork, hReadM v hread⟩⟩
  }

/-! ============================================================================
    PART 3A — MEMOIZED `O(u)` FLAT-TABLE KERNEL AUDITOR & CONCRETE SUITE
    (`selfId → I`, `C2 C2 → C4`, `C2 C3 → C9`, `C3 C2 → C8`)
    ============================================================================ -/

def noPosFansNet (g : Net Tag) : Bool :=
  g.nodes.all fun (_, tg) => tg != .dupPos

theorem noPosFans_of_noPosFansNet {g : Net Tag} (h : noPosFansNet g = true) : NoPosFans g := by
  intro i hi
  have hall := List.all_eq_true.mp h (i, .dupPos) hi
  simp at hall

private theorem lookup_append_left {β : Type} (xs ys : List (Nat × β)) (k : Nat) (v : β)
    (h : xs.lookup k = some v) : (xs ++ ys).lookup k = some v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hka : (k == a)
    · simp only [hka] at h ⊢; exact ih h
    · simp only [hka] at h ⊢; exact h

private theorem lookup_append_right {β : Type} (xs ys : List (Nat × β)) (k : Nat)
    (hnot : ∀ p ∈ xs, p.1 ≠ k) : (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ a := (hnot (a, b) List.mem_cons_self).symm
    rw [beq_false_of_ne hne]
    exact ih (fun p hp => hnot p (.tail _ hp))

private theorem lookup_map_unique {α β : Type} (xs : List (Nat × α)) (f : Nat → α → β)
    (hnodup : (xs.map Prod.fst).Nodup) {k : Nat} {a : α} (hm : (k, a) ∈ xs) :
    (xs.map fun (i, x) => (i, f i x)).lookup k = some (f k a) := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.mp hm with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : k ≠ i := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨(k, a), htl, rfl⟩)
      rw [beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem lookup_map_shift_unique {α β : Type} (xs : List (Nat × α)) (base : Nat) (f : Nat → α → β)
    (hnodup : (xs.map Prod.fst).Nodup) {k : Nat} {a : α} (hm : (k, a) ∈ xs) :
    (xs.map fun (i, x) => (base + i, f i x)).lookup (base + k) = some (f k a) := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.mp hm with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : base + k ≠ base + i := fun h =>
        hnodup.1 ((Nat.add_left_cancel h) ▸ List.mem_map.mpr ⟨(k, a), htl, rfl⟩)
      rw [beq_false_of_ne hne]
      exact ih hnodup.2 htl

/-- Precomputed `O(1)`-lookup `initialVarShifts` table for an initial net `g`. -/
def initRecordTable31G (g : Net Tag) : List (Nat × Record31G) :=
  let fuel := g.nodes.length
  let (lams, apps) := collectDepths g fuel 0 (.port 0 0)
  let shiftOf (d : Nat) (ep : Endpoint) : Nat :=
    match climbToLam g fuel ep with
    | none => 0
    | some lamId =>
      match lams.lookup lamId with
      | none => 0
      | some bd => d - bd
  g.nodes.map fun (i, tag) =>
    let shifts :=
      match apps.lookup i with
      | none => (0, 0)
      | some d =>
        match tagOf g i with
        | some .lapp => (shiftOf d (.port i 1), shiftOf d (.port i 2))
        | some .app  => (shiftOf d (.port i 1), shiftOf d (.port i 0))
        | _ => (0, 0)
    (i, { acc0 := false, acc1 := false
        , mode := match tag with
                  | .lam | .app | .lapp | .dupPos | .dupNeg => .polPos
                  | _ => .polNeg
        , cacheHit := false, slot := 1, stk := [false], scopeHandle := i
        , varShiftArg := shifts.1, varShiftFn := shifts.2
        , ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 })

private theorem initRecordTable31G_eq (g : Net Tag) :
    initRecordTable31G g = g.nodes.map fun (i, tag) => (i, initRecord31G g i tag) := by
  unfold initRecordTable31G
  dsimp only
  apply List.map_congr_left
  intro ⟨i, tag⟩ _
  rfl

def initHistTable (base : Nat → Option SourceForkRequests.Request) (g : Net Tag) :
    List (Nat × Option ResidualRequests.Descriptor) :=
  g.nodes.map fun (i, _) => (i, (base i).map ResidualRequests.Descriptor.initial)

def stepRecordTable31G (tbl : List (Nat × Record31G)) (baseId : Nat) (a b : Tag)
    (rA rB : Record31G) (rhs : Net Tag) : List (Nat × Record31G) :=
  let same := polMixDecision31G rA rB
  (rhs.nodes.map fun (k, tg) => (baseId + k, absorbedChildRecord31G a b same rA rB k tg)) ++ tbl

def stepHistTable (htbl : List (Nat × Option ResidualRequests.Descriptor)) (baseId : Nat)
    (act : Action) (hA hB : Option ResidualRequests.Descriptor) (rhs : Net Tag) :
    List (Nat × Option ResidualRequests.Descriptor) :=
  let bornOf (k : Nat) : Option ResidualRequests.Descriptor :=
    match act.pairing with
    | some true => none
    | some false => do let p ← hA; let n ← hB; FrontCopyFanHistory.born p n k
    | none =>
      if act.positive = .dupPos then hA.map ResidualRequests.Descriptor.asFront
      else if act.negative = .dupNeg then hB.map ResidualRequests.Descriptor.asFront
      else none
  (rhs.nodes.map fun (k, _) => (baseId + k, bornOf k)) ++ htbl

/-- Memoized `O(u)`-time single-pass kernel auditor!
    Every node's `Record31G` and `FrontCopyFanHistory.Descriptor` is computed ONCE at birth and
    stored in flat association lists `tbl` and `htbl` — ZERO exponential closure unfolding! -/
def alignedHaltAuditAux (nCom nComm nAnn : Nat) (nf : Term) :
    Nat → RefState → List (Nat × Record31G) → List (Nat × Option ResidualRequests.Descriptor) → Bool
  | 0, _, _, _ => false
  | fuel + 1, r, tbl, htbl =>
    match (PortOrigin.First.moves r.net).head? with
    | none =>
      (r.past.length == nCom) &&
      (r.past.countP (fun f => f.action.pairing == some false) == nComm) &&
      (r.past.countP (fun f => f.action.pairing == some true) == nAnn) &&
      noPosFansNet r.net &&
      (Readback.graphRoot? (graphOf r.net) == some nf)
    | some m =>
      let rA := (tbl.lookup m.i).getD default
      let rB := (tbl.lookup m.j).getD default
      let hA := (htbl.lookup m.i).getD none
      let hB := (htbl.lookup m.j).getD none
      let isFan := m.a == .dupPos && m.b == .dupNeg
      let bPM := if isFan then polMixDecision31G rA rB else false
      let okAgree :=
        if isFan then
          let bCmp :=
            match hA, hB with
            | some p, some n => (p.owner, p.base.cut) == (n.owner, n.base.cut)
            | _, _ => false
          bPM == bCmp
        else true
      if !okAgree then false
      else
        match nativeRhs bPM m.a m.b with
        | none => false
        | some rhs =>
          let act := actionOf m.a m.b bPM
          let fr : Frame := ⟨r.net, m.i, m.j, act⟩
          let s : RefState := ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs, fr :: r.past⟩
          let tbl' := stepRecordTable31G tbl r.net.nextId m.a m.b rA rB rhs
          let htbl' := stepHistTable htbl r.net.nextId act hA hB rhs
          alignedHaltAuditAux nCom nComm nAnn nf fuel s tbl' htbl'

def alignedHaltAudit (A : Placement) (t nf : Term) (fuel nCom nComm nAnn : Nat) : Bool :=
  let r0 := refInit A t
  let base := SourceForkRequests.lookup A t
  alignedHaltAuditAux nCom nComm nAnn nf fuel r0 (initRecordTable31G r0.net) (initHistTable base r0.net)

private theorem alignedHaltAuditAux_sound {A : Placement} {t nf : Term}
    {nCom nComm nAnn fuel : Nat} {r : RefState}
    {tbl : List (Nat × Record31G)} {htbl : List (Nat × Option ResidualRequests.Descriptor)}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t)
    (hTbl : ∀ id tg, (id, tg) ∈ r.net.nodes → tbl.lookup id = some (records31G r id tg))
    (hHtbl : ∀ id tg, (id, tg) ∈ r.net.nodes →
      htbl.lookup id = some (FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past id))
    (hOk : alignedHaltAuditAux nCom nComm nAnn nf fuel r tbl htbl = true) :
    ∃ fs z,
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs r z ∧
      NoActivePair nativeSignature z.net ∧
      z.past = fs.reverse ++ r.past ∧
      z.past.length = nCom ∧
      z.past.countP (fun f => f.action.pairing == some false) = nComm ∧
      z.past.countP (fun f => f.action.pairing == some true) = nAnn ∧
      NoPosFans z.net ∧
      ReadsRoot z.net nf := by
  induction fuel generalizing r tbl htbl with
  | zero => simp [alignedHaltAuditAux] at hOk
  | succ fuel ih =>
    unfold alignedHaltAuditAux at hOk
    cases hNext : (PortOrigin.First.moves r.net).head? with
    | none =>
      rw [hNext] at hOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hOk
      obtain ⟨⟨⟨⟨hLen, hComm⟩, hAnn⟩, hNP⟩, hRoot⟩ := hOk
      have hNil : PortOrigin.First.moves r.net = [] := by
        cases hm : PortOrigin.First.moves r.net with
        | nil => rfl
        | cons x xs => rw [hm] at hNext; cases hNext
      have hStop : NoActivePair nativeSignature r.net := by
        intro i j a b live
        have hMem := (PortOrigin.First.mem_moves r.net ⟨i, j, a, b⟩).mpr live
        rw [hNil] at hMem; cases hMem
      exact ⟨[], r, .nil, hStop, rfl, hLen, hComm, hAnn,
        noPosFans_of_noPosFansNet hNP, (Readback.graphRoot_spec (graphOf r.net) nf).mpr hRoot⟩
    | some m =>
      rw [hNext] at hOk
      dsimp only at hOk
      have hLive : ActiveAt nativeSignature r.net m.i m.j m.a m.b :=
        (PortOrigin.First.mem_moves r.net m).mp (List.mem_of_mem_head? hNext)
      have hRA : (tbl.lookup m.i).getD default = records31G r m.i m.a := by
        rw [hTbl m.i m.a hLive.2.1]; rfl
      have hRB : (tbl.lookup m.j).getD default = records31G r m.j m.b := by
        rw [hTbl m.j m.b hLive.2.2.1]; rfl
      have hHA : (htbl.lookup m.i).getD none =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past m.i := by
        rw [hHtbl m.i m.a hLive.2.1]; rfl
      have hHB : (htbl.lookup m.j).getD none =
          FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past m.j := by
        rw [hHtbl m.j m.b hLive.2.2.1]; rfl
      let rA := (tbl.lookup m.i).getD default
      let rB := (tbl.lookup m.j).getD default
      let hA := (htbl.lookup m.i).getD none
      let hB := (htbl.lookup m.j).getD none
      let isFan := m.a == .dupPos && m.b == .dupNeg
      let bPM := if isFan then polMixDecision31G rA rB else false
      let bCmp :=
        match hA, hB with
        | some p, some n => (p.owner, p.base.cut) == (n.owner, n.base.cut)
        | _, _ => false
      cases hAg : (if isFan then bPM == bCmp else true) with
      | false =>
        change (if !(if isFan then bPM == bCmp else true) then false else _) = true at hOk
        rw [hAg] at hOk; simp at hOk
      | true =>
        change (if !(if isFan then bPM == bCmp else true) then false else _) = true at hOk
        rw [hAg] at hOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
        cases hRhs : nativeRhs bPM m.a m.b with
        | none => rw [hRhs] at hOk; cases hOk
        | some rhs =>
          rw [hRhs] at hOk
          have hStepPair :
              nativeRhs (polMixOracle31G r m.i m.j) m.a m.b = some rhs ∧
              actionOf m.a m.b bPM = actionOf m.a m.b (polMixOracle31G r m.i m.j) ∧
              nativeRhs (FrontCopyFanHistory.compareRequests r m.i m.j) m.a m.b = some rhs ∧
              actionOf m.a m.b bPM = actionOf m.a m.b (FrontCopyFanHistory.compareRequests r m.i m.j) := by
            by_cases hfan : m.a = .dupPos ∧ m.b = .dupNeg
            · obtain ⟨ha, hb⟩ := hfan
              have hcond : isFan = true := by simp [isFan, ha, hb]
              have hbit : bPM = polMixOracle31G r m.i m.j := by
                simp only [bPM, hcond, ↓reduceIte, rA, rB, hRA, hRB, ha, hb]; rfl
              have hCmp_eq : bCmp = FrontCopyFanHistory.compareRequests r m.i m.j := by
                simp only [bCmp, hA, hB, hHA, hHB, FrontCopyFanHistory.compareRequests,
                  FrontCopyFanHistory.keyAt, FrontCopyFanHistory.requestAt, hBase]
                cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past m.i <;>
                  cases FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past m.j <;> rfl
              rw [hcond] at hAg; simp only [↓reduceIte, beq_iff_eq] at hAg
              have hEqO : polMixOracle31G r m.i m.j = FrontCopyFanHistory.compareRequests r m.i m.j := by
                rw [← hbit, hAg, hCmp_eq]
              rw [hbit] at hRhs
              exact ⟨hRhs, by rw [hbit], hEqO ▸ hRhs, by rw [hbit, hEqO]⟩
            · have hcond : isFan = false := by
                simp only [isFan]; cases h1 : m.a <;> cases h2 : m.b <;> simp_all
              have hIrrel : ∀ b1 b2, nativeRhs b1 m.a m.b = nativeRhs b2 m.a m.b := by
                intro b1 b2; cases b1 <;> cases b2 <;>
                  (cases h1 : m.a <;> cases h2 : m.b <;> first | rfl | exact False.elim (hfan ⟨h1, h2⟩))
              refine ⟨(hIrrel _ _).trans hRhs, ?_, (hIrrel _ _).trans hRhs, ?_⟩
              · simp [actionOf, show (m.a == .dupPos && m.b == .dupNeg) = false from hcond]
              · simp [actionOf, show (m.a == .dupPos && m.b == .dupNeg) = false from hcond]
          let act := actionOf m.a m.b bPM
          let fr : Frame := ⟨r.net, m.i, m.j, act⟩
          let s : RefState := ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs, fr :: r.past⟩
          have hFrPM31 : fr = frameOf polMixOracle31G r m.i m.j m.a m.b := by
            simp [fr, act, frameOf, hStepPair.2.1]
          have hFrCmp : fr = frameOf FrontCopyFanHistory.compareRequests r m.i m.j m.a m.b := by
            simp [fr, act, frameOf, hStepPair.2.2.2]
          have hFirePM31 : RefFire polMixOracle31G r fr s := by
            dsimp only [s]; rw [hFrPM31]; exact RefFire.fire hLive hStepPair.1
          have hFirePM : RefFire compPolMixOracle r fr s := by
            rw [compPolMix_eq_polMix_oracle]; exact hFirePM31
          have hFireCmp : RefFire FrontCopyFanHistory.compareRequests r fr s := by
            dsimp only [s]; rw [hFrCmp]; exact RefFire.fire hLive hStepPair.2.2.1
          have wfS : s.net.WellFormed nativeSignature [.neg] := hFirePM31.wellFormed wf
          have hTyped : ValidRHS nativeSignature m.a m.b rhs := nativeRhs_valid _ _ _ _ hRhs
          have hRhsNodup : (rhs.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed hTyped
          have hInitEq : s.initialNet = r.initialNet := hFirePM31.initialNet_eq
          have hBase' : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
              SourceForkRequests.lookup A t := by
            funext id
            have hfk : SourcePlacementRecovery.fork? s id = SourcePlacementRecovery.fork? r id := by
              simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hInitEq]
            rw [hfk]; exact congrFun hBase id
          have hInit31 : refInitialNet31G s = refInitialNet31G r := refInitialNet_step hFirePM31
          have hTbl' : ∀ id tg, (id, tg) ∈ s.net.nodes →
              (stepRecordTable31G tbl r.net.nextId m.a m.b rA rB rhs).lookup id = some (records31G s id tg) := by
            intro id tg hm
            change (id, tg) ∈ (contract nativeSignature r.net m.i m.j m.a m.b rhs).nodes at hm
            rw [FanExchangeGraph.contract_member] at hm
            unfold stepRecordTable31G
            rcases hm with ⟨hmR, _, _⟩ | ⟨k, hk, rfl⟩
            · have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem hmR
              rw [lookup_append_right]
              · rw [hTbl id tg hmR]
                congr 1
                simp only [records31G, hInit31, s, history31G, advance31G, fr, if_pos hlt]
              · intro p hp
                obtain ⟨⟨k', tg'⟩, _, rfl⟩ := List.mem_map.mp hp
                dsimp only; omega
            · rw [lookup_append_left _ _ _ _ (lookup_map_shift_unique rhs.nodes r.net.nextId _ hRhsNodup hk)]
              congr 1
              have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
              have hsub : r.net.nextId + k - r.net.nextId = k := by omega
              rw [records31G, hInit31]
              simp only [s, history31G, advance31G, fr, act, actionOf, if_neg hge, hsub]
              change absorbedChildRecord31G m.a m.b (polMixDecision31G rA rB) rA rB k tg =
                absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G r m.i m.a) (records31G r m.j m.b))
                  (records31G r m.i m.a) (records31G r m.j m.b) k tg
              change rA = records31G r m.i m.a at hRA
              change rB = records31G r m.j m.b at hRB
              rw [hRA, hRB]
          have hHtbl' : ∀ id tg, (id, tg) ∈ s.net.nodes →
              (stepHistTable htbl r.net.nextId act hA hB rhs).lookup id =
                some (FrontCopyFanHistory.history (SourceForkRequests.lookup A t) s.past id) := by
            intro id tg hm
            change (id, tg) ∈ (contract nativeSignature r.net m.i m.j m.a m.b rhs).nodes at hm
            rw [FanExchangeGraph.contract_member] at hm
            unfold stepHistTable
            rcases hm with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
            · have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem hmR
              rw [lookup_append_right]
              · rw [hHtbl id tg hmR]
                congr 1
                simp only [s, FrontCopyFanHistory.history, FrontCopyFanHistory.advance, fr, if_pos hlt]
                simp [hmi, hmj]
              · intro p hp
                obtain ⟨⟨k', tg'⟩, _, rfl⟩ := List.mem_map.mp hp
                dsimp only; omega
            · dsimp only
              have hLu := lookup_map_shift_unique rhs.nodes r.net.nextId
                (fun k _ =>
                  match act.pairing with
                  | some true => none
                  | some false => do let p ← hA; let n ← hB; FrontCopyFanHistory.born p n k
                  | none =>
                    if act.positive = Tag.dupPos then hA.map ResidualRequests.Descriptor.asFront
                    else if act.negative = Tag.dupNeg then hB.map ResidualRequests.Descriptor.asFront
                    else none) hRhsNodup hk
              rw [lookup_append_left _ _ _ _ hLu]
              congr 1
              have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
              have hsub : r.net.nextId + k - r.net.nextId = k := by omega
              simp only [s, FrontCopyFanHistory.history, FrontCopyFanHistory.advance, fr, if_neg hge, hsub]
              change hA = _ at hHA
              change hB = _ at hHB
              rw [hHA, hHB]
              rfl
          obtain ⟨fs, z, trRest, hStop, hPast, hLen, hComm, hAnn, hNP, hRoot⟩ :=
            ih wfS hBase' hTbl' hHtbl' hOk
          refine ⟨fr :: fs, z, .cons ⟨hFireCmp, hFirePM⟩ trRest, hStop, ?_, hLen, hComm, hAnn, hNP, hRoot⟩
          rw [hPast]; simp [s, List.append_assoc]

theorem allObligationsClosed_of_audit {A : Placement} {t : ClosedTerm} {nf : Term}
    {fuel nCom nComm nAnn : Nat}
    (hAud : alignedHaltAudit A t.term nf fuel nCom nComm nAnn = true)
    (hNF : t.term.NormalFormOf nf) :
    AllObligationsClosedFor A t nf nCom nComm nAnn := by
  have wf0 : (refInit A t.term).net.WellFormed nativeSignature [.neg] :=
    compileRoot_wellFormed A t.term t.closed
  have hNodup0 : ((refInit A t.term).net.nodes.map Prod.fst).Nodup :=
    ReachableNodeIds.of_wellFormed wf0
  have hBase0 : (fun id => (SourcePlacementRecovery.fork? (refInit A t.term) id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t.term := by
    funext id; rw [SourcePlacementRecovery.fork_of_steps (o := compPolMixOracle) t.closed (k := 0) .nil id]; rfl
  have hTbl0 : ∀ id tg, (id, tg) ∈ (refInit A t.term).net.nodes →
      (initRecordTable31G (refInit A t.term).net).lookup id = some (records31G (refInit A t.term) id tg) := by
    intro id tg hm
    rw [initRecordTable31G_eq]
    exact lookup_map_unique (refInit A t.term).net.nodes (initRecord31G (refInit A t.term).net) hNodup0 hm
  have hHtbl0 : ∀ id tg, (id, tg) ∈ (refInit A t.term).net.nodes →
      (initHistTable (SourceForkRequests.lookup A t.term) (refInit A t.term).net).lookup id =
        some (FrontCopyFanHistory.history (SourceForkRequests.lookup A t.term) (refInit A t.term).past id) := by
    intro id tg hm
    exact lookup_map_unique (refInit A t.term).net.nodes
      (fun i _ => (SourceForkRequests.lookup A t.term i).map ResidualRequests.Descriptor.initial) hNodup0 hm
  obtain ⟨fs, z, trAl, hStop, hPast, hLen, hComm, hAnn, hNP, hRoot⟩ :=
    alignedHaltAuditAux_sound wf0 hBase0 hTbl0 hHtbl0 hAud
  have hPast' : z.past = fs.reverse := by simpa [refInit] using hPast
  have hFsLen : fs.length = nCom := by simpa [hPast'] using hLen
  have hFsComm : fs.countP (fun f => f.action.pairing == some false) = nComm := by
    simpa [hPast', List.countP_reverse] using hComm
  have hFsAnn : fs.countP (fun f => f.action.pairing == some true) = nAnn := by
    simpa [hPast', List.countP_reverse] using hAnn
  have hMain := allObligationsClosed_of_aligned_halt trAl hStop hNP hRoot hNF
  rw [hFsLen, hFsComm, hFsAnn] at hMain
  exact hMain

private theorem selfId_nf : selfIdTerm.NormalFormOf idTerm :=
  Term.normalizeFor_sound (fuel := 20) (t := selfIdTerm) (u := idTerm) (by decide)

private theorem c22_nf : c22Term.NormalFormOf (TwoCommReadbackExample.numeral 4) :=
  Term.normalizeFor_sound (fuel := 40) (t := c22Term) (u := TwoCommReadbackExample.numeral 4) (by decide)

private theorem c23_nf : c23Term.NormalFormOf (TwoCommReadbackExample.numeral 9) :=
  Term.normalizeFor_sound (fuel := 60) (t := c23Term) (u := TwoCommReadbackExample.numeral 9) (by decide)

private theorem c32_nf : c32Term.NormalFormOf (TwoCommReadbackExample.numeral 8) :=
  Term.normalizeFor_sound (fuel := 60) (t := c32Term) (u := TwoCommReadbackExample.numeral 8) (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem selfId_aligned_audit :
    alignedHaltAudit allLAPP selfIdTerm idTerm 12 8 0 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem c22_aligned_audit :
    alignedHaltAudit allLAPP c22Term (TwoCommReadbackExample.numeral 4) 55 47 2 6 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
private theorem c23_aligned_audit :
    alignedHaltAudit allLAPP c23Term (TwoCommReadbackExample.numeral 9) 96 89 6 12 = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem c32_aligned_audit :
    alignedHaltAudit allLAPP c32Term (TwoCommReadbackExample.numeral 8) 122 114 6 18 = true := by decide +kernel

/-- **Concrete Unified Closure 1 (`selfId → I`, 8 commits, 0 COMMs, 1 ANN, ALL schedules, `NearLinearRAM c=1`)** -/
theorem selfId_all_obligations_closed :
    AllObligationsClosedFor allLAPP ⟨selfIdTerm, selfIdTerm_closed⟩ idTerm 8 0 1 ∧
    AllObligationsClosed allLAPP ⟨selfIdTerm, selfIdTerm_closed⟩ idTerm :=
  let h := allObligationsClosed_of_audit selfId_aligned_audit selfId_nf
  ⟨h, 8, 0, 1, h⟩

/-- **Concrete Unified Closure 2 (`C2 C2 → C4`, 47 commits, 2 bilateral COMMs, 6 ANNs, ALL schedules, `NearLinearRAM c=1`)** -/
theorem c22_all_obligations_closed :
    AllObligationsClosedFor allLAPP ⟨c22Term, c22Term_closed⟩ (TwoCommReadbackExample.numeral 4) 47 2 6 ∧
    AllObligationsClosed allLAPP ⟨c22Term, c22Term_closed⟩ (TwoCommReadbackExample.numeral 4) :=
  let h := allObligationsClosed_of_audit c22_aligned_audit c22_nf
  ⟨h, 47, 2, 6, h⟩

set_option maxRecDepth 2000 in
/-- **Concrete Unified Closure 3 (`C2 C3 → C9`, 89 commits, 6 COMMs, 12 ANNs, ALL schedules, `NearLinearRAM c=1`)** -/
theorem c23_all_obligations_closed :
    AllObligationsClosedFor allLAPP ⟨c23Term, c23Term_closed⟩ (TwoCommReadbackExample.numeral 9) 89 6 12 ∧
    AllObligationsClosed allLAPP ⟨c23Term, c23Term_closed⟩ (TwoCommReadbackExample.numeral 9) :=
  let h := allObligationsClosed_of_audit c23_aligned_audit c23_nf
  ⟨h, 89, 6, 12, h⟩

set_option maxRecDepth 2000 in
/-- **Concrete Unified Closure 4 (`C3 C2 → C8`, 114 commits, 6 COMMs, 18 ANNs, ALL schedules, `NearLinearRAM c=1`)** -/
theorem c32_all_obligations_closed :
    AllObligationsClosedFor allLAPP ⟨c32Term, c32Term_closed⟩ (TwoCommReadbackExample.numeral 8) 114 6 18 ∧
    AllObligationsClosed allLAPP ⟨c32Term, c32Term_closed⟩ (TwoCommReadbackExample.numeral 8) :=
  let h := allObligationsClosed_of_audit c32_aligned_audit c32_nf
  ⟨h, 114, 6, 18, h⟩

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part3B

open S8S10
open S8S10.Schedule
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part1
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement
open S8S10.CompPolMixBridge.CanonicalAgreements
open ContractWire ContractWire.Connectivity ContractWirePath

/-! ============================================================================
    PART 3B — PARAMETRIC `∀ n ≥ 2`, `churchId n → I` (`4n + 2` commits, `0` COMMs, `n - 1` ANNs)
    ALL-SCHEDULE `O1 + O2 + O3 + O4 + B2 + B3 (10/10) + B5-W2 (NearLinearRAM c=1)`!
    ============================================================================ -/

def idTerm : Term := .lam (.var 0)

def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)

def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))

def churchId (n : Nat) : Term := .app (church n) idTerm

theorem iter_scoped (n : Nat) {k : Nat} {f x : Term} (hf : f.Scoped k) (hx : x.Scoped k) :
    (iter n f x).Scoped k := by
  induction n with
  | zero => exact hx
  | succ _ ih => exact ⟨hf, ih⟩

theorem churchId_closed (n : Nat) : (churchId n).Closed :=
  ⟨iter_scoped n (by decide : 1 < 0 + 1 + 1) (by decide : 0 < 0 + 1 + 1), (by decide : 0 < 0 + 1)⟩

theorem alignedStep_of_nonfan {o o₁ o₂ : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) (hplain : f.action.pairing = none) :
    AlignedStep o₁ o₂ r f u :=
  ⟨FixedReference.switch_nonfan step hplain o₁, FixedReference.switch_nonfan step hplain o₂⟩

theorem alignedTrace_of_nonfan {o o₁ o₂ : Oracle} {fs : List Frame} {r u : RefState}
    (tr : Trace (RefFire o) fs r u) (hplain : ∀ f ∈ fs, f.action.pairing = none) :
    Trace (AlignedStep o₁ o₂) fs r u := by
  induction tr with
  | nil => exact .nil
  | cons e _ ih =>
    exact .cons (alignedStep_of_nonfan e (hplain _ List.mem_cons_self))
      (ih fun g hg => hplain g (List.mem_cons_of_mem _ hg))

theorem polMixDecision31G_lamDup_self (rA rB : Record31G) :
    polMixDecision31G
      (absorbedChildRecord31G .lam .dupNeg false rA rB 2 .dupPos)
      (absorbedChildRecord31G .lam .dupNeg false rA rB 3 .dupNeg) = true := by
  unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G
  cases rB.acc0 <;> simp [absorbMgr31G, absorbOne31G, polMixDecision31G]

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

/-- **Unconditional Aligned 2-Step Identity Duplication Lemma**:
    Fires `LAM × DUP−` followed by `ANN` directly under
    `AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle` —
    BOTH `FrontCopyFanHistory.compareRequests` and `compPolMixOracle` decide `true` (`ANN`)
    unconditionally on the newborn `(b + 2, b + 3)` self-annihilating fan pair! -/
theorem identity_dup_ann_two_steps_aligned {A : Placement} {t : Term} (ct : t.Closed)
    {ps : List Frame} {r : RefState} {p n : Nat} {c1 c2 : Endpoint}
    (pre : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) ps (refInit A t) r)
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
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) [f1, f2] r u ∧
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
  let f1 := frameOf FrontCopyFanHistory.compareRequests r p n .lam .dupNeg
  let mid : RefState :=
    ⟨contract nativeSignature g p n .lam .dupNeg IdentityNativeMeeting.nativePatch, f1 :: r.past⟩
  have step1Cmp : RefFire FrontCopyFanHistory.compareRequests r f1 mid :=
    RefFire.fire active1 (IdentityNativeMeeting.native_patch _)
  have step1Aligned : AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle r f1 mid :=
    alignedStep_of_nonfan step1Cmp rfl
  have wfMid : mid.net.WellFormed nativeSignature [.neg] := step1Cmp.wellFormed wf
  have active2 : ActiveAt nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg :=
    IdentityNativeMeeting.native_active reg active1 hself
  -- Proof that `FrontCopyFanHistory.compareRequests mid (b + 2) (b + 3) = true`
  have hCmpTrue : FrontCopyFanHistory.compareRequests mid (b + 2) (b + 3) = true := by
    have trMidCmp : Trace (RefFire FrontCopyFanHistory.compareRequests) (ps ++ [f1]) (refInit A t) mid :=
      (alignedTrace_left pre).append (.cons step1Cmp .nil)
    obtain ⟨d, hd, _⟩ := FrontCopyFanHistory.represents ct trMidCmp.steps active2.2.1 (.inl rfl)
    have hReqEq : FrontCopyFanHistory.requestAt mid (b + 3) = FrontCopyFanHistory.requestAt mid (b + 2) := by
      unfold FrontCopyFanHistory.requestAt
      change FrontCopyFanHistory.advance _ f1 (b + 3) = FrontCopyFanHistory.advance _ f1 (b + 2)
      unfold FrontCopyFanHistory.advance
      have hnb2 : ¬ (b + 2 < r.net.nextId) := by change ¬ (b + 2 < b); omega
      have hnb3 : ¬ (b + 3 < r.net.nextId) := by change ¬ (b + 3 < b); omega
      simp [f1, frameOf, actionOf, hnb2, hnb3]
    have hd3 : FrontCopyFanHistory.requestAt mid (b + 3) = some d := hReqEq.trans hd
    unfold FrontCopyFanHistory.compareRequests FrontCopyFanHistory.keyAt
    rw [hd, hd3]
    simp
  -- Proof that `compPolMixOracle mid (b + 2) (b + 3) = true`
  have hPMTrue : compPolMixOracle mid (b + 2) (b + 3) = true := by
    rw [compPolMix_eq_polMix_oracle]
    change polMixDecision31G (records31G mid (b + 2) .dupPos) (records31G mid (b + 3) .dupNeg) = true
    have hInit31 : refInitialNet31G mid = refInitialNet31G r := refInitialNet_step step1Cmp
    have hnb2 : ¬ (b + 2 < r.net.nextId) := by change ¬ (b + 2 < b); omega
    have hnb3 : ¬ (b + 3 < r.net.nextId) := by change ¬ (b + 3 < b); omega
    have hsub2 : b + 2 - r.net.nextId = 2 := by change b + 2 - b = 2; omega
    have hsub3 : b + 3 - r.net.nextId = 3 := by change b + 3 - b = 3; omega
    have hRec2 : records31G mid (b + 2) .dupPos =
        absorbedChildRecord31G .lam .dupNeg false (records31G r p .lam) (records31G r n .dupNeg) 2 .dupPos := by
      rw [records31G, hInit31]
      simp only [mid, history31G, advance31G, f1, frameOf, actionOf, if_neg hnb2, hsub2]
      rfl
    have hRec3 : records31G mid (b + 3) .dupNeg =
        absorbedChildRecord31G .lam .dupNeg false (records31G r p .lam) (records31G r n .dupNeg) 3 .dupNeg := by
      rw [records31G, hInit31]
      simp only [mid, history31G, advance31G, f1, frameOf, actionOf, if_neg hnb3, hsub3]
      rfl
    rw [hRec2, hRec3]
    exact polMixDecision31G_lamDup_self _ _
  let f2 := frameOf FrontCopyFanHistory.compareRequests mid (b + 2) (b + 3) .dupPos .dupNeg
  let u : RefState :=
    ⟨contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch, f2 :: mid.past⟩
  have hf2Eq : frameOf compPolMixOracle mid (b + 2) (b + 3) .dupPos .dupNeg = f2 := by
    unfold f2 frameOf; rw [hCmpTrue, hPMTrue]
  have step2Cmp : RefFire FrontCopyFanHistory.compareRequests mid f2 u :=
    RefFire.fire active2 (by rw [hCmpTrue]; exact ann_patch_eq)
  have step2PM : RefFire compPolMixOracle mid f2 u := by
    rw [← hf2Eq]
    have hfire : RefFire compPolMixOracle mid
        (frameOf compPolMixOracle mid (b + 2) (b + 3) .dupPos .dupNeg)
        ⟨contract nativeSignature mid.net (b + 2) (b + 3) .dupPos .dupNeg IdentityBetaContext.patch,
         frameOf compPolMixOracle mid (b + 2) (b + 3) .dupPos .dupNeg :: mid.past⟩ :=
      RefFire.fire active2 (by rw [hPMTrue]; exact ann_patch_eq)
    simpa [u, hf2Eq] using hfire
  have step2Aligned : AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle mid f2 u :=
    ⟨step2Cmp, step2PM⟩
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
  have hbEq : b = r.net.nextId := rfl
  refine ⟨f1, f2, u, .cons step1Aligned (.cons step2Aligned .nil), rfl, by simp [f2, frameOf, hCmpTrue],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- **Unconditional Aligned `DupTree` Elimination Theorem**:
    Eliminates an arbitrary-size binary `.dupNeg` tree facing a copy of `idTerm`
    directly under `AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle`! -/
theorem DupTree.elim_identity_aligned {A : Placement} {t : Term} (ct : t.Closed)
    {ps : List Frame} {r : RefState} {p : Nat} {fs : List Nat} {ls : List Endpoint}
    (pre : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) ps (refInit A t) r)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hlam : (p, .lam) ∈ r.net.nodes)
    (hself : r.net.HasWire (.port p 1) (.port p 2))
    (tree : DupTree r.net (.port p 0) fs ls)
    (hpNotF : p ∉ fs)
    (hpAwayL : ∀ e ∈ ls, e.away p p)
    (hfAwayL : ∀ x ∈ fs, ∀ e ∈ ls, e.away x x) :
    ∃ (trace : List Frame) (u : RefState) (ids : List Nat),
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) trace r u ∧
      trace.length = 2 * fs.length ∧
      trace.countP (fun f => f.action.pairing == some false) = 0 ∧
      trace.countP (fun f => f.action.pairing == some true) = fs.length ∧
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
        r.net.HasWire x y → u.net.HasWire x y) := by
  suffices aux : ∀ (m : Nat) (ps : List Frame) (r : RefState) (p : Nat) (fs : List Nat) (ls : List Endpoint),
      fs.length ≤ m →
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) ps (refInit A t) r →
      r.net.WellFormed nativeSignature [.neg] →
      (p, .lam) ∈ r.net.nodes →
      r.net.HasWire (.port p 1) (.port p 2) →
      DupTree r.net (.port p 0) fs ls →
      p ∉ fs →
      (∀ e ∈ ls, e.away p p) →
      (∀ x ∈ fs, ∀ e ∈ ls, e.away x x) →
      ∃ (trace : List Frame) (u : RefState) (ids : List Nat),
        Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) trace r u ∧
        trace.length = 2 * fs.length ∧
        trace.countP (fun f => f.action.pairing == some false) = 0 ∧
        trace.countP (fun f => f.action.pairing == some true) = fs.length ∧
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
          r.net.HasWire x y → u.net.HasWire x y) from
    aux fs.length ps r p fs ls (Nat.le_refl _) pre wf hlam hself tree hpNotF hpAwayL hfAwayL
  intro m
  induction m with
  | zero =>
    intro ps r p fs ls hm _ wf hlam hself tree _ _ _
    cases tree with
    | @leaf _ leaf wire =>
      refine ⟨[], r, [p], .nil, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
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
    | fork => simp at hm
  | succ m ih =>
    intro ps r p fs ls hm pre wf hlam hself tree hpNotF hpAwayL hfAwayL
    cases tree with
    | @leaf _ leaf wire =>
      refine ⟨[], r, [p], .nil, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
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
      obtain ⟨f1, f2, u1, tr12, hf1, hf2, hu1Nodes, hb0C1, hbSelf, hb1C2, hb1Self, hu1Wires⟩ :=
        identity_dup_ann_two_steps_aligned ct pre wf hlam hdup hmeet hself hc1 hc2
          (endpoint_away_pair hc1AwayP hc1AwayD) (endpoint_away_pair hc2AwayP hc2AwayD)
      let b := r.net.nextId
      have pre1 := pre.append tr12
      have wf1 : u1.net.WellFormed nativeSignature [.neg] :=
        FixedReference.wellFormed_trace wf (alignedTrace_left tr12)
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
      obtain ⟨trL, u2, idsL, htrL, hlenL, hcommL, hannL, hidsLenL, hidsPropL, hidsWireL, hu2Nodes, hu2Wires⟩ :=
        ih (ps ++ [f1, f2]) u1 b fl ll hflLe pre1 wf1 hbLam hbSelf hLeft1 hbNotL
          (fun e he => (hEndsR e (left.leaf_mem_ends e he)).1)
          (fun x hx e he => hfAwayL x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)) e (List.mem_append_left _ he))
      have pre2 := pre1.append htrL
      have wf2 : u2.net.WellFormed nativeSignature [.neg] :=
        FixedReference.wellFormed_trace wf1 (alignedTrace_left htrL)
      have hb1Lam2 : (b + 1, .lam) ∈ u2.net.nodes :=
        (hu2Nodes (b + 1) .lam).mpr (.inl ⟨hb1Lam, by omega, hb1NotL⟩)
      have hb1Self2 : u2.net.HasWire (.port (b + 1) 1) (.port (b + 1) 2) :=
        hu2Wires _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun x hx => ⟨⟨fun h => hb1NotL (h ▸ hx), fun h => hb1NotL (h ▸ hx)⟩,
                        ⟨fun h => hb1NotL (h ▸ hx), fun h => hb1NotL (h ▸ hx)⟩⟩)
          hb1Self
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
              · have hxw' := hxAwayFL w hw; rw [hxw] at hxw'; exact hxw'.1 rfl
              · rcases hx with rfl | ⟨e, he, rfl | rfl⟩
                · exact (hEndsR _ (left.leaf_mem_ends _ hmem)).2.1 rfl
                · exact (rAwayL e he _ hmem).1 rfl
                · exact (rAwayL e he _ hmem).1 rfl
          exact hu2Wires x y hxAwayB hyAwayB (fun z hz => ⟨hxAwayFL z hz, hyAwayFL z hz⟩) hxy
        exact hRight1.transport
          (fun id hid hm => (hu2Nodes id .dupNeg).mpr (.inl ⟨hm, fun h => hbNotR (h ▸ hid), fun h => disjF id h hid⟩))
          (fun y hy => hTargetAway (.inl rfl) hy)
          (fun x y hx hxy => hTargetAway (.inr hx) hxy)
      obtain ⟨trR, u3, idsR, htrR, hlenR, hcommR, hannR, hidsLenR, hidsPropR, hidsWireR, hu3Nodes, hu3Wires⟩ :=
        ih ((ps ++ [f1, f2]) ++ trL) u2 (b + 1) fr lr hfrLe pre2 wf2 hb1Lam2 hb1Self2 hRight2 hb1NotR
          (fun e he => (hEndsR e (right.leaf_mem_ends e he)).2)
          (fun x hx e he => hfAwayL x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)) e (List.mem_append_right _ he))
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
      refine ⟨[f1, f2] ++ trL ++ trR, u3, idsL ++ idsR, (tr12.append htrL).append htrR, ?_, ?_, ?_, ?_⟩
      · simp [hlenL, hlenR]; omega
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hcommL, hcommR]
        decide +kernel
      · simp only [List.countP_append, List.countP_cons, List.countP_nil, hf1, hf2, hannL, hannR]
        have h1 : ((actionOf .lam .dupNeg false).pairing == some true) = false := by decide
        have h2 : ((actionOf .dupPos .dupNeg true).pairing == some true) = true := by decide
        simp [h1, h2]; omega
      · refine ⟨by simp [hidsLenL, hidsLenR], ?_, ?_, ?_, ?_⟩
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

/-- **PART 3B HEADLINE THEOREM**:
    Parametric `∀ n ≥ 2`, `churchId n → I` (`4n + 2` commits, `0` COMMs, `n - 1` ANNs) —
    ALL-SCHEDULE `O1 + O2 + O3 + O4 + B2 + B3 (10/10) + B5-W2 (NearLinearRAM c=1)`! -/
theorem churchId_all_obligations_closed (n : Nat) (hn : 2 ≤ n) :
    AllObligationsClosedFor allLAPP ⟨churchId n, churchId_closed n⟩ idTerm (4 * n + 2) 0 (n - 1) ∧
    AllObligationsClosed allLAPP ⟨churchId n, churchId_closed n⟩ idTerm := by
  let t := churchId n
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
  -- 2. Stage 1 (2 unpaired steps): FrozenHeadBeta.two_firings lifted to `AlignedStep`!
  have hTwo := FrozenHeadBeta.two_firings FrontCopyFanHistory.compareRequests (b := body) (x := idTerm) ct
  let r1 := FrozenHeadBeta.afterBeta body idTerm
  let trHead : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle)
      [FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm]
      (refInit allLAPP t) r1 :=
    .cons (alignedStep_of_nonfan hTwo.1 rfl) (.cons (alignedStep_of_nonfan hTwo.2 rfl) .nil)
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
  -- 3. Stage 2 (`2 * (n - 1)` aligned steps): Unconditional `DupTree.elim_identity_aligned`!
  let forksF := (tF.nodes.map Prod.fst).reverse
  have hForksLen : forksF.length = n - 1 := by simp [forksF, hLenTF]
  have hIdMem1 : (idNode, .lam) ∈ r1.net.nodes := (hNodes1 idNode .lam).mpr (.inl ⟨hIdMem0, by omega⟩)
  obtain ⟨trDup, rMid, ids, htrDup, hlenDup, hcommDup, hannDup, hidsLen, hidsProp, hidsWire, hMidNodes, hMidWires⟩ :=
    hDupTree1.elim_identity_aligned ct trHead wf1 hIdMem1 hIdSelf1
      (fun h => by have := hForkIdRange idNode (List.mem_reverse.mp h); omega)
      (fun e he => by obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
      (fun x hx e he => by
        have hxR := hForkIdRange x (List.mem_reverse.mp hx)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; rw [mem_range'_iff] at hj; exact ⟨by omega, by omega⟩)
  have wfMid : rMid.net.WellFormed nativeSignature [.neg] :=
    FixedReference.wellFormed_trace wf1 (alignedTrace_left htrDup)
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
  -- 4. Stage 3 & 4 & 5: Pure fan-free cleanup (`2 * n + 2` unpaired steps lifted to `AlignedStep`)!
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
    lam_nfrc_unfold_step FrontCopyFanHistory.compareRequests wfMid ((hMidNodesExact 3 .lam).mpr (.inr (.inl ⟨rfl, rfl⟩)))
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
    hChain3.peel FrontCopyFanHistory.compareRequests wf3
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
    nfrc_annihilate_step FrontCopyFanHistory.compareRequests wf4
      ((hr4NodesExact np .nfrcPos).mpr (.inr (.inl ⟨rfl, rfl⟩))) hnn'Mem
      hNn'Np.symm hLamXNp4 hLamXNn'.symm ⟨by omega, hLamXNeNn'⟩ ⟨by omega, hLamXNeNn'⟩ (fun h => by cases h)
  have wfZ : z.net.WellFormed nativeSignature [.neg] := FixedReference.wellFormed_trace wf4 trAnn
  have hzOnly : ∀ id tag, (id, tag) ∈ z.net.nodes ↔ id = lamX ∧ tag = .lam := by
    intro id tag; rw [hzNodes, hr4NodesExact]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hnp, hnn'⟩
      · exact ⟨rfl, rfl⟩
      · exact (hnp rfl).elim
      · exact (hnn' rfl).elim
    · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, by omega, hLamXNeNn'⟩
  have hPinZ : z.net.HasWire (.pin 0) (.port lamX 0) :=
    hzRetain _ _ trivial ⟨by omega, hLamXNeNn'⟩ hPinLamX4
  obtain ⟨hStopZ, hFanFreeZ, hReadZ⟩ := single_id_lam_terminal_and_reads wfZ hzOnly hPinZ hSelfZ
  -- Combine full aligned trace & compute exact counts
  have trUnfA : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) [fUnf] rMid r3 :=
    alignedTrace_of_nonfan trUnf (fun g hg => by obtain rfl := List.mem_singleton.mp hg; rw [hfUnf]; rfl)
  have trPeelA : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) trPeel r3 r4 :=
    alignedTrace_of_nonfan htrPeel hplainPeel
  have trAnnA : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) [fAnn] r4 z :=
    alignedTrace_of_nonfan trAnn (fun g hg => by obtain rfl := List.mem_singleton.mp hg; rw [hfAnn]; rfl)
  let fsAll := ([FrozenHeadBeta.rotationEvent body idTerm, FrozenHeadBeta.betaEvent body idTerm] ++ trDup) ++
      ([fUnf] ++ trPeel ++ [fAnn])
  have trAll : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fsAll (refInit allLAPP t) z :=
    (trHead.append htrDup).append ((trUnfA.append trPeelA).append trAnnA)
  have hLenAll : fsAll.length = 4 * n + 2 := by
    simp only [fsAll, List.length_append, List.length_cons, List.length_nil, hlenDup, hlenPeel,
      List.length_range']
    change 2 + 2 * forksF.length + (1 + 2 * n + 1) = 4 * n + 2
    rw [hForksLen]; omega
  have hCommPeel : trPeel.countP (fun f => f.action.pairing == some false) = 0 := by
    rw [List.countP_eq_zero]; intro f hf; rw [hplainPeel f hf]; decide
  have hAnnPeel : trPeel.countP (fun f => f.action.pairing == some true) = 0 := by
    rw [List.countP_eq_zero]; intro f hf; rw [hplainPeel f hf]; decide
  have hCommAll : fsAll.countP (fun f => f.action.pairing == some false) = 0 := by
    simp only [fsAll, List.countP_append, List.countP_cons, List.countP_nil, hcommDup, hCommPeel,
      hfUnf, hfAnn]
    change 0 + (0 + 0) + 0 + (0 + 0 + 0 + (0 + 0)) = 0
    rfl
  have hAnnAll : fsAll.countP (fun f => f.action.pairing == some true) = n - 1 := by
    simp only [fsAll, List.countP_append, List.countP_cons, List.countP_nil, hannDup, hAnnPeel,
      hfUnf, hfAnn]
    change 0 + (0 + 0) + forksF.length + (0 + 0 + 0 + (0 + 0)) = n - 1
    rw [hForksLen]; omega
  have hClosedFor := allObligationsClosed_of_aligned_halt (A := allLAPP) (t := ⟨churchId n, churchId_closed n⟩)
    (v := idTerm) trAll hStopZ (noPosFans_of_fanFree hFanFreeZ) hReadZ (churchId_normalizes n)
  rw [hLenAll, hCommAll, hAnnAll] at hClosedFor
  exact ⟨hClosedFor, 4 * n + 2, 0, n - 1, hClosedFor⟩

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part3B

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.RecordEquiv

open S8S10.CompPolMixBridge.Algebra S8S10.CompPolMixBridge.Machine S8S10.CompPolMixBridge.Ref31G

/-- Structural equivalence of `Record31G` modulo an injective `scopeHandle` map `φ` on fan nodes. -/
def Record31GEquivMod (φ : Nat → Nat) (tag : Tag) (r₁ r₂ : Record31G) : Prop :=
  r₂.acc0 = r₁.acc0 ∧
  r₂.acc1 = r₁.acc1 ∧
  r₂.slot = r₁.slot ∧
  r₂.stk = r₁.stk ∧
  ((tag = .dupPos ∨ tag = .dupNeg) → r₂.scopeHandle = φ r₁.scopeHandle) ∧
  r₂.varShiftArg = r₁.varShiftArg ∧
  r₂.varShiftFn = r₁.varShiftFn

theorem polMixDecision31G_equivMod {φ : Nat → Nat} (hinj : Function.Injective φ)
    {rA₁ rA₂ rB₁ rB₂ : Record31G}
    (hA : Record31GEquivMod φ .dupPos rA₁ rA₂)
    (hB : Record31GEquivMod φ .dupNeg rB₁ rB₂) :
    polMixDecision31G rA₂ rB₂ = polMixDecision31G rA₁ rB₁ := by
  unfold polMixDecision31G
  have hScA : rA₂.scopeHandle = φ rA₁.scopeHandle := hA.2.2.2.2.1 (.inl rfl)
  have hScB : rB₂.scopeHandle = φ rB₁.scopeHandle := hB.2.2.2.2.1 (.inr rfl)
  have hScEq : (rA₂.scopeHandle == rB₂.scopeHandle) = (rA₁.scopeHandle == rB₁.scopeHandle) := by
    rw [hScA, hScB]
    by_cases h : rA₁.scopeHandle = rB₁.scopeHandle
    · simp [h]
    · have hne : φ rA₁.scopeHandle ≠ φ rB₁.scopeHandle := fun heq => h (hinj heq)
      rw [beq_false_of_ne h, beq_false_of_ne hne]
  rw [hScEq, hA.2.2.1, hB.2.2.1, hA.2.2.2.1, hB.2.2.2.1]

private theorem absorbOne31G_equivMod {φ : Nat → Nat} {tag : Tag} {op : PolMixOp} {fg : Bool}
    {fh₁ fh₂ : Nat} {r₁ r₂ : Record31G} (h : Record31GEquivMod φ tag r₁ r₂) :
    Record31GEquivMod φ tag (absorbOne31G op fg fh₁ r₁) (absorbOne31G op fg fh₂ r₂) := by
  rcases h with ⟨_, ha1, hsl, hstk, hsc, hva, hvf⟩
  unfold absorbOne31G
  rw [hsl, hstk]
  exact ⟨rfl, congrArg (· || fg) ha1, rfl, rfl, hsc, hva, hvf⟩

private theorem nativeRhs_fan_slots {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (rule : nativeRhs bit a b = some rhs) (hNoNfrcDup : ¬ (a = .nfrcPos ∧ b = .dupNeg))
    {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes)
    (hfan : tg = .dupPos ∨ tg = .dupNeg) :
    (a = .lam ∧ b = .dupNeg ∧ (k = 2 ∨ k = 3)) ∨
    (a = .lapp ∧ b = .dupNeg ∧ (k = 2 ∨ k = 3)) ∨
    (a = .dupPos ∧ b = .app ∧ (k = 2 ∨ k = 3)) ∨
    (a = .dupPos ∧ b = .dupNeg ∧ bit = false ∧ (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3)) ∨
    (a = .dupPos ∧ (b = .frc ∨ b = .nfrcNeg) ∧ k = 2) := by
  have hAll : ∀ a' b' bit', (nativeRhs bit' a' b').all (fun rhs' =>
      rhs'.nodes.all (fun x =>
        !(x.2 == .dupPos || x.2 == .dupNeg) ||
        (a' == .nfrcPos && b' == .dupNeg) ||
        (a' == .lam && b' == .dupNeg && (x.1 == 2 || x.1 == 3)) ||
        (a' == .lapp && b' == .dupNeg && (x.1 == 2 || x.1 == 3)) ||
        (a' == .dupPos && b' == .app && (x.1 == 2 || x.1 == 3)) ||
        (a' == .dupPos && b' == .dupNeg && !bit' && (x.1 == 0 || x.1 == 1 || x.1 == 2 || x.1 == 3)) ||
        (a' == .dupPos && (b' == .frc || b' == .nfrcNeg) && x.1 == 2))) = true := by
    intro a' b' bit'
    cases a' <;> cases b' <;> cases bit' <;> decide +kernel
  have hr := hAll a b bit
  rw [rule] at hr
  have hx := List.all_eq_true.mp hr (k, tg) hm
  have hfanB : (tg == .dupPos || tg == .dupNeg) = true := by
    rcases hfan with rfl | rfl <;> decide
  simp only [hfanB, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hx
  rcases hx with (((((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, h2⟩, h3⟩)
  · exact False.elim (hNoNfrcDup ⟨h1, h2⟩)
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr (.inl ⟨h1, h2, h3⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, h3, by rcases h4 with ((h|h)|h)|h <;> simp [h]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h1, h2, h3⟩)))

private theorem rawChildRecord31G_equivMod {φ : Nat → Nat} {a b : Tag} {same : Bool} {rhs : Net Tag}
    (rule : nativeRhs (if a = .dupPos ∧ b = .dupNeg then same else false) a b = some rhs)
    (hNoNfrcDup : ¬ (a = .nfrcPos ∧ b = .dupNeg))
    {rA₁ rA₂ rB₁ rB₂ : Record31G}
    (hA : Record31GEquivMod φ a rA₁ rA₂)
    (hB : Record31GEquivMod φ b rB₁ rB₂)
    {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) :
    Record31GEquivMod φ tg
      (rawChildRecord31G a b same rA₁ rB₁ k tg)
      (rawChildRecord31G a b same rA₂ rB₂ k tg) := by
  rcases hA with ⟨_, _, hasl, hastk, hasc, hava, havf⟩
  rcases hB with ⟨_, _, hbsl, hbstk, hbsc, hbva, hbvf⟩
  have hFanCase := fun hfan => nativeRhs_fan_slots rule hNoNfrcDup hm hfan
  by_cases hLD : a = .lam ∧ b = .dupNeg
  · rcases hLD with ⟨rfl, rfl⟩
    unfold rawChildRecord31G; dsimp only
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]
      refine ⟨rfl, rfl, hasl, hastk, ?_, hava, havf⟩
      intro hfan; rcases hFanCase hfan with ⟨_, _, h23⟩ | h | h | h | h <;> (try omega) <;> simp_all
    · simp only [hk, ↓reduceIte]
      exact ⟨rfl, rfl, hbsl, hbstk, fun _ => hbsc (.inr rfl), rfl, rfl⟩
  by_cases hApD : a = .lapp ∧ b = .dupNeg
  · rcases hApD with ⟨rfl, rfl⟩
    unfold rawChildRecord31G; dsimp only
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]
      refine ⟨rfl, rfl, hasl, hastk, ?_, hava, havf⟩
      intro hfan; rcases hFanCase hfan with h | ⟨_, _, h23⟩ | h | h | h <;> (try omega) <;> simp_all
    · simp only [hk, ↓reduceIte]
      exact ⟨rfl, rfl, hbsl, hbstk, fun _ => hbsc (.inr rfl), rfl, rfl⟩
  by_cases hDA : a = .dupPos ∧ b = .app
  · rcases hDA with ⟨rfl, rfl⟩
    unfold rawChildRecord31G; dsimp only
    by_cases hk : k < 2
    · simp only [hk, ↓reduceIte]
      refine ⟨rfl, rfl, hbsl, hbstk, ?_, hbva, hbvf⟩
      intro hfan; rcases hFanCase hfan with h | h | ⟨_, _, h23⟩ | h | h <;> (try omega) <;> simp_all
    · simp only [hk, ↓reduceIte]
      exact ⟨rfl, rfl, hasl, hastk, fun _ => hasc (.inl rfl), rfl, rfl⟩
  by_cases hDD : a = .dupPos ∧ b = .dupNeg
  · rcases hDD with ⟨rfl, rfl⟩
    unfold rawChildRecord31G; dsimp only
    cases same with
    | true =>
      simp only [↓reduceIte]
      refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
      intro hfan; rcases hFanCase hfan with h | h | h | ⟨_, _, hF, _⟩ | h <;> simp_all
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k < 2
      · simp only [hk, ↓reduceIte]
        exact ⟨rfl, rfl, hbsl, hbstk, fun _ => hbsc (.inr rfl), rfl, rfl⟩
      · simp only [hk, ↓reduceIte]
        exact ⟨rfl, rfl, hasl, hastk, fun _ => hasc (.inl rfl), rfl, rfl⟩
  by_cases hDF : a = .dupPos ∧ (b = .frc ∨ b = .nfrcNeg)
  · rcases hDF with ⟨rfl, rfl | rfl⟩
    · unfold rawChildRecord31G; dsimp only
      by_cases hk : (k == 2) = true
      · simp only [hk, ↓reduceIte]; exact ⟨rfl, rfl, hasl, hastk, fun _ => hasc (.inl rfl), hava, havf⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, rfl, hbsl, hbstk, ?_, hbva, hbvf⟩
        intro hfan; rcases hFanCase hfan with h | h | h | h | ⟨_, _, hk2⟩ <;> simp_all
    · unfold rawChildRecord31G; dsimp only
      by_cases hk : (k == 2) = true
      · simp only [hk, ↓reduceIte]; exact ⟨rfl, rfl, hasl, hastk, fun _ => hasc (.inl rfl), hava, havf⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, rfl, hbsl, hbstk, ?_, hbva, hbvf⟩
        intro hfan; rcases hFanCase hfan with h | h | h | h | ⟨_, _, hk2⟩ <;> simp_all
  have hNotFan : ¬ (tg = .dupPos ∨ tg = .dupNeg) := by
    intro hfan
    rcases hFanCase hfan with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hLD ⟨h1, h2⟩
    · exact hApD ⟨h1, h2⟩
    · exact hDA ⟨h1, h2⟩
    · exact hDD ⟨h1, h2⟩
    · exact hDF ⟨h1, h2⟩
  by_cases hLF : a = .lapp ∧ (b = .app ∨ b = .frc ∨ b = .nfrcNeg)
  · rcases hLF with ⟨rfl, rfl | rfl | rfl⟩ <;>
    · unfold rawChildRecord31G; dsimp only
      by_cases hk : (k == 0) = true
      · simp only [hk, ↓reduceIte]; exact ⟨rfl, rfl, hasl, hastk, fun h => (hNotFan h).elim, hava, havf⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, hbsl, hbstk, fun h => (hNotFan h).elim, hbva, hbvf⟩
  by_cases hLmF : a = .lam ∧ (b = .frc ∨ b = .nfrcNeg)
  · rcases hLmF with ⟨rfl, rfl | rfl⟩ <;>
    · unfold rawChildRecord31G; dsimp only
      by_cases hk : (k == 0) = true
      · simp only [hk, ↓reduceIte]; exact ⟨rfl, rfl, hasl, hastk, fun h => (hNotFan h).elim, hava, havf⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun h => (hNotFan h).elim, rfl, rfl⟩
  by_cases hNF : a = .nfrcPos ∧ (b = .dupNeg ∨ b = .app ∨ b = .frc)
  · rcases hNF with ⟨rfl, rfl | rfl | rfl⟩
    · exact False.elim (hNoNfrcDup ⟨rfl, rfl⟩)
    · unfold rawChildRecord31G; dsimp only
      by_cases hk : (k == 0) = true
      · simp only [hk, ↓reduceIte]; exact ⟨rfl, rfl, hbsl, hbstk, fun h => (hNotFan h).elim, hbva, hbvf⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun h => (hNotFan h).elim, rfl, rfl⟩
    · unfold rawChildRecord31G; dsimp only
      by_cases hk : (k == 0) = true
      · simp only [hk, ↓reduceIte]; exact ⟨rfl, rfl, hbsl, hbstk, fun h => (hNotFan h).elim, hbva, hbvf⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun h => (hNotFan h).elim, rfl, rfl⟩
  have hCatch : ∀ r1 r2, rawChildRecord31G a b same r1 r2 k tg =
      match tg with
      | .eraPos | .eraNeg => default
      | _ =>
        { acc0 := false, acc1 := false, mode := .polPos, cacheHit := false,
          slot := 1, stk := [false],
          scopeHandle := max (recordMaxHandle31G r1) (recordMaxHandle31G r2) + 1,
          varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
          acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } := by
    intro r1 r2
    unfold rawChildRecord31G
    cases a <;> cases b <;> first
      | (dsimp only; cases tg <;> rfl)
      | exact (hLD ⟨rfl, rfl⟩).elim
      | exact (hApD ⟨rfl, rfl⟩).elim
      | exact (hDA ⟨rfl, rfl⟩).elim
      | exact (hDD ⟨rfl, rfl⟩).elim
      | exact (hDF ⟨rfl, .inl rfl⟩).elim
      | exact (hDF ⟨rfl, .inr rfl⟩).elim
      | exact (hLF ⟨rfl, .inl rfl⟩).elim
      | exact (hLF ⟨rfl, .inr (.inl rfl)⟩).elim
      | exact (hLF ⟨rfl, .inr (.inr rfl)⟩).elim
      | exact (hLmF ⟨rfl, .inl rfl⟩).elim
      | exact (hLmF ⟨rfl, .inr rfl⟩).elim
      | exact (hNF ⟨rfl, .inl rfl⟩).elim
      | exact (hNF ⟨rfl, .inr (.inl rfl)⟩).elim
      | exact (hNF ⟨rfl, .inr (.inr rfl)⟩).elim
  rw [hCatch rA₁ rB₁, hCatch rA₂ rB₂]
  cases tg <;> exact ⟨rfl, rfl, rfl, rfl, fun h => (hNotFan h).elim, rfl, rfl⟩

theorem absorbedChildRecord31G_equivMod {φ : Nat → Nat} {a b : Tag} {same : Bool} {rhs : Net Tag}
    (rule : nativeRhs (if a = .dupPos ∧ b = .dupNeg then same else false) a b = some rhs)
    (hNoNfrcDup : ¬ (a = .nfrcPos ∧ b = .dupNeg))
    {rA₁ rA₂ rB₁ rB₂ : Record31G}
    (hA : Record31GEquivMod φ a rA₁ rA₂)
    (hB : Record31GEquivMod φ b rB₁ rB₂)
    {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) :
    Record31GEquivMod φ tg
      (absorbedChildRecord31G a b same rA₁ rB₁ k tg)
      (absorbedChildRecord31G a b same rA₂ rB₂ k tg) := by
  have hRaw := rawChildRecord31G_equivMod rule hNoNfrcDup hA hB hm
  unfold absorbedChildRecord31G
  rcases hA with ⟨ha0, ha1, _, _, _, hava, havf⟩
  rcases hB with ⟨hb0, _, _, _, _, hbva, _⟩
  by_cases hLD : a = .lam ∧ b = .dupNeg
  · rcases hLD with ⟨rfl, rfl⟩
    simp only [emittedCoreMgr31G]
    by_cases hk2 : (k == 2) = true
    · simp only [hk2, ↓reduceIte, hb0]
      cases rB₁.acc0 <;> exact absorbOne31G_equivMod (by first | exact hRaw | exact absorbOne31G_equivMod hRaw)
    · by_cases hk3 : (k == 3) = true
      · simp only [hk2, hk3, Bool.false_eq_true, ↓reduceIte, hb0]
        cases rB₁.acc0 <;> exact absorbOne31G_equivMod (by first | exact hRaw | exact absorbOne31G_equivMod hRaw)
      · simp only [hk2, hk3, Bool.false_eq_true, ↓reduceIte]; exact hRaw
  by_cases hApD : a = .lapp ∧ b = .dupNeg
  · rcases hApD with ⟨rfl, rfl⟩
    simp only [emittedCoreMgr31G]
    by_cases hk2 : (k == 2) = true
    · simp only [hk2, ↓reduceIte, hava, hb0]
      by_cases h1 : rA₁.varShiftArg > 0
      · simp only [h1, ↓reduceIte]; exact absorbOne31G_equivMod hRaw
      · simp only [h1, ↓reduceIte]
        cases rB₁.acc0
        · exact hRaw
        · exact absorbOne31G_equivMod hRaw
    · by_cases hk3 : (k == 3) = true
      · simp only [hk2, hk3, Bool.false_eq_true, ↓reduceIte, havf, hb0]
        by_cases h1 : rA₁.varShiftFn > 0
        · simp only [h1, ↓reduceIte]; exact absorbOne31G_equivMod hRaw
        · simp only [h1, ↓reduceIte]
          cases rB₁.acc0
          · exact hRaw
          · exact absorbOne31G_equivMod hRaw
      · simp only [hk2, hk3, Bool.false_eq_true, ↓reduceIte]; exact hRaw
  by_cases hDA : a = .dupPos ∧ b = .app
  · rcases hDA with ⟨rfl, rfl⟩
    simp only [emittedCoreMgr31G]
    by_cases hk2 : (k == 2) = true
    · simp only [hk2, ↓reduceIte, hbva, ha0]
      by_cases h1 : rB₁.varShiftArg > 0
      · simp only [h1, ↓reduceIte]; exact absorbOne31G_equivMod hRaw
      · simp only [h1, ↓reduceIte]
        cases rA₁.acc0
        · exact hRaw
        · exact absorbOne31G_equivMod hRaw
    · by_cases hk3 : (k == 3) = true
      · simp only [hk2, hk3, Bool.false_eq_true, ↓reduceIte, ha1]
        cases rA₁.acc1
        · exact hRaw
        · exact absorbOne31G_equivMod hRaw
      · simp only [hk2, hk3, Bool.false_eq_true, ↓reduceIte]; exact hRaw
  by_cases hDD : a = .dupPos ∧ b = .dupNeg
  · rcases hDD with ⟨rfl, rfl⟩
    simp only [emittedCoreMgr31G]
    cases same with
    | true => simp only [↓reduceIte]; exact hRaw
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk0 : (k == 0) = true
      · simp only [hk0, ↓reduceIte]; exact absorbOne31G_equivMod hRaw
      · by_cases hk1 : (k == 1) = true
        · simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte]; exact absorbOne31G_equivMod hRaw
        · by_cases hk2 : (k == 2) = true
          · simp only [hk0, hk1, hk2, Bool.false_eq_true, ↓reduceIte, ha0]
            cases rA₁.acc0
            · exact hRaw
            · exact absorbOne31G_equivMod hRaw
          · by_cases hk3 : (k == 3) = true
            · simp only [hk0, hk1, hk2, hk3, Bool.false_eq_true, ↓reduceIte, ha1]
              cases rA₁.acc1
              · exact hRaw
              · exact absorbOne31G_equivMod hRaw
            · simp only [hk0, hk1, hk2, hk3, Bool.false_eq_true, ↓reduceIte]; exact hRaw
  have hNone : ∀ r1 r2, emittedCoreMgr31G a b same r1 r2 k = none := by
    intro r1 r2
    unfold emittedCoreMgr31G
    cases a <;> cases b <;> first
      | rfl
      | exact (hLD ⟨rfl, rfl⟩).elim
      | exact (hApD ⟨rfl, rfl⟩).elim
      | exact (hDA ⟨rfl, rfl⟩).elim
      | exact (hDD ⟨rfl, rfl⟩).elim
  rw [hNone rA₁ rB₁, hNone rA₂ rB₂]
  exact hRaw

theorem polMixDecision31G_lamDup_self (rA rB : Record31G) :
    polMixDecision31G
      (absorbedChildRecord31G .lam .dupNeg false rA rB 2 .dupPos)
      (absorbedChildRecord31G .lam .dupNeg false rA rB 3 .dupNeg) = true := by
  unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G
  cases rB.acc0 <;> simp [absorbMgr31G, absorbOne31G, polMixDecision31G]

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.RecordEquiv

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.ShiftsInv

open S8S10 S8S10.CompPolMixBridge.Machine S8S10.CompPolMixBridge.Ref31G
open ContractWire ContractWire.Connectivity ContractWirePath

def idTerm : Term := .lam (.var 0)
def iter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => .app f (iter n f x)
def church (n : Nat) : Term := .lam (.lam (iter n (.var 1) (.var 0)))
def commId : Term := .app (.app (church 2) (church 2)) idTerm

def rootBuilder : Compiler.Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩

def appFnHeader (U : Term) : Compiler.Builder :=
  let b1 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
  (Compiler.emit allLAPP [.fn] (.port 1 2) b1 U).1

def entryU (delta : Nat) : Endpoint → Endpoint
  | .port 0 _ => .port 1 1
  | .port n s => .port (n + delta) s
  | .pin k => .pin k

def collectDepthsOk (g : Net Tag) : Nat → Endpoint → Bool
  | 0, _ => false
  | fuel + 1, sink =>
    match mateOf g sink with
    | some (.port id slot) =>
      match tagOf g id, slot with
      | some .lam, 0 => collectDepthsOk g fuel (.port id 2)
      | some .lapp, 0 => collectDepthsOk g fuel (.port id 2) && collectDepthsOk g fuel (.port id 1)
      | some .app, 2 => collectDepthsOk g fuel (.port id 0) && collectDepthsOk g fuel (.port id 1)
      | _, _ => true
    | _ => true

def climbToLamOk (g : Net Tag) : Nat → Endpoint → Bool
  | 0, _ => false
  | fuel + 1, ep =>
    match mateOf g ep with
    | some (.port id 1) =>
      match tagOf g id with
      | some .dupNeg => climbToLamOk g fuel (.port id 0)
      | _ => true
    | some (.port id 2) =>
      match tagOf g id with
      | some .dupNeg => climbToLamOk g fuel (.port id 0)
      | _ => true
    | _ => true

def HeaderFuelOk (U : Term) : Bool :=
  let g := compileRoot allLAPP (.app U idTerm)
  let B := (appFnHeader U).next
  let fuel := g.nodes.length
  (2 ≤ (appFnHeader U).nodes.length) &&
  collectDepthsOk g (fuel - 1) (.port 1 2) &&
  g.nodes.all (fun (m, _) =>
    if m < B then
      climbToLamOk g fuel (.port m 0) &&
      climbToLamOk g fuel (.port m 1) &&
      climbToLamOk g fuel (.port m 2)
    else true)

def ShiftsFuelOk (t : Term) : Prop :=
  let g := compileRoot allLAPP t
  let fuel := g.nodes.length
  collectDepthsOk g fuel (.port 0 0) = true ∧
  (∀ m tg, (m, tg) ∈ g.nodes → 0 < m →
    climbToLamOk g fuel (.port m 0) = true ∧
    climbToLamOk g fuel (.port m 1) = true ∧
    climbToLamOk g fuel (.port m 2) = true)

theorem tagOf_eq_some_of_mem {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {id : Nat} {tg : Tag} (hm : (id, tg) ∈ g.nodes) : tagOf g id = some tg := by
  have hnd : (g.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed wf
  have hAux : ∀ (ns : List (Nat × Tag)), (ns.map Prod.fst).Nodup → (id, tg) ∈ ns → ns.lookup id = some tg := by
    intro ns; induction ns with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro hnd hm; rcases hd with ⟨k, t'⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.lookup]
      rcases List.mem_cons.mp hm with hEq | htl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
      · have hne : id ≠ k := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(id, tg), htl, rfl⟩)
        rw [beq_false_of_ne hne]; exact ih hnd.2 htl
  exact hAux g.nodes hnd hm

theorem mateOf_eq_some_of_hasWire {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    {u v : Endpoint} (hw : g.HasWire u v) : mateOf g u = some v := by
  have hun : (FanNativeWires.ends g.wires).Nodup := ends_unique wf
  have hAux : ∀ (ws : List Wire), (FanNativeWires.ends ws).Nodup → (u, v) ∈ ws ∨ (v, u) ∈ ws →
      ws.findSome? (fun (x, y) => if x == u then some y else if y == u then some x else none) = some v := by
    intro ws
    induction ws with
    | nil => intro _ h; rcases h with h | h <;> cases h
    | cons w tl ih =>
      intro hnd hmem
      rcases w with ⟨a, b⟩
      simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      obtain ⟨haNot, hbNot, htlNd⟩ := hnd
      have hab : a ≠ b := fun h => haNot (h ▸ List.mem_cons_self)
      simp only [List.findSome?_cons]
      rcases hmem with h1 | h2
      · rcases List.mem_cons.mp h1 with hEq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
        · have hau : a ≠ u := fun h => haNot (List.mem_cons_of_mem _ (h ▸ List.mem_flatMap.mpr ⟨(u, v), htl, by simp⟩))
          have hbu : b ≠ u := fun h => hbNot (h ▸ List.mem_flatMap.mpr ⟨(u, v), htl, by simp⟩)
          simp only [beq_false_of_ne hau, beq_false_of_ne hbu, Bool.false_eq_true, ↓reduceIte]
          exact ih htlNd (.inl htl)
      · rcases List.mem_cons.mp h2 with hEq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          simp [beq_false_of_ne hab]
        · have hau : a ≠ u := fun h => haNot (List.mem_cons_of_mem _ (h ▸ List.mem_flatMap.mpr ⟨(v, u), htl, by simp⟩))
          have hbu : b ≠ u := fun h => hbNot (h ▸ List.mem_flatMap.mpr ⟨(v, u), htl, by simp⟩)
          simp only [beq_false_of_ne hau, beq_false_of_ne hbu, Bool.false_eq_true, ↓reduceIte]
          exact ih htlNd (.inr htl)
  exact hAux g.wires hun hw

theorem mateOf_hasWire {g : Net Tag} {u v : Endpoint} (h : mateOf g u = some v) : g.HasWire u v := by
  unfold mateOf at h
  obtain ⟨l₁, ⟨a, b⟩, l₂, hws, hEq, _⟩ := List.findSome?_eq_some_iff.mp h
  have hm : (a, b) ∈ g.wires := by rw [hws]; simp
  dsimp only at hEq
  split at hEq
  · rename_i h1
    have hau : a = u := beq_iff_eq.mp h1
    have hbv : b = v := Option.some.inj hEq
    subst hau; subst hbv; exact .inl hm
  · split at hEq
    · rename_i _ h2
      have hbu : b = u := beq_iff_eq.mp h2
      have hav : a = v := Option.some.inj hEq
      subst hbu; subst hav; exact .inr hm
    · cases hEq

theorem mateOf_none_of_not_end {g : Net Tag} {u : Endpoint} (h : u ∉ FanNativeWires.ends g.wires) :
    mateOf g u = none := by
  cases hm : mateOf g u with
  | none => rfl
  | some v => exact False.elim (h (FanNativeWires.end_of_wire (mateOf_hasWire hm)))

theorem collectDepths_fuel_mono {g : Net Tag} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (d : Nat) (sink : Endpoint)
    (hok : collectDepthsOk g f₁ sink = true) :
    collectDepthsOk g f₂ sink = true ∧ collectDepths g f₂ d sink = collectDepths g f₁ d sink := by
  induction f₁ generalizing f₂ d sink with
  | zero => simp [collectDepthsOk] at hok
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have hle' : f₁ ≤ f₂ := by omega
      unfold collectDepthsOk at hok ⊢
      unfold collectDepths
      cases hm : mateOf g sink with
      | none => simp
      | some ep =>
        rw [hm] at hok
        cases ep with
        | pin _ => simp
        | port id slot =>
          dsimp only at hok ⊢
          cases ht : tagOf g id with
          | none => simp
          | some tg =>
            rw [ht] at hok
            cases tg <;> cases slot
            all_goals try exact ⟨rfl, rfl⟩
            · have ⟨h1, h2⟩ := ih hle' (d + 1) (.port id 2) hok
              exact ⟨h1, by rw [h2]⟩
            · cases ‹Nat› with
              | zero => exact ⟨rfl, rfl⟩
              | succ s2 =>
                cases s2 with
                | zero =>
                  simp only [Bool.and_eq_true] at hok
                  have ⟨h1a, h2a⟩ := ih hle' d (.port id 0) hok.1
                  have ⟨h1b, h2b⟩ := ih hle' d (.port id 1) hok.2
                  exact ⟨by simp [h1a, h1b], by rw [h2a, h2b]⟩
                | succ _ => exact ⟨rfl, rfl⟩
            · simp only [Bool.and_eq_true] at hok
              have ⟨h1a, h2a⟩ := ih hle' d (.port id 2) hok.1
              have ⟨h1b, h2b⟩ := ih hle' d (.port id 1) hok.2
              exact ⟨by simp [h1a, h1b], by rw [h2a, h2b]⟩

theorem climbToLam_fuel_mono {g : Net Tag} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (ep : Endpoint)
    (hok : climbToLamOk g f₁ ep = true) :
    climbToLamOk g f₂ ep = true ∧ climbToLam g f₂ ep = climbToLam g f₁ ep := by
  induction f₁ generalizing f₂ ep with
  | zero => simp [climbToLamOk] at hok
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have hle' : f₁ ≤ f₂ := by omega
      unfold climbToLamOk at hok ⊢
      unfold climbToLam
      cases hm : mateOf g ep with
      | none => simp
      | some e2 =>
        rw [hm] at hok
        cases e2 with
        | pin _ => simp
        | port id slot =>
          cases slot with
          | zero => exact ⟨rfl, rfl⟩
          | succ s1 =>
            cases s1 with
            | zero =>
              dsimp only at hok ⊢
              cases ht : tagOf g id with
              | none => simp
              | some tg =>
                rw [ht] at hok
                cases tg <;> try exact ⟨rfl, rfl⟩
                exact ih hle' (.port id 0) hok
            | succ s2 =>
              cases s2 with
              | zero =>
                dsimp only at hok ⊢
                cases ht : tagOf g id with
                | none => simp
                | some tg =>
                  rw [ht] at hok
                  cases tg <;> try exact ⟨rfl, rfl⟩
                  exact ih hle' (.port id 0) hok
              | succ _ => exact ⟨rfl, rfl⟩

def mapDepths (φ : Nat → Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  xs.map fun (id, d) => (φ id, d)

theorem lookup_mapDepths {φ : Nat → Nat} (hinj : Function.Injective φ)
    (xs : List (Nat × Nat)) (id : Nat) :
    (mapDepths φ xs).lookup (φ id) = xs.lookup id := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mapDepths, List.map_cons, List.lookup]
    by_cases h : id = k
    · subst h; simp
    · have hne : φ id ≠ φ k := fun heq => h (hinj heq)
      rw [beq_false_of_ne h, beq_false_of_ne hne]
      exact ih

theorem lookup_mapDepths_not_mem {φ : Nat → Nat} (xs : List (Nat × Nat)) {y : Nat}
    (hnot : ∀ p ∈ xs, φ p.1 ≠ y) :
    (mapDepths φ xs).lookup y = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [mapDepths, List.map_cons, List.lookup]
    have hne : y ≠ φ k := (hnot (k, v) List.mem_cons_self).symm
    rw [beq_false_of_ne hne]
    exact ih (fun p hp => hnot p (.tail _ hp))

theorem lookup_append_left_opt {α β : Type} [BEq α] (xs ys : List (α × β)) (k : α) (v : β)
    (h : xs.lookup k = some v) : (xs ++ ys).lookup k = some v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hka : (k == a)
    · simp only [hka] at h ⊢; exact ih h
    · simp only [hka] at h ⊢; exact h

theorem lookup_append_right_opt {α β : Type} [BEq α] (xs ys : List (α × β)) (k : α)
    (h : xs.lookup k = none) : (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hka : (k == a)
    · simp only [hka] at h ⊢; exact ih h
    · simp only [hka] at h; cases h

theorem lookup_append_of_right_none {xs ys : List (Nat × Nat)} {k : Nat}
    (h : ys.lookup k = none) : (xs ++ ys).lookup k = xs.lookup k := by
  cases hx : xs.lookup k with
  | none => rw [lookup_append_right_opt xs ys k hx, h]
  | some v => exact lookup_append_left_opt xs ys k v hx

def NonActiveDepth (g : Net Tag) (m s : Nat) : Prop :=
  ¬ (tagOf g m = some .lam ∧ s = 0) ∧
  ¬ (tagOf g m = some .lapp ∧ s = 0) ∧
  ¬ (tagOf g m = some .app ∧ s = 2)

private theorem collectDepths_stop {g : Net Tag} {f d : Nat} {sink : Endpoint}
    (h : ∀ m s, mateOf g sink = some (.port m s) → NonActiveDepth g m s) :
    collectDepthsOk g (f + 1) sink = true ∧ collectDepths g (f + 1) d sink = ([], []) := by
  unfold collectDepthsOk collectDepths
  cases hm : mateOf g sink with
  | none => exact ⟨rfl, rfl⟩
  | some ep =>
    cases ep with
    | pin _ => exact ⟨rfl, rfl⟩
    | port m s =>
      obtain ⟨hL, hLa, hA⟩ := h m s hm
      dsimp only
      cases ht : tagOf g m with
      | none => exact ⟨rfl, rfl⟩
      | some tg =>
        cases tg <;> cases s
        all_goals try exact ⟨rfl, rfl⟩
        · exact (hL ⟨ht, rfl⟩).elim
        · cases ‹Nat› with
          | zero => exact ⟨rfl, rfl⟩
          | succ s2 =>
            cases s2 with
            | zero => exact (hA ⟨ht, rfl⟩).elim
            | succ _ => exact ⟨rfl, rfl⟩
        · exact (hLa ⟨ht, rfl⟩).elim

theorem collectDepths_sim_exit {g₁ g₂ : Net Tag} {φ : Nat → Nat} {S : Nat → Prop}
    (hTag : ∀ id, S id → tagOf g₂ (φ id) = tagOf g₁ id)
    (hMate : ∀ id slot, S id →
      (∀ m s', mateOf g₁ (.port id slot) = some (.port m s') → S m →
        mateOf g₂ (.port (φ id) slot) = some (.port (φ m) s')) ∧
      (∀ m s', mateOf g₁ (.port id slot) = some (.port m s') → ¬ S m →
        NonActiveDepth g₁ m s' ∧
        (∀ m₂ s₂, mateOf g₂ (.port (φ id) slot) = some (.port m₂ s₂) → NonActiveDepth g₂ m₂ s₂)) ∧
      (mateOf g₁ (.port id slot) = none → mateOf g₂ (.port (φ id) slot) = none) ∧
      (∀ k, mateOf g₁ (.port id slot) = some (.pin k) → mateOf g₂ (.port (φ id) slot) = some (.pin k)))
    (f d : Nat) (sink₁ sink₂ : Endpoint)
    (hSink :
      (∀ m s', mateOf g₁ sink₁ = some (.port m s') → S m → mateOf g₂ sink₂ = some (.port (φ m) s')) ∧
      (∀ m s', mateOf g₁ sink₁ = some (.port m s') → ¬ S m →
        NonActiveDepth g₁ m s' ∧ (∀ m₂ s₂, mateOf g₂ sink₂ = some (.port m₂ s₂) → NonActiveDepth g₂ m₂ s₂)) ∧
      (mateOf g₁ sink₁ = none → mateOf g₂ sink₂ = none) ∧
      (∀ k, mateOf g₁ sink₁ = some (.pin k) → mateOf g₂ sink₂ = some (.pin k))) :
    collectDepthsOk g₂ f sink₂ = collectDepthsOk g₁ f sink₁ ∧
    collectDepths g₂ f d sink₂ =
      (mapDepths φ (collectDepths g₁ f d sink₁).1, mapDepths φ (collectDepths g₁ f d sink₁).2) ∧
    (∀ p ∈ (collectDepths g₁ f d sink₁).1, S p.1) ∧
    (∀ p ∈ (collectDepths g₁ f d sink₁).2, S p.1) := by
  induction f generalizing d sink₁ sink₂ with
  | zero => exact ⟨rfl, rfl, by simp [collectDepths], by simp [collectDepths]⟩
  | succ f ih =>
    obtain ⟨hIn, hOut, hNone, hPin⟩ := hSink
    cases hm1 : mateOf g₁ sink₁ with
    | none =>
      unfold collectDepthsOk collectDepths; rw [hm1, hNone hm1]; simp [mapDepths]
    | some ep =>
      cases ep with
      | pin k =>
        unfold collectDepthsOk collectDepths; rw [hm1, hPin k hm1]; simp [mapDepths]
      | port id slot =>
        by_cases hSid : S id
        · unfold collectDepthsOk collectDepths
          rw [hm1, hIn id slot hm1 hSid]
          dsimp only
          rw [hTag id hSid]
          cases ht : tagOf g₁ id with
          | none => simp [mapDepths]
          | some tg =>
            cases tg <;> cases slot
            all_goals try exact ⟨rfl, rfl, by simp, by simp⟩
            · have ⟨hok, hcd, hL, hA⟩ := ih (d + 1) (.port id 2) (.port (φ id) 2) (hMate id 2 hSid)
              refine ⟨hok, ?_, ?_, ?_⟩
              · simp only [hcd, mapDepths, List.map_cons]
              · intro p hp; rcases List.mem_cons.mp hp with rfl | htl; exact hSid; exact hL p htl
              · exact hA
            · cases ‹Nat› with
              | zero => exact ⟨rfl, rfl, by simp, by simp⟩
              | succ s2 =>
                cases s2 with
                | zero =>
                  have ⟨hok1, hcd1, hL1, hA1⟩ := ih d (.port id 0) (.port (φ id) 0) (hMate id 0 hSid)
                  have ⟨hok2, hcd2, hL2, hA2⟩ := ih d (.port id 1) (.port (φ id) 1) (hMate id 1 hSid)
                  refine ⟨by simp [hok1, hok2], ?_, ?_, ?_⟩
                  · simp only [hcd1, hcd2, mapDepths, List.map_append, List.map_cons]
                  · intro p hp; rcases List.mem_append.mp hp with h1 | h2; exact hL1 p h1; exact hL2 p h2
                  · intro p hp
                    rcases List.mem_cons.mp hp with rfl | htl
                    · exact hSid
                    · rcases List.mem_append.mp htl with h1 | h2; exact hA1 p h1; exact hA2 p h2
                | succ _ => exact ⟨rfl, rfl, by simp, by simp⟩
            · have ⟨hok1, hcd1, hL1, hA1⟩ := ih d (.port id 2) (.port (φ id) 2) (hMate id 2 hSid)
              have ⟨hok2, hcd2, hL2, hA2⟩ := ih d (.port id 1) (.port (φ id) 1) (hMate id 1 hSid)
              refine ⟨by simp [hok1, hok2], ?_, ?_, ?_⟩
              · simp only [hcd1, hcd2, mapDepths, List.map_append, List.map_cons]
              · intro p hp; rcases List.mem_append.mp hp with h1 | h2; exact hL1 p h1; exact hL2 p h2
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hSid
                · rcases List.mem_append.mp htl with h1 | h2; exact hA1 p h1; exact hA2 p h2
        · obtain ⟨hNA1, hNA2⟩ := hOut id slot hm1 hSid
          have h1 := collectDepths_stop (g := g₁) (f := f) (d := d) (sink := sink₁)
            (fun m s hm => by rw [hm1] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact hNA1)
          have h2 := collectDepths_stop (g := g₂) (f := f) (d := d) (sink := sink₂) hNA2
          exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]; rfl, by rw [h1.2]; simp, by rw [h1.2]; simp⟩

private theorem climbToLam_stop {g : Net Tag} {f : Nat} {ep : Endpoint}
    (h : ∀ m s, mateOf g ep = some (.port m s) → s = 0 ∨ (tagOf g m ≠ some .lam ∧ tagOf g m ≠ some .dupNeg)) :
    climbToLamOk g (f + 1) ep = true ∧ climbToLam g (f + 1) ep = none := by
  unfold climbToLamOk climbToLam
  cases hm : mateOf g ep with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    cases e with
    | pin _ => exact ⟨rfl, rfl⟩
    | port m s =>
      rcases h m s hm with rfl | ⟨hNL, hND⟩
      · exact ⟨rfl, rfl⟩
      · cases s with
        | zero => exact ⟨rfl, rfl⟩
        | succ s1 =>
          cases s1 with
          | zero =>
            dsimp only
            cases ht : tagOf g m with
            | none => exact ⟨rfl, rfl⟩
            | some tg => cases tg <;> first | exact ⟨rfl, rfl⟩ | exact (hNL ht).elim | exact (hND ht).elim
          | succ s2 =>
            cases s2 with
            | zero =>
              dsimp only
              cases ht : tagOf g m with
              | none => exact ⟨rfl, rfl⟩
              | some tg => cases tg <;> first | exact ⟨rfl, rfl⟩ | exact (hND ht).elim
            | succ _ => exact ⟨rfl, rfl⟩

theorem climbToLam_sim {g₁ g₂ : Net Tag} {φ : Nat → Nat} {S : Nat → Prop}
    (hTag : ∀ id, S id → tagOf g₂ (φ id) = tagOf g₁ id)
    (hMate : ∀ id slot, S id →
      (∀ m s', mateOf g₁ (.port id slot) = some (.port m s') → S m →
        mateOf g₂ (.port (φ id) slot) = some (.port (φ m) s')) ∧
      (∀ m s', mateOf g₁ (.port id slot) = some (.port m s') → ¬ S m →
        (s' = 0 ∨ (tagOf g₁ m ≠ some .lam ∧ tagOf g₁ m ≠ some .dupNeg)) ∧
        (∀ m₂ s₂, mateOf g₂ (.port (φ id) slot) = some (.port m₂ s₂) →
          s₂ = 0 ∨ (tagOf g₂ m₂ ≠ some .lam ∧ tagOf g₂ m₂ ≠ some .dupNeg))) ∧
      (mateOf g₁ (.port id slot) = none → mateOf g₂ (.port (φ id) slot) = none) ∧
      (∀ k, mateOf g₁ (.port id slot) = some (.pin k) → mateOf g₂ (.port (φ id) slot) = some (.pin k)))
    (f : Nat) (id slot : Nat) (hSid : S id) :
    climbToLamOk g₂ f (.port (φ id) slot) = climbToLamOk g₁ f (.port id slot) ∧
    climbToLam g₂ f (.port (φ id) slot) = (climbToLam g₁ f (.port id slot)).map φ ∧
    (∀ lamId, climbToLam g₁ f (.port id slot) = some lamId → S lamId) := by
  induction f generalizing id slot with
  | zero => exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | succ f ih =>
    obtain ⟨hIn, hOut, hNone, hPin⟩ := hMate id slot hSid
    cases hm1 : mateOf g₁ (.port id slot) with
    | none => unfold climbToLamOk climbToLam; rw [hm1, hNone hm1]; exact ⟨rfl, rfl, fun _ h => by cases h⟩
    | some e1 =>
      cases e1 with
      | pin k => unfold climbToLamOk climbToLam; rw [hm1, hPin k hm1]; exact ⟨rfl, rfl, fun _ h => by cases h⟩
      | port m s' =>
        by_cases hSm : S m
        · unfold climbToLamOk climbToLam
          rw [hm1, hIn m s' hm1 hSm]
          cases s' with
          | zero => exact ⟨rfl, rfl, fun _ h => by cases h⟩
          | succ s1 =>
            cases s1 with
            | zero =>
              dsimp only
              rw [hTag m hSm]
              cases ht : tagOf g₁ m with
              | none => exact ⟨rfl, rfl, fun _ h => by cases h⟩
              | some tg =>
                cases tg with
                | lam => exact ⟨rfl, rfl, fun l hl => by cases hl; exact hSm⟩
                | dupNeg => exact ih m 0 hSm
                | _ => exact ⟨rfl, rfl, fun _ h => by cases h⟩
            | succ s2 =>
              cases s2 with
              | zero =>
                dsimp only
                rw [hTag m hSm]
                cases ht : tagOf g₁ m with
                | none => exact ⟨rfl, rfl, fun _ h => by cases h⟩
                | some tg =>
                  cases tg with
                  | dupNeg => exact ih m 0 hSm
                  | _ => exact ⟨rfl, rfl, fun _ h => by cases h⟩
              | succ _ => exact ⟨rfl, rfl, fun _ h => by cases h⟩
        · obtain ⟨hBad1, hBad2⟩ := hOut m s' hm1 hSm
          have h1 := climbToLam_stop (g := g₁) (f := f) (ep := .port id slot)
            (fun m' s'' hm' => by rw [hm1] at hm'; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm'); exact hBad1)
          have h2 := climbToLam_stop (g := g₂) (f := f) (ep := .port (φ id) slot) hBad2
          refine ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]; rfl, fun l hl => by rw [h1.2] at hl; cases hl⟩

private theorem bindTreeAux_extends (fuel : Nat) (s : Compiler.Builder) (src : Endpoint) (xs : List Endpoint)
    (hb : xs.length ≤ fuel) :
    (∀ z ∈ s.nodes, z ∈ (Compiler.bindTreeAux fuel s src xs hb).nodes) ∧
    (∀ w ∈ s.wires, w ∈ (Compiler.bindTreeAux fuel s src xs hb).wires) := by
  induction fuel generalizing s src xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)
    exact ⟨fun _ h => .tail _ h, fun _ h => .tail _ h⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨fun _ h => .tail _ h, fun _ h => .tail _ h⟩
    | cons a xs =>
      cases xs with
      | nil => exact ⟨fun _ h => h, fun _ h => .tail _ h⟩
      | cons b rest =>
        simp only [List.length_cons] at hb
        let s' := (s.cell .dupNeg).link src (.port s.next 0)
        have h1 := ih s' (.port s.next 1) ((a :: b :: rest).take ((a :: b :: rest).length / 2)) (by simp; omega)
        have h2 := ih (Compiler.bindTreeAux fuel s' (.port s.next 1) ((a :: b :: rest).take ((a :: b :: rest).length / 2)) (by simp; omega))
          (.port s.next 2) ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) (by simp; omega)
        exact ⟨fun z hz => h2.1 z (h1.1 z (.tail _ hz)),
               fun w hw => h2.2 w (h1.2 w (.tail _ hw))⟩

theorem emit_closed_root_wire {t : Term} (ct : t.Closed) (p : Source.Addr) (sink : Endpoint) (s : Compiler.Builder) :
    (sink, Endpoint.port s.next 0) ∈ (Compiler.emit allLAPP p sink s t).1.wires ∧
    ∃ tg, (s.next, tg) ∈ (Compiler.emit allLAPP p sink s t).1.nodes := by
  cases t with
  | var k => exact False.elim (Nat.not_lt_zero k ct)
  | lam b =>
    let s1 : Compiler.Builder := (s.cell .lam).link sink (.port s.next 0)
    let outB := Compiler.emit allLAPP (p ++ [.body]) (.port s.next 2) s1 b
    let sinks := Compiler.binderSinks outB.2
    have hE := Compiler.CompiledForks.emit_extends allLAPP (p ++ [.body]) (.port s.next 2) s1 b
    have hBT := bindTreeAux_extends sinks.length outB.1 (.port s.next 1) sinks (Nat.le_refl _)
    exact ⟨hBT.2 _ (hE.wires (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link])),
           .lam, hBT.1 _ (hE.nodes (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link]))⟩
  | app f a =>
    let s1 : Compiler.Builder := (s.cell .lapp).link sink (.port s.next 0)
    have hEF := Compiler.CompiledForks.emit_extends allLAPP (p ++ [.fn]) (.port s.next 2) s1 f
    have hEA := Compiler.CompiledForks.emit_extends allLAPP (p ++ [.arg]) (.port s.next 1)
      (Compiler.emit allLAPP (p ++ [.fn]) (.port s.next 2) s1 f).1 a
    exact ⟨hEA.wires (hEF.wires (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link])),
           .lapp, hEA.nodes (hEF.nodes (by simp [s1, Compiler.Builder.cell, Compiler.Builder.link]))⟩

theorem root_wire_allLAPP_closed {t : Term} (ct : t.Closed) :
    (compileRoot allLAPP t).HasWire (.port 0 0) (.port 1 0) ∧
    ∃ tg1, (1, tg1) ∈ (compileRoot allLAPP t).nodes := by
  obtain ⟨hw, tg, hn⟩ := emit_closed_root_wire ct [] (.port 0 0) rootBuilder
  exact ⟨.inl (List.mem_reverse.mpr hw), tg, List.mem_reverse.mpr hn⟩

theorem shiftsFuelOk_idTerm : ShiftsFuelOk idTerm := by
  refine ⟨by decide, fun m tg hm hmPos => ?_⟩
  have hAll : (compileRoot allLAPP idTerm).nodes.all (fun (m, _) =>
      if 0 < m then
        climbToLamOk (compileRoot allLAPP idTerm) (compileRoot allLAPP idTerm).nodes.length (.port m 0) &&
        climbToLamOk (compileRoot allLAPP idTerm) (compileRoot allLAPP idTerm).nodes.length (.port m 1) &&
        climbToLamOk (compileRoot allLAPP idTerm) (compileRoot allLAPP idTerm).nodes.length (.port m 2)
      else true) = true := by decide
  have hx := List.all_eq_true.mp hAll (m, tg) hm
  simp only [hmPos, ↓reduceIte, Bool.and_eq_true] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

theorem headerFuelOk_commId : HeaderFuelOk commId = true := by decide

/-- **Initial-Shift Invariance & Fuel Closure for `.app U t`**:
    For ANY closed `U` passing `HeaderFuelOk U` and ANY closed `t` with `ShiftsFuelOk t`:
    1. `ShiftsFuelOk (.app U t)` holds;
    2. For every non-stub node `m < B` of `compileRoot allLAPP (.app U idTerm)`,
       `initialVarShifts (compileRoot allLAPP (.app U t)) m = initialVarShifts (compileRoot allLAPP (.app U idTerm)) m`;
    3. For every node `m > 0` of `compileRoot allLAPP t`,
       `initialVarShifts (compileRoot allLAPP (.app U t)) (m + (B - 1)) = initialVarShifts (compileRoot allLAPP t) m`! -/
theorem initialVarShifts_app_invariance {U t : Term} (hU : U.Closed) (ct : t.Closed)
    (hHU : HeaderFuelOk U = true) (hFT : ShiftsFuelOk t)
    (hB2 : 2 ≤ (appFnHeader U).next)
    (hBLt : ∀ z ∈ (appFnHeader U).nodes, z.1 < (appFnHeader U).next) :
    let B := (appFnHeader U).next
    let delta := B - 1
    let g₁ := compileRoot allLAPP (.app U idTerm)
    let g₂ := compileRoot allLAPP (.app U t)
    let gT := compileRoot allLAPP t
    ShiftsFuelOk (.app U t) ∧
    (∀ m tg, (m, tg) ∈ g₁.nodes → m ≠ B → initialVarShifts g₂ m = initialVarShifts g₁ m) ∧
    (∀ m tg, 0 < m → (m, tg) ∈ gT.nodes → initialVarShifts g₂ (m + delta) = initialVarShifts gT m) := by
  dsimp only
  let B := (appFnHeader U).next
  let delta := B - 1
  let g₁ := compileRoot allLAPP (.app U idTerm)
  let g₂ := compileRoot allLAPP (.app U t)
  let gT := compileRoot allLAPP t
  have wf₁ : g₁.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP (.app U idTerm) ⟨hU, (by decide : 0 < 0 + 1)⟩
  have wf₂ : g₂.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP (.app U t) ⟨hU, ct⟩
  have wfT : gT.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP t ct
  have ren : Compiler.IdentityOperandEmission.Relocation rootBuilder (appFnHeader U) (· + delta) (entryU delta) := by
    constructor
    · intro k; change 1 + k + delta = B + k; omega
    · intro k s; change entryU delta (.port (1 + k) s) = .port (B + k) s; simp [entryU]; omega
  obtain ⟨kt, nsT, wsT, hxT, hyT, xnT, ynT, xwT, ywT, idsT, endsT⟩ :=
    (Compiler.IdentityOperandEmission.emit_relocate ren (A := allLAPP) (B := allLAPP)
      (p := []) (q := [.arg]) (fun _ => rfl) t (.port 0 0)).1
  have hRNodes : g₁.nodes = ((B, Tag.lam) :: (appFnHeader U).nodes).reverse := rfl
  have hRWires : g₁.wires = ((.port B 1, .port B 2) :: (.port 1 1, .port B 0) :: (appFnHeader U).wires).reverse := rfl
  have hTNodes : gT.nodes = (nsT ++ rootBuilder.nodes).reverse := congrArg List.reverse xnT
  have hSNodes : g₂.nodes = (nsT.map (Compiler.IdentityOperandEmission.mapNode (· + delta)) ++ (appFnHeader U).nodes).reverse :=
    congrArg List.reverse ynT
  have hTWires : gT.wires = (wsT ++ rootBuilder.wires).reverse := congrArg List.reverse xwT
  have hSWires : g₂.wires = (wsT.map (Compiler.IdentityOperandEmission.mapWire (entryU delta)) ++ (appFnHeader U).wires).reverse :=
    congrArg List.reverse ywT
  -- Extract HeaderFuelOk U
  unfold HeaderFuelOk at hHU
  simp only [Bool.and_eq_true, List.all_eq_true] at hHU
  obtain ⟨⟨hHLen2B, hCD1⟩, hClimb1All⟩ := hHU
  have hHLen2 : 2 ≤ (appFnHeader U).nodes.length := of_decide_eq_true hHLen2B
  have hRootT := root_wire_allLAPP_closed ct
  obtain ⟨hRootWireT, tg1, h1MemT⟩ := hRootT
  have hArgIff : ∀ m tg, 0 < m → ((m, tg) ∈ gT.nodes ↔ (m, tg) ∈ nsT) := by
    intro m tg hm; rw [hTNodes, List.mem_reverse, List.mem_append]; simp [rootBuilder, show m ≠ 0 by omega]
  have h1NsT : (1, tg1) ∈ nsT := (hArgIff 1 tg1 (by omega)).mp h1MemT
  have hNsTLenPos : 1 ≤ nsT.length := by
    cases nsT with | nil => cases h1NsT | cons _ _ => simp
  have hLenG1 : g₁.nodes.length = 1 + (appFnHeader U).nodes.length := by
    rw [hRNodes, List.length_reverse, List.length_cons]; omega
  have hLenGT : gT.nodes.length = nsT.length + 1 := by
    rw [hTNodes, List.length_reverse, List.length_append]; rfl
  have hLenG2 : g₂.nodes.length = nsT.length + (appFnHeader U).nodes.length := by
    rw [hSNodes, List.length_reverse, List.length_append, List.length_map]
  -- Basic node/wire membership for 0 and 1 in g₁ and g₂
  have hExtU := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
    ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U
  have h0InH : (0, Tag.nfrcNeg) ∈ (appFnHeader U).nodes := hExtU.nodes (by simp [rootBuilder, Compiler.Builder.cell, Compiler.Builder.link])
  have h1InH : (1, Tag.lapp) ∈ (appFnHeader U).nodes := hExtU.nodes (by simp [rootBuilder, Compiler.Builder.cell, Compiler.Builder.link])
  have h01InH : (.port 0 0, .port 1 0) ∈ (appFnHeader U).wires := hExtU.wires (by simp [rootBuilder, Compiler.Builder.cell, Compiler.Builder.link])
  have h01G1 : g₁.HasWire (.port 0 0) (.port 1 0) := .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ h01InH))
  have h01G2 : g₂.HasWire (.port 0 0) (.port 1 0) := .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr h01InH)
  have h1G1 : (1, Tag.lapp) ∈ g₁.nodes := by rw [hRNodes, List.mem_reverse]; exact .tail _ h1InH
  have h1G2 : (1, Tag.lapp) ∈ g₂.nodes := by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr h1InH
  have h0G1 : (0, Tag.nfrcNeg) ∈ g₁.nodes := by rw [hRNodes, List.mem_reverse]; exact .tail _ h0InH
  have h0G2 : (0, Tag.nfrcNeg) ∈ g₂.nodes := by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr h0InH
  have hExtT := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder t
  have h0GT : (0, Tag.nfrcNeg) ∈ gT.nodes := List.mem_reverse.mpr (hExtT.nodes (by simp [rootBuilder]))
  have hPin0T : gT.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (hExtT.wires (by simp [rootBuilder])))
  have hPin0H : (.pin 0, .port 0 1) ∈ (appFnHeader U).wires := hExtU.wires (by simp [rootBuilder, Compiler.Builder.cell, Compiler.Builder.link])
  have hPin0G1 : g₁.HasWire (.pin 0) (.port 0 1) := .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hPin0H))
  have hPin0G2 : g₂.HasWire (.pin 0) (.port 0 1) := .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hPin0H)
  have hTag1G1 : tagOf g₁ 1 = some .lapp := tagOf_eq_some_of_mem wf₁ h1G1
  have hTag1G2 : tagOf g₂ 1 = some .lapp := tagOf_eq_some_of_mem wf₂ h1G2
  have hTag0G1 : tagOf g₁ 0 = some .nfrcNeg := tagOf_eq_some_of_mem wf₁ h0G1
  have hTag0G2 : tagOf g₂ 0 = some .nfrcNeg := tagOf_eq_some_of_mem wf₂ h0G2
  have hTag0GT : tagOf gT 0 = some .nfrcNeg := tagOf_eq_some_of_mem wfT h0GT
  have hMate00G1 : mateOf g₁ (.port 0 0) = some (.port 1 0) := mateOf_eq_some_of_hasWire wf₁ h01G1
  have hMate00G2 : mateOf g₂ (.port 0 0) = some (.port 1 0) := mateOf_eq_some_of_hasWire wf₂ h01G2
  have h11G1 : g₁.HasWire (.port 1 1) (.port B 0) := .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ List.mem_cons_self)
  have h11G2 : g₂.HasWire (.port 1 1) (.port (1 + delta) 0) := by
    have hW0 : (.port 0 0, .port 1 0) ∈ wsT ∨ (.port 1 0, .port 0 0) ∈ wsT := by
      rcases hRootWireT with hm | hm
      · rw [hTWires, List.mem_reverse, List.mem_append] at hm
        exact .inl (hm.resolve_right (by simp [rootBuilder]))
      · rw [hTWires, List.mem_reverse, List.mem_append] at hm
        exact .inr (hm.resolve_right (by simp [rootBuilder]))
    rcases hW0 with hm | hm
    · exact .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(.port 0 0, .port 1 0), hm, by simp [Compiler.IdentityOperandEmission.mapWire, entryU]⟩)
    · exact .inr (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(.port 1 0, .port 0 0), hm, by simp [Compiler.IdentityOperandEmission.mapWire, entryU]⟩)
  have hMate11G1 : mateOf g₁ (.port 1 1) = some (.port B 0) := mateOf_eq_some_of_hasWire wf₁ h11G1
  have hMate11G2 : mateOf g₂ (.port 1 1) = some (.port (1 + delta) 0) := mateOf_eq_some_of_hasWire wf₂ h11G2
  have hMate00GT : mateOf gT (.port 0 0) = some (.port 1 0) := mateOf_eq_some_of_hasWire wfT hRootWireT
  -- Tag agreement on S_U (m < B) and S_T (0 < m)
  have hNodeH_G1 : ∀ m tg, (m, tg) ∈ g₁.nodes → m < B → (m, tg) ∈ (appFnHeader U).nodes := by
    intro m tg hm hlt; rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
    exact hm.resolve_left (fun h => by have := (Prod.mk.inj h).1; omega)
  have hNodeH_G2 : ∀ m tg, (m, tg) ∈ (appFnHeader U).nodes → (m, tg) ∈ g₂.nodes := by
    intro m tg hm; rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr hm
  have hNodeH_G1_of : ∀ m tg, (m, tg) ∈ (appFnHeader U).nodes → (m, tg) ∈ g₁.nodes := by
    intro m tg hm; rw [hRNodes, List.mem_reverse]; exact .tail _ hm
  have hNodeG2_ltB : ∀ m tg, (m, tg) ∈ g₂.nodes → m < B → (m, tg) ∈ (appFnHeader U).nodes := by
    intro m tg hm hlt; rw [hSNodes, List.mem_reverse, List.mem_append] at hm
    rcases hm with hMap | hH
    · obtain ⟨⟨k, tg'⟩, hk, hEq⟩ := List.mem_map.mp hMap
      simp only [Compiler.IdentityOperandEmission.mapNode, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have := (idsT _ hk).1; simp [rootBuilder] at this; omega
    · exact hH
  have hNodeT_G2 : ∀ m tg, 0 < m → (m, tg) ∈ gT.nodes → (m + delta, tg) ∈ g₂.nodes := by
    intro m tg hm hmem; rw [hSNodes, List.mem_reverse, List.mem_append]
    exact .inl (List.mem_map.mpr ⟨(m, tg), (hArgIff m tg hm).mp hmem, rfl⟩)
  have hTagU : ∀ m, m < B → tagOf g₂ m = tagOf g₁ m := by
    intro m hlt
    by_cases hEx : ∃ tg, (m, tg) ∈ (appFnHeader U).nodes
    · obtain ⟨tg, hm⟩ := hEx
      rw [tagOf_eq_some_of_mem wf₂ (hNodeH_G2 m tg hm), tagOf_eq_some_of_mem wf₁ (hNodeH_G1_of m tg hm)]
    · have hn1 : ∀ tg, (m, tg) ∉ g₁.nodes := fun tg hm => hEx ⟨tg, hNodeH_G1 m tg hm hlt⟩
      have hn2 : ∀ tg, (m, tg) ∉ g₂.nodes := fun tg hm => hEx ⟨tg, hNodeG2_ltB m tg hm hlt⟩
      have hNone : ∀ (ns : List (Nat × Tag)), (∀ tg, (m, tg) ∉ ns) → ns.lookup m = none := by
        intro ns; induction ns with
        | nil => intro _; rfl
        | cons hd tl ih => intro h; rcases hd with ⟨k, t'⟩; simp only [List.lookup]; rw [beq_false_of_ne (fun e => by subst e; exact h t' List.mem_cons_self)]; exact ih (fun tg hm => h tg (.tail _ hm))
      exact (hNone g₂.nodes hn2).trans (hNone g₁.nodes hn1).symm
  have hTagT : ∀ m, 0 < m → tagOf g₂ (m + delta) = tagOf gT m := by
    intro m hmPos
    by_cases hEx : ∃ tg, (m, tg) ∈ gT.nodes
    · obtain ⟨tg, hm⟩ := hEx
      rw [tagOf_eq_some_of_mem wf₂ (hNodeT_G2 m tg hmPos hm), tagOf_eq_some_of_mem wfT hm]
    · have hnT : ∀ tg, (m, tg) ∉ gT.nodes := fun tg hm => hEx ⟨tg, hm⟩
      have hn2 : ∀ tg, (m + delta, tg) ∉ g₂.nodes := by
        intro tg hm; rw [hSNodes, List.mem_reverse, List.mem_append] at hm
        rcases hm with hMap | hH
        · obtain ⟨⟨k, tg'⟩, hk, hEq⟩ := List.mem_map.mp hMap
          simp only [Compiler.IdentityOperandEmission.mapNode, Prod.mk.injEq] at hEq
          obtain ⟨hkeq, rfl⟩ := hEq
          have : k = m := by omega
          subst this; exact hEx ⟨tg', (hArgIff k tg' hmPos).mpr hk⟩
        · have := hBLt _ hH; omega
      have hNone : ∀ (x : Nat) (ns : List (Nat × Tag)), (∀ tg, (x, tg) ∉ ns) → ns.lookup x = none := by
        intro x ns; induction ns with
        | nil => intro _; rfl
        | cons hd tl ih => intro h; rcases hd with ⟨k, t'⟩; simp only [List.lookup]; rw [beq_false_of_ne (fun e => by subst e; exact h t' List.mem_cons_self)]; exact ih (fun tg hm => h tg (.tail _ hm))
      exact (hNone (m + delta) g₂.nodes hn2).trans (hNone m gT.nodes hnT).symm
  -- Wire preservation on header (`appFnHeader U`) and arg (`wsT`)
  have hWireH_G2 : ∀ w ∈ (appFnHeader U).wires, g₂.HasWire w.1 w.2 := fun w hw =>
    .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hw)
  have hWireH_G1 : ∀ u v, g₁.HasWire u v →
      u ≠ .port B 0 → u ≠ .port B 1 → u ≠ .port B 2 →
      v ≠ .port B 0 → v ≠ .port B 1 → v ≠ .port B 2 →
      g₂.HasWire u v := by
    intro u v hw hu0 hu1 hu2 hv0 hv1 hv2
    rcases hw with h | h
    · rw [hRWires, List.mem_reverse, List.mem_cons, List.mem_cons] at h
      rcases h with h1 | h2 | hH
      · exact (hu1 (Prod.mk.inj h1).1).elim
      · exact (hv0 (Prod.mk.inj h2).2).elim
      · exact hWireH_G2 (u, v) hH
    · rw [hRWires, List.mem_reverse, List.mem_cons, List.mem_cons] at h
      rcases h with h1 | h2 | hH
      · exact (hv1 (Prod.mk.inj h1).1).elim
      · exact (hu0 (Prod.mk.inj h2).2).elim
      · exact (hWireH_G2 (v, u) hH).symm
  have hMateU_eq : ∀ u, u ≠ .port 1 1 → (∀ m s, u = .port m s → m < B) → mateOf g₂ u = mateOf g₁ u := by
    intro u hu11 huLt
    have huB : ∀ s, u ≠ .port B s := fun s h => by have := huLt B s h; omega
    cases hm1 : mateOf g₁ u with
    | some v =>
      have hw1 := mateOf_hasWire hm1
      have hvB : ∀ s, v ≠ .port B s := by
        intro s hEq; subst hEq
        match s with
        | 0 => exact hu11 (unique_mate (ends_unique wf₁) hw1.symm h11G1.symm)
        | 1 =>
          have hLoop : g₁.HasWire (.port B 1) (.port B 2) := .inl (by rw [hRWires, List.mem_reverse]; exact List.mem_cons_self)
          exact huB 2 (unique_mate (ends_unique wf₁) hw1.symm hLoop)
        | 2 =>
          have hLoop : g₁.HasWire (.port B 1) (.port B 2) := .inl (by rw [hRWires, List.mem_reverse]; exact List.mem_cons_self)
          exact huB 1 (unique_mate (ends_unique wf₁) hw1.symm hLoop.symm)
        | s' + 3 =>
          have hBMem : (B, Tag.lam) ∈ g₁.nodes := by rw [hRNodes, List.mem_reverse]; exact List.mem_cons_self
          have hle := FanNativeWires.slot_of_wire (FanNativeWires.Regular.of_wellFormed wf₁) hBMem hw1.symm
          simp [Tag.aux] at hle
      exact mateOf_eq_some_of_hasWire wf₂ (hWireH_G1 u v hw1 (huB 0) (huB 1) (huB 2) (hvB 0) (hvB 1) (hvB 2))
    | none =>
      cases hm2 : mateOf g₂ u with
      | none => rfl
      | some v =>
        have hw2 := mateOf_hasWire hm2
        have hNotWsT : ∀ w ∈ wsT, entryU delta w.1 ≠ u ∧ entryU delta w.2 ≠ u := by
          intro w hw
          have h1 := endsT w hw
          have hNe : ∀ e, e = .port 0 0 ∨ (∃ i s, e = .port i s ∧ 1 ≤ i ∧ i < (Compiler.emit allLAPP [] (.port 0 0) rootBuilder t).1.next) →
              entryU delta e ≠ u := by
            intro e he hEq
            rcases he with rfl | ⟨i, s, rfl, hi, _⟩
            · exact hu11 hEq.symm
            · cases i with
              | zero => omega
              | succ i' =>
                simp only [entryU] at hEq
                have := huLt (i' + 1 + delta) s hEq.symm; omega
          exact ⟨hNe w.1 h1.1, hNe w.2 h1.2⟩
        have hInH : (u, v) ∈ (appFnHeader U).wires ∨ (v, u) ∈ (appFnHeader U).wires := by
          rcases hw2 with hm | hm
          · rw [hSWires, List.mem_reverse, List.mem_append] at hm
            rcases hm with hM | hH
            · obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hM
              exact False.elim ((hNotWsT w hw).1 (Prod.mk.inj hEq).1)
            · exact .inl hH
          · rw [hSWires, List.mem_reverse, List.mem_append] at hm
            rcases hm with hM | hH
            · obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hM
              exact False.elim ((hNotWsT w hw).2 (Prod.mk.inj hEq).2)
            · exact .inr hH
        have hw1 : g₁.HasWire u v := hInH.elim
          (fun h => .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ h)))
          (fun h => .inr (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ h)))
        rw [mateOf_eq_some_of_hasWire wf₁ hw1] at hm1; cases hm1
  -- Header root wire (.port 1 2, .port 2 0) since U is closed
  have h12RootH : (.port 1 2, Endpoint.port 2 0) ∈ (appFnHeader U).wires := by
    have h := (emit_closed_root_wire hU [.fn] (.port 1 2) ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0))).1
    exact h
  have h12G1 : g₁.HasWire (.port 1 2) (.port 2 0) := .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ h12RootH))
  have h12G2 : g₂.HasWire (.port 1 2) (.port 2 0) := hWireH_G2 _ h12RootH
  have hMate12G1 : mateOf g₁ (.port 1 2) = some (.port 2 0) := mateOf_eq_some_of_hasWire wf₁ h12G1
  have hMate12G2 : mateOf g₂ (.port 1 2) = some (.port 2 0) := mateOf_eq_some_of_hasWire wf₂ h12G2
  have hU_wire_ltB : ∀ u v, g₁.HasWire u v →
      (∀ m s, u = .port m s → 2 ≤ m ∧ m < B) →
      (∀ m s, v = .port m s → m < B) := by
    intro u v hw hu m s hv; subst hv
    have huNe11 : u ≠ .port 1 1 := fun h => by have := hu 1 1 h; omega
    have huNeB : ∀ k, u ≠ .port B k := fun k h => by have := hu B k h; omega
    have hvNeB : m ≠ B := by
      rintro rfl
      match s with
      | 0 => exact huNe11 (unique_mate (ends_unique wf₁) hw.symm h11G1.symm)
      | 1 =>
        have hLoop : g₁.HasWire (.port B 1) (.port B 2) := .inl (by rw [hRWires, List.mem_reverse]; exact List.mem_cons_self)
        exact huNeB 2 (unique_mate (ends_unique wf₁) hw.symm hLoop)
      | 2 =>
        have hLoop : g₁.HasWire (.port B 1) (.port B 2) := .inl (by rw [hRWires, List.mem_reverse]; exact List.mem_cons_self)
        exact huNeB 1 (unique_mate (ends_unique wf₁) hw.symm hLoop.symm)
      | s' + 3 =>
        have hBMem : (B, Tag.lam) ∈ g₁.nodes := by rw [hRNodes, List.mem_reverse]; exact List.mem_cons_self
        have hle := FanNativeWires.slot_of_wire (FanNativeWires.Regular.of_wellFormed wf₁) hBMem hw.symm
        simp [Tag.aux] at hle
    obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wf₁).declared (FanNativeWires.end_of_wire hw.symm)
    rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
    exact hBLt _ (hm.resolve_left (fun h => hvNeB (Prod.mk.inj h).1))
  -- Now mate conditions for S_U (2 ≤ m ∧ m < B, φ = id) and S_T (0 < m, φ = (· + delta))
  have hMateU_sim : ∀ id slot, (2 ≤ id ∧ id < B) →
      (∀ m s', mateOf g₁ (.port id slot) = some (.port m s') → (2 ≤ m ∧ m < B) →
        mateOf g₂ (.port id slot) = some (.port m s')) ∧
      (∀ m s', mateOf g₁ (.port id slot) = some (.port m s') → ¬ (2 ≤ m ∧ m < B) →
        (NonActiveDepth g₁ m s' ∧ (∀ m₂ s₂, mateOf g₂ (.port id slot) = some (.port m₂ s₂) → NonActiveDepth g₂ m₂ s₂)) ∧
        ((s' = 0 ∨ (tagOf g₁ m ≠ some .lam ∧ tagOf g₁ m ≠ some .dupNeg)) ∧
         (∀ m₂ s₂, mateOf g₂ (.port id slot) = some (.port m₂ s₂) →
           s₂ = 0 ∨ (tagOf g₂ m₂ ≠ some .lam ∧ tagOf g₂ m₂ ≠ some .dupNeg)))) ∧
      (mateOf g₁ (.port id slot) = none → mateOf g₂ (.port id slot) = none) ∧
      (∀ k, mateOf g₁ (.port id slot) = some (.pin k) → mateOf g₂ (.port id slot) = some (.pin k)) := by
    intro id slot hSid
    have hEq := hMateU_eq (.port id slot) (fun h => by have := (Endpoint.port.inj h).1; omega)
      (fun m s h => by obtain ⟨rfl, rfl⟩ := Endpoint.port.inj h; exact hSid.2)
    refine ⟨fun m s' hm _ => hEq.trans hm, fun m s' hm hNot => ?_, fun h => hEq.trans h, fun k h => hEq.trans h⟩
    have hw := mateOf_hasWire hm
    have hlt := hU_wire_ltB (.port id slot) (.port m s') hw (fun k s h => by obtain ⟨rfl, rfl⟩ := Endpoint.port.inj h; exact hSid) m s' rfl
    have hm12 : m = 1 ∧ s' = 2 := by
      have hmLe1 : m = 0 ∨ m = 1 := by omega
      rcases hmLe1 with rfl | rfl
      · have hle := FanNativeWires.slot_of_wire (FanNativeWires.Regular.of_wellFormed wf₁) h0G1 hw.symm
        match s' with
        | 0 => have hu1 := unique_mate (ends_unique wf₁) hw.symm h01G1; have := (Endpoint.port.inj hu1).1; omega
        | 1 => have huP := unique_mate (ends_unique wf₁) hw.symm hPin0G1.symm; cases huP
        | _ + 2 => simp [Tag.aux] at hle
      · have hle := FanNativeWires.slot_of_wire (FanNativeWires.Regular.of_wellFormed wf₁) h1G1 hw.symm
        match s' with
        | 0 => have hu0 := unique_mate (ends_unique wf₁) hw.symm h01G1.symm; have := (Endpoint.port.inj hu0).1; omega
        | 1 => have huB := unique_mate (ends_unique wf₁) hw.symm h11G1; have := (Endpoint.port.inj huB).1; omega
        | 2 => exact ⟨rfl, rfl⟩
        | _ + 3 => simp [Tag.aux] at hle
    obtain ⟨rfl, rfl⟩ := hm12
    have hNA1 : NonActiveDepth g₁ 1 2 := ⟨by simp [hTag1G1], by simp [hTag1G1], by simp [hTag1G1]⟩
    have hNA2 : ∀ m₂ s₂, mateOf g₂ (.port id slot) = some (.port m₂ s₂) → NonActiveDepth g₂ m₂ s₂ := by
      intro m₂ s₂ hm2; rw [hEq, hm] at hm2; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm2)
      exact ⟨by simp [hTag1G2], by simp [hTag1G2], by simp [hTag1G2]⟩
    have hCL1 : (2 = 0 ∨ (tagOf g₁ 1 ≠ some .lam ∧ tagOf g₁ 1 ≠ some .dupNeg)) := .inr ⟨by simp [hTag1G1], by simp [hTag1G1]⟩
    have hCL2 : ∀ m₂ s₂, mateOf g₂ (.port id slot) = some (.port m₂ s₂) →
        s₂ = 0 ∨ (tagOf g₂ m₂ ≠ some .lam ∧ tagOf g₂ m₂ ≠ some .dupNeg) := by
      intro m₂ s₂ hm2; rw [hEq, hm] at hm2; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm2)
      exact .inr ⟨by simp [hTag1G2], by simp [hTag1G2]⟩
    exact ⟨⟨hNA1, hNA2⟩, ⟨hCL1, hCL2⟩⟩
  -- Now mate conditions for S_T (0 < m, φ = (· + delta))
  have hWireWsT : ∀ u v, gT.HasWire u v → (∃ m s, u = .port m s ∧ 0 < m) →
      (u, v) ∈ wsT ∨ (v, u) ∈ wsT := by
    intro u v hw ⟨m, s, hu, hmPos⟩
    subst hu
    rcases hw with h | h
    · rw [hTWires, List.mem_reverse, List.mem_append] at h
      exact .inl (h.resolve_right (by simp [rootBuilder]))
    · rw [hTWires, List.mem_reverse, List.mem_append] at h
      exact .inr (h.resolve_right (by simp [rootBuilder]; intro _ h0; omega))
  have hWireT_G2 : ∀ u v, gT.HasWire u v → (∃ m s, u = .port m s ∧ 0 < m) →
      g₂.HasWire (entryU delta u) (entryU delta v) := by
    intro u v hw hu
    rcases hWireWsT u v hw hu with h | h
    · exact .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(u, v), h, rfl⟩)
    · exact .inr (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(v, u), h, rfl⟩)
  have hHeaderWires_ltB : ∀ w ∈ (appFnHeader U).wires,
      (∀ n s, w.1 = .port n s → n < B) ∧ (∀ n s, w.2 = .port n s → n < B) := by
    intro w hw
    have hw1 : g₁.HasWire w.1 w.2 := .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hw))
    have hNodupH : (FanNativeWires.ends ((.port B 1, .port B 2) :: (.port 1 1, .port B 0) :: (appFnHeader U).wires)).Nodup := by
      have hU' := ends_unique wf₁; rw [hRWires] at hU'
      have hRevP : ∀ ws : List Wire, (FanNativeWires.ends ws.reverse).Perm (FanNativeWires.ends ws) := by
        intro ws; induction ws with
        | nil => exact .nil
        | cons x xs ih =>
          simp only [List.reverse_cons, FanNativeWires.ends, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          exact (ih.append_right _).trans List.perm_append_comm
      exact (hRevP _).nodup_iff.mp hU'
    have hNotB : ∀ s < 3, Endpoint.port B s ∉ FanNativeWires.ends (appFnHeader U).wires := by
      intro s hs hIn
      simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hNodupH
      match s with
      | 0 => exact hNodupH.2.2.2.1 hIn
      | 1 => exact hNodupH.1 (.tail _ (.tail _ (.tail _ hIn)))
      | 2 => exact hNodupH.2.1 (.tail _ (.tail _ hIn))
      | _ + 3 => omega
    constructor <;> intro n s hEq
    · obtain ⟨tg, hm, hsl⟩ := (FanNativeWires.Regular.of_wellFormed wf₁).declared (hEq ▸ FanNativeWires.end_of_wire hw1)
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hB | hH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hB; simp [Tag.aux] at hsl
        exact False.elim (hNotB s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact hBLt _ hH
    · obtain ⟨tg, hm, hsl⟩ := (FanNativeWires.Regular.of_wellFormed wf₁).declared (hEq ▸ FanNativeWires.end_of_wire hw1.symm)
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hB | hH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hB; simp [Tag.aux] at hsl
        exact False.elim (hNotB s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact hBLt _ hH
  have hMateT_sim : ∀ id slot, 0 < id →
      (∀ m s', mateOf gT (.port id slot) = some (.port m s') → 0 < m →
        mateOf g₂ (.port (id + delta) slot) = some (.port (m + delta) s')) ∧
      (∀ m s', mateOf gT (.port id slot) = some (.port m s') → ¬ (0 < m) →
        (NonActiveDepth gT m s' ∧ (∀ m₂ s₂, mateOf g₂ (.port (id + delta) slot) = some (.port m₂ s₂) → NonActiveDepth g₂ m₂ s₂)) ∧
        ((s' = 0 ∨ (tagOf gT m ≠ some .lam ∧ tagOf gT m ≠ some .dupNeg)) ∧
         (∀ m₂ s₂, mateOf g₂ (.port (id + delta) slot) = some (.port m₂ s₂) →
           s₂ = 0 ∨ (tagOf g₂ m₂ ≠ some .lam ∧ tagOf g₂ m₂ ≠ some .dupNeg)))) ∧
      (mateOf gT (.port id slot) = none → mateOf g₂ (.port (id + delta) slot) = none) ∧
      (∀ k, mateOf gT (.port id slot) = some (.pin k) → mateOf g₂ (.port (id + delta) slot) = some (.pin k)) := by
    intro id slot hPos
    cases id with
    | zero => omega
    | succ id' =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m s' hm hmPos
        cases m with
        | zero => omega
        | succ m' =>
          have hw := hWireT_G2 _ _ (mateOf_hasWire hm) ⟨id' + 1, slot, rfl, hPos⟩
          simp only [entryU] at hw
          exact mateOf_eq_some_of_hasWire wf₂ hw
      · intro m s' hm hNot
        have hm0 : m = 0 := by omega
        subst hm0
        have hw := hWireT_G2 _ _ (mateOf_hasWire hm) ⟨id' + 1, slot, rfl, hPos⟩
        simp only [entryU] at hw
        have hm2Eq : mateOf g₂ (.port (id' + 1 + delta) slot) = some (.port 1 1) := mateOf_eq_some_of_hasWire wf₂ hw
        refine ⟨⟨⟨by simp [hTag0GT], by simp [hTag0GT], by simp [hTag0GT]⟩, fun m₂ s₂ hm2 => ?_⟩,
                ⟨.inr ⟨by simp [hTag0GT], by simp [hTag0GT]⟩, fun m₂ s₂ hm2 => ?_⟩⟩
        · rw [hm2Eq] at hm2; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm2)
          exact ⟨by simp [hTag1G2], by simp [hTag1G2], by simp [hTag1G2]⟩
        · rw [hm2Eq] at hm2; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm2)
          exact .inr ⟨by simp [hTag1G2], by simp [hTag1G2]⟩
      · intro hNone
        cases hm2 : mateOf g₂ (.port (id' + 1 + delta) slot) with
        | none => rfl
        | some v =>
          have hw2 := mateOf_hasWire hm2
          have hInWs : ∃ w ∈ wsT, entryU delta w.1 = .port (id' + 1 + delta) slot ∨ entryU delta w.2 = .port (id' + 1 + delta) slot := by
            rcases hw2 with hm | hm
            · rw [hSWires, List.mem_reverse, List.mem_append] at hm
              rcases hm with hM | hH
              · obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hM
                exact ⟨w, hw, .inl (Prod.mk.inj hEq).1⟩
              · have := (hHeaderWires_ltB _ hH).1 (id' + 1 + delta) slot rfl; omega
            · rw [hSWires, List.mem_reverse, List.mem_append] at hm
              rcases hm with hM | hH
              · obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hM
                exact ⟨w, hw, .inr (Prod.mk.inj hEq).2⟩
              · have := (hHeaderWires_ltB _ hH).2 (id' + 1 + delta) slot rfl; omega
          obtain ⟨⟨e1, e2⟩, hwT, hEqE⟩ := hInWs
          have hBack : ∀ e, entryU delta e = .port (id' + 1 + delta) slot → e = .port (id' + 1) slot := by
            intro e he; cases e with
            | pin _ => simp [entryU] at he
            | port k s =>
              cases k with
              | zero => simp [entryU] at he; omega
              | succ k' =>
                simp only [entryU, Endpoint.port.injEq] at he
                obtain ⟨h1, rfl⟩ := he; congr 1; omega
          have hwT' : gT.HasWire (.port (id' + 1) slot) (if entryU delta e1 = .port (id' + 1 + delta) slot then e2 else e1) := by
            rcases hEqE with h1 | h2
            · rw [if_pos h1, ← hBack e1 h1]
              exact .inl (by rw [hTWires, List.mem_reverse, List.mem_append]; exact .inl hwT)
            · by_cases h1 : entryU delta e1 = .port (id' + 1 + delta) slot
              · rw [if_pos h1, ← hBack e1 h1]
                exact .inl (by rw [hTWires, List.mem_reverse, List.mem_append]; exact .inl hwT)
              · rw [if_neg h1, ← hBack e2 h2]
                exact .inr (by rw [hTWires, List.mem_reverse, List.mem_append]; exact .inl hwT)
          rw [mateOf_eq_some_of_hasWire wfT hwT'] at hNone; cases hNone
      · intro k hm
        have hw := hWireT_G2 _ _ (mateOf_hasWire hm) ⟨id' + 1, slot, rfl, hPos⟩
        simp only [entryU] at hw
        exact mateOf_eq_some_of_hasWire wf₂ hw
  -- Now run `collectDepths` on g₁, gT, g₂!
  have hFuelG2Pos : 1 ≤ g₂.nodes.length := by omega
  have hFuelG1Pos : 1 ≤ g₁.nodes.length := by omega
  have hFuelU_le : g₁.nodes.length - 1 ≤ g₂.nodes.length - 1 := by omega
  have hFuelT_le : gT.nodes.length ≤ g₂.nodes.length - 1 := by omega
  have hFuel1_le : g₁.nodes.length ≤ g₂.nodes.length := by omega
  have hFuelT_le2 : gT.nodes.length ≤ g₂.nodes.length := by omega
  -- U-branch collectDepths simulation
  have hSimU := collectDepths_sim_exit (g₁ := g₁) (g₂ := g₂) (φ := id) (S := fun m => 2 ≤ m ∧ m < B)
    (fun id h => hTagU id h.2)
    (fun id slot h => ⟨(hMateU_sim id slot h).1, fun m s hm hN => ((hMateU_sim id slot h).2.1 m s hm hN).1,
                       (hMateU_sim id slot h).2.2.1, (hMateU_sim id slot h).2.2.2⟩)
    (g₁.nodes.length - 1) 0 (.port 1 2) (.port 1 2)
    ⟨fun m s hm _ => (by rw [hMate12G1] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact hMate12G2),
     fun m s hm hN => (by
       rw [hMate12G1] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm)
       have h2LtB : 2 < B := by
         obtain ⟨tg2, h2Mem⟩ := (emit_closed_root_wire hU [.fn] (.port 1 2) ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0))).2
         exact hBLt _ h2Mem
       exact False.elim (hN ⟨Nat.le_refl 2, h2LtB⟩)),
     fun h => (by rw [hMate12G1] at h; cases h),
     fun k h => (by rw [hMate12G1] at h; cases h)⟩
  have hMapId : ∀ xs : List (Nat × Nat), mapDepths id xs = xs := fun xs => by
    induction xs with | nil => rfl | cons hd tl ih => rcases hd with ⟨a, b⟩; exact congrArg ((a, b) :: ·) ih
  have hMonoU := collectDepths_fuel_mono hFuelU_le 0 (.port 1 2) (hSimU.1.trans hCD1)
  -- T-branch collectDepths simulation
  have hSimT := collectDepths_sim_exit (g₁ := gT) (g₂ := g₂) (φ := (· + delta)) (S := fun m => 0 < m)
    (fun id h => hTagT id h)
    (fun id slot h => ⟨(hMateT_sim id slot h).1, fun m s hm hN => ((hMateT_sim id slot h).2.1 m s hm hN).1,
                       (hMateT_sim id slot h).2.2.1, (hMateT_sim id slot h).2.2.2⟩)
    gT.nodes.length 0 (.port 0 0) (.port 1 1)
    ⟨fun m s hm _ => (by rw [hMate00GT] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact hMate11G2),
     fun m s hm hN => (by rw [hMate00GT] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); omega),
     fun h => (by rw [hMate00GT] at h; cases h),
     fun k h => (by rw [hMate00GT] at h; cases h)⟩
  have hMonoT := collectDepths_fuel_mono hFuelT_le 0 (.port 1 1) (hSimT.1.trans hFT.1)
  -- Unfold collectDepths on g₂ and g₁ at (.port 0 0)
  have hCD_G2_unfold :
      collectDepthsOk g₂ g₂.nodes.length (.port 0 0) =
        (collectDepthsOk g₂ (g₂.nodes.length - 1) (.port 1 2) &&
         collectDepthsOk g₂ (g₂.nodes.length - 1) (.port 1 1)) ∧
      collectDepths g₂ g₂.nodes.length 0 (.port 0 0) =
        let pU := collectDepths g₂ (g₂.nodes.length - 1) 0 (.port 1 2)
        let pT := collectDepths g₂ (g₂.nodes.length - 1) 0 (.port 1 1)
        (pU.1 ++ pT.1, (1, 0) :: (pU.2 ++ pT.2)) := by
    have hEqN : g₂.nodes.length = (g₂.nodes.length - 1) + 1 := by omega
    constructor
    · conv => lhs; rw [hEqN]; unfold collectDepthsOk
      rw [hMate00G2]; dsimp only; rw [hTag1G2]
    · conv => lhs; rw [hEqN]; unfold collectDepths
      rw [hMate00G2]; dsimp only; rw [hTag1G2]
  have hCD_G1_unfold :
      collectDepths g₁ g₁.nodes.length 0 (.port 0 0) =
        let pU := collectDepths g₁ (g₁.nodes.length - 1) 0 (.port 1 2)
        let pB := collectDepths g₁ (g₁.nodes.length - 1) 0 (.port 1 1)
        (pU.1 ++ pB.1, (1, 0) :: (pU.2 ++ pB.2)) := by
    have hEqN : g₁.nodes.length = (g₁.nodes.length - 1) + 1 := by omega
    conv => lhs; rw [hEqN]; unfold collectDepths
    rw [hMate00G1]; dsimp only; rw [hTag1G1]
  have hCD_G1_B : collectDepths g₁ (g₁.nodes.length - 1) 0 (.port 1 1) = ([(B, 1)], []) := by
    have hGe2 : 2 ≤ g₁.nodes.length - 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, g₁.nodes.length - 1 = k + 2 := ⟨g₁.nodes.length - 3, by omega⟩
    rw [hk]
    have hBMem : (B, Tag.lam) ∈ g₁.nodes := by rw [hRNodes, List.mem_reverse]; exact List.mem_cons_self
    have hTagB : tagOf g₁ B = some .lam := tagOf_eq_some_of_mem wf₁ hBMem
    have hLoop : g₁.HasWire (.port B 2) (.port B 1) := .inr (by rw [hRWires, List.mem_reverse]; exact List.mem_cons_self)
    have hMateB2 : mateOf g₁ (.port B 2) = some (.port B 1) := mateOf_eq_some_of_hasWire wf₁ hLoop
    unfold collectDepths; rw [hMate11G1]; dsimp only; rw [hTagB]
    unfold collectDepths; rw [hMateB2]; dsimp only; rw [hTagB]
  -- ClimbToLam on node 1 in both g₁ and g₂
  have hClimb1_G1 : ∀ s ∈ [0, 1, 2], climbToLam g₁ g₁.nodes.length (.port 1 s) = none := by
    intro s hs
    have hEqN : g₁.nodes.length = (g₁.nodes.length - 1) + 1 := by omega
    rw [hEqN]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact (climbToLam_stop (fun m s' hm => by rw [mateOf_eq_some_of_hasWire wf₁ h01G1.symm] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact .inl rfl)).2
    · exact (climbToLam_stop (fun m s' hm => by rw [hMate11G1] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact .inl rfl)).2
    · exact (climbToLam_stop (fun m s' hm => by rw [hMate12G1] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact .inl rfl)).2
  have hClimb1_G2 : ∀ s ∈ [0, 1, 2], climbToLamOk g₂ g₂.nodes.length (.port 1 s) = true ∧
      climbToLam g₂ g₂.nodes.length (.port 1 s) = none := by
    intro s hs
    have hEqN : g₂.nodes.length = (g₂.nodes.length - 1) + 1 := by omega
    rw [hEqN]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact climbToLam_stop (fun m s' hm => by rw [mateOf_eq_some_of_hasWire wf₂ h01G2.symm] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact .inl rfl)
    · exact climbToLam_stop (fun m s' hm => by rw [hMate11G2] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact .inl rfl)
    · exact climbToLam_stop (fun m s' hm => by rw [hMate12G2] at hm; obtain ⟨rfl, rfl⟩ := Endpoint.port.inj (Option.some.inj hm); exact .inl rfl)
  -- ClimbToLam helper on U (2 ≤ m < B) and T (0 < m)
  have hClimbU : ∀ m tg, (m, tg) ∈ g₁.nodes → 2 ≤ m → m < B → ∀ s ∈ [0, 1, 2],
      climbToLamOk g₂ g₂.nodes.length (.port m s) = true ∧
      climbToLam g₂ g₂.nodes.length (.port m s) = climbToLam g₁ g₁.nodes.length (.port m s) ∧
      (∀ lamId, climbToLam g₁ g₁.nodes.length (.port m s) = some lamId → 2 ≤ lamId ∧ lamId < B) := by
    intro m tg hm h2 hlt s hs
    have hAll := hClimb1All (m, tg) hm
    dsimp only at hAll
    rw [if_pos hlt] at hAll
    simp only [Bool.and_eq_true] at hAll
    have hOk1 : climbToLamOk g₁ g₁.nodes.length (.port m s) = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact hAll.1.1
      · exact hAll.1.2
      · exact hAll.2
    have hSim := climbToLam_sim (g₁ := g₁) (g₂ := g₂) (φ := id) (S := fun k => 2 ≤ k ∧ k < B)
      (fun id h => hTagU id h.2)
      (fun id slot h => ⟨(hMateU_sim id slot h).1, fun m' s' hm' hN => ((hMateU_sim id slot h).2.1 m' s' hm' hN).2,
                         (hMateU_sim id slot h).2.2.1, (hMateU_sim id slot h).2.2.2⟩)
      g₁.nodes.length m s ⟨h2, hlt⟩
    have hMono := climbToLam_fuel_mono hFuel1_le (.port m s) (hSim.1.trans hOk1)
    exact ⟨hMono.1, hMono.2.trans (by simpa using hSim.2.1), hSim.2.2⟩
  have hClimbT : ∀ m tg, 0 < m → (m, tg) ∈ gT.nodes → ∀ s ∈ [0, 1, 2],
      climbToLamOk g₂ g₂.nodes.length (.port (m + delta) s) = true ∧
      climbToLam g₂ g₂.nodes.length (.port (m + delta) s) = (climbToLam gT gT.nodes.length (.port m s)).map (· + delta) ∧
      (∀ lamId, climbToLam gT gT.nodes.length (.port m s) = some lamId → 0 < lamId) := by
    intro m tg hPos hm s hs
    have hOkT : climbToLamOk gT gT.nodes.length (.port m s) = true := by
      have h := hFT.2 m tg hm hPos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hSim := climbToLam_sim (g₁ := gT) (g₂ := g₂) (φ := (· + delta)) (S := fun k => 0 < k)
      (fun id h => hTagT id h)
      (fun id slot h => ⟨(hMateT_sim id slot h).1, fun m' s' hm' hN => ((hMateT_sim id slot h).2.1 m' s' hm' hN).2,
                         (hMateT_sim id slot h).2.2.1, (hMateT_sim id slot h).2.2.2⟩)
      gT.nodes.length m s hPos
    have hMono := climbToLam_fuel_mono hFuelT_le2 (.port (m + delta) s) (hSim.1.trans hOkT)
    exact ⟨hMono.1, hMono.2.trans hSim.2.1, hSim.2.2⟩
  -- Abbreviations for the collectDepths components
  let pU := collectDepths g₁ (g₁.nodes.length - 1) 0 (.port 1 2)
  let pT := collectDepths gT gT.nodes.length 0 (.port 0 0)
  have hpU2 : collectDepths g₂ (g₂.nodes.length - 1) 0 (.port 1 2) = pU := by
    rw [hMonoU.2, hSimU.2.1, hMapId, hMapId]
  have hpT2 : collectDepths g₂ (g₂.nodes.length - 1) 0 (.port 1 1) = (mapDepths (· + delta) pT.1, mapDepths (· + delta) pT.2) := by
    rw [hMonoT.2, hSimT.2.1]
  have hpU_in : (∀ p ∈ pU.1, 2 ≤ p.1 ∧ p.1 < B) ∧ (∀ p ∈ pU.2, 2 ≤ p.1 ∧ p.1 < B) := ⟨hSimU.2.2.1, hSimU.2.2.2⟩
  have hpT_in : (∀ p ∈ pT.1, 0 < p.1) ∧ (∀ p ∈ pT.2, 0 < p.1) := ⟨hSimT.2.2.1, hSimT.2.2.2⟩
  -- Part 1: ShiftsFuelOk (.app U t)
  have hShifts2 : ShiftsFuelOk (.app U t) := by
    refine ⟨?_, ?_⟩
    · change collectDepthsOk g₂ g₂.nodes.length (.port 0 0) = true
      rw [hCD_G2_unfold.1, hMonoU.1, hMonoT.1]; rfl
    · intro m tg hm hmPos
      by_cases hlt : m < B
      · have hInH := hNodeG2_ltB m tg hm hlt
        have hInG1 := hNodeH_G1_of m tg hInH
        by_cases hm1 : m = 1
        · subst hm1
          exact ⟨(hClimb1_G2 0 (by decide)).1, (hClimb1_G2 1 (by decide)).1, (hClimb1_G2 2 (by decide)).1⟩
        · have h2 : 2 ≤ m := by omega
          exact ⟨(hClimbU m tg hInG1 h2 hlt 0 (by decide)).1,
                 (hClimbU m tg hInG1 h2 hlt 1 (by decide)).1,
                 (hClimbU m tg hInG1 h2 hlt 2 (by decide)).1⟩
      · rw [hSNodes, List.mem_reverse, List.mem_append] at hm
        rcases hm with hMap | hH
        · obtain ⟨⟨k, tg'⟩, hk, hEq⟩ := List.mem_map.mp hMap
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          have hkPos : 0 < k := by have := (idsT _ hk).1; simp [rootBuilder] at this; omega
          have hkMem := (hArgIff k tg' hkPos).mpr hk
          exact ⟨(hClimbT k tg' hkPos hkMem 0 (by decide)).1,
                 (hClimbT k tg' hkPos hkMem 1 (by decide)).1,
                 (hClimbT k tg' hkPos hkMem 2 (by decide)).1⟩
        · have := hBLt _ hH; omega
  -- Part 2: initialVarShifts agreement on header (m ≠ B)
  have hInitU : ∀ m tg, (m, tg) ∈ g₁.nodes → m ≠ B → initialVarShifts g₂ m = initialVarShifts g₁ m := by
    intro m tg hm hneB
    have hInH : (m, tg) ∈ (appFnHeader U).nodes := by
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      exact hm.resolve_left (fun h => hneB (Prod.mk.inj h).1)
    have hltB : m < B := hBLt _ hInH
    unfold initialVarShifts
    dsimp only
    rw [hCD_G2_unfold.2, hCD_G1_unfold, hpU2, hpT2, hCD_G1_B]
    dsimp only
    have hAppNoneT : (mapDepths (· + delta) pT.2).lookup m = none :=
      lookup_mapDepths_not_mem pT.2 (fun p hp => by have := hpT_in.2 p hp; omega)
    have hAppsEq : ((1, 0) :: (pU.2 ++ mapDepths (· + delta) pT.2)).lookup m =
        ((1, 0) :: (pU.2 ++ [])).lookup m := by
      simp only [List.lookup, List.append_nil]
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [beq_false_of_ne hm1, lookup_append_of_right_none hAppNoneT]
    rw [hAppsEq, hTagU m hltB]
    cases ha : ((1, 0) :: (pU.2 ++ [])).lookup m with
    | none => rfl
    | some d =>
      dsimp only
      by_cases hm0 : m = 0
      · subst hm0; simp [hTag0G1]
      · by_cases hm1 : m = 1
        · subst hm1
          simp only [hTag1G1, (hClimb1_G2 1 (by decide)).2, (hClimb1_G2 2 (by decide)).2,
            hClimb1_G1 1 (by decide), hClimb1_G1 2 (by decide)]
        · have h2 : 2 ≤ m := by omega
          have hShiftEq : ∀ s ∈ [0, 1, 2],
              (match climbToLam g₂ g₂.nodes.length (.port m s) with
               | none => 0
               | some lamId => match (pU.1 ++ mapDepths (· + delta) pT.1).lookup lamId with | none => 0 | some bd => d - bd) =
              (match climbToLam g₁ g₁.nodes.length (.port m s) with
               | none => 0
               | some lamId => match (pU.1 ++ [(B, 1)]).lookup lamId with | none => 0 | some bd => d - bd) := by
            intro s hs
            have hc := hClimbU m tg hm h2 hltB s hs
            rw [hc.2.1]
            cases hl : climbToLam g₁ g₁.nodes.length (.port m s) with
            | none => rfl
            | some lamId =>
              have hLamLt := (hc.2.2 lamId hl).2
              have hNoneT : (mapDepths (· + delta) pT.1).lookup lamId = none :=
                lookup_mapDepths_not_mem pT.1 (fun p hp => by have := hpT_in.1 p hp; omega)
              have hNoneB : ([(B, 1)] : List (Nat × Nat)).lookup lamId = none := by
                simp [List.lookup, beq_false_of_ne (show lamId ≠ B by omega)]
              dsimp only
              rw [lookup_append_of_right_none hNoneT, lookup_append_of_right_none hNoneB]
          cases htg1 : tagOf g₁ m with
          | none => rfl
          | some tgm =>
            cases tgm with
            | lapp => exact Prod.ext (hShiftEq 1 (by decide)) (hShiftEq 2 (by decide))
            | app => exact Prod.ext (hShiftEq 1 (by decide)) (hShiftEq 0 (by decide))
            | _ => rfl
  -- Part 3: initialVarShifts agreement on arg (0 < m)
  have hInitT : ∀ m tg, 0 < m → (m, tg) ∈ gT.nodes → initialVarShifts g₂ (m + delta) = initialVarShifts gT m := by
    intro m tg hmPos hm
    have hInjD : Function.Injective (· + delta) := fun _ _ h => Nat.add_right_cancel h
    unfold initialVarShifts
    dsimp only
    rw [hCD_G2_unfold.2, hpU2, hpT2]
    dsimp only
    have hNe1 : m + delta ≠ 1 := by omega
    have hNoneU_app : pU.2.lookup (m + delta) = none := by
      have hAux : ∀ xs : List (Nat × Nat), (∀ p ∈ xs, p.1 < B) → xs.lookup (m + delta) = none := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons hd tl ih =>
          intro h; rcases hd with ⟨a, b⟩; simp only [List.lookup]
          have ha := h (a, b) List.mem_cons_self
          rw [beq_false_of_ne (by omega)]
          exact ih (fun p hp => h p (.tail _ hp))
      exact hAux pU.2 (fun p hp => (hpU_in.2 p hp).2)
    have hAppsEq : ((1, 0) :: (pU.2 ++ mapDepths (· + delta) pT.2)).lookup (m + delta) = pT.2.lookup m := by
      simp only [List.lookup, beq_false_of_ne hNe1]
      rw [lookup_append_right_opt _ _ _ hNoneU_app, lookup_mapDepths hInjD]
    rw [hAppsEq, hTagT m hmPos]
    cases ha : pT.2.lookup m with
    | none => rfl
    | some d =>
      dsimp only
      have hShiftEq : ∀ s ∈ [0, 1, 2],
          (match climbToLam g₂ g₂.nodes.length (.port (m + delta) s) with
           | none => 0
           | some lamId => match (pU.1 ++ mapDepths (· + delta) pT.1).lookup lamId with | none => 0 | some bd => d - bd) =
          (match climbToLam gT gT.nodes.length (.port m s) with
           | none => 0
           | some lamId => match pT.1.lookup lamId with | none => 0 | some bd => d - bd) := by
        intro s hs
        have hc := hClimbT m tg hmPos hm s hs
        rw [hc.2.1]
        cases hl : climbToLam gT gT.nodes.length (.port m s) with
        | none => rfl
        | some lamId =>
          have hLamPos := hc.2.2 lamId hl
          have hNoneU : pU.1.lookup (lamId + delta) = none := by
            have hAux : ∀ xs : List (Nat × Nat), (∀ p ∈ xs, p.1 < B) → xs.lookup (lamId + delta) = none := by
              intro xs; induction xs with
              | nil => intro _; rfl
              | cons hd tl ih =>
                intro h; rcases hd with ⟨a, b⟩; simp only [List.lookup]
                have ha := h (a, b) List.mem_cons_self
                rw [beq_false_of_ne (by omega)]
                exact ih (fun p hp => h p (.tail _ hp))
            exact hAux pU.1 (fun p hp => (hpU_in.1 p hp).2)
          simp only [Option.map_some]
          rw [lookup_append_right_opt _ _ _ hNoneU, lookup_mapDepths hInjD]
      cases htgT : tagOf gT m with
      | none => rfl
      | some tgm =>
        cases tgm with
        | lapp => exact Prod.ext (hShiftEq 1 (by decide)) (hShiftEq 2 (by decide))
        | app => exact Prod.ext (hShiftEq 1 (by decide)) (hShiftEq 0 (by decide))
        | _ => rfl
  exact ⟨hShifts2, hInitU, hInitT⟩

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.ShiftsInv

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part3C

open S8S10.Schedule
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part1
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.RecordEquiv
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.ShiftsInv
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement
open ContractWire ContractWire.Connectivity ContractWirePath
open RepresentativeFire (Names)
open Compiler (Builder emit bindTree useLocations)
open Compiler.BinderUsePartition (layout)
open Compiler.IdentityOperandEmission (Relocation Placements Fragments InFragment mapNode mapWire)

/-! ============================================================================
    PART 3C — PARAMETRIC `∀ n ≥ 2`, `commIdChain n → I`
    (`47n + 2` commits, `2n` growing bilateral COMMs, `9n` ANNs, ALL schedules!)
    ALL 7 PILLARS: `O1 + O2 + O3 + O4 + B2 + B3 (10/10) + B5-W2 (NearLinearRAM c=1)`!
    ============================================================================ -/

def iterWrap (U : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => .app U (iterWrap U n t)

def commIdChain (n : Nat) : Term := iterWrap commId n idTerm

theorem idTerm_closed : idTerm.Closed := (by decide : 0 < 0 + 1)

theorem church_closed (n : Nat) : (church n).Closed := by
  change (iter n (.var 1) (.var 0)).Scoped (0 + 1 + 1)
  have hAux : ∀ m, (iter m (.var 1) (.var 0)).Scoped 2 := by
    intro m; induction m with
    | zero => exact (by decide : 0 < 2)
    | succ _ ih => exact ⟨(by decide : 1 < 2), ih⟩
  exact hAux n

theorem commId_closed : commId.Closed := ⟨⟨church_closed 2, church_closed 2⟩, idTerm_closed⟩

theorem iterWrap_closed {U t : Term} (hU : U.Closed) (ct : t.Closed) (n : Nat) :
    (iterWrap U n t).Closed := by
  induction n with
  | zero => exact ct
  | succ _ ih => exact ⟨hU, ih⟩

theorem commIdChain_closed (n : Nat) : (commIdChain n).Closed :=
  iterWrap_closed commId_closed idTerm_closed n

/-! ### Local Name/Wire/History Helpers -/

private def adjustRange3C (f : Names) (baseR baseS : Nat) : Nat → Names
  | 0 => f
  | k + 1 =>
    let f' := adjustRange3C f baseR baseS k
    f'.adjust (f'.name (baseR + k)) (baseS + k)

private theorem adjustRange3C_spec (f : Names) (baseR baseS n : Nat) :
    (∀ m < baseR, f.name m < baseS → (adjustRange3C f baseR baseS n).name m = f.name m) ∧
    (∀ j < n, (adjustRange3C f baseR baseS n).name (baseR + j) = baseS + j) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    let f' := adjustRange3C f baseR baseS k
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

private theorem nativeRhs_node_ids_lt3C {a b : Tag} {bit : Bool} {rhs : Net Tag}
    (rule : nativeRhs bit a b = some rhs) {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) :
    k < rhs.nodes.length := by
  have hAll : ∀ a' b' bit', (nativeRhs bit' a' b').all (fun r => r.nodes.all (fun p => p.1 < r.nodes.length)) = true := by
    intro a' b' bit'; cases a' <;> cases b' <;> cases bit' <;> decide +kernel
  have hr := hAll a b bit
  rw [rule] at hr
  exact of_decide_eq_true (List.all_eq_true.mp hr (k, tg) hm)

private theorem contract_hasWire_rename3C {g h rhs : Net Tag} {i j : Nat} {a b : Tag} {f f' : Names}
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
  let hMap : Joint → Joint := fun
    | .socket k => .socket k
    | .outer e => .outer (renameEndpoint f'.name e)
  have hOldEnd : ∀ {e : Endpoint} {x : Joint}, e ∈ FanNativeWires.ends g.wires →
      oldEnd i j (nativeSignature.aux a).length e = some x →
      oldEnd (f.name i) (f.name j) (nativeSignature.aux a).length (renameEndpoint f.name e) = some (hMap x) := by
    intro e x he hx
    cases e with
    | pin k => simp only [oldEnd, Option.some.injEq] at hx; subst hx; rfl
    | port m s =>
      cases s with
      | zero =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx
        · by_cases hmj : m = j
          · subst hmj; simp [oldEnd, hmi] at hx
          · have hf1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have hf2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
            simp [renameEndpoint, oldEnd, hf1, hf2, hMap, hOld m tg hm]
      | succ s' =>
        by_cases hmi : m = i
        · subst hmi; simp [oldEnd] at hx; cases hx; simp [renameEndpoint, oldEnd, hMap]
        · by_cases hmj : m = j
          · have hji : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            subst hmj; simp [oldEnd, hmi] at hx; cases hx; simp [renameEndpoint, oldEnd, hji, hMap]
          · have hf1 : f.name m ≠ f.name i := fun h => hmi (f.injective h)
            have hf2 : f.name m ≠ f.name j := fun h => hmj (f.injective h)
            simp [oldEnd, hmi, hmj] at hx; cases hx
            obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed wfg).declared he
            simp [renameEndpoint, oldEnd, hf1, hf2, hMap, hOld m tg hm]
  have hNewEnd : ∀ {e : Endpoint}, e ∈ FanNativeWires.ends rhs.wires →
      newEnd h.nextId e = hMap (newEnd g.nextId e) := by
    intro e he; cases e with
    | pin k => rfl
    | port k s =>
      obtain ⟨tg, hm, _⟩ := (FanNativeWires.Regular.of_wellFormed typed).declared he
      simp [newEnd, hMap, renameEndpoint, hNew k tg hm]
  have hWalk : ∀ {u v : Joint},
      Walk (staged nativeSignature g i j a rhs) u v →
      Walk (staged nativeSignature h (f.name i) (f.name j) a rhs) (hMap u) (hMap v) := by
    intro u v w
    induction w with
    | refl _ => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | edge m =>
      rcases List.mem_append.mp m with hold | hnew
      · obtain ⟨⟨e1, e2⟩, hmem, hboth⟩ := List.mem_filterMap.mp hold
        change both (oldEnd i j (nativeSignature.aux a).length) (e1, e2) = some _ at hboth
        cases ho1 : oldEnd i j (nativeSignature.aux a).length e1 with
        | none => simp [both, ho1] at hboth
        | some u' =>
          cases ho2 : oldEnd i j (nativeSignature.aux a).length e2 with
          | none => simp [both, ho1, ho2] at hboth
          | some v' =>
            simp [both, ho1, ho2] at hboth; obtain ⟨rfl, rfl⟩ := hboth
            have hwH := hWires e1 e2 (.inl hmem)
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
  intro x y hxy
  obtain ⟨hne, walk⟩ := (hasWire_iff wfg liveG typed x y).mp hxy
  have hne' : renameEndpoint f'.name x ≠ renameEndpoint f'.name y := by
    intro hEq; apply hne
    cases x <;> cases y <;> simp [renameEndpoint] at hEq
    · exact congrArg _ hEq
    · rw [f'.injective hEq.1, hEq.2]
  exact (hasWire_iff wfh liveH typed _ _).mpr ⟨hne', hWalk walk⟩

private theorem request_preserved_step3C {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame} {id : Nat} {tg : Tag}
    (edge : RefFire o r f u) (hmem : (id, tg) ∈ r.net.nodes)
    (hneP : id ≠ f.positiveId) (hneN : id ≠ f.negativeId) :
    FrontCopyFanHistory.history base u.past id = FrontCopyFanHistory.history base r.past id := by
  cases edge with
  | @fire i j a b rhs live _ =>
    have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem hmem
    change FrontCopyFanHistory.advance (FrontCopyFanHistory.history base r.past) (frameOf o r i j a b) id = _
    unfold FrontCopyFanHistory.advance
    have hnp : ¬ (id = i ∨ id = j) := fun h => h.elim hneP hneN
    simp [frameOf, hlt, hnp]

private theorem request_born_step3C {base : Nat → Option SourceForkRequests.Request}
    {o : Oracle} {r u : RefState} {f : Frame}
    (edge : RefFire o r f u) (k : Nat) :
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
  cases edge with
  | @fire i j a b rhs live _ =>
    change FrontCopyFanHistory.advance (FrontCopyFanHistory.history base r.past) (frameOf o r i j a b) (r.net.nextId + k) = _
    unfold FrontCopyFanHistory.advance
    have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hsub : r.net.nextId + k - r.net.nextId = k := by omega
    simp [frameOf, hge, hsub]
    rfl

private theorem base_preserved_step3C {o : Oracle} {r u : RefState} {f : Frame} {t : Term} {A : Placement}
    (edge : RefFire o r f u)
    (hb : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t) :
    (fun id => (SourcePlacementRecovery.fork? u id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id
  have hInit : u.initialNet = r.initialNet := edge.initialNet_eq
  have hFk : SourcePlacementRecovery.fork? u id = SourcePlacementRecovery.fork? r id := by
    simp [SourcePlacementRecovery.fork?, RefState.source?, SourcePlacementRecovery.placement, hInit]
  rw [hFk]; exact congrFun hb id

private theorem base_of_steps3C {o : Oracle} {t : Term} {A : Placement} (ct : t.Closed)
    {k : Nat} {r : RefState} (h : Schedule.Steps (RefStep o) k (refInit A t) r) :
    (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup A t := by
  funext id
  rw [SourcePlacementRecovery.fork_of_steps ct h id]; rfl

private theorem records31G_preserved_step {o : Oracle} {r u : RefState} {f : Frame} {id : Nat} {tg tg' : Tag}
    (edge : RefFire o r f u) (hmem : (id, tg) ∈ r.net.nodes) :
    records31G u id tg' = records31G r id tg' := by
  have hInit : refInitialNet31G u = refInitialNet31G r := refInitialNet_step edge
  have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem hmem
  cases edge with
  | @fire i j a b rhs _ _ =>
    rw [records31G, hInit]
    simp only [history31G, advance31G, frameOf, if_pos hlt]
    rfl

private theorem records31G_born_step {o : Oracle} {r u : RefState} {f : Frame}
    (edge : RefFire o r f u) (k : Nat) (tg : Tag) :
    records31G u (r.net.nextId + k) tg =
      absorbedChildRecord31G f.action.positive f.action.negative
        (polMixDecision31G (records31G r f.positiveId f.action.positive)
          (records31G r f.negativeId f.action.negative))
        (records31G r f.positiveId f.action.positive)
        (records31G r f.negativeId f.action.negative) k tg := by
  have hInit : refInitialNet31G u = refInitialNet31G r := refInitialNet_step edge
  cases edge with
  | @fire i j a b rhs _ _ =>
    have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hsub : r.net.nextId + k - r.net.nextId = k := by omega
    rw [records31G, hInit]
    simp only [history31G, advance31G, frameOf, actionOf, if_neg hge, hsub]
    rfl

/-! ### Source-Path Shift Homomorphism & Fork Relocation for `.app U t` -/

def shiftAddr (p : Source.Addr) : Source.Addr := .arg :: p

theorem shiftAddr_injective : Function.Injective shiftAddr :=
  fun _ _ h => (List.cons.inj h).2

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

def shiftRequest (q : SourceForkRequests.Request) : SourceForkRequests.Request :=
  ⟨shiftAddr q.owner, shiftAddr q.cut, q.left.map shiftAddr, q.right.map shiftAddr⟩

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
      have hF2 := hF.2.1; have hS' : s'.next = s.next + 1 := rfl; omega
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

/-! ### Aligned Shifted Trace Simulation (`AlignedCompareSimShift`) -/

def NoNfrcDup (f : Frame) : Prop :=
  ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)

structure AlignedCompareSimShift (inner outer : Term) (φ_h : Nat → Nat) (r s : RefState) (f : Names) : Prop where
  hinj : Function.Injective φ_h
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
  recs : ∀ m tg, (m, tg) ∈ r.net.nodes →
    Record31GEquivMod φ_h tg (records31G r m tg) (records31G s (f.name m) tg)

private theorem AlignedCompareSimShift.step {inner outer : Term} {φ_h : Nat → Nat}
    {r s u : RefState} {f : Names} {fr : Frame}
    (sim : AlignedCompareSimShift inner outer φ_h r s f)
    (edge : AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle r fr u)
    (hNoND : NoNfrcDup fr) :
    ∃ frS v f',
      AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle s frS v ∧
      frS.action = fr.action ∧
      AlignedCompareSimShift inner outer φ_h u v f' := by
  have edgeCmp := edge.1
  have edgePM := edge.2
  cases edgeCmp with
  | @fire i j a b rhs live rule =>
    have hNoND' : ¬ (a = .nfrcPos ∧ b = .dupNeg) := hNoND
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
    have hPM_eq : compPolMixOracle s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · left; obtain ⟨rfl, rfl⟩ := hfan
        have hEqR : compPolMixOracle r i j = FrontCopyFanHistory.compareRequests r i j := by
          exact SourceTableReference.recorded edgePM (by simp [frameOf, actionOf] : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos .dupNeg).action.pairing = some (FrontCopyFanHistory.compareRequests r i j))
        have hEqPM : compPolMixOracle s (f.name i) (f.name j) = compPolMixOracle r i j := by
          rw [compPolMix_eq_polMix_oracle]
          exact polMixDecision31G_equivMod sim.hinj (sim.recs i .dupPos live.2.1) (sim.recs j .dupNeg live.2.2.1)
        rcases hCmp with hC | hN
        · exact hEqPM.trans (hEqR.trans hC.symm)
        · exact (hN ⟨rfl, rfl⟩).elim
      · exact .inr hfan
    have ruleS_cmp : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs := by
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
    have hActPM_S : actionOf a b (compPolMixOracle s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) := by
      rcases hPM_eq with hEq | hNonFan
      · rw [hEq]
      · unfold actionOf
        have hbf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        simp [hbf]
    have ruleS_PM : nativeRhs (compPolMixOracle s (f.name i) (f.name j)) a b = some rhs := by
      rcases hPM_eq with hEq | hNonFan
      · rw [hEq]; exact ruleS_cmp
      · have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
          intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        rw [hIndep _ (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j))]; exact ruleS_cmp
    let stepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
      RefFire.fire live rule
    let frS := frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs, frS :: s.past⟩
    have stepS_cmp : RefFire FrontCopyFanHistory.compareRequests s frS v := RefFire.fire liveS ruleS_cmp
    have hFrS_PM : frameOf compPolMixOracle s (f.name i) (f.name j) a b = frS := by
      simp [frS, frameOf, hActPM_S]
    have stepS_PM : RefFire compPolMixOracle s frS v := by
      have h := RefFire.fire (oracle := compPolMixOracle) liveS ruleS_PM
      simpa [v, hFrS_PM] using h
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange3C f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange3C_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → f'.name m = f.name m := fun m tg hm =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt3C rule hm)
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
    have hWires' := contract_hasWire_rename3C sim.wfR sim.wfS live liveS hTyped sim.wires hOld hNew
    have hBaseR' := base_preserved_step3C stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP outer := base_preserved_step3C stepS_cmp sim.baseS
    refine ⟨frS, v, f', ⟨stepS_cmp, stepS_PM⟩, hActEq, sim.hinj,
      contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      hNodes', hWires', hBaseR', hBaseS', ?_, ?_⟩
    · intro m tg hmU hfan
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR]
        change FrontCopyFanHistory.requestAt v (f.name m) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_preserved_step3C stepS_cmp ((sim.nodes m tg).mp hmR)
              (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
            request_preserved_step3C stepR hmR hmi hmj]
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hfan
      · rw [hNew k tg hk]
        change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_born_step3C stepS_cmp k, request_born_step3C stepR k]
        have hFrS : frS.action = (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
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
            have hPIdS : frS.positiveId = f.name i := rfl
            have hNIdS : frS.negativeId = f.name j := rfl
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
            simp only [frS, frameOf, ↓reduceIte, hP, Option.map_map]; rfl
          · by_cases hb : b = .dupNeg
            · subst hb
              have hN := sim.reqs j .dupNeg live.2.2.1 (.inr rfl)
              simp only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] at hN
              simp only [frS, frameOf, ha, ↓reduceIte, hN, Option.map_map]; rfl
            · simp [ha, hb]
    · intro m tg hmU
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, _, _⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR, records31G_preserved_step stepR hmR, records31G_preserved_step stepS_cmp ((sim.nodes m tg).mp hmR)]
        exact sim.recs m tg hmR
      · rw [hNew k tg hk, records31G_born_step stepR k tg, records31G_born_step stepS_cmp k tg]
        simp only [frS, frameOf, actionOf]
        have hSameEq : polMixDecision31G (records31G s (f.name i) a) (records31G s (f.name j) b) =
            polMixDecision31G (records31G r i a) (records31G r j b) ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
          by_cases hfan : a = .dupPos ∧ b = .dupNeg
          · left; obtain ⟨rfl, rfl⟩ := hfan
            exact polMixDecision31G_equivMod sim.hinj (sim.recs i .dupPos live.2.1) (sim.recs j .dupNeg live.2.2.1)
          · exact .inr hfan
        by_cases hfan : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl, rfl⟩ := hfan
          have hDecEq : polMixDecision31G (records31G s (f.name i) .dupPos) (records31G s (f.name j) .dupNeg) =
              polMixDecision31G (records31G r i .dupPos) (records31G r j .dupNeg) :=
            polMixDecision31G_equivMod sim.hinj (sim.recs i .dupPos live.2.1) (sim.recs j .dupNeg live.2.2.1)
          have hEqBit : polMixDecision31G (records31G r i .dupPos) (records31G r j .dupNeg) =
              FrontCopyFanHistory.compareRequests r i j := by
            have h1 := SourceTableReference.recorded edgePM (by simp [frameOf, actionOf] : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos .dupNeg).action.pairing = some (FrontCopyFanHistory.compareRequests r i j))
            rw [compPolMix_eq_polMix_oracle] at h1
            exact h1
          rw [hDecEq]
          exact absorbedChildRecord31G_equivMod (by rw [if_pos ⟨rfl, rfl⟩, hEqBit]; exact rule) hNoND'
            (sim.recs i .dupPos live.2.1) (sim.recs j .dupNeg live.2.2.1) hk
        · have hRuleF : nativeRhs (if a = .dupPos ∧ b = .dupNeg then polMixDecision31G (records31G r i a) (records31G r j b) else false) a b = some rhs := by
            rw [if_neg hfan]
            have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
              intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
            exact (hIndep false _).trans rule
          have hAbsIndep : ∀ s1 s2 r1 r2,
              absorbedChildRecord31G a b s1 r1 r2 k tg = absorbedChildRecord31G a b s2 r1 r2 k tg := by
            intro s1 s2 r1 r2
            unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G
            cases a <;> cases b <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
          rw [hAbsIndep (polMixDecision31G (records31G s (f.name i) a) (records31G s (f.name j) b))
              (polMixDecision31G (records31G r i a) (records31G r j b))]
          exact absorbedChildRecord31G_equivMod hRuleF hNoND' (sim.recs i a live.2.1) (sim.recs j b live.2.2.1) hk

private theorem AlignedCompareSimShift.trace {inner outer : Term} {φ_h : Nat → Nat}
    {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : AlignedCompareSimShift inner outer φ_h r s f)
    (tr : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs r u)
    (hNoND : ∀ fr ∈ fs, NoNfrcDup fr) :
    ∃ gs v f',
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      AlignedCompareSimShift inner outer φ_h u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | cons edge _ ih =>
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step edge (hNoND _ List.mem_cons_self)
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1 (fun x hx => hNoND x (.tail _ hx))
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

/-! ### Aligned `OpaqueArgSim` Context-Substitution Machinery -/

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

structure AlignedOpaqueArgSim (U t : Term) (root_i root_s : Nat) (r s : RefState) (f : Names) : Prop where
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
  recs : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ (appFnHeader U).next →
    Record31GEquivMod id tg (records31G r m tg) (records31G s (f.name m) tg)
  recsArg : ∀ m tg, 0 < m → (m, tg) ∈ (compileRoot allLAPP t).nodes →
    Record31GEquivMod (· + ((appFnHeader U).next - 1)) tg
      (records31G (refInit allLAPP t) m tg) (records31G s (m + ((appFnHeader U).next - 1)) tg)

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
      | port m2 s2 => by_cases h2B : m2 = B <;> simp [mapStubEnd, h2B, he_t] at hEq
    | port m1 s1 =>
      have hxDecl := (FanNativeWires.Regular.of_wellFormed (contract_wellFormed wfg liveG typed)).declared
        (FanNativeWires.end_of_wire hxy)
      cases y with
      | pin k2 => by_cases h1B : m1 = B <;> simp [mapStubEnd, h1B, he_t] at hEq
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

private theorem AlignedOpaqueArgSim.init {U t : Term} (hU : U.Closed) (ct : t.Closed)
    (hHU : HeaderFuelOk U = true) (hFT : ShiftsFuelOk t)
    {root_i root_s : Nat} {tg_r : Tag} (hRootPos : 0 < root_i)
    (_hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (hRootWire : (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s)) :
    AlignedOpaqueArgSim U t root_i root_s
      (refInit allLAPP (.app U idTerm)) (refInit allLAPP (.app U t)) idNames := by
  let B := (appFnHeader U).next
  let delta := B - 1
  have hB2 := (appFnHeader_bounds U).2
  have hBLt := (appFnHeader_bounds U).1
  have hShiftsInv := initialVarShifts_app_invariance hU ct hHU hFT hB2 hBLt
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
  have hBaseR := base_of_steps3C (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U idTerm) ⟨hU, idTerm_closed⟩ (k := 0) .nil
  have hBaseS := base_of_steps3C (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U t) ⟨hU, ct⟩ (k := 0) .nil
  have hArgIff : ∀ m tg, 0 < m → ((m, tg) ∈ (compileRoot allLAPP t).nodes ↔ (m, tg) ∈ nsT) := by
    intro m tg hm
    rw [hTNodes, List.mem_reverse, List.mem_append]
    simp [rootBuilder, show m ≠ 0 by omega]
  have hNotArgOfLt : ∀ m, m < B → ¬ isArgId t B m := by
    intro m hm ⟨k, tg, hk, _, hEq⟩; omega
  refine ⟨wfR, wfS, ?_, ?_, ?_, ?_, ?_, ?_, hBaseR, hBaseS, ?_, ?_, ?_, ?_⟩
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
        simp only [mapNode, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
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
        · refine .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(.port 0 0, .port root_i root_s), hm, by cases root_i with | zero => omega | succ _ => simp [mapWire, entryU]⟩)
        · refine .inr (by rw [hSWires, List.mem_reverse, List.mem_append]; left; exact List.mem_map.mpr ⟨(.port root_i root_s, .port 0 0), hm, by cases root_i with | zero => omega | succ _ => simp [mapWire, entryU]⟩)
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
    have hBaseT := base_of_steps3C (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
    unfold FrontCopyFanHistory.requestAt
    rw [hBaseS, hBaseT]
    simp only [FrontCopyFanHistory.history, refInit]
    rw [sourceForkLookup_app_arg_shift U t hm]
    cases SourceForkRequests.lookup allLAPP t m <;> rfl
  · intro m tg hm hne
    have hSh := hShiftsInv.2.1 m tg hm hne
    refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · exact congrArg Prod.fst hSh
    · exact congrArg Prod.snd hSh
  · intro m tg hm hmem
    have hSh := hShiftsInv.2.2 m tg hm hmem
    refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · exact congrArg Prod.fst hSh
    · exact congrArg Prod.snd hSh

private theorem AlignedOpaqueArgSim.step {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s u : RefState} {f : Names} {fr : Frame}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : AlignedOpaqueArgSim U t root_i root_s r s f)
    (edge : AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle r fr u)
    (hAvoidP : fr.positiveId ≠ (appFnHeader U).next)
    (hAvoidN : fr.negativeId ≠ (appFnHeader U).next)
    (hNoND : NoNfrcDup fr) :
    ∃ frS v f',
      AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle s frS v ∧
      frS.action = fr.action ∧
      AlignedOpaqueArgSim U t root_i root_s u v f' := by
  let B := (appFnHeader U).next
  let delta := B - 1
  have edgeCmp := edge.1
  have edgePM := edge.2
  cases edgeCmp with
  | @fire i j a b rhs live rule =>
    have hiB : i ≠ B := hAvoidP
    have hjB : j ≠ B := hAvoidN
    have hNoND' : ¬ (a = .nfrcPos ∧ b = .dupNeg) := hNoND
    have hiS := (sim.nodesNonArg i a).mp ⟨live.2.1, hiB⟩
    have hjS := (sim.nodesNonArg j b).mp ⟨live.2.2.1, hjB⟩
    have hwS : s.net.HasWire (.port (f.name i) 0) (.port (f.name j) 0) := by
      have hw := sim.wiresExt (.port i 0) (.port j 0) live.2.2.2.2.2
        (fun h => hiB (Endpoint.port.inj h).1) (fun h => hiB (Endpoint.port.inj h).1)
        (fun h => hjB (Endpoint.port.inj h).1) (fun h => hjB (Endpoint.port.inj h).1)
      simpa [mapStubEnd, hiB, hjB, B] using hw
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), hiS.1, hjS.1, live.2.2.2.1, live.2.2.2.2.1, hwS⟩
    have hCmp : FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests r i j := by
      simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt,
        sim.reqs i a live.2.1 hiB, sim.reqs j b live.2.2.1 hjB]
    have hPM_eq : compPolMixOracle s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · left; obtain ⟨rfl, rfl⟩ := hfan
        have hEqR : compPolMixOracle r i j = FrontCopyFanHistory.compareRequests r i j := by
          exact SourceTableReference.recorded edgePM (by simp [frameOf, actionOf] : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos .dupNeg).action.pairing = some (FrontCopyFanHistory.compareRequests r i j))
        have hEqPM : compPolMixOracle s (f.name i) (f.name j) = compPolMixOracle r i j := by
          rw [compPolMix_eq_polMix_oracle]
          exact polMixDecision31G_equivMod Function.injective_id (sim.recs i .dupPos live.2.1 hiB) (sim.recs j .dupNeg live.2.2.1 hjB)
        exact hEqPM.trans (hEqR.trans hCmp.symm)
      · exact .inr hfan
    have ruleS_cmp : nativeRhs (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) a b = some rhs := by
      rw [hCmp]; exact rule
    have hActEq : actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests r i j) := by rw [hCmp]
    have hActPM_S : actionOf a b (compPolMixOracle s (f.name i) (f.name j)) =
        actionOf a b (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j)) := by
      rcases hPM_eq with hEq | hNonFan
      · rw [hEq]
      · unfold actionOf
        have hbf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        simp [hbf]
    have ruleS_PM : nativeRhs (compPolMixOracle s (f.name i) (f.name j)) a b = some rhs := by
      rcases hPM_eq with hEq | hNonFan
      · rw [hEq]; exact ruleS_cmp
      · have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
          intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hNonFan ⟨rfl, rfl⟩).elim
        rw [hIndep _ (FrontCopyFanHistory.compareRequests s (f.name i) (f.name j))]; exact ruleS_cmp
    let stepR : RefFire FrontCopyFanHistory.compareRequests r (frameOf FrontCopyFanHistory.compareRequests r i j a b)
        ⟨contract nativeSignature r.net i j a b rhs, frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ :=
      RefFire.fire live rule
    let frS := frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b
    let v : RefState := ⟨contract nativeSignature s.net (f.name i) (f.name j) a b rhs, frS :: s.past⟩
    have stepS_cmp : RefFire FrontCopyFanHistory.compareRequests s frS v := RefFire.fire liveS ruleS_cmp
    have hFrS_PM : frameOf compPolMixOracle s (f.name i) (f.name j) a b = frS := by
      simp [frS, frameOf, hActPM_S]
    have stepS_PM : RefFire compPolMixOracle s frS v := by
      have h := RefFire.fire (oracle := compPolMixOracle) liveS ruleS_PM
      simpa [v, hFrS_PM] using h
    have hTyped := nativeRhs_valid a b _ rhs rule
    let f' := adjustRange3C f r.net.nextId s.net.nextId rhs.nodes.length
    have hAdj := adjustRange3C_spec f r.net.nextId s.net.nextId rhs.nodes.length
    have hOld : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ B → f'.name m = f.name m := fun m tg hm hne =>
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.nodesNonArg m tg).mp ⟨hm, hne⟩).1)
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt3C rule hm)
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
    have hBaseR' := base_preserved_step3C stepR sim.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP (.app U t) := base_preserved_step3C stepS_cmp sim.baseS
    refine ⟨frS, v, f', ⟨stepS_cmp, stepS_PM⟩, hActEq,
      contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      contract_retains_node sim.stubLive hiB.symm hjB.symm,
      sim.stubLoop.elim
        (fun w => .inl (contract_retains_wire w ⟨hiB.symm, hjB.symm⟩ ⟨hiB.symm, hjB.symm⟩))
        (fun w => .inr (contract_retains_wire w ⟨hiB.symm, hjB.symm⟩ ⟨hiB.symm, hjB.symm⟩)),
      hNodesNonArg', hNodesArg', hWiresExt', hWiresArg', hBaseR', hBaseS', ?_, ?_, ?_, ?_⟩
    · intro m tg hmU hmB
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR hmB]
        change FrontCopyFanHistory.requestAt v (f.name m) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_preserved_step3C stepS_cmp ((sim.nodesNonArg m tg).mp ⟨hmR, hmB⟩).1
              (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
            request_preserved_step3C stepR hmR hmi hmj]
        simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs m tg hmR hmB
      · rw [hNew k tg hk]
        change FrontCopyFanHistory.requestAt v (s.net.nextId + k) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_born_step3C stepS_cmp k, request_born_step3C stepR k]
        have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U t)) s.past (f.name i) =
            FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past i := by
          simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs i a live.2.1 hiB
        have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U t)) s.past (f.name j) =
            FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past j := by
          simpa only [FrontCopyFanHistory.requestAt, sim.baseR, sim.baseS] using sim.reqs j b live.2.2.1 hjB
        have hP1 : frS.positiveId = f.name i := rfl
        have hN1 : frS.negativeId = f.name j := rfl
        have hP0 : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hN0 : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        have hFrS : frS.action = (frameOf FrontCopyFanHistory.compareRequests r i j a b).action := hActEq
        rw [hP1, hN1, hP0, hN0, hFrS, hP, hN]
    · intro m tg hm hmem
      have hIsA : isArgId t B (m + delta) := ⟨m, tg, hm, hmem, rfl⟩
      change FrontCopyFanHistory.requestAt v (m + delta) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseS']
      have hNeP : m + delta ≠ frS.positiveId := by intro h; change m + delta = f.name i at h; exact hiS.2 (h ▸ hIsA)
      have hNeN : m + delta ≠ frS.negativeId := by intro h; change m + delta = f.name j at h; exact hjS.2 (h ▸ hIsA)
      rw [request_preserved_step3C stepS_cmp (sim.nodesArg m tg hm hmem) hNeP hNeN]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseS] using sim.reqsArg m tg hm hmem
    · intro m tg hmU hmB
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, _, _⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR hmB, records31G_preserved_step stepR hmR,
            records31G_preserved_step stepS_cmp ((sim.nodesNonArg m tg).mp ⟨hmR, hmB⟩).1]
        exact sim.recs m tg hmR hmB
      · rw [hNew k tg hk, records31G_born_step stepR k tg, records31G_born_step stepS_cmp k tg]
        simp only [frS, frameOf, actionOf]
        by_cases hfan : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl, rfl⟩ := hfan
          have hDecEq : polMixDecision31G (records31G s (f.name i) .dupPos) (records31G s (f.name j) .dupNeg) =
              polMixDecision31G (records31G r i .dupPos) (records31G r j .dupNeg) :=
            polMixDecision31G_equivMod Function.injective_id (sim.recs i .dupPos live.2.1 hiB) (sim.recs j .dupNeg live.2.2.1 hjB)
          have hEqBit : polMixDecision31G (records31G r i .dupPos) (records31G r j .dupNeg) =
              FrontCopyFanHistory.compareRequests r i j := by
            have h1 := SourceTableReference.recorded edgePM (by simp [frameOf, actionOf] : (frameOf FrontCopyFanHistory.compareRequests r i j .dupPos .dupNeg).action.pairing = some (FrontCopyFanHistory.compareRequests r i j))
            rw [compPolMix_eq_polMix_oracle] at h1; exact h1
          rw [hDecEq]
          exact absorbedChildRecord31G_equivMod (by rw [if_pos ⟨rfl, rfl⟩, hEqBit]; exact rule) hNoND'
            (sim.recs i .dupPos live.2.1 hiB) (sim.recs j .dupNeg live.2.2.1 hjB) hk
        · have hRuleF : nativeRhs (if a = .dupPos ∧ b = .dupNeg then polMixDecision31G (records31G r i a) (records31G r j b) else false) a b = some rhs := by
            rw [if_neg hfan]
            have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
              intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
            exact (hIndep false _).trans rule
          have hAbsIndep : ∀ s1 s2 r1 r2,
              absorbedChildRecord31G a b s1 r1 r2 k tg = absorbedChildRecord31G a b s2 r1 r2 k tg := by
            intro s1 s2 r1 r2
            unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G
            cases a <;> cases b <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
          rw [hAbsIndep (polMixDecision31G (records31G s (f.name i) a) (records31G s (f.name j) b))
              (polMixDecision31G (records31G r i a) (records31G r j b))]
          exact absorbedChildRecord31G_equivMod hRuleF hNoND' (sim.recs i a live.2.1 hiB) (sim.recs j b live.2.2.1 hjB) hk
    · intro m tg hm hmem
      rw [records31G_preserved_step stepS_cmp (sim.nodesArg m tg hm hmem)]
      exact sim.recsArg m tg hm hmem

private theorem AlignedOpaqueArgSim.trace {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s u : RefState} {f : Names} {fs : List Frame}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : AlignedOpaqueArgSim U t root_i root_s r s f)
    (tr : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs r u)
    (hAvoid : ∀ fr ∈ fs, fr.positiveId ≠ (appFnHeader U).next ∧ fr.negativeId ≠ (appFnHeader U).next)
    (hNoND : ∀ fr ∈ fs, NoNfrcDup fr) :
    ∃ gs v f',
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      AlignedOpaqueArgSim U t root_i root_s u v f' := by
  induction tr generalizing s f with
  | nil => exact ⟨[], s, f, .nil, rfl, sim⟩
  | @cons r0 fr r1 rest _ edge _ ih =>
    have hA0 := hAvoid fr List.mem_cons_self
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step ct hRootPos hRootMem edge hA0.1 hA0.2 (hNoND fr List.mem_cons_self)
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ :=
      ih sim1 (fun x hx => hAvoid x (.tail _ hx)) (fun x hx => hNoND x (.tail _ hx))
    exact ⟨g :: gs, z, f2, .cons stepS tailS, by simp [hAct, hActs], sim2⟩

private theorem initRecord31G_root_nfrcNeg {t : Term} (ct : t.Closed) :
    let r0 := initRecord31G (compileRoot allLAPP t) 0 .nfrcNeg
    r0.acc0 = false ∧ r0.acc1 = false ∧ r0.slot = 1 ∧ r0.stk = [false] ∧
    r0.varShiftArg = 0 ∧ r0.varShiftFn = 0 := by
  have wfT := compileRoot_wellFormed allLAPP t ct
  have extT := Compiler.CompiledForks.emit_extends allLAPP [] (.port 0 0) rootBuilder t
  have h0Mem : (0, Tag.nfrcNeg) ∈ (compileRoot allLAPP t).nodes := List.mem_reverse.mpr (extT.nodes (by simp [rootBuilder]))
  have hTag0 : tagOf (compileRoot allLAPP t) 0 = some .nfrcNeg := tagOf_eq_some_of_mem wfT h0Mem
  have hSh0 : initialVarShifts (compileRoot allLAPP t) 0 = (0, 0) := by
    unfold initialVarShifts; dsimp only
    cases (collectDepths (compileRoot allLAPP t) (compileRoot allLAPP t).nodes.length 0 (.port 0 0)).2.lookup 0 with
    | none => rfl
    | some _ => simp [hTag0]
  refine ⟨rfl, rfl, rfl, rfl, congrArg Prod.fst hSh0, congrArg Prod.snd hSh0⟩

private theorem AlignedOpaqueArgSim.finish {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s : RefState} {f : Names} {d_stub : Nat}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (hRootWire : (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s))
    (sim : AlignedOpaqueArgSim U t root_i root_s r s f)
    (hdNeB : d_stub ≠ (appFnHeader U).next)
    (hdLive : (d_stub, Tag.nfrcNeg) ∈ r.net.nodes)
    (hOnlyTwo : ∀ p ∈ r.net.nodes, p = ((appFnHeader U).next, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg))
    (hPinStub : r.net.HasWire (.pin 0) (.port d_stub 1))
    (hConnStub : r.net.HasWire (.port d_stub 0) (.port (appFnHeader U).next 0))
    (hStubRec :
      let rd := records31G r d_stub .nfrcNeg
      rd.acc0 = false ∧ rd.acc1 = false ∧ rd.slot = 1 ∧ rd.stk = [false] ∧
      rd.varShiftArg = 0 ∧ rd.varShiftFn = 0) :
    ∃ φ : Names, AlignedCompareSimShift t (.app U t) (· + ((appFnHeader U).next - 1)) (refInit allLAPP t) s φ := by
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
        refine List.nodup_cons.mpr ⟨?_, ih hl (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        intro hmem; obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hmem
        exact hx ((hinj y (.tail _ hy) x List.mem_cons_self hEq) ▸ hy)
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
      · subst hm0; have hTag := regT.tag_eq hm h0Mem; subst hTag; rw [hφ0]; exact hdS.1
      · rw [hφPos m tg (Nat.pos_of_ne_zero hm0) hm]; exact sim.nodesArg m tg (Nat.pos_of_ne_zero hm0) hm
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
    have hw := sim.wiresExt (.port d_stub 0) (.port B 0) hConnStub
      (fun h => hdNeB (Endpoint.port.inj h).1) (fun h => hdNeB (Endpoint.port.inj h).1)
      (by simp) (by simp)
    simpa [mapStubEnd, hdNeB, d_full, B, delta] using hw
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
      have hTag := regT.tag_eq hm h0Mem; subst hTag; simp [Tag.aux] at hS
      match k with
      | 0 =>
        have hy := unique_mate (ends_unique wfT) hxy hRootWire; subst hy
        simp only [renameEndpoint, hφ0, hφPos root_i tg_r hRootPos hRootMem]; exact hConnS
      | 1 =>
        have hy := unique_mate (ends_unique wfT) hxy hPinT.symm; subst hy
        simp only [renameEndpoint, hφ0]; exact hPinS.symm
      | _ + 2 => omega
    · by_cases hy0 : ∃ k, y = .port 0 k
      · obtain ⟨k, rfl⟩ := hy0
        obtain ⟨tg, hm, hS⟩ := regT.declared (FanNativeWires.end_of_wire hxy.symm)
        have hTag := regT.tag_eq hm h0Mem; subst hTag; simp [Tag.aux] at hS
        match k with
        | 0 =>
          have hx := unique_mate (ends_unique wfT) hxy.symm hRootWire; subst hx
          simp only [renameEndpoint, hφ0, hφPos root_i tg_r hRootPos hRootMem]; exact hConnS.symm
        | 1 =>
          have hx := unique_mate (ends_unique wfT) hxy.symm hPinT.symm; subst hx
          simp only [renameEndpoint, hφ0]; exact hPinS
        | _ + 2 => omega
      · have hxN : ∀ k, x ≠ .port 0 k := fun k hk => hx0 ⟨k, hk⟩
        have hyN : ∀ k, y ≠ .port 0 k := fun k hk => hy0 ⟨k, hk⟩
        rw [hRenNonZero x (FanNativeWires.end_of_wire hxy) hxN,
            hRenNonZero y (FanNativeWires.end_of_wire hxy.symm) hyN]
        exact sim.wiresArg x y hxy hxN hyN
  have hBaseT := base_of_steps3C (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
  refine ⟨φ, fun _ _ h => Nat.add_right_cancel h, wfT, sim.wfS, hNodes, hWires, hBaseT, sim.baseS, ?_, ?_⟩
  · intro m tg hm hfan
    have hmPos : 0 < m := by
      cases m with
      | succ _ => exact Nat.zero_lt_succ _
      | zero => have hTag := regT.tag_eq hm h0Mem; rcases hfan with rfl | rfl <;> cases hTag
    rw [hφPos m tg hmPos hm]
    exact sim.reqsArg m tg hmPos hm
  · intro m tg hm
    by_cases hm0 : m = 0
    · subst hm0
      have hTag := regT.tag_eq hm h0Mem; subst hTag
      rw [hφ0]
      have hRecD := sim.recs d_stub .nfrcNeg hdLive hdNeB
      have hR0 := initRecord31G_root_nfrcNeg ct
      rcases hRecD with ⟨ha0, ha1, hsl, hstk, _, hva, hvf⟩
      refine ⟨ha0.trans (hStubRec.1.trans hR0.1.symm), ha1.trans (hStubRec.2.1.trans hR0.2.1.symm),
        hsl.trans (hStubRec.2.2.1.trans hR0.2.2.1.symm), hstk.trans (hStubRec.2.2.2.1.trans hR0.2.2.2.1.symm),
        (fun h => by rcases h with h | h <;> cases h),
        hva.trans (hStubRec.2.2.2.2.1.trans hR0.2.2.2.2.1.symm),
        hvf.trans (hStubRec.2.2.2.2.2.trans hR0.2.2.2.2.2.symm)⟩
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm0
      rw [hφPos m tg hmPos hm]
      exact sim.recsArg m tg hmPos hm

/-! ### Memoized `O(u)` Flat-Table Wrapper Stub Aligned Auditor -/

def hasWireB (g : Net Tag) (u v : Endpoint) : Bool :=
  g.wires.any fun w => (w.1 == u && w.2 == v) || (w.1 == v && w.2 == u)

private theorem hasWire_of_hasWireB {g : Net Tag} {u v : Endpoint} (h : hasWireB g u v = true) :
    g.HasWire u v := by
  obtain ⟨⟨a, b⟩, hmem, hEq⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl hmem
  · exact .inr hmem

def recordIsDefaultStub (r : Record31G) : Bool :=
  (r.acc0 == false) && (r.acc1 == false) && (r.slot == 1) && (r.stk == [false]) &&
  (r.varShiftArg == 0) && (r.varShiftFn == 0)

def wrapperStubAlignedAuditAux (B steps comms anns d_stub : Nat) :
    Nat → RefState → List (Nat × Record31G) → List (Nat × Option ResidualRequests.Descriptor) → Bool
  | 0, _, _, _ => false
  | fuel + 1, r, tbl, htbl =>
    match ((PortOrigin.First.moves r.net).filter (fun m => m.i != B && m.j != B)).head? with
    | none =>
      (d_stub != B) &&
      (r.past.length == steps) &&
      (r.past.countP (fun f => f.action.pairing == some false) == comms) &&
      (r.past.countP (fun f => f.action.pairing == some true) == anns) &&
      (r.net.nodes.any (fun p => p == (d_stub, Tag.nfrcNeg))) &&
      (r.net.nodes.all (fun p => p == (B, Tag.lam) || p == (d_stub, Tag.nfrcNeg))) &&
      hasWireB r.net (.pin 0) (.port d_stub 1) &&
      hasWireB r.net (.port d_stub 0) (.port B 0) &&
      recordIsDefaultStub ((tbl.lookup d_stub).getD default)
    | some m =>
      let rA := (tbl.lookup m.i).getD default
      let rB := (tbl.lookup m.j).getD default
      let hA := (htbl.lookup m.i).getD none
      let hB := (htbl.lookup m.j).getD none
      let isFan := m.a == .dupPos && m.b == .dupNeg
      let bPM := if isFan then polMixDecision31G rA rB else false
      let okAgree :=
        if isFan then
          let bCmp := match hA, hB with
            | some p, some n => (p.owner, p.base.cut) == (n.owner, n.base.cut)
            | _, _ => false
          bPM == bCmp
        else true
      let okNoND := !(m.a == .nfrcPos && m.b == .dupNeg)
      if !okAgree || !okNoND then false
      else match nativeRhs bPM m.a m.b with
      | none => false
      | some rhs =>
        let act := actionOf m.a m.b bPM
        let fr : Frame := ⟨r.net, m.i, m.j, act⟩
        let s : RefState := ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs, fr :: r.past⟩
        let tbl' := stepRecordTable31G tbl r.net.nextId m.a m.b rA rB rhs
        let htbl' := stepHistTable htbl r.net.nextId act hA hB rhs
        wrapperStubAlignedAuditAux B steps comms anns d_stub fuel s tbl' htbl'

def wrapperStubAlignedAudit (U : Term) (fuel steps comms anns d_stub : Nat) : Bool :=
  let B := (appFnHeader U).next
  let r0 := refInit allLAPP (.app U idTerm)
  let base := SourceForkRequests.lookup allLAPP (.app U idTerm)
  wrapperStubAlignedAuditAux B steps comms anns d_stub fuel r0 (initRecordTable31G r0.net) (initHistTable base r0.net)

private theorem lookup_append_left3C {β : Type} (xs ys : List (Nat × β)) (k : Nat) (v : β)
    (h : xs.lookup k = some v) : (xs ++ ys).lookup k = some v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hka : (k == a)
    · simp only [hka] at h ⊢; exact ih h
    · simp only [hka] at h ⊢; exact h

private theorem lookup_append_right3C {β : Type} (xs ys : List (Nat × β)) (k : Nat)
    (hnot : ∀ p ∈ xs, p.1 ≠ k) : (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ a := (hnot (a, b) List.mem_cons_self).symm
    rw [beq_false_of_ne hne]
    exact ih (fun p hp => hnot p (.tail _ hp))

private theorem lookup_map_shift_unique3C {α β : Type} (xs : List (Nat × α)) (base : Nat) (f : Nat → α → β)
    (hnodup : (xs.map Prod.fst).Nodup) {k : Nat} {a : α} (hm : (k, a) ∈ xs) :
    (xs.map fun (i, x) => (base + i, f i x)).lookup (base + k) = some (f k a) := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.mp hm with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : base + k ≠ base + i := fun h =>
        hnodup.1 ((Nat.add_left_cancel h) ▸ List.mem_map.mpr ⟨(k, a), htl, rfl⟩)
      rw [beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem lookup_map_unique3C {α β : Type} (xs : List (Nat × α)) (f : Nat → α → β)
    (hnodup : (xs.map Prod.fst).Nodup) {k : Nat} {a : α} (hm : (k, a) ∈ xs) :
    (xs.map fun (i, x) => (i, f i x)).lookup k = some (f k a) := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨i, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, List.lookup]
    rcases List.mem_cons.mp hm with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
    · have hne : k ≠ i := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨(k, a), htl, rfl⟩)
      rw [beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem initRecordTable31G_eq3C (g : Net Tag) :
    initRecordTable31G g = g.nodes.map fun (i, tag) => (i, initRecord31G g i tag) := by
  unfold initRecordTable31G; dsimp only
  apply List.map_congr_left; intro ⟨i, tag⟩ _; rfl

private theorem wrapperStubAlignedAuditAux_sound {U : Term} {B steps comms anns d_stub fuel : Nat} {r : RefState}
    {tbl : List (Nat × Record31G)} {htbl : List (Nat × Option ResidualRequests.Descriptor)}
    (wf : r.net.WellFormed nativeSignature [.neg])
    (hBase : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
      SourceForkRequests.lookup allLAPP (.app U idTerm))
    (hTbl : ∀ id tg, (id, tg) ∈ r.net.nodes → tbl.lookup id = some (records31G r id tg))
    (hHtbl : ∀ id tg, (id, tg) ∈ r.net.nodes →
      htbl.lookup id = some (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past id))
    (hOk : wrapperStubAlignedAuditAux B steps comms anns d_stub fuel r tbl htbl = true) :
    ∃ fs z,
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs r z ∧
      (∀ fr ∈ fs, fr.positiveId ≠ B ∧ fr.negativeId ≠ B) ∧
      (∀ fr ∈ fs, NoNfrcDup fr) ∧
      z.past = fs.reverse ++ r.past ∧
      d_stub ≠ B ∧
      z.past.length = steps ∧
      z.past.countP (fun f => f.action.pairing == some false) = comms ∧
      z.past.countP (fun f => f.action.pairing == some true) = anns ∧
      (d_stub, Tag.nfrcNeg) ∈ z.net.nodes ∧
      (∀ p ∈ z.net.nodes, p = (B, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg)) ∧
      z.net.HasWire (.pin 0) (.port d_stub 1) ∧
      z.net.HasWire (.port d_stub 0) (.port B 0) ∧
      (let rd := records31G z d_stub .nfrcNeg
       rd.acc0 = false ∧ rd.acc1 = false ∧ rd.slot = 1 ∧ rd.stk = [false] ∧
       rd.varShiftArg = 0 ∧ rd.varShiftFn = 0) := by
  induction fuel generalizing r tbl htbl with
  | zero => simp [wrapperStubAlignedAuditAux] at hOk
  | succ fuel ih =>
    unfold wrapperStubAlignedAuditAux at hOk
    cases hHead : ((PortOrigin.First.moves r.net).filter (fun m => m.i != B && m.j != B)).head? with
    | none =>
      rw [hHead] at hOk
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at hOk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdNeB, hLen⟩, hComms⟩, hAnns⟩, ⟨pD, hpDMem, hpDEq⟩⟩, hOnlyTwo⟩, hPinB⟩, hConnB⟩, hRecDef⟩ := hOk
      have hdLive : (d_stub, Tag.nfrcNeg) ∈ r.net.nodes := hpDEq ▸ hpDMem
      have hRecEq : (tbl.lookup d_stub).getD default = records31G r d_stub .nfrcNeg := by
        rw [hTbl d_stub .nfrcNeg hdLive]; rfl
      rw [hRecEq] at hRecDef
      unfold recordIsDefaultStub at hRecDef
      simp only [Bool.and_eq_true, beq_iff_eq] at hRecDef
      exact ⟨[], r, .nil, by simp, by simp, rfl, hdNeB, hLen, hComms, hAnns, hdLive, hOnlyTwo,
        hasWire_of_hasWireB hPinB, hasWire_of_hasWireB hConnB,
        ⟨hRecDef.1.1.1.1.1, hRecDef.1.1.1.1.2, hRecDef.1.1.1.2, hRecDef.1.1.2, hRecDef.1.2, hRecDef.2⟩⟩
    | some m =>
      rw [hHead] at hOk
      dsimp only at hOk
      have hMemFilt := List.mem_of_mem_head? hHead
      obtain ⟨hMemMv, hAv⟩ := List.mem_filter.mp hMemFilt
      simp only [Bool.and_eq_true, bne_iff_ne] at hAv
      have hLive : ActiveAt nativeSignature r.net m.i m.j m.a m.b :=
        (PortOrigin.First.mem_moves r.net m).mp hMemMv
      have hRA : (tbl.lookup m.i).getD default = records31G r m.i m.a := by rw [hTbl m.i m.a hLive.2.1]; rfl
      have hRB : (tbl.lookup m.j).getD default = records31G r m.j m.b := by rw [hTbl m.j m.b hLive.2.2.1]; rfl
      have hHA : (htbl.lookup m.i).getD none = FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.i := by
        rw [hHtbl m.i m.a hLive.2.1]; rfl
      have hHB : (htbl.lookup m.j).getD none = FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.j := by
        rw [hHtbl m.j m.b hLive.2.2.1]; rfl
      let rA := (tbl.lookup m.i).getD default
      let rB := (tbl.lookup m.j).getD default
      let hA := (htbl.lookup m.i).getD none
      let hB := (htbl.lookup m.j).getD none
      let isFan := m.a == .dupPos && m.b == .dupNeg
      let bPM := if isFan then polMixDecision31G rA rB else false
      let bCmp := match hA, hB with | some p, some n => (p.owner, p.base.cut) == (n.owner, n.base.cut) | _, _ => false
      let okAgree := if isFan then bPM == bCmp else true
      let okNoND := !(m.a == .nfrcPos && m.b == .dupNeg)
      cases hAg : okAgree with
      | false =>
        change (if !okAgree || !okNoND then false else _) = true at hOk
        rw [hAg] at hOk; simp at hOk
      | true =>
        cases hND : okNoND with
        | false =>
          change (if !okAgree || !okNoND then false else _) = true at hOk
          rw [hAg, hND] at hOk; simp at hOk
        | true =>
          change (if !okAgree || !okNoND then false else _) = true at hOk
          rw [hAg, hND] at hOk; simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hRhs : nativeRhs bPM m.a m.b with
          | none => rw [hRhs] at hOk; cases hOk
          | some rhs =>
            rw [hRhs] at hOk
            have hNoNDF : ¬ (m.a = .nfrcPos ∧ m.b = .dupNeg) := by
              rintro ⟨h1, h2⟩; simp [okNoND, h1, h2] at hND
            have hStepPair :
                nativeRhs (polMixOracle31G r m.i m.j) m.a m.b = some rhs ∧
                actionOf m.a m.b bPM = actionOf m.a m.b (polMixOracle31G r m.i m.j) ∧
                nativeRhs (FrontCopyFanHistory.compareRequests r m.i m.j) m.a m.b = some rhs ∧
                actionOf m.a m.b bPM = actionOf m.a m.b (FrontCopyFanHistory.compareRequests r m.i m.j) := by
              by_cases hfan : m.a = .dupPos ∧ m.b = .dupNeg
              · obtain ⟨ha, hb⟩ := hfan
                have hcond : isFan = true := by simp [isFan, ha, hb]
                have hbit : bPM = polMixOracle31G r m.i m.j := by
                  simp only [bPM, hcond, ↓reduceIte, rA, rB, hRA, hRB, ha, hb]; rfl
                have hCmp_eq : bCmp = FrontCopyFanHistory.compareRequests r m.i m.j := by
                  simp only [bCmp, hA, hB, hHA, hHB, FrontCopyFanHistory.compareRequests,
                    FrontCopyFanHistory.keyAt, FrontCopyFanHistory.requestAt, hBase]
                  cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.i <;>
                    cases FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.j <;> rfl
                have hAg' : (if isFan then bPM == bCmp else true) = true := hAg
                rw [hcond] at hAg'; simp only [↓reduceIte, beq_iff_eq] at hAg'
                have hEqO : polMixOracle31G r m.i m.j = FrontCopyFanHistory.compareRequests r m.i m.j := by
                  rw [← hbit, hAg', hCmp_eq]
                rw [hbit] at hRhs
                exact ⟨hRhs, by rw [hbit], hEqO ▸ hRhs, by rw [hbit, hEqO]⟩
              · have hcond : isFan = false := by
                  simp only [isFan]; cases h1 : m.a <;> cases h2 : m.b <;> first | rfl | exact False.elim (hfan ⟨h1, h2⟩)
                have hIrrel : ∀ b1 b2, nativeRhs b1 m.a m.b = nativeRhs b2 m.a m.b := by
                  intro b1 b2; cases b1 <;> cases b2 <;>
                    (cases h1 : m.a <;> cases h2 : m.b <;> first | rfl | exact False.elim (hfan ⟨h1, h2⟩))
                refine ⟨(hIrrel _ _).trans hRhs, ?_, (hIrrel _ _).trans hRhs, ?_⟩
                · simp [actionOf, show (m.a == .dupPos && m.b == .dupNeg) = false from hcond]
                · simp [actionOf, show (m.a == .dupPos && m.b == .dupNeg) = false from hcond]
            let act := actionOf m.a m.b bPM
            let fr : Frame := ⟨r.net, m.i, m.j, act⟩
            let s : RefState := ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs, fr :: r.past⟩
            have hFrPM31 : fr = frameOf polMixOracle31G r m.i m.j m.a m.b := by simp [fr, act, frameOf, hStepPair.2.1]
            have hFrCmp : fr = frameOf FrontCopyFanHistory.compareRequests r m.i m.j m.a m.b := by simp [fr, act, frameOf, hStepPair.2.2.2]
            have hFirePM31 : RefFire polMixOracle31G r fr s := by dsimp only [s]; rw [hFrPM31]; exact RefFire.fire hLive hStepPair.1
            have hFirePM : RefFire compPolMixOracle r fr s := by rw [compPolMix_eq_polMix_oracle]; exact hFirePM31
            have hFireCmp : RefFire FrontCopyFanHistory.compareRequests r fr s := by dsimp only [s]; rw [hFrCmp]; exact RefFire.fire hLive hStepPair.2.2.1
            have wfS : s.net.WellFormed nativeSignature [.neg] := hFirePM31.wellFormed wf
            have hTyped : ValidRHS nativeSignature m.a m.b rhs := nativeRhs_valid _ _ _ _ hRhs
            have hRhsNodup : (rhs.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed hTyped
            have hBase' := base_preserved_step3C hFirePM31 hBase
            have hInit31 : refInitialNet31G s = refInitialNet31G r := refInitialNet_step hFirePM31
            have hTbl' : ∀ id tg, (id, tg) ∈ s.net.nodes →
                (stepRecordTable31G tbl r.net.nextId m.a m.b rA rB rhs).lookup id = some (records31G s id tg) := by
              intro id tg hm
              change (id, tg) ∈ (contract nativeSignature r.net m.i m.j m.a m.b rhs).nodes at hm
              rw [FanExchangeGraph.contract_member] at hm
              unfold stepRecordTable31G
              rcases hm with ⟨hmR, _, _⟩ | ⟨k, hk, rfl⟩
              · have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem hmR
                rw [lookup_append_right3C]
                · rw [hTbl id tg hmR]; congr 1
                  simp only [records31G, hInit31, s, history31G, advance31G, fr, if_pos hlt]
                · intro p hp; obtain ⟨⟨k', tg'⟩, _, rfl⟩ := List.mem_map.mp hp; dsimp only; omega
              · rw [lookup_append_left3C _ _ _ _ (lookup_map_shift_unique3C rhs.nodes r.net.nextId _ hRhsNodup hk)]
                congr 1
                have hge : ¬ (r.net.nextId + k < r.net.nextId) := by omega
                have hsub : r.net.nextId + k - r.net.nextId = k := by omega
                rw [records31G, hInit31]
                simp only [s, history31G, advance31G, fr, act, actionOf, if_neg hge, hsub]
                change absorbedChildRecord31G m.a m.b (polMixDecision31G rA rB) rA rB k tg =
                  absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G r m.i m.a) (records31G r m.j m.b))
                    (records31G r m.i m.a) (records31G r m.j m.b) k tg
                change rA = records31G r m.i m.a at hRA; change rB = records31G r m.j m.b at hRB
                rw [hRA, hRB]
            have hHtbl' : ∀ id tg, (id, tg) ∈ s.net.nodes →
                (stepHistTable htbl r.net.nextId act hA hB rhs).lookup id =
                  some (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) s.past id) := by
              intro id tg hm
              change (id, tg) ∈ (contract nativeSignature r.net m.i m.j m.a m.b rhs).nodes at hm
              rw [FanExchangeGraph.contract_member] at hm
              unfold stepHistTable; dsimp only
              rcases hm with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
              · have hlt : id < r.net.nextId := r.net.lt_nextId_of_mem hmR
                rw [lookup_append_right3C]
                · rw [hHtbl id tg hmR]; congr 1
                  change _ = FrontCopyFanHistory.advance _ fr id
                  unfold FrontCopyFanHistory.advance
                  have hltFr : id < fr.before.nextId := hlt
                  have hnotPN : ¬ (id = fr.positiveId ∨ id = fr.negativeId) := fun h => h.elim hmi hmj
                  rw [if_pos hltFr, if_neg hnotPN]
                · intro p hp; obtain ⟨⟨k', tg'⟩, _, rfl⟩ := List.mem_map.mp hp; dsimp only; omega
              · have hLk := lookup_map_shift_unique3C rhs.nodes r.net.nextId
                    (fun k' _ => match act.pairing with
                      | some true => none
                      | some false => do let p ← hA; let n ← hB; FrontCopyFanHistory.born p n k'
                      | none => if act.positive = Tag.dupPos then hA.map ResidualRequests.Descriptor.asFront
                                else if act.negative = Tag.dupNeg then hB.map ResidualRequests.Descriptor.asFront
                                else none) hRhsNodup hk
                have hLk' : (rhs.nodes.map fun x => (r.net.nextId + x.1,
                      match act.pairing with
                      | some true => none
                      | some false => do let p ← hA; let n ← hB; FrontCopyFanHistory.born p n x.1
                      | none => if act.positive = Tag.dupPos then hA.map ResidualRequests.Descriptor.asFront
                                else if act.negative = Tag.dupNeg then hB.map ResidualRequests.Descriptor.asFront
                                else none)).lookup (r.net.nextId + k) = _ := hLk
                refine (lookup_append_left3C _ htbl _ _ hLk').trans ?_
                congr 1
                have hge : ¬ (r.net.nextId + k < fr.before.nextId) := by change ¬ (r.net.nextId + k < r.net.nextId); omega
                have hsub : r.net.nextId + k - fr.before.nextId = k := by change r.net.nextId + k - r.net.nextId = k; omega
                change _ = FrontCopyFanHistory.advance _ fr (r.net.nextId + k)
                unfold FrontCopyFanHistory.advance
                rw [if_neg hge, hsub]
                change _ = match act.pairing with
                  | some true => none
                  | some false => do let p ← FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.i; let n ← FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.j; FrontCopyFanHistory.born p n k
                  | none => if act.positive = Tag.dupPos then (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.i).map ResidualRequests.Descriptor.asFront else if act.negative = Tag.dupNeg then (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past m.j).map ResidualRequests.Descriptor.asFront else none
                change hA = _ at hHA; change hB = _ at hHB
                rw [hHA, hHB]
            obtain ⟨fs, z, trRest, hAvRest, hNDRest, hPastZ, hTail⟩ := ih wfS hBase' hTbl' hHtbl' hOk
            refine ⟨fr :: fs, z, .cons ⟨hFireCmp, hFirePM⟩ trRest, ?_, ?_, ?_, hTail⟩
            · intro x hx; rcases List.mem_cons.mp hx with rfl | htl
              · exact hAv
              · exact hAvRest x htl
            · intro x hx; rcases List.mem_cons.mp hx with rfl | htl
              · exact hNoNDF
              · exact hNDRest x htl
            · rw [hPastZ]; simp [s, List.append_assoc]

/-! ### Single-Layer & Iterated Growing-`COMM` Aligned Wrapper Lifting Theorems -/

theorem aligned_lift_commWrapper {U t : Term} (hU : U.Closed) (ct : t.Closed)
    (hHU : HeaderFuelOk U = true) (hFT : ShiftsFuelOk t)
    {fuel steps comms anns d_stub : Nat}
    (hAudit : wrapperStubAlignedAudit U fuel steps comms anns d_stub = true)
    {fs : List Frame} {z : RefState}
    (tr : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs (refInit allLAPP t) z)
    (hNoND : ∀ fr ∈ fs, NoNfrcDup fr) :
    ∃ fs' z',
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs' (refInit allLAPP (.app U t)) z' ∧
      (∀ fr ∈ fs', NoNfrcDup fr) ∧
      fs'.length = steps + fs.length ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        comms + fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        anns + fs.countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net ∧
      ShiftsFuelOk (.app U t) := by
  let B := (appFnHeader U).next
  let r0 := refInit allLAPP (.app U idTerm)
  have wf0 : r0.net.WellFormed nativeSignature [.neg] := compileRoot_wellFormed allLAPP (.app U idTerm) ⟨hU, idTerm_closed⟩
  have hBase0 := base_of_steps3C (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U idTerm) ⟨hU, idTerm_closed⟩ (k := 0) .nil
  have hNd0 : (r0.net.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed wf0
  have hTbl0 : ∀ id tg, (id, tg) ∈ r0.net.nodes → (initRecordTable31G r0.net).lookup id = some (records31G r0 id tg) := by
    intro id tg hm; rw [initRecordTable31G_eq3C]
    exact lookup_map_unique3C r0.net.nodes (fun i t' => initRecord31G r0.net i t') hNd0 hm
  have hHtbl0 : ∀ id tg, (id, tg) ∈ r0.net.nodes →
      (initHistTable (SourceForkRequests.lookup allLAPP (.app U idTerm)) r0.net).lookup id =
        some (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r0.past id) := by
    intro id tg hm
    exact lookup_map_unique3C r0.net.nodes (fun i _ => (SourceForkRequests.lookup allLAPP (.app U idTerm) i).map ResidualRequests.Descriptor.initial) hNd0 hm
  obtain ⟨fsStub, rEnd, trStub, hAvoidStub, hNDStub, hPastStub, hdNeB, hLenStub, hCommsStub, hAnnsStub,
      hdLive, hOnlyTwo, hPinStub, hConnStub, hStubRec⟩ :=
    wrapperStubAlignedAuditAux_sound wf0 hBase0 hTbl0 hHtbl0 hAudit
  have hRevStub : rEnd.past.reverse = fsStub := by simpa [r0, refInit] using congrArg List.reverse hPastStub
  have hStubLen : fsStub.length = steps := by
    have h1 := congrArg List.length hRevStub; rw [List.length_reverse] at h1; exact h1.symm.trans hLenStub
  have hStubComms : fsStub.countP (fun f => f.action.pairing == some false) = comms := by
    rw [← hRevStub, List.countP_reverse]; exact hCommsStub
  have hStubAnns : fsStub.countP (fun f => f.action.pairing == some true) = anns := by
    rw [← hRevStub, List.countP_reverse]; exact hAnnsStub
  obtain ⟨hRootWire, tg1, hRootMem⟩ := root_wire_allLAPP_closed ct
  have sim0 := AlignedOpaqueArgSim.init hU ct hHU hFT (root_i := 1) (root_s := 0) (by omega) hRootMem hRootWire
  obtain ⟨gsPre, sMid, fMid, trPre, hActPre, simMid⟩ := sim0.trace ct (by omega) hRootMem trStub hAvoidStub hNDStub
  obtain ⟨φ, simShift⟩ := simMid.finish ct (by omega) hRootMem hRootWire hdNeB hdLive hOnlyTwo hPinStub hConnStub hStubRec
  obtain ⟨gsTail, z', fZ, trTail, hActTail, simZ⟩ := simShift.trace tr hNoND
  have hGraph : graphOf z'.net = graphOf z.net :=
    (IdentityOperandReduction.graph_of_forward fZ simZ.wfR simZ.wfS simZ.nodes simZ.wires).symm
  have hPreLen : gsPre.length = steps := by have := congrArg List.length hActPre; simp [hStubLen] at this; exact this
  have hTailLen : gsTail.length = fs.length := by have := congrArg List.length hActTail; simp at this; exact this
  have hPreCount : ∀ p : Action → Bool, gsPre.countP (fun f => p f.action) = fsStub.countP (fun f => p f.action) := by
    intro p; have h := congrArg (List.countP p) hActPre; simpa [List.countP_map] using h
  have hTailCount : ∀ p : Action → Bool, gsTail.countP (fun f => p f.action) = fs.countP (fun f => p f.action) := by
    intro p; have h := congrArg (List.countP p) hActTail; simpa [List.countP_map] using h
  have hNDAll : ∀ fr ∈ gsPre ++ gsTail, NoNfrcDup fr := by
    intro fr hfr
    rcases List.mem_append.mp hfr with hPre | hTail
    · have hActMem : fr.action ∈ fsStub.map Frame.action := hActPre ▸ List.mem_map_of_mem hPre
      obtain ⟨fr0, hfr0, hEq⟩ := List.mem_map.mp hActMem
      unfold NoNfrcDup; rw [← hEq]; exact hNDStub fr0 hfr0
    · have hActMem : fr.action ∈ fs.map Frame.action := hActTail ▸ List.mem_map_of_mem hTail
      obtain ⟨fr0, hfr0, hEq⟩ := List.mem_map.mp hActMem
      unfold NoNfrcDup; rw [← hEq]; exact hNoND fr0 hfr0
  have hShiftsApp := (initialVarShifts_app_invariance hU ct hHU hFT (appFnHeader_bounds U).2 (appFnHeader_bounds U).1).1
  refine ⟨gsPre ++ gsTail, z', trPre.append trTail, hNDAll, by simp [hPreLen, hTailLen], ?_, ?_, hGraph, hShiftsApp⟩
  · rw [List.countP_append, hPreCount (fun a => a.pairing == some false),
      hTailCount (fun a => a.pairing == some false), hStubComms]
  · rw [List.countP_append, hPreCount (fun a => a.pairing == some true),
      hTailCount (fun a => a.pairing == some true), hStubAnns]

theorem aligned_lift_iterWrap (n : Nat) {U t : Term} (hU : U.Closed) (ct : t.Closed)
    (hHU : HeaderFuelOk U = true) (hFT : ShiftsFuelOk t)
    {fuel steps comms anns d_stub : Nat}
    (hAudit : wrapperStubAlignedAudit U fuel steps comms anns d_stub = true)
    {fs : List Frame} {z : RefState}
    (tr : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs (refInit allLAPP t) z)
    (hNoND : ∀ fr ∈ fs, NoNfrcDup fr) :
    ∃ fs' z',
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs' (refInit allLAPP (iterWrap U n t)) z' ∧
      (∀ fr ∈ fs', NoNfrcDup fr) ∧
      fs'.length = steps * n + fs.length ∧
      fs'.countP (fun f => f.action.pairing == some false) =
        comms * n + fs.countP (fun f => f.action.pairing == some false) ∧
      fs'.countP (fun f => f.action.pairing == some true) =
        anns * n + fs.countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net ∧
      ShiftsFuelOk (iterWrap U n t) := by
  induction n with
  | zero => exact ⟨fs, z, tr, hNoND, by simp, by simp, by simp, rfl, hFT⟩
  | succ n ih =>
    obtain ⟨fs1, z1, tr1, hND1, hL1, hC1, hA1, hG1, hS1⟩ := ih
    obtain ⟨fs2, z2, tr2, hND2, hL2, hC2, hA2, hG2, hS2⟩ :=
      aligned_lift_commWrapper hU (iterWrap_closed hU ct n) hHU hS1 hAudit tr1 hND1
    refine ⟨fs2, z2, tr2, hND2, ?_, ?_, ?_, hG2.trans hG1, hS2⟩
    · rw [hL2, hL1, Nat.mul_succ]; omega
    · rw [hC2, hC1, Nat.mul_succ]; omega
    · rw [hA2, hA1, Nat.mul_succ]; omega

/-! ### Kernel Audit for `commId` Wrapper & Base `idTerm` Trace + Normalization -/

set_option maxRecDepth 2000 in
theorem wrapperStubAlignedAudit_commId :
    wrapperStubAlignedAudit commId 60 47 2 9 83 = true := by
  decide +kernel

private theorem idTerm_aligned_base :
    ∃ fs z,
      Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) fs (refInit allLAPP idTerm) z ∧
      (∀ fr ∈ fs, NoNfrcDup fr) ∧
      fs.length = 2 ∧
      fs.countP (fun f => f.action.pairing == some false) = 0 ∧
      fs.countP (fun f => f.action.pairing == some true) = 0 ∧
      NoActivePair nativeSignature z.net ∧
      NoPosFans z.net ∧
      ReadsRoot z.net idTerm := by
  have hAud : alignedHaltAudit allLAPP idTerm idTerm 10 2 0 0 = true := by decide +kernel
  have r0 := refInit allLAPP idTerm
  have wf0 := compileRoot_wellFormed allLAPP idTerm idTerm_closed
  have hBase0 := base_of_steps3C (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := idTerm) idTerm_closed (k := 0) .nil
  have hNd0 : ((refInit allLAPP idTerm).net.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed wf0
  -- Wait: use `Part2`'s `allObligationsClosed_of_audit` or direct 2-step construction!
  -- Actually direct 2-step construction is 10 lines AND proves `NoNfrcDup` immediately!
  let g0 := (refInit allLAPP idTerm).net
  have live1 : ActiveAt nativeSignature g0 1 0 .lam .nfrcNeg := by decide
  let rhs1 := (nativeRhs false .lam .nfrcNeg).getD default
  let f1 := frameOf FrontCopyFanHistory.compareRequests (refInit allLAPP idTerm) 1 0 .lam .nfrcNeg
  let r1 : RefState := ⟨contract nativeSignature g0 1 0 .lam .nfrcNeg rhs1, [f1]⟩
  have s1 : RefFire FrontCopyFanHistory.compareRequests (refInit allLAPP idTerm) f1 r1 :=
    RefFire.fire live1 (by cases FrontCopyFanHistory.compareRequests (refInit allLAPP idTerm) 1 0 <;> rfl)
  have live2 : ActiveAt nativeSignature r1.net 3 4 .nfrcPos .nfrcNeg := by decide
  let rhs2 := (nativeRhs false .nfrcPos .nfrcNeg).getD default
  let f2 := frameOf FrontCopyFanHistory.compareRequests r1 3 4 .nfrcPos .nfrcNeg
  let z : RefState := ⟨contract nativeSignature r1.net 3 4 .nfrcPos .nfrcNeg rhs2, [f2, f1]⟩
  have s2 : RefFire FrontCopyFanHistory.compareRequests r1 f2 z :=
    RefFire.fire live2 (by cases FrontCopyFanHistory.compareRequests r1 3 4 <;> rfl)
  have tr : Trace (AlignedStep FrontCopyFanHistory.compareRequests compPolMixOracle) [f1, f2] (refInit allLAPP idTerm) z :=
    .cons (Part3B.alignedStep_of_nonfan s1 rfl) (.cons (Part3B.alignedStep_of_nonfan s2 rfl) .nil)
  have hStop : NoActivePair nativeSignature z.net := by
    have hMoves : PortOrigin.First.moves z.net = [] := by decide
    intro i j a b hact
    have hm : ⟨i, j, a, b⟩ ∈ PortOrigin.First.moves z.net := (PortOrigin.First.mem_moves z.net _).mpr hact
    rw [hMoves] at hm; cases hm
  have hNP : NoPosFans z.net := noPosFans_of_noPosFansNet (by decide)
  have hRead : ReadsRoot z.net idTerm :=
    (Readback.graphRoot_spec (graphOf z.net) idTerm).mpr (by decide)
  refine ⟨[f1, f2], z, tr, ?_, rfl, rfl, rfl, hStop, hNP, hRead⟩
  intro fr hfr
  rcases List.mem_cons.mp hfr with rfl | h2
  · rintro ⟨h1, _⟩; cases h1
  · obtain rfl := List.mem_singleton.mp h2; rintro ⟨_, h2⟩; cases h2

private theorem reduces_app_left {f f' a : Term} (h : f.Reduces f') : (Term.app f a).Reduces (Term.app f' a) := by
  induction h with | refl _ => exact .refl _ | step e _ ih => exact .step (.fn e) ih

private theorem reduces_trans {a b c : Term} (h1 : a.Reduces b) (h2 : b.Reduces c) : a.Reduces c := by
  induction h1 with | refl _ => exact h2 | step e _ ih => exact .step e (ih h2)

theorem commId_reduces_id : commId.Reduces idTerm :=
  (Term.normalizeFor_sound (fuel := 60) (t := commId) (u := idTerm) (by decide)).1

theorem commIdChain_normalizes (n : Nat) : (commIdChain n).NormalFormOf idTerm := by
  refine ⟨?_, rfl⟩
  induction n with
  | zero => exact .refl idTerm
  | succ n ih =>
    have h1 : (Term.app commId (commIdChain n)).Reduces (.app idTerm (commIdChain n)) :=
      reduces_app_left commId_reduces_id
    have h2 : Term.Beta (.app idTerm (commIdChain n)) (commIdChain n) := by
      simpa [idTerm, Term.instantiate, Term.substitute] using Term.Beta.contract (.var 0) (commIdChain n)
    exact reduces_trans h1 (.step h2 ih)

/-- **PART 3C HEADLINE THEOREM**:
    Parametric `∀ n ≥ 2`, `commIdChain n → I` (`47 * n + 2` commits, `2 * n` growing bilateral COMMs,
    `9 * n` ANNs) — ALL-SCHEDULE `O1 + O2 + O3 + O4 + B2 + B3 (10/10) + B5-W2 (NearLinearRAM c=1)`! -/
theorem commIdChain_all_obligations_closed (n : Nat) (_hn : 2 ≤ n) :
    AllObligationsClosedFor allLAPP ⟨commIdChain n, commIdChain_closed n⟩ idTerm
      (47 * n + 2) (2 * n) (9 * n) ∧
    AllObligationsClosed allLAPP ⟨commIdChain n, commIdChain_closed n⟩ idTerm := by
  obtain ⟨fs0, z0, tr0, hND0, hLen0, hComm0, hAnn0, hStop0, hNP0, hRead0⟩ := idTerm_aligned_base
  obtain ⟨fs, z, tr, _, hLen, hComm, hAnn, hGraph, _⟩ :=
    aligned_lift_iterWrap n commId_closed idTerm_closed headerFuelOk_commId shiftsFuelOk_idTerm
      wrapperStubAlignedAudit_commId tr0 hND0
  have wf0 := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP idTerm idTerm_closed) (alignedTrace_left tr0)
  have wfZ := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP (commIdChain n) (commIdChain_closed n)) (alignedTrace_left tr)
  have hStopZ : NoActivePair nativeSignature z.net := noActivePair_of_graphOf_eq wf0 wfZ hGraph.symm hStop0
  have hNPZ : NoPosFans z.net := noPosFans_of_graphOf_eq hGraph.symm hNP0
  have hReadZ : ReadsRoot z.net idTerm :=
    (Readback.graphRoot_spec (graphOf z.net) idTerm).mpr (by rw [hGraph]; exact (Readback.graphRoot_spec (graphOf z0.net) idTerm).mp hRead0)
  have hClosedFor := allObligationsClosed_of_aligned_halt (A := allLAPP)
    (t := ⟨commIdChain n, commIdChain_closed n⟩) (v := idTerm) tr hStopZ hNPZ hReadZ (commIdChain_normalizes n)
  have hL : fs.length = 47 * n + 2 := by rw [hLen, hLen0]
  have hC : fs.countP (fun f => f.action.pairing == some false) = 2 * n := by rw [hComm, hComm0, Nat.add_zero]
  have hA : fs.countP (fun f => f.action.pairing == some true) = 9 * n := by rw [hAnn, hAnn0, Nat.add_zero]
  rw [hL, hC, hA] at hClosedFor
  exact ⟨hClosedFor, 47 * n + 2, 2 * n, 9 * n, hClosedFor⟩

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part3C

/-! ============================================================================
    PART 4 — FLAGSHIP UNIFIED ALL-OBLIGATION CLOSURE SUITE (`[机证]`)
    ============================================================================ -/

namespace S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract

open S8S10
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement
open S8S10.CompPolMixBridge.CanonicalAgreements
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part1
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part3B
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.ShiftsInv
open S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract.Part3C

/-- **FLAGSHIP TRACK 33J UNIFIED ALL-OBLIGATION CLOSURE SUITE
    (`unified_all_obligations_closure_suite`)**:
    Simultaneously certifies directly against live upstream `s8s10-bookkeeping` + `lamping`:
    1. Exact universal oracle equivalence `compPolMixOracle = polMixOracle31G`;
    2. Unconditional `10 / 10` upstream `S8S10.Refinement`, `B2 (4, 6, 21)`, and `B5-W2`
       `LogWidthRAM` + `NearLinearRAM (c = 1)` for every `arena : StackArena`;
    3. Concrete all-schedule 7-pillar closures on:
       - `selfId → I` (`8` commits, `0` COMMs, `1` ANN),
       - `C2 C2 → C4` (`47` commits, `2` bilateral COMMs, `6` ANNs),
       - `C2 C3 → C9` (`89` commits, `6` COMMs, `12` ANNs),
       - `C3 C2 → C8` (`114` commits, `6` COMMs, `18` ANNs);
    4. Parametric infinite all-schedule 7-pillar closures on:
       - `∀ n ≥ 2`, `churchId n → I` (`4n + 2` commits, `0` COMMs, `n - 1` ANNs),
       - `∀ n ≥ 2`, `commIdChain n → I` (`47n + 2` commits, `2n` growing COMMs, `9n` ANNs). -/
theorem unified_all_obligations_closure_suite :
    (compPolMixOracle = polMixOracle31G) ∧
    (∀ (arena : StackArena),
      Nonempty (S8S10.Refinement (arenaOracle arena) (candW2CompPolMix arena) readsDecorated bareReferenceObservation) ∧
      CostBound (arenaOracle arena) (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) ∧
      LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
      NearLinearRAM (arenaOracle arena) (candW2CompPolMix arena) candW2CompPolMixCostModel) ∧
    AllObligationsClosedFor allLAPP ⟨selfIdTerm, selfIdTerm_closed⟩ (Term.lam (.var 0)) 8 0 1 ∧
    AllObligationsClosedFor allLAPP ⟨c22Term, c22Term_closed⟩ (TwoCommReadbackExample.numeral 4) 47 2 6 ∧
    AllObligationsClosedFor allLAPP ⟨c23Term, c23Term_closed⟩ (TwoCommReadbackExample.numeral 9) 89 6 12 ∧
    AllObligationsClosedFor allLAPP ⟨c32Term, c32Term_closed⟩ (TwoCommReadbackExample.numeral 8) 114 6 18 ∧
    (∀ n, 2 ≤ n →
      AllObligationsClosedFor allLAPP ⟨churchId n, churchId_closed n⟩ (Term.lam (.var 0)) (4 * n + 2) 0 (n - 1)) ∧
    (∀ n, 2 ≤ n →
      AllObligationsClosedFor allLAPP ⟨commIdChain n, commIdChain_closed n⟩ (Term.lam (.var 0)) (47 * n + 2) (2 * n) (9 * n)) := by
  refine ⟨compPolMix_eq_polMix_oracle, fun arena => ?_,
    selfId_all_obligations_closed.1,
    c22_all_obligations_closed.1,
    c23_all_obligations_closed.1,
    c32_all_obligations_closed.1,
    fun n hn => (churchId_all_obligations_closed n hn).1,
    fun n hn => (commIdChain_all_obligations_closed n hn).1⟩
  have hRef := candW2CompPolMix_full_refinement_10_of_10 arena
  have ⟨hCost, _, hLog, hNL⟩ := candW2CompPolMix_unconditional_b2_b5_refinement arena
  exact ⟨⟨hRef⟩, hCost, hLog, hNL⟩

end S8S10.PortOrigin.UpstreamO1O2O3UnifiedContract
