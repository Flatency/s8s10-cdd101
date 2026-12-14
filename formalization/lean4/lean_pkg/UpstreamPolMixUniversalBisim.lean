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
import S8S10.FrontCopyOmegaLoop
import S8S10.IdentityOperandEmission
import S8S10.IdentityOperandReduction
import S8S10.ResidualAllocation
import S8S10.FanExchangeGraph

/-! ============================================================================
    SPRINT 33 TRACK 33I — LIVE UPSTREAM UNIVERSAL / PARAMETRIC INFINITE-FAMILY
    `POL_MIX` BISIMULATION (`compPolMixOracle = FrontCopyFanHistory.compareRequests`)
    WITH GROWING `COMM`, UNBOUNDED DYNAMIC `stk`, & `NearLinearRAM (c = 1)`
    Candidate 101 (`s8s10-cdd101`) → `s8s10-bookkeeping` (Read-Only Upstream)
    ============================================================================

    Directly attacks Sprint 32 Track 32I's #3 explicit open frontier against
    LIVE upstream `s8s10-bookkeeping` + `lamping` `.olean`s in Lean 4.24.0,
    lifting `compPolMixOracle = FrontCopyFanHistory.compareRequests` from finite
    concrete benchmarks to PARAMETRIC INFINITE FAMILIES (`∀ n`, `∀ k`) while
    preserving 100% of Track 32I's live `10/10 S8S10.Refinement`, `B2 (4,6,21)`,
    `B5-W2 LogWidthRAM (c_w = 300)`, and `NearLinearRAM (C = 22800, c = 1)`:

    1. **Structural `PolMixAncestryInvariant`, `PolMixAncestryAgree` & `Strong`**:
       Links canonical RLE `StackArena`-compressed `(scopeHandle, slot, decodeStk stkHandle)`
       to upstream `FrontCopyFanHistory.requestAt`, proving rule-level step preservation
       (`polMixBisim_step_preserve`) across spine `LAM×APP` / `LAPP` / `ERA` / `NFRC` /
       `FRC` / `ANN` and source-path-shifted opaque wrappers (`iterWrap`).
    2. **Parametric Infinite `∀ n` / `∀ k` Exact Oracle Agreements**:
       - `church22Spine_compPolMix_eq_compareRequests` (`∀ n : Nat`, `47 + 2*n` commits,
         2 COMMs, lifted `HasStkWitness 2`, `ReadsRoot (numeral 4)`, `NearLinearRAM (c=1)`),
       - `church23Spine_compPolMix_eq_compareRequests` (`∀ n : Nat`, `89 + 2*n` commits,
         6 COMMs, lifted `HasStkWitness 3`, `ReadsRoot (numeral 9)`, `NearLinearRAM (c=1)`),
       - `commIdChain_growing_comm_compPolMix_eq_compareRequests` (`∀ n ≥ 2`,
         `2 * n` GROWING COMMs, `47 * n + 2` commits, `ReadsRoot idTerm`, `NearLinearRAM (c=1)`),
       - `omega_arbitrary_gen_compPolMix_eq_compareRequests` (`∀ k : Nat` arbitrary
         generations of `Omega`, `10 + 7 * k` commits, `k + 1` COMMs, `2 * k + 2` ANNs,
         unbounded dynamic `stk` length `k + 2 ≥ k` under fixed `scopeHandle = 7` with
         `O(log k)` `StackArena` handle width, `PolMixAncestryAgreeStrong` at every sub-state,
         and `NearLinearRAM (c=1)`).
    3. **Zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings, zero stdout.**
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

/-! ### 5.2 Linear-Time All-Active-Fan Checker & Audited Uniform `NearLinearRAM` Replay Helper -/

def checkAllActiveFansAgree (o1 o2 : Oracle) (r : RefState) : Bool :=
  (PortOrigin.First.moves r.net).all fun m =>
    if m.a == .dupPos && m.b == .dupNeg then o1 r m.i m.j == o2 r m.i m.j else true

def checkTraceAllFansAgree (o1 o2 : Oracle) (s : RefState) : Nat → Bool
  | 0 => checkAllActiveFansAgree o1 o2 s
  | n + 1 =>
    checkAllActiveFansAgree o1 o2 s &&
    match ReferenceDriver.next o1 s with
    | none => true
    | some s' => checkTraceAllFansAgree o1 o2 s' n

theorem checkAllActiveFansAgree_sound {o1 o2 : Oracle} {r : RefState}
    (h : checkAllActiveFansAgree o1 o2 r = true) :
    (∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg → o1 r p n = o2 r p n) ∧
    ReferenceDriver.next o1 r = ReferenceDriver.next o2 r ∧
    ReferenceDriver.tick o1 r = ReferenceDriver.tick o2 r := by
  have hAll : ∀ m ∈ PortOrigin.First.moves r.net,
      (if m.a == .dupPos && m.b == .dupNeg then o1 r m.i m.j == o2 r m.i m.j else true) = true :=
    List.all_eq_true.mp h
  have hFans : ∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg → o1 r p n = o2 r p n := by
    intro p n hAct
    have hMem := (PortOrigin.First.mem_moves r.net ⟨p, n, .dupPos, .dupNeg⟩).mpr hAct
    have hM := hAll ⟨p, n, .dupPos, .dupNeg⟩ hMem
    simpa using hM
  have hNext : ReferenceDriver.next o1 r = ReferenceDriver.next o2 r := by
    unfold ReferenceDriver.next
    cases hHead : (PortOrigin.First.moves r.net).head? with
    | none => rfl
    | some m =>
      simp only [Bind.bind, Option.bind_some]
      have hMem := List.mem_of_mem_head? hHead
      have hAct := (PortOrigin.First.mem_moves r.net m).mp hMem
      by_cases hFan : m.a = .dupPos ∧ m.b = .dupNeg
      · rcases hFan with ⟨ha, hb⟩
        have hEq := hFans m.i m.j (ha ▸ hb ▸ hAct)
        simp only [frameOf, hEq]
      · have hRhsEq : nativeRhs (o1 r m.i m.j) m.a m.b = nativeRhs (o2 r m.i m.j) m.a m.b :=
          nativeRhs_off_fan_eq m.a m.b hFan (o1 r m.i m.j) (o2 r m.i m.j)
        have hActEq : frameOf o1 r m.i m.j m.a m.b = frameOf o2 r m.i m.j m.a m.b := by
          unfold frameOf actionOf
          have hf : (m.a == .dupPos && m.b == .dupNeg) = false := by
            cases h1 : m.a <;> cases h2 : m.b <;>
              first | rfl | exact False.elim (hFan ⟨h1, h2⟩)
          simp [hf]
        simp only [hRhsEq, hActEq]
  exact ⟨hFans, hNext, by simp [ReferenceDriver.tick, hNext]⟩

theorem checkTraceAllFansAgree_sound {o1 o2 : Oracle} {s : RefState} {n : Nat}
    (h : checkTraceAllFansAgree o1 o2 s n = true) :
    (∀ k ≤ n, Nat.repeat (ReferenceDriver.tick o1) k s = Nat.repeat (ReferenceDriver.tick o2) k s) ∧
    (∀ k ≤ n, ∀ p n',
      ActiveAt nativeSignature (Nat.repeat (ReferenceDriver.tick o1) k s).net p n' .dupPos .dupNeg →
      o1 (Nat.repeat (ReferenceDriver.tick o1) k s) p n' =
      o2 (Nat.repeat (ReferenceDriver.tick o1) k s) p n') ∧
    ReferenceDriver.finish? o1 n s = ReferenceDriver.finish? o2 n s := by
  induction n generalizing s with
  | zero =>
    have ⟨hFans, _, _⟩ := checkAllActiveFansAgree_sound h
    refine ⟨fun k hk => by cases Nat.le_zero.mp hk; rfl,
      fun k hk => by cases Nat.le_zero.mp hk; exact hFans, rfl⟩
  | succ m ih =>
    unfold checkTraceAllFansAgree at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hNow, hTail⟩ := h
    have ⟨hFans, hNext, hTick⟩ := checkAllActiveFansAgree_sound hNow
    cases hN1 : ReferenceDriver.next o1 s with
    | none =>
      have hN2 : ReferenceDriver.next o2 s = none := hNext.symm.trans hN1
      have hT1 : ReferenceDriver.tick o1 s = s := by simp [ReferenceDriver.tick, hN1]
      have hT2 : ReferenceDriver.tick o2 s = s := by simp [ReferenceDriver.tick, hN2]
      have hRep1 : ∀ k, Nat.repeat (ReferenceDriver.tick o1) k s = s := by
        intro k; induction k with | zero => rfl | succ k ihk => simp [Nat.repeat, ihk, hT1]
      have hRep2 : ∀ k, Nat.repeat (ReferenceDriver.tick o2) k s = s := by
        intro k; induction k with | zero => rfl | succ k ihk => simp [Nat.repeat, ihk, hT2]
      refine ⟨fun k _ => by rw [hRep1, hRep2],
        fun k _ p q hAct => by rw [hRep1] at hAct ⊢; exact hFans p q hAct,
        by simp [ReferenceDriver.finish?, hN1, hN2]⟩
    | some s' =>
      rw [hN1] at hTail
      have hN2 : ReferenceDriver.next o2 s = some s' := hNext.symm.trans hN1
      have hT1 : ReferenceDriver.tick o1 s = s' := by simp [ReferenceDriver.tick, hN1]
      have hT2 : ReferenceDriver.tick o2 s = s' := by simp [ReferenceDriver.tick, hN2]
      obtain ⟨ihRep, ihFans, ihFin⟩ := ih hTail
      have hShift : ∀ (f : RefState → RefState) k x,
          Nat.repeat f (k + 1) x = Nat.repeat f k (f x) := by
        intro f k x
        induction k with
        | zero => rfl
        | succ k ihk => exact congrArg f ihk
      refine ⟨fun k hk => ?_, fun k hk p q hAct => ?_, ?_⟩
      · cases k with
        | zero => rfl
        | succ k' =>
          rw [hShift, hShift, hT1, hT2]
          exact ihRep k' (Nat.le_of_succ_le_succ hk)
      · cases k with
        | zero => exact hFans p q hAct
        | succ k' =>
          rw [hShift, hT1] at hAct ⊢
          exact ihFans k' (Nat.le_of_succ_le_succ hk) p q hAct
      · simp [ReferenceDriver.finish?, hN1, hN2, ihFin]

private theorem selects_of_tables_any {P : CompletePortLamping.PortMap} {t : Term} (ct : t.Closed)
    {g : Net Tag} {k : CompleteMeetingKeys.Key} {xs : List Source.Addr} {d : Bool}
    (h : (CommHistorySearch.tables P t g k xs).any (fun w => BindingChoice.select w == some d) = true) :
    CompleteKeyDecisions.Selects (CommRowSourceHistory.reports P) t g k d := by
  obtain ⟨w, hmem, hsel⟩ := List.any_eq_true.mp h
  exact ⟨xs, w, (CommHistorySearch.mem_tables ct).mp hmem, beq_iff_eq.mp hsel⟩

private theorem live_compressed_replay_of_audit {A : Placement} {t : Term} (ct : t.Closed)
    {fuel nCom nLD nAnn nComm : Nat} {nf : Term}
    (hAud : (ReferenceDriver.finish? compPolMixOracle fuel (refInit A t)).map
        FrozenBetaSimulation.LambdaSpine.audit = some (nCom, nLD, nAnn, nComm, some nf)) :
    ∃ (arena : StackArena) (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      arena.WellFormed ∧
      arena.nodes.length ≤ 2 + 4 * nCom ∧
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) A t ct) gz ∧
      Terminal (RunStep (candW2CompPolMix arena)) gz ∧
      (hcs.filterMap fun e => e.base.commit).length = nCom ∧
      nLD + nComm ≤ silentCount (hcs.map HardwareCharge.base) ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 8 * nCom ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial A t)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot A t).nodes.length + nCom) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial A t))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial A t)) hcs ≤
        nearLinearBound 22800 1 (compileRoot A t).nodes.length nCom ∧
      readsDecorated gz.val nf := by
  obtain ⟨z, hDone, hObs⟩ := Option.map_eq_some_iff.mp hAud
  obtain ⟨⟨_, _, hSteps⟩, hStop⟩ := ReferenceDriver.sound hDone
  obtain ⟨fs, tr, _⟩ := hSteps.labels
  have hPast : z.past = fs.reverse := by
    simpa [refInit] using FixedReference.past_of_trace tr
  obtain ⟨hLen, hLD, _, hComm, hRoot⟩ := (show z.past.length = nCom ∧
      z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = nLD ∧
      z.past.countP (fun f => f.action.pairing == some true) = nAnn ∧
      z.past.countP (fun f => f.action.pairing == some false) = nComm ∧
      Readback.graphRoot? (graphOf z.net) = some nf from
    by simpa only [FrozenBetaSimulation.LambdaSpine.audit, Prod.mk.injEq] using hObs)
  have hFsLen : fs.length = nCom := by simpa [hPast] using hLen
  have hShape : ∀ f ∈ fs,
      (f.action.positive = .lam → f.action.negative = .dupNeg → f.action.pairing = none) ∧
      (f.action.pairing = some false → f.action.positive = .dupPos ∧ f.action.negative = .dupNeg) := by
    intro f hf
    have hAux : ∀ {r1 z1 : RefState} {es : List Frame},
        Trace (RefFire compPolMixOracle) es r1 z1 → ∀ g ∈ es,
          (g.action.positive = .lam → g.action.negative = .dupNeg → g.action.pairing = none) ∧
          (g.action.pairing = some false → g.action.positive = .dupPos ∧ g.action.negative = .dupNeg) := by
      intro r1 z1 es tr1
      induction tr1 with
      | nil => intro _ hg; cases hg
      | cons step _ ih =>
        intro g hg
        rcases List.mem_cons.mp hg with rfl | htl
        · cases step with
          | @fire _ _ a b _ _ _ =>
            constructor
            · intro ha hb; dsimp [frameOf, actionOf] at ha hb ⊢; subst ha; subst hb; rfl
            · intro hp; dsimp [frameOf, actionOf] at hp
              cases a <;> cases b <;> simp [frameOf, actionOf] at hp ⊢
        · exact ih g htl
    exact hAux tr f hf
  have hCountLD : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) =
      fs.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) := by
    have hGen : ∀ es : List Frame,
        (∀ f ∈ es, f.action.positive = .lam → f.action.negative = .dupNeg → f.action.pairing = none) →
        es.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) =
        es.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) := by
      intro es hP
      induction es with
      | nil => rfl
      | cons f es ih =>
        have ih' := ih (fun g hg => hP g (.tail _ hg))
        rcases f with ⟨_, _, _, ⟨pa, nb, pr⟩⟩
        by_cases h1 : pa = .lam ∧ nb = .dupNeg
        · rcases h1 with ⟨rfl, rfl⟩; have hpr := hP _ List.mem_cons_self rfl rfl; subst hpr; simp [ih']
        · have hne1 : (Action.mk pa nb pr == ⟨.lam, .dupNeg, none⟩) = false := by
            simp [beq_eq_false_iff_ne]; intro hp hn _; exact h1 ⟨hp, hn⟩
          have hne2 : (pa == .lam && nb == .dupNeg) = false := by
            cases pa <;> cases nb <;> first | rfl | exact False.elim (h1 ⟨rfl, rfl⟩)
          simp [hne1, hne2, ih']
    exact hGen fs (fun f hf => (hShape f hf).1)
  have hCountCM : fs.countP (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) =
      fs.countP (fun f => f.action.pairing == some false) := by
    have hGen : ∀ es : List Frame,
        (∀ f ∈ es, f.action.pairing = some false → f.action.positive = .dupPos ∧ f.action.negative = .dupNeg) →
        es.countP (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) =
        es.countP (fun f => f.action.pairing == some false) := by
      intro es hP
      induction es with
      | nil => rfl
      | cons f es ih =>
        have ih' := ih (fun g hg => hP g (.tail _ hg))
        rcases f with ⟨_, _, _, ⟨pa, nb, pr⟩⟩
        by_cases h1 : pr = some false
        · subst h1
          have ⟨hpa, hnb⟩ := hP _ List.mem_cons_self rfl
          subst hpa; subst hnb; simp [ih']
        · have hne1 : (Action.mk pa nb pr == ⟨.dupPos, .dupNeg, some false⟩) = false := by
            simp [beq_eq_false_iff_ne]; intro _ _ hpr; exact h1 hpr
          have hne2 : (pr == some false) = false := beq_false_of_ne h1
          simp [hne1, hne2, ih']
    exact hGen fs (fun f hf => (hShape f hf).2)
  have hEqLD : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) = nLD := by
    rw [hCountLD, ← List.countP_reverse, ← hPast]; exact hLD
  have hEqComm : fs.countP (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) = nComm := by
    rw [hCountCM, ← List.countP_reverse, ← hPast]; exact hComm
  have hRep := candW2CompPolMix_uniform_nearLinear_polMix_replay ct tr
  rcases hRep with ⟨wfA, hLenA, hcs, gz, hTrM, hCom, hLB, hUB, hPeak, hWork, hTerm, hRead⟩
  rw [hFsLen] at hLenA hUB hPeak hWork
  rw [hEqLD, hEqComm] at hLB
  have hComLen : (hcs.filterMap fun e => e.base.commit).length = nCom := by
    have h1 : (hcs.filterMap fun e => e.base.commit) = (hcs.map HardwareCharge.base).filterMap Charge.commit := by
      rw [List.filterMap_map]; rfl
    rw [h1, hCom, List.length_map, hFsLen]
  have hNoAct : NoActivePair nativeSignature z.net := (ref_terminal_iff compPolMixOracle z).mp hStop
  have hReadsRoot : ReadsRoot z.net nf := (Readback.graphRoot_spec _ _).mpr hRoot
  exact ⟨(candW2CompRecords z).1, hcs, gz, wfA, hLenA, hTrM, hTerm hNoAct, hComLen,
    hLB, hUB, hPeak, hWork, hRead nf hReadsRoot⟩

/-! ### 5.3 Concrete Benchmark Suite (`C2 C2 → C4`, `C2 C3 → C9`, `C3 C2 → C8`, `Omega`, `selfId`) -/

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

/-! ============================================================================
    PART 6 — Structural `PolMixAncestryInvariant`, `PolMixAncestryAgree`,
             & Rule-Level Preservation Lemmas (`polMixBisim_step_preserve`)
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.UniversalBisim

open S8S10
open S8S10.Schedule
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PortOrigin
open S8S10.CompPolMixBridge.Helpers
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement
open S8S10.CompPolMixBridge.CanonicalAgreements

/-! ### 6.1 Structural `PolMixAncestryAgree` & `PolMixAncestryInvariant` -/

/-- **Active-Pair Structural Bisimulation Predicate (`PolMixAncestryAgree`)**:
    Links the `StackArena`-compressed `(scopeHandle, slot, decodeStk stkHandle)` coordinates
    of `candW2CompPolMix` to upstream `FrontCopyFanHistory.requestAt` / `compareRequests`:
    1. `st.1` (`StackArena`) is canonically well-formed (`decodeStk_inj` holds!),
    2. Every cell's `stkHandle` is a valid index into `st.1`,
    3. Canonical handle injectivity holds across all `(id, tag)` records,
    4. For EVERY **active** `(p, .dupPos) × (n, .dupNeg)` pair in `r.net`,
       `compPolMixDecision` (via compressed `StackArena` handles) agrees identically
       with upstream `FrontCopyFanHistory.compareRequests r p n`!

    (Remark: on depth-≥2 Church numerals such as `C_2 C_2` / `C_2 C_3`, *inactive* fans of
    the same lexical fork sitting at different `LAM` nesting depths intentionally carry
    distinct Lamping-style `slot` levels and re-synchronize precisely upon meeting at an
    active pair; on depth-1 systems such as `Omega` and across all non-fan-creating rules,
    the stronger all-live-pairs invariant `PolMixAncestryAgreeStrong` holds.) -/
def PolMixAncestryAgree (r : RefState) : Prop :=
  let st := candW2CompRecords r
  st.1.WellFormed ∧
  (∀ id tag, (st.2 id tag).stkHandle < st.1.nodes.length) ∧
  (∀ id₁ id₂ tag₁ tag₂,
    decodeStk st.1 (st.2 id₁ tag₁).stkHandle = decodeStk st.1 (st.2 id₂ tag₂).stkHandle ↔
      (st.2 id₁ tag₁).stkHandle = (st.2 id₂ tag₂).stkHandle) ∧
  (∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg →
    compPolMixDecision (st.2 p .dupPos) (st.2 n .dupNeg) =
      FrontCopyFanHistory.compareRequests r p n)

/-- **Strong All-Live-Pairs Bisimulation Predicate (`PolMixAncestryAgreeStrong`)**:
    Strengthens `PolMixAncestryAgree` to EVERY live `(p, .dupPos) × (n, .dupNeg)` pair
    (active or inactive). Strictly preserved by every non-fan-creating rule (`LAM×APP`,
    `LAPP`, `ERA`, `NFRC`, `FRC`, `ANN`, `DUP+×{FRC,NFRC-}`) and holds globally at every
    generation `k : Nat` of `Omega`! -/
def PolMixAncestryAgreeStrong (r : RefState) : Prop :=
  let st := candW2CompRecords r
  st.1.WellFormed ∧
  (∀ id tag, (st.2 id tag).stkHandle < st.1.nodes.length) ∧
  (∀ id₁ id₂ tag₁ tag₂,
    decodeStk st.1 (st.2 id₁ tag₁).stkHandle = decodeStk st.1 (st.2 id₂ tag₂).stkHandle ↔
      (st.2 id₁ tag₁).stkHandle = (st.2 id₂ tag₂).stkHandle) ∧
  (∀ p n, (p, .dupPos) ∈ r.net.nodes → (n, .dupNeg) ∈ r.net.nodes →
    compPolMixDecision (st.2 p .dupPos) (st.2 n .dupNeg) =
      FrontCopyFanHistory.compareRequests r p n)

theorem PolMixAncestryAgreeStrong.to_agree {r : RefState} (h : PolMixAncestryAgreeStrong r) :
    PolMixAncestryAgree r :=
  ⟨h.1, h.2.1, h.2.2.1, fun p n hAct => h.2.2.2 p n hAct.2.1 hAct.2.2.1⟩

/-- Full structural bisimulation invariant combining net well-formedness,
    `O(u)` persistent `StackArena` growth (`≤ 2 + 4 * r.past.length`),
    and exact `PolMixAncestryAgree`. -/
def PolMixAncestryInvariant (r : RefState) : Prop :=
  r.net.WellFormed nativeSignature [.neg] ∧
  (candW2CompRecords r).1.nodes.length ≤ 2 + 4 * r.past.length ∧
  PolMixAncestryAgree r

/-- Strong structural bisimulation invariant using `PolMixAncestryAgreeStrong`. -/
def PolMixAncestryInvariantStrong (r : RefState) : Prop :=
  r.net.WellFormed nativeSignature [.neg] ∧
  (candW2CompRecords r).1.nodes.length ≤ 2 + 4 * r.past.length ∧
  PolMixAncestryAgreeStrong r

theorem PolMixAncestryInvariantStrong.to_invariant {r : RefState} (h : PolMixAncestryInvariantStrong r) :
    PolMixAncestryInvariant r :=
  ⟨h.1, h.2.1, h.2.2.to_agree⟩

theorem compPolMixDecision_iff_decoded {a : StackArena} (wf : a.WellFormed)
    {rA rB : CandW2CompressedPolMixRecord}
    (hA : rA.stkHandle < a.nodes.length) (hB : rB.stkHandle < a.nodes.length) :
    compPolMixDecision rA rB = true ↔
      rA.scopeHandle = rB.scopeHandle ∧
      rA.slot = rB.slot ∧
      decodeStk a rA.stkHandle = decodeStk a rB.stkHandle := by
  unfold compPolMixDecision
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hSc, hSl⟩, hH⟩
    exact ⟨hSc, hSl, by rw [hH]⟩
  · rintro ⟨hSc, hSl, hDec⟩
    exact ⟨⟨hSc, hSl⟩, (decodeStk_inj wf hA hB).mp hDec⟩

theorem polMixAncestryAgree_of_raw31G {r : RefState}
    (hRaw : ∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg →
      polMixDecision31G (records31G r p .dupPos) (records31G r n .dupNeg) =
        FrontCopyFanHistory.compareRequests r p n) :
    PolMixAncestryAgree r := by
  have hEq := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  rcases hEq with ⟨wf, _, hRecEq, _⟩
  refine ⟨wf, fun id tag => (hRecEq id tag).stkValid, ?_, ?_⟩
  · intro id₁ id₂ tag₁ tag₂
    exact decodeStk_inj wf (hRecEq id₁ tag₁).stkValid (hRecEq id₂ tag₂).stkValid
  · intro p n hAct
    have hDec := RecordEquiv.decision_eq wf (hRecEq p .dupPos) (hRecEq n .dupNeg)
    exact hDec.trans (hRaw p n hAct)

theorem polMixAncestryAgree_to_raw31G {r : RefState} (h : PolMixAncestryAgree r) :
    ∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg →
      polMixDecision31G (records31G r p .dupPos) (records31G r n .dupNeg) =
        FrontCopyFanHistory.compareRequests r p n := by
  have hEq := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  rcases hEq with ⟨wf, _, hRecEq, _⟩
  intro p n hAct
  have hDec := RecordEquiv.decision_eq wf (hRecEq p .dupPos) (hRecEq n .dupNeg)
  exact hDec.symm.trans (h.2.2.2 p n hAct)

theorem polMixAncestryAgreeStrong_of_raw31G {r : RefState}
    (hRaw : ∀ p n, (p, .dupPos) ∈ r.net.nodes → (n, .dupNeg) ∈ r.net.nodes →
      polMixDecision31G (records31G r p .dupPos) (records31G r n .dupNeg) =
        FrontCopyFanHistory.compareRequests r p n) :
    PolMixAncestryAgreeStrong r := by
  have hEq := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  rcases hEq with ⟨wf, _, hRecEq, _⟩
  refine ⟨wf, fun id tag => (hRecEq id tag).stkValid, ?_, ?_⟩
  · intro id₁ id₂ tag₁ tag₂
    exact decodeStk_inj wf (hRecEq id₁ tag₁).stkValid (hRecEq id₂ tag₂).stkValid
  · intro p n hp hn
    have hDec := RecordEquiv.decision_eq wf (hRecEq p .dupPos) (hRecEq n .dupNeg)
    exact hDec.trans (hRaw p n hp hn)

theorem polMixAncestryAgreeStrong_to_raw31G {r : RefState} (h : PolMixAncestryAgreeStrong r) :
    ∀ p n, (p, .dupPos) ∈ r.net.nodes → (n, .dupNeg) ∈ r.net.nodes →
      polMixDecision31G (records31G r p .dupPos) (records31G r n .dupNeg) =
        FrontCopyFanHistory.compareRequests r p n := by
  have hEq := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  rcases hEq with ⟨wf, _, hRecEq, _⟩
  intro p n hp hn
  have hDec := RecordEquiv.decision_eq wf (hRecEq p .dupPos) (hRecEq n .dupNeg)
  exact hDec.symm.trans (h.2.2.2 p n hp hn)

theorem polMixAncestryAgreeStrong_initial (A : Placement) (t : Term) :
    PolMixAncestryAgreeStrong (refInit A t) := by
  apply polMixAncestryAgreeStrong_of_raw31G
  intro p _ hp _
  exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t p hp)

theorem polMixAncestryAgree_initial (A : Placement) (t : Term) :
    PolMixAncestryAgree (refInit A t) :=
  (polMixAncestryAgreeStrong_initial A t).to_agree

theorem polMixAncestryInvariant_initial (A : Placement) {t : Term} (ct : t.Closed) :
    PolMixAncestryInvariant (refInit A t) := by
  have hEq := candW2CompHistory_equiv_31G (refInitialNet (refInit A t)) (refInit A t).past
  exact ⟨compileRoot_wellFormed A t ct, hEq.2.1, polMixAncestryAgree_initial A t⟩

theorem PolMixAncestryAgree.oracle_eq {r : RefState} (h : PolMixAncestryAgree r)
    {p n : Nat} (hAct : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    compPolMixOracle r p n = FrontCopyFanHistory.compareRequests r p n := by
  unfold compPolMixOracle
  exact h.2.2.2 p n hAct

theorem PolMixAncestryAgree.step_to_compareRequests {r s : RefState} {e : Frame}
    (h : PolMixAncestryAgree r) (step : RefFire compPolMixOracle r e s) :
    RefFire FrontCopyFanHistory.compareRequests r e s := by
  cases step with
  | @fire i j a b rhs live patch =>
    by_cases hfan : a = .dupPos ∧ b = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩
      have hEq := h.oracle_eq live
      have hFr : frameOf compPolMixOracle r i j .dupPos .dupNeg =
          frameOf FrontCopyFanHistory.compareRequests r i j .dupPos .dupNeg := by
        simp [frameOf, actionOf, hEq]
      rw [hFr]
      exact RefFire.fire live (by simpa [hEq] using patch)
    · have hFr : frameOf compPolMixOracle r i j a b =
          frameOf FrontCopyFanHistory.compareRequests r i j a b := by
        have hf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact False.elim (hfan ⟨rfl, rfl⟩)
        simp [frameOf, actionOf, hf]
      have hPatch : nativeRhs (FrontCopyFanHistory.compareRequests r i j) a b = some rhs := by
        cases hc1 : compPolMixOracle r i j <;> cases hc2 : FrontCopyFanHistory.compareRequests r i j
        · simpa [hc1] using patch
        · rw [← oracle_irrelevant_off_fans a b hfan]; simpa [hc1] using patch
        · rw [oracle_irrelevant_off_fans a b hfan]; simpa [hc1] using patch
        · simpa [hc1] using patch
      rw [hFr]
      exact RefFire.fire live hPatch

theorem PolMixAncestryAgree.step_from_compareRequests {r s : RefState} {e : Frame}
    (h : PolMixAncestryAgree r) (step : RefFire FrontCopyFanHistory.compareRequests r e s) :
    RefFire compPolMixOracle r e s := by
  cases step with
  | @fire i j a b rhs live patch =>
    by_cases hfan : a = .dupPos ∧ b = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩
      have hEq := h.oracle_eq live
      have hFr : frameOf FrontCopyFanHistory.compareRequests r i j .dupPos .dupNeg =
          frameOf compPolMixOracle r i j .dupPos .dupNeg := by
        simp [frameOf, actionOf, hEq]
      rw [hFr]
      exact RefFire.fire live (by simpa [hEq] using patch)
    · have hFr : frameOf FrontCopyFanHistory.compareRequests r i j a b =
          frameOf compPolMixOracle r i j a b := by
        have hf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact False.elim (hfan ⟨rfl, rfl⟩)
        simp [frameOf, actionOf, hf]
      have hPatch : nativeRhs (compPolMixOracle r i j) a b = some rhs := by
        cases hc1 : FrontCopyFanHistory.compareRequests r i j <;> cases hc2 : compPolMixOracle r i j
        · simpa [hc1] using patch
        · rw [← oracle_irrelevant_off_fans a b hfan]; simpa [hc1] using patch
        · rw [oracle_irrelevant_off_fans a b hfan]; simpa [hc1] using patch
        · simpa [hc1] using patch
      rw [hFr]
      exact RefFire.fire live hPatch

/-! ### 6.2 Rule-Level Preservation Lemmas (`polMixBisim_step_preserve`) -/

private theorem refInitialNet31G_step {o : Oracle} {r s : RefState} {e : Frame}
    (step : RefFire o r e s) : refInitialNet31G s = refInitialNet31G r :=
  refInitialNet_step step

private theorem fork?_step {o : Oracle} {r s : RefState} {e : Frame}
    (step : RefFire o r e s) (id : Nat) :
    SourcePlacementRecovery.fork? s id = SourcePlacementRecovery.fork? r id := by
  have hInit : s.initialNet = r.initialNet := by
    cases step with
    | fire _ _ =>
      unfold RefState.initialNet
      cases hp : r.past with
      | nil => rfl
      | cons hd tl => simp
  unfold SourcePlacementRecovery.fork? RefState.source? SourcePlacementRecovery.placement
  rw [hInit]

private theorem requestAt_preserved_of_step {o : Oracle} {r s : RefState} {e : Frame}
    (step : RefFire o r e s) {m : Nat} {tg : Tag}
    (hMem : (m, tg) ∈ r.net.nodes) (hNeP : m ≠ e.positiveId) (hNeN : m ≠ e.negativeId) :
    FrontCopyFanHistory.requestAt s m = FrontCopyFanHistory.requestAt r m := by
  have hBase : (fun id => (SourcePlacementRecovery.fork? s id).bind SourceForkRequests.fromOrigin) =
      (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) := by
    funext id; rw [fork?_step step id]
  have hPast : s.past = e :: r.past := by cases step; rfl
  have hBef : e.before = r.net := by cases step; rfl
  have hLt : m < e.before.nextId := hBef ▸ r.net.lt_nextId_of_mem hMem
  unfold FrontCopyFanHistory.requestAt
  rw [hBase, hPast]
  simp only [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, hLt, ↓reduceIte, hNeP, hNeN, or_self]

private theorem records31G_preserved_of_step {o : Oracle} {r s : RefState} {e : Frame}
    (step : RefFire o r e s) {m : Nat} {tg : Tag}
    (hMem : (m, tg) ∈ r.net.nodes) (tg' : Tag) :
    records31G s m tg' = records31G r m tg' := by
  have hInit := refInitialNet31G_step step
  have hPast : s.past = e :: r.past := by cases step; rfl
  have hBef : e.before = r.net := by cases step; rfl
  have hLt : m < e.before.nextId := hBef ▸ r.net.lt_nextId_of_mem hMem
  unfold records31G
  rw [hInit, hPast]
  simp only [history31G, advance31G, hLt, ↓reduceIte]

/-- General rule-level preservation lemma for ANY rule whose RHS creates NO `.dupPos` or `.dupNeg`
    nodes (covering `LAM×APP`, `LAPP×APP/FRC/NFRC-`, `ERA+×_`, `_×ERA-`, `LAM×FRC/NFRC-`,
    `NFRC+×NFRC- / APP / FRC`, and `ANN`!). Strictly preserves `PolMixAncestryAgree` AND
    `StackArena` well-formedness & injectivity! -/
theorem polMixBisim_step_preserve_noNewFans {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hNoNew : ∀ i j a b rhs,
      e = frameOf compPolMixOracle r i j a b →
      nativeRhs (compPolMixOracle r i j) a b = some rhs →
      ∀ k tg, (k, tg) ∈ rhs.nodes → tg ≠ .dupPos ∧ tg ≠ .dupNeg) :
    PolMixAncestryAgreeStrong s := by
  have hRawR := polMixAncestryAgreeStrong_to_raw31G hAgree
  apply polMixAncestryAgreeStrong_of_raw31G
  cases step with
  | @fire i j a b rhs live patch =>
    intro p n hp hn
    have hp' := FanExchangeGraph.contract_member.mp hp
    have hn' := FanExchangeGraph.contract_member.mp hn
    rcases hp' with ⟨hpR, hpi, hpj⟩ | ⟨kp, hkp, _⟩
    · rcases hn' with ⟨hnR, hni, hnj⟩ | ⟨kn, hkn, _⟩
      · have hRecP := records31G_preserved_of_step (RefFire.fire live patch) hpR .dupPos
        have hRecN := records31G_preserved_of_step (RefFire.fire live patch) hnR .dupNeg
        have hReqP := requestAt_preserved_of_step (RefFire.fire live patch) hpR hpi hpj
        have hReqN := requestAt_preserved_of_step (RefFire.fire live patch) hnR hni hnj
        rw [hRecP, hRecN]
        unfold FrontCopyFanHistory.compareRequests FrontCopyFanHistory.keyAt
        rw [hReqP, hReqN]
        exact hRawR p n hpR hnR
      · exact False.elim ((hNoNew i j a b rhs rfl patch kn .dupNeg hkn).2 rfl)
    · exact False.elim ((hNoNew i j a b rhs rfl patch kp .dupPos hkp).1 rfl)

/-- Rule-level preservation for spine beta (`LAM × APP`). -/
theorem polMixBisim_step_preserve_lamApp {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.positive = .lam ∧ e.action.negative = .app) :
    PolMixAncestryAgreeStrong s := by
  refine polMixBisim_step_preserve_noNewFans hAgree step ?_
  intro i j a b rhs he hnat k tg hk
  have ha : a = .lam := by rw [he] at hAct; exact hAct.1
  have hb : b = .app := by rw [he] at hAct; exact hAct.2
  subst ha; subst hb
  cases hbit : compPolMixOracle r i j <;> rw [hbit] at hnat <;>
    (have hEq := Option.some.inj hnat; subst hEq; cases hk)

/-- Rule-level preservation for `LAPP × {APP, FRC, NFRC-}` rotation rules. -/
theorem polMixBisim_step_preserve_lapp {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.positive = .lapp ∧
      (e.action.negative = .app ∨ e.action.negative = .frc ∨ e.action.negative = .nfrcNeg)) :
    PolMixAncestryAgreeStrong s := by
  refine polMixBisim_step_preserve_noNewFans hAgree step ?_
  intro i j a b rhs he hnat k tg hk
  have ha : a = .lapp := by rw [he] at hAct; exact hAct.1
  have hb : b = .app ∨ b = .frc ∨ b = .nfrcNeg := by rw [he] at hAct; exact hAct.2
  subst ha
  rcases hb with rfl | rfl | rfl <;>
    (cases hbit : compPolMixOracle r i j <;> rw [hbit] at hnat <;>
      (have hEq := Option.some.inj hnat; subst hEq;
       change (k, tg) ∈ [(0, .app), (1, _)] at hk;
       simp at hk; rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide))

/-- Rule-level preservation for erasure (`ERA+ × _` or `_ × ERA-`). -/
theorem polMixBisim_step_preserve_era {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.positive = .eraPos ∨ e.action.negative = .eraNeg) :
    PolMixAncestryAgreeStrong s := by
  refine polMixBisim_step_preserve_noNewFans hAgree step ?_
  intro i j a b rhs he hnat k tg hk
  have hE : a = .eraPos ∨ b = .eraNeg := by rw [he] at hAct; exact hAct
  have hAll : ∀ (bit : Bool) (a b : Tag), (a = .eraPos ∨ b = .eraNeg) →
      (match nativeRhs bit a b with
       | none => true
       | some g => g.nodes.all fun (_, t) => t != .dupPos && t != .dupNeg) = true := by
    intro bit a b hab
    cases bit <;> cases a <;> cases b <;>
      first | decide | (rcases hab with h | h <;> cases h)
  have hCheck := hAll (compPolMixOracle r i j) a b hE
  rw [hnat] at hCheck
  have hT := List.all_eq_true.mp hCheck (k, tg) hk
  simp only [Bool.and_eq_true, bne_iff_ne] at hT
  exact hT

/-- Rule-level preservation for `NFRC` demand rules (`LAM × NFRC-`, `NFRC+ × {NFRC-, APP, FRC}`). -/
theorem polMixBisim_step_preserve_nfrc {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : (e.action.positive = .lam ∧ e.action.negative = .nfrcNeg) ∨
      (e.action.positive = .nfrcPos ∧
        (e.action.negative = .nfrcNeg ∨ e.action.negative = .app ∨ e.action.negative = .frc))) :
    PolMixAncestryAgreeStrong s := by
  refine polMixBisim_step_preserve_noNewFans hAgree step ?_
  intro i j a b rhs he hnat k tg hk
  have hC : (a = .lam ∧ b = .nfrcNeg) ∨
      (a = .nfrcPos ∧ (b = .nfrcNeg ∨ b = .app ∨ b = .frc)) := by rw [he] at hAct; exact hAct
  have hAll : ∀ (bit : Bool) (a b : Tag),
      ((a = .lam ∧ b = .nfrcNeg) ∨ (a = .nfrcPos ∧ (b = .nfrcNeg ∨ b = .app ∨ b = .frc))) →
      (match nativeRhs bit a b with
       | none => true
       | some g => g.nodes.all fun (_, t) => t != .dupPos && t != .dupNeg) = true := by
    intro bit a b hcond
    rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;> cases bit <;> decide
  have hCheck := hAll (compPolMixOracle r i j) a b hC
  rw [hnat] at hCheck
  have hT := List.all_eq_true.mp hCheck (k, tg) hk
  simp only [Bool.and_eq_true, bne_iff_ne] at hT
  exact hT

/-- Rule-level preservation for `LAM × FRC`. -/
theorem polMixBisim_step_preserve_frc {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.positive = .lam ∧ e.action.negative = .frc) :
    PolMixAncestryAgreeStrong s := by
  refine polMixBisim_step_preserve_noNewFans hAgree step ?_
  intro i j a b rhs he hnat k tg hk
  have ha : a = .lam := by rw [he] at hAct; exact hAct.1
  have hb : b = .frc := by rw [he] at hAct; exact hAct.2
  subst ha; subst hb
  cases hbit : compPolMixOracle r i j <;> rw [hbit] at hnat <;>
    (have hEq := Option.some.inj hnat; subst hEq;
     change (k, tg) ∈ [(0, .lam)] at hk; simp at hk; rcases hk with ⟨_, rfl⟩; decide)

/-- Rule-level preservation for fan annihilation (`ANN`: `DUP+ × DUP-` with `pairing = some true`). -/
theorem polMixBisim_step_preserve_ann {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.pairing = some true) :
    PolMixAncestryAgreeStrong s := by
  refine polMixBisim_step_preserve_noNewFans hAgree step ?_
  intro i j a b rhs he hnat k tg hk
  rw [he] at hAct
  have hCond : (a == .dupPos && b == .dupNeg) = true := by
    unfold frameOf actionOf at hAct
    split at hAct
    · assumption
    · cases hAct
  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
  rcases hCond with ⟨rfl, rfl⟩
  have hBit : compPolMixOracle r i j = true := by
    unfold frameOf actionOf at hAct
    simpa using hAct
  rw [hBit] at hnat
  have hEq := Option.some.inj hnat
  subst hEq; cases hk

/-- Rule-level preservation for `DUP+ × {FRC, NFRC-}` where the sole newborn `.dupPos` at slot `2`
    strictly inherits BOTH `compPolMix` `(scopeHandle, slot, stripOnes stk)` AND upstream
    `FrontCopyFanHistory.requestAt` (`d.asFront`, identical key `(d.owner, d.base.cut)`)! -/
theorem polMixBisim_step_preserve_dupPos_demand {r s : RefState} {e : Frame}
    (hAgree : PolMixAncestryAgreeStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.positive = .dupPos ∧ (e.action.negative = .frc ∨ e.action.negative = .nfrcNeg)) :
    PolMixAncestryAgreeStrong s := by
  have hRawR := polMixAncestryAgreeStrong_to_raw31G hAgree
  apply polMixAncestryAgreeStrong_of_raw31G
  cases step with
  | @fire i j a b rhs live patch =>
    have ha : a = .dupPos := hAct.1
    have hb : b = .frc ∨ b = .nfrcNeg := hAct.2
    subst ha
    have hNodes : (b = .frc ∧ rhs.nodes = [(0, .frc), (1, .frc), (2, .dupPos)]) ∨
        (b = .nfrcNeg ∧ rhs.nodes = [(0, .nfrcNeg), (1, .nfrcNeg), (2, .dupPos)]) := by
      rcases hb with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        cases hbit : compPolMixOracle r i j <;> rw [hbit] at patch <;>
          (have hEq := Option.some.inj patch; subst hEq; rfl)
      · right; refine ⟨rfl, ?_⟩
        cases hbit : compPolMixOracle r i j <;> rw [hbit] at patch <;>
          (have hEq := Option.some.inj patch; subst hEq; rfl)
    have hNoNewNeg : ∀ k, (k, Tag.dupNeg) ∉ rhs.nodes := by
      intro k hk
      rcases hNodes with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] at hk <;> simp at hk
    have hNewPos : ∀ k, (k, Tag.dupPos) ∈ rhs.nodes → k = 2 := by
      intro k hk
      rcases hNodes with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] at hk <;> simp at hk <;> exact hk
    intro p n hp hn
    have hp' := FanExchangeGraph.contract_member.mp hp
    have hn' := FanExchangeGraph.contract_member.mp hn
    rcases hn' with ⟨hnR, hni, hnj⟩ | ⟨kn, hkn, _⟩
    · have hRecN := records31G_preserved_of_step (RefFire.fire live patch) hnR .dupNeg
      have hReqN := requestAt_preserved_of_step (RefFire.fire live patch) hnR hni hnj
      rcases hp' with ⟨hpR, hpi, hpj⟩ | ⟨kp, hkp, rfl⟩
      · have hRecP := records31G_preserved_of_step (RefFire.fire live patch) hpR .dupPos
        have hReqP := requestAt_preserved_of_step (RefFire.fire live patch) hpR hpi hpj
        rw [hRecP, hRecN]
        unfold FrontCopyFanHistory.compareRequests FrontCopyFanHistory.keyAt
        rw [hReqP, hReqN]
        exact hRawR p n hpR hnR
      · have hkp2 : kp = 2 := hNewPos kp hkp
        subst hkp2
        have hInit := refInitialNet31G_step (RefFire.fire live patch)
        have hRecP : records31G
            ⟨contract nativeSignature r.net i j .dupPos b rhs,
             frameOf compPolMixOracle r i j .dupPos b :: r.past⟩ (r.net.nextId + 2) .dupPos =
            { records31G r i .dupPos with
              acc0 := false, acc1 := false, ropeSummary := .id,
              acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } := by
          unfold records31G
          rw [hInit]
          simp only [history31G, advance31G, frameOf]
          have hNotLt : ¬ (r.net.nextId + 2 < r.net.nextId) := by omega
          have hSub : r.net.nextId + 2 - r.net.nextId = 2 := by omega
          simp only [hNotLt, ↓reduceIte, hSub]
          rcases hb with rfl | rfl <;>
            simp [actionOf, absorbedChildRecord31G, emittedCoreMgr31G, rawChildRecord31G]
        have hKeyP : FrontCopyFanHistory.keyAt
            ⟨contract nativeSignature r.net i j .dupPos b rhs,
             frameOf compPolMixOracle r i j .dupPos b :: r.past⟩ (r.net.nextId + 2) =
            FrontCopyFanHistory.keyAt r i := by
          have hBase : (fun id => (SourcePlacementRecovery.fork?
              ⟨contract nativeSignature r.net i j .dupPos b rhs,
               frameOf compPolMixOracle r i j .dupPos b :: r.past⟩ id).bind SourceForkRequests.fromOrigin) =
              (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) := by
            funext id; rw [fork?_step (RefFire.fire live patch) id]
          unfold FrontCopyFanHistory.keyAt FrontCopyFanHistory.requestAt
          rw [hBase]
          simp only [FrontCopyFanHistory.history, FrontCopyFanHistory.advance, frameOf]
          have hNotLt : ¬ (r.net.nextId + 2 < r.net.nextId) := by omega
          simp only [hNotLt, ↓reduceIte]
          rcases hb with rfl | rfl <;>
            (simp only [actionOf, ↓reduceIte];
             cases hReq : FrontCopyFanHistory.history (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) r.past i <;>
             rfl)
        rw [hRecP, hRecN]
        have hDecEq : polMixDecision31G
            { records31G r i .dupPos with
              acc0 := false, acc1 := false, ropeSummary := .id,
              acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
            (records31G r n .dupNeg) =
            polMixDecision31G (records31G r i .dupPos) (records31G r n .dupNeg) := rfl
        rw [hDecEq]
        unfold FrontCopyFanHistory.compareRequests
        rw [hKeyP]
        have hKeyN : FrontCopyFanHistory.keyAt
            ⟨contract nativeSignature r.net i j .dupPos b rhs,
             frameOf compPolMixOracle r i j .dupPos b :: r.past⟩ n =
            FrontCopyFanHistory.keyAt r n := by
          unfold FrontCopyFanHistory.keyAt; rw [hReqN]
        rw [hKeyN]
        exact hRawR i n live.2.1 hnR
    · exact False.elim (hNoNewNeg kn hkn)

/-- Vacuous preservation on any `NFRC+ × DUP-` step once all `.dupPos` nodes have cleared
    (e.g. during normal-form demand readout). -/
theorem polMixBisim_step_preserve_nfrcPos_dupNeg_of_noDupPos {r s : RefState} {e : Frame}
    (step : RefFire compPolMixOracle r e s)
    (hAct : e.action.positive = .nfrcPos ∧ e.action.negative = .dupNeg)
    (hNoPos : ∀ p, (p, .dupPos) ∉ r.net.nodes) :
    PolMixAncestryAgreeStrong s := by
  apply polMixAncestryAgreeStrong_of_raw31G
  cases step with
  | @fire i j a b rhs live patch =>
    have ha : a = .nfrcPos := hAct.1
    have hb : b = .dupNeg := hAct.2
    subst ha; subst hb
    have hNodes : rhs.nodes = [(0, .nfrcPos), (1, .nfrcPos), (2, .dupNeg)] := by
      cases hbit : compPolMixOracle r i j <;> rw [hbit] at patch <;>
        (have hEq := Option.some.inj patch; subst hEq; rfl)
    intro p _ hp _
    rcases FanExchangeGraph.contract_member.mp hp with ⟨hpR, _, _⟩ | ⟨k, hk, _⟩
    · exact False.elim (hNoPos p hpR)
    · rw [hNodes] at hk; simp at hk

/-- **Unified Rule-Level Preservation Theorem (`polMixBisim_step_preserve`)**:
    Every spine `LAM×APP`, `LAPP`, `ERA`, `NFRC`, `FRC`, `ANN`, and `DUP+×{FRC,NFRC-}` step
    (plus `NFRC+×DUP-` on `dupPos`-free nets) strictly preserves `PolMixAncestryAgree`,
    `PolMixAncestryInvariant`, and canonical `StackArena` injectivity! -/
theorem polMixBisim_step_preserve {r s : RefState} {e : Frame}
    (hInv : PolMixAncestryInvariantStrong r)
    (step : RefFire compPolMixOracle r e s)
    (hRule :
      (e.action.positive = .lam ∧ e.action.negative = .app) ∨
      (e.action.positive = .lapp ∧ (e.action.negative = .app ∨ e.action.negative = .frc ∨ e.action.negative = .nfrcNeg)) ∨
      (e.action.positive = .eraPos ∨ e.action.negative = .eraNeg) ∨
      ((e.action.positive = .lam ∧ e.action.negative = .nfrcNeg) ∨
        (e.action.positive = .nfrcPos ∧ (e.action.negative = .nfrcNeg ∨ e.action.negative = .app ∨ e.action.negative = .frc))) ∨
      (e.action.positive = .lam ∧ e.action.negative = .frc) ∨
      (e.action.pairing = some true) ∨
      (e.action.positive = .dupPos ∧ (e.action.negative = .frc ∨ e.action.negative = .nfrcNeg)) ∨
      (e.action.positive = .nfrcPos ∧ e.action.negative = .dupNeg ∧ ∀ p, (p, .dupPos) ∉ r.net.nodes)) :
    PolMixAncestryInvariantStrong s := by
  have wfS : s.net.WellFormed nativeSignature [.neg] := by
    cases step with
    | @fire i j a b rhs live patch =>
      exact contract_wellFormed hInv.1 live (nativeRhs_valid a b _ rhs patch)
  have hLenS : (candW2CompRecords s).1.nodes.length ≤ 2 + 4 * s.past.length :=
    (candW2CompHistory_equiv_31G (refInitialNet s) s.past).2.1
  refine ⟨wfS, hLenS, ?_⟩
  rcases hRule with h | h | h | h | h | h | h | ⟨hp, hn, hNoP⟩
  · exact polMixBisim_step_preserve_lamApp hInv.2.2 step h
  · exact polMixBisim_step_preserve_lapp hInv.2.2 step h
  · exact polMixBisim_step_preserve_era hInv.2.2 step h
  · exact polMixBisim_step_preserve_nfrc hInv.2.2 step h
  · exact polMixBisim_step_preserve_frc hInv.2.2 step h
  · exact polMixBisim_step_preserve_ann hInv.2.2 step h
  · exact polMixBisim_step_preserve_dupPos_demand hInv.2.2 step h
  · exact polMixBisim_step_preserve_nfrcPos_dupNeg_of_noDupPos step ⟨hp, hn⟩ hNoP

/-! ### 6.3 Trace-Level `TraceAgree`: Simultaneous `compPolMixOracle` & `compareRequests` Bisimulation -/

/-- A trace `fs` from `r` to `z` along which EVERY intermediate state satisfies
    `PolMixAncestryAgree` (including canonical `StackArena` well-formedness & injectivity)
    and EVERY step is simultaneously a `RefFire compPolMixOracle` AND a
    `RefFire FrontCopyFanHistory.compareRequests` step! -/
inductive TraceAgree : List Frame → RefState → RefState → Prop
  | nil {r : RefState} : PolMixAncestryAgree r → TraceAgree [] r r
  | cons {r u z : RefState} {f : Frame} {fs : List Frame} :
      PolMixAncestryAgree r →
      RefFire compPolMixOracle r f u →
      RefFire FrontCopyFanHistory.compareRequests r f u →
      TraceAgree fs u z →
      TraceAgree (f :: fs) r z

theorem TraceAgree.to_compPolMix {fs : List Frame} {r z : RefState}
    (h : TraceAgree fs r z) : Trace (RefFire compPolMixOracle) fs r z := by
  induction h with
  | nil _ => exact .nil
  | cons _ s1 _ _ ih => exact .cons s1 ih

theorem TraceAgree.to_compareRequests {fs : List Frame} {r z : RefState}
    (h : TraceAgree fs r z) : Trace (RefFire FrontCopyFanHistory.compareRequests) fs r z := by
  induction h with
  | nil _ => exact .nil
  | cons _ _ s2 _ ih => exact .cons s2 ih

theorem TraceAgree.start_agree {fs : List Frame} {r z : RefState}
    (h : TraceAgree fs r z) : PolMixAncestryAgree r := by
  cases h with
  | nil ha => exact ha
  | cons ha _ _ _ => exact ha

theorem TraceAgree.end_agree {fs : List Frame} {r z : RefState}
    (h : TraceAgree fs r z) : PolMixAncestryAgree z := by
  induction h with
  | nil ha => exact ha
  | cons _ _ _ _ ih => exact ih

theorem TraceAgree.append {fs gs : List Frame} {r m z : RefState}
    (h1 : TraceAgree fs r m) (h2 : TraceAgree gs m z) :
    TraceAgree (fs ++ gs) r z := by
  induction h1 with
  | nil _ => exact h2
  | cons ha s1 s2 _ ih => exact .cons ha s1 s2 (ih h2)

theorem TraceAgree.cons_of_comp {r u z : RefState} {f : Frame} {fs : List Frame}
    (ha : PolMixAncestryAgree r) (s1 : RefFire compPolMixOracle r f u)
    (rest : TraceAgree fs u z) : TraceAgree (f :: fs) r z :=
  .cons ha s1 (ha.step_to_compareRequests s1) rest

theorem TraceAgree.cons_of_compare {r u z : RefState} {f : Frame} {fs : List Frame}
    (ha : PolMixAncestryAgree r) (s2 : RefFire FrontCopyFanHistory.compareRequests r f u)
    (rest : TraceAgree fs u z) : TraceAgree (f :: fs) r z :=
  .cons ha (ha.step_from_compareRequests s2) s2 rest

end S8S10.CompPolMixBridge.UniversalBisim


/-! ============================================================================
    PART 7 — `initialVarShifts` Relocation Invariance, `RecordShiftEq`,
             & Source-Path-Shifted Opaque Wrapper Lifting (`iterWrap`)
    ============================================================================ -/

namespace S8S10.CompPolMixBridge.UniversalBisim

open S8S10
open S8S10.Schedule
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PortOrigin
open S8S10.Compiler (Builder emit bindTree bindTreeAux)
open S8S10.Compiler.IdentityOperandEmission (Relocation Fragments InFragment mapNode mapWire)
open S8S10.Compiler.BinderUsePartition (layout)
open S8S10.Compiler (useLocations)
open S8S10.RepresentativeFire (Names)
open S8S10.ContractWire (Joint oldEnd newEnd both)
open S8S10.ContractWire.Connectivity (Walk)
open S8S10.ContractWirePath (staged hasWire_iff ends_unique no_loop)

private theorem unique_mate {ws : List Wire} (hnd : (FanNativeWires.ends ws).Nodup)
    {u v₁ v₂ : Endpoint} (h1 : (u, v₁) ∈ ws ∨ (v₁, u) ∈ ws) (h2 : (u, v₂) ∈ ws ∨ (v₂, u) ∈ ws) :
    v₁ = v₂ := by
  induction ws with
  | nil => rcases h1 with h | h <;> cases h
  | cons w tl ih =>
    rcases w with ⟨a, b⟩
    simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    rcases hnd with ⟨haNot, hbNot, htlNd⟩
    have haNeB : a ≠ b := fun h => haNot (h ▸ List.mem_cons_self)
    have hInA : ∀ x, ((a, x) ∈ tl ∨ (x, a) ∈ tl) → False := fun x hx =>
      haNot (.tail _ (hx.elim (fun m => List.mem_flatMap.mpr ⟨(a, x), m, List.mem_cons_self⟩)
        (fun m => List.mem_flatMap.mpr ⟨(x, a), m, .tail _ List.mem_cons_self⟩)))
    have hInB : ∀ x, ((b, x) ∈ tl ∨ (x, b) ∈ tl) → False := fun x hx =>
      hbNot (hx.elim (fun m => List.mem_flatMap.mpr ⟨(b, x), m, List.mem_cons_self⟩)
        (fun m => List.mem_flatMap.mpr ⟨(x, b), m, .tail _ List.mem_cons_self⟩))
    rcases h1 with h1' | h1' <;> rcases List.mem_cons.mp h1' with h1Eq | h1Tl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1Eq
      rcases h2 with h2' | h2' <;> rcases List.mem_cons.mp h2' with h2Eq | h2Tl
      · exact (Prod.mk.inj h2Eq).2.symm
      · exact False.elim (hInA v₂ (.inl h2Tl))
      · exact False.elim (haNeB (Prod.mk.inj h2Eq).2)
      · exact False.elim (hInA v₂ (.inr h2Tl))
    · rcases h2 with h2' | h2' <;> rcases List.mem_cons.mp h2' with h2Eq | h2Tl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2Eq; exact False.elim (hInA v₁ (.inl h1Tl))
      · exact ih htlNd (.inl h1Tl) (.inl h2Tl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2Eq; exact False.elim (hInB v₁ (.inl h1Tl))
      · exact ih htlNd (.inl h1Tl) (.inr h2Tl)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1Eq
      rcases h2 with h2' | h2' <;> rcases List.mem_cons.mp h2' with h2Eq | h2Tl
      · exact False.elim (haNeB (Prod.mk.inj h2Eq).1.symm)
      · exact False.elim (hInB v₂ (.inl h2Tl))
      · exact (Prod.mk.inj h2Eq).1.symm
      · exact False.elim (hInB v₂ (.inr h2Tl))
    · rcases h2 with h2' | h2' <;> rcases List.mem_cons.mp h2' with h2Eq | h2Tl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2Eq; exact False.elim (hInA v₁ (.inr h1Tl))
      · exact ih htlNd (.inr h1Tl) (.inl h2Tl)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2Eq; exact False.elim (hInB v₁ (.inr h1Tl))
      · exact ih htlNd (.inr h1Tl) (.inr h2Tl)
open S8S10.CompPolMixBridge.Helpers
open S8S10.CompPolMixBridge.RAMPotentialW2
open S8S10.CompPolMixBridge.Algebra
open S8S10.CompPolMixBridge.Machine
open S8S10.CompPolMixBridge.Ref31G
open S8S10.CompPolMixBridge.Refinement
open S8S10.CompPolMixBridge.CanonicalAgreements

/-! ### 7.1 `Port0Increasing` & `initialVarShifts` Relocation Invariance -/

def rootBuilder : Builder := ⟨1, [(0, .nfrcNeg)], [(.pin 0, .port 0 1)]⟩

def appFnHeader (U : Term) : Builder :=
  let b1 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
  (emit allLAPP [.fn] (.port 1 2) b1 U).1

def entryU (delta : Nat) : Endpoint → Endpoint
  | .port 0 _ => .port 1 1
  | .port n s => .port (n + delta) s
  | .pin k => .pin k

def Port0Increasing (g : Net Tag) : Prop :=
  (∀ p ∈ g.nodes, p.1 < g.nodes.length ∧ p.2 ≠ .app ∧ (p.1 = 0 → p.2 = .nfrcNeg)) ∧
  (∀ w ∈ g.wires,
    (∀ m k n, w.1 = .port m k → w.2 = .port n 0 → 0 < n → m < n) ∧
    (∀ m k n, w.2 = .port m k → w.1 = .port n 0 → 0 < n → m < n))

private def BuilderPort0Inc (s : Builder) : Prop :=
  s.next = s.nodes.length ∧
  0 < s.next ∧
  (∀ p ∈ s.nodes, p.1 < s.next ∧ p.2 ≠ .app ∧ (p.1 = 0 → p.2 = .nfrcNeg)) ∧
  (∀ w ∈ s.wires,
    (∀ m k n, w.1 = .port m k → w.2 = .port n 0 → 0 < n → m < n) ∧
    (∀ m k n, w.2 = .port m k → w.1 = .port n 0 → 0 < n → m < n))

private def ValidSink (bound : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port m k => m < bound ∧ (k = 0 → m = 0)

private theorem validSink_mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {e : Endpoint} (h : ValidSink b₁ e) :
    ValidSink b₂ e := by
  cases e with
  | pin _ => trivial
  | port m k => exact ⟨Nat.lt_of_lt_of_le h.1 hle, h.2⟩

private theorem builderPort0Inc_cell_link {s : Builder} (h : BuilderPort0Inc s)
    {tg : Tag} (hNotApp : tg ≠ .app) {src : Endpoint} (hSrc : ValidSink s.next src) :
    BuilderPort0Inc ((s.cell tg).link src (.port s.next 0)) ∧
    s.next + 1 = ((s.cell tg).link src (.port s.next 0)).next := by
  rcases h with ⟨hNext, hPos, hNodes, hWires⟩
  refine ⟨⟨by simp [Builder.cell, Builder.link, hNext], by change 0 < s.next + 1; omega, ?_, ?_⟩, rfl⟩
  · intro p hp
    simp only [Builder.cell, Builder.link, List.mem_cons] at hp
    rcases hp with rfl | hOld
    · exact ⟨Nat.lt_succ_self _, hNotApp, fun h0 => by omega⟩
    · exact ⟨Nat.lt_trans (hNodes p hOld).1 (Nat.lt_succ_self _), (hNodes p hOld).2.1, (hNodes p hOld).2.2⟩
  · intro w hw
    simp only [Builder.cell, Builder.link, List.mem_cons] at hw
    rcases hw with rfl | hOld
    · dsimp only
      constructor
      · intro m k n h1 h2 _
        cases h2
        rw [h1] at hSrc
        exact hSrc.1
      · intro m k n h2 h1 hn
        cases h2
        rw [h1] at hSrc
        have hm0 := hSrc.2 rfl
        omega
    · exact hWires w hOld

private theorem builderPort0Inc_link_valid {s : Builder} (h : BuilderPort0Inc s)
    {a b : Endpoint} (ha : ValidSink s.next a) (hb : ValidSink s.next b) :
    BuilderPort0Inc (s.link a b) := by
  rcases h with ⟨hNext, hPos, hNodes, hWires⟩
  refine ⟨hNext, hPos, hNodes, ?_⟩
  intro w hw
  simp only [Builder.link, List.mem_cons] at hw
  rcases hw with rfl | hOld
  · dsimp only
    constructor
    · intro m k n _ h2 hn
      rw [h2] at hb; have := hb.2 rfl; omega
    · intro m k n _ h1 hn
      rw [h1] at ha; have := ha.2 rfl; omega
  · exact hWires w hOld

private theorem builderPort0Inc_bindTreeAux (fuel : Nat) (s : Builder) (src : Endpoint)
    (uses : List Endpoint) (hle : uses.length ≤ fuel)
    (h : BuilderPort0Inc s) (hSrc : ValidSink s.next src)
    (hUses : ∀ e ∈ uses, ValidSink s.next e) :
    BuilderPort0Inc (bindTreeAux fuel s src uses hle) ∧
    s.next ≤ (bindTreeAux fuel s src uses hle).next := by
  induction fuel generalizing s src uses with
  | zero =>
    obtain rfl : uses = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    have h1 := builderPort0Inc_cell_link h (tg := .eraNeg) (by decide) hSrc
    exact ⟨h1.1, by change s.next ≤ s.next + 1; omega⟩
  | succ fuel ih =>
    cases uses with
    | nil =>
      have h1 := builderPort0Inc_cell_link h (tg := .eraNeg) (by decide) hSrc
      exact ⟨h1.1, by change s.next ≤ s.next + 1; omega⟩
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨builderPort0Inc_link_valid h hSrc (hUses a List.mem_cons_self), Nat.le_refl _⟩
      | cons b tl =>
        have h1 := builderPort0Inc_cell_link h (tg := .dupNeg) (by decide) hSrc
        let s' := (s.cell .dupNeg).link src (.port s.next 0)
        have hStep1 : s.next < s'.next := by change s.next < s.next + 1; omega
        have hV1 : ValidSink s'.next (.port s.next 1) := ⟨hStep1, fun h0 => by cases h0⟩
        have hV2 : ValidSink s'.next (.port s.next 2) := ⟨hStep1, fun h0 => by cases h0⟩
        have hUses' : ∀ e ∈ a :: b :: tl, ValidSink s'.next e :=
          fun e he => validSink_mono (Nat.le_of_lt hStep1) (hUses e he)
        have hL := ih s' (.port s.next 1) ((a :: b :: tl).take ((a :: b :: tl).length / 2)) (by simp at hle ⊢; omega)
          h1.1 hV1 (fun e he => hUses' e (List.mem_of_mem_take he))
        have hR := ih _ (.port s.next 2) ((a :: b :: tl).drop ((a :: b :: tl).length / 2)) (by simp at hle ⊢; omega)
          hL.1 (validSink_mono hL.2 hV2)
          (fun e he => validSink_mono hL.2 (hUses' e (List.mem_of_mem_drop he)))
        exact ⟨hR.1, Nat.le_trans (Nat.le_of_lt hStep1) (Nat.le_trans hL.2 hR.2)⟩

private theorem builderPort0Inc_emit (path : List Branch) (sink : Endpoint)
    (s : Builder) (t : Term)
    (h : BuilderPort0Inc s) (hSink : ValidSink s.next sink) :
    let res := emit allLAPP path sink s t
    BuilderPort0Inc res.1 ∧ s.next ≤ res.1.next ∧
    (∀ u ∈ res.2, ValidSink res.1.next u.2) := by
  induction t generalizing path sink s with
  | var i =>
    refine ⟨h, Nat.le_refl _, ?_⟩
    intro u hu; simp only [emit, List.mem_singleton] at hu; subst hu; exact hSink
  | lam b ih =>
    have h1 := builderPort0Inc_cell_link h (tg := .lam) (by decide) hSink
    let s' := (s.cell .lam).link sink (.port s.next 0)
    have hStep1 : s.next < s'.next := by change s.next < s.next + 1; omega
    have hV2 : ValidSink s'.next (.port s.next 2) := ⟨hStep1, fun h0 => by cases h0⟩
    have hV1 : ValidSink s'.next (.port s.next 1) := ⟨hStep1, fun h0 => by cases h0⟩
    have hB := ih (path ++ [.body]) (.port s.next 2) s' h1.1 hV2
    have hSinks : ∀ e ∈ Compiler.binderSinks (emit allLAPP (path ++ [.body]) (.port s.next 2) s' b).2,
        ValidSink (emit allLAPP (path ++ [.body]) (.port s.next 2) s' b).1.next e := by
      intro e he
      unfold Compiler.binderSinks at he
      obtain ⟨⟨idx, ep⟩, hmem, hEq⟩ := List.mem_filterMap.mp he
      cases idx with
      | zero => simp at hEq; subst hEq; exact hB.2.2 _ hmem
      | succ _ => simp at hEq
    have hT := builderPort0Inc_bindTreeAux _ _ (.port s.next 1) _ (Nat.le_refl _)
      hB.1 (validSink_mono hB.2.1 hV1) hSinks
    refine ⟨hT.1, Nat.le_trans (Nat.le_of_lt hStep1) (Nat.le_trans hB.2.1 hT.2), ?_⟩
    intro u hu
    simp only [emit] at hu
    unfold Compiler.outerUses at hu
    obtain ⟨⟨idx, ep⟩, hmem, hEq⟩ := List.mem_filterMap.mp hu
    cases idx with
    | zero => simp at hEq
    | succ idx' =>
      simp at hEq; subst hEq
      exact validSink_mono hT.2 (hB.2.2 (idx' + 1, ep) hmem)
  | app f a ihf iha =>
    have h1 := builderPort0Inc_cell_link h (tg := .lapp) (by decide) hSink
    let s' := (s.cell .lapp).link sink (.port s.next 0)
    have hStep1 : s.next < s'.next := by change s.next < s.next + 1; omega
    have hV2 : ValidSink s'.next (.port s.next 2) := ⟨hStep1, fun h0 => by cases h0⟩
    have hV1 : ValidSink s'.next (.port s.next 1) := ⟨hStep1, fun h0 => by cases h0⟩
    have hF := ihf (path ++ [.fn]) (.port s.next 2) s' h1.1 hV2
    have hA := iha (path ++ [.arg]) (.port s.next 1) _ hF.1 (validSink_mono hF.2.1 hV1)
    refine ⟨hA.1, Nat.le_trans (Nat.le_of_lt hStep1) (Nat.le_trans hF.2.1 hA.2.1), ?_⟩
    intro u hu
    rcases List.mem_append.mp hu with huf | hua
    · exact validSink_mono hA.2.1 (hF.2.2 u huf)
    · exact hA.2.2 u hua

theorem compileRoot_allLAPP_port0Inc (t : Term) :
    Port0Increasing (compileRoot allLAPP t) := by
  have hInit : BuilderPort0Inc rootBuilder := by
    refine ⟨rfl, by decide, ?_, ?_⟩
    · intro p hp; simp only [rootBuilder, List.mem_singleton] at hp; subst hp; decide
    · intro w hw; simp only [rootBuilder, List.mem_singleton] at hw; subst hw
      exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
  have hSink0 : ValidSink rootBuilder.next (.port 0 0) := ⟨by decide, fun _ => rfl⟩
  have hEmit := (builderPort0Inc_emit [] (.port 0 0) rootBuilder t hInit hSink0).1
  rcases hEmit with ⟨hNext, _, hNodes, hWires⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    unfold compileRoot rootFragment at hp ⊢
    dsimp only at hp ⊢
    change p.1 < ((emit allLAPP [] (.port 0 0) rootBuilder t).1.nodes.reverse).length ∧ p.2 ≠ .app ∧ (p.1 = 0 → p.2 = .nfrcNeg)
    rw [List.length_reverse, ← hNext]
    exact hNodes p (List.mem_reverse.mp hp)
  · intro w hw
    unfold compileRoot rootFragment at hw
    dsimp only at hw
    exact hWires w (List.mem_reverse.mp hw)

private theorem mateOf_eq_some_of_hasWire {g : Net Tag}
    (wf : g.WellFormed nativeSignature [.neg]) {u v : Endpoint} (hw : g.HasWire u v) :
    mateOf g u = some v := by
  have hUniq := ends_unique wf
  unfold mateOf
  have hAux : ∀ (ws : List Wire), (FanNativeWires.ends ws).Nodup →
      ((u, v) ∈ ws ∨ (v, u) ∈ ws) →
      ws.findSome? (fun (a, b) => if a == u then some b else if b == u then some a else none) = some v := by
    intro ws
    induction ws with
    | nil => intro _ h; rcases h with h | h <;> cases h
    | cons w tl ih =>
      intro hnd hmem
      rcases w with ⟨a, b⟩
      simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨haNot, hbNot, htlNd⟩
      have haNeB : a ≠ b := fun h => haNot (h ▸ List.mem_cons_self)
      simp only [List.findSome?_cons]
      by_cases hau : a = u
      · subst hau
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases hmem with h1 | h2
        · rcases List.mem_cons.mp h1 with hEq | hInTl
          · exact congrArg some (Prod.mk.inj hEq).2.symm
          · exfalso; exact haNot (.tail _ (List.mem_flatMap.mpr ⟨(a, v), hInTl, List.mem_cons_self⟩))
        · rcases List.mem_cons.mp h2 with hEq | hInTl
          · exact False.elim (haNeB (Prod.mk.inj hEq).2)
          · exfalso; exact haNot (.tail _ (List.mem_flatMap.mpr ⟨(v, a), hInTl, .tail _ List.mem_cons_self⟩))
      · have hauf : (a == u) = false := beq_false_of_ne hau
        by_cases hbu : b = u
        · subst hbu
          simp only [hauf, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          rcases hmem with h1 | h2
          · rcases List.mem_cons.mp h1 with hEq | hInTl
            · exact False.elim (hau (Prod.mk.inj hEq).1.symm)
            · exfalso; exact hbNot (List.mem_flatMap.mpr ⟨(b, v), hInTl, List.mem_cons_self⟩)
          · rcases List.mem_cons.mp h2 with hEq | hInTl
            · exact congrArg some (Prod.mk.inj hEq).1.symm
            · exfalso; exact hbNot (List.mem_flatMap.mpr ⟨(v, b), hInTl, .tail _ List.mem_cons_self⟩)
        · have hbuf : (b == u) = false := beq_false_of_ne hbu
          simp only [hauf, hbuf, Bool.false_eq_true, ↓reduceIte]
          apply ih htlNd
          rcases hmem with h1 | h2
          · rcases List.mem_cons.mp h1 with hEq | hInTl
            · exact False.elim (hau (Prod.mk.inj hEq).1.symm)
            · exact .inl hInTl
          · rcases List.mem_cons.mp h2 with hEq | hInTl
            · exact False.elim (hbu (Prod.mk.inj hEq).2.symm)
            · exact .inr hInTl
  exact hAux g.wires hUniq hw

private theorem hasWire_of_mateOf_some {g : Net Tag} {u v : Endpoint} (h : mateOf g u = some v) :
    g.HasWire u v := by
  unfold mateOf at h
  rcases g with ⟨ns, ws⟩
  dsimp only at h ⊢
  induction ws with
  | nil => simp at h
  | cons w tl ih =>
    rcases w with ⟨a, b⟩
    simp only [List.findSome?_cons] at h
    by_cases hau : a = u
    · subst hau
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact .inl List.mem_cons_self
    · have hauf : (a == u) = false := beq_false_of_ne hau
      by_cases hbu : b = u
      · subst hbu
        simp only [hauf, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at h
        subst h; exact .inr List.mem_cons_self
      · have hbuf : (b == u) = false := beq_false_of_ne hbu
        simp only [hauf, hbuf, Bool.false_eq_true, ↓reduceIte] at h
        exact (ih h).elim (fun m => .inl (.tail _ m)) (fun m => .inr (.tail _ m))

private theorem tagOf_eq_some_of_mem {g : Net Tag}
    (wf : g.WellFormed nativeSignature [.neg]) {id : Nat} {tg : Tag}
    (hmem : (id, tg) ∈ g.nodes) : tagOf g id = some tg := by
  have hNd := ReachableNodeIds.of_wellFormed wf
  have hAux : ∀ (ns : List (Nat × Tag)), (ns.map Prod.fst).Nodup → (id, tg) ∈ ns → ns.lookup id = some tg := by
    intro ns; induction ns with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro hnd hm
      rcases hd with ⟨a, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.lookup]
      rcases List.mem_cons.mp hm with hEq | hTl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp
      · have hne : id ≠ a := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(id, tg), hTl, rfl⟩)
        simp only [beq_false_of_ne hne]
        exact ih hnd.2 hTl
  exact hAux g.nodes hNd hmem

private theorem mem_of_tagOf_some {g : Net Tag} {id : Nat} {tg : Tag}
    (h : tagOf g id = some tg) : (id, tg) ∈ g.nodes := by
  unfold tagOf at h
  rcases g with ⟨ns, ws⟩
  dsimp only at h ⊢
  induction ns with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases heq : id = a
    · subst heq; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · simp only [beq_false_of_ne heq] at h; exact .tail _ (ih h)

private theorem port0Inc_hasWire_lt {g : Net Tag} (hP : Port0Increasing g)
    {m k n : Nat} (hw : g.HasWire (.port m k) (.port n 0)) (hn : 0 < n) : m < n := by
  rcases hw with hm | hm
  · exact (hP.2 _ hm).1 m k n rfl rfl hn
  · exact (hP.2 _ hm).2 m k n rfl rfl hn

/-- `collectDepths` is completely independent of `fuel` once `fuel ≥ g.nodes.length - id`
    on any `Port0Increasing` net! -/
private theorem collectDepths_fuel_indep {g : Net Tag} (hP : Port0Increasing g)
    {m k : Nat} {fuel₁ fuel₂ depth : Nat}
    (hf₁ : g.nodes.length - m ≤ fuel₁) (hf₂ : g.nodes.length - m ≤ fuel₂)
    (hmLe : m ≤ g.nodes.length) :
    collectDepths g fuel₁ depth (.port m k) = collectDepths g fuel₂ depth (.port m k) := by
  have hMain : ∀ (gap m k fuel₁ fuel₂ depth : Nat),
      g.nodes.length - m = gap → gap ≤ fuel₁ → gap ≤ fuel₂ → m ≤ g.nodes.length →
      collectDepths g fuel₁ depth (.port m k) = collectDepths g fuel₂ depth (.port m k) := by
    intro gap
    induction gap using Nat.strongRecOn with
    | ind gap ih =>
      intro m k fuel₁ fuel₂ depth hGap hf₁ hf₂ hmLe
      cases hMate : mateOf g (.port m k) with
      | none =>
        cases fuel₁ <;> cases fuel₂ <;> simp [collectDepths, hMate]
      | some ep =>
        cases ep with
        | pin p =>
          cases fuel₁ <;> cases fuel₂ <;> simp [collectDepths, hMate]
        | port id slot =>
          cases hTag : tagOf g id with
          | none =>
            cases fuel₁ <;> cases fuel₂ <;> simp [collectDepths, hMate, hTag]
          | some tg =>
            have hIdMem := mem_of_tagOf_some hTag
            have hIdLt : id < g.nodes.length := (hP.1 _ hIdMem).1
            have hNotApp : tg ≠ .app := (hP.1 _ hIdMem).2.1
            have hZero : id = 0 → tg = .nfrcNeg := (hP.1 _ hIdMem).2.2
            have hWire := hasWire_of_mateOf_some hMate
            cases tg with
            | app => exact False.elim (hNotApp rfl)
            | lam =>
              cases slot with
              | succ _ =>
                cases fuel₁ <;> cases fuel₂ <;> simp [collectDepths, hMate, hTag]
              | zero =>
                have hIdPos : 0 < id := by
                  cases id with
                  | zero => cases hZero rfl
                  | succ _ => exact Nat.zero_lt_succ _
                have hmLtId : m < id := port0Inc_hasWire_lt hP hWire hIdPos
                cases fuel₁ with
                | zero => omega
                | succ f1 =>
                  cases fuel₂ with
                  | zero => omega
                  | succ f2 =>
                    simp only [collectDepths, hMate, hTag]
                    have hRec := ih (g.nodes.length - id) (by omega) id 2 f1 f2 (depth + 1)
                      rfl (by omega) (by omega) (Nat.le_of_lt hIdLt)
                    rw [hRec]
            | lapp =>
              cases slot with
              | succ _ =>
                cases fuel₁ <;> cases fuel₂ <;> simp [collectDepths, hMate, hTag]
              | zero =>
                have hIdPos : 0 < id := by
                  cases id with
                  | zero => cases hZero rfl
                  | succ _ => exact Nat.zero_lt_succ _
                have hmLtId : m < id := port0Inc_hasWire_lt hP hWire hIdPos
                cases fuel₁ with
                | zero => omega
                | succ f1 =>
                  cases fuel₂ with
                  | zero => omega
                  | succ f2 =>
                    simp only [collectDepths, hMate, hTag]
                    have hRec2 := ih (g.nodes.length - id) (by omega) id 2 f1 f2 depth
                      rfl (by omega) (by omega) (Nat.le_of_lt hIdLt)
                    have hRec1 := ih (g.nodes.length - id) (by omega) id 1 f1 f2 depth
                      rfl (by omega) (by omega) (Nat.le_of_lt hIdLt)
                    rw [hRec2, hRec1]
            | _ =>
              cases fuel₁ <;> cases fuel₂ <;> simp [collectDepths, hMate, hTag]
  exact hMain (g.nodes.length - m) m k fuel₁ fuel₂ depth rfl hf₁ hf₂ hmLe

/-- `climbToLam` is completely independent of `fuel` once `fuel ≥ g.nodes.length`
    (in fact once `fuel ≥ bound` where every visited `.dupNeg` has `id < bound`)
    on any `Port0Increasing` net! -/
private theorem climbToLam_fuel_indep {g : Net Tag} (hP : Port0Increasing g)
    {ep : Endpoint} {bound fuel₁ fuel₂ : Nat}
    (hStart : ∀ d s, mateOf g ep = some (.port d s) → tagOf g d = some .dupNeg → d < bound)
    (hf₁ : bound + 1 ≤ fuel₁) (hf₂ : bound + 1 ≤ fuel₂) :
    climbToLam g fuel₁ ep = climbToLam g fuel₂ ep := by
  induction bound generalizing ep fuel₁ fuel₂ with
  | zero =>
    cases fuel₁ with
    | zero => omega
    | succ f1 =>
      cases fuel₂ with
      | zero => omega
      | succ f2 =>
        simp only [climbToLam]
        cases hM : mateOf g ep with
        | none => rfl
        | some ep' =>
          cases ep' with
          | pin _ => rfl
          | port id s =>
            cases s with
            | zero => rfl
            | succ s1 =>
              cases s1 with
              | zero =>
                cases hT : tagOf g id with
                | some tg =>
                  simp only [hT]
                  cases tg with
                  | dupNeg => exact False.elim (Nat.not_lt_zero _ (hStart id 1 hM hT))
                  | _ => rfl
                | none => simp [hT]
              | succ s2 =>
                cases s2 with
                | zero =>
                  cases hT : tagOf g id with
                  | some tg =>
                    simp only [hT]
                    cases tg with
                    | dupNeg => exact False.elim (Nat.not_lt_zero _ (hStart id 2 hM hT))
                    | _ => rfl
                  | none => simp [hT]
                | succ _ => rfl
  | succ b ih =>
    cases fuel₁ with
    | zero => omega
    | succ f1 =>
      cases fuel₂ with
      | zero => omega
      | succ f2 =>
        simp only [climbToLam]
        cases hM : mateOf g ep with
        | none => rfl
        | some ep' =>
          cases ep' with
          | pin _ => rfl
          | port id s =>
            have hStepDup : tagOf g id = some .dupNeg →
                climbToLam g f1 (.port id 0) = climbToLam g f2 (.port id 0) := by
              intro hT
              have hIdLt : id < b + 1 := hStart id s hM hT
              apply ih (ep := .port id 0) _ (by omega) (by omega)
              intro d' s' hM' hT'
              have hw' := hasWire_of_mateOf_some hM'
              have hIdPos : 0 < id := by
                cases id with
                | zero => cases (hP.1 _ (mem_of_tagOf_some hT)).2.2 rfl
                | succ _ => exact Nat.zero_lt_succ _
              have hdLtId : d' < id := port0Inc_hasWire_lt hP hw'.symm hIdPos
              omega
            cases s with
            | zero => rfl
            | succ s1 =>
              cases s1 with
              | zero =>
                cases hT : tagOf g id with
                | some tg =>
                  simp only [hT]
                  cases tg with
                  | dupNeg => exact hStepDup hT
                  | _ => rfl
                | none => simp [hT]
              | succ s2 =>
                cases s2 with
                | zero =>
                  cases hT : tagOf g id with
                  | some tg =>
                    simp only [hT]
                    cases tg with
                    | dupNeg => exact hStepDup hT
                    | _ => rfl
                  | none => simp [hT]
                | succ _ => rfl

def shiftEnd (delta : Nat) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n s => .port (n + delta) s

private theorem lookup_append_left_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : ∀ p ∈ xs, p.1 ≠ k) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ a := (h (a, b) List.mem_cons_self).symm
    rw [beq_false_of_ne hne]
    exact ih fun p hp => h p (.tail _ hp)

private theorem lookup_append_right_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} {k : α} (h : ∀ p ∈ ys, p.1 ≠ k) :
    (xs ++ ys).lookup k = xs.lookup k := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.lookup]
    induction ys with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.lookup]
      have hne : k ≠ a := (h (a, b) List.mem_cons_self).symm
      rw [beq_false_of_ne hne]
      exact ih fun p hp => h p (.tail _ hp)
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup]
    by_cases hka : k = a
    · subst hka; simp
    · rw [beq_false_of_ne hka]; exact ih

private theorem lookup_map_add (xs : List (Nat × Nat)) (delta m : Nat) :
    (xs.map fun (k, d) => (k + delta, d)).lookup (m + delta) = xs.lookup m := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.lookup]
    by_cases hma : m = a
    · subst hma; simp
    · have hne : m + delta ≠ a + delta := by omega
      rw [beq_false_of_ne hma, beq_false_of_ne hne]; exact ih

private theorem idTerm_closed_u : idTerm.Closed := by
  simp [idTerm, Term.Closed, Term.Scoped]

private theorem appFnHeader_emit_closed (U : Term) (hU : U.Closed) :
    let b1 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
    (emit allLAPP [.fn] (.port 1 2) b1 U).2 = [] ∧
    (∀ z ∈ (appFnHeader U).nodes, z.1 < (appFnHeader U).next) ∧
    (appFnHeader U).next = (appFnHeader U).nodes.length ∧
    3 ≤ (appFnHeader U).next ∧
    (∀ w ∈ (appFnHeader U).wires,
      (∀ n s, w.1 = .port n s → n < (appFnHeader U).next ∧ (n = 1 → s ≠ 1)) ∧
      (∀ n s, w.2 = .port n s → n < (appFnHeader U).next ∧ (n = 1 → s ≠ 1))) := by
  let b1 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
  have hUses : (emit allLAPP [.fn] (.port 1 2) b1 U).2 = [] := by
    have hSc := (Compiler.emit_scoped U 0 allLAPP [.fn] (.port 1 2) b1).mpr hU
    cases he : (emit allLAPP [.fn] (.port 1 2) b1 U).2 with
    | nil => rfl
    | cons x _ => exact False.elim (Nat.not_lt_zero _ (hSc x (by simp [he])))
  have hInit1 : BuilderPort0Inc b1 := by
    refine ⟨rfl, by decide, ?_, ?_⟩
    · intro p hp
      simp only [b1, rootBuilder, Builder.cell, Builder.link, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
    · intro w hw
      simp only [b1, rootBuilder, Builder.cell, Builder.link, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h1 | h2
      · rw [h1]; dsimp only
        constructor
        · intro m k n ha hb _; cases ha; cases hb; decide
        · intro m k n hb ha hn; cases ha; omega
      · rw [h2]; dsimp only
        exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
  have hSink12 : ValidSink b1.next (.port 1 2) := ⟨by decide, fun h => by cases h⟩
  have hEmit := builderPort0Inc_emit [.fn] (.port 1 2) b1 U hInit1 hSink12
  have hGe3 : 3 ≤ (appFnHeader U).next := by
    cases U with
    | var i => simp [Term.Closed, Term.Scoped] at hU
    | lam b =>
      let b2 := (b1.cell .lam).link (.port 1 2) (.port 2 0)
      have hb2Inc : BuilderPort0Inc b2 :=
        (builderPort0Inc_cell_link hInit1 (tg := .lam) (by decide) hSink12).1
      have hV22 : ValidSink b2.next (.port 2 2) := ⟨by decide, fun h => by cases h⟩
      have hV21 : ValidSink b2.next (.port 2 1) := ⟨by decide, fun h => by cases h⟩
      have hB := builderPort0Inc_emit [.fn, .body] (.port 2 2) b2 b hb2Inc hV22
      have hT := builderPort0Inc_bindTreeAux _ _ (.port 2 1)
        (Compiler.binderSinks (emit allLAPP [.fn, .body] (.port 2 2) b2 b).2) (Nat.le_refl _)
        hB.1 (validSink_mono hB.2.1 hV21)
        (fun e he => by
          obtain ⟨⟨idx, ep⟩, hm, hEq⟩ := List.mem_filterMap.mp he
          cases idx with
          | zero => simp at hEq; subst hEq; exact hB.2.2 _ hm
          | succ _ => simp at hEq)
      have h3 : b2.next = 3 := rfl
      have hB2 : b2.next ≤ (emit allLAPP [.fn, .body] (.port 2 2) b2 b).1.next := hB.2.1
      have hT2 : (emit allLAPP [.fn, .body] (.port 2 2) b2 b).1.next ≤
          (bindTree (emit allLAPP [.fn, .body] (.port 2 2) b2 b).1 (.port 2 1)
            (Compiler.binderSinks (emit allLAPP [.fn, .body] (.port 2 2) b2 b).2)).next := hT.2
      change 3 ≤ (bindTree (emit allLAPP [.fn, .body] (.port 2 2) b2 b).1 (.port 2 1)
            (Compiler.binderSinks (emit allLAPP [.fn, .body] (.port 2 2) b2 b).2)).next
      omega
    | app f a =>
      let b2 := (b1.cell .lapp).link (.port 1 2) (.port 2 0)
      have hb2Inc : BuilderPort0Inc b2 :=
        (builderPort0Inc_cell_link hInit1 (tg := .lapp) (by decide) hSink12).1
      have hV22 : ValidSink b2.next (.port 2 2) := ⟨by decide, fun h => by cases h⟩
      have hV21 : ValidSink b2.next (.port 2 1) := ⟨by decide, fun h => by cases h⟩
      have hF := builderPort0Inc_emit [.fn, .fn] (.port 2 2) b2 f hb2Inc hV22
      have hA := builderPort0Inc_emit [.fn, .arg] (.port 2 1) (emit allLAPP [.fn, .fn] (.port 2 2) b2 f).1 a
        hF.1 (validSink_mono hF.2.1 hV21)
      have h3 : b2.next = 3 := rfl
      have hF2 : b2.next ≤ (emit allLAPP [.fn, .fn] (.port 2 2) b2 f).1.next := hF.2.1
      have hA2 : (emit allLAPP [.fn, .fn] (.port 2 2) b2 f).1.next ≤
          (emit allLAPP [.fn, .arg] (.port 2 1) (emit allLAPP [.fn, .fn] (.port 2 2) b2 f).1 a).1.next := hA.2.1
      change 3 ≤ (emit allLAPP [.fn, .arg] (.port 2 1) (emit allLAPP [.fn, .fn] (.port 2 2) b2 f).1 a).1.next
      omega
  have wfR := compileRoot_wellFormed allLAPP (.app U idTerm) ⟨hU, idTerm_closed_u⟩
  have hRNodes : (compileRoot allLAPP (.app U idTerm)).nodes =
      (((appFnHeader U).next, Tag.lam) :: (appFnHeader U).nodes).reverse := rfl
  have hRWires : (compileRoot allLAPP (.app U idTerm)).wires =
      ((.port (appFnHeader U).next 1, .port (appFnHeader U).next 2) ::
       (.port 1 1, .port (appFnHeader U).next 0) :: (appFnHeader U).wires).reverse := rfl
  have hNdW : (FanNativeWires.ends ((.port (appFnHeader U).next 1, .port (appFnHeader U).next 2) ::
      (.port 1 1, .port (appFnHeader U).next 0) :: (appFnHeader U).wires)).Nodup := by
    have hU' := ends_unique wfR
    rw [hRWires] at hU'
    have hRev : ∀ (ws : List Wire), (FanNativeWires.ends ws.reverse).Perm (FanNativeWires.ends ws) := by
      intro ws; induction ws with
      | nil => exact .nil
      | cons w tl ih =>
        simp only [List.reverse_cons, FanNativeWires.ends, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact (ih.append_right _).trans List.perm_append_comm
    exact (hRev _).nodup_iff.mp hU'
  have hWiresBound : ∀ w ∈ (appFnHeader U).wires,
      (∀ n s, w.1 = .port n s → n < (appFnHeader U).next ∧ (n = 1 → s ≠ 1)) ∧
      (∀ n s, w.2 = .port n s → n < (appFnHeader U).next ∧ (n = 1 → s ≠ 1)) := by
    intro w hw
    have hwR : w ∈ (compileRoot allLAPP (.app U idTerm)).wires := by
      rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hw)
    have hNot11 : Endpoint.port 1 1 ∉ FanNativeWires.ends (appFnHeader U).wires := by
      simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hNdW
      exact fun hm => hNdW.2.2.1 (.tail _ hm)
    have hNotB : ∀ s < 3, Endpoint.port (appFnHeader U).next s ∉ FanNativeWires.ends (appFnHeader U).wires := by
      intro s hs hm
      simp only [FanNativeWires.ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hNdW
      match s with
      | 0 => exact hNdW.2.2.2.1 hm
      | 1 => exact hNdW.1 (.tail _ (.tail _ (.tail _ hm)))
      | 2 => exact hNdW.2.1 (.tail _ (.tail _ hm))
      | _ + 3 => omega
    constructor <;> intro n s hEq
    · refine ⟨?_, fun hn hs => hNot11 (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq, hn, hs]⟩)⟩
      obtain ⟨tg, hm, hsl⟩ := (FanNativeWires.Regular.of_wellFormed wfR).declared (hEq ▸ FanNativeWires.end_of_wire (.inl hwR))
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hB | hInH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hB
        simp [Tag.aux] at hsl
        exact False.elim (hNotB s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact (hEmit.1.2.2.1 _ hInH).1
    · refine ⟨?_, fun hn hs => hNot11 (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq, hn, hs]⟩)⟩
      obtain ⟨tg, hm, hsl⟩ := (FanNativeWires.Regular.of_wellFormed wfR).declared (hEq ▸ FanNativeWires.end_of_wire (.inr hwR))
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hB | hInH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hB
        simp [Tag.aux] at hsl
        exact False.elim (hNotB s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact (hEmit.1.2.2.1 _ hInH).1
  exact ⟨hUses, fun z hz => (hEmit.1.2.2.1 z hz).1, hEmit.1.1, hGe3, hWiresBound⟩

/-- **Header `initialVarShifts` Exact Invariance (`initialVarShifts_app_header_eq`)**:
    For ANY closed wrapper `U`, ANY closed operand `t`, and ANY node `m < (appFnHeader U).next`,
    `initialVarShifts (compileRoot allLAPP (.app U t)) m` is IDENTICAL to
    `initialVarShifts (compileRoot allLAPP (.app U idTerm)) m`! -/
theorem initialVarShifts_app_header_eq {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {m : Nat} (hm : m < (appFnHeader U).next) :
    initialVarShifts (compileRoot allLAPP (.app U t)) m =
      initialVarShifts (compileRoot allLAPP (.app U idTerm)) m := by
  let B := (appFnHeader U).next
  let delta := B - 1
  let gS := compileRoot allLAPP (.app U t)
  let gR := compileRoot allLAPP (.app U idTerm)
  have hH := appFnHeader_emit_closed U hU
  have wfS := compileRoot_wellFormed allLAPP (.app U t) ⟨hU, ct⟩
  have wfR := compileRoot_wellFormed allLAPP (.app U idTerm) ⟨hU, idTerm_closed_u⟩
  have hPS := compileRoot_allLAPP_port0Inc (.app U t)
  have hPR := compileRoot_allLAPP_port0Inc (.app U idTerm)
  have ren : Relocation rootBuilder (appFnHeader U) (· + delta) (entryU delta) :=
    ⟨fun k => by change 1 + k + delta = B + k; omega,
     fun k s => by change entryU delta (.port (1 + k) s) = .port (B + k) s; simp [entryU]; omega⟩
  have hFrag := (Compiler.IdentityOperandEmission.emit_relocate ren (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) t (.port 0 0)).1
  obtain ⟨kt, nsT, wsT, hxT, hyT, xnT, ynT, xwT, ywT, idsT, endsT⟩ := hFrag
  have hSNodes : gS.nodes = (nsT.map (mapNode (· + delta)) ++ (appFnHeader U).nodes).reverse :=
    congrArg List.reverse ynT
  have hSWires : gS.wires = (wsT.map (mapWire (entryU delta)) ++ (appFnHeader U).wires).reverse :=
    congrArg List.reverse ywT
  have hRNodes : gR.nodes = ((B, Tag.lam) :: (appFnHeader U).nodes).reverse := rfl
  have hRWires : gR.wires = ((.port B 1, .port B 2) :: (.port 1 1, .port B 0) :: (appFnHeader U).wires).reverse := rfl
  have hSLen : gS.nodes.length = nsT.length + B := by
    rw [hSNodes, List.length_reverse, List.length_append, List.length_map, ← hH.2.2.1]
  have hRLen : gR.nodes.length = B + 1 := by
    rw [hRNodes, List.length_reverse, List.length_cons, ← hH.2.2.1]
  have hB1 : (1, Tag.lapp) ∈ (appFnHeader U).nodes ∧ (0, Tag.nfrcNeg) ∈ (appFnHeader U).nodes := by
    have ext := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U
    exact ⟨ext.nodes (by simp [rootBuilder, Builder.cell, Builder.link]),
           ext.nodes (by simp [rootBuilder, Builder.cell, Builder.link])⟩
  have hW01H : (.port 0 0, .port 1 0) ∈ (appFnHeader U).wires := by
    have ext := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U
    exact ext.wires (by simp [rootBuilder, Builder.cell, Builder.link])
  have hBGe3 : 3 ≤ B := hH.2.2.2.1
  have hSGeB : B ≤ gS.nodes.length := by omega
  have hTagEq : ∀ id, id < B → tagOf gS id = tagOf gR id := by
    intro id hid
    by_cases hMem : ∃ tg, (id, tg) ∈ (appFnHeader U).nodes
    · obtain ⟨tg, htg⟩ := hMem
      have hInS : (id, tg) ∈ gS.nodes := by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr htg
      have hInR : (id, tg) ∈ gR.nodes := by rw [hRNodes, List.mem_reverse, List.mem_cons]; exact .inr htg
      rw [tagOf_eq_some_of_mem wfS hInS, tagOf_eq_some_of_mem wfR hInR]
    · have hNoneS : tagOf gS id = none := by
        cases hT : tagOf gS id with
        | none => rfl
        | some tg =>
          have hmS := mem_of_tagOf_some hT
          rw [hSNodes, List.mem_reverse, List.mem_append] at hmS
          rcases hmS with hMap | hInH
          · obtain ⟨⟨k, _⟩, hk, hEq⟩ := List.mem_map.mp hMap
            have hkPos : 1 ≤ k := (idsT _ hk).1
            have hIdEq : k + delta = id := (Prod.mk.inj hEq).1
            omega
          · exact False.elim (hMem ⟨tg, hInH⟩)
      have hNoneR : tagOf gR id = none := by
        cases hT : tagOf gR id with
        | none => rfl
        | some tg =>
          have hmR := mem_of_tagOf_some hT
          rw [hRNodes, List.mem_reverse, List.mem_cons] at hmR
          rcases hmR with hEq | hInH
          · have := (Prod.mk.inj hEq).1; omega
          · exact False.elim (hMem ⟨tg, hInH⟩)
      rw [hNoneS, hNoneR]
  have hWireH : ∀ {id s}, id < B → (id = 1 → s ≠ 1) → ∀ ep,
      gR.HasWire (.port id s) ep →
      gS.HasWire (.port id s) ep ∧ (∀ k sl, ep = .port k sl → k < B ∧ (k = 1 → sl ≠ 1)) := by
    intro id s hid hNot11 ep hw
    have hwInH : (.port id s, ep) ∈ (appFnHeader U).wires ∨ (ep, .port id s) ∈ (appFnHeader U).wires := by
      rcases hw with h1 | h2
      · rw [hRWires, List.mem_reverse, List.mem_cons, List.mem_cons] at h1
        rcases h1 with hL | hS | hH'
        · have := (Prod.mk.inj hL).1; cases this; omega
        · have := (Prod.mk.inj hS).1; cases this; exact False.elim (hNot11 rfl rfl)
        · exact .inl hH'
      · rw [hRWires, List.mem_reverse, List.mem_cons, List.mem_cons] at h2
        rcases h2 with hL | hS | hH'
        · have := (Prod.mk.inj hL).2; cases this; omega
        · have := (Prod.mk.inj hS).2; cases this; omega
        · exact .inr hH'
    rcases hwInH with h1 | h2
    · refine ⟨.inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr h1),
        fun k sl hEq => (hH.2.2.2.2 _ h1).2 k sl hEq⟩
    · refine ⟨.inr (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr h2),
        fun k sl hEq => (hH.2.2.2.2 _ h2).1 k sl hEq⟩
  have hWireH_symm : ∀ {id s}, id < B → (id = 1 → s ≠ 1) → ∀ ep,
      gS.HasWire (.port id s) ep → gR.HasWire (.port id s) ep := by
    intro id s hid hNot11 ep hw
    have hEntryNot : ∀ w ∈ wsT,
        entryU delta w.1 ≠ .port id s ∧ entryU delta w.2 ≠ .port id s := by
      intro w hwT
      have hEndCheck : ∀ e, InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
          entryU delta e ≠ .port id s := by
        intro e he hEq
        rcases he with rfl | ⟨i, sl, rfl, lo, _⟩
        · simp [entryU] at hEq; exact hNot11 hEq.1.symm hEq.2.symm
        · have hiPos : 1 ≤ i := lo
          cases i with
          | zero => omega
          | succ i' => simp [entryU] at hEq; omega
      exact ⟨hEndCheck w.1 (endsT w hwT).1, hEndCheck w.2 (endsT w hwT).2⟩
    rcases hw with h1 | h2
    · rw [hSWires, List.mem_reverse, List.mem_append] at h1
      rcases h1 with hMap | hH'
      · obtain ⟨w, hwT, hEq⟩ := List.mem_map.mp hMap
        exact False.elim ((hEntryNot w hwT).1 (Prod.mk.inj hEq).1)
      · exact .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hH'))
    · rw [hSWires, List.mem_reverse, List.mem_append] at h2
      rcases h2 with hMap | hH'
      · obtain ⟨w, hwT, hEq⟩ := List.mem_map.mp hMap
        exact False.elim ((hEntryNot w hwT).2 (Prod.mk.inj hEq).2)
      · exact .inr (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hH'))
  have hMateEq : ∀ {id s}, id < B → (id = 1 → s ≠ 1) →
      mateOf gS (.port id s) = mateOf gR (.port id s) ∧
      (∀ ep, mateOf gR (.port id s) = some ep → ∀ k sl, ep = .port k sl → k < B ∧ (k = 1 → sl ≠ 1)) := by
    intro id s hid hNot11
    cases hMR : mateOf gR (.port id s) with
    | some ep =>
      obtain ⟨hwS, hBnd⟩ := hWireH hid hNot11 ep (hasWire_of_mateOf_some hMR)
      exact ⟨mateOf_eq_some_of_hasWire wfS hwS, fun ep' hEq => by cases hEq; exact hBnd⟩
    | none =>
      refine ⟨?_, fun _ h => by cases h⟩
      cases hMS : mateOf gS (.port id s) with
      | none => rfl
      | some ep =>
        have hwR := hWireH_symm hid hNot11 ep (hasWire_of_mateOf_some hMS)
        rw [mateOf_eq_some_of_hasWire wfR hwR] at hMR; cases hMR
  let P_U : Nat → Prop := fun id => 1 < id ∧ id < B
  have hCD_U_eq : collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2) =
      collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2) := by
    let F := max gS.nodes.length gR.nodes.length
    have hPS' : Port0Increasing gS := hPS
    have hPR' : Port0Increasing gR := hPR
    have hFS : collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2) = collectDepths gS F 0 (.port 1 2) :=
      collectDepths_fuel_indep hPS' (by omega) (by omega) (by omega)
    have hFR : collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2) = collectDepths gR F 0 (.port 1 2) :=
      collectDepths_fuel_indep hPR' (by omega) (by omega) (by omega)
    rw [hFS, hFR]
    have hGen : ∀ (f d id s : Nat), ((id = 1 ∧ s = 2) ∨ P_U id) →
        collectDepths gS f d (.port id s) = collectDepths gR f d (.port id s) := by
      intro f; induction f with
      | zero => intros; rfl
      | succ f ih =>
        intro d id s hC
        simp only [collectDepths]
        have hNot11 : id = 1 → s ≠ 1 := by
          rcases hC with ⟨rfl, rfl⟩ | hP
          · intro _; decide
          · intro h1; omega
        have hLtB : id < B := by
          rcases hC with ⟨rfl, _⟩ | hP
          · omega
          · exact hP.2
        have hM := hMateEq hLtB hNot11
        rw [hM.1]
        cases hMR : mateOf gR (.port id s) with
        | none => rfl
        | some ep =>
          cases ep with
          | pin _ => rfl
          | port k sl =>
            dsimp only
            have hkB := (hM.2 _ hMR k sl rfl).1
            rw [hTagEq k hkB]
            cases hT : tagOf gR k with
            | none => rfl
            | some tg =>
              have hNotApp : tg ≠ .app := (hPR.1 _ (mem_of_tagOf_some hT)).2.1
              have hZero := (hPR.1 _ (mem_of_tagOf_some hT)).2.2
              cases tg with
              | app => exact False.elim (hNotApp rfl)
              | lam =>
                cases sl with
                | zero =>
                  have hkGt1 : 1 < k := by
                    cases k with
                    | zero => cases hZero rfl
                    | succ k' =>
                      cases k' with
                      | zero =>
                        have h1 := tagOf_eq_some_of_mem wfR (by rw [hRNodes, List.mem_reverse, List.mem_cons]; exact .inr hB1.1)
                        rw [h1] at hT; cases hT
                      | succ _ => omega
                  rw [ih (d + 1) k 2 (.inr ⟨hkGt1, hkB⟩)]
                | succ _ => rfl
              | lapp =>
                cases sl with
                | zero =>
                  have hkGt1 : 1 < k := by
                    cases k with
                    | zero => cases hZero rfl
                    | succ k' =>
                      cases k' with
                      | zero =>
                        have hW := hasWire_of_mateOf_some hMR
                        have hW01 : gR.HasWire (.port 0 0) (.port 1 0) :=
                          .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hW01H))
                        have hEq0 := unique_mate (ends_unique wfR) hW.symm hW01.symm
                        have hid0 : id = 0 := (Endpoint.port.inj hEq0).1
                        rcases hC with ⟨rfl, _⟩ | hP <;> omega
                      | succ _ => omega
                  rw [ih d k 2 (.inr ⟨hkGt1, hkB⟩), ih d k 1 (.inr ⟨hkGt1, hkB⟩)]
                | succ _ => rfl
              | _ => rfl
    exact hGen F 0 1 2 (.inl ⟨rfl, rfl⟩)
  have hCD_arg_geB : ∀ (g : Net Tag), Port0Increasing g →
      (∀ id s k sl, B ≤ id → g.HasWire (.port id s) (.port k sl) →
        (tagOf g k = some .lam ∨ tagOf g k = some .lapp) → sl = 0 → B ≤ k) →
      (∀ k sl, mateOf g (.port 1 1) = some (.port k sl) →
        (tagOf g k = some .lam ∨ tagOf g k = some .lapp) → sl = 0 → B ≤ k) →
      ∀ fuel depth,
        (∀ p ∈ (collectDepths g fuel depth (.port 1 1)).1, B ≤ p.1) ∧
        (∀ p ∈ (collectDepths g fuel depth (.port 1 1)).2, B ≤ p.1) := by
    intro g hPg hStep hFirst fuel depth
    have hGeAux : ∀ f d id s, B ≤ id →
        (∀ p ∈ (collectDepths g f d (.port id s)).1, B ≤ p.1) ∧
        (∀ p ∈ (collectDepths g f d (.port id s)).2, B ≤ p.1) := by
      intro f; induction f with
      | zero => intros; simp [collectDepths]
      | succ f ih =>
        intro d id s hid
        simp only [collectDepths]
        cases hM : mateOf g (.port id s) with
        | none => simp
        | some ep =>
          cases ep with
          | pin _ => simp
          | port k sl =>
            dsimp only
            cases hT : tagOf g k with
            | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
            | some tg =>
              have hNotApp : tg ≠ .app := (hPg.1 _ (mem_of_tagOf_some hT)).2.1
              cases tg with
              | app => exact False.elim (hNotApp rfl)
              | lam =>
                cases sl with
                | zero =>
                  have hk : B ≤ k := hStep id s k 0 hid (hasWire_of_mateOf_some hM) (.inl hT) rfl
                  have hRec := ih (d + 1) k 2 hk
                  exact ⟨(fun p hp => by rcases List.mem_cons.mp hp with rfl | htl; exact hk; exact hRec.1 p htl), hRec.2⟩
                | succ _ => simp
              | lapp =>
                cases sl with
                | zero =>
                  have hk : B ≤ k := hStep id s k 0 hid (hasWire_of_mateOf_some hM) (.inr hT) rfl
                  have hRec2 := ih d k 2 hk
                  have hRec1 := ih d k 1 hk
                  refine ⟨(fun p hp => by rcases List.mem_append.mp hp with h2 | h1; exact hRec2.1 p h2; exact hRec1.1 p h1),
                    (fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | htl
                      · exact hk
                      · rcases List.mem_append.mp htl with h2 | h1; exact hRec2.2 p h2; exact hRec1.2 p h1)⟩
                | succ _ => simp
              | _ => simp
    cases fuel with
    | zero => simp [collectDepths]
    | succ f =>
      simp only [collectDepths]
      cases hM : mateOf g (.port 1 1) with
      | none => simp
      | some ep =>
        cases ep with
        | pin _ => simp
        | port k sl =>
          dsimp only
          cases hT : tagOf g k with
          | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | some tg =>
            have hNotApp : tg ≠ .app := (hPg.1 _ (mem_of_tagOf_some hT)).2.1
            cases tg with
            | app => exact False.elim (hNotApp rfl)
            | lam =>
              cases sl with
              | zero =>
                have hk : B ≤ k := hFirst k 0 hM (.inl hT) rfl
                have hRec := hGeAux f (depth + 1) k 2 hk
                exact ⟨(fun p hp => by rcases List.mem_cons.mp hp with rfl | htl; exact hk; exact hRec.1 p htl), hRec.2⟩
              | succ _ => simp
            | lapp =>
              cases sl with
              | zero =>
                have hk : B ≤ k := hFirst k 0 hM (.inr hT) rfl
                have hRec2 := hGeAux f depth k 2 hk
                have hRec1 := hGeAux f depth k 1 hk
                refine ⟨(fun p hp => by rcases List.mem_append.mp hp with h2 | h1; exact hRec2.1 p h2; exact hRec1.1 p h1),
                  (fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | htl
                    · exact hk
                    · rcases List.mem_append.mp htl with h2 | h1; exact hRec2.2 p h2; exact hRec1.2 p h1)⟩
              | succ _ => simp
            | _ => simp
  have hStepGeB : ∀ (g : Net Tag), Port0Increasing g →
      ∀ id s k sl, B ≤ id → g.HasWire (.port id s) (.port k sl) →
        (tagOf g k = some .lam ∨ tagOf g k = some .lapp) → sl = 0 → B ≤ k := by
    intro g hPg id s k sl hid hw hT hsl
    subst hsl
    have hkPos : 0 < k := by
      cases k with
      | zero => rcases hT with h1 | h1 <;> cases (hPg.1 _ (mem_of_tagOf_some h1)).2.2 rfl
      | succ _ => exact Nat.zero_lt_succ _
    have hLt := port0Inc_hasWire_lt hPg hw hkPos
    omega
  have hFirstS : ∀ k sl, mateOf gS (.port 1 1) = some (.port k sl) →
      (tagOf gS k = some .lam ∨ tagOf gS k = some .lapp) → sl = 0 → B ≤ k := by
    intro k sl hM _ _
    have hw := hasWire_of_mateOf_some hM
    rcases hw with h1 | h2
    · rw [hSWires, List.mem_reverse, List.mem_append] at h1
      rcases h1 with hMap | hH'
      · obtain ⟨w, hwT, hEq⟩ := List.mem_map.mp hMap
        obtain ⟨_, h2Eq⟩ := Prod.mk.inj hEq
        rcases (endsT w hwT).2 with h0 | ⟨i, s', hW2, lo, _⟩
        · rw [h0] at h2Eq; simp [entryU] at h2Eq
          exact False.elim (no_loop (ends_unique wfS) (by simpa [← h2Eq] using hasWire_of_mateOf_some hM))
        · rw [hW2] at h2Eq
          cases i with
          | zero =>
            have h1 : 1 ≤ (0 : Nat) := lo
            omega
          | succ i' => simp [entryU] at h2Eq; have := h2Eq.1; omega
      · exact False.elim ((hH.2.2.2.2 _ hH').1 1 1 rfl |>.2 rfl rfl)
    · rw [hSWires, List.mem_reverse, List.mem_append] at h2
      rcases h2 with hMap | hH'
      · obtain ⟨w, hwT, hEq⟩ := List.mem_map.mp hMap
        obtain ⟨h1Eq, _⟩ := Prod.mk.inj hEq
        rcases (endsT w hwT).1 with h0 | ⟨i, s', hW1, lo, _⟩
        · rw [h0] at h1Eq; simp [entryU] at h1Eq
          exact False.elim (no_loop (ends_unique wfS) (by simpa [← h1Eq] using hasWire_of_mateOf_some hM))
        · rw [hW1] at h1Eq
          cases i with
          | zero =>
            have h1 : 1 ≤ (0 : Nat) := lo
            omega
          | succ i' => simp [entryU] at h1Eq; have := h1Eq.1; omega
      · exact False.elim ((hH.2.2.2.2 _ hH').2 1 1 rfl |>.2 rfl rfl)
  have hFirstR : ∀ k sl, mateOf gR (.port 1 1) = some (.port k sl) →
      (tagOf gR k = some .lam ∨ tagOf gR k = some .lapp) → sl = 0 → B ≤ k := by
    intro k sl hM _ _
    have hW1B : gR.HasWire (.port 1 1) (.port B 0) :=
      .inl (by rw [hRWires, List.mem_reverse]; exact .tail _ List.mem_cons_self)
    have hEq := Option.some.inj (hM.symm.trans (mateOf_eq_some_of_hasWire wfR hW1B))
    have := (Endpoint.port.inj hEq).1; omega
  have hGeS := hCD_arg_geB gS hPS (hStepGeB gS hPS) hFirstS (gS.nodes.length - 1) 0
  have hGeR := hCD_arg_geB gR hPR (hStepGeB gR hPR) hFirstR (gR.nodes.length - 1) 0
  have hM0S : mateOf gS (.port 0 0) = some (.port 1 0) :=
    mateOf_eq_some_of_hasWire wfS (.inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hW01H))
  have hM0R : mateOf gR (.port 0 0) = some (.port 1 0) :=
    mateOf_eq_some_of_hasWire wfR (.inl (by rw [hRWires, List.mem_reverse]; exact .tail _ (.tail _ hW01H)))
  have hT1S : tagOf gS 1 = some .lapp :=
    tagOf_eq_some_of_mem wfS (by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr hB1.1)
  have hT1R : tagOf gR 1 = some .lapp :=
    tagOf_eq_some_of_mem wfR (by rw [hRNodes, List.mem_reverse, List.mem_cons]; exact .inr hB1.1)
  have hCDS : collectDepths gS gS.nodes.length 0 (.port 0 0) =
      ((collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).1 ++ (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)).1,
       (1, 0) :: ((collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).2 ++ (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)).2)) := by
    have hAux : ∀ k, gS.nodes.length = k + 1 →
        collectDepths gS (k + 1) 0 (.port 0 0) =
          ((collectDepths gS k 0 (.port 1 2)).1 ++ (collectDepths gS k 0 (.port 1 1)).1,
           (1, 0) :: ((collectDepths gS k 0 (.port 1 2)).2 ++ (collectDepths gS k 0 (.port 1 1)).2)) := by
      intro k _; simp [collectDepths, hM0S, hT1S]
    have hEq : gS.nodes.length = (gS.nodes.length - 1) + 1 := by omega
    have hRes := hAux (gS.nodes.length - 1) hEq
    rwa [← hEq] at hRes
  have hCDR : collectDepths gR gR.nodes.length 0 (.port 0 0) =
      ((collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2)).1 ++ (collectDepths gR (gR.nodes.length - 1) 0 (.port 1 1)).1,
       (1, 0) :: ((collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2)).2 ++ (collectDepths gR (gR.nodes.length - 1) 0 (.port 1 1)).2)) := by
    have hAux : ∀ k, gR.nodes.length = k + 1 →
        collectDepths gR (k + 1) 0 (.port 0 0) =
          ((collectDepths gR k 0 (.port 1 2)).1 ++ (collectDepths gR k 0 (.port 1 1)).1,
           (1, 0) :: ((collectDepths gR k 0 (.port 1 2)).2 ++ (collectDepths gR k 0 (.port 1 1)).2)) := by
      intro k _; simp [collectDepths, hM0R, hT1R]
    have hEq : gR.nodes.length = (gR.nodes.length - 1) + 1 := by omega
    have hRes := hAux (gR.nodes.length - 1) hEq
    rwa [← hEq] at hRes
  change initialVarShifts gS m = initialVarShifts gR m
  unfold initialVarShifts
  dsimp only
  rw [hCDS, hCDR]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [List.lookup, beq_self_eq_true, hT1S, hT1R]
    have hZeroShift : ∀ (g : Net Tag) (f : Nat) (lams : List (Nat × Nat)) (ep : Endpoint),
        (match climbToLam g f ep with
         | none => 0
         | some lamId => match lams.lookup lamId with | none => 0 | some bd => 0 - bd) = 0 := by
      intro g f lams ep
      cases climbToLam g f ep with
      | none => rfl
      | some lamId =>
        dsimp only
        cases lams.lookup lamId with | none => rfl | some bd => exact Nat.zero_sub bd
    exact Prod.ext
      ((hZeroShift gS _ _ _).trans (hZeroShift gR _ _ _).symm)
      ((hZeroShift gS _ _ _).trans (hZeroShift gR _ _ _).symm)
  · simp only [List.lookup, beq_false_of_ne hm1]
    rw [lookup_append_right_of_not_mem (fun p hp => by have := hGeS.2 p hp; omega),
        lookup_append_right_of_not_mem (fun p hp => by have := hGeR.2 p hp; omega),
        hCD_U_eq, hTagEq m hm]
    cases hLu : (collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2)).2.lookup m with
    | none => rfl
    | some d =>
      have hClimbEq : ∀ s, climbToLam gS gS.nodes.length (.port m s) = climbToLam gR gR.nodes.length (.port m s) ∧
          (∀ lamId, climbToLam gR gR.nodes.length (.port m s) = some lamId → lamId < B) := by
        intro s
        have hNot11 : m = 1 → s ≠ 1 := fun h => False.elim (hm1 h)
        have hStartS : ∀ d' sl, mateOf gS (.port m s) = some (.port d' sl) → tagOf gS d' = some .dupNeg → d' < B := by
          intro d' sl hMS _
          have hM := hMateEq hm hNot11
          rw [hM.1] at hMS
          exact (hM.2 _ hMS d' sl rfl).1
        have hStartR : ∀ d' sl, mateOf gR (.port m s) = some (.port d' sl) → tagOf gR d' = some .dupNeg → d' < B := by
          intro d' sl hMR _
          exact ((hMateEq hm hNot11).2 _ hMR d' sl rfl).1
        have hSGeB1 : B + 1 ≤ gS.nodes.length := by
          have hTNonEmpty : 1 ≤ nsT.length := by
            cases t with
            | var _ => simp [Term.Closed, Term.Scoped] at ct
            | lam b =>
              have hPos : rootBuilder.next < (emit allLAPP [] (.port 0 0) rootBuilder (.lam b)).1.next := by
                have hB0 : BuilderPort0Inc rootBuilder := by
                  refine ⟨rfl, by decide, ?_, ?_⟩
                  · intro p hp; simp only [rootBuilder, List.mem_singleton] at hp; subst hp; decide
                  · intro w hw; simp only [rootBuilder, List.mem_singleton] at hw; subst hw
                    exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
                let b2 := (rootBuilder.cell .lam).link (.port 0 0) (.port 1 0)
                have hSink00 : ValidSink rootBuilder.next (.port 0 0) := ⟨by decide, fun _ => rfl⟩
                have hb2 : BuilderPort0Inc b2 :=
                  (builderPort0Inc_cell_link hB0 (tg := .lam) (by decide) hSink00).1
                have hB' := builderPort0Inc_emit [.body] (.port 1 2) b2 b hb2 ⟨by decide, fun h => by cases h⟩
                have hT' := builderPort0Inc_bindTreeAux _ _ (.port 1 1)
                  (Compiler.binderSinks (emit allLAPP [.body] (.port 1 2) b2 b).2) (Nat.le_refl _)
                  hB'.1 (validSink_mono hB'.2.1 ⟨by decide, fun h => by cases h⟩)
                  (fun e he => by
                    obtain ⟨⟨idx, ep⟩, hmem, hEq⟩ := List.mem_filterMap.mp he
                    cases idx with
                    | zero => simp at hEq; subst hEq; exact hB'.2.2 _ hmem
                    | succ _ => simp at hEq)
                have h1 : b2.next = 2 := rfl
                have h2 : b2.next ≤ (emit allLAPP [.body] (.port 1 2) b2 b).1.next := hB'.2.1
                have h3 : (emit allLAPP [.body] (.port 1 2) b2 b).1.next ≤
                    (bindTree (emit allLAPP [.body] (.port 1 2) b2 b).1 (.port 1 1)
                      (Compiler.binderSinks (emit allLAPP [.body] (.port 1 2) b2 b).2)).next := hT'.2
                change 1 < (bindTree (emit allLAPP [.body] (.port 1 2) b2 b).1 (.port 1 1)
                  (Compiler.binderSinks (emit allLAPP [.body] (.port 1 2) b2 b).2)).next
                omega
              have hLenEq : (emit allLAPP [] (.port 0 0) rootBuilder (.lam b)).1.next = nsT.length + 1 := by
                have hB0 : BuilderPort0Inc rootBuilder := by
                  refine ⟨rfl, by decide, ?_, ?_⟩
                  · intro p hp; simp only [rootBuilder, List.mem_singleton] at hp; subst hp; decide
                  · intro w hw; simp only [rootBuilder, List.mem_singleton] at hw; subst hw
                    exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
                have hE := (builderPort0Inc_emit [] (.port 0 0) rootBuilder (.lam b) hB0 ⟨by decide, fun _ => rfl⟩).1.1
                rw [hE, xnT, List.length_append]; rfl
              have hR1 : rootBuilder.next = 1 := rfl
              omega
            | app f a =>
              have hPos : rootBuilder.next < (emit allLAPP [] (.port 0 0) rootBuilder (.app f a)).1.next := by
                have hB0 : BuilderPort0Inc rootBuilder := by
                  refine ⟨rfl, by decide, ?_, ?_⟩
                  · intro p hp; simp only [rootBuilder, List.mem_singleton] at hp; subst hp; decide
                  · intro w hw; simp only [rootBuilder, List.mem_singleton] at hw; subst hw
                    exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
                let b2 := (rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)
                have hSink00 : ValidSink rootBuilder.next (.port 0 0) := ⟨by decide, fun _ => rfl⟩
                have hb2 : BuilderPort0Inc b2 :=
                  (builderPort0Inc_cell_link hB0 (tg := .lapp) (by decide) hSink00).1
                have hV12 : ValidSink b2.next (.port 1 2) := ⟨by decide, fun h => by cases h⟩
                have hV11 : ValidSink b2.next (.port 1 1) := ⟨by decide, fun h => by cases h⟩
                have hF' := builderPort0Inc_emit [.fn] (.port 1 2) b2 f hb2 hV12
                have hA' := builderPort0Inc_emit [.arg] (.port 1 1) (emit allLAPP [.fn] (.port 1 2) b2 f).1 a hF'.1 (validSink_mono hF'.2.1 hV11)
                have h1 : b2.next = 2 := rfl
                have h2 : b2.next ≤ (emit allLAPP [.fn] (.port 1 2) b2 f).1.next := hF'.2.1
                have h3 : (emit allLAPP [.fn] (.port 1 2) b2 f).1.next ≤
                    (emit allLAPP [.arg] (.port 1 1) (emit allLAPP [.fn] (.port 1 2) b2 f).1 a).1.next := hA'.2.1
                change 1 < (emit allLAPP [.arg] (.port 1 1) (emit allLAPP [.fn] (.port 1 2) b2 f).1 a).1.next
                omega
              have hLenEq : (emit allLAPP [] (.port 0 0) rootBuilder (.app f a)).1.next = nsT.length + 1 := by
                have hB0 : BuilderPort0Inc rootBuilder := by
                  refine ⟨rfl, by decide, ?_, ?_⟩
                  · intro p hp; simp only [rootBuilder, List.mem_singleton] at hp; subst hp; decide
                  · intro w hw; simp only [rootBuilder, List.mem_singleton] at hw; subst hw
                    exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
                have hE := (builderPort0Inc_emit [] (.port 0 0) rootBuilder (.app f a) hB0 ⟨by decide, fun _ => rfl⟩).1.1
                rw [hE, xnT, List.length_append]; rfl
              have hR1 : rootBuilder.next = 1 := rfl
              omega
          omega
        have hFS : climbToLam gS gS.nodes.length (.port m s) = climbToLam gS (B + 1) (.port m s) :=
          climbToLam_fuel_indep hPS hStartS hSGeB1 (Nat.le_refl _)
        have hFR : climbToLam gR gR.nodes.length (.port m s) = climbToLam gR (B + 1) (.port m s) :=
          climbToLam_fuel_indep hPR hStartR (by omega) (Nat.le_refl _)
        rw [hFS, hFR]
        have hGenC : ∀ (f id sl : Nat), id < B → (id = 1 → sl ≠ 1) →
            climbToLam gS f (.port id sl) = climbToLam gR f (.port id sl) ∧
            (∀ lamId, climbToLam gR f (.port id sl) = some lamId → lamId < B) := by
          intro f; induction f with
          | zero => intro _ _ _ _; exact ⟨rfl, fun _ h => by cases h⟩
          | succ f ih =>
            intro id sl hid hN11
            simp only [climbToLam]
            have hM := hMateEq hid hN11
            rw [hM.1]
            cases hMR : mateOf gR (.port id sl) with
            | none => exact ⟨rfl, fun _ h => by cases h⟩
            | some ep =>
              cases ep with
              | pin _ => exact ⟨rfl, fun _ h => by cases h⟩
              | port k sk =>
                have hkB := (hM.2 _ hMR k sk rfl).1
                cases sk with
                | zero => exact ⟨rfl, fun _ h => by cases h⟩
                | succ sk1 =>
                  cases sk1 with
                  | zero =>
                    dsimp only
                    rw [hTagEq k hkB]
                    cases hT : tagOf gR k with
                    | none => exact ⟨rfl, fun _ h => by cases h⟩
                    | some tg =>
                      cases tg with
                      | lam => exact ⟨rfl, fun lamId h => by cases h; exact hkB⟩
                      | dupNeg => exact ih k 0 hkB (fun _ => by decide)
                      | _ => exact ⟨rfl, fun _ h => by cases h⟩
                  | succ sk2 =>
                    cases sk2 with
                    | zero =>
                      dsimp only
                      rw [hTagEq k hkB]
                      cases hT : tagOf gR k with
                      | none => exact ⟨rfl, fun _ h => by cases h⟩
                      | some tg =>
                        cases tg with
                        | dupNeg => exact ih k 0 hkB (fun _ => by decide)
                        | _ => exact ⟨rfl, fun _ h => by cases h⟩
                    | succ _ => exact ⟨rfl, fun _ h => by cases h⟩
        exact hGenC (B + 1) m s hm hNot11
      have hShiftEq : ∀ s,
          (match climbToLam gS gS.nodes.length (.port m s) with
           | none => 0
           | some lamId =>
             match ((collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2)).1 ++
                    (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)).1).lookup lamId with
             | none => 0 | some bd => d - bd) =
          (match climbToLam gR gR.nodes.length (.port m s) with
           | none => 0
           | some lamId =>
             match ((collectDepths gR (gR.nodes.length - 1) 0 (.port 1 2)).1 ++
                    (collectDepths gR (gR.nodes.length - 1) 0 (.port 1 1)).1).lookup lamId with
             | none => 0 | some bd => d - bd) := by
        intro s
        have hc := hClimbEq s
        rw [hc.1]
        cases hCL : climbToLam gR gR.nodes.length (.port m s) with
        | none => rfl
        | some lamId =>
          have hLamLt : lamId < B := hc.2 lamId hCL
          dsimp only
          rw [lookup_append_right_of_not_mem (fun p hp => by have := hGeS.1 p hp; omega),
              lookup_append_right_of_not_mem (fun p hp => by have := hGeR.1 p hp; omega)]
      cases tagOf gR m with
      | none => rfl
      | some tg =>
        cases tg with
        | lapp => exact Prod.ext (hShiftEq 1) (hShiftEq 2)
        | app  => exact Prod.ext (hShiftEq 1) (hShiftEq 0)
        | _ => rfl

/-- **Operand `initialVarShifts` Exact Relocation Invariance (`initialVarShifts_app_arg_shift`)**:
    For ANY closed wrapper `U`, ANY closed operand `t`, and ANY non-root node `m > 0` of `t`,
    `initialVarShifts (compileRoot allLAPP (.app U t)) (m + ((appFnHeader U).next - 1))`
    is IDENTICAL to `initialVarShifts (compileRoot allLAPP t) m`! -/
theorem initialVarShifts_app_arg_shift {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {m : Nat} (hmPos : 0 < m) :
    initialVarShifts (compileRoot allLAPP (.app U t)) (m + ((appFnHeader U).next - 1)) =
      initialVarShifts (compileRoot allLAPP t) m := by
  let B := (appFnHeader U).next
  let delta := B - 1
  let gS := compileRoot allLAPP (.app U t)
  let gT := compileRoot allLAPP t
  have hH := appFnHeader_emit_closed U hU
  have hBGe3 : 3 ≤ B := hH.2.2.2.1
  have wfS := compileRoot_wellFormed allLAPP (.app U t) ⟨hU, ct⟩
  have wfT := compileRoot_wellFormed allLAPP t ct
  have hPS : Port0Increasing gS := compileRoot_allLAPP_port0Inc (.app U t)
  have hPT : Port0Increasing gT := compileRoot_allLAPP_port0Inc t
  have ren : Relocation rootBuilder (appFnHeader U) (· + delta) (entryU delta) :=
    ⟨fun k => by change 1 + k + delta = B + k; omega,
     fun k s => by change entryU delta (.port (1 + k) s) = .port (B + k) s; simp [entryU]; omega⟩
  have hFrag := (Compiler.IdentityOperandEmission.emit_relocate ren (A := allLAPP) (B := allLAPP)
    (p := []) (q := [.arg]) (fun _ => rfl) t (.port 0 0)).1
  obtain ⟨kt, nsT, wsT, hxT, hyT, xnT, ynT, xwT, ywT, idsT, endsT⟩ := hFrag
  have hTNodes : gT.nodes = (nsT ++ rootBuilder.nodes).reverse := congrArg List.reverse xnT
  have hTWires : gT.wires = (wsT ++ rootBuilder.wires).reverse := congrArg List.reverse xwT
  have hSNodes : gS.nodes = (nsT.map (mapNode (· + delta)) ++ (appFnHeader U).nodes).reverse :=
    congrArg List.reverse ynT
  have hSWires : gS.wires = (wsT.map (mapWire (entryU delta)) ++ (appFnHeader U).wires).reverse :=
    congrArg List.reverse ywT
  have hSLen : gS.nodes.length = nsT.length + B := by
    rw [hSNodes, List.length_reverse, List.length_append, List.length_map, ← hH.2.2.1]
  have hTLen : gT.nodes.length = nsT.length + 1 := by
    rw [hTNodes, List.length_reverse, List.length_append]; rfl
  have hB1 : (1, Tag.lapp) ∈ (appFnHeader U).nodes ∧ (0, Tag.nfrcNeg) ∈ (appFnHeader U).nodes := by
    have ext := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U
    exact ⟨ext.nodes (by simp [rootBuilder, Builder.cell, Builder.link]),
           ext.nodes (by simp [rootBuilder, Builder.cell, Builder.link])⟩
  have hW01H : (.port 0 0, .port 1 0) ∈ (appFnHeader U).wires := by
    have ext := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
      ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U
    exact ext.wires (by simp [rootBuilder, Builder.cell, Builder.link])
  have hTagShift : ∀ id, 0 < id → tagOf gS (id + delta) = tagOf gT id := by
    intro id hid
    by_cases hMem : ∃ tg, (id, tg) ∈ nsT
    · obtain ⟨tg, htg⟩ := hMem
      have hInT : (id, tg) ∈ gT.nodes := by rw [hTNodes, List.mem_reverse, List.mem_append]; exact .inl htg
      have hInS : (id + delta, tg) ∈ gS.nodes := by
        rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(id, tg), htg, rfl⟩)
      rw [tagOf_eq_some_of_mem wfS hInS, tagOf_eq_some_of_mem wfT hInT]
    · have hNoneT : tagOf gT id = none := by
        cases hT : tagOf gT id with
        | none => rfl
        | some tg =>
          have hmT := mem_of_tagOf_some hT
          rw [hTNodes, List.mem_reverse, List.mem_append] at hmT
          rcases hmT with hIn | hR
          · exact False.elim (hMem ⟨tg, hIn⟩)
          · simp [rootBuilder] at hR; omega
      have hNoneS : tagOf gS (id + delta) = none := by
        cases hT : tagOf gS (id + delta) with
        | none => rfl
        | some tg =>
          have hmS := mem_of_tagOf_some hT
          rw [hSNodes, List.mem_reverse, List.mem_append] at hmS
          rcases hmS with hMap | hH'
          · obtain ⟨⟨k, tg'⟩, hk, hEq⟩ := List.mem_map.mp hMap
            obtain ⟨hK, rfl⟩ := Prod.mk.inj hEq
            have hK' : k + delta = id + delta := hK
            have : k = id := by omega
            subst this; exact False.elim (hMem ⟨tg', hk⟩)
          · have := hH.2.1 _ hH'; omega
      rw [hNoneS, hNoneT]
  -- Wire correspondence between wsT in gT and mapped wsT in gS!
  have hEntryInj : ∀ e₁ e₂,
      InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e₁ →
      InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e₂ →
      entryU delta e₁ = entryU delta e₂ → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hEq
    rcases h1 with rfl | ⟨i₁, s₁, rfl, lo₁, _⟩
    · rcases h2 with rfl | ⟨i₂, s₂, rfl, lo₂, _⟩
      · rfl
      · cases i₂ with
        | zero => have : 1 ≤ (0 : Nat) := lo₂; omega
        | succ i₂' => simp [entryU] at hEq; omega
    · rcases h2 with rfl | ⟨i₂, s₂, rfl, lo₂, _⟩
      · cases i₁ with
        | zero => have : 1 ≤ (0 : Nat) := lo₁; omega
        | succ i₁' => simp [entryU] at hEq; omega
      · cases i₁ with
        | zero => have : 1 ≤ (0 : Nat) := lo₁; omega
        | succ i₁' =>
          cases i₂ with
          | zero => have : 1 ≤ (0 : Nat) := lo₂; omega
          | succ i₂' =>
            simp only [entryU, Endpoint.port.injEq] at hEq
            have : i₁' = i₂' := by omega
            subst this; rw [hEq.2]
  have hNotHeaderEntry : ∀ e,
      InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
      ∀ w ∈ (appFnHeader U).wires, w.1 ≠ entryU delta e ∧ w.2 ≠ entryU delta e := by
    intro e he w hw
    rcases he with rfl | ⟨i, s, rfl, lo, _⟩
    · simp only [entryU]
      exact ⟨fun h => (hH.2.2.2.2 w hw).1 1 1 h |>.2 rfl rfl,
             fun h => (hH.2.2.2.2 w hw).2 1 1 h |>.2 rfl rfl⟩
    · cases i with
      | zero => have : 1 ≤ (0 : Nat) := lo; omega
      | succ i' =>
        simp only [entryU]
        exact ⟨fun h => by have := (hH.2.2.2.2 w hw).1 (i' + 1 + delta) s h |>.1; omega,
               fun h => by have := (hH.2.2.2.2 w hw).2 (i' + 1 + delta) s h |>.1; omega⟩
  have hNotRootWire : ∀ e,
      InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
      e ≠ .pin 0 ∧ e ≠ .port 0 1 := by
    intro e he
    rcases he with rfl | ⟨i, s, rfl, lo, _⟩
    · exact ⟨by decide, by decide⟩
    · have : 1 ≤ i := lo
      exact ⟨(fun h => by cases h), (fun h => by have := (Endpoint.port.inj h).1; omega)⟩
  have hMateShift : ∀ e,
      InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
      mateOf gS (entryU delta e) = (mateOf gT e).map (entryU delta) ∧
      (∀ ep, mateOf gT e = some ep →
        InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next ep) := by
    intro e he
    have hInWs : ∀ ep, gT.HasWire e ep →
        ((e, ep) ∈ wsT ∨ (ep, e) ∈ wsT) ∧
        InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next ep := by
      intro ep hw
      rcases hw with h1 | h2
      · rw [hTWires, List.mem_reverse, List.mem_append] at h1
        rcases h1 with hIn | hR
        · exact ⟨.inl hIn, (endsT _ hIn).2⟩
        · simp [rootBuilder] at hR; exact False.elim ((hNotRootWire e he).1 hR.1)
      · rw [hTWires, List.mem_reverse, List.mem_append] at h2
        rcases h2 with hIn | hR
        · exact ⟨.inr hIn, (endsT _ hIn).1⟩
        · simp [rootBuilder] at hR; exact False.elim ((hNotRootWire e he).2 hR.2)
    cases hMT : mateOf gT e with
    | some ep =>
      obtain ⟨hWs, hEpIn⟩ := hInWs ep (hasWire_of_mateOf_some hMT)
      have hwS : gS.HasWire (entryU delta e) (entryU delta ep) := by
        rcases hWs with h1 | h2
        · exact .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(e, ep), h1, rfl⟩))
        · exact .inr (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inl (List.mem_map.mpr ⟨(ep, e), h2, rfl⟩))
      exact ⟨mateOf_eq_some_of_hasWire wfS hwS, fun _ hEq => by cases hEq; exact hEpIn⟩
    | none =>
      refine ⟨?_, fun _ h => by cases h⟩
      cases hMS : mateOf gS (entryU delta e) with
      | none => rfl
      | some ep' =>
        have hwS := hasWire_of_mateOf_some hMS
        rcases hwS with h1 | h2
        · rw [hSWires, List.mem_reverse, List.mem_append] at h1
          rcases h1 with hMap | hH'
          · obtain ⟨⟨u, v⟩, huv, hEq⟩ := List.mem_map.mp hMap
            obtain ⟨hU1, _⟩ := Prod.mk.inj hEq
            have heu : u = e := hEntryInj u e (endsT _ huv).1 he hU1
            subst heu
            have hwT : gT.HasWire u v := .inl (by rw [hTWires, List.mem_reverse, List.mem_append]; exact .inl huv)
            rw [mateOf_eq_some_of_hasWire wfT hwT] at hMT; cases hMT
          · exact False.elim ((hNotHeaderEntry e he _ hH').1 rfl)
        · rw [hSWires, List.mem_reverse, List.mem_append] at h2
          rcases h2 with hMap | hH'
          · obtain ⟨⟨u, v⟩, huv, hEq⟩ := List.mem_map.mp hMap
            obtain ⟨_, hV1⟩ := Prod.mk.inj hEq
            have hev : v = e := hEntryInj v e (endsT _ huv).2 he hV1
            subst hev
            have hwT : gT.HasWire v u := .inr (by rw [hTWires, List.mem_reverse, List.mem_append]; exact .inl huv)
            rw [mateOf_eq_some_of_hasWire wfT hwT] at hMT; cases hMT
          · exact False.elim ((hNotHeaderEntry e he _ hH').2 rfl)
  -- CollectDepths simulation from (.port 1 1) in gS vs (.port 0 0) in gT!
  have hCD_T_shift :
      let rT := collectDepths gT gT.nodes.length 0 (.port 0 0)
      let rS := collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)
      rS.1 = rT.1.map (fun (k, d) => (k + delta, d)) ∧
      rS.2 = rT.2.map (fun (k, d) => (k + delta, d)) := by
    let F := max (gS.nodes.length - 1) gT.nodes.length
    have hFS : collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1) = collectDepths gS F 0 (.port 1 1) :=
      collectDepths_fuel_indep hPS (by omega) (by omega) (by omega)
    have hFT : collectDepths gT gT.nodes.length 0 (.port 0 0) = collectDepths gT F 0 (.port 0 0) :=
      collectDepths_fuel_indep hPT (by omega) (by omega) (by omega)
    dsimp only
    rw [hFS, hFT]
    have hGen : ∀ (f d : Nat) (e : Endpoint),
        InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
        let r1 := collectDepths gT f d e
        let r2 := collectDepths gS f d (entryU delta e)
        r2.1 = r1.1.map (fun (k, dep) => (k + delta, dep)) ∧
        r2.2 = r1.2.map (fun (k, dep) => (k + delta, dep)) := by
      intro f; induction f with
      | zero => intros; exact ⟨rfl, rfl⟩
      | succ f ih =>
        intro d e he
        dsimp only
        simp only [collectDepths]
        have hM := hMateShift e he
        rw [hM.1]
        cases hMT : mateOf gT e with
        | none => exact ⟨rfl, rfl⟩
        | some ep =>
          have hEpIn := hM.2 ep hMT
          rcases hEpIn with rfl | ⟨k, sl, rfl, lo, hi⟩
          · -- ep = .port 0 0, tagOf gT 0 = some .nfrcNeg, entryU delta (.port 0 0) = .port 1 1 (sl = 1 ≠ 0!)
            have hT0 : tagOf gT 0 = some .nfrcNeg :=
              tagOf_eq_some_of_mem wfT (by rw [hTNodes, List.mem_reverse, List.mem_append]; exact .inr (by simp [rootBuilder]))
            have hT1 : tagOf gS 1 = some .lapp :=
              tagOf_eq_some_of_mem wfS (by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr hB1.1)
            simp [entryU, hT0, hT1]
          · have hkPos : 0 < k := lo
            have hEntK : entryU delta (.port k sl) = .port (k + delta) sl := by
              cases k with | zero => omega | succ _ => rfl
            simp only [Option.map_some, hEntK]
            rw [hTagShift k hkPos]
            cases hT : tagOf gT k with
            | none => exact ⟨rfl, rfl⟩
            | some tg =>
              have hNotApp : tg ≠ .app := (hPT.1 _ (mem_of_tagOf_some hT)).2.1
              have hIn2 : InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next (.port k 2) :=
                .inr ⟨k, 2, rfl, lo, hi⟩
              have hIn1 : InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next (.port k 1) :=
                .inr ⟨k, 1, rfl, lo, hi⟩
              have hEnt2 : entryU delta (.port k 2) = .port (k + delta) 2 := by cases k with | zero => omega | succ _ => rfl
              have hEnt1 : entryU delta (.port k 1) = .port (k + delta) 1 := by cases k with | zero => omega | succ _ => rfl
              cases tg with
              | app => exact False.elim (hNotApp rfl)
              | lam =>
                cases sl with
                | zero =>
                  have hRec := ih (d + 1) (.port k 2) hIn2
                  rw [hEnt2] at hRec
                  exact ⟨by simp [hRec.1], hRec.2⟩
                | succ _ => exact ⟨rfl, rfl⟩
              | lapp =>
                cases sl with
                | zero =>
                  have hRec2 := ih d (.port k 2) hIn2
                  have hRec1 := ih d (.port k 1) hIn1
                  rw [hEnt2] at hRec2; rw [hEnt1] at hRec1
                  exact ⟨by simp [hRec2.1, hRec1.1], by simp [hRec2.2, hRec1.2]⟩
                | succ _ => exact ⟨rfl, rfl⟩
              | _ => exact ⟨rfl, rfl⟩
    have hRes := hGen F 0 (.port 0 0) (.inl rfl)
    simpa [entryU] using hRes
  -- Keys from (.port 1 2) in gS are ALL < B!
  have hCD_U_ltB :
      (∀ p ∈ (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).1, p.1 < B) ∧
      (∀ p ∈ (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).2, p.1 < B) := by
    have hWireLtB : ∀ {id s}, id < B → (id = 1 → s ≠ 1) → ∀ ep,
        gS.HasWire (.port id s) ep → ∀ k sl, ep = .port k sl → k < B ∧ (k = 1 → sl ≠ 1) := by
      intro id s hid hNot11 ep hw k sl hEq
      subst hEq
      have hEntryNot : ∀ w ∈ wsT, entryU delta w.1 ≠ .port id s ∧ entryU delta w.2 ≠ .port id s := by
        intro w hwT
        have hEndCheck : ∀ e, InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
            entryU delta e ≠ .port id s := by
          intro e he hEq'
          rcases he with rfl | ⟨i, s', rfl, lo, _⟩
          · simp [entryU] at hEq'; exact hNot11 hEq'.1.symm hEq'.2.symm
          · cases i with
            | zero => have : 1 ≤ (0 : Nat) := lo; omega
            | succ i' => simp [entryU] at hEq'; omega
        exact ⟨hEndCheck w.1 (endsT w hwT).1, hEndCheck w.2 (endsT w hwT).2⟩
      rcases hw with h1 | h2
      · rw [hSWires, List.mem_reverse, List.mem_append] at h1
        rcases h1 with hMap | hH'
        · obtain ⟨w, hwT, hEq'⟩ := List.mem_map.mp hMap
          exact False.elim ((hEntryNot w hwT).1 (Prod.mk.inj hEq').1)
        · exact (hH.2.2.2.2 _ hH').2 k sl rfl
      · rw [hSWires, List.mem_reverse, List.mem_append] at h2
        rcases h2 with hMap | hH'
        · obtain ⟨w, hwT, hEq'⟩ := List.mem_map.mp hMap
          exact False.elim ((hEntryNot w hwT).2 (Prod.mk.inj hEq').2)
        · exact (hH.2.2.2.2 _ hH').1 k sl rfl
    have hAux1 : ∀ (f d id s : Nat), 1 ≤ id → id < B → (id = 1 → s ≠ 1) →
        (∀ p ∈ (collectDepths gS f d (.port id s)).1, p.1 < B) ∧
        (∀ p ∈ (collectDepths gS f d (.port id s)).2, p.1 < B) := by
      intro f; induction f with
      | zero => intros; simp [collectDepths]
      | succ f ih =>
        intro d id s hid1 hid hNot11
        simp only [collectDepths]
        cases hM : mateOf gS (.port id s) with
        | none => simp
        | some ep =>
          cases ep with
          | pin _ => simp
          | port k sl =>
            dsimp only
            have hkB := hWireLtB hid hNot11 (.port k sl) (hasWire_of_mateOf_some hM) k sl rfl
            cases hT : tagOf gS k with
            | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
            | some tg =>
              have hNotApp : tg ≠ .app := (hPS.1 _ (mem_of_tagOf_some hT)).2.1
              have hZero := (hPS.1 _ (mem_of_tagOf_some hT)).2.2
              cases tg with
              | app => exact False.elim (hNotApp rfl)
              | lam =>
                cases sl with
                | zero =>
                  have hkPos : 1 ≤ k := by cases k with | zero => cases hZero rfl | succ _ => omega
                  have hkNe1 : k ≠ 1 := by
                    intro h1; subst h1
                    have h1T := tagOf_eq_some_of_mem wfS (by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr hB1.1)
                    rw [h1T] at hT; cases hT
                  have hRec := ih (d + 1) k 2 hkPos hkB.1 (fun h => False.elim (hkNe1 h))
                  exact ⟨(fun p hp => by rcases List.mem_cons.mp hp with rfl | htl; exact hkB.1; exact hRec.1 p htl), hRec.2⟩
                | succ _ => simp
              | lapp =>
                cases sl with
                | zero =>
                  have hkPos : 1 ≤ k := by cases k with | zero => cases hZero rfl | succ _ => omega
                  have hkNe1 : k ≠ 1 := by
                    intro h1; subst h1
                    have hW := hasWire_of_mateOf_some hM
                    have hW01 : gS.HasWire (.port 0 0) (.port 1 0) :=
                      .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hW01H)
                    have hEq0 := unique_mate (ends_unique wfS) hW.symm hW01.symm
                    have hid0 : id = 0 := (Endpoint.port.inj hEq0).1
                    omega
                  have hRec2 := ih d k 2 hkPos hkB.1 (fun h => False.elim (hkNe1 h))
                  have hRec1 := ih d k 1 hkPos hkB.1 (fun h => False.elim (hkNe1 h))
                  refine ⟨(fun p hp => by rcases List.mem_append.mp hp with h2 | h1; exact hRec2.1 p h2; exact hRec1.1 p h1),
                    (fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | htl
                      · exact hkB.1
                      · rcases List.mem_append.mp htl with h2 | h1; exact hRec2.2 p h2; exact hRec1.2 p h1)⟩
                | succ _ => simp
              | _ => simp
    exact hAux1 (gS.nodes.length - 1) 0 1 2 (Nat.le_refl 1) (by omega) (by decide)
  have hM0S : mateOf gS (.port 0 0) = some (.port 1 0) :=
    mateOf_eq_some_of_hasWire wfS (.inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hW01H))
  have hT1S : tagOf gS 1 = some .lapp :=
    tagOf_eq_some_of_mem wfS (by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr hB1.1)
  have hCDS : collectDepths gS gS.nodes.length 0 (.port 0 0) =
      ((collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).1 ++ (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)).1,
       (1, 0) :: ((collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).2 ++ (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)).2)) := by
    have hAux : ∀ k, gS.nodes.length = k + 1 →
        collectDepths gS (k + 1) 0 (.port 0 0) =
          ((collectDepths gS k 0 (.port 1 2)).1 ++ (collectDepths gS k 0 (.port 1 1)).1,
           (1, 0) :: ((collectDepths gS k 0 (.port 1 2)).2 ++ (collectDepths gS k 0 (.port 1 1)).2)) := by
      intro k _; simp [collectDepths, hM0S, hT1S]
    have hEq : gS.nodes.length = (gS.nodes.length - 1) + 1 := by omega
    have hRes := hAux (gS.nodes.length - 1) hEq
    rwa [← hEq] at hRes
  change initialVarShifts gS (m + delta) = initialVarShifts gT m
  unfold initialVarShifts
  dsimp only
  rw [hCDS]
  have hmNe1 : m + delta ≠ 1 := by omega
  simp only [List.lookup, beq_false_of_ne hmNe1]
  rw [lookup_append_left_of_not_mem (fun p hp => by have := hCD_U_ltB.2 p hp; omega),
      hCD_T_shift.2, lookup_map_add, hTagShift m hmPos]
  cases hLu : (collectDepths gT gT.nodes.length 0 (.port 0 0)).2.lookup m with
  | none => rfl
  | some d =>
    have hLuMem : ∀ {xs : List (Nat × Nat)} {k v : Nat}, xs.lookup k = some v → (k, v) ∈ xs := by
      intro xs; induction xs with
      | nil => intro _ _ h; simp [List.lookup] at h
      | cons hd tl ih =>
        intro k v h; rcases hd with ⟨a, b⟩; simp only [List.lookup] at h
        by_cases hka : k = a
        · subst hka; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
        · simp only [beq_false_of_ne hka] at h; exact .tail _ (ih h)
    have hmInT : m < (emit allLAPP [] (.port 0 0) rootBuilder t).1.next := by
      have hMem := hLuMem hLu
      -- Actually, any key in collectDepths gT is a node of gT, so < gT.nodes.length = next!
      have hKeyLt : ∀ (f dep : Nat) (e : Endpoint), ∀ p ∈ (collectDepths gT f dep e).2, p.1 < gT.nodes.length := by
        intro f; induction f with
        | zero => intros; simp [collectDepths] at *
        | succ f ih =>
          intro dep e p hp
          simp only [collectDepths] at hp
          cases hM : mateOf gT e with
          | none => simp [hM] at hp
          | some ep =>
            rw [hM] at hp; cases ep with
            | pin _ => simp at hp
            | port id sl =>
              cases hT : tagOf gT id with
              | none => simp [hT] at hp
              | some tg =>
                dsimp only at hp
                rw [hT] at hp
                have hLt := (hPT.1 _ (mem_of_tagOf_some hT)).1
                cases tg with
                | lam => cases sl with | zero => exact ih _ _ p hp | succ _ => simp at hp
                | lapp =>
                  cases sl with
                  | zero =>
                    rcases List.mem_cons.mp hp with rfl | htl
                    · exact hLt
                    · rcases List.mem_append.mp htl with h2 | h1
                      · exact ih _ _ p h2
                      · exact ih _ _ p h1
                  | succ _ => simp at hp
                | app => exact False.elim ((hPT.1 _ (mem_of_tagOf_some hT)).2.1 rfl)
                | _ => simp at hp
      have hmLtLen := hKeyLt gT.nodes.length 0 (.port 0 0) (m, d) hMem
      have hNextLen : (emit allLAPP [] (.port 0 0) rootBuilder t).1.next = gT.nodes.length := by
        have hB0 : BuilderPort0Inc rootBuilder := by
          refine ⟨rfl, by decide, ?_, ?_⟩
          · intro p hp; simp only [rootBuilder, List.mem_singleton] at hp; subst hp; decide
          · intro w hw; simp only [rootBuilder, List.mem_singleton] at hw; subst hw
            exact ⟨(fun _ _ _ h _ _ => by cases h), (fun _ _ _ _ h _ => by cases h)⟩
        have hE := (builderPort0Inc_emit [] (.port 0 0) rootBuilder t hB0 ⟨by decide, fun _ => rfl⟩).1.1
        change (emit allLAPP [] (.port 0 0) rootBuilder t).1.next =
          ((emit allLAPP [] (.port 0 0) rootBuilder t).1.nodes.reverse).length
        rw [List.length_reverse, ← hE]
      omega
    have hClimbShift : ∀ s,
        climbToLam gS gS.nodes.length (.port (m + delta) s) =
          (climbToLam gT gT.nodes.length (.port m s)).map (· + delta) ∧
        (∀ lamId, climbToLam gT gT.nodes.length (.port m s) = some lamId → 0 < lamId) := by
      intro s
      have hEntM : entryU delta (.port m s) = .port (m + delta) s := by cases m with | zero => omega | succ _ => rfl
      have hMIn : InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next (.port m s) :=
        .inr ⟨m, s, rfl, hmPos, hmInT⟩
      let F := max gS.nodes.length gT.nodes.length
      have hStartS : ∀ d' sl, mateOf gS (.port (m + delta) s) = some (.port d' sl) → tagOf gS d' = some .dupNeg → d' < gS.nodes.length :=
        fun d' _ _ hT => (hPS.1 _ (mem_of_tagOf_some hT)).1
      have hStartT : ∀ d' sl, mateOf gT (.port m s) = some (.port d' sl) → tagOf gT d' = some .dupNeg → d' < gT.nodes.length :=
        fun d' _ _ hT => (hPT.1 _ (mem_of_tagOf_some hT)).1
      -- Wait: bound = gS.nodes.length requires fuel ≥ bound + 1; use bound = gS.nodes.length - 1 since d' < gS.nodes.length!
      -- Even simpler: d' < gS.nodes.length ↔ d' ≤ gS.nodes.length - 1, wait d' < gS.nodes.length - 1 might fail if d' = gS.nodes.length - 1!
      -- So equalize to F = max gS.nodes.length gT.nodes.length + 1? No, we need fuel₁ = gS.nodes.length ≥ bound + 1!
      -- In fact, in climbToLam starting at (.port m s), d' is ANY dupNeg in t, so d' < gT.nodes.length, and in gS, d' < gS.nodes.length!
      -- Let's check: climbToLam_fuel_indep only needs bound = max_dupNeg_id + 1, wait: for ANY dupNeg at (.port d 0), parent < d!
      -- Wait: at step 0, if d = gT.nodes.length - 1, climbToLam takes AT MOST d + 1 = gT.nodes.length steps!
      -- Because at step 1 it visits d < gT.nodes.length, at step 2 it visits d' < d < gT.nodes.length - 1, ..., at step gT.nodes.length it hits < 1 (cannot be dupNeg since node 0 is nfrcNeg)!
      -- Let's use `climbToLam_fuel_indep_ge` where `fuel ≥ bound` suffices since node 0 is NEVER dupNeg!
      have hFuelIndep : ∀ (g : Net Tag) (hPg : Port0Increasing g) (hPosLen : 1 ≤ g.nodes.length)
          (f₁ f₂ : Nat) (ep : Endpoint),
          g.nodes.length ≤ f₁ → g.nodes.length ≤ f₂ →
          climbToLam g f₁ ep = climbToLam g f₂ ep := by
        intro g hPg hPosLen f₁ f₂ ep hf₁ hf₂
        have hAuxLe : ∀ (b : Nat) (ep : Endpoint) (f₁ f₂ : Nat),
            (∀ d sl, mateOf g ep = some (.port d sl) → tagOf g d = some .dupNeg → d ≤ b) →
            b + 1 ≤ f₁ → b + 1 ≤ f₂ → climbToLam g f₁ ep = climbToLam g f₂ ep := by
          intro b; induction b with
          | zero =>
            intro ep f₁ f₂ hB hf₁' hf₂'
            cases f₁ with
            | zero => omega
            | succ f1 =>
              cases f₂ with
              | zero => omega
              | succ f2 =>
                simp only [climbToLam]
                cases hM : mateOf g ep with
                | none => rfl
                | some ep' =>
                  cases ep' with
                  | pin _ => rfl
                  | port id sl =>
                    have hNotDup : tagOf g id ≠ some .dupNeg := fun hT => by
                      have hd0 : id ≤ 0 := hB id sl hM hT
                      have hZ := (hPg.1 _ (mem_of_tagOf_some hT)).2.2 (by omega)
                      cases hZ
                    cases sl with
                    | zero => rfl
                    | succ s1 =>
                      cases s1 with
                      | zero =>
                        cases hT : tagOf g id with
                        | none => simp [hT]
                        | some tg =>
                          simp only [hT]
                          cases tg with
                          | dupNeg => exact False.elim (hNotDup hT)
                          | _ => rfl
                      | succ s2 =>
                        cases s2 with
                        | zero =>
                          cases hT : tagOf g id with
                          | none => simp [hT]
                          | some tg =>
                            simp only [hT]
                            cases tg with
                            | dupNeg => exact False.elim (hNotDup hT)
                            | _ => rfl
                        | succ _ => rfl
          | succ b ih =>
            intro ep f₁ f₂ hB hf₁' hf₂'
            cases f₁ with
            | zero => omega
            | succ f1 =>
              cases f₂ with
              | zero => omega
              | succ f2 =>
                simp only [climbToLam]
                cases hM : mateOf g ep with
                | none => rfl
                | some ep' =>
                  cases ep' with
                  | pin _ => rfl
                  | port id sl =>
                    have hStep : tagOf g id = some .dupNeg →
                        climbToLam g f1 (.port id 0) = climbToLam g f2 (.port id 0) := by
                      intro hT
                      have hIdLe : id ≤ b + 1 := hB id sl hM hT
                      apply ih (.port id 0) f1 f2 _ (by omega) (by omega)
                      intro d' sl' hM' hT'
                      have hIdPos : 0 < id := by
                        cases id with
                        | zero => cases (hPg.1 _ (mem_of_tagOf_some hT)).2.2 rfl
                        | succ _ => exact Nat.zero_lt_succ _
                      have hdLt : d' < id := port0Inc_hasWire_lt hPg (hasWire_of_mateOf_some hM').symm hIdPos
                      omega
                    cases sl with
                    | zero => rfl
                    | succ s1 =>
                      cases s1 with
                      | zero =>
                        cases hT : tagOf g id with
                        | none => simp [hT]
                        | some tg =>
                          simp only [hT]
                          cases tg with
                          | dupNeg => exact hStep hT
                          | _ => rfl
                      | succ s2 =>
                        cases s2 with
                        | zero =>
                          cases hT : tagOf g id with
                          | none => simp [hT]
                          | some tg =>
                            simp only [hT]
                            cases tg with
                            | dupNeg => exact hStep hT
                            | _ => rfl
                        | succ _ => rfl
        exact hAuxLe (g.nodes.length - 1) ep f₁ f₂
          (fun d _ _ hT => by have := (hPg.1 _ (mem_of_tagOf_some hT)).1; omega) (by omega) (by omega)
      have hFS : climbToLam gS gS.nodes.length (.port (m + delta) s) = climbToLam gS F (.port (m + delta) s) :=
        hFuelIndep gS hPS (by omega) gS.nodes.length F (.port (m + delta) s) (Nat.le_refl _) (by omega)
      have hFT : climbToLam gT gT.nodes.length (.port m s) = climbToLam gT F (.port m s) :=
        hFuelIndep gT hPT (by omega) gT.nodes.length F (.port m s) (Nat.le_refl _) (by omega)
      rw [hFS, hFT]
      have hGenC : ∀ (f : Nat) (e : Endpoint),
          InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next e →
          climbToLam gS f (entryU delta e) = (climbToLam gT f e).map (· + delta) ∧
          (∀ lamId, climbToLam gT f e = some lamId → 0 < lamId) := by
        intro f; induction f with
        | zero => intro _ _; exact ⟨rfl, fun _ h => by cases h⟩
        | succ f ih =>
          intro e he
          simp only [climbToLam]
          have hM := hMateShift e he
          rw [hM.1]
          cases hMT : mateOf gT e with
          | none => exact ⟨rfl, fun _ h => by cases h⟩
          | some ep =>
            have hEpIn := hM.2 ep hMT
            rcases hEpIn with rfl | ⟨k, sl, rfl, lo, hi⟩
            · have hT1 : tagOf gS 1 = some .lapp :=
                tagOf_eq_some_of_mem wfS (by rw [hSNodes, List.mem_reverse, List.mem_append]; exact .inr hB1.1)
              simp [entryU, hT1]
            · have hkPos : 0 < k := lo
              have hEntK : entryU delta (.port k sl) = .port (k + delta) sl := by cases k with | zero => omega | succ _ => rfl
              simp only [Option.map_some, hEntK]
              have hIn0 : InFragment (.port 0 0) rootBuilder.next (emit allLAPP [] (.port 0 0) rootBuilder t).1.next (.port k 0) :=
                .inr ⟨k, 0, rfl, lo, hi⟩
              have hEnt0 : entryU delta (.port k 0) = .port (k + delta) 0 := by cases k with | zero => omega | succ _ => rfl
              cases sl with
              | zero => exact ⟨rfl, fun _ h => by cases h⟩
              | succ s1 =>
                cases s1 with
                | zero =>
                  dsimp only
                  rw [hTagShift k hkPos]
                  cases hT : tagOf gT k with
                  | none => exact ⟨rfl, fun _ h => by cases h⟩
                  | some tg =>
                    cases tg with
                    | lam => exact ⟨rfl, fun lamId h => by cases h; exact hkPos⟩
                    | dupNeg => simpa [hEnt0] using ih (.port k 0) hIn0
                    | _ => exact ⟨rfl, fun _ h => by cases h⟩
                | succ s2 =>
                  cases s2 with
                  | zero =>
                    dsimp only
                    rw [hTagShift k hkPos]
                    cases hT : tagOf gT k with
                    | none => exact ⟨rfl, fun _ h => by cases h⟩
                    | some tg =>
                      cases tg with
                      | dupNeg => simpa [hEnt0] using ih (.port k 0) hIn0
                      | _ => exact ⟨rfl, fun _ h => by cases h⟩
                  | succ _ => exact ⟨rfl, fun _ h => by cases h⟩
      simpa [hEntM] using hGenC F (.port m s) hMIn
    have hShiftEq : ∀ s,
        (match climbToLam gS gS.nodes.length (.port (m + delta) s) with
         | none => 0
         | some lamId =>
           match ((collectDepths gS (gS.nodes.length - 1) 0 (.port 1 2)).1 ++
                  (collectDepths gS (gS.nodes.length - 1) 0 (.port 1 1)).1).lookup lamId with
           | none => 0 | some bd => d - bd) =
        (match climbToLam gT gT.nodes.length (.port m s) with
         | none => 0
         | some lamId =>
           match (collectDepths gT gT.nodes.length 0 (.port 0 0)).1.lookup lamId with
           | none => 0 | some bd => d - bd) := by
      intro s
      have hc := hClimbShift s
      rw [hc.1]
      cases hCL : climbToLam gT gT.nodes.length (.port m s) with
      | none => rfl
      | some lamId =>
        have hLamPos : 0 < lamId := hc.2 lamId hCL
        simp only [Option.map_some]
        rw [lookup_append_left_of_not_mem (fun p hp => by have := hCD_U_ltB.1 p hp; omega),
            hCD_T_shift.1, lookup_map_add]
    cases tagOf gT m with
    | none => rfl
    | some tg =>
      cases tg with
      | lapp => exact Prod.ext (hShiftEq 1) (hShiftEq 2)
      | app  => exact Prod.ext (hShiftEq 1) (hShiftEq 0)
      | _ => rfl

/-! ### 7.2A `CoreTrackTag`, `RecordShiftEq`, and 25/26-Rule Preservation -/

/-- Core computation/fan tags tracked across wrapper and operand relocation.
    Demand/eraser tags (`nfrcNeg, nfrcPos, frc, eraPos, eraNeg`) are never read into
    core tags by any of the 25 non-`nfrcPos×dupNeg` rules. -/
def CoreTrackTag (tg : Tag) : Prop :=
  tg = .lam ∨ tg = .lapp ∨ tg = .app ∨ tg = .dupPos ∨ tg = .dupNeg

def isCoreTrackTagB : Tag → Bool
  | .lam | .lapp | .app | .dupPos | .dupNeg => true
  | _ => false

theorem coreTrackTag_of_bool {tg : Tag} (h : isCoreTrackTagB tg = true) : CoreTrackTag tg := by
  cases tg <;> simp [isCoreTrackTagB, CoreTrackTag] at h ⊢

/-- Exact `(scopeHandle + delta, slot, stripOnes stk, varShiftArg, varShiftFn)` correspondence
    between a Track 31G record in an inner term and its relocated image in an outer context. -/
structure RecordShiftEq (delta : Nat) (rR rS : Record31G) : Prop where
  scopeEq : rS.scopeHandle = rR.scopeHandle + delta
  slotEq  : rS.slot = rR.slot
  stkEq   : stripOnes rS.stk = stripOnes rR.stk
  vArgEq  : rS.varShiftArg = rR.varShiftArg
  vFnEq   : rS.varShiftFn = rR.varShiftFn

theorem RecordShiftEq.decision_eq {delta : Nat} {rA rA' rB rB' : Record31G}
    (hA : RecordShiftEq delta rA rA') (hB : RecordShiftEq delta rB rB') :
    polMixDecision31G rA' rB' = polMixDecision31G rA rB := by
  unfold polMixDecision31G
  rw [hA.scopeEq, hB.scopeEq, hA.slotEq, hB.slotEq, hA.stkEq, hB.stkEq]
  have hSc : (rA.scopeHandle + delta == rB.scopeHandle + delta) = (rA.scopeHandle == rB.scopeHandle) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
  rw [hSc]

private theorem applyDyadic_stripOnes_arg (op : PolMixOp) (slot : Nat) (stk : List Bool) :
    op.applyDyadic slot (stripOnes stk) = op.applyDyadic slot stk := by
  unfold PolMixOp.applyDyadic
  have : CanonPoint.mkCanon slot (stripOnes stk) = CanonPoint.mkCanon slot stk := by
    cases h : CanonPoint.mkCanon slot stk
    simp only [CanonPoint.mkCanon, stripOnes_idem] at h ⊢
    exact h
  rw [this]

private theorem applyDyadic_id_eq (slot : Nat) (stk : List Bool) :
    PolMixOp.id.applyDyadic slot stk = (slot, stripOnes stk) := rfl

private theorem RecordShiftEq.absorbOne_preserve {delta : Nat} {rR rS : Record31G}
    (op : PolMixOp) (fg1 fg2 : Bool) (fh1 fh2 : Nat)
    (h : RecordShiftEq delta rR rS) :
    RecordShiftEq delta (absorbOne31G op fg1 fh1 rR) (absorbOne31G op fg2 fh2 rS) := by
  unfold absorbOne31G
  have hDy : op.applyDyadic rS.slot rS.stk = op.applyDyadic rR.slot rR.stk := by
    rw [← applyDyadic_stripOnes_arg op rS.slot rS.stk, ← applyDyadic_stripOnes_arg op rR.slot rR.stk,
      h.slotEq, h.stkEq]
  refine ⟨h.scopeEq, by simp [hDy], by simp [hDy], h.vArgEq, h.vFnEq⟩

private theorem RecordShiftEq.absorbOne_id_left {delta : Nat} {rR rS : Record31G}
    (fg : Bool) (fh : Nat) (h : RecordShiftEq delta rR rS) :
    RecordShiftEq delta (absorbOne31G .id fg fh rR) rS := by
  unfold absorbOne31G
  rw [applyDyadic_id_eq]
  exact ⟨h.scopeEq, h.slotEq, h.stkEq.trans (stripOnes_idem _).symm, h.vArgEq, h.vFnEq⟩

private theorem RecordShiftEq.absorbOne_id_right {delta : Nat} {rR rS : Record31G}
    (fg : Bool) (fh : Nat) (h : RecordShiftEq delta rR rS) :
    RecordShiftEq delta rR (absorbOne31G .id fg fh rS) := by
  unfold absorbOne31G
  rw [applyDyadic_id_eq]
  exact ⟨h.scopeEq, h.slotEq, (stripOnes_idem _).trans h.stkEq, h.vArgEq, h.vFnEq⟩

private theorem absorbOne_scope_eq (op : PolMixOp) (fg : Bool) (fh : Nat) (r : Record31G) :
    (absorbOne31G op fg fh r).scopeHandle = r.scopeHandle := rfl

private theorem absorbMgr_scope_eq (m : CandW2CompPolMixMgr) (r : Record31G) :
    (absorbMgr31G m r).scopeHandle = r.scopeHandle := by
  cases m <;> rfl

private theorem isCoreTrackTagB_of_prop {tg : Tag} (h : CoreTrackTag tg) : isCoreTrackTagB tg = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private def rhsCoreSlotsValid (same : Bool) (a b : Tag) (rhs : Net Tag) : Bool :=
  rhs.nodes.all fun (k, tg) =>
    if !isCoreTrackTagB tg then true
    else match a, b with
    | .lam, .dupNeg => k == 0 || k == 1 || k == 2 || k == 3
    | .lam, .frc | .lam, .nfrcNeg => k == 0
    | .lapp, .app => k == 0 || k == 1
    | .lapp, .dupNeg => k == 0 || k == 1 || k == 2 || k == 3
    | .lapp, .frc | .lapp, .nfrcNeg => k == 0
    | .dupPos, .app => k == 0 || k == 1 || k == 2 || k == 3
    | .dupPos, .dupNeg => (!same) && (k == 0 || k == 1 || k == 2 || k == 3)
    | .dupPos, .frc | .dupPos, .nfrcNeg => k == 2
    | .nfrcPos, .app => k == 0
    | .nfrcPos, .dupNeg => true
    | _, _ => false

private theorem nativeRhs_core_slots_valid (same : Bool) (a b : Tag) :
    (nativeRhs same a b).all (rhsCoreSlotsValid same a b) = true := by
  cases same <;> cases a <;> cases b <;> decide +kernel

theorem RecordShiftEq.absorbedChild_preserve {delta : Nat}
    {tagA tagB : Tag} {same : Bool} {rhs : Net Tag}
    (hRhs : nativeRhs same tagA tagB = some rhs)
    (hNotNfrcDup : ¬ (tagA = .nfrcPos ∧ tagB = .dupNeg))
    {rA rA' rB rB' : Record31G}
    (hA : CoreTrackTag tagA → RecordShiftEq delta rA rA')
    (hB : CoreTrackTag tagB → RecordShiftEq delta rB rB')
    {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) (htg : CoreTrackTag tg) :
    RecordShiftEq delta
      (absorbedChildRecord31G tagA tagB same rA rB k tg)
      (absorbedChildRecord31G tagA tagB same rA' rB' k tg) := by
  have hValid := nativeRhs_core_slots_valid same tagA tagB
  rw [hRhs] at hValid
  have hSlot := List.all_eq_true.mp hValid (k, tg) hm
  simp only [isCoreTrackTagB_of_prop htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hStripA : CoreTrackTag tagA → RecordShiftEq delta
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, stk := rA.stk, scopeHandle := rA.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
      { acc0 := false, acc1 := false, mode := rA'.mode, cacheHit := false,
        slot := rA'.slot, stk := rA'.stk, scopeHandle := rA'.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } :=
    fun hc => ⟨(hA hc).scopeEq, (hA hc).slotEq, (hA hc).stkEq, rfl, rfl⟩
  have hStripB : CoreTrackTag tagB → RecordShiftEq delta
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, stk := rB.stk, scopeHandle := rB.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
      { acc0 := false, acc1 := false, mode := rB'.mode, cacheHit := false,
        slot := rB'.slot, stk := rB'.stk, scopeHandle := rB'.scopeHandle,
        varShiftArg := 0, varShiftFn := 0, ropeSummary := .id,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } :=
    fun hc => ⟨(hB hc).scopeEq, (hB hc).slotEq, (hB hc).stkEq, rfl, rfl⟩
  have hCopyA : CoreTrackTag tagA → RecordShiftEq delta
      { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
      { rA' with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } :=
    fun hc => ⟨(hA hc).scopeEq, (hA hc).slotEq, (hA hc).stkEq, (hA hc).vArgEq, (hA hc).vFnEq⟩
  have hCopyB : CoreTrackTag tagB → RecordShiftEq delta
      { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
      { rB' with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } :=
    fun hc => ⟨(hB hc).scopeEq, (hB hc).slotEq, (hB hc).stkEq, (hB hc).vArgEq, (hB hc).vFnEq⟩
  cases tagA <;> cases tagB
  all_goals try (simp at hSlot; done)
  all_goals try (exact False.elim (hNotNfrcDup ⟨rfl, rfl⟩); done)
  case lam.dupNeg =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    rcases hSlot with ((rfl | rfl) | rfl) | rfl
    · exact hCopyA (.inl rfl)
    · exact hCopyA (.inl rfl)
    · have hS := hStripB (.inr (.inr (.inr (.inr rfl))))
      unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
      cases rB.acc0 <;> cases rB'.acc0 <;> dsimp only [absorbMgr31G]
      · exact hS.absorbOne_preserve (.bshift 0) _ _ _ _
      · exact (hS.absorbOne_preserve (.bshift 0) _ _ _ _).absorbOne_id_right _ _
      · exact (hS.absorbOne_preserve (.bshift 0) _ _ _ _).absorbOne_id_left _ _
      · exact (hS.absorbOne_preserve (.bshift 0) _ _ _ _).absorbOne_preserve .id _ _ _ _
    · have hS := hStripB (.inr (.inr (.inr (.inr rfl))))
      unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
      cases rB.acc0 <;> cases rB'.acc0 <;> dsimp only [absorbMgr31G]
      · exact hS.absorbOne_preserve (.bshift 0) _ _ _ _
      · exact (hS.absorbOne_preserve (.bshift 0) _ _ _ _).absorbOne_id_right _ _
      · exact (hS.absorbOne_preserve (.bshift 0) _ _ _ _).absorbOne_id_left _ _
      · exact (hS.absorbOne_preserve (.bshift 0) _ _ _ _).absorbOne_preserve .id _ _ _ _
  case lam.frc =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyA (.inl rfl)
  case lam.nfrcNeg =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyA (.inl rfl)
  case lapp.app =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    rcases hSlot with rfl | rfl
    · exact hCopyA (.inr (.inl rfl))
    · exact hCopyB (.inr (.inr (.inl rfl)))
  case lapp.dupNeg =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    have hAlapp := hA (.inr (.inl rfl))
    rcases hSlot with ((rfl | rfl) | rfl) | rfl
    · exact hCopyA (.inr (.inl rfl))
    · exact hCopyA (.inr (.inl rfl))
    · have hS := hStripB (.inr (.inr (.inr (.inr rfl))))
      unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
      rw [hAlapp.vArgEq]
      by_cases hv : rA.varShiftArg > 0
      · simp only [hv, ↓reduceIte, absorbMgr31G]
        exact hS.absorbOne_preserve (.bshiftInv 0 rA.varShiftArg) _ _ _ _
      · simp only [hv, ↓reduceIte]
        cases rB.acc0 <;> cases rB'.acc0 <;> dsimp only [absorbMgr31G]
        · exact hS
        · exact hS.absorbOne_id_right _ _
        · exact hS.absorbOne_id_left _ _
        · exact hS.absorbOne_preserve .id _ _ _ _
    · have hS := hStripB (.inr (.inr (.inr (.inr rfl))))
      unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
      rw [hAlapp.vFnEq]
      by_cases hv : rA.varShiftFn > 0
      · simp only [hv, ↓reduceIte, absorbMgr31G]
        exact hS.absorbOne_preserve (.bshiftInv 0 rA.varShiftFn) _ _ _ _
      · simp only [hv, ↓reduceIte]
        cases rB.acc0 <;> cases rB'.acc0 <;> dsimp only [absorbMgr31G]
        · exact hS
        · exact hS.absorbOne_id_right _ _
        · exact hS.absorbOne_id_left _ _
        · exact hS.absorbOne_preserve .id _ _ _ _
  case lapp.frc =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyA (.inr (.inl rfl))
  case lapp.nfrcNeg =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyA (.inr (.inl rfl))
  case dupPos.app =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    have hBapp := hB (.inr (.inr (.inl rfl)))
    rcases hSlot with ((rfl | rfl) | rfl) | rfl
    · exact hCopyB (.inr (.inr (.inl rfl)))
    · exact hCopyB (.inr (.inr (.inl rfl)))
    · have hS := hStripA (.inr (.inr (.inr (.inl rfl))))
      unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
      rw [hBapp.vArgEq]
      by_cases hv : rB.varShiftArg > 0
      · simp only [hv, ↓reduceIte, absorbMgr31G]
        exact hS.absorbOne_preserve (.bshiftInv 0 rB.varShiftArg) _ _ _ _
      · simp only [hv, ↓reduceIte]
        cases rA.acc0 <;> cases rA'.acc0 <;> dsimp only [absorbMgr31G]
        · exact hS
        · exact hS.absorbOne_id_right _ _
        · exact hS.absorbOne_id_left _ _
        · exact hS.absorbOne_preserve .id _ _ _ _
    · have hS := hStripA (.inr (.inr (.inr (.inl rfl))))
      unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
      cases rA.acc1 <;> cases rA'.acc1 <;> dsimp only [absorbMgr31G]
      · exact hS
      · exact hS.absorbOne_id_right _ _
      · exact hS.absorbOne_id_left _ _
      · exact hS.absorbOne_preserve .id _ _ _ _
  case dupPos.dupNeg =>
    cases same
    · simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hSlot
      rcases hSlot with ((rfl | rfl) | rfl) | rfl
      · exact (hStripB (.inr (.inr (.inr (.inr rfl))))).absorbOne_preserve (.pushBit false) _ _ _ _
      · exact (hStripB (.inr (.inr (.inr (.inr rfl))))).absorbOne_preserve (.pushBit true) _ _ _ _
      · have hS := hStripA (.inr (.inr (.inr (.inl rfl))))
        unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
        cases rA.acc0 <;> cases rA'.acc0 <;> dsimp only [absorbMgr31G]
        · exact hS
        · exact hS.absorbOne_id_right _ _
        · exact hS.absorbOne_id_left _ _
        · exact hS.absorbOne_preserve .id _ _ _ _
      · have hS := hStripA (.inr (.inr (.inr (.inl rfl))))
        unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G; dsimp only
        cases rA.acc1 <;> cases rA'.acc1 <;> dsimp only [absorbMgr31G]
        · exact hS
        · exact hS.absorbOne_id_right _ _
        · exact hS.absorbOne_id_left _ _
        · exact hS.absorbOne_preserve .id _ _ _ _
    · simp at hSlot
  case dupPos.frc =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyA (.inr (.inr (.inr (.inl rfl))))
  case dupPos.nfrcNeg =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyA (.inr (.inr (.inr (.inl rfl))))
  case nfrcPos.app =>
    simp only [beq_iff_eq] at hSlot; subst hSlot; exact hCopyB (.inr (.inr (.inl rfl)))

theorem scopeHandle_lt_preserved {B : Nat}
    {tagA tagB : Tag} {same : Bool} {rhs : Net Tag}
    (hRhs : nativeRhs same tagA tagB = some rhs)
    (hNotNfrcDup : ¬ (tagA = .nfrcPos ∧ tagB = .dupNeg))
    {rA rB : Record31G}
    (hA : CoreTrackTag tagA → rA.scopeHandle < B)
    (hB : CoreTrackTag tagB → rB.scopeHandle < B)
    {k : Nat} {tg : Tag} (hm : (k, tg) ∈ rhs.nodes) (htg : CoreTrackTag tg) :
    (absorbedChildRecord31G tagA tagB same rA rB k tg).scopeHandle < B := by
  have hValid := nativeRhs_core_slots_valid same tagA tagB
  rw [hRhs] at hValid
  have hSlot := List.all_eq_true.mp hValid (k, tg) hm
  simp only [isCoreTrackTagB_of_prop htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hAbsEq : (absorbedChildRecord31G tagA tagB same rA rB k tg).scopeHandle =
      (rawChildRecord31G tagA tagB same rA rB k tg).scopeHandle := by
    unfold absorbedChildRecord31G
    cases emittedCoreMgr31G tagA tagB same rA rB k with
    | none => rfl
    | some m => exact absorbMgr_scope_eq m _
  rw [hAbsEq]
  cases tagA <;> cases tagB
  all_goals try (simp at hSlot; done)
  all_goals try (exact False.elim (hNotNfrcDup ⟨rfl, rfl⟩); done)
  case lam.dupNeg =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    rcases hSlot with ((rfl | rfl) | rfl) | rfl
    · exact hA (.inl rfl)
    · exact hA (.inl rfl)
    · exact hB (.inr (.inr (.inr (.inr rfl))))
    · exact hB (.inr (.inr (.inr (.inr rfl))))
  case lam.frc => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hA (.inl rfl)
  case lam.nfrcNeg => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hA (.inl rfl)
  case lapp.app =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    rcases hSlot with rfl | rfl
    · exact hA (.inr (.inl rfl))
    · exact hB (.inr (.inr (.inl rfl)))
  case lapp.dupNeg =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    rcases hSlot with ((rfl | rfl) | rfl) | rfl
    · exact hA (.inr (.inl rfl))
    · exact hA (.inr (.inl rfl))
    · exact hB (.inr (.inr (.inr (.inr rfl))))
    · exact hB (.inr (.inr (.inr (.inr rfl))))
  case lapp.frc => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hA (.inr (.inl rfl))
  case lapp.nfrcNeg => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hA (.inr (.inl rfl))
  case dupPos.app =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hSlot
    rcases hSlot with ((rfl | rfl) | rfl) | rfl
    · exact hB (.inr (.inr (.inl rfl)))
    · exact hB (.inr (.inr (.inl rfl)))
    · exact hA (.inr (.inr (.inr (.inl rfl))))
    · exact hA (.inr (.inr (.inr (.inl rfl))))
  case dupPos.dupNeg =>
    cases same
    · simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hSlot
      rcases hSlot with ((rfl | rfl) | rfl) | rfl
      · exact hB (.inr (.inr (.inr (.inr rfl))))
      · exact hB (.inr (.inr (.inr (.inr rfl))))
      · exact hA (.inr (.inr (.inr (.inl rfl))))
      · exact hA (.inr (.inr (.inr (.inl rfl))))
    · simp at hSlot
  case dupPos.frc => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hA (.inr (.inr (.inr (.inl rfl))))
  case dupPos.nfrcNeg => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hA (.inr (.inr (.inr (.inl rfl))))
  case nfrcPos.app => simp only [beq_iff_eq] at hSlot; subst hSlot; exact hB (.inr (.inr (.inl rfl)))

private theorem records31G_preserved_step {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) {m : Nat} (hlt : m < r.net.nextId) (tg : Tag) :
    records31G u m tg = records31G r m tg := by
  have hInit := refInitialNet31G_step step
  cases step with
  | fire _ _ =>
    change history31G (refInitialNet31G _) (_ :: r.past) m tg = history31G (refInitialNet31G r) r.past m tg
    rw [hInit]
    simp only [history31G, advance31G, frameOf, hlt, ↓reduceIte]

private theorem records31G_born_step {o : Oracle} {r u : RefState} {f : Frame}
    (step : RefFire o r f u) (k : Nat) (tg : Tag) :
    records31G u (r.net.nextId + k) tg =
      let rA := records31G r f.positiveId f.action.positive
      let rB := records31G r f.negativeId f.action.negative
      absorbedChildRecord31G f.action.positive f.action.negative
        (polMixDecision31G rA rB) rA rB k tg := by
  have hInit := refInitialNet31G_step step
  cases step with
  | fire _ _ =>
    change history31G (refInitialNet31G _) (_ :: r.past) (r.net.nextId + k) tg = _
    rw [hInit]
    have hGe : ¬ (r.net.nextId + k < r.net.nextId) := by omega
    have hSub : r.net.nextId + k - r.net.nextId = k := by omega
    simp only [history31G, advance31G, frameOf, hGe, ↓reduceIte, hSub]
    rfl

/-! ### 7.2B Source-Path Shift Homomorphism & Fork Lookup Relocation -/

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
      have hF2 := hF.2.1
      have hS' : s'.next = s.next + 1 := rfl
      omega
    have hIH := iha (p ++ [.arg]) (.port s.next 1) _ hF.1 hIdLtF hnotF
    change Option.map _ (Compiler.CompiledForks.lookup A id (p ++ [.arg]) (.port s.next 1)
      (emit A (p ++ [.fn]) (.port s.next (if active then 0 else 2)) s' f).1 a) = none
    rw [hIH]; rfl

private theorem bind_fromOrigin_under (edge : Branch) (opt : Option Compiler.CompiledForks.Origin) :
    (opt.map (fun d => { d with owner := edge :: d.owner })).bind SourceForkRequests.fromOrigin =
      (opt.bind SourceForkRequests.fromOrigin).map (fun q =>
        ⟨edge :: q.owner, edge :: q.cut, q.left.map (edge :: ·), q.right.map (edge :: ·)⟩) := by
  cases opt with
  | none => rfl
  | some d =>
    unfold SourceForkRequests.fromOrigin SourceForkRequests.absolute
    cases d.right.uses <;> simp [List.map_map, Function.comp_def]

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

private theorem sourceForkLookup_app_header_fn_cut (U t : Term) {m : Nat} (hm : m < (appFnHeader U).next)
    {q : SourceForkRequests.Request} (hq : SourceForkRequests.lookup allLAPP (.app U t) m = some q) :
    ∃ rest, q.cut = .fn :: rest := by
  unfold SourceForkRequests.lookup Compiler.CompiledForks.rootLookup Compiler.CompiledForks.lookup at hq
  dsimp only [allLAPP] at hq
  by_cases hIn : (m, Tag.dupNeg) ∈ (appFnHeader U).nodes
  · have hIn' : (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes := hIn
    change (if (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes then _ else _ : Option Compiler.CompiledForks.Origin).bind _ = some q at hq
    rw [if_pos hIn'] at hq
    have hq' : (Option.map (fun d : Compiler.CompiledForks.Origin => { d with owner := .fn :: d.owner })
        (Compiler.CompiledForks.lookup allLAPP m [.fn] (.port 1 2)
          ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U)).bind SourceForkRequests.fromOrigin = some q := hq
    rw [bind_fromOrigin_under .fn] at hq'
    cases hB : (Compiler.CompiledForks.lookup allLAPP m [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).bind SourceForkRequests.fromOrigin with
    | none => rw [hB] at hq'; cases hq'
    | some q0 => rw [hB] at hq'; cases hq'; exact ⟨q0.cut, rfl⟩
  · have hIn' : (m, Tag.dupNeg) ∉ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes := hIn
    change (if (m, Tag.dupNeg) ∈ (emit allLAPP [.fn] (.port 1 2)
        ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) U).1.nodes then _ else _ : Option Compiler.CompiledForks.Origin).bind _ = some q at hq
    rw [if_neg hIn'] at hq
    have h1 := lookup_none_of_lt_next allLAPP m [.arg] (.port 1 1) (appFnHeader U) t (appFnHeader_bounds U).1 hm hIn
    change (Option.map _ (Compiler.CompiledForks.lookup allLAPP m [.arg] (.port 1 1) (appFnHeader U) t)).bind _ = some q at hq
    rw [h1] at hq; cases hq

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

private theorem lookup_relocate_fromOrigin_general {a b x y : Builder} {delta : Nat} {ep : Endpoint → Endpoint}
    {sink src : Endpoint} {A B : Placement} {p q : Source.Addr}
    (ren : Relocation a b (· + delta) ep) (t : Term) (id : Nat)
    (paths : Compiler.IdentityOperandEmission.Placements A B p q) (rel : Fragments a b (· + delta) ep sink x y)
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
  | app fn arg ihf iha =>
    have hport : ∀ s, ep (.port x.next s) = .port y.next s := by
      intro s; obtain ⟨k, _, _, hx, hy, _⟩ := rel; rw [hx, hy, ren.portAt]
    have hTag : A p = B q := by simpa using paths []
    let active := A p
    let kSink := if active then 2 else 0
    let kFn := if active then 0 else 2
    let x' := (x.cell (if active then .app else .lapp)).link src (.port x.next kSink)
    let y' := (y.cell (if active then .app else .lapp)).link (ep src) (.port y.next kSink)
    have hrel' : Fragments a b (· + delta) ep sink x' y' := by
      obtain ⟨k, ns, ws, hx, hy, xn, yn, xw, yw, ids, ends⟩ := rel
      refine ⟨k + 1, (x.next, if active then .app else .lapp) :: ns, (src, .port x.next kSink) :: ws,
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
      (fun ds => by simpa [List.append_assoc] using paths (.fn :: ds)) fn (.port x.next kFn)
    let fX := (emit A (p ++ [.fn]) (.port x.next kFn) x' fn).1
    let fY := (emit B (q ++ [.fn]) (.port y.next kFn) y' fn).1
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

/-! ### 7.2C Graph/History Renaming & Opaque Contraction Helpers -/

def idNames : Names := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

private theorem renameEndpoint_undo (f : Names) (e : Endpoint) :
    renameEndpoint f.undo (renameEndpoint f.name e) = e := by
  cases e <;> simp [renameEndpoint, f.left]

private theorem renameEndpoint_inj (f : Names) : Function.Injective (renameEndpoint f.name) := by
  intro x y h; simpa only [renameEndpoint_undo] using congrArg (renameEndpoint f.undo) h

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
    | pin k => rfl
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
    | pin k => rfl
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
      have h1 := hNewEnd (FanNativeWires.end_of_wire (.inl hmem))
      have h2 := hNewEnd (FanNativeWires.end_of_wire (.inr hmem))
      rw [← h1, ← h2]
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
    | zero => exact False.elim (by cases unique_mate (ends_unique wf) hPin0 he.symm)
    | succ k' =>
      have hkDecl := (ContractInventory.declared_ends wf).mem_iff.mp (FanNativeWires.end_of_wire he.symm)
      rw [ContractInventory.keys] at hkDecl
      rcases List.mem_append.mp hkDecl with hp | hc
      · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hp; simp at hj; subst hj; cases hEq
      · obtain ⟨_, _, hs⟩ := List.mem_flatMap.mp hc; obtain ⟨_, _, hEq⟩ := List.mem_map.mp hs; cases hEq
  | port n s =>
    obtain ⟨tg, htg, hSlot⟩ := reg.declared (FanNativeWires.end_of_wire he.symm)
    have hnPos : 0 < n := by
      cases n with
      | succ _ => exact Nat.zero_lt_succ _
      | zero =>
        have hEqTag := reg.tag_eq htg h0; subst hEqTag
        cases s with
        | zero => exact False.elim (no_loop (ends_unique wf) he)
        | succ s' =>
          cases s' with
          | zero => exact False.elim (by cases unique_mate (ends_unique wf) hPin0.symm he.symm)
          | succ _ => simp [Tag.aux] at hSlot
    exact ⟨n, s, tg, hnPos, htg, he⟩

/-! ### 7.2D `CompareSimShift` (Phase 2) & `PolMixSimShift` (Phase 1) -/

/-- Shifted graph + `FrontCopyFanHistory` simulation (used in Phase 2 where zero live `.dupPos` exist). -/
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

/-- Shifted graph + `FrontCopyFanHistory` + `RecordShiftEq delta` simulation (used in Phase 1). -/
structure PolMixSimShift (inner outer : Term) (delta : Nat) (r s : RefState) (f : Names) : Prop where
  cmp : CompareSimShift inner outer r s f
  recs : ∀ m tg, (m, tg) ∈ r.net.nodes → CoreTrackTag tg →
    RecordShiftEq delta (records31G r m tg) (records31G s (f.name m) tg)

theorem PolMixSimShift.agree_transfer {inner outer : Term} {delta : Nat} {r s : RefState} {f : Names}
    (sim : PolMixSimShift inner outer delta r s f) (hR : PolMixAncestryAgree r) :
    PolMixAncestryAgree s := by
  have hRawR := polMixAncestryAgree_to_raw31G hR
  apply polMixAncestryAgree_of_raw31G
  intro pS nS hActS
  have hpS := hActS.2.1
  have hnS := hActS.2.2.1
  let p := f.undo pS
  let n := f.undo nS
  have hpR : (p, .dupPos) ∈ r.net.nodes := (sim.cmp.nodes p .dupPos).mpr (by simpa [p, f.right] using hpS)
  have hnR : (n, .dupNeg) ∈ r.net.nodes := (sim.cmp.nodes n .dupNeg).mpr (by simpa [n, f.right] using hnS)
  have hActR : ActiveAt nativeSignature r.net p n .dupPos .dupNeg := by
    have hNe : p ≠ n := fun h => hActS.1 (by have := congrArg f.name h; simpa [p, n, f.right] using this)
    have hDecl : Endpoint.port p 0 ∈ (r.net.portList nativeSignature [.neg]).map Prod.fst := by
      rw [ContractInventory.keys]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(p, .dupPos), hpR,
        List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩)
    have hEnd := (ContractInventory.declared_ends sim.cmp.wfR).mem_iff.mpr hDecl
    obtain ⟨⟨u, v⟩, hw, hAt⟩ := List.mem_flatMap.mp hEnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hAt
    have hMateR : ∃ e, r.net.HasWire (.port p 0) e := by
      rcases hAt with rfl | rfl
      · exact ⟨v, .inl hw⟩
      · exact ⟨u, .inr hw⟩
    obtain ⟨e, he⟩ := hMateR
    have hImg := sim.cmp.wires _ _ he
    simp only [renameEndpoint, p, f.right] at hImg
    have hEqE := unique_mate (ends_unique sim.cmp.wfS) hImg hActS.2.2.2.2.2
    have heN : e = .port n 0 := by
      cases e with
      | pin _ => simp at hEqE
      | port m sl =>
        simp only [Endpoint.port.injEq] at hEqE
        obtain ⟨hM, rfl⟩ := hEqE
        have := congrArg f.undo hM; simp [f.left] at this; rw [this]
    subst heN
    exact ⟨hNe, hpR, hnR, rfl, rfl, he⟩
  have hRecP := sim.recs p .dupPos hpR (.inr (.inr (.inr (.inl rfl))))
  have hRecN := sim.recs n .dupNeg hnR (.inr (.inr (.inr (.inr rfl))))
  have hDec := RecordShiftEq.decision_eq hRecP hRecN
  simp only [p, n, f.right] at hDec
  have hReqP := sim.cmp.reqs p .dupPos hpR (.inl rfl)
  have hReqN := sim.cmp.reqs n .dupNeg hnR (.inr rfl)
  simp only [p, n, f.right] at hReqP hReqN
  have hCmpS : FrontCopyFanHistory.compareRequests s pS nS = FrontCopyFanHistory.compareRequests r p n := by
    simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP, hReqN]
    cases FrontCopyFanHistory.requestAt r p with
    | none => rfl
    | some dp =>
      cases FrontCopyFanHistory.requestAt r n with
      | none => rfl
      | some dn => exact shiftDescriptor_key_beq dp dn
  rw [hDec, hCmpS]
  exact hRawR p n hActR

theorem CompareSimShift.step {inner outer : Term} {r s u : RefState} {f : Names} {fr : Frame}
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

theorem PolMixSimShift.step {inner outer : Term} {delta : Nat} {r s u : RefState} {f : Names} {fr : Frame}
    (sim : PolMixSimShift inner outer delta r s f)
    (hAgreeR : PolMixAncestryAgree r)
    (hNotNfrcDup : ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg))
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u) :
    ∃ frS v f',
      RefFire compPolMixOracle s frS v ∧
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      PolMixSimShift inner outer delta u v f' := by
  have hAgreeS := sim.agree_transfer hAgreeR
  cases edge with
  | @fire i j a b rhs live rule =>
    have hNotND : ¬ (a = .nfrcPos ∧ b = .dupNeg) := hNotNfrcDup
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), (sim.cmp.nodes i a).mp live.2.1, (sim.cmp.nodes j b).mp live.2.2.1,
       live.2.2.2.1, live.2.2.2.2.1, sim.cmp.wires _ _ live.2.2.2.2.2⟩
    have hCmp : FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) =
        FrontCopyFanHistory.compareRequests r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · left; obtain ⟨rfl, rfl⟩ := hfan
        have hp := sim.cmp.reqs i .dupPos live.2.1 (.inl rfl)
        have hn := sim.cmp.reqs j .dupNeg live.2.2.1 (.inr rfl)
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
      hAdj.1 m (r.net.lt_nextId_of_mem hm) (s.net.lt_nextId_of_mem ((sim.cmp.nodes m tg).mp hm))
    have hNew : ∀ k tg, (k, tg) ∈ rhs.nodes → f'.name (r.net.nextId + k) = s.net.nextId + k := fun k tg hm =>
      hAdj.2 k (nativeRhs_node_ids_lt rule hm)
    -- Reuse CompareSimShift.step proof structure inline so f' matches
    have hNodes' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ v.net.nodes := by
      intro m tg
      change (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes ↔
        (f'.name m, tg) ∈ (contract nativeSignature s.net (f.name i) (f.name j) a b rhs).nodes
      rw [FanExchangeGraph.contract_member, FanExchangeGraph.contract_member]
      constructor
      · rintro (⟨hm, hmi, hmj⟩ | ⟨k, hk, rfl⟩)
        · rw [hOld m tg hm]
          exact .inl ⟨(sim.cmp.nodes m tg).mp hm, fun h => hmi (f.injective h), fun h => hmj (f.injective h)⟩
        · rw [hNew k tg hk]; exact .inr ⟨k, hk, rfl⟩
      · rintro (⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩)
        · have hmR : (f.undo (f'.name m), tg) ∈ r.net.nodes :=
            (sim.cmp.nodes _ tg).mpr (by simpa [f.right] using hmS)
          have hmf : f'.name (f.undo (f'.name m)) = f'.name m := by rw [hOld _ tg hmR, f.right]
          have hEqM : m = f.undo (f'.name m) := (f'.injective hmf).symm
          have hmR' : (m, tg) ∈ r.net.nodes := hEqM.symm ▸ hmR
          refine .inl ⟨hmR', fun h => hmi (by rw [hOld m tg hmR', h]), fun h => hmj (by rw [hOld m tg hmR', h])⟩
        · exact .inr ⟨k, hk, f'.injective (hEq.trans (hNew k tg hk).symm)⟩
    have hWires' := contract_hasWire_rename sim.cmp.wfR sim.cmp.wfS live liveS hTyped sim.cmp.wires hOld hNew
    have hBaseR' := base_preserved_step stepR sim.cmp.baseR
    have hBaseS' : (fun id => (SourcePlacementRecovery.fork? v id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP outer := base_preserved_step stepS sim.cmp.baseS
    have hReqs' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes → SoleFanAncestry.Fan tg →
        FrontCopyFanHistory.requestAt v (f'.name m) =
          (FrontCopyFanHistory.requestAt ⟨contract nativeSignature r.net i j a b rhs,
            frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ m).map shiftDescriptor := by
      intro m tg hmU hfan
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR]
        change FrontCopyFanHistory.requestAt v (f.name m) = _
        simp only [FrontCopyFanHistory.requestAt, hBaseR', hBaseS']
        rw [request_preserved_step stepS ((sim.cmp.nodes m tg).mp hmR)
              (fun h => hmi (f.injective h)) (fun h => hmj (f.injective h)),
            request_preserved_step stepR hmR hmi hmj]
        simpa only [FrontCopyFanHistory.requestAt, sim.cmp.baseR, sim.cmp.baseS] using sim.cmp.reqs m tg hmR hfan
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
            have hP := sim.cmp.reqs i .dupPos live.2.1 (.inl rfl)
            have hN := sim.cmp.reqs j .dupNeg live.2.2.1 (.inr rfl)
            simp only [FrontCopyFanHistory.requestAt, sim.cmp.baseR, sim.cmp.baseS] at hP hN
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
            have hP := sim.cmp.reqs i .dupPos live.2.1 (.inl rfl)
            simp only [FrontCopyFanHistory.requestAt, sim.cmp.baseR, sim.cmp.baseS] at hP
            simp only [↓reduceIte, hP, Option.map_map]; rfl
          · by_cases hb : b = .dupNeg
            · subst hb
              have hN := sim.cmp.reqs j .dupNeg live.2.2.1 (.inr rfl)
              simp only [FrontCopyFanHistory.requestAt, sim.cmp.baseR, sim.cmp.baseS] at hN
              simp only [ha, ↓reduceIte, hN, Option.map_map]; rfl
            · simp [ha, hb]
    have hRecs' : ∀ m tg, (m, tg) ∈ (contract nativeSignature r.net i j a b rhs).nodes → CoreTrackTag tg →
        RecordShiftEq delta
          (records31G ⟨contract nativeSignature r.net i j a b rhs,
            frameOf FrontCopyFanHistory.compareRequests r i j a b :: r.past⟩ m tg)
          (records31G v (f'.name m) tg) := by
      intro m tg hmU htg
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR]
        rw [records31G_preserved_step stepR (r.net.lt_nextId_of_mem hmR),
            records31G_preserved_step stepS (s.net.lt_nextId_of_mem ((sim.cmp.nodes m tg).mp hmR))]
        exact sim.recs m tg hmR htg
      · rw [hNew k tg hk]
        rw [records31G_born_step stepR k tg, records31G_born_step stepS k tg]
        have hPA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive = a := rfl
        have hNA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative = b := rfl
        have hPId : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hNId : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        have hPAS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action.positive = a := rfl
        have hNAS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action.negative = b := rfl
        have hPIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
        have hNIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
        dsimp only
        rw [hPA, hNA, hPId, hNId, hPAS, hNAS, hPIdS, hNIdS]
        have hSameEq : polMixDecision31G (records31G s (f.name i) a) (records31G s (f.name j) b) =
            polMixDecision31G (records31G r i a) (records31G r j b) ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
          by_cases hfan : a = .dupPos ∧ b = .dupNeg
          · left; obtain ⟨rfl, rfl⟩ := hfan
            exact RecordShiftEq.decision_eq
              (sim.recs i .dupPos live.2.1 (.inr (.inr (.inr (.inl rfl)))))
              (sim.recs j .dupNeg live.2.2.1 (.inr (.inr (.inr (.inr rfl)))))
          · exact .inr hfan
        have hAbsSameIrrel : ∀ b1 b2 rX rY, ¬ (a = .dupPos ∧ b = .dupNeg) →
            absorbedChildRecord31G a b b1 rX rY k tg = absorbedChildRecord31G a b b2 rX rY k tg := by
          intro b1 b2 rX rY hnf
          unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G
          cases a <;> cases b <;> first | rfl | exact (hnf ⟨rfl, rfl⟩).elim
        have hRhsSame : nativeRhs (polMixDecision31G (records31G r i a) (records31G r j b)) a b = some rhs := by
          by_cases hfan : a = .dupPos ∧ b = .dupNeg
          · obtain ⟨rfl, rfl⟩ := hfan
            have hEqD := polMixAncestryAgree_to_raw31G hAgreeR i j live
            rw [hEqD]; exact rule
          · have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
              intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
            rw [hIndep _ (FrontCopyFanHistory.compareRequests r i j)]; exact rule
        rcases hSameEq with hEqS | hNonFan
        · rw [hEqS]
          exact RecordShiftEq.absorbedChild_preserve hRhsSame hNotND
            (fun hc => sim.recs i a live.2.1 hc) (fun hc => sim.recs j b live.2.2.1 hc) hk htg
        · rw [hAbsSameIrrel (polMixDecision31G (records31G s (f.name i) a) (records31G s (f.name j) b))
                (polMixDecision31G (records31G r i a) (records31G r j b))
                (records31G s (f.name i) a) (records31G s (f.name j) b) hNonFan]
          exact RecordShiftEq.absorbedChild_preserve hRhsSame hNotND
            (fun hc => sim.recs i a live.2.1 hc) (fun hc => sim.recs j b live.2.2.1 hc) hk htg
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      hAgreeS.step_from_compareRequests stepS, stepS, hActEq,
      ⟨⟨contract_wellFormed sim.cmp.wfR live hTyped, contract_wellFormed sim.cmp.wfS liveS hTyped,
        hNodes', hWires', hBaseR', hBaseS', hReqs'⟩, hRecs'⟩⟩

theorem PolMixSimShift.trace {inner outer : Term} {delta : Nat} {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : PolMixSimShift inner outer delta r s f)
    (tr : TraceAgree fs r u)
    (hNoND : ∀ fr ∈ fs, ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg)) :
    ∃ gs v f',
      TraceAgree gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      PolMixSimShift inner outer delta u v f' := by
  induction tr generalizing s f with
  | nil hA => exact ⟨[], s, f, .nil (sim.agree_transfer hA), rfl, sim⟩
  | @cons r0 r1 r2 fr rest hA _ stepCmp tail ih =>
    have hN0 := hNoND fr List.mem_cons_self
    obtain ⟨g, v1, f1, stepCompS, stepCmpS, hAct, sim1⟩ := sim.step hA hN0 stepCmp
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1 (fun x hx => hNoND x (List.mem_cons_of_mem _ hx))
    exact ⟨g :: gs, z, f2, .cons (sim.agree_transfer hA) stepCompS stepCmpS tailS, by simp [hAct, hActs], sim2⟩

/-- A trace where EVERY visited state (including start and end) has ZERO live `.dupPos` nodes;
    therefore `PolMixAncestryAgree` holds automatically at every state! -/
inductive NoDupPosTrace : List Frame → RefState → RefState → Prop where
  | nil {r : RefState} (h0 : ∀ p, (p, .dupPos) ∉ r.net.nodes) : NoDupPosTrace [] r r
  | cons {r s t : RefState} {f : Frame} {fs : List Frame}
      (h0 : ∀ p, (p, .dupPos) ∉ r.net.nodes)
      (step : RefFire FrontCopyFanHistory.compareRequests r f s)
      (tail : NoDupPosTrace fs s t) : NoDupPosTrace (f :: fs) r t

theorem polMixAncestryAgree_of_noDupPos {r : RefState} (h0 : ∀ p, (p, .dupPos) ∉ r.net.nodes) :
    PolMixAncestryAgree r :=
  polMixAncestryAgree_of_raw31G (fun p _ hAct => False.elim (h0 p hAct.2.1))

theorem NoDupPosTrace.to_traceAgree {fs : List Frame} {r z : RefState}
    (tr : NoDupPosTrace fs r z) : TraceAgree fs r z := by
  induction tr with
  | nil h0 => exact .nil (polMixAncestryAgree_of_noDupPos h0)
  | cons h0 step _ ih =>
    have hA := polMixAncestryAgree_of_noDupPos h0
    exact .cons hA (hA.step_from_compareRequests step) step ih

theorem CompareSimShift.trace_noDupPos {inner outer : Term} {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : CompareSimShift inner outer r s f)
    (tr : NoDupPosTrace fs r u) :
    ∃ gs v f',
      NoDupPosTrace gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      CompareSimShift inner outer u v f' := by
  induction tr generalizing s f with
  | nil h0 =>
    have h0S : ∀ p, (p, .dupPos) ∉ s.net.nodes := fun p hp =>
      h0 (f.undo p) ((sim.nodes (f.undo p) .dupPos).mpr (by simpa [f.right] using hp))
    exact ⟨[], s, f, .nil h0S, rfl, sim⟩
  | cons h0 step _ ih =>
    have h0S : ∀ p, (p, .dupPos) ∉ s.net.nodes := fun p hp =>
      h0 (f.undo p) ((sim.nodes (f.undo p) .dupPos).mpr (by simpa [f.right] using hp))
    obtain ⟨g, v1, f1, stepS, hAct, sim1⟩ := sim.step step
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
    exact ⟨g :: gs, z, f2, .cons h0S stepS tailS, by simp [hAct, hActs], sim2⟩

/-! ### 7.2E `PolMixOpaqueArgSim`, `TwoPhaseAgree`, & `iterWrap` Lifting -/

def isArgId (t : Term) (B n : Nat) : Prop :=
  ∃ m tg, 0 < m ∧ (m, tg) ∈ (compileRoot allLAPP t).nodes ∧ n = m + (B - 1)

def mapStubEnd (fn : Nat → Nat) (B : Nat) (e_t : Endpoint) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n k => if n = B then e_t else .port (fn n) k

def shiftArgEnd (delta : Nat) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n k => .port (n + delta) k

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
        simp [oldEnd, hBi, hBj] at hx; subst hx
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
            intro e z hz; cases z with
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
    intro u v w; induction w with
    | refl _ => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | edge m => exact hEdgeSafe m
    | symm _ ih => exact ⟨ih.1.symm, fun hv => (ih.2 (ih.1.mpr hv)).symm⟩
    | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun hu => (ih1.2 hu).trans (ih2.2 (ih1.1.mp hu))⟩
  intro x y hxy hx1 hx2 hy1 hy2
  obtain ⟨_, walk⟩ := (hasWire_iff wfg liveG typed x y).mp hxy
  apply (hasWire_iff wfh liveH typed _ _).mpr
  exact ⟨hMapNe hxy hx1 hx2 hy1 hy2, (hWalk walk).2 ⟨hx1, hx2⟩⟩

/-- **Full `PolMix` Opaque-Argument Simulation (`PolMixOpaqueArgSim`)**:
    Relates a `B`-avoiding, `nfrcPos×dupNeg`-free reduction of `(.app U idTerm)` to the
    corresponding reduction of `(.app U t)` for ANY closed operand `t`, preserving:
    1. Exact graph & `FrontCopyFanHistory` correspondence on non-arg nodes + `.fn :: _` cuts,
    2. Exact untouched arg subgraph + `.arg :: _` shifted `FrontCopyFanHistory` requests,
    3. Exact `RecordShiftEq 0` + `scopeHandle < B` on non-arg `CoreTrackTag` nodes,
    4. Exact `RecordShiftEq (B - 1)` on untouched arg `CoreTrackTag` nodes! -/
structure PolMixOpaqueArgSim (U t : Term) (root_i root_s : Nat) (r s : RefState) (f : Names) : Prop where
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
  reqsFnCut : ∀ m tg d, (m, tg) ∈ r.net.nodes → m ≠ (appFnHeader U).next →
    FrontCopyFanHistory.requestAt r m = some d → ∃ rest, d.base.cut = .fn :: rest
  reqsArg : ∀ m tg, 0 < m → (m, tg) ∈ (compileRoot allLAPP t).nodes →
    FrontCopyFanHistory.requestAt s (m + ((appFnHeader U).next - 1)) =
      (FrontCopyFanHistory.requestAt (refInit allLAPP t) m).map shiftDescriptor
  recsNonArg : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ (appFnHeader U).next → CoreTrackTag tg →
    RecordShiftEq 0 (records31G r m tg) (records31G s (f.name m) tg)
  scopeLtB : ∀ m tg, (m, tg) ∈ r.net.nodes → m ≠ (appFnHeader U).next → CoreTrackTag tg →
    (records31G r m tg).scopeHandle < (appFnHeader U).next
  recsArg : ∀ m tg, 0 < m → (m, tg) ∈ (compileRoot allLAPP t).nodes → CoreTrackTag tg →
    RecordShiftEq ((appFnHeader U).next - 1)
      (records31G (refInit allLAPP t) m tg)
      (records31G s (m + ((appFnHeader U).next - 1)) tg)

theorem PolMixOpaqueArgSim.agree_transfer {U t : Term} {root_i root_s : Nat} {tg_r : Tag}
    {r s : RefState} {f : Names}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : PolMixOpaqueArgSim U t root_i root_s r s f) (hR : PolMixAncestryAgree r) :
    PolMixAncestryAgree s := by
  let B := (appFnHeader U).next
  have hB2 := (appFnHeader_bounds U).2
  have hRawR := polMixAncestryAgree_to_raw31G hR
  apply polMixAncestryAgree_of_raw31G
  intro pS nS hActS
  have hpS := hActS.2.1
  have hnS := hActS.2.2.1
  have hpNotArg : ¬ isArgId t B pS := by
    rintro ⟨m, tg, hmPos, hmT, rfl⟩
    have hInS := sim.nodesArg m tg hmPos hmT
    have hEqTag := (FanNativeWires.Regular.of_wellFormed sim.wfS).tag_eq hpS hInS
    subst hEqTag
    exact GroupedInitialFanDomain.compile_no_dupPos allLAPP t m hmT
  let p := f.undo pS
  have hpR : (p, .dupPos) ∈ r.net.nodes ∧ p ≠ B :=
    (sim.nodesNonArg p .dupPos).mpr ⟨by simpa [p, f.right] using hpS, by simpa [p, f.right] using hpNotArg⟩
  by_cases hnArg : isArgId t B nS
  · -- Cross-boundary pair: pS in wrapper U (scope < B, cut = .fn::_), nS in operand t (scope ≥ B, cut = .arg::_)
    obtain ⟨m, tgN, hmPos, hmT, rfl⟩ := hnArg
    have hTagN : tgN = .dupNeg :=
      (FanNativeWires.Regular.of_wellFormed sim.wfS).tag_eq (sim.nodesArg m tgN hmPos hmT) hnS
    subst hTagN
    have hRecP := sim.recsNonArg p .dupPos hpR.1 hpR.2 (.inr (.inr (.inr (.inl rfl))))
    have hScPLt := sim.scopeLtB p .dupPos hpR.1 hpR.2 (.inr (.inr (.inr (.inl rfl))))
    have hRecN := sim.recsArg m .dupNeg hmPos hmT (.inr (.inr (.inr (.inr rfl))))
    have hScP : (records31G s pS .dupPos).scopeHandle < B := by
      have h1 := hRecP.scopeEq
      rw [Nat.add_zero] at h1
      dsimp only [p] at h1
      rw [f.right] at h1
      change (records31G r (f.undo pS) .dupPos).scopeHandle < B at hScPLt
      omega
    have hScN : B ≤ (records31G s (m + (B - 1)) .dupNeg).scopeHandle := by
      have h1 := hRecN.scopeEq
      change (records31G s (m + (B - 1)) .dupNeg).scopeHandle =
        (records31G (refInit allLAPP t) m .dupNeg).scopeHandle + (B - 1) at h1
      have hInitSc : (records31G (refInit allLAPP t) m .dupNeg).scopeHandle = m := rfl
      rw [hInitSc] at h1
      omega
    have hPolFalse : polMixDecision31G (records31G s pS .dupPos) (records31G s (m + (B - 1)) .dupNeg) = false := by
      unfold polMixDecision31G
      have hNe : (records31G s pS .dupPos).scopeHandle ≠ (records31G s (m + (B - 1)) .dupNeg).scopeHandle := by omega
      simp [beq_false_of_ne hNe]
    have hCmpFalse : FrontCopyFanHistory.compareRequests s pS (m + (B - 1)) = false := by
      have hReqP := sim.reqs p .dupPos hpR.1 hpR.2
      dsimp only [p] at hReqP; rw [f.right] at hReqP
      have hReqN : FrontCopyFanHistory.requestAt s (m + (B - 1)) =
          (FrontCopyFanHistory.requestAt (refInit allLAPP t) m).map shiftDescriptor :=
        sim.reqsArg m .dupNeg hmPos hmT
      simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP, hReqN]
      cases hRP : FrontCopyFanHistory.requestAt r (f.undo pS) with
      | none => rfl
      | some dP =>
        cases hRN : FrontCopyFanHistory.requestAt (refInit allLAPP t) m with
        | none => rfl
        | some dN =>
          obtain ⟨restP, hCutP⟩ := sim.reqsFnCut p .dupPos dP hpR.1 hpR.2 hRP
          simp only [Option.map_some, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
          intro _ hCutEq
          simp only [shiftDescriptor, shiftRequest, shiftAddr, hCutP] at hCutEq
          cases hCutEq
    rw [hPolFalse, hCmpFalse]
  · -- Both pS and nS in wrapper U: pull back ActiveAt to r!
    let n := f.undo nS
    have hnR : (n, .dupNeg) ∈ r.net.nodes ∧ n ≠ B :=
      (sim.nodesNonArg n .dupNeg).mpr ⟨by simpa [n, f.right] using hnS, by simpa [n, f.right] using hnArg⟩
    have hActR : ActiveAt nativeSignature r.net p n .dupPos .dupNeg := by
      have hNe : p ≠ n := fun h => hActS.1 (by have := congrArg f.name h; simpa [p, n, f.right] using this)
      have hDecl : Endpoint.port p 0 ∈ (r.net.portList nativeSignature [.neg]).map Prod.fst := by
        rw [ContractInventory.keys]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(p, .dupPos), hpR.1,
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩)
      have hEnd := (ContractInventory.declared_ends sim.wfR).mem_iff.mpr hDecl
      obtain ⟨⟨u, v⟩, hw, hAt⟩ := List.mem_flatMap.mp hEnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hAt
      have hMateR : ∃ e, r.net.HasWire (.port p 0) e := by
        rcases hAt with rfl | rfl
        · exact ⟨v, .inl hw⟩
        · exact ⟨u, .inr hw⟩
      obtain ⟨e, he⟩ := hMateR
      have heNotB1 : e ≠ .port B 1 := fun h => by
        subst h; have := unique_mate (ends_unique sim.wfR) he.symm sim.stubLoop
        exact hpR.2 (Endpoint.port.inj this).1
      have heNotB2 : e ≠ .port B 2 := fun h => by
        subst h; have := unique_mate (ends_unique sim.wfR) he.symm sim.stubLoop.symm
        exact hpR.2 (Endpoint.port.inj this).1
      have hpNeB : p ≠ (appFnHeader U).next := hpR.2
      have hImg := sim.wiresExt (.port p 0) e he
        (fun h => hpNeB (Endpoint.port.inj h).1) (fun h => hpNeB (Endpoint.port.inj h).1)
        heNotB1 heNotB2
      simp only [mapStubEnd, hpNeB, ↓reduceIte, p, f.right] at hImg
      have hEqE := unique_mate (ends_unique sim.wfS) hImg hActS.2.2.2.2.2
      have heN : e = .port n 0 := by
        cases e with
        | pin _ => simp at hEqE
        | port m sl =>
          by_cases hmB : m = B
          · subst hmB
            have hEqEt : Endpoint.port (root_i + (B - 1)) root_s = .port nS 0 := by
              simpa [mapStubEnd, B] using hEqE
            have hRootEq : nS = root_i + (B - 1) := (Endpoint.port.inj hEqEt).1.symm
            exact False.elim (hnArg ⟨root_i, tg_r, hRootPos, hRootMem, hRootEq⟩)
          · have hmB' : m ≠ (appFnHeader U).next := hmB
            simp only [hmB', ↓reduceIte, Endpoint.port.injEq] at hEqE
            obtain ⟨hM, rfl⟩ := hEqE
            have := congrArg f.undo hM; simp [f.left] at this; rw [this]
      subst heN
      exact ⟨hNe, hpR.1, hnR.1, rfl, rfl, he⟩
    have hRecP := sim.recsNonArg p .dupPos hpR.1 hpR.2 (.inr (.inr (.inr (.inl rfl))))
    have hRecN := sim.recsNonArg n .dupNeg hnR.1 hnR.2 (.inr (.inr (.inr (.inr rfl))))
    have hDec := RecordShiftEq.decision_eq hRecP hRecN
    dsimp only [p, n] at hDec; rw [f.right, f.right] at hDec
    have hReqP := sim.reqs p .dupPos hpR.1 hpR.2
    have hReqN := sim.reqs n .dupNeg hnR.1 hnR.2
    dsimp only [p] at hReqP; dsimp only [n] at hReqN; rw [f.right] at hReqP hReqN
    have hCmp : FrontCopyFanHistory.compareRequests s pS nS = FrontCopyFanHistory.compareRequests r p n := by
      simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReqP, hReqN]
      rfl
    rw [hDec, hCmp]
    exact hRawR p n hActR

theorem PolMixOpaqueArgSim.init {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {root_i root_s : Nat} {tg_r : Tag} (hRootPos : 0 < root_i)
    (_hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (hRootWire : (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s)) :
    PolMixOpaqueArgSim U t root_i root_s
      (refInit allLAPP (.app U idTerm)) (refInit allLAPP (.app U t)) idNames := by
  let B := (appFnHeader U).next
  let delta := B - 1
  have hB2 := (appFnHeader_bounds U).2
  have hBLt := (appFnHeader_bounds U).1
  have wfR := compileRoot_wellFormed allLAPP (.app U idTerm) ⟨hU, idTerm_closed_u⟩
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
    have hUnique := ends_unique wfR; rw [hRWires] at hUnique
    exact (ends_reverse_perm _).nodup_iff.mp hUnique
  have hNotBInH : ∀ s < 3, Endpoint.port B s ∉ List.flatMap (fun w : Wire => [w.1, w.2]) (appFnHeader U).wires := by
    intro s hs hIn; have hN := hNodupH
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
    · obtain ⟨tg, hm, hsl⟩ := (FanNativeWires.Regular.of_wellFormed wfR).declared (hEq ▸ FanNativeWires.end_of_wire (.inl hwInR))
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hEqB | hInH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqB; simp [Tag.aux] at hsl
        exact False.elim (hNotBInH s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact hBLt _ hInH
    · obtain ⟨tg, hm, hsl⟩ := (FanNativeWires.Regular.of_wellFormed wfR).declared (hEq ▸ FanNativeWires.end_of_wire (.inr hwInR))
      rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
      rcases hm with hEqB | hInH
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEqB; simp [Tag.aux] at hsl
        exact False.elim (hNotBInH s (by omega) (List.mem_flatMap.mpr ⟨w, hw, by simp [hEq]⟩))
      · exact hBLt _ hInH
  have hBaseR := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U idTerm) ⟨hU, idTerm_closed_u⟩ (k := 0) .nil
  have hBaseS := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := .app U t) ⟨hU, ct⟩ (k := 0) .nil
  have hBaseT := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) (t := t) ct (k := 0) .nil
  have hArgIff : ∀ m tg, 0 < m → ((m, tg) ∈ (compileRoot allLAPP t).nodes ↔ (m, tg) ∈ nsT) := by
    intro m tg hm; rw [hTNodes, List.mem_reverse, List.mem_append]; simp [rootBuilder, show m ≠ 0 by omega]
  have hNotArgOfLt : ∀ m, m < B → ¬ isArgId t B m := fun m hm ⟨k, tg, hk, _, hEq⟩ => by omega
  have hLtBOfNonArg : ∀ m tg, (m, tg) ∈ (refInit allLAPP (.app U idTerm)).net.nodes → m ≠ B → m < B := by
    intro m tg hm hne
    change (m, tg) ∈ (compileRoot allLAPP (.app U idTerm)).nodes at hm
    rw [hRNodes, List.mem_reverse, List.mem_cons] at hm
    rcases hm with hEq | hH
    · exact False.elim (hne (Prod.mk.inj hEq).1)
    · exact hBLt _ hH
  refine ⟨wfR, wfS, ?_, ?_, ?_, ?_, ?_, ?_, hBaseR, hBaseS, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        have hMapRoot : entryU delta (.port root_i root_s) = .port (root_i + delta) root_s := by
          cases root_i with | zero => omega | succ _ => rfl
        rcases hW0 with h1 | h2
        · exact .inl (by
            rw [hSWires, List.mem_reverse, List.mem_append]
            exact .inl (List.mem_map.mpr ⟨(.port 0 0, .port root_i root_s), h1, by
              simp only [mapWire, hMapRoot]; rfl⟩))
        · exact .inr (by
            rw [hSWires, List.mem_reverse, List.mem_append]
            exact .inl (List.mem_map.mpr ⟨(.port root_i root_s, .port 0 0), h2, by
              simp only [mapWire, hMapRoot]; rfl⟩))
      · have hBnd := hHeaderWiresBounds (u, v) hH
        have hMapU : mapStubEnd idNames.name B (.port (root_i + delta) root_s) u = u := by
          cases u with
          | pin _ => rfl
          | port n s => simp [mapStubEnd, idNames, Nat.ne_of_lt (hBnd.1 n s rfl)]
        have hMapV : mapStubEnd idNames.name B (.port (root_i + delta) root_s) v = v := by
          cases v with
          | pin _ => rfl
          | port n s => simp [mapStubEnd, idNames, Nat.ne_of_lt (hBnd.2 n s rfl)]
        rw [hMapU, hMapV]
        exact .inl (by rw [hSWires, List.mem_reverse, List.mem_append]; exact .inr hH)
    rcases hxy with h1 | h2
    · exact hOneDir h1 hx1 hx2 hy1 hy2
    · exact (hOneDir h2 hy1 hy2 hx1 hx2).symm
  · intro x y hxy hx0 hy0
    change (compileRoot allLAPP (.app U t)).HasWire _ _
    have hEntEq : ∀ e, (∀ k, e ≠ .port 0 k) → entryU delta e = shiftArgEnd delta e := by
      intro e he; cases e with
      | pin _ => rfl
      | port m k => cases m with | zero => exact False.elim (he k rfl) | succ _ => rfl
    have hOneDir : ∀ {u v : Endpoint}, (u, v) ∈ (compileRoot allLAPP t).wires →
        (∀ k, u ≠ .port 0 k) → (∀ k, v ≠ .port 0 k) →
        (compileRoot allLAPP (.app U t)).HasWire (shiftArgEnd delta u) (shiftArgEnd delta v) := by
      intro u v hw hu0 hv0
      rw [hTWires, List.mem_reverse, List.mem_append] at hw
      have hwT : (u, v) ∈ wsT := hw.resolve_right (fun hR => by
        simp [rootBuilder] at hR; exact hv0 1 hR.2)
      refine .inl ?_
      rw [hSWires, List.mem_reverse, List.mem_append]
      exact .inl (List.mem_map.mpr ⟨(u, v), hwT, by simp [mapWire, hEntEq u hu0, hEntEq v hv0]⟩)
    rcases hxy with h1 | h2
    · exact hOneDir h1 hx0 hy0
    · exact (hOneDir h2 hy0 hx0).symm
  · intro m tg hm hne
    have hmLt := hLtBOfNonArg m tg hm hne
    simp only [FrontCopyFanHistory.requestAt, hBaseR, hBaseS, idNames]
    change (SourceForkRequests.lookup allLAPP (.app U t) m).map ResidualRequests.Descriptor.initial =
      (SourceForkRequests.lookup allLAPP (.app U idTerm) m).map ResidualRequests.Descriptor.initial
    rw [sourceForkLookup_app_header_eq U t hmLt]
  · intro m tg d hm hne hd
    have hmLt := hLtBOfNonArg m tg hm hne
    simp only [FrontCopyFanHistory.requestAt, hBaseR] at hd
    change (SourceForkRequests.lookup allLAPP (.app U idTerm) m).map ResidualRequests.Descriptor.initial = some d at hd
    cases hQ : SourceForkRequests.lookup allLAPP (.app U idTerm) m with
    | none => rw [hQ] at hd; cases hd
    | some q =>
      rw [hQ] at hd; cases hd
      exact sourceForkLookup_app_header_fn_cut U idTerm hmLt hQ
  · intro m tg hm _
    simp only [FrontCopyFanHistory.requestAt, hBaseS, hBaseT]
    change (SourceForkRequests.lookup allLAPP (.app U t) (m + delta)).map ResidualRequests.Descriptor.initial =
      ((SourceForkRequests.lookup allLAPP t m).map ResidualRequests.Descriptor.initial).map shiftDescriptor
    rw [sourceForkLookup_app_arg_shift U t hm]
    cases SourceForkRequests.lookup allLAPP t m <;> rfl
  · intro m tg hm hne _
    have hmLt := hLtBOfNonArg m tg hm hne
    have hVS := initialVarShifts_app_header_eq hU ct hmLt
    change RecordShiftEq 0
      (initRecord31G (compileRoot allLAPP (.app U idTerm)) m tg)
      (initRecord31G (compileRoot allLAPP (.app U t)) m tg)
    refine ⟨rfl, rfl, rfl, congrArg Prod.fst hVS, congrArg Prod.snd hVS⟩
  · intro m tg hm hne _
    exact hLtBOfNonArg m tg hm hne
  · intro m tg hm _ _
    have hVS := initialVarShifts_app_arg_shift hU ct hm
    change RecordShiftEq delta
      (initRecord31G (compileRoot allLAPP t) m tg)
      (initRecord31G (compileRoot allLAPP (.app U t)) (m + delta) tg)
    refine ⟨rfl, rfl, rfl, congrArg Prod.fst hVS, congrArg Prod.snd hVS⟩

private theorem reqsFnCut_born {dP dN d : ResidualRequests.Descriptor} {k : Nat}
    (hP : ∃ rest, dP.base.cut = .fn :: rest)
    (hN : ∃ rest, dN.base.cut = .fn :: rest)
    (hBorn : FrontCopyFanHistory.born dP dN k = some d) :
    ∃ rest, d.base.cut = .fn :: rest := by
  cases k with
  | zero =>
    simp only [FrontCopyFanHistory.born, Option.some.injEq] at hBorn
    subst hBorn; exact hN
  | succ k1 =>
    cases k1 with
    | zero =>
      simp only [FrontCopyFanHistory.born, Option.some.injEq] at hBorn
      subst hBorn; exact hN
    | succ k2 =>
      cases k2 with
      | zero =>
        simp only [FrontCopyFanHistory.born, Option.some.injEq] at hBorn
        subst hBorn; exact hP
      | succ k3 =>
        cases k3 with
        | zero =>
          simp only [FrontCopyFanHistory.born, Option.some.injEq] at hBorn
          subst hBorn; exact hP
        | succ _ => simp [FrontCopyFanHistory.born] at hBorn

theorem PolMixOpaqueArgSim.step {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s u : RefState} {f : Names} {fr : Frame}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : PolMixOpaqueArgSim U t root_i root_s r s f)
    (hAgreeR : PolMixAncestryAgree r)
    (hNotNfrcDup : ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg))
    (edge : RefFire FrontCopyFanHistory.compareRequests r fr u)
    (hAvP : fr.positiveId ≠ (appFnHeader U).next)
    (hAvN : fr.negativeId ≠ (appFnHeader U).next) :
    ∃ frS v f',
      RefFire compPolMixOracle s frS v ∧
      RefFire FrontCopyFanHistory.compareRequests s frS v ∧
      frS.action = fr.action ∧
      PolMixOpaqueArgSim U t root_i root_s u v f' := by
  have hAgreeS := sim.agree_transfer hRootPos hRootMem hAgreeR
  let B := (appFnHeader U).next
  let delta := B - 1
  cases edge with
  | @fire i j a b rhs live rule =>
    have hiB : i ≠ B := hAvP
    have hjB : j ≠ B := hAvN
    have hNotND : ¬ (a = .nfrcPos ∧ b = .dupNeg) := hNotNfrcDup
    have hiS := (sim.nodesNonArg i a).mp ⟨live.2.1, hiB⟩
    have hjS := (sim.nodesNonArg j b).mp ⟨live.2.2.1, hjB⟩
    have hWireS : s.net.HasWire (.port (f.name i) 0) (.port (f.name j) 0) := by
      have hiB' : i ≠ (appFnHeader U).next := hAvP
      have hjB' : j ≠ (appFnHeader U).next := hAvN
      have hw := sim.wiresExt (.port i 0) (.port j 0) live.2.2.2.2.2
        (fun h => hiB (Endpoint.port.inj h).1) (fun h => hiB (Endpoint.port.inj h).1)
        (fun h => hjB (Endpoint.port.inj h).1) (fun h => hjB (Endpoint.port.inj h).1)
      simpa [mapStubEnd, hiB', hjB'] using hw
    have liveS : ActiveAt nativeSignature s.net (f.name i) (f.name j) a b :=
      ⟨fun h => live.1 (f.injective h), hiS.1, hjS.1, live.2.2.2.1, live.2.2.2.2.1, hWireS⟩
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
      have hLt := s.net.lt_nextId_of_mem (sim.nodesArg m tg hmPos hmT); omega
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
        · rw [hNew k tg hk]; exact ⟨.inr ⟨k, hk, rfl⟩, hNotArgFresh k⟩
      · rintro ⟨⟨hmS, hmi, hmj⟩ | ⟨k, hk, hEq⟩, hNotA⟩
        · obtain ⟨hmR, hmB⟩ := (sim.nodesNonArg (f.undo (f'.name m)) tg).mpr
            ⟨by simpa [f.right] using hmS, by simpa [f.right] using hNotA⟩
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
    have hRhsSame : nativeRhs (polMixDecision31G (records31G r i a) (records31G r j b)) a b = some rhs := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl, rfl⟩ := hfan
        rw [polMixAncestryAgree_to_raw31G hAgreeR i j live]; exact rule
      · have hIndep : ∀ b1 b2, nativeRhs b1 a b = nativeRhs b2 a b := by
          intro b1 b2; cases a <;> cases b <;> cases b1 <;> cases b2 <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
        rw [hIndep _ (FrontCopyFanHistory.compareRequests r i j)]; exact rule
    refine ⟨frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b, v, f',
      hAgreeS.step_from_compareRequests stepS, stepS, hActEq,
      contract_wellFormed sim.wfR live hTyped, contract_wellFormed sim.wfS liveS hTyped,
      contract_retains_node sim.stubLive hiB.symm hjB.symm,
      sim.stubLoop.elim
        (fun w => .inl (contract_retains_wire w ⟨hiB.symm, hjB.symm⟩ ⟨hiB.symm, hjB.symm⟩))
        (fun w => .inr (contract_retains_wire w ⟨hiB.symm, hjB.symm⟩ ⟨hiB.symm, hjB.symm⟩)),
      hNodesNonArg', hNodesArg', hWiresExt', hWiresArg', hBaseR', hBaseS',
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- reqs
      intro m tg hmU hmB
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
    · -- reqsFnCut
      intro m tg d hmU hmB hd
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · simp only [FrontCopyFanHistory.requestAt, hBaseR'] at hd
        rw [request_preserved_step stepR hmR hmi hmj] at hd
        exact sim.reqsFnCut m tg d hmR hmB (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hd)
      · simp only [FrontCopyFanHistory.requestAt, hBaseR'] at hd
        rw [request_born_step stepR k] at hd
        cases hpair : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.pairing with
        | some bit =>
          rw [hpair] at hd
          cases bit with
          | true => cases hd
          | false =>
            dsimp only at hd
            cases hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past i with
            | none => simp [frameOf, hP] at hd
            | some dP =>
              cases hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past j with
              | none => simp [frameOf, hP, hN] at hd
              | some dN =>
                simp only [frameOf, hP, hN] at hd
                exact reqsFnCut_born
                  (sim.reqsFnCut i a dP live.2.1 hiB (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hP))
                  (sim.reqsFnCut j b dN live.2.2.1 hjB (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hN))
                  hd
        | none =>
          rw [hpair] at hd; dsimp only at hd
          split at hd
          · cases hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past i with
            | none => simp [frameOf, hP] at hd
            | some dP =>
              simp only [frameOf, hP, Option.map_some, Option.some.injEq] at hd; subst hd
              exact sim.reqsFnCut i a dP live.2.1 hiB (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hP)
          · split at hd
            · cases hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP (.app U idTerm)) r.past j with
              | none => simp [frameOf, hN] at hd
              | some dN =>
                simp only [frameOf, hN, Option.map_some, Option.some.injEq] at hd; subst hd
                exact sim.reqsFnCut j b dN live.2.2.1 hjB (by simpa only [FrontCopyFanHistory.requestAt, sim.baseR] using hN)
            · cases hd
    · -- reqsArg
      intro m tg hm hmem
      have hIsA : isArgId t B (m + delta) := ⟨m, tg, hm, hmem, rfl⟩
      change FrontCopyFanHistory.requestAt v (m + delta) = _
      simp only [FrontCopyFanHistory.requestAt, hBaseS']
      have hNeP : m + delta ≠ (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId := by
        intro h; change m + delta = f.name i at h; exact hiS.2 (h ▸ hIsA)
      have hNeN : m + delta ≠ (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId := by
        intro h; change m + delta = f.name j at h; exact hjS.2 (h ▸ hIsA)
      rw [request_preserved_step stepS (sim.nodesArg m tg hm hmem) hNeP hNeN]
      simpa only [FrontCopyFanHistory.requestAt, sim.baseS] using sim.reqsArg m tg hm hmem
    · -- recsNonArg
      intro m tg hmU hmB htg
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, hmi, hmj⟩ | ⟨k, hk, rfl⟩
      · rw [hOld m tg hmR hmB]
        rw [records31G_preserved_step stepR (r.net.lt_nextId_of_mem hmR),
            records31G_preserved_step stepS (s.net.lt_nextId_of_mem ((sim.nodesNonArg m tg).mp ⟨hmR, hmB⟩).1)]
        exact sim.recsNonArg m tg hmR hmB htg
      · rw [hNew k tg hk]
        rw [records31G_born_step stepR k tg, records31G_born_step stepS k tg]
        have hPA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive = a := rfl
        have hNA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative = b := rfl
        have hPId : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hNId : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        have hPAS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action.positive = a := rfl
        have hNAS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).action.negative = b := rfl
        have hPIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).positiveId = f.name i := rfl
        have hNIdS : (frameOf FrontCopyFanHistory.compareRequests s (f.name i) (f.name j) a b).negativeId = f.name j := rfl
        dsimp only; rw [hPA, hNA, hPId, hNId, hPAS, hNAS, hPIdS, hNIdS]
        have hAbsSameIrrel : ∀ b1 b2 rX rY, ¬ (a = .dupPos ∧ b = .dupNeg) →
            absorbedChildRecord31G a b b1 rX rY k tg = absorbedChildRecord31G a b b2 rX rY k tg := by
          intro b1 b2 rX rY hnf
          unfold absorbedChildRecord31G rawChildRecord31G emittedCoreMgr31G
          cases a <;> cases b <;> first | rfl | exact (hnf ⟨rfl, rfl⟩).elim
        by_cases hfan : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl, rfl⟩ := hfan
          have hDecEq := RecordShiftEq.decision_eq
            (sim.recsNonArg i .dupPos live.2.1 hiB (.inr (.inr (.inr (.inl rfl)))))
            (sim.recsNonArg j .dupNeg live.2.2.1 hjB (.inr (.inr (.inr (.inr rfl)))))
          rw [hDecEq]
          exact RecordShiftEq.absorbedChild_preserve hRhsSame hNotND
            (fun hc => sim.recsNonArg i .dupPos live.2.1 hiB hc)
            (fun hc => sim.recsNonArg j .dupNeg live.2.2.1 hjB hc) hk htg
        · rw [hAbsSameIrrel (polMixDecision31G (records31G s (f.name i) a) (records31G s (f.name j) b))
                (polMixDecision31G (records31G r i a) (records31G r j b))
                (records31G s (f.name i) a) (records31G s (f.name j) b) hfan]
          exact RecordShiftEq.absorbedChild_preserve hRhsSame hNotND
            (fun hc => sim.recsNonArg i a live.2.1 hiB hc)
            (fun hc => sim.recsNonArg j b live.2.2.1 hjB hc) hk htg
    · -- scopeLtB
      intro m tg hmU hmB htg
      rw [FanExchangeGraph.contract_member] at hmU
      rcases hmU with ⟨hmR, _, _⟩ | ⟨k, hk, rfl⟩
      · rw [records31G_preserved_step stepR (r.net.lt_nextId_of_mem hmR)]
        exact sim.scopeLtB m tg hmR hmB htg
      · rw [records31G_born_step stepR k tg]
        have hPA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.positive = a := rfl
        have hNA : (frameOf FrontCopyFanHistory.compareRequests r i j a b).action.negative = b := rfl
        have hPId : (frameOf FrontCopyFanHistory.compareRequests r i j a b).positiveId = i := rfl
        have hNId : (frameOf FrontCopyFanHistory.compareRequests r i j a b).negativeId = j := rfl
        dsimp only; rw [hPA, hNA, hPId, hNId]
        exact scopeHandle_lt_preserved hRhsSame hNotND
          (fun hc => sim.scopeLtB i a live.2.1 hiB hc)
          (fun hc => sim.scopeLtB j b live.2.2.1 hjB hc) hk htg
    · -- recsArg
      intro m tg hm hmem htg
      rw [records31G_preserved_step stepS (s.net.lt_nextId_of_mem (sim.nodesArg m tg hm hmem))]
      exact sim.recsArg m tg hm hmem htg

theorem PolMixOpaqueArgSim.trace {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s u : RefState} {f : Names} {fs : List Frame}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (sim : PolMixOpaqueArgSim U t root_i root_s r s f)
    (tr : TraceAgree fs r u)
    (hAvoid : ∀ fr ∈ fs, fr.positiveId ≠ (appFnHeader U).next ∧ fr.negativeId ≠ (appFnHeader U).next)
    (hNoND : ∀ fr ∈ fs, ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg)) :
    ∃ gs v f',
      TraceAgree gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      PolMixOpaqueArgSim U t root_i root_s u v f' := by
  induction tr generalizing s f with
  | nil hA => exact ⟨[], s, f, .nil (sim.agree_transfer hRootPos hRootMem hA), rfl, sim⟩
  | @cons r0 r1 r2 fr rest hA _ stepCmp tail ih =>
    have hAv0 := hAvoid fr List.mem_cons_self
    have hN0 := hNoND fr List.mem_cons_self
    obtain ⟨g, v1, f1, stepCompS, stepCmpS, hAct, sim1⟩ :=
      sim.step ct hRootPos hRootMem hA hN0 stepCmp hAv0.1 hAv0.2
    obtain ⟨gs, z, f2, tailS, hActs, sim2⟩ := ih sim1
      (fun x hx => hAvoid x (List.mem_cons_of_mem _ hx))
      (fun x hx => hNoND x (List.mem_cons_of_mem _ hx))
    exact ⟨g :: gs, z, f2, .cons (sim.agree_transfer hRootPos hRootMem hA) stepCompS stepCmpS tailS, by simp [hAct, hActs], sim2⟩

theorem PolMixOpaqueArgSim.finish {U t : Term} (ct : t.Closed) {root_i root_s : Nat} {tg_r : Tag}
    {r s : RefState} {f : Names} {d_stub : Nat}
    (hRootPos : 0 < root_i) (hRootMem : (root_i, tg_r) ∈ (compileRoot allLAPP t).nodes)
    (hRootWire : (compileRoot allLAPP t).HasWire (.port 0 0) (.port root_i root_s))
    (sim : PolMixOpaqueArgSim U t root_i root_s r s f)
    (hdNeB : d_stub ≠ (appFnHeader U).next)
    (hdLive : (d_stub, Tag.nfrcNeg) ∈ r.net.nodes)
    (hOnlyTwo : ∀ p ∈ r.net.nodes, p = ((appFnHeader U).next, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg))
    (hPinStub : r.net.HasWire (.pin 0) (.port d_stub 1))
    (hConnStub : r.net.HasWire (.port d_stub 0) (.port (appFnHeader U).next 0)) :
    ∃ φ : Names, PolMixSimShift t (.app U t) ((appFnHeader U).next - 1) (refInit allLAPP t) s φ := by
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
        · subst h1; simp only [dst, if_pos rfl, if_neg h2] at hEq
          have hIsA : isArgId t B (m2 + delta) := ⟨m2, tg2, Nat.pos_of_ne_zero h2, hmem2, rfl⟩
          exact False.elim (hdS.2 (show isArgId t B d_full from hEq ▸ hIsA))
      · by_cases h2 : m2 = 0
        · subst h2; simp only [dst, if_neg h1, if_pos rfl] at hEq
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
  have hφPos : ∀ m tg, 0 < m → (m, tg) ∈ tNet.nodes → φ.name m = m + delta := fun m tg hm hmem => by
    simpa [dst, Nat.ne_of_gt hm] using hφ m (List.mem_map.mpr ⟨(m, tg), hmem, rfl⟩)
  have hNodes : ∀ m tg, (m, tg) ∈ tNet.nodes ↔ (φ.name m, tg) ∈ s.net.nodes := by
    intro m tg; constructor
    · intro hm; by_cases hm0 : m = 0
      · subst hm0; have hTag := regT.tag_eq hm h0Mem; subst hTag; rw [hφ0]; exact hdS.1
      · rw [hφPos m tg (Nat.pos_of_ne_zero hm0) hm]; exact sim.nodesArg m tg (Nat.pos_of_ne_zero hm0) hm
    · intro hmS; by_cases hArg : isArgId t B (φ.name m)
      · obtain ⟨k, tg', hkPos, hkMem, hEqK⟩ := hArg
        have hφK := hφPos k tg' hkPos hkMem
        have hmk : m = k := φ.injective (hEqK.trans hφK.symm); subst hmk
        have hInS := sim.nodesArg m tg' hkPos hkMem; rw [← hφK] at hInS
        have hTag := (FanNativeWires.Regular.of_wellFormed sim.wfS).tag_eq hmS hInS
        subst hTag; exact hkMem
      · have hInR := (sim.nodesNonArg (f.undo (φ.name m)) tg).mpr
          ⟨by simpa [f.right] using hmS, by simpa [f.right] using hArg⟩
        rcases hOnlyTwo _ hInR.1 with hB | hD
        · exact False.elim (hInR.2 (Prod.mk.inj hB).1)
        · obtain ⟨hUndo, rfl⟩ := Prod.mk.inj hD
          have hEqD : φ.name m = d_full := by rw [← f.right (φ.name m), hUndo]
          have hm0 : m = 0 := φ.injective (hEqD.trans hφ0.symm); subst hm0; exact h0Mem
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
  have hBaseT := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
  refine ⟨φ, ⟨wfT, sim.wfS, hNodes, hWires, hBaseT, sim.baseS, ?_⟩, ?_⟩
  · intro m tg hm hfan
    have hmPos : 0 < m := by
      cases m with
      | succ _ => exact Nat.zero_lt_succ _
      | zero =>
        have hTag := regT.tag_eq hm h0Mem
        rcases hfan with rfl | rfl <;> cases hTag
    rw [hφPos m tg hmPos hm]
    exact sim.reqsArg m tg hmPos hm
  · intro m tg hm htg
    have hmPos : 0 < m := by
      cases m with
      | succ _ => exact Nat.zero_lt_succ _
      | zero =>
        have hTag := regT.tag_eq hm h0Mem
        rcases htg with rfl | rfl | rfl | rfl | rfl <;> cases hTag
    rw [hφPos m tg hmPos hm]
    exact sim.recsArg m tg hmPos hm htg

/-- Witness that some reachable state along `fs` from `r` contains a live `CoreTrackTag` node
    whose canonical RLE `StackArena` stack decodes to length `≥ minLen`. -/
def HasStkWitness (minLen : Nat) (fs : List Frame) (r : RefState) : Prop :=
  ∃ pre suf mid, fs = pre ++ suf ∧
    Trace (RefFire compPolMixOracle) pre r mid ∧
    ∃ m tg, (m, tg) ∈ mid.net.nodes ∧ CoreTrackTag tg ∧
      minLen ≤ (decodeStk (candW2CompRecords mid).1 ((candW2CompRecords mid).2 m tg).stkHandle).length

theorem HasStkWitness.prepend {minLen : Nat} {gs fs : List Frame} {r0 r1 : RefState}
    (tr0 : Trace (RefFire compPolMixOracle) gs r0 r1)
    (hw : HasStkWitness minLen fs r1) :
    HasStkWitness minLen (gs ++ fs) r0 := by
  obtain ⟨pre, suf, mid, rfl, trPre, m, tg, hm, htg, hLen⟩ := hw
  exact ⟨gs ++ pre, suf, mid, (List.append_assoc gs pre suf).symm, tr0.append trPre, m, tg, hm, htg, hLen⟩

private theorem decodeStk_len_eq_stripOnes (r : RefState) (m : Nat) (tg : Tag) :
    (decodeStk (candW2CompRecords r).1 ((candW2CompRecords r).2 m tg).stkHandle).length =
      (stripOnes (records31G r m tg).stk).length := by
  have hEq := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  exact congrArg List.length (hEq.2.2.1 m tg).stkDecode

private theorem TraceAgree.split_prefix {pre suf : List Frame} {r z : RefState}
    (tr : TraceAgree (pre ++ suf) r z) :
    ∃ mid, TraceAgree pre r mid ∧ TraceAgree suf mid z := by
  induction pre generalizing r with
  | nil => exact ⟨r, .nil tr.start_agree, tr⟩
  | cons f pre ih =>
    cases tr with
    | cons hA stepComp stepCmp tail =>
      obtain ⟨mid, trP, trS⟩ := ih tail
      exact ⟨mid, .cons hA stepComp stepCmp trP, trS⟩

private theorem refFire_det_frame {o : Oracle} {a b₁ b₂ : RefState} {f : Frame}
    (e1 : RefFire o a f b₁) (e2 : RefFire o a f b₂) : b₁ = b₂ := by
  cases e1 with
  | @fire i1 j1 a1 b1 rhs1 l1 r1 =>
    generalize hf : frameOf o a i1 j1 a1 b1 = f0 at e2
    cases e2 with
    | @fire i2 j2 a2 b2 rhs2 l2 r2 =>
      have hi : i1 = i2 := congrArg Frame.positiveId hf
      have hj : j1 = j2 := congrArg Frame.negativeId hf
      have ha : a1 = a2 := congrArg (fun x => x.action.positive) hf
      have hb : b1 = b2 := congrArg (fun x => x.action.negative) hf
      subst hi; subst hj; subst ha; subst hb
      obtain rfl := Option.some.inj (r1.symm.trans r2)
      rfl

theorem PolMixSimShift.trace_with_stk {inner outer : Term} {delta minLen : Nat}
    {r s u : RefState} {f : Names} {fs : List Frame}
    (sim : PolMixSimShift inner outer delta r s f)
    (tr : TraceAgree fs r u)
    (hNoND : ∀ fr ∈ fs, ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg))
    (hw : HasStkWitness minLen fs r) :
    ∃ gs v f',
      TraceAgree gs s v ∧
      gs.map Frame.action = fs.map Frame.action ∧
      PolMixSimShift inner outer delta u v f' ∧
      HasStkWitness minLen gs s := by
  obtain ⟨pre, suf, mid, rfl, trPre, m, tg, hm, htg, hLen⟩ := hw
  obtain ⟨mid', trP, trS⟩ := tr.split_prefix
  have hDet : ∀ {o : Oracle} {xs : List Frame} {a b₁ b₂ : RefState},
      Trace (RefFire o) xs a b₁ → Trace (RefFire o) xs a b₂ → b₁ = b₂ := by
    intro o xs a b₁ b₂ t1 t2
    induction t1 generalizing b₂ with
    | nil => cases t2; rfl
    | cons s1 _ ih =>
      cases t2 with
      | cons s2 t2' =>
        have hEq := refFire_det_frame s1 s2
        exact ih (hEq ▸ t2')
  have hMidEq : mid' = mid := hDet trP.to_compPolMix trPre
  subst hMidEq
  obtain ⟨gs1, vMid, fMid, tr1, hAct1, sim1⟩ :=
    sim.trace trP (fun x hx => hNoND x (List.mem_append_left _ hx))
  obtain ⟨gs2, vEnd, fEnd, tr2, hAct2, sim2⟩ :=
    sim1.trace trS (fun x hx => hNoND x (List.mem_append_right _ hx))
  have hLenS : minLen ≤ (decodeStk (candW2CompRecords vMid).1 ((candW2CompRecords vMid).2 (fMid.name m) tg).stkHandle).length := by
    rw [decodeStk_len_eq_stripOnes]
    rw [decodeStk_len_eq_stripOnes] at hLen
    rw [(sim1.recs m tg hm htg).stkEq]
    exact hLen
  exact ⟨gs1 ++ gs2, vEnd, fEnd, tr1.append tr2, by simp [hAct1, hAct2], sim2,
    ⟨gs1, gs2, vMid, rfl, tr1.to_compPolMix, fMid.name m, tg, (sim1.cmp.nodes m tg).mp hm, htg, hLenS⟩⟩

/-- **Two-Phase `PolMix` Exact Agreement Decomposition (`TwoPhaseAgree`)**:
    Splits a reduction from `r` to `z` into:
    - Phase 1 (`fs₁`): zero `nfrcPos × dupNeg` steps, `TraceAgree fs₁ r mid`, carrying a live
      dynamic `StackArena` witness of decoded stack length `≥ minStkLen`;
    - Phase 2 (`fs₂`): `NoDupPosTrace fs₂ mid z` (zero live `.dupPos` nodes at every state,
      so `PolMixAncestryAgree` holds automatically!).
    Closed under `polMix_lift_commWrapper` and therefore under arbitrary `iterWrap U n t`! -/
def TwoPhaseAgree (minStkLen : Nat) (fs₁ fs₂ : List Frame) (r z : RefState) : Prop :=
  ∃ mid : RefState,
    TraceAgree fs₁ r mid ∧
    (∀ f ∈ fs₁, ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)) ∧
    HasStkWitness minStkLen fs₁ r ∧
    NoDupPosTrace fs₂ mid z

theorem TwoPhaseAgree.to_traceAgree {minStkLen : Nat} {fs₁ fs₂ : List Frame} {r z : RefState}
    (h : TwoPhaseAgree minStkLen fs₁ fs₂ r z) :
    TraceAgree (fs₁ ++ fs₂) r z := by
  obtain ⟨_, p1, _, _, p2⟩ := h
  exact p1.append p2.to_traceAgree

theorem TwoPhaseAgree.to_hasStkWitness {minStkLen : Nat} {fs₁ fs₂ : List Frame} {r z : RefState}
    (h : TwoPhaseAgree minStkLen fs₁ fs₂ r z) :
    HasStkWitness minStkLen (fs₁ ++ fs₂) r := by
  obtain ⟨_, _, _, ⟨pre, suf, mid, hEq, trPre, m, tg, hm, htg, hLen⟩, _⟩ := h
  exact ⟨pre, suf ++ fs₂, mid, by rw [hEq, List.append_assoc], trPre, m, tg, hm, htg, hLen⟩

private theorem compareSimShift_noActivePair {inner outer : Term} {r s : RefState} {f : Names}
    (sim : CompareSimShift inner outer r s f) (hNoR : NoActivePair nativeSignature r.net) :
    NoActivePair nativeSignature s.net := by
  intro i' j' a b liveS
  have hNe : f.undo i' ≠ f.undo j' := fun h => liveS.1 (by have := congrArg f.name h; simpa [f.right] using this)
  have hiR : (f.undo i', a) ∈ r.net.nodes := (sim.nodes _ a).mpr (by simpa [f.right] using liveS.2.1)
  have hjR : (f.undo j', b) ∈ r.net.nodes := (sim.nodes _ b).mpr (by simpa [f.right] using liveS.2.2.1)
  have hDecl : Endpoint.port (f.undo i') 0 ∈ (r.net.portList nativeSignature [.neg]).map Prod.fst := by
    rw [ContractInventory.keys]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(f.undo i', a), hiR,
      List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩)
  have hEnd := (ContractInventory.declared_ends sim.wfR).mem_iff.mpr hDecl
  obtain ⟨⟨u, v⟩, hw, hAt⟩ := List.mem_flatMap.mp hEnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hAt
  have hMateR : ∃ e, r.net.HasWire (.port (f.undo i') 0) e := by
    rcases hAt with rfl | rfl
    · exact ⟨v, .inl hw⟩
    · exact ⟨u, .inr hw⟩
  obtain ⟨e, he⟩ := hMateR
  have hImg := sim.wires _ _ he
  simp only [renameEndpoint, f.right] at hImg
  have hEqE := unique_mate (ends_unique sim.wfS) hImg liveS.2.2.2.2.2
  have heJ : e = .port (f.undo j') 0 := by
    cases e with
    | pin _ => simp at hEqE
    | port n s =>
      simp only [Endpoint.port.injEq] at hEqE
      obtain ⟨hN, rfl⟩ := hEqE
      have := congrArg f.undo hN
      simp [f.left] at this
      rw [this]
  subst heJ
  exact hNoR (f.undo i') (f.undo j') a b ⟨hNe, hiR, hjR, liveS.2.2.2.1, liveS.2.2.2.2.1, he⟩

/-- Iterated wrapper application `iterWrap U n t = U (U (... (U t)))`. -/
def iterWrap (U : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => .app U (iterWrap U n t)

theorem iterWrap_closed {U t : Term} (hU : U.Closed) (ct : t.Closed) (n : Nat) :
    (iterWrap U n t).Closed := by
  induction n with
  | zero => exact ct
  | succ n ih => exact ⟨hU, ih⟩

/-- **Single-Layer `PolMix` Growing-`COMM` Wrapper Lifting Theorem (`polMix_lift_commWrapper`)**:
    Lifts ANY `TwoPhaseAgree` trace of a closed operand `t` across ANY closed wrapper `U`
    whose opaque stub trace (`(.app U idTerm)`) satisfies `TraceAgree`, avoids `B`, has zero
    `nfrcPos×dupNeg` steps, and lands in the 2-node stub `[(B, .lam), (d_stub, .nfrcNeg)]`.
    Preserves `TwoPhaseAgree`, exact step/COMM/ANN additions, `NoActivePair`, `graphOf`, AND
    the dynamic `StackArena` stack-length witness! -/
theorem polMix_lift_commWrapper {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {fsStub : List Frame} {rEnd : RefState} {d_stub : Nat}
    (trStub : TraceAgree fsStub (refInit allLAPP (.app U idTerm)) rEnd)
    (hAvoidStub : ∀ f ∈ fsStub, f.positiveId ≠ (appFnHeader U).next ∧ f.negativeId ≠ (appFnHeader U).next)
    (hNoNDStub : ∀ f ∈ fsStub, ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg))
    (hdNeB : d_stub ≠ (appFnHeader U).next)
    (hdLive : (d_stub, Tag.nfrcNeg) ∈ rEnd.net.nodes)
    (hOnlyTwo : ∀ p ∈ rEnd.net.nodes, p = ((appFnHeader U).next, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg))
    (hPinStub : rEnd.net.HasWire (.pin 0) (.port d_stub 1))
    (hConnStub : rEnd.net.HasWire (.port d_stub 0) (.port (appFnHeader U).next 0))
    {minStkLen : Nat} {fs₁ fs₂ : List Frame} {z : RefState}
    (hTP : TwoPhaseAgree minStkLen fs₁ fs₂ (refInit allLAPP t) z)
    (hStop : NoActivePair nativeSignature z.net) :
    ∃ gs₁ gs₂ z',
      TwoPhaseAgree minStkLen gs₁ gs₂ (refInit allLAPP (.app U t)) z' ∧
      NoActivePair nativeSignature z'.net ∧
      (gs₁ ++ gs₂).length = fsStub.length + (fs₁ ++ fs₂).length ∧
      (gs₁ ++ gs₂).countP (fun f => f.action.pairing == some false) =
        fsStub.countP (fun f => f.action.pairing == some false) +
          (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some false) ∧
      (gs₁ ++ gs₂).countP (fun f => f.action.pairing == some true) =
        fsStub.countP (fun f => f.action.pairing == some true) +
          (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net := by
  obtain ⟨root_i, root_s, tg_r, hRootPos, hRootMem, hRootWire⟩ := root_arg_endpoint ct
  have sim0 := PolMixOpaqueArgSim.init hU ct hRootPos hRootMem hRootWire
  obtain ⟨gsPre, sMid, fMid, trPre, hActPre, simMid⟩ :=
    sim0.trace ct hRootPos hRootMem trStub hAvoidStub hNoNDStub
  obtain ⟨φ, simShift⟩ := simMid.finish ct hRootPos hRootMem hRootWire hdNeB hdLive hOnlyTwo hPinStub hConnStub
  obtain ⟨midTP, hP1, hND1, hStk1, hP2⟩ := hTP
  obtain ⟨gs1, s1, f1, tr1, hAct1, sim1, hw1⟩ :=
    simShift.trace_with_stk hP1 hND1 hStk1
  obtain ⟨gs2, z', fZ, tr2, hAct2, simZ⟩ := sim1.cmp.trace_noDupPos hP2
  have hGraph : graphOf z'.net = graphOf z.net :=
    (IdentityOperandReduction.graph_of_forward fZ simZ.wfR simZ.wfS simZ.nodes simZ.wires).symm
  have hNoNDPre : ∀ fr ∈ gsPre, ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg) := by
    intro fr hfr
    have hMemAct : fr.action ∈ fsStub.map Frame.action := by
      rw [← hActPre]; exact List.mem_map.mpr ⟨fr, hfr, rfl⟩
    obtain ⟨f0, hf0, hEq⟩ := List.mem_map.mp hMemAct
    rw [← hEq]; exact hNoNDStub f0 hf0
  have hNoND1 : ∀ fr ∈ gs1, ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg) := by
    intro fr hfr
    have hMemAct : fr.action ∈ fs₁.map Frame.action := by
      rw [← hAct1]; exact List.mem_map.mpr ⟨fr, hfr, rfl⟩
    obtain ⟨f0, hf0, hEq⟩ := List.mem_map.mp hMemAct
    rw [← hEq]; exact hND1 f0 hf0
  have hNoNDComb : ∀ fr ∈ gsPre ++ gs1, ¬ (fr.action.positive = .nfrcPos ∧ fr.action.negative = .dupNeg) := by
    intro fr hfr; rcases List.mem_append.mp hfr with h1 | h2
    · exact hNoNDPre fr h1
    · exact hNoND1 fr h2
  have hTP' : TwoPhaseAgree minStkLen (gsPre ++ gs1) gs2 (refInit allLAPP (.app U t)) z' :=
    ⟨s1, trPre.append tr1, hNoNDComb, hw1.prepend trPre.to_compPolMix, tr2⟩
  have hPreLen : gsPre.length = fsStub.length := by
    have := congrArg List.length hActPre; simp at this; exact this
  have h1Len : gs1.length = fs₁.length := by
    have := congrArg List.length hAct1; simp at this; exact this
  have h2Len : gs2.length = fs₂.length := by
    have := congrArg List.length hAct2; simp at this; exact this
  have hCountEq : ∀ {xs ys : List Frame} (p : Action → Bool),
      xs.map Frame.action = ys.map Frame.action →
      xs.countP (fun f => p f.action) = ys.countP (fun f => p f.action) := by
    intro xs ys p hEq; have := congrArg (List.countP p) hEq; simpa [List.countP_map] using this
  refine ⟨gsPre ++ gs1, gs2, z', hTP', compareSimShift_noActivePair simZ hStop, ?_, ?_, ?_, hGraph⟩
  · simp [hPreLen, h1Len, h2Len]
  · simp only [List.countP_append,
      hCountEq (fun a => a.pairing == some false) hActPre,
      hCountEq (fun a => a.pairing == some false) hAct1,
      hCountEq (fun a => a.pairing == some false) hAct2, Nat.add_assoc]
  · simp only [List.countP_append,
      hCountEq (fun a => a.pairing == some true) hActPre,
      hCountEq (fun a => a.pairing == some true) hAct1,
      hCountEq (fun a => a.pairing == some true) hAct2, Nat.add_assoc]

/-- **Parametric `∀ n : Nat` Iterated `PolMix` Wrapper Lifting Theorem (`polMix_lift_iterWrap`)**:
    Iterates `polMix_lift_commWrapper` across `iterWrap U n t` for ALL `n : Nat`, scaling
    commits as `steps * n + len_t`, genuine `COMM`s as `comms * n + comm_t`, `ANN`s as
    `anns * n + ann_t`, with exact `PolMixAncestryAgree` at EVERY step, preserved dynamic
    `StackArena` witness, `NoActivePair`, and identical `graphOf`! -/
theorem polMix_lift_iterWrap (n : Nat) {U t : Term} (hU : U.Closed) (ct : t.Closed)
    {fsStub : List Frame} {rEnd : RefState} {d_stub : Nat}
    (trStub : TraceAgree fsStub (refInit allLAPP (.app U idTerm)) rEnd)
    (hAvoidStub : ∀ f ∈ fsStub, f.positiveId ≠ (appFnHeader U).next ∧ f.negativeId ≠ (appFnHeader U).next)
    (hNoNDStub : ∀ f ∈ fsStub, ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg))
    (hdNeB : d_stub ≠ (appFnHeader U).next)
    (hdLive : (d_stub, Tag.nfrcNeg) ∈ rEnd.net.nodes)
    (hOnlyTwo : ∀ p ∈ rEnd.net.nodes, p = ((appFnHeader U).next, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg))
    (hPinStub : rEnd.net.HasWire (.pin 0) (.port d_stub 1))
    (hConnStub : rEnd.net.HasWire (.port d_stub 0) (.port (appFnHeader U).next 0))
    {minStkLen : Nat} {fs₁ fs₂ : List Frame} {z : RefState}
    (hTP : TwoPhaseAgree minStkLen fs₁ fs₂ (refInit allLAPP t) z)
    (hStop : NoActivePair nativeSignature z.net) :
    ∃ gs₁ gs₂ z',
      TwoPhaseAgree minStkLen gs₁ gs₂ (refInit allLAPP (iterWrap U n t)) z' ∧
      NoActivePair nativeSignature z'.net ∧
      (gs₁ ++ gs₂).length = fsStub.length * n + (fs₁ ++ fs₂).length ∧
      (gs₁ ++ gs₂).countP (fun f => f.action.pairing == some false) =
        fsStub.countP (fun f => f.action.pairing == some false) * n +
          (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some false) ∧
      (gs₁ ++ gs₂).countP (fun f => f.action.pairing == some true) =
        fsStub.countP (fun f => f.action.pairing == some true) * n +
          (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some true) ∧
      graphOf z'.net = graphOf z.net := by
  induction n with
  | zero => exact ⟨fs₁, fs₂, z, hTP, hStop, by simp, by simp, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨g1, g2, z1, hTP1, hStop1, hL1, hC1, hA1, hG1⟩ := ih
    obtain ⟨g1', g2', z2, hTP2, hStop2, hL2, hC2, hA2, hG2⟩ :=
      polMix_lift_commWrapper hU (iterWrap_closed hU ct n)
        trStub hAvoidStub hNoNDStub hdNeB hdLive hOnlyTwo hPinStub hConnStub hTP1 hStop1
    refine ⟨g1', g2', z2, hTP2, hStop2, ?_, ?_, ?_, hG2.trans hG1⟩
    · rw [hL2, hL1, Nat.mul_succ]; omega
    · rw [hC2, hC1, Nat.mul_succ]; omega
    · rw [hA2, hA1, Nat.mul_succ]; omega

/-- **Live Uniform `NearLinearRAM (c = 1)` + `LogWidthRAM (c_w = 300)` Replay for ANY `TraceAgree`**:
    Combines `TraceAgree` with Track 32I's `candW2CompPolMix_uniform_nearLinear_polMix_replay`! -/
theorem traceAgree_nearLinear_replay {t : Term} (ct : t.Closed) {fs : List Frame} {z : RefState}
    (tr : TraceAgree fs (refInit allLAPP t) z) :
    let u := fs.length
    let arena := (candW2CompRecords z).1
    Trace (RefFire compPolMixOracle) fs (refInit allLAPP t) z ∧
    Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
    PolMixAncestryInvariant z ∧
    arena.WellFormed ∧
    arena.nodes.length ≤ 2 + 4 * u ∧
    (∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) allLAPP t ct) gz ∧
      (hcs.map HardwareCharge.base).filterMap Charge.commit = fs.map Frame.action ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 8 * u ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot allLAPP t).nodes.length + u) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP t))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
        nearLinearBound 22800 1 (compileRoot allLAPP t).nodes.length u ∧
      (NoActivePair nativeSignature z.net → Terminal (RunStep (candW2CompPolMix arena)) gz) ∧
      (∀ nf, ReadsRoot z.net nf → readsDecorated gz.val nf)) := by
  have hComp := tr.to_compPolMix
  have hCmp := tr.to_compareRequests
  have hWfZ : z.net.WellFormed nativeSignature [.neg] := by
    have hWf : ∀ {o : Oracle} {xs : List Frame} {a b : RefState},
        a.net.WellFormed nativeSignature [.neg] → Trace (RefFire o) xs a b → b.net.WellFormed nativeSignature [.neg] := by
      intro o xs a b wf t0; induction t0 with
      | nil => exact wf
      | cons step _ ih =>
        cases step with
        | fire live patch => exact ih (contract_wellFormed wf live (nativeRhs_valid _ _ _ _ patch))
    exact hWf (compileRoot_wellFormed allLAPP t ct) hComp
  have hEq := candW2CompHistory_equiv_31G (refInitialNet z) z.past
  have hInv : PolMixAncestryInvariant z := ⟨hWfZ, hEq.2.1, tr.end_agree⟩
  obtain ⟨wfA, hLenA, hcs, gz, hTrM, hCom, _, hUB, hPeak, hWork, hTerm, hRead⟩ :=
    candW2CompPolMix_uniform_nearLinear_polMix_replay ct hComp
  exact ⟨hComp, hCmp, hInv, wfA, hLenA, ⟨hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm, hRead⟩⟩

/-! ### 7.2F Fast Linear Cached Executable Auditors (`polMixWrapperAudit` & `polMixBaseAudit`) -/

def lookupRecCache (tbl : List ((Nat × Tag) × Record31G)) (id : Nat) (tg : Tag) : Option Record31G :=
  match tbl with
  | [] => none
  | ((k, t), r) :: rest => if k == id && t == tg then some r else lookupRecCache rest id tg

def lookupReqCache (tbl : List (Nat × Option ResidualRequests.Descriptor)) (id : Nat) :
    Option (Option ResidualRequests.Descriptor) :=
  match tbl with
  | [] => none
  | (k, d) :: rest => if k == id then some d else lookupReqCache rest id

def compareDescOpt : Option ResidualRequests.Descriptor → Option ResidualRequests.Descriptor → Bool
  | some dp, some dn => (dp.owner, dp.base.cut) == (dn.owner, dn.base.cut)
  | _, _ => false

def allPairsAgreeB (g : Net Tag)
    (recs : List ((Nat × Tag) × Record31G))
    (reqs : List (Nat × Option ResidualRequests.Descriptor)) : Bool :=
  (PortOrigin.First.moves g).all fun m =>
    if m.a == .dupPos && m.b == .dupNeg then
      match lookupRecCache recs m.i .dupPos, lookupRecCache recs m.j .dupNeg,
            lookupReqCache reqs m.i, lookupReqCache reqs m.j with
      | some rP, some rN, some dP, some dN =>
        polMixDecision31G rP rN == compareDescOpt dP dN
      | _, _, _, _ => false
    else true

def liveMaxStkB (g : Net Tag) (recs : List ((Nat × Tag) × Record31G)) : Nat :=
  g.nodes.foldl (fun acc (m, tg) =>
    if !isCoreTrackTagB tg then acc
    else match lookupRecCache recs m tg with
    | none => acc
    | some r => max acc (stripOnes r.stk).length) 0

structure CachedState where
  r : RefState
  recs : List ((Nat × Tag) × Record31G)
  reqs : List (Nat × Option ResidualRequests.Descriptor)
  maxStk : Nat

def initCached (t : Term) : CachedState :=
  let r0 := refInit allLAPP t
  let recs0 := r0.net.nodes.map fun (id, tg) => ((id, tg), initRecord31G r0.net id tg)
  let reqs0 := r0.net.nodes.map fun (id, _) =>
    (id, (SourceForkRequests.lookup allLAPP t id).map ResidualRequests.Descriptor.initial)
  ⟨r0, recs0, reqs0, liveMaxStkB r0.net recs0⟩

def bornReqOf (a b : Tag) (bit : Bool)
    (dP dN : Option ResidualRequests.Descriptor) (k : Nat) :
    Option ResidualRequests.Descriptor :=
  match (actionOf a b bit).pairing with
  | some true => none
  | some false => do
    let p ← dP
    let n ← dN
    FrontCopyFanHistory.born p n k
  | none =>
    if a == .dupPos then dP.map ResidualRequests.Descriptor.asFront
    else if b == .dupNeg then dN.map ResidualRequests.Descriptor.asFront
    else none

def stepCached (avoidOpt : Option Nat) (forbidND : Bool) (st : CachedState) : Option CachedState := do
  if !allPairsAgreeB st.r.net st.recs st.reqs then none
  else
    let moves := match avoidOpt with
      | none => PortOrigin.First.moves st.r.net
      | some av => (PortOrigin.First.moves st.r.net).filter (fun m => m.i != av && m.j != av)
    let m ← moves.head?
    if forbidND && (m.a == .nfrcPos && m.b == .dupNeg) then none
    else
      let rA ← lookupRecCache st.recs m.i m.a
      let rB ← lookupRecCache st.recs m.j m.b
      let dA ← lookupReqCache st.reqs m.i
      let dB ← lookupReqCache st.reqs m.j
      let same := polMixDecision31G rA rB
      let bit := if m.a == .dupPos && m.b == .dupNeg then same else false
      let rhs ← nativeRhs bit m.a m.b
      let r' : RefState :=
        ⟨contract nativeSignature st.r.net m.i m.j m.a m.b rhs,
         ⟨st.r.net, m.i, m.j, actionOf m.a m.b bit⟩ :: st.r.past⟩
      let newRecs := rhs.nodes.map fun (k, tg) =>
        ((st.r.net.nextId + k, tg), absorbedChildRecord31G m.a m.b same rA rB k tg)
      let newReqs := rhs.nodes.map fun (k, _) =>
        (st.r.net.nextId + k, bornReqOf m.a m.b bit dA dB k)
      let recs' := newRecs ++ st.recs
      let reqs' := newReqs ++ st.reqs
      some ⟨r', recs', reqs', max st.maxStk (liveMaxStkB r'.net recs')⟩

def runCached (avoidOpt : Option Nat) (forbidND : Bool) : Nat → CachedState → CachedState
  | 0, st => st
  | n + 1, st => match stepCached avoidOpt forbidND st with
    | none => st
    | some st' => runCached avoidOpt forbidND n st'

def noDupPosB (g : Net Tag) : Bool :=
  g.nodes.all fun (_, tg) => tg != .dupPos

def stepNoDupPos (r : RefState) : Option RefState := do
  if !noDupPosB r.net then none
  else
    let m ← (PortOrigin.First.moves r.net).head?
    let rhs ← nativeRhs false m.a m.b
    some ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,
      ⟨r.net, m.i, m.j, actionOf m.a m.b false⟩ :: r.past⟩

def runNoDupPos : Nat → RefState → RefState
  | 0, r => r
  | n + 1, r => match stepNoDupPos r with
    | none => r
    | some r' => runNoDupPos n r'

def hasWireB (g : Net Tag) (u v : Endpoint) : Bool :=
  g.wires.any fun w => (w.1 == u && w.2 == v) || (w.1 == v && w.2 == u)

private theorem hasWire_of_hasWireB {g : Net Tag} {u v : Endpoint} (h : hasWireB g u v = true) :
    g.HasWire u v := by
  obtain ⟨⟨a, b⟩, hmem, hEq⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hEq
  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl hmem
  · exact .inr hmem

/-- Fast linear executable auditor for a closed wrapper `U` on opaque stub `(.app U idTerm)`. -/
def polMixWrapperAudit (U : Term) (fuel steps comms anns d_stub : Nat) : Bool :=
  let B := (appFnHeader U).next
  let stEnd := runCached (some B) true fuel (initCached (.app U idTerm))
  allPairsAgreeB stEnd.r.net stEnd.recs stEnd.reqs &&
  (d_stub != B) &&
  (stEnd.r.past.length == steps) &&
  (stEnd.r.past.countP (fun f => f.action.pairing == some false) == comms) &&
  (stEnd.r.past.countP (fun f => f.action.pairing == some true) == anns) &&
  (stEnd.r.net.nodes.any (fun p => p == (d_stub, Tag.nfrcNeg))) &&
  (stEnd.r.net.nodes.all (fun p => p == (B, Tag.lam) || p == (d_stub, Tag.nfrcNeg))) &&
  hasWireB stEnd.r.net (.pin 0) (.port d_stub 1) &&
  hasWireB stEnd.r.net (.port d_stub 0) (.port B 0)

/-- Fast linear executable auditor for a closed base term `t` with two-phase split
    (`phase1Steps` with zero `nfrcPos×dupNeg` + `phase2Steps` with zero live `.dupPos`),
    dynamic stack-length witness `≥ minStkLen`, normal-form check, and `ReadsRoot expectedNf`. -/
def polMixBaseAudit (t : Term) (phase1Steps phase2Steps comms anns minStkLen : Nat) (expectedNf : Term) : Bool :=
  let st1 := runCached none true phase1Steps (initCached t)
  let r2 := runNoDupPos phase2Steps st1.r
  allPairsAgreeB st1.r.net st1.recs st1.reqs &&
  (st1.r.past.length == phase1Steps) &&
  (minStkLen <= st1.maxStk) &&
  noDupPosB st1.r.net &&
  noDupPosB r2.net &&
  (PortOrigin.First.moves r2.net).isEmpty &&
  (r2.past.length == phase1Steps + phase2Steps) &&
  (r2.past.countP (fun f => f.action.pairing == some false) == comms) &&
  (r2.past.countP (fun f => f.action.pairing == some true) == anns) &&
  (Readback.graphRoot? (graphOf r2.net) == some expectedNf)

/-! #### Soundness of `polMixWrapperAudit` and `polMixBaseAudit` -/

private structure CachedInv (t : Term) (st : CachedState) : Prop where
  baseEq : (fun id => (SourcePlacementRecovery.fork? st.r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP t
  recOk : ∀ m tg, (m, tg) ∈ st.r.net.nodes → lookupRecCache st.recs m tg = some (records31G st.r m tg)
  reqOk : ∀ m tg, (m, tg) ∈ st.r.net.nodes →
    lookupReqCache st.reqs m = some (FrontCopyFanHistory.requestAt st.r m)

private theorem lookupRecCache_map_mem {l : List (Nat × Tag)} {f : Nat → Tag → Record31G}
    {m : Nat} {tg : Tag} (hm : (m, tg) ∈ l) :
    lookupRecCache (l.map fun p => (p, f p.1 p.2)) m tg = some (f m tg) := by
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    simp only [List.map_cons, lookupRecCache]
    by_cases h : k = m ∧ t = tg
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have hbf : (k == m && t == tg) = false := by
        cases h1 : (k == m) <;> cases h2 : (t == tg) <;> simp_all
      rw [hbf]
      rcases List.mem_cons.mp hm with hEq | hTl
      · exact False.elim (h (Prod.mk.inj hEq.symm))
      · exact ih hTl

private theorem lookupReqCache_map_mem {l : List (Nat × Tag)} {f : Nat → Option ResidualRequests.Descriptor}
    {m : Nat} {tg : Tag} (hm : (m, tg) ∈ l) :
    lookupReqCache (l.map fun p => (p.1, f p.1)) m = some (f m) := by
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    simp only [List.map_cons, lookupReqCache]
    by_cases h : k = m
    · subst h; simp
    · simp only [beq_false_of_ne h]
      rcases List.mem_cons.mp hm with hEq | hTl
      · exact False.elim (h (Prod.mk.inj hEq.symm).1)
      · exact ih hTl

private theorem lookupRecCache_append_left {xs ys : List ((Nat × Tag) × Record31G)} {m : Nat} {tg : Tag} {v : Record31G}
    (h : lookupRecCache xs m tg = some v) : lookupRecCache (xs ++ ys) m tg = some v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨⟨k, t⟩, r⟩
    simp only [List.cons_append, lookupRecCache] at h ⊢
    split at h <;> simp_all

private theorem lookupRecCache_append_right {xs ys : List ((Nat × Tag) × Record31G)} {m : Nat} {tg : Tag}
    (hNot : ∀ p ∈ xs, p.1.1 ≠ m) : lookupRecCache (xs ++ ys) m tg = lookupRecCache ys m tg := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨k, t⟩, r⟩
    have hNe : k ≠ m := hNot _ List.mem_cons_self
    simp only [List.cons_append, lookupRecCache, beq_false_of_ne hNe, Bool.false_and]
    exact ih (fun p hp => hNot p (List.mem_cons_of_mem _ hp))

private theorem lookupReqCache_append_left {xs ys : List (Nat × Option ResidualRequests.Descriptor)}
    {m : Nat} {v : Option ResidualRequests.Descriptor}
    (h : lookupReqCache xs m = some v) : lookupReqCache (xs ++ ys) m = some v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    simp only [List.cons_append, lookupReqCache] at h ⊢
    split at h <;> simp_all

private theorem lookupReqCache_append_right {xs ys : List (Nat × Option ResidualRequests.Descriptor)} {m : Nat}
    (hNot : ∀ p ∈ xs, p.1 ≠ m) : lookupReqCache (xs ++ ys) m = lookupReqCache ys m := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    have hNe : k ≠ m := hNot _ List.mem_cons_self
    simp only [List.cons_append, lookupReqCache, beq_false_of_ne hNe]
    exact ih (fun p hp => hNot p (List.mem_cons_of_mem _ hp))

private theorem initCached_inv {t : Term} (ct : t.Closed) : CachedInv t (initCached t) := by
  have hBase := base_of_steps (o := FrontCopyFanHistory.compareRequests) (A := allLAPP) ct (k := 0) .nil
  refine ⟨hBase, ?_, ?_⟩
  · intro m tg hm
    exact lookupRecCache_map_mem (f := initRecord31G (compileRoot allLAPP t)) hm
  · intro m tg hm
    have h1 := lookupReqCache_map_mem
      (f := fun id => (SourceForkRequests.lookup allLAPP t id).map ResidualRequests.Descriptor.initial) hm
    change lookupReqCache (initCached t).reqs m = some (FrontCopyFanHistory.requestAt (refInit allLAPP t) m)
    rw [FrontCopyFanHistory.requestAt, hBase]
    exact h1

private theorem allPairsAgreeB_sound {t : Term} {st : CachedState}
    (hInv : CachedInv t st) (hAgree : allPairsAgreeB st.r.net st.recs st.reqs = true) :
    PolMixAncestryAgree st.r := by
  apply polMixAncestryAgree_of_raw31G
  intro p n hAct
  have hMem := (PortOrigin.First.mem_moves st.r.net ⟨p, n, .dupPos, .dupNeg⟩).mpr hAct
  have h1 := List.all_eq_true.mp hAgree ⟨p, n, .dupPos, .dupNeg⟩ hMem
  dsimp only at h1
  rw [hInv.recOk p .dupPos hAct.2.1, hInv.recOk n .dupNeg hAct.2.2.1,
      hInv.reqOk p .dupPos hAct.2.1, hInv.reqOk n .dupNeg hAct.2.2.1] at h1
  have hEq := beq_iff_eq.mp h1
  have hCmp : compareDescOpt (FrontCopyFanHistory.requestAt st.r p) (FrontCopyFanHistory.requestAt st.r n) =
      FrontCopyFanHistory.compareRequests st.r p n := by
    unfold compareDescOpt FrontCopyFanHistory.compareRequests FrontCopyFanHistory.keyAt
    cases FrontCopyFanHistory.requestAt st.r p <;> cases FrontCopyFanHistory.requestAt st.r n <;> rfl
  exact hEq.trans hCmp

private theorem liveMaxStkB_witness {t : Term} {st : CachedState} (hInv : CachedInv t st)
    (hPos : 0 < liveMaxStkB st.r.net st.recs) :
    ∃ m tg, (m, tg) ∈ st.r.net.nodes ∧ CoreTrackTag tg ∧
      liveMaxStkB st.r.net st.recs ≤ (stripOnes (records31G st.r m tg).stk).length := by
  have hFold : ∀ (l : List (Nat × Tag)) (acc : Nat),
      (∀ p ∈ l, p ∈ st.r.net.nodes) →
      let res := l.foldl (fun a (m, tg) =>
        if !isCoreTrackTagB tg then a
        else match lookupRecCache st.recs m tg with
        | none => a
        | some r => max a (stripOnes r.stk).length) acc
      res = acc ∨ ∃ m tg, (m, tg) ∈ st.r.net.nodes ∧ CoreTrackTag tg ∧
        res ≤ (stripOnes (records31G st.r m tg).stk).length := by
    intro l
    induction l with
    | nil => intro acc _; exact .inl rfl
    | cons hd tl ih =>
      intro acc hSub
      rcases hd with ⟨m, tg⟩
      simp only [List.foldl_cons]
      have hHdIn : (m, tg) ∈ st.r.net.nodes := hSub (m, tg) List.mem_cons_self
      have hTlSub : ∀ p ∈ tl, p ∈ st.r.net.nodes := fun p hp => hSub p (List.mem_cons_of_mem _ hp)
      cases hCore : isCoreTrackTagB tg with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ih acc hTlSub
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hInv.recOk m tg hHdIn]
        rcases ih (max acc (stripOnes (records31G st.r m tg).stk).length) hTlSub with hEq | hWit
        · by_cases hLe : (stripOnes (records31G st.r m tg).stk).length ≤ acc
          · left; rw [hEq, Nat.max_eq_left hLe]
          · right; exact ⟨m, tg, hHdIn, coreTrackTag_of_bool hCore, by rw [hEq]; omega⟩
        · exact .inr hWit
  rcases hFold st.r.net.nodes 0 (fun _ h => h) with h0 | hWit
  · change liveMaxStkB st.r.net st.recs = 0 at h0; omega
  · exact hWit

private theorem stepCached_sound {t : Term} {avoidOpt : Option Nat} {forbidND : Bool}
    {st st' : CachedState} (hInv : CachedInv t st)
    (hStep : stepCached avoidOpt forbidND st = some st') :
    ∃ f,
      PolMixAncestryAgree st.r ∧
      RefFire compPolMixOracle st.r f st'.r ∧
      RefFire FrontCopyFanHistory.compareRequests st.r f st'.r ∧
      (∀ av, avoidOpt = some av → f.positiveId ≠ av ∧ f.negativeId ≠ av) ∧
      (forbidND = true → ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)) ∧
      CachedInv t st' ∧
      st'.r.past = f :: st.r.past ∧
      (st'.maxStk = st.maxStk ∨
        ∃ m tg, (m, tg) ∈ st'.r.net.nodes ∧ CoreTrackTag tg ∧
          st'.maxStk ≤ (stripOnes (records31G st'.r m tg).stk).length) := by
  unfold stepCached at hStep
  cases hAg : allPairsAgreeB st.r.net st.recs st.reqs with
  | false => simp [hAg] at hStep
  | true =>
    simp only [hAg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hStep
    cases hm : (match avoidOpt with
      | none => PortOrigin.First.moves st.r.net
      | some av => (PortOrigin.First.moves st.r.net).filter (fun m => m.i != av && m.j != av)).head? with
    | none => rw [hm] at hStep; cases hStep
    | some m =>
      rw [hm] at hStep; dsimp only at hStep
      cases hND : (forbidND && (m.a == .nfrcPos && m.b == .dupNeg)) with
      | true => simp [hND] at hStep
      | false =>
        simp only [hND, Bool.false_eq_true, ↓reduceIte] at hStep
        have hMemMoves : m ∈ PortOrigin.First.moves st.r.net ∧
            (∀ av, avoidOpt = some av → m.i ≠ av ∧ m.j ≠ av) := by
          cases avoidOpt with
          | none => exact ⟨List.mem_of_mem_head? hm, fun _ h => by cases h⟩
          | some av =>
            obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_of_mem_head? hm)
            simp only [Bool.and_eq_true, bne_iff_ne] at h2
            exact ⟨h1, fun av' hEq => by cases hEq; exact h2⟩
        have live := (PortOrigin.First.mem_moves st.r.net m).mp hMemMoves.1
        rw [hInv.recOk m.i m.a live.2.1, hInv.recOk m.j m.b live.2.2.1,
            hInv.reqOk m.i m.a live.2.1, hInv.reqOk m.j m.b live.2.2.1] at hStep
        dsimp only at hStep
        cases hRhs : nativeRhs (if (m.a == .dupPos && m.b == .dupNeg) = true
            then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false) m.a m.b with
        | none => rw [hRhs] at hStep; cases hStep
        | some rhs =>
          rw [hRhs] at hStep; cases hStep
          have hAgree := allPairsAgreeB_sound hInv hAg
          have hBitEq : (if (m.a == .dupPos && m.b == .dupNeg) = true
              then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false) =
              compPolMixOracle st.r m.i m.j ∨ ¬ (m.a = .dupPos ∧ m.b = .dupNeg) := by
            by_cases hfan : m.a = .dupPos ∧ m.b = .dupNeg
            · left; obtain ⟨ha, hb⟩ := hfan
              have hEq31 := candW2CompHistory_equiv_31G (refInitialNet st.r) st.r.past
              have hDec := RecordEquiv.decision_eq hEq31.1 (hEq31.2.2.1 m.i .dupPos) (hEq31.2.2.1 m.j .dupNeg)
              simp only [ha, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              exact hDec.symm
            · exact .inr hfan
          have hActEq : actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
              then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false) =
              actionOf m.a m.b (compPolMixOracle st.r m.i m.j) := by
            rcases hBitEq with hEq | hnf
            · rw [hEq]
            · unfold actionOf
              have hbf : (m.a == .dupPos && m.b == .dupNeg) = false := by
                cases h1 : m.a <;> cases h2 : m.b <;> simp_all
              simp [hbf]
          have hRhsComp : nativeRhs (compPolMixOracle st.r m.i m.j) m.a m.b = some rhs := by
            rcases hBitEq with hEq | hnf
            · rw [← hEq]; exact hRhs
            · have hIndep : ∀ b1 b2, nativeRhs b1 m.a m.b = nativeRhs b2 m.a m.b := by
                intro b1 b2; cases h1 : m.a <;> cases h2 : m.b <;> cases b1 <;> cases b2 <;>
                  first | rfl | exact (hnf ⟨h1, h2⟩).elim
              rw [hIndep _ _]; exact hRhs
          let fNew : Frame := ⟨st.r.net, m.i, m.j, actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)⟩
          let rNew : RefState := ⟨contract nativeSignature st.r.net m.i m.j m.a m.b rhs, fNew :: st.r.past⟩
          have stepComp : RefFire compPolMixOracle st.r fNew rNew := by
            change RefFire compPolMixOracle st.r
              ⟨st.r.net, m.i, m.j, actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)⟩
              ⟨contract nativeSignature st.r.net m.i m.j m.a m.b rhs,
               ⟨st.r.net, m.i, m.j, actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)⟩ :: st.r.past⟩
            rw [hActEq]; exact RefFire.fire live hRhsComp
          have stepCmp := hAgree.step_to_compareRequests stepComp
          have hBase' := base_preserved_step stepComp hInv.baseEq
          have hRecOk' : ∀ m0 tg0, (m0, tg0) ∈ rNew.net.nodes →
              lookupRecCache ((rhs.nodes.map fun (k, tg) =>
                ((st.r.net.nextId + k, tg),
                  absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b))
                    (records31G st.r m.i m.a) (records31G st.r m.j m.b) k tg)) ++ st.recs) m0 tg0 =
                some (records31G rNew m0 tg0) := by
            intro m0 tg0 hm0
            rw [FanExchangeGraph.contract_member] at hm0
            rcases hm0 with ⟨hmOld, _, _⟩ | ⟨k, hk, rfl⟩
            · have hlt := st.r.net.lt_nextId_of_mem hmOld
              rw [lookupRecCache_append_right (fun p hp => by
                obtain ⟨⟨k', _⟩, _, rfl⟩ := List.mem_map.mp hp; dsimp only; omega)]
              rw [records31G_preserved_step stepComp hlt tg0]
              exact hInv.recOk m0 tg0 hmOld
            · rw [records31G_born_step stepComp k tg0]
              have hPId : fNew.positiveId = m.i := rfl
              have hNId : fNew.negativeId = m.j := rfl
              have hPA : fNew.action.positive = m.a := rfl
              have hNA : fNew.action.negative = m.b := rfl
              dsimp only; rw [hPId, hNId, hPA, hNA]
              apply lookupRecCache_append_left
              have hMap : (rhs.nodes.map fun (k, tg) =>
                  ((st.r.net.nextId + k, tg),
                    absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b))
                      (records31G st.r m.i m.a) (records31G st.r m.j m.b) k tg)) =
                  ((rhs.nodes.map fun p => (st.r.net.nextId + p.1, p.2)).map fun q =>
                    (q, absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b))
                      (records31G st.r m.i m.a) (records31G st.r m.j m.b) (q.1 - st.r.net.nextId) q.2)) := by
                simp only [List.map_map]; apply List.map_congr_left
                rintro ⟨k', tg'⟩ _; simp [Nat.add_sub_cancel_left]
              rw [hMap]
              have hMem := lookupRecCache_map_mem (l := rhs.nodes.map fun p => (st.r.net.nextId + p.1, p.2))
                (f := fun id tg => absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b))
                  (records31G st.r m.i m.a) (records31G st.r m.j m.b) (id - st.r.net.nextId) tg)
                (List.mem_map.mpr ⟨(k, tg0), hk, rfl⟩)
              simpa [Nat.add_sub_cancel_left] using hMem
          have hReqOk' : ∀ m0 tg0, (m0, tg0) ∈ rNew.net.nodes →
              lookupReqCache ((rhs.nodes.map fun (k, _) =>
                (st.r.net.nextId + k, bornReqOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                  then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)
                  (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j) k)) ++ st.reqs) m0 =
                some (FrontCopyFanHistory.requestAt rNew m0) := by
            intro m0 tg0 hm0
            rw [FanExchangeGraph.contract_member] at hm0
            rcases hm0 with ⟨hmOld, hmi, hmj⟩ | ⟨k, hk, rfl⟩
            · have hlt := st.r.net.lt_nextId_of_mem hmOld
              rw [lookupReqCache_append_right (fun p hp => by
                obtain ⟨⟨k', _⟩, _, rfl⟩ := List.mem_map.mp hp; dsimp only; omega)]
              simp only [FrontCopyFanHistory.requestAt, hBase']
              rw [request_preserved_step stepComp hmOld hmi hmj]
              simpa only [FrontCopyFanHistory.requestAt, hInv.baseEq] using hInv.reqOk m0 tg0 hmOld
            · simp only [FrontCopyFanHistory.requestAt, hBase']
              rw [request_born_step stepComp k]
              apply lookupReqCache_append_left
              have hBornEq : bornReqOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                  then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)
                  (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j) k =
                  match (actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                    then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)).pairing with
                  | some true => none
                  | some false => do
                    let p ← FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.i
                    let n ← FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.j
                    FrontCopyFanHistory.born p n k
                  | none =>
                    if m.a = .dupPos then
                      (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.i).map ResidualRequests.Descriptor.asFront
                    else if m.b = .dupNeg then
                      (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.j).map ResidualRequests.Descriptor.asFront
                    else none := by
                unfold bornReqOf
                simp only [FrontCopyFanHistory.requestAt, hInv.baseEq]
                cases (actionOf m.a m.b _).pairing with
                | some b => cases b <;> rfl
                | none =>
                  by_cases ha : m.a = .dupPos
                  · simp [ha]
                  · by_cases hb : m.b = .dupNeg
                    · simp [ha, hb]
                    · simp [ha, hb]
              change lookupReqCache _ (st.r.net.nextId + k) =
                some (match (actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                  then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)).pairing with
                | some true => none
                | some false => do
                  let p ← FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.i
                  let n ← FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.j
                  FrontCopyFanHistory.born p n k
                | none =>
                  if m.a = .dupPos then
                    (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.i).map ResidualRequests.Descriptor.asFront
                  else if m.b = .dupNeg then
                    (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP t) st.r.past m.j).map ResidualRequests.Descriptor.asFront
                  else none)
              rw [← hBornEq]
              let bitV := if (m.a == .dupPos && m.b == .dupNeg) = true
                then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false
              change lookupReqCache (rhs.nodes.map fun (k', _) =>
                  (st.r.net.nextId + k', bornReqOf m.a m.b bitV
                    (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j) k'))
                  (st.r.net.nextId + k) = _
              have hMap : (rhs.nodes.map fun (k', _) =>
                  (st.r.net.nextId + k', bornReqOf m.a m.b bitV
                    (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j) k')) =
                  ((rhs.nodes.map fun p => (st.r.net.nextId + p.1, p.2)).map fun q =>
                    (q.1, bornReqOf m.a m.b bitV
                      (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j)
                      (q.1 - st.r.net.nextId))) := by
                simp only [List.map_map]; apply List.map_congr_left
                rintro ⟨k', _⟩ _; simp [Nat.add_sub_cancel_left]
              rw [hMap]
              have hMem := lookupReqCache_map_mem (l := rhs.nodes.map fun p => (st.r.net.nextId + p.1, p.2))
                (f := fun id => bornReqOf m.a m.b bitV
                  (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j)
                  (id - st.r.net.nextId))
                (List.mem_map.mpr ⟨(k, tg0), hk, rfl⟩)
              dsimp only at hMem
              rw [Nat.add_sub_cancel_left] at hMem
              exact hMem
          let recsNew :=
            (rhs.nodes.map fun (k, tg) =>
              ((st.r.net.nextId + k, tg), absorbedChildRecord31G m.a m.b (polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b))
                (records31G st.r m.i m.a) (records31G st.r m.j m.b) k tg)) ++ st.recs
          let reqsNew :=
            (rhs.nodes.map fun (k, _) =>
              (st.r.net.nextId + k, bornReqOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)
                (FrontCopyFanHistory.requestAt st.r m.i) (FrontCopyFanHistory.requestAt st.r m.j) k)) ++ st.reqs
          let stNext : CachedState :=
            ⟨⟨contract nativeSignature st.r.net m.i m.j m.a m.b rhs,
              ⟨st.r.net, m.i, m.j, actionOf m.a m.b (if (m.a == .dupPos && m.b == .dupNeg) = true
                then polMixDecision31G (records31G st.r m.i m.a) (records31G st.r m.j m.b) else false)⟩ :: st.r.past⟩,
             recsNew,
             reqsNew,
             max st.maxStk (liveMaxStkB (contract nativeSignature st.r.net m.i m.j m.a m.b rhs) recsNew)⟩
          have hInv' : CachedInv t stNext := ⟨hBase', hRecOk', hReqOk'⟩
          have hMaxWit : max st.maxStk (liveMaxStkB stNext.r.net stNext.recs) = st.maxStk ∨
              ∃ m0 tg0, (m0, tg0) ∈ stNext.r.net.nodes ∧ CoreTrackTag tg0 ∧
                max st.maxStk (liveMaxStkB stNext.r.net stNext.recs) ≤ (stripOnes (records31G stNext.r m0 tg0).stk).length := by
            by_cases hLe : liveMaxStkB stNext.r.net stNext.recs ≤ st.maxStk
            · exact .inl (Nat.max_eq_left hLe)
            · right
              obtain ⟨m0, tg0, hm0, htg0, hL0⟩ := liveMaxStkB_witness hInv' (by omega)
              exact ⟨m0, tg0, hm0, htg0, by omega⟩
          refine ⟨_, hAgree, stepComp, stepCmp, hMemMoves.2, ?_, hInv', rfl, hMaxWit⟩
          intro hF ⟨hA, hB⟩
          change m.a = .nfrcPos at hA; change m.b = .dupNeg at hB
          simp [hF, hA, hB] at hND

private theorem runCached_sound {t : Term} {avoidOpt : Option Nat} {forbidND : Bool}
    {fuel : Nat} {st : CachedState} (hInv : CachedInv t st)
    (hEndAgree : allPairsAgreeB (runCached avoidOpt forbidND fuel st).r.net
      (runCached avoidOpt forbidND fuel st).recs (runCached avoidOpt forbidND fuel st).reqs = true) :
    let stEnd := runCached avoidOpt forbidND fuel st
    ∃ fs,
      TraceAgree fs st.r stEnd.r ∧
      (∀ f ∈ fs, ∀ av, avoidOpt = some av → f.positiveId ≠ av ∧ f.negativeId ≠ av) ∧
      (∀ f ∈ fs, forbidND = true → ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)) ∧
      stEnd.r.past = fs.reverse ++ st.r.past ∧
      (stEnd.maxStk = st.maxStk ∨ HasStkWitness stEnd.maxStk fs st.r) := by
  induction fuel generalizing st with
  | zero =>
    exact ⟨[], .nil (allPairsAgreeB_sound hInv hEndAgree), by simp, by simp, rfl, .inl rfl⟩
  | succ fuel ih =>
    unfold runCached at hEndAgree ⊢
    cases hs : stepCached avoidOpt forbidND st with
    | none =>
      rw [hs] at hEndAgree
      exact ⟨[], .nil (allPairsAgreeB_sound hInv hEndAgree), by simp, by simp, rfl, .inl rfl⟩
    | some st1 =>
      rw [hs] at hEndAgree
      obtain ⟨f, hAg, stepComp, stepCmp, hAv, hND, hInv1, hPast1, hMax1⟩ := stepCached_sound hInv hs
      obtain ⟨fs, tr, hAvs, hNDs, hPastEnd, hMaxEnd⟩ := ih hInv1 hEndAgree
      refine ⟨f :: fs, .cons hAg stepComp stepCmp tr, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | tl
        · exact hAv
        · exact hAvs x tl
      · intro x hx; rcases List.mem_cons.mp hx with rfl | tl
        · exact hND
        · exact hNDs x tl
      · rw [hPastEnd, hPast1]; simp [List.append_assoc]
      · rcases hMaxEnd with hEq1 | hWit1
        · rcases hMax1 with hEq0 | ⟨m0, tg0, hm0, htg0, hL0⟩
          · exact .inl (hEq1.trans hEq0)
          · right
            refine ⟨[f], fs, st1.r, rfl, .cons stepComp .nil, m0, tg0, hm0, htg0, ?_⟩
            rw [decodeStk_len_eq_stripOnes, hEq1]; exact hL0
        · right; exact hWit1.prepend (.cons stepComp .nil)

private theorem noDupPos_of_bool {g : Net Tag} (h : noDupPosB g = true) :
    ∀ p, (p, .dupPos) ∉ g.nodes := by
  intro p hp
  have := List.all_eq_true.mp h (p, .dupPos) hp
  simp at this

private theorem stepNoDupPos_sound {r r' : RefState} (h : stepNoDupPos r = some r') :
    ∃ f, (∀ p, (p, .dupPos) ∉ r.net.nodes) ∧
      RefFire FrontCopyFanHistory.compareRequests r f r' ∧
      r'.past = f :: r.past := by
  unfold stepNoDupPos at h
  cases h0 : noDupPosB r.net with
  | false => simp [h0] at h
  | true =>
    simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
    cases hm : (PortOrigin.First.moves r.net).head? with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h; dsimp only at h
      cases hRhs : nativeRhs false m.a m.b with
      | none => rw [hRhs] at h; cases h
      | some rhs =>
        rw [hRhs] at h; cases h
        have hNo := noDupPos_of_bool h0
        have live := (PortOrigin.First.mem_moves r.net m).mp (List.mem_of_mem_head? hm)
        have hNotFan : ¬ (m.a = .dupPos ∧ m.b = .dupNeg) := fun ⟨ha, _⟩ => hNo m.i (ha ▸ live.2.1)
        have hRhsCmp : nativeRhs (FrontCopyFanHistory.compareRequests r m.i m.j) m.a m.b = some rhs := by
          cases hc : FrontCopyFanHistory.compareRequests r m.i m.j
          · exact hRhs
          · exact (oracle_irrelevant_off_fans m.a m.b hNotFan).symm.trans hRhs
        have hAct : actionOf m.a m.b false = actionOf m.a m.b (FrontCopyFanHistory.compareRequests r m.i m.j) := by
          unfold actionOf
          have hbf : (m.a == .dupPos && m.b == .dupNeg) = false := by
            cases h1 : m.a <;> cases h2 : m.b <;> simp_all
          simp [hbf]
        rw [hAct]
        exact ⟨_, hNo, RefFire.fire live hRhsCmp, rfl⟩

private theorem runNoDupPos_sound {fuel : Nat} {r : RefState}
    (hEnd : noDupPosB (runNoDupPos fuel r).net = true) :
    ∃ fs, NoDupPosTrace fs r (runNoDupPos fuel r) ∧
      (runNoDupPos fuel r).past = fs.reverse ++ r.past := by
  induction fuel generalizing r with
  | zero => exact ⟨[], .nil (noDupPos_of_bool hEnd), rfl⟩
  | succ fuel ih =>
    unfold runNoDupPos at hEnd ⊢
    cases hs : stepNoDupPos r with
    | none => rw [hs] at hEnd; exact ⟨[], .nil (noDupPos_of_bool hEnd), rfl⟩
    | some r1 =>
      rw [hs] at hEnd
      obtain ⟨f, h0, step, hPast1⟩ := stepNoDupPos_sound hs
      obtain ⟨fs, tr, hPastEnd⟩ := ih hEnd
      exact ⟨f :: fs, .cons h0 step tr, by rw [hPastEnd, hPast1]; simp [List.append_assoc]⟩

theorem polMixWrapperAudit_sound {U : Term} (hU : U.Closed)
    {fuel steps comms anns d_stub : Nat}
    (hAudit : polMixWrapperAudit U fuel steps comms anns d_stub = true) :
    ∃ fsStub rEnd,
      TraceAgree fsStub (refInit allLAPP (.app U idTerm)) rEnd ∧
      (∀ f ∈ fsStub, f.positiveId ≠ (appFnHeader U).next ∧ f.negativeId ≠ (appFnHeader U).next) ∧
      (∀ f ∈ fsStub, ¬ (f.action.positive = .nfrcPos ∧ f.action.negative = .dupNeg)) ∧
      fsStub.length = steps ∧
      fsStub.countP (fun f => f.action.pairing == some false) = comms ∧
      fsStub.countP (fun f => f.action.pairing == some true) = anns ∧
      d_stub ≠ (appFnHeader U).next ∧
      (d_stub, Tag.nfrcNeg) ∈ rEnd.net.nodes ∧
      (∀ p ∈ rEnd.net.nodes, p = ((appFnHeader U).next, Tag.lam) ∨ p = (d_stub, Tag.nfrcNeg)) ∧
      rEnd.net.HasWire (.pin 0) (.port d_stub 1) ∧
      rEnd.net.HasWire (.port d_stub 0) (.port (appFnHeader U).next 0) := by
  unfold polMixWrapperAudit at hAudit
  dsimp only at hAudit
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at hAudit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hAgEnd, hdNeB⟩, hLen⟩, hComms⟩, hAnns⟩, ⟨pD, hpDMem, hpDEq⟩⟩, hOnlyTwo⟩, hPinB⟩, hConnB⟩ := hAudit
  let B := (appFnHeader U).next
  have hInv0 := initCached_inv (t := .app U idTerm) ⟨hU, idTerm_closed_u⟩
  obtain ⟨fsStub, trStub, hAv, hND, hPast, _⟩ := runCached_sound hInv0 hAgEnd
  have hRev : (runCached (some B) true fuel (initCached (.app U idTerm))).r.past.reverse = fsStub := by
    simpa [initCached, refInit] using congrArg List.reverse hPast
  have hL : fsStub.length = steps := by
    have := congrArg List.length hRev
    rw [List.length_reverse] at this
    exact this.symm.trans hLen
  have hC : fsStub.countP (fun f => f.action.pairing == some false) = comms := by
    rw [← hRev, List.countP_reverse]; exact hComms
  have hA : fsStub.countP (fun f => f.action.pairing == some true) = anns := by
    rw [← hRev, List.countP_reverse]; exact hAnns
  exact ⟨fsStub, _, trStub, fun f hf => hAv f hf B rfl, fun f hf => hND f hf rfl,
    hL, hC, hA, hdNeB, hpDEq ▸ hpDMem, hOnlyTwo, hasWire_of_hasWireB hPinB, hasWire_of_hasWireB hConnB⟩

theorem polMixBaseAudit_sound {t : Term} (ct : t.Closed)
    {p1 p2 comms anns minStkLen : Nat} {expectedNf : Term}
    (hAudit : polMixBaseAudit t p1 p2 comms anns minStkLen expectedNf = true) :
    ∃ fs₁ fs₂ z,
      TwoPhaseAgree minStkLen fs₁ fs₂ (refInit allLAPP t) z ∧
      NoActivePair nativeSignature z.net ∧
      (fs₁ ++ fs₂).length = p1 + p2 ∧
      (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some false) = comms ∧
      (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some true) = anns ∧
      ReadsRoot z.net expectedNf := by
  unfold polMixBaseAudit at hAudit
  dsimp only at hAudit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAudit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hAg1, hLen1⟩, hMinStk⟩, _⟩, hNo2⟩, hEmpty⟩, hLenTot⟩, hComms⟩, hAnns⟩, hRb⟩ := hAudit
  have hInv0 := initCached_inv ct
  obtain ⟨fs₁, tr1, _, hND1, hPast1, hMax1⟩ := runCached_sound hInv0 hAg1
  obtain ⟨fs₂, tr2, hPast2⟩ := runNoDupPos_sound hNo2
  have hWit : HasStkWitness minStkLen fs₁ (refInit allLAPP t) := by
    rcases hMax1 with hEq0 | ⟨pre, suf, mid, hApp, trPre, m, tg, hm, htg, hL⟩
    · have hInitMax : minStkLen ≤ liveMaxStkB (initCached t).r.net (initCached t).recs := by
        change minStkLen ≤ (initCached t).maxStk; rw [← hEq0]; exact hMinStk
      by_cases hZero : minStkLen = 0
      · subst hZero
        have hBindSub : ∀ fuel s src xs hb z, z ∈ s.nodes → z ∈ (Compiler.bindTreeAux fuel s src xs hb).nodes := by
          intro fuel; induction fuel with
          | zero =>
            intro s src xs hb z hz
            obtain rfl : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)
            exact List.mem_cons_of_mem _ hz
          | succ fuel ih =>
            intro s src xs hb z hz
            cases xs with
            | nil => exact List.mem_cons_of_mem _ hz
            | cons a xs =>
              cases xs with
              | nil => exact hz
              | cons b rest =>
                exact ih _ _ _ _ z (ih _ _ _ _ z (List.mem_cons_of_mem _ hz))
        have hWitNode : ∃ m tg, (m, tg) ∈ (compileRoot allLAPP t).nodes ∧ CoreTrackTag tg := by
          cases t with
          | var _ => simp [Term.Closed, Term.Scoped] at ct
          | lam b =>
            have h1 : (1, Tag.lam) ∈ (compileRoot allLAPP (.lam b)).nodes := by
              have hB := Compiler.CompiledForks.emit_extends allLAPP [.body] (.port 1 2)
                ((rootBuilder.cell .lam).link (.port 0 0) (.port 1 0)) b
              exact List.mem_reverse.mpr (hBindSub _ _ _ _ _ _ (hB.nodes (by simp [rootBuilder, Builder.cell, Builder.link])))
            exact ⟨1, .lam, h1, .inl rfl⟩
          | app f a =>
            have h1 : (1, Tag.lapp) ∈ (compileRoot allLAPP (.app f a)).nodes := by
              have hF := Compiler.CompiledForks.emit_extends allLAPP [.fn] (.port 1 2)
                ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) f
              have hA := Compiler.CompiledForks.emit_extends allLAPP [.arg] (.port 1 1)
                (emit allLAPP [.fn] (.port 1 2) ((rootBuilder.cell .lapp).link (.port 0 0) (.port 1 0)) f).1 a
              exact List.mem_reverse.mpr (hA.nodes (hF.nodes (by simp [rootBuilder, Builder.cell, Builder.link])))
            exact ⟨1, .lapp, h1, .inr (.inl rfl)⟩
        obtain ⟨m, tg, hm, htg⟩ := hWitNode
        exact ⟨[], fs₁, refInit allLAPP t, rfl, .nil, m, tg, hm, htg, Nat.zero_le _⟩
      · obtain ⟨m, tg, hm, htg, hL⟩ := liveMaxStkB_witness hInv0 (by omega)
        have hL' : liveMaxStkB (initCached t).r.net (initCached t).recs ≤
            (stripOnes (records31G (refInit allLAPP t) m tg).stk).length := hL
        exact ⟨[], fs₁, refInit allLAPP t, rfl, .nil, m, tg, hm, htg, by rw [decodeStk_len_eq_stripOnes]; omega⟩
    · exact ⟨pre, suf, mid, hApp, trPre, m, tg, hm, htg, Nat.le_trans hMinStk hL⟩
  have hPastTot : (runNoDupPos p2 (runCached none true p1 (initCached t)).r).past = (fs₁ ++ fs₂).reverse := by
    rw [hPast2, hPast1]; simp [initCached, refInit]
  have hRev : (runNoDupPos p2 (runCached none true p1 (initCached t)).r).past.reverse = fs₁ ++ fs₂ := by
    simpa using congrArg List.reverse hPastTot
  have hStop : NoActivePair nativeSignature (runNoDupPos p2 (runCached none true p1 (initCached t)).r).net := by
    intro i j a b live
    have hMem := (PortOrigin.First.mem_moves _ ⟨i, j, a, b⟩).mpr live
    cases hM : PortOrigin.First.moves (runNoDupPos p2 (runCached none true p1 (initCached t)).r).net with
    | nil => rw [hM] at hMem; cases hMem
    | cons _ _ => rw [hM] at hEmpty; cases hEmpty
  have hL : (fs₁ ++ fs₂).length = p1 + p2 := by
    have := congrArg List.length hRev
    rw [List.length_reverse] at this
    exact this.symm.trans hLenTot
  have hC : (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some false) = comms := by
    rw [← hRev, List.countP_reverse]; exact hComms
  have hA : (fs₁ ++ fs₂).countP (fun f => f.action.pairing == some true) = anns := by
    rw [← hRev, List.countP_reverse]; exact hAnns
  exact ⟨fs₁, fs₂, _, ⟨_, tr1, fun f hf => hND1 f hf rfl, hWit, tr2⟩, hStop, hL, hC, hA,
    (Readback.graphRoot_spec _ _).mpr hRb⟩

/-! ============================================================================
    PART 8 — Parametric Infinite `∀ n` Exact Agreement + Live `NearLinearRAM (c = 1)`
             Theorems (`church22Spine`, `church23Spine`, & Growing-`COMM` `commIdChain`)
    ============================================================================ -/

/-- Parametric Church `2^2` spine family: `idTerm^n (C_2 C_2)` (`47 + 2 * n` commits). -/
def church22Spine (n : Nat) : Term := iterWrap idTerm n c22Term

/-- Parametric Church `2^3` spine family: `idTerm^n (C_2 C_3)` (`89 + 2 * n` commits). -/
def church23Spine (n : Nat) : Term := iterWrap idTerm n c23Term

/-- Growing-`COMM` identity wrapper: `(C_2 C_2) idTerm` (`47` steps, `2` genuine `COMM`s,
    `9` `ANN`s on any opaque operand). -/
def commId : Term := .app c22Term idTerm

/-- Parametric growing-`COMM` chain family: `((C_2 C_2) idTerm)^n idTerm`
    (`47 * n + 2` commits, **`2 * n` GROWING COMMs**, `9 * n` ANNs). -/
def commIdChain (n : Nat) : Term := iterWrap commId n idTerm

theorem commId_closed : commId.Closed := ⟨c22Term_closed, idTerm_closed_u⟩
theorem church22Spine_closed (n : Nat) : (church22Spine n).Closed :=
  iterWrap_closed idTerm_closed_u c22Term_closed n
theorem church23Spine_closed (n : Nat) : (church23Spine n).Closed :=
  iterWrap_closed idTerm_closed_u c23Term_closed n
theorem commIdChain_closed (n : Nat) : (commIdChain n).Closed :=
  iterWrap_closed commId_closed idTerm_closed_u n

/-! ### 8.1 Fast Linear Kernel-Verified Base & Wrapper Audits -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem idTerm_wrapper_audit :
    polMixWrapperAudit idTerm 5 2 0 0 5 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem commId_wrapper_audit :
    polMixWrapperAudit commId 60 47 2 9 83 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem c22Term_base_audit :
    polMixBaseAudit c22Term 28 19 2 6 2 (TwoCommReadbackExample.numeral 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c23Term_base_audit :
    polMixBaseAudit c23Term 46 43 6 12 3 (TwoCommReadbackExample.numeral 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem idTerm_base_audit :
    polMixBaseAudit idTerm 2 0 0 0 1 idTerm = true := by
  decide +kernel

/-! ### 8.2 Flagship Parametric Infinite `∀ n` Theorems -/

/-- **Parametric Theorem 1 (`church22Spine_compPolMix_eq_compareRequests`)**:
    For ALL `n : Nat`, `church22Spine n = idTerm^n (C_2 C_2)` reduces in exact `47 + 2 * n`
    commits (`2` genuine bilateral `COMM`s, `6` `ANN`s) with:
    1. Exact `TraceAgree` (`compPolMixOracle = FrontCopyFanHistory.compareRequests` at EVERY step
       and `PolMixAncestryAgree` across ALL live fan pairs at EVERY state),
    2. Lifted dynamic `StackArena` stack witness (`stk ≠ []`, length `≥ 2` in `decodeStk`),
    3. Exact `NoActivePair` and `ReadsRoot (numeral 4)`,
    4. Live compressed `candW2CompPolMix` measured replay to `Terminal` reading `numeral 4`,
       with `arena.nodes.length ≤ 2 + 4 * (47 + 2 * n)`, `LogWidthRAM (c_w = 300)`, and
       `NearLinearRAM (C = 22800, c = 1)`! -/
theorem church22Spine_compPolMix_eq_compareRequests (n : Nat) :
    let t := church22Spine n
    let u := 47 + 2 * n
    ∃ (fs : List Frame) (z : RefState),
      TraceAgree fs (refInit allLAPP t) z ∧
      Trace (RefFire compPolMixOracle) fs (refInit allLAPP t) z ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
      PolMixAncestryInvariant z ∧
      NoActivePair nativeSignature z.net ∧
      fs.length = u ∧
      fs.countP (fun f => f.action.pairing == some false) = 2 ∧
      fs.countP (fun f => f.action.pairing == some true) = 6 ∧
      HasStkWitness 2 fs (refInit allLAPP t) ∧
      ReadsRoot z.net (TwoCommReadbackExample.numeral 4) ∧
      (candW2CompRecords z).1.WellFormed ∧
      (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u ∧
      (let arena := (candW2CompRecords z).1
       ∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
         Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
           (start (candW2CompPolMix arena) allLAPP t (church22Spine_closed n)) gz ∧
         (hcs.map HardwareCharge.base).filterMap Charge.commit = fs.map Frame.action ∧
         silentCount (hcs.map HardwareCharge.base) ≤ 8 * u ∧
         peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
           300 * (Nat.log2 (2 + (compileRoot allLAPP t).nodes.length + u) + 1) ∧
         HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP t))
           (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
           nearLinearBound 22800 1 (compileRoot allLAPP t).nodes.length u ∧
         Terminal (RunStep (candW2CompPolMix arena)) gz ∧
         readsDecorated gz.val (TwoCommReadbackExample.numeral 4)) := by
  obtain ⟨fsStub, rEnd, trStub, hAv, hND, hLenS, hCommS, hAnnS, hdNeB, hdLive, hOnly, hPin, hConn⟩ :=
    polMixWrapperAudit_sound idTerm_closed_u idTerm_wrapper_audit
  obtain ⟨fs1, fs2, z0, hTP0, hStop0, hLen0, hComm0, hAnn0, hRb0⟩ :=
    polMixBaseAudit_sound c22Term_closed c22Term_base_audit
  obtain ⟨gs1, gs2, z, hTP, hStop, hLen, hComm, hAnn, hGraph⟩ :=
    polMix_lift_iterWrap n idTerm_closed_u c22Term_closed
      trStub hAv hND hdNeB hdLive hOnly hPin hConn hTP0 hStop0
  have hL : (gs1 ++ gs2).length = 47 + 2 * n := by rw [hLen, hLenS, hLen0]; omega
  have hC : (gs1 ++ gs2).countP (fun f => f.action.pairing == some false) = 2 := by rw [hComm, hCommS, hComm0]; omega
  have hA : (gs1 ++ gs2).countP (fun f => f.action.pairing == some true) = 6 := by rw [hAnn, hAnnS, hAnn0]; omega
  have hRb : ReadsRoot z.net (TwoCommReadbackExample.numeral 4) :=
    (Readback.graphRoot_spec (graphOf z.net) _).mpr (hGraph ▸ (Readback.graphRoot_spec (graphOf z0.net) _).mp hRb0)
  have trAg := hTP.to_traceAgree
  obtain ⟨hComp, hCmp, hInv, wfA, hArena, hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm, hRead⟩ :=
    traceAgree_nearLinear_replay (church22Spine_closed n) trAg
  rw [hL] at hArena hUB hPeak hWork
  exact ⟨gs1 ++ gs2, z, trAg, hComp, hCmp, hInv, hStop, hL, hC, hA,
    hTP.to_hasStkWitness, hRb, wfA, hArena,
    ⟨hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm hStop, hRead _ hRb⟩⟩

/-- **Parametric Theorem 2 (`church23Spine_compPolMix_eq_compareRequests`)**:
    For ALL `n : Nat`, `church23Spine n = idTerm^n (C_2 C_3)` reduces in exact `89 + 2 * n`
    commits (`6` genuine `COMM`s, `12` `ANN`s) with exact `TraceAgree`, lifted `maxStk ≥ 3`
    witness, `ReadsRoot (numeral 9)`, AND live uniform `NearLinearRAM (c = 1)` +
    `LogWidthRAM (c_w = 300)` replay! -/
theorem church23Spine_compPolMix_eq_compareRequests (n : Nat) :
    let t := church23Spine n
    let u := 89 + 2 * n
    ∃ (fs : List Frame) (z : RefState),
      TraceAgree fs (refInit allLAPP t) z ∧
      Trace (RefFire compPolMixOracle) fs (refInit allLAPP t) z ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
      PolMixAncestryInvariant z ∧
      NoActivePair nativeSignature z.net ∧
      fs.length = u ∧
      fs.countP (fun f => f.action.pairing == some false) = 6 ∧
      fs.countP (fun f => f.action.pairing == some true) = 12 ∧
      HasStkWitness 3 fs (refInit allLAPP t) ∧
      ReadsRoot z.net (TwoCommReadbackExample.numeral 9) ∧
      (candW2CompRecords z).1.WellFormed ∧
      (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u ∧
      (let arena := (candW2CompRecords z).1
       ∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
         Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
           (start (candW2CompPolMix arena) allLAPP t (church23Spine_closed n)) gz ∧
         (hcs.map HardwareCharge.base).filterMap Charge.commit = fs.map Frame.action ∧
         silentCount (hcs.map HardwareCharge.base) ≤ 8 * u ∧
         peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
           300 * (Nat.log2 (2 + (compileRoot allLAPP t).nodes.length + u) + 1) ∧
         HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP t))
           (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
           nearLinearBound 22800 1 (compileRoot allLAPP t).nodes.length u ∧
         Terminal (RunStep (candW2CompPolMix arena)) gz ∧
         readsDecorated gz.val (TwoCommReadbackExample.numeral 9)) := by
  obtain ⟨fsStub, rEnd, trStub, hAv, hND, hLenS, hCommS, hAnnS, hdNeB, hdLive, hOnly, hPin, hConn⟩ :=
    polMixWrapperAudit_sound idTerm_closed_u idTerm_wrapper_audit
  obtain ⟨fs1, fs2, z0, hTP0, hStop0, hLen0, hComm0, hAnn0, hRb0⟩ :=
    polMixBaseAudit_sound c23Term_closed c23Term_base_audit
  obtain ⟨gs1, gs2, z, hTP, hStop, hLen, hComm, hAnn, hGraph⟩ :=
    polMix_lift_iterWrap n idTerm_closed_u c23Term_closed
      trStub hAv hND hdNeB hdLive hOnly hPin hConn hTP0 hStop0
  have hL : (gs1 ++ gs2).length = 89 + 2 * n := by rw [hLen, hLenS, hLen0]; omega
  have hC : (gs1 ++ gs2).countP (fun f => f.action.pairing == some false) = 6 := by rw [hComm, hCommS, hComm0]; omega
  have hA : (gs1 ++ gs2).countP (fun f => f.action.pairing == some true) = 12 := by rw [hAnn, hAnnS, hAnn0]; omega
  have hRb : ReadsRoot z.net (TwoCommReadbackExample.numeral 9) :=
    (Readback.graphRoot_spec (graphOf z.net) _).mpr (hGraph ▸ (Readback.graphRoot_spec (graphOf z0.net) _).mp hRb0)
  have trAg := hTP.to_traceAgree
  obtain ⟨hComp, hCmp, hInv, wfA, hArena, hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm, hRead⟩ :=
    traceAgree_nearLinear_replay (church23Spine_closed n) trAg
  rw [hL] at hArena hUB hPeak hWork
  exact ⟨gs1 ++ gs2, z, trAg, hComp, hCmp, hInv, hStop, hL, hC, hA,
    hTP.to_hasStkWitness, hRb, wfA, hArena,
    ⟨hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm hStop, hRead _ hRb⟩⟩

/-- **Parametric Theorem 3 (`commIdChain_growing_comm_compPolMix_eq_compareRequests`)**:
    For ALL `n ≥ 2` (in fact all `n : Nat`), `commIdChain n = ((C_2 C_2) idTerm)^n idTerm`
    executes **`2 * n` GROWING GENUINE `COMM`s** and `9 * n` `ANN`s in exact `47 * n + 2`
    commits with:
    1. Exact `TraceAgree` (`compPolMixOracle = FrontCopyFanHistory.compareRequests` at EVERY step
       and `PolMixAncestryAgree` across ALL live fan pairs at EVERY state),
    2. Exact `NoActivePair` and `ReadsRoot idTerm`,
    3. `arena.nodes.length ≤ 2 + 4 * (47 * n + 2)` (linear persistent `StackArena`),
    4. Live compressed `candW2CompPolMix` measured replay to `Terminal` reading `idTerm` with
       `LogWidthRAM (c_w = 300)` and `NearLinearRAM (C = 22800, c = 1)`! -/
theorem commIdChain_growing_comm_compPolMix_eq_compareRequests (n : Nat) (_hn : 2 ≤ n) :
    let t := commIdChain n
    let u := 47 * n + 2
    ∃ (fs : List Frame) (z : RefState),
      TraceAgree fs (refInit allLAPP t) z ∧
      Trace (RefFire compPolMixOracle) fs (refInit allLAPP t) z ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP t) z ∧
      PolMixAncestryInvariant z ∧
      NoActivePair nativeSignature z.net ∧
      fs.length = u ∧
      fs.countP (fun f => f.action.pairing == some false) = 2 * n ∧
      fs.countP (fun f => f.action.pairing == some true) = 9 * n ∧
      ReadsRoot z.net idTerm ∧
      (candW2CompRecords z).1.WellFormed ∧
      (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u ∧
      (let arena := (candW2CompRecords z).1
       ∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
         Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
           (start (candW2CompPolMix arena) allLAPP t (commIdChain_closed n)) gz ∧
         (hcs.map HardwareCharge.base).filterMap Charge.commit = fs.map Frame.action ∧
         silentCount (hcs.map HardwareCharge.base) ≤ 8 * u ∧
         peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
           300 * (Nat.log2 (2 + (compileRoot allLAPP t).nodes.length + u) + 1) ∧
         HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP t))
           (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
           nearLinearBound 22800 1 (compileRoot allLAPP t).nodes.length u ∧
         Terminal (RunStep (candW2CompPolMix arena)) gz ∧
         readsDecorated gz.val idTerm) := by
  obtain ⟨fsStub, rEnd, trStub, hAv, hND, hLenS, hCommS, hAnnS, hdNeB, hdLive, hOnly, hPin, hConn⟩ :=
    polMixWrapperAudit_sound commId_closed commId_wrapper_audit
  obtain ⟨fs1, fs2, z0, hTP0, hStop0, hLen0, hComm0, hAnn0, hRb0⟩ :=
    polMixBaseAudit_sound idTerm_closed_u idTerm_base_audit
  obtain ⟨gs1, gs2, z, hTP, hStop, hLen, hComm, hAnn, hGraph⟩ :=
    polMix_lift_iterWrap n commId_closed idTerm_closed_u
      trStub hAv hND hdNeB hdLive hOnly hPin hConn hTP0 hStop0
  have hL : (gs1 ++ gs2).length = 47 * n + 2 := by rw [hLen, hLenS, hLen0]
  have hC : (gs1 ++ gs2).countP (fun f => f.action.pairing == some false) = 2 * n := by rw [hComm, hCommS, hComm0]; omega
  have hA : (gs1 ++ gs2).countP (fun f => f.action.pairing == some true) = 9 * n := by rw [hAnn, hAnnS, hAnn0]; omega
  have hRb : ReadsRoot z.net idTerm :=
    (Readback.graphRoot_spec (graphOf z.net) _).mpr (hGraph ▸ (Readback.graphRoot_spec (graphOf z0.net) _).mp hRb0)
  have trAg := hTP.to_traceAgree
  obtain ⟨hComp, hCmp, hInv, wfA, hArena, hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm, hRead⟩ :=
    traceAgree_nearLinear_replay (commIdChain_closed n) trAg
  rw [hL] at hArena hUB hPeak hWork
  exact ⟨gs1 ++ gs2, z, trAg, hComp, hCmp, hInv, hStop, hL, hC, hA, hRb, wfA, hArena,
    ⟨hcs, gz, hTrM, hCom, hUB, hPeak, hWork, hTerm hStop, hRead _ hRb⟩⟩

/-! ============================================================================
    PART 9 — Parametric `∀ k : Nat` Arbitrary-Generation `Omega` Agreement
             (`omega_arbitrary_gen_compPolMix_eq_compareRequests`)
    ============================================================================ -/

/-! ### 9.1 Exact Shift Commutation (`contract_rename_add`) -/

private theorem nextId_rename_add {α : Type} {g : Net α} (hNe : g.nodes ≠ []) (d : Nat) :
    (g.renameNodes (· + d)).nextId = g.nextId + d := by
  have hAux : ∀ (ns : List (Nat × α)), ns ≠ [] →
      (Net.mk (ns.map fun p => (p.1 + d, p.2)) []).nextId = (Net.mk ns []).nextId + d := by
    intro ns
    induction ns with
    | nil => intro h; exact (h rfl).elim
    | cons hd tl ih =>
      intro _
      rcases hd with ⟨i, a⟩
      cases tl with
      | nil =>
        change max (i + d + 1) 0 = max (i + 1) 0 + d
        omega
      | cons hd2 tl2 =>
        have hRec := ih (List.cons_ne_nil hd2 tl2)
        change max (i + d + 1) (Net.mk ((hd2 :: tl2).map fun p => (p.1 + d, p.2)) []).nextId =
          max (i + 1) (Net.mk (hd2 :: tl2) []).nextId + d
        rw [hRec]
        omega
  exact hAux g.nodes hNe

private def shiftJoint (d : Nat) : Joint → Joint
  | .socket k => .socket k
  | .outer e => .outer (renameEndpoint (· + d) e)

private theorem shiftJoint_beq_socket (d k : Nat) (j : Joint) :
    (shiftJoint d j == Joint.socket k) = (j == Joint.socket k) := by
  cases j <;> rfl

private theorem oldEnd_shift (d i j w : Nat) (e : Endpoint) :
    oldEnd (i + d) (j + d) w (renameEndpoint (· + d) e) = (oldEnd i j w e).map (shiftJoint d) := by
  cases e with
  | pin _ => rfl
  | port n k =>
    simp only [renameEndpoint, oldEnd]
    have h1 : (n + d == i + d) = (n == i) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    have h2 : (n + d == j + d) = (n == j) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
    rw [h1, h2]
    cases n == i <;> cases n == j <;> cases k == 0 <;> rfl

private theorem newEnd_shift (d b : Nat) (e : Endpoint) :
    newEnd (b + d) e = shiftJoint d (newEnd b e) := by
  cases e with
  | pin _ => rfl
  | port n k => simp [newEnd, shiftJoint, renameEndpoint]; omega

private theorem suppress_shift (d k : Nat) (ws : List ContractWire.Link) :
    ContractWire.suppress k (ws.map fun (u, v) => (shiftJoint d u, shiftJoint d v)) =
      (ContractWire.suppress k ws).map fun (u, v) => (shiftJoint d u, shiftJoint d v) := by
  unfold ContractWire.suppress
  dsimp only
  have hFilt : (ws.map fun (u, v) => (shiftJoint d u, shiftJoint d v)).filter
      (ContractWire.misses (.socket k)) =
      (ws.filter (ContractWire.misses (.socket k))).map fun (u, v) => (shiftJoint d u, shiftJoint d v) := by
    induction ws with
    | nil => rfl
    | cons w tl ih =>
      rcases w with ⟨u, v⟩
      simp only [List.map_cons, List.filter_cons, ContractWire.misses, bne, shiftJoint_beq_socket]
      split <;> simp [ih]
  have hRem : (ws.map fun (u, v) => (shiftJoint d u, shiftJoint d v)).filterMap
      (ContractWire.remote (.socket k)) =
      (ws.filterMap (ContractWire.remote (.socket k))).map (shiftJoint d) := by
    clear hFilt
    induction ws with
    | nil => rfl
    | cons w tl ih =>
      rcases w with ⟨u, v⟩
      simp only [List.map_cons, List.filterMap_cons, ContractWire.remote, shiftJoint_beq_socket]
      cases hu : (u == Joint.socket k) <;> cases hv : (v == Joint.socket k) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  rw [hFilt, hRem]
  cases ws.filterMap (ContractWire.remote (.socket k)) with
  | nil => rfl
  | cons a l1 =>
    cases l1 with
    | nil => rfl
    | cons b l2 =>
      cases l2 with
      | nil => rfl
      | cons _ _ => rfl

private theorem foldl_suppress_shift (d : Nat) (ks : List Nat) (ws : List ContractWire.Link) :
    ks.foldl (fun es k => ContractWire.suppress k es)
        (ws.map fun (u, v) => (shiftJoint d u, shiftJoint d v)) =
      (ks.foldl (fun es k => ContractWire.suppress k es) ws).map fun (u, v) => (shiftJoint d u, shiftJoint d v) := by
  induction ks generalizing ws with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, suppress_shift]
    exact ih _

private theorem contract_rename_add {g : Net Tag} (hNe : g.nodes ≠ []) (d i j : Nat) (a b : Tag) (rhs : Net Tag) :
    contract nativeSignature (g.renameNodes (· + d)) (i + d) (j + d) a b rhs =
      (contract nativeSignature g i j a b rhs).renameNodes (· + d) := by
  have hNext := nextId_rename_add hNe d
  unfold contract Net.renameNodes
  dsimp only
  congr 1
  · -- nodes
    rw [List.map_append]
    congr 1
    · induction g.nodes with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨n, x⟩
        have hOut : ((n + d != i + d && n + d != j + d) : Bool) = (n != i && n != j) := by
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, bne_iff_ne]; omega
        simp only [List.map_cons, List.filter_cons]
        change (if (n + d != i + d && n + d != j + d) = true then (n + d, x) :: _ else _) =
          List.map (fun p => (p.1 + d, p.2)) (if (n != i && n != j) = true then (n, x) :: _ else _)
        rw [hOut]
        split <;> simp [ih]
    · simp only [List.map_map]
      apply List.map_congr_left
      rintro ⟨n, x⟩ _
      simp only [Function.comp_def, Prod.mk.injEq, and_true]
      have hN : (Net.mk (g.nodes.map fun p => (p.1 + d, p.2)) (g.wires.map fun w => (renameEndpoint (· + d) w.1, renameEndpoint (· + d) w.2))).nextId = g.nextId + d := hNext
      rw [hN]; omega
  · -- wires
    have hFrame : (g.wires.map fun (u, v) => (renameEndpoint (· + d) u, renameEndpoint (· + d) v)).filterMap
        (both (oldEnd (i + d) (j + d) (nativeSignature.aux a).length)) =
        (g.wires.filterMap (both (oldEnd i j (nativeSignature.aux a).length))).map
          fun (u, v) => (shiftJoint d u, shiftJoint d v) := by
      induction g.wires with
      | nil => rfl
      | cons w tl ih =>
        rcases w with ⟨u, v⟩
        simp only [List.map_cons, List.filterMap_cons, both, oldEnd_shift]
        cases oldEnd i j (nativeSignature.aux a).length u <;>
          cases oldEnd i j (nativeSignature.aux a).length v <;> simp [ih]
    have hPatch : (rhs.wires.map fun (u, v) =>
        (newEnd (g.renameNodes (· + d)).nextId u, newEnd (g.renameNodes (· + d)).nextId v)) =
        (rhs.wires.map fun (u, v) => (newEnd g.nextId u, newEnd g.nextId v)).map
          fun (u, v) => (shiftJoint d u, shiftJoint d v) := by
      rw [hNext, List.map_map]
      apply List.map_congr_left
      rintro ⟨u, v⟩ _; simp [newEnd_shift]
    have hFramePatch :
        ((g.wires.map fun (u, v) => (renameEndpoint (· + d) u, renameEndpoint (· + d) v)).filterMap
          (both (oldEnd (i + d) (j + d) (nativeSignature.aux a).length))) ++
        (rhs.wires.map fun (u, v) => (newEnd (g.renameNodes (· + d)).nextId u, newEnd (g.renameNodes (· + d)).nextId v)) =
        ((g.wires.filterMap (both (oldEnd i j (nativeSignature.aux a).length))) ++
         (rhs.wires.map fun (u, v) => (newEnd g.nextId u, newEnd g.nextId v))).map
          fun (u, v) => (shiftJoint d u, shiftJoint d v) := by
      rw [hFrame, hPatch, List.map_append]
    change (((List.range ((nativeSignature.aux a).length + (nativeSignature.aux b).length)).foldl
        (fun ws k => ContractWire.suppress k ws)
        (((g.wires.map fun (u, v) => (renameEndpoint (· + d) u, renameEndpoint (· + d) v)).filterMap
          (both (oldEnd (i + d) (j + d) (nativeSignature.aux a).length))) ++
         (rhs.wires.map fun (u, v) => (newEnd (g.renameNodes (· + d)).nextId u, newEnd (g.renameNodes (· + d)).nextId v)))).filterMap
        ContractWire.leave) = _
    rw [hFramePatch, foldl_suppress_shift]
    have hLeave : ∀ (ls : List ContractWire.Link),
        (ls.map fun (u, v) => (shiftJoint d u, shiftJoint d v)).filterMap ContractWire.leave =
          (ls.filterMap ContractWire.leave).map fun (u, v) => (renameEndpoint (· + d) u, renameEndpoint (· + d) v) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l tl ih =>
        rcases l with ⟨u, v⟩
        rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
        cases u <;> cases v
        · exact congrArg (List.cons _) ih
        · exact ih
        · exact ih
        · exact ih
    exact hLeave _

/-! ### 9.2 Exact 7-Step `Omega` Generation Nets & Stack/History Lemmas -/

private def opp (i a j b : Nat) : Wire := (.port i a, .port j b)

private def omegaPhase0 : Net Tag :=
  ⟨[(13,.lam),(17,.lapp),(20,.app),(21,.nfrcNeg),(22,.dupNeg),(23,.dupNeg)],
   [opp 23 1 17 2, opp 22 1 20 0, opp 23 2 17 1, opp 22 2 20 1, opp 13 1 23 0,
    opp 13 0 22 0, (.pin 0,.port 21 1), opp 13 2 17 0, opp 21 0 20 2]⟩

private def omegaPhase1 : Net Tag :=
  ⟨[(17,.lapp),(20,.app),(21,.nfrcNeg),(23,.dupNeg),(24,.lam),(25,.lam),(26,.dupPos),(27,.dupNeg)],
   [opp 20 1 25 0, opp 20 0 24 0, opp 17 0 27 0, opp 23 0 26 0, opp 23 1 17 2,
    opp 23 2 17 1, (.pin 0,.port 21 1), opp 21 0 20 2, opp 24 1 26 1, opp 24 2 27 1,
    opp 25 1 26 2, opp 25 2 27 2]⟩

private def omegaPhase2 : Net Tag :=
  ⟨[(17,.lapp),(21,.nfrcNeg),(23,.dupNeg),(25,.lam),(26,.dupPos),(27,.dupNeg)],
   [opp 27 1 21 0, opp 26 1 25 0, opp 17 0 27 0, opp 23 0 26 0, opp 23 1 17 2,
    opp 23 2 17 1, (.pin 0,.port 21 1), opp 25 1 26 2, opp 25 2 27 2]⟩

private def omegaPhase3 : Net Tag :=
  ⟨[(21,.nfrcNeg),(23,.dupNeg),(25,.lam),(26,.dupPos),(28,.lapp),(29,.lapp),(30,.dupNeg),(31,.dupNeg)],
   [opp 25 2 29 0, opp 21 0 28 0, opp 23 1 31 0, opp 23 2 30 0, opp 26 1 25 0,
    opp 23 0 26 0, (.pin 0,.port 21 1), opp 25 1 26 2, opp 28 1 30 1, opp 28 2 31 1,
    opp 29 1 30 2, opp 29 2 31 2]⟩

private def omegaPhase4 : Net Tag :=
  ⟨[(23,.dupNeg),(25,.lam),(26,.dupPos),(29,.lapp),(30,.dupNeg),(31,.dupNeg),(32,.app),(33,.nfrcNeg)],
   [(.pin 0,.port 33 1), opp 31 1 32 0, opp 30 1 32 1, opp 25 2 29 0, opp 23 1 31 0,
    opp 23 2 30 0, opp 26 1 25 0, opp 23 0 26 0, opp 25 1 26 2, opp 29 1 30 2,
    opp 29 2 31 2, opp 33 0 32 2]⟩

private def omegaPhase5 : Net Tag :=
  ⟨[(25,.lam),(29,.lapp),(30,.dupNeg),(31,.dupNeg),(32,.app),(33,.nfrcNeg),
    (34,.dupNeg),(35,.dupNeg),(36,.dupPos),(37,.dupPos)],
   [opp 30 0 37 0, opp 31 0 36 0, opp 25 1 35 0, opp 25 0 34 0, (.pin 0,.port 33 1),
    opp 31 1 32 0, opp 30 1 32 1, opp 25 2 29 0, opp 29 1 30 2, opp 29 2 31 2,
    opp 33 0 32 2, opp 34 1 36 1, opp 34 2 37 1, opp 35 1 36 2, opp 35 2 37 2]⟩

private def omegaPhase6 : Net Tag :=
  ⟨[(25,.lam),(29,.lapp),(31,.dupNeg),(32,.app),(33,.nfrcNeg),(34,.dupNeg),(35,.dupNeg),(36,.dupPos)],
   [opp 35 2 29 1, opp 34 2 32 1, opp 31 0 36 0, opp 25 1 35 0, opp 25 0 34 0,
    (.pin 0,.port 33 1), opp 31 1 32 0, opp 25 2 29 0, opp 29 2 31 2, opp 33 0 32 2,
    opp 34 1 36 1, opp 35 1 36 2]⟩

private def omegaRhs (a b : Tag) (d : Bool) : Net Tag := (nativeRhs d a b).getD default

private theorem omega_c1 : contract nativeSignature omegaPhase0 13 22 .lam .dupNeg (omegaRhs .lam .dupNeg false) = omegaPhase1 := by decide +kernel
private theorem omega_c2 : contract nativeSignature omegaPhase1 24 20 .lam .app (omegaRhs .lam .app false) = omegaPhase2 := by decide +kernel
private theorem omega_c3 : contract nativeSignature omegaPhase2 17 27 .lapp .dupNeg (omegaRhs .lapp .dupNeg false) = omegaPhase3 := by decide +kernel
private theorem omega_c4 : contract nativeSignature omegaPhase3 28 21 .lapp .nfrcNeg (omegaRhs .lapp .nfrcNeg false) = omegaPhase4 := by decide +kernel
private theorem omega_c5 : contract nativeSignature omegaPhase4 26 23 .dupPos .dupNeg (omegaRhs .dupPos .dupNeg false) = omegaPhase5 := by decide +kernel
private theorem omega_c6 : contract nativeSignature omegaPhase5 37 30 .dupPos .dupNeg (omegaRhs .dupPos .dupNeg true) = omegaPhase6 := by decide +kernel
private theorem omega_c7 : contract nativeSignature omegaPhase6 36 31 .dupPos .dupNeg (omegaRhs .dupPos .dupNeg true) = omegaPhase0.renameNodes (· + 12) := by decide +kernel

private theorem omega_phase_contractions :
    nativeRhs false .lam .dupNeg = some (omegaRhs .lam .dupNeg false) ∧
    nativeRhs false .lam .app = some (omegaRhs .lam .app false) ∧
    nativeRhs false .lapp .dupNeg = some (omegaRhs .lapp .dupNeg false) ∧
    nativeRhs false .lapp .nfrcNeg = some (omegaRhs .lapp .nfrcNeg false) ∧
    nativeRhs false .dupPos .dupNeg = some (omegaRhs .dupPos .dupNeg false) ∧
    nativeRhs true .dupPos .dupNeg = some (omegaRhs .dupPos .dupNeg true) ∧
    contract nativeSignature omegaPhase0 13 22 .lam .dupNeg (omegaRhs .lam .dupNeg false) = omegaPhase1 ∧
    contract nativeSignature omegaPhase1 24 20 .lam .app (omegaRhs .lam .app false) = omegaPhase2 ∧
    contract nativeSignature omegaPhase2 17 27 .lapp .dupNeg (omegaRhs .lapp .dupNeg false) = omegaPhase3 ∧
    contract nativeSignature omegaPhase3 28 21 .lapp .nfrcNeg (omegaRhs .lapp .nfrcNeg false) = omegaPhase4 ∧
    contract nativeSignature omegaPhase4 26 23 .dupPos .dupNeg (omegaRhs .dupPos .dupNeg false) = omegaPhase5 ∧
    contract nativeSignature omegaPhase5 37 30 .dupPos .dupNeg (omegaRhs .dupPos .dupNeg true) = omegaPhase6 ∧
    contract nativeSignature omegaPhase6 36 31 .dupPos .dupNeg (omegaRhs .dupPos .dupNeg true) = omegaPhase0.renameNodes (· + 12) ∧
    omegaPhase0.nextId = 24 ∧ omegaPhase1.nextId = 28 ∧ omegaPhase2.nextId = 28 ∧
    omegaPhase3.nextId = 32 ∧ omegaPhase4.nextId = 34 ∧ omegaPhase5.nextId = 38 ∧
    omegaPhase6.nextId = 37 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   omega_c1, omega_c2, omega_c3, omega_c4, omega_c5, omega_c6, omega_c7,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem omega_active_base :
    ActiveAt nativeSignature omegaPhase0 13 22 .lam .dupNeg ∧
    ActiveAt nativeSignature omegaPhase1 24 20 .lam .app ∧
    ActiveAt nativeSignature omegaPhase2 17 27 .lapp .dupNeg ∧
    ActiveAt nativeSignature omegaPhase3 28 21 .lapp .nfrcNeg ∧
    ActiveAt nativeSignature omegaPhase4 26 23 .dupPos .dupNeg ∧
    ActiveAt nativeSignature omegaPhase5 37 30 .dupPos .dupNeg ∧
    ActiveAt nativeSignature omegaPhase6 36 31 .dupPos .dupNeg := by
  refine ⟨⟨by decide, by simp [omegaPhase0], by simp [omegaPhase0], rfl, rfl, .inl (by simp [omegaPhase0, opp])⟩,
    ⟨by decide, by simp [omegaPhase1], by simp [omegaPhase1], rfl, rfl, .inr (by simp [omegaPhase1, opp])⟩,
    ⟨by decide, by simp [omegaPhase2], by simp [omegaPhase2], rfl, rfl, .inl (by simp [omegaPhase2, opp])⟩,
    ⟨by decide, by simp [omegaPhase3], by simp [omegaPhase3], rfl, rfl, .inr (by simp [omegaPhase3, opp])⟩,
    ⟨by decide, by simp [omegaPhase4], by simp [omegaPhase4], rfl, rfl, .inr (by simp [omegaPhase4, opp])⟩,
    ⟨by decide, by simp [omegaPhase5], by simp [omegaPhase5], rfl, rfl, .inr (by simp [omegaPhase5, opp])⟩,
    ⟨by decide, by simp [omegaPhase6], by simp [omegaPhase6], rfl, rfl, .inr (by simp [omegaPhase6, opp])⟩⟩

private theorem activeAt_rename_add {g : Net Tag} {i j : Nat} {a b : Tag}
    (h : ActiveAt nativeSignature g i j a b) (d : Nat) :
    ActiveAt nativeSignature (g.renameNodes (· + d)) (i + d) (j + d) a b := by
  refine ⟨by have := h.1; omega,
    List.mem_map.mpr ⟨(i, a), h.2.1, rfl⟩,
    List.mem_map.mpr ⟨(j, b), h.2.2.1, rfl⟩,
    h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2 with hm | hm
  · exact .inl (List.mem_map.mpr ⟨(.port i 0, .port j 0), hm, rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨(.port j 0, .port i 0), hm, rfl⟩)

private theorem renameNodes_add_comp (g : Net Tag) (d₁ d₂ : Nat) :
    (g.renameNodes (· + d₁)).renameNodes (· + d₂) = g.renameNodes (· + (d₁ + d₂)) := by
  unfold Net.renameNodes
  congr 1
  · simp only [List.map_map]; apply List.map_congr_left
    rintro ⟨n, tg⟩ _; simp [Nat.add_assoc]
  · simp only [List.map_map]; apply List.map_congr_left
    rintro ⟨u, v⟩ _
    cases u <;> cases v <;> simp [renameEndpoint, Nat.add_assoc]

/-- Exact canonical dynamic stack of generation `k` on branch `b`:
    `b :: true^k ++ [false]` (length `k + 2`). -/
def omegaGenStk (b : Bool) (k : Nat) : List Bool :=
  b :: List.replicate k true ++ [false]

theorem omegaGenStk_length (b : Bool) (k : Nat) : (omegaGenStk b k).length = k + 2 := by
  simp [omegaGenStk]

theorem stripOnes_omegaGenStk (b : Bool) (k : Nat) :
    stripOnes (omegaGenStk b k) = omegaGenStk b k := by
  have hTail : ∀ m : Nat, stripOnes (List.replicate m true ++ [false]) = List.replicate m true ++ [false] := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, stripOnes, ih]
      cases h : List.replicate m true ++ [false] with
      | nil => cases (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil false []) h)
      | cons _ _ => rfl
  cases b with
  | false => simp only [omegaGenStk, List.cons_append, stripOnes, hTail]
  | true =>
    simp only [omegaGenStk, List.cons_append, stripOnes, hTail]
    cases h : List.replicate k true ++ [false] with
    | nil => cases (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil false []) h)
    | cons _ _ => rfl

private theorem bshift0_apply_slot1 (stk : List Bool) :
    (PolMixOp.bshift 0).applyDyadic 1 stk = (2, stripOnes stk) := rfl

private theorem pushBit_apply_omegaGen (b : Bool) (k : Nat) :
    (PolMixOp.pushBit b).applyDyadic 1 (omegaGenStk true k) = (1, omegaGenStk b (k + 1)) := by
  unfold PolMixOp.applyDyadic PolMixOp.toRope PolMixRope.eval evalPushBit CanonPoint.mkCanon
  simp only [stripOnes_omegaGenStk]
  have hEq : b :: omegaGenStk true k = omegaGenStk b (k + 1) := by
    simp [omegaGenStk, List.replicate_succ]
  rw [hEq, stripOnes_omegaGenStk]

private def historyDepth : GroupedRequestOrigins.History → Nat
  | .source _ => 0
  | .copy o _ b => max (historyDepth o) (historyDepth b) + 1

private theorem history_ne_copy_self (o b : GroupedRequestOrigins.History) (sites : List Source.Addr) :
    o ≠ .copy o sites b := by
  intro h
  have hd := congrArg historyDepth h
  simp only [historyDepth] at hd
  omega

private theorem copied_ne_outer (outer inner : ResidualRequests.Descriptor) (side : Bool) :
    outer.owner ≠ (FrontCopyFanHistory.copied outer inner side).owner := by
  cases side <;> exact history_ne_copy_self outer.owner _ _

private theorem copied_false_ne_true (outer inner : ResidualRequests.Descriptor)
    (hLR : outer.base.left ≠ outer.base.right) :
    (FrontCopyFanHistory.copied outer inner false).owner ≠
      (FrontCopyFanHistory.copied outer inner true).owner := by
  intro h
  exact hLR (GroupedRequestOrigins.History.copy.inj h).2.1

/-- Inductive invariant at the start of generation `k` (`10 + 7 * k` commits from `omega`). -/
private structure OmegaGenInv (k : Nat) (r : RefState) : Prop where
  netEq : r.net = omegaPhase0.renameNodes (· + 12 * k)
  baseEq : (fun id => (SourcePlacementRecovery.fork? r id).bind SourceForkRequests.fromOrigin) =
    SourceForkRequests.lookup allLAPP ReferenceExamples.omega
  lappShifts : (records31G r (17 + 12 * k) .lapp).varShiftArg = 0 ∧
               (records31G r (17 + 12 * k) .lapp).varShiftFn = 0
  forkL_rec : (records31G r (22 + 12 * k) .dupNeg).scopeHandle = 7 ∧
              (records31G r (22 + 12 * k) .dupNeg).slot = 1 ∧
              stripOnes (records31G r (22 + 12 * k) .dupNeg).stk = omegaGenStk false k
  forkR_rec : (records31G r (23 + 12 * k) .dupNeg).scopeHandle = 7 ∧
              (records31G r (23 + 12 * k) .dupNeg).slot = 1 ∧
              stripOnes (records31G r (23 + 12 * k) .dupNeg).stk = omegaGenStk true k
  forkReqs : ∃ dL dR,
    FrontCopyFanHistory.requestAt r (22 + 12 * k) = some dL ∧
    FrontCopyFanHistory.requestAt r (23 + 12 * k) = some dR ∧
    dL.owner ≠ dR.owner ∧
    dL.base = dR.base ∧
    dL.base.left ≠ dL.base.right

/-- Fast linear 10-step prefix audit parameterized by an abstract `Term` (so soundness
    elaborates in O(1) without reducing `runCached` on a concrete term). -/
private def omegaPrefixAuditFor (t : Term) : Bool :=
  let st := runCached none false 10 (initCached t)
  allPairsAgreeB st.r.net st.recs st.reqs &&
  (st.r.past.length == 10) &&
  (st.r.past.countP (fun f => f.action.pairing == some false) == 1) &&
  (st.r.past.countP (fun f => f.action.pairing == some true) == 2) &&
  (decide (st.r.net = omegaPhase0)) &&
  (match lookupRecCache st.recs 17 .lapp,
         lookupRecCache st.recs 22 .dupNeg,
         lookupRecCache st.recs 23 .dupNeg,
         lookupReqCache st.reqs 22,
         lookupReqCache st.reqs 23 with
   | some r17, some r22, some r23, some (some dL), some (some dR) =>
     (r17.varShiftArg == 0) && (r17.varShiftFn == 0) &&
     (r22.scopeHandle == 7) && (r22.slot == 1) && (stripOnes r22.stk == [false, false]) &&
     (r23.scopeHandle == 7) && (r23.slot == 1) && (stripOnes r23.stk == [true, false]) &&
     (dL.owner != dR.owner) && (dL.base == dR.base) && (dL.base.left != dL.base.right)
   | _, _, _, _, _ => false)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem omegaPrefixAudit_check : omegaPrefixAuditFor ReferenceExamples.omega = true := by
  decide +kernel

private theorem omegaPrefixAuditFor_sound {t : Term} (ct : t.Closed)
    (hAud : omegaPrefixAuditFor t = true) :
    ∃ fs0 r0,
      TraceAgree fs0 (refInit allLAPP t) r0 ∧
      fs0.length = 10 ∧
      fs0.countP (fun f => f.action.pairing == some false) = 1 ∧
      fs0.countP (fun f => f.action.pairing == some true) = 2 ∧
      r0.net = omegaPhase0.renameNodes (· + 12 * 0) ∧
      (fun id => (SourcePlacementRecovery.fork? r0 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP t ∧
      ((records31G r0 (17 + 12 * 0) .lapp).varShiftArg = 0 ∧
       (records31G r0 (17 + 12 * 0) .lapp).varShiftFn = 0) ∧
      ((records31G r0 (22 + 12 * 0) .dupNeg).scopeHandle = 7 ∧
       (records31G r0 (22 + 12 * 0) .dupNeg).slot = 1 ∧
       stripOnes (records31G r0 (22 + 12 * 0) .dupNeg).stk = omegaGenStk false 0) ∧
      ((records31G r0 (23 + 12 * 0) .dupNeg).scopeHandle = 7 ∧
       (records31G r0 (23 + 12 * 0) .dupNeg).slot = 1 ∧
       stripOnes (records31G r0 (23 + 12 * 0) .dupNeg).stk = omegaGenStk true 0) ∧
      (∃ dL dR,
        FrontCopyFanHistory.requestAt r0 (22 + 12 * 0) = some dL ∧
        FrontCopyFanHistory.requestAt r0 (23 + 12 * 0) = some dR ∧
        dL.owner ≠ dR.owner ∧ dL.base = dR.base ∧ dL.base.left ≠ dL.base.right) := by
  unfold omegaPrefixAuditFor at hAud
  dsimp only at hAud
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAud
  obtain ⟨⟨⟨⟨⟨hAg, hLen⟩, hComm⟩, hAnn⟩, hNet⟩, hData⟩ := hAud
  have hInv0 := initCached_inv ct
  obtain ⟨fs0, tr0, _, _, hPast0, _⟩ := runCached_sound hInv0 hAg
  let st := runCached none false 10 (initCached t)
  have hCachedEnd : CachedInv t st := by
    have hAux : ∀ (n : Nat) (s : CachedState), CachedInv t s →
        CachedInv t (runCached none false n s) := by
      intro n; induction n with
      | zero => intro s hs; exact hs
      | succ n ih =>
        intro s hs; unfold runCached
        cases hsp : stepCached none false s with
        | none => exact hs
        | some s' => exact ih s' (stepCached_sound hs hsp).choose_spec.2.2.2.2.2.1
    exact hAux 10 _ hInv0
  have h17Mem : (17, Tag.lapp) ∈ st.r.net.nodes := by rw [hNet]; simp [omegaPhase0]
  have h22Mem : (22, Tag.dupNeg) ∈ st.r.net.nodes := by rw [hNet]; simp [omegaPhase0]
  have h23Mem : (23, Tag.dupNeg) ∈ st.r.net.nodes := by rw [hNet]; simp [omegaPhase0]
  rw [hCachedEnd.recOk 17 .lapp h17Mem, hCachedEnd.recOk 22 .dupNeg h22Mem,
      hCachedEnd.recOk 23 .dupNeg h23Mem, hCachedEnd.reqOk 22 .dupNeg h22Mem,
      hCachedEnd.reqOk 23 .dupNeg h23Mem] at hData
  cases hDL : FrontCopyFanHistory.requestAt st.r 22 with
  | none => rw [hDL] at hData; cases hData
  | some dL =>
    cases hDR : FrontCopyFanHistory.requestAt st.r 23 with
    | none => rw [hDL, hDR] at hData; cases hData
    | some dR =>
      rw [hDL, hDR] at hData
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hData
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvA, hvF⟩, h22S⟩, h22Sl⟩, h22K⟩, h23S⟩, h23Sl⟩, h23K⟩, hNeO⟩, hEqB⟩, hLR⟩ := hData
      have hRev : st.r.past.reverse = fs0 := by simpa [initCached, refInit] using congrArg List.reverse hPast0
      have hL : fs0.length = 10 := by
        have := congrArg List.length hRev; rw [List.length_reverse] at this; exact this.symm.trans hLen
      have hC : fs0.countP (fun f => f.action.pairing == some false) = 1 := by
        rw [← hRev, List.countP_reverse]; exact hComm
      have hA : fs0.countP (fun f => f.action.pairing == some true) = 2 := by
        rw [← hRev, List.countP_reverse]; exact hAnn
      have hRen0 : omegaPhase0.renameNodes (· + 0) = omegaPhase0 := by decide +kernel
      exact ⟨fs0, st.r, tr0, hL, hC, hA, by simpa [hRen0] using hNet, hCachedEnd.baseEq, ⟨hvA, hvF⟩,
        ⟨h22S, h22Sl, h22K⟩, ⟨h23S, h23Sl, h23K⟩, ⟨dL, dR, hDL, hDR, hNeO, hEqB, hLR⟩⟩

private theorem omega_base_gen0 :
    ∃ fs0 r0,
      TraceAgree fs0 (refInit allLAPP ReferenceExamples.omega) r0 ∧
      fs0.length = 10 ∧
      fs0.countP (fun f => f.action.pairing == some false) = 1 ∧
      fs0.countP (fun f => f.action.pairing == some true) = 2 ∧
      OmegaGenInv 0 r0 := by
  obtain ⟨fs0, r0, tr0, hL, hC, hA, hNet, hBase, h17, h22, h23, hReq⟩ :=
    omegaPrefixAuditFor_sound omega_closed omegaPrefixAudit_check
  exact ⟨fs0, r0, tr0, hL, hC, hA, ⟨hNet, hBase, h17, h22, h23, hReq⟩⟩

private theorem omega_gen_step (k : Nat) {r : RefState} (inv : OmegaGenInv k r) :
    ∃ gs r',
      TraceAgree gs r r' ∧
      gs.length = 7 ∧
      gs.countP (fun f => f.action.pairing == some false) = 1 ∧
      gs.countP (fun f => f.action.pairing == some true) = 2 ∧
      OmegaGenInv (k + 1) r' := by
  let d := 12 * k
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hC1, hC2, hC3, hC4, hC5, hC6, hC7,
          hN0, hN1, hN2, hN3, hN4, hN5, hN6⟩ := omega_phase_contractions
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩ := omega_active_base
  obtain ⟨dL, dR, hReq22, hReq23, hNeLR, hBaseLR, hCutLR⟩ := inv.forkReqs
  have hShift : ∀ (g : Net Tag) (p : Nat × Tag), p ∈ (g.renameNodes (· + d)).nodes → ∃ q ∈ g.nodes, p = (q.1 + d, q.2) := by
    intro g p hp; obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hp; exact ⟨q, hq, hEq.symm⟩
  -- Step 1: (13+d, 22+d) (.lam × .dupNeg)
  have hAg0 : PolMixAncestryAgree r := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p _ hp _; rw [inv.netEq] at hp
    obtain ⟨q, hq, hEq⟩ := hShift omegaPhase0 _ hp
    simp only [omegaPhase0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases (Prod.mk.inj hEq).2
  have hLive1 : ActiveAt nativeSignature r.net (13 + d) (22 + d) .lam .dupNeg :=
    inv.netEq ▸ activeAt_rename_add hA0 d
  have hRhs1 : nativeRhs (FrontCopyFanHistory.compareRequests r (13 + d) (22 + d)) .lam .dupNeg =
      some (omegaRhs .lam .dupNeg false) := by
    cases FrontCopyFanHistory.compareRequests r (13 + d) (22 + d)
    · exact hR1
    · exact (oracle_irrelevant_off_fans .lam .dupNeg (by simp)).symm.trans hR1
  let f1 := frameOf FrontCopyFanHistory.compareRequests r (13 + d) (22 + d) .lam .dupNeg
  obtain ⟨r1, s1Cmp, hNet1, hBase1⟩ : ∃ r1 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r f1 r1 ∧
      r1.net = omegaPhase1.renameNodes (· + d) ∧
      (fun id => (SourcePlacementRecovery.fork? r1 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive1 hRhs1, ?_, base_preserved_step (RefFire.fire hLive1 hRhs1) inv.baseEq⟩
    change contract nativeSignature r.net (13 + d) (22 + d) .lam .dupNeg _ = _
    rw [inv.netEq, contract_rename_add (by simp [omegaPhase0]), hC1]
  have s1Comp : RefFire compPolMixOracle r f1 r1 := hAg0.step_from_compareRequests s1Cmp
  have hNext0 : r.net.nextId = 24 + d := by rw [inv.netEq, nextId_rename_add (by simp [omegaPhase0]), hN0]
  have h17_1 : (records31G r1 (17 + d) .lapp).varShiftArg = 0 ∧ (records31G r1 (17 + d) .lapp).varShiftFn = 0 := by
    rw [records31G_preserved_step s1Cmp (by omega)]; exact inv.lappShifts
  have h23_1 : (records31G r1 (23 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r1 (23 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r1 (23 + d) .dupNeg).stk = omegaGenStk true k := by
    rw [records31G_preserved_step s1Cmp (by omega)]; exact inv.forkR_rec
  have hFL : (records31G r (22 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r (22 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r (22 + d) .dupNeg).stk = omegaGenStk false k := inv.forkL_rec
  have h26_1 : (records31G r1 (26 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r1 (26 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r1 (26 + d) .dupPos).stk = omegaGenStk false k := by
    have hEq26 : 26 + d = r.net.nextId + 2 := by omega
    rw [hEq26, records31G_born_step s1Cmp 2 .dupPos]
    dsimp only [f1, frameOf, actionOf, absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    cases (records31G r (22 + d) .dupNeg).acc0 with
    | false =>
      simp [absorbMgr31G, absorbOne31G, hFL.1, hFL.2.1, bshift0_apply_slot1, hFL.2.2, stripOnes_omegaGenStk]
    | true =>
      simp [absorbMgr31G, absorbOne31G, hFL.1, hFL.2.1, bshift0_apply_slot1, hFL.2.2, applyDyadic_id_eq, stripOnes_omegaGenStk]
  have h27_1 : (records31G r1 (27 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r1 (27 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r1 (27 + d) .dupNeg).stk = omegaGenStk false k := by
    have hEq27 : 27 + d = r.net.nextId + 3 := by omega
    rw [hEq27, records31G_born_step s1Cmp 3 .dupNeg]
    dsimp only [f1, frameOf, actionOf, absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    cases (records31G r (22 + d) .dupNeg).acc0 with
    | false =>
      simp [absorbMgr31G, absorbOne31G, hFL.1, hFL.2.1, bshift0_apply_slot1, hFL.2.2, stripOnes_omegaGenStk]
    | true =>
      simp [absorbMgr31G, absorbOne31G, hFL.1, hFL.2.1, bshift0_apply_slot1, hFL.2.2, applyDyadic_id_eq, stripOnes_omegaGenStk]
  have hReq23_1 : FrontCopyFanHistory.requestAt r1 (23 + d) = some dR := by
    simp only [FrontCopyFanHistory.requestAt, hBase1]
    rw [request_preserved_step s1Cmp (by rw [inv.netEq]; exact List.mem_map.mpr ⟨(23, .dupNeg), by simp [omegaPhase0], rfl⟩)
      (by change 23 + d ≠ 13 + d; omega) (by change 23 + d ≠ 22 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, inv.baseEq] using hReq23
  have hReq26_1 : FrontCopyFanHistory.requestAt r1 (26 + d) = some dL.asFront := by
    have hEq26 : 26 + d = r.net.nextId + 2 := by omega
    rw [hEq26]; simp only [FrontCopyFanHistory.requestAt, hBase1, request_born_step s1Cmp 2]
    change (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r.past (22 + d)).map
      ResidualRequests.Descriptor.asFront = some dL.asFront
    simpa only [FrontCopyFanHistory.requestAt, inv.baseEq] using congrArg (Option.map ResidualRequests.Descriptor.asFront) hReq22
  have hReq27_1 : FrontCopyFanHistory.requestAt r1 (27 + d) = some dL.asFront := by
    have hEq27 : 27 + d = r.net.nextId + 3 := by omega
    rw [hEq27]; simp only [FrontCopyFanHistory.requestAt, hBase1, request_born_step s1Cmp 3]
    change (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r.past (22 + d)).map
      ResidualRequests.Descriptor.asFront = some dL.asFront
    simpa only [FrontCopyFanHistory.requestAt, inv.baseEq] using congrArg (Option.map ResidualRequests.Descriptor.asFront) hReq22
  have hAg1 : PolMixAncestryAgree r1 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p n hp hn; rw [hNet1] at hp hn
    obtain ⟨qp, hqp, hEp⟩ := hShift omegaPhase1 _ hp
    obtain ⟨qn, hqn, hEn⟩ := hShift omegaPhase1 _ hn
    simp only [omegaPhase1, List.mem_cons, List.not_mem_nil, or_false] at hqp hqn
    have hpEq : p = 26 + d := by rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEp).2 (by decide) | exact (Prod.mk.inj hEp).1
    have hnEq : n = 23 + d ∨ n = 27 + d := by rcases hqn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEn).2 (by decide) | exact .inl (Prod.mk.inj hEn).1 | exact .inr (Prod.mk.inj hEn).1
    subst hpEq
    rcases hnEq with rfl | rfl
    · simp only [polMixDecision31G, h26_1.1, h26_1.2.1, h26_1.2.2, h23_1.1, h23_1.2.1, h23_1.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_1, hReq23_1]
      simp [ResidualRequests.Descriptor.asFront, hNeLR]
    · simp only [polMixDecision31G, h26_1.1, h26_1.2.1, h26_1.2.2, h27_1.1, h27_1.2.1, h27_1.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_1, hReq27_1]
      simp
  -- Step 2: (24+d, 20+d) (.lam × .app)
  have hLive2 : ActiveAt nativeSignature r1.net (24 + d) (20 + d) .lam .app :=
    hNet1 ▸ activeAt_rename_add hA1 d
  have hRhs2 : nativeRhs (FrontCopyFanHistory.compareRequests r1 (24 + d) (20 + d)) .lam .app =
      some (omegaRhs .lam .app false) := by
    cases FrontCopyFanHistory.compareRequests r1 (24 + d) (20 + d)
    · exact hR2
    · exact (oracle_irrelevant_off_fans .lam .app (by simp)).symm.trans hR2
  let f2 := frameOf FrontCopyFanHistory.compareRequests r1 (24 + d) (20 + d) .lam .app
  obtain ⟨r2, s2Cmp, hNet2, hBase2⟩ : ∃ r2 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r1 f2 r2 ∧
      r2.net = omegaPhase2.renameNodes (· + d) ∧
      (fun id => (SourcePlacementRecovery.fork? r2 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive2 hRhs2, ?_, base_preserved_step (RefFire.fire hLive2 hRhs2) hBase1⟩
    change contract nativeSignature r1.net (24 + d) (20 + d) .lam .app _ = _
    rw [hNet1, contract_rename_add (by simp [omegaPhase1]), hC2]
  have s2Comp : RefFire compPolMixOracle r1 f2 r2 := hAg1.step_from_compareRequests s2Cmp
  have hNext1 : r1.net.nextId = 28 + d := by rw [hNet1, nextId_rename_add (by simp [omegaPhase1]), hN1]
  have h17_2 : (records31G r2 (17 + d) .lapp).varShiftArg = 0 ∧ (records31G r2 (17 + d) .lapp).varShiftFn = 0 := by
    rw [records31G_preserved_step s2Cmp (by omega)]; exact h17_1
  have h23_2 : (records31G r2 (23 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r2 (23 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r2 (23 + d) .dupNeg).stk = omegaGenStk true k := by
    rw [records31G_preserved_step s2Cmp (by omega)]; exact h23_1
  have h26_2 : (records31G r2 (26 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r2 (26 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r2 (26 + d) .dupPos).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s2Cmp (by omega)]; exact h26_1
  have h27_2 : (records31G r2 (27 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r2 (27 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r2 (27 + d) .dupNeg).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s2Cmp (by omega)]; exact h27_1
  have hReq23_2 : FrontCopyFanHistory.requestAt r2 (23 + d) = some dR := by
    simp only [FrontCopyFanHistory.requestAt, hBase2]
    rw [request_preserved_step s2Cmp (by rw [hNet1]; exact List.mem_map.mpr ⟨(23, .dupNeg), by simp [omegaPhase1], rfl⟩)
      (by change 23 + d ≠ 24 + d; omega) (by change 23 + d ≠ 20 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase1] using hReq23_1
  have hReq26_2 : FrontCopyFanHistory.requestAt r2 (26 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase2]
    rw [request_preserved_step s2Cmp (by rw [hNet1]; exact List.mem_map.mpr ⟨(26, .dupPos), by simp [omegaPhase1], rfl⟩)
      (by change 26 + d ≠ 24 + d; omega) (by change 26 + d ≠ 20 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase1] using hReq26_1
  have hReq27_2 : FrontCopyFanHistory.requestAt r2 (27 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase2]
    rw [request_preserved_step s2Cmp (by rw [hNet1]; exact List.mem_map.mpr ⟨(27, .dupNeg), by simp [omegaPhase1], rfl⟩)
      (by change 27 + d ≠ 24 + d; omega) (by change 27 + d ≠ 20 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase1] using hReq27_1
  have hAg2 : PolMixAncestryAgree r2 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p n hp hn; rw [hNet2] at hp hn
    obtain ⟨qp, hqp, hEp⟩ := hShift omegaPhase2 _ hp
    obtain ⟨qn, hqn, hEn⟩ := hShift omegaPhase2 _ hn
    simp only [omegaPhase2, List.mem_cons, List.not_mem_nil, or_false] at hqp hqn
    have hpEq : p = 26 + d := by rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEp).2 (by decide) | exact (Prod.mk.inj hEp).1
    have hnEq : n = 23 + d ∨ n = 27 + d := by rcases hqn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEn).2 (by decide) | exact .inl (Prod.mk.inj hEn).1 | exact .inr (Prod.mk.inj hEn).1
    subst hpEq
    rcases hnEq with rfl | rfl
    · simp only [polMixDecision31G, h26_2.1, h26_2.2.1, h26_2.2.2, h23_2.1, h23_2.2.1, h23_2.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_2, hReq23_2]
      simp [ResidualRequests.Descriptor.asFront, hNeLR]
    · simp only [polMixDecision31G, h26_2.1, h26_2.2.1, h26_2.2.2, h27_2.1, h27_2.2.1, h27_2.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_2, hReq27_2]
      simp
  -- Step 3: (17+d, 27+d) (.lapp × .dupNeg)
  have hLive3 : ActiveAt nativeSignature r2.net (17 + d) (27 + d) .lapp .dupNeg :=
    hNet2 ▸ activeAt_rename_add hA2 d
  have hRhs3 : nativeRhs (FrontCopyFanHistory.compareRequests r2 (17 + d) (27 + d)) .lapp .dupNeg =
      some (omegaRhs .lapp .dupNeg false) := by
    cases FrontCopyFanHistory.compareRequests r2 (17 + d) (27 + d)
    · exact hR3
    · exact (oracle_irrelevant_off_fans .lapp .dupNeg (by simp)).symm.trans hR3
  let f3 := frameOf FrontCopyFanHistory.compareRequests r2 (17 + d) (27 + d) .lapp .dupNeg
  obtain ⟨r3, s3Cmp, hNet3, hBase3⟩ : ∃ r3 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r2 f3 r3 ∧
      r3.net = omegaPhase3.renameNodes (· + d) ∧
      (fun id => (SourcePlacementRecovery.fork? r3 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive3 hRhs3, ?_, base_preserved_step (RefFire.fire hLive3 hRhs3) hBase2⟩
    change contract nativeSignature r2.net (17 + d) (27 + d) .lapp .dupNeg _ = _
    rw [hNet2, contract_rename_add (by simp [omegaPhase2]), hC3]
  have s3Comp : RefFire compPolMixOracle r2 f3 r3 := hAg2.step_from_compareRequests s3Cmp
  have hNext2 : r2.net.nextId = 28 + d := by rw [hNet2, nextId_rename_add (by simp [omegaPhase2]), hN2]
  have h29_3 : (records31G r3 (29 + d) .lapp).varShiftArg = 0 ∧ (records31G r3 (29 + d) .lapp).varShiftFn = 0 := by
    have hEq29 : 29 + d = r2.net.nextId + 1 := by omega
    rw [hEq29, records31G_born_step s3Cmp 1 .lapp]
    dsimp only [f3, frameOf, actionOf, absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    simp [h17_2.1, h17_2.2]
  have h23_3 : (records31G r3 (23 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r3 (23 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r3 (23 + d) .dupNeg).stk = omegaGenStk true k := by
    rw [records31G_preserved_step s3Cmp (by omega)]; exact h23_2
  have h26_3 : (records31G r3 (26 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r3 (26 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r3 (26 + d) .dupPos).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s3Cmp (by omega)]; exact h26_2
  have h30_3 : (records31G r3 (30 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r3 (30 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r3 (30 + d) .dupNeg).stk = omegaGenStk false k := by
    have hEq30 : 30 + d = r2.net.nextId + 2 := by omega
    rw [hEq30, records31G_born_step s3Cmp 2 .dupNeg]
    dsimp only [f3, frameOf, actionOf, absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    rw [h17_2.1]
    cases (records31G r2 (27 + d) .dupNeg).acc0 with
    | false =>
      simp [h27_2.1, h27_2.2.1, h27_2.2.2]
    | true =>
      simp [absorbMgr31G, absorbOne31G, h27_2.1, h27_2.2.1, h27_2.2.2, applyDyadic_id_eq, stripOnes_omegaGenStk]
  have h31_3 : (records31G r3 (31 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r3 (31 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r3 (31 + d) .dupNeg).stk = omegaGenStk false k := by
    have hEq31 : 31 + d = r2.net.nextId + 3 := by omega
    rw [hEq31, records31G_born_step s3Cmp 3 .dupNeg]
    dsimp only [f3, frameOf, actionOf, absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    rw [h17_2.2]
    cases (records31G r2 (27 + d) .dupNeg).acc0 with
    | false =>
      simp [h27_2.1, h27_2.2.1, h27_2.2.2]
    | true =>
      simp [absorbMgr31G, absorbOne31G, h27_2.1, h27_2.2.1, h27_2.2.2, applyDyadic_id_eq, stripOnes_omegaGenStk]
  have hReq23_3 : FrontCopyFanHistory.requestAt r3 (23 + d) = some dR := by
    simp only [FrontCopyFanHistory.requestAt, hBase3]
    rw [request_preserved_step s3Cmp (by rw [hNet2]; exact List.mem_map.mpr ⟨(23, .dupNeg), by simp [omegaPhase2], rfl⟩)
      (by change 23 + d ≠ 17 + d; omega) (by change 23 + d ≠ 27 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase2] using hReq23_2
  have hReq26_3 : FrontCopyFanHistory.requestAt r3 (26 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase3]
    rw [request_preserved_step s3Cmp (by rw [hNet2]; exact List.mem_map.mpr ⟨(26, .dupPos), by simp [omegaPhase2], rfl⟩)
      (by change 26 + d ≠ 17 + d; omega) (by change 26 + d ≠ 27 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase2] using hReq26_2
  have hReq30_3 : FrontCopyFanHistory.requestAt r3 (30 + d) = some dL.asFront := by
    have hEq30 : 30 + d = r2.net.nextId + 2 := by omega
    rw [hEq30]; simp only [FrontCopyFanHistory.requestAt, hBase3, request_born_step s3Cmp 2]
    change (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r2.past (27 + d)).map
      ResidualRequests.Descriptor.asFront = some dL.asFront
    simpa only [FrontCopyFanHistory.requestAt, hBase2, ResidualRequests.Descriptor.asFront] using
      congrArg (Option.map ResidualRequests.Descriptor.asFront) hReq27_2
  have hReq31_3 : FrontCopyFanHistory.requestAt r3 (31 + d) = some dL.asFront := by
    have hEq31 : 31 + d = r2.net.nextId + 3 := by omega
    rw [hEq31]; simp only [FrontCopyFanHistory.requestAt, hBase3, request_born_step s3Cmp 3]
    change (FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r2.past (27 + d)).map
      ResidualRequests.Descriptor.asFront = some dL.asFront
    simpa only [FrontCopyFanHistory.requestAt, hBase2, ResidualRequests.Descriptor.asFront] using
      congrArg (Option.map ResidualRequests.Descriptor.asFront) hReq27_2
  have hAg3 : PolMixAncestryAgree r3 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p n hp hn; rw [hNet3] at hp hn
    obtain ⟨qp, hqp, hEp⟩ := hShift omegaPhase3 _ hp
    obtain ⟨qn, hqn, hEn⟩ := hShift omegaPhase3 _ hn
    simp only [omegaPhase3, List.mem_cons, List.not_mem_nil, or_false] at hqp hqn
    have hpEq : p = 26 + d := by rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEp).2 (by decide) | exact (Prod.mk.inj hEp).1
    have hnEq : n = 23 + d ∨ n = 30 + d ∨ n = 31 + d := by
      rcases hqn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEn).2 (by decide) | exact .inl (Prod.mk.inj hEn).1 |
              exact .inr (.inl (Prod.mk.inj hEn).1) | exact .inr (.inr (Prod.mk.inj hEn).1)
    subst hpEq
    rcases hnEq with rfl | rfl | rfl
    · simp only [polMixDecision31G, h26_3.1, h26_3.2.1, h26_3.2.2, h23_3.1, h23_3.2.1, h23_3.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_3, hReq23_3]
      simp [ResidualRequests.Descriptor.asFront, hNeLR]
    · simp only [polMixDecision31G, h26_3.1, h26_3.2.1, h26_3.2.2, h30_3.1, h30_3.2.1, h30_3.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_3, hReq30_3]; simp
    · simp only [polMixDecision31G, h26_3.1, h26_3.2.1, h26_3.2.2, h31_3.1, h31_3.2.1, h31_3.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_3, hReq31_3]; simp
  -- Step 4: (28+d, 21+d) (.lapp × .nfrcNeg)
  have hLive4 : ActiveAt nativeSignature r3.net (28 + d) (21 + d) .lapp .nfrcNeg :=
    hNet3 ▸ activeAt_rename_add hA3 d
  have hRhs4 : nativeRhs (FrontCopyFanHistory.compareRequests r3 (28 + d) (21 + d)) .lapp .nfrcNeg =
      some (omegaRhs .lapp .nfrcNeg false) := by
    cases FrontCopyFanHistory.compareRequests r3 (28 + d) (21 + d)
    · exact hR4
    · exact (oracle_irrelevant_off_fans .lapp .nfrcNeg (by simp)).symm.trans hR4
  let f4 := frameOf FrontCopyFanHistory.compareRequests r3 (28 + d) (21 + d) .lapp .nfrcNeg
  obtain ⟨r4, s4Cmp, hNet4, hBase4⟩ : ∃ r4 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r3 f4 r4 ∧
      r4.net = omegaPhase4.renameNodes (· + d) ∧
      (fun id => (SourcePlacementRecovery.fork? r4 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive4 hRhs4, ?_, base_preserved_step (RefFire.fire hLive4 hRhs4) hBase3⟩
    change contract nativeSignature r3.net (28 + d) (21 + d) .lapp .nfrcNeg _ = _
    rw [hNet3, contract_rename_add (by simp [omegaPhase3]), hC4]
  have s4Comp : RefFire compPolMixOracle r3 f4 r4 := hAg3.step_from_compareRequests s4Cmp
  have hNext3 : r3.net.nextId = 32 + d := by rw [hNet3, nextId_rename_add (by simp [omegaPhase3]), hN3]
  have h29_4 : (records31G r4 (29 + d) .lapp).varShiftArg = 0 ∧ (records31G r4 (29 + d) .lapp).varShiftFn = 0 := by
    rw [records31G_preserved_step s4Cmp (by omega)]; exact h29_3
  have h23_4 : (records31G r4 (23 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r4 (23 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r4 (23 + d) .dupNeg).stk = omegaGenStk true k := by
    rw [records31G_preserved_step s4Cmp (by omega)]; exact h23_3
  have h26_4 : (records31G r4 (26 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r4 (26 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r4 (26 + d) .dupPos).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s4Cmp (by omega)]; exact h26_3
  have h30_4 : (records31G r4 (30 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r4 (30 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r4 (30 + d) .dupNeg).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s4Cmp (by omega)]; exact h30_3
  have h31_4 : (records31G r4 (31 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r4 (31 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r4 (31 + d) .dupNeg).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s4Cmp (by omega)]; exact h31_3
  have hReq23_4 : FrontCopyFanHistory.requestAt r4 (23 + d) = some dR := by
    simp only [FrontCopyFanHistory.requestAt, hBase4]
    rw [request_preserved_step s4Cmp (by rw [hNet3]; exact List.mem_map.mpr ⟨(23, .dupNeg), by simp [omegaPhase3], rfl⟩)
      (by change 23 + d ≠ 28 + d; omega) (by change 23 + d ≠ 21 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase3] using hReq23_3
  have hReq26_4 : FrontCopyFanHistory.requestAt r4 (26 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase4]
    rw [request_preserved_step s4Cmp (by rw [hNet3]; exact List.mem_map.mpr ⟨(26, .dupPos), by simp [omegaPhase3], rfl⟩)
      (by change 26 + d ≠ 28 + d; omega) (by change 26 + d ≠ 21 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase3] using hReq26_3
  have hReq30_4 : FrontCopyFanHistory.requestAt r4 (30 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase4]
    rw [request_preserved_step s4Cmp (by rw [hNet3]; exact List.mem_map.mpr ⟨(30, .dupNeg), by simp [omegaPhase3], rfl⟩)
      (by change 30 + d ≠ 28 + d; omega) (by change 30 + d ≠ 21 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase3] using hReq30_3
  have hReq31_4 : FrontCopyFanHistory.requestAt r4 (31 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase4]
    rw [request_preserved_step s4Cmp (by rw [hNet3]; exact List.mem_map.mpr ⟨(31, .dupNeg), by simp [omegaPhase3], rfl⟩)
      (by change 31 + d ≠ 28 + d; omega) (by change 31 + d ≠ 21 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase3] using hReq31_3
  have hAg4 : PolMixAncestryAgree r4 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p n hp hn; rw [hNet4] at hp hn
    obtain ⟨qp, hqp, hEp⟩ := hShift omegaPhase4 _ hp
    obtain ⟨qn, hqn, hEn⟩ := hShift omegaPhase4 _ hn
    simp only [omegaPhase4, List.mem_cons, List.not_mem_nil, or_false] at hqp hqn
    have hpEq : p = 26 + d := by rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEp).2 (by decide) | exact (Prod.mk.inj hEp).1
    have hnEq : n = 23 + d ∨ n = 30 + d ∨ n = 31 + d := by
      rcases hqn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEn).2 (by decide) | exact .inl (Prod.mk.inj hEn).1 |
              exact .inr (.inl (Prod.mk.inj hEn).1) | exact .inr (.inr (Prod.mk.inj hEn).1)
    subst hpEq
    rcases hnEq with rfl | rfl | rfl
    · simp only [polMixDecision31G, h26_4.1, h26_4.2.1, h26_4.2.2, h23_4.1, h23_4.2.1, h23_4.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_4, hReq23_4]
      simp [ResidualRequests.Descriptor.asFront, hNeLR]
    · simp only [polMixDecision31G, h26_4.1, h26_4.2.1, h26_4.2.2, h30_4.1, h30_4.2.1, h30_4.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_4, hReq30_4]; simp
    · simp only [polMixDecision31G, h26_4.1, h26_4.2.1, h26_4.2.2, h31_4.1, h31_4.2.1, h31_4.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_4, hReq31_4]; simp
  -- Step 5: (26+d, 23+d) (.dupPos × .dupNeg → COMM = false!)
  have hLive5 : ActiveAt nativeSignature r4.net (26 + d) (23 + d) .dupPos .dupNeg :=
    hNet4 ▸ activeAt_rename_add hA4 d
  have hCmp5 : FrontCopyFanHistory.compareRequests r4 (26 + d) (23 + d) = false := by
    simp only [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq26_4, hReq23_4]
    simp [ResidualRequests.Descriptor.asFront, hNeLR]
  have hPol5 : polMixDecision31G (records31G r4 (26 + d) .dupPos) (records31G r4 (23 + d) .dupNeg) = false := by
    simp [polMixDecision31G, h26_4.1, h26_4.2.1, h23_4.1, h23_4.2.1]
  have hRhs5 : nativeRhs (FrontCopyFanHistory.compareRequests r4 (26 + d) (23 + d)) .dupPos .dupNeg =
      some (omegaRhs .dupPos .dupNeg false) := by rw [hCmp5]; exact hR5
  let f5 := frameOf FrontCopyFanHistory.compareRequests r4 (26 + d) (23 + d) .dupPos .dupNeg
  obtain ⟨r5, s5Cmp, hNet5, hBase5⟩ : ∃ r5 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r4 f5 r5 ∧
      r5.net = omegaPhase5.renameNodes (· + d) ∧
      (fun id => (SourcePlacementRecovery.fork? r5 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive5 hRhs5, ?_, base_preserved_step (RefFire.fire hLive5 hRhs5) hBase4⟩
    change contract nativeSignature r4.net (26 + d) (23 + d) .dupPos .dupNeg _ = _
    rw [hNet4, contract_rename_add (by simp [omegaPhase4]), hC5]
  have s5Comp : RefFire compPolMixOracle r4 f5 r5 := hAg4.step_from_compareRequests s5Cmp
  have hNext4 : r4.net.nextId = 34 + d := by rw [hNet4, nextId_rename_add (by simp [omegaPhase4]), hN4]
  let dL' := FrontCopyFanHistory.copied dL.asFront dR false
  let dR' := FrontCopyFanHistory.copied dL.asFront dR true
  have hNeLR' : dL'.owner ≠ dR'.owner := copied_false_ne_true dL.asFront dR hCutLR
  have hNeL_L' : dL.asFront.owner ≠ dL'.owner := copied_ne_outer dL.asFront dR false
  have hNeL_R' : dL.asFront.owner ≠ dR'.owner := copied_ne_outer dL.asFront dR true
  have h29_5 : (records31G r5 (29 + d) .lapp).varShiftArg = 0 ∧ (records31G r5 (29 + d) .lapp).varShiftFn = 0 := by
    rw [records31G_preserved_step s5Cmp (by omega)]; exact h29_4
  have h30_5 : (records31G r5 (30 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r5 (30 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r5 (30 + d) .dupNeg).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s5Cmp (by omega)]; exact h30_4
  have h31_5 : (records31G r5 (31 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r5 (31 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r5 (31 + d) .dupNeg).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s5Cmp (by omega)]; exact h31_4
  have h34_5 : (records31G r5 (34 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r5 (34 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r5 (34 + d) .dupNeg).stk = omegaGenStk false (k + 1) := by
    have hEq34 : 34 + d = r4.net.nextId + 0 := by omega
    rw [hEq34, records31G_born_step s5Cmp 0 .dupNeg]
    dsimp only [f5, frameOf, actionOf]
    rw [hPol5]
    dsimp only [absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    simp only [Bool.false_eq_true, beq_self_eq_true, show (0 : Nat) < 2 from by decide,
      ↓reduceIte, absorbMgr31G, absorbOne31G, h23_4.1, h23_4.2.1]
    rw [← applyDyadic_stripOnes_arg (.pushBit false) 1 _, h23_4.2.2, pushBit_apply_omegaGen]
    simp [stripOnes_omegaGenStk]
  have h35_5 : (records31G r5 (35 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r5 (35 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r5 (35 + d) .dupNeg).stk = omegaGenStk true (k + 1) := by
    have hEq35 : 35 + d = r4.net.nextId + 1 := by omega
    rw [hEq35, records31G_born_step s5Cmp 1 .dupNeg]
    dsimp only [f5, frameOf, actionOf]
    rw [hPol5]
    dsimp only [absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    simp only [Bool.false_eq_true, beq_self_eq_true, show (1 : Nat) < 2 from by decide,
      show (1 == 0) = false from rfl, ↓reduceIte, absorbMgr31G, absorbOne31G, h23_4.1, h23_4.2.1]
    rw [← applyDyadic_stripOnes_arg (.pushBit true) 1 _, h23_4.2.2, pushBit_apply_omegaGen]
    simp [stripOnes_omegaGenStk]
  have h36_5 : (records31G r5 (36 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r5 (36 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r5 (36 + d) .dupPos).stk = omegaGenStk false k := by
    have hEq36 : 36 + d = r4.net.nextId + 2 := by omega
    rw [hEq36, records31G_born_step s5Cmp 2 .dupPos]
    dsimp only [f5, frameOf, actionOf]
    rw [hPol5]
    dsimp only [absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    cases (records31G r4 (26 + d) .dupPos).acc0 with
    | false =>
      simp [h26_4.1, h26_4.2.1, h26_4.2.2]
    | true =>
      simp [absorbMgr31G, absorbOne31G, h26_4.1, h26_4.2.1, h26_4.2.2, applyDyadic_id_eq, stripOnes_omegaGenStk]
  have h37_5 : (records31G r5 (37 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r5 (37 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r5 (37 + d) .dupPos).stk = omegaGenStk false k := by
    have hEq37 : 37 + d = r4.net.nextId + 3 := by omega
    rw [hEq37, records31G_born_step s5Cmp 3 .dupPos]
    dsimp only [f5, frameOf, actionOf]
    rw [hPol5]
    dsimp only [absorbedChildRecord31G, rawChildRecord31G, emittedCoreMgr31G]
    cases (records31G r4 (26 + d) .dupPos).acc1 with
    | false =>
      simp [h26_4.1, h26_4.2.1, h26_4.2.2]
    | true =>
      simp [absorbMgr31G, absorbOne31G, h26_4.1, h26_4.2.1, h26_4.2.2, applyDyadic_id_eq, stripOnes_omegaGenStk]
  have hPair5 : f5.action.pairing = some false := by simp [f5, frameOf, actionOf, hCmp5]
  have hReq30_5 : FrontCopyFanHistory.requestAt r5 (30 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase5]
    rw [request_preserved_step s5Cmp (by rw [hNet4]; exact List.mem_map.mpr ⟨(30, .dupNeg), by simp [omegaPhase4], rfl⟩)
      (by change 30 + d ≠ 26 + d; omega) (by change 30 + d ≠ 23 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq30_4
  have hReq31_5 : FrontCopyFanHistory.requestAt r5 (31 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase5]
    rw [request_preserved_step s5Cmp (by rw [hNet4]; exact List.mem_map.mpr ⟨(31, .dupNeg), by simp [omegaPhase4], rfl⟩)
      (by change 31 + d ≠ 26 + d; omega) (by change 31 + d ≠ 23 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq31_4
  have hReq34_5 : FrontCopyFanHistory.requestAt r5 (34 + d) = some dL' := by
    have hEq34 : 34 + d = r4.net.nextId + 0 := by omega
    rw [hEq34]; simp only [FrontCopyFanHistory.requestAt, hBase5, request_born_step s5Cmp 0, hPair5]
    have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (26 + d) = some dL.asFront := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq26_4
    have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (23 + d) = some dR := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq23_4
    change (do let p ← FrontCopyFanHistory.history _ r4.past (26 + d); let n ← FrontCopyFanHistory.history _ r4.past (23 + d); FrontCopyFanHistory.born p n 0) = _
    rw [hP, hN]; rfl
  have hReq35_5 : FrontCopyFanHistory.requestAt r5 (35 + d) = some dR' := by
    have hEq35 : 35 + d = r4.net.nextId + 1 := by omega
    rw [hEq35]; simp only [FrontCopyFanHistory.requestAt, hBase5, request_born_step s5Cmp 1, hPair5]
    have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (26 + d) = some dL.asFront := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq26_4
    have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (23 + d) = some dR := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq23_4
    change (do let p ← FrontCopyFanHistory.history _ r4.past (26 + d); let n ← FrontCopyFanHistory.history _ r4.past (23 + d); FrontCopyFanHistory.born p n 1) = _
    rw [hP, hN]; rfl
  have hReq36_5 : FrontCopyFanHistory.requestAt r5 (36 + d) = some dL.asFront := by
    have hEq36 : 36 + d = r4.net.nextId + 2 := by omega
    rw [hEq36]; simp only [FrontCopyFanHistory.requestAt, hBase5, request_born_step s5Cmp 2, hPair5]
    have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (26 + d) = some dL.asFront := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq26_4
    have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (23 + d) = some dR := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq23_4
    change (do let p ← FrontCopyFanHistory.history _ r4.past (26 + d); let n ← FrontCopyFanHistory.history _ r4.past (23 + d); FrontCopyFanHistory.born p n 2) = _
    rw [hP, hN]; rfl
  have hReq37_5 : FrontCopyFanHistory.requestAt r5 (37 + d) = some dL.asFront := by
    have hEq37 : 37 + d = r4.net.nextId + 3 := by omega
    rw [hEq37]; simp only [FrontCopyFanHistory.requestAt, hBase5, request_born_step s5Cmp 3, hPair5]
    have hP : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (26 + d) = some dL.asFront := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq26_4
    have hN : FrontCopyFanHistory.history (SourceForkRequests.lookup allLAPP ReferenceExamples.omega) r4.past (23 + d) = some dR := by
      simpa only [FrontCopyFanHistory.requestAt, hBase4] using hReq23_4
    change (do let p ← FrontCopyFanHistory.history _ r4.past (26 + d); let n ← FrontCopyFanHistory.history _ r4.past (23 + d); FrontCopyFanHistory.born p n 3) = _
    rw [hP, hN]; rfl
  have hAg5 : PolMixAncestryAgree r5 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p n hp hn; rw [hNet5] at hp hn
    obtain ⟨qp, hqp, hEp⟩ := hShift omegaPhase5 _ hp
    obtain ⟨qn, hqn, hEn⟩ := hShift omegaPhase5 _ hn
    simp only [omegaPhase5, List.mem_cons, List.not_mem_nil, or_false] at hqp hqn
    have hpEq : p = 36 + d ∨ p = 37 + d := by
      rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEp).2 (by decide) | exact .inl (Prod.mk.inj hEp).1 | exact .inr (Prod.mk.inj hEp).1
    have hnEq : n = 30 + d ∨ n = 31 + d ∨ n = 34 + d ∨ n = 35 + d := by
      rcases hqn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEn).2 (by decide) | exact .inl (Prod.mk.inj hEn).1 |
              exact .inr (.inl (Prod.mk.inj hEn).1) |
              exact .inr (.inr (.inl (Prod.mk.inj hEn).1)) |
              exact .inr (.inr (.inr (Prod.mk.inj hEn).1))
    rcases hpEq with rfl | rfl <;> rcases hnEq with rfl | rfl | rfl | rfl
    · simp only [polMixDecision31G, h36_5.1, h36_5.2.1, h36_5.2.2, h30_5.1, h30_5.2.1, h30_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_5, hReq30_5]; simp
    · simp only [polMixDecision31G, h36_5.1, h36_5.2.1, h36_5.2.2, h31_5.1, h31_5.2.1, h31_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_5, hReq31_5]; simp
    · simp only [polMixDecision31G, h36_5.1, h36_5.2.1, h36_5.2.2, h34_5.1, h34_5.2.1, h34_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_5, hReq34_5]; simp [hNeL_L']
    · simp only [polMixDecision31G, h36_5.1, h36_5.2.1, h36_5.2.2, h35_5.1, h35_5.2.1, h35_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_5, hReq35_5]; simp [hNeL_R']
    · simp only [polMixDecision31G, h37_5.1, h37_5.2.1, h37_5.2.2, h30_5.1, h30_5.2.1, h30_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq37_5, hReq30_5]; simp
    · simp only [polMixDecision31G, h37_5.1, h37_5.2.1, h37_5.2.2, h31_5.1, h31_5.2.1, h31_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq37_5, hReq31_5]; simp
    · simp only [polMixDecision31G, h37_5.1, h37_5.2.1, h37_5.2.2, h34_5.1, h34_5.2.1, h34_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq37_5, hReq34_5]; simp [hNeL_L']
    · simp only [polMixDecision31G, h37_5.1, h37_5.2.1, h37_5.2.2, h35_5.1, h35_5.2.1, h35_5.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq37_5, hReq35_5]; simp [hNeL_R']
  -- Step 6: (37+d, 30+d) (.dupPos × .dupNeg → ANN = true!)
  have hLive6 : ActiveAt nativeSignature r5.net (37 + d) (30 + d) .dupPos .dupNeg :=
    hNet5 ▸ activeAt_rename_add hA5 d
  have hCmp6 : FrontCopyFanHistory.compareRequests r5 (37 + d) (30 + d) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq37_5, hReq30_5]
  have hRhs6 : nativeRhs (FrontCopyFanHistory.compareRequests r5 (37 + d) (30 + d)) .dupPos .dupNeg =
      some (omegaRhs .dupPos .dupNeg true) := by rw [hCmp6]; exact hR6
  let f6 := frameOf FrontCopyFanHistory.compareRequests r5 (37 + d) (30 + d) .dupPos .dupNeg
  obtain ⟨r6, s6Cmp, hNet6, hBase6⟩ : ∃ r6 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r5 f6 r6 ∧
      r6.net = omegaPhase6.renameNodes (· + d) ∧
      (fun id => (SourcePlacementRecovery.fork? r6 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive6 hRhs6, ?_, base_preserved_step (RefFire.fire hLive6 hRhs6) hBase5⟩
    change contract nativeSignature r5.net (37 + d) (30 + d) .dupPos .dupNeg _ = _
    rw [hNet5, contract_rename_add (by simp [omegaPhase5]), hC6]
  have s6Comp : RefFire compPolMixOracle r5 f6 r6 := hAg5.step_from_compareRequests s6Cmp
  have hNext5 : r5.net.nextId = 38 + d := by rw [hNet5, nextId_rename_add (by simp [omegaPhase5]), hN5]
  have h29_6 : (records31G r6 (29 + d) .lapp).varShiftArg = 0 ∧ (records31G r6 (29 + d) .lapp).varShiftFn = 0 := by
    rw [records31G_preserved_step s6Cmp (by omega)]; exact h29_5
  have h31_6 : (records31G r6 (31 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r6 (31 + d) .dupNeg).slot = 2 ∧
      stripOnes (records31G r6 (31 + d) .dupNeg).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s6Cmp (by omega)]; exact h31_5
  have h34_6 : (records31G r6 (34 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r6 (34 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r6 (34 + d) .dupNeg).stk = omegaGenStk false (k + 1) := by
    rw [records31G_preserved_step s6Cmp (by omega)]; exact h34_5
  have h35_6 : (records31G r6 (35 + d) .dupNeg).scopeHandle = 7 ∧
      (records31G r6 (35 + d) .dupNeg).slot = 1 ∧
      stripOnes (records31G r6 (35 + d) .dupNeg).stk = omegaGenStk true (k + 1) := by
    rw [records31G_preserved_step s6Cmp (by omega)]; exact h35_5
  have h36_6 : (records31G r6 (36 + d) .dupPos).scopeHandle = 7 ∧
      (records31G r6 (36 + d) .dupPos).slot = 2 ∧
      stripOnes (records31G r6 (36 + d) .dupPos).stk = omegaGenStk false k := by
    rw [records31G_preserved_step s6Cmp (by omega)]; exact h36_5
  have hReq31_6 : FrontCopyFanHistory.requestAt r6 (31 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase6]
    rw [request_preserved_step s6Cmp (by rw [hNet5]; exact List.mem_map.mpr ⟨(31, .dupNeg), by simp [omegaPhase5], rfl⟩)
      (by change 31 + d ≠ 37 + d; omega) (by change 31 + d ≠ 30 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase5] using hReq31_5
  have hReq34_6 : FrontCopyFanHistory.requestAt r6 (34 + d) = some dL' := by
    simp only [FrontCopyFanHistory.requestAt, hBase6]
    rw [request_preserved_step s6Cmp (by rw [hNet5]; exact List.mem_map.mpr ⟨(34, .dupNeg), by simp [omegaPhase5], rfl⟩)
      (by change 34 + d ≠ 37 + d; omega) (by change 34 + d ≠ 30 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase5] using hReq34_5
  have hReq35_6 : FrontCopyFanHistory.requestAt r6 (35 + d) = some dR' := by
    simp only [FrontCopyFanHistory.requestAt, hBase6]
    rw [request_preserved_step s6Cmp (by rw [hNet5]; exact List.mem_map.mpr ⟨(35, .dupNeg), by simp [omegaPhase5], rfl⟩)
      (by change 35 + d ≠ 37 + d; omega) (by change 35 + d ≠ 30 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase5] using hReq35_5
  have hReq36_6 : FrontCopyFanHistory.requestAt r6 (36 + d) = some dL.asFront := by
    simp only [FrontCopyFanHistory.requestAt, hBase6]
    rw [request_preserved_step s6Cmp (by rw [hNet5]; exact List.mem_map.mpr ⟨(36, .dupPos), by simp [omegaPhase5], rfl⟩)
      (by change 36 + d ≠ 37 + d; omega) (by change 36 + d ≠ 30 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase5] using hReq36_5
  have hAg6 : PolMixAncestryAgree r6 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p n hp hn; rw [hNet6] at hp hn
    obtain ⟨qp, hqp, hEp⟩ := hShift omegaPhase6 _ hp
    obtain ⟨qn, hqn, hEn⟩ := hShift omegaPhase6 _ hn
    simp only [omegaPhase6, List.mem_cons, List.not_mem_nil, or_false] at hqp hqn
    have hpEq : p = 36 + d := by rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEp).2 (by decide) | exact (Prod.mk.inj hEp).1
    have hnEq : n = 31 + d ∨ n = 34 + d ∨ n = 35 + d := by
      rcases hqn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd (Prod.mk.inj hEn).2 (by decide) | exact .inl (Prod.mk.inj hEn).1 |
              exact .inr (.inl (Prod.mk.inj hEn).1) | exact .inr (.inr (Prod.mk.inj hEn).1)
    subst hpEq
    rcases hnEq with rfl | rfl | rfl
    · simp only [polMixDecision31G, h36_6.1, h36_6.2.1, h36_6.2.2, h31_6.1, h31_6.2.1, h31_6.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_6, hReq31_6]; simp
    · simp only [polMixDecision31G, h36_6.1, h36_6.2.1, h36_6.2.2, h34_6.1, h34_6.2.1, h34_6.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_6, hReq34_6]; simp [hNeL_L']
    · simp only [polMixDecision31G, h36_6.1, h36_6.2.1, h36_6.2.2, h35_6.1, h35_6.2.1, h35_6.2.2,
        FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_6, hReq35_6]; simp [hNeL_R']
  -- Step 7: (36+d, 31+d) (.dupPos × .dupNeg → ANN = true!)
  have hLive7 : ActiveAt nativeSignature r6.net (36 + d) (31 + d) .dupPos .dupNeg :=
    hNet6 ▸ activeAt_rename_add hA6 d
  have hCmp7 : FrontCopyFanHistory.compareRequests r6 (36 + d) (31 + d) = true := by
    simp [FrontCopyFanHistory.compareRequests, FrontCopyFanHistory.keyAt, hReq36_6, hReq31_6]
  have hRhs7 : nativeRhs (FrontCopyFanHistory.compareRequests r6 (36 + d) (31 + d)) .dupPos .dupNeg =
      some (omegaRhs .dupPos .dupNeg true) := by rw [hCmp7]; exact hR6
  let f7 := frameOf FrontCopyFanHistory.compareRequests r6 (36 + d) (31 + d) .dupPos .dupNeg
  obtain ⟨r7, s7Cmp, hNet7, hBase7⟩ : ∃ r7 : RefState,
      RefFire FrontCopyFanHistory.compareRequests r6 f7 r7 ∧
      r7.net = omegaPhase0.renameNodes (· + 12 * (k + 1)) ∧
      (fun id => (SourcePlacementRecovery.fork? r7 id).bind SourceForkRequests.fromOrigin) =
        SourceForkRequests.lookup allLAPP ReferenceExamples.omega := by
    refine ⟨_, RefFire.fire hLive7 hRhs7, ?_, base_preserved_step (RefFire.fire hLive7 hRhs7) hBase6⟩
    change contract nativeSignature r6.net (36 + d) (31 + d) .dupPos .dupNeg _ = _
    rw [hNet6, contract_rename_add (by simp [omegaPhase6]), hC7, renameNodes_add_comp]
    have hD : 12 + d = 12 * (k + 1) := by dsimp only [d]; omega
    rw [hD]
  have s7Comp : RefFire compPolMixOracle r6 f7 r7 := hAg6.step_from_compareRequests s7Cmp
  have hNext6 : r6.net.nextId = 37 + d := by rw [hNet6, nextId_rename_add (by simp [omegaPhase6]), hN6]
  have hAg7 : PolMixAncestryAgree r7 := by
    apply PolMixAncestryAgreeStrong.to_agree
    apply polMixAncestryAgreeStrong_of_raw31G
    intro p _ hp _; rw [hNet7] at hp
    obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hp
    simp only [omegaPhase0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> cases (Prod.mk.inj hEq).2
  have h17_7 : (records31G r7 (17 + 12 * (k + 1)) .lapp).varShiftArg = 0 ∧
      (records31G r7 (17 + 12 * (k + 1)) .lapp).varShiftFn = 0 := by
    have hEq : 17 + 12 * (k + 1) = 29 + d := by dsimp only [d]; omega
    rw [hEq, records31G_preserved_step s7Cmp (by omega)]; exact h29_6
  have h22_7 : (records31G r7 (22 + 12 * (k + 1)) .dupNeg).scopeHandle = 7 ∧
      (records31G r7 (22 + 12 * (k + 1)) .dupNeg).slot = 1 ∧
      stripOnes (records31G r7 (22 + 12 * (k + 1)) .dupNeg).stk = omegaGenStk false (k + 1) := by
    have hEq : 22 + 12 * (k + 1) = 34 + d := by dsimp only [d]; omega
    rw [hEq, records31G_preserved_step s7Cmp (by omega)]; exact h34_6
  have h23_7 : (records31G r7 (23 + 12 * (k + 1)) .dupNeg).scopeHandle = 7 ∧
      (records31G r7 (23 + 12 * (k + 1)) .dupNeg).slot = 1 ∧
      stripOnes (records31G r7 (23 + 12 * (k + 1)) .dupNeg).stk = omegaGenStk true (k + 1) := by
    have hEq : 23 + 12 * (k + 1) = 35 + d := by dsimp only [d]; omega
    rw [hEq, records31G_preserved_step s7Cmp (by omega)]; exact h35_6
  have hReq22_7 : FrontCopyFanHistory.requestAt r7 (22 + 12 * (k + 1)) = some dL' := by
    have hEq : 22 + 12 * (k + 1) = 34 + d := by dsimp only [d]; omega
    rw [hEq]; simp only [FrontCopyFanHistory.requestAt, hBase7]
    rw [request_preserved_step s7Cmp (by rw [hNet6]; exact List.mem_map.mpr ⟨(34, .dupNeg), by simp [omegaPhase6], rfl⟩)
      (by change 34 + d ≠ 36 + d; omega) (by change 34 + d ≠ 31 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase6] using hReq34_6
  have hReq23_7 : FrontCopyFanHistory.requestAt r7 (23 + 12 * (k + 1)) = some dR' := by
    have hEq : 23 + 12 * (k + 1) = 35 + d := by dsimp only [d]; omega
    rw [hEq]; simp only [FrontCopyFanHistory.requestAt, hBase7]
    rw [request_preserved_step s7Cmp (by rw [hNet6]; exact List.mem_map.mpr ⟨(35, .dupNeg), by simp [omegaPhase6], rfl⟩)
      (by change 35 + d ≠ 36 + d; omega) (by change 35 + d ≠ 31 + d; omega)]
    simpa only [FrontCopyFanHistory.requestAt, hBase6] using hReq35_6
  have hTr7 : TraceAgree [f1, f2, f3, f4, f5, f6, f7] r r7 :=
    .cons hAg0 s1Comp s1Cmp (.cons hAg1 s2Comp s2Cmp (.cons hAg2 s3Comp s3Cmp
      (.cons hAg3 s4Comp s4Cmp (.cons hAg4 s5Comp s5Cmp (.cons hAg5 s6Comp s6Cmp
        (.cons hAg6 s7Comp s7Cmp (.nil hAg7)))))))
  have hPair6 : f6.action.pairing = some true := by simp [f6, frameOf, actionOf, hCmp6]
  have hPair7 : f7.action.pairing = some true := by simp [f7, frameOf, actionOf, hCmp7]
  refine ⟨[f1, f2, f3, f4, f5, f6, f7], r7, hTr7, rfl, ?_, ?_,
    ⟨hNet7, hBase7, h17_7, h22_7, h23_7, ⟨dL', dR', hReq22_7, hReq23_7, hNeLR', rfl, hBaseLR ▸ hCutLR⟩⟩⟩
  · simp [List.countP_nil, hPair5, hPair6, hPair7, f1, f2, f3, f4, frameOf, actionOf]
  · simp [List.countP_nil, hPair5, hPair6, hPair7, f1, f2, f3, f4, frameOf, actionOf]

/-- **Parametric Theorem 4 (`omega_arbitrary_gen_compPolMix_eq_compareRequests`)**:
    Upgrades Sprint 32 Track 32I's fixed 30-step `Omega` check to **ALL `k : Nat` ARBITRARY
    GENERATIONS** (`u = 10 + 7 * k` commits, `k + 1` genuine `COMM`s, `2 * k + 2` `ANN`s)!
    Proves directly on live upstream `ReferenceExamples.omega` that for EVERY `k : Nat`:
    1. Exact `TraceAgree` (`compPolMixOracle = FrontCopyFanHistory.compareRequests` at EVERY
       single step across all `10 + 7 * k` commits AND `PolMixAncestryAgree` across ALL live
       fan pairs at EVERY sub-state of EVERY generation),
    2. Unbounded dynamic `stk` length **`k + 2 ≥ k`** under **FIXED `scopeHandle = 7`** on both
       live forks `22 + 12 * k` (`decodeStk = false :: true^k ++ [false]`) and `23 + 12 * k`
       (`decodeStk = true :: true^k ++ [false]`), with distinct handles `stkHandle_L ≠ stkHandle_R`,
    3. `O(log k)` handle width: BOTH `stkHandle_L` and `stkHandle_R` satisfy
       `< arena.nodes.length ≤ 2 + 4 * (10 + 7 * k)`,
    4. Live uniform compressed `candW2CompPolMix` measured replay with **`LogWidthRAM (c_w = 300)`**
       and **`NearLinearRAM (C = 22800, c = 1)`**! -/
theorem omega_arbitrary_gen_compPolMix_eq_compareRequests (k : Nat) :
    let u := 10 + 7 * k
    ∃ (fs : List Frame) (z : RefState),
      TraceAgree fs (refInit allLAPP ReferenceExamples.omega) z ∧
      Trace (RefFire compPolMixOracle) fs (refInit allLAPP ReferenceExamples.omega) z ∧
      Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit allLAPP ReferenceExamples.omega) z ∧
      PolMixAncestryInvariant z ∧
      fs.length = u ∧
      fs.countP (fun f => f.action.pairing == some false) = k + 1 ∧
      fs.countP (fun f => f.action.pairing == some true) = 2 * k + 2 ∧
      (let st := candW2CompRecords z
       let rL := st.2 (22 + 12 * k) .dupNeg
       let rR := st.2 (23 + 12 * k) .dupNeg
       (22 + 12 * k, .dupNeg) ∈ z.net.nodes ∧
       (23 + 12 * k, .dupNeg) ∈ z.net.nodes ∧
       rL.scopeHandle = 7 ∧ rR.scopeHandle = 7 ∧
       rL.slot = 1 ∧ rR.slot = 1 ∧
       rL.stkHandle ≠ rR.stkHandle ∧
       rL.stkHandle < st.1.nodes.length ∧
       rR.stkHandle < st.1.nodes.length ∧
       st.1.WellFormed ∧
       st.1.nodes.length ≤ 2 + 4 * u ∧
       decodeStk st.1 rL.stkHandle = omegaGenStk false k ∧
       decodeStk st.1 rR.stkHandle = omegaGenStk true k ∧
       k ≤ (decodeStk st.1 rL.stkHandle).length ∧
       k ≤ (decodeStk st.1 rR.stkHandle).length) ∧
      (let arena := (candW2CompRecords z).1
       ∃ (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
         Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
           (start (candW2CompPolMix arena) allLAPP ReferenceExamples.omega omega_closed) gz ∧
         (hcs.map HardwareCharge.base).filterMap Charge.commit = fs.map Frame.action ∧
         silentCount (hcs.map HardwareCharge.base) ≤ 8 * u ∧
         peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP ReferenceExamples.omega)) hcs ≤
           300 * (Nat.log2 (2 + (compileRoot allLAPP ReferenceExamples.omega).nodes.length + u) + 1) ∧
         HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP ReferenceExamples.omega))
           (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP ReferenceExamples.omega)) hcs ≤
           nearLinearBound 22800 1 (compileRoot allLAPP ReferenceExamples.omega).nodes.length u) := by
  have hInd : ∀ m : Nat, ∃ fs z,
      TraceAgree fs (refInit allLAPP ReferenceExamples.omega) z ∧
      fs.length = 10 + 7 * m ∧
      fs.countP (fun f => f.action.pairing == some false) = m + 1 ∧
      fs.countP (fun f => f.action.pairing == some true) = 2 * m + 2 ∧
      OmegaGenInv m z := by
    intro m; induction m with
    | zero => exact omega_base_gen0
    | succ m ih =>
      obtain ⟨fs, z, tr, hL, hC, hA, inv⟩ := ih
      obtain ⟨gs, z', tr7, hL7, hC7, hA7, inv'⟩ := omega_gen_step m inv
      refine ⟨fs ++ gs, z', tr.append tr7, by simp [hL, hL7]; omega,
        by rw [List.countP_append, hC, hC7],
        by rw [List.countP_append, hA, hA7]; omega, inv'⟩
  obtain ⟨fs, z, trAg, hL, hC, hA, inv⟩ := hInd k
  obtain ⟨hComp, hCmp, hInv, wfA, hArena, hcs, gz, hTrM, hCom, hUB, hPeak, hWork, _, _⟩ :=
    traceAgree_nearLinear_replay omega_closed trAg
  rw [hL] at hArena hUB hPeak hWork
  have hEq := candW2CompHistory_equiv_31G (refInitialNet z) z.past
  have eL := hEq.2.2.1 (22 + 12 * k) .dupNeg
  have eR := hEq.2.2.1 (23 + 12 * k) .dupNeg
  have hDecL : decodeStk (candW2CompRecords z).1 ((candW2CompRecords z).2 (22 + 12 * k) .dupNeg).stkHandle =
      omegaGenStk false k := eL.stkDecode.trans inv.forkL_rec.2.2
  have hDecR : decodeStk (candW2CompRecords z).1 ((candW2CompRecords z).2 (23 + 12 * k) .dupNeg).stkHandle =
      omegaGenStk true k := eR.stkDecode.trans inv.forkR_rec.2.2
  have hNeH : ((candW2CompRecords z).2 (22 + 12 * k) .dupNeg).stkHandle ≠
      ((candW2CompRecords z).2 (23 + 12 * k) .dupNeg).stkHandle := by
    intro h; have h1 := congrArg (decodeStk (candW2CompRecords z).1) h
    rw [hDecL, hDecR] at h1; simp [omegaGenStk] at h1
  have hMemL : (22 + 12 * k, Tag.dupNeg) ∈ z.net.nodes := by
    rw [inv.netEq]; exact List.mem_map.mpr ⟨(22, .dupNeg), by simp [omegaPhase0], rfl⟩
  have hMemR : (23 + 12 * k, Tag.dupNeg) ∈ z.net.nodes := by
    rw [inv.netEq]; exact List.mem_map.mpr ⟨(23, .dupNeg), by simp [omegaPhase0], rfl⟩
  exact ⟨fs, z, trAg, hComp, hCmp, hInv, hL, hC, hA,
    ⟨hMemL, hMemR, eL.scopeHandle.trans inv.forkL_rec.1, eR.scopeHandle.trans inv.forkR_rec.1,
     eL.slot.trans inv.forkL_rec.2.1, eR.slot.trans inv.forkR_rec.2.1,
     hNeH, eL.stkValid, eR.stkValid, wfA, hArena, hDecL, hDecR,
     by rw [hDecL, omegaGenStk_length]; omega, by rw [hDecR, omegaGenStk_length]; omega⟩,
    ⟨hcs, gz, hTrM, hCom, hUB, hPeak, hWork⟩⟩

/-- **Unified Flagship Synthesis (`compPolMix_universal_bisim_flagship`)**:
    Packages ALL Sprint 33 Track 33I parametric infinite `∀ n` / `∀ k` exact agreements
    (structural `PolMixAncestryInvariant`, rule-level preservation, `church22Spine`,
    `church23Spine`, growing-`COMM` `commIdChain`, and arbitrary-generation `Omega`)
    together with Track 32I's live `10/10 S8S10.Refinement`, `B2 (4,6,21)`,
    `B5-W2 LogWidthRAM (c_w = 300)`, and `NearLinearRAM (C = 22800, c = 1)`! -/
theorem compPolMix_universal_bisim_flagship :
    (∀ arena,
      Nonempty (S8S10.Refinement (arenaOracle arena) (candW2CompPolMix arena)
        readsDecorated bareReferenceObservation) ∧
      CostBound (arenaOracle arena) (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) ∧
      LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
      NearLinearRAM (arenaOracle arena) (candW2CompPolMix arena) candW2CompPolMixCostModel) ∧
    (∀ n : Nat,
      let t := church22Spine n; let u := 47 + 2 * n
      ∃ fs z, TraceAgree fs (refInit allLAPP t) z ∧ NoActivePair nativeSignature z.net ∧
        fs.length = u ∧ fs.countP (fun f => f.action.pairing == some false) = 2 ∧
        HasStkWitness 2 fs (refInit allLAPP t) ∧ ReadsRoot z.net (TwoCommReadbackExample.numeral 4) ∧
        (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u) ∧
    (∀ n : Nat,
      let t := church23Spine n; let u := 89 + 2 * n
      ∃ fs z, TraceAgree fs (refInit allLAPP t) z ∧ NoActivePair nativeSignature z.net ∧
        fs.length = u ∧ fs.countP (fun f => f.action.pairing == some false) = 6 ∧
        HasStkWitness 3 fs (refInit allLAPP t) ∧ ReadsRoot z.net (TwoCommReadbackExample.numeral 9) ∧
        (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u) ∧
    (∀ n : Nat, 2 ≤ n →
      let t := commIdChain n; let u := 47 * n + 2
      ∃ fs z, TraceAgree fs (refInit allLAPP t) z ∧ NoActivePair nativeSignature z.net ∧
        fs.length = u ∧ fs.countP (fun f => f.action.pairing == some false) = 2 * n ∧
        ReadsRoot z.net idTerm ∧ (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u) ∧
    (∀ k : Nat,
      let u := 10 + 7 * k
      ∃ fs z, TraceAgree fs (refInit allLAPP ReferenceExamples.omega) z ∧
        fs.length = u ∧ fs.countP (fun f => f.action.pairing == some false) = k + 1 ∧
        k ≤ (decodeStk (candW2CompRecords z).1 ((candW2CompRecords z).2 (22 + 12 * k) .dupNeg).stkHandle).length ∧
        (candW2CompRecords z).1.nodes.length ≤ 2 + 4 * u) := by
  refine ⟨fun arena => ?_, ?_, ?_, ?_, ?_⟩
  · have ⟨hCost, _, hLog, hNL⟩ := candW2CompPolMix_unconditional_b2_b5_refinement arena
    exact ⟨⟨candW2CompPolMix_full_refinement_10_of_10 arena⟩, hCost, hLog, hNL⟩
  · intro n
    obtain ⟨fs, z, tr, _, _, _, hStop, hL, hC, _, hWit, hRb, _, hA, _⟩ :=
      church22Spine_compPolMix_eq_compareRequests n
    exact ⟨fs, z, tr, hStop, hL, hC, hWit, hRb, hA⟩
  · intro n
    obtain ⟨fs, z, tr, _, _, _, hStop, hL, hC, _, hWit, hRb, _, hA, _⟩ :=
      church23Spine_compPolMix_eq_compareRequests n
    exact ⟨fs, z, tr, hStop, hL, hC, hWit, hRb, hA⟩
  · intro n hn
    obtain ⟨fs, z, tr, _, _, _, hStop, hL, hC, _, hRb, _, hA, _⟩ :=
      commIdChain_growing_comm_compPolMix_eq_compareRequests n hn
    exact ⟨fs, z, tr, hStop, hL, hC, hRb, hA⟩
  · intro k
    obtain ⟨fs, z, tr, _, _, _, hL, hC, _, hCoords, _⟩ :=
      omega_arbitrary_gen_compPolMix_eq_compareRequests k
    exact ⟨fs, z, tr, hL, hC, hCoords.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCoords.2.2.2.2.2.2.2.2.2.2.1⟩

end S8S10.CompPolMixBridge.UniversalBisim

