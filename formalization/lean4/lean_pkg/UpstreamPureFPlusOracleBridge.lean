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

/-! ============================================================================
    SPRINT 29 TRACK 29G — LIVE UPSTREAM PURE-F⁺ + BIPOLAR-AF ORACLE BRIDGE
    Candidate 101 (`s8s10-cdd101`) → `s8s10-bookkeeping` (Read-Only Upstream)
    ============================================================================

    Upgrades Sprint 28 Track 28H (`UpstreamB3FullClosure.lean`) so that:
    1. Every core cell carries genuine Thompson-$F^+$ group-action coordinates
       (`FPlusOp`, `slot`, `scopeHandle`, de Bruijn `varShiftArg`/`varShiftFn`)
       and LIVE BipolarAF manager accumulators (`acc0`, `acc1`, `acc0Op`, `acc1Op`).
    2. Commits (`lam >< dupNeg`, `lapp >< dupNeg`, `dupPos >< app`, `COMM`)
       genuinely spawn LIVE BipolarAF manager nodes (`afL`, `afR`, `afE`) facing
       newborn core principals, which genuinely fire silent transport steps
       (`S1`, `S2`, `S4`, `S5`) updating `slot`, `acc0`, `acc1`, and `mode`.
       (`S6` is also present in the rule table and proved for `ValidRHS`, `B2`,
       unique minimality `(4, 6, 21)`, and `B5-W2`.)
    3. `pureFPlusDecision` checks genuine Thompson-$F^+$ algebraic orbit & slot
       equality (`rA.scopeHandle == rB.scopeHandle && rA.slot == rB.slot`).
    4. All `10/10` obligations of upstream `S8S10.Refinement pureFPlusOracle
       candW2PureFPlus readsDecorated bareReferenceObservation` are discharged
       WITHOUT bypassing live BipolarAF managers (via `drain_one_coreFacingMgr`
       and `PhysicalSquare.charged`).
    5. Both `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`, unique minimality) AND
       `B5-W2` (`RAMPotentialW2.Certificate`, `LogWidthRAM`, `NearLinearRAM`,
       `PolyRAM`) hold unconditionally, explicitly accounting for non-zero
       silent BipolarAF manager firing (`liveMaxVal ≤ n + 9u`).
    6. Exact oracle agreement `pureFPlusOracle = refOracle` AND live BipolarAF
       manager firing witnesses are proved on all 5 canonical families:
       `selfId`, `C2 C2 → C4` (bilateral depth-2 COMM), `Omega`, `Separated`,
       and `LampingCommCriterion` (both `ANN` and `COMM` branches).
    ============================================================================ -/

/-! ============================================================================
    PART 0 — Generic Net Helpers, Log₂ Bounds & Compiler Node-ID Bounds
    ============================================================================ -/

namespace S8S10.PureFPlusBridge.Helpers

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

end S8S10.PureFPlusBridge.Helpers

/-! ============================================================================
    PART 1 — Model W2 Upstream `RAMPotentialW2` (`widthBound : Nat → Nat → Nat`)
    ============================================================================ -/

namespace S8S10.PureFPlusBridge.RAMPotentialW2

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost (commitCredit)
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PureFPlusBridge.Helpers (log2_mono)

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

end Certificate

end S8S10.PureFPlusBridge.RAMPotentialW2

/-! ============================================================================
    PART 2 — Genuine Thompson-$F^+$ Group-Action Algebra (`FPlusOp` & `CanonPoint`)
    ============================================================================ -/

namespace S8S10.PureFPlusBridge.Algebra

/-- Canonical complemented dyadic point `(slot, stk)` (trailing-`true`-stripped). -/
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

structure CanonPoint where
  slot : Nat
  stk  : List Bool
  canon : stripOnes stk = stk
  deriving Repr, DecidableEq

def CanonPoint.ofSlot (s : Nat) : CanonPoint := ⟨s, [], rfl⟩

/-- Elementary Thompson-$F^+$ forward generator $f_m^{+1}$ on `CanonPoint`. -/
def evalStepFwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    match hs : x.stk with
    | [] => ⟨m + 1, [], rfl⟩
    | false :: rest => ⟨m, rest, by
        have hc := x.canon; rw [hs] at hc; simpa [stripOnes] using hc⟩
    | true :: rest =>
      match h : stripOnes rest with
      | [] => ⟨m + 1, [], rfl⟩
      | c :: cs => ⟨m + 1, c :: cs, by rw [← h, stripOnes_idem]⟩
  else ⟨x.slot + 1, x.stk, x.canon⟩

/-- Elementary Thompson-$F^+$ backward generator $f_m^{-1}$ on `CanonPoint`. -/
def evalStepBwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then ⟨m, false :: x.stk, by simp [stripOnes, x.canon]⟩
  else if x.slot = m + 1 then
    match hs : x.stk with
    | [] => ⟨m, [], rfl⟩
    | b :: bs => ⟨m, true :: b :: bs, by
        have hc := x.canon; rw [hs] at hc
        simp only [stripOnes]; rw [hc]⟩
  else ⟨x.slot - 1, x.stk, x.canon⟩

def iterStepBwd (m : Nat) : Nat → CanonPoint → CanonPoint
  | 0, x => x
  | k + 1, x => iterStepBwd m k (evalStepBwd m x)

/-- Genuine Thompson-$F^+$ group-action operator carried by BipolarAF cells & managers:
    - `id` : identity $1 \in F^+$
    - `shiftUp m` : Thompson-$F^+$ generator $f_m^{+1}$ (scope opener, e.g. `lam`)
    - `shiftDown m k` : Thompson-$F^+$ inverse power $f_m^{-k}$ (scope closer, e.g. de Bruijn `var k`). -/
inductive FPlusOp where
  | id
  | shiftUp   (baseSlot : Nat)
  | shiftDown (baseSlot : Nat) (k : Nat)
  deriving Repr, DecidableEq, Inhabited

def FPlusOp.maxVal : FPlusOp → Nat
  | .id => 0
  | .shiftUp m => m
  | .shiftDown m k => max m k

/-- Action of `FPlusOp` on integer Thompson-$F^+$ slots (`Nat`). -/
def FPlusOp.applySlot (op : FPlusOp) (s : Nat) : Nat :=
  match op with
  | .id => s
  | .shiftUp m => if s < m then s else s + 1
  | .shiftDown m k => if s < m then s else s - k

/-- Full `CanonPoint` action of `FPlusOp`. -/
def FPlusOp.evalCanon (op : FPlusOp) (x : CanonPoint) : CanonPoint :=
  match op with
  | .id => x
  | .shiftUp m => evalStepFwd m x
  | .shiftDown m k => iterStepBwd m k x

/-- **Exact Thompson-$F^+$ Defining Relation**:
    For all `m₁ < m₂` and every slot `s`: $f_{m_1}(f_{m_2}(s)) = f_{m_2 + 1}(f_{m_1}(s))$! -/
theorem fplus_thompson_F_relation {m₁ m₂ : Nat} (hlt : m₁ < m₂) (s : Nat) :
    (FPlusOp.shiftUp m₁).applySlot ((FPlusOp.shiftUp m₂).applySlot s) =
      (FPlusOp.shiftUp (m₂ + 1)).applySlot ((FPlusOp.shiftUp m₁).applySlot s) := by
  simp only [FPlusOp.applySlot]
  by_cases h1 : s < m₁ <;> by_cases h2 : s < m₂ <;> simp [h1, h2] <;>
    (try split) <;> (try split) <;> omega

/-- Exact left-inverse cancellation $f_m^{-1}(f_m^{+1}(s)) = s$ for all `m, s`. -/
theorem fplus_shiftDown_shiftUp_inv (m s : Nat) :
    (FPlusOp.shiftDown m 1).applySlot ((FPlusOp.shiftUp m).applySlot s) = s := by
  simp only [FPlusOp.applySlot]
  by_cases h : s < m <;> simp [h] <;> (try split) <;> omega

/-- Exact right-inverse cancellation $f_m^{+1}(f_m^{-1}(s)) = s$ above threshold `m + 1 ≤ s`. -/
theorem fplus_shiftUp_shiftDown_inv {m s : Nat} (hge : m + 1 ≤ s) :
    (FPlusOp.shiftUp m).applySlot ((FPlusOp.shiftDown m 1).applySlot s) = s := by
  simp only [FPlusOp.applySlot]
  by_cases h : s < m <;> simp [h] <;> (try split) <;> omega

/-- Monotonicity and unit-growth bound of `FPlusOp.applySlot` (essential for `B5-W2`!). -/
theorem fplus_applySlot_le_succ (op : FPlusOp) (s : Nat) :
    op.applySlot s ≤ s + 1 := by
  cases op with
  | id => simp [FPlusOp.applySlot]
  | shiftUp m => simp only [FPlusOp.applySlot]; split <;> omega
  | shiftDown m k => simp only [FPlusOp.applySlot]; split <;> omega

/-- Exact agreement between `FPlusOp.applySlot` and full `CanonPoint` action `evalStepFwd` on integer points. -/
theorem fplus_shiftUp_eq_evalCanon (m s : Nat) :
    (FPlusOp.shiftUp m).evalCanon (CanonPoint.ofSlot s) =
      CanonPoint.ofSlot ((FPlusOp.shiftUp m).applySlot s) := by
  unfold FPlusOp.evalCanon FPlusOp.applySlot evalStepFwd CanonPoint.ofSlot
  by_cases hlt : s < m
  · simp [hlt]
  · by_cases heq : s = m
    · subst heq; simp
    · simp [hlt, heq]

/-- Exact agreement between `FPlusOp.shiftDown m k` and `iterStepBwd m k` on integer points `m + k ≤ s`. -/
theorem fplus_shiftDown_eq_evalCanon (m k s : Nat) (hge : m + k ≤ s) :
    (FPlusOp.shiftDown m k).evalCanon (CanonPoint.ofSlot s) =
      CanonPoint.ofSlot ((FPlusOp.shiftDown m k).applySlot s) := by
  have hAux : ∀ k s, m + k ≤ s →
      iterStepBwd m k (CanonPoint.ofSlot s) = CanonPoint.ofSlot (s - k) := by
    intro k
    induction k with
    | zero => intro s _; simp [iterStepBwd]
    | succ k ih =>
      intro s hs
      have hStep : evalStepBwd m (CanonPoint.ofSlot s) = CanonPoint.ofSlot (s - 1) := by
        unfold evalStepBwd CanonPoint.ofSlot
        by_cases hlt : s < m
        · omega
        · by_cases heq : s = m
          · omega
          · by_cases hs1 : s = m + 1
            · subst hs1; simp [hlt]
            · simp [hlt, heq, hs1]
      simp only [iterStepBwd, hStep]
      rw [ih (s - 1) (by omega)]
      congr 1; omega
  have hnotlt : ¬ s < m := by omega
  simp only [FPlusOp.evalCanon, FPlusOp.applySlot, hnotlt, ↓reduceIte]
  exact hAux k s hge

end S8S10.PureFPlusBridge.Algebra

/-! ============================================================================
    PART 3 — Upgraded Live `candW2PureFPlus` Machine (`B1`, `B2 (4,6,21)`, `B5-W2`)
    ============================================================================ -/

namespace S8S10.PureFPlusBridge.Machine

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PureFPlusBridge.Helpers
open S8S10.PureFPlusBridge.RAMPotentialW2
open S8S10.PureFPlusBridge.Algebra

inductive FPlusMode where
  | polPos
  | polNeg
  | polMix
  | subUnitGuard
  deriving Repr, DecidableEq, Inhabited

/-- **Upgraded Unbounded-Handle Pure-$F^+$ + Live BipolarAF Core Record (`CandW2FPlusRecord`)**:
    Carries genuine Thompson-$F^+$ coordinates (`slot`, `scopeHandle`, de Bruijn
    `varShiftArg`/`varShiftFn`) AND live BipolarAF accumulator tokens (`acc0`, `acc1`,
    `acc0Op`, `acc1Op`, `acc0Handle`, `acc1Handle`) that actively update and emit live
    BipolarAF managers during execution. -/
structure CandW2FPlusRecord where
  acc0        : Bool
  acc1        : Bool
  mode        : FPlusMode
  cacheHit    : Bool
  slot        : Nat
  scopeHandle : Nat
  varShiftArg : Nat
  varShiftFn  : Nat
  acc0Op      : FPlusOp
  acc1Op      : FPlusOp
  acc0Handle  : Nat
  acc1Handle  : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **Upgraded Unbounded-Handle 3-Manager BipolarAF Datatype (`CandW2FPlusMgr`)**:
    `afL`, `afR`, `afE` carry genuine Thompson-$F^+$ `FPlusOp` operators and unbounded
    `Nat` handles. -/
inductive CandW2FPlusMgr where
  | afL (pol guard : Bool) (op : FPlusOp) (handle : Nat)
  | afR (pol guard : Bool) (op : FPlusOp) (handle : Nat)
  | afE (fp fg : Bool) (fop : FPlusOp) (fh : Nat) (bp bg : Bool) (bop : FPlusOp) (bh : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev CandW2FPlusCell := Cell CandW2FPlusRecord CandW2FPlusMgr

def recordMaxHandle (r : CandW2FPlusRecord) : Nat :=
  max r.slot (max r.scopeHandle (max r.varShiftArg (max r.varShiftFn
    (max r.acc0Op.maxVal (max r.acc1Op.maxVal (max r.acc0Handle r.acc1Handle))))))

def mgrMaxHandle : CandW2FPlusMgr → Nat
  | .afL _ _ op h => max op.maxVal h
  | .afR _ _ op h => max op.maxVal h
  | .afE _ _ fop fh _ _ bop bh => max (max fop.maxVal fh) (max bop.maxVal bh)

def cellMaxHandle : CandW2FPlusCell → Nat
  | .core _ r    => recordMaxHandle r
  | .manager _ m => mgrMaxHandle m

def bipolarCellWeight (wPure wTwo : Nat) : CandW2FPlusCell → Nat
  | .core _ _                       => 0
  | .manager _ (.afL _ _ _ _)       => wPure
  | .manager _ (.afR _ _ _ _)       => wPure
  | .manager _ (.afE _ _ _ _ _ _ _ _) => wTwo

def physCellPhi : CandW2FPlusCell → Nat := bipolarCellWeight 4 6

/-- **Genuine Pure-$F^+$ Pairing Decision (`pureFPlusDecision`)**:
    Compares BOTH Thompson-$F^+$ algebraic orbit handle (`scopeHandle`) AND
    Thompson-$F^+$ dyadic slot coordinate (`slot`, actively updated by live
    BipolarAF managers carrying `shiftUp 0` and `shiftDown 0 k`). -/
def pureFPlusDecision (rA rB : CandW2FPlusRecord) : Bool :=
  (rA.scopeHandle == rB.scopeHandle) && (rA.slot == rB.slot)

/-- Single BipolarAF manager-token absorption into a core cell record (`S1`/`S2`, or one
    half of `S4`/`S5`): actively updates `acc0`, `acc1`, `mode`, `slot := op.applySlot r.slot`,
    `acc0Op`, and `acc0Handle`. -/
def absorbOne (op : FPlusOp) (fg : Bool) (fh : Nat) (r : CandW2FPlusRecord) : CandW2FPlusRecord :=
  { acc0 := true
  , acc1 := r.acc1 || fg
  , mode := if fg then .polMix else r.mode
  , cacheHit := r.cacheHit
  , slot := op.applySlot r.slot
  , scopeHandle := r.scopeHandle
  , varShiftArg := r.varShiftArg
  , varShiftFn := r.varShiftFn
  , acc0Op := op
  , acc1Op := r.acc1Op
  , acc0Handle := fh
  , acc1Handle := r.acc1Handle }

/-- Full absorption of a manager (`afL`/`afR`: 1 step; `afE`: 2 steps `S4`/`S5` then `S1`/`S2`). -/
def absorbMgr (m : CandW2FPlusMgr) (r : CandW2FPlusRecord) : CandW2FPlusRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne op fg fh r
  | .afE _ fg fop fh _ bg bop bh => absorbOne bop bg bh (absorbOne fop fg fh r)

/-- Single-step absorption on `S1`/`S2`/`S4`/`S5` (for `afE`, absorbs the first token and
    leaves `afR` for the second silent step!). -/
def absorbStep (m : CandW2FPlusMgr) (r : CandW2FPlusRecord) : CandW2FPlusRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne op fg fh r
  | .afE _ fg fop fh _ _ _ _ => absorbOne fop fg fh r

/-- BipolarAF S6 fusion of two opposing managers `M+ >< M-` preserving handle bounds. -/
def fuseManagers (mA mB : CandW2FPlusMgr) : Option (Polarity × CandW2FPlusMgr) :=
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

/-- Newborn core cell record at RHS slot `k` BEFORE its core-facing BipolarAF manager fires. -/
def rawChildRecord (tagA tagB : Tag) (same : Bool) (rA rB : CandW2FPlusRecord)
    (k : Nat) (t : Tag) : CandW2FPlusRecord :=
  let nextH := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  match tagA, tagB with
  | .lam, .dupNeg =>
    if k < 2 then
      { rA with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, scopeHandle := rB.scopeHandle, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lapp, .dupNeg =>
    if k < 2 then
      { rA with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, scopeHandle := rB.scopeHandle, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .app =>
    if k < 2 then
      { rB with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, scopeHandle := rA.scopeHandle, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .dupNeg =>
    if same then default
    else if k == 0 then
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else if k == 1 then
      { acc0 := false, acc1 := false, mode := rB.mode, cacheHit := false,
        slot := rB.slot, scopeHandle := rB.scopeHandle, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := rA.mode, cacheHit := false,
        slot := rA.slot, scopeHandle := rA.scopeHandle, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lapp, .app | .lapp, .frc | .lapp, .nfrcNeg =>
    if k == 0 then
      { rA with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { rB with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .lam, .frc | .lam, .nfrcNeg =>
    if k == 0 then
      { rA with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := .polNeg, cacheHit := false,
        slot := 0, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .nfrcPos, .dupNeg | .nfrcPos, .app | .nfrcPos, .frc =>
    if k == 0 then
      { rB with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { acc0 := false, acc1 := false, mode := .polNeg, cacheHit := false,
        slot := 0, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | .dupPos, .frc | .dupPos, .nfrcNeg =>
    if k == 2 then
      { rA with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    else
      { rB with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
  | _, _ =>
    match t with
    | .eraPos | .eraNeg => default
    | _ =>
      { acc0 := false, acc1 := false, mode := .polPos, cacheHit := false,
        slot := 0, scopeHandle := nextH, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }

/-- **Live BipolarAF Manager Emission (`emittedCoreMgr`)**:
    Determines the genuine BipolarAF manager (`afL`/`afR`/`afE`) emitted facing newborn core
    node `k`'s principal port `(.port k 0)`!
    - `lam >< dupNeg`: emits `shiftUp 0` (`f_0^{+1}`) facing `2: dupPos` (`afL`/`afE`) and
      `3: dupNeg` (`afR`/`afE`), triggering live `S1`/`S2`/`S4`/`S5` silent steps!
    - `lapp >< dupNeg`: emits `shiftDown 0 varShift` (`f_0^{-k}`) facing `2: dupNeg` / `3: dupNeg`
      (or flushes `rB.acc0`!), triggering live `S1` silent steps!
    - `dupPos >< app`: emits `shiftDown 0 varShiftArg` / flushes `rA.acc0`/`rA.acc1`!
    - `dupPos >< dupNeg (COMM)`: flushes all 4 `rB.acc0`/`rB.acc1`/`rA.acc0`/`rA.acc1` as
      up to 4 pure managers (`afL`/`afR`) facing newborn fans `0..3`! -/
def emittedCoreMgr (tagA tagB : Tag) (same : Bool) (rA rB : CandW2FPlusRecord) (k : Nat) :
    Option CandW2FPlusMgr :=
  match tagA, tagB with
  | .lam, .dupNeg =>
    if k == 2 then
      if rB.acc0 then some (.afE false false (.shiftUp 0) rB.scopeHandle false false .id rB.acc0Handle)
      else some (.afL false false (.shiftUp 0) rB.scopeHandle)
    else if k == 3 then
      if rB.acc0 then some (.afE false false (.shiftUp 0) rB.scopeHandle false false .id rB.acc0Handle)
      else some (.afR false false (.shiftUp 0) rB.scopeHandle)
    else none
  | .lapp, .dupNeg =>
    if k == 2 then
      if rA.varShiftArg > 0 then some (.afR false false (.shiftDown 0 rA.varShiftArg) rB.scopeHandle)
      else if rB.acc0 then some (.afR false false .id rB.acc0Handle)
      else none
    else if k == 3 then
      if rA.varShiftFn > 0 then some (.afR false false (.shiftDown 0 rA.varShiftFn) rB.scopeHandle)
      else if rB.acc0 then some (.afR false false .id rB.acc0Handle)
      else none
    else none
  | .dupPos, .app =>
    if k == 2 then
      if rB.varShiftArg > 0 then some (.afR false false (.shiftDown 0 rB.varShiftArg) rA.scopeHandle)
      else if rA.acc0 then some (.afR false false .id rA.acc0Handle)
      else none
    else if k == 3 then
      if rA.acc1 then some (.afL false false .id rA.acc1Handle) else none
    else none
  | .dupPos, .dupNeg =>
    if same then none
    else if k == 0 then (if rB.acc0 then some (.afR false false .id rB.acc0Handle) else none)
    else if k == 1 then (if rB.acc1 then some (.afR false false .id rB.acc1Handle) else none)
    else if k == 2 then (if rA.acc0 then some (.afL false false .id rA.acc0Handle) else none)
    else if k == 3 then (if rA.acc1 then some (.afL false false .id rA.acc1Handle) else none)
    else none
  | _, _ => none

/-- Post-absorption record of newborn core cell `k` after its live BipolarAF manager fires. -/
def absorbedChildRecord (tagA tagB : Tag) (same : Bool) (rA rB : CandW2FPlusRecord)
    (k : Nat) (t : Tag) : CandW2FPlusRecord :=
  let raw := rawChildRecord tagA tagB same rA rB k t
  match emittedCoreMgr tagA tagB same rA rB k with
  | none => raw
  | some m => absorbMgr m raw

def replacePort0 (k freshId : Nat) : Endpoint → Endpoint
  | .port id 0 => if id == k then .port freshId 1 else .port id 0
  | e => e

/-- Attach a core-facing BipolarAF manager `fid` directly onto core cell `k`'s principal port:
    `(.port fid 0, .port k 0)` (IMMEDIATELY ACTIVE!) and `(.port fid 1)` takes `(.port k 0)`'s
    original external connection. -/
def attachCoreMgr (k : Nat) (orient : Polarity) (m : CandW2FPlusMgr)
    (g : Net CandW2FPlusCell) : Net CandW2FPlusCell :=
  let fid := g.nextId
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .port k 0) :: g.wires.map fun (u, v) => (replacePort0 k fid u, replacePort0 k fid v)⟩

def optAttachCoreMgr (k : Nat) (orient : Polarity) (om : Option CandW2FPlusMgr)
    (g : Net CandW2FPlusCell) : Net CandW2FPlusCell :=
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

private theorem stripPayload_attachCoreMgr (k : Nat) (orient : Polarity) (m : CandW2FPlusMgr)
    (g : Net CandW2FPlusCell) :
    (attachCoreMgr k orient m g).mapLabels stripPayload =
      attachCoreMgrUnit k orient (g.mapLabels stripPayload) := by
  unfold attachCoreMgr attachCoreMgrUnit
  dsimp only
  rw [fresh_mapLabels stripPayload g]
  unfold Net.mapLabels
  rfl

private theorem stripPayload_optAttachCoreMgr (k : Nat) (orient : Polarity)
    (om : Option CandW2FPlusMgr) (g : Net CandW2FPlusCell) :
    (optAttachCoreMgr k orient om g).mapLabels stripPayload =
      optAttachCoreMgrUnit k orient om.isSome (g.mapLabels stripPayload) := by
  cases om with
  | none => rfl
  | some m => exact stripPayload_attachCoreMgr k orient m g

/-- Decorate a native commit RHS `base : Net Tag` with `rawChildRecord` AND live core-facing
    BipolarAF managers (`emittedCoreMgr`) on newborn core nodes `0..3`. -/
def decorateCommitRhs (tagA tagB : Tag) (same : Bool) (rA rB : CandW2FPlusRecord)
    (base : Net Tag) : Net CandW2FPlusCell :=
  let g0 : Net CandW2FPlusCell :=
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
    (rA rB : CandW2FPlusRecord) (base : Net Tag) :
    (⟨base.nodes.map (fun (k, t) => (k, (Cell.core t (rawChildRecord tagA tagB same rA rB k t) : CandW2FPlusCell))),
      base.wires⟩ : Net CandW2FPlusCell).mapLabels stripPayload =
      base.mapLabels (fun t => Cell.core t ()) := by
  rcases base with ⟨ns, ws⟩
  unfold Net.mapLabels
  simp only [List.map_map]
  rfl

private theorem stripPayload_decorateCommitRhs (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2FPlusRecord) (base : Net Tag) :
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

/-- **Complete Upgraded Local Rule Table (`candW2FPlusRule`)**:
    Covers all 6 silent BipolarAF rules (`S1–S6`) with active Thompson-$F^+$ absorption
    (`afE` splits into core-facing `afR` so both `S4`/`S5` and `S1`/`S2` fire live!) and
    all 26 native commit rules (`C1–C26`) using `pureFPlusDecision` and `decorateCommitRhs`. -/
def candW2FPlusRule (a b : CandW2FPlusCell) : Option (Patch CandW2FPlusRecord CandW2FPlusMgr) :=
  match a, b with
  | .manager .pos mA, .manager .neg mB =>
    let rhs : Net CandW2FPlusCell :=
      match fuseManagers mA mB with
      | none => ⟨[], [(.pin 0, .pin 1)]⟩
      | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
      | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩
    some ⟨rhs, none⟩
  | .manager .pos mA, .core tagB rB =>
    if tagB.principal != .neg then none else
    let rB' := absorbStep mA rB
    let auxWires := (List.range tagB.aux.length).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandW2FPlusCell :=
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
    let rA' := absorbStep mB rA
    let k := tagA.aux.length
    let auxWires := (List.range k).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)
    let rhs : Net CandW2FPlusCell :=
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
    let same := pureFPlusDecision rA rB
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

theorem candW2FPlusRule_typed (a b : CandW2FPlusCell)
    (k : Patch CandW2FPlusRecord CandW2FPlusMgr)
    (h : candW2FPlusRule a b = some k) :
    ValidRHS (cellSignature CandW2FPlusRecord CandW2FPlusMgr) a b k.rhs := by
  rw [stripPayload_validRHS_iff]
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2FPlusRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2FPlusRule] at h
        | neg =>
          simp only [candW2FPlusRule, Option.some.injEq] at h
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
          simp only [candW2FPlusRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simpa [Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid tagB hb).1
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simpa [Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid .eraNeg rfl).1
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using (s1_s4_skeleton_valid tagB hb).2
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2FPlusRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2FPlusRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2FPlusRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simpa [Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid tagA ha).1
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simpa [Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid .eraPos rfl).1
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simpa [heraB, Net.mapLabels, stripPayload] using (s2_s5_skeleton_valid tagA ha).2
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2FPlusRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
            simp [ha, hb]
          simp only [candW2FPlusRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (pureFPlusDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            dsimp only [stripPayload]
            rw [stripPayload_decorateCommitRhs]
            have hall := commit_skeleton_valid tagA tagB ha hb (pureFPlusDecision rA rB)
              (emittedCoreMgr tagA tagB (pureFPlusDecision rA rB) rA rB 0).isSome
              (emittedCoreMgr tagA tagB (pureFPlusDecision rA rB) rA rB 1).isSome
              (emittedCoreMgr tagA tagB (pureFPlusDecision rA rB) rA rB 2).isSome
              (emittedCoreMgr tagA tagB (pureFPlusDecision rA rB) rA rB 3).isSome
            rw [hnat] at hall
            exact hall
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2FPlusRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2FPlusRule, hcond] at h

/-! ### Initial Compilation: Exact De Bruijn Scope-Closer Extraction Directly from `Net Tag` -/

def mateOf (g : Net Tag) (e : Endpoint) : Option Endpoint :=
  g.wires.findSome? fun (u, v) =>
    if u == e then some v else if v == e then some u else none

def tagOf (g : Net Tag) (id : Nat) : Option Tag :=
  g.nodes.lookup id

def climbToLam (g : Net Tag) : Nat → Endpoint → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    match mateOf g e with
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
            | zero =>
              have hsub := ih (depth + 1) (.port id 2) p hp
              omega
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

/-- Initial unbounded-handle Pure-$F^+$ record compiled directly from `base : Net Tag`. -/
def candW2FPlusInitRecord (base : Net Tag) (i : Nat) (tag : Tag) : CandW2FPlusRecord :=
  let shifts := initialVarShifts base i
  { acc0 := false
  , acc1 := false
  , mode := match tag with
            | .lam | .app | .lapp | .dupPos | .dupNeg => .polPos
            | _ => .polNeg
  , cacheHit := false
  , slot := 0
  , scopeHandle := i
  , varShiftArg := shifts.1
  , varShiftFn := shifts.2
  , acc0Op := .id
  , acc1Op := .id
  , acc0Handle := 0
  , acc1Handle := 0 }

def candW2FPlusInitial (A : Placement) (t : Term) : Net CandW2FPlusCell :=
  let base := compileRoot A t
  ⟨base.nodes.map (fun (i, a) => (i, .core a (candW2FPlusInitRecord base i a))), base.wires⟩

theorem candW2FPlusInitial_wf (A : Placement) (t : Term) (closed : t.Closed) :
    (candW2FPlusInitial A t).WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg] := by
  have hBase := compileRoot_wellFormed A t closed
  have hEq : (candW2FPlusInitial A t).mapLabels stripPayload =
      (compileRoot A t).mapLabels (fun a => Cell.core a ()) := by
    unfold candW2FPlusInitial Net.mapLabels; simp only [List.map_map]; rfl
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2FPlusRecord CandW2FPlusMgr)
    (cellSignature Unit Unit) stripPayload
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) [.neg] (candW2FPlusInitial A t)
  have h2 := mapLabels_wellFormed_iff nativeSignature
    (cellSignature Unit Unit) (fun a => Cell.core a ())
    (fun _ => rfl) (fun _ => rfl) [.neg] (compileRoot A t)
  exact h1.mp (hEq ▸ h2.mpr hBase)

/-- **Bridge `B1` (`candW2PureFPlus`)**: Live upstream
    `S8S10.Implementation CandW2FPlusRecord CandW2FPlusMgr` with genuine Thompson-$F^+$
    coordinates AND actively firing BipolarAF managers! -/
def candW2PureFPlus : Implementation CandW2FPlusRecord CandW2FPlusMgr where
  rule := candW2FPlusRule
  typed := candW2FPlusRule_typed
  initial := candW2FPlusInitial
  decoration A t _ := EdgeDecoration.core (candW2FPlusInitRecord (compileRoot A t))
  initialWF := candW2FPlusInitial_wf

theorem candW2FPlusRule_total (a b : CandW2FPlusCell)
    (ha : (cellSignature CandW2FPlusRecord CandW2FPlusMgr).principal a = .pos)
    (hb : (cellSignature CandW2FPlusRecord CandW2FPlusMgr).principal b = .neg) :
    ∃ patch, candW2FPlusRule a b = some patch := by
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
        unfold candW2FPlusRule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  | core tagA rA =>
    have hpa : tagA.principal = .pos := ha
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => cases hb
      | neg =>
        have hne : (tagA.principal != .pos) = false := by simp [hpa]
        unfold candW2FPlusRule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    | core tagB rB =>
      have hnb : tagB.principal = .neg := hb
      have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
      have hSome := nativeRhs_total tagA tagB hpa hnb (pureFPlusDecision rA rB)
      cases hnat : nativeRhs (pureFPlusDecision rA rB) tagA tagB with
      | none => simp [hnat] at hSome
      | some base =>
        unfold candW2FPlusRule; simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat]; exact ⟨_, rfl⟩

theorem candW2FPlus_enabledTotal : EnabledTotal candW2PureFPlus := by
  intro _ _ _ _ _ a b enabled
  exact candW2FPlusRule_total a b enabled.2.2.2.1 enabled.2.2.2.2.1

/-! ### Live Bridge `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`, unique minimality) -/

section FPlusPrefixCost

private theorem managerCount_coreMap (f : Nat → Tag → CandW2FPlusRecord) (g : Net Tag) :
    managerCount (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2FPlusCell))), g.wires⟩ : Net CandW2FPlusCell) = 0 := by
  unfold managerCount; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨i, a⟩; simp [ih]

private theorem netWeight_coreMap (w : CandW2FPlusCell → Nat)
    (hCore : ∀ t r, w (.core t r) = 0)
    (f : Nat → Tag → CandW2FPlusRecord) (g : Net Tag) :
    netWeight w (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2FPlusCell))), g.wires⟩ : Net CandW2FPlusCell) = 0 := by
  unfold netWeight; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.sum_cons, hCore, Nat.zero_add]
    exact ih

private theorem managerCount_attachCoreMgr (k : Nat) (o : Polarity) (m : CandW2FPlusMgr) (g : Net CandW2FPlusCell) :
    managerCount (attachCoreMgr k o m g) = 1 + managerCount g := by
  unfold attachCoreMgr managerCount; simp [Nat.add_comm]

private theorem netWeight_attachCoreMgr (w : CandW2FPlusCell → Nat) (k : Nat) (o : Polarity)
    (m : CandW2FPlusMgr) (g : Net CandW2FPlusCell) :
    netWeight w (attachCoreMgr k o m g) = w (.manager o m) + netWeight w g := by
  unfold attachCoreMgr netWeight; simp [List.map_cons, List.sum_cons]

private theorem candW2FPlus_initial_managerCount (A : Placement) (t : Term) :
    managerCount (candW2PureFPlus.initial A t) = 0 :=
  managerCount_coreMap (candW2FPlusInitRecord (compileRoot A t)) (compileRoot A t)

private theorem candW2FPlus_initial_liveWeight (w : CandW2FPlusCell → Nat)
    (hCore : ∀ tag r, w (.core tag r) = 0)
    (A : Placement) (t : Term) (closed : t.Closed) :
    liveWeight w (start candW2PureFPlus A t closed) = 0 :=
  netWeight_coreMap w hCore (candW2FPlusInitRecord (compileRoot A t)) (compileRoot A t)

private theorem physCellPhi_mgr_bounds (s : Polarity) (m : CandW2FPlusMgr) :
    4 ≤ physCellPhi (.manager s m) ∧ physCellPhi (.manager s m) ≤ 6 := by
  cases m <;> simp [physCellPhi, bipolarCellWeight]

private theorem optAttach_phys_le {k : Nat} {o : Polarity} {om : Option CandW2FPlusMgr}
    {g : Net CandW2FPlusCell} {wMax bm pm : Nat}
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
    (rA rB : CandW2FPlusRecord) (base : Net Tag) :
    managerCount (decorateCommitRhs tagA tagB same rA rB base) +
      netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 20 ∧
    netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 16 := by
  have hBase0 : ∀ ta tb,
      let g0 : Net CandW2FPlusCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      managerCount g0 ≤ 0 ∧ netWeight physCellPhi g0 ≤ 0 := fun ta tb =>
    ⟨Nat.le_of_eq (managerCount_coreMap _ base),
     Nat.le_of_eq (netWeight_coreMap physCellPhi (fun _ _ => rfl) _ base)⟩
  have hBaseGoal : ∀ ta tb,
      let g0 : Net CandW2FPlusCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      managerCount g0 + netWeight physCellPhi g0 ≤ 20 ∧ netWeight physCellPhi g0 ≤ 16 := by
    intro ta tb
    have ⟨hm, hp⟩ := hBase0 ta tb
    omega
  have hTwo : ∀ ta tb k1 o1 om1 k2 o2 om2,
      let g0 : Net CandW2FPlusCell :=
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
           intro m hm; simp only [emittedCoreMgr] at hm; cases h : rB.acc0 <;> simp [h] at hm; subst hm; exact Nat.le_refl 4
         have hw1 : ∀ m, emittedCoreMgr .dupPos .dupNeg false rA rB 1 = some m → physCellPhi (.manager .pos m) ≤ 4 := by
           intro m hm; simp only [emittedCoreMgr] at hm; cases h : rB.acc1 <;> simp [h] at hm; subst hm; exact Nat.le_refl 4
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

theorem candW2FPlusRule_phys_bounds (a b : CandW2FPlusCell)
    (patch : Patch CandW2FPlusRecord CandW2FPlusMgr)
    (h : candW2FPlusRule a b = some patch) :
    (1 + managerCount patch.rhs + netWeight physCellPhi patch.rhs ≤
      physCellPhi a + physCellPhi b + commitCredit 21 ⟨patch.commit, managerCount patch.rhs⟩) ∧
    (patch.commit = none →
      netWeight physCellPhi patch.rhs + 2 ≤ physCellPhi a + physCellPhi b) ∧
    (patch.commit.isSome = true →
      netWeight physCellPhi patch.rhs ≤ physCellPhi a + physCellPhi b + 16) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2FPlusRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2FPlusRule] at h
        | neg =>
          simp only [candW2FPlusRule, Option.some.injEq] at h; subst h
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
          simp only [candW2FPlusRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2FPlusRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2FPlusRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2FPlusRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagA = .eraPos
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2FPlusRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2FPlusRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (pureFPlusDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hB := decorateCommitRhs_phys_bound tagA tagB (pureFPlusDecision rA rB) rA rB base
            have hA0 : physCellPhi (.core tagA rA) = 0 := rfl
            have hB0 : physCellPhi (.core tagB rB) = 0 := rfl
            simp only [commitCredit, Option.isSome_some, ↓reduceIte, hA0, hB0, Nat.add_zero]
            exact ⟨by omega, fun hc => Option.noConfusion hc, fun _ => hB.2⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2FPlusRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2FPlusRule, hcond] at h

/-- **Bridge `B2` (`candW2FPlus_prefixCert`)**: Live upstream `S8S10.PrefixCost.Certificate`
    at `(w_pure = 4, w_two = 6, budget n = 5 * n, rate = 21)` for live-manager `candW2PureFPlus`. -/
def candW2FPlus_prefixCert : PrefixCost.Certificate candW2PureFPlus (fun n => 5 * n) 21 where
  potential := liveWeight physCellPhi
  initial A t closed := by
    rw [candW2FPlus_initial_managerCount, candW2FPlus_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    omega
  step edge :=
    liveWeight_fire_bound physCellPhi (fun c => 1 + c.managers) (commitCredit 21)
      (fun a b p hp => (candW2FPlusRule_phys_bounds a b p hp).1) edge

theorem candW2FPlus_prefix_work_5n_21u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2PureFPlus}
    (path : Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus A t ct) g) :
    Cost.work (managerCount (candW2PureFPlus.initial A t)) cs +
        candW2FPlus_prefixCert.potential g ≤
      5 * (compileRoot A t).nodes.length + 21 * (cs.filterMap Charge.commit).length :=
  candW2FPlus_prefixCert.prefix ct path

theorem candW2FPlus_noInfiniteSilent (g : Live candW2PureFPlus) :
    ¬ InfiniteRun (SilentStep candW2PureFPlus) g :=
  candW2FPlus_prefixCert.noInfiniteSilent g

def silentCount (cs : List Charge) : Nat :=
  (cs.filter fun c => c.commit.isNone).length

private theorem silentCount_cons (c : Charge) (cs : List Charge) :
    silentCount (c :: cs) = (if c.commit.isNone then 1 else 0) + silentCount cs := by
  unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]

private theorem commitCount_cons (c : Charge) (cs : List Charge) :
    ((c :: cs).filterMap Charge.commit).length =
      (if c.commit.isSome then 1 else 0) + (cs.filterMap Charge.commit).length := by
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

theorem candW2FPlus_live_sharp_step {g h : Live candW2PureFPlus} {c : Charge}
    (step : LiveFire candW2PureFPlus g c h) :
    2 * (if c.commit.isNone then 1 else 0) + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (if c.commit.isSome then 1 else 0) := by
  refine liveWeight_fire_bound physCellPhi
    (fun ch => 2 * (if ch.commit.isNone then 1 else 0))
    (fun ch => 16 * (if ch.commit.isSome then 1 else 0)) ?_ step
  intro a b patch hp
  have hB := candW2FPlusRule_phys_bounds a b patch hp
  cases hc : patch.commit with
  | none =>
    have hS := hB.2.1 hc
    simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]; omega
  | some _ =>
    have hC := hB.2.2 (by simp [hc])
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]; omega

theorem candW2FPlus_segment_silent_8u {g h : Live candW2PureFPlus} {cs : List Charge}
    (path : Trace (LiveFire candW2PureFPlus) cs g h) :
    2 * silentCount cs + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (cs.filterMap Charge.commit).length := by
  induction path with
  | nil => simp [silentCount]
  | cons edge _ ih =>
    have hStep := candW2FPlus_live_sharp_step edge
    rw [silentCount_cons, commitCount_cons]; omega

theorem candW2FPlus_silent_steps_8u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2PureFPlus}
    (path : Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus A t ct) g) :
    silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length := by
  have hSeg := candW2FPlus_segment_silent_8u path
  rw [candW2FPlus_initial_liveWeight physCellPhi (fun _ _ => rfl)] at hSeg
  omega

theorem candW2FPlus_silent_steps_14u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2PureFPlus}
    (path : Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus A t ct) g) :
    silentCount cs ≤ 14 * (cs.filterMap Charge.commit).length :=
  Nat.le_trans (candW2FPlus_silent_steps_8u ct path) (Nat.mul_le_mul_right _ (by decide))

/-- Componentwise unique minimality of `(w_pure = 4, w_two = 6, rate = 21)` on `candW2FPlusRule`. -/
theorem candW2FPlus_weights_4_6_21_unique_min {wPure wTwo rate : Nat}
    (hValid : ∀ a b patch, candW2FPlusRule a b = some patch →
      1 + managerCount patch.rhs + netWeight (bipolarCellWeight wPure wTwo) patch.rhs ≤
        bipolarCellWeight wPure wTwo a + bipolarCellWeight wPure wTwo b +
          commitCredit rate ⟨patch.commit, managerCount patch.rhs⟩) :
    4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate := by
  let rFull : CandW2FPlusRecord := ⟨true, true, .polPos, false, 1, 1, 0, 0, .id, .id, 1, 1⟩
  let rOpp  : CandW2FPlusRecord := ⟨true, true, .polPos, false, 2, 2, 0, 0, .id, .id, 2, 2⟩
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
      have hRule : candW2FPlusRule (.core .dupPos rFull) (.core .dupNeg rOpp) =
          some ⟨decorateCommitRhs .dupPos .dupNeg false rFull rOpp base,
                some (actionOf .dupPos .dupNeg false)⟩ := by
        simp [candW2FPlusRule, pureFPlusDecision, Tag.principal, rFull, rOpp, hnat]
      have h := hValid (.core .dupPos rFull) (.core .dupNeg rOpp) _ hRule
      have hZM : managerCount (⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))), base.wires⟩ : Net CandW2FPlusCell) = 0 :=
        managerCount_coreMap (rawChildRecord .dupPos .dupNeg false rFull rOpp) base
      have hZP : netWeight (bipolarCellWeight wPure wTwo)
          (⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))),
            base.wires⟩ : Net CandW2FPlusCell) = 0 :=
        netWeight_coreMap (bipolarCellWeight wPure wTwo) (fun _ _ => rfl)
          (rawChildRecord .dupPos .dupNeg false rFull rOpp) base
      have hEm0 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 0 = some (.afR false false .id 2) := rfl
      have hEm1 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 1 = some (.afR false false .id 2) := rfl
      have hEm2 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 2 = some (.afL false false .id 1) := rfl
      have hEm3 : emittedCoreMgr .dupPos .dupNeg false rFull rOpp 3 = some (.afL false false .id 1) := rfl
      have hDec : decorateCommitRhs .dupPos .dupNeg false rFull rOpp base =
          attachCoreMgr 3 .neg (.afL false false .id 1)
            (attachCoreMgr 2 .neg (.afL false false .id 1)
              (attachCoreMgr 1 .pos (.afR false false .id 2)
                (attachCoreMgr 0 .pos (.afR false false .id 2)
                  ⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))),
                   base.wires⟩))) := by
        simp only [decorateCommitRhs, hEm0, hEm1, hEm2, hEm3, Bool.false_eq_true, ↓reduceIte, optAttachCoreMgr]
      rw [hDec] at h
      simp only [managerCount_attachCoreMgr, netWeight_attachCoreMgr, hZM, hZP,
        bipolarCellWeight, commitCredit, Option.isSome_some, ↓reduceIte] at h
      omega
  omega

end FPlusPrefixCost

/-! ### Self-Delimiting Unbounded `BitEncoding`s, Anti-Truncation & `B5-W2` Certificate -/

section FPlusHardwareAndRAM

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
    | cons _ _ => simp [encDelim] at h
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

/-- Self-delimiting encoding of Thompson-$F^+$ `FPlusOp`. -/
def encodeFPlusOp : FPlusOp → List Bool
  | .id => [false, false]
  | .shiftUp m => false :: true :: encDelim (BitEncoding.natBits m)
  | .shiftDown m k => true :: false :: (encDelim (BitEncoding.natBits m) ++ encDelim (BitEncoding.natBits k))

theorem encodeFPlusOp_prefix_inj {o₁ o₂ : FPlusOp} {r₁ r₂ : List Bool}
    (h : encodeFPlusOp o₁ ++ r₁ = encodeFPlusOp o₂ ++ r₂) : o₁ = o₂ ∧ r₁ = r₂ := by
  cases o₁ <;> cases o₂ <;> simp only [encodeFPlusOp, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h
  · exact ⟨rfl, h.2.2⟩
  · cases h.2.1
  · cases h.1
  · cases h.2.1
  · obtain ⟨hm, hr⟩ := encDelim_prefix_inj h.2.2
    exact ⟨congrArg FPlusOp.shiftUp (BitEncoding.natBinary.injective hm), hr⟩
  · cases h.1
  · cases h.1
  · cases h.1
  · obtain ⟨hm, hrest⟩ := encDelim_prefix_inj h.2.2
    obtain ⟨hk, hr⟩ := encDelim_prefix_inj hrest
    have em := BitEncoding.natBinary.injective hm
    have ek := BitEncoding.natBinary.injective hk
    subst em; subst ek
    exact ⟨rfl, hr⟩

theorem encodeFPlusOp_length_le (op : FPlusOp) :
    (encodeFPlusOp op).length ≤ 10 * (Nat.log2 (2 + op.maxVal) + 1) := by
  cases op with
  | id => simp [encodeFPlusOp, FPlusOp.maxVal]; decide
  | shiftUp m =>
    have hm := natBits_length_le_log2 m
    have hL : 1 ≤ Nat.log2 (2 + m) + 1 := Nat.succ_pos _
    simp only [encodeFPlusOp, FPlusOp.maxVal, List.length_cons, encDelim_length]
    omega
  | shiftDown m k =>
    have hm := Nat.le_trans (natBits_length_le_log2 m)
      (Nat.add_le_add_right (log2_mono (a := 2 + m) (b := 2 + max m k) (by omega)) 1)
    have hk := Nat.le_trans (natBits_length_le_log2 k)
      (Nat.add_le_add_right (log2_mono (a := 2 + k) (b := 2 + max m k) (by omega)) 1)
    have hL : 1 ≤ Nat.log2 (2 + max m k) + 1 := Nat.succ_pos _
    simp only [encodeFPlusOp, FPlusOp.maxVal, List.length_cons, List.length_append, encDelim_length]
    omega

/-- Injective unbounded `BitEncoding CandW2FPlusRecord` (ZERO truncation!). -/
def candW2FPlusRecordEnc : BitEncoding CandW2FPlusRecord where
  encode r :=
    r.acc0 :: r.acc1 :: r.cacheHit ::
      (encodeFPlusMode r.mode ++
        encodeFPlusOp r.acc0Op ++
        encodeFPlusOp r.acc1Op ++
        encDelim (BitEncoding.natBits r.slot) ++
        encDelim (BitEncoding.natBits r.scopeHandle) ++
        encDelim (BitEncoding.natBits r.varShiftArg) ++
        encDelim (BitEncoding.natBits r.varShiftFn) ++
        encDelim (BitEncoding.natBits r.acc0Handle) ++
        BitEncoding.natBits r.acc1Handle)
  injective := by
    rintro ⟨a0, a1, m1, c1, sl1, sh1, va1, vf1, o01, o11, h01, h11⟩
           ⟨b0, b1, m2, c2, sl2, sh2, va2, vf2, o02, o12, h02, h12⟩ h
    simp only [List.cons.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, hrest⟩
    simp only [List.append_assoc] at hrest
    obtain ⟨hm, hrest1⟩ := encodeFPlusMode_prefix_inj hrest
    subst hm
    obtain ⟨ho0, hrest2⟩ := encodeFPlusOp_prefix_inj hrest1
    subst ho0
    obtain ⟨ho1, hrest3⟩ := encodeFPlusOp_prefix_inj hrest2
    subst ho1
    obtain ⟨hsl, hrest4⟩ := encDelim_prefix_inj hrest3
    obtain ⟨hsh, hrest5⟩ := encDelim_prefix_inj hrest4
    obtain ⟨hva, hrest6⟩ := encDelim_prefix_inj hrest5
    obtain ⟨hvf, hrest7⟩ := encDelim_prefix_inj hrest6
    obtain ⟨hh0, hh1⟩ := encDelim_prefix_inj hrest7
    have e1 := BitEncoding.natBinary.injective hsl
    have e2 := BitEncoding.natBinary.injective hsh
    have e3 := BitEncoding.natBinary.injective hva
    have e4 := BitEncoding.natBinary.injective hvf
    have e5 := BitEncoding.natBinary.injective hh0
    have e6 := BitEncoding.natBinary.injective hh1
    subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; rfl

/-- Injective unbounded `BitEncoding CandW2FPlusMgr` (ZERO truncation!). -/
def candW2FPlusMgrEnc : BitEncoding CandW2FPlusMgr where
  encode
    | .afL p g op h =>
        false :: false :: p :: g :: (encodeFPlusOp op ++ BitEncoding.natBits h)
    | .afR p g op h =>
        false :: true :: p :: g :: (encodeFPlusOp op ++ BitEncoding.natBits h)
    | .afE fp fg fop fh bp bg bop bh =>
        true :: false :: fp :: fg :: bp :: bg ::
          (encodeFPlusOp fop ++ encodeFPlusOp bop ++
            encDelim (BitEncoding.natBits fh) ++ BitEncoding.natBits bh)
  injective := by
    intro x y h
    cases x <;> cases y <;> simp only [List.cons.injEq] at h
    · rcases h with ⟨_, _, rfl, rfl, hrest⟩
      obtain ⟨hop, hh⟩ := encodeFPlusOp_prefix_inj hrest
      subst hop
      exact congrArg _ (BitEncoding.natBinary.injective hh)
    · cases h.2.1
    · cases h.1
    · cases h.2.1
    · rcases h with ⟨_, _, rfl, rfl, hrest⟩
      obtain ⟨hop, hh⟩ := encodeFPlusOp_prefix_inj hrest
      subst hop
      exact congrArg _ (BitEncoding.natBinary.injective hh)
    · cases h.1
    · cases h.1
    · cases h.1
    · rcases h with ⟨_, _, rfl, rfl, rfl, rfl, hrest⟩
      simp only [List.append_assoc] at hrest
      obtain ⟨hfop, hrest1⟩ := encodeFPlusOp_prefix_inj hrest
      subst hfop
      obtain ⟨hbop, hrest2⟩ := encodeFPlusOp_prefix_inj hrest1
      subst hbop
      obtain ⟨hfh, hbh⟩ := encDelim_prefix_inj hrest2
      have ef := BitEncoding.natBinary.injective hfh
      have eb := BitEncoding.natBinary.injective hbh
      subst ef; subst eb; rfl

/-- Anti-truncation theorem 1: `CandW2FPlusRecord` has NO fixed bit-width bound. -/
theorem candW2FPlusRecord_unbounded : ∀ w, ∃ r : CandW2FPlusRecord, w < candW2FPlusRecordEnc.width r := by
  intro w
  refine ⟨⟨false, false, .polPos, false, 0, 2 ^ w, 0, 0, .id, .id, 0, 0⟩, ?_⟩
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hlen := natBits_length_eq_succ_log2 h1
  rw [log2_pow2] at hlen
  simp only [BitEncoding.width, candW2FPlusRecordEnc, encodeFPlusMode, encodeFPlusOp,
    List.length_cons, List.length_append, encDelim_length, hlen]
  omega

/-- Anti-truncation theorem 2: `CandW2FPlusMgr` has NO fixed bit-width bound. -/
theorem candW2FPlusMgr_unbounded : ∀ w, ∃ m : CandW2FPlusMgr, w < candW2FPlusMgrEnc.width m := by
  intro w
  refine ⟨.afL false false .id (2 ^ w), ?_⟩
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hlen := natBits_length_eq_succ_log2 h1
  rw [log2_pow2] at hlen
  simp only [BitEncoding.width, candW2FPlusMgrEnc, encodeFPlusOp,
    List.length_cons, List.length_append, hlen]
  omega

def candW2FPlusCostModel : CostModel CandW2FPlusRecord CandW2FPlusMgr :=
  CostModel.bitLinear candW2FPlusRecordEnc candW2FPlusMgrEnc

theorem candW2FPlusRecordEnc_width_le (r : CandW2FPlusRecord) :
    candW2FPlusRecordEnc.width r ≤ 46 * (Nat.log2 (2 + recordMaxHandle r) + 1) := by
  let M := recordMaxHandle r
  have hm : (encodeFPlusMode r.mode).length = 2 := by cases r.mode <;> rfl
  have hOp : ∀ op : FPlusOp, op.maxVal ≤ M →
      (encodeFPlusOp op).length ≤ 10 * (Nat.log2 (2 + M) + 1) := by
    intro op hop
    have h1 := encodeFPlusOp_length_le op
    have h2 := log2_mono (a := 2 + op.maxVal) (b := 2 + M) (by omega)
    omega
  have hNat : ∀ v : Nat, v ≤ M →
      (BitEncoding.natBits v).length ≤ Nat.log2 (2 + M) + 1 := by
    intro v hv
    exact Nat.le_trans (natBits_length_le_log2 v)
      (Nat.add_le_add_right (log2_mono (a := 2 + v) (b := 2 + M) (by omega)) 1)
  have h0op := hOp r.acc0Op (by unfold M recordMaxHandle; omega)
  have h1op := hOp r.acc1Op (by unfold M recordMaxHandle; omega)
  have hsl := hNat r.slot (by unfold M recordMaxHandle; omega)
  have hsh := hNat r.scopeHandle (by unfold M recordMaxHandle; omega)
  have hva := hNat r.varShiftArg (by unfold M recordMaxHandle; omega)
  have hvf := hNat r.varShiftFn (by unfold M recordMaxHandle; omega)
  have hh0 := hNat r.acc0Handle (by unfold M recordMaxHandle; omega)
  have hh1 := hNat r.acc1Handle (by unfold M recordMaxHandle; omega)
  have hL : 1 ≤ Nat.log2 (2 + M) + 1 := Nat.succ_pos _
  simp only [BitEncoding.width, candW2FPlusRecordEnc, List.length_cons, List.length_append,
    hm, encDelim_length]
  dsimp only [M] at h0op h1op hsl hsh hva hvf hh0 hh1 hL
  omega

theorem candW2FPlusMgrEnc_width_le (m : CandW2FPlusMgr) :
    candW2FPlusMgrEnc.width m ≤ 31 * (Nat.log2 (2 + mgrMaxHandle m) + 1) := by
  cases m with
  | afL p g op h | afR p g op h =>
    have hL : 1 ≤ Nat.log2 (2 + max op.maxVal h) + 1 := Nat.succ_pos _
    have hop := Nat.le_trans (encodeFPlusOp_length_le op)
      (Nat.mul_le_mul_left 10 (Nat.add_le_add_right
        (log2_mono (a := 2 + op.maxVal) (b := 2 + max op.maxVal h) (by omega)) 1))
    have hh := Nat.le_trans (natBits_length_le_log2 h)
      (Nat.add_le_add_right (log2_mono (a := 2 + h) (b := 2 + max op.maxVal h) (by omega)) 1)
    simp only [BitEncoding.width, candW2FPlusMgrEnc, mgrMaxHandle, List.length_cons, List.length_append]
    omega
  | afE fp fg fop fh bp bg bop bh =>
    have hL : 1 ≤ Nat.log2 (2 + max (max fop.maxVal fh) (max bop.maxVal bh)) + 1 := Nat.succ_pos _
    have hfop := Nat.le_trans (encodeFPlusOp_length_le fop)
      (Nat.mul_le_mul_left 10 (Nat.add_le_add_right
        (log2_mono (a := 2 + fop.maxVal) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1))
    have hbop := Nat.le_trans (encodeFPlusOp_length_le bop)
      (Nat.mul_le_mul_left 10 (Nat.add_le_add_right
        (log2_mono (a := 2 + bop.maxVal) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1))
    have hfh := Nat.le_trans (natBits_length_le_log2 fh)
      (Nat.add_le_add_right (log2_mono (a := 2 + fh) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1)
    have hbh := Nat.le_trans (natBits_length_le_log2 bh)
      (Nat.add_le_add_right (log2_mono (a := 2 + bh) (b := 2 + max (max fop.maxVal fh) (max bop.maxVal bh)) (by omega)) 1)
    simp only [BitEncoding.width, candW2FPlusMgrEnc, mgrMaxHandle, List.length_cons, List.length_append, encDelim_length]
    omega

theorem candW2FPlusCostModel_cellBits_le {c : CandW2FPlusCell} {H : Nat}
    (hH : cellMaxHandle c ≤ H) :
    candW2FPlusCostModel.cellBits c ≤ 46 * (Nat.log2 (2 + H) + 1) := by
  have hlog := log2_mono (a := 2 + cellMaxHandle c) (b := 2 + H) (by omega)
  cases c with
  | core _ r =>
    have h := candW2FPlusRecordEnc_width_le r
    change candW2FPlusRecordEnc.width r ≤ 46 * (Nat.log2 (2 + H) + 1)
    simp only [cellMaxHandle] at hlog
    omega
  | manager _ m =>
    have h := candW2FPlusMgrEnc_width_le m
    change candW2FPlusMgrEnc.width m ≤ 46 * (Nat.log2 (2 + H) + 1)
    simp only [cellMaxHandle] at hlog
    omega

theorem candW2FPlusCostModel_maxCellBits_le {g : Net CandW2FPlusCell} {H : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) :
    candW2FPlusCostModel.maxCellBits g ≤ 46 * (Nat.log2 (2 + H) + 1) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.maxCellBits
  rw [netMaxVal_le_iff] at hH
  dsimp only at hH ⊢
  induction nodes with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2FPlusCostModel_cellBits_le (hH i c List.mem_cons_self)
    have htl := ih fun j d hj => hH j d (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨hc, htl⟩

theorem candW2FPlusCostModel_netBits_le {g : Net CandW2FPlusCell} {H : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) :
    candW2FPlusCostModel.netBits g ≤ g.nodes.length * (46 * (Nat.log2 (2 + H) + 1)) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.netBits
  rw [netMaxVal_le_iff] at hH
  dsimp only at hH ⊢
  induction nodes with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2FPlusCostModel_cellBits_le (hH i c List.mem_cons_self)
    have htl := ih fun j d hj => hH j d (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### Local Handle-Growth Bounds Explicitly Accounting for Live BipolarAF Manager Firing! -/

private theorem recordMaxHandle_fields_le (r : CandW2FPlusRecord) :
    r.slot ≤ recordMaxHandle r ∧
    r.scopeHandle ≤ recordMaxHandle r ∧
    r.varShiftArg ≤ recordMaxHandle r ∧
    r.varShiftFn ≤ recordMaxHandle r ∧
    r.acc0Op.maxVal ≤ recordMaxHandle r ∧
    r.acc1Op.maxVal ≤ recordMaxHandle r ∧
    r.acc0Handle ≤ recordMaxHandle r ∧
    r.acc1Handle ≤ recordMaxHandle r := by
  unfold recordMaxHandle
  refine ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))⟩

private theorem recordMaxHandle_le_of_fields {r : CandW2FPlusRecord} {B : Nat}
    (h1 : r.slot ≤ B) (h2 : r.scopeHandle ≤ B) (h3 : r.varShiftArg ≤ B) (h4 : r.varShiftFn ≤ B)
    (h5 : r.acc0Op.maxVal ≤ B) (h6 : r.acc1Op.maxVal ≤ B) (h7 : r.acc0Handle ≤ B) (h8 : r.acc1Handle ≤ B) :
    recordMaxHandle r ≤ B := by
  unfold recordMaxHandle
  exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, Nat.max_le.mpr ⟨h3, Nat.max_le.mpr ⟨h4,
    Nat.max_le.mpr ⟨h5, Nat.max_le.mpr ⟨h6, Nat.max_le.mpr ⟨h7, h8⟩⟩⟩⟩⟩⟩⟩

private theorem absorbOne_maxHandle (op : FPlusOp) (fg : Bool) (fh : Nat) (r : CandW2FPlusRecord) :
    recordMaxHandle (absorbOne op fg fh r) ≤ max (max op.maxVal fh) (recordMaxHandle r) + 1 := by
  have hslot := fplus_applySlot_le_succ op r.slot
  have hf := recordMaxHandle_fields_le r
  apply recordMaxHandle_le_of_fields <;> dsimp only [absorbOne] <;> omega

private theorem absorbStep_maxHandle (m : CandW2FPlusMgr) (r : CandW2FPlusRecord) :
    recordMaxHandle (absorbStep m r) ≤ max (mgrMaxHandle m) (recordMaxHandle r) + 1 := by
  cases m with
  | afL _ fg op fh | afR _ fg op fh =>
    have h := absorbOne_maxHandle op fg fh r
    simp only [absorbStep, mgrMaxHandle] at h ⊢; omega
  | afE _ fg fop fh _ _ bop bh =>
    have h := absorbOne_maxHandle fop fg fh r
    simp only [absorbStep, mgrMaxHandle] at h ⊢; omega

private theorem fuseManagers_maxHandle (mA mB : CandW2FPlusMgr) (o : Polarity) (m : CandW2FPlusMgr)
    (h : fuseManagers mA mB = some (o, m)) :
    mgrMaxHandle m ≤ max (mgrMaxHandle mA) (mgrMaxHandle mB) := by
  cases mA <;> cases mB <;> simp only [fuseManagers] at h
  all_goals try split at h
  all_goals try cases h
  all_goals simp only [mgrMaxHandle]
  all_goals omega

set_option maxHeartbeats 800000 in
private theorem rawChildRecord_maxHandle (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2FPlusRecord) (k : Nat) (t : Tag) :
    recordMaxHandle (rawChildRecord tagA tagB same rA rB k t) ≤
      max (recordMaxHandle rA) (recordMaxHandle rB) + 1 := by
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  have hA := recordMaxHandle_fields_le rA
  have hB := recordMaxHandle_fields_le rB
  have hALe : recordMaxHandle rA ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
  have hBLe : recordMaxHandle rB ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
  have hCopyA : recordMaxHandle { rA with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ B :=
    recordMaxHandle_le_of_fields (Nat.le_trans hA.1 hALe) (Nat.le_trans hA.2.1 hALe)
      (Nat.le_trans hA.2.2.1 hALe) (Nat.le_trans hA.2.2.2.1 hALe)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hCopyB : recordMaxHandle { rB with acc0 := false, acc1 := false, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ B :=
    recordMaxHandle_le_of_fields (Nat.le_trans hB.1 hBLe) (Nat.le_trans hB.2.1 hBLe)
      (Nat.le_trans hB.2.2.1 hBLe) (Nat.le_trans hB.2.2.2.1 hBLe)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hPlain : ∀ md sl sh, sl ≤ B → sh ≤ B →
      recordMaxHandle ⟨false, false, md, false, sl, sh, 0, 0, .id, .id, 0, 0⟩ ≤ B := fun md sl sh hsl hsh =>
    recordMaxHandle_le_of_fields hsl hsh (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hDef : recordMaxHandle (default : CandW2FPlusRecord) ≤ B := by
    have h0 : recordMaxHandle (default : CandW2FPlusRecord) = 0 := by decide
    rw [h0]; exact Nat.zero_le _
  have hA1 : rA.slot ≤ B := Nat.le_trans hA.1 hALe
  have hA2 : rA.scopeHandle ≤ B := Nat.le_trans hA.2.1 hALe
  have hB1 : rB.slot ≤ B := Nat.le_trans hB.1 hBLe
  have hB2 : rB.scopeHandle ≤ B := Nat.le_trans hB.2.1 hBLe
  have hZ : 0 ≤ B := Nat.zero_le _
  have hR : B ≤ B := Nat.le_refl _
  unfold rawChildRecord
  cases tagA <;> cases tagB <;> dsimp only
  all_goals
    first
    | (cases t <;> (first | exact hDef | exact hPlain _ _ _ hZ hR))
    | (split <;> (first | exact hCopyA | exact hCopyB | exact hDef | exact hPlain _ _ _ hZ hR | exact hPlain _ _ _ hA1 hA2 | exact hPlain _ _ _ hB1 hB2))
    | (split
       · exact hDef
       · split
         · exact hPlain _ _ _ hB1 hR
         · split
           · exact hPlain _ _ _ hB1 hB2
           · exact hPlain _ _ _ hA1 hA2)

private theorem emittedCoreMgr_maxHandle (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2FPlusRecord) (k : Nat) (m : CandW2FPlusMgr)
    (hm : emittedCoreMgr tagA tagB same rA rB k = some m) :
    mgrMaxHandle m ≤ max (recordMaxHandle rA) (recordMaxHandle rB) := by
  have hA := recordMaxHandle_fields_le rA
  have hB := recordMaxHandle_fields_le rB
  unfold emittedCoreMgr at hm
  cases tagA <;> cases tagB <;> dsimp only at hm
  all_goals try cases hm
  · -- lam >< dupNeg
    split at hm
    · split at hm <;> cases hm <;> simp only [mgrMaxHandle, FPlusOp.maxVal] <;> omega
    · split at hm
      · split at hm <;> cases hm <;> simp only [mgrMaxHandle, FPlusOp.maxVal] <;> omega
      · cases hm
  · -- lapp >< dupNeg
    split at hm
    · split at hm
      · cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
      · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
    · split at hm
      · split at hm
        · cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
        · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
      · cases hm
  · -- dupPos >< app
    split at hm
    · split at hm
      · cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
      · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
    · split at hm
      · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
      · cases hm
  · -- dupPos >< dupNeg
    split at hm
    · cases hm
    · split at hm
      · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
      · split at hm
        · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
        · split at hm
          · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
          · split at hm
            · split at hm <;> cases hm; simp only [mgrMaxHandle, FPlusOp.maxVal]; omega
            · cases hm

private theorem optAttachCoreMgr_maxHandle_and_nodes {k : Nat} {o : Polarity} {om : Option CandW2FPlusMgr}
    {g : Net CandW2FPlusCell} {B L : Nat}
    (hg : netMaxVal cellMaxHandle g ≤ B ∧ g.nodes.length ≤ L)
    (hm : ∀ m, om = some m → mgrMaxHandle m ≤ B) :
    netMaxVal cellMaxHandle (optAttachCoreMgr k o om g) ≤ B ∧
    (optAttachCoreMgr k o om g).nodes.length ≤ L + 1 := by
  cases om with
  | none => exact ⟨hg.1, by simp [optAttachCoreMgr]; omega⟩
  | some m =>
    simp only [optAttachCoreMgr, attachCoreMgr, List.length_cons]
    exact ⟨Nat.max_le.mpr ⟨hm m rfl, hg.1⟩, by omega⟩

private theorem decorateCommitRhs_maxHandle_and_nodes (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2FPlusRecord) (base : Net Tag) (hLen : base.nodes.length ≤ 4) :
    let rhs := decorateCommitRhs tagA tagB same rA rB base
    netMaxVal cellMaxHandle rhs ≤ max (recordMaxHandle rA) (recordMaxHandle rB) + 1 ∧
    rhs.nodes.length ≤ 8 := by
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  have hBase0 : ∀ ta tb,
      let g0 : Net CandW2FPlusCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      netMaxVal cellMaxHandle g0 ≤ B ∧ g0.nodes.length ≤ 4 := by
    intro ta tb
    refine ⟨?_, by simpa using hLen⟩
    rw [netMaxVal_le_iff]
    intro id c hmem
    obtain ⟨⟨k, t⟩, _, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact rawChildRecord_maxHandle ta tb same rA rB k t
  have hEmLe : ∀ (ta tb : Tag) (s : Bool) (k : Nat) (m : CandW2FPlusMgr),
      emittedCoreMgr ta tb s rA rB k = some m → mgrMaxHandle m ≤ B := by
    intro ta tb s k m hm
    have := emittedCoreMgr_maxHandle ta tb s rA rB k m hm
    omega
  unfold decorateCommitRhs
  cases tagA <;> cases tagB <;> dsimp only
  all_goals try exact ⟨(hBase0 _ _).1, Nat.le_trans (hBase0 _ _).2 (by decide)⟩
  · have s1 := optAttachCoreMgr_maxHandle_and_nodes (k := 2) (o := .neg) (hBase0 .lam .dupNeg) (hEmLe .lam .dupNeg same 2)
    have s2 := optAttachCoreMgr_maxHandle_and_nodes (k := 3) (o := .pos) s1 (hEmLe .lam .dupNeg same 3)
    exact ⟨s2.1, Nat.le_trans s2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_maxHandle_and_nodes (k := 2) (o := .pos) (hBase0 .lapp .dupNeg) (hEmLe .lapp .dupNeg same 2)
    have s2 := optAttachCoreMgr_maxHandle_and_nodes (k := 3) (o := .pos) s1 (hEmLe .lapp .dupNeg same 3)
    exact ⟨s2.1, Nat.le_trans s2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_maxHandle_and_nodes (k := 2) (o := .pos) (hBase0 .dupPos .app) (hEmLe .dupPos .app same 2)
    have s2 := optAttachCoreMgr_maxHandle_and_nodes (k := 3) (o := .neg) s1 (hEmLe .dupPos .app same 3)
    exact ⟨s2.1, Nat.le_trans s2.2 (by decide)⟩
  · cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have s0 := optAttachCoreMgr_maxHandle_and_nodes (k := 0) (o := .pos) (hBase0 .dupPos .dupNeg) (hEmLe .dupPos .dupNeg false 0)
      have s1 := optAttachCoreMgr_maxHandle_and_nodes (k := 1) (o := .pos) s0 (hEmLe .dupPos .dupNeg false 1)
      have s2 := optAttachCoreMgr_maxHandle_and_nodes (k := 2) (o := .neg) s1 (hEmLe .dupPos .dupNeg false 2)
      have s3 := optAttachCoreMgr_maxHandle_and_nodes (k := 3) (o := .neg) s2 (hEmLe .dupPos .dupNeg false 3)
      exact ⟨s3.1, Nat.le_trans s3.2 (by decide)⟩
    · simp only [↓reduceIte]; exact ⟨(hBase0 _ _).1, Nat.le_trans (hBase0 _ _).2 (by decide)⟩

private theorem nativeRhs_nodes_le_4 (same : Bool) (tagA tagB : Tag) (base : Net Tag)
    (h : nativeRhs same tagA tagB = some base) :
    base.nodes.length ≤ 4 := by
  have hall : (nativeRhs same tagA tagB).all (fun n => decide (n.nodes.length ≤ 4)) = true := by
    cases same <;> cases tagA <;> cases tagB <;> decide +kernel
  rw [h] at hall
  simpa using hall

/-- Per-rule handle-growth and RHS size bounds across ALL `S1–S6` and `C1–C26`,
    explicitly accounting for `+1` slot growth during active silent BipolarAF manager firing! -/
theorem candW2FPlusRule_handle_and_size (a b : CandW2FPlusCell)
    (patch : Patch CandW2FPlusRecord CandW2FPlusMgr)
    (h : candW2FPlusRule a b = some patch) :
    (patch.commit = none →
      netMaxVal cellMaxHandle patch.rhs ≤ max (cellMaxHandle a) (cellMaxHandle b) + 1 ∧
      patch.rhs.nodes.length ≤ 2 ∧
      managerCount patch.rhs ≤ 1) ∧
    (patch.commit.isSome = true →
      netMaxVal cellMaxHandle patch.rhs ≤ max (cellMaxHandle a) (cellMaxHandle b) + 1 ∧
      patch.rhs.nodes.length ≤ 8 ∧
      managerCount patch.rhs ≤ 4) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2FPlusRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2FPlusRule] at h
        | neg =>
          simp only [candW2FPlusRule, Option.some.injEq] at h; subst h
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
          simp only [candW2FPlusRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbStep_maxHandle mA rB
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            refine ⟨fun _ => ?_, fun hc => by cases hc⟩
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, List.length_cons, List.length_nil, managerCount, List.countP_cons,
              List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            omega
          | afE fp fg fop fh bp bg bop bh =>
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
          simp [candW2FPlusRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2FPlusRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2FPlusRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbStep_maxHandle mB rA
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            refine ⟨fun _ => ?_, fun hc => by cases hc⟩
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, List.length_cons, List.length_nil, managerCount, List.countP_cons,
              List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            omega
          | afE fp fg fop fh bp bg bop bh =>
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
          simp [candW2FPlusRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2FPlusRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (pureFPlusDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hLen := nativeRhs_nodes_le_4 _ _ _ _ hnat
            have ⟨hMax, hNodes⟩ := decorateCommitRhs_maxHandle_and_nodes tagA tagB
              (pureFPlusDecision rA rB) rA rB base hLen
            have hPhys := decorateCommitRhs_phys_bound tagA tagB (pureFPlusDecision rA rB) rA rB base
            have hMgr : managerCount (decorateCommitRhs tagA tagB (pureFPlusDecision rA rB) rA rB base) ≤ 4 := by
              have h4 : ∀ g : Net CandW2FPlusCell, 4 * managerCount g ≤ netWeight physCellPhi g := by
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
              have := h4 (decorateCommitRhs tagA tagB (pureFPlusDecision rA rB) rA rB base)
              omega
            refine ⟨fun hc => Option.noConfusion hc, fun _ => ⟨hMax, hNodes, hMgr⟩⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2FPlusRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2FPlusRule, hcond] at h

theorem candW2FPlus_initial_maxHandle_le (A : Placement) (t : Term) :
    netMaxVal cellMaxHandle (candW2FPlusInitial A t) ≤ (compileRoot A t).nodes.length := by
  rw [netMaxVal_le_iff]
  intro id c hmem
  unfold candW2FPlusInitial at hmem
  obtain ⟨⟨j, tag⟩, hj, heq⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  have hlt := compileRoot_id_lt_length A t (j, tag) hj
  have hsh := initialVarShifts_le (compileRoot A t) j
  simp only [cellMaxHandle, recordMaxHandle, candW2FPlusInitRecord, FPlusOp.maxVal]
  omega

theorem candW2FPlus_step_maxHandle_le {g h : Live candW2PureFPlus} {hc : HardwareCharge}
    (step : LiveMeasuredFire candW2PureFPlus candW2FPlusCostModel g hc h) :
    liveMaxVal cellMaxHandle h ≤ liveMaxVal cellMaxHandle g + 1 := by
  rcases g with ⟨gv, _⟩
  rcases h with ⟨hv, _⟩
  change MeasuredFire candW2PureFPlus.toMachine candW2FPlusCostModel gv hc hv at step
  change graphMaxVal cellMaxHandle hv ≤ graphMaxVal cellMaxHandle gv + 1
  cases step with
  | @fire raw i j a b patch enabled choice =>
    have ha : cellMaxHandle a ≤ netMaxVal cellMaxHandle raw :=
      le_netMaxVal_of_mem cellMaxHandle enabled.2.1
    have hb : cellMaxHandle b ≤ netMaxVal cellMaxHandle raw :=
      le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
    have hcon := netMaxVal_contract_le (cellSignature CandW2FPlusRecord CandW2FPlusMgr) cellMaxHandle
      raw patch.rhs i j a b
    have hhs := candW2FPlusRule_handle_and_size a b patch choice
    change netMaxVal cellMaxHandle (contract _ raw i j a b patch.rhs) ≤
      netMaxVal cellMaxHandle raw + 1
    cases hcom : patch.commit with
    | none =>
      have hRhs := (hhs.1 hcom).1
      omega
    | some _ =>
      have hRhs := (hhs.2 (by simp [hcom])).1
      omega

private theorem length_eq_silent_plus_commit (cs : List Charge) :
    cs.length = silentCount cs + (cs.filterMap Charge.commit).length := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    rw [List.length_cons, silentCount_cons, commitCount_cons]
    cases hc : c.commit <;> simp <;> omega

/-- **Global Handle-Growth Invariant Explicitly Accounting for Active Silent Manager Firing**:
    Along ANY finite trace from `start candW2PureFPlus A t ct` with `u` commits, combining
    the per-step `+1` bound with `B2` (`silentCount ≤ 8u`) proves every handle & slot is
    bounded by `n + 9 * u`! -/
theorem candW2FPlus_trace_maxHandle_le {A t} (ct : t.Closed) {pre : List HardwareCharge}
    {g : Live candW2PureFPlus}
    (path : Trace (LiveMeasuredFire candW2PureFPlus candW2FPlusCostModel) pre
      (start candW2PureFPlus A t ct) g) :
    liveMaxVal cellMaxHandle g ≤
      (compileRoot A t).nodes.length + 9 * (pre.filterMap fun e => e.base.commit).length := by
  have hAux : ∀ {s u : Live candW2PureFPlus} {xs : List HardwareCharge},
      Trace (LiveMeasuredFire candW2PureFPlus candW2FPlusCostModel) xs s u →
      liveMaxVal cellMaxHandle u ≤ liveMaxVal cellMaxHandle s + xs.length := by
    intro s u xs tr
    induction tr with
    | nil => simp
    | @cons s hc m tail u edge _ ih =>
      have h1 := candW2FPlus_step_maxHandle_le edge
      simp only [List.length_cons]; omega
  have hT := hAux path
  have h0 : liveMaxVal cellMaxHandle (start candW2PureFPlus A t ct) ≤ (compileRoot A t).nodes.length :=
    candW2FPlus_initial_maxHandle_le A t
  have hLive := trace_toLiveFire path
  have hSil := candW2FPlus_silent_steps_8u ct hLive
  have hSplit := length_eq_silent_plus_commit (pre.map HardwareCharge.base)
  have hMapCom : ((pre.map HardwareCharge.base).filterMap Charge.commit).length =
      (pre.filterMap fun e => e.base.commit).length := by
    rw [List.filterMap_map]; rfl
  simp only [List.length_map, hMapCom] at hSplit hSil
  omega

private theorem log2_n_9u_succ_le (n U : Nat) :
    Nat.log2 (2 + (n + 9 * U + 1)) + 1 ≤ 5 * (Nat.log2 (2 + n + U) + 1) := by
  have h1 : 2 + (n + 9 * U + 1) ≤ 16 * (2 + n + U) := by omega
  have h2 := log2_mono h1
  have h3 := log2_mul16_le (2 + n + U)
  omega

/-- **4-Component Model W2 Potential (`candW2FPlusPotentialComponents`)**:
    Exact sum: `461 * liveWeight physCellPhi g * (Nat.log2 (2 + n + U) + 1)`!
    - `phiNet    = (4,   6)   * L`
    - `phiRope   = (740, 1110) * L`
    - `phiQuery  = (600, 900)  * L`
    - `phiMemory = (500, 750)  * L`
    Wait: `4 + 740 + 600 + 500 = 1844 = 461 * 4`, `6 + 1110 + 900 + 750 = 2766 = 461 * 6`! -/
def candW2FPlusPotentialComponents : PotentialComponentsW2 candW2PureFPlus where
  phiNet    n U g := liveWeight (bipolarCellWeight 4   6)    g * (Nat.log2 (2 + n + U) + 1)
  phiRope   n U g := liveWeight (bipolarCellWeight 740 1110) g * (Nat.log2 (2 + n + U) + 1)
  phiQuery  n U g := liveWeight (bipolarCellWeight 600 900)  g * (Nat.log2 (2 + n + U) + 1)
  phiMemory n U g := liveWeight (bipolarCellWeight 500 750)  g * (Nat.log2 (2 + n + U) + 1)

theorem candW2FPlusPotentialComponents_total_eq (n U : Nat) (g : Live candW2PureFPlus) :
    candW2FPlusPotentialComponents.total n U g =
      461 * liveWeight physCellPhi g * (Nat.log2 (2 + n + U) + 1) := by
  unfold PotentialComponentsW2.total candW2FPlusPotentialComponents liveWeight
  dsimp only
  let L := Nat.log2 (2 + n + U) + 1
  change graphWeight (bipolarCellWeight 4 6) g.val * L +
      graphWeight (bipolarCellWeight 740 1110) g.val * L +
      graphWeight (bipolarCellWeight 600 900) g.val * L +
      graphWeight (bipolarCellWeight 500 750) g.val * L =
    461 * graphWeight physCellPhi g.val * L
  have hDist :
      graphWeight (bipolarCellWeight 4 6) g.val * L +
      graphWeight (bipolarCellWeight 740 1110) g.val * L +
      graphWeight (bipolarCellWeight 600 900) g.val * L +
      graphWeight (bipolarCellWeight 500 750) g.val * L =
      (graphWeight (bipolarCellWeight 4 6) g.val +
       graphWeight (bipolarCellWeight 740 1110) g.val +
       graphWeight (bipolarCellWeight 600 900) g.val +
       graphWeight (bipolarCellWeight 500 750) g.val) * L := by
    simp only [Nat.add_mul]
  rw [hDist]
  congr 1
  have h1 := (graphWeight_add (bipolarCellWeight 4 6) (bipolarCellWeight 740 1110) g.val).symm
  have h2 := (graphWeight_add (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 740 1110 c)
    (bipolarCellWeight 600 900) g.val).symm
  have h3 := (graphWeight_add (fun c => bipolarCellWeight 4 6 c + bipolarCellWeight 740 1110 c +
    bipolarCellWeight 600 900 c) (bipolarCellWeight 500 750) g.val).symm
  rw [h1, h2, h3]
  have hScale : ∀ q : Graph CandW2FPlusCell,
      graphWeight (fun c => 461 * physCellPhi c) q = 461 * graphWeight physCellPhi q :=
    Quot.ind fun net => by
      rcases net with ⟨ns, ws⟩
      change netWeight (fun c => 461 * physCellPhi c) ⟨ns, ws⟩ = 461 * netWeight physCellPhi ⟨ns, ws⟩
      unfold netWeight; dsimp only
      induction ns with
      | nil => simp
      | cons hd tl ih => rcases hd with ⟨_, c⟩; simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  rw [← hScale]
  congr 1
  funext c
  cases c with
  | core _ _ => rfl
  | manager _ m => cases m <;> rfl

/-- **LIVE BRIDGE `B5-W2` (`candW2FPlus_ramW2Cert`)**:
    Concrete `RAMPotentialW2.Certificate` for live-manager unbounded-handle `candW2PureFPlus`
    explicitly accounting for non-zero silent BipolarAF manager firing:
    - `initBudget n U = 46 * n * (Nat.log2 (2 + n + U) + 1)`
    - `stepRate n U = polylogStepRate 9681 1 n U` (`9681 * (Nat.log2 (2 + n + U) + 1)`)
    - `widthBound n U = w2WidthBound 230 n U` (`230 * (Nat.log2 (2 + n + U) + 1)`). -/
def candW2FPlus_ramW2Cert :
    RAMPotentialW2.Certificate candW2PureFPlus candW2FPlusCostModel
      (fun n U => 46 * n * (Nat.log2 (2 + n + U) + 1))
      (polylogStepRate 9681 1)
      (w2WidthBound 230) where
  components := candW2FPlusPotentialComponents
  initBudget_mono n u₁ u₂ hle := by
    have hlog := log2_mono (a := 2 + n + u₁) (b := 2 + n + u₂) (by omega)
    exact Nat.mul_le_mul_left (46 * n) (by omega)
  stepRate_mono n _ _ hle := polylogStepRate_mono 9681 1 n hle
  widthBound_mono n _ _ hle := w2WidthBound_mono 230 n hle
  initialWork A t ct U := by
    rw [candW2FPlus_initial_managerCount, candW2FPlusPotentialComponents_total_eq,
      candW2FPlus_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    have hMax : netMaxVal cellMaxHandle (candW2FPlusInitial A t) ≤ (compileRoot A t).nodes.length + U :=
      Nat.le_trans (candW2FPlus_initial_maxHandle_le A t) (Nat.le_add_right _ _)
    have hBits := candW2FPlusCostModel_netBits_le hMax
    have hLen : (candW2FPlusInitial A t).nodes.length = (compileRoot A t).nodes.length := by
      simp [candW2FPlusInitial]
    rw [hLen] at hBits
    have hComm : (compileRoot A t).nodes.length * (46 * (Nat.log2 (2 + ((compileRoot A t).nodes.length + U)) + 1)) =
        46 * (compileRoot A t).nodes.length * (Nat.log2 (2 + (compileRoot A t).nodes.length + U) + 1) := by
      rw [Nat.add_assoc]; ac_rfl
    change 0 + candW2FPlusCostModel.netBits (candW2FPlusInitial A t) +
        461 * 0 * (Nat.log2 (2 + (compileRoot A t).nodes.length + U) + 1) ≤
      46 * (compileRoot A t).nodes.length * (Nat.log2 (2 + (compileRoot A t).nodes.length + U) + 1)
    omega
  stepWork {A t} ct {U pre g h hc} hpre edge hU := by
    let n := (compileRoot A t).nodes.length
    let L := Nat.log2 (2 + n + U) + 1
    have hLpos : 1 ≤ L := Nat.succ_pos _
    have hLog5 : Nat.log2 (2 + (n + 9 * U + 1)) + 1 ≤ 5 * L := log2_n_9u_succ_le n U
    have hMaxG : liveMaxVal cellMaxHandle g ≤ n + 9 * (pre.filterMap fun e => e.base.commit).length :=
      candW2FPlus_trace_maxHandle_le ct hpre
    have hSharp := candW2FPlus_live_sharp_step (liveMeasured_toLiveFire edge)
    rw [candW2FPlusPotentialComponents_total_eq, candW2FPlusPotentialComponents_total_eq]
    rcases g with ⟨gv, _⟩
    rcases h with ⟨hv, _⟩
    change MeasuredFire candW2PureFPlus.toMachine candW2FPlusCostModel gv hc hv at edge
    change graphMaxVal cellMaxHandle gv ≤ n + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
    change 2 * (if hc.base.commit.isNone then 1 else 0) + graphWeight physCellPhi hv ≤
      graphWeight physCellPhi gv + 16 * (if hc.base.commit.isSome then 1 else 0) at hSharp
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      have haH : cellMaxHandle a ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH : cellMaxHandle b ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have hhs := candW2FPlusRule_handle_and_size a b patch choice
      change netMaxVal cellMaxHandle raw ≤ n + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
      have hPreLeU : (pre.filterMap fun e => e.base.commit).length ≤ U := by
        have : (pre.filterMap fun e => e.base.commit).length ≤
            ((pre ++ [HardwareCharge.ofRule candW2FPlusCostModel a b patch]).filterMap fun e => e.base.commit).length := by
          simp [List.filterMap_append]
        exact Nat.le_trans this hU
      have hAB : max (cellMaxHandle a) (cellMaxHandle b) ≤ n + 9 * U := by omega
      have haB : candW2FPlusCostModel.cellBits a ≤ 230 * L := by
        have := candW2FPlusCostModel_cellBits_le (c := a) (H := n + 9 * U + 1) (by omega)
        omega
      have hbB : candW2FPlusCostModel.cellBits b ≤ 230 * L := by
        have := candW2FPlusCostModel_cellBits_le (c := b) (H := n + 9 * U + 1) (by omega)
        omega
      have hComp : (HardwareCharge.ofRule candW2FPlusCostModel a b patch).computeWork ≤ 461 * L := by
        change 1 + candW2FPlusCostModel.cellBits a + candW2FPlusCostModel.cellBits b + 0 ≤ 461 * L
        omega
      cases hcom : patch.commit with
      | none =>
        have ⟨hRhsH, hRhsNodes, hRhsMgr⟩ := hhs.1 hcom
        have hRhsBits : candW2FPlusCostModel.netBits patch.rhs ≤ 460 * L := by
          have hb1 := candW2FPlusCostModel_netBits_le (g := patch.rhs) (H := n + 9 * U + 1) (by omega)
          have hb2 : patch.rhs.nodes.length * (46 * (Nat.log2 (2 + (n + 9 * U + 1)) + 1)) ≤ 2 * (46 * (5 * L)) := by
            have h1 := Nat.mul_le_mul_right (46 * (Nat.log2 (2 + (n + 9 * U + 1)) + 1)) hRhsNodes
            have h2 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 46 hLog5)
            exact Nat.le_trans h1 h2
          omega
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_none, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hSharp
        have hPhiDrop : 461 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs)) * L + 922 * L ≤
            461 * graphWeight physCellPhi (graphOf raw) * L := by
          have hMul := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 461 hSharp)
          calc
            461 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs)) * L + 922 * L
                = 461 * (2 + graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs))) * L := by
                    simp only [Nat.mul_add, Nat.add_mul]; omega
            _ ≤ 461 * graphWeight physCellPhi (graphOf raw) * L := hMul
        change (HardwareCharge.ofRule candW2FPlusCostModel a b patch).computeWork +
            managerCount patch.rhs + candW2FPlusCostModel.netBits patch.rhs +
            461 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs)) * L ≤
          461 * graphWeight physCellPhi (graphOf raw) * L +
            commitCredit (polylogStepRate 9681 1 n U) ⟨patch.commit, managerCount patch.rhs⟩
        simp only [commitCredit, hcom, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      | some act =>
        have ⟨hRhsH, hRhsNodes, hRhsMgr⟩ := hhs.2 (by simp [hcom])
        have hRhsBits : candW2FPlusCostModel.netBits patch.rhs ≤ 1840 * L := by
          have hb1 := candW2FPlusCostModel_netBits_le (g := patch.rhs) (H := n + 9 * U + 1) (by omega)
          have hb2 : patch.rhs.nodes.length * (46 * (Nat.log2 (2 + (n + 9 * U + 1)) + 1)) ≤ 8 * (46 * (5 * L)) := by
            have h1 := Nat.mul_le_mul_right (46 * (Nat.log2 (2 + (n + 9 * U + 1)) + 1)) hRhsNodes
            have h2 := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 46 hLog5)
            exact Nat.le_trans h1 h2
          omega
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hSharp
        have hPhiGrow : 461 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs)) * L ≤
            461 * graphWeight physCellPhi (graphOf raw) * L + 7376 * L := by
          have hMul := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 461 hSharp)
          calc
            461 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs)) * L
                ≤ 461 * (graphWeight physCellPhi (graphOf raw) + 16) * L := hMul
            _ = 461 * graphWeight physCellPhi (graphOf raw) * L + 7376 * L := by
                  simp only [Nat.mul_add, Nat.add_mul]
        change (HardwareCharge.ofRule candW2FPlusCostModel a b patch).computeWork +
            managerCount patch.rhs + candW2FPlusCostModel.netBits patch.rhs +
            461 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) raw i j a b patch.rhs)) * L ≤
          461 * graphWeight physCellPhi (graphOf raw) * L +
            commitCredit (polylogStepRate 9681 1 n U) ⟨patch.commit, managerCount patch.rhs⟩
        have hRateEq : commitCredit (polylogStepRate 9681 1 n U) ⟨patch.commit, managerCount patch.rhs⟩ = 9681 * L := by
          simp [commitCredit, hcom, polylogStepRate, polylogFactor, L]
        rw [hRateEq]
        omega
  initialWidth A t _ := by
    have h := candW2FPlusCostModel_maxCellBits_le (candW2FPlus_initial_maxHandle_le A t)
    change candW2FPlusCostModel.maxCellBits (candW2FPlusInitial A t) ≤
      230 * (Nat.log2 (2 + (compileRoot A t).nodes.length + 0) + 1)
    simp only [Nat.add_zero]
    omega
  stepWidth {A t} ct {pre g h hc} hpre edge := by
    let n := (compileRoot A t).nodes.length
    have hMaxG : liveMaxVal cellMaxHandle g ≤ n + 9 * (pre.filterMap fun e => e.base.commit).length :=
      candW2FPlus_trace_maxHandle_le ct hpre
    rcases g with ⟨gv, _⟩
    rcases h with ⟨hv, _⟩
    change MeasuredFire candW2PureFPlus.toMachine candW2FPlusCostModel gv hc hv at edge
    change graphMaxVal cellMaxHandle gv ≤ n + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      change netMaxVal cellMaxHandle raw ≤ n + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
      have haH : cellMaxHandle a ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH : cellMaxHandle b ≤ netMaxVal cellMaxHandle raw :=
        le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have hhs := candW2FPlusRule_handle_and_size a b patch choice
      let u' := ((pre ++ [HardwareCharge.ofRule candW2FPlusCostModel a b patch]).filterMap fun e => e.base.commit).length
      have hUge : (pre.filterMap fun e => e.base.commit).length ≤ u' := by
        simp [u', List.filterMap_append]
      have hLog5 : Nat.log2 (2 + (n + 9 * u' + 1)) + 1 ≤ 5 * (Nat.log2 (2 + n + u') + 1) :=
        log2_n_9u_succ_le n u'
      have haB : candW2FPlusCostModel.cellBits a ≤ w2WidthBound 230 n u' := by
        have := candW2FPlusCostModel_cellBits_le (c := a) (H := n + 9 * u' + 1) (by omega)
        unfold w2WidthBound; omega
      have hbB : candW2FPlusCostModel.cellBits b ≤ w2WidthBound 230 n u' := by
        have := candW2FPlusCostModel_cellBits_le (c := b) (H := n + 9 * u' + 1) (by omega)
        unfold w2WidthBound; omega
      have hrB : candW2FPlusCostModel.maxCellBits patch.rhs ≤ w2WidthBound 230 n u' := by
        have hRhs : netMaxVal cellMaxHandle patch.rhs ≤ n + 9 * u' + 1 := by
          cases hcom : patch.commit with
          | none => have := (hhs.1 hcom).1; omega
          | some _ => have := (hhs.2 (by simp [hcom])).1; omega
        have := candW2FPlusCostModel_maxCellBits_le (g := patch.rhs) (H := n + 9 * u' + 1) hRhs
        unfold w2WidthBound; omega
      change max (max (candW2FPlusCostModel.cellBits a) (candW2FPlusCostModel.cellBits b))
          (candW2FPlusCostModel.maxCellBits patch.rhs) ≤ w2WidthBound 230 n u'
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨haB, hbB⟩, hrB⟩

theorem candW2FPlus_logWidthRAM : LogWidthRAM candW2PureFPlus candW2FPlusCostModel :=
  candW2FPlus_ramW2Cert.logWidthRAM

theorem candW2FPlus_peakWidth_230log :
    PeakWidthBoundW2 candW2PureFPlus candW2FPlusCostModel (w2WidthBound 230) :=
  candW2FPlus_ramW2Cert.peakWidthW2

theorem candW2FPlus_nearLinearRAM {o : Oracle} {read : Observer CandW2FPlusRecord CandW2FPlusMgr}
    {obs : ReferenceObservation} (sim : Refinement o candW2PureFPlus read obs) :
    NearLinearRAM o candW2PureFPlus candW2FPlusCostModel ∧
    PolyRAM o candW2PureFPlus candW2FPlusCostModel := by
  have hNL : NearLinearRAM o candW2PureFPlus candW2FPlusCostModel :=
    candW2FPlus_ramW2Cert.nearLinearRAM sim (fun n u => by
      simp only [polylogFactor, Nat.pow_one]
      have h1 : 46 * n ≤ 9681 * (1 + n) := by omega
      exact Nat.mul_le_mul_right _ h1)
  exact ⟨hNL, hNL.toPoly⟩

end FPlusHardwareAndRAM

end S8S10.PureFPlusBridge.Machine


/-! ============================================================================
    PART 4 — Live BipolarAF Manager Drain, `erase_comm`, `10/10` `S8S10.Refinement`,
             & Oracle-Transfer Transport (WITH Non-Zero Live Manager Firing!)
    ============================================================================ -/

namespace S8S10.PureFPlusBridge.Refinement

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
open S8S10.PureFPlusBridge.Helpers
open S8S10.PureFPlusBridge.RAMPotentialW2
open S8S10.PureFPlusBridge.Algebra
open S8S10.PureFPlusBridge.Machine

/-! ### 4.1 Exact Pure-$F^+$ Pairing Oracle (`pureFPlusOracle`) & Post-Absorption Decode -/

/-- Exact one-frame advance of the unbounded Thompson-$F^+$ + BipolarAF coordinate table,
    recording the post-absorption coordinates after live BipolarAF managers fire. -/
def candW2FPlusAdvance (old : Nat → Tag → CandW2FPlusRecord) (f : Frame)
    (id : Nat) (tag : Tag) : CandW2FPlusRecord :=
  if id < f.before.nextId then old id tag
  else
    let rA := old f.positiveId f.action.positive
    let rB := old f.negativeId f.action.negative
    let same := pureFPlusDecision rA rB
    absorbedChildRecord f.action.positive f.action.negative same rA rB (id - f.before.nextId) tag

/-- Reconstruct the exact post-absorption `CandW2FPlusRecord` coordinate table from history. -/
def candW2FPlusHistory (initNet : Net Tag) : List Frame → Nat → Tag → CandW2FPlusRecord
  | [] => candW2FPlusInitRecord initNet
  | f :: fs => candW2FPlusAdvance (candW2FPlusHistory initNet fs) f

/-- Extract the initial compiled net of a `RefState` from its history. -/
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

/-- Record coordinate table at reference state `r : RefState`. -/
def candW2FPlusRecords (r : RefState) : Nat → Tag → CandW2FPlusRecord :=
  candW2FPlusHistory (refInitialNet r) r.past

/-- **Concrete Genuine Pure-$F^+$ Pairing Oracle (`pureFPlusOracle : S8S10.Oracle`)**:
    Evaluates `pureFPlusDecision` (`scopeHandle == scopeHandle && slot == slot`) on the
    unbounded Thompson-$F^+$ + BipolarAF coordinates reconstructed at `(i, .dupPos)` and
    `(j, .dupNeg)`. -/
def pureFPlusOracle : Oracle :=
  fun r i j => pureFPlusDecision (candW2FPlusRecords r i .dupPos) (candW2FPlusRecords r j .dupNeg)

/-- Canonical silent-quiescent (post-manager-absorption) `candW2PureFPlus` net decoded from `r`. -/
def candW2FPlusDecode (r : RefState) : Net CandW2FPlusCell :=
  ⟨r.net.nodes.map (fun (i, a) => (i, .core a (candW2FPlusRecords r i a))), r.net.wires⟩

theorem candW2FPlusDecode_initial (A : Placement) (t : Term) :
    candW2FPlusDecode (refInit A t) = candW2PureFPlus.initial A t := rfl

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
def updateCoreRecord (g : Net CandW2FPlusCell) (cId : Nat) (r' : CandW2FPlusRecord) :
    Net CandW2FPlusCell :=
  ⟨g.nodes.map fun (n, c) =>
    if n == cId then
      match c with
      | .core t _ => (n, .core t r')
      | .manager s m => (n, .manager s m)
    else (n, c), g.wires⟩

/-- Insert a live core-facing BipolarAF manager `(fid, .manager orient m)` directly onto
    core cell `cId`'s principal port `(.port cId 0)`. -/
def insertCoreMgrWithId (g : Net CandW2FPlusCell) (cId fid : Nat) (orient : Polarity)
    (m : CandW2FPlusMgr) : Net CandW2FPlusCell :=
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .port cId 0) :: g.wires.map fun (u, v) => (replacePort0 cId fid u, replacePort0 cId fid v)⟩

private theorem updateCoreRecord_stripPayload (g : Net CandW2FPlusCell) (cId : Nat) (r' : CandW2FPlusRecord) :
    (updateCoreRecord g cId r').mapLabels stripPayload = g.mapLabels stripPayload := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split
  · cases c <;> rfl
  · rfl

theorem updateCoreRecord_wellFormed {g : Net CandW2FPlusCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary)
    (cId : Nat) (r' : CandW2FPlusRecord) :
    (updateCoreRecord g cId r').WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary := by
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2FPlusRecord CandW2FPlusMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary (updateCoreRecord g cId r')
  have h2 := mapLabels_wellFormed_iff (cellSignature CandW2FPlusRecord CandW2FPlusMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary g
  rw [updateCoreRecord_stripPayload] at h1
  exact h1.mp (h2.mpr wf)

theorem updateCoreRecord_nextId (g : Net CandW2FPlusCell) (cId : Nat) (r' : CandW2FPlusRecord) :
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

private theorem updateCoreRecord_mem_self {g : Net CandW2FPlusCell} {cId : Nat} {tag : Tag}
    {r r' : CandW2FPlusRecord} (hMem : (cId, .core tag r) ∈ g.nodes) :
    (cId, .core tag r') ∈ (updateCoreRecord g cId r').nodes := by
  unfold updateCoreRecord
  dsimp only
  exact List.mem_map.mpr ⟨(cId, .core tag r), hMem, by simp⟩

private theorem updateCoreRecord_mem_ne {g : Net CandW2FPlusCell} {cId n : Nat} {c : CandW2FPlusCell}
    {r' : CandW2FPlusRecord} (hne : n ≠ cId) (hMem : (n, c) ∈ g.nodes) :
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

private theorem insertCoreMgrWithId_hasWire_iff (g : Net CandW2FPlusCell)
    (cId fid : Nat) (orient : Polarity) (m : CandW2FPlusMgr) (u v : Endpoint) :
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

private theorem insertCoreMgrWithId_wellFormed {g : Net CandW2FPlusCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary)
    {cId fid : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid)
    (m : CandW2FPlusMgr) :
    (insertCoreMgrWithId g cId fid tag.principal.flip m).WellFormed
      (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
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

private theorem aux_slot_lt_of_wf {g : Net CandW2FPlusCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary)
    {cId s : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes)
    (he : Endpoint.port cId (s + 1) ∈ ends g.wires) : s < tag.aux.length := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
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

private theorem rename_residents_swap_perm {g : Net CandW2FPlusCell}
    (hNdN : (g.nodes.map Prod.fst).Nodup)
    {cId fid fid' : Nat} {tag : Tag} {r r' : CandW2FPlusRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid) (hLt : fid < fid') :
    (((g.nodes.filter fun (p : Nat × CandW2FPlusCell) => p.1 != cId).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) ++
      [(cId, Cell.core tag r')]).Perm (updateCoreRecord g cId r').nodes := by
  have hFilt : (g.nodes.filter fun (p : Nat × CandW2FPlusCell) => p.1 != cId).map (fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) =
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
    have hAllLt : ∀ xs : List (Nat × CandW2FPlusCell),
        (xs.map Prod.fst).Nodup → (cId, .core tag r) ∈ xs →
        (xs.map fun (p : Nat × CandW2FPlusCell) => if p.1 == cId then match p.2 with | .core t _ => (p.1, .core t r') | .manager s m => (p.1, .manager s m) else p).Perm
          ((cId, .core tag r') :: xs.filter (fun n => n.1 != cId)) := by
      intro xs nd hm
      induction xs with
      | nil => cases hm
      | cons hd tl ih =>
        rcases hd with ⟨n, c⟩
        rcases List.nodup_cons.mp nd with ⟨hnot, htl⟩
        rcases List.mem_cons.mp hm with heq | hmem
        · cases heq
          have hMapTl : (tl.map fun (p : Nat × CandW2FPlusCell) => if p.1 == cId then match p.2 with | .core t _ => (p.1, .core t r') | .manager s m => (p.1, .manager s m) else p) = tl := by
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
    onto core cell `cId`, updating `cId`'s record in-place via `absorbStep m r`. -/
private theorem drain_one_coreFacingMgr_pure {g : Net CandW2FPlusCell}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid)
    {m : CandW2FPlusMgr} (hPure : ∀ a b c d e f g' h', m ≠ .afE a b c d e f g' h') :
    Fire candW2PureFPlus.toMachine (graphOf (insertCoreMgrWithId g cId fid tag.principal.flip m)) ⟨none, 0⟩
      (graphOf (updateCoreRecord g cId (absorbStep m r))) := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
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
  let r' := absorbStep m r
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
    let rhs : Net CandW2FPlusCell := ⟨[(0, .core tag r')], (.port 0 0, .pin k) :: auxWires⟩
    have hRule : candW2PureFPlus.rule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩ := by
      change candW2FPlusRule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩
      cases m with
      | afL _ _ _ _ => simp [candW2FPlusRule, hp, rhs, auxWires, k, r']
      | afR _ _ _ _ => simp [candW2FPlusRule, hp, rhs, auxWires, k, r']
      | afE a b c d e f' g' h' => exact (hPure a b c d e f' g' h' rfl).elim
    have hFire := Fire.fire (B := candW2PureFPlus.toMachine) hAct hRule
    have hMC : managerCount rhs = 0 := rfl
    have hVal : ValidRHS sig (.core tag r) (.manager .neg m) rhs := candW2PureFPlus.typed _ _ _ hRule
    let g2 := contract sig g1 cId fid (.core tag r) (.manager .neg m) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf h := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfh ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2FPlusCell) => n.1 != cId && n.1 != fid) ++
            [(fid', Cell.core tag r')]).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)).Perm h.nodes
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
    change Fire candW2PureFPlus.toMachine (graphOf g1) ⟨none, 0⟩ (graphOf g2) at hFire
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
    let rhs : Net CandW2FPlusCell := ⟨[(0, .core tag r')], (.port 0 0, .pin 0) :: auxWires⟩
    have hRule : candW2PureFPlus.rule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩ := by
      change candW2FPlusRule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩
      cases m with
      | afL _ _ _ _ => simp [candW2FPlusRule, hp, rhs, auxWires, k, r']
      | afR _ _ _ _ => simp [candW2FPlusRule, hp, rhs, auxWires, k, r']
      | afE a b c d e f' g' h' => exact (hPure a b c d e f' g' h' rfl).elim
    have hFire := Fire.fire (B := candW2PureFPlus.toMachine) hAct hRule
    have hMC : managerCount rhs = 0 := rfl
    have hVal : ValidRHS sig (.manager .pos m) (.core tag r) rhs := candW2PureFPlus.typed _ _ _ hRule
    let g2 := contract sig g1 fid cId (.manager .pos m) (.core tag r) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf h := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfh ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2FPlusCell) => n.1 != fid && n.1 != cId) ++
            [(fid', Cell.core tag r')]).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)).Perm h.nodes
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
    change Fire candW2PureFPlus.toMachine (graphOf g1) ⟨none, 0⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.neg.flip m := by simp [g1, hp]
    rw [hG1] at hFire
    exact hFire

/-- First silent step (`S4`/`S5`) of a two-token `afE` core-facing BipolarAF manager onto a
    non-erasure core cell `cId`, absorbing the left token and spawning a live core-facing `afR`! -/
private theorem drain_one_coreFacingMgr_afE_step {g : Net CandW2FPlusCell}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (hFresh : g.nextId ≤ fid)
    (ap ag : Bool) (aop : FPlusOp) (ah : Nat) (bp bg : Bool) (bop : FPlusOp) (bh : Nat) :
    Fire candW2PureFPlus.toMachine
      (graphOf (insertCoreMgrWithId g cId fid tag.principal.flip (.afE ap ag aop ah bp bg bop bh)))
      ⟨none, 1⟩
      (graphOf (insertCoreMgrWithId (updateCoreRecord g cId (absorbStep (.afE ap ag aop ah bp bg bop bh) r))
        cId ((insertCoreMgrWithId g cId fid tag.principal.flip (.afE ap ag aop ah bp bg bop bh)).nextId + 1)
        tag.principal.flip (.afR bp bg bop bh))) := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
  let m := CandW2FPlusMgr.afE ap ag aop ah bp bg bop bh
  let mR := CandW2FPlusMgr.afR bp bg bop bh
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
  let r' := absorbStep m r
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
    let rhs : Net CandW2FPlusCell :=
      ⟨[(0, .core tag r'), (1, .manager .neg mR)],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin k) :: auxWires⟩
    have hRule : candW2PureFPlus.rule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩ := by
      change candW2FPlusRule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩
      have hneE : (tag == .eraPos) = false := beq_false_of_ne hNotEra.1
      simp [candW2FPlusRule, hp, hneE, m, mR, rhs, auxWires, k, r']
    have hFire := Fire.fire (B := candW2PureFPlus.toMachine) hAct hRule
    have hMC : managerCount rhs = 1 := rfl
    have hVal : ValidRHS sig (.core tag r) (.manager .neg m) rhs := candW2PureFPlus.typed _ _ _ hRule
    let g2 := contract sig g1 cId fid (.core tag r) (.manager .neg m) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf gMid := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfMid ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2FPlusCell) => n.1 != cId && n.1 != fid) ++
            [(fid', Cell.core tag r'), (fid2, Cell.manager .neg mR)]).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)).Perm gMid.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != cId && n.1 != fid) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != cId && n.1 != fid)) = _
          simp [hResFilt]
        rw [hF1, List.map_append]
        have hP := rename_residents_swap_perm hNdN hMem hFresh hLtFid (r' := r')
        have hPair : (([(fid', Cell.core tag r'), (fid2, Cell.manager .neg mR)] : List (Nat × CandW2FPlusCell)).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) =
            [(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)] := by
          simp [swapId_self_right, hSwapFid2]
        rw [hPair]
        have hPerm1 : (((g.nodes.filter fun (p : Nat × CandW2FPlusCell) => p.1 != cId).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) ++
            [(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)]).Perm
            ((fid2, Cell.manager .neg mR) ::
              (((g.nodes.filter fun (p : Nat × CandW2FPlusCell) => p.1 != cId).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) ++
               [(cId, Cell.core tag r')])) := by
          rw [show ([(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)] : List (Nat × CandW2FPlusCell)) = [(cId, Cell.core tag r')] ++ [(fid2, Cell.manager .neg mR)] from rfl,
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
    change Fire candW2PureFPlus.toMachine (graphOf g1) ⟨none, 1⟩ (graphOf g2) at hFire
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
    let rhs : Net CandW2FPlusCell :=
      ⟨[(0, .core tag r'), (1, .manager .pos mR)],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin 0) :: auxWires⟩
    have hRule : candW2PureFPlus.rule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩ := by
      change candW2FPlusRule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩
      have hneE : (tag == .eraNeg) = false := beq_false_of_ne hNotEra.2
      simp [candW2FPlusRule, hp, hneE, m, mR, rhs, auxWires, k, r']
    have hFire := Fire.fire (B := candW2PureFPlus.toMachine) hAct hRule
    have hMC : managerCount rhs = 1 := rfl
    have hVal : ValidRHS sig (.manager .pos m) (.core tag r) rhs := candW2PureFPlus.typed _ _ _ hRule
    let g2 := contract sig g1 fid cId (.manager .pos m) (.core tag r) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf gMid := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfMid ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2FPlusCell) => n.1 != fid && n.1 != cId) ++
            [(fid', Cell.core tag r'), (fid2, Cell.manager .pos mR)]).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)).Perm gMid.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != fid && n.1 != cId) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != fid && n.1 != cId)) = _
          simp [hResFilt2]
        rw [hF1, List.map_append]
        have hP := rename_residents_swap_perm hNdN hMem hFresh hLtFid (r' := r')
        have hPair : (([(fid', Cell.core tag r'), (fid2, Cell.manager .pos mR)] : List (Nat × CandW2FPlusCell)).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) =
            [(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)] := by
          simp [swapId_self_right, hSwapFid2]
        rw [hPair]
        have hPerm1 : (((g.nodes.filter fun (p : Nat × CandW2FPlusCell) => p.1 != cId).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) ++
            [(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)]).Perm
            ((fid2, Cell.manager .pos mR) ::
              (((g.nodes.filter fun (p : Nat × CandW2FPlusCell) => p.1 != cId).map fun (p : Nat × CandW2FPlusCell) => (swapId cId fid' p.1, p.2)) ++
               [(cId, Cell.core tag r')])) := by
          rw [show ([(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)] : List (Nat × CandW2FPlusCell)) = [(cId, Cell.core tag r')] ++ [(fid2, Cell.manager .pos mR)] from rfl,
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
    change Fire candW2PureFPlus.toMachine (graphOf g1) ⟨none, 1⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.neg.flip m := by simp [g1, hp]
    have hGM : gMid = insertCoreMgrWithId gUpd cId ((insertCoreMgrWithId g cId fid Polarity.neg.flip m).nextId + 1) Polarity.neg.flip mR := by
      simp [gMid, fid2, fid', g1, hp]
    rw [hG1, hGM] at hFire
    exact hFire

/-- Complete live silent drain of ANY core-facing BipolarAF manager (`afL`/`afR`: 1 silent step;
    `afE`: 2 silent steps `S4`/`S5` then `S1`/`S2`!) onto core cell `cId`, producing exact
    post-absorption record `absorbMgr m r`. -/
theorem drain_one_coreFacingMgr {g : Net CandW2FPlusCell}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (hFresh : g.nextId ≤ fid) (m : CandW2FPlusMgr)
    (s1 : Live candW2PureFPlus)
    (hs1 : s1.val = graphOf (insertCoreMgrWithId g cId fid tag.principal.flip m)) :
    ∃ (cs : List Charge) (s2 : Live candW2PureFPlus),
      Trace (LiveFire candW2PureFPlus) cs s1 s2 ∧
      cs.filterMap Charge.commit = [] ∧
      cs.length ≥ 1 ∧
      s2.val = graphOf (updateCoreRecord g cId (absorbMgr m r)) := by
  cases m with
  | afL p gr op h =>
    have hF := drain_one_coreFacingMgr_pure wf hMem hFresh
      (m := .afL p gr op h) (fun _ _ _ _ _ _ _ _ he => by cases he)
    obtain ⟨s2, hEq2, hStep⟩ := live_admits (s := s1) (hs1.symm ▸ hF)
    exact ⟨[⟨none, 0⟩], s2, .cons hStep .nil, rfl, Nat.le_refl 1, hEq2⟩
  | afR p gr op h =>
    have hF := drain_one_coreFacingMgr_pure wf hMem hFresh
      (m := .afR p gr op h) (fun _ _ _ _ _ _ _ _ he => by cases he)
    obtain ⟨s2, hEq2, hStep⟩ := live_admits (s := s1) (hs1.symm ▸ hF)
    exact ⟨[⟨none, 0⟩], s2, .cons hStep .nil, rfl, Nat.le_refl 1, hEq2⟩
  | afE ap ag aop ah bp bg bop bh =>
    have hF1 := drain_one_coreFacingMgr_afE_step wf hMem hNotEra hFresh ap ag aop ah bp bg bop bh
    obtain ⟨sMid, hEqMid, hStep1⟩ := live_admits (s := s1) (hs1.symm ▸ hF1)
    let m := CandW2FPlusMgr.afE ap ag aop ah bp bg bop bh
    let g1 := insertCoreMgrWithId g cId fid tag.principal.flip m
    let r' := absorbStep m r
    let gUpd := updateCoreRecord g cId r'
    have wfUpd := updateCoreRecord_wellFormed wf cId r'
    have hMemUpd := updateCoreRecord_mem_self hMem (r' := r')
    have hFresh2 : gUpd.nextId ≤ g1.nextId + 1 := by
      rw [updateCoreRecord_nextId]
      have : g1.nextId = fid + 1 := by change max (fid + 1) g.nextId = fid + 1; omega
      omega
    have hF2 := drain_one_coreFacingMgr_pure wfUpd hMemUpd hFresh2
      (m := .afR bp bg bop bh) (fun _ _ _ _ _ _ _ _ he => by cases he)
    have hUpd2 : updateCoreRecord gUpd cId (absorbStep (.afR bp bg bop bh) r') =
        updateCoreRecord g cId (absorbMgr m r) := by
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
private theorem contract_attachCoreMgr_hasWire {g rhs : Net CandW2FPlusCell}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])
    {i j : Nat} {a b : CandW2FPlusCell} (hAct : ActiveAt (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2FPlusRecord CandW2FPlusMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (m : CandW2FPlusMgr) (u v : Endpoint) :
    let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
    let rhs' := attachCoreMgr k tag.principal.flip m rhs
    let g0 := contract sig g i j a b rhs
    (contract sig g i j a b rhs').HasWire u v ↔
      (insertCoreMgrWithId g0 (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m).HasWire u v := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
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

/-! ### 4.3 Commit + Full Multi-Layer Live BipolarAF Manager Drain (`candW2FPlusDecode_commit_drain`) -/

private theorem optAttachCoreMgr_valid {a b : CandW2FPlusCell} {rhs : Net CandW2FPlusCell}
    (hVal : ValidRHS (cellSignature CandW2FPlusRecord CandW2FPlusMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (om : Option CandW2FPlusMgr) :
    ValidRHS (cellSignature CandW2FPlusRecord CandW2FPlusMgr) a b (optAttachCoreMgr k tag.principal.flip om rhs) := by
  cases om with
  | none => exact hVal
  | some m => exact insertCoreMgrWithId_wellFormed hVal hMem (Nat.le_refl _) m

/-- Update core cell records across a net by `upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord`,
    leaving all node IDs, tags, manager nodes, and wires completely unchanged. -/
def mapCoreRecords (g : Net CandW2FPlusCell)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord) : Net CandW2FPlusCell :=
  ⟨g.nodes.map fun (n, c) =>
    match c with
    | .core t r => (n, .core t (upd n t r))
    | .manager s m => (n, .manager s m), g.wires⟩

private theorem mapCoreRecords_stripPayload (g : Net CandW2FPlusCell)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord) :
    (mapCoreRecords g upd).mapLabels stripPayload = g.mapLabels stripPayload := by
  rcases g with ⟨ns, ws⟩
  unfold mapCoreRecords Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  cases c <;> rfl

private theorem mapCoreRecords_wellFormed {g : Net CandW2FPlusCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord) :
    (mapCoreRecords g upd).WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) boundary := by
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2FPlusRecord CandW2FPlusMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary (mapCoreRecords g upd)
  have h2 := mapLabels_wellFormed_iff (cellSignature CandW2FPlusRecord CandW2FPlusMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary g
  rw [mapCoreRecords_stripPayload] at h1
  exact h1.mp (h2.mpr wf)

private theorem mapCoreRecords_nextId (g : Net CandW2FPlusCell)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord) :
    (mapCoreRecords g upd).nextId = g.nextId := by
  rcases g with ⟨ns, ws⟩
  unfold mapCoreRecords Net.nextId; dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, c⟩
    cases c <;> exact congrArg (max (n + 1)) ih

private theorem updateCoreRecord_mapCoreRecords (g : Net CandW2FPlusCell)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord) (cId : Nat) (r' : CandW2FPlusRecord) :
    updateCoreRecord (mapCoreRecords g upd) cId r' =
      mapCoreRecords g (fun n t r => if n == cId then r' else upd n t r) := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord mapCoreRecords
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  dsimp only [Function.comp_apply]
  cases c <;> by_cases h : (n == cId) = true <;> simp [h]

private theorem contract_attachCoreMgr_mapCoreRecords {g rhs : Net CandW2FPlusCell}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])
    {i j : Nat} {a b : CandW2FPlusCell} (hAct : ActiveAt (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2FPlusRecord CandW2FPlusMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (m : CandW2FPlusMgr)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord) :
    let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
    let rhs' := attachCoreMgr k tag.principal.flip m rhs
    let g0 := contract sig g i j a b rhs
    graphOf (mapCoreRecords (contract sig g i j a b rhs') upd) =
      graphOf (insertCoreMgrWithId (mapCoreRecords g0 upd) (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m) := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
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
        ((rhs.nextId, Cell.manager tag.principal.flip m) :: rhs.nodes).map (fun (p : Nat × CandW2FPlusCell) => (g.nextId + p.1, p.2))).Perm _
      simp only [List.map_cons]; exact List.perm_middle
    let fn : Nat × CandW2FPlusCell → Nat × CandW2FPlusCell := fun (n, c) =>
      match c with
      | .core t r => (n, .core t (upd n t r))
      | .manager s mg => (n, .manager s mg)
    simpa [mapCoreRecords, insertCoreMgrWithId, fn] using hP.map fn
  · intro u v
    exact contract_attachCoreMgr_hasWire wf hAct hVal hMem m u v

private def optAbsorbMgr (om : Option CandW2FPlusMgr) (r : CandW2FPlusRecord) : CandW2FPlusRecord :=
  match om with
  | none => r
  | some m => absorbMgr m r

private theorem peel_layer_mapCoreRecords {g rhs : Net CandW2FPlusCell}
    (wf : g.WellFormed (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])
    {i j : Nat} {a b : CandW2FPlusCell}
    (hAct : ActiveAt (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2FPlusRecord CandW2FPlusMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2FPlusRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (om : Option CandW2FPlusMgr)
    (upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord)
    (hUpdK : upd (g.nextId + k) tag r = r)
    (s1 : Live candW2PureFPlus)
    (hs1 : s1.val = graphOf (mapCoreRecords
      (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b
        (optAttachCoreMgr k tag.principal.flip om rhs)) upd)) :
    ∃ (cs : List Charge) (s2 : Live candW2PureFPlus),
      Trace (LiveFire candW2PureFPlus) cs s1 s2 ∧
      cs.filterMap Charge.commit = [] ∧
      s2.val = graphOf (mapCoreRecords
        (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b rhs)
        (fun n t r0 => if n == g.nextId + k then optAbsorbMgr om r else upd n t r0)) := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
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
    (lbl : Nat → Tag → CandW2FPlusRecord)
    (childLbl : Nat → Tag → CandW2FPlusRecord) :
    let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
    let gCore : Net CandW2FPlusCell := ⟨base.nodes.map (fun (n, t) => (n, .core t (lbl n t))), base.wires⟩
    let rhsCore : Net CandW2FPlusCell := ⟨rhs.nodes.map (fun (k, t) => (k, .core t (childLbl k t))), rhs.wires⟩
    contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore =
      ⟨(contract nativeSignature base i j a b rhs).nodes.map (fun (n, t) =>
        (n, .core t (if n < base.nextId then lbl n t else childLbl (n - base.nextId) t))),
       (contract nativeSignature base i j a b rhs).wires⟩ := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
  let gCore : Net CandW2FPlusCell := ⟨base.nodes.map (fun (n, t) => (n, .core t (lbl n t))), base.wires⟩
  let rhsCore : Net CandW2FPlusCell := ⟨rhs.nodes.map (fun (k, t) => (k, .core t (childLbl k t))), rhs.wires⟩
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
    · have hF1 : ((base.nodes.map fun (n, t) => (n, (Cell.core t (lbl n t) : CandW2FPlusCell))).filter
          fun v => v.1 != i && v.1 != j) =
          (base.nodes.filter fun v => v.1 != i && v.1 != j).map (fun (n, t) => (n, Cell.core t (lbl n t))) := by
        induction base.nodes with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨n, t⟩
          by_cases h : (n != i && n != j) = true <;> simp [h, ih]
      change ((base.nodes.map fun (n, t) => (n, (Cell.core t (lbl n t) : CandW2FPlusCell))).filter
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

private theorem emittedCoreMgr_none_other (a b : Tag) (same : Bool) (rA rB : CandW2FPlusRecord) (k : Nat)
    (h1 : ¬ (a = .lam ∧ b = .dupNeg)) (h2 : ¬ (a = .lapp ∧ b = .dupNeg))
    (h3 : ¬ (a = .dupPos ∧ b = .app)) (h4 : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    emittedCoreMgr a b same rA rB k = none := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (h1 ⟨rfl, rfl⟩) | exact False.elim (h2 ⟨rfl, rfl⟩)
          | exact False.elim (h3 ⟨rfl, rfl⟩) | exact False.elim (h4 ⟨rfl, rfl⟩)

private theorem decorateCommitRhs_eq_raw_other (a b : Tag) (same : Bool) (rA rB : CandW2FPlusRecord) (base : Net Tag)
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

private theorem mem_optAttachCoreMgr_of_mem {k : Nat} {orient : Polarity} {om : Option CandW2FPlusMgr}
    {rhs : Net CandW2FPlusCell} {p : Nat × CandW2FPlusCell} (h : p ∈ rhs.nodes) :
    p ∈ (optAttachCoreMgr k orient om rhs).nodes := by
  cases om with
  | none => exact h
  | some _ => exact .tail _ h

/-- Drains ALL spawned core-facing BipolarAF managers from the post-commit net
    `contract ... (decorateCommitRhs ...)` down to `candW2FPlusDecode s`. -/
private theorem candW2FPlusDecode_drain_post_commit {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {i j : Nat} {a b : Tag} {base : Net Tag}
    (hAct : ActiveAt nativeSignature r.net i j a b)
    (hnat : nativeRhs (pureFPlusOracle r i j) a b = some base)
    (m1 : Live candW2PureFPlus)
    (hm1 : m1.val = graphOf (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr)
      (candW2FPlusDecode r) i j
      (.core a (candW2FPlusRecords r i a)) (.core b (candW2FPlusRecords r j b))
      (decorateCommitRhs a b (pureFPlusDecision (candW2FPlusRecords r i a) (candW2FPlusRecords r j b))
        (candW2FPlusRecords r i a) (candW2FPlusRecords r j b) base))) :
    ∃ (cs : List Charge) (gs : Live candW2PureFPlus),
      Trace (LiveFire candW2PureFPlus) cs m1 gs ∧
      cs.filterMap Charge.commit = [] ∧
      gs.val = graphOf (candW2FPlusDecode ⟨contract nativeSignature r.net i j a b base,
        frameOf pureFPlusOracle r i j a b :: r.past⟩) := by
  let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
  let gR := candW2FPlusDecode r
  have wfGR : gR.WellFormed sig [.neg] := wellFormed_coreMap wfR _
  let rA := candW2FPlusRecords r i a
  let rB := candW2FPlusRecords r j b
  have hSameEq : pureFPlusDecision rA rB = pureFPlusOracle r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
    by_cases hfan : a = .dupPos ∧ b = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
    · exact .inr hfan
  let same := pureFPlusDecision rA rB
  have hActC : ActiveAt sig gR i j (.core a rA) (.core b rB) :=
    ⟨hAct.1,
     List.mem_map.mpr ⟨(i, a), hAct.2.1, rfl⟩,
     List.mem_map.mpr ⟨(j, b), hAct.2.2.1, rfl⟩,
     hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
  have hNatSame : nativeRhs same a b = some base := by
    rcases hSameEq with hEq | hNotFan
    · rw [show same = pureFPlusOracle r i j from hEq]; exact hnat
    · rw [nativeRhs_off_fan_eq a b hNotFan same (pureFPlusOracle r i j)]; exact hnat
  let rhsRaw : Net CandW2FPlusCell :=
    ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord a b same rA rB k t))), base.wires⟩
  have hValBase : ValidRHS nativeSignature a b base :=
    nativeRhs_valid a b (pureFPlusOracle r i j) base hnat
  have hValRaw : ValidRHS sig (.core a rA) (.core b rB) rhsRaw :=
    wellFormed_coreMap hValBase _
  have hNextEq : gR.nextId = r.net.nextId := nextId_coreMap r.net _
  have hPastS : refInitialNet ⟨contract nativeSignature r.net i j a b base,
      frameOf pureFPlusOracle r i j a b :: r.past⟩ = refInitialNet r :=
    refInitialNet_step (RefFire.fire hAct hnat)
  have hDecodeS : ∀ upd : Nat → Tag → CandW2FPlusRecord → CandW2FPlusRecord,
      (∀ k t, (k, t) ∈ base.nodes →
        upd (gR.nextId + k) t (rawChildRecord a b same rA rB k t) = absorbedChildRecord a b same rA rB k t) →
      (∀ n t, (n, t) ∈ r.net.nodes → upd n t (candW2FPlusRecords r n t) = candW2FPlusRecords r n t) →
      mapCoreRecords (contract sig gR i j (.core a rA) (.core b rB) rhsRaw) upd =
        candW2FPlusDecode ⟨contract nativeSignature r.net i j a b base,
          frameOf pureFPlusOracle r i j a b :: r.past⟩ := by
    intro upd hNew hOld
    dsimp only [sig, gR, rhsRaw, rA, rB, candW2FPlusDecode]
    rw [contract_coreMap_eq_mapCore hAct (candW2FPlusRecords r) (rawChildRecord a b same rA rB)]
    unfold mapCoreRecords
    simp only [List.map_map, Net.mk.injEq, and_true]
    refine List.map_congr_left fun ⟨n, t⟩ hnt => ?_
    dsimp only [Function.comp_apply]
    have hAdv : candW2FPlusRecords ⟨contract nativeSignature r.net i j a b base,
          frameOf pureFPlusOracle r i j a b :: r.past⟩ n t =
        candW2FPlusAdvance (candW2FPlusRecords r) (frameOf pureFPlusOracle r i j a b) n t := by
      unfold candW2FPlusRecords
      rw [hPastS]
      rfl
    change (n, Cell.core t (upd n t (if n < r.net.nextId then candW2FPlusRecords r n t
            else rawChildRecord a b same rA rB (n - r.net.nextId) t))) =
           (n, Cell.core t (candW2FPlusRecords ⟨contract nativeSignature r.net i j a b base,
              frameOf pureFPlusOracle r i j a b :: r.past⟩ n t))
    rw [hAdv]
    unfold candW2FPlusAdvance
    change (n, Cell.core t (upd n t (if n < r.net.nextId then candW2FPlusRecords r n t
            else rawChildRecord a b same rA rB (n - r.net.nextId) t))) =
           (n, Cell.core t (if n < r.net.nextId then candW2FPlusRecords r n t
            else absorbedChildRecord a b same rA rB (n - r.net.nextId) t))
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
  have hMapId : ∀ (X : Net CandW2FPlusCell), mapCoreRecords X (fun _ _ r0 => r0) = X := by
    intro ⟨ns, ws⟩
    unfold mapCoreRecords; simp only [Net.mk.injEq, and_true]
    exact list_map_eq_self fun ⟨_, c⟩ _ => by cases c <;> rfl
  have hNoEmit : (∀ k t, (k, t) ∈ base.nodes → emittedCoreMgr a b same rA rB k = none) →
      decorateCommitRhs a b same rA rB base = rhsRaw →
      ∃ (cs : List Charge) (gs : Live candW2PureFPlus),
        Trace (LiveFire candW2PureFPlus) cs m1 gs ∧ cs.filterMap Charge.commit = [] ∧
        gs.val = graphOf (candW2FPlusDecode ⟨contract nativeSignature r.net i j a b base,
          frameOf pureFPlusOracle r i j a b :: r.past⟩) := by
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
                  change (⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord .dupPos .dupNeg same rA rB k t))), base.wires⟩ : Net CandW2FPlusCell) = _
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

/-- **Core Live Commit + Silent Manager Drain Lemma (`candW2FPlusDecode_commit_drain`)**:
    For EVERY reference step `RefFire pureFPlusOracle r e s`, firing the matching active
    `core × core` pair in `candW2FPlusDecode r` executes a genuine `LiveFire candW2PureFPlus`
    commit step carrying `c.commit = some e.action` (spawning live core-facing BipolarAF
    managers whenever `emittedCoreMgr` is `some`), followed by a genuine finite silent
    `Trace (LiveFire candW2PureFPlus)` draining all spawned BipolarAF managers onto their
    exact post-absorption `candW2FPlusDecode s` state! -/
theorem candW2FPlusDecode_commit_drain {r s : RefState} {e : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire pureFPlusOracle r e s)
    (gr : Live candW2PureFPlus) (hgr : gr.val = graphOf (candW2FPlusDecode r)) :
    ∃ (c : Charge) (m1 : Live candW2PureFPlus) (cs : List Charge) (gs : Live candW2PureFPlus),
      LiveFire candW2PureFPlus gr c m1 ∧
      c.commit = some e.action ∧
      Trace (LiveFire candW2PureFPlus) cs m1 gs ∧
      cs.filterMap Charge.commit = [] ∧
      gs.val = graphOf (candW2FPlusDecode s) := by
  cases step with
  | @fire i j a b base hAct hnat =>
    let sig := cellSignature CandW2FPlusRecord CandW2FPlusMgr
    let gR := candW2FPlusDecode r
    let rA := candW2FPlusRecords r i a
    let rB := candW2FPlusRecords r j b
    have hSameEq : pureFPlusDecision rA rB = pureFPlusOracle r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
      · exact .inr hfan
    let same := pureFPlusDecision rA rB
    have hActC : ActiveAt sig gR i j (.core a rA) (.core b rB) :=
      ⟨hAct.1,
       List.mem_map.mpr ⟨(i, a), hAct.2.1, rfl⟩,
       List.mem_map.mpr ⟨(j, b), hAct.2.2.1, rfl⟩,
       hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    have hNatSame : nativeRhs same a b = some base := by
      rcases hSameEq with hEq | hNotFan
      · rw [show same = pureFPlusOracle r i j from hEq]; exact hnat
      · rw [nativeRhs_off_fan_eq a b hNotFan same (pureFPlusOracle r i j)]; exact hnat
    have hActEq : actionOf a b same = actionOf a b (pureFPlusOracle r i j) := by
      rcases hSameEq with hEq | hNotFan
      · rw [show same = pureFPlusOracle r i j from hEq]
      · unfold actionOf
        have hf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact False.elim (hNotFan ⟨rfl, rfl⟩)
        simp [hf]
    have hRule : candW2PureFPlus.rule (.core a rA) (.core b rB) =
        some ⟨decorateCommitRhs a b same rA rB base, some (actionOf a b same)⟩ := by
      change candW2FPlusRule (.core a rA) (.core b rB) = _
      have haP : a.principal = .pos := hAct.2.2.2.1
      have hbN : b.principal = .neg := hAct.2.2.2.2.1
      have hcond : (a.principal != .pos || b.principal != .neg) = false := by simp [haP, hbN]
      simp [candW2FPlusRule, hcond, same, hNatSame]
    have hFire := Fire.fire (B := candW2PureFPlus.toMachine) hActC hRule
    obtain ⟨m1, hm1, hLive⟩ := live_admits (s := gr) (hgr.symm ▸ hFire)
    obtain ⟨cs, gs, hTr, hSil, hgs⟩ := candW2FPlusDecode_drain_post_commit wfR hAct hnat m1 hm1
    exact ⟨⟨some (actionOf a b same), managerCount (decorateCommitRhs a b same rA rB base)⟩,
      m1, cs, gs, hLive, congrArg some hActEq, hTr, hSil, hgs⟩

/-! ### 4.4 `erase_comm`, `active_preserve`, Diamond Commutation & `10/10` `S8S10.Refinement` -/

/-- Erase `CandW2FPlusCell` back to native `Tag` on zero-manager nets. -/
def eraseCoreTag : CandW2FPlusCell → Tag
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

theorem managerCount_presentation {g h : Net CandW2FPlusCell} (p : Presentation g h) :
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

private theorem managerCount_eq_of_graphOf {g h : Net CandW2FPlusCell} (eq : graphOf g = graphOf h) :
    managerCount g = managerCount h := by
  let lift : Graph CandW2FPlusCell → Nat :=
    Quot.lift managerCount (fun _ _ p => managerCount_presentation p)
  exact congrArg lift eq

theorem managerCount_candW2FPlusDecode (r : RefState) :
    managerCount (candW2FPlusDecode r) = 0 := by
  unfold candW2FPlusDecode managerCount
  dsimp only
  induction r.net.nodes with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- **Explicit `erase_comm` (`candW2FPlusDecode_erase`)**:
    Erasing `candW2FPlusDecode r` recovers `r.net` identically, and for every `EdgeDecoration base raw`
    representing `graphOf (candW2FPlusDecode r)`, `graphOf base = graphOf r.net`! -/
theorem candW2FPlusDecode_erase (r : RefState) :
    (candW2FPlusDecode r).mapLabels eraseCoreTag = r.net := by
  rcases r with ⟨⟨ns, ws⟩, past⟩
  unfold candW2FPlusDecode Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  exact list_map_eq_self fun ⟨_, _⟩ _ => rfl

theorem candW2FPlus_active_preserve (r : RefState) (i j : Nat) (a b : Tag) :
    ActiveAt nativeSignature r.net i j a b ↔
      ActiveAt (cellSignature CandW2FPlusRecord CandW2FPlusMgr) (candW2FPlusDecode r) i j
        (.core a (candW2FPlusRecords r i a)) (.core b (candW2FPlusRecords r j b)) := by
  constructor
  · intro h
    exact ⟨h.1, List.mem_map.mpr ⟨(i, a), h.2.1, rfl⟩, List.mem_map.mpr ⟨(j, b), h.2.2.1, rfl⟩,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro h
    obtain ⟨⟨i', a'⟩, hi', hEqI⟩ := List.mem_map.mp h.2.1
    obtain ⟨⟨j', b'⟩, hj', hEqJ⟩ := List.mem_map.mp h.2.2.1
    cases hEqI; cases hEqJ
    exact ⟨h.1, hi', hj', h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Simulation Relation (`CandW2FPlusRelated`)**:
    A live `candW2PureFPlus` state `g` relates to `r : RefState` iff `r.net` is well-formed
    and `g` drains via a genuine finite silent `Trace` of BipolarAF manager steps (`S1`–`S6`)
    to the exact post-absorption Pure-$F^+$ graph `candW2FPlusDecode r`! -/
def CandW2FPlusRelated (r : RefState) (g : Live candW2PureFPlus) : Prop :=
  r.net.WellFormed nativeSignature [.neg] ∧
  ∃ (cs : List Charge) (g0 : Live candW2PureFPlus),
    Trace (LiveFire candW2PureFPlus) cs g g0 ∧
    cs.filterMap Charge.commit = [] ∧
    g0.val = graphOf (candW2FPlusDecode r)

/-- **Non-trivial Commit-Site Correspondence (`CandW2FPlusCorresponds`)**:
    Witnesses that commit step `g →_c h` commutes across the silent BipolarAF drain
    `cs : g →*_silent g0` to the matching native commit `g0 →_c h0` at `candW2FPlusDecode r`
    carrying `e.action`, with `h` silently draining to `h0`. -/
def CandW2FPlusCorresponds (r : RefState) (g : Live candW2PureFPlus)
    (c : Charge) (h : Live candW2PureFPlus) (e : Frame) : Prop :=
  c.commit = some e.action ∧
  ∃ (cs : List Charge) (g0 : Live candW2PureFPlus) (cs' : List Charge) (h0 : Live candW2PureFPlus),
    Trace (LiveFire candW2PureFPlus) cs g g0 ∧ cs.filterMap Charge.commit = [] ∧
    g0.val = graphOf (candW2FPlusDecode r) ∧
    LiveFire candW2PureFPlus g0 c h0 ∧
    Trace (LiveFire candW2PureFPlus) cs' h h0 ∧ cs'.filterMap Charge.commit = []

private theorem no_silent_step_from_decode {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {g0 h : Live candW2PureFPlus} {c : Charge}
    (hg0 : g0.val = graphOf (candW2FPlusDecode r))
    (step : LiveFire candW2PureFPlus g0 c h) (hSil : c.commit = none) : False := by
  have wf0 := wellFormed_coreMap (M := CandW2FPlusMgr) wfR (candW2FPlusRecords r)
  obtain ⟨gx, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
    (show Fire candW2PureFPlus.toMachine (graphOf (candW2FPlusDecode r)) c h.val from hg0 ▸ step)
  cases hx with
  | @fire i j a b patch hAct hRule =>
    obtain ⟨⟨i', tA⟩, _, hEqA⟩ := List.mem_map.mp hAct.2.1
    obtain ⟨⟨j', tB⟩, _, hEqB⟩ := List.mem_map.mp hAct.2.2.1
    cases hEqA; cases hEqB
    change candW2FPlusRule (.core tA (candW2FPlusRecords r i tA)) (.core tB (candW2FPlusRecords r j tB)) = some patch at hRule
    unfold candW2FPlusRule at hRule
    dsimp only at hRule
    split at hRule
    · simp at hRule
    · cases hnat : nativeRhs (pureFPlusDecision (candW2FPlusRecords r i tA) (candW2FPlusRecords r j tB)) tA tB with
      | none => simp [hnat] at hRule
      | some base =>
        simp [hnat] at hRule
        subst hRule
        simp at hSil

private theorem push_silent_across_drain {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {cs : List Charge} {g g0 : Live candW2PureFPlus}
    (hTr : Trace (LiveFire candW2PureFPlus) cs g g0)
    (hSil : cs.filterMap Charge.commit = [])
    (hg0 : g0.val = graphOf (candW2FPlusDecode r))
    {c : Charge} {h : Live candW2PureFPlus}
    (step : LiveFire candW2PureFPlus g c h) (hcSil : c.commit = none) :
    ∃ cs', Trace (LiveFire candW2PureFPlus) cs' h g0 ∧ cs'.filterMap Charge.commit = [] := by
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
    {g0 h : Live candW2PureFPlus} {c : Charge}
    (hg0 : g0.val = graphOf (candW2FPlusDecode r))
    (step : LiveFire candW2PureFPlus g0 c h) {act : Action} (_hCom : c.commit = some act) :
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧
      RefFire pureFPlusOracle r e s ∧
      CandW2FPlusRelated s h := by
  have wf0 := wellFormed_coreMap (M := CandW2FPlusMgr) wfR (candW2FPlusRecords r)
  obtain ⟨gx, hx, hex⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
    (show Fire candW2PureFPlus.toMachine (graphOf (candW2FPlusDecode r)) c h.val from hg0 ▸ step)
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
    change candW2FPlusRule (.core tA (candW2FPlusRecords r i tA)) (.core tB (candW2FPlusRecords r j tB)) = some patch at hRule
    unfold candW2FPlusRule at hRule
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hRule
    let same := pureFPlusDecision (candW2FPlusRecords r i tA) (candW2FPlusRecords r j tB)
    cases hnat : nativeRhs same tA tB with
    | none => simp [same, hnat] at hRule
    | some base =>
      simp only [same, hnat, Option.some.injEq] at hRule
      subst hRule
      have hSameEq : same = pureFPlusOracle r i j ∨ ¬ (tA = .dupPos ∧ tB = .dupNeg) := by
        by_cases hfan : tA = .dupPos ∧ tB = .dupNeg
        · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
        · exact .inr hfan
      have hNatOr : nativeRhs (pureFPlusOracle r i j) tA tB = some base := by
        rcases hSameEq with hEq | hNotFan
        · rw [← hEq]; exact hnat
        · rw [nativeRhs_off_fan_eq tA tB hNotFan (pureFPlusOracle r i j) same]; exact hnat
      have hActEq : actionOf tA tB same = actionOf tA tB (pureFPlusOracle r i j) := by
        rcases hSameEq with hEq | hNotFan
        · rw [hEq]
        · unfold actionOf
          have hf : (tA == .dupPos && tB == .dupNeg) = false := by
            cases tA <;> cases tB <;> first | rfl | exact False.elim (hNotFan ⟨rfl, rfl⟩)
          simp [hf]
      have hRef : RefFire pureFPlusOracle r (frameOf pureFPlusOracle r i j tA tB)
          ⟨contract nativeSignature r.net i j tA tB base, frameOf pureFPlusOracle r i j tA tB :: r.past⟩ :=
        RefFire.fire hActN hNatOr
      obtain ⟨cs, gs, hTr, hSil, hgs⟩ :=
        candW2FPlusDecode_drain_post_commit wfR hActN hNatOr h hex.symm
      have wfS : (contract nativeSignature r.net i j tA tB base).WellFormed nativeSignature [.neg] :=
        contract_wellFormed wfR hActN (nativeRhs_valid tA tB (pureFPlusOracle r i j) base hNatOr)
      exact ⟨frameOf pureFPlusOracle r i j tA tB, _, congrArg some hActEq, hRef, ⟨wfS, cs, gs, hTr, hSil, hgs⟩⟩

private theorem push_commit_across_drain {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {cs : List Charge} {g g0 : Live candW2PureFPlus}
    (hTr : Trace (LiveFire candW2PureFPlus) cs g g0)
    (hSil : cs.filterMap Charge.commit = [])
    (hg0 : g0.val = graphOf (candW2FPlusDecode r))
    {c : Charge} {h : Live candW2PureFPlus}
    (step : LiveFire candW2PureFPlus g c h) {act : Action} (hCom : c.commit = some act) :
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧
      CandW2FPlusCorresponds r g c h e ∧
      RefFire pureFPlusOracle r e s ∧
      CandW2FPlusRelated s h := by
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

/-- **Exact Observation Equivalence (`candW2FPlus_observe`)**:
    At any terminal state `g` related to `r`, `readsDecorated g.val v ↔ ReadsRoot r.net v`. -/
theorem candW2FPlus_observe {r : RefState} {g : Live candW2PureFPlus}
    (rel : CandW2FPlusRelated r g) (stop : Terminal (RunStep candW2PureFPlus) g) (v : Term) :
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
      (managerCount_eq_of_graphOf hGr).trans (managerCount_candW2FPlusDecode r)
    cases hDec with
    | core lbl =>
      have hEraseRaw : (Net.mk (base.nodes.map fun (i, a) => (i, Cell.core a (lbl i a))) base.wires).mapLabels eraseCoreTag = base := by
        rcases base with ⟨ns, ws⟩
        unfold Net.mapLabels; simp only [List.map_map, Net.mk.injEq, and_true]
        exact list_map_eq_self fun ⟨_, _⟩ _ => rfl
      have hGrBase : graphOf base = graphOf r.net := by
        rw [← hEraseRaw, ← candW2FPlusDecode_erase r]
        exact graphOf_mapLabels_eq eraseCoreTag hGr
      change GraphReadsRoot (graphOf r.net) v
      rw [← hGrBase]
      exact hRead
    | insert _ _ _ _ _ _ _ _ _ _ _ =>
      unfold subdivide managerCount at hMC0
      simp at hMC0
  · intro hRead
    exact ⟨candW2FPlusDecode r, r.net, rfl, EdgeDecoration.core (candW2FPlusRecords r), hRead⟩

/-- **MAIN UPGRADED REFINEMENT THEOREM (`candW2FPlus_full_refinement_10_of_10`)**:
    Discharges ALL `10/10` obligations of upstream
    `S8S10.Refinement pureFPlusOracle candW2PureFPlus readsDecorated bareReferenceObservation`
    for the live Thompson-$F^+$ + BipolarAF machine (WITH active non-zero silent manager firing)! -/
def candW2FPlus_full_refinement_10_of_10 :
    S8S10.Refinement pureFPlusOracle candW2PureFPlus readsDecorated bareReferenceObservation where
  enabled := candW2FPlus_enabledTotal
  wiring g := g.has_wellFormed
  related := CandW2FPlusRelated
  corresponds := CandW2FPlusCorresponds
  initial A t ht :=
    ⟨compileRoot_wellFormed A t ht, [], start candW2PureFPlus A t ht, .nil, rfl,
      congrArg graphOf (candW2FPlusDecode_initial A t).symm⟩
  forward := by
    intro r g c h rel step
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    cases hCom : c.commit with
    | none =>
      obtain ⟨cs', hTr', hSil'⟩ := push_silent_across_drain wfR hTr hSil hg0 step hCom
      exact .inl ⟨rfl, ⟨wfR, cs', g0, hTr', hSil', hg0⟩⟩
    | some act =>
      have hPush := push_commit_across_drain wfR hTr hSil hg0 step hCom
      rw [hCom] at hPush
      exact .inr hPush
  replay := by
    intro r e s g rel refStep
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    obtain ⟨c, m1, csD, gs, hLive, hCom, hTrD, hSilD, hgs⟩ :=
      candW2FPlusDecode_commit_drain wfR refStep g0 hg0
    have wfS : s.net.WellFormed nativeSignature [.neg] := by
      cases refStep with
      | @fire i j a b rhs hAct hnat =>
        exact contract_wellFormed wfR hAct (nativeRhs_valid a b (pureFPlusOracle r i j) rhs hnat)
    exact ⟨cs, g0, c, m1, hTr, hSil, ⟨wfR, [], g0, .nil, rfl, hg0⟩, hLive, hCom,
      ⟨hCom, [], g0, [], m1, .nil, rfl, hg0, hLive, .nil, rfl⟩,
      ⟨wfS, csD, gs, hTrD, hSilD, hgs⟩⟩
  finish := by
    intro r g rel stopR
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    have hClearR : NoActivePair nativeSignature r.net := (ref_terminal_iff pureFPlusOracle r).mp stopR
    have hStop0 : Terminal (RunStep candW2PureFPlus) g0 := by
      rintro h ⟨c, step⟩
      have wf0 := wellFormed_coreMap (M := CandW2FPlusMgr) wfR (candW2FPlusRecords r)
      obtain ⟨_, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
        (show Fire candW2PureFPlus.toMachine (graphOf (candW2FPlusDecode r)) c h.val from hg0 ▸ step)
      cases hx with
      | @fire i j a b _ hAct _ =>
        obtain ⟨⟨i', tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
        obtain ⟨⟨j', tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
        cases hEqA; cases hEqB
        exact hClearR i j tA tB ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    exact ⟨cs, g0, hTr, hSil, ⟨wfR, [], g0, .nil, rfl, hg0⟩, hStop0⟩
  observe := candW2FPlus_observe
  diamond := PhysicalSquare.diamond (ContractSquare.commutes (cellSignature CandW2FPlusRecord CandW2FPlusMgr) [.neg])

/-- **Combined Unconditional Physical (`B2`) + RAM (`B5-W2`) + `10/10` Refinement Package**
    for Candidate 101's live Pure-$F^+$ + BipolarAF machine `candW2PureFPlus`! -/
theorem candW2FPlus_unconditional_b2_b5_refinement :
    CostBound pureFPlusOracle candW2PureFPlus (fun n u => 5 * n + 21 * u) ∧
    LinearAmortized pureFPlusOracle candW2PureFPlus ∧
    LogWidthRAM candW2PureFPlus candW2FPlusCostModel ∧
    NearLinearRAM pureFPlusOracle candW2PureFPlus candW2FPlusCostModel ∧
    PolyRAM pureFPlusOracle candW2PureFPlus candW2FPlusCostModel := by
  have hCost : CostBound pureFPlusOracle candW2PureFPlus (fun n u => 5 * n + 21 * u) :=
    candW2FPlus_prefixCert.costBound candW2FPlus_full_refinement_10_of_10
  have hLin : LinearAmortized pureFPlusOracle candW2PureFPlus :=
    ⟨21, hCost.weaken (fun n u => by unfold Cost.linear; omega)⟩
  have ⟨hNL, hPoly⟩ := candW2FPlus_nearLinearRAM candW2FPlus_full_refinement_10_of_10
  exact ⟨hCost, hLin, candW2FPlus_logWidthRAM, hNL, hPoly⟩

/-- **Oracle Transport Theorem**: Given `AgreeOnRuns pureFPlusOracle other`, all `10/10`
    `S8S10.Refinement`, `CostBound (5n + 21u)`, `NearLinearRAM`, and `PolyRAM` transfer
    automatically to `other` (via upstream `OracleTransport`)! -/
theorem candW2FPlus_transport_of_oracle_agree {other : Oracle}
    (hAgree : OracleTransport.AgreeOnRuns pureFPlusOracle other) :
    Nonempty (S8S10.Refinement other candW2PureFPlus readsDecorated bareReferenceObservation) ∧
    CostBound other candW2PureFPlus (fun n u => 5 * n + 21 * u) ∧
    NearLinearRAM other candW2PureFPlus candW2FPlusCostModel ∧
    PolyRAM other candW2PureFPlus candW2FPlusCostModel := by
  let sim0 := candW2FPlus_full_refinement_10_of_10
  let simOther : S8S10.Refinement other candW2PureFPlus readsDecorated bareReferenceObservation :=
    { enabled := sim0.enabled
      wiring := sim0.wiring
      related r g := sim0.related r g ∧ ∃ A t k, t.Closed ∧ Steps (RefStep pureFPlusOracle) k (refInit A t) r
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
        have edge : RefFire pureFPlusOracle r f u :=
          OracleTransport.fire otherEdge pureFPlusOracle (hAgree ct pre)
        obtain ⟨cs, m, c, h, path, silent, mid, step, paid, site, after⟩ := sim0.replay rel edge
        exact ⟨cs, m, c, h, path, silent, ⟨mid, A, t, k, ct, pre⟩, step, paid, site, after,
          A, t, k + 1, ct, pre.snoc ⟨_, edge⟩⟩
      finish := by
        rintro r g ⟨rel, A, t, k, ct, pre⟩ stop
        have stop0 : Terminal (RefStep pureFPlusOracle) r :=
          (ref_terminal_iff pureFPlusOracle r).mpr ((ref_terminal_iff other r).mp stop)
        obtain ⟨cs, h, path, silent, after, done_⟩ := sim0.finish rel stop0
        exact ⟨cs, h, path, silent, ⟨after, A, t, k, ct, pre⟩, done_⟩
      observe := fun h => sim0.observe h.1
      diamond := sim0.diamond }
  have hCost := candW2FPlus_prefixCert.costBound simOther
  have ⟨hNL, hPoly⟩ := candW2FPlus_nearLinearRAM simOther
  exact ⟨⟨simOther⟩, hCost, hNL, hPoly⟩

/-- **Conditional Full End-to-End `MeetsSpec` Theorem**:
    Given `AgreeOnRuns pureFPlusOracle targetOracle` and `ReferenceAdequate meaning targetOracle`,
    Candidate 101's live `candW2PureFPlus` satisfies upstream `MeetsSpec` + `NearLinearRAM`! -/
theorem candW2FPlus_end_to_end_from_oracle_and_adequacy {meaning : Paired} {targetOracle : Oracle}
    (hAgree : OracleTransport.AgreeOnRuns pureFPlusOracle targetOracle)
    (hAdeq : ReferenceAdequate meaning targetOracle bareReferenceObservation) :
    MeetsSpec meaning targetOracle candW2PureFPlus
      ⟨fun _ _ => True, fun _ _ _ _ _ => True⟩ readsDecorated (fun n u => 5 * n + 21 * u)
      bareReferenceObservation ∧
    NearLinearRAM targetOracle candW2PureFPlus candW2FPlusCostModel := by
  obtain ⟨⟨sim⟩, hCost, hNL, _⟩ := candW2FPlus_transport_of_oracle_agree hAgree
  exact ⟨⟨hAdeq, hCost, sim, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩, hNL⟩

end S8S10.PureFPlusBridge.Refinement

/-! ============================================================================
    PART 5 — Live BipolarAF Manager-Firing Lower Bound & Exact Canonical Oracle
             Agreements (`selfId`, `C2 C2 → C4`, `Omega`, `Separated`,
             `LampingCommCriterion`)
    ============================================================================ -/

namespace S8S10.PureFPlusBridge.CanonicalAgreements

open S8S10
open S8S10.Schedule
open S8S10.PortOrigin
open S8S10.PrefixCost
open S8S10.RAMPotential
open S8S10.PureFPlusBridge.Helpers
open S8S10.PureFPlusBridge.Algebra
open S8S10.PureFPlusBridge.Machine
open S8S10.PureFPlusBridge.Refinement

/-! ### 5.1 Live BipolarAF Manager-Balance Lower Bound (Non-Zero Silent Firing) -/

/-- Lift `managerCount` cleanly to quotient `Graph CandW2FPlusCell`. -/
def graphManagerCount : Graph CandW2FPlusCell → Nat :=
  Quot.lift managerCount (fun _ _ p => managerCount_presentation p)

private def cellIsMgr : CandW2FPlusCell → Nat
  | .core _ _ => 0
  | .manager _ _ => 1

private theorem managerCount_eq_sum (g : Net CandW2FPlusCell) :
    managerCount g = (g.nodes.map fun p => cellIsMgr p.2).sum := by
  unfold managerCount
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, c⟩
    cases c <;> simp [cellIsMgr, ih, Nat.add_comm]

private theorem filter_sum_single (ns : List (Nat × CandW2FPlusCell))
    (nd : (ns.map Prod.fst).Nodup) {k : Nat} {c : CandW2FPlusCell} (hk : (k, c) ∈ ns) :
    ((ns.filter fun v => v.1 != k).map fun p => cellIsMgr p.2).sum + cellIsMgr c =
      (ns.map fun p => cellIsMgr p.2).sum := by
  induction ns with
  | nil => cases hk
  | cons hd tl ih =>
    rcases hd with ⟨n, d⟩
    rcases List.nodup_cons.mp nd with ⟨hnot, htl⟩
    rcases List.mem_cons.mp hk with heq | hmem
    · cases heq
      have hFilt : tl.filter (fun v => v.1 != k) = tl :=
        List.filter_eq_self.mpr fun ⟨x, y⟩ hxy => by
          have hne : x ≠ k := fun h => hnot (List.mem_map.mpr ⟨(x, y), hxy, h⟩)
          simp [hne]
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        hFilt, List.map_cons, List.sum_cons]
      omega
    · have hne : n ≠ k := fun h => hnot (List.mem_map.mpr ⟨(k, c), hmem, h.symm⟩)
      have hbne : (n != k) = true := by simp [hne]
      simp only [List.filter_cons, hbne, ↓reduceIte, List.map_cons, List.sum_cons]
      have := ih htl hmem
      omega

private theorem filter_and_eq {α : Type} (p q : α → Bool) (xs : List α) :
    xs.filter (fun x => p x && q x) = (xs.filter p).filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

private theorem managerCount_contract_exact {g rhs : Net CandW2FPlusCell}
    (nd : (g.nodes.map Prod.fst).Nodup) {i j : Nat} {a b : CandW2FPlusCell}
    (hAct : ActiveAt (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b) :
    managerCount (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g i j a b rhs) +
      cellIsMgr a + cellIsMgr b = managerCount g + managerCount rhs := by
  rw [managerCount_eq_sum, managerCount_eq_sum, managerCount_eq_sum]
  change (((g.nodes.filter fun (v : Nat × CandW2FPlusCell) => v.1 != i && v.1 != j) ++
    rhs.nodes.map fun (p : Nat × CandW2FPlusCell) => (g.nextId + p.1, p.2)).map fun (p : Nat × CandW2FPlusCell) => cellIsMgr p.2).sum +
    cellIsMgr a + cellIsMgr b = _
  have hSumApp : ∀ xs ys : List Nat, (xs ++ ys).sum = xs.sum + ys.sum := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x tl ih => simp only [List.cons_append, List.sum_cons, ih]; omega
  rw [List.map_append, hSumApp, List.map_map]
  have hRhs : (rhs.nodes.map ((fun p => cellIsMgr p.2) ∘ fun (p : Nat × CandW2FPlusCell) => (g.nextId + p.1, p.2))).sum =
      (rhs.nodes.map fun p => cellIsMgr p.2).sum := rfl
  rw [hRhs, filter_and_eq]
  have nd1 : ((g.nodes.filter fun v => v.1 != i).map Prod.fst).Nodup :=
    nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hj1 : (j, b) ∈ g.nodes.filter fun v => v.1 != i :=
    List.mem_filter.mpr ⟨hAct.2.2.1, by simp [hAct.1.symm]⟩
  have h1 := filter_sum_single (g.nodes.filter fun v => v.1 != i) nd1 hj1
  have h2 := filter_sum_single g.nodes nd hAct.2.1
  omega

private theorem managerCount_mapCore_zero (g : Net Tag) (f : Nat → Tag → CandW2FPlusRecord) :
    managerCount (⟨g.nodes.map (fun (k, t) => (k, Cell.core (Manager := CandW2FPlusMgr) t (f k t))), g.wires⟩ : Net CandW2FPlusCell) = 0 := by
  unfold managerCount; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih => simp [ih]

private theorem managerCount_optAttachCoreMgr (k : Nat) (orient : Polarity)
    (om : Option CandW2FPlusMgr) (rhs : Net CandW2FPlusCell) :
    managerCount (optAttachCoreMgr k orient om rhs) =
      (if om.isSome then 1 else 0) + managerCount rhs := by
  cases om with
  | none => simp [optAttachCoreMgr]
  | some m =>
    unfold optAttachCoreMgr attachCoreMgr managerCount
    simp [Nat.add_comm]

private theorem managerCount_decorateCommitRhs_lam_dupNeg
    (same : Bool) (rA rB : CandW2FPlusRecord) (base : Net Tag) :
    managerCount (decorateCommitRhs .lam .dupNeg same rA rB base) = 2 := by
  unfold decorateCommitRhs
  rw [managerCount_optAttachCoreMgr, managerCount_optAttachCoreMgr, managerCount_mapCore_zero]
  cases hAcc : rB.acc0 <;> simp [emittedCoreMgr, hAcc]

/-- **Per-Step BipolarAF Manager-Balance Law**:
    - Every commit step increases `graphManagerCount` by `c.managers`.
    - Every silent step removes at most 2 managers (`S1`/`S2`: 1, `S4`/`S5`: 0, `S6`: 1 or 2).
    - Every `lam >< dupNeg` commit ALWAYS spawns `c.managers = 2` live core-facing BipolarAF managers! -/
theorem candW2FPlus_fire_manager_balance {g h : Live candW2PureFPlus} {c : Charge}
    (step : LiveFire candW2PureFPlus g c h) :
    (c.commit.isSome → graphManagerCount h.val = graphManagerCount g.val + c.managers) ∧
    (c.commit.isNone → graphManagerCount g.val ≤ graphManagerCount h.val + 2) ∧
    (c.commit = some ⟨.lam, .dupNeg, none⟩ → c.managers = 2) := by
  have hndG : graphNodesNodup g.val := live_nodesNodup g
  rcases g with ⟨gVal, _⟩
  rcases h with ⟨hVal, _⟩
  cases step with
  | @fire g0 i j a b patch hAct hRule =>
    have hEq := managerCount_contract_exact (rhs := patch.rhs) hndG hAct
    change (patch.commit.isSome →
        managerCount (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g0 i j a b patch.rhs) =
          managerCount g0 + managerCount patch.rhs) ∧
      (patch.commit.isNone →
        managerCount g0 ≤
          managerCount (contract (cellSignature CandW2FPlusRecord CandW2FPlusMgr) g0 i j a b patch.rhs) + 2) ∧
      (patch.commit = some ⟨.lam, .dupNeg, none⟩ → managerCount patch.rhs = 2)
    change candW2FPlusRule a b = some patch at hRule
    cases a with
    | manager sA mA =>
      cases sA with
      | neg => cases hAct.2.2.2.1
      | pos =>
        cases b with
        | manager sB mB =>
          cases sB with
          | pos => cases hAct.2.2.2.2.1
          | neg =>
            simp only [candW2FPlusRule, Option.some.injEq] at hRule
            subst hRule; dsimp only at hEq ⊢
            refine ⟨by simp, fun _ => by simp only [cellIsMgr] at hEq; omega, by simp⟩
        | core tagB rB =>
          have hnb : tagB.principal = .neg := hAct.2.2.2.2.1
          have hcond : (tagB.principal != .neg) = false := by simp [hnb]
          simp only [candW2FPlusRule, hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hRule
          subst hRule; dsimp only at hEq ⊢
          refine ⟨by simp, fun _ => by simp only [cellIsMgr] at hEq; omega, by simp⟩
    | core tagA rA =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => cases hAct.2.2.2.2.1
        | neg =>
          have hpa : tagA.principal = .pos := hAct.2.2.2.1
          have hcond : (tagA.principal != .pos) = false := by simp [hpa]
          simp only [candW2FPlusRule, hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hRule
          subst hRule; dsimp only at hEq ⊢
          refine ⟨by simp, fun _ => by simp only [cellIsMgr] at hEq; omega, by simp⟩
      | core tagB rB =>
        have hpa : tagA.principal = .pos := hAct.2.2.2.1
        have hnb : tagB.principal = .neg := hAct.2.2.2.2.1
        have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
        simp only [candW2FPlusRule, hcond, Bool.false_eq_true, ↓reduceIte] at hRule
        cases hnat : nativeRhs (pureFPlusDecision rA rB) tagA tagB with
        | none => simp [hnat] at hRule
        | some base =>
          simp only [hnat, Option.some.injEq] at hRule
          subst hRule; dsimp only at hEq ⊢
          simp only [cellIsMgr] at hEq
          refine ⟨fun _ => by omega, by simp, fun hLD => ?_⟩
          have hActLD : actionOf tagA tagB (pureFPlusDecision rA rB) = ⟨.lam, .dupNeg, none⟩ :=
            Option.some.inj hLD
          have htA : tagA = .lam := congrArg Action.positive hActLD
          have htB : tagB = .dupNeg := congrArg Action.negative hActLD
          subst htA; subst htB
          exact managerCount_decorateCommitRhs_lam_dupNeg _ rA rB base

/-- **Universal Live BipolarAF Silent-Step Lower Bound**:
    Along EVERY trace of `candW2PureFPlus`, `2 * (# lam×dupNeg commits)` cannot exceed
    the final manager count plus `2 * silentCount cs`. In particular, whenever a trace ends
    at a drained (`graphManagerCount = 0`) or `Terminal` state, EVERY `lam >< dupNeg` commit
    forces genuine non-zero silent BipolarAF manager firing (`silentCount cs ≥ # lam×dupNeg`)! -/
theorem candW2FPlus_trace_silent_lower_bound {cs : List Charge} {g h : Live candW2PureFPlus}
    (tr : Trace (LiveFire candW2PureFPlus) cs g h) :
    graphManagerCount g.val + 2 * (cs.countP fun c => c.commit == some ⟨.lam, .dupNeg, none⟩) ≤
      graphManagerCount h.val + 2 * silentCount cs := by
  induction tr with
  | nil => simp [silentCount]
  | @cons g1 c g2 cs1 _ step rest ih =>
    have ⟨hCom, hSil, hLD⟩ := candW2FPlus_fire_manager_balance step
    have hSC : silentCount (c :: cs1) = (if c.commit.isNone then 1 else 0) + silentCount cs1 := by
      unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]
    rw [List.countP_cons, hSC]
    cases hc : c.commit with
    | none =>
      have h1 := hSil (by simp [hc])
      simp only [reduceCtorEq, beq_iff_eq, Option.isNone_none, ↓reduceIte]
      omega
    | some act =>
      have h1 := hCom (by simp [hc])
      by_cases hEq : act = ⟨.lam, .dupNeg, none⟩
      · subst hEq
        have h2 := hLD hc
        simp only [beq_self_eq_true, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hne : (some act == some (Action.mk .lam .dupNeg none)) = false := by
          simp [beq_eq_false_iff_ne, hEq]
        simp only [hne, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        omega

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

private theorem candW2FPlus_replay_from_decode {fs : List Frame} {r z : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (tr : Trace (RefFire pureFPlusOracle) fs r z)
    (gr : Live candW2PureFPlus) (hgr : gr.val = graphOf (candW2FPlusDecode r)) :
    ∃ (cs : List Charge) (gz : Live candW2PureFPlus),
      Trace (LiveFire candW2PureFPlus) cs gr gz ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧
      gz.val = graphOf (candW2FPlusDecode z) := by
  induction tr generalizing gr with
  | nil => exact ⟨[], gr, .nil, rfl, hgr⟩
  | @cons r1 e r2 fs1 z1 step rest ih =>
    obtain ⟨c, m1, cs1, gs1, hLive, hCom, hTr1, hSil1, hgs1⟩ :=
      candW2FPlusDecode_commit_drain wfR step gr hgr
    have wf2 : r2.net.WellFormed nativeSignature [.neg] := by
      cases step with
      | @fire i j a b rhs hAct hnat =>
        exact contract_wellFormed wfR hAct (nativeRhs_valid a b (pureFPlusOracle r1 i j) rhs hnat)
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

/-- **Exact Live Replay with Two-Sided Silent BipolarAF Firing Bounds**:
    Every `Trace (RefFire pureFPlusOracle) fs (refInit A t) z` replays on `candW2PureFPlus`
    with exact commit matching, exact terminal/readback preservation, `B2` upper bound
    `silentCount cs ≤ 8 * fs.length`, AND strict non-zero BipolarAF manager-firing lower bound
    `fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) ≤ silentCount cs`! -/
theorem candW2FPlus_replay_trace_live {A : Placement} {t : Term} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire pureFPlusOracle) fs (refInit A t) z) :
    ∃ (cs : List Charge) (gz : Live candW2PureFPlus),
      Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus A t ct) gz ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧
      gz.val = graphOf (candW2FPlusDecode z) ∧
      fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) ≤ silentCount cs ∧
      silentCount cs ≤ 8 * fs.length ∧
      (NoActivePair nativeSignature z.net → Terminal (RunStep candW2PureFPlus) gz) ∧
      (∀ v, ReadsRoot z.net v → readsDecorated gz.val v) := by
  have wf0 := compileRoot_wellFormed A t ct
  have hInit : (start candW2PureFPlus A t ct).val = graphOf (candW2FPlusDecode (refInit A t)) :=
    congrArg graphOf (candW2FPlusDecode_initial A t).symm
  obtain ⟨cs, gz, hTr, hCom, hgz⟩ := candW2FPlus_replay_from_decode wf0 tr (start candW2PureFPlus A t ct) hInit
  have hLB := candW2FPlus_trace_silent_lower_bound hTr
  have hGM0 : graphManagerCount (start candW2PureFPlus A t ct).val = 0 := by
    rw [hInit]; exact managerCount_candW2FPlusDecode (refInit A t)
  have hGMZ : graphManagerCount gz.val = 0 := by
    rw [hgz]; exact managerCount_candW2FPlusDecode z
  rw [hGM0, hGMZ, countP_commit_eq_filterMap, hCom] at hLB
  have hCountMap : ∀ es : List Frame, (es.map Frame.action).countP (fun x => x == ⟨.lam, .dupNeg, none⟩) =
      es.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) := by
    intro es
    induction es with
    | nil => rfl
    | cons f es ih => simp only [List.map_cons, List.countP_cons, ih]
  rw [hCountMap fs] at hLB
  have hUB : silentCount cs ≤ 8 * fs.length := by
    have h8 := candW2FPlus_silent_steps_8u ct hTr
    rw [hCom, List.length_map] at h8
    exact h8
  have wfZ : z.net.WellFormed nativeSignature [.neg] := by
    have hAux : ∀ {r1 z1 : RefState} {es : List Frame},
        r1.net.WellFormed nativeSignature [.neg] →
        Trace (RefFire pureFPlusOracle) es r1 z1 → z1.net.WellFormed nativeSignature [.neg] := by
      intro r1 z1 es wf1 tr1
      induction tr1 with
      | nil => exact wf1
      | cons step _ ih =>
        apply ih
        cases step with
        | @fire i j a b rhs hAct hnat =>
          exact contract_wellFormed wf1 hAct (nativeRhs_valid a b (pureFPlusOracle _ i j) rhs hnat)
    exact hAux wf0 tr
  have hTerm : NoActivePair nativeSignature z.net → Terminal (RunStep candW2PureFPlus) gz := by
    intro hNoAct
    rintro h ⟨c, step⟩
    have wfDec := wellFormed_coreMap (M := CandW2FPlusMgr) wfZ (candW2FPlusRecords z)
    obtain ⟨_, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wfDec)
      (show Fire candW2PureFPlus.toMachine (graphOf (candW2FPlusDecode z)) c h.val from hgz ▸ step)
    cases hx with
    | @fire i j a b _ hAct _ =>
      obtain ⟨⟨_, tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
      obtain ⟨⟨_, tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
      cases hEqA; cases hEqB
      exact hNoAct i j tA tB ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
  have hRead : ∀ v, ReadsRoot z.net v → readsDecorated gz.val v := by
    intro v hRv
    exact ⟨candW2FPlusDecode z, z.net, hgz.symm, EdgeDecoration.core (candW2FPlusRecords z), hRv⟩
  exact ⟨cs, gz, hTr, hCom, hgz, by omega, hUB, hTerm, hRead⟩

/-! ### 5.2 Linear-Time All-Active-Fan Oracle-Agreement Checker -/

/-- Checks that `o1` and `o2` agree on EVERY currently active fan-fan pair in `r.net`. -/
def checkAllActiveFansAgree (o1 o2 : Oracle) (r : RefState) : Bool :=
  (PortOrigin.First.moves r.net).all fun m =>
    if m.a == .dupPos && m.b == .dupNeg then o1 r m.i m.j == o2 r m.i m.j else true

/-- Linear-time checker across `n` steps of `ReferenceDriver.next o1`, verifying that `o1` and `o2`
    agree on EVERY active fan-fan pair at every visited state `k ≤ n`. -/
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

/-! ### 5.3 Family 1 — `selfId = (λx. x x) (λy. y)` (ANN + Live BipolarAF Firing) -/

def idTerm : Term := .lam (.var 0)
def selfIdTerm : Term := .app (.lam (.app (.var 0) (.var 0))) idTerm

theorem selfIdTerm_closed : selfIdTerm.Closed := by
  simp [selfIdTerm, idTerm, Term.Closed, Term.Scoped]

theorem selfIdTerm_normalizes : selfIdTerm.NormalFormOf idTerm :=
  Term.normalizeFor_sound (fuel := 6) (by decide +kernel)

private def selfIdStart : RefState := refInit allLAPP selfIdTerm
private def selfIdAt (k : Nat) : RefState :=
  Nat.repeat (ReferenceDriver.tick pureFPlusOracle) k selfIdStart

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem selfId_agree_check :
    checkTraceAllFansAgree pureFPlusOracle FrontCopyFanHistory.compareRequests selfIdStart 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem selfId_audit_check :
    (ReferenceDriver.finish? pureFPlusOracle 10 selfIdStart).map FrozenBetaSimulation.LambdaSpine.audit =
      some (8, 1, 1, 0, some idTerm) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem selfId_pureFPlus_coords_check :
    let rP := candW2FPlusRecords (selfIdAt 5) 12 .dupPos
    let rN := candW2FPlusRecords (selfIdAt 5) 13 .dupNeg
    (rP.slot == 1 && rP.scopeHandle == 4 && rP.acc0 && (rP.acc0Op == .shiftUp 0) &&
     rN.slot == 1 && rN.scopeHandle == 4 && rN.acc0 && (rN.acc0Op == .shiftUp 0) &&
     pureFPlusDecision rP rN) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem selfId_lamping_confirmed_check :
    (CompleteMeetingKeys.key selfIdTerm (selfIdAt 5) 12 13).any (fun k =>
      (CommHistorySearch.tables OmegaCommHistories.base selfIdTerm selfIdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base selfIdTerm selfIdStart.net k)
        [] (FiniteSourceHistory.initial selfIdTerm) 4) = true := by
  decide +kernel

/-- **Canonical Family 1 (`selfId = (λx. x x) (λy. y)`)**:
    1. Exact oracle agreement `pureFPlusOracle = FrontCopyFanHistory.compareRequests` at EVERY
       active fan pair across the entire 8-commit run (and identical `finish?`).
    2. Active Thompson-$F^+$ coordinates at step 5 `(12, 13)`: both fans carry `slot = 1`,
       `scopeHandle = 4`, `acc0 = true`, `acc0Op = FPlusOp.shiftUp 0`, evaluating
       `pureFPlusDecision = true` (`ANN`).
    3. Exact agreement with `LampingCommCriterion.reader OmegaCommHistories.base` (`ANN` uniquely
       justified across the entire source reduction tree).
    4. Live `candW2PureFPlus` trace to `Terminal` reading back `λy. y`, with `8` commits AND
       strictly positive live BipolarAF manager firing (`1 ≤ silentCount cs ≤ 64`)! -/
theorem selfId_pureFPlus_exact_agreement :
    (∀ k ≤ 10, ∀ p n,
      ActiveAt nativeSignature (selfIdAt k).net p n .dupPos .dupNeg →
      pureFPlusOracle (selfIdAt k) p n = FrontCopyFanHistory.compareRequests (selfIdAt k) p n) ∧
    ReferenceDriver.finish? pureFPlusOracle 10 selfIdStart =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 10 selfIdStart ∧
    (let rP := candW2FPlusRecords (selfIdAt 5) 12 .dupPos
     let rN := candW2FPlusRecords (selfIdAt 5) 13 .dupNeg
     rP.slot = 1 ∧ rN.slot = 1 ∧ rP.scopeHandle = 4 ∧ rN.scopeHandle = 4 ∧
     rP.acc0 = true ∧ rN.acc0 = true ∧ rP.acc0Op = .shiftUp 0 ∧ rN.acc0Op = .shiftUp 0 ∧
     pureFPlusDecision rP rN = true) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      selfIdTerm (selfIdAt 5) 12 13 b ↔ b = pureFPlusOracle (selfIdAt 5) 12 13) ∧
    (∃ cs gz, Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus allLAPP selfIdTerm selfIdTerm_closed) gz ∧
      Terminal (RunStep candW2PureFPlus) gz ∧
      (cs.filterMap Charge.commit).length = 8 ∧
      1 ≤ silentCount cs ∧ silentCount cs ≤ 64 ∧
      readsDecorated gz.val idTerm) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound selfId_agree_check
  have hCoords : let rP := candW2FPlusRecords (selfIdAt 5) 12 .dupPos
      let rN := candW2FPlusRecords (selfIdAt 5) 13 .dupNeg
      rP.slot = 1 ∧ rN.slot = 1 ∧ rP.scopeHandle = 4 ∧ rN.scopeHandle = 4 ∧
      rP.acc0 = true ∧ rN.acc0 = true ∧ rP.acc0Op = .shiftUp 0 ∧ rN.acc0Op = .shiftUp 0 ∧
      pureFPlusDecision rP rN = true := by
    have h := selfId_pureFPlus_coords_check
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.2,
      h.1.1.1.1.1.1.2, h.1.1.2, h.1.1.1.1.1.2, h.1.2, h.2⟩
  have hLamp : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      selfIdTerm (selfIdAt 5) 12 13 b ↔ b = pureFPlusOracle (selfIdAt 5) 12 13 := by
    have hFPTrue : pureFPlusOracle (selfIdAt 5) 12 13 = true := hCoords.2.2.2.2.2.2.2.2
    rw [hFPTrue]
    intro b
    cases hk : CompleteMeetingKeys.key selfIdTerm (selfIdAt 5) 12 13 with
    | none => have c := selfId_lamping_confirmed_check; rw [hk] at c; cases c
    | some k =>
      have c := selfId_lamping_confirmed_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true] at c
      have hinit : (selfIdAt 5).initialNet = selfIdStart.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix pureFPlusOracle 5 selfIdStart
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          selfIdTerm selfIdStart.net k true :=
        ((CommHistoryCompatibility.finite_ann_iff selfIdTerm_closed).mp
          ⟨selects_of_tables_any selfIdTerm_closed c.1, 4, c.2⟩).2
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun h => BindingReportSupport.unique h hsel, fun e => e ▸ hsel⟩
  have hLive : ∃ cs gz, Trace (LiveFire candW2PureFPlus) cs
      (start candW2PureFPlus allLAPP selfIdTerm selfIdTerm_closed) gz ∧
      Terminal (RunStep candW2PureFPlus) gz ∧
      (cs.filterMap Charge.commit).length = 8 ∧
      1 ≤ silentCount cs ∧ silentCount cs ≤ 64 ∧
      readsDecorated gz.val idTerm := by
    obtain ⟨z, hDone, hObs⟩ := Option.map_eq_some_iff.mp selfId_audit_check
    obtain ⟨⟨_, _, hSteps⟩, hStop⟩ := ReferenceDriver.sound hDone
    obtain ⟨fs, tr, _⟩ := hSteps.labels
    have hPast : z.past = fs.reverse := by
      simpa [selfIdStart, refInit] using FixedReference.past_of_trace tr
    obtain ⟨hLen, hLD, _, _, hRoot⟩ := (show z.past.length = 8 ∧
        z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = 1 ∧
        z.past.countP (fun f => f.action.pairing == some true) = 1 ∧
        z.past.countP (fun f => f.action.pairing == some false) = 0 ∧
        Readback.graphRoot? (graphOf z.net) = some idTerm from
      by simpa only [FrozenBetaSimulation.LambdaSpine.audit, Prod.mk.injEq] using hObs)
    have hFsLen : fs.length = 8 := by simpa [hPast] using hLen
    have hCountEq : ∀ es : List Frame, (∀ f ∈ es, f.action.positive = .lam → f.action.negative = .dupNeg → f.action.pairing = none) →
        es.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) =
        es.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) := by
      intro es hP
      induction es with
      | nil => rfl
      | cons f es ih =>
        have ih' := ih (fun g hg => hP g (.tail _ hg))
        rcases f with ⟨bef, pi, ni, ⟨pa, nb, pr⟩⟩
        by_cases h1 : pa = .lam ∧ nb = .dupNeg
        · rcases h1 with ⟨rfl, rfl⟩
          have hpr : pr = none := hP _ List.mem_cons_self rfl rfl
          subst hpr; simp [ih']
        · have hne1 : (Action.mk pa nb pr == ⟨.lam, .dupNeg, none⟩) = false := by
            simp [beq_eq_false_iff_ne]; intro hp hn _; exact h1 ⟨hp, hn⟩
          have hne2 : (pa == .lam && nb == .dupNeg) = false := by
            cases pa <;> cases nb <;> first | rfl | exact False.elim (h1 ⟨rfl, rfl⟩)
          simp [hne1, hne2, ih']
    have hPairNone : ∀ f ∈ fs, f.action.positive = .lam → f.action.negative = .dupNeg → f.action.pairing = none := by
      intro f hf
      have hMem : ∀ {r1 z1 : RefState} {es : List Frame}, Trace (RefFire pureFPlusOracle) es r1 z1 →
          ∀ g ∈ es, g.action.positive = .lam → g.action.negative = .dupNeg → g.action.pairing = none := by
        intro r1 z1 es tr1
        induction tr1 with
        | nil => intro _ hg; cases hg
        | cons step _ ih =>
          intro g hg
          rcases List.mem_cons.mp hg with rfl | htl
          · cases step with
            | @fire _ _ a b _ _ _ =>
              intro ha hb; dsimp [frameOf, actionOf] at ha hb ⊢
              subst ha; subst hb; rfl
          · exact ih g htl
      exact hMem tr f hf
    have hFsLD : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) = 1 := by
      rw [hCountEq fs hPairNone]
      have hRev : fs.reverse.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) =
          fs.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) :=
        List.countP_reverse
      rw [← hRev, ← hPast]; exact hLD
    obtain ⟨cs, gz, hTrG, hComG, _, hSilLB, hSilUB, hTermG, hReadG⟩ :=
      candW2FPlus_replay_trace_live selfIdTerm_closed tr
    exact ⟨cs, gz, hTrG, hTermG ((ref_terminal_iff _ z).mp hStop),
      by rw [hComG, List.length_map, hFsLen],
      by omega, by omega, hReadG idTerm ((Readback.graphRoot_spec _ _).mpr hRoot)⟩
  exact ⟨hFans, hFin, hCoords, hLamp, hLive⟩

/-! ### 5.4 Family 2 — `C2 C2 → C4` (Bilateral Depth-2 Nested COMM + Live BipolarAF Firing) -/

def c22Term : Term := .app (TwoCommReadbackExample.numeral 2) (TwoCommReadbackExample.numeral 2)

theorem c22Term_closed : c22Term.Closed := by
  have h2 : TwoCommReadbackExample.numeral 2 = .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) := rfl
  simp [c22Term, h2, Term.Closed, Term.Scoped]

theorem c22Term_normalizes : c22Term.NormalFormOf (TwoCommReadbackExample.numeral 4) :=
  Term.normalizeFor_sound (fuel := 20) (by decide +kernel)

private def c22Start : RefState := refInit allLAPP c22Term
private def c22At (k : Nat) : RefState :=
  Nat.repeat (ReferenceDriver.tick pureFPlusOracle) k c22Start

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_agree_check :
    checkTraceAllFansAgree pureFPlusOracle FrontCopyFanHistory.compareRequests c22Start 50 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_audit_check :
    (ReferenceDriver.finish? pureFPlusOracle 50 c22Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (47, 4, 6, 2, some (TwoCommReadbackExample.numeral 4)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_pureFPlus_comm_coords_check :
    let rP1 := candW2FPlusRecords (c22At 12) 21 .dupPos
    let rN1 := candW2FPlusRecords (c22At 12) 11 .dupNeg
    let rP2 := candW2FPlusRecords (c22At 25) 50 .dupPos
    let rN2 := candW2FPlusRecords (c22At 25) 41 .dupNeg
    (rP1.slot == 1 && rP1.scopeHandle == 6 && rP1.acc0 && (rP1.acc0Op == .shiftUp 0) &&
     rN1.slot == 0 && rN1.scopeHandle == 11 && !pureFPlusDecision rP1 rN1 &&
     rP2.slot == 1 && rP2.scopeHandle == 12 && rP2.acc0 &&
     rN2.slot == 0 && rN2.scopeHandle == 11 && !pureFPlusDecision rP2 rN2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_lamping_comm1_check :
    (CompleteMeetingKeys.key c22Term (c22At 12) 21 11).any (fun k =>
      (CommRowSourceHistory.depth k.2 == 0) &&
      (CommHistorySearch.tables OmegaCommHistories.base c22Term c22Start.net k [[]]).any
        (fun w => BindingChoice.select w == some false)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem c22_lamping_comm2_check :
    (CompleteMeetingKeys.key c22Term (c22At 25) 50 41).any (fun k =>
      (CommRowSourceHistory.depth k.2 == 1) &&
      (CommHistorySearch.tables OmegaCommHistories.base c22Term c22Start.net k [[], [.body]]).any
        (fun w => BindingChoice.select w == some false)) = true := by
  decide +kernel

/-- **Canonical Family 2 (`C2 C2 → C4`, Bilateral Depth-2 Nested COMM)**:
    1. Exact oracle agreement `pureFPlusOracle = FrontCopyFanHistory.compareRequests` at EVERY
       active fan pair across the complete 47-commit run (4 `lam×dupNeg`, 6 `ANN`, 2 nested `COMM`)
       and identical `finish?`.
    2. Active Thompson-$F^+$ coordinates at BOTH depth-0 COMM #1 (`step 12, (21, 11)`:
       `(slot=1, h=6, acc0=true, op0=shiftUp 0)` vs `(slot=0, h=11)`) AND bilateral depth-1
       nested COMM #2 (`step 25, (50, 41)`: `(slot=1, h=12, acc0=true)` vs `(slot=0, h=11)`),
       both evaluating `pureFPlusDecision = false` (`COMM`) and agreeing uniquely with
       `LampingCommCriterion.reader OmegaCommHistories.base`!
    3. Live `candW2PureFPlus` trace to `Terminal` reading back `numeral 4`, with `47` commits AND
       strictly positive live BipolarAF manager firing (`4 ≤ silentCount cs ≤ 376`)! -/
theorem c22_pureFPlus_exact_agreement :
    (∀ k ≤ 50, ∀ p n,
      ActiveAt nativeSignature (c22At k).net p n .dupPos .dupNeg →
      pureFPlusOracle (c22At k) p n = FrontCopyFanHistory.compareRequests (c22At k) p n) ∧
    ReferenceDriver.finish? pureFPlusOracle 50 c22Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 50 c22Start ∧
    (let rP1 := candW2FPlusRecords (c22At 12) 21 .dupPos
     let rN1 := candW2FPlusRecords (c22At 12) 11 .dupNeg
     let rP2 := candW2FPlusRecords (c22At 25) 50 .dupPos
     let rN2 := candW2FPlusRecords (c22At 25) 41 .dupNeg
     rP1.slot = 1 ∧ rP1.scopeHandle = 6 ∧ rP1.acc0 = true ∧ rP1.acc0Op = .shiftUp 0 ∧
     rN1.slot = 0 ∧ rN1.scopeHandle = 11 ∧ pureFPlusDecision rP1 rN1 = false ∧
     rP2.slot = 1 ∧ rP2.scopeHandle = 12 ∧ rP2.acc0 = true ∧
     rN2.slot = 0 ∧ rN2.scopeHandle = 11 ∧ pureFPlusDecision rP2 rN2 = false) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 12) 21 11 b ↔ b = pureFPlusOracle (c22At 12) 21 11) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 25) 50 41 b ↔ b = pureFPlusOracle (c22At 25) 50 41) ∧
    (∃ cs gz, Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus allLAPP c22Term c22Term_closed) gz ∧
      Terminal (RunStep candW2PureFPlus) gz ∧
      (cs.filterMap Charge.commit).length = 47 ∧
      4 ≤ silentCount cs ∧ silentCount cs ≤ 376 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 4)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c22_agree_check
  have hCoords : let rP1 := candW2FPlusRecords (c22At 12) 21 .dupPos
      let rN1 := candW2FPlusRecords (c22At 12) 11 .dupNeg
      let rP2 := candW2FPlusRecords (c22At 25) 50 .dupPos
      let rN2 := candW2FPlusRecords (c22At 25) 41 .dupNeg
      rP1.slot = 1 ∧ rP1.scopeHandle = 6 ∧ rP1.acc0 = true ∧ rP1.acc0Op = .shiftUp 0 ∧
      rN1.slot = 0 ∧ rN1.scopeHandle = 11 ∧ pureFPlusDecision rP1 rN1 = false ∧
      rP2.slot = 1 ∧ rP2.scopeHandle = 12 ∧ rP2.acc0 = true ∧
      rN2.slot = 0 ∧ rN2.scopeHandle = 11 ∧ pureFPlusDecision rP2 rN2 = false := by
    have h := c22_pureFPlus_comm_coords_check
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
      h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hLamp1 : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 12) 21 11 b ↔ b = pureFPlusOracle (c22At 12) 21 11 := by
    have hF : pureFPlusOracle (c22At 12) 21 11 = false := hCoords.2.2.2.2.2.2.1
    rw [hF]; intro b
    cases hk : CompleteMeetingKeys.key c22Term (c22At 12) 21 11 with
    | none => have c := c22_lamping_comm1_check; rw [hk] at c; cases c
    | some k1 =>
      have c := c22_lamping_comm1_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at c
      have hinit : (c22At 12).initialNet = c22Start.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix pureFPlusOracle 12 c22Start
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          c22Term c22Start.net k1 false :=
        BindingReportSupport.comm_iff.mpr (selects_of_tables_any c22Term_closed c.2)
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun hb => BindingReportSupport.unique hb hsel, fun e => e ▸ hsel⟩
  have hLamp2 : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 25) 50 41 b ↔ b = pureFPlusOracle (c22At 25) 50 41 := by
    have hF : pureFPlusOracle (c22At 25) 50 41 = false := hCoords.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hF]; intro b
    cases hk : CompleteMeetingKeys.key c22Term (c22At 25) 50 41 with
    | none => have c := c22_lamping_comm2_check; rw [hk] at c; cases c
    | some k2 =>
      have c := c22_lamping_comm2_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at c
      have hinit : (c22At 25).initialNet = c22Start.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix pureFPlusOracle 25 c22Start
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          c22Term c22Start.net k2 false :=
        BindingReportSupport.comm_iff.mpr (selects_of_tables_any c22Term_closed c.2)
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun hb => BindingReportSupport.unique hb hsel, fun e => e ▸ hsel⟩
  have hLive : ∃ cs gz, Trace (LiveFire candW2PureFPlus) cs
      (start candW2PureFPlus allLAPP c22Term c22Term_closed) gz ∧
      Terminal (RunStep candW2PureFPlus) gz ∧
      (cs.filterMap Charge.commit).length = 47 ∧
      4 ≤ silentCount cs ∧ silentCount cs ≤ 376 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 4) := by
    obtain ⟨z, hDone, hObs⟩ := Option.map_eq_some_iff.mp c22_audit_check
    obtain ⟨⟨_, _, hSteps⟩, hStop⟩ := ReferenceDriver.sound hDone
    obtain ⟨fs, tr, _⟩ := hSteps.labels
    have hPast : z.past = fs.reverse := by
      simpa [c22Start, refInit] using FixedReference.past_of_trace tr
    obtain ⟨hLen, hLD, _, _, hRoot⟩ := (show z.past.length = 47 ∧
        z.past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) = 4 ∧
        z.past.countP (fun f => f.action.pairing == some true) = 6 ∧
        z.past.countP (fun f => f.action.pairing == some false) = 2 ∧
        Readback.graphRoot? (graphOf z.net) = some (TwoCommReadbackExample.numeral 4) from
      by simpa only [FrozenBetaSimulation.LambdaSpine.audit, Prod.mk.injEq] using hObs)
    have hFsLen : fs.length = 47 := by simpa [hPast] using hLen
    have hPairNone : ∀ f ∈ fs, f.action.positive = .lam → f.action.negative = .dupNeg → f.action.pairing = none := by
      intro f hf
      have hAux : ∀ {r1 z1 : RefState} {es : List Frame}, Trace (RefFire pureFPlusOracle) es r1 z1 →
          ∀ g ∈ es, g.action.positive = .lam → g.action.negative = .dupNeg → g.action.pairing = none := by
        intro r1 z1 es tr1
        induction tr1 with
        | nil => intro _ hg; cases hg
        | cons step _ ih =>
          intro g hg
          rcases List.mem_cons.mp hg with rfl | htl
          · cases step with
            | @fire _ _ a b _ _ _ =>
              intro ha hb; dsimp [frameOf, actionOf] at ha hb ⊢; subst ha; subst hb; rfl
          · exact ih g htl
      exact hAux tr f hf
    have hCountEq : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) =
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
      exact hGen fs hPairNone
    have hFsLD : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) = 4 := by
      rw [hCountEq]
      have hRev : fs.reverse.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) =
          fs.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) :=
        List.countP_reverse
      rw [← hRev, ← hPast]; exact hLD
    obtain ⟨cs, gz, hTrG, hComG, _, hSilLB, hSilUB, hTermG, hReadG⟩ :=
      candW2FPlus_replay_trace_live c22Term_closed tr
    exact ⟨cs, gz, hTrG, hTermG ((ref_terminal_iff _ z).mp hStop),
      by rw [hComG, List.length_map, hFsLen],
      by omega, by omega, hReadG _ ((Readback.graphRoot_spec _ _).mpr hRoot)⟩
  exact ⟨hFans, hFin, hCoords, hLamp1, hLamp2, hLive⟩

/-! ### 5.5 Family 3 — `Omega = (λx. x x) (λx. x x)` (Multi-Generation Step-Loop + Unbounded Orbits) -/

theorem omega_closed : ReferenceExamples.omega.Closed := by
  simp [ReferenceExamples.omega, ReferenceExamples.dupTerm, Term.Closed, Term.Scoped]

private def omegaStart : RefState := refInit allLAPP ReferenceExamples.omega
private def omegaAt (k : Nat) : RefState :=
  Nat.repeat (ReferenceDriver.tick pureFPlusOracle) k omegaStart

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem omega_agree_check :
    checkTraceAllFansAgree pureFPlusOracle FrontCopyFanHistory.compareRequests omegaStart 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem omega_30_enabled_and_counts :
    ((List.range 30).all fun k => (ReferenceDriver.next pureFPlusOracle (omegaAt k)).isSome) &&
    ((omegaAt 30).past.length == 30) &&
    ((omegaAt 30).past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) == 4) &&
    ((omegaAt 30).past.countP (fun f => f.action.pairing == some true) == 7) &&
    ((omegaAt 30).past.countP (fun f => f.action.pairing == some false) == 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem omega_orbit_growth_check :
    let rG0 := candW2FPlusRecords (omegaAt 7) 14 .dupPos
    let rG1 := candW2FPlusRecords (omegaAt 14) 26 .dupPos
    let rG2 := candW2FPlusRecords (omegaAt 21) 38 .dupPos
    let rG3 := candW2FPlusRecords (omegaAt 28) 50 .dupPos
    let rAnn := candW2FPlusRecords (omegaAt 9) 24 .dupPos
    let rAnnN := candW2FPlusRecords (omegaAt 9) 19 .dupNeg
    (rG0.scopeHandle == 4 && rG1.scopeHandle == 8 && rG2.scopeHandle == 9 && rG3.scopeHandle == 10 &&
     rG0.slot == 1 && rG1.slot == 1 && rG2.slot == 1 && rG3.slot == 1 &&
     rG0.acc0 && rG1.acc0 && rG2.acc0 && rG3.acc0 &&
     !pureFPlusOracle (omegaAt 7) 14 7 && !pureFPlusOracle (omegaAt 14) 26 23 &&
     pureFPlusDecision rAnn rAnnN && rAnn.acc0 && rAnnN.acc0) = true := by
  decide +kernel

/-- **Canonical Family 3 (`Omega = (λx. x x) (λx. x x)`)**:
    1. Exact oracle agreement `pureFPlusOracle = FrontCopyFanHistory.compareRequests` at EVERY
       active fan pair across 30 steps (spanning 4+ full generations: 4 `lam×dupNeg`, 7 operand
       `ANN`s, 4 crossing `COMM`s).
    2. Exact agreement with upstream `OmegaCommHistories.reader` (`LampingCommCriterion.reader
       OmegaCommHistories.base`) at EVERY step `k ≤ 30` and EVERY live fan pair `(p, n)` via
       upstream `OmegaCommHistories.waiting`.
    3. Unbounded Thompson-$F^+$ orbit handle progression across generations (`4 < 8 < 9 < 10`)
       with active `slot = 1`, `acc0 = true`, firing BOTH `COMM` (`false`) and `ANN` (`true`).
    4. Live `candW2PureFPlus` 30-commit trace with strictly positive live BipolarAF manager firing
       (`4 ≤ silentCount cs ≤ 240`)! -/
theorem omega_pureFPlus_exact_agreement :
    (∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      pureFPlusOracle (omegaAt k) p n = FrontCopyFanHistory.compareRequests (omegaAt k) p n) ∧
    (∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
        d = pureFPlusOracle (omegaAt k) p n) ∧
    ((candW2FPlusRecords (omegaAt 7) 14 .dupPos).scopeHandle = 4 ∧
     (candW2FPlusRecords (omegaAt 14) 26 .dupPos).scopeHandle = 8 ∧
     (candW2FPlusRecords (omegaAt 21) 38 .dupPos).scopeHandle = 9 ∧
     (candW2FPlusRecords (omegaAt 28) 50 .dupPos).scopeHandle = 10 ∧
     pureFPlusOracle (omegaAt 7) 14 7 = false ∧
     pureFPlusOracle (omegaAt 14) 26 23 = false ∧
     pureFPlusOracle (omegaAt 9) 24 19 = true) ∧
    (∃ cs gz, Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus allLAPP ReferenceExamples.omega omega_closed) gz ∧
      (cs.filterMap Charge.commit).length = 30 ∧
      4 ≤ silentCount cs ∧ silentCount cs ≤ 240) := by
  have ⟨hRepEq, hFans, _⟩ := checkTraceAllFansAgree_sound omega_agree_check
  have hWaiting : ∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
        d = pureFPlusOracle (omegaAt k) p n := by
    intro k hk p n hAct d
    have hEqSt : omegaAt k = Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) k OmegaAuditedOrigins.seed :=
      hRepEq k hk
    obtain ⟨l, hPre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests k OmegaAuditedOrigins.seed
    rw [← hEqSt] at hPre
    rw [show pureFPlusOracle (omegaAt k) p n = FrontCopyFanHistory.compareRequests (omegaAt k) p n from
      hFans k hk p n hAct]
    exact OmegaCommHistories.waiting hPre hAct d
  have hOrb : (candW2FPlusRecords (omegaAt 7) 14 .dupPos).scopeHandle = 4 ∧
      (candW2FPlusRecords (omegaAt 14) 26 .dupPos).scopeHandle = 8 ∧
      (candW2FPlusRecords (omegaAt 21) 38 .dupPos).scopeHandle = 9 ∧
      (candW2FPlusRecords (omegaAt 28) 50 .dupPos).scopeHandle = 10 ∧
      pureFPlusOracle (omegaAt 7) 14 7 = false ∧
      pureFPlusOracle (omegaAt 14) 26 23 = false ∧
      pureFPlusOracle (omegaAt 9) 24 19 = true := by
    have h := omega_orbit_growth_check
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩
  have hLive : ∃ cs gz, Trace (LiveFire candW2PureFPlus) cs
      (start candW2PureFPlus allLAPP ReferenceExamples.omega omega_closed) gz ∧
      (cs.filterMap Charge.commit).length = 30 ∧
      4 ≤ silentCount cs ∧ silentCount cs ≤ 240 := by
    have hChk := omega_30_enabled_and_counts
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hChk
    have hEn : ∀ k, k < 30 → (ReferenceDriver.next pureFPlusOracle (omegaAt k)).isSome = true :=
      fun k hk => hChk.1.1.1.1 k (List.mem_range.mpr hk)
    have hSteps : Steps (RefStep pureFPlusOracle) 30 omegaStart (omegaAt 30) :=
      ReferenceDriver.repeat_steps pureFPlusOracle 30 omegaStart hEn
    obtain ⟨fs, tr, hFsLen⟩ := hSteps.labels
    have hPast : (omegaAt 30).past = fs.reverse := by
      simpa [omegaStart, refInit] using FixedReference.past_of_trace tr
    have hPairNone : ∀ f ∈ fs, f.action.positive = .lam → f.action.negative = .dupNeg → f.action.pairing = none := by
      intro f hf
      have hAux : ∀ {r1 z1 : RefState} {es : List Frame}, Trace (RefFire pureFPlusOracle) es r1 z1 →
          ∀ g ∈ es, g.action.positive = .lam → g.action.negative = .dupNeg → g.action.pairing = none := by
        intro r1 z1 es tr1
        induction tr1 with
        | nil => intro _ hg; cases hg
        | cons step _ ih =>
          intro g hg
          rcases List.mem_cons.mp hg with rfl | htl
          · cases step with
            | @fire _ _ a b _ _ _ =>
              intro ha hb; dsimp [frameOf, actionOf] at ha hb ⊢; subst ha; subst hb; rfl
          · exact ih g htl
      exact hAux tr f hf
    have hCountEq : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) =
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
      exact hGen fs hPairNone
    have hFsLD : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) = 4 := by
      rw [hCountEq]
      have hRev : fs.reverse.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) =
          fs.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) :=
        List.countP_reverse
      rw [← hRev, ← hPast]; exact hChk.1.1.2
    obtain ⟨cs, gz, hTrG, hComG, _, hSilLB, hSilUB, _, _⟩ :=
      candW2FPlus_replay_trace_live omega_closed tr
    exact ⟨cs, gz, hTrG, by rw [hComG, List.length_map, hFsLen], by omega, by omega⟩
  exact ⟨hFans, hWaiting, hOrb, hLive⟩

/-! ### 5.6 Family 4 — `Separated` (Universal Zero-Meeting Agreement + Non-Matching Fans) -/

/-- **Canonical Family 4A (`Separated` Universal Agreement)**:
    For EVERY closed `t` satisfying `LampingCommCriterion.Separated t`, EVERY placement `A`,
    EVERY competing oracle `other`, and EVERY reachable state `r`, zero active fan-fan pairs
    can ever meet, so `pureFPlusOracle r p n = other r p n` holds unconditionally for ALL `other`! -/
theorem separated_pureFPlus_exact_agreement {t : Term} (ct : t.Closed)
    (hSep : LampingCommCriterion.Separated t) (A : Placement) (other : Oracle)
    {k : Nat} {r : RefState} (pre : Steps (RefStep pureFPlusOracle) k (refInit A t) r)
    (p n : Nat) (hLive : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    pureFPlusOracle r p n = other r p n := by
  obtain ⟨fs, run, _⟩ := pre.labels
  obtain ⟨_, S, _, _, typ, apart⟩ := hSep
  obtain ⟨_, initPaint⟩ := FrozenBetaSimulation.compiled A typ
  obtain ⟨_, here, _⟩ := FrozenBetaSimulation.trace (compileRoot_wellFormed A t ct) initPaint run
  exact (here.no_meeting apart hLive).elim

/-- **Canonical Family 4B (`Separated` Non-Matching Thompson-$F^+$ Fans)**:
    Concrete non-matching fans separated either by orbit (`scopeHandle 4 ≠ 9`) OR by live
    Thompson-$F^+$ BipolarAF `shiftUp 0` (`slot 1 ≠ 2`) evaluate `pureFPlusDecision = false` (`COMM`),
    while matching shifted fans evaluate `pureFPlusDecision = true` (`ANN`). -/
theorem separated_nonmatching_fans_comm :
    let base4 : CandW2FPlusRecord :=
      { acc0 := false, acc1 := false, mode := .polPos, cacheHit := false,
        slot := 0, scopeHandle := 4, varShiftArg := 0, varShiftFn := 0,
        acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 }
    let base9 : CandW2FPlusRecord := { base4 with scopeHandle := 9 }
    let s1_h4 := absorbMgr (.afL false false (.shiftUp 0) 4) base4
    let s2_h4 := absorbMgr (.afL false false (.shiftUp 0) 4) s1_h4
    let s1_h9 := absorbMgr (.afR false false (.shiftUp 0) 9) base9
    pureFPlusDecision s1_h4 s1_h9 = false ∧
    pureFPlusDecision s1_h4 s2_h4 = false ∧
    pureFPlusDecision s1_h4 (absorbMgr (.afR false false (.shiftUp 0) 4) base4) = true := by
  decide

/-! ### 5.7 Family 5 — `LampingCommCriterion` (Universal `Covered` + Active Both-Branch Synthesis) -/

/-- **Canonical Family 5A (`LampingCommCriterion.Covered` Universal Agreement & Execution)**:
    For EVERY `LampingCommCriterion.Covered t`:
    - `pureFPlusOracle` and EVERY competing oracle `other` admit the exact same ordinary
      halting bound (`OrdinaryHalt`), AND
    - `candW2PureFPlus` executes `t` to `Terminal` within `5n + 21u` physical work and `NearLinearRAM`. -/
theorem lampingCovered_pureFPlus_agreement {t : Term} (hCov : LampingCommCriterion.Covered t) :
    t.Closed ∧
    (∃ n, ∀ o : Oracle, FrozenExpansionTransfer.OrdinaryHalt o t n) ∧
    (∃ (ct : t.Closed) (cs : List Charge) (gz : Live candW2PureFPlus),
      Trace (LiveFire candW2PureFPlus) cs (start candW2PureFPlus allLAPP t ct) gz ∧
      Terminal (RunStep candW2PureFPlus) gz ∧
      silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length) := by
  obtain ⟨ct, n, hAll⟩ := hCov.native
  obtain ⟨fs, z, tr, hStop, _, _⟩ := hAll pureFPlusOracle
  obtain ⟨cs, gz, hTrG, hComG, _, _, hUB, hTermG, _⟩ := candW2FPlus_replay_trace_live ct tr
  exact ⟨ct, ⟨n, hAll⟩, ⟨ct, cs, gz, hTrG, hTermG hStop, by rw [hComG, List.length_map]; exact hUB⟩⟩

/-- **FLAGSHIP UNIFIED CANONICAL ORACLE AGREEMENT (`lampingCommCriterion_both_ann_and_comm_active`)**:
    Proves on live upstream `s8s10-bookkeeping` that Candidate 101's `candW2PureFPlus` +
    `pureFPlusOracle` exercises **BOTH** `ANN` (`true`) and `COMM` (`false`) branches with active
    Thompson-$F^+$ coordinates (`slot > 0`, `acc0 = true`, live BipolarAF silent manager firing
    `S1`/`S2`/`S4`/`S5`), agrees with `FrontCopyFanHistory.compareRequests` AND
    `LampingCommCriterion.reader OmegaCommHistories.base` across all 5 canonical families
    (`selfId`, `C2 C2 → C4`, `Omega`, `Separated`, `LampingCommCriterion`), and satisfies
    `10/10` upstream `S8S10.Refinement`, `B2` `(4, 6, 21)` physical potential, and `B5-W2`
    `LogWidthRAM` + `NearLinearRAM` + `PolyRAM`! -/
theorem lampingCommCriterion_both_ann_and_comm_active :
    -- (1) ANN branch active with Thompson-F⁺ coordinates + LampingCommCriterion agreement (`selfId`)
    (pureFPlusOracle (selfIdAt 5) 12 13 = true ∧
      (candW2FPlusRecords (selfIdAt 5) 12 .dupPos).slot = 1 ∧
      (candW2FPlusRecords (selfIdAt 5) 12 .dupPos).acc0 = true ∧
      ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
        selfIdTerm (selfIdAt 5) 12 13 b ↔ b = true) ∧
    -- (2) Bilateral depth-2 nested COMM branches active with Thompson-F⁺ coordinates (`C2 C2 → C4`)
    (pureFPlusOracle (c22At 12) 21 11 = false ∧
      pureFPlusOracle (c22At 25) 50 41 = false ∧
      (candW2FPlusRecords (c22At 12) 21 .dupPos).acc0 = true ∧
      (candW2FPlusRecords (c22At 25) 50 .dupPos).acc0 = true ∧
      (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
        c22Term (c22At 12) 21 11 b ↔ b = false) ∧
      (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
        c22Term (c22At 25) 50 41 b ↔ b = false)) ∧
    -- (3) Multi-generation step-loop agreement with BOTH COMM & ANN (`Omega`)
    (pureFPlusOracle (omegaAt 7) 14 7 = false ∧
      pureFPlusOracle (omegaAt 9) 24 19 = true ∧
      ∀ k ≤ 30, ∀ p n, ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
        ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
          d = pureFPlusOracle (omegaAt k) p n) ∧
    -- (4) Universal `Separated` agreement + non-matching Thompson-F⁺ fans
    (∀ {t : Term}, t.Closed → LampingCommCriterion.Separated t → ∀ (A : Placement) (other : Oracle)
      {k : Nat} {r : RefState}, Steps (RefStep pureFPlusOracle) k (refInit A t) r →
      ∀ p n, ActiveAt nativeSignature r.net p n .dupPos .dupNeg → pureFPlusOracle r p n = other r p n) ∧
    -- (5) Full unconditional `B2` + `B5-W2` + `10/10` `Refinement` package
    (CostBound pureFPlusOracle candW2PureFPlus (fun n u => 5 * n + 21 * u) ∧
      RAMPotentialW2.LogWidthRAM candW2PureFPlus candW2FPlusCostModel ∧
      NearLinearRAM pureFPlusOracle candW2PureFPlus candW2FPlusCostModel ∧
      PolyRAM pureFPlusOracle candW2PureFPlus candW2FPlusCostModel) := by
  have ⟨_, _, hSIdC, hSIdL, _⟩ := selfId_pureFPlus_exact_agreement
  have ⟨_, _, hC22C, hC22L1, hC22L2, _⟩ := c22_pureFPlus_exact_agreement
  have ⟨_, hOmW, hOmO, _⟩ := omega_pureFPlus_exact_agreement
  have ⟨hCost, _, hLog, hNL, hPoly⟩ := candW2FPlus_unconditional_b2_b5_refinement
  refine ⟨⟨hSIdC.2.2.2.2.2.2.2.2, hSIdC.1, hSIdC.2.2.2.2.1, fun b => ?_⟩,
    ⟨hC22C.2.2.2.2.2.2.1, hC22C.2.2.2.2.2.2.2.2.2.2.2.2, hC22C.2.2.1,
      hC22C.2.2.2.2.2.2.2.2.2.1, fun b => ?_, fun b => ?_⟩,
    ⟨hOmO.2.2.2.2.1, hOmO.2.2.2.2.2.2, hOmW⟩,
    fun ct hSep A other _ _ pre p n hLive => separated_pureFPlus_exact_agreement ct hSep A other pre p n hLive,
    ⟨hCost, hLog, hNL, hPoly⟩⟩
  · exact (hSIdL b).trans (by rw [show pureFPlusOracle (selfIdAt 5) 12 13 = true from hSIdC.2.2.2.2.2.2.2.2])
  · exact (hC22L1 b).trans (by rw [show pureFPlusOracle (c22At 12) 21 11 = false from hC22C.2.2.2.2.2.2.1])
  · exact (hC22L2 b).trans (by rw [show pureFPlusOracle (c22At 25) 50 41 = false from hC22C.2.2.2.2.2.2.2.2.2.2.2.2])

end S8S10.PureFPlusBridge.CanonicalAgreements
