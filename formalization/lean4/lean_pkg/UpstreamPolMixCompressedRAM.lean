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
    SPRINT 32 TRACK 32I — LIVE UPSTREAM COMPRESSED-STACK `POL_MIX`
    UNCONDITIONAL `LogWidthRAM` & `NearLinearRAM (c = 1)` UPGRADE
    Candidate 101 (`s8s10-cdd101`) → `s8s10-bookkeeping` (Read-Only Upstream)
    ============================================================================

    Directly closes Sprint 31 Track 31G's #2 explicit open frontier
    (`sprint_31/07_upstream_polmix_bisim/UpstreamPolMixOracleBisim.lean`, READ-ONLY)
    against LIVE upstream `s8s10-bookkeeping` + `lamping` `.olean`s in Lean 4.24.0:

    1. Replaces explicit raw `stk : List Bool` inside every `DUP` cell with a single
       `O(log(2 + n + u))`-bit canonical persistent DAG handle `stkHandle : Nat`
       (`CandW2CompressedPolMixRecord`), backed by a Canonical Run-Length-Compressed
       Hash-Consed `BitStackDAG` (`StackArena`: `empty | consTrue parent | falseRun lenM1 parent`)
       and exact decoder `decodeStk : StackArena → Nat → List Bool`.
    2. Proves exact canonicality (`decodeStk_stripOnes`), exact handle injectivity
       (`decodeStk_inj : decodeStk a h₁ = decodeStk a h₂ ↔ h₁ = h₂`), persistence
       (`decodeStk_of_prefix`), and `O(1)` arena growth (`≤ 2` nodes per `PolMixOp`,
       `≤ 4` nodes per commit frame → `arena.nodes.length ≤ 2 + 4 * u` EVEN WHEN
       `decodeStk` has length `Θ(n · u)`!).
    3. Proves ALL of the following directly against live upstream `S8S10` + `Lamping`:
       - **`10 / 10` Upstream `S8S10.Refinement`** (`candW2CompPolMix_full_refinement_10_of_10`)
         with live BipolarAF manager firing & silent draining;
       - **`B2 (4, 6, 21)` Prefix Cost Certificate** (`candW2CompPolMix_prefixCert`,
         `5n + 21u`, `silentCount ≤ 8u ≤ 14u`, unique minimality `(4, 6, 21)`);
       - **UNCONDITIONAL `B5-W2` `LogWidthRAM` AND `NearLinearRAM` (`c = 1`, `O((n+u) log(n+u))`)**
         (`candW2CompPolMix_logWidthRAM`, `candW2CompPolMix_nearLinearRAM`) — strictly upgrading
         Track 31G from cubic `PolyRAM (k = 3)` to unconditional `NearLinearRAM (c = 1)`,
         PLUS **Uniform-Constant (`c_w = 315, C = 23940, c = 1`) Online Arena-Backed Replay**
         including full `StackArena` bit-storage cost;
       - **Exact Universal Semantic Equivalence with Track 31G's `polMixOracle`**
         (`compPolMix_eq_polMix_oracle : compPolMixOracle = Ref31G.polMixOracle31G`) + preserved
         exact agreements on `C2 C2 → C4` (47 commits), `C2 C3 → C9` (89 commits), `C3 C2 → C8`
         (114 commits, `maxStk = 4`), `Omega` (30 commits, `len 1 → 4` under `scopeHandle = 7`
         with `O(log u)` handle width!), `selfId`, `Separated`, `LampingCommCriterion.Covered`.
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

private theorem compRecords_equiv_31G (r : RefState) :
    let st := candW2CompRecords r
    st.1.WellFormed ∧
    st.1.nodes.length ≤ 2 + 4 * r.past.length ∧
    (∀ id tag, RecordEquiv st.1 (st.2 id tag) (records31G r id tag)) := by
  have h := candW2CompHistory_equiv_31G (refInitialNet r) r.past
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem compPolMixOracle_eq_decision (r : RefState) (i j : Nat) :
    compPolMixOracle r i j =
      compPolMixDecision ((candW2CompRecords r).2 i .dupPos) ((candW2CompRecords r).2 j .dupNeg) := by
  unfold compPolMixOracle
  cases candW2CompRecords r
  rfl

private theorem candW2CompRecords_prefixOf_tick (r : RefState) :
    (candW2CompRecords r).1.PrefixOf
      (candW2CompRecords (ReferenceDriver.tick compPolMixOracle r)).1 := by
  unfold ReferenceDriver.tick
  cases hN : ReferenceDriver.next compPolMixOracle r with
  | none => exact StackArena.prefixOf_refl _
  | some s' =>
    have hStep := ReferenceDriver.next_step hN
    rcases hStep with ⟨e, hFire⟩
    have hInit : refInitialNet s' = refInitialNet r := refInitialNet_step hFire
    have hPast : s'.past = e :: r.past := by
      cases hFire; rfl
    unfold candW2CompRecords
    dsimp only [Option.getD]
    rw [hInit, hPast]
    have hEq := candW2CompHistory_equiv_31G (refInitialNet r) r.past
    let st := candW2CompHistory (refInitialNet r) r.past
    have eqA := hEq.2.2.1 e.positiveId e.action.positive
    have eqB := hEq.2.2.1 e.negativeId e.action.negative
    exact (advanceArenaForFrame_spec hEq.1 e.action.positive e.action.negative
      (compPolMixDecision (st.2 e.positiveId e.action.positive) (st.2 e.negativeId e.action.negative))
      eqA.stkValid eqB.stkValid).2.1

private def c22Start : RefState := refInit allLAPP c22Term
private def c22At (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick compPolMixOracle) k c22Start
private def c22At31 (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle31G) k c22Start
private theorem c22At_eq (k : Nat) : c22At k = c22At31 k := by
  simp only [c22At, c22At31, compPolMix_eq_polMix_oracle]

private def c23Start : RefState := refInit allLAPP c23Term
private def c23At (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick compPolMixOracle) k c23Start
private def c23At31 (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle31G) k c23Start
private theorem c23At_eq (k : Nat) : c23At k = c23At31 k := by
  simp only [c23At, c23At31, compPolMix_eq_polMix_oracle]

private def c32Start : RefState := refInit allLAPP c32Term
private def c32At (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick compPolMixOracle) k c32Start
private def c32At31 (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle31G) k c32Start
private theorem c32At_eq (k : Nat) : c32At k = c32At31 k := by
  simp only [c32At, c32At31, compPolMix_eq_polMix_oracle]

private def selfIdStart : RefState := refInit allLAPP selfIdTerm
private def selfIdAt (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick compPolMixOracle) k selfIdStart
private def selfIdAt31 (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle31G) k selfIdStart
private theorem selfIdAt_eq (k : Nat) : selfIdAt k = selfIdAt31 k := by
  simp only [selfIdAt, selfIdAt31, compPolMix_eq_polMix_oracle]

private def omegaStart : RefState := refInit allLAPP ReferenceExamples.omega
private def omegaAt (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick compPolMixOracle) k omegaStart
private def omegaAt31 (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle31G) k omegaStart
private theorem omegaAt_eq (k : Nat) : omegaAt k = omegaAt31 k := by
  simp only [omegaAt, omegaAt31, compPolMix_eq_polMix_oracle]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_agree_check31 :
    checkTraceAllFansAgree polMixOracle31G FrontCopyFanHistory.compareRequests c22Start 50 = true := by
  decide +kernel

private theorem c22_agree_check :
    checkTraceAllFansAgree compPolMixOracle FrontCopyFanHistory.compareRequests c22Start 50 = true := by
  rw [compPolMix_eq_polMix_oracle]; exact c22_agree_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_audit_check31 :
    (ReferenceDriver.finish? polMixOracle31G 50 c22Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (47, 4, 6, 2, some (TwoCommReadbackExample.numeral 4)) := by
  decide +kernel

private theorem c22_audit_check :
    (ReferenceDriver.finish? compPolMixOracle 50 c22Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (47, 4, 6, 2, some (TwoCommReadbackExample.numeral 4)) := by
  rw [compPolMix_eq_polMix_oracle]; exact c22_audit_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_coords_check31 :
    let rMid := records31G (c22At31 16) 45 .dupNeg
    let rP2  := records31G (c22At31 25) 50 .dupPos
    let rN2  := records31G (c22At31 25) 41 .dupNeg
    (rMid.slot == 0 && stripOnes rMid.stk == [true, false, false] &&
     rP2.scopeHandle == 11 && rN2.scopeHandle == 11 &&
     rP2.slot == 1 && rN2.slot == 1 &&
     stripOnes rP2.stk == [false, false] &&
     stripOnes rN2.stk == [true, false] &&
     !polMixDecision31G rP2 rN2) = true := by
  decide +kernel

/-- **Benchmark 1 (`C2 C2 → C4`, 47 Commits, Compressed `NearLinearRAM (c = 1)` Upgrade)**:
    Exact `compPolMixOracle = polMixOracle31G = FrontCopyFanHistory.compareRequests` across ALL
    47 commits, compressed handle separation at step 25 `(50, 41)` (same `(h=11, slot=1)`,
    distinct `O(log u)`-bit `stkHandle`s decoding to `[0,0]` vs `[1,0]`), AND live compressed
    measured replay to `Terminal` reading back `numeral 4` with **UNIFORM `c_w = 300` `LogWidthRAM`**
    and **UNIFORM `C = 22800, c = 1` `NearLinearRAM`**! -/
theorem c22_compPolMix_exact_agreement :
    (∀ k ≤ 50, ∀ p n,
      ActiveAt nativeSignature (c22At k).net p n .dupPos .dupNeg →
      compPolMixOracle (c22At k) p n = FrontCopyFanHistory.compareRequests (c22At k) p n) ∧
    ReferenceDriver.finish? compPolMixOracle 50 c22Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 50 c22Start ∧
    (let st16 := candW2CompRecords (c22At 16)
     let st25 := candW2CompRecords (c22At 25)
     let rMid := st16.2 45 .dupNeg
     let rP2  := st25.2 50 .dupPos
     let rN2  := st25.2 41 .dupNeg
     rMid.slot = 0 ∧ decodeStk st16.1 rMid.stkHandle = [true, false, false] ∧
     rP2.scopeHandle = 11 ∧ rN2.scopeHandle = 11 ∧ rP2.slot = 1 ∧ rN2.slot = 1 ∧
     rP2.stkHandle ≠ rN2.stkHandle ∧
     decodeStk st25.1 rP2.stkHandle = [false, false] ∧ decodeStk st25.1 rN2.stkHandle = [true, false] ∧
     compPolMixDecision rP2 rN2 = false) ∧
    (∃ (arena : StackArena) (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      arena.WellFormed ∧ arena.nodes.length ≤ 2 + 4 * 47 ∧
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) allLAPP c22Term c22Term_closed) gz ∧
      Terminal (RunStep (candW2CompPolMix arena)) gz ∧
      (hcs.filterMap fun e => e.base.commit).length = 47 ∧
      6 ≤ silentCount (hcs.map HardwareCharge.base) ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 376 ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP c22Term)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot allLAPP c22Term).nodes.length + 47) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP c22Term))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP c22Term)) hcs ≤
        nearLinearBound 22800 1 (compileRoot allLAPP c22Term).nodes.length 47 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 4)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c22_agree_check
  have hC := c22_coords_check31
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
  rw [← c22At_eq 16, ← c22At_eq 25] at hC
  have ⟨_, _, eq16⟩ := compRecords_equiv_31G (c22At 16)
  have ⟨wf25, _, eq25⟩ := compRecords_equiv_31G (c22At 25)
  have eMid := eq16 45 .dupNeg
  have eP2  := eq25 50 .dupPos
  have eN2  := eq25 41 .dupNeg
  have hDecP2 : decodeStk (candW2CompRecords (c22At 25)).1 ((candW2CompRecords (c22At 25)).2 50 .dupPos).stkHandle = [false, false] :=
    eP2.stkDecode.trans hC.1.1.2
  have hDecN2 : decodeStk (candW2CompRecords (c22At 25)).1 ((candW2CompRecords (c22At 25)).2 41 .dupNeg).stkHandle = [true, false] :=
    eN2.stkDecode.trans hC.1.2
  have hNeH : ((candW2CompRecords (c22At 25)).2 50 .dupPos).stkHandle ≠
      ((candW2CompRecords (c22At 25)).2 41 .dupNeg).stkHandle := by
    intro heq
    have h1 := congrArg (decodeStk (candW2CompRecords (c22At 25)).1) heq
    rw [hDecP2, hDecN2] at h1; cases h1
  exact ⟨hFans, hFin,
    ⟨eMid.slot.trans hC.1.1.1.1.1.1.1.1,
     eMid.stkDecode.trans hC.1.1.1.1.1.1.1.2,
     eP2.scopeHandle.trans hC.1.1.1.1.1.1.2,
     eN2.scopeHandle.trans hC.1.1.1.1.1.2,
     eP2.slot.trans hC.1.1.1.1.2,
     eN2.slot.trans hC.1.1.1.2,
     hNeH, hDecP2, hDecN2,
     (RecordEquiv.decision_eq wf25 eP2 eN2).trans hC.2⟩,
    live_compressed_replay_of_audit c22Term_closed c22_audit_check⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c23_agree_check31 :
    checkTraceAllFansAgree polMixOracle31G FrontCopyFanHistory.compareRequests c23Start 92 = true := by
  decide +kernel

private theorem c23_agree_check :
    checkTraceAllFansAgree compPolMixOracle FrontCopyFanHistory.compareRequests c23Start 92 = true := by
  rw [compPolMix_eq_polMix_oracle]; exact c23_agree_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c23_audit_check31 :
    (ReferenceDriver.finish? polMixOracle31G 92 c23Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (89, 6, 12, 6, some (TwoCommReadbackExample.numeral 9)) := by
  decide +kernel

private theorem c23_audit_check :
    (ReferenceDriver.finish? compPolMixOracle 92 c23Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (89, 6, 12, 6, some (TwoCommReadbackExample.numeral 9)) := by
  rw [compPolMix_eq_polMix_oracle]; exact c23_audit_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c23_coords_check31 :
    let rP := records31G (c23At31 42) 113 .dupPos
    let rN := records31G (c23At31 42) 109 .dupNeg
    (rP.scopeHandle == 13 && rN.scopeHandle == 13 &&
     rP.slot == 1 && rN.slot == 1 &&
     stripOnes rP.stk == [false, false] &&
     stripOnes rN.stk == [true, true, false] &&
     !polMixDecision31G rP rN) = true := by
  decide +kernel

/-- **Benchmark 2 (`C2 C3 → C9`, 89 Commits, `maxStk = 3`, Compressed `NearLinearRAM (c = 1)` Upgrade)** -/
theorem c23_compPolMix_exact_agreement :
    (∀ k ≤ 92, ∀ p n,
      ActiveAt nativeSignature (c23At k).net p n .dupPos .dupNeg →
      compPolMixOracle (c23At k) p n = FrontCopyFanHistory.compareRequests (c23At k) p n) ∧
    ReferenceDriver.finish? compPolMixOracle 92 c23Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 92 c23Start ∧
    (let st42 := candW2CompRecords (c23At 42)
     let rP := st42.2 113 .dupPos
     let rN := st42.2 109 .dupNeg
     rP.scopeHandle = 13 ∧ rN.scopeHandle = 13 ∧ rP.slot = 1 ∧ rN.slot = 1 ∧
     rP.stkHandle ≠ rN.stkHandle ∧
     decodeStk st42.1 rP.stkHandle = [false, false] ∧ decodeStk st42.1 rN.stkHandle = [true, true, false] ∧
     compPolMixDecision rP rN = false) ∧
    (∃ (arena : StackArena) (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      arena.WellFormed ∧ arena.nodes.length ≤ 2 + 4 * 89 ∧
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) allLAPP c23Term c23Term_closed) gz ∧
      Terminal (RunStep (candW2CompPolMix arena)) gz ∧
      (hcs.filterMap fun e => e.base.commit).length = 89 ∧
      12 ≤ silentCount (hcs.map HardwareCharge.base) ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 712 ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP c23Term)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot allLAPP c23Term).nodes.length + 89) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP c23Term))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP c23Term)) hcs ≤
        nearLinearBound 22800 1 (compileRoot allLAPP c23Term).nodes.length 89 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 9)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c23_agree_check
  have hC := c23_coords_check31
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
  rw [← c23At_eq 42] at hC
  have ⟨wf42, _, eq42⟩ := compRecords_equiv_31G (c23At 42)
  have eP := eq42 113 .dupPos
  have eN := eq42 109 .dupNeg
  have hDecP : decodeStk (candW2CompRecords (c23At 42)).1 ((candW2CompRecords (c23At 42)).2 113 .dupPos).stkHandle = [false, false] :=
    eP.stkDecode.trans hC.1.1.2
  have hDecN : decodeStk (candW2CompRecords (c23At 42)).1 ((candW2CompRecords (c23At 42)).2 109 .dupNeg).stkHandle = [true, true, false] :=
    eN.stkDecode.trans hC.1.2
  have hNeH : ((candW2CompRecords (c23At 42)).2 113 .dupPos).stkHandle ≠
      ((candW2CompRecords (c23At 42)).2 109 .dupNeg).stkHandle := by
    intro heq
    have h1 := congrArg (decodeStk (candW2CompRecords (c23At 42)).1) heq
    rw [hDecP, hDecN] at h1; cases h1
  exact ⟨hFans, hFin,
    ⟨eP.scopeHandle.trans hC.1.1.1.1.1.1,
     eN.scopeHandle.trans hC.1.1.1.1.1.2,
     eP.slot.trans hC.1.1.1.1.2,
     eN.slot.trans hC.1.1.1.2,
     hNeH, hDecP, hDecN,
     (RecordEquiv.decision_eq wf42 eP eN).trans hC.2⟩,
    live_compressed_replay_of_audit c23Term_closed c23_audit_check⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c32_agree_check31 :
    checkTraceAllFansAgree polMixOracle31G FrontCopyFanHistory.compareRequests c32Start 118 = true := by
  decide +kernel

private theorem c32_agree_check :
    checkTraceAllFansAgree compPolMixOracle FrontCopyFanHistory.compareRequests c32Start 118 = true := by
  rw [compPolMix_eq_polMix_oracle]; exact c32_agree_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c32_audit_check31 :
    (ReferenceDriver.finish? polMixOracle31G 118 c32Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (114, 12, 18, 6, some (TwoCommReadbackExample.numeral 8)) := by
  decide +kernel

private theorem c32_audit_check :
    (ReferenceDriver.finish? compPolMixOracle 118 c32Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (114, 12, 18, 6, some (TwoCommReadbackExample.numeral 8)) := by
  rw [compPolMix_eq_polMix_oracle]; exact c32_audit_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c32_coords_check31 :
    let rP2 := records31G (c32At31 92) 176 .dupPos
    let rN2 := records31G (c32At31 92) 133 .dupNeg
    let rAP := records31G (c32At31 93) 195 .dupPos
    let rAN := records31G (c32At31 93) 191 .dupNeg
    (rP2.scopeHandle == 13 && rN2.scopeHandle == 13 &&
     rP2.slot == 1 && rN2.slot == 1 &&
     stripOnes rP2.stk == [true, false, true, false] &&
     stripOnes rN2.stk == [true, true, true, false] &&
     !polMixDecision31G rP2 rN2 &&
     stripOnes rAP.stk == [true, false, true, false] &&
     stripOnes rAN.stk == [true, false, true, false] &&
     polMixDecision31G rAP rAN) = true := by
  decide +kernel

/-- **Benchmark 3 (`C3 C2 → C8`, 114 Commits, `maxStk = 4`, Compressed `NearLinearRAM (c = 1)` Upgrade)** -/
theorem c32_compPolMix_exact_agreement :
    (∀ k ≤ 118, ∀ p n,
      ActiveAt nativeSignature (c32At k).net p n .dupPos .dupNeg →
      compPolMixOracle (c32At k) p n = FrontCopyFanHistory.compareRequests (c32At k) p n) ∧
    ReferenceDriver.finish? compPolMixOracle 118 c32Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 118 c32Start ∧
    (let st92 := candW2CompRecords (c32At 92)
     let st93 := candW2CompRecords (c32At 93)
     let rP2 := st92.2 176 .dupPos
     let rN2 := st92.2 133 .dupNeg
     let rAP := st93.2 195 .dupPos
     let rAN := st93.2 191 .dupNeg
     rP2.scopeHandle = 13 ∧ rN2.scopeHandle = 13 ∧ rP2.slot = 1 ∧ rN2.slot = 1 ∧
     rP2.stkHandle ≠ rN2.stkHandle ∧
     decodeStk st92.1 rP2.stkHandle = [true, false, true, false] ∧
     decodeStk st92.1 rN2.stkHandle = [true, true, true, false] ∧
     compPolMixDecision rP2 rN2 = false ∧
     rAP.stkHandle = rAN.stkHandle ∧ compPolMixDecision rAP rAN = true) ∧
    (∃ (arena : StackArena) (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      arena.WellFormed ∧ arena.nodes.length ≤ 2 + 4 * 114 ∧
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) allLAPP c32Term c32Term_closed) gz ∧
      Terminal (RunStep (candW2CompPolMix arena)) gz ∧
      (hcs.filterMap fun e => e.base.commit).length = 114 ∧
      18 ≤ silentCount (hcs.map HardwareCharge.base) ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 912 ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP c32Term)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot allLAPP c32Term).nodes.length + 114) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP c32Term))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP c32Term)) hcs ≤
        nearLinearBound 22800 1 (compileRoot allLAPP c32Term).nodes.length 114 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 8)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c32_agree_check
  have hC := c32_coords_check31
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
  rw [← c32At_eq 92, ← c32At_eq 93] at hC
  have ⟨wf92, _, eq92⟩ := compRecords_equiv_31G (c32At 92)
  have ⟨wf93, _, eq93⟩ := compRecords_equiv_31G (c32At 93)
  have eP2 := eq92 176 .dupPos
  have eN2 := eq92 133 .dupNeg
  have eAP := eq93 195 .dupPos
  have eAN := eq93 191 .dupNeg
  have hDecP2 : decodeStk (candW2CompRecords (c32At 92)).1 ((candW2CompRecords (c32At 92)).2 176 .dupPos).stkHandle = [true, false, true, false] :=
    eP2.stkDecode.trans hC.1.1.1.1.1.2
  have hDecN2 : decodeStk (candW2CompRecords (c32At 92)).1 ((candW2CompRecords (c32At 92)).2 133 .dupNeg).stkHandle = [true, true, true, false] :=
    eN2.stkDecode.trans hC.1.1.1.1.2
  have hNeH : ((candW2CompRecords (c32At 92)).2 176 .dupPos).stkHandle ≠
      ((candW2CompRecords (c32At 92)).2 133 .dupNeg).stkHandle := by
    intro heq
    have h1 := congrArg (decodeStk (candW2CompRecords (c32At 92)).1) heq
    rw [hDecP2, hDecN2] at h1; cases h1
  have hEqH : ((candW2CompRecords (c32At 93)).2 195 .dupPos).stkHandle =
      ((candW2CompRecords (c32At 93)).2 191 .dupNeg).stkHandle := by
    exact (decodeStk_inj wf93 eAP.stkValid eAN.stkValid).mp
      ((eAP.stkDecode.trans hC.1.1.2).trans (eAN.stkDecode.trans hC.1.2).symm)
  exact ⟨hFans, hFin,
    ⟨eP2.scopeHandle.trans hC.1.1.1.1.1.1.1.1.1,
     eN2.scopeHandle.trans hC.1.1.1.1.1.1.1.1.2,
     eP2.slot.trans hC.1.1.1.1.1.1.1.2,
     eN2.slot.trans hC.1.1.1.1.1.1.2,
     hNeH, hDecP2, hDecN2,
     (RecordEquiv.decision_eq wf92 eP2 eN2).trans hC.1.1.1.2,
     hEqH,
     (RecordEquiv.decision_eq wf93 eAP eAN).trans hC.2⟩,
    live_compressed_replay_of_audit c32Term_closed c32_audit_check⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem omega_agree_check31 :
    checkTraceAllFansAgree polMixOracle31G FrontCopyFanHistory.compareRequests omegaStart 30 = true := by
  decide +kernel

private theorem omega_agree_check :
    checkTraceAllFansAgree compPolMixOracle FrontCopyFanHistory.compareRequests omegaStart 30 = true := by
  rw [compPolMix_eq_polMix_oracle]; exact omega_agree_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem omega_growth_check31 :
    let r7  := records31G (omegaAt31 7) 14 .dupPos
    let r14 := records31G (omegaAt31 14) 26 .dupPos
    let r21 := records31G (omegaAt31 21) 38 .dupPos
    let r28 := records31G (omegaAt31 28) 50 .dupPos
    (r14.scopeHandle == 7 &&
     r21.scopeHandle == 7 &&
     r28.scopeHandle == 7 &&
     stripOnes r7.stk == [false] &&
     stripOnes r14.stk == [false, false] &&
     stripOnes r21.stk == [false, true, false] &&
     stripOnes r28.stk == [false, true, true, false] &&
     (omegaAt31 30).past.length == 30) = true := by
  decide +kernel

/-- **Benchmark 4 (`Omega`, 30 Commits, Unbounded Dynamic `stk` Growth under Fixed `scopeHandle = 7`
    with Strictly `O(log u)` Handle Width!)**:
    Proves exact agreement with BOTH `FrontCopyFanHistory.compareRequests` AND
    `OmegaCommHistories.reader`, with decoded `stk` growing `len 1 → 2 → 3 → 4` under fixed
    `scopeHandle = 7` (generations at steps `14, 21, 28`) while `stkHandle < arena.nodes.length ≤ 2 + 4 * 30`
    (`O(log u)` handle width)! -/
theorem omega_compPolMix_exact_agreement :
    (∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      compPolMixOracle (omegaAt k) p n = FrontCopyFanHistory.compareRequests (omegaAt k) p n) ∧
    (∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
        d = compPolMixOracle (omegaAt k) p n) ∧
    (let st7  := candW2CompRecords (omegaAt 7)
     let st14 := candW2CompRecords (omegaAt 14)
     let st21 := candW2CompRecords (omegaAt 21)
     let st28 := candW2CompRecords (omegaAt 28)
     let st30 := candW2CompRecords (omegaAt 30)
     (st14.2 26 .dupPos).scopeHandle = 7 ∧
     (st21.2 38 .dupPos).scopeHandle = 7 ∧
     (st28.2 50 .dupPos).scopeHandle = 7 ∧
     decodeStk st7.1  (st7.2  14 .dupPos).stkHandle = [false] ∧
     decodeStk st14.1 (st14.2 26 .dupPos).stkHandle = [false, false] ∧
     decodeStk st21.1 (st21.2 38 .dupPos).stkHandle = [false, true, false] ∧
     decodeStk st28.1 (st28.2 50 .dupPos).stkHandle = [false, true, true, false] ∧
     (st28.2 50 .dupPos).stkHandle < st30.1.nodes.length ∧
     st30.1.nodes.length ≤ 2 + 4 * 30) := by
  have ⟨hRepEq, hFans, _⟩ := checkTraceAllFansAgree_sound omega_agree_check
  have hWaiting : ∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
        d = compPolMixOracle (omegaAt k) p n := by
    intro k hk p n hAct d
    have hEqSt : omegaAt k = Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) k OmegaAuditedOrigins.seed :=
      hRepEq k hk
    obtain ⟨_, hPre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests k OmegaAuditedOrigins.seed
    rw [← hEqSt] at hPre
    rw [show compPolMixOracle (omegaAt k) p n = FrontCopyFanHistory.compareRequests (omegaAt k) p n from
      hFans k hk p n hAct]
    exact OmegaCommHistories.waiting hPre hAct d
  have hG := omega_growth_check31
  simp only [Bool.and_eq_true, beq_iff_eq] at hG
  rw [← omegaAt_eq 7, ← omegaAt_eq 14, ← omegaAt_eq 21, ← omegaAt_eq 28, ← omegaAt_eq 30] at hG
  have ⟨_, _, eq7⟩  := compRecords_equiv_31G (omegaAt 7)
  have ⟨_, _, eq14⟩ := compRecords_equiv_31G (omegaAt 14)
  have ⟨_, _, eq21⟩ := compRecords_equiv_31G (omegaAt 21)
  have ⟨_, _, eq28⟩ := compRecords_equiv_31G (omegaAt 28)
  have ⟨_, hLen30, _⟩ := compRecords_equiv_31G (omegaAt 30)
  have e7  := eq7  14 .dupPos
  have e14 := eq14 26 .dupPos
  have e21 := eq21 38 .dupPos
  have e28 := eq28 50 .dupPos
  have hPre2830 : (candW2CompRecords (omegaAt 28)).1.PrefixOf (candW2CompRecords (omegaAt 30)).1 :=
    StackArena.prefixOf_trans
      (candW2CompRecords_prefixOf_tick (omegaAt 28))
      (candW2CompRecords_prefixOf_tick (omegaAt 29))
  have hStkLt30 : ((candW2CompRecords (omegaAt 28)).2 50 .dupPos).stkHandle <
      (candW2CompRecords (omegaAt 30)).1.nodes.length :=
    Nat.lt_of_lt_of_le e28.stkValid (StackArena.prefixOf_len_le hPre2830)
  rw [hG.2] at hLen30
  exact ⟨hFans, hWaiting,
    ⟨e14.scopeHandle.trans hG.1.1.1.1.1.1.1,
     e21.scopeHandle.trans hG.1.1.1.1.1.1.2,
     e28.scopeHandle.trans hG.1.1.1.1.1.2,
     e7.stkDecode.trans hG.1.1.1.1.2,
     e14.stkDecode.trans hG.1.1.1.2,
     e21.stkDecode.trans hG.1.1.2,
     e28.stkDecode.trans hG.1.2,
     hStkLt30, hLen30⟩⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_agree_check31 :
    checkTraceAllFansAgree polMixOracle31G FrontCopyFanHistory.compareRequests selfIdStart 10 = true := by
  decide +kernel

private theorem selfId_agree_check :
    checkTraceAllFansAgree compPolMixOracle FrontCopyFanHistory.compareRequests selfIdStart 10 = true := by
  rw [compPolMix_eq_polMix_oracle]; exact selfId_agree_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_audit_check31 :
    (ReferenceDriver.finish? polMixOracle31G 10 selfIdStart).map FrozenBetaSimulation.LambdaSpine.audit =
      some (8, 1, 1, 0, some idTerm) := by
  decide +kernel

private theorem selfId_audit_check :
    (ReferenceDriver.finish? compPolMixOracle 10 selfIdStart).map FrozenBetaSimulation.LambdaSpine.audit =
      some (8, 1, 1, 0, some idTerm) := by
  rw [compPolMix_eq_polMix_oracle]; exact selfId_audit_check31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_coords_check31 :
    (stripOnes (records31G (selfIdAt31 5) 12 .dupPos).stk == [false] &&
     polMixOracle31G (selfIdAt31 5) 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_lamping_confirmed_check31 :
    (CompleteMeetingKeys.key selfIdTerm (selfIdAt31 5) 12 13).any (fun k =>
      (CommHistorySearch.tables OmegaCommHistories.base selfIdTerm selfIdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base selfIdTerm selfIdStart.net k)
        [] (FiniteSourceHistory.initial selfIdTerm) 4) = true := by
  decide +kernel

private theorem selfId_lamping_confirmed_check :
    (CompleteMeetingKeys.key selfIdTerm (selfIdAt 5) 12 13).any (fun k =>
      (CommHistorySearch.tables OmegaCommHistories.base selfIdTerm selfIdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base selfIdTerm selfIdStart.net k)
        [] (FiniteSourceHistory.initial selfIdTerm) 4) = true := by
  rw [selfIdAt_eq 5]; exact selfId_lamping_confirmed_check31

/-- **Benchmark 5 (`selfId`, 8 Commits, `LampingCommCriterion` + Compressed `NearLinearRAM (c = 1)`)** -/
theorem selfId_compPolMix_exact_agreement :
    (∀ k ≤ 10, ∀ p n,
      ActiveAt nativeSignature (selfIdAt k).net p n .dupPos .dupNeg →
      compPolMixOracle (selfIdAt k) p n = FrontCopyFanHistory.compareRequests (selfIdAt k) p n) ∧
    (let st5 := candW2CompRecords (selfIdAt 5)
     decodeStk st5.1 (st5.2 12 .dupPos).stkHandle = [false] ∧ compPolMixOracle (selfIdAt 5) 12 13 = true) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      selfIdTerm (selfIdAt 5) 12 13 b ↔ b = compPolMixOracle (selfIdAt 5) 12 13) ∧
    (∃ (arena : StackArena) (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      arena.WellFormed ∧ arena.nodes.length ≤ 2 + 4 * 8 ∧
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) allLAPP selfIdTerm selfIdTerm_closed) gz ∧
      Terminal (RunStep (candW2CompPolMix arena)) gz ∧
      (hcs.filterMap fun e => e.base.commit).length = 8 ∧
      1 ≤ silentCount (hcs.map HardwareCharge.base) ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 64 ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP selfIdTerm)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot allLAPP selfIdTerm).nodes.length + 8) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP selfIdTerm))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP selfIdTerm)) hcs ≤
        nearLinearBound 22800 1 (compileRoot allLAPP selfIdTerm).nodes.length 8 ∧
      readsDecorated gz.val idTerm) := by
  have ⟨_, hFans, _⟩ := checkTraceAllFansAgree_sound selfId_agree_check
  have hC31 := selfId_coords_check31
  simp only [Bool.and_eq_true, beq_iff_eq] at hC31
  rw [← selfIdAt_eq 5] at hC31
  have ⟨_, _, eq5⟩ := compRecords_equiv_31G (selfIdAt 5)
  have e12 := eq5 12 .dupPos
  have hC : (let st5 := candW2CompRecords (selfIdAt 5)
      decodeStk st5.1 (st5.2 12 .dupPos).stkHandle = [false] ∧ compPolMixOracle (selfIdAt 5) 12 13 = true) :=
    ⟨e12.stkDecode.trans hC31.1, by rw [compPolMix_eq_polMix_oracle]; exact hC31.2⟩
  have hLamp : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      selfIdTerm (selfIdAt 5) 12 13 b ↔ b = compPolMixOracle (selfIdAt 5) 12 13 := by
    rw [hC.2]; intro b
    cases hk : CompleteMeetingKeys.key selfIdTerm (selfIdAt 5) 12 13 with
    | none => have c := selfId_lamping_confirmed_check; rw [hk] at c; cases c
    | some k =>
      have c := selfId_lamping_confirmed_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true] at c
      have hinit : (selfIdAt 5).initialNet = selfIdStart.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix compPolMixOracle 5 selfIdStart
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          selfIdTerm selfIdStart.net k true :=
        ((CommHistoryCompatibility.finite_ann_iff selfIdTerm_closed).mp
          ⟨selects_of_tables_any selfIdTerm_closed c.1, 4, c.2⟩).2
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun h => BindingReportSupport.unique h hsel, fun e => e ▸ hsel⟩
  exact ⟨hFans, hC, hLamp, live_compressed_replay_of_audit selfIdTerm_closed selfId_audit_check⟩

/-- **Benchmark 6 (Universal `Separated` Exact Agreement)** -/
theorem separated_compPolMix_exact_agreement {t : Term} (ct : t.Closed)
    (hSep : LampingCommCriterion.Separated t) (A : Placement) (other : Oracle)
    {k : Nat} {r : RefState} (pre : Steps (RefStep compPolMixOracle) k (refInit A t) r)
    (p n : Nat) (hLive : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    compPolMixOracle r p n = other r p n := by
  obtain ⟨_, run, _⟩ := pre.labels
  obtain ⟨_, _, _, _, typ, apart⟩ := hSep
  obtain ⟨_, initPaint⟩ := FrozenBetaSimulation.compiled A typ
  obtain ⟨_, here, _⟩ := FrozenBetaSimulation.trace (compileRoot_wellFormed A t ct) initPaint run
  exact (here.no_meeting apart hLive).elim

/-- **Benchmark 7 (Universal `LampingCommCriterion.Covered` Upgraded to Uniform `NearLinearRAM (c = 1)`)** -/
theorem lampingCovered_compPolMix_agreement {t : Term} (hCov : LampingCommCriterion.Covered t) :
    t.Closed ∧
    (∃ n, ∀ o : Oracle, FrozenExpansionTransfer.OrdinaryHalt o t n) ∧
    (∃ (ct : t.Closed) (arena : StackArena) (hcs : List HardwareCharge) (gz : Live (candW2CompPolMix arena)),
      arena.WellFormed ∧
      Trace (LiveMeasuredFire (candW2CompPolMix arena) candW2CompPolMixCostModel) hcs
        (start (candW2CompPolMix arena) allLAPP t ct) gz ∧
      Terminal (RunStep (candW2CompPolMix arena)) gz ∧
      silentCount (hcs.map HardwareCharge.base) ≤ 8 * (hcs.filterMap fun e => e.base.commit).length ∧
      peakBits (candW2CompPolMixCostModel.maxCellBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
        300 * (Nat.log2 (2 + (compileRoot allLAPP t).nodes.length + (hcs.filterMap fun e => e.base.commit).length) + 1) ∧
      HardwareCost.work (managerCount ((candW2CompPolMix arena).initial allLAPP t))
        (candW2CompPolMixCostModel.netBits ((candW2CompPolMix arena).initial allLAPP t)) hcs ≤
        nearLinearBound 22800 1 (compileRoot allLAPP t).nodes.length (hcs.filterMap fun e => e.base.commit).length) := by
  obtain ⟨ct, n, hAll⟩ := hCov.native
  obtain ⟨fs, z, tr, hStop, _, _⟩ := hAll compPolMixOracle
  obtain ⟨wfA, _, hcs, gz, hTrM, hCom, _, hUB, hPeak, hWork, hTerm, _⟩ :=
    candW2CompPolMix_uniform_nearLinear_polMix_replay ct tr
  have hComLen : (hcs.filterMap fun e => e.base.commit).length = fs.length := by
    have h1 : (hcs.filterMap fun e => e.base.commit) = (hcs.map HardwareCharge.base).filterMap Charge.commit := by
      rw [List.filterMap_map]; rfl
    rw [h1, hCom, List.length_map]
  refine ⟨ct, ⟨n, hAll⟩, ⟨ct, (candW2CompRecords z).1, hcs, gz, wfA, hTrM, hTerm hStop, ?_, ?_, ?_⟩⟩
  · rw [hComLen]; exact hUB
  · rw [hComLen]; exact hPeak
  · rw [hComLen]; exact hWork

/-- **FLAGSHIP UNIFIED TRACK 32I BREAKTHROUGH THEOREM (`compPolMix_flagship_nearLinear_ram_upgrade`)**:
    Closes Track 31G's #2 explicit open frontier directly against live upstream `S8S10` + `Lamping`:
    1. **Exact Universal Oracle Equivalence**: `compPolMixOracle = Ref31G.polMixOracle31G` on ALL `RefState`, `i`, `j`;
    2. **Canonical Hash-Consed RLE `BitStackDAG` Injectivity**: `decodeStk a h₁ = decodeStk a h₂ ↔ h₁ = h₂`;
    3. **UNCONDITIONAL `B2 (4, 6, 21)` + `B5-W2` `LogWidthRAM` + `NearLinearRAM (c = 1)`** for EVERY `arena : StackArena`
       (strictly upgrading Track 31G from cubic `PolyRAM (k = 3)` to `NearLinearRAM (c = 1)`!);
    4. **Preserved Exact Agreements + Uniform-Constant (`c_w = 300, C = 22800, c = 1`) Live Compressed Replays**
       on `C2 C2 → C4` (47 commits), `C2 C3 → C9` (89 commits), `C3 C2 → C8` (114 commits, `maxStk = 4`),
       `Omega` (30 commits, `len 1 → 4` under fixed `scopeHandle = 7` with `O(log u)` handle width!), and `selfId`! -/
theorem compPolMix_flagship_nearLinear_ram_upgrade :
    (compPolMixOracle = polMixOracle31G) ∧
    (∀ (a : StackArena), a.WellFormed → ∀ h₁ h₂, h₁ < a.nodes.length → h₂ < a.nodes.length →
      (decodeStk a h₁ = decodeStk a h₂ ↔ h₁ = h₂)) ∧
    (∀ (arena : StackArena),
      CostBound (arenaOracle arena) (candW2CompPolMix arena) (fun n u => 5 * n + 21 * u) ∧
      LogWidthRAM (candW2CompPolMix arena) candW2CompPolMixCostModel ∧
      NearLinearRAM (arenaOracle arena) (candW2CompPolMix arena) candW2CompPolMixCostModel) ∧
    (compPolMixOracle (c22At 25) 50 41 = false ∧
     compPolMixOracle (c23At 42) 113 109 = false ∧
     compPolMixOracle (c32At 92) 176 133 = false ∧
     compPolMixOracle (selfIdAt 5) 12 13 = true ∧
     (candW2CompRecords (omegaAt 30)).1.nodes.length ≤ 2 + 4 * 30) := by
  have ⟨_, _, hC22, _⟩ := c22_compPolMix_exact_agreement
  have ⟨_, _, hC23, _⟩ := c23_compPolMix_exact_agreement
  have ⟨_, _, hC32, _⟩ := c32_compPolMix_exact_agreement
  have ⟨_, hSid, _, _⟩ := selfId_compPolMix_exact_agreement
  have ⟨_, _, hOm⟩ := omega_compPolMix_exact_agreement
  refine ⟨compPolMix_eq_polMix_oracle,
    fun _ wf _ _ h1 h2 => decodeStk_inj wf h1 h2,
    fun arena => ?_,
    ⟨(compPolMixOracle_eq_decision (c22At 25) 50 41).trans hC22.2.2.2.2.2.2.2.2.2,
     (compPolMixOracle_eq_decision (c23At 42) 113 109).trans hC23.2.2.2.2.2.2.2,
     (compPolMixOracle_eq_decision (c32At 92) 176 133).trans hC32.2.2.2.2.2.2.2.1,
     hSid.2, hOm.2.2.2.2.2.2.2.2⟩⟩
  have ⟨hCost, _, hLog, hNL⟩ := candW2CompPolMix_unconditional_b2_b5_refinement arena
  exact ⟨hCost, hLog, hNL⟩

end S8S10.CompPolMixBridge.CanonicalAgreements
