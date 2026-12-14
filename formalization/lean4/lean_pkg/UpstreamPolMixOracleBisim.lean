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
    SPRINT 31 TRACK 31G — LIVE UPSTREAM POL_MIX DYNAMIC DYADIC BIT-STACK
    ORACLE BRIDGE & REFINEMENT BISIMULATION
    Candidate 101 (`s8s10-cdd101`) → `s8s10-bookkeeping` (Read-Only Upstream)
    ============================================================================

    Closes Sprint 29 Track 29G's #1 explicit open gap (`UpstreamPureFPlusOracleBridge.lean`,
    READ-ONLY) directly against live upstream `s8s10-bookkeeping` + `lamping` `.olean`s:
    1. Upgrades `CandW2FPlusRecord` to **`CandW2PolMixRecord`**, carrying genuine dynamic
       complemented dyadic bit-stacks `stk : List Bool` (pushed/popped dynamically by
       `lam >< dupNeg`, `lapp >< dupNeg`, `dupPos >< app`, `COMM` fan-bit `0`/`1`, and live
       BipolarAF managers `afL`/`afR`/`afE`), integer `slot : Nat`, unbounded `scopeHandle : Nat`,
       and a Thompson-$F^+$ + `POL_MIX` group-action rope summary (`PolMixRope`:
       `id | bshift | pushBit b | popBit | cat | inv`, compactly indexed by `PolMixOp`).
    2. Proves the exact Thompson's group $F$ presentation relation **`fplus_thompson_F_dyadic_relation`**
       and exact bilateral inverses on FULL canonical dyadic points `(slot, stk)` (`CanonPoint`,
       arbitrary `stk : List Bool`, trailing `1`-rays normalized via `stripOnes`).
    3. Defines **`polMixOracle`** directly from canonical algebraic equality of dynamic
       `(scopeHandle, slot, stripOnes stk)` WITHOUT fake fresh `nextH` handles on `COMM`!
    4. Proves ALL of the following directly against live upstream `S8S10` + `Lamping`:
       - **`10 / 10` Upstream `S8S10.Refinement`** (`candW2PolMix_full_refinement_10_of_10`)
         with live BipolarAF manager firing + silent draining;
       - **`B2 (4, 6, 21)` Prefix Cost Certificate** (`candW2PolMix_prefixCert`, `5n + 21u`,
         `T_silent ≤ 8u ≤ 14u`, unique minimality `(4, 6, 21)`, strong silent termination);
       - **`B5-W2` Unbounded-Handle RAM Potential** (`candW2PolMix_ramW2Cert`), explicitly
         accounting for dynamic `stk.length` (`liveMaxVal cellStkLen ≤ 1 + (n + 1) * 9u`),
         yielding unconditional `PeakWidthBoundW2` and `PolyRAM` (`O((1 + n + u)^3)`), plus
         `LogWidthRAM` + `NearLinearRAM` under `O(log(2 + n + u))` stack depth;
       - **Genuine Non-Empty-Stack (`stk ≠ []`) `POL_MIX` Oracle Agreement (`polMixOracle = refOracle`)**
         across `C2 C2 → C4` (multi-bit dynamic push/pop + same-`(scopeHandle, slot)` COMM #2),
         `(λf. f (f (λy. y))) (λx. x)` (both `allLAPP` and `eager`), asymmetric Church numerals
         `C2 C3 → C9` (`maxStk = 3`) and `C3 C2 → C8` (`maxStk = 4`), `selfId`, `Omega` (30 steps,
         unbounded dynamic `stk` growth `len 1 → 2 → 3 → 4`), universal `Separated`, universal
         `LampingCommCriterion.Covered`, AND explicit same-`(scopeHandle, slot)` `POL_MIX`
         commutation witnesses impossible for Track 29G's integer-only `CandW2FPlusRecord`!
    ============================================================================ -/

/-! ============================================================================
    PART 0 — Generic Net Helpers, Log₂ Bounds & Compiler Node-ID Bounds
    ============================================================================ -/

namespace S8S10.PolMixBridge.Helpers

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

end S8S10.PolMixBridge.Helpers

/-! ============================================================================
    PART 1 — Model W2 Upstream `RAMPotentialW2` (`widthBound : Nat → Nat → Nat`)
    ============================================================================ -/

namespace S8S10.PolMixBridge.RAMPotentialW2

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost (commitCredit)
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PolMixBridge.Helpers (log2_mono)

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

theorem polyRAM {C k : Nat}
    (cert : Certificate B cm initBudget stepRate widthBound)
    {read : Observer R M} (sim : Refinement o B read obs)
    (hBound : ∀ n u, initBudget n u + u * stepRate n u ≤ polyBound C k n u) :
    PolyRAM o B cm := by
  refine ⟨C, k, ?_⟩
  intro A t ct u r hcs h ref stop path halt
  exact Nat.le_trans (cert.hardwareCostBound sim A t ct u r hcs h ref stop path halt)
    (hBound (compileRoot A t).nodes.length u)

end Certificate

end S8S10.PolMixBridge.RAMPotentialW2

/-! ============================================================================
    PART 2 — Genuine Thompson-$F^+$ + `POL_MIX` Dyadic Group-Action Algebra
             (`CanonPoint`, `PolMixRope`, `fplus_thompson_F_dyadic_relation`, `PolMixOp`)
    ============================================================================ -/

namespace S8S10.PolMixBridge.Algebra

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

/-- Canonical complemented dyadic point `(slot, stk)` with trailing `true`s stripped. -/
structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr, DecidableEq

def CanonPoint.mkCanon (s : Nat) (stk : List Bool) : CanonPoint :=
  ⟨s, stripOnes stk, stripOnes_idem stk⟩

def CanonPoint.ofSlot (s : Nat) : CanonPoint := ⟨s, [], rfl⟩

/-- Canonical interior dyadic midpoint `(s, [false])` of interval `[s, s+1)`. -/
def CanonPoint.midpoint (s : Nat) : CanonPoint := ⟨s, [false], rfl⟩

theorem canonPoint_ext {x y : CanonPoint} (hs : x.slot = y.slot) (hstk : x.stk = y.stk) : x = y := by
  cases x; cases y; cases hs; cases hstk; rfl

/-- Elementary Thompson-$F^+$ forward generator $f_m^{+1}$ on full `CanonPoint` (`(slot, stk)`). -/
def evalStepFwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    match x.stk with
    | [] => CanonPoint.ofSlot (m + 1)
    | false :: rest => CanonPoint.mkCanon m rest
    | true :: rest => CanonPoint.mkCanon (m + 1) rest
  else ⟨x.slot + 1, x.stk, x.canon⟩

/-- Elementary Thompson-$F^+$ backward generator $f_m^{-1}$ on full `CanonPoint` (`(slot, stk)`). -/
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

/-- Dynamic dyadic fan-bit push (`0`/`1`) on `CanonPoint`, normalizing trailing `1`-rays. -/
def evalPushBit (b : Bool) (x : CanonPoint) : CanonPoint :=
  CanonPoint.mkCanon x.slot (b :: x.stk)

/-- Dynamic dyadic bit pop on `CanonPoint`. -/
def evalPopBit (x : CanonPoint) : CanonPoint :=
  match x.stk with
  | [] => x
  | _ :: rest => CanonPoint.mkCanon x.slot rest

/-- **Full Thompson-$F^+$ + `POL_MIX` Group-Action Rope AST (`PolMixRope`)**:
    `id | bshift m | pushBit b | popBit | cat r₁ r₂ | inv r`. -/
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

/-- Iterated inverse Thompson-$F^+$ shift rope $f_m^{-k} \in \text{PolMixRope}$. -/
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

/-- Exact left-inverse bijection on ALL canonical dyadic points `(slot, stk)`:
    $f_m^{-1}(f_m^{+1}(s, \text{stk})) = (s, \text{stk})$. -/
theorem evalStepBwd_evalStepFwd (m : Nat) (x : CanonPoint) :
    evalStepBwd m (evalStepFwd m x) = x := by
  rcases x with ⟨s, stk, hc⟩
  unfold evalStepFwd evalStepBwd
  by_cases hlt : s < m
  · simp [hlt]
  · by_cases heq : s = m
    · subst s
      simp only [hlt, ↓reduceIte]
      cases stk with
      | nil =>
        have h1 : ¬ m + 1 < m := by omega
        simp [CanonPoint.ofSlot, h1]
      | cons b rest =>
        cases b with
        | false =>
          have h1 : ¬ m < m := by omega
          simp only [CanonPoint.mkCanon, h1, ↓reduceIte]
          apply canonPoint_ext
          · rfl
          · dsimp only
            have hsr : stripOnes rest = rest := by
              simp only [stripOnes, List.cons.injEq, true_and] at hc; exact hc
            simp [stripOnes, hsr]
        | true =>
          simp only [stripOnes] at hc
          cases hsr : stripOnes rest with
          | nil => rw [hsr] at hc; cases hc
          | cons c cs =>
            rw [hsr] at hc
            have h1 : ¬ m + 1 < m := by omega
            have h2 : ¬ m + 1 = m := by omega
            simp only [CanonPoint.mkCanon, hsr, h1, h2, ↓reduceIte]
            apply canonPoint_ext
            · rfl
            · dsimp only
              have hcc : stripOnes (c :: cs) = c :: cs := by rw [← hsr, stripOnes_idem]
              simp only [stripOnes, hcc]
              exact hc
    · have h1 : ¬ s + 1 < m := by omega
      have h2 : ¬ s + 1 = m := by omega
      have h3 : ¬ s + 1 = m + 1 := by omega
      simp only [hlt, heq, h1, h2, h3, ↓reduceIte]
      apply canonPoint_ext
      · dsimp only; omega
      · rfl

/-- Exact right-inverse bijection on ALL canonical dyadic points `(slot, stk)`:
    $f_m^{+1}(f_m^{-1}(s, \text{stk})) = (s, \text{stk})$. -/
theorem evalStepFwd_evalStepBwd (m : Nat) (x : CanonPoint) :
    evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hc⟩
  unfold evalStepFwd evalStepBwd
  by_cases hlt : s < m
  · simp [hlt]
  · by_cases heq : s = m
    · subst s
      have h1 : ¬ m < m := by omega
      simp only [CanonPoint.mkCanon, stripOnes, h1, ↓reduceIte]
      apply canonPoint_ext
      · rfl
      · dsimp only; rw [stripOnes_idem, hc]
    · by_cases hs1 : s = m + 1
      · subst s
        have h1 : ¬ m < m := by omega
        simp only [hlt, heq, ↓reduceIte]
        cases stk with
        | nil => simp [CanonPoint.ofSlot, h1]
        | cons b bs =>
          simp only [CanonPoint.mkCanon, stripOnes, hc, h1, ↓reduceIte]
      · have h1 : ¬ s - 1 < m := by omega
        have h2 : ¬ s - 1 = m := by omega
        simp only [hlt, heq, hs1, h1, h2, ↓reduceIte]
        apply canonPoint_ext
        · dsimp only; omega
        · rfl

/-- **EXACT THOMPSON'S GROUP $F$ DYADIC PRESENTATION RELATION (`fplus_thompson_F_dyadic_relation`)**:
    For ALL `m₁ < m₂` and EVERY canonical dyadic point `x : CanonPoint` (arbitrary `slot : Nat`
    AND arbitrary dynamic bit-stack `stk : List Bool` with `stripOnes stk = stk`):
    $$f_{m_1}(f_{m_2}(s, \text{stk})) = f_{m_2 + 1}(f_{m_1}(s, \text{stk})).$$ -/
theorem fplus_thompson_F_dyadic_relation {m₁ m₂ : Nat} (hlt : m₁ < m₂) (x : CanonPoint) :
    (PolMixRope.cat (.bshift m₁) (.bshift m₂)).eval x =
      (PolMixRope.cat (.bshift (m₂ + 1)) (.bshift m₁)).eval x := by
  rcases x with ⟨s, stk, hc⟩
  change evalStepFwd m₁ (evalStepFwd m₂ ⟨s, stk, hc⟩) =
    evalStepFwd (m₂ + 1) (evalStepFwd m₁ ⟨s, stk, hc⟩)
  by_cases h1 : s < m₁
  · have h2 : s < m₂ := by omega
    have h3 : s < m₂ + 1 := by omega
    simp [evalStepFwd, h1, h2, h3]
  · by_cases he1 : s = m₁
    · subst s
      have h2 : m₁ < m₂ := by omega
      have hL : evalStepFwd m₂ ⟨m₁, stk, hc⟩ = ⟨m₁, stk, hc⟩ := by simp [evalStepFwd, h2]
      rw [hL]
      unfold evalStepFwd
      simp only [h1, ↓reduceIte]
      cases stk with
      | nil =>
        have hlt2 : m₁ + 1 < m₂ + 1 := by omega
        simp [CanonPoint.ofSlot, hlt2]
      | cons b rest =>
        cases b with
        | false =>
          have hlt2 : m₁ < m₂ + 1 := by omega
          simp [CanonPoint.mkCanon, hlt2]
        | true =>
          have hlt2 : m₁ + 1 < m₂ + 1 := by omega
          simp [CanonPoint.mkCanon, hlt2]
    · by_cases h2 : s < m₂
      · have hL2 : evalStepFwd m₂ ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by simp [evalStepFwd, h2]
        have hR1 : evalStepFwd m₁ ⟨s, stk, hc⟩ = ⟨s + 1, stk, hc⟩ := by simp [evalStepFwd, h1, he1]
        rw [hL2, hR1]
        have hlt3 : s + 1 < m₂ + 1 := by omega
        simp [evalStepFwd, hlt3]
      · by_cases he2 : s = m₂
        · subst s
          have hR1 : evalStepFwd m₁ ⟨m₂, stk, hc⟩ = ⟨m₂ + 1, stk, hc⟩ := by simp [evalStepFwd, h1, he1]
          rw [hR1]
          unfold evalStepFwd
          have hns : ¬ m₂ < m₂ := by omega
          have hns1 : ¬ m₂ + 1 < m₂ + 1 := by omega
          simp only [hns, hns1, ↓reduceIte]
          cases stk with
          | nil =>
            have ha : ¬ m₂ + 1 < m₁ := by omega
            have hb : ¬ m₂ + 1 = m₁ := by omega
            simp [CanonPoint.ofSlot, ha, hb]
          | cons b rest =>
            cases b with
            | false =>
              have ha : ¬ m₂ < m₁ := by omega
              have hb : ¬ m₂ = m₁ := by omega
              simp [CanonPoint.mkCanon, ha, hb]
            | true =>
              have ha : ¬ m₂ + 1 < m₁ := by omega
              have hb : ¬ m₂ + 1 = m₁ := by omega
              simp [CanonPoint.mkCanon, ha, hb]
        · have hR1 : evalStepFwd m₁ ⟨s, stk, hc⟩ = ⟨s + 1, stk, hc⟩ := by simp [evalStepFwd, h1, he1]
          have hL2 : evalStepFwd m₂ ⟨s, stk, hc⟩ = ⟨s + 1, stk, hc⟩ := by simp [evalStepFwd, h2, he2]
          rw [hL2, hR1]
          have ha1 : ¬ s + 1 < m₁ := by omega
          have ha2 : ¬ s + 1 = m₁ := by omega
          have hb1 : ¬ s + 1 < m₂ + 1 := by omega
          simp [evalStepFwd, he2, ha1, ha2, hb1]

/-- Exact inverse Thompson-$F$ dyadic presentation relation on ALL `CanonPoint`s. -/
theorem fplus_thompson_F_dyadic_inv_relation {m₁ m₂ : Nat} (hlt : m₁ < m₂) (x : CanonPoint) :
    (PolMixRope.cat (.inv (.bshift m₂)) (.inv (.bshift m₁))).eval x =
      (PolMixRope.cat (.inv (.bshift m₁)) (.inv (.bshift (m₂ + 1)))).eval x := by
  change evalStepBwd m₂ (evalStepBwd m₁ x) = evalStepBwd m₁ (evalStepBwd (m₂ + 1) x)
  have hFwd := fplus_thompson_F_dyadic_relation hlt (evalStepBwd m₁ (evalStepBwd (m₂ + 1) x))
  change evalStepFwd m₁ (evalStepFwd m₂ (evalStepBwd m₁ (evalStepBwd (m₂ + 1) x))) =
    evalStepFwd (m₂ + 1) (evalStepFwd m₁ (evalStepBwd m₁ (evalStepBwd (m₂ + 1) x))) at hFwd
  rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at hFwd
  have h1 := congrArg (evalStepBwd m₁) hFwd
  rw [evalStepBwd_evalStepFwd] at h1
  have h2 := congrArg (evalStepBwd m₂) h1
  rw [evalStepBwd_evalStepFwd] at h2
  exact h2.symm

theorem polMixRope_bshift_inv_cancel (m : Nat) (x : CanonPoint) :
    (PolMixRope.cat (.inv (.bshift m)) (.bshift m)).eval x = x ∧
    (PolMixRope.cat (.bshift m) (.inv (.bshift m))).eval x = x :=
  ⟨evalStepBwd_evalStepFwd m x, evalStepFwd_evalStepBwd m x⟩

theorem polMixRope_popBit_pushBit_false (x : CanonPoint) :
    (PolMixRope.cat .popBit (.pushBit false)).eval x = x := by
  rcases x with ⟨s, stk, hc⟩
  simp [PolMixRope.eval, evalPopBit, evalPushBit, CanonPoint.mkCanon, stripOnes, hc]

theorem polMixRope_popBit_pushBit_true_of_nonempty {x : CanonPoint} (hne : x.stk ≠ []) :
    (PolMixRope.cat .popBit (.pushBit true)).eval x = x := by
  rcases x with ⟨s, stk, hc⟩
  cases stk with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    simp [PolMixRope.eval, evalPopBit, evalPushBit, CanonPoint.mkCanon, stripOnes, hc]

/-- **Dynamic Fan-Bit Separation Law**: For EVERY canonical dyadic point `x` (empty OR non-empty!),
    `pushBit false` and `pushBit true` produce STRICTLY DISTINCT canonical dyadic points! -/
theorem polMixRope_pushBit_false_ne_true (x : CanonPoint) :
    (PolMixRope.pushBit false).eval x ≠ (PolMixRope.pushBit true).eval x := by
  rcases x with ⟨s, stk, hc⟩
  intro h
  have hstk := congrArg CanonPoint.stk h
  cases stk with
  | nil => simp [PolMixRope.eval, evalPushBit, CanonPoint.mkCanon, stripOnes] at hstk
  | cons b bs => simp [PolMixRope.eval, evalPushBit, CanonPoint.mkCanon, stripOnes, hc] at hstk

/-- Compact bounded-size `PolMixRope` summary carried by BipolarAF cells and managers. -/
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

/-- Direct dyadic evaluation of `PolMixOp` on `(slot, stk)` (returning canonical `(slot', stk')`). -/
def PolMixOp.applyDyadic (op : PolMixOp) (slot : Nat) (stk : List Bool) : Nat × List Bool :=
  let pt := op.toRope.eval (CanonPoint.mkCanon slot stk)
  (pt.slot, pt.stk)

theorem evalStepFwd_bounds (m : Nat) (x : CanonPoint) :
    (evalStepFwd m x).slot ≤ x.slot + 1 ∧ (evalStepFwd m x).stk.length ≤ x.stk.length := by
  rcases x with ⟨s, stk, hc⟩
  unfold evalStepFwd
  by_cases h1 : s < m
  · simp [h1]
  · by_cases h2 : s = m
    · subst s; simp only [h1, ↓reduceIte]
      cases stk with
      | nil => simp [CanonPoint.ofSlot]
      | cons b rest =>
        have hle := stripOnes_length_le rest
        cases b <;> (simp only [CanonPoint.mkCanon, List.length_cons]; omega)
    · simp [h1, h2]

theorem evalStepBwd_bounds (m : Nat) (x : CanonPoint) :
    (evalStepBwd m x).slot ≤ x.slot ∧ (evalStepBwd m x).stk.length ≤ x.stk.length + 1 := by
  rcases x with ⟨s, stk, hc⟩
  unfold evalStepBwd
  by_cases h1 : s < m
  · simp [h1]
  · by_cases h2 : s = m
    · subst s
      have hle := stripOnes_length_le (false :: stk)
      simp only [h1, ↓reduceIte, CanonPoint.mkCanon, List.length_cons] at hle ⊢
      omega
    · by_cases h3 : s = m + 1
      · subst s; simp only [h1, h2, ↓reduceIte]
        cases stk with
        | nil => simp [CanonPoint.ofSlot]
        | cons b bs =>
          have hle := stripOnes_length_le (true :: b :: bs)
          simp only [CanonPoint.mkCanon, List.length_cons] at hle ⊢
          omega
      · simp only [h1, h2, h3, ↓reduceIte]; omega

theorem iterStepBwd_bounds (m k : Nat) (x : CanonPoint) :
    (iterStepBwd m k x).slot ≤ x.slot ∧ (iterStepBwd m k x).stk.length ≤ x.stk.length + k := by
  induction k generalizing x with
  | zero => simp [iterStepBwd]
  | succ k ih =>
    simp only [iterStepBwd]
    have h1 := evalStepBwd_bounds m x
    have h2 := ih (evalStepBwd m x)
    omega

theorem polMixOp_applyDyadic_bounds (op : PolMixOp) (slot : Nat) (stk : List Bool) :
    (op.applyDyadic slot stk).1 ≤ slot + 1 ∧
    (op.applyDyadic slot stk).2.length ≤ stk.length + op.shiftAmount + 1 := by
  have hS0 : (CanonPoint.mkCanon slot stk).stk.length ≤ stk.length := stripOnes_length_le stk
  cases op with
  | id =>
    simp only [PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, PolMixOp.shiftAmount]
    exact ⟨by simp [CanonPoint.mkCanon], by omega⟩
  | bshift m =>
    have hb := evalStepFwd_bounds m (CanonPoint.mkCanon slot stk)
    simp only [PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, PolMixOp.shiftAmount]
    exact ⟨by simpa [CanonPoint.mkCanon] using hb.1, by omega⟩
  | bshiftInv m k =>
    have heq := polMixRope_iterInvShift_eval m k (CanonPoint.mkCanon slot stk)
    have hb := iterStepBwd_bounds m k (CanonPoint.mkCanon slot stk)
    simp only [PolMixOp.applyDyadic, PolMixOp.toRope, PolMixOp.shiftAmount, heq]
    have h1 : (iterStepBwd m k (CanonPoint.mkCanon slot stk)).slot ≤ slot := by
      simpa [CanonPoint.mkCanon] using hb.1
    exact ⟨by omega, by omega⟩
  | pushBit b =>
    simp only [PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, evalPushBit,
      CanonPoint.mkCanon, PolMixOp.shiftAmount]
    have h1 := stripOnes_length_le (b :: stripOnes stk)
    simp only [List.length_cons] at h1
    dsimp only [CanonPoint.mkCanon] at hS0
    exact ⟨by omega, by omega⟩
  | popBit =>
    simp only [PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, evalPopBit,
      PolMixOp.shiftAmount]
    cases hs : (CanonPoint.mkCanon slot stk).stk with
    | nil => exact ⟨by simp [CanonPoint.mkCanon], by simp [hs]⟩
    | cons b rest =>
      have h1 := stripOnes_length_le rest
      rw [hs] at hS0
      simp only [List.length_cons] at hS0
      exact ⟨by simp [CanonPoint.mkCanon], by simp [CanonPoint.mkCanon]; omega⟩
  | shiftPush m b =>
    have hb := evalStepFwd_bounds m (CanonPoint.mkCanon slot stk)
    have h1 := stripOnes_length_le (b :: (evalStepFwd m (CanonPoint.mkCanon slot stk)).stk)
    simp only [List.length_cons] at h1
    simp only [PolMixOp.applyDyadic, PolMixOp.toRope, PolMixRope.eval, evalPushBit,
      PolMixOp.shiftAmount]
    exact ⟨by simpa [CanonPoint.mkCanon] using hb.1, by change (stripOnes (b :: (evalStepFwd m (CanonPoint.mkCanon slot stk)).stk)).length ≤ stk.length + 0 + 1; omega⟩

end S8S10.PolMixBridge.Algebra

/-! ============================================================================
    PART 3 — Upgraded Live `candW2PolMix` Machine (`B1`, `B2 (4,6,21)`, `B5-W2`)
    ============================================================================ -/

namespace S8S10.PolMixBridge.Machine

open S8S10
open S8S10.Schedule
open S8S10.PrefixCost
open S8S10.HardwareCost
open S8S10.RAMPotential
open S8S10.PolMixBridge.Helpers
open S8S10.PolMixBridge.RAMPotentialW2
open S8S10.PolMixBridge.Algebra

inductive FPlusMode where
  | polPos
  | polNeg
  | polMix
  | subUnitGuard
  deriving Repr, DecidableEq, Inhabited

/-- **Upgraded Dynamic-Stack `POL_MIX` + Live BipolarAF Core Record (`CandW2PolMixRecord`)**:
    Carries genuine dynamic complemented dyadic bit-stack `stk : List Bool`, Thompson-$F^+$
    `slot : Nat`, unbounded `scopeHandle : Nat`, compact `PolMixRope` summary `ropeSummary`,
    static de Bruijn `varShiftArg`/`varShiftFn`, and live BipolarAF accumulators. -/
structure CandW2PolMixRecord where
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

/-- **Upgraded Unbounded-Handle 3-Manager BipolarAF Datatype (`CandW2PolMixMgr`)**:
    `afL`, `afR`, `afE` carry genuine `PolMixOp` operators (backing `PolMixRope`) and
    unbounded `Nat` handles. -/
inductive CandW2PolMixMgr where
  | afL (pol guard : Bool) (op : PolMixOp) (handle : Nat)
  | afR (pol guard : Bool) (op : PolMixOp) (handle : Nat)
  | afE (fp fg : Bool) (fop : PolMixOp) (fh : Nat) (bp bg : Bool) (bop : PolMixOp) (bh : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev CandW2PolMixCell := Cell CandW2PolMixRecord CandW2PolMixMgr

def recordMaxHandle (r : CandW2PolMixRecord) : Nat :=
  max r.slot (max r.scopeHandle (max r.varShiftArg (max r.varShiftFn
    (max r.ropeSummary.maxVal (max r.acc0Op.maxVal (max r.acc1Op.maxVal
      (max r.acc0Handle r.acc1Handle)))))))

def mgrMaxHandle : CandW2PolMixMgr → Nat
  | .afL _ _ op h => max op.maxVal h
  | .afR _ _ op h => max op.maxVal h
  | .afE _ _ fop fh _ _ bop bh => max (max fop.maxVal fh) (max bop.maxVal bh)

def cellMaxHandle : CandW2PolMixCell → Nat
  | .core _ r    => recordMaxHandle r
  | .manager _ m => mgrMaxHandle m

def cellStkLen : CandW2PolMixCell → Nat
  | .core _ r    => r.stk.length
  | .manager _ _ => 0

def recordMaxShift (r : CandW2PolMixRecord) : Nat :=
  max r.varShiftArg (max r.varShiftFn (max r.ropeSummary.shiftAmount
    (max r.acc0Op.shiftAmount r.acc1Op.shiftAmount)))

def mgrMaxShift : CandW2PolMixMgr → Nat
  | .afL _ _ op _ => op.shiftAmount
  | .afR _ _ op _ => op.shiftAmount
  | .afE _ _ fop _ _ _ bop _ => max fop.shiftAmount bop.shiftAmount

def cellMaxShift : CandW2PolMixCell → Nat
  | .core _ r    => recordMaxShift r
  | .manager _ m => mgrMaxShift m

def bipolarCellWeight (wPure wTwo : Nat) : CandW2PolMixCell → Nat
  | .core _ _                       => 0
  | .manager _ (.afL _ _ _ _)       => wPure
  | .manager _ (.afR _ _ _ _)       => wPure
  | .manager _ (.afE _ _ _ _ _ _ _ _) => wTwo

def physCellPhi : CandW2PolMixCell → Nat := bipolarCellWeight 4 6

/-- **Genuine Dynamic-Stack `POL_MIX` Pairing Decision (`polMixDecision`)**:
    Compares algebraic equality of `(scopeHandle, slot, stripOnes stk)` directly on the
    canonical complemented dyadic coordinates updated by live BipolarAF managers! -/
def polMixDecision (rA rB : CandW2PolMixRecord) : Bool :=
  (rA.scopeHandle == rB.scopeHandle) &&
  (rA.slot == rB.slot) &&
  (stripOnes rA.stk == stripOnes rB.stk)

/-- Single BipolarAF manager-token absorption into a core cell record (`S1`/`S2`, or one half
    of `S4`/`S5`): applies `op.applyDyadic` to `(r.slot, r.stk)` and records `ropeSummary := op`! -/
def absorbOne (op : PolMixOp) (fg : Bool) (fh : Nat) (r : CandW2PolMixRecord) : CandW2PolMixRecord :=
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

/-- Full absorption of a manager (`afL`/`afR`: 1 silent step; `afE`: 2 silent steps). -/
def absorbMgr (m : CandW2PolMixMgr) (r : CandW2PolMixRecord) : CandW2PolMixRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne op fg fh r
  | .afE _ fg fop fh _ bg bop bh => absorbOne bop bg bh (absorbOne fop fg fh r)

/-- Single-step absorption on `S1`/`S2`/`S4`/`S5`. -/
def absorbStep (m : CandW2PolMixMgr) (r : CandW2PolMixRecord) : CandW2PolMixRecord :=
  match m with
  | .afL _ fg op fh | .afR _ fg op fh => absorbOne op fg fh r
  | .afE _ fg fop fh _ _ _ _ => absorbOne fop fg fh r

/-- BipolarAF S6 fusion of two opposing managers `M+ >< M-` preserving handle & shift bounds. -/
def fuseManagers (mA mB : CandW2PolMixMgr) : Option (Polarity × CandW2PolMixMgr) :=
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
    Notice: `dupPos >< dupNeg (COMM)` preserves `rB.scopeHandle` on BOTH `k = 0` and `k = 1`
    and distinguishes them purely via live BipolarAF fan-bit `pushBit false` / `pushBit true`! -/
def rawChildRecord (tagA tagB : Tag) (same : Bool) (rA rB : CandW2PolMixRecord)
    (k : Nat) (t : Tag) : CandW2PolMixRecord :=
  let nextH := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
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

/-- **Live BipolarAF Manager Emission (`emittedCoreMgr`)**:
    - `lam >< dupNeg`: unconditionally spawns live `.bshift 0` (`afL`/`afR` or fused `afE`
      when `rB.acc0 = true`) on `k = 2, 3`, dynamically popping/lifting `(slot, stk)`.
    - `lapp >< dupNeg` and `dupPos >< app`: spawn live `.bshiftInv 0 varShift` (`afR`),
      dynamically pushing `true`/`false` bits onto `stk` when crossing slot `1 → 0`.
    - `dupPos >< dupNeg (COMM)`: unconditionally spawns live pure `.pushBit false` on `k = 0`
      and `.pushBit true` on `k = 1` (with `guard = true`, switching `mode := .polMix`!),
      plus optional `.id` flush managers on `k = 2, 3` (`≤ 4` pure managers → `B2 (4, 6, 21)`!). -/
def emittedCoreMgr (tagA tagB : Tag) (same : Bool) (rA rB : CandW2PolMixRecord) (k : Nat) :
    Option CandW2PolMixMgr :=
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

def absorbedChildRecord (tagA tagB : Tag) (same : Bool) (rA rB : CandW2PolMixRecord)
    (k : Nat) (t : Tag) : CandW2PolMixRecord :=
  let raw := rawChildRecord tagA tagB same rA rB k t
  match emittedCoreMgr tagA tagB same rA rB k with
  | none => raw
  | some m => absorbMgr m raw

def replacePort0 (k freshId : Nat) : Endpoint → Endpoint
  | .port id 0 => if id == k then .port freshId 1 else .port id 0
  | e => e

def attachCoreMgr (k : Nat) (orient : Polarity) (m : CandW2PolMixMgr)
    (g : Net CandW2PolMixCell) : Net CandW2PolMixCell :=
  let fid := g.nextId
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .port k 0) :: g.wires.map fun (u, v) => (replacePort0 k fid u, replacePort0 k fid v)⟩

def optAttachCoreMgr (k : Nat) (orient : Polarity) (om : Option CandW2PolMixMgr)
    (g : Net CandW2PolMixCell) : Net CandW2PolMixCell :=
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

private theorem stripPayload_attachCoreMgr (k : Nat) (orient : Polarity) (m : CandW2PolMixMgr)
    (g : Net CandW2PolMixCell) :
    (attachCoreMgr k orient m g).mapLabels stripPayload =
      attachCoreMgrUnit k orient (g.mapLabels stripPayload) := by
  unfold attachCoreMgr attachCoreMgrUnit
  dsimp only
  rw [fresh_mapLabels stripPayload g]
  unfold Net.mapLabels
  rfl

private theorem stripPayload_optAttachCoreMgr (k : Nat) (orient : Polarity)
    (om : Option CandW2PolMixMgr) (g : Net CandW2PolMixCell) :
    (optAttachCoreMgr k orient om g).mapLabels stripPayload =
      optAttachCoreMgrUnit k orient om.isSome (g.mapLabels stripPayload) := by
  cases om with
  | none => rfl
  | some m => exact stripPayload_attachCoreMgr k orient m g

def decorateCommitRhs (tagA tagB : Tag) (same : Bool) (rA rB : CandW2PolMixRecord)
    (base : Net Tag) : Net CandW2PolMixCell :=
  let g0 : Net CandW2PolMixCell :=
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
    (rA rB : CandW2PolMixRecord) (base : Net Tag) :
    (⟨base.nodes.map (fun (k, t) => (k, (Cell.core t (rawChildRecord tagA tagB same rA rB k t) : CandW2PolMixCell))),
      base.wires⟩ : Net CandW2PolMixCell).mapLabels stripPayload =
      base.mapLabels (fun t => Cell.core t ()) := by
  rcases base with ⟨ns, ws⟩
  unfold Net.mapLabels
  simp only [List.map_map]
  rfl

private theorem stripPayload_decorateCommitRhs (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2PolMixRecord) (base : Net Tag) :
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

/-- **Complete Upgraded Local Rule Table (`candW2PolMixRule`)**:
    Covers all 6 silent BipolarAF rules (`S1–S6`) with active dynamic dyadic stack updates
    and all 26 native commit rules (`C1–C26`) using `polMixDecision` and `decorateCommitRhs`. -/
def candW2PolMixRule (a b : CandW2PolMixCell) : Option (Patch CandW2PolMixRecord CandW2PolMixMgr) :=
  match a, b with
  | .manager .pos mA, .manager .neg mB =>
    let rhs : Net CandW2PolMixCell :=
      match fuseManagers mA mB with
      | none => ⟨[], [(.pin 0, .pin 1)]⟩
      | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
      | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩
    some ⟨rhs, none⟩
  | .manager .pos mA, .core tagB rB =>
    if tagB.principal != .neg then none else
    let rB' := absorbStep mA rB
    let auxWires := (List.range tagB.aux.length).map fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))
    let rhs : Net CandW2PolMixCell :=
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
    let rhs : Net CandW2PolMixCell :=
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
    let same := polMixDecision rA rB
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

theorem candW2PolMixRule_typed (a b : CandW2PolMixCell)
    (k : Patch CandW2PolMixRecord CandW2PolMixMgr)
    (h : candW2PolMixRule a b = some k) :
    ValidRHS (cellSignature CandW2PolMixRecord CandW2PolMixMgr) a b k.rhs := by
  rw [stripPayload_validRHS_iff]
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2PolMixRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2PolMixRule] at h
        | neg =>
          simp only [candW2PolMixRule, Option.some.injEq] at h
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
          simp only [candW2PolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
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
          simp [candW2PolMixRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2PolMixRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2PolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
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
          simp [candW2PolMixRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by
            simp [ha, hb]
          simp only [candW2PolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (polMixDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h
            subst h
            dsimp only [stripPayload]
            rw [stripPayload_decorateCommitRhs]
            have hall := commit_skeleton_valid tagA tagB ha hb (polMixDecision rA rB)
              (emittedCoreMgr tagA tagB (polMixDecision rA rB) rA rB 0).isSome
              (emittedCoreMgr tagA tagB (polMixDecision rA rB) rA rB 1).isSome
              (emittedCoreMgr tagA tagB (polMixDecision rA rB) rA rB 2).isSome
              (emittedCoreMgr tagA tagB (polMixDecision rA rB) rA rB 3).isSome
            rw [hnat] at hall
            exact hall
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2PolMixRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2PolMixRule, hcond] at h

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

/-- Initial dynamic-stack `POL_MIX` record compiled from `base : Net Tag`, initialized at
    the canonical interior dyadic midpoint `(slot = 1, stk = [false])` so every fan-bit
    push (`false` / `true`) preserves full canonical dyadic injectivity! -/
def candW2PolMixInitRecord (base : Net Tag) (i : Nat) (tag : Tag) : CandW2PolMixRecord :=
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

def candW2PolMixInitial (A : Placement) (t : Term) : Net CandW2PolMixCell :=
  let base := compileRoot A t
  ⟨base.nodes.map (fun (i, a) => (i, .core a (candW2PolMixInitRecord base i a))), base.wires⟩

theorem candW2PolMixInitial_wf (A : Placement) (t : Term) (closed : t.Closed) :
    (candW2PolMixInitial A t).WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg] := by
  have hBase := compileRoot_wellFormed A t closed
  have hEq : (candW2PolMixInitial A t).mapLabels stripPayload =
      (compileRoot A t).mapLabels (fun a => Cell.core a ()) := by
    unfold candW2PolMixInitial Net.mapLabels; simp only [List.map_map]; rfl
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2PolMixRecord CandW2PolMixMgr)
    (cellSignature Unit Unit) stripPayload
    (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) [.neg] (candW2PolMixInitial A t)
  have h2 := mapLabels_wellFormed_iff nativeSignature
    (cellSignature Unit Unit) (fun a => Cell.core a ())
    (fun _ => rfl) (fun _ => rfl) [.neg] (compileRoot A t)
  exact h1.mp (hEq ▸ h2.mpr hBase)

/-- **Bridge `B1` (`candW2PolMix`)**: Live upstream
    `S8S10.Implementation CandW2PolMixRecord CandW2PolMixMgr` with genuine dynamic dyadic
    bit-stacks `stk : List Bool`, `PolMixRope` summaries, and actively firing BipolarAF managers! -/
def candW2PolMix : Implementation CandW2PolMixRecord CandW2PolMixMgr where
  rule := candW2PolMixRule
  typed := candW2PolMixRule_typed
  initial := candW2PolMixInitial
  decoration A t _ := EdgeDecoration.core (candW2PolMixInitRecord (compileRoot A t))
  initialWF := candW2PolMixInitial_wf

theorem candW2PolMixRule_total (a b : CandW2PolMixCell)
    (ha : (cellSignature CandW2PolMixRecord CandW2PolMixMgr).principal a = .pos)
    (hb : (cellSignature CandW2PolMixRecord CandW2PolMixMgr).principal b = .neg) :
    ∃ patch, candW2PolMixRule a b = some patch := by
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
        unfold candW2PolMixRule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  | core tagA rA =>
    have hpa : tagA.principal = .pos := ha
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => cases hb
      | neg =>
        have hne : (tagA.principal != .pos) = false := by simp [hpa]
        unfold candW2PolMixRule; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    | core tagB rB =>
      have hnb : tagB.principal = .neg := hb
      have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
      have hSome := nativeRhs_total tagA tagB hpa hnb (polMixDecision rA rB)
      cases hnat : nativeRhs (polMixDecision rA rB) tagA tagB with
      | none => simp [hnat] at hSome
      | some base =>
        unfold candW2PolMixRule; simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat]; exact ⟨_, rfl⟩

theorem candW2PolMix_enabledTotal : EnabledTotal candW2PolMix := by
  intro _ _ _ _ _ a b enabled
  exact candW2PolMixRule_total a b enabled.2.2.2.1 enabled.2.2.2.2.1

/-! ### Live Bridge `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`, unique minimality) -/

section PolMixPrefixCost

private theorem managerCount_coreMap (f : Nat → Tag → CandW2PolMixRecord) (g : Net Tag) :
    managerCount (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2PolMixCell))), g.wires⟩ : Net CandW2PolMixCell) = 0 := by
  unfold managerCount; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨i, a⟩; simp [ih]

private theorem netWeight_coreMap (w : CandW2PolMixCell → Nat)
    (hCore : ∀ t r, w (.core t r) = 0)
    (f : Nat → Tag → CandW2PolMixRecord) (g : Net Tag) :
    netWeight w (⟨g.nodes.map (fun (i, a) => (i, (Cell.core a (f i a) : CandW2PolMixCell))), g.wires⟩ : Net CandW2PolMixCell) = 0 := by
  unfold netWeight; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.map_cons, List.sum_cons, hCore, Nat.zero_add]
    exact ih

private theorem managerCount_attachCoreMgr (k : Nat) (o : Polarity) (m : CandW2PolMixMgr) (g : Net CandW2PolMixCell) :
    managerCount (attachCoreMgr k o m g) = 1 + managerCount g := by
  unfold attachCoreMgr managerCount; simp [Nat.add_comm]

private theorem netWeight_attachCoreMgr (w : CandW2PolMixCell → Nat) (k : Nat) (o : Polarity)
    (m : CandW2PolMixMgr) (g : Net CandW2PolMixCell) :
    netWeight w (attachCoreMgr k o m g) = w (.manager o m) + netWeight w g := by
  unfold attachCoreMgr netWeight; simp [List.map_cons, List.sum_cons]

private theorem candW2PolMix_initial_managerCount (A : Placement) (t : Term) :
    managerCount (candW2PolMix.initial A t) = 0 :=
  managerCount_coreMap (candW2PolMixInitRecord (compileRoot A t)) (compileRoot A t)

private theorem candW2PolMix_initial_liveWeight (w : CandW2PolMixCell → Nat)
    (hCore : ∀ tag r, w (.core tag r) = 0)
    (A : Placement) (t : Term) (closed : t.Closed) :
    liveWeight w (start candW2PolMix A t closed) = 0 :=
  netWeight_coreMap w hCore (candW2PolMixInitRecord (compileRoot A t)) (compileRoot A t)

private theorem physCellPhi_mgr_bounds (s : Polarity) (m : CandW2PolMixMgr) :
    4 ≤ physCellPhi (.manager s m) ∧ physCellPhi (.manager s m) ≤ 6 := by
  cases m <;> simp [physCellPhi, bipolarCellWeight]

private theorem optAttach_phys_le {k : Nat} {o : Polarity} {om : Option CandW2PolMixMgr}
    {g : Net CandW2PolMixCell} {wMax bm pm : Nat}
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
    (rA rB : CandW2PolMixRecord) (base : Net Tag) :
    managerCount (decorateCommitRhs tagA tagB same rA rB base) +
      netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 20 ∧
    netWeight physCellPhi (decorateCommitRhs tagA tagB same rA rB base) ≤ 16 := by
  have hBase0 : ∀ ta tb,
      let g0 : Net CandW2PolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      managerCount g0 ≤ 0 ∧ netWeight physCellPhi g0 ≤ 0 := fun ta tb =>
    ⟨Nat.le_of_eq (managerCount_coreMap _ base),
     Nat.le_of_eq (netWeight_coreMap physCellPhi (fun _ _ => rfl) _ base)⟩
  have hBaseGoal : ∀ ta tb,
      let g0 : Net CandW2PolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      managerCount g0 + netWeight physCellPhi g0 ≤ 20 ∧ netWeight physCellPhi g0 ≤ 16 := by
    intro ta tb
    have ⟨hm, hp⟩ := hBase0 ta tb
    omega
  have hTwo : ∀ ta tb k1 o1 om1 k2 o2 om2,
      let g0 : Net CandW2PolMixCell :=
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

theorem candW2PolMixRule_phys_bounds (a b : CandW2PolMixCell)
    (patch : Patch CandW2PolMixRecord CandW2PolMixMgr)
    (h : candW2PolMixRule a b = some patch) :
    (1 + managerCount patch.rhs + netWeight physCellPhi patch.rhs ≤
      physCellPhi a + physCellPhi b + commitCredit 21 ⟨patch.commit, managerCount patch.rhs⟩) ∧
    (patch.commit = none →
      netWeight physCellPhi patch.rhs + 2 ≤ physCellPhi a + physCellPhi b) ∧
    (patch.commit.isSome = true →
      netWeight physCellPhi patch.rhs ≤ physCellPhi a + physCellPhi b + 16) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2PolMixRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2PolMixRule] at h
        | neg =>
          simp only [candW2PolMixRule, Option.some.injEq] at h; subst h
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
          simp only [candW2PolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2PolMixRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2PolMixRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2PolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
          | afE _ _ _ _ bp bg bop bh =>
            by_cases hera : tagA = .eraPos
            · subst hera; simp [managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp [heraB, managerCount, netWeight, physCellPhi, bipolarCellWeight, commitCredit]
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2PolMixRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2PolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (polMixDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hB := decorateCommitRhs_phys_bound tagA tagB (polMixDecision rA rB) rA rB base
            have hA0 : physCellPhi (.core tagA rA) = 0 := rfl
            have hB0 : physCellPhi (.core tagB rB) = 0 := rfl
            simp only [commitCredit, Option.isSome_some, ↓reduceIte, hA0, hB0, Nat.add_zero]
            exact ⟨by omega, fun hc => Option.noConfusion hc, fun _ => hB.2⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2PolMixRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2PolMixRule, hcond] at h

/-- **Bridge `B2` (`candW2PolMix_prefixCert`)**: Live upstream `S8S10.PrefixCost.Certificate`
    at `(w_pure = 4, w_two = 6, budget n = 5 * n, rate = 21)` for live-manager `candW2PolMix`. -/
def candW2PolMix_prefixCert : PrefixCost.Certificate candW2PolMix (fun n => 5 * n) 21 where
  potential := liveWeight physCellPhi
  initial A t closed := by
    rw [candW2PolMix_initial_managerCount, candW2PolMix_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    omega
  step edge :=
    liveWeight_fire_bound physCellPhi (fun c => 1 + c.managers) (commitCredit 21)
      (fun a b p hp => (candW2PolMixRule_phys_bounds a b p hp).1) edge

theorem candW2PolMix_prefix_work_5n_21u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2PolMix}
    (path : Trace (LiveFire candW2PolMix) cs (start candW2PolMix A t ct) g) :
    Cost.work (managerCount (candW2PolMix.initial A t)) cs +
        candW2PolMix_prefixCert.potential g ≤
      5 * (compileRoot A t).nodes.length + 21 * (cs.filterMap Charge.commit).length :=
  candW2PolMix_prefixCert.prefix ct path

theorem candW2PolMix_noInfiniteSilent (g : Live candW2PolMix) :
    ¬ InfiniteRun (SilentStep candW2PolMix) g :=
  candW2PolMix_prefixCert.noInfiniteSilent g

def silentCount (cs : List Charge) : Nat :=
  (cs.filter fun c => c.commit.isNone).length

private theorem silentCount_cons (c : Charge) (cs : List Charge) :
    silentCount (c :: cs) = (if c.commit.isNone then 1 else 0) + silentCount cs := by
  unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]

private theorem commitCount_cons (c : Charge) (cs : List Charge) :
    ((c :: cs).filterMap Charge.commit).length =
      (if c.commit.isSome then 1 else 0) + (cs.filterMap Charge.commit).length := by
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

theorem candW2PolMix_live_sharp_step {g h : Live candW2PolMix} {c : Charge}
    (step : LiveFire candW2PolMix g c h) :
    2 * (if c.commit.isNone then 1 else 0) + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (if c.commit.isSome then 1 else 0) := by
  refine liveWeight_fire_bound physCellPhi
    (fun ch => 2 * (if ch.commit.isNone then 1 else 0))
    (fun ch => 16 * (if ch.commit.isSome then 1 else 0)) ?_ step
  intro a b patch hp
  have hB := candW2PolMixRule_phys_bounds a b patch hp
  cases hc : patch.commit with
  | none =>
    have hS := hB.2.1 hc
    simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]; omega
  | some _ =>
    have hC := hB.2.2 (by simp [hc])
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]; omega

theorem candW2PolMix_segment_silent_8u {g h : Live candW2PolMix} {cs : List Charge}
    (path : Trace (LiveFire candW2PolMix) cs g h) :
    2 * silentCount cs + liveWeight physCellPhi h ≤
      liveWeight physCellPhi g + 16 * (cs.filterMap Charge.commit).length := by
  induction path with
  | nil => simp [silentCount]
  | cons edge _ ih =>
    have hStep := candW2PolMix_live_sharp_step edge
    rw [silentCount_cons, commitCount_cons]; omega

theorem candW2PolMix_silent_steps_8u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2PolMix}
    (path : Trace (LiveFire candW2PolMix) cs (start candW2PolMix A t ct) g) :
    silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length := by
  have hSeg := candW2PolMix_segment_silent_8u path
  rw [candW2PolMix_initial_liveWeight physCellPhi (fun _ _ => rfl)] at hSeg
  omega

theorem candW2PolMix_silent_steps_14u {A t} (ct : t.Closed)
    {cs : List Charge} {g : Live candW2PolMix}
    (path : Trace (LiveFire candW2PolMix) cs (start candW2PolMix A t ct) g) :
    silentCount cs ≤ 14 * (cs.filterMap Charge.commit).length :=
  Nat.le_trans (candW2PolMix_silent_steps_8u ct path) (Nat.mul_le_mul_right _ (by decide))

/-- Componentwise unique minimality of `(w_pure = 4, w_two = 6, rate = 21)` on `candW2PolMixRule`. -/
theorem candW2PolMix_weights_4_6_21_unique_min {wPure wTwo rate : Nat}
    (hValid : ∀ a b patch, candW2PolMixRule a b = some patch →
      1 + managerCount patch.rhs + netWeight (bipolarCellWeight wPure wTwo) patch.rhs ≤
        bipolarCellWeight wPure wTwo a + bipolarCellWeight wPure wTwo b +
          commitCredit rate ⟨patch.commit, managerCount patch.rhs⟩) :
    4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate := by
  let rFull : CandW2PolMixRecord := ⟨true, true, .polMix, false, 1, [false, false], 1, 0, 0, .id, .id, .id, 1, 1⟩
  let rOpp  : CandW2PolMixRecord := ⟨true, true, .polMix, false, 1, [true, false], 1, 0, 0, .id, .id, .id, 2, 2⟩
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
      have hDecFalse : polMixDecision rFull rOpp = false := by decide
      have hRule : candW2PolMixRule (.core .dupPos rFull) (.core .dupNeg rOpp) =
          some ⟨decorateCommitRhs .dupPos .dupNeg false rFull rOpp base,
                some (actionOf .dupPos .dupNeg false)⟩ := by
        simp [candW2PolMixRule, hDecFalse, Tag.principal, hnat]
      have h := hValid (.core .dupPos rFull) (.core .dupNeg rOpp) _ hRule
      have hZM : managerCount (⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))), base.wires⟩ : Net CandW2PolMixCell) = 0 :=
        managerCount_coreMap (rawChildRecord .dupPos .dupNeg false rFull rOpp) base
      have hZP : netWeight (bipolarCellWeight wPure wTwo)
          (⟨base.nodes.map (fun (k, t) => (k, Cell.core t (rawChildRecord .dupPos .dupNeg false rFull rOpp k t))),
            base.wires⟩ : Net CandW2PolMixCell) = 0 :=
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

end PolMixPrefixCost

/-! ### Self-Delimiting Unbounded `BitEncoding`s, Dynamic Stack Invariants & `B5-W2` Certificate -/

section PolMixHardwareAndRAM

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

/-- Self-delimiting prefix-free encoding of `PolMixOp`. -/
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

/-- Injective unbounded `BitEncoding CandW2PolMixRecord` encoding the ENTIRE dynamic `stk : List Bool`
    and `PolMixOp` rope summaries with ZERO truncation! -/
def candW2PolMixRecordEnc : BitEncoding CandW2PolMixRecord where
  encode r :=
    r.acc0 :: r.acc1 :: r.cacheHit ::
      (encodeFPlusMode r.mode ++
        encodePolMixOp r.ropeSummary ++
        encodePolMixOp r.acc0Op ++
        encodePolMixOp r.acc1Op ++
        encDelim r.stk ++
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
    obtain ⟨hst, h5⟩ := encDelim_prefix_inj h4; subst hst
    obtain ⟨hsl, h6⟩ := encDelim_prefix_inj h5
    obtain ⟨hsh, h7⟩ := encDelim_prefix_inj h6
    obtain ⟨hva, h8⟩ := encDelim_prefix_inj h7
    obtain ⟨hvf, h9⟩ := encDelim_prefix_inj h8
    obtain ⟨hh0, hh1⟩ := encDelim_prefix_inj h9
    have e1 := BitEncoding.natBinary.injective hsl
    have e2 := BitEncoding.natBinary.injective hsh
    have e3 := BitEncoding.natBinary.injective hva
    have e4 := BitEncoding.natBinary.injective hvf
    have e5 := BitEncoding.natBinary.injective hh0
    have e6 := BitEncoding.natBinary.injective hh1
    subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; rfl

/-- Injective unbounded `BitEncoding CandW2PolMixMgr` (ZERO truncation!). -/
def candW2PolMixMgrEnc : BitEncoding CandW2PolMixMgr where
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

/-- Anti-truncation theorem 1 (unbounded both in `scopeHandle` AND in dynamic `stk` length!). -/
theorem candW2PolMixRecord_unbounded :
    (∀ w, ∃ r : CandW2PolMixRecord, w < candW2PolMixRecordEnc.width r) ∧
    (∀ w, ∃ r : CandW2PolMixRecord, r.stk.length = w ∧ w < candW2PolMixRecordEnc.width r) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · refine ⟨⟨false, false, .polPos, false, 1, [false], 2 ^ w, 0, 0, .id, .id, .id, 0, 0⟩, ?_⟩
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hlen := natBits_length_eq_succ_log2 h1
    rw [log2_pow2] at hlen
    simp only [BitEncoding.width, candW2PolMixRecordEnc, encodeFPlusMode, encodePolMixOp,
      List.length_cons, List.length_append, encDelim_length, hlen]
    omega
  · refine ⟨⟨false, false, .polMix, false, 1, List.replicate w false, 0, 0, 0, .id, .id, .id, 0, 0⟩,
      List.length_replicate, ?_⟩
    simp only [BitEncoding.width, candW2PolMixRecordEnc, encodeFPlusMode, encodePolMixOp,
      List.length_cons, List.length_append, encDelim_length, List.length_replicate]
    omega

/-- Anti-truncation theorem 2: `CandW2PolMixMgr` has NO fixed bit-width bound. -/
theorem candW2PolMixMgr_unbounded : ∀ w, ∃ m : CandW2PolMixMgr, w < candW2PolMixMgrEnc.width m := by
  intro w
  refine ⟨.afL false false .id (2 ^ w), ?_⟩
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hlen := natBits_length_eq_succ_log2 h1
  rw [log2_pow2] at hlen
  simp only [BitEncoding.width, candW2PolMixMgrEnc, encodePolMixOp,
    List.length_cons, List.length_append, hlen]
  omega

def candW2PolMixCostModel : CostModel CandW2PolMixRecord CandW2PolMixMgr :=
  CostModel.bitLinear candW2PolMixRecordEnc candW2PolMixMgrEnc

theorem candW2PolMixRecordEnc_width_le (r : CandW2PolMixRecord) :
    candW2PolMixRecordEnc.width r ≤ 61 * (Nat.log2 (2 + recordMaxHandle r) + 1) + 2 * r.stk.length := by
  let M := recordMaxHandle r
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
  have hrs := hOp r.ropeSummary (by unfold M recordMaxHandle; omega)
  have h0op := hOp r.acc0Op (by unfold M recordMaxHandle; omega)
  have h1op := hOp r.acc1Op (by unfold M recordMaxHandle; omega)
  have hsl := hNat r.slot (by unfold M recordMaxHandle; omega)
  have hsh := hNat r.scopeHandle (by unfold M recordMaxHandle; omega)
  have hva := hNat r.varShiftArg (by unfold M recordMaxHandle; omega)
  have hvf := hNat r.varShiftFn (by unfold M recordMaxHandle; omega)
  have hh0 := hNat r.acc0Handle (by unfold M recordMaxHandle; omega)
  have hh1 := hNat r.acc1Handle (by unfold M recordMaxHandle; omega)
  have hL : 1 ≤ Nat.log2 (2 + M) + 1 := Nat.succ_pos _
  simp only [BitEncoding.width, candW2PolMixRecordEnc, List.length_cons, List.length_append,
    hm, encDelim_length]
  dsimp only [M] at hrs h0op h1op hsl hsh hva hvf hh0 hh1 hL
  omega

theorem candW2PolMixMgrEnc_width_le (m : CandW2PolMixMgr) :
    candW2PolMixMgrEnc.width m ≤ 33 * (Nat.log2 (2 + mgrMaxHandle m) + 1) := by
  cases m with
  | afL p g op h | afR p g op h =>
    have hL : 1 ≤ Nat.log2 (2 + max op.maxVal h) + 1 := Nat.succ_pos _
    have hop := Nat.le_trans (encodePolMixOp_length_le op)
      (Nat.mul_le_mul_left 11 (Nat.add_le_add_right
        (log2_mono (a := 2 + op.maxVal) (b := 2 + max op.maxVal h) (by omega)) 1))
    have hh := Nat.le_trans (natBits_length_le_log2 h)
      (Nat.add_le_add_right (log2_mono (a := 2 + h) (b := 2 + max op.maxVal h) (by omega)) 1)
    simp only [BitEncoding.width, candW2PolMixMgrEnc, mgrMaxHandle, List.length_cons, List.length_append]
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
    simp only [BitEncoding.width, candW2PolMixMgrEnc, mgrMaxHandle, List.length_cons, List.length_append, encDelim_length]
    omega

theorem candW2PolMixCostModel_cellBits_le {c : CandW2PolMixCell} {H S : Nat}
    (hH : cellMaxHandle c ≤ H) (hS : cellStkLen c ≤ S) :
    candW2PolMixCostModel.cellBits c ≤ 61 * (Nat.log2 (2 + H) + 1) + 2 * S := by
  have hlog := log2_mono (a := 2 + cellMaxHandle c) (b := 2 + H) (by omega)
  cases c with
  | core _ r =>
    have h := candW2PolMixRecordEnc_width_le r
    change candW2PolMixRecordEnc.width r ≤ 61 * (Nat.log2 (2 + H) + 1) + 2 * S
    simp only [cellMaxHandle, cellStkLen] at hlog hS
    omega
  | manager _ m =>
    have h := candW2PolMixMgrEnc_width_le m
    change candW2PolMixMgrEnc.width m ≤ 61 * (Nat.log2 (2 + H) + 1) + 2 * S
    simp only [cellMaxHandle] at hlog
    omega

theorem candW2PolMixCostModel_maxCellBits_le {g : Net CandW2PolMixCell} {H S : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) (hS : netMaxVal cellStkLen g ≤ S) :
    candW2PolMixCostModel.maxCellBits g ≤ 61 * (Nat.log2 (2 + H) + 1) + 2 * S := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.maxCellBits
  rw [netMaxVal_le_iff] at hH hS
  dsimp only at hH hS ⊢
  induction nodes with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2PolMixCostModel_cellBits_le (hH i c List.mem_cons_self) (hS i c List.mem_cons_self)
    have htl := ih (fun j d hj => hH j d (List.mem_cons_of_mem _ hj))
                   (fun j d hj => hS j d (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨hc, htl⟩

theorem candW2PolMixCostModel_netBits_le {g : Net CandW2PolMixCell} {H S : Nat}
    (hH : netMaxVal cellMaxHandle g ≤ H) (hS : netMaxVal cellStkLen g ≤ S) :
    candW2PolMixCostModel.netBits g ≤ g.nodes.length * (61 * (Nat.log2 (2 + H) + 1) + 2 * S) := by
  rcases g with ⟨nodes, wires⟩
  unfold CostModel.netBits
  rw [netMaxVal_le_iff] at hH hS
  dsimp only at hH hS ⊢
  induction nodes with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    have hc := candW2PolMixCostModel_cellBits_le (hH i c List.mem_cons_self) (hS i c List.mem_cons_self)
    have htl := ih (fun j d hj => hH j d (List.mem_cons_of_mem _ hj))
                   (fun j d hj => hS j d (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-! ### Local Handle-Growth, Shift-Conservation & Dynamic `stk.length` Bounds! -/

private theorem recordMaxHandle_fields_le (r : CandW2PolMixRecord) :
    r.slot ≤ recordMaxHandle r ∧
    r.scopeHandle ≤ recordMaxHandle r ∧
    r.varShiftArg ≤ recordMaxHandle r ∧
    r.varShiftFn ≤ recordMaxHandle r ∧
    r.ropeSummary.maxVal ≤ recordMaxHandle r ∧
    r.acc0Op.maxVal ≤ recordMaxHandle r ∧
    r.acc1Op.maxVal ≤ recordMaxHandle r ∧
    r.acc0Handle ≤ recordMaxHandle r ∧
    r.acc1Handle ≤ recordMaxHandle r := by
  unfold recordMaxHandle
  refine ⟨Nat.le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem recordMaxHandle_le_of_fields {r : CandW2PolMixRecord} {B : Nat}
    (h1 : r.slot ≤ B) (h2 : r.scopeHandle ≤ B) (h3 : r.varShiftArg ≤ B) (h4 : r.varShiftFn ≤ B)
    (h5 : r.ropeSummary.maxVal ≤ B) (h6 : r.acc0Op.maxVal ≤ B) (h7 : r.acc1Op.maxVal ≤ B)
    (h8 : r.acc0Handle ≤ B) (h9 : r.acc1Handle ≤ B) :
    recordMaxHandle r ≤ B := by
  unfold recordMaxHandle; omega

private theorem absorbOne_bounds (op : PolMixOp) (fg : Bool) (fh : Nat) (r : CandW2PolMixRecord) :
    recordMaxHandle (absorbOne op fg fh r) ≤ max (max op.maxVal fh) (recordMaxHandle r) + 1 ∧
    (absorbOne op fg fh r).stk.length ≤ r.stk.length + op.shiftAmount + 1 ∧
    recordMaxShift (absorbOne op fg fh r) ≤ max op.shiftAmount (recordMaxShift r) := by
  have hD := polMixOp_applyDyadic_bounds op r.slot r.stk
  have hf := recordMaxHandle_fields_le r
  refine ⟨?_, ?_, ?_⟩
  · apply recordMaxHandle_le_of_fields <;> dsimp only [absorbOne] <;> omega
  · dsimp only [absorbOne]; exact hD.2
  · unfold recordMaxShift absorbOne; dsimp only; omega

private theorem absorbStep_bounds (m : CandW2PolMixMgr) (r : CandW2PolMixRecord) :
    recordMaxHandle (absorbStep m r) ≤ max (mgrMaxHandle m) (recordMaxHandle r) + 1 ∧
    (absorbStep m r).stk.length ≤ r.stk.length + mgrMaxShift m + 1 ∧
    recordMaxShift (absorbStep m r) ≤ max (mgrMaxShift m) (recordMaxShift r) := by
  cases m with
  | afL _ fg op fh | afR _ fg op fh =>
    have h := absorbOne_bounds op fg fh r
    simp only [absorbStep, mgrMaxHandle, mgrMaxShift] at h ⊢; omega
  | afE _ fg fop fh _ _ bop bh =>
    have h := absorbOne_bounds fop fg fh r
    simp only [absorbStep, mgrMaxHandle, mgrMaxShift] at h ⊢; omega

private theorem fuseManagers_bounds (mA mB : CandW2PolMixMgr) (o : Polarity) (m : CandW2PolMixMgr)
    (h : fuseManagers mA mB = some (o, m)) :
    mgrMaxHandle m ≤ max (mgrMaxHandle mA) (mgrMaxHandle mB) ∧
    mgrMaxShift m ≤ max (mgrMaxShift mA) (mgrMaxShift mB) := by
  cases mA <;> cases mB <;> simp only [fuseManagers] at h
  all_goals try split at h
  all_goals try cases h
  all_goals simp only [mgrMaxHandle, mgrMaxShift]
  all_goals omega

set_option maxHeartbeats 800000 in
private theorem rawChildRecord_bounds (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2PolMixRecord) (k : Nat) (t : Tag) :
    recordMaxHandle (rawChildRecord tagA tagB same rA rB k t) ≤
      max (recordMaxHandle rA) (recordMaxHandle rB) + 1 ∧
    (rawChildRecord tagA tagB same rA rB k t).stk.length ≤ max (max rA.stk.length rB.stk.length) 1 ∧
    recordMaxShift (rawChildRecord tagA tagB same rA rB k t) ≤
      max (recordMaxShift rA) (recordMaxShift rB) := by
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  let S := max (max rA.stk.length rB.stk.length) 1
  let K := max (recordMaxShift rA) (recordMaxShift rB)
  have hA := recordMaxHandle_fields_le rA
  have hB := recordMaxHandle_fields_le rB
  have hALe : recordMaxHandle rA ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
  have hBLe : recordMaxHandle rB ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
  have hCopyA : recordMaxHandle { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ B ∧
      rA.stk.length ≤ S ∧
      recordMaxShift { rA with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ K := by
    refine ⟨recordMaxHandle_le_of_fields (Nat.le_trans hA.1 hALe) (Nat.le_trans hA.2.1 hALe)
      (Nat.le_trans hA.2.2.1 hALe) (Nat.le_trans hA.2.2.2.1 hALe)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _), ?_⟩
    have hKA : recordMaxShift rA ≤ K := Nat.le_max_left _ _
    unfold recordMaxShift PolMixOp.shiftAmount at hKA ⊢; dsimp only; omega
  have hCopyB : recordMaxHandle { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ B ∧
      rB.stk.length ≤ S ∧
      recordMaxShift { rB with acc0 := false, acc1 := false, ropeSummary := .id, acc0Op := .id, acc1Op := .id, acc0Handle := 0, acc1Handle := 0 } ≤ K := by
    refine ⟨recordMaxHandle_le_of_fields (Nat.le_trans hB.1 hBLe) (Nat.le_trans hB.2.1 hBLe)
      (Nat.le_trans hB.2.2.1 hBLe) (Nat.le_trans hB.2.2.2.1 hBLe)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _), ?_⟩
    have hKB : recordMaxShift rB ≤ K := Nat.le_max_right _ _
    unfold recordMaxShift PolMixOp.shiftAmount at hKB ⊢; dsimp only; omega
  have hPlain : ∀ md sl stk sh, sl ≤ B → stk.length ≤ S → sh ≤ B →
      recordMaxHandle ⟨false, false, md, false, sl, stk, sh, 0, 0, .id, .id, .id, 0, 0⟩ ≤ B ∧
      stk.length ≤ S ∧
      recordMaxShift ⟨false, false, md, false, sl, stk, sh, 0, 0, .id, .id, .id, 0, 0⟩ ≤ K := fun md sl stk sh hsl hst hsh =>
    ⟨recordMaxHandle_le_of_fields hsl hsh (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _), hst,
     by unfold recordMaxShift PolMixOp.shiftAmount; exact Nat.zero_le _⟩
  have hDef : recordMaxHandle (default : CandW2PolMixRecord) ≤ B ∧
      (default : CandW2PolMixRecord).stk.length ≤ S ∧
      recordMaxShift (default : CandW2PolMixRecord) ≤ K := by
    have h0 : recordMaxHandle (default : CandW2PolMixRecord) = 0 := by decide
    have h1 : (default : CandW2PolMixRecord).stk.length = 0 := by decide
    have h2 : recordMaxShift (default : CandW2PolMixRecord) = 0 := by decide
    rw [h0, h1, h2]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hOneB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hOneS : ([false] : List Bool).length ≤ S := Nat.le_max_right _ _
  have hFresh : recordMaxHandle ⟨false, false, .polPos, false, 1, [false], B, 0, 0, .id, .id, .id, 0, 0⟩ ≤ B ∧
      ([false] : List Bool).length ≤ S ∧
      recordMaxShift ⟨false, false, .polPos, false, 1, [false], B, 0, 0, .id, .id, .id, 0, 0⟩ ≤ K :=
    hPlain .polPos 1 [false] B hOneB hOneS (Nat.le_refl B)
  have hFreshNeg : recordMaxHandle ⟨false, false, .polNeg, false, 1, [false], B, 0, 0, .id, .id, .id, 0, 0⟩ ≤ B ∧
      ([false] : List Bool).length ≤ S ∧
      recordMaxShift ⟨false, false, .polNeg, false, 1, [false], B, 0, 0, .id, .id, .id, 0, 0⟩ ≤ K :=
    hPlain .polNeg 1 [false] B hOneB hOneS (Nat.le_refl B)
  have hPlainA : recordMaxHandle ⟨false, false, rA.mode, false, rA.slot, rA.stk, rA.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩ ≤ B ∧
      rA.stk.length ≤ S ∧
      recordMaxShift ⟨false, false, rA.mode, false, rA.slot, rA.stk, rA.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩ ≤ K :=
    hPlain rA.mode rA.slot rA.stk rA.scopeHandle (Nat.le_trans hA.1 hALe) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_trans hA.2.1 hALe)
  have hPlainB : recordMaxHandle ⟨false, false, rB.mode, false, rB.slot, rB.stk, rB.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩ ≤ B ∧
      rB.stk.length ≤ S ∧
      recordMaxShift ⟨false, false, rB.mode, false, rB.slot, rB.stk, rB.scopeHandle, 0, 0, .id, .id, .id, 0, 0⟩ ≤ K :=
    hPlain rB.mode rB.slot rB.stk rB.scopeHandle (Nat.le_trans hB.1 hBLe) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_trans hB.2.1 hBLe)
  unfold rawChildRecord
  dsimp only
  split
  all_goals
    first
    | (split <;> first | exact hCopyA | exact hCopyB | exact hFreshNeg | exact hPlainA | exact hPlainB)
    | (cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | exact hDef | (split <;> first | exact hPlainB | exact hPlainA))
    | (cases t <;> first | exact hDef | exact hFresh)

private theorem emittedCoreMgr_bounds (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2PolMixRecord) (k : Nat) (m : CandW2PolMixMgr)
    (hm : emittedCoreMgr tagA tagB same rA rB k = some m) :
    mgrMaxHandle m ≤ max (recordMaxHandle rA) (recordMaxHandle rB) ∧
    mgrMaxShift m ≤ max (recordMaxShift rA) (recordMaxShift rB) := by
  have hA := recordMaxHandle_fields_le rA
  have hB := recordMaxHandle_fields_le rB
  unfold emittedCoreMgr at hm
  cases tagA <;> cases tagB <;> dsimp only at hm
  all_goals try cases hm
  · -- lam >< dupNeg
    split at hm
    · split at hm <;> cases hm <;> simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount] <;> omega
    · split at hm
      · split at hm <;> cases hm <;> simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount] <;> omega
      · cases hm
  · -- lapp >< dupNeg
    split at hm
    · split at hm
      · cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount, recordMaxShift]; omega
      · split at hm <;> cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
    · split at hm
      · split at hm
        · cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount, recordMaxShift]; omega
        · split at hm <;> cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
      · cases hm
  · -- dupPos >< app
    split at hm
    · split at hm
      · cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount, recordMaxShift]; omega
      · split at hm <;> cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
    · split at hm
      · split at hm <;> cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
      · cases hm
  · -- dupPos >< dupNeg
    split at hm
    · cases hm
    · split at hm
      · cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
      · split at hm
        · cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
        · split at hm
          · split at hm <;> cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
          · split at hm
            · split at hm <;> cases hm; simp only [mgrMaxHandle, mgrMaxShift, PolMixOp.maxVal, PolMixOp.shiftAmount]; omega
            · cases hm

private theorem optAttachCoreMgr_all_bounds {k : Nat} {o : Polarity} {om : Option CandW2PolMixMgr}
    {g : Net CandW2PolMixCell} {B S K L : Nat}
    (hg : netMaxVal cellMaxHandle g ≤ B ∧ netMaxVal cellStkLen g ≤ S ∧ netMaxVal cellMaxShift g ≤ K ∧ g.nodes.length ≤ L)
    (hm : ∀ m, om = some m → mgrMaxHandle m ≤ B ∧ mgrMaxShift m ≤ K) :
    netMaxVal cellMaxHandle (optAttachCoreMgr k o om g) ≤ B ∧
    netMaxVal cellStkLen (optAttachCoreMgr k o om g) ≤ S ∧
    netMaxVal cellMaxShift (optAttachCoreMgr k o om g) ≤ K ∧
    (optAttachCoreMgr k o om g).nodes.length ≤ L + 1 := by
  cases om with
  | none => exact ⟨hg.1, hg.2.1, hg.2.2.1, by simp [optAttachCoreMgr]; omega⟩
  | some m =>
    have hmb := hm m rfl
    simp only [optAttachCoreMgr, attachCoreMgr, netMaxVal, List.map_cons, List.foldr_cons,
      cellMaxHandle, cellStkLen, cellMaxShift, List.length_cons] at hg ⊢
    exact ⟨Nat.max_le.mpr ⟨hmb.1, hg.1⟩, Nat.max_le.mpr ⟨Nat.zero_le _, hg.2.1⟩,
      Nat.max_le.mpr ⟨hmb.2, hg.2.2.1⟩, by omega⟩

private theorem decorateCommitRhs_all_bounds (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2PolMixRecord) (base : Net Tag) (hLen : base.nodes.length ≤ 4) :
    let rhs := decorateCommitRhs tagA tagB same rA rB base
    netMaxVal cellMaxHandle rhs ≤ max (recordMaxHandle rA) (recordMaxHandle rB) + 1 ∧
    netMaxVal cellStkLen rhs ≤ max (max rA.stk.length rB.stk.length) 1 ∧
    netMaxVal cellMaxShift rhs ≤ max (recordMaxShift rA) (recordMaxShift rB) ∧
    rhs.nodes.length ≤ 8 := by
  let B := max (recordMaxHandle rA) (recordMaxHandle rB) + 1
  let S := max (max rA.stk.length rB.stk.length) 1
  let K := max (recordMaxShift rA) (recordMaxShift rB)
  have hBase0 : ∀ ta tb,
      let g0 : Net CandW2PolMixCell :=
        ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord ta tb same rA rB k t))), base.wires⟩
      netMaxVal cellMaxHandle g0 ≤ B ∧ netMaxVal cellStkLen g0 ≤ S ∧ netMaxVal cellMaxShift g0 ≤ K ∧ g0.nodes.length ≤ 4 := by
    intro ta tb
    refine ⟨?_, ?_, ?_, by simpa using hLen⟩
    · rw [netMaxVal_le_iff]; intro id c hmem
      obtain ⟨⟨k, t⟩, _, heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact (rawChildRecord_bounds ta tb same rA rB k t).1
    · rw [netMaxVal_le_iff]; intro id c hmem
      obtain ⟨⟨k, t⟩, _, heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact (rawChildRecord_bounds ta tb same rA rB k t).2.1
    · rw [netMaxVal_le_iff]; intro id c hmem
      obtain ⟨⟨k, t⟩, _, heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact (rawChildRecord_bounds ta tb same rA rB k t).2.2
  have hEmLe : ∀ (ta tb : Tag) (s : Bool) (k : Nat) (m : CandW2PolMixMgr),
      emittedCoreMgr ta tb s rA rB k = some m → mgrMaxHandle m ≤ B ∧ mgrMaxShift m ≤ K := by
    intro ta tb s k m hm
    have hb := emittedCoreMgr_bounds ta tb s rA rB k m hm
    exact ⟨by omega, hb.2⟩
  unfold decorateCommitRhs
  cases tagA <;> cases tagB <;> dsimp only
  all_goals try exact ⟨(hBase0 _ _).1, (hBase0 _ _).2.1, (hBase0 _ _).2.2.1, Nat.le_trans (hBase0 _ _).2.2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_all_bounds (k := 2) (o := .neg) (hBase0 .lam .dupNeg) (hEmLe .lam .dupNeg same 2)
    have s2 := optAttachCoreMgr_all_bounds (k := 3) (o := .pos) s1 (hEmLe .lam .dupNeg same 3)
    exact ⟨s2.1, s2.2.1, s2.2.2.1, Nat.le_trans s2.2.2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_all_bounds (k := 2) (o := .pos) (hBase0 .lapp .dupNeg) (hEmLe .lapp .dupNeg same 2)
    have s2 := optAttachCoreMgr_all_bounds (k := 3) (o := .pos) s1 (hEmLe .lapp .dupNeg same 3)
    exact ⟨s2.1, s2.2.1, s2.2.2.1, Nat.le_trans s2.2.2.2 (by decide)⟩
  · have s1 := optAttachCoreMgr_all_bounds (k := 2) (o := .pos) (hBase0 .dupPos .app) (hEmLe .dupPos .app same 2)
    have s2 := optAttachCoreMgr_all_bounds (k := 3) (o := .neg) s1 (hEmLe .dupPos .app same 3)
    exact ⟨s2.1, s2.2.1, s2.2.2.1, Nat.le_trans s2.2.2.2 (by decide)⟩
  · cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have s0 := optAttachCoreMgr_all_bounds (k := 0) (o := .pos) (hBase0 .dupPos .dupNeg) (hEmLe .dupPos .dupNeg false 0)
      have s1 := optAttachCoreMgr_all_bounds (k := 1) (o := .pos) s0 (hEmLe .dupPos .dupNeg false 1)
      have s2 := optAttachCoreMgr_all_bounds (k := 2) (o := .neg) s1 (hEmLe .dupPos .dupNeg false 2)
      have s3 := optAttachCoreMgr_all_bounds (k := 3) (o := .neg) s2 (hEmLe .dupPos .dupNeg false 3)
      exact ⟨s3.1, s3.2.1, s3.2.2.1, Nat.le_trans s3.2.2.2 (by decide)⟩
    · simp only [↓reduceIte]
      exact ⟨(hBase0 _ _).1, (hBase0 _ _).2.1, (hBase0 _ _).2.2.1, Nat.le_trans (hBase0 _ _).2.2.2 (by decide)⟩

private theorem nativeRhs_nodes_le_4 (same : Bool) (tagA tagB : Tag) (base : Net Tag)
    (h : nativeRhs same tagA tagB = some base) :
    base.nodes.length ≤ 4 := by
  have hall : (nativeRhs same tagA tagB).all (fun n => decide (n.nodes.length ≤ 4)) = true := by
    cases same <;> cases tagA <;> cases tagB <;> decide +kernel
  rw [h] at hall
  simpa using hall

/-- Per-rule handle, dynamic `stk.length`, shift-conservation, and RHS size bounds across ALL
    `S1–S6` and `C1–C26`! -/
theorem candW2PolMixRule_handle_stk_and_size (a b : CandW2PolMixCell)
    (patch : Patch CandW2PolMixRecord CandW2PolMixMgr)
    (h : candW2PolMixRule a b = some patch) :
    netMaxVal cellMaxHandle patch.rhs ≤ max (cellMaxHandle a) (cellMaxHandle b) + 1 ∧
    netMaxVal cellStkLen patch.rhs ≤ max (max (cellStkLen a) (cellStkLen b)) 1 + max (cellMaxShift a) (cellMaxShift b) + 1 ∧
    netMaxVal cellMaxShift patch.rhs ≤ max (cellMaxShift a) (cellMaxShift b) ∧
    (patch.commit = none → patch.rhs.nodes.length ≤ 2 ∧ managerCount patch.rhs ≤ 1) ∧
    (patch.commit.isSome = true → patch.rhs.nodes.length ≤ 8 ∧ managerCount patch.rhs ≤ 4) := by
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2PolMixRule] at h
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2PolMixRule] at h
        | neg =>
          simp only [candW2PolMixRule, Option.some.injEq] at h; subst h
          cases hf : fuseManagers mA mB with
          | none =>
            refine ⟨by simp [netMaxVal], by simp [netMaxVal], by simp [netMaxVal],
              fun _ => by simp [managerCount], fun hc => by cases hc⟩
          | some pm =>
            rcases pm with ⟨orient, m⟩
            have ⟨hmH, hmS⟩ := fuseManagers_bounds mA mB orient m hf
            cases orient <;>
              (simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
                cellMaxHandle, cellStkLen, cellMaxShift, List.length_cons, List.length_nil,
                managerCount, List.countP_cons, List.countP_nil, ↓reduceIte]
               exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩)
      | core tagB rB =>
        by_cases hb : tagB.principal = .neg
        · have hne : (tagB.principal != .neg) = false := by simp [hb]
          simp only [candW2PolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbStep_bounds mA rB
          cases mA with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, cellStkLen, cellMaxShift, List.length_cons, List.length_nil,
              managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
          | afE fp fg fop fh bp bg bop bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera
              simp only [beq_self_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, cellStkLen, cellMaxShift,
                List.length_cons, List.length_nil, managerCount, List.countP_cons, List.countP_nil,
                Bool.false_eq_true]
              exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              simp only [heraB, Bool.false_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, cellStkLen, cellMaxShift,
                mgrMaxHandle, mgrMaxShift, List.length_cons, List.length_nil, managerCount,
                List.countP_cons, List.countP_nil] at habs ⊢
              exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
        · have hne : (tagB.principal != .neg) = true := by cases hp : tagB.principal <;> simp_all
          simp [candW2PolMixRule, hne] at h
  | core tagA rA =>
    cases b with
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2PolMixRule] at h
      | neg =>
        by_cases ha : tagA.principal = .pos
        · have hne : (tagA.principal != .pos) = false := by simp [ha]
          simp only [candW2PolMixRule, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          have habs := absorbStep_bounds mB rA
          cases mB with
          | afL _ _ _ _ | afR _ _ _ _ =>
            simp only [netMaxVal, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
              cellMaxHandle, cellStkLen, cellMaxShift, List.length_cons, List.length_nil,
              managerCount, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
          | afE fp fg fop fh bp bg bop bh =>
            by_cases hera : tagA = .eraPos
            · subst hera
              simp only [beq_self_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, cellStkLen, cellMaxShift,
                List.length_cons, List.length_nil, managerCount, List.countP_cons, List.countP_nil,
                Bool.false_eq_true]
              exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              simp only [heraB, Bool.false_eq_true, ↓reduceIte, netMaxVal, List.map_cons, List.map_nil,
                List.foldr_cons, List.foldr_nil, cellMaxHandle, cellStkLen, cellMaxShift,
                mgrMaxHandle, mgrMaxShift, List.length_cons, List.length_nil, managerCount,
                List.countP_cons, List.countP_nil] at habs ⊢
              exact ⟨by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩
        · have hne : (tagA.principal != .pos) = true := by cases hp : tagA.principal <;> simp_all
          simp [candW2PolMixRule, hne] at h
    | core tagB rB =>
      by_cases ha : tagA.principal = .pos
      · by_cases hb : tagB.principal = .neg
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [ha, hb]
          simp only [candW2PolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at h
          cases hnat : nativeRhs (polMixDecision rA rB) tagA tagB with
          | none => simp [hnat] at h
          | some base =>
            simp only [hnat, Option.some.injEq] at h; subst h
            have hLen := nativeRhs_nodes_le_4 _ _ _ _ hnat
            have ⟨hMax, hStk, hSh, hNodes⟩ := decorateCommitRhs_all_bounds tagA tagB
              (polMixDecision rA rB) rA rB base hLen
            have hPhys := decorateCommitRhs_phys_bound tagA tagB (polMixDecision rA rB) rA rB base
            have hMgr : managerCount (decorateCommitRhs tagA tagB (polMixDecision rA rB) rA rB base) ≤ 4 := by
              have h4 : ∀ g : Net CandW2PolMixCell, 4 * managerCount g ≤ netWeight physCellPhi g := by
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
              have := h4 (decorateCommitRhs tagA tagB (polMixDecision rA rB) rA rB base)
              omega
            refine ⟨hMax, by dsimp only [cellStkLen] at *; omega, hSh,
              fun hc => Option.noConfusion hc, fun _ => ⟨hNodes, hMgr⟩⟩
        · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
            cases hp : tagB.principal <;> simp_all
          simp [candW2PolMixRule, hcond] at h
      · have hcond : (tagA.principal != .pos || tagB.principal != .neg) = true := by
          cases hp : tagA.principal <;> simp_all
        simp [candW2PolMixRule, hcond] at h

theorem candW2PolMix_initial_bounds (A : Placement) (t : Term) :
    netMaxVal cellMaxHandle (candW2PolMixInitial A t) ≤ (compileRoot A t).nodes.length + 1 ∧
    netMaxVal cellStkLen (candW2PolMixInitial A t) ≤ 1 ∧
    netMaxVal cellMaxShift (candW2PolMixInitial A t) ≤ (compileRoot A t).nodes.length := by
  refine ⟨?_, ?_, ?_⟩
  · rw [netMaxVal_le_iff]; intro id c hmem
    obtain ⟨⟨j, tag⟩, hj, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have hlt := compileRoot_id_lt_length A t (j, tag) hj
    have hsh := initialVarShifts_le (compileRoot A t) j
    simp only [cellMaxHandle, recordMaxHandle, candW2PolMixInitRecord, PolMixOp.maxVal]; omega
  · rw [netMaxVal_le_iff]; intro id c hmem
    obtain ⟨⟨j, tag⟩, _, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    simp [cellStkLen, candW2PolMixInitRecord]
  · rw [netMaxVal_le_iff]; intro id c hmem
    obtain ⟨⟨j, tag⟩, _, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have hsh := initialVarShifts_le (compileRoot A t) j
    simp only [cellMaxShift, recordMaxShift, candW2PolMixInitRecord, PolMixOp.shiftAmount]; omega

theorem candW2PolMix_step_invariants {g h : Live candW2PolMix} {hc : HardwareCharge}
    (step : LiveMeasuredFire candW2PolMix candW2PolMixCostModel g hc h) :
    liveMaxVal cellMaxHandle h ≤ liveMaxVal cellMaxHandle g + 1 ∧
    liveMaxVal cellStkLen h ≤ max (liveMaxVal cellStkLen g) 1 + liveMaxVal cellMaxShift g + 1 ∧
    liveMaxVal cellMaxShift h ≤ liveMaxVal cellMaxShift g := by
  rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
  change MeasuredFire candW2PolMix.toMachine candW2PolMixCostModel gv hc hv at step
  change graphMaxVal cellMaxHandle hv ≤ graphMaxVal cellMaxHandle gv + 1 ∧
    graphMaxVal cellStkLen hv ≤ max (graphMaxVal cellStkLen gv) 1 + graphMaxVal cellMaxShift gv + 1 ∧
    graphMaxVal cellMaxShift hv ≤ graphMaxVal cellMaxShift gv
  cases step with
  | @fire raw i j a b patch enabled choice =>
    have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
    have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
    have haS := le_netMaxVal_of_mem cellStkLen enabled.2.1
    have hbS := le_netMaxVal_of_mem cellStkLen enabled.2.2.1
    have haK := le_netMaxVal_of_mem cellMaxShift enabled.2.1
    have hbK := le_netMaxVal_of_mem cellMaxShift enabled.2.2.1
    have hconH := netMaxVal_contract_le (cellSignature CandW2PolMixRecord CandW2PolMixMgr) cellMaxHandle raw patch.rhs i j a b
    have hconS := netMaxVal_contract_le (cellSignature CandW2PolMixRecord CandW2PolMixMgr) cellStkLen raw patch.rhs i j a b
    have hconK := netMaxVal_contract_le (cellSignature CandW2PolMixRecord CandW2PolMixMgr) cellMaxShift raw patch.rhs i j a b
    have hhs := candW2PolMixRule_handle_stk_and_size a b patch choice
    change netMaxVal cellMaxHandle (contract _ raw i j a b patch.rhs) ≤ netMaxVal cellMaxHandle raw + 1 ∧
      netMaxVal cellStkLen (contract _ raw i j a b patch.rhs) ≤
        max (netMaxVal cellStkLen raw) 1 + netMaxVal cellMaxShift raw + 1 ∧
      netMaxVal cellMaxShift (contract _ raw i j a b patch.rhs) ≤ netMaxVal cellMaxShift raw
    exact ⟨by omega, by omega, by omega⟩

private theorem length_eq_silent_plus_commit (cs : List Charge) :
    cs.length = silentCount cs + (cs.filterMap Charge.commit).length := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    rw [List.length_cons, silentCount_cons, commitCount_cons]
    cases hc : c.commit <;> simp <;> omega

/-- **Global Trace Invariants Explicitly Accounting for Unbounded Handles AND Dynamic `stk.length`!**
    Along ANY finite trace from `start candW2PolMix A t ct` with `u` commits:
    - `liveMaxVal cellMaxShift g ≤ n` (de Bruijn shifts never grow!),
    - `liveMaxVal cellMaxHandle g ≤ n + 1 + 9 * u`,
    - `liveMaxVal cellStkLen g ≤ 1 + (n + 1) * (9 * u)`! -/
theorem candW2PolMix_trace_invariants {A t} (ct : t.Closed) {pre : List HardwareCharge}
    {g : Live candW2PolMix}
    (path : Trace (LiveMeasuredFire candW2PolMix candW2PolMixCostModel) pre
      (start candW2PolMix A t ct) g) :
    let n := (compileRoot A t).nodes.length
    let u := (pre.filterMap fun e => e.base.commit).length
    liveMaxVal cellMaxShift g ≤ n ∧
    liveMaxVal cellMaxHandle g ≤ n + 1 + 9 * u ∧
    liveMaxVal cellStkLen g ≤ 1 + (n + 1) * (9 * u) := by
  let n := (compileRoot A t).nodes.length
  have hAux : ∀ {s u : Live candW2PolMix} {xs : List HardwareCharge},
      Trace (LiveMeasuredFire candW2PolMix candW2PolMixCostModel) xs s u →
      liveMaxVal cellMaxShift s ≤ n →
      liveMaxVal cellMaxShift u ≤ n ∧
      liveMaxVal cellMaxHandle u ≤ liveMaxVal cellMaxHandle s + xs.length ∧
      liveMaxVal cellStkLen u ≤ max (liveMaxVal cellStkLen s) 1 + (n + 1) * xs.length := by
    intro s u xs tr hKs
    induction tr with
    | nil => exact ⟨hKs, by simp, by simp; omega⟩
    | @cons s hc m tail u edge _ ih =>
      have ⟨hH1, hS1, hK1⟩ := candW2PolMix_step_invariants edge
      have ⟨hK2, hH2, hS2⟩ := ih (Nat.le_trans hK1 hKs)
      simp only [List.length_cons]
      have hMul : (n + 1) * (tail.length + 1) = (n + 1) * tail.length + (n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      refine ⟨hK2, by omega, ?_⟩
      omega
  have hInit := candW2PolMix_initial_bounds A t
  have ⟨hK, hH, hS⟩ := hAux path hInit.2.2
  have hLive := trace_toLiveFire path
  have hSil := candW2PolMix_silent_steps_8u ct hLive
  have hSplit := length_eq_silent_plus_commit (pre.map HardwareCharge.base)
  have hMapCom : ((pre.map HardwareCharge.base).filterMap Charge.commit).length =
      (pre.filterMap fun e => e.base.commit).length := by
    rw [List.filterMap_map]; rfl
  simp only [List.length_map, hMapCom] at hSplit hSil
  have hLenLe : pre.length ≤ 9 * (pre.filterMap fun e => e.base.commit).length := by omega
  have hMulLe : (n + 1) * pre.length ≤ (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) :=
    Nat.mul_le_mul_left (n + 1) hLenLe
  have hH0 : liveMaxVal cellMaxHandle (start candW2PolMix A t ct) ≤ n + 1 := hInit.1
  have hS0 : liveMaxVal cellStkLen (start candW2PolMix A t ct) ≤ 1 := hInit.2.1
  dsimp only [n] at hK hH hS hMulLe hH0 ⊢
  exact ⟨hK, by omega, by omega⟩

private theorem log2_n_9u_2_le (n U : Nat) :
    Nat.log2 (2 + (n + 1 + 9 * U + 1)) + 1 ≤ 5 * (Nat.log2 (2 + n + U) + 1) := by
  have h1 : 2 + (n + 1 + 9 * U + 1) ≤ 16 * (2 + n + U) := by omega
  have h2 := log2_mono h1
  have h3 := log2_mul16_le (2 + n + U)
  omega

/-- Dynamic bit-width envelope explicitly accounting for BOTH `O(log(n + u))` handles AND
    unbounded dynamic `stk.length ≤ 1 + (n + 1) * (9 * U + 1)`. -/
def polMixWidthBound (n U : Nat) : Nat :=
  305 * (Nat.log2 (2 + n + U) + 1) + 2 * (1 + (n + 1) * (9 * U + 1))

theorem polMixWidthBound_mono (n : Nat) {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) :
    polMixWidthBound n u₁ ≤ polMixWidthBound n u₂ := by
  unfold polMixWidthBound
  have hlog : Nat.log2 (2 + n + u₁) ≤ Nat.log2 (2 + n + u₂) := log2_mono (by omega)
  have hmul : (n + 1) * (9 * u₁ + 1) ≤ (n + 1) * (9 * u₂ + 1) :=
    Nat.mul_le_mul_left (n + 1) (by omega)
  omega

/-- **4-Component Model W2 Potential (`candW2PolMixPotentialComponents`)**:
    Total potential `Ψ(n, U, g) = 4 * liveWeight physCellPhi g * polMixWidthBound n U`. -/
def candW2PolMixPotentialComponents : PotentialComponentsW2 candW2PolMix where
  phiNet    n U g := liveWeight physCellPhi g * polMixWidthBound n U
  phiRope   n U g := liveWeight physCellPhi g * polMixWidthBound n U
  phiQuery  n U g := liveWeight physCellPhi g * polMixWidthBound n U
  phiMemory n U g := liveWeight physCellPhi g * polMixWidthBound n U

theorem candW2PolMixPotentialComponents_total_eq (n U : Nat) (g : Live candW2PolMix) :
    candW2PolMixPotentialComponents.total n U g =
      4 * liveWeight physCellPhi g * polMixWidthBound n U := by
  unfold PotentialComponentsW2.total candW2PolMixPotentialComponents
  dsimp only
  have h1 : ∀ a b : Nat, a * b + a * b + a * b + a * b = 4 * a * b := fun a b => by
    rw [show 4 * a = a + a + a + a by omega, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact h1 _ _

/-- **LIVE BRIDGE `B5-W2` (`candW2PolMix_ramW2Cert`)**:
    Unconditional `RAMPotentialW2.Certificate` for dynamic-stack `candW2PolMix`, explicitly
    accounting for BOTH unbounded `(scopeHandle, slot)` AND dynamic `stk.length`! -/
def candW2PolMix_ramW2Cert :
    RAMPotentialW2.Certificate candW2PolMix candW2PolMixCostModel
      (fun n U => n * polMixWidthBound n U)
      (fun n U => 76 * polMixWidthBound n U)
      polMixWidthBound where
  components := candW2PolMixPotentialComponents
  initBudget_mono n _ _ hle := Nat.mul_le_mul_left n (polMixWidthBound_mono n hle)
  stepRate_mono n _ _ hle := Nat.mul_le_mul_left 76 (polMixWidthBound_mono n hle)
  widthBound_mono n _ _ hle := polMixWidthBound_mono n hle
  initialWork A t ct U := by
    let n := (compileRoot A t).nodes.length
    rw [candW2PolMix_initial_managerCount, candW2PolMixPotentialComponents_total_eq,
      candW2PolMix_initial_liveWeight physCellPhi (fun _ _ => rfl)]
    have hInit := candW2PolMix_initial_bounds A t
    have hBits := candW2PolMixCostModel_netBits_le hInit.1 hInit.2.1
    have hLen : (candW2PolMixInitial A t).nodes.length = n := by simp [candW2PolMixInitial, n]
    rw [hLen] at hBits
    have hLog : Nat.log2 (2 + (n + 1)) + 1 ≤ 5 * (Nat.log2 (2 + n + U) + 1) := by
      have h1 := log2_n_9u_2_le n U
      have h2 := log2_mono (a := 2 + (n + 1)) (b := 2 + (n + 1 + 9 * U + 1)) (by omega)
      omega
    have hCell : 61 * (Nat.log2 (2 + (n + 1)) + 1) + 2 * 1 ≤ polMixWidthBound n U := by
      unfold polMixWidthBound
      have : 0 ≤ (n + 1) * (9 * U + 1) := Nat.zero_le _
      omega
    have hProd := Nat.mul_le_mul_left n hCell
    dsimp only [n] at hBits hProd ⊢
    change 0 + candW2PolMixCostModel.netBits (candW2PolMixInitial A t) + 4 * 0 * polMixWidthBound (compileRoot A t).nodes.length U ≤
      (compileRoot A t).nodes.length * polMixWidthBound (compileRoot A t).nodes.length U
    omega
  stepWork {A t} ct {U pre g h hc} hpre edge hU := by
    let n := (compileRoot A t).nodes.length
    let W := polMixWidthBound n U
    have hWpos : 307 ≤ W := by
      unfold W polMixWidthBound
      have h1 : 1 ≤ Nat.log2 (2 + n + U) + 1 := Nat.succ_pos _
      omega
    have hLog5 := log2_n_9u_2_le n U
    have ⟨hShiftG, hMaxG, hStkG⟩ := candW2PolMix_trace_invariants ct hpre
    have hSharp := candW2PolMix_live_sharp_step (liveMeasured_toLiveFire edge)
    rw [candW2PolMixPotentialComponents_total_eq, candW2PolMixPotentialComponents_total_eq]
    rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
    change MeasuredFire candW2PolMix.toMachine candW2PolMixCostModel gv hc hv at edge
    change graphMaxVal cellMaxShift gv ≤ n at hShiftG
    change graphMaxVal cellMaxHandle gv ≤ n + 1 + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
    change graphMaxVal cellStkLen gv ≤ 1 + (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) at hStkG
    change 2 * (if hc.base.commit.isNone then 1 else 0) + graphWeight physCellPhi hv ≤
      graphWeight physCellPhi gv + 16 * (if hc.base.commit.isSome then 1 else 0) at hSharp
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have haS := le_netMaxVal_of_mem cellStkLen enabled.2.1
      have hbS := le_netMaxVal_of_mem cellStkLen enabled.2.2.1
      have haK := le_netMaxVal_of_mem cellMaxShift enabled.2.1
      have hbK := le_netMaxVal_of_mem cellMaxShift enabled.2.2.1
      have hhs := candW2PolMixRule_handle_stk_and_size a b patch choice
      change netMaxVal cellMaxShift raw ≤ n at hShiftG
      change netMaxVal cellMaxHandle raw ≤ n + 1 + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
      change netMaxVal cellStkLen raw ≤ 1 + (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) at hStkG
      have hPreLeU : (pre.filterMap fun e => e.base.commit).length ≤ U := by
        have : (pre.filterMap fun e => e.base.commit).length ≤
            ((pre ++ [HardwareCharge.ofRule candW2PolMixCostModel a b patch]).filterMap fun e => e.base.commit).length := by
          simp [List.filterMap_append]
        exact Nat.le_trans this hU
      have hStkPre : (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) ≤ (n + 1) * (9 * U) :=
        Nat.mul_le_mul_left (n + 1) (by omega)
      have hStkStep : 1 + (n + 1) * (9 * U) + n + 1 = 1 + (n + 1) * (9 * U + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hCellToW : ∀ H S, H ≤ n + 1 + 9 * U + 1 → S ≤ 1 + (n + 1) * (9 * U + 1) →
          61 * (Nat.log2 (2 + H) + 1) + 2 * S ≤ W := by
        intro H S hHH hSS
        have hlm := log2_mono (a := 2 + H) (b := 2 + (n + 1 + 9 * U + 1)) (by omega)
        unfold W polMixWidthBound; omega
      have haB : candW2PolMixCostModel.cellBits a ≤ W :=
        Nat.le_trans (candW2PolMixCostModel_cellBits_le (H := n + 1 + 9 * U + 1) (S := 1 + (n + 1) * (9 * U + 1))
          (by omega) (by omega)) (hCellToW _ _ (Nat.le_refl _) (Nat.le_refl _))
      have hbB : candW2PolMixCostModel.cellBits b ≤ W :=
        Nat.le_trans (candW2PolMixCostModel_cellBits_le (H := n + 1 + 9 * U + 1) (S := 1 + (n + 1) * (9 * U + 1))
          (by omega) (by omega)) (hCellToW _ _ (Nat.le_refl _) (Nat.le_refl _))
      have hRhsH : netMaxVal cellMaxHandle patch.rhs ≤ n + 1 + 9 * U + 1 := by omega
      have hRhsS : netMaxVal cellStkLen patch.rhs ≤ 1 + (n + 1) * (9 * U + 1) := by
        have h1 : max (max (cellStkLen a) (cellStkLen b)) 1 ≤ 1 + (n + 1) * (9 * U) := by omega
        have h2 : max (cellMaxShift a) (cellMaxShift b) ≤ n := by omega
        omega
      have hRhsBits : candW2PolMixCostModel.netBits patch.rhs ≤ patch.rhs.nodes.length * W :=
        Nat.le_trans (candW2PolMixCostModel_netBits_le hRhsH hRhsS)
          (Nat.mul_le_mul_left _ (hCellToW _ _ (Nat.le_refl _) (Nat.le_refl _)))
      have hComp : (HardwareCharge.ofRule candW2PolMixCostModel a b patch).computeWork ≤ 3 * W := by
        change 1 + candW2PolMixCostModel.cellBits a + candW2PolMixCostModel.cellBits b + 0 ≤ 3 * W
        omega
      cases hcom : patch.commit with
      | none =>
        have ⟨hRhsNodes, hRhsMgr⟩ := hhs.2.2.2.1 hcom
        have hBorn : candW2PolMixCostModel.netBits patch.rhs ≤ 2 * W :=
          Nat.le_trans hRhsBits (Nat.mul_le_mul_right W hRhsNodes)
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_none, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hSharp
        have hPhiDrop : 4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs)) * W + 8 * W ≤
            4 * graphWeight physCellPhi (graphOf raw) * W := by
          have hMul := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hSharp)
          calc
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs)) * W + 8 * W
                = 4 * (2 + graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs))) * W := by
                    simp only [Nat.mul_add, Nat.add_mul]; omega
            _ ≤ 4 * graphWeight physCellPhi (graphOf raw) * W := hMul
        change (HardwareCharge.ofRule candW2PolMixCostModel a b patch).computeWork +
            managerCount patch.rhs + candW2PolMixCostModel.netBits patch.rhs +
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs)) * W ≤
          4 * graphWeight physCellPhi (graphOf raw) * W +
            commitCredit (76 * W) ⟨patch.commit, managerCount patch.rhs⟩
        simp only [commitCredit, hcom, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      | some act =>
        have ⟨hRhsNodes, hRhsMgr⟩ := hhs.2.2.2.2 (by simp [hcom])
        have hBorn : candW2PolMixCostModel.netBits patch.rhs ≤ 8 * W :=
          Nat.le_trans hRhsBits (Nat.mul_le_mul_right W hRhsNodes)
        simp only [HardwareCharge.ofRule, hcom, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_some, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hSharp
        have hPhiGrow : 4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs)) * W ≤
            4 * graphWeight physCellPhi (graphOf raw) * W + 64 * W := by
          have hMul := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 4 hSharp)
          calc
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs)) * W
                ≤ 4 * (graphWeight physCellPhi (graphOf raw) + 16) * W := hMul
            _ = 4 * graphWeight physCellPhi (graphOf raw) * W + 64 * W := by
                  simp only [Nat.mul_add, Nat.add_mul]
        change (HardwareCharge.ofRule candW2PolMixCostModel a b patch).computeWork +
            managerCount patch.rhs + candW2PolMixCostModel.netBits patch.rhs +
            4 * graphWeight physCellPhi (graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) raw i j a b patch.rhs)) * W ≤
          4 * graphWeight physCellPhi (graphOf raw) * W +
            commitCredit (76 * W) ⟨patch.commit, managerCount patch.rhs⟩
        simp only [commitCredit, hcom, Option.isSome_some, ↓reduceIte]
        omega
  initialWidth A t _ := by
    let n := (compileRoot A t).nodes.length
    have hInit := candW2PolMix_initial_bounds A t
    have h := candW2PolMixCostModel_maxCellBits_le hInit.1 hInit.2.1
    have hLog : Nat.log2 (2 + (n + 1)) + 1 ≤ 5 * (Nat.log2 (2 + n + 0) + 1) := by
      have h1 := log2_n_9u_2_le n 0
      have h2 := log2_mono (a := 2 + (n + 1)) (b := 2 + (n + 1 + 9 * 0 + 1)) (by omega)
      omega
    change candW2PolMixCostModel.maxCellBits (candW2PolMixInitial A t) ≤ polMixWidthBound n 0
    unfold polMixWidthBound
    dsimp only [n] at hLog ⊢
    omega
  stepWidth {A t} ct {pre g h hc} hpre edge := by
    let n := (compileRoot A t).nodes.length
    have ⟨hShiftG, hMaxG, hStkG⟩ := candW2PolMix_trace_invariants ct hpre
    rcases g with ⟨gv, _⟩; rcases h with ⟨hv, _⟩
    change MeasuredFire candW2PolMix.toMachine candW2PolMixCostModel gv hc hv at edge
    change graphMaxVal cellMaxShift gv ≤ n at hShiftG
    change graphMaxVal cellMaxHandle gv ≤ n + 1 + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
    change graphMaxVal cellStkLen gv ≤ 1 + (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) at hStkG
    cases edge with
    | @fire raw i j a b patch enabled choice =>
      change netMaxVal cellMaxShift raw ≤ n at hShiftG
      change netMaxVal cellMaxHandle raw ≤ n + 1 + 9 * (pre.filterMap fun e => e.base.commit).length at hMaxG
      change netMaxVal cellStkLen raw ≤ 1 + (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) at hStkG
      have haH := le_netMaxVal_of_mem cellMaxHandle enabled.2.1
      have hbH := le_netMaxVal_of_mem cellMaxHandle enabled.2.2.1
      have haS := le_netMaxVal_of_mem cellStkLen enabled.2.1
      have hbS := le_netMaxVal_of_mem cellStkLen enabled.2.2.1
      have haK := le_netMaxVal_of_mem cellMaxShift enabled.2.1
      have hbK := le_netMaxVal_of_mem cellMaxShift enabled.2.2.1
      have hhs := candW2PolMixRule_handle_stk_and_size a b patch choice
      let u' := ((pre ++ [HardwareCharge.ofRule candW2PolMixCostModel a b patch]).filterMap fun e => e.base.commit).length
      have hUge : (pre.filterMap fun e => e.base.commit).length ≤ u' := by
        simp [u', List.filterMap_append]
      have hStkPre : (n + 1) * (9 * (pre.filterMap fun e => e.base.commit).length) ≤ (n + 1) * (9 * u') :=
        Nat.mul_le_mul_left (n + 1) (by omega)
      have hStkStep : 1 + (n + 1) * (9 * u') + n + 1 = 1 + (n + 1) * (9 * u' + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hLog5 := log2_n_9u_2_le n u'
      have hToW : 61 * (Nat.log2 (2 + (n + 1 + 9 * u' + 1)) + 1) + 2 * (1 + (n + 1) * (9 * u' + 1)) ≤
          polMixWidthBound n u' := by
        unfold polMixWidthBound; omega
      have haB : candW2PolMixCostModel.cellBits a ≤ polMixWidthBound n u' :=
        Nat.le_trans (candW2PolMixCostModel_cellBits_le (H := n + 1 + 9 * u' + 1) (S := 1 + (n + 1) * (9 * u' + 1))
          (by omega) (by omega)) hToW
      have hbB : candW2PolMixCostModel.cellBits b ≤ polMixWidthBound n u' :=
        Nat.le_trans (candW2PolMixCostModel_cellBits_le (H := n + 1 + 9 * u' + 1) (S := 1 + (n + 1) * (9 * u' + 1))
          (by omega) (by omega)) hToW
      have hrB : candW2PolMixCostModel.maxCellBits patch.rhs ≤ polMixWidthBound n u' :=
        Nat.le_trans (candW2PolMixCostModel_maxCellBits_le (H := n + 1 + 9 * u' + 1) (S := 1 + (n + 1) * (9 * u' + 1))
          (by omega) (by
            have h1 : max (max (cellStkLen a) (cellStkLen b)) 1 ≤ 1 + (n + 1) * (9 * u') := by omega
            have h2 : max (cellMaxShift a) (cellMaxShift b) ≤ n := by omega
            omega)) hToW
      change max (max (candW2PolMixCostModel.cellBits a) (candW2PolMixCostModel.cellBits b))
          (candW2PolMixCostModel.maxCellBits patch.rhs) ≤ polMixWidthBound n u'
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨haB, hbB⟩, hrB⟩

theorem candW2PolMix_peakWidth :
    PeakWidthBoundW2 candW2PolMix candW2PolMixCostModel polMixWidthBound :=
  candW2PolMix_ramW2Cert.peakWidthW2

/-- **Unconditional Cubic `PolyRAM` (`O((1 + n + u)^3)`) Explicitly Accounting for Dynamic `stk.length`!** -/
theorem candW2PolMix_polyRAM {o : Oracle} {read : Observer CandW2PolMixRecord CandW2PolMixMgr}
    {obs : ReferenceObservation} (sim : Refinement o candW2PolMix read obs) :
    PolyRAM o candW2PolMix candW2PolMixCostModel := by
  refine candW2PolMix_ramW2Cert.polyRAM (C := 47880) (k := 3) sim (fun n u => ?_)
  let M := 1 + n + u
  have hM1 : 1 ≤ M := by omega
  have hLog : Nat.log2 (2 + n + u) + 1 ≤ 2 * M := by
    have hle := Nat.log2_le_self (2 + n + u)
    by_cases h0 : n + u = 0
    · have hn : n = 0 := by omega
      have hu : u = 0 := by omega
      simp [M, hn, hu]; decide
    · omega
  have hProd : (n + 1) * (9 * u + 1) ≤ 9 * (M * M) := by
    have h1 : n + 1 ≤ M := by omega
    have h2 : 9 * u + 1 ≤ 9 * M := by omega
    calc (n + 1) * (9 * u + 1) ≤ M * (9 * M) := Nat.mul_le_mul h1 h2
      _ = 9 * (M * M) := by ac_rfl
  have hMM : M ≤ M * M := Nat.le_mul_of_pos_right M hM1
  have hW : polMixWidthBound n u ≤ 630 * (M * M) := by
    unfold polMixWidthBound
    omega
  have hLHS : n * polMixWidthBound n u + u * (76 * polMixWidthBound n u) ≤ 76 * M * polMixWidthBound n u := by
    have h1 : n * polMixWidthBound n u + u * (76 * polMixWidthBound n u) = (n + 76 * u) * polMixWidthBound n u := by
      rw [Nat.add_mul]; ac_rfl
    rw [h1]
    exact Nat.mul_le_mul_right _ (by omega)
  have hCube : M ^ 3 = M * (M * M) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
  unfold polyBound
  change n * polMixWidthBound n u + u * (76 * polMixWidthBound n u) ≤ 47880 * M ^ 3
  rw [hCube]
  calc n * polMixWidthBound n u + u * (76 * polMixWidthBound n u)
      ≤ 76 * M * polMixWidthBound n u := hLHS
    _ ≤ 76 * M * (630 * (M * M)) := Nat.mul_le_mul_left _ hW
    _ = 47880 * (M * (M * M)) := by ac_rfl

/-- **Exact Log-Stack Upgrade**: On any trace whose dynamic `stk.length` stays `O(log(2 + n + u))`,
    peak cell bit-width is `O(log(2 + n + u))` (directly linking `candW2PolMix` to `LogWidthRAM`)! -/
theorem candW2PolMix_cellBits_logWidth_of_logStk {A t} (ct : t.Closed) {pre : List HardwareCharge}
    {g : Live candW2PolMix} {c_s : Nat}
    (path : Trace (LiveMeasuredFire candW2PolMix candW2PolMixCostModel) pre
      (start candW2PolMix A t ct) g)
    (hLogStk : liveMaxVal cellStkLen g ≤
      c_s * (Nat.log2 (2 + (compileRoot A t).nodes.length + (pre.filterMap fun e => e.base.commit).length) + 1)) :
    ∀ (raw : Net CandW2PolMixCell), graphOf raw = g.val →
      candW2PolMixCostModel.maxCellBits raw ≤
        (305 + 2 * c_s) *
          (Nat.log2 (2 + (compileRoot A t).nodes.length + (pre.filterMap fun e => e.base.commit).length) + 1) := by
  intro raw hraw
  let n := (compileRoot A t).nodes.length
  let u := (pre.filterMap fun e => e.base.commit).length
  have ⟨_, hMaxG, _⟩ := candW2PolMix_trace_invariants ct path
  have hMaxRaw : netMaxVal cellMaxHandle raw ≤ n + 1 + 9 * u + 1 := by
    have : netMaxVal cellMaxHandle raw = liveMaxVal cellMaxHandle g := by
      unfold liveMaxVal; rw [← hraw]; rfl
    omega
  have hStkRaw : netMaxVal cellStkLen raw ≤ c_s * (Nat.log2 (2 + n + u) + 1) := by
    have : netMaxVal cellStkLen raw = liveMaxVal cellStkLen g := by
      unfold liveMaxVal; rw [← hraw]; rfl
    rw [this]; exact hLogStk
  have hB := candW2PolMixCostModel_maxCellBits_le hMaxRaw hStkRaw
  have hLog5 := log2_n_9u_2_le n u
  calc candW2PolMixCostModel.maxCellBits raw
      ≤ 61 * (Nat.log2 (2 + (n + 1 + 9 * u + 1)) + 1) + 2 * (c_s * (Nat.log2 (2 + n + u) + 1)) := hB
    _ ≤ 61 * (5 * (Nat.log2 (2 + n + u) + 1)) + 2 * (c_s * (Nat.log2 (2 + n + u) + 1)) := by omega
    _ = (305 + 2 * c_s) * (Nat.log2 (2 + n + u) + 1) := by
        rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]

end PolMixHardwareAndRAM

end S8S10.PolMixBridge.Machine

/-! ============================================================================
    PART 4 — Live BipolarAF Manager Drain, `erase_comm`, `10/10` `S8S10.Refinement`,
             & Oracle-Transfer Transport (WITH Non-Zero Live Manager Firing!)
    ============================================================================ -/

namespace S8S10.PolMixBridge.Refinement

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
open S8S10.PolMixBridge.Helpers
open S8S10.PolMixBridge.RAMPotentialW2
open S8S10.PolMixBridge.Algebra
open S8S10.PolMixBridge.Machine

/-! ### 4.1 Exact POL_MIX Dynamic-Stack Pairing Oracle (`polMixOracle`) & Post-Absorption Decode -/

/-- Exact one-frame advance of the unbounded Thompson-$F^+$ + BipolarAF coordinate table,
    recording the post-absorption coordinates after live BipolarAF managers fire. -/
def candW2PolMixAdvance (old : Nat → Tag → CandW2PolMixRecord) (f : Frame)
    (id : Nat) (tag : Tag) : CandW2PolMixRecord :=
  if id < f.before.nextId then old id tag
  else
    let rA := old f.positiveId f.action.positive
    let rB := old f.negativeId f.action.negative
    let same := polMixDecision rA rB
    absorbedChildRecord f.action.positive f.action.negative same rA rB (id - f.before.nextId) tag

/-- Reconstruct the exact post-absorption `CandW2PolMixRecord` coordinate table from history. -/
def candW2PolMixHistory (initNet : Net Tag) : List Frame → Nat → Tag → CandW2PolMixRecord
  | [] => candW2PolMixInitRecord initNet
  | f :: fs => candW2PolMixAdvance (candW2PolMixHistory initNet fs) f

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
def candW2PolMixRecords (r : RefState) : Nat → Tag → CandW2PolMixRecord :=
  candW2PolMixHistory (refInitialNet r) r.past

/-- **Concrete Genuine POL_MIX Dynamic-Stack Pairing Oracle (`polMixOracle : S8S10.Oracle`)**:
    Evaluates `polMixDecision` (`scopeHandle == scopeHandle && slot == slot && stripOnes stk == stripOnes stk`) on the
    unbounded Thompson-$F^+$ + BipolarAF coordinates reconstructed at `(i, .dupPos)` and
    `(j, .dupNeg)`. -/
def polMixOracle : Oracle :=
  fun r i j => polMixDecision (candW2PolMixRecords r i .dupPos) (candW2PolMixRecords r j .dupNeg)

/-- Canonical silent-quiescent (post-manager-absorption) `candW2PolMix` net decoded from `r`. -/
def candW2PolMixDecode (r : RefState) : Net CandW2PolMixCell :=
  ⟨r.net.nodes.map (fun (i, a) => (i, .core a (candW2PolMixRecords r i a))), r.net.wires⟩

theorem candW2PolMixDecode_initial (A : Placement) (t : Term) :
    candW2PolMixDecode (refInit A t) = candW2PolMix.initial A t := rfl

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
def updateCoreRecord (g : Net CandW2PolMixCell) (cId : Nat) (r' : CandW2PolMixRecord) :
    Net CandW2PolMixCell :=
  ⟨g.nodes.map fun (n, c) =>
    if n == cId then
      match c with
      | .core t _ => (n, .core t r')
      | .manager s m => (n, .manager s m)
    else (n, c), g.wires⟩

/-- Insert a live core-facing BipolarAF manager `(fid, .manager orient m)` directly onto
    core cell `cId`'s principal port `(.port cId 0)`. -/
def insertCoreMgrWithId (g : Net CandW2PolMixCell) (cId fid : Nat) (orient : Polarity)
    (m : CandW2PolMixMgr) : Net CandW2PolMixCell :=
  ⟨(fid, .manager orient m) :: g.nodes,
   (.port fid 0, .port cId 0) :: g.wires.map fun (u, v) => (replacePort0 cId fid u, replacePort0 cId fid v)⟩

private theorem updateCoreRecord_stripPayload (g : Net CandW2PolMixCell) (cId : Nat) (r' : CandW2PolMixRecord) :
    (updateCoreRecord g cId r').mapLabels stripPayload = g.mapLabels stripPayload := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split
  · cases c <;> rfl
  · rfl

theorem updateCoreRecord_wellFormed {g : Net CandW2PolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary)
    (cId : Nat) (r' : CandW2PolMixRecord) :
    (updateCoreRecord g cId r').WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary := by
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2PolMixRecord CandW2PolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary (updateCoreRecord g cId r')
  have h2 := mapLabels_wellFormed_iff (cellSignature CandW2PolMixRecord CandW2PolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary g
  rw [updateCoreRecord_stripPayload] at h1
  exact h1.mp (h2.mpr wf)

theorem updateCoreRecord_nextId (g : Net CandW2PolMixCell) (cId : Nat) (r' : CandW2PolMixRecord) :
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

private theorem updateCoreRecord_mem_self {g : Net CandW2PolMixCell} {cId : Nat} {tag : Tag}
    {r r' : CandW2PolMixRecord} (hMem : (cId, .core tag r) ∈ g.nodes) :
    (cId, .core tag r') ∈ (updateCoreRecord g cId r').nodes := by
  unfold updateCoreRecord
  dsimp only
  exact List.mem_map.mpr ⟨(cId, .core tag r), hMem, by simp⟩

private theorem updateCoreRecord_mem_ne {g : Net CandW2PolMixCell} {cId n : Nat} {c : CandW2PolMixCell}
    {r' : CandW2PolMixRecord} (hne : n ≠ cId) (hMem : (n, c) ∈ g.nodes) :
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

private theorem insertCoreMgrWithId_hasWire_iff (g : Net CandW2PolMixCell)
    (cId fid : Nat) (orient : Polarity) (m : CandW2PolMixMgr) (u v : Endpoint) :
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

private theorem insertCoreMgrWithId_wellFormed {g : Net CandW2PolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary)
    {cId fid : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid)
    (m : CandW2PolMixMgr) :
    (insertCoreMgrWithId g cId fid tag.principal.flip m).WellFormed
      (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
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

private theorem aux_slot_lt_of_wf {g : Net CandW2PolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary)
    {cId s : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes)
    (he : Endpoint.port cId (s + 1) ∈ ends g.wires) : s < tag.aux.length := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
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

private theorem rename_residents_swap_perm {g : Net CandW2PolMixCell}
    (hNdN : (g.nodes.map Prod.fst).Nodup)
    {cId fid fid' : Nat} {tag : Tag} {r r' : CandW2PolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid) (hLt : fid < fid') :
    (((g.nodes.filter fun (p : Nat × CandW2PolMixCell) => p.1 != cId).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) ++
      [(cId, Cell.core tag r')]).Perm (updateCoreRecord g cId r').nodes := by
  have hFilt : (g.nodes.filter fun (p : Nat × CandW2PolMixCell) => p.1 != cId).map (fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) =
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
    have hAllLt : ∀ xs : List (Nat × CandW2PolMixCell),
        (xs.map Prod.fst).Nodup → (cId, .core tag r) ∈ xs →
        (xs.map fun (p : Nat × CandW2PolMixCell) => if p.1 == cId then match p.2 with | .core t _ => (p.1, .core t r') | .manager s m => (p.1, .manager s m) else p).Perm
          ((cId, .core tag r') :: xs.filter (fun n => n.1 != cId)) := by
      intro xs nd hm
      induction xs with
      | nil => cases hm
      | cons hd tl ih =>
        rcases hd with ⟨n, c⟩
        rcases List.nodup_cons.mp nd with ⟨hnot, htl⟩
        rcases List.mem_cons.mp hm with heq | hmem
        · cases heq
          have hMapTl : (tl.map fun (p : Nat × CandW2PolMixCell) => if p.1 == cId then match p.2 with | .core t _ => (p.1, .core t r') | .manager s m => (p.1, .manager s m) else p) = tl := by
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
private theorem drain_one_coreFacingMgr_pure {g : Net CandW2PolMixCell}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hFresh : g.nextId ≤ fid)
    {m : CandW2PolMixMgr} (hPure : ∀ a b c d e f g' h', m ≠ .afE a b c d e f g' h') :
    Fire candW2PolMix.toMachine (graphOf (insertCoreMgrWithId g cId fid tag.principal.flip m)) ⟨none, 0⟩
      (graphOf (updateCoreRecord g cId (absorbStep m r))) := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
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
    let rhs : Net CandW2PolMixCell := ⟨[(0, .core tag r')], (.port 0 0, .pin k) :: auxWires⟩
    have hRule : candW2PolMix.rule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩ := by
      change candW2PolMixRule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩
      cases m with
      | afL _ _ _ _ => simp [candW2PolMixRule, hp, rhs, auxWires, k, r']
      | afR _ _ _ _ => simp [candW2PolMixRule, hp, rhs, auxWires, k, r']
      | afE a b c d e f' g' h' => exact (hPure a b c d e f' g' h' rfl).elim
    have hFire := Fire.fire (B := candW2PolMix.toMachine) hAct hRule
    have hMC : managerCount rhs = 0 := rfl
    have hVal : ValidRHS sig (.core tag r) (.manager .neg m) rhs := candW2PolMix.typed _ _ _ hRule
    let g2 := contract sig g1 cId fid (.core tag r) (.manager .neg m) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf h := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfh ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2PolMixCell) => n.1 != cId && n.1 != fid) ++
            [(fid', Cell.core tag r')]).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)).Perm h.nodes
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
    change Fire candW2PolMix.toMachine (graphOf g1) ⟨none, 0⟩ (graphOf g2) at hFire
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
    let rhs : Net CandW2PolMixCell := ⟨[(0, .core tag r')], (.port 0 0, .pin 0) :: auxWires⟩
    have hRule : candW2PolMix.rule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩ := by
      change candW2PolMixRule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩
      cases m with
      | afL _ _ _ _ => simp [candW2PolMixRule, hp, rhs, auxWires, k, r']
      | afR _ _ _ _ => simp [candW2PolMixRule, hp, rhs, auxWires, k, r']
      | afE a b c d e f' g' h' => exact (hPure a b c d e f' g' h' rfl).elim
    have hFire := Fire.fire (B := candW2PolMix.toMachine) hAct hRule
    have hMC : managerCount rhs = 0 := rfl
    have hVal : ValidRHS sig (.manager .pos m) (.core tag r) rhs := candW2PolMix.typed _ _ _ hRule
    let g2 := contract sig g1 fid cId (.manager .pos m) (.core tag r) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf h := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfh ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2PolMixCell) => n.1 != fid && n.1 != cId) ++
            [(fid', Cell.core tag r')]).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)).Perm h.nodes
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
    change Fire candW2PolMix.toMachine (graphOf g1) ⟨none, 0⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.neg.flip m := by simp [g1, hp]
    rw [hG1] at hFire
    exact hFire

/-- First silent step (`S4`/`S5`) of a two-token `afE` core-facing BipolarAF manager onto a
    non-erasure core cell `cId`, absorbing the left token and spawning a live core-facing `afR`! -/
private theorem drain_one_coreFacingMgr_afE_step {g : Net CandW2PolMixCell}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (hFresh : g.nextId ≤ fid)
    (ap ag : Bool) (aop : PolMixOp) (ah : Nat) (bp bg : Bool) (bop : PolMixOp) (bh : Nat) :
    Fire candW2PolMix.toMachine
      (graphOf (insertCoreMgrWithId g cId fid tag.principal.flip (.afE ap ag aop ah bp bg bop bh)))
      ⟨none, 1⟩
      (graphOf (insertCoreMgrWithId (updateCoreRecord g cId (absorbStep (.afE ap ag aop ah bp bg bop bh) r))
        cId ((insertCoreMgrWithId g cId fid tag.principal.flip (.afE ap ag aop ah bp bg bop bh)).nextId + 1)
        tag.principal.flip (.afR bp bg bop bh))) := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
  let m := CandW2PolMixMgr.afE ap ag aop ah bp bg bop bh
  let mR := CandW2PolMixMgr.afR bp bg bop bh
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
    let rhs : Net CandW2PolMixCell :=
      ⟨[(0, .core tag r'), (1, .manager .neg mR)],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin k) :: auxWires⟩
    have hRule : candW2PolMix.rule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩ := by
      change candW2PolMixRule (.core tag r) (.manager .neg m) = some ⟨rhs, none⟩
      have hneE : (tag == .eraPos) = false := beq_false_of_ne hNotEra.1
      simp [candW2PolMixRule, hp, hneE, m, mR, rhs, auxWires, k, r']
    have hFire := Fire.fire (B := candW2PolMix.toMachine) hAct hRule
    have hMC : managerCount rhs = 1 := rfl
    have hVal : ValidRHS sig (.core tag r) (.manager .neg m) rhs := candW2PolMix.typed _ _ _ hRule
    let g2 := contract sig g1 cId fid (.core tag r) (.manager .neg m) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf gMid := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfMid ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2PolMixCell) => n.1 != cId && n.1 != fid) ++
            [(fid', Cell.core tag r'), (fid2, Cell.manager .neg mR)]).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)).Perm gMid.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != cId && n.1 != fid) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != cId && n.1 != fid)) = _
          simp [hResFilt]
        rw [hF1, List.map_append]
        have hP := rename_residents_swap_perm hNdN hMem hFresh hLtFid (r' := r')
        have hPair : (([(fid', Cell.core tag r'), (fid2, Cell.manager .neg mR)] : List (Nat × CandW2PolMixCell)).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) =
            [(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)] := by
          simp [swapId_self_right, hSwapFid2]
        rw [hPair]
        have hPerm1 : (((g.nodes.filter fun (p : Nat × CandW2PolMixCell) => p.1 != cId).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) ++
            [(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)]).Perm
            ((fid2, Cell.manager .neg mR) ::
              (((g.nodes.filter fun (p : Nat × CandW2PolMixCell) => p.1 != cId).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) ++
               [(cId, Cell.core tag r')])) := by
          rw [show ([(cId, Cell.core tag r'), (fid2, Cell.manager .neg mR)] : List (Nat × CandW2PolMixCell)) = [(cId, Cell.core tag r')] ++ [(fid2, Cell.manager .neg mR)] from rfl,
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
    change Fire candW2PolMix.toMachine (graphOf g1) ⟨none, 1⟩ (graphOf g2) at hFire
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
    let rhs : Net CandW2PolMixCell :=
      ⟨[(0, .core tag r'), (1, .manager .pos mR)],
       (.port 1 0, .port 0 0) :: (.port 1 1, .pin 0) :: auxWires⟩
    have hRule : candW2PolMix.rule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩ := by
      change candW2PolMixRule (.manager .pos m) (.core tag r) = some ⟨rhs, none⟩
      have hneE : (tag == .eraNeg) = false := beq_false_of_ne hNotEra.2
      simp [candW2PolMixRule, hp, hneE, m, mR, rhs, auxWires, k, r']
    have hFire := Fire.fire (B := candW2PolMix.toMachine) hAct hRule
    have hMC : managerCount rhs = 1 := rfl
    have hVal : ValidRHS sig (.manager .pos m) (.core tag r) rhs := candW2PolMix.typed _ _ _ hRule
    let g2 := contract sig g1 fid cId (.manager .pos m) (.core tag r) rhs
    have wf2 : g2.WellFormed sig [.neg] := contract_wellFormed wf1 hAct hVal
    have hEq : graphOf g2 = graphOf gMid := by
      refine ContractWirePath.graphOf_eq_of_names f wf2 wfMid ?_ ?_
      · change ((g1.nodes.filter (fun (n : Nat × CandW2PolMixCell) => n.1 != fid && n.1 != cId) ++
            [(fid', Cell.core tag r'), (fid2, Cell.manager .pos mR)]).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)).Perm gMid.nodes
        have hF1 : g1.nodes.filter (fun n => n.1 != fid && n.1 != cId) =
            g.nodes.filter (fun n => n.1 != cId) := by
          change (((fid, .manager tag.principal.flip m) :: g.nodes).filter (fun n => n.1 != fid && n.1 != cId)) = _
          simp [hResFilt2]
        rw [hF1, List.map_append]
        have hP := rename_residents_swap_perm hNdN hMem hFresh hLtFid (r' := r')
        have hPair : (([(fid', Cell.core tag r'), (fid2, Cell.manager .pos mR)] : List (Nat × CandW2PolMixCell)).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) =
            [(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)] := by
          simp [swapId_self_right, hSwapFid2]
        rw [hPair]
        have hPerm1 : (((g.nodes.filter fun (p : Nat × CandW2PolMixCell) => p.1 != cId).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) ++
            [(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)]).Perm
            ((fid2, Cell.manager .pos mR) ::
              (((g.nodes.filter fun (p : Nat × CandW2PolMixCell) => p.1 != cId).map fun (p : Nat × CandW2PolMixCell) => (swapId cId fid' p.1, p.2)) ++
               [(cId, Cell.core tag r')])) := by
          rw [show ([(cId, Cell.core tag r'), (fid2, Cell.manager .pos mR)] : List (Nat × CandW2PolMixCell)) = [(cId, Cell.core tag r')] ++ [(fid2, Cell.manager .pos mR)] from rfl,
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
    change Fire candW2PolMix.toMachine (graphOf g1) ⟨none, 1⟩ (graphOf g2) at hFire
    rw [hEq] at hFire
    have hG1 : g1 = insertCoreMgrWithId g cId fid Polarity.neg.flip m := by simp [g1, hp]
    have hGM : gMid = insertCoreMgrWithId gUpd cId ((insertCoreMgrWithId g cId fid Polarity.neg.flip m).nextId + 1) Polarity.neg.flip mR := by
      simp [gMid, fid2, fid', g1, hp]
    rw [hG1, hGM] at hFire
    exact hFire

/-- Complete live silent drain of ANY core-facing BipolarAF manager (`afL`/`afR`: 1 silent step;
    `afE`: 2 silent steps `S4`/`S5` then `S1`/`S2`!) onto core cell `cId`, producing exact
    post-absorption record `absorbMgr m r`. -/
theorem drain_one_coreFacingMgr {g : Net CandW2PolMixCell}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])
    {cId fid : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (cId, .core tag r) ∈ g.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (hFresh : g.nextId ≤ fid) (m : CandW2PolMixMgr)
    (s1 : Live candW2PolMix)
    (hs1 : s1.val = graphOf (insertCoreMgrWithId g cId fid tag.principal.flip m)) :
    ∃ (cs : List Charge) (s2 : Live candW2PolMix),
      Trace (LiveFire candW2PolMix) cs s1 s2 ∧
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
    let m := CandW2PolMixMgr.afE ap ag aop ah bp bg bop bh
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
private theorem contract_attachCoreMgr_hasWire {g rhs : Net CandW2PolMixCell}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])
    {i j : Nat} {a b : CandW2PolMixCell} (hAct : ActiveAt (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2PolMixRecord CandW2PolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (m : CandW2PolMixMgr) (u v : Endpoint) :
    let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
    let rhs' := attachCoreMgr k tag.principal.flip m rhs
    let g0 := contract sig g i j a b rhs
    (contract sig g i j a b rhs').HasWire u v ↔
      (insertCoreMgrWithId g0 (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m).HasWire u v := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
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

/-! ### 4.3 Commit + Full Multi-Layer Live BipolarAF Manager Drain (`candW2PolMixDecode_commit_drain`) -/

private theorem optAttachCoreMgr_valid {a b : CandW2PolMixCell} {rhs : Net CandW2PolMixCell}
    (hVal : ValidRHS (cellSignature CandW2PolMixRecord CandW2PolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (om : Option CandW2PolMixMgr) :
    ValidRHS (cellSignature CandW2PolMixRecord CandW2PolMixMgr) a b (optAttachCoreMgr k tag.principal.flip om rhs) := by
  cases om with
  | none => exact hVal
  | some m => exact insertCoreMgrWithId_wellFormed hVal hMem (Nat.le_refl _) m

/-- Update core cell records across a net by `upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord`,
    leaving all node IDs, tags, manager nodes, and wires completely unchanged. -/
def mapCoreRecords (g : Net CandW2PolMixCell)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord) : Net CandW2PolMixCell :=
  ⟨g.nodes.map fun (n, c) =>
    match c with
    | .core t r => (n, .core t (upd n t r))
    | .manager s m => (n, .manager s m), g.wires⟩

private theorem mapCoreRecords_stripPayload (g : Net CandW2PolMixCell)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord) :
    (mapCoreRecords g upd).mapLabels stripPayload = g.mapLabels stripPayload := by
  rcases g with ⟨ns, ws⟩
  unfold mapCoreRecords Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  cases c <;> rfl

private theorem mapCoreRecords_wellFormed {g : Net CandW2PolMixCell} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord) :
    (mapCoreRecords g upd).WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) boundary := by
  have h1 := mapLabels_wellFormed_iff (cellSignature CandW2PolMixRecord CandW2PolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary (mapCoreRecords g upd)
  have h2 := mapLabels_wellFormed_iff (cellSignature CandW2PolMixRecord CandW2PolMixMgr)
    (cellSignature Unit Unit) stripPayload (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl)
    boundary g
  rw [mapCoreRecords_stripPayload] at h1
  exact h1.mp (h2.mpr wf)

private theorem mapCoreRecords_nextId (g : Net CandW2PolMixCell)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord) :
    (mapCoreRecords g upd).nextId = g.nextId := by
  rcases g with ⟨ns, ws⟩
  unfold mapCoreRecords Net.nextId; dsimp only
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, c⟩
    cases c <;> exact congrArg (max (n + 1)) ih

private theorem updateCoreRecord_mapCoreRecords (g : Net CandW2PolMixCell)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord) (cId : Nat) (r' : CandW2PolMixRecord) :
    updateCoreRecord (mapCoreRecords g upd) cId r' =
      mapCoreRecords g (fun n t r => if n == cId then r' else upd n t r) := by
  rcases g with ⟨ns, ws⟩
  unfold updateCoreRecord mapCoreRecords
  simp only [List.map_map, Net.mk.injEq, and_true]
  refine List.map_congr_left fun ⟨n, c⟩ _ => ?_
  dsimp only [Function.comp_apply]
  cases c <;> by_cases h : (n == cId) = true <;> simp [h]

private theorem contract_attachCoreMgr_mapCoreRecords {g rhs : Net CandW2PolMixCell}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])
    {i j : Nat} {a b : CandW2PolMixCell} (hAct : ActiveAt (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2PolMixRecord CandW2PolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (m : CandW2PolMixMgr)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord) :
    let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
    let rhs' := attachCoreMgr k tag.principal.flip m rhs
    let g0 := contract sig g i j a b rhs
    graphOf (mapCoreRecords (contract sig g i j a b rhs') upd) =
      graphOf (insertCoreMgrWithId (mapCoreRecords g0 upd) (g.nextId + k) (g.nextId + rhs.nextId) tag.principal.flip m) := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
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
        ((rhs.nextId, Cell.manager tag.principal.flip m) :: rhs.nodes).map (fun (p : Nat × CandW2PolMixCell) => (g.nextId + p.1, p.2))).Perm _
      simp only [List.map_cons]; exact List.perm_middle
    let fn : Nat × CandW2PolMixCell → Nat × CandW2PolMixCell := fun (n, c) =>
      match c with
      | .core t r => (n, .core t (upd n t r))
      | .manager s mg => (n, .manager s mg)
    simpa [mapCoreRecords, insertCoreMgrWithId, fn] using hP.map fn
  · intro u v
    exact contract_attachCoreMgr_hasWire wf hAct hVal hMem m u v

private def optAbsorbMgr (om : Option CandW2PolMixMgr) (r : CandW2PolMixRecord) : CandW2PolMixRecord :=
  match om with
  | none => r
  | some m => absorbMgr m r

private theorem peel_layer_mapCoreRecords {g rhs : Net CandW2PolMixCell}
    (wf : g.WellFormed (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])
    {i j : Nat} {a b : CandW2PolMixCell}
    (hAct : ActiveAt (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b)
    (hVal : ValidRHS (cellSignature CandW2PolMixRecord CandW2PolMixMgr) a b rhs)
    {k : Nat} {tag : Tag} {r : CandW2PolMixRecord}
    (hMem : (k, .core tag r) ∈ rhs.nodes) (hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg)
    (om : Option CandW2PolMixMgr)
    (upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord)
    (hUpdK : upd (g.nextId + k) tag r = r)
    (s1 : Live candW2PolMix)
    (hs1 : s1.val = graphOf (mapCoreRecords
      (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b
        (optAttachCoreMgr k tag.principal.flip om rhs)) upd)) :
    ∃ (cs : List Charge) (s2 : Live candW2PolMix),
      Trace (LiveFire candW2PolMix) cs s1 s2 ∧
      cs.filterMap Charge.commit = [] ∧
      s2.val = graphOf (mapCoreRecords
        (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b rhs)
        (fun n t r0 => if n == g.nextId + k then optAbsorbMgr om r else upd n t r0)) := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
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
    (lbl : Nat → Tag → CandW2PolMixRecord)
    (childLbl : Nat → Tag → CandW2PolMixRecord) :
    let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
    let gCore : Net CandW2PolMixCell := ⟨base.nodes.map (fun (n, t) => (n, .core t (lbl n t))), base.wires⟩
    let rhsCore : Net CandW2PolMixCell := ⟨rhs.nodes.map (fun (k, t) => (k, .core t (childLbl k t))), rhs.wires⟩
    contract sig gCore i j (.core a (lbl i a)) (.core b (lbl j b)) rhsCore =
      ⟨(contract nativeSignature base i j a b rhs).nodes.map (fun (n, t) =>
        (n, .core t (if n < base.nextId then lbl n t else childLbl (n - base.nextId) t))),
       (contract nativeSignature base i j a b rhs).wires⟩ := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
  let gCore : Net CandW2PolMixCell := ⟨base.nodes.map (fun (n, t) => (n, .core t (lbl n t))), base.wires⟩
  let rhsCore : Net CandW2PolMixCell := ⟨rhs.nodes.map (fun (k, t) => (k, .core t (childLbl k t))), rhs.wires⟩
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
    · have hF1 : ((base.nodes.map fun (n, t) => (n, (Cell.core t (lbl n t) : CandW2PolMixCell))).filter
          fun v => v.1 != i && v.1 != j) =
          (base.nodes.filter fun v => v.1 != i && v.1 != j).map (fun (n, t) => (n, Cell.core t (lbl n t))) := by
        induction base.nodes with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨n, t⟩
          by_cases h : (n != i && n != j) = true <;> simp [h, ih]
      change ((base.nodes.map fun (n, t) => (n, (Cell.core t (lbl n t) : CandW2PolMixCell))).filter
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

private theorem emittedCoreMgr_none_other (a b : Tag) (same : Bool) (rA rB : CandW2PolMixRecord) (k : Nat)
    (h1 : ¬ (a = .lam ∧ b = .dupNeg)) (h2 : ¬ (a = .lapp ∧ b = .dupNeg))
    (h3 : ¬ (a = .dupPos ∧ b = .app)) (h4 : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    emittedCoreMgr a b same rA rB k = none := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim (h1 ⟨rfl, rfl⟩) | exact False.elim (h2 ⟨rfl, rfl⟩)
          | exact False.elim (h3 ⟨rfl, rfl⟩) | exact False.elim (h4 ⟨rfl, rfl⟩)

private theorem decorateCommitRhs_eq_raw_other (a b : Tag) (same : Bool) (rA rB : CandW2PolMixRecord) (base : Net Tag)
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

private theorem mem_optAttachCoreMgr_of_mem {k : Nat} {orient : Polarity} {om : Option CandW2PolMixMgr}
    {rhs : Net CandW2PolMixCell} {p : Nat × CandW2PolMixCell} (h : p ∈ rhs.nodes) :
    p ∈ (optAttachCoreMgr k orient om rhs).nodes := by
  cases om with
  | none => exact h
  | some _ => exact .tail _ h

/-- Drains ALL spawned core-facing BipolarAF managers from the post-commit net
    `contract ... (decorateCommitRhs ...)` down to `candW2PolMixDecode s`. -/
private theorem candW2PolMixDecode_drain_post_commit {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {i j : Nat} {a b : Tag} {base : Net Tag}
    (hAct : ActiveAt nativeSignature r.net i j a b)
    (hnat : nativeRhs (polMixOracle r i j) a b = some base)
    (m1 : Live candW2PolMix)
    (hm1 : m1.val = graphOf (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr)
      (candW2PolMixDecode r) i j
      (.core a (candW2PolMixRecords r i a)) (.core b (candW2PolMixRecords r j b))
      (decorateCommitRhs a b (polMixDecision (candW2PolMixRecords r i a) (candW2PolMixRecords r j b))
        (candW2PolMixRecords r i a) (candW2PolMixRecords r j b) base))) :
    ∃ (cs : List Charge) (gs : Live candW2PolMix),
      Trace (LiveFire candW2PolMix) cs m1 gs ∧
      cs.filterMap Charge.commit = [] ∧
      gs.val = graphOf (candW2PolMixDecode ⟨contract nativeSignature r.net i j a b base,
        frameOf polMixOracle r i j a b :: r.past⟩) := by
  let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
  let gR := candW2PolMixDecode r
  have wfGR : gR.WellFormed sig [.neg] := wellFormed_coreMap wfR _
  let rA := candW2PolMixRecords r i a
  let rB := candW2PolMixRecords r j b
  have hSameEq : polMixDecision rA rB = polMixOracle r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
    by_cases hfan : a = .dupPos ∧ b = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
    · exact .inr hfan
  let same := polMixDecision rA rB
  have hActC : ActiveAt sig gR i j (.core a rA) (.core b rB) :=
    ⟨hAct.1,
     List.mem_map.mpr ⟨(i, a), hAct.2.1, rfl⟩,
     List.mem_map.mpr ⟨(j, b), hAct.2.2.1, rfl⟩,
     hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
  have hNatSame : nativeRhs same a b = some base := by
    rcases hSameEq with hEq | hNotFan
    · rw [show same = polMixOracle r i j from hEq]; exact hnat
    · rw [nativeRhs_off_fan_eq a b hNotFan same (polMixOracle r i j)]; exact hnat
  let rhsRaw : Net CandW2PolMixCell :=
    ⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord a b same rA rB k t))), base.wires⟩
  have hValBase : ValidRHS nativeSignature a b base :=
    nativeRhs_valid a b (polMixOracle r i j) base hnat
  have hValRaw : ValidRHS sig (.core a rA) (.core b rB) rhsRaw :=
    wellFormed_coreMap hValBase _
  have hNextEq : gR.nextId = r.net.nextId := nextId_coreMap r.net _
  have hPastS : refInitialNet ⟨contract nativeSignature r.net i j a b base,
      frameOf polMixOracle r i j a b :: r.past⟩ = refInitialNet r :=
    refInitialNet_step (RefFire.fire hAct hnat)
  have hDecodeS : ∀ upd : Nat → Tag → CandW2PolMixRecord → CandW2PolMixRecord,
      (∀ k t, (k, t) ∈ base.nodes →
        upd (gR.nextId + k) t (rawChildRecord a b same rA rB k t) = absorbedChildRecord a b same rA rB k t) →
      (∀ n t, (n, t) ∈ r.net.nodes → upd n t (candW2PolMixRecords r n t) = candW2PolMixRecords r n t) →
      mapCoreRecords (contract sig gR i j (.core a rA) (.core b rB) rhsRaw) upd =
        candW2PolMixDecode ⟨contract nativeSignature r.net i j a b base,
          frameOf polMixOracle r i j a b :: r.past⟩ := by
    intro upd hNew hOld
    dsimp only [sig, gR, rhsRaw, rA, rB, candW2PolMixDecode]
    rw [contract_coreMap_eq_mapCore hAct (candW2PolMixRecords r) (rawChildRecord a b same rA rB)]
    unfold mapCoreRecords
    simp only [List.map_map, Net.mk.injEq, and_true]
    refine List.map_congr_left fun ⟨n, t⟩ hnt => ?_
    dsimp only [Function.comp_apply]
    have hAdv : candW2PolMixRecords ⟨contract nativeSignature r.net i j a b base,
          frameOf polMixOracle r i j a b :: r.past⟩ n t =
        candW2PolMixAdvance (candW2PolMixRecords r) (frameOf polMixOracle r i j a b) n t := by
      unfold candW2PolMixRecords
      rw [hPastS]
      rfl
    change (n, Cell.core t (upd n t (if n < r.net.nextId then candW2PolMixRecords r n t
            else rawChildRecord a b same rA rB (n - r.net.nextId) t))) =
           (n, Cell.core t (candW2PolMixRecords ⟨contract nativeSignature r.net i j a b base,
              frameOf polMixOracle r i j a b :: r.past⟩ n t))
    rw [hAdv]
    unfold candW2PolMixAdvance
    change (n, Cell.core t (upd n t (if n < r.net.nextId then candW2PolMixRecords r n t
            else rawChildRecord a b same rA rB (n - r.net.nextId) t))) =
           (n, Cell.core t (if n < r.net.nextId then candW2PolMixRecords r n t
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
  have hMapId : ∀ (X : Net CandW2PolMixCell), mapCoreRecords X (fun _ _ r0 => r0) = X := by
    intro ⟨ns, ws⟩
    unfold mapCoreRecords; simp only [Net.mk.injEq, and_true]
    exact list_map_eq_self fun ⟨_, c⟩ _ => by cases c <;> rfl
  have hNoEmit : (∀ k t, (k, t) ∈ base.nodes → emittedCoreMgr a b same rA rB k = none) →
      decorateCommitRhs a b same rA rB base = rhsRaw →
      ∃ (cs : List Charge) (gs : Live candW2PolMix),
        Trace (LiveFire candW2PolMix) cs m1 gs ∧ cs.filterMap Charge.commit = [] ∧
        gs.val = graphOf (candW2PolMixDecode ⟨contract nativeSignature r.net i j a b base,
          frameOf polMixOracle r i j a b :: r.past⟩) := by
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
                  change (⟨base.nodes.map (fun (k, t) => (k, .core t (rawChildRecord .dupPos .dupNeg same rA rB k t))), base.wires⟩ : Net CandW2PolMixCell) = _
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

/-- **Core Live Commit + Silent Manager Drain Lemma (`candW2PolMixDecode_commit_drain`)**:
    For EVERY reference step `RefFire polMixOracle r e s`, firing the matching active
    `core × core` pair in `candW2PolMixDecode r` executes a genuine `LiveFire candW2PolMix`
    commit step carrying `c.commit = some e.action` (spawning live core-facing BipolarAF
    managers whenever `emittedCoreMgr` is `some`), followed by a genuine finite silent
    `Trace (LiveFire candW2PolMix)` draining all spawned BipolarAF managers onto their
    exact post-absorption `candW2PolMixDecode s` state! -/
theorem candW2PolMixDecode_commit_drain {r s : RefState} {e : Frame}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire polMixOracle r e s)
    (gr : Live candW2PolMix) (hgr : gr.val = graphOf (candW2PolMixDecode r)) :
    ∃ (c : Charge) (m1 : Live candW2PolMix) (cs : List Charge) (gs : Live candW2PolMix),
      LiveFire candW2PolMix gr c m1 ∧
      c.commit = some e.action ∧
      Trace (LiveFire candW2PolMix) cs m1 gs ∧
      cs.filterMap Charge.commit = [] ∧
      gs.val = graphOf (candW2PolMixDecode s) := by
  cases step with
  | @fire i j a b base hAct hnat =>
    let sig := cellSignature CandW2PolMixRecord CandW2PolMixMgr
    let gR := candW2PolMixDecode r
    let rA := candW2PolMixRecords r i a
    let rB := candW2PolMixRecords r j b
    have hSameEq : polMixDecision rA rB = polMixOracle r i j ∨ ¬ (a = .dupPos ∧ b = .dupNeg) := by
      by_cases hfan : a = .dupPos ∧ b = .dupNeg
      · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
      · exact .inr hfan
    let same := polMixDecision rA rB
    have hActC : ActiveAt sig gR i j (.core a rA) (.core b rB) :=
      ⟨hAct.1,
       List.mem_map.mpr ⟨(i, a), hAct.2.1, rfl⟩,
       List.mem_map.mpr ⟨(j, b), hAct.2.2.1, rfl⟩,
       hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    have hNatSame : nativeRhs same a b = some base := by
      rcases hSameEq with hEq | hNotFan
      · rw [show same = polMixOracle r i j from hEq]; exact hnat
      · rw [nativeRhs_off_fan_eq a b hNotFan same (polMixOracle r i j)]; exact hnat
    have hActEq : actionOf a b same = actionOf a b (polMixOracle r i j) := by
      rcases hSameEq with hEq | hNotFan
      · rw [show same = polMixOracle r i j from hEq]
      · unfold actionOf
        have hf : (a == .dupPos && b == .dupNeg) = false := by
          cases a <;> cases b <;> first | rfl | exact False.elim (hNotFan ⟨rfl, rfl⟩)
        simp [hf]
    have hRule : candW2PolMix.rule (.core a rA) (.core b rB) =
        some ⟨decorateCommitRhs a b same rA rB base, some (actionOf a b same)⟩ := by
      change candW2PolMixRule (.core a rA) (.core b rB) = _
      have haP : a.principal = .pos := hAct.2.2.2.1
      have hbN : b.principal = .neg := hAct.2.2.2.2.1
      have hcond : (a.principal != .pos || b.principal != .neg) = false := by simp [haP, hbN]
      simp [candW2PolMixRule, hcond, same, hNatSame]
    have hFire := Fire.fire (B := candW2PolMix.toMachine) hActC hRule
    obtain ⟨m1, hm1, hLive⟩ := live_admits (s := gr) (hgr.symm ▸ hFire)
    obtain ⟨cs, gs, hTr, hSil, hgs⟩ := candW2PolMixDecode_drain_post_commit wfR hAct hnat m1 hm1
    exact ⟨⟨some (actionOf a b same), managerCount (decorateCommitRhs a b same rA rB base)⟩,
      m1, cs, gs, hLive, congrArg some hActEq, hTr, hSil, hgs⟩

/-! ### 4.4 `erase_comm`, `active_preserve`, Diamond Commutation & `10/10` `S8S10.Refinement` -/

/-- Erase `CandW2PolMixCell` back to native `Tag` on zero-manager nets. -/
def eraseCoreTag : CandW2PolMixCell → Tag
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

theorem managerCount_presentation {g h : Net CandW2PolMixCell} (p : Presentation g h) :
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

private theorem managerCount_eq_of_graphOf {g h : Net CandW2PolMixCell} (eq : graphOf g = graphOf h) :
    managerCount g = managerCount h := by
  let lift : Graph CandW2PolMixCell → Nat :=
    Quot.lift managerCount (fun _ _ p => managerCount_presentation p)
  exact congrArg lift eq

theorem managerCount_candW2PolMixDecode (r : RefState) :
    managerCount (candW2PolMixDecode r) = 0 := by
  unfold candW2PolMixDecode managerCount
  dsimp only
  induction r.net.nodes with
  | nil => rfl
  | cons hd tl ih => simp [ih]

/-- **Explicit `erase_comm` (`candW2PolMixDecode_erase`)**:
    Erasing `candW2PolMixDecode r` recovers `r.net` identically, and for every `EdgeDecoration base raw`
    representing `graphOf (candW2PolMixDecode r)`, `graphOf base = graphOf r.net`! -/
theorem candW2PolMixDecode_erase (r : RefState) :
    (candW2PolMixDecode r).mapLabels eraseCoreTag = r.net := by
  rcases r with ⟨⟨ns, ws⟩, past⟩
  unfold candW2PolMixDecode Net.mapLabels
  simp only [List.map_map, Net.mk.injEq, and_true]
  exact list_map_eq_self fun ⟨_, _⟩ _ => rfl

theorem candW2PolMix_active_preserve (r : RefState) (i j : Nat) (a b : Tag) :
    ActiveAt nativeSignature r.net i j a b ↔
      ActiveAt (cellSignature CandW2PolMixRecord CandW2PolMixMgr) (candW2PolMixDecode r) i j
        (.core a (candW2PolMixRecords r i a)) (.core b (candW2PolMixRecords r j b)) := by
  constructor
  · intro h
    exact ⟨h.1, List.mem_map.mpr ⟨(i, a), h.2.1, rfl⟩, List.mem_map.mpr ⟨(j, b), h.2.2.1, rfl⟩,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro h
    obtain ⟨⟨i', a'⟩, hi', hEqI⟩ := List.mem_map.mp h.2.1
    obtain ⟨⟨j', b'⟩, hj', hEqJ⟩ := List.mem_map.mp h.2.2.1
    cases hEqI; cases hEqJ
    exact ⟨h.1, hi', hj', h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Simulation Relation (`CandW2PolMixRelated`)**:
    A live `candW2PolMix` state `g` relates to `r : RefState` iff `r.net` is well-formed
    and `g` drains via a genuine finite silent `Trace` of BipolarAF manager steps (`S1`–`S6`)
    to the exact post-absorption POL_MIX Dynamic-Stack graph `candW2PolMixDecode r`! -/
def CandW2PolMixRelated (r : RefState) (g : Live candW2PolMix) : Prop :=
  r.net.WellFormed nativeSignature [.neg] ∧
  ∃ (cs : List Charge) (g0 : Live candW2PolMix),
    Trace (LiveFire candW2PolMix) cs g g0 ∧
    cs.filterMap Charge.commit = [] ∧
    g0.val = graphOf (candW2PolMixDecode r)

/-- **Non-trivial Commit-Site Correspondence (`CandW2PolMixCorresponds`)**:
    Witnesses that commit step `g →_c h` commutes across the silent BipolarAF drain
    `cs : g →*_silent g0` to the matching native commit `g0 →_c h0` at `candW2PolMixDecode r`
    carrying `e.action`, with `h` silently draining to `h0`. -/
def CandW2PolMixCorresponds (r : RefState) (g : Live candW2PolMix)
    (c : Charge) (h : Live candW2PolMix) (e : Frame) : Prop :=
  c.commit = some e.action ∧
  ∃ (cs : List Charge) (g0 : Live candW2PolMix) (cs' : List Charge) (h0 : Live candW2PolMix),
    Trace (LiveFire candW2PolMix) cs g g0 ∧ cs.filterMap Charge.commit = [] ∧
    g0.val = graphOf (candW2PolMixDecode r) ∧
    LiveFire candW2PolMix g0 c h0 ∧
    Trace (LiveFire candW2PolMix) cs' h h0 ∧ cs'.filterMap Charge.commit = []

private theorem no_silent_step_from_decode {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {g0 h : Live candW2PolMix} {c : Charge}
    (hg0 : g0.val = graphOf (candW2PolMixDecode r))
    (step : LiveFire candW2PolMix g0 c h) (hSil : c.commit = none) : False := by
  have wf0 := wellFormed_coreMap (M := CandW2PolMixMgr) wfR (candW2PolMixRecords r)
  obtain ⟨gx, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
    (show Fire candW2PolMix.toMachine (graphOf (candW2PolMixDecode r)) c h.val from hg0 ▸ step)
  cases hx with
  | @fire i j a b patch hAct hRule =>
    obtain ⟨⟨i', tA⟩, _, hEqA⟩ := List.mem_map.mp hAct.2.1
    obtain ⟨⟨j', tB⟩, _, hEqB⟩ := List.mem_map.mp hAct.2.2.1
    cases hEqA; cases hEqB
    change candW2PolMixRule (.core tA (candW2PolMixRecords r i tA)) (.core tB (candW2PolMixRecords r j tB)) = some patch at hRule
    unfold candW2PolMixRule at hRule
    dsimp only at hRule
    split at hRule
    · simp at hRule
    · cases hnat : nativeRhs (polMixDecision (candW2PolMixRecords r i tA) (candW2PolMixRecords r j tB)) tA tB with
      | none => simp [hnat] at hRule
      | some base =>
        simp [hnat] at hRule
        subst hRule
        simp at hSil

private theorem push_silent_across_drain {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {cs : List Charge} {g g0 : Live candW2PolMix}
    (hTr : Trace (LiveFire candW2PolMix) cs g g0)
    (hSil : cs.filterMap Charge.commit = [])
    (hg0 : g0.val = graphOf (candW2PolMixDecode r))
    {c : Charge} {h : Live candW2PolMix}
    (step : LiveFire candW2PolMix g c h) (hcSil : c.commit = none) :
    ∃ cs', Trace (LiveFire candW2PolMix) cs' h g0 ∧ cs'.filterMap Charge.commit = [] := by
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
    {g0 h : Live candW2PolMix} {c : Charge}
    (hg0 : g0.val = graphOf (candW2PolMixDecode r))
    (step : LiveFire candW2PolMix g0 c h) {act : Action} (_hCom : c.commit = some act) :
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧
      RefFire polMixOracle r e s ∧
      CandW2PolMixRelated s h := by
  have wf0 := wellFormed_coreMap (M := CandW2PolMixMgr) wfR (candW2PolMixRecords r)
  obtain ⟨gx, hx, hex⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
    (show Fire candW2PolMix.toMachine (graphOf (candW2PolMixDecode r)) c h.val from hg0 ▸ step)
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
    change candW2PolMixRule (.core tA (candW2PolMixRecords r i tA)) (.core tB (candW2PolMixRecords r j tB)) = some patch at hRule
    unfold candW2PolMixRule at hRule
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hRule
    let same := polMixDecision (candW2PolMixRecords r i tA) (candW2PolMixRecords r j tB)
    cases hnat : nativeRhs same tA tB with
    | none => simp [same, hnat] at hRule
    | some base =>
      simp only [same, hnat, Option.some.injEq] at hRule
      subst hRule
      have hSameEq : same = polMixOracle r i j ∨ ¬ (tA = .dupPos ∧ tB = .dupNeg) := by
        by_cases hfan : tA = .dupPos ∧ tB = .dupNeg
        · rcases hfan with ⟨rfl, rfl⟩; exact .inl rfl
        · exact .inr hfan
      have hNatOr : nativeRhs (polMixOracle r i j) tA tB = some base := by
        rcases hSameEq with hEq | hNotFan
        · rw [← hEq]; exact hnat
        · rw [nativeRhs_off_fan_eq tA tB hNotFan (polMixOracle r i j) same]; exact hnat
      have hActEq : actionOf tA tB same = actionOf tA tB (polMixOracle r i j) := by
        rcases hSameEq with hEq | hNotFan
        · rw [hEq]
        · unfold actionOf
          have hf : (tA == .dupPos && tB == .dupNeg) = false := by
            cases tA <;> cases tB <;> first | rfl | exact False.elim (hNotFan ⟨rfl, rfl⟩)
          simp [hf]
      have hRef : RefFire polMixOracle r (frameOf polMixOracle r i j tA tB)
          ⟨contract nativeSignature r.net i j tA tB base, frameOf polMixOracle r i j tA tB :: r.past⟩ :=
        RefFire.fire hActN hNatOr
      obtain ⟨cs, gs, hTr, hSil, hgs⟩ :=
        candW2PolMixDecode_drain_post_commit wfR hActN hNatOr h hex.symm
      have wfS : (contract nativeSignature r.net i j tA tB base).WellFormed nativeSignature [.neg] :=
        contract_wellFormed wfR hActN (nativeRhs_valid tA tB (polMixOracle r i j) base hNatOr)
      exact ⟨frameOf polMixOracle r i j tA tB, _, congrArg some hActEq, hRef, ⟨wfS, cs, gs, hTr, hSil, hgs⟩⟩

private theorem push_commit_across_drain {r : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    {cs : List Charge} {g g0 : Live candW2PolMix}
    (hTr : Trace (LiveFire candW2PolMix) cs g g0)
    (hSil : cs.filterMap Charge.commit = [])
    (hg0 : g0.val = graphOf (candW2PolMixDecode r))
    {c : Charge} {h : Live candW2PolMix}
    (step : LiveFire candW2PolMix g c h) {act : Action} (hCom : c.commit = some act) :
    ∃ (e : Frame) (s : RefState),
      c.commit = some e.action ∧
      CandW2PolMixCorresponds r g c h e ∧
      RefFire polMixOracle r e s ∧
      CandW2PolMixRelated s h := by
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

/-- **Exact Observation Equivalence (`candW2PolMix_observe`)**:
    At any terminal state `g` related to `r`, `readsDecorated g.val v ↔ ReadsRoot r.net v`. -/
theorem candW2PolMix_observe {r : RefState} {g : Live candW2PolMix}
    (rel : CandW2PolMixRelated r g) (stop : Terminal (RunStep candW2PolMix) g) (v : Term) :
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
      (managerCount_eq_of_graphOf hGr).trans (managerCount_candW2PolMixDecode r)
    cases hDec with
    | core lbl =>
      have hEraseRaw : (Net.mk (base.nodes.map fun (i, a) => (i, Cell.core a (lbl i a))) base.wires).mapLabels eraseCoreTag = base := by
        rcases base with ⟨ns, ws⟩
        unfold Net.mapLabels; simp only [List.map_map, Net.mk.injEq, and_true]
        exact list_map_eq_self fun ⟨_, _⟩ _ => rfl
      have hGrBase : graphOf base = graphOf r.net := by
        rw [← hEraseRaw, ← candW2PolMixDecode_erase r]
        exact graphOf_mapLabels_eq eraseCoreTag hGr
      change GraphReadsRoot (graphOf r.net) v
      rw [← hGrBase]
      exact hRead
    | insert _ _ _ _ _ _ _ _ _ _ _ =>
      unfold subdivide managerCount at hMC0
      simp at hMC0
  · intro hRead
    exact ⟨candW2PolMixDecode r, r.net, rfl, EdgeDecoration.core (candW2PolMixRecords r), hRead⟩

/-- **MAIN UPGRADED REFINEMENT THEOREM (`candW2PolMix_full_refinement_10_of_10`)**:
    Discharges ALL `10/10` obligations of upstream
    `S8S10.Refinement polMixOracle candW2PolMix readsDecorated bareReferenceObservation`
    for the live Thompson-$F^+$ + BipolarAF machine (WITH active non-zero silent manager firing)! -/
def candW2PolMix_full_refinement_10_of_10 :
    S8S10.Refinement polMixOracle candW2PolMix readsDecorated bareReferenceObservation where
  enabled := candW2PolMix_enabledTotal
  wiring g := g.has_wellFormed
  related := CandW2PolMixRelated
  corresponds := CandW2PolMixCorresponds
  initial A t ht :=
    ⟨compileRoot_wellFormed A t ht, [], start candW2PolMix A t ht, .nil, rfl,
      congrArg graphOf (candW2PolMixDecode_initial A t).symm⟩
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
      candW2PolMixDecode_commit_drain wfR refStep g0 hg0
    have wfS : s.net.WellFormed nativeSignature [.neg] := by
      cases refStep with
      | @fire i j a b rhs hAct hnat =>
        exact contract_wellFormed wfR hAct (nativeRhs_valid a b (polMixOracle r i j) rhs hnat)
    exact ⟨cs, g0, c, m1, hTr, hSil, ⟨wfR, [], g0, .nil, rfl, hg0⟩, hLive, hCom,
      ⟨hCom, [], g0, [], m1, .nil, rfl, hg0, hLive, .nil, rfl⟩,
      ⟨wfS, csD, gs, hTrD, hSilD, hgs⟩⟩
  finish := by
    intro r g rel stopR
    rcases rel with ⟨wfR, cs, g0, hTr, hSil, hg0⟩
    have hClearR : NoActivePair nativeSignature r.net := (ref_terminal_iff polMixOracle r).mp stopR
    have hStop0 : Terminal (RunStep candW2PolMix) g0 := by
      rintro h ⟨c, step⟩
      have wf0 := wellFormed_coreMap (M := CandW2PolMixMgr) wfR (candW2PolMixRecords r)
      obtain ⟨_, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wf0)
        (show Fire candW2PolMix.toMachine (graphOf (candW2PolMixDecode r)) c h.val from hg0 ▸ step)
      cases hx with
      | @fire i j a b _ hAct _ =>
        obtain ⟨⟨i', tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
        obtain ⟨⟨j', tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
        cases hEqA; cases hEqB
        exact hClearR i j tA tB ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
    exact ⟨cs, g0, hTr, hSil, ⟨wfR, [], g0, .nil, rfl, hg0⟩, hStop0⟩
  observe := candW2PolMix_observe
  diamond := PhysicalSquare.diamond (ContractSquare.commutes (cellSignature CandW2PolMixRecord CandW2PolMixMgr) [.neg])


/-- **Combined Unconditional Physical (`B2`) + RAM (`B5-W2`) + `10/10` Refinement Package**
    for Candidate 101's live dynamic-stack `POL_MIX` + BipolarAF machine `candW2PolMix`! -/
theorem candW2PolMix_unconditional_b2_b5_refinement :
    CostBound polMixOracle candW2PolMix (fun n u => 5 * n + 21 * u) ∧
    LinearAmortized polMixOracle candW2PolMix ∧
    PeakWidthBoundW2 candW2PolMix candW2PolMixCostModel polMixWidthBound ∧
    PolyRAM polMixOracle candW2PolMix candW2PolMixCostModel := by
  have hCost : CostBound polMixOracle candW2PolMix (fun n u => 5 * n + 21 * u) :=
    candW2PolMix_prefixCert.costBound candW2PolMix_full_refinement_10_of_10
  have hLin : LinearAmortized polMixOracle candW2PolMix :=
    ⟨21, hCost.weaken (fun n u => by unfold Cost.linear; omega)⟩
  have hPoly := candW2PolMix_polyRAM candW2PolMix_full_refinement_10_of_10
  exact ⟨hCost, hLin, candW2PolMix_peakWidth, hPoly⟩

/-- **Oracle Transport Theorem**: Given `AgreeOnRuns polMixOracle other`, all `10/10`
    `S8S10.Refinement`, `CostBound (5n + 21u)`, and unconditional `PolyRAM` transfer
    automatically to `other` (via upstream `OracleTransport`)! -/
theorem candW2PolMix_transport_of_oracle_agree {other : Oracle}
    (hAgree : OracleTransport.AgreeOnRuns polMixOracle other) :
    Nonempty (S8S10.Refinement other candW2PolMix readsDecorated bareReferenceObservation) ∧
    CostBound other candW2PolMix (fun n u => 5 * n + 21 * u) ∧
    PolyRAM other candW2PolMix candW2PolMixCostModel := by
  let sim0 := candW2PolMix_full_refinement_10_of_10
  let simOther : S8S10.Refinement other candW2PolMix readsDecorated bareReferenceObservation :=
    { enabled := sim0.enabled
      wiring := sim0.wiring
      related r g := sim0.related r g ∧ ∃ A t k, t.Closed ∧ Steps (RefStep polMixOracle) k (refInit A t) r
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
        have edge : RefFire polMixOracle r f u :=
          OracleTransport.fire otherEdge polMixOracle (hAgree ct pre)
        obtain ⟨cs, m, c, h, path, silent, mid, step, paid, site, after⟩ := sim0.replay rel edge
        exact ⟨cs, m, c, h, path, silent, ⟨mid, A, t, k, ct, pre⟩, step, paid, site, after,
          A, t, k + 1, ct, pre.snoc ⟨_, edge⟩⟩
      finish := by
        rintro r g ⟨rel, A, t, k, ct, pre⟩ stop
        have stop0 : Terminal (RefStep polMixOracle) r :=
          (ref_terminal_iff polMixOracle r).mpr ((ref_terminal_iff other r).mp stop)
        obtain ⟨cs, h, path, silent, after, done_⟩ := sim0.finish rel stop0
        exact ⟨cs, h, path, silent, ⟨after, A, t, k, ct, pre⟩, done_⟩
      observe := fun h => sim0.observe h.1
      diamond := sim0.diamond }
  have hCost := candW2PolMix_prefixCert.costBound simOther
  have hPoly := candW2PolMix_polyRAM simOther
  exact ⟨⟨simOther⟩, hCost, hPoly⟩

/-- **Conditional Full End-to-End `MeetsSpec` Theorem**:
    Given `AgreeOnRuns polMixOracle targetOracle` and `ReferenceAdequate meaning targetOracle`,
    Candidate 101's live `candW2PolMix` satisfies upstream `MeetsSpec` + `PolyRAM`! -/
theorem candW2PolMix_end_to_end_from_oracle_and_adequacy {meaning : Paired} {targetOracle : Oracle}
    (hAgree : OracleTransport.AgreeOnRuns polMixOracle targetOracle)
    (hAdeq : ReferenceAdequate meaning targetOracle bareReferenceObservation) :
    MeetsSpec meaning targetOracle candW2PolMix
      ⟨fun _ _ => True, fun _ _ _ _ _ => True⟩ readsDecorated (fun n u => 5 * n + 21 * u)
      bareReferenceObservation ∧
    PolyRAM targetOracle candW2PolMix candW2PolMixCostModel := by
  obtain ⟨⟨sim⟩, hCost, hPoly⟩ := candW2PolMix_transport_of_oracle_agree hAgree
  exact ⟨⟨hAdeq, hCost, sim, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩, hPoly⟩

end S8S10.PolMixBridge.Refinement

/-! ============================================================================
    PART 5 — Live BipolarAF Manager-Firing Lower Bound & Genuine Non-Empty-Stack
             (`stk ≠ []`) `POL_MIX` Oracle Agreements (`C2 C2 → C4`,
             `(λf. f (f (λy. y))) (λx. x)`, `C2 C3 → C9`, `C3 C2 → C8`,
             Same-`(scopeHandle, slot)` `POL_MIX` Witness, `selfId`, `Omega`,
             `Separated`, `LampingCommCriterion`)
    ============================================================================ -/

namespace S8S10.PolMixBridge.CanonicalAgreements

open S8S10
open S8S10.Schedule
open S8S10.PortOrigin
open S8S10.PrefixCost
open S8S10.RAMPotential
open S8S10.PolMixBridge.Helpers
open S8S10.PolMixBridge.RAMPotentialW2
open S8S10.PolMixBridge.Algebra
open S8S10.PolMixBridge.Machine
open S8S10.PolMixBridge.Refinement

/-! ### 5.1 Live BipolarAF Manager-Balance Lower Bound (Non-Zero Silent Firing) -/

def graphManagerCount : Graph CandW2PolMixCell → Nat :=
  Quot.lift managerCount (fun _ _ p => managerCount_presentation p)

private def cellIsMgr : CandW2PolMixCell → Nat
  | .core _ _ => 0
  | .manager _ _ => 1

private theorem managerCount_eq_sum (g : Net CandW2PolMixCell) :
    managerCount g = (g.nodes.map fun p => cellIsMgr p.2).sum := by
  unfold managerCount
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, c⟩
    cases c <;> simp [cellIsMgr, ih, Nat.add_comm]

private theorem filter_sum_single (ns : List (Nat × CandW2PolMixCell))
    (nd : (ns.map Prod.fst).Nodup) {k : Nat} {c : CandW2PolMixCell} (hk : (k, c) ∈ ns) :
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

private theorem managerCount_contract_exact {g rhs : Net CandW2PolMixCell}
    (nd : (g.nodes.map Prod.fst).Nodup) {i j : Nat} {a b : CandW2PolMixCell}
    (hAct : ActiveAt (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b) :
    managerCount (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g i j a b rhs) +
      cellIsMgr a + cellIsMgr b = managerCount g + managerCount rhs := by
  rw [managerCount_eq_sum, managerCount_eq_sum, managerCount_eq_sum]
  change (((g.nodes.filter fun (v : Nat × CandW2PolMixCell) => v.1 != i && v.1 != j) ++
    rhs.nodes.map fun (p : Nat × CandW2PolMixCell) => (g.nextId + p.1, p.2)).map fun (p : Nat × CandW2PolMixCell) => cellIsMgr p.2).sum +
    cellIsMgr a + cellIsMgr b = _
  have hSumApp : ∀ xs ys : List Nat, (xs ++ ys).sum = xs.sum + ys.sum := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x tl ih => simp only [List.cons_append, List.sum_cons, ih]; omega
  rw [List.map_append, hSumApp, List.map_map]
  have hRhs : (rhs.nodes.map ((fun p => cellIsMgr p.2) ∘ fun (p : Nat × CandW2PolMixCell) => (g.nextId + p.1, p.2))).sum =
      (rhs.nodes.map fun p => cellIsMgr p.2).sum := rfl
  rw [hRhs, filter_and_eq]
  have nd1 : ((g.nodes.filter fun v => v.1 != i).map Prod.fst).Nodup :=
    nd.sublist (List.Sublist.map _ List.filter_sublist)
  have hj1 : (j, b) ∈ g.nodes.filter fun v => v.1 != i :=
    List.mem_filter.mpr ⟨hAct.2.2.1, by simp [hAct.1.symm]⟩
  have h1 := filter_sum_single (g.nodes.filter fun v => v.1 != i) nd1 hj1
  have h2 := filter_sum_single g.nodes nd hAct.2.1
  omega

private theorem managerCount_mapCore_zero (g : Net Tag) (f : Nat → Tag → CandW2PolMixRecord) :
    managerCount (⟨g.nodes.map (fun (k, t) => (k, Cell.core (Manager := CandW2PolMixMgr) t (f k t))), g.wires⟩ : Net CandW2PolMixCell) = 0 := by
  unfold managerCount; dsimp only
  induction g.nodes with
  | nil => rfl
  | cons hd tl ih => simp [ih]

private theorem managerCount_optAttachCoreMgr (k : Nat) (orient : Polarity)
    (om : Option CandW2PolMixMgr) (rhs : Net CandW2PolMixCell) :
    managerCount (optAttachCoreMgr k orient om rhs) =
      (if om.isSome then 1 else 0) + managerCount rhs := by
  cases om with
  | none => simp [optAttachCoreMgr]
  | some m =>
    unfold optAttachCoreMgr attachCoreMgr managerCount
    simp [Nat.add_comm]

private theorem managerCount_decorateCommitRhs_lam_dupNeg
    (same : Bool) (rA rB : CandW2PolMixRecord) (base : Net Tag) :
    managerCount (decorateCommitRhs .lam .dupNeg same rA rB base) = 2 := by
  unfold decorateCommitRhs
  rw [managerCount_optAttachCoreMgr, managerCount_optAttachCoreMgr, managerCount_mapCore_zero]
  cases hAcc : rB.acc0 <;> simp [emittedCoreMgr, hAcc]

private theorem managerCount_decorateCommitRhs_comm_ge_2
    (rA rB : CandW2PolMixRecord) (base : Net Tag) :
    2 ≤ managerCount (decorateCommitRhs .dupPos .dupNeg false rA rB base) := by
  unfold decorateCommitRhs
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [managerCount_optAttachCoreMgr, managerCount_optAttachCoreMgr,
      managerCount_optAttachCoreMgr, managerCount_optAttachCoreMgr, managerCount_mapCore_zero]
  have h0 : (emittedCoreMgr .dupPos .dupNeg false rA rB 0).isSome = true := rfl
  have h1 : (emittedCoreMgr .dupPos .dupNeg false rA rB 1).isSome = true := rfl
  rw [h0, h1]
  simp only [↓reduceIte]
  omega

/-- **Per-Step BipolarAF Manager-Balance Law**:
    - Every commit step increases `graphManagerCount` by `c.managers`.
    - Every silent step removes at most 2 managers.
    - Every `lam >< dupNeg` commit ALWAYS spawns `c.managers = 2` live managers.
    - Every `COMM` (`dupPos >< dupNeg`, `false`) commit ALWAYS spawns `c.managers ≥ 2` live managers
      (fan-bit `pushBit false` on `k = 0` and `pushBit true` on `k = 1`)! -/
theorem candW2PolMix_fire_manager_balance {g h : Live candW2PolMix} {c : Charge}
    (step : LiveFire candW2PolMix g c h) :
    (c.commit.isSome → graphManagerCount h.val = graphManagerCount g.val + c.managers) ∧
    (c.commit.isNone → graphManagerCount g.val ≤ graphManagerCount h.val + 2) ∧
    (c.commit = some ⟨.lam, .dupNeg, none⟩ → c.managers = 2) ∧
    (c.commit = some ⟨.dupPos, .dupNeg, some false⟩ → 2 ≤ c.managers) := by
  have hndG : graphNodesNodup g.val := live_nodesNodup g
  rcases g with ⟨gVal, _⟩; rcases h with ⟨hVal, _⟩
  cases step with
  | @fire g0 i j a b patch hAct hRule =>
    have hEq := managerCount_contract_exact (rhs := patch.rhs) hndG hAct
    change (patch.commit.isSome →
        managerCount (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g0 i j a b patch.rhs) =
          managerCount g0 + managerCount patch.rhs) ∧
      (patch.commit.isNone →
        managerCount g0 ≤
          managerCount (contract (cellSignature CandW2PolMixRecord CandW2PolMixMgr) g0 i j a b patch.rhs) + 2) ∧
      (patch.commit = some ⟨.lam, .dupNeg, none⟩ → managerCount patch.rhs = 2) ∧
      (patch.commit = some ⟨.dupPos, .dupNeg, some false⟩ → 2 ≤ managerCount patch.rhs)
    change candW2PolMixRule a b = some patch at hRule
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
            simp only [candW2PolMixRule, Option.some.injEq] at hRule
            subst hRule; dsimp only at hEq ⊢
            refine ⟨by simp, fun _ => by simp only [cellIsMgr] at hEq; omega, by simp, by simp⟩
        | core tagB rB =>
          have hnb : tagB.principal = .neg := hAct.2.2.2.2.1
          have hcond : (tagB.principal != .neg) = false := by simp [hnb]
          simp only [candW2PolMixRule, hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hRule
          subst hRule; dsimp only at hEq ⊢
          refine ⟨by simp, fun _ => by simp only [cellIsMgr] at hEq; omega, by simp, by simp⟩
    | core tagA rA =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => cases hAct.2.2.2.2.1
        | neg =>
          have hpa : tagA.principal = .pos := hAct.2.2.2.1
          have hcond : (tagA.principal != .pos) = false := by simp [hpa]
          simp only [candW2PolMixRule, hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hRule
          subst hRule; dsimp only at hEq ⊢
          refine ⟨by simp, fun _ => by simp only [cellIsMgr] at hEq; omega, by simp, by simp⟩
      | core tagB rB =>
        have hpa : tagA.principal = .pos := hAct.2.2.2.1
        have hnb : tagB.principal = .neg := hAct.2.2.2.2.1
        have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
        simp only [candW2PolMixRule, hcond, Bool.false_eq_true, ↓reduceIte] at hRule
        cases hnat : nativeRhs (polMixDecision rA rB) tagA tagB with
        | none => simp [hnat] at hRule
        | some base =>
          simp only [hnat, Option.some.injEq] at hRule
          subst hRule; dsimp only at hEq ⊢
          simp only [cellIsMgr] at hEq
          refine ⟨fun _ => by omega, by simp, fun hLD => ?_, fun hCM => ?_⟩
          · have hActLD : actionOf tagA tagB (polMixDecision rA rB) = ⟨.lam, .dupNeg, none⟩ :=
              Option.some.inj hLD
            have htA : tagA = .lam := congrArg Action.positive hActLD
            have htB : tagB = .dupNeg := congrArg Action.negative hActLD
            subst htA; subst htB
            exact managerCount_decorateCommitRhs_lam_dupNeg _ rA rB base
          · have hActCM : actionOf tagA tagB (polMixDecision rA rB) = ⟨.dupPos, .dupNeg, some false⟩ :=
              Option.some.inj hCM
            have htA : tagA = .dupPos := congrArg Action.positive hActCM
            have htB : tagB = .dupNeg := congrArg Action.negative hActCM
            subst htA; subst htB
            have hPair : polMixDecision rA rB = false := by
              have hp := congrArg Action.pairing hActCM
              simp [actionOf] at hp; exact hp
            rw [hPair]
            exact managerCount_decorateCommitRhs_comm_ge_2 rA rB base

/-- **Universal Live BipolarAF Silent-Step Lower Bound**:
    Every `lam >< dupNeg` commit AND every `COMM` commit forces live silent BipolarAF firing! -/
theorem candW2PolMix_trace_silent_lower_bound {cs : List Charge} {g h : Live candW2PolMix}
    (tr : Trace (LiveFire candW2PolMix) cs g h) :
    graphManagerCount g.val +
      2 * (cs.countP fun c => c.commit == some ⟨.lam, .dupNeg, none⟩) +
      2 * (cs.countP fun c => c.commit == some ⟨.dupPos, .dupNeg, some false⟩) ≤
      graphManagerCount h.val + 2 * silentCount cs := by
  induction tr with
  | nil => simp [silentCount]
  | @cons g1 c g2 cs1 _ step rest ih =>
    have ⟨hCom, hSil, hLD, hCM⟩ := candW2PolMix_fire_manager_balance step
    have hSC : silentCount (c :: cs1) = (if c.commit.isNone then 1 else 0) + silentCount cs1 := by
      unfold silentCount; cases hc : c.commit <;> simp [hc, Nat.add_comm]
    rw [List.countP_cons, List.countP_cons, hSC]
    cases hc : c.commit with
    | none =>
      have h1 := hSil (by simp [hc])
      simp only [reduceCtorEq, beq_iff_eq, Option.isNone_none, ↓reduceIte]
      omega
    | some act =>
      have h1 := hCom (by simp [hc])
      by_cases hEq1 : act = ⟨.lam, .dupNeg, none⟩
      · subst hEq1
        have h2 := hLD hc
        simp only [beq_self_eq_true, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        have hne2 : (some (Action.mk .lam .dupNeg none) == some (Action.mk .dupPos .dupNeg (some false))) = false := by decide
        rw [hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hne1 : (some act == some (Action.mk .lam .dupNeg none)) = false := by
          simp [beq_eq_false_iff_ne, hEq1]
        by_cases hEq2 : act = ⟨.dupPos, .dupNeg, some false⟩
        · subst hEq2
          have h2 := hCM hc
          simp only [hne1, beq_self_eq_true, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hne2 : (some act == some (Action.mk .dupPos .dupNeg (some false))) = false := by
            simp [beq_eq_false_iff_ne, hEq2]
          simp only [hne1, hne2, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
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

private theorem candW2PolMix_replay_from_decode {fs : List Frame} {r z : RefState}
    (wfR : r.net.WellFormed nativeSignature [.neg])
    (tr : Trace (RefFire polMixOracle) fs r z)
    (gr : Live candW2PolMix) (hgr : gr.val = graphOf (candW2PolMixDecode r)) :
    ∃ (cs : List Charge) (gz : Live candW2PolMix),
      Trace (LiveFire candW2PolMix) cs gr gz ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧
      gz.val = graphOf (candW2PolMixDecode z) := by
  induction tr generalizing gr with
  | nil => exact ⟨[], gr, .nil, rfl, hgr⟩
  | @cons r1 e r2 fs1 z1 step rest ih =>
    obtain ⟨c, m1, cs1, gs1, hLive, hCom, hTr1, hSil1, hgs1⟩ :=
      candW2PolMixDecode_commit_drain wfR step gr hgr
    have wf2 : r2.net.WellFormed nativeSignature [.neg] := by
      cases step with
      | @fire i j a b rhs hAct hnat =>
        exact contract_wellFormed wfR hAct (nativeRhs_valid a b (polMixOracle r1 i j) rhs hnat)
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

/-- **Exact Live Replay with Two-Sided Silent BipolarAF Firing Bounds** (lower-bounded by BOTH
    `# lam×dupNeg + # COMM` and upper-bounded by `8 * fs.length`!). -/
theorem candW2PolMix_replay_trace_live {A : Placement} {t : Term} (ct : t.Closed)
    {fs : List Frame} {z : RefState}
    (tr : Trace (RefFire polMixOracle) fs (refInit A t) z) :
    ∃ (cs : List Charge) (gz : Live candW2PolMix),
      Trace (LiveFire candW2PolMix) cs (start candW2PolMix A t ct) gz ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧
      gz.val = graphOf (candW2PolMixDecode z) ∧
      fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) +
        fs.countP (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) ≤ silentCount cs ∧
      silentCount cs ≤ 8 * fs.length ∧
      (NoActivePair nativeSignature z.net → Terminal (RunStep candW2PolMix) gz) ∧
      (∀ v, ReadsRoot z.net v → readsDecorated gz.val v) := by
  have wf0 := compileRoot_wellFormed A t ct
  have hInit : (start candW2PolMix A t ct).val = graphOf (candW2PolMixDecode (refInit A t)) :=
    congrArg graphOf (candW2PolMixDecode_initial A t).symm
  obtain ⟨cs, gz, hTr, hCom, hgz⟩ := candW2PolMix_replay_from_decode wf0 tr (start candW2PolMix A t ct) hInit
  have hLB := candW2PolMix_trace_silent_lower_bound hTr
  have hGM0 : graphManagerCount (start candW2PolMix A t ct).val = 0 := by
    rw [hInit]; exact managerCount_candW2PolMixDecode (refInit A t)
  have hGMZ : graphManagerCount gz.val = 0 := by
    rw [hgz]; exact managerCount_candW2PolMixDecode z
  rw [hGM0, hGMZ, countP_commit_eq_filterMap, countP_commit_eq_filterMap, hCom] at hLB
  have hCountMap : ∀ (a : Action) (es : List Frame), (es.map Frame.action).countP (fun x => x == a) =
      es.countP (fun f => f.action == a) := by
    intro a es
    induction es with
    | nil => rfl
    | cons f es ih => simp only [List.map_cons, List.countP_cons, ih]
  rw [hCountMap, hCountMap] at hLB
  have hUB : silentCount cs ≤ 8 * fs.length := by
    have h8 := candW2PolMix_silent_steps_8u ct hTr
    rw [hCom, List.length_map] at h8
    exact h8
  have wfZ : z.net.WellFormed nativeSignature [.neg] := by
    have hAux : ∀ {r1 z1 : RefState} {es : List Frame},
        r1.net.WellFormed nativeSignature [.neg] →
        Trace (RefFire polMixOracle) es r1 z1 → z1.net.WellFormed nativeSignature [.neg] := by
      intro r1 z1 es wf1 tr1
      induction tr1 with
      | nil => exact wf1
      | cons step _ ih =>
        apply ih
        cases step with
        | @fire i j a b rhs hAct hnat =>
          exact contract_wellFormed wf1 hAct (nativeRhs_valid a b (polMixOracle _ i j) rhs hnat)
    exact hAux wf0 tr
  have hTerm : NoActivePair nativeSignature z.net → Terminal (RunStep candW2PolMix) gz := by
    intro hNoAct
    rintro h ⟨c, step⟩
    have wfDec := wellFormed_coreMap (M := CandW2PolMixMgr) wfZ (candW2PolMixRecords z)
    obtain ⟨_, hx, _⟩ := RepresentativeLift.lift_step (.of_wellFormed wfDec)
      (show Fire candW2PolMix.toMachine (graphOf (candW2PolMixDecode z)) c h.val from hgz ▸ step)
    cases hx with
    | @fire i j a b _ hAct _ =>
      obtain ⟨⟨_, tA⟩, hi', hEqA⟩ := List.mem_map.mp hAct.2.1
      obtain ⟨⟨_, tB⟩, hj', hEqB⟩ := List.mem_map.mp hAct.2.2.1
      cases hEqA; cases hEqB
      exact hNoAct i j tA tB ⟨hAct.1, hi', hj', hAct.2.2.2.1, hAct.2.2.2.2.1, hAct.2.2.2.2.2⟩
  have hRead : ∀ v, ReadsRoot z.net v → readsDecorated gz.val v := by
    intro v hRv
    exact ⟨candW2PolMixDecode z, z.net, hgz.symm, EdgeDecoration.core (candW2PolMixRecords z), hRv⟩
  exact ⟨cs, gz, hTr, hCom, hgz, by omega, hUB, hTerm, hRead⟩

/-! ### 5.2 Linear-Time All-Active-Fan Oracle-Agreement Checker & Replay Helper -/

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

/-- Reusable helper extracting a live `candW2PolMix` terminal replay from an audited `finish?` check. -/
private theorem live_replay_of_audit {A : Placement} {t : Term} (ct : t.Closed)
    {fuel nCom nLD nAnn nComm : Nat} {nf : Term}
    (hAud : (ReferenceDriver.finish? polMixOracle fuel (refInit A t)).map
        FrozenBetaSimulation.LambdaSpine.audit = some (nCom, nLD, nAnn, nComm, some nf)) :
    ∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix A t ct) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = nCom ∧
      nLD + nComm ≤ silentCount cs ∧ silentCount cs ≤ 8 * nCom ∧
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
    have hAux : ∀ {r1 z1 : RefState} {es : List Frame}, Trace (RefFire polMixOracle) es r1 z1 →
        ∀ g ∈ es,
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
  have hFsLD : fs.countP (fun f => f.action == ⟨.lam, .dupNeg, none⟩) = nLD := by
    rw [hCountLD, ← List.countP_reverse, ← hPast]; exact hLD
  have hFsCM : fs.countP (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) = nComm := by
    rw [hCountCM, ← List.countP_reverse, ← hPast]; exact hComm
  obtain ⟨cs, gz, hTrG, hComG, _, hSilLB, hSilUB, hTermG, hReadG⟩ :=
    candW2PolMix_replay_trace_live ct tr
  exact ⟨cs, gz, hTrG, hTermG ((ref_terminal_iff _ z).mp hStop),
    by rw [hComG, List.length_map, hFsLen],
    by omega, by omega, hReadG nf ((Readback.graphRoot_spec _ _).mpr hRoot)⟩

/-! ### 5.3 Family 1 — `C2 C2 → C4` (Dynamic 0/1 Fan-Bit Pushes, Live 3-Bit Push/Pop,
              and Same-`(scopeHandle, slot)` COMM #2!) -/

def idTerm : Term := .lam (.var 0)
def c22Term : Term := .app (TwoCommReadbackExample.numeral 2) (TwoCommReadbackExample.numeral 2)

theorem c22Term_closed : c22Term.Closed := by
  have h2 : TwoCommReadbackExample.numeral 2 = .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) := rfl
  simp [c22Term, h2, Term.Closed, Term.Scoped]

theorem c22Term_normalizes : c22Term.NormalFormOf (TwoCommReadbackExample.numeral 4) :=
  Term.normalizeFor_sound (fuel := 20) (by decide +kernel)

private def c22Start : RefState := refInit allLAPP c22Term
private def c22At (k : Nat) : RefState :=
  Nat.repeat (ReferenceDriver.tick polMixOracle) k c22Start

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests c22Start 50 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_audit_check :
    (ReferenceDriver.finish? polMixOracle 50 c22Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (47, 4, 6, 2, some (TwoCommReadbackExample.numeral 4)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_polMix_coords_check :
    let rP1  := candW2PolMixRecords (c22At 12) 21 .dupPos
    let rN1  := candW2PolMixRecords (c22At 12) 11 .dupNeg
    let rMid := candW2PolMixRecords (c22At 16) 45 .dupNeg
    let rP2  := candW2PolMixRecords (c22At 25) 50 .dupPos
    let rN2  := candW2PolMixRecords (c22At 25) 41 .dupNeg
    (rP1.slot == 2 && rP1.stk == [false] && rP1.scopeHandle == 6 && rP1.acc0 &&
     rN1.slot == 1 && rN1.stk == [false] && rN1.scopeHandle == 11 && !polMixDecision rP1 rN1 &&
     rMid.slot == 0 && rMid.stk == [true, false, false] && rMid.scopeHandle == 11 &&
     rP2.slot == 1 && rP2.stk == [false, false] && rP2.scopeHandle == 11 && rP2.mode == .polMix &&
     rN2.slot == 1 && rN2.stk == [true, false] && rN2.scopeHandle == 11 && rN2.mode == .polMix &&
     !polMixDecision rP2 rN2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_lamping_comm1_check :
    (CompleteMeetingKeys.key c22Term (c22At 12) 21 11).any (fun k =>
      (CommRowSourceHistory.depth k.2 == 0) &&
      (CommHistorySearch.tables OmegaCommHistories.base c22Term c22Start.net k [[]]).any
        (fun w => BindingChoice.select w == some false)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_lamping_comm2_check :
    (CompleteMeetingKeys.key c22Term (c22At 25) 50 41).any (fun k =>
      (CommRowSourceHistory.depth k.2 == 1) &&
      (CommHistorySearch.tables OmegaCommHistories.base c22Term c22Start.net k [[], [.body]]).any
        (fun w => BindingChoice.select w == some false)) = true := by
  decide +kernel

/-- **Canonical Family 1 (`C2 C2 → C4`, Genuine Dynamic `stk ≠ []` + Same-`(scopeHandle, slot)` COMM #2)**:
    1. Exact oracle agreement `polMixOracle = FrontCopyFanHistory.compareRequests` at EVERY active fan
       pair across all 47 commits, with identical `finish?`.
    2. Live multi-bit dynamic stack trace:
       - COMM #1 (`step 12, (21, 11)`) fires live BipolarAF `pushBit false` / `pushBit true`;
       - Step 15 (`lapp >< dupNeg`) pushes `true` onto `[false, false]`, yielding **3-bit**
         `stk = [true, false, false]` at `slot = 0` (`c22At 16`, node `45`);
       - Step 17 (`lam >< dupNeg`) pops `true` back via `bshift 0`, yielding `(1, [false, false])`;
       - **COMM #2 (`step 25, (50, 41)`)**: `rP2` and `rN2` share **IDENTICAL `(scopeHandle = 11, slot = 1)`**
         and are strictly distinguished SOLELY by `stk = [false, false] ≠ [true, false]`!
    3. Unique agreement with `LampingCommCriterion.reader OmegaCommHistories.base` on BOTH COMMs.
    4. Live `candW2PolMix` replay to `Terminal` reading back `numeral 4` with `47` commits and
       `6 ≤ silentCount cs ≤ 376` (`4 lam×dupNeg + 2 COMM`)! -/
theorem c22_polMix_exact_agreement :
    (∀ k ≤ 50, ∀ p n,
      ActiveAt nativeSignature (c22At k).net p n .dupPos .dupNeg →
      polMixOracle (c22At k) p n = FrontCopyFanHistory.compareRequests (c22At k) p n) ∧
    ReferenceDriver.finish? polMixOracle 50 c22Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 50 c22Start ∧
    (let rMid := candW2PolMixRecords (c22At 16) 45 .dupNeg
     let rP2  := candW2PolMixRecords (c22At 25) 50 .dupPos
     let rN2  := candW2PolMixRecords (c22At 25) 41 .dupNeg
     rMid.slot = 0 ∧ rMid.stk = [true, false, false] ∧
     rP2.scopeHandle = 11 ∧ rN2.scopeHandle = 11 ∧
     rP2.slot = 1 ∧ rN2.slot = 1 ∧
     rP2.stk = [false, false] ∧ rN2.stk = [true, false] ∧
     rP2.mode = .polMix ∧ rN2.mode = .polMix ∧
     polMixDecision rP2 rN2 = false) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 12) 21 11 b ↔ b = polMixOracle (c22At 12) 21 11) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 25) 50 41 b ↔ b = polMixOracle (c22At 25) 50 41) ∧
    (∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix allLAPP c22Term c22Term_closed) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = 47 ∧
      6 ≤ silentCount cs ∧ silentCount cs ≤ 376 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 4)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c22_agree_check
  have hAll := c22_polMix_coords_check
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hAll
  have hP1F : polMixOracle (c22At 12) 21 11 = false := hAll.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hP2F : polMixOracle (c22At 25) 50 41 = false := hAll.2
  have hLamp1 : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 12) 21 11 b ↔ b = polMixOracle (c22At 12) 21 11 := by
    rw [hP1F]; intro b
    cases hk : CompleteMeetingKeys.key c22Term (c22At 12) 21 11 with
    | none => have c := c22_lamping_comm1_check; rw [hk] at c; cases c
    | some k1 =>
      have c := c22_lamping_comm1_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at c
      have hinit : (c22At 12).initialNet = c22Start.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix polMixOracle 12 c22Start
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          c22Term c22Start.net k1 false :=
        BindingReportSupport.comm_iff.mpr (selects_of_tables_any c22Term_closed c.2)
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun hb => BindingReportSupport.unique hb hsel, fun e => e ▸ hsel⟩
  have hLamp2 : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      c22Term (c22At 25) 50 41 b ↔ b = polMixOracle (c22At 25) 50 41 := by
    rw [hP2F]; intro b
    cases hk : CompleteMeetingKeys.key c22Term (c22At 25) 50 41 with
    | none => have c := c22_lamping_comm2_check; rw [hk] at c; cases c
    | some k2 =>
      have c := c22_lamping_comm2_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at c
      have hinit : (c22At 25).initialNet = c22Start.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix polMixOracle 25 c22Start
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          c22Term c22Start.net k2 false :=
        BindingReportSupport.comm_iff.mpr (selects_of_tables_any c22Term_closed c.2)
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun hb => BindingReportSupport.unique hb hsel, fun e => e ▸ hsel⟩
  exact ⟨hFans, hFin,
    ⟨hAll.1.1.1.1.1.1.1.1.1.1.1.2, hAll.1.1.1.1.1.1.1.1.1.1.2,
     hAll.1.1.1.1.1.1.2, hAll.1.1.2,
     hAll.1.1.1.1.1.1.1.1.2, hAll.1.1.1.1.2,
     hAll.1.1.1.1.1.1.1.2, hAll.1.1.1.2,
     hAll.1.1.1.1.1.2, hAll.1.2, hAll.2⟩,
    hLamp1, hLamp2, live_replay_of_audit c22Term_closed c22_audit_check⟩

/-! ### 5.4 Family 2 — `(λf. f (f (λy. y))) (λx. x)` (Both `allLAPP` & `eager`, `stk ≠ []`) -/

def ffIdTerm : Term := .app (.lam (.app (.var 0) (.app (.var 0) idTerm))) idTerm

theorem ffIdTerm_closed : ffIdTerm.Closed := by
  simp [ffIdTerm, idTerm, Term.Closed, Term.Scoped]

theorem ffIdTerm_normalizes : ffIdTerm.NormalFormOf idTerm :=
  Term.normalizeFor_sound (fuel := 10) (by decide +kernel)

private def ffIdStartLapp : RefState := refInit allLAPP ffIdTerm
private def ffIdAtLapp (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle) k ffIdStartLapp
private def ffIdStartEager : RefState := refInit TwoCommReadbackExample.eager ffIdTerm
private def ffIdAtEager (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle) k ffIdStartEager

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem ffId_lapp_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests ffIdStartLapp 12 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem ffId_eager_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests ffIdStartEager 10 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem ffId_lapp_audit_check :
    (ReferenceDriver.finish? polMixOracle 12 ffIdStartLapp).map FrozenBetaSimulation.LambdaSpine.audit =
      some (10, 1, 1, 0, some idTerm) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem ffId_eager_audit_check :
    (ReferenceDriver.finish? polMixOracle 10 ffIdStartEager).map FrozenBetaSimulation.LambdaSpine.audit =
      some (7, 1, 1, 0, some idTerm) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem ffId_coords_check :
    let rPL := candW2PolMixRecords (ffIdAtLapp 5) 14 .dupPos
    let rNL := candW2PolMixRecords (ffIdAtLapp 5) 15 .dupNeg
    let rPE := candW2PolMixRecords (ffIdAtEager 4) 10 .dupPos
    let rNE := candW2PolMixRecords (ffIdAtEager 4) 11 .dupNeg
    (rPL.slot == 2 && rPL.stk == [false] && rPL.scopeHandle == 6 && rPL.acc0 &&
     rNL.slot == 2 && rNL.stk == [false] && rNL.scopeHandle == 6 && polMixDecision rPL rNL &&
     rPE.slot == 2 && rPE.stk == [false] && rPE.scopeHandle == 6 && rPE.acc0 &&
     rNE.slot == 2 && rNE.stk == [false] && rNE.scopeHandle == 6 && polMixDecision rPE rNE) = true := by
  decide +kernel

/-- **Canonical Family 2 (`(λf. f (f (λy. y))) (λx. x)`, BOTH `allLAPP` & `eager`, `stk ≠ []`)**:
    Proves exact oracle agreement `polMixOracle = FrontCopyFanHistory.compareRequests`, non-empty
    dyadic bit-stack `stk = [false]` at active `ANN` pairs, and live `candW2PolMix` terminal replay
    reading back `λy. y` under BOTH `allLAPP` (`10` commits) AND `eager` (`7` commits)! -/
theorem ffId_polMix_exact_agreement :
    (∀ k ≤ 12, ∀ p n,
      ActiveAt nativeSignature (ffIdAtLapp k).net p n .dupPos .dupNeg →
      polMixOracle (ffIdAtLapp k) p n = FrontCopyFanHistory.compareRequests (ffIdAtLapp k) p n) ∧
    (∀ k ≤ 10, ∀ p n,
      ActiveAt nativeSignature (ffIdAtEager k).net p n .dupPos .dupNeg →
      polMixOracle (ffIdAtEager k) p n = FrontCopyFanHistory.compareRequests (ffIdAtEager k) p n) ∧
    ((candW2PolMixRecords (ffIdAtLapp 5) 14 .dupPos).stk = [false] ∧
     (candW2PolMixRecords (ffIdAtLapp 5) 15 .dupNeg).stk = [false] ∧
     polMixOracle (ffIdAtLapp 5) 14 15 = true ∧
     (candW2PolMixRecords (ffIdAtEager 4) 10 .dupPos).stk = [false] ∧
     (candW2PolMixRecords (ffIdAtEager 4) 11 .dupNeg).stk = [false] ∧
     polMixOracle (ffIdAtEager 4) 10 11 = true) ∧
    (∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix allLAPP ffIdTerm ffIdTerm_closed) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = 10 ∧
      1 ≤ silentCount cs ∧ silentCount cs ≤ 80 ∧ readsDecorated gz.val idTerm) ∧
    (∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix TwoCommReadbackExample.eager ffIdTerm ffIdTerm_closed) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = 7 ∧
      1 ≤ silentCount cs ∧ silentCount cs ≤ 56 ∧ readsDecorated gz.val idTerm) := by
  have ⟨_, hFL, _⟩ := checkTraceAllFansAgree_sound ffId_lapp_agree_check
  have ⟨_, hFE, _⟩ := checkTraceAllFansAgree_sound ffId_eager_agree_check
  have hC := ffId_coords_check
  simp only [Bool.and_eq_true, beq_iff_eq] at hC
  exact ⟨hFL, hFE,
    ⟨hC.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.1.2,
     hC.1.1.1.1.1.1.2, hC.1.1.2, hC.2⟩,
    live_replay_of_audit ffIdTerm_closed ffId_lapp_audit_check,
    live_replay_of_audit ffIdTerm_closed ffId_eager_audit_check⟩

/-! ### 5.5 Family 3 — Asymmetric Church Numerals `C2 C3 → C9` (`maxStk = 3`) & `C3 C2 → C8` (`maxStk = 4`)! -/

def c23Term : Term := .app (TwoCommReadbackExample.numeral 2) (TwoCommReadbackExample.numeral 3)
def c32Term : Term := .app (TwoCommReadbackExample.numeral 3) (TwoCommReadbackExample.numeral 2)

theorem c23Term_closed : c23Term.Closed := TwoCommReadbackExample.closed
theorem c23Term_normalizes : c23Term.NormalFormOf (TwoCommReadbackExample.numeral 9) :=
  TwoCommReadbackExample.normalizes

theorem c32Term_closed : c32Term.Closed := by
  have h3 : TwoCommReadbackExample.numeral 3 = .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0))))) := rfl
  have h2 : TwoCommReadbackExample.numeral 2 = .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) := rfl
  simp [c32Term, h3, h2, Term.Closed, Term.Scoped]

theorem c32Term_normalizes : c32Term.NormalFormOf (TwoCommReadbackExample.numeral 8) :=
  Term.normalizeFor_sound (fuel := 24) (by decide +kernel)

private def c23Start : RefState := refInit allLAPP c23Term
private def c23At (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle) k c23Start
private def c32Start : RefState := refInit allLAPP c32Term
private def c32At (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle) k c32Start

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c23_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests c23Start 92 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c23_audit_check :
    (ReferenceDriver.finish? polMixOracle 92 c23Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (89, 6, 12, 6, some (TwoCommReadbackExample.numeral 9)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c23_multibit_coords_check :
    let rP := candW2PolMixRecords (c23At 42) 113 .dupPos
    let rN := candW2PolMixRecords (c23At 42) 109 .dupNeg
    let rAP := candW2PolMixRecords (c23At 43) 117 .dupPos
    let rAN := candW2PolMixRecords (c23At 43) 103 .dupNeg
    (rP.scopeHandle == 13 && rN.scopeHandle == 13 &&
     rP.slot == 1 && rN.slot == 1 &&
     rP.stk == [false, false] && rN.stk == [true, true, false] &&
     !polMixDecision rP rN &&
     rAP.stk == [false, false] && rAN.stk == [false, false] && polMixDecision rAP rAN) = true := by
  decide +kernel

/-- **Canonical Family 3A (`C2 C3 → C9`, Asymmetric Church Numerals, Multi-Bit `stk` up to Length 3)**:
    Exact step-by-step agreement `polMixOracle = FrontCopyFanHistory.compareRequests` across ALL
    89 commits (`6 lam×dupNeg, 12 ANN, 6 COMM`), genuine 2-bit vs 3-bit same-`(scopeHandle=13, slot=1)`
    `COMM` at step 42 `(113, 109)`, and live `candW2PolMix` terminal replay reading back `numeral 9`
    with `12 ≤ silentCount cs ≤ 712`! -/
theorem c23_polMix_exact_agreement :
    (∀ k ≤ 92, ∀ p n,
      ActiveAt nativeSignature (c23At k).net p n .dupPos .dupNeg →
      polMixOracle (c23At k) p n = FrontCopyFanHistory.compareRequests (c23At k) p n) ∧
    ReferenceDriver.finish? polMixOracle 92 c23Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 92 c23Start ∧
    (let rP := candW2PolMixRecords (c23At 42) 113 .dupPos
     let rN := candW2PolMixRecords (c23At 42) 109 .dupNeg
     rP.scopeHandle = 13 ∧ rN.scopeHandle = 13 ∧ rP.slot = 1 ∧ rN.slot = 1 ∧
     rP.stk = [false, false] ∧ rN.stk = [true, true, false] ∧ polMixDecision rP rN = false) ∧
    (∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix allLAPP c23Term c23Term_closed) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = 89 ∧
      12 ≤ silentCount cs ∧ silentCount cs ≤ 712 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 9)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c23_agree_check
  have hC := c23_multibit_coords_check
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
  exact ⟨hFans, hFin,
    ⟨hC.1.1.1.1.1.1.1.1.1, hC.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.2,
     hC.1.1.1.1.1.2, hC.1.1.1.1.2, hC.1.1.1.2⟩,
    live_replay_of_audit c23Term_closed c23_audit_check⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c32_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests c32Start 118 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c32_audit_check :
    (ReferenceDriver.finish? polMixOracle 118 c32Start).map FrozenBetaSimulation.LambdaSpine.audit =
      some (114, 12, 18, 6, some (TwoCommReadbackExample.numeral 8)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private theorem c32_multibit_coords_check :
    let rP1 := candW2PolMixRecords (c32At 33) 70 .dupPos
    let rN1 := candW2PolMixRecords (c32At 33) 60 .dupNeg
    let rP2 := candW2PolMixRecords (c32At 92) 176 .dupPos
    let rN2 := candW2PolMixRecords (c32At 92) 133 .dupNeg
    let rAP := candW2PolMixRecords (c32At 93) 195 .dupPos
    let rAN := candW2PolMixRecords (c32At 93) 191 .dupNeg
    (rP1.scopeHandle == 13 && rN1.scopeHandle == 13 && rP1.slot == 1 && rN1.slot == 1 &&
     rP1.stk == [false, false] && rN1.stk == [false, true, false] && !polMixDecision rP1 rN1 &&
     rP2.scopeHandle == 13 && rN2.scopeHandle == 13 && rP2.slot == 1 && rN2.slot == 1 &&
     rP2.stk == [true, false, true, false] && rN2.stk == [true, true, true, false] && !polMixDecision rP2 rN2 &&
     rAP.stk == [true, false, true, false] && rAN.stk == [true, false, true, false] && polMixDecision rAP rAN) = true := by
  decide +kernel

/-- **Canonical Family 3B (`C3 C2 → C8`, Asymmetric Church Numerals, 4-Bit Dynamic `stk`)**:
    Exact step-by-step agreement `polMixOracle = FrontCopyFanHistory.compareRequests` across ALL
    114 commits (`12 lam×dupNeg, 18 ANN, 6 COMM`), exercising **4-bit** dyadic bit-stacks
    (`[true, false, true, false]` vs `[true, true, true, false]` at step 92 `(176, 133)` with
    IDENTICAL `(scopeHandle = 13, slot = 1)`!), and live `candW2PolMix` terminal replay reading
    back `numeral 8` with `18 ≤ silentCount cs ≤ 912`! -/
theorem c32_polMix_exact_agreement :
    (∀ k ≤ 118, ∀ p n,
      ActiveAt nativeSignature (c32At k).net p n .dupPos .dupNeg →
      polMixOracle (c32At k) p n = FrontCopyFanHistory.compareRequests (c32At k) p n) ∧
    ReferenceDriver.finish? polMixOracle 118 c32Start =
      ReferenceDriver.finish? FrontCopyFanHistory.compareRequests 118 c32Start ∧
    (let rP1 := candW2PolMixRecords (c32At 33) 70 .dupPos
     let rN1 := candW2PolMixRecords (c32At 33) 60 .dupNeg
     let rP2 := candW2PolMixRecords (c32At 92) 176 .dupPos
     let rN2 := candW2PolMixRecords (c32At 92) 133 .dupNeg
     rP1.scopeHandle = 13 ∧ rN1.scopeHandle = 13 ∧ rP1.slot = 1 ∧ rN1.slot = 1 ∧
     rP1.stk = [false, false] ∧ rN1.stk = [false, true, false] ∧ polMixDecision rP1 rN1 = false ∧
     rP2.scopeHandle = 13 ∧ rN2.scopeHandle = 13 ∧ rP2.slot = 1 ∧ rN2.slot = 1 ∧
     rP2.stk = [true, false, true, false] ∧ rN2.stk = [true, true, true, false] ∧ polMixDecision rP2 rN2 = false) ∧
    (∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix allLAPP c32Term c32Term_closed) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = 114 ∧
      18 ≤ silentCount cs ∧ silentCount cs ≤ 912 ∧
      readsDecorated gz.val (TwoCommReadbackExample.numeral 8)) := by
  have ⟨_, hFans, hFin⟩ := checkTraceAllFansAgree_sound c32_agree_check
  have hC := c32_multibit_coords_check
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
  exact ⟨hFans, hFin,
    ⟨hC.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hC.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hC.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hC.1.1.1.1.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.1.1.1.2,
     hC.1.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.1.2, hC.1.1.1.1.1.1.2,
     hC.1.1.1.1.1.2, hC.1.1.1.1.2, hC.1.1.1.2⟩,
    live_replay_of_audit c32Term_closed c32_audit_check⟩

/-! ### 5.6 Family 4 — Strict Advancement Over Track 29G: Same-`(scopeHandle, slot)` `POL_MIX`
              Commutation Witnesses & `dupPos >< app` Dynamic `stk` Push/Pop Witness! -/

/-- Track 29G's integer-only pairing predicate (`scopeHandle == scopeHandle && slot == slot`)
    ignoring `stk`. -/
def legacy29GDecision (rA rB : CandW2PolMixRecord) : Bool :=
  (rA.scopeHandle == rB.scopeHandle) && (rA.slot == rB.slot)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem c22_step25_active_check :
    (PortOrigin.First.moves (c22At 25).net).contains ⟨50, 41, .dupPos, .dupNeg⟩ = true := by
  decide +kernel

/-- **STRICT ADVANCEMENT OVER TRACK 29G (`polMix_same_handle_slot_distinguished_by_stk`)**:
    Proves that on LIVE UTLC reduction states (`C2 C2` step 25 `(50, 41)`, `C2 C3` step 42
    `(113, 109)`, and `C3 C2` step 92 `(176, 133)`), two active fans carry **IDENTICAL
    `(scopeHandle, slot)`** and non-empty `stk ≠ []` where:
    - `polMixOracle` / `polMixDecision` evaluates **`false` (`COMM`)** (agreeing with upstream
      `FrontCopyFanHistory.compareRequests`),
    - whereas Track 29G's integer-only predicate `legacy29GDecision` COLLIDES to **`true` (`ANN`)**! -/
theorem polMix_same_handle_slot_distinguished_by_stk :
    -- (1) Live C2 C2 step 25 (50, 41): same (h=11, slot=1), 2-bit stk [0,0] vs [1,0]
    (let rP := candW2PolMixRecords (c22At 25) 50 .dupPos
     let rN := candW2PolMixRecords (c22At 25) 41 .dupNeg
     rP.scopeHandle = rN.scopeHandle ∧ rP.slot = rN.slot ∧ rP.stk ≠ [] ∧ rN.stk ≠ [] ∧
     legacy29GDecision rP rN = true ∧ polMixDecision rP rN = false ∧
     polMixOracle (c22At 25) 50 41 = FrontCopyFanHistory.compareRequests (c22At 25) 50 41) ∧
    -- (2) Live C2 C3 step 42 (113, 109): same (h=13, slot=1), 2-bit [0,0] vs 3-bit [1,1,0]
    (let rP := candW2PolMixRecords (c23At 42) 113 .dupPos
     let rN := candW2PolMixRecords (c23At 42) 109 .dupNeg
     rP.scopeHandle = rN.scopeHandle ∧ rP.slot = rN.slot ∧ rP.stk ≠ [] ∧ rN.stk ≠ [] ∧
     legacy29GDecision rP rN = true ∧ polMixDecision rP rN = false) ∧
    -- (3) Live C3 C2 step 92 (176, 133): same (h=13, slot=1), 4-bit [1,0,1,0] vs [1,1,1,0]
    (let rP := candW2PolMixRecords (c32At 92) 176 .dupPos
     let rN := candW2PolMixRecords (c32At 92) 133 .dupNeg
     rP.scopeHandle = rN.scopeHandle ∧ rP.slot = rN.slot ∧ rP.stk ≠ [] ∧ rN.stk ≠ [] ∧
     legacy29GDecision rP rN = true ∧ polMixDecision rP rN = false) := by
  have ⟨hF22, _, hC22, _, _, _⟩ := c22_polMix_exact_agreement
  have ⟨_, _, hC23, _⟩ := c23_polMix_exact_agreement
  have ⟨_, _, hC32, _⟩ := c32_polMix_exact_agreement
  have hAct22 : ActiveAt nativeSignature (c22At 25).net 50 41 .dupPos .dupNeg :=
    (PortOrigin.First.mem_moves (c22At 25).net ⟨50, 41, .dupPos, .dupNeg⟩).mp
      (List.contains_iff_mem.mp c22_step25_active_check)
  refine ⟨?_, ?_, ?_⟩
  · rcases hC22 with ⟨_, _, hPh, hNh, hPs, hNs, hPst, hNst, _, _, hDec⟩
    exact ⟨hPh.trans hNh.symm, hPs.trans hNs.symm,
      (fun h => by rw [hPst] at h; cases h),
      (fun h => by rw [hNst] at h; cases h),
      (by unfold legacy29GDecision; rw [hPh, hNh, hPs, hNs]; rfl),
      hDec, hF22 25 (by decide) 50 41 hAct22⟩
  · rcases hC23 with ⟨hPh, hNh, hPs, hNs, hPst, hNst, hDec⟩
    exact ⟨hPh.trans hNh.symm, hPs.trans hNs.symm,
      (fun h => by rw [hPst] at h; cases h),
      (fun h => by rw [hNst] at h; cases h),
      (by unfold legacy29GDecision; rw [hPh, hNh, hPs, hNs]; rfl),
      hDec⟩
  · rcases hC32 with ⟨_, _, _, _, _, _, _, hPh, hNh, hPs, hNs, hPst, hNst, hDec⟩
    exact ⟨hPh.trans hNh.symm, hPs.trans hNs.symm,
      (fun h => by rw [hPst] at h; cases h),
      (fun h => by rw [hNst] at h; cases h),
      (by unfold legacy29GDecision; rw [hPh, hNh, hPs, hNs]; rfl),
      hDec⟩

/-- **Algebraic `dupPos >< app` + `lam >< dupNeg` + `COMM` + `stripOnes` Dynamic Stack Witness**:
    Directly proves that:
    1. `dupPos >< app` with `varShiftArg = 1` spawns live `.afR false false (.bshiftInv 0 1)`,
       dynamically pushing `true` onto `[false]` (`(1, [false]) ↦ (0, [true, false])`) and a second
       step pushes `false` (`(0, [true, false]) ↦ (0, [false, true, false])`);
    2. `lam >< dupNeg` spawns live `.bshift 0`, dynamically popping `false` then `true` back to `(1, [false])`;
    3. `COMM` spawns live `.pushBit false` / `.pushBit true`, strictly separating identical `(h, slot)` fans;
    4. `polMixDecision` identifies equivalent trailing-`1`-ray representations (`[false, true, true] ~ [false]`). -/
theorem dupPos_app_and_polMix_algebraic_witness :
    let rDup : CandW2PolMixRecord :=
      ⟨false, false, .polPos, false, 1, [false], 7, 0, 0, .id, .id, .id, 0, 0⟩
    let rApp : CandW2PolMixRecord :=
      ⟨false, false, .polPos, false, 1, [false], 9, 1, 0, .id, .id, .id, 0, 0⟩
    let rAfterApp1 := absorbedChildRecord .dupPos .app false rDup rApp 2 .dupNeg
    let rAfterApp2 := absorbMgr (.afR false false (.bshiftInv 0 1) 7) rAfterApp1
    let rAfterLam1 := absorbMgr (.afL false false (.bshift 0) 7) rAfterApp2
    let rAfterLam2 := absorbMgr (.afL false false (.bshift 0) 7) rAfterLam1
    let rComm0 := absorbedChildRecord .dupPos .dupNeg false rDup rApp 0 .dupNeg
    let rComm1 := absorbedChildRecord .dupPos .dupNeg false rDup rApp 1 .dupNeg
    let rRay   := { rDup with stk := [false, true, true] }
    rAfterApp1.slot = 0 ∧ rAfterApp1.stk = [true, false] ∧
    rAfterApp2.slot = 0 ∧ rAfterApp2.stk = [false, true, false] ∧
    rAfterLam1.slot = 0 ∧ rAfterLam1.stk = [true, false] ∧
    rAfterLam2.slot = 1 ∧ rAfterLam2.stk = [false] ∧
    rComm0.scopeHandle = rComm1.scopeHandle ∧ rComm0.slot = rComm1.slot ∧
    rComm0.stk = [false, false] ∧ rComm1.stk = [true, false] ∧
    legacy29GDecision rComm0 rComm1 = true ∧ polMixDecision rComm0 rComm1 = false ∧
    polMixDecision rDup rRay = true := by
  decide

/-! ### 5.7 Family 5 — Preserved Track 29G Canonical Suite (`selfId`, `Omega` 30-Step Unbounded `stk`,
              Universal `Separated`, Universal `LampingCommCriterion.Covered`, & Flagship Synthesis) -/

def selfIdTerm : Term := .app (.lam (.app (.var 0) (.var 0))) idTerm

theorem selfIdTerm_closed : selfIdTerm.Closed := by
  simp [selfIdTerm, idTerm, Term.Closed, Term.Scoped]

private def selfIdStart : RefState := refInit allLAPP selfIdTerm
private def selfIdAt (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle) k selfIdStart

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests selfIdStart 10 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_audit_check :
    (ReferenceDriver.finish? polMixOracle 10 selfIdStart).map FrozenBetaSimulation.LambdaSpine.audit =
      some (8, 1, 1, 0, some idTerm) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem selfId_lamping_confirmed_check :
    (CompleteMeetingKeys.key selfIdTerm (selfIdAt 5) 12 13).any (fun k =>
      (CommHistorySearch.tables OmegaCommHistories.base selfIdTerm selfIdStart.net k [[]]).any
        (fun w => BindingChoice.select w == some true) &&
      FinitePortCompletion.check (CommHistoryCompatibility.noCrossAt OmegaCommHistories.base selfIdTerm selfIdStart.net k)
        [] (FiniteSourceHistory.initial selfIdTerm) 4) = true := by
  decide +kernel

theorem selfId_polMix_exact_agreement :
    (∀ k ≤ 10, ∀ p n,
      ActiveAt nativeSignature (selfIdAt k).net p n .dupPos .dupNeg →
      polMixOracle (selfIdAt k) p n = FrontCopyFanHistory.compareRequests (selfIdAt k) p n) ∧
    ((candW2PolMixRecords (selfIdAt 5) 12 .dupPos).stk = [false] ∧
     polMixOracle (selfIdAt 5) 12 13 = true) ∧
    (∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      selfIdTerm (selfIdAt 5) 12 13 b ↔ b = polMixOracle (selfIdAt 5) 12 13) ∧
    (∃ cs gz, Trace (LiveFire candW2PolMix) cs (start candW2PolMix allLAPP selfIdTerm selfIdTerm_closed) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      (cs.filterMap Charge.commit).length = 8 ∧
      1 ≤ silentCount cs ∧ silentCount cs ≤ 64 ∧ readsDecorated gz.val idTerm) := by
  have ⟨_, hFans, _⟩ := checkTraceAllFansAgree_sound selfId_agree_check
  have hC : (candW2PolMixRecords (selfIdAt 5) 12 .dupPos).stk = [false] ∧
      polMixOracle (selfIdAt 5) 12 13 = true := by decide +kernel
  have hLamp : ∀ b, SourceTableSemantics.Justifies (LampingCommCriterion.reader OmegaCommHistories.base)
      selfIdTerm (selfIdAt 5) 12 13 b ↔ b = polMixOracle (selfIdAt 5) 12 13 := by
    rw [hC.2]; intro b
    cases hk : CompleteMeetingKeys.key selfIdTerm (selfIdAt 5) 12 13 with
    | none => have c := selfId_lamping_confirmed_check; rw [hk] at c; cases c
    | some k =>
      have c := selfId_lamping_confirmed_check; rw [hk] at c
      simp only [Option.any_some, Bool.and_eq_true] at c
      have hinit : (selfIdAt 5).initialNet = selfIdStart.net := by
        obtain ⟨_, pre⟩ := ReferenceDriver.repeat_prefix polMixOracle 5 selfIdStart
        exact RefState.initialNet_of_steps pre
      have hsel : CompleteKeyDecisions.Selects (LampingCommCriterion.reports OmegaCommHistories.base)
          selfIdTerm selfIdStart.net k true :=
        ((CommHistoryCompatibility.finite_ann_iff selfIdTerm_closed).mp
          ⟨selects_of_tables_any selfIdTerm_closed c.1, 4, c.2⟩).2
      rw [CompleteKeyDecisions.at_key hk, hinit]
      exact ⟨fun h => BindingReportSupport.unique h hsel, fun e => e ▸ hsel⟩
  exact ⟨hFans, hC, hLamp, live_replay_of_audit selfIdTerm_closed selfId_audit_check⟩

theorem omega_closed : ReferenceExamples.omega.Closed := by
  simp [ReferenceExamples.omega, ReferenceExamples.dupTerm, Term.Closed, Term.Scoped]

private def omegaStart : RefState := refInit allLAPP ReferenceExamples.omega
private def omegaAt (k : Nat) : RefState := Nat.repeat (ReferenceDriver.tick polMixOracle) k omegaStart

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem omega_agree_check :
    checkTraceAllFansAgree polMixOracle FrontCopyFanHistory.compareRequests omegaStart 30 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem omega_30_enabled_and_stk_growth :
    ((List.range 30).all fun k => (ReferenceDriver.next polMixOracle (omegaAt k)).isSome) &&
    ((omegaAt 30).past.length == 30) &&
    ((omegaAt 30).past.countP (fun f => f.action.positive == .lam && f.action.negative == .dupNeg) == 4) &&
    ((omegaAt 30).past.countP (fun f => f.action.pairing == some false) == 4) &&
    ((candW2PolMixRecords (omegaAt 7) 14 .dupPos).stk == [false]) &&
    ((candW2PolMixRecords (omegaAt 14) 26 .dupPos).stk == [false, false]) &&
    ((candW2PolMixRecords (omegaAt 21) 38 .dupPos).stk == [false, true, false]) &&
    ((candW2PolMixRecords (omegaAt 28) 50 .dupPos).stk == [false, true, true, false]) &&
    !polMixOracle (omegaAt 7) 14 7 && !polMixOracle (omegaAt 14) 26 23 &&
    polMixOracle (omegaAt 9) 24 19 = true := by
  decide +kernel

/-- **Canonical Family 5B (`Omega`, 30-Step Unbounded Dynamic `stk` Growth `len 1 → 2 → 3 → 4`)**:
    Exact agreement with BOTH `FrontCopyFanHistory.compareRequests` AND `OmegaCommHistories.reader`
    at every step `k ≤ 30`, with genuine dynamic dyadic stack growth across 4 generations! -/
theorem omega_polMix_exact_agreement :
    (∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      polMixOracle (omegaAt k) p n = FrontCopyFanHistory.compareRequests (omegaAt k) p n) ∧
    (∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
        d = polMixOracle (omegaAt k) p n) ∧
    ((candW2PolMixRecords (omegaAt 7) 14 .dupPos).stk = [false] ∧
     (candW2PolMixRecords (omegaAt 14) 26 .dupPos).stk = [false, false] ∧
     (candW2PolMixRecords (omegaAt 21) 38 .dupPos).stk = [false, true, false] ∧
     (candW2PolMixRecords (omegaAt 28) 50 .dupPos).stk = [false, true, true, false]) := by
  have ⟨hRepEq, hFans, _⟩ := checkTraceAllFansAgree_sound omega_agree_check
  have hWaiting : ∀ k ≤ 30, ∀ p n,
      ActiveAt nativeSignature (omegaAt k).net p n .dupPos .dupNeg →
      ∀ d, SourceTableSemantics.Justifies OmegaCommHistories.reader ReferenceExamples.omega (omegaAt k) p n d ↔
        d = polMixOracle (omegaAt k) p n := by
    intro k hk p n hAct d
    have hEqSt : omegaAt k = Nat.repeat (ReferenceDriver.tick FrontCopyFanHistory.compareRequests) k OmegaAuditedOrigins.seed :=
      hRepEq k hk
    obtain ⟨_, hPre⟩ := ReferenceDriver.repeat_prefix FrontCopyFanHistory.compareRequests k OmegaAuditedOrigins.seed
    rw [← hEqSt] at hPre
    rw [show polMixOracle (omegaAt k) p n = FrontCopyFanHistory.compareRequests (omegaAt k) p n from
      hFans k hk p n hAct]
    exact OmegaCommHistories.waiting hPre hAct d
  have hG := omega_30_enabled_and_stk_growth
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hG
  exact ⟨hFans, hWaiting,
    ⟨hG.1.1.1.1.1.1.2, hG.1.1.1.1.1.2, hG.1.1.1.1.2, hG.1.1.1.2⟩⟩

theorem separated_polMix_exact_agreement {t : Term} (ct : t.Closed)
    (hSep : LampingCommCriterion.Separated t) (A : Placement) (other : Oracle)
    {k : Nat} {r : RefState} (pre : Steps (RefStep polMixOracle) k (refInit A t) r)
    (p n : Nat) (hLive : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    polMixOracle r p n = other r p n := by
  obtain ⟨_, run, _⟩ := pre.labels
  obtain ⟨_, _, _, _, typ, apart⟩ := hSep
  obtain ⟨_, initPaint⟩ := FrozenBetaSimulation.compiled A typ
  obtain ⟨_, here, _⟩ := FrozenBetaSimulation.trace (compileRoot_wellFormed A t ct) initPaint run
  exact (here.no_meeting apart hLive).elim

theorem lampingCovered_polMix_agreement {t : Term} (hCov : LampingCommCriterion.Covered t) :
    t.Closed ∧
    (∃ n, ∀ o : Oracle, FrozenExpansionTransfer.OrdinaryHalt o t n) ∧
    (∃ (ct : t.Closed) (cs : List Charge) (gz : Live candW2PolMix),
      Trace (LiveFire candW2PolMix) cs (start candW2PolMix allLAPP t ct) gz ∧
      Terminal (RunStep candW2PolMix) gz ∧
      silentCount cs ≤ 8 * (cs.filterMap Charge.commit).length) := by
  obtain ⟨ct, n, hAll⟩ := hCov.native
  obtain ⟨_, z, tr, hStop, _, _⟩ := hAll polMixOracle
  obtain ⟨cs, gz, hTrG, hComG, _, _, hUB, hTermG, _⟩ := candW2PolMix_replay_trace_live ct tr
  exact ⟨ct, ⟨n, hAll⟩, ⟨ct, cs, gz, hTrG, hTermG hStop, by rw [hComG, List.length_map]; exact hUB⟩⟩

/-- **FLAGSHIP UNIFIED TRACK 31G THEOREM (`polMix_flagship_nonempty_stack_agreement`)**:
    Combines:
    1. Exact Thompson-$F^+$ dyadic presentation relation on full `(slot, stk)` (`CanonPoint`),
    2. Live non-empty-stack (`stk ≠ []`) `polMixOracle = refOracle` agreements on `C2 C2 → C4`,
       `(λf. f (f (λy. y))) (λx. x)` (`allLAPP` & `eager`), `C2 C3 → C9` (`maxStk = 3`),
       `C3 C2 → C8` (`maxStk = 4`), `selfId`, `Omega` (30-step `len 1 → 4`), and universal `Separated`,
    3. Strict same-`(scopeHandle, slot)` `POL_MIX` separation witnesses impossible for Track 29G,
    4. Full `10/10` upstream `S8S10.Refinement`, `B2 (4, 6, 21)`, and `B5-W2` `PolyRAM` explicitly
       accounting for dynamic `stk.length`! -/
theorem polMix_flagship_nonempty_stack_agreement :
    (∀ m₁ m₂, m₁ < m₂ → ∀ x : CanonPoint,
      (PolMixRope.cat (.bshift m₁) (.bshift m₂)).eval x =
        (PolMixRope.cat (.bshift (m₂ + 1)) (.bshift m₁)).eval x) ∧
    (polMixOracle (c22At 25) 50 41 = false ∧
      legacy29GDecision (candW2PolMixRecords (c22At 25) 50 .dupPos) (candW2PolMixRecords (c22At 25) 41 .dupNeg) = true ∧
      (candW2PolMixRecords (c22At 16) 45 .dupNeg).stk = [true, false, false]) ∧
    (polMixOracle (ffIdAtLapp 5) 14 15 = true ∧
      (candW2PolMixRecords (ffIdAtLapp 5) 14 .dupPos).stk = [false] ∧
      polMixOracle (ffIdAtEager 4) 10 11 = true) ∧
    (polMixOracle (c23At 42) 113 109 = false ∧
      (candW2PolMixRecords (c23At 42) 109 .dupNeg).stk = [true, true, false] ∧
      polMixOracle (c32At 92) 176 133 = false ∧
      (candW2PolMixRecords (c32At 92) 176 .dupPos).stk = [true, false, true, false] ∧
      (candW2PolMixRecords (c32At 92) 133 .dupNeg).stk = [true, true, true, false]) ∧
    (CostBound polMixOracle candW2PolMix (fun n u => 5 * n + 21 * u) ∧
      PeakWidthBoundW2 candW2PolMix candW2PolMixCostModel polMixWidthBound ∧
      PolyRAM polMixOracle candW2PolMix candW2PolMixCostModel) := by
  have ⟨_, _, hC22, _, _, _⟩ := c22_polMix_exact_agreement
  have ⟨_, _, hFF, _, _⟩ := ffId_polMix_exact_agreement
  have ⟨_, _, hC23, _⟩ := c23_polMix_exact_agreement
  have ⟨_, _, hC32, _⟩ := c32_polMix_exact_agreement
  have ⟨hW1, _, _⟩ := polMix_same_handle_slot_distinguished_by_stk
  have ⟨hCost, _, hW, hPoly⟩ := candW2PolMix_unconditional_b2_b5_refinement
  exact ⟨fun _ _ hlt x => fplus_thompson_F_dyadic_relation hlt x,
    ⟨hC22.2.2.2.2.2.2.2.2.2.2, hW1.2.2.2.2.1, hC22.2.1⟩,
    ⟨hFF.2.2.1, hFF.1, hFF.2.2.2.2.2⟩,
    ⟨hC23.2.2.2.2.2.2, hC23.2.2.2.2.2.1,
     hC32.2.2.2.2.2.2.2.2.2.2.2.2.2, hC32.2.2.2.2.2.2.2.2.2.2.2.1, hC32.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hCost, hW, hPoly⟩⟩

end S8S10.PolMixBridge.CanonicalAgreements
