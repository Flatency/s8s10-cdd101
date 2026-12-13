import S8S10.RAMPotentialCertificate
import S8S10.ContractWirePath
import S8S10.OracleSpecTransport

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
    PART 4 — General BipolarAF Manager-Erasure Functor (`eraseManagers`)
             for ALL 3 Managers (`afL`, `afR`, `afE`) on Arbitrary Nets
    ============================================================================ -/

namespace S8S10.Candidate101W2.ManagerErasure

open S8S10
open S8S10.ContractWire
open S8S10.ContractWire.Connectivity
open S8S10.ContractWirePath
open S8S10.FanNativeWires (ends deg)
open S8S10.W2Helpers
open S8S10.Candidate101W2
open S8S10.Candidate101W2.RefinementAdvance

section GenericErasure

variable {R M : Type}

/-- Core nodes of a decorated net, retaining their exact original node IDs and native tags. -/
def coreNodes (g : Net (Cell R M)) : List (Nat × Tag) :=
  g.nodes.filterMap fun (id, c) =>
    match c with
    | .core t _ => some (id, t)
    | .manager _ _ => none

/-- Node IDs of all managers in a decorated net. -/
def managerIds (g : Net (Cell R M)) : List Nat :=
  g.nodes.filterMap fun (id, c) =>
    match c with
    | .core _ _ => none
    | .manager _ _ => some id

/-- Map an endpoint to a `Joint`: every manager port becomes `.socket id`; every core port
    and boundary pin remains `.outer e`. -/
def eraseEnd (g : Net (Cell R M)) : Endpoint → Joint
  | .pin k => .outer (.pin k)
  | .port n k => if n ∈ managerIds g then .socket n else .outer (.port n k)

/-- Wire list of `g` viewed as joint links with manager nodes collapsed to sockets. -/
def eraseLinks (g : Net (Cell R M)) : List Link :=
  g.wires.map fun (u, v) => (eraseEnd g u, eraseEnd g v)

/-- **Universal Manager-Erasure Projection (`eraseManagers`)**:
    Removes all manager nodes by suppressing their degree-2 sockets, preserving every core node
    (with its original ID and tag) and splicing wires through arbitrary chains of managers.
    Closed manager-only cycles vanish cleanly (exactly as in `S8S10.AffineAdminPatch.project`). -/
def eraseManagers (g : Net (Cell R M)) : Net Tag :=
  ⟨coreNodes g,
   ((managerIds g).foldl (fun ws k => suppress k ws) (eraseLinks g)).filterMap leave⟩

theorem mem_coreNodes_iff {g : Net (Cell R M)} {id : Nat} {t : Tag} :
    (id, t) ∈ coreNodes g ↔ ∃ r, (id, .core t r) ∈ g.nodes := by
  unfold coreNodes
  constructor
  · intro h
    obtain ⟨⟨j, c⟩, hmem, hc⟩ := List.mem_filterMap.mp h
    cases c with
    | core tag r =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨r, hmem⟩
    | manager _ _ => cases hc
  · rintro ⟨r, hmem⟩
    exact List.mem_filterMap.mpr ⟨(id, .core t r), hmem, rfl⟩

theorem mem_managerIds_iff {g : Net (Cell R M)} {id : Nat} :
    id ∈ managerIds g ↔ ∃ s m, (id, .manager s m) ∈ g.nodes := by
  unfold managerIds
  constructor
  · intro h
    obtain ⟨⟨j, c⟩, hmem, hc⟩ := List.mem_filterMap.mp h
    cases c with
    | core _ _ => cases hc
    | manager s m =>
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨s, m, hmem⟩
  · rintro ⟨s, m, hmem⟩
    exact List.mem_filterMap.mpr ⟨(id, .manager s m), hmem, rfl⟩

private theorem coreNodes_map_fst_sublist (ns : List (Nat × Cell R M)) :
    ((ns.filterMap fun (id, c) => match c with | .core t _ => some (id, t) | .manager _ _ => none).map Prod.fst).Sublist
      (ns.map Prod.fst) := by
  induction ns with
  | nil => exact .slnil
  | cons hd tl ih =>
    rcases hd with ⟨id, c⟩
    cases c with
    | core t r => simpa using ih.cons₂ id
    | manager s m => simpa using ih.cons id

private theorem managerIds_sublist (ns : List (Nat × Cell R M)) :
    (ns.filterMap fun (id, c) => match c with | .core _ _ => none | .manager _ _ => some id).Sublist
      (ns.map Prod.fst) := by
  induction ns with
  | nil => exact .slnil
  | cons hd tl ih =>
    rcases hd with ⟨id, c⟩
    cases c with
    | core t r => simpa using ih.cons id
    | manager s m => simpa using ih.cons₂ id

theorem coreNodes_ids_nodup {g : Net (Cell R M)} (nd : (g.nodes.map Prod.fst).Nodup) :
    ((coreNodes g).map Prod.fst).Nodup :=
  (coreNodes_map_fst_sublist g.nodes).nodup nd

theorem managerIds_nodup {g : Net (Cell R M)} (nd : (g.nodes.map Prod.fst).Nodup) :
    (managerIds g).Nodup :=
  (managerIds_sublist g.nodes).nodup nd

private theorem nodup_fst_unique {α : Type} {xs : List (Nat × α)}
    (nd : (xs.map Prod.fst).Nodup) {i : Nat} {a b : α}
    (ha : (i, a) ∈ xs) (hb : (i, b) ∈ xs) : a = b := by
  induction xs with
  | nil => cases ha
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with ha1 | hatl <;> rcases List.mem_cons.mp hb with hb1 | hbtl
    · cases ha1; cases hb1; rfl
    · cases ha1; exact (hNotIn (List.mem_map.mpr ⟨(i, b), hbtl, rfl⟩)).elim
    · cases hb1; exact (hNotIn (List.mem_map.mpr ⟨(i, a), hatl, rfl⟩)).elim
    · exact ih hNdTl hatl hbtl

private theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} (nd : (xs.map Prod.fst).Nodup) {k : α} {v : β}
    (hmem : (k, v) ∈ xs) : xs.lookup k = some v := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hmem with h1 | htl
    · cases h1; simp [List.lookup]
    · have hne : k ≠ a := fun eq => hNotIn (eq ▸ List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      have hbeq : (k == a) = false := beq_false_of_ne hne
      simp [List.lookup, hbeq, ih hNdTl htl]

theorem core_not_mem_managerIds {g : Net (Cell R M)} (nd : (g.nodes.map Prod.fst).Nodup)
    {id : Nat} {t : Tag} {r : R} (hmem : (id, .core t r) ∈ g.nodes) :
    id ∉ managerIds g := by
  intro hm
  obtain ⟨s, m, hmgr⟩ := mem_managerIds_iff.mp hm
  cases nodup_fst_unique nd hmem hmgr

theorem eraseEnd_of_core {g : Net (Cell R M)} (nd : (g.nodes.map Prod.fst).Nodup)
    {id : Nat} {t : Tag} {r : R} (hmem : (id, .core t r) ∈ g.nodes) (k : Nat) :
    eraseEnd g (.port id k) = .outer (.port id k) := by
  simp [eraseEnd, core_not_mem_managerIds nd hmem]

theorem eraseEnd_of_manager {g : Net (Cell R M)} {id : Nat} {s : Polarity} {m : M}
    (hmem : (id, .manager s m) ∈ g.nodes) (k : Nat) :
    eraseEnd g (.port id k) = .socket id := by
  have hm : id ∈ managerIds g := mem_managerIds_iff.mpr ⟨s, m, hmem⟩
  simp [eraseEnd, hm]

private theorem jointEnds_eraseLinks (g : Net (Cell R M)) :
    ContractInventory.jointEnds (eraseLinks g) = (ends g.wires).map (eraseEnd g) := by
  unfold ContractInventory.jointEnds eraseLinks ends
  induction g.wires with
  | nil => rfl
  | cons w tl ih =>
    rcases w with ⟨u, v⟩
    simpa [List.flatMap_cons] using ih

private theorem slots_map_eraseEnd_perm {g : Net (Cell R M)}
    (nd : (g.nodes.map Prod.fst).Nodup) :
    ∀ (ns : List (Nat × Cell R M)), (∀ p ∈ ns, p ∈ g.nodes) →
      ((ns.flatMap (ContractInventory.slots (cellSignature R M))).map (eraseEnd g)).Perm
        ((ns.filterMap fun (id, c) => match c with | .core _ _ => none | .manager _ _ => some id).flatMap
          (fun m => [.socket m, .socket m]) ++
         ((ns.filterMap fun (id, c) => match c with | .core t _ => some (id, t) | .manager _ _ => none).flatMap
          (ContractInventory.slots nativeSignature)).map Joint.outer) := by
  intro ns hsub
  induction ns with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨id, c⟩
    have hhd : (id, c) ∈ g.nodes := hsub _ List.mem_cons_self
    have htl := ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
    cases c with
    | core t r =>
      have hNotM : id ∉ managerIds g := core_not_mem_managerIds nd hhd
      have hSlot : ((ContractInventory.slots (cellSignature R M) (id, .core t r)).map (eraseEnd g)) =
          (ContractInventory.slots nativeSignature (id, t)).map Joint.outer := by
        unfold ContractInventory.slots
        simp [cellSignature, nativeSignature, List.map_map, Function.comp_def, eraseEnd, hNotM]
      simp only [List.flatMap_cons, List.map_append, List.filterMap_cons, hSlot]
      refine (htl.append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm).append_right _
    | manager s m =>
      have hInM : id ∈ managerIds g := mem_managerIds_iff.mpr ⟨s, m, hhd⟩
      have hSlot : ((ContractInventory.slots (cellSignature R M) (id, .manager s m)).map (eraseEnd g)) =
          [Joint.socket id, Joint.socket id] := by
        unfold ContractInventory.slots
        simp [cellSignature, List.range_succ, eraseEnd, hInM]
      simp only [List.flatMap_cons, List.map_append, List.filterMap_cons, hSlot]
      simpa only [List.append_assoc] using htl.append_left [Joint.socket id, Joint.socket id]

theorem eraseLinks_jointEnds_perm {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) :
    (ContractInventory.jointEnds (eraseLinks g)).Perm
      ((managerIds g).flatMap (fun m => [Joint.socket m, Joint.socket m]) ++
       (((eraseManagers g).portList nativeSignature boundary).map Prod.fst).map Joint.outer) := by
  have nd := ReachableNodeIds.of_wellFormed wf
  have hDecl := ContractInventory.declared_ends wf
  rw [jointEnds_eraseLinks]
  refine (hDecl.map (eraseEnd g)).trans ?_
  rw [ContractInventory.keys, List.map_append]
  have hPins : (ContractInventory.pins boundary.length).map (eraseEnd g) =
      (ContractInventory.pins boundary.length).map Joint.outer := by
    unfold ContractInventory.pins
    simp [List.map_map, Function.comp_def, eraseEnd]
  rw [hPins]
  have hSlots := slots_map_eraseEnd_perm nd g.nodes (fun _ h => h)
  refine (hSlots.append_left _).trans ?_
  change ((ContractInventory.pins boundary.length).map Joint.outer ++
      ((managerIds g).flatMap (fun m => [Joint.socket m, Joint.socket m]) ++
       ((coreNodes g).flatMap (ContractInventory.slots nativeSignature)).map Joint.outer)).Perm _
  rw [ContractInventory.keys (g := eraseManagers g), List.map_append]
  change ((ContractInventory.pins boundary.length).map Joint.outer ++
      ((managerIds g).flatMap (fun m => [Joint.socket m, Joint.socket m]) ++
       ((coreNodes g).flatMap (ContractInventory.slots nativeSignature)).map Joint.outer)).Perm
    ((managerIds g).flatMap (fun m => [Joint.socket m, Joint.socket m]) ++
      ((ContractInventory.pins boundary.length).map Joint.outer ++
       ((coreNodes g).flatMap (ContractInventory.slots nativeSignature)).map Joint.outer))
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem count_flatMap_pair (xs : List Nat) (nd : xs.Nodup) (k : Nat) :
    (xs.flatMap (fun m => [Joint.socket m, .socket m])).count (.socket k) =
      if k ∈ xs then 2 else 0 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp nd
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons, List.mem_cons]
    by_cases hka : k = a
    · subst hka
      have h0 := ih hNdTl
      simp only [hNotIn, ↓reduceIte] at h0
      simp [h0]
    · have hne : (Joint.socket a == Joint.socket k) = false := by
        simp [Ne.symm hka]
      have h0 := ih hNdTl
      simp [hne, hka, h0]

private theorem count_flatMap_pair_outer (xs : List Nat) (e : Endpoint) :
    (xs.flatMap (fun m => [Joint.socket m, .socket m])).count (.outer e) = 0 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, ih]

theorem eraseLinks_deg_socket {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) (k : Nat) :
    deg (.socket k) (eraseLinks g) = if k ∈ managerIds g then 2 else 0 := by
  rw [ContractInventory.joint_count, (eraseLinks_jointEnds_perm wf).count_eq, List.count_append]
  have hOut : ((((eraseManagers g).portList nativeSignature boundary).map Prod.fst).map Joint.outer).count
      (.socket k) = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  rw [hOut, Nat.add_zero]
  exact count_flatMap_pair (managerIds g) (managerIds_nodup (ReachableNodeIds.of_wellFormed wf)) k

theorem eraseLinks_deg_outer {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) (e : Endpoint) :
    deg (.outer e) (eraseLinks g) =
      (((eraseManagers g).portList nativeSignature boundary).map Prod.fst).count e := by
  rw [ContractInventory.joint_count, (eraseLinks_jointEnds_perm wf).count_eq, List.count_append,
    count_flatMap_pair_outer, Nat.zero_add]
  have hCount : ∀ (xs : List Endpoint), (xs.map Joint.outer).count (.outer e) = xs.count e := by
    intro xs
    induction xs with
    | nil => simp
    | cons a tl ih =>
      by_cases h : a = e <;> simp [h, ih]
  exact hCount _

theorem eraseLinks_deg_outer_le_one {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) (e : Endpoint) :
    deg (.outer e) (eraseLinks g) ≤ 1 := by
  rw [eraseLinks_deg_outer wf]
  have hNd := ContractInventory.keys_nodup nativeSignature boundary (eraseManagers g)
    (coreNodes_ids_nodup (ReachableNodeIds.of_wellFormed wf))
  exact List.nodup_iff_count.mp hNd e

private theorem leave_outer_count (ws : List Link) (noneLeft : ∀ k, deg (.socket k) ws = 0) (e : Endpoint) :
    (ends (ws.filterMap leave)).count e = deg (.outer e) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨a, b⟩
    have tail (k : Nat) : deg (.socket k) ws = 0 := by
      have h := noneLeft k
      simp only [deg] at h
      omega
    cases a with
    | socket k => have h := noneLeft k; simp [deg] at h
    | outer u =>
      cases b with
      | socket k => have h := noneLeft k; simp [deg] at h
      | outer v =>
        have rest := ih tail
        by_cases hu : u = e <;> by_cases hv : v = e <;>
          simp [leave, ends, deg, hu, hv] at rest ⊢ <;> omega

theorem eraseManagers_ends_count {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) (e : Endpoint) :
    (ends (eraseManagers g).wires).count e =
      (((eraseManagers g).portList nativeSignature boundary).map Prod.fst).count e := by
  unfold eraseManagers
  dsimp only
  have hNd := managerIds_nodup (ReachableNodeIds.of_wellFormed wf)
  have hDeg := degree_glue (ws := eraseLinks g) (managerIds g) hNd
    (fun k hk => by simpa [hk] using eraseLinks_deg_socket wf k)
  rw [leave_outer_count _ (fun k => by
    rw [hDeg]
    by_cases hk : k ∈ managerIds g
    · have hm : Joint.socket k ∈ (managerIds g).map Joint.socket := List.mem_map_of_mem hk
      simp [hm]
    · have hm : Joint.socket k ∉ (managerIds g).map Joint.socket := by simp [hk]
      simp [hm, eraseLinks_deg_socket wf k, hk]), hDeg]
  have hNot : Joint.outer e ∉ (managerIds g).map Joint.socket := by simp
  simp only [hNot, ↓reduceIte]
  exact eraseLinks_deg_outer wf e

/-- **Exact Wire Characterization of `eraseManagers g`**:
    Two endpoints `u, v` are wired in `eraseManagers g` iff `u ≠ v` and they are connected
    by a walk through managers in `eraseLinks g`. -/
theorem eraseManagers_hasWire_iff {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) (u v : Endpoint) :
    (eraseManagers g).HasWire u v ↔ u ≠ v ∧ Walk (eraseLinks g) (.outer u) (.outer v) := by
  have hNdMgr := managerIds_nodup (ReachableNodeIds.of_wellFormed wf)
  have hNdEnds : (ends (eraseManagers g).wires).Nodup := by
    rw [List.nodup_iff_count]
    intro e
    rw [eraseManagers_ends_count wf]
    exact List.nodup_iff_count.mp (ContractInventory.keys_nodup nativeSignature boundary (eraseManagers g)
      (coreNodes_ids_nodup (ReachableNodeIds.of_wellFormed wf))) e
  have hGlued (hne : u ≠ v) :=
    glued_wire_iff (managerIds g) hNdMgr (eraseLinks_deg_socket wf) (eraseLinks_deg_outer_le_one wf) hne
  constructor
  · intro hw
    have hne : u ≠ v := fun eq => no_loop hNdEnds (eq ▸ hw)
    exact ⟨hne, (hGlued hne).mp hw⟩
  · rintro ⟨hne, hwalk⟩
    exact (hGlued hne).mpr hwalk

private theorem lookup_portList_of_core_eq {g : Net (Cell R M)} {boundary : List Polarity}
    {e : Endpoint}
    (hNotMgr : ∀ id k, e = .port id k → id ∉ managerIds g) :
    ((eraseManagers g).portList nativeSignature boundary).lookup e =
      (g.portList (cellSignature R M) boundary).lookup e := by
  have hNotIn : ∀ (l : List (Endpoint × Polarity)), (∀ p ∈ l, p.1 ≠ e) → l.lookup e = none := by
    intro l h
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      have hne : (e == hd.1) = false := beq_false_of_ne (Ne.symm (h hd List.mem_cons_self))
      simp [List.lookup, hne, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
  have hAppend : ∀ (l₁ l₂ : List (Endpoint × Polarity)),
      (l₁ ++ l₂).lookup e = match l₁.lookup e with | some v => some v | none => l₂.lookup e := by
    intro l₁ l₂
    induction l₁ with
    | nil => rfl
    | cons hd tl ih =>
      by_cases h : e = hd.1
      · subst h; simp [List.lookup]
      · have hne : (e == hd.1) = false := beq_false_of_ne h
        simp [List.lookup, hne, ih]
  unfold Net.portList eraseManagers
  dsimp only
  rw [hAppend, hAppend]
  cases ((boundary.zipIdx.map fun (p, k) => (Endpoint.pin k, p)).lookup e) with
  | some v => rfl
  | none =>
    have hNodes : ∀ (ns : List (Nat × Cell R M)),
        (∀ id s m, (id, .manager s m) ∈ ns → ∀ k, e ≠ .port id k) →
        ((ns.filterMap fun (id, c) => match c with | .core t _ => some (id, t) | .manager _ _ => none).flatMap
          (fun (id, a) => ((nativeSignature.principal a :: nativeSignature.aux a).zipIdx.map
            fun (p, k) => (Endpoint.port id k, p)))).lookup e =
        (ns.flatMap
          (fun (id, a) => (((cellSignature R M).principal a :: (cellSignature R M).aux a).zipIdx.map
            fun (p, k) => (Endpoint.port id k, p)))).lookup e := by
      intro ns hns
      induction ns with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨id, c⟩
        have htl := ih (fun i s m hm => hns i s m (List.mem_cons_of_mem _ hm))
        cases c with
        | core t r =>
          simp only [List.filterMap_cons, List.flatMap_cons, hAppend]
          rw [htl]
          rfl
        | manager s m =>
          simp only [List.filterMap_cons, List.flatMap_cons, hAppend]
          have hMiss : (((cellSignature R M).principal (.manager s m) :: (cellSignature R M).aux (.manager s m)).zipIdx.map
              fun (p, k) => (Endpoint.port id k, p)).lookup e = none := by
            apply hNotIn
            intro p hp
            obtain ⟨⟨_, k⟩, _, rfl⟩ := List.mem_map.mp hp
            exact Ne.symm (hns id s m List.mem_cons_self k)
          rw [hMiss, htl]
    exact hNodes g.nodes (fun id s m hm k eq => hNotMgr id k eq (mem_managerIds_iff.mpr ⟨s, m, hm⟩))

/-- **`eraseManagers_wellFormed`**: Manager erasure unconditionally preserves `Net.WellFormed`
    (for any boundary, any record type `R`, and any manager type `M`). -/
theorem eraseManagers_wellFormed {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) :
    (eraseManagers g).WellFormed nativeSignature boundary := by
  have hIds := coreNodes_ids_nodup (ReachableNodeIds.of_wellFormed wf)
  have hKeysNd := ContractInventory.keys_nodup nativeSignature boundary (eraseManagers g) hIds
  have hEndsPerm : (ends (eraseManagers g).wires).Perm
      (((eraseManagers g).portList nativeSignature boundary).map Prod.fst) := by
    rw [List.perm_iff_count]
    intro e
    exact eraseManagers_ends_count wf e
  have hEndsNd : (ends (eraseManagers g).wires).Nodup := hEndsPerm.nodup_iff.mpr hKeysNd
  have hPol : (eraseManagers g).polarized nativeSignature boundary = true := by
    have wfRaw := wf
    simp only [Net.WellFormed, Net.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at wfRaw
    let ps := g.portList (cellSignature R M) boundary
    let sign := fun e => ((eraseManagers g).portList nativeSignature boundary).lookup e
    have hLookupPol : ∀ w ∈ g.wires,
        ∃ p q, ps.lookup w.1 = some p ∧ ps.lookup w.2 = some q ∧ p.flip = q := by
      intro ⟨u, v⟩ hw
      have hp := List.all_eq_true.mp wfRaw.2 (u, v) hw
      change (match ps.lookup u, ps.lookup v with | some p, some q => p.flip == q | _, _ => false) = true at hp
      cases h1 : ps.lookup u with
      | none => simp [h1] at hp
      | some p =>
        cases h2 : ps.lookup v with
        | none => simp [h1, h2] at hp
        | some q =>
          simp only [h1, h2, beq_iff_eq] at hp
          exact ⟨p, q, rfl, rfl, hp⟩
    let polOf (e : Endpoint) : Polarity := (ps.lookup e).getD .pos
    let es : List Signed.Edge :=
      g.wires.map fun (u, v) => ((eraseEnd g u, polOf u), (eraseEnd g v, polOf v))
    have hSignedEnds : Signed.ends es = (ends g.wires).map fun e => (eraseEnd g e, polOf e) := by
      unfold Signed.ends es ends
      induction g.wires with
      | nil => rfl
      | cons w tl ih => rcases w with ⟨u, v⟩; simpa [List.flatMap_cons] using ih
    have hInjOnEnds : ∀ e₁ ∈ ends g.wires, ∀ e₂ ∈ ends g.wires,
        (eraseEnd g e₁, polOf e₁) = (eraseEnd g e₂, polOf e₂) → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      obtain ⟨hJ, hP⟩ := Prod.mk.inj heq
      cases e₁ with
      | pin k₁ =>
        cases e₂ with
        | pin k₂ => simp [eraseEnd] at hJ; exact congrArg Endpoint.pin hJ
        | port n₂ s₂ =>
          by_cases hm₂ : n₂ ∈ managerIds g <;> simp [eraseEnd, hm₂] at hJ
      | port n₁ s₁ =>
        cases e₂ with
        | pin k₂ =>
          by_cases hm₁ : n₁ ∈ managerIds g <;> simp [eraseEnd, hm₁] at hJ
        | port n₂ s₂ =>
          by_cases hm₁ : n₁ ∈ managerIds g
          · by_cases hm₂ : n₂ ∈ managerIds g
            · simp only [eraseEnd, hm₁, hm₂, ↓reduceIte, Joint.socket.injEq] at hJ
              subst hJ
              obtain ⟨s, m, hmgr⟩ := mem_managerIds_iff.mp hm₁
              have hSlotOf : ∀ sl, Endpoint.port n₁ sl ∈ ends g.wires → sl = 0 ∨ sl = 1 := by
                intro sl hsl
                have hMem := (ContractInventory.declared_ends wf).mem_iff.mp hsl
                rw [ContractInventory.keys] at hMem
                rcases List.mem_append.mp hMem with hp | hnd
                · obtain ⟨k, _, heq'⟩ := List.mem_map.mp hp; cases heq'
                · obtain ⟨⟨id, c⟩, hid, hsl'⟩ := List.mem_flatMap.mp hnd
                  obtain ⟨k, hk, heq'⟩ := List.mem_map.mp hsl'
                  cases heq'
                  have hc : c = .manager s m :=
                    nodup_fst_unique (ReachableNodeIds.of_wellFormed wf) hid hmgr
                  subst hc
                  simp [cellSignature, List.mem_range] at hk
                  omega
              have hNdPs : (ps.map Prod.fst).Nodup :=
                ContractInventory.keys_nodup (cellSignature R M) boundary g (ReachableNodeIds.of_wellFormed wf)
              have hPol0 : ps.lookup (.port n₁ 0) = some s := by
                apply lookup_of_mem_nodup hNdPs
                unfold ps Net.portList
                apply List.mem_append_right
                apply List.mem_flatMap.mpr
                exact ⟨(n₁, .manager s m), hmgr, by simp [cellSignature]⟩
              have hPol1 : ps.lookup (.port n₁ 1) = some s.flip := by
                apply lookup_of_mem_nodup hNdPs
                unfold ps Net.portList
                apply List.mem_append_right
                apply List.mem_flatMap.mpr
                exact ⟨(n₁, .manager s m), hmgr, by simp [cellSignature]⟩
              rcases hSlotOf s₁ he₁ with rfl | rfl <;> rcases hSlotOf s₂ he₂ with rfl | rfl
              · rfl
              · simp [polOf, hPol0, hPol1] at hP; cases s <;> cases hP
              · simp [polOf, hPol0, hPol1] at hP; cases s <;> cases hP
              · rfl
            · simp [eraseEnd, hm₁, hm₂] at hJ
          · by_cases hm₂ : n₂ ∈ managerIds g
            · simp [eraseEnd, hm₁, hm₂] at hJ
            · simp only [eraseEnd, hm₁, hm₂, ↓reduceIte, Joint.outer.injEq] at hJ
              exact hJ
    have hSignedValid : Signed.Valid sign es := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hSignedEnds]
        have hEndNd := wfRaw.1.1.2
        have hMapNd : ∀ (xs : List Endpoint), xs.Nodup →
            (∀ a ∈ xs, ∀ b ∈ xs, (eraseEnd g a, polOf a) = (eraseEnd g b, polOf b) → a = b) →
            (xs.map fun e => (eraseEnd g e, polOf e)).Nodup := by
          intro xs hnd hinj
          induction xs with
          | nil => simp
          | cons a tl ih =>
            obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp hnd
            apply List.nodup_cons.mpr
            refine ⟨?_, ih hNdTl (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
            intro hmem
            obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
            have heq := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
            exact hNotIn (heq ▸ hb)
        exact hMapNd (ends g.wires) hEndNd hInjOnEnds
      · intro w hw
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hw
        obtain ⟨p, q, hp, hq, hflip⟩ := hLookupPol (u, v) huv
        simp [polOf, hp, hq, hflip]
      · intro e p hmem
        rw [hSignedEnds] at hmem
        obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
        obtain ⟨hJ, hP⟩ := Prod.mk.inj heq
        have ⟨heEq, hNotMgr⟩ : e' = e ∧ ∀ id k, e = .port id k → id ∉ managerIds g := by
          cases e' with
          | pin k =>
            simp only [eraseEnd, Joint.outer.injEq] at hJ
            subst hJ
            exact ⟨rfl, fun _ _ h => by cases h⟩
          | port id k =>
            by_cases hm : id ∈ managerIds g
            · simp [eraseEnd, hm] at hJ
            · simp only [eraseEnd, hm, ↓reduceIte, Joint.outer.injEq] at hJ
              subst hJ
              exact ⟨rfl, fun id' k' h => by cases h; exact hm⟩
        subst heEq
        have hPs : ps.lookup e' = some p := by
          obtain ⟨⟨u, v⟩, huv, hloc⟩ := List.mem_flatMap.mp he'
          obtain ⟨p1, p2, hp1, hp2, _⟩ := hLookupPol (u, v) huv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
          rcases hloc with rfl | rfl
          · simp only [polOf, hp1, Option.getD_some] at hP; rw [hp1, hP]
          · simp only [polOf, hp2, Option.getD_some] at hP; rw [hp2, hP]
        unfold sign
        rw [lookup_portList_of_core_eq hNotMgr, hPs]
    have hPolarized : Signed.Polarized sign (eraseLinks g) :=
      ⟨es, by simp [es, eraseLinks, Signed.forget, List.map_map, Function.comp_def], hSignedValid⟩
    apply List.all_eq_true.mpr
    rintro ⟨u, v⟩ hw
    obtain ⟨p, hu, hv⟩ := Signed.polarized_glue hPolarized (managerIds g) hw
    dsimp only [sign] at hu hv
    dsimp only
    rw [hu, hv]
    simp
  simp only [Net.WellFormed, Net.wellFormedB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem]
  exact ⟨⟨⟨hIds, hEndsNd⟩, fun entry h => hEndsPerm.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) h)⟩, hPol⟩

/-- Presentation invariance of `eraseManagers`: `Presentation g h` preserves `graphOf (eraseManagers ·)`
    for well-formed nets. -/
theorem eraseManagers_presentation {g h : Net (Cell R M)} {boundary : List Polarity}
    (wfG : g.WellFormed (cellSignature R M) boundary)
    (wfH : h.WellFormed (cellSignature R M) boundary)
    (pres : Presentation g h) :
    graphOf (eraseManagers g) = graphOf (eraseManagers h) := by
  have wfEG := eraseManagers_wellFormed wfG
  have wfEH := eraseManagers_wellFormed wfH
  cases pres with
  | rename f inv hl hr =>
    let nm : RepresentativeFire.Names := ⟨f, inv, hl, hr⟩
    have hfInj : Function.Injective f := fun x y hxy => by
      have := congrArg inv hxy; simpa [hl] using this
    have hMgrMem : ∀ k, f k ∈ managerIds (g.renameNodes f) ↔ k ∈ managerIds g := by
      intro k
      simp only [mem_managerIds_iff, Net.renameNodes, List.mem_map]
      constructor
      · rintro ⟨s, m, ⟨⟨j, c⟩, hj, heq⟩⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hjk, rfl⟩
        exact ⟨s, m, hfInj hjk ▸ hj⟩
      · rintro ⟨s, m, hk⟩
        exact ⟨s, m, (k, .manager s m), hk, rfl⟩
    have hEraseEndRename : ∀ e,
        eraseEnd (g.renameNodes f) (renameEndpoint f e) =
          match eraseEnd g e with
          | .outer x => .outer (renameEndpoint f x)
          | .socket m => .socket (f m) := by
      intro e
      cases e with
      | pin k => rfl
      | port n k =>
        simp only [renameEndpoint, eraseEnd, hMgrMem]
        split <;> rfl
    have hNodesPerm : ((eraseManagers g).renameNodes f).nodes.Perm (eraseManagers (g.renameNodes f)).nodes := by
      apply List.Perm.of_eq
      change (coreNodes g).map (fun (n, a) => (f n, a)) = coreNodes (g.renameNodes f)
      unfold coreNodes Net.renameNodes
      dsimp only
      induction g.nodes with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨id, c⟩
        cases c <;> simp [ih]
    apply graphOf_eq_of_names nm wfEG wfEH hNodesPerm
    intro u v
    rw [eraseManagers_hasWire_iff wfG, eraseManagers_hasWire_iff wfH]
    have hEpInj : Function.Injective (renameEndpoint f) := fun x y hxy => by
      cases x <;> cases y <;> simp_all [renameEndpoint]
      exact hfInj hxy.1
    let hMapJoint (j : Joint) : Joint :=
      match j with
      | .outer x => .outer (renameEndpoint f x)
      | .socket m => .socket (f m)
    let hUndoJoint (j : Joint) : Joint :=
      match j with
      | .outer x => .outer (renameEndpoint inv x)
      | .socket m => .socket (inv m)
    have hUndoLeft (j : Joint) : hUndoJoint (hMapJoint j) = j := by
      cases j with
      | outer x => cases x <;> simp [hUndoJoint, hMapJoint, renameEndpoint, hl]
      | socket m => simp [hUndoJoint, hMapJoint, hl]
    constructor
    · rintro ⟨hne, hwalk⟩
      refine ⟨fun eq => hne (hEpInj eq), ?_⟩
      simpa [hMapJoint] using hwalk.map hMapJoint (fun a b hab => by
        obtain ⟨⟨x, y⟩, hxy, heq⟩ := List.mem_map.mp hab
        cases heq
        apply Walk.edge
        apply List.mem_map.mpr
        refine ⟨(renameEndpoint f x, renameEndpoint f y),
          List.mem_map.mpr ⟨(x, y), hxy, rfl⟩, ?_⟩
        simp only [hEraseEndRename, hMapJoint])
    · rintro ⟨hne, hwalk⟩
      refine ⟨fun eq => hne (congrArg _ eq), ?_⟩
      have hm := hwalk.map hUndoJoint (ys := eraseLinks g) (fun a b hab => by
        obtain ⟨⟨x', y'⟩, hxy', heq⟩ := List.mem_map.mp hab
        obtain ⟨⟨x, y⟩, hxy, hxyEq⟩ := List.mem_map.mp hxy'
        cases hxyEq; cases heq
        apply Walk.edge
        rw [hEraseEndRename x, hEraseEndRename y]
        change (hUndoJoint (hMapJoint (eraseEnd g x)), hUndoJoint (hMapJoint (eraseEnd g y))) ∈ eraseLinks g
        rw [hUndoLeft, hUndoLeft]
        exact List.mem_map.mpr ⟨(x, y), hxy, rfl⟩)
      have hU : hUndoJoint (.outer (renameEndpoint f u)) = .outer u := by
        cases u <;> simp [hUndoJoint, renameEndpoint, hl]
      have hV : hUndoJoint (.outer (renameEndpoint f v)) = .outer v := by
        cases v <;> simp [hUndoJoint, renameEndpoint, hl]
      rwa [hU, hV] at hm
  | order ns ws =>
    have hMgrPerm : (managerIds g).Perm (managerIds h) := ns.filterMap _
    have hEndEq : ∀ e, eraseEnd g e = eraseEnd h e := by
      intro e
      cases e with
      | pin _ => rfl
      | port n k => simp [eraseEnd, hMgrPerm.mem_iff]
    have hLinksPerm : (eraseLinks g).Perm (eraseLinks h) := by
      unfold eraseLinks
      have hCong : (fun (w : Wire) => (eraseEnd g w.1, eraseEnd g w.2)) =
          (fun (w : Wire) => (eraseEnd h w.1, eraseEnd h w.2)) := by
        funext ⟨u, v⟩; simp [hEndEq]
      simpa only [hCong] using ws.map (fun (w : Wire) => (eraseEnd h w.1, eraseEnd h w.2))
    apply graphOf_eq_of_wires (ends_unique wfEG) (ends_unique wfEH) (ns.filterMap _)
    intro u v
    rw [eraseManagers_hasWire_iff wfG, eraseManagers_hasWire_iff wfH]
    exact and_congr_right fun _ =>
      ⟨fun hw => hw.map id (fun _ _ m => .edge (hLinksPerm.mem_iff.mp m)),
       fun hw => hw.map id (fun _ _ m => .edge (hLinksPerm.mem_iff.mpr m))⟩
  | flip x y rest hw =>
    have hEndEq : ∀ e, eraseEnd g e = eraseEnd ⟨g.nodes, (y, x) :: rest⟩ e := fun _ => rfl
    apply graphOf_eq_of_wires (ends_unique wfEG) (ends_unique wfEH) .rfl
    intro u v
    rw [eraseManagers_hasWire_iff wfG, eraseManagers_hasWire_iff wfH]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hwalk
      exact hwalk.map id (fun a b hab => by
        obtain ⟨⟨p, q⟩, hpq, heq⟩ := List.mem_map.mp hab
        cases heq
        rw [hw] at hpq
        rcases List.mem_cons.mp hpq with h1 | htl
        · cases h1
          exact (Walk.edge (List.mem_map.mpr ⟨(y, x), List.mem_cons_self, by simp [hEndEq]⟩)).symm
        · exact Walk.edge (List.mem_map.mpr ⟨(p, q), List.mem_cons_of_mem _ htl, by simp [hEndEq]⟩))
    · intro hwalk
      exact hwalk.map id (fun a b hab => by
        obtain ⟨⟨p, q⟩, hpq, heq⟩ := List.mem_map.mp hab
        cases heq
        rcases List.mem_cons.mp hpq with h1 | htl
        · cases h1
          exact (Walk.edge (List.mem_map.mpr ⟨(x, y), hw ▸ List.mem_cons_self, by simp [hEndEq]⟩)).symm
        · exact Walk.edge (List.mem_map.mpr ⟨(p, q), hw ▸ List.mem_cons_of_mem _ htl, by simp [hEndEq]⟩))

/-- `eraseManagers` recovers the exact `base` net (up to `graphOf`) on any `EdgeDecoration base raw`. -/
theorem eraseManagers_edgeDecoration {base : Net Tag} {raw : Net (Cell R M)}
    (d : EdgeDecoration base raw) (wfBase : base.WellFormed nativeSignature [.neg]) :
    raw.WellFormed (cellSignature R M) [.neg] ∧ graphOf (eraseManagers raw) = graphOf base := by
  induction d with
  | core label =>
    let rawC : Net (Cell R M) :=
      ⟨base.nodes.map (fun (i, a) => (i, Cell.core a (label i a))), base.wires⟩
    have hWf : rawC.WellFormed (cellSignature R M) [.neg] := by
      have h1 := mapLabels_wellFormed_iff (cellSignature R M) (cellSignature Unit Unit) stripPayload
        (fun c => by cases c <;> rfl) (fun c => by cases c <;> rfl) [.neg] rawC
      have h2 := mapLabels_wellFormed_iff nativeSignature (cellSignature Unit Unit)
        (fun a => Cell.core a ()) (fun _ => rfl) (fun _ => rfl) [.neg] base
      have hEq : rawC.mapLabels stripPayload = base.mapLabels (fun a => Cell.core a ()) := by
        unfold rawC Net.mapLabels; simp only [List.map_map]; rfl
      exact h1.mp (hEq ▸ h2.mpr wfBase)
    have hCore : coreNodes rawC = base.nodes := by
      unfold coreNodes rawC; dsimp only
      induction base.nodes with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨i, a⟩; simp [ih]
    have hMgr : managerIds rawC = [] := by
      unfold managerIds rawC; dsimp only
      induction base.nodes with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨i, a⟩; simp [ih]
    have hWires : (eraseManagers rawC).wires = base.wires := by
      unfold eraseManagers
      rw [hMgr]
      dsimp only [List.foldl]
      unfold eraseLinks
      induction base.wires with
      | nil => rfl
      | cons w tl ih =>
        rcases w with ⟨u, v⟩
        have hu : eraseEnd rawC u = .outer u := by cases u <;> simp [eraseEnd, hMgr]
        have hv : eraseEnd rawC v = .outer v := by cases v <;> simp [eraseEnd, hMgr]
        simp only [List.map_cons, List.filterMap_cons, hu, hv, leave, ih]
    refine ⟨hWf, congrArg graphOf ?_⟩
    cases base
    simp only [eraseManagers] at hWires ⊢
    exact Net.mk.injEq .. |>.mpr ⟨hCore, hWires⟩
  | @insert g old x y pre post cut i fresh s m rev typed ih =>
    obtain ⟨wfG, hEqG⟩ := ih
    let g' := subdivide g x y pre post i s m rev
    have wfEG := eraseManagers_wellFormed wfG
    have wfEG' := eraseManagers_wellFormed typed
    have hCoreEq : coreNodes g' = coreNodes g := rfl
    have hMgrEq : managerIds g' = i :: managerIds g := rfl
    have hNotInG : i ∉ managerIds g := fun hm => by
      obtain ⟨s', m', hmem⟩ := mem_managerIds_iff.mp hm
      exact fresh _ hmem
    have hEndOfOther : ∀ e, (∀ k, e ≠ .port i k) → eraseEnd g' e = eraseEnd g e := by
      intro e hne
      cases e with
      | pin _ => rfl
      | port n k =>
        have hni : n ≠ i := fun eq => hne k (eq ▸ rfl)
        simp [eraseEnd, hMgrEq, hni]
    have hEndI : ∀ k, eraseEnd g' (.port i k) = .socket i := fun k => by
      simp [eraseEnd, hMgrEq]
    have hXYNotI : ∀ e ∈ ends g.wires, ∀ k, e ≠ .port i k := by
      intro e he k eq
      subst eq
      have hMem := (ContractInventory.declared_ends wfG).mem_iff.mp he
      rw [ContractInventory.keys] at hMem
      rcases List.mem_append.mp hMem with hp | hnd
      · obtain ⟨_, _, hc⟩ := List.mem_map.mp hp; cases hc
      · obtain ⟨⟨id, c⟩, hid, hsl⟩ := List.mem_flatMap.mp hnd
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hsl
        cases hc
        exact fresh c hid
    have hWalkEq : ∀ u v, u ≠ v →
        (Walk (eraseLinks g') (.outer u) (.outer v) ↔ Walk (eraseLinks g) (.outer u) (.outer v)) := by
      intro u v _
      constructor
      · intro hw
        let f : Joint → Joint := fun j => if j = .socket i then eraseEnd g x else j
        have hxIn : x ∈ ends g.wires := by
          rw [cut]; simp [ends]
        have hyIn : y ∈ ends g.wires := by
          rw [cut]; simp [ends]
        have hxyWalk : Walk (eraseLinks g) (eraseEnd g x) (eraseEnd g y) :=
          .edge (List.mem_map.mpr ⟨(x, y), by rw [cut]; simp, rfl⟩)
        have hMap := hw.map f (ys := eraseLinks g) (fun a b hab => by
          obtain ⟨⟨p, q⟩, hpq, heq⟩ := List.mem_map.mp hab
          cases heq
          unfold g' subdivide at hpq
          dsimp only at hpq
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpq
          rcases hpq with (hpre | (h1 | h2)) | hpost
          · have hpIn : p ∈ ends g.wires := by
              rw [cut]; exact List.mem_flatMap.mpr ⟨(p, q), List.mem_append_left _ hpre, by simp⟩
            have hqIn : q ∈ ends g.wires := by
              rw [cut]; exact List.mem_flatMap.mpr ⟨(p, q), List.mem_append_left _ hpre, by simp⟩
            have hpEq := hEndOfOther p (hXYNotI p hpIn)
            have hqEq := hEndOfOther q (hXYNotI q hqIn)
            have hpNe : eraseEnd g p ≠ .socket i := by
              cases p with
              | pin _ => simp [eraseEnd]
              | port n k =>
                by_cases hm : n ∈ managerIds g
                · simp [eraseEnd, hm]; intro eq; exact hNotInG (eq ▸ hm)
                · simp [eraseEnd, hm]
            have hqNe : eraseEnd g q ≠ .socket i := by
              cases q with
              | pin _ => simp [eraseEnd]
              | port n k =>
                by_cases hm : n ∈ managerIds g
                · simp [eraseEnd, hm]; intro eq; exact hNotInG (eq ▸ hm)
                · simp [eraseEnd, hm]
            simp only [f, hpEq, hqEq, hpNe, hqNe, ↓reduceIte]
            exact .edge (List.mem_map.mpr ⟨(p, q), by rw [cut]; exact List.mem_append_left _ hpre, rfl⟩)
          · cases h1
            have hxEq := hEndOfOther x (hXYNotI x hxIn)
            have hxNe : eraseEnd g x ≠ .socket i := by
              cases x with
              | pin _ => simp [eraseEnd]
              | port n k =>
                by_cases hm : n ∈ managerIds g
                · simp [eraseEnd, hm]; intro eq; exact hNotInG (eq ▸ hm)
                · simp [eraseEnd, hm]
            simp only [f, hxEq, hEndI, hxNe, ↓reduceIte]
            exact .refl _
          · cases h2
            have hyEq := hEndOfOther y (hXYNotI y hyIn)
            have hyNe : eraseEnd g y ≠ .socket i := by
              cases y with
              | pin _ => simp [eraseEnd]
              | port n k =>
                by_cases hm : n ∈ managerIds g
                · simp [eraseEnd, hm]; intro eq; exact hNotInG (eq ▸ hm)
                · simp [eraseEnd, hm]
            simp only [f, hyEq, hEndI, hyNe, ↓reduceIte]
            exact hxyWalk
          · have hpIn : p ∈ ends g.wires := by
              rw [cut]; exact List.mem_flatMap.mpr ⟨(p, q), List.mem_append_right _ (List.mem_cons_of_mem _ hpost), by simp⟩
            have hqIn : q ∈ ends g.wires := by
              rw [cut]; exact List.mem_flatMap.mpr ⟨(p, q), List.mem_append_right _ (List.mem_cons_of_mem _ hpost), by simp⟩
            have hpEq := hEndOfOther p (hXYNotI p hpIn)
            have hqEq := hEndOfOther q (hXYNotI q hqIn)
            have hpNe : eraseEnd g p ≠ .socket i := by
              cases p with
              | pin _ => simp [eraseEnd]
              | port n k =>
                by_cases hm : n ∈ managerIds g
                · simp [eraseEnd, hm]; intro eq; exact hNotInG (eq ▸ hm)
                · simp [eraseEnd, hm]
            have hqNe : eraseEnd g q ≠ .socket i := by
              cases q with
              | pin _ => simp [eraseEnd]
              | port n k =>
                by_cases hm : n ∈ managerIds g
                · simp [eraseEnd, hm]; intro eq; exact hNotInG (eq ▸ hm)
                · simp [eraseEnd, hm]
            simp only [f, hpEq, hqEq, hpNe, hqNe, ↓reduceIte]
            exact .edge (List.mem_map.mpr ⟨(p, q), by rw [cut]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost), rfl⟩))
        simpa [f] using hMap
      · intro hw
        exact hw.map id (fun a b hab => by
          obtain ⟨⟨p, q⟩, hpq, heq⟩ := List.mem_map.mp hab
          cases heq
          have hpIn : p ∈ ends g.wires := List.mem_flatMap.mpr ⟨(p, q), hpq, by simp⟩
          have hqIn : q ∈ ends g.wires := List.mem_flatMap.mpr ⟨(p, q), hpq, by simp⟩
          rw [← hEndOfOther p (hXYNotI p hpIn), ← hEndOfOther q (hXYNotI q hqIn)]
          rw [cut] at hpq
          simp only [List.mem_append, List.mem_cons] at hpq
          rcases hpq with hpre | (heqxy | hpost)
          · exact .edge (List.mem_map.mpr ⟨(p, q), by
              change (p, q) ∈ pre ++ _ ++ post; simp [hpre], rfl⟩)
          · cases heqxy
            have e1 : Walk (eraseLinks g') (eraseEnd g' x) (.socket i) := by
              rw [← hEndI (if rev then (1, 0) else (0, 1)).1]
              exact .edge (List.mem_map.mpr ⟨(x, .port i (if rev then (1, 0) else (0, 1)).1), by
                unfold g' subdivide; simp, rfl⟩)
            have e2 : Walk (eraseLinks g') (.socket i) (eraseEnd g' y) := by
              rw [← hEndI (if rev then (1, 0) else (0, 1)).2]
              exact .edge (List.mem_map.mpr ⟨(.port i (if rev then (1, 0) else (0, 1)).2, y), by
                unfold g' subdivide; simp, rfl⟩)
            exact e1.trans e2
          · exact .edge (List.mem_map.mpr ⟨(p, q), by
              unfold g' subdivide; simp [hpost], rfl⟩))
    have hGraphEq : graphOf (eraseManagers g') = graphOf (eraseManagers g) := by
      apply graphOf_eq_of_wires (ends_unique wfEG') (ends_unique wfEG) (by rw [eraseManagers, eraseManagers, hCoreEq])
      intro u v
      rw [eraseManagers_hasWire_iff typed, eraseManagers_hasWire_iff wfG]
      exact and_congr_right (hWalkEq u v)
    exact ⟨typed, hGraphEq.trans hEqG⟩

end GenericErasure

/-! ### 4.2 Master Contraction-Erasure Walk Characterization -/

section ContractionErasure

variable {R M : Type}

/-- Map a contraction `Joint` into the combined joint space where contraction sockets
    occupy `0 .. arity - 1` and manager nodes of `g'` occupy `arity + m`. -/
def shiftEraseJoint (g' : Net (Cell R M)) (arity : Nat) : Joint → Joint
  | .socket k => .socket k
  | .outer (.pin p) => .outer (.pin p)
  | .outer (.port n s) => if n ∈ managerIds g' then .socket (arity + n) else .outer (.port n s)

/-- Combined link list obtained from `staged` by collapsing all manager nodes of `g'` into
    disjoint sockets `arity + m`. -/
def combinedLinks (g rhs : Net (Cell R M)) (i j : Nat) (a b : Cell R M) : List Link :=
  let g' := contract (cellSignature R M) g i j a b rhs
  let arity := ((cellSignature R M).aux a).length + ((cellSignature R M).aux b).length
  (staged (cellSignature R M) g i j a rhs).map fun (u, v) =>
    (shiftEraseJoint g' arity u, shiftEraseJoint g' arity v)

private theorem shiftEraseJoint_eq_socket_lt {g' : Net (Cell R M)} {arity k : Nat}
    (hk : k < arity) (x : Joint) :
    shiftEraseJoint g' arity x = .socket k ↔ x = .socket k := by
  cases x with
  | socket m => simp [shiftEraseJoint]
  | outer e =>
    cases e with
    | pin _ => simp [shiftEraseJoint]
    | port n s =>
      by_cases hm : n ∈ managerIds g'
      · simp only [shiftEraseJoint, hm, ↓reduceIte, Joint.socket.injEq]
        constructor <;> intro h <;> first | omega | cases h
      · simp [shiftEraseJoint, hm]

private theorem suppress_map_shift {g' : Net (Cell R M)} {arity k : Nat} (hk : k < arity)
    (ws : List Link) :
    suppress k (ws.map fun (u, v) => (shiftEraseJoint g' arity u, shiftEraseJoint g' arity v)) =
      (suppress k ws).map fun (u, v) => (shiftEraseJoint g' arity u, shiftEraseJoint g' arity v) := by
  let f := shiftEraseJoint g' arity
  have hBeq : ∀ x, (f x == .socket k) = (x == .socket k) := fun x => by
    by_cases hx : x = .socket k
    · subst hx; simp [f, shiftEraseJoint]
    · have hne : f x ≠ .socket k := fun h => hx ((shiftEraseJoint_eq_socket_lt hk x).mp h)
      simp [beq_false_of_ne hx, beq_false_of_ne hne]
  have hBne : ∀ x, (f x != .socket k) = (x != .socket k) := fun x => by
    simp only [bne, hBeq]
  have hMiss : ∀ ls : List Link, (ls.map fun (u, v) => (f u, f v)).filter (misses (.socket k)) =
      (ls.filter (misses (.socket k))).map fun (u, v) => (f u, f v) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons w tl ih =>
      rcases w with ⟨u, v⟩
      simp only [List.map_cons, List.filter_cons, misses, hBne]
      split <;> simp [ih]
  have hRem : ∀ ls : List Link, (ls.map fun (u, v) => (f u, f v)).filterMap (remote (.socket k)) =
      (ls.filterMap (remote (.socket k))).map f := by
    intro ls
    induction ls with
    | nil => rfl
    | cons w tl ih =>
      rcases w with ⟨u, v⟩
      simp only [List.map_cons, List.filterMap_cons, remote, hBeq]
      by_cases hu : (u == .socket k) = true
      · simp [hu, ih]
      · by_cases hv : (v == .socket k) = true
        · simp [hu, hv, ih]
        · simp [hu, hv, ih]
  dsimp only [suppress]
  change (match (ws.map fun (u, v) => (f u, f v)).filterMap (remote (.socket k)) with
    | [u, v] => (u, v) :: (ws.map fun (u, v) => (f u, f v)).filter (misses (.socket k))
    | _ => (ws.map fun (u, v) => (f u, f v)).filter (misses (.socket k))) =
    (match ws.filterMap (remote (.socket k)) with
    | [u, v] => (u, v) :: ws.filter (misses (.socket k))
    | _ => ws.filter (misses (.socket k))).map fun (u, v) => (f u, f v)
  rw [hMiss ws, hRem ws]
  generalize ws.filterMap (remote (.socket k)) = rs
  cases rs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b more =>
      cases more <;> rfl

private theorem foldl_suppress_map_shift {g' : Net (Cell R M)} {arity : Nat}
    (ks : List Nat) (hks : ∀ k ∈ ks, k < arity) (ws : List Link) :
    ks.foldl (fun zs k => suppress k zs)
        (ws.map fun (u, v) => (shiftEraseJoint g' arity u, shiftEraseJoint g' arity v)) =
      (ks.foldl (fun zs k => suppress k zs) ws).map
        fun (u, v) => (shiftEraseJoint g' arity u, shiftEraseJoint g' arity v) := by
  induction ks generalizing ws with
  | nil => rfl
  | cons k tl ih =>
    simp only [List.foldl_cons]
    rw [suppress_map_shift (hks k List.mem_cons_self)]
    exact ih (fun j hj => hks j (List.mem_cons_of_mem _ hj)) _

private theorem shift_erase_eq_outer (g' : Net (Cell R M)) (arity : Nat) (e : Endpoint) :
    shiftEraseJoint g' arity (.outer e) =
      match eraseEnd g' e with
      | .outer x => .outer x
      | .socket m => .socket (arity + m) := by
  cases e with
  | pin _ => rfl
  | port n s =>
    by_cases hm : n ∈ managerIds g' <;> simp [shiftEraseJoint, eraseEnd, hm]

private theorem deg_map_shift_lt {g' : Net (Cell R M)} {arity k : Nat} (hk : k < arity)
    (ws : List Link) :
    deg (.socket k) (ws.map fun (u, v) => (shiftEraseJoint g' arity u, shiftEraseJoint g' arity v)) =
      deg (.socket k) ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    rcases w with ⟨u, v⟩
    have h1 : (shiftEraseJoint g' arity u = .socket k) ↔ (u = .socket k) :=
      shiftEraseJoint_eq_socket_lt hk u
    have h2 : (shiftEraseJoint g' arity v = .socket k) ↔ (v = .socket k) :=
      shiftEraseJoint_eq_socket_lt hk v
    simp only [List.map_cons, deg, h1, h2, ih]

/-- **Master Contraction-Erasure Walk Characterization (`eraseManagers_contract_hasWire_iff`)**:
    For ANY well-formed `g`, ANY active pair `(i, j, a, b)`, and ANY valid `rhs`,
    a wire `(u, v)` exists in `eraseManagers (contract _ g i j a b rhs)` IF AND ONLY IF
    `u ≠ v` and there is a walk from `.outer u` to `.outer v` in `combinedLinks g rhs i j a b`! -/
theorem eraseManagers_contract_hasWire_iff {g rhs : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary)
    {i j : Nat} {a b : Cell R M}
    (active : ActiveAt (cellSignature R M) g i j a b)
    (typed : ValidRHS (cellSignature R M) a b rhs) (u v : Endpoint) :
    (eraseManagers (contract (cellSignature R M) g i j a b rhs)).HasWire u v ↔
      u ≠ v ∧ Walk (combinedLinks g rhs i j a b) (.outer u) (.outer v) := by
  let sig := cellSignature R M
  let g' := contract sig g i j a b rhs
  let arity := (sig.aux a).length + (sig.aux b).length
  let ws := staged sig g i j a rhs
  have wf' : g'.WellFormed sig boundary := contract_wellFormed wf active typed
  rw [eraseManagers_hasWire_iff wf']
  refine and_congr_right fun _ => ?_
  let shiftJ : Joint → Joint := fun x =>
    match x with
    | .outer e => .outer e
    | .socket m => .socket (arity + m)
  let unshiftJ : Joint → Joint := fun x =>
    match x with
    | .outer e => .outer e
    | .socket m => .socket (m - arity)
  have hUnshift (x : Joint) : unshiftJ (shiftJ x) = x := by
    cases x with
    | outer e => rfl
    | socket m => simp [unshiftJ, shiftJ]
  have hDegStaged (k : Nat) (hk : k ∈ List.range arity) : deg (.socket k) ws = 2 := by
    have hlt : k < arity := List.mem_range.mp hk
    have hadd : ∀ (x : Joint) (xs ys : List Link), deg x (xs ++ ys) = deg x xs + deg x ys := fun x xs ys => by
      simp [ContractInventory.joint_count, ContractInventory.jointEnds, List.flatMap_append]
    have hF := ContractInventory.frame_socket wf active k
    have hP := ContractInventory.patch_socket typed g.nextId k
    change deg (.socket k) (ContractInventory.frame g i j (sig.aux a).length ++ ContractInventory.patch g.nextId rhs) = 2
    rw [hadd, hF, hP]
    simp only [arity, sig] at hlt
    simp [hlt]
  have hDegComb (k : Nat) (hk : k ∈ List.range arity) :
      deg (.socket k) (combinedLinks g rhs i j a b) = 2 := by
    unfold combinedLinks
    rw [deg_map_shift_lt (List.mem_range.mp hk)]
    exact hDegStaged k hk
  let gluedStaged := (List.range arity).foldl (fun zs k => suppress k zs) ws
  have hNoSocketInGlued (k : Nat) : deg (.socket k) gluedStaged = 0 := by
    have hD := degree_glue (ws := ws) (List.range arity) List.nodup_range hDegStaged (.socket k)
    rw [hD]
    by_cases hk : k < arity
    · have hm : Joint.socket k ∈ (List.range arity).map Joint.socket :=
        List.mem_map_of_mem (List.mem_range.mpr hk)
      simp [hm]
    · have hm : Joint.socket k ∉ (List.range arity).map Joint.socket := by
        simp [List.mem_range, hk]
      simp only [hm, ↓reduceIte]
      have hadd : ∀ (x : Joint) (xs ys : List Link), deg x (xs ++ ys) = deg x xs + deg x ys := fun x xs ys => by
        simp [ContractInventory.joint_count, ContractInventory.jointEnds, List.flatMap_append]
      have hF := ContractInventory.frame_socket wf active k
      have hP := ContractInventory.patch_socket typed g.nextId k
      change deg (.socket k) (ContractInventory.frame g i j (sig.aux a).length ++ ContractInventory.patch g.nextId rhs) = 0
      rw [hadd, hF, hP]
      simp only [arity, sig] at hk
      simp [hk]
  have hGluedOuter : gluedStaged = (gluedStaged.filterMap leave).map fun (x, y) => (.outer x, .outer y) := by
    have hGen : ∀ (ls : List Link), (∀ k, deg (.socket k) ls = 0) →
        ls = (ls.filterMap leave).map fun (x, y) => (.outer x, .outer y) := by
      intro ls h0
      induction ls with
      | nil => rfl
      | cons w tl ih =>
        rcases w with ⟨x, y⟩
        have htl : ∀ k, deg (.socket k) tl = 0 := fun k => by
          have hk := h0 k; simp only [deg] at hk; omega
        cases x with
        | socket k => have hk := h0 k; simp [deg] at hk
        | outer ex =>
          cases y with
          | socket k => have hk := h0 k; simp [deg] at hk
          | outer ey =>
            simp only [List.filterMap_cons, leave, List.map_cons]
            exact congrArg _ (ih htl)
    exact hGen gluedStaged hNoSocketInGlued
  have hGluedComb :
      (List.range arity).foldl (fun zs k => suppress k zs) (combinedLinks g rhs i j a b) =
        (eraseLinks g').map fun (x, y) => (shiftJ x, shiftJ y) := by
    unfold combinedLinks
    rw [foldl_suppress_map_shift (List.range arity) (fun _ hk => List.mem_range.mp hk)]
    change gluedStaged.map (fun (x, y) => (shiftEraseJoint g' arity x, shiftEraseJoint g' arity y)) = _
    rw [hGluedOuter, List.map_map]
    unfold eraseLinks
    rw [List.map_map]
    change (g'.wires.map _) = (g'.wires.map _)
    congr 1
    funext ⟨x, y⟩
    simp only [Function.comp_def, shift_erase_eq_outer, shiftJ]
  have hGlue := glue_iff (ws := combinedLinks g rhs i j a b) (List.range arity) List.nodup_range
    hDegComb (x := .outer u) (y := .outer v) (by simp) (by simp)
  rw [hGluedComb] at hGlue
  rw [← hGlue]
  constructor
  · intro hw
    simpa [shiftJ] using hw.map shiftJ (fun x y hxy => .edge (List.mem_map.mpr ⟨(x, y), hxy, rfl⟩))
  · intro hw
    have hm := hw.map unshiftJ (ys := eraseLinks g') (fun x y hxy => by
      obtain ⟨⟨a', b'⟩, hab', heq⟩ := List.mem_map.mp hxy
      cases heq
      rw [hUnshift, hUnshift]
      exact .edge hab')
    simpa [unshiftJ] using hm

end ContractionErasure

/-! ### 4.3 Unconditional Manager-Erasure Transport for ALL 6 Silent Rules (`S1–S6`)
        and ALL 25 Commit Rules (`C1–C26`) on Arbitrary Well-Formed Nets! -/

section CandW2ManagerErasure

/-- Swap involution on node IDs (`swapId a b a = b`, `swapId a b b = a`). -/
def swapId (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

theorem swapId_invol (a b x : Nat) : swapId a b (swapId a b x) = x := by
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [swapId]

/-- Cyclic block-shift bijection fixing `[0, b₁)` and shifting `[b₁, b₁ + M)` onto `[b₂, b₂ + M)`
    for any `b₁ ≤ b₂` (even when `[b₁, b₁ + M)` and `[b₂, b₂ + M)` overlap!). -/
def blockShift (b₁ b₂ M x : Nat) : Nat :=
  if x < b₁ then x
  else if x < b₁ + M then x + (b₂ - b₁)
  else if x < b₂ + M then x - M
  else x

def blockUnshift (b₁ b₂ M x : Nat) : Nat :=
  if x < b₁ then x
  else if x < b₂ then x + M
  else if x < b₂ + M then x - (b₂ - b₁)
  else x

theorem blockUnshift_shift {b₁ b₂ M : Nat} (hle : b₁ ≤ b₂) (x : Nat) :
    blockUnshift b₁ b₂ M (blockShift b₁ b₂ M x) = x := by
  unfold blockShift blockUnshift
  by_cases h1 : x < b₁
  · simp [h1]
  · by_cases h2 : x < b₁ + M
    · have ha : ¬ x + (b₂ - b₁) < b₁ := by omega
      have hb : ¬ x + (b₂ - b₁) < b₂ := by omega
      have hc : x + (b₂ - b₁) < b₂ + M := by omega
      simp only [h1, h2, ↓reduceIte, ha, hb, hc]; omega
    · by_cases h3 : x < b₂ + M
      · have ha : ¬ x - M < b₁ := by omega
        have hb : x - M < b₂ := by omega
        simp only [h1, h2, h3, ↓reduceIte, ha, hb]; omega
      · have ha : ¬ x < b₂ := by omega
        simp only [h1, h2, h3, ↓reduceIte, ha]

theorem blockShift_unshift {b₁ b₂ M : Nat} (hle : b₁ ≤ b₂) (x : Nat) :
    blockShift b₁ b₂ M (blockUnshift b₁ b₂ M x) = x := by
  unfold blockShift blockUnshift
  by_cases h1 : x < b₁
  · simp [h1]
  · by_cases h2 : x < b₂
    · have ha : ¬ x + M < b₁ := by omega
      have hb : ¬ x + M < b₁ + M := by omega
      have hc : x + M < b₂ + M := by omega
      simp only [h1, h2, ↓reduceIte, ha, hb, hc]; omega
    · by_cases h3 : x < b₂ + M
      · have ha : ¬ x - (b₂ - b₁) < b₁ := by omega
        have hb : x - (b₂ - b₁) < b₁ + M := by omega
        simp only [h1, h2, h3, ↓reduceIte, ha, hb]; omega
      · have ha : ¬ x < b₁ + M := by omega
        simp only [h1, h2, h3, ↓reduceIte, ha]

theorem blockShift_lt {b₁ b₂ M x : Nat} (hx : x < b₁) : blockShift b₁ b₂ M x = x := by
  simp [blockShift, hx]

theorem blockShift_add {b₁ b₂ M k : Nat} (hle : b₁ ≤ b₂) (hk : k < M) :
    blockShift b₁ b₂ M (b₁ + k) = b₂ + k := by
  unfold blockShift
  have h1 : ¬ b₁ + k < b₁ := by omega
  have h2 : b₁ + k < b₁ + M := by omega
  simp only [h1, h2, ↓reduceIte]; omega

theorem blockUnshift_lt {b₁ b₂ M x : Nat} (hx : x < b₁) : blockUnshift b₁ b₂ M x = x := by
  simp [blockUnshift, hx]

theorem blockUnshift_add {b₁ b₂ M k : Nat} (hle : b₁ ≤ b₂) (hk : k < M) :
    blockUnshift b₁ b₂ M (b₂ + k) = b₁ + k := by
  unfold blockUnshift
  have h1 : ¬ b₂ + k < b₁ := by omega
  have h2 : ¬ b₂ + k < b₂ := by omega
  have h3 : b₂ + k < b₂ + M := by omega
  simp only [h1, h2, h3, ↓reduceIte]; omega

theorem mem_managerIds_contract {R M : Type} {g rhs : Net (Cell R M)}
    {i j : Nat} {a b : Cell R M} {n : Nat} :
    n ∈ managerIds (contract (cellSignature R M) g i j a b rhs) ↔
      (n ≠ i ∧ n ≠ j ∧ n ∈ managerIds g) ∨
      (∃ k, n = g.nextId + k ∧ k ∈ managerIds rhs) := by
  rw [mem_managerIds_iff]
  unfold contract
  dsimp only
  constructor
  · rintro ⟨s, m, hmem⟩
    rcases List.mem_append.mp hmem with hres | hborn
    · obtain ⟨hInG, hOut⟩ := List.mem_filter.mp hres
      change (n != i && n != j) = true at hOut
      have hne : n ≠ i ∧ n ≠ j := by
        simpa [Bool.and_eq_true, bne_iff_ne] using hOut
      exact .inl ⟨hne.1, hne.2, mem_managerIds_iff.mpr ⟨s, m, hInG⟩⟩
    · obtain ⟨⟨k, c⟩, hk, heq⟩ := List.mem_map.mp hborn
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact .inr ⟨k, rfl, mem_managerIds_iff.mpr ⟨s, m, hk⟩⟩
  · rintro (⟨hni, hnj, hm⟩ | ⟨k, rfl, hm⟩)
    · obtain ⟨s, m, hInG⟩ := mem_managerIds_iff.mp hm
      refine ⟨s, m, List.mem_append_left _ (List.mem_filter.mpr ⟨hInG, ?_⟩)⟩
      change (n != i && n != j) = true
      simp [hni, hnj]
    · obtain ⟨s, m, hInR⟩ := mem_managerIds_iff.mp hm
      exact ⟨s, m, List.mem_append_right _ (List.mem_map.mpr ⟨(k, .manager s m), hInR, rfl⟩)⟩

theorem mem_managerIds_lt_nextId {R M : Type} {g : Net (Cell R M)} {n : Nat}
    (h : n ∈ managerIds g) : n < g.nextId := by
  obtain ⟨s, m, hmem⟩ := mem_managerIds_iff.mp h
  exact g.lt_nextId_of_mem hmem

theorem coreNodes_contract {R M : Type} (g rhs : Net (Cell R M)) (i j : Nat) (a b : Cell R M) :
    coreNodes (contract (cellSignature R M) g i j a b rhs) =
      (coreNodes g).filter (fun p => p.1 != i && p.1 != j) ++
      (coreNodes rhs).map (fun (k, t) => (g.nextId + k, t)) := by
  unfold coreNodes contract
  dsimp only
  rw [List.filterMap_append]
  congr 1
  · change (g.nodes.filter (fun p => p.1 != i && p.1 != j)).filterMap _ = _
    induction g.nodes with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨n, c⟩
      cases c with
      | core t r =>
        simp only [List.filter_cons, List.filterMap_cons]
        by_cases h : (n != i && n != j) = true
        · simp [h, ih]
        · have hf : (n != i && n != j) = false := by cases h' : (n != i && n != j) <;> simp_all
          simp [hf, ih]
      | manager s m =>
        simp only [List.filter_cons]
        split <;> simp [ih]
  · induction rhs.nodes with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k, c⟩
      cases c <;> simp [ih]

private theorem core_filter_unchanged {R M : Type} {g : Net (Cell R M)} {i j : Nat}
    (hi : ∀ t, (i, t) ∉ coreNodes g) (hj : ∀ t, (j, t) ∉ coreNodes g) :
    (coreNodes g).filter (fun p => p.1 != i && p.1 != j) = coreNodes g := by
  apply List.filter_eq_self.mpr
  rintro ⟨n, t⟩ hmem
  have hni : n ≠ i := fun eq => hi t (eq ▸ hmem)
  have hnj : n ≠ j := fun eq => hj t (eq ▸ hmem)
  simp [hni, hnj]

private theorem mem_frame_of_wire {R M : Type} {g : Net (Cell R M)} {i j width : Nat}
    {x y : Endpoint} {jx jy : Joint}
    (hw : (x, y) ∈ g.wires) (hx : oldEnd i j width x = some jx) (hy : oldEnd i j width y = some jy) :
    (jx, jy) ∈ ContractInventory.frame g i j width :=
  List.mem_filterMap.mpr ⟨(x, y), hw, by simp [both, hx, hy]⟩

private theorem shiftEraseJoint_old_not_ij {R M : Type} {g rhs : Net (Cell R M)}
    {i j : Nat} {a b : Cell R M} (arity : Nat)
    {e : Endpoint} (he : e.away i j) (hLt : ∀ n s, e = .port n s → n < g.nextId) :
    shiftEraseJoint (contract (cellSignature R M) g i j a b rhs) arity (.outer e) =
      match eraseEnd g e with
      | .outer x => .outer x
      | .socket m => .socket (arity + m) := by
  cases e with
  | pin p => rfl
  | port n s =>
    rcases he with ⟨hni, hnj⟩
    have hlt := hLt n s rfl
    have hiff : n ∈ managerIds (contract (cellSignature R M) g i j a b rhs) ↔ n ∈ managerIds g := by
      rw [mem_managerIds_contract]
      constructor
      · rintro (⟨_, _, hm⟩ | ⟨k, eq, _⟩)
        · exact hm
        · omega
      · intro hm; exact .inl ⟨hni, hnj, hm⟩
    by_cases hm : n ∈ managerIds g <;> simp [shiftEraseJoint, eraseEnd, hiff, hm]

theorem wire_end_lt_nextId {α : Type} {sig : Signature α} {g : Net α} {boundary : List Polarity}
    (wf : g.WellFormed sig boundary) {e : Endpoint}
    (he : e ∈ ends g.wires) {n s : Nat} (eq : e = .port n s) :
    n < g.nextId := by
  subst eq
  have hMem := (ContractInventory.declared_ends wf).mem_iff.mp he
  rw [ContractInventory.keys] at hMem
  rcases List.mem_append.mp hMem with hp | hnd
  · obtain ⟨_, _, hc⟩ := List.mem_map.mp hp; cases hc
  · obtain ⟨⟨id, c⟩, hid, hsl⟩ := List.mem_flatMap.mp hnd
    obtain ⟨_, _, hc⟩ := List.mem_map.mp hsl
    cases hc
    exact g.lt_nextId_of_mem hid

theorem wire_port_slot_le {R M : Type} {g : Net (Cell R M)} {boundary : List Polarity}
    (wf : g.WellFormed (cellSignature R M) boundary) {n s : Nat} {c : Cell R M}
    (hmem : (n, c) ∈ g.nodes) (he : Endpoint.port n s ∈ ends g.wires) :
    s ≤ ((cellSignature R M).aux c).length := by
  have hMem := (ContractInventory.declared_ends wf).mem_iff.mp he
  rw [ContractInventory.keys] at hMem
  rcases List.mem_append.mp hMem with hp | hnd
  · obtain ⟨_, _, hc⟩ := List.mem_map.mp hp; cases hc
  · obtain ⟨⟨id, c'⟩, hid, hsl⟩ := List.mem_flatMap.mp hnd
    obtain ⟨k, hk, hc⟩ := List.mem_map.mp hsl
    cases hc
    have hceq := nodup_fst_unique (ReachableNodeIds.of_wellFormed wf) hid hmem
    subst hceq
    have hlt := List.mem_range.mp hk
    dsimp only at hlt
    omega

theorem both_eq_some_iff {f : Endpoint → Option Joint} {x y : Endpoint} {jx jy : Joint} :
    both f (x, y) = some (jx, jy) ↔ f x = some jx ∧ f y = some jy := by
  unfold both
  cases f x <;> cases f y <;> simp [bind, Option.bind, pure]

theorem walk_combinedLinks_of_staged {R M : Type} {g rhs : Net (Cell R M)}
    {i j : Nat} {a b : Cell R M} {jx jy : Joint}
    (h : (jx, jy) ∈ staged (cellSignature R M) g i j a rhs) :
    let g' := contract (cellSignature R M) g i j a b rhs
    let arity := ((cellSignature R M).aux a).length + ((cellSignature R M).aux b).length
    Walk (combinedLinks g rhs i j a b)
      (shiftEraseJoint g' arity jx) (shiftEraseJoint g' arity jy) :=
  Walk.edge (List.mem_map.mpr ⟨(jx, jy), h, rfl⟩)

private theorem renameEndpoint_swap_inj (a b : Nat) :
    Function.Injective (renameEndpoint (swapId a b)) := by
  intro x y hxy
  cases x with
  | pin p => cases y <;> simp_all [renameEndpoint]
  | port n s =>
    cases y with
    | pin p => cases hxy
    | port m t =>
      simp only [renameEndpoint, Endpoint.port.injEq] at hxy
      rcases hxy with ⟨h1, rfl⟩
      have h2 := congrArg (swapId a b) h1
      simp only [swapId_invol] at h2
      rw [h2]

theorem unique_mate_of_wf {α : Type} {sig : Signature α} {g : Net α} {boundary : List Polarity}
    (wf : g.WellFormed sig boundary) {x y z : Endpoint}
    (h1 : g.HasWire x y) (h2 : g.HasWire x z) : y = z :=
  S8S10.unique_mate (ends_unique wf) h1 h2

/-- **UNCONDITIONAL SILENT MANAGER-ERASURE THEOREM (`candW2_silent_eraseManagers`)**:
    For **EVERY** well-formed `raw : Net CandW2Cell` (with ARBITRARY `afL`, `afR`, `afE`
    manager chains!) and **EVERY** silent BipolarAF rule `S1–S6` (`patch.commit = none`),
    erasing all managers before and after the contraction yields the **EXACT SAME** base graph! -/
theorem candW2_silent_eraseManagers {raw : Net CandW2Cell} {boundary : List Polarity}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) boundary)
    {i j : Nat} {a b : CandW2Cell} {patch : Patch CandW2Record CandW2Mgr}
    (active : ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j a b)
    (choice : candW2Rule a b = some patch) (hsilent : patch.commit = none) :
    graphOf (eraseManagers (contract (cellSignature CandW2Record CandW2Mgr) raw i j a b patch.rhs)) =
      graphOf (eraseManagers raw) := by
  let sig := cellSignature CandW2Record CandW2Mgr
  have typed : ValidRHS sig a b patch.rhs := candW2Rule_typed a b patch choice
  have wf' : (contract sig raw i j a b patch.rhs).WellFormed sig boundary :=
    contract_wellFormed wf active typed
  have wfE := eraseManagers_wellFormed wf
  have wfE' := eraseManagers_wellFormed wf'
  have ndRaw := ReachableNodeIds.of_wellFormed wf
  have hPrinWire : raw.HasWire (.port i 0) (.port j 0) := active.2.2.2.2.2
  -- Helper: any wire `(x, y) ∈ raw.wires` either IS the principal wire `{port i 0, port j 0}`
  -- or BOTH `x` and `y` map to `some` under `oldEnd`.
  have hOtherNonPrin : ∀ x y, (x, y) ∈ raw.wires →
      (x = .port i 0 ∧ y = .port j 0) ∨ (x = .port j 0 ∧ y = .port i 0) ∨
      (x ≠ .port i 0 ∧ x ≠ .port j 0 ∧ y ≠ .port i 0 ∧ y ≠ .port j 0) := by
    intro x y hxy
    by_cases hxi : x = .port i 0
    · subst hxi
      have hy := unique_mate_of_wf wf (.inl hxy) hPrinWire
      exact .inl ⟨rfl, hy⟩
    · by_cases hxj : x = .port j 0
      · subst hxj
        have hy := unique_mate_of_wf wf (.inl hxy) hPrinWire.symm
        exact .inr (.inl ⟨rfl, hy⟩)
      · by_cases hyi : y = .port i 0
        · subst hyi
          have hx := unique_mate_of_wf wf (.inr hxy) hPrinWire
          exact (hxj hx).elim
        · by_cases hyj : y = .port j 0
          · subst hyj
            have hx := unique_mate_of_wf wf (.inr hxy) hPrinWire.symm
            exact (hxi hx).elim
          · exact .inr (.inr ⟨hxi, hxj, hyi, hyj⟩)
  cases a with
  | manager sA mA =>
    cases sA with
    | neg => simp [candW2Rule] at choice
    | pos =>
      cases b with
      | manager sB mB =>
        cases sB with
        | pos => simp [candW2Rule] at choice
        | neg =>
          -- **Family S6: `M+ >< M-` fusion/cancellation**
          simp only [candW2Rule, Option.some.injEq] at choice
          subst choice
          dsimp only at typed wf' wfE' ⊢
          let rhs : Net CandW2Cell :=
            match fuseManagers mA mB with
            | none => ⟨[], [(.pin 0, .pin 1)]⟩
            | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
            | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩
          let g' := contract sig raw i j (.manager .pos mA) (.manager .neg mB) rhs
          have hCoreEq : coreNodes g' = coreNodes raw := by
            have hi : ∀ t, (i, t) ∉ coreNodes raw := fun t hm => by
              obtain ⟨r, hr⟩ := mem_coreNodes_iff.mp hm
              cases nodup_fst_unique ndRaw hr active.2.1
            have hj : ∀ t, (j, t) ∉ coreNodes raw := fun t hm => by
              obtain ⟨r, hr⟩ := mem_coreNodes_iff.mp hm
              cases nodup_fst_unique ndRaw hr active.2.2.1
            have hRhsCore : coreNodes rhs = [] := by
              change coreNodes (match fuseManagers mA mB with
                | none => ⟨[], [(.pin 0, .pin 1)]⟩
                | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
                | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩) = []
              cases fuseManagers mA mB with
              | none => rfl
              | some pm => rcases pm with ⟨o, m⟩; cases o <;> rfl
            change coreNodes (contract sig raw i j (.manager .pos mA) (.manager .neg mB) rhs) = coreNodes raw
            rw [coreNodes_contract, hRhsCore, List.map_nil, List.append_nil, core_filter_unchanged hi hj]
          apply graphOf_eq_of_wires (ends_unique wfE') (ends_unique wfE) (List.Perm.of_eq hCoreEq)
          intro u v
          rw [eraseManagers_contract_hasWire_iff wf active typed, eraseManagers_hasWire_iff wf]
          refine and_congr_right fun _ => ?_
          have hArity : ((cellSignature CandW2Record CandW2Mgr).aux (.manager .pos mA)).length +
              ((cellSignature CandW2Record CandW2Mgr).aux (.manager .neg mB)).length = 2 := rfl
          have hIJWalk : Walk (eraseLinks raw) (.socket i) (.socket j) := by
            have hiE := eraseEnd_of_manager active.2.1 0
            have hjE := eraseEnd_of_manager active.2.2.1 0
            rcases hPrinWire with h1 | h2
            · rw [← hiE, ← hjE]; exact Walk.edge (List.mem_map.mpr ⟨_, h1, rfl⟩)
            · rw [← hiE, ← hjE]; exact (Walk.edge (List.mem_map.mpr ⟨_, h2, rfl⟩)).symm
          have hSock01Walk : Walk (combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB))
              (.socket 0) (.socket 1) := by
            cases hf : fuseManagers mA mB with
            | none =>
              have hRhsEq : rhs = ⟨[], [(.pin 0, .pin 1)]⟩ := by simp [rhs, hf]
              have hIn : (Joint.socket 0, Joint.socket 1) ∈ staged sig raw i j (.manager .pos mA) rhs := by
                rw [hRhsEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(.pin 0, .pin 1), by simp, rfl⟩)
              exact walk_combinedLinks_of_staged hIn
            | some pm =>
              rcases pm with ⟨o, m⟩
              have hMgr0 : raw.nextId ∈ managerIds g' := by
                rw [mem_managerIds_contract]
                refine .inr ⟨0, by omega, ?_⟩
                change 0 ∈ managerIds (match fuseManagers mA mB with
                  | none => ⟨[], [(.pin 0, .pin 1)]⟩
                  | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
                  | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩)
                rw [hf]; cases o <;> simp [managerIds]
              have hSh0 : ∀ s, shiftEraseJoint g' 2 (.outer (.port raw.nextId s)) = .socket (2 + raw.nextId) :=
                fun s => by simp only [shiftEraseJoint, hMgr0, ↓reduceIte]
              cases o with
              | pos =>
                have hRhsEq : rhs = ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩ := by simp [rhs, hf]
                have hIn1 : (Joint.outer (.port raw.nextId 0), Joint.socket 1) ∈ staged sig raw i j (.manager .pos mA) rhs := by
                  rw [hRhsEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 0, .pin 1), by simp, by simp [newEnd]⟩)
                have hIn2 : (Joint.outer (.port raw.nextId 1), Joint.socket 0) ∈ staged sig raw i j (.manager .pos mA) rhs := by
                  rw [hRhsEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 1, .pin 0), by simp, by simp [newEnd]⟩)
                have e1 : Walk (combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB)) (.socket (2 + raw.nextId)) (.socket 1) := by
                  have e := walk_combinedLinks_of_staged (b := .manager .neg mB) hIn1
                  rw [hArity] at e; change Walk _ (shiftEraseJoint g' 2 _) (shiftEraseJoint g' 2 _) at e
                  rwa [hSh0 0, shiftEraseJoint] at e
                have e2 : Walk (combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB)) (.socket (2 + raw.nextId)) (.socket 0) := by
                  have e := walk_combinedLinks_of_staged (b := .manager .neg mB) hIn2
                  rw [hArity] at e; change Walk _ (shiftEraseJoint g' 2 _) (shiftEraseJoint g' 2 _) at e
                  rwa [hSh0 1, shiftEraseJoint] at e
                exact e2.symm.trans e1
              | neg =>
                have hRhsEq : rhs = ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩ := by simp [rhs, hf]
                have hIn1 : (Joint.outer (.port raw.nextId 0), Joint.socket 0) ∈ staged sig raw i j (.manager .pos mA) rhs := by
                  rw [hRhsEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 0, .pin 0), by simp, by simp [newEnd]⟩)
                have hIn2 : (Joint.outer (.port raw.nextId 1), Joint.socket 1) ∈ staged sig raw i j (.manager .pos mA) rhs := by
                  rw [hRhsEq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 1, .pin 1), by simp, by simp [newEnd]⟩)
                have e1 : Walk (combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB)) (.socket (2 + raw.nextId)) (.socket 0) := by
                  have e := walk_combinedLinks_of_staged (b := .manager .neg mB) hIn1
                  rw [hArity] at e; change Walk _ (shiftEraseJoint g' 2 _) (shiftEraseJoint g' 2 _) at e
                  rwa [hSh0 0, shiftEraseJoint] at e
                have e2 : Walk (combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB)) (.socket (2 + raw.nextId)) (.socket 1) := by
                  have e := walk_combinedLinks_of_staged (b := .manager .neg mB) hIn2
                  rw [hArity] at e; change Walk _ (shiftEraseJoint g' 2 _) (shiftEraseJoint g' 2 _) at e
                  rwa [hSh0 1, shiftEraseJoint] at e
                exact e1.symm.trans e2
          change Walk (combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB)) (.outer u) (.outer v) ↔ _
          constructor
          · -- combinedLinks → eraseLinks raw
            intro hwalk
            let f : Joint → Joint := fun x =>
              match x with
              | .outer e => .outer e
              | .socket k =>
                if k = 0 then .socket i
                else if k = 1 then .socket j
                else if k - 2 = raw.nextId then .socket i
                else .socket (k - 2)
            have hMapOld : ∀ e ∈ ends raw.wires, ∀ j0, oldEnd i j 1 e = some j0 →
                f (shiftEraseJoint g' 2 j0) = eraseEnd raw e := by
              intro e he j0 hj0
              cases e with
              | pin p => cases hj0; rfl
              | port n s =>
                by_cases hni : n = i
                · subst hni
                  have hsl := wire_port_slot_le wf active.2.1 he
                  cases s with
                  | zero => simp [oldEnd] at hj0
                  | succ s' =>
                    have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                    subst hs0
                    simp only [oldEnd, beq_self_eq_true, ↓reduceIte] at hj0
                    cases hj0
                    simp [f, shiftEraseJoint, eraseEnd_of_manager active.2.1]
                · by_cases hnj : n = j
                  · subst hnj
                    have hsl := wire_port_slot_le wf active.2.2.1 he
                    cases s with
                    | zero => simp [oldEnd, hni] at hj0
                    | succ s' =>
                      have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                      subst hs0
                      simp only [oldEnd, beq_false_of_ne hni, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hj0
                      cases hj0
                      simp [f, shiftEraseJoint, eraseEnd_of_manager active.2.2.1]
                  · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true, ↓reduceIte] at hj0
                    cases hj0
                    have hlt := wire_end_lt_nextId wf he rfl
                    have hSh := shiftEraseJoint_old_not_ij (rhs := rhs) (a := .manager .pos mA) (b := .manager .neg mB)
                      (e := .port n s) 2 ⟨hni, hnj⟩ (fun _ _ eq => by cases eq; exact hlt)
                    change f (shiftEraseJoint (contract (cellSignature CandW2Record CandW2Mgr) raw i j (.manager .pos mA) (.manager .neg mB) rhs) 2 (.outer (.port n s))) = _
                    rw [hSh]
                    by_cases hm : n ∈ managerIds raw
                    · simp only [eraseEnd, hm, ↓reduceIte, f]
                      have hne1 : 2 + n ≠ 1 := by omega
                      have hsub : 2 + n - 2 = n := by omega
                      have hneN : n ≠ raw.nextId := by omega
                      simp [hne1, hsub, hneN]
                    · simp [eraseEnd, hm, f]
            have hm := hwalk.map f (ys := eraseLinks raw) (fun a' b' hab' => by
              obtain ⟨⟨jx, jy⟩, hxy, heq⟩ := List.mem_map.mp hab'
              cases heq
              rcases List.mem_append.mp hxy with hfr | hpa
              · obtain ⟨⟨x, y⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
                obtain ⟨hx, hy⟩ := both_eq_some_iff.mp hboth
                have hxE : x ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
                have hyE : y ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
                change Walk (eraseLinks raw) (f (shiftEraseJoint g' 2 jx)) (f (shiftEraseJoint g' 2 jy))
                rw [hMapOld x hxE jx hx, hMapOld y hyE jy hy]
                exact Walk.edge (List.mem_map.mpr ⟨(x, y), hw, rfl⟩)
              · obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
                cases hpEq
                change Walk (eraseLinks raw) (f (shiftEraseJoint g' 2 (newEnd raw.nextId px)))
                  (f (shiftEraseJoint g' 2 (newEnd raw.nextId py)))
                cases hf : fuseManagers mA mB with
                | none =>
                  have hRhsEq : rhs = ⟨[], [(.pin 0, .pin 1)]⟩ := by simp [rhs, hf]
                  rw [hRhsEq] at hpw
                  simp only [List.mem_singleton, Prod.mk.injEq] at hpw
                  rcases hpw with ⟨rfl, rfl⟩
                  simpa [newEnd, shiftEraseJoint, f] using hIJWalk
                | some pm =>
                  rcases pm with ⟨o, m⟩
                  have hMgr0 : raw.nextId ∈ managerIds g' := by
                    rw [mem_managerIds_contract]
                    refine .inr ⟨0, by omega, ?_⟩
                    change 0 ∈ managerIds (match fuseManagers mA mB with
                      | none => ⟨[], [(.pin 0, .pin 1)]⟩
                      | some (.pos, m) => ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩
                      | some (.neg, m) => ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩)
                    rw [hf]; cases o <;> simp [managerIds]
                  have hne1 : 2 + raw.nextId ≠ 1 := by omega
                  cases o with
                  | pos =>
                    have hRhsEq : rhs = ⟨[(0, .manager .pos m)], [(.port 0 0, .pin 1), (.port 0 1, .pin 0)]⟩ := by simp [rhs, hf]
                    rw [hRhsEq] at hpw
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpw
                    rcases hpw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · simpa [newEnd, shiftEraseJoint, hMgr0, f, hne1] using hIJWalk
                    · simp [newEnd, shiftEraseJoint, hMgr0, f, hne1, Walk.refl]
                  | neg =>
                    have hRhsEq : rhs = ⟨[(0, .manager .neg m)], [(.port 0 0, .pin 0), (.port 0 1, .pin 1)]⟩ := by simp [rhs, hf]
                    rw [hRhsEq] at hpw
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpw
                    rcases hpw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · simp [newEnd, shiftEraseJoint, hMgr0, f, hne1, Walk.refl]
                    · simpa [newEnd, shiftEraseJoint, hMgr0, f, hne1] using hIJWalk)
            simpa [f] using hm
          · -- eraseLinks raw → combinedLinks
            intro hwalk
            let gMap : Joint → Joint := fun x =>
              match x with
              | .outer e => .outer e
              | .socket m =>
                if m = i then .socket 0
                else if m = j then .socket 1
                else .socket (2 + m)
            have hMapWire : ∀ e ∈ ends raw.wires, e ≠ .port i 0 → e ≠ .port j 0 →
                ∃ j0, oldEnd i j 1 e = some j0 ∧
                  shiftEraseJoint g' 2 j0 =
                    gMap (eraseEnd raw e) := by
              intro e he hnei hnej
              cases e with
              | pin p => exact ⟨.outer (.pin p), rfl, rfl⟩
              | port n s =>
                by_cases hni : n = i
                · subst hni
                  have hsl := wire_port_slot_le wf active.2.1 he
                  cases s with
                  | zero => exact (hnei rfl).elim
                  | succ s' =>
                    have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                    subst hs0
                    exact ⟨.socket 0, by simp [oldEnd], by simp [shiftEraseJoint, eraseEnd_of_manager active.2.1, gMap]⟩
                · by_cases hnj : n = j
                  · subst hnj
                    have hsl := wire_port_slot_le wf active.2.2.1 he
                    cases s with
                    | zero => exact (hnej rfl).elim
                    | succ s' =>
                      have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                      subst hs0
                      exact ⟨.socket 1, by simp [oldEnd, hni], by
                        simp [shiftEraseJoint, eraseEnd_of_manager active.2.2.1, gMap, Ne.symm active.1]⟩
                  · refine ⟨.outer (.port n s), by simp [oldEnd, hni, hnj], ?_⟩
                    have hlt := wire_end_lt_nextId wf he rfl
                    rw [shiftEraseJoint_old_not_ij (e := .port n s) 2 ⟨hni, hnj⟩ (fun _ _ eq => by cases eq; exact hlt)]
                    by_cases hm : n ∈ managerIds raw <;> simp [eraseEnd, hm, gMap, hni, hnj]
            have hm := hwalk.map gMap (ys := combinedLinks raw rhs i j (.manager .pos mA) (.manager .neg mB)) (fun a' b' hab' => by
              obtain ⟨⟨x, y⟩, hw, heq⟩ := List.mem_map.mp hab'
              cases heq
              rcases hOtherNonPrin x y hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hxi, hxj, hyi, hyj⟩
              · simpa [eraseEnd_of_manager active.2.1, eraseEnd_of_manager active.2.2.1, gMap, Ne.symm active.1] using hSock01Walk
              · simpa [eraseEnd_of_manager active.2.1, eraseEnd_of_manager active.2.2.1, gMap, Ne.symm active.1] using hSock01Walk.symm
              · have hxE : x ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
                have hyE : y ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
                obtain ⟨jx, hox, hsx⟩ := hMapWire x hxE hxi hxj
                obtain ⟨jy, hoy, hsy⟩ := hMapWire y hyE hyi hyj
                rw [← hsx, ← hsy]
                have hInStaged : (jx, jy) ∈ staged sig raw i j (.manager .pos mA) rhs :=
                  List.mem_append_left _ (mem_frame_of_wire hw hox hoy)
                exact .edge (List.mem_map.mpr ⟨(jx, jy), hInStaged, rfl⟩))
            simpa [gMap] using hm
      | core tagB rB =>
        -- **Family S1/S3/S4: `M+ >< Core_neg`**
        have hnb : tagB.principal = .neg := active.2.2.2.2.1
        have hneNeg : (tagB.principal != .neg) = false := by simp [hnb]
        simp only [candW2Rule, hneNeg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at choice
        let rhs : Net CandW2Cell :=
          match mA with
          | .afL _ _ _ | .afR _ _ _ =>
            ⟨[(0, .core tagB (absorbPos mA rB))],
             (.port 0 0, .pin 0) :: (List.range tagB.aux.length).map fun j => (.port 0 (1 + j), .pin (1 + j))⟩
          | .afE _ _ _ bp bg bh =>
            if tagB == .eraNeg then ⟨[(0, .core .eraNeg (absorbPos mA rB))], [(.port 0 0, .pin 0)]⟩
            else ⟨[(0, .core tagB (absorbPos mA rB)), (1, .manager .neg (CandW2Mgr.afR bp bg bh))],
             (.port 1 0, .pin 0) :: (.port 1 1, .port 0 0) ::
               (List.range tagB.aux.length).map fun j => (.port 0 (1 + j), .pin (1 + j))⟩
        have hPatchEq : patch = ⟨rhs, none⟩ := by
          cases mA <;> exact choice.symm
        rw [hPatchEq] at typed wf' wfE' ⊢
        dsimp only at typed wf' wfE' ⊢
        let g' := contract sig raw i j (.manager .pos mA) (.core tagB rB) rhs
        let sw := swapId j raw.nextId
        let nm : RepresentativeFire.Names := ⟨sw, sw, swapId_invol j raw.nextId, swapId_invol j raw.nextId⟩
        have hCoreNodesPerm : ((eraseManagers g').renameNodes sw).nodes.Perm (eraseManagers raw).nodes := by
          have hiNotCore : ∀ t, (i, t) ∉ coreNodes raw := fun t hm => by
            obtain ⟨r, hr⟩ := mem_coreNodes_iff.mp hm
            cases nodup_fst_unique ndRaw hr active.2.1
          have hRhsCore : coreNodes rhs = [(0, tagB)] := by
            dsimp only [rhs]
            cases mA with
            | afL _ _ _ | afR _ _ _ => rfl
            | afE _ _ _ _ _ _ =>
              by_cases hera : tagB = .eraNeg
              · subst hera; rfl
              · simp [beq_false_of_ne hera, coreNodes]
          have hCores' : coreNodes g' = (coreNodes raw).filter (fun p => p.1 != i && p.1 != j) ++ [(raw.nextId, tagB)] := by
            change coreNodes (contract sig raw i j (.manager .pos mA) (.core tagB rB) rhs) = _
            rw [coreNodes_contract, hRhsCore]; simp
          have hCoreMemJ : (j, tagB) ∈ coreNodes raw := mem_coreNodes_iff.mpr ⟨rB, active.2.2.1⟩
          have hRawPerm : (coreNodes raw).Perm ((j, tagB) :: (coreNodes raw).filter (fun p => p.1 != j)) := by
            have hNdCore := coreNodes_ids_nodup ndRaw
            have hPull : ∀ (xs : List (Nat × Tag)), (xs.map Prod.fst).Nodup → (j, tagB) ∈ xs →
                xs.Perm ((j, tagB) :: xs.filter (fun p => p.1 != j)) := by
              intro xs hnd hm
              induction xs with
              | nil => cases hm
              | cons hd tl ih =>
                obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp hnd
                rcases List.mem_cons.mp hm with rfl | htl
                · have hKeep : tl.filter (fun p => p.1 != j) = tl :=
                    List.filter_eq_self.mpr (fun p hp => by
                      have hne : p.1 ≠ j := fun eq => hNotIn (eq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
                      simp [hne])
                  simp [hKeep]
                · have hne : hd.1 ≠ j := fun eq => hNotIn (eq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
                  simp [hne]
                  exact ((ih hNdTl htl).cons _).trans (.swap ..)
            exact hPull (coreNodes raw) hNdCore hCoreMemJ
          have hFiltEq : (coreNodes raw).filter (fun p => p.1 != i && p.1 != j) =
              (coreNodes raw).filter (fun p => p.1 != j) := by
            apply List.filter_congr
            rintro ⟨n, t⟩ hm
            have hni : n ≠ i := fun eq => hiNotCore t (eq ▸ hm)
            simp [hni]
          change (coreNodes g').map (fun (n, t) => (sw n, t)) |>.Perm (coreNodes raw)
          rw [hCores', hFiltEq, List.map_append, List.map_singleton]
          have hFixFilt : ((coreNodes raw).filter (fun p => p.1 != j)).map (fun (n, t) => (sw n, t)) =
              (coreNodes raw).filter (fun p => p.1 != j) := by
            refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
            rintro ⟨n, t⟩ hm
            obtain ⟨hInC, hneJ⟩ := List.mem_filter.mp hm
            obtain ⟨r, hInRaw⟩ := mem_coreNodes_iff.mp hInC
            have hlt : n < raw.nextId := raw.lt_nextId_of_mem hInRaw
            have hnj : n ≠ j := bne_iff_ne.mp hneJ
            have hnN : n ≠ raw.nextId := by omega
            simp [sw, swapId, hnj, hnN]
          rw [hFixFilt]
          have hSwN : sw raw.nextId = j := by
            have hlt : j < raw.nextId := raw.lt_nextId_of_mem active.2.2.1
            have hne : raw.nextId ≠ j := by omega
            simp [sw, swapId, hne]
          change (((coreNodes raw).filter (fun p => p.1 != j)) ++ [(sw raw.nextId, tagB)]).Perm (coreNodes raw)
          rw [hSwN]
          exact List.perm_append_comm.trans hRawPerm.symm
        apply graphOf_eq_of_names nm wfE' wfE hCoreNodesPerm
        intro u v
        rw [eraseManagers_contract_hasWire_iff wf active typed, eraseManagers_hasWire_iff wf]
        have hEpInj : Function.Injective (renameEndpoint sw) := renameEndpoint_swap_inj j raw.nextId
        refine and_congr ⟨fun h eq => h (hEpInj eq), fun h eq => h (congrArg _ eq)⟩ ?_
        let arity := 1 + tagB.aux.length
        have hArity : ((cellSignature CandW2Record CandW2Mgr).aux (.manager .pos mA)).length +
            ((cellSignature CandW2Record CandW2Mgr).aux (.core tagB rB)).length = arity := rfl
        have hNotCoreMgr : raw.nextId ∉ managerIds g' := by
          rw [mem_managerIds_contract]
          rintro (⟨_, _, hm⟩ | ⟨k, hk, hm⟩)
          · have := mem_managerIds_lt_nextId hm; omega
          · have hk0 : k = 0 := by omega
            subst hk0
            cases mA with
            | afL _ _ _ | afR _ _ _ => simp [rhs, managerIds] at hm
            | afE _ _ _ _ _ _ =>
              by_cases hera : tagB = .eraNeg
              · subst hera; simp [rhs, managerIds] at hm
              · simp [rhs, beq_false_of_ne hera, managerIds] at hm
        have hShCore : ∀ s, shiftEraseJoint g' arity (.outer (.port raw.nextId s)) = .outer (.port raw.nextId s) :=
          fun s => by simp only [shiftEraseJoint, hNotCoreMgr, ↓reduceIte]
        have hSock0Core : Walk (combinedLinks raw rhs i j (.manager .pos mA) (.core tagB rB))
            (.socket 0) (.outer (.port raw.nextId 0)) := by
          have hDirect : (Endpoint.port 0 0, Endpoint.pin 0) ∈ rhs.wires →
              Walk (combinedLinks raw rhs i j (.manager .pos mA) (.core tagB rB))
                (.socket 0) (.outer (.port raw.nextId 0)) := by
            intro hmem
            have hIn : (Joint.outer (.port raw.nextId 0), Joint.socket 0) ∈
                staged sig raw i j (.manager .pos mA) rhs :=
              List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 0, .pin 0), hmem, by simp [newEnd]⟩)
            have e0 := walk_combinedLinks_of_staged (b := .core tagB rB) hIn
            rw [hArity] at e0; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e0
            rw [hShCore 0, shiftEraseJoint] at e0
            exact e0.symm
          cases mA with
          | afL _ _ _ | afR _ _ _ => exact hDirect List.mem_cons_self
          | afE fp fg fh bp bg bh =>
            by_cases hera : tagB = .eraNeg
            · subst hera; exact hDirect (by simp [rhs])
            · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
              have hMgr1 : raw.nextId + 1 ∈ managerIds g' := by
                rw [mem_managerIds_contract]
                exact .inr ⟨1, rfl, by simp [rhs, heraB, managerIds]⟩
              have hSh1 : ∀ s, shiftEraseJoint g' arity (.outer (.port (raw.nextId + 1) s)) =
                  .socket (arity + (raw.nextId + 1)) := fun s => by simp only [shiftEraseJoint, hMgr1, ↓reduceIte]
              have hIn1 : (Joint.outer (.port (raw.nextId + 1) 0), Joint.socket 0) ∈
                  staged sig raw i j (.manager .pos (.afE fp fg fh bp bg bh)) rhs :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(.port 1 0, .pin 0), by simp [rhs, heraB], rfl⟩)
              have hIn2 : (Joint.outer (.port (raw.nextId + 1) 1), Joint.outer (.port raw.nextId 0)) ∈
                  staged sig raw i j (.manager .pos (.afE fp fg fh bp bg bh)) rhs :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(.port 1 1, .port 0 0), by simp [rhs, heraB], by simp [newEnd]⟩)
              have e1 : Walk (combinedLinks raw rhs i j (.manager .pos (.afE fp fg fh bp bg bh)) (.core tagB rB)) (.socket (arity + (raw.nextId + 1))) (.socket 0) := by
                have e := walk_combinedLinks_of_staged (b := .core tagB rB) hIn1
                rw [hArity] at e; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e
                rwa [hSh1 0, shiftEraseJoint] at e
              have e2 : Walk (combinedLinks raw rhs i j (.manager .pos (.afE fp fg fh bp bg bh)) (.core tagB rB)) (.socket (arity + (raw.nextId + 1))) (.outer (.port raw.nextId 0)) := by
                have e := walk_combinedLinks_of_staged (b := .core tagB rB) hIn2
                rw [hArity] at e; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e
                rwa [hSh1 1, hShCore 0] at e
              exact e1.symm.trans e2
        have hSockAuxCore : ∀ k < tagB.aux.length,
            Walk (combinedLinks raw rhs i j (.manager .pos mA) (.core tagB rB))
              (.socket (1 + k)) (.outer (.port raw.nextId (1 + k))) := by
          intro k hk
          have hMemAux : (Endpoint.port 0 (1 + k), Endpoint.pin (1 + k)) ∈
              (List.range tagB.aux.length).map (fun j => (Endpoint.port 0 (1 + j), Endpoint.pin (1 + j))) :=
            List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
          have hIn : (Joint.outer (.port raw.nextId (1 + k)), Joint.socket (1 + k)) ∈ staged sig raw i j (.manager .pos mA) rhs := by
            apply List.mem_append_right
            apply List.mem_map.mpr
            refine ⟨(.port 0 (1 + k), .pin (1 + k)), ?_, by simp [newEnd]⟩
            cases mA with
            | afL _ _ _ | afR _ _ _ => exact List.mem_cons_of_mem _ hMemAux
            | afE _ _ _ _ _ _ =>
              by_cases hera : tagB = .eraNeg
              · subst hera; simp [Tag.aux] at hk
              · simp [rhs, beq_false_of_ne hera, hMemAux]
          have e0 := walk_combinedLinks_of_staged (b := .core tagB rB) hIn
          rw [hArity] at e0; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e0
          rw [hShCore (1 + k), shiftEraseJoint] at e0
          exact e0.symm
        have hIJWalk : Walk (eraseLinks raw) (.socket i) (.outer (.port j 0)) := by
          have hiE := eraseEnd_of_manager active.2.1 0
          have hjE := eraseEnd_of_core ndRaw active.2.2.1 0
          rcases hPrinWire with h1 | h2
          · rw [← hiE, ← hjE]; exact Walk.edge (List.mem_map.mpr ⟨_, h1, rfl⟩)
          · rw [← hiE, ← hjE]; exact (Walk.edge (List.mem_map.mpr ⟨_, h2, rfl⟩)).symm
        change Walk (combinedLinks raw rhs i j (.manager .pos mA) (.core tagB rB)) (.outer u) (.outer v) ↔ _
        constructor
        · -- combinedLinks → eraseLinks raw (via rename sw)
          intro hwalk
          let f : Joint → Joint := fun x =>
            match x with
            | .outer e => .outer (renameEndpoint sw e)
            | .socket k =>
              if k = 0 then .socket i
              else if k < arity then .outer (.port j k)
              else if k - arity = raw.nextId + 1 then .socket i
              else .socket (k - arity)
          have hMapOld : ∀ e ∈ ends raw.wires, ∀ j0, oldEnd i j 1 e = some j0 →
              f (shiftEraseJoint g' arity j0) = eraseEnd raw e := by
            intro e he j0 hj0
            cases e with
            | pin p => cases hj0; rfl
            | port n s =>
              by_cases hni : n = i
              · subst hni
                have hsl := wire_port_slot_le wf active.2.1 he
                cases s with
                | zero => simp [oldEnd] at hj0
                | succ s' =>
                  have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                  subst hs0
                  simp only [oldEnd, beq_self_eq_true, ↓reduceIte] at hj0; cases hj0
                  simp [f, shiftEraseJoint, eraseEnd_of_manager active.2.1]
              · by_cases hnj : n = j
                · subst hnj
                  have hsl := wire_port_slot_le wf active.2.2.1 he
                  cases s with
                  | zero => simp [oldEnd, hni] at hj0
                  | succ s' =>
                    have hltA : s' + 1 < arity := by simp [cellSignature] at hsl; omega
                    simp only [oldEnd, beq_false_of_ne hni, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hj0
                    cases hj0
                    simp only [shiftEraseJoint, f, Nat.add_sub_cancel]
                    have hne0 : s' + 1 ≠ 0 := by omega
                    have hCore := eraseEnd_of_core ndRaw active.2.2.1 (s' + 1)
                    rw [Nat.add_comm 1 s']
                    simp only [hne0, hltA, ↓reduceIte]
                    exact hCore.symm
                · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true, ↓reduceIte] at hj0
                  cases hj0
                  have hlt := wire_end_lt_nextId wf he rfl
                  have hSh := shiftEraseJoint_old_not_ij (rhs := rhs) (a := .manager .pos mA) (b := .core tagB rB)
                    (e := .port n s) arity ⟨hni, hnj⟩ (fun _ _ eq => by cases eq; exact hlt)
                  change f (shiftEraseJoint (contract (cellSignature CandW2Record CandW2Mgr) raw i j (.manager .pos mA) (.core tagB rB) rhs) arity (.outer (.port n s))) = _
                  rw [hSh]
                  by_cases hm : n ∈ managerIds raw
                  · simp only [eraseEnd, hm, ↓reduceIte, f]
                    have hArPos : arity ≠ 0 := by omega
                    have h2 : ¬ arity + n < arity := by omega
                    have h4 : arity + n - arity = n := by omega
                    have h3 : n ≠ raw.nextId + 1 := by omega
                    simp [hArPos, h2, h4, h3]
                  · simp only [eraseEnd, hm, ↓reduceIte, f, renameEndpoint]
                    have hnN : n ≠ raw.nextId := by omega
                    simp [sw, swapId, hnj, hnN]
          have hm := hwalk.map f (ys := eraseLinks raw) (fun a' b' hab' => by
            obtain ⟨⟨jx, jy⟩, hxy, heq⟩ := List.mem_map.mp hab'
            cases heq
            rcases List.mem_append.mp hxy with hfr | hpa
            · obtain ⟨⟨x, y⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
              obtain ⟨hx, hy⟩ := both_eq_some_iff.mp hboth
              have hxE : x ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              have hyE : y ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              change Walk (eraseLinks raw) (f (shiftEraseJoint g' arity jx)) (f (shiftEraseJoint g' arity jy))
              rw [hMapOld x hxE jx hx, hMapOld y hyE jy hy]
              exact Walk.edge (List.mem_map.mpr ⟨(x, y), hw, rfl⟩)
            · obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
              cases hpEq
              change Walk (eraseLinks raw) (f (shiftEraseJoint g' arity (newEnd raw.nextId px)))
                (f (shiftEraseJoint g' arity (newEnd raw.nextId py)))
              have hSwN : sw raw.nextId = j := by
                have := raw.lt_nextId_of_mem active.2.2.1
                have hne : raw.nextId ≠ j := by omega
                simp [sw, swapId, hne]
              have hAuxCase : ∀ k < tagB.aux.length,
                  Walk (eraseLinks raw)
                    (f (shiftEraseJoint g' arity (newEnd raw.nextId (.port 0 (1 + k)))))
                    (f (shiftEraseJoint g' arity (newEnd raw.nextId (.pin (1 + k))))) := by
                intro k hk
                have hltA : 1 + k < arity := by omega
                simp [newEnd, shiftEraseJoint, hNotCoreMgr, f, renameEndpoint, hSwN, hltA, Walk.refl]
              dsimp only [rhs] at hpw
              cases mA with
              | afL _ _ _ | afR _ _ _ =>
                rcases List.mem_cons.mp hpw with h1 | haux
                · cases h1
                  simpa [newEnd, shiftEraseJoint, hNotCoreMgr, f, renameEndpoint, hSwN] using hIJWalk.symm
                · obtain ⟨k, hk, heq'⟩ := List.mem_map.mp haux; cases heq'
                  exact hAuxCase k (List.mem_range.mp hk)
              | afE _ _ _ bp bg bh =>
                by_cases hera : tagB = .eraNeg
                · subst hera
                  simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hpw
                  rcases hpw with ⟨rfl, rfl⟩
                  simpa [newEnd, shiftEraseJoint, hNotCoreMgr, f, renameEndpoint, hSwN] using hIJWalk.symm
                · have heraB : (tagB == .eraNeg) = false := beq_false_of_ne hera
                  have hMgr1 : raw.nextId + 1 ∈ managerIds g' := by
                    rw [mem_managerIds_contract]; exact .inr ⟨1, rfl, by simp [rhs, heraB, managerIds]⟩
                  simp only [heraB, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpw
                  rcases hpw with h1 | (h2 | haux)
                  · cases h1
                    have hArPos : arity ≠ 0 := by omega
                    have h2' : ¬ arity + (raw.nextId + 1) < arity := by omega
                    have h3' : arity + (raw.nextId + 1) - arity = raw.nextId + 1 := by omega
                    simp [newEnd, shiftEraseJoint, hMgr1, f, hArPos, h2', h3', Walk.refl]
                  · cases h2
                    have hArPos : arity ≠ 0 := by omega
                    have h2' : ¬ arity + (raw.nextId + 1) < arity := by omega
                    have h3' : arity + (raw.nextId + 1) - arity = raw.nextId + 1 := by omega
                    simpa [newEnd, shiftEraseJoint, hMgr1, hNotCoreMgr, f, renameEndpoint, hSwN, hArPos, h2', h3'] using hIJWalk
                  · obtain ⟨k, hk, heq'⟩ := List.mem_map.mp haux; cases heq'
                    exact hAuxCase k (List.mem_range.mp hk))
          simpa [f] using hm
        · -- eraseLinks raw → combinedLinks (via rename sw)
          intro hwalk
          let gMap : Joint → Joint := fun x =>
            match x with
            | .outer e => .outer (renameEndpoint sw e)
            | .socket m => if m = i then .socket 0 else .socket (arity + m)
          have hWalkEdge : ∀ e ∈ ends raw.wires, e ≠ .port i 0 → e ≠ .port j 0 →
              ∃ j0, oldEnd i j 1 e = some j0 ∧
                Walk (combinedLinks raw rhs i j (.manager .pos mA) (.core tagB rB))
                  (gMap (eraseEnd raw e)) (shiftEraseJoint g' arity j0) := by
            intro e he hnei hnej
            cases e with
            | pin p => exact ⟨.outer (.pin p), rfl, .refl _⟩
            | port n s =>
              by_cases hni : n = i
              · subst hni
                have hsl := wire_port_slot_le wf active.2.1 he
                cases s with
                | zero => exact (hnei rfl).elim
                | succ s' =>
                  have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                  subst hs0
                  exact ⟨.socket 0, by simp [oldEnd], by simp [shiftEraseJoint, eraseEnd_of_manager active.2.1, gMap, Walk.refl]⟩
              · by_cases hnj : n = j
                · subst hnj
                  have hsl := wire_port_slot_le wf active.2.2.1 he
                  cases s with
                  | zero => exact (hnej rfl).elim
                  | succ s' =>
                    have hlt : s' < tagB.aux.length := by simp [cellSignature] at hsl; omega
                    refine ⟨.socket (1 + s'), by simp [oldEnd, hni], ?_⟩
                    have hCore := eraseEnd_of_core ndRaw active.2.2.1 (s' + 1)
                    rw [hCore]
                    simpa [gMap, renameEndpoint, sw, swapId, shiftEraseJoint, Nat.add_comm] using (hSockAuxCore s' hlt).symm
                · refine ⟨.outer (.port n s), by simp [oldEnd, hni, hnj], ?_⟩
                  have hlt := wire_end_lt_nextId wf he rfl
                  rw [shiftEraseJoint_old_not_ij (e := .port n s) arity ⟨hni, hnj⟩ (fun _ _ eq => by cases eq; exact hlt)]
                  by_cases hm : n ∈ managerIds raw
                  · simp [eraseEnd, hm, gMap, hni, Walk.refl]
                  · have hnN : n ≠ raw.nextId := by omega
                    simp [eraseEnd, hm, gMap, renameEndpoint, sw, swapId, hnj, hnN, Walk.refl]
          have hm := hwalk.map gMap (ys := combinedLinks raw rhs i j (.manager .pos mA) (.core tagB rB)) (fun a' b' hab' => by
            obtain ⟨⟨x, y⟩, hw, heq⟩ := List.mem_map.mp hab'
            cases heq
            rcases hOtherNonPrin x y hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hxi, hxj, hyi, hyj⟩
            · have hiE := eraseEnd_of_manager active.2.1 0
              have hjE := eraseEnd_of_core ndRaw active.2.2.1 0
              simpa [hiE, hjE, gMap, renameEndpoint, sw, swapId] using hSock0Core
            · have hiE := eraseEnd_of_manager active.2.1 0
              have hjE := eraseEnd_of_core ndRaw active.2.2.1 0
              simpa [hiE, hjE, gMap, renameEndpoint, sw, swapId] using hSock0Core.symm
            · have hxE : x ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              have hyE : y ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              obtain ⟨jx, hox, hwx⟩ := hWalkEdge x hxE hxi hxj
              obtain ⟨jy, hoy, hwy⟩ := hWalkEdge y hyE hyi hyj
              have hInStaged : (jx, jy) ∈ staged sig raw i j (.manager .pos mA) rhs :=
                List.mem_append_left _ (mem_frame_of_wire hw hox hoy)
              have hMid := walk_combinedLinks_of_staged (b := .core tagB rB) hInStaged
              exact (hwx.trans hMid).trans hwy.symm)
          have hSwInvol : ∀ e : Endpoint, renameEndpoint sw (renameEndpoint sw e) = e := fun e => by
            cases e <;> simp [renameEndpoint, sw, swapId_invol]
          simpa [gMap, hSwInvol, nm] using hm
  | core tagA rA =>
    cases b with
    | core tagB rB =>
      -- Core-core rules always have `patch.commit = some _` — impossible when `patch.commit = none`!
      have hpa : tagA.principal = .pos := active.2.2.2.1
      have hnb : tagB.principal = .neg := active.2.2.2.2.1
      have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
      simp only [candW2Rule, hcond, Bool.false_eq_true, ↓reduceIte] at choice
      cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
      | none => simp [hnat] at choice
      | some base =>
        simp only [hnat, Option.some.injEq] at choice
        subst choice
        cases hsilent
    | manager sB mB =>
      cases sB with
      | pos => simp [candW2Rule] at choice
      | neg =>
        -- **Family S2/S3/S5: `Core_pos >< M-`** (exact mirror of S1/S3/S4 with `swapId i raw.nextId`)
        have hpa : tagA.principal = .pos := active.2.2.2.1
        have hnePos : (tagA.principal != .pos) = false := by simp [hpa]
        simp only [candW2Rule, hnePos, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at choice
        let kA := tagA.aux.length
        let rhs : Net CandW2Cell :=
          match mB with
          | .afL _ _ _ | .afR _ _ _ =>
            ⟨[(0, .core tagA (absorbNeg mB rA))],
             (.port 0 0, .pin tagA.aux.length) :: (List.range tagA.aux.length).map fun j => (.port 0 (1 + j), .pin j)⟩
          | .afE _ _ _ bp bg bh =>
            if tagA == .eraPos then ⟨[(0, .core .eraPos (absorbNeg mB rA))], [(.port 0 0, .pin 0)]⟩
            else ⟨[(0, .core tagA (absorbNeg mB rA)), (1, .manager .pos (CandW2Mgr.afR bp bg bh))],
             (.port 1 0, .pin tagA.aux.length) :: (.port 1 1, .port 0 0) ::
               (List.range tagA.aux.length).map fun j => (.port 0 (1 + j), .pin j)⟩
        have hPatchEq : patch = ⟨rhs, none⟩ := by
          cases mB <;> exact choice.symm
        rw [hPatchEq] at typed wf' wfE' ⊢
        dsimp only at typed wf' wfE' ⊢
        let g' := contract sig raw i j (.core tagA rA) (.manager .neg mB) rhs
        let sw := swapId i raw.nextId
        let nm : RepresentativeFire.Names := ⟨sw, sw, swapId_invol i raw.nextId, swapId_invol i raw.nextId⟩
        have hCoreNodesPerm : ((eraseManagers g').renameNodes sw).nodes.Perm (eraseManagers raw).nodes := by
          have hjNotCore : ∀ t, (j, t) ∉ coreNodes raw := fun t hm => by
            obtain ⟨r, hr⟩ := mem_coreNodes_iff.mp hm
            cases nodup_fst_unique ndRaw hr active.2.2.1
          have hRhsCore : coreNodes rhs = [(0, tagA)] := by
            dsimp only [rhs]
            cases mB with
            | afL _ _ _ | afR _ _ _ => rfl
            | afE _ _ _ _ _ _ =>
              by_cases hera : tagA = .eraPos
              · subst hera; rfl
              · simp [beq_false_of_ne hera, coreNodes]
          have hCores' : coreNodes g' = (coreNodes raw).filter (fun p => p.1 != i && p.1 != j) ++ [(raw.nextId, tagA)] := by
            change coreNodes (contract sig raw i j (.core tagA rA) (.manager .neg mB) rhs) = _
            rw [coreNodes_contract, hRhsCore]; simp
          have hCoreMemI : (i, tagA) ∈ coreNodes raw := mem_coreNodes_iff.mpr ⟨rA, active.2.1⟩
          have hRawPerm : (coreNodes raw).Perm ((i, tagA) :: (coreNodes raw).filter (fun p => p.1 != i)) := by
            have hNdCore := coreNodes_ids_nodup ndRaw
            have hPull : ∀ (xs : List (Nat × Tag)), (xs.map Prod.fst).Nodup → (i, tagA) ∈ xs →
                xs.Perm ((i, tagA) :: xs.filter (fun p => p.1 != i)) := by
              intro xs hnd hm
              induction xs with
              | nil => cases hm
              | cons hd tl ih =>
                obtain ⟨hNotIn, hNdTl⟩ := List.nodup_cons.mp hnd
                rcases List.mem_cons.mp hm with rfl | htl
                · have hKeep : tl.filter (fun p => p.1 != i) = tl :=
                    List.filter_eq_self.mpr (fun p hp => by
                      have hne : p.1 ≠ i := fun eq => hNotIn (eq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
                      simp [hne])
                  simp [hKeep]
                · have hne : hd.1 ≠ i := fun eq => hNotIn (eq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
                  simp [hne]
                  exact ((ih hNdTl htl).cons _).trans (.swap ..)
            exact hPull (coreNodes raw) hNdCore hCoreMemI
          have hFiltEq : (coreNodes raw).filter (fun p => p.1 != i && p.1 != j) =
              (coreNodes raw).filter (fun p => p.1 != i) := by
            apply List.filter_congr
            rintro ⟨n, t⟩ hm
            have hnj : n ≠ j := fun eq => hjNotCore t (eq ▸ hm)
            simp [hnj]
          change (coreNodes g').map (fun (n, t) => (sw n, t)) |>.Perm (coreNodes raw)
          rw [hCores', hFiltEq, List.map_append, List.map_singleton]
          have hFixFilt : ((coreNodes raw).filter (fun p => p.1 != i)).map (fun (n, t) => (sw n, t)) =
              (coreNodes raw).filter (fun p => p.1 != i) := by
            refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
            rintro ⟨n, t⟩ hm
            obtain ⟨hInC, hneI⟩ := List.mem_filter.mp hm
            obtain ⟨r, hInRaw⟩ := mem_coreNodes_iff.mp hInC
            have hlt : n < raw.nextId := raw.lt_nextId_of_mem hInRaw
            have hni : n ≠ i := bne_iff_ne.mp hneI
            have hnN : n ≠ raw.nextId := by omega
            simp [sw, swapId, hni, hnN]
          rw [hFixFilt]
          have hSwN : sw raw.nextId = i := by
            have hlt : i < raw.nextId := raw.lt_nextId_of_mem active.2.1
            have hne : raw.nextId ≠ i := by omega
            simp [sw, swapId, hne]
          change (((coreNodes raw).filter (fun p => p.1 != i)) ++ [(sw raw.nextId, tagA)]).Perm (coreNodes raw)
          rw [hSwN]
          exact List.perm_append_comm.trans hRawPerm.symm
        apply graphOf_eq_of_names nm wfE' wfE hCoreNodesPerm
        intro u v
        rw [eraseManagers_contract_hasWire_iff wf active typed, eraseManagers_hasWire_iff wf]
        have hEpInj : Function.Injective (renameEndpoint sw) := renameEndpoint_swap_inj i raw.nextId
        refine and_congr ⟨fun h eq => h (hEpInj eq), fun h eq => h (congrArg _ eq)⟩ ?_
        let arity := kA + 1
        have hArity : ((cellSignature CandW2Record CandW2Mgr).aux (.core tagA rA)).length +
            ((cellSignature CandW2Record CandW2Mgr).aux (.manager .neg mB)).length = arity := rfl
        have hNotCoreMgr : raw.nextId ∉ managerIds g' := by
          rw [mem_managerIds_contract]
          rintro (⟨_, _, hm⟩ | ⟨k, hk, hm⟩)
          · have := mem_managerIds_lt_nextId hm; omega
          · have hk0 : k = 0 := by omega
            subst hk0
            cases mB with
            | afL _ _ _ | afR _ _ _ => simp [rhs, managerIds] at hm
            | afE _ _ _ _ _ _ =>
              by_cases hera : tagA = .eraPos
              · subst hera; simp [rhs, managerIds] at hm
              · simp [rhs, beq_false_of_ne hera, managerIds] at hm
        have hShCore : ∀ s, shiftEraseJoint g' arity (.outer (.port raw.nextId s)) = .outer (.port raw.nextId s) :=
          fun s => by simp only [shiftEraseJoint, hNotCoreMgr, ↓reduceIte]
        have hSockKACore : Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg mB))
            (.socket kA) (.outer (.port raw.nextId 0)) := by
          have hDirect : (Endpoint.port 0 0, Endpoint.pin kA) ∈ rhs.wires →
              Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg mB))
                (.socket kA) (.outer (.port raw.nextId 0)) := by
            intro hmem
            have hIn : (Joint.outer (.port raw.nextId 0), Joint.socket kA) ∈
                staged sig raw i j (.core tagA rA) rhs :=
              List.mem_append_right _ (List.mem_map.mpr ⟨(.port 0 0, .pin kA), hmem, by simp [newEnd]⟩)
            have e0 := walk_combinedLinks_of_staged (b := .manager .neg mB) hIn
            rw [hArity] at e0; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e0
            rw [hShCore 0, shiftEraseJoint] at e0
            exact e0.symm
          cases mB with
          | afL _ _ _ | afR _ _ _ => exact hDirect List.mem_cons_self
          | afE fp fg fh bp bg bh =>
            by_cases hera : tagA = .eraPos
            · subst hera; exact hDirect (by simp [rhs, kA, Tag.aux])
            · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
              have hMgr1 : raw.nextId + 1 ∈ managerIds g' := by
                rw [mem_managerIds_contract]
                exact .inr ⟨1, rfl, by simp [rhs, heraB, managerIds]⟩
              have hSh1 : ∀ s, shiftEraseJoint g' arity (.outer (.port (raw.nextId + 1) s)) =
                  .socket (arity + (raw.nextId + 1)) := fun s => by simp only [shiftEraseJoint, hMgr1, ↓reduceIte]
              have hIn1 : (Joint.outer (.port (raw.nextId + 1) 0), Joint.socket kA) ∈ staged sig raw i j (.core tagA rA) rhs :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(.port 1 0, .pin kA), by simp [rhs, heraB, kA], rfl⟩)
              have hIn2 : (Joint.outer (.port (raw.nextId + 1) 1), Joint.outer (.port raw.nextId 0)) ∈ staged sig raw i j (.core tagA rA) rhs :=
                List.mem_append_right _ (List.mem_map.mpr ⟨(.port 1 1, .port 0 0), by simp [rhs, heraB], by simp [newEnd]⟩)
              have e1 : Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg (.afE fp fg fh bp bg bh))) (.socket (arity + (raw.nextId + 1))) (.socket kA) := by
                have e := walk_combinedLinks_of_staged (b := .manager .neg (.afE fp fg fh bp bg bh)) hIn1
                rw [hArity] at e; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e
                rwa [hSh1 0, shiftEraseJoint] at e
              have e2 : Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg (.afE fp fg fh bp bg bh))) (.socket (arity + (raw.nextId + 1))) (.outer (.port raw.nextId 0)) := by
                have e := walk_combinedLinks_of_staged (b := .manager .neg (.afE fp fg fh bp bg bh)) hIn2
                rw [hArity] at e; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e
                rwa [hSh1 1, hShCore 0] at e
              exact e1.symm.trans e2
        have hSockAuxCore : ∀ k < kA,
            Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg mB))
              (.socket k) (.outer (.port raw.nextId (1 + k))) := by
          intro k hk
          have hMemAux : (Endpoint.port 0 (1 + k), Endpoint.pin k) ∈
              (List.range kA).map (fun j => (Endpoint.port 0 (1 + j), Endpoint.pin j)) :=
            List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
          have hIn : (Joint.outer (.port raw.nextId (1 + k)), Joint.socket k) ∈ staged sig raw i j (.core tagA rA) rhs := by
            apply List.mem_append_right
            apply List.mem_map.mpr
            refine ⟨(.port 0 (1 + k), .pin k), ?_, by simp [newEnd]⟩
            cases mB with
            | afL _ _ _ | afR _ _ _ => exact List.mem_cons_of_mem _ hMemAux
            | afE _ _ _ _ _ _ =>
              by_cases hera : tagA = .eraPos
              · subst hera; simp [kA, Tag.aux] at hk
              · simp [rhs, beq_false_of_ne hera, kA, hMemAux]
          have e0 := walk_combinedLinks_of_staged (b := .manager .neg mB) hIn
          rw [hArity] at e0; change Walk _ (shiftEraseJoint g' arity _) (shiftEraseJoint g' arity _) at e0
          rw [hShCore (1 + k), shiftEraseJoint] at e0
          exact e0.symm
        have hIJWalk : Walk (eraseLinks raw) (.outer (.port i 0)) (.socket j) := by
          have hiE := eraseEnd_of_core ndRaw active.2.1 0
          have hjE := eraseEnd_of_manager active.2.2.1 0
          rcases hPrinWire with h1 | h2
          · rw [← hiE, ← hjE]; exact Walk.edge (List.mem_map.mpr ⟨_, h1, rfl⟩)
          · rw [← hiE, ← hjE]; exact (Walk.edge (List.mem_map.mpr ⟨_, h2, rfl⟩)).symm
        change Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg mB)) (.outer u) (.outer v) ↔ _
        constructor
        · -- combinedLinks → eraseLinks raw (via rename sw)
          intro hwalk
          let f : Joint → Joint := fun x =>
            match x with
            | .outer e => .outer (renameEndpoint sw e)
            | .socket k =>
              if k < kA then .outer (.port i (1 + k))
              else if k = kA then .socket j
              else if k - arity = raw.nextId + 1 then .socket j
              else .socket (k - arity)
          have hMapOld : ∀ e ∈ ends raw.wires, ∀ j0, oldEnd i j kA e = some j0 →
              f (shiftEraseJoint g' arity j0) = eraseEnd raw e := by
            intro e he j0 hj0
            cases e with
            | pin p => cases hj0; rfl
            | port n s =>
              by_cases hni : n = i
              · subst hni
                have hsl := wire_port_slot_le wf active.2.1 he
                cases s with
                | zero => simp [oldEnd] at hj0
                | succ s' =>
                  have hltK : s' < kA := by simp [cellSignature, kA] at hsl ⊢; omega
                  simp only [oldEnd, beq_self_eq_true, ↓reduceIte] at hj0; cases hj0
                  have hCore := eraseEnd_of_core ndRaw active.2.1 (s' + 1)
                  simpa [f, shiftEraseJoint, hltK, Nat.add_comm] using hCore.symm
              · by_cases hnj : n = j
                · subst hnj
                  have hsl := wire_port_slot_le wf active.2.2.1 he
                  cases s with
                  | zero => simp [oldEnd, hni] at hj0
                  | succ s' =>
                    have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                    subst hs0
                    simp only [oldEnd, beq_false_of_ne hni, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hj0
                    cases hj0
                    have hnotlt : ¬ kA < kA := Nat.lt_irrefl kA
                    simp [f, shiftEraseJoint, hnotlt, eraseEnd_of_manager active.2.2.1]
                · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true, ↓reduceIte] at hj0
                  cases hj0
                  have hlt := wire_end_lt_nextId wf he rfl
                  have hSh := shiftEraseJoint_old_not_ij (rhs := rhs) (a := .core tagA rA) (b := .manager .neg mB)
                    (e := .port n s) arity ⟨hni, hnj⟩ (fun _ _ eq => by cases eq; exact hlt)
                  change f (shiftEraseJoint (contract (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.manager .neg mB) rhs) arity (.outer (.port n s))) = _
                  rw [hSh]
                  by_cases hm : n ∈ managerIds raw
                  · simp only [eraseEnd, hm, ↓reduceIte, f]
                    have h1 : ¬ arity + n < kA := by omega
                    have h2 : arity + n ≠ kA := by omega
                    have h4 : arity + n - arity = n := by omega
                    have h3 : n ≠ raw.nextId + 1 := by omega
                    simp [h1, h2, h4, h3]
                  · simp only [eraseEnd, hm, ↓reduceIte, f, renameEndpoint]
                    have hnN : n ≠ raw.nextId := by omega
                    simp [sw, swapId, hni, hnN]
          have hm := hwalk.map f (ys := eraseLinks raw) (fun a' b' hab' => by
            obtain ⟨⟨jx, jy⟩, hxy, heq⟩ := List.mem_map.mp hab'
            cases heq
            rcases List.mem_append.mp hxy with hfr | hpa
            · obtain ⟨⟨x, y⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
              obtain ⟨hx, hy⟩ := both_eq_some_iff.mp hboth
              have hxE : x ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              have hyE : y ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              change Walk (eraseLinks raw) (f (shiftEraseJoint g' arity jx)) (f (shiftEraseJoint g' arity jy))
              rw [hMapOld x hxE jx hx, hMapOld y hyE jy hy]
              exact Walk.edge (List.mem_map.mpr ⟨(x, y), hw, rfl⟩)
            · obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
              cases hpEq
              change Walk (eraseLinks raw) (f (shiftEraseJoint g' arity (newEnd raw.nextId px)))
                (f (shiftEraseJoint g' arity (newEnd raw.nextId py)))
              have hSwN : sw raw.nextId = i := by
                have := raw.lt_nextId_of_mem active.2.1
                have hne : raw.nextId ≠ i := by omega
                simp [sw, swapId, hne]
              have hAuxCase : ∀ k < kA,
                  Walk (eraseLinks raw)
                    (f (shiftEraseJoint g' arity (newEnd raw.nextId (.port 0 (1 + k)))))
                    (f (shiftEraseJoint g' arity (newEnd raw.nextId (.pin k)))) := by
                intro k hk
                simp [newEnd, shiftEraseJoint, hNotCoreMgr, f, renameEndpoint, hSwN, hk, Walk.refl]
              dsimp only [rhs] at hpw
              cases mB with
              | afL _ _ _ | afR _ _ _ =>
                rcases List.mem_cons.mp hpw with h1 | haux
                · cases h1
                  simpa [newEnd, shiftEraseJoint, hNotCoreMgr, f, renameEndpoint, hSwN, kA] using hIJWalk
                · obtain ⟨k, hk, heq'⟩ := List.mem_map.mp haux; cases heq'
                  exact hAuxCase k (List.mem_range.mp hk)
              | afE _ _ _ bp bg bh =>
                by_cases hera : tagA = .eraPos
                · subst hera
                  have hk0 : kA = 0 := rfl
                  simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hpw
                  rcases hpw with ⟨rfl, rfl⟩
                  have hnotlt : ¬ 0 < kA := by omega
                  simpa [newEnd, shiftEraseJoint, hNotCoreMgr, f, renameEndpoint, hSwN, hnotlt, hk0] using hIJWalk
                · have heraB : (tagA == .eraPos) = false := beq_false_of_ne hera
                  have hMgr1 : raw.nextId + 1 ∈ managerIds g' := by
                    rw [mem_managerIds_contract]; exact .inr ⟨1, rfl, by simp [rhs, heraB, managerIds]⟩
                  simp only [heraB, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpw
                  rcases hpw with h1 | (h2 | haux)
                  · cases h1
                    have h1' : ¬ arity + (raw.nextId + 1) < kA := by omega
                    have h2' : arity + (raw.nextId + 1) ≠ kA := by omega
                    have h3' : arity + (raw.nextId + 1) - arity = raw.nextId + 1 := by omega
                    simp [newEnd, shiftEraseJoint, hMgr1, f, h1', h2', h3', kA, Walk.refl]
                  · cases h2
                    have h1' : ¬ arity + (raw.nextId + 1) < kA := by omega
                    have h2' : arity + (raw.nextId + 1) ≠ kA := by omega
                    have h3' : arity + (raw.nextId + 1) - arity = raw.nextId + 1 := by omega
                    simpa [newEnd, shiftEraseJoint, hMgr1, hNotCoreMgr, f, renameEndpoint, hSwN, h1', h2', h3'] using hIJWalk.symm
                  · obtain ⟨k, hk, heq'⟩ := List.mem_map.mp haux; cases heq'
                    exact hAuxCase k (List.mem_range.mp hk))
          simpa [f] using hm
        · -- eraseLinks raw → combinedLinks (via rename sw)
          intro hwalk
          let gMap : Joint → Joint := fun x =>
            match x with
            | .outer e => .outer (renameEndpoint sw e)
            | .socket m => if m = j then .socket kA else .socket (arity + m)
          have hWalkEdge : ∀ e ∈ ends raw.wires, e ≠ .port i 0 → e ≠ .port j 0 →
              ∃ j0, oldEnd i j kA e = some j0 ∧
                Walk (combinedLinks raw rhs i j (.core tagA rA) (.manager .neg mB))
                  (gMap (eraseEnd raw e)) (shiftEraseJoint g' arity j0) := by
            intro e he hnei hnej
            cases e with
            | pin p => exact ⟨.outer (.pin p), rfl, .refl _⟩
            | port n s =>
              by_cases hni : n = i
              · subst hni
                have hsl := wire_port_slot_le wf active.2.1 he
                cases s with
                | zero => exact (hnei rfl).elim
                | succ s' =>
                  have hlt : s' < kA := by simp [cellSignature, kA] at hsl ⊢; omega
                  refine ⟨.socket s', by simp [oldEnd], ?_⟩
                  have hCore := eraseEnd_of_core ndRaw active.2.1 (s' + 1)
                  rw [hCore]
                  simpa [gMap, renameEndpoint, sw, swapId, shiftEraseJoint, Nat.add_comm] using (hSockAuxCore s' hlt).symm
              · by_cases hnj : n = j
                · subst hnj
                  have hsl := wire_port_slot_le wf active.2.2.1 he
                  cases s with
                  | zero => exact (hnej rfl).elim
                  | succ s' =>
                    have hs0 : s' = 0 := by simp [cellSignature] at hsl; omega
                    subst hs0
                    exact ⟨.socket kA, by simp [oldEnd, hni], by simp [shiftEraseJoint, eraseEnd_of_manager active.2.2.1, gMap, Walk.refl]⟩
                · refine ⟨.outer (.port n s), by simp [oldEnd, hni, hnj], ?_⟩
                  have hlt := wire_end_lt_nextId wf he rfl
                  rw [shiftEraseJoint_old_not_ij (e := .port n s) arity ⟨hni, hnj⟩ (fun _ _ eq => by cases eq; exact hlt)]
                  by_cases hm : n ∈ managerIds raw
                  · simp [eraseEnd, hm, gMap, hnj, Walk.refl]
                  · have hnN : n ≠ raw.nextId := by omega
                    simp [eraseEnd, hm, gMap, renameEndpoint, sw, swapId, hni, hnN, Walk.refl]
          have hm := hwalk.map gMap (ys := combinedLinks raw rhs i j (.core tagA rA) (.manager .neg mB)) (fun a' b' hab' => by
            obtain ⟨⟨x, y⟩, hw, heq⟩ := List.mem_map.mp hab'
            cases heq
            rcases hOtherNonPrin x y hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hxi, hxj, hyi, hyj⟩
            · have hiE := eraseEnd_of_core ndRaw active.2.1 0
              have hjE := eraseEnd_of_manager active.2.2.1 0
              simpa [hiE, hjE, gMap, renameEndpoint, sw, swapId] using hSockKACore.symm
            · have hiE := eraseEnd_of_core ndRaw active.2.1 0
              have hjE := eraseEnd_of_manager active.2.2.1 0
              simpa [hiE, hjE, gMap, renameEndpoint, sw, swapId] using hSockKACore
            · have hxE : x ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              have hyE : y ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(x, y), hw, by simp⟩
              obtain ⟨jx, hox, hwx⟩ := hWalkEdge x hxE hxi hxj
              obtain ⟨jy, hoy, hwy⟩ := hWalkEdge y hyE hyi hyj
              have hInStaged : (jx, jy) ∈ staged sig raw i j (.core tagA rA) rhs :=
                List.mem_append_left _ (mem_frame_of_wire hw hox hoy)
              have hMid := walk_combinedLinks_of_staged (b := .manager .neg mB) hInStaged
              exact (hwx.trans hMid).trans hwy.symm)
          have hSwInvol : ∀ e : Endpoint, renameEndpoint sw (renameEndpoint sw e) = e := fun e => by
            cases e <;> simp [renameEndpoint, sw, swapId_invol]
          simpa [gMap, hSwInvol, nm] using hm

end CandW2ManagerErasure

end S8S10.Candidate101W2.ManagerErasure


namespace S8S10.Candidate101W2.ManagerErasure

open S8S10
open S8S10.ContractInventory
open S8S10.ContractWire
open S8S10.ContractWire.Connectivity
open S8S10.ContractWirePath
open S8S10.FanNativeWires (ends deg)
open S8S10.W2Helpers
open S8S10.Candidate101W2
open S8S10.Candidate101W2.RefinementAdvance
open S8S10.Schedule

/-! ### 4.3b General Walk-Partition Collapse & `attachPinMgr` Erasure Invariance -/

/-- General walk collapse across a partition `L = L_frame ++ L_patch`:
    if every `L_patch` edge stays inside visible vertices `V` and transports to `S_target`,
    and every `L_frame`-walk between two visible vertices transports to `S_target`,
    then ANY `(L_frame ++ L_patch)`-walk between two visible vertices transports to `S_target`! -/
theorem walk_partition_collapse
    {L_frame L_patch S_target : List Link}
    (V : Joint → Prop) (mapV : Joint → Joint)
    (hFrame : ∀ a b, V a → V b → Walk L_frame a b → Walk S_target (mapV a) (mapV b))
    (hPatch : ∀ a b, (a, b) ∈ L_patch →
      V a ∧ V b ∧ Walk S_target (mapV a) (mapV b))
    {x y : Joint} (hx : V x) (hy : V y) (w : Walk (L_frame ++ L_patch) x y) :
    Walk S_target (mapV x) (mapV y) := by
  have hAux : ∀ {a b}, Walk (L_frame ++ L_patch) a b →
      Walk L_frame a b ∨
      ∃ u v, V u ∧ V v ∧ Walk L_frame a u ∧ Walk S_target (mapV u) (mapV v) ∧ Walk L_frame v b := by
    intro a b w0
    induction w0 with
    | refl a => exact .inl (.refl a)
    | edge hab =>
      rcases List.mem_append.mp hab with hf | hp
      · exact .inl (.edge hf)
      · obtain ⟨hVa, hVb, hst⟩ := hPatch _ _ hp
        exact .inr ⟨_, _, hVa, hVb, .refl _, hst, .refl _⟩
    | symm _ ih =>
      rcases ih with hF | ⟨u, v, hVu, hVv, hau, huv, hvb⟩
      · exact .inl hF.symm
      · exact .inr ⟨v, u, hVv, hVu, hvb.symm, huv.symm, hau.symm⟩
    | trans _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨u1, v1, hVu1, hVv1, ha1, hs1, hv1⟩
      · rcases ih2 with h2 | ⟨u2, v2, hVu2, hVv2, hm2, hs2, hb2⟩
        · exact .inl (h1.trans h2)
        · exact .inr ⟨u2, v2, hVu2, hVv2, h1.trans hm2, hs2, hb2⟩
      · rcases ih2 with h2 | ⟨u2, v2, hVu2, hVv2, hm2, hs2, hb2⟩
        · exact .inr ⟨u1, v1, hVu1, hVv1, ha1, hs1, hv1.trans h2⟩
        · have hBridge : Walk S_target (mapV v1) (mapV u2) :=
            hFrame v1 u2 hVv1 hVu2 (hv1.trans hm2)
          exact .inr ⟨u1, v2, hVu1, hVv2, ha1, (hs1.trans hBridge).trans hs2, hb2⟩
  rcases hAux w with hF | ⟨u, v, hVu, hVv, hxu, huv, hvy⟩
  · exact hFrame x y hx hy hF
  · exact (hFrame x u hx hVu hxu).trans (huv.trans (hFrame v y hVv hy hvy))

/-- Port-bound & pin-bound predicate for a commit RHS net. -/
def RhsBounded (arity : Nat) (g : Net CandW2Cell) : Prop :=
  ∀ u v, (u, v) ∈ g.wires →
    (∀ n s, u = .port n s → n < g.nextId) ∧
    (∀ n s, v = .port n s → n < g.nextId) ∧
    (∀ p, u = .pin p → p < arity) ∧
    (∀ p, v = .pin p → p < arity)

theorem nextId_attachPinMgr (k : Nat) (orient : Polarity) (m : CandW2Mgr) (g : Net CandW2Cell) :
    (attachPinMgr k orient m g).nextId = g.nextId + 1 := by
  unfold attachPinMgr Net.nextId
  dsimp only
  change max (g.nextId + 1) g.nextId = g.nextId + 1
  omega

theorem rhsBounded_attachPinMgr {arity k : Nat} (hk : k < arity) (orient : Polarity)
    (m : CandW2Mgr) {g : Net CandW2Cell} (hb : RhsBounded arity g) :
    RhsBounded arity (attachPinMgr k orient m g) := by
  intro u v huv
  rw [nextId_attachPinMgr]
  simp only [attachPinMgr, List.mem_cons, List.mem_map] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨⟨x, y⟩, hxy, heq⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro n s h; cases h; omega
    · intro n s h; cases h
    · intro p h; cases h
    · intro p h; cases h; exact hk
  · cases heq
    obtain ⟨hxP, hyP, hxPin, hyPin⟩ := hb x y hxy
    have hRep : ∀ z, (∀ n s, z = .port n s → n < g.nextId) → (∀ p, z = .pin p → p < arity) →
        (∀ n s, replacePin k g.nextId z = .port n s → n < g.nextId + 1) ∧
        (∀ p, replacePin k g.nextId z = .pin p → p < arity) := by
      intro z hzP hzPin
      cases z with
      | port n s =>
        refine ⟨(fun n' s' h => by cases h; have := hzP n s rfl; omega), (fun p h => by cases h)⟩
      | pin idx =>
        by_cases hidx : idx = k
        · subst hidx
          simp only [replacePin, beq_self_eq_true, ↓reduceIte]
          exact ⟨(fun n s h => by cases h; omega), (fun p h => by cases h)⟩
        · simp only [replacePin, beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(fun n s h => by cases h), (fun p h => by cases h; exact hzPin idx rfl)⟩
    obtain ⟨h1, h3⟩ := hRep x hxP hxPin
    obtain ⟨h2, h4⟩ := hRep y hyP hyPin
    exact ⟨h1, h2, h3, h4⟩

theorem rhsBounded_optAttachPinMgr {arity k : Nat} (hk : k < arity) (orient : Polarity)
    (om : Option CandW2Mgr) {g : Net CandW2Cell} (hb : RhsBounded arity g) :
    RhsBounded arity (optAttachPinMgr k orient om g) := by
  cases om with
  | none => exact hb
  | some m => exact rhsBounded_attachPinMgr hk orient m hb

theorem coreNodes_attachPinMgr (k : Nat) (orient : Polarity) (m : CandW2Mgr) (g : Net CandW2Cell) :
    coreNodes (attachPinMgr k orient m g) = coreNodes g := by
  simp [attachPinMgr, coreNodes]

theorem coreNodes_optAttachPinMgr (k : Nat) (orient : Polarity) (om : Option CandW2Mgr)
    (g : Net CandW2Cell) :
    coreNodes (optAttachPinMgr k orient om g) = coreNodes g := by
  cases om with
  | none => rfl
  | some m => exact coreNodes_attachPinMgr k orient m g

theorem coreNodes_decorateCommitRhs (tagA tagB : Tag) (same : Bool) (rA rB : CandW2Record)
    (base : Net Tag) :
    coreNodes (decorateCommitRhs tagA tagB same rA rB base) = base.nodes := by
  have hMap : coreNodes (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))) =
      base.nodes := by
    rcases base with ⟨ns, ws⟩
    unfold coreNodes Net.mapLabels
    dsimp only
    induction ns with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨i, t⟩; simp [ih]
  unfold decorateCommitRhs
  cases tagA <;> cases tagB <;> simp only [coreNodes_optAttachPinMgr, hMap]
  cases same <;> simp only [Bool.false_eq_true, ↓reduceIte, coreNodes_optAttachPinMgr, hMap]

theorem attachPinMgr_mem_managerIds (k : Nat) (orient : Polarity) (m : CandW2Mgr)
    (g : Net CandW2Cell) (x : Nat) :
    x ∈ managerIds (attachPinMgr k orient m g) ↔ x = g.nextId ∨ x ∈ managerIds g := by
  simp [attachPinMgr, managerIds]

theorem pin_lt_of_wf {α : Type} {sig : Signature α} {boundary : List Polarity} {g : Net α}
    (wf : g.WellFormed sig boundary) {e : Endpoint} (he : e ∈ ends g.wires) {p : Nat}
    (hp : e = .pin p) : p < boundary.length := by
  subst hp
  have hMem := (ContractInventory.declared_ends wf).mem_iff.mp he
  rw [ContractInventory.keys] at hMem
  rcases List.mem_append.mp hMem with hpin | hport
  · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hpin
    cases heq
    exact List.mem_range.mp hq
  · obtain ⟨⟨_, _⟩, _, h1⟩ := List.mem_flatMap.mp hport
    obtain ⟨_, _, h2⟩ := List.mem_map.mp h1
    cases h2

theorem nextId_mapLabels {α β : Type} (f : α → β) (g : Net α) :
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

theorem rhsBounded_of_validRHS {tagA tagB : Tag} {rA rB : CandW2Record} {base : Net Tag}
    (hv : ValidRHS nativeSignature tagA tagB base) :
    RhsBounded (tagA.aux.length + tagB.aux.length)
      (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell))) := by
  have hNext := nextId_mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell)) base
  have hLen : (rhsBoundary nativeSignature tagA tagB).length = tagA.aux.length + tagB.aux.length := by
    simp [rhsBoundary, nativeSignature, List.length_append, List.length_map]
  intro u v huv
  rw [hNext]
  have huv' : (u, v) ∈ base.wires := huv
  have huE : u ∈ ends base.wires := List.mem_flatMap.mpr ⟨(u, v), huv', by simp⟩
  have hvE : v ∈ ends base.wires := List.mem_flatMap.mpr ⟨(u, v), huv', by simp⟩
  refine ⟨fun n s h => wire_end_lt_nextId hv huE h,
          fun n s h => wire_end_lt_nextId hv hvE h,
          fun p h => hLen ▸ pin_lt_of_wf hv huE h,
          fun p h => hLen ▸ pin_lt_of_wf hv hvE h⟩

/-- **Single-Step Pin-Manager Erasure Invariance**:
    Attaching a pin manager (`attachPinMgr k orient m g₁`) preserves exact `Walk` connectivity
    between all `.outer` endpoints in `combinedLinks`! -/
theorem attachPinMgr_combinedLinks_walk_iff
    {raw : Net CandW2Cell} {boundary : List Polarity}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) boundary)
    {i j : Nat} {a b : CandW2Cell}
    (active : ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j a b)
    (k : Nat) (orient : Polarity) (m : CandW2Mgr) (g₁ : Net CandW2Cell)
    (hk : k < ((cellSignature CandW2Record CandW2Mgr).aux a).length +
              ((cellSignature CandW2Record CandW2Mgr).aux b).length)
    (hb : RhsBounded (((cellSignature CandW2Record CandW2Mgr).aux a).length +
                      ((cellSignature CandW2Record CandW2Mgr).aux b).length) g₁)
    (u v : Endpoint) :
    Walk (combinedLinks raw (attachPinMgr k orient m g₁) i j a b) (.outer u) (.outer v) ↔
    Walk (combinedLinks raw g₁ i j a b) (.outer u) (.outer v) := by
  let sig := cellSignature CandW2Record CandW2Mgr
  let arity := (sig.aux a).length + (sig.aux b).length
  let g₂ := attachPinMgr k orient m g₁
  let fid := g₁.nextId
  let raw₁' := contract sig raw i j a b g₁
  let raw₂' := contract sig raw i j a b g₂
  have hFidMgr : raw.nextId + fid ∈ managerIds raw₂' := by
    rw [mem_managerIds_contract]
    exact .inr ⟨fid, rfl, (attachPinMgr_mem_managerIds k orient m g₁ fid).mpr (.inl rfl)⟩
  have hMgrOld : ∀ n < raw.nextId, n ∈ managerIds raw₂' ↔ n ∈ managerIds raw₁' := by
    intro n hn
    rw [mem_managerIds_contract, mem_managerIds_contract]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨p, hp, _⟩)
      · exact .inl ⟨h1, h2, h3⟩
      · omega
    · rintro (⟨h1, h2, h3⟩ | ⟨p, hp, _⟩)
      · exact .inl ⟨h1, h2, h3⟩
      · omega
  have hMgrNew : ∀ n < fid, raw.nextId + n ∈ managerIds raw₂' ↔ raw.nextId + n ∈ managerIds raw₁' := by
    intro n hn
    rw [mem_managerIds_contract, mem_managerIds_contract]
    constructor
    · rintro (⟨_, _, hm⟩ | ⟨p, hp, hm⟩)
      · have := mem_managerIds_lt_nextId hm; omega
      · have hpEq : p = n := by omega
        rw [hpEq] at hm
        rcases (attachPinMgr_mem_managerIds k orient m g₁ n).mp hm with hEq | hOld
        · omega
        · exact .inr ⟨n, rfl, hOld⟩
    · rintro (⟨_, _, hm⟩ | ⟨p, hp, hm⟩)
      · have := mem_managerIds_lt_nextId hm; omega
      · have hpEq : p = n := by omega
        rw [hpEq] at hm
        exact .inr ⟨n, rfl, (attachPinMgr_mem_managerIds k orient m g₁ n).mpr (.inr hm)⟩
  have hShiftOld : ∀ e ∈ ends raw.wires, ∀ j0,
      oldEnd i j (sig.aux a).length e = some j0 →
      shiftEraseJoint raw₂' arity j0 = shiftEraseJoint raw₁' arity j0 ∧
      shiftEraseJoint raw₂' arity j0 ≠ .socket (arity + (raw.nextId + fid)) := by
    intro e he j0 hj0
    cases e with
    | pin p =>
      cases hj0
      exact ⟨rfl, by simp [shiftEraseJoint]⟩
    | port n s =>
      by_cases hni : n = i
      · subst hni
        have hsl := wire_port_slot_le wf active.2.1 he
        cases s with
        | zero => simp [oldEnd] at hj0
        | succ s' =>
          have hne0 : (s' + 1 == 0) = false := by simp
          simp only [oldEnd, beq_self_eq_true, ↓reduceIte, hne0, Bool.false_eq_true, Option.some.injEq] at hj0
          subst hj0
          refine ⟨rfl, ?_⟩
          simp only [shiftEraseJoint, ne_eq, Joint.socket.injEq]
          dsimp only [arity, sig]; omega
      · by_cases hnj : n = j
        · subst hnj
          have hsl := wire_port_slot_le wf active.2.2.1 he
          cases s with
          | zero => simp [oldEnd, hni] at hj0
          | succ s' =>
            have hne0 : (s' + 1 == 0) = false := by simp
            simp only [oldEnd, beq_false_of_ne hni, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte, hne0, Option.some.injEq] at hj0
            subst hj0
            refine ⟨rfl, ?_⟩
            simp only [shiftEraseJoint, ne_eq, Joint.socket.injEq]
            dsimp only [arity, sig]; omega
        · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq] at hj0
          subst hj0
          have hlt := wire_end_lt_nextId wf he rfl
          refine ⟨by simp only [shiftEraseJoint, hMgrOld n hlt], ?_⟩
          by_cases hm : n ∈ managerIds raw₂'
          · simp only [shiftEraseJoint, hm, ↓reduceIte, ne_eq, Joint.socket.injEq]; omega
          · simp only [shiftEraseJoint, hm, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
  constructor
  · -- Forward: combinedLinks raw g₂ → combinedLinks raw g₁
    intro hwalk
    let phi : Joint → Joint := fun x =>
      if x = .socket (arity + (raw.nextId + fid)) then .socket k else x
    have hMapNew : ∀ z, (∀ n s, z = .port n s → n < fid) → (∀ p, z = .pin p → p < arity) →
        phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId (replacePin k fid z))) =
          shiftEraseJoint raw₁' arity (newEnd raw.nextId z) := by
      intro z hzP hzPin
      cases z with
      | pin idx =>
        by_cases hidx : idx = k
        · subst hidx
          simp only [replacePin, beq_self_eq_true, ↓reduceIte, newEnd, shiftEraseJoint,
            hFidMgr, phi]
        · have hlt := hzPin idx rfl
          have hne : Joint.socket idx ≠ .socket (arity + (raw.nextId + fid)) := by
            intro h; cases h; omega
          simp only [replacePin, beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte,
            newEnd, shiftEraseJoint, phi, hne]
      | port n s =>
        have hlt := hzP n s rfl
        simp only [replacePin, newEnd, shiftEraseJoint, hMgrNew n hlt]
        by_cases hm : raw.nextId + n ∈ managerIds raw₁'
        · have hne : Joint.socket (arity + (raw.nextId + n)) ≠ .socket (arity + (raw.nextId + fid)) := by
            intro h; have := Joint.socket.inj h; omega
          simp only [hm, ↓reduceIte, phi, hne]
        · simp only [hm, ↓reduceIte, phi, reduceCtorEq]
    have hRes := hwalk.map phi (ys := combinedLinks raw g₁ i j a b) (fun x y hxy => by
      obtain ⟨⟨jx, jy⟩, hst, heq⟩ := List.mem_map.mp hxy
      cases heq
      rcases List.mem_append.mp hst with hfr | hpa
      · obtain ⟨⟨ex, ey⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
        obtain ⟨hx, hy⟩ := both_eq_some_iff.mp hboth
        have hxE : ex ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
        have hyE : ey ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
        obtain ⟨hxEq, hxNe⟩ := hShiftOld ex hxE jx hx
        obtain ⟨hyEq, hyNe⟩ := hShiftOld ey hyE jy hy
        have hpx : phi (shiftEraseJoint raw₂' arity jx) = shiftEraseJoint raw₁' arity jx := by
          dsimp only [phi]; rw [if_neg hxNe, hxEq]
        have hpy : phi (shiftEraseJoint raw₂' arity jy) = shiftEraseJoint raw₁' arity jy := by
          dsimp only [phi]; rw [if_neg hyNe, hyEq]
        change Walk _ (phi (shiftEraseJoint raw₂' arity jx)) (phi (shiftEraseJoint raw₂' arity jy))
        rw [hpx, hpy]
        exact walk_combinedLinks_of_staged (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(ex, ey), hw, hboth⟩))
      · obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
        cases hpEq
        change Walk _ (phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId px)))
                      (phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId py)))
        simp only [attachPinMgr, List.mem_cons, List.mem_map] at hpw
        rcases hpw with ⟨rfl, rfl⟩ | ⟨⟨ox, oy⟩, how, hoeq⟩
        · have hneK : Joint.socket k ≠ .socket (arity + (raw.nextId + fid)) := by
            intro h; have := Joint.socket.inj h; dsimp only [arity, sig] at this; omega
          change Walk _ (phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId (.port fid 0))))
                        (phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId (.pin k))))
          simp only [newEnd, shiftEraseJoint, hFidMgr, ↓reduceIte, phi, hneK]
          exact .refl _
        · cases hoeq
          obtain ⟨hoxP, hoyP, hoxPin, hoyPin⟩ := hb ox oy how
          change Walk _ (phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId (replacePin k fid ox))))
                        (phi (shiftEraseJoint raw₂' arity (newEnd raw.nextId (replacePin k fid oy))))
          rw [hMapNew ox hoxP hoxPin, hMapNew oy hoyP hoyPin]
          exact walk_combinedLinks_of_staged
            (List.mem_append_right _ (List.mem_map.mpr ⟨(ox, oy), how, rfl⟩)))
    simpa [phi] using hRes
  · -- Backward: combinedLinks raw g₁ → combinedLinks raw g₂
    intro hwalk
    have hBridgeEdge : Walk (combinedLinks raw g₂ i j a b)
        (.socket (arity + (raw.nextId + fid))) (.socket k) := by
      have hIn : (newEnd raw.nextId (.port fid 0), newEnd raw.nextId (.pin k)) ∈
          staged sig raw i j a g₂ :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(.port fid 0, .pin k), List.mem_cons_self, rfl⟩)
      have e := walk_combinedLinks_of_staged (b := b) hIn
      change Walk _ (shiftEraseJoint raw₂' arity _) (shiftEraseJoint raw₂' arity _) at e
      simpa [newEnd, shiftEraseJoint, hFidMgr] using e
    have hBridge : ∀ z, (∀ n s, z = .port n s → n < fid) →
        Walk (combinedLinks raw g₂ i j a b)
          (shiftEraseJoint raw₁' arity (newEnd raw.nextId z))
          (shiftEraseJoint raw₂' arity (newEnd raw.nextId (replacePin k fid z))) := by
      intro z hzP
      cases z with
      | pin idx =>
        by_cases hidx : idx = k
        · subst hidx
          simpa [replacePin, newEnd, shiftEraseJoint, hFidMgr] using hBridgeEdge.symm
        · simp only [replacePin, beq_false_of_ne hidx, Bool.false_eq_true, ↓reduceIte,
            newEnd, shiftEraseJoint]
          exact .refl _
      | port n s =>
        have hlt := hzP n s rfl
        simp only [replacePin, newEnd, shiftEraseJoint, hMgrNew n hlt]
        exact .refl _
    have hRes := hwalk.map id (ys := combinedLinks raw g₂ i j a b) (fun x y hxy => by
      obtain ⟨⟨jx, jy⟩, hst, heq⟩ := List.mem_map.mp hxy
      cases heq
      rcases List.mem_append.mp hst with hfr | hpa
      · obtain ⟨⟨ex, ey⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
        obtain ⟨hx, hy⟩ := both_eq_some_iff.mp hboth
        have hxE : ex ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
        have hyE : ey ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
        obtain ⟨hxEq, _⟩ := hShiftOld ex hxE jx hx
        obtain ⟨hyEq, _⟩ := hShiftOld ey hyE jy hy
        change Walk _ (shiftEraseJoint raw₁' arity jx) (shiftEraseJoint raw₁' arity jy)
        rw [← hxEq, ← hyEq]
        exact walk_combinedLinks_of_staged
          (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(ex, ey), hw, hboth⟩))
      · obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
        cases hpEq
        obtain ⟨hpxP, hpyP, _, _⟩ := hb px py hpw
        have hEdge : Walk (combinedLinks raw g₂ i j a b)
            (shiftEraseJoint raw₂' arity (newEnd raw.nextId (replacePin k fid px)))
            (shiftEraseJoint raw₂' arity (newEnd raw.nextId (replacePin k fid py))) :=
          walk_combinedLinks_of_staged (List.mem_append_right _ (List.mem_map.mpr
            ⟨(replacePin k fid px, replacePin k fid py),
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(px, py), hpw, rfl⟩), rfl⟩))
        exact (hBridge px hpxP).trans (hEdge.trans (hBridge py hpyP).symm))
    simpa using hRes

theorem optAttachPinMgr_combinedLinks_walk_iff
    {raw : Net CandW2Cell} {boundary : List Polarity}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) boundary)
    {i j : Nat} {a b : CandW2Cell}
    (active : ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j a b)
    (k : Nat) (orient : Polarity) (om : Option CandW2Mgr) (g₁ : Net CandW2Cell)
    (hk : k < ((cellSignature CandW2Record CandW2Mgr).aux a).length +
              ((cellSignature CandW2Record CandW2Mgr).aux b).length)
    (hb : RhsBounded (((cellSignature CandW2Record CandW2Mgr).aux a).length +
                      ((cellSignature CandW2Record CandW2Mgr).aux b).length) g₁)
    (u v : Endpoint) :
    Walk (combinedLinks raw (optAttachPinMgr k orient om g₁) i j a b) (.outer u) (.outer v) ↔
    Walk (combinedLinks raw g₁ i j a b) (.outer u) (.outer v) := by
  cases om with
  | none => exact Iff.rfl
  | some m => exact attachPinMgr_combinedLinks_walk_iff wf active k orient m g₁ hk hb u v

/-- **Full `decorateCommitRhs` Erasure Invariance**:
    For ALL 25 commit interactions (`C1–C26`) and ALL arbitrary `rA.acc0/acc1, rB.acc0/acc1 : Bool`,
    peeling all 0–4 pin managers in `decorateCommitRhs` preserves exact `Walk` connectivity! -/
theorem decorateCommitRhs_combinedLinks_walk_iff
    {raw : Net CandW2Cell} {boundary : List Polarity}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) boundary)
    {i j : Nat} {tagA tagB : Tag} {rA rB : CandW2Record}
    (active : ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB))
    (same : Bool) {base : Net Tag} (hv : ValidRHS nativeSignature tagA tagB base)
    (u v : Endpoint) :
    Walk (combinedLinks raw (decorateCommitRhs tagA tagB same rA rB base) i j (.core tagA rA) (.core tagB rB))
      (.outer u) (.outer v) ↔
    Walk (combinedLinks raw (base.mapLabels (fun t => (Cell.core t (childCoreRecord rA rB t) : CandW2Cell)))
      i j (.core tagA rA) (.core tagB rB)) (.outer u) (.outer v) := by
  have hb0 := rhsBounded_of_validRHS (rA := rA) (rB := rB) hv
  have hpa : tagA.principal = .pos := active.2.2.2.1
  have hnb : tagB.principal = .neg := active.2.2.2.2.1
  unfold decorateCommitRhs
  cases tagA <;> cases hpa <;> cases tagB <;> cases hnb
  all_goals dsimp only []
  all_goals try exact Iff.rfl
  all_goals (try cases same)
  all_goals try simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat rw [optAttachPinMgr_combinedLinks_walk_iff wf active]
  all_goals
    dsimp only [cellSignature]
    first
    | exact Iff.rfl
    | decide
    | repeat (first | exact hb0 | apply rhsBounded_optAttachPinMgr (by decide))

/-! ### 4.3c Main Commit Erasure Theorem (`candW2_commit_eraseManagers`, ALL C1–C26!) -/

theorem eraseManagers_nextId_le {R M : Type} (g : Net (Cell R M)) :
    (eraseManagers g).nextId ≤ g.nextId := by
  rcases g with ⟨ns, ws⟩
  unfold eraseManagers coreNodes Net.nextId
  dsimp only
  induction ns with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    cases c with
    | core tag r =>
      simp only [List.filterMap_cons]
      change max (i + 1) _ ≤ max (i + 1) _
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
    | manager s m =>
      simp only [List.filterMap_cons]
      change _ ≤ max (i + 1) _
      exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem eraseManagers_active_core {R M : Type} {raw : Net (Cell R M)} {boundary : List Polarity}
    (wf : raw.WellFormed (cellSignature R M) boundary)
    {i j : Nat} {tagA tagB : Tag} {rA rB : R}
    (active : ActiveAt (cellSignature R M) raw i j (.core tagA rA) (.core tagB rB)) :
    ActiveAt nativeSignature (eraseManagers raw) i j tagA tagB := by
  have ndRaw : (raw.nodes.map Prod.fst).Nodup := by
    unfold Net.WellFormed Net.wellFormedB at wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at wf; exact wf.1.1.1
  have hiMem : (i, tagA) ∈ (eraseManagers raw).nodes :=
    List.mem_filterMap.mpr ⟨(i, .core tagA rA), active.2.1, rfl⟩
  have hjMem : (j, tagB) ∈ (eraseManagers raw).nodes :=
    List.mem_filterMap.mpr ⟨(j, .core tagB rB), active.2.2.1, rfl⟩
  have hiE := eraseEnd_of_core ndRaw active.2.1 0
  have hjE := eraseEnd_of_core ndRaw active.2.2.1 0
  have hWalk : Walk (eraseLinks raw) (.outer (.port i 0)) (.outer (.port j 0)) := by
    rcases active.2.2.2.2.2 with h1 | h2
    · rw [← hiE, ← hjE]; exact Walk.edge (List.mem_map.mpr ⟨_, h1, rfl⟩)
    · rw [← hiE, ← hjE]; exact (Walk.edge (List.mem_map.mpr ⟨_, h2, rfl⟩)).symm
  have hWire : (eraseManagers raw).HasWire (.port i 0) (.port j 0) :=
    (eraseManagers_hasWire_iff wf _ _).mpr ⟨fun h => active.1 (by cases h; rfl), hWalk⟩
  exact ⟨active.1, hiMem, hjMem, active.2.2.2.1, active.2.2.2.2.1, hWire⟩

theorem walk_eraseLinks_avoids_active_prin {R M : Type} {raw : Net (Cell R M)}
    {boundary : List Polarity} (wf : raw.WellFormed (cellSignature R M) boundary)
    {i j : Nat} {tagA tagB : Tag} {rA rB : R}
    (active : ActiveAt (cellSignature R M) raw i j (.core tagA rA) (.core tagB rB))
    {x y : Joint}
    (hx : x ≠ .outer (.port i 0) ∧ x ≠ .outer (.port j 0))
    (w : Walk (eraseLinks raw) x y) :
    Walk (raw.wires.filterMap fun (u, v) =>
      if u = .port i 0 ∨ u = .port j 0 ∨ v = .port i 0 ∨ v = .port j 0 then none
      else some (eraseEnd raw u, eraseEnd raw v)) x y := by
  have ndRaw : (raw.nodes.map Prod.fst).Nodup := by
    unfold Net.WellFormed Net.wellFormedB at wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at wf; exact wf.1.1.1
  have hiE := eraseEnd_of_core ndRaw active.2.1 0
  have hjE := eraseEnd_of_core ndRaw active.2.2.1 0
  have hPrin := active.2.2.2.2.2
  have hNoOther : ∀ u v, (u, v) ∈ raw.wires →
      (u = .port i 0 ∧ v = .port j 0) ∨ (u = .port j 0 ∧ v = .port i 0) ∨
      (u ≠ .port i 0 ∧ u ≠ .port j 0 ∧ v ≠ .port i 0 ∧ v ≠ .port j 0) := by
    intro u v huv
    by_cases hui : u = .port i 0
    · subst hui; left; exact ⟨rfl, unique_mate_of_wf wf (.inl huv) hPrin⟩
    · by_cases huj : u = .port j 0
      · subst huj; right; left; exact ⟨rfl, unique_mate_of_wf wf (.inl huv) hPrin.symm⟩
      · by_cases hvi : v = .port i 0
        · subst hvi; exact (huj (unique_mate_of_wf wf (.inr huv) hPrin)).elim
        · by_cases hvj : v = .port j 0
          · subst hvj; exact (hui (unique_mate_of_wf wf (.inr huv) hPrin.symm)).elim
          · exact .inr (.inr ⟨hui, huj, hvi, hvj⟩)
  let Safe : Joint → Prop := fun z => z ≠ .outer (.port i 0) ∧ z ≠ .outer (.port j 0)
  let filtLinks := raw.wires.filterMap fun (u, v) =>
    if u = .port i 0 ∨ u = .port j 0 ∨ v = .port i 0 ∨ v = .port j 0 then none
    else some (eraseEnd raw u, eraseEnd raw v)
  have hEraseEqI : ∀ z, eraseEnd raw z = .outer (.port i 0) → z = .port i 0 := by
    intro z hz
    cases z with
    | pin _ => simp [eraseEnd] at hz
    | port n s =>
      by_cases hm : n ∈ managerIds raw
      · simp [eraseEnd, hm] at hz
      · simp [eraseEnd, hm] at hz; rcases hz with ⟨rfl, rfl⟩; rfl
  have hEraseEqJ : ∀ z, eraseEnd raw z = .outer (.port j 0) → z = .port j 0 := by
    intro z hz
    cases z with
    | pin _ => simp [eraseEnd] at hz
    | port n s =>
      by_cases hm : n ∈ managerIds raw
      · simp [eraseEnd, hm] at hz
      · simp [eraseEnd, hm] at hz; rcases hz with ⟨rfl, rfl⟩; rfl
  have hBoth : ∀ {a b}, Walk (eraseLinks raw) a b →
      (Safe a ↔ Safe b) ∧ (Safe a → Walk filtLinks a b) := by
    intro a b w0
    induction w0 with
    | refl a => exact ⟨Iff.rfl, fun _ => .refl a⟩
    | @edge a b hab =>
      obtain ⟨⟨u, v⟩, huv, heq⟩ := List.mem_map.mp hab
      rcases Prod.mk.injEq .. |>.mp heq with ⟨hu, hv⟩
      rcases hNoOther u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hSafe
      · rw [hiE] at hu; rw [hjE] at hv; subst hu; subst hv
        exact ⟨⟨fun h => (h.1 rfl).elim, fun h => (h.2 rfl).elim⟩, fun h => (h.1 rfl).elim⟩
      · rw [hjE] at hu; rw [hiE] at hv; subst hu; subst hv
        exact ⟨⟨fun h => (h.2 rfl).elim, fun h => (h.1 rfl).elim⟩, fun h => (h.2 rfl).elim⟩
      · have hSa : Safe a := ⟨fun h => hSafe.1 (hEraseEqI u (hu.trans h)),
                              fun h => hSafe.2.1 (hEraseEqJ u (hu.trans h))⟩
        have hSb : Safe b := ⟨fun h => hSafe.2.2.1 (hEraseEqI v (hv.trans h)),
                              fun h => hSafe.2.2.2 (hEraseEqJ v (hv.trans h))⟩
        have hCond : ¬ (u = .port i 0 ∨ u = .port j 0 ∨ v = .port i 0 ∨ v = .port j 0) := by
          rintro (h | h | h | h)
          · exact hSafe.1 h
          · exact hSafe.2.1 h
          · exact hSafe.2.2.1 h
          · exact hSafe.2.2.2 h
        have hIn : (a, b) ∈ filtLinks :=
          List.mem_filterMap.mpr ⟨(u, v), huv, by simp [hCond, hu, hv]⟩
        exact ⟨⟨fun _ => hSb, fun _ => hSa⟩, fun _ => .edge hIn⟩
    | symm _ ih =>
      exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.mpr h)).symm⟩
    | trans _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun h => (ih1.2 h).trans (ih2.2 (ih1.1.mp h))⟩
  exact (hBoth w).2 hx

/-- **UNCONDITIONAL COMMIT MANAGER-ERASURE THEOREM (`candW2_commit_eraseManagers`)**:
    For ALL 25 commit rules (`C1–C26`), ANY well-formed net `raw` with arbitrary `afL/afR/afE`
    managers and arbitrary `rA.acc0/acc1, rB.acc0/acc1 : Bool`, erasing managers after a commit
    contraction yields the EXACT `graphOf` of the corresponding native contraction on
    `eraseManagers raw`! -/
theorem candW2_commit_eraseManagers {raw : Net CandW2Cell} {boundary : List Polarity}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) boundary)
    {i j : Nat} {tagA tagB : Tag} {rA rB : CandW2Record}
    {patch : Patch CandW2Record CandW2Mgr} {base : Net Tag}
    (active : ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB))
    (hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB = some base)
    (choice : candW2Rule (.core tagA rA) (.core tagB rB) = some patch) :
    let raw' := contract (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB) patch.rhs
    let base' := contract nativeSignature (eraseManagers raw) i j tagA tagB base
    graphOf (eraseManagers raw') = graphOf base' := by
  let sig := cellSignature CandW2Record CandW2Mgr
  have hpa : tagA.principal = .pos := active.2.2.2.1
  have hnb : tagB.principal = .neg := active.2.2.2.2.1
  have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
  have hPatchEq : patch = ⟨decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base,
      some (actionOf tagA tagB (candW2PairingBit rA rB))⟩ := by
    unfold candW2Rule at choice
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat, Option.some.injEq] at choice
    exact choice.symm
  have typed : ValidRHS sig (.core tagA rA) (.core tagB rB) patch.rhs :=
    candW2Rule_typed _ _ _ choice
  have hvBase : ValidRHS nativeSignature tagA tagB base := nativeRhs_valid tagA tagB _ base hnat
  have wfE : (eraseManagers raw).WellFormed nativeSignature boundary :=
    eraseManagers_wellFormed wf
  have actE : ActiveAt nativeSignature (eraseManagers raw) i j tagA tagB :=
    eraseManagers_active_core wf active
  have wf' : (contract sig raw i j (.core tagA rA) (.core tagB rB) patch.rhs).WellFormed sig boundary :=
    contract_wellFormed wf active typed
  have wfE' : (eraseManagers (contract sig raw i j (.core tagA rA) (.core tagB rB) patch.rhs)).WellFormed
      nativeSignature boundary := eraseManagers_wellFormed wf'
  have wfBase' : (contract nativeSignature (eraseManagers raw) i j tagA tagB base).WellFormed
      nativeSignature boundary := contract_wellFormed wfE actE hvBase
  have ndRaw : (raw.nodes.map Prod.fst).Nodup := by
    unfold Net.WellFormed Net.wellFormedB at wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at wf; exact wf.1.1.1
  let raw' := contract sig raw i j (.core tagA rA) (.core tagB rB) patch.rhs
  let base' := contract nativeSignature (eraseManagers raw) i j tagA tagB base
  let b₂ := (eraseManagers raw).nextId
  let b₁ := raw.nextId
  let M := base.nextId
  have hbLe : b₂ ≤ b₁ := eraseManagers_nextId_le raw
  let f := blockShift b₂ b₁ M
  let inv := blockUnshift b₂ b₁ M
  have hInvL : ∀ x, inv (f x) = x := blockUnshift_shift hbLe
  have hInvR : ∀ x, f (inv x) = x := blockShift_unshift hbLe
  let nm : RepresentativeFire.Names := ⟨f, inv, hInvL, hInvR⟩
  have hCoreNodesPerm : ((base'.renameNodes f).nodes).Perm (eraseManagers raw').nodes := by
    change ((base'.nodes.map (fun (n, t) => (f n, t)))).Perm (coreNodes raw')
    rw [coreNodes_contract, hPatchEq]
    dsimp only [Patch.rhs]
    rw [coreNodes_decorateCommitRhs]
    change (((eraseManagers raw).nodes.filter (fun (p : Nat × Tag) => p.1 != i && p.1 != j) ++
              base.nodes.map (fun (p : Nat × Tag) => (b₂ + p.1, p.2))).map (fun (p : Nat × Tag) => (f p.1, p.2))).Perm
           ((coreNodes raw).filter (fun (p : Nat × Tag) => p.1 != i && p.1 != j) ++
              base.nodes.map (fun (p : Nat × Tag) => (b₁ + p.1, p.2)))
    rw [List.map_append, List.map_map]
    have hLeft : ((eraseManagers raw).nodes.filter (fun (p : Nat × Tag) => p.1 != i && p.1 != j)).map
        (fun (p : Nat × Tag) => (f p.1, p.2)) = (coreNodes raw).filter (fun (p : Nat × Tag) => p.1 != i && p.1 != j) := by
      refine (List.map_congr_left (g := (id : Nat × Tag → Nat × Tag)) fun ⟨n, t⟩ hmem => ?_).trans (List.map_id _)
      have hIn := (List.mem_filter.mp hmem).1
      have hlt : n < b₂ := (eraseManagers raw).lt_nextId_of_mem hIn
      simp only [id, Prod.mk.injEq, and_true]
      exact blockShift_lt hlt
    have hRight : (base.nodes.map ((fun (p : Nat × Tag) => (f p.1, p.2)) ∘ (fun (p : Nat × Tag) => (b₂ + p.1, p.2)))) =
        base.nodes.map (fun (p : Nat × Tag) => (b₁ + p.1, p.2)) := by
      refine List.map_congr_left fun ⟨k, t⟩ hmem => ?_
      have hlt : k < M := base.lt_nextId_of_mem hmem
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      exact blockShift_add hbLe hlt
    rw [hLeft, hRight]
  suffices hEq : graphOf base' = graphOf (eraseManagers raw') from hEq.symm
  refine graphOf_eq_of_names nm wfBase' wfE' hCoreNodesPerm (fun u v => ?_)
  have hEpInj : Function.Injective (renameEndpoint f) := by
    intro x y hxy
    have hfInj : Function.Injective f := fun a b e => by simpa [hInvL] using congrArg inv e
    cases x <;> cases y <;> simp_all [renameEndpoint]
    exact hfInj hxy.1
  have hEpLR : ∀ e, renameEndpoint inv (renameEndpoint f e) = e := by
    intro e; cases e <;> simp [renameEndpoint, hInvL]
  rw [ContractWirePath.hasWire_iff wfE actE hvBase,
      eraseManagers_contract_hasWire_iff wf active typed]
  have hNeIff : u ≠ v ↔ renameEndpoint f u ≠ renameEndpoint f v :=
    ⟨fun h e => h (hEpInj e), fun h e => h (congrArg _ e)⟩
  rw [hNeIff]
  refine and_congr_right fun _ => ?_
  -- Peel `decorateCommitRhs` down to `g0 = base.mapLabels (.core ...)`!
  let g0 : Net CandW2Cell := base.mapLabels (fun t => .core t (childCoreRecord rA rB t))
  rw [hPatchEq]
  dsimp only [Patch.rhs]
  rw [decorateCommitRhs_combinedLinks_walk_iff wf active _ hvBase (renameEndpoint f u) (renameEndpoint f v)]
  let kA := tagA.aux.length
  let kB := tagB.aux.length
  let arity := kA + kB
  let g0' := contract sig raw i j (.core tagA rA) (.core tagB rB) g0
  have hNoMgrG0 : ∀ n, n ∉ managerIds g0 := by
    intro n hm
    obtain ⟨⟨p, c⟩, hp, hc⟩ := List.mem_filterMap.mp hm
    obtain ⟨⟨_, _⟩, _, heq⟩ := List.mem_map.mp hp
    cases heq; simp at hc
  have hMgrG0' : ∀ n, n ∈ managerIds g0' ↔ n ≠ i ∧ n ≠ j ∧ n ∈ managerIds raw := by
    intro n
    rw [mem_managerIds_contract]
    constructor
    · rintro (h | ⟨k, _, hm⟩)
      · exact h
      · exact (hNoMgrG0 k hm).elim
    · exact .inl
  have hNotMgrOfCore : ∀ {n tag r}, (n, Cell.core tag r) ∈ raw.nodes → n ∉ managerIds raw := by
    intro n tag r hCore hm
    have hE := eraseEnd_of_core ndRaw hCore 0
    simp [eraseEnd, hm] at hE
  have hiNotMgr : i ∉ managerIds raw := hNotMgrOfCore active.2.1
  have hjNotMgr : j ∉ managerIds raw := hNotMgrOfCore active.2.2.1
  have hShNew : ∀ px, shiftEraseJoint g0' arity (newEnd b₁ px) = newEnd b₁ px := by
    intro px
    cases px with
    | pin _ => rfl
    | port k s =>
      have hNot : b₁ + k ∉ managerIds g0' := by
        rw [hMgrG0']; rintro ⟨_, _, hm⟩
        have := mem_managerIds_lt_nextId hm; omega
      simp only [newEnd, shiftEraseJoint, hNot, ↓reduceIte]
  let S_base := staged nativeSignature (eraseManagers raw) i j tagA base
  let L_frame := (frame raw i j kA).map (fun (x, y) => (shiftEraseJoint g0' arity x, shiftEraseJoint g0' arity y))
  let L_patch := (ContractInventory.patch b₁ g0).map (fun (x, y) => (shiftEraseJoint g0' arity x, shiftEraseJoint g0' arity y))
  have hCombEq : combinedLinks raw g0 i j (.core tagA rA) (.core tagB rB) = L_frame ++ L_patch := by
    unfold combinedLinks staged
    exact List.map_append
  rw [hCombEq]
  constructor
  · -- Forward: `Walk S_base (.outer u) (.outer v) → Walk (L_frame ++ L_patch) (.outer (f u)) (.outer (f v))`
    intro hwalk
    let mapF : Joint → Joint := fun x =>
      match x with
      | .outer e => .outer (renameEndpoint f e)
      | .socket k => .socket k
    have hMapRes := hwalk.map mapF (ys := L_frame ++ L_patch) (fun a' b' hab' => by
      rcases List.mem_append.mp hab' with hfr | hpa
      · obtain ⟨⟨ea, eb⟩, hwe, hboth⟩ := List.mem_filterMap.mp hfr
        obtain ⟨ha0, hb0⟩ := both_eq_some_iff.mp hboth
        have hBaseWalk : Walk (eraseLinks raw) (.outer ea) (.outer eb) :=
          ((eraseManagers_hasWire_iff wf ea eb).mp (.inl hwe)).2
        have heaNotPrin : ea ≠ .port i 0 ∧ ea ≠ .port j 0 := by
          constructor <;> (intro h; subst h; simp [oldEnd] at ha0)
        have hSafeWalk := walk_eraseLinks_avoids_active_prin wf active
          ⟨fun h => heaNotPrin.1 (by cases h; rfl), fun h => heaNotPrin.2 (by cases h; rfl)⟩ hBaseWalk
        let fromErase : Joint → Joint := fun x =>
          match x with
          | .socket m => .socket (arity + m)
          | .outer e => match oldEnd i j kA e with | some j0 => j0 | none => .outer e
        have hMapEnd : ∀ e ∈ ends raw.wires, e ≠ .port i 0 → e ≠ .port j 0 →
            ∃ j0, oldEnd i j kA e = some j0 ∧ fromErase (eraseEnd raw e) = shiftEraseJoint g0' arity j0 := by
          intro e he hnei hnej
          cases e with
          | pin p => exact ⟨.outer (.pin p), rfl, rfl⟩
          | port n s =>
            by_cases hni : n = i
            · subst hni
              cases s with
              | zero => exact (hnei rfl).elim
              | succ s' =>
                refine ⟨.socket s', by simp [oldEnd], ?_⟩
                simp [eraseEnd, hiNotMgr, fromErase, oldEnd, shiftEraseJoint]
            · by_cases hnj : n = j
              · subst hnj
                cases s with
                | zero => exact (hnej rfl).elim
                | succ s' =>
                  refine ⟨.socket (kA + s'), by simp [oldEnd, hni], ?_⟩
                  simp [eraseEnd, hjNotMgr, fromErase, oldEnd, hni, shiftEraseJoint]
              · refine ⟨.outer (.port n s), by simp [oldEnd, hni, hnj], ?_⟩
                by_cases hm : n ∈ managerIds raw
                · simp [eraseEnd, hm, fromErase, shiftEraseJoint, hMgrG0', hni, hnj]
                · simp [eraseEnd, hm, fromErase, oldEnd, hni, hnj, shiftEraseJoint, hMgrG0']
        have hFrameWalk := hSafeWalk.map fromErase (ys := L_frame ++ L_patch) (fun x y hxy => by
          obtain ⟨⟨ex, ey⟩, hw, hflt⟩ := List.mem_filterMap.mp hxy
          by_cases hIsPrin : ex = .port i 0 ∨ ex = .port j 0 ∨ ey = .port i 0 ∨ ey = .port j 0
          · simp [hIsPrin] at hflt
          · simp only [hIsPrin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hflt
            obtain ⟨hxEq, hyEq⟩ := hflt
            have hne1 : ex ≠ .port i 0 := fun h => hIsPrin (.inl h)
            have hne2 : ex ≠ .port j 0 := fun h => hIsPrin (.inr (.inl h))
            have hne3 : ey ≠ .port i 0 := fun h => hIsPrin (.inr (.inr (.inl h)))
            have hne4 : ey ≠ .port j 0 := fun h => hIsPrin (.inr (.inr (.inr h)))
            have hxE : ex ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
            have hyE : ey ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
            obtain ⟨jx, hjx, hfx⟩ := hMapEnd ex hxE hne1 hne2
            obtain ⟨jy, hjy, hfy⟩ := hMapEnd ey hyE hne3 hne4
            rw [← hxEq, ← hyEq, hfx, hfy]
            exact Walk.edge (List.mem_append_left _ (List.mem_map.mpr
              ⟨(jx, jy), List.mem_filterMap.mpr ⟨(ex, ey), hw, by simp [both, hjx, hjy]⟩, rfl⟩)))
        have hFixOld : ∀ e ∈ ends (eraseManagers raw).wires, ∀ j0,
            oldEnd i j kA e = some j0 → fromErase (.outer e) = mapF j0 := by
          intro e he j0 hj0
          simp only [fromErase, hj0]
          cases e with
          | pin p => cases hj0; rfl
          | port n s =>
            by_cases hni : n = i
            · subst hni; cases s with | zero => simp [oldEnd] at hj0 | succ s' => simp [oldEnd] at hj0; subst hj0; rfl
            · by_cases hnj : n = j
              · subst hnj; cases s with | zero => simp [oldEnd, hni] at hj0 | succ s' => simp [oldEnd, hni] at hj0; subst hj0; rfl
              · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hj0
                subst hj0
                have hlt : n < b₂ := wire_end_lt_nextId wfE he rfl
                simp only [mapF, renameEndpoint, f, blockShift_lt hlt]
        have heaE : ea ∈ ends (eraseManagers raw).wires := List.mem_flatMap.mpr ⟨(ea, eb), hwe, by simp⟩
        have hebE : eb ∈ ends (eraseManagers raw).wires := List.mem_flatMap.mpr ⟨(ea, eb), hwe, by simp⟩
        rw [hFixOld ea heaE a' ha0, hFixOld eb hebE b' hb0] at hFrameWalk
        exact hFrameWalk
      · obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
        cases hpEq
        have hpxE : px ∈ ends base.wires := List.mem_flatMap.mpr ⟨(px, py), hpw, by simp⟩
        have hpyE : py ∈ ends base.wires := List.mem_flatMap.mpr ⟨(px, py), hpw, by simp⟩
        have hMapPatch : ∀ p ∈ ends base.wires, mapF (newEnd b₂ p) = newEnd b₁ p := by
          intro p hp
          cases p with
          | pin _ => rfl
          | port k s =>
            have hlt : k < M := wire_end_lt_nextId hvBase hp rfl
            simp only [newEnd, mapF, renameEndpoint, f, blockShift_add hbLe hlt]
        rw [hMapPatch px hpxE, hMapPatch py hpyE, ← hShNew px, ← hShNew py]
        exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr
          ⟨(newEnd b₁ px, newEnd b₁ py), List.mem_map.mpr ⟨(px, py), hpw, rfl⟩, rfl⟩)))
    exact hMapRes
  · -- Backward: `Walk (L_frame ++ L_patch) (.outer (f u)) (.outer (f v)) → Walk S_base (.outer u) (.outer v)`
    intro hwalk
    let V : Joint → Prop := fun x => match x with | .outer _ => True | .socket k => k < arity
    let mapV : Joint → Joint := fun x =>
      match x with
      | .outer e => .outer (renameEndpoint inv e)
      | .socket k => .socket k
    have hV_frame_endpoints : ∀ a' b', (a', b') ∈ L_frame ∨ (b', a') ∈ L_frame →
        (∀ e, a' = .outer e →
          (∀ n s, e = .port n s → n ≠ i ∧ n ≠ j ∧ n ∉ managerIds raw ∧ n < b₂)) := by
      have hOne : ∀ x, (∃ y, (x, y) ∈ L_frame ∨ (y, x) ∈ L_frame) →
          ∀ e, x = .outer e → ∀ n s, e = .port n s → n ≠ i ∧ n ≠ j ∧ n ∉ managerIds raw ∧ n < b₂ := by
        intro x ⟨y, hxy⟩ e hx n s he
        have hInOld : ∃ orig ∈ ends raw.wires, ∃ j0, oldEnd i j kA orig = some j0 ∧
            shiftEraseJoint g0' arity j0 = x := by
          rcases hxy with h1 | h2
          · obtain ⟨⟨j1, j2⟩, hfr, heq⟩ := List.mem_map.mp h1
            obtain ⟨⟨ex, ey⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
            obtain ⟨h1', _⟩ := both_eq_some_iff.mp hboth
            cases heq
            exact ⟨ex, List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩, j1, h1', rfl⟩
          · obtain ⟨⟨j1, j2⟩, hfr, heq⟩ := List.mem_map.mp h2
            obtain ⟨⟨ex, ey⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
            obtain ⟨_, h2'⟩ := both_eq_some_iff.mp hboth
            cases heq
            exact ⟨ey, List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩, j2, h2', rfl⟩
        obtain ⟨orig, horigE, j0, hj0, hsh⟩ := hInOld
        subst hx; subst he
        cases orig with
        | pin _ => cases hj0; simp [shiftEraseJoint] at hsh
        | port n' s' =>
          by_cases hni : n' = i
          · subst hni; cases s' <;> simp [oldEnd] at hj0
            subst hj0; simp [shiftEraseJoint] at hsh
          · by_cases hnj : n' = j
            · subst hnj; cases s' <;> simp [oldEnd, hni] at hj0
              subst hj0; simp [shiftEraseJoint] at hsh
            · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true,
                ↓reduceIte, Option.some.injEq] at hj0
              subst hj0
              by_cases hm : n' ∈ managerIds g0'
              · simp [shiftEraseJoint, hm] at hsh
              · simp only [shiftEraseJoint, hm, ↓reduceIte, Joint.outer.injEq, Endpoint.port.injEq] at hsh
                rcases hsh with ⟨rfl, rfl⟩
                have hNotRaw : n' ∉ managerIds raw := fun h => hm ((hMgrG0' n').mpr ⟨hni, hnj, h⟩)
                have hMemExp := (ContractInventory.declared_ends wf).mem_iff.mp horigE
                rw [ContractInventory.keys] at hMemExp
                have hMemCore : ∃ t, (n', t) ∈ (eraseManagers raw).nodes := by
                  rcases List.mem_append.mp hMemExp with hpin | hport
                  · obtain ⟨_, _, h2⟩ := List.mem_map.mp hpin; cases h2
                  · obtain ⟨⟨m, c⟩, hmc, h1⟩ := List.mem_flatMap.mp hport
                    obtain ⟨_, _, h2⟩ := List.mem_map.mp h1
                    cases h2
                    cases c with
                    | core t r => exact ⟨t, List.mem_filterMap.mpr ⟨(m, .core t r), hmc, rfl⟩⟩
                    | manager s0 m0 => exact (hNotRaw (List.mem_filterMap.mpr ⟨(m, .manager s0 m0), hmc, rfl⟩)).elim
                obtain ⟨t, ht⟩ := hMemCore
                exact ⟨hni, hnj, hNotRaw, (eraseManagers raw).lt_nextId_of_mem ht⟩
      intro a' b' hab' e ha' n s he
      exact hOne a' ⟨b', hab'⟩ e ha' n s he
    have hFrame : ∀ a' b', V a' → V b' → Walk L_frame a' b' → Walk S_base (mapV a') (mapV b') := by
      intro a' b' hVa hVb hwF
      by_cases hab : a' = b'
      · subst hab; exact .refl _
      · have hMemEndpoints : ∀ {x y : Joint}, x ≠ y → Walk L_frame x y →
            (∃ z, (x, z) ∈ L_frame ∨ (z, x) ∈ L_frame) ∧ (∃ z, (y, z) ∈ L_frame ∨ (z, y) ∈ L_frame) := by
          intro x y hxy w0
          induction w0 with
          | refl _ => exact (hxy rfl).elim
          | edge h => exact ⟨⟨_, .inl h⟩, ⟨_, .inr h⟩⟩
          | symm _ ih =>
            have ⟨h1, h2⟩ := ih (Ne.symm hxy)
            exact ⟨h2, h1⟩
          | @trans x m y w1 w2 ih1 ih2 =>
            by_cases hxm : x = m
            · subst hxm; exact ih2 hxy
            · by_cases hmy : m = y
              · subst hmy; exact ih1 hxy
              · exact ⟨(ih1 hxm).1, (ih2 hmy).2⟩
        obtain ⟨⟨za, hza⟩, ⟨zb, hzb⟩⟩ := hMemEndpoints hab hwF
        let toErase : Joint → Joint := fun x =>
          match x with
          | .outer e => .outer e
          | .socket k =>
            if k < kA then .outer (.port i (1 + k))
            else if k < arity then .outer (.port j (1 + (k - kA)))
            else .socket (k - arity)
        have hToEraseEdge : ∀ x y, (x, y) ∈ L_frame → (toErase x, toErase y) ∈ eraseLinks raw := by
          intro x y hxy
          obtain ⟨⟨jx, jy⟩, hfr, heq⟩ := List.mem_map.mp hxy
          obtain ⟨⟨ex, ey⟩, hw, hboth⟩ := List.mem_filterMap.mp hfr
          obtain ⟨hx, hy⟩ := both_eq_some_iff.mp hboth
          cases heq
          have hOneE : ∀ e ∈ ends raw.wires, ∀ j0, oldEnd i j kA e = some j0 →
              toErase (shiftEraseJoint g0' arity j0) = eraseEnd raw e := by
            intro e he j0 hj0
            cases e with
            | pin p => cases hj0; rfl
            | port n s =>
              by_cases hni : n = i
              · subst hni
                have hsl := wire_port_slot_le wf active.2.1 he
                cases s with
                | zero => simp [oldEnd] at hj0
                | succ s' =>
                  have hne0 : (s' + 1 == 0) = false := by simp
                  simp only [oldEnd, beq_self_eq_true, ↓reduceIte, hne0, Bool.false_eq_true, Option.some.injEq] at hj0
                  subst hj0
                  have hlt : s' < kA := by simp [cellSignature] at hsl; omega
                  have hCore := eraseEnd_of_core ndRaw active.2.1 (s' + 1)
                  simp only [shiftEraseJoint, toErase, Nat.add_sub_cancel, hlt, ↓reduceIte, Nat.add_comm 1 s']
                  exact hCore.symm
              · by_cases hnj : n = j
                · subst hnj
                  have hsl := wire_port_slot_le wf active.2.2.1 he
                  cases s with
                  | zero => simp [oldEnd, hni] at hj0
                  | succ s' =>
                    have hne0 : (s' + 1 == 0) = false := by simp
                    simp only [oldEnd, beq_false_of_ne hni, beq_self_eq_true, Bool.false_eq_true,
                      ↓reduceIte, hne0, Option.some.injEq] at hj0
                    subst hj0
                    have hlt : kA + s' < arity := by simp [cellSignature] at hsl; omega
                    have hnotlt : ¬ kA + s' < kA := by omega
                    have hsub : kA + s' - kA = s' := by omega
                    have hCore := eraseEnd_of_core ndRaw active.2.2.1 (s' + 1)
                    simp only [shiftEraseJoint, toErase, Nat.add_sub_cancel, hnotlt, hlt, hsub, ↓reduceIte, Nat.add_comm 1 s']
                    exact hCore.symm
                · simp only [oldEnd, beq_false_of_ne hni, beq_false_of_ne hnj, Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq] at hj0
                  subst hj0
                  by_cases hm : n ∈ managerIds raw
                  · have hm' : n ∈ managerIds g0' := (hMgrG0' n).mpr ⟨hni, hnj, hm⟩
                    have h1 : ¬ arity + n < kA := by omega
                    have h2 : ¬ arity + n < arity := by omega
                    have h3 : arity + n - arity = n := by omega
                    simp only [shiftEraseJoint, hm', ↓reduceIte, toErase, h1, h2, h3, eraseEnd, hm]
                  · have hm' : n ∉ managerIds g0' := fun h => hm ((hMgrG0' n).mp h).2.2
                    simp only [shiftEraseJoint, hm', ↓reduceIte, toErase, eraseEnd, hm]
          have hxE : ex ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
          have hyE : ey ∈ ends raw.wires := List.mem_flatMap.mpr ⟨(ex, ey), hw, by simp⟩
          rw [hOneE ex hxE jx hx, hOneE ey hyE jy hy]
          exact List.mem_map.mpr ⟨(ex, ey), hw, rfl⟩
        have hEraseWalk : Walk (eraseLinks raw) (toErase a') (toErase b') :=
          hwF.map toErase (fun x y hxy => Walk.edge (hToEraseEdge x y hxy))
        have hExtract : ∀ x, V x → (∃ z, (x, z) ∈ L_frame ∨ (z, x) ∈ L_frame) →
            ∃ e, toErase x = .outer e ∧ oldEnd i j kA e = some (mapV x) := by
          intro x hVx ⟨z, hxz⟩
          cases x with
          | outer e =>
            refine ⟨e, rfl, ?_⟩
            cases e with
            | pin p => rfl
            | port n s =>
              obtain ⟨hni, hnj, _, hlt⟩ := hV_frame_endpoints _ _ hxz (.port n s) rfl n s rfl
              simp [oldEnd, hni, hnj, mapV, renameEndpoint, inv, blockUnshift_lt hlt]
          | socket k =>
            dsimp only [V] at hVx
            by_cases hk : k < kA
            · refine ⟨.port i (1 + k), by simp [toErase, hk], ?_⟩
              have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
              simp [oldEnd, mapV, h1]
            · refine ⟨.port j (1 + (k - kA)), by simp [toErase, hk, hVx], ?_⟩
              have h1 : 1 + (k - kA) = (k - kA) + 1 := Nat.add_comm 1 (k - kA)
              have h2 : kA + (k - kA) = k := by omega
              simp [oldEnd, active.1.symm, mapV, h1, h2]
        obtain ⟨ea, heaEq, heaOld⟩ := hExtract a' hVa ⟨za, hza⟩
        obtain ⟨eb, hebEq, hebOld⟩ := hExtract b' hVb ⟨zb, hzb⟩
        rw [heaEq, hebEq] at hEraseWalk
        by_cases heab : ea = eb
        · subst heab
          have hEq := Option.some.inj (heaOld.symm.trans hebOld)
          rw [hEq]
          exact .refl _
        · have hBaseWire : (eraseManagers raw).HasWire ea eb :=
            (eraseManagers_hasWire_iff wf ea eb).mpr ⟨heab, hEraseWalk⟩
          rcases hBaseWire with hw1 | hw2
          · refine Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(ea, eb), hw1, ?_⟩))
            change both (oldEnd i j kA) (ea, eb) = some (mapV a', mapV b')
            simp [both, heaOld, hebOld]
          · refine (Walk.edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(eb, ea), hw2, ?_⟩))).symm
            change both (oldEnd i j kA) (eb, ea) = some (mapV b', mapV a')
            simp [both, heaOld, hebOld]
    have hPatch : ∀ a' b', (a', b') ∈ L_patch → V a' ∧ V b' ∧ Walk S_base (mapV a') (mapV b') := by
      intro a' b' hab'
      obtain ⟨⟨jx, jy⟩, hpa, heq⟩ := List.mem_map.mp hab'
      obtain ⟨⟨px, py⟩, hpw, hpEq⟩ := List.mem_map.mp hpa
      cases hpEq; cases heq
      have hpxE : px ∈ ends base.wires := List.mem_flatMap.mpr ⟨(px, py), hpw, by simp⟩
      have hpyE : py ∈ ends base.wires := List.mem_flatMap.mpr ⟨(px, py), hpw, by simp⟩
      have hEndV : ∀ p ∈ ends base.wires,
          V (shiftEraseJoint g0' arity (newEnd b₁ p)) ∧
          mapV (shiftEraseJoint g0' arity (newEnd b₁ p)) = newEnd b₂ p := by
        intro p hp
        rw [hShNew p]
        cases p with
        | pin q =>
          have hLen : (rhsBoundary nativeSignature tagA tagB).length = arity := by
            simp [rhsBoundary, nativeSignature, List.length_append, List.length_map, arity, kA, kB]
          have hq := pin_lt_of_wf hvBase hp rfl
          rw [hLen] at hq
          exact ⟨hq, rfl⟩
        | port k s =>
          have hlt : k < M := wire_end_lt_nextId hvBase hp rfl
          refine ⟨trivial, ?_⟩
          simp only [newEnd, mapV, renameEndpoint, inv, blockUnshift_add hbLe hlt]
      obtain ⟨hVx, hmx⟩ := hEndV px hpxE
      obtain ⟨hVy, hmy⟩ := hEndV py hpyE
      refine ⟨hVx, hVy, ?_⟩
      rw [hmx, hmy]
      exact Walk.edge (List.mem_append_right _ (List.mem_map.mpr ⟨(px, py), hpw, rfl⟩))
    have hRes := walk_partition_collapse V mapV hFrame hPatch trivial trivial hwalk
    simpa [mapV, hEpLR] using hRes

/-- **Unconditional Non-Fan Commit Transport (`candW2_nonFan_commit_refFire`)**:
    For ALL 24 non-`(dupPos, dupNeg)` commit rules and ANY oracle `o : Oracle`,
    erasing managers transports a physical commit step of `candW2Impl` directly to an EXACT
    `RefFire o` step on `⟨eraseManagers raw, past⟩`! -/
theorem candW2_nonFan_commit_refFire (o : Oracle)
    {raw : Net CandW2Cell} (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg])
    {i j : Nat} {tagA tagB : Tag} {rA rB : CandW2Record}
    {patch : Patch CandW2Record CandW2Mgr}
    (hNonFan : ¬ (tagA = .dupPos ∧ tagB = .dupNeg))
    (active : ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB))
    (choice : candW2Rule (.core tagA rA) (.core tagB rB) = some patch)
    (past : List Frame) :
    let r : RefState := ⟨eraseManagers raw, past⟩
    let raw' := contract (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB) patch.rhs
    ∃ s, RefFire o r (frameOf o r i j tagA tagB) s ∧
      patch.commit = some (frameOf o r i j tagA tagB).action ∧
      graphOf (eraseManagers raw') = graphOf s.net := by
  intro r raw'
  have actE := eraseManagers_active_core wf active
  obtain ⟨base, hnatO, hruleO⟩ := candW2Rule_nonFan_exact o r i j tagA tagB
    active.2.2.2.1 active.2.2.2.2.1 hNonFan rA rB
  rw [choice] at hruleO
  have hPatchEq : patch = ⟨decorateCommitRhs tagA tagB (o r i j) rA rB base,
      some (actionOf tagA tagB (o r i j))⟩ := Option.some.inj hruleO
  have hnatPhys : nativeRhs (candW2PairingBit rA rB) tagA tagB = some base := by
    have hIrr := oracle_irrelevant_off_fans tagA tagB hNonFan
    cases h1 : candW2PairingBit rA rB <;> cases h2 : o r i j <;> simp_all
  have hErase := candW2_commit_eraseManagers wf active hnatPhys choice
  refine ⟨⟨contract nativeSignature (eraseManagers raw) i j tagA tagB base,
            frameOf o r i j tagA tagB :: past⟩,
          RefFire.fire actE hnatO, ?_, hErase⟩
  rw [hPatchEq]; rfl

end S8S10.Candidate101W2.ManagerErasure


/-! ============================================================================
    PART 5 — Unconditional Discharge of `CandW2ErasureTransport` (`9/10` Fields!)
    ============================================================================ -/

namespace S8S10.Candidate101W2.B3Closure

open S8S10
open S8S10.ContractInventory
open S8S10.ContractWire
open S8S10.ContractWire.Connectivity
open S8S10.ContractWirePath
open S8S10.FanNativeWires (ends deg)
open S8S10.W2Helpers
open S8S10.Candidate101W2
open S8S10.Candidate101W2.RefinementAdvance
open S8S10.Candidate101W2.ManagerErasure
open S8S10.RepresentativeLift
open S8S10.Schedule

/-! ### 5.1 Presentation Invariance of `Net.WellFormed` & General Graph-Level Erasure -/

private theorem lookup_perm_eq {α β : Type} [BEq α] [LawfulBEq α]
    {xs ys : List (α × β)} (hp : xs.Perm ys) (hnd : (xs.map Prod.fst).Nodup) (k : α) :
    xs.lookup k = ys.lookup k := by
  have hndY : (ys.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp hnd
  have hMem : ∀ {zs : List (α × β)} (nd : (zs.map Prod.fst).Nodup) {a : α} {b : β},
      (a, b) ∈ zs ↔ zs.lookup a = some b := by
    intro zs nd a b
    induction zs with
    | nil => simp [List.lookup]
    | cons hd tl ih =>
      rcases hd with ⟨a', b'⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
      simp only [List.mem_cons, List.lookup, Prod.mk.injEq]
      by_cases h : a == a'
      · have heq : a = a' := beq_iff_eq.mp h
        subst heq
        simp only [beq_self_eq_true, Option.some.injEq, true_and]
        constructor
        · rintro (rfl | htl)
          · rfl
          · exact (nd.1 ⟨(a, b), htl, rfl⟩).elim
        · intro hb; exact .inl hb.symm
      · have hne : a ≠ a' := fun e => h (beq_iff_eq.mpr e)
        simp only [h]
        rw [← ih nd.2]
        exact ⟨fun h0 => h0.resolve_left (fun ⟨h1, _⟩ => hne h1), .inr⟩
  cases h : xs.lookup k with
  | none =>
    cases h' : ys.lookup k with
    | none => rfl
    | some b =>
      have hInY : (k, b) ∈ ys := (hMem hndY).mpr h'
      have hInX : (k, b) ∈ xs := hp.mem_iff.mpr hInY
      have := (hMem hnd).mp hInX
      rw [h] at this; cases this
  | some b =>
    have hInX : (k, b) ∈ xs := (hMem hnd).mpr h
    have hInY : (k, b) ∈ ys := hp.mem_iff.mp hInX
    exact ((hMem hndY).mp hInY).symm

private theorem lookup_map_inj {α β γ : Type} [BEq α] [LawfulBEq α] [BEq γ] [LawfulBEq γ]
    (f : α → γ) (hf : Function.Injective f) (xs : List (α × β)) (k : α) :
    (xs.map fun (a, b) => (f a, b)).lookup (f k) = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.lookup]
    by_cases h : k = a
    · subst h; simp
    · have hfne : (f k == f a) = false := beq_false_of_ne (fun e => h (hf e))
      have hne : (k == a) = false := beq_false_of_ne h
      simp [hfne, hne, ih]

private theorem portList_renameNodes {α : Type} (sig : Signature α) (boundary : List Polarity)
    (g : Net α) (f : Nat → Nat) :
    (g.renameNodes f).portList sig boundary =
      (g.portList sig boundary).map (fun (e, p) => (renameEndpoint f e, p)) := by
  rcases g with ⟨ns, ws⟩
  unfold Net.portList Net.renameNodes
  dsimp only
  rw [List.map_append, List.map_map, List.map_flatMap, List.flatMap_map]
  congr 1
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, a⟩
    simp only [List.flatMap_cons, List.map_map, ih]
    rfl

private theorem list_flatMap_perm {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons a _ ih => exact ih.append_left _
  | swap a b tl =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem portList_perm_of_nodes_perm {α : Type} (sig : Signature α) (boundary : List Polarity)
    {g h : Net α} (ns : g.nodes.Perm h.nodes) :
    (g.portList sig boundary).Perm (h.portList sig boundary) :=
  List.Perm.append_left _ (list_flatMap_perm _ ns)

private theorem nodup_map_of_inj {α β : Type} {xs : List α} {f : α → β}
    (hf : Function.Injective f) (hnd : xs.Nodup) : (xs.map f).Nodup :=
  hnd.map f (fun _ _ hne e => hne (hf e))

theorem wellFormed_of_presentation {α : Type} {sig : Signature α} {boundary : List Polarity}
    {g h : Net α} (p : Presentation g h) (wf : g.WellFormed sig boundary) :
    h.WellFormed sig boundary := by
  have hUnpack := wf
  unfold Net.WellFormed Net.wellFormedB at hUnpack ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hUnpack ⊢
  rcases hUnpack with ⟨⟨⟨hNdN, hNdE⟩, hCov⟩, hPol⟩
  cases p with
  | rename f inv hl hr =>
    have hfInj : Function.Injective f := fun a b e => by simpa [hl] using congrArg inv e
    have hEpInj : Function.Injective (renameEndpoint f) := by
      intro x y e
      cases x <;> cases y <;> simp_all [renameEndpoint]
      exact hfInj e.1
    have hNdN' : ((g.renameNodes f).nodes.map Prod.fst).Nodup := by
      change ((g.nodes.map (fun (n, a) => (f n, a))).map Prod.fst).Nodup
      rw [List.map_map]
      have hEq : (g.nodes.map (Prod.fst ∘ fun (n, a) => (f n, a))) = (g.nodes.map Prod.fst).map f := by
        rw [List.map_map]; rfl
      rw [hEq]
      exact nodup_map_of_inj hfInj hNdN
    have hEndsMap : ends (g.renameNodes f).wires = (ends g.wires).map (renameEndpoint f) := by
      unfold ends Net.renameNodes
      dsimp only
      induction g.wires with
      | nil => rfl
      | cons hd tl ih => rcases hd with ⟨u, v⟩; simp [ih]
    have hNdE' : (ends (g.renameNodes f).wires).Nodup := by
      rw [hEndsMap]; exact nodup_map_of_inj hEpInj hNdE
    refine ⟨⟨⟨hNdN', hNdE'⟩, ?_⟩, ?_⟩
    · intro entry hmem
      rw [portList_renameNodes] at hmem
      obtain ⟨⟨e, pol⟩, he, rfl⟩ := List.mem_map.mp hmem
      change renameEndpoint f e ∈ ends (g.renameNodes f).wires
      rw [hEndsMap]
      exact List.mem_map_of_mem (hCov (e, pol) he)
    · unfold Net.polarized at hPol ⊢
      simp only [List.all_eq_true] at hPol ⊢
      intro w hwMem
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hwMem
      have huvP := hPol (u, v) huv
      rw [portList_renameNodes]
      dsimp only
      rw [lookup_map_inj (renameEndpoint f) hEpInj, lookup_map_inj (renameEndpoint f) hEpInj]
      exact huvP
  | order ns ws =>
    have hNdN' : (h.nodes.map Prod.fst).Nodup := (ns.map Prod.fst).nodup_iff.mp hNdN
    have hEndsPerm : (ends g.wires).Perm (ends h.wires) := list_flatMap_perm _ ws
    have hNdE' : (ends h.wires).Nodup := hEndsPerm.nodup_iff.mp hNdE
    have hPLPerm := portList_perm_of_nodes_perm sig boundary ns
    have hPLNd := ContractInventory.keys_nodup sig boundary g hNdN
    refine ⟨⟨⟨hNdN', hNdE'⟩, ?_⟩, ?_⟩
    · intro entry hmem
      exact hEndsPerm.mem_iff.mp (hCov entry (hPLPerm.mem_iff.mpr hmem))
    · unfold Net.polarized at hPol ⊢
      simp only [List.all_eq_true] at hPol ⊢
      intro w hwMem
      rcases w with ⟨u, v⟩
      have huv := hPol (u, v) (ws.mem_iff.mpr hwMem)
      dsimp only at huv ⊢
      rw [← lookup_perm_eq hPLPerm hPLNd u, ← lookup_perm_eq hPLPerm hPLNd v]
      exact huv
  | flip x y rest hw =>
    have hEndsPerm : (ends g.wires).Perm (ends ((y, x) :: rest)) := by
      unfold ends; rw [hw]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      exact .swap y x _
    have hNdE' : (ends ((y, x) :: rest)).Nodup := hEndsPerm.nodup_iff.mp hNdE
    refine ⟨⟨⟨hNdN, hNdE'⟩, ?_⟩, ?_⟩
    · intro entry hmem
      exact hEndsPerm.mem_iff.mp (hCov entry hmem)
    · unfold Net.polarized at hPol ⊢
      simp only [List.all_eq_true] at hPol ⊢
      intro w hwMem
      rcases List.mem_cons.mp hwMem with rfl | htl
      · have hxy := hPol (x, y) (hw ▸ List.mem_cons_self)
        change (match (g.portList sig boundary).lookup y, (g.portList sig boundary).lookup x with
          | some p, some q => p.flip == q | _, _ => false) = true
        change (match (g.portList sig boundary).lookup x, (g.portList sig boundary).lookup y with
          | some p, some q => p.flip == q | _, _ => false) = true at hxy
        cases h1 : (g.portList sig boundary).lookup x <;>
        cases h2 : (g.portList sig boundary).lookup y <;>
        simp_all [Polarity.flip]
        cases ‹Polarity› <;> cases ‹Polarity› <;> simp_all
      · exact hPol w (hw ▸ List.mem_cons_of_mem _ htl)

theorem wellFormed_of_graphEq {α : Type} {sig : Signature α} {boundary : List Polarity}
    {g h : Net α} (heq : graphOf g = graphOf h) (wf : g.WellFormed sig boundary) :
    h.WellFormed sig boundary := by
  let P : Graph α → Prop :=
    Quot.lift (fun n => n.WellFormed sig boundary) (fun _ _ p =>
      propext ⟨wellFormed_of_presentation p,
               wellFormed_of_presentation (RepresentativeLift.presentation_back p)⟩)
  have h1 : P (graphOf g) := wf
  rw [heq] at h1
  exact h1

theorem eraseManagers_graphEq {R M : Type} {boundary : List Polarity}
    {g h : Net (Cell R M)} (wf : g.WellFormed (cellSignature R M) boundary)
    (heq : graphOf g = graphOf h) :
    graphOf (eraseManagers g) = graphOf (eraseManagers h) := by
  let P : Graph (Cell R M) → Prop :=
    Quot.lift (fun n => n.WellFormed (cellSignature R M) boundary →
      graphOf (eraseManagers g) = graphOf (eraseManagers n)) (fun a b p => by
      have pBack := RepresentativeLift.presentation_back p
      refine propext ⟨fun ha wfb => ?_, fun hb wfa => ?_⟩
      · have wfa := wellFormed_of_presentation pBack wfb
        exact (ha wfa).trans (eraseManagers_presentation wfa wfb p)
      · have wfb := wellFormed_of_presentation p wfa
        exact (hb wfb).trans (eraseManagers_presentation wfb wfa pBack))
  have h1 : P (graphOf g) := fun _ => rfl
  rw [heq] at h1
  exact h1 (wellFormed_of_graphEq heq wf)

/-- **General Silent Erasure Theorem (Graph-Level, Arbitrary `afL/afR/afE` Managers)**:
    Every silent step of `candW2Impl` on ANY well-formed net (carrying arbitrary BipolarAF
    managers!) projects to `RefStep^0` (`graphOf (eraseManagers raw') = graphOf (eraseManagers raw)`). -/
theorem candW2_silent_zero_base_step {raw raw' : Net CandW2Cell} {c : Charge}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg])
    (step : RawFire candW2Impl.toMachine raw c raw') (hsilent : c.commit = none) :
    graphOf (eraseManagers raw') = graphOf (eraseManagers raw) := by
  cases step with
  | fire enabled choice =>
    exact candW2_silent_eraseManagers wf enabled choice hsilent

/-- **General Commit Erasure Theorem (Graph-Level, Arbitrary `afL/afR/afE` Managers)**:
    Every commit step of `candW2Impl` on ANY well-formed net (carrying arbitrary BipolarAF
    managers and arbitrary `acc0/acc1` flags!) projects to a SINGLE native contraction on
    `eraseManagers raw`. -/
theorem candW2_commit_one_base_step {raw raw' : Net CandW2Cell} {c : Charge}
    (wf : raw.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg])
    (step : RawFire candW2Impl.toMachine raw c raw') (hcom : c.commit.isSome = true) :
    ∃ i j tagA tagB rA rB base,
      ActiveAt (cellSignature CandW2Record CandW2Mgr) raw i j (.core tagA rA) (.core tagB rB) ∧
      ActiveAt nativeSignature (eraseManagers raw) i j tagA tagB ∧
      nativeRhs (candW2PairingBit rA rB) tagA tagB = some base ∧
      c.commit = some (actionOf tagA tagB (candW2PairingBit rA rB)) ∧
      graphOf (eraseManagers raw') = graphOf (contract nativeSignature (eraseManagers raw) i j tagA tagB base) := by
  cases step with
  | @fire i j a b patch enabled choice =>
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
        have hpa : tagA.principal = .pos := enabled.2.2.2.1
        have hnb : tagB.principal = .neg := enabled.2.2.2.2.1
        have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
        have hTot := nativeRhs_total tagA tagB hpa hnb (candW2PairingBit rA rB)
        cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
        | none => simp [hnat] at hTot
        | some base =>
          have hPatchEq : patch = ⟨decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base,
              some (actionOf tagA tagB (candW2PairingBit rA rB))⟩ := by
            unfold candW2Impl candW2Rule at choice
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat, Option.some.injEq] at choice
            exact choice.symm
          have hErase := candW2_commit_eraseManagers wf enabled hnat choice
          refine ⟨i, j, tagA, tagB, rA, rB, base, enabled,
            eraseManagers_active_core wf enabled, hnat, ?_, hErase⟩
          rw [hPatchEq]

/-! ### 5.2 Zero-Manager `EdgeDecoration`, Presentation Lift & `Live candW2Impl` Invariant -/

theorem managerIds_eq_nil_of_count_zero {R M : Type} {g : Net (Cell R M)}
    (h0 : managerCount g = 0) : managerIds g = [] := by
  rcases g with ⟨ns, ws⟩
  unfold managerCount at h0
  unfold managerIds
  dsimp only at h0 ⊢
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, c⟩
    cases c with
    | core _ _ => simp only [List.countP_cons, List.filterMap_cons] at h0 ⊢; exact ih h0
    | manager _ _ => simp at h0

theorem eraseManagers_wires_of_count_zero {R M : Type} {g : Net (Cell R M)}
    (h0 : managerCount g = 0) : (eraseManagers g).wires = g.wires := by
  have hm := managerIds_eq_nil_of_count_zero h0
  have hE : ∀ e, eraseEnd g e = .outer e := fun e => by
    cases e with
    | pin _ => rfl
    | port n s => simp [eraseEnd, hm]
  unfold eraseManagers
  dsimp only
  rw [hm]
  simp only [List.foldl_nil]
  unfold eraseLinks
  have hMap : (g.wires.map fun (u, v) => (eraseEnd g u, eraseEnd g v)) =
      g.wires.map fun (u, v) => (Joint.outer u, Joint.outer v) :=
    List.map_congr_left fun ⟨u, v⟩ _ => by simp [hE]
  rw [hMap]
  induction g.wires with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨u, v⟩; simp [leave, ih]

theorem eraseManagers_coreMap {R M : Type} (b : Net Tag) (lbl : Nat → Tag → R) :
    eraseManagers (⟨b.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), b.wires⟩ : Net (Cell R M)) = b := by
  let g : Net (Cell R M) := ⟨b.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), b.wires⟩
  have h0 : managerCount g = 0 := by
    unfold managerCount; dsimp only [g]; rw [List.countP_map]
    apply List.countP_eq_zero.mpr; intro ⟨_, _⟩ _; simp
  have hw : (eraseManagers g).wires = b.wires := eraseManagers_wires_of_count_zero h0
  have hn : (eraseManagers g).nodes = b.nodes := by
    change coreNodes g = b.nodes
    unfold coreNodes; dsimp only [g]
    induction b.nodes with
    | nil => rfl
    | cons hd tl ih => rcases hd with ⟨k, t⟩; simp [ih]
  rcases b with ⟨bns, bws⟩
  exact Net.mk.injEq .. |>.mpr ⟨hn, hw⟩

theorem edgeDecoration_of_zeroManagers {raw : Net CandW2Cell}
    (hnd : (raw.nodes.map Prod.fst).Nodup) (h0 : managerCount raw = 0) :
    ∃ lbl : Nat → Tag → CandW2Record,
      raw = ⟨(eraseManagers raw).nodes.map (fun (i, a) => (i, .core a (lbl i a))),
             (eraseManagers raw).wires⟩ := by
  let lbl : Nat → Tag → CandW2Record := fun i t =>
    match raw.nodes.lookup i with
    | some (.core _ r) => r
    | _ => candW2InitRecord i t
  refine ⟨lbl, ?_⟩
  have hw := eraseManagers_wires_of_count_zero h0
  have hNodes : raw.nodes = (coreNodes raw).map (fun (i, a) => (i, Cell.core a (lbl i a))) := by
    have hAux : ∀ (xs : List (Nat × CandW2Cell)),
        (∀ p ∈ xs, p ∈ raw.nodes) →
        (∀ n s m, (n, Cell.manager s m) ∉ xs) →
        xs = (coreNodes ⟨xs, raw.wires⟩).map (fun (i, a) => (i, Cell.core a (lbl i a))) := by
      intro xs hsub hno
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨n, c⟩
        cases c with
        | manager s m => exact (hno n s m List.mem_cons_self).elim
        | core t r =>
          have hInNs : (n, Cell.core t r) ∈ raw.nodes := hsub _ List.mem_cons_self
          have hLook : raw.nodes.lookup n = some (.core t r) := by
            have hAuxL : ∀ (zs : List (Nat × CandW2Cell)), (zs.map Prod.fst).Nodup →
                (n, Cell.core t r) ∈ zs → zs.lookup n = some (.core t r) := by
              intro zs nd hm
              induction zs with
              | nil => cases hm
              | cons z ztl ihz =>
                rcases z with ⟨m, d⟩
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
                simp only [List.lookup]
                rcases List.mem_cons.mp hm with heq | htl
                · cases heq; simp
                · have hne : n ≠ m := fun e => nd.1 ⟨(n, .core t r), htl, e⟩
                  simp [beq_false_of_ne hne, ihz nd.2 htl]
            exact hAuxL raw.nodes hnd hInNs
          change (n, Cell.core t r) :: tl =
            (n, Cell.core t (lbl n t)) :: (coreNodes ⟨tl, raw.wires⟩).map (fun (i, a) => (i, Cell.core a (lbl i a)))
          simp only [lbl, hLook]
          exact congrArg _ (ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
            (fun m s0 m0 hm => hno m s0 m0 (List.mem_cons_of_mem _ hm)))
    exact hAux raw.nodes (fun _ h => h) (fun n s m hm => by
      have := List.countP_eq_zero.mp h0 (n, .manager s m) hm; simp at this)
  rcases raw with ⟨ns, ws⟩
  exact Net.mk.injEq .. |>.mpr ⟨hNodes, hw.symm⟩

theorem edgeDecoration_of_zeroManagers_direct {raw : Net CandW2Cell}
    (hnd : (raw.nodes.map Prod.fst).Nodup) (h0 : managerCount raw = 0) :
    EdgeDecoration (eraseManagers raw) raw := by
  obtain ⟨lbl, hEq⟩ := edgeDecoration_of_zeroManagers hnd h0
  let b := eraseManagers raw
  change EdgeDecoration b raw
  rw [hEq]
  exact .core lbl

/-- Lift an `EdgeDecoration.core` net along ANY `Presentation b₁ b₂` (and hence along `graphOf b₁ = graphOf b₂`)! -/
theorem edgeDecoration_core_lift_presentation {R M : Type} {b₁ b₂ : Net Tag}
    (p : Presentation b₁ b₂) (lbl₁ : Nat → Tag → R) :
    ∃ lbl₂ : Nat → Tag → R,
      graphOf (⟨b₂.nodes.map (fun (i, a) => (i, Cell.core a (lbl₂ i a))), b₂.wires⟩ : Net (Cell R M)) =
      graphOf (⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₁.wires⟩ : Net (Cell R M)) := by
  cases p with
  | rename f inv hl hr =>
    refine ⟨fun i a => lbl₁ (inv i) a, ?_⟩
    have hEq : (⟨(b₁.renameNodes f).nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ (inv i) a))),
                 (b₁.renameNodes f).wires⟩ : Net (Cell R M)) =
        (⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₁.wires⟩ : Net (Cell R M)).renameNodes f := by
      unfold Net.renameNodes
      simp only [List.map_map, Net.mk.injEq, and_true]
      refine List.map_congr_left fun ⟨i, a⟩ _ => ?_
      simp [hl]
    rw [hEq]
    exact (graphOf_rename _ f inv hl hr).symm
  | order ns ws =>
    refine ⟨lbl₁, ?_⟩
    have hNs : (b₁.nodes.map (fun (i, a) => (i, Cell.core (Manager := M) a (lbl₁ i a)))).Perm
        (b₂.nodes.map (fun (i, a) => (i, Cell.core (Manager := M) a (lbl₁ i a)))) :=
      ns.map (fun (p : Nat × Tag) => (p.1, Cell.core (Manager := M) p.2 (lbl₁ p.1 p.2)))
    have hP : Presentation
        (⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₁.wires⟩ : Net (Cell R M))
        (⟨b₂.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₂.wires⟩ : Net (Cell R M)) :=
      Presentation.order hNs ws
    exact (Quot.sound hP).symm
  | flip x y rest hw =>
    refine ⟨lbl₁, ?_⟩
    have hP : Presentation
        (⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₁.wires⟩ : Net (Cell R M))
        (⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), (y, x) :: rest⟩ : Net (Cell R M)) :=
      Presentation.flip _ x y rest hw
    exact (Quot.sound hP).symm

theorem edgeDecoration_core_lift_graphEq {R M : Type} {b₁ b₂ : Net Tag}
    (heq : graphOf b₁ = graphOf b₂) (lbl₁ : Nat → Tag → R) :
    ∃ lbl₂ : Nat → Tag → R,
      graphOf (⟨b₂.nodes.map (fun (i, a) => (i, Cell.core a (lbl₂ i a))), b₂.wires⟩ : Net (Cell R M)) =
      graphOf (⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₁.wires⟩ : Net (Cell R M)) := by
  let g0 : Graph (Cell R M) := graphOf ⟨b₁.nodes.map (fun (i, a) => (i, Cell.core a (lbl₁ i a))), b₁.wires⟩
  let P : Graph Tag → Prop :=
    Quot.lift (fun b => ∃ lbl : Nat → Tag → R,
      graphOf (⟨b.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), b.wires⟩ : Net (Cell R M)) = g0)
      (fun a b p => propext ⟨
        fun ⟨l, hl⟩ => by
          obtain ⟨l', hl'⟩ := edgeDecoration_core_lift_presentation (M := M) p l
          exact ⟨l', hl'.trans hl⟩,
        fun ⟨l, hl⟩ => by
          obtain ⟨l', hl'⟩ := edgeDecoration_core_lift_presentation (M := M)
            (RepresentativeLift.presentation_back p) l
          exact ⟨l', hl'.trans hl⟩⟩)
  have h1 : P (graphOf b₁) := ⟨lbl₁, rfl⟩
  rw [heq] at h1
  exact h1

/-- Clean zero-manager + zero-`acc` invariant on `Net CandW2Cell`. -/
def RawClean (raw : Net CandW2Cell) : Prop :=
  managerCount raw = 0 ∧ ∀ i tag r, (i, .core tag r) ∈ raw.nodes → r.acc0 = false ∧ r.acc1 = false

private theorem rawClean_presentation {g h : Net CandW2Cell} (p : Presentation g h) :
    RawClean g → RawClean h := by
  intro ⟨hm, ha⟩
  cases p with
  | rename f inv hl hr =>
    refine ⟨?_, ?_⟩
    · unfold managerCount at hm ⊢
      unfold Net.renameNodes
      dsimp only
      rw [List.countP_map]; exact hm
    · intro i tag r hmem
      obtain ⟨⟨k, c⟩, hk, heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ha k tag r hk
  | order ns ws =>
    refine ⟨?_, fun i tag r hmem => ha i tag r (ns.mem_iff.mpr hmem)⟩
    unfold managerCount at hm ⊢
    exact (ns.countP_eq _).symm.trans hm
  | flip x y rest hw =>
    exact ⟨hm, ha⟩

def GraphClean : Graph CandW2Cell → Prop :=
  Quot.lift RawClean (fun _ _ p =>
    propext ⟨rawClean_presentation p, rawClean_presentation (RepresentativeLift.presentation_back p)⟩)

private theorem decorateCommitRhs_clean (tagA tagB : Tag) (same : Bool)
    (rA rB : CandW2Record) (hA : rA.acc0 = false ∧ rA.acc1 = false)
    (hB : rB.acc0 = false ∧ rB.acc1 = false) (base : Net Tag) :
    decorateCommitRhs tagA tagB same rA rB base =
      base.mapLabels (fun t => .core t (childCoreRecord rA rB t)) := by
  unfold decorateCommitRhs
  simp only [hA.1, hA.2, hB.1, hB.2, Bool.false_eq_true, ↓reduceIte,
    fuseAuxFlags, optAttachPinMgr]
  cases tagA <;> cases tagB <;> try rfl
  cases same <;> rfl

private theorem rawClean_step {raw raw' : Net CandW2Cell} {c : Charge}
    (hc : RawClean raw) (step : RawFire candW2Impl.toMachine raw c raw') :
    RawClean raw' := by
  cases step with
  | @fire i j a b patch enabled choice =>
    have hNoMgr : ∀ n s m, (n, Cell.manager s m) ∉ raw.nodes := by
      intro n s m hmem
      have h0 := List.countP_eq_zero.mp hc.1 (n, .manager s m) hmem
      simp at h0
    cases a with
    | manager sA mA => exact (hNoMgr i sA mA enabled.2.1).elim
    | core tagA rA =>
      cases b with
      | manager sB mB => exact (hNoMgr j sB mB enabled.2.2.1).elim
      | core tagB rB =>
        have hA := hc.2 i tagA rA enabled.2.1
        have hB := hc.2 j tagB rB enabled.2.2.1
        have hpa : tagA.principal = .pos := enabled.2.2.2.1
        have hnb : tagB.principal = .neg := enabled.2.2.2.2.1
        have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
        have hTot := nativeRhs_total tagA tagB hpa hnb (candW2PairingBit rA rB)
        cases hnat : nativeRhs (candW2PairingBit rA rB) tagA tagB with
        | none => simp [hnat] at hTot
        | some base =>
          have hPatchEq : patch = ⟨decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base,
              some (actionOf tagA tagB (candW2PairingBit rA rB))⟩ := by
            unfold candW2Impl candW2Rule at choice
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, hnat, Option.some.injEq] at choice
            exact choice.symm
          rw [hPatchEq]
          dsimp only [Patch.rhs]
          rw [decorateCommitRhs_clean tagA tagB _ rA rB hA hB base]
          refine ⟨?_, ?_⟩
          · unfold contract managerCount
            dsimp only
            apply List.countP_eq_zero.mpr
            intro ⟨n, c⟩ hmem
            rcases List.mem_append.mp hmem with hOld | hNew
            · have hIn := (List.mem_filter.mp hOld).1
              cases c with
              | core _ _ => simp
              | manager s m => exact (hNoMgr n s m hIn).elim
            · obtain ⟨⟨k, c'⟩, hk, heq⟩ := List.mem_map.mp hNew
              obtain ⟨⟨k', t'⟩, _, hcEq⟩ := List.mem_map.mp hk
              simp only [Prod.mk.injEq] at hcEq heq
              rcases hcEq with ⟨rfl, rfl⟩
              rcases heq with ⟨_, rfl⟩
              simp
          · intro n tag r hmem
            unfold contract at hmem
            dsimp only at hmem
            rcases List.mem_append.mp hmem with hOld | hNew
            · exact hc.2 n tag r (List.mem_filter.mp hOld).1
            · obtain ⟨⟨k, c⟩, hk, heq⟩ := List.mem_map.mp hNew
              obtain ⟨⟨k', t'⟩, _, hcEq⟩ := List.mem_map.mp hk
              simp only [Prod.mk.injEq] at hcEq heq
              rcases hcEq with ⟨rfl, rfl⟩
              rcases heq with ⟨_, hcell⟩
              cases hcell
              cases tag <;> simp [childCoreRecord]

/-- Every reachable state of `candW2Impl` satisfies `RawClean` (zero managers & `acc0 = acc1 = false`). -/
theorem candW2_live_clean (g : Live candW2Impl) {raw : Net CandW2Cell} (hrep : graphOf raw = g.val) :
    RawClean raw := by
  have hStep : ∀ {n : Nat} {s t : Graph CandW2Cell},
      Steps (PhysStep candW2Impl.toMachine) n s t → GraphClean s → GraphClean t := by
    intro n s t path
    induction path with
    | nil => exact fun h => h
    | @cons x y n' z hxy _ ih =>
      intro hx
      apply ih
      obtain ⟨c, hfire⟩ := hxy
      cases hfire with
      | fire enabled choice =>
        exact rawClean_step hx (.fire enabled choice)
  have hG : GraphClean g.val := by
    obtain ⟨A, t, n, _, path⟩ := g.property
    refine hStep path ⟨?_, ?_⟩
    · unfold candW2Impl candW2Initial managerCount
      dsimp only; rw [List.countP_map]
      apply List.countP_eq_zero.mpr; intro ⟨_, _⟩ _; simp
    · intro i tag r hmem
      obtain ⟨⟨k, t'⟩, _, heq⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hcell⟩; cases hcell
      simp [candW2InitRecord]
  rw [← hrep] at hG
  exact hG

/-- Canonical `r.net`-aligned representative for any `CandW2Related r g`. -/
theorem candW2_related_canonical_rep {r : RefState} {g : Live candW2Impl} (rel : CandW2Related r g) :
    ∃ (lbl : Nat → Tag → CandW2Record) (raw : Net CandW2Cell),
      graphOf raw = g.val ∧
      raw.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] ∧
      raw = ⟨r.net.nodes.map (fun (i, a) => (i, .core a (lbl i a))), r.net.wires⟩ := by
  obtain ⟨base, raw0, hbase, hraw0, hdec⟩ := rel
  obtain ⟨rawW, hrawW, hwfW⟩ := g.has_wellFormed
  have hwf0 : raw0.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] :=
    wellFormed_of_graphEq (hrawW.trans hraw0.symm) hwfW
  have hcl0 : RawClean raw0 := candW2_live_clean g hraw0
  have hnd0 : (raw0.nodes.map Prod.fst).Nodup := ReachableNodeIds.of_wellFormed hwf0
  obtain ⟨lbl0, hRaw0Eq⟩ := edgeDecoration_of_zeroManagers hnd0 hcl0.1
  have hEraseRaw0 : eraseManagers raw0 = base := by
    cases hdec with
    | core lbl => exact eraseManagers_coreMap base lbl
    | insert _ _ _ _ _ _ _ _ _ _ _ =>
      have hcnt := hcl0.1
      simp [subdivide, managerCount] at hcnt
  have hEraseEq : graphOf (eraseManagers raw0) = graphOf r.net := by
    rw [hEraseRaw0]; exact hbase
  obtain ⟨lblR, hLift⟩ := edgeDecoration_core_lift_graphEq (M := CandW2Mgr) hEraseEq lbl0
  let rawR : Net CandW2Cell := ⟨r.net.nodes.map (fun (i, a) => (i, .core a (lblR i a))), r.net.wires⟩
  have hRepR : graphOf rawR = g.val := by
    calc graphOf rawR = graphOf ⟨(eraseManagers raw0).nodes.map (fun (i, a) => (i, .core a (lbl0 i a))),
            (eraseManagers raw0).wires⟩ := hLift
      _ = graphOf raw0 := congrArg graphOf hRaw0Eq.symm
      _ = g.val := hraw0
  exact ⟨lblR, rawR, hRepR, wellFormed_of_graphEq (hrawW.trans hRepR.symm) hwfW, rfl⟩

/-! ### 5.3 Unconditional Discharge of `CandW2ErasureTransport` (`9/10` Fields!) -/

theorem refFire_to_pairingOracle {o : Oracle} {r s : RefState} {e : Frame}
    (step : RefFire o r e s) :
    RefFire (fun _ _ _ => e.action.pairing.getD false) r e s := by
  cases step with
  | @fire i j a b rhs enabled hnat =>
    let o' : Oracle := fun _ _ _ => (frameOf o r i j a b).action.pairing.getD false
    by_cases hfan : a = .dupPos ∧ b = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩
      have ho' : o' r i j = o r i j := by simp [o', frameOf, actionOf]
      have hFrame : frameOf o' r i j .dupPos .dupNeg = frameOf o r i j .dupPos .dupNeg := by
        simp [frameOf, actionOf, ho']
      have hNat' : nativeRhs (o' r i j) .dupPos .dupNeg = some rhs := by rw [ho']; exact hnat
      simpa [hFrame] using RefFire.fire (oracle := o') enabled hNat'
    · have hbf : (a == .dupPos && b == .dupNeg) = false := by
        cases a <;> cases b <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
      have hFrame : frameOf o' r i j a b = frameOf o r i j a b := by
        simp [frameOf, actionOf, hbf]
      have hIrr := oracle_irrelevant_off_fans a b hfan
      have hNat' : nativeRhs (o' r i j) a b = some rhs := by
        cases h1 : o' r i j <;> cases h2 : o r i j <;> simp_all
      simpa [hFrame] using RefFire.fire (oracle := o') enabled hNat'

/-- **UNCONDITIONAL DISCHARGE OF `CandW2ErasureTransport` (`9/10` FIELDS OF `S8S10.Refinement`!)**:
    Valid for **EVERY** `o : Oracle`! -/
theorem candW2_erasureTransport (o : Oracle) : CandW2ErasureTransport o where
  silentPreserves := by
    intro r g h c rel step hnone
    obtain ⟨rawW, hrawW, hwfW⟩ := g.has_wellFormed
    have hStepF : Fire candW2Impl.toMachine (graphOf rawW) c h.val := by rw [hrawW]; exact step
    obtain ⟨raw', hrawFire, hrep'⟩ := RepresentativeLift.lift_step (.of_wellFormed hwfW) hStepF
    have hZero := candW2_silent_zero_base_step hwfW hrawFire hnone
    obtain ⟨lblG, rawG, hrepG, hwfG, hEqG⟩ := candW2_related_canonical_rep rel
    have hEraseG : graphOf (eraseManagers rawW) = graphOf r.net := by
      have h1 := eraseManagers_graphEq hwfW (hrawW.trans hrepG.symm)
      have h2 : eraseManagers rawG = r.net := hEqG ▸ eraseManagers_coreMap r.net lblG
      rw [h1, h2]
    have hwf' : raw'.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] :=
      hrawFire.wellFormed hwfW
    have hcl' : RawClean raw' := candW2_live_clean h hrep'
    have hDec' := edgeDecoration_of_zeroManagers_direct (ReachableNodeIds.of_wellFormed hwf') hcl'.1
    exact ⟨eraseManagers raw', raw', hZero.trans hEraseG, hrep', hDec'⟩
  commitSimulates := by
    intro faithful r g h c rel step hsome
    obtain ⟨lblR, rawR, hrepR, hwfR, hEqR⟩ := candW2_related_canonical_rep rel
    have hStepF : Fire candW2Impl.toMachine (graphOf rawR) c h.val := by rw [hrepR]; exact step
    obtain ⟨raw', hrawFire, hrep'⟩ := RepresentativeLift.lift_step (.of_wellFormed hwfR) hStepF
    obtain ⟨i, j, tagA, tagB, rA, rB, base, actRaw, actE, hnatPhys, hcomEq, hEraseEq⟩ :=
      candW2_commit_one_base_step hwfR hrawFire hsome
    have hEraseR : eraseManagers rawR = r.net := hEqR ▸ eraseManagers_coreMap r.net lblR
    rw [hEraseR] at actE hEraseEq
    have hDecR : EdgeDecoration r.net rawR := hEqR ▸ .core lblR
    have hOracleMatch : nativeRhs (o r i j) tagA tagB = some base ∧
        actionOf tagA tagB (candW2PairingBit rA rB) = actionOf tagA tagB (o r i j) := by
      by_cases hfan : tagA = .dupPos ∧ tagB = .dupNeg
      · rcases hfan with ⟨rfl, rfl⟩
        have hBit := faithful rfl hDecR actRaw
        rw [← hBit]
        exact ⟨hnatPhys, rfl⟩
      · have hIrr := oracle_irrelevant_off_fans tagA tagB hfan
        have hbf : (tagA == .dupPos && tagB == .dupNeg) = false := by
          cases tagA <;> cases tagB <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
        refine ⟨?_, by simp [actionOf, hbf]⟩
        cases h1 : candW2PairingBit rA rB <;> cases h2 : o r i j <;> simp_all
    let e := frameOf o r i j tagA tagB
    let s : RefState := ⟨contract nativeSignature r.net i j tagA tagB base, e :: r.past⟩
    have hRefFire : RefFire o r e s := RefFire.fire actE hOracleMatch.1
    have hComFrame : c.commit = some e.action := by
      rw [hcomEq, hOracleMatch.2]; rfl
    have hwf' : raw'.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] :=
      hrawFire.wellFormed hwfR
    have hcl' : RawClean raw' := candW2_live_clean h hrep'
    have hDec' := edgeDecoration_of_zeroManagers_direct (ReachableNodeIds.of_wellFormed hwf') hcl'.1
    have hRelS : CandW2Related s h :=
      ⟨eraseManagers raw', raw', hEraseEq, hrep', hDec'⟩
    have hCorr : CandW2Corresponds r g c h e :=
      ⟨rfl, hComFrame, rel, s, refFire_to_pairingOracle hRefFire, hRelS⟩
    exact ⟨e, s, hComFrame, hCorr, hRefFire, hRelS⟩
  replayStep := by
    intro faithful r e s g rel fire
    obtain ⟨lblR, rawR, hrepR, hwfR, hEqR⟩ := candW2_related_canonical_rep rel
    have hDecR : EdgeDecoration r.net rawR := hEqR ▸ .core lblR
    cases fire with
    | @fire i j tagA tagB base actBase hnatO =>
      let rA := lblR i tagA
      let rB := lblR j tagB
      have actRaw : ActiveAt (cellSignature CandW2Record CandW2Mgr) rawR i j (.core tagA rA) (.core tagB rB) := by
        rw [hEqR]
        exact ⟨actBase.1,
          List.mem_map.mpr ⟨(i, tagA), actBase.2.1, rfl⟩,
          List.mem_map.mpr ⟨(j, tagB), actBase.2.2.1, rfl⟩,
          actBase.2.2.2.1, actBase.2.2.2.2.1, actBase.2.2.2.2.2⟩
      have hRuleMatch : ∃ patch,
          candW2Rule (.core tagA rA) (.core tagB rB) = some patch ∧
          nativeRhs (candW2PairingBit rA rB) tagA tagB = some base ∧
          patch.commit = some (actionOf tagA tagB (o r i j)) := by
        have hpa : tagA.principal = .pos := actBase.2.2.2.1
        have hnb : tagB.principal = .neg := actBase.2.2.2.2.1
        have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
        by_cases hfan : tagA = .dupPos ∧ tagB = .dupNeg
        · rcases hfan with ⟨rfl, rfl⟩
          have hBit := faithful rfl hDecR actRaw
          refine ⟨⟨decorateCommitRhs .dupPos .dupNeg (candW2PairingBit rA rB) rA rB base,
                   some (actionOf .dupPos .dupNeg (candW2PairingBit rA rB))⟩, ?_, ?_, ?_⟩
          · unfold candW2Rule; simp [hcond, hBit, hnatO]
          · rw [hBit]; exact hnatO
          · rw [hBit]
        · obtain ⟨base', hnat', hrule'⟩ := candW2Rule_nonFan_exact o r i j tagA tagB hpa hnb hfan rA rB
          rw [hnatO] at hnat'; cases hnat'
          have hIrr := oracle_irrelevant_off_fans tagA tagB hfan
          have hnatP : nativeRhs (candW2PairingBit rA rB) tagA tagB = some base := by
            cases h1 : candW2PairingBit rA rB <;> cases h2 : o r i j <;> simp_all
          exact ⟨_, hrule', hnatP, rfl⟩
      obtain ⟨patch, hchoice, hnatP, hcomP⟩ := hRuleMatch
      let raw' := contract (cellSignature CandW2Record CandW2Mgr) rawR i j (.core tagA rA) (.core tagB rB) patch.rhs
      let c : Charge := ⟨patch.commit, managerCount patch.rhs⟩
      have hFireG : Fire candW2Impl.toMachine g.val c (graphOf raw') := by
        rw [← hrepR]
        exact Fire.fire actRaw hchoice
      obtain ⟨h, hEqH, hStepH⟩ := live_admits hFireG
      have hEraseR : eraseManagers rawR = r.net := hEqR ▸ eraseManagers_coreMap r.net lblR
      have hErase' : graphOf (eraseManagers raw') =
          graphOf (contract nativeSignature r.net i j tagA tagB base) := by
        have := candW2_commit_eraseManagers hwfR actRaw hnatP hchoice
        rwa [hEraseR] at this
      have hwf' : raw'.WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] :=
        contract_wellFormed hwfR actRaw (candW2Rule_typed _ _ _ hchoice)
      have hcl' : RawClean raw' := candW2_live_clean h hEqH.symm
      have hDec' := edgeDecoration_of_zeroManagers_direct (ReachableNodeIds.of_wellFormed hwf') hcl'.1
      have hRelS : CandW2Related ⟨contract nativeSignature r.net i j tagA tagB base,
          frameOf o r i j tagA tagB :: r.past⟩ h :=
        ⟨eraseManagers raw', raw', hErase', hEqH.symm, hDec'⟩
      have hCorr : CandW2Corresponds r g c h (frameOf o r i j tagA tagB) :=
        ⟨rfl, hcomP, rel, _, refFire_to_pairingOracle (RefFire.fire actBase hnatO), hRelS⟩
      exact ⟨[], g, c, h, .nil, rfl, rel, hStepH, hcomP, hCorr, hRelS⟩

/-- **9/10 `S8S10.Refinement` Closure Theorem**:
    `CandW2ErasureTransport` is now UNCONDITIONALLY DISCHARGED for EVERY oracle `o`!
    The ENTIRE `S8S10.Refinement o candW2Impl readsDecorated bareReferenceObservation` obligation
    now reduces to the SINGLE scalar pairing equation `CandW2FanOracleFaithful o`! -/
def candW2_refinement_9_of_10 {o : Oracle} (faithful : CandW2FanOracleFaithful o) :
    Refinement o candW2Impl readsDecorated bareReferenceObservation :=
  buildCandW2Refinement (candW2_erasureTransport o) faithful

end S8S10.Candidate101W2.B3Closure


/-! ============================================================================
    PART 6 — Exact `PureFPlus` Pairing Oracle (`pureFPlusOracle`),
             `10/10` Complete `S8S10.Refinement`, & Oracle-Transfer Transport
    ============================================================================ -/

namespace S8S10.Candidate101W2.B3Closure

open S8S10
open S8S10.ContractInventory
open S8S10.ContractWire
open S8S10.ContractWire.Connectivity
open S8S10.ContractWirePath
open S8S10.FanNativeWires (ends deg)
open S8S10.W2Helpers
open S8S10.RAMPotential
open S8S10.RAMPotentialW2
open S8S10.Candidate101W2
open S8S10.Candidate101W2.RefinementAdvance
open S8S10.Candidate101W2.ManagerErasure
open S8S10.RepresentativeLift
open S8S10.Schedule

/-! ### 6.1 Concrete `PureFPlus` Pairing Oracle (`pureFPlusOracle : S8S10.Oracle`) -/

/-- Exact one-frame advance of the unbounded Thompson-`F⁺` coordinate record map. -/
def candW2Advance (old : Nat → Tag → CandW2Record) (f : Frame) (id : Nat) (tag : Tag) : CandW2Record :=
  if id < f.before.nextId then old id tag
  else childCoreRecord (old f.positiveId f.action.positive) (old f.negativeId f.action.negative) tag

/-- Reconstruct the exact `CandW2Record` coordinate map from a finite reference history. -/
def candW2History : List Frame → Nat → Tag → CandW2Record
  | [] => candW2InitRecord
  | f :: fs => candW2Advance (candW2History fs) f

/-- Record coordinate table at reference state `r : RefState`. -/
def candW2Records (r : RefState) : Nat → Tag → CandW2Record :=
  candW2History r.past

/-- **Concrete `PureFPlus` Pairing Oracle (`pureFPlusOracle : S8S10.Oracle`)**:
    Evaluates `candW2Impl`'s exact Thompson-`F⁺` group-action pairing rule `candW2PairingBit`
    on the unbounded `Nat`-handle coordinates reconstructed at `(i, .dupPos)` and `(j, .dupNeg)`. -/
def pureFPlusOracle : Oracle :=
  fun r i j => candW2PairingBit (candW2Records r i .dupPos) (candW2Records r j .dupNeg)

/-- Canonical `candW2Impl` net decoded from a reference state `r : RefState`. -/
def candW2Decode (r : RefState) : Net CandW2Cell :=
  ⟨r.net.nodes.map (fun (i, a) => (i, .core a (candW2Records r i a))), r.net.wires⟩

theorem candW2Records_acc_false (r : RefState) (id : Nat) (tag : Tag) :
    (candW2Records r id tag).acc0 = false ∧ (candW2Records r id tag).acc1 = false := by
  unfold candW2Records
  induction r.past generalizing id tag with
  | nil => simp [candW2History, candW2InitRecord]
  | cons f fs ih =>
    unfold candW2History candW2Advance
    split
    · exact ih id tag
    · cases tag <;> simp [childCoreRecord]

theorem candW2Decode_initial (A : Placement) (t : Term) :
    candW2Decode (refInit A t) = candW2Impl.initial A t := rfl

theorem wellFormed_coreMap {R M : Type} {base : Net Tag} {boundary : List Polarity}
    (wf : base.WellFormed nativeSignature boundary) (lbl : Nat → Tag → R) :
    (⟨base.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), base.wires⟩ : Net (Cell R M)).WellFormed
      (cellSignature R M) boundary := by
  let g : Net (Cell R M) := ⟨base.nodes.map (fun (i, a) => (i, Cell.core a (lbl i a))), base.wires⟩
  have hFst : g.nodes.map Prod.fst = base.nodes.map Prod.fst := by
    dsimp only [g]; rw [List.map_map]; rfl
  have hPL : g.portList (cellSignature R M) boundary = base.portList nativeSignature boundary := by
    unfold Net.portList; dsimp only [g]
    congr 1
    rw [List.flatMap_map]
    induction base.nodes with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨n, a⟩
      simp only [List.flatMap_cons, ih]; rfl
  unfold Net.WellFormed Net.wellFormedB Net.polarized at wf ⊢
  change (decide (g.nodes.map Prod.fst).Nodup && decide (g.wires.flatMap fun (u, v) => [u, v]).Nodup &&
    (g.portList (cellSignature R M) boundary).all (fun entry => (g.wires.flatMap fun (u, v) => [u, v]).contains entry.1) &&
    g.wires.all fun (u, v) =>
      match (g.portList (cellSignature R M) boundary).lookup u,
            (g.portList (cellSignature R M) boundary).lookup v with
      | some p, some q => p.flip == q | _, _ => false) = true
  rw [hFst, hPL]
  exact wf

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

theorem candW2Decode_contract {r : RefState} {i j : Nat} {tagA tagB : Tag} {base : Net Tag}
    (act : ActiveAt nativeSignature r.net i j tagA tagB)
    (hnat : nativeRhs (pureFPlusOracle r i j) tagA tagB = some base) :
    let rA := candW2Records r i tagA
    let rB := candW2Records r j tagB
    let e := frameOf pureFPlusOracle r i j tagA tagB
    let s : RefState := ⟨contract nativeSignature r.net i j tagA tagB base, e :: r.past⟩
    let rhs := decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base
    candW2Rule (.core tagA rA) (.core tagB rB) = some ⟨rhs, some e.action⟩ ∧
    contract (cellSignature CandW2Record CandW2Mgr) (candW2Decode r) i j (.core tagA rA) (.core tagB rB) rhs =
      candW2Decode s := by
  intro rA rB e s rhs
  have hpa : tagA.principal = .pos := act.2.2.2.1
  have hnb : tagB.principal = .neg := act.2.2.2.2.1
  have hcond : (tagA.principal != .pos || tagB.principal != .neg) = false := by simp [hpa, hnb]
  have hNatEq : nativeRhs (candW2PairingBit rA rB) tagA tagB = some base := by
    by_cases hfan : tagA = .dupPos ∧ tagB = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩; exact hnat
    · have hIrr := oracle_irrelevant_off_fans tagA tagB hfan
      cases h1 : candW2PairingBit rA rB <;> cases h2 : pureFPlusOracle r i j <;> simp_all
  have hActEq : actionOf tagA tagB (candW2PairingBit rA rB) = e.action := by
    by_cases hfan : tagA = .dupPos ∧ tagB = .dupNeg
    · rcases hfan with ⟨rfl, rfl⟩; rfl
    · have hbf : (tagA == .dupPos && tagB == .dupNeg) = false := by
        cases tagA <;> cases tagB <;> first | rfl | exact (hfan ⟨rfl, rfl⟩).elim
      simp [e, frameOf, actionOf, hbf]
  have hRule : candW2Rule (.core tagA rA) (.core tagB rB) = some ⟨rhs, some e.action⟩ := by
    unfold candW2Rule
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hNatEq, hActEq]
    rfl
  refine ⟨hRule, ?_⟩
  have hA : rA.acc0 = false ∧ rA.acc1 = false := candW2Records_acc_false r i tagA
  have hB : rB.acc0 = false ∧ rB.acc1 = false := candW2Records_acc_false r j tagB
  have hRhsClean : rhs = base.mapLabels (fun t => .core t (childCoreRecord rA rB t)) := by
    dsimp only [rhs]
    unfold decorateCommitRhs
    simp only [hA.1, hA.2, hB.1, hB.2, Bool.false_eq_true, ↓reduceIte,
      fuseAuxFlags, optAttachPinMgr]
    cases tagA <;> cases tagB <;> try rfl
    cases candW2PairingBit rA rB <;> rfl
  have hNext : (candW2Decode r).nextId = r.net.nextId := nextId_coreMap r.net (candW2Records r)
  have hRhsWires : rhs.wires = base.wires := by rw [hRhsClean]; rfl
  unfold contract
  dsimp only [s, cellSignature, nativeSignature]
  rw [hNext, hRhsWires]
  unfold candW2Decode
  dsimp only
  refine Net.mk.injEq .. |>.mpr ⟨?_, rfl⟩
  rw [hRhsClean]
  unfold Net.mapLabels contract
  dsimp only
  rw [List.map_append, List.map_map]
  congr 1
  · -- Surviving old nodes: `n < r.net.nextId = e.before.nextId`, so `candW2Records s n a = candW2Records r n a`
    have hAux : ∀ (xs : List (Nat × Tag)), (∀ p ∈ xs, p.1 < r.net.nextId) →
        (xs.map (fun (n, a) => (n, Cell.core (Manager := CandW2Mgr) a (candW2Records r n a)))).filter
          (fun p => p.1 != i && p.1 != j) =
        (xs.filter (fun p => p.1 != i && p.1 != j)).map
          (fun (n, a) => (n, Cell.core (Manager := CandW2Mgr) a (candW2Records s n a))) := by
      intro xs hlt
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨n, a⟩
        have hn : n < r.net.nextId := hlt (n, a) List.mem_cons_self
        have htl : ∀ p ∈ tl, p.1 < r.net.nextId := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
        have hRecEq : candW2Records s n a = candW2Records r n a := by
          simp [s, candW2Records, candW2History, candW2Advance, e, frameOf, hn]
        simp only [List.map_cons, List.filter_cons]
        by_cases hc : (n != i && n != j) = true
        · simp [hc, hRecEq, ih htl]
        · have hcf : (n != i && n != j) = false := by cases h' : (n != i && n != j) <;> simp_all
          simp [hcf, ih htl]
    exact hAux r.net.nodes (fun p hp => r.net.lt_nextId_of_mem hp)
  · -- Newborn nodes: `¬ (r.net.nextId + k < r.net.nextId)`, so `candW2Records s = childCoreRecord rA rB`
    rw [List.map_map]
    refine List.map_congr_left fun ⟨k, t⟩ _ => ?_
    have hge : ¬ r.net.nextId + k < r.net.nextId := by omega
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    have hRecNew : candW2Records s (r.net.nextId + k) t = childCoreRecord rA rB t := by
      simp [s, candW2Records, candW2History, candW2Advance, e, frameOf, actionOf, hge, rA, rB]
    exact congrArg (Cell.core t) hRecNew.symm

/-! ### 6.2 `10/10` COMPLETE `S8S10.Refinement pureFPlusOracle candW2Impl`! -/

/-- **`10/10` COMPLETE UPSTREAM `S8S10.Refinement` FOR UNBOUNDED-HANDLE `candW2Impl`!**
    ZERO open fields, ZERO `sorry`, ZERO custom axioms! -/
def candW2_full_refinement_10_of_10 :
    Refinement pureFPlusOracle candW2Impl readsDecorated bareReferenceObservation where
  enabled := candW2_enabledTotal
  wiring := Live.has_wellFormed
  related r g := r.net.WellFormed nativeSignature [.neg] ∧ graphOf (candW2Decode r) = g.val
  corresponds := CandW2Corresponds
  initial A t ht := ⟨compileRoot_wellFormed A t ht, rfl⟩
  forward := by
    rintro r g c h ⟨wfR, hrep⟩ step
    have hwfDec : (candW2Decode r).WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] :=
      wellFormed_coreMap wfR (candW2Records r)
    have hStepF : Fire candW2Impl.toMachine (graphOf (candW2Decode r)) c h.val := by
      rw [hrep]; exact step
    obtain ⟨raw', hrawFire, hrep'⟩ := RepresentativeLift.lift_step (.of_wellFormed hwfDec) hStepF
    cases hrawFire with
    | @fire i j a b patch enabled choice =>
      have hExtract : ∀ {n : Nat} {cell : CandW2Cell},
          (n, cell) ∈ (candW2Decode r).nodes →
          ∃ tag, (n, tag) ∈ r.net.nodes ∧ cell = .core tag (candW2Records r n tag) := by
        intro n cell hmem
        obtain ⟨⟨k, t⟩, hk, heq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨t, hk, rfl⟩
      obtain ⟨tagA, hMemA, rfl⟩ := hExtract enabled.2.1
      obtain ⟨tagB, hMemB, rfl⟩ := hExtract enabled.2.2.1
      have actBase : ActiveAt nativeSignature r.net i j tagA tagB :=
        ⟨enabled.1, hMemA, hMemB, enabled.2.2.2.1, enabled.2.2.2.2.1, enabled.2.2.2.2.2⟩
      have hTot := nativeRhs_total tagA tagB actBase.2.2.2.1 actBase.2.2.2.2.1 (pureFPlusOracle r i j)
      cases hnat : nativeRhs (pureFPlusOracle r i j) tagA tagB with
      | none => simp [hnat] at hTot
      | some base =>
        obtain ⟨hRule, hContract⟩ := candW2Decode_contract actBase hnat
        have hChoice' : candW2Rule (.core tagA (candW2Records r i tagA)) (.core tagB (candW2Records r j tagB)) =
            some patch := choice
        rw [hRule, Option.some.injEq] at hChoice'
        subst hChoice'
        let e := frameOf pureFPlusOracle r i j tagA tagB
        let s : RefState := ⟨contract nativeSignature r.net i j tagA tagB base, e :: r.past⟩
        have hRefFire : RefFire pureFPlusOracle r e s := RefFire.fire actBase hnat
        have hwfS : s.net.WellFormed nativeSignature [.neg] := hRefFire.wellFormed wfR
        have hrepS : graphOf (candW2Decode s) = h.val := hContract.symm ▸ hrep'
        have hRelR : CandW2Related r g := ⟨r.net, candW2Decode r, rfl, hrep, .core (candW2Records r)⟩
        have hRelS : CandW2Related s h := ⟨s.net, candW2Decode s, rfl, hrepS, .core (candW2Records s)⟩
        exact .inr ⟨e, s, rfl, ⟨rfl, rfl, hRelR, s, refFire_to_pairingOracle hRefFire, hRelS⟩,
          hRefFire, hwfS, hrepS⟩
  replay := by
    rintro r e s g ⟨wfR, hrep⟩ fire
    cases fire with
    | @fire i j tagA tagB base actBase hnat =>
      obtain ⟨hRule, hContract⟩ := candW2Decode_contract actBase hnat
      let rA := candW2Records r i tagA
      let rB := candW2Records r j tagB
      let rhs := decorateCommitRhs tagA tagB (candW2PairingBit rA rB) rA rB base
      let e' := frameOf pureFPlusOracle r i j tagA tagB
      let s' : RefState := ⟨contract nativeSignature r.net i j tagA tagB base, e' :: r.past⟩
      have actDec : ActiveAt (cellSignature CandW2Record CandW2Mgr) (candW2Decode r) i j
          (.core tagA rA) (.core tagB rB) :=
        ⟨actBase.1,
         List.mem_map.mpr ⟨(i, tagA), actBase.2.1, rfl⟩,
         List.mem_map.mpr ⟨(j, tagB), actBase.2.2.1, rfl⟩,
         actBase.2.2.2.1, actBase.2.2.2.2.1, actBase.2.2.2.2.2⟩
      have hFireG : Fire candW2Impl.toMachine g.val
          ⟨some e'.action, managerCount rhs⟩ (graphOf (candW2Decode s')) := by
        rw [← hrep, ← hContract]
        exact Fire.fire (B := candW2Impl.toMachine) actDec hRule
      obtain ⟨h, hEqH, hStepH⟩ := live_admits hFireG
      have hwfS : s'.net.WellFormed nativeSignature [.neg] := (RefFire.fire actBase hnat).wellFormed wfR
      have hRelR : CandW2Related r g := ⟨r.net, candW2Decode r, rfl, hrep, .core (candW2Records r)⟩
      have hRelS : CandW2Related s' h := ⟨s'.net, candW2Decode s', rfl, hEqH.symm, .core (candW2Records s')⟩
      have hCorr : CandW2Corresponds r g ⟨some e'.action, managerCount rhs⟩ h e' :=
        ⟨rfl, rfl, hRelR, s', refFire_to_pairingOracle (RefFire.fire actBase hnat), hRelS⟩
      exact ⟨[], g, ⟨some e'.action, managerCount rhs⟩, h, .nil, rfl, ⟨wfR, hrep⟩, hStepH,
        rfl, hCorr, hwfS, hEqH.symm⟩
  finish := by
    rintro r g ⟨wfR, hrep⟩ stop
    refine ⟨[], g, .nil, rfl, ⟨wfR, hrep⟩, ?_⟩
    have hNoPairR : NoActivePair nativeSignature r.net := (ref_terminal_iff pureFPlusOracle r).mp stop
    intro g' ⟨c, hStep⟩
    have hwfDec : (candW2Decode r).WellFormed (cellSignature CandW2Record CandW2Mgr) [.neg] :=
      wellFormed_coreMap wfR (candW2Records r)
    have hStepF : Fire candW2Impl.toMachine (graphOf (candW2Decode r)) c g'.val := by
      rw [hrep]; exact hStep
    obtain ⟨_, hrawFire, _⟩ := RepresentativeLift.lift_step (.of_wellFormed hwfDec) hStepF
    cases hrawFire with
    | @fire i j a b _ enabled _ =>
      obtain ⟨⟨i', tagA⟩, hMemA, heqA⟩ := List.mem_map.mp enabled.2.1
      obtain ⟨⟨j', tagB⟩, hMemB, heqB⟩ := List.mem_map.mp enabled.2.2.1
      simp only [Prod.mk.injEq] at heqA heqB
      rcases heqA with ⟨rfl, rfl⟩
      rcases heqB with ⟨rfl, rfl⟩
      exact hNoPairR i' j' tagA tagB ⟨enabled.1, hMemA, hMemB,
        enabled.2.2.2.1, enabled.2.2.2.2.1, enabled.2.2.2.2.2⟩
  observe := by
    rintro r g ⟨_, hrep⟩ _ v
    exact candW2_observe ⟨r.net, candW2Decode r, rfl, hrep, .core (candW2Records r)⟩ v
  diamond := PhysicalSquare.live_diamond candW2Impl

/-- **UNCONDITIONAL** upstream physical-step, log-width RAM, near-linear RAM (`c = 1, C = 609`),
    and polynomial RAM (`k = 2`) certificates for `candW2Impl` under `pureFPlusOracle`! -/
theorem candW2_pureFPlus_unconditional_ram_certs :
    LinearAmortized pureFPlusOracle candW2Impl ∧
    CostBound pureFPlusOracle candW2Impl (Cost.linear 21) ∧
    LogWidthRAM candW2Impl candW2CostModel ∧
    NearLinearRAM pureFPlusOracle candW2Impl candW2CostModel ∧
    PolyRAM pureFPlusOracle candW2Impl candW2CostModel := by
  have hLin := candW2_prefixCert.linearAmortized candW2_full_refinement_10_of_10 (fun n => by omega)
  have hCost21 : CostBound pureFPlusOracle candW2Impl (Cost.linear 21) :=
    (candW2_prefixCert.costBound candW2_full_refinement_10_of_10).weaken
      (fun n u => by unfold Cost.linear; omega)
  obtain ⟨hNearLin, hPoly⟩ := candW2_nearLinearRAM candW2_full_refinement_10_of_10
  exact ⟨hLin, hCost21, candW2_logWidthRAM, hNearLin, hPoly⟩

/-! ### 6.3 Oracle-Transfer Transport Lemma & Master End-to-End Closure -/

private def PureFPlusReached (r : RefState) : Prop :=
  ∃ A t k, t.Closed ∧ Steps (RefStep pureFPlusOracle) k (refInit A t) r

private theorem pureFPlusReached_snoc {r s : RefState} {e : Frame}
    (hr : PureFPlusReached r) (step : RefFire pureFPlusOracle r e s) : PureFPlusReached s := by
  obtain ⟨A, t, k, ct, path⟩ := hr
  exact ⟨A, t, k + 1, ct, path.snoc ⟨_, step⟩⟩

private theorem pureFPlusReached_fire_iff {o : Oracle} {r s : RefState} {e : Frame}
    (hr : PureFPlusReached r) (agree : OracleTransport.AgreeOnRuns pureFPlusOracle o) :
    RefFire pureFPlusOracle r e s ↔ RefFire o r e s := by
  obtain ⟨_, _, _, ct, pre⟩ := hr
  exact ⟨fun step => OracleTransport.fire step o (fun p n live => (agree ct pre p n live).symm),
         fun step => OracleTransport.fire step pureFPlusOracle (agree ct pre)⟩

/-- **ORACLE-TRANSFER TRANSPORT LEMMA (`candW2_refinement_of_oracle_agree`)**:
    For ANY target reference oracle `o : Oracle`, agreeing with `pureFPlusOracle` on reachable
    fan pairs (`OracleTransport.AgreeOnRuns pureFPlusOracle o`) IMMEDIATELY yields the complete
    `10/10` upstream `S8S10.Refinement o candW2Impl readsDecorated bareReferenceObservation`! -/
def candW2_refinement_of_oracle_agree {o : Oracle}
    (agree : OracleTransport.AgreeOnRuns pureFPlusOracle o) :
    Refinement o candW2Impl readsDecorated bareReferenceObservation where
  enabled := candW2_full_refinement_10_of_10.enabled
  wiring := candW2_full_refinement_10_of_10.wiring
  related r g := candW2_full_refinement_10_of_10.related r g ∧ PureFPlusReached r
  corresponds := candW2_full_refinement_10_of_10.corresponds
  initial A t ct := ⟨candW2_full_refinement_10_of_10.initial A t ct, A, t, 0, ct, .nil⟩
  forward := by
    rintro r g c h ⟨rel, pre⟩ step
    rcases candW2_full_refinement_10_of_10.forward rel step with silent | ⟨f, u, paid, site, e, after⟩
    · exact .inl ⟨silent.1, silent.2, pre⟩
    · exact .inr ⟨f, u, paid, site, (pureFPlusReached_fire_iff pre agree).mp e,
        after, pureFPlusReached_snoc pre e⟩
  replay := by
    rintro r f u g ⟨rel, pre⟩ otherEdge
    have edge := (pureFPlusReached_fire_iff pre agree).mpr otherEdge
    obtain ⟨cs, m, c, h, path, silent, mid, step, paid, site, after⟩ :=
      candW2_full_refinement_10_of_10.replay rel edge
    exact ⟨cs, m, c, h, path, silent, ⟨mid, pre⟩, step, paid, site, after,
      pureFPlusReached_snoc pre edge⟩
  finish := by
    rintro r g ⟨rel, pre⟩ stop
    have stopP : Terminal (RefStep pureFPlusOracle) r :=
      (ref_terminal_iff pureFPlusOracle r).mpr ((ref_terminal_iff o r).mp stop)
    obtain ⟨cs, h, path, silent, after, done_⟩ :=
      candW2_full_refinement_10_of_10.finish rel stopP
    exact ⟨cs, h, path, silent, ⟨after, pre⟩, done_⟩
  observe := fun h => candW2_full_refinement_10_of_10.observe h.1
  diamond := candW2_full_refinement_10_of_10.diamond

/-- Symmetric version: agreeing on `o`'s reachable fan pairs (`AgreeOnRuns o pureFPlusOracle`). -/
def candW2_refinement_of_target_oracle_agree {o : Oracle}
    (agree : OracleTransport.AgreeOnRuns o pureFPlusOracle) :
    Refinement o candW2Impl readsDecorated bareReferenceObservation :=
  candW2_refinement_of_oracle_agree agree.symm

/-- Pointwise identity corollary: `pureFPlusOracle = o` immediately gives `10/10` `Refinement o`. -/
def candW2_refinement_of_oracle_eq {o : Oracle}
    (heq : ∀ r i j, pureFPlusOracle r i j = o r i j) :
    Refinement o candW2Impl readsDecorated bareReferenceObservation :=
  candW2_refinement_of_oracle_agree (fun _ _ _ _ _ => heq _ _ _)

/-- **MASTER END-TO-END MODEL W2 CLOSURE (`candW2_end_to_end_from_oracle_and_adequacy`)**:
    Given ONLY:
    1. Upstream `ReferenceAdequate meaning o bareReferenceObservation` (`O1–O4`), and
    2. The SINGLE mathematical identity `OracleTransport.AgreeOnRuns pureFPlusOracle o`
       (`pureFPlusOracle = o` on reachable active fan pairs),
    unbounded-handle `candW2Impl` IMMEDIATELY satisfies ALL SEVEN live upstream theorems:
    `MeetsSpec`, `LinearAmortized`, `LogWidthRAM`, `NearLinearRAM (c=1, C=609)`, `PolyRAM (k=2)`,
    `completed_sound`, and `frozen_all_schedules`! -/
theorem candW2_end_to_end_from_oracle_and_adequacy
    {meaning : Paired} {o : Oracle}
    (base : ReferenceAdequate meaning o bareReferenceObservation)
    (agree : OracleTransport.AgreeOnRuns pureFPlusOracle o) :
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
  let sim := candW2_refinement_of_oracle_agree agree
  have hLinPhys : LinearAmortized o candW2Impl :=
    candW2_prefixCert.linearAmortized sim (fun n => by omega)
  have hCost21 : CostBound o candW2Impl (Cost.linear 21) :=
    (candW2_prefixCert.costBound sim).weaken (fun n u => by unfold Cost.linear; omega)
  have hMeets : MeetsSpec meaning o candW2Impl candW2Interpretation readsDecorated
      (Cost.linear 21) bareReferenceObservation :=
    ⟨base, hCost21, sim,
      fun r g hrel => ⟨r.net, candW2Decode r, rfl, hrel.1.2, .core (candW2Records r)⟩,
      fun r g c h e hcorr => ⟨g, h, rfl, rfl, hcorr⟩⟩
  obtain ⟨hNearLin, hPoly⟩ := candW2_nearLinearRAM sim
  refine ⟨hMeets, hLinPhys, candW2_logWidthRAM, hNearLin, hPoly, ?_, ?_⟩
  · intro A t cs h ht run stop
    exact completed_sound base sim ht run stop
  · intro t v ht nf
    exact frozen_all_schedules base sim ht nf

end S8S10.Candidate101W2.B3Closure
