import S8S10.PrefixCostCertificate

/-!
# Track A Extended Cost Model Blueprint: `RAMCostCertificate`

This Lean 4 specification blueprint extends `S8S10/Machine.lean`, `S8S10/PhysicalCosts.lean`,
`S8S10/Problem.lean`, and `S8S10/PrefixCostCertificate.lean` to separate:
  1. **Physical step & manager-birth work** (`S8S10.Cost.work`), where `PrefixCost.Certificate`
     already establishes unconditional `O(n + u)` linear amortized bounds for all 10 native tags
     via two-sided absorbing fusion (`w_pure = 4, w_two = 6, rate = 21`).
  2. **Realistic metadata RAM / bit-width work** (`S8S10.RAMCost.work`), where every `Machine`
     must declare `payloadBits : Cell R M → Nat` and `localTime : Cell R M → Cell R M → Nat`
     satisfying no-free-lunch dominance over both physical step+birth cost and output bit allocation.

NOTE: This file is a standalone Track A blueprint inside `sprint_10/10_formal_cost_proofs/`
and does not modify the upstream `s8s10-bookkeeping` repository.
-/

namespace S8S10

open Schedule

/-- Total payload bits across all nodes of a net. -/
def netPayloadBits (payloadBits : Cell R M → Nat) (g : Net (Cell R M)) : Nat :=
  (g.nodes.map fun (_, c) => payloadBits c).sum

/-- Peak per-cell payload bit-width across all nodes of a net. -/
def maxPayloadBits (payloadBits : Cell R M → Nat) (g : Net (Cell R M)) : Nat :=
  g.nodes.foldl (fun acc (_, c) => max acc (payloadBits c)) 0

/-- A local interaction-net machine augmented with explicit per-cell space (`payloadBits`)
    and per-interaction RAM/bit-operation time (`localTime`).

    Soundness invariants prevent under-reporting:
    - `localTime_dominates_phys`: every firing costs at least `1 + managerCount rhs`,
      ensuring RAM work strictly refines `S8S10.Cost.work`.
    - `localTime_alloc_sound`: every firing costs at least `1 + netPayloadBits rhs`,
      ensuring the machine pays at least 1 bit-op per newly written metadata bit.
    - `payloadBits_manager_pos`: every allocated manager carries at least 1 metadata bit,
      ensuring `managerCount g ≤ netPayloadBits g`. -/
structure TimedMachine (R M : Type) extends Machine R M where
  payloadBits : Cell R M → Nat
  localTime : Cell R M → Cell R M → Nat
  payloadBits_manager_pos : ∀ s m, 1 ≤ payloadBits (.manager s m)
  localTime_dominates_phys : ∀ a b patch, rule a b = some patch →
    1 + managerCount patch.rhs ≤ localTime a b
  localTime_alloc_sound : ∀ a b patch, rule a b = some patch →
    1 + netPayloadBits payloadBits patch.rhs ≤ localTime a b

/-- A timed implementation bundles a `TimedMachine` with its initial edge decoration. -/
structure TimedImplementation (R M : Type) extends Implementation R M, TimedMachine R M where

/-- Per-firing charge carrying both the original physical `Charge` fields
    and the realistic RAM time & newly allocated metadata bits. -/
structure RAMCharge extends Charge where
  time : Nat
  bornBits : Nat
  deriving Repr, DecidableEq

/-- Timed physical firing relation on quotiented graphs `Graph (Cell R M)`.
    Because `localTime a b` and `netPayloadBits rhs` depend solely on the local
    active pair `(a, b)`, independent firings commute with identical `RAMCharge`s. -/
inductive RAMFire (B : TimedMachine R M) :
    Graph (Cell R M) → RAMCharge → Graph (Cell R M) → Prop where
  | fire {g i j a b patch}
      (enabled : ActiveAt (cellSignature R M) g i j a b)
      (choice : B.rule a b = some patch) :
      RAMFire B (graphOf g)
        ⟨⟨patch.commit, managerCount patch.rhs⟩,
         B.localTime a b,
         netPayloadBits B.payloadBits patch.rhs⟩
        (graphOf (contract (cellSignature R M) g i j a b patch.rhs))

/-- Timed firing restricted to reachable (`Live`) configurations. -/
def LiveRAMFire (B : TimedImplementation R M)
    (s : Live B.toImplementation) (c : RAMCharge) (u : Live B.toImplementation) : Prop :=
  RAMFire B.toTimedMachine s.val c u.val

/-- Forget the RAM fields to recover the underlying `LiveFire` step. -/
theorem LiveRAMFire.toLiveFire {B : TimedImplementation R M}
    {s u : Live B.toImplementation} {c : RAMCharge}
    (h : LiveRAMFire B s c u) :
    LiveFire B.toImplementation s c.toCharge u := by
  rcases s with ⟨sg, hs⟩
  rcases u with ⟨ug, hu⟩
  change RAMFire B.toTimedMachine sg c ug at h
  cases h with
  | fire enabled choice => exact Fire.fire enabled choice

/-- Every `LiveRAMFire` step satisfies `1 + c.managers ≤ c.time`. -/
theorem LiveRAMFire.phys_le_time {B : TimedImplementation R M}
    {s u : Live B.toImplementation} {c : RAMCharge}
    (h : LiveRAMFire B s c u) :
    1 + c.managers ≤ c.time := by
  rcases s with ⟨sg, hs⟩
  rcases u with ⟨ug, hu⟩
  change RAMFire B.toTimedMachine sg c ug at h
  cases h with
  | fire _ choice => exact B.localTime_dominates_phys _ _ _ choice

/-- Lift any `Trace (LiveRAMFire B)` to a `Trace (LiveFire B)` on projected `Charge`s. -/
def Schedule.Trace.toPhysical {B : TimedImplementation R M}
    {s u : Live B.toImplementation} {cs : List RAMCharge} :
    Trace (LiveRAMFire B) cs s u →
    Trace (LiveFire B.toImplementation) (cs.map RAMCharge.toCharge) s u
  | .nil => .nil
  | .cons step tail => .cons step.toLiveFire tail.toPhysical

namespace RAMCost

/-- Total RAM work of a run: initial metadata bit allocation plus the sum of
    per-firing `localTime` over all physical interactions (visible and silent). -/
def work (initBits : Nat) (events : List RAMCharge) : Nat :=
  initBits + (events.map RAMCharge.time).sum

theorem work_cons (initBits : Nat) (c : RAMCharge) (cs : List RAMCharge) :
    work initBits (c :: cs) = c.time + work initBits cs := by
  simp only [work, List.map_cons, List.sum_cons]
  omega

/-- Initial metadata bits always dominate initial manager count. -/
theorem managerCount_le_netPayloadBits (B : TimedMachine R M) (g : Net (Cell R M)) :
    managerCount g ≤ netPayloadBits B.payloadBits g := by
  rcases g with ⟨nodes, wires⟩
  unfold managerCount netPayloadBits
  dsimp only
  induction nodes with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    cases c with
    | core tag r =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
      omega
    | manager s m =>
      have hpos := B.payloadBits_manager_pos s m
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ↓reduceIte]
      omega

/-- RAM work of any trace dominates the physical `S8S10.Cost.work` of its projection. -/
theorem physWork_le_ramWork {B : TimedImplementation R M}
    {s u : Live B.toImplementation} {cs : List RAMCharge}
    (init : Net (Cell R M))
    (path : Trace (LiveRAMFire B) cs s u) :
    Cost.work (managerCount init) (cs.map RAMCharge.toCharge) ≤
      work (netPayloadBits B.payloadBits init) cs := by
  have hInit := managerCount_le_netPayloadBits B.toTimedMachine init
  induction path with
  | nil =>
    simpa [Cost.work, Cost.ofRun, work] using hInit
  | cons edge tail ih =>
    have hStep := edge.phys_le_time
    rw [List.map_cons, Cost.charge_transient, work_cons]
    omega

/-- Standard RAM complexity bound functions relative to `(n, u)` where
    `n = (compileRoot A t).nodes.length` and `u` is the reference commit count. -/
def linearBound (c : Nat) : Cost.Bound :=
  fun n u => c * (1 + n + u)

def nearLinearBound (c k : Nat) : Cost.Bound :=
  fun n u => c * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) ^ k

def polyBound (c k : Nat) : Cost.Bound :=
  fun n u => c * (1 + n + u) ^ k

/-- Universal RAM cost bound across ALL placements `A`, closed terms `t`,
    and ALL completed physical schedules, relative to the independent reference `o`. -/
def Bound (o : Oracle) (B : TimedImplementation R M) (F : Cost.Bound) : Prop :=
  ∀ A t (ht : t.Closed) u r cs h,
    Steps (RefStep o) u (refInit A t) r → Terminal (RefStep o) r →
    Trace (LiveRAMFire B) cs (start B.toImplementation A t ht) h →
    Terminal (RunStep B.toImplementation) h →
    work (netPayloadBits B.payloadBits (B.initial A t)) cs ≤
      F (compileRoot A t).nodes.length u

/-- Restricted RAM cost bound on a syntactic/semantic fragment `P : Term → Prop`
    (e.g., Elementary Affine Logic `InEAL`, bounded box-depth, or affine terms). -/
def FragmentBound (P : Term → Prop) (o : Oracle) (B : TimedImplementation R M)
    (F : Cost.Bound) : Prop :=
  ∀ A t (ht : t.Closed), P t → ∀ u r cs h,
    Steps (RefStep o) u (refInit A t) r → Terminal (RefStep o) r →
    Trace (LiveRAMFire B) cs (start B.toImplementation A t ht) h →
    Terminal (RunStep B.toImplementation) h →
    work (netPayloadBits B.payloadBits (B.initial A t)) cs ≤
      F (compileRoot A t).nodes.length u

/-- Strict linear RAM work: `O(n + u)` total bit/RAM operations. -/
def LinearRAM (o : Oracle) (B : TimedImplementation R M) : Prop :=
  ∃ c, Bound o B (linearBound c)

/-- Quasilinear RAM work: `O((n + u) * log^k(2 + n + u))` total RAM operations. -/
def NearLinearRAM (o : Oracle) (B : TimedImplementation R M) : Prop :=
  ∃ c k, Bound o B (nearLinearBound c k)

/-- Polynomial RAM work: `O((n + u)^k)` total RAM operations. -/
def PolyRAM (o : Oracle) (B : TimedImplementation R M) : Prop :=
  ∃ c k, Bound o B (polyBound c k)

/-- Strict linear RAM work on the Elementary Affine Logic (EAL) fragment `inEAL`. -/
def EALLinearRAM (inEAL : Term → Prop) (o : Oracle) (B : TimedImplementation R M) : Prop :=
  ∃ c, FragmentBound inEAL o B (linearBound c)

theorem Bound.weaken {B : TimedImplementation R M}
    (h : Bound o B F) (le : ∀ n u, F n u ≤ F' n u) : Bound o B F' := by
  intro A t ht u r cs g refSteps refStop phys physStop
  exact Nat.le_trans (h A t ht u r cs g refSteps refStop phys physStop) (le _ _)

/-- Hierarchy: `LinearRAM → NearLinearRAM`. -/
theorem LinearRAM.toNearLinear {B : TimedImplementation R M}
    (h : LinearRAM o B) : NearLinearRAM o B := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, 0, hc.weaken ?_⟩
  intro n u
  simp [linearBound, nearLinearBound]

/-- Hierarchy: `LinearRAM → EALLinearRAM` for any fragment `inEAL`. -/
theorem LinearRAM.toEALLinear {B : TimedImplementation R M} (inEAL : Term → Prop)
    (h : LinearRAM o B) : EALLinearRAM inEAL o B := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun A t ht _ u r cs g => hc A t ht u r cs g⟩

/-- Hierarchy: `NearLinearRAM → PolyRAM` (using `Nat.log2 (2 + m) + 1 ≤ 2 + m ≤ 2 * (1 + m)`). -/
theorem NearLinearRAM.toPoly {B : TimedImplementation R M}
    (h : NearLinearRAM o B) : PolyRAM o B := by
  rcases h with ⟨c, k, hc⟩
  refine ⟨c * 2 ^ k, k + 1, hc.weaken ?_⟩
  intro n u
  have hlog : Nat.log2 (2 + n + u) + 1 ≤ 2 * (1 + n + u) := by
    by_cases h0 : n + u = 0
    · have hn : n = 0 := by omega
      have hu : u = 0 := by omega
      subst hn; subst hu; decide
    · have hle : Nat.log2 (2 + n + u) ≤ 2 + n + u := Nat.log2_le_self _
      omega
  have hpow : (Nat.log2 (2 + n + u) + 1) ^ k ≤ (2 * (1 + n + u)) ^ k :=
    Nat.pow_le_pow_left hlog k
  calc
    c * (1 + n + u) * (Nat.log2 (2 + n + u) + 1) ^ k
        ≤ c * (1 + n + u) * (2 * (1 + n + u)) ^ k := Nat.mul_le_mul_left _ hpow
    _ = c * (1 + n + u) * (2 ^ k * (1 + n + u) ^ k) := by rw [Nat.mul_pow]
    _ = (c * 2 ^ k) * (1 + n + u) ^ (k + 1) := by
          rw [Nat.pow_succ]; ac_rfl

/-- Credit granted for one committed interaction under a prefix-dependent `stepRate`. -/
def commitCredit (rate : Nat) (c : RAMCharge) : Nat :=
  if c.commit.isSome then rate else 0

/-- Per-interaction RAM accounting certificate generalizing `PrefixCost.Certificate`.
    The commit credit `stepRate n u` is allowed to grow monotonically with `u`
    (e.g., `O(1)` for `LinearRAM`, `O(polylog(n+u))` for `NearLinearRAM`,
    `O((n+u)^(k-1))` for `PolyRAM`). -/
structure Certificate (B : TimedImplementation R M)
    (initBudget : Nat → Nat) (stepRate : Nat → Nat → Nat) where
  potential : Live B.toImplementation → Nat
  stepRate_mono : ∀ n u₁ u₂, u₁ ≤ u₂ → stepRate n u₁ ≤ stepRate n u₂
  initial : ∀ A t (closed : t.Closed),
    netPayloadBits B.payloadBits (B.initial A t) +
      potential (start B.toImplementation A t closed) ≤
        initBudget (compileRoot A t).nodes.length
  step : ∀ {A t} (closed : t.Closed) {pre} {g h : Live B.toImplementation} {c : RAMCharge},
    Trace (LiveRAMFire B) pre (start B.toImplementation A t closed) g →
    LiveRAMFire B g c h →
    c.time + potential h ≤
      potential g +
        commitCredit (stepRate (compileRoot A t).nodes.length
                               (pre.filterMap fun e => e.commit).length) c

private theorem sum_perm {xs ys : List Nat} (eq : xs.Perm ys) : xs.sum = ys.sum := by
  induction eq with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jk => exact ih.trans jk

/-- Schedule invariance of total RAM work: given `LabelDiamond (LiveRAMFire B)`
    (which holds identically to `PhysicalSquare.labelDiamond` since `localTime` and
    `bornBits` depend only on the local active pair `(a, b)`), any two completed runs
    reach the same terminal graph with permuted `RAMCharge`s and identical `RAMCost.work`. -/
theorem same_ram_cost {B : TimedImplementation R M}
    (diamond : LabelDiamond (LiveRAMFire B))
    {s t u : Live B.toImplementation} {xs ys : List RAMCharge}
    (left : Trace (LiveRAMFire B) xs s t)
    (right : Trace (LiveRAMFire B) ys s u)
    (halt : Terminal (Unlabelled (LiveRAMFire B)) t)
    (stop : Terminal (Unlabelled (LiveRAMFire B)) u)
    (initBits : Nat) :
    t = u ∧ xs.Perm ys ∧ work initBits xs = work initBits ys := by
  obtain ⟨same, perm⟩ := LabelDiamond.agrees diamond left right halt stop
  exact ⟨same, perm, by simp only [work, sum_perm (perm.map RAMCharge.time)]⟩

private theorem filterMap_commit_cons (c : RAMCharge) (cs : List RAMCharge) :
    ((c :: cs).filterMap fun e => e.commit).length =
      (if c.commit.isSome then 1 else 0) + (cs.filterMap fun e => e.commit).length := by
  cases hc : c.commit <;> simp [hc, Nat.add_comm]

/-- Segment RAM work bound by structural induction on `seg` with prefix `pre`. -/
theorem Certificate.segment_bound {B : TimedImplementation R M}
    {initBudget : Nat → Nat} {stepRate : Nat → Nat → Nat}
    (cert : Certificate B initBudget stepRate)
    {A t} (ct : t.Closed) {ps cs : List RAMCharge} {g h : Live B.toImplementation}
    (pre : Trace (LiveRAMFire B) ps (start B.toImplementation A t ct) g)
    (seg : Trace (LiveRAMFire B) cs g h) :
    work 0 cs + cert.potential h ≤
      cert.potential g +
        (cs.filterMap fun e => e.commit).length *
          stepRate (compileRoot A t).nodes.length
            ((ps ++ cs).filterMap fun e => e.commit).length := by
  induction seg generalizing ps with
  | nil => simp [work]
  | @cons g c m tail h edge rest ih =>
    let n := (compileRoot A t).nodes.length
    have hStep := cert.step ct pre edge
    have hRest := ih (pre.append (.cons edge .nil))
    have hAssoc : (ps ++ [c]) ++ tail = ps ++ (c :: tail) := by simp
    rw [hAssoc] at hRest
    have hPreLe : (ps.filterMap fun e => e.commit).length ≤
        ((ps ++ c :: tail).filterMap fun e => e.commit).length := by
      simp [List.filterMap_append]
    have hMono := cert.stepRate_mono n _ _ hPreLe
    have hCreditLe :
        commitCredit (stepRate n (ps.filterMap fun e => e.commit).length) c ≤
          (if c.commit.isSome then 1 else 0) *
            stepRate n ((ps ++ c :: tail).filterMap fun e => e.commit).length := by
      cases hc : c.commit with
      | none => simp [commitCredit, hc]
      | some _ => simpa [commitCredit, hc] using hMono
    dsimp only [n] at hCreditLe
    rw [work_cons, filterMap_commit_cons, Nat.add_mul]
    omega

/-- Prefix RAM work theorem: every finite trace prefix (with `u` exposed commits)
    obeys `work ≤ initBudget n + u * stepRate n u`, with NO termination assumption! -/
theorem Certificate.prefix_bound {B : TimedImplementation R M}
    {initBudget : Nat → Nat} {stepRate : Nat → Nat → Nat}
    (cert : Certificate B initBudget stepRate)
    {A t} (ct : t.Closed) {cs : List RAMCharge} {g : Live B.toImplementation}
    (path : Trace (LiveRAMFire B) cs (start B.toImplementation A t ct) g) :
    work (netPayloadBits B.payloadBits (B.initial A t)) cs + cert.potential g ≤
      initBudget (compileRoot A t).nodes.length +
        (cs.filterMap fun e => e.commit).length *
          stepRate (compileRoot A t).nodes.length (cs.filterMap fun e => e.commit).length := by
  have hSeg := cert.segment_bound ct .nil path
  have hInit := cert.initial A t ct
  simp only [List.nil_append] at hSeg
  unfold work at hSeg ⊢
  omega

/-- **Factorization Theorem (Separating Physical Step Linearity from Metadata RAM Cost):**
    Given:
      1. A physical `PrefixCost.Certificate` with `(budgetPhys, ratePhys)` (already proved
         unconditionally for all 10 tags with `budgetPhys n = 5 * n`, `ratePhys = 21`!), and
      2. A uniform per-step RAM time bound `T_step n u` on every `LiveRAMFire` along any
         prefix with at most `u` commits, plus initial payload bound `initBits ≤ I0 n`,
    the total RAM work of ANY finite prefix with `u` commits is bounded by:
      `RAMCost.work ≤ I0 n + (budgetPhys n + ratePhys * u) * T_step n u`.

    Consequently:
    - `T_step n u = O(1)` (e.g., EAL / bounded-depth)     ⟹ `LinearRAM` / `EALLinearRAM`
    - `T_step n u = O(polylog(n+u))`                      ⟹ `NearLinearRAM`
    - `T_step n u = O(poly(n+u))`                         ⟹ `PolyRAM` -/
theorem factorize_prefix_ram_work
    {B : TimedImplementation R M}
    {budgetPhys : Nat → Nat} {ratePhys : Nat}
    (physCert : PrefixCost.Certificate B.toImplementation budgetPhys ratePhys)
    {I0 : Nat → Nat} {Tstep : Nat → Nat → Nat}
    (hInit : ∀ A t, t.Closed →
      netPayloadBits B.payloadBits (B.initial A t) ≤ I0 (compileRoot A t).nodes.length)
    (hStep : ∀ {A t} (ct : t.Closed) {cs} {g : Live B.toImplementation},
      Trace (LiveRAMFire B) cs (start B.toImplementation A t ct) g →
      ∀ c ∈ cs, c.time ≤ Tstep (compileRoot A t).nodes.length (cs.filterMap fun e => e.commit).length)
    {A t} (ct : t.Closed) {cs : List RAMCharge} {g : Live B.toImplementation}
    (path : Trace (LiveRAMFire B) cs (start B.toImplementation A t ct) g) :
    work (netPayloadBits B.payloadBits (B.initial A t)) cs ≤
      I0 (compileRoot A t).nodes.length +
        (budgetPhys (compileRoot A t).nodes.length +
          ratePhys * (cs.filterMap fun e => e.commit).length) *
        Tstep (compileRoot A t).nodes.length (cs.filterMap fun e => e.commit).length := by
  have hPhys := physCert.prefix ct path.toPhysical
  have hLen : cs.length ≤
      budgetPhys (compileRoot A t).nodes.length +
        ratePhys * (cs.filterMap fun e => e.commit).length := by
    have hCommitEq : ((cs.map RAMCharge.toCharge).filterMap Charge.commit).length =
        (cs.filterMap fun e => e.commit).length := by
      rw [List.filterMap_map]
      rfl
    rw [hCommitEq] at hPhys
    unfold Cost.work Cost.ofRun at hPhys
    simp only [List.length_map] at hPhys
    omega
  have hSum : (cs.map RAMCharge.time).sum ≤
      cs.length * Tstep (compileRoot A t).nodes.length (cs.filterMap fun e => e.commit).length := by
    have hAll := hStep ct path
    clear hPhys hLen path hStep hInit physCert
    generalize Tstep (compileRoot A t).nodes.length (cs.filterMap fun e => e.commit).length = T at hAll ⊢
    induction cs with
    | nil => simp
    | cons c tl ih =>
      have hc : c.time ≤ T := hAll c (List.mem_cons_self ..)
      have htl : (tl.map RAMCharge.time).sum ≤ tl.length * T :=
        ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  unfold work
  exact Nat.add_le_add (hInit A t ct) (Nat.le_trans hSum (Nat.mul_le_mul_right _ hLen))

end RAMCost

end S8S10
