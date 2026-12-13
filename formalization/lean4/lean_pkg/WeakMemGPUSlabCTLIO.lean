/-!
# GPU Weak Memory (`PTX/HSA Acquire-Release`), ABA-Tagged Lock-Free Treiber `FreeList`,
# and Quiescent-Epoch Open-Addressed `CTL_MEMO` Compaction / Resizing
# (`WeakMemGPUSlabCTLIO.lean` — Sprint 28 Track 28M, Candidate 101 / `s8s10-cdd101`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-warning, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 mechanization closing all 3 `[开放]` hardware formalization
frontiers left by Sprint 27 Track 27I (`FlatSlabCTLIOIn4In.lean`):

0. **SECTION 0 — `Init`-Only Primitives, Exact Thompson-$F$ Pure Semantics & Flat-Slab `SlabInv`**:
   - Self-contained `NoDup`, `countEq`, `sumRange`, `setFn`, `rangeList`, and transitive closure `TransClos`.
   - Exact Thompson-$F$ canonical dyadic points `CanonPt`, 6-kind `PureRope`, exact `evalPureRope` / `pureBasePt`,
     and commutative/associative `(u, dupAnn, dupComm)` `Counts`.
   - Fixed-width `u32` flat-slab arena `SlabArena` with generation-tagged `SlabPtr = (idx, gen)`,
     birth-rank DAG acyclicity `SlabInv`, exact conservation `liveCount + freeList.length = capacity`,
     iterative `CTL_ERA`, and 100% zero-leak `fullTeardown`.
1. **PART 1 — Axiomatic GPU Acquire-Release Weak-Memory Model (`PTX/HSA` `po ∪ rf_acq_rel` → `hb`, NO Global SC)**:
   - Explicit `MemEvent` (`NonAtomicWrite`, `NonAtomicRead`, `ReleaseCAS`, `ReleaseStore`, `AcquireLoad`,
     `RelaxedCAS`, `RelaxedLoad`, `WarpFence`), scope hierarchy (`cta`, `gpu`, `sys`), program order `po`,
     reads-from `rf`, synchronizes-with `sw` (both direct Release-Acquire and `WarpFence`-mediated),
     and happens-before `hb = (po ∪ sw)^+`.
   - `theorem_ptx_release_acquire_no_torn_payload`: publishing a 64B (`8 × 8B`) `L1RopeSlot`/`L1BitSlot`
     handle into `CTL_MEMO` or `IO_RING` via `ReleaseCAS` (or `ReleaseStore`) and consuming via `AcquireLoad`
     strictly orders every payload word write before every payload word read in `hb`, guaranteeing
     **zero data races and zero torn reads** without assuming global SC!
   - `theorem_ptx_fence_release_acquire_no_torn_payload`: matching `WarpFence` (`fence.acq_rel.gpu`) corollary.
   - `theorem_relaxed_publish_allows_torn_read`: sharp constructive negative witness proving that relaxing
     publication/observation to `RelaxedCAS`/`RelaxedLoad` admits a valid weak-memory execution with a
     genuine **torn 64B read** (mixed uninitialized `0` and written words) and explicit `DataRace`!
2. **PART 2 — ABA-Tagged Lock-Free Treiber-Stack `FreeList` Coupled with Dynamic Redex Creation**:
   - Lock-free `TaggedHead = (idx, tag)` with `casPop` (`(i, g) ↦ (next[i], g + 1)`) and `casPush`
     (`(h, g) ↦ (i, g + 1)`), coupled with dynamic Layer-0 redex creation & consumption (`dup >< dup`
     commutation / `app >< lam` rewiring).
   - `theorem_treiber_cas_no_double_alloc_and_no_lost_slot`: exact multiset partition invariant
     `NoDup (allocated ++ freeStack)`, `countEq (allocated ++ freeStack) i = 1` for all `i < cap`,
     zero double-allocation, zero lost slots, and valid dynamic redexes across arbitrary multi-warp interleavings.
   - `theorem_treiber_aba_immunity`: monotonic `tag` counter unconditionally rejects stale-head ABA
     `casPop` even after slot `i` is popped, reused (`next[i]` mutated), and re-pushed onto the stack head
     (paired with `theorem_untagged_cas_aba_corruption_witness` proving untagged `idx`-only CAS fails!).
3. **PART 3 — Quiescent-Epoch `CTL_MEMO` Open-Addressed Compaction & Doubling Resizing**:
   - Open-addressed hash table with `empty` / `tombstone` / `occupied` buckets, linear probing over
     arbitrary hash function `hashKey`, tombstone eviction, and quiescent-epoch doubling rehash
     (`resizeTable`, `newCap = 2 * oldCap`, skipping tombstones and re-inserting all live entries).
   - `theorem_epoch_compaction_preserves_lookup_and_confluence`: proves exact lookup & denotation
     preservation for EVERY live key, deduplication soundness (`uniqueKeys`), tombstone count drops to `0`,
     load factor `≤ 50%`, exact `SlabInv` RC & 100% zero-leak teardown preservation, and full coupled
     S8S10 observational confluence (`hwEquiv` & exact `(u, dupAnn, dupComm)` invariance)!
-/

namespace S8S10.WeakMemGPUSlabCTLIO

/-! ============================================================================
    SECTION 0 — `Init`-Only Utilities, Thompson-$F$ Pure Semantics & Flat-Slab `SlabInv`
    ============================================================================ -/

/-- Inductive duplicate-free predicate (`Init`-only). -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {l : List α} : a ∉ l → NoDup l → NoDup (a :: l)

/-- Exact occurrence counter in a list. -/
def countEq {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, y => (if x = y then 1 else 0) + countEq xs y

@[simp] theorem countEq_nil {α : Type} [DecidableEq α] (y : α) :
    countEq ([] : List α) y = 0 := rfl

@[simp] theorem countEq_cons {α : Type} [DecidableEq α] (x y : α) (xs : List α) :
    countEq (x :: xs) y = (if x = y then 1 else 0) + countEq xs y := rfl

theorem countEq_append {α : Type} [DecidableEq α] (l1 l2 : List α) (y : α) :
    countEq (l1 ++ l2) y = countEq l1 y + countEq l2 y := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [List.cons_append, ih, Nat.add_assoc]

theorem countEq_pos_iff_mem {α : Type} [DecidableEq α] (l : List α) (y : α) :
    0 < countEq l y ↔ y ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxy : x = y
    · subst hxy; simp; omega
    · simp [hxy, ih, Ne.symm hxy]

theorem countEq_eq_zero_of_not_mem {α : Type} [DecidableEq α] {l : List α} {y : α}
    (h : y ∉ l) : countEq l y = 0 := by
  have h0 : ¬ (0 < countEq l y) := fun hpos => h ((countEq_pos_iff_mem l y).mp hpos)
  omega

theorem countEq_eq_one_of_nodup_mem {α : Type} [DecidableEq α] {l : List α} {y : α}
    (hnd : NoDup l) (hmem : y ∈ l) : countEq l y = 1 := by
  induction hnd with
  | nil => cases hmem
  | @cons a tl ha _ ih =>
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have h0 : countEq tl y = 0 := countEq_eq_zero_of_not_mem ha
      simp [h0]
    | inr htl =>
      have hne : a ≠ y := fun h => ha (h ▸ htl)
      simp [hne, ih htl]

theorem nodup_append {α : Type} {l1 l2 : List α}
    (h1 : NoDup l1) (h2 : NoDup l2) (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    NoDup (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | @cons a tl ha _ ih =>
    apply NoDup.cons
    · intro hmem
      cases List.mem_append.mp hmem with
      | inl h => exact ha h
      | inr h => exact hdisj a List.mem_cons_self h
    · exact ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))

theorem nodup_append_singleton {α : Type} {l : List α} {a : α}
    (hnd : NoDup l) (hnot : a ∉ l) : NoDup (l ++ [a]) :=
  nodup_append hnd (NoDup.cons (by simp) NoDup.nil) (fun x hx hmem => by
    have hEq := List.mem_singleton.mp hmem
    subst hEq
    exact hnot hx)

theorem nodup_remove_mid {α : Type} {pre post : List α} {x : α}
    (hnd : NoDup (pre ++ x :: post)) :
    NoDup (pre ++ post) ∧ x ∉ pre ++ post := by
  induction pre with
  | nil =>
    cases hnd with
    | cons hnot hpost => exact ⟨hpost, hnot⟩
  | @cons a tl ih =>
    simp only [List.cons_append] at hnd
    cases hnd with
    | cons hnot hrest =>
      have ⟨hnd', hxnot⟩ := ih hrest
      refine ⟨NoDup.cons (fun hm => hnot (by
        cases List.mem_append.mp hm with
        | inl h => exact List.mem_append.mpr (Or.inl h)
        | inr h => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem x h)))) hnd', ?_⟩
      intro hm
      cases List.mem_cons.mp hm with
      | inl h =>
        subst h
        exact hnot (List.mem_append.mpr (Or.inr List.mem_cons_self))
      | inr h => exact hxnot h

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

@[simp] theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

@[simp] theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

theorem sumRange_const_one (n : Nat) : sumRange n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange_succ, ih]; omega

theorem sumRange_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_update {n idx v : Nat} (f : Nat → Nat) (hidx : idx < n) :
    sumRange n (fun j => if j = idx then v else f j) + f idx = sumRange n f + v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange_succ]
    by_cases hk : k = idx
    · subst hk
      have hcongr : sumRange k (fun j => if j = k then v else f j) = sumRange k f :=
        sumRange_congr (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne])
      rw [hcongr]
      simp
      omega
    · have hlt : idx < k := by omega
      have ih' := ih hlt
      simp [hk]
      omega

theorem sumRange_eq_zero_iff {n : Nat} {f : Nat → Nat} :
    sumRange n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [sumRange_succ]
    constructor
    · intro h i hi
      have h1 : sumRange k f = 0 := by omega
      have h2 : f k = 0 := by omega
      by_cases hik : i = k
      · subst hik; exact h2
      · exact ih.mp h1 i (by omega)
    · intro h
      have h1 : sumRange k f = 0 := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 : f k = 0 := h k (Nat.lt_succ_self k)
      omega

theorem nodup_length_eq_sumRange_indicator (cap : Nat) (l : List Nat)
    (hnd : NoDup l) (hbnd : ∀ x ∈ l, x < cap) :
    l.length = sumRange cap (fun i => if i ∈ l then 1 else 0) := by
  induction hnd with
  | nil => simp [sumRange_zero_fn]
  | @cons a tl ha _ ih =>
    have haLt : a < cap := hbnd a (by simp)
    have htlBnd : ∀ x ∈ tl, x < cap := fun x hx => hbnd x (by simp [hx])
    have ih' := ih htlBnd
    have hupd := sumRange_update (n := cap) (idx := a) (v := 1)
      (fun j => if j ∈ tl then 1 else 0) haLt
    have hcongr :
        sumRange cap (fun j => if j ∈ a :: tl then 1 else 0) =
        sumRange cap (fun j => if j = a then 1 else if j ∈ tl then 1 else 0) := by
      apply sumRange_congr
      intro j _
      by_cases hja : j = a
      · subst hja; simp
      · simp [hja]
    rw [hcongr]
    simp only [ha, ↓reduceIte, Nat.add_zero] at hupd
    simp only [List.length_cons]
    omega

/-- Point update of a total slot array. -/
def setFn {α : Type} (f : Nat → α) (idx : Nat) (val : α) : Nat → α :=
  fun j => if j = idx then val else f j

@[simp] theorem setFn_same {α : Type} (f : Nat → α) (idx : Nat) (val : α) :
    setFn f idx val idx = val := by simp [setFn]

@[simp] theorem setFn_ne {α : Type} (f : Nat → α) {idx j : Nat} (val : α) (hne : j ≠ idx) :
    setFn f idx val j = f j := by simp [setFn, hne]

/-- Build `[0, 1, ..., n - 1]`. -/
def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => rangeList n ++ [n]

theorem mem_rangeList_iff (n i : Nat) : i ∈ rangeList n ↔ i < n := by
  induction n with
  | zero => simp [rangeList]
  | succ k ih => simp [rangeList, ih]; omega

theorem nodup_rangeList (n : Nat) : NoDup (rangeList n) := by
  induction n with
  | zero => exact NoDup.nil
  | succ k ih =>
    apply nodup_append_singleton ih
    intro hmem
    have := (mem_rangeList_iff k k).mp hmem
    omega

/-- Strict transitive closure `R^+` (`Init`-only). -/
inductive TransClos {α : Type} (R : α → α → Prop) : α → α → Prop where
  | single {a b : α} : R a b → TransClos R a b
  | trans  {a b c : α} : TransClos R a b → TransClos R b c → TransClos R a c

/-! ### Exact Thompson-$F$ Pure Semantics & `(u, dupAnn, dupComm)` `Counts` -/

def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

theorem canon_of_cons_false {rest : List Bool}
    (h : stripOnes (false :: rest) = false :: rest) : stripOnes rest = rest := by
  simp only [stripOnes] at h; injection h

theorem canon_of_cons_true {rest : List Bool}
    (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h; injection h with _ hrest
    refine ⟨?_, hrest⟩
    intro hc; rw [hc] at hrest; cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool}
    (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

structure CanonPt where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPt.ext {x y : CanonPt} (hs : x.slot = y.slot) (hk : x.stk = y.stk) : x = y := by
  cases x; cases y; simp only at hs hk; subst hs; subst hk; rfl

instance : DecidableEq CanonPt := fun x y =>
  if hs : x.slot = y.slot then
    if hk : x.stk = y.stk then isTrue (CanonPt.ext hs hk)
    else isFalse (fun h => hk (congrArg CanonPt.stk h))
  else isFalse (fun h => hs (congrArg CanonPt.slot h))

def originPt : CanonPt := ⟨0, [], rfl⟩

def stepFwd (m : Nat) : CanonPt → CanonPt
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else ⟨s + 1, stk, hcan⟩

def stepBwd (m : Nat) : CanonPt → CanonPt
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h => ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by simp)⟩
    else ⟨s - 1, stk, hcan⟩

inductive PureRope where
  | id     : PureRope
  | bshift : Nat → Bool → PureRope
  | cat    : PureRope → PureRope → PureRope
  | rev    : PureRope → PureRope
  | lift   : Nat → PureRope → PureRope
  | pow    : PureRope → Nat → PureRope
  deriving Repr, DecidableEq

def invRope : PureRope → PureRope
  | .id => .id
  | .bshift m fwd => .bshift m (!fwd)
  | .cat a b => .cat (invRope b) (invRope a)
  | .rev a => a
  | .lift k a => .lift k (invRope a)
  | .pow a n => .pow (invRope a) n

def liftRope (k : Nat) : PureRope → PureRope
  | .id => .id
  | .bshift m fwd => .bshift (m + k) fwd
  | .cat a b => .cat (liftRope k a) (liftRope k b)
  | .rev a => .rev (liftRope k a)
  | .lift k' a => .lift (k + k') a
  | .pow a n => .pow (liftRope k a) n

def iterPt (f : CanonPt → CanonPt) : Nat → CanonPt → CanonPt
  | 0, p => p
  | n + 1, p => f (iterPt f n p)

def ropeSize : PureRope → Nat
  | .id => 1
  | .bshift _ _ => 1
  | .cat a b => ropeSize a + ropeSize b + 1
  | .rev a => ropeSize a + 1
  | .lift _ a => ropeSize a + 1
  | .pow a _ => ropeSize a + 1

theorem ropeSize_inv (r : PureRope) : ropeSize (invRope r) ≤ ropeSize r := by
  induction r with
  | id => exact Nat.le_refl _
  | bshift _ _ => exact Nat.le_refl _
  | cat _ _ iha ihb => simp [invRope, ropeSize]; omega
  | rev _ _ => simp [invRope, ropeSize]
  | lift _ _ iha => simp [invRope, ropeSize]; omega
  | pow _ _ iha => simp [invRope, ropeSize]; omega

theorem ropeSize_lift (k : Nat) (r : PureRope) : ropeSize (liftRope k r) ≤ ropeSize r := by
  induction r generalizing k with
  | id => exact Nat.le_refl _
  | bshift _ _ => exact Nat.le_refl _
  | cat _ _ iha ihb => have := iha k; have := ihb k; simp [liftRope, ropeSize]; omega
  | rev _ iha => have := iha k; simp [liftRope, ropeSize]; omega
  | lift _ _ _ => simp [liftRope, ropeSize]
  | pow _ _ iha => have := iha k; simp [liftRope, ropeSize]; omega

def evalPureRope (r : PureRope) (p : CanonPt) : CanonPt :=
  match r with
  | .id => p
  | .bshift m true => stepFwd m p
  | .bshift m false => stepBwd m p
  | .cat a b => evalPureRope b (evalPureRope a p)
  | .rev a => evalPureRope (invRope a) p
  | .lift k a => evalPureRope (liftRope k a) p
  | .pow a n => iterPt (evalPureRope a) n p
termination_by ropeSize r
decreasing_by
  · simp [ropeSize]; omega
  · simp [ropeSize]; omega
  · have := ropeSize_inv a; simp [ropeSize]; omega
  · have := ropeSize_lift k a; simp [ropeSize]; omega
  · simp [ropeSize]

def pureBasePt (r : PureRope) : CanonPt := evalPureRope r originPt

structure Counts where
  u       : Nat := 0
  dupAnn  : Nat := 0
  dupComm : Nat := 0
  deriving Repr, DecidableEq

def Counts.add (c1 c2 : Counts) : Counts :=
  { u := c1.u + c2.u, dupAnn := c1.dupAnn + c2.dupAnn, dupComm := c1.dupComm + c2.dupComm }

theorem Counts.add_comm (c1 c2 : Counts) : Counts.add c1 c2 = Counts.add c2 c1 := by
  cases c1; cases c2; simp [Counts.add, Nat.add_comm]

theorem Counts.add_assoc (c1 c2 c3 : Counts) :
    Counts.add (Counts.add c1 c2) c3 = Counts.add c1 (Counts.add c2 c3) := by
  cases c1; cases c2; cases c3; simp [Counts.add, Nat.add_assoc]

/-! ============================================================================
    PART 1 — Axiomatic GPU Acquire-Release Weak-Memory Execution Model
             (`PTX/HSA` `po ∪ rf_acq_rel` → `hb`, ZERO Global SC Assumption)
    ============================================================================ -/

/-- Exact 64B cache-line slot word layout: 8 × `u64` (8-byte) words = `64B`
    for `L1RopeSlot` and `L1BitSlot`. -/
def SLOT_WORDS : Nat := 8
def WORD_BYTES : Nat := 8

theorem slot_payload_bytes_eq_64 : SLOT_WORDS * WORD_BYTES = 64 := by decide

/-- GPU memory locations partitioned cleanly across 64B slab payload words,
    open-addressed `CTL_MEMO` buckets, and bounded `IO_RING` publication descriptors. -/
inductive MemLoc where
  | payloadWord (slot : Nat) (word : Fin 8) : MemLoc
  | memoBucket  (bucket : Nat)              : MemLoc
  | ioRingTail                              : MemLoc
  | ioRingSlot  (ringIdx : Nat)             : MemLoc
  deriving Repr, DecidableEq

/-- Publication target location for a newly initialized 64B slab handle (`CTL_MEMO` or `IO_RING`). -/
def isPublishLoc : MemLoc → Prop
  | .memoBucket _ => True
  | .ioRingTail   => True
  | .ioRingSlot _ => True
  | .payloadWord _ _ => False

/-- Memory ordering qualifiers (PTX/HSA acquire-release hierarchy). -/
inductive MemOrder where
  | relaxed : MemOrder
  | acquire : MemOrder
  | release : MemOrder
  | acqRel  : MemOrder
  deriving Repr, DecidableEq

/-- GPU memory synchronization scopes (PTX `.cta`/`.gpu`/`.sys` / HSA workgroup/agent/system). -/
inductive MemScope where
  | cta : MemScope
  | gpu : MemScope
  | sys : MemScope
  deriving Repr, DecidableEq

/-- Individual GPU memory / fence operations on the flat-slab hardware. -/
inductive MemOp where
  | nonAtomicWrite (loc : MemLoc) (val : Nat)                             : MemOp
  | nonAtomicRead  (loc : MemLoc) (val : Nat)                             : MemOp
  | releaseCAS     (loc : MemLoc) (expected desired : Nat) (sc : MemScope) : MemOp
  | releaseStore   (loc : MemLoc) (val : Nat) (sc : MemScope)             : MemOp
  | acquireLoad    (loc : MemLoc) (val : Nat) (sc : MemScope)             : MemOp
  | relaxedCAS     (loc : MemLoc) (expected desired : Nat)                : MemOp
  | relaxedLoad    (loc : MemLoc) (val : Nat)                             : MemOp
  | warpFence      (ord : MemOrder) (sc : MemScope)                       : MemOp
  deriving Repr, DecidableEq

/-- A single dynamic execution event issued by a GPU warp (`warp`) in threadblock (`cta`)
    at per-warp program-order sequence index `seqIdx`. -/
structure MemEvent where
  eid    : Nat
  warp   : Nat
  cta    : Nat
  seqIdx : Nat
  op     : MemOp
  deriving Repr, DecidableEq

def eventLoc : MemEvent → Option MemLoc
  | ⟨_, _, _, _, .nonAtomicWrite l _⟩   => some l
  | ⟨_, _, _, _, .nonAtomicRead l _⟩    => some l
  | ⟨_, _, _, _, .releaseCAS l _ _ _⟩   => some l
  | ⟨_, _, _, _, .releaseStore l _ _⟩   => some l
  | ⟨_, _, _, _, .acquireLoad l _ _⟩    => some l
  | ⟨_, _, _, _, .relaxedCAS l _ _⟩     => some l
  | ⟨_, _, _, _, .relaxedLoad l _⟩      => some l
  | ⟨_, _, _, _, .warpFence _ _⟩        => none

def isWriteOp : MemOp → Bool
  | .nonAtomicWrite _ _ => true
  | .releaseCAS _ _ _ _ => true
  | .releaseStore _ _ _ => true
  | .relaxedCAS _ _ _   => true
  | _                   => false

def isReadOp : MemOp → Bool
  | .nonAtomicRead _ _  => true
  | .acquireLoad _ _ _  => true
  | .relaxedLoad _ _    => true
  | _                   => false

def isNonAtomicOp : MemOp → Bool
  | .nonAtomicWrite _ _ => true
  | .nonAtomicRead _ _  => true
  | _                   => false

def isReleaseOp : MemOp → Bool
  | .releaseCAS _ _ _ _ => true
  | .releaseStore _ _ _ => true
  | _                   => false

def isAcquireOp : MemOp → Bool
  | .acquireLoad _ _ _  => true
  | _                   => false

def isReleaseFenceOp : MemOp → Bool
  | .warpFence .release _ => true
  | .warpFence .acqRel  _ => true
  | _                     => false

def isAcquireFenceOp : MemOp → Bool
  | .warpFence .acquire _ => true
  | .warpFence .acqRel  _ => true
  | _                     => false

def writtenVal : MemEvent → Option Nat
  | ⟨_, _, _, _, .nonAtomicWrite _ v⟩   => some v
  | ⟨_, _, _, _, .releaseCAS _ _ d _⟩   => some d
  | ⟨_, _, _, _, .releaseStore _ v _⟩   => some v
  | ⟨_, _, _, _, .relaxedCAS _ _ d⟩     => some d
  | _                                   => none

def readVal : MemEvent → Option Nat
  | ⟨_, _, _, _, .nonAtomicRead _ v⟩    => some v
  | ⟨_, _, _, _, .acquireLoad _ v _⟩    => some v
  | ⟨_, _, _, _, .relaxedLoad _ v⟩      => some v
  | _                                   => none

def eventScope : MemEvent → Option MemScope
  | ⟨_, _, _, _, .releaseCAS _ _ _ sc⟩  => some sc
  | ⟨_, _, _, _, .releaseStore _ _ sc⟩  => some sc
  | ⟨_, _, _, _, .acquireLoad _ _ sc⟩   => some sc
  | ⟨_, _, _, _, .warpFence _ sc⟩       => some sc
  | _                                   => none

/-- PTX/HSA scope inclusion: two scoped operations synchronize iff BOTH scopes include the
    other warp (`.gpu`/`.sys` cover all warps on the GPU; `.cta` covers warps in the same CTA). -/
def scopeCovers (sc : MemScope) (e1 e2 : MemEvent) : Prop :=
  match sc with
  | .cta => e1.cta = e2.cta
  | .gpu => True
  | .sys => True

def scopesCompatible (e1 e2 : MemEvent) : Prop :=
  match eventScope e1, eventScope e2 with
  | some s1, some s2 => scopeCovers s1 e1 e2 ∧ scopeCovers s2 e2 e1
  | _, _             => False

/-- Axiomatic GPU weak-memory execution graph (`PTX/HSA` model — NO global SC!). -/
structure GPUExecution where
  events   : List MemEvent
  rf       : MemEvent → MemEvent → Prop
  initRead : MemEvent → Prop
  co       : MemEvent → MemEvent → Prop

/-- Per-warp program order `po`. -/
def po (G : GPUExecution) (e1 e2 : MemEvent) : Prop :=
  e1 ∈ G.events ∧ e2 ∈ G.events ∧ e1.warp = e2.warp ∧ e1.seqIdx < e2.seqIdx

/-- Synchronizes-with `sw` (`PTX/HSA`):
    1. **Direct Release-Acquire (`rf_acq_rel`)**: release-CAS or release-store `w` read-from by
       acquire-load `r` at compatible PTX/HSA scopes (`scopesCompatible w r`).
    2. **Fence-Mediated Release-Acquire (`WarpFence`)**: a release/acqRel `WarpFence` `f1` in `po`
       before atomic write `w`, read-from by atomic read `r` in `po` before an acquire/acqRel
       `WarpFence` `f2` with compatible scopes (`scopesCompatible f1 f2`), plus asymmetric
       release-write→acquire-fence and release-fence→acquire-load combinations. -/
def sw (G : GPUExecution) (e1 e2 : MemEvent) : Prop :=
  e1 ∈ G.events ∧ e2 ∈ G.events ∧
  ( -- (a) Direct release-CAS / release-store -> acquire-load
    (isReleaseOp e1.op = true ∧ isAcquireOp e2.op = true ∧
     G.rf e1 e2 ∧ scopesCompatible e1 e2)
    ∨
    -- (b) Release-fence -> po -> write -> rf -> read -> po -> acquire-fence
    (isReleaseFenceOp e1.op = true ∧ isAcquireFenceOp e2.op = true ∧
     scopesCompatible e1 e2 ∧
     ∃ w r, po G e1 w ∧ G.rf w r ∧ po G r e2 ∧
            isNonAtomicOp w.op = false ∧ isNonAtomicOp r.op = false)
    ∨
    -- (c) Release-write -> rf -> atomic read -> po -> acquire-fence
    (isReleaseOp e1.op = true ∧ isAcquireFenceOp e2.op = true ∧
     scopesCompatible e1 e2 ∧
     ∃ r, G.rf e1 r ∧ po G r e2 ∧ isNonAtomicOp r.op = false)
    ∨
    -- (d) Release-fence -> po -> atomic write -> rf -> acquire-load
    (isReleaseFenceOp e1.op = true ∧ isAcquireOp e2.op = true ∧
     scopesCompatible e1 e2 ∧
     ∃ w, po G e1 w ∧ G.rf w e2 ∧ isNonAtomicOp w.op = false) )

/-- Happens-before `hb := (po ∪ sw)^+` (`PTX/HSA` causal visibility relation). -/
def hb (G : GPUExecution) (e1 e2 : MemEvent) : Prop :=
  TransClos (fun a b => po G a b ∨ sw G a b) e1 e2

theorem hb_of_po {G : GPUExecution} {a b : MemEvent} (h : po G a b) : hb G a b :=
  TransClos.single (Or.inl h)

theorem hb_of_sw {G : GPUExecution} {a b : MemEvent} (h : sw G a b) : hb G a b :=
  TransClos.single (Or.inr h)

theorem hb_trans {G : GPUExecution} {a b c : MemEvent} (h1 : hb G a b) (h2 : hb G b c) :
    hb G a c :=
  TransClos.trans h1 h2

/-- Data race on a shared location: two distinct events on the same location, at least one write,
    at least one non-atomic (e.g., 64B payload word store/load), unordered by `hb`. -/
def DataRace (G : GPUExecution) (e1 e2 : MemEvent) : Prop :=
  e1 ∈ G.events ∧ e2 ∈ G.events ∧ e1 ≠ e2 ∧
  (∃ l, eventLoc e1 = some l ∧ eventLoc e2 = some l) ∧
  (isWriteOp e1.op = true ∨ isWriteOp e2.op = true) ∧
  (isNonAtomicOp e1.op = true ∨ isNonAtomicOp e2.op = true) ∧
  ¬ hb G e1 e2 ∧ ¬ hb G e2 e1

/-- Axiomatic PTX/HSA weak-memory consistency (`ValidGPUExec G`).
    Crucially, this enforces per-location coherence (`co`, `cohWR`, `cohWW`) and `hb`-acyclicity,
    with **ZERO global Sequential Consistency (SC)** assumption! -/
structure ValidGPUExec (G : GPUExecution) : Prop where
  rfSound : ∀ w r, G.rf w r →
    w ∈ G.events ∧ r ∈ G.events ∧
    isWriteOp w.op = true ∧ isReadOp r.op = true ∧
    (∃ l, eventLoc w = some l ∧ eventLoc r = some l) ∧
    writtenVal w = readVal r
  initSound : ∀ r, G.initRead r →
    r ∈ G.events ∧ isReadOp r.op = true ∧ readVal r = some 0
  readComplete : ∀ r, r ∈ G.events → isReadOp r.op = true →
    G.initRead r ∨ (∃ w, G.rf w r)
  rfExclusive : ∀ r, G.initRead r → ∀ w, ¬ G.rf w r
  rfUnique : ∀ w1 w2 r, G.rf w1 r → G.rf w2 r → w1 = w2
  coIrrefl : ∀ w, ¬ G.co w w
  coTrans : ∀ w1 w2 w3, G.co w1 w2 → G.co w2 w3 → G.co w1 w3
  coSameLoc : ∀ w1 w2, G.co w1 w2 →
    w1 ∈ G.events ∧ w2 ∈ G.events ∧
    isWriteOp w1.op = true ∧ isWriteOp w2.op = true ∧
    eventLoc w1 = eventLoc w2
  hbIrrefl : ∀ e, ¬ hb G e e
  /-- Write-Read Coherence (PTX/HSA `CoWR`): a read `r` strictly after write `w` in `hb`
      at the same location CANNOT read the uninitialized value `0` (`initRead`) and CANNOT
      read from a `co`-earlier write; it must read `w` itself or a `co`-later write `w'`. -/
  cohWR : ∀ w r l,
    eventLoc w = some l → eventLoc r = some l →
    isWriteOp w.op = true → isReadOp r.op = true →
    hb G w r →
    (¬ G.initRead r) ∧ (∀ w', G.rf w' r → w' = w ∨ G.co w w')
  /-- Write-Write Coherence (PTX/HSA `CoWW`): `hb`-ordered writes to the same location
      respect coherence order `co`. -/
  cohWW : ∀ w1 w2 l,
    eventLoc w1 = some l → eventLoc w2 = some l →
    isWriteOp w1.op = true → isWriteOp w2.op = true →
    hb G w1 w2 → G.co w1 w2

/-- Single-writer slab-initialization discipline: in a given slab epoch (before `CTL_ERA` reuse),
    a freshly allocated 64B payload word `(slot, k)` is written exactly once by its initializing warp. -/
def UniqueWriteAt (G : GPUExecution) (l : MemLoc) (w : MemEvent) : Prop :=
  w ∈ G.events ∧ isWriteOp w.op = true ∧ eventLoc w = some l ∧
  ∀ w', w' ∈ G.events → isWriteOp w'.op = true → eventLoc w' = some l → w' = w

/-- Core PTX/HSA visibility lemma: if `w` is the unique write to `l` and `hb G w r`, then
    under `ValidGPUExec G` (with NO SC!), `r` is race-free with `w`, MUST read directly from `w`,
    and observes `w`'s exact written value (zero torn/uninitialized read). -/
theorem hb_unique_write_exact_read {G : GPUExecution} (hv : ValidGPUExec G)
    {l : MemLoc} {w r : MemEvent}
    (huniq : UniqueWriteAt G l w)
    (hrIn : r ∈ G.events)
    (hrRead : isReadOp r.op = true)
    (hrLoc : eventLoc r = some l)
    (hhb : hb G w r) :
    ¬ DataRace G w r ∧ G.rf w r ∧ readVal r = writtenVal w := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdr
    exact hdr.2.2.2.2.2.2.1 hhb
  · have ⟨hnoInit, hco⟩ := hv.cohWR w r l huniq.2.2.1 hrLoc huniq.2.1 hrRead hhb
    have hcomp := hv.readComplete r hrIn hrRead
    cases hcomp with
    | inl hinit => exact absurd hinit hnoInit
    | inr hex =>
      rcases hex with ⟨w', hrf⟩
      have hrfS := hv.rfSound w' r hrf
      rcases hrfS.2.2.2.2.1 with ⟨l', hwl', hrl'⟩
      have hll : l' = l := by rw [hrLoc] at hrl'; injection hrl' with hEq; exact hEq.symm
      subst hll
      have hw'Eq : w' = w := huniq.2.2.2 w' hrfS.1 hrfS.2.2.1 hwl'
      subst hw'Eq
      exact hrf
  · have ⟨hnoInit, _⟩ := hv.cohWR w r l huniq.2.2.1 hrLoc huniq.2.1 hrRead hhb
    have hcomp := hv.readComplete r hrIn hrRead
    cases hcomp with
    | inl hinit => exact absurd hinit hnoInit
    | inr hex =>
      rcases hex with ⟨w', hrf⟩
      have hrfS := hv.rfSound w' r hrf
      rcases hrfS.2.2.2.2.1 with ⟨l', hwl', hrl'⟩
      have hll : l' = l := by rw [hrLoc] at hrl'; injection hrl' with hEq; exact hEq.symm
      subst hll
      have hw'Eq : w' = w := huniq.2.2.2 w' hrfS.1 hrfS.2.2.1 hwl'
      subst hw'Eq
      exact hrfS.2.2.2.2.2.symm

/-- **Crown Theorem (Part 1A) — `theorem_ptx_release_acquire_no_torn_payload`**:
    Under the axiomatic PTX/HSA weak-memory model (`ValidGPUExec`, NO global SC assumption!):
    If Warp A writes all 8 × 8B = 64B words (`words : Fin 8 → Nat`) of an `L1RopeSlot`/`L1BitSlot`
    at `slot` via non-atomic stores `wrA k` in program order `po` BEFORE a `ReleaseCAS` (publishing
    its `u32` handle `handle` into `CTL_MEMO` or `IO_RING` at scope `scA`), and Warp B observes
    that publication via `AcquireLoad` `acqB` (`G.rf pubA acqB`, compatible scope) in `po` BEFORE
    reading all 8 payload words via non-atomic loads `rdB k`, then for EVERY word `k : Fin 8`:
    1. `hb G (wrA k) (rdB k)` (strict cross-warp happens-before ordering),
    2. `¬ DataRace G (wrA k) (rdB k)` (ZERO data races on all 64 bytes),
    3. `G.rf (wrA k) (rdB k)` and `readVal (rdB k) = some (words k)` (ZERO torn reads — exact 64B payload!). -/
theorem theorem_ptx_release_acquire_no_torn_payload
    {G : GPUExecution} (hv : ValidGPUExec G)
    {slot : Nat} {words : Fin 8 → Nat}
    {pubLoc : MemLoc} (_hpubLoc : isPublishLoc pubLoc)
    {expected handle : Nat} {scA scB : MemScope}
    {wrA rdB : Fin 8 → MemEvent} {pubA acqB : MemEvent}
    (hpubOp : pubA.op = .releaseCAS pubLoc expected handle scA)
    (hacqOp : acqB.op = .acquireLoad pubLoc handle scB)
    (hpubIn : pubA ∈ G.events)
    (hacqIn : acqB ∈ G.events)
    (hrfPub : G.rf pubA acqB)
    (hscope : scopesCompatible pubA acqB)
    (hwrSpec : ∀ k : Fin 8,
      (wrA k).op = .nonAtomicWrite (.payloadWord slot k) (words k) ∧
      po G (wrA k) pubA ∧
      UniqueWriteAt G (.payloadWord slot k) (wrA k))
    (hrdSpec : ∀ k : Fin 8,
      ∃ v, (rdB k).op = .nonAtomicRead (.payloadWord slot k) v ∧
           po G acqB (rdB k)) :
    ∀ k : Fin 8,
      hb G (wrA k) (rdB k) ∧
      ¬ DataRace G (wrA k) (rdB k) ∧
      G.rf (wrA k) (rdB k) ∧
      readVal (rdB k) = some (words k) := by
  -- Step 1: ReleaseCAS -> AcquireLoad establishes synchronizes-with `sw G pubA acqB`
  have hsw : sw G pubA acqB := by
    refine ⟨hpubIn, hacqIn, Or.inl ⟨?_, ?_, hrfPub, hscope⟩⟩
    · simp [hpubOp, isReleaseOp]
    · simp [hacqOp, isAcquireOp]
  have hhbPub : hb G pubA acqB := hb_of_sw hsw
  -- Step 2: Chain `po (wrA k) pubA -> sw pubA acqB -> po acqB (rdB k)` into `hb` for all 8 words
  intro k
  obtain ⟨hwrOp, hpoA, huniq⟩ := hwrSpec k
  obtain ⟨v, hrdOp, hpoB⟩ := hrdSpec k
  have hhb : hb G (wrA k) (rdB k) :=
    hb_trans (hb_of_po hpoA) (hb_trans hhbPub (hb_of_po hpoB))
  have hrdIn : rdB k ∈ G.events := hpoB.2.1
  have hrdRead : isReadOp (rdB k).op = true := by simp [hrdOp, isReadOp]
  have hrdLoc : eventLoc (rdB k) = some (.payloadWord slot k) := by
    cases h : rdB k with
    | mk eid warp cta seq op =>
      rw [h] at hrdOp
      dsimp only at hrdOp
      subst hrdOp
      rfl
  have hwrVal : writtenVal (wrA k) = some (words k) := by
    cases h : wrA k with
    | mk eid warp cta seq op =>
      rw [h] at hwrOp
      dsimp only at hwrOp
      subst hwrOp
      rfl
  have ⟨hnoRace, hrfWord, hvalEq⟩ :=
    hb_unique_write_exact_read hv huniq hrdIn hrdRead hrdLoc hhb
  rw [hwrVal] at hvalEq
  exact ⟨hhb, hnoRace, hrfWord, hvalEq⟩

/-- **Corollary (Part 1B) — `theorem_ptx_fence_release_acquire_no_torn_payload`**:
    Using explicit PTX/HSA `WarpFence` (`fence.acq_rel.gpu`) bracketing a `RelaxedCAS`/`RelaxedLoad`
    publication achieves the exact same zero-race, zero-torn-read 64B payload visibility guarantee! -/
theorem theorem_ptx_fence_release_acquire_no_torn_payload
    {G : GPUExecution} (hv : ValidGPUExec G)
    {slot : Nat} {words : Fin 8 → Nat}
    {pubLoc : MemLoc} (_hpubLoc : isPublishLoc pubLoc)
    {expected handle : Nat} {scA scB : MemScope}
    {wrA rdB : Fin 8 → MemEvent} {fRel pubA obsB fAcq : MemEvent}
    (hfRelOp : fRel.op = .warpFence .release scA)
    (hpubOp  : pubA.op = .relaxedCAS pubLoc expected handle)
    (hobsOp  : obsB.op = .relaxedLoad pubLoc handle)
    (hfAcqOp : fAcq.op = .warpFence .acquire scB)
    (hpoFRel : po G fRel pubA)
    (hrfPub  : G.rf pubA obsB)
    (hpoFAcq : po G obsB fAcq)
    (hscope  : scopesCompatible fRel fAcq)
    (hwrSpec : ∀ k : Fin 8,
      (wrA k).op = .nonAtomicWrite (.payloadWord slot k) (words k) ∧
      po G (wrA k) fRel ∧
      UniqueWriteAt G (.payloadWord slot k) (wrA k))
    (hrdSpec : ∀ k : Fin 8,
      ∃ v, (rdB k).op = .nonAtomicRead (.payloadWord slot k) v ∧
           po G fAcq (rdB k)) :
    ∀ k : Fin 8,
      hb G (wrA k) (rdB k) ∧
      ¬ DataRace G (wrA k) (rdB k) ∧
      G.rf (wrA k) (rdB k) ∧
      readVal (rdB k) = some (words k) := by
  have hsw : sw G fRel fAcq := by
    refine ⟨hpoFRel.1, hpoFAcq.2.1, Or.inr (Or.inl ⟨?_, ?_, hscope, pubA, obsB,
      hpoFRel, hrfPub, hpoFAcq, ?_, ?_⟩)⟩
    · simp [hfRelOp, isReleaseFenceOp]
    · simp [hfAcqOp, isAcquireFenceOp]
    · simp [hpubOp, isNonAtomicOp]
    · simp [hobsOp, isNonAtomicOp]
  have hhbFence : hb G fRel fAcq := hb_of_sw hsw
  intro k
  obtain ⟨hwrOp, hpoA, huniq⟩ := hwrSpec k
  obtain ⟨v, hrdOp, hpoB⟩ := hrdSpec k
  have hhb : hb G (wrA k) (rdB k) :=
    hb_trans (hb_of_po hpoA) (hb_trans hhbFence (hb_of_po hpoB))
  have hrdIn : rdB k ∈ G.events := hpoB.2.1
  have hrdRead : isReadOp (rdB k).op = true := by simp [hrdOp, isReadOp]
  have hrdLoc : eventLoc (rdB k) = some (.payloadWord slot k) := by
    cases h : rdB k with
    | mk eid warp cta seq op =>
      rw [h] at hrdOp; dsimp only at hrdOp; subst hrdOp; rfl
  have hwrVal : writtenVal (wrA k) = some (words k) := by
    cases h : wrA k with
    | mk eid warp cta seq op =>
      rw [h] at hwrOp; dsimp only at hwrOp; subst hwrOp; rfl
  have ⟨hnoRace, hrfWord, hvalEq⟩ :=
    hb_unique_write_exact_read hv huniq hrdIn hrdRead hrdLoc hhb
  rw [hwrVal] at hvalEq
  exact ⟨hhb, hnoRace, hrfWord, hvalEq⟩

/-! ### Part 1C — Sharp Negative Witness: Omitting Release/Acquire Permits Torn 64B Reads! -/

namespace TornWitness

def witnessWords (k : Fin 8) : Nat := 100 + k.val

def wrA (k : Fin 8) : MemEvent :=
  { eid := k.val
    warp := 0
    cta := 0
    seqIdx := k.val
    op := .nonAtomicWrite (.payloadWord 0 k) (witnessWords k) }

def pubA : MemEvent :=
  { eid := 8
    warp := 0
    cta := 0
    seqIdx := 8
    op := .relaxedCAS (.memoBucket 0) 0 42 }

def obsB : MemEvent :=
  { eid := 9
    warp := 1
    cta := 1
    seqIdx := 0
    op := .relaxedLoad (.memoBucket 0) 42 }

/-- Torn read payload on Warp B: words `0..3` read uninitialized `0`, while words `4..7` read
    Warp A's freshly written `104..107` — a textbook 64B torn read! -/
def rdB (k : Fin 8) : MemEvent :=
  { eid := 10 + k.val
    warp := 1
    cta := 1
    seqIdx := 1 + k.val
    op := .nonAtomicRead (.payloadWord 0 k) (if k.val < 4 then 0 else witnessWords k) }

def allWords : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

theorem mem_allWords (k : Fin 8) : k ∈ allWords := by
  rcases k with ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [allWords]

def tornEvents : List MemEvent :=
  (allWords.map wrA) ++ [pubA, obsB] ++ (allWords.map rdB)

def tornRf (w r : MemEvent) : Prop :=
  (w = pubA ∧ r = obsB) ∨ (∃ k : Fin 8, 4 ≤ k.val ∧ w = wrA k ∧ r = rdB k)

def tornInitRead (r : MemEvent) : Prop :=
  ∃ k : Fin 8, k.val < 4 ∧ r = rdB k

def tornExec : GPUExecution :=
  { events := tornEvents
    rf := tornRf
    initRead := tornInitRead
    co := fun _ _ => False }

theorem wrA_mem (k : Fin 8) : wrA k ∈ tornEvents := by
  unfold tornEvents
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨k, mem_allWords k, rfl⟩)

theorem rdB_mem (k : Fin 8) : rdB k ∈ tornEvents := by
  unfold tornEvents
  simp only [List.mem_append, List.mem_map]
  exact Or.inr ⟨k, mem_allWords k, rfl⟩

theorem pubA_mem : pubA ∈ tornEvents := by
  unfold tornEvents; simp

theorem obsB_mem : obsB ∈ tornEvents := by
  unfold tornEvents; simp

/-- No event in `tornExec` is a release, acquire, or fence — hence `sw` is COMPLETELY EMPTY! -/
theorem tornExec_sw_empty (e1 e2 : MemEvent) : ¬ sw tornExec e1 e2 := by
  intro hsw
  have h1 := hsw.1
  have hnoRelFence : ∀ e ∈ tornEvents,
      isReleaseOp e.op = false ∧ isReleaseFenceOp e.op = false := by
    intro e he
    unfold tornEvents at he
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (⟨k, _, rfl⟩ | (rfl | rfl)) | ⟨k, _, rfl⟩ <;> simp [wrA, pubA, obsB, rdB,
      isReleaseOp, isReleaseFenceOp]
  have ⟨hnoRel, hnoRelF⟩ := hnoRelFence e1 h1
  rcases hsw.2.2 with ⟨hr, _⟩ | ⟨hf, _⟩ | ⟨hr, _⟩ | ⟨hf, _⟩
  · rw [hnoRel] at hr; cases hr
  · rw [hnoRelF] at hf; cases hf
  · rw [hnoRel] at hr; cases hr
  · rw [hnoRelF] at hf; cases hf

/-- With `sw` empty, `hb` collapses strictly to intra-warp `po` (same warp, strictly increasing `seqIdx`). -/
theorem tornExec_hb_implies_same_warp_lt {a b : MemEvent} (h : hb tornExec a b) :
    a.warp = b.warp ∧ a.seqIdx < b.seqIdx := by
  induction h with
  | single hstep =>
    cases hstep with
    | inl hpo => exact ⟨hpo.2.2.1, hpo.2.2.2⟩
    | inr hsw => exact absurd hsw (tornExec_sw_empty _ _)
  | trans _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, Nat.lt_trans ih1.2 ih2.2⟩

/-- Therefore NO event on Warp 0 happens-before ANY event on Warp 1 (and vice versa)! -/
theorem tornExec_no_cross_warp_hb {a b : MemEvent} (hne : a.warp ≠ b.warp) :
    ¬ hb tornExec a b := by
  intro hhb
  exact hne (tornExec_hb_implies_same_warp_lt hhb).1

theorem tornExec_valid : ValidGPUExec tornExec where
  rfSound := by
    intro w r hrf
    cases hrf with
    | inl h =>
      rcases h with ⟨rfl, rfl⟩
      refine ⟨pubA_mem, obsB_mem, rfl, rfl, ⟨.memoBucket 0, rfl, rfl⟩, rfl⟩
    | inr h =>
      rcases h with ⟨k, hk, rfl, rfl⟩
      have hnotLt : ¬ (k.val < 4) := by omega
      refine ⟨wrA_mem k, rdB_mem k, rfl, rfl, ⟨.payloadWord 0 k, rfl, rfl⟩, ?_⟩
      simp [wrA, rdB, writtenVal, readVal, hnotLt]
  initSound := by
    intro r hinit
    rcases hinit with ⟨k, hk, rfl⟩
    refine ⟨rdB_mem k, rfl, ?_⟩
    simp [rdB, readVal, hk]
  readComplete := by
    intro r hrIn hrRead
    unfold tornExec at hrIn
    dsimp only at hrIn
    unfold tornEvents at hrIn
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hrIn
    rcases hrIn with (⟨k, _, rfl⟩ | (rfl | rfl)) | ⟨k, _, rfl⟩
    · simp [wrA, isReadOp] at hrRead
    · simp [pubA, isReadOp] at hrRead
    · exact Or.inr ⟨pubA, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hk : k.val < 4
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨wrA k, Or.inr ⟨k, by omega, rfl, rfl⟩⟩
  rfExclusive := by
    intro r hinit w hrf
    rcases hinit with ⟨k1, hk1, rfl⟩
    cases hrf with
    | inl h =>
      have heid := congrArg MemEvent.eid h.2
      simp [rdB, obsB] at heid
      omega
    | inr h =>
      rcases h with ⟨k2, hk2, _, heq⟩
      have heid := congrArg MemEvent.eid heq
      simp [rdB] at heid
      omega
  rfUnique := by
    intro w1 w2 r h1 h2
    cases h1 with
    | inl ha =>
      cases h2 with
      | inl hb => exact ha.1.trans hb.1.symm
      | inr hb =>
        rcases hb with ⟨k, _, _, heq⟩
        rw [ha.2] at heq
        have heid := congrArg MemEvent.eid heq
        simp [obsB, rdB] at heid
        omega
    | inr ha =>
      rcases ha with ⟨k1, _, rfl, hr1⟩
      cases h2 with
      | inl hb =>
        rw [hb.2] at hr1
        have heid := congrArg MemEvent.eid hr1
        simp [obsB, rdB] at heid
        omega
      | inr hb =>
        rcases hb with ⟨k2, _, rfl, hr2⟩
        rw [hr1] at hr2
        have heid := congrArg MemEvent.eid hr2
        simp [rdB] at heid
        have hkEq : k1 = k2 := Fin.ext heid
        subst hkEq
        rfl
  coIrrefl := fun _ h => h
  coTrans := fun _ _ _ h _ => h
  coSameLoc := fun _ _ h => False.elim h
  hbIrrefl := fun e h => by
    have ⟨_, hlt⟩ := tornExec_hb_implies_same_warp_lt h
    exact Nat.lt_irrefl _ hlt
  cohWR := by
    intro w r l hwLoc hrLoc hwWr hrRd hhb
    have ⟨hwarp, _⟩ := tornExec_hb_implies_same_warp_lt hhb
    -- Every write is on warp 0; every read is on warp 1 -> impossible!
    have hwIn : w ∈ tornEvents := by
      cases hhb with
      | single hs =>
        cases hs with
        | inl hpo => exact hpo.1
        | inr hsw => exact absurd hsw (tornExec_sw_empty _ _)
      | trans h1 _ =>
        -- extract source membership
        have hsrc : ∀ {x y}, hb tornExec x y → x ∈ tornEvents := by
          intro x y hxy
          induction hxy with
          | single hs =>
            cases hs with
            | inl hpo => exact hpo.1
            | inr hsw => exact absurd hsw (tornExec_sw_empty _ _)
          | trans _ _ ih _ => exact ih
        exact hsrc h1
    have hrIn : r ∈ tornEvents := by
      have hdst : ∀ {x y}, hb tornExec x y → y ∈ tornEvents := by
        intro x y hxy
        induction hxy with
        | single hs =>
          cases hs with
          | inl hpo => exact hpo.2.1
          | inr hsw => exact absurd hsw (tornExec_sw_empty _ _)
        | trans _ _ _ ih => exact ih
      exact hdst hhb
    have hwWarp0 : w.warp = 0 := by
      unfold tornEvents at hwIn
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hwIn
      rcases hwIn with (⟨k, _, rfl⟩ | (rfl | rfl)) | ⟨k, _, rfl⟩
      · rfl
      · rfl
      · simp [obsB, isWriteOp] at hwWr
      · simp [rdB, isWriteOp] at hwWr
    have hrWarp1 : r.warp = 1 := by
      unfold tornEvents at hrIn
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hrIn
      rcases hrIn with (⟨k, _, rfl⟩ | (rfl | rfl)) | ⟨k, _, rfl⟩
      · simp [wrA, isReadOp] at hrRd
      · simp [pubA, isReadOp] at hrRd
      · rfl
      · rfl
    omega
  cohWW := by
    intro w1 w2 l hw1Loc hw2Loc hw1Wr hw2Wr hhb
    have ⟨_, hlt⟩ := tornExec_hb_implies_same_warp_lt hhb
    -- All writes in `tornExec` are to distinct locations!
    have hsrc : ∀ {x y}, hb tornExec x y → x ∈ tornEvents := by
      intro x y hxy
      induction hxy with
      | single hs =>
        cases hs with
        | inl hpo => exact hpo.1
        | inr hsw => exact absurd hsw (tornExec_sw_empty _ _)
      | trans _ _ ih _ => exact ih
    have hdst : ∀ {x y}, hb tornExec x y → y ∈ tornEvents := by
      intro x y hxy
      induction hxy with
      | single hs =>
        cases hs with
        | inl hpo => exact hpo.2.1
        | inr hsw => exact absurd hsw (tornExec_sw_empty _ _)
      | trans _ _ _ ih => exact ih
    have h1In := hsrc hhb
    have h2In := hdst hhb
    unfold tornEvents at h1In h2In
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h1In h2In
    rcases h1In with (⟨k1, _, rfl⟩ | (rfl | rfl)) | ⟨k1, _, rfl⟩
    · rcases h2In with (⟨k2, _, rfl⟩ | (rfl | rfl)) | ⟨k2, _, rfl⟩
      · have heqLoc := hw1Loc.trans hw2Loc.symm
        simp [wrA, eventLoc] at heqLoc
        subst heqLoc
        simp [wrA] at hlt
      · have heqLoc := hw1Loc.trans hw2Loc.symm; simp [wrA, pubA, eventLoc] at heqLoc
      · simp [obsB, isWriteOp] at hw2Wr
      · simp [rdB, isWriteOp] at hw2Wr
    · rcases h2In with (⟨k2, _, rfl⟩ | (rfl | rfl)) | ⟨k2, _, rfl⟩
      · have heqLoc := hw1Loc.trans hw2Loc.symm; simp [wrA, pubA, eventLoc] at heqLoc
      · simp [pubA] at hlt
      · simp [obsB, isWriteOp] at hw2Wr
      · simp [rdB, isWriteOp] at hw2Wr
    · simp [obsB, isWriteOp] at hw1Wr
    · simp [rdB, isWriteOp] at hw1Wr

end TornWitness

/-- **Crown Theorem (Part 1C) — `theorem_relaxed_publish_allows_torn_read`**:
    Sharp negative witness proving that omitting `Release`/`Acquire` (publishing via `RelaxedCAS`
    and observing via `RelaxedLoad`) permits a completely valid PTX/HSA weak-memory execution
    (`ValidGPUExec`) where Warp B observes the published handle (`G.rf pubA obsB`), YET reads a
    **genuinely torn 64B payload**: word `0` reads uninitialized `0 ≠ 100` (with an explicit
    `DataRace`), while word `4` reads the new value `104`! -/
theorem theorem_relaxed_publish_allows_torn_read :
    ∃ (G : GPUExecution) (wrA rdB : Fin 8 → MemEvent) (pubA obsB : MemEvent)
      (words : Fin 8 → Nat),
      ValidGPUExec G ∧
      pubA.op = .relaxedCAS (.memoBucket 0) 0 42 ∧
      obsB.op = .relaxedLoad (.memoBucket 0) 42 ∧
      G.rf pubA obsB ∧
      (∀ k : Fin 8, (wrA k).op = .nonAtomicWrite (.payloadWord 0 k) (words k) ∧
                    po G (wrA k) pubA) ∧
      (∀ k : Fin 8, po G obsB (rdB k)) ∧
      -- Word 0 reads uninitialized `0` instead of `words 0 = 100`, with a live DataRace!
      readVal (rdB ⟨0, by decide⟩) = some 0 ∧
      words ⟨0, by decide⟩ = 100 ∧
      readVal (rdB ⟨0, by decide⟩) ≠ some (words ⟨0, by decide⟩) ∧
      DataRace G (wrA ⟨0, by decide⟩) (rdB ⟨0, by decide⟩) ∧
      -- Word 4 simultaneously reads the written value `104` -> genuine TORN 64B read!
      readVal (rdB ⟨4, by decide⟩) = some (words ⟨4, by decide⟩) := by
  refine ⟨TornWitness.tornExec, TornWitness.wrA, TornWitness.rdB,
          TornWitness.pubA, TornWitness.obsB, TornWitness.witnessWords,
          TornWitness.tornExec_valid, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
          ?_, ?_, rfl, rfl, by decide, ?_, rfl⟩
  · intro k
    refine ⟨rfl, TornWitness.wrA_mem k, TornWitness.pubA_mem, rfl, k.isLt⟩
  · intro k
    refine ⟨TornWitness.obsB_mem, TornWitness.rdB_mem k, rfl, by simp [TornWitness.obsB, TornWitness.rdB]; omega⟩
  · refine ⟨TornWitness.wrA_mem ⟨0, by decide⟩, TornWitness.rdB_mem ⟨0, by decide⟩,
            by decide, ⟨.payloadWord 0 ⟨0, by decide⟩, rfl, rfl⟩,
            Or.inl rfl, Or.inl rfl,
            TornWitness.tornExec_no_cross_warp_hb (by decide),
            TornWitness.tornExec_no_cross_warp_hb (by decide)⟩

/-! ============================================================================
    PART 2 — ABA-Tagged Lock-Free Treiber-Stack `FreeList` Coupled with
             Dynamic Layer-0 Redex Creation (`casPop`, `casPush`, ABA Immunity)
    ============================================================================ -/

/-- ABA-tagged atomic Treiber-stack head `(idx, tag)`.
    `idx = cap` is the null/empty sentinel (hardware `0xFFFFFFFF`); `idx < cap` is a valid slot.
    Every successful `casPop` or `casPush` atomically increments `tag := tag + 1`. -/
structure TaggedHead where
  idx : Nat
  tag : Nat
  deriving Repr, DecidableEq

/-- Coupled flat-slab Treiber-stack `FreeList` + Dynamic Layer-0 Redex state.
    - `next : Nat → Nat`: intrusive free-list link stored inside each free slot (`cap` = null).
    - `allocated : List Nat`: slots currently allocated to live Layer-0 nodes or warps.
    - `redexes : List (Nat × Nat)`: dynamically created active pairs `(a, b)` over distinct allocated slots. -/
structure TreiberState where
  cap       : Nat
  head      : TaggedHead
  next      : Nat → Nat
  allocated : List Nat
  redexes   : List (Nat × Nat)

/-- Executable bounded traversal of the intrusive `next` chain starting at `cur`. -/
def walkFreeStack (cap : Nat) (next : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, cur =>
    if cur < cap then cur :: walkFreeStack cap next fuel (next cur)
    else []

/-- Concrete free-list stack extracted from `st.head.idx` via `st.next`. -/
def freeStack (st : TreiberState) : List Nat :=
  walkFreeStack st.cap st.next st.cap st.head.idx

/-- Inductive specification of an acyclic, duplicate-free intrusive linked chain
    terminated cleanly by sentinel `cap`. -/
inductive ChainFrom (cap : Nat) (next : Nat → Nat) : Nat → List Nat → Prop where
  | nil : ChainFrom cap next cap []
  | cons {i : Nat} {tl : List Nat} :
      i < cap →
      i ∉ tl →
      ChainFrom cap next (next i) tl →
      ChainFrom cap next i (i :: tl)

theorem chainFrom_nodup {cap : Nat} {next : Nat → Nat} {h : Nat} {l : List Nat}
    (hc : ChainFrom cap next h l) : NoDup l := by
  induction hc with
  | nil => exact NoDup.nil
  | cons _ hnot _ ih => exact NoDup.cons hnot ih

theorem chainFrom_bound {cap : Nat} {next : Nat → Nat} {h : Nat} {l : List Nat}
    (hc : ChainFrom cap next h l) : ∀ x ∈ l, x < cap := by
  induction hc with
  | nil => intro _ hm; cases hm
  | cons hlt _ _ ih =>
    intro x hm
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact hlt
    | inr htl => exact ih x htl

theorem chainFrom_length_le {cap : Nat} {next : Nat → Nat} {h : Nat} {l : List Nat}
    (hc : ChainFrom cap next h l) : l.length ≤ cap := by
  have hlen := nodup_length_eq_sumRange_indicator cap l (chainFrom_nodup hc) (chainFrom_bound hc)
  rw [hlen]
  calc
    sumRange cap (fun i => if i ∈ l then 1 else 0)
      ≤ sumRange cap (fun _ => 1) := sumRange_le (fun i _ => by by_cases hm : i ∈ l <;> simp [hm])
    _ = cap := sumRange_const_one cap

theorem chainFrom_walk_eq {cap : Nat} {next : Nat → Nat} {h : Nat} {l : List Nat}
    (hc : ChainFrom cap next h l) :
    ∀ fuel, l.length ≤ fuel → walkFreeStack cap next fuel h = l := by
  induction hc with
  | nil =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ f =>
      simp [walkFreeStack]
  | @cons i tl hlt _ _ ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      simp only [walkFreeStack, hlt, ↓reduceIte]
      have hsub : tl.length ≤ f := by simp at hfuel; omega
      rw [ih f hsub]

/-- Separation / Frame Lemma for `casPush`: mutating `next[i]` for an allocated slot `i ∉ l`
    leaves the entire existing `FreeList` chain `ChainFrom cap next h l` 100% untouched! -/
theorem chainFrom_setFn_disjoint {cap : Nat} {next : Nat → Nat} {h i v : Nat} {l : List Nat}
    (hc : ChainFrom cap next h l) (hnot : i ∉ l) :
    ChainFrom cap (setFn next i v) h l := by
  induction hc with
  | nil => exact ChainFrom.nil
  | @cons j tl hjlt hjnot _ ih =>
    have hji : j ≠ i := fun heq => hnot (heq ▸ List.mem_cons_self)
    have hnotTl : i ∉ tl := fun hm => hnot (List.mem_cons_of_mem j hm)
    have htl := ih hnotTl
    have hnextEq : setFn next i v j = next j := setFn_ne next v hji
    exact ChainFrom.cons hjlt hjnot (hnextEq ▸ htl)

/-- Master invariant for the ABA-tagged lock-free Treiber `FreeList` + dynamic Layer-0 redexes:
    - `freeChain`: intrusive `next` chain from `head.idx` matches `freeStack st` cleanly with zero cycles,
    - `allocNoDup` / `allocBound`: allocated slots are duplicate-free and `< cap`,
    - `disjoint`: ZERO double-allocation (`allocated ∩ freeStack = ∅`),
    - `complete`: ZERO lost slots (`allocated ∪ freeStack = {0 .. cap - 1}`),
    - `redexesValid`: every dynamically created active redex connects distinct allocated slots. -/
structure TreiberInv (st : TreiberState) : Prop where
  freeChain    : ChainFrom st.cap st.next st.head.idx (freeStack st)
  allocNoDup   : NoDup st.allocated
  allocBound   : ∀ i ∈ st.allocated, i < st.cap
  disjoint     : ∀ i, i ∈ st.allocated → i ∉ freeStack st
  complete     : ∀ i, i < st.cap → i ∈ st.allocated ∨ i ∈ freeStack st
  redexesValid : ∀ p ∈ st.redexes, p.1 ∈ st.allocated ∧ p.2 ∈ st.allocated ∧ p.1 ≠ p.2

/-- Exact multiset partition & conservation derived directly from `TreiberInv`:
    `NoDup (allocated ++ freeStack)`, every `i < cap` appears with exact multiplicity `1`,
    and `allocated.length + (freeStack st).length = cap`. -/
theorem treiberInv_exact_multiset {st : TreiberState} (hinv : TreiberInv st) :
    NoDup (st.allocated ++ freeStack st) ∧
    (∀ i, i < st.cap → countEq (st.allocated ++ freeStack st) i = 1) ∧
    st.allocated.length + (freeStack st).length = st.cap := by
  have hfreeNd : NoDup (freeStack st) := chainFrom_nodup hinv.freeChain
  have hfreeBnd : ∀ x ∈ freeStack st, x < st.cap := chainFrom_bound hinv.freeChain
  have hcombNd : NoDup (st.allocated ++ freeStack st) :=
    nodup_append hinv.allocNoDup hfreeNd hinv.disjoint
  have hcount : ∀ i, i < st.cap → countEq (st.allocated ++ freeStack st) i = 1 := by
    intro i hi
    have hmem : i ∈ st.allocated ++ freeStack st :=
      List.mem_append.mpr (hinv.complete i hi)
    exact countEq_eq_one_of_nodup_mem hcombNd hmem
  have hlen : st.allocated.length + (freeStack st).length = st.cap := by
    have h1 := nodup_length_eq_sumRange_indicator st.cap st.allocated hinv.allocNoDup hinv.allocBound
    have h2 := nodup_length_eq_sumRange_indicator st.cap (freeStack st) hfreeNd hfreeBnd
    rw [h1, h2, ← sumRange_add]
    have hsum1 : sumRange st.cap
        (fun i => (if i ∈ st.allocated then 1 else 0) + (if i ∈ freeStack st then 1 else 0)) =
        sumRange st.cap (fun _ => 1) := by
      apply sumRange_congr
      intro i hi
      by_cases ha : i ∈ st.allocated
      · have hnf := hinv.disjoint i ha
        simp [ha, hnf]
      · have hf : i ∈ freeStack st := by
          cases hinv.complete i hi with
          | inl h => exact absurd h ha
          | inr h => exact h
        simp [ha, hf]
    rw [hsum1, sumRange_const_one]
  exact ⟨hcombNd, hcount, hlen⟩

/-- Initialize a `cap`-slot Treiber `FreeList`: `head = ⟨0, 0⟩` (or `⟨0, 0⟩` when `cap = 0`),
    `next[i] = i + 1` (so `next[cap - 1] = cap` = sentinel), `allocated = []`, `redexes = []`. -/
def treiberInit (cap : Nat) : TreiberState :=
  { cap := cap
    head := ⟨0, 0⟩
    next := fun i => i + 1
    allocated := []
    redexes := [] }

theorem chainFrom_init_aux (cap : Nat) :
    ∀ k, k ≤ cap → ∃ l, ChainFrom cap (fun i => i + 1) k l ∧ (∀ x, x ∈ l ↔ k ≤ x ∧ x < cap) := by
  intro k hk
  have hdiff : ∀ d k, k + d = cap →
      ∃ l, ChainFrom cap (fun i => i + 1) k l ∧ (∀ x, x ∈ l ↔ k ≤ x ∧ x < cap) := by
    intro d
    induction d with
    | zero =>
      intro k' hk'
      have heq : k' = cap := by omega
      subst heq
      exact ⟨[], ChainFrom.nil, fun x => Iff.intro (fun h => by cases h) (fun h => by omega)⟩
    | succ m ih =>
      intro k' hk'
      obtain ⟨tl, htlChain, htlMem⟩ := ih (k' + 1) (by omega)
      have hnot : k' ∉ tl := fun hm => by
        have := (htlMem k').mp hm
        omega
      refine ⟨k' :: tl, ChainFrom.cons (by omega) hnot htlChain, fun x => ?_⟩
      simp only [List.mem_cons, htlMem]
      omega
  exact hdiff (cap - k) k (by omega)

theorem treiberInit_inv (cap : Nat) : TreiberInv (treiberInit cap) := by
  obtain ⟨l, hlChain, hlMem⟩ := chainFrom_init_aux cap 0 (Nat.zero_le cap)
  have hwalk : freeStack (treiberInit cap) = l := by
    unfold freeStack treiberInit
    exact chainFrom_walk_eq hlChain cap (chainFrom_length_le hlChain)
  refine
    { freeChain := hwalk ▸ hlChain
      allocNoDup := NoDup.nil
      allocBound := fun _ h => by cases h
      disjoint := fun _ h => by cases h
      complete := fun i hi => Or.inr (hwalk ▸ (hlMem i).mpr ⟨Nat.zero_le i, hi⟩)
      redexesValid := fun _ h => by cases h }

/-- Atomic CAS-Pop attempt by a GPU warp holding observed snapshot `snap` and `snapNext`:
    - Succeeds iff `st.head = snap` (BOTH `idx` AND `tag` match!) and `snap.idx < st.cap`:
      transitions `head := ⟨snapNext, snap.tag + 1⟩`, `allocated := snap.idx :: st.allocated`.
    - Otherwise fails atomically with ZERO state mutation (`(st, false)`). -/
def casPopAttempt (st : TreiberState) (snap : TaggedHead) (snapNext : Nat) :
    TreiberState × Bool :=
  if st.head = snap ∧ snap.idx < st.cap then
    ({ st with
       head := ⟨snapNext, snap.tag + 1⟩
       allocated := snap.idx :: st.allocated }, true)
  else
    (st, false)

/-- Atomic CAS-Push attempt by a GPU warp returning detached slot `i` (`allocated = pre ++ i :: post`)
    given observed snapshot `snap`:
    - Succeeds iff `st.head = snap`: sets `next[i] := snap.idx`, `head := ⟨i, snap.tag + 1⟩`,
      removes `i` from `allocated`.
    - Otherwise fails atomically with ZERO state mutation (`(st, false)`). -/
def casPushAttempt (st : TreiberState) (pre : List Nat) (i : Nat) (post : List Nat)
    (snap : TaggedHead) : TreiberState × Bool :=
  if st.head = snap then
    ({ st with
       head := ⟨i, snap.tag + 1⟩
       next := setFn st.next i snap.idx
       allocated := pre ++ post }, true)
  else
    (st, false)

/-- Dynamic Layer-0 redex creation (e.g., `dup >< dup` commutation or `app >< lam` rewiring
    wiring two distinct allocated slots `(a, b)` into a newly active redex). -/
def dynamicCreateRedex (st : TreiberState) (a b : Nat) : TreiberState :=
  { st with redexes := (a, b) :: st.redexes }

/-- Dynamic Layer-0 redex retirement/consumption (firing an active redex `(a, b)`). -/
def dynamicConsumeRedex (st : TreiberState) (pre : List (Nat × Nat))
    (post : List (Nat × Nat)) : TreiberState :=
  { st with redexes := pre ++ post }

/-- Concurrent multi-warp atomic transition relation coupling lock-free Treiber `casPop`/`casPush`
    with dynamic Layer-0 redex creation & consumption. -/
inductive TreiberStep : TreiberState → TreiberState → Prop where
  | casPopSuccess (st : TreiberState) (snap : TaggedHead)
      (hmatch : st.head = snap)
      (hlt : snap.idx < st.cap) :
      TreiberStep st (casPopAttempt st snap (st.next snap.idx)).1
  | casPopFail (st : TreiberState) (snap : TaggedHead) (snapNext : Nat)
      (hmismatch : ¬ (st.head = snap ∧ snap.idx < st.cap)) :
      TreiberStep st (casPopAttempt st snap snapNext).1
  | casPushSuccess (st : TreiberState) (pre : List Nat) (i : Nat) (post : List Nat)
      (snap : TaggedHead)
      (halloc : st.allocated = pre ++ i :: post)
      (hdetached : ∀ p ∈ st.redexes, p.1 ≠ i ∧ p.2 ≠ i)
      (hmatch : st.head = snap) :
      TreiberStep st (casPushAttempt st pre i post snap).1
  | casPushFail (st : TreiberState) (pre : List Nat) (i : Nat) (post : List Nat)
      (snap : TaggedHead)
      (hmismatch : st.head ≠ snap) :
      TreiberStep st (casPushAttempt st pre i post snap).1
  | createRedex (st : TreiberState) (a b : Nat)
      (ha : a ∈ st.allocated) (hb : b ∈ st.allocated) (hne : a ≠ b) :
      TreiberStep st (dynamicCreateRedex st a b)
  | consumeRedex (st : TreiberState) (pre : List (Nat × Nat)) (r : Nat × Nat)
      (post : List (Nat × Nat))
      (hred : st.redexes = pre ++ r :: post) :
      TreiberStep st (dynamicConsumeRedex st pre post)

/-- Reflexive-transitive closure of `TreiberStep` (arbitrary concurrent GPU warp interleavings). -/
inductive TreiberSteps : TreiberState → TreiberState → Prop where
  | refl (st : TreiberState) : TreiberSteps st st
  | step {s1 s2 s3 : TreiberState} : TreiberStep s1 s2 → TreiberSteps s2 s3 → TreiberSteps s1 s3

theorem treiberSteps_trans {s1 s2 s3 : TreiberState}
    (h1 : TreiberSteps s1 s2) (h2 : TreiberSteps s2 s3) : TreiberSteps s1 s3 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact TreiberSteps.step hs (ih h2)

theorem chainFrom_head_lt_inv {cap : Nat} {next : Nat → Nat} {i : Nat} {l : List Nat}
    (hc : ChainFrom cap next i l) (hlt : i < cap) :
    ∃ tl, l = i :: tl ∧ i ∉ tl ∧ ChainFrom cap next (next i) tl := by
  cases hc with
  | nil => omega
  | cons _ hnot htl => exact ⟨_, rfl, hnot, htl⟩

theorem casPopSuccess_preserves_inv {st : TreiberState} {snap : TaggedHead}
    (hinv : TreiberInv st) (hmatch : st.head = snap) (hlt : snap.idx < st.cap) :
    TreiberInv (casPopAttempt st snap (st.next snap.idx)).1 := by
  have hcond : st.head = snap ∧ snap.idx < st.cap := ⟨hmatch, hlt⟩
  have hst' : (casPopAttempt st snap (st.next snap.idx)).1 =
      { st with head := ⟨st.next snap.idx, snap.tag + 1⟩, allocated := snap.idx :: st.allocated } := by
    simp [casPopAttempt, hcond]
  rw [hst']
  have hchain : ChainFrom st.cap st.next snap.idx (freeStack st) := hmatch ▸ hinv.freeChain
  obtain ⟨tl, hfsOld, hnotTl, htlChain⟩ := chainFrom_head_lt_inv hchain hlt
  have hfsNew : freeStack { st with head := ⟨st.next snap.idx, snap.tag + 1⟩,
                                    allocated := snap.idx :: st.allocated } = tl := by
    unfold freeStack
    dsimp only
    exact chainFrom_walk_eq htlChain st.cap (chainFrom_length_le htlChain)
  have hnotAlloc : snap.idx ∉ st.allocated := fun hm =>
    hinv.disjoint snap.idx hm (hfsOld ▸ List.mem_cons_self)
  refine ⟨?_, NoDup.cons hnotAlloc hinv.allocNoDup, ?_, ?_, ?_, ?_⟩
  · rw [hfsNew]; exact htlChain
  · intro x hx
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact hlt
    | inr hrest => exact hinv.allocBound x hrest
  · intro x hx
    rw [hfsNew]
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact hnotTl
    | inr hrest =>
      intro hmemTl
      exact hinv.disjoint x hrest (hfsOld ▸ List.mem_cons_of_mem snap.idx hmemTl)
  · intro x hx
    rw [hfsNew]
    cases hinv.complete x hx with
    | inl ha => exact Or.inl (List.mem_cons_of_mem snap.idx ha)
    | inr hf =>
      rw [hfsOld] at hf
      cases List.mem_cons.mp hf with
      | inl heq => subst heq; exact Or.inl List.mem_cons_self
      | inr htl => exact Or.inr htl
  · intro p hp
    have ⟨h1, h2, hne⟩ := hinv.redexesValid p hp
    exact ⟨List.mem_cons_of_mem snap.idx h1, List.mem_cons_of_mem snap.idx h2, hne⟩

theorem casPushSuccess_preserves_inv {st : TreiberState} {pre post : List Nat} {i : Nat}
    {snap : TaggedHead}
    (hinv : TreiberInv st)
    (halloc : st.allocated = pre ++ i :: post)
    (hdetached : ∀ p ∈ st.redexes, p.1 ≠ i ∧ p.2 ≠ i)
    (hmatch : st.head = snap) :
    TreiberInv (casPushAttempt st pre i post snap).1 := by
  have hst' : (casPushAttempt st pre i post snap).1 =
      { st with
        head := ⟨i, snap.tag + 1⟩
        next := setFn st.next i snap.idx
        allocated := pre ++ post } := by
    simp [casPushAttempt, hmatch]
  rw [hst']
  have hiMemAlloc : i ∈ st.allocated := halloc ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hiLt : i < st.cap := hinv.allocBound i hiMemAlloc
  have hiNotFree : i ∉ freeStack st := hinv.disjoint i hiMemAlloc
  have hchainOld : ChainFrom st.cap st.next snap.idx (freeStack st) := hmatch ▸ hinv.freeChain
  have hchainFrame : ChainFrom st.cap (setFn st.next i snap.idx) snap.idx (freeStack st) :=
    chainFrom_setFn_disjoint hchainOld hiNotFree
  have hchainNew : ChainFrom st.cap (setFn st.next i snap.idx) i (i :: freeStack st) := by
    apply ChainFrom.cons hiLt hiNotFree
    rw [setFn_same]
    exact hchainFrame
  have hfsNew : freeStack { st with head := ⟨i, snap.tag + 1⟩,
                                    next := setFn st.next i snap.idx,
                                    allocated := pre ++ post } = i :: freeStack st := by
    unfold freeStack
    dsimp only
    exact chainFrom_walk_eq hchainNew st.cap (chainFrom_length_le hchainNew)
  have ⟨hndRem, hiNotRem⟩ := nodup_remove_mid (halloc ▸ hinv.allocNoDup)
  refine ⟨?_, hndRem, ?_, ?_, ?_, ?_⟩
  · rw [hfsNew]; exact hchainNew
  · intro x hx
    apply hinv.allocBound x
    rw [halloc]
    cases List.mem_append.mp hx with
    | inl h => exact List.mem_append.mpr (Or.inl h)
    | inr h => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem i h))
  · intro x hx
    rw [hfsNew]
    intro hmem
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; exact hiNotRem hx
    | inr htl =>
      have hxAlloc : x ∈ st.allocated := by
        rw [halloc]
        cases List.mem_append.mp hx with
        | inl h => exact List.mem_append.mpr (Or.inl h)
        | inr h => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem i h))
      exact hinv.disjoint x hxAlloc htl
  · intro x hx
    rw [hfsNew]
    cases hinv.complete x hx with
    | inr hf => exact Or.inr (List.mem_cons_of_mem i hf)
    | inl ha =>
      rw [halloc] at ha
      cases List.mem_append.mp ha with
      | inl hpre => exact Or.inl (List.mem_append.mpr (Or.inl hpre))
      | inr htail =>
        cases List.mem_cons.mp htail with
        | inl heq => subst heq; exact Or.inr List.mem_cons_self
        | inr hpost => exact Or.inl (List.mem_append.mpr (Or.inr hpost))
  · intro p hp
    have ⟨h1, h2, hne⟩ := hinv.redexesValid p hp
    have ⟨h1ne, h2ne⟩ := hdetached p hp
    have hrem : ∀ x, x ∈ st.allocated → x ≠ i → x ∈ pre ++ post := by
      intro x hx hneI
      rw [halloc] at hx
      cases List.mem_append.mp hx with
      | inl hpre => exact List.mem_append.mpr (Or.inl hpre)
      | inr htail =>
        cases List.mem_cons.mp htail with
        | inl heq => exact absurd heq hneI
        | inr hpost => exact List.mem_append.mpr (Or.inr hpost)
    exact ⟨hrem p.1 h1 h1ne, hrem p.2 h2 h2ne, hne⟩

theorem treiberStep_preserves_inv {s1 s2 : TreiberState}
    (hinv : TreiberInv s1) (hstep : TreiberStep s1 s2) : TreiberInv s2 := by
  cases hstep with
  | casPopSuccess snap hmatch hlt =>
    exact casPopSuccess_preserves_inv hinv hmatch hlt
  | casPopFail snap snapNext hmis =>
    simp only [casPopAttempt, hmis, ↓reduceIte]
    exact hinv
  | casPushSuccess pre i post snap halloc hdet hmatch =>
    exact casPushSuccess_preserves_inv hinv halloc hdet hmatch
  | casPushFail pre i post snap hmis =>
    simp only [casPushAttempt, hmis, ↓reduceIte]
    exact hinv
  | createRedex a b ha hb hne =>
    refine ⟨hinv.freeChain, hinv.allocNoDup, hinv.allocBound, hinv.disjoint, hinv.complete, ?_⟩
    intro p hp
    cases List.mem_cons.mp hp with
    | inl heq => subst heq; exact ⟨ha, hb, hne⟩
    | inr hrest => exact hinv.redexesValid p hrest
  | consumeRedex pre r post hred =>
    refine ⟨hinv.freeChain, hinv.allocNoDup, hinv.allocBound, hinv.disjoint, hinv.complete, ?_⟩
    intro p hp
    apply hinv.redexesValid p
    rw [hred]
    cases List.mem_append.mp hp with
    | inl h => exact List.mem_append.mpr (Or.inl h)
    | inr h => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem r h))

theorem treiberSteps_preserves_inv {s1 s2 : TreiberState}
    (hinv : TreiberInv s1) (hsteps : TreiberSteps s1 s2) : TreiberInv s2 := by
  induction hsteps with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (treiberStep_preserves_inv hinv hs)

/-- **Crown Theorem (Part 2A) — `theorem_treiber_cas_no_double_alloc_and_no_lost_slot`**:
    Across ANY finite interleaving of lock-free `casPop`, `casPush`, failed CAS attempts, and
    dynamic Layer-0 redex creation/consumption starting from any valid `TreiberInv` state
    (in particular `treiberInit cap`):
    1. `TreiberInv st` is preserved,
    2. `NoDup (st.allocated ++ freeStack st)` (ZERO double-allocation!),
    3. `∀ i < st.cap, countEq (st.allocated ++ freeStack st) i = 1` (exact multiset partition —
       ZERO double-alloc AND ZERO lost slots!),
    4. `st.allocated.length + (freeStack st).length = st.cap` (exact hardware slab conservation!),
    5. Every dynamically created redex `(a, b) ∈ st.redexes` exclusively references distinct
       allocated slots (`a ∈ st.allocated ∧ b ∈ st.allocated ∧ a ≠ b`). -/
theorem theorem_treiber_cas_no_double_alloc_and_no_lost_slot
    {st0 st : TreiberState}
    (hinv0 : TreiberInv st0)
    (htrace : TreiberSteps st0 st) :
    TreiberInv st ∧
    NoDup (st.allocated ++ freeStack st) ∧
    (∀ i, i < st.cap → countEq (st.allocated ++ freeStack st) i = 1) ∧
    st.allocated.length + (freeStack st).length = st.cap ∧
    (∀ p ∈ st.redexes, p.1 ∈ st.allocated ∧ p.2 ∈ st.allocated ∧ p.1 ≠ p.2) := by
  have hinv := treiberSteps_preserves_inv hinv0 htrace
  have ⟨hnd, hcnt, hlen⟩ := treiberInv_exact_multiset hinv
  exact ⟨hinv, hnd, hcnt, hlen, hinv.redexesValid⟩

/-! ### Part 2B — Monotonic Tag Counter & ABA Immunity (Plus Untagged-CAS Corruption Witness) -/

theorem treiberStep_tag_mono {s1 s2 : TreiberState} (hstep : TreiberStep s1 s2) :
    s1.head.tag ≤ s2.head.tag := by
  cases hstep with
  | casPopSuccess snap hmatch hlt =>
    have hcond : s1.head = snap ∧ snap.idx < s1.cap := ⟨hmatch, hlt⟩
    rw [hmatch]
    simp [casPopAttempt, hcond]
  | casPopFail snap snapNext hmis =>
    simp [casPopAttempt, hmis]
  | casPushSuccess pre i post snap _ _ hmatch =>
    simp [casPushAttempt, hmatch]
  | casPushFail pre i post snap hmis =>
    simp [casPushAttempt, hmis]
  | createRedex _ _ _ _ _ => exact Nat.le_refl _
  | consumeRedex _ _ _ _ => exact Nat.le_refl _

theorem treiberSteps_tag_mono {s1 s2 : TreiberState} (hsteps : TreiberSteps s1 s2) :
    s1.head.tag ≤ s2.head.tag := by
  induction hsteps with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_trans (treiberStep_tag_mono hs) ih

/-- **Crown Theorem (Part 2B) — `theorem_treiber_aba_immunity`**:
    The strictly monotonic `tag` counter in `TaggedHead = (idx, tag)` unconditionally prevents
    ABA corruption across arbitrary concurrent GPU warp interleavings:
    Suppose Warp 1 observes `snap = st0.head = ⟨i, g⟩` (`i < cap`) and `snapNext = st0.next i`.
    Before Warp 1 executes its `casPop`, concurrent warps execute ANY ABA lifecycle:
    1. Pop slot `i` (`st0 → st1`, incrementing `tag` to `g + 1`),
    2. Arbitrarily reuse/interleave pops, pushes, and dynamic redex creation (`st1 →* st2`,
       possibly popping `snapNext` or mutating `next` pointers!),
    3. Re-push slot `i` back onto the stack head (`st2 → st3`, incrementing `tag` again so
       `st3.head.idx = i` AGAIN with `st3.head.tag ≥ g + 2`),
    4. Arbitrarily continue (`st3 →* stFinal`).
    Then `st0.head.tag + 2 ≤ stFinal.head.tag` (strictly greater than `snap.tag`), hence
    `stFinal.head ≠ snap` EVEN IF `stFinal.head.idx = i`, and Warp 1's delayed `casPopAttempt`
    **MUST FAIL** cleanly (`(stFinal, false)`) with zero corruption and `TreiberInv stFinal` intact! -/
theorem theorem_treiber_aba_immunity
    {st0 st1 st2 st3 stFinal : TreiberState}
    {i g : Nat} {pre post : List Nat} {snapMid : TaggedHead}
    (hinv0 : TreiberInv st0)
    (hhead0 : st0.head = ⟨i, g⟩)
    (hiLt : i < st0.cap)
    -- Step 1: Concurrent warp pops `i`
    (hpop1 : st1 = (casPopAttempt st0 ⟨i, g⟩ (st0.next i)).1)
    -- Step 2: Arbitrary concurrent interleavings (reusing `i`, popping `next[i]`, dynamic redexes...)
    (hmid : TreiberSteps st1 st2)
    -- Step 3: Concurrent warp re-pushes `i` back to head (classic ABA!)
    (halloc2 : st2.allocated = pre ++ i :: post)
    (hdet2 : ∀ p ∈ st2.redexes, p.1 ≠ i ∧ p.2 ≠ i)
    (hhead2 : st2.head = snapMid)
    (hpush3 : st3 = (casPushAttempt st2 pre i post snapMid).1)
    -- Step 4: Arbitrary further concurrent steps
    (hpost : TreiberSteps st3 stFinal) :
    g + 2 ≤ stFinal.head.tag ∧
    stFinal.head ≠ ⟨i, g⟩ ∧
    casPopAttempt stFinal ⟨i, g⟩ (st0.next i) = (stFinal, false) ∧
    TreiberInv stFinal := by
  have hstep1 : TreiberStep st0 st1 := hpop1 ▸ TreiberStep.casPopSuccess st0 ⟨i, g⟩ hhead0 hiLt
  have hstep3 : TreiberStep st2 st3 :=
    hpush3 ▸ TreiberStep.casPushSuccess st2 pre i post snapMid halloc2 hdet2 hhead2
  have htag1 : st1.head.tag = g + 1 := by
    rw [hpop1]
    have hcond : st0.head = ⟨i, g⟩ ∧ i < st0.cap := ⟨hhead0, hiLt⟩
    simp [casPopAttempt, hcond]
  have htag12 : st1.head.tag ≤ st2.head.tag := treiberSteps_tag_mono hmid
  have htag3 : st3.head.tag = st2.head.tag + 1 := by
    rw [hpush3]
    simp [casPushAttempt, hhead2]
  have htag3f : st3.head.tag ≤ stFinal.head.tag := treiberSteps_tag_mono hpost
  have htagBound : g + 2 ≤ stFinal.head.tag := by omega
  have hheadNe : stFinal.head ≠ ⟨i, g⟩ := by
    intro heq
    have ht := congrArg TaggedHead.tag heq
    dsimp only at ht
    omega
  have hcasFail : casPopAttempt stFinal ⟨i, g⟩ (st0.next i) = (stFinal, false) := by
    unfold casPopAttempt
    have hnot : ¬ (stFinal.head = ⟨i, g⟩ ∧ i < stFinal.cap) := fun h => hheadNe h.1
    simp [hnot]
  have htrace : TreiberSteps st0 stFinal :=
    TreiberSteps.step hstep1 (treiberSteps_trans hmid (TreiberSteps.step hstep3 hpost))
  have hinvFinal : TreiberInv stFinal := treiberSteps_preserves_inv hinv0 htrace
  exact ⟨htagBound, hheadNe, hcasFail, hinvFinal⟩

/-- **Negative Witness (Part 2C) — `theorem_untagged_cas_aba_corruption_witness`**:
    Contrast with an **untagged** (`idx`-only) CAS pop (`untaggedCasPopAttempt`): on a 2-slot
    slab `[0, 1]`, after concurrent warps pop `0`, pop `1`, and re-push `0`, `head.idx = 0` again
    while `1` is allocated (`1 ∈ allocated`, `freeStack = [0]`).
    - The **untagged** CAS falsely succeeds (`head.idx == 0`) and re-exposes allocated slot `1`
      on `freeStack`, causing **immediate double-allocation (`1 ∈ allocated ∧ 1 ∈ freeStack`)**!
    - Our **ABA-tagged** `casPopAttempt` rejects the exact same stale snapshot (`false`)! -/
def untaggedCasPopAttempt (st : TreiberState) (snapIdx snapNext : Nat) : TreiberState × Bool :=
  if st.head.idx = snapIdx ∧ snapIdx < st.cap then
    ({ st with
       head := ⟨snapNext, st.head.tag + 1⟩
       allocated := snapIdx :: st.allocated }, true)
  else
    (st, false)

theorem theorem_untagged_cas_aba_corruption_witness :
    let st0 := treiberInit 2
    let snap := st0.head                -- `⟨0, 0⟩`
    let snapNext := st0.next 0          -- `1`
    let st1 := (casPopAttempt st0 ⟨0, 0⟩ (st0.next 0)).1         -- pop 0 -> head = ⟨1, 1⟩
    let st2 := (casPopAttempt st1 ⟨1, 1⟩ (st1.next 1)).1         -- pop 1 -> head = ⟨2, 2⟩, alloc = [1, 0]
    let stABA := (casPushAttempt st2 [1] 0 [] ⟨2, 2⟩).1          -- push 0 -> head = ⟨0, 3⟩, alloc = [1], next[0]=2
    let (stCorrupt, untaggedOk) := untaggedCasPopAttempt stABA snap.idx snapNext
    let (stSafe, taggedOk)      := casPopAttempt stABA snap snapNext
    -- 1. `stABA` has `head.idx = 0` again (classic ABA!)
    stABA.head.idx = 0 ∧
    -- 2. Untagged CAS falsely succeeds and corrupts the slab: slot `1` is BOTH allocated AND on `freeStack`!
    untaggedOk = true ∧
    1 ∈ stCorrupt.allocated ∧
    1 ∈ freeStack stCorrupt ∧
    ¬ TreiberInv stCorrupt ∧
    -- 3. ABA-tagged CAS rejects the stale snapshot and preserves `TreiberInv`!
    taggedOk = false ∧
    stSafe = stABA ∧
    TreiberInv stSafe := by
  dsimp only
  have hinv0 : TreiberInv (treiberInit 2) := treiberInit_inv 2
  have hs1 : TreiberStep (treiberInit 2) (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1 :=
    TreiberStep.casPopSuccess (treiberInit 2) ⟨0, 0⟩ rfl (by decide)
  have hinv1 := treiberStep_preserves_inv hinv0 hs1
  have hs2 : TreiberStep
      (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
      (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
        ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1 :=
    TreiberStep.casPopSuccess _ ⟨1, 1⟩ (by simp [treiberInit, casPopAttempt]) (by decide)
  have hinv2 := treiberStep_preserves_inv hinv1 hs2
  have hs3 : TreiberStep
      (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
        ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1
      (casPushAttempt
        (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
          ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1
        [1] 0 [] ⟨2, 2⟩).1 :=
    TreiberStep.casPushSuccess _ [1] 0 [] ⟨2, 2⟩
      (by simp [treiberInit, casPopAttempt])
      (by simp [treiberInit, casPopAttempt])
      (by simp [treiberInit, casPopAttempt])
  have hinvABA := treiberStep_preserves_inv hinv2 hs3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [treiberInit, casPopAttempt, casPushAttempt]
  · simp [treiberInit, casPopAttempt, casPushAttempt, untaggedCasPopAttempt]
  · simp [treiberInit, casPopAttempt, casPushAttempt, untaggedCasPopAttempt]
  · simp [treiberInit, casPopAttempt, casPushAttempt, untaggedCasPopAttempt,
          freeStack, walkFreeStack, setFn]
  · intro hinvC
    have h1a : 1 ∈ (untaggedCasPopAttempt
        (casPushAttempt
          (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
            ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1
          [1] 0 [] ⟨2, 2⟩).1 0 ((treiberInit 2).next 0)).1.allocated := by
      simp [treiberInit, casPopAttempt, casPushAttempt, untaggedCasPopAttempt]
    have h1f : 1 ∈ freeStack (untaggedCasPopAttempt
        (casPushAttempt
          (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
            ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1
          [1] 0 [] ⟨2, 2⟩).1 0 ((treiberInit 2).next 0)).1 := by
      simp [treiberInit, casPopAttempt, casPushAttempt, untaggedCasPopAttempt,
            freeStack, walkFreeStack, setFn]
    exact hinvC.disjoint 1 h1a h1f
  · simp [treiberInit, casPopAttempt, casPushAttempt]
  · simp [treiberInit, casPopAttempt, casPushAttempt]
  · have hsafeEq :
        (casPopAttempt
          (casPushAttempt
            (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
              ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1
            [1] 0 [] ⟨2, 2⟩).1
          (treiberInit 2).head ((treiberInit 2).next 0)).1 =
        (casPushAttempt
          (casPopAttempt (casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1
            ⟨1, 1⟩ ((casPopAttempt (treiberInit 2) ⟨0, 0⟩ ((treiberInit 2).next 0)).1.next 1)).1
          [1] 0 [] ⟨2, 2⟩).1 := by
      simp [treiberInit, casPopAttempt, casPushAttempt]
    rw [hsafeEq]
    exact hinvABA

/-! ============================================================================
    PART 3 — Quiescent-Epoch `CTL_MEMO` Open-Addressed Compaction & Doubling
             Resizing Coupled with `SlabInv` & S8S10 Observational Confluence
    ============================================================================ -/

/-! ### Part 3A — Flat-Slab Arena (`SlabInv`, `slabDropRoot`, `slabEraPop`) -/

/-- Generation-tagged flat slab pointer `(u32 idx, u32 gen)`. -/
structure SlabPtr where
  idx : Nat
  gen : Nat
  deriving Repr, DecidableEq

/-- Fixed-width flat slab entry inside `SlabArena`. -/
structure SlabEntry where
  alive    : Bool := false
  gen      : Nat := 0
  rc       : Nat := 0
  rank     : Nat := 0
  children : List SlabPtr := []
  payload  : PureRope := .id
  deriving Repr, DecidableEq

/-- Fixed-capacity flat `u32`-index slab arena matching Track 27I `SlabArena`. -/
structure SlabArena where
  capacity : Nat
  capU32   : capacity ≤ 2^32
  slots    : Nat → SlabEntry
  freeList : List Nat
  eraQueue : List SlabPtr
  extRoots : List SlabPtr
  nextRank : Nat

def isValidPtr (a : SlabArena) (p : SlabPtr) : Prop :=
  p.idx < a.capacity ∧ (a.slots p.idx).alive = true ∧ (a.slots p.idx).gen = p.gen

def denotePtr (a : SlabArena) (p : SlabPtr) : PureRope :=
  (a.slots p.idx).payload

def liveCount (a : SlabArena) : Nat :=
  sumRange a.capacity (fun i => if (a.slots i).alive then 1 else 0)

def liveChildRefs (a : SlabArena) (p : SlabPtr) : Nat :=
  sumRange a.capacity (fun j => if (a.slots j).alive then countEq (a.slots j).children p else 0)

def totalRefs (a : SlabArena) (p : SlabPtr) : Nat :=
  countEq a.extRoots p + countEq a.eraQueue p + liveChildRefs a p

/-- Exact flat-slab RC & DAG acyclicity invariant (`SlabInv`, matching Track 27I verbatim). -/
structure SlabInv (a : SlabArena) : Prop where
  oob : ∀ i, a.capacity ≤ i →
    (a.slots i).alive = false ∧ (a.slots i).rc = 0 ∧ (a.slots i).children = []
  freeNoDup : NoDup a.freeList
  freeBound : ∀ i ∈ a.freeList, i < a.capacity
  freeIffDead : ∀ i, i < a.capacity → (i ∈ a.freeList ↔ (a.slots i).alive = false)
  deadClean : ∀ i, i < a.capacity → (a.slots i).alive = false →
    (a.slots i).rc = 0 ∧ (a.slots i).children = []
  alivePosRc : ∀ i, i < a.capacity → (a.slots i).alive = true → 0 < (a.slots i).rc
  rankBound : ∀ i, i < a.capacity → (a.slots i).alive = true → (a.slots i).rank < a.nextRank
  rootsValid : ∀ p ∈ a.extRoots, isValidPtr a p
  eraValid : ∀ p ∈ a.eraQueue, isValidPtr a p
  childrenValidAcyclic : ∀ i, i < a.capacity → (a.slots i).alive = true →
    ∀ p ∈ (a.slots i).children, isValidPtr a p ∧ (a.slots p.idx).rank < (a.slots i).rank
  rcExact : ∀ i, i < a.capacity → (a.slots i).alive = true →
    (a.slots i).rc = totalRefs a ⟨i, (a.slots i).gen⟩

/-- Exact slab conservation: `liveCount a + a.freeList.length = a.capacity`. -/
theorem slabInv_conservation {a : SlabArena} (hinv : SlabInv a) :
    liveCount a + a.freeList.length = a.capacity := by
  have hfl := nodup_length_eq_sumRange_indicator a.capacity a.freeList hinv.freeNoDup hinv.freeBound
  rw [hfl]
  unfold liveCount
  rw [← sumRange_add]
  have h1 : sumRange a.capacity
      (fun i => (if (a.slots i).alive = true then 1 else 0) + (if i ∈ a.freeList then 1 else 0)) =
      sumRange a.capacity (fun _ => 1) := by
    apply sumRange_congr
    intro i hi
    have hiff := hinv.freeIffDead i hi
    cases ha : (a.slots i).alive with
    | true =>
      have hnot : i ∉ a.freeList := fun hmem => by
        have := hiff.mp hmem; rw [ha] at this; cases this
      simp [hnot]
    | false =>
      have hmem : i ∈ a.freeList := hiff.mpr ha
      simp [hmem]
  rw [h1, sumRange_const_one]

/-- Move an external root handle into `CTL_ERA` (zero atomic RC change on handoff). -/
def slabDropRoot (a : SlabArena) (pre : List SlabPtr) (p : SlabPtr) (post : List SlabPtr) :
    SlabArena :=
  { a with
    extRoots := pre ++ post
    eraQueue := p :: a.eraQueue }

theorem slabDropRoot_preserves_inv {a : SlabArena} {pre post : List SlabPtr} {p : SlabPtr}
    (hinv : SlabInv a) (hroots : a.extRoots = pre ++ p :: post) :
    SlabInv (slabDropRoot a pre p post) where
  oob := hinv.oob
  freeNoDup := hinv.freeNoDup
  freeBound := hinv.freeBound
  freeIffDead := hinv.freeIffDead
  deadClean := hinv.deadClean
  alivePosRc := hinv.alivePosRc
  rankBound := hinv.rankBound
  rootsValid := fun q hq => by
    apply hinv.rootsValid q
    rw [hroots]
    cases List.mem_append.mp hq with
    | inl h => exact List.mem_append.mpr (Or.inl h)
    | inr h => exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem p h))
  eraValid := fun q hq => by
    cases List.mem_cons.mp hq with
    | inl heq =>
      subst heq
      exact hinv.rootsValid q (hroots ▸ List.mem_append.mpr (Or.inr List.mem_cons_self))
    | inr hrest => exact hinv.eraValid q hrest
  childrenValidAcyclic := hinv.childrenValidAcyclic
  rcExact := fun i hi ha => by
    have hrc := hinv.rcExact i hi ha
    unfold totalRefs at hrc ⊢
    simp only [slabDropRoot, liveChildRefs] at hrc ⊢
    rw [hroots] at hrc
    simp only [countEq_append, countEq_cons] at hrc ⊢
    omega

/-- One flat iterative `CTL_ERA` reclamation step on the head of `eraQueue`. -/
def slabEraPop (a : SlabArena) : SlabArena :=
  match a.eraQueue with
  | [] => a
  | p :: rest =>
    let e := a.slots p.idx
    if 1 < e.rc then
      { a with
        slots := setFn a.slots p.idx { e with rc := e.rc - 1 }
        eraQueue := rest }
    else
      let freed : SlabEntry :=
        { alive := false
          gen := e.gen + 1
          rc := 0
          rank := 0
          children := []
          payload := .id }
      { a with
        slots := setFn a.slots p.idx freed
        freeList := p.idx :: a.freeList
        eraQueue := e.children ++ rest }

theorem slabEraPop_preserves_inv {a : SlabArena} {p : SlabPtr} {rest : List SlabPtr}
    (hinv : SlabInv a) (hera : a.eraQueue = p :: rest) :
    SlabInv (slabEraPop a) := by
  have hpVal : isValidPtr a p := hinv.eraValid p (hera ▸ List.mem_cons_self)
  have hpLt : p.idx < a.capacity := hpVal.1
  have hpAlive : (a.slots p.idx).alive = true := hpVal.2.1
  have hpGen : (a.slots p.idx).gen = p.gen := hpVal.2.2
  have hpPtrEq : (⟨p.idx, (a.slots p.idx).gen⟩ : SlabPtr) = p := by
    cases p; simp only at hpGen; subst hpGen; rfl
  have hpRcExact : (a.slots p.idx).rc = totalRefs a p := by
    rw [← hpPtrEq]; exact hinv.rcExact p.idx hpLt hpAlive
  unfold slabEraPop
  rw [hera]
  dsimp only
  by_cases hgt : 1 < (a.slots p.idx).rc
  · -- Branch 1: `rc > 1`, decrement `rc` in place
    rw [if_pos hgt]
    have hvalPres : ∀ q, isValidPtr a q →
        isValidPtr { a with slots := setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 }
                            eraQueue := rest } q := by
      intro q hq
      unfold isValidPtr at hq ⊢
      by_cases hqi : q.idx = p.idx
      · rw [hqi] at hq
        simp [setFn, hqi, hq.1, hq.2.1, hq.2.2]
      · simp [setFn, hqi, hq.1, hq.2.1, hq.2.2]
    refine
      { oob := fun i hi => by
          dsimp only at hi
          have hne : i ≠ p.idx := by omega
          simp [setFn, hne, hinv.oob i hi]
        freeNoDup := hinv.freeNoDup
        freeBound := hinv.freeBound
        freeIffDead := fun i hi => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn, hpAlive, hinv.freeIffDead p.idx hpLt]
          · simp [setFn, hip, hinv.freeIffDead i hi]
        deadClean := fun i hi hd => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn, hpAlive] at hd
          · simp only [setFn, hip, ↓reduceIte] at hd ⊢; exact hinv.deadClean i hi hd
        alivePosRc := fun i hi ha => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn]; omega
          · simp only [setFn, hip, ↓reduceIte] at ha ⊢; exact hinv.alivePosRc i hi ha
        rankBound := fun i hi ha => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn]; exact hinv.rankBound p.idx hpLt hpAlive
          · simp only [setFn, hip, ↓reduceIte] at ha ⊢; exact hinv.rankBound i hi ha
        rootsValid := fun q hq => hvalPres q (hinv.rootsValid q hq)
        eraValid := fun q hq => hvalPres q (hinv.eraValid q (hera ▸ List.mem_cons_of_mem p hq))
        childrenValidAcyclic := fun i hi ha q hq => by
          by_cases hip : i = p.idx
          · subst hip
            simp only [setFn, ↓reduceIte] at hq ⊢
            have ⟨hvq, hrk⟩ := hinv.childrenValidAcyclic p.idx hpLt hpAlive q hq
            refine ⟨hvalPres q hvq, ?_⟩
            by_cases hqp : q.idx = p.idx
            · rw [hqp] at hrk; omega
            · simp [hqp, hrk]
          · simp only [setFn, hip, ↓reduceIte] at ha hq ⊢
            have ⟨hvq, hrk⟩ := hinv.childrenValidAcyclic i hi ha q hq
            refine ⟨hvalPres q hvq, ?_⟩
            by_cases hqp : q.idx = p.idx
            · rw [hqp] at hrk; simp [hqp, hrk]
            · simp [hqp, hrk]
        rcExact := fun i hi ha => by
          have hchildEq : ∀ q, liveChildRefs
              { a with slots := setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 }
                       eraQueue := rest } q = liveChildRefs a q := by
            intro q
            unfold liveChildRefs
            apply sumRange_congr
            intro j _
            by_cases hjp : j = p.idx
            · subst hjp; simp [setFn, hpAlive]
            · simp [setFn, hjp]
          by_cases hip : i = p.idx
          · subst hip
            simp only [setFn, ↓reduceIte]
            unfold totalRefs at hpRcExact ⊢
            dsimp only
            rw [hchildEq, hpPtrEq]
            rw [hera, countEq_cons] at hpRcExact
            simp only [↓reduceIte] at hpRcExact
            omega
          · simp only [setFn, hip, ↓reduceIte] at ha ⊢
            have hrc := hinv.rcExact i hi ha
            unfold totalRefs at hrc ⊢
            dsimp only
            rw [hchildEq]
            have hqNe : p ≠ ⟨i, (a.slots i).gen⟩ := fun heq => hip (congrArg SlabPtr.idx heq).symm
            rw [hera, countEq_cons] at hrc
            simp only [hqNe, ↓reduceIte, Nat.zero_add] at hrc
            exact hrc }
  · -- Branch 2: `rc = 1`, reclaim slot `p.idx`, bump `gen`, enqueue `children`, push `p.idx` to `freeList`
    rw [if_neg hgt]
    have hpRcPos : 0 < (a.slots p.idx).rc := hinv.alivePosRc p.idx hpLt hpAlive
    have hpRc1 : (a.slots p.idx).rc = 1 := by omega
    have htotal1 : totalRefs a p = 1 := hpRcExact.symm.trans hpRc1
    have hcountEra : countEq a.eraQueue p = 1 + countEq rest p := by
      rw [hera, countEq_cons]; simp
    have hroots0 : countEq a.extRoots p = 0 := by unfold totalRefs at htotal1; omega
    have hrest0 : countEq rest p = 0 := by unfold totalRefs at htotal1; omega
    have hchild0 : liveChildRefs a p = 0 := by unfold totalRefs at htotal1; omega
    have hpNotRoots : p ∉ a.extRoots := fun hm => by
      have := (countEq_pos_iff_mem a.extRoots p).mpr hm; omega
    have hpNotRest : p ∉ rest := fun hm => by
      have := (countEq_pos_iff_mem rest p).mpr hm; omega
    have hpNotChildOf : ∀ j, j < a.capacity → (a.slots j).alive = true → p ∉ (a.slots j).children := by
      intro j hj hja hm
      have h0 : (if (a.slots j).alive = true then countEq (a.slots j).children p else 0) = 0 :=
        (sumRange_eq_zero_iff.mp hchild0) j hj
      simp only [hja, ↓reduceIte] at h0
      have hpos := (countEq_pos_iff_mem (a.slots j).children p).mpr hm
      omega
    have hidxNeOfValidNe : ∀ q, isValidPtr a q → q ≠ p → q.idx ≠ p.idx := by
      intro q hq hne heq
      apply hne
      cases q; cases p
      simp only at heq hpGen; subst heq
      have h1 := hq.2.2; simp only at h1
      have hg : _ = _ := h1.symm.trans hpGen
      subst hg; rfl
    let freed : SlabEntry :=
      { alive := false, gen := (a.slots p.idx).gen + 1, rc := 0, rank := 0, children := [], payload := .id }
    let a' : SlabArena :=
      { a with
        slots := setFn a.slots p.idx freed
        freeList := p.idx :: a.freeList
        eraQueue := (a.slots p.idx).children ++ rest }
    have hvalPresNe : ∀ q, isValidPtr a q → q ≠ p → isValidPtr a' q := by
      intro q hq hne
      have hidxNe := hidxNeOfValidNe q hq hne
      exact ⟨hq.1, by simp [a', setFn, hidxNe, hq.2.1], by simp [a', setFn, hidxNe, hq.2.2]⟩
    have hpNotFree : p.idx ∉ a.freeList := fun hm => by
      have := (hinv.freeIffDead p.idx hpLt).mp hm
      rw [hpAlive] at this; cases this
    refine
      { oob := fun i hi => by
          dsimp only [a'] at hi
          have hne : i ≠ p.idx := by omega
          simp [setFn, hne, hinv.oob i hi]
        freeNoDup := NoDup.cons hpNotFree hinv.freeNoDup
        freeBound := fun i hi => by
          cases List.mem_cons.mp hi with
          | inl heq => subst heq; exact hpLt
          | inr hrest => exact hinv.freeBound i hrest
        freeIffDead := fun i hi => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn]
          · simp [setFn, hip, hinv.freeIffDead i hi]
        deadClean := fun i hi hd => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn]
          · simp only [setFn, hip, ↓reduceIte] at hd ⊢; exact hinv.deadClean i hi hd
        alivePosRc := fun i hi ha => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn] at ha
          · simp only [setFn, hip, ↓reduceIte] at ha ⊢; exact hinv.alivePosRc i hi ha
        rankBound := fun i hi ha => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn] at ha
          · simp only [setFn, hip, ↓reduceIte] at ha ⊢; exact hinv.rankBound i hi ha
        rootsValid := fun q hq =>
          hvalPresNe q (hinv.rootsValid q hq) (fun heq => hpNotRoots (heq ▸ hq))
        eraValid := fun q hq => by
          cases List.mem_append.mp hq with
          | inl hch =>
            have ⟨hvq, hrk⟩ := hinv.childrenValidAcyclic p.idx hpLt hpAlive q hch
            exact hvalPresNe q hvq (fun heq => by rw [heq] at hrk; omega)
          | inr hrt =>
            exact hvalPresNe q (hinv.eraValid q (hera ▸ List.mem_cons_of_mem p hrt))
              (fun heq => hpNotRest (heq ▸ hrt))
        childrenValidAcyclic := fun i hi ha q hq => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn] at ha
          · simp only [setFn, hip, ↓reduceIte] at ha hq ⊢
            have ⟨hvq, hrk⟩ := hinv.childrenValidAcyclic i hi ha q hq
            have hqNe : q ≠ p := fun heq => hpNotChildOf i hi ha (heq ▸ hq)
            have hqiNe : q.idx ≠ p.idx := hidxNeOfValidNe q hvq hqNe
            exact ⟨hvalPresNe q hvq hqNe, by simp [hqiNe, hrk]⟩
        rcExact := fun i hi ha => by
          by_cases hip : i = p.idx
          · subst hip; simp [setFn] at ha
          · simp only [setFn, hip, ↓reduceIte] at ha ⊢
            have hrc := hinv.rcExact i hi ha
            let q : SlabPtr := ⟨i, (a.slots i).gen⟩
            have hqNe : p ≠ q := fun heq => hip (congrArg SlabPtr.idx heq).symm
            have hchildDiff : liveChildRefs a' q + countEq (a.slots p.idx).children q = liveChildRefs a q := by
              unfold liveChildRefs
              have hupd := sumRange_update (n := a.capacity) (idx := p.idx) (v := 0)
                (fun j => if (a.slots j).alive = true then countEq (a.slots j).children q else 0) hpLt
              have hcongr : sumRange a.capacity
                  (fun j => if (a'.slots j).alive = true then countEq (a'.slots j).children q else 0) =
                  sumRange a.capacity
                  (fun j => if j = p.idx then 0
                    else if (a.slots j).alive = true then countEq (a.slots j).children q else 0) := by
                apply sumRange_congr
                intro j _
                by_cases hjp : j = p.idx
                · subst hjp; simp [a', freed, setFn]
                · simp [a', setFn, hjp]
              rw [hcongr]
              simp only [hpAlive, ↓reduceIte, Nat.add_zero] at hupd
              exact hupd
            unfold totalRefs at hrc ⊢
            simp only [countEq_append]
            rw [hera, countEq_cons] at hrc
            have hqNe' : p ≠ ⟨i, (a.slots i).gen⟩ := hqNe
            simp only [hqNe', ↓reduceIte, Nat.zero_add] at hrc
            dsimp only [q] at hchildDiff
            change (a.slots i).rc =
              countEq a.extRoots ⟨i, (a.slots i).gen⟩ +
              (countEq (a.slots p.idx).children ⟨i, (a.slots i).gen⟩ + countEq rest ⟨i, (a.slots i).gen⟩) +
              liveChildRefs a' ⟨i, (a.slots i).gen⟩
            omega }

/-- Key property: any handle `q` pinned in `extRoots` stays valid and keeps its exact
    payload denotation across `slabEraPop`! -/
theorem slabEraPop_preserves_pinned_root {a : SlabArena} {p q : SlabPtr} {rest : List SlabPtr}
    (hinv : SlabInv a) (hera : a.eraQueue = p :: rest) (hqRoot : q ∈ a.extRoots) :
    isValidPtr (slabEraPop a) q ∧
    denotePtr (slabEraPop a) q = denotePtr a q ∧
    q ∈ (slabEraPop a).extRoots := by
  have hinv' := slabEraPop_preserves_inv hinv hera
  have hqVal : isValidPtr a q := hinv.rootsValid q hqRoot
  have hpVal : isValidPtr a p := hinv.eraValid p (hera ▸ List.mem_cons_self)
  have hpPtrEq : (⟨p.idx, (a.slots p.idx).gen⟩ : SlabPtr) = p := by
    cases p; have h := hpVal.2.2; simp only at h; subst h; rfl
  unfold slabEraPop
  rw [hera]
  dsimp only
  by_cases hgt : 1 < (a.slots p.idx).rc
  · rw [if_pos hgt]
    refine ⟨?_, ?_, hqRoot⟩
    · unfold isValidPtr at hqVal ⊢
      by_cases hqp : q.idx = p.idx
      · rw [hqp] at hqVal
        simp [setFn, hqp, hqVal.1, hqVal.2.1, hqVal.2.2]
      · simp [setFn, hqp, hqVal.1, hqVal.2.1, hqVal.2.2]
    · unfold denotePtr
      by_cases hqp : q.idx = p.idx <;> simp [setFn, hqp]
  · rw [if_neg hgt]
    have hpRcExact : (a.slots p.idx).rc = totalRefs a p := by
      rw [← hpPtrEq]; exact hinv.rcExact p.idx hpVal.1 hpVal.2.1
    have hpRcPos : 0 < (a.slots p.idx).rc := hinv.alivePosRc p.idx hpVal.1 hpVal.2.1
    have hcountEra : 1 ≤ countEq a.eraQueue p := by rw [hera, countEq_cons]; simp
    have hroots0 : countEq a.extRoots p = 0 := by unfold totalRefs at hpRcExact; omega
    have hqNe : q ≠ p := fun heq => by
      have hpos := (countEq_pos_iff_mem a.extRoots p).mpr (heq ▸ hqRoot)
      omega
    have hqiNe : q.idx ≠ p.idx := by
      intro heq
      apply hqNe
      cases q; cases p
      simp only at heq; subst heq
      have h1 := hqVal.2.2; have h2 := hpVal.2.2; simp only at h1 h2
      have hg := h1.symm.trans h2
      subst hg; rfl
    refine ⟨⟨hqVal.1, by simp [setFn, hqiNe, hqVal.2.1], by simp [setFn, hqiNe, hqVal.2.2]⟩,
            by unfold denotePtr; simp [setFn, hqiNe],
            hqRoot⟩

/-! ### Part 3B — Open-Addressed `EpochMemoTable` with Tombstones & Linear Probing -/

/-- Open-addressed `CTL_MEMO` bucket state supporting tombstone eviction and epoch compaction. -/
inductive BucketState where
  | empty                                     : BucketState
  | tombstone                                 : BucketState
  | occupied (key : PureRope) (ptr : SlabPtr) : BucketState
  deriving Repr, DecidableEq

/-- Fixed-capacity open-addressed hash table with tombstones and monotonic quiescent epoch counter. -/
structure EpochMemoTable where
  cap     : Nat
  capPos  : 0 < cap
  buckets : Nat → BucketState
  epoch   : Nat

/-- Linear-probing bucket index modulo table capacity. -/
def probeIdx (hashKey : PureRope → Nat) (cap : Nat) (k : PureRope) (step : Nat) : Nat :=
  (hashKey k + step) % cap

theorem probeIdx_lt (hashKey : PureRope → Nat) (cap : Nat) (hpos : 0 < cap)
    (k : PureRope) (step : Nat) : probeIdx hashKey cap k step < cap :=
  Nat.mod_lt _ hpos

/-- Distinct steps `< cap` always land on distinct linear-probe buckets. -/
theorem mod_add_ne_of_lt {cap h j s : Nat} (hjs : j < s) (hsc : s < cap) :
    (h + j) % cap ≠ (h + s) % cap := by
  intro heq
  have hpos : 0 < cap := by omega
  let r := h % cap
  have hr : r < cap := Nat.mod_lt h hpos
  have hj1 : (h + j) % cap = (r + j) % cap := by
    simp only [r, Nat.add_mod, Nat.mod_mod]
  have hs1 : (h + s) % cap = (r + s) % cap := by
    simp only [r, Nat.add_mod, Nat.mod_mod]
  rw [hj1, hs1] at heq
  have hmodSub : ∀ x, cap ≤ x → x < 2 * cap → x % cap = x - cap := by
    intro x hge hlt
    have hsubLt : x - cap < cap := by omega
    have hsplit : x = (x - cap) + cap := by omega
    calc
      x % cap = ((x - cap) + cap) % cap := congrArg (· % cap) hsplit
      _ = (x - cap) % cap := Nat.add_mod_right (x - cap) cap
      _ = x - cap := Nat.mod_eq_of_lt hsubLt
  have hcase : ∀ a b, a < 2 * cap → b < 2 * cap → a < b → b - a < cap → a % cap ≠ b % cap := by
    intro a b ha hb hab hdiff heq'
    by_cases ha1 : a < cap
    · rw [Nat.mod_eq_of_lt ha1] at heq'
      by_cases hb1 : b < cap
      · rw [Nat.mod_eq_of_lt hb1] at heq'; omega
      · rw [hmodSub b (by omega) hb] at heq'; omega
    · rw [hmodSub a (by omega) ha, hmodSub b (by omega) hb] at heq'; omega
  exact hcase (r + j) (r + s) (by omega) (by omega) (by omega) (by omega) heq

/-- Linear probing visits EVERY bucket `b < cap` at a unique step `s < cap`. -/
theorem probeIdx_surjective (hashKey : PureRope → Nat) {cap : Nat} (hpos : 0 < cap)
    (k : PureRope) {b : Nat} (hb : b < cap) :
    ∃ s, s < cap ∧ probeIdx hashKey cap k s = b := by
  let r := hashKey k % cap
  have hr : r < cap := Nat.mod_lt (hashKey k) hpos
  let s := (b + cap - r) % cap
  refine ⟨s, Nat.mod_lt _ hpos, ?_⟩
  unfold probeIdx
  have h1 : (hashKey k + s) % cap = (r + (b + cap - r)) % cap := by
    simp only [r, s, Nat.add_mod, Nat.mod_mod]
  rw [h1]
  have h3 : r + (b + cap - r) = b + cap := by omega
  rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- Bounded linear-probing lookup: stops at `.empty`, skips `.tombstone`, matches `.occupied k p`. -/
def memoLookupAux (hashKey : PureRope → Nat) (t : EpochMemoTable) (k : PureRope) :
    Nat → Nat → Option SlabPtr
  | 0, _ => none
  | fuel + 1, step =>
    match t.buckets (probeIdx hashKey t.cap k step) with
    | .empty => none
    | .tombstone => memoLookupAux hashKey t k fuel (step + 1)
    | .occupied k' ptr =>
      if k' = k then some ptr
      else memoLookupAux hashKey t k fuel (step + 1)

def memoLookup (hashKey : PureRope → Nat) (t : EpochMemoTable) (k : PureRope) : Option SlabPtr :=
  memoLookupAux hashKey t k t.cap 0

def liveEntryCount (t : EpochMemoTable) : Nat :=
  sumRange t.cap (fun b => match t.buckets b with | .occupied _ _ => 1 | _ => 0)

def tombstoneCount (t : EpochMemoTable) : Nat :=
  sumRange t.cap (fun b => match t.buckets b with | .tombstone => 1 | _ => 0)

def emptyBucketCount (t : EpochMemoTable) : Nat :=
  sumRange t.cap (fun b => match t.buckets b with | .empty => 1 | _ => 0)

/-- Exact bucket count conservation: `live + tombstones + empty = cap`. -/
theorem bucket_counts_partition (t : EpochMemoTable) :
    liveEntryCount t + tombstoneCount t + emptyBucketCount t = t.cap := by
  unfold liveEntryCount tombstoneCount emptyBucketCount
  rw [← sumRange_add, ← sumRange_add]
  have h1 : sumRange t.cap (fun b =>
      (match t.buckets b with | .occupied _ _ => 1 | _ => 0) +
      (match t.buckets b with | .tombstone => 1 | _ => 0) +
      (match t.buckets b with | .empty => 1 | _ => 0)) =
      sumRange t.cap (fun _ => 1) := by
    apply sumRange_congr
    intro b _
    cases t.buckets b <;> rfl
  rw [h1, sumRange_const_one]

/-- Open-addressed table well-formedness invariant (`MemoTableInv`):
    1. `uniqueKeys` (deduplication soundness): each live key occupies at most one bucket `< cap`,
    2. `probeChainIntact`: every live entry at `b < cap` lies on a contiguous non-empty linear
       probe chain from `hashKey k % cap` (`probeIdx ... s = b`, no `.empty` at `j < s`). -/
structure MemoTableInv (hashKey : PureRope → Nat) (t : EpochMemoTable) : Prop where
  uniqueKeys : ∀ b1 b2 k p1 p2,
    b1 < t.cap → b2 < t.cap →
    t.buckets b1 = .occupied k p1 →
    t.buckets b2 = .occupied k p2 →
    b1 = b2
  probeChainIntact : ∀ b k p,
    b < t.cap → t.buckets b = .occupied k p →
    ∃ s, s < t.cap ∧
      probeIdx hashKey t.cap k s = b ∧
      ∀ j, j < s → t.buckets (probeIdx hashKey t.cap k j) ≠ .empty

theorem memoLookupAux_sound {hashKey : PureRope → Nat} {t : EpochMemoTable} {k : PureRope}
    {p : SlabPtr} :
    ∀ fuel step, memoLookupAux hashKey t k fuel step = some p →
      ∃ b, b < t.cap ∧ t.buckets b = .occupied k p := by
  intro fuel
  induction fuel with
  | zero => intro step h; simp [memoLookupAux] at h
  | succ f ih =>
    intro step h
    unfold memoLookupAux at h
    cases hb : t.buckets (probeIdx hashKey t.cap k step) with
    | empty => rw [hb] at h; cases h
    | tombstone =>
      rw [hb] at h
      exact ih (step + 1) h
    | occupied k' ptr =>
      rw [hb] at h
      dsimp only at h
      by_cases hk : k' = k
      · subst hk
        rw [if_pos rfl] at h
        injection h with hptr
        subst hptr
        exact ⟨probeIdx hashKey t.cap k' step, probeIdx_lt hashKey t.cap t.capPos k' step, hb⟩
      · rw [if_neg hk] at h
        exact ih (step + 1) h

theorem memoLookupAux_complete {hashKey : PureRope → Nat} {t : EpochMemoTable} {k : PureRope}
    {p : SlabPtr} (hinv : MemoTableInv hashKey t)
    {s : Nat} (hs : s < t.cap)
    (hat : t.buckets (probeIdx hashKey t.cap k s) = .occupied k p)
    (hchain : ∀ j, j < s → t.buckets (probeIdx hashKey t.cap k j) ≠ .empty) :
    ∀ fuel step, step ≤ s → s - step < fuel →
      memoLookupAux hashKey t k fuel step = some p := by
  intro fuel
  induction fuel with
  | zero => intro step _ hlt; omega
  | succ f ih =>
    intro step hle hlt
    unfold memoLookupAux
    by_cases heq : step = s
    · subst heq
      rw [hat]
      simp
    · have hstepLt : step < s := by omega
      have hneEmpty := hchain step hstepLt
      cases hb : t.buckets (probeIdx hashKey t.cap k step) with
      | empty => exact absurd hb hneEmpty
      | tombstone =>
        exact ih (step + 1) (by omega) (by omega)
      | occupied k' ptr =>
        by_cases hk : k' = k
        · subst hk
          exfalso
          have hbEq := hinv.uniqueKeys
            (probeIdx hashKey t.cap k' step) (probeIdx hashKey t.cap k' s) k' ptr p
            (probeIdx_lt hashKey t.cap t.capPos k' step)
            (probeIdx_lt hashKey t.cap t.capPos k' s)
            hb hat
          exact mod_add_ne_of_lt hstepLt hs hbEq
        · simp only [hk, ↓reduceIte]
          exact ih (step + 1) (by omega) (by omega)

/-- Exact characterization of open-addressed linear-probing lookup under `MemoTableInv`:
    `memoLookup hashKey t k = some p ↔ ∃ b < t.cap, t.buckets b = .occupied k p`. -/
theorem memoLookup_iff_occupied {hashKey : PureRope → Nat} {t : EpochMemoTable}
    (hinv : MemoTableInv hashKey t) (k : PureRope) (p : SlabPtr) :
    memoLookup hashKey t k = some p ↔ ∃ b, b < t.cap ∧ t.buckets b = .occupied k p := by
  constructor
  · exact memoLookupAux_sound t.cap 0
  · intro ⟨b, hbLt, hbEq⟩
    obtain ⟨s, hsLt, hsProbe, hchain⟩ := hinv.probeChainIntact b k p hbLt hbEq
    rw [← hsProbe] at hbEq
    exact memoLookupAux_complete hinv hsLt hbEq hchain t.cap 0 (Nat.zero_le s) (by omega)

/-- Tombstone eviction at bucket `b`: replaces `.occupied k p` with `.tombstone`,
    preserving `MemoTableInv` (never breaks any remaining key's linear probe chain!). -/
def markTombstone (t : EpochMemoTable) (b : Nat) : EpochMemoTable :=
  { t with buckets := setFn t.buckets b .tombstone }

theorem markTombstone_preserves_inv {hashKey : PureRope → Nat} {t : EpochMemoTable} {b : Nat}
    (hinv : MemoTableInv hashKey t) :
    MemoTableInv hashKey (markTombstone t b) where
  uniqueKeys := fun b1 b2 k p1 p2 h1 h2 hb1 hb2 => by
    have h1ne : b1 ≠ b := by
      intro heq; subst heq; simp [markTombstone, setFn] at hb1
    have h2ne : b2 ≠ b := by
      intro heq; subst heq; simp [markTombstone, setFn] at hb2
    simp only [markTombstone, setFn, h1ne, h2ne, ↓reduceIte] at hb1 hb2
    exact hinv.uniqueKeys b1 b2 k p1 p2 h1 h2 hb1 hb2
  probeChainIntact := fun b' k p hb'Lt hb'Eq => by
    have hne : b' ≠ b := by
      intro heq; subst heq; simp [markTombstone, setFn] at hb'Eq
    simp only [markTombstone, setFn, hne, ↓reduceIte] at hb'Eq
    obtain ⟨s, hsLt, hsProbe, hchain⟩ := hinv.probeChainIntact b' k p hb'Lt hb'Eq
    refine ⟨s, hsLt, hsProbe, fun j hj => ?_⟩
    by_cases hjb : probeIdx hashKey t.cap k j = b
    · simp [markTombstone, setFn, hjb]
    · simp [markTombstone, setFn, hjb, hchain j hj]

/-! ### Part 3C — Quiescent-Epoch Compaction & Doubling Resizing (`resizeTable`) -/

/-- Find the first `.empty` bucket along the linear probe sequence starting at `step`. -/
def findEmptyAux (hashKey : PureRope → Nat) (t : EpochMemoTable) (k : PureRope) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, step =>
    let b := probeIdx hashKey t.cap k step
    match t.buckets b with
    | .empty => some step
    | _ => findEmptyAux hashKey t k fuel (step + 1)

theorem findEmptyAux_spec {hashKey : PureRope → Nat} {t : EpochMemoTable} {k : PureRope} :
    ∀ fuel step s,
      findEmptyAux hashKey t k fuel step = some s →
      step ≤ s ∧ s < step + fuel ∧
      t.buckets (probeIdx hashKey t.cap k s) = .empty ∧
      (∀ j, step ≤ j → j < s → t.buckets (probeIdx hashKey t.cap k j) ≠ .empty) := by
  intro fuel
  induction fuel with
  | zero => intro step s h; simp [findEmptyAux] at h
  | succ f ih =>
    intro step s h
    unfold findEmptyAux at h
    dsimp only at h
    cases hb : t.buckets (probeIdx hashKey t.cap k step) with
    | empty =>
      rw [hb] at h
      injection h with hs
      subst hs
      exact ⟨Nat.le_refl _, by omega, hb, fun j h1 h2 => by omega⟩
    | tombstone =>
      rw [hb] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (step + 1) s h
      refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjs : j = step
      · subst hjs; rw [hb]; intro hc; cases hc
      · exact h4 j (by omega) hj2
    | occupied k' p' =>
      rw [hb] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (step + 1) s h
      refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjs : j = step
      · subst hjs; rw [hb]; intro hc; cases hc
      · exact h4 j (by omega) hj2

theorem findEmptyAux_exists {hashKey : PureRope → Nat} {t : EpochMemoTable} {k : PureRope} :
    ∀ fuel step s,
      step ≤ s → s < step + fuel →
      t.buckets (probeIdx hashKey t.cap k s) = .empty →
      ∃ s', findEmptyAux hashKey t k fuel step = some s' := by
  intro fuel
  induction fuel with
  | zero => intro step s _ hlt _; omega
  | succ f ih =>
    intro step s hle hlt hat
    unfold findEmptyAux
    dsimp only
    cases hb : t.buckets (probeIdx hashKey t.cap k step) with
    | empty => exact ⟨step, rfl⟩
    | tombstone =>
      have hne : step ≠ s := fun heq => by rw [heq, hat] at hb; cases hb
      exact ih (step + 1) s (by omega) (by omega) hat
    | occupied _ _ =>
      have hne : step ≠ s := fun heq => by rw [heq, hat] at hb; cases hb
      exact ih (step + 1) s (by omega) (by omega) hat

/-- If `emptyBucketCount t > 0`, linear probing ALWAYS finds an empty bucket in `< t.cap` steps! -/
theorem findEmpty_some_of_has_empty {hashKey : PureRope → Nat} {t : EpochMemoTable}
    (k : PureRope) (hempty : 0 < emptyBucketCount t) :
    ∃ s, findEmptyAux hashKey t k t.cap 0 = some s ∧
      s < t.cap ∧
      t.buckets (probeIdx hashKey t.cap k s) = .empty ∧
      (∀ j, j < s → t.buckets (probeIdx hashKey t.cap k j) ≠ .empty) := by
  have hexBucket : ∃ b, b < t.cap ∧ t.buckets b = .empty := by
    have hnotAll : ¬ (∀ b, b < t.cap → (match t.buckets b with | .empty => 1 | _ => 0) = 0) := by
      intro hall
      have h0 : emptyBucketCount t = 0 := sumRange_eq_zero_iff.mpr hall
      omega
    -- Constructively extract an empty bucket via induction on `n`
    have hfind : ∀ n, 0 < sumRange n (fun b => match t.buckets b with | .empty => 1 | _ => 0) →
        ∃ b, b < n ∧ t.buckets b = .empty := by
      intro n
      induction n with
      | zero => intro h; simp at h
      | succ m ih =>
        intro h
        simp only [sumRange_succ] at h
        cases hm : t.buckets m with
        | empty => exact ⟨m, Nat.lt_succ_self m, hm⟩
        | tombstone =>
          simp only [hm, Nat.add_zero] at h
          obtain ⟨b, hb, hbe⟩ := ih h
          exact ⟨b, Nat.lt_succ_of_lt hb, hbe⟩
        | occupied _ _ =>
          simp only [hm, Nat.add_zero] at h
          obtain ⟨b, hb, hbe⟩ := ih h
          exact ⟨b, Nat.lt_succ_of_lt hb, hbe⟩
    exact hfind t.cap hempty
  obtain ⟨b0, hb0Lt, hb0Empty⟩ := hexBucket
  obtain ⟨s0, hs0Lt, hs0Probe⟩ := probeIdx_surjective hashKey t.capPos k hb0Lt
  obtain ⟨s, hsome⟩ := findEmptyAux_exists t.cap 0 s0 (Nat.zero_le s0) (by omega) (hs0Probe ▸ hb0Empty)
  obtain ⟨_, hsLt, hsEmpty, hchain⟩ := findEmptyAux_spec t.cap 0 s hsome
  exact ⟨s, hsome, by omega, hsEmpty, fun j hj => hchain j (Nat.zero_le j) hj⟩

/-- Insert `(k, p)` into a tombstone-free table at the first empty linear-probe bucket. -/
def insertFresh (hashKey : PureRope → Nat) (t : EpochMemoTable) (k : PureRope) (p : SlabPtr) :
    EpochMemoTable :=
  match findEmptyAux hashKey t k t.cap 0 with
  | some s =>
    let b := probeIdx hashKey t.cap k s
    { t with buckets := setFn t.buckets b (.occupied k p) }
  | none => t

theorem insertFresh_spec {hashKey : PureRope → Nat} {t : EpochMemoTable}
    {k : PureRope} {p : SlabPtr}
    (hinv : MemoTableInv hashKey t)
    (htomb0 : tombstoneCount t = 0)
    (hliveLt : liveEntryCount t < t.cap)
    (hfresh : ∀ b, b < t.cap → ∀ p', t.buckets b ≠ .occupied k p') :
    let t' := insertFresh hashKey t k p
    t'.cap = t.cap ∧
    t'.epoch = t.epoch ∧
    MemoTableInv hashKey t' ∧
    tombstoneCount t' = 0 ∧
    liveEntryCount t' = liveEntryCount t + 1 ∧
    (∀ k' p', (∃ b, b < t'.cap ∧ t'.buckets b = .occupied k' p') ↔
      ((k' = k ∧ p' = p) ∨ (∃ b, b < t.cap ∧ t.buckets b = .occupied k' p'))) := by
  have hpart := bucket_counts_partition t
  have hemptyPos : 0 < emptyBucketCount t := by omega
  obtain ⟨s, hsome, hsLt, hsEmpty, hsChain⟩ := findEmpty_some_of_has_empty k hemptyPos
  let bIns := probeIdx hashKey t.cap k s
  have hbInsLt : bIns < t.cap := probeIdx_lt hashKey t.cap t.capPos k s
  have ht'Eq : insertFresh hashKey t k p =
      { t with buckets := setFn t.buckets bIns (.occupied k p) } := by
    unfold insertFresh
    rw [hsome]
  rw [ht'Eq]
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · -- `MemoTableInv`
    refine
      { uniqueKeys := fun b1 b2 k' p1 p2 h1 h2 hb1 hb2 => by
          by_cases h1i : b1 = bIns
          · by_cases h2i : b2 = bIns
            · exact h1i.trans h2i.symm
            · subst h1i
              simp only [setFn, ↓reduceIte] at hb1
              simp only [setFn, h2i, ↓reduceIte] at hb2
              injection hb1 with hkEq _
              subst hkEq
              exact absurd hb2 (hfresh b2 h2 p2)
          · by_cases h2i : b2 = bIns
            · subst h2i
              simp only [setFn, h1i, ↓reduceIte] at hb1
              simp only [setFn, ↓reduceIte] at hb2
              injection hb2 with hkEq _
              subst hkEq
              exact absurd hb1 (hfresh b1 h1 p1)
            · simp only [setFn, h1i, h2i, ↓reduceIte] at hb1 hb2
              exact hinv.uniqueKeys b1 b2 k' p1 p2 h1 h2 hb1 hb2
        probeChainIntact := fun b' k' p' hb'Lt hb'Eq => by
          by_cases hbi : b' = bIns
          · subst hbi
            simp only [setFn, ↓reduceIte] at hb'Eq
            injection hb'Eq with hkEq hpEq
            subst hkEq; subst hpEq
            refine ⟨s, hsLt, rfl, fun j hj => ?_⟩
            by_cases hji : probeIdx hashKey t.cap k j = bIns
            · simp [setFn, hji]
            · simp only [setFn, hji, ↓reduceIte]; exact hsChain j hj
          · simp only [setFn, hbi, ↓reduceIte] at hb'Eq
            obtain ⟨s', hs'Lt, hs'Probe, hch'⟩ := hinv.probeChainIntact b' k' p' hb'Lt hb'Eq
            refine ⟨s', hs'Lt, hs'Probe, fun j hj => ?_⟩
            by_cases hji : probeIdx hashKey t.cap k' j = bIns
            · simp [setFn, hji]
            · simp [setFn, hji, hch' j hj] }
  · -- `tombstoneCount = 0`
    unfold tombstoneCount at htomb0 ⊢
    apply sumRange_eq_zero_iff.mpr
    intro j hj
    by_cases hji : j = bIns
    · subst hji; simp [setFn]
    · simp only [setFn, hji, ↓reduceIte]
      exact (sumRange_eq_zero_iff.mp htomb0) j hj
  · -- `liveEntryCount = liveEntryCount t + 1`
    unfold liveEntryCount
    have hupd := sumRange_update (n := t.cap) (idx := bIns) (v := 1)
      (fun j => match t.buckets j with | .occupied _ _ => 1 | _ => 0) hbInsLt
    have hcongr : sumRange t.cap
        (fun j => match setFn t.buckets bIns (.occupied k p) j with | .occupied _ _ => 1 | _ => 0) =
        sumRange t.cap
        (fun j => if j = bIns then 1 else match t.buckets j with | .occupied _ _ => 1 | _ => 0) := by
      apply sumRange_congr
      intro j _
      by_cases hji : j = bIns
      · subst hji; simp [setFn]
      · simp [setFn, hji]
    rw [hcongr]
    dsimp only at hupd
    have hbEmptyVal : (match t.buckets bIns with | .occupied _ _ => 1 | _ => 0) = 0 := by
      rw [hsEmpty]
    rw [hbEmptyVal, Nat.add_zero] at hupd
    exact hupd
  · -- Exact occupancy characterization
    intro k' p'
    constructor
    · intro ⟨b, hbLt, hbEq⟩
      by_cases hbi : b = bIns
      · subst hbi
        simp only [setFn, ↓reduceIte] at hbEq
        injection hbEq with hkEq hpEq
        exact Or.inl ⟨hkEq.symm, hpEq.symm⟩
      · simp only [setFn, hbi, ↓reduceIte] at hbEq
        exact Or.inr ⟨b, hbLt, hbEq⟩
    · intro hdisj
      cases hdisj with
      | inl heq =>
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨bIns, hbInsLt, by simp [setFn]⟩
      | inr hex =>
        rcases hex with ⟨b, hbLt, hbEq⟩
        have hbi : b ≠ bIns := fun heq => by rw [heq, hsEmpty] at hbEq; cases hbEq
        exact ⟨b, hbLt, by simp [setFn, hbi, hbEq]⟩

/-- Extract all live `(key, ptr)` entries from buckets `0 .. n - 1`, skipping `.empty` & `.tombstone`. -/
def extractLiveAux (t : EpochMemoTable) : Nat → List (PureRope × SlabPtr)
  | 0 => []
  | n + 1 =>
    let rest := extractLiveAux t n
    match t.buckets n with
    | .occupied k p => (k, p) :: rest
    | _ => rest

def extractLive (t : EpochMemoTable) : List (PureRope × SlabPtr) :=
  extractLiveAux t t.cap

theorem extractLiveAux_mem_iff (t : EpochMemoTable) (n : Nat) (k : PureRope) (p : SlabPtr) :
    (k, p) ∈ extractLiveAux t n ↔ ∃ b, b < n ∧ t.buckets b = .occupied k p := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨b, hb, _⟩; omega
  | succ m ih =>
    unfold extractLiveAux
    cases hm : t.buckets m with
    | empty =>
      dsimp only
      rw [ih]
      constructor
      · intro ⟨b, hb, hbe⟩; exact ⟨b, Nat.lt_succ_of_lt hb, hbe⟩
      · intro ⟨b, hb, hbe⟩
        have hne : b ≠ m := fun heq => by rw [heq, hm] at hbe; cases hbe
        exact ⟨b, by omega, hbe⟩
    | tombstone =>
      dsimp only
      rw [ih]
      constructor
      · intro ⟨b, hb, hbe⟩; exact ⟨b, Nat.lt_succ_of_lt hb, hbe⟩
      · intro ⟨b, hb, hbe⟩
        have hne : b ≠ m := fun heq => by rw [heq, hm] at hbe; cases hbe
        exact ⟨b, by omega, hbe⟩
    | occupied k0 p0 =>
      dsimp only
      rw [List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq =>
          injection heq with hk hp; subst hk; subst hp
          exact ⟨m, Nat.lt_succ_self m, hm⟩
        | inr hex =>
          rcases hex with ⟨b, hb, hbe⟩
          exact ⟨b, Nat.lt_succ_of_lt hb, hbe⟩
      · intro ⟨b, hb, hbe⟩
        by_cases hbm : b = m
        · subst hbm
          rw [hm] at hbe
          injection hbe with hk hp; subst hk; subst hp
          exact Or.inl rfl
        · exact Or.inr ⟨b, by omega, hbe⟩

theorem extractLiveAux_length (t : EpochMemoTable) (n : Nat) :
    (extractLiveAux t n).length =
      sumRange n (fun b => match t.buckets b with | .occupied _ _ => 1 | _ => 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold extractLiveAux
    simp only [sumRange_succ]
    cases hm : t.buckets m <;> simp [ih] <;> omega

theorem extractLive_nodup_keys {hashKey : PureRope → Nat} {t : EpochMemoTable}
    (hinv : MemoTableInv hashKey t) :
    ∀ n, n ≤ t.cap → NoDup ((extractLiveAux t n).map Prod.fst) := by
  intro n
  induction n with
  | zero => intro _; exact NoDup.nil
  | succ m ih =>
    intro hle
    unfold extractLiveAux
    cases hm : t.buckets m with
    | empty => exact ih (by omega)
    | tombstone => exact ih (by omega)
    | occupied k0 p0 =>
      dsimp only [List.map]
      apply NoDup.cons _ (ih (by omega))
      intro hmem
      obtain ⟨⟨k', p'⟩, hkpMem, hfst⟩ := List.mem_map.mp hmem
      dsimp only at hfst
      subst hfst
      obtain ⟨b, hbLt, hbEq⟩ := (extractLiveAux_mem_iff t m k' p').mp hkpMem
      have hbm := hinv.uniqueKeys b m k' p' p0 (by omega) (by omega) hbEq hm
      omega

/-- Fresh empty epoch table of capacity `cap > 0` at `epoch`. -/
def emptyEpochTable (cap : Nat) (hpos : 0 < cap) (epoch : Nat) : EpochMemoTable :=
  { cap := cap, capPos := hpos, buckets := fun _ => .empty, epoch := epoch }

theorem emptyEpochTable_props (hashKey : PureRope → Nat) (cap : Nat) (hpos : 0 < cap) (ep : Nat) :
    MemoTableInv hashKey (emptyEpochTable cap hpos ep) ∧
    tombstoneCount (emptyEpochTable cap hpos ep) = 0 ∧
    liveEntryCount (emptyEpochTable cap hpos ep) = 0 := by
  refine ⟨{ uniqueKeys := fun _ _ _ _ _ _ _ h _ => by cases h
            probeChainIntact := fun _ _ _ _ h => by cases h },
          sumRange_zero_fn cap, sumRange_zero_fn cap⟩

/-- Re-insert a list of distinct live `(key, ptr)` entries into a fresh table. -/
def insertFreshList (hashKey : PureRope → Nat) (t : EpochMemoTable) :
    List (PureRope × SlabPtr) → EpochMemoTable
  | [] => t
  | (k, p) :: rest => insertFresh hashKey (insertFreshList hashKey t rest) k p

theorem insertFreshList_spec (hashKey : PureRope → Nat)
    (t0 : EpochMemoTable)
    (hinv0 : MemoTableInv hashKey t0)
    (htomb0 : tombstoneCount t0 = 0)
    (hlive0 : liveEntryCount t0 = 0)
    (entries : List (PureRope × SlabPtr))
    (hndKeys : NoDup (entries.map Prod.fst))
    (hfit : entries.length ≤ t0.cap) :
    let t' := insertFreshList hashKey t0 entries
    t'.cap = t0.cap ∧
    t'.epoch = t0.epoch ∧
    MemoTableInv hashKey t' ∧
    tombstoneCount t' = 0 ∧
    liveEntryCount t' = entries.length ∧
    (∀ k p, (∃ b, b < t'.cap ∧ t'.buckets b = .occupied k p) ↔ (k, p) ∈ entries) := by
  induction entries with
  | nil =>
    refine ⟨rfl, rfl, hinv0, htomb0, hlive0, fun k p => ?_⟩
    constructor
    · intro ⟨b, hbLt, hbEq⟩
      dsimp only [insertFreshList] at hbLt hbEq
      have h0 := (sumRange_eq_zero_iff.mp hlive0) b hbLt
      rw [hbEq] at h0
      cases h0
    · intro h; cases h
  | cons kp rest ih =>
    rcases kp with ⟨k, p⟩
    cases hndKeys with
    | cons hkNotIn hndRest =>
      have hfitRest : rest.length ≤ t0.cap := by simp at hfit; omega
      obtain ⟨hcapR, hepR, hinvR, htombR, hliveR, hoccR⟩ := ih hndRest hfitRest
      have hliveLt : liveEntryCount (insertFreshList hashKey t0 rest) <
          (insertFreshList hashKey t0 rest).cap := by
        rw [hcapR, hliveR]; simp at hfit; omega
      have hfreshK : ∀ b, b < (insertFreshList hashKey t0 rest).cap →
          ∀ p', (insertFreshList hashKey t0 rest).buckets b ≠ .occupied k p' := by
        intro b hbLt p' hbEq
        have hmem : (k, p') ∈ rest := (hoccR k p').mp ⟨b, hbLt, hbEq⟩
        exact hkNotIn (List.mem_map.mpr ⟨(k, p'), hmem, rfl⟩)
      obtain ⟨hcapI, hepI, hinvI, htombI, hliveI, hoccI⟩ :=
        insertFresh_spec hinvR htombR hliveLt hfreshK
      refine ⟨hcapI.trans hcapR, hepI.trans hepR, hinvI, htombI, ?_, ?_⟩
      · simp only [insertFreshList, hliveI, hliveR, List.length_cons]
      · intro k' p'
        simp only [insertFreshList, List.mem_cons]
        rw [hoccI k' p', hoccR k' p']
        constructor
        · intro h
          cases h with
          | inl heq => rcases heq with ⟨rfl, rfl⟩; exact Or.inl rfl
          | inr hm => exact Or.inr hm
        · intro h
          cases h with
          | inl heq => injection heq with hk hp; exact Or.inl ⟨hk, hp⟩
          | inr hm => exact Or.inr hm

/-- **Quiescent-Epoch Doubling Compaction & Resize (`resizeTable`)**:
    Allocates a fresh tombstone-free table with `newCap = 2 * t.cap`, increments `epoch := t.epoch + 1`,
    skips ALL `.empty` and `.tombstone` buckets, and re-inserts all live entries. -/
def resizeTable (hashKey : PureRope → Nat) (t : EpochMemoTable) : EpochMemoTable :=
  let newCap := 2 * t.cap
  let fresh := emptyEpochTable newCap (by have := t.capPos; omega) (t.epoch + 1)
  insertFreshList hashKey fresh (extractLive t)

/-- Master table-level theorem for quiescent-epoch doubling compaction & resizing:
    preserves `MemoTableInv` (`uniqueKeys` + `probeChainIntact`), drops `tombstoneCount` to `0`,
    doubles capacity (`2 * liveEntryCount ≤ newCap`), and preserves `memoLookup` **identically**
    for EVERY key `k : PureRope`! -/
theorem resizeTable_sound {hashKey : PureRope → Nat} {t : EpochMemoTable}
    (hinv : MemoTableInv hashKey t) :
    let t' := resizeTable hashKey t
    t'.cap = 2 * t.cap ∧
    t'.epoch = t.epoch + 1 ∧
    MemoTableInv hashKey t' ∧
    tombstoneCount t' = 0 ∧
    liveEntryCount t' = liveEntryCount t ∧
    2 * liveEntryCount t' ≤ t'.cap ∧
    (∀ k p, (∃ b, b < t'.cap ∧ t'.buckets b = .occupied k p) ↔
            (∃ b, b < t.cap ∧ t.buckets b = .occupied k p)) ∧
    (∀ k, memoLookup hashKey t' k = memoLookup hashKey t k) := by
  have hnewPos : 0 < 2 * t.cap := by have := t.capPos; omega
  have ⟨hinvE, htombE, hliveE⟩ := emptyEpochTable_props hashKey (2 * t.cap) hnewPos (t.epoch + 1)
  have hndKeys := extractLive_nodup_keys hinv t.cap (Nat.le_refl t.cap)
  have hlenEq : (extractLive t).length = liveEntryCount t := extractLiveAux_length t t.cap
  have hpart := bucket_counts_partition t
  have hfit : (extractLive t).length ≤ (emptyEpochTable (2 * t.cap) hnewPos (t.epoch + 1)).cap := by
    dsimp [emptyEpochTable]; omega
  obtain ⟨hcap, hep, hinv', htomb', hlive', hocc'⟩ :=
    insertFreshList_spec hashKey (emptyEpochTable (2 * t.cap) hnewPos (t.epoch + 1))
      hinvE htombE hliveE (extractLive t) hndKeys hfit
  have hoccIff : ∀ k p,
      (∃ b, b < (resizeTable hashKey t).cap ∧ (resizeTable hashKey t).buckets b = .occupied k p) ↔
      (∃ b, b < t.cap ∧ t.buckets b = .occupied k p) := by
    intro k p
    exact (hocc' k p).trans (extractLiveAux_mem_iff t t.cap k p)
  have hlookupEq : ∀ k, memoLookup hashKey (resizeTable hashKey t) k = memoLookup hashKey t k := by
    intro k
    cases hl : memoLookup hashKey t k with
    | some p =>
      have hex := (memoLookup_iff_occupied hinv k p).mp hl
      have hex' := (hoccIff k p).mpr hex
      exact (memoLookup_iff_occupied hinv' k p).mpr hex'
    | none =>
      cases hl' : memoLookup hashKey (resizeTable hashKey t) k with
      | none => rfl
      | some p =>
        have hex' := (memoLookup_iff_occupied hinv' k p).mp hl'
        have hex := (hoccIff k p).mp hex'
        have hsome := (memoLookup_iff_occupied hinv k p).mpr hex
        rw [hl] at hsome; cases hsome
  refine ⟨hcap, hep, hinv', htomb', hlive'.trans hlenEq, ?_, hoccIff, hlookupEq⟩
  have hcap' : (resizeTable hashKey t).cap = 2 * t.cap := hcap
  have hlive'' : liveEntryCount (resizeTable hashKey t) = liveEntryCount t := hlive'.trans hlenEq
  rw [hcap', hlive'']
  omega

/-! ### Part 3D — Coupled `EpochMemoArena` + Pure S8S10 Interaction-Net Observational Confluence -/

/-- Coupled Flat-Slab Arena + Quiescent-Epoch `CTL_MEMO` table. -/
structure EpochMemoArenaState where
  arena : SlabArena
  table : EpochMemoTable

/-- Joint well-formedness: exact `SlabInv` + `MemoTableInv` + every live bucket denotes its key
    and is pinned in `extRoots`. -/
structure EpochMemoArenaWF (hashKey : PureRope → Nat) (st : EpochMemoArenaState) : Prop where
  slabInv      : SlabInv st.arena
  tableInv     : MemoTableInv hashKey st.table
  bucketsValid : ∀ b, b < st.table.cap →
    ∀ k p, st.table.buckets b = .occupied k p →
      isValidPtr st.arena p ∧ denotePtr st.arena p = k ∧ p ∈ st.arena.extRoots

/-- Evict bucket `b` (`occupied k p`) to `.tombstone` and drop its `extRoots` pin into `CTL_ERA`. -/
def evictToTombstone (st : EpochMemoArenaState) (b : Nat)
    (pre : List SlabPtr) (p : SlabPtr) (post : List SlabPtr) : EpochMemoArenaState :=
  { arena := slabDropRoot st.arena pre p post
    table := markTombstone st.table b }

theorem evictToTombstone_preserves_wf {hashKey : PureRope → Nat} {st : EpochMemoArenaState}
    {b : Nat} {k : PureRope} {pre post : List SlabPtr} {p : SlabPtr}
    (hwf : EpochMemoArenaWF hashKey st)
    (hbLt : b < st.table.cap)
    (hbEq : st.table.buckets b = .occupied k p)
    (hroots : st.arena.extRoots = pre ++ p :: post)
    -- Every other occupied bucket holds a distinct pointer (or `p` remains in `pre ++ post`)
    (hotherPinned : ∀ b', b' < st.table.cap → b' ≠ b →
      ∀ k' p', st.table.buckets b' = .occupied k' p' → p' ∈ pre ++ post) :
    EpochMemoArenaWF hashKey (evictToTombstone st b pre p post) where
  slabInv := slabDropRoot_preserves_inv hwf.slabInv hroots
  tableInv := markTombstone_preserves_inv hwf.tableInv
  bucketsValid := fun b' hb'Lt k' p' hb'Eq => by
    have hne : b' ≠ b := fun heq => by subst heq; simp [evictToTombstone, markTombstone, setFn] at hb'Eq
    simp only [evictToTombstone, markTombstone, setFn, hne, ↓reduceIte] at hb'Eq
    have ⟨hvp, hden, _⟩ := hwf.bucketsValid b' hb'Lt k' p' hb'Eq
    exact ⟨hvp, hden, hotherPinned b' hb'Lt hne k' p' hb'Eq⟩

/-- Quiescent-epoch barrier compaction & doubling resize on `EpochMemoArenaState` (leaves `SlabArena`
    bit-for-bit untouched, preserving ALL RC counts, `SlabInv`, and denotations!). -/
def epochCompactResize (hashKey : PureRope → Nat) (st : EpochMemoArenaState) :
    EpochMemoArenaState :=
  { arena := st.arena
    table := resizeTable hashKey st.table }

theorem epochCompactResize_preserves_wf {hashKey : PureRope → Nat} {st : EpochMemoArenaState}
    (hwf : EpochMemoArenaWF hashKey st) :
    EpochMemoArenaWF hashKey (epochCompactResize hashKey st) := by
  have ⟨_, _, hinv', _, _, _, hoccIff, _⟩ := resizeTable_sound hwf.tableInv
  refine ⟨hwf.slabInv, hinv', fun b hbLt k p hbEq => ?_⟩
  obtain ⟨bOld, hbOldLt, hbOldEq⟩ := (hoccIff k p).mp ⟨b, hbLt, hbEq⟩
  exact hwf.bucketsValid bOld hbOldLt k p hbOldEq

/-- Pure Layer-0 S8S10 Interaction-Net state (single-principal-port pairing `pp`, matching Track 27I)
    for proving full observational confluence across arbitrary epoch compactions. -/
inductive L0NodeKind where
  | active (delta : Counts) : L0NodeKind
  | fired                   : L0NodeKind
  deriving Repr, DecidableEq

structure PureNetState where
  nodes  : Nat → L0NodeKind
  counts : Counts

def firePairPure (s : PureNetState) (a b : Nat) (d : Counts) : PureNetState :=
  { nodes := setFn (setFn s.nodes a .fired) b .fired
    counts := Counts.add s.counts d }

/-- Single-step pure S8S10 active-pair reduction under single-principal-port involution `pp`. -/
inductive PureStep (pp : Nat → Option Nat) : PureNetState → PureNetState → Prop where
  | fire (s : PureNetState) (a b : Nat) (d : Counts)
      (hne : a ≠ b)
      (hppA : pp a = some b)
      (hppB : pp b = some a)
      (ha : s.nodes a = .active d)
      (hb : s.nodes b = .active d) :
      PureStep pp s (firePairPure s a b d)

inductive PureSteps (pp : Nat → Option Nat) : PureNetState → PureNetState → Prop where
  | refl (s : PureNetState) : PureSteps pp s s
  | step {s1 s2 s3 : PureNetState} : PureStep pp s1 s2 → PureSteps pp s2 s3 → PureSteps pp s1 s3

theorem pureSteps_trans {pp : Nat → Option Nat} {a b c : PureNetState}
    (h1 : PureSteps pp a b) (h2 : PureSteps pp b c) : PureSteps pp a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact PureSteps.step hs (ih h2)

theorem firePairPure_comm (s : PureNetState) {a1 b1 a2 b2 : Nat} (d1 d2 : Counts)
    (h11 : a1 ≠ a2) (h12 : a1 ≠ b2) (h21 : b1 ≠ a2) (h22 : b1 ≠ b2) :
    firePairPure (firePairPure s a1 b1 d1) a2 b2 d2 =
    firePairPure (firePairPure s a2 b2 d2) a1 b1 d1 := by
  unfold firePairPure
  have hnodes : setFn (setFn (setFn (setFn s.nodes a1 .fired) b1 .fired) a2 .fired) b2 .fired =
                setFn (setFn (setFn (setFn s.nodes a2 .fired) b2 .fired) a1 .fired) b1 .fired := by
    funext k
    by_cases hk1 : k = a1
    · subst hk1; simp [setFn, h11, h12]
    · by_cases hk2 : k = b1
      · subst hk2; simp [setFn, h21, h22]
      · by_cases hk3 : k = a2
        · subst hk3; simp [setFn, hk1, hk2]
        · by_cases hk4 : k = b2
          · subst hk4; simp [setFn, hk1, hk2]
          · simp [setFn, hk1, hk2, hk3, hk4]
  have hcnt : Counts.add (Counts.add s.counts d1) d2 = Counts.add (Counts.add s.counts d2) d1 := by
    rw [Counts.add_assoc, Counts.add_comm d1 d2, ← Counts.add_assoc]
  rw [hnodes, hcnt]

/-- Strong one-step diamond for pure S8S10 reductions. -/
theorem pureStep_strong_diamond {pp : Nat → Option Nat} {s s1 s2 : PureNetState}
    (h1 : PureStep pp s s1) (h2 : PureStep pp s s2) :
    s1 = s2 ∨ ∃ s3, PureStep pp s1 s3 ∧ PureStep pp s2 s3 := by
  cases h1 with
  | fire a1 b1 d1 hne1 hppA1 hppB1 ha1 hb1 =>
    cases h2 with
    | fire a2 b2 d2 hne2 hppA2 hppB2 ha2 hb2 =>
      by_cases h11 : a1 = a2
      · subst h11
        rw [hppA1] at hppA2; injection hppA2 with hbEq; subst hbEq
        rw [ha1] at ha2; injection ha2 with hdEq; subst hdEq
        exact Or.inl rfl
      · by_cases h12 : a1 = b2
        · subst h12
          rw [hppA1] at hppB2; injection hppB2 with haEq; subst haEq
          rw [ha1] at hb2; injection hb2 with hdEq; subst hdEq
          left
          unfold firePairPure
          have hn : setFn (setFn s.nodes a1 .fired) b1 .fired =
                    setFn (setFn s.nodes b1 .fired) a1 .fired := by
            funext k
            by_cases hka : k = a1
            · subst hka; simp [setFn, hne1]
            · by_cases hkb : k = b1
              · subst hkb; simp [setFn, hka]
              · simp [setFn, hka, hkb]
          rw [hn]
        · have h21 : b1 ≠ a2 := fun heq => by
            subst heq; rw [hppB1] at hppA2; injection hppA2 with he; exact h12 he
          have h22 : b1 ≠ b2 := fun heq => by
            subst heq; rw [hppB1] at hppB2; injection hppB2 with he; exact h11 he
          right
          refine ⟨firePairPure (firePairPure s a1 b1 d1) a2 b2 d2, ?_, ?_⟩
          · exact PureStep.fire _ a2 b2 d2 hne2 hppA2 hppB2
              (by simp [firePairPure, setFn, Ne.symm h11, Ne.symm h21, ha2])
              (by simp [firePairPure, setFn, Ne.symm h12, Ne.symm h22, hb2])
          · rw [firePairPure_comm s d1 d2 h11 h12 h21 h22]
            exact PureStep.fire _ a1 b1 d1 hne1 hppA1 hppB1
              (by simp [firePairPure, setFn, h11, h12, ha1])
              (by simp [firePairPure, setFn, h21, h22, hb1])

/-- Strip lemma for strong diamond → full Church-Rosser confluence. -/
theorem pureStep_strip {pp : Nat → Option Nat} {s s1 s2 : PureNetState}
    (h1 : PureStep pp s s1) (h2 : PureSteps pp s s2) :
    ∃ t, PureSteps pp s1 t ∧ (s2 = t ∨ PureStep pp s2 t) := by
  induction h2 generalizing s1 with
  | refl _ => exact ⟨s1, PureSteps.refl s1, Or.inr h1⟩
  | @step a b c hab hbc ih =>
    cases pureStep_strong_diamond h1 hab with
    | inl heq =>
      subst heq
      exact ⟨c, hbc, Or.inl rfl⟩
    | inr hex =>
      rcases hex with ⟨m, h1m, hbm⟩
      obtain ⟨t, hmt, hct⟩ := ih hbm
      exact ⟨t, PureSteps.step h1m hmt, hct⟩

/-- Full Church-Rosser confluence of pure S8S10 reductions. -/
theorem pure_confluent {pp : Nat → Option Nat} {s s1 s2 : PureNetState}
    (h1 : PureSteps pp s s1) (h2 : PureSteps pp s s2) :
    ∃ t, PureSteps pp s1 t ∧ PureSteps pp s2 t := by
  induction h1 generalizing s2 with
  | refl _ => exact ⟨s2, h2, PureSteps.refl s2⟩
  | @step a b c hab hbc ih =>
    obtain ⟨m, hbm, hs2m⟩ := pureStep_strip hab h2
    obtain ⟨t, hct, hmt⟩ := ih hbm
    have hs2t : PureSteps pp s2 t := by
      cases hs2m with
      | inl heq => subst heq; exact hmt
      | inr hstep => exact PureSteps.step hstep hmt
    exact ⟨t, hct, hs2t⟩

/-- Full coupled hardware state: Layer-0 pure interaction net + Flat-Slab `EpochMemoArena`. -/
structure EpochHWState where
  pureNet : PureNetState
  memo    : EpochMemoArenaState

def EpochHWStateWF (hashKey : PureRope → Nat) (hw : EpochHWState) : Prop :=
  EpochMemoArenaWF hashKey hw.memo

/-- Observational equivalence on coupled hardware states: identical Layer-0 pure net state
    and identical `(u, dupAnn, dupComm)` reduction counters (regardless of physical `CTL_MEMO`
    capacity, epoch, tombstone layout, or slab indices!). -/
def epochHWEquiv (h1 h2 : EpochHWState) : Prop :=
  h1.pureNet = h2.pureNet

/-- Coupled hardware transition system interleaving pure Layer-0 S8S10 reductions,
    `CTL_MEMO` tombstone evictions, quiescent-epoch doubling compaction/resizing, and `CTL_ERA`. -/
inductive EpochHWStep (hashKey : PureRope → Nat) (pp : Nat → Option Nat) :
    EpochHWState → EpochHWState → Prop where
  | l0Step (hw : EpochHWState) (p' : PureNetState)
      (hp : PureStep pp hw.pureNet p') :
      EpochHWStep hashKey pp hw { hw with pureNet := p' }
  | evictTombstone (hw : EpochHWState) (b : Nat) (k : PureRope)
      (pre : List SlabPtr) (p : SlabPtr) (post : List SlabPtr)
      (hbLt : b < hw.memo.table.cap)
      (hbEq : hw.memo.table.buckets b = .occupied k p)
      (hroots : hw.memo.arena.extRoots = pre ++ p :: post)
      (hotherPinned : ∀ b', b' < hw.memo.table.cap → b' ≠ b →
        ∀ k' p', hw.memo.table.buckets b' = .occupied k' p' → p' ∈ pre ++ post) :
      EpochHWStep hashKey pp hw { hw with memo := evictToTombstone hw.memo b pre p post }
  | epochResize (hw : EpochHWState) :
      EpochHWStep hashKey pp hw { hw with memo := epochCompactResize hashKey hw.memo }
  | eraPop (hw : EpochHWState) (p : SlabPtr) (rest : List SlabPtr)
      (hera : hw.memo.arena.eraQueue = p :: rest) :
      EpochHWStep hashKey pp hw { hw with memo := { hw.memo with arena := slabEraPop hw.memo.arena } }

inductive EpochHWSteps (hashKey : PureRope → Nat) (pp : Nat → Option Nat) :
    EpochHWState → EpochHWState → Prop where
  | refl (hw : EpochHWState) : EpochHWSteps hashKey pp hw hw
  | step {h1 h2 h3 : EpochHWState} :
      EpochHWStep hashKey pp h1 h2 → EpochHWSteps hashKey pp h2 h3 → EpochHWSteps hashKey pp h1 h3

theorem epochHWSteps_trans {hashKey : PureRope → Nat} {pp : Nat → Option Nat}
    {h1 h2 h3 : EpochHWState}
    (ha : EpochHWSteps hashKey pp h1 h2) (hb : EpochHWSteps hashKey pp h2 h3) :
    EpochHWSteps hashKey pp h1 h3 := by
  induction ha with
  | refl _ => exact hb
  | step hs _ ih => exact EpochHWSteps.step hs (ih hb)

theorem epochHWStep_preserves_wf {hashKey : PureRope → Nat} {pp : Nat → Option Nat}
    {h1 h2 : EpochHWState}
    (hwf : EpochHWStateWF hashKey h1) (hstep : EpochHWStep hashKey pp h1 h2) :
    EpochHWStateWF hashKey h2 := by
  cases hstep with
  | l0Step _ _ => exact hwf
  | evictTombstone b k pre p post hbLt hbEq hroots hother =>
    exact evictToTombstone_preserves_wf hwf hbLt hbEq hroots hother
  | epochResize =>
    exact epochCompactResize_preserves_wf hwf
  | eraPop p rest hera =>
    refine ⟨slabEraPop_preserves_inv hwf.slabInv hera, hwf.tableInv, fun b hbLt k' p' hbEq => ?_⟩
    have ⟨_, hden, hmem⟩ := hwf.bucketsValid b hbLt k' p' hbEq
    have ⟨hvp', hden', hmem'⟩ := slabEraPop_preserves_pinned_root hwf.slabInv hera hmem
    exact ⟨hvp', hden'.trans hden, hmem'⟩

theorem epochHWSteps_preserves_wf {hashKey : PureRope → Nat} {pp : Nat → Option Nat}
    {h1 h2 : EpochHWState}
    (hwf : EpochHWStateWF hashKey h1) (hsteps : EpochHWSteps hashKey pp h1 h2) :
    EpochHWStateWF hashKey h2 := by
  induction hsteps with
  | refl _ => exact hwf
  | step hs _ ih => exact ih (epochHWStep_preserves_wf hwf hs)

/-- Every coupled hardware step projects cleanly to zero or one pure S8S10 step
    (tombstone eviction, quiescent-epoch compaction/resize, and `CTL_ERA` are 100% observationally silent!). -/
theorem epochHWSteps_project_pure {hashKey : PureRope → Nat} {pp : Nat → Option Nat}
    {h1 h2 : EpochHWState} (hsteps : EpochHWSteps hashKey pp h1 h2) :
    PureSteps pp h1.pureNet h2.pureNet := by
  induction hsteps with
  | refl _ => exact PureSteps.refl _
  | step hs _ ih =>
    cases hs with
    | l0Step _ hp => exact PureSteps.step hp ih
    | evictTombstone _ _ _ _ _ _ _ _ _ => exact ih
    | epochResize => exact ih
    | eraPop _ _ _ => exact ih

/-- Lift any pure S8S10 reduction trace onto any coupled hardware state (holding `memo` fixed). -/
theorem pureSteps_lift_epochHW {hashKey : PureRope → Nat} {pp : Nat → Option Nat}
    (hw : EpochHWState) {pTarget : PureNetState}
    (hp : PureSteps pp hw.pureNet pTarget) :
    EpochHWSteps hashKey pp hw { hw with pureNet := pTarget } := by
  generalize hsrc : hw.pureNet = p0 at hp
  induction hp generalizing hw with
  | refl _ =>
    cases hw; simp only at hsrc; subst hsrc; exact EpochHWSteps.refl _
  | @step a b c hab _ ih =>
    have hstep : EpochHWStep hashKey pp hw { hw with pureNet := b } :=
      EpochHWStep.l0Step hw b (hsrc ▸ hab)
    exact EpochHWSteps.step hstep (ih { hw with pureNet := b } rfl)

/-- **Crown Theorem (Part 3) — `theorem_epoch_compaction_preserves_lookup_and_confluence`**:
    Under ANY hash function `hashKey` and ANY well-formed coupled hardware state `hw`:
    1. **Exact Lookup & Semantic Denotation Preservation**: quiescent-epoch doubling compaction/resize
       (`hw' := { hw with memo := epochCompactResize hashKey hw.memo }`) preserves `memoLookup`
       for **EVERY** key `k : PureRope`, and every live entry preserves `isValidPtr`, exact
       `denotePtr = k`, and exact Thompson-$F$ `pureBasePt`!
    2. **Deduplication Soundness, Zero Tombstones & Halved Load Factor**: `MemoTableInv` (`uniqueKeys`
       + `probeChainIntact`) holds on `hw'`, `tombstoneCount = 0`, `newCap = 2 * oldCap`,
       `liveEntryCount` is unchanged, and `2 * liveEntryCount ≤ newCap` (`≤ 50%` load)!
    3. **Exact `SlabInv` RC & Zero-Leak Conservation**: `SlabInv hw'.memo.arena` holds with
       bit-for-bit identical per-slot RC counts `(hw'.memo.arena.slots i).rc = (hw.memo.arena.slots i).rc`
       and exact conservation `liveCount + freeList.length = capacity`!
    4. **Unconditional Observational Confluence with Pure S8S10**: for ANY two diverging multi-step
       hardware runs `hw →* hw1` and `hw →* hw2` arbitrarily interleaving S8S10 reductions, tombstone
       evictions, quiescent-epoch doubling compactions/resizes, and `CTL_ERA` steps, there exist
       convergent states `t1, t2` reachable from `hw1, hw2` satisfying:
       - `epochHWEquiv t1 t2` (exact identical pure net state!),
       - `t1.pureNet.counts = t2.pureNet.counts` (exact `(u, dupAnn, dupComm)` invariance!),
       - `EpochHWStateWF hashKey t1 ∧ EpochHWStateWF hashKey t2` (full `SlabInv` + `MemoTableInv`!),
       - exact slab conservation on both `t1` and `t2`! -/
theorem theorem_epoch_compaction_preserves_lookup_and_confluence
    {hashKey : PureRope → Nat} {pp : Nat → Option Nat}
    {hw : EpochHWState} (hwf : EpochHWStateWF hashKey hw) :
    let hw' : EpochHWState := { hw with memo := epochCompactResize hashKey hw.memo }
    -- (1) Valid coupled step & full WF preservation
    EpochHWStep hashKey pp hw hw' ∧
    EpochHWStateWF hashKey hw' ∧
    -- (2) Exact lookup & semantic denotation preservation for EVERY key
    (∀ k, memoLookup hashKey hw'.memo.table k = memoLookup hashKey hw.memo.table k) ∧
    (∀ k p, memoLookup hashKey hw'.memo.table k = some p →
      isValidPtr hw'.memo.arena p ∧
      denotePtr hw'.memo.arena p = k ∧
      pureBasePt (denotePtr hw'.memo.arena p) = pureBasePt k) ∧
    -- (3) Zero tombstones, doubling capacity, exact live count, ≤ 50% load factor, deduplication soundness
    tombstoneCount hw'.memo.table = 0 ∧
    hw'.memo.table.cap = 2 * hw.memo.table.cap ∧
    liveEntryCount hw'.memo.table = liveEntryCount hw.memo.table ∧
    2 * liveEntryCount hw'.memo.table ≤ hw'.memo.table.cap ∧
    -- (4) Exact `SlabInv` RC preservation & zero-leak slab conservation
    SlabInv hw'.memo.arena ∧
    (∀ i, (hw'.memo.arena.slots i).rc = (hw.memo.arena.slots i).rc) ∧
    liveCount hw'.memo.arena + hw'.memo.arena.freeList.length = hw'.memo.arena.capacity ∧
    -- (5) Full observational confluence across arbitrary S8S10 + tombstone + epoch-resize + `CTL_ERA` traces
    (∀ hw1 hw2,
      EpochHWSteps hashKey pp hw hw1 →
      EpochHWSteps hashKey pp hw hw2 →
      ∃ t1 t2,
        EpochHWSteps hashKey pp hw1 t1 ∧
        EpochHWSteps hashKey pp hw2 t2 ∧
        epochHWEquiv t1 t2 ∧
        t1.pureNet.counts = t2.pureNet.counts ∧
        EpochHWStateWF hashKey t1 ∧
        EpochHWStateWF hashKey t2 ∧
        liveCount t1.memo.arena + t1.memo.arena.freeList.length = t1.memo.arena.capacity ∧
        liveCount t2.memo.arena + t2.memo.arena.freeList.length = t2.memo.arena.capacity) := by
  dsimp only
  have hwf' : EpochHWStateWF hashKey { hw with memo := epochCompactResize hashKey hw.memo } :=
    epochCompactResize_preserves_wf hwf
  have ⟨hcap, _, hinv', htomb0, hliveEq, hload, _, hlookup⟩ := resizeTable_sound hwf.tableInv
  refine ⟨EpochHWStep.epochResize hw, hwf', hlookup, ?_, htomb0, hcap, hliveEq, hload,
          hwf'.slabInv, fun _ => rfl, slabInv_conservation hwf'.slabInv, ?_⟩
  · intro k p hlk
    obtain ⟨b, hbLt, hbEq⟩ := (memoLookup_iff_occupied hinv' k p).mp hlk
    have ⟨hvp, hden, _⟩ := hwf'.bucketsValid b hbLt k p hbEq
    exact ⟨hvp, hden, congrArg pureBasePt hden⟩
  · intro hw1 hw2 hrun1 hrun2
    have hwf1 := epochHWSteps_preserves_wf hwf hrun1
    have hwf2 := epochHWSteps_preserves_wf hwf hrun2
    have hp1 := epochHWSteps_project_pure hrun1
    have hp2 := epochHWSteps_project_pure hrun2
    obtain ⟨pJoin, hjp1, hjp2⟩ := pure_confluent hp1 hp2
    let t1 : EpochHWState := { hw1 with pureNet := pJoin }
    let t2 : EpochHWState := { hw2 with pureNet := pJoin }
    have h1t1 : EpochHWSteps hashKey pp hw1 t1 := pureSteps_lift_epochHW hw1 hjp1
    have h2t2 : EpochHWSteps hashKey pp hw2 t2 := pureSteps_lift_epochHW hw2 hjp2
    have hwft1 := epochHWSteps_preserves_wf hwf1 h1t1
    have hwft2 := epochHWSteps_preserves_wf hwf2 h2t2
    exact ⟨t1, t2, h1t1, h2t2, rfl, rfl, hwft1, hwft2,
           slabInv_conservation hwft1.slabInv, slabInv_conservation hwft2.slabInv⟩

end S8S10.WeakMemGPUSlabCTLIO
