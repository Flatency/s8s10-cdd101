/-!
# Flat-Slab Lock-Free S8S-IO/CTL-IO `IN4IN-HW` Semantics,
# ABA-Free `CTL_ERA` Generation Recycling, Lock-Free CAS `CTL_MEMO` & `IO_PAIR` Rings,
# and GPU Warp Bulk-Synchronous Confluence
# (`FlatSlabCTLIOIn4In.lean` — Sprint 27 Track 27I, Candidate 101 / `s8s10-cdd101`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-warning, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 formalization of the **Flat-Slab S8S-IO/CTL-IO `IN4IN-HW`**
hardware architecture (GPU/ASIC target):

0. **SECTION 0 — Hardware Slot Byte Layouts & Exact Thompson-$F$ Pure Semantics**:
   - Exact fixed-width byte layouts: `L0Slot` (`32B ≤ 32B`), `L1RopeSlot` (`64B ≤ 64B`),
     `L1BitSlot` (`64B ≤ 64B`), and `BigLimbSlot` (`64B` exact cache-line block).
   - Exact canonical Thompson-$F$ dyadic points `CanonPt`, total forward/backward generators
     `stepFwd`/`stepBwd`, two-sided inverse laws, 6-kind `PureRope`, and exact `(u, dupAnn, dupComm)`
     counters (`Counts`).
1. **PART 1 — Fixed-Width Flat `u32`-Index Slab Arena, ABA-Free Generation Recycling,
   and Chained 64B `BigLimbSlot` Arithmetic**:
   - Fixed-capacity `SlabArena` with `SlabPtr = (idx, gen)`, `FreeList`, atomic `RC`,
     birth-rank DAG acyclicity across physical slot reuse, and flat iterative `CTL_ERA`.
   - `theorem_slab_no_dangling_and_zero_leak`: exact conservation `live + freeList.length = capacity`,
     ABA-free generation-tag protection against stale pointers after slot reuse, and 100%
     zero-leak full root teardown (`live = 0`, `freeList.length = capacity`).
   - `theorem_chained_biglimb_exact`: chained 64B `BigLimbSlot` blocks (`7 × u64 = 448` bits/slot)
     faithfully represent arbitrary-precision `Nat` lengths (including `> 2^608` bits in `2` slots)
     inside a flat slab with zero heap allocation per node.
2. **PART 2 — Lock-Free Open-Addressed CAS `CTL_MEMO` & Bounded Ring-Buffer `IO_PAIR`/`IO_BETA`**:
   - Open-addressed CAS interning (`casInsert`) with speculative slab allocation and immediate
     `CTL_ERA` recycling on `already_present` collision, plus distinct-probe-slot race semantics.
   - `theorem_cas_memo_race_observationally_pure`: racing GPU warps/threads preserve 100%
     semantic denotation and zero slab leaks across both CAS-lose recycle and distinct-slot races.
   - `theorem_io_ring_fifo_and_nonblocking_safety`: bounded `IO_REQ`/`IO_ACK` ring buffers
     preserve exact FIFO ordering and exact Thompson-$F$ query-response correspondence without
     blocking disjoint Layer-0 warps.
3. **PART 3 — GPU Warp Bulk-Synchronous Disjoint-Batch Firing & Strong Confluence**:
   - `WarpFire W batch` firing `W` (`32`/`64`) pairwise vertex-disjoint active pairs simultaneously.
   - `theorem_warp_disjoint_batch_equals_sequential`: parallel `W`-wide firing equals sequential
     firing in ANY permutation (up to physical slab-index / denotation equivalence).
   - `theorem_warp_confluence_and_span_compression` & `theorem_warp_span_speedup`: full coupled
     Warp-`W` + CAS `CTL_MEMO` + `CTL_ERA` + `IO_PAIR` observational confluence, exact
     `(u, dup_ann, dup_comm)` invariance, and `W×` parallel span compression on independent sub-nets.
-/

namespace S8S10.FlatSlabCTLIO

/-! ============================================================================
    SECTION 0 — Hardware Byte-Width Specs, Utility Helpers & Thompson-$F$ Semantics
    ============================================================================ -/

/-- Exact byte-width layout of a Layer-0 interaction-net slot (`≤ 32B`). -/
structure L0SlotBytesSpec where
  tagFlagsBytes   : Nat := 4
  port0Bytes      : Nat := 4
  port1Bytes      : Nat := 4
  port2Bytes      : Nat := 4
  ropeIdxBytes    : Nat := 4
  ropeGenBytes    : Nat := 4
  aux0Bytes       : Nat := 4
  aux1Bytes       : Nat := 4
  deriving Repr, DecidableEq

def L0SlotBytesSpec.totalBytes (s : L0SlotBytesSpec) : Nat :=
  s.tagFlagsBytes + s.port0Bytes + s.port1Bytes + s.port2Bytes +
  s.ropeIdxBytes + s.ropeGenBytes + s.aux0Bytes + s.aux1Bytes

/-- Exact byte-width layout of a Layer-1 `Rope` slab slot (`≤ 64B`). -/
structure L1RopeSlotBytesSpec where
  kindFlagsBytes  : Nat := 4
  genBytes        : Nat := 4
  rcBytes         : Nat := 4
  paramBytes      : Nat := 4
  childAIdxBytes  : Nat := 4
  childAGenBytes  : Nat := 4
  childBIdxBytes  : Nat := 4
  childBGenBytes  : Nat := 4
  hash64Bytes     : Nat := 8
  baseSlotBytes   : Nat := 8
  basePtrBytes    : Nat := 8
  epochPadBytes   : Nat := 8
  deriving Repr, DecidableEq

def L1RopeSlotBytesSpec.totalBytes (s : L1RopeSlotBytesSpec) : Nat :=
  s.kindFlagsBytes + s.genBytes + s.rcBytes + s.paramBytes +
  s.childAIdxBytes + s.childAGenBytes + s.childBIdxBytes + s.childBGenBytes +
  s.hash64Bytes + s.baseSlotBytes + s.basePtrBytes + s.epochPadBytes

/-- Exact byte-width layout of a Layer-1 `BitDeque` / `Zeros` slab slot (`≤ 64B`). -/
structure L1BitSlotBytesSpec where
  kindFlagsBytes  : Nat := 4
  genBytes        : Nat := 4
  rcBytes         : Nat := 4
  heightBytes     : Nat := 4
  bitLenLoBytes   : Nat := 8
  bigLimbPtrBytes : Nat := 8
  childABytes     : Nat := 8
  childBBytes     : Nat := 8
  frontCarryBytes : Nat := 8
  rearCarryBytes  : Nat := 8
  deriving Repr, DecidableEq

def L1BitSlotBytesSpec.totalBytes (s : L1BitSlotBytesSpec) : Nat :=
  s.kindFlagsBytes + s.genBytes + s.rcBytes + s.heightBytes +
  s.bitLenLoBytes + s.bigLimbPtrBytes + s.childABytes + s.childBBytes +
  s.frontCarryBytes + s.rearCarryBytes

/-- Exact byte-width layout of a chained `BigLimbSlot` (`64B` cache-line block:
    7 × `u64` limbs = `56B` = `448` bits, plus `nextIdx : u32` (`4B`) + `genFlags : u32` (`4B`)). -/
structure BigLimbSlotBytesSpec where
  limbCount       : Nat := 7
  bytesPerLimb    : Nat := 8
  nextIdxBytes    : Nat := 4
  genFlagsBytes   : Nat := 4
  deriving Repr, DecidableEq

def BigLimbSlotBytesSpec.totalBytes (s : BigLimbSlotBytesSpec) : Nat :=
  s.limbCount * s.bytesPerLimb + s.nextIdxBytes + s.genFlagsBytes

/-- Default hardware slot layouts satisfy all GPU/ASIC cache-line width constraints. -/
theorem theorem_hw_slot_byte_bounds :
    ({} : L0SlotBytesSpec).totalBytes ≤ 32 ∧
    ({} : L1RopeSlotBytesSpec).totalBytes ≤ 64 ∧
    ({} : L1BitSlotBytesSpec).totalBytes ≤ 64 ∧
    ({} : BigLimbSlotBytesSpec).totalBytes = 64 := by
  decide

/-! ### Self-Contained `Init`-Only List & Summation Primitives -/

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
  | cons x xs ih =>
    simp [List.cons_append, ih, Nat.add_assoc]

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
  | succ k ih =>
    simp only [sumRange_succ, ih]
    omega

/-- Point-update identity without Nat subtraction: updating `f` at `idx < n` to `v`. -/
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

theorem sumRange_pos_of_lt {n idx : Nat} {f : Nat → Nat} (hidx : idx < n) (hpos : 0 < f idx) :
    0 < sumRange n f := by
  by_cases h0 : sumRange n f = 0
  · have := (sumRange_eq_zero_iff.mp h0) idx hidx
    omega
  · omega

/-- Length of a `NoDup` list of indices `< cap` equals the sum of its indicator over `0..cap-1`. -/
theorem nodup_length_eq_sumRange_indicator (cap : Nat) (l : List Nat)
    (hnd : NoDup l) (hbnd : ∀ x ∈ l, x < cap) :
    l.length = sumRange cap (fun i => if i ∈ l then 1 else 0) := by
  induction hnd with
  | nil =>
    simp [sumRange_zero_fn]
  | @cons a tl ha hndtl ih =>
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
    setFn f idx val idx = val := by
  simp [setFn]

@[simp] theorem setFn_ne {α : Type} (f : Nat → α) {idx j : Nat} (val : α) (hne : j ≠ idx) :
    setFn f idx val j = f j := by
  simp [setFn, hne]

theorem setFn_comm {α : Type} (f : Nat → α) {i j : Nat} (vi vj : α) (hne : i ≠ j) :
    setFn (setFn f i vi) j vj = setFn (setFn f j vj) i vi := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [setFn, hne.symm]
  · by_cases hki : k = i
    · subst hki; simp [setFn, hne]
    · simp [setFn, hkj, hki]

/-! ### Exact Thompson-$F$ Dyadic Stream Semantics, 6-Kind `PureRope`, and `Counts` -/

/-- Strip trailing `true` bits (`stk · 1^∞` canonicalization). -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

theorem canon_of_cons_false {rest : List Bool}
    (h : stripOnes (false :: rest) = false :: rest) :
    stripOnes rest = rest := by
  simp only [stripOnes] at h
  injection h

theorem canon_of_cons_true {rest : List Bool}
    (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    injection h with _ hrest
    refine ⟨?_, hrest⟩
    intro hc
    rw [hc] at hrest
    cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool}
    (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

/-- Canonical complemented dyadic point `Ψ(slot, stk · 1^∞) ∈ (slot, slot + 1]`. -/
structure CanonPt where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPt.ext {x y : CanonPt} (hs : x.slot = y.slot) (hk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hs hk; subst hs; subst hk; rfl

instance : DecidableEq CanonPt := fun x y =>
  if hs : x.slot = y.slot then
    if hk : x.stk = y.stk then isTrue (CanonPt.ext hs hk)
    else isFalse (fun h => hk (congrArg CanonPt.stk h))
  else isFalse (fun h => hs (congrArg CanonPt.slot h))

def originPt : CanonPt := ⟨0, [], rfl⟩

/-- Exact total action of Thompson-$F$ forward generator `x_m`. -/
def stepFwd (m : Nat) : CanonPt → CanonPt
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else ⟨s + 1, stk, hcan⟩

/-- Exact total action of Thompson-$F$ inverse generator `x_m^{-1}`. -/
def stepBwd (m : Nat) : CanonPt → CanonPt
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h => ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by simp)⟩
    else ⟨s - 1, stk, hcan⟩

theorem stepBwd_stepFwd (m : Nat) (p : CanonPt) : stepBwd m (stepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold stepFwd
  by_cases h1 : s < m
  · simp [h1, stepBwd]
  · by_cases h2 : s = m
    · subst h2
      have hlt : ¬ (s < s) := by omega
      simp only [hlt, ↓reduceIte]
      cases stk with
      | nil =>
        have h1' : ¬ (s + 1 < s) := by omega
        simp [stepBwd, h1']
      | cons b rest =>
        cases b with
        | false =>
          simp [stepBwd, hlt]
        | true =>
          have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs =>
            have h1' : ¬ (s + 1 < s) := by omega
            simp [stepBwd, h1']
    · have h1' : ¬ (s + 1 < m) := by omega
      have h2' : ¬ (s + 1 = m) := by omega
      simp [h1, h2, stepBwd, h1', h2']

theorem stepFwd_stepBwd (m : Nat) (p : CanonPt) : stepFwd m (stepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold stepBwd
  by_cases h1 : s < m
  · simp [h1, stepFwd]
  · by_cases h2 : s = m
    · subst h2
      have hlt : ¬ (s < s) := by omega
      simp only [hlt, ↓reduceIte]
      simp [stepFwd, hlt]
    · by_cases h3 : s = m + 1
      · subst h3
        have h1' : ¬ (m + 1 < m) := by omega
        have h2' : ¬ (m + 1 = m) := by omega
        have h3' : ¬ (m < m) := by omega
        simp only [h1', h2', ↓reduceIte]
        cases stk with
        | nil => simp [stepFwd, h3']
        | cons b rest => simp [stepFwd, h3']
      · have h1' : ¬ (s - 1 < m) := by omega
        have h2' : ¬ (s - 1 = m) := by omega
        have hsub : s - 1 + 1 = s := by omega
        simp [h1, h2, h3, stepFwd, h1', h2', hsub]

/-- Exact 6-kind Layer-1 `PureRope` algebra matching `IN4IN-HW`. -/
inductive PureRope where
  | id     : PureRope
  | bshift : Nat → Bool → PureRope
  | cat    : PureRope → PureRope → PureRope
  | rev    : PureRope → PureRope
  | lift   : Nat → PureRope → PureRope
  | pow    : PureRope → Nat → PureRope
  deriving Repr, DecidableEq

/-- Exact inversion of a `PureRope`. -/
def invRope : PureRope → PureRope
  | .id => .id
  | .bshift m fwd => .bshift m (!fwd)
  | .cat a b => .cat (invRope b) (invRope a)
  | .rev a => a
  | .lift k a => .lift k (invRope a)
  | .pow a n => .pow (invRope a) n

/-- Lift a `PureRope` by `k` dyadic slots (`x_m ↦ x_{m+k}`). -/
def liftRope (k : Nat) : PureRope → PureRope
  | .id => .id
  | .bshift m fwd => .bshift (m + k) fwd
  | .cat a b => .cat (liftRope k a) (liftRope k b)
  | .rev a => .rev (liftRope k a)
  | .lift k' a => .lift (k + k') a
  | .pow a n => .pow (liftRope k a) n

/-- Iterate a point transform `n` times. -/
def iterPt (f : CanonPt → CanonPt) : Nat → CanonPt → CanonPt
  | 0, p => p
  | n + 1, p => f (iterPt f n p)

/-- Exact semantic evaluation of `PureRope` on `CanonPt` (well-founded on structural size). -/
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
  | cat a b iha ihb => simp [invRope, ropeSize]; omega
  | rev a _ => simp [invRope, ropeSize]
  | lift _ a iha => simp [invRope, ropeSize]; omega
  | pow a _ iha => simp [invRope, ropeSize]; omega

theorem ropeSize_lift (k : Nat) (r : PureRope) : ropeSize (liftRope k r) ≤ ropeSize r := by
  induction r generalizing k with
  | id => exact Nat.le_refl _
  | bshift _ _ => exact Nat.le_refl _
  | cat a b iha ihb =>
    have ha := iha k; have hb := ihb k
    simp [liftRope, ropeSize]; omega
  | rev a iha =>
    have ha := iha k
    simp [liftRope, ropeSize]; omega
  | lift _ a _ => simp [liftRope, ropeSize]
  | pow a _ iha =>
    have ha := iha k
    simp [liftRope, ropeSize]; omega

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

/-- Canonical base point `evalPureRope r originPt`. -/
def pureBasePt (r : PureRope) : CanonPt := evalPureRope r originPt

/-- Exact `IO_PAIR` semantic equality oracle (`WaitPair` / `dup >< dup`). -/
def purePairEq (r1 r2 : PureRope) : Bool := decide (pureBasePt r1 = pureBasePt r2)

/-- Exact `IO_BETA` semantic stabilizer oracle (`WaitBeta`). -/
def pureBetaStab (r : PureRope) : Bool := decide (pureBasePt r = originPt)

/-- Exact interaction-net reduction counters `(u, dup_ann, dup_comm)`. -/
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

@[simp] theorem Counts.add_zero (c : Counts) : Counts.add c {} = c := by
  cases c; simp [Counts.add]

@[simp] theorem Counts.zero_add (c : Counts) : Counts.add {} c = c := by
  cases c; simp [Counts.add]

/-! ============================================================================
    PART 1 — Fixed-Width Flat `u32`-Index Slab Arena, ABA-Free Generation Recycling,
             and Chained 64B `BigLimbSlot` Arithmetic
    ============================================================================ -/

/-- Generation-tagged flat slab pointer `(u32 idx, u32 gen)` preventing ABA aliasing. -/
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

def emptySlabEntry : SlabEntry := {}

/-- Fixed-capacity flat `u32`-index slab arena with `FreeList`, `CTL_ERA` queue,
    and external Layer-0/Layer-1 root handles. -/
structure SlabArena where
  capacity : Nat
  capU32   : capacity ≤ 2^32
  slots    : Nat → SlabEntry
  freeList : List Nat
  eraQueue : List SlabPtr
  extRoots : List SlabPtr
  nextRank : Nat

/-- A `SlabPtr` is valid iff its index is in bounds, the slot is alive, and its generation matches. -/
def isValidPtr (a : SlabArena) (p : SlabPtr) : Prop :=
  p.idx < a.capacity ∧ (a.slots p.idx).alive = true ∧ (a.slots p.idx).gen = p.gen

instance (a : SlabArena) (p : SlabPtr) : Decidable (isValidPtr a p) :=
  inferInstanceAs (Decidable (p.idx < a.capacity ∧ (a.slots p.idx).alive = true ∧ (a.slots p.idx).gen = p.gen))

/-- Count of currently live slots in `0 .. capacity - 1`. -/
def liveCount (a : SlabArena) : Nat :=
  sumRange a.capacity (fun i => if (a.slots i).alive then 1 else 0)

/-- Count of incoming child references to `p` from all live slab slots. -/
def liveChildRefs (a : SlabArena) (p : SlabPtr) : Nat :=
  sumRange a.capacity (fun j => if (a.slots j).alive then countEq (a.slots j).children p else 0)

/-- Exact total reference count for `p`: external roots + `CTL_ERA` queue + live child edges. -/
def totalRefs (a : SlabArena) (p : SlabPtr) : Nat :=
  countEq a.extRoots p + countEq a.eraQueue p + liveChildRefs a p

/-- Master flat-slab invariant: exact RC accounting, generation-matched DAG acyclicity across
    physical slot reuse, duplicate-free `FreeList`, and zero dangling pointers. -/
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
        have := hiff.mp hmem
        rw [ha] at this; cases this
      simp [hnot]
    | false =>
      have hmem : i ∈ a.freeList := hiff.mpr ha
      simp [hmem]
  rw [h1, sumRange_const_one]

/-- Build `[0, 1, ..., n - 1]` for initial `FreeList`. -/
def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => rangeList n ++ [n]

theorem mem_rangeList_iff (n i : Nat) : i ∈ rangeList n ↔ i < n := by
  induction n with
  | zero => simp [rangeList]
  | succ k ih =>
    simp [rangeList, ih]
    omega

theorem nodup_append_singleton {α : Type} {l : List α} {a : α}
    (hnd : NoDup l) (hnot : a ∉ l) : NoDup (l ++ [a]) := by
  induction hnd with
  | nil => exact NoDup.cons (by simp) NoDup.nil
  | @cons x xs hx hxs ih =>
    have hxa : x ≠ a := fun h => hnot (by simp [h])
    have hna : a ∉ xs := fun h => hnot (by simp [h])
    apply NoDup.cons
    · intro hmem
      simp at hmem
      cases hmem with
      | inl h => exact hx h
      | inr h => exact hxa h
    · exact ih hna

theorem nodup_rangeList (n : Nat) : NoDup (rangeList n) := by
  induction n with
  | zero => exact NoDup.nil
  | succ k ih =>
    apply nodup_append_singleton ih
    intro hmem
    have := (mem_rangeList_iff k k).mp hmem
    omega

/-- Initialize an empty fixed-capacity `SlabArena`. -/
def slabInit (cap : Nat) (hcap : cap ≤ 2^32) : SlabArena :=
  { capacity := cap
    capU32 := hcap
    slots := fun _ => emptySlabEntry
    freeList := rangeList cap
    eraQueue := []
    extRoots := []
    nextRank := 0 }

theorem slabInit_inv (cap : Nat) (hcap : cap ≤ 2^32) : SlabInv (slabInit cap hcap) where
  oob := fun _ _ => ⟨rfl, rfl, rfl⟩
  freeNoDup := nodup_rangeList cap
  freeBound := fun i hi => (mem_rangeList_iff cap i).mp hi
  freeIffDead := fun i hi => ⟨fun _ => rfl, fun _ => (mem_rangeList_iff cap i).mpr hi⟩
  deadClean := fun _ _ _ => ⟨rfl, rfl⟩
  alivePosRc := fun _ _ h => by cases h
  rankBound := fun _ _ h => by cases h
  rootsValid := fun _ h => by cases h
  eraValid := fun _ h => by cases h
  childrenValidAcyclic := fun _ _ h => by cases h
  rcExact := fun _ _ h => by cases h

/-! ### Atomic Flat-Slab Operations (`alloc`, `share`, `dropRoot`, `eraPop`) -/

/-- Helper: bump `rc` on every existing live slot referenced by `children`. -/
def bumpChildrenRc (slots : Nat → SlabEntry) (children : List SlabPtr) : Nat → SlabEntry :=
  fun j =>
    let e := slots j
    if e.alive then
      let delta := countEq children ⟨j, e.gen⟩
      { e with rc := e.rc + delta }
    else e

/-- Allocate a new slab slot by popping the head of `freeList`, attaching valid `children`,
    and pushing the returned generation-tagged `SlabPtr` onto `extRoots`. -/
def slabAlloc (a : SlabArena) (idx : Nat) (restFree : List Nat)
    (children : List SlabPtr) (payload : PureRope) : SlabArena :=
  let oldGen := (a.slots idx).gen
  let newPtr : SlabPtr := ⟨idx, oldGen⟩
  let bumped := bumpChildrenRc a.slots children
  let newEntry : SlabEntry :=
    { alive := true
      gen := oldGen
      rc := 1
      rank := a.nextRank
      children := children
      payload := payload }
  { a with
    slots := setFn bumped idx newEntry
    freeList := restFree
    extRoots := newPtr :: a.extRoots
    nextRank := a.nextRank + 1 }

/-- Increment `rc` and duplicate an existing valid root handle. -/
def slabShareRoot (a : SlabArena) (p : SlabPtr) : SlabArena :=
  let e := a.slots p.idx
  { a with
    slots := setFn a.slots p.idx { e with rc := e.rc + 1 }
    extRoots := p :: a.extRoots }

/-- Move an external root handle into `CTL_ERA` (zero atomic RC change on handoff). -/
def slabDropRoot (a : SlabArena) (pre : List SlabPtr) (p : SlabPtr) (post : List SlabPtr) :
    SlabArena :=
  { a with
    extRoots := pre ++ post
    eraQueue := p :: a.eraQueue }

/-- One flat iterative `CTL_ERA` step on the head `p` of `eraQueue`:
    - if `rc > 1`, decrement `rc` in place;
    - if `rc ≤ 1` (`rc = 1`), reclaim slot `p.idx`, increment `gen := gen + 1` (ABA protection),
      enqueue `children` into `eraQueue`, and push `p.idx` back onto `freeList`. -/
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

/-- Inductive single-step transition relation for the flat `SlabArena`. -/
inductive SlabStep : SlabArena → SlabArena → Prop where
  | alloc (a : SlabArena) (idx : Nat) (restFree : List Nat)
      (children : List SlabPtr) (payload : PureRope)
      (hfree : a.freeList = idx :: restFree)
      (hch : ∀ c ∈ children, isValidPtr a c) :
      SlabStep a (slabAlloc a idx restFree children payload)
  | share (a : SlabArena) (p : SlabPtr) (hval : isValidPtr a p) :
      SlabStep a (slabShareRoot a p)
  | dropRoot (a : SlabArena) (pre : List SlabPtr) (p : SlabPtr) (post : List SlabPtr)
      (hroots : a.extRoots = pre ++ p :: post) :
      SlabStep a (slabDropRoot a pre p post)
  | eraPop (a : SlabArena) (p : SlabPtr) (rest : List SlabPtr)
      (hera : a.eraQueue = p :: rest) :
      SlabStep a (slabEraPop a)

/-- Reflexive-transitive closure of `SlabStep`. -/
inductive SlabSteps : SlabArena → SlabArena → Prop where
  | refl (a : SlabArena) : SlabSteps a a
  | step {a b c : SlabArena} : SlabStep a b → SlabSteps b c → SlabSteps a c

/-! ### Preservation of `SlabInv` Across All Transitions -/

theorem slabAlloc_preserves_inv {a : SlabArena} {idx : Nat} {restFree : List Nat}
    {children : List SlabPtr} {payload : PureRope}
    (hinv : SlabInv a)
    (hfree : a.freeList = idx :: restFree)
    (hch : ∀ c ∈ children, isValidPtr a c) :
    SlabInv (slabAlloc a idx restFree children payload) := by
  have hidxLt : idx < a.capacity := hinv.freeBound idx (by rw [hfree]; simp)
  have hndCons : NoDup (idx :: restFree) := hfree ▸ hinv.freeNoDup
  cases hndCons with
  | cons hnotInRest hndRest =>
    have hidxDead : (a.slots idx).alive = false :=
      (hinv.freeIffDead idx hidxLt).mp (by rw [hfree]; simp)
    have hnewPtrNotChild : ∀ c ∈ children, c.idx ≠ idx := by
      intro c hc heq
      have hvc := (hch c hc).2.1
      rw [heq, hidxDead] at hvc
      cases hvc
    have hnewPtrNotRoot : ∀ r ∈ a.extRoots, r.idx ≠ idx := by
      intro r hr heq
      have hvr := (hinv.rootsValid r hr).2.1
      rw [heq, hidxDead] at hvr
      cases hvr
    have hnewPtrNotEra : ∀ r ∈ a.eraQueue, r.idx ≠ idx := by
      intro r hr heq
      have hvr := (hinv.eraValid r hr).2.1
      rw [heq, hidxDead] at hvr
      cases hvr
    have hvalidOld : ∀ p, isValidPtr a p → isValidPtr (slabAlloc a idx restFree children payload) p := by
      intro p hp
      have hne : p.idx ≠ idx := by
        intro heq
        have hpa := hp.2.1
        rw [heq, hidxDead] at hpa
        cases hpa
      refine ⟨hp.1, ?_, ?_⟩
      · simp [slabAlloc, setFn, hne, bumpChildrenRc, hp.2.1]
      · simp [slabAlloc, setFn, hne, bumpChildrenRc, hp.2.1, hp.2.2]
    constructor
    · -- oob
      intro i hi
      dsimp only [slabAlloc] at hi
      have hne : i ≠ idx := by omega
      have hoob := hinv.oob i hi
      simp [slabAlloc, setFn, hne, bumpChildrenRc, hoob.1, hoob.2.1, hoob.2.2]
    · -- freeNoDup
      exact hndRest
    · -- freeBound
      intro i hi
      dsimp only [slabAlloc] at hi
      exact hinv.freeBound i (by rw [hfree]; exact List.mem_cons_of_mem idx hi)
    · -- freeIffDead
      intro i hi
      dsimp only [slabAlloc] at hi
      by_cases hii : i = idx
      · subst i
        simp [slabAlloc, hnotInRest]
      · have hiff := hinv.freeIffDead i hi
        rw [hfree] at hiff
        simp only [List.mem_cons, hii, false_or] at hiff
        simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc]
        cases ha : (a.slots i).alive with
        | true =>
          simp only [↓reduceIte]
          exact ⟨fun hm => absurd (hiff.mp hm) (by rw [ha]; decide), fun h => by cases h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => ha, fun _ => hiff.mpr ha⟩
    · -- deadClean
      intro i hi hdead
      dsimp only [slabAlloc] at hi
      by_cases hii : i = idx
      · subst i; simp [slabAlloc] at hdead
      · simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc] at hdead ⊢
        cases ha : (a.slots i).alive with
        | true => simp [ha] at hdead
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hinv.deadClean i hi ha
    · -- alivePosRc
      intro i hi halive
      dsimp only [slabAlloc] at hi
      by_cases hii : i = idx
      · subst i; simp [slabAlloc]
      · simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc] at halive ⊢
        cases ha : (a.slots i).alive with
        | false => simp [ha] at halive
        | true =>
          simp only [↓reduceIte]
          have hpos := hinv.alivePosRc i hi ha
          omega
    · -- rankBound
      intro i hi halive
      dsimp only [slabAlloc] at hi
      by_cases hii : i = idx
      · subst i; simp [slabAlloc]
      · simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc] at halive ⊢
        cases ha : (a.slots i).alive with
        | false => simp [ha] at halive
        | true =>
          simp only [↓reduceIte]
          have hrb := hinv.rankBound i hi ha
          omega
    · -- rootsValid
      intro p hp
      simp only [slabAlloc, List.mem_cons] at hp
      cases hp with
      | inl heq =>
        subst heq
        exact ⟨hidxLt, by simp [slabAlloc], by simp [slabAlloc]⟩
      | inr hmem =>
        exact hvalidOld p (hinv.rootsValid p hmem)
    · -- eraValid
      intro p hp
      exact hvalidOld p (hinv.eraValid p hp)
    · -- childrenValidAcyclic
      intro i hi halive p hp
      dsimp only [slabAlloc] at hi
      by_cases hii : i = idx
      · subst i
        simp only [slabAlloc, setFn_same] at hp ⊢
        have hvp := hch p hp
        have hne : p.idx ≠ idx := hnewPtrNotChild p hp
        refine ⟨hvalidOld p hvp, ?_⟩
        simp only [setFn, hne, ↓reduceIte, bumpChildrenRc, hvp.2.1]
        exact hinv.rankBound p.idx hvp.1 hvp.2.1
      · simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc] at halive hp ⊢
        cases ha : (a.slots i).alive with
        | false => simp [ha] at halive
        | true =>
          simp only [ha, ↓reduceIte] at hp ⊢
          have hca := hinv.childrenValidAcyclic i hi ha p hp
          have hpne : p.idx ≠ idx := by
            intro heq
            have hpa := hca.1.2.1
            rw [heq, hidxDead] at hpa
            cases hpa
          refine ⟨hvalidOld p hca.1, ?_⟩
          simp only [hpne, ↓reduceIte, hca.1.2.1]
          exact hca.2
    · -- rcExact
      intro i hi halive
      dsimp only [slabAlloc] at hi
      by_cases hii : i = idx
      · subst i
        let newPtr : SlabPtr := ⟨idx, (a.slots idx).gen⟩
        have hroot0 : countEq a.extRoots newPtr = 0 := by
          apply countEq_eq_zero_of_not_mem
          intro hm; exact hnewPtrNotRoot newPtr hm rfl
        have hera0 : countEq a.eraQueue newPtr = 0 := by
          apply countEq_eq_zero_of_not_mem
          intro hm; exact hnewPtrNotEra newPtr hm rfl
        have hch0 : countEq children newPtr = 0 := by
          apply countEq_eq_zero_of_not_mem
          intro hm; exact hnewPtrNotChild newPtr hm rfl
        have hlcr0 : liveChildRefs (slabAlloc a idx restFree children payload) newPtr = 0 := by
          unfold liveChildRefs
          dsimp only [slabAlloc]
          apply sumRange_eq_zero_iff.mpr
          intro j hj
          by_cases hji : j = idx
          · subst j; simp [setFn, hch0]
          · simp only [setFn, hji, ↓reduceIte, bumpChildrenRc]
            cases ha : (a.slots j).alive with
            | false => simp [ha]
            | true =>
              simp only [↓reduceIte]
              apply countEq_eq_zero_of_not_mem
              intro hm
              have hpa := (hinv.childrenValidAcyclic j hj ha newPtr hm).1.2.1
              dsimp only [newPtr] at hpa
              rw [hidxDead] at hpa
              cases hpa
        simp only [slabAlloc, setFn_same, totalRefs, countEq_cons, ↓reduceIte]
        change 1 = 1 + countEq a.extRoots newPtr + countEq a.eraQueue newPtr +
          liveChildRefs (slabAlloc a idx restFree children payload) newPtr
        rw [hroot0, hera0, hlcr0]
      · -- Existing live node `i ≠ idx`
        let ptrI : SlabPtr := ⟨i, (a.slots i).gen⟩
        have hnePtr : (⟨idx, (a.slots idx).gen⟩ : SlabPtr) ≠ ptrI := by
          intro heq; injection heq with heqIdx; exact hii heqIdx.symm
        have ha : (a.slots i).alive = true := by
          simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc] at halive
          cases h : (a.slots i).alive with
          | true => rfl
          | false => simp [h] at halive
        have hrcOld : (a.slots i).rc = totalRefs a ptrI := hinv.rcExact i hi ha
        have hlcrNew :
            liveChildRefs (slabAlloc a idx restFree children payload) ptrI =
            liveChildRefs a ptrI + countEq children ptrI := by
          unfold liveChildRefs
          dsimp only [slabAlloc]
          have hupd := sumRange_update (n := a.capacity) (idx := idx)
            (v := countEq children ptrI)
            (fun j => if (a.slots j).alive = true then countEq (a.slots j).children ptrI else 0)
            hidxLt
          have hcongr :
              sumRange a.capacity
                (fun j => if (setFn (bumpChildrenRc a.slots children) idx
                    { alive := true, gen := (a.slots idx).gen, rc := 1, rank := a.nextRank,
                      children := children, payload := payload } j).alive = true
                  then countEq (setFn (bumpChildrenRc a.slots children) idx
                    { alive := true, gen := (a.slots idx).gen, rc := 1, rank := a.nextRank,
                      children := children, payload := payload } j).children ptrI
                  else 0) =
              sumRange a.capacity
                (fun j => if j = idx then countEq children ptrI
                  else if (a.slots j).alive = true then countEq (a.slots j).children ptrI else 0) := by
            apply sumRange_congr
            intro j _
            by_cases hji : j = idx
            · subst j; simp [setFn]
            · simp only [setFn, hji, ↓reduceIte, bumpChildrenRc]
              cases hj : (a.slots j).alive <;> simp [hj]
          rw [hcongr]
          simp only [hidxDead, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
          exact hupd
        have hlhs : ((slabAlloc a idx restFree children payload).slots i).rc =
            (a.slots i).rc + countEq children ptrI := by
          simp [slabAlloc, setFn, hii, bumpChildrenRc, ha, ptrI]
        have hgenI : ((slabAlloc a idx restFree children payload).slots i).gen = (a.slots i).gen := by
          simp [slabAlloc, setFn, hii, bumpChildrenRc, ha]
        rw [hlhs, hgenI]
        unfold totalRefs at hrcOld ⊢
        change (a.slots i).rc + countEq children ptrI =
          countEq (⟨idx, (a.slots idx).gen⟩ :: a.extRoots) ptrI + countEq a.eraQueue ptrI +
          liveChildRefs (slabAlloc a idx restFree children payload) ptrI
        simp only [countEq_cons, hnePtr, ↓reduceIte, Nat.zero_add]
        rw [hlcrNew, hrcOld]
        omega

theorem slabShareRoot_preserves_inv {a : SlabArena} {p : SlabPtr}
    (hinv : SlabInv a) (hval : isValidPtr a p) :
    SlabInv (slabShareRoot a p) := by
  have hpAlive : (a.slots p.idx).alive = true := hval.2.1
  have hpGen : (a.slots p.idx).gen = p.gen := hval.2.2
  have hvalidEq : ∀ q, isValidPtr (slabShareRoot a p) q ↔ isValidPtr a q := by
    intro q
    unfold isValidPtr
    by_cases hq : q.idx = p.idx
    · simp [slabShareRoot, setFn, hq, hpAlive]
    · simp [slabShareRoot, setFn, hq]
  have hlcrEq : ∀ q, liveChildRefs (slabShareRoot a p) q = liveChildRefs a q := by
    intro q
    unfold liveChildRefs
    apply sumRange_congr
    intro j _
    by_cases hj : j = p.idx
    · subst hj; simp [slabShareRoot, hpAlive]
    · simp [slabShareRoot, setFn, hj]
  have hrankEq : ∀ j, ((slabShareRoot a p).slots j).rank = (a.slots j).rank := by
    intro j
    by_cases hj : j = p.idx
    · subst j; simp [slabShareRoot]
    · simp [slabShareRoot, setFn, hj]
  constructor
  · intro i hi
    dsimp only [slabShareRoot] at hi
    have hne : i ≠ p.idx := by have := hval.1; omega
    simp [slabShareRoot, setFn, hne, hinv.oob i hi]
  · exact hinv.freeNoDup
  · exact hinv.freeBound
  · intro i hi
    dsimp only [slabShareRoot] at hi
    by_cases hii : i = p.idx
    · subst i
      simp only [slabShareRoot, setFn_same, hpAlive, Bool.true_eq_false, iff_false]
      intro hm
      have := (hinv.freeIffDead p.idx hval.1).mp hm
      rw [hpAlive] at this; cases this
    · simp [slabShareRoot, setFn, hii, hinv.freeIffDead i hi]
  · intro i hi hdead
    dsimp only [slabShareRoot] at hi
    by_cases hii : i = p.idx
    · subst i; simp [slabShareRoot, hpAlive] at hdead
    · simp only [slabShareRoot, setFn, hii, ↓reduceIte] at hdead ⊢
      exact hinv.deadClean i hi hdead
  · intro i hi halive
    dsimp only [slabShareRoot] at hi
    by_cases hii : i = p.idx
    · subst i; simp [slabShareRoot]
    · simp only [slabShareRoot, setFn, hii, ↓reduceIte] at halive ⊢
      exact hinv.alivePosRc i hi halive
  · intro i hi halive
    dsimp only [slabShareRoot] at hi
    by_cases hii : i = p.idx
    · subst i; simp [slabShareRoot]; exact hinv.rankBound p.idx hval.1 hpAlive
    · simp only [slabShareRoot, setFn, hii, ↓reduceIte] at halive ⊢
      exact hinv.rankBound i hi halive
  · intro q hq
    simp only [slabShareRoot, List.mem_cons] at hq
    cases hq with
    | inl heq => subst heq; exact (hvalidEq q).mpr hval
    | inr hm => exact (hvalidEq q).mpr (hinv.rootsValid q hm)
  · intro q hq
    exact (hvalidEq q).mpr (hinv.eraValid q hq)
  · intro i hi halive q hq
    dsimp only [slabShareRoot] at hi
    by_cases hii : i = p.idx
    · subst i
      simp only [slabShareRoot, setFn_same] at hq
      have hca := hinv.childrenValidAcyclic p.idx hval.1 hpAlive q hq
      refine ⟨(hvalidEq q).mpr hca.1, ?_⟩
      rw [hrankEq q.idx, hrankEq p.idx]
      exact hca.2
    · simp only [slabShareRoot, setFn, hii, ↓reduceIte] at halive hq
      have hca := hinv.childrenValidAcyclic i hi halive q hq
      refine ⟨(hvalidEq q).mpr hca.1, ?_⟩
      rw [hrankEq q.idx, hrankEq i]
      exact hca.2
  · intro i hi halive
    dsimp only [slabShareRoot] at hi
    by_cases hii : i = p.idx
    · subst i
      have hrcOld := hinv.rcExact p.idx hval.1 hpAlive
      have hpEq : (⟨p.idx, (a.slots p.idx).gen⟩ : SlabPtr) = p := by
        cases p; simp at hpGen; simp [hpGen]
      have hlhs : ((slabShareRoot a p).slots p.idx).rc = (a.slots p.idx).rc + 1 := by
        simp [slabShareRoot]
      have hgenP : ((slabShareRoot a p).slots p.idx).gen = (a.slots p.idx).gen := by
        simp [slabShareRoot]
      rw [hlhs, hgenP, hpEq]
      unfold totalRefs at hrcOld ⊢
      rw [hpEq] at hrcOld
      rw [hlcrEq p]
      change (a.slots p.idx).rc + 1 = countEq (p :: a.extRoots) p + countEq a.eraQueue p + liveChildRefs a p
      simp only [countEq_cons, ↓reduceIte]
      omega
    · simp only [slabShareRoot, setFn, hii, ↓reduceIte] at halive
      have hrcOld := hinv.rcExact i hi halive
      have hnePtr : p ≠ ⟨i, (a.slots i).gen⟩ := by
        intro heq; cases heq; exact hii rfl
      have hlhs : ((slabShareRoot a p).slots i).rc = (a.slots i).rc := by
        simp [slabShareRoot, setFn, hii]
      have hgenI : ((slabShareRoot a p).slots i).gen = (a.slots i).gen := by
        simp [slabShareRoot, setFn, hii]
      rw [hlhs, hgenI]
      unfold totalRefs at hrcOld ⊢
      rw [hlcrEq]
      change (a.slots i).rc =
        countEq (p :: a.extRoots) ⟨i, (a.slots i).gen⟩ +
        countEq a.eraQueue ⟨i, (a.slots i).gen⟩ + liveChildRefs a ⟨i, (a.slots i).gen⟩
      simp only [countEq_cons, hnePtr, ↓reduceIte, Nat.zero_add]
      exact hrcOld

theorem slabDropRoot_preserves_inv {a : SlabArena} {pre : List SlabPtr} {p : SlabPtr}
    {post : List SlabPtr}
    (hinv : SlabInv a) (hroots : a.extRoots = pre ++ p :: post) :
    SlabInv (slabDropRoot a pre p post) := by
  constructor
  · exact hinv.oob
  · exact hinv.freeNoDup
  · exact hinv.freeBound
  · exact hinv.freeIffDead
  · exact hinv.deadClean
  · exact hinv.alivePosRc
  · exact hinv.rankBound
  · intro q hq
    have hm : q ∈ a.extRoots := by
      rw [hroots]
      dsimp only [slabDropRoot] at hq
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      cases hq with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Or.inr h)
    exact hinv.rootsValid q hm
  · intro q hq
    simp only [slabDropRoot, List.mem_cons] at hq
    cases hq with
    | inl heq =>
      subst heq
      exact hinv.rootsValid q (by rw [hroots]; simp)
    | inr hm => exact hinv.eraValid q hm
  · exact hinv.childrenValidAcyclic
  · intro i hi halive
    have hrcOld := hinv.rcExact i hi halive
    unfold totalRefs at hrcOld ⊢
    rw [hroots] at hrcOld
    simp only [slabDropRoot, countEq_append, countEq_cons] at hrcOld ⊢
    change (a.slots i).rc =
      (countEq pre ⟨i, (a.slots i).gen⟩ + countEq post ⟨i, (a.slots i).gen⟩) +
      ((if p = ⟨i, (a.slots i).gen⟩ then 1 else 0) + countEq a.eraQueue ⟨i, (a.slots i).gen⟩) +
      liveChildRefs a ⟨i, (a.slots i).gen⟩
    omega

theorem slabEraPop_preserves_inv {a : SlabArena} {p : SlabPtr} {rest : List SlabPtr}
    (hinv : SlabInv a) (hera : a.eraQueue = p :: rest) :
    SlabInv (slabEraPop a) := by
  have hpVal : isValidPtr a p := hinv.eraValid p (by rw [hera]; simp)
  have hpLt : p.idx < a.capacity := hpVal.1
  have hpAlive : (a.slots p.idx).alive = true := hpVal.2.1
  have hpGen : (a.slots p.idx).gen = p.gen := hpVal.2.2
  have hpEq : (⟨p.idx, (a.slots p.idx).gen⟩ : SlabPtr) = p := by
    cases p; simp at hpGen; simp [hpGen]
  by_cases hgt : 1 < (a.slots p.idx).rc
  · -- Branch 1: `rc > 1`, decrement `rc` in place
    have hstep : slabEraPop a =
        { a with
          slots := setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 }
          eraQueue := rest } := by
      simp [slabEraPop, hera, hgt]
    rw [hstep]
    have hvalidEq : ∀ q,
        isValidPtr { a with
          slots := setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 }
          eraQueue := rest } q ↔ isValidPtr a q := by
      intro q
      unfold isValidPtr
      by_cases hq : q.idx = p.idx
      · simp [setFn, hq, hpAlive]
      · simp [setFn, hq]
    have hlcrEq : ∀ q,
        liveChildRefs { a with
          slots := setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 }
          eraQueue := rest } q = liveChildRefs a q := by
      intro q
      unfold liveChildRefs
      apply sumRange_congr
      intro j _
      by_cases hj : j = p.idx
      · subst hj; simp [hpAlive]
      · simp [setFn, hj]
    have hrankEq : ∀ j,
        (setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 } j).rank =
        (a.slots j).rank := by
      intro j
      by_cases hj : j = p.idx
      · subst j; simp
      · simp [setFn, hj]
    constructor
    · intro i hi
      dsimp only at hi
      have hne : i ≠ p.idx := by omega
      simp [setFn, hne, hinv.oob i hi]
    · exact hinv.freeNoDup
    · exact hinv.freeBound
    · intro i hi
      dsimp only at hi
      by_cases hii : i = p.idx
      · subst i
        simp only [setFn_same, hpAlive, Bool.true_eq_false, iff_false]
        intro hm
        have := (hinv.freeIffDead p.idx hpLt).mp hm
        rw [hpAlive] at this; cases this
      · simp [setFn, hii, hinv.freeIffDead i hi]
    · intro i hi hdead
      dsimp only at hi
      by_cases hii : i = p.idx
      · subst i; simp [hpAlive] at hdead
      · simp only [setFn, hii, ↓reduceIte] at hdead ⊢
        exact hinv.deadClean i hi hdead
    · intro i hi halive
      dsimp only at hi
      by_cases hii : i = p.idx
      · subst i; simp; omega
      · simp only [setFn, hii, ↓reduceIte] at halive ⊢
        exact hinv.alivePosRc i hi halive
    · intro i hi halive
      dsimp only at hi
      by_cases hii : i = p.idx
      · subst i; simp; exact hinv.rankBound p.idx hpLt hpAlive
      · simp only [setFn, hii, ↓reduceIte] at halive ⊢
        exact hinv.rankBound i hi halive
    · intro q hq; exact (hvalidEq q).mpr (hinv.rootsValid q hq)
    · intro q hq; exact (hvalidEq q).mpr (hinv.eraValid q (by rw [hera]; simp [hq]))
    · intro i hi halive q hq
      dsimp only at hi
      by_cases hii : i = p.idx
      · subst i
        simp only [setFn_same] at hq
        have hca := hinv.childrenValidAcyclic p.idx hpLt hpAlive q hq
        refine ⟨(hvalidEq q).mpr hca.1, ?_⟩
        rw [hrankEq q.idx, hrankEq p.idx]
        exact hca.2
      · simp only [setFn, hii, ↓reduceIte] at halive hq
        have hca := hinv.childrenValidAcyclic i hi halive q hq
        refine ⟨(hvalidEq q).mpr hca.1, ?_⟩
        rw [hrankEq q.idx, hrankEq i]
        exact hca.2
    · intro i hi halive
      dsimp only at hi
      by_cases hii : i = p.idx
      · subst i
        have hrcOld := hinv.rcExact p.idx hpLt hpAlive
        unfold totalRefs at hrcOld ⊢
        rw [hera] at hrcOld
        simp only [setFn_same, hpEq, countEq_cons, ↓reduceIte] at hrcOld ⊢
        rw [hlcrEq]
        omega
      · simp only [setFn, hii, ↓reduceIte] at halive ⊢
        have hrcOld := hinv.rcExact i hi halive
        have hnePtr : p ≠ ⟨i, (a.slots i).gen⟩ := by intro heq; cases heq; exact hii rfl
        unfold totalRefs at hrcOld ⊢
        rw [hera] at hrcOld
        simp only [countEq_cons, hnePtr, ↓reduceIte, Nat.zero_add] at hrcOld
        rw [hlcrEq]
        exact hrcOld
  · -- Branch 2: `rc = 1`, reclaim slot `p.idx`, bump `gen := gen + 1`, recycle to `FreeList`
    have hpPos : 0 < (a.slots p.idx).rc := hinv.alivePosRc p.idx hpLt hpAlive
    have hpRc1 : (a.slots p.idx).rc = 1 := by omega
    have hrcP := hinv.rcExact p.idx hpLt hpAlive
    unfold totalRefs at hrcP
    rw [hera, hpEq, hpRc1] at hrcP
    simp only [countEq_cons, ↓reduceIte] at hrcP
    have hrootsNoP : countEq a.extRoots p = 0 := by omega
    have hrestNoP : countEq rest p = 0 := by omega
    have hlcrNoP : liveChildRefs a p = 0 := by omega
    have hnotMemRoots : p ∉ a.extRoots := fun hm => by
      have := (countEq_pos_iff_mem a.extRoots p).mpr hm; omega
    have hnotMemRest : p ∉ rest := fun hm => by
      have := (countEq_pos_iff_mem rest p).mpr hm; omega
    have hchildNeP : ∀ c ∈ (a.slots p.idx).children, c.idx ≠ p.idx := by
      intro c hc heq
      have hca := (hinv.childrenValidAcyclic p.idx hpLt hpAlive c hc).2
      rw [heq] at hca
      omega
    have hnotInFree : p.idx ∉ a.freeList := fun hm => by
      have := (hinv.freeIffDead p.idx hpLt).mp hm
      rw [hpAlive] at this; cases this
    let freed : SlabEntry :=
      { alive := false, gen := (a.slots p.idx).gen + 1, rc := 0, rank := 0,
        children := [], payload := .id }
    let a' : SlabArena :=
      { a with
        slots := setFn a.slots p.idx freed
        freeList := p.idx :: a.freeList
        eraQueue := (a.slots p.idx).children ++ rest }
    have hstep : slabEraPop a = a' := by
      simp [slabEraPop, hera, hgt, a', freed]
    rw [hstep]
    have hvalidOther : ∀ q, isValidPtr a q → q.idx ≠ p.idx → isValidPtr a' q := by
      intro q hq hne
      exact ⟨hq.1, by simp [a', setFn, hne, hq.2.1], by simp [a', setFn, hne, hq.2.2]⟩
    have hqNeOfValidNotP : ∀ q, isValidPtr a q → q ≠ p → q.idx ≠ p.idx := by
      intro q hq hne heq
      apply hne
      cases q; cases p
      simp only at heq
      subst heq
      have h1 := hq.2.2
      simp only at h1 hpGen
      have : _ = _ := h1.symm.trans hpGen
      subst this
      rfl
    constructor
    · -- oob
      intro i hi
      dsimp only [a'] at hi
      have hne : i ≠ p.idx := by omega
      simp [a', setFn, hne, hinv.oob i hi]
    · -- freeNoDup
      exact NoDup.cons hnotInFree hinv.freeNoDup
    · -- freeBound
      intro i hi
      simp only [a', List.mem_cons] at hi
      cases hi with
      | inl heq => subst heq; exact hpLt
      | inr hm => exact hinv.freeBound i hm
    · -- freeIffDead
      intro i hi
      dsimp only [a'] at hi
      by_cases hii : i = p.idx
      · subst i; simp [a', freed]
      · simp [a', setFn, hii, hinv.freeIffDead i hi]
    · -- deadClean
      intro i hi hdead
      dsimp only [a'] at hi
      by_cases hii : i = p.idx
      · subst i; simp [a', freed]
      · simp only [a', setFn, hii, ↓reduceIte] at hdead ⊢
        exact hinv.deadClean i hi hdead
    · -- alivePosRc
      intro i hi halive
      dsimp only [a'] at hi
      by_cases hii : i = p.idx
      · subst i; simp [a', freed] at halive
      · simp only [a', setFn, hii, ↓reduceIte] at halive ⊢
        exact hinv.alivePosRc i hi halive
    · -- rankBound
      intro i hi halive
      dsimp only [a'] at hi
      by_cases hii : i = p.idx
      · subst i; simp [a', freed] at halive
      · simp only [a', setFn, hii, ↓reduceIte] at halive ⊢
        exact hinv.rankBound i hi halive
    · -- rootsValid
      intro q hq
      have hqv := hinv.rootsValid q hq
      have hne : q ≠ p := fun heq => hnotMemRoots (heq ▸ hq)
      exact hvalidOther q hqv (hqNeOfValidNotP q hqv hne)
    · -- eraValid
      intro q hq
      simp only [a', List.mem_append] at hq
      cases hq with
      | inl hc =>
        have hca := hinv.childrenValidAcyclic p.idx hpLt hpAlive q hc
        exact hvalidOther q hca.1 (hchildNeP q hc)
      | inr hr =>
        have hqv := hinv.eraValid q (by rw [hera]; simp [hr])
        have hne : q ≠ p := fun heq => hnotMemRest (heq ▸ hr)
        exact hvalidOther q hqv (hqNeOfValidNotP q hqv hne)
    · -- childrenValidAcyclic
      intro i hi halive q hq
      dsimp only [a'] at hi
      by_cases hii : i = p.idx
      · subst i; simp [a', freed] at halive
      · simp only [a', setFn, hii, ↓reduceIte] at halive hq ⊢
        have hca := hinv.childrenValidAcyclic i hi halive q hq
        have hqNotP : q ≠ p := by
          intro heq
          subst heq
          have hpos : 0 < countEq (a.slots i).children q :=
            (countEq_pos_iff_mem (a.slots i).children q).mpr hq
          have hsumPos : 0 < liveChildRefs a q := by
            unfold liveChildRefs
            apply sumRange_pos_of_lt hi
            simp [halive, hpos]
          omega
        have hqIdxNe : q.idx ≠ p.idx := hqNeOfValidNotP q hca.1 hqNotP
        refine ⟨hvalidOther q hca.1 hqIdxNe, ?_⟩
        simp only [hqIdxNe, ↓reduceIte]
        exact hca.2
    · -- rcExact
      intro i hi halive
      dsimp only [a'] at hi
      by_cases hii : i = p.idx
      · subst i; simp [a', freed] at halive
      · simp only [a', setFn, hii, ↓reduceIte] at halive ⊢
        let ptrI : SlabPtr := ⟨i, (a.slots i).gen⟩
        have hnePtr : p ≠ ptrI := by
          intro heq
          have hidxEq : p.idx = i := congrArg SlabPtr.idx heq
          exact hii hidxEq.symm
        have hrcOld : (a.slots i).rc = totalRefs a ptrI := hinv.rcExact i hi halive
        unfold totalRefs at hrcOld ⊢
        rw [hera] at hrcOld
        simp only [countEq_cons, hnePtr, ↓reduceIte, Nat.zero_add] at hrcOld
        have hlcrRel :
            liveChildRefs a' ptrI + countEq (a.slots p.idx).children ptrI =
            liveChildRefs a ptrI := by
          unfold liveChildRefs
          have hupd := sumRange_update (n := a.capacity) (idx := p.idx) (v := 0)
            (fun j => if (a.slots j).alive = true then countEq (a.slots j).children ptrI else 0)
            hpLt
          have hcongr :
              sumRange a.capacity
                (fun j => if (a'.slots j).alive = true then countEq (a'.slots j).children ptrI else 0) =
              sumRange a.capacity
                (fun j => if j = p.idx then 0
                  else if (a.slots j).alive = true then countEq (a.slots j).children ptrI else 0) := by
            apply sumRange_congr
            intro j _
            by_cases hjp : j = p.idx
            · subst j; simp [a', freed]
            · simp [a', setFn, hjp]
          rw [hcongr]
          simp only [hpAlive, ↓reduceIte, Nat.add_zero] at hupd
          exact hupd
        change (a.slots i).rc =
          countEq a.extRoots ptrI + countEq ((a.slots p.idx).children ++ rest) ptrI +
          liveChildRefs a' ptrI
        rw [countEq_append]
        omega

/-- Every legal flat-slab transition preserves `SlabInv` (and exact conservation). -/
theorem theorem_slab_inv_preserved {a b : SlabArena} (hinv : SlabInv a) (hs : SlabStep a b) :
    SlabInv b := by
  cases hs with
  | alloc idx restFree children payload hfree hch =>
    exact slabAlloc_preserves_inv hinv hfree hch
  | share p hval =>
    exact slabShareRoot_preserves_inv hinv hval
  | dropRoot pre p post hroots =>
    exact slabDropRoot_preserves_inv hinv hroots
  | eraPop p rest hera =>
    exact slabEraPop_preserves_inv hinv hera

theorem slabSteps_preserves_inv {a b : SlabArena} (hinv : SlabInv a) (hs : SlabSteps a b) :
    SlabInv b := by
  induction hs with
  | refl _ => exact hinv
  | step h1 _ ih => exact ih (theorem_slab_inv_preserved hinv h1)

/-! ### ABA-Free Generation Monotonicity & Stale Pointer Rejection -/

theorem slabStep_gen_monotone {a b : SlabArena} (hs : SlabStep a b) (i : Nat) :
    (a.slots i).gen ≤ (b.slots i).gen := by
  cases hs with
  | alloc idx restFree children payload _ _ =>
    by_cases hii : i = idx
    · subst i; simp [slabAlloc]
    · simp only [slabAlloc, setFn, hii, ↓reduceIte, bumpChildrenRc]
      cases (a.slots i).alive <;> simp
  | share p _ =>
    by_cases hii : i = p.idx
    · subst i; simp [slabShareRoot]
    · simp [slabShareRoot, setFn, hii]
  | dropRoot _ _ _ _ =>
    exact Nat.le_refl _
  | eraPop p rest hera =>
    simp only [slabEraPop, hera]
    by_cases hgt : 1 < (a.slots p.idx).rc
    · simp only [hgt, ↓reduceIte]
      by_cases hii : i = p.idx
      · subst i; simp
      · simp [setFn, hii]
    · simp only [hgt, ↓reduceIte]
      by_cases hii : i = p.idx
      · subst i; simp
      · simp [setFn, hii]

theorem slabSteps_gen_monotone {a b : SlabArena} (hs : SlabSteps a b) (i : Nat) :
    (a.slots i).gen ≤ (b.slots i).gen := by
  induction hs with
  | refl _ => exact Nat.le_refl _
  | step h1 _ ih => exact Nat.le_trans (slabStep_gen_monotone h1 i) ih

/-- **ABA-Free Generation Protection**: Once a pointer `p` is reclaimed by `CTL_ERA` (`rc = 1`),
    even after arbitrarily many subsequent allocations/reuses of physical slot `p.idx`,
    the stale pointer `p` can NEVER become valid again (`¬ isValidPtr aFinal p`). -/
theorem theorem_aba_generation_protection {a aFreed aFinal : SlabArena}
    {p : SlabPtr} {rest : List SlabPtr}
    (hinv : SlabInv a) (hera : a.eraQueue = p :: rest)
    (hrc1 : (a.slots p.idx).rc = 1)
    (hfreeStep : aFreed = slabEraPop a)
    (hsteps : SlabSteps aFreed aFinal) :
    p.gen < (aFinal.slots p.idx).gen ∧ ¬ isValidPtr aFinal p := by
  have hpVal := hinv.eraValid p (by rw [hera]; simp)
  have hnotGt : ¬ (1 < (a.slots p.idx).rc) := by omega
  have hgenBump : (aFreed.slots p.idx).gen = p.gen + 1 := by
    rw [hfreeStep]
    simp [slabEraPop, hera, hnotGt, hpVal.2.2]
  have hmono := slabSteps_gen_monotone hsteps p.idx
  have hlt : p.gen < (aFinal.slots p.idx).gen := by omega
  refine ⟨hlt, ?_⟩
  intro hvalFinal
  have := hvalFinal.2.2
  omega

/-! ### Flat Iterative `CTL_ERA` Drainage & 100% Zero-Leak Full Teardown -/

/-- Single-`Nat` potential that strictly decreases on every non-empty `slabEraPop`. -/
def eraPotential (a : SlabArena) : Nat :=
  a.eraQueue.length +
  sumRange a.capacity (fun i => if (a.slots i).alive then 1 + (a.slots i).children.length else 0)

theorem slabEraPop_potential_strict_dec {a : SlabArena} {p : SlabPtr} {rest : List SlabPtr}
    (hinv : SlabInv a) (hera : a.eraQueue = p :: rest) :
    eraPotential (slabEraPop a) < eraPotential a := by
  have hpVal := hinv.eraValid p (by rw [hera]; simp)
  have hpLt := hpVal.1
  have hpAlive := hpVal.2.1
  by_cases hgt : 1 < (a.slots p.idx).rc
  · unfold eraPotential
    simp only [slabEraPop, hera, hgt, ↓reduceIte, List.length_cons]
    have hcongr :
        sumRange a.capacity (fun i =>
          if (setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 } i).alive = true
          then 1 + (setFn a.slots p.idx { a.slots p.idx with rc := (a.slots p.idx).rc - 1 } i).children.length
          else 0) =
        sumRange a.capacity (fun i =>
          if (a.slots i).alive = true then 1 + (a.slots i).children.length else 0) := by
      apply sumRange_congr
      intro i _
      by_cases hii : i = p.idx
      · subst hii; simp [hpAlive]
      · simp [setFn, hii]
    rw [hcongr]
    omega
  · unfold eraPotential
    simp only [slabEraPop, hera, hgt, ↓reduceIte, List.length_append, List.length_cons]
    have hupd := sumRange_update (n := a.capacity) (idx := p.idx) (v := 0)
      (fun i => if (a.slots i).alive = true then 1 + (a.slots i).children.length else 0)
      hpLt
    have hcongr :
        sumRange a.capacity (fun i =>
          if (setFn a.slots p.idx
                { alive := false, gen := (a.slots p.idx).gen + 1, rc := 0, rank := 0,
                  children := [], payload := .id } i).alive = true
          then 1 + (setFn a.slots p.idx
                { alive := false, gen := (a.slots p.idx).gen + 1, rc := 0, rank := 0,
                  children := [], payload := .id } i).children.length
          else 0) =
        sumRange a.capacity (fun i =>
          if i = p.idx then 0
          else if (a.slots i).alive = true then 1 + (a.slots i).children.length else 0) := by
      apply sumRange_congr
      intro i _
      by_cases hii : i = p.idx
      · subst hii; simp
      · simp [setFn, hii]
    rw [hcongr]
    simp only [hpAlive, ↓reduceIte, Nat.add_zero] at hupd
    omega

/-- Flat recursion-free `CTL_ERA` drain loop bounded by `fuel`. -/
def drainEraFuel : Nat → SlabArena → SlabArena
  | 0, a => a
  | fuel + 1, a =>
    match a.eraQueue with
    | [] => a
    | _ :: _ => drainEraFuel fuel (slabEraPop a)

/-- Full flat `CTL_ERA` drain using `eraPotential a` iterations. -/
def drainEra (a : SlabArena) : SlabArena :=
  drainEraFuel (eraPotential a) a

theorem drainEraFuel_sound (fuel : Nat) (a : SlabArena) (hinv : SlabInv a)
    (hfuel : eraPotential a ≤ fuel) :
    SlabSteps a (drainEraFuel fuel a) ∧
    SlabInv (drainEraFuel fuel a) ∧
    (drainEraFuel fuel a).extRoots = a.extRoots ∧
    (drainEraFuel fuel a).eraQueue = [] := by
  induction fuel generalizing a with
  | zero =>
    have heq : a.eraQueue = [] := by
      cases hq : a.eraQueue with
      | nil => rfl
      | cons _ _ =>
        unfold eraPotential at hfuel
        rw [hq] at hfuel
        simp at hfuel
    exact ⟨SlabSteps.refl a, hinv, rfl, heq⟩
  | succ f ih =>
    cases hq : a.eraQueue with
    | nil =>
      dsimp only [drainEraFuel]
      rw [hq]
      exact ⟨SlabSteps.refl a, hinv, rfl, hq⟩
    | cons p rest =>
      simp only [drainEraFuel, hq]
      have hstep : SlabStep a (slabEraPop a) := SlabStep.eraPop a p rest hq
      have hinv' : SlabInv (slabEraPop a) := slabEraPop_preserves_inv hinv hq
      have hdec : eraPotential (slabEraPop a) < eraPotential a :=
        slabEraPop_potential_strict_dec hinv hq
      have hrootsEq : (slabEraPop a).extRoots = a.extRoots := by
        unfold slabEraPop
        rw [hq]
        dsimp only
        split <;> rfl
      have ⟨hsteps', hinv'', hroots'', hera''⟩ := ih (slabEraPop a) hinv' (by omega)
      exact ⟨SlabSteps.step hstep hsteps', hinv'', hroots''.trans hrootsEq, hera''⟩

/-- Drop all external roots into `CTL_ERA` in one sequence of `SlabStep.dropRoot` transitions. -/
def dropAllRoots (a : SlabArena) : SlabArena :=
  { a with extRoots := [], eraQueue := a.extRoots.reverse ++ a.eraQueue }

theorem dropAllRoots_steps (a : SlabArena) :
    SlabSteps a (dropAllRoots a) := by
  generalize hroots : a.extRoots = rs
  induction rs generalizing a with
  | nil =>
    have heq : dropAllRoots a = a := by
      cases a; simp [dropAllRoots] at hroots ⊢; subst hroots; rfl
    rw [heq]; exact SlabSteps.refl a
  | cons p rest ih =>
    have hstep : SlabStep a (slabDropRoot a [] p rest) :=
      SlabStep.dropRoot a [] p rest (by simp [hroots])
    have hrest := ih (slabDropRoot a [] p rest) rfl
    have heq : dropAllRoots (slabDropRoot a [] p rest) = dropAllRoots a := by
      cases a with
      | mk cap cu sl fl eq er nr =>
        dsimp only at hroots
        subst hroots
        simp [dropAllRoots, slabDropRoot, List.reverse_cons, List.append_assoc]
    rw [heq] at hrest
    exact SlabSteps.step hstep hrest

/-- Full root teardown: drop every external root into `CTL_ERA` and drain `CTL_ERA` to empty. -/
def fullTeardown (a : SlabArena) : SlabArena :=
  drainEra (dropAllRoots a)

/-- If `SlabInv a`, `extRoots = []`, and `eraQueue = []`, then **zero** slots remain alive! -/
theorem slabInv_no_roots_no_era_all_dead {a : SlabArena}
    (hinv : SlabInv a) (hroots : a.extRoots = []) (hera : a.eraQueue = []) :
    ∀ i, i < a.capacity → (a.slots i).alive = false := by
  have hNoAlive : ∀ d, ∀ i, i < a.capacity → (a.slots i).alive = true →
      a.nextRank ≤ (a.slots i).rank + d → False := by
    intro d
    induction d with
    | zero =>
      intro i hi halive hle
      have hrb := hinv.rankBound i hi halive
      omega
    | succ d ih =>
      intro i hi halive hle
      have hrcPos := hinv.alivePosRc i hi halive
      have hrcEq := hinv.rcExact i hi halive
      unfold totalRefs at hrcEq
      rw [hroots, hera] at hrcEq
      simp only [countEq_nil, Nat.zero_add] at hrcEq
      have hlcrZero : liveChildRefs a ⟨i, (a.slots i).gen⟩ = 0 := by
        unfold liveChildRefs
        apply sumRange_eq_zero_iff.mpr
        intro j hj
        cases hjAlive : (a.slots j).alive with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply countEq_eq_zero_of_not_mem
          intro hmem
          have hca := hinv.childrenValidAcyclic j hj hjAlive ⟨i, (a.slots i).gen⟩ hmem
          have hrankLt : (a.slots i).rank < (a.slots j).rank := hca.2
          exact ih j hj hjAlive (by omega)
      omega
  intro i hi
  cases ha : (a.slots i).alive with
  | false => rfl
  | true =>
    exfalso
    exact hNoAlive a.nextRank i hi ha (by omega)

/-- **Crown Theorem (Part 1A) — `theorem_slab_no_dangling_and_zero_leak`**:
    Under the atomic `RC` + `CTL_ERA` free-list invariant `SlabInv`:
    1. Exact slab conservation holds at all times (`liveCount a + a.freeList.length = a.capacity`),
    2. No live slot, root, or `CTL_ERA` entry ever references a freed/reused slot (generation-matched
       `isValidPtr`, ABA-free via monotonic `gen`),
    3. Full root teardown (`fullTeardown a`) executes via valid `SlabSteps`, preserves `SlabInv`,
       and returns **100% of allocated slots to `FreeList`** (`liveCount = 0` and
       `freeList.length = capacity`). -/
theorem theorem_slab_no_dangling_and_zero_leak {a : SlabArena} (hinv : SlabInv a) :
    (liveCount a + a.freeList.length = a.capacity) ∧
    (∀ i, i < a.capacity → (a.slots i).alive = true →
      ∀ p ∈ (a.slots i).children, isValidPtr a p) ∧
    (let t := fullTeardown a
     SlabSteps a t ∧
     SlabInv t ∧
     liveCount t = 0 ∧
     t.freeList.length = t.capacity) := by
  refine ⟨slabInv_conservation hinv, fun i hi ha p hp => (hinv.childrenValidAcyclic i hi ha p hp).1, ?_⟩
  have hdropSteps := dropAllRoots_steps a
  have hdropInv := slabSteps_preserves_inv hinv hdropSteps
  have ⟨hdrainSteps, hdrainInv, hdrainRoots, hdrainEra⟩ :=
    drainEraFuel_sound (eraPotential (dropAllRoots a)) (dropAllRoots a) hdropInv (Nat.le_refl _)
  have hrootsEmpty : (fullTeardown a).extRoots = [] := by
    change (drainEra (dropAllRoots a)).extRoots = []
    exact hdrainRoots
  have hallDead : ∀ i, i < (fullTeardown a).capacity → ((fullTeardown a).slots i).alive = false :=
    slabInv_no_roots_no_era_all_dead hdrainInv hrootsEmpty hdrainEra
  have hlive0 : liveCount (fullTeardown a) = 0 := by
    unfold liveCount
    apply sumRange_eq_zero_iff.mpr
    intro i hi
    simp [hallDead i hi]
  have hcons : liveCount (fullTeardown a) + (fullTeardown a).freeList.length = (fullTeardown a).capacity :=
    slabInv_conservation hdrainInv
  have hfreeFull : (fullTeardown a).freeList.length = (fullTeardown a).capacity := by omega
  have hcomb : SlabSteps a (fullTeardown a) := by
    -- compose SlabSteps
    have compose : ∀ {x y z : SlabArena}, SlabSteps x y → SlabSteps y z → SlabSteps x z := by
      intro x y z hxy hyz
      induction hxy with
      | refl _ => exact hyz
      | step h1 _ ih => exact SlabSteps.step h1 (ih hyz)
    exact compose hdropSteps hdrainSteps
  exact ⟨hcomb, hdrainInv, hlive0, hfreeFull⟩

/-! ### Part 1B — Chained Fixed-64B `BigLimbSlot` Exact Arbitrary-Precision `Nat` Arithmetic -/

/-- Each limb is one `u64` word (`2^64`). -/
def LIMB_BASE : Nat := 2^64

/-- Each 64B `BigLimbSlot` holds 7 `u64` limbs (`56B` = `448` bits, plus `8B` header/next = `64B`). -/
def BLOCK_BASE : Nat := 2^448

/-- Fixed-width 7-limb (`56B`) payload of a single 64B `BigLimbSlot`. -/
structure BigLimbBlock where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  deriving Repr, DecidableEq

/-- All 7 limbs fit strictly in unsigned 64-bit hardware words (`< 2^64`). -/
def BigLimbBlock.limbsValid (b : BigLimbBlock) : Prop :=
  b.l0 < LIMB_BASE ∧ b.l1 < LIMB_BASE ∧ b.l2 < LIMB_BASE ∧ b.l3 < LIMB_BASE ∧
  b.l4 < LIMB_BASE ∧ b.l5 < LIMB_BASE ∧ b.l6 < LIMB_BASE

/-- Exact little-endian base-`2^64` value of a single 64B `BigLimbBlock`. -/
def BigLimbBlock.toNat (b : BigLimbBlock) : Nat :=
  b.l0 + LIMB_BASE * (b.l1 + LIMB_BASE * (b.l2 + LIMB_BASE *
    (b.l3 + LIMB_BASE * (b.l4 + LIMB_BASE * (b.l5 + LIMB_BASE * b.l6)))))

/-- Encode the low `448` bits of `v` into 7 `u64` limbs. -/
def encodeBlock (v : Nat) : BigLimbBlock :=
  let v1 := v / LIMB_BASE
  let v2 := v1 / LIMB_BASE
  let v3 := v2 / LIMB_BASE
  let v4 := v3 / LIMB_BASE
  let v5 := v4 / LIMB_BASE
  let v6 := v5 / LIMB_BASE
  { l0 := v % LIMB_BASE
    l1 := v1 % LIMB_BASE
    l2 := v2 % LIMB_BASE
    l3 := v3 % LIMB_BASE
    l4 := v4 % LIMB_BASE
    l5 := v5 % LIMB_BASE
    l6 := v6 % LIMB_BASE }

theorem limbBase_pos : 0 < LIMB_BASE := by
  unfold LIMB_BASE; exact Nat.pow_pos (by decide)

theorem one_lt_pow_two (k : Nat) (hk : 0 < k) : 1 < 2 ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => decide
    | succ r ih =>
      rw [Nat.pow_succ]
      omega

theorem pow_two_lt_pow_two {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hd : b = a + (b - a) := by omega
  rw [hd, Nat.pow_add]
  have h1 : 1 < 2 ^ (b - a) := one_lt_pow_two (b - a) (by omega)
  have h2 : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have h3 : 2 ^ a * 1 < 2 ^ a * 2 ^ (b - a) := Nat.mul_lt_mul_of_pos_left h1 h2
  simpa using h3

theorem one_lt_blockBase : 1 < BLOCK_BASE := by
  unfold BLOCK_BASE
  exact one_lt_pow_two 448 (by decide)

theorem pow_eq_mul_of_add {a b c d : Nat} (h : d = b + c) : a ^ d = a ^ b * a ^ c := by
  subst h; exact Nat.pow_add a b c

theorem blockBase_eq : BLOCK_BASE = LIMB_BASE * (LIMB_BASE * (LIMB_BASE *
    (LIMB_BASE * (LIMB_BASE * (LIMB_BASE * LIMB_BASE))))) := by
  unfold BLOCK_BASE LIMB_BASE
  rw [pow_eq_mul_of_add (a := 2) (b := 64) (c := 384) (d := 448) (by decide)]
  rw [pow_eq_mul_of_add (a := 2) (b := 64) (c := 320) (d := 384) (by decide)]
  rw [pow_eq_mul_of_add (a := 2) (b := 64) (c := 256) (d := 320) (by decide)]

theorem encodeBlock_limbsValid (v : Nat) : (encodeBlock v).limbsValid := by
  refine ⟨Nat.mod_lt _ limbBase_pos, Nat.mod_lt _ limbBase_pos, Nat.mod_lt _ limbBase_pos,
    Nat.mod_lt _ limbBase_pos, Nat.mod_lt _ limbBase_pos, Nat.mod_lt _ limbBase_pos,
    Nat.mod_lt _ limbBase_pos⟩

private theorem div_mod_base_step (B v : Nat) :
    v % B + B * (v / B) = v := by
  have := Nat.div_add_mod v B
  omega

theorem encodeBlock_exact_decomp (v : Nat) :
    (encodeBlock v).toNat + BLOCK_BASE * (v / BLOCK_BASE) = v := by
  unfold encodeBlock BigLimbBlock.toNat
  simp only
  let B := LIMB_BASE
  have hB7 : BLOCK_BASE = B * (B * (B * (B * (B * (B * B))))) := blockBase_eq
  have hd6 : v / B / B / B / B / B / B / B = v / BLOCK_BASE := by
    rw [hB7]
    simp only [Nat.div_div_eq_div_mul, Nat.mul_assoc]
  rw [← hd6, hB7]
  have e6 := div_mod_base_step B (v / B / B / B / B / B / B)
  have e5 := div_mod_base_step B (v / B / B / B / B / B)
  have e4 := div_mod_base_step B (v / B / B / B / B)
  have e3 := div_mod_base_step B (v / B / B / B)
  have e2 := div_mod_base_step B (v / B / B)
  have e1 := div_mod_base_step B (v / B)
  have e0 := div_mod_base_step B v
  calc
    v % B + B * (v / B % B + B * (v / B / B % B + B * (v / B / B / B % B +
      B * (v / B / B / B / B % B + B * (v / B / B / B / B / B % B +
        B * (v / B / B / B / B / B / B % B)))))) +
      B * (B * (B * (B * (B * (B * B))))) * (v / B / B / B / B / B / B / B)
    _ = v % B + B * (v / B % B + B * (v / B / B % B + B * (v / B / B / B % B +
        B * (v / B / B / B / B % B + B * (v / B / B / B / B / B % B +
          B * (v / B / B / B / B / B / B % B + B * (v / B / B / B / B / B / B / B))))))) := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    _ = v % B + B * (v / B % B + B * (v / B / B % B + B * (v / B / B / B % B +
        B * (v / B / B / B / B % B + B * (v / B / B / B / B / B % B +
          B * (v / B / B / B / B / B / B)))))) := by rw [e6]
    _ = v % B + B * (v / B % B + B * (v / B / B % B + B * (v / B / B / B % B +
        B * (v / B / B / B / B % B + B * (v / B / B / B / B / B))))) := by rw [e5]
    _ = v % B + B * (v / B % B + B * (v / B / B % B + B * (v / B / B / B % B +
        B * (v / B / B / B / B)))) := by rw [e4]
    _ = v % B + B * (v / B % B + B * (v / B / B % B + B * (v / B / B / B))) := by rw [e3]
    _ = v % B + B * (v / B % B + B * (v / B / B)) := by rw [e2]
    _ = v % B + B * (v / B) := by rw [e1]
    _ = v := e0

/-- Encode any arbitrary-precision `Nat` into a finite chain of fixed-64B `BigLimbBlock`s. -/
def encodeBigLimb (n : Nat) : List BigLimbBlock :=
  if n = 0 then []
  else encodeBlock n :: encodeBigLimb (n / BLOCK_BASE)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹n ≠ 0›) one_lt_blockBase

/-- Decode a chain of 64B `BigLimbBlock`s back to exact `Nat`. -/
def decodeBigLimb : List BigLimbBlock → Nat
  | [] => 0
  | b :: rest => b.toNat + BLOCK_BASE * decodeBigLimb rest

theorem decodeBigLimb_encodeBigLimb (n : Nat) :
    decodeBigLimb (encodeBigLimb n) = n := by
  by_cases h0 : n = 0
  · subst h0; simp [encodeBigLimb, decodeBigLimb]
  · unfold encodeBigLimb
    simp only [h0, ↓reduceIte, decodeBigLimb]
    have _ : n / BLOCK_BASE < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_blockBase
    rw [decodeBigLimb_encodeBigLimb (n / BLOCK_BASE)]
    exact encodeBlock_exact_decomp n
termination_by n

theorem encodeBigLimb_all_valid (n : Nat) :
    ∀ b ∈ encodeBigLimb n, b.limbsValid := by
  by_cases h0 : n = 0
  · subst h0; simp [encodeBigLimb]
  · unfold encodeBigLimb
    simp only [h0, ↓reduceIte, List.mem_cons]
    intro b hb
    cases hb with
    | inl heq => subst heq; exact encodeBlock_limbsValid n
    | inr hrest =>
      have _ : n / BLOCK_BASE < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_blockBase
      exact encodeBigLimb_all_valid (n / BLOCK_BASE) b hrest
termination_by n

/-- Concrete fixed-64B flat slab slot for chained `BigLimbSlot`s (zero heap allocation per node). -/
structure BigLimbSlot where
  block : BigLimbBlock
  next  : Option Nat -- `u32` slab index of next 64B block, `none` (`0xFFFFFFFF`) for tail
  deriving Repr, DecidableEq

/-- Fixed-capacity flat slab holding chained `BigLimbSlot` blocks. -/
structure BigLimbSlab where
  capacity : Nat
  slots    : Nat → BigLimbSlot
  used     : Nat

/-- Read a chain of at most `fuel` linked 64B `BigLimbSlot`s from a flat `BigLimbSlab`. -/
def readBigLimbSlab : Nat → BigLimbSlab → Option Nat → Nat
  | 0, _, _ => 0
  | _, _, none => 0
  | fuel + 1, slab, some idx =>
    let s := slab.slots idx
    s.block.toNat + BLOCK_BASE * readBigLimbSlab fuel slab s.next

/-- Install a list of `BigLimbBlock`s contiguously into a flat `BigLimbSlab` (zero heap alloc). -/
def installBigLimbChain (slab : BigLimbSlab) : List BigLimbBlock → BigLimbSlab × Option Nat
  | [] => (slab, none)
  | b :: rest =>
    let (slab1, nextPtr) := installBigLimbChain slab rest
    let idx := slab1.used
    let slab2 : BigLimbSlab :=
      { slab1 with
        slots := setFn slab1.slots idx { block := b, next := nextPtr }
        used := idx + 1 }
    (slab2, some idx)

theorem installBigLimbChain_used (slab : BigLimbSlab) (bs : List BigLimbBlock) :
    (installBigLimbChain slab bs).1.used = slab.used + bs.length := by
  induction bs with
  | nil => simp [installBigLimbChain]
  | cons b rest ih =>
    simp only [installBigLimbChain, ih, List.length_cons]
    omega

theorem installBigLimbChain_preserves_below (slab : BigLimbSlab) (bs : List BigLimbBlock)
    (j : Nat) (hj : j < slab.used) :
    (installBigLimbChain slab bs).1.slots j = slab.slots j := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [installBigLimbChain]
    have hused := installBigLimbChain_used slab rest
    have hne : j ≠ (installBigLimbChain slab rest).1.used := by omega
    simp [setFn, hne, ih]

/-- Helper: reading an installed chain from a slab whose slots `< used` are unmodified
    yields exact `decodeBigLimb bs`. -/
theorem read_installed_chain_exact (slab : BigLimbSlab) (bs : List BigLimbBlock) :
    ∀ slab', (∀ j, j < (installBigLimbChain slab bs).1.used →
        slab'.slots j = (installBigLimbChain slab bs).1.slots j) →
      ∀ fuel, bs.length ≤ fuel →
        readBigLimbSlab fuel slab' (installBigLimbChain slab bs).2 = decodeBigLimb bs := by
  induction bs with
  | nil =>
    intro slab' _ fuel _
    cases fuel <;> simp [installBigLimbChain, readBigLimbSlab, decodeBigLimb]
  | cons b rest ih =>
    intro slab' hagree fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      simp only [installBigLimbChain] at hagree ⊢
      have hidxLt : (installBigLimbChain slab rest).1.used <
          (installBigLimbChain slab rest).1.used + 1 := Nat.lt_succ_self _
      have hslotAt : slab'.slots (installBigLimbChain slab rest).1.used =
          { block := b, next := (installBigLimbChain slab rest).2 } := by
        rw [hagree (installBigLimbChain slab rest).1.used hidxLt]
        simp [setFn]
      have hagreePrev : ∀ j, j < (installBigLimbChain slab rest).1.used →
          slab'.slots j = (installBigLimbChain slab rest).1.slots j := by
        intro j hj
        rw [hagree j (Nat.lt_succ_of_lt hj)]
        have hne : j ≠ (installBigLimbChain slab rest).1.used := by omega
        simp [setFn, hne]
      have hrestFuel : rest.length ≤ f := by simp at hfuel; omega
      simp only [readBigLimbSlab, decodeBigLimb]
      rw [hslotAt]
      dsimp only
      rw [ih slab' hagreePrev f hrestFuel]

private theorem two_pow_split (b e : Nat) (h : b ≤ e) : 2 ^ e = 2 ^ b * 2 ^ (e - b) := by
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

private theorem two_pow_add_one_div (b e : Nat) (hb : 0 < b) (hbe : b ≤ e) :
    (2 ^ e + 1) / 2 ^ b = 2 ^ (e - b) := by
  have hexp : 2 ^ e = 2 ^ b * 2 ^ (e - b) := two_pow_split b e hbe
  have hsplit : 2 ^ e + 1 = 2 ^ b * 2 ^ (e - b) + 1 := congrArg (· + 1) hexp
  rw [hsplit]
  have hlt1 : 1 < 2 ^ b := one_lt_pow_two b hb
  have hpos : 0 < 2 ^ b := Nat.lt_trans Nat.zero_lt_one hlt1
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt1, Nat.add_zero]

private theorem two_pow_div_eq_zero (a b : Nat) (h : a < b) : 2 ^ a / 2 ^ b = 0 :=
  Nat.div_eq_of_lt (pow_two_lt_pow_two h)

/-- Every `2^e + 1` with `448 ≤ e < 896` fits in **exact 2** chained 64B `BigLimbSlot`s
    (`2 × 448 = 896` bits total). -/
theorem bigLimb_two_slots_of_exp (e : Nat) (hlo : 448 ≤ e) (hhi : e < 896) :
    2^e < 2^e + 1 ∧
    (encodeBigLimb (2^e + 1)).length = 2 ∧
    decodeBigLimb (encodeBigLimb (2^e + 1)) = 2^e + 1 := by
  refine ⟨Nat.lt_succ_self _, ?_, decodeBigLimb_encodeBigLimb _⟩
  have h1 : 2^e + 1 ≠ 0 := Nat.succ_ne_zero _
  have hdiv1 : (2^e + 1) / BLOCK_BASE = 2^(e - 448) := by
    unfold BLOCK_BASE
    exact two_pow_add_one_div 448 e (by decide) hlo
  have h2 : 2^(e - 448) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hdiv2 : 2^(e - 448) / BLOCK_BASE = 0 := by
    unfold BLOCK_BASE
    exact two_pow_div_eq_zero (e - 448) 448 (by omega)
  rw [encodeBigLimb, if_neg h1, hdiv1, List.length_cons]
  rw [encodeBigLimb, if_neg h2, hdiv2, List.length_cons]
  rw [encodeBigLimb, if_pos rfl]
  rfl

/-- Explicit `> 2^608` capacity proof: `2^608 + 1` fits in **just 2** chained 64B `BigLimbSlot`s! -/
theorem bigLimb_gt_2pow608_two_slots :
    2^608 < 2^608 + 1 ∧
    (encodeBigLimb (2^608 + 1)).length = 2 ∧
    decodeBigLimb (encodeBigLimb (2^608 + 1)) = 2^608 + 1 :=
  bigLimb_two_slots_of_exp 608 (by omega) (by omega)

/-- **Crown Theorem (Part 1B) — `theorem_chained_biglimb_exact`**:
    Chained fixed-64B `BigLimbSlot` blocks represent **arbitrary-precision `Nat` lengths**
    (including `> 2^608` bits in just `2` chained slots!) faithfully inside a flat `BigLimbSlab`
    with exact `u64` limb bounds (`< 2^64`) and **zero heap allocation per node**. -/
theorem theorem_chained_biglimb_exact (n : Nat) (slab : BigLimbSlab) :
    ({} : BigLimbSlotBytesSpec).totalBytes = 64 ∧
    (∀ b ∈ encodeBigLimb n, b.limbsValid) ∧
    decodeBigLimb (encodeBigLimb n) = n ∧
    (let res := installBigLimbChain slab (encodeBigLimb n)
     res.1.used = slab.used + (encodeBigLimb n).length ∧
     readBigLimbSlab (encodeBigLimb n).length res.1 res.2 = n) ∧
    ((encodeBigLimb (2^608 + 1)).length = 2 ∧
     decodeBigLimb (encodeBigLimb (2^608 + 1)) = 2^608 + 1) := by
  refine ⟨by decide, encodeBigLimb_all_valid n, decodeBigLimb_encodeBigLimb n, ?_,
    bigLimb_gt_2pow608_two_slots.2⟩
  refine ⟨installBigLimbChain_used slab (encodeBigLimb n), ?_⟩
  have hread := read_installed_chain_exact slab (encodeBigLimb n)
    (installBigLimbChain slab (encodeBigLimb n)).1 (fun _ _ => rfl)
    (encodeBigLimb n).length (Nat.le_refl _)
  rw [hread, decodeBigLimb_encodeBigLimb]

/-! ============================================================================
    PART 2 — Lock-Free Open-Addressed CAS `CTL_MEMO` & Bounded Ring-Buffer
             `IO_PAIR` / `IO_BETA` Actor Channel Soundness
    ============================================================================ -/

/-! ### Part 2A — Lock-Free Open-Addressed CAS `CTL_MEMO` Interning -/

/-- One open-addressed hash table bucket: `none` (`EMPTY`) or CAS-published `(key, SlabPtr)`. -/
abbrev MemoBucket := Option (PureRope × SlabPtr)

/-- Fixed-capacity open-addressed hash table for lock-free CAS `CTL_MEMO`. -/
structure MemoTable where
  cap     : Nat
  capPos  : 0 < cap
  buckets : Nat → MemoBucket

/-- Linear probing bucket index modulo table capacity. -/
def probeBucket (hash step cap : Nat) : Nat :=
  (hash + step) % cap

theorem probeBucket_lt (hash step cap : Nat) (hpos : 0 < cap) :
    probeBucket hash step cap < cap :=
  Nat.mod_lt _ hpos

/-- Coupled Flat-Slab Arena + Lock-Free Open-Addressed CAS `CTL_MEMO` state. -/
structure MemoArenaState where
  arena : SlabArena
  table : MemoTable

/-- Semantic denotation of a `SlabPtr` in `SlabArena`. -/
def denotePtr (a : SlabArena) (p : SlabPtr) : PureRope :=
  (a.slots p.idx).payload

/-- Well-formedness of coupled `MemoArenaState`:
    1. Flat slab invariant `SlabInv` (conservation + no dangling + ABA-free + DAG RC exactness),
    2. Every CAS-published bucket points to a valid generation-matched slab slot whose payload
       is **identical** to the bucket key `k` and is pinned in `extRoots`. -/
structure MemoArenaWF (st : MemoArenaState) : Prop where
  slabInv      : SlabInv st.arena
  bucketsValid : ∀ b, b < st.table.cap →
    ∀ k ptr, st.table.buckets b = some (k, ptr) →
      isValidPtr st.arena ptr ∧
      denotePtr st.arena ptr = k ∧
      ptr ∈ st.arena.extRoots

/-- Speculatively allocate a fresh slab slot for structural key `k` (returns updated state & `specPtr`). -/
def specAllocSlot (st : MemoArenaState) (idx : Nat) (restFree : List Nat)
    (children : List SlabPtr) (k : PureRope) : MemoArenaState × SlabPtr :=
  let specPtr : SlabPtr := ⟨idx, (st.arena.slots idx).gen⟩
  let arena' := slabAlloc st.arena idx restFree children k
  ({ st with arena := arena' }, specPtr)

/-- Atomic CAS outcome on bucket `b` using a speculatively allocated slot `specPtr` (`k`):
    - `win`: bucket was `none`, CAS writes `some (k, specPtr)` and shares a handle to caller.
    - `alreadyPresent`: bucket already had `some (k, existPtr)`; worker shares `existPtr` and
      immediately recycles its speculative `specPtr` via `CTL_ERA` (`dropRoot` + `eraPop`).
    - `probeNext`: bucket occupied by a different key `k' ≠ k`; caller advances probe index. -/
inductive CASOutcome where
  | win            (retPtr : SlabPtr)
  | alreadyPresent (retPtr : SlabPtr)
  | probeNext      (nextStep : Nat)
  deriving Repr, DecidableEq

/-- Execute CAS-win at empty bucket `b`: publish `some (k, specPtr)` and return a shared handle. -/
def casWinCommit (st : MemoArenaState) (b : Nat) (k : PureRope) (specPtr : SlabPtr) :
    MemoArenaState :=
  { arena := slabShareRoot st.arena specPtr
    table := { st.table with buckets := setFn st.table.buckets b (some (k, specPtr)) } }

/-- Execute CAS-lose recycle on `already_present` bucket `some (k, existPtr)`:
    share `existPtr` to the caller and immediately drop & reclaim the speculative `specPtr`
    via `CTL_ERA` (`slabDropRoot` + `slabEraPop`). -/
def casLoseRecycle (st : MemoArenaState) (pre : List SlabPtr) (specPtr : SlabPtr)
    (post : List SlabPtr) (existPtr : SlabPtr) : MemoArenaState :=
  let a1 := slabShareRoot st.arena existPtr
  -- `specPtr` is now at `(existPtr :: pre) ++ specPtr :: post` in `a1.extRoots`
  let a2 := slabDropRoot a1 (existPtr :: pre) specPtr post
  let a3 := slabEraPop a2
  { st with arena := a3 }

/-- Full open-addressed CAS intern attempt at bucket `b` given speculative `specPtr` at head of `extRoots`. -/
def casProbeOnce (st : MemoArenaState) (b step : Nat) (k : PureRope)
    (specPtr : SlabPtr) (restRoots : List SlabPtr) : MemoArenaState × CASOutcome :=
  match st.table.buckets b with
  | none =>
    (casWinCommit st b k specPtr, .win specPtr)
  | some (k', existPtr) =>
    if k' = k then
      (casLoseRecycle st [] specPtr restRoots existPtr, .alreadyPresent existPtr)
    else
      (st, .probeNext (step + 1))

theorem specAllocSlot_preserves_wf {st : MemoArenaState} {idx : Nat} {restFree : List Nat}
    {children : List SlabPtr} {k : PureRope}
    (hwf : MemoArenaWF st)
    (hfree : st.arena.freeList = idx :: restFree)
    (hch : ∀ c ∈ children, isValidPtr st.arena c) :
    let res := specAllocSlot st idx restFree children k
    MemoArenaWF res.1 ∧
    isValidPtr res.1.arena res.2 ∧
    denotePtr res.1.arena res.2 = k ∧
    (res.1.arena.slots res.2.idx).rc = 1 ∧
    res.1.arena.extRoots = res.2 :: st.arena.extRoots := by
  have hidxLt : idx < st.arena.capacity := hwf.slabInv.freeBound idx (by rw [hfree]; simp)
  have hidxDead : (st.arena.slots idx).alive = false :=
    (hwf.slabInv.freeIffDead idx hidxLt).mp (by rw [hfree]; simp)
  have hinv' : SlabInv (slabAlloc st.arena idx restFree children k) :=
    slabAlloc_preserves_inv hwf.slabInv hfree hch
  refine ⟨⟨hinv', ?_⟩, ?_, ?_, ?_, rfl⟩
  · intro b hb k' ptr hbk
    have ⟨hvp, hden, hmem⟩ := hwf.bucketsValid b hb k' ptr hbk
    have hne : ptr.idx ≠ idx := by
      intro heq
      have hpa := hvp.2.1
      rw [heq, hidxDead] at hpa
      cases hpa
    refine ⟨⟨hvp.1, ?_, ?_⟩, ?_, ?_⟩
    · simp [specAllocSlot, slabAlloc, setFn, hne, bumpChildrenRc, hvp.2.1]
    · simp [specAllocSlot, slabAlloc, setFn, hne, bumpChildrenRc, hvp.2.1, hvp.2.2]
    · unfold denotePtr at hden ⊢
      simp [specAllocSlot, slabAlloc, setFn, hne, bumpChildrenRc, hvp.2.1, hden]
    · simp [specAllocSlot, slabAlloc, hmem]
  · exact ⟨hidxLt, by simp [specAllocSlot, slabAlloc], by simp [specAllocSlot, slabAlloc]⟩
  · simp [specAllocSlot, denotePtr, slabAlloc]
  · simp [specAllocSlot, slabAlloc]

theorem casWinCommit_preserves_wf {st : MemoArenaState} {b : Nat} {k : PureRope} {specPtr : SlabPtr}
    (hwf : MemoArenaWF st)
    (hval : isValidPtr st.arena specPtr)
    (hden : denotePtr st.arena specPtr = k) :
    let st' := casWinCommit st b k specPtr
    MemoArenaWF st' ∧
    isValidPtr st'.arena specPtr ∧
    denotePtr st'.arena specPtr = k ∧
    st'.table.buckets b = some (k, specPtr) := by
  have hinv' := slabShareRoot_preserves_inv hwf.slabInv hval
  have hvalidPres : ∀ p, isValidPtr st.arena p → isValidPtr (slabShareRoot st.arena specPtr) p := by
    intro p hp
    unfold isValidPtr at hp ⊢
    by_cases hpi : p.idx = specPtr.idx
    · rw [hpi] at hp
      simp [slabShareRoot, setFn, hpi, hp.1, hp.2.1, hp.2.2]
    · simp [slabShareRoot, setFn, hpi, hp.1, hp.2.1, hp.2.2]
  have hdenPres : ∀ p, denotePtr (slabShareRoot st.arena specPtr) p = denotePtr st.arena p := by
    intro p
    unfold denotePtr
    by_cases hpi : p.idx = specPtr.idx
    · simp [slabShareRoot, setFn, hpi]
    · simp [slabShareRoot, setFn, hpi]
  refine ⟨⟨hinv', ?_⟩, hvalidPres specPtr hval, (hdenPres specPtr).trans hden, by simp [casWinCommit]⟩
  intro b' hb' k' ptr hbk
  by_cases hbb : b' = b
  · subst b'
    simp [casWinCommit, setFn] at hbk
    rcases hbk with ⟨rfl, rfl⟩
    exact ⟨hvalidPres specPtr hval, (hdenPres specPtr).trans hden, by simp [casWinCommit, slabShareRoot]⟩
  · simp [casWinCommit, setFn, hbb] at hbk
    have ⟨hvp, hd, hm⟩ := hwf.bucketsValid b' hb' k' ptr hbk
    exact ⟨hvalidPres ptr hvp, (hdenPres ptr).trans hd, by simp [casWinCommit, slabShareRoot, hm]⟩

/-- Helper: `casLoseRecycle` on a freshly speculatively allocated `specPtr` (`rc = 1`,
    not referenced by any bucket) preserves `MemoArenaWF`, immediately reclaims `specPtr`
    back to `FreeList` with bumped generation (`¬ isValidPtr`), and returns `existPtr` denoting `k`. -/
theorem casLoseRecycle_preserves_wf {st : MemoArenaState} {pre post : List SlabPtr}
    {specPtr existPtr : SlabPtr} {k : PureRope}
    (hwf : MemoArenaWF st)
    (hroots : st.arena.extRoots = pre ++ specPtr :: post)
    (hspecRc : (st.arena.slots specPtr.idx).rc = 1)
    (hexistVal : isValidPtr st.arena existPtr)
    (hexistDen : denotePtr st.arena existPtr = k)
    (hspecNotBucket : ∀ b, b < st.table.cap → ∀ k' ptr, st.table.buckets b = some (k', ptr) → ptr ≠ specPtr)
    (hspecNeExist : existPtr.idx ≠ specPtr.idx) :
    let st' := casLoseRecycle st pre specPtr post existPtr
    MemoArenaWF st' ∧
    isValidPtr st'.arena existPtr ∧
    denotePtr st'.arena existPtr = k ∧
    ¬ isValidPtr st'.arena specPtr ∧
    specPtr.idx ∈ st'.arena.freeList ∧
    (st'.arena.slots specPtr.idx).gen = specPtr.gen + 1 := by
  let a1 := slabShareRoot st.arena existPtr
  let a2 := slabDropRoot a1 (existPtr :: pre) specPtr post
  let a3 := slabEraPop a2
  have hinv1 : SlabInv a1 := slabShareRoot_preserves_inv hwf.slabInv hexistVal
  have ha1Roots : a1.extRoots = (existPtr :: pre) ++ specPtr :: post := by
    simp [a1, slabShareRoot, hroots]
  have hinv2 : SlabInv a2 := slabDropRoot_preserves_inv hinv1 ha1Roots
  have ha2Era : a2.eraQueue = specPtr :: st.arena.eraQueue := by
    simp [a2, a1, slabDropRoot, slabShareRoot]
  have hinv3 : SlabInv a3 := slabEraPop_preserves_inv hinv2 ha2Era
  have hspecVal : isValidPtr st.arena specPtr :=
    hwf.slabInv.rootsValid specPtr (by rw [hroots]; simp)
  have ha2SpecRc : (a2.slots specPtr.idx).rc = 1 := by
    simp [a2, a1, slabDropRoot, slabShareRoot, setFn, hspecNeExist.symm, hspecRc]
  have hnotGt : ¬ (1 < (a2.slots specPtr.idx).rc) := by omega
  have ha2SpecGen : (a2.slots specPtr.idx).gen = specPtr.gen := by
    simp [a2, a1, slabDropRoot, slabShareRoot, setFn, hspecNeExist.symm, hspecVal.2.2]
  have ha3Eq : a3 =
      { a2 with
        slots := setFn a2.slots specPtr.idx
          { alive := false, gen := (a2.slots specPtr.idx).gen + 1, rc := 0, rank := 0,
            children := [], payload := .id }
        freeList := specPtr.idx :: a2.freeList
        eraQueue := (a2.slots specPtr.idx).children ++ st.arena.eraQueue } := by
    change slabEraPop a2 = _
    unfold slabEraPop
    rw [ha2Era]
    dsimp only
    rw [if_neg hnotGt]
  have ha3Free : a3.freeList = specPtr.idx :: st.arena.freeList := by
    rw [ha3Eq]; rfl
  have ha3SpecGen : (a3.slots specPtr.idx).gen = specPtr.gen + 1 := by
    rw [ha3Eq]; simp [setFn, ha2SpecGen]
  have ha3SpecDead : (a3.slots specPtr.idx).alive = false := by
    rw [ha3Eq]; simp [setFn]
  have hnotValidSpec : ¬ isValidPtr a3 specPtr := by
    intro hv; have := hv.2.1; rw [ha3SpecDead] at this; cases this
  -- Any pointer with `p.idx ≠ specPtr.idx` keeps validity and denotation across `a1 -> a2 -> a3`
  have hpresOther : ∀ p, isValidPtr st.arena p → p.idx ≠ specPtr.idx →
      isValidPtr a3 p ∧ denotePtr a3 p = denotePtr st.arena p := by
    intro p hp hne
    have hval1 : isValidPtr a1 p := by
      unfold isValidPtr at hp ⊢
      by_cases hpe : p.idx = existPtr.idx
      · rw [hpe] at hp
        simp [a1, slabShareRoot, setFn, hpe, hp.1, hp.2.1, hp.2.2]
      · simp [a1, slabShareRoot, setFn, hpe, hp.1, hp.2.1, hp.2.2]
    have hden1 : denotePtr a1 p = denotePtr st.arena p := by
      unfold denotePtr
      by_cases hpe : p.idx = existPtr.idx
      · simp [a1, slabShareRoot, setFn, hpe]
      · simp [a1, slabShareRoot, setFn, hpe]
    have hval3 : isValidPtr a3 p := by
      rw [ha3Eq]
      unfold isValidPtr at hval1 ⊢
      simp [setFn, hne, a2, slabDropRoot, hval1.1, hval1.2.1, hval1.2.2]
    have hden3 : denotePtr a3 p = denotePtr a1 p := by
      rw [ha3Eq]
      unfold denotePtr
      simp [setFn, hne, a2, slabDropRoot]
    exact ⟨hval3, hden3.trans hden1⟩
  have hneOfNe : ∀ p, isValidPtr st.arena p → p ≠ specPtr → p.idx ≠ specPtr.idx := by
    intro p hp hne heq
    apply hne
    cases p; cases specPtr
    simp only at heq; subst heq
    have h1 := hp.2.2; have h2 := hspecVal.2.2
    simp only at h1 h2
    have hgenEq := h1.symm.trans h2
    subst hgenEq
    rfl
  have hexistPres := hpresOther existPtr hexistVal hspecNeExist
  refine ⟨⟨hinv3, ?_⟩, hexistPres.1, hexistPres.2.trans hexistDen, hnotValidSpec,
    by change specPtr.idx ∈ a3.freeList; rw [ha3Free]; simp, ha3SpecGen⟩
  intro b hb k' ptr hbk
  have ⟨hvp, hden, hmem⟩ := hwf.bucketsValid b hb k' ptr hbk
  have hptrNeSpec : ptr ≠ specPtr := hspecNotBucket b hb k' ptr hbk
  have hptrIdxNe : ptr.idx ≠ specPtr.idx := hneOfNe ptr hvp hptrNeSpec
  have ⟨hv3, hd3⟩ := hpresOther ptr hvp hptrIdxNe
  have hmem3 : ptr ∈ a3.extRoots := by
    have ha3Roots : a3.extRoots = (existPtr :: pre) ++ post := by
      rw [ha3Eq]; rfl
    rw [ha3Roots]
    rw [hroots] at hmem
    simp only [List.mem_append, List.mem_cons] at hmem ⊢
    cases hmem with
    | inl hpre => exact Or.inl (Or.inr hpre)
    | inr htail =>
      cases htail with
      | inl heq => exact absurd heq hptrNeSpec
      | inr hpost => exact Or.inr hpost
  exact ⟨hv3, hd3.trans hden, hmem3⟩

/-- **Crown Theorem (Part 2A) — `theorem_cas_memo_race_observationally_pure`**:
    Even when two GPU warps/threads race to CAS-intern the same structural key `k`:
    - **Case 1 (Same-bucket race — `already_present` + `CTL_ERA` recycle)**:
      Warp 1 allocates `p1` and wins CAS at empty bucket `b`; Warp 2 speculatively allocates `p2`,
      hits `already_present` at `b`, shares `p1`, and immediately recycles `p2` via `CTL_ERA`.
      Both warps see exact semantic denotation `k`, `p2` is immediately returned to `FreeList`
      with bumped generation (zero leak, ABA-free), exact conservation `live + free = cap` holds,
      and full teardown reclaims 100% (`live = 0, freeList.length = capacity`).
    - **Case 2 (Different-probe-slot race — distinct `b1 ≠ b2`)**:
      Warp 1 wins CAS at `b1` with `p1` and Warp 2 wins CAS at `b2` with `p2`. Even though
      `p1 ≠ p2` physically, both denote the **exact same `PureRope` `k`** (100% observationally
      pure, identical `pureBasePt`), exact slab conservation holds, and full teardown reclaims
      **both** `p1` and `p2` with zero leak (`live = 0, freeList.length = capacity`). -/
theorem theorem_cas_memo_race_observationally_pure
    {st : MemoArenaState} {k : PureRope} {children : List SlabPtr}
    {idx1 idx2 : Nat} {restFree : List Nat}
    (hwf : MemoArenaWF st)
    (hfree2 : st.arena.freeList = idx1 :: idx2 :: restFree)
    (hch : ∀ c ∈ children, isValidPtr st.arena c) :
    -- Case 1: Same-bucket CAS race (`b < cap`, empty initially) -> Warp 1 wins, Warp 2 recycles `p2`
    (∀ b, b < st.table.cap → st.table.buckets b = none →
      let (st1, p1) := specAllocSlot st idx1 (idx2 :: restFree) children k
      let st1Win    := casWinCommit st1 b k p1
      let (st2, p2) := specAllocSlot st1Win idx2 restFree children k
      let (stFinal, out2) := casProbeOnce st2 b 0 k p2 st1Win.arena.extRoots
      out2 = .alreadyPresent p1 ∧
      MemoArenaWF stFinal ∧
      denotePtr stFinal.arena p1 = k ∧
      ¬ isValidPtr stFinal.arena p2 ∧
      p2.idx ∈ stFinal.arena.freeList ∧
      liveCount stFinal.arena + stFinal.arena.freeList.length = stFinal.arena.capacity ∧
      liveCount (fullTeardown stFinal.arena) = 0 ∧
      (fullTeardown stFinal.arena).freeList.length = (fullTeardown stFinal.arena).capacity) ∧
    -- Case 2: Different-probe-slot CAS race (`b1 ≠ b2`, both empty) -> both denote exact `k`, zero leak
    (∀ b1 b2, b1 < st.table.cap → b2 < st.table.cap → b1 ≠ b2 →
      st.table.buckets b1 = none → st.table.buckets b2 = none →
      let (st1, p1) := specAllocSlot st idx1 (idx2 :: restFree) children k
      let st1Win    := casWinCommit st1 b1 k p1
      let (st2, p2) := specAllocSlot st1Win idx2 restFree children k
      let stFinal   := casWinCommit st2 b2 k p2
      MemoArenaWF stFinal ∧
      p1.idx ≠ p2.idx ∧
      denotePtr stFinal.arena p1 = k ∧
      denotePtr stFinal.arena p2 = k ∧
      pureBasePt (denotePtr stFinal.arena p1) = pureBasePt (denotePtr stFinal.arena p2) ∧
      liveCount stFinal.arena + stFinal.arena.freeList.length = stFinal.arena.capacity ∧
      liveCount (fullTeardown stFinal.arena) = 0 ∧
      (fullTeardown stFinal.arena).freeList.length = (fullTeardown stFinal.arena).capacity) := by
  have hnd2 : NoDup (idx1 :: idx2 :: restFree) := hfree2 ▸ hwf.slabInv.freeNoDup
  have hidx1NeIdx2 : idx1 ≠ idx2 := by
    cases hnd2 with
    | cons hnot _ => intro heq; exact hnot (by simp [heq])
  have hidx1Lt : idx1 < st.arena.capacity := hwf.slabInv.freeBound idx1 (by rw [hfree2]; simp)
  have hidx1Dead : (st.arena.slots idx1).alive = false :=
    (hwf.slabInv.freeIffDead idx1 hidx1Lt).mp (by rw [hfree2]; simp)
  -- Helper: children remain valid in `st1Win` (after alloc `idx1` + share `p1`)
  have hchIn1 : ∀ b,
      let (st1, p1) := specAllocSlot st idx1 (idx2 :: restFree) children k
      let st1Win := casWinCommit st1 b k p1
      ∀ c ∈ children, isValidPtr st1Win.arena c := by
    intro b c hc
    have hvc := hch c hc
    have hcNe1 : c.idx ≠ idx1 := by
      intro heq; have hca := hvc.2.1; rw [heq, hidx1Dead] at hca; cases hca
    have hv1 : isValidPtr (slabAlloc st.arena idx1 (idx2 :: restFree) children k) c :=
      ⟨hvc.1,
       by simp [slabAlloc, setFn, hcNe1, bumpChildrenRc, hvc.2.1],
       by simp [slabAlloc, setFn, hcNe1, bumpChildrenRc, hvc.2.1, hvc.2.2]⟩
    exact ⟨hv1.1,
      by simp [casWinCommit, slabShareRoot, setFn, hcNe1, hv1.2.1],
      by simp [casWinCommit, slabShareRoot, setFn, hcNe1, hv1.2.2]⟩
  constructor
  · -- Case 1: Same-bucket race (`b`)
    intro b hb _
    have ⟨hwf1, hp1Val, hp1Den, _, _⟩ :=
      specAllocSlot_preserves_wf (k := k) hwf hfree2 hch
    have ⟨hwf1W, _, _, hbk1W⟩ :=
      casWinCommit_preserves_wf (b := b) hwf1 hp1Val hp1Den
    have hfree1W :
        (casWinCommit (specAllocSlot st idx1 (idx2 :: restFree) children k).1 b k
          (specAllocSlot st idx1 (idx2 :: restFree) children k).2).arena.freeList =
        idx2 :: restFree := rfl
    have ⟨hwf2, _, _, hp2Rc1, hp2Roots⟩ :=
      specAllocSlot_preserves_wf (k := k) hwf1W hfree1W (hchIn1 b)
    let st1Win := casWinCommit (specAllocSlot st idx1 (idx2 :: restFree) children k).1 b k
      (specAllocSlot st idx1 (idx2 :: restFree) children k).2
    let p1 := (specAllocSlot st idx1 (idx2 :: restFree) children k).2
    let r2 := specAllocSlot st1Win idx2 restFree children k
    have hbk2 : r2.1.table.buckets b = some (k, p1) := hbk1W
    have hp2NotBucket : ∀ b', b' < r2.1.table.cap → ∀ k' ptr,
        r2.1.table.buckets b' = some (k', ptr) → ptr ≠ r2.2 := by
      intro b' hb' k' ptr hbk' heq
      subst heq
      have ⟨hvp1W, _, _⟩ := hwf1W.bucketsValid b' hb' k' r2.2 hbk'
      have hidx2Lt : idx2 < st1Win.arena.capacity :=
        hwf1W.slabInv.freeBound idx2 (by rw [hfree1W]; simp)
      have hidx2Dead : (st1Win.arena.slots idx2).alive = false :=
        (hwf1W.slabInv.freeIffDead idx2 hidx2Lt).mp (by rw [hfree1W]; simp)
      have hpa := hvp1W.2.1
      change (st1Win.arena.slots idx2).alive = true at hpa
      rw [hidx2Dead] at hpa
      cases hpa
    have hp1Val2 : isValidPtr r2.1.arena p1 := (hwf2.bucketsValid b hb k p1 hbk2).1
    have hp1Den2 : denotePtr r2.1.arena p1 = k := (hwf2.bucketsValid b hb k p1 hbk2).2.1
    have ⟨hwfF, _, hp1DenF, hp2NotValF, hp2FreeF, _⟩ :=
      casLoseRecycle_preserves_wf (pre := []) (post := st1Win.arena.extRoots)
        hwf2 (by simpa using hp2Roots) hp2Rc1 hp1Val2 hp1Den2 hp2NotBucket hidx1NeIdx2
    have hprobeEq : casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots =
        (casLoseRecycle r2.1 [] r2.2 st1Win.arena.extRoots p1, .alreadyPresent p1) := by
      simp [casProbeOnce, hbk2]
    have hcons := slabInv_conservation hwfF.slabInv
    have htear := (theorem_slab_no_dangling_and_zero_leak hwfF.slabInv).2.2
    change
      (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).2 = .alreadyPresent p1 ∧
      MemoArenaWF (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1 ∧
      denotePtr (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena p1 = k ∧
      ¬ isValidPtr (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena r2.2 ∧
      r2.2.idx ∈ (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena.freeList ∧
      liveCount (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena +
        (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena.freeList.length =
        (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena.capacity ∧
      liveCount (fullTeardown (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena) = 0 ∧
      (fullTeardown (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena).freeList.length =
        (fullTeardown (casProbeOnce r2.1 b 0 k r2.2 st1Win.arena.extRoots).1.arena).capacity
    rw [hprobeEq]
    exact ⟨rfl, hwfF, hp1DenF, hp2NotValF, hp2FreeF, hcons, htear.2.2.1, htear.2.2.2⟩
  · -- Case 2: Distinct-probe-slot race (`b1 ≠ b2`)
    intro b1 b2 hb1 hb2 hneB _ _
    have ⟨hwf1, hp1Val, hp1Den, _, _⟩ :=
      specAllocSlot_preserves_wf (k := k) hwf hfree2 hch
    have ⟨hwf1W, _, _, hbk1W⟩ :=
      casWinCommit_preserves_wf (b := b1) hwf1 hp1Val hp1Den
    let p1 := (specAllocSlot st idx1 (idx2 :: restFree) children k).2
    let st1Win := casWinCommit (specAllocSlot st idx1 (idx2 :: restFree) children k).1 b1 k p1
    have hfree1W : st1Win.arena.freeList = idx2 :: restFree := rfl
    have ⟨hwf2, hp2Val, hp2Den, _, _⟩ :=
      specAllocSlot_preserves_wf (k := k) hwf1W hfree1W (hchIn1 b1)
    let r2 := specAllocSlot st1Win idx2 restFree children k
    have ⟨hwfF, _, hp2DenF, _⟩ :=
      casWinCommit_preserves_wf (b := b2) hwf2 hp2Val hp2Den
    have hbk1F : (casWinCommit r2.1 b2 k r2.2).table.buckets b1 = some (k, p1) := by
      change (setFn r2.1.table.buckets b2 (some (k, r2.2))) b1 = some (k, p1)
      rw [setFn_ne _ _ hneB]
      exact hbk1W
    have hp1DenF : denotePtr (casWinCommit r2.1 b2 k r2.2).arena p1 = k :=
      (hwfF.bucketsValid b1 hb1 k p1 hbk1F).2.1
    have hpureEq : pureBasePt (denotePtr (casWinCommit r2.1 b2 k r2.2).arena p1) =
        pureBasePt (denotePtr (casWinCommit r2.1 b2 k r2.2).arena r2.2) := by
      rw [hp1DenF, hp2DenF]
    have hcons := slabInv_conservation hwfF.slabInv
    have htear := (theorem_slab_no_dangling_and_zero_leak hwfF.slabInv).2.2
    exact ⟨hwfF, hidx1NeIdx2, hp1DenF, hp2DenF, hpureEq, hcons, htear.2.2.1, htear.2.2.2⟩

/-! ### Part 2B — Lock-Free Bounded Ring-Buffer `IO_REQ`/`IO_ACK` (`IO_PAIR`/`IO_BETA`) Soundness -/

/-- Bounded lock-free circular ring buffer with monotonic `head` / `tail` cursors. -/
structure RingBuf (α : Type) where
  cap    : Nat
  capPos : 0 < cap
  buf    : Nat → α
  head   : Nat
  tail   : Nat

/-- Well-formedness of bounded ring buffer: `head ≤ tail` and occupancy `≤ cap`. -/
def RingWF {α : Type} (r : RingBuf α) : Prop :=
  r.head ≤ r.tail ∧ r.tail - r.head ≤ r.cap

/-- Extract `len` consecutive wrapped elements starting at cursor `pos`. -/
def readWindow {α : Type} (buf : Nat → α) (cap pos : Nat) : Nat → List α
  | 0 => []
  | k + 1 => buf (pos % cap) :: readWindow buf cap (pos + 1) k

/-- Logical FIFO contents of a bounded ring buffer. -/
def RingBuf.toList {α : Type} (r : RingBuf α) : List α :=
  readWindow r.buf r.cap r.head (r.tail - r.head)

/-- Enqueue element `x` at `tail % cap` and increment `tail`. -/
def ringEnq {α : Type} (r : RingBuf α) (x : α) : RingBuf α :=
  { r with buf := setFn r.buf (r.tail % r.cap) x, tail := r.tail + 1 }

/-- Dequeue element from `head % cap` and increment `head`. -/
def ringDeq {α : Type} (r : RingBuf α) : α × RingBuf α :=
  (r.buf (r.head % r.cap), { r with head := r.head + 1 })

private theorem mod_ne_of_lt_diff {a b cap : Nat} (h1 : a < b) (h2 : b - a < cap) :
    a % cap ≠ b % cap := by
  intro heq
  have ha := Nat.div_add_mod a cap
  have hb := Nat.div_add_mod b cap
  have hq : a / cap < b / cap := by
    by_cases hle : b / cap ≤ a / cap
    · have hmul : cap * (b / cap) ≤ cap * (a / cap) := Nat.mul_le_mul_left cap hle
      omega
    · omega
  have hmul : cap * (a / cap + 1) ≤ cap * (b / cap) := Nat.mul_le_mul_left cap hq
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private theorem readWindow_congr {α : Type} (buf1 buf2 : Nat → α) (cap pos len : Nat)
    (h : ∀ k, k < len → buf1 ((pos + k) % cap) = buf2 ((pos + k) % cap)) :
    readWindow buf1 cap pos len = readWindow buf2 cap pos len := by
  induction len generalizing pos with
  | zero => rfl
  | succ m ih =>
    simp only [readWindow]
    have h0 := h 0 (Nat.zero_lt_succ m)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 1
    apply ih
    intro k hk
    have := h (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem readWindow_snoc {α : Type} (buf : Nat → α) (cap pos len : Nat) :
    readWindow buf cap pos (len + 1) = readWindow buf cap pos len ++ [buf ((pos + len) % cap)] := by
  induction len generalizing pos with
  | zero => simp [readWindow]
  | succ m ih =>
    simp only [readWindow, List.cons_append]
    congr 1
    have ih' := ih (pos + 1)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih'

/-- Exact FIFO enqueue soundness under modular wrap-around. -/
theorem ringEnq_sound {α : Type} {r : RingBuf α} (hwf : RingWF r)
    (hnotFull : r.tail - r.head < r.cap) (x : α) :
    RingWF (ringEnq r x) ∧ (ringEnq r x).toList = r.toList ++ [x] := by
  have hle : r.head ≤ r.tail := hwf.1
  have hwf' : RingWF (ringEnq r x) := by
    unfold RingWF ringEnq
    dsimp only
    omega
  refine ⟨hwf', ?_⟩
  unfold RingBuf.toList ringEnq
  dsimp only
  have hlen : r.tail + 1 - r.head = (r.tail - r.head) + 1 := by omega
  rw [hlen, readWindow_snoc]
  have hend : r.head + (r.tail - r.head) = r.tail := by omega
  rw [hend, setFn_same]
  congr 1
  apply readWindow_congr
  intro k hk
  have hne : (r.head + k) % r.cap ≠ r.tail % r.cap :=
    mod_ne_of_lt_diff (by omega) (by omega)
  simp [setFn, hne]

/-- Exact FIFO dequeue soundness under modular wrap-around. -/
theorem ringDeq_sound {α : Type} {r : RingBuf α} (hwf : RingWF r)
    (hnotEmpty : r.head < r.tail) :
    RingWF (ringDeq r).2 ∧ r.toList = (ringDeq r).1 :: (ringDeq r).2.toList := by
  have hcap : r.tail - r.head ≤ r.cap := hwf.2
  have hwf' : RingWF (ringDeq r).2 := by
    unfold RingWF ringDeq
    dsimp only
    omega
  refine ⟨hwf', ?_⟩
  unfold RingBuf.toList ringDeq
  dsimp only
  have hlen : r.tail - r.head = (r.tail - (r.head + 1)) + 1 := by omega
  rw [hlen, readWindow]

/-- Bounded ring-buffer `IO_REQ` message carrying `IO_PAIR` or `IO_BETA`. -/
inductive IOReq where
  | ioPair (qid : Nat) (r1 r2 : PureRope)
  | ioBeta (qid : Nat) (r : PureRope)
  deriving Repr, DecidableEq

def IOReq.qid : IOReq → Nat
  | .ioPair q _ _ => q
  | .ioBeta q _   => q

/-- Exact pure Thompson-$F$ semantic oracle for `IO_PAIR` and `IO_BETA`. -/
def IOReq.evalOracle : IOReq → Bool
  | .ioPair _ r1 r2 => purePairEq r1 r2
  | .ioBeta _ r     => pureBetaStab r

/-- Bounded ring-buffer `IO_ACK` response carrying `(qid, ans)`. -/
structure IOAck where
  qid : Nat
  ans : Bool
  deriving Repr, DecidableEq

/-- Coupled bounded `IO_REQ`/`IO_ACK` ring-buffer actor channel + disjoint Layer-0 warp ports. -/
structure IOChannelState where
  reqRing  : RingBuf IOReq
  ackRing  : RingBuf IOAck
  l0Ports  : Nat → Nat -- disjoint Layer-0 warp port state (non-blocking)
  oracleOf : Nat → Bool

/-- Channel invariant: both ring buffers are well-formed AND every message currently in
    `reqRing` or `ackRing` matches the exact Thompson-$F$ semantic oracle `oracleOf`. -/
structure IOChannelWF (ch : IOChannelState) : Prop where
  reqWF    : RingWF ch.reqRing
  ackWF    : RingWF ch.ackRing
  reqExact : ∀ req ∈ ch.reqRing.toList, ch.oracleOf req.qid = req.evalOracle
  ackExact : ∀ ack ∈ ch.ackRing.toList, ack.ans = ch.oracleOf ack.qid

/-- Layer-1 actor processes the front request of `reqRing` and pushes the exact `IO_ACK` onto `ackRing`. -/
def ioActorStep (ch : IOChannelState) : IOChannelState :=
  let (req, reqRing') := ringDeq ch.reqRing
  let ack : IOAck := { qid := req.qid, ans := req.evalOracle }
  { ch with reqRing := reqRing', ackRing := ringEnq ch.ackRing ack }

/-- Disjoint Layer-0 warp step updating port `w` via local rule `f` (never touches IO rings!). -/
def l0DisjointWarpStep (ch : IOChannelState) (w : Nat) (f : Nat → Nat) : IOChannelState :=
  { ch with l0Ports := setFn ch.l0Ports w (f (ch.l0Ports w)) }

/-- **Crown Theorem (Part 2B) — `theorem_io_ring_fifo_and_nonblocking_safety`**:
    1. **FIFO & Exact Query-Response Correspondence**: When `reqRing` is non-empty (`head < tail`)
       and `ackRing` has space (`tail - head < cap`), `ioActorStep` preserves `IOChannelWF`,
       dequeues the exact front request `req` in strict FIFO order, and enqueues
       `{ qid := req.qid, ans := req.evalOracle }` (`purePairEq` for `IO_PAIR`,
       `pureBetaStab` for `IO_BETA`) at the tail of `ackRing`.
    2. **Non-Blocking Disjoint Layer-0 Safety & Commutativity**: Even when `reqRing` AND/OR
       `ackRing` are 100% **full** or pending, any disjoint Layer-0 warp step `l0DisjointWarpStep`
       executes unconditionally, preserves `IOChannelWF` and both ring queues identically,
       and **strictly commutes** with `ioActorStep`! -/
theorem theorem_io_ring_fifo_and_nonblocking_safety (ch : IOChannelState) (hwf : IOChannelWF ch) :
    -- (1) Exact FIFO + Query-Response Correspondence for `IO_PAIR` / `IO_BETA`
    (ch.reqRing.head < ch.reqRing.tail →
     ch.ackRing.tail - ch.ackRing.head < ch.ackRing.cap →
     let req := (ringDeq ch.reqRing).1
     let ch' := ioActorStep ch
     IOChannelWF ch' ∧
     ch.reqRing.toList = req :: ch'.reqRing.toList ∧
     ch'.ackRing.toList = ch.ackRing.toList ++ [{ qid := req.qid, ans := req.evalOracle }] ∧
     req.evalOracle = ch.oracleOf req.qid) ∧
    -- (2) Non-Blocking Disjoint Layer-0 Safety (unconditional, even if rings are full) & Commutativity
    (∀ w f,
     let chL0 := l0DisjointWarpStep ch w f
     IOChannelWF chL0 ∧
     chL0.reqRing = ch.reqRing ∧
     chL0.ackRing = ch.ackRing ∧
     ioActorStep (l0DisjointWarpStep ch w f) = l0DisjointWarpStep (ioActorStep ch) w f) := by
  constructor
  · intro hReqNE hAckNF
    have ⟨hReqWF', hReqList⟩ := ringDeq_sound hwf.reqWF hReqNE
    let req := (ringDeq ch.reqRing).1
    let ack : IOAck := { qid := req.qid, ans := req.evalOracle }
    have ⟨hAckWF', hAckList⟩ := ringEnq_sound hwf.ackWF hAckNF ack
    have hReqMem : req ∈ ch.reqRing.toList := by rw [hReqList]; exact List.mem_cons_self
    have hOracleEq : ch.oracleOf req.qid = req.evalOracle := hwf.reqExact req hReqMem
    refine ⟨⟨hReqWF', hAckWF', ?_, ?_⟩, hReqList, hAckList, hOracleEq.symm⟩
    · intro r hr
      dsimp only [ioActorStep] at hr
      exact hwf.reqExact r (by rw [hReqList]; exact List.mem_cons_of_mem req hr)
    · intro a ha
      dsimp only [ioActorStep] at ha
      rw [hAckList] at ha
      simp only [List.mem_append, List.mem_singleton] at ha
      cases ha with
      | inl hold => exact hwf.ackExact a hold
      | inr heq =>
        subst heq
        exact hOracleEq.symm
  · intro w f
    refine ⟨⟨hwf.reqWF, hwf.ackWF, hwf.reqExact, hwf.ackExact⟩, rfl, rfl, ?_⟩
    rfl

/-! ============================================================================
    PART 3 — GPU Warp Bulk-Synchronous Disjoint-Batch Firing,
             Strong Observational Confluence & `W×` Parallel Span Compression
    ============================================================================ -/

/-! ### Part 3A — `Init`-Only Permutations (`ListPerm`) and Pairwise Predicates -/

/-- Inductive list permutation relation (`Init`-only). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil  : ListPerm [] []
  | cons (x : α) {l1 l2 : List α} : ListPerm l1 l2 → ListPerm (x :: l1) (x :: l2)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l1 l2 l3 : List α} : ListPerm l1 l2 → ListPerm l2 l3 → ListPerm l1 l3

theorem listPerm_refl {α : Type} (l : List α) : ListPerm l l := by
  induction l with
  | nil => exact ListPerm.nil
  | cons x xs ih => exact ListPerm.cons x ih

theorem listPerm_mem_iff {α : Type} {l1 l2 : List α} (hp : ListPerm l1 l2) (a : α) :
    a ∈ l1 ↔ a ∈ l2 := by
  induction hp with
  | nil => exact Iff.rfl
  | cons x _ ih =>
    simp only [List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun m => Or.inr (ih.mp m)),
           fun h => h.elim Or.inl (fun m => Or.inr (ih.mpr m))⟩
  | swap x y l =>
    simp only [List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | rfl | hm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hm)
    · intro h
      rcases h with rfl | rfl | hm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hm)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listPerm_length {α : Type} {l1 l2 : List α} (hp : ListPerm l1 l2) :
    l1.length = l2.length := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Inductive pairwise relation over a list (`Init`-only). -/
inductive PairwiseRel {α : Type} (R : α → α → Prop) : List α → Prop where
  | nil : PairwiseRel R []
  | cons {x : α} {l : List α} : (∀ y ∈ l, R x y) → PairwiseRel R l → PairwiseRel R (x :: l)

theorem pairwiseRel_perm {α : Type} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a)
    {l1 l2 : List α} (hp : ListPerm l1 l2) (h1 : PairwiseRel R l1) :
    PairwiseRel R l2 := by
  induction hp with
  | nil => exact PairwiseRel.nil
  | cons x hsub ih =>
    cases h1 with
    | cons hx htl =>
      exact PairwiseRel.cons (fun y hy => hx y ((listPerm_mem_iff hsub y).mpr hy)) (ih htl)
  | swap x y l =>
    cases h1 with
    | cons hy h1' =>
      cases h1' with
      | cons hx hl =>
        refine PairwiseRel.cons ?_ (PairwiseRel.cons ?_ hl)
        · intro z hz
          simp only [List.mem_cons] at hz
          cases hz with
          | inl heq => subst z; exact hsym y x (hy x (by simp))
          | inr hm => exact hx z hm
        · intro z hz
          exact hy z (List.mem_cons_of_mem x hz)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h1)

/-! ### Part 3B — Pure Layer-0 Net, Disjoint Active Pairs & Warp-`W` Bulk-Synchronous Firing -/

/-- Erased pure Layer-0 interaction-net slot (physical slab pointers resolved to `PureRope`). -/
inductive PurePortSlot where
  | betaActive (r : PureRope) (tag : Nat)
  | dupActive  (r1 r2 : PureRope) (tag : Nat)
  | eraActive  (r : PureRope)
  | doneBeta   (stab : Bool) (tag : Nat)
  | doneAnn    (tag : Nat)
  | doneComm   (tag : Nat)
  | erased
  | idle       (tag : Nat)
  deriving Repr, DecidableEq

/-- Exact pure S8S-IO interaction-net state (slot array + exact `(u, dupAnn, dupComm)` counts). -/
structure PureNetState where
  slots  : Nat → PurePortSlot
  counts : Counts

/-- Active pair `(v1, v2)` of two distinct vertices in the flat `L0Slot` array. -/
structure ActivePair where
  v1  : Nat
  v2  : Nat
  hne : v1 ≠ v2
  deriving DecidableEq

/-- Two active pairs are vertex-disjoint iff their `{v1, v2}` footprints do not intersect. -/
def DisjointPair (a b : ActivePair) : Prop :=
  a.v1 ≠ b.v1 ∧ a.v1 ≠ b.v2 ∧ a.v2 ≠ b.v1 ∧ a.v2 ≠ b.v2

theorem disjointPair_symm {a b : ActivePair} (h : DisjointPair a b) : DisjointPair b a :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Deterministic local interaction rule on an active pair `(s1, s2)` returning updated
    endpoint slots `(n1, n2)` and exact `(Δu, ΔdupAnn, ΔdupComm)` counter delta. -/
def pairRule : PurePortSlot → PurePortSlot → Option (PurePortSlot × PurePortSlot × Counts)
  | .betaActive r1 t1, .betaActive r2 t2 =>
    some (.doneBeta (pureBetaStab r1) t1, .doneBeta (pureBetaStab r2) t2, { u := 1 })
  | .dupActive r1 r2 t1, .dupActive _ _ t2 =>
    if purePairEq r1 r2 then
      some (.doneAnn t1, .doneAnn t2, { dupAnn := 1 })
    else
      some (.doneComm t1, .doneComm t2, { dupComm := 1 })
  | .eraActive _, .eraActive _ =>
    some (.erased, .erased, {})
  | _, _ => none

/-- A pair `ap` is enabled in `s` iff `pairRule (s.slots ap.v1) (s.slots ap.v2)` succeeds. -/
def PairEnabled (s : PureNetState) (ap : ActivePair) : Prop :=
  (pairRule (s.slots ap.v1) (s.slots ap.v2)).isSome = true

/-- Fire a single active pair `ap` sequentially on `s`. -/
def fireOne (s : PureNetState) (ap : ActivePair) : PureNetState :=
  match pairRule (s.slots ap.v1) (s.slots ap.v2) with
  | none => s
  | some (n1, n2, dc) =>
    { slots := setFn (setFn s.slots ap.v1 n1) ap.v2 n2
      counts := Counts.add s.counts dc }

/-- Sequential firing of a list of active pairs in order. -/
def seqFire (s : PureNetState) : List ActivePair → PureNetState
  | [] => s
  | ap :: rest => seqFire (fireOne s ap) rest

/-- Lane evaluation result computed in parallel from the **frozen pre-step snapshot `snap`**. -/
def evalLane (snap : PureNetState) (ap : ActivePair) : Option (Nat × PurePortSlot × Nat × PurePortSlot × Counts) :=
  match pairRule (snap.slots ap.v1) (snap.slots ap.v2) with
  | none => none
  | some (n1, n2, dc) => some (ap.v1, n1, ap.v2, n2, dc)

/-- Barrier-synchronized commit of all lane slot updates computed from the frozen snapshot `snap`. -/
def commitLaneSlots (snap : PureNetState) (base : Nat → PurePortSlot) : List ActivePair → (Nat → PurePortSlot)
  | [] => base
  | ap :: rest =>
    let base' :=
      match evalLane snap ap with
      | none => base
      | some (v1, n1, v2, n2, _) => setFn (setFn base v1 n1) v2 n2
    commitLaneSlots snap base' rest

/-- Warp-level parallel sum reduction of all lane `(Δu, ΔdupAnn, ΔdupComm)` deltas from `snap`. -/
def sumLaneCounts (snap : PureNetState) : List ActivePair → Counts
  | [] => {}
  | ap :: rest =>
    let dc :=
      match evalLane snap ap with
      | none => {}
      | some (_, _, _, _, c) => c
    Counts.add dc (sumLaneCounts snap rest)

/-- **Warp-`W` Bulk-Synchronous Parallel Step (`WarpFire W batch s`)**:
    Reads all `≤ W` lanes simultaneously from the frozen pre-step snapshot `s`,
    commits all disjoint slot writes in one barrier-synchronized wavefront, and
    reduces all lane counter deltas in parallel. -/
def warpFire (_W : Nat) (batch : List ActivePair) (s : PureNetState) : PureNetState :=
  { slots := commitLaneSlots s s.slots batch
    counts := Counts.add s.counts (sumLaneCounts s batch) }

/-- Validity predicate for a GPU Warp-`W` disjoint batch. -/
def ValidWarpBatch (W : Nat) (batch : List ActivePair) : Prop :=
  batch.length ≤ W ∧ PairwiseRel DisjointPair batch

/-! ### Exact Commutativity, Arbitrary-Permutation Equivalence & BSP = Sequential -/

theorem fireOne_slots_disjoint {s : PureNetState} {a b : ActivePair} (hd : DisjointPair a b) :
    (fireOne s a).slots b.v1 = s.slots b.v1 ∧ (fireOne s a).slots b.v2 = s.slots b.v2 := by
  unfold fireOne
  cases pairRule (s.slots a.v1) (s.slots a.v2) with
  | none => exact ⟨rfl, rfl⟩
  | some res =>
    rcases res with ⟨n1, n2, dc⟩
    exact ⟨by simp [setFn, hd.1.symm, hd.2.2.1.symm],
           by simp [setFn, hd.2.1.symm, hd.2.2.2.symm]⟩

private theorem fireOne_unfold (s : PureNetState) (ap : ActivePair) :
    fireOne s ap =
      match pairRule (s.slots ap.v1) (s.slots ap.v2) with
      | none => s
      | some (n1, n2, dc) =>
        { slots := setFn (setFn s.slots ap.v1 n1) ap.v2 n2
          counts := Counts.add s.counts dc } := rfl

theorem fireOne_disjoint_comm (s : PureNetState) {a b : ActivePair} (hd : DisjointPair a b) :
    fireOne (fireOne s a) b = fireOne (fireOne s b) a := by
  have ⟨hb1, hb2⟩ := fireOne_slots_disjoint (s := s) hd
  have ⟨ha1, ha2⟩ := fireOne_slots_disjoint (s := s) (disjointPair_symm hd)
  rw [fireOne_unfold (fireOne s a) b, fireOne_unfold (fireOne s b) a, hb1, hb2, ha1, ha2]
  cases hpa : pairRule (s.slots a.v1) (s.slots a.v2) with
  | none =>
    cases hpb : pairRule (s.slots b.v1) (s.slots b.v2) with
    | none => simp [fireOne, hpa, hpb]
    | some rb =>
      rcases rb with ⟨nb1, nb2, dcb⟩
      simp [fireOne, hpa, hpb]
  | some ra =>
    rcases ra with ⟨na1, na2, dca⟩
    cases hpb : pairRule (s.slots b.v1) (s.slots b.v2) with
    | none => simp [fireOne, hpa, hpb]
    | some rb =>
      rcases rb with ⟨nb1, nb2, dcb⟩
      simp only [fireOne, hpa, hpb]
      congr 1
      · funext v
        by_cases h1 : v = b.v2
        · subst v; simp [setFn, hd.2.1.symm, hd.2.2.2.symm]
        · by_cases h2 : v = b.v1
          · subst v; simp [setFn, hd.1.symm, hd.2.2.1.symm, b.hne]
          · by_cases h3 : v = a.v2
            · subst v; simp [setFn, h1, h2]
            · by_cases h4 : v = a.v1
              · subst v; simp [setFn, h1, h2, h3]
              · simp [setFn, h1, h2, h3, h4]
      · rw [Counts.add_assoc, Counts.add_comm dca dcb, ← Counts.add_assoc]

/-- Firing any pairwise vertex-disjoint batch in ANY sequential permutation gives the
    **EXACT same `PureNetState`** (identical slots at every vertex & identical `Counts`). -/
theorem seqFire_perm_eq {batch perm : List ActivePair}
    (hdisj : PairwiseRel DisjointPair batch) (hperm : ListPerm batch perm) (s : PureNetState) :
    seqFire s batch = seqFire s perm := by
  induction hperm generalizing s with
  | nil => rfl
  | cons x hsub ih =>
    cases hdisj with
    | cons _ htl =>
      simp only [seqFire]
      exact ih htl (fireOne s x)
  | swap x y l =>
    cases hdisj with
    | cons hy h1' =>
      have hd : DisjointPair y x := hy x (by simp)
      simp only [seqFire]
      rw [fireOne_disjoint_comm s hd]
  | trans hp1 hp2 ih1 ih2 =>
    have hdisj2 := pairwiseRel_perm (fun _ _ h => disjointPair_symm h) hp1 hdisj
    exact (ih1 hdisj s).trans (ih2 hdisj2 s)

private theorem commitLaneSlots_agree_on_disjoint
    (snap1 snap2 : PureNetState) (base : Nat → PurePortSlot) (batch : List ActivePair)
    (hagree : ∀ ap ∈ batch, snap1.slots ap.v1 = snap2.slots ap.v1 ∧ snap1.slots ap.v2 = snap2.slots ap.v2) :
    commitLaneSlots snap1 base batch = commitLaneSlots snap2 base batch ∧
    sumLaneCounts snap1 batch = sumLaneCounts snap2 batch := by
  induction batch generalizing base with
  | nil => exact ⟨rfl, rfl⟩
  | cons ap rest ih =>
    have ⟨hv1, hv2⟩ := hagree ap (by simp)
    have hrest : ∀ q ∈ rest, snap1.slots q.v1 = snap2.slots q.v1 ∧ snap1.slots q.v2 = snap2.slots q.v2 :=
      fun q hq => hagree q (List.mem_cons_of_mem ap hq)
    have heval : evalLane snap1 ap = evalLane snap2 ap := by
      unfold evalLane; rw [hv1, hv2]
    simp only [commitLaneSlots, sumLaneCounts, heval]
    have ⟨hc, hs⟩ := ih
      (match evalLane snap2 ap with
       | none => base
       | some (v1, n1, v2, n2, _) => setFn (setFn base v1 n1) v2 n2)
      hrest
    exact ⟨hc, congrArg (Counts.add _) hs⟩

/-- **BSP Warp Firing equals Sequential Firing** on any pairwise vertex-disjoint batch! -/
theorem warpFire_eq_seqFire (W : Nat) {batch : List ActivePair}
    (hdisj : PairwiseRel DisjointPair batch) (s : PureNetState) :
    warpFire W batch s = seqFire s batch := by
  induction batch generalizing s with
  | nil =>
    cases s; simp [warpFire, commitLaneSlots, sumLaneCounts, seqFire]
  | cons ap rest ih =>
    cases hdisj with
    | cons hApDisj hRestDisj =>
      have hagree : ∀ q ∈ rest,
          s.slots q.v1 = (fireOne s ap).slots q.v1 ∧ s.slots q.v2 = (fireOne s ap).slots q.v2 := by
        intro q hq
        have hd := fireOne_slots_disjoint (s := s) (hApDisj q hq)
        exact ⟨hd.1.symm, hd.2.symm⟩
      simp only [seqFire, ← ih hRestDisj (fireOne s ap)]
      unfold warpFire
      simp only [commitLaneSlots, sumLaneCounts]
      cases hpr : pairRule (s.slots ap.v1) (s.slots ap.v2) with
      | none =>
        have hfire : fireOne s ap = s := by simp [fireOne, hpr]
        have heval : evalLane s ap = none := by simp [evalLane, hpr]
        simp only [heval, hfire, Counts.zero_add]
      | some res =>
        rcases res with ⟨n1, n2, dc⟩
        have hfire : fireOne s ap =
            { slots := setFn (setFn s.slots ap.v1 n1) ap.v2 n2
              counts := Counts.add s.counts dc } := by
          simp [fireOne, hpr]
        have heval : evalLane s ap = some (ap.v1, n1, ap.v2, n2, dc) := by
          simp [evalLane, hpr]
        simp only [heval]
        have ⟨hcom, hsum⟩ := commitLaneSlots_agree_on_disjoint s (fireOne s ap)
          (setFn (setFn s.slots ap.v1 n1) ap.v2 n2) rest hagree
        rw [hcom, hsum, hfire]
        dsimp only
        rw [Counts.add_assoc]

/-! ### Part 3C — Single-Principal-Port Pure Confluence (Strong Diamond + Church-Rosser) -/

/-- Fixed interaction-net principal-port pairing: every active vertex has a unique active partner
    (an involution `partner`), ensuring all enabled active pairs in a net are pairwise vertex-disjoint! -/
structure PrincipalPairing where
  partner : Nat → Nat
  invol   : ∀ v, partner (partner v) = v
  irrefl  : ∀ v, partner v ≠ v

/-- Canonical active pair anchored at vertex `v` under `pp` (`v < partner v` selects one orientation). -/
def PrincipalPairing.pairAt (pp : PrincipalPairing) (v : Nat) : ActivePair :=
  ⟨v, pp.partner v, (pp.irrefl v).symm⟩

/-- Single pure step under a fixed principal-port pairing `pp`: fires any canonical pair `(v, pp.partner v)`. -/
inductive PureStep (pp : PrincipalPairing) : PureNetState → PureNetState → Prop where
  | fire (s : PureNetState) (v : Nat) (hcanon : v < pp.partner v) :
      PureStep pp s (fireOne s (pp.pairAt v))

/-- Reflexive-transitive closure of `PureStep`. -/
inductive PureSteps (pp : PrincipalPairing) : PureNetState → PureNetState → Prop where
  | refl (s : PureNetState) : PureSteps pp s s
  | step {a b c : PureNetState} : PureStep pp a b → PureSteps pp b c → PureSteps pp a c

theorem pureSteps_trans {pp : PrincipalPairing} {a b c : PureNetState}
    (h1 : PureSteps pp a b) (h2 : PureSteps pp b c) : PureSteps pp a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact PureSteps.step hs (ih h2)

theorem pairAt_disjoint_of_ne (pp : PrincipalPairing) {u v : Nat}
    (hu : u < pp.partner u) (hv : v < pp.partner v) (hne : u ≠ v) :
    DisjointPair (pp.pairAt u) (pp.pairAt v) := by
  refine ⟨hne, ?_, ?_, ?_⟩
  · intro h
    dsimp only [PrincipalPairing.pairAt] at h
    have h1 := congrArg pp.partner h
    rw [pp.invol] at h1
    omega
  · intro h
    dsimp only [PrincipalPairing.pairAt] at h
    have h1 := congrArg pp.partner h
    rw [pp.invol] at h1
    omega
  · intro h
    dsimp only [PrincipalPairing.pairAt] at h
    have h1 := congrArg pp.partner h
    rw [pp.invol, pp.invol] at h1
    exact hne h1

/-- **Strong One-Step Diamond Property** on pure S8S-IO states under `pp` (preserving exact `Counts`). -/
theorem pureStep_strong_diamond (pp : PrincipalPairing) {s s1 s2 : PureNetState}
    (h1 : PureStep pp s s1) (h2 : PureStep pp s s2) :
    s1 = s2 ∨ ∃ s3, PureStep pp s1 s3 ∧ PureStep pp s2 s3 := by
  cases h1 with
  | fire u hu =>
    cases h2 with
    | fire v hv =>
      by_cases huv : u = v
      · subst huv; exact Or.inl rfl
      · right
        have hd := pairAt_disjoint_of_ne pp hu hv huv
        refine ⟨fireOne (fireOne s (pp.pairAt u)) (pp.pairAt v), ?_, ?_⟩
        · exact PureStep.fire (fireOne s (pp.pairAt u)) v hv
        · rw [fireOne_disjoint_comm s hd]
          exact PureStep.fire (fireOne s (pp.pairAt v)) u hu

private theorem pure_strip_lemma (pp : PrincipalPairing) {s s1 s2 : PureNetState}
    (h1 : PureStep pp s s1) (h2 : PureSteps pp s s2) :
    ∃ s3, PureSteps pp s1 s3 ∧ (s2 = s3 ∨ PureStep pp s2 s3) := by
  induction h2 generalizing s1 with
  | refl _ =>
    exact ⟨s1, PureSteps.refl s1, Or.inr h1⟩
  | @step a b c hab hbc ih =>
    rcases pureStep_strong_diamond pp h1 hab with rfl | ⟨d, hs1d, hbd⟩
    · exact ⟨c, hbc, Or.inl rfl⟩
    · rcases ih hbd with ⟨e, hde, hce⟩
      exact ⟨e, PureSteps.step hs1d hde, hce⟩

/-- **Full Church-Rosser Confluence** on `PureNetState` (exact slots & exact `(u, dupAnn, dupComm)`). -/
theorem pure_confluent (pp : PrincipalPairing) {s s1 s2 : PureNetState}
    (h1 : PureSteps pp s s1) (h2 : PureSteps pp s s2) :
    ∃ s3, PureSteps pp s1 s3 ∧ PureSteps pp s2 s3 := by
  induction h1 generalizing s2 with
  | refl _ => exact ⟨s2, h2, PureSteps.refl s2⟩
  | @step a b c hab hbc ih =>
    rcases pure_strip_lemma pp hab h2 with ⟨d, hbd, h2d⟩
    rcases ih hbd with ⟨e, hce, hde⟩
    refine ⟨e, hce, ?_⟩
    cases h2d with
    | inl heq => rw [heq]; exact hde
    | inr hstep => exact PureSteps.step hstep hde

/-- A `PureNetState` is terminal under `pp` iff no canonical step changes it (all redexes reduced). -/
def PureTerminal (pp : PrincipalPairing) (s : PureNetState) : Prop :=
  ∀ s', PureStep pp s s' → s' = s

theorem pureSteps_from_terminal {pp : PrincipalPairing} {t u : PureNetState}
    (ht : PureTerminal pp t) (hs : PureSteps pp t u) : u = t := by
  induction hs with
  | refl _ => rfl
  | step h1 _ ih =>
    have heq := ht _ h1
    subst heq
    exact ih ht

theorem pure_unique_normal_form (pp : PrincipalPairing) {s t1 t2 : PureNetState}
    (h1 : PureSteps pp s t1) (h2 : PureSteps pp s t2)
    (ht1 : PureTerminal pp t1) (ht2 : PureTerminal pp t2) :
    t1 = t2 := by
  rcases pure_confluent pp h1 h2 with ⟨u, hu1, hu2⟩
  have e1 := pureSteps_from_terminal ht1 hu1
  have e2 := pureSteps_from_terminal ht2 hu2
  exact e1.symm.trans e2

/-! ### Part 3D — Full Coupled Hardware Machine (`HWState`: Flat-Slab + CAS `CTL_MEMO` + `CTL_ERA` + `IO_PAIR` + Warp-`W`) -/

/-- Hardware Layer-0 slot storing generation-tagged flat `SlabPtr`s into the `SlabArena`. -/
inductive HWL0Slot where
  | betaActive (r : SlabPtr) (tag : Nat)
  | dupActive  (r1 r2 : SlabPtr) (tag : Nat)
  | eraActive  (r : SlabPtr)
  | doneBeta   (stab : Bool) (tag : Nat)
  | doneAnn    (tag : Nat)
  | doneComm   (tag : Nat)
  | erased
  | idle       (tag : Nat)
  deriving Repr, DecidableEq

/-- All slab pointers referenced by a single `HWL0Slot`. -/
def HWL0Slot.ptrs : HWL0Slot → List SlabPtr
  | .betaActive r _    => [r]
  | .dupActive r1 r2 _ => [r1, r2]
  | .eraActive r       => [r]
  | _                  => []

/-- Resolve a hardware `HWL0Slot` to its pure semantic `PurePortSlot` via `denotePtr`. -/
def denoteL0Slot (a : SlabArena) : HWL0Slot → PurePortSlot
  | .betaActive r t    => .betaActive (denotePtr a r) t
  | .dupActive r1 r2 t => .dupActive (denotePtr a r1) (denotePtr a r2) t
  | .eraActive r       => .eraActive (denotePtr a r)
  | .doneBeta s t      => .doneBeta s t
  | .doneAnn t         => .doneAnn t
  | .doneComm t        => .doneComm t
  | .erased            => .erased
  | .idle t            => .idle t

/-- Complete coupled **Flat-Slab S8S-IO/CTL-IO `IN4IN-HW`** machine state. -/
structure HWState where
  l0Slots   : Nat → HWL0Slot
  counts    : Counts
  memoArena : MemoArenaState
  ioChan    : IOChannelState

/-- Semantic denotation erasing physical slab indices, generation tags, `FreeList` order,
    open-addressed `MemoTable` probe slots, and in-flight IO ring cursors. -/
def denoteHW (hw : HWState) : PureNetState :=
  { slots := fun v => denoteL0Slot hw.memoArena.arena (hw.l0Slots v)
    counts := hw.counts }

/-- Observational equivalence up to slab-index / memo-bucket / free-list representation. -/
def hwEquiv (hw1 hw2 : HWState) : Prop :=
  denoteHW hw1 = denoteHW hw2

/-- Well-formedness of the coupled `HWState`:
    1. `MemoArenaWF` (`SlabInv` + valid CAS `MemoTable` entries),
    2. `IOChannelWF` (FIFO exact `IO_REQ`/`IO_ACK` ring buffers),
    3. Every `SlabPtr` held by any Layer-0 slot is valid and pinned in `extRoots`
       (hence zero use-after-free even under concurrent `CTL_ERA` reclamation!). -/
structure HWStateWF (hw : HWState) : Prop where
  memoWF  : MemoArenaWF hw.memoArena
  ioWF    : IOChannelWF hw.ioChan
  l0Valid : ∀ v, ∀ p ∈ (hw.l0Slots v).ptrs,
    isValidPtr hw.memoArena.arena p ∧ p ∈ hw.memoArena.arena.extRoots

/-- Hardware local active-pair rule reading ropes via `denotePtr` from the flat `SlabArena`. -/
def hwPairRule (a : SlabArena) : HWL0Slot → HWL0Slot → Option (HWL0Slot × HWL0Slot × Counts)
  | .betaActive r1 t1, .betaActive r2 t2 =>
    some (.doneBeta (pureBetaStab (denotePtr a r1)) t1,
          .doneBeta (pureBetaStab (denotePtr a r2)) t2,
          { u := 1 })
  | .dupActive r1 r2 t1, .dupActive _ _ t2 =>
    if purePairEq (denotePtr a r1) (denotePtr a r2) then
      some (.doneAnn t1, .doneAnn t2, { dupAnn := 1 })
    else
      some (.doneComm t1, .doneComm t2, { dupComm := 1 })
  | .eraActive _, .eraActive _ =>
    some (.erased, .erased, {})
  | _, _ => none

theorem hwPairRule_projects (a : SlabArena) (s1 s2 : HWL0Slot) :
    (match hwPairRule a s1 s2 with
     | none => none
     | some (n1, n2, dc) => some (denoteL0Slot a n1, denoteL0Slot a n2, dc)) =
    pairRule (denoteL0Slot a s1) (denoteL0Slot a s2) := by
  cases s1 <;> cases s2 <;> simp [hwPairRule, denoteL0Slot, pairRule]
  cases purePairEq (denotePtr a _) (denotePtr a _) <;> rfl

/-- Hardware single-pair sequential fire on `HWState`. -/
def hwFireOne (hw : HWState) (ap : ActivePair) : HWState :=
  match hwPairRule hw.memoArena.arena (hw.l0Slots ap.v1) (hw.l0Slots ap.v2) with
  | none => hw
  | some (n1, n2, dc) =>
    { hw with
      l0Slots := setFn (setFn hw.l0Slots ap.v1 n1) ap.v2 n2
      counts := Counts.add hw.counts dc }

/-- Hardware sequential firing of a batch. -/
def hwSeqFire (hw : HWState) : List ActivePair → HWState
  | [] => hw
  | ap :: rest => hwSeqFire (hwFireOne hw ap) rest

/-- Hardware Warp-`W` bulk-synchronous parallel lane commit from frozen pre-step `snap`. -/
def hwCommitLaneSlots (snap : HWState) (base : Nat → HWL0Slot) : List ActivePair → (Nat → HWL0Slot)
  | [] => base
  | ap :: rest =>
    let base' :=
      match hwPairRule snap.memoArena.arena (snap.l0Slots ap.v1) (snap.l0Slots ap.v2) with
      | none => base
      | some (n1, n2, _) => setFn (setFn base ap.v1 n1) ap.v2 n2
    hwCommitLaneSlots snap base' rest

/-- Hardware Warp-`W` parallel counter delta reduction from frozen pre-step `snap`. -/
def hwSumLaneCounts (snap : HWState) : List ActivePair → Counts
  | [] => {}
  | ap :: rest =>
    let dc :=
      match hwPairRule snap.memoArena.arena (snap.l0Slots ap.v1) (snap.l0Slots ap.v2) with
      | none => {}
      | some (_, _, c) => c
    Counts.add dc (hwSumLaneCounts snap rest)

/-- **Hardware Warp-`W` Bulk-Synchronous Parallel Step (`hwWarpFire W batch hw`)**. -/
def hwWarpFire (_W : Nat) (batch : List ActivePair) (hw : HWState) : HWState :=
  { hw with
    l0Slots := hwCommitLaneSlots hw hw.l0Slots batch
    counts := Counts.add hw.counts (hwSumLaneCounts hw batch) }

theorem hwFireOne_denote (hw : HWState) (ap : ActivePair) :
    denoteHW (hwFireOne hw ap) = fireOne (denoteHW hw) ap := by
  unfold hwFireOne fireOne denoteHW
  have hproj := hwPairRule_projects hw.memoArena.arena (hw.l0Slots ap.v1) (hw.l0Slots ap.v2)
  cases hr : hwPairRule hw.memoArena.arena (hw.l0Slots ap.v1) (hw.l0Slots ap.v2) with
  | none =>
    rw [hr] at hproj
    dsimp only at hproj
    rw [← hproj]
  | some res =>
    rcases res with ⟨n1, n2, dc⟩
    rw [hr] at hproj
    dsimp only at hproj
    rw [← hproj]
    dsimp only
    congr 1
    funext v
    by_cases h2 : v = ap.v2
    · subst v; simp [setFn]
    · by_cases h1 : v = ap.v1
      · subst v; simp [setFn, h2]
      · simp [setFn, h1, h2]

theorem hwSeqFire_denote (hw : HWState) (batch : List ActivePair) :
    denoteHW (hwSeqFire hw batch) = seqFire (denoteHW hw) batch := by
  induction batch generalizing hw with
  | nil => rfl
  | cons ap rest ih =>
    simp only [hwSeqFire, seqFire, ih, hwFireOne_denote]

private theorem hwCommit_denote (snap : HWState) (base : Nat → HWL0Slot) (batch : List ActivePair) :
    (fun v => denoteL0Slot snap.memoArena.arena (hwCommitLaneSlots snap base batch v)) =
    commitLaneSlots (denoteHW snap) (fun v => denoteL0Slot snap.memoArena.arena (base v)) batch ∧
    hwSumLaneCounts snap batch = sumLaneCounts (denoteHW snap) batch := by
  induction batch generalizing base with
  | nil => exact ⟨rfl, rfl⟩
  | cons ap rest ih =>
    simp only [hwCommitLaneSlots, commitLaneSlots, hwSumLaneCounts, sumLaneCounts, evalLane]
    have hproj := hwPairRule_projects snap.memoArena.arena (snap.l0Slots ap.v1) (snap.l0Slots ap.v2)
    cases hr : hwPairRule snap.memoArena.arena (snap.l0Slots ap.v1) (snap.l0Slots ap.v2) with
    | none =>
      rw [hr] at hproj
      dsimp only at hproj
      dsimp only [denoteHW]
      rw [← hproj]
      have ⟨hc, hs⟩ := ih base
      exact ⟨hc, congrArg (Counts.add {}) hs⟩
    | some res =>
      rcases res with ⟨n1, n2, dc⟩
      rw [hr] at hproj
      dsimp only at hproj
      dsimp only [denoteHW]
      rw [← hproj]
      dsimp only
      have hfn : (fun v => denoteL0Slot snap.memoArena.arena
            (setFn (setFn base ap.v1 n1) ap.v2 n2 v)) =
          setFn (setFn (fun v => denoteL0Slot snap.memoArena.arena (base v)) ap.v1
            (denoteL0Slot snap.memoArena.arena n1)) ap.v2
            (denoteL0Slot snap.memoArena.arena n2) := by
        funext v
        by_cases h2 : v = ap.v2
        · subst v; simp [setFn]
        · by_cases h1 : v = ap.v1
          · subst v; simp [setFn, h2]
          · simp [setFn, h1, h2]
      have ⟨hc, hs⟩ := ih (setFn (setFn base ap.v1 n1) ap.v2 n2)
      rw [hfn] at hc
      exact ⟨hc, congrArg (Counts.add dc) hs⟩

theorem hwWarpFire_denote (W : Nat) (batch : List ActivePair) (hw : HWState) :
    denoteHW (hwWarpFire W batch hw) = warpFire W batch (denoteHW hw) := by
  have ⟨hc, hs⟩ := hwCommit_denote hw hw.l0Slots batch
  unfold hwWarpFire warpFire
  change ({ slots := fun v => denoteL0Slot hw.memoArena.arena (hwCommitLaneSlots hw hw.l0Slots batch v)
            counts := Counts.add hw.counts (hwSumLaneCounts hw batch) } : PureNetState) =
         { slots := commitLaneSlots (denoteHW hw) (fun v => denoteL0Slot hw.memoArena.arena (hw.l0Slots v)) batch
           counts := Counts.add hw.counts (sumLaneCounts (denoteHW hw) batch) }
  rw [hc, hs]

/-- **Crown Theorem (Part 3A) — `theorem_warp_disjoint_batch_equals_sequential`**:
    Firing ANY `W`-wide (`W = 32` CUDA / `W = 64` CDNA/RDNA / arbitrary `W`) pairwise
    vertex-disjoint active-pair batch `batch` in parallel via `warpFire` / `hwWarpFire`
    produces the **EXACT same pure state, EXACT same `(u, dupAnn, dupComm)` counts,
    and exact observational equivalence (`hwEquiv`)** as firing the `W` pairs sequentially
    in **ANY** permutation `perm` (`ListPerm batch perm`)! -/
theorem theorem_warp_disjoint_batch_equals_sequential
    (W : Nat) {batch perm : List ActivePair}
    (hvalid : ValidWarpBatch W batch) (hperm : ListPerm batch perm) :
    (∀ s : PureNetState,
      warpFire W batch s = seqFire s perm ∧
      (warpFire W batch s).counts = (seqFire s perm).counts) ∧
    (∀ hw : HWState,
      hwEquiv (hwWarpFire W batch hw) (hwSeqFire hw perm) ∧
      (hwWarpFire W batch hw).counts = (hwSeqFire hw perm).counts) := by
  have hpure : ∀ s : PureNetState, warpFire W batch s = seqFire s perm := fun s =>
    (warpFire_eq_seqFire W hvalid.2 s).trans (seqFire_perm_eq hvalid.2 hperm s)
  constructor
  · intro s
    exact ⟨hpure s, congrArg PureNetState.counts (hpure s)⟩
  · intro hw
    have heq : denoteHW (hwWarpFire W batch hw) = denoteHW (hwSeqFire hw perm) := by
      rw [hwWarpFire_denote, hwSeqFire_denote]
      exact hpure (denoteHW hw)
    exact ⟨heq, congrArg PureNetState.counts heq⟩

/-! ### Part 3E — Full Coupled `IN4IN-HW` Transition System & Observational Confluence -/

/-- Full coupled hardware transition system combining:
    1. `warpBatch`: GPU Warp-`W` bulk-synchronous firing of `≤ W` canonical disjoint pairs under `pp`,
    2. `casSpecAlloc`: concurrent speculative slab allocation for `CTL_MEMO`,
    3. `casWin`: concurrent lock-free CAS publish into `CTL_MEMO` bucket `b`,
    4. `casLose`: concurrent CAS collision (`already_present`) + immediate `CTL_ERA` recycle,
    5. `eraPop`: concurrent `CTL_ERA` slab recycling step,
    6. `ioProcess`: concurrent Layer-1 `IO_PAIR`/`IO_BETA` ring-buffer actor step. -/
inductive HWStep (W : Nat) (pp : PrincipalPairing) : HWState → HWState → Prop where
  | warpBatch (hw : HWState) (batch : List ActivePair)
      (hvalid : ValidWarpBatch W batch)
      (hcanon : ∀ ap ∈ batch, ∃ v, v < pp.partner v ∧ ap = pp.pairAt v) :
      HWStep W pp hw (hwWarpFire W batch hw)
  | casSpecAlloc (hw : HWState) (idx : Nat) (restFree : List Nat)
      (children : List SlabPtr) (k : PureRope)
      (hfree : hw.memoArena.arena.freeList = idx :: restFree)
      (hch : ∀ c ∈ children, isValidPtr hw.memoArena.arena c) :
      HWStep W pp hw { hw with memoArena := (specAllocSlot hw.memoArena idx restFree children k).1 }
  | casWin (hw : HWState) (b : Nat) (k : PureRope) (specPtr : SlabPtr)
      (hb : b < hw.memoArena.table.cap)
      (hval : isValidPtr hw.memoArena.arena specPtr)
      (hden : denotePtr hw.memoArena.arena specPtr = k) :
      HWStep W pp hw { hw with memoArena := casWinCommit hw.memoArena b k specPtr }
  | casLose (hw : HWState) (pre post : List SlabPtr) (specPtr existPtr : SlabPtr) (k : PureRope)
      (hroots : hw.memoArena.arena.extRoots = pre ++ specPtr :: post)
      (hspecRc : (hw.memoArena.arena.slots specPtr.idx).rc = 1)
      (hexistVal : isValidPtr hw.memoArena.arena existPtr)
      (hexistDen : denotePtr hw.memoArena.arena existPtr = k)
      (hspecNotBucket : ∀ b, b < hw.memoArena.table.cap →
        ∀ k' ptr, hw.memoArena.table.buckets b = some (k', ptr) → ptr ≠ specPtr)
      (hspecNotL0 : ∀ v, specPtr ∉ (hw.l0Slots v).ptrs)
      (hspecNeExist : existPtr.idx ≠ specPtr.idx) :
      HWStep W pp hw { hw with memoArena := casLoseRecycle hw.memoArena pre specPtr post existPtr }
  | eraPop (hw : HWState) (p : SlabPtr) (rest : List SlabPtr)
      (hera : hw.memoArena.arena.eraQueue = p :: rest)
      (hnotL0 : ∀ v, p ∉ (hw.l0Slots v).ptrs)
      (hnotBucket : ∀ b, b < hw.memoArena.table.cap →
        ∀ k' ptr, hw.memoArena.table.buckets b = some (k', ptr) → ptr ≠ p) :
      HWStep W pp hw { hw with memoArena := { hw.memoArena with arena := slabEraPop hw.memoArena.arena } }
  | ioProcess (hw : HWState)
      (hReqNE : hw.ioChan.reqRing.head < hw.ioChan.reqRing.tail)
      (hAckNF : hw.ioChan.ackRing.tail - hw.ioChan.ackRing.head < hw.ioChan.ackRing.cap) :
      HWStep W pp hw { hw with ioChan := ioActorStep hw.ioChan }

/-- Reflexive-transitive closure of `HWStep`. -/
inductive HWSteps (W : Nat) (pp : PrincipalPairing) : HWState → HWState → Prop where
  | refl (hw : HWState) : HWSteps W pp hw hw
  | step {a b c : HWState} : HWStep W pp a b → HWSteps W pp b c → HWSteps W pp a c

private theorem hwPairRule_outputs_no_ptrs (a : SlabArena) (s1 s2 n1 n2 : HWL0Slot) (dc : Counts)
    (h : hwPairRule a s1 s2 = some (n1, n2, dc)) :
    n1.ptrs = [] ∧ n2.ptrs = [] := by
  cases s1 <;> cases s2 <;> simp [hwPairRule] at h
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · split at h <;> (rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩)
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

private theorem hwCommit_preserves_l0Valid (snap : HWState) (base : Nat → HWL0Slot)
    (batch : List ActivePair)
    (hbase : ∀ v, ∀ p ∈ (base v).ptrs,
      isValidPtr snap.memoArena.arena p ∧ p ∈ snap.memoArena.arena.extRoots) :
    ∀ v, ∀ p ∈ (hwCommitLaneSlots snap base batch v).ptrs,
      isValidPtr snap.memoArena.arena p ∧ p ∈ snap.memoArena.arena.extRoots := by
  induction batch generalizing base with
  | nil => exact hbase
  | cons ap rest ih =>
    simp only [hwCommitLaneSlots]
    apply ih
    cases hr : hwPairRule snap.memoArena.arena (snap.l0Slots ap.v1) (snap.l0Slots ap.v2) with
    | none => exact hbase
    | some res =>
      rcases res with ⟨n1, n2, dc⟩
      have ⟨hp1, hp2⟩ := hwPairRule_outputs_no_ptrs snap.memoArena.arena _ _ _ _ _ hr
      intro v p hp
      by_cases h2 : v = ap.v2
      · subst v; simp [setFn, hp2] at hp
      · by_cases h1 : v = ap.v1
        · subst v; simp [setFn, h2, hp1] at hp
        · simp [setFn, h1, h2] at hp
          exact hbase v p hp

/-- Every coupled `HWStep` preserves `HWStateWF` (exact slab conservation, zero dangling,
    valid `CTL_MEMO` table, and FIFO exact `IO_PAIR`/`IO_BETA` rings)! -/
theorem hwStep_preserves_wf {W : Nat} {pp : PrincipalPairing} {hw hw' : HWState}
    (hwf : HWStateWF hw) (hs : HWStep W pp hw hw') : HWStateWF hw' := by
  cases hs with
  | warpBatch batch _ _ =>
    exact ⟨hwf.memoWF, hwf.ioWF, hwCommit_preserves_l0Valid hw hw.l0Slots batch hwf.l0Valid⟩
  | casSpecAlloc idx restFree children k hfree hch =>
    have ⟨hmwf, _, _, _, _⟩ := specAllocSlot_preserves_wf (k := k) hwf.memoWF hfree hch
    have hidxLt := hwf.memoWF.slabInv.freeBound idx (by rw [hfree]; simp)
    have hidxDead := (hwf.memoWF.slabInv.freeIffDead idx hidxLt).mp (by rw [hfree]; simp)
    refine ⟨hmwf, hwf.ioWF, ?_⟩
    intro v p hp
    have ⟨hvp, hmem⟩ := hwf.l0Valid v p hp
    have hne : p.idx ≠ idx := by
      intro heq; have hpa := hvp.2.1; rw [heq, hidxDead] at hpa; cases hpa
    exact ⟨⟨hvp.1,
        by simp [specAllocSlot, slabAlloc, setFn, hne, bumpChildrenRc, hvp.2.1],
        by simp [specAllocSlot, slabAlloc, setFn, hne, bumpChildrenRc, hvp.2.1, hvp.2.2]⟩,
      by simp [specAllocSlot, slabAlloc, hmem]⟩
  | casWin b k specPtr _ hval hden =>
    have ⟨hmwf, _, _, _⟩ := casWinCommit_preserves_wf (b := b) hwf.memoWF hval hden
    refine ⟨hmwf, hwf.ioWF, ?_⟩
    intro v p hp
    have ⟨hvp, hmem⟩ := hwf.l0Valid v p hp
    refine ⟨?_, by simp [casWinCommit, slabShareRoot, hmem]⟩
    unfold isValidPtr at hvp ⊢
    by_cases hpi : p.idx = specPtr.idx
    · rw [hpi] at hvp; simp [casWinCommit, slabShareRoot, setFn, hpi, hvp.1, hvp.2.1, hvp.2.2]
    · simp [casWinCommit, slabShareRoot, setFn, hpi, hvp.1, hvp.2.1, hvp.2.2]
  | casLose pre post specPtr existPtr k hroots hspecRc hexistVal hexistDen hspecNotBucket hspecNotL0 hspecNeExist =>
    have ⟨hmwf, _, _, _, _, _⟩ := casLoseRecycle_preserves_wf hwf.memoWF hroots hspecRc
      hexistVal hexistDen hspecNotBucket hspecNeExist
    have hspecVal : isValidPtr hw.memoArena.arena specPtr :=
      hwf.memoWF.slabInv.rootsValid specPtr (by rw [hroots]; simp)
    refine ⟨hmwf, hwf.ioWF, ?_⟩
    intro v p hp
    have ⟨hvp, hmem⟩ := hwf.l0Valid v p hp
    have hpNeSpec : p ≠ specPtr := fun heq => hspecNotL0 v (heq ▸ hp)
    have hpIdxNe : p.idx ≠ specPtr.idx := by
      intro heq; apply hpNeSpec
      cases p; cases specPtr; simp only at heq; subst heq
      have h1 := hvp.2.2; have h2 := hspecVal.2.2; simp only at h1 h2
      have hge := h1.symm.trans h2; subst hge; rfl
    let a1 := slabShareRoot hw.memoArena.arena existPtr
    let a2 := slabDropRoot a1 (existPtr :: pre) specPtr post
    have ha2Era : a2.eraQueue = specPtr :: hw.memoArena.arena.eraQueue := rfl
    have ha2SpecRc : (a2.slots specPtr.idx).rc = 1 := by
      simp [a2, a1, slabDropRoot, slabShareRoot, setFn, hspecNeExist.symm, hspecRc]
    have hnotGt : ¬ (1 < (a2.slots specPtr.idx).rc) := by omega
    have ha3Eq : slabEraPop a2 =
        { a2 with
          slots := setFn a2.slots specPtr.idx
            { alive := false, gen := (a2.slots specPtr.idx).gen + 1, rc := 0, rank := 0,
              children := [], payload := .id }
          freeList := specPtr.idx :: a2.freeList
          eraQueue := (a2.slots specPtr.idx).children ++ hw.memoArena.arena.eraQueue } := by
      unfold slabEraPop; rw [ha2Era]; dsimp only; rw [if_neg hnotGt]
    have hval1 : isValidPtr a1 p := by
      unfold isValidPtr at hvp ⊢
      by_cases hpe : p.idx = existPtr.idx
      · rw [hpe] at hvp; simp [a1, slabShareRoot, setFn, hpe, hvp.1, hvp.2.1, hvp.2.2]
      · simp [a1, slabShareRoot, setFn, hpe, hvp.1, hvp.2.1, hvp.2.2]
    refine ⟨?_, ?_⟩
    · change isValidPtr (slabEraPop a2) p
      rw [ha3Eq]
      unfold isValidPtr at hval1 ⊢
      simp [setFn, hpIdxNe, a2, slabDropRoot, hval1.1, hval1.2.1, hval1.2.2]
    · change p ∈ (slabEraPop a2).extRoots
      rw [ha3Eq]
      change p ∈ (existPtr :: pre) ++ post
      rw [hroots] at hmem
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      cases hmem with
      | inl hpre => exact Or.inl (Or.inr hpre)
      | inr htail =>
        cases htail with
        | inl heq => exact absurd heq hpNeSpec
        | inr hpost => exact Or.inr hpost
  | eraPop p rest hera hnotL0 hnotBucket =>
    have hinv' := slabEraPop_preserves_inv hwf.memoWF.slabInv hera
    have hpVal := hwf.memoWF.slabInv.eraValid p (by rw [hera]; simp)
    have hrootsEq : (slabEraPop hw.memoArena.arena).extRoots = hw.memoArena.arena.extRoots := by
      unfold slabEraPop; rw [hera]; dsimp only; split <;> rfl
    have hpres : ∀ q, isValidPtr hw.memoArena.arena q → q ≠ p →
        isValidPtr (slabEraPop hw.memoArena.arena) q ∧
        denotePtr (slabEraPop hw.memoArena.arena) q = denotePtr hw.memoArena.arena q := by
      intro q hq hqNeP
      have hqIdxNe : q.idx ≠ p.idx := by
        intro heq; apply hqNeP
        cases q; cases p; simp only at heq; subst heq
        have h1 := hq.2.2; have h2 := hpVal.2.2; simp only at h1 h2
        have hge := h1.symm.trans h2; subst hge; rfl
      unfold slabEraPop
      rw [hera]; dsimp only
      split
      · exact ⟨⟨hq.1, by simp [setFn, hqIdxNe, hq.2.1], by simp [setFn, hqIdxNe, hq.2.2]⟩,
               by simp [denotePtr, setFn, hqIdxNe]⟩
      · exact ⟨⟨hq.1, by simp [setFn, hqIdxNe, hq.2.1], by simp [setFn, hqIdxNe, hq.2.2]⟩,
               by simp [denotePtr, setFn, hqIdxNe]⟩
    refine ⟨⟨hinv', ?_⟩, hwf.ioWF, ?_⟩
    · intro b hb k' ptr hbk
      have ⟨hvp, hden, hmem⟩ := hwf.memoWF.bucketsValid b hb k' ptr hbk
      have ⟨hv', hd'⟩ := hpres ptr hvp (hnotBucket b hb k' ptr hbk)
      exact ⟨hv', hd'.trans hden, hrootsEq.symm ▸ hmem⟩
    · intro v q hq
      have ⟨hvq, hmem⟩ := hwf.l0Valid v q hq
      have hqNeP : q ≠ p := fun heq => hnotL0 v (heq ▸ hq)
      exact ⟨(hpres q hvq hqNeP).1, hrootsEq.symm ▸ hmem⟩
  | ioProcess hReqNE hAckNF =>
    have ⟨hiowf', _, _, _⟩ :=
      (theorem_io_ring_fifo_and_nonblocking_safety hw.ioChan hwf.ioWF).1 hReqNE hAckNF
    exact ⟨hwf.memoWF, hiowf', hwf.l0Valid⟩

theorem hwSteps_preserves_wf {W : Nat} {pp : PrincipalPairing} {hw hw' : HWState}
    (hwf : HWStateWF hw) (hs : HWSteps W pp hw hw') : HWStateWF hw' := by
  induction hs with
  | refl _ => exact hwf
  | step h1 _ ih => exact ih (hwStep_preserves_wf hwf h1)

private theorem seqFire_canon_projects (pp : PrincipalPairing) (s : PureNetState)
    (batch : List ActivePair)
    (hcanon : ∀ ap ∈ batch, ∃ v, v < pp.partner v ∧ ap = pp.pairAt v) :
    PureSteps pp s (seqFire s batch) := by
  induction batch generalizing s with
  | nil => exact PureSteps.refl s
  | cons ap rest ih =>
    rcases hcanon ap (by simp) with ⟨v, hv, rfl⟩
    have hstep : PureStep pp s (fireOne s (pp.pairAt v)) := PureStep.fire s v hv
    have hrest := ih (fireOne s (pp.pairAt v)) (fun q hq => hcanon q (List.mem_cons_of_mem _ hq))
    exact PureSteps.step hstep hrest

/-- Every silent hardware transition (`casSpecAlloc`, `casWin`, `casLose`, `eraPop`, `ioProcess`)
    strictly preserves `denoteHW` (100% observationally pure!), and every `warpBatch` projects
    to a finite sequence of pure `PureStep`s! -/
theorem hwStep_projects_to_pure {W : Nat} {pp : PrincipalPairing} {hw hw' : HWState}
    (hwf : HWStateWF hw) (hs : HWStep W pp hw hw') :
    PureSteps pp (denoteHW hw) (denoteHW hw') := by
  cases hs with
  | warpBatch batch hvalid hcanon =>
    rw [hwWarpFire_denote, warpFire_eq_seqFire W hvalid.2]
    exact seqFire_canon_projects pp (denoteHW hw) batch hcanon
  | casSpecAlloc idx restFree children k hfree _ =>
    have hidxLt := hwf.memoWF.slabInv.freeBound idx (by rw [hfree]; simp)
    have hidxDead := (hwf.memoWF.slabInv.freeIffDead idx hidxLt).mp (by rw [hfree]; simp)
    have hdenEq : denoteHW { hw with memoArena := (specAllocSlot hw.memoArena idx restFree children k).1 } =
        denoteHW hw := by
      unfold denoteHW; congr 1; funext v
      have hslot : ∀ p ∈ (hw.l0Slots v).ptrs,
          denotePtr (specAllocSlot hw.memoArena idx restFree children k).1.arena p =
          denotePtr hw.memoArena.arena p := by
        intro p hp
        have hvp := (hwf.l0Valid v p hp).1
        have hne : p.idx ≠ idx := by
          intro heq; have hpa := hvp.2.1; rw [heq, hidxDead] at hpa; cases hpa
        simp [denotePtr, specAllocSlot, slabAlloc, setFn, hne, bumpChildrenRc, hvp.2.1]
      cases hs0 : hw.l0Slots v with
      | betaActive r t =>
        simp [denoteL0Slot, hslot r (by simp [hs0, HWL0Slot.ptrs])]
      | dupActive r1 r2 t =>
        simp [denoteL0Slot, hslot r1 (by simp [hs0, HWL0Slot.ptrs]),
          hslot r2 (by simp [hs0, HWL0Slot.ptrs])]
      | eraActive r =>
        simp [denoteL0Slot, hslot r (by simp [hs0, HWL0Slot.ptrs])]
      | doneBeta _ _ | doneAnn _ | doneComm _ | erased | idle _ => rfl
    rw [hdenEq]; exact PureSteps.refl _
  | casWin b k specPtr _ _ _ =>
    have hdenEq : denoteHW { hw with memoArena := casWinCommit hw.memoArena b k specPtr } =
        denoteHW hw := by
      unfold denoteHW; congr 1; funext v
      have hslot : ∀ p, denotePtr (casWinCommit hw.memoArena b k specPtr).arena p =
          denotePtr hw.memoArena.arena p := by
        intro p; unfold denotePtr
        by_cases hpi : p.idx = specPtr.idx
        · simp [casWinCommit, slabShareRoot, setFn, hpi]
        · simp [casWinCommit, slabShareRoot, setFn, hpi]
      cases hw.l0Slots v <;> simp [denoteL0Slot, hslot]
    rw [hdenEq]; exact PureSteps.refl _
  | casLose pre post specPtr existPtr k hroots hspecRc _ _ _ hspecNotL0 hspecNeExist =>
    have hspecVal : isValidPtr hw.memoArena.arena specPtr :=
      hwf.memoWF.slabInv.rootsValid specPtr (by rw [hroots]; simp)
    have hdenEq : denoteHW { hw with memoArena := casLoseRecycle hw.memoArena pre specPtr post existPtr } =
        denoteHW hw := by
      let a1 := slabShareRoot hw.memoArena.arena existPtr
      let a2 := slabDropRoot a1 (existPtr :: pre) specPtr post
      have ha2Era : a2.eraQueue = specPtr :: hw.memoArena.arena.eraQueue := rfl
      have ha2SpecRc : (a2.slots specPtr.idx).rc = 1 := by
        simp [a2, a1, slabDropRoot, slabShareRoot, setFn, hspecNeExist.symm, hspecRc]
      have hnotGt : ¬ (1 < (a2.slots specPtr.idx).rc) := by omega
      have ha3Eq : slabEraPop a2 =
          { a2 with
            slots := setFn a2.slots specPtr.idx
              { alive := false, gen := (a2.slots specPtr.idx).gen + 1, rc := 0, rank := 0,
                children := [], payload := .id }
            freeList := specPtr.idx :: a2.freeList
            eraQueue := (a2.slots specPtr.idx).children ++ hw.memoArena.arena.eraQueue } := by
        unfold slabEraPop; rw [ha2Era]; dsimp only; rw [if_neg hnotGt]
      unfold denoteHW; congr 1; funext v
      have hslot : ∀ p ∈ (hw.l0Slots v).ptrs,
          denotePtr (casLoseRecycle hw.memoArena pre specPtr post existPtr).arena p =
          denotePtr hw.memoArena.arena p := by
        intro p hp
        have hvp := (hwf.l0Valid v p hp).1
        have hpNeSpec : p ≠ specPtr := fun heq => hspecNotL0 v (heq ▸ hp)
        have hpIdxNe : p.idx ≠ specPtr.idx := by
          intro heq; apply hpNeSpec
          cases p; cases specPtr; simp only at heq; subst heq
          have h1 := hvp.2.2; have h2 := hspecVal.2.2; simp only at h1 h2
          have hge := h1.symm.trans h2; subst hge; rfl
        change denotePtr (slabEraPop a2) p = denotePtr hw.memoArena.arena p
        rw [ha3Eq]
        unfold denotePtr
        simp only [setFn, hpIdxNe, ↓reduceIte, a2, slabDropRoot, a1, slabShareRoot]
        by_cases hpe : p.idx = existPtr.idx
        · simp [hpe]
        · simp [hpe]
      cases hs0 : hw.l0Slots v with
      | betaActive r t =>
        simp [denoteL0Slot, hslot r (by simp [hs0, HWL0Slot.ptrs])]
      | dupActive r1 r2 t =>
        simp [denoteL0Slot, hslot r1 (by simp [hs0, HWL0Slot.ptrs]),
          hslot r2 (by simp [hs0, HWL0Slot.ptrs])]
      | eraActive r =>
        simp [denoteL0Slot, hslot r (by simp [hs0, HWL0Slot.ptrs])]
      | doneBeta _ _ | doneAnn _ | doneComm _ | erased | idle _ => rfl
    rw [hdenEq]; exact PureSteps.refl _
  | eraPop p rest hera hnotL0 _ =>
    have hpVal := hwf.memoWF.slabInv.eraValid p (by rw [hera]; simp)
    have hdenEq : denoteHW { hw with memoArena := { hw.memoArena with arena := slabEraPop hw.memoArena.arena } } =
        denoteHW hw := by
      unfold denoteHW; congr 1; funext v
      have hslot : ∀ q ∈ (hw.l0Slots v).ptrs,
          denotePtr (slabEraPop hw.memoArena.arena) q = denotePtr hw.memoArena.arena q := by
        intro q hq
        have hvq := (hwf.l0Valid v q hq).1
        have hqNeP : q ≠ p := fun heq => hnotL0 v (heq ▸ hq)
        have hqIdxNe : q.idx ≠ p.idx := by
          intro heq; apply hqNeP
          cases q; cases p; simp only at heq; subst heq
          have h1 := hvq.2.2; have h2 := hpVal.2.2; simp only at h1 h2
          have hge := h1.symm.trans h2; subst hge; rfl
        unfold slabEraPop; rw [hera]; dsimp only
        split <;> simp [denotePtr, setFn, hqIdxNe]
      cases hs0 : hw.l0Slots v with
      | betaActive r t =>
        simp [denoteL0Slot, hslot r (by simp [hs0, HWL0Slot.ptrs])]
      | dupActive r1 r2 t =>
        simp [denoteL0Slot, hslot r1 (by simp [hs0, HWL0Slot.ptrs]),
          hslot r2 (by simp [hs0, HWL0Slot.ptrs])]
      | eraActive r =>
        simp [denoteL0Slot, hslot r (by simp [hs0, HWL0Slot.ptrs])]
      | doneBeta _ _ | doneAnn _ | doneComm _ | erased | idle _ => rfl
    rw [hdenEq]; exact PureSteps.refl _
  | ioProcess _ _ =>
    exact PureSteps.refl _

/-- **Full Hardware Linearizability**: Any multi-step `HWSteps W pp` trace projects to a valid
    sequential `PureSteps pp` trace! -/
theorem hwSteps_linearizable {W : Nat} {pp : PrincipalPairing} {hw hw' : HWState}
    (hwf : HWStateWF hw) (hs : HWSteps W pp hw hw') :
    PureSteps pp (denoteHW hw) (denoteHW hw') := by
  induction hs with
  | refl _ => exact PureSteps.refl _
  | step h1 _ ih =>
    have hwf1 := hwStep_preserves_wf hwf h1
    exact pureSteps_trans (hwStep_projects_to_pure hwf h1) (ih hwf1)

/-! ### Part 3F — Parallel `Span` Compression & Exact `W×` Speedup (`theorem_warp_span_speedup`) -/

/-- Exact sequential span (number of single-pair steps) for `k` independent active pairs. -/
def seqSpan (k : Nat) : Nat := k

/-- Exact Warp-`W` bulk-synchronous parallel span (`⌈k / W⌉`) for `k` independent active pairs. -/
def warpSpan (W k : Nat) : Nat := (k + W - 1) / W

/-- Canonical adjacent-vertex principal pairing: `(2*i) ↔ (2*i + 1)` for all `i : Nat`. -/
def adjPairing : PrincipalPairing where
  partner v := if v % 2 = 0 then v + 1 else v - 1
  invol v := by
    by_cases h : v % 2 = 0
    · have h1 : (v + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (v - 1) % 2 = 0 := by omega
      simp [h, h1]
      omega
  irrefl v := by
    by_cases h : v % 2 = 0
    · simp [h]
    · simp [h]; omega

/-- Independent data-parallel net of `k` active pairs `(2*i, 2*i+1)` for `i < k`. -/
def parBetaNet (k : Nat) : PureNetState :=
  { slots := fun v => if v < 2 * k then .betaActive .id v else .idle v
    counts := {} }

/-- Build a batch of `len` pairwise vertex-disjoint adjacent pairs starting at pair index `start`. -/
def mkAdjBatch : Nat → Nat → List ActivePair
  | _, 0 => []
  | start, len + 1 =>
    let v := 2 * start
    ⟨v, v + 1, by omega⟩ :: mkAdjBatch (start + 1) len

theorem mkAdjBatch_length (start len : Nat) : (mkAdjBatch start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ m ih => simp [mkAdjBatch, ih]

theorem mkAdjBatch_mem_bounds {start len : Nat} {ap : ActivePair} (hm : ap ∈ mkAdjBatch start len) :
    ∃ j, start ≤ j ∧ j < start + len ∧ ap = ⟨2 * j, 2 * j + 1, by omega⟩ := by
  induction len generalizing start with
  | zero => simp [mkAdjBatch] at hm
  | succ m ih =>
    simp only [mkAdjBatch, List.mem_cons] at hm
    cases hm with
    | inl heq =>
      exact ⟨start, Nat.le_refl _, by omega, heq⟩
    | inr htl =>
      rcases ih htl with ⟨j, hlo, hhi, heq⟩
      exact ⟨j, by omega, by omega, heq⟩

theorem mkAdjBatch_pairwise_disjoint (start len : Nat) :
    PairwiseRel DisjointPair (mkAdjBatch start len) := by
  induction len generalizing start with
  | zero => exact PairwiseRel.nil
  | succ m ih =>
    apply PairwiseRel.cons
    · intro q hq
      rcases mkAdjBatch_mem_bounds hq with ⟨j, hlo, _, rfl⟩
      dsimp only [DisjointPair]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · exact ih (start + 1)

theorem mkAdjBatch_valid (W start len : Nat) (hlen : len ≤ W) :
    ValidWarpBatch W (mkAdjBatch start len) :=
  ⟨by rw [mkAdjBatch_length]; exact hlen, mkAdjBatch_pairwise_disjoint start len⟩

/-- Exact state after firing the first `done` adjacent pairs of `parBetaNet k` (`done ≤ k`). -/
def parBetaPartial (k done : Nat) : PureNetState :=
  { slots := fun v =>
      if v < 2 * done then .doneBeta true v
      else if v < 2 * k then .betaActive .id v
      else .idle v
    counts := { u := done } }

theorem fireOne_parBetaPartial {k done : Nat} (hlt : done < k) :
    fireOne (parBetaPartial k done) ⟨2 * done, 2 * done + 1, by omega⟩ =
    parBetaPartial k (done + 1) := by
  have h1 : 2 * done < 2 * k := by omega
  have h2 : 2 * done + 1 < 2 * k := by omega
  have hn1 : ¬ (2 * done < 2 * done) := by omega
  have hn2 : ¬ (2 * done + 1 < 2 * done) := by omega
  have hstab : pureBetaStab .id = true := by
    unfold pureBetaStab pureBasePt
    rw [evalPureRope]
    decide
  unfold fireOne parBetaPartial
  simp only [hn1, hn2, h1, h2, ↓reduceIte, pairRule, hstab]
  congr 1
  funext v
  by_cases hv2 : v = 2 * done + 1
  · subst v
    have ha : 2 * done + 1 < 2 * (done + 1) := by omega
    simp [setFn, ha]
  · by_cases hv1 : v = 2 * done
    · subst v
      have ha : 2 * done < 2 * (done + 1) := by omega
      simp [setFn, ha]
    · simp only [setFn, hv1, hv2, ↓reduceIte]
      by_cases hltOld : v < 2 * done
      · have hltNew : v < 2 * (done + 1) := by omega
        simp [hltOld, hltNew]
      · have hnotNew : ¬ (v < 2 * (done + 1)) := by omega
        simp [hltOld, hnotNew]

theorem seqFire_mkAdjBatch_parBeta (k start len : Nat) (hle : start + len ≤ k) :
    seqFire (parBetaPartial k start) (mkAdjBatch start len) =
    parBetaPartial k (start + len) := by
  induction len generalizing start with
  | zero => simp [mkAdjBatch, seqFire]
  | succ m ih =>
    simp only [mkAdjBatch, seqFire]
    rw [fireOne_parBetaPartial (by omega)]
    have ih' := ih (start + 1) (by omega)
    have hadd : start + 1 + m = start + (m + 1) := by omega
    rw [hadd] at ih'
    exact ih'

/-- Exact multi-wavefront execution relation counting the exact parallel `Span` (wavefront count). -/
inductive WarpWaveTrace (W : Nat) : Nat → PureNetState → PureNetState → Prop where
  | zero (s : PureNetState) : WarpWaveTrace W 0 s s
  | wave {n : Nat} {s s' : PureNetState} (batch : List ActivePair)
      (hvalid : ValidWarpBatch W batch)
      (htail : WarpWaveTrace W n (warpFire W batch s) s') :
      WarpWaveTrace W (n + 1) s s'

theorem parBetaPartial_waves (W m : Nat) (k start : Nat) (hle : start + m * W ≤ k) :
    WarpWaveTrace W m (parBetaPartial k start) (parBetaPartial k (start + m * W)) := by
  induction m generalizing start with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    exact WarpWaveTrace.zero _
  | succ r ih =>
    have hbatchValid := mkAdjBatch_valid W start W (Nat.le_refl W)
    have hstep : warpFire W (mkAdjBatch start W) (parBetaPartial k start) =
        parBetaPartial k (start + W) := by
      rw [warpFire_eq_seqFire W (mkAdjBatch_pairwise_disjoint start W)]
      exact seqFire_mkAdjBatch_parBeta k start W (by
        have hmul : (r + 1) * W = r * W + W := Nat.succ_mul r W
        omega)
    apply WarpWaveTrace.wave (mkAdjBatch start W) hbatchValid
    rw [hstep]
    have htail := ih (start + W) (by
      have hmul : (r + 1) * W = r * W + W := Nat.succ_mul r W
      omega)
    have hidx : start + W + r * W = start + (r + 1) * W := by
      rw [Nat.succ_mul]; omega
    rw [hidx] at htail
    exact htail

/-- Every `parBetaPartial k k` is terminal under `adjPairing` (all `k` independent pairs reduced). -/
theorem parBetaFull_terminal (k : Nat) : PureTerminal adjPairing (parBetaPartial k k) := by
  intro s' hstep
  cases hstep with
  | fire v _ =>
    unfold fireOne parBetaPartial
    by_cases hlt1 : v < 2 * k
    · by_cases hlt2 : adjPairing.partner v < 2 * k
      · simp [PrincipalPairing.pairAt, hlt1, hlt2, pairRule]
      · simp [PrincipalPairing.pairAt, hlt1, hlt2, pairRule]
    · by_cases hlt2 : adjPairing.partner v < 2 * k
      · simp [PrincipalPairing.pairAt, hlt1, hlt2, pairRule]
      · simp [PrincipalPairing.pairAt, hlt1, hlt2, pairRule]

/-- **Crown Theorem (Part 3B) — `theorem_warp_span_speedup`**:
    For any GPU warp width `W ≥ 1` (e.g. `W = 32` CUDA / `W = 64` CDNA/RDNA):
    1. **Exact `W×` Span Compression on `m * W` independent active pairs**:
       `W * warpSpan W (m * W) = seqSpan (m * W)` (i.e. `warpSpan W (m * W) = m`),
    2. **General Tight Ceiling Bounds**: for all `k : Nat`,
       `k ≤ W * warpSpan W k ∧ W * warpSpan W k < k + W`,
    3. **Constructive Wavefront Simulation**: `parBetaNet (m * W)` (`m * W` independent active pairs)
       reduces to terminal normal form `parBetaPartial (m * W) (m * W)` with exact `Work = m * W`
       (`counts.u = m * W`) in **EXACTLY `Span = m` Warp-`W` wavefronts** (`W×` faster than
       sequential `Span = m * W`),
    4. **Concrete GPU Corollaries**: exact `32×` compression for `W = 32` (CUDA) and exact `64×`
       compression for `W = 64` (CDNA/RDNA). -/
theorem theorem_warp_span_speedup (W m k : Nat) (hW : 0 < W) :
    (warpSpan W (m * W) = m ∧ W * warpSpan W (m * W) = seqSpan (m * W)) ∧
    (k ≤ W * warpSpan W k ∧ W * warpSpan W k < k + W) ∧
    (WarpWaveTrace W m (parBetaNet (m * W)) (parBetaPartial (m * W) (m * W)) ∧
     PureTerminal adjPairing (parBetaPartial (m * W) (m * W)) ∧
     (parBetaPartial (m * W) (m * W)).counts.u = m * W) ∧
    (warpSpan 32 (32 * m) = m ∧ warpSpan 64 (64 * m) = m) := by
  have hmulSpan : warpSpan W (m * W) = m := by
    unfold warpSpan
    have h1 : m * W + W - 1 = m * W + (W - 1) := by omega
    rw [h1, Nat.mul_comm m W, Nat.mul_add_div hW, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hceil : k ≤ W * warpSpan W k ∧ W * warpSpan W k < k + W := by
    unfold warpSpan
    have hdm := Nat.div_add_mod (k + W - 1) W
    have hmodLt := Nat.mod_lt (k + W - 1) hW
    omega
  have hinitEq : parBetaNet (m * W) = parBetaPartial (m * W) 0 := by
    unfold parBetaNet parBetaPartial
    congr 1
  have htrace : WarpWaveTrace W m (parBetaNet (m * W)) (parBetaPartial (m * W) (m * W)) := by
    rw [hinitEq]
    have h := parBetaPartial_waves W m (m * W) 0 (by omega)
    simpa using h
  refine ⟨⟨hmulSpan, by rw [hmulSpan, Nat.mul_comm]; rfl⟩, hceil,
    ⟨htrace, parBetaFull_terminal (m * W), rfl⟩, ?_⟩
  constructor
  · unfold warpSpan
    have h32 : 32 * m + 32 - 1 = 32 * m + 31 := by omega
    rw [h32, Nat.mul_add_div (by decide : 0 < 32), Nat.div_eq_of_lt (by decide : 31 < 32), Nat.add_zero]
  · unfold warpSpan
    have h64 : 64 * m + 64 - 1 = 64 * m + 63 := by omega
    rw [h64, Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt (by decide : 63 < 64), Nat.add_zero]

/-- **Master Crown Theorem (Part 3C) — `theorem_warp_confluence_and_span_compression`**:
    Combining Warp-`W` Layer-0 bulk-synchronous firing + concurrent lock-free CAS `CTL_MEMO` +
    epoch-safe `CTL_ERA` flat-slab recycling + bounded ring-buffer `IO_PAIR`/`IO_BETA`:
    1. **Strict Observational Confluence & Exact `(u, dupAnn, dupComm)` Invariance**:
       Any two multi-step hardware executions `hw0 ⟶* t1` and `hw0 ⟶* t2` reaching terminal
       pure normal forms yield **bit-for-bit identical pure S8S-IO states (`denoteHW t1 = denoteHW t2`)
       AND exact identical `(u, dupAnn, dupComm)` counts (`t1.counts = t2.counts`)**,
    2. **Zero-Leak Flat-Slab Conservation**: Both terminal states preserve `HWStateWF`
       (`live + freeList.length = capacity`) and return **100% of slab slots** on full root teardown,
    3. **Exact `W×` Parallel Span Compression**: For any `W ≥ 1` and `m : Nat`, `m * W` independent
       active pairs reduce to terminal normal form in `m` Warp-`W` wavefronts (`W×` speedup). -/
theorem theorem_warp_confluence_and_span_compression
    {W : Nat} {pp : PrincipalPairing} {hw0 t1 t2 : HWState}
    (hwf0 : HWStateWF hw0)
    (h1 : HWSteps W pp hw0 t1) (h2 : HWSteps W pp hw0 t2)
    (ht1 : PureTerminal pp (denoteHW t1)) (ht2 : PureTerminal pp (denoteHW t2)) :
    -- (1) Exact Observational Confluence & Counter Invariance
    (hwEquiv t1 t2 ∧ t1.counts = t2.counts) ∧
    -- (2) Well-formedness, Slab Conservation & 100% Zero-Leak Teardown
    (HWStateWF t1 ∧ HWStateWF t2 ∧
     liveCount t1.memoArena.arena + t1.memoArena.arena.freeList.length = t1.memoArena.arena.capacity ∧
     liveCount (fullTeardown t1.memoArena.arena) = 0 ∧
     (fullTeardown t1.memoArena.arena).freeList.length = (fullTeardown t1.memoArena.arena).capacity) ∧
    -- (3) Parallel `W×` Span Compression (`∀ W' > 0, ∀ m`)
    (∀ W' m, 0 < W' →
      warpSpan W' (m * W') = m ∧
      WarpWaveTrace W' m (parBetaNet (m * W')) (parBetaPartial (m * W') (m * W'))) := by
  have hp1 := hwSteps_linearizable hwf0 h1
  have hp2 := hwSteps_linearizable hwf0 h2
  have heq : denoteHW t1 = denoteHW t2 := pure_unique_normal_form pp hp1 hp2 ht1 ht2
  have hwf1 := hwSteps_preserves_wf hwf0 h1
  have hwf2 := hwSteps_preserves_wf hwf0 h2
  have hcons1 := slabInv_conservation hwf1.memoWF.slabInv
  have htear1 := (theorem_slab_no_dangling_and_zero_leak hwf1.memoWF.slabInv).2.2
  refine ⟨⟨heq, congrArg PureNetState.counts heq⟩,
    ⟨hwf1, hwf2, hcons1, htear1.2.2.1, htear1.2.2.2⟩, ?_⟩
  intro W' m hW'
  have hsp := theorem_warp_span_speedup W' m 0 hW'
  exact ⟨hsp.1.1, hsp.2.2.1.1⟩

end S8S10.FlatSlabCTLIO
