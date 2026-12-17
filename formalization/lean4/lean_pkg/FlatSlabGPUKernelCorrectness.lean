/-!
# Sprint 36 — Track 36S (`Candidate 101` / `s8s10-cdd101`):
# Division V (Algorithmic Engineering):
# Flat-Slab GPU/ASIC Kernel Verification for `MatrixSLP` + `LeftSpineJump` + `DyadInt` Early-Exit
# (`FlatSlabGPUKernelCorrectness.lean`)

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO Mathlib, ZERO external imports,
- ZERO unfinished proofs, ZERO custom postulates, ZERO unchecked reduction;
  standard Lean 4 kernel foundations ONLY (`[propext, Classical.choice, Quot.sound]`,
  with 10+ pure definitional/decidable theorems using ZERO axioms).

Bridges Sprint `33E`'s online `O(log |D|)` `MatrixSLP`, Sprint `34K`'s Myers skew-binary
`LeftSpineJump` (`Fibonacci_500 ≤ 24` hops), and Sprint `35I`/`35H`'s `DyadInt` / `sh_∞`
early-exit rules directly to the fixed-width 64-byte flat-slab GPU/ASIC hardware memory
layout (`in4in_gpu_slab_rs v0.5/v0.6` & `in4in_cuda_v03`):

## Structure
- **Part 0 — Constructive `Nat`/`Int`/`log2Nat` & Fixed-Width Hardware Constants**
- **Part 1 — Exact 64-Byte Flat-Slab Hardware Slot Model (`SlabIdx`, `L1RopeSlot64`,
             `L1BitSlot64`, `L1BitAuxSlot64`, `LeftSpineJumpSlot`, `BigLimbSlot64`) &
             Zero-Overflow `HybridBitLen` Arbitrary-Precision Arithmetic (`> 10^{182}` bits)**
- **Part 2 — Exact Myers Skew-Binary `LeftSpineJump` Verification
             (`myers_skew_jump_invariant`, `left_spine_drop_front_olog_hops`,
             exact bit-for-bit suffix preservation, `Fibonacci_500` instantiation, &
             `MatrixSLP` Flat-Slab Bridge)**
- **Part 3 — Exact `lead0` Packed `u16`/`LEAD0_NONE` Metadata (`compose_lead0_sound`,
             `rev_lead0_sound`, `pow_lead0_sound`), Exact `sh_∞` Coboundary Propagation
             (`sh_inf_cat_add`, `sh_inf_rev_neg`, `sh_inf_pow_mul`), & Exact `DyadInt`
             Early-Exit `Beta`/`COMM` Soundness**
- **Part 4 — Zero-Leak Reference-Counting Slab Reclamation Theorem
             (`slab_rc_zero_leak_and_bounds_safety`)**
- **Part 5 — Unified Track 36S Master Theorem (`flat_slab_gpu_kernel_master`)**
-/

namespace S8S10.FlatSlabGPUKernelCorrectness

/-! ============================================================================
    PART 0 — Constructive `Nat`/`Int`/`log2Nat` & Fixed-Width Hardware Constants
    ============================================================================ -/

/-- Exact integer floor base-2 logarithm (`Init`-only). -/
def log2Nat (n : Nat) : Nat :=
  if _ : n < 2 then 0 else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by unfold log2Nat; simp
theorem log2Nat_one : log2Nat 1 = 0 := by unfold log2Nat; simp

theorem log2Nat_ge_two {n : Nat} (hn : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      intro hab
      by_cases ha : a < 2
      · have h0 : log2Nat a = 0 := by unfold log2Nat; simp [ha]
        rw [h0]; exact Nat.zero_le _
      · have hb : 2 ≤ b := by omega
        rw [log2Nat_ge_two (by omega : 2 ≤ a), log2Nat_ge_two hb]
        have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
        have hlt : b / 2 < b := by omega
        have hrec := ih (b / 2) hlt hdiv
        omega

theorem log2Nat_pow2 : ∀ k : Nat, log2Nat (2 ^ k) = k
  | 0 => by simp [log2Nat_one]
  | k + 1 => by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [log2Nat_ge_two hge]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel (2 ^ k) (by omega : 0 < 2)
      rw [hdiv, log2Nat_pow2 k]
      omega

theorem le_log2Nat_of_pow2_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ log2Nat n := by
  have hm := log2Nat_mono h
  rw [log2Nat_pow2] at hm
  exact hm

theorem log2Nat_lt_of_lt_pow2 : ∀ {k n : Nat}, n < 2 ^ (k + 1) → log2Nat n ≤ k
  | 0, n, h => by
    have hlt : n < 2 := by simpa using h
    unfold log2Nat; simp [hlt]
  | k + 1, n, h => by
    by_cases hn : n < 2
    · unfold log2Nat; simp [hn]
    · rw [log2Nat_ge_two (by omega)]
      have hdiv : n / 2 < 2 ^ (k + 1) := by
        rw [Nat.pow_succ] at h
        omega
      have ih := log2Nat_lt_of_lt_pow2 hdiv
      omega

theorem log2Nat_eq_of_bounds {k n : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    log2Nat n = k := by
  have h1 := le_log2Nat_of_pow2_le hlo
  have h2 := log2Nat_lt_of_lt_pow2 hhi
  omega

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  have h : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

theorem pow2_le_pow2 {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_strict_mono {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n := by
  have h1 : 2 ^ (m + 1) ≤ 2 ^ n := pow2_le_pow2 h
  have hpos : 0 < 2 ^ m := pow2_pos m
  rw [Nat.pow_succ] at h1
  omega

theorem pow2_lt_iff {m n : Nat} : 2 ^ m < 2 ^ n ↔ m < n := by
  constructor
  · intro hlt
    by_cases hle : n ≤ m
    · have hge := pow2_le_pow2 hle
      omega
    · omega
  · exact pow2_strict_mono

theorem pow2_sub_one_lt_iff {m n : Nat} :
    2 ^ m - 1 < 2 ^ n - 1 ↔ m < n := by
  have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  constructor
  · intro h
    exact pow2_lt_iff.mp (by omega)
  · intro h
    have hlt := pow2_strict_mono h
    omega

theorem pow2_sub_one_le_iff {m n : Nat} :
    2 ^ m - 1 ≤ 2 ^ n - 1 ↔ m ≤ n := by
  have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  constructor
  · intro h
    by_cases hgt : n < m
    · have hlt := pow2_strict_mono hgt
      omega
    · omega
  · intro h
    have hle := pow2_le_pow2 h
    omega

/-- Exact integer power of two `2^n : Int`. -/
def pow2Int (n : Nat) : Int := ((2 ^ n : Nat) : Int)

@[simp] theorem pow2Int_zero : pow2Int 0 = 1 := rfl

theorem pow2Int_succ (n : Nat) : pow2Int (n + 1) = pow2Int n * 2 := by
  unfold pow2Int
  rw [Nat.pow_succ, Int.natCast_mul]
  rfl

theorem pow2Int_add (a b : Nat) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  unfold pow2Int
  rw [Nat.pow_add, Int.natCast_mul]

theorem pow2Int_pos (n : Nat) : (0 : Int) < pow2Int n :=
  Int.natCast_pos.mpr (pow2_pos n)

theorem pow2Int_nonneg (n : Nat) : (0 : Int) ≤ pow2Int n := by
  have h := pow2Int_pos n
  omega

theorem int_mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * (c * (b * d)) := by rw [Int.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Int.mul_assoc a c (b * d)).symm

theorem int_mul_le_mul_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h1
  omega

theorem int_mul_lt_mul_right {a b c : Int} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  rw [Int.sub_mul] at h1
  omega

theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul : b * c < a * c := int_mul_lt_mul_right hlt hc
    omega

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul : b * c ≤ a * c := int_mul_le_mul_right hle (by omega)
    omega

theorem int_eq_of_mul_eq_mul_right {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h1 : a ≤ b := int_le_of_mul_le_mul_right hc (by omega)
  have h2 : b ≤ a := int_le_of_mul_le_mul_right hc (by omega)
  omega

/-- Exact hardware width constants matching `in4in_gpu_slab_rs v0.5/v0.6` & `in4in_cuda_v03`. -/
def U16_MAX_NAT : Nat := 65535
def U32_BASE : Nat := 2 ^ 32
def U64_BASE : Nat := 2 ^ 64
def LEAD0_NONE_U32 : UInt32 := UInt32.ofNat 4294967295 -- `0xFFFF_FFFF` (`u32::MAX`)

theorem u64_base_pos : 0 < U64_BASE := pow2_pos 64

theorem uint32_toNat_ofNat_lt {n : Nat} (hn : n < U32_BASE) :
    (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' hn

theorem uint64_toNat_ofNat_lt {n : Nat} (hn : n < U64_BASE) :
    (UInt64.ofNat n).toNat = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

/-! ============================================================================
    PART 1 — Exact 64-Byte Flat-Slab Hardware Slot Model & `HybridBitLen`
    ============================================================================ -/

/-- Fixed-width 32-bit flat-slab index (`u32`, 4 bytes, zero raw pointers). -/
structure SlabIdx where
  val : UInt32
  deriving DecidableEq, Repr

namespace SlabIdx

def ofNat (n : Nat) : SlabIdx := ⟨UInt32.ofNat n⟩
def toNat (i : SlabIdx) : Nat := i.val.toNat

/-- Immortal constant handles (`0, 1, 2`): ZERO atomics, ZERO slab allocation/deallocation. -/
def ROPE_ID : SlabIdx := ofNat 0
def ROPE_X0 : SlabIdx := ofNat 1
def ROPE_DEL0_FWD : SlabIdx := ofNat 2

def BIT_EMPTY : SlabIdx := ofNat 0
def BIT_ZERO : SlabIdx := ofNat 1
def BIT_ONE : SlabIdx := ofNat 2

def isImmortal (i : SlabIdx) : Bool := i.val.toNat < 3
def inBounds (cap : Nat) (i : SlabIdx) : Prop := i.val.toNat < cap

theorem toNat_lt_u32 (i : SlabIdx) : i.toNat < U32_BASE := i.val.toBitVec.isLt

theorem toNat_ofNat_lt {n : Nat} (hn : n < U32_BASE) : (ofNat n).toNat = n := by
  unfold ofNat toNat
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

end SlabIdx

/-! ### 1A. Exact `#[repr(C)]` Byte-Offset & 64-Byte Cache-Line Layout Specification -/

/-- A `#[repr(C)]` field descriptor with byte size and natural alignment. -/
structure FieldSpec where
  name  : String
  size  : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- Exact `#[repr(C)]` struct layout verifier: checks zero padding holes & computes total bytes. -/
def checkReprCLayoutAux : Nat → List FieldSpec → Bool × Nat
  | off, [] => (true, off)
  | off, f :: fs =>
      let aligned := f.align > 0 && off % f.align == 0
      let (restOk, tot) := checkReprCLayoutAux (off + f.size) fs
      (aligned && restOk, tot)

def reprCTotalBytes (fields : List FieldSpec) : Nat :=
  (checkReprCLayoutAux 0 fields).2

def reprCZeroPaddingAligned (fields : List FieldSpec) : Bool :=
  (checkReprCLayoutAux 0 fields).1

/-- Rope node kind (`0..5`, packed into bits `0..4` of `L1RopeSlot64.kindDepth`). -/
inductive RopeKind where
  | id     : RopeKind
  | bshift : RopeKind
  | lift   : RopeKind
  | rev    : RopeKind
  | cat    : RopeKind
  | pow    : RopeKind
  deriving DecidableEq, Repr

def RopeKind.toCode : RopeKind → Nat
  | .id     => 0
  | .bshift => 1
  | .lift   => 2
  | .rev    => 3
  | .cat    => 4
  | .pow    => 5

def RopeKind.fromCode (v : Nat) : RopeKind :=
  match v % 16 with
  | 1 => .bshift
  | 2 => .lift
  | 3 => .rev
  | 4 => .cat
  | 5 => .pow
  | _ => .id

theorem RopeKind.fromCode_toCode (k : RopeKind) : RopeKind.fromCode k.toCode = k := by
  cases k <;> rfl

/-- Exact 64-byte `L1RopeSlot64` (`#[repr(C)]`, 1 cache line, matching `in4in_gpu_slab_rs v0.5/v0.6`).
    Packs `lead0_pop` / `lead0_push` (`u16` each, `LEAD0_NONE = u32::MAX` overflow sentinel) into
    the spare 32-bit `mOrDOrLead0` (`Cat`/`Rev`/`Pow`) or `kOrExpLoOrLead0` (`Lift`) word with
    ZERO byte-width growth (`14 × 4B + 1 × 8B = 64B`). -/
structure L1RopeSlot64 where
  kindDepth       : UInt32  -- bits 0..4: RopeKind, bit 4: towardsB, bits 5..8: flags, bits 8..32: depth
  lhs             : SlabIdx -- left_idx (or next_free when rc == 0)
  rhs             : SlabIdx -- right_idx (0 if unused)
  mOrDOrLead0     : UInt32  -- m (BShift), d (Lift), or packed (pop0<<16)|push0 (Cat/Rev/Pow)
  kOrExpLoOrLead0 : UInt32  -- k (BShift), exp_lo (Pow), or packed (pop0<<16)|push0 (Lift)
  expHiOrUnf      : UInt32  -- exp_hi (Pow), or clamped unfolded_len
  bboxLo          : Int32   -- tropical bbox lower support bound `lo`
  bboxTs          : Int32   -- tropical bbox tail-shift threshold `ts`
  bboxSh          : Int32   -- tropical bbox asymptotic shift `sh_∞`
  rc              : UInt32  -- atomic reference count (`0` = free, `>= 1` = live)
  shortcutIdx     : SlabIdx -- write-once interior shortcut handle
  basePtIdx       : SlabIdx -- write-once coalesced base point handle
  memoHead        : SlabIdx -- head of ZEntrySlot chain
  memoBucket      : UInt32  -- bucket index in CTL_MEMO
  hash            : UInt64  -- deterministic 64-bit structural interning hash
  deriving DecidableEq, Repr

def l1RopeSlot64Fields : List FieldSpec :=
  [ ⟨"kindDepth", 4, 4⟩, ⟨"lhs", 4, 4⟩, ⟨"rhs", 4, 4⟩, ⟨"mOrDOrLead0", 4, 4⟩,
    ⟨"kOrExpLoOrLead0", 4, 4⟩, ⟨"expHiOrUnf", 4, 4⟩, ⟨"bboxLo", 4, 4⟩, ⟨"bboxTs", 4, 4⟩,
    ⟨"bboxSh", 4, 4⟩, ⟨"rc", 4, 4⟩, ⟨"shortcutIdx", 4, 4⟩, ⟨"basePtIdx", 4, 4⟩,
    ⟨"memoHead", 4, 4⟩, ⟨"memoBucket", 4, 4⟩, ⟨"hash", 8, 8⟩ ]

theorem l1RopeSlot64_byteSize_eq_64 :
    reprCTotalBytes l1RopeSlot64Fields = 64 ∧ reprCZeroPaddingAligned l1RopeSlot64Fields = true := by
  decide

/-- Exact bit-packing of `(kind, towardsB, depth)` into `L1RopeSlot64.kindDepth : UInt32`. -/
def packKindDepth (kind : RopeKind) (towardsB : Bool) (depth : Nat) : UInt32 :=
  UInt32.ofNat (kind.toCode + (if towardsB then 16 else 0) + (depth % (2 ^ 24)) * 256)

def unpackKind (kd : UInt32) : RopeKind := RopeKind.fromCode (kd.toNat % 16)
def unpackTowardsB (kd : UInt32) : Bool := (kd.toNat / 16) % 2 == 1
def unpackDepth (kd : UInt32) : Nat := kd.toNat / 256

theorem unpack_packKindDepth (kind : RopeKind) (towardsB : Bool) (depth : Nat)
    (hdepth : depth < 2 ^ 24) :
    unpackKind (packKindDepth kind towardsB depth) = kind ∧
    unpackTowardsB (packKindDepth kind towardsB depth) = towardsB ∧
    unpackDepth (packKindDepth kind towardsB depth) = depth := by
  have hk : kind.toCode < 16 := by cases kind <;> decide
  have hmod : depth % 2 ^ 24 = depth := Nat.mod_eq_of_lt hdepth
  have htbLt : (if towardsB then 16 else 0) ≤ 16 := by cases towardsB <;> simp
  have hlt : kind.toCode + (if towardsB then 16 else 0) + depth * 256 < U32_BASE := by
    unfold U32_BASE; omega
  have hval : (packKindDepth kind towardsB depth).toNat =
      kind.toCode + (if towardsB then 16 else 0) + depth * 256 := by
    unfold packKindDepth
    rw [hmod]
    change (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  refine ⟨?_, ?_, ?_⟩
  · unfold unpackKind
    rw [hval]
    have hrem : (kind.toCode + (if towardsB then 16 else 0) + depth * 256) % 16 = kind.toCode := by
      cases towardsB <;> simp <;> omega
    rw [hrem]
    exact RopeKind.fromCode_toCode kind
  · unfold unpackTowardsB
    rw [hval]
    cases towardsB
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h0 : (kind.toCode + depth * 256) / 16 % 2 = 0 := by omega
      simp [h0]
    · simp only [↓reduceIte]
      have h1 : (kind.toCode + 16 + depth * 256) / 16 % 2 = 1 := by omega
      simp [h1]
  · unfold unpackDepth
    rw [hval]
    cases towardsB <;> simp <;> omega

/-- Exact `u16` packing of `(pop0, push0)` with `LEAD0_NONE = u32::MAX` overflow sentinel
    (`layer1.rs:30-48`). -/
def packLead0 (pop0 push0 : Nat) : UInt32 :=
  if pop0 < U16_MAX_NAT ∧ push0 < U16_MAX_NAT then
    UInt32.ofNat (pop0 * 65536 + push0)
  else
    LEAD0_NONE_U32

def unpackLead0 (packed : UInt32) : Option (Nat × Nat) :=
  if packed == LEAD0_NONE_U32 then
    none
  else
    some (packed.toNat / 65536, packed.toNat % 65536)

theorem unpackLead0_none : unpackLead0 LEAD0_NONE_U32 = none := by
  unfold unpackLead0; simp

theorem packLead0_overflow {pop0 push0 : Nat}
    (hov : U16_MAX_NAT ≤ pop0 ∨ U16_MAX_NAT ≤ push0) :
    packLead0 pop0 push0 = LEAD0_NONE_U32 ∧ unpackLead0 (packLead0 pop0 push0) = none := by
  have hnot : ¬ (pop0 < U16_MAX_NAT ∧ push0 < U16_MAX_NAT) := by omega
  have hp : packLead0 pop0 push0 = LEAD0_NONE_U32 := by unfold packLead0; simp [hnot]
  exact ⟨hp, by rw [hp]; exact unpackLead0_none⟩

theorem unpackLead0_packLead0 {pop0 push0 : Nat}
    (hpop : pop0 < U16_MAX_NAT) (hpush : push0 < U16_MAX_NAT) :
    unpackLead0 (packLead0 pop0 push0) = some (pop0, push0) := by
  have hp : packLead0 pop0 push0 = UInt32.ofNat (pop0 * 65536 + push0) := by
    unfold packLead0; simp [hpop, hpush]
  have hlt : pop0 * 65536 + push0 < U32_BASE := by
    unfold U16_MAX_NAT at *; unfold U32_BASE; omega
  have htoNat : (UInt32.ofNat (pop0 * 65536 + push0)).toNat = pop0 * 65536 + push0 := by
    change (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  have hne : UInt32.ofNat (pop0 * 65536 + push0) ≠ LEAD0_NONE_U32 := by
    intro heq
    have h1 := congrArg UInt32.toNat heq
    rw [htoNat] at h1
    have hnone : LEAD0_NONE_U32.toNat = 4294967295 := by decide
    rw [hnone] at h1
    unfold U16_MAX_NAT at *
    omega
  rw [hp]
  unfold unpackLead0
  have hbeq : (UInt32.ofNat (pop0 * 65536 + push0) == LEAD0_NONE_U32) = false := by
    cases h : (UInt32.ofNat (pop0 * 65536 + push0) == LEAD0_NONE_U32)
    · rfl
    · exact False.elim (hne (beq_iff_eq.mp h))
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte, htoNat]
  unfold U16_MAX_NAT at *
  have hdiv : (pop0 * 65536 + push0) / 65536 = pop0 := by omega
  have hmod : (pop0 * 65536 + push0) % 65536 = push0 := by omega
  rw [hdiv, hmod]

/-- Exact 64-byte hot `L1BitSlot64` (`#[repr(C)]`, 1 cache line, `bits.rs:101-123`). -/
structure L1BitSlot64 where
  kindFlags : UInt32  -- bits 0..4: BitKind, bits 4..12: buf_len, bits 12..16: flags, bits 16..32: height
  rc        : UInt32  -- atomic RC (`0` = free, `>= 1` = live)
  leftIdx   : SlabIdx -- pred / left_idx (or next_free when rc == 0)
  rightIdx  : SlabIdx -- right_idx
  lenLo     : UInt64  -- inline u64/u128 low 64b OR BigLimbSlot idx when BIG_LEN flag set
  lenHi     : UInt64  -- inline u128 high 64b (0 when inline u64 or BIG_LEN)
  h1        : UInt64  -- Karp-Rabin hash 1 mod P1
  h2        : UInt64  -- Karp-Rabin hash 2 mod P2
  head64    : UInt64  -- first min(64, len) bits MSB-aligned
  valOrCnt  : UInt64  -- TailBuf val, inline Rep count, or BigLimbSlot count idx
  deriving DecidableEq, Repr

def l1BitSlot64Fields : List FieldSpec :=
  [ ⟨"kindFlags", 4, 4⟩, ⟨"rc", 4, 4⟩, ⟨"leftIdx", 4, 4⟩, ⟨"rightIdx", 4, 4⟩,
    ⟨"lenLo", 8, 8⟩, ⟨"lenHi", 8, 8⟩, ⟨"h1", 8, 8⟩, ⟨"h2", 8, 8⟩,
    ⟨"head64", 8, 8⟩, ⟨"valOrCnt", 8, 8⟩ ]

theorem l1BitSlot64_byteSize_eq_64 :
    reprCTotalBytes l1BitSlot64Fields = 64 ∧ reprCZeroPaddingAligned l1BitSlot64Fields = true := by
  decide

/-- Exact 64-byte cold `L1BitAuxSlot64` (`#[repr(C)]`, 1 cache line, `bits.rs:143-158`).
    Packs `left_depth : u16` into upper 16 bits of `bigMaskLeftDepth`. -/
structure L1BitAuxSlot64 where
  p1               : UInt64
  p2               : UInt64
  lz               : UInt64
  lo               : UInt64
  tz               : UInt64
  to_              : UInt64
  bigMaskLeftDepth : UInt32 -- bits 0..16: big_mask, bits 16..32: left_depth (u16)
  memoBucket       : UInt32
  uid              : UInt64
  deriving DecidableEq, Repr

def l1BitAuxSlot64Fields : List FieldSpec :=
  [ ⟨"p1", 8, 8⟩, ⟨"p2", 8, 8⟩, ⟨"lz", 8, 8⟩, ⟨"lo", 8, 8⟩, ⟨"tz", 8, 8⟩, ⟨"to", 8, 8⟩,
    ⟨"bigMaskLeftDepth", 4, 4⟩, ⟨"memoBucket", 4, 4⟩, ⟨"uid", 8, 8⟩ ]

theorem l1BitAuxSlot64_byteSize_eq_64 :
    reprCTotalBytes l1BitAuxSlot64Fields = 64 ∧ reprCZeroPaddingAligned l1BitAuxSlot64Fields = true := by
  decide

/-- Companion Myers skew-binary `LeftSpineJumpSlot` (`bits.rs:330-336`) paired with
    `pred = L1BitSlot64.leftIdx` and `leftDepth = L1BitAuxSlot64.left_depth`. -/
structure LeftSpineJumpSlot where
  state     : UInt32  -- 0 = unset, 1 = installing, 2 = trivial (step=1), 3 = merged jump ready
  pred      : SlabIdx -- immediate left-spine predecessor (`leftIdx`)
  jump      : SlabIdx -- Myers skew-binary jump target (`tgt_idx`)
  rsIdx     : SlabIdx -- owned `+1 RC` concatenated right-suffix (`expand(u) = expand(jump) ++ expand(rs)`)
  jumpSteps : UInt32  -- exact left-spine edges skipped (`1, 3, 7, 15, ..., 2^k - 1`)
  leftDepth : UInt32  -- exact left-spine depth (`0` for leaf/base, `leftDepth(pred) + 1` for `Cat`)
  deriving DecidableEq, Repr

def leftSpineJumpSlotFields : List FieldSpec :=
  [ ⟨"state", 4, 4⟩, ⟨"pred", 4, 4⟩, ⟨"jump", 4, 4⟩, ⟨"rsIdx", 4, 4⟩,
    ⟨"jumpSteps", 4, 4⟩, ⟨"leftDepth", 4, 4⟩ ]

theorem leftSpineJumpSlot_byteSize_eq_24 :
    reprCTotalBytes leftSpineJumpSlotFields = 24 ∧ reprCZeroPaddingAligned leftSpineJumpSlotFields = true := by
  decide

/-- Exact 64-byte `BigLimbSlot64` (`#[repr(C)]`, 1 cache line, `bigint.rs:148-160`).
    Stores 6 little-endian 64-bit limbs = 384 bits per 64B cache line, chained via `nextIdx`. -/
structure BigLimbSlot64 where
  rc       : UInt32
  nextIdx  : SlabIdx
  limbMeta : UInt32 -- low 16b = total_limbs, high 16b = chunk_limbs (1..=6)
  bitLen   : UInt32 -- total bit length
  limbs    : Fin 6 → UInt64

def bigLimbSlot64Fields : List FieldSpec :=
  [ ⟨"rc", 4, 4⟩, ⟨"nextIdx", 4, 4⟩, ⟨"limbMeta", 4, 4⟩, ⟨"bitLen", 4, 4⟩,
    ⟨"limb0", 8, 8⟩, ⟨"limb1", 8, 8⟩, ⟨"limb2", 8, 8⟩,
    ⟨"limb3", 8, 8⟩, ⟨"limb4", 8, 8⟩, ⟨"limb5", 8, 8⟩ ]

theorem bigLimbSlot64_byteSize_eq_64 :
    reprCTotalBytes bigLimbSlot64Fields = 64 ∧ reprCZeroPaddingAligned bigLimbSlot64Fields = true := by
  decide

/-! ### 1B. Zero-Overflow `HybridBitLen` (Inline `u64` + Chained `BigLimbSlot64` Fallback) -/

/-- Little-endian radix-`2^64` evaluation of a limb list. -/
def evalLimbs : List UInt64 → Nat
  | [] => 0
  | l :: ls => l.toNat + U64_BASE * evalLimbs ls

/-- Exact radix-`2^64` little-endian encoding of ANY `n : Nat` (zero overflow!). -/
def encodeLimbs (n : Nat) : List UInt64 :=
  match n with
  | 0 => []
  | m + 1 => UInt64.ofNat ((m + 1) % U64_BASE) :: encodeLimbs ((m + 1) / U64_BASE)
termination_by n
decreasing_by
  have hb : 2 ≤ U64_BASE := by unfold U64_BASE; exact pow2_le_pow2 (show 1 ≤ 64 by omega)
  exact Nat.div_lt_self (Nat.succ_pos m) hb

theorem evalLimbs_encodeLimbs (n : Nat) : evalLimbs (encodeLimbs n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => unfold encodeLimbs; rfl
    | succ m =>
      unfold encodeLimbs
      simp only [evalLimbs]
      have hb : 2 ≤ U64_BASE := by unfold U64_BASE; exact pow2_le_pow2 (show 1 ≤ 64 by omega)
      have hlt : (m + 1) / U64_BASE < m + 1 := Nat.div_lt_self (Nat.succ_pos m) hb
      rw [ih ((m + 1) / U64_BASE) hlt]
      have hmod : (UInt64.ofNat ((m + 1) % U64_BASE)).toNat = (m + 1) % U64_BASE :=
        uint64_toNat_ofNat_lt (Nat.mod_lt (m + 1) u64_base_pos)
      rw [hmod]
      have hdiv := Nat.div_add_mod (m + 1) U64_BASE
      omega

/-- Exact 6-limb chunk evaluation corresponding to one 64-byte `BigLimbSlot64` cache line. -/
def evalSlotLimbs (limbs : Fin 6 → UInt64) (cnt : Nat) : Nat :=
  match cnt with
  | 0 => 0
  | 1 => (limbs ⟨0, by decide⟩).toNat
  | 2 => (limbs ⟨0, by decide⟩).toNat + U64_BASE * (limbs ⟨1, by decide⟩).toNat
  | 3 => (limbs ⟨0, by decide⟩).toNat + U64_BASE *
          ((limbs ⟨1, by decide⟩).toNat + U64_BASE * (limbs ⟨2, by decide⟩).toNat)
  | 4 => (limbs ⟨0, by decide⟩).toNat + U64_BASE *
          ((limbs ⟨1, by decide⟩).toNat + U64_BASE *
            ((limbs ⟨2, by decide⟩).toNat + U64_BASE * (limbs ⟨3, by decide⟩).toNat))
  | 5 => (limbs ⟨0, by decide⟩).toNat + U64_BASE *
          ((limbs ⟨1, by decide⟩).toNat + U64_BASE *
            ((limbs ⟨2, by decide⟩).toNat + U64_BASE *
              ((limbs ⟨3, by decide⟩).toNat + U64_BASE * (limbs ⟨4, by decide⟩).toNat)))
  | _ => (limbs ⟨0, by decide⟩).toNat + U64_BASE *
          ((limbs ⟨1, by decide⟩).toNat + U64_BASE *
            ((limbs ⟨2, by decide⟩).toNat + U64_BASE *
              ((limbs ⟨3, by decide⟩).toNat + U64_BASE *
                ((limbs ⟨4, by decide⟩).toNat + U64_BASE * (limbs ⟨5, by decide⟩).toNat))))

/-- A chained `BigLimbSlot64` sequence (384 bits = `(2^64)^6 = 2^384` radix per 64-byte cache line!). -/
def CHUNK_RADIX : Nat := U64_BASE ^ 6

theorem chunk_radix_eq_pow2_mul : CHUNK_RADIX = 2 ^ (64 * 6) := by
  unfold CHUNK_RADIX U64_BASE
  rw [← Nat.pow_mul]

/-- Pack up to 6 `UInt64` limbs into a 6-tuple for `BigLimbSlot64.limbs`. -/
def packChunk6 (ls : List UInt64) : Fin 6 → UInt64 :=
  fun i => ls.getD i.val 0

/-- Split an arbitrary limb list into 6-limb `BigLimbSlot64` chunks (representing the chained slab). -/
def chunkToBigSlots (ls : List UInt64) : List (Nat × (Fin 6 → UInt64)) :=
  match ls with
  | [] => []
  | a :: [] => [(1, packChunk6 [a])]
  | a :: b :: [] => [(2, packChunk6 [a, b])]
  | a :: b :: c :: [] => [(3, packChunk6 [a, b, c])]
  | a :: b :: c :: d :: [] => [(4, packChunk6 [a, b, c, d])]
  | a :: b :: c :: d :: e :: [] => [(5, packChunk6 [a, b, c, d, e])]
  | a :: b :: c :: d :: e :: f :: rest =>
      (6, packChunk6 [a, b, c, d, e, f]) :: chunkToBigSlots rest

/-- Evaluate a `BigLimbSlot64` chain in radix `2^384` (6 × 64-bit limbs per slot). -/
def evalBigSlotChain : List (Nat × (Fin 6 → UInt64)) → Nat
  | [] => 0
  | (cnt, limbs) :: rest => evalSlotLimbs limbs cnt + CHUNK_RADIX * evalBigSlotChain rest

theorem chunk_radix_unfold6 :
    CHUNK_RADIX = U64_BASE * (U64_BASE * (U64_BASE * (U64_BASE * (U64_BASE * U64_BASE)))) := by
  unfold CHUNK_RADIX
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

theorem evalBigSlotChain_chunkToBigSlots (ls : List UInt64) :
    evalBigSlotChain (chunkToBigSlots ls) = evalLimbs ls := by
  match ls with
  | [] => rfl
  | [a] =>
    simp [chunkToBigSlots, evalBigSlotChain, evalSlotLimbs, packChunk6, evalLimbs]
  | [a, b] =>
    simp [chunkToBigSlots, evalBigSlotChain, evalSlotLimbs, packChunk6, evalLimbs]
  | [a, b, c] =>
    simp [chunkToBigSlots, evalBigSlotChain, evalSlotLimbs, packChunk6, evalLimbs]
  | [a, b, c, d] =>
    simp [chunkToBigSlots, evalBigSlotChain, evalSlotLimbs, packChunk6, evalLimbs]
  | [a, b, c, d, e] =>
    simp [chunkToBigSlots, evalBigSlotChain, evalSlotLimbs, packChunk6, evalLimbs]
  | a :: b :: c :: d :: e :: f :: rest =>
    simp only [chunkToBigSlots, evalBigSlotChain, evalSlotLimbs, packChunk6, List.getD,
               List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, evalLimbs]
    rw [evalBigSlotChain_chunkToBigSlots rest, chunk_radix_unfold6]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- Hybrid bit-length representation: inline `u64` fast-path (`< 2^64`) with seamless
    arbitrary-precision `BigLimbSlot64` chain fallback (`≥ 2^64`, zero overflow for ALL `Nat`!). -/
inductive HybridBitLen where
  | inline (v : UInt64) : HybridBitLen
  | big    (chain : List (Nat × (Fin 6 → UInt64))) : HybridBitLen

def HybridBitLen.toNat : HybridBitLen → Nat
  | .inline v => v.toNat
  | .big ch   => evalBigSlotChain ch

def HybridBitLen.ofNat (n : Nat) : HybridBitLen :=
  if n < U64_BASE then
    .inline (UInt64.ofNat n)
  else
    .big (chunkToBigSlots (encodeLimbs n))

theorem HybridBitLen.toNat_ofNat (n : Nat) : (HybridBitLen.ofNat n).toNat = n := by
  unfold ofNat
  by_cases h : n < U64_BASE
  · simp only [h, ↓reduceIte, toNat]
    exact uint64_toNat_ofNat_lt h
  · simp only [h, ↓reduceIte, toNat]
    rw [evalBigSlotChain_chunkToBigSlots, evalLimbs_encodeLimbs]

/-- Exact zero-overflow `HybridBitLen` addition (fast-path inline `u64` check + `BigLimbSlot64` promotion). -/
def HybridBitLen.add (a b : HybridBitLen) : HybridBitLen :=
  match a, b with
  | .inline x, .inline y =>
      let s := x.toNat + y.toNat
      if s < U64_BASE then .inline (UInt64.ofNat s)
      else .big (chunkToBigSlots (encodeLimbs s))
  | _, _ => HybridBitLen.ofNat (a.toNat + b.toNat)

def HybridBitLen.sub (a b : HybridBitLen) : HybridBitLen :=
  HybridBitLen.ofNat (a.toNat - b.toNat)

def HybridBitLen.mul (a b : HybridBitLen) : HybridBitLen :=
  HybridBitLen.ofNat (a.toNat * b.toNat)

def HybridBitLen.le (a b : HybridBitLen) : Bool := decide (a.toNat ≤ b.toNat)
def HybridBitLen.lt (a b : HybridBitLen) : Bool := decide (a.toNat < b.toNat)
def HybridBitLen.eq (a b : HybridBitLen) : Bool := decide (a.toNat = b.toNat)

theorem hybridBitLen_add_exact (a b : HybridBitLen) :
    (a.add b).toNat = a.toNat + b.toNat := by
  cases a with
  | inline x =>
    cases b with
    | inline y =>
      unfold HybridBitLen.add
      by_cases h : x.toNat + y.toNat < U64_BASE
      · simp only [h, ↓reduceIte, HybridBitLen.toNat]
        exact uint64_toNat_ofNat_lt h
      · simp only [h, ↓reduceIte, HybridBitLen.toNat]
        rw [evalBigSlotChain_chunkToBigSlots, evalLimbs_encodeLimbs]
    | big ch =>
      unfold HybridBitLen.add
      exact HybridBitLen.toNat_ofNat _
  | big ch =>
    unfold HybridBitLen.add
    exact HybridBitLen.toNat_ofNat _

theorem hybridBitLen_sub_exact (a b : HybridBitLen) :
    (a.sub b).toNat = a.toNat - b.toNat :=
  HybridBitLen.toNat_ofNat _

theorem hybridBitLen_mul_exact (a b : HybridBitLen) :
    (a.mul b).toNat = a.toNat * b.toNat :=
  HybridBitLen.toNat_ofNat _

theorem hybridBitLen_le_iff (a b : HybridBitLen) :
    a.le b = true ↔ a.toNat ≤ b.toNat := by
  simp [HybridBitLen.le]

theorem hybridBitLen_lt_iff (a b : HybridBitLen) :
    a.lt b = true ↔ a.toNat < b.toNat := by
  simp [HybridBitLen.lt]

/-- Number of limbs in `encodeLimbs n` is bounded by `k` whenever `n < (2^64)^k`. -/
theorem encodeLimbs_length_le : ∀ (k n : Nat), n < U64_BASE ^ k → (encodeLimbs n).length ≤ k
  | 0, n, h => by
    simp only [Nat.pow_zero] at h
    have hn : n = 0 := by omega
    subst hn
    unfold encodeLimbs; simp
  | k + 1, n, h => by
    cases n with
    | zero => simp [encodeLimbs]
    | succ m =>
      unfold encodeLimbs
      simp only [List.length_cons]
      have hdiv : (m + 1) / U64_BASE < U64_BASE ^ k := by
        rw [Nat.pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have ih := encodeLimbs_length_le k ((m + 1) / U64_BASE) hdiv
      omega

/-- Chunking `ls` produces at most `(ls.length + 5) / 6` 64-byte `BigLimbSlot64` slots. -/
theorem chunkToBigSlots_length_le (ls : List UInt64) :
    (chunkToBigSlots ls).length * 6 ≤ ls.length + 5 := by
  match ls with
  | [] => simp [chunkToBigSlots]
  | [_] => simp [chunkToBigSlots]
  | [_, _] => simp [chunkToBigSlots]
  | [_, _, _] => simp [chunkToBigSlots]
  | [_, _, _, _] => simp [chunkToBigSlots]
  | [_, _, _, _, _] => simp [chunkToBigSlots]
  | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    simp only [chunkToBigSlots, List.length_cons]
    have ih := chunkToBigSlots_length_le rest
    omega

/-- **Zero-Overflow Capacity Theorem (`bigLimb_two_slots_exceed_10_pow_182`)**:
    Just TWO 64-byte `BigLimbSlot64` cache lines (`12 × 64 = 768` bits) strictly exceed
    `10^{182}` bits (covering `Comm4_Sq(4)`'s `8.45 × 10^{182}` bits with room to spare
    up to `2^{768} > 1.55 × 10^{231}`), AND `HybridBitLen.ofNat` represents EVERY `n : Nat`
    (arbitrarily far beyond `10^{182}`) with ZERO overflow! -/
theorem pow_pow_comm (x a b : Nat) : (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

theorem pow10_3_le_pow2_10 (m : Nat) : (10 ^ 3) ^ m ≤ (2 ^ 10) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 10 ^ 3 ≤ 2 ^ 10 := by decide
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hstep

theorem pow_base_mono {a b n : Nat} (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem pow_exp_mono {a m n : Nat} (ha : 1 ≤ a) (h : m ≤ n) : a ^ m ≤ a ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    have hmul : a ^ k * 1 ≤ a ^ k * a := Nat.mul_le_mul_left (a ^ k) ha
    omega

theorem bigLimb_two_slots_exceed_10_pow_182 :
    10 ^ 182 < CHUNK_RADIX ^ 2 ∧
    (∀ n : Nat, n < CHUNK_RADIX ^ 2 →
      (chunkToBigSlots (encodeLimbs n)).length ≤ 2 ∧ (HybridBitLen.ofNat n).toNat = n) := by
  have h182 : 10 ^ 182 < (10 ^ 3) ^ 61 := by
    rw [← Nat.pow_mul]
    have h183eq : 3 * 61 = 182 + 1 := by omega
    rw [h183eq, Nat.pow_succ]
    have hpos : 1 ≤ 10 ^ 182 := Nat.one_le_pow 182 10 (by omega)
    omega
  have h183 : (10 ^ 3) ^ 61 ≤ (2 ^ 10) ^ 61 := pow10_3_le_pow2_10 61
  have hbase : (2 ^ 10) ^ 61 ≤ (2 ^ 12) ^ 61 :=
    pow_base_mono (pow2_le_pow2 (show 10 ≤ 12 by omega))
  have hexp : (2 ^ 12) ^ 61 ≤ (2 ^ 12) ^ 64 :=
    pow_exp_mono (Nat.one_le_two_pow) (show 61 ≤ 64 by omega)
  have hrad2 : CHUNK_RADIX ^ 2 = (2 ^ 12) ^ 64 := by
    unfold CHUNK_RADIX U64_BASE
    rw [← Nat.pow_mul, pow_pow_comm]
  have hlt182 : 10 ^ 182 < CHUNK_RADIX ^ 2 := by
    calc 10 ^ 182 < (10 ^ 3) ^ 61 := h182
      _ ≤ (2 ^ 10) ^ 61 := h183
      _ ≤ (2 ^ 12) ^ 61 := hbase
      _ ≤ (2 ^ 12) ^ 64 := hexp
      _ = CHUNK_RADIX ^ 2 := hrad2.symm
  refine ⟨hlt182, ?_⟩
  intro n hn
  refine ⟨?_, HybridBitLen.toNat_ofNat n⟩
  have h12 : CHUNK_RADIX ^ 2 = U64_BASE ^ 12 := by
    unfold CHUNK_RADIX; rw [← Nat.pow_mul]
  rw [h12] at hn
  have hlen := encodeLimbs_length_le 12 n hn
  have hch := chunkToBigSlots_length_le (encodeLimbs n)
  omega

/-! ============================================================================
    PART 2 — Exact Myers Skew-Binary `LeftSpineJump` Verification &
             `O(log |D|)` `dropFront` (`Fibonacci_500 ≤ 24` hops) + `MatrixSLP` Bridge
    ============================================================================ -/

/-- A Myers skew-binary weight has the exact form `2^k - 1` with `k ≥ 1` (`1, 3, 7, 15, ...`). -/
def IsSkewWeight (w : Nat) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ w = 2 ^ k - 1

/-- Strictly increasing list of skew-binary weights. -/
def SkewStrictlyInc : List Nat → Prop
  | [] => True
  | [w] => IsSkewWeight w
  | w₁ :: w₂ :: ws => IsSkewWeight w₁ ∧ w₁ < w₂ ∧ SkewStrictlyInc (w₂ :: ws)

/-- Canonical Myers skew-binary weight invariant:
    non-decreasing skew-binary weights `w_1 ≤ w_2 < w_3 < ... < w_m` where ONLY the leading
    pair `(w_1, w_2)` may be equal. -/
def SkewWeightsValid : List Nat → Prop
  | [] => True
  | [w] => IsSkewWeight w
  | w₁ :: w₂ :: ws => IsSkewWeight w₁ ∧ w₁ ≤ w₂ ∧ SkewStrictlyInc (w₂ :: ws)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- `O(1)` Myers skew-binary push transition (exact arithmetic mirror of `LeftSpineJump` merge). -/
def myersPushWeight : List Nat → List Nat
  | w₁ :: w₂ :: ws => if w₁ = w₂ then (2 * w₁ + 1) :: ws else 1 :: w₁ :: w₂ :: ws
  | ws => 1 :: ws

theorem isSkewWeight_one : IsSkewWeight 1 := ⟨1, by omega, by decide⟩

theorem isSkewWeight_double_succ {w : Nat} (hw : IsSkewWeight w) :
    IsSkewWeight (2 * w + 1) := by
  rcases hw with ⟨k, hk, rfl⟩
  refine ⟨k + 1, by omega, ?_⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

theorem isSkewWeight_pos {w : Nat} (hw : IsSkewWeight w) : 1 ≤ w := by
  rcases hw with ⟨k, hk, rfl⟩
  have hp : 2 ^ 1 ≤ 2 ^ k := pow2_le_pow2 hk
  omega

theorem isSkewWeight_double_le_of_lt {w₁ w₂ : Nat}
    (h1 : IsSkewWeight w₁) (h2 : IsSkewWeight w₂) (hlt : w₁ < w₂) :
    2 * w₁ + 1 ≤ w₂ := by
  rcases h1 with ⟨k1, _, rfl⟩
  rcases h2 with ⟨k2, _, rfl⟩
  have hklt : k1 < k2 := pow2_sub_one_lt_iff.mp hlt
  have hle : k1 + 1 ≤ k2 := hklt
  have hp1 : 1 ≤ 2 ^ k1 := Nat.one_le_two_pow
  have hp2 : 2 ^ (k1 + 1) ≤ 2 ^ k2 := pow2_le_pow2 hle
  rw [Nat.pow_succ] at hp2
  omega

theorem skewStrictlyInc_head_valid : ∀ {ws : List Nat}, SkewStrictlyInc ws →
    match ws with
    | [] => True
    | w :: _ => IsSkewWeight w
  | [], _ => trivial
  | [_], h => h
  | _ :: _ :: _, h => h.1

theorem myersPushWeight_valid {ws : List Nat} (h : SkewWeightsValid ws) :
    SkewWeightsValid (myersPushWeight ws) := by
  cases ws with
  | nil =>
    exact isSkewWeight_one
  | cons w₁ rest =>
    cases rest with
    | nil =>
      refine ⟨isSkewWeight_one, isSkewWeight_pos h, h⟩
    | cons w₂ ws =>
      rcases h with ⟨hw1, hle, hinc⟩
      unfold myersPushWeight
      by_cases heq : w₁ = w₂
      · simp only [heq, ↓reduceIte]
        have hw2 : IsSkewWeight w₂ := skewStrictlyInc_head_valid hinc
        have hdbl : IsSkewWeight (2 * w₂ + 1) := isSkewWeight_double_succ hw2
        cases ws with
        | nil => exact hdbl
        | cons w₃ ws' =>
          rcases hinc with ⟨_, hlt23, hinc3⟩
          have hw3 : IsSkewWeight w₃ := skewStrictlyInc_head_valid hinc3
          exact ⟨hdbl, isSkewWeight_double_le_of_lt hw2 hw3 hlt23, hinc3⟩
      · simp only [heq, ↓reduceIte]
        have hlt12 : w₁ < w₂ := by omega
        exact ⟨isSkewWeight_one, isSkewWeight_pos hw1, ⟨hw1, hlt12, hinc⟩⟩

theorem myersPushWeight_sum (ws : List Nat) :
    listSum (myersPushWeight ws) = listSum ws + 1 := by
  cases ws with
  | nil => simp [myersPushWeight, listSum]
  | cons w₁ rest =>
    cases rest with
    | nil => simp [myersPushWeight, listSum]; omega
    | cons w₂ ws =>
      unfold myersPushWeight
      by_cases heq : w₁ = w₂
      · simp only [heq, ↓reduceIte, listSum]; omega
      · simp only [heq, ↓reduceIte, listSum]; omega

/-- Strictly increasing skew weights of length `L ≥ 1` starting at exponent `≥ e`
    satisfy `listSum l ≥ 2^(e + L - 1) - 1`. -/
theorem skewStrictlyInc_sum_ge :
    ∀ (l : List Nat) (e : Nat), 1 ≤ e → SkewStrictlyInc l →
      (hl : l ≠ []) →
      (match l with | [] => True | w :: _ => 2 ^ e - 1 ≤ w) →
      2 ^ (e + l.length - 1) - 1 ≤ listSum l
  | [], _, _, _, hl, _ => False.elim (hl rfl)
  | [w], e, _, _, _, hge => by
    simp only [List.length_singleton, listSum, Nat.add_zero]
    have : e + 1 - 1 = e := by omega
    rw [this]; exact hge
  | w₁ :: w₂ :: ws, e, he, hinc, _, hge => by
    rcases hinc with ⟨hw1, hlt12, hinc2⟩
    have hw2 : IsSkewWeight w₂ := skewStrictlyInc_head_valid hinc2
    rcases hw1 with ⟨k1, _, rfl⟩
    rcases hw2 with ⟨k2, _, rfl⟩
    have hek1 : e ≤ k1 := pow2_sub_one_le_iff.mp hge
    have hk12 : k1 < k2 := pow2_sub_one_lt_iff.mp hlt12
    have hge2 : 2 ^ (e + 1) - 1 ≤ 2 ^ k2 - 1 := pow2_sub_one_le_iff.mpr (by omega)
    have ih := skewStrictlyInc_sum_ge ((2 ^ k2 - 1) :: ws) (e + 1) (by omega) hinc2 (by simp) hge2
    simp only [List.length_cons, listSum] at ih ⊢
    have hexp : e + (ws.length + 1 + 1) - 1 = e + 1 + (ws.length + 1) - 1 := by omega
    rw [hexp]
    omega

/-- **Exact Skew-Binary Chain Length Bound**:
    Every valid skew-binary weight chain summing to `D` has length `≤ log2Nat (D + 1) + 1`,
    and every individual weight `w = 2^K - 1` in the chain satisfies `K ≤ log2Nat (D + 1)`. -/
theorem skewWeights_len_le_log2 {ws : List Nat} (h : SkewWeightsValid ws) :
    ws.length ≤ log2Nat (listSum ws + 1) + 1 := by
  cases ws with
  | nil => simp
  | cons w₁ rest =>
    cases rest with
    | nil =>
      simp only [List.length_singleton]
      exact Nat.le_add_left 1 _
    | cons w₂ ws =>
      rcases h with ⟨hw1, _, hinc⟩
      have hw1pos : 1 ≤ w₁ := isSkewWeight_pos hw1
      have hw2 : IsSkewWeight w₂ := skewStrictlyInc_head_valid hinc
      have hge2 : 2 ^ 1 - 1 ≤ w₂ := by have := isSkewWeight_pos hw2; omega
      have hsum2 := skewStrictlyInc_sum_ge (w₂ :: ws) 1 (by omega) hinc (by simp) hge2
      have hlen2 : (w₂ :: ws).length = ws.length + 1 := rfl
      rw [hlen2] at hsum2
      have hexp : 1 + (ws.length + 1) - 1 = ws.length + 1 := by omega
      rw [hexp] at hsum2
      have hp : 1 ≤ 2 ^ (ws.length + 1) := Nat.one_le_two_pow
      have hsumEq : listSum (w₁ :: w₂ :: ws) = w₁ + listSum (w₂ :: ws) := rfl
      have htot : 2 ^ (ws.length + 1) ≤ listSum (w₁ :: w₂ :: ws) + 1 := by
        rw [hsumEq]; omega
      have hlog := le_log2Nat_of_pow2_le htot
      simp only [List.length_cons]
      omega

theorem skewWeight_exp_le_log2 {D k : Nat} (h : 2 ^ k - 1 ≤ D) :
    k ≤ log2Nat (D + 1) := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  exact le_log2Nat_of_pow2_le (by omega)

/-! ### 2A. Exact Flat-Slab `BitSpine` with `O(1)` Myers `LeftSpineJumpSlot` Construction -/

/-- Exact persistent bit-string SLP node equipped with Myers skew-binary `LeftSpineJump` metadata
    (modeling a live, immutable `L1BitSlot64` + `LeftSpineJumpSlot` in `BitSlabStore`). -/
inductive BitSpineNode where
  | leaf (bits : List Bool) : BitSpineNode
  | cat  (pred rhs jump rs : BitSpineNode)
         (jumpSteps leftDepth bitLen : Nat) : BitSpineNode

def BitSpineNode.expand : BitSpineNode → List Bool
  | .leaf bits => bits
  | .cat pred rhs _ _ _ _ _ => pred.expand ++ rhs.expand

def BitSpineNode.leftDepth : BitSpineNode → Nat
  | .leaf _ => 0
  | .cat _ _ _ _ _ d _ => d

def BitSpineNode.jumpSteps : BitSpineNode → Nat
  | .leaf _ => 0
  | .cat _ _ _ _ js _ _ => js

def BitSpineNode.bitLen : BitSpineNode → Nat
  | .leaf bits => bits.length
  | .cat _ _ _ _ _ _ bl => bl

def BitSpineNode.jumpBitLen : BitSpineNode → Nat
  | .leaf _ => 0
  | .cat _ _ jump _ _ _ _ => jump.bitLen

/-- Project any `BitSpineNode` into its exact `LeftSpineJumpSlot` hardware fields (given slab indices). -/
def BitSpineNode.toHardwareJumpSlot (u : BitSpineNode)
    (predIdx jumpIdx rsIdx : SlabIdx) : LeftSpineJumpSlot :=
  match u with
  | .leaf _ =>
      ⟨0, SlabIdx.BIT_EMPTY, SlabIdx.BIT_EMPTY, SlabIdx.BIT_EMPTY, 0, 0⟩
  | .cat _ _ _ _ js d _ =>
      let st : UInt32 := if js > 1 then 3 else 2
      ⟨st, predIdx, jumpIdx, rsIdx, UInt32.ofNat js, UInt32.ofNat d⟩

def mkSimpleCat (a b : BitSpineNode) : BitSpineNode :=
  .cat a b a b 1 (a.leftDepth + 1) (a.bitLen + b.bitLen)

/-- **Exact `O(1)` Myers `Cat` constructor (`mkCatWithJump`)**:
    Inspects ONLY `l`'s jump target `j1` and `j1`'s jump target `j2` in `O(1)`:
    - If `s1 > 0 ∧ s1 = s2`: merges into a single macro-jump `jump := j2`,
      `jumpSteps := 2 * s1 + 1`, `rs := cat(rs(j1), cat(rs(l), r))`!
    - Otherwise: trivial jump `jump := l`, `jumpSteps := 1`, `rs := r`! -/
def mkCatWithJump (l r : BitSpineNode) : BitSpineNode :=
  let newDepth := l.leftDepth + 1
  let newLen := l.bitLen + r.bitLen
  match l with
  | .cat _ _ j1 rs1 s1 _ _ =>
    match j1 with
    | .cat _ _ j2 rs2 s2 _ _ =>
      if s1 > 0 ∧ s1 = s2 then
        let rsLR := mkSimpleCat rs1 r
        let rsMerged := mkSimpleCat rs2 rsLR
        .cat l r j2 rsMerged (2 * s1 + 1) newDepth newLen
      else
        .cat l r l r 1 newDepth newLen
    | .leaf _ =>
      .cat l r l r 1 newDepth newLen
  | .leaf _ =>
    .cat l r l r 1 newDepth newLen

/-- Semantic bit-length soundness across the whole DAG (`bitLen = expand.length`). -/
def BitLenSound : BitSpineNode → Prop
  | .leaf _ => True
  | .cat pred rhs jump rs _ _ bl =>
      bl = pred.bitLen + rhs.bitLen ∧
      BitLenSound pred ∧ BitLenSound rhs ∧ BitLenSound jump ∧ BitLenSound rs

theorem bitLenSound_eq_expand_length : ∀ {u : BitSpineNode},
    BitLenSound u → u.bitLen = u.expand.length
  | .leaf _, _ => rfl
  | .cat pred rhs _ _ _ _ bl, ⟨hbl, hp, hr, _, _⟩ => by
    simp only [BitSpineNode.bitLen, BitSpineNode.expand, List.length_append]
    rw [hbl, bitLenSound_eq_expand_length hp, bitLenSound_eq_expand_length hr]

theorem mkSimpleCat_expand (a b : BitSpineNode) :
    (mkSimpleCat a b).expand = a.expand ++ b.expand := rfl

theorem mkSimpleCat_bitLenSound {a b : BitSpineNode}
    (ha : BitLenSound a) (hb : BitLenSound b) :
    BitLenSound (mkSimpleCat a b) :=
  ⟨rfl, ha, hb, ha, hb⟩

theorem mkCatWithJump_expand (l r : BitSpineNode) :
    (mkCatWithJump l r).expand = l.expand ++ r.expand := by
  cases l with
  | leaf _ => rfl
  | cat _ _ j1 _ s1 _ _ =>
    cases j1 with
    | leaf _ => rfl
    | cat _ _ _ _ s2 _ _ =>
      dsimp only [mkCatWithJump]
      by_cases h : s1 > 0 ∧ s1 = s2
      · rw [if_pos h]; rfl
      · rw [if_neg h]; rfl

theorem mkCatWithJump_leftDepth (l r : BitSpineNode) :
    (mkCatWithJump l r).leftDepth = l.leftDepth + 1 := by
  cases l with
  | leaf _ => rfl
  | cat _ _ j1 _ s1 _ _ =>
    cases j1 with
    | leaf _ => rfl
    | cat _ _ _ _ s2 _ _ =>
      dsimp only [mkCatWithJump]
      by_cases h : s1 > 0 ∧ s1 = s2
      · rw [if_pos h]; rfl
      · rw [if_neg h]; rfl

/-- **Exact Myers Skew-Binary Pointer Invariant (`MyersSpineInv u ws`)**:
    Relates a flat-slab `BitSpineNode` `u` to its canonical skew-binary jump-step list `ws`. -/
inductive MyersSpineInv : BitSpineNode → List Nat → Prop where
  | leaf (bits : List Bool) :
      MyersSpineInv (.leaf bits) []
  | catSingle (pred rhs : BitSpineNode) (ws : List Nat)
      (hpred : MyersSpineInv pred ws)
      (hrhs  : BitLenSound rhs)
      (hvalid : SkewWeightsValid (1 :: ws)) :
      MyersSpineInv (.cat pred rhs pred rhs 1 (pred.leftDepth + 1) (pred.bitLen + rhs.bitLen)) (1 :: ws)
  | catMerged (pred rhs mid rsPred jump rsMid rsMerged : BitSpineNode)
      (s dPred blPred dMid blMid : Nat) (rest : List Nat)
      (pPred rPred pMid rMid : BitSpineNode)
      (hpredEq : pred = .cat pPred rPred mid rsPred s dPred blPred)
      (hmidEq  : mid = .cat pMid rMid jump rsMid s dMid blMid)
      (hpred   : MyersSpineInv pred (s :: s :: rest))
      (hmid    : MyersSpineInv mid (s :: rest))
      (hjump   : MyersSpineInv jump rest)
      (hrhs    : BitLenSound rhs)
      (hrs     : BitLenSound rsMerged)
      (hrsExp  : rsMerged.expand = rsMid.expand ++ (rsPred.expand ++ rhs.expand))
      (hpredExp : pred.expand = mid.expand ++ rsPred.expand)
      (hmidExp  : mid.expand = jump.expand ++ rsMid.expand)
      (hsPos   : 1 ≤ s)
      (hvalid  : SkewWeightsValid ((2 * s + 1) :: rest)) :
      MyersSpineInv
        (.cat pred rhs jump rsMerged (2 * s + 1) (pred.leftDepth + 1) (pred.bitLen + rhs.bitLen))
        ((2 * s + 1) :: rest)

theorem myersSpineInv_valid {u : BitSpineNode} {ws : List Nat}
    (h : MyersSpineInv u ws) : SkewWeightsValid ws := by
  cases h with
  | leaf _ => trivial
  | catSingle _ _ _ _ _ hvalid => exact hvalid
  | catMerged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hvalid => exact hvalid

theorem myersSpineInv_bitLenSound {u : BitSpineNode} {ws : List Nat}
    (h : MyersSpineInv u ws) : BitLenSound u := by
  induction h with
  | leaf _ => trivial
  | catSingle pred rhs _ _ hrhs _ ih =>
    exact ⟨rfl, ih, hrhs, ih, hrhs⟩
  | catMerged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrhs hrs _ _ _ _ _ ihPred _ ihJump =>
    exact ⟨rfl, ihPred, hrhs, ihJump, hrs⟩

theorem myersSpineInv_leftDepth {u : BitSpineNode} {ws : List Nat}
    (h : MyersSpineInv u ws) : u.leftDepth = listSum ws := by
  induction h with
  | leaf _ => rfl
  | catSingle _ _ _ _ _ _ ih =>
    change _ + 1 = 1 + listSum _
    rw [ih]; omega
  | catMerged _ _ _ _ _ _ _ s _ _ _ _ rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihPred _ _ =>
    change _ + 1 = (2 * s + 1) + listSum rest
    simp only [listSum] at ihPred
    omega

theorem myersSpineInv_jumpSteps {u : BitSpineNode} {ws : List Nat}
    (h : MyersSpineInv u ws) :
    match ws with
    | [] => u.jumpSteps = 0
    | w :: _ => u.jumpSteps = w := by
  cases h with
  | leaf _ => rfl
  | catSingle _ _ _ _ _ _ => rfl
  | catMerged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- Helper decomposition for `MyersSpineInv` when the weight list is non-empty `w :: rest`. -/
theorem myersSpineInv_cons_decompose {u : BitSpineNode} {w : Nat} {rest : List Nat}
    (h : MyersSpineInv u (w :: rest)) :
    ∃ pred rhs jump rs d bl,
      u = .cat pred rhs jump rs w d bl ∧
      MyersSpineInv jump rest ∧
      u.expand = jump.expand ++ rs.expand ∧
      BitLenSound rs := by
  cases h with
  | catSingle pred rhs _ hpred hrhs _ =>
    exact ⟨pred, rhs, pred, rhs, pred.leftDepth + 1, pred.bitLen + rhs.bitLen, rfl, hpred, rfl, hrhs⟩
  | catMerged pred rhs mid rsPred jump rsMid rsMerged s _ _ _ _ _ _ _ _ _ _ _ _ _ hjump _ hrs hrsExp hpredExp hmidExp _ _ =>
    refine ⟨pred, rhs, jump, rsMerged, pred.leftDepth + 1, pred.bitLen + rhs.bitLen, rfl, hjump, ?_, hrs⟩
    simp only [BitSpineNode.expand, hrsExp]
    rw [hpredExp, hmidExp, List.append_assoc, List.append_assoc]

/-- **HEADLINE THEOREM 2A (`myers_skew_jump_invariant`)**:
    Constructing `LeftSpineJumpSlot` in `O(1)` per `Cat` (`mkCatWithJump`) maintains the
    EXACT Myers skew-binary pointer invariant (`ws' = myersPushWeight ws`)! -/
theorem myers_skew_jump_invariant {l r : BitSpineNode} {ws : List Nat}
    (hl : MyersSpineInv l ws) (hr : BitLenSound r) :
    MyersSpineInv (mkCatWithJump l r) (myersPushWeight ws) := by
  have hvalid' : SkewWeightsValid (myersPushWeight ws) :=
    myersPushWeight_valid (myersSpineInv_valid hl)
  cases hl with
  | leaf bits =>
    simp only [mkCatWithJump, myersPushWeight]
    exact MyersSpineInv.catSingle (.leaf bits) r [] (.leaf bits) hr hvalid'
  | @catSingle p1 r1 ws1 hp1 hr1 hv1 =>
    cases hp1 with
    | leaf bits =>
      simp only [mkCatWithJump, myersPushWeight]
      exact MyersSpineInv.catSingle _ r [1]
        (MyersSpineInv.catSingle (.leaf bits) r1 [] (.leaf bits) hr1 hv1) hr hvalid'
    | @catSingle p2 r2 ws2 hp2 hr2 hv2 =>
      have hcond : 1 > 0 ∧ 1 = 1 := ⟨by omega, rfl⟩
      simp only [mkCatWithJump, myersPushWeight, hcond, ↓reduceIte]
      have hmidInv : MyersSpineInv
          (BitSpineNode.cat p2 r2 p2 r2 1 (p2.leftDepth + 1) (p2.bitLen + r2.bitLen))
          (1 :: ws2) :=
        MyersSpineInv.catSingle p2 r2 ws2 hp2 hr2 hv2
      have hpredInv : MyersSpineInv
          (BitSpineNode.cat
            (BitSpineNode.cat p2 r2 p2 r2 1 (p2.leftDepth + 1) (p2.bitLen + r2.bitLen)) r1
            (BitSpineNode.cat p2 r2 p2 r2 1 (p2.leftDepth + 1) (p2.bitLen + r2.bitLen)) r1 1
            ((BitSpineNode.cat p2 r2 p2 r2 1 (p2.leftDepth + 1) (p2.bitLen + r2.bitLen)).leftDepth + 1)
            ((BitSpineNode.cat p2 r2 p2 r2 1 (p2.leftDepth + 1) (p2.bitLen + r2.bitLen)).bitLen + r1.bitLen))
          (1 :: 1 :: ws2) :=
        MyersSpineInv.catSingle _ r1 (1 :: ws2) hmidInv hr1 hv1
      have hrsSound : BitLenSound (mkSimpleCat r2 (mkSimpleCat r1 r)) :=
        mkSimpleCat_bitLenSound hr2 (mkSimpleCat_bitLenSound hr1 hr)
      exact MyersSpineInv.catMerged _ r _ r1 p2 r2 (mkSimpleCat r2 (mkSimpleCat r1 r))
        1 _ _ _ _ ws2 _ _ p2 r2 rfl rfl hpredInv hmidInv hp2 hr hrsSound
        rfl rfl rfl (by omega) hvalid'
    | @catMerged p2 r2 m2 rsP2 j2 rsM2 rs2 s2 dP2 blP2 dM2 blM2 rest2 pP2 rP2 pM2 rM2
        hpEq2 hmEq2 hpInv2 hmInv2 hjInv2 hr2 hrs2 hrsExp2 hpExp2 hmExp2 hsPos2 hv2 =>
      have hne : ¬ (1 > 0 ∧ 1 = 2 * s2 + 1) := by omega
      have hneW : ¬ (1 = 2 * s2 + 1) := by omega
      have hvRes : SkewWeightsValid (1 :: 1 :: (2 * s2 + 1) :: rest2) := by
        dsimp only [myersPushWeight] at hvalid'
        rw [if_neg hneW] at hvalid'
        exact hvalid'
      dsimp only [mkCatWithJump, myersPushWeight]
      rw [if_neg hne, if_neg hneW]
      have hmidInv := MyersSpineInv.catMerged p2 r2 m2 rsP2 j2 rsM2 rs2 s2 dP2 blP2 dM2 blM2 rest2
        pP2 rP2 pM2 rM2 hpEq2 hmEq2 hpInv2 hmInv2 hjInv2 hr2 hrs2 hrsExp2 hpExp2 hmExp2 hsPos2 hv2
      have hpredInv := MyersSpineInv.catSingle _ r1 ((2 * s2 + 1) :: rest2) hmidInv hr1 hv1
      exact MyersSpineInv.catSingle _ r (1 :: (2 * s2 + 1) :: rest2) hpredInv hr hvRes
  | @catMerged p1 r1 m1 rsP1 j1 rsM1 rs1 s1 dP1 blP1 dM1 blM1 rest1 pP1 rP1 pM1 rM1
      hpEq1 hmEq1 hpInv1 hmInv1 hjInv1 hr1 hrs1 hrsExp1 hpExp1 hmExp1 hsPos1 hv1 =>
    have hlInv := MyersSpineInv.catMerged p1 r1 m1 rsP1 j1 rsM1 rs1 s1 dP1 blP1 dM1 blM1 rest1
      pP1 rP1 pM1 rM1 hpEq1 hmEq1 hpInv1 hmInv1 hjInv1 hr1 hrs1 hrsExp1 hpExp1 hmExp1 hsPos1 hv1
    have hlExp : (BitSpineNode.cat p1 r1 j1 rs1 (2 * s1 + 1) (p1.leftDepth + 1) (p1.bitLen + r1.bitLen)).expand =
        j1.expand ++ rs1.expand := by
      change p1.expand ++ r1.expand = j1.expand ++ rs1.expand
      rw [hrsExp1, hpExp1, hmExp1, List.append_assoc, List.append_assoc]
    cases hjInv1 with
    | leaf bits =>
      simp only [mkCatWithJump, myersPushWeight]
      exact MyersSpineInv.catSingle _ r [2 * s1 + 1] hlInv hr hvalid'
    | @catSingle p2 r2 ws2 hp2 hr2 hv2 =>
      have hne : ¬ (2 * s1 + 1 > 0 ∧ 2 * s1 + 1 = 1) := by omega
      have hneW : ¬ (2 * s1 + 1 = 1) := by omega
      have hvRes : SkewWeightsValid (1 :: (2 * s1 + 1) :: 1 :: ws2) := by
        dsimp only [myersPushWeight] at hvalid'
        rw [if_neg hneW] at hvalid'
        exact hvalid'
      dsimp only [mkCatWithJump, myersPushWeight]
      rw [if_neg hne, if_neg hneW]
      exact MyersSpineInv.catSingle _ r ((2 * s1 + 1) :: 1 :: ws2) hlInv hr hvRes
    | @catMerged p2 r2 m2 rsP2 j2 rsM2 rs2 s2 dP2 blP2 dM2 blM2 rest2 pP2 rP2 pM2 rM2
        hpEq2 hmEq2 hpInv2 hmInv2 hjInv2 hr2 hrs2 hrsExp2 hpExp2 hmExp2 hsPos2 hv2 =>
      have hj1Inv := MyersSpineInv.catMerged p2 r2 m2 rsP2 j2 rsM2 rs2 s2 dP2 blP2 dM2 blM2 rest2
        pP2 rP2 pM2 rM2 hpEq2 hmEq2 hpInv2 hmInv2 hjInv2 hr2 hrs2 hrsExp2 hpExp2 hmExp2 hsPos2 hv2
      have hj1Exp : (BitSpineNode.cat p2 r2 j2 rs2 (2 * s2 + 1) (p2.leftDepth + 1) (p2.bitLen + r2.bitLen)).expand =
          j2.expand ++ rs2.expand := by
        change p2.expand ++ r2.expand = j2.expand ++ rs2.expand
        rw [hrsExp2, hpExp2, hmExp2, List.append_assoc, List.append_assoc]
      by_cases heq : s1 = s2
      · subst heq
        have hcond : 2 * s1 + 1 > 0 ∧ 2 * s1 + 1 = 2 * s1 + 1 := ⟨by omega, rfl⟩
        have hvRes : SkewWeightsValid ((2 * (2 * s1 + 1) + 1) :: rest2) := by
          dsimp only [myersPushWeight] at hvalid'
          rw [if_pos rfl] at hvalid'
          exact hvalid'
        dsimp only [mkCatWithJump, myersPushWeight]
        rw [if_pos hcond, if_pos rfl]
        have hrsSound : BitLenSound (mkSimpleCat rs2 (mkSimpleCat rs1 r)) :=
          mkSimpleCat_bitLenSound hrs2 (mkSimpleCat_bitLenSound hrs1 hr)
        exact MyersSpineInv.catMerged _ r _ rs1 j2 rs2
          (mkSimpleCat rs2 (mkSimpleCat rs1 r)) (2 * s1 + 1) _ _ _ _ rest2
          p1 r1 p2 r2 rfl rfl hlInv hj1Inv hjInv2 hr hrsSound
          rfl hlExp hj1Exp (by omega) hvRes
      · have hne : ¬ (2 * s1 + 1 > 0 ∧ 2 * s1 + 1 = 2 * s2 + 1) := by omega
        have hneW : ¬ (2 * s1 + 1 = 2 * s2 + 1) := by omega
        have hvRes : SkewWeightsValid (1 :: (2 * s1 + 1) :: (2 * s2 + 1) :: rest2) := by
          dsimp only [myersPushWeight] at hvalid'
          rw [if_neg hneW] at hvalid'
          exact hvalid'
        dsimp only [mkCatWithJump, myersPushWeight]
        rw [if_neg hne, if_neg hneW]
        exact MyersSpineInv.catSingle _ r ((2 * s1 + 1) :: (2 * s2 + 1) :: rest2) hlInv hr hvRes

/-! ### 2B. Exact `O(log |D|)` `dropFront` Algorithm & Bit-For-Bit Semantic Proof -/

/-- Phase 2: Binary-split descent inside a single Myers skew-binary block of size `w = 2^K - 1`.
    At every step (`1` hop!), inspects `pred = l` and `mid = jump(l)`, halving the block size
    from `2^K - 1` to `2^{K-1} - 1`! Returns `(targetBits, hops)`. -/
def descendBlock (cur : BitSpineNode) (k : Nat) (fuel : Nat) : List Bool × Nat :=
  match fuel, cur with
  | 0, cur => (cur.expand.drop k, 1)
  | _ + 1, .leaf bits => (bits.drop k, 1)
  | fuel' + 1, .cat pred rhs _ _ js _ _ =>
    if js ≤ 1 then
      (rhs.expand.drop (k - pred.bitLen), 1)
    else if pred.bitLen ≤ k then
      (rhs.expand.drop (k - pred.bitLen), 1)
    else
      match pred with
      | .leaf bits => (bits.drop k ++ rhs.expand, 1)
      | .cat _ _ mid rsPred _ _ _ =>
        if k < mid.bitLen then
          let (res, h) := descendBlock mid k fuel'
          (res ++ (rsPred.expand ++ rhs.expand), h + 1)
        else
          let (res, h) := descendBlock pred k fuel'
          (res ++ rhs.expand, h + 1)

/-- Phase 1: Skew-binary jump scan along `jump` pointers, handing off to Phase 2 (`descendBlock`)
    the moment `jump.bitLen ≤ k`! Returns `(resultBits, hops)`. -/
def descendSpine (cur : BitSpineNode) (k : Nat) (fuel : Nat) : List Bool × Nat :=
  match fuel, cur with
  | 0, cur => (cur.expand.drop k, 1)
  | _ + 1, .leaf bits => (bits.drop k, 1)
  | fuel' + 1, .cat pred rhs jump rs js d bl =>
    if k < jump.bitLen then
      let (res, h) := descendSpine jump k fuel'
      (res ++ rs.expand, h + 1)
    else
      descendBlock (.cat pred rhs jump rs js d bl) k (log2Nat (js + 1))

/-- Full `LeftSpineJump` `dropFront(k)` with exact hop counter. -/
def leftSpineDropFront (u : BitSpineNode) (k : Nat) : List Bool × Nat :=
  if k == 0 then
    (u.expand, 0)
  else if u.bitLen ≤ k then
    ([], 1)
  else
    descendSpine u k (u.leftDepth + 1)

theorem list_drop_append_of_lt {α : Type} (xs ys : List α) {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).drop k = xs.drop k ++ ys := by
  rw [List.drop_append]
  have h0 : k - xs.length = 0 := by omega
  rw [h0, List.drop_zero]

theorem list_drop_append_of_le {α : Type} (xs ys : List α) {k : Nat} (hk : xs.length ≤ k) :
    (xs ++ ys).drop k = ys.drop (k - xs.length) := by
  rw [List.drop_append]
  have hnil : xs.drop k = [] := List.drop_eq_nil_of_le hk
  rw [hnil, List.nil_append]

/-- **Phase 2 Exactness & `≤ K` Hop Theorem (`descendBlock_correct_and_bound`)**:
    Inside any skew-binary block of leading weight `2^K - 1` (`K ≥ 1`) with `jump.bitLen ≤ k < cur.bitLen`,
    `descendBlock cur k K` computes the EXACT bit-for-bit suffix `cur.expand.drop k` in at most `K` hops! -/
theorem descendBlock_correct_and_bound :
    ∀ (K : Nat) (cur : BitSpineNode) (rest : List Nat) (k : Nat),
      1 ≤ K →
      MyersSpineInv cur ((2 ^ K - 1) :: rest) →
      cur.jumpBitLen ≤ k →
      k < cur.bitLen →
      (descendBlock cur k K).1 = cur.expand.drop k ∧
      (descendBlock cur k K).2 ≤ K
  | 0, _, _, _, hK, _, _, _ => by omega
  | 1, cur, rest, k, _, hinv, hjumpLe, _ => by
    generalize hws : (2 ^ 1 - 1) :: rest = ws at hinv
    cases hinv with
    | leaf _ => cases hws
    | catSingle pred rhs _ hpred hrhs _ =>
      have hpLen : pred.bitLen = pred.expand.length :=
        bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hpred)
      have hpredLeK : pred.bitLen ≤ k := hjumpLe
      unfold descendBlock
      simp only [Nat.le_refl, ↓reduceIte, BitSpineNode.expand]
      refine ⟨?_, trivial⟩
      rw [hpLen]
      symm
      exact list_drop_append_of_le pred.expand rhs.expand (by omega)
    | catMerged _ _ _ _ _ _ _ s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsPos _ =>
      have hhead : 1 = 2 * s + 1 := by
        injection hws with h1 _
      omega
  | K' + 2, cur, rest, k, _, hinv, hjumpLe, _ => by
    generalize hws : (2 ^ (K' + 2) - 1) :: rest = ws at hinv
    cases hinv with
    | leaf _ => cases hws
    | catSingle _ _ _ _ _ _ =>
      have hhead : 2 ^ (K' + 2) - 1 = 1 := by
        injection hws with h1 _
      have hp : 4 ≤ 2 ^ (K' + 2) := pow2_le_pow2 (show 2 ≤ K' + 2 by omega)
      omega
    | @catMerged pred rhs mid rsPred jump rsMid rsMerged s dPred blPred dMid blMid rest'
        pPred rPred pMid rMid hpredEq hmidEq hpredInv hmidInv hjumpInv hrhs hrs
        hrsExp hpredExp hmidExp hsPos hvalid =>
      have hhead : 2 ^ (K' + 2) - 1 = 2 * s + 1 := by
        injection hws with h1 _
      have hrestEq : rest = rest' := by
        injection hws with _ h2
      subst hrestEq
      have hsVal : s = 2 ^ (K' + 1) - 1 := by
        have hp : 1 ≤ 2 ^ (K' + 1) := Nat.one_le_two_pow
        have h2 : 2 ^ (K' + 2) = 2 * 2 ^ (K' + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hjsGt1 : ¬ (2 * s + 1 ≤ 1) := by omega
      have hpredLen : pred.bitLen = pred.expand.length :=
        bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hpredInv)
      have hmidLen : mid.bitLen = mid.expand.length :=
        bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hmidInv)
      unfold descendBlock
      simp only [hjsGt1, ↓reduceIte]
      by_cases hkPred : pred.bitLen ≤ k
      · simp only [hkPred, ↓reduceIte, BitSpineNode.expand]
        refine ⟨?_, by omega⟩
        rw [hpredLen]
        symm
        exact list_drop_append_of_le pred.expand rhs.expand (by omega)
      · simp only [hkPred, ↓reduceIte]
        have hkLtPred : k < pred.bitLen := by omega
        have hmidJumpLe : mid.jumpBitLen ≤ k := by
          rw [hmidEq]; exact hjumpLe
        have hpredJumpEq : pred.jumpBitLen = mid.bitLen := by
          rw [hpredEq]; rfl
        rw [hpredEq]
        simp only
        by_cases hkMid : k < mid.bitLen
        · simp only [hkMid, ↓reduceIte]
          have hmidInv' : MyersSpineInv mid ((2 ^ (K' + 1) - 1) :: rest) := by
            rw [← hsVal]; exact hmidInv
          have ih := descendBlock_correct_and_bound (K' + 1) mid rest k (by omega)
            hmidInv' hmidJumpLe hkMid
          refine ⟨?_, by omega⟩
          rw [ih.1]
          change mid.expand.drop k ++ (rsPred.expand ++ rhs.expand) =
            ((BitSpineNode.cat pPred rPred mid rsPred s dPred blPred).expand ++ rhs.expand).drop k
          rw [← hpredEq, hpredExp, List.append_assoc]
          symm
          exact list_drop_append_of_lt mid.expand (rsPred.expand ++ rhs.expand) (by omega)
        · simp only [hkMid, ↓reduceIte]
          have hpredInv' : MyersSpineInv pred ((2 ^ (K' + 1) - 1) :: (s :: rest)) := by
            rw [← hsVal]; exact hpredInv
          have hpredJumpLe : pred.jumpBitLen ≤ k := by
            rw [hpredJumpEq]; omega
          rw [← hpredEq]
          have ih := descendBlock_correct_and_bound (K' + 1) pred (s :: rest) k (by omega)
            hpredInv' hpredJumpLe hkLtPred
          refine ⟨?_, by omega⟩
          rw [ih.1]
          simp only [BitSpineNode.expand]
          symm
          exact list_drop_append_of_lt pred.expand rhs.expand (by omega)

/-- **Phase 1 + Phase 2 Exactness & Hop Bound Theorem (`descendSpine_correct_and_bound`)**:
    For any `cur` with skew-binary weight list `ws`, `listSum ws ≤ D`, and `fuel ≥ ws.length + 1`:
    `descendSpine cur k fuel` produces `cur.expand.drop k` bit-for-bit in at most
    `(ws.length - 1) + (log2Nat (D + 1) + 1)` hops! -/
theorem descendSpine_correct_and_bound :
    ∀ (ws : List Nat) (cur : BitSpineNode) (k fuel D : Nat),
      MyersSpineInv cur ws →
      listSum ws ≤ D →
      ws.length + 1 ≤ fuel →
      k < cur.bitLen →
      (descendSpine cur k fuel).1 = cur.expand.drop k ∧
      (descendSpine cur k fuel).2 ≤
        if ws.isEmpty then 1 else (ws.length - 1) + (log2Nat (D + 1) + 1)
  | [], cur, k, fuel, _, hinv, _, hfuel, _ => by
    cases hinv with
    | leaf bits =>
      cases fuel with
      | zero => omega
      | succ fuel' =>
        simp [descendSpine, BitSpineNode.expand]
  | w :: rest, cur, k, fuel, D, hinv, hsumD, hfuel, hkLt => by
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hwValid : IsSkewWeight w := by
        have hv := myersSpineInv_valid hinv
        cases rest with
        | nil => exact hv
        | cons _ _ => exact hv.1
      rcases hwValid with ⟨K, hKpos, hwEq⟩
      have hK_le : K ≤ log2Nat (D + 1) := by
        have hwLeD : 2 ^ K - 1 ≤ D := by
          simp only [listSum] at hsumD
          omega
        exact skewWeight_exp_le_log2 hwLeD
      rcases myersSpineInv_cons_decompose hinv with ⟨pred, rhs, jump, rs, d, bl, hcurEq, hjumpInv, hexpEq, _⟩
      subst hcurEq
      unfold descendSpine
      by_cases hkJump : k < jump.bitLen
      · simp only [hkJump, ↓reduceIte]
        have hsumRest : listSum rest ≤ D := by
          simp only [listSum] at hsumD; omega
        have hfuelRest : rest.length + 1 ≤ fuel' := by
          simp only [List.length_cons] at hfuel; omega
        have ih := descendSpine_correct_and_bound rest jump k fuel' D hjumpInv hsumRest hfuelRest hkJump
        have hjumpLen : jump.bitLen = jump.expand.length :=
          bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hjumpInv)
        refine ⟨?_, ?_⟩
        · rw [ih.1, hexpEq]
          symm
          exact list_drop_append_of_lt jump.expand rs.expand (by omega)
        · cases rest with
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte] at ih
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons,
                       List.length_nil]
            omega
          | cons w2 rest2 =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
            omega
      · simp only [hkJump, ↓reduceIte]
        have hlogW : log2Nat (w + 1) = K := by
          rw [hwEq]
          have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
          have hadd : 2 ^ K - 1 + 1 = 2 ^ K := by omega
          rw [hadd, log2Nat_pow2]
        rw [hlogW]
        have hinvK : MyersSpineInv (.cat pred rhs jump rs w d bl) ((2 ^ K - 1) :: rest) := by
          rw [← hwEq]; exact hinv
        have hblk := descendBlock_correct_and_bound K (.cat pred rhs jump rs w d bl) rest k hKpos
          hinvK (show jump.bitLen ≤ k by omega) hkLt
        refine ⟨hblk.1, ?_⟩
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- **HEADLINE THEOREM 2B (`left_spine_drop_front_olog_hops`)**:
    For ANY bit-SLP `u` satisfying the Myers skew-binary `LeftSpineJump` invariant of left-spine
    depth `D = u.leftDepth` (including depth-500 `Fibonacci_500` with `> 10^{100}` bits!) and
    ANY drop offset `k : Nat`:
    1. **Exact bit-for-bit semantic preservation**: `(leftSpineDropFront u k).1 = u.expand.drop k`
    2. **Exact `O(log |D|)` hop bound**:
       `(leftSpineDropFront u k).2 ≤ 2 * log2Nat (D + 1) + 2`! -/
theorem left_spine_drop_front_olog_hops {u : BitSpineNode} {ws : List Nat}
    (hinv : MyersSpineInv u ws) (k : Nat) :
    (leftSpineDropFront u k).1 = u.expand.drop k ∧
    (leftSpineDropFront u k).2 ≤ 2 * log2Nat (u.leftDepth + 1) + 2 := by
  have hbitLen : u.bitLen = u.expand.length :=
    bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hinv)
  have hdepth : u.leftDepth = listSum ws := myersSpineInv_leftDepth hinv
  have hwsLen : ws.length ≤ log2Nat (u.leftDepth + 1) + 1 := by
    rw [hdepth]
    exact skewWeights_len_le_log2 (myersSpineInv_valid hinv)
  have hwsLeDepth : ws.length ≤ u.leftDepth := by
    rw [hdepth]
    have haux : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ listSum l := by
      intro l
      induction l with
      | nil => intro _; simp [listSum]
      | cons x xs ih =>
        intro hx
        have h1 : 1 ≤ x := hx x (by simp)
        have h2 : xs.length ≤ listSum xs := ih (fun y hy => hx y (by simp [hy]))
        simp only [List.length_cons, listSum]
        omega
    apply haux
    have hv := myersSpineInv_valid hinv
    have hincPos : ∀ l : List Nat, SkewStrictlyInc l → ∀ x ∈ l, 1 ≤ x := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons a rest ih =>
        cases rest with
        | nil =>
          intro ha x hx
          simp only [List.mem_singleton] at hx
          subst hx; exact isSkewWeight_pos ha
        | cons b rest' =>
          intro ⟨ha, _, hrest⟩ x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact isSkewWeight_pos ha
          · exact ih hrest x hmem
    cases ws with
    | nil => intro _ h; cases h
    | cons a rest =>
      cases rest with
      | nil =>
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx; exact isSkewWeight_pos hv
      | cons b rest' =>
        rcases hv with ⟨ha, _, hinc⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact isSkewWeight_pos ha
        · exact hincPos (b :: rest') hinc x hmem
  unfold leftSpineDropFront
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨List.drop_zero.symm, Nat.zero_le _⟩
  · have hbeq : (k == 0) = false := by
      cases h : (k == 0)
      · rfl
      · exact False.elim (hk0 (beq_iff_eq.mp h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hkGe : u.bitLen ≤ k
    · simp only [hkGe, ↓reduceIte]
      refine ⟨?_, by omega⟩
      symm
      exact List.drop_eq_nil_of_le (by omega)
    · simp only [hkGe, ↓reduceIte]
      have hkLt : k < u.bitLen := by omega
      have hdesc := descendSpine_correct_and_bound ws u k (u.leftDepth + 1) u.leftDepth
        hinv (by omega) (by omega) hkLt
      refine ⟨hdesc.1, ?_⟩
      cases ws with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte] at hdesc
        omega
      | cons w rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hdesc
        omega

/-! ### 2C. Concrete `Fibonacci_500` Instantiation (`> 10^{100}` bits, `≤ 18 ≤ 24` Hops!) & `MatrixSLP` Bridge -/

/-- Exact Fibonacci bit-length recurrence (`fibLen 0 = 1`, `fibLen 1 = 1`, `fibLen (n+2) = fibLen (n+1) + fibLen n`). -/
def fibLen : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => fibLen (n + 1) + fibLen n

/-- Constructive linear-time `O(n)` Fibonacci bit-SLP spine builder using `mkCatWithJump`! -/
def fibSpinePair : Nat → BitSpineNode × BitSpineNode
  | 0 => (.leaf [true], .leaf [false])
  | n + 1 =>
      let (a, b) := fibSpinePair n
      (mkCatWithJump a b, a)

def fibWeightsPair : Nat → List Nat × List Nat
  | 0 => ([], [])
  | n + 1 =>
      let (wa, _) := fibWeightsPair n
      (myersPushWeight wa, wa)

theorem fibSpinePair_invariant (n : Nat) :
    MyersSpineInv (fibSpinePair n).1 (fibWeightsPair n).1 ∧
    MyersSpineInv (fibSpinePair n).2 (fibWeightsPair n).2 ∧
    (fibSpinePair n).1.leftDepth = n ∧
    (fibSpinePair n).1.bitLen = fibLen (n + 1) ∧
    (fibSpinePair n).2.bitLen = fibLen n := by
  induction n with
  | zero =>
    refine ⟨MyersSpineInv.leaf [true], MyersSpineInv.leaf [false], rfl, rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨ha, hb, hd, hla, hlb⟩
    simp only [fibSpinePair, fibWeightsPair]
    have hcat := myers_skew_jump_invariant ha (myersSpineInv_bitLenSound hb)
    have hdep : (mkCatWithJump (fibSpinePair n).1 (fibSpinePair n).2).leftDepth = n + 1 := by
      rw [mkCatWithJump_leftDepth, hd]
    have hlen : (mkCatWithJump (fibSpinePair n).1 (fibSpinePair n).2).bitLen = fibLen (n + 2) := by
      rw [bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hcat),
          mkCatWithJump_expand, List.length_append,
          ← bitLenSound_eq_expand_length (myersSpineInv_bitLenSound ha),
          ← bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hb),
          hla, hlb]
      rfl
    exact ⟨hcat, ha, hdep, hlen, hla⟩

theorem fibLen_step5_ge_10 (n : Nat) : 10 * fibLen (n + 1) ≤ fibLen (n + 6) := by
  have h1 : fibLen (n + 6) = fibLen (n + 5) + fibLen (n + 4) := rfl
  have h2 : fibLen (n + 5) = fibLen (n + 4) + fibLen (n + 3) := rfl
  have h3 : fibLen (n + 4) = fibLen (n + 3) + fibLen (n + 2) := rfl
  have h4 : fibLen (n + 3) = fibLen (n + 2) + fibLen (n + 1) := rfl
  have h5 : fibLen (n + 2) = fibLen (n + 1) + fibLen n := rfl
  have hdouble : fibLen (n + 1) ≤ 2 * fibLen n := by
    cases n with
    | zero => decide
    | succ m =>
      have ha : fibLen (m + 1 + 1) = fibLen (m + 1) + fibLen m := rfl
      have hmono : ∀ j : Nat, fibLen j ≤ fibLen (j + 1) := by
        intro j
        cases j with
        | zero => decide
        | succ j' =>
          change fibLen (j' + 1) ≤ fibLen (j' + 1) + fibLen j'
          omega
      have hm := hmono m
      omega
  omega

theorem fibLen_5m_succ_gt_pow10 : ∀ m : Nat, 1 ≤ m → 10 ^ m < fibLen (5 * m + 1)
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := fibLen_5m_succ_gt_pow10 (m + 1) (by omega)
    have hstep := fibLen_step5_ge_10 (5 * (m + 1))
    have hidx : 5 * (m + 2) + 1 = 5 * (m + 1) + 6 := by omega
    rw [hidx, Nat.pow_succ]
    omega

/-- **Concrete `Fibonacci_500` Verification Theorem**:
    The flat-slab depth-500 `Fibonacci_500` bit-SLP (`fibSpinePair 500`):
    1. Has exact `leftDepth = 500` and unfolded bit-length `> 10^{100}` bits!
    2. For EVERY drop offset `k : Nat`, `leftSpineDropFront (fibSpinePair 500).1 k` returns
       the exact bit-for-bit suffix in **`≤ 18` hops** (`≤ 24` hops, matching Sprint 34K)! -/
theorem fibonacci_500_olog_hops_and_exceeds_10_pow_100 :
    let F500 := (fibSpinePair 500).1
    F500.leftDepth = 500 ∧
    10 ^ 100 < F500.bitLen ∧
    ∀ k : Nat,
      (leftSpineDropFront F500 k).1 = F500.expand.drop k ∧
      (leftSpineDropFront F500 k).2 ≤ 18 ∧
      (leftSpineDropFront F500 k).2 ≤ 24 := by
  intro F500
  have h500 := fibSpinePair_invariant 500
  change MyersSpineInv F500 (fibWeightsPair 500).1 ∧
    MyersSpineInv (fibSpinePair 500).2 (fibWeightsPair 500).2 ∧
    F500.leftDepth = 500 ∧
    F500.bitLen = fibLen 501 ∧
    (fibSpinePair 500).2.bitLen = fibLen 500 at h500
  rcases h500 with ⟨hinv, _, hdep, hlen, _⟩
  have h100 : 10 ^ 100 < fibLen 501 := fibLen_5m_succ_gt_pow10 100 (by omega)
  have hlog501 : log2Nat (500 + 1) = 8 :=
    log2Nat_eq_of_bounds (show 2 ^ 8 ≤ 501 by decide) (show 501 < 2 ^ 9 by decide)
  refine ⟨hdep, by rw [hlen]; exact h100, ?_⟩
  intro k
  have hdrop := left_spine_drop_front_olog_hops hinv k
  rw [hdep, hlog501] at hdrop
  exact ⟨hdrop.1, hdrop.2, by omega⟩

/-! ### 2D. Direct Semantic Bridge from Sprint `33E`'s `MatrixSLP` to Flat-Slab `BitSpineNode` -/

/-- Minimal `MatrixSLP` AST matching Sprint `33E` (`empty`, `bit`, `cat`, `rep`) compiled
    directly to flat-slab `BitSpineNode` with Myers skew-binary jumps! -/
inductive MatrixSLPExpr where
  | empty : MatrixSLPExpr
  | bit   (b : Bool) : MatrixSLPExpr
  | cat   (a b : MatrixSLPExpr) : MatrixSLPExpr
  | rep   (a : MatrixSLPExpr) (e : Nat) : MatrixSLPExpr
  deriving DecidableEq, Repr

def MatrixSLPExpr.expand : MatrixSLPExpr → List Bool
  | .empty => []
  | .bit b => [b]
  | .cat a b => a.expand ++ b.expand
  | .rep _ 0 => []
  | .rep a (e + 1) => a.expand ++ (MatrixSLPExpr.rep a e).expand

def compileRepToSlab (base : BitSpineNode) : Nat → BitSpineNode
  | 0 => .leaf []
  | e + 1 => mkCatWithJump (compileRepToSlab base e) base

def compileMatrixSLPToSlab : MatrixSLPExpr → BitSpineNode
  | .empty => .leaf []
  | .bit b => .leaf [b]
  | .cat a b => mkCatWithJump (compileMatrixSLPToSlab a) (compileMatrixSLPToSlab b)
  | .rep a e => compileRepToSlab (compileMatrixSLPToSlab a) e

theorem compileRepToSlab_exact (base : BitSpineNode) (hb : BitLenSound base) :
    ∀ (a : MatrixSLPExpr) (e : Nat),
      base.expand = a.expand →
      ∃ ws : List Nat,
        MyersSpineInv (compileRepToSlab base e) ws ∧
        (compileRepToSlab base e).expand = (MatrixSLPExpr.rep a e).expand := by
  intro a e hbase
  induction e with
  | zero =>
    exact ⟨[], MyersSpineInv.leaf [], by simp [compileRepToSlab, BitSpineNode.expand, MatrixSLPExpr.expand]⟩
  | succ e ih =>
    rcases ih with ⟨ws, hinv, hexp⟩
    refine ⟨myersPushWeight ws, myers_skew_jump_invariant hinv hb, ?_⟩
    simp only [compileRepToSlab, mkCatWithJump_expand, hexp, hbase, MatrixSLPExpr.expand]
    have hcomm : ∀ n : Nat, (MatrixSLPExpr.rep a n).expand ++ a.expand =
        a.expand ++ (MatrixSLPExpr.rep a n).expand := by
      intro n
      induction n with
      | zero => simp [MatrixSLPExpr.expand]
      | succ n ihn =>
        simp only [MatrixSLPExpr.expand, List.append_assoc, ihn]
    exact hcomm e

/-- **MatrixSLP-to-FlatSlab Exact Compilation Theorem**:
    Every `MatrixSLPExpr` compiles into a flat-slab `BitSpineNode` preserving BOTH the Myers
    skew-binary `LeftSpineJump` invariant AND exact bit-for-bit expansion (and exact `HybridBitLen`)! -/
theorem matrixSLP_to_flatSlab_exact (m : MatrixSLPExpr) :
    ∃ ws : List Nat,
      MyersSpineInv (compileMatrixSLPToSlab m) ws ∧
      (compileMatrixSLPToSlab m).expand = m.expand ∧
      (HybridBitLen.ofNat (compileMatrixSLPToSlab m).bitLen).toNat = m.expand.length := by
  induction m with
  | empty =>
    exact ⟨[], MyersSpineInv.leaf [], by simp [compileMatrixSLPToSlab, BitSpineNode.expand, MatrixSLPExpr.expand],
           by simp [compileMatrixSLPToSlab, BitSpineNode.bitLen, MatrixSLPExpr.expand, HybridBitLen.toNat_ofNat]⟩
  | bit b =>
    exact ⟨[], MyersSpineInv.leaf [b], by simp [compileMatrixSLPToSlab, BitSpineNode.expand, MatrixSLPExpr.expand],
           by simp [compileMatrixSLPToSlab, BitSpineNode.bitLen, MatrixSLPExpr.expand, HybridBitLen.toNat_ofNat]⟩
  | cat a b iha ihb =>
    rcases iha with ⟨wsa, ha, hea, _⟩
    rcases ihb with ⟨_, hb, heb, _⟩
    have hcat := myers_skew_jump_invariant ha (myersSpineInv_bitLenSound hb)
    have hexp : (compileMatrixSLPToSlab (.cat a b)).expand = (MatrixSLPExpr.cat a b).expand := by
      simp only [compileMatrixSLPToSlab, mkCatWithJump_expand, MatrixSLPExpr.expand, hea, heb]
    have hlen : (HybridBitLen.ofNat (compileMatrixSLPToSlab (.cat a b)).bitLen).toNat =
        (MatrixSLPExpr.cat a b).expand.length := by
      rw [HybridBitLen.toNat_ofNat, ← hexp]
      exact bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hcat)
    exact ⟨myersPushWeight wsa, hcat, hexp, hlen⟩
  | rep a e iha =>
    rcases iha with ⟨_, ha, hea, _⟩
    rcases compileRepToSlab_exact (compileMatrixSLPToSlab a) (myersSpineInv_bitLenSound ha) a e hea
      with ⟨ws, hinv, hexp⟩
    refine ⟨ws, hinv, hexp, ?_⟩
    rw [HybridBitLen.toNat_ofNat]
    change (compileRepToSlab (compileMatrixSLPToSlab a) e).bitLen = (MatrixSLPExpr.rep a e).expand.length
    rw [bitLenSound_eq_expand_length (myersSpineInv_bitLenSound hinv), hexp]

/-! ============================================================================
    PART 3 — Exact `lead0` Packed Metadata, `sh_∞` Coboundary Propagation, &
             `DyadInt` Early-Exit `Beta` & `COMM` Hardware Soundness
    ============================================================================ -/

/-! ### 3A. Exact `lead0` Packed `(pop0, push0)` `u16` Arithmetic & `LEAD0_NONE` Sentinel -/

/-- Exact run of `n` leading `0` bits (`false`). -/
def zeros : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeros n

theorem zeros_add : ∀ (a b : Nat), zeros (a + b) = zeros a ++ zeros b
  | 0, b => by simp [zeros]
  | a + 1, b => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp only [zeros, List.cons_append]
    rw [zeros_add a b]

/-- `e`-fold functional iteration `f^e`. -/
def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | e + 1, x => f (iterFun f e x)

theorem iterFun_succ_right {α : Type} (f : α → α) :
    ∀ (e : Nat) (x : α), iterFun f (e + 1) x = iterFun f e (f x)
  | 0, _ => rfl
  | e + 1, x => by
    change f (iterFun f (e + 1) x) = f (iterFun f e (f x))
    rw [iterFun_succ_right f e x]

/-- Exact leading-`0` affine skip specification `(pop0 = a, push0 = b)`:
    for EVERY tail `rest`, `f (0^a ++ rest) = 0^b ++ rest`. -/
def Lead0Spec (f : List Bool → List Bool) (a b : Nat) : Prop :=
  ∀ rest : List Bool, f (zeros a ++ rest) = zeros b ++ rest

/-- Hardware packed `u32` soundness specification with `LEAD0_NONE = u32::MAX` overflow sentinel:
    whenever `unpackLead0 packed = some (a, b)`, `Lead0Spec f a b` holds EXACTLY;
    when `packed = LEAD0_NONE_U32`, the hardware disables the fast-path safely! -/
def Lead0PackedSpec (f : List Bool → List Bool) (packed : UInt32) : Prop :=
  ∀ a b : Nat, unpackLead0 packed = some (a, b) → Lead0Spec f a b

/-- Raw `O(1)` leading-`0` composition `(a1, b1) ∘ (a2, b2)` (`layer1.rs:53-59`). -/
def composeLead0Raw (a1 b1 a2 b2 : Nat) : Nat × Nat :=
  if a2 ≤ b1 then (a1, b2 + (b1 - a2)) else (a1 + (a2 - b1), b2)

/-- Hardware packed `u32` composition with exact `LEAD0_NONE` overflow sentinel. -/
def composeLead0Packed (p1 p2 : UInt32) : UInt32 :=
  match unpackLead0 p1, unpackLead0 p2 with
  | some (a1, b1), some (a2, b2) =>
      let (a, b) := composeLead0Raw a1 b1 a2 b2
      packLead0 a b
  | _, _ => LEAD0_NONE_U32

/-- Hardware packed `u32` reversal `(a, b) ↦ (b, a)` (`Rev` / `rev = true`). -/
def revLead0Packed (p : UInt32) : UInt32 :=
  match unpackLead0 p with
  | some (a, b) => packLead0 b a
  | none => LEAD0_NONE_U32

/-- Raw closed-form `O(1)` power `(a, b)^e` (`layer1.rs:63-91`). -/
def powLead0Raw (a b e : Nat) : Nat × Nat :=
  if e = 0 then (0, 0)
  else if a = b then (a, b)
  else if a < b then (a, a + (b - a) * e)
  else (b + (a - b) * e, b)

/-- Hardware packed `u32` power with exact `LEAD0_NONE` overflow sentinel. -/
def powLead0Packed (p : UInt32) (e : Nat) : UInt32 :=
  if e = 0 then packLead0 0 0
  else
    match unpackLead0 p with
    | some (a, b) =>
        let (a', b') := powLead0Raw a b e
        packLead0 a' b'
    | none => LEAD0_NONE_U32

theorem compose_lead0_raw_sound {f g : List Bool → List Bool} {a1 b1 a2 b2 : Nat}
    (hf : Lead0Spec f a1 b1) (hg : Lead0Spec g a2 b2) :
    Lead0Spec (fun w => g (f w)) (composeLead0Raw a1 b1 a2 b2).1 (composeLead0Raw a1 b1 a2 b2).2 := by
  unfold composeLead0Raw Lead0Spec at *
  by_cases h : a2 ≤ b1
  · simp only [h, ↓reduceIte]
    intro rest
    rw [hf rest]
    have hsplit : zeros b1 ++ rest = zeros a2 ++ (zeros (b1 - a2) ++ rest) := by
      rw [← List.append_assoc, ← zeros_add]
      congr 2; omega
    rw [hsplit, hg (zeros (b1 - a2) ++ rest), ← List.append_assoc, ← zeros_add]
  · simp only [h, ↓reduceIte]
    intro rest
    rw [zeros_add, List.append_assoc, hf (zeros (a2 - b1) ++ rest), ← List.append_assoc, ← zeros_add]
    have ha2 : b1 + (a2 - b1) = a2 := by omega
    rw [ha2, hg rest]

/-- **HEADLINE THEOREM 3A (`compose_lead0_sound`)**:
    Hardware packed `(pop0, push0)` `u16` composition with `LEAD0_NONE = u32::MAX` overflow
    sentinel is 100% semantically sound: zero silent `u16` wraparound, exact preservation
    on all non-overflowing compositions! -/
theorem compose_lead0_sound {f g : List Bool → List Bool} {p1 p2 : UInt32}
    (hf : Lead0PackedSpec f p1) (hg : Lead0PackedSpec g p2) :
    Lead0PackedSpec (fun w => g (f w)) (composeLead0Packed p1 p2) := by
  unfold Lead0PackedSpec composeLead0Packed
  intro a b hunp
  cases hp1 : unpackLead0 p1 with
  | none =>
    simp [hp1, unpackLead0_none] at hunp
  | some ab1 =>
    cases hp2 : unpackLead0 p2 with
    | none =>
      simp [hp1, hp2, unpackLead0_none] at hunp
    | some ab2 =>
      rcases ab1 with ⟨a1, b1⟩
      rcases ab2 with ⟨a2, b2⟩
      simp only [hp1, hp2] at hunp
      have hraw := compose_lead0_raw_sound (hf a1 b1 hp1) (hg a2 b2 hp2)
      let res := composeLead0Raw a1 b1 a2 b2
      change unpackLead0 (packLead0 res.1 res.2) = some (a, b) at hunp
      by_cases hov : res.1 < U16_MAX_NAT ∧ res.2 < U16_MAX_NAT
      · rw [unpackLead0_packLead0 hov.1 hov.2] at hunp
        injection hunp with hpEq
        have ha : res.1 = a := congrArg Prod.fst hpEq
        have hb : res.2 = b := congrArg Prod.snd hpEq
        rw [← ha, ← hb]
        exact hraw
      · have hdisj : U16_MAX_NAT ≤ res.1 ∨ U16_MAX_NAT ≤ res.2 := by omega
        rw [(packLead0_overflow hdisj).2] at hunp
        cases hunp

/-- Exact hardware packed reversal soundness (`rev_lead0_sound`). -/
theorem rev_lead0_sound {f fInv : List Bool → List Bool} {p : UInt32}
    (hinv : ∀ w, fInv (f w) = w) (hf : Lead0PackedSpec f p) :
    Lead0PackedSpec fInv (revLead0Packed p) := by
  unfold Lead0PackedSpec revLead0Packed
  intro a b hunp
  cases hp : unpackLead0 p with
  | none =>
    simp [hp, unpackLead0_none] at hunp
  | some ab =>
    rcases ab with ⟨a0, b0⟩
    simp only [hp] at hunp
    by_cases hov : b0 < U16_MAX_NAT ∧ a0 < U16_MAX_NAT
    · rw [unpackLead0_packLead0 hov.1 hov.2] at hunp
      injection hunp with hpEq
      have ha : b0 = a := congrArg Prod.fst hpEq
      have hb : a0 = b := congrArg Prod.snd hpEq
      subst ha; subst hb
      intro rest
      have h1 := hf a0 b0 hp rest
      calc fInv (zeros b0 ++ rest) = fInv (f (zeros a0 ++ rest)) := by rw [h1]
        _ = zeros a0 ++ rest := hinv _
    · have hdisj : U16_MAX_NAT ≤ b0 ∨ U16_MAX_NAT ≤ a0 := by omega
      rw [(packLead0_overflow hdisj).2] at hunp
      cases hunp

theorem pow_lead0_raw_sound {f : List Bool → List Bool} {a b : Nat}
    (hf : Lead0Spec f a b) :
    ∀ e : Nat, Lead0Spec (iterFun f e) (powLead0Raw a b e).1 (powLead0Raw a b e).2 := by
  intro e
  by_cases he0 : e = 0
  · subst he0
    unfold powLead0Raw Lead0Spec
    simp [zeros, iterFun]
  · by_cases hab : a = b
    · subst hab
      unfold powLead0Raw
      simp only [he0, ↓reduceIte]
      intro rest
      induction e with
      | zero => exact False.elim (he0 rfl)
      | succ e' ih =>
        cases e' with
        | zero => exact hf rest
        | succ e'' =>
          change f (iterFun f (e'' + 1) (zeros a ++ rest)) = zeros a ++ rest
          rw [ih (by omega), hf rest]
    · by_cases hlt : a < b
      · unfold powLead0Raw
        simp only [he0, hab, hlt, ↓reduceIte]
        have hmain : ∀ n : Nat, 1 ≤ n →
            Lead0Spec (iterFun f n) a (a + (b - a) * n) := by
          intro n hn
          induction n with
          | zero => omega
          | succ n' ih =>
            cases n' with
            | zero =>
              intro rest
              have hbe : a + (b - a) * 1 = b := by omega
              rw [hbe]
              exact hf rest
            | succ n'' =>
              intro rest
              change f (iterFun f (n'' + 1) (zeros a ++ rest)) =
                zeros (a + (b - a) * (n'' + 2)) ++ rest
              rw [ih (by omega) rest]
              rw [zeros_add, List.append_assoc, hf (zeros ((b - a) * (n'' + 1)) ++ rest),
                  ← List.append_assoc, ← zeros_add]
              have hsum : b + (b - a) * (n'' + 1) = a + (b - a) * (n'' + 2) := by
                rw [Nat.mul_succ (b - a) (n'' + 1)]; omega
              rw [hsum]
        exact hmain e (by omega)
      · unfold powLead0Raw
        simp only [he0, hab, hlt, ↓reduceIte]
        have hgt : b < a := by omega
        have hmain : ∀ n : Nat, 1 ≤ n →
            Lead0Spec (iterFun f n) (b + (a - b) * n) b := by
          intro n hn
          induction n with
          | zero => omega
          | succ n' ih =>
            cases n' with
            | zero =>
              intro rest
              have hae : b + (a - b) * 1 = a := by omega
              rw [hae]
              exact hf rest
            | succ n'' =>
              intro rest
              rw [iterFun_succ_right]
              have hsplit : b + (a - b) * (n'' + 2) = a + (a - b) * (n'' + 1) := by
                rw [Nat.mul_succ]; omega
              rw [hsplit, zeros_add, List.append_assoc,
                  hf (zeros ((a - b) * (n'' + 1)) ++ rest),
                  ← List.append_assoc, ← zeros_add]
              exact ih (by omega) rest
        exact hmain e (by omega)

/-- **HEADLINE THEOREM 3B (`pow_lead0_sound`)**:
    Hardware packed closed-form `O(1)` power `powLead0Packed` with `LEAD0_NONE = u32::MAX`
    overflow sentinel is 100% semantically sound for ALL exponents `e : Nat`! -/
theorem pow_lead0_sound {f : List Bool → List Bool} {p : UInt32}
    (hf : Lead0PackedSpec f p) (e : Nat) :
    Lead0PackedSpec (iterFun f e) (powLead0Packed p e) := by
  unfold Lead0PackedSpec powLead0Packed
  intro a b hunp
  by_cases he0 : e = 0
  · subst he0
    simp only [↓reduceIte] at hunp
    rw [unpackLead0_packLead0 (by unfold U16_MAX_NAT; omega) (by unfold U16_MAX_NAT; omega)] at hunp
    injection hunp with hpEq
    have ha : 0 = a := congrArg Prod.fst hpEq
    have hb : 0 = b := congrArg Prod.snd hpEq
    subst ha; subst hb
    intro rest; rfl
  · simp only [he0, ↓reduceIte] at hunp
    cases hp : unpackLead0 p with
    | none =>
      simp [hp, unpackLead0_none] at hunp
    | some ab =>
      rcases ab with ⟨a0, b0⟩
      simp only [hp] at hunp
      have hraw := pow_lead0_raw_sound (hf a0 b0 hp) e
      let res := powLead0Raw a0 b0 e
      change unpackLead0 (packLead0 res.1 res.2) = some (a, b) at hunp
      by_cases hov : res.1 < U16_MAX_NAT ∧ res.2 < U16_MAX_NAT
      · rw [unpackLead0_packLead0 hov.1 hov.2] at hunp
        injection hunp with hpEq
        have ha : res.1 = a := congrArg Prod.fst hpEq
        have hb : res.2 = b := congrArg Prod.snd hpEq
        rw [← ha, ← hb]
        exact hraw
      · have hdisj : U16_MAX_NAT ≤ res.1 ∨ U16_MAX_NAT ≤ res.2 := by omega
        rw [(packLead0_overflow hdisj).2] at hunp
        cases hunp

/-- Exact `O(1)` `Beta` fast-path soundness (`layer0.rs:1580` `lo == 0 && pop0 == 0`):
    when `unpackLead0 packed = some (0, q)` at `lo = 0`, EVERY slot-0 input stays at slot `0`! -/
theorem lead0_beta_o1_skip_sound {g : Nat × List Bool → Nat × List Bool} {p : UInt32}
    (hg : ∀ a b, unpackLead0 p = some (a, b) → ∀ rest, g (0, zeros a ++ rest) = (0, zeros b ++ rest))
    {q : Nat} (hq : unpackLead0 p = some (0, q)) :
    ∀ w : List Bool, (g (0, w)).1 = 0 ∧ (g (0, w)).2 = zeros q ++ w := by
  intro w
  have h := hg 0 q hq w
  simp only [zeros, List.nil_append] at h
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ### 3B. Exact `sh_∞` Coboundary Propagation & Tropical Bounding-Box Soundness -/

/-- Symbolic Layer-1 Rope AST mirroring `L1RopeSlot64` (`Id`, `BShift`, `Lift`, `Rev`, `Cat`, `Pow`). -/
inductive RopeExpr where
  | id     : RopeExpr
  | bshift (m k : Nat) (towardsB : Bool) : RopeExpr
  | lift   (d : Nat) (r : RopeExpr) : RopeExpr
  | rev    (r : RopeExpr) : RopeExpr
  | cat    (r1 r2 : RopeExpr) : RopeExpr
  | pow    (r : RopeExpr) (e : Nat) : RopeExpr
  deriving DecidableEq, Repr

/-- Exact asymptotic shift homomorphism `sh_∞ : RopeExpr → Int` (`L1RopeSlot64.bboxSh`). -/
def shInf : RopeExpr → Int
  | .id => 0
  | .bshift _ k towardsB => if towardsB then -(k : Int) else (k : Int)
  | .lift _ r => shInf r
  | .rev r => -(shInf r)
  | .cat r1 r2 => shInf r1 + shInf r2
  | .pow r e => (e : Int) * shInf r

/-- **HEADLINE THEOREMS 3C (`sh_inf_cat_add`, `sh_inf_rev_neg`, `sh_inf_pow_mul`, `sh_inf_lift_inv`)**:
    Exact additive/negation/scaling/lift-invariance coboundary propagation laws for `sh_∞`. -/
theorem sh_inf_cat_add (r1 r2 : RopeExpr) :
    shInf (.cat r1 r2) = shInf r1 + shInf r2 := rfl

theorem sh_inf_rev_neg (r : RopeExpr) :
    shInf (.rev r) = -(shInf r) := rfl

theorem sh_inf_pow_mul (r : RopeExpr) (e : Nat) :
    shInf (.pow r e) = (e : Int) * shInf r := rfl

theorem sh_inf_lift_inv (d : Nat) (r : RopeExpr) :
    shInf (.lift d r) = shInf r := rfl

/-- Exact Sprint `35H` collision-span coboundary conservation for `Q_rel = pA · w · pB⁻¹`. -/
theorem sh_inf_coboundary_conservation (pA w pB : RopeExpr) :
    shInf (.cat (.cat pA w) (.rev pB)) = shInf pA + shInf w - shInf pB := by
  simp only [shInf]; omega

/-- Tropical Bounding Box `(lo, ts, sh)` matching `L1RopeSlot64.(bboxLo, bboxTs, bboxSh)`. -/
structure TropicalBBox where
  lo : Int
  ts : Int
  sh : Int
  deriving DecidableEq, Repr

/-- Exact semantic soundness of `TropicalBBox` for a slot-bit bijection `act`:
    - Left-identity: `s < lo → act (s, w) = (s, w)`
    - Right-translation: `ts ≤ s → act (s, w) = (s + sh, w)`. -/
def TropicalBBox.Sound (act : Int × List Bool → Int × List Bool) (bb : TropicalBBox) : Prop :=
  (∀ s w, s < bb.lo → act (s, w) = (s, w)) ∧
  (∀ s w, bb.ts ≤ s → act (s, w) = (s + bb.sh, w))

def bboxCat (b1 b2 : TropicalBBox) : TropicalBBox :=
  ⟨min b1.lo b2.lo, max b1.ts (b2.ts - b1.sh), b1.sh + b2.sh⟩

def bboxRev (b : TropicalBBox) : TropicalBBox :=
  ⟨b.lo, b.ts + b.sh, -b.sh⟩

def bboxPow (b : TropicalBBox) (e : Nat) : TropicalBBox :=
  if e = 0 then ⟨b.lo, 0, 0⟩
  else if 0 ≤ b.sh then ⟨b.lo, b.ts, (e : Int) * b.sh⟩
  else ⟨b.lo, b.ts - ((e - 1 : Nat) : Int) * b.sh, (e : Int) * b.sh⟩

theorem bboxCat_sound {f g : Int × List Bool → Int × List Bool} {b1 b2 : TropicalBBox}
    (hf : b1.Sound f) (hg : b2.Sound g) :
    (bboxCat b1 b2).Sound (fun p => g (f p)) := by
  refine ⟨?_, ?_⟩
  · intro s w hlt
    dsimp only [bboxCat] at hlt ⊢
    have h1 : s < b1.lo := by omega
    have h2 : s < b2.lo := by omega
    rw [hf.1 s w h1, hg.1 s w h2]
  · intro s w hge
    dsimp only [bboxCat] at hge ⊢
    have h1 : b1.ts ≤ s := by omega
    have h2 : b2.ts ≤ s + b1.sh := by omega
    rw [hf.2 s w h1, hg.2 (s + b1.sh) w h2]
    have hsum : s + b1.sh + b2.sh = s + (b1.sh + b2.sh) := by omega
    rw [hsum]

theorem bboxRev_sound {f fInv : Int × List Bool → Int × List Bool} {b : TropicalBBox}
    (hinv : ∀ p, fInv (f p) = p) (hf : b.Sound f) :
    (bboxRev b).Sound fInv := by
  refine ⟨?_, ?_⟩
  · intro s w hlt
    dsimp only [bboxRev] at hlt
    have h1 := hf.1 s w hlt
    calc fInv (s, w) = fInv (f (s, w)) := by rw [h1]
      _ = (s, w) := hinv _
  · intro s w hge
    dsimp only [bboxRev] at hge ⊢
    have hts : b.ts ≤ s - b.sh := by omega
    have h1 := hf.2 (s - b.sh) w hts
    have hsum : s - b.sh + b.sh = s := by omega
    rw [hsum] at h1
    have heq1 : fInv (s, w) = (s - b.sh, w) := by
      calc fInv (s, w) = fInv (f (s - b.sh, w)) := by rw [h1]
        _ = (s - b.sh, w) := hinv _
    rw [heq1]
    have hsub : s - b.sh = s + -b.sh := by omega
    rw [hsub]

theorem bboxPow_sound {f : Int × List Bool → Int × List Bool} {b : TropicalBBox}
    (hf : b.Sound f) (e : Nat) :
    (bboxPow b e).Sound (iterFun f e) := by
  have hltIter : ∀ n s w, s < b.lo → iterFun f n (s, w) = (s, w) := by
    intro n s w hlt
    induction n with
    | zero => rfl
    | succ n' ih =>
      change f (iterFun f n' (s, w)) = (s, w)
      rw [ih, hf.1 s w hlt]
  by_cases he0 : e = 0
  · subst he0
    unfold bboxPow
    simp only [↓reduceIte]
    refine ⟨fun s w _ => rfl, fun s w _ => by simp [iterFun]⟩
  · by_cases hsh : 0 ≤ b.sh
    · unfold bboxPow
      simp only [he0, hsh, ↓reduceIte]
      refine ⟨fun s w hlt => hltIter e s w hlt, ?_⟩
      intro s w hge
      dsimp only at hge ⊢
      have hmain : ∀ n : Nat, iterFun f n (s, w) = (s + (n : Int) * b.sh, w) := by
        intro n
        induction n with
        | zero => simp [iterFun]
        | succ n' ih =>
          change f (iterFun f n' (s, w)) = (s + ((n' + 1 : Nat) : Int) * b.sh, w)
          rw [ih]
          have hge' : b.ts ≤ s + (n' : Int) * b.sh := by
            have hnn : (0 : Int) ≤ (n' : Int) * b.sh := Int.mul_nonneg (by omega) hsh
            omega
          rw [hf.2 (s + (n' : Int) * b.sh) w hge']
          congr 1
          have hcast : ((n' + 1 : Nat) : Int) = (n' : Int) + 1 := by omega
          rw [hcast, Int.add_mul, Int.one_mul]
          omega
      exact hmain e
    · unfold bboxPow
      simp only [he0, hsh, ↓reduceIte]
      refine ⟨fun s w hlt => hltIter e s w hlt, ?_⟩
      intro s w hge
      dsimp only at hge ⊢
      have hmain : ∀ n : Nat, 1 ≤ n →
          b.ts - ((n - 1 : Nat) : Int) * b.sh ≤ s →
          iterFun f n (s, w) = (s + (n : Int) * b.sh, w) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n' ih =>
          intro hgeN
          cases n' with
          | zero =>
            simp only [Nat.sub_self, Int.ofNat_zero, Int.zero_mul, Int.sub_zero] at hgeN
            change f (s, w) = (s + (1 : Int) * b.sh, w)
            rw [Int.one_mul]
            exact hf.2 s w hgeN
          | succ n'' =>
            change f (iterFun f (n'' + 1) (s, w)) = (s + ((n'' + 2 : Nat) : Int) * b.sh, w)
            have hgePrev : b.ts - ((n'' : Nat) : Int) * b.sh ≤ s := by
              have hdiff : ((n'' + 1 : Nat) : Int) * b.sh ≤ ((n'' : Nat) : Int) * b.sh := by
                have hcast : ((n'' + 1 : Nat) : Int) = (n'' : Int) + 1 := by omega
                rw [hcast, Int.add_mul, Int.one_mul]
                omega
              have hsub : n'' + 2 - 1 = n'' + 1 := by omega
              rw [hsub] at hgeN
              omega
            rw [ih (by omega) hgePrev]
            have hgeStep : b.ts ≤ s + ((n'' + 1 : Nat) : Int) * b.sh := by
              have hsub : n'' + 2 - 1 = n'' + 1 := by omega
              rw [hsub] at hgeN
              omega
            rw [hf.2 (s + ((n'' + 1 : Nat) : Int) * b.sh) w hgeStep]
            congr 1
            have hcast : ((n'' + 2 : Nat) : Int) = ((n'' + 1 : Nat) : Int) + 1 := by omega
            rw [hcast, Int.add_mul, Int.one_mul]
            omega
      exact hmain e (by omega) hge

/-- Non-zero `sh_∞` certifies `COMM` (`act (s, w) ≠ (s, w)`) on the entire asymptotic tail `s ≥ ts`! -/
theorem sh_inf_nonzero_certifies_asymptotic_comm
    {act : Int × List Bool → Int × List Bool} {bb : TropicalBBox}
    (hbb : bb.Sound act) (hne : bb.sh ≠ 0) :
    ∀ s w, bb.ts ≤ s → act (s, w) ≠ (s, w) := by
  intro s w hge heq
  rw [hbb.2 s w hge] at heq
  have h1 : s + bb.sh = s := congrArg Prod.fst heq
  omega

/-! ### 3C. Exact `DyadInt` Early-Exit `Beta` & `COMM` Hardware Soundness (Constructive, Zero Quotients!) -/

/-- Hardware dyadic rational `num / 2^exp` (`HwDyad`), exact constructive arithmetic with
    ZERO quotients and ZERO `Classical.choice`. -/
structure HwDyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace HwDyad

def zero : HwDyad := ⟨0, 0⟩
def one  : HwDyad := ⟨1, 0⟩
def ofInt (z : Int) : HwDyad := ⟨z, 0⟩

def equiv (a b : HwDyad) : Prop := a.num * pow2Int b.exp = b.num * pow2Int a.exp
def le (a b : HwDyad) : Prop := a.num * pow2Int b.exp ≤ b.num * pow2Int a.exp
def lt (a b : HwDyad) : Prop := a.num * pow2Int b.exp < b.num * pow2Int a.exp

def ble (a b : HwDyad) : Bool := decide (a.num * pow2Int b.exp ≤ b.num * pow2Int a.exp)
def blt (a b : HwDyad) : Bool := decide (a.num * pow2Int b.exp < b.num * pow2Int a.exp)

def add (a b : HwDyad) : HwDyad :=
  ⟨a.num * pow2Int b.exp + b.num * pow2Int a.exp, a.exp + b.exp⟩

/-- Exact signed power-of-two scaling `2^k * r` for ALL `k : Int`. -/
def scalePow2 (k : Int) (r : HwDyad) : HwDyad :=
  match k with
  | Int.ofNat n => ⟨r.num * pow2Int n, r.exp⟩
  | Int.negSucc n => ⟨r.num, r.exp + (n + 1)⟩

theorem ble_iff (a b : HwDyad) : a.ble b = true ↔ a.le b := by
  simp [ble, le]

theorem blt_iff (a b : HwDyad) : a.blt b = true ↔ a.lt b := by
  simp [blt, lt]

theorem equiv_refl (a : HwDyad) : a.equiv a := rfl
theorem equiv_symm {a b : HwDyad} (h : a.equiv b) : b.equiv a := h.symm

theorem equiv_trans {a b c : HwDyad} (hab : a.equiv b) (hbc : b.equiv c) : a.equiv c := by
  unfold equiv at *
  apply int_eq_of_mul_eq_mul_right (pow2Int_pos b.exp)
  calc a.num * pow2Int c.exp * pow2Int b.exp
      = (a.num * pow2Int b.exp) * pow2Int c.exp := int_mul_right_comm _ _ _
    _ = (b.num * pow2Int a.exp) * pow2Int c.exp := by rw [hab]
    _ = (b.num * pow2Int c.exp) * pow2Int a.exp := int_mul_right_comm _ _ _
    _ = (c.num * pow2Int b.exp) * pow2Int a.exp := by rw [hbc]
    _ = c.num * pow2Int a.exp * pow2Int b.exp := int_mul_right_comm _ _ _

theorem le_trans {a b c : HwDyad} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold le at *
  have hpos := pow2Int_pos b.exp
  apply int_le_of_mul_le_mul_right hpos
  have h1 : a.num * pow2Int b.exp * pow2Int c.exp ≤ b.num * pow2Int a.exp * pow2Int c.exp :=
    int_mul_le_mul_right hab (pow2Int_nonneg c.exp)
  have h2 : b.num * pow2Int c.exp * pow2Int a.exp ≤ c.num * pow2Int b.exp * pow2Int a.exp :=
    int_mul_le_mul_right hbc (pow2Int_nonneg a.exp)
  rw [int_mul_right_comm a.num (pow2Int c.exp) (pow2Int b.exp),
      int_mul_right_comm c.num (pow2Int a.exp) (pow2Int b.exp)]
  rw [int_mul_right_comm b.num (pow2Int a.exp) (pow2Int c.exp)] at h1
  exact Int.le_trans h1 h2

theorem lt_of_le_of_lt {a b c : HwDyad} (hab : a.le b) (hbc : b.lt c) : a.lt c := by
  unfold le lt at *
  have hpos := pow2Int_pos b.exp
  apply int_lt_of_mul_lt_mul_right hpos
  have h1 : a.num * pow2Int b.exp * pow2Int c.exp ≤ b.num * pow2Int a.exp * pow2Int c.exp :=
    int_mul_le_mul_right hab (pow2Int_nonneg c.exp)
  have h2 : b.num * pow2Int c.exp * pow2Int a.exp < c.num * pow2Int b.exp * pow2Int a.exp :=
    int_mul_lt_mul_right hbc (pow2Int_pos a.exp)
  rw [int_mul_right_comm a.num (pow2Int c.exp) (pow2Int b.exp),
      int_mul_right_comm c.num (pow2Int a.exp) (pow2Int b.exp)]
  rw [int_mul_right_comm b.num (pow2Int a.exp) (pow2Int c.exp)] at h1
  omega

theorem lt_of_lt_of_le {a b c : HwDyad} (hab : a.lt b) (hbc : b.le c) : a.lt c := by
  unfold le lt at *
  have hpos := pow2Int_pos b.exp
  apply int_lt_of_mul_lt_mul_right hpos
  have h1 : a.num * pow2Int b.exp * pow2Int c.exp < b.num * pow2Int a.exp * pow2Int c.exp :=
    int_mul_lt_mul_right hab (pow2Int_pos c.exp)
  have h2 : b.num * pow2Int c.exp * pow2Int a.exp ≤ c.num * pow2Int b.exp * pow2Int a.exp :=
    int_mul_le_mul_right hbc (pow2Int_nonneg a.exp)
  rw [int_mul_right_comm a.num (pow2Int c.exp) (pow2Int b.exp),
      int_mul_right_comm c.num (pow2Int a.exp) (pow2Int b.exp)]
  rw [int_mul_right_comm b.num (pow2Int a.exp) (pow2Int c.exp)] at h1
  omega

theorem lt_irrefl (a : HwDyad) : ¬ a.lt a := by
  unfold lt; omega

theorem le_of_equiv {a b : HwDyad} (h : a.equiv b) : a.le b := by
  unfold equiv le at *; omega

theorem not_equiv_of_lt {a b : HwDyad} (h : a.lt b) : ¬ a.equiv b := by
  unfold lt equiv at *; omega

theorem scalePow2_le_of_le (k : Int) {a b : HwDyad} (h : a.le b) :
    (scalePow2 k a).le (scalePow2 k b) := by
  unfold le scalePow2 at *
  cases k with
  | ofNat n =>
    simp only
    rw [int_mul_right_comm a.num (pow2Int n) (pow2Int b.exp),
        int_mul_right_comm b.num (pow2Int n) (pow2Int a.exp)]
    exact int_mul_le_mul_right h (pow2Int_nonneg n)
  | negSucc n =>
    dsimp only
    rw [pow2Int_add b.exp (n + 1), pow2Int_add a.exp (n + 1), ← Int.mul_assoc, ← Int.mul_assoc]
    exact int_mul_le_mul_right h (pow2Int_nonneg (n + 1))

theorem scalePow2_lt_of_lt (k : Int) {a b : HwDyad} (h : a.lt b) :
    (scalePow2 k a).lt (scalePow2 k b) := by
  unfold lt scalePow2 at *
  cases k with
  | ofNat n =>
    simp only
    rw [int_mul_right_comm a.num (pow2Int n) (pow2Int b.exp),
        int_mul_right_comm b.num (pow2Int n) (pow2Int a.exp)]
    exact int_mul_lt_mul_right h (pow2Int_pos n)
  | negSucc n =>
    dsimp only
    rw [pow2Int_add b.exp (n + 1), pow2Int_add a.exp (n + 1), ← Int.mul_assoc, ← Int.mul_assoc]
    exact int_mul_lt_mul_right h (pow2Int_pos (n + 1))

theorem add_le_add_right {a b : HwDyad} (c : HwDyad) (h : a.le b) :
    (a.add c).le (b.add c) := by
  unfold le add at *
  simp only [pow2Int_add, Int.add_mul]
  have h1 : (a.num * pow2Int c.exp) * (pow2Int b.exp * pow2Int c.exp) ≤
            (b.num * pow2Int c.exp) * (pow2Int a.exp * pow2Int c.exp) := by
    rw [int_mul4_swap a.num (pow2Int c.exp) (pow2Int b.exp) (pow2Int c.exp),
        int_mul4_swap b.num (pow2Int c.exp) (pow2Int a.exp) (pow2Int c.exp)]
    exact int_mul_le_mul_right h (Int.mul_nonneg (pow2Int_nonneg c.exp) (pow2Int_nonneg c.exp))
  have h2 : (c.num * pow2Int a.exp) * (pow2Int b.exp * pow2Int c.exp) =
            (c.num * pow2Int b.exp) * (pow2Int a.exp * pow2Int c.exp) :=
    int_mul4_swap c.num (pow2Int a.exp) (pow2Int b.exp) (pow2Int c.exp)
  omega

theorem add_lt_add_right {a b : HwDyad} (c : HwDyad) (h : a.lt b) :
    (a.add c).lt (b.add c) := by
  unfold lt add at *
  simp only [pow2Int_add, Int.add_mul]
  have h1 : (a.num * pow2Int c.exp) * (pow2Int b.exp * pow2Int c.exp) <
            (b.num * pow2Int c.exp) * (pow2Int a.exp * pow2Int c.exp) := by
    rw [int_mul4_swap a.num (pow2Int c.exp) (pow2Int b.exp) (pow2Int c.exp),
        int_mul4_swap b.num (pow2Int c.exp) (pow2Int a.exp) (pow2Int c.exp)]
    exact int_mul_lt_mul_right h (Int.mul_pos (pow2Int_pos c.exp) (pow2Int_pos c.exp))
  have h2 : (c.num * pow2Int a.exp) * (pow2Int b.exp * pow2Int c.exp) =
            (c.num * pow2Int b.exp) * (pow2Int a.exp * pow2Int c.exp) :=
    int_mul4_swap c.num (pow2Int a.exp) (pow2Int b.exp) (pow2Int c.exp)
  omega

end HwDyad

/-- Exact half-open dyadic interval `DyadInt = (lo, hi]` in hardware representation. -/
structure HwDyadInt where
  lo : HwDyad
  hi : HwDyad
  deriving DecidableEq, Repr

def HwDyadInt.mem (x : HwDyad) (I : HwDyadInt) : Prop :=
  I.lo.lt x ∧ x.le I.hi

/-- Exact hardware local affine 1-jet `j = (dom, slopeExp, offset)` representing
    `x ↦ 2^{slopeExp} · x + offset` on `dom = (lo, hi]`. -/
structure HwAffineJet where
  dom      : HwDyadInt
  slopeExp : Int
  offset   : HwDyad
  deriving DecidableEq, Repr

def HwAffineJet.eval (j : HwAffineJet) (x : HwDyad) : HwDyad :=
  (HwDyad.scalePow2 j.slopeExp x).add j.offset

def HwAffineJet.imageInt (j : HwAffineJet) : HwDyadInt :=
  ⟨j.eval j.dom.lo, j.eval j.dom.hi⟩

/-- Semantic certificate: `g` agrees with `j` (up to exact dyadic equivalence) on `j.dom`. -/
def HwJetCert (g : HwDyad → HwDyad) (j : HwAffineJet) : Prop :=
  ∀ x : HwDyad, j.dom.mem x → (g x).equiv (j.eval x)

theorem hwAffineJet_sound_image {g : HwDyad → HwDyad} {j : HwAffineJet}
    (hg : HwJetCert g j) :
    ∀ x : HwDyad, j.dom.mem x → j.imageInt.mem (g x) := by
  intro x hx
  have heq := hg x hx
  have hlt : (j.eval j.dom.lo).lt (j.eval x) :=
    HwDyad.add_lt_add_right j.offset (HwDyad.scalePow2_lt_of_lt j.slopeExp hx.1)
  have hle : (j.eval x).le (j.eval j.dom.hi) :=
    HwDyad.add_le_add_right j.offset (HwDyad.scalePow2_le_of_le j.slopeExp hx.2)
  exact ⟨HwDyad.lt_of_lt_of_le hlt (HwDyad.le_of_equiv (HwDyad.equiv_symm heq)),
         HwDyad.le_trans (HwDyad.le_of_equiv heq) hle⟩

/-- `O(1)` hardware `DyadInt` early-exit `Beta` classifier (`(0, 1]` threshold). -/
def hwEarlyBetaCheck (j : HwAffineJet) : Option Bool :=
  if HwDyad.zero.ble j.imageInt.lo && j.imageInt.hi.ble HwDyad.one then
    some true
  else if HwDyad.one.ble j.imageInt.lo then
    some false
  else
    none

/-- `O(1)` hardware `DyadInt` early-exit `COMM` classifier (disjoint image intervals). -/
def hwEarlyCommCheck (jg jh : HwAffineJet) : Bool :=
  jg.imageInt.hi.ble jh.imageInt.lo || jh.imageInt.hi.ble jg.imageInt.lo

/-- **HEADLINE THEOREM 3D (`dyadInt_early_beta_sound`)**:
    Hardware `O(1)` `DyadInt` early-exit `Beta` classifier is 100% sound:
    - `hwEarlyBetaCheck j = some true` certifies `g(x) ∈ (0, 1]` (`betaHit = true`, `slot = 0`)
      for ALL `x ∈ j.dom`,
    - `hwEarlyBetaCheck j = some false` certifies `1 < g(x)` (`betaHit = false`, `slot ≥ 1`)
      for ALL `x ∈ j.dom`! -/
theorem dyadInt_early_beta_sound {g : HwDyad → HwDyad} {j : HwAffineJet}
    (hg : HwJetCert g j) :
    (hwEarlyBetaCheck j = some true →
      ∀ x : HwDyad, j.dom.mem x → HwDyad.zero.lt (g x) ∧ (g x).le HwDyad.one) ∧
    (hwEarlyBetaCheck j = some false →
      ∀ x : HwDyad, j.dom.mem x → HwDyad.one.lt (g x)) := by
  refine ⟨?_, ?_⟩
  · intro hchk x hx
    unfold hwEarlyBetaCheck at hchk
    by_cases h1 : (HwDyad.zero.ble j.imageInt.lo && j.imageInt.hi.ble HwDyad.one) = true
    · have hparts := Bool.and_eq_true_iff.mp h1
      have hlo : HwDyad.zero.le j.imageInt.lo := (HwDyad.ble_iff _ _).mp hparts.1
      have hhi : j.imageInt.hi.le HwDyad.one := (HwDyad.ble_iff _ _).mp hparts.2
      have himg := hwAffineJet_sound_image hg x hx
      exact ⟨HwDyad.lt_of_le_of_lt hlo himg.1, HwDyad.le_trans himg.2 hhi⟩
    · rw [if_neg h1] at hchk
      by_cases h2 : HwDyad.one.ble j.imageInt.lo = true
      · simp [h2] at hchk
      · simp [h2] at hchk
  · intro hchk x hx
    unfold hwEarlyBetaCheck at hchk
    by_cases h1 : (HwDyad.zero.ble j.imageInt.lo && j.imageInt.hi.ble HwDyad.one) = true
    · simp [h1] at hchk
    · rw [if_neg h1] at hchk
      by_cases h2 : HwDyad.one.ble j.imageInt.lo = true
      · have hlo : HwDyad.one.le j.imageInt.lo := (HwDyad.ble_iff _ _).mp h2
        have himg := hwAffineJet_sound_image hg x hx
        exact HwDyad.lt_of_le_of_lt hlo himg.1
      · simp [h2] at hchk

/-- **HEADLINE THEOREM 3E (`dyadInt_early_comm_sound`)**:
    Hardware `O(1)` `DyadInt` early-exit `COMM` classifier is 100% sound:
    if `hwEarlyCommCheck jg jh = true`, then `g(p)` and `h(p')` are NEVER equal for ANY
    `p ∈ jg.dom` and ANY `p' ∈ jh.dom` (certifying `COMM` without point evaluation)! -/
theorem dyadInt_early_comm_sound {g h : HwDyad → HwDyad} {jg jh : HwAffineJet}
    (hg : HwJetCert g jg) (hh : HwJetCert h jh)
    (hchk : hwEarlyCommCheck jg jh = true) :
    ∀ p p' : HwDyad, jg.dom.mem p → jh.dom.mem p' → ¬ (g p).equiv (h p') := by
  intro p p' hp hp' heq
  have hgImg := hwAffineJet_sound_image hg p hp
  have hhImg := hwAffineJet_sound_image hh p' hp'
  unfold hwEarlyCommCheck at hchk
  rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
  · have hle : jg.imageInt.hi.le jh.imageInt.lo := (HwDyad.ble_iff _ _).mp h1
    have hlt : (g p).lt (h p') :=
      HwDyad.lt_of_le_of_lt (HwDyad.le_trans hgImg.2 hle) hhImg.1
    exact HwDyad.not_equiv_of_lt hlt heq
  · have hle : jh.imageInt.hi.le jg.imageInt.lo := (HwDyad.ble_iff _ _).mp h2
    have hlt : (h p').lt (g p) :=
      HwDyad.lt_of_le_of_lt (HwDyad.le_trans hhImg.2 hle) hgImg.1
    exact HwDyad.not_equiv_of_lt hlt (HwDyad.equiv_symm heq)

/-- Bridge from `L1RopeSlot64` tropical bounding box `(lo, ts, sh)` directly to `HwAffineJet`:
    on the asymptotic tail `(ts, ts + 1]` (or any slot `(s, s + 1]` with `s ≥ ts`),
    `bboxSh` induces a slope-0 translation jet `x ↦ x + sh`! -/
def bboxTailJet (s sh : Int) : HwAffineJet :=
  ⟨⟨HwDyad.ofInt s, HwDyad.ofInt (s + 1)⟩, 0, HwDyad.ofInt sh⟩

theorem bboxTailJet_beta_miss_sound {g : HwDyad → HwDyad} {s sh : Int}
    (hg : HwJetCert g (bboxTailJet s sh)) (hge : 1 ≤ s + sh) :
    ∀ x : HwDyad, (bboxTailJet s sh).dom.mem x → HwDyad.one.lt (g x) := by
  have hlo : HwDyad.one.le (bboxTailJet s sh).imageInt.lo := by
    unfold bboxTailJet HwAffineJet.imageInt HwAffineJet.eval HwDyad.scalePow2 HwDyad.add
      HwDyad.le HwDyad.one HwDyad.ofInt
    simp only [Nat.add_zero, pow2Int_zero]
    omega
  have hble : HwDyad.one.ble (bboxTailJet s sh).imageInt.lo = true :=
    (HwDyad.ble_iff _ _).mpr hlo
  have hnotHit : ¬ ((HwDyad.zero.ble (bboxTailJet s sh).imageInt.lo &&
                     (bboxTailJet s sh).imageInt.hi.ble HwDyad.one) = true) := by
    intro hhit
    have hhi : (bboxTailJet s sh).imageInt.hi.le HwDyad.one :=
      (HwDyad.ble_iff _ _).mp (Bool.and_eq_true_iff.mp hhit).2
    unfold bboxTailJet HwAffineJet.imageInt HwAffineJet.eval HwDyad.scalePow2 HwDyad.add
      HwDyad.le HwDyad.one HwDyad.ofInt at hhi
    simp only [Nat.add_zero, pow2Int_zero] at hhi
    omega
  have hchk : hwEarlyBetaCheck (bboxTailJet s sh) = some false := by
    unfold hwEarlyBetaCheck
    simp [hnotHit, hble]
  exact (dyadInt_early_beta_sound hg).2 hchk

/-! ============================================================================
    PART 4 — Zero-Leak Reference-Counting Slab Reclamation Theorem
             (`slab_rc_zero_leak_and_bounds_safety`)
    ============================================================================ -/

/-- Exact count of occurrences of index `x` in a list of slab handles. -/
def countIn (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countIn x ys

/-- Remove one occurrence of `x` from a list of root handles. -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: removeOne x ys

theorem countIn_append (x : Nat) : ∀ (xs ys : List Nat),
    countIn x (xs ++ ys) = countIn x xs + countIn x ys
  | [], _ => by simp [countIn]
  | z :: zs, ys => by
    simp only [List.cons_append, countIn]
    rw [countIn_append x zs ys]; omega

theorem countIn_pos_iff_mem (x : Nat) : ∀ (xs : List Nat),
    0 < countIn x xs ↔ x ∈ xs
  | [] => by simp [countIn]
  | y :: ys => by
    simp only [countIn, List.mem_cons]
    have ih := countIn_pos_iff_mem x ys
    by_cases h : y = x
    · subst h; simp; omega
    · have hne : x ≠ y := fun heq => h heq.symm
      simp [h, hne, ih]

theorem countIn_removeOne_eq (x : Nat) : ∀ (xs : List Nat),
    x ∈ xs → countIn x (removeOne x xs) + 1 = countIn x xs
  | [], h => by cases h
  | y :: ys, h => by
    dsimp only [removeOne]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl]
      change countIn y ys + 1 = (if y = y then 1 else 0) + countIn y ys
      rw [if_pos rfl]; omega
    · rw [if_neg hy]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hy rfl)
      · have ih := countIn_removeOne_eq x ys hmem
        change (if y = x then 1 else 0) + countIn x (removeOne x ys) + 1 =
               (if y = x then 1 else 0) + countIn x ys
        rw [if_neg hy]; omega

theorem countIn_removeOne_ne {x z : Nat} (hne : z ≠ x) : ∀ (xs : List Nat),
    countIn z (removeOne x xs) = countIn z xs
  | [] => rfl
  | y :: ys => by
    unfold removeOne
    by_cases hy : y = x
    · subst hy
      simp only [↓reduceIte, countIn]
      have hne' : ¬ (y = z) := fun h => hne h.symm
      simp [hne']
    · simp only [hy, ↓reduceIte, countIn]
      rw [countIn_removeOne_ne hne ys]

theorem mem_of_mem_removeOne {x z : Nat} : ∀ {xs : List Nat},
    z ∈ removeOne x xs → z ∈ xs
  | [], h => by cases h
  | y :: ys, h => by
    unfold removeOne at h
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte] at h
      exact List.mem_cons_of_mem y h
    · simp only [hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_of_mem_removeOne hmem)

/-- Finite sum `∑_{p=0}^{n-1} f p`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} : ∀ (n : Nat),
    (∀ p, p < n → f p = g p) → sumRange f n = sumRange g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr n (fun p hp => h p (by omega)), h n (by omega)]

theorem sumRange_zero_of_all_zero {f : Nat → Nat} : ∀ (n : Nat),
    (∀ p, p < n → f p = 0) → sumRange f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_zero_of_all_zero n (fun p hp => h p (by omega)), h n (by omega)]

theorem exists_pos_of_sumRange_pos {f : Nat → Nat} : ∀ (n : Nat),
    0 < sumRange f n → ∃ p, p < n ∧ 0 < f p
  | 0, h => by simp [sumRange] at h
  | n + 1, h => by
    simp only [sumRange] at h
    by_cases hn : 0 < f n
    · exact ⟨n, by omega, hn⟩
    · have hprev : 0 < sumRange f n := by omega
      rcases exists_pos_of_sumRange_pos n hprev with ⟨p, hp, hpos⟩
      exact ⟨p, by omega, hpos⟩

/-- Point-update identity for `sumRange`: changing `f` at a single index `u < n` from `old` to `new`
    satisfies `sumRange g n + f u = sumRange f n + g u`. -/
theorem sumRange_point_update {f g : Nat → Nat} {u : Nat} : ∀ (n : Nat),
    u < n → (∀ p, p < n → p ≠ u → g p = f p) →
    sumRange g n + f u = sumRange f n + g u
  | 0, hu, _ => by omega
  | n + 1, hu, hEq => by
    simp only [sumRange]
    by_cases hnu : n = u
    · subst hnu
      have hprev : sumRange g n = sumRange f n :=
        sumRange_congr n (fun p hp => hEq p (by omega) (by omega))
      rw [hprev]; omega
    · have hu' : u < n := by omega
      have hgn : g n = f n := hEq n (by omega) hnu
      have ih := sumRange_point_update n hu' (fun p hp hne => hEq p (by omega) hne)
      rw [hgn]; omega

/-- Fixed-capacity flat-slab RC state (`cap` slots; indices `0, 1, 2` are immortal constants,
    dynamic slots are `3 ≤ idx < cap`). -/
structure RCSlab (cap : Nat) where
  rc       : Nat → Nat
  children : Nat → List Nat
  rank     : Nat → Nat
  roots    : List Nat

/-- Number of live parent-to-child ownership edges pointing to slot `i`. -/
def parentRefs {cap : Nat} (S : RCSlab cap) (i : Nat) : Nat :=
  sumRange (fun p => if 3 ≤ p ∧ 0 < S.rc p then countIn i (S.children p) else 0) cap

/-- Number of currently live dynamic slots (`3 ≤ p < cap` with `rc p > 0`). -/
def liveSlots {cap : Nat} (S : RCSlab cap) : Nat :=
  sumRange (fun p => if 3 ≤ p ∧ 0 < S.rc p then 1 else 0) cap

/-- Sum of reference counts across all dynamic slots (`3 ≤ p < cap`). -/
def totalRC {cap : Nat} (S : RCSlab cap) : Nat :=
  sumRange (fun p => if 3 ≤ p then S.rc p else 0) cap

/-- Maximum rank among live dynamic slots in `[0, n)` (constructive witness for zero-leak!). -/
def maxLiveRank {cap : Nat} (S : RCSlab cap) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := maxLiveRank S n
    if 3 ≤ n ∧ 0 < S.rc n then max prev (S.rank n) else prev

theorem rank_le_maxLiveRank {cap : Nat} (S : RCSlab cap) : ∀ (n p : Nat),
    p < n → 3 ≤ p → 0 < S.rc p → S.rank p ≤ maxLiveRank S n
  | 0, _, hp, _, _ => by omega
  | n + 1, p, hp, h3, hrc => by
    unfold maxLiveRank
    by_cases hpn : p = n
    · subst hpn
      have hcond : 3 ≤ p ∧ 0 < S.rc p := ⟨h3, hrc⟩
      rw [if_pos hcond]
      exact Nat.le_max_right _ _
    · have ih := rank_le_maxLiveRank S n p (by omega) h3 hrc
      by_cases hn : 3 ≤ n ∧ 0 < S.rc n
      · rw [if_pos hn]
        exact Nat.le_trans ih (Nat.le_max_left _ _)
      · rw [if_neg hn]
        exact ih

/-- Maximum rank across a list of child handles (used to assign strictly increasing DAG ranks). -/
def maxChildRank (rk : Nat → Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => max (rk c) (maxChildRank rk cs)

theorem rank_le_maxChildRank (rk : Nat → Nat) : ∀ (cs : List Nat) (c : Nat),
    c ∈ cs → rk c ≤ maxChildRank rk cs
  | [], _, h => by cases h
  | x :: xs, c, h => by
    unfold maxChildRank
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (rank_le_maxChildRank rk xs c hmem) (Nat.le_max_right _ _)

/-- **Golden Worklist Reference-Counting Invariant (`WorklistRCInv S era`)**:
    Captures exact bounds safety, DAG acyclicity, and the exact RC conservation law across
    both quiescent slabs (`era = []`) and mid-cascade `FlatEraRing` reclamation! -/
structure WorklistRCInv {cap : Nat} (S : RCSlab cap) (era : List Nat) : Prop where
  cap_ge_3     : 3 ≤ cap
  rc_outside   : ∀ p, p < 3 ∨ cap ≤ p → S.rc p = 0
  roots_bounds : ∀ r ∈ S.roots, r < cap
  era_bounds   : ∀ e ∈ era, e < cap
  dag_acyclic  : ∀ p, 3 ≤ p → p < cap → 0 < S.rc p →
                   ∀ c ∈ S.children p, c < cap ∧ (3 ≤ c → S.rank c < S.rank p)
  rc_conserve  : ∀ i, 3 ≤ i → i < cap →
                   S.rc i = countIn i S.roots + countIn i era + parentRefs S i

/-- Quiescent slab invariant (`era = []`). -/
abbrev SlabRCInv {cap : Nat} (S : RCSlab cap) : Prop := WorklistRCInv S []

/-- Initial empty slab (`0` live slots, `0` roots). -/
def initSlab (cap : Nat) : RCSlab cap :=
  ⟨fun _ => 0, fun _ => [], fun _ => 0, []⟩

theorem initSlab_inv {cap : Nat} (hcap : 3 ≤ cap) : SlabRCInv (initSlab cap) where
  cap_ge_3 := hcap
  rc_outside := fun _ _ => rfl
  roots_bounds := fun _ h => by cases h
  era_bounds := fun _ h => by cases h
  dag_acyclic := fun _ _ _ h => by simp [initSlab] at h
  rc_conserve := fun i _ _ => by
    have hp : parentRefs (initSlab cap) i = 0 := by
      unfold parentRefs
      exact sumRange_zero_of_all_zero cap (fun p _ => by simp [initSlab])
    rw [hp]
    rfl

/-- **Zero Dangling Pointers & Bounds Safety Corollary**:
    Under `SlabRCInv S`, every root and every child of a live slot is in-bounds AND live! -/
theorem slabRCInv_zero_dangling {cap : Nat} {S : RCSlab cap} (hinv : SlabRCInv S) :
    (∀ r ∈ S.roots, r < cap ∧ (3 ≤ r → 1 ≤ S.rc r)) ∧
    (∀ p, 3 ≤ p → p < cap → 0 < S.rc p →
      ∀ c ∈ S.children p, c < cap ∧ (3 ≤ c → 1 ≤ S.rc c)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    have hlt := hinv.roots_bounds r hr
    refine ⟨hlt, fun h3 => ?_⟩
    have hcons := hinv.rc_conserve r h3 hlt
    have hpos : 0 < countIn r S.roots := (countIn_pos_iff_mem r S.roots).mpr hr
    omega
  · intro p h3p hltp hrcp c hc
    have hdag := hinv.dag_acyclic p h3p hltp hrcp c hc
    refine ⟨hdag.1, fun h3c => ?_⟩
    have hcons := hinv.rc_conserve c h3c hdag.1
    have hcp : 0 < countIn c (S.children p) := (countIn_pos_iff_mem c (S.children p)).mpr hc
    have hpRef : 0 < parentRefs S c := by
      unfold parentRefs
      -- Since `p < cap` contributes `countIn c (S.children p) > 0`, total sum is `> 0`.
      have hge : ∀ (f : Nat → Nat) (n q : Nat), q < n → f q ≤ sumRange f n := by
        intro f n
        induction n with
        | zero => intro q hq; omega
        | succ n ih =>
          intro q hq
          simp only [sumRange]
          by_cases hqn : q = n
          · subst hqn; omega
          · have := ih q (by omega); omega
      have hle := hge (fun q => if 3 ≤ q ∧ 0 < S.rc q then countIn c (S.children q) else 0) cap p hltp
      dsimp only at hle
      have hcond : 3 ≤ p ∧ 0 < S.rc p := ⟨h3p, hrcp⟩
      rw [if_pos hcond] at hle
      omega
    omega

/-- **Exact Zero-Leak Theorem on Complete Root Erasure (`slabRCInv_zero_leak`)**:
    Under `SlabRCInv S`, if `S.roots = []`, then EVERY slot has `rc = 0` and `liveSlots S = 0`! -/
theorem slabRCInv_zero_leak {cap : Nat} {S : RCSlab cap}
    (hinv : SlabRCInv S) (hempty : S.roots = []) :
    (∀ i, S.rc i = 0) ∧ liveSlots S = 0 := by
  let M := maxLiveRank S cap
  have hnoLive : ∀ (d p : Nat), 3 ≤ p → p < cap → 0 < S.rc p → M - S.rank p ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro p h3p hltp hrcp hdist
      have hcons := hinv.rc_conserve p h3p hltp
      rw [hempty] at hcons
      simp only [countIn, Nat.zero_add] at hcons
      have hpPos : 0 < parentRefs S p := by omega
      rcases exists_pos_of_sumRange_pos cap hpPos with ⟨q, hltq, hqpos⟩
      by_cases hcond : 3 ≤ q ∧ 0 < S.rc q
      · rw [if_pos hcond] at hqpos
        have hmem : p ∈ S.children q := (countIn_pos_iff_mem p (S.children q)).mp hqpos
        have hrkLt : S.rank p < S.rank q := (hinv.dag_acyclic q hcond.1 hltq hcond.2 p hmem).2 h3p
        have hrkLe : S.rank q ≤ M := rank_le_maxLiveRank S cap q hltq hcond.1 hcond.2
        omega
      · rw [if_neg hcond] at hqpos
        omega
    | succ d' ih =>
      intro p h3p hltp hrcp hdist
      have hcons := hinv.rc_conserve p h3p hltp
      rw [hempty] at hcons
      simp only [countIn, Nat.zero_add] at hcons
      have hpPos : 0 < parentRefs S p := by omega
      rcases exists_pos_of_sumRange_pos cap hpPos with ⟨q, hltq, hqpos⟩
      by_cases hcond : 3 ≤ q ∧ 0 < S.rc q
      · rw [if_pos hcond] at hqpos
        have hmem : p ∈ S.children q := (countIn_pos_iff_mem p (S.children q)).mp hqpos
        have hrkLt : S.rank p < S.rank q := (hinv.dag_acyclic q hcond.1 hltq hcond.2 p hmem).2 h3p
        have hrkLe : S.rank q ≤ M := rank_le_maxLiveRank S cap q hltq hcond.1 hcond.2
        have hdistQ : M - S.rank q ≤ d' := by omega
        exact ih q hcond.1 hltq hcond.2 hdistQ
      · rw [if_neg hcond] at hqpos
        omega
  have hall0 : ∀ i, S.rc i = 0 := by
    intro i
    by_cases hdyn : 3 ≤ i ∧ i < cap
    · by_cases hpos : 0 < S.rc i
      · exact False.elim (hnoLive (M - S.rank i) i hdyn.1 hdyn.2 hpos (Nat.le_refl _))
      · omega
    · exact hinv.rc_outside i (by omega)
  refine ⟨hall0, ?_⟩
  unfold liveSlots
  exact sumRange_zero_of_all_zero cap (fun p _ => by simp [hall0 p])

/-! ### 4A. Slab Operations: `allocSlot`, `incRef`, `decRefCascade` & Invariant Preservation -/

/-- Allocate a free dynamic slot `freeIdx` owning children `ch` (`+1` RC on each dynamic child,
    `rc(freeIdx) := 1`, pushes `freeIdx` onto `roots`). -/
def allocSlot {cap : Nat} (S : RCSlab cap) (freeIdx : Nat) (ch : List Nat) : RCSlab cap :=
  { rc := fun i =>
      if i = freeIdx then 1
      else if 3 ≤ i ∧ i < cap then S.rc i + countIn i ch
      else 0
    children := fun i => if i = freeIdx then ch else S.children i
    rank := fun i => if i = freeIdx then maxChildRank S.rank ch + 1 else S.rank i
    roots := freeIdx :: S.roots }

theorem allocSlot_preserves_inv {cap : Nat} {S : RCSlab cap} (hinv : SlabRCInv S)
    {freeIdx : Nat} {ch : List Nat}
    (h3 : 3 ≤ freeIdx) (hlt : freeIdx < cap) (hfree : S.rc freeIdx = 0)
    (hchValid : ∀ c ∈ ch, c < cap ∧ (3 ≤ c → 0 < S.rc c)) :
    SlabRCInv (allocSlot S freeIdx ch) := by
  have hnotMem : freeIdx ∉ ch := by
    intro hmem
    have hpos := (hchValid freeIdx hmem).2 h3
    omega
  have hcntZero : countIn freeIdx ch = 0 := by
    by_cases h : 0 < countIn freeIdx ch
    · exact False.elim (hnotMem ((countIn_pos_iff_mem freeIdx ch).mp h))
    · omega
  have hfreeOldCons := hinv.rc_conserve freeIdx h3 hlt
  rw [hfree] at hfreeOldCons
  have hfreeRoots0 : countIn freeIdx S.roots = 0 := by omega
  have hfreeParent0 : parentRefs S freeIdx = 0 := by omega
  refine
    { cap_ge_3 := hinv.cap_ge_3
      rc_outside := fun p hp => by
        unfold allocSlot
        have hne : p ≠ freeIdx := by omega
        have hnot : ¬ (3 ≤ p ∧ p < cap) := by omega
        simp [hne, hnot]
      roots_bounds := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hlt
        · exact hinv.roots_bounds r hmem
      era_bounds := fun _ h => by cases h
      dag_acyclic := fun p h3p hltp hrcp c hc => by
        by_cases hp : p = freeIdx
        · subst hp
          simp only [allocSlot, ↓reduceIte] at hc ⊢
          have hcv := hchValid c hc
          have hcNe : c ≠ p := fun h => hnotMem (h ▸ hc)
          refine ⟨hcv.1, fun _ => ?_⟩
          simp only [hcNe, ↓reduceIte]
          have hle := rank_le_maxChildRank S.rank ch c hc
          omega
        · simp only [allocSlot, hp, ↓reduceIte] at hrcp hc ⊢
          have hrcOld : 0 < S.rc p := by
            by_cases h0 : 0 < S.rc p
            · exact h0
            · -- If `S.rc p = 0`, wait: `p` could have `countIn p ch > 0`, WHICH implies `p ∈ ch`, so `0 < S.rc p`!
              simp only [h3p, hltp, and_self, ↓reduceIte] at hrcp
              have hcpos : 0 < countIn p ch := by omega
              exact (hchValid p ((countIn_pos_iff_mem p ch).mp hcpos)).2 h3p
          have hdagOld := hinv.dag_acyclic p h3p hltp hrcOld c hc
          refine ⟨hdagOld.1, fun h3c => ?_⟩
          have hcNe : c ≠ freeIdx := by
            intro hceq
            subst hceq
            have h1 := (slabRCInv_zero_dangling hinv).2 p h3p hltp hrcOld c hc
            have h2 := h1.2 h3c
            omega
          simp only [hcNe, ↓reduceIte]
          exact hdagOld.2 h3c
      rc_conserve := fun i h3i hlti => by
        have hparentUpd : parentRefs (allocSlot S freeIdx ch) i =
            parentRefs S i + countIn i ch := by
          unfold parentRefs
          have hupd := sumRange_point_update
            (f := fun p => if 3 ≤ p ∧ 0 < S.rc p then countIn i (S.children p) else 0)
            (g := fun p => if 3 ≤ p ∧ 0 < (allocSlot S freeIdx ch).rc p then
                             countIn i ((allocSlot S freeIdx ch).children p) else 0)
            (u := freeIdx) cap hlt
            (fun p hltp hne => by
              simp only [allocSlot, hne, ↓reduceIte]
              by_cases h3p : 3 ≤ p
              · simp only [h3p, hltp, and_self, ↓reduceIte]
                have hiff : 0 < S.rc p + countIn p ch ↔ 0 < S.rc p := by
                  constructor
                  · intro hsum
                    by_cases hpos : 0 < S.rc p
                    · exact hpos
                    · have hcp : 0 < countIn p ch := by omega
                      exact (hchValid p ((countIn_pos_iff_mem p ch).mp hcp)).2 h3p
                  · intro hpos; omega
                by_cases hpos : 0 < S.rc p
                · have hpos' : 0 < S.rc p + countIn p ch := hiff.mpr hpos
                  simp [hpos, hpos']
                · have hnot' : ¬ (0 < S.rc p + countIn p ch) := fun h => hpos (hiff.mp h)
                  simp [hpos, hnot']
              · simp [h3p])
          dsimp only at hupd
          have hf0 : (if 3 ≤ freeIdx ∧ 0 < S.rc freeIdx then countIn i (S.children freeIdx) else 0) = 0 := by
            simp [hfree]
          have hg1 : (if 3 ≤ freeIdx ∧ 0 < (allocSlot S freeIdx ch).rc freeIdx then
              countIn i ((allocSlot S freeIdx ch).children freeIdx) else 0) = countIn i ch := by
            simp [allocSlot, h3]
          rw [hf0, hg1] at hupd
          omega
        rw [hparentUpd]
        by_cases hi : i = freeIdx
        · subst hi
          simp only [allocSlot, ↓reduceIte, countIn]
          rw [hfreeRoots0, hfreeParent0, hcntZero]
        · have hne' : ¬ (freeIdx = i) := fun h => hi h.symm
          have hconsOld := hinv.rc_conserve i h3i hlti
          simp only [allocSlot, hi, hne', h3i, hlti, and_self, ↓reduceIte, countIn] at hconsOld ⊢
          omega }

/-- Increment reference count (`retain`) on a live or immortal slot `idx`, pushing `idx` to `roots`. -/
def incRef {cap : Nat} (S : RCSlab cap) (idx : Nat) : RCSlab cap :=
  { S with
    rc := fun i => if i = idx ∧ 3 ≤ idx ∧ idx < cap then S.rc i + 1 else S.rc i
    roots := idx :: S.roots }

theorem incRef_preserves_inv {cap : Nat} {S : RCSlab cap} (hinv : SlabRCInv S)
    {idx : Nat} (hlt : idx < cap) (hlive : 3 ≤ idx → 0 < S.rc idx) :
    SlabRCInv (incRef S idx) := by
  have hrcPosIff : ∀ p, 3 ≤ p → p < cap → (0 < (incRef S idx).rc p ↔ 0 < S.rc p) := by
    intro p h3p _
    unfold incRef
    by_cases hp : p = idx
    · subst hp
      have hpos := hlive h3p
      simp only [h3p, hlt, and_self, ↓reduceIte]
      omega
    · simp [hp]
  have hparentEq : ∀ i, parentRefs (incRef S idx) i = parentRefs S i := by
    intro i
    unfold parentRefs
    apply sumRange_congr cap
    intro p hltp
    by_cases h3p : 3 ≤ p
    · have hiff := hrcPosIff p h3p hltp
      by_cases hpos : 0 < S.rc p
      · have hpos' : 0 < (incRef S idx).rc p := hiff.mpr hpos
        rw [if_pos ⟨h3p, hpos'⟩, if_pos ⟨h3p, hpos⟩]
        rfl
      · have hnot' : ¬ (0 < (incRef S idx).rc p) := fun h => hpos (hiff.mp h)
        rw [if_neg (fun hc => hnot' hc.2), if_neg (fun hc => hpos hc.2)]
    · simp [h3p]
  refine
    { cap_ge_3 := hinv.cap_ge_3
      rc_outside := fun p hp => by
        unfold incRef
        have hnot : ¬ (p = idx ∧ 3 ≤ idx ∧ idx < cap) := by omega
        simp [hnot, hinv.rc_outside p hp]
      roots_bounds := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact hlt
        · exact hinv.roots_bounds r hmem
      era_bounds := fun _ h => by cases h
      dag_acyclic := fun p h3p hltp hrcp c hc =>
        hinv.dag_acyclic p h3p hltp ((hrcPosIff p h3p hltp).mp hrcp) c hc
      rc_conserve := fun i h3i hlti => by
        rw [hparentEq i]
        have hconsOld := hinv.rc_conserve i h3i hlti
        unfold incRef
        by_cases hi : i = idx
        · subst hi
          simp only [h3i, hlti, and_self, ↓reduceIte, countIn] at hconsOld ⊢
          omega
        · have hne' : ¬ (idx = i) := fun h => hi h.symm
          simp only [hi, hne', false_and, ↓reduceIte, countIn] at hconsOld ⊢
          omega }

/-- One step of worklist `era` reclamation on dynamic handle `u` (`3 ≤ u < cap`, `rc u > 0`). -/
def decOneSlot {cap : Nat} (S : RCSlab cap) (u : Nat) : RCSlab cap :=
  { S with rc := fun i => if i = u then S.rc i - 1 else S.rc i }

theorem totalRC_decOneSlot_lt {cap : Nat} {S : RCSlab cap} {u : Nat}
    (h3 : 3 ≤ u) (hlt : u < cap) (hpos : 0 < S.rc u) :
    totalRC (decOneSlot S u) < totalRC S := by
  unfold totalRC
  have hupd := sumRange_point_update
    (f := fun p => if 3 ≤ p then S.rc p else 0)
    (g := fun p => if 3 ≤ p then (decOneSlot S u).rc p else 0)
    (u := u) cap hlt
    (fun p _ hne => by simp [decOneSlot, hne])
  dsimp only at hupd
  have hf : (if 3 ≤ u then S.rc u else 0) = S.rc u := if_pos h3
  have hg : (if 3 ≤ u then (decOneSlot S u).rc u else 0) = S.rc u - 1 := by
    rw [if_pos h3]; dsimp only [decOneSlot]; rw [if_pos rfl]
  rw [hf, hg] at hupd
  omega

/-- Iterative cascading reference-count reclamation (`FlatEraRing` worklist drain).
    Terminates unconditionally on lexicographic `(totalRC S, era.length)`! -/
def decRefWorklist {cap : Nat} (S : RCSlab cap) (era : List Nat) : RCSlab cap :=
  match era with
  | [] => S
  | u :: rest =>
    if h : 3 ≤ u ∧ u < cap ∧ 0 < S.rc u then
      have _ := h
      let S' := decOneSlot S u
      let era' := if S.rc u = 1 then S.children u ++ rest else rest
      decRefWorklist S' era'
    else
      decRefWorklist S rest
termination_by (totalRC S, era.length)
decreasing_by
  · exact Prod.Lex.left _ _ (totalRC_decOneSlot_lt h.1 h.2.1 h.2.2)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Exact `decRefWorklist` invariant preservation (including zero underflow on every dynamic pop!). -/
theorem decRefWorklist_preserves_inv {cap : Nat} :
    ∀ (S : RCSlab cap) (era : List Nat), WorklistRCInv S era → SlabRCInv (decRefWorklist S era)
  | S, [], hinv => by
    unfold decRefWorklist
    exact hinv
  | S, u :: rest, hinv => by
    have hult : u < cap := hinv.era_bounds u List.mem_cons_self
    by_cases h3u : 3 ≤ u
    · have huCons := hinv.rc_conserve u h3u hult
      have huPos : 0 < S.rc u := by
        simp only [countIn, ↓reduceIte] at huCons
        omega
      have hcond : 3 ≤ u ∧ u < cap ∧ 0 < S.rc u := ⟨h3u, hult, huPos⟩
      unfold decRefWorklist
      dsimp only
      rw [dif_pos hcond]
      let S' := decOneSlot S u
      let era' := if S.rc u = 1 then S.children u ++ rest else rest
      have hinv' : WorklistRCInv S' era' := by
        have hS'rc_le : ∀ p, S'.rc p ≤ S.rc p := fun p => by
          dsimp only [S', decOneSlot]
          by_cases hp : p = u
          · rw [if_pos hp]; omega
          · rw [if_neg hp]; exact Nat.le_refl _
        have hparentUpd : ∀ i,
            parentRefs S' i + (if S.rc u = 1 then countIn i (S.children u) else 0) =
            parentRefs S i := by
          intro i
          unfold parentRefs
          have hupd := sumRange_point_update
            (f := fun p => if 3 ≤ p ∧ 0 < S.rc p then countIn i (S.children p) else 0)
            (g := fun p => if 3 ≤ p ∧ 0 < S'.rc p then countIn i (S'.children p) else 0)
            (u := u) cap hult
            (fun p _ hne => by simp [S', decOneSlot, hne])
          dsimp only at hupd
          have hfU : (if 3 ≤ u ∧ 0 < S.rc u then countIn i (S.children u) else 0) =
              countIn i (S.children u) := if_pos ⟨h3u, huPos⟩
          rw [hfU] at hupd
          by_cases h1 : S.rc u = 1
          · have hgU : (if 3 ≤ u ∧ 0 < S'.rc u then countIn i (S'.children u) else 0) = 0 := by
              simp [S', decOneSlot, h1]
            rw [hgU] at hupd
            rw [if_pos h1]
            omega
          · have hpos' : 0 < S'.rc u := by dsimp only [S', decOneSlot]; rw [if_pos rfl]; omega
            have hgU : (if 3 ≤ u ∧ 0 < S'.rc u then countIn i (S'.children u) else 0) =
                countIn i (S.children u) := by
              rw [if_pos ⟨h3u, hpos'⟩]; rfl
            rw [hgU] at hupd
            rw [if_neg h1]
            omega
        refine
          { cap_ge_3 := hinv.cap_ge_3
            rc_outside := fun p hp => by
              have h0 := hinv.rc_outside p hp
              have hle := hS'rc_le p
              omega
            roots_bounds := hinv.roots_bounds
            era_bounds := fun e he => by
              dsimp only [era'] at he
              by_cases h1 : S.rc u = 1
              · rw [if_pos h1] at he
                rcases List.mem_append.mp he with hch | hrest
                · exact (hinv.dag_acyclic u h3u hult huPos e hch).1
                · exact hinv.era_bounds e (List.mem_cons_of_mem u hrest)
              · rw [if_neg h1] at he
                exact hinv.era_bounds e (List.mem_cons_of_mem u he)
            dag_acyclic := fun p h3p hltp hrcp c hc => by
              have hrcOld : 0 < S.rc p := Nat.lt_of_lt_of_le hrcp (hS'rc_le p)
              exact hinv.dag_acyclic p h3p hltp hrcOld c hc
            rc_conserve := fun i h3i hlti => by
              have hconsOld := hinv.rc_conserve i h3i hlti
              have hpUpd := hparentUpd i
              have heraCnt : countIn i era' =
                  (if S.rc u = 1 then countIn i (S.children u) else 0) + countIn i rest := by
                dsimp only [era']
                by_cases h1 : S.rc u = 1
                · rw [if_pos h1, if_pos h1, countIn_append]
                · rw [if_neg h1, if_neg h1]; omega
              change S'.rc i = countIn i S.roots + countIn i era' + parentRefs S' i
              rw [heraCnt]
              by_cases hi : i = u
              · subst hi
                have hsrc : S'.rc i = S.rc i - 1 := by dsimp only [S', decOneSlot]; rw [if_pos rfl]
                rw [hsrc]
                have hci : countIn i (i :: rest) = 1 + countIn i rest := by
                  change (if i = i then 1 else 0) + countIn i rest = 1 + countIn i rest
                  rw [if_pos rfl]
                rw [hci] at hconsOld
                omega
              · have hsrc : S'.rc i = S.rc i := by dsimp only [S', decOneSlot]; rw [if_neg hi]
                rw [hsrc]
                have hne' : ¬ (u = i) := fun h => hi h.symm
                have hci : countIn i (u :: rest) = countIn i rest := by
                  change (if u = i then 1 else 0) + countIn i rest = countIn i rest
                  rw [if_neg hne']; omega
                rw [hci] at hconsOld
                omega }
      exact decRefWorklist_preserves_inv S' era' hinv'
    · have hnot : ¬ (3 ≤ u ∧ u < cap ∧ 0 < S.rc u) := fun h => h3u h.1
      unfold decRefWorklist
      dsimp only
      rw [dif_neg hnot]
      have hinv' : WorklistRCInv S rest :=
        { cap_ge_3 := hinv.cap_ge_3
          rc_outside := hinv.rc_outside
          roots_bounds := hinv.roots_bounds
          era_bounds := fun e he => hinv.era_bounds e (List.mem_cons_of_mem u he)
          dag_acyclic := hinv.dag_acyclic
          rc_conserve := fun i h3i hlti => by
            have hconsOld := hinv.rc_conserve i h3i hlti
            have hne : ¬ (u = i) := by omega
            have hci : countIn i (u :: rest) = countIn i rest := by
              change (if u = i then 1 else 0) + countIn i rest = countIn i rest
              rw [if_neg hne]; omega
            rw [hci] at hconsOld
            exact hconsOld }
      exact decRefWorklist_preserves_inv S rest hinv'
termination_by S era _ => (totalRC S, era.length)
decreasing_by
  · exact Prod.Lex.left _ _ (totalRC_decOneSlot_lt h3u hult huPos)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Erase one root handle `idx` and run cascading reference-count reclamation (`decRefCascade`). -/
def decRefCascade {cap : Nat} (S : RCSlab cap) (idx : Nat) : RCSlab cap :=
  decRefWorklist { S with roots := removeOne idx S.roots } [idx]

theorem decRefCascade_preserves_inv {cap : Nat} {S : RCSlab cap} (hinv : SlabRCInv S)
    {idx : Nat} (hmem : idx ∈ S.roots) :
    SlabRCInv (decRefCascade S idx) := by
  unfold decRefCascade
  apply decRefWorklist_preserves_inv
  refine
    { cap_ge_3 := hinv.cap_ge_3
      rc_outside := hinv.rc_outside
      roots_bounds := fun r hr => hinv.roots_bounds r (mem_of_mem_removeOne hr)
      era_bounds := fun e he => by
        simp only [List.mem_singleton] at he
        subst he; exact hinv.roots_bounds e hmem
      dag_acyclic := hinv.dag_acyclic
      rc_conserve := fun i h3i hlti => by
        have hconsOld := hinv.rc_conserve i h3i hlti
        change S.rc i = countIn i (removeOne idx S.roots) + countIn i [idx] + parentRefs S i
        simp only [countIn, Nat.add_zero] at hconsOld ⊢
        by_cases hi : i = idx
        · subst hi
          have hrem := countIn_removeOne_eq i S.roots hmem
          rw [if_pos rfl]
          omega
        · have hne' : ¬ (idx = i) := fun h => hi h.symm
          rw [countIn_removeOne_ne hi S.roots, if_neg hne']
          omega }

/-- Flat-slab RC execution operations (`alloc`, `inc`, `era`/`dec`). -/
inductive SlabOp where
  | alloc (freeIdx : Nat) (children : List Nat) : SlabOp
  | inc   (idx : Nat) : SlabOp
  | dec   (idx : Nat) : SlabOp
  deriving DecidableEq, Repr

/-- Validity precondition for one flat-slab RC step. -/
def SlabOp.Valid {cap : Nat} (S : RCSlab cap) : SlabOp → Prop
  | .alloc freeIdx ch =>
      3 ≤ freeIdx ∧ freeIdx < cap ∧ S.rc freeIdx = 0 ∧
      ∀ c ∈ ch, c < cap ∧ (3 ≤ c → 0 < S.rc c)
  | .inc idx => idx < cap ∧ (3 ≤ idx → 0 < S.rc idx)
  | .dec idx => idx ∈ S.roots

def SlabOp.exec {cap : Nat} (S : RCSlab cap) : SlabOp → RCSlab cap
  | .alloc freeIdx ch => allocSlot S freeIdx ch
  | .inc idx => incRef S idx
  | .dec idx => decRefCascade S idx

/-- Multi-step valid trace execution starting from `S`. -/
inductive ValidSlabTrace {cap : Nat} : RCSlab cap → List SlabOp → RCSlab cap → Prop where
  | nil (S : RCSlab cap) : ValidSlabTrace S [] S
  | cons {S S' : RCSlab cap} {op : SlabOp} {ops : List SlabOp}
      (hval : op.Valid S)
      (hrest : ValidSlabTrace (op.exec S) ops S') :
      ValidSlabTrace S (op :: ops) S'

theorem validSlabTrace_preserves_inv {cap : Nat} {S S' : RCSlab cap} {ops : List SlabOp}
    (hinv : SlabRCInv S) (htr : ValidSlabTrace S ops S') :
    SlabRCInv S' := by
  induction htr with
  | nil _ => exact hinv
  | @cons S0 S1 op ops hval _ ih =>
    apply ih
    cases op with
    | alloc freeIdx ch =>
      exact allocSlot_preserves_inv hinv hval.1 hval.2.1 hval.2.2.1 hval.2.2.2
    | inc idx =>
      exact incRef_preserves_inv hinv hval.1 hval.2
    | dec idx =>
      exact decRefCascade_preserves_inv hinv hval

/-- **HEADLINE THEOREM 4 (`slab_rc_zero_leak_and_bounds_safety`)**:
    For EVERY valid flat-slab execution trace of `allocSlot` / `incRef` / `decRefCascade`
    starting from `initSlab cap` (`3 ≤ cap`):
    1. **Zero out-of-bounds indices**: every root and every live slot's child pointer is `< cap`;
    2. **Zero dangling slab pointers**: every dynamic root and every live slot's dynamic child
       has `rc ≥ 1`;
    3. **Exact zero-leak upon complete root erasure**: whenever all roots are erased
       (`S'.roots = []`), EVERY slot has `rc = 0` and **`liveSlots S' = 0`**! -/
theorem slab_rc_zero_leak_and_bounds_safety {cap : Nat} (hcap : 3 ≤ cap)
    {ops : List SlabOp} {S' : RCSlab cap}
    (htr : ValidSlabTrace (initSlab cap) ops S') :
    SlabRCInv S' ∧
    (∀ r ∈ S'.roots, r < cap ∧ (3 ≤ r → 1 ≤ S'.rc r)) ∧
    (∀ p, 3 ≤ p → p < cap → 0 < S'.rc p →
      ∀ c ∈ S'.children p, c < cap ∧ (3 ≤ c → 1 ≤ S'.rc c)) ∧
    (S'.roots = [] → (∀ i, S'.rc i = 0) ∧ liveSlots S' = 0) := by
  have hinv := validSlabTrace_preserves_inv (initSlab_inv hcap) htr
  have hdang := slabRCInv_zero_dangling hinv
  exact ⟨hinv, hdang.1, hdang.2, slabRCInv_zero_leak hinv⟩

/-! ============================================================================
    PART 5 — Unified Track 36S Master Theorem (`flat_slab_gpu_kernel_master`)
    ============================================================================ -/

/-- **UNIFIED TRACK 36S MASTER THEOREM (`flat_slab_gpu_kernel_master`)**:
    Certifies the complete flat-slab GPU/ASIC hardware kernel (`in4in_gpu_slab_rs v0.5/v0.6` &
    `in4in_cuda_v03`) end-to-end in standalone `Init`-only Lean `4.24.0`:
    1. **Exact 64-Byte Hardware Slot Layouts & Zero-Overflow `HybridBitLen` (`> 10^{182}` bits)**;
    2. **Exact Myers Skew-Binary `LeftSpineJump` (`myers_skew_jump_invariant`) & `O(log |D|)`
       `dropFront` (`≤ 2 · log₂(D + 1) + 2` hops; `Fibonacci_500 > 10^{100}` bits in `≤ 18 ≤ 24` hops!)**;
    3. **Exact `MatrixSLP` Flat-Slab Compilation**;
    4. **Exact `lead0` Packed `u16`/`LEAD0_NONE`, `sh_∞` Coboundary Propagation, & `DyadInt`
       Early-Exit `Beta` & `COMM` Soundness**;
    5. **Exact Flat-Slab Reference-Counting Bounds Safety, Zero Dangling Pointers, & Zero-Leak
       Reclamation (`liveSlots = 0`)**! -/
theorem flat_slab_gpu_kernel_master :
    -- (1) Exact 64-byte aligned hardware cache-line layouts & zero-overflow `> 10^{182}` bits
    (reprCTotalBytes l1RopeSlot64Fields = 64 ∧ reprCZeroPaddingAligned l1RopeSlot64Fields = true ∧
     reprCTotalBytes l1BitSlot64Fields = 64 ∧ reprCZeroPaddingAligned l1BitSlot64Fields = true ∧
     reprCTotalBytes l1BitAuxSlot64Fields = 64 ∧ reprCZeroPaddingAligned l1BitAuxSlot64Fields = true ∧
     reprCTotalBytes bigLimbSlot64Fields = 64 ∧ reprCZeroPaddingAligned bigLimbSlot64Fields = true ∧
     10 ^ 182 < CHUNK_RADIX ^ 2 ∧
     (∀ a b : HybridBitLen, (a.add b).toNat = a.toNat + b.toNat ∧ (a.mul b).toNat = a.toNat * b.toNat)) ∧
    -- (2) Myers skew-binary `LeftSpineJump` invariant + `≤ 2 · log₂(D+1) + 2` hops + `Fibonacci_500`
    ((∀ l r ws, MyersSpineInv l ws → BitLenSound r →
        MyersSpineInv (mkCatWithJump l r) (myersPushWeight ws)) ∧
     (∀ u ws k, MyersSpineInv u ws →
        (leftSpineDropFront u k).1 = u.expand.drop k ∧
        (leftSpineDropFront u k).2 ≤ 2 * log2Nat (u.leftDepth + 1) + 2) ∧
     (let F500 := (fibSpinePair 500).1
      F500.leftDepth = 500 ∧ 10 ^ 100 < F500.bitLen ∧
      ∀ k : Nat, (leftSpineDropFront F500 k).1 = F500.expand.drop k ∧
                 (leftSpineDropFront F500 k).2 ≤ 24)) ∧
    -- (3) Exact `MatrixSLP` flat-slab compilation
    (∀ m : MatrixSLPExpr, ∃ ws,
      MyersSpineInv (compileMatrixSLPToSlab m) ws ∧
      (compileMatrixSLPToSlab m).expand = m.expand ∧
      (HybridBitLen.ofNat (compileMatrixSLPToSlab m).bitLen).toNat = m.expand.length) ∧
    -- (4) Exact `lead0` packed metadata, `sh_∞` coboundary laws, & `DyadInt` early-exit `Beta`/`COMM`
    ((∀ f g p1 p2, Lead0PackedSpec f p1 → Lead0PackedSpec g p2 →
        Lead0PackedSpec (fun w => g (f w)) (composeLead0Packed p1 p2)) ∧
     (∀ f p e, Lead0PackedSpec f p → Lead0PackedSpec (iterFun f e) (powLead0Packed p e)) ∧
     (∀ r1 r2, shInf (.cat r1 r2) = shInf r1 + shInf r2) ∧
     (∀ r, shInf (.rev r) = -(shInf r)) ∧
     (∀ r e, shInf (.pow r e) = (e : Int) * shInf r) ∧
     (∀ g j, HwJetCert g j →
        (hwEarlyBetaCheck j = some true → ∀ x, j.dom.mem x → HwDyad.zero.lt (g x) ∧ (g x).le HwDyad.one) ∧
        (hwEarlyBetaCheck j = some false → ∀ x, j.dom.mem x → HwDyad.one.lt (g x))) ∧
     (∀ g h jg jh, HwJetCert g jg → HwJetCert h jh → hwEarlyCommCheck jg jh = true →
        ∀ p p', jg.dom.mem p → jh.dom.mem p' → ¬ (g p).equiv (h p'))) ∧
    -- (5) Exact flat-slab RC bounds safety, zero dangling pointers, & zero-leak reclamation
    (∀ (cap : Nat), 3 ≤ cap → ∀ (ops : List SlabOp) (S' : RCSlab cap),
      ValidSlabTrace (initSlab cap) ops S' →
      (∀ r ∈ S'.roots, r < cap ∧ (3 ≤ r → 1 ≤ S'.rc r)) ∧
      (∀ p, 3 ≤ p → p < cap → 0 < S'.rc p →
        ∀ c ∈ S'.children p, c < cap ∧ (3 ≤ c → 1 ≤ S'.rc c)) ∧
      (S'.roots = [] → (∀ i, S'.rc i = 0) ∧ liveSlots S' = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨l1RopeSlot64_byteSize_eq_64.1, l1RopeSlot64_byteSize_eq_64.2,
            l1BitSlot64_byteSize_eq_64.1, l1BitSlot64_byteSize_eq_64.2,
            l1BitAuxSlot64_byteSize_eq_64.1, l1BitAuxSlot64_byteSize_eq_64.2,
            bigLimbSlot64_byteSize_eq_64.1, bigLimbSlot64_byteSize_eq_64.2,
            bigLimb_two_slots_exceed_10_pow_182.1,
            fun a b => ⟨hybridBitLen_add_exact a b, hybridBitLen_mul_exact a b⟩⟩
  · refine ⟨fun _ _ _ hl hr => myers_skew_jump_invariant hl hr,
            fun _ _ k hinv => left_spine_drop_front_olog_hops hinv k, ?_⟩
    have hf := fibonacci_500_olog_hops_and_exceeds_10_pow_100
    exact ⟨hf.1, hf.2.1, fun k => ⟨(hf.2.2 k).1, (hf.2.2 k).2.2⟩⟩
  · exact matrixSLP_to_flatSlab_exact
  · refine ⟨fun _ _ _ _ hf hg => compose_lead0_sound hf hg,
            fun _ _ e hf => pow_lead0_sound hf e,
            sh_inf_cat_add, sh_inf_rev_neg, sh_inf_pow_mul,
            fun _ _ hg => dyadInt_early_beta_sound hg,
            fun _ _ _ _ hg hh hchk => dyadInt_early_comm_sound hg hh hchk⟩
  · intro cap hcap ops S' htr
    have h := slab_rc_zero_leak_and_bounds_safety hcap htr
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end S8S10.FlatSlabGPUKernelCorrectness
