#![forbid(unsafe_code)]
//! Track 46F: `IN4IN-HW` (`in4in_gpu_slab_rs` `v0.8.0`)
//!
//! Next-Generation Flagship Hardware-First Converged Flat-Slab Engine:
//! - 100% Safe (`#![forbid(unsafe_code)]`), Zero-Dependency, Zero-Heap-Per-Node
//! - Bit-for-bit preserved 10 GPU/ASIC POD struct widths (`FastL0Cell=32B`, `L0Slot=32B`,
//!   `L0BkSlot=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`,
//!   `ZEntrySlot=32B`, `BasePtSlot=8B`, `IOMsg=32B`)
//! - `v0.8.0` Upgrade 1 (`Germs`): Beta-Free `[w]X` & O(1)-Coalescing Beta-Free (`100%` `BetaQuery` / `WaitBeta` elimination, `0` POD overhead)
//! - `v0.8.0` Upgrade 2 (`FreeRack` `L1A`): Proved-sound `O(1)` Origin Separation (`a_orig != b_orig => COMM`) + `SL_2(F_65521)` Directed Group Keys packed in spare `L0BkSlot.w[6..8]` (`mat_a != mat_b => COMM`, plus toggleable experimental `L1A` key-equality `ANN` ablation mode)
//! - `v0.8.0` Upgrade 3 (`L1B` `Cut64`): Zero-allocation 64-bit register exact + monotone interval Thompson-$F$ cut (`ANN`/`COMM`/direction without touching `BitSlab`/`ZEntry`)
//! - `v0.7.0` Upgrade 1 (`36G`): Exact `BetaQuery` Half-Space Dualization `(U·V)(o) ≤ o ↔ U(o) ≤ V⁻¹(o)` + Trailing `lo ≥ 1` Stripping + Flat-Slab `CtlBetaThreshTable` & `CtlRevBasePtTable`
//! - `v0.7.0` Upgrade 2 (`36E`): Prefix-Guarded Online Local-`id` Core Forwarding (`CtlLocalIdForwardTable`) with Path Compression & Exact `1^∞`-Aware Cylinder Guard Specialization
//! - 32B Pure Layer-0 Speculative Fast-Start (`fast_layer0.rs`) with `ClosedBox` + `DynClone` + `EagerEra` + `DemandWalk`
//! - `v0.6.0` Upgrade 1 (`35H`): `O(1)` Asymptotic-Shift Homology `sh_∞(Q_rel) ≠ 0` Instant `COMM` Short-Circuit (saturation-guarded inside `64B` `L1RopeSlot` + closed-UTLC `orig_id` guard)
//! - `v0.6.0` Upgrade 2 (`35I`): Exact `DyadInt` / `BBox` Early-Exit `Beta` & `COMM` Image-Interval Bounds (100% sound for ALL of Thompson-$F$)
//! - `v0.6.0` Upgrade 3 (`35L`): Inert-Wrapper Stripping (`Rev`/`Lift`/BBox-inert `Cat`) + Preallocated Flat-Slab Global Cross-Node Shift-Invariant Canonical-Core 1-Jet Cache (`CtlCoreJetTable`)
//! - `v0.5.0` Upgrades 1–3 (`33D`/`31D`/`33E`/`33B`): `O(1)` Leading-`0` Skip, Myers `LeftSpineJump`, `SchedPolicy::BetaFirst`
//! - `v0.4.0` Breakthroughs 1–3: `L0BkSlot.w[5]` `base_pt_idx` Shortcut, Flat-Slab `CtlOrbitTable` + Track 30C DAG-Sharing Guard, Mirror-Aware Canonical Folding + `CtlCancelTable`
//! - Lock-Free S8S-IO / CTL-IO (`CTL_MEMO`, `CTL_ZMEMO`, `CTL_ORBIT`, `CTL_CORE_JET`, `CTL_CANCEL`, `CTL_TRANS`, `CTL_DROP`, `CTL_ERA`, `IO_PAIR`/`IO_BETA`)
//! - Wavefront/Warp (`W = 32` / `64`) Bulk-Synchronous + Multi-Core + `DemandWalk` Execution
//! - Rope-Level `Pow`/shift coalescing & `> 10^{182}`-bit `BigLimbSlot` precision.

pub mod benchmarks;
pub mod bigint;
pub mod bits;
pub mod fast_layer0;
pub mod layer0;
pub mod layer1;
pub mod slab;
pub mod term;

/// Compile-time and runtime struct size summary for GPU/ASIC hardware layout verification.
#[derive(Copy, Clone, Debug)]
pub struct StructSizeAudit {
    pub fast_l0_cell: usize,
    pub l0_slot: usize,
    pub l0_bk_slot: usize,
    pub l1_rope_slot: usize,
    pub l1_bit_slot: usize,
    pub l1_bit_aux_slot: usize,
    pub big_limb_slot: usize,
    pub z_entry_slot: usize,
    pub base_pt_slot: usize,
    pub io_msg: usize,
}

pub const fn struct_size_audit() -> StructSizeAudit {
    StructSizeAudit {
        fast_l0_cell: core::mem::size_of::<fast_layer0::Layer0Cell>(),
        l0_slot: core::mem::size_of::<layer0::L0Slot>(),
        l0_bk_slot: core::mem::size_of::<layer0::L0BkSlot>(),
        l1_rope_slot: core::mem::size_of::<layer1::L1RopeSlot>(),
        l1_bit_slot: core::mem::size_of::<bits::L1BitSlot>(),
        l1_bit_aux_slot: core::mem::size_of::<bits::L1BitAuxSlot>(),
        big_limb_slot: core::mem::size_of::<bigint::BigLimbSlot>(),
        z_entry_slot: core::mem::size_of::<layer1::ZEntrySlot>(),
        base_pt_slot: core::mem::size_of::<layer1::BasePtSlot>(),
        io_msg: core::mem::size_of::<slab::IOMsg>(),
    }
}

// Compile-time hardware alignment / width guarantees!
const _: () = {
    assert!(core::mem::size_of::<fast_layer0::Layer0Cell>() == 32);
    assert!(core::mem::size_of::<layer0::L0Slot>() == 32);
    assert!(core::mem::size_of::<layer0::L0BkSlot>() == 32);
    assert!(core::mem::size_of::<layer1::L1RopeSlot>() == 64);
    assert!(core::mem::size_of::<bits::L1BitSlot>() == 64);
    assert!(core::mem::size_of::<bits::L1BitAuxSlot>() == 64);
    assert!(core::mem::size_of::<bigint::BigLimbSlot>() == 64);
    assert!(core::mem::size_of::<layer1::ZEntrySlot>() == 32);
    assert!(core::mem::size_of::<layer1::BasePtSlot>() == 8);
    assert!(core::mem::size_of::<slab::IOMsg>() == 32);
};
