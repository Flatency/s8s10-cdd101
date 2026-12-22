#![forbid(unsafe_code)]
//! Track 48F: `IN4IN-HW` (`in4in_gpu_slab_rs` `v0.8.1`)
//!
//! Next-Generation Flagship Hardware-First Converged Flat-Slab Engine:
//! - 100% Safe (`#![forbid(unsafe_code)]`), Zero-Dependency, Zero-Heap-Per-Node
//! - Bit-for-bit preserved 10 GPU/ASIC POD struct widths (`FastL0Cell=32B`, `L0Slot=32B`,
//!   `L0BkSlot=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`,
//!   `ZEntrySlot=32B`, `BasePtSlot=8B`, `IOMsg=32B`) — `0` extra bytes!
//! - `v0.8.1` Upgrade 1 (`47C`): Proved-sound conservative `max_ts + 1` `RankWordDAG` + bidirectional
//!   hierarchical `OrderCut / GramCut` (`b ≤ 8`) fast-path (`0` false positives, exact `BitSlp` fallback)
//! - `v0.8.1` Upgrade 2 (`47F`): Stackless register-only `Cut64` (`eval_cut64_stackless`,
//!   `cut64_apply_two_decide`, `cut64_loop_decide`) + `CoalescedO1` `base_pt`/`sh_exact` refinement
//!   + zero-`WaitPair` inline pair resolution!
//! - `v0.8.0` Upgrades (`Germs` Beta-Free `[w]X` + `FreeRack` `L1A` Origin & `SL_2(F_65521)` + `Cut64` `L1B`)
//! - `v0.7.0`..`v0.4.0` Breakthroughs (`CtlBetaThreshTable`, `CtlRevBasePtTable`, `CtlLocalIdForwardTable`,
//!   `DyadInt`/`BBox`, `sh_∞`, `CtlCoreJetTable`, `lead0` zero-byte packing, Myers `LeftSpineJump`,
//!   `CtlOrbitTable`, `CtlCancelTable`, `BasePtSlot`, Wavefront/Multi-Core/DemandWalk, `>10^{182}`b `BigLimb`).

pub mod benchmarks;
pub mod bigint;
pub mod bits;
pub mod fast_layer0;
pub mod layer0;
pub mod layer1;
pub mod rank_gramcut;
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
