#![forbid(unsafe_code)]
//! Candidate 101 (`s8s10-cdd101`) Track 27H: `IN4IN-HW` (`in4in_gpu_slab_rs` `v0.1.0`)
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), Zero-Dependency, Zero-Heap-Per-Node,
//! GPU (CUDA/WGSL/Vulkan) & LC-IC ASIC/FPGA-Friendly Flat `u32`-Indexed Slab Engine
//! with S8S-IO / CTL-IO Lock-Free Subsystems (`CTL_MEMO`, `CTL_TRANS`, `CTL_ERA`, `IO_PAIR`/`IO_BETA`)
//! and Wavefront/Warp (`W = 32` / `64`) Bulk-Synchronous Parallel Scheduling.

pub mod benchmarks;
pub mod bigint;
pub mod bits;
pub mod layer0;
pub mod layer1;
pub mod slab;
pub mod term;

/// Compile-time and runtime struct size summary for GPU/ASIC hardware layout verification.
#[derive(Copy, Clone, Debug)]
pub struct StructSizeAudit {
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
