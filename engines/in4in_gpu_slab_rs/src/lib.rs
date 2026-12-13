#![forbid(unsafe_code)]
//! Candidate 101 (`s8s10-cdd101`) Track 29K: `IN4IN-HW` (`in4in_gpu_slab_rs` `v0.3.0`)
//!
//! Ultimate Flagship Hardware-First Converged Flat-Slab Engine:
//! - 100% Safe (`#![forbid(unsafe_code)]`), Zero-Dependency, Zero-Heap-Per-Node
//! - 32B Pure Layer-0 Speculative Fast-Start (`fast_layer0.rs`) with `ClosedBox` + `DynClone` + `EagerEra` + `DemandWalk`
//! - Seamless promotion on first `dup_comm` to flat `u32`-indexed POD slabs (`L0Slot=32B`, `L1RopeSlot/L1BitSlot/BigLimbSlot=64B`)
//! - Strictly Lazy Free-Group Boundary-LCP Cancellation + Generalized Conjugate-Power Folding + Sound Cylinder Suffix-Stripping
//! - Lock-Free S8S-IO / CTL-IO (`CTL_MEMO`, `CTL_ZMEMO`, `CTL_TRANS`, `CTL_DROP`, `CTL_ERA`, `IO_PAIR`/`IO_BETA`)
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
