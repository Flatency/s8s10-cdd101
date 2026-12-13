//! Layer-0 GPU/ASIC-Friendly Flat-Slab Engine (`layer0.rs`) for `IN4IN-HW` (`in4in_gpu_slab_rs`).
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO `Arc`, ZERO `Box`, ZERO `Mutex`, ZERO `RwLock`,
//! ZERO `Condvar`, ZERO heap allocation during reduction!
//!
//! Architecture:
//! - `L1SharedHost` (`Sync`): lock-free flat `L1SlabStore` + lock-free S8S-IO `FlatRingBuf` (`req_ring`, `ack_ring`).
//! - `L0CoreState`: fixed-width **`L0Slot` (32B)** + **`L0BkSlot` (32B)** + preallocated flat rings!
//! - Split ownership allows `std::thread::scope` OS worker threads to borrow `&self.shared` while
//!   Thread 0 mutates `&mut self.l0` concurrently — ZERO `Arc`, ZERO `Mutex`, ZERO `Condvar`!

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use crate::bigint::{FlatLen, FxHashMap, FxHashSet};
use crate::bits::{LocalL1Stats, PassIdx, BIT_EMPTY};
use crate::layer1::{L1SlabStore, L1Worker, RopeCtx, ROPE_DEL0_FWD, ROPE_ID, ROPE_X0};
use crate::slab::{
    FlatEraRing, FlatRingBuf, IOMsg, SlabConfig, IO_OP_ACK_TRUE, IO_OP_BETA_REQ, IO_OP_PAIR_REQ,
    IO_OP_SHUTDOWN,
};
use crate::term::{TermArena, TermId, TermNode};

pub const POS: bool = true;
pub const NEG: bool = false;

// =============================================================================
// Packed `u32` Endpoint Encoding (ZERO enum tag overhead!)
// =============================================================================

pub const EP_UNLINKED: u32 = 0;
pub const EP_ROOT: u32 = 1;
pub const EP_SOCK_BASE: u32 = 2; // 2..=5 -> Sock(0..=3)

#[inline(always)]
pub const fn ep_sock(s: u8) -> u32 {
    EP_SOCK_BASE + (s as u32)
}

#[inline(always)]
pub const fn ep_is_sock(ep: u32) -> bool {
    ep >= EP_SOCK_BASE && ep < EP_SOCK_BASE + 4
}

#[inline(always)]
pub const fn ep_sock_id(ep: u32) -> u8 {
    (ep - EP_SOCK_BASE) as u8
}

#[inline(always)]
pub const fn ep_port(nid: u32, slot: u8) -> u32 {
    ((nid + 1) << 3) | ((slot as u32) & 7)
}

#[inline(always)]
pub const fn ep_is_port(ep: u32) -> bool {
    ep >= 8
}

#[inline(always)]
pub const fn ep_node(ep: u32) -> u32 {
    (ep >> 3) - 1
}

#[inline(always)]
pub const fn ep_slot(ep: u32) -> u8 {
    (ep & 7) as u8
}

// =============================================================================
// Slot Tags & Fixed-Width `L0Slot` (32B) + `L0BkSlot` (32B)
// =============================================================================

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
#[repr(u8)]
pub enum SlotTag {
    Free = 0,
    Lam = 1,
    App = 2,
    LApp = 3,
    Frc = 4,
    NfrcPos = 5,
    NfrcNeg = 6,
    EraPos = 7,
    EraNeg = 8,
    DupPos = 9,
    DupNeg = 10,
    MgrPos = 11,
    MgrNeg = 12,
    WaitBeta = 13,
    WaitPair = 14,
}

impl SlotTag {
    #[inline(always)]
    pub const fn from_u32(v: u32) -> Self {
        match v & 0xF {
            1 => SlotTag::Lam,
            2 => SlotTag::App,
            3 => SlotTag::LApp,
            4 => SlotTag::Frc,
            5 => SlotTag::NfrcPos,
            6 => SlotTag::NfrcNeg,
            7 => SlotTag::EraPos,
            8 => SlotTag::EraNeg,
            9 => SlotTag::DupPos,
            10 => SlotTag::DupNeg,
            11 => SlotTag::MgrPos,
            12 => SlotTag::MgrNeg,
            13 => SlotTag::WaitBeta,
            14 => SlotTag::WaitPair,
            _ => SlotTag::Free,
        }
    }

    #[inline(always)]
    pub const fn is_core(self) -> bool {
        (self as u8) >= 1 && (self as u8) <= 10
    }

    #[inline(always)]
    pub const fn is_mgr(self) -> bool {
        matches!(self, SlotTag::MgrPos | SlotTag::MgrNeg)
    }

    #[inline(always)]
    pub const fn is_wait(self) -> bool {
        matches!(self, SlotTag::WaitBeta | SlotTag::WaitPair)
    }

    #[inline(always)]
    pub const fn is_dup(self) -> bool {
        matches!(self, SlotTag::DupPos | SlotTag::DupNeg)
    }

    #[inline(always)]
    pub const fn is_era(self) -> bool {
        matches!(self, SlotTag::EraPos | SlotTag::EraNeg)
    }

    #[inline(always)]
    pub const fn principal_pol(self) -> bool {
        matches!(
            self,
            SlotTag::Lam
                | SlotTag::LApp
                | SlotTag::NfrcPos
                | SlotTag::EraPos
                | SlotTag::DupPos
                | SlotTag::MgrPos
        )
    }

    #[inline(always)]
    pub const fn aux_arity(self) -> usize {
        match self {
            SlotTag::Free | SlotTag::EraPos | SlotTag::EraNeg => 0,
            SlotTag::Frc | SlotTag::NfrcPos | SlotTag::NfrcNeg | SlotTag::MgrPos | SlotTag::MgrNeg => 1,
            SlotTag::Lam | SlotTag::App | SlotTag::LApp | SlotTag::DupPos | SlotTag::DupNeg => 2,
            SlotTag::WaitBeta | SlotTag::WaitPair => 4,
        }
    }

    #[inline(always)]
    pub const fn aux_pol(self, idx: usize) -> bool {
        match (self, idx) {
            (SlotTag::Lam, 0) => POS,
            (SlotTag::Lam, 1) => NEG,
            (SlotTag::App, 0) => NEG,
            (SlotTag::App, 1) => POS,
            (SlotTag::LApp, 0) => NEG,
            (SlotTag::LApp, 1) => NEG,
            (SlotTag::Frc, 0) => POS,
            (SlotTag::NfrcNeg, 0) => POS,
            (SlotTag::NfrcPos, 0) => NEG,
            (SlotTag::DupNeg, 0) => POS,
            (SlotTag::DupNeg, 1) => POS,
            (SlotTag::DupPos, 0) => NEG,
            (SlotTag::DupPos, 1) => NEG,
            _ => unreachable!(),
        }
    }
}

const L0_FLAG_POS: u32 = 1 << 4;
const L0_FLAG_LIVE: u32 = 1 << 5;
const L0_FLAG_NON_ID_BK: u32 = 1 << 6;

/// Flat GPU/LC-IC Layer-0 Node Slot (`#[repr(C)]`, EXACTLY 32 bytes = 8 x u32!).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct L0Slot {
    pub tag_flags: u32,
    pub ports: [u32; 3],
    pub bk_handle: u32,
    pub aux: u32,
    pub aux2: u32,
    pub meta: u32,
}

impl L0Slot {
    #[inline(always)]
    pub const fn tag(&self) -> SlotTag {
        SlotTag::from_u32(self.tag_flags)
    }

    #[inline(always)]
    pub const fn is_live(&self) -> bool {
        (self.tag_flags & L0_FLAG_LIVE) != 0
    }

    #[inline(always)]
    pub const fn principal_pol(&self) -> bool {
        (self.tag_flags & L0_FLAG_POS) != 0
    }

    #[inline(always)]
    pub const fn aux_arity(&self) -> usize {
        self.tag().aux_arity()
    }

    #[inline(always)]
    pub fn get_port(&self, s: u8) -> u32 {
        if self.tag().is_wait() {
            match s {
                1 => self.ports[1],
                2 => self.ports[2],
                3 => self.ports[0],
                4 => self.aux,
                _ => EP_UNLINKED,
            }
        } else {
            self.ports[s as usize]
        }
    }

    #[inline(always)]
    pub fn set_port(&mut self, s: u8, ep: u32) {
        if self.tag().is_wait() {
            match s {
                1 => self.ports[1] = ep,
                2 => self.ports[2] = ep,
                3 => self.ports[0] = ep,
                4 => self.aux = ep,
                _ => panic!("invalid wait port {}", s),
            }
        } else {
            self.ports[s as usize] = ep;
        }
    }

    #[inline(always)]
    pub const fn mgr_potential(&self) -> i64 {
        if self.tag().is_mgr() {
            if self.aux2 == ROPE_ID {
                4
            } else {
                6
            }
        } else {
            0
        }
    }
}

/// Companion Layer-0 Bookkeeping Side Slot (`#[repr(C)]`, EXACTLY 32 bytes = 8 x u32!).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct L0BkSlot {
    pub w: [u32; 8],
}

// =============================================================================
// Fixed-Capacity Preallocated Flat Ring Queues
// =============================================================================

struct FlatPairRing {
    buf: Vec<(u32, u32)>,
    mask: usize,
    head: usize,
    tail: usize,
}

impl FlatPairRing {
    fn new(cap_pow2: usize) -> Self {
        let cap = cap_pow2.max(256).next_power_of_two();
        Self {
            buf: vec![(0, 0); cap],
            mask: cap - 1,
            head: 0,
            tail: 0,
        }
    }

    #[inline(always)]
    fn capacity(&self) -> usize {
        self.buf.capacity()
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.tail.wrapping_sub(self.head)
    }

    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.head == self.tail
    }

    #[inline(always)]
    fn push_back(&mut self, item: (u32, u32)) {
        assert!(
            self.len() <= self.mask,
            "FlatPairRing exhausted (cap={})",
            self.buf.len()
        );
        self.buf[self.tail & self.mask] = item;
        self.tail = self.tail.wrapping_add(1);
    }

    #[inline(always)]
    fn pop_front(&mut self) -> Option<(u32, u32)> {
        if self.head == self.tail {
            return None;
        }
        let item = self.buf[self.head & self.mask];
        self.head = self.head.wrapping_add(1);
        Some(item)
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.head = 0;
        self.tail = 0;
    }
}

struct FlatWaitRing {
    buf: Vec<(u32, bool)>,
    mask: usize,
    head: usize,
    tail: usize,
}

impl FlatWaitRing {
    fn new(cap_pow2: usize) -> Self {
        let cap = cap_pow2.max(256).next_power_of_two();
        Self {
            buf: vec![(0, false); cap],
            mask: cap - 1,
            head: 0,
            tail: 0,
        }
    }

    #[inline(always)]
    fn capacity(&self) -> usize {
        self.buf.capacity()
    }

    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.head == self.tail
    }

    #[inline(always)]
    fn push_back(&mut self, item: (u32, bool)) {
        assert!(
            self.tail.wrapping_sub(self.head) <= self.mask,
            "FlatWaitRing exhausted"
        );
        self.buf[self.tail & self.mask] = item;
        self.tail = self.tail.wrapping_add(1);
    }

    #[inline(always)]
    fn pop_front(&mut self) -> Option<(u32, bool)> {
        if self.head == self.tail {
            return None;
        }
        let item = self.buf[self.head & self.mask];
        self.head = self.head.wrapping_add(1);
        Some(item)
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.head = 0;
        self.tail = 0;
    }
}

struct ContractBuf {
    num_socks: usize,
    sock_outer: [u32; 4],
    pending: [(u32, u32); 16],
    pending_len: usize,
}

impl ContractBuf {
    #[inline(always)]
    fn new(num_socks: usize, sock_outer: [u32; 4]) -> Self {
        Self {
            num_socks,
            sock_outer,
            pending: [(EP_UNLINKED, EP_UNLINKED); 16],
            pending_len: 0,
        }
    }

    #[inline(always)]
    fn patch(&mut self, u: u32, v: u32) {
        self.pending[self.pending_len] = (u, v);
        self.pending_len += 1;
    }
}

// =============================================================================
// Scheduler Modes & Hardware Telemetry Stats
// =============================================================================

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum ScheduleMode {
    Sequential,
    Warp(usize),
    MultiCoreWarp { threads: usize, warp_width: usize },
}

#[derive(Clone, Debug, Default)]
pub struct HwStats {
    pub u_commits: u64,
    pub l0_silent_steps: u64,
    pub l0_wait_spawns: u64,
    pub l0_wait_wakes: u64,
    pub beta_commits: u64,
    pub beta_inline_eal: u64,
    pub dup_ann: u64,
    pub dup_ann_inline_eal: u64,
    pub dup_comm: u64,
    pub dup_app: u64,
    pub dup_lam: u64,
    pub dup_lapp: u64,
    pub era_commits: u64,
    pub born_managers: u64,
    pub cert_violations: u64,
    pub max_potential: i64,
    pub max_live_l0: usize,
    pub max_live_l0_bk: usize,
    pub max_live_managers: usize,
    pub max_concurrent_waits: usize,
    pub wavefronts: u64,
    pub total_warp_lanes_fired: u64,
    pub max_warp_lanes_fired: usize,
    pub warp_width: usize,
    pub l0_total_rewrites: u64,
    pub l0_eal_fast_hits: u64,
    pub l0_no_io_hits: u64,
    pub l0_slot_touches: u64,
    pub io_msgs_sent: u64,
    pub io_worker_executed: u64,
    pub io_inline_fast: u64,
    pub zero_heap_alloc_during_run: bool,
    pub halted: bool,
    pub wall_ms: f64,
}

impl HwStats {
    pub fn mean_warp_occupancy(&self) -> f64 {
        if self.wavefronts == 0 || self.warp_width == 0 {
            return 0.0;
        }
        (self.total_warp_lanes_fired as f64)
            / ((self.wavefronts as f64) * (self.warp_width as f64))
    }

    pub fn mean_lanes_per_wavefront(&self) -> f64 {
        if self.wavefronts == 0 {
            return 0.0;
        }
        (self.total_warp_lanes_fired as f64) / (self.wavefronts as f64)
    }

    pub fn l0_eal_hit_rate_pct(&self) -> f64 {
        if self.l0_total_rewrites == 0 {
            return 0.0;
        }
        100.0 * (self.l0_eal_fast_hits as f64) / (self.l0_total_rewrites as f64)
    }

    pub fn l0_no_io_hit_rate_pct(&self) -> f64 {
        if self.l0_total_rewrites == 0 {
            return 0.0;
        }
        100.0 * (self.l0_no_io_hits as f64) / (self.l0_total_rewrites as f64)
    }

    pub fn est_bytes_touched(&self, l1: &LocalL1Stats) -> u64 {
        self.l0_slot_touches
            .saturating_mul(32)
            .saturating_add(l1.l1_slot_touches.saturating_mul(64))
            .saturating_add(self.io_msgs_sent.saturating_mul(32))
    }

    pub fn bytes_per_commit(&self, l1: &LocalL1Stats) -> f64 {
        let u = self.u_commits.max(1) as f64;
        (self.est_bytes_touched(l1) as f64) / u
    }
}

#[derive(Clone, Debug)]
pub struct SlabTeardownAudit {
    pub live_l0: usize,
    pub live_l0_bk: usize,
    pub live_ropes: usize,
    pub live_bits: usize,
    pub live_big_limbs: usize,
    pub live_base_pts: usize,
    pub live_zentries: usize,
    pub peak_l0: usize,
    pub peak_l0_bk: usize,
    pub peak_ropes: usize,
    pub peak_bits: usize,
    pub peak_big_limbs: usize,
    pub peak_base_pts: usize,
    pub peak_zentries: usize,
    pub allocated_ropes: u64,
    pub reclaimed_ropes: u64,
    pub allocated_bits: u64,
    pub reclaimed_bits: u64,
    pub zero_heap_alloc_during_run: bool,
    pub leak_free: bool,
}

// =============================================================================
// Split `L1SharedHost` (`Sync`) + `L0CoreState` (Mutable Thread-0 State)
// =============================================================================

pub struct L1SharedHost {
    pub store: L1SlabStore,
    pub req_ring: FlatRingBuf,
    pub ack_ring: FlatRingBuf,
}

pub struct L0CoreState {
    pub era: FlatEraRing,
    pub l1_stats: LocalL1Stats,
    pub l0_slots: Vec<L0Slot>,
    l0_free_head: u32,
    l0_bump: u32,
    live_l0: usize,
    pub l0_bk: Vec<L0BkSlot>,
    l0_bk_free_head: u32,
    l0_bk_bump: u32,
    live_l0_bk: usize,
    next_orig_id: u32,
    pub root_mate: u32,
    active_ring: FlatPairRing,
    prio_rings: [FlatPairRing; 4],
    pub use_demand_prio: bool,
    ready_waits: FlatWaitRing,
    in_flight_queries: usize,
    io_epoch: u32,
    pub closed_loops: u64,
    current_potential: i64,
    live_managers: usize,
    live_waits: usize,
    pub stats: HwStats,
    era_cap: usize,
}

impl L0CoreState {
    fn new(cfg: SlabConfig) -> Self {
        let l0_cap = cfg.l0_cap.max(256);
        let l0_bk_cap = cfg.l0_bk_cap.max(128);
        let prio_cap = (cfg.active_ring_cap / 4).max(256);
        Self {
            era: FlatEraRing::new(cfg.era_ring_cap),
            l1_stats: LocalL1Stats::default(),
            l0_slots: vec![L0Slot::default(); l0_cap],
            l0_free_head: u32::MAX,
            l0_bump: 0,
            live_l0: 0,
            l0_bk: vec![L0BkSlot::default(); l0_bk_cap],
            l0_bk_free_head: 0,
            l0_bk_bump: 1,
            live_l0_bk: 0,
            next_orig_id: 1,
            root_mate: EP_UNLINKED,
            active_ring: FlatPairRing::new(cfg.active_ring_cap),
            prio_rings: [
                FlatPairRing::new(prio_cap),
                FlatPairRing::new(prio_cap),
                FlatPairRing::new(prio_cap),
                FlatPairRing::new(prio_cap),
            ],
            use_demand_prio: false,
            ready_waits: FlatWaitRing::new(cfg.io_ring_cap),
            in_flight_queries: 0,
            io_epoch: 0,
            closed_loops: 0,
            current_potential: 0,
            live_managers: 0,
            live_waits: 0,
            stats: HwStats::default(),
            era_cap: cfg.era_ring_cap,
        }
    }

    #[inline(always)]
    fn ctx<'a>(&'a mut self, shared: &'a L1SharedHost) -> RopeCtx<'a> {
        RopeCtx::new(&shared.store, &mut self.l1_stats, &mut self.era)
    }

    #[inline(always)]
    fn drain_era(&mut self, shared: &L1SharedHost) {
        shared.store.drain_era(&mut self.era, &mut self.l1_stats);
    }

    #[inline(always)]
    fn alloc_l0_bk(&mut self, w: [u32; 8]) -> u32 {
        let idx = if self.l0_bk_free_head != 0 {
            let cur = self.l0_bk_free_head;
            self.l0_bk_free_head = self.l0_bk[cur as usize].w[0];
            cur
        } else {
            let fresh = self.l0_bk_bump;
            assert!(
                (fresh as usize) < self.l0_bk.len(),
                "L0BkSlot slab exhausted (cap={})",
                self.l0_bk.len()
            );
            self.l0_bk_bump += 1;
            fresh
        };
        self.l0_bk[idx as usize].w = w;
        self.live_l0_bk += 1;
        if self.live_l0_bk > self.stats.max_live_l0_bk {
            self.stats.max_live_l0_bk = self.live_l0_bk;
        }
        self.stats.l0_slot_touches += 1;
        idx
    }

    #[inline(always)]
    fn free_l0_bk(&mut self, idx: u32) -> [u32; 8] {
        debug_assert!(idx != 0);
        let w = self.l0_bk[idx as usize].w;
        self.l0_bk[idx as usize].w[0] = self.l0_bk_free_head;
        self.l0_bk_free_head = idx;
        self.live_l0_bk -= 1;
        self.stats.l0_slot_touches += 1;
        w
    }

    #[inline(always)]
    fn alloc_l0_raw(&mut self, slot: L0Slot) -> u32 {
        let id = if self.l0_free_head != u32::MAX {
            let cur = self.l0_free_head;
            self.l0_free_head = self.l0_slots[cur as usize].meta;
            cur
        } else {
            let fresh = self.l0_bump;
            assert!(
                (fresh as usize) < self.l0_slots.len(),
                "L0Slot slab exhausted (cap={})",
                self.l0_slots.len()
            );
            self.l0_bump += 1;
            fresh
        };
        self.l0_slots[id as usize] = slot;
        self.live_l0 += 1;
        if self.live_l0 > self.stats.max_live_l0 {
            self.stats.max_live_l0 = self.live_l0;
        }
        if self.live_managers > self.stats.max_live_managers {
            self.stats.max_live_managers = self.live_managers;
        }
        self.stats.l0_slot_touches += 1;
        id
    }

    #[inline(always)]
    fn pop_l0_node(&mut self, nid: u32) -> (L0Slot, Option<[u32; 8]>) {
        let slot = self.l0_slots[nid as usize];
        debug_assert!(slot.is_live(), "popped dead L0Slot {}", nid);
        let bk = if slot.bk_handle != 0 {
            Some(self.free_l0_bk(slot.bk_handle))
        } else {
            None
        };
        self.l0_slots[nid as usize].tag_flags = 0;
        self.l0_slots[nid as usize].meta = self.l0_free_head;
        self.l0_free_head = nid;
        self.live_l0 -= 1;
        self.stats.l0_slot_touches += 1;
        if slot.tag().is_mgr() {
            self.live_managers -= 1;
            self.current_potential -= slot.mgr_potential();
        } else if slot.tag().is_wait() {
            self.live_waits -= 1;
        }
        (slot, bk)
    }

    fn alloc_core(
        &mut self,
        shared: &L1SharedHost,
        tag: SlotTag,
        p_acc: u32,
        acc0: u32,
        acc1: u32,
        traj: u32,
        lvl: Option<i32>,
        orig_id: Option<u32>,
    ) -> u32 {
        debug_assert!(tag.is_core());
        let own_traj = if tag.is_dup() {
            if let Some(lv) = lvl {
                if lv == 0 {
                    ROPE_ID
                } else {
                    self.ctx(shared).mk_bshift(0, lv, false)
                }
            } else {
                traj
            }
        } else {
            ROPE_ID
        };
        let oid = if tag.is_dup() {
            match orig_id {
                Some(v) => v,
                None => {
                    let v = self.next_orig_id;
                    self.next_orig_id = self.next_orig_id.wrapping_add(1);
                    v
                }
            }
        } else {
            0
        };
        let has_acc = (p_acc | acc0 | acc1) != 0;
        let bk_handle = if has_acc {
            self.alloc_l0_bk([p_acc, acc0, acc1, own_traj, oid, 0, 0, 0])
        } else {
            0
        };
        let mut tf = (tag as u32) | L0_FLAG_LIVE;
        if tag.principal_pol() {
            tf |= L0_FLAG_POS;
        }
        if has_acc || own_traj != ROPE_ID {
            tf |= L0_FLAG_NON_ID_BK;
        }
        self.alloc_l0_raw(L0Slot {
            tag_flags: tf,
            ports: [EP_UNLINKED; 3],
            bk_handle,
            aux: if has_acc { 0 } else { own_traj },
            aux2: if has_acc { 0 } else { oid },
            meta: 0,
        })
    }

    #[inline(always)]
    fn alloc_mgr(&mut self, orient: bool, fwd: u32, bwd: u32) -> u32 {
        let tag = if orient == POS {
            SlotTag::MgrPos
        } else {
            SlotTag::MgrNeg
        };
        let mut tf = (tag as u32) | L0_FLAG_LIVE | L0_FLAG_NON_ID_BK;
        if orient == POS {
            tf |= L0_FLAG_POS;
        }
        let slot = L0Slot {
            tag_flags: tf,
            ports: [EP_UNLINKED; 3],
            bk_handle: 0,
            aux: fwd,
            aux2: bwd,
            meta: 0,
        };
        self.live_managers += 1;
        self.current_potential += slot.mgr_potential();
        self.alloc_l0_raw(slot)
    }

    #[inline(always)]
    fn unpack_core(&self, slot: &L0Slot, bk: Option<[u32; 8]>) -> (SlotTag, u32, u32, u32, u32, u32) {
        if let Some(w) = bk {
            (slot.tag(), w[0], w[1], w[2], w[3], w[4])
        } else {
            (slot.tag(), ROPE_ID, ROPE_ID, ROPE_ID, slot.aux, slot.aux2)
        }
    }

    #[inline(always)]
    fn set_mate(&mut self, ep: u32, target: u32) {
        if ep == EP_ROOT {
            self.root_mate = target;
        } else if ep_is_port(ep) {
            let nid = ep_node(ep);
            let s = ep_slot(ep);
            self.l0_slots[nid as usize].set_port(s, target);
            self.stats.l0_slot_touches += 1;
        } else {
            panic!("set_mate invalid ep {}", ep);
        }
    }

    #[inline(always)]
    fn get_mate(&self, ep: u32) -> u32 {
        if ep == EP_ROOT {
            self.root_mate
        } else if ep_is_port(ep) {
            let nid = ep_node(ep);
            let s = ep_slot(ep);
            self.l0_slots[nid as usize].get_port(s)
        } else {
            panic!("get_mate invalid ep {}", ep);
        }
    }

    #[inline(always)]
    fn pair_bucket(&self, pos_id: u32, neg_id: u32) -> usize {
        let ta = self.l0_slots[pos_id as usize].tag();
        let tb = self.l0_slots[neg_id as usize].tag();
        if ta.is_mgr() || tb.is_mgr() {
            return 0;
        }
        match (ta, tb) {
            (SlotTag::EraPos, _) | (_, SlotTag::EraNeg) => 0,
            (SlotTag::NfrcPos, SlotTag::NfrcNeg) | (SlotTag::Lam, SlotTag::Frc) => 0,
            (SlotTag::Lam, SlotTag::App)
            | (SlotTag::LApp, SlotTag::App)
            | (SlotTag::LApp, SlotTag::Frc)
            | (SlotTag::LApp, SlotTag::NfrcNeg) => 1,
            (SlotTag::Lam, SlotTag::NfrcNeg)
            | (SlotTag::NfrcPos, SlotTag::App)
            | (SlotTag::NfrcPos, SlotTag::Frc) => 2,
            _ => 3,
        }
    }

    #[inline(always)]
    fn has_active_l0(&self) -> bool {
        if self.use_demand_prio {
            !self.prio_rings[0].is_empty()
                || !self.prio_rings[1].is_empty()
                || !self.prio_rings[2].is_empty()
                || !self.prio_rings[3].is_empty()
        } else {
            !self.active_ring.is_empty()
        }
    }

    #[inline(always)]
    fn push_active_l0(&mut self, pair: (u32, u32)) {
        if self.use_demand_prio {
            let b = self.pair_bucket(pair.0, pair.1);
            self.prio_rings[b].push_back(pair);
        } else {
            self.active_ring.push_back(pair);
        }
    }

    #[inline(always)]
    fn pop_active_l0(&mut self) -> Option<(u32, u32)> {
        if self.use_demand_prio {
            for b in 0..4 {
                if let Some(p) = self.prio_rings[b].pop_front() {
                    return Some(p);
                }
            }
            None
        } else {
            self.active_ring.pop_front()
        }
    }

    #[inline(always)]
    fn link(&mut self, a: u32, b: u32) {
        if a == b {
            self.closed_loops += 1;
            return;
        }
        self.set_mate(a, b);
        self.set_mate(b, a);
        if ep_is_port(a) && ep_is_port(b) && ep_slot(a) == 0 && ep_slot(b) == 0 {
            let na = ep_node(a);
            let nb = ep_node(b);
            let pa = self.l0_slots[na as usize].principal_pol();
            let pb = self.l0_slots[nb as usize].principal_pol();
            debug_assert!(pa != pb, "Same polarity principal link {} -- {}", na, nb);
            let pair = if pa == POS { (na, nb) } else { (nb, na) };
            self.push_active_l0(pair);
        }
    }

    fn try_attach_acc(&mut self, ep: u32, acc: u32) -> bool {
        if !ep_is_port(ep) {
            return false;
        }
        let nid = ep_node(ep);
        let s = ep_slot(ep);
        if s < 1 || s > 2 {
            return false;
        }
        let slot = self.l0_slots[nid as usize];
        if !slot.tag().is_core() {
            return false;
        }
        if slot.bk_handle == 0 {
            let mut w = [0u32; 8];
            w[s as usize] = acc;
            w[3] = slot.aux;
            w[4] = slot.aux2;
            let bkh = self.alloc_l0_bk(w);
            let sl = &mut self.l0_slots[nid as usize];
            sl.bk_handle = bkh;
            sl.aux = 0;
            sl.aux2 = 0;
            sl.tag_flags |= L0_FLAG_NON_ID_BK;
            true
        } else {
            let bkh = slot.bk_handle as usize;
            if self.l0_bk[bkh].w[s as usize] == ROPE_ID {
                self.l0_bk[bkh].w[s as usize] = acc;
                true
            } else {
                false
            }
        }
    }

    fn begin_contract(
        &mut self,
        pos_id: u32,
        neg_id: u32,
    ) -> (L0Slot, Option<[u32; 8]>, L0Slot, Option<[u32; 8]>, ContractBuf, usize, usize) {
        let (a, abk) = self.pop_l0_node(pos_id);
        let (b, bbk) = self.pop_l0_node(neg_id);
        debug_assert_eq!(a.ports[0], ep_port(neg_id, 0));
        debug_assert_eq!(b.ports[0], ep_port(pos_id, 0));
        let ka = a.aux_arity();
        let kb = b.aux_arity();
        let total = ka + kb;

        let map_to_sock = |ep: u32| -> Option<u32> {
            if ep_is_port(ep) {
                let s = ep_slot(ep);
                if s >= 1 {
                    let nid = ep_node(ep);
                    if nid == pos_id && (s as usize) <= ka {
                        return Some(ep_sock(s - 1));
                    }
                    if nid == neg_id && (s as usize) <= kb {
                        return Some(ep_sock((ka + (s as usize) - 1) as u8));
                    }
                }
            }
            None
        };

        let mut sock_outer = [EP_UNLINKED; 4];
        for i in 0..ka {
            let other = a.ports[i + 1];
            sock_outer[i] = map_to_sock(other).unwrap_or(other);
        }
        for j in 0..kb {
            let other = b.ports[j + 1];
            sock_outer[ka + j] = map_to_sock(other).unwrap_or(other);
        }
        (a, abk, b, bbk, ContractBuf::new(total, sock_outer), ka, kb)
    }

    fn begin_contract_wait(&mut self, wait_id: u32) -> (L0Slot, [u32; 8], ContractBuf) {
        let (w, wbk) = self.pop_l0_node(wait_id);
        let bk = wbk.expect("Wait node must have L0BkSlot");
        let mut sock_outer = [EP_UNLINKED; 4];
        for i in 0..4 {
            let other = w.get_port((i + 1) as u8);
            if ep_is_port(other) && ep_node(other) == wait_id {
                let s = ep_slot(other);
                if (1..=4).contains(&s) {
                    sock_outer[i] = ep_sock(s - 1);
                    continue;
                }
            }
            sock_outer[i] = other;
        }
        (w, bk, ContractBuf::new(4, sock_outer))
    }

    fn end_contract(&mut self, buf: &ContractBuf) {
        let n = buf.num_socks;
        let mut sock_inner = [EP_UNLINKED; 4];
        for i in 0..buf.pending_len {
            let (u, v) = buf.pending[i];
            if ep_is_sock(u) && ep_is_sock(v) {
                let su = ep_sock_id(u) as usize;
                let sv = ep_sock_id(v) as usize;
                sock_inner[su] = v;
                sock_inner[sv] = u;
            } else if ep_is_sock(u) {
                sock_inner[ep_sock_id(u) as usize] = v;
            } else if ep_is_sock(v) {
                sock_inner[ep_sock_id(v) as usize] = u;
            } else {
                self.link(u, v);
            }
        }

        let mut visited_sock = [false; 4];
        for s in 0..n {
            for start_from_outer in [true, false] {
                let start_ep = if start_from_outer {
                    buf.sock_outer[s]
                } else {
                    sock_inner[s]
                };
                if ep_is_sock(start_ep) || visited_sock[s] {
                    continue;
                }
                let mut prev = start_ep;
                let mut cur_s = s;
                let end_ep = loop {
                    visited_sock[cur_s] = true;
                    let nxt = if buf.sock_outer[cur_s] == prev {
                        sock_inner[cur_s]
                    } else {
                        buf.sock_outer[cur_s]
                    };
                    if ep_is_sock(nxt) {
                        prev = ep_sock(cur_s as u8);
                        cur_s = ep_sock_id(nxt) as usize;
                    } else {
                        break nxt;
                    }
                };
                self.link(start_ep, end_ep);
            }
        }
        for s in 0..n {
            if !visited_sock[s] {
                self.closed_loops += 1;
                let mut cur = s;
                let mut prev = EP_UNLINKED;
                while !visited_sock[cur] {
                    visited_sock[cur] = true;
                    let n1 = buf.sock_outer[cur];
                    let n2 = sock_inner[cur];
                    let nxt = if n1 == prev { n2 } else { n1 };
                    prev = ep_sock(cur as u8);
                    if ep_is_sock(nxt) {
                        cur = ep_sock_id(nxt) as usize;
                    } else {
                        break;
                    }
                }
            }
        }
    }

    #[inline]
    fn emit_wire_pure(
        &mut self,
        buf: &mut ContractBuf,
        ep_from: u32,
        pol_from: bool,
        ep_to: u32,
        w_from_to: u32,
        born: &mut u64,
    ) {
        if w_from_to == ROPE_ID {
            buf.patch(ep_from, ep_to);
            return;
        }
        let m = self.alloc_mgr(pol_from, w_from_to, ROPE_ID);
        *born += 1;
        buf.patch(ep_from, ep_port(m, 1));
        buf.patch(ep_port(m, 0), ep_to);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_wire_fused(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        ep_a: u32,
        pol_a: bool,
        acc_a: u32,
        w_mid: PassIdx,
        ep_b: u32,
        acc_b: u32,
        born: &mut u64,
    ) {
        let fwd_part = if acc_b == ROPE_ID {
            self.ctx(shared).take_rope_pass(w_mid)
        } else if w_mid.idx() == ROPE_ID {
            self.ctx(shared).release_rope_pass(w_mid);
            acc_b
        } else {
            self.ctx(shared).mk_cat(w_mid, PassIdx::Move(acc_b), 0)
        };
        if acc_a == ROPE_ID {
            if fwd_part == ROPE_ID {
                buf.patch(ep_a, ep_b);
            } else {
                let m = self.alloc_mgr(pol_a, fwd_part, ROPE_ID);
                *born += 1;
                buf.patch(ep_a, ep_port(m, 1));
                buf.patch(ep_port(m, 0), ep_b);
            }
            return;
        }
        if fwd_part == ROPE_ID {
            let m = self.alloc_mgr(!pol_a, acc_a, ROPE_ID);
            *born += 1;
            buf.patch(ep_a, ep_port(m, 0));
            buf.patch(ep_port(m, 1), ep_b);
            return;
        }
        let bwd_part = self.ctx(shared).mk_rev(PassIdx::Move(acc_a));
        if self.ctx(shared).is_mirror(bwd_part, fwd_part) {
            self.era.push_rope(fwd_part);
            self.era.push_rope(bwd_part);
            buf.patch(ep_a, ep_b);
            return;
        }
        let m = self.alloc_mgr(pol_a, fwd_part, bwd_part);
        *born += 1;
        buf.patch(ep_a, ep_port(m, 1));
        buf.patch(ep_port(m, 0), ep_b);
    }

    #[allow(clippy::too_many_arguments)]
    fn absorb_mgr_into_core(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        mgr: L0Slot,
        ext_m: u32,
        core: L0Slot,
        core_bk: Option<[u32; 8]>,
        ext_c_start: u8,
        ext_c_len: usize,
        born: &mut u64,
    ) {
        let orient = mgr.principal_pol();
        let fwd = mgr.aux;
        let bwd = mgr.aux2;
        let (tag, p_acc, acc0, acc1, traj, orig_id) = self.unpack_core(&core, core_bk);
        if tag.is_era() {
            self.era.push_rope(fwd);
            self.era.push_rope(bwd);
            self.era.push_rope(p_acc);
            self.era.push_rope(acc0);
            self.era.push_rope(acc1);
            self.era.push_rope(traj);
            let ne = self.alloc_core(shared, tag, 0, 0, 0, 0, None, None);
            buf.patch(ext_m, ep_port(ne, 0));
            return;
        }
        let new_p_acc = {
            let mut ctx = self.ctx(shared);
            let rev_fwd = ctx.mk_rev(PassIdx::Move(fwd));
            ctx.mk_cat(PassIdx::Move(p_acc), PassIdx::Move(rev_fwd), 0)
        };
        let nc = self.alloc_core(
            shared,
            tag,
            new_p_acc,
            acc0,
            acc1,
            traj,
            None,
            if tag.is_dup() { Some(orig_id) } else { None },
        );
        if bwd == ROPE_ID {
            buf.patch(ext_m, ep_port(nc, 0));
        } else {
            let rev_bwd = self.ctx(shared).mk_rev(PassIdx::Move(bwd));
            self.emit_wire_pure(buf, ep_port(nc, 0), !orient, ext_m, rev_bwd, born);
        }
        for j in 0..ext_c_len {
            buf.patch(ep_sock(ext_c_start + j as u8), ep_port(nc, (j + 1) as u8));
        }
    }

    fn dispatch_io_beta(&mut self, shared: &L1SharedHost, w_ab: u32, wait_id: u32, lane: u32) {
        if w_ab == ROPE_ID || w_ab == ROPE_DEL0_FWD || shared.store.lo(w_ab) > 0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, true));
            return;
        }
        if w_ab == ROPE_X0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, false));
            return;
        }
        if shared.store.ts(w_ab) == 0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            let is_s0 = shared.store.sh(w_ab) == 0;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, is_s0));
            return;
        }
        if w_ab >= 3 {
            let bp = shared.store.ropes[w_ab as usize]
                .base_pt_idx
                .load(Ordering::Acquire);
            if bp >= 2 {
                let s_c = shared.store.base_pts.slots[(bp - 2) as usize]
                    .s_out
                    .load(Ordering::Relaxed);
                self.l1_stats.l1_steps += 3;
                self.l1_stats.query_beta_steps += 2;
                self.l1_stats.memo_base_hits += 1;
                self.era.push_rope(w_ab);
                self.stats.io_inline_fast += 1;
                self.ready_waits.push_back((wait_id, s_c == 0));
                return;
            }
        }
        self.in_flight_queries += 1;
        self.io_epoch = self.io_epoch.wrapping_add(1);
        let msg = IOMsg::beta_req(wait_id, w_ab, self.io_epoch, lane);
        while !shared.req_ring.try_push(msg) {
            std::hint::spin_loop();
        }
        self.stats.io_msgs_sent += 1;
    }

    fn dispatch_io_pair(
        &mut self,
        shared: &L1SharedHost,
        p_ja: u32,
        p_b: u32,
        wait_id: u32,
        lane: u32,
    ) {
        if p_ja == p_b {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            self.l1_stats.stab_cancels += 1;
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, true));
            return;
        }
        let w_loop = {
            let mut ctx = self.ctx(shared);
            let rev_b = ctx.mk_rev(PassIdx::Share(p_b));
            ctx.mk_cat(PassIdx::Share(p_ja), PassIdx::Move(rev_b), 0)
        };
        if w_loop == ROPE_ID
            || shared.store.lo(w_loop) > 0
            || (shared.store.ts(w_loop) == 0 && shared.store.sh(w_loop) == 0)
        {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            self.l1_stats.stab_cancels += 1;
            self.era.push_rope(w_loop);
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, true));
            return;
        }
        if shared.store.ts(w_loop) == 0 && shared.store.sh(w_loop) != 0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            self.l1_stats.stab_cancels += 1;
            self.era.push_rope(w_loop);
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, false));
            return;
        }
        self.l1_stats.l1_steps += 1;
        self.l1_stats.query_pair_steps += 1;
        self.era.push_rope(w_loop);

        self.in_flight_queries += 1;
        self.io_epoch = self.io_epoch.wrapping_add(1);
        let msg = IOMsg::pair_req(wait_id, p_ja, p_b, self.io_epoch, lane);
        while !shared.req_ring.try_push(msg) {
            std::hint::spin_loop();
        }
        self.stats.io_msgs_sent += 1;
    }

    fn step_wait_wake(&mut self, shared: &L1SharedHost, wait_id: u32, ans: bool) {
        let phi_before = self.current_potential;
        let mut born = 0u64;
        let (w, bk, mut buf) = self.begin_contract_wait(wait_id);
        self.stats.l0_wait_wakes += 1;
        self.stats.u_commits += 1;
        let w_ab = w.aux2;
        let [aa0, aa1, ab0, ab1, traj_a, traj_b, orig_a, orig_b] = bk;

        match w.tag() {
            SlotTag::WaitBeta => {
                self.stats.beta_commits += 1;
                let w_beta = if ans {
                    self.ctx(shared)
                        .mk_cat(PassIdx::Share(ROPE_DEL0_FWD), PassIdx::Move(w_ab), 0)
                } else {
                    let mut ctx = self.ctx(shared);
                    let lifted = ctx.mk_lift(PassIdx::Move(w_ab), 1);
                    ctx.mk_cat(PassIdx::Move(lifted), PassIdx::Share(ROPE_DEL0_FWD), 0)
                };
                self.emit_wire_fused(
                    shared,
                    &mut buf,
                    ep_sock(0),
                    NEG,
                    aa0,
                    PassIdx::Share(w_beta),
                    ep_sock(2),
                    ab0,
                    &mut born,
                );
                self.emit_wire_fused(
                    shared,
                    &mut buf,
                    ep_sock(1),
                    POS,
                    aa1,
                    PassIdx::Move(w_beta),
                    ep_sock(3),
                    ab1,
                    &mut born,
                );
            }
            SlotTag::WaitPair => {
                if ans {
                    self.stats.dup_ann += 1;
                    self.era.push_rope(traj_a);
                    self.era.push_rope(traj_b);
                    self.emit_wire_fused(
                        shared,
                        &mut buf,
                        ep_sock(0),
                        POS,
                        aa0,
                        PassIdx::Share(w_ab),
                        ep_sock(2),
                        ab0,
                        &mut born,
                    );
                    self.emit_wire_fused(
                        shared,
                        &mut buf,
                        ep_sock(1),
                        POS,
                        aa1,
                        PassIdx::Move(w_ab),
                        ep_sock(3),
                        ab1,
                        &mut born,
                    );
                } else {
                    self.stats.dup_comm += 1;
                    let (p_ja, p_jb) = {
                        let mut ctx = self.ctx(shared);
                        let p_ja = ctx.mk_cat(PassIdx::Move(traj_a), PassIdx::Share(w_ab), 0);
                        let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
                        let p_jb = ctx.mk_cat(PassIdx::Move(traj_b), PassIdx::Move(rev_w), 0);
                        (p_ja, p_jb)
                    };
                    let w0 = shared.store.retain_rope(w_ab);
                    let w1 = shared.store.retain_rope(w_ab);
                    let w2 = shared.store.retain_rope(w_ab);
                    let w3 = w_ab;
                    let pjb0 = shared.store.retain_rope(p_jb);
                    let pja0 = shared.store.retain_rope(p_ja);
                    let c0 = self.alloc_core(shared, SlotTag::DupNeg, 0, w0, w1, pjb0, None, Some(orig_b));
                    let c1 = self.alloc_core(shared, SlotTag::DupNeg, 0, w2, w3, p_jb, None, Some(orig_b));
                    let f0 = self.alloc_core(shared, SlotTag::DupPos, 0, 0, 0, pja0, None, Some(orig_a));
                    let f1 = self.alloc_core(shared, SlotTag::DupPos, 0, 0, 0, p_ja, None, Some(orig_a));
                    let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                    let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                    self.emit_wire_pure(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, &mut born);
                    self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(c1, 0), ra1, &mut born);
                    self.emit_wire_pure(&mut buf, ep_port(f0, 0), POS, ep_sock(2), ab0, &mut born);
                    self.emit_wire_pure(&mut buf, ep_port(f1, 0), POS, ep_sock(3), ab1, &mut born);
                    buf.patch(ep_port(c0, 1), ep_port(f0, 1));
                    buf.patch(ep_port(c0, 2), ep_port(f1, 1));
                    buf.patch(ep_port(c1, 1), ep_port(f0, 2));
                    buf.patch(ep_port(c1, 2), ep_port(f1, 2));
                }
            }
            _ => unreachable!(),
        }

        self.end_contract(&buf);

        let phi_after = self.current_potential;
        self.stats.born_managers += born;
        if phi_after > self.stats.max_potential {
            self.stats.max_potential = phi_after;
        }
        if 1 + (born as i64) + phi_after > phi_before + 21 {
            self.stats.cert_violations += 1;
        }
    }

    fn step_pair_l0(&mut self, shared: &L1SharedHost, pos_id: u32, neg_id: u32, lane: u32) {
        self.stats.l0_total_rewrites += 1;
        let phi_before = self.current_potential;
        let (a, abk, b, bbk, mut buf, ka, kb) = self.begin_contract(pos_id, neg_id);
        let mut born = 0u64;
        let mut is_commit = false;
        let mut is_wait_spawn = false;

        let ta = a.tag();
        let tb = b.tag();
        let pure_eal_inputs = a.bk_handle == 0 && b.bk_handle == 0 && !ta.is_mgr() && !tb.is_mgr();

        if ta.is_mgr() && tb.is_mgr() {
            self.stats.l0_no_io_hits += 1;
            let (af, ab) = (a.aux, a.aux2);
            let (bf, bb) = (b.aux, b.aux2);
            let wab = {
                let mut ctx = self.ctx(shared);
                let wa = ctx.mk_cat(PassIdx::Move(ab), PassIdx::Move(af), 0);
                let wb = ctx.mk_cat(PassIdx::Move(bb), PassIdx::Move(bf), 0);
                let rwb = ctx.mk_rev(PassIdx::Move(wb));
                ctx.mk_cat(PassIdx::Move(wa), PassIdx::Move(rwb), 0)
            };
            self.emit_wire_pure(&mut buf, ep_sock(0), POS, ep_sock(1), wab, &mut born);
            self.end_contract(&buf);
        } else if ta.is_mgr() {
            self.stats.l0_no_io_hits += 1;
            self.absorb_mgr_into_core(shared, &mut buf, a, ep_sock(0), b, bbk, ka as u8, kb, &mut born);
            self.end_contract(&buf);
        } else if tb.is_mgr() {
            self.stats.l0_no_io_hits += 1;
            self.absorb_mgr_into_core(shared, &mut buf, b, ep_sock(ka as u8), a, abk, 0, ka, &mut born);
            self.end_contract(&buf);
        } else {
            let (_, pa_acc, aa0, aa1, a_traj, a_orig) = self.unpack_core(&a, abk);
            let (_, pb_acc, ba0, ba1, b_traj, b_orig) = self.unpack_core(&b, bbk);

            if ta == SlotTag::EraPos || tb == SlotTag::EraNeg {
                is_commit = true;
                self.stats.era_commits += 1;
                self.stats.l0_no_io_hits += 1;
                if pure_eal_inputs {
                    self.stats.l0_eal_fast_hits += 1;
                }
                self.era.push_rope(pa_acc);
                self.era.push_rope(aa0);
                self.era.push_rope(aa1);
                self.era.push_rope(a_traj);
                self.era.push_rope(pb_acc);
                self.era.push_rope(ba0);
                self.era.push_rope(ba1);
                self.era.push_rope(b_traj);
                let (ext_start, other_tag) = if ta == SlotTag::EraPos {
                    (ka as u8, tb)
                } else {
                    (0u8, ta)
                };
                for j in 0..other_tag.aux_arity() {
                    let etag = if other_tag.aux_pol(j) == POS {
                        SlotTag::EraPos
                    } else {
                        SlotTag::EraNeg
                    };
                    let e = self.alloc_core(shared, etag, 0, 0, 0, 0, None, None);
                    buf.patch(ep_sock(ext_start + j as u8), ep_port(e, 0));
                }
                self.end_contract(&buf);
            } else {
                let w_ab = if pa_acc == ROPE_ID && pb_acc == ROPE_ID {
                    ROPE_ID
                } else {
                    let mut ctx = self.ctx(shared);
                    let rev_pb = ctx.mk_rev(PassIdx::Move(pb_acc));
                    ctx.mk_cat(PassIdx::Move(pa_acc), PassIdx::Move(rev_pb), 0)
                };

                match (ta, tb) {
                    (SlotTag::LApp, SlotTag::App | SlotTag::Frc | SlotTag::NfrcNeg) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let an = self.alloc_core(shared, SlotTag::App, 0, aa0, w_ab, 0, None, None);
                        let cn = self.alloc_core(shared, tb, 0, ba0, ba1, 0, None, None);
                        buf.patch(ep_sock(0), ep_port(an, 1));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(an, 0), ra1, &mut born);
                        buf.patch(ep_port(an, 2), ep_port(cn, 0));
                        for j in 0..kb {
                            buf.patch(ep_sock((ka + j) as u8), ep_port(cn, (j + 1) as u8));
                        }
                        self.end_contract(&buf);
                    }
                    (SlotTag::Lam, SlotTag::Frc) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let ln = self.alloc_core(shared, SlotTag::Lam, w_ab, aa0, aa1, 0, None, None);
                        buf.patch(ep_sock(0), ep_port(ln, 1));
                        buf.patch(ep_sock(1), ep_port(ln, 2));
                        self.emit_wire_pure(&mut buf, ep_port(ln, 0), POS, ep_sock(2), ba0, &mut born);
                        self.era.push_rope(ba1);
                        self.end_contract(&buf);
                    }
                    (SlotTag::NfrcPos, SlotTag::NfrcNeg) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        self.era.push_rope(aa1);
                        self.era.push_rope(ba1);
                        self.emit_wire_fused(
                            shared,
                            &mut buf,
                            ep_sock(0),
                            POS,
                            aa0,
                            PassIdx::Move(w_ab),
                            ep_sock(1),
                            ba0,
                            &mut born,
                        );
                        self.end_contract(&buf);
                    }
                    (SlotTag::Lam, SlotTag::NfrcNeg) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        self.era.push_rope(ba1);
                        let c0 = self.alloc_core(shared, SlotTag::Lam, w_ab, 0, 0, 0, None, None);
                        let f0n = self.alloc_core(shared, SlotTag::NfrcPos, 0, 0, 0, 0, None, None);
                        let f1n = self.alloc_core(shared, SlotTag::NfrcNeg, 0, 0, 0, 0, None, None);
                        self.emit_wire_pure(&mut buf, ep_port(c0, 0), POS, ep_sock(2), ba0, &mut born);
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure(&mut buf, ep_sock(0), NEG, ep_port(f0n, 0), ra0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(f1n, 0), ra1, &mut born);
                        buf.patch(ep_port(f0n, 1), ep_port(c0, 1));
                        buf.patch(ep_port(f1n, 1), ep_port(c0, 2));
                        self.end_contract(&buf);
                    }
                    (SlotTag::NfrcPos, _) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        self.era.push_rope(aa1);
                        let rev_w = self.ctx(shared).mk_rev(PassIdx::Move(w_ab));
                        let c0 = self.alloc_core(
                            shared,
                            tb,
                            rev_w,
                            0,
                            0,
                            b_traj,
                            None,
                            if tb == SlotTag::DupNeg { Some(b_orig) } else { None },
                        );
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        self.emit_wire_pure(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, &mut born);
                        let b_accs = [ba0, ba1];
                        let ar = tb.aux_arity();
                        for j in 0..ar {
                            let pol = tb.aux_pol(j);
                            let fj = self.alloc_core(
                                shared,
                                if pol == POS {
                                    SlotTag::NfrcPos
                                } else {
                                    SlotTag::NfrcNeg
                                },
                                0,
                                0,
                                0,
                                0,
                                None,
                                None,
                            );
                            self.emit_wire_pure(
                                &mut buf,
                                ep_port(fj, 0),
                                pol,
                                ep_sock((ka + j) as u8),
                                b_accs[j],
                                &mut born,
                            );
                            buf.patch(ep_port(c0, (j + 1) as u8), ep_port(fj, 1));
                        }
                        for j in ar..2 {
                            self.era.push_rope(b_accs[j]);
                        }
                        self.end_contract(&buf);
                    }
                    (SlotTag::DupPos, SlotTag::Frc | SlotTag::NfrcNeg) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        self.era.push_rope(ba1);
                        let c0 = self.alloc_core(shared, tb, 0, 0, 0, 0, None, None);
                        let c1 = self.alloc_core(shared, tb, 0, 0, 0, 0, None, None);
                        let f0 = self.alloc_core(
                            shared,
                            SlotTag::DupPos,
                            w_ab,
                            0,
                            0,
                            a_traj,
                            None,
                            Some(a_orig),
                        );
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(c1, 0), ra1, &mut born);
                        self.emit_wire_pure(&mut buf, ep_port(f0, 0), POS, ep_sock(2), ba0, &mut born);
                        buf.patch(ep_port(c0, 1), ep_port(f0, 1));
                        buf.patch(ep_port(c1, 1), ep_port(f0, 2));
                        self.end_contract(&buf);
                    }
                    (SlotTag::Lam, SlotTag::App) => {
                        if w_ab == ROPE_ID {
                            is_commit = true;
                            self.stats.beta_commits += 1;
                            self.stats.beta_inline_eal += 1;
                            self.stats.l0_no_io_hits += 1;
                            if pure_eal_inputs {
                                self.stats.l0_eal_fast_hits += 1;
                            }
                            self.emit_wire_fused(
                                shared,
                                &mut buf,
                                ep_sock(0),
                                NEG,
                                aa0,
                                PassIdx::Share(ROPE_DEL0_FWD),
                                ep_sock(2),
                                ba0,
                                &mut born,
                            );
                            self.emit_wire_fused(
                                shared,
                                &mut buf,
                                ep_sock(1),
                                POS,
                                aa1,
                                PassIdx::Share(ROPE_DEL0_FWD),
                                ep_sock(3),
                                ba1,
                                &mut born,
                            );
                            self.end_contract(&buf);
                        } else {
                            is_wait_spawn = true;
                            let w_for_query = shared.store.retain_rope(w_ab);
                            let bkh = self.alloc_l0_bk([aa0, aa1, ba0, ba1, 0, 0, 0, 0]);
                            let wid = self.alloc_l0_raw(L0Slot {
                                tag_flags: (SlotTag::WaitBeta as u32)
                                    | L0_FLAG_LIVE
                                    | L0_FLAG_NON_ID_BK,
                                ports: [EP_UNLINKED; 3],
                                bk_handle: bkh,
                                aux: EP_UNLINKED,
                                aux2: w_ab,
                                meta: 0,
                            });
                            self.live_waits += 1;
                            self.stats.l0_wait_spawns += 1;
                            if self.live_waits > self.stats.max_concurrent_waits {
                                self.stats.max_concurrent_waits = self.live_waits;
                            }
                            buf.patch(ep_sock(0), ep_port(wid, 1));
                            buf.patch(ep_sock(1), ep_port(wid, 2));
                            buf.patch(ep_sock(2), ep_port(wid, 3));
                            buf.patch(ep_sock(3), ep_port(wid, 4));
                            self.end_contract(&buf);
                            self.dispatch_io_beta(shared, w_for_query, wid, lane);
                        }
                    }
                    (SlotTag::DupPos, SlotTag::DupNeg) => {
                        if w_ab == ROPE_ID && a_traj == b_traj {
                            is_commit = true;
                            self.stats.dup_ann += 1;
                            self.stats.dup_ann_inline_eal += 1;
                            self.stats.l0_no_io_hits += 1;
                            if pure_eal_inputs {
                                self.stats.l0_eal_fast_hits += 1;
                            }
                            self.era.push_rope(a_traj);
                            self.era.push_rope(b_traj);
                            self.emit_wire_fused(
                                shared,
                                &mut buf,
                                ep_sock(0),
                                POS,
                                aa0,
                                PassIdx::Share(ROPE_ID),
                                ep_sock(2),
                                ba0,
                                &mut born,
                            );
                            self.emit_wire_fused(
                                shared,
                                &mut buf,
                                ep_sock(1),
                                POS,
                                aa1,
                                PassIdx::Share(ROPE_ID),
                                ep_sock(3),
                                ba1,
                                &mut born,
                            );
                            self.end_contract(&buf);
                        } else {
                            is_wait_spawn = true;
                            let p_ja = self
                                .ctx(shared)
                                .mk_cat(PassIdx::Share(a_traj), PassIdx::Share(w_ab), 0);
                            let pb_for_q = shared.store.retain_rope(b_traj);
                            let bkh = self
                                .alloc_l0_bk([aa0, aa1, ba0, ba1, a_traj, b_traj, a_orig, b_orig]);
                            let wid = self.alloc_l0_raw(L0Slot {
                                tag_flags: (SlotTag::WaitPair as u32)
                                    | L0_FLAG_LIVE
                                    | L0_FLAG_NON_ID_BK,
                                ports: [EP_UNLINKED; 3],
                                bk_handle: bkh,
                                aux: EP_UNLINKED,
                                aux2: w_ab,
                                meta: 0,
                            });
                            self.live_waits += 1;
                            self.stats.l0_wait_spawns += 1;
                            if self.live_waits > self.stats.max_concurrent_waits {
                                self.stats.max_concurrent_waits = self.live_waits;
                            }
                            buf.patch(ep_sock(0), ep_port(wid, 1));
                            buf.patch(ep_sock(1), ep_port(wid, 2));
                            buf.patch(ep_sock(2), ep_port(wid, 3));
                            buf.patch(ep_sock(3), ep_port(wid, 4));
                            self.end_contract(&buf);
                            self.dispatch_io_pair(shared, p_ja, pb_for_q, wid, lane);
                        }
                    }
                    (SlotTag::DupPos, SlotTag::App) => {
                        is_commit = true;
                        self.stats.dup_app += 1;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let (p_ja, rev_w) = {
                            let mut ctx = self.ctx(shared);
                            let p_ja = ctx.mk_cat(PassIdx::Move(a_traj), PassIdx::Share(w_ab), 0);
                            let rev_w = ctx.mk_rev(PassIdx::Move(w_ab));
                            (p_ja, rev_w)
                        };
                        let rw0 = shared.store.retain_rope(rev_w);
                        let pja0 = shared.store.retain_rope(p_ja);
                        let c0 = self.alloc_core(shared, SlotTag::App, rw0, 0, 0, 0, None, None);
                        let c1 = self.alloc_core(shared, SlotTag::App, rev_w, 0, 0, 0, None, None);
                        let f0 = self.alloc_core(shared, SlotTag::DupNeg, 0, 0, 0, pja0, None, Some(a_orig));
                        let f1 = self.alloc_core(shared, SlotTag::DupPos, 0, 0, 0, p_ja, None, Some(a_orig));
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(c1, 0), ra1, &mut born);
                        self.emit_wire_pure(&mut buf, ep_port(f0, 0), NEG, ep_sock(2), ba0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_port(f1, 0), POS, ep_sock(3), ba1, &mut born);
                        buf.patch(ep_port(c0, 1), ep_port(f0, 1));
                        buf.patch(ep_port(c1, 1), ep_port(f0, 2));
                        buf.patch(ep_port(c0, 2), ep_port(f1, 1));
                        buf.patch(ep_port(c1, 2), ep_port(f1, 2));
                        self.end_contract(&buf);
                    }
                    (SlotTag::Lam, SlotTag::DupNeg) => {
                        is_commit = true;
                        self.stats.dup_lam += 1;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let p_jb_lifted = {
                            let mut ctx = self.ctx(shared);
                            let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
                            let q = ctx.mk_cat(PassIdx::Move(b_traj), PassIdx::Move(rev_w), 0);
                            let lq = ctx.mk_lift(PassIdx::Move(q), 1);
                            ctx.mk_cat(PassIdx::Share(ROPE_X0), PassIdx::Move(lq), 0)
                        };
                        let w0 = shared.store.retain_rope(w_ab);
                        let p0 = shared.store.retain_rope(p_jb_lifted);
                        let c0 = self.alloc_core(shared, SlotTag::Lam, w0, 0, 0, 0, None, None);
                        let c1 = self.alloc_core(shared, SlotTag::Lam, w_ab, 0, 0, 0, None, None);
                        let f0 = self.alloc_core(shared, SlotTag::DupPos, 0, 0, 0, p0, None, Some(b_orig));
                        let f1 = self.alloc_core(shared, SlotTag::DupNeg, 0, 0, 0, p_jb_lifted, None, Some(b_orig));
                        self.emit_wire_pure(&mut buf, ep_port(c0, 0), POS, ep_sock(2), ba0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_port(c1, 0), POS, ep_sock(3), ba1, &mut born);
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure(&mut buf, ep_sock(0), NEG, ep_port(f0, 0), ra0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(f1, 0), ra1, &mut born);
                        buf.patch(ep_port(f0, 1), ep_port(c0, 1));
                        buf.patch(ep_port(f0, 2), ep_port(c1, 1));
                        buf.patch(ep_port(f1, 1), ep_port(c0, 2));
                        buf.patch(ep_port(f1, 2), ep_port(c1, 2));
                        self.end_contract(&buf);
                    }
                    (SlotTag::LApp, SlotTag::DupNeg) => {
                        is_commit = true;
                        self.stats.dup_lapp += 1;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let p_jb = {
                            let mut ctx = self.ctx(shared);
                            let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
                            ctx.mk_cat(PassIdx::Move(b_traj), PassIdx::Move(rev_w), 0)
                        };
                        let w0 = shared.store.retain_rope(w_ab);
                        let p0 = shared.store.retain_rope(p_jb);
                        let c0 = self.alloc_core(shared, SlotTag::LApp, w0, 0, 0, 0, None, None);
                        let c1 = self.alloc_core(shared, SlotTag::LApp, w_ab, 0, 0, 0, None, None);
                        let f0 = self.alloc_core(shared, SlotTag::DupNeg, 0, 0, 0, p0, None, Some(b_orig));
                        let f1 = self.alloc_core(shared, SlotTag::DupNeg, 0, 0, 0, p_jb, None, Some(b_orig));
                        self.emit_wire_pure(&mut buf, ep_port(c0, 0), POS, ep_sock(2), ba0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_port(c1, 0), POS, ep_sock(3), ba1, &mut born);
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure(&mut buf, ep_sock(0), POS, ep_port(f0, 0), ra0, &mut born);
                        self.emit_wire_pure(&mut buf, ep_sock(1), POS, ep_port(f1, 0), ra1, &mut born);
                        buf.patch(ep_port(f0, 1), ep_port(c0, 1));
                        buf.patch(ep_port(f0, 2), ep_port(c1, 1));
                        buf.patch(ep_port(f1, 1), ep_port(c0, 2));
                        buf.patch(ep_port(f1, 2), ep_port(c1, 2));
                        self.end_contract(&buf);
                    }
                    _ => {
                        self.era.push_rope(w_ab);
                        panic!("Unhandled active pair {:?} >< {:?}", ta, tb);
                    }
                }
            }
        }

        let phi_after = self.current_potential;
        self.stats.born_managers += born;
        if phi_after > self.stats.max_potential {
            self.stats.max_potential = phi_after;
        }
        if !is_wait_spawn {
            if is_commit {
                self.stats.u_commits += 1;
                if 1 + (born as i64) + phi_after > phi_before + 21 {
                    self.stats.cert_violations += 1;
                }
            } else {
                self.stats.l0_silent_steps += 1;
                if 1 + (born as i64) + phi_after > phi_before {
                    self.stats.cert_violations += 1;
                }
            }
        }
    }

    #[inline]
    fn pair_footprint(&self, p: u32, n: u32, out: &mut [u32; 6]) -> usize {
        out[0] = p;
        out[1] = n;
        let mut len = 2usize;
        let sa = &self.l0_slots[p as usize];
        let ka = sa.aux_arity();
        for i in 0..ka {
            let ep = sa.ports[i + 1];
            if ep_is_port(ep) {
                let nb = ep_node(ep);
                if nb != p && nb != n {
                    out[len] = nb;
                    len += 1;
                }
            }
        }
        let sb = &self.l0_slots[n as usize];
        let kb = sb.aux_arity();
        for j in 0..kb {
            let ep = sb.ports[j + 1];
            if ep_is_port(ep) {
                let nb = ep_node(ep);
                if nb != p && nb != n {
                    out[len] = nb;
                    len += 1;
                }
            }
        }
        len
    }

    fn step_wavefront_l0(
        &mut self,
        shared: &L1SharedHost,
        warp_width: usize,
        max_commits: u64,
    ) -> usize {
        let w = warp_width.clamp(1, 64);
        let mut batch = [(0u32, 0u32); 64];
        let mut batch_len = 0usize;
        let mut deferred = [(0u32, 0u32); 64];
        let mut defer_len = 0usize;
        let mut touched = [0u32; 384];
        let mut touched_len = 0usize;
        let mut fp = [0u32; 6];

        let scan_budget = w * 2;
        let mut scanned = 0usize;
        while batch_len < w && defer_len < 64 && scanned < scan_budget {
            let pair = match self.pop_active_l0() {
                Some(p) => p,
                None => break,
            };
            scanned += 1;
            let fp_len = self.pair_footprint(pair.0, pair.1, &mut fp);
            let mut conflict = false;
            'chk: for &id in &fp[..fp_len] {
                for &t in &touched[..touched_len] {
                    if t == id {
                        conflict = true;
                        break 'chk;
                    }
                }
            }
            if conflict {
                deferred[defer_len] = pair;
                defer_len += 1;
            } else {
                batch[batch_len] = pair;
                batch_len += 1;
                for &id in &fp[..fp_len] {
                    touched[touched_len] = id;
                    touched_len += 1;
                }
            }
        }
        for i in 0..defer_len {
            self.push_active_l0(deferred[i]);
        }
        if batch_len == 0 {
            return 0;
        }
        self.stats.wavefronts += 1;
        self.stats.total_warp_lanes_fired += batch_len as u64;
        if batch_len > self.stats.max_warp_lanes_fired {
            self.stats.max_warp_lanes_fired = batch_len;
        }
        for lane in 0..batch_len {
            if self.stats.u_commits >= max_commits {
                for rem in lane..batch_len {
                    self.push_active_l0(batch[rem]);
                }
                break;
            }
            let (p, n) = batch[lane];
            self.step_pair_l0(shared, p, n, lane as u32);
        }
        batch_len
    }

    #[inline]
    fn drain_acks(&mut self, shared: &L1SharedHost) {
        while let Some(msg) = shared.ack_ring.try_pop() {
            self.in_flight_queries -= 1;
            let ans = msg.op_flags == IO_OP_ACK_TRUE;
            self.ready_waits.push_back((msg.wait_slot, ans));
        }
    }
}

// =============================================================================
// Public Machine Wrapper (`IN4INHwMachine`)
// =============================================================================

pub struct IN4INHwMachine {
    pub shared: L1SharedHost,
    pub l0: L0CoreState,
}

impl IN4INHwMachine {
    pub fn new(cfg: SlabConfig) -> Self {
        Self {
            shared: L1SharedHost {
                store: L1SlabStore::new(cfg),
                req_ring: FlatRingBuf::new(cfg.io_ring_cap),
                ack_ring: FlatRingBuf::new(cfg.io_ring_cap),
            },
            l0: L0CoreState::new(cfg),
        }
    }

    pub fn set_demand_prio(&mut self, enable: bool) {
        self.l0.use_demand_prio = enable;
    }

    pub fn stats(&self) -> &HwStats {
        &self.l0.stats
    }

    pub fn l1_stats(&self) -> &LocalL1Stats {
        &self.l0.l1_stats
    }

    fn capacity_snapshot(&self) -> ([usize; 10], [usize; 10]) {
        (
            self.shared.store.capacity_signature(),
            [
                self.l0.l0_slots.capacity(),
                self.l0.l0_bk.capacity(),
                self.shared.req_ring.capacity(),
                self.shared.ack_ring.capacity(),
                self.l0.era.capacity(),
                self.l0.active_ring.capacity(),
                self.l0.prio_rings[0].capacity(),
                self.l0.prio_rings[1].capacity(),
                self.l0.prio_rings[2].capacity(),
                self.l0.ready_waits.capacity(),
            ],
        )
    }

    pub fn compile_term(&mut self, arena: &TermArena, root: TermId) -> usize {
        self.compile_term_with_placement(arena, root, false)
    }

    pub fn compile_term_with_placement(
        &mut self,
        arena: &TermArena,
        root: TermId,
        all_lapp: bool,
    ) -> usize {
        assert!(arena.is_closed(root), "IN4INHwMachine requires a closed lambda-term");

        #[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
        enum Joint {
            V(u32),
            Ep(u32, bool),
        }

        let mut adj: FxHashMap<Joint, Vec<(Joint, u32)>> = FxHashMap::default();
        let mut vid_counter = 0u32;

        fn vlink(
            l0: &mut L0CoreState,
            shared: &L1SharedHost,
            adj: &mut FxHashMap<Joint, Vec<(Joint, u32)>>,
            a: Joint,
            b: Joint,
            w: u32,
        ) {
            let w_rev = l0.ctx(shared).mk_rev(PassIdx::Share(w));
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, w_rev));
        }

        fn enc(
            l0: &mut L0CoreState,
            shared: &L1SharedHost,
            adj: &mut FxHashMap<Joint, Vec<(Joint, u32)>>,
            vid_counter: &mut u32,
            arena: &TermArena,
            t: TermId,
            all_lapp: bool,
        ) -> (Joint, FxHashMap<u32, (Joint, i32)>) {
            match arena.get(t) {
                TermNode::Var(idx) => {
                    *vid_counter += 1;
                    let j1 = Joint::V(*vid_counter);
                    *vid_counter += 1;
                    let j2 = Joint::V(*vid_counter);
                    vlink(l0, shared, adj, j1, j2, ROPE_ID);
                    let mut fvs = FxHashMap::default();
                    fvs.insert(idx, (j2, 0));
                    (j1, fvs)
                }
                TermNode::Lam(body) => {
                    let (body_root, body_fvs) = enc(l0, shared, adj, vid_counter, arena, body, all_lapp);
                    let l = l0.alloc_core(shared, SlotTag::Lam, 0, 0, 0, 0, None, None);
                    vlink(l0, shared, adj, Joint::Ep(ep_port(l, 2), NEG), body_root, ROPE_ID);
                    if let Some(&(j0, cnt0)) = body_fvs.get(&0) {
                        let w0 = if cnt0 <= 0 {
                            ROPE_ID
                        } else {
                            l0.ctx(shared).mk_bshift(0, cnt0, false)
                        };
                        vlink(l0, shared, adj, Joint::Ep(ep_port(l, 1), POS), j0, w0);
                    } else {
                        let e = l0.alloc_core(shared, SlotTag::EraNeg, 0, 0, 0, 0, None, None);
                        vlink(
                            l0,
                            shared,
                            adj,
                            Joint::Ep(ep_port(l, 1), POS),
                            Joint::Ep(ep_port(e, 0), NEG),
                            ROPE_ID,
                        );
                    }
                    let mut out_fvs = FxHashMap::default();
                    for (k, (vj, cnt)) in body_fvs {
                        if k > 0 {
                            out_fvs.insert(k - 1, (vj, cnt + 1));
                        }
                    }
                    (Joint::Ep(ep_port(l, 0), POS), out_fvs)
                }
                TermNode::App(f, arg) => {
                    let (fn_root, fn_fvs) = enc(l0, shared, adj, vid_counter, arena, f, all_lapp);
                    let (arg_root, arg_fvs) = enc(l0, shared, adj, vid_counter, arena, arg, all_lapp);
                    let active = !all_lapp;
                    let a = l0.alloc_core(
                        shared,
                        if active { SlotTag::App } else { SlotTag::LApp },
                        0,
                        0,
                        0,
                        0,
                        None,
                        None,
                    );
                    vlink(
                        l0,
                        shared,
                        adj,
                        Joint::Ep(ep_port(a, if active { 0 } else { 2 }), NEG),
                        fn_root,
                        ROPE_ID,
                    );
                    vlink(l0, shared, adj, Joint::Ep(ep_port(a, 1), NEG), arg_root, ROPE_ID);
                    let mut out_fvs = FxHashMap::default();
                    for (&x, &jc) in &fn_fvs {
                        if !arg_fvs.contains_key(&x) {
                            out_fvs.insert(x, jc);
                        }
                    }
                    for (x, (aj, acnt)) in arg_fvs {
                        if let Some(&(fj, fcnt)) = fn_fvs.get(&x) {
                            let dp = l0.alloc_core(
                                shared,
                                SlotTag::DupNeg,
                                0,
                                0,
                                0,
                                0,
                                Some(x as i32),
                                None,
                            );
                            let wf = if fcnt <= 0 {
                                ROPE_ID
                            } else {
                                l0.ctx(shared).mk_bshift(0, fcnt, false)
                            };
                            let wa = if acnt <= 0 {
                                ROPE_ID
                            } else {
                                l0.ctx(shared).mk_bshift(0, acnt, false)
                            };
                            vlink(l0, shared, adj, Joint::Ep(ep_port(dp, 1), POS), fj, wf);
                            vlink(l0, shared, adj, Joint::Ep(ep_port(dp, 2), POS), aj, wa);
                            out_fvs.insert(x, (Joint::Ep(ep_port(dp, 0), NEG), 0));
                        } else {
                            out_fvs.insert(x, (aj, acnt));
                        }
                    }
                    (Joint::Ep(ep_port(a, if active { 2 } else { 0 }), POS), out_fvs)
                }
            }
        }

        let (root_joint, fvs) = enc(
            &mut self.l0,
            &self.shared,
            &mut adj,
            &mut vid_counter,
            arena,
            root,
            all_lapp,
        );
        assert!(fvs.is_empty());
        let rd = self
            .l0
            .alloc_core(&self.shared, SlotTag::NfrcNeg, 0, 0, 0, 0, None, None);
        vlink(
            &mut self.l0,
            &self.shared,
            &mut adj,
            Joint::Ep(EP_ROOT, NEG),
            Joint::Ep(ep_port(rd, 1), POS),
            ROPE_ID,
        );
        vlink(
            &mut self.l0,
            &self.shared,
            &mut adj,
            Joint::Ep(ep_port(rd, 0), NEG),
            root_joint,
            ROPE_ID,
        );

        let keys: Vec<Joint> = adj.keys().copied().collect();
        let mut visited_eps: FxHashSet<u32> = FxHashSet::default();
        for j in keys {
            let (ep1, pol1) = match j {
                Joint::Ep(ep, pol) => (ep, pol),
                Joint::V(_) => continue,
            };
            if visited_eps.contains(&ep1) {
                continue;
            }
            let (mut prev, mut curr, mut acc) = {
                let (nxt, w_edge) = adj[&j][0];
                (j, nxt, self.shared.store.retain_rope(w_edge))
            };
            while matches!(curr, Joint::V(_)) {
                let (nxt, ws) = {
                    let nbrs = &adj[&curr];
                    if nbrs[0].0 == prev {
                        (nbrs[1].0, self.shared.store.retain_rope(nbrs[1].1))
                    } else {
                        (nbrs[0].0, self.shared.store.retain_rope(nbrs[0].1))
                    }
                };
                acc = self
                    .l0
                    .ctx(&self.shared)
                    .mk_cat(PassIdx::Move(acc), PassIdx::Move(ws), 0);
                prev = curr;
                curr = nxt;
            }
            let ep2 = match curr {
                Joint::Ep(ep, _) => ep,
                Joint::V(_) => unreachable!(),
            };
            visited_eps.insert(ep1);
            visited_eps.insert(ep2);
            if acc == ROPE_ID {
                self.l0.link(ep1, ep2);
            } else if !self.l0.try_attach_acc(ep1, acc) {
                let rev_acc = self.l0.ctx(&self.shared).mk_rev(PassIdx::Share(acc));
                if self.l0.try_attach_acc(ep2, rev_acc) {
                    self.l0.era.push_rope(acc);
                    self.l0.link(ep1, ep2);
                } else {
                    self.l0.era.push_rope(rev_acc);
                    let m = self.l0.alloc_mgr(pol1, acc, ROPE_ID);
                    self.l0.link(ep1, ep_port(m, 1));
                    self.l0.link(ep_port(m, 0), ep2);
                }
            } else {
                self.l0.link(ep1, ep2);
            }
        }

        for (_, edges) in adj.drain() {
            for (_, w) in edges {
                self.l0.era.push_rope(w);
            }
        }
        self.l0.drain_era(&self.shared);
        self.l0.live_l0
    }

    pub fn run(&mut self, mode: ScheduleMode, max_commits: u64, max_wall_s: f64) {
        let cap_before = self.capacity_snapshot();
        let t0 = Instant::now();

        match mode {
            ScheduleMode::Sequential => {
                self.l0.stats.warp_width = 1;
                self.run_1t_loop(1, max_commits, max_wall_s, t0);
            }
            ScheduleMode::Warp(w) => {
                let ww = w.clamp(1, 64);
                self.l0.stats.warp_width = ww;
                self.run_1t_loop(ww, max_commits, max_wall_s, t0);
            }
            ScheduleMode::MultiCoreWarp {
                threads,
                warp_width,
            } => {
                let ww = warp_width.clamp(1, 64);
                self.l0.stats.warp_width = ww;
                if threads <= 1 {
                    self.run_1t_loop(ww, max_commits, max_wall_s, t0);
                } else {
                    self.run_mt_scoped(threads, ww, max_commits, max_wall_s, t0);
                }
            }
        }

        self.l0.drain_era(&self.shared);
        let cap_after = self.capacity_snapshot();
        self.l0.stats.zero_heap_alloc_during_run = cap_before == cap_after;
        self.l0.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.l0.stats.halted = !self.l0.has_active_l0()
            && self.l0.ready_waits.is_empty()
            && self.l0.live_waits == 0;
    }

    fn run_1t_loop(&mut self, warp_width: usize, max_commits: u64, max_wall_s: f64, t0: Instant) {
        let mut tick = 0u64;
        let mut worker = L1Worker::new(&self.shared.store, self.l0.era_cap);

        while (self.l0.has_active_l0()
            || !self.l0.ready_waits.is_empty()
            || self.l0.in_flight_queries > 0)
            && self.l0.stats.u_commits < max_commits
        {
            if max_wall_s > 0.0 && (tick & 1023) == 0 && t0.elapsed().as_secs_f64() >= max_wall_s {
                break;
            }
            tick += 1;

            if !self.l0.ready_waits.is_empty() {
                let (wid, ans) = self.l0.ready_waits.pop_front().unwrap();
                self.l0.step_wait_wake(&self.shared, wid, ans);
            } else if self.l0.in_flight_queries >= 64 {
                if let Some(msg) = self.shared.req_ring.try_pop() {
                    let ans = match msg.op_flags {
                        IO_OP_PAIR_REQ => {
                            worker.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope)
                        }
                        IO_OP_BETA_REQ => worker.eval_query_beta(msg.arg0_rope),
                        _ => false,
                    };
                    self.l0.in_flight_queries -= 1;
                    self.l0.ready_waits.push_back((msg.wait_slot, ans));
                }
            } else if self.l0.has_active_l0() {
                if warp_width == 1 {
                    let (p, n) = self.l0.pop_active_l0().unwrap();
                    self.l0.stats.wavefronts += 1;
                    self.l0.stats.total_warp_lanes_fired += 1;
                    self.l0.stats.max_warp_lanes_fired = 1;
                    self.l0.step_pair_l0(&self.shared, p, n, 0);
                } else {
                    self.l0.step_wavefront_l0(&self.shared, warp_width, max_commits);
                }
            } else if let Some(msg) = self.shared.req_ring.try_pop() {
                let ans = match msg.op_flags {
                    IO_OP_PAIR_REQ => {
                        worker.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope)
                    }
                    IO_OP_BETA_REQ => worker.eval_query_beta(msg.arg0_rope),
                    _ => false,
                };
                self.l0.in_flight_queries -= 1;
                self.l0.ready_waits.push_back((msg.wait_slot, ans));
            }

            if !self.l0.era.is_empty() && (self.l0.era.len() >= 8 || !self.l0.has_active_l0()) {
                self.l0.drain_era(&self.shared);
            }
        }

        while let Some(msg) = self.shared.req_ring.try_pop() {
            match msg.op_flags {
                IO_OP_PAIR_REQ => {
                    self.l0.era.push_rope(msg.arg0_rope);
                    self.l0.era.push_rope(msg.arg1_rope);
                    self.l0.in_flight_queries -= 1;
                }
                IO_OP_BETA_REQ => {
                    self.l0.era.push_rope(msg.arg0_rope);
                    self.l0.in_flight_queries -= 1;
                }
                _ => {}
            }
        }
        worker.drain_era();
        self.l0.l1_stats.merge_from(&worker.stats);
    }

    fn run_mt_scoped(
        &mut self,
        num_threads: usize,
        warp_width: usize,
        max_commits: u64,
        max_wall_s: f64,
        t0: Instant,
    ) {
        let num_workers = num_threads - 1;
        let shutdown = AtomicBool::new(false);
        let era_cap = self.l0.era_cap;

        // Preallocate per-worker ERA rings BEFORE timed execution
        let mut worker_eras: Vec<FlatEraRing> = (0..num_workers)
            .map(|_| FlatEraRing::new(era_cap))
            .collect();
        let assist_era = FlatEraRing::new(era_cap);

        let shared = &self.shared;
        let l0 = &mut self.l0;

        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(num_workers);
            for (wid, w_era) in worker_eras.drain(..).enumerate() {
                let sd = &shutdown;
                let h = std::thread::Builder::new()
                    .stack_size(16 * 1024 * 1024)
                    .spawn_scoped(scope, move || {
                    let mut worker = L1Worker {
                        store: &shared.store,
                        stats: LocalL1Stats::default(),
                        era: w_era,
                    };
                    let mut executed = 0u64;
                    let mut idle_spins = 0u32;
                    loop {
                        if let Some(msg) = shared.req_ring.try_pop() {
                            idle_spins = 0;
                            if msg.op_flags == IO_OP_SHUTDOWN {
                                break;
                            }
                            let ans = match msg.op_flags {
                                IO_OP_PAIR_REQ => {
                                    worker.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope)
                                }
                                IO_OP_BETA_REQ => worker.eval_query_beta(msg.arg0_rope),
                                _ => continue,
                            };
                            executed += 1;
                            let ack = IOMsg::ack(msg.wait_slot, ans, msg.epoch_seq, wid as u32);
                            while !shared.ack_ring.try_push(ack) {
                                std::hint::spin_loop();
                            }
                        } else if sd.load(Ordering::Acquire) {
                            break;
                        } else {
                            idle_spins += 1;
                            if idle_spins < 256 {
                                std::hint::spin_loop();
                            } else {
                                std::thread::yield_now();
                                idle_spins = 0;
                            }
                        }
                    }
                    worker.drain_era();
                    (worker.stats, executed)
                })
                .expect("spawn scoped L1 worker");
                handles.push(h);
            }

            // Thread 0: Wavefront Layer-0 scheduler + lock-free work-stealing assist!
            let mut l0_assist = L1Worker {
                store: &shared.store,
                stats: LocalL1Stats::default(),
                era: assist_era,
            };
            let mut tick = 0u64;

            while (l0.has_active_l0()
                || !l0.ready_waits.is_empty()
                || l0.in_flight_queries > 0)
                && l0.stats.u_commits < max_commits
            {
                if max_wall_s > 0.0
                    && (tick & 1023) == 0
                    && t0.elapsed().as_secs_f64() >= max_wall_s
                {
                    break;
                }
                tick += 1;

                l0.drain_acks(shared);

                if !l0.ready_waits.is_empty() {
                    let (wid, ans) = l0.ready_waits.pop_front().unwrap();
                    l0.step_wait_wake(shared, wid, ans);
                } else if l0.in_flight_queries >= (shared.req_ring.capacity() / 2) {
                    if let Some(msg) = shared.req_ring.try_pop() {
                        let ans = match msg.op_flags {
                            IO_OP_PAIR_REQ => {
                                l0_assist.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope)
                            }
                            IO_OP_BETA_REQ => l0_assist.eval_query_beta(msg.arg0_rope),
                            _ => false,
                        };
                        l0.in_flight_queries -= 1;
                        l0.ready_waits.push_back((msg.wait_slot, ans));
                    } else {
                        l0.drain_acks(shared);
                    }
                } else if l0.has_active_l0() {
                    if warp_width == 1 {
                        let (p, n) = l0.pop_active_l0().unwrap();
                        l0.stats.wavefronts += 1;
                        l0.stats.total_warp_lanes_fired += 1;
                        l0.stats.max_warp_lanes_fired = 1;
                        l0.step_pair_l0(shared, p, n, 0);
                    } else {
                        l0.step_wavefront_l0(shared, warp_width, max_commits);
                    }
                } else if l0.in_flight_queries > 0 {
                    // Work-steal from req_ring on Thread 0, or spin-poll ack_ring!
                    if let Some(msg) = shared.req_ring.try_pop() {
                        let ans = match msg.op_flags {
                            IO_OP_PAIR_REQ => {
                                l0_assist.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope)
                            }
                            IO_OP_BETA_REQ => l0_assist.eval_query_beta(msg.arg0_rope),
                            _ => false,
                        };
                        l0.in_flight_queries -= 1;
                        l0.ready_waits.push_back((msg.wait_slot, ans));
                    } else {
                        let mut spins = 0u32;
                        while shared.ack_ring.is_empty() && shared.req_ring.is_empty() {
                            std::hint::spin_loop();
                            spins += 1;
                            if spins == 512 {
                                std::thread::yield_now();
                                spins = 0;
                            }
                        }
                        l0.drain_acks(shared);
                    }
                }

                if !l0.era.is_empty() && (l0.era.len() >= 8 || !l0.has_active_l0()) {
                    l0.drain_era(shared);
                }
            }

            // Finish all remaining in-flight tasks before shutting down workers (guarantees 0 leaks!)
            while l0.in_flight_queries > 0 {
                l0.drain_acks(shared);
                if l0.in_flight_queries == 0 {
                    break;
                }
                if let Some(msg) = shared.req_ring.try_pop() {
                    let ans = match msg.op_flags {
                        IO_OP_PAIR_REQ => {
                            l0_assist.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope)
                        }
                        IO_OP_BETA_REQ => l0_assist.eval_query_beta(msg.arg0_rope),
                        _ => false,
                    };
                    l0.in_flight_queries -= 1;
                    l0.ready_waits.push_back((msg.wait_slot, ans));
                } else {
                    std::hint::spin_loop();
                }
            }

            shutdown.store(true, Ordering::Release);
            for _ in 0..num_workers {
                let _ = shared.req_ring.try_push(IOMsg::shutdown());
            }

            let mut worker_exec_tot = 0u64;
            for h in handles {
                let (w_stats, w_exec) = h.join().expect("L1 worker thread panicked");
                l0.l1_stats.merge_from(&w_stats);
                worker_exec_tot += w_exec;
            }
            l0_assist.drain_era();
            l0.l1_stats.merge_from(&l0_assist.stats);
            l0.stats.io_worker_executed = worker_exec_tot;
        });
    }

    pub fn teardown_and_audit(&mut self) -> SlabTeardownAudit {
        while let Some(msg) = self.shared.req_ring.try_pop() {
            match msg.op_flags {
                IO_OP_PAIR_REQ => {
                    self.l0.era.push_rope(msg.arg0_rope);
                    self.l0.era.push_rope(msg.arg1_rope);
                }
                IO_OP_BETA_REQ => {
                    self.l0.era.push_rope(msg.arg0_rope);
                }
                _ => {}
            }
        }
        while self.shared.ack_ring.try_pop().is_some() {}
        self.l0.in_flight_queries = 0;

        for nid in 0..self.l0.l0_bump {
            if self.l0.l0_slots[nid as usize].is_live() {
                let (slot, bk) = self.l0.pop_l0_node(nid);
                if slot.tag().is_mgr() {
                    self.l0.era.push_rope(slot.aux);
                    self.l0.era.push_rope(slot.aux2);
                } else if slot.tag().is_wait() {
                    self.l0.era.push_rope(slot.aux2);
                    if let Some(w) = bk {
                        for &r in &w[..6] {
                            self.l0.era.push_rope(r);
                        }
                    }
                } else {
                    let (_, pa, a0, a1, tr, _) = self.l0.unpack_core(&slot, bk);
                    self.l0.era.push_rope(pa);
                    self.l0.era.push_rope(a0);
                    self.l0.era.push_rope(a1);
                    self.l0.era.push_rope(tr);
                }
            }
        }
        self.l0.active_ring.clear();
        for r in &mut self.l0.prio_rings {
            r.clear();
        }
        self.l0.ready_waits.clear();
        self.l0.root_mate = EP_UNLINKED;
        self.l0.drain_era(&self.shared);
        self.shared.store.bits.trans.clear();
        self.shared.store.bits.drop_cache.clear();

        let live_l0 = self.l0.live_l0;
        let live_l0_bk = self.l0.live_l0_bk;
        let live_ropes = self.shared.store.rope_live.load(Ordering::Relaxed);
        let live_bits = self.shared.store.bits.live.load(Ordering::Relaxed);
        let live_big_limbs = self.shared.store.bits.big_limbs.live.load(Ordering::Relaxed);
        let live_base_pts = self.shared.store.base_pts.live.load(Ordering::Relaxed);
        let live_zentries = self.shared.store.zentries.live.load(Ordering::Relaxed);

        let alloc_r = self.shared.store.rope_allocated.load(Ordering::Relaxed);
        let recl_r = self.shared.store.rope_reclaimed.load(Ordering::Relaxed);
        let alloc_b = self.shared.store.bits.allocated.load(Ordering::Relaxed);
        let recl_b = self.shared.store.bits.reclaimed.load(Ordering::Relaxed);

        SlabTeardownAudit {
            live_l0,
            live_l0_bk,
            live_ropes,
            live_bits,
            live_big_limbs,
            live_base_pts,
            live_zentries,
            peak_l0: self.l0.stats.max_live_l0,
            peak_l0_bk: self.l0.stats.max_live_l0_bk,
            peak_ropes: self.shared.store.rope_peak.load(Ordering::Relaxed),
            peak_bits: self.shared.store.bits.peak.load(Ordering::Relaxed),
            peak_big_limbs: self.shared.store.bits.big_limbs.peak.load(Ordering::Relaxed),
            peak_base_pts: self.shared.store.base_pts.peak.load(Ordering::Relaxed),
            peak_zentries: self.shared.store.zentries.peak.load(Ordering::Relaxed),
            allocated_ropes: alloc_r,
            reclaimed_ropes: recl_r,
            allocated_bits: alloc_b,
            reclaimed_bits: recl_b,
            zero_heap_alloc_during_run: self.l0.stats.zero_heap_alloc_during_run,
            leak_free: live_l0 == 0
                && live_l0_bk == 0
                && live_ropes == 0
                && live_bits == 0
                && live_big_limbs == 0
                && live_base_pts == 0
                && live_zentries == 0
                && alloc_r == recl_r
                && alloc_b == recl_b,
        }
    }

    pub fn readback(&mut self, fuel: usize) -> Result<(TermArena, TermId), String> {
        type Ctx = Vec<((i32, u32), Vec<u8>)>;

        struct BitCanon {
            reps: Vec<u32>,
            buckets: FxHashMap<(FlatLen, u64, u64), Vec<u32>>,
        }

        impl BitCanon {
            fn new() -> Self {
                let mut bc = Self {
                    reps: Vec::new(),
                    buckets: FxHashMap::default(),
                };
                bc.reps.push(BIT_EMPTY);
                bc.buckets
                    .entry((FlatLen::ZERO, 0, 0))
                    .or_default()
                    .push(0);
                bc
            }

            fn intern(&mut self, m: &mut IN4INHwMachine, b: u32) -> u32 {
                if b == BIT_EMPTY {
                    return 0;
                }
                let sig = (
                    m.shared.store.bits.length(b),
                    m.shared.store.bits.h1(b),
                    m.shared.store.bits.h2(b),
                );
                if let Some(cands) = self.buckets.get(&sig) {
                    for &cid in cands {
                        let rep = self.reps[cid as usize];
                        if m.l0.ctx(&m.shared).bits().bit_eq_sync(rep, b) {
                            m.l0.era.push_bit(b);
                            m.l0.drain_era(&m.shared);
                            return cid;
                        }
                    }
                }
                let id = self.reps.len() as u32;
                self.reps.push(b);
                self.buckets.entry(sig).or_default().push(id);
                id
            }

            fn release_all(self, m: &mut IN4INHwMachine) {
                for b in self.reps {
                    m.l0.era.push_bit(b);
                }
                m.l0.drain_era(&m.shared);
            }
        }

        let mut arena = TermArena::new();
        let mut canon = BitCanon::new();
        let mut rb_cache: FxHashMap<(u32, i32, u32), (i32, u32)> = FxHashMap::default();

        fn eval_pt_sync(m: &mut IN4INHwMachine, w: u32, s: i32, b_in: u32) -> (i32, u32) {
            let mut worker = L1Worker::new(&m.shared.store, m.l0.era_cap);
            let res = worker.eval_point_sync(w, s, b_in);
            m.l0.l1_stats.merge_from(&worker.stats);
            res
        }

        fn transport_ctx(
            m: &mut IN4INHwMachine,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u32, i32, u32), (i32, u32)>,
            ctx: &Ctx,
            w: u32,
        ) -> Ctx {
            if ctx.is_empty() || w == ROPE_ID {
                return ctx.clone();
            }
            let mut out: Ctx = Vec::with_capacity(ctx.len());
            for ((slot, bid), stk) in ctx {
                let ckey = (w, *slot, *bid);
                let hit = if let Some(&h) = rb_cache.get(&ckey) {
                    h
                } else {
                    let b_in = canon.reps[*bid as usize];
                    let (s2, b2) = eval_pt_sync(m, w, *slot, b_in);
                    let bid2 = canon.intern(m, b2);
                    let pair = (s2, bid2);
                    rb_cache.insert(ckey, pair);
                    pair
                };
                out.push((hit, stk.clone()));
            }
            out.sort_by(|a, b| a.0.cmp(&b.0));
            out
        }

        fn iv_key(
            m: &mut IN4INHwMachine,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u32, i32, u32), (i32, u32)>,
            traj: u32,
        ) -> (i32, u32) {
            let ckey = (traj, 0, 0);
            if let Some(&h) = rb_cache.get(&ckey) {
                return h;
            }
            let (s2, b2) = eval_pt_sync(m, traj, 0, BIT_EMPTY);
            let bid2 = canon.intern(m, b2);
            let pair = (s2, bid2);
            rb_cache.insert(ckey, pair);
            pair
        }

        fn step_out_rope(m: &IN4INHwMachine, ep: u32) -> u32 {
            if !ep_is_port(ep) {
                return ROPE_ID;
            }
            let nid = ep_node(ep);
            let s = ep_slot(ep);
            let slot = &m.l0.l0_slots[nid as usize];
            if !slot.tag().is_core() || slot.bk_handle == 0 {
                return ROPE_ID;
            }
            let r = m.l0.l0_bk[slot.bk_handle as usize].w[s as usize];
            m.shared.store.retain_rope(r)
        }

        fn go(
            m: &mut IN4INHwMachine,
            arena: &mut TermArena,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u32, i32, u32), (i32, u32)>,
            ep: u32,
            env: &[(u32, Ctx)],
            ctx: Ctx,
            rem: usize,
        ) -> Result<TermId, String> {
            if rem == 0 {
                return Err("Readback fuel exhausted".into());
            }
            let w_out = step_out_rope(m, ep);
            let mut ctx1 = transport_ctx(m, canon, rb_cache, &ctx, w_out);
            m.l0.era.push_rope(w_out);
            m.l0.drain_era(&m.shared);

            let mut nxt = m.l0.get_mate(ep);
            while ep_is_port(nxt) {
                let nid = ep_node(nxt);
                let s_in = ep_slot(nxt);
                let slot = m.l0.l0_slots[nid as usize];
                if slot.tag().is_mgr() {
                    let fwd = m.shared.store.retain_rope(slot.aux);
                    let bwd = m.shared.store.retain_rope(slot.aux2);
                    if s_in == 1 {
                        let wm = m
                            .l0
                            .ctx(&m.shared)
                            .mk_cat(PassIdx::Move(bwd), PassIdx::Move(fwd), 0);
                        ctx1 = transport_ctx(m, canon, rb_cache, &ctx1, wm);
                        m.l0.era.push_rope(wm);
                        nxt = m.l0.get_mate(ep_port(nid, 0));
                    } else {
                        let wm = {
                            let mut c = m.l0.ctx(&m.shared);
                            let rf = c.mk_rev(PassIdx::Move(fwd));
                            let rb = c.mk_rev(PassIdx::Move(bwd));
                            c.mk_cat(PassIdx::Move(rf), PassIdx::Move(rb), 0)
                        };
                        ctx1 = transport_ctx(m, canon, rb_cache, &ctx1, wm);
                        m.l0.era.push_rope(wm);
                        nxt = m.l0.get_mate(ep_port(nid, 1));
                    }
                    m.l0.drain_era(&m.shared);
                } else {
                    break;
                }
            }

            if !ep_is_port(nxt) {
                return Err(format!("Readback hit unexpected endpoint {}", nxt));
            }
            let nid = ep_node(nxt);
            let slot_num = ep_slot(nxt);

            let w_out_in = step_out_rope(m, nxt);
            let w_in = m.l0.ctx(&m.shared).mk_rev(PassIdx::Move(w_out_in));
            let ctx2 = transport_ctx(m, canon, rb_cache, &ctx1, w_in);
            m.l0.era.push_rope(w_in);
            m.l0.drain_era(&m.shared);

            let slot_cell = m.l0.l0_slots[nid as usize];
            let tag = slot_cell.tag();
            let traj = if tag.is_dup() {
                if slot_cell.bk_handle != 0 {
                    m.shared
                        .store
                        .retain_rope(m.l0.l0_bk[slot_cell.bk_handle as usize].w[3])
                } else {
                    m.shared.store.retain_rope(slot_cell.aux)
                }
            } else {
                ROPE_ID
            };

            let res = match (tag, slot_num) {
                (SlotTag::NfrcPos | SlotTag::NfrcNeg | SlotTag::Frc, s) => {
                    let out_s = if s == 0 { 1 } else { 0 };
                    go(m, arena, canon, rb_cache, ep_port(nid, out_s), env, ctx2, rem - 1)
                }
                (SlotTag::Lam, 0) => {
                    let inner_ctx: Ctx = ctx2
                        .iter()
                        .map(|((s, bid), stk)| ((*s + 1, *bid), stk.clone()))
                        .collect();
                    let mut new_env = Vec::with_capacity(env.len() + 1);
                    new_env.push((nid, ctx2));
                    new_env.extend_from_slice(env);
                    let body = go(
                        m,
                        arena,
                        canon,
                        rb_cache,
                        ep_port(nid, 2),
                        &new_env,
                        inner_ctx,
                        rem - 1,
                    )?;
                    Ok(arena.lam(body))
                }
                (SlotTag::Lam, 1) => {
                    let outer_at_var: Ctx = ctx2
                        .iter()
                        .filter(|((s, _), _)| *s >= 1)
                        .map(|((s, bid), stk)| ((*s - 1, *bid), stk.clone()))
                        .collect();
                    let idx = env
                        .iter()
                        .position(|(en, ec)| *en == nid && *ec == outer_at_var)
                        .ok_or_else(|| "Readback variable binder not found in env".to_string())?;
                    Ok(arena.var(idx as u32))
                }
                (SlotTag::App, 2) => {
                    let f = go(m, arena, canon, rb_cache, ep_port(nid, 0), env, ctx2.clone(), rem - 1)?;
                    let a = go(m, arena, canon, rb_cache, ep_port(nid, 1), env, ctx2, rem - 1)?;
                    Ok(arena.app(f, a))
                }
                (SlotTag::LApp, 0) => {
                    let f = go(m, arena, canon, rb_cache, ep_port(nid, 2), env, ctx2.clone(), rem - 1)?;
                    let a = go(m, arena, canon, rb_cache, ep_port(nid, 1), env, ctx2, rem - 1)?;
                    Ok(arena.app(f, a))
                }
                (SlotTag::DupNeg | SlotTag::DupPos, 1 | 2) => {
                    let k = iv_key(m, canon, rb_cache, traj);
                    let mut next_ctx = ctx2;
                    if let Some((_, stk)) = next_ctx.iter_mut().find(|(ek, _)| *ek == k) {
                        stk.push(slot_num);
                    } else {
                        next_ctx.push((k, vec![slot_num]));
                        next_ctx.sort_by(|a, b| a.0.cmp(&b.0));
                    }
                    go(m, arena, canon, rb_cache, ep_port(nid, 0), env, next_ctx, rem - 1)
                }
                (SlotTag::DupNeg | SlotTag::DupPos, 0) => {
                    let k = iv_key(m, canon, rb_cache, traj);
                    let mut next_ctx = ctx2;
                    let pos = next_ctx
                        .iter()
                        .position(|(ek, _)| *ek == k)
                        .ok_or_else(|| "Readback dup stack key missing".to_string())?;
                    let branch = next_ctx[pos].1.pop().unwrap();
                    if next_ctx[pos].1.is_empty() {
                        next_ctx.remove(pos);
                    }
                    go(m, arena, canon, rb_cache, ep_port(nid, branch), env, next_ctx, rem - 1)
                }
                _ => Err(format!("Readback stuck at {:?} slot {}", tag, slot_num)),
            };
            m.l0.era.push_rope(traj);
            m.l0.drain_era(&m.shared);
            res
        }

        let res = go(
            self,
            &mut arena,
            &mut canon,
            &mut rb_cache,
            EP_ROOT,
            &[],
            Vec::new(),
            fuel,
        );
        canon.release_all(self);
        res.map(|root_id| (arena, root_id))
    }
}
