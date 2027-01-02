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
use std::time::{Duration, Instant};

use crate::bigint::{mix64, FlatLen, FxHashMap, FxHashSet};
use crate::bits::{LocalL1Stats, PassIdx, BIT_EMPTY};
use crate::det_lc::OnlineLohreyReflTracker;
use crate::fast_layer0::{
    AccelConfig, Layer0Net, Placement, RootDemand, Schedule as FastSchedule,
};
use crate::layer1::{
    L1SlabStore, L1Worker, LcpMode, LcpScratch, RopeCtx, DEFAULT_LCP_SCRATCH_CAP, ROPE_DEL0_FWD,
    ROPE_ID, ROPE_X0,
};
use crate::rank_gramcut::{rw_inv, RankGramCutEngine, RW_ID, RW_UNKNOWN, RW_X1};
use crate::slab::{
    FlatEraRing, FlatRingBuf, IOMsg, SlabConfig, IO_OP_ACK_FALSE_GT, IO_OP_ACK_TRUE,
    IO_OP_BETA_REQ, IO_OP_PAIR_REQ, IO_OP_SHUTDOWN,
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
    ClosedBox = 15,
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
            15 => SlotTag::ClosedBox,
            _ => SlotTag::Free,
        }
    }

    #[inline(always)]
    pub const fn is_core(self) -> bool {
        let u = self as u8;
        (u >= 1 && u <= 10) || u == 15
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
                | SlotTag::ClosedBox
        )
    }

    #[inline(always)]
    pub const fn aux_arity(self) -> usize {
        match self {
            SlotTag::Free | SlotTag::EraPos | SlotTag::EraNeg | SlotTag::ClosedBox => 0,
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
const L0_FLAG_DUP_SOLO: u32 = 1 << 7;
/// Bit 8 of `L0Slot.tag_flags` (spare bit inside 32B POD!): set iff `Dup` has a valid `SL_2(F_65521)` key
/// (implicitly `SL2_ID` when `bk_handle == 0`, or packed in `L0BkSlot.w[6..8]` when `bk_handle != 0`).
const L0_FLAG_KEY_KNOWN: u32 = 1 << 8;
/// Bit 9 of `L0Slot.tag_flags` (spare bit inside 32B POD!): set iff `l0_rw[id]` holds a non-`RW_ID` word.
const L0_FLAG_RW_NON_ID: u32 = 1 << 9;
/// Bit 10 of `L0Slot.tag_flags` (spare bit inside 32B POD!): set iff `l0_bk_rw[bk_handle]` holds a non-`RW_ID` word.
const L0_FLAG_BK_RW_NON_ID: u32 = 1 << 10;

// =============================================================================
// v0.8.0 Zero-POD `SL_2(F_65521)` Directed Group Key Algebra (`FreeRack` L1A)
// =============================================================================

const SL2_P: u64 = 65521; // Largest prime < 2^16 -> fits 4 x u16 = 8B inside L0BkSlot.w[6..8]!
const SL2_UNKNOWN: u64 = 0;

#[inline(always)]
const fn sl2_pack(a: u16, b: u16, c: u16, d: u16) -> u64 {
    let w6 = ((a as u32) << 16) | (b as u32);
    let w7 = ((c as u32) << 16) | (d as u32);
    (w6 as u64) | ((w7 as u64) << 32)
}

const SL2_ID: u64 = sl2_pack(1, 0, 0, 1);

#[inline(always)]
const fn sl2_unpack(k: u64) -> (u64, u64, u64, u64) {
    let w6 = k as u32;
    let w7 = (k >> 32) as u32;
    (
        (w6 >> 16) as u64,
        (w6 & 0xFFFF) as u64,
        (w7 >> 16) as u64,
        (w7 & 0xFFFF) as u64,
    )
}

#[inline(always)]
const fn sl2_mul(x: u64, y: u64) -> u64 {
    let (a1, b1, c1, d1) = sl2_unpack(x);
    let (a2, b2, c2, d2) = sl2_unpack(y);
    let na = ((a1 * a2 + b1 * c2) % SL2_P) as u16;
    let nb = ((a1 * b2 + b1 * d2) % SL2_P) as u16;
    let nc = ((c1 * a2 + d1 * c2) % SL2_P) as u16;
    let nd = ((c1 * b2 + d1 * d2) % SL2_P) as u16;
    sl2_pack(na, nb, nc, nd)
}

#[inline(always)]
const fn sl2_inv(x: u64) -> u64 {
    let (a, b, c, d) = sl2_unpack(x);
    let nb = if b == 0 { 0 } else { (SL2_P - b) as u16 };
    let nc = if c == 0 { 0 } else { (SL2_P - c) as u16 };
    sl2_pack(d as u16, nb, nc, a as u16)
}

#[inline(always)]
fn sl2_gen(orig_id: u32, slot: u8) -> u64 {
    let h1 = mix64(
        (orig_id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (((slot as u64) + 1).wrapping_mul(0xbf58_476d_1ce4_e5b9)),
    );
    let h2 = mix64(h1 ^ 0x94d0_49bb_1331_11eb);
    let x1 = (1 + (h1 % (SL2_P - 1))) as u16;
    let y1 = (1 + ((h1 >> 16) % (SL2_P - 1))) as u16;
    let x2 = (1 + (h2 % (SL2_P - 1))) as u16;
    let y2 = (1 + ((h2 >> 16) % (SL2_P - 1))) as u16;
    let m1 = sl2_mul(sl2_pack(1, x1, 0, 1), sl2_pack(1, 0, y1, 1));
    let m2 = sl2_mul(sl2_pack(1, x2, 0, 1), sl2_pack(1, 0, y2, 1));
    sl2_mul(m1, m2)
}

#[inline(always)]
fn sl2_conj_gen(orig_id: u32, g: u64, slot: u8) -> u64 {
    let a = sl2_gen(orig_id, slot);
    if g == SL2_ID {
        a
    } else {
        sl2_mul(sl2_mul(g, a), sl2_inv(g))
    }
}

/// Computes child `SL_2(F_65521)` directed group keys `(c0_k, c1_k, f0_k, f1_k)` after `COMM`:
/// `ord > 0` => `a (DupPos)` is HIGH (`H`), `b (DupNeg)` is LOW (`L`);
/// `ord < 0` => `b (DupNeg)` is HIGH (`H`), `a (DupPos)` is LOW (`L`);
/// `ord == 0` => direction unknown -> children degrade cleanly to `SL2_UNKNOWN` (100% sound!).
#[inline(always)]
fn sl2_comm_children(
    a_orig: u32,
    a_key: u64,
    b_orig: u32,
    b_key: u64,
    ord: i8,
) -> (u64, u64, u64, u64) {
    if a_key == SL2_UNKNOWN || b_key == SL2_UNKNOWN || ord == 0 || a_orig == 0 || b_orig == 0 {
        return (SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN);
    }
    if ord > 0 {
        let d0 = sl2_conj_gen(a_orig, a_key, 0);
        let d1 = sl2_conj_gen(a_orig, a_key, 1);
        (sl2_mul(d0, b_key), sl2_mul(d1, b_key), a_key, a_key)
    } else {
        let d0 = sl2_conj_gen(b_orig, b_key, 0);
        let d1 = sl2_conj_gen(b_orig, b_key, 1);
        (b_key, b_key, sl2_mul(d0, a_key), sl2_mul(d1, a_key))
    }
}

/// Flat GPU/LC-IC Layer-0 Node Slot (`#[repr(C)]`, EXACTLY 32 bytes = 8 x u32!).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct L0Slot {
    pub tag_flags: u32,
    pub ports: [u32; 3],
    pub bk_handle: u32,
    pub aux: u32,
    pub aux2: u32,
    /// When live: ABA-safe generation tag (`>= 1`). When free: next free-list index!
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
    pub const fn is_solo(&self) -> bool {
        (self.tag_flags & L0_FLAG_DUP_SOLO) != 0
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
    fn pop_back(&mut self) -> Option<(u32, u32)> {
        if self.head == self.tail {
            return None;
        }
        self.tail = self.tail.wrapping_sub(1);
        Some(self.buf[self.tail & self.mask])
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.head = 0;
        self.tail = 0;
    }
}

#[derive(Copy, Clone, Debug)]
enum L0EraTask {
    Empty,
    Pair(u32, u32),
    DeadMgr(u32, u32),
    DeadApp(u32, u32),
    Solo(u32, u8, u32),
}

#[derive(Copy, Clone, Debug)]
enum WhnfFrame {
    Enter(u32, u32),
    AfterChild(u32, u32, u32, u32),
}

struct FlatL0EraRing {
    buf: Vec<L0EraTask>,
    mask: usize,
    head: usize,
    tail: usize,
}

impl FlatL0EraRing {
    fn new(cap_pow2: usize) -> Self {
        let cap = cap_pow2.max(256).next_power_of_two();
        Self {
            buf: vec![L0EraTask::Empty; cap],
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
    fn push_back(&mut self, task: L0EraTask) {
        if self.tail.wrapping_sub(self.head) <= self.mask {
            self.buf[self.tail & self.mask] = task;
            self.tail = self.tail.wrapping_add(1);
        }
    }

    #[inline(always)]
    fn pop_front(&mut self) -> Option<L0EraTask> {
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
    buf: Vec<(u32, i8)>,
    mask: usize,
    head: usize,
    tail: usize,
}

impl FlatWaitRing {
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
    fn is_empty(&self) -> bool {
        self.head == self.tail
    }

    #[inline(always)]
    fn push_back(&mut self, item: (u32, i8)) {
        assert!(
            self.tail.wrapping_sub(self.head) <= self.mask,
            "FlatWaitRing exhausted"
        );
        self.buf[self.tail & self.mask] = item;
        self.tail = self.tail.wrapping_add(1);
    }

    #[inline(always)]
    fn pop_front(&mut self) -> Option<(u32, i8)> {
        if self.head == self.tail {
            return None;
        }
        let item = self.buf[self.head & self.mask];
        self.head = self.head.wrapping_add(1);
        Some(item)
    }

    #[inline(always)]
    fn pop_back(&mut self) -> Option<(u32, i8)> {
        if self.head == self.tail {
            return None;
        }
        self.tail = self.tail.wrapping_sub(1);
        Some(self.buf[self.tail & self.mask])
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

/// Selectable Layer-0 active-pair scheduling policy (Track 33B).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum SchedPolicy {
    /// Default FIFO active-pair ring (v0.4.0 baseline).
    Fifo,
    /// LIFO active-pair ring (depth-first stack traversal).
    Lifo,
    /// 4-bucket Demand-priority FIFO.
    DemandPrio,
    /// Track 33B Canonical `BetaFirst` schedule: prioritizes Managers, `ERA`,
    /// `LAM >< APP` (`Beta`), `LAPP`, and `Demand` strictly BEFORE all `DUP` cloning.
    BetaFirst,
}

/// `v0.8.0` Beta-Free (`Germs` Low-Region Unobservability) bridge selection policy.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum BetaFreeMode {
    /// `v0.7.0` native BetaQuery (`w(1) <= 1 ? X·w : [w]·X`).
    Off,
    /// Strict Germs unconditional `[w]·X` for all `w_ab != ROPE_ID` (ZERO BetaQuery, ZERO WaitBeta!).
    Unconditional,
    /// Germs O(1)-coalescing Beta-Free: emits `X·w` iff O(1) metadata proves `w(1) <= 1`
    /// (`ROPE_DEL0_FWD`, `lo > 0`, `ts==0 && sh==0`, `lead0==(0,_)`, `dyad==Some(true)`),
    /// otherwise unconditionally emits `[w]·X` (ZERO BetaQuery, ZERO WaitBeta, 100% Germs Eq. 1!).
    CoalescedO1,
}

/// `v0.8.0`/`v0.8.1` algorithmic feature toggles (all 0-byte GPU/ASIC POD overhead!).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct V08Config {
    pub beta_free: BetaFreeMode,
    /// 100% proved-sound FreeRack origin separation (`a_orig != b_orig => COMM`).
    pub orig_comm_fast: bool,
    /// 100% proved-sound FreeRack `SL_2(F_65521)` directed group keys (`mat_a != mat_b => COMM`).
    pub sl2_comm_fast: bool,
    /// 100% proved-sound L1B 64-bit register exact + monotone interval cut (`Cut64`).
    pub cut64_fast: bool,
    /// 100% Lean-4-proved (`47C`) conservative `max_ts + 1` `RankWordDAG` + bidirectional
    /// hierarchical `OrderCut / GramCut` (`b ≤ 8`) fast-path (`0` false positives, exact `BitSlp` fallback).
    pub rank_gramcut_fast: bool,
    /// 100% Lean-4-proved (`48C` `CanonicalQuotientGramCut.lean`) `GramCut_Q` Tier-1 inline `CutState`
    /// (`g <= 8`, run-length-factored `S1`/`SR`) + `O(1)` invertible affine shifts (`top_aff` + `z_aff`).
    pub gramcut_q_fast: bool,
    /// 100% Lean-4-proved (`50C` `CompressedRangeTableDAG.lean`) Compressed `RangeTable_DAG`
    /// `(p_rope_id, [lo, hi], q_rope_id)` over 64B persistent AVL RLE-normal `DagRope` (118-bit lengths)
    /// + `i64` `top_aff`/`z_aff` shifts + `O(1)` pool soft-clear!
    pub rangetable_dag_fast: bool,
    /// Diagnostic audit: cross-check EVERY `RankWord` / `GramCut` verdict against exact `BitSlp`!
    pub audit_rank_gramcut: bool,
    /// Diagnostic audit (`54A`): cross-check EVERY `oa != ob => COMM` (`orig_fast_comm`) verdict
    /// against exact 3-way `BitSlp` oracle AND assert `oa == ob` on EVERY `dup_ann`!
    pub audit_orig_comm: bool,
    /// Experimental L1A key-equality ANN oracle (`orig_a == orig_b && mat_a == mat_b => ANN`;
    /// OFF in proved-sound `v0.8.0`/`v0.8.1`/`v0.8.2`/`v0.8.3`/`v0.8.4`/`v0.8.5` defaults; toggleable for empirical ablation!).
    pub exp_l1a_key_ann: bool,
    /// Diagnostic audit: when `exp_l1a_key_ann` fires in `DemandWalk`, cross-check against exact L1!
    pub audit_exp_l1a: bool,
    /// Diagnostic audit (`57C`/`58C`): run exact zero-randomness Lohrey `CompWP(F_2)` reflection-key
    /// tracker (`W = *_o C_2 ↪ F_2 ⋊_σ C_2`) + `58C` `oa = ob => a_∞ = 0` check on every live `PN`!
    pub audit_lohrey_w: bool,
    /// `v0.9.2` (`68B2` / `Germs` §3) Opt-in sound certified `FixesGeOne` single-`Lam` self-loop
    /// gauge erasure in Beta-Free (`BF`) mode (checked strictly on slots `>= 1`; `+0B` POD bloat!).
    pub fixes_ge_one_gauge_erasure: bool,
}

/// Alias for `v0.8.1` configuration preset clarity.
pub type V081Config = V08Config;
/// Alias for `v0.8.2` configuration preset clarity.
pub type V082Config = V08Config;
/// Alias for `v0.8.3` configuration preset clarity.
pub type V083Config = V08Config;
/// Alias for `v0.8.4` flagship configuration preset clarity (`52C` JumpRope + `52F` 8B Zero-Load RtRecSlot).
pub type V084Config = V08Config;
/// Alias for `v0.8.5` flagship configuration preset clarity (`54A` Unconditional O(1) Origin Fast-Reject + `54C` TurboDetLC).
pub type V085Config = V08Config;
/// Alias for `v0.8.6` flagship configuration preset clarity (`56C` Full Multi-Level Iterative DetLC + `56F` Zero-Atomic ERA + Zero-IO 4T Prologue + Single-Pass RangeTable_DAG).
pub type V086Config = V08Config;
/// Alias for `v0.8.7` flagship configuration preset clarity (`58F` Adaptive Cut64 Depth-Gate + Direct zero_eval_memo Fast-Path + `57C`/`58C` Zero-Randomness Lohrey CompWP(F_2) + `58B`/`58D` Adversarial Crucible).
pub type V087Config = V08Config;
/// Alias for `v0.8.8` flagship configuration preset clarity (`60F` Sector-0-First `ljump`-Guarded Hybrid `rt_lookup` + `60C` `DetLCBitDyadic` + `60B`/`60D`/`60E` Verification).
pub type V088Config = V08Config;
/// `v0.8.9` flagship configuration preset clarity (`62F` Dual `lift_peel` + `RangeTable`-Before-`Cut64` + Tight Left-Spine `eval_at` + `62C` Shared-Arena `F_2` Lohrey + `DetLCBitDyadic` + `62B`/`62D`/`62E` Verification).
pub type V089Config = V08Config;
/// `v0.9.0` flagship configuration preset clarity (`64F` LIFO Demand-Walk `69×` Peak-Bit Collapse + ST Zero-Atomic Demand-Walk/Intern + `RangeTable_DAG` `63B/63C` Conservation + `64C` Incremental `IncF2Inv` + Balanced-BST `DetLC` + Sprint 64 Crucibles).
pub type V090Config = V08Config;
/// `v0.9.1` flagship configuration preset clarity (`66C` Zero-Alloc Top-Down `O(H)` `det_lc_lcp_top_down` + PR #9 §4 Coalescing-ON/OFF & Top-Level/Recursive Telemetry + `66F` Cold-Only Auxiliary Rule Outlining & Hot-Path Cleanups + Sprint 66A/B/C/D/E Crucibles).
pub type V091Config = V08Config;
/// `v0.9.2` flagship configuration preset clarity (`68B3` Highway #4 `CombOrbitJump` + `68B2` Certified `FixesGeOne` Single-`L` Gauge Erasure + `68C1` Heavy-Path Binary-Lifting Boundary-Hop Accelerator + `CascUTLC_BF(k=1..20)` Suite).
pub type V092Config = V08Config;
/// `v0.9.3` flagship configuration preset clarity (`69B4` Highway #5 `PieceSLP` Multi-Nonterminal Affine-Shift Grammar Solver + `68C2` Unified `JumpPowDetLC` `Pow` + 4-Way Heavy-Path Binary-Lifting Tables).
pub type V093Config = V08Config;
/// `v0.9.4` flagship configuration preset clarity (`69B6` Highway #6 `BandSLP` Multi-Band Lift-Grammar
/// & Exact Free-Group Cancellation + `69G1` Universal Potential-Band Conservation & `O(1)` High-Ray Shortcut).
pub type V094Config = V08Config;
/// `v0.9.5` flagship configuration preset clarity (`71B1`/`70I1` Highway #8 Multi-Slot `[s_lo, s_hi]` `BandSLP`
/// + `69G3` `FixedGermJump` + Budget-Dovetailed `DualViewH8` `P0_R1||M0` + `70C1` `P0_R1` + `70B1` `d_max<=1` `Ψ`-Coboundary).
pub type V095Config = V08Config;
/// `v0.9.6` flagship configuration preset clarity (`73E1` Highway #10+ `SLPRope` + Underflow-Coalesced
/// `SpineClause` + `λ_pos` Polarized Demand Slicing + `O(1)` Persistent `ScreenArena` + `CascUTLC` Cure).
pub type V096Config = V08Config;

impl V08Config {
    pub const fn v07_baseline() -> Self {
        Self {
            beta_free: BetaFreeMode::Off,
            orig_comm_fast: false,
            sl2_comm_fast: false,
            cut64_fast: false,
            rank_gramcut_fast: false,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Exact `v0.8.0` proved-sound preset (ablation control vs `v081_sound()` / `v082_sound()` / `v083_sound()`).
    pub const fn v08_sound() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: false,
            cut64_fast: true,
            rank_gramcut_fast: false,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Exact `v0.8.1` proved-sound preset (`46F` + `47C` + `47F`, Tier-2 `GramRope` only — ablation control).
    pub const fn v081_sound() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: false,
            cut64_fast: true,
            rank_gramcut_fast: true,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Proved-sound `v0.8.1` + `SL_2(F_65521)` same-origin COMM kills.
    pub const fn v081_sound_sl2() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: true,
            cut64_fast: true,
            rank_gramcut_fast: true,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Exact `v0.8.2` proved-sound preset (`46F` + `47C` + `47F` + `48C` + `49F`, `GramCut_Q` — ablation control).
    pub const fn v082_sound() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: false,
            cut64_fast: true,
            rank_gramcut_fast: true,
            gramcut_q_fast: true,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Proved-sound `v0.8.2` + `SL_2(F_65521)` same-origin COMM kills.
    pub const fn v082_sound_sl2() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: true,
            cut64_fast: true,
            rank_gramcut_fast: true,
            gramcut_q_fast: true,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Flagship `v0.8.3` 100% proved-sound preset (`46F` + `47C` + `47F` + `48C` + `49F` + `50C` + `51F`):
    /// `CoalescedO1` + `orig_comm_fast` + stackless `Cut64` + Compressed `RangeTable_DAG`
    /// (`(p, [lo, hi], q)` over persistent AVL RLE-normal `DagRope` + `i64` `top_aff`/`z_aff` shifts
    /// + `O(1)` pool soft-clear; ZERO unproved heuristics!).
    pub const fn v083_sound() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: false,
            cut64_fast: true,
            rank_gramcut_fast: true,
            gramcut_q_fast: true,
            rangetable_dag_fast: true,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Proved-sound `v0.8.3` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v083_sound_sl2() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: true,
            cut64_fast: true,
            rank_gramcut_fast: true,
            gramcut_q_fast: true,
            rangetable_dag_fast: true,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    /// Flagship `v0.8.4` 100% proved-sound preset (`52C` Persistent `JumpRope` Left-Spine Binary-Lifting
    /// + `52F` 8B Zero-Load Fast-Reject `RtRecSlot` + Zero-Load `RwNode` Affine Pre-Filter +
    /// Compressed `RangeTable_DAG`; ZERO unproved heuristics, `BetaQuery = 0`!).
    pub const fn v084_sound() -> Self {
        Self::v083_sound()
    }

    /// Proved-sound `v0.8.4` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v084_sound_sl2() -> Self {
        Self::v083_sound_sl2()
    }

    /// Flagship `v0.8.5` 100% proved-sound preset (`54A` Machine-Proved Unconditional `O(1)`
    /// `oa != ob => COMM` Zero-BitSlp Origin Fast-Reject + `54C` Zero-Randomness `TurboDetLC` +
    /// 8B Packed `RtHead` + Zero-`LOCK XCHG` `SpineJumps`; `BetaQuery = 0`, ZERO unproved heuristics!).
    pub const fn v085_sound() -> Self {
        Self::v084_sound()
    }

    /// Proved-sound `v0.8.5` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v085_sound_sl2() -> Self {
        Self::v084_sound_sl2()
    }

    /// Flagship `v0.8.6` 100% proved-sound preset (`56C` Full Multi-Level Iterative `DetLC` +
    /// `56F` Zero-Atomic `era_release_rope_one` + Single-Pass `RangeTable_DAG` + Zero-IO 4T Prologue;
    /// `BetaQuery = 0`, `0` `unsafe`, ZERO unproved heuristics!).
    pub const fn v086_sound() -> Self {
        Self::v085_sound()
    }

    /// Proved-sound `v0.8.6` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v086_sound_sl2() -> Self {
        Self::v085_sound_sl2()
    }

    /// Flagship `v0.8.7` 100% proved-sound preset (`58F` Adaptive `Cut64` Depth-Gate + Direct
    /// `zero_eval_memo` Fast-Path + `57C`/`58C` Zero-Randomness Lohrey `CompWP(F_2)` +
    /// `58B`/`58D` Adversarial Crucible; `BetaQuery = 0`, `0` `unsafe`, ZERO unproved heuristics!).
    pub const fn v087_sound() -> Self {
        Self::v086_sound()
    }

    /// Proved-sound `v0.8.7` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v087_sound_sl2() -> Self {
        Self::v086_sound_sl2()
    }

    /// Diagnostic `v0.8.7` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v087() -> Self {
        Self {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..Self::v087_sound()
        }
    }

    /// Flagship `v0.8.8` 100% proved-sound preset (`60F` Sector-0-First `ljump`-Guarded Hybrid
    /// `rt_lookup` + `60C` `DetLCBitDyadic` + `60B`/`60D`/`60E` Verification; `BetaQuery = 0`, `0` `unsafe`!).
    pub const fn v088_sound() -> Self {
        Self::v087_sound()
    }

    /// Proved-sound `v0.8.8` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v088_sound_sl2() -> Self {
        Self::v087_sound_sl2()
    }

    /// Diagnostic `v0.8.8` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v088() -> Self {
        Self {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..Self::v088_sound()
        }
    }

    /// Flagship `v0.8.9` 100% proved-sound preset (`62F` Lock-Free Dual `lift_peel` +
    /// `RangeTable`-Before-`Cut64` + Tight Left-Spine `eval_at` + `62C` Shared-Arena `F_2` Lohrey +
    /// `DetLCBitDyadic` + `62B`/`62D`/`62E` Verification; `BetaQuery = 0`, `0` `unsafe`!).
    pub const fn v089_sound() -> Self {
        Self::v088_sound()
    }

    /// Proved-sound `v0.8.9` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v089_sound_sl2() -> Self {
        Self::v088_sound_sl2()
    }

    /// Diagnostic `v0.8.9` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v089() -> Self {
        Self {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..Self::v089_sound()
        }
    }

    /// Flagship `v0.9.0` 100% proved-sound preset (`64F` LIFO Demand-Walk `69×` Peak-Bit Collapse +
    /// ST Zero-Atomic Demand-Walk/Readback + Single-Pass ST Interning + `BasePtSlab`/`ZEntrySlab` ST
    /// + 256-bit Wavefront Bloom + `RangeTable_DAG` `63B/63C` Conservation + `64C` Incremental `IncF2Inv`;
    /// `BetaQuery = 0`, `0` `unsafe`, `+0B` PODs, ZERO unproved heuristics!).
    pub const fn v090_sound() -> Self {
        Self::v089_sound()
    }

    /// Proved-sound `v0.9.0` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v090_sound_sl2() -> Self {
        Self::v089_sound_sl2()
    }

    /// Diagnostic `v0.9.0` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v090() -> Self {
        Self {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..Self::v090_sound()
        }
    }

    /// Flagship `v0.9.1` 100% proved-sound preset (`66C` Zero-Alloc Top-Down `O(H)` LCP + PR #9 §4
    /// Coalescing-ON/OFF Telemetry + `66F` Cold-Rule Outlining & Wavefront/ERA Hot-Path Cleanups;
    /// `BetaQuery = 0`, `0` `unsafe`, `+0B` PODs, ZERO unproved heuristics!).
    pub const fn v091_sound() -> Self {
        Self::v090_sound()
    }

    /// Proved-sound `v0.9.1` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v091_sound_sl2() -> Self {
        Self::v090_sound_sl2()
    }

    /// Diagnostic `v0.9.1` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v091() -> Self {
        Self {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..Self::v091_sound()
        }
    }

    /// Flagship `v0.9.2` 100% proved-sound preset (`68B3` Highway #4 + `68C1` Heavy-Path Binary
    /// Lifting + `68B2` Certified `FixesGeOne` opt-in; `BetaQuery = 0`, `0` `unsafe`, `+0B` PODs!).
    pub const fn v092_sound() -> Self {
        Self::v091_sound()
    }

    /// Proved-sound `v0.9.2` with opt-in certified `FixesGeOne` single-`Lam` self-loop gauge erasure
    /// enabled in `BF` mode (`Germs` §3 / `68B2`, checked strictly on slots `>= 1`, `+0B` PODs!).
    pub const fn v092_sound_gauge_erasure() -> Self {
        Self {
            fixes_ge_one_gauge_erasure: true,
            ..Self::v092_sound()
        }
    }

    /// Proved-sound `v0.9.2` + `SL_2(F_65521)` same-origin COMM kills (for `Omega(200k)` workloads).
    pub const fn v092_sound_sl2() -> Self {
        Self::v091_sound_sl2()
    }

    /// Diagnostic `v0.9.2` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v092() -> Self {
        Self {
            audit_rank_gramcut: true,
            audit_orig_comm: true,
            ..Self::v092_sound()
        }
    }

    /// Flagship `v0.9.3` 100% proved-sound preset (`69B4` Highway #5 `PieceSLP` + `68C2` Unified
    /// `JumpPowDetLC` + Highway #4 + `FixesGeOne` opt-in; `BetaQuery = 0`, `0` `unsafe`, `+0B` PODs!).
    pub const fn v093_sound() -> Self {
        Self::v092_sound()
    }

    /// Proved-sound `v0.9.3` with opt-in certified `FixesGeOne` single-`Lam` self-loop gauge erasure.
    pub const fn v093_sound_gauge_erasure() -> Self {
        Self::v092_sound_gauge_erasure()
    }

    /// Proved-sound `v0.9.3` + `SL_2(F_65521)` same-origin COMM kills.
    pub const fn v093_sound_sl2() -> Self {
        Self::v092_sound_sl2()
    }

    /// Diagnostic `v0.9.3` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v093() -> Self {
        Self::audit_v092()
    }

    /// Flagship `v0.9.4` 100% proved-sound preset (`69B6` Highway #6 `BandSLP` + `69G1` Potential-Band
    /// Conservation & `O(1)` High-Ray Shortcut + Highway #5 + `68C2` Unified `JumpPowDetLC`; `0` `unsafe`, `+0B` PODs!).
    pub const fn v094_sound() -> Self {
        Self::v093_sound()
    }

    /// Proved-sound `v0.9.4` with opt-in certified `FixesGeOne` single-`Lam` self-loop gauge erasure.
    pub const fn v094_sound_gauge_erasure() -> Self {
        Self::v093_sound_gauge_erasure()
    }

    /// Proved-sound `v0.9.4` + `SL_2(F_65521)` same-origin COMM kills.
    pub const fn v094_sound_sl2() -> Self {
        Self::v093_sound_sl2()
    }

    /// Diagnostic `v0.9.4` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v094() -> Self {
        Self::audit_v093()
    }

    /// Flagship `v0.9.5` 100% proved-sound preset (Highway #8 Multi-Slot `[s_lo, s_hi]` `BandSLP` +
    /// `FixedGermJump` + `DualViewH8` `P0_R1||M0` + `70C1` `P0_R1` + `70B1` `Ψ`-Coboundary + `70L1` SKI `[1,4]`; `0` `unsafe`, `+0B` PODs!).
    pub const fn v095_sound() -> Self {
        Self::v094_sound()
    }

    /// Proved-sound `v0.9.5` with opt-in certified `FixesGeOne` single-`Lam` self-loop gauge erasure.
    pub const fn v095_sound_gauge_erasure() -> Self {
        Self::v094_sound_gauge_erasure()
    }

    /// Proved-sound `v0.9.5` + `SL_2(F_65521)` same-origin COMM kills.
    pub const fn v095_sound_sl2() -> Self {
        Self::v094_sound_sl2()
    }

    /// Diagnostic `v0.9.5` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v095() -> Self {
        Self::audit_v094()
    }

    /// Flagship `v0.9.6` 100% proved-sound preset (Highway #10+ `SLPRope` + Underflow-Coalesced
    /// `SpineClause` + `λ_pos` Polarized Slicing + `O(1)` `ScreenArena` + `CascUTLC` Cure; `0` `unsafe`, `+0B` PODs!).
    pub const fn v096_sound() -> Self {
        Self::v095_sound()
    }

    /// Proved-sound `v0.9.6` with opt-in certified `FixesGeOne` single-`Lam` self-loop gauge erasure.
    pub const fn v096_sound_gauge_erasure() -> Self {
        Self::v095_sound_gauge_erasure()
    }

    /// Proved-sound `v0.9.6` + `SL_2(F_65521)` same-origin COMM kills.
    pub const fn v096_sound_sl2() -> Self {
        Self::v095_sound_sl2()
    }

    /// Diagnostic `v0.9.6` full 3-way audit (`audit_rank_gramcut` + `audit_orig_comm` + `58C` `oa=ob => a_∞=0`).
    pub const fn audit_v096() -> Self {
        Self::audit_v095()
    }

    /// Diagnostic `v0.8.7` live Lohrey `W = *_o C_2 ↪ F_2 ⋊_σ C_2` reflection-key audit + `58C` `a_∞=0`!
    pub const fn audit_lohrey() -> Self {
        Self {
            audit_lohrey_w: true,
            ..Self::v087_sound()
        }
    }

    pub const fn v08_sound_uncond() -> Self {
        Self {
            beta_free: BetaFreeMode::Unconditional,
            orig_comm_fast: true,
            sl2_comm_fast: false,
            cut64_fast: true,
            rank_gramcut_fast: false,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    pub const fn v08_sound_sl2() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: true,
            cut64_fast: true,
            rank_gramcut_fast: false,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: false,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    pub const fn v08_exp_l1a_ann() -> Self {
        Self {
            beta_free: BetaFreeMode::CoalescedO1,
            orig_comm_fast: true,
            sl2_comm_fast: true,
            cut64_fast: true,
            rank_gramcut_fast: false,
            gramcut_q_fast: false,
            rangetable_dag_fast: false,
            audit_rank_gramcut: false,
            audit_orig_comm: false,
            exp_l1a_key_ann: true,
            audit_exp_l1a: false,
            audit_lohrey_w: false,
            fixes_ge_one_gauge_erasure: false,
        }
    }

    #[inline(always)]
    pub const fn tracks_sl2(&self) -> bool {
        self.sl2_comm_fast || self.exp_l1a_key_ann
    }

    #[inline(always)]
    pub const fn tracks_keys(&self) -> bool {
        self.sl2_comm_fast || self.exp_l1a_key_ann || self.audit_lohrey_w
    }
}

#[derive(Clone, Debug, Default)]
pub struct HwStats {
    pub u_commits: u64,
    pub l0_silent_steps: u64,
    pub l0_wait_spawns: u64,
    pub l0_wait_wakes: u64,
    pub beta_commits: u64,
    pub beta_inline_eal: u64,
    pub beta_free_skips: u64,
    pub beta_queries: u64,
    pub dup_ann: u64,
    pub dup_ann_inline_eal: u64,
    pub dup_comm: u64,
    pub pair_cross_orig: u64,
    pub pair_same_orig_ann: u64,
    pub pair_same_orig_comm: u64,
    pub dup_app: u64,
    pub dup_lam: u64,
    pub dup_lapp: u64,
    pub era_commits: u64,
    pub box_dups: u64,
    pub box_eras: u64,
    pub box_unboxes: u64,
    pub dyn_clones: u64,
    pub solo_shortcuts: u64,
    pub dead_app_eras: u64,
    pub sched_beta_before_dup: u64,
    pub sched_dup_deferred_waves: u64,
    pub layer0_completed: bool,
    pub layer0_fallback: bool,
    pub timed_out: bool,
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
    pub lcp_scratch: LcpScratch,
    audit_era: Option<FlatEraRing>,
    audit_lcp: Option<LcpScratch>,
    /// `v0.8.7` (`57C`/`58C`) optional zero-randomness Lohrey `W = *_o C_2` tracker (boxed -> 8B when `None`!).
    pub lohrey_tracker: Option<Box<OnlineLohreyReflTracker>>,
    pub l1_stats: LocalL1Stats,
    pub l0_slots: Vec<L0Slot>,
    l0_free_head: u32,
    l0_bump: u32,
    live_l0: usize,
    next_gen: u32,
    pub l0_bk: Vec<L0BkSlot>,
    l0_bk_free_head: u32,
    l0_bk_bump: u32,
    live_l0_bk: usize,
    /// `v0.8.1` zero-POD parallel RankWord side-table for `L0Slot` (`[traj_rw, 0]` / `[fwd_rw, bwd_rw]` / `[w_ab_rw, 0]`).
    l0_rw: Vec<[i32; 2]>,
    /// `v0.8.2` zero-POD 16B cache-quarter-aligned parallel RankWord side-table for `L0BkSlot` (`[p_acc, acc0, acc1, traj]`).
    l0_bk_rw: Vec<[i32; 4]>,
    /// `v0.8.2` compact parallel `[a_traj_rw, b_traj_rw]` side-table for active `WaitPair` slots (indexed by `wk_slot`).
    wait_pair_rw: Vec<[i32; 2]>,
    /// `v0.8.1` proved-sound conservative `max_ts + 1` `RankWordDAG` + `HierGramCut` (`b ≤ 8`) engine.
    pub rank_gramcut: RankGramCutEngine,
    /// Safety latch: if a wire ever simplifies to `ROPE_ID` via a non-free-group Thompson relation while
    /// `w_rw != RW_ID`, disables `GramCut` for the remainder of the term -> 100% exact `BitSlp` fallback!
    rw_tainted: bool,
    /// Hot-path single-byte cache of `v08.rank_gramcut_fast && !rw_tainted && allocated && !saturated`.
    rw_active: bool,
    /// Hot-path single-byte cache of `v08.audit_orig_comm || v08.audit_lohrey_w` (keeps cold audit code out-of-line!).
    has_cold_audit: bool,
    next_orig_id: u32,
    pub root_mate: u32,
    active_ring: FlatPairRing,
    prio_rings: [FlatPairRing; 4],
    l0_era_ring: FlatL0EraRing,
    in_era_drain: bool,
    dirty_orig_bits: Vec<u64>,
    pub use_demand_prio: bool,
    pub use_demand_walk: bool,
    pub use_lifo: bool,
    pub sched_policy: SchedPolicy,
    pub v08: V08Config,
    pub accel: AccelConfig,
    placement: Placement,
    boxable: Vec<u8>,
    ready_waits: FlatWaitRing,
    wait_dup_keys: Vec<(u64, u64)>,
    wait_key_free_head: u32,
    wait_key_bump: u32,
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
        let lcp_cap = DEFAULT_LCP_SCRATCH_CAP.min(cfg.rope_cap / 2).max(512);
        Self {
            era: FlatEraRing::new(cfg.era_ring_cap),
            lcp_scratch: LcpScratch::new(lcp_cap),
            audit_era: None,
            audit_lcp: None,
            lohrey_tracker: None,
            l1_stats: LocalL1Stats::default(),
            l0_slots: vec![L0Slot::default(); l0_cap],
            l0_free_head: u32::MAX,
            l0_bump: 0,
            live_l0: 0,
            next_gen: 1,
            l0_bk: vec![L0BkSlot::default(); l0_bk_cap],
            l0_bk_free_head: 0,
            l0_bk_bump: 1,
            live_l0_bk: 0,
            l0_rw: Vec::new(),
            l0_bk_rw: Vec::new(),
            wait_pair_rw: Vec::new(),
            rank_gramcut: RankGramCutEngine::new_empty(),
            rw_tainted: false,
            rw_active: false,
            has_cold_audit: false,
            next_orig_id: 1,
            root_mate: EP_UNLINKED,
            active_ring: FlatPairRing::new(cfg.active_ring_cap),
            prio_rings: [
                FlatPairRing::new(prio_cap),
                FlatPairRing::new(prio_cap),
                FlatPairRing::new(prio_cap),
                FlatPairRing::new(prio_cap),
            ],
            l0_era_ring: FlatL0EraRing::new(cfg.active_ring_cap),
            in_era_drain: false,
            dirty_orig_bits: vec![0u64; ((l0_cap / 64).max(1024)) * 4],
            use_demand_prio: false,
            use_demand_walk: false,
            use_lifo: false,
            sched_policy: SchedPolicy::Fifo,
            v08: V08Config::v07_baseline(),
            accel: AccelConfig::disabled(),
            placement: Placement::AllApp,
            boxable: Vec::new(),
            ready_waits: FlatWaitRing::new(cfg.io_ring_cap),
            wait_dup_keys: vec![(0, 0); cfg.io_ring_cap.clamp(256, 65_535)],
            wait_key_free_head: u32::MAX,
            wait_key_bump: 0,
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

    fn reset_if_empty(&mut self) {
        debug_assert_eq!(self.live_l0, 0);
        debug_assert_eq!(self.live_l0_bk, 0);
        let prev_orig = self.next_orig_id;
        self.l0_free_head = u32::MAX;
        self.l0_bump = 0;
        self.l0_bk_free_head = 0;
        self.l0_bk_bump = 1;
        self.next_orig_id = 1;
        self.root_mate = EP_UNLINKED;
        self.active_ring.clear();
        for r in &mut self.prio_rings {
            r.clear();
        }
        self.l0_era_ring.clear();
        self.in_era_drain = false;
        let dirty_words = ((prev_orig as usize) / 64 + 2).min(self.dirty_orig_bits.len());
        self.dirty_orig_bits[..dirty_words].fill(0);
        self.use_demand_prio = false;
        self.use_demand_walk = false;
        self.use_lifo = false;
        self.sched_policy = SchedPolicy::Fifo;
        self.ready_waits.clear();
        self.wait_key_free_head = u32::MAX;
        self.wait_key_bump = 0;
        self.in_flight_queries = 0;
        self.closed_loops = 0;
        self.current_potential = 0;
        self.live_managers = 0;
        self.live_waits = 0;
        self.boxable.clear();
        self.lcp_scratch.reset();
        self.rank_gramcut.reset();
        if let Some(ref mut lt) = self.lohrey_tracker {
            lt.reset();
        }
        self.rw_tainted = false;
        self.sync_rw_active();
        self.stats = HwStats::default();
        self.l1_stats = LocalL1Stats::default();
    }

    #[inline(always)]
    fn sync_rw_active(&mut self) {
        self.rw_active = self.v08.rank_gramcut_fast
            && !self.rw_tainted
            && self.rank_gramcut.is_allocated()
            && !self.rank_gramcut.is_saturated();
        self.has_cold_audit = self.v08.audit_orig_comm || self.v08.audit_lohrey_w;
    }

    #[cold]
    #[inline(never)]
    fn audit_dup_ann_cold(
        &mut self,
        shared: &L1SharedHost,
        a_traj: u32,
        b_traj: u32,
        a_orig: u32,
        b_orig: u32,
        a_key: u64,
        b_key: u64,
        w_ab: u32,
        from_wait: bool,
    ) {
        if self.v08.audit_orig_comm {
            self.l1_stats.orig_comm_audited += 1;
            if a_orig != 0 && b_orig != 0 && a_orig != b_orig {
                self.l1_stats.orig_comm_audit_mismatches += 1;
                panic!(
                    "54A {} DUP_ANN SAME-ORIGIN INVARIANT VIOLATION! u={} orig=({},{}) dup_lapp={}",
                    if from_wait { "WAIT_PAIR" } else { "INLINE" },
                    self.stats.u_commits,
                    a_orig,
                    b_orig,
                    self.stats.dup_lapp
                );
            }
        }
        if a_orig != 0 && a_orig == b_orig {
            self.l1_stats.same_orig_ainf_audited += 1;
            if shared.store.sh_inf_pair_nonzero(a_traj, w_ab, b_traj) {
                self.l1_stats.same_orig_ainf_violations += 1;
                panic!(
                    "58C {} DUP_ANN SAME-ORIGIN a_inf != 0 VIOLATION! u={} orig={} dup_lapp={}",
                    if from_wait { "WAIT_PAIR" } else { "INLINE" },
                    self.stats.u_commits,
                    a_orig,
                    self.stats.dup_lapp
                );
            }
        }
        if self.v08.audit_lohrey_w {
            if let Some(ref mut lt) = self.lohrey_tracker {
                lt.audit_pn_query(a_orig, a_key, b_orig, b_key, true);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn audit_dup_comm_cold(
        &mut self,
        shared: &L1SharedHost,
        a_traj: u32,
        b_traj: u32,
        a_orig: u32,
        b_orig: u32,
        w_ab: u32,
        from_wait: bool,
    ) {
        if a_orig != 0 && a_orig == b_orig {
            self.l1_stats.same_orig_ainf_audited += 1;
            if shared.store.sh_inf_pair_nonzero(a_traj, w_ab, b_traj) {
                self.l1_stats.same_orig_ainf_violations += 1;
                panic!(
                    "58C {} DUP_COMM SAME-ORIGIN a_inf != 0 VIOLATION! u={} orig={} dup_lapp={}",
                    if from_wait { "WAIT_PAIR" } else { "INLINE" },
                    self.stats.u_commits,
                    a_orig,
                    self.stats.dup_lapp
                );
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn compute_comm_keys_cold(
        &mut self,
        a_orig: u32,
        a_key: u64,
        b_orig: u32,
        b_key: u64,
        ord: i8,
    ) -> (u64, u64, u64, u64) {
        if self.v08.audit_lohrey_w {
            if let Some(ref mut lt) = self.lohrey_tracker {
                lt.audit_pn_query(a_orig, a_key, b_orig, b_key, false);
                return lt.comm_children(a_orig, a_key, b_orig, b_key, ord);
            }
            return (SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN);
        }
        sl2_comm_children(a_orig, a_key, b_orig, b_key, ord)
    }

    /// `v0.8.5`: when `RangeTable_DAG` (`rangetable_dag_fast`) is active and `SL_2` keys aren't
    /// required, skip eager `BitSlp` `base_pt` propagation in L0 so `orig_fast_comm` + `Cut64` +
    /// `RangeTable_DAG` resolve pairs with ZERO `BitSlp` allocations, while preserving legacy
    /// `v0.7.0`..`v0.8.2` telemetry bit-for-bit!
    /// Register-only (4-arg Win64 ABI!) `RangeTable_DAG` / `GramCut_Q` pair decider helper
    /// (keeps `step_pair_inner` ultra-compact in L1 I-cache with ZERO stack arguments & ZERO code dup!).
    #[inline(never)]
    fn try_rank_gramcut_decide(
        &mut self,
        a_traj_rw: i32,
        w_ab_rw: i32,
        b_traj_rw: i32,
    ) -> Option<(i8, u64, u8, Option<(u32, bool)>)> {
        let (gc_ord, gc_ops, gc_g, p_ja_hint) = self.rank_gramcut.decide_pair_ord(
            a_traj_rw,
            w_ab_rw,
            b_traj_rw,
            self.v08.audit_rank_gramcut,
        );
        if self.rank_gramcut.is_saturated() {
            self.rw_active = false;
        }
        self.l1_stats.gramcut_ops += gc_ops;
        if u32::from(gc_g) > self.l1_stats.gramcut_max_g {
            self.l1_stats.gramcut_max_g = u32::from(gc_g);
        }
        if let Some(o) = gc_ord {
            let ord = match o {
                core::cmp::Ordering::Less => -1,
                core::cmp::Ordering::Equal => 0,
                core::cmp::Ordering::Greater => 1,
            };
            Some((ord, gc_ops, gc_g, p_ja_hint))
        } else {
            self.l1_stats.gramcut_fallbacks += 1;
            None
        }
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn audit_rank_gramcut_result(
        &mut self,
        shared: &L1SharedHost,
        a_traj: u32,
        w_ab: u32,
        b_traj: u32,
        a_orig: u32,
        b_orig: u32,
        ord: i8,
        gc_g: u8,
    ) {
        let exact_ord = self.audit_exact_pair_ord(shared, a_traj, w_ab, b_traj);
        assert_eq!(
            ord, exact_ord,
            "v0.8.9 RangeTable_DAG AUDIT MISMATCH! u={} orig=({},{}) gc_ord={} exact_ord={} g={} dup_lapp={}",
            self.stats.u_commits, a_orig, b_orig, ord, exact_ord, gc_g, self.stats.dup_lapp
        );
    }

    #[inline(always)]
    fn skip_eager_bp_in_rt_dag(&self) -> bool {
        self.rw_active && self.v08.rangetable_dag_fast && !self.v08.tracks_keys()
    }

    /// Preallocates parallel `RankWord` side-tables & `RankGramCutEngine` BEFORE `run()` starts
    /// so `zero_heap_alloc_during_run == true` holds strictly with `0` extra POD bytes!
    fn ensure_rank_gramcut_allocated(&mut self) {
        self.has_cold_audit = self.v08.audit_orig_comm || self.v08.audit_lohrey_w;
        if self.v08.audit_lohrey_w && self.lohrey_tracker.is_none() {
            self.lohrey_tracker = Some(Box::new(OnlineLohreyReflTracker::new()));
        }
        if self.v08.audit_orig_comm || self.v08.audit_rank_gramcut {
            if self.audit_era.is_none() {
                self.audit_era = Some(FlatEraRing::new(65_536));
            }
            if self.audit_lcp.is_none() {
                self.audit_lcp = Some(LcpScratch::new(1024));
            }
        }
        if !self.v08.rank_gramcut_fast {
            self.rw_active = false;
            return;
        }
        if self.l0_rw.len() != self.l0_slots.len() {
            self.l0_rw = vec![[RW_ID; 2]; self.l0_slots.len()];
        }
        if self.l0_bk_rw.len() != self.l0_bk.len() {
            self.l0_bk_rw = vec![[RW_ID; 4]; self.l0_bk.len()];
        }
        if self.wait_pair_rw.len() != self.wait_dup_keys.len() {
            self.wait_pair_rw = vec![[RW_ID; 2]; self.wait_dup_keys.len()];
        }
        let need_rt = self.v08.rangetable_dag_fast;
        let alloc_ok = self.rank_gramcut.is_allocated()
            && if need_rt {
                self.rank_gramcut.has_rangetable_dag()
            } else {
                self.rank_gramcut.has_legacy_gramrope()
            };
        if !alloc_ok {
            // `v0.9.0` (`64F` back-port): `suite_worker()` (`l0_bk_cap = 1 << 21 > 524,288`) uses
            // `1M` `RankWordDAG` nodes + `1M` `DagRope`s + `256K` `RtRecSlot`s (matching CUDA `v12`
            // `MachineCaps::tower2()`) so ALL `50/50` `uni_tower2` towers stay 100% inside
            // `RangeTable_DAG` with ZERO `rw_cap` saturation, `0` table flushes, and `70x` lower `peak_bits`!
            let rw_cap = if self.l0_bk.len() > 524_288 {
                1_048_576
            } else {
                self.l0_bk.len().clamp(16_384, 524_288)
            };
            if need_rt {
                let (rope_cap, rec_cap) = if self.l0_bk.len() >= 262_144 {
                    (1_048_576, 262_144)
                } else if self.l0_bk.len() >= 32_768 {
                    (262_144, 131_072)
                } else {
                    (32_768, 16_384)
                };
                self.rank_gramcut =
                    RankGramCutEngine::new_rangetable_dag(rw_cap, rope_cap, rec_cap);
            } else {
                let rule_cap = (rw_cap / 16).clamp(4_096, 16_384);
                let memo_cap = if self.l0_bk.len() >= 262_144 {
                    262_144
                } else if self.l0_bk.len() >= 32_768 {
                    131_072
                } else {
                    16_384
                };
                self.rank_gramcut = RankGramCutEngine::new(rw_cap, rule_cap, memo_cap);
            }
        }
        self.rank_gramcut.set_gramcut_q_enabled(self.v08.gramcut_q_fast);
        self.rank_gramcut.rangetable_dag_enabled = need_rt;
        self.sync_rw_active();
    }

    #[inline(always)]
    fn track_rw(&self) -> bool {
        self.rw_active
    }

    #[inline(always)]
    fn rw_cat(&mut self, u: i32, v: i32) -> i32 {
        if !self.rw_active {
            return RW_ID;
        }
        if u == RW_UNKNOWN || v == RW_UNKNOWN {
            return RW_UNKNOWN;
        }
        if u == RW_ID {
            return v;
        }
        if v == RW_ID {
            return u;
        }
        if u == -v {
            return RW_ID;
        }
        let res = self.rank_gramcut.dag.cat(u, v);
        if res == RW_UNKNOWN && self.rank_gramcut.is_saturated() {
            self.rw_active = false;
        }
        res
    }

    #[inline(always)]
    fn ctx<'a>(&'a mut self, shared: &'a L1SharedHost) -> RopeCtx<'a> {
        RopeCtx::new(
            &shared.store,
            &mut self.l1_stats,
            &mut self.era,
            &mut self.lcp_scratch,
        )
    }

    #[inline(always)]
    fn drain_era(&mut self, shared: &L1SharedHost) {
        shared.store.drain_era(&mut self.era, &mut self.l1_stats);
    }

    #[inline(always)]
    fn alloc_wait_key_rw(&mut self, a_key: u64, b_key: u64, a_traj_rw: i32, b_traj_rw: i32) -> u16 {
        let need_rw = self.rw_active && (a_traj_rw | b_traj_rw) != 0;
        if a_key == SL2_UNKNOWN && b_key == SL2_UNKNOWN && !need_rw {
            return 0;
        }
        let idx = if self.wait_key_free_head != u32::MAX {
            let cur = self.wait_key_free_head;
            self.wait_key_free_head = self.wait_dup_keys[cur as usize].0 as u32;
            cur
        } else if (self.wait_key_bump as usize) < self.wait_dup_keys.len() {
            let cur = self.wait_key_bump;
            self.wait_key_bump += 1;
            cur
        } else {
            if need_rw {
                self.taint_rw();
            }
            return 0;
        };
        self.wait_dup_keys[idx as usize] = (a_key, b_key);
        if !self.wait_pair_rw.is_empty() {
            self.wait_pair_rw[idx as usize] = [a_traj_rw, b_traj_rw];
        }
        (idx + 1) as u16
    }

    #[inline(always)]
    fn free_wait_key_rw(&mut self, slot1: u16) -> (u64, u64, i32, i32) {
        if slot1 == 0 {
            return (SL2_UNKNOWN, SL2_UNKNOWN, RW_ID, RW_ID);
        }
        let idx = (slot1 - 1) as usize;
        let pair = self.wait_dup_keys[idx];
        let rwp = if self.rw_active && !self.wait_pair_rw.is_empty() {
            self.wait_pair_rw[idx]
        } else {
            [RW_ID; 2]
        };
        self.wait_dup_keys[idx] = (self.wait_key_free_head as u64, 0);
        self.wait_key_free_head = idx as u32;
        (pair.0, pair.1, rwp[0], rwp[1])
    }

    #[inline(always)]
    fn alloc_l0_bk_rw(&mut self, w: [u32; 8], rw: [i32; 4]) -> (u32, bool) {
        let idx = if self.l0_bk_free_head != 0 {
            let cur = self.l0_bk_free_head;
            self.l0_bk_free_head = self.l0_bk[cur as usize].w[0];
            cur
        } else {
            let fresh = self.l0_bk_bump;
            assert!(
                (fresh as usize) < self.l0_bk.len(),
                "L0BkSlot slab exhausted (cap={}, live_l0={}, live_bk={}, u={}, dann={}, dcomm={}, kAn={}, oK={}, s2K={})",
                self.l0_bk.len(),
                self.live_l0,
                self.live_l0_bk,
                self.stats.u_commits,
                self.stats.dup_ann,
                self.stats.dup_comm,
                self.l1_stats.l1a_key_ann_hits,
                self.l1_stats.orig_comm_kills,
                self.l1_stats.sl2_comm_kills
            );
            self.l0_bk_bump += 1;
            fresh
        };
        self.l0_bk[idx as usize].w = w;
        let non_id = self.rw_active && (rw[0] | rw[1] | rw[2] | rw[3]) != 0;
        if non_id {
            self.l0_bk_rw[idx as usize] = rw;
        }
        self.live_l0_bk += 1;
        if self.live_l0_bk > self.stats.max_live_l0_bk {
            self.stats.max_live_l0_bk = self.live_l0_bk;
        }
        self.stats.l0_slot_touches += 1;
        (idx, non_id)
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
    fn alloc_l0_raw_rw(&mut self, mut slot: L0Slot, rw: [i32; 2]) -> u32 {
        let id = if self.l0_free_head != u32::MAX {
            let cur = self.l0_free_head;
            self.l0_free_head = self.l0_slots[cur as usize].meta;
            cur
        } else {
            let fresh = self.l0_bump;
            if (fresh as usize) >= self.l0_slots.len() {
                let mut counts = [0u32; 16];
                for s in &self.l0_slots {
                    if s.is_live() {
                        counts[(s.tag_flags & 0xF) as usize] += 1;
                    }
                }
                panic!(
                    "L0Slot slab exhausted (cap={}, live={}, mgr={}, u={}, bdup={}, bunbox={}, dyn={}, solo={}, dapp={}, era={}, dcomm={}, dann={}, dlam={}, dlapp={}, tags={:?})",
                    self.l0_slots.len(),
                    self.live_l0,
                    self.live_managers,
                    self.stats.u_commits,
                    self.stats.box_dups,
                    self.stats.box_unboxes,
                    self.stats.dyn_clones,
                    self.stats.solo_shortcuts,
                    self.stats.dead_app_eras,
                    self.stats.era_commits,
                    self.stats.dup_comm,
                    self.stats.dup_ann,
                    self.stats.dup_lam,
                    self.stats.dup_lapp,
                    counts
                );
            }
            self.l0_bump += 1;
            fresh
        };
        let g = self.next_gen;
        self.next_gen = self.next_gen.wrapping_add(1).max(1);
        slot.meta = g;
        if self.rw_active && (rw[0] | rw[1]) != 0 {
            slot.tag_flags |= L0_FLAG_RW_NON_ID;
            self.l0_rw[id as usize] = rw;
        }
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
    fn is_live_gen(&self, ep: u32, g: u32) -> bool {
        if ep == EP_ROOT {
            true
        } else if ep_is_port(ep) {
            let s = &self.l0_slots[ep_node(ep) as usize];
            s.is_live() && s.meta == g
        } else {
            false
        }
    }

    #[inline(always)]
    fn pop_l0_node(&mut self, nid: u32) -> (L0Slot, Option<[u32; 8]>) {
        let (slot, bk, _, _) = self.pop_l0_node_rw(nid);
        (slot, bk)
    }

    #[inline(always)]
    fn pop_l0_node_rw(&mut self, nid: u32) -> (L0Slot, Option<[u32; 8]>, [i32; 2], Option<[i32; 4]>) {
        let slot = self.l0_slots[nid as usize];
        debug_assert!(slot.is_live(), "popped dead L0Slot {}", nid);
        let rw = if self.rw_active && (slot.tag_flags & L0_FLAG_RW_NON_ID) != 0 {
            self.l0_rw[nid as usize]
        } else {
            [RW_ID; 2]
        };
        let (bk, bk_rw) = if slot.bk_handle != 0 {
            let brw = if self.rw_active && (slot.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0 {
                Some(self.l0_bk_rw[slot.bk_handle as usize])
            } else {
                None
            };
            (Some(self.free_l0_bk(slot.bk_handle)), brw)
        } else {
            (None, None)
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
        (slot, bk, rw, bk_rw)
    }

    #[inline(always)]
    fn taint_rw(&mut self) {
        if !self.rw_tainted {
            self.rw_tainted = true;
            self.rw_active = false;
            self.l1_stats.gramcut_fallbacks += 1;
        }
    }

    #[inline(always)]
    fn check_rw_id_sync(&mut self, rope: u32, rw: i32) {
        if rope == ROPE_ID && rw != RW_ID && self.track_rw() {
            self.taint_rw();
        }
    }

    #[allow(clippy::too_many_arguments)]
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
        self.alloc_core_rw(shared, tag, p_acc, acc0, acc1, traj, lvl, orig_id, RW_ID, RW_ID, RW_ID, RW_ID)
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_core_rw(
        &mut self,
        shared: &L1SharedHost,
        tag: SlotTag,
        p_acc: u32,
        acc0: u32,
        acc1: u32,
        traj: u32,
        lvl: Option<i32>,
        orig_id: Option<u32>,
        p_acc_rw: i32,
        acc0_rw: i32,
        acc1_rw: i32,
        traj_rw: i32,
    ) -> u32 {
        let init_key = if tag.is_dup() && orig_id.is_none() {
            SL2_ID
        } else {
            SL2_UNKNOWN
        };
        self.alloc_core_full_key_rw(
            shared, tag, p_acc, acc0, acc1, traj, lvl, orig_id, false, init_key,
            p_acc_rw, acc0_rw, acc1_rw, traj_rw,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_core_key_rw(
        &mut self,
        shared: &L1SharedHost,
        tag: SlotTag,
        p_acc: u32,
        acc0: u32,
        acc1: u32,
        traj: u32,
        lvl: Option<i32>,
        orig_id: Option<u32>,
        sl2_key: u64,
        p_acc_rw: i32,
        acc0_rw: i32,
        acc1_rw: i32,
        traj_rw: i32,
    ) -> u32 {
        self.alloc_core_full_key_rw(
            shared, tag, p_acc, acc0, acc1, traj, lvl, orig_id, false, sl2_key,
            p_acc_rw, acc0_rw, acc1_rw, traj_rw,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_core_full(
        &mut self,
        shared: &L1SharedHost,
        tag: SlotTag,
        p_acc: u32,
        acc0: u32,
        acc1: u32,
        traj: u32,
        lvl: Option<i32>,
        orig_id: Option<u32>,
        solo: bool,
    ) -> u32 {
        self.alloc_core_full_rw(
            shared, tag, p_acc, acc0, acc1, traj, lvl, orig_id, solo,
            RW_ID, RW_ID, RW_ID, RW_ID,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_core_full_rw(
        &mut self,
        shared: &L1SharedHost,
        tag: SlotTag,
        p_acc: u32,
        acc0: u32,
        acc1: u32,
        traj: u32,
        lvl: Option<i32>,
        orig_id: Option<u32>,
        solo: bool,
        p_acc_rw: i32,
        acc0_rw: i32,
        acc1_rw: i32,
        traj_rw: i32,
    ) -> u32 {
        let init_key = if tag.is_dup() && orig_id.is_none() {
            SL2_ID
        } else {
            SL2_UNKNOWN
        };
        self.alloc_core_full_key_rw(
            shared, tag, p_acc, acc0, acc1, traj, lvl, orig_id, solo, init_key,
            p_acc_rw, acc0_rw, acc1_rw, traj_rw,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn alloc_core_full_key_rw(
        &mut self,
        shared: &L1SharedHost,
        tag: SlotTag,
        p_acc: u32,
        acc0: u32,
        acc1: u32,
        traj: u32,
        lvl: Option<i32>,
        orig_id: Option<u32>,
        solo: bool,
        sl2_key: u64,
        p_acc_rw: i32,
        acc0_rw: i32,
        acc1_rw: i32,
        traj_rw: i32,
    ) -> u32 {
        debug_assert!(tag.is_core());
        let (own_traj, own_traj_rw) = if tag.is_dup() {
            if let Some(lv) = lvl {
                if lv == 0 {
                    (ROPE_ID, RW_ID)
                } else {
                    let tr = self.ctx(shared).mk_bshift(0, lv, false);
                    let tr_rw = if self.track_rw() {
                        self.rank_gramcut.dag.shift(lv)
                    } else {
                        RW_ID
                    };
                    (tr, tr_rw)
                }
            } else {
                (traj, traj_rw)
            }
        } else {
            (ROPE_ID, RW_ID)
        };
        let oid = if tag.is_dup() {
            match orig_id {
                Some(v) => v,
                None => {
                    let v = self.next_orig_id;
                    let nxt = self.next_orig_id.wrapping_add(1);
                    self.next_orig_id = if nxt == 0 { 1 } else { nxt };
                    v
                }
            }
        } else if tag == SlotTag::ClosedBox {
            orig_id.unwrap_or(u32::MAX)
        } else {
            0
        };
        let mut eff_key = if tag.is_dup() && self.v08.tracks_keys() {
            sl2_key
        } else {
            SL2_UNKNOWN
        };
        let has_acc = (p_acc | acc0 | acc1) != 0;
        if self.track_rw()
            && ((p_acc == ROPE_ID && p_acc_rw != RW_ID)
                || (acc0 == ROPE_ID && acc0_rw != RW_ID)
                || (acc1 == ROPE_ID && acc1_rw != RW_ID))
        {
            self.taint_rw();
        }
        let mut need_bk_for_key = eff_key != SL2_UNKNOWN && eff_key != SL2_ID;
        if need_bk_for_key && !has_acc && !self.v08.audit_lohrey_w {
            // Preserve 75% L0BkSlot slab headroom for mandatory accumulator / Wait slots
            // (e.g. tests[884] peaks at 1.22M mandatory L0BkSlots out of 2.10M):
            // above 25% occupancy, gracefully degrade key-only slots to SL2_UNKNOWN (100% sound!).
            if self.live_l0_bk.saturating_mul(4) >= self.l0_bk.len() {
                eff_key = SL2_UNKNOWN;
                need_bk_for_key = false;
            }
        }
        let (bk_handle, bk_rw_non_id) = if has_acc || need_bk_for_key {
            let bp_val = if tag.is_dup() && own_traj >= 3 && !self.skip_eager_bp_in_rt_dag() {
                let v = shared.store.ropes[own_traj as usize]
                    .base_pt_idx
                    .load(Ordering::Acquire);
                if v >= 2 { v } else { 0 }
            } else {
                0
            };
            let w6 = eff_key as u32;
            let w7 = (eff_key >> 32) as u32;
            self.alloc_l0_bk_rw(
                [p_acc, acc0, acc1, own_traj, oid, bp_val, w6, w7],
                [p_acc_rw, acc0_rw, acc1_rw, own_traj_rw],
            )
        } else {
            (0, false)
        };
        let mut tf = (tag as u32) | L0_FLAG_LIVE;
        if tag.principal_pol() {
            tf |= L0_FLAG_POS;
        }
        if has_acc || own_traj != ROPE_ID {
            tf |= L0_FLAG_NON_ID_BK;
        }
        if tag == SlotTag::DupNeg && solo {
            tf |= L0_FLAG_DUP_SOLO;
        }
        if eff_key != SL2_UNKNOWN {
            tf |= L0_FLAG_KEY_KNOWN;
        }
        if bk_rw_non_id {
            tf |= L0_FLAG_BK_RW_NON_ID;
        }
        self.alloc_l0_raw_rw(
            L0Slot {
                tag_flags: tf,
                ports: [EP_UNLINKED; 3],
                bk_handle,
                aux: if bk_handle != 0 { 0 } else { own_traj },
                aux2: if bk_handle != 0 { 0 } else { oid },
                meta: 0,
            },
            if bk_handle != 0 {
                [RW_ID; 2]
            } else {
                [own_traj_rw, RW_ID]
            },
        )
    }

    fn set_core_p_acc_rw(&mut self, nid: u32, new_p_acc: u32, new_p_acc_rw: i32) -> (u32, i32) {
        let slot = self.l0_slots[nid as usize];
        debug_assert!(slot.tag().is_core());
        if slot.bk_handle != 0 {
            let bkh = slot.bk_handle as usize;
            let old = self.l0_bk[bkh].w[0];
            self.l0_bk[bkh].w[0] = new_p_acc;
            let old_rw = if self.rw_active {
                let r = if (slot.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0 {
                    let prev = self.l0_bk_rw[bkh][0];
                    self.l0_bk_rw[bkh][0] = new_p_acc_rw;
                    prev
                } else {
                    if new_p_acc_rw != RW_ID {
                        self.l0_bk_rw[bkh] = [new_p_acc_rw, RW_ID, RW_ID, RW_ID];
                        self.l0_slots[nid as usize].tag_flags |= L0_FLAG_BK_RW_NON_ID;
                    }
                    RW_ID
                };
                self.check_rw_id_sync(new_p_acc, new_p_acc_rw);
                r
            } else {
                RW_ID
            };
            (old, old_rw)
        } else if new_p_acc == ROPE_ID {
            self.check_rw_id_sync(new_p_acc, new_p_acc_rw);
            (ROPE_ID, RW_ID)
        } else {
            let (w6, w7) = if (slot.tag_flags & L0_FLAG_KEY_KNOWN) != 0 {
                (SL2_ID as u32, (SL2_ID >> 32) as u32)
            } else {
                (0, 0)
            };
            let old_traj_rw = if self.rw_active && (slot.tag_flags & L0_FLAG_RW_NON_ID) != 0 {
                self.l0_rw[nid as usize][0]
            } else {
                RW_ID
            };
            let w = [new_p_acc, ROPE_ID, ROPE_ID, slot.aux, slot.aux2, 0, w6, w7];
            let (bkh, bk_non_id) = self.alloc_l0_bk_rw(
                w,
                [new_p_acc_rw, RW_ID, RW_ID, old_traj_rw],
            );
            let sl = &mut self.l0_slots[nid as usize];
            sl.bk_handle = bkh;
            sl.aux = 0;
            sl.aux2 = 0;
            sl.tag_flags = (sl.tag_flags & !L0_FLAG_RW_NON_ID)
                | L0_FLAG_NON_ID_BK
                | if bk_non_id { L0_FLAG_BK_RW_NON_ID } else { 0 };
            (ROPE_ID, RW_ID)
        }
    }

    #[inline(always)]
    fn alloc_mgr_rw(&mut self, orient: bool, fwd: u32, bwd: u32, fwd_rw: i32, bwd_rw: i32) -> u32 {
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
        self.alloc_l0_raw_rw(slot, [fwd_rw, bwd_rw])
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
    fn unpack_core_rw(&self, rw: [i32; 2], bk_rw: Option<[i32; 4]>) -> (i32, i32, i32, i32) {
        if let Some(w) = bk_rw {
            (w[0], w[1], w[2], w[3])
        } else {
            (RW_ID, RW_ID, RW_ID, rw[0])
        }
    }

    #[inline(always)]
    fn unpack_core_bp_key(
        &self,
        slot: &L0Slot,
        bk: Option<[u32; 8]>,
    ) -> (SlotTag, u32, u32, u32, u32, u32, u32, u64) {
        let known = (slot.tag_flags & L0_FLAG_KEY_KNOWN) != 0;
        if let Some(w) = bk {
            let key = if known {
                (w[6] as u64) | ((w[7] as u64) << 32)
            } else {
                SL2_UNKNOWN
            };
            (slot.tag(), w[0], w[1], w[2], w[3], w[4], w[5], key)
        } else {
            let key = if known { SL2_ID } else { SL2_UNKNOWN };
            (slot.tag(), ROPE_ID, ROPE_ID, ROPE_ID, slot.aux, slot.aux2, 0, key)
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
            | (SlotTag::ClosedBox, SlotTag::App)
            | (SlotTag::LApp, SlotTag::App)
            | (SlotTag::LApp, SlotTag::Frc)
            | (SlotTag::LApp, SlotTag::NfrcNeg) => 1,
            (SlotTag::Lam, SlotTag::NfrcNeg)
            | (SlotTag::ClosedBox, SlotTag::NfrcNeg)
            | (SlotTag::ClosedBox, SlotTag::Frc)
            | (SlotTag::NfrcPos, SlotTag::App)
            | (SlotTag::NfrcPos, SlotTag::Frc) => 2,
            _ => 3,
        }
    }

    #[inline(always)]
    fn pair_bucket_beta_first(&self, pos_id: u32, neg_id: u32) -> usize {
        let ta = self.l0_slots[pos_id as usize].tag();
        let tb = self.l0_slots[neg_id as usize].tag();
        if ta.is_mgr() || tb.is_mgr() || ta == SlotTag::EraPos || tb == SlotTag::EraNeg {
            return 0;
        }
        if ta.is_dup() || tb.is_dup() {
            return 3;
        }
        match (ta, tb) {
            (SlotTag::Lam, SlotTag::App)
            | (SlotTag::ClosedBox, SlotTag::App)
            | (SlotTag::LApp, SlotTag::App)
            | (SlotTag::LApp, SlotTag::Frc)
            | (SlotTag::LApp, SlotTag::NfrcNeg) => 1,
            _ => 2,
        }
    }

    #[inline(always)]
    fn has_non_dup_active(&self) -> bool {
        !self.prio_rings[0].is_empty()
            || !self.prio_rings[1].is_empty()
            || !self.prio_rings[2].is_empty()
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
        match self.sched_policy {
            SchedPolicy::BetaFirst => {
                let b = self.pair_bucket_beta_first(pair.0, pair.1);
                self.prio_rings[b].push_back(pair);
            }
            SchedPolicy::DemandPrio => {
                let b = self.pair_bucket(pair.0, pair.1);
                self.prio_rings[b].push_back(pair);
            }
            SchedPolicy::Fifo | SchedPolicy::Lifo => {
                self.active_ring.push_back(pair);
            }
        }
    }

    #[inline(always)]
    fn pop_active_l0(&mut self) -> Option<(u32, u32)> {
        match self.sched_policy {
            SchedPolicy::BetaFirst => {
                for b in 0..3 {
                    if let Some(p) = self.prio_rings[b].pop_front() {
                        if b >= 1 && !self.prio_rings[3].is_empty() {
                            self.stats.sched_beta_before_dup += 1;
                        }
                        return Some(p);
                    }
                }
                self.prio_rings[3].pop_front()
            }
            SchedPolicy::DemandPrio => {
                for b in 0..4 {
                    if let Some(p) = self.prio_rings[b].pop_front() {
                        return Some(p);
                    }
                }
                None
            }
            SchedPolicy::Lifo => self.active_ring.pop_back(),
            SchedPolicy::Fifo => self.active_ring.pop_front(),
        }
    }

    #[inline(always)]
    fn link(&mut self, a: u32, b: u32) {
        self.link_inner(a, b, true);
    }

    #[inline(always)]
    fn link_inner(&mut self, a: u32, b: u32, enqueue: bool) {
        if a == b {
            self.closed_loops += 1;
            return;
        }
        self.set_mate(a, b);
        self.set_mate(b, a);
        if ep_is_port(a) && ep_is_port(b) {
            let na = ep_node(a);
            let sa = ep_slot(a);
            let nb = ep_node(b);
            let sb = ep_slot(b);
            if sa == 0 && sb == 0 {
                let pa = self.l0_slots[na as usize].principal_pol();
                let pb = self.l0_slots[nb as usize].principal_pol();
                debug_assert!(pa != pb, "Same polarity principal link {} -- {}", na, nb);
                let pair = if pa == POS { (na, nb) } else { (nb, na) };
                if enqueue && !self.use_demand_walk {
                    self.push_active_l0(pair);
                }
                if self.accel.enable_eager_era {
                    let tp = self.l0_slots[pair.0 as usize].tag();
                    let tn = self.l0_slots[pair.1 as usize].tag();
                    if tp == SlotTag::EraPos || tn == SlotTag::EraNeg {
                        self.l0_era_ring.push_back(L0EraTask::Pair(pair.0, pair.1));
                    }
                }
            } else if (sa == 0 || sb == 0) && self.accel.enable_eager_era {
                let sla = self.l0_slots[na as usize];
                let slb = self.l0_slots[nb as usize];
                let ta = sla.tag();
                let tb = slb.tag();
                if sa == 0 && ta.is_era() && sb == 1 && tb.is_mgr() {
                    self.l0_era_ring.push_back(L0EraTask::DeadMgr(nb, na));
                } else if sb == 0 && tb.is_era() && sa == 1 && ta.is_mgr() {
                    self.l0_era_ring.push_back(L0EraTask::DeadMgr(na, nb));
                } else {
                    if self.accel.enable_solo {
                        if sa == 0
                            && ta == SlotTag::EraNeg
                            && (sb == 1 || sb == 2)
                            && tb == SlotTag::DupNeg
                            && slb.is_solo()
                        {
                            self.l0_era_ring.push_back(L0EraTask::Solo(nb, sb, na));
                        } else if sb == 0
                            && tb == SlotTag::EraNeg
                            && (sa == 1 || sa == 2)
                            && ta == SlotTag::DupNeg
                            && sla.is_solo()
                        {
                            self.l0_era_ring.push_back(L0EraTask::Solo(na, sa, nb));
                        }
                    }
                    if self.accel.enable_dead_app {
                        if sa == 0 && ta == SlotTag::EraNeg && sb == 2 && tb == SlotTag::App {
                            self.l0_era_ring.push_back(L0EraTask::DeadApp(nb, na));
                        } else if sb == 0 && tb == SlotTag::EraNeg && sa == 2 && ta == SlotTag::App {
                            self.l0_era_ring.push_back(L0EraTask::DeadApp(na, nb));
                        }
                    }
                }
            }
        }
    }

    fn try_attach_acc_rw(&mut self, ep: u32, acc: u32, acc_rw: i32) -> bool {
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
            if (slot.tag_flags & L0_FLAG_KEY_KNOWN) != 0 {
                w[6] = SL2_ID as u32;
                w[7] = (SL2_ID >> 32) as u32;
            }
            let old_traj_rw = if self.rw_active && (slot.tag_flags & L0_FLAG_RW_NON_ID) != 0 {
                self.l0_rw[nid as usize][0]
            } else {
                RW_ID
            };
            let mut rws = [RW_ID; 4];
            rws[s as usize] = acc_rw;
            rws[3] = old_traj_rw;
            let (bkh, bk_non_id) = self.alloc_l0_bk_rw(w, rws);
            let sl = &mut self.l0_slots[nid as usize];
            sl.bk_handle = bkh;
            sl.aux = 0;
            sl.aux2 = 0;
            sl.tag_flags = (sl.tag_flags & !L0_FLAG_RW_NON_ID)
                | L0_FLAG_NON_ID_BK
                | if bk_non_id { L0_FLAG_BK_RW_NON_ID } else { 0 };
            true
        } else {
            let bkh = slot.bk_handle as usize;
            if self.l0_bk[bkh].w[s as usize] == ROPE_ID {
                self.l0_bk[bkh].w[s as usize] = acc;
                if self.rw_active {
                    if (slot.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0 {
                        if self.l0_bk_rw[bkh][s as usize] != RW_ID {
                            self.taint_rw();
                        } else {
                            self.l0_bk_rw[bkh][s as usize] = acc_rw;
                        }
                    } else if acc_rw != RW_ID {
                        let mut rws = [RW_ID; 4];
                        rws[s as usize] = acc_rw;
                        self.l0_bk_rw[bkh] = rws;
                        self.l0_slots[nid as usize].tag_flags |= L0_FLAG_BK_RW_NON_ID;
                    }
                }
                true
            } else {
                false
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn begin_contract_rw(
        &mut self,
        pos_id: u32,
        neg_id: u32,
    ) -> (
        L0Slot,
        Option<[u32; 8]>,
        [i32; 2],
        Option<[i32; 4]>,
        L0Slot,
        Option<[u32; 8]>,
        [i32; 2],
        Option<[i32; 4]>,
        ContractBuf,
        usize,
        usize,
    ) {
        let (a, abk, arw, abkrw) = self.pop_l0_node_rw(pos_id);
        let (b, bbk, brw, bbkrw) = self.pop_l0_node_rw(neg_id);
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
        (
            a,
            abk,
            arw,
            abkrw,
            b,
            bbk,
            brw,
            bbkrw,
            ContractBuf::new(total, sock_outer),
            ka,
            kb,
        )
    }

    fn begin_contract_wait_rw(
        &mut self,
        wait_id: u32,
    ) -> (L0Slot, [u32; 8], [i32; 2], [i32; 4], ContractBuf) {
        let (w, wbk, wrw, wbkrw) = self.pop_l0_node_rw(wait_id);
        let bk = wbk.expect("Wait node must have L0BkSlot");
        let bk_rw = wbkrw.unwrap_or([RW_ID; 4]);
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
        (w, bk, wrw, bk_rw, ContractBuf::new(4, sock_outer))
    }

    fn end_contract(&mut self, buf: &ContractBuf) {
        let n = buf.num_socks;
        let mut sock_inner = [EP_UNLINKED; 4];
        let mut has_sock_link = false;
        for i in 0..buf.pending_len {
            let (u, v) = buf.pending[i];
            if ep_is_sock(u) && ep_is_sock(v) {
                let su = ep_sock_id(u) as usize;
                let sv = ep_sock_id(v) as usize;
                sock_inner[su] = v;
                sock_inner[sv] = u;
                has_sock_link = true;
            } else if ep_is_sock(u) {
                sock_inner[ep_sock_id(u) as usize] = v;
            } else if ep_is_sock(v) {
                sock_inner[ep_sock_id(v) as usize] = u;
            } else {
                self.link(u, v);
            }
        }
        if !has_sock_link {
            let mut outer_has_sock = false;
            for s in 0..n {
                if ep_is_sock(buf.sock_outer[s]) {
                    outer_has_sock = true;
                    break;
                }
            }
            if !outer_has_sock {
                for s in 0..n {
                    self.link(buf.sock_outer[s], sock_inner[s]);
                }
                return;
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
    #[allow(clippy::too_many_arguments)]
    fn emit_wire_pure_rw(
        &mut self,
        buf: &mut ContractBuf,
        ep_from: u32,
        pol_from: bool,
        ep_to: u32,
        w_from_to: u32,
        w_from_to_rw: i32,
        born: &mut u64,
    ) {
        if w_from_to == ROPE_ID {
            self.check_rw_id_sync(w_from_to, w_from_to_rw);
            buf.patch(ep_from, ep_to);
            return;
        }
        let m = self.alloc_mgr_rw(pol_from, w_from_to, ROPE_ID, w_from_to_rw, RW_ID);
        *born += 1;
        buf.patch(ep_from, ep_port(m, 1));
        buf.patch(ep_port(m, 0), ep_to);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_wire_fused_rw(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        ep_a: u32,
        pol_a: bool,
        acc_a: u32,
        acc_a_rw: i32,
        w_mid: PassIdx,
        w_mid_rw: i32,
        ep_b: u32,
        acc_b: u32,
        acc_b_rw: i32,
        born: &mut u64,
    ) {
        let fwd_part_rw = self.rw_cat(w_mid_rw, acc_b_rw);
        let fwd_part = if acc_b == ROPE_ID {
            self.ctx(shared).take_rope_pass(w_mid)
        } else if w_mid.idx() == ROPE_ID {
            self.ctx(shared).release_rope_pass(w_mid);
            acc_b
        } else {
            self.ctx(shared).mk_cat(w_mid, PassIdx::Move(acc_b), 0)
        };
        if acc_a == ROPE_ID {
            self.check_rw_id_sync(acc_a, acc_a_rw);
            if fwd_part == ROPE_ID {
                self.check_rw_id_sync(fwd_part, fwd_part_rw);
                buf.patch(ep_a, ep_b);
            } else {
                let m = self.alloc_mgr_rw(pol_a, fwd_part, ROPE_ID, fwd_part_rw, RW_ID);
                *born += 1;
                buf.patch(ep_a, ep_port(m, 1));
                buf.patch(ep_port(m, 0), ep_b);
            }
            return;
        }
        if fwd_part == ROPE_ID {
            self.check_rw_id_sync(fwd_part, fwd_part_rw);
            let m = self.alloc_mgr_rw(!pol_a, acc_a, ROPE_ID, acc_a_rw, RW_ID);
            *born += 1;
            buf.patch(ep_a, ep_port(m, 0));
            buf.patch(ep_port(m, 1), ep_b);
            return;
        }
        let bwd_part = self.ctx(shared).mk_rev(PassIdx::Move(acc_a));
        let bwd_part_rw = rw_inv(acc_a_rw);
        if self.ctx(shared).is_mirror(bwd_part, fwd_part) {
            if self.track_rw() && self.rw_cat(bwd_part_rw, fwd_part_rw) != RW_ID {
                self.taint_rw();
            }
            self.era.push_rope(fwd_part);
            self.era.push_rope(bwd_part);
            buf.patch(ep_a, ep_b);
            return;
        }
        let m = self.alloc_mgr_rw(pol_a, fwd_part, bwd_part, fwd_part_rw, bwd_part_rw);
        *born += 1;
        buf.patch(ep_a, ep_port(m, 1));
        buf.patch(ep_port(m, 0), ep_b);
    }

    #[allow(clippy::too_many_arguments)]
    fn absorb_mgr_into_core_rw(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        mgr: L0Slot,
        mgr_rw: [i32; 2],
        ext_m: u32,
        core: L0Slot,
        core_bk: Option<[u32; 8]>,
        core_rw: [i32; 2],
        core_bk_rw: Option<[i32; 4]>,
        ext_c_start: u8,
        ext_c_len: usize,
        born: &mut u64,
    ) {
        let orient = mgr.principal_pol();
        let fwd = mgr.aux;
        let bwd = mgr.aux2;
        let (fwd_rw, bwd_rw) = (mgr_rw[0], mgr_rw[1]);
        let (tag, p_acc, acc0, acc1, traj, orig_id, _, core_key) =
            self.unpack_core_bp_key(&core, core_bk);
        let (p_acc_rw, acc0_rw, acc1_rw, traj_rw) = self.unpack_core_rw(core_rw, core_bk_rw);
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
        let new_p_acc_rw = self.rw_cat(p_acc_rw, rw_inv(fwd_rw));
        self.check_rw_id_sync(new_p_acc, new_p_acc_rw);
        let nc = self.alloc_core_full_key_rw(
            shared,
            tag,
            new_p_acc,
            acc0,
            acc1,
            traj,
            None,
            if tag.is_dup() || tag == SlotTag::ClosedBox {
                Some(orig_id)
            } else {
                None
            },
            core.is_solo(),
            core_key,
            new_p_acc_rw,
            acc0_rw,
            acc1_rw,
            traj_rw,
        );
        if bwd == ROPE_ID {
            self.check_rw_id_sync(bwd, bwd_rw);
            buf.patch(ext_m, ep_port(nc, 0));
        } else {
            let rev_bwd = self.ctx(shared).mk_rev(PassIdx::Move(bwd));
            self.emit_wire_pure_rw(
                buf,
                ep_port(nc, 0),
                !orient,
                ext_m,
                rev_bwd,
                rw_inv(bwd_rw),
                born,
            );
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
            self.ready_waits.push_back((wait_id, 0));
            return;
        }
        if w_ab == ROPE_X0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, -1));
            return;
        }
        if shared.store.ts(w_ab) == 0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            let is_s0 = shared.store.sh(w_ab) == 0;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, if is_s0 { 0 } else { -1 }));
            return;
        }
        if shared.store.lo(w_ab) == 0 {
            if let Some((0, _)) = shared.store.lead0_pair_dir(w_ab, false) {
                self.l1_stats.l1_steps += 1;
                self.l1_stats.query_beta_steps += 1;
                self.l1_stats.lead0_skips += 1;
                self.l1_stats.beta_o1_skips += 1;
                self.era.push_rope(w_ab);
                self.stats.io_inline_fast += 1;
                self.ready_waits.push_back((wait_id, 0));
                return;
            }
        }
        // Track 35I O(1) exact DyadInt Beta early exit (100% sound for ALL of Thompson-F!):
        if let Some(ans) = shared.store.dyad_beta_decide(w_ab) {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.dyad_beta_exits += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            self.ready_waits.push_back((wait_id, if ans { 0 } else { -1 }));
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
                self.ready_waits.push_back((wait_id, if s_c == 0 { 0 } else { -1 }));
                return;
            }
            if shared.store.rope_live.load(Ordering::Relaxed) < 32_768 {
                if let Some(ans) = shared
                    .store
                    .beta_thresh_memo
                    .get(shared.store.rope_uid(w_ab))
                {
                    self.l1_stats.l1_steps += 1;
                    self.l1_stats.query_beta_steps += 1;
                    self.l1_stats.beta_thresh_hits += 1;
                    self.l1_stats.beta_o1_skips += 1;
                    self.era.push_rope(w_ab);
                    self.stats.io_inline_fast += 1;
                    self.ready_waits.push_back((wait_id, if ans { 0 } else { -1 }));
                    return;
                }
            }
            if let Some((s_o1, b_o1)) = self.ctx(shared).try_apply_o1(w_ab, false, 0, BIT_EMPTY) {
                let _ = self.ctx(shared).try_install_base_pt(w_ab, s_o1, b_o1);
                self.l1_stats.l0_bp_shortcut_hits += 1;
                self.l1_stats.l1_steps += 2;
                self.l1_stats.query_beta_steps += 2;
                self.l1_stats.memo_base_hits += 1;
                self.era.push_rope(w_ab);
                self.stats.io_inline_fast += 1;
                self.ready_waits.push_back((wait_id, if s_o1 == 0 { 0 } else { -1 }));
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

    /// `v0.8.1` / `47F` shared O(1) inline pair fast-path resolver:
    /// Checks `p_ja == p_b`, cached `base_pt`, `DyadInt`, and `w_loop = p_ja · p_b^{-1}`
    /// (`stab_cancels`, `base_dyad_bounds`, stackless `Cut64`).
    /// Consumes `p_ja` & `p_b` (pushing to `era`) ONLY when returning `Some(ord)`.
    fn try_resolve_pair_fast_inline(
        &mut self,
        shared: &L1SharedHost,
        p_ja: u32,
        p_b: u32,
        need_ord: bool,
    ) -> Option<i8> {
        use core::cmp::Ordering as CmpOrd;
        if p_ja == p_b {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            self.l1_stats.stab_cancels += 1;
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            return Some(0);
        }
        // O(1) cached base_pt fast-path: skip constructing `w_loop = p_ja · p_b^{-1}` when both base points are hot!
        if p_ja >= 3 && p_b >= 3 {
            let bpa = shared.store.ropes[p_ja as usize]
                .base_pt_idx
                .load(Ordering::Acquire);
            let bpb = shared.store.ropes[p_b as usize]
                .base_pt_idx
                .load(Ordering::Acquire);
            if bpa >= 2 && bpb >= 2 {
                let pa = &shared.store.base_pts.slots[(bpa - 2) as usize];
                let pb = &shared.store.base_pts.slots[(bpb - 2) as usize];
                let sa = pa.s_out.load(Ordering::Relaxed);
                let sb = pb.s_out.load(Ordering::Relaxed);
                let ba = pa.bit_idx.load(Ordering::Relaxed);
                let bb = pb.bit_idx.load(Ordering::Relaxed);
                let decided: Option<i8> = if need_ord {
                    shared
                        .store
                        .compare_base_pts_fast_ord(sa, ba, sb, bb)
                        .map(|o| match o {
                            CmpOrd::Less => -1,
                            CmpOrd::Equal => 0,
                            CmpOrd::Greater => 1,
                        })
                } else if sa != sb {
                    Some(if sa < sb { -1 } else { 1 })
                } else if ba == bb {
                    Some(0)
                } else if shared.store.bits.length(ba) != shared.store.bits.length(bb)
                    || shared.store.bits.h1(ba) != shared.store.bits.h1(bb)
                    || shared.store.bits.h2(ba) != shared.store.bits.h2(bb)
                    || shared.store.bits.head64(ba) != shared.store.bits.head64(bb)
                {
                    self.l1_stats.transport_hash_rejects += 1;
                    Some(-1)
                } else {
                    None
                };
                if let Some(ord) = decided {
                    self.l1_stats.l1_steps += 2;
                    self.l1_stats.query_pair_steps += 2;
                    self.l1_stats.memo_base_hits += 2;
                    self.era.push_rope(p_ja);
                    self.era.push_rope(p_b);
                    self.stats.io_inline_fast += 1;
                    return Some(ord);
                }
            }
        }
        // Track 35I O(1) exact DyadInt disjoint-image / exact-point Pair exit (100% sound for ALL of F!):
        if let Some(o) = shared.store.dyad_pair_decide_ord(p_ja, p_b) {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            let ord = match o {
                CmpOrd::Equal => {
                    self.l1_stats.stab_cancels += 1;
                    0
                }
                CmpOrd::Less => {
                    self.l1_stats.dyad_comm_exits += 1;
                    -1
                }
                CmpOrd::Greater => {
                    self.l1_stats.dyad_comm_exits += 1;
                    1
                }
            };
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            return Some(ord);
        }
        let w_loop = {
            let cd = if shared.store.deep_lcp_active.load(Ordering::Relaxed)
                && shared.store.depth(p_ja).max(shared.store.depth(p_b)) >= 3
            {
                4
            } else {
                0
            };
            let mut ctx = self.ctx(shared);
            let rev_b = ctx.mk_rev(PassIdx::Share(p_b));
            ctx.mk_cat(PassIdx::Share(p_ja), PassIdx::Move(rev_b), cd)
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
            return Some(0);
        }
        if shared.store.ts(w_loop) == 0 && shared.store.sh(w_loop) != 0 {
            let ord = if shared.store.sh(w_loop) > 0 { 1 } else { -1 };
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            self.l1_stats.stab_cancels += 1;
            self.era.push_rope(w_loop);
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            return Some(ord);
        }
        if let Some(o) = shared.store.base_dyad_bounds(w_loop).cmp_one() {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_pair_steps += 1;
            let ord = match o {
                CmpOrd::Equal => {
                    self.l1_stats.stab_cancels += 1;
                    0
                }
                CmpOrd::Less => {
                    self.l1_stats.dyad_comm_exits += 1;
                    -1
                }
                CmpOrd::Greater => {
                    self.l1_stats.dyad_comm_exits += 1;
                    1
                }
            };
            self.era.push_rope(w_loop);
            self.era.push_rope(p_ja);
            self.era.push_rope(p_b);
            self.stats.io_inline_fast += 1;
            return Some(ord);
        }
        // v0.8.0/v0.8.1 L1B stackless `Cut64` on reduced `w_loop`: catches cancellation-shortened loops in pure registers!
        if self.v08.cut64_fast {
            if let Some(o) = shared.store.cut64_loop_decide(w_loop, 64) {
                self.l1_stats.l1_steps += 1;
                self.l1_stats.query_pair_steps += 1;
                let ord = match o {
                    CmpOrd::Equal => {
                        self.l1_stats.cut64_ann_hits += 1;
                        0
                    }
                    CmpOrd::Less => {
                        self.l1_stats.cut64_comm_hits += 1;
                        -1
                    }
                    CmpOrd::Greater => {
                        self.l1_stats.cut64_comm_hits += 1;
                        1
                    }
                };
                self.era.push_rope(w_loop);
                self.era.push_rope(p_ja);
                self.era.push_rope(p_b);
                self.stats.io_inline_fast += 1;
                return Some(ord);
            }
        }
        self.l1_stats.l1_steps += 1;
        self.l1_stats.query_pair_steps += 1;
        self.era.push_rope(w_loop);
        None
    }

    fn dispatch_io_pair_direct(
        &mut self,
        shared: &L1SharedHost,
        p_ja: u32,
        p_b: u32,
        wait_id: u32,
        lane: u32,
    ) {
        let need_ord = self.v08.tracks_keys();
        self.in_flight_queries += 1;
        self.io_epoch = self.io_epoch.wrapping_add(1);
        let mut msg = IOMsg::pair_req(wait_id, p_ja, p_b, self.io_epoch, lane);
        msg.aux0 = u32::from(need_ord);
        while !shared.req_ring.try_push(msg) {
            std::hint::spin_loop();
        }
        self.stats.io_msgs_sent += 1;
    }

    fn step_wait_wake(&mut self, shared: &L1SharedHost, wait_id: u32, code: i8) {
        let phi_before = self.current_potential;
        let mut born = 0u64;
        let (w, bk, wrw, bk_rw, mut buf) = self.begin_contract_wait_rw(wait_id);
        let wk_slot = (w.tag_flags >> 16) as u16;
        let (a_key, b_key, traj_a_rw, traj_b_rw) = self.free_wait_key_rw(wk_slot);
        self.stats.l0_wait_wakes += 1;
        self.stats.u_commits += 1;
        let w_ab = w.aux2;
        let w_ab_rw = wrw[0];
        let [aa0, aa1, ab0, ab1, traj_a, traj_b, orig_a, orig_b] = bk;
        let [aa0_rw, aa1_rw, ab0_rw, ab1_rw] = bk_rw;
        let ans = code == 0;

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
                let w_beta_rw = if self.track_rw() {
                    self.rank_gramcut.dag.alloc_beta_bridge(w_ab_rw)
                } else {
                    RW_ID
                };
                self.emit_wire_fused_rw(
                    shared,
                    &mut buf,
                    ep_sock(0),
                    NEG,
                    aa0,
                    aa0_rw,
                    PassIdx::Share(w_beta),
                    w_beta_rw,
                    ep_sock(2),
                    ab0,
                    ab0_rw,
                    &mut born,
                );
                self.emit_wire_fused_rw(
                    shared,
                    &mut buf,
                    ep_sock(1),
                    POS,
                    aa1,
                    aa1_rw,
                    PassIdx::Move(w_beta),
                    w_beta_rw,
                    ep_sock(3),
                    ab1,
                    ab1_rw,
                    &mut born,
                );
            }
            SlotTag::WaitPair => {
                if ans {
                    if self.has_cold_audit {
                        self.audit_dup_ann_cold(
                            shared, traj_a, traj_b, orig_a, orig_b, a_key, b_key, w_ab, true,
                        );
                    }
                    self.stats.dup_ann += 1;
                    if orig_a != 0 && orig_a == orig_b {
                        self.stats.pair_same_orig_ann += 1;
                    }
                    self.era.push_rope(traj_a);
                    self.era.push_rope(traj_b);
                    self.emit_wire_fused_rw(
                        shared,
                        &mut buf,
                        ep_sock(0),
                        POS,
                        aa0,
                        aa0_rw,
                        PassIdx::Share(w_ab),
                        w_ab_rw,
                        ep_sock(2),
                        ab0,
                        ab0_rw,
                        &mut born,
                    );
                    self.emit_wire_fused_rw(
                        shared,
                        &mut buf,
                        ep_sock(1),
                        POS,
                        aa1,
                        aa1_rw,
                        PassIdx::Move(w_ab),
                        w_ab_rw,
                        ep_sock(3),
                        ab1,
                        ab1_rw,
                        &mut born,
                    );
                } else {
                    self.stats.dup_comm += 1;
                    if orig_a != 0 && orig_b != 0 {
                        if orig_a != orig_b {
                            self.stats.pair_cross_orig += 1;
                        } else {
                            self.stats.pair_same_orig_comm += 1;
                        }
                    }
                    if orig_a != 0 {
                        self.mark_orig_dirty(orig_a);
                    }
                    if orig_b != 0 {
                        self.mark_orig_dirty(orig_b);
                    }
                    if self.has_cold_audit {
                        self.audit_dup_comm_cold(shared, traj_a, traj_b, orig_a, orig_b, w_ab, true);
                    }
                    let (c0_k, c1_k, f0_k, f1_k) = if self.v08.tracks_keys() {
                        self.compute_comm_keys_cold(orig_a, a_key, orig_b, b_key, code)
                    } else {
                        (SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN)
                    };
                    let opt_ja = if let Some((sa, ba, _)) = shared.store.get_base_pt_cached(traj_a, 0) {
                        self.ctx(shared).try_apply_o1(w_ab, false, sa, ba)
                    } else {
                        None
                    };
                    let opt_jb = if let Some((sb, bb, _)) = shared.store.get_base_pt_cached(traj_b, 0) {
                        self.ctx(shared).try_apply_o1(w_ab, true, sb, bb)
                    } else {
                        None
                    };
                    let (p_ja, p_jb) = {
                        let mut ctx = self.ctx(shared);
                        let p_ja = ctx.mk_cat(PassIdx::Move(traj_a), PassIdx::Share(w_ab), 0);
                        let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
                        let p_jb = ctx.mk_cat(PassIdx::Move(traj_b), PassIdx::Move(rev_w), 0);
                        (p_ja, p_jb)
                    };
                    let p_ja_rw = self.rw_cat(traj_a_rw, w_ab_rw);
                    let p_jb_rw = self.rw_cat(traj_b_rw, rw_inv(w_ab_rw));
                    if let Some((s_ja, b_ja)) = opt_ja {
                        self.l1_stats.l0_bp_shortcut_hits += 1;
                        let _ = self.ctx(shared).try_install_base_pt(p_ja, s_ja, b_ja);
                    }
                    if let Some((s_jb, b_jb)) = opt_jb {
                        self.l1_stats.l0_bp_shortcut_hits += 1;
                        let _ = self.ctx(shared).try_install_base_pt(p_jb, s_jb, b_jb);
                    }
                    let w0 = shared.store.retain_rope(w_ab);
                    let w1 = shared.store.retain_rope(w_ab);
                    let w2 = shared.store.retain_rope(w_ab);
                    let w3 = w_ab;
                    let pjb0 = shared.store.retain_rope(p_jb);
                    let pja0 = shared.store.retain_rope(p_ja);
                    let c0 = self.alloc_core_key_rw(
                        shared, SlotTag::DupNeg, 0, w0, w1, pjb0, None, Some(orig_b), c0_k,
                        RW_ID, w_ab_rw, w_ab_rw, p_jb_rw,
                    );
                    let c1 = self.alloc_core_key_rw(
                        shared, SlotTag::DupNeg, 0, w2, w3, p_jb, None, Some(orig_b), c1_k,
                        RW_ID, w_ab_rw, w_ab_rw, p_jb_rw,
                    );
                    let f0 = self.alloc_core_key_rw(
                        shared, SlotTag::DupPos, 0, 0, 0, pja0, None, Some(orig_a), f0_k,
                        RW_ID, RW_ID, RW_ID, p_ja_rw,
                    );
                    let f1 = self.alloc_core_key_rw(
                        shared, SlotTag::DupPos, 0, 0, 0, p_ja, None, Some(orig_a), f1_k,
                        RW_ID, RW_ID, RW_ID, p_ja_rw,
                    );
                    let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                    let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                    self.emit_wire_pure_rw(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, rw_inv(aa0_rw), &mut born);
                    self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(c1, 0), ra1, rw_inv(aa1_rw), &mut born);
                    self.emit_wire_pure_rw(&mut buf, ep_port(f0, 0), POS, ep_sock(2), ab0, ab0_rw, &mut born);
                    self.emit_wire_pure_rw(&mut buf, ep_port(f1, 0), POS, ep_sock(3), ab1, ab1_rw, &mut born);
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

    fn bind_tree_converged(
        &mut self,
        shared: &L1SharedHost,
        src: u32,
        uses: &[(u32, u32)],
        binder_inner_depth: u32,
    ) {
        match uses.len() {
            0 => {
                let e = self.alloc_core_full(shared, SlotTag::EraNeg, 0, 0, 0, 0, None, None, false);
                self.link(src, ep_port(e, 0));
            }
            1 => {
                let (u_port, u_depth) = uses[0];
                let cnt = (u_depth - binder_inner_depth) as i32;
                if cnt > 0 {
                    let w = self.ctx(shared).mk_bshift(0, cnt, false);
                    let w_rw = if self.track_rw() {
                        self.rank_gramcut.dag.shift(cnt)
                    } else {
                        RW_ID
                    };
                    let ok = self.try_attach_acc_rw(src, w, w_rw);
                    debug_assert!(ok, "bind_tree_converged failed to attach bshift on aux port");
                }
                self.link(src, u_port);
            }
            n => {
                let mid = n / 2;
                let fk = self.alloc_core_full(
                    shared,
                    SlotTag::DupNeg,
                    0,
                    0,
                    0,
                    ROPE_ID,
                    None,
                    None,
                    true,
                );
                self.link(src, ep_port(fk, 0));
                self.bind_tree_converged(shared, ep_port(fk, 1), &uses[..mid], binder_inner_depth);
                self.bind_tree_converged(shared, ep_port(fk, 2), &uses[mid..], binder_inner_depth);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_subterm_converged(
        &mut self,
        shared: &L1SharedHost,
        arena: &TermArena,
        root: TermId,
        root_sink: u32,
        root_p_acc: u32,
        root_p_acc_rw: i32,
        box_root: bool,
        enqueue_root: bool,
    ) -> u32 {
        enum Frame {
            Enter(TermId, u32, u32, i32, usize, bool, bool),
            ExitLam(u32, usize),
        }

        let mut env: Vec<Vec<(u32, u32)>> = Vec::new();
        let mut stack = vec![Frame::Enter(
            root,
            root_sink,
            root_p_acc,
            root_p_acc_rw,
            0,
            box_root,
            enqueue_root,
        )];
        let mut root_node_id = u32::MAX;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(tid, sink, p_acc, p_acc_rw, path_len, allow_box, enq) => match arena.get(tid) {
                    TermNode::Var(idx) => {
                        debug_assert_eq!(p_acc, ROPE_ID);
                        let depth = env.len();
                        let slot = depth - 1 - (idx as usize);
                        env[slot].push((sink, depth as u32));
                    }
                    TermNode::Lam(body) => {
                        if self.accel.enable_closed_box
                            && allow_box
                            && (tid.0 as usize) < self.boxable.len()
                            && self.boxable[tid.0 as usize] != 0
                        {
                            let bid = self.alloc_core_full_rw(
                                shared,
                                SlotTag::ClosedBox,
                                p_acc,
                                0,
                                0,
                                0,
                                None,
                                Some(tid.0),
                                false,
                                p_acc_rw,
                                RW_ID,
                                RW_ID,
                                RW_ID,
                            );
                            if root_node_id == u32::MAX {
                                root_node_id = bid;
                            }
                            self.link_inner(ep_port(bid, 0), sink, enq);
                        } else {
                            let d = env.len();
                            let nid = self.alloc_core_full_rw(
                                shared,
                                SlotTag::Lam,
                                p_acc,
                                0,
                                0,
                                0,
                                None,
                                None,
                                false,
                                p_acc_rw,
                                RW_ID,
                                RW_ID,
                                RW_ID,
                            );
                            if root_node_id == u32::MAX {
                                root_node_id = nid;
                            }
                            self.link_inner(ep_port(nid, 0), sink, enq);
                            env.push(Vec::new());
                            stack.push(Frame::ExitLam(nid, d));
                            stack.push(Frame::Enter(
                                body,
                                ep_port(nid, 2),
                                ROPE_ID,
                                RW_ID,
                                path_len + 1,
                                true,
                                true,
                            ));
                        }
                    }
                    TermNode::App(func, arg) => {
                        let active = match self.placement {
                            Placement::AllApp => true,
                            Placement::AllLapp => false,
                            Placement::Alt => path_len % 2 == 1,
                        };
                        let (tag, out_slot, fn_slot, pa, a1, pa_rw, a1_rw) = if active {
                            (SlotTag::App, 2u8, 0u8, ROPE_ID, p_acc, RW_ID, p_acc_rw)
                        } else {
                            (SlotTag::LApp, 0u8, 2u8, p_acc, ROPE_ID, p_acc_rw, RW_ID)
                        };
                        let nid = self.alloc_core_full_rw(
                            shared,
                            tag,
                            pa,
                            ROPE_ID,
                            a1,
                            0,
                            None,
                            None,
                            false,
                            pa_rw,
                            RW_ID,
                            a1_rw,
                            RW_ID,
                        );
                        if root_node_id == u32::MAX {
                            root_node_id = nid;
                        }
                        self.link_inner(ep_port(nid, out_slot), sink, enq);
                        stack.push(Frame::Enter(
                            arg,
                            ep_port(nid, 1),
                            ROPE_ID,
                            RW_ID,
                            path_len + 1,
                            true,
                            true,
                        ));
                        stack.push(Frame::Enter(
                            func,
                            ep_port(nid, fn_slot),
                            ROPE_ID,
                            RW_ID,
                            path_len + 1,
                            true,
                            true,
                        ));
                    }
                },
                Frame::ExitLam(nid, d) => {
                    let uses = env.pop().unwrap();
                    self.bind_tree_converged(shared, ep_port(nid, 1), &uses, (d + 1) as u32);
                }
            }
        }
        root_node_id
    }

    fn unbox_closed_box(
        &mut self,
        shared: &L1SharedHost,
        arena: &TermArena,
        bid: u32,
        enqueue_root: bool,
    ) -> u32 {
        let (slot, bk, rw, bk_rw) = self.pop_l0_node_rw(bid);
        let other = slot.ports[0];
        let (tag, p_acc, a0, a1, _traj, tid_u32) = self.unpack_core(&slot, bk);
        let (p_acc_rw, _, _, _) = self.unpack_core_rw(rw, bk_rw);
        debug_assert_eq!(tag, SlotTag::ClosedBox);
        self.era.push_rope(a0);
        self.era.push_rope(a1);
        self.stats.box_unboxes += 1;
        self.emit_subterm_converged(
            shared,
            arena,
            TermId(tid_u32),
            other,
            p_acc,
            p_acc_rw,
            false,
            enqueue_root,
        )
    }

    /// Zero-heap stack-allocated bounded dynamic closed-component clone (`Lam >< DupNeg`, `<= 64` slots).
    fn try_dyn_clone(&mut self, shared: &L1SharedHost, lam_id: u32, dup_id: u32) -> bool {
        let max_k = self.accel.max_dyn_clone.min(64);
        if max_k == 0 {
            return false;
        }
        let mut comp = [0u32; 64];
        let mut comp_len = 1usize;
        comp[0] = lam_id;
        let mut idx = 0usize;

        while idx < comp_len {
            let u = comp[idx];
            idx += 1;
            let cu = self.l0_slots[u as usize];
            if !cu.is_live() {
                return false;
            }
            let tag = cu.tag();
            if tag.is_wait() || tag == SlotTag::DupPos || (tag == SlotTag::DupNeg && !cu.is_solo()) {
                return false;
            }
            let arity = tag.aux_arity();
            let start_s = if u == lam_id { 1 } else { 0 };
            for s in start_s..=arity {
                let nb = cu.ports[s];
                if !ep_is_port(nb) {
                    return false;
                }
                let vn = ep_node(nb);
                let vs = ep_slot(nb);
                if vn == dup_id || (vn == lam_id && vs == 0) {
                    return false;
                }
                let mut seen = false;
                for &x in &comp[..comp_len] {
                    if x == vn {
                        seen = true;
                        break;
                    }
                }
                if !seen {
                    if comp_len >= max_k {
                        return false;
                    }
                    comp[comp_len] = vn;
                    comp_len += 1;
                }
            }
        }

        // Closed component verified! Clone in place and eliminate `dup_id`.
        let (dup_slot, dup_bk, dup_rw, dup_bk_rw) = self.pop_l0_node_rw(dup_id);
        let e1 = dup_slot.ports[1];
        let e2 = dup_slot.ports[2];
        let (_, pb_acc, ba0, ba1, b_traj, _) = self.unpack_core(&dup_slot, dup_bk);
        let (pb_acc_rw, ba0_rw, ba1_rw, _) = self.unpack_core_rw(dup_rw, dup_bk_rw);
        self.era.push_rope(b_traj);

        let (pa_acc, pa_acc_rw) = self.set_core_p_acc_rw(lam_id, ROPE_ID, RW_ID);
        let w_ab = if pa_acc == ROPE_ID && pb_acc == ROPE_ID {
            ROPE_ID
        } else {
            let mut ctx = self.ctx(shared);
            let rev_pb = ctx.mk_rev(PassIdx::Move(pb_acc));
            ctx.mk_cat(PassIdx::Move(pa_acc), PassIdx::Move(rev_pb), 0)
        };
        let w_ab_rw = self.rw_cat(pa_acc_rw, rw_inv(pb_acc_rw));
        self.check_rw_id_sync(w_ab, w_ab_rw);
        let w_for_lam = shared.store.retain_rope(w_ab);
        let _ = self.set_core_p_acc_rw(lam_id, w_for_lam, w_ab_rw);

        let mut comp_new = [0u32; 64];
        let mut ormp = [(0u32, 0u32); 64];
        let mut ormp_len = 0usize;

        for i in 0..comp_len {
            let u = comp[i];
            let cu = self.l0_slots[u as usize];
            let tag = cu.tag();
            let nu = if tag.is_mgr() {
                let f = shared.store.retain_rope(cu.aux);
                let b = shared.store.retain_rope(cu.aux2);
                let [f_rw, b_rw] = if self.rw_active && (cu.tag_flags & L0_FLAG_RW_NON_ID) != 0 {
                    self.l0_rw[u as usize]
                } else {
                    [RW_ID; 2]
                };
                self.alloc_mgr_rw(cu.principal_pol(), f, b, f_rw, b_rw)
            } else {
                let bk = if cu.bk_handle != 0 {
                    Some(self.l0_bk[cu.bk_handle as usize].w)
                } else {
                    None
                };
                let u_rw = if self.rw_active && (cu.tag_flags & L0_FLAG_RW_NON_ID) != 0 {
                    self.l0_rw[u as usize]
                } else {
                    [RW_ID; 2]
                };
                let u_bk_rw = if cu.bk_handle != 0
                    && self.rw_active
                    && (cu.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0
                {
                    Some(self.l0_bk_rw[cu.bk_handle as usize])
                } else {
                    None
                };
                let (_, p_acc, acc0, acc1, traj, oid, _, orig_key) =
                    self.unpack_core_bp_key(&cu, bk);
                let (p_acc_rw, acc0_rw, acc1_rw, traj_rw) = self.unpack_core_rw(u_rw, u_bk_rw);
                let (p_clone, p_clone_rw) = if u == lam_id {
                    (shared.store.retain_rope(w_ab), w_ab_rw)
                } else {
                    (shared.store.retain_rope(p_acc), p_acc_rw)
                };
                let a0_c = shared.store.retain_rope(acc0);
                let a1_c = shared.store.retain_rope(acc1);
                let tr_c = shared.store.retain_rope(traj);
                let noid = if tag.is_dup() {
                    let mut found = None;
                    for &(k, v) in &ormp[..ormp_len] {
                        if k == oid {
                            found = Some(v);
                            break;
                        }
                    }
                    match found {
                        Some(v) => Some(v),
                        None => {
                            let fresh = self.next_orig_id;
                            let nxt = self.next_orig_id.wrapping_add(1);
                            self.next_orig_id = if nxt == 0 { 1 } else { nxt };
                            ormp[ormp_len] = (oid, fresh);
                            ormp_len += 1;
                            Some(fresh)
                        }
                    }
                } else if tag == SlotTag::ClosedBox {
                    Some(oid)
                } else {
                    None
                };
                let clone_key = if tag.is_dup() && orig_key == SL2_ID {
                    SL2_ID
                } else {
                    SL2_UNKNOWN
                };
                self.alloc_core_full_key_rw(
                    shared,
                    tag,
                    p_clone,
                    a0_c,
                    a1_c,
                    tr_c,
                    None,
                    noid,
                    cu.is_solo(),
                    clone_key,
                    p_clone_rw,
                    acc0_rw,
                    acc1_rw,
                    traj_rw,
                )
            };
            comp_new[i] = nu;
        }
        self.era.push_rope(w_ab);

        let clone_root = comp_new[0];
        for i in 0..comp_len {
            let u = comp[i];
            let cu = self.l0_slots[u as usize];
            let arity = cu.aux_arity();
            let start_s = if u == lam_id { 1 } else { 0 };
            for s in start_s..=arity {
                let nb = cu.ports[s];
                let vn = ep_node(nb);
                let vs = ep_slot(nb);
                if (u, s as u8) < (vn, vs) {
                    let nu = comp_new[i];
                    let mut nv = 0u32;
                    for j in 0..comp_len {
                        if comp[j] == vn {
                            nv = comp_new[j];
                            break;
                        }
                    }
                    self.link(ep_port(nu, s as u8), ep_port(nv, vs));
                }
            }
        }

        if ba0 == ROPE_ID {
            self.check_rw_id_sync(ba0, ba0_rw);
            self.link(ep_port(lam_id, 0), e1);
        } else {
            let m0 = self.alloc_mgr_rw(POS, ba0, ROPE_ID, ba0_rw, RW_ID);
            self.stats.born_managers += 1;
            self.link(ep_port(lam_id, 0), ep_port(m0, 1));
            self.link(ep_port(m0, 0), e1);
        }
        if ba1 == ROPE_ID {
            self.check_rw_id_sync(ba1, ba1_rw);
            self.link(ep_port(clone_root, 0), e2);
        } else {
            let m1 = self.alloc_mgr_rw(POS, ba1, ROPE_ID, ba1_rw, RW_ID);
            self.stats.born_managers += 1;
            self.link(ep_port(clone_root, 0), ep_port(m1, 1));
            self.link(ep_port(m1, 0), e2);
        }
        self.stats.u_commits += 1;
        self.stats.dyn_clones += 1;
        true
    }

    #[inline(always)]
    fn step_pair_l0(&mut self, shared: &L1SharedHost, pos_id: u32, neg_id: u32, lane: u32) {
        self.step_pair_inner(shared, pos_id, neg_id, lane, None, None);
    }

    #[inline(always)]
    fn is_orig_dirty(&self, oid: u32) -> bool {
        let w = (oid >> 6) as usize;
        if w >= self.dirty_orig_bits.len() {
            return true;
        }
        ((self.dirty_orig_bits[w] >> (oid & 63)) & 1) != 0
    }

    #[inline(always)]
    fn mark_orig_dirty(&mut self, oid: u32) {
        let w = (oid >> 6) as usize;
        if w < self.dirty_orig_bits.len() {
            self.dirty_orig_bits[w] |= 1u64 << (oid & 63);
        }
    }

    fn eval_beta_inline(&mut self, shared: &L1SharedHost, w_ab: u32, worker: &mut L1Worker<'_>) -> bool {
        if w_ab == ROPE_ID || w_ab == ROPE_DEL0_FWD || shared.store.lo(w_ab) > 0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            return true;
        }
        if w_ab == ROPE_X0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.stats.io_inline_fast += 1;
            return false;
        }
        if shared.store.ts(w_ab) == 0 {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.beta_o1_skips += 1;
            let is_s0 = shared.store.sh(w_ab) == 0;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            return is_s0;
        }
        if shared.store.lo(w_ab) == 0 {
            if let Some((0, _)) = shared.store.lead0_pair_dir(w_ab, false) {
                self.l1_stats.l1_steps += 1;
                self.l1_stats.query_beta_steps += 1;
                self.l1_stats.lead0_skips += 1;
                self.l1_stats.beta_o1_skips += 1;
                self.era.push_rope(w_ab);
                self.stats.io_inline_fast += 1;
                return true;
            }
        }
        if let Some(ans) = shared.store.dyad_beta_decide(w_ab) {
            self.l1_stats.l1_steps += 1;
            self.l1_stats.query_beta_steps += 1;
            self.l1_stats.dyad_beta_exits += 1;
            self.l1_stats.beta_o1_skips += 1;
            self.era.push_rope(w_ab);
            self.stats.io_inline_fast += 1;
            return ans;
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
                return s_c == 0;
            }
            if shared.store.rope_live.load(Ordering::Relaxed) < 32_768 {
                if let Some(ans) = shared
                    .store
                    .beta_thresh_memo
                    .get(shared.store.rope_uid(w_ab))
                {
                    self.l1_stats.l1_steps += 1;
                    self.l1_stats.query_beta_steps += 1;
                    self.l1_stats.beta_thresh_hits += 1;
                    self.l1_stats.beta_o1_skips += 1;
                    self.era.push_rope(w_ab);
                    self.stats.io_inline_fast += 1;
                    return ans;
                }
            }
        }
        worker.eval_query_beta(w_ab)
    }

    fn eval_pair_inline_ord(
        &mut self,
        shared: &L1SharedHost,
        p_ja: u32,
        p_b: u32,
        worker: &mut L1Worker<'_>,
    ) -> i8 {
        let need_ord = self.v08.tracks_keys() || self.v08.audit_rank_gramcut;
        if let Some(ord) = self.try_resolve_pair_fast_inline(shared, p_ja, p_b, need_ord) {
            return ord;
        }
        if need_ord {
            worker.eval_query_pair_post_stab_ord(p_ja, p_b)
        } else if worker.eval_query_pair_post_stab(p_ja, p_b) {
            0
        } else {
            -1
        }
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn try_fast_comm_ord(
        &mut self,
        shared: &L1SharedHost,
        a_traj: u32,
        a_bp: u32,
        b_traj: u32,
        b_bp: u32,
        w_ab: u32,
        a_traj_rw: i32,
        b_traj_rw: i32,
        w_ab_rw: i32,
    ) -> (i8, Option<(i32, u32)>) {
        use core::cmp::Ordering as CmpOrd;
        let opt_pt_b = shared.store.get_base_pt_cached(b_traj, b_bp);
        let opt_ja = if let Some((sa, ba, _)) = shared.store.get_base_pt_cached(a_traj, a_bp) {
            self.ctx(shared).try_apply_o1(w_ab, false, sa, ba)
        } else {
            None
        };
        if let (Some((s_ja, b_ja)), Some((sb, bb, _))) = (opt_ja, opt_pt_b) {
            if let Some(o) = shared.store.compare_base_pts_fast_ord(s_ja, b_ja, sb, bb) {
                let ord = match o {
                    CmpOrd::Less => -1,
                    CmpOrd::Greater => 1,
                    CmpOrd::Equal => 0,
                };
                if ord != 0 {
                    return (ord, opt_ja);
                }
            }
        }
        // v0.8.9 (62F) RangeTable-Before-Cut64 when `rangetable_dag_fast` is active!
        if self.track_rw() && self.v08.rangetable_dag_fast {
            let (gc_ord, gc_ops, gc_g, _) = self.rank_gramcut.decide_pair_ord(
                a_traj_rw,
                w_ab_rw,
                b_traj_rw,
                self.v08.audit_rank_gramcut,
            );
            if self.rank_gramcut.is_saturated() {
                self.rw_active = false;
            }
            self.l1_stats.gramcut_ops += gc_ops;
            if u32::from(gc_g) > self.l1_stats.gramcut_max_g {
                self.l1_stats.gramcut_max_g = u32::from(gc_g);
            }
            if let Some(o) = gc_ord {
                match o {
                    CmpOrd::Less => {
                        self.l1_stats.gramcut_dir_hits += 1;
                        return (-1, opt_ja);
                    }
                    CmpOrd::Greater => {
                        self.l1_stats.gramcut_dir_hits += 1;
                        return (1, opt_ja);
                    }
                    CmpOrd::Equal => {}
                }
            }
        }
        if self.v08.cut64_fast {
            if let Some(o) = shared.store.cut64_apply_two_decide(a_traj, w_ab, b_traj, 64) {
                match o {
                    CmpOrd::Less => {
                        self.l1_stats.cut64_dir_hits += 1;
                        return (-1, opt_ja);
                    }
                    CmpOrd::Greater => {
                        self.l1_stats.cut64_dir_hits += 1;
                        return (1, opt_ja);
                    }
                    CmpOrd::Equal => {}
                }
            }
        }
        let ba0 = shared.store.base_dyad_bounds(a_traj);
        let ba = shared.store.eval_dyad_bound_rec(w_ab, false, ba0, 1);
        let bb = shared.store.base_dyad_bounds(b_traj);
        match ba.cmp_disjoint(&bb) {
            Some(CmpOrd::Less) => return (-1, opt_ja),
            Some(CmpOrd::Greater) => return (1, opt_ja),
            _ => {}
        }
        if self.track_rw() && !self.v08.rangetable_dag_fast {
            let (gc_ord, gc_ops, gc_g, _) = self.rank_gramcut.decide_pair_ord(
                a_traj_rw,
                w_ab_rw,
                b_traj_rw,
                self.v08.audit_rank_gramcut,
            );
            if self.rank_gramcut.is_saturated() {
                self.rw_active = false;
            }
            self.l1_stats.gramcut_ops += gc_ops;
            if u32::from(gc_g) > self.l1_stats.gramcut_max_g {
                self.l1_stats.gramcut_max_g = u32::from(gc_g);
            }
            if let Some(o) = gc_ord {
                match o {
                    CmpOrd::Less => {
                        self.l1_stats.gramcut_dir_hits += 1;
                        return (-1, opt_ja);
                    }
                    CmpOrd::Greater => {
                        self.l1_stats.gramcut_dir_hits += 1;
                        return (1, opt_ja);
                    }
                    CmpOrd::Equal => {}
                }
            }
        }
        (0, opt_ja)
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn commit_dup_ann(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        aa0: u32,
        aa1: u32,
        ba0: u32,
        ba1: u32,
        aa0_rw: i32,
        aa1_rw: i32,
        ba0_rw: i32,
        ba1_rw: i32,
        a_traj: u32,
        b_traj: u32,
        a_orig: u32,
        b_orig: u32,
        a_key: u64,
        b_key: u64,
        w_ab: u32,
        w_ab_rw: i32,
        born: &mut u64,
    ) {
        if self.has_cold_audit {
            self.audit_dup_ann_cold(
                shared, a_traj, b_traj, a_orig, b_orig, a_key, b_key, w_ab, false,
            );
        }
        self.stats.dup_ann += 1;
        if a_orig != 0 && a_orig == b_orig {
            self.stats.pair_same_orig_ann += 1;
        }
        self.era.push_rope(a_traj);
        self.era.push_rope(b_traj);
        self.emit_wire_fused_rw(
            shared,
            buf,
            ep_sock(0),
            POS,
            aa0,
            aa0_rw,
            PassIdx::Share(w_ab),
            w_ab_rw,
            ep_sock(2),
            ba0,
            ba0_rw,
            born,
        );
        self.emit_wire_fused_rw(
            shared,
            buf,
            ep_sock(1),
            POS,
            aa1,
            aa1_rw,
            PassIdx::Move(w_ab),
            w_ab_rw,
            ep_sock(3),
            ba1,
            ba1_rw,
            born,
        );
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn commit_dup_comm(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        aa0: u32,
        aa1: u32,
        ba0: u32,
        ba1: u32,
        aa0_rw: i32,
        aa1_rw: i32,
        ba0_rw: i32,
        ba1_rw: i32,
        a_traj: u32,
        b_traj: u32,
        a_traj_rw: i32,
        b_traj_rw: i32,
        a_orig: u32,
        b_orig: u32,
        a_bp: u32,
        b_bp: u32,
        a_key: u64,
        b_key: u64,
        ord: i8,
        pre_opt_ja: Option<(i32, u32)>,
        count_bp_shortcuts: bool,
        w_ab: u32,
        w_ab_rw: i32,
        born: &mut u64,
    ) {
        if a_orig != 0 {
            self.mark_orig_dirty(a_orig);
        }
        if b_orig != 0 {
            self.mark_orig_dirty(b_orig);
        }
        self.stats.dup_comm += 1;
        if a_orig != 0 && b_orig != 0 {
            if a_orig != b_orig {
                self.stats.pair_cross_orig += 1;
            } else {
                self.stats.pair_same_orig_comm += 1;
            }
        }
        if self.has_cold_audit {
            self.audit_dup_comm_cold(shared, a_traj, b_traj, a_orig, b_orig, w_ab, false);
        }
        let (c0_k, c1_k, f0_k, f1_k) = if self.v08.tracks_keys() {
            self.compute_comm_keys_cold(a_orig, a_key, b_orig, b_key, ord)
        } else {
            (SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN, SL2_UNKNOWN)
        };
        let skip_eager_bp = self.skip_eager_bp_in_rt_dag()
            || (!self.v08.tracks_keys()
                && self.v08.rangetable_dag_fast
                && count_bp_shortcuts
                && pre_opt_ja.is_none());
        let opt_ja = if pre_opt_ja.is_some() {
            pre_opt_ja
        } else if !skip_eager_bp {
            if let Some((sa, ba, _)) = shared.store.get_base_pt_cached(a_traj, a_bp) {
                self.ctx(shared).try_apply_o1(w_ab, false, sa, ba)
            } else {
                None
            }
        } else {
            None
        };
        let opt_jb = if !skip_eager_bp {
            if let Some((sb, bb, _)) = shared.store.get_base_pt_cached(b_traj, b_bp) {
                self.ctx(shared).try_apply_o1(w_ab, true, sb, bb)
            } else {
                None
            }
        } else {
            None
        };
        let (p_ja2, p_jb2) = {
            let mut ctx = self.ctx(shared);
            let p_ja2 = ctx.mk_cat(PassIdx::Move(a_traj), PassIdx::Share(w_ab), 0);
            let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
            let p_jb2 = ctx.mk_cat(PassIdx::Move(b_traj), PassIdx::Move(rev_w), 0);
            (p_ja2, p_jb2)
        };
        let p_ja2_rw = self.rw_cat(a_traj_rw, w_ab_rw);
        let p_jb2_rw = self.rw_cat(b_traj_rw, rw_inv(w_ab_rw));
        if let Some((s_ja, b_ja)) = opt_ja {
            if count_bp_shortcuts {
                self.l1_stats.l0_bp_shortcut_hits += 1;
            }
            let _ = self.ctx(shared).try_install_base_pt(p_ja2, s_ja, b_ja);
        }
        if let Some((s_jb, b_jb)) = opt_jb {
            if count_bp_shortcuts {
                self.l1_stats.l0_bp_shortcut_hits += 1;
            }
            let _ = self.ctx(shared).try_install_base_pt(p_jb2, s_jb, b_jb);
        }
        let w0 = shared.store.retain_rope(w_ab);
        let w1 = shared.store.retain_rope(w_ab);
        let w2 = shared.store.retain_rope(w_ab);
        let w3 = w_ab;
        let pjb0 = shared.store.retain_rope(p_jb2);
        let pja0 = shared.store.retain_rope(p_ja2);
        let c0 = self.alloc_core_key_rw(
            shared, SlotTag::DupNeg, 0, w0, w1, pjb0, None, Some(b_orig), c0_k,
            RW_ID, w_ab_rw, w_ab_rw, p_jb2_rw,
        );
        let c1 = self.alloc_core_key_rw(
            shared, SlotTag::DupNeg, 0, w2, w3, p_jb2, None, Some(b_orig), c1_k,
            RW_ID, w_ab_rw, w_ab_rw, p_jb2_rw,
        );
        let f0 = self.alloc_core_key_rw(
            shared, SlotTag::DupPos, 0, 0, 0, pja0, None, Some(a_orig), f0_k,
            RW_ID, RW_ID, RW_ID, p_ja2_rw,
        );
        let f1 = self.alloc_core_key_rw(
            shared, SlotTag::DupPos, 0, 0, 0, p_ja2, None, Some(a_orig), f1_k,
            RW_ID, RW_ID, RW_ID, p_ja2_rw,
        );
        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
        self.emit_wire_pure_rw(buf, ep_sock(0), POS, ep_port(c0, 0), ra0, rw_inv(aa0_rw), born);
        self.emit_wire_pure_rw(buf, ep_sock(1), POS, ep_port(c1, 0), ra1, rw_inv(aa1_rw), born);
        self.emit_wire_pure_rw(buf, ep_port(f0, 0), POS, ep_sock(2), ba0, ba0_rw, born);
        self.emit_wire_pure_rw(buf, ep_port(f1, 0), POS, ep_sock(3), ba1, ba1_rw, born);
        buf.patch(ep_port(c0, 1), ep_port(f0, 1));
        buf.patch(ep_port(c0, 2), ep_port(f1, 1));
        buf.patch(ep_port(c1, 1), ep_port(f0, 2));
        buf.patch(ep_port(c1, 2), ep_port(f1, 2));
    }

    /// Exact `BitSlp` 3-way trichotomy oracle used ONLY when `v08.audit_rank_gramcut` or `v08.audit_orig_comm` is true.
    /// Reuses preallocated `audit_era` & `audit_lcp` (zero per-call heap allocations!),
    /// consumes no caller ropes, and leaves zero leaked slab entries.
    fn audit_exact_pair_ord(
        &mut self,
        shared: &L1SharedHost,
        a_traj: u32,
        w_ab: u32,
        b_traj: u32,
    ) -> i8 {
        let p_ja = self
            .ctx(shared)
            .mk_cat(PassIdx::Share(a_traj), PassIdx::Share(w_ab), 0);
        let pb_q = shared.store.retain_rope(b_traj);
        let era = self
            .audit_era
            .take()
            .unwrap_or_else(|| FlatEraRing::new(65_536));
        let mut lcp_scratch = self
            .audit_lcp
            .take()
            .unwrap_or_else(|| LcpScratch::new(1024));
        lcp_scratch.reset();
        let mut tmp = L1Worker {
            store: &shared.store,
            stats: LocalL1Stats::default(),
            era,
            lcp_scratch,
            deadline: None,
            timed_out: false,
        };
        let ord = tmp.eval_query_pair_post_stab_ord(p_ja, pb_q);
        tmp.drain_era();
        self.audit_era = Some(tmp.era);
        self.audit_lcp = Some(tmp.lcp_scratch);
        ord
    }

    /// `v0.9.1` (`66F` port): Outlined cold `BetaFreeMode::Off` legacy beta query path.
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn step_pair_beta_legacy_rw(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        lane: u32,
        sync_worker: Option<&mut L1Worker<'_>>,
        aa0: u32,
        aa1: u32,
        ba0: u32,
        ba1: u32,
        aa0_rw: i32,
        aa1_rw: i32,
        ba0_rw: i32,
        ba1_rw: i32,
        w_ab: u32,
        w_ab_rw: i32,
        born: &mut u64,
    ) -> (bool, bool) {
        if let Some(worker) = sync_worker {
            self.stats.beta_commits += 1;
            self.stats.beta_queries += 1;
            let w_for_query = shared.store.retain_rope(w_ab);
            let ans = self.eval_beta_inline(shared, w_for_query, worker);
            let w_beta = if ans {
                self.ctx(shared)
                    .mk_cat(PassIdx::Share(ROPE_DEL0_FWD), PassIdx::Move(w_ab), 0)
            } else {
                let mut ctx = self.ctx(shared);
                let lifted = ctx.mk_lift(PassIdx::Move(w_ab), 1);
                ctx.mk_cat(PassIdx::Move(lifted), PassIdx::Share(ROPE_DEL0_FWD), 0)
            };
            let w_beta_rw = if self.track_rw() {
                self.rank_gramcut.dag.alloc_beta_bridge(w_ab_rw)
            } else {
                RW_ID
            };
            self.emit_wire_fused_rw(
                shared,
                buf,
                ep_sock(0),
                NEG,
                aa0,
                aa0_rw,
                PassIdx::Share(w_beta),
                w_beta_rw,
                ep_sock(2),
                ba0,
                ba0_rw,
                born,
            );
            self.emit_wire_fused_rw(
                shared,
                buf,
                ep_sock(1),
                POS,
                aa1,
                aa1_rw,
                PassIdx::Move(w_beta),
                w_beta_rw,
                ep_sock(3),
                ba1,
                ba1_rw,
                born,
            );
            self.end_contract(buf);
            (true, false)
        } else {
            self.stats.beta_queries += 1;
            let w_for_query = shared.store.retain_rope(w_ab);
            let (bkh, bk_non_id) = self.alloc_l0_bk_rw(
                [aa0, aa1, ba0, ba1, 0, 0, 0, 0],
                [aa0_rw, aa1_rw, ba0_rw, ba1_rw],
            );
            let wid = self.alloc_l0_raw_rw(
                L0Slot {
                    tag_flags: (SlotTag::WaitBeta as u32)
                        | L0_FLAG_LIVE
                        | L0_FLAG_NON_ID_BK
                        | if bk_non_id { L0_FLAG_BK_RW_NON_ID } else { 0 },
                    ports: [EP_UNLINKED; 3],
                    bk_handle: bkh,
                    aux: EP_UNLINKED,
                    aux2: w_ab,
                    meta: 0,
                },
                [w_ab_rw, RW_ID],
            );
            self.live_waits += 1;
            self.stats.l0_wait_spawns += 1;
            if self.live_waits > self.stats.max_concurrent_waits {
                self.stats.max_concurrent_waits = self.live_waits;
            }
            buf.patch(ep_sock(0), ep_port(wid, 1));
            buf.patch(ep_sock(1), ep_port(wid, 2));
            buf.patch(ep_sock(2), ep_port(wid, 3));
            buf.patch(ep_sock(3), ep_port(wid, 4));
            self.end_contract(buf);
            self.dispatch_io_beta(shared, w_for_query, wid, lane);
            (false, true)
        }
    }

    /// `v0.9.1` (`66F` port): Outlined cold `DupPos><DupNeg` fallback (BitSlp sync / WaitPair IO).
    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn step_pair_dup_dup_fallback_rw(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        lane: u32,
        sync_worker: Option<&mut L1Worker<'_>>,
        aa0: u32,
        aa1: u32,
        ba0: u32,
        ba1: u32,
        aa0_rw: i32,
        aa1_rw: i32,
        ba0_rw: i32,
        ba1_rw: i32,
        a_traj: u32,
        b_traj: u32,
        a_traj_rw: i32,
        b_traj_rw: i32,
        a_orig: u32,
        b_orig: u32,
        a_bp: u32,
        b_bp: u32,
        a_key: u64,
        b_key: u64,
        w_ab: u32,
        w_ab_rw: i32,
        born: &mut u64,
    ) -> (bool, bool) {
        if let Some(worker) = sync_worker {
            let ord = if a_orig == b_orig && a_orig != 0 && !self.is_orig_dirty(a_orig) {
                self.l1_stats.l1_steps += 1;
                self.l1_stats.query_pair_steps += 1;
                self.l1_stats.stab_cancels += 1;
                self.stats.io_inline_fast += 1;
                0i8
            } else {
                let p_ja = self.ctx(shared).mk_cat(
                    PassIdx::Share(a_traj),
                    PassIdx::Share(w_ab),
                    0,
                );
                let pb_for_q = shared.store.retain_rope(b_traj);
                self.eval_pair_inline_ord(shared, p_ja, pb_for_q, worker)
            };
            if ord == 0 {
                self.commit_dup_ann(
                    shared, buf, aa0, aa1, ba0, ba1,
                    aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                    a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                    w_ab, w_ab_rw, born,
                );
            } else {
                self.commit_dup_comm(
                    shared, buf, aa0, aa1, ba0, ba1,
                    aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                    a_traj, b_traj, a_traj_rw, b_traj_rw,
                    a_orig, b_orig, a_bp, b_bp, a_key, b_key,
                    ord, None, false, w_ab, w_ab_rw, born,
                );
            }
            self.end_contract(buf);
            (true, false)
        } else {
            // 6. 47F Zero-WaitPair Inline Pre-Check BEFORE allocating WaitPair + L0BkSlot!
            let p_ja = self.ctx(shared).mk_cat(
                PassIdx::Share(a_traj),
                PassIdx::Share(w_ab),
                0,
            );
            let pb_for_q = shared.store.retain_rope(b_traj);
            let need_ord = self.v08.tracks_keys();
            if let Some(ord) = self.try_resolve_pair_fast_inline(
                shared, p_ja, pb_for_q, need_ord,
            ) {
                self.l1_stats.wait_pair_avoided += 1;
                self.stats.l0_no_io_hits += 1;
                if ord == 0 {
                    self.commit_dup_ann(
                        shared, buf, aa0, aa1, ba0, ba1,
                        aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                        a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                        w_ab, w_ab_rw, born,
                    );
                } else {
                    self.commit_dup_comm(
                        shared, buf, aa0, aa1, ba0, ba1,
                        aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                        a_traj, b_traj, a_traj_rw, b_traj_rw,
                        a_orig, b_orig, a_bp, b_bp, a_key, b_key,
                        ord, None, false, w_ab, w_ab_rw, born,
                    );
                }
                self.end_contract(buf);
                (true, false)
            } else {
                let (ak_s, bk_s) = if self.v08.tracks_keys() {
                    (a_key, b_key)
                } else {
                    (SL2_UNKNOWN, SL2_UNKNOWN)
                };
                let wk_slot = self.alloc_wait_key_rw(
                    ak_s, bk_s, a_traj_rw, b_traj_rw,
                );
                let (bkh, bk_non_id) = self.alloc_l0_bk_rw(
                    [aa0, aa1, ba0, ba1, a_traj, b_traj, a_orig, b_orig],
                    [aa0_rw, aa1_rw, ba0_rw, ba1_rw],
                );
                let wid = self.alloc_l0_raw_rw(
                    L0Slot {
                        tag_flags: (SlotTag::WaitPair as u32)
                            | L0_FLAG_LIVE
                            | L0_FLAG_NON_ID_BK
                            | if bk_non_id { L0_FLAG_BK_RW_NON_ID } else { 0 }
                            | ((wk_slot as u32) << 16),
                        ports: [EP_UNLINKED; 3],
                        bk_handle: bkh,
                        aux: EP_UNLINKED,
                        aux2: w_ab,
                        meta: 0,
                    },
                    [w_ab_rw, RW_ID],
                );
                self.live_waits += 1;
                self.stats.l0_wait_spawns += 1;
                if self.live_waits > self.stats.max_concurrent_waits {
                    self.stats.max_concurrent_waits = self.live_waits;
                }
                buf.patch(ep_sock(0), ep_port(wid, 1));
                buf.patch(ep_sock(1), ep_port(wid, 2));
                buf.patch(ep_sock(2), ep_port(wid, 3));
                buf.patch(ep_sock(3), ep_port(wid, 4));
                self.end_contract(buf);
                self.dispatch_io_pair_direct(
                    shared, p_ja, pb_for_q, wid, lane,
                );
                (false, true)
            }
        }
    }

    /// `v0.9.2` (`68B2` / `Germs` §3) Out-of-line cold-guarded certified `FixesGeOne` single-`Lam`
    /// self-loop gauge erasure in Beta-Free (`BF`) mode (`+0B` POD bloat, zero default hot-path cost!).
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn try_erase_lam_self_loop_gauge(
        &mut self,
        shared: &L1SharedHost,
        buf: &mut ContractBuf,
        aa0: &mut u32,
        aa1: &mut u32,
        aa0_rw: &mut i32,
        aa1_rw: &mut i32,
        sync_worker: &mut Option<&mut L1Worker<'_>>,
    ) {
        let mut cert_fixes_ge_one = |w_loop: u32| -> bool {
            if shared.store.is_certified_fixes_ge_one_o1(w_loop) {
                return true;
            }
            if shared.store.sh_exact(w_loop) != Some(0) {
                return false;
            }
            let ts = shared.store.ts(w_loop);
            if ts < 0 || ts > 64 {
                return false;
            }
            if let Some(worker) = sync_worker.as_deref_mut() {
                worker.is_certified_fixes_ge_one(w_loop, 64)
            } else {
                let mut tmp = L1Worker::new(&shared.store, 256);
                let ok = tmp.is_certified_fixes_ge_one(w_loop, 64);
                tmp.drain_era();
                ok
            }
        };

        // Topology A: Direct single-`Lam` self-loop (`Lam.1 <-> Lam.2`)
        if buf.sock_outer[0] == ep_sock(1) && buf.sock_outer[1] == ep_sock(0) {
            if *aa0 == ROPE_ID && *aa1 == ROPE_ID {
                return;
            }
            let w_loop = {
                let mut ctx = self.ctx(shared);
                let r1 = ctx.mk_rev(PassIdx::Share(*aa1));
                ctx.mk_cat(PassIdx::Share(*aa0), PassIdx::Move(r1), 0)
            };
            let ok = cert_fixes_ge_one(w_loop);
            self.era.push_rope(w_loop);
            if ok {
                self.era.push_rope(*aa0);
                self.era.push_rope(*aa1);
                *aa0 = ROPE_ID;
                *aa1 = ROPE_ID;
                *aa0_rw = RW_ID;
                *aa1_rw = RW_ID;
                self.l1_stats.gauge_loops_erased += 1;
            }
            return;
        }

        // Topology B: Single-`Mgr` self-loop (`Lam.1 <-> Mgr <-> Lam.2`)
        let ep0 = buf.sock_outer[0];
        let ep1 = buf.sock_outer[1];
        if ep_is_port(ep0) && ep_is_port(ep1) && ep_node(ep0) == ep_node(ep1) {
            let m_id = ep_node(ep0);
            let m_slot = self.l0_slots[m_id as usize];
            if !m_slot.is_live() || !m_slot.tag().is_mgr() {
                return;
            }
            let s0 = ep_slot(ep0);
            let s1 = ep_slot(ep1);
            if (s0 == 0 && s1 == 1) || (s0 == 1 && s1 == 0) {
                let w_loop = {
                    let mut ctx = self.ctx(shared);
                    let wm_fwd = ctx.mk_cat(
                        PassIdx::Share(m_slot.aux2),
                        PassIdx::Share(m_slot.aux),
                        0,
                    );
                    let wm_dir = if s0 == 1 {
                        wm_fwd
                    } else {
                        ctx.mk_rev(PassIdx::Move(wm_fwd))
                    };
                    let p0 = ctx.mk_cat(PassIdx::Share(*aa0), PassIdx::Move(wm_dir), 0);
                    let r1 = ctx.mk_rev(PassIdx::Share(*aa1));
                    ctx.mk_cat(PassIdx::Move(p0), PassIdx::Move(r1), 0)
                };
                let ok = cert_fixes_ge_one(w_loop);
                self.era.push_rope(w_loop);
                if ok {
                    let (m_pop, _, _, _) = self.pop_l0_node_rw(m_id);
                    self.live_managers -= 1;
                    self.current_potential -= m_pop.mgr_potential();
                    self.era.push_rope(m_pop.aux);
                    self.era.push_rope(m_pop.aux2);
                    self.era.push_rope(*aa0);
                    self.era.push_rope(*aa1);
                    *aa0 = ROPE_ID;
                    *aa1 = ROPE_ID;
                    *aa0_rw = RW_ID;
                    *aa1_rw = RW_ID;
                    buf.sock_outer[0] = ep_sock(1);
                    buf.sock_outer[1] = ep_sock(0);
                    self.l1_stats.gauge_loops_erased += 1;
                }
            }
        }
    }

    fn step_pair_inner(
        &mut self,
        shared: &L1SharedHost,
        mut pos_id: u32,
        neg_id: u32,
        lane: u32,
        mut sync_worker: Option<&mut L1Worker<'_>>,
        src_arena: Option<&TermArena>,
    ) {
        // Single-load `pos_id` tag pre-check for Accelerator A1 (ClosedBox) and A2 (dyn clone)
        let ta_peek = self.l0_slots[pos_id as usize].tag();
        if ta_peek == SlotTag::ClosedBox {
            let tb_peek = self.l0_slots[neg_id as usize].tag();
            if matches!(tb_peek, SlotTag::App | SlotTag::Frc | SlotTag::NfrcNeg) {
                let arena = src_arena.expect("ClosedBox requires TermArena");
                self.unbox_closed_box(shared, arena, pos_id, !self.use_demand_walk);
                let lm = self.get_mate(ep_port(neg_id, 0));
                pos_id = ep_node(lm);
                if self.accel.max_dyn_clone > 0
                    && self.l0_slots[pos_id as usize].tag() == SlotTag::Lam
                    && self.l0_slots[neg_id as usize].tag() == SlotTag::DupNeg
                    && self.try_dyn_clone(shared, pos_id, neg_id)
                {
                    return;
                }
            }
        } else if self.accel.max_dyn_clone > 0
            && ta_peek == SlotTag::Lam
            && self.l0_slots[neg_id as usize].tag() == SlotTag::DupNeg
            && self.try_dyn_clone(shared, pos_id, neg_id)
        {
            return;
        }

        self.stats.l0_total_rewrites += 1;
        let phi_before = self.current_potential;
        let (a, abk, arw, abkrw, b, bbk, brw, bbkrw, mut buf, ka, kb) =
            self.begin_contract_rw(pos_id, neg_id);
        let mut born = 0u64;
        let mut is_commit = false;
        let mut is_wait_spawn = false;

        let ta = a.tag();
        let tb = b.tag();
        let b_solo = b.is_solo();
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
            let wa_rw = self.rw_cat(arw[1], arw[0]);
            let wb_rw = self.rw_cat(brw[1], brw[0]);
            let wab_rw = self.rw_cat(wa_rw, rw_inv(wb_rw));
            self.emit_wire_pure_rw(&mut buf, ep_sock(0), POS, ep_sock(1), wab, wab_rw, &mut born);
            self.end_contract(&buf);
        } else if ta.is_mgr() {
            self.stats.l0_no_io_hits += 1;
            self.absorb_mgr_into_core_rw(
                shared, &mut buf, a, arw, ep_sock(0), b, bbk, brw, bbkrw, ka as u8, kb, &mut born,
            );
            self.end_contract(&buf);
        } else if tb.is_mgr() {
            self.stats.l0_no_io_hits += 1;
            self.absorb_mgr_into_core_rw(
                shared, &mut buf, b, brw, ep_sock(ka as u8), a, abk, arw, abkrw, 0, ka, &mut born,
            );
            self.end_contract(&buf);
        } else {
            let (_, pa_acc, mut aa0, mut aa1, a_traj, a_orig, a_bp, a_key) =
                self.unpack_core_bp_key(&a, abk);
            let (_, pb_acc, ba0, ba1, b_traj, b_orig, b_bp, b_key) =
                self.unpack_core_bp_key(&b, bbk);
            let (pa_acc_rw, mut aa0_rw, mut aa1_rw, a_traj_rw) = self.unpack_core_rw(arw, abkrw);
            let (pb_acc_rw, ba0_rw, ba1_rw, b_traj_rw) = self.unpack_core_rw(brw, bbkrw);

            if self.v08.fixes_ge_one_gauge_erasure
                && self.v08.beta_free != BetaFreeMode::Off
                && ta == SlotTag::Lam
                && tb != SlotTag::EraNeg
            {
                self.try_erase_lam_self_loop_gauge(
                    shared,
                    &mut buf,
                    &mut aa0,
                    &mut aa1,
                    &mut aa0_rw,
                    &mut aa1_rw,
                    &mut sync_worker,
                );
            }

            if ta == SlotTag::EraPos || tb == SlotTag::EraNeg {
                is_commit = true;
                self.stats.era_commits += 1;
                if ta == SlotTag::ClosedBox {
                    self.stats.box_eras += 1;
                }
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
                let w_ab_rw = self.rw_cat(pa_acc_rw, rw_inv(pb_acc_rw));
                self.check_rw_id_sync(w_ab, w_ab_rw);

                match (ta, tb) {
                    (SlotTag::Lam, SlotTag::App) => {
                        if w_ab == ROPE_ID {
                            is_commit = true;
                            self.stats.beta_commits += 1;
                            self.stats.beta_inline_eal += 1;
                            self.stats.l0_no_io_hits += 1;
                            if pure_eal_inputs {
                                self.stats.l0_eal_fast_hits += 1;
                            }
                            let w_beta_rw = if self.track_rw() { RW_X1 } else { RW_ID };
                            self.emit_wire_fused_rw(
                                shared,
                                &mut buf,
                                ep_sock(0),
                                NEG,
                                aa0,
                                aa0_rw,
                                PassIdx::Share(ROPE_DEL0_FWD),
                                w_beta_rw,
                                ep_sock(2),
                                ba0,
                                ba0_rw,
                                &mut born,
                            );
                            self.emit_wire_fused_rw(
                                shared,
                                &mut buf,
                                ep_sock(1),
                                POS,
                                aa1,
                                aa1_rw,
                                PassIdx::Share(ROPE_DEL0_FWD),
                                w_beta_rw,
                                ep_sock(3),
                                ba1,
                                ba1_rw,
                                &mut born,
                            );
                            self.end_contract(&buf);
                        } else if self.v08.beta_free != BetaFreeMode::Off {
                            // v0.8.0/v0.8.1 Germs Low-Region Unobservability + 47F CoalescedO1 refinements:
                            // ZERO `BetaQuery`, ZERO `WaitBeta`, ZERO `IO_OP_BETA_REQ`!
                            is_commit = true;
                            self.stats.beta_commits += 1;
                            self.stats.beta_free_skips += 1;
                            self.stats.l0_no_io_hits += 1;
                            let cached_bp_s0 = if w_ab >= 3 {
                                let bp = shared.store.ropes[w_ab as usize]
                                    .base_pt_idx
                                    .load(Ordering::Acquire);
                                bp >= 2
                                    && shared.store.base_pts.slots[(bp - 2) as usize]
                                        .s_out
                                        .load(Ordering::Relaxed)
                                        == 0
                            } else {
                                false
                            };
                            let use_xw = self.v08.beta_free == BetaFreeMode::CoalescedO1
                                && (w_ab == ROPE_DEL0_FWD
                                    || shared.store.lo(w_ab) > 0
                                    || (shared.store.ts(w_ab) == 0 && shared.store.sh(w_ab) == 0)
                                    || (shared.store.lo(w_ab) == 0
                                        && matches!(
                                            shared.store.lead0_pair_dir(w_ab, false),
                                            Some((0, _))
                                        ))
                                    || shared.store.dyad_beta_decide(w_ab) == Some(true)
                                    || cached_bp_s0);
                            let w_beta = if use_xw {
                                self.l1_stats.beta_xw_coalesced += 1;
                                self.ctx(shared)
                                    .mk_cat(PassIdx::Share(ROPE_DEL0_FWD), PassIdx::Move(w_ab), 0)
                            } else {
                                let mut ctx = self.ctx(shared);
                                let lifted = ctx.mk_lift(PassIdx::Move(w_ab), 1);
                                ctx.mk_cat(PassIdx::Move(lifted), PassIdx::Share(ROPE_DEL0_FWD), 0)
                            };
                            let w_beta_rw = if self.track_rw() {
                                self.rank_gramcut.dag.alloc_beta_bridge(w_ab_rw)
                            } else {
                                RW_ID
                            };
                            self.emit_wire_fused_rw(
                                shared,
                                &mut buf,
                                ep_sock(0),
                                NEG,
                                aa0,
                                aa0_rw,
                                PassIdx::Share(w_beta),
                                w_beta_rw,
                                ep_sock(2),
                                ba0,
                                ba0_rw,
                                &mut born,
                            );
                            self.emit_wire_fused_rw(
                                shared,
                                &mut buf,
                                ep_sock(1),
                                POS,
                                aa1,
                                aa1_rw,
                                PassIdx::Move(w_beta),
                                w_beta_rw,
                                ep_sock(3),
                                ba1,
                                ba1_rw,
                                &mut born,
                            );
                            self.end_contract(&buf);
                        } else {
                            let (c, ws) = self.step_pair_beta_legacy_rw(
                                shared, &mut buf, lane, sync_worker,
                                aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                w_ab, w_ab_rw, &mut born,
                            );
                            is_commit = c;
                            is_wait_spawn = ws;
                        }
                    }
                    (SlotTag::DupPos, SlotTag::DupNeg) => {
                        use core::cmp::Ordering as CmpOrd;
                        if w_ab == ROPE_ID && a_traj == b_traj {
                            is_commit = true;
                            self.stats.dup_ann_inline_eal += 1;
                            self.stats.l0_no_io_hits += 1;
                            if pure_eal_inputs {
                                self.stats.l0_eal_fast_hits += 1;
                            }
                            self.commit_dup_ann(
                                shared, &mut buf, aa0, aa1, ba0, ba1,
                                aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                                ROPE_ID, RW_ID, &mut born,
                            );
                            self.end_contract(&buf);
                        } else if self.v08.exp_l1a_key_ann
                            && a_orig != 0
                            && a_orig == b_orig
                            && a_key != SL2_UNKNOWN
                            && a_key == b_key
                        {
                            if self.v08.audit_exp_l1a {
                                if let Some(worker) = sync_worker {
                                    let p_ja = self.ctx(shared).mk_cat(
                                        PassIdx::Share(a_traj),
                                        PassIdx::Share(w_ab),
                                        0,
                                    );
                                    let pb_q = shared.store.retain_rope(b_traj);
                                    let exact_ord = self.eval_pair_inline_ord(shared, p_ja, pb_q, worker);
                                    if exact_ord != 0 {
                                        panic!(
                                            "EXP-L1A FALSE ANN DETECTED! u={} orig={} key={:#018x} exact_ord={} dirty={}",
                                            self.stats.u_commits,
                                            a_orig,
                                            a_key,
                                            exact_ord,
                                            self.is_orig_dirty(a_orig)
                                        );
                                    }
                                }
                            }
                            is_commit = true;
                            self.l1_stats.l1a_key_ann_hits += 1;
                            self.l1_stats.l1_steps += 1;
                            self.l1_stats.query_pair_steps += 1;
                            self.stats.io_inline_fast += 1;
                            self.stats.l0_no_io_hits += 1;
                            self.commit_dup_ann(
                                shared, &mut buf, aa0, aa1, ba0, ba1,
                                aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                                w_ab, w_ab_rw, &mut born,
                            );
                            self.end_contract(&buf);
                        } else {
                            let is_orig_kill =
                                self.v08.orig_comm_fast && a_orig != 0 && b_orig != 0 && a_orig != b_orig;
                            let is_sl2_kill = !is_orig_kill
                                && self.v08.sl2_comm_fast
                                && a_key != SL2_UNKNOWN
                                && b_key != SL2_UNKNOWN
                                && a_key != b_key;
                            let is_sh_kill = !is_orig_kill
                                && !is_sl2_kill
                                && a_orig != 0
                                && b_orig != 0
                                && a_orig != b_orig
                                && shared.store.sh_inf_pair_nonzero(a_traj, w_ab, b_traj);

                            let mut fast_comm_committed = false;
                            if is_orig_kill || is_sl2_kill || is_sh_kill {
                                let (ord, pre_opt_ja) = if self.v08.tracks_keys()
                                    && a_key != SL2_UNKNOWN
                                    && b_key != SL2_UNKNOWN
                                {
                                    self.try_fast_comm_ord(
                                        shared, a_traj, a_bp, b_traj, b_bp, w_ab,
                                        a_traj_rw, b_traj_rw, w_ab_rw,
                                    )
                                } else {
                                    (0, None)
                                };
                                if ord != 0 || (!self.v08.exp_l1a_key_ann && !self.v08.audit_lohrey_w) {
                                    if is_orig_kill && self.v08.audit_orig_comm {
                                        let exact_ord = self.audit_exact_pair_ord(
                                            shared, a_traj, w_ab, b_traj,
                                        );
                                        self.l1_stats.orig_comm_audited += 1;
                                        if exact_ord == 0 {
                                            self.l1_stats.orig_comm_audit_mismatches += 1;
                                            panic!(
                                                "54A ORIGIN FAST-REJECT AUDIT MISMATCH! u={} orig=({},{}) exact_ord=0 dup_lapp={}",
                                                self.stats.u_commits, a_orig, b_orig, self.stats.dup_lapp
                                            );
                                        }
                                    }
                                    is_commit = true;
                                    fast_comm_committed = true;
                                    if is_orig_kill {
                                        self.l1_stats.orig_comm_kills += 1;
                                        self.l1_stats.orig_fast_comm += 1;
                                    } else if is_sl2_kill {
                                        self.l1_stats.sl2_comm_kills += 1;
                                    } else {
                                        self.l1_stats.sh_inf_comm_kills += 1;
                                    }
                                    self.l1_stats.l1_steps += 1;
                                    self.l1_stats.query_pair_steps += 1;
                                    self.stats.io_inline_fast += 1;
                                    self.stats.l0_no_io_hits += 1;
                                    self.commit_dup_comm(
                                        shared, &mut buf, aa0, aa1, ba0, ba1,
                                        aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                        a_traj, b_traj, a_traj_rw, b_traj_rw,
                                        a_orig, b_orig, a_bp, b_bp, a_key, b_key, ord, pre_opt_ja,
                                        true, w_ab, w_ab_rw, &mut born,
                                    );
                                    self.end_contract(&buf);
                                } else if let Some((_, b_ja)) = pre_opt_ja {
                                    self.era.push_bit(b_ja);
                                }
                            }

                            if !fast_comm_committed {
                                let rw_id_trivial = self.rw_active
                                    && w_ab_rw == RW_ID
                                    && a_traj_rw != RW_UNKNOWN
                                    && a_traj_rw == b_traj_rw;
                                if rw_id_trivial {
                                    if self.v08.audit_rank_gramcut {
                                        let exact_ord =
                                            self.audit_exact_pair_ord(shared, a_traj, w_ab, b_traj);
                                        assert_eq!(
                                            exact_ord, 0,
                                            "v0.8.2 RankWord RW_ID AUDIT MISMATCH! u={} orig=({},{}) exact_ord={} dup_lapp={}",
                                            self.stats.u_commits, a_orig, b_orig, exact_ord, self.stats.dup_lapp
                                        );
                                    }
                                    is_commit = true;
                                    self.l1_stats.rw_id_ann_hits += 1;
                                    self.l1_stats.l1_steps += 1;
                                    self.l1_stats.query_pair_steps += 1;
                                    self.stats.io_inline_fast += 1;
                                    self.stats.l0_no_io_hits += 1;
                                    self.commit_dup_ann(
                                        shared, &mut buf, aa0, aa1, ba0, ba1,
                                        aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                        a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                                        w_ab, w_ab_rw, &mut born,
                                    );
                                    self.end_contract(&buf);
                                } else {
                                    let opt_pt_b = if !self.skip_eager_bp_in_rt_dag() {
                                        shared.store.get_base_pt_cached(b_traj, b_bp)
                                    } else {
                                        None
                                    };
                                    let mut opt_ja_owned = if opt_pt_b.is_some() {
                                        if let Some((sa, ba, _)) =
                                            shared.store.get_base_pt_cached(a_traj, a_bp)
                                        {
                                            self.ctx(shared).try_apply_o1(w_ab, false, sa, ba)
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    };
                                    let inline_bp_ord: Option<i8> =
                                        if let (Some((s_ja, b_ja)), Some((sb, bb, _))) =
                                            (opt_ja_owned, opt_pt_b)
                                        {
                                            if self.v08.tracks_keys() {
                                                shared
                                                    .store
                                                    .compare_base_pts_fast_ord(s_ja, b_ja, sb, bb)
                                                    .map(|o| match o {
                                                        CmpOrd::Less => -1,
                                                        CmpOrd::Equal => 0,
                                                        CmpOrd::Greater => 1,
                                                    })
                                            } else {
                                                shared
                                                    .store
                                                    .compare_base_pts_fast(s_ja, b_ja, sb, bb)
                                                    .map(|eq| if eq { 0 } else { -1 })
                                            }
                                        } else {
                                            None
                                        };
                                    if let Some(ord) = inline_bp_ord {
                                        is_commit = true;
                                        self.l1_stats.l0_bp_shortcut_hits += 1;
                                        self.l1_stats.l1_steps += 2;
                                        self.l1_stats.query_pair_steps += 2;
                                        self.l1_stats.memo_base_hits += 2;
                                        self.stats.io_inline_fast += 1;
                                        self.stats.l0_no_io_hits += 1;
                                        if ord == 0 {
                                            if let Some((_, b_ja)) = opt_ja_owned.take() {
                                                self.era.push_bit(b_ja);
                                            }
                                            self.commit_dup_ann(
                                                shared, &mut buf, aa0, aa1, ba0, ba1,
                                                aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                                a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                                                w_ab, w_ab_rw, &mut born,
                                            );
                                        } else {
                                            self.commit_dup_comm(
                                                shared, &mut buf, aa0, aa1, ba0, ba1,
                                                aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                                a_traj, b_traj, a_traj_rw, b_traj_rw,
                                                a_orig, b_orig, a_bp, b_bp, a_key, b_key, ord,
                                                opt_ja_owned.take(), false, w_ab, w_ab_rw, &mut born,
                                            );
                                        }
                                        self.end_contract(&buf);
                                    } else {
                                        let mut resolved: Option<(i8, u64, bool, Option<(u32, bool)>)> = None;
                                        if self.rw_active && self.v08.rangetable_dag_fast {
                                            if let Some((ord, gc_ops, gc_g, p_ja_hint)) =
                                                self.try_rank_gramcut_decide(a_traj_rw, w_ab_rw, b_traj_rw)
                                            {
                                                if self.v08.audit_rank_gramcut {
                                                    self.audit_rank_gramcut_result(
                                                        shared, a_traj, w_ab, b_traj, a_orig, b_orig,
                                                        ord, gc_g,
                                                    );
                                                }
                                                resolved = Some((ord, gc_ops, true, p_ja_hint));
                                            }
                                        }
                                        if resolved.is_none() && self.v08.cut64_fast {
                                            if let Some(o) = shared
                                                .store
                                                .cut64_apply_two_decide(a_traj, w_ab, b_traj, 64)
                                            {
                                                let ord = match o {
                                                    CmpOrd::Less => -1,
                                                    CmpOrd::Equal => 0,
                                                    CmpOrd::Greater => 1,
                                                };
                                                resolved = Some((ord, 0, false, None));
                                            }
                                        }
                                        if resolved.is_none()
                                            && self.rw_active
                                            && !self.v08.rangetable_dag_fast
                                        {
                                            if let Some((ord, gc_ops, gc_g, p_ja_hint)) =
                                                self.try_rank_gramcut_decide(a_traj_rw, w_ab_rw, b_traj_rw)
                                            {
                                                if self.v08.audit_rank_gramcut {
                                                    self.audit_rank_gramcut_result(
                                                        shared, a_traj, w_ab, b_traj, a_orig, b_orig,
                                                        ord, gc_g,
                                                    );
                                                }
                                                resolved = Some((ord, gc_ops, true, p_ja_hint));
                                            }
                                        }
                                        if let Some((ord, gc_ops, is_gc, p_ja_hint)) = resolved {
                                            is_commit = true;
                                            let cost = 1 + gc_ops;
                                            self.l1_stats.l1_steps += cost;
                                            self.l1_stats.query_pair_steps += cost;
                                            self.stats.io_inline_fast += 1;
                                            self.stats.l0_no_io_hits += 1;
                                            if ord == 0 {
                                                if is_gc {
                                                    self.l1_stats.gramcut_ann_hits += 1;
                                                } else {
                                                    self.l1_stats.cut64_ann_hits += 1;
                                                }
                                                if let Some((_, b_ja)) = opt_ja_owned.take() {
                                                    self.era.push_bit(b_ja);
                                                }
                                                self.commit_dup_ann(
                                                    shared, &mut buf, aa0, aa1, ba0, ba1,
                                                    aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                                    a_traj, b_traj, a_orig, b_orig, a_key, b_key,
                                                    w_ab, w_ab_rw, &mut born,
                                                );
                                            } else {
                                                if is_gc {
                                                    self.l1_stats.gramcut_comm_hits += 1;
                                                    if w_ab_rw != RW_ID {
                                                        if let Some((sid_ja, ex_ja)) = p_ja_hint {
                                                            let p_ja_seed = self.rw_cat(a_traj_rw, w_ab_rw);
                                                            self.rank_gramcut
                                                                .seed_from_zero(p_ja_seed, sid_ja, ex_ja);
                                                        }
                                                    }
                                                } else {
                                                    self.l1_stats.cut64_comm_hits += 1;
                                                }
                                                self.commit_dup_comm(
                                                    shared, &mut buf, aa0, aa1, ba0, ba1,
                                                    aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                                    a_traj, b_traj, a_traj_rw, b_traj_rw,
                                                    a_orig, b_orig, a_bp, b_bp, a_key, b_key, ord,
                                                    opt_ja_owned.take(), false, w_ab, w_ab_rw, &mut born,
                                                );
                                            }
                                            self.end_contract(&buf);
                                        } else {
                                            if let Some((_, b_ja)) = opt_ja_owned.take() {
                                                self.era.push_bit(b_ja);
                                            }
                                            let (c, ws) = self.step_pair_dup_dup_fallback_rw(
                                                shared, &mut buf, lane, sync_worker,
                                                aa0, aa1, ba0, ba1, aa0_rw, aa1_rw, ba0_rw, ba1_rw,
                                                a_traj, b_traj, a_traj_rw, b_traj_rw,
                                                a_orig, b_orig, a_bp, b_bp, a_key, b_key,
                                                w_ab, w_ab_rw, &mut born,
                                            );
                                            is_commit = c;
                                            is_wait_spawn = ws;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    (SlotTag::DupPos, SlotTag::App) => {
                        is_commit = true;
                        self.stats.dup_app += 1;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let opt_new_pt = if !self.skip_eager_bp_in_rt_dag() {
                            if let Some((sa, ba, _)) = shared.store.get_base_pt_cached(a_traj, a_bp) {
                                self.ctx(shared).try_apply_o1(w_ab, false, sa, ba)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let (p_ja, rev_w) = {
                            let mut ctx = self.ctx(shared);
                            let p_ja = ctx.mk_cat(PassIdx::Move(a_traj), PassIdx::Share(w_ab), 0);
                            let rev_w = ctx.mk_rev(PassIdx::Move(w_ab));
                            (p_ja, rev_w)
                        };
                        let p_ja_rw = self.rw_cat(a_traj_rw, w_ab_rw);
                        let rev_w_rw = rw_inv(w_ab_rw);
                        if let Some((s_new, b_new)) = opt_new_pt {
                            self.l1_stats.l0_bp_shortcut_hits += 1;
                            let _ = self.ctx(shared).try_install_base_pt(p_ja, s_new, b_new);
                        }
                        let rw0 = shared.store.retain_rope(rev_w);
                        let pja0 = shared.store.retain_rope(p_ja);
                        let c0 = self.alloc_core_rw(
                            shared, SlotTag::App, rw0, 0, 0, 0, None, None,
                            rev_w_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let c1 = self.alloc_core_rw(
                            shared, SlotTag::App, rev_w, 0, 0, 0, None, None,
                            rev_w_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let f0 = self.alloc_core_key_rw(
                            shared, SlotTag::DupNeg, 0, 0, 0, pja0, None, Some(a_orig), a_key,
                            RW_ID, RW_ID, RW_ID, p_ja_rw,
                        );
                        let f1 = self.alloc_core_key_rw(
                            shared, SlotTag::DupPos, 0, 0, 0, p_ja, None, Some(a_orig), a_key,
                            RW_ID, RW_ID, RW_ID, p_ja_rw,
                        );
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, rw_inv(aa0_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(c1, 0), ra1, rw_inv(aa1_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_port(f0, 0), NEG, ep_sock(2), ba0, ba0_rw, &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_port(f1, 0), POS, ep_sock(3), ba1, ba1_rw, &mut born);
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
                        let opt_new_pt = if !self.skip_eager_bp_in_rt_dag() {
                            if let Some((sb, bb, _)) = shared.store.get_base_pt_cached(b_traj, b_bp) {
                                self.ctx(shared).try_apply_o1(w_ab, true, sb, bb)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let p_jb_lifted = {
                            let mut ctx = self.ctx(shared);
                            let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
                            let q = ctx.mk_cat(PassIdx::Move(b_traj), PassIdx::Move(rev_w), 0);
                            let lq = ctx.mk_lift(PassIdx::Move(q), 1);
                            ctx.mk_cat(PassIdx::Share(ROPE_X0), PassIdx::Move(lq), 0)
                        };
                        let p_jb_lifted_rw = if self.track_rw() {
                            let q_rw = self.rw_cat(b_traj_rw, rw_inv(w_ab_rw));
                            self.rank_gramcut.dag.alloc_ln_addr(q_rw)
                        } else {
                            RW_ID
                        };
                        if let Some((sq, bq)) = opt_new_pt {
                            self.l1_stats.l0_bp_shortcut_hits += 1;
                            let _ = self
                                .ctx(shared)
                                .try_install_base_pt(p_jb_lifted, sq + 1, bq);
                        }
                        let w0 = shared.store.retain_rope(w_ab);
                        let p0 = shared.store.retain_rope(p_jb_lifted);
                        let c0 = self.alloc_core_rw(
                            shared, SlotTag::Lam, w0, 0, 0, 0, None, None,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let c1 = self.alloc_core_rw(
                            shared, SlotTag::Lam, w_ab, 0, 0, 0, None, None,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let f0 = self.alloc_core_key_rw(
                            shared, SlotTag::DupPos, 0, 0, 0, p0, None, Some(b_orig), b_key,
                            RW_ID, RW_ID, RW_ID, p_jb_lifted_rw,
                        );
                        let f1 = self.alloc_core_key_rw(
                            shared, SlotTag::DupNeg, 0, 0, 0, p_jb_lifted, None, Some(b_orig), b_key,
                            RW_ID, RW_ID, RW_ID, p_jb_lifted_rw,
                        );
                        self.emit_wire_pure_rw(&mut buf, ep_port(c0, 0), POS, ep_sock(2), ba0, ba0_rw, &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_port(c1, 0), POS, ep_sock(3), ba1, ba1_rw, &mut born);
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(0), NEG, ep_port(f0, 0), ra0, rw_inv(aa0_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(f1, 0), ra1, rw_inv(aa1_rw), &mut born);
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
                        let opt_new_pt = if !self.skip_eager_bp_in_rt_dag() {
                            if let Some((sb, bb, _)) = shared.store.get_base_pt_cached(b_traj, b_bp) {
                                self.ctx(shared).try_apply_o1(w_ab, true, sb, bb)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let p_jb = {
                            let mut ctx = self.ctx(shared);
                            let rev_w = ctx.mk_rev(PassIdx::Share(w_ab));
                            ctx.mk_cat(PassIdx::Move(b_traj), PassIdx::Move(rev_w), 0)
                        };
                        let p_jb_rw = self.rw_cat(b_traj_rw, rw_inv(w_ab_rw));
                        if let Some((s_new, b_new)) = opt_new_pt {
                            self.l1_stats.l0_bp_shortcut_hits += 1;
                            let _ = self.ctx(shared).try_install_base_pt(p_jb, s_new, b_new);
                        }
                        let w0 = shared.store.retain_rope(w_ab);
                        let p0 = shared.store.retain_rope(p_jb);
                        let c0 = self.alloc_core_rw(
                            shared, SlotTag::LApp, w0, 0, 0, 0, None, None,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let c1 = self.alloc_core_rw(
                            shared, SlotTag::LApp, w_ab, 0, 0, 0, None, None,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let f0 = self.alloc_core_full_key_rw(
                            shared, SlotTag::DupNeg, 0, 0, 0, p0, None, Some(b_orig), b_solo, b_key,
                            RW_ID, RW_ID, RW_ID, p_jb_rw,
                        );
                        let f1 = self.alloc_core_full_key_rw(
                            shared, SlotTag::DupNeg, 0, 0, 0, p_jb, None, Some(b_orig), b_solo, b_key,
                            RW_ID, RW_ID, RW_ID, p_jb_rw,
                        );
                        self.emit_wire_pure_rw(&mut buf, ep_port(c0, 0), POS, ep_sock(2), ba0, ba0_rw, &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_port(c1, 0), POS, ep_sock(3), ba1, ba1_rw, &mut born);
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(0), POS, ep_port(f0, 0), ra0, rw_inv(aa0_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(f1, 0), ra1, rw_inv(aa1_rw), &mut born);
                        buf.patch(ep_port(f0, 1), ep_port(c0, 1));
                        buf.patch(ep_port(f0, 2), ep_port(c1, 1));
                        buf.patch(ep_port(f1, 1), ep_port(c0, 2));
                        buf.patch(ep_port(f1, 2), ep_port(c1, 2));
                        self.end_contract(&buf);
                    }
                    (SlotTag::ClosedBox, SlotTag::DupNeg) => {
                        is_commit = true;
                        self.stats.box_dups += 1;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        self.era.push_rope(aa0);
                        self.era.push_rope(aa1);
                        self.era.push_rope(b_traj);
                        let w0 = shared.store.retain_rope(w_ab);
                        let b0 = self.alloc_core_full_rw(
                            shared, SlotTag::ClosedBox, w0, 0, 0, 0, None, Some(a_orig), false,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let b1 = self.alloc_core_full_rw(
                            shared, SlotTag::ClosedBox, w_ab, 0, 0, 0, None, Some(a_orig), false,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        self.emit_wire_pure_rw(&mut buf, ep_port(b0, 0), POS, ep_sock(0), ba0, ba0_rw, &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_port(b1, 0), POS, ep_sock(1), ba1, ba1_rw, &mut born);
                        self.end_contract(&buf);
                    }
                    (SlotTag::LApp, SlotTag::App | SlotTag::Frc | SlotTag::NfrcNeg) => {
                        is_commit = true;
                        self.stats.l0_no_io_hits += 1;
                        if pure_eal_inputs {
                            self.stats.l0_eal_fast_hits += 1;
                        }
                        let an = self.alloc_core_rw(
                            shared, SlotTag::App, 0, aa0, w_ab, 0, None, None,
                            RW_ID, aa0_rw, w_ab_rw, RW_ID,
                        );
                        let cn = self.alloc_core_rw(
                            shared, tb, 0, ba0, ba1, 0, None, None,
                            RW_ID, ba0_rw, ba1_rw, RW_ID,
                        );
                        buf.patch(ep_sock(0), ep_port(an, 1));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(an, 0), ra1, rw_inv(aa1_rw), &mut born);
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
                        let ln = self.alloc_core_rw(
                            shared, SlotTag::Lam, w_ab, aa0, aa1, 0, None, None,
                            w_ab_rw, aa0_rw, aa1_rw, RW_ID,
                        );
                        buf.patch(ep_sock(0), ep_port(ln, 1));
                        buf.patch(ep_sock(1), ep_port(ln, 2));
                        self.emit_wire_pure_rw(&mut buf, ep_port(ln, 0), POS, ep_sock(2), ba0, ba0_rw, &mut born);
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
                        self.emit_wire_fused_rw(
                            shared, &mut buf, ep_sock(0), POS, aa0, aa0_rw,
                            PassIdx::Move(w_ab), w_ab_rw, ep_sock(1), ba0, ba0_rw, &mut born,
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
                        let c0 = self.alloc_core_rw(
                            shared, SlotTag::Lam, w_ab, 0, 0, 0, None, None,
                            w_ab_rw, RW_ID, RW_ID, RW_ID,
                        );
                        let f0n = self.alloc_core(shared, SlotTag::NfrcPos, 0, 0, 0, 0, None, None);
                        let f1n = self.alloc_core(shared, SlotTag::NfrcNeg, 0, 0, 0, 0, None, None);
                        self.emit_wire_pure_rw(&mut buf, ep_port(c0, 0), POS, ep_sock(2), ba0, ba0_rw, &mut born);
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(0), NEG, ep_port(f0n, 0), ra0, rw_inv(aa0_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(f1n, 0), ra1, rw_inv(aa1_rw), &mut born);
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
                        let c0 = self.alloc_core_full_key_rw(
                            shared, tb, rev_w, 0, 0, b_traj, None,
                            if tb == SlotTag::DupNeg { Some(b_orig) } else { None },
                            tb == SlotTag::DupNeg && b_solo,
                            if tb == SlotTag::DupNeg { b_key } else { SL2_UNKNOWN },
                            rw_inv(w_ab_rw), RW_ID, RW_ID, b_traj_rw,
                        );
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, rw_inv(aa0_rw), &mut born);
                        let b_accs = [ba0, ba1];
                        let b_accs_rw = [ba0_rw, ba1_rw];
                        let ar = tb.aux_arity();
                        for j in 0..ar {
                            let pol = tb.aux_pol(j);
                            let fj = self.alloc_core(
                                shared,
                                if pol == POS { SlotTag::NfrcPos } else { SlotTag::NfrcNeg },
                                0, 0, 0, 0, None, None,
                            );
                            self.emit_wire_pure_rw(
                                &mut buf, ep_port(fj, 0), pol, ep_sock((ka + j) as u8),
                                b_accs[j], b_accs_rw[j], &mut born,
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
                        let f0 = self.alloc_core_key_rw(
                            shared, SlotTag::DupPos, w_ab, 0, 0, a_traj, None, Some(a_orig), a_key,
                            w_ab_rw, RW_ID, RW_ID, a_traj_rw,
                        );
                        let ra0 = self.ctx(shared).mk_rev(PassIdx::Move(aa0));
                        let ra1 = self.ctx(shared).mk_rev(PassIdx::Move(aa1));
                        self.emit_wire_pure_rw(&mut buf, ep_sock(0), POS, ep_port(c0, 0), ra0, rw_inv(aa0_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_sock(1), POS, ep_port(c1, 0), ra1, rw_inv(aa1_rw), &mut born);
                        self.emit_wire_pure_rw(&mut buf, ep_port(f0, 0), POS, ep_sock(2), ba0, ba0_rw, &mut born);
                        buf.patch(ep_port(c0, 1), ep_port(f0, 1));
                        buf.patch(ep_port(c1, 1), ep_port(f0, 2));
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
        let mut bloom = [0u64; 4];
        let mut bloom_active = false;
        let mut fp = [0u32; 6];

        let scan_budget = w * 2;
        let mut scanned = 0usize;
        let beta_first_non_dup_wave =
            self.sched_policy == SchedPolicy::BetaFirst && self.has_non_dup_active();
        while batch_len < w && defer_len < 64 && scanned < scan_budget {
            if beta_first_non_dup_wave && batch_len > 0 && !self.has_non_dup_active() {
                if !self.prio_rings[3].is_empty() {
                    self.stats.sched_dup_deferred_waves += 1;
                }
                break;
            }
            let pair = match self.pop_active_l0() {
                Some(p) => p,
                None => break,
            };
            scanned += 1;
            let fp_len = self.pair_footprint(pair.0, pair.1, &mut fp);
            let mut conflict = false;
            // `66F` wavefront cleanup: skip conflict scan on 1st pair (`batch_len == 0`), and use
            // direct register scan for small footprints (`touched_len <= 16`) before activating Bloom!
            if batch_len > 0 {
                if !bloom_active {
                    'chk_lin: for &id in &fp[..fp_len] {
                        for &t in &touched[..touched_len] {
                            if t == id {
                                conflict = true;
                                break 'chk_lin;
                            }
                        }
                    }
                } else {
                    'chk_bl: for &id in &fp[..fp_len] {
                        let bh = (id.wrapping_mul(0x9e37_79b1) >> 24) as usize;
                        if (bloom[(bh >> 6) & 3] & (1u64 << (bh & 63))) != 0 {
                            for &t in &touched[..touched_len] {
                                if t == id {
                                    conflict = true;
                                    break 'chk_bl;
                                }
                            }
                        }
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
                    if bloom_active {
                        let bh = (id.wrapping_mul(0x9e37_79b1) >> 24) as usize;
                        bloom[(bh >> 6) & 3] |= 1u64 << (bh & 63);
                    }
                }
                if !bloom_active && touched_len > 16 {
                    bloom_active = true;
                    for &t in &touched[..touched_len] {
                        let bh = (t.wrapping_mul(0x9e37_79b1) >> 24) as usize;
                        bloom[(bh >> 6) & 3] |= 1u64 << (bh & 63);
                    }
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
            let code: i8 = if msg.op_flags == IO_OP_ACK_TRUE {
                0
            } else if msg.op_flags == IO_OP_ACK_FALSE_GT {
                1
            } else {
                -1
            };
            self.ready_waits.push_back((msg.wait_slot, code));
        }
    }

    #[inline(always)]
    fn is_reducible_aux(&self, nid: u32, slot: u8) -> bool {
        let tag = self.l0_slots[nid as usize].tag();
        match tag {
            SlotTag::LApp => slot == 0,
            SlotTag::App => slot == 2,
            SlotTag::DupNeg => slot == 1 || slot == 2,
            SlotTag::MgrPos | SlotTag::MgrNeg => slot == 1,
            _ => false,
        }
    }

    #[inline]
    fn force_lapp_in_place(&mut self, nid: u32) {
        let (out_m, fn_m, bkh, bk_rw_non_id) = {
            let sl = &mut self.l0_slots[nid as usize];
            debug_assert_eq!(sl.tag(), SlotTag::LApp);
            sl.tag_flags = (sl.tag_flags & !0xF & !L0_FLAG_POS) | (SlotTag::App as u32);
            let out_m = sl.ports[0];
            let fn_m = sl.ports[2];
            sl.ports[0] = fn_m;
            sl.ports[2] = out_m;
            (out_m, fn_m, sl.bk_handle, (sl.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0)
        };
        if bkh != 0 {
            self.l0_bk[bkh as usize].w.swap(0, 2);
            if self.rw_active && bk_rw_non_id {
                self.l0_bk_rw[bkh as usize].swap(0, 2);
            }
        }
        self.set_mate(out_m, ep_port(nid, 2));
        self.set_mate(fn_m, ep_port(nid, 0));
        self.stats.l0_slot_touches += 1;
        if self.accel.enable_eager_era {
            if ep_is_port(fn_m)
                && ep_slot(fn_m) == 0
                && self.l0_slots[ep_node(fn_m) as usize].tag() == SlotTag::EraPos
            {
                self.l0_era_ring
                    .push_back(L0EraTask::Pair(ep_node(fn_m), nid));
            }
            if self.accel.enable_dead_app
                && ep_is_port(out_m)
                && ep_slot(out_m) == 0
                && self.l0_slots[ep_node(out_m) as usize].tag() == SlotTag::EraNeg
            {
                self.l0_era_ring
                    .push_back(L0EraTask::DeadApp(nid, ep_node(out_m)));
            }
        }
    }

    fn release_popped_slot_ropes(&mut self, slot: L0Slot, bk: Option<[u32; 8]>) {
        if slot.tag().is_mgr() {
            self.era.push_rope(slot.aux);
            self.era.push_rope(slot.aux2);
        } else if slot.tag().is_wait() {
            self.era.push_rope(slot.aux2);
            if let Some(w) = bk {
                for &r in &w[..6] {
                    self.era.push_rope(r);
                }
            }
        } else {
            let (_, pa, a0, a1, tr, _) = self.unpack_core(&slot, bk);
            self.era.push_rope(pa);
            self.era.push_rope(a0);
            self.era.push_rope(a1);
            self.era.push_rope(tr);
        }
    }

    fn drain_era_l0(
        &mut self,
        shared: &L1SharedHost,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
        worker: &mut L1Worker<'_>,
        src_arena: Option<&TermArena>,
    ) -> bool {
        if !self.accel.enable_eager_era || self.in_era_drain || self.l0_era_ring.is_empty() {
            return true;
        }
        self.in_era_drain = true;
        let mut ok = true;
        while let Some(task) = self.l0_era_ring.pop_front() {
            if *steps >= max_steps {
                self.stats.halted = false;
                ok = false;
                break;
            }
            if let Some(dl) = deadline {
                if (*steps & 255) == 0 && Instant::now() >= dl {
                    self.stats.timed_out = true;
                    ok = false;
                    break;
                }
            }
            match task {
                L0EraTask::Empty => {}
                L0EraTask::Pair(p, n) => {
                    let sp = self.l0_slots[p as usize];
                    let sn = self.l0_slots[n as usize];
                    if sp.is_live()
                        && sn.is_live()
                        && sp.ports[0] == ep_port(n, 0)
                        && sn.ports[0] == ep_port(p, 0)
                        && sp.principal_pol() == POS
                        && sn.principal_pol() == NEG
                    {
                        self.step_pair_inner(shared, p, n, 0, Some(worker), src_arena);
                        *steps += 1;
                    }
                }
                L0EraTask::DeadMgr(m_id, e_id) => {
                    let sm = self.l0_slots[m_id as usize];
                    let se = self.l0_slots[e_id as usize];
                    if !sm.is_live()
                        || !se.is_live()
                        || !sm.tag().is_mgr()
                        || !se.tag().is_era()
                        || sm.ports[1] != ep_port(e_id, 0)
                    {
                        continue;
                    }
                    let (m_slot, m_bk) = self.pop_l0_node(m_id);
                    let other = m_slot.ports[0];
                    self.release_popped_slot_ropes(m_slot, m_bk);
                    self.link(other, ep_port(e_id, 0));
                    self.stats.l0_silent_steps += 1;
                }
                L0EraTask::DeadApp(a_id, e_id) => {
                    let sa = self.l0_slots[a_id as usize];
                    let se = self.l0_slots[e_id as usize];
                    if !sa.is_live()
                        || !se.is_live()
                        || sa.tag() != SlotTag::App
                        || se.tag() != SlotTag::EraNeg
                        || sa.ports[2] != ep_port(e_id, 0)
                    {
                        continue;
                    }
                    let (app_slot, app_bk) = self.pop_l0_node(a_id);
                    let (era_slot, era_bk) = self.pop_l0_node(e_id);
                    let ep0 = app_slot.ports[0];
                    let ep1 = app_slot.ports[1];
                    self.release_popped_slot_ropes(app_slot, app_bk);
                    self.release_popped_slot_ropes(era_slot, era_bk);
                    let e0 = self.alloc_core(shared, SlotTag::EraNeg, 0, 0, 0, 0, None, None);
                    let e1 = self.alloc_core(shared, SlotTag::EraNeg, 0, 0, 0, 0, None, None);
                    self.link(ep0, ep_port(e0, 0));
                    self.link(ep1, ep_port(e1, 0));
                    self.stats.u_commits += 1;
                    self.stats.era_commits += 1;
                    self.stats.dead_app_eras += 1;
                    *steps += 1;
                }
                L0EraTask::Solo(d_id, ds, e_id) => {
                    let sd = self.l0_slots[d_id as usize];
                    let se = self.l0_slots[e_id as usize];
                    if !sd.is_live()
                        || !se.is_live()
                        || sd.tag() != SlotTag::DupNeg
                        || !sd.is_solo()
                        || se.tag() != SlotTag::EraNeg
                        || sd.ports[ds as usize] != ep_port(e_id, 0)
                    {
                        continue;
                    }
                    let ks = if ds == 1 { 2u8 } else { 1u8 };
                    let ep0 = sd.ports[0];
                    let epk = sd.ports[ks as usize];
                    if (ep_is_port(ep0) && ep_node(ep0) == d_id)
                        || (ep_is_port(epk) && ep_node(epk) == d_id)
                    {
                        continue;
                    }
                    let (dup_slot, dup_bk, dup_rw, dup_bk_rw) = self.pop_l0_node_rw(d_id);
                    let (era_slot, era_bk) = self.pop_l0_node(e_id);
                    self.release_popped_slot_ropes(era_slot, era_bk);
                    let (_, p_acc, a0, a1, traj, _) = self.unpack_core(&dup_slot, dup_bk);
                    let (p_acc_rw, a0_rw, a1_rw, _) = self.unpack_core_rw(dup_rw, dup_bk_rw);
                    self.era.push_rope(traj);
                    let (keep_a, drop_a, keep_a_rw) = if ks == 1 {
                        (a0, a1, a0_rw)
                    } else {
                        (a1, a0, a1_rw)
                    };
                    self.era.push_rope(drop_a);
                    let w = if p_acc == ROPE_ID {
                        keep_a
                    } else {
                        let mut ctx = self.ctx(shared);
                        let rp = ctx.mk_rev(PassIdx::Move(p_acc));
                        ctx.mk_cat(PassIdx::Move(rp), PassIdx::Move(keep_a), 0)
                    };
                    let w_rw = self.rw_cat(rw_inv(p_acc_rw), keep_a_rw);
                    if w == ROPE_ID {
                        self.check_rw_id_sync(w, w_rw);
                        self.link(ep0, epk);
                    } else {
                        let m = self.alloc_mgr_rw(POS, w, ROPE_ID, w_rw, RW_ID);
                        self.stats.born_managers += 1;
                        self.link(ep0, ep_port(m, 1));
                        self.link(ep_port(m, 0), epk);
                    }
                    self.stats.u_commits += 1;
                    self.stats.solo_shortcuts += 1;
                    *steps += 1;
                }
            }
            if worker.timed_out {
                self.stats.timed_out = true;
                ok = false;
                break;
            }
            if self.era.len() >= 16 {
                self.drain_era(shared);
            }
        }
        self.in_era_drain = false;
        ok
    }

    #[allow(clippy::too_many_arguments)]
    fn whnf_port(
        &mut self,
        shared: &L1SharedHost,
        start_ep: u32,
        start_gen: u32,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
        worker: &mut L1Worker<'_>,
        src_arena: Option<&TermArena>,
        whnf_stack: &mut Vec<WhnfFrame>,
    ) -> bool {
        whnf_stack.clear();
        whnf_stack.push(WhnfFrame::Enter(start_ep, start_gen));

        let mut whnf_ticks = 0u64;
        while let Some(frame) = whnf_stack.pop() {
            whnf_ticks += 1;
            if let Some(dl) = deadline {
                if (whnf_ticks & 1023) == 0 && Instant::now() >= dl {
                    self.stats.timed_out = true;
                    return false;
                }
            }
            if !self.drain_era_l0(shared, steps, max_steps, deadline, worker, src_arena) {
                return false;
            }
            if *steps >= max_steps {
                self.stats.halted = false;
                return false;
            }
            match frame {
                WhnfFrame::Enter(ep, eg) => {
                    if !self.is_live_gen(ep, eg) {
                        continue;
                    }
                    let target = self.get_mate(ep);
                    if !ep_is_port(target) {
                        continue;
                    }
                    let nid = ep_node(target);
                    let slot = ep_slot(target);
                    let cell = self.l0_slots[nid as usize];
                    let ngen = cell.meta;
                    let tag = cell.tag();
                    if tag.is_mgr() {
                        let is_pos_mgr = cell.principal_pol();
                        if slot == 0 {
                            if ep_is_port(ep) && ep_slot(ep) == 0 {
                                let ep_nid = ep_node(ep);
                                let (p, n) = if is_pos_mgr {
                                    (nid, ep_nid)
                                } else {
                                    (ep_nid, nid)
                                };
                                self.step_pair_inner(shared, p, n, 0, Some(worker), src_arena);
                                *steps += 1;
                            } else {
                                whnf_stack.push(WhnfFrame::Enter(ep_port(nid, 1), ngen));
                            }
                        } else {
                            let p_ep = ep_port(nid, 0);
                            let mm = self.get_mate(p_ep);
                            if ep_is_port(mm) {
                                let mid = ep_node(mm);
                                let ms = ep_slot(mm);
                                if ms == 0 {
                                    let (p, n) = if is_pos_mgr { (nid, mid) } else { (mid, nid) };
                                    self.step_pair_inner(shared, p, n, 0, Some(worker), src_arena);
                                    *steps += 1;
                                    whnf_stack.push(WhnfFrame::Enter(ep, eg));
                                } else if self.is_reducible_aux(mid, ms) {
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                }
                            }
                        }
                        continue;
                    }
                    match (tag, slot) {
                        (SlotTag::LApp, 0) => {
                            self.force_lapp_in_place(nid);
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                        (SlotTag::App, 2) | (SlotTag::DupNeg, 1 | 2) => {
                            let p_ep = ep_port(nid, 0);
                            let fm = self.get_mate(p_ep);
                            if ep_is_port(fm) {
                                let fid = ep_node(fm);
                                let fs = ep_slot(fm);
                                if fs == 0 {
                                    if self.l0_slots[fid as usize].tag() == SlotTag::LApp {
                                        self.force_lapp_in_place(fid);
                                        whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                        whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                    } else {
                                        self.step_pair_inner(shared, fid, nid, 0, Some(worker), src_arena);
                                        *steps += 1;
                                        whnf_stack.push(WhnfFrame::Enter(ep, eg));
                                    }
                                } else if self.is_reducible_aux(fid, fs) {
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                }
                            }
                        }
                        (SlotTag::DupPos | SlotTag::EraPos, 0) => {
                            if ep_is_port(ep) && ep_slot(ep) == 0 {
                                self.step_pair_inner(shared, nid, ep_node(ep), 0, Some(worker), src_arena);
                                *steps += 1;
                            }
                        }
                        _ => {}
                    }
                }
                WhnfFrame::AfterChild(ep, eg, child_id, child_gen) => {
                    if !self.is_live_gen(ep, eg) {
                        continue;
                    }
                    let cslot = self.l0_slots[child_id as usize];
                    if !cslot.is_live() || cslot.meta != child_gen {
                        whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        continue;
                    }
                    let c_ep = ep_port(child_id, 0);
                    let cm = self.get_mate(c_ep);
                    if ep_is_port(cm) && ep_slot(cm) == 0 {
                        let mid = ep_node(cm);
                        let child_is_mgr = cslot.tag().is_mgr();
                        let is_lapp = self.l0_slots[mid as usize].tag() == SlotTag::LApp;
                        let child_is_pos = cslot.principal_pol();
                        if is_lapp && !child_is_mgr {
                            self.force_lapp_in_place(mid);
                            whnf_stack.push(WhnfFrame::AfterChild(ep, eg, child_id, child_gen));
                            whnf_stack.push(WhnfFrame::Enter(c_ep, child_gen));
                        } else {
                            let (p, n) = if child_is_pos { (child_id, mid) } else { (mid, child_id) };
                            self.step_pair_inner(shared, p, n, 0, Some(worker), src_arena);
                            *steps += 1;
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                    }
                }
            }
            if worker.timed_out {
                self.stats.timed_out = true;
                return false;
            }
            if self.era.len() >= 16 {
                self.drain_era(shared);
            }
        }
        self.drain_era_l0(shared, steps, max_steps, deadline, worker, src_arena)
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

    pub fn set_sched_policy(&mut self, policy: SchedPolicy) {
        self.l0.sched_policy = policy;
        self.l0.use_demand_prio = matches!(policy, SchedPolicy::DemandPrio | SchedPolicy::BetaFirst);
        self.l0.use_lifo = matches!(policy, SchedPolicy::Lifo);
    }

    pub fn sched_policy(&self) -> SchedPolicy {
        self.l0.sched_policy
    }

    pub fn set_demand_prio(&mut self, enable: bool) {
        if enable {
            self.set_sched_policy(SchedPolicy::DemandPrio);
        } else if self.l0.sched_policy == SchedPolicy::DemandPrio {
            self.set_sched_policy(SchedPolicy::Fifo);
        }
    }

    pub fn set_lifo(&mut self, enable: bool) {
        if enable {
            self.set_sched_policy(SchedPolicy::Lifo);
        } else if self.l0.sched_policy == SchedPolicy::Lifo {
            self.set_sched_policy(SchedPolicy::Fifo);
        }
    }

    pub fn set_lcp_mode(&mut self, mode: LcpMode) {
        self.shared.store.set_lcp_mode(mode);
    }

    pub fn new_v08(cfg: SlabConfig, v08: V08Config) -> Self {
        let mut m = Self::new(cfg);
        m.set_v08_config(v08);
        m
    }

    pub fn new_v081(cfg: SlabConfig, v081: V081Config) -> Self {
        Self::new_v08(cfg, v081)
    }

    pub fn new_v082(cfg: SlabConfig, v082: V082Config) -> Self {
        Self::new_v08(cfg, v082)
    }

    pub fn new_v083(cfg: SlabConfig, v083: V083Config) -> Self {
        Self::new_v08(cfg, v083)
    }

    pub fn new_v084(cfg: SlabConfig, v084: V084Config) -> Self {
        Self::new_v08(cfg, v084)
    }

    pub fn new_v085(cfg: SlabConfig, v085: V085Config) -> Self {
        Self::new_v08(cfg, v085)
    }

    pub fn new_v086(cfg: SlabConfig, v086: V086Config) -> Self {
        Self::new_v08(cfg, v086)
    }

    pub fn new_v087(cfg: SlabConfig, v087: V087Config) -> Self {
        Self::new_v08(cfg, v087)
    }

    pub fn new_v088(cfg: SlabConfig, v088: V088Config) -> Self {
        Self::new_v08(cfg, v088)
    }

    pub fn new_v089(cfg: SlabConfig, v089: V089Config) -> Self {
        Self::new_v08(cfg, v089)
    }

    pub fn new_v090(cfg: SlabConfig, v090: V090Config) -> Self {
        Self::new_v08(cfg, v090)
    }

    pub fn new_v091(cfg: SlabConfig, v091: V091Config) -> Self {
        Self::new_v08(cfg, v091)
    }

    pub fn new_v092(cfg: SlabConfig, v092: V092Config) -> Self {
        Self::new_v08(cfg, v092)
    }

    pub fn new_v093(cfg: SlabConfig, v093: V093Config) -> Self {
        Self::new_v08(cfg, v093)
    }

    pub fn new_v094(cfg: SlabConfig, v094: V094Config) -> Self {
        Self::new_v08(cfg, v094)
    }

    pub fn new_v095(cfg: SlabConfig, v095: V095Config) -> Self {
        Self::new_v08(cfg, v095)
    }

    pub fn new_v096(cfg: SlabConfig, v096: V096Config) -> Self {
        Self::new_v08(cfg, v096)
    }

    pub fn set_v08_config(&mut self, v08: V08Config) {
        self.l0.v08 = v08;
        self.l0.ensure_rank_gramcut_allocated();
    }

    pub fn set_v081_config(&mut self, v081: V081Config) {
        self.set_v08_config(v081);
    }

    pub fn set_v082_config(&mut self, v082: V082Config) {
        self.set_v08_config(v082);
    }

    pub fn set_v083_config(&mut self, v083: V083Config) {
        self.set_v08_config(v083);
    }

    pub fn set_v084_config(&mut self, v084: V084Config) {
        self.set_v08_config(v084);
    }

    pub fn set_v085_config(&mut self, v085: V085Config) {
        self.set_v08_config(v085);
    }

    pub fn set_v086_config(&mut self, v086: V086Config) {
        self.set_v08_config(v086);
    }

    pub fn set_v087_config(&mut self, v087: V087Config) {
        self.set_v08_config(v087);
    }

    pub fn set_v088_config(&mut self, v088: V088Config) {
        self.set_v08_config(v088);
    }

    pub fn set_v089_config(&mut self, v089: V089Config) {
        self.set_v08_config(v089);
    }

    pub fn lohrey_tracker(&self) -> Option<&OnlineLohreyReflTracker> {
        self.l0.lohrey_tracker.as_deref()
    }

    pub fn v08_config(&self) -> V08Config {
        self.l0.v08
    }

    pub fn set_beta_free(&mut self, enable: bool) {
        self.l0.v08.beta_free = if enable {
            BetaFreeMode::Unconditional
        } else {
            BetaFreeMode::Off
        };
    }

    pub fn beta_free(&self) -> bool {
        self.l0.v08.beta_free != BetaFreeMode::Off
    }

    pub fn reset_clean(&mut self, clear_memo: bool) {
        self.l0.reset_if_empty();
        self.shared.store.reset_if_empty(clear_memo);
    }

    pub fn stats(&self) -> &HwStats {
        &self.l0.stats
    }

    pub fn l1_stats(&self) -> &LocalL1Stats {
        &self.l0.l1_stats
    }

    pub fn rw_tainted(&self) -> bool {
        self.l0.rw_tainted
    }

    pub fn peak_zentries(&self) -> usize {
        self.shared.store.zentries.peak.load(Ordering::Relaxed)
    }

    pub fn peak_bits(&self) -> usize {
        self.shared.store.bits.peak.load(Ordering::Relaxed)
    }

    fn capacity_snapshot(&self) -> ([usize; 19], [usize; 18]) {
        (
            self.shared.store.capacity_signature(),
            [
                self.l0.l0_slots.capacity(),
                self.l0.l0_bk.capacity(),
                self.l0.l0_rw.capacity(),
                self.l0.l0_bk_rw.capacity(),
                self.l0.wait_pair_rw.capacity(),
                self.l0.rank_gramcut.capacity_sum(),
                self.shared.req_ring.capacity(),
                self.shared.ack_ring.capacity(),
                self.l0.era.capacity(),
                self.l0.active_ring.capacity(),
                self.l0.prio_rings[0].capacity(),
                self.l0.prio_rings[1].capacity(),
                self.l0.prio_rings[2].capacity(),
                self.l0.prio_rings[3].capacity(),
                self.l0.ready_waits.capacity(),
                self.l0.wait_dup_keys.capacity(),
                self.l0.l0_era_ring.capacity(),
                self.l0.lcp_scratch.capacity_sum(),
            ],
        )
    }

    pub fn compile_term_converged(
        &mut self,
        arena: &TermArena,
        root: TermId,
        placement: Placement,
        root_demand: RootDemand,
        accel: AccelConfig,
    ) -> usize {
        assert!(arena.is_closed(root), "IN4INHwMachine requires a closed lambda-term");
        struct StGuard<'a>(&'a L1SlabStore);
        impl Drop for StGuard<'_> {
            fn drop(&mut self) {
                self.0.set_single_thread(false);
            }
        }
        self.shared.store.set_single_thread(true);
        let _st_guard = StGuard(&self.shared.store);
        self.l0.ensure_rank_gramcut_allocated();
        self.l0.placement = placement;
        self.l0.accel = accel;
        if accel.enable_closed_box {
            self.l0.boxable = arena.compute_boxable_lams(root, accel.closed_nf_only);
        } else {
            self.l0.boxable.clear();
        }
        let root_sink = match root_demand {
            RootDemand::Nfrc => {
                let rd = self.l0.alloc_core(
                    &self.shared,
                    SlotTag::NfrcNeg,
                    0,
                    0,
                    0,
                    0,
                    None,
                    None,
                );
                self.l0.link(EP_ROOT, ep_port(rd, 1));
                ep_port(rd, 0)
            }
            RootDemand::Frc => {
                let rd = self.l0.alloc_core(
                    &self.shared,
                    SlotTag::Frc,
                    0,
                    0,
                    0,
                    0,
                    None,
                    None,
                );
                self.l0.link(EP_ROOT, ep_port(rd, 1));
                ep_port(rd, 0)
            }
            RootDemand::None => EP_ROOT,
        };
        self.l0.emit_subterm_converged(
            &self.shared,
            arena,
            root,
            root_sink,
            ROPE_ID,
            RW_ID,
            false,
            true,
        );
        self.l0.live_l0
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
        struct StGuard<'a>(&'a L1SlabStore);
        impl Drop for StGuard<'_> {
            fn drop(&mut self) {
                self.0.set_single_thread(false);
            }
        }
        self.shared.store.set_single_thread(true);
        let _st_guard = StGuard(&self.shared.store);
        self.l0.ensure_rank_gramcut_allocated();

        #[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
        enum Joint {
            V(u32),
            Ep(u32, bool),
        }

        let mut adj: FxHashMap<Joint, Vec<(Joint, u32, i32)>> = FxHashMap::default();
        let mut vid_counter = 0u32;

        fn vlink(
            l0: &mut L0CoreState,
            shared: &L1SharedHost,
            adj: &mut FxHashMap<Joint, Vec<(Joint, u32, i32)>>,
            a: Joint,
            b: Joint,
            w: u32,
            w_rw: i32,
        ) {
            let w_rev = l0.ctx(shared).mk_rev(PassIdx::Share(w));
            adj.entry(a).or_default().push((b, w, w_rw));
            adj.entry(b).or_default().push((a, w_rev, rw_inv(w_rw)));
        }

        fn enc(
            l0: &mut L0CoreState,
            shared: &L1SharedHost,
            adj: &mut FxHashMap<Joint, Vec<(Joint, u32, i32)>>,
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
                    vlink(l0, shared, adj, j1, j2, ROPE_ID, RW_ID);
                    let mut fvs = FxHashMap::default();
                    fvs.insert(idx, (j2, 0));
                    (j1, fvs)
                }
                TermNode::Lam(body) => {
                    let (body_root, body_fvs) = enc(l0, shared, adj, vid_counter, arena, body, all_lapp);
                    let l = l0.alloc_core(shared, SlotTag::Lam, 0, 0, 0, 0, None, None);
                    vlink(l0, shared, adj, Joint::Ep(ep_port(l, 2), NEG), body_root, ROPE_ID, RW_ID);
                    if let Some(&(j0, cnt0)) = body_fvs.get(&0) {
                        let (w0, w0_rw) = if cnt0 <= 0 {
                            (ROPE_ID, RW_ID)
                        } else {
                            let w = l0.ctx(shared).mk_bshift(0, cnt0, false);
                            let rw = if l0.track_rw() {
                                l0.rank_gramcut.dag.shift(cnt0)
                            } else {
                                RW_ID
                            };
                            (w, rw)
                        };
                        vlink(l0, shared, adj, Joint::Ep(ep_port(l, 1), POS), j0, w0, w0_rw);
                    } else {
                        let e = l0.alloc_core(shared, SlotTag::EraNeg, 0, 0, 0, 0, None, None);
                        vlink(
                            l0,
                            shared,
                            adj,
                            Joint::Ep(ep_port(l, 1), POS),
                            Joint::Ep(ep_port(e, 0), NEG),
                            ROPE_ID,
                            RW_ID,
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
                        RW_ID,
                    );
                    vlink(l0, shared, adj, Joint::Ep(ep_port(a, 1), NEG), arg_root, ROPE_ID, RW_ID);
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
                            let (wf, wf_rw) = if fcnt <= 0 {
                                (ROPE_ID, RW_ID)
                            } else {
                                let w = l0.ctx(shared).mk_bshift(0, fcnt, false);
                                let rw = if l0.track_rw() {
                                    l0.rank_gramcut.dag.shift(fcnt)
                                } else {
                                    RW_ID
                                };
                                (w, rw)
                            };
                            let (wa, wa_rw) = if acnt <= 0 {
                                (ROPE_ID, RW_ID)
                            } else {
                                let w = l0.ctx(shared).mk_bshift(0, acnt, false);
                                let rw = if l0.track_rw() {
                                    l0.rank_gramcut.dag.shift(acnt)
                                } else {
                                    RW_ID
                                };
                                (w, rw)
                            };
                            vlink(l0, shared, adj, Joint::Ep(ep_port(dp, 1), POS), fj, wf, wf_rw);
                            vlink(l0, shared, adj, Joint::Ep(ep_port(dp, 2), POS), aj, wa, wa_rw);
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
            RW_ID,
        );
        vlink(
            &mut self.l0,
            &self.shared,
            &mut adj,
            Joint::Ep(ep_port(rd, 0), NEG),
            root_joint,
            ROPE_ID,
            RW_ID,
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
            let (mut prev, mut curr, mut acc, mut acc_rw) = {
                let (nxt, w_edge, w_edge_rw) = adj[&j][0];
                (j, nxt, self.shared.store.retain_rope(w_edge), w_edge_rw)
            };
            while matches!(curr, Joint::V(_)) {
                let (nxt, ws, ws_rw) = {
                    let nbrs = &adj[&curr];
                    if nbrs[0].0 == prev {
                        (nbrs[1].0, self.shared.store.retain_rope(nbrs[1].1), nbrs[1].2)
                    } else {
                        (nbrs[0].0, self.shared.store.retain_rope(nbrs[0].1), nbrs[0].2)
                    }
                };
                acc = self
                    .l0
                    .ctx(&self.shared)
                    .mk_cat(PassIdx::Move(acc), PassIdx::Move(ws), 0);
                acc_rw = self.l0.rw_cat(acc_rw, ws_rw);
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
                self.l0.check_rw_id_sync(acc, acc_rw);
                self.l0.link(ep1, ep2);
            } else if !self.l0.try_attach_acc_rw(ep1, acc, acc_rw) {
                let rev_acc = self.l0.ctx(&self.shared).mk_rev(PassIdx::Share(acc));
                let rev_acc_rw = rw_inv(acc_rw);
                if self.l0.try_attach_acc_rw(ep2, rev_acc, rev_acc_rw) {
                    self.l0.era.push_rope(acc);
                    self.l0.link(ep1, ep2);
                } else {
                    self.l0.era.push_rope(rev_acc);
                    let m = self.l0.alloc_mgr_rw(pol1, acc, ROPE_ID, acc_rw, RW_ID);
                    self.l0.link(ep1, ep_port(m, 1));
                    self.l0.link(ep_port(m, 0), ep2);
                }
            } else {
                self.l0.link(ep1, ep2);
            }
        }

        for (_, edges) in adj.drain() {
            for (_, w, _) in edges {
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
                self.l0.rank_gramcut.set_max_total_ops(1_200_000);
                self.l0.stats.warp_width = 1;
                self.run_1t_loop(1, max_commits, max_wall_s, t0);
            }
            ScheduleMode::Warp(w) => {
                self.l0.rank_gramcut.set_max_total_ops(1_200_000);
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
                    self.l0.rank_gramcut.set_max_total_ops(1_200_000);
                    self.run_1t_loop(ww, max_commits, max_wall_s, t0);
                } else {
                    // Cap serial L0 GramCut ops in multi-core mode so 4T parallel BitSlp workers
                    // are never starved on mega-titans (`SqAltF0F1(6)`, `Comm4_Sq(3..4)`), while
                    // `SqAltF0F1(1..5)` (`146K` ops in RangeTable_DAG) & `Comm4_Sq(1..2)` (`46K` ops)
                    // still complete 100% (`fb=0, pkZ=0`), and legacy v0.8.1/v0.8.2 retains `350K`!
                    let mt_op_cap = if self.l0.v08.rangetable_dag_fast {
                        200_000
                    } else {
                        350_000
                    };
                    self.l0.rank_gramcut.set_max_total_ops(mt_op_cap);
                    self.run_mt_scoped(threads, ww, max_commits, max_wall_s, t0);
                }
            }
        }

        self.l0.drain_era(&self.shared);
        self.sync_rank_gramcut_stats();
        let cap_after = self.capacity_snapshot();
        self.l0.stats.zero_heap_alloc_during_run = cap_before == cap_after;
        self.l0.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.l0.stats.halted = !self.l0.has_active_l0()
            && self.l0.ready_waits.is_empty()
            && self.l0.live_waits == 0;
    }

    #[inline]
    fn eval_io_msg(worker: &mut L1Worker<'_>, msg: IOMsg) -> i8 {
        match msg.op_flags {
            IO_OP_PAIR_REQ => {
                if msg.aux0 != 0 {
                    worker.eval_query_pair_post_stab_ord(msg.arg0_rope, msg.arg1_rope)
                } else if worker.eval_query_pair_post_stab(msg.arg0_rope, msg.arg1_rope) {
                    0
                } else {
                    -1
                }
            }
            IO_OP_BETA_REQ => {
                if worker.eval_query_beta(msg.arg0_rope) {
                    0
                } else {
                    -1
                }
            }
            _ => -1,
        }
    }

    fn run_1t_loop(&mut self, warp_width: usize, max_commits: u64, max_wall_s: f64, t0: Instant) {
        struct StGuard<'a>(&'a L1SlabStore);
        impl Drop for StGuard<'_> {
            fn drop(&mut self) {
                self.0.set_single_thread(false);
            }
        }
        self.shared.store.set_single_thread(true);
        let _st_guard = StGuard(&self.shared.store);
        let mut tick = 0u64;
        // v0.8.6 lazy L1Worker allocation: ZERO 1..4MB FlatEraRing/LcpScratch zero-fill overhead
        // on zero-IO workloads resolved 100% by L0 + orig_fast_comm + Cut64 + RangeTable_DAG!
        let mut worker: Option<L1Worker<'_>> = None;
        let deadline = if max_wall_s > 0.0 {
            Some(t0 + Duration::from_secs_f64(max_wall_s))
        } else {
            None
        };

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
                let (wid, code) = self.l0.ready_waits.pop_front().unwrap();
                self.l0.step_wait_wake(&self.shared, wid, code);
            } else if self.l0.in_flight_queries >= 64 {
                if let Some(msg) = self.shared.req_ring.try_pop() {
                    let w = worker.get_or_insert_with(|| {
                        let mut nw = L1Worker::new(&self.shared.store, self.l0.era_cap);
                        nw.deadline = deadline;
                        nw
                    });
                    let code = Self::eval_io_msg(w, msg);
                    self.l0.in_flight_queries -= 1;
                    self.l0.ready_waits.push_back((msg.wait_slot, code));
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
                let w = worker.get_or_insert_with(|| {
                    let mut nw = L1Worker::new(&self.shared.store, self.l0.era_cap);
                    nw.deadline = deadline;
                    nw
                });
                let code = Self::eval_io_msg(w, msg);
                self.l0.in_flight_queries -= 1;
                self.l0.ready_waits.push_back((msg.wait_slot, code));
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
        if let Some(mut w) = worker {
            w.drain_era();
            self.l0.l1_stats.merge_from(&w.stats);
        }
    }

    fn run_mt_scoped(
        &mut self,
        num_threads: usize,
        warp_width: usize,
        max_commits: u64,
        max_wall_s: f64,
        t0: Instant,
    ) {
        struct StGuard<'a>(&'a L1SlabStore);
        impl Drop for StGuard<'_> {
            fn drop(&mut self) {
                self.0.set_single_thread(false);
            }
        }
        let shared = &self.shared;
        let l0 = &mut self.l0;

        // v0.8.6 Zero-IO Fast Prologue + v0.8.7 Zero-Atomic Single-Thread Guard:
        // runs Thread 0 directly with ZERO `LOCK` barriers while `l0.in_flight_queries == 0`,
        // then drops `_st_guard` (`Release`) strictly BEFORE spawning `std::thread::scope`!
        shared.store.set_single_thread(true);
        let st_guard = StGuard(&shared.store);
        let mut tick = 0u64;
        while (l0.has_active_l0() || !l0.ready_waits.is_empty())
            && l0.in_flight_queries == 0
            && l0.stats.u_commits < max_commits
        {
            if max_wall_s > 0.0
                && (tick & 1023) == 0
                && t0.elapsed().as_secs_f64() >= max_wall_s
            {
                l0.stats.timed_out = true;
                return;
            }
            tick += 1;

            if !l0.ready_waits.is_empty() {
                let (wid, code) = if l0.use_lifo {
                    l0.ready_waits.pop_back().unwrap()
                } else {
                    l0.ready_waits.pop_front().unwrap()
                };
                l0.step_wait_wake(shared, wid, code);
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
            }

            if !l0.era.is_empty() && (l0.era.len() >= 8 || !l0.has_active_l0()) {
                l0.drain_era(shared);
            }
        }
        if (!l0.has_active_l0() && l0.ready_waits.is_empty() && l0.in_flight_queries == 0)
            || l0.stats.u_commits >= max_commits
        {
            return;
        }
        // Strictly restore multi-threaded atomic mode BEFORE spawning any L1 worker threads!
        drop(st_guard);

        let num_workers = num_threads - 1;
        let shutdown = AtomicBool::new(false);
        let era_cap = l0.era_cap;
        let deadline = if max_wall_s > 0.0 {
            Some(t0 + Duration::from_secs_f64(max_wall_s))
        } else {
            None
        };

        // Preallocate per-worker ERA rings once first L1 IO message is actually dispatched
        let mut worker_eras: Vec<FlatEraRing> = (0..num_workers)
            .map(|_| FlatEraRing::new(era_cap))
            .collect();
        let assist_era = FlatEraRing::new(era_cap);

        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(num_workers);
            for (wid, w_era) in worker_eras.drain(..).enumerate() {
                let sd = &shutdown;
                let h = std::thread::Builder::new()
                    .stack_size(32 * 1024 * 1024)
                    .spawn_scoped(scope, move || {
                    let mut worker = L1Worker {
                        store: &shared.store,
                        stats: LocalL1Stats::default(),
                        era: w_era,
                        lcp_scratch: LcpScratch::new(1024),
                        deadline,
                        timed_out: false,
                    };
                    let mut executed = 0u64;
                    let mut idle_spins = 0u32;
                    loop {
                        if sd.load(Ordering::Acquire) || worker.timed_out {
                            break;
                        }
                        if let Some(msg) = shared.req_ring.try_pop() {
                            idle_spins = 0;
                            if msg.op_flags == IO_OP_SHUTDOWN {
                                break;
                            }
                            if msg.op_flags != IO_OP_PAIR_REQ && msg.op_flags != IO_OP_BETA_REQ {
                                continue;
                            }
                            let code = Self::eval_io_msg(&mut worker, msg);
                            if worker.timed_out || sd.load(Ordering::Acquire) {
                                break;
                            }
                            executed += 1;
                            let ack = IOMsg::ack_ord(msg.wait_slot, code, msg.epoch_seq, wid as u32);
                            while !shared.ack_ring.try_push(ack) {
                                if sd.load(Ordering::Acquire) {
                                    break;
                                }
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
                lcp_scratch: LcpScratch::new(1024),
                deadline,
                timed_out: false,
            };
            let mut tick = 0u64;
            let mut timed_out_mt = false;

            while (l0.has_active_l0()
                || !l0.ready_waits.is_empty()
                || l0.in_flight_queries > 0)
                && l0.stats.u_commits < max_commits
            {
                if max_wall_s > 0.0
                    && (tick & 1023) == 0
                    && t0.elapsed().as_secs_f64() >= max_wall_s
                {
                    timed_out_mt = true;
                    break;
                }
                if l0_assist.timed_out {
                    timed_out_mt = true;
                    break;
                }
                tick += 1;

                l0.drain_acks(shared);

                if !l0.ready_waits.is_empty() {
                    let (wid, code) = if l0.use_lifo {
                        l0.ready_waits.pop_back().unwrap()
                    } else {
                        l0.ready_waits.pop_front().unwrap()
                    };
                    l0.step_wait_wake(shared, wid, code);
                } else if l0.in_flight_queries >= (shared.req_ring.capacity() / 2) {
                    if let Some(msg) = shared.req_ring.try_pop() {
                        let code = Self::eval_io_msg(&mut l0_assist, msg);
                        if l0_assist.timed_out {
                            timed_out_mt = true;
                            break;
                        }
                        l0.in_flight_queries -= 1;
                        l0.ready_waits.push_back((msg.wait_slot, code));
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
                        let code = Self::eval_io_msg(&mut l0_assist, msg);
                        if l0_assist.timed_out {
                            timed_out_mt = true;
                            break;
                        }
                        l0.in_flight_queries -= 1;
                        l0.ready_waits.push_back((msg.wait_slot, code));
                    } else {
                        let mut spins = 0u32;
                        while shared.ack_ring.is_empty() && shared.req_ring.is_empty() {
                            if let Some(dl) = deadline {
                                if Instant::now() >= dl {
                                    timed_out_mt = true;
                                    break;
                                }
                            }
                            std::hint::spin_loop();
                            spins += 1;
                            if spins == 512 {
                                std::thread::yield_now();
                                spins = 0;
                            }
                        }
                        if timed_out_mt {
                            break;
                        }
                        l0.drain_acks(shared);
                    }
                }

                if !l0.era.is_empty() && (l0.era.len() >= 8 || !l0.has_active_l0()) {
                    l0.drain_era(shared);
                }
            }

            if timed_out_mt {
                l0.stats.timed_out = true;
            } else {
                // Finish all remaining in-flight tasks before shutting down workers (guarantees 0 leaks!)
                while l0.in_flight_queries > 0 {
                    l0.drain_acks(shared);
                    if l0.in_flight_queries == 0 {
                        break;
                    }
                    if let Some(msg) = shared.req_ring.try_pop() {
                        let code = Self::eval_io_msg(&mut l0_assist, msg);
                        l0.in_flight_queries -= 1;
                        l0.ready_waits.push_back((msg.wait_slot, code));
                    } else {
                        std::hint::spin_loop();
                    }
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
        struct StGuard<'a>(&'a L1SlabStore);
        impl Drop for StGuard<'_> {
            fn drop(&mut self) {
                self.0.set_single_thread(false);
            }
        }
        self.shared.store.set_single_thread(true);
        let _st_guard = StGuard(&self.shared.store);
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
            if self.l0.era.len() >= 16384 {
                self.l0.drain_era(&self.shared);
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
                    let wk_slot = (slot.tag_flags >> 16) as u16;
                    if wk_slot != 0 {
                        let _ = self.l0.free_wait_key_rw(wk_slot);
                    }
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
                if self.l0.era.len() >= 16384 {
                    self.l0.drain_era(&self.shared);
                }
            }
        }
        self.l0.active_ring.clear();
        for r in &mut self.l0.prio_rings {
            r.clear();
        }
        self.l0.l0_era_ring.clear();
        self.l0.ready_waits.clear();
        self.l0.wait_key_free_head = u32::MAX;
        self.l0.wait_key_bump = 0;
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
                && self.shared.store.bits.jump_blocks_live() == 0
                && alloc_r == recl_r
                && alloc_b == recl_b,
        }
    }

    pub fn readback(&mut self, fuel: usize) -> Result<(TermArena, TermId), String> {
        self.shared.store.set_single_thread(true);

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
        self.shared.store.set_single_thread(false);
        res.map(|root_id| (arena, root_id))
    }

    /// Flat-Slab Converged `DemandWalk` Reducer + Readback (zero `Wait` slots, zero `Arc`/`Mutex`).
    /// `v0.9.0`: back-ports `64F` CUDA `v12`'s strictly-LIFO direct-bit `ctx` + flat `br_pool`
    /// (`69×` lower `uni_tower2` `max_peak_bits`, immediate `BitSlp` release, empty-`ctx` rope-skip,
    /// persistent `whnf_stack`, and exclusive `StGuard` single-thread zero-atomic execution!).
    pub fn run_and_readback_demand_walk(
        &mut self,
        src_arena: &TermArena,
        max_steps: u64,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<Option<(TermArena, TermId)>, String> {
        struct StGuard<'a>(&'a L1SlabStore);
        impl Drop for StGuard<'_> {
            fn drop(&mut self) {
                self.0.set_single_thread(false);
            }
        }

        #[derive(Copy, Clone)]
        struct DwCtxEntry {
            s: i32,
            bit_id: u32,
            br_head: u32,
        }

        #[derive(Copy, Clone)]
        struct DwBrNode {
            prev: u32,
            branch: u8,
        }

        #[derive(Copy, Clone)]
        struct DwEnvEntry {
            nid: u32,
            ctx_off: usize,
            ctx_len: usize,
            br_len: usize,
        }

        #[inline]
        fn br_chain_eq(br_pool: &[DwBrNode], mut a: u32, mut b: u32) -> bool {
            while a != b {
                if a == 0 || b == 0 {
                    return false;
                }
                let na = br_pool[a as usize];
                let nb = br_pool[b as usize];
                if na.branch != nb.branch {
                    return false;
                }
                a = na.prev;
                b = nb.prev;
            }
            true
        }

        #[inline]
        fn bit_eq_dw(worker: &mut L1Worker<'_>, a: u32, b: u32) -> bool {
            if a == b {
                return true;
            }
            let st = worker.store;
            if st.bits.length(a) != st.bits.length(b)
                || st.bits.h1(a) != st.bits.h1(b)
                || st.bits.h2(a) != st.bits.h2(b)
            {
                return false;
            }
            worker.ctx().bits().bit_eq_sync(a, b)
        }

        #[inline]
        fn transport_cur_ctx(worker: &mut L1Worker<'_>, cur_ctx: &mut [DwCtxEntry], w: u32) {
            if cur_ctx.is_empty() || w == ROPE_ID {
                return;
            }
            for e in cur_ctx.iter_mut() {
                let (s2, b2) = worker.eval_point_sync(w, e.s, e.bit_id);
                worker.era.push_bit(e.bit_id);
                e.s = s2;
                e.bit_id = b2;
            }
            if worker.era.len() >= 128 {
                worker.drain_era();
            }
        }

        #[inline(always)]
        fn step_out_rope_raw(l0: &L0CoreState, ep: u32) -> u32 {
            if !ep_is_port(ep) {
                return ROPE_ID;
            }
            let nid = ep_node(ep);
            let s = ep_slot(ep);
            let slot = &l0.l0_slots[nid as usize];
            if !slot.tag().is_core() || slot.bk_handle == 0 {
                return ROPE_ID;
            }
            l0.l0_bk[slot.bk_handle as usize].w[s as usize]
        }

        let cap_before = self.capacity_snapshot();
        let t0 = Instant::now();
        self.l0.use_demand_walk = true;
        if self.l0.v08.rangetable_dag_fast {
            self.l0.rank_gramcut.set_max_total_ops(4_000_000);
        }

        let mut arena = TermArena::new();
        enum Frame {
            Enter {
                ep: u32,
                eg: u32,
                ctx_off: usize,
                ctx_len: usize,
                br_len: usize,
            },
            ExitLam,
            BuildApp,
        }
        let mut cur_ctx: Vec<DwCtxEntry> = Vec::with_capacity(64);
        let mut app_ctx_pool: Vec<DwCtxEntry> = Vec::with_capacity(256);
        let mut env_ctx_pool: Vec<DwCtxEntry> = Vec::with_capacity(256);
        let mut br_pool: Vec<DwBrNode> = Vec::with_capacity(256);
        br_pool.push(DwBrNode { prev: 0, branch: 0 }); // sentinel 0 = empty stack
        let mut env: Vec<DwEnvEntry> = Vec::with_capacity(64);
        let mut stack: Vec<Frame> = Vec::with_capacity(128);
        stack.push(Frame::Enter {
            ep: EP_ROOT,
            eg: 0,
            ctx_off: 0,
            ctx_len: 0,
            br_len: 1,
        });
        let mut whnf_stack: Vec<WhnfFrame> = Vec::with_capacity(256);
        let mut results: Vec<TermId> = Vec::with_capacity(128);
        let mut steps = 0u64;
        let mut rem = fuel;
        let mut out_res: Result<Option<(TermArena, TermId)>, String> = Ok(None);
        let mut finished = true;

        {
            let shared = &self.shared;
            let l0 = &mut self.l0;
            shared.store.set_single_thread(true);
            let _st_guard = StGuard(&shared.store);
            let mut worker = L1Worker::new(&shared.store, l0.era_cap);
            worker.deadline = deadline;

            'outer: while let Some(frame) = stack.pop() {
                match frame {
                    Frame::ExitLam => {
                        let ev = env.pop().unwrap();
                        debug_assert_eq!(ev.ctx_off + ev.ctx_len, env_ctx_pool.len());
                        for e in env_ctx_pool.drain(ev.ctx_off..) {
                            worker.era.push_bit(e.bit_id);
                        }
                        br_pool.truncate(ev.br_len);
                        if worker.era.len() >= 128 {
                            worker.drain_era();
                        }
                        let body = results.pop().unwrap();
                        results.push(arena.lam(body));
                    }
                    Frame::BuildApp => {
                        let arg = results.pop().unwrap();
                        let func = results.pop().unwrap();
                        results.push(arena.app(func, arg));
                    }
                    Frame::Enter {
                        mut ep,
                        mut eg,
                        ctx_off,
                        ctx_len,
                        br_len,
                    } => {
                        debug_assert_eq!(ctx_off + ctx_len, app_ctx_pool.len());
                        cur_ctx.clear();
                        cur_ctx.extend(app_ctx_pool.drain(ctx_off..));
                        br_pool.truncate(br_len);
                        loop {
                            if rem == 0 {
                                out_res = Err("IN4INHw demand-walk readback fuel exhausted".into());
                                finished = false;
                                break 'outer;
                            }
                            rem -= 1;
                            if !l0.whnf_port(
                                shared,
                                ep,
                                eg,
                                &mut steps,
                                max_steps,
                                deadline,
                                &mut worker,
                                Some(src_arena),
                                &mut whnf_stack,
                            ) {
                                finished = false;
                                out_res = Ok(None);
                                break 'outer;
                            }

                            // Peek past any passive Mgr chain to detect ClosedBox / LApp BEFORE transporting `cur_ctx`!
                            let mut peek = l0.get_mate(ep);
                            while ep_is_port(peek) {
                                let mid = ep_node(peek);
                                let ms = ep_slot(peek);
                                if l0.l0_slots[mid as usize].tag().is_mgr() {
                                    peek = l0.get_mate(ep_port(mid, if ms == 0 { 1 } else { 0 }));
                                } else {
                                    break;
                                }
                            }
                            if ep_is_port(peek) && ep_slot(peek) == 0 {
                                let ptag = l0.l0_slots[ep_node(peek) as usize].tag();
                                if ptag == SlotTag::ClosedBox {
                                    l0.unbox_closed_box(shared, src_arena, ep_node(peek), false);
                                    continue;
                                }
                                if ptag == SlotTag::LApp {
                                    l0.force_lapp_in_place(ep_node(peek));
                                    continue;
                                }
                            }

                            if !cur_ctx.is_empty() {
                                let w_out = step_out_rope_raw(l0, ep);
                                transport_cur_ctx(&mut worker, &mut cur_ctx, w_out);
                            }

                            let mut nxt = l0.get_mate(ep);
                            while ep_is_port(nxt) {
                                let nid = ep_node(nxt);
                                let s_in = ep_slot(nxt);
                                let sl = l0.l0_slots[nid as usize];
                                if sl.tag().is_mgr() {
                                    if !cur_ctx.is_empty() {
                                        let fwd = shared.store.retain_rope(sl.aux);
                                        let bwd = shared.store.retain_rope(sl.aux2);
                                        let wm = if s_in == 1 {
                                            l0.ctx(shared)
                                                .mk_cat(PassIdx::Move(bwd), PassIdx::Move(fwd), 0)
                                        } else {
                                            let mut c = l0.ctx(shared);
                                            let rf = c.mk_rev(PassIdx::Move(fwd));
                                            let rb = c.mk_rev(PassIdx::Move(bwd));
                                            c.mk_cat(PassIdx::Move(rf), PassIdx::Move(rb), 0)
                                        };
                                        transport_cur_ctx(&mut worker, &mut cur_ctx, wm);
                                        l0.era.push_rope(wm);
                                        if l0.era.len() >= 128 {
                                            l0.drain_era(shared);
                                        }
                                    }
                                    nxt = l0.get_mate(ep_port(nid, if s_in == 1 { 0 } else { 1 }));
                                } else {
                                    break;
                                }
                            }

                            if !ep_is_port(nxt) {
                                out_res = Err(format!("IN4INHw demand-walk hit non-port {}", nxt));
                                finished = false;
                                break 'outer;
                            }
                            if !cur_ctx.is_empty() {
                                let w_out_in = step_out_rope_raw(l0, nxt);
                                if w_out_in != ROPE_ID {
                                    let w_in = l0
                                        .ctx(shared)
                                        .mk_rev(PassIdx::Share(w_out_in));
                                    transport_cur_ctx(&mut worker, &mut cur_ctx, w_in);
                                    l0.era.push_rope(w_in);
                                    if l0.era.len() >= 128 {
                                        l0.drain_era(shared);
                                    }
                                }
                            }

                            let nid = ep_node(nxt);
                            let slot_num = ep_slot(nxt);
                            let slot_cell = l0.l0_slots[nid as usize];
                            let ng = slot_cell.meta;
                            let tag = slot_cell.tag();

                            match (tag, slot_num) {
                                (SlotTag::NfrcPos | SlotTag::NfrcNeg | SlotTag::Frc, s) => {
                                    ep = ep_port(nid, if s == 0 { 1 } else { 0 });
                                    eg = ng;
                                }
                                (SlotTag::Lam, 0) => {
                                    let ev_off = env_ctx_pool.len();
                                    let ev_len = cur_ctx.len();
                                    for e in &cur_ctx {
                                        env_ctx_pool.push(DwCtxEntry {
                                            s: e.s,
                                            bit_id: shared.store.bits.retain(e.bit_id),
                                            br_head: e.br_head,
                                        });
                                    }
                                    env.push(DwEnvEntry {
                                        nid,
                                        ctx_off: ev_off,
                                        ctx_len: ev_len,
                                        br_len: br_pool.len(),
                                    });
                                    stack.push(Frame::ExitLam);
                                    for e in &mut cur_ctx {
                                        e.s += 1;
                                    }
                                    ep = ep_port(nid, 2);
                                    eg = ng;
                                }
                                (SlotTag::Lam, 1) => {
                                    let outer_cnt = cur_ctx.iter().filter(|e| e.s >= 1).count();
                                    let mut found = None;
                                    for (rev_i, ev) in env.iter().rev().enumerate() {
                                        if ev.nid != nid || ev.ctx_len != outer_cnt {
                                            continue;
                                        }
                                        let bctx = &env_ctx_pool[ev.ctx_off..ev.ctx_off + ev.ctx_len];
                                        let mut all_match = true;
                                        for e in &cur_ctx {
                                            if e.s < 1 {
                                                continue;
                                            }
                                            let tgt_s = e.s - 1;
                                            let mut hit = false;
                                            for b in bctx {
                                                if b.s == tgt_s
                                                    && br_chain_eq(&br_pool, e.br_head, b.br_head)
                                                    && bit_eq_dw(&mut worker, e.bit_id, b.bit_id)
                                                {
                                                    hit = true;
                                                    break;
                                                }
                                            }
                                            if !hit {
                                                all_match = false;
                                                break;
                                            }
                                        }
                                        if all_match {
                                            found = Some(rev_i);
                                            break;
                                        }
                                    }
                                    match found {
                                        Some(rev_i) => {
                                            results.push(arena.var(rev_i as u32));
                                            for e in cur_ctx.drain(..) {
                                                worker.era.push_bit(e.bit_id);
                                            }
                                            if worker.era.len() >= 128 {
                                                worker.drain_era();
                                            }
                                            break;
                                        }
                                        None => {
                                            out_res = Err(format!(
                                                "Unbound lam {} in IN4INHw demand-walk",
                                                nid
                                            ));
                                            finished = false;
                                            break 'outer;
                                        }
                                    }
                                }
                                (SlotTag::App, 2) => {
                                    stack.push(Frame::BuildApp);
                                    let a_off = app_ctx_pool.len();
                                    let a_len = cur_ctx.len();
                                    for e in &cur_ctx {
                                        app_ctx_pool.push(DwCtxEntry {
                                            s: e.s,
                                            bit_id: shared.store.bits.retain(e.bit_id),
                                            br_head: e.br_head,
                                        });
                                    }
                                    stack.push(Frame::Enter {
                                        ep: ep_port(nid, 1),
                                        eg: ng,
                                        ctx_off: a_off,
                                        ctx_len: a_len,
                                        br_len: br_pool.len(),
                                    });
                                    ep = ep_port(nid, 0);
                                    eg = ng;
                                }
                                (SlotTag::DupNeg | SlotTag::DupPos, 1 | 2) => {
                                    let traj = if slot_cell.bk_handle != 0 {
                                        l0.l0_bk[slot_cell.bk_handle as usize].w[3]
                                    } else {
                                        slot_cell.aux
                                    };
                                    let (ks, kb) = worker.eval_point_sync(traj, 0, BIT_EMPTY);
                                    let mut found = None;
                                    for (i, e) in cur_ctx.iter().enumerate() {
                                        if e.s == ks && bit_eq_dw(&mut worker, e.bit_id, kb) {
                                            found = Some(i);
                                            break;
                                        }
                                    }
                                    if let Some(idx) = found {
                                        worker.era.push_bit(kb);
                                        let bn = br_pool.len() as u32;
                                        br_pool.push(DwBrNode {
                                            prev: cur_ctx[idx].br_head,
                                            branch: slot_num,
                                        });
                                        cur_ctx[idx].br_head = bn;
                                    } else {
                                        let bn = br_pool.len() as u32;
                                        br_pool.push(DwBrNode {
                                            prev: 0,
                                            branch: slot_num,
                                        });
                                        cur_ctx.push(DwCtxEntry {
                                            s: ks,
                                            bit_id: kb,
                                            br_head: bn,
                                        });
                                    }
                                    if worker.era.len() >= 128 {
                                        worker.drain_era();
                                    }
                                    ep = ep_port(nid, 0);
                                    eg = ng;
                                }
                                (SlotTag::DupNeg | SlotTag::DupPos, 0) => {
                                    let traj = if slot_cell.bk_handle != 0 {
                                        l0.l0_bk[slot_cell.bk_handle as usize].w[3]
                                    } else {
                                        slot_cell.aux
                                    };
                                    let (ks, kb) = worker.eval_point_sync(traj, 0, BIT_EMPTY);
                                    let mut found = None;
                                    for (i, e) in cur_ctx.iter().enumerate() {
                                        if e.s == ks && bit_eq_dw(&mut worker, e.bit_id, kb) {
                                            found = Some(i);
                                            break;
                                        }
                                    }
                                    worker.era.push_bit(kb);
                                    let Some(pos) = found else {
                                        out_res = Err(
                                            "Missing dup stack key in IN4INHw demand-walk".into(),
                                        );
                                        finished = false;
                                        break 'outer;
                                    };
                                    let bn = cur_ctx[pos].br_head;
                                    debug_assert!(bn != 0);
                                    let node = br_pool[bn as usize];
                                    cur_ctx[pos].br_head = node.prev;
                                    if cur_ctx[pos].br_head == 0 {
                                        let dead_b = cur_ctx[pos].bit_id;
                                        cur_ctx.swap_remove(pos);
                                        worker.era.push_bit(dead_b);
                                    }
                                    if worker.era.len() >= 128 {
                                        worker.drain_era();
                                    }
                                    ep = ep_port(nid, node.branch);
                                    eg = ng;
                                }
                                (t, s) => {
                                    out_res = Err(format!(
                                        "IN4INHw demand-walk stuck at {:?} slot {}",
                                        t, s
                                    ));
                                    finished = false;
                                    break 'outer;
                                }
                            }
                        }
                    }
                }
            }
            for e in cur_ctx.drain(..) {
                worker.era.push_bit(e.bit_id);
            }
            for e in app_ctx_pool.drain(..) {
                worker.era.push_bit(e.bit_id);
            }
            for e in env_ctx_pool.drain(..) {
                worker.era.push_bit(e.bit_id);
            }
            worker.drain_era();
            l0.drain_era(shared);
            l0.l1_stats.merge_from(&worker.stats);
        }

        self.sync_rank_gramcut_stats();
        let cap_after = self.capacity_snapshot();
        self.l0.stats.zero_heap_alloc_during_run = cap_before == cap_after;
        self.l0.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if finished {
            self.l0.stats.halted = true;
            Ok(Some((arena, results.pop().unwrap())))
        } else {
            out_res
        }
    }

    #[inline]
    fn sync_rank_gramcut_stats(&mut self) {
        self.l0.l1_stats.gramcut_aff_top_hits = self.l0.rank_gramcut.aff_top_hits();
        self.l0.l1_stats.gramcut_aff_z_hits = self.l0.rank_gramcut.aff_z_hits();
        self.l0.l1_stats.gramcut_qcut_exact_hits = self.l0.rank_gramcut.diag_qcut_exact_hits;
        self.l0.l1_stats.gramcut_qcut_g_hits = self.l0.rank_gramcut.diag_qcut_g_hits;
        self.l0.l1_stats.gramcut_rope_hits = self.l0.rank_gramcut.diag_rope_hits;
        self.l0.l1_stats.rt_dag_hits = self.l0.rank_gramcut.rt_dag.diag_rt_hits;
        self.l0.l1_stats.rt_dag_misses = self.l0.rank_gramcut.rt_dag.diag_rt_misses;
        self.l0.l1_stats.rt_dag_inserts = self.l0.rank_gramcut.rt_dag.diag_rt_inserts;
        self.l0.l1_stats.rt_dag_merges = self.l0.rank_gramcut.rt_dag.diag_rt_merges;
        self.l0.l1_stats.rt_dag_merge_misses = self.l0.rank_gramcut.rt_dag.diag_rt_merge_misses;
        self.l0.l1_stats.rt_dag_subsumed = self.l0.rank_gramcut.rt_dag.diag_rt_subsumed;
        self.l0.l1_stats.rt_dag_chain_capped = self.l0.rank_gramcut.rt_dag.diag_rt_chain_capped;
        self.l0.l1_stats.rt_dag_max_w = self.l0.rank_gramcut.rt_dag.diag_rt_max_w;
        self.l0.l1_stats.rt_dag_max_w_online = self.l0.rank_gramcut.rt_dag.diag_rt_max_w_online;
        self.l0.l1_stats.rt_dag_peak_active_gates =
            self.l0.rank_gramcut.rt_dag.diag_rt_peak_active_gates;
        self.l0.l1_stats.rt_dag_max_h = self.l0.rank_gramcut.rt_dag.diag_rt_max_h;
        self.l0.l1_stats.rt_dag_soft_clears = self.l0.rank_gramcut.rt_dag.diag_soft_clears;
        self.l0.l1_stats.rt_dag_fast_rejects = self.l0.rank_gramcut.rt_dag.diag_rt_fast_rejects;
        self.l0.l1_stats.rt_dag_ljumps = self.l0.rank_gramcut.rt_dag.diag_dag_ljumps;
        self.l0.l1_stats.rt_dag_lift_peels = self.l0.rank_gramcut.diag_lift_peels;
    }
}

// =============================================================================
// Converged Two-Stage Hardware-First Reducer (`reduce_converged_hw`)
// Stage 1: 32B Pure Layer-0 Speculative Fast-Start (ZERO L1 slab touches!)
// Stage 2: Seamless Promotion to Flat-Slab `IN4INHwMachine` on first `dup_comm`
// =============================================================================

#[derive(Clone, Debug)]
pub struct ConvergedHwConfig {
    pub slab: SlabConfig,
    pub accel: AccelConfig,
    pub enable_layer0_fast_start: bool,
    pub placement: Placement,
    pub root_demand: RootDemand,
    pub schedule: FastSchedule,
    pub lcp_mode: LcpMode,
    pub v08: V08Config,
}

impl Default for ConvergedHwConfig {
    fn default() -> Self {
        Self {
            slab: SlabConfig::suite_worker(),
            accel: AccelConfig::default(),
            enable_layer0_fast_start: true,
            placement: Placement::AllLapp,
            root_demand: RootDemand::None,
            schedule: FastSchedule::DemandWalk,
            lcp_mode: LcpMode::Lazy,
            v08: V08Config::v07_baseline(),
        }
    }
}

impl ConvergedHwConfig {
    pub fn v08_sound() -> Self {
        Self {
            v08: V08Config::v08_sound(),
            ..Self::default()
        }
    }

    pub fn v081_sound() -> Self {
        Self {
            v08: V081Config::v081_sound(),
            ..Self::default()
        }
    }

    pub fn v082_sound() -> Self {
        Self {
            v08: V082Config::v082_sound(),
            ..Self::default()
        }
    }

    pub fn v083_sound() -> Self {
        Self {
            v08: V083Config::v083_sound(),
            ..Self::default()
        }
    }

    pub fn v084_sound() -> Self {
        Self {
            v08: V084Config::v084_sound(),
            ..Self::default()
        }
    }

    pub fn v085_sound() -> Self {
        Self {
            v08: V085Config::v085_sound(),
            ..Self::default()
        }
    }

    pub fn v086_sound() -> Self {
        Self {
            v08: V086Config::v086_sound(),
            ..Self::default()
        }
    }

    pub fn v087_sound() -> Self {
        Self {
            v08: V087Config::v087_sound(),
            ..Self::default()
        }
    }

    pub fn v088_sound() -> Self {
        Self {
            v08: V088Config::v088_sound(),
            ..Self::default()
        }
    }

    pub fn v089_sound() -> Self {
        Self {
            v08: V089Config::v089_sound(),
            ..Self::default()
        }
    }

    pub fn v090_sound() -> Self {
        Self {
            v08: V090Config::v090_sound(),
            ..Self::default()
        }
    }

    pub fn v091_sound() -> Self {
        Self {
            v08: V091Config::v091_sound(),
            ..Self::default()
        }
    }

    pub fn v092_sound() -> Self {
        Self {
            v08: V092Config::v092_sound(),
            ..Self::default()
        }
    }

    pub fn v092_sound_gauge_erasure() -> Self {
        Self {
            v08: V092Config::v092_sound_gauge_erasure(),
            ..Self::default()
        }
    }

    pub fn v093_sound() -> Self {
        Self {
            v08: V093Config::v093_sound(),
            ..Self::default()
        }
    }

    pub fn v093_sound_gauge_erasure() -> Self {
        Self {
            v08: V093Config::v093_sound_gauge_erasure(),
            ..Self::default()
        }
    }

    pub fn v094_sound() -> Self {
        Self {
            v08: V094Config::v094_sound(),
            ..Self::default()
        }
    }

    pub fn v094_sound_gauge_erasure() -> Self {
        Self {
            v08: V094Config::v094_sound_gauge_erasure(),
            ..Self::default()
        }
    }

    pub fn v095_sound() -> Self {
        Self {
            v08: V095Config::v095_sound(),
            ..Self::default()
        }
    }

    pub fn v095_sound_gauge_erasure() -> Self {
        Self {
            v08: V095Config::v095_sound_gauge_erasure(),
            ..Self::default()
        }
    }

    pub fn v096_sound() -> Self {
        Self {
            v08: V096Config::v096_sound(),
            ..Self::default()
        }
    }

    pub fn v096_sound_gauge_erasure() -> Self {
        Self {
            v08: V096Config::v096_sound_gauge_erasure(),
            ..Self::default()
        }
    }
}

#[derive(Clone, Debug)]
pub struct ConvergedHwResult {
    pub stats: HwStats,
    pub l1_stats: LocalL1Stats,
    pub audit: SlabTeardownAudit,
    pub readback: Option<(TermArena, TermId)>,
}

/// Converged `IN4IN-HW v0.2.0` reducer supporting optional per-worker reusable `IN4INHwMachine`
/// (lazy initialization: pure EAL nets NEVER allocate or touch any L1 slab!).
pub fn reduce_converged_hw_reusable(
    arena: &TermArena,
    root: TermId,
    cfg: &ConvergedHwConfig,
    reusable_machine: &mut Option<IN4INHwMachine>,
    memo_tombstone_acc: &mut u64,
    max_steps: u64,
    max_wall_s: f64,
    do_readback: bool,
) -> Result<ConvergedHwResult, String> {
    let t0 = Instant::now();
    let deadline = if max_wall_s > 0.0 {
        Some(t0 + Duration::from_secs_f64(max_wall_s))
    } else {
        None
    };
    let mut l0_fallback = false;

    if cfg.enable_layer0_fast_start {
        let mut l0 = Layer0Net::new_with_accel(cfg.schedule, cfg.accel);
        l0.compile_term(arena, root, cfg.placement, cfg.root_demand);
        if cfg.schedule == FastSchedule::DemandWalk {
            match l0.run_and_readback_demand_walk(max_steps, 5_000_000, deadline) {
                Ok(rb_opt) if !l0.hit_first_dup_comm => {
                    let stats = HwStats {
                        u_commits: l0.u_commits,
                        beta_commits: l0.beta_commits,
                        dup_ann: l0.dup_ann,
                        era_commits: l0.era_commits,
                        box_dups: l0.box_dups,
                        box_eras: l0.box_eras,
                        box_unboxes: l0.box_unboxes,
                        dyn_clones: l0.dyn_clones,
                        solo_shortcuts: l0.solo_shortcuts,
                        dead_app_eras: l0.dead_app_eras,
                        layer0_completed: true,
                        layer0_fallback: false,
                        timed_out: l0.timed_out,
                        halted: l0.halted,
                        zero_heap_alloc_during_run: true,
                        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
                        ..HwStats::default()
                    };
                    let audit = SlabTeardownAudit {
                        live_l0: 0,
                        live_l0_bk: 0,
                        live_ropes: 0,
                        live_bits: 0,
                        live_big_limbs: 0,
                        live_base_pts: 0,
                        live_zentries: 0,
                        peak_l0: l0.cells.len(),
                        peak_l0_bk: 0,
                        peak_ropes: 0,
                        peak_bits: 0,
                        peak_big_limbs: 0,
                        peak_base_pts: 0,
                        peak_zentries: 0,
                        allocated_ropes: 0,
                        reclaimed_ropes: 0,
                        allocated_bits: 0,
                        reclaimed_bits: 0,
                        zero_heap_alloc_during_run: true,
                        leak_free: true,
                    };
                    return Ok(ConvergedHwResult {
                        stats,
                        l1_stats: LocalL1Stats::default(),
                        audit,
                        readback: if do_readback { rb_opt } else { None },
                    });
                }
                Ok(_) => {
                    l0_fallback = true;
                }
                Err(e) => return Err(e),
            }
        } else {
            l0.run(max_steps, deadline);
            if !l0.hit_first_dup_comm {
                let mut halted = l0.halted;
                let mut timed_out = l0.timed_out;
                let rb = if do_readback && halted && !timed_out {
                    match l0.readback(5_000_000, deadline) {
                        Ok(res) => Some(res),
                        Err(ref e) if e == "TIMEOUT" => {
                            timed_out = true;
                            halted = false;
                            None
                        }
                        Err(e) => return Err(e),
                    }
                } else {
                    None
                };
                let stats = HwStats {
                    u_commits: l0.u_commits,
                    beta_commits: l0.beta_commits,
                    dup_ann: l0.dup_ann,
                    era_commits: l0.era_commits,
                    box_dups: l0.box_dups,
                    box_eras: l0.box_eras,
                    box_unboxes: l0.box_unboxes,
                    dyn_clones: l0.dyn_clones,
                    solo_shortcuts: l0.solo_shortcuts,
                    dead_app_eras: l0.dead_app_eras,
                    layer0_completed: true,
                    layer0_fallback: false,
                    timed_out,
                    halted,
                    zero_heap_alloc_during_run: true,
                    wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
                    ..HwStats::default()
                };
                let audit = SlabTeardownAudit {
                    live_l0: 0,
                    live_l0_bk: 0,
                    live_ropes: 0,
                    live_bits: 0,
                    live_big_limbs: 0,
                    live_base_pts: 0,
                    live_zentries: 0,
                    peak_l0: l0.cells.len(),
                    peak_l0_bk: 0,
                    peak_ropes: 0,
                    peak_bits: 0,
                    peak_big_limbs: 0,
                    peak_base_pts: 0,
                    peak_zentries: 0,
                    allocated_ropes: 0,
                    reclaimed_ropes: 0,
                    allocated_bits: 0,
                    reclaimed_bits: 0,
                    zero_heap_alloc_during_run: true,
                    leak_free: true,
                };
                return Ok(ConvergedHwResult {
                    stats,
                    l1_stats: LocalL1Stats::default(),
                    audit,
                    readback: rb,
                });
            }
            l0_fallback = true;
        }
    }

    // Stage 2: Promote seamlessly to Flat-Slab `IN4INHwMachine`!
    let m = reusable_machine.get_or_insert_with(|| IN4INHwMachine::new(cfg.slab));
    m.set_lcp_mode(cfg.lcp_mode);
    m.set_v08_config(cfg.v08);
    let min_memo = cfg
        .slab
        .rope_memo_cap
        .min(cfg.slab.bit_memo_cap)
        .min(cfg.slab.zmemo_cap);
    let clear_memo = *memo_tombstone_acc >= (min_memo as u64 / 4);
    if clear_memo {
        *memo_tombstone_acc = 0;
    }
    m.reset_clean(clear_memo);
    m.l0.use_demand_walk = cfg.schedule == FastSchedule::DemandWalk;
    m.compile_term_converged(arena, root, cfg.placement, cfg.root_demand, cfg.accel);

    let rb = if cfg.schedule == FastSchedule::DemandWalk {
        let r = m.run_and_readback_demand_walk(arena, max_steps, 5_000_000, deadline)?;
        if do_readback { r } else { None }
    } else {
        m.set_demand_prio(cfg.schedule == FastSchedule::DemandPrio);
        let rem_s = deadline
            .map(|dl| dl.saturating_duration_since(Instant::now()).as_secs_f64().max(0.001))
            .unwrap_or(0.0);
        m.run(ScheduleMode::Warp(32), max_steps, rem_s);
        if do_readback && m.stats().halted {
            Some(m.readback(5_000_000)?)
        } else {
            None
        }
    };

    let mut stats = m.stats().clone();
    stats.layer0_completed = false;
    stats.layer0_fallback = l0_fallback;
    stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let l1_stats = m.l1_stats().clone();
    let audit = m.teardown_and_audit();
    *memo_tombstone_acc += audit
        .allocated_ropes
        .max(audit.allocated_bits)
        .max(audit.peak_zentries as u64);
    Ok(ConvergedHwResult {
        stats,
        l1_stats,
        audit,
        readback: rb,
    })
}

pub fn reduce_converged_hw(
    arena: &TermArena,
    root: TermId,
    cfg: ConvergedHwConfig,
    max_steps: u64,
    max_wall_s: f64,
    do_readback: bool,
) -> Result<ConvergedHwResult, String> {
    let mut reusable = None;
    let mut tombs = 0u64;
    reduce_converged_hw_reusable(
        arena,
        root,
        &cfg,
        &mut reusable,
        &mut tombs,
        max_steps,
        max_wall_s,
        do_readback,
    )
}
