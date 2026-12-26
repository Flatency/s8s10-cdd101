//! S8S-Style Lock-Free CTL-IO & IO-Ring Subsystems (`slab.rs`) for `IN4IN-HW` (`in4in_gpu_slab_rs`).
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO `Mutex`, ZERO `RwLock`, ZERO `Condvar`,
//! ZERO `HashMap`, ZERO `Arc` per node, ZERO heap allocation after slab initialization!
//!
//! Components:
//! - `IOMsg` (`#[repr(C)]`, 32B POD): explicit S8S-IO request/ack packets (`IO_PAIR` / `IO_BETA`).
//! - `FlatRingBuf`: lock-free Vyukov bounded MPMC ring buffer of `IOMsg`.
//! - `CtlMemoTable`: lock-free open-addressed CAS interning table (`Vec<AtomicU64>`).
//! - `CtlTransTable`: lock-free seqlock-verified flat Transport cache (up to 768-bit offsets, keyed by monotonic UIDs).
//! - `CtlDropCache`: lock-free seqlock-verified flat deque drop-refill cache (keyed by monotonic UIDs).
//! - `FlatEraRing`: fixed-capacity preallocated flat `u64` ring buffer for iterative `CTL_ERA`.

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use crate::bigint::{mix64, FlatOff};

pub const IO_OP_EMPTY: u32 = 0;
pub const IO_OP_PAIR_REQ: u32 = 1;
pub const IO_OP_BETA_REQ: u32 = 2;
pub const IO_OP_ACK_TRUE: u32 = 3;
pub const IO_OP_ACK_FALSE: u32 = 4;
pub const IO_OP_SHUTDOWN: u32 = 5;
/// Three-way pair ack: `COMM` with `p_ja(1) > p_b(1)` (whereas `IO_OP_ACK_FALSE` = `COMM` with `p_ja(1) < p_b(1)` or `BetaQuery` false).
pub const IO_OP_ACK_FALSE_GT: u32 = 6;

/// Explicit S8S-IO request/ack message packet (`#[repr(C)]`, EXACTLY 32 bytes = 8 x u32 POD).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct IOMsg {
    pub op_flags: u32,
    pub wait_slot: u32,
    pub arg0_rope: u32,
    pub arg1_rope: u32,
    pub epoch_seq: u32,
    pub src_lane: u32,
    pub aux0: u32,
    pub aux1: u32,
}

impl IOMsg {
    #[inline(always)]
    pub const fn pair_req(wait_slot: u32, p_ja: u32, p_b: u32, epoch_seq: u32, lane: u32) -> Self {
        Self {
            op_flags: IO_OP_PAIR_REQ,
            wait_slot,
            arg0_rope: p_ja,
            arg1_rope: p_b,
            epoch_seq,
            src_lane: lane,
            aux0: 0,
            aux1: 0,
        }
    }

    #[inline(always)]
    pub const fn beta_req(wait_slot: u32, w_ab: u32, epoch_seq: u32, lane: u32) -> Self {
        Self {
            op_flags: IO_OP_BETA_REQ,
            wait_slot,
            arg0_rope: w_ab,
            arg1_rope: 0,
            epoch_seq,
            src_lane: lane,
            aux0: 0,
            aux1: 0,
        }
    }

    #[inline(always)]
    pub const fn ack(wait_slot: u32, ans: bool, epoch_seq: u32, worker_id: u32) -> Self {
        Self {
            op_flags: if ans { IO_OP_ACK_TRUE } else { IO_OP_ACK_FALSE },
            wait_slot,
            arg0_rope: 0,
            arg1_rope: 0,
            epoch_seq,
            src_lane: worker_id,
            aux0: 0,
            aux1: 0,
        }
    }

    /// Three-way ordering ack for `IO_OP_PAIR_REQ`: `0` = `ANN`, `-1` = `COMM (a < b)`, `+1` = `COMM (a > b)`.
    #[inline(always)]
    pub const fn ack_ord(wait_slot: u32, ord: i8, epoch_seq: u32, worker_id: u32) -> Self {
        Self {
            op_flags: if ord == 0 {
                IO_OP_ACK_TRUE
            } else if ord > 0 {
                IO_OP_ACK_FALSE_GT
            } else {
                IO_OP_ACK_FALSE
            },
            wait_slot,
            arg0_rope: 0,
            arg1_rope: 0,
            epoch_seq,
            src_lane: worker_id,
            aux0: 0,
            aux1: 0,
        }
    }

    #[inline(always)]
    pub const fn shutdown() -> Self {
        Self {
            op_flags: IO_OP_SHUTDOWN,
            wait_slot: 0,
            arg0_rope: 0,
            arg1_rope: 0,
            epoch_seq: 0,
            src_lane: 0,
            aux0: 0,
            aux1: 0,
        }
    }
}

// =============================================================================
// Lock-Free Bounded MPMC Ring Buffer (`FlatRingBuf`, Vyukov Algorithm)
// =============================================================================

struct RingCell {
    seq: AtomicU64,
    w: [AtomicU32; 8],
}

/// Lock-free bounded MPMC ring buffer of 32-byte `IOMsg` packets (ZERO Mutex, ZERO Condvar, ZERO heap growth).
pub struct FlatRingBuf {
    cells: Vec<RingCell>,
    mask: u64,
    enqueue_pos: AtomicU64,
    dequeue_pos: AtomicU64,
}

impl FlatRingBuf {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(64).next_power_of_two();
        let mut cells = Vec::with_capacity(cap);
        for i in 0..cap {
            cells.push(RingCell {
                seq: AtomicU64::new(i as u64),
                w: [
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                    AtomicU32::new(0),
                ],
            });
        }
        Self {
            cells,
            mask: (cap as u64) - 1,
            enqueue_pos: AtomicU64::new(0),
            dequeue_pos: AtomicU64::new(0),
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.cells.capacity()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.enqueue_pos.load(Ordering::Acquire) == self.dequeue_pos.load(Ordering::Acquire)
    }

    #[inline]
    pub fn try_push(&self, msg: IOMsg) -> bool {
        let mut pos = self.enqueue_pos.load(Ordering::Relaxed);
        loop {
            let cell = &self.cells[(pos & self.mask) as usize];
            let seq = cell.seq.load(Ordering::Acquire);
            let dif = (seq as i64).wrapping_sub(pos as i64);
            if dif == 0 {
                match self.enqueue_pos.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        cell.w[0].store(msg.op_flags, Ordering::Relaxed);
                        cell.w[1].store(msg.wait_slot, Ordering::Relaxed);
                        cell.w[2].store(msg.arg0_rope, Ordering::Relaxed);
                        cell.w[3].store(msg.arg1_rope, Ordering::Relaxed);
                        cell.w[4].store(msg.epoch_seq, Ordering::Relaxed);
                        cell.w[5].store(msg.src_lane, Ordering::Relaxed);
                        cell.w[6].store(msg.aux0, Ordering::Relaxed);
                        cell.w[7].store(msg.aux1, Ordering::Relaxed);
                        cell.seq.store(pos.wrapping_add(1), Ordering::Release);
                        return true;
                    }
                    Err(p) => pos = p,
                }
            } else if dif < 0 {
                return false;
            } else {
                pos = self.enqueue_pos.load(Ordering::Relaxed);
            }
        }
    }

    #[inline]
    pub fn try_pop(&self) -> Option<IOMsg> {
        let mut pos = self.dequeue_pos.load(Ordering::Relaxed);
        loop {
            let cell = &self.cells[(pos & self.mask) as usize];
            let seq = cell.seq.load(Ordering::Acquire);
            let dif = (seq as i64).wrapping_sub(pos.wrapping_add(1) as i64);
            if dif == 0 {
                match self.dequeue_pos.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        let msg = IOMsg {
                            op_flags: cell.w[0].load(Ordering::Relaxed),
                            wait_slot: cell.w[1].load(Ordering::Relaxed),
                            arg0_rope: cell.w[2].load(Ordering::Relaxed),
                            arg1_rope: cell.w[3].load(Ordering::Relaxed),
                            epoch_seq: cell.w[4].load(Ordering::Relaxed),
                            src_lane: cell.w[5].load(Ordering::Relaxed),
                            aux0: cell.w[6].load(Ordering::Relaxed),
                            aux1: cell.w[7].load(Ordering::Relaxed),
                        };
                        cell.seq
                            .store(pos.wrapping_add(self.mask + 1), Ordering::Release);
                        return Some(msg);
                    }
                    Err(p) => pos = p,
                }
            } else if dif < 0 {
                return None;
            } else {
                pos = self.dequeue_pos.load(Ordering::Relaxed);
            }
        }
    }
}

// =============================================================================
// `CTL_MEMO`: Lock-Free Open-Addressed CAS Interning Table (GPU-Compatible!)
// =============================================================================

const MEMO_EMPTY: u64 = 0;
const MEMO_TOMB: u64 = 1;
const MEMO_MAX_PROBE: usize = 64;
pub const MEMO_UNINTERNED: u32 = u32::MAX;

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum MemoProbeMatch {
    /// Slot is live, retained (+1 RC), and matches key!
    Hit(u32),
    /// Slot is dead (`rc == 0`), bucket can be reclaimed.
    Dead,
    /// Slot is live (or recycled to another key) and does NOT match key.
    Mismatch,
}

/// Lock-free power-of-two open-addressed CAS interning table (`Vec<AtomicU64>`, ZERO Mutex/HashMap).
/// In exclusive single-thread execution (`single_thread == true`), avoids x86 `LOCK CMPXCHG` barriers!
pub struct CtlMemoTable {
    buckets: Vec<AtomicU64>,
    mask: usize,
    single_thread: AtomicBool,
}

impl CtlMemoTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut buckets = Vec::with_capacity(cap);
        for _ in 0..cap {
            buckets.push(AtomicU64::new(MEMO_EMPTY));
        }
        Self {
            buckets,
            mask: cap - 1,
            single_thread: AtomicBool::new(false),
        }
    }

    #[inline(always)]
    pub fn set_single_thread(&self, enable: bool) {
        self.single_thread.store(enable, Ordering::Release);
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.buckets.capacity()
    }

    #[inline(always)]
    fn pack_entry(hash: u64, slot_idx: u32) -> u64 {
        let fp = ((hash >> 32) as u32) | 2;
        ((fp as u64) << 32) | (slot_idx as u64)
    }

    #[inline(always)]
    fn entry_fp(hash: u64) -> u32 {
        ((hash >> 32) as u32) | 2
    }

    /// Lock-free lookup: returns `Some(retained_slot_idx)` if found.
    #[inline]
    pub fn lookup<F>(&self, hash: u64, mut check_slot: F) -> Option<u32>
    where
        F: FnMut(u32) -> MemoProbeMatch,
    {
        let start = (hash as usize) & self.mask;
        let fp = Self::entry_fp(hash);
        if self.single_thread.load(Ordering::Relaxed) {
            for step in 0..MEMO_MAX_PROBE {
                let bidx = (start + step) & self.mask;
                let raw = self.buckets[bidx].load(Ordering::Relaxed);
                if raw == MEMO_EMPTY {
                    return None;
                }
                if raw == MEMO_TOMB {
                    continue;
                }
                let rfp = (raw >> 32) as u32;
                if rfp != fp {
                    continue;
                }
                let sidx = raw as u32;
                match check_slot(sidx) {
                    MemoProbeMatch::Hit(hit) => return Some(hit),
                    MemoProbeMatch::Dead => {
                        self.buckets[bidx].store(MEMO_TOMB, Ordering::Relaxed);
                    }
                    MemoProbeMatch::Mismatch => {}
                }
            }
            return None;
        }
        for step in 0..MEMO_MAX_PROBE {
            let bidx = (start + step) & self.mask;
            let raw = self.buckets[bidx].load(Ordering::Acquire);
            if raw == MEMO_EMPTY {
                return None;
            }
            if raw == MEMO_TOMB {
                continue;
            }
            let rfp = (raw >> 32) as u32;
            if rfp != fp {
                continue;
            }
            let sidx = raw as u32;
            match check_slot(sidx) {
                MemoProbeMatch::Hit(hit) => return Some(hit),
                MemoProbeMatch::Dead => {
                    let _ = self.buckets[bidx].compare_exchange(
                        raw,
                        MEMO_TOMB,
                        Ordering::Relaxed,
                        Ordering::Relaxed,
                    );
                }
                MemoProbeMatch::Mismatch => {}
            }
        }
        None
    }

    /// `v0.9.0` single-pass exclusive single-thread lookup-or-reserve:
    /// returns `Ok(hit_slot_idx)` on hit, or `Err(free_bucket_u32)` (`MEMO_UNINTERNED` if full)
    /// so single-thread allocations NEVER re-probe the hash table a second time on miss!
    #[inline]
    pub fn lookup_or_free_st<F>(&self, hash: u64, mut check_slot: F) -> Result<u32, u32>
    where
        F: FnMut(u32) -> MemoProbeMatch,
    {
        debug_assert!(self.single_thread.load(Ordering::Relaxed));
        let start = (hash as usize) & self.mask;
        let fp = Self::entry_fp(hash);
        let mut first_free: u32 = MEMO_UNINTERNED;
        for step in 0..MEMO_MAX_PROBE {
            let bidx = (start + step) & self.mask;
            let raw = self.buckets[bidx].load(Ordering::Relaxed);
            if raw == MEMO_EMPTY {
                return Err(if first_free != MEMO_UNINTERNED {
                    first_free
                } else {
                    bidx as u32
                });
            }
            if raw == MEMO_TOMB {
                if first_free == MEMO_UNINTERNED {
                    first_free = bidx as u32;
                }
                continue;
            }
            let rfp = (raw >> 32) as u32;
            if rfp != fp {
                continue;
            }
            let sidx = raw as u32;
            match check_slot(sidx) {
                MemoProbeMatch::Hit(hit) => return Ok(hit),
                MemoProbeMatch::Dead => {
                    self.buckets[bidx].store(MEMO_TOMB, Ordering::Relaxed);
                    if first_free == MEMO_UNINTERNED {
                        first_free = bidx as u32;
                    }
                }
                MemoProbeMatch::Mismatch => {}
            }
        }
        Err(first_free)
    }

    /// `v0.9.0` O(1) direct single-thread insert into a bucket returned by `lookup_or_free_st`.
    #[inline(always)]
    pub fn insert_direct_st(&self, bucket: u32, hash: u64, new_slot_idx: u32) -> u32 {
        debug_assert!(self.single_thread.load(Ordering::Relaxed));
        if bucket != MEMO_UNINTERNED {
            self.buckets[bucket as usize].store(Self::pack_entry(hash, new_slot_idx), Ordering::Relaxed);
        }
        bucket
    }

    /// Lock-free CAS insert of freshly initialized `new_slot_idx` (`rc == 1`).
    /// Returns `Ok(bucket_idx)` if inserted (or `Ok(MEMO_UNINTERNED)` if probe window saturated),
    /// or `Err(existing_retained_idx)` if another thread concurrently interned an identical key.
    pub fn insert_or_get<F>(&self, hash: u64, new_slot_idx: u32, mut check_slot: F) -> Result<u32, u32>
    where
        F: FnMut(u32) -> MemoProbeMatch,
    {
        let start = (hash as usize) & self.mask;
        let fp = Self::entry_fp(hash);
        let packed = Self::pack_entry(hash, new_slot_idx);

        if self.single_thread.load(Ordering::Relaxed) {
            let mut first_free: Option<usize> = None;
            for step in 0..MEMO_MAX_PROBE {
                let bidx = (start + step) & self.mask;
                let raw = self.buckets[bidx].load(Ordering::Relaxed);
                if raw == MEMO_EMPTY {
                    let tidx = first_free.unwrap_or(bidx);
                    self.buckets[tidx].store(packed, Ordering::Relaxed);
                    return Ok(tidx as u32);
                }
                if raw == MEMO_TOMB {
                    if first_free.is_none() {
                        first_free = Some(bidx);
                    }
                    continue;
                }
                let rfp = (raw >> 32) as u32;
                if rfp == fp {
                    let sidx = raw as u32;
                    match check_slot(sidx) {
                        MemoProbeMatch::Hit(winner) => return Err(winner),
                        MemoProbeMatch::Dead => {
                            self.buckets[bidx].store(MEMO_TOMB, Ordering::Relaxed);
                            if first_free.is_none() {
                                first_free = Some(bidx);
                            }
                        }
                        MemoProbeMatch::Mismatch => {}
                    }
                }
            }
            if let Some(tidx) = first_free {
                self.buckets[tidx].store(packed, Ordering::Relaxed);
                return Ok(tidx as u32);
            }
            return Ok(MEMO_UNINTERNED);
        }

        for _retry in 0..4 {
            let mut first_free: Option<(usize, u64)> = None;
            for step in 0..MEMO_MAX_PROBE {
                let bidx = (start + step) & self.mask;
                let raw = self.buckets[bidx].load(Ordering::Acquire);
                if raw == MEMO_EMPTY {
                    let (tidx, old_v) = first_free.unwrap_or((bidx, MEMO_EMPTY));
                    match self.buckets[tidx].compare_exchange(
                        old_v,
                        packed,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => return Ok(tidx as u32),
                        Err(_) => {
                            first_free = None;
                            break;
                        }
                    }
                }
                if raw == MEMO_TOMB {
                    if first_free.is_none() {
                        first_free = Some((bidx, MEMO_TOMB));
                    }
                    continue;
                }
                let rfp = (raw >> 32) as u32;
                let sidx = raw as u32;
                if rfp == fp {
                    match check_slot(sidx) {
                        MemoProbeMatch::Hit(winner) => return Err(winner),
                        MemoProbeMatch::Dead => {
                            if self.buckets[bidx]
                                .compare_exchange(raw, MEMO_TOMB, Ordering::Relaxed, Ordering::Relaxed)
                                .is_ok()
                                && first_free.is_none()
                            {
                                first_free = Some((bidx, MEMO_TOMB));
                            }
                        }
                        MemoProbeMatch::Mismatch => {}
                    }
                }
            }
            if let Some((tidx, old_v)) = first_free {
                if self.buckets[tidx]
                    .compare_exchange(old_v, packed, Ordering::AcqRel, Ordering::Acquire)
                    .is_ok()
                {
                    return Ok(tidx as u32);
                }
            } else {
                // Probe window full: still 100% sound to run un-interned!
                return Ok(MEMO_UNINTERNED);
            }
        }
        Ok(MEMO_UNINTERNED)
    }

    /// Clear bucket on slot death (`CTL_ERA`) in O(1) via lock-free CAS (or relaxed store in 1T mode).
    #[inline]
    pub fn clear_bucket(&self, bucket_idx: u32, hash: u64, slot_idx: u32) {
        if bucket_idx == MEMO_UNINTERNED {
            return;
        }
        let bidx = bucket_idx as usize;
        if bidx < self.buckets.len() {
            let expected = Self::pack_entry(hash, slot_idx);
            if self.single_thread.load(Ordering::Relaxed) {
                if self.buckets[bidx].load(Ordering::Relaxed) == expected {
                    self.buckets[bidx].store(MEMO_TOMB, Ordering::Relaxed);
                }
                return;
            }
            let _ = self.buckets[bidx].compare_exchange(
                expected,
                MEMO_TOMB,
                Ordering::AcqRel,
                Ordering::Relaxed,
            );
        }
    }

    pub fn live_entries_hint(&self) -> usize {
        let mut c = 0;
        for b in &self.buckets {
            let v = b.load(Ordering::Relaxed);
            if v != MEMO_EMPTY && v != MEMO_TOMB {
                c += 1;
            }
        }
        c
    }

    pub fn clear(&self) {
        for b in &self.buckets {
            b.store(MEMO_EMPTY, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_ZMEMO`: Lock-Free 2-Way Seqlock Flat Index for `(rope_idx, s_in_rev) -> zidx`
// =============================================================================

struct ZMemoSlot {
    seq: AtomicU32,
    rope_idx: AtomicU32,
    s_in_rev: AtomicU32,
    lz_bucket: AtomicU32,
    zidx: AtomicU32,
}

impl ZMemoSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            rope_idx: AtomicU32::new(0),
            s_in_rev: AtomicU32::new(0),
            lz_bucket: AtomicU32::new(0),
            zidx: AtomicU32::new(0),
        }
    }
}

const ZMEMO_TOMBSTONE: u32 = u32::MAX;

/// Lock-free open-addressed linear-probing seqlock Z-Trie index mapping
/// `(rope_idx, s_in_rev, exact_lz_bucket)` -> head of per-bucket `ZEntrySlot::key_next_idx` chain.
/// ZERO evictions + O(1) early-return hits + exact leading-zero separation!
/// 100% ABA-safe because `era_release_rope_one` tombstones every `(rope_idx, s_in_rev, lz_bucket)`
/// entry BEFORE freeing `ZEntrySlot`s and returning `rope_idx` to the free-list, while callers
/// of `zentry_lookup` hold `rc >= 1` on `rope_idx`.
pub struct CtlZMemoTable {
    slots: Vec<ZMemoSlot>,
    mask: usize,
}

impl CtlZMemoTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(ZMemoSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, rope_idx: u32, want_key: i32, lz_bucket: u32) -> usize {
        let h = mix64(
            ((rope_idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                ^ (((want_key as u32) as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9))
                ^ (lz_bucket as u64),
        );
        (h as usize) & self.mask
    }

    #[inline]
    pub fn get_head(&self, rope_idx: u32, want_key: i32, lz_bucket: u32) -> Option<u32> {
        let wk = want_key as u32;
        let base = self.base_idx(rope_idx, want_key, lz_bucket);
        let max_probe = (self.mask + 1).min(512);
        let mut step = 0usize;
        while step < max_probe {
            let slot = &self.slots[(base + step) & self.mask];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 {
                return None;
            }
            if (s1 & 1) != 0 {
                std::hint::spin_loop();
                continue;
            }
            let r = slot.rope_idx.load(Ordering::Relaxed);
            let k = slot.s_in_rev.load(Ordering::Relaxed);
            let lb = slot.lz_bucket.load(Ordering::Relaxed);
            let z = slot.zidx.load(Ordering::Relaxed);
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = slot.seq.load(Ordering::Acquire);
            if s1 != s2 {
                continue;
            }
            if r == rope_idx && k == wk && lb == lz_bucket && z != 0 {
                return Some(z);
            }
            step += 1;
        }
        None
    }

    #[inline]
    pub fn prepend_head<F: FnOnce(u32)>(
        &self,
        rope_idx: u32,
        want_key: i32,
        lz_bucket: u32,
        zidx: u32,
        set_key_next: F,
    ) -> bool {
        let wk = want_key as u32;
        let base = self.base_idx(rope_idx, want_key, lz_bucket);
        let max_probe = (self.mask + 1).min(512);
        let mut first_tomb: Option<usize> = None;
        let mut target_idx: Option<usize> = None;

        let mut step = 0usize;
        while step < max_probe {
            let idx = (base + step) & self.mask;
            let slot = &self.slots[idx];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 {
                target_idx = Some(first_tomb.unwrap_or(idx));
                break;
            }
            if (s1 & 1) != 0 {
                std::hint::spin_loop();
                continue;
            }
            let r = slot.rope_idx.load(Ordering::Relaxed);
            if r == ZMEMO_TOMBSTONE {
                if first_tomb.is_none() {
                    first_tomb = Some(idx);
                }
                step += 1;
                continue;
            }
            if r == rope_idx
                && slot.s_in_rev.load(Ordering::Relaxed) == wk
                && slot.lz_bucket.load(Ordering::Relaxed) == lz_bucket
            {
                target_idx = Some(idx);
                break;
            }
            step += 1;
        }

        let Some(idx) = target_idx.or(first_tomb) else {
            return false;
        };
        let slot = &self.slots[idx];
        for _ in 0..32 {
            let s = slot.seq.load(Ordering::Acquire);
            if (s & 1) != 0 {
                std::hint::spin_loop();
                continue;
            }
            if slot
                .seq
                .compare_exchange_weak(s, s.wrapping_add(1), Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                let old_r = slot.rope_idx.load(Ordering::Relaxed);
                let old_k = slot.s_in_rev.load(Ordering::Relaxed);
                let old_lb = slot.lz_bucket.load(Ordering::Relaxed);
                if old_r != 0
                    && old_r != ZMEMO_TOMBSTONE
                    && !(old_r == rope_idx && old_k == wk && old_lb == lz_bucket)
                {
                    slot.seq.store(s.wrapping_add(2), Ordering::Release);
                    return false;
                }
                let old_z = if old_r == rope_idx && old_k == wk && old_lb == lz_bucket {
                    slot.zidx.load(Ordering::Relaxed)
                } else {
                    0
                };
                set_key_next(old_z);
                slot.rope_idx.store(rope_idx, Ordering::Relaxed);
                slot.s_in_rev.store(wk, Ordering::Relaxed);
                slot.lz_bucket.store(lz_bucket, Ordering::Relaxed);
                slot.zidx.store(zidx, Ordering::Relaxed);
                slot.seq.store(s.wrapping_add(2), Ordering::Release);
                return true;
            }
        }
        false
    }

    /// Tombstone any cached head belonging to dying `rope_idx` for `(want_key, lz_bucket)`.
    /// Must spin-acquire if that exact slot is currently mid-write so no stale entry survives!
    #[inline]
    pub fn clear_rope_key(&self, rope_idx: u32, want_key: i32, lz_bucket: u32) {
        let wk = want_key as u32;
        let base = self.base_idx(rope_idx, want_key, lz_bucket);
        let max_probe = (self.mask + 1).min(512);
        let mut step = 0usize;
        while step < max_probe {
            let slot = &self.slots[(base + step) & self.mask];
            let s = slot.seq.load(Ordering::Acquire);
            if s == 0 {
                break;
            }
            if (s & 1) != 0 {
                std::hint::spin_loop();
                continue;
            }
            let r = slot.rope_idx.load(Ordering::Relaxed);
            if r == rope_idx
                && slot.s_in_rev.load(Ordering::Relaxed) == wk
                && slot.lz_bucket.load(Ordering::Relaxed) == lz_bucket
            {
                if slot
                    .seq
                    .compare_exchange_weak(s, s.wrapping_add(1), Ordering::AcqRel, Ordering::Acquire)
                    .is_ok()
                {
                    if slot.rope_idx.load(Ordering::Relaxed) == rope_idx
                        && slot.s_in_rev.load(Ordering::Relaxed) == wk
                        && slot.lz_bucket.load(Ordering::Relaxed) == lz_bucket
                    {
                        slot.rope_idx.store(ZMEMO_TOMBSTONE, Ordering::Relaxed);
                        slot.zidx.store(0, Ordering::Relaxed);
                    }
                    slot.seq.store(s.wrapping_add(2), Ordering::Release);
                    step += 1;
                }
                continue;
            }
            step += 1;
        }
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
            s.rope_idx.store(0, Ordering::Relaxed);
            s.zidx.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_TRANS`: Lock-Free Flat Seqlock-Verified Transport Cache (up to 768b off!)
// =============================================================================

const TRANS_MAX_LIMBS: usize = 12;

struct TransSlot {
    seq: AtomicU32,
    meta: AtomicU32, // bit 31 = neg, low 8b = len (0..=12)
    ua_uid: AtomicU64,
    ub_uid: AtomicU64,
    limbs: [AtomicU64; TRANS_MAX_LIMBS],
}

impl TransSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            meta: AtomicU32::new(0),
            ua_uid: AtomicU64::new(0),
            ub_uid: AtomicU64::new(0),
            limbs: [
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
                AtomicU64::new(0),
            ],
        }
    }
}

/// Lock-free flat 2-way associative seqlock-verified Transport cache (ZERO RwLock, ZERO HashMap, ZERO RC cycles).
pub struct CtlTransTable {
    slots: Vec<TransSlot>,
    mask: usize,
}

impl CtlTransTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(TransSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline]
    pub fn canonical_key(ua: u64, ub: u64, off: &FlatOff) -> (u64, u64, FlatOff) {
        if ua < ub {
            (ua, ub, *off)
        } else if ua > ub {
            (ub, ua, off.negate())
        } else {
            (ua, ub, if off.is_neg() { off.negate() } else { *off })
        }
    }

    #[inline]
    fn key_hash(&self, ua: u64, ub: u64, off: &FlatOff) -> usize {
        let h = mix64(ua.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ub ^ off.hash64());
        (h as usize) & self.mask
    }

    #[inline]
    pub fn contains(&self, ua: u64, ub: u64, off: &FlatOff) -> bool {
        if (off.mag.len as usize) > TRANS_MAX_LIMBS {
            return false;
        }
        let base = self.key_hash(ua, ub, off);
        let want_meta = (u32::from(off.neg) << 31) | (off.mag.len as u32);
        for way in 0..2 {
            let s = &self.slots[(base + way) & self.mask];
            let s1 = s.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let sua = s.ua_uid.load(Ordering::Relaxed);
            let sub = s.ub_uid.load(Ordering::Relaxed);
            let smeta = s.meta.load(Ordering::Relaxed);
            if sua != ua || sub != ub || smeta != want_meta {
                continue;
            }
            let n = off.mag.len as usize;
            let mut eq = true;
            for i in 0..n {
                if s.limbs[i].load(Ordering::Relaxed) != off.mag.limbs[i] {
                    eq = false;
                    break;
                }
            }
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = s.seq.load(Ordering::Acquire);
            if eq && s1 == s2 {
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn insert(&self, ua: u64, ub: u64, off: &FlatOff) {
        if (off.mag.len as usize) > TRANS_MAX_LIMBS {
            return;
        }
        let base = self.key_hash(ua, ub, off);
        let want_meta = (u32::from(off.neg) << 31) | (off.mag.len as u32);
        // Pick empty way if available, else way = (ua ^ ub) & 1
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0 {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0 {
                1
            } else {
                ((ua ^ ub) as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let s = slot.seq.load(Ordering::Relaxed);
        if (s & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(s, s.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.ua_uid.store(ua, Ordering::Relaxed);
        slot.ub_uid.store(ub, Ordering::Relaxed);
        slot.meta.store(want_meta, Ordering::Relaxed);
        let n = off.mag.len as usize;
        for i in 0..n {
            slot.limbs[i].store(off.mag.limbs[i], Ordering::Relaxed);
        }
        slot.seq.store(s.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_DROP`: Lock-Free Flat Seqlock-Verified Drop-Refill Cache (Monotonic UID!)
// =============================================================================

struct DropSlot {
    seq: AtomicU32,
    k: AtomicU32,
    dst_idx: AtomicU32,
    src_uid: AtomicU64,
    dst_uid: AtomicU64,
}

impl DropSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            k: AtomicU32::new(0),
            dst_idx: AtomicU32::new(0),
            src_uid: AtomicU64::new(0),
            dst_uid: AtomicU64::new(0),
        }
    }
}

pub struct CtlDropCache {
    slots: Vec<DropSlot>,
    mask: usize,
}

impl CtlDropCache {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(DropSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline]
    fn idx(src_uid: u64, k: u8) -> usize {
        mix64(src_uid ^ ((k as u64) << 56)) as usize
    }

    #[inline]
    pub fn get(&self, src_uid: u64, k: u8) -> Option<(u32, u64)> {
        let slot = &self.slots[Self::idx(src_uid, k) & self.mask];
        let s1 = slot.seq.load(Ordering::Acquire);
        if s1 == 0 || (s1 & 1) != 0 {
            return None;
        }
        let su = slot.src_uid.load(Ordering::Relaxed);
        let sk = slot.k.load(Ordering::Relaxed);
        let didx = slot.dst_idx.load(Ordering::Relaxed);
        let du = slot.dst_uid.load(Ordering::Relaxed);
        std::sync::atomic::fence(Ordering::Acquire);
        let s2 = slot.seq.load(Ordering::Acquire);
        if s1 == s2 && su == src_uid && sk == (k as u32) && didx != 0 {
            Some((didx, du))
        } else {
            None
        }
    }

    #[inline]
    pub fn insert(&self, src_uid: u64, k: u8, dst_idx: u32, dst_uid: u64) {
        let slot = &self.slots[Self::idx(src_uid, k) & self.mask];
        let s = slot.seq.load(Ordering::Relaxed);
        if (s & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(s, s.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.src_uid.store(src_uid, Ordering::Relaxed);
        slot.k.store(k as u32, Ordering::Relaxed);
        slot.dst_idx.store(dst_idx, Ordering::Relaxed);
        slot.dst_uid.store(dst_uid, Ordering::Relaxed);
        slot.seq.store(s.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_CANCEL`: Lock-Free Flat Seqlock Sub-DAG Free-Group Reduction Cache (ABA-Free!)
// =============================================================================

pub const CANCEL_RES_NONE: u32 = 0;
pub const CANCEL_RES_ID: u32 = 1;
pub const CANCEL_RES_BSHIFT: u32 = 2;
pub const CANCEL_RES_NODE: u32 = 3;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CancelMemoVal {
    Id,
    BShift {
        m: i32,
        k: i32,
        tb: bool,
        from_right: bool,
    },
    Node {
        idx: u32,
        uid: u64,
        rev: bool,
        lift_d: i32,
        rep: u64,
        from_right: bool,
    },
}

struct CancelSlot {
    seq: AtomicU32,
    /// bit 0 = ra, bit 1 = rb, bits 2..4 = res_kind, bit 4 = res_flag (`tb` or `rev`), bit 5 = from_right
    flags: AtomicU32,
    rel_d: AtomicU32, // `da.wrapping_sub(db) as u32`
    res_a: AtomicU32, // `m as u32` for BShift, `idx` for Node
    res_b: AtomicU32, // `k as u32` for BShift, `lift_d as u32` for Node
    ua: AtomicU64,
    ub: AtomicU64,
    res_uid: AtomicU64, // `uid` for Node
    res_rep: AtomicU64, // `rep` for Node
}

impl CancelSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            flags: AtomicU32::new(0),
            rel_d: AtomicU32::new(0),
            res_a: AtomicU32::new(0),
            res_b: AtomicU32::new(0),
            ua: AtomicU64::new(0),
            ub: AtomicU64::new(0),
            res_uid: AtomicU64::new(0),
            res_rep: AtomicU64::new(0),
        }
    }
}

/// Lock-free 2-way associative seqlock table recording proven exact group reductions:
/// `Lift(a^ra, da) * Lift(b^rb, db) == Lift(val, min(da, db))` (either `Id` or a single `LcpItem`),
/// keyed by ordered monotonic ABA-free `RopeUid`s and relative lift delta `rel_d = da - db`.
pub struct CtlCancelTable {
    slots: Vec<CancelSlot>,
    mask: usize,
}

impl CtlCancelTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(CancelSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, ua: u64, ra: bool, ub: u64, rb: bool, rel_d: i32) -> usize {
        let rb_bits = (u64::from(ra)) | (u64::from(rb) << 1);
        let h = mix64(
            ua.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                ^ ub.wrapping_mul(0xbf58_476d_1ce4_e5b9)
                ^ (((rel_d as u32) as u64).wrapping_mul(0x94d0_49bb_1331_11eb))
                ^ (rb_bits << 60),
        );
        (h as usize) & self.mask
    }

    #[inline]
    pub fn get(
        &self,
        ua: u64,
        ra: bool,
        da: i32,
        ub: u64,
        rb: bool,
        db: i32,
    ) -> Option<CancelMemoVal> {
        let rel_d = da.wrapping_sub(db);
        let base_d = da.min(db);
        let want_dir = u32::from(ra) | (u32::from(rb) << 1);
        let base = self.base_idx(ua, ra, ub, rb, rel_d);
        for way in 0..2 {
            let s = &self.slots[(base + way) & self.mask];
            let s1 = s.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let sua = s.ua.load(Ordering::Relaxed);
            let sub = s.ub.load(Ordering::Relaxed);
            let fl = s.flags.load(Ordering::Relaxed);
            let srd = s.rel_d.load(Ordering::Relaxed) as i32;
            if sua != ua || sub != ub || (fl & 3) != want_dir || srd != rel_d {
                continue;
            }
            let rkind = (fl >> 2) & 3;
            let rflag = ((fl >> 4) & 1) != 0;
            let from_right = ((fl >> 5) & 1) != 0;
            let ra_v = s.res_a.load(Ordering::Relaxed);
            let rb_v = s.res_b.load(Ordering::Relaxed);
            let ruid = s.res_uid.load(Ordering::Relaxed);
            let rrep = s.res_rep.load(Ordering::Relaxed);
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = s.seq.load(Ordering::Acquire);
            if s1 != s2 {
                continue;
            }
            match rkind {
                CANCEL_RES_ID => return Some(CancelMemoVal::Id),
                CANCEL_RES_BSHIFT => {
                    let m = (ra_v as i32).checked_add(base_d)?;
                    return Some(CancelMemoVal::BShift {
                        m,
                        k: rb_v as i32,
                        tb: rflag,
                        from_right,
                    });
                }
                CANCEL_RES_NODE => {
                    let ld = (rb_v as i32).checked_add(base_d)?;
                    return Some(CancelMemoVal::Node {
                        idx: ra_v,
                        uid: ruid,
                        rev: rflag,
                        lift_d: ld,
                        rep: rrep,
                        from_right,
                    });
                }
                _ => {}
            }
        }
        None
    }

    #[inline]
    pub fn contains_id(&self, ua: u64, ra: bool, da: i32, ub: u64, rb: bool, db: i32) -> bool {
        matches!(self.get(ua, ra, da, ub, rb, db), Some(CancelMemoVal::Id))
    }

    #[inline]
    fn insert_one(
        &self,
        ua: u64,
        ra: bool,
        da: i32,
        ub: u64,
        rb: bool,
        db: i32,
        val: CancelMemoVal,
    ) {
        if ua == 0 || ub == 0 {
            return;
        }
        let rel_d = da.wrapping_sub(db);
        let base_d = da.min(db);
        let (rkind, rflag, from_right, res_a, res_b, res_uid, res_rep) = match val {
            CancelMemoVal::Id => (CANCEL_RES_ID, false, false, 0, 0, 0, 0),
            CancelMemoVal::BShift {
                m,
                k,
                tb,
                from_right,
            } => {
                let Some(rel_m) = m.checked_sub(base_d) else {
                    return;
                };
                if rel_m < 0 {
                    return;
                }
                (
                    CANCEL_RES_BSHIFT,
                    tb,
                    from_right,
                    rel_m as u32,
                    k as u32,
                    0,
                    0,
                )
            }
            CancelMemoVal::Node {
                idx,
                uid,
                rev,
                lift_d,
                rep,
                from_right,
            } => {
                let Some(rel_ld) = lift_d.checked_sub(base_d) else {
                    return;
                };
                if rel_ld < 0 {
                    return;
                }
                (
                    CANCEL_RES_NODE,
                    rev,
                    from_right,
                    idx,
                    rel_ld as u32,
                    uid,
                    rep,
                )
            }
        };
        let fl = u32::from(ra)
            | (u32::from(rb) << 1)
            | (rkind << 2)
            | (u32::from(rflag) << 4)
            | (u32::from(from_right) << 5);
        let base = self.base_idx(ua, ra, ub, rb, rel_d);
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0 {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0 {
                1
            } else {
                ((ua ^ ub ^ (fl as u64)) as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let s = slot.seq.load(Ordering::Relaxed);
        if (s & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(s, s.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.ua.store(ua, Ordering::Relaxed);
        slot.ub.store(ub, Ordering::Relaxed);
        slot.flags.store(fl, Ordering::Relaxed);
        slot.rel_d.store(rel_d as u32, Ordering::Relaxed);
        slot.res_a.store(res_a, Ordering::Relaxed);
        slot.res_b.store(res_b, Ordering::Relaxed);
        slot.res_uid.store(res_uid, Ordering::Relaxed);
        slot.res_rep.store(res_rep, Ordering::Relaxed);
        slot.seq.store(s.wrapping_add(2), Ordering::Release);
    }

    /// Inserts `A * B == val` AND its exact group inverse `B^{-1} * A^{-1} == val^{-1}`
    /// (and when `val == Id`, also `B * A == Id` and `A^{-1} * B^{-1} == Id`!).
    #[inline]
    pub fn insert_pair(
        &self,
        ua: u64,
        ra: bool,
        da: i32,
        ub: u64,
        rb: bool,
        db: i32,
        val: CancelMemoVal,
    ) {
        self.insert_one(ua, ra, da, ub, rb, db, val);
        let inv_val = match val {
            CancelMemoVal::Id => CancelMemoVal::Id,
            CancelMemoVal::BShift {
                m,
                k,
                tb,
                from_right,
            } => CancelMemoVal::BShift {
                m,
                k,
                tb: !tb,
                from_right: !from_right,
            },
            CancelMemoVal::Node {
                idx,
                uid,
                rev,
                lift_d,
                rep,
                from_right,
            } => CancelMemoVal::Node {
                idx,
                uid,
                rev: !rev,
                lift_d,
                rep,
                from_right: !from_right,
            },
        };
        self.insert_one(ub, !rb, db, ua, !ra, da, inv_val);
        if matches!(val, CancelMemoVal::Id) {
            self.insert_one(ub, rb, db, ua, ra, da, CancelMemoVal::Id);
            self.insert_one(ua, !ra, da, ub, !rb, db, CancelMemoVal::Id);
        }
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_ORBIT`: Lock-Free Flat Seqlock Sub-DAG Transition-Memo Table (ABA-Free!)
// =============================================================================

struct OrbitSlot {
    seq: AtomicU32,
    s_in_rev: AtomicU32,
    s_out: AtomicU32,
    push_idx: AtomicU32,
    pop_idx: AtomicU32,
    rem_idx: AtomicU32,
    rope_uid: AtomicU64,
    stk_uid: AtomicU64,
    push_uid: AtomicU64,
    pop_uid: AtomicU64,
    rem_uid: AtomicU64,
}

impl OrbitSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            s_in_rev: AtomicU32::new(0),
            s_out: AtomicU32::new(0),
            push_idx: AtomicU32::new(0),
            pop_idx: AtomicU32::new(0),
            rem_idx: AtomicU32::new(0),
            rope_uid: AtomicU64::new(0),
            stk_uid: AtomicU64::new(0),
            push_uid: AtomicU64::new(0),
            pop_uid: AtomicU64::new(0),
            rem_uid: AtomicU64::new(0),
        }
    }
}

/// Lock-free 2-way associative seqlock transition-memo table mapping
/// `(rope_uid, s_in_rev, stk_uid) -> (s_out, push, pop, rem)` with ABA-free `BitUid` validation.
/// Exploits Track 30C's small active-state discovery (`states_dist = O(1)` across Θ(m²) DAG nodes)
/// to bypass `ZEntry` chain scans, `transport_range_sync`, and `bit_drop` in O(1)!
pub struct CtlOrbitTable {
    slots: Vec<OrbitSlot>,
    mask: usize,
}

impl CtlOrbitTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(OrbitSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, rope_uid: u64, want_key: u32, stk_uid: u64) -> usize {
        let h = mix64(
            rope_uid.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                ^ stk_uid.wrapping_mul(0xbf58_476d_1ce4_e5b9)
                ^ ((want_key as u64).wrapping_mul(0x94d0_49bb_1331_11eb)),
        );
        (h as usize) & self.mask
    }

    #[inline]
    pub fn get(
        &self,
        rope_uid: u64,
        rev: bool,
        s: i32,
        stk_uid: u64,
    ) -> Option<(i32, u32, u64, u32, u64, u32, u64)> {
        let want_key = ((s << 1) | (rev as i32)) as u32;
        let base = self.base_idx(rope_uid, want_key, stk_uid);
        for way in 0..2 {
            let slot = &self.slots[(base + way) & self.mask];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let ru = slot.rope_uid.load(Ordering::Relaxed);
            let wk = slot.s_in_rev.load(Ordering::Relaxed);
            let su = slot.stk_uid.load(Ordering::Relaxed);
            if ru != rope_uid || wk != want_key || su != stk_uid {
                continue;
            }
            let s_out = slot.s_out.load(Ordering::Relaxed) as i32;
            let pu_i = slot.push_idx.load(Ordering::Relaxed);
            let po_i = slot.pop_idx.load(Ordering::Relaxed);
            let rm_i = slot.rem_idx.load(Ordering::Relaxed);
            let pu_u = slot.push_uid.load(Ordering::Relaxed);
            let po_u = slot.pop_uid.load(Ordering::Relaxed);
            let rm_u = slot.rem_uid.load(Ordering::Relaxed);
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = slot.seq.load(Ordering::Acquire);
            if s1 == s2 {
                return Some((s_out, pu_i, pu_u, po_i, po_u, rm_i, rm_u));
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    #[inline]
    pub fn insert(
        &self,
        rope_uid: u64,
        rev: bool,
        s: i32,
        stk_uid: u64,
        s_out: i32,
        push_idx: u32,
        push_uid: u64,
        pop_idx: u32,
        pop_uid: u64,
        rem_idx: u32,
        rem_uid: u64,
    ) {
        if rope_uid == 0 {
            return;
        }
        let want_key = ((s << 1) | (rev as i32)) as u32;
        let base = self.base_idx(rope_uid, want_key, stk_uid);
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0 {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0 {
                1
            } else {
                ((rope_uid ^ stk_uid ^ (want_key as u64)) as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let seq = slot.seq.load(Ordering::Relaxed);
        if (seq & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(seq, seq.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.rope_uid.store(rope_uid, Ordering::Relaxed);
        slot.s_in_rev.store(want_key, Ordering::Relaxed);
        slot.stk_uid.store(stk_uid, Ordering::Relaxed);
        slot.s_out.store(s_out as u32, Ordering::Relaxed);
        slot.push_idx.store(push_idx, Ordering::Relaxed);
        slot.pop_idx.store(pop_idx, Ordering::Relaxed);
        slot.rem_idx.store(rem_idx, Ordering::Relaxed);
        slot.push_uid.store(push_uid, Ordering::Relaxed);
        slot.pop_uid.store(pop_uid, Ordering::Relaxed);
        slot.rem_uid.store(rem_uid, Ordering::Relaxed);
        slot.seq.store(seq.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_CORE_JET` (Track 35L): Lock-Free Flat Seqlock Global Canonical-Core 1-Jet Cache
// =============================================================================

#[derive(Copy, Clone, Debug, Default)]
pub struct CoreJetEntry {
    pub s_out_rel: i32,
    pub rep_idx: u32,
    pub rep_lo: i32,
    pub rep_uid: u64,
    pub push_idx: u32,
    pub push_uid: u64,
    pub pop_idx: u32,
    pub pop_uid: u64,
    pub pop_head64: u64,
}

struct CoreJetSlot {
    seq: AtomicU32,
    s_rel_rev: AtomicU32,
    lz_bucket: AtomicU32,
    s_out_rel: AtomicU32,
    rep_idx: AtomicU32,
    rep_lo: AtomicU32,
    push_idx: AtomicU32,
    pop_idx: AtomicU32,
    canon_hash: AtomicU64,
    rep_uid: AtomicU64,
    push_uid: AtomicU64,
    pop_uid: AtomicU64,
    pop_head64: AtomicU64,
}

impl CoreJetSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            s_rel_rev: AtomicU32::new(0),
            lz_bucket: AtomicU32::new(0),
            s_out_rel: AtomicU32::new(0),
            rep_idx: AtomicU32::new(0),
            rep_lo: AtomicU32::new(0),
            push_idx: AtomicU32::new(0),
            pop_idx: AtomicU32::new(0),
            canon_hash: AtomicU64::new(0),
            rep_uid: AtomicU64::new(0),
            push_uid: AtomicU64::new(0),
            pop_uid: AtomicU64::new(0),
            pop_head64: AtomicU64::new(0),
        }
    }
}

/// Lock-free 2-way associative seqlock global cross-node 1-jet cache (Track 35L).
/// Maps shift-invariant canonical core signature `(canon_hash, s_rel_rev, lz_bucket)`
/// to a representative `(rep_idx, rep_uid, rep_lo)` and its exact 1-jet `(s_out_rel, push, pop)`.
/// Holds ZERO owned RCs (100% leak-free, ABA-safe via monotonic UIDs + exact structural check!).
pub struct CtlCoreJetTable {
    slots: Vec<CoreJetSlot>,
    mask: usize,
}

impl CtlCoreJetTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(CoreJetSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, canon_hash: u64, want_key: u32, lz_bucket: u32) -> usize {
        let h = mix64(
            canon_hash
                ^ ((want_key as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                ^ ((lz_bucket as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9)),
        );
        (h as usize) & self.mask
    }

    #[inline]
    pub fn get_ways(
        &self,
        canon_hash: u64,
        rev: bool,
        s_rel: i32,
        lz_bucket: u32,
    ) -> ([CoreJetEntry; 2], usize) {
        let want_key = ((s_rel << 1) | (rev as i32)) as u32;
        let base = self.base_idx(canon_hash, want_key, lz_bucket);
        let mut out = [CoreJetEntry::default(); 2];
        let mut len = 0usize;
        for way in 0..2 {
            let slot = &self.slots[(base + way) & self.mask];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let ch = slot.canon_hash.load(Ordering::Relaxed);
            let wk = slot.s_rel_rev.load(Ordering::Relaxed);
            let lb = slot.lz_bucket.load(Ordering::Relaxed);
            if ch != canon_hash || wk != want_key || lb != lz_bucket {
                continue;
            }
            let entry = CoreJetEntry {
                s_out_rel: slot.s_out_rel.load(Ordering::Relaxed) as i32,
                rep_idx: slot.rep_idx.load(Ordering::Relaxed),
                rep_lo: slot.rep_lo.load(Ordering::Relaxed) as i32,
                rep_uid: slot.rep_uid.load(Ordering::Relaxed),
                push_idx: slot.push_idx.load(Ordering::Relaxed),
                push_uid: slot.push_uid.load(Ordering::Relaxed),
                pop_idx: slot.pop_idx.load(Ordering::Relaxed),
                pop_uid: slot.pop_uid.load(Ordering::Relaxed),
                pop_head64: slot.pop_head64.load(Ordering::Relaxed),
            };
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = slot.seq.load(Ordering::Acquire);
            if s1 == s2 && entry.rep_idx >= 3 && entry.rep_uid != 0 {
                out[len] = entry;
                len += 1;
            }
        }
        (out, len)
    }

    #[allow(clippy::too_many_arguments)]
    #[inline]
    pub fn insert(
        &self,
        canon_hash: u64,
        rev: bool,
        s_rel: i32,
        lz_bucket: u32,
        s_out_rel: i32,
        rep_idx: u32,
        rep_lo: i32,
        rep_uid: u64,
        push_idx: u32,
        push_uid: u64,
        pop_idx: u32,
        pop_uid: u64,
        pop_head64: u64,
    ) {
        if rep_idx < 3 || rep_uid == 0 {
            return;
        }
        let want_key = ((s_rel << 1) | (rev as i32)) as u32;
        let base = self.base_idx(canon_hash, want_key, lz_bucket);
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0 {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0 {
                1
            } else if s0.canon_hash.load(Ordering::Relaxed) == canon_hash
                && s0.s_rel_rev.load(Ordering::Relaxed) == want_key
                && s0.lz_bucket.load(Ordering::Relaxed) == lz_bucket
                && s0.pop_uid.load(Ordering::Relaxed) == pop_uid
            {
                0
            } else if s1.canon_hash.load(Ordering::Relaxed) == canon_hash
                && s1.s_rel_rev.load(Ordering::Relaxed) == want_key
                && s1.lz_bucket.load(Ordering::Relaxed) == lz_bucket
                && s1.pop_uid.load(Ordering::Relaxed) == pop_uid
            {
                1
            } else {
                ((rep_uid ^ pop_uid ^ (want_key as u64)) as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let seq = slot.seq.load(Ordering::Relaxed);
        if (seq & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(seq, seq.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.canon_hash.store(canon_hash, Ordering::Relaxed);
        slot.s_rel_rev.store(want_key, Ordering::Relaxed);
        slot.lz_bucket.store(lz_bucket, Ordering::Relaxed);
        slot.s_out_rel.store(s_out_rel as u32, Ordering::Relaxed);
        slot.rep_idx.store(rep_idx, Ordering::Relaxed);
        slot.rep_lo.store(rep_lo as u32, Ordering::Relaxed);
        slot.rep_uid.store(rep_uid, Ordering::Relaxed);
        slot.push_idx.store(push_idx, Ordering::Relaxed);
        slot.push_uid.store(push_uid, Ordering::Relaxed);
        slot.pop_idx.store(pop_idx, Ordering::Relaxed);
        slot.pop_uid.store(pop_uid, Ordering::Relaxed);
        slot.pop_head64.store(pop_head64, Ordering::Relaxed);
        slot.seq.store(seq.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_BETA_THRESH` (Track 36G): Lock-Free Flat Seqlock BetaQuery 1-Jet Cache
// =============================================================================

struct BetaThreshSlot {
    seq: AtomicU32,
    ans: AtomicU32, // 0 = false, 1 = true
    rope_uid: AtomicU64,
}

impl BetaThreshSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            ans: AtomicU32::new(0),
            rope_uid: AtomicU64::new(0),
        }
    }
}

/// Lock-free 2-way associative seqlock table caching exact `BetaQuery(w) := (slot(w(o)) == 0)`
/// keyed by monotonic ABA-free `rope_uid` (ZERO owned RCs, ZERO heap growth, 100% leak-free!).
pub struct CtlBetaThreshTable {
    slots: Vec<BetaThreshSlot>,
    mask: usize,
}

impl CtlBetaThreshTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(BetaThreshSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, rope_uid: u64) -> usize {
        (mix64(rope_uid.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xBE7A_3667) as usize) & self.mask
    }

    #[inline]
    pub fn get(&self, rope_uid: u64) -> Option<bool> {
        if rope_uid == 0 {
            return None;
        }
        let base = self.base_idx(rope_uid);
        for way in 0..2 {
            let slot = &self.slots[(base + way) & self.mask];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let ru = slot.rope_uid.load(Ordering::Relaxed);
            if ru != rope_uid {
                continue;
            }
            let ans = slot.ans.load(Ordering::Relaxed) != 0;
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = slot.seq.load(Ordering::Acquire);
            if s1 == s2 {
                return Some(ans);
            }
        }
        None
    }

    #[inline]
    pub fn insert(&self, rope_uid: u64, ans: bool) {
        if rope_uid == 0 {
            return;
        }
        let base = self.base_idx(rope_uid);
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0
            || s0.rope_uid.load(Ordering::Relaxed) == rope_uid
        {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0
                || s1.rope_uid.load(Ordering::Relaxed) == rope_uid
            {
                1
            } else {
                (rope_uid as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let seq = slot.seq.load(Ordering::Relaxed);
        if (seq & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(seq, seq.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.rope_uid.store(rope_uid, Ordering::Relaxed);
        slot.ans.store(u32::from(ans), Ordering::Relaxed);
        slot.seq.store(seq.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_REV_BASE_PT` (Track 36G): Lock-Free Flat Seqlock Reverse Base-Point Cache
// =============================================================================

struct RevBasePtSlot {
    seq: AtomicU32,
    s_out: AtomicU32,
    bit_idx: AtomicU32,
    rope_uid: AtomicU64,
    bit_uid: AtomicU64,
}

impl RevBasePtSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            s_out: AtomicU32::new(0),
            bit_idx: AtomicU32::new(0),
            rope_uid: AtomicU64::new(0),
            bit_uid: AtomicU64::new(0),
        }
    }
}

/// Lock-free 2-way associative seqlock table caching `rope^{-1}(o) = (s_out, bit_idx, bit_uid)`
/// for `BetaQuery` Half-Space Dualization (`U(o) <= V^{-1}(o)`), avoiding `mk_rev` allocations!
/// Holds ZERO owned RCs (100% leak-free, ABA-safe via monotonic UIDs!).
pub struct CtlRevBasePtTable {
    slots: Vec<RevBasePtSlot>,
    mask: usize,
}

impl CtlRevBasePtTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(RevBasePtSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, rope_uid: u64) -> usize {
        (mix64(rope_uid.wrapping_mul(0xbf58_476d_1ce4_e5b9) ^ 0x2E7B_A5E0) as usize) & self.mask
    }

    #[inline]
    pub fn get(&self, rope_uid: u64) -> Option<(i32, u32, u64)> {
        if rope_uid == 0 {
            return None;
        }
        let base = self.base_idx(rope_uid);
        for way in 0..2 {
            let slot = &self.slots[(base + way) & self.mask];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let ru = slot.rope_uid.load(Ordering::Relaxed);
            if ru != rope_uid {
                continue;
            }
            let s_out = slot.s_out.load(Ordering::Relaxed) as i32;
            let b_idx = slot.bit_idx.load(Ordering::Relaxed);
            let b_uid = slot.bit_uid.load(Ordering::Relaxed);
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = slot.seq.load(Ordering::Acquire);
            if s1 == s2 {
                return Some((s_out, b_idx, b_uid));
            }
        }
        None
    }

    #[inline]
    pub fn insert(&self, rope_uid: u64, s_out: i32, bit_idx: u32, bit_uid: u64) {
        if rope_uid == 0 {
            return;
        }
        let base = self.base_idx(rope_uid);
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0
            || s0.rope_uid.load(Ordering::Relaxed) == rope_uid
        {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0
                || s1.rope_uid.load(Ordering::Relaxed) == rope_uid
            {
                1
            } else {
                (rope_uid as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let seq = slot.seq.load(Ordering::Relaxed);
        if (seq & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(seq, seq.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        slot.rope_uid.store(rope_uid, Ordering::Relaxed);
        slot.s_out.store(s_out as u32, Ordering::Relaxed);
        slot.bit_idx.store(bit_idx, Ordering::Relaxed);
        slot.bit_uid.store(bit_uid, Ordering::Relaxed);
        slot.seq.store(seq.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `CTL_LOCAL_ID_FWD` (Track 36E): Lock-Free Flat Seqlock Local-`id` Forwarding Table
// =============================================================================

pub const FWD_KIND_NONE: u32 = 0;
/// Left wrapper `u1` is local `id` on `(s, guard_pop)`: `(rope, rev, s, stk) == (target, target_rev, s + in_shift, stk)` with `+ out_shift`!
pub const FWD_KIND_LEFT_ID: u32 = 1;
/// Right wrapper `u2` is local `id` on `(out_s, guard_pop)`: evaluate `(target, target_rev, s, stk)`, if output lands in `(out_s, guard_pop*)`, return directly!
pub const FWD_KIND_RIGHT_ID: u32 = 2;

#[derive(Copy, Clone, Debug, Default)]
pub struct LocalIdFwdEntry {
    pub fwd_kind: u32,
    pub target_rev: bool,
    pub target_idx: u32,
    pub target_uid: u64,
    pub in_shift: i32,
    pub out_shift_or_s: i32,
    pub guard_pop_idx: u32,
    pub guard_pop_uid: u64,
    pub guard_pop_head64: u64,
}

struct LocalIdFwdSlot {
    seq: AtomicU32,
    s_in_rev: AtomicU32,
    lz_bucket: AtomicU32,
    /// bits 0..2: `fwd_kind`, bit 2: `target_rev`
    flags: AtomicU32,
    target_idx: AtomicU32,
    in_shift: AtomicU32,
    out_shift_or_s: AtomicU32,
    guard_pop_idx: AtomicU32,
    rope_uid: AtomicU64,
    target_uid: AtomicU64,
    guard_pop_uid: AtomicU64,
    guard_pop_head64: AtomicU64,
}

impl LocalIdFwdSlot {
    fn new_empty() -> Self {
        Self {
            seq: AtomicU32::new(0),
            s_in_rev: AtomicU32::new(0),
            lz_bucket: AtomicU32::new(0),
            flags: AtomicU32::new(0),
            target_idx: AtomicU32::new(0),
            in_shift: AtomicU32::new(0),
            out_shift_or_s: AtomicU32::new(0),
            guard_pop_idx: AtomicU32::new(0),
            rope_uid: AtomicU64::new(0),
            target_uid: AtomicU64::new(0),
            guard_pop_uid: AtomicU64::new(0),
            guard_pop_head64: AtomicU64::new(0),
        }
    }
}

/// Lock-free 2-way associative seqlock prefix-guarded online local-`id` forwarding table (Track 36E).
/// Caches `(rope_uid, rev, s, lz_bucket) -> active_core` forwarding aliases with path compression!
/// Holds ZERO owned RCs (100% leak-free, ABA-safe via monotonic `rope_uid` + `bit_uid` validation!).
pub struct CtlLocalIdForwardTable {
    slots: Vec<LocalIdFwdSlot>,
    mask: usize,
}

impl CtlLocalIdForwardTable {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(256).next_power_of_two();
        let mut slots = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(LocalIdFwdSlot::new_empty());
        }
        Self {
            slots,
            mask: cap - 1,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    #[inline(always)]
    fn base_idx(&self, rope_uid: u64, want_key: u32, lz_bucket: u32) -> usize {
        let h = mix64(
            rope_uid.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                ^ ((want_key as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9))
                ^ ((lz_bucket as u64).wrapping_mul(0x94d0_49bb_1331_11eb)),
        );
        (h as usize) & self.mask
    }

    #[inline]
    pub fn get_ways(
        &self,
        rope_uid: u64,
        rev: bool,
        s: i32,
        lz_bucket: u32,
    ) -> ([LocalIdFwdEntry; 2], usize) {
        let mut out = [LocalIdFwdEntry::default(); 2];
        if rope_uid == 0 {
            return (out, 0);
        }
        let want_key = ((s << 1) | (rev as i32)) as u32;
        let base = self.base_idx(rope_uid, want_key, lz_bucket);
        let mut len = 0usize;
        for way in 0..2 {
            let slot = &self.slots[(base + way) & self.mask];
            let s1 = slot.seq.load(Ordering::Acquire);
            if s1 == 0 || (s1 & 1) != 0 {
                continue;
            }
            let ru = slot.rope_uid.load(Ordering::Relaxed);
            let wk = slot.s_in_rev.load(Ordering::Relaxed);
            let lb = slot.lz_bucket.load(Ordering::Relaxed);
            if ru != rope_uid || wk != want_key || lb != lz_bucket {
                continue;
            }
            let fl = slot.flags.load(Ordering::Relaxed);
            let entry = LocalIdFwdEntry {
                fwd_kind: fl & 3,
                target_rev: ((fl >> 2) & 1) != 0,
                target_idx: slot.target_idx.load(Ordering::Relaxed),
                target_uid: slot.target_uid.load(Ordering::Relaxed),
                in_shift: slot.in_shift.load(Ordering::Relaxed) as i32,
                out_shift_or_s: slot.out_shift_or_s.load(Ordering::Relaxed) as i32,
                guard_pop_idx: slot.guard_pop_idx.load(Ordering::Relaxed),
                guard_pop_uid: slot.guard_pop_uid.load(Ordering::Relaxed),
                guard_pop_head64: slot.guard_pop_head64.load(Ordering::Relaxed),
            };
            std::sync::atomic::fence(Ordering::Acquire);
            let s2 = slot.seq.load(Ordering::Acquire);
            if s1 == s2 && entry.fwd_kind != FWD_KIND_NONE && entry.target_uid != 0 {
                out[len] = entry;
                len += 1;
            }
        }
        (out, len)
    }

    #[allow(clippy::too_many_arguments)]
    #[inline]
    pub fn insert(
        &self,
        rope_uid: u64,
        rev: bool,
        s: i32,
        lz_bucket: u32,
        fwd_kind: u32,
        target_idx: u32,
        target_uid: u64,
        target_rev: bool,
        in_shift: i32,
        out_shift_or_s: i32,
        guard_pop_idx: u32,
        guard_pop_uid: u64,
        guard_pop_head64: u64,
    ) {
        if rope_uid == 0 || target_uid == 0 || fwd_kind == FWD_KIND_NONE {
            return;
        }
        let want_key = ((s << 1) | (rev as i32)) as u32;
        let base = self.base_idx(rope_uid, want_key, lz_bucket);
        let s0 = &self.slots[base];
        let way = if s0.seq.load(Ordering::Relaxed) == 0 {
            0
        } else {
            let s1 = &self.slots[(base + 1) & self.mask];
            if s1.seq.load(Ordering::Relaxed) == 0 {
                1
            } else if s0.rope_uid.load(Ordering::Relaxed) == rope_uid
                && s0.s_in_rev.load(Ordering::Relaxed) == want_key
                && s0.lz_bucket.load(Ordering::Relaxed) == lz_bucket
                && s0.guard_pop_uid.load(Ordering::Relaxed) == guard_pop_uid
            {
                0
            } else if s1.rope_uid.load(Ordering::Relaxed) == rope_uid
                && s1.s_in_rev.load(Ordering::Relaxed) == want_key
                && s1.lz_bucket.load(Ordering::Relaxed) == lz_bucket
                && s1.guard_pop_uid.load(Ordering::Relaxed) == guard_pop_uid
            {
                1
            } else {
                ((rope_uid ^ guard_pop_uid ^ (want_key as u64)) as usize) & 1
            }
        };
        let slot = &self.slots[(base + way) & self.mask];
        let seq = slot.seq.load(Ordering::Relaxed);
        if (seq & 1) != 0 {
            return;
        }
        if slot
            .seq
            .compare_exchange(seq, seq.wrapping_add(1), Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return;
        }
        let fl = (fwd_kind & 3) | (u32::from(target_rev) << 2);
        slot.rope_uid.store(rope_uid, Ordering::Relaxed);
        slot.s_in_rev.store(want_key, Ordering::Relaxed);
        slot.lz_bucket.store(lz_bucket, Ordering::Relaxed);
        slot.flags.store(fl, Ordering::Relaxed);
        slot.target_idx.store(target_idx, Ordering::Relaxed);
        slot.target_uid.store(target_uid, Ordering::Relaxed);
        slot.in_shift.store(in_shift as u32, Ordering::Relaxed);
        slot.out_shift_or_s
            .store(out_shift_or_s as u32, Ordering::Relaxed);
        slot.guard_pop_idx.store(guard_pop_idx, Ordering::Relaxed);
        slot.guard_pop_uid.store(guard_pop_uid, Ordering::Relaxed);
        slot.guard_pop_head64
            .store(guard_pop_head64, Ordering::Relaxed);
        slot.seq.store(seq.wrapping_add(2), Ordering::Release);
    }

    pub fn clear(&self) {
        for s in &self.slots {
            s.seq.store(0, Ordering::Relaxed);
        }
    }
}

// =============================================================================
// `FlatEraRing`: Fixed-Capacity Preallocated Ring Buffer for Iterative `CTL_ERA`
// =============================================================================

pub const ERA_TAG_ROPE: u64 = 1;
pub const ERA_TAG_BIT: u64 = 2;

/// Fixed-capacity flat `u64` ring buffer for iterative `CTL_ERA` reclamation (ZERO heap growth!).
pub struct FlatEraRing {
    buf: Vec<u64>,
    mask: usize,
    head: usize,
    tail: usize,
}

impl FlatEraRing {
    pub fn new(capacity_pow2: usize) -> Self {
        let cap = capacity_pow2.max(1024).next_power_of_two();
        Self {
            buf: vec![0u64; cap],
            mask: cap - 1,
            head: 0,
            tail: 0,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.buf.capacity()
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.tail.wrapping_sub(self.head)
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.head == self.tail
    }

    #[inline(always)]
    pub fn push_rope(&mut self, idx: u32) {
        if idx >= 3 {
            // 0 = Id, 1 = X0_CONST, 2 = DEL0_FWD_CONST (immortal constants, zero RC!)
            self.push_raw((ERA_TAG_ROPE << 32) | (idx as u64));
        }
    }

    #[inline(always)]
    pub fn push_bit(&mut self, idx: u32) {
        if idx >= 3 {
            // 0 = Empty, 1 = Zero, 2 = One (immortal constants, zero RC!)
            self.push_raw((ERA_TAG_BIT << 32) | (idx as u64));
        }
    }

    #[inline(always)]
    fn push_raw(&mut self, item: u64) {
        let len = self.len();
        assert!(
            len <= self.mask,
            "FlatEraRing capacity exhausted (cap={})",
            self.buf.len()
        );
        self.buf[self.tail & self.mask] = item;
        self.tail = self.tail.wrapping_add(1);
    }

    #[inline(always)]
    pub fn pop(&mut self) -> Option<(u64, u32)> {
        if self.head == self.tail {
            return None;
        }
        let item = self.buf[self.head & self.mask];
        self.head = self.head.wrapping_add(1);
        Some((item >> 32, item as u32))
    }
}

// =============================================================================
// Slab Configuration & Zero-Heap-Growth Audit Snapshot
// =============================================================================

#[derive(Copy, Clone, Debug)]
pub struct SlabConfig {
    pub l0_cap: usize,
    pub l0_bk_cap: usize,
    pub rope_cap: usize,
    pub bit_cap: usize,
    pub big_limb_cap: usize,
    pub base_pt_cap: usize,
    pub zentry_cap: usize,
    pub zmemo_cap: usize,
    pub rope_memo_cap: usize,
    pub bit_memo_cap: usize,
    pub trans_cap: usize,
    pub drop_cache_cap: usize,
    pub io_ring_cap: usize,
    pub era_ring_cap: usize,
    pub active_ring_cap: usize,
}

impl Default for SlabConfig {
    fn default() -> Self {
        Self {
            l0_cap: 1 << 17,         // 131,072 L0 slots (4 MB)
            l0_bk_cap: 1 << 16,      // 65,536 L0 BK side slots (2 MB)
            rope_cap: 1 << 17,       // 131,072 L1 rope slots (8 MB)
            bit_cap: 1 << 17,        // 131,072 L1 bit slots (8 MB hot + 8 MB aux)
            big_limb_cap: 1 << 15,   // 32,768 BigLimb slots (2 MB)
            base_pt_cap: 1 << 16,    // 65,536 BasePt slots (0.5 MB)
            zentry_cap: 1 << 18,     // 262,144 ZEntry slots (8 MB)
            zmemo_cap: 1 << 17,      // 131,072 ZMemo index slots (2 MB)
            rope_memo_cap: 1 << 18,  // 262,144 CAS buckets (2 MB)
            bit_memo_cap: 1 << 18,   // 262,144 CAS buckets (2 MB)
            trans_cap: 1 << 15,      // 32,768 Transport cache slots (~3.5 MB)
            drop_cache_cap: 1 << 14, // 16,384 Drop cache slots (0.5 MB)
            io_ring_cap: 1 << 14,    // 16,384 IOMsg slots per ring (0.5 MB)
            era_ring_cap: 1 << 17,   // 131,072 ERA ring slots (1 MB)
            active_ring_cap: 1 << 17,// 131,072 Active L0 pairs (1 MB)
        }
    }
}

impl SlabConfig {
    /// Compact preset for small suites (`tests_eal`, `Omega(100k)`) — fast zero-overhead init!
    pub fn compact() -> Self {
        Self {
            l0_cap: 1 << 14,
            l0_bk_cap: 1 << 13,
            rope_cap: 1 << 14,
            bit_cap: 1 << 14,
            big_limb_cap: 1 << 11,
            base_pt_cap: 1 << 13,
            zentry_cap: 1 << 14,
            zmemo_cap: 1 << 14,
            rope_memo_cap: 1 << 15,
            bit_memo_cap: 1 << 15,
            trans_cap: 1 << 12,
            drop_cache_cap: 1 << 11,
            io_ring_cap: 1 << 12,
            era_ring_cap: 1 << 15,
            active_ring_cap: 1 << 14,
        }
    }

    /// Per-worker reusable suite preset (`tests` 1,197 & `uni.blc` Tower-2 50 cases).
    pub fn suite_worker() -> Self {
        Self {
            l0_cap: 1 << 23,
            l0_bk_cap: 1 << 21,
            rope_cap: 1 << 22,
            bit_cap: 1 << 20,
            big_limb_cap: 1 << 16,
            base_pt_cap: 1 << 20,
            zentry_cap: 1 << 23,
            zmemo_cap: 1 << 23,
            rope_memo_cap: 1 << 22,
            bit_memo_cap: 1 << 20,
            trans_cap: 1 << 16,
            drop_cache_cap: 1 << 15,
            io_ring_cap: 1 << 14,
            era_ring_cap: 1 << 20,
            active_ring_cap: 1 << 20,
        }
    }

    /// Large preset for torture benchmarks (`SqAltF0F1(5..6)`, `Comm4_Sq(3)`, `DeadFan(64..128)`, `DoubleConj_m(1..4)`).
    pub fn large() -> Self {
        Self {
            l0_cap: 1 << 19,
            l0_bk_cap: 1 << 18,
            rope_cap: 1 << 20,
            bit_cap: 1 << 20,
            big_limb_cap: 1 << 18,
            base_pt_cap: 1 << 19,
            zentry_cap: 1 << 21,
            zmemo_cap: 1 << 22,
            rope_memo_cap: 1 << 21,
            bit_memo_cap: 1 << 21,
            trans_cap: 1 << 17,
            drop_cache_cap: 1 << 16,
            io_ring_cap: 1 << 16,
            era_ring_cap: 1 << 19,
            active_ring_cap: 1 << 19,
        }
    }

    /// Titan preset for `Comm4_Sq(4)` (`8.45 x 10^182` bits, `608b`, `u > 1M`, `0` heap growth!).
    pub fn titan() -> Self {
        Self {
            l0_cap: 1 << 20,         // 1,048,576 L0 slots (32 MB)
            l0_bk_cap: 1 << 19,      // 524,288 L0 BK side slots (16 MB)
            rope_cap: 1 << 22,       // 4,194,304 L1 rope slots (256 MB)
            bit_cap: 1 << 21,        // 2,097,152 L1 bit slots (256 MB hot + aux)
            big_limb_cap: 1 << 20,   // 1,048,576 BigLimb slots (64 MB)
            base_pt_cap: 1 << 21,    // 2,097,152 BasePt slots (16 MB)
            zentry_cap: 1 << 23,     // 8,388,608 ZEntry slots (256 MB)
            zmemo_cap: 1 << 23,      // 8,388,608 ZMemo index slots (160 MB)
            rope_memo_cap: 1 << 22,  // 4,194,304 CAS buckets (32 MB)
            bit_memo_cap: 1 << 22,   // 4,194,304 CAS buckets (32 MB)
            trans_cap: 1 << 18,      // 262,144 Transport cache slots (~28 MB)
            drop_cache_cap: 1 << 17, // 131,072 Drop cache slots (3 MB)
            io_ring_cap: 1 << 17,    // 131,072 IOMsg slots per ring (4.5 MB)
            era_ring_cap: 1 << 20,   // 1,048,576 ERA ring slots (8 MB)
            active_ring_cap: 1 << 20,// 1,048,576 Active L0 pairs (8 MB)
        }
    }
}
