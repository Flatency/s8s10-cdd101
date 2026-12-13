//! Bit-Exact Cycle-Accurate RTL Verification Simulator for `IN4IN-HW-RTL`.
//!
//! Mirrors EVERY hardware register, pipeline stage, crossbar arbiter, 4-way CAM
//! quiescent-epoch compaction FSM, Vyukov `CTL_IO` ring, and 128B bump-slab +
//! ABA-tagged `CTL_ERA` free-list controller in `rtl_sv/*.sv` cycle-by-cycle!

use std::collections::VecDeque;

use crate::abi_lint::{AbaPtr, CtlMsg, NodeSlab};

// =============================================================================
// Exact Constants (Parity with `in4in_pkg.sv`)
// =============================================================================

pub const EP_UNLINKED: u32 = 0;
pub const EP_ROOT: u32 = 1;
pub const NULL_IDX: u32 = 0xFFFF_FFFF;

pub const TAG_FREE: u32 = 0;
pub const TAG_LAM: u32 = 1;
pub const TAG_APP: u32 = 2;
pub const TAG_LAPP: u32 = 3;
pub const TAG_FRC: u32 = 4;
pub const TAG_NFRC_POS: u32 = 5;
pub const TAG_NFRC_NEG: u32 = 6;
pub const TAG_ERA_POS: u32 = 7;
pub const TAG_ERA_NEG: u32 = 8;
pub const TAG_DUP_POS: u32 = 9;
pub const TAG_DUP_NEG: u32 = 10;
pub const TAG_WAIT_PAIR: u32 = 14;

pub const L0_FLAG_POS: u32 = 1 << 4;
pub const L0_FLAG_LIVE: u32 = 1 << 5;
pub const L0_FLAG_NON_ID_BK: u32 = 1 << 6;

pub const IO_OP_PAIR_REQ: u32 = 1;
pub const IO_OP_ACK_TRUE: u32 = 3;
pub const IO_OP_ACK_FALSE: u32 = 4;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RuleOp {
    None,
    LamApp,
    DupLam,
    DupApp,
    DupDupAnnih,
    DupDupComm,
    DupDupIo,
    EraAny,
    LappAny,
    FrcNfrc,
}

#[inline(always)]
pub fn ep_port(nid: u32, slot: u32) -> u32 {
    ((nid + 1) << 3) | (slot & 7)
}
#[inline(always)]
pub fn ep_is_port(ep: u32) -> bool {
    ep >= 8
}
#[inline(always)]
pub fn ep_node(ep: u32) -> u32 {
    (ep >> 3) - 1
}
#[inline(always)]
pub fn ep_slot(ep: u32) -> u32 {
    ep & 7
}
#[inline(always)]
pub fn get_tag(tf: u32) -> u32 {
    tf & 0xF
}
#[inline(always)]
pub fn tag_is_pos(t: u32) -> bool {
    matches!(t, TAG_LAM | TAG_LAPP | TAG_NFRC_POS | TAG_ERA_POS | TAG_DUP_POS)
}
#[inline(always)]
pub fn tag_aux_arity(t: u32) -> u32 {
    match t {
        TAG_FREE | TAG_ERA_POS | TAG_ERA_NEG => 0,
        TAG_FRC | TAG_NFRC_POS | TAG_NFRC_NEG => 1,
        TAG_WAIT_PAIR => 4,
        _ => 2,
    }
}
#[inline(always)]
pub fn make_tag_flags(t: u32, non_id_bk: bool) -> u32 {
    let mut tf = (t & 0xF) | L0_FLAG_LIVE;
    if tag_is_pos(t) {
        tf |= L0_FLAG_POS;
    }
    if non_id_bk {
        tf |= L0_FLAG_NON_ID_BK;
    }
    tf
}

pub fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

// =============================================================================
// Mirror of `in4in_ctl_era_freelist.sv` (128B Bump + ABA Free-List + SVA)
// =============================================================================

pub struct CtlEraFreeListRtl {
    pub cap: usize,
    pub freelist_mem: Vec<u32>,
    pub era_ring: VecDeque<u32>,
    pub era_ring_cap: usize,
    pub aba_head: AbaPtr,
    pub bump_ptr: u32,
    pub live_cnt: u32,
    pub peak_live: u32,
    pub total_allocs: u64,
    pub total_frees: u64,
    pub sva_checks: u64,
}

impl CtlEraFreeListRtl {
    pub fn new(cap: usize) -> Self {
        assert!(cap % 4 == 0 && cap >= 16, "SLAB_CAP must be multiple of 4 (128B chunks)");
        Self {
            cap,
            freelist_mem: Vec::with_capacity(cap),
            era_ring: VecDeque::with_capacity(256),
            era_ring_cap: 256,
            aba_head: AbaPtr {
                slot_idx: NULL_IDX,
                aba_tag: 1,
            },
            bump_ptr: 0,
            live_cnt: 0,
            peak_live: 0,
            total_allocs: 0,
            total_frees: 0,
            sva_checks: 0,
        }
    }

    #[inline]
    pub fn verify_sva(&mut self, prev_aba_tag: u32) {
        // SVA 1: Exact hardware slot conservation every cycle
        let unbumped = (self.cap as u32) - self.bump_ptr;
        let total = self.live_cnt + (self.freelist_mem.len() as u32) + (self.era_ring.len() as u32) + unbumped;
        assert_eq!(
            total, self.cap as u32,
            "SVA VIOLATION p_exact_slot_conservation: live={} fl={} ring={} unbumped={} cap={}",
            self.live_cnt, self.freelist_mem.len(), self.era_ring.len(), unbumped, self.cap
        );
        // SVA 2: 128B (4-slot) bump alignment
        assert_eq!(self.bump_ptr & 3, 0, "SVA VIOLATION p_bump_128b_aligned");
        assert!((self.bump_ptr as usize) <= self.cap);
        // SVA 3: Strict ABA tag monotonicity
        assert!(self.aba_head.aba_tag >= prev_aba_tag, "SVA VIOLATION p_aba_tag_monotonic");
        self.sva_checks += 1;
    }

    pub fn alloc_n(&mut self, n: usize) -> Option<[u32; 4]> {
        if n == 0 {
            return Some([NULL_IDX; 4]);
        }
        assert!(n <= 4);
        let prev_tag = self.aba_head.aba_tag;
        let mut out = [NULL_IDX; 4];
        if self.freelist_mem.len() >= n {
            for i in 0..n {
                out[i] = self.freelist_mem.pop().unwrap();
            }
            self.aba_head.aba_tag = self.aba_head.aba_tag.wrapping_add(1);
            self.aba_head.slot_idx = *self.freelist_mem.last().unwrap_or(&NULL_IDX);
        } else if ((self.cap as u32) - self.bump_ptr) >= 4 {
            let base = self.bump_ptr;
            self.bump_ptr += 4;
            for i in 0..4 {
                if i < n {
                    out[i] = base + (i as u32);
                } else {
                    self.freelist_mem.push(base + (i as u32));
                    self.aba_head.aba_tag = self.aba_head.aba_tag.wrapping_add(1);
                    self.aba_head.slot_idx = base + (i as u32);
                }
            }
        } else {
            return None;
        }
        self.live_cnt += n as u32;
        if self.live_cnt > self.peak_live {
            self.peak_live = self.live_cnt;
        }
        self.total_allocs += n as u64;
        self.verify_sva(prev_tag);
        Some(out)
    }

    pub fn push_era_free(&mut self, idx: u32) {
        let prev_tag = self.aba_head.aba_tag;
        assert!(self.live_cnt > 0, "double free detected!");
        self.live_cnt -= 1;
        self.total_frees += 1;
        if self.era_ring.len() < self.era_ring_cap {
            self.era_ring.push_back(idx);
        } else {
            self.freelist_mem.push(idx);
            self.aba_head.aba_tag = self.aba_head.aba_tag.wrapping_add(1);
            self.aba_head.slot_idx = idx;
        }
        self.verify_sva(prev_tag);
    }

    pub fn tick_drain_era(&mut self) {
        let prev_tag = self.aba_head.aba_tag;
        if let Some(idx) = self.era_ring.pop_front() {
            self.freelist_mem.push(idx);
            self.aba_head.aba_tag = self.aba_head.aba_tag.wrapping_add(1);
            self.aba_head.slot_idx = idx;
        }
        self.verify_sva(prev_tag);
    }

    pub fn drain_all(&mut self) {
        while !self.era_ring.is_empty() {
            self.tick_drain_era();
        }
    }
}

// =============================================================================
// Mirror of `in4in_ctl_memo_cam.sv` (4-Way Banked CAM + Epoch Compaction FSM)
// =============================================================================

#[derive(Copy, Clone, Debug, Default)]
struct CamWay {
    valid: bool,
    tombstone: bool,
    key_hash: u64,
    rope_key: u64,
    slot_idx: u32,
    rc: u16,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum CamFsm {
    Idle,
    CompactScan,
    CompactDone,
}

pub struct CtlMemoCamRtl {
    pub num_sets: usize,
    pub compact_thresh: u32,
    ways: Vec<[CamWay; 4]>,
    fsm: CamFsm,
    scan_set: usize,
    pub epoch_id: u32,
    pub live_cnt: u32,
    pub tomb_cnt: u32,
    pub hits: u64,
    pub inserts: u64,
    pub compactions: u64,
    pub compact_cycles: u64,
    pub era_reclaims: u64,
}

impl CtlMemoCamRtl {
    pub fn new(num_sets: usize, compact_thresh: u32) -> Self {
        assert!(num_sets.is_power_of_two());
        Self {
            num_sets,
            compact_thresh,
            ways: vec![[CamWay::default(); 4]; num_sets],
            fsm: CamFsm::Idle,
            scan_set: 0,
            epoch_id: 0,
            live_cnt: 0,
            tomb_cnt: 0,
            hits: 0,
            inserts: 0,
            compactions: 0,
            compact_cycles: 0,
            era_reclaims: 0,
        }
    }

    pub fn is_compacting(&self) -> bool {
        self.fsm != CamFsm::Idle
    }

    pub fn trigger_compact(&mut self) {
        if self.fsm == CamFsm::Idle {
            self.fsm = CamFsm::CompactScan;
            self.scan_set = 0;
        }
    }

    pub fn tick_fsm(&mut self) {
        match self.fsm {
            CamFsm::Idle => {
                if self.tomb_cnt >= self.compact_thresh {
                    self.fsm = CamFsm::CompactScan;
                    self.scan_set = 0;
                }
            }
            CamFsm::CompactScan => {
                self.compact_cycles += 1;
                let mut packed = [CamWay::default(); 4];
                let mut wr = 0usize;
                for w in 0..4 {
                    if self.ways[self.scan_set][w].valid {
                        packed[wr] = self.ways[self.scan_set][w];
                        packed[wr].tombstone = false;
                        wr += 1;
                    }
                }
                self.ways[self.scan_set] = packed;
                if self.scan_set + 1 == self.num_sets {
                    self.fsm = CamFsm::CompactDone;
                } else {
                    self.scan_set += 1;
                }
            }
            CamFsm::CompactDone => {
                self.compact_cycles += 1;
                self.tomb_cnt = 0;
                self.epoch_id += 1;
                self.compactions += 1;
                self.fsm = CamFsm::Idle;
                // SVA check: zero tombstones remain across entire CAM
                for s in 0..self.num_sets {
                    for w in 0..4 {
                        assert!(!self.ways[s][w].tombstone, "SVA VIOLATION: tombstone left after compaction");
                    }
                }
            }
        }
    }

    pub fn insert_or_get(&mut self, key_hash: u64, rope_key: u64, cand_slot: u32) -> (bool, u32) {
        while self.is_compacting() {
            self.tick_fsm();
        }
        let set = (key_hash as usize) & (self.num_sets - 1);
        for w in 0..4 {
            let e = &mut self.ways[set][w];
            if e.valid && e.key_hash == key_hash && e.rope_key == rope_key {
                e.rc = e.rc.saturating_add(1);
                self.hits += 1;
                return (true, e.slot_idx);
            }
        }
        // Prefer tombstone reuse, else empty way
        let mut dst = None;
        for w in 0..4 {
            if !self.ways[set][w].valid && self.ways[set][w].tombstone {
                dst = Some((w, true));
                break;
            }
        }
        if dst.is_none() {
            for w in 0..4 {
                if !self.ways[set][w].valid && !self.ways[set][w].tombstone {
                    dst = Some((w, false));
                    break;
                }
            }
        }
        if let Some((w, was_tomb)) = dst {
            self.ways[set][w] = CamWay {
                valid: true,
                tombstone: false,
                key_hash,
                rope_key,
                slot_idx: cand_slot,
                rc: 1,
            };
            self.live_cnt += 1;
            self.inserts += 1;
            if was_tomb {
                self.tomb_cnt -= 1;
            }
            assert!(self.live_cnt + self.tomb_cnt <= (self.num_sets * 4) as u32);
            return (false, cand_slot);
        }
        (false, cand_slot)
    }

    pub fn lookup(&self, key_hash: u64, rope_key: u64) -> Option<u32> {
        let set = (key_hash as usize) & (self.num_sets - 1);
        for w in 0..4 {
            let e = &self.ways[set][w];
            if e.valid && e.key_hash == key_hash && e.rope_key == rope_key {
                return Some(e.slot_idx);
            }
        }
        None
    }

    pub fn rc_dec(&mut self, key_hash: u64, rope_key: u64) -> Option<u32> {
        while self.is_compacting() {
            self.tick_fsm();
        }
        let set = (key_hash as usize) & (self.num_sets - 1);
        for w in 0..4 {
            let e = &mut self.ways[set][w];
            if e.valid && e.key_hash == key_hash && e.rope_key == rope_key {
                if e.rc <= 1 {
                    let sidx = e.slot_idx;
                    e.valid = false;
                    e.tombstone = true;
                    e.rc = 0;
                    self.live_cnt -= 1;
                    self.tomb_cnt += 1;
                    self.era_reclaims += 1;
                    return Some(sidx);
                } else {
                    e.rc -= 1;
                    return None;
                }
            }
        }
        None
    }
}

// =============================================================================
// Mirror of `in4in_l0_pe.sv` + `in4in_top.sv` (Multi-PE Banked Pipeline)
// =============================================================================

#[derive(Clone, Debug)]
struct PeStage2Latch {
    valid: bool,
    rule: RuleOp,
    alloc_cnt: usize,
    pos_id: u32,
    neg_id: u32,
}

impl Default for PeStage2Latch {
    fn default() -> Self {
        Self {
            valid: false,
            rule: RuleOp::None,
            alloc_cnt: 0,
            pos_id: 0,
            neg_id: 0,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RtlRunStats {
    pub cycles: u64,
    pub commits: u64,
    pub ipc: f64,
    pub bank_conflicts: u64,
    pub alloc_stalls: u64,
    pub io_offloads: u64,
    pub cam_hits: u64,
    pub cam_inserts: u64,
    pub cam_compactions: u64,
    pub peak_live_slots: u32,
    pub final_live_slots: u32,
    pub final_aba_tag: u32,
    pub sva_checks: u64,
    pub rule_lam_app: u64,
    pub rule_dup_lam: u64,
    pub rule_dup_app: u64,
    pub rule_dup_dup_annih: u64,
    pub rule_dup_dup_comm: u64,
    pub rule_era: u64,
}

pub struct In4InTopRtl {
    pub n_pe: usize,
    pub n_banks: usize,
    pub slab: Vec<NodeSlab>,
    pub era_fl: CtlEraFreeListRtl,
    pub cam: CtlMemoCamRtl,
    pub active_q: VecDeque<(u32, u32)>,
    pub req_ring: VecDeque<CtlMsg>,
    pub ack_ring: VecDeque<CtlMsg>,
    pe_s2: Vec<PeStage2Latch>,
    rr_ptr: usize,
    pub root_mate: u32,
    pub next_dup_label: u32,
    cam_pinned_keys: Vec<(u64, u64)>,
    // Stats
    pub cycles: u64,
    pub commits: u64,
    pub bank_conflicts: u64,
    pub alloc_stalls: u64,
    pub io_offloads: u64,
    pub rule_lam_app: u64,
    pub rule_dup_lam: u64,
    pub rule_dup_app: u64,
    pub rule_dup_dup_annih: u64,
    pub rule_dup_dup_comm: u64,
    pub rule_era: u64,
}

impl In4InTopRtl {
    pub fn new(n_pe: usize, n_banks: usize, slab_cap: usize, cam_sets: usize) -> Self {
        Self {
            n_pe,
            n_banks,
            slab: vec![NodeSlab::default(); slab_cap],
            era_fl: CtlEraFreeListRtl::new(slab_cap),
            cam: CtlMemoCamRtl::new(cam_sets, (cam_sets / 2) as u32),
            active_q: VecDeque::new(),
            req_ring: VecDeque::new(),
            ack_ring: VecDeque::new(),
            pe_s2: vec![PeStage2Latch::default(); n_pe],
            rr_ptr: 0,
            root_mate: EP_UNLINKED,
            next_dup_label: 1,
            cam_pinned_keys: Vec::new(),
            cycles: 0,
            commits: 0,
            bank_conflicts: 0,
            alloc_stalls: 0,
            io_offloads: 0,
            rule_lam_app: 0,
            rule_dup_lam: 0,
            rule_dup_app: 0,
            rule_dup_dup_annih: 0,
            rule_dup_dup_comm: 0,
            rule_era: 0,
        }
    }

    pub fn alloc_node(&mut self, tag: u32, aux: u32, aux2: u32, non_id_bk: bool) -> u32 {
        let idx = self.era_fl.alloc_n(1).expect("slab exhausted")[0];
        self.slab[idx as usize] = NodeSlab {
            tag_flags: make_tag_flags(tag, non_id_bk),
            ports: [EP_UNLINKED; 3],
            bk_handle: 0,
            aux,
            aux2,
            meta: self.era_fl.aba_head.aba_tag.max(1),
        };
        idx
    }

    fn set_slot_port(&mut self, nid: u32, slot: u32, ep: u32) {
        let n = &mut self.slab[nid as usize];
        if get_tag(n.tag_flags) == TAG_WAIT_PAIR {
            match slot {
                1 => n.ports[1] = ep,
                2 => n.ports[2] = ep,
                3 => n.ports[0] = ep,
                4 => n.aux = ep,
                _ => panic!("invalid WAIT_PAIR slot {}", slot),
            }
        } else {
            n.ports[slot as usize] = ep;
        }
    }

    pub fn link(&mut self, ep_a: u32, ep_b: u32) {
        if ep_a == EP_ROOT {
            self.root_mate = ep_b;
        } else if ep_is_port(ep_a) {
            self.set_slot_port(ep_node(ep_a), ep_slot(ep_a), ep_b);
        }
        if ep_b == EP_ROOT {
            self.root_mate = ep_a;
        } else if ep_is_port(ep_b) {
            self.set_slot_port(ep_node(ep_b), ep_slot(ep_b), ep_a);
        }
        if ep_is_port(ep_a) && ep_is_port(ep_b) && ep_slot(ep_a) == 0 && ep_slot(ep_b) == 0 {
            let n0 = ep_node(ep_a);
            let n1 = ep_node(ep_b);
            let t0 = get_tag(self.slab[n0 as usize].tag_flags);
            let t1 = get_tag(self.slab[n1 as usize].tag_flags);
            if t0 != TAG_WAIT_PAIR && t1 != TAG_WAIT_PAIR {
                if tag_is_pos(t0) {
                    self.active_q.push_back((n0, n1));
                } else {
                    self.active_q.push_back((n1, n0));
                }
            }
        }
    }

    fn classify_pair(&self, pos_n: &NodeSlab, neg_n: &NodeSlab) -> (RuleOp, usize, bool) {
        if (pos_n.tag_flags & L0_FLAG_LIVE) == 0 || (neg_n.tag_flags & L0_FLAG_LIVE) == 0 {
            return (RuleOp::None, 0, false);
        }
        let tp = get_tag(pos_n.tag_flags);
        let tn = get_tag(neg_n.tag_flags);
        let non_id = ((pos_n.tag_flags | neg_n.tag_flags) & L0_FLAG_NON_ID_BK) != 0;

        if tp == TAG_ERA_POS || tn == TAG_ERA_NEG {
            let other_t = if tp == TAG_ERA_POS { tn } else { tp };
            let ar = tag_aux_arity(other_t).min(2) as usize;
            return (RuleOp::EraAny, ar, false);
        }
        if tp == TAG_LAM && tn == TAG_APP {
            return (RuleOp::LamApp, 0, false);
        }
        if tp == TAG_LAM && tn == TAG_DUP_NEG {
            return (RuleOp::DupLam, 4, false);
        }
        if tp == TAG_DUP_POS && tn == TAG_APP {
            return (RuleOp::DupApp, 4, false);
        }
        if tp == TAG_DUP_POS && tn == TAG_DUP_NEG {
            if non_id {
                return (RuleOp::DupDupIo, 0, true);
            } else if pos_n.aux == neg_n.aux {
                return (RuleOp::DupDupAnnih, 0, false);
            } else {
                return (RuleOp::DupDupComm, 4, false);
            }
        }
        if tp == TAG_LAPP {
            return (RuleOp::LappAny, if tn == TAG_DUP_NEG { 4 } else { 0 }, false);
        }
        if (tp == TAG_NFRC_POS && tn == TAG_FRC) || (tp == TAG_LAM && tn == TAG_NFRC_NEG) {
            return (RuleOp::FrcNfrc, 0, false);
        }
        (RuleOp::None, 0, false)
    }

    /// Execute ONE exact RTL clock cycle of `in4in_top` (Stage 2 commit + Stage 1 fetch + CTL_IO/CAM/ERA).
    pub fn tick_cycle(&mut self) -> bool {
        self.cycles += 1;
        let mut progressed = false;

        // ---------------------------------------------------------------------
        // 0. Service Layer-1 `Pure-F+` Oracle & `CTL_MEMO` CAM on `req_ring` -> `ack_ring`
        // ---------------------------------------------------------------------
        self.cam.tick_fsm();
        if let Some(req) = self.req_ring.pop_front() {
            progressed = true;
            // Hash-cons canonical Pure-F+ rope pair key in 4-way hardware `CTL_MEMO` CAM!
            let key: u64 = ((req.arg0_rope as u64) << 32) | (req.arg1_rope as u64);
            let h = mix64(key);
            let (_hit, _slot) = self.cam.insert_or_get(h, key, req.wait_slot);
            self.cam_pinned_keys.push((h, key));
            // Deterministic Pure-F+ / S8S10 label equivalence check
            let ans = req.aux0 == req.aux1;
            let ack = CtlMsg {
                op_flags: if ans { IO_OP_ACK_TRUE } else { IO_OP_ACK_FALSE },
                wait_slot: req.wait_slot,
                arg0_rope: req.arg0_rope,
                arg1_rope: req.arg1_rope,
                epoch_seq: req.epoch_seq,
                src_lane: req.src_lane,
                aux0: req.aux0,
                aux1: req.aux1,
            };
            self.ack_ring.push_back(ack);
        }

        // Drain 1 ACK per cycle to resolve `TAG_WAIT_PAIR` back into L0
        if let Some(ack) = self.ack_ring.pop_front() {
            progressed = true;
            let ws = ack.wait_slot;
            let wn = self.slab[ws as usize];
            if get_tag(wn.tag_flags) == TAG_WAIT_PAIR {
                let p1 = wn.ports[1];
                let p2 = wn.ports[2];
                let n1 = wn.ports[0];
                let n2 = wn.aux;

                if ack.op_flags == IO_OP_ACK_TRUE {
                    // Sequential transitive wire fusion while `ws` is still live (handles all self-wires!)
                    let p1 = self.slab[ws as usize].ports[1];
                    let n1 = self.slab[ws as usize].ports[0];
                    if p1 != ep_port(ws, 3) && n1 != ep_port(ws, 1) {
                        self.link(p1, n1);
                    }
                    let p2 = self.slab[ws as usize].ports[2];
                    let n2 = self.slab[ws as usize].aux;
                    if p2 != ep_port(ws, 4) && n2 != ep_port(ws, 2) {
                        self.link(p2, n2);
                    }
                    self.slab[ws as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(ws);
                    self.commits += 1;
                    self.rule_dup_dup_annih += 1;
                } else if let Some(ids) = self.era_fl.alloc_n(4) {
                    let (dn0, dn1, dp0, dp1) = (ids[0], ids[1], ids[2], ids[3]);
                    let lp = ack.aux0;
                    let ln = ack.aux1;
                    let ln0 = (mix64(((ln as u64) << 32) | (lp as u64) ^ 0x1111_2222) as u32).max(1);
                    let ln1 = (mix64(((ln as u64) << 32) | (lp as u64) ^ 0x3333_4444) as u32).max(1);
                    self.slab[ws as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(ws);
                    let mk = |tag: u32, lbl: u32, rope: u32| NodeSlab {
                        tag_flags: make_tag_flags(tag, rope != 0),
                        ports: [EP_UNLINKED; 3],
                        bk_handle: 0,
                        aux: lbl,
                        aux2: rope,
                        meta: 1,
                    };
                    self.slab[dn0 as usize] = mk(TAG_DUP_NEG, ln0, ack.arg1_rope);
                    self.slab[dn1 as usize] = mk(TAG_DUP_NEG, ln1, ack.arg1_rope);
                    self.slab[dp0 as usize] = mk(TAG_DUP_POS, lp, ack.arg0_rope);
                    self.slab[dp1 as usize] = mk(TAG_DUP_POS, lp, ack.arg0_rope);
                    let remap = |ep: u32| -> u32 {
                        if ep_is_port(ep) && ep_node(ep) == ws {
                            match ep_slot(ep) {
                                1 => ep_port(dn0, 0),
                                2 => ep_port(dn1, 0),
                                3 => ep_port(dp0, 0),
                                4 => ep_port(dp1, 0),
                                _ => ep,
                            }
                        } else {
                            ep
                        }
                    };
                    self.link(ep_port(dn0, 0), remap(p1));
                    self.link(ep_port(dn1, 0), remap(p2));
                    self.link(ep_port(dp0, 0), remap(n1));
                    self.link(ep_port(dp1, 0), remap(n2));
                    self.link(ep_port(dn0, 1), ep_port(dp0, 1));
                    self.link(ep_port(dn0, 2), ep_port(dp1, 1));
                    self.link(ep_port(dn1, 1), ep_port(dp0, 2));
                    self.link(ep_port(dn1, 2), ep_port(dp1, 2));
                    self.commits += 1;
                    self.rule_dup_dup_comm += 1;
                }
            }
        }

        // ---------------------------------------------------------------------
        // 1. Stage 2 Commit across all `N_PE` tiles (round-robin allocator grant)
        // ---------------------------------------------------------------------
        let mut alloc_used_this_cycle = false;
        let mut pe_freed_s2 = vec![false; self.n_pe];

        for k in 0..self.n_pe {
            let p = (k + self.rr_ptr) % self.n_pe;
            if !self.pe_s2[p].valid {
                continue;
            }
            let s2 = self.pe_s2[p].clone();
            if s2.alloc_cnt > 0 && alloc_used_this_cycle {
                self.alloc_stalls += 1;
                continue;
            }
            let alloc_ids = if s2.alloc_cnt > 0 {
                alloc_used_this_cycle = true;
                match self.era_fl.alloc_n(s2.alloc_cnt) {
                    Some(ids) => ids,
                    None => {
                        self.alloc_stalls += 1;
                        continue;
                    }
                }
            } else {
                [NULL_IDX; 4]
            };

            // Refresh live endpoints from SRAM (handles concurrent neighbor updates cleanly)
            let pn = self.slab[s2.pos_id as usize];
            let nn = self.slab[s2.neg_id as usize];

            match s2.rule {
                RuleOp::LamApp => {
                    // Sequential transitive fusion while slots are live (handles `λx. x` self-wire!)
                    let a1 = self.slab[s2.pos_id as usize].ports[1];
                    let b1 = self.slab[s2.neg_id as usize].ports[2];
                    if a1 != ep_port(s2.neg_id, 2) {
                        self.link(a1, b1);
                    }
                    let a2 = self.slab[s2.pos_id as usize].ports[2];
                    let b2 = self.slab[s2.neg_id as usize].ports[1];
                    if a2 != ep_port(s2.neg_id, 1) {
                        self.link(a2, b2);
                    }
                    self.slab[s2.pos_id as usize].tag_flags = TAG_FREE;
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.pos_id);
                    self.era_fl.push_era_free(s2.neg_id);
                    self.commits += 1;
                    self.rule_lam_app += 1;
                }
                RuleOp::DupLam => {
                    let (l0, l1, db, dv) = (alloc_ids[0], alloc_ids[1], alloc_ids[2], alloc_ids[3]);
                    let d_lbl = nn.aux;
                    let d_rope = nn.aux2;
                    let non_id = (nn.tag_flags & L0_FLAG_NON_ID_BK) != 0;
                    self.slab[s2.pos_id as usize].tag_flags = TAG_FREE;
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.pos_id);
                    self.era_fl.push_era_free(s2.neg_id);

                    self.slab[l0 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_LAM, false), meta: 1, ..Default::default() };
                    self.slab[l1 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_LAM, false), meta: 1, ..Default::default() };
                    self.slab[db as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_NEG, non_id), aux: d_lbl, aux2: d_rope, meta: 1, ..Default::default() };
                    self.slab[dv as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_POS, non_id), aux: d_lbl, aux2: d_rope, meta: 1, ..Default::default() };

                    self.link(ep_port(l0, 0), nn.ports[1]);
                    self.link(ep_port(l1, 0), nn.ports[2]);
                    self.link(ep_port(db, 0), pn.ports[1]);
                    self.link(ep_port(dv, 0), pn.ports[2]);
                    self.link(ep_port(l0, 1), ep_port(db, 1));
                    self.link(ep_port(l1, 1), ep_port(db, 2));
                    self.link(ep_port(l0, 2), ep_port(dv, 1));
                    self.link(ep_port(l1, 2), ep_port(dv, 2));
                    self.commits += 1;
                    self.rule_dup_lam += 1;
                }
                RuleOp::DupApp => {
                    let (a0, a1, da, dr) = (alloc_ids[0], alloc_ids[1], alloc_ids[2], alloc_ids[3]);
                    let d_lbl = pn.aux;
                    let d_rope = pn.aux2;
                    let non_id = (pn.tag_flags & L0_FLAG_NON_ID_BK) != 0;
                    self.slab[s2.pos_id as usize].tag_flags = TAG_FREE;
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.pos_id);
                    self.era_fl.push_era_free(s2.neg_id);

                    self.slab[a0 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_APP, false), meta: 1, ..Default::default() };
                    self.slab[a1 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_APP, false), meta: 1, ..Default::default() };
                    self.slab[da as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_NEG, non_id), aux: d_lbl, aux2: d_rope, meta: 1, ..Default::default() };
                    self.slab[dr as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_POS, non_id), aux: d_lbl, aux2: d_rope, meta: 1, ..Default::default() };

                    self.link(ep_port(a0, 0), pn.ports[1]);
                    self.link(ep_port(a1, 0), pn.ports[2]);
                    self.link(ep_port(da, 0), nn.ports[1]);
                    self.link(ep_port(dr, 0), nn.ports[2]);
                    self.link(ep_port(a0, 1), ep_port(da, 1));
                    self.link(ep_port(a1, 1), ep_port(da, 2));
                    self.link(ep_port(a0, 2), ep_port(dr, 1));
                    self.link(ep_port(a1, 2), ep_port(dr, 2));
                    self.commits += 1;
                    self.rule_dup_app += 1;
                }
                RuleOp::DupDupAnnih => {
                    let a1 = self.slab[s2.pos_id as usize].ports[1];
                    let b1 = self.slab[s2.neg_id as usize].ports[1];
                    if a1 != ep_port(s2.neg_id, 1) {
                        self.link(a1, b1);
                    }
                    let a2 = self.slab[s2.pos_id as usize].ports[2];
                    let b2 = self.slab[s2.neg_id as usize].ports[2];
                    if a2 != ep_port(s2.neg_id, 2) {
                        self.link(a2, b2);
                    }
                    self.slab[s2.pos_id as usize].tag_flags = TAG_FREE;
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.pos_id);
                    self.era_fl.push_era_free(s2.neg_id);
                    self.commits += 1;
                    self.rule_dup_dup_annih += 1;
                }
                RuleOp::DupDupComm => {
                    let (dn0, dn1, dp0, dp1) = (alloc_ids[0], alloc_ids[1], alloc_ids[2], alloc_ids[3]);
                    let lp = pn.aux;
                    let ln = nn.aux;
                    // Deterministic scope-branch label derivation (preserves within-branch annihilation
                    // while separating cross-branch copies, matching S8S10 bookkeeping!)
                    let ln0 = (mix64(((ln as u64) << 32) | (lp as u64) ^ 0x1111_2222) as u32).max(1);
                    let ln1 = (mix64(((ln as u64) << 32) | (lp as u64) ^ 0x3333_4444) as u32).max(1);
                    self.slab[s2.pos_id as usize].tag_flags = TAG_FREE;
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.pos_id);
                    self.era_fl.push_era_free(s2.neg_id);

                    self.slab[dn0 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_NEG, false), aux: ln0, meta: 1, ..Default::default() };
                    self.slab[dn1 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_NEG, false), aux: ln1, meta: 1, ..Default::default() };
                    self.slab[dp0 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_POS, false), aux: lp, meta: 1, ..Default::default() };
                    self.slab[dp1 as usize] = NodeSlab { tag_flags: make_tag_flags(TAG_DUP_POS, false), aux: lp, meta: 1, ..Default::default() };

                    self.link(ep_port(dn0, 0), pn.ports[1]);
                    self.link(ep_port(dn1, 0), pn.ports[2]);
                    self.link(ep_port(dp0, 0), nn.ports[1]);
                    self.link(ep_port(dp1, 0), nn.ports[2]);
                    self.link(ep_port(dn0, 1), ep_port(dp0, 1));
                    self.link(ep_port(dn0, 2), ep_port(dp1, 1));
                    self.link(ep_port(dn1, 1), ep_port(dp0, 2));
                    self.link(ep_port(dn1, 2), ep_port(dp1, 2));
                    self.commits += 1;
                    self.rule_dup_dup_comm += 1;
                }
                RuleOp::DupDupIo => {
                    // Reuse pos_id as WAIT_PAIR, free neg_id, relink all 4 external endpoints to wait_slot!
                    let (raw_p1, raw_p2, raw_n1, raw_n2) = (pn.ports[1], pn.ports[2], nn.ports[1], nn.ports[2]);
                    let remap_io = |ep: u32| -> u32 {
                        if ep_is_port(ep) && ep_node(ep) == s2.neg_id {
                            match ep_slot(ep) {
                                1 => ep_port(s2.pos_id, 3),
                                2 => ep_port(s2.pos_id, 4),
                                _ => ep,
                            }
                        } else {
                            ep
                        }
                    };
                    let (p1, p2, n1, n2) = (remap_io(raw_p1), remap_io(raw_p2), remap_io(raw_n1), remap_io(raw_n2));
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.neg_id);
                    self.slab[s2.pos_id as usize] = NodeSlab {
                        tag_flags: make_tag_flags(TAG_WAIT_PAIR, true),
                        ports: [EP_UNLINKED; 3],
                        bk_handle: 0,
                        aux: EP_UNLINKED,
                        aux2: pn.aux2,
                        meta: pn.meta,
                    };
                    self.link(ep_port(s2.pos_id, 1), p1);
                    self.link(ep_port(s2.pos_id, 2), p2);
                    self.link(ep_port(s2.pos_id, 3), n1);
                    self.link(ep_port(s2.pos_id, 4), n2);
                    self.req_ring.push_back(CtlMsg {
                        op_flags: IO_OP_PAIR_REQ,
                        wait_slot: s2.pos_id,
                        arg0_rope: pn.aux2,
                        arg1_rope: nn.aux2,
                        epoch_seq: self.io_offloads as u32,
                        src_lane: p as u32,
                        aux0: pn.aux,
                        aux1: nn.aux,
                    });
                    self.io_offloads += 1;
                }
                RuleOp::EraAny => {
                    let tp = get_tag(pn.tag_flags);
                    let (era_id, other_id, other_n) = if tp == TAG_ERA_POS {
                        (s2.pos_id, s2.neg_id, nn)
                    } else {
                        (s2.neg_id, s2.pos_id, pn)
                    };
                    let other_t = get_tag(other_n.tag_flags);
                    self.slab[era_id as usize].tag_flags = TAG_FREE;
                    self.slab[other_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(era_id);
                    self.era_fl.push_era_free(other_id);

                    if s2.alloc_cnt >= 1 {
                        let e0 = alloc_ids[0];
                        let et0 = if other_t == TAG_LAM || other_t == TAG_DUP_NEG { TAG_ERA_NEG } else { TAG_ERA_POS };
                        self.slab[e0 as usize] = NodeSlab { tag_flags: make_tag_flags(et0, false), meta: 1, ..Default::default() };
                        self.link(ep_port(e0, 0), other_n.ports[1]);
                    }
                    if s2.alloc_cnt >= 2 {
                        let e1 = alloc_ids[1];
                        let et1 = if other_t == TAG_APP || other_t == TAG_DUP_NEG { TAG_ERA_NEG } else { TAG_ERA_POS };
                        self.slab[e1 as usize] = NodeSlab { tag_flags: make_tag_flags(et1, false), meta: 1, ..Default::default() };
                        self.link(ep_port(e1, 0), other_n.ports[2]);
                    }
                    self.commits += 1;
                    self.rule_era += 1;
                }
                RuleOp::LappAny | RuleOp::FrcNfrc => {
                    self.slab[s2.pos_id as usize].tag_flags = TAG_FREE;
                    self.slab[s2.neg_id as usize].tag_flags = TAG_FREE;
                    self.era_fl.push_era_free(s2.pos_id);
                    self.era_fl.push_era_free(s2.neg_id);
                    self.link(pn.ports[1], nn.ports[1]);
                    self.link(pn.ports[2], nn.ports[2]);
                    self.commits += 1;
                }
                RuleOp::None => {}
            }

            self.pe_s2[p].valid = false;
            pe_freed_s2[p] = true;
            progressed = true;
        }

        // ---------------------------------------------------------------------
        // 2. Stage 1 Fetch & Banked Crossbar Arbitration across `N_PE` tiles
        // ---------------------------------------------------------------------
        let mut bank_busy = vec![false; self.n_banks];
        let mut touched_nodes: Vec<u32> = Vec::with_capacity(self.n_pe * 6);
        let mut deferred: Vec<(u32, u32)> = Vec::new();

        for k in 0..self.n_pe {
            let p = (k + self.rr_ptr) % self.n_pe;
            if self.pe_s2[p].valid {
                continue;
            }
            let (pos_id, neg_id) = match self.active_q.pop_front() {
                Some(pair) => pair,
                None => break,
            };
            let bp = (pos_id as usize) & (self.n_banks - 1);
            let bn = (neg_id as usize) & (self.n_banks - 1);

            // Check 1-hop disjointness against already-issued S1/S2 PEs in this cycle
            let pn = self.slab[pos_id as usize];
            let nn = self.slab[neg_id as usize];
            let mut fp = [pos_id, neg_id, NULL_IDX, NULL_IDX, NULL_IDX, NULL_IDX];
            if ep_is_port(pn.ports[1]) { fp[2] = ep_node(pn.ports[1]); }
            if ep_is_port(pn.ports[2]) { fp[3] = ep_node(pn.ports[2]); }
            if ep_is_port(nn.ports[1]) { fp[4] = ep_node(nn.ports[1]); }
            if ep_is_port(nn.ports[2]) { fp[5] = ep_node(nn.ports[2]); }

            let conflict = bank_busy[bp]
                || bank_busy[bn]
                || fp.iter().any(|&x| x != NULL_IDX && touched_nodes.contains(&x));
            if conflict {
                self.bank_conflicts += 1;
                deferred.push((pos_id, neg_id));
                continue;
            }
            let (rule, alloc_cnt, _needs_io) = self.classify_pair(&pn, &nn);
            if rule == RuleOp::None {
                continue;
            }
            bank_busy[bp] = true;
            bank_busy[bn] = true;
            for &x in &fp {
                if x != NULL_IDX {
                    touched_nodes.push(x);
                }
            }
            self.pe_s2[p] = PeStage2Latch {
                valid: true,
                rule,
                alloc_cnt,
                pos_id,
                neg_id,
            };
            progressed = true;
        }
        for pair in deferred.into_iter().rev() {
            self.active_q.push_front(pair);
        }

        // ---------------------------------------------------------------------
        // 3. `CTL_ERA` Ring Drain + Round-Robin Advance
        // ---------------------------------------------------------------------
        self.era_fl.tick_drain_era();
        self.rr_ptr = (self.rr_ptr + 1) % self.n_pe;

        let any_s2 = self.pe_s2.iter().any(|s| s.valid);
        progressed || any_s2 || !self.active_q.is_empty() || !self.req_ring.is_empty() || !self.ack_ring.is_empty()
    }

    pub fn run_until_done(&mut self, max_commits: u64, max_cycles: u64) {
        while self.commits < max_commits && self.cycles < max_cycles {
            let active = self.tick_cycle();
            if !active {
                break;
            }
        }
        self.era_fl.drain_all();
    }

    /// Reclaim every remaining live node & CAM pin cleanly via `CTL_ERA` to verify `0` leaks!
    pub fn teardown_all_live(&mut self) {
        let pins = std::mem::take(&mut self.cam_pinned_keys);
        for (h, key) in pins {
            let _ = self.cam.rc_dec(h, key);
        }
        assert_eq!(self.cam.live_cnt, 0, "CAM LEAK DETECTED after teardown!");
        for i in 0..self.slab.len() {
            if (self.slab[i].tag_flags & L0_FLAG_LIVE) != 0 {
                self.slab[i].tag_flags = TAG_FREE;
                self.era_fl.push_era_free(i as u32);
            }
        }
        self.era_fl.drain_all();
        assert_eq!(self.era_fl.live_cnt, 0, "LEAK DETECTED after teardown!");
    }

    pub fn stats(&self) -> RtlRunStats {
        RtlRunStats {
            cycles: self.cycles,
            commits: self.commits,
            ipc: if self.cycles > 0 { self.commits as f64 / self.cycles as f64 } else { 0.0 },
            bank_conflicts: self.bank_conflicts,
            alloc_stalls: self.alloc_stalls,
            io_offloads: self.io_offloads,
            cam_hits: self.cam.hits,
            cam_inserts: self.cam.inserts,
            cam_compactions: self.cam.compactions,
            peak_live_slots: self.era_fl.peak_live,
            final_live_slots: self.era_fl.live_cnt,
            final_aba_tag: self.era_fl.aba_head.aba_tag,
            sva_checks: self.era_fl.sva_checks,
            rule_lam_app: self.rule_lam_app,
            rule_dup_lam: self.rule_dup_lam,
            rule_dup_app: self.rule_dup_app,
            rule_dup_dup_annih: self.rule_dup_dup_annih,
            rule_dup_dup_comm: self.rule_dup_dup_comm,
            rule_era: self.rule_era,
        }
    }
}

// =============================================================================
// Minimal De Bruijn Lambda-Calculus AST, Compiler to `In4InTopRtl`, & Readback
// =============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Term {
    Var(usize),
    Lam(Box<Term>),
    App(Box<Term>, Box<Term>),
}

impl Term {
    pub fn church(n: usize) -> Term {
        // λf. λx. f^n x  (De Bruijn: f=1, x=0)
        let mut body = Term::Var(0);
        for _ in 0..n {
            body = Term::App(Box::new(Term::Var(1)), Box::new(body));
        }
        Term::Lam(Box::new(Term::Lam(Box::new(body))))
    }

    pub fn not_lin() -> Term {
        // λp. λx0. λx1. p x1 x0  (p=2, x0=1, x1=0)
        Term::Lam(Box::new(Term::Lam(Box::new(Term::Lam(Box::new(Term::App(
            Box::new(Term::App(Box::new(Term::Var(2)), Box::new(Term::Var(0)))),
            Box::new(Term::Var(1)),
        )))))))
    }

    pub fn id_bool() -> Term {
        // λp. λx0. λx1. p x0 x1  (p=2, x0=1, x1=0)
        Term::Lam(Box::new(Term::Lam(Box::new(Term::Lam(Box::new(Term::App(
            Box::new(Term::App(Box::new(Term::Var(2)), Box::new(Term::Var(1)))),
            Box::new(Term::Var(0)),
        )))))))
    }

    pub fn omega() -> Term {
        // (λx. x x) (λy. y y)
        let d = Term::Lam(Box::new(Term::App(Box::new(Term::Var(0)), Box::new(Term::Var(0)))));
        Term::App(Box::new(d.clone()), Box::new(d))
    }

    /// `dist_k`: `(λf. λx. f^2 x) ((λg. λy. g^k y))` or depth-k `DUP` distribution chain:
    /// `C2 (C_k)` reduces cleanly to Church numeral `k^2` via `DUP><LAM` + `DUP><APP` + `DUP><DUP`!
    pub fn dist_k(k: usize) -> Term {
        // (λh. h (λy. y)) (C2 (C_k)) -> wait: C2 C_k = C_{k^2}!
        // Even better: C2 applied to Church(k) tests k-deep DUP><LAM & DUP><APP distribution -> exact C_{k*k}!
        Term::App(Box::new(Term::church(2)), Box::new(Term::church(k)))
    }

    /// `RC2^k`: `C2 (C2 (... (C2 not_lin)...))` (k nested Church-2 towers over linear `not_lin`).
    pub fn rc2_k(k: usize) -> Term {
        let mut cur = Term::not_lin();
        for _ in 0..k {
            cur = Term::App(Box::new(Term::church(2)), Box::new(cur));
        }
        cur
    }
}

/// Compile closed De Bruijn `Term` directly into `In4InTopRtl`'s 256-bit `NodeSlab` SRAM.
/// When `enable_l1_bk` is true, attaches Layer-1 rope handles (`L0_FLAG_NON_ID_BK`) to `DUP` nodes
/// so `DUP><DUP` exercises the hardware Vyukov `CTL_IO` ring + `CTL_MEMO` CAM!
pub fn compile_term_into_rtl(rtl: &mut In4InTopRtl, term: &Term, enable_l1_bk: bool) {
    let mut env_uses: Vec<Vec<u32>> = Vec::new();
    compile_into_socket(rtl, term, EP_ROOT, &mut env_uses, enable_l1_bk);
}

fn compile_into_socket(
    rtl: &mut In4InTopRtl,
    term: &Term,
    target_neg_ep: u32,
    env_uses: &mut Vec<Vec<u32>>,
    enable_l1_bk: bool,
) {
    match term {
        Term::Var(idx) => {
            let slot = env_uses.len() - 1 - *idx;
            env_uses[slot].push(target_neg_ep);
        }
        Term::Lam(body) => {
            let lam = rtl.alloc_node(TAG_LAM, 0, 0, false);
            rtl.link(ep_port(lam, 0), target_neg_ep);
            env_uses.push(Vec::new());
            compile_into_socket(rtl, body, ep_port(lam, 1), env_uses, enable_l1_bk);
            let uses = env_uses.pop().unwrap();
            match uses.len() {
                0 => {
                    let era = rtl.alloc_node(TAG_ERA_NEG, 0, 0, false);
                    rtl.link(ep_port(lam, 2), ep_port(era, 0));
                }
                1 => {
                    rtl.link(ep_port(lam, 2), uses[0]);
                }
                _ => {
                    // Build binary tree of `DUP_NEG` with unique label (and optional Layer-1 rope handle)
                    let lbl = rtl.next_dup_label;
                    rtl.next_dup_label += 1;
                    let rope_h = if enable_l1_bk {
                        // Canonical Pure-F+ BShift rope class (shared across identical C2 layers -> tests CTL_MEMO CAM hits!)
                        1 + (uses.len() as u32 % 4)
                    } else {
                        0
                    };
                    let mut cur_pos_ep = ep_port(lam, 2);
                    for i in 0..(uses.len() - 1) {
                        let dup = rtl.alloc_node(TAG_DUP_NEG, lbl, rope_h, enable_l1_bk);
                        rtl.link(cur_pos_ep, ep_port(dup, 0));
                        rtl.link(ep_port(dup, 1), uses[i]);
                        if i + 2 == uses.len() {
                            rtl.link(ep_port(dup, 2), uses[i + 1]);
                        } else {
                            cur_pos_ep = ep_port(dup, 2);
                        }
                    }
                }
            }
        }
        Term::App(f, a) => {
            let app = rtl.alloc_node(TAG_APP, 0, 0, false);
            rtl.link(ep_port(app, 2), target_neg_ep);
            compile_into_socket(rtl, f, ep_port(app, 0), env_uses, enable_l1_bk);
            compile_into_socket(rtl, a, ep_port(app, 1), env_uses, enable_l1_bk);
        }
    }
}

/// Read back normal-form De Bruijn `Term` directly from `In4InTopRtl`'s 256-bit `NodeSlab` SRAM!
pub fn readback_rtl_term(rtl: &In4InTopRtl) -> Term {
    let mut lam_stack: Vec<u32> = Vec::new();
    let mut dup_branch: Vec<(u32, u32)> = Vec::new(); // (dup_label, branch_slot 1 or 2)
    readback_ep(rtl, rtl.root_mate, &mut lam_stack, &mut dup_branch)
}

fn readback_ep(
    rtl: &In4InTopRtl,
    ep: u32,
    lam_stack: &mut Vec<u32>,
    dup_branch: &mut Vec<(u32, u32)>,
) -> Term {
    assert!(ep_is_port(ep), "unexpected unlinked/root endpoint during readback: {}", ep);
    let nid = ep_node(ep);
    let slot = ep_slot(ep);
    let node = rtl.slab[nid as usize];
    let tag = get_tag(node.tag_flags);

    match (tag, slot) {
        (TAG_LAM, 0) => {
            lam_stack.push(nid);
            let body = readback_ep(rtl, node.ports[1], lam_stack, dup_branch);
            lam_stack.pop();
            Term::Lam(Box::new(body))
        }
        (TAG_LAM, 2) => {
            // Bound variable occurrence! Find `nid` in `lam_stack`
            let pos = lam_stack.iter().rposition(|&x| x == nid).expect("unbound var in readback");
            let db_idx = lam_stack.len() - 1 - pos;
            Term::Var(db_idx)
        }
        (TAG_APP, 2) => {
            let f = readback_ep(rtl, node.ports[0], lam_stack, dup_branch);
            let a = readback_ep(rtl, node.ports[1], lam_stack, dup_branch);
            Term::App(Box::new(f), Box::new(a))
        }
        (TAG_DUP_NEG, 1) | (TAG_DUP_NEG, 2) => {
            dup_branch.push((node.aux, slot));
            let res = readback_ep(rtl, node.ports[0], lam_stack, dup_branch);
            dup_branch.pop();
            res
        }
        (TAG_DUP_POS, 0) => {
            // Match branch for this DUP label
            let idx = dup_branch
                .iter()
                .rposition(|&(lbl, _)| lbl == node.aux)
                .expect("unmatched DUP_POS during readback");
            let (_, br) = dup_branch.remove(idx);
            let res = readback_ep(rtl, node.ports[br as usize], lam_stack, dup_branch);
            dup_branch.insert(idx, (node.aux, br));
            res
        }
        other => panic!("unexpected node/slot {:?} during readback (nid={})", other, nid),
    }
}
