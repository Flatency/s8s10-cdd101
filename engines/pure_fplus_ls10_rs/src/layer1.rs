//! Layer 1 (`LS10Net`) + Layer 2 (`Safe-η` with 1-bit `has_sub_unit_dup` & `rb_pinned` guards) +
//! Unified 3-Layer Driver (`reduce_term`) for Pure-$F^+$ 10-Tag Lambdascope (`ls10_bk_rs_v2`).
//!
//! Sprint 18B Upgrades:
//! - Feature 1: Level-invariant Pure-$F^+$ `ClosedBox` (Default `ClosedBox + DynClone` & `--strict-opt`
//!   `ClosedNFBox`), `EagerEra`, 1-bit `solo` `dupNeg`-`eraNeg` O(1) shortcut, and `DeadAppEra`.
//! - Feature 2: Non-expanding O(1) local Brown-Geoghegan absorption in `cat_mix` (`rope.rs`).
//! - Feature 3: Refcount-aware single-owner (`Arc::strong_count == 1`) linear-chain AVL balancing,
//!   enabled by exact stale-wire clearing in `step_pair` / `resolve_and_link` / `drain_era`.

use std::cmp::{Ordering, Reverse};
use std::collections::{BinaryHeap, VecDeque};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

use crate::bits::{BitLen, LSDyadicPoint, LocalBitOps};
use crate::layer0::{
    AccelConfig, EraTask, Layer0Net, Placement, PortId, RootDemand, Schedule, Tag10, FLAG_DUP_SOLO,
};
use crate::rope::{
    check_ls_safe_eta_wire, BShiftDesc, EtaKind, LSRope, LSRopeConfig, LSRopeEval, LSSafeRopeOps,
    PolClass,
};
use crate::term::{TermArena, TermId, TermNode};

/// Layer-1 Pure-$F^+$ cell — EXACTLY **96 bytes** (1.5 L1 cache lines, -8B vs v2 via 8B tagged `BitSlp`!).
#[repr(C)]
pub struct LS10Cell {
    pub mates: [PortId; 3], // 24B
    pub wires: [LSRope; 3], // 48B (3 * 16B!)
    pub iv: LSDyadicPoint,  // 16B (slot: u64 + 8B tagged BitSlp!)
    pub orig_id: u32,       //  4B (orig_id for Dup, TermId.0 for ClosedBox)
    pub tag: Tag10,         //  1B
    pub alive: u8,          //  1B
    pub is_closed: u8,      //  1B (for closed_lam_opt)
    pub flags: u8,          //  1B (bit 0 = FLAG_DUP_SOLO)
}

#[derive(Clone, Debug)]
pub struct EngineConfig {
    pub rope: LSRopeConfig,
    pub accel: AccelConfig,
    pub enable_cert_cache: bool,
    pub closed_lam_opt: bool,
    pub enable_orig_fast_start: bool,
    pub enable_orig_bypass: bool,
    pub enable_safe_eta: bool,
    pub mirrored_eta: bool,
    pub schedule: Schedule,
}

impl Default for EngineConfig {
    fn default() -> Self {
        Self {
            rope: LSRopeConfig::default(),
            accel: AccelConfig::default(),
            enable_cert_cache: false,
            closed_lam_opt: true,
            enable_orig_fast_start: true,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            schedule: Schedule::DemandWalk,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct RunStats {
    pub u_commits: u64,
    pub beta_commits: u64,
    pub dup_ann: u64,
    pub dup_comm: u64,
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
    pub push_commits: u64,
    pub eval_commits: u64,
    pub eta_commits: u64,
    pub eta_basic: u64,
    pub eta_mirrored_pol: u64,
    pub eta_mirrored_mix: u64,
    pub orig_bypass_hits: u64,
    pub closed_lam_absorbs: u64,
    pub zero_absorbs: u64,
    pub layer0_completed: bool,
    pub layer0_fallback: bool,
    pub layer0_speculative_u: u64,
    pub strict_ram_ops: u64,
    pub avl_rotations: u64,
    pub single_owner_rotations: u64,
    pub shared_split_blocks: u64,
    pub bg_mix_absorbs: u64,
    pub thompson_shifts: u64,
    pub mirror_cancels: u64,
    pub rev_weak_hits: u64,
    pub tarjan_rotations: u64,
    pub tarjan_compress_events: u64,
    pub interval_hits: u64,
    pub interval_inserts: u64,
    pub interval_coalesces: u64,
    pub cpol_merges: u64,
    pub intern_hits: u64,
    pub lcp_cancels: u64,
    pub conj_pow_folds: u64,
    pub suffix_strips: u64,
    pub suffix_strip_ops: u64,
    pub pow_nodes_created: u64,
    pub pow_merges: u64,
    pub max_pow_exp: u64,
    pub pow_jumps: u64,
    pub pow_jumps_contract: u64,
    pub pow_jumps_expand: u64,
    pub pow_binary_splits: u64,
    pub repeat_nodes: u64,
    pub cert_hits: u64,
    pub cert_verifies: u64,
    pub cert_uf_hits: u64,
    pub transport_calls: u64,
    pub transport_ops: u64,
    pub transport_hits: u64,
    pub transport_conj_hits: u64,
    pub transport_fallbacks: u64,
    pub deque_head_hits: u64,
    pub deque_refills: u64,
    pub deque_cache_hits: u64,
    pub max_bit_height: u16,
    pub rope_build_ops: u64,
    pub eval_ops: u64,
    pub bits_ops: u64,
    pub resolved_records: u64,
    pub words_read: u64,
    pub live_cells_end: usize,
    pub total_alloc_ropes: u64,
    pub total_alloc_bits: u64,
    pub a3p_evals: u64,
    pub a3p_calls: u64,
    pub a3p_hits: u64,
    pub a3p_skips: u64,
    pub cache_evictions: u64,
    pub max_slot: u64,
    pub max_bit_len: u64,
    pub max_bit_len_exact: BitLen,
    pub eq_det_calls: u64,
    pub lcp_calls: u64,
    pub has_sub_unit_dup: bool,
    pub halted: bool,
    pub timed_out: bool,
    pub wall_ns: u64,
}

impl RunStats {
    #[inline]
    pub fn t_bk_per_u(&self) -> f64 {
        (self.strict_ram_ops as f64) / (self.u_commits.max(1) as f64)
    }

    #[inline]
    pub fn t_bk_per_u_log2(&self) -> f64 {
        let u = self.u_commits.max(2) as f64;
        (self.strict_ram_ops as f64) / (u * u.log2())
    }

    #[inline]
    pub fn t_bk_per_u_log2_sq(&self) -> f64 {
        let u = self.u_commits.max(2) as f64;
        let l = u.log2();
        (self.strict_ram_ops as f64) / (u * l * l)
    }

    #[inline]
    pub fn r_dq_per_u(&self) -> f64 {
        (self.resolved_records as f64) / (self.u_commits.max(1) as f64)
    }

    #[inline]
    pub fn words_read_per_u(&self) -> f64 {
        (self.words_read as f64) / (self.u_commits.max(1) as f64)
    }
}

pub struct LS10Net<'a> {
    pub cfg: EngineConfig,
    pub bits: LocalBitOps,
    pub rope_ops: LSSafeRopeOps,
    pub evaluator: LSRopeEval,

    pub cells: Vec<LS10Cell>,
    cell_gen: Vec<u32>,
    next_gen: u32,
    free_list: Vec<u32>,
    pub pin_mate: PortId,
    pub pin_wire: LSRope,
    next_orig: u32,
    dirty_origs: Vec<u64>,
    reuse_slots: bool,
    pub has_sub_unit_dup: bool,

    src_arena: Option<&'a TermArena>,
    boxable: Vec<u8>,
    placement: Placement,

    fifo: VecDeque<(u32, u32)>,
    lifo: Vec<(u32, u32)>,
    min_heap: BinaryHeap<Reverse<(u32, u32)>>,
    prio_buckets: [VecDeque<(u32, u32)>; 4],
    era_queue: VecDeque<EraTask>,
    in_drain: bool,
    eta_dirty: Vec<u32>,
    rb_pinned: Vec<u16>,

    // Reusable scratch vectors (0 allocs per step)
    scratch_ops_l: Vec<BShiftDesc>,
    scratch_ops_r: Vec<BShiftDesc>,
    bfs_vis: Vec<u32>,
    bfs_mark: Vec<u32>,
    bfs_o2n: Vec<u32>,
    bfs_epoch: u32,

    pub trace_sink: Option<BufWriter<File>>,
    pub stats: RunStats,
}

impl<'a> LS10Net<'a> {
    pub fn new(cfg: EngineConfig) -> Self {
        let reuse_slots = cfg.schedule != Schedule::MinId;
        let enable_cert = cfg.enable_cert_cache;
        let evaluator = LSRopeEval::from_config(&cfg.rope);
        let rope_ops = LSSafeRopeOps::new(cfg.rope.clone());
        Self {
            cfg,
            bits: LocalBitOps::with_cert_cache(enable_cert),
            rope_ops,
            evaluator,
            cells: Vec::with_capacity(256),
            cell_gen: Vec::with_capacity(256),
            next_gen: 1,
            free_list: Vec::new(),
            pin_mate: PortId::NONE,
            pin_wire: LSRope::Id,
            next_orig: 0,
            dirty_origs: Vec::new(),
            reuse_slots,
            has_sub_unit_dup: false,
            src_arena: None,
            boxable: Vec::new(),
            placement: Placement::AllLapp,
            fifo: VecDeque::new(),
            lifo: Vec::new(),
            min_heap: BinaryHeap::new(),
            prio_buckets: [
                VecDeque::new(),
                VecDeque::new(),
                VecDeque::new(),
                VecDeque::new(),
            ],
            era_queue: VecDeque::new(),
            in_drain: false,
            eta_dirty: Vec::new(),
            rb_pinned: Vec::new(),
            scratch_ops_l: Vec::with_capacity(16),
            scratch_ops_r: Vec::with_capacity(16),
            bfs_vis: Vec::with_capacity(64),
            bfs_mark: Vec::new(),
            bfs_o2n: Vec::new(),
            bfs_epoch: 0,
            trace_sink: None,
            stats: RunStats::default(),
        }
    }

    #[inline]
    pub fn alloc(
        &mut self,
        tag: Tag10,
        iv: LSDyadicPoint,
        is_closed: bool,
        orig_id: Option<u32>,
        solo: bool,
    ) -> u32 {
        if !iv.is_none() {
            if iv.slot > self.stats.max_slot {
                self.stats.max_slot = iv.slot;
            }
            if iv.is_sub_unit() {
                if !self.has_sub_unit_dup {
                    self.has_sub_unit_dup = true;
                    // v3.8: once sub-unit dyadic points appear, disable polarized Brown-Geoghegan
                    // rewriting / ungated_zero_absorb so free-group boundary-LCP mirror cancellation
                    // stays 100% intact across differently-parenthesized conjugates (DoubleConj_m / Min_B68F0_Lin)!
                    if self.rope_ops.cfg.enable_boundary_lcp {
                        self.rope_ops.cfg.enable_fast = false;
                        self.rope_ops.cfg.ungated_zero_absorb = false;
                    }
                }
            }
        }
        let oid = if tag.is_dup() {
            match orig_id {
                Some(o) => o,
                None => {
                    let o = self.next_orig;
                    self.next_orig += 1;
                    o
                }
            }
        } else if tag == Tag10::ClosedBox {
            orig_id.unwrap_or(u32::MAX)
        } else {
            u32::MAX
        };
        let flags = if tag == Tag10::DupNeg && solo {
            FLAG_DUP_SOLO
        } else {
            0
        };
        let cell = LS10Cell {
            mates: [PortId::NONE; 3],
            wires: [LSRope::Id, LSRope::Id, LSRope::Id],
            iv,
            orig_id: oid,
            tag,
            alive: 1,
            is_closed: u8::from(is_closed),
            flags,
        };
        let g = self.next_gen;
        self.next_gen = self.next_gen.wrapping_add(1).max(1);
        if self.reuse_slots {
            if let Some(id) = self.free_list.pop() {
                self.cells[id as usize] = cell;
                self.cell_gen[id as usize] = g;
                return id;
            }
        }
        let id = self.cells.len() as u32;
        self.cells.push(cell);
        self.cell_gen.push(g);
        id
    }

    #[inline]
    fn set_mate(&mut self, p: PortId, target: PortId, wire: LSRope) {
        if p.is_pin == 1 {
            self.pin_mate = target;
            self.pin_wire = wire;
        } else {
            let c = &mut self.cells[p.node as usize];
            c.mates[p.slot as usize] = target;
            c.wires[p.slot as usize] = wire;
        }
    }

    #[inline]
    fn take_wire(&mut self, p: PortId) -> LSRope {
        if p.is_pin == 1 {
            std::mem::replace(&mut self.pin_wire, LSRope::Id)
        } else if p.is_port() {
            std::mem::replace(&mut self.cells[p.node as usize].wires[p.slot as usize], LSRope::Id)
        } else {
            LSRope::Id
        }
    }

    #[inline]
    fn set_mate_port_only(&mut self, p: PortId, target: PortId) {
        if p.is_pin == 1 {
            self.pin_mate = target;
        } else {
            self.cells[p.node as usize].mates[p.slot as usize] = target;
        }
    }

    #[inline]
    fn get_mate(&self, p: PortId) -> (PortId, LSRope) {
        if p.is_pin == 1 {
            (self.pin_mate, self.pin_wire.clone())
        } else {
            let c = &self.cells[p.node as usize];
            (c.mates[p.slot as usize], c.wires[p.slot as usize].clone())
        }
    }

    #[inline]
    fn get_mate_port_only(&self, p: PortId) -> PortId {
        if p.is_pin == 1 {
            self.pin_mate
        } else {
            self.cells[p.node as usize].mates[p.slot as usize]
        }
    }

    #[inline]
    fn pin_rb(&mut self, nid: u32) {
        let i = nid as usize;
        if self.rb_pinned.len() <= i {
            self.rb_pinned.resize(i + 1, 0);
        }
        self.rb_pinned[i] = self.rb_pinned[i].saturating_add(1);
    }

    #[inline]
    fn unpin_rb(&mut self, nid: u32) {
        let i = nid as usize;
        if i < self.rb_pinned.len() && self.rb_pinned[i] > 0 {
            self.rb_pinned[i] -= 1;
        }
    }

    #[inline]
    fn is_rb_pinned(&self, nid: u32) -> bool {
        let i = nid as usize;
        i < self.rb_pinned.len() && self.rb_pinned[i] > 0
    }

    #[inline]
    fn mark_orig_dirty(&mut self, oid: u32) {
        if oid == u32::MAX {
            return;
        }
        let w = (oid >> 6) as usize;
        if self.dirty_origs.len() <= w {
            self.dirty_origs.resize(w + 1, 0);
        }
        self.dirty_origs[w] |= 1u64 << (oid & 63);
    }

    #[inline]
    fn is_orig_dirty(&self, oid: u32) -> bool {
        if oid == u32::MAX {
            return true;
        }
        let w = (oid >> 6) as usize;
        w < self.dirty_origs.len() && (self.dirty_origs[w] & (1u64 << (oid & 63))) != 0
    }

    #[inline]
    fn pair_bucket(&self, pos_id: u32, neg_id: u32) -> usize {
        let ta = self.cells[pos_id as usize].tag;
        let tb = self.cells[neg_id as usize].tag;
        match (ta, tb) {
            (Tag10::EraPos, _) | (_, Tag10::EraNeg) => 0,
            (Tag10::NfrcPos, Tag10::NfrcNeg) | (Tag10::Lam, Tag10::Frc) => 0,
            (Tag10::DupPos, Tag10::DupNeg) => {
                let oa = self.cells[pos_id as usize].orig_id;
                let ob = self.cells[neg_id as usize].orig_id;
                if self.cfg.enable_orig_bypass && oa == ob && !self.is_orig_dirty(oa) {
                    0
                } else {
                    3
                }
            }
            (Tag10::Lam, Tag10::App)
            | (Tag10::ClosedBox, Tag10::App)
            | (Tag10::Lapp, Tag10::App)
            | (Tag10::Lapp, Tag10::Frc)
            | (Tag10::Lapp, Tag10::NfrcNeg) => 1,
            (Tag10::Lam, Tag10::NfrcNeg)
            | (Tag10::ClosedBox, Tag10::NfrcNeg)
            | (Tag10::ClosedBox, Tag10::Frc)
            | (Tag10::NfrcPos, Tag10::App)
            | (Tag10::NfrcPos, Tag10::Frc) => 2,
            _ => 3,
        }
    }

    #[inline]
    pub fn link(&mut self, a: PortId, b: PortId, w: LSRope) {
        if a == b {
            return;
        }
        let rw = self.rope_ops.rev(&w);
        self.set_mate(a, b, w);
        self.set_mate(b, a, rw);
        if a.is_pin == 0 && b.is_pin == 0 {
            let ta = self.cells[a.node as usize].tag;
            let tb = self.cells[b.node as usize].tag;
            let fa = self.cells[a.node as usize].flags;
            let fb = self.cells[b.node as usize].flags;
            if a.slot == 0 && b.slot == 0 {
                let pa = ta.is_pos();
                let pb = tb.is_pos();
                debug_assert_ne!(pa, pb, "Layer1 same-polarity principal link");
                let pair = if pa { (a.node, b.node) } else { (b.node, a.node) };
                match self.cfg.schedule {
                    Schedule::Fifo => self.fifo.push_back(pair),
                    Schedule::Lifo => self.lifo.push(pair),
                    Schedule::MinId => self.min_heap.push(Reverse(pair)),
                    Schedule::DemandPrio => {
                        let bkt = self.pair_bucket(pair.0, pair.1);
                        self.prio_buckets[bkt].push_back(pair);
                    }
                    Schedule::DemandWalk => {}
                }
                if self.cfg.accel.enable_eager_era
                    && (matches!(ta, Tag10::EraPos | Tag10::EraNeg)
                        || matches!(tb, Tag10::EraPos | Tag10::EraNeg))
                {
                    self.era_queue.push_back(EraTask::Pair(pair.0, pair.1));
                }
            } else if self.cfg.accel.enable_eager_era {
                if self.cfg.accel.enable_solo {
                    if ta == Tag10::EraNeg
                        && a.slot == 0
                        && tb == Tag10::DupNeg
                        && (b.slot == 1 || b.slot == 2)
                        && (fb & FLAG_DUP_SOLO) != 0
                    {
                        self.era_queue
                            .push_back(EraTask::Solo(b.node, b.slot, a.node));
                    } else if tb == Tag10::EraNeg
                        && b.slot == 0
                        && ta == Tag10::DupNeg
                        && (a.slot == 1 || a.slot == 2)
                        && (fa & FLAG_DUP_SOLO) != 0
                    {
                        self.era_queue
                            .push_back(EraTask::Solo(a.node, a.slot, b.node));
                    }
                }
                if self.cfg.accel.enable_dead_app {
                    if ta == Tag10::EraNeg && a.slot == 0 && tb == Tag10::App && b.slot == 2 {
                        self.era_queue.push_back(EraTask::DeadApp(b.node, a.node));
                    } else if tb == Tag10::EraNeg && b.slot == 0 && ta == Tag10::App && a.slot == 2
                    {
                        self.era_queue.push_back(EraTask::DeadApp(a.node, b.node));
                    }
                }
            }
        }
        if self.cfg.enable_safe_eta {
            if a.is_port()
                && (a.slot == 1 || a.slot == 2)
                && matches!(self.cells[a.node as usize].tag, Tag10::Lam | Tag10::App)
            {
                self.eta_dirty.push(a.node);
            }
            if b.is_port()
                && (b.slot == 1 || b.slot == 2)
                && matches!(self.cells[b.node as usize].tag, Tag10::Lam | Tag10::App)
            {
                self.eta_dirty.push(b.node);
            }
        }
    }

    fn bind_tree(&mut self, src: PortId, uses: &[(PortId, u32)], binder_inner_depth: u32) {
        match uses.len() {
            0 => {
                let e = self.alloc(Tag10::EraNeg, LSDyadicPoint::NONE, false, None, false);
                self.link(src, PortId::port(e, 0), LSRope::Id);
            }
            1 => {
                let (u_port, u_depth) = uses[0];
                let cnt = (u_depth - binder_inner_depth) as u64;
                let w = if cnt == 0 {
                    LSRope::Id
                } else {
                    self.rope_ops.mk_bshift(0, cnt, false, false)
                };
                self.link(src, u_port, w);
            }
            n => {
                let mid = n / 2;
                let fk = self.alloc(
                    Tag10::DupNeg,
                    LSDyadicPoint::integer(0),
                    false,
                    None,
                    true,
                );
                self.link(src, PortId::port(fk, 0), LSRope::Id);
                self.bind_tree(PortId::port(fk, 1), &uses[..mid], binder_inner_depth);
                self.bind_tree(PortId::port(fk, 2), &uses[mid..], binder_inner_depth);
            }
        }
    }

    /// Emit a closed or open subterm iteratively; `root_wire` is oriented `subterm_root -> root_sink`.
    /// Pure-$F^+$ `ClosedBox` is strictly level-invariant: ZERO `BShift` needed on compile or unbox!
    fn emit_subterm(
        &mut self,
        arena: &TermArena,
        root: TermId,
        root_sink: PortId,
        root_wire: LSRope,
        box_root: bool,
    ) {
        enum Frame {
            Enter(TermId, PortId, LSRope, usize, bool),
            ExitLam(u32, usize),
        }

        let mut env: Vec<Vec<(PortId, u32)>> = Vec::new();
        let mut min_ref: Vec<usize> = Vec::new();
        let mut stack = vec![Frame::Enter(root, root_sink, root_wire, 0, box_root)];

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(tid, sink, w_sink, path_len, allow_box) => match arena.get(tid) {
                    TermNode::Var(idx) => {
                        let depth = env.len();
                        let slot = depth - 1 - (idx as usize);
                        env[slot].push((sink, depth as u32));
                        if let Some(mr) = min_ref.last_mut() {
                            if slot < *mr {
                                *mr = slot;
                            }
                        }
                    }
                    TermNode::Lam(body) => {
                        if self.cfg.accel.enable_closed_box
                            && allow_box
                            && (tid.0 as usize) < self.boxable.len()
                            && self.boxable[tid.0 as usize] != 0
                        {
                            let bid = self.alloc(
                                Tag10::ClosedBox,
                                LSDyadicPoint::NONE,
                                true,
                                Some(tid.0),
                                false,
                            );
                            self.link(PortId::port(bid, 0), sink, w_sink);
                        } else {
                            let d = env.len();
                            let nid =
                                self.alloc(Tag10::Lam, LSDyadicPoint::NONE, false, None, false);
                            self.link(PortId::port(nid, 0), sink, w_sink);
                            env.push(Vec::new());
                            min_ref.push(usize::MAX);
                            stack.push(Frame::ExitLam(nid, d));
                            stack.push(Frame::Enter(
                                body,
                                PortId::port(nid, 2),
                                LSRope::Id,
                                path_len + 1,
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
                        let nid = self.alloc(
                            if active { Tag10::App } else { Tag10::Lapp },
                            LSDyadicPoint::NONE,
                            false,
                            None,
                            false,
                        );
                        self.link(
                            PortId::port(nid, if active { 2 } else { 0 }),
                            sink,
                            w_sink,
                        );
                        stack.push(Frame::Enter(
                            arg,
                            PortId::port(nid, 1),
                            LSRope::Id,
                            path_len + 1,
                            true,
                        ));
                        stack.push(Frame::Enter(
                            func,
                            PortId::port(nid, if active { 0 } else { 2 }),
                            LSRope::Id,
                            path_len + 1,
                            true,
                        ));
                    }
                },
                Frame::ExitLam(nid, d) => {
                    let uses = env.pop().unwrap();
                    let child_min = min_ref.pop().unwrap();
                    let is_cl = child_min >= d;
                    self.cells[nid as usize].is_closed = u8::from(is_cl);
                    if !is_cl {
                        if let Some(parent_mr) = min_ref.last_mut() {
                            if child_min < *parent_mr {
                                *parent_mr = child_min;
                            }
                        }
                    }
                    self.bind_tree(PortId::port(nid, 1), &uses, (d + 1) as u32);
                }
            }
        }
    }

    /// Strictly O(N) iterative compiler with exact O(1)-amortized `is_closed` computation,
    /// optional level-invariant Pure-$F^+$ `ClosedBox`es, and balanced `solo` level-0 `DupNeg` trees.
    pub fn compile_term(
        &mut self,
        arena: &'a TermArena,
        root: TermId,
        placement: Placement,
        root_demand: RootDemand,
    ) -> usize {
        self.src_arena = Some(arena);
        self.placement = placement;
        if self.cfg.accel.enable_closed_box {
            self.boxable = arena.compute_boxable_lams(root, self.cfg.accel.closed_nf_only);
        } else {
            self.boxable.clear();
        }
        let root_sink = match root_demand {
            RootDemand::Nfrc => {
                let rd = self.alloc(Tag10::NfrcNeg, LSDyadicPoint::NONE, false, None, false);
                self.link(PortId::PIN, PortId::port(rd, 1), LSRope::Id);
                PortId::port(rd, 0)
            }
            RootDemand::Frc => {
                let rd = self.alloc(Tag10::Frc, LSDyadicPoint::NONE, false, None, false);
                self.link(PortId::PIN, PortId::port(rd, 1), LSRope::Id);
                PortId::port(rd, 0)
            }
            RootDemand::None => PortId::PIN,
        };
        self.emit_subterm(arena, root, root_sink, LSRope::Id, false);
        self.cells.len()
    }

    fn unbox(&mut self, bid: u32) {
        let tid = TermId(self.cells[bid as usize].orig_id);
        let other = self.cells[bid as usize].mates[0];
        let w = std::mem::replace(&mut self.cells[bid as usize].wires[0], LSRope::Id);
        let _ = self.take_wire(other);
        self.cells[bid as usize].alive = 0;
        self.cells[bid as usize].mates[0] = PortId::NONE;
        if self.reuse_slots {
            self.free_list.push(bid);
        }
        self.stats.box_unboxes += 1;
        let arena = self.src_arena.expect("LS10 ClosedBox without src_arena");
        self.emit_subterm(arena, tid, other, w, false);
    }

    fn find_closed_component(&mut self, lam_id: u32, dup_id: u32) -> bool {
        let max_k = self.cfg.accel.max_dyn_clone;
        if self.bfs_mark.len() < self.cells.len() {
            self.bfs_mark.resize(self.cells.len(), 0);
        }
        self.bfs_epoch = self.bfs_epoch.wrapping_add(1);
        if self.bfs_epoch == 0 {
            self.bfs_mark.fill(0);
            self.bfs_epoch = 1;
        }
        let ep = self.bfs_epoch;
        self.bfs_vis.clear();
        self.bfs_vis.push(lam_id);
        self.bfs_mark[lam_id as usize] = ep;

        let mut idx = 0usize;
        while idx < self.bfs_vis.len() {
            let u = self.bfs_vis[idx];
            idx += 1;
            let tag_u = self.cells[u as usize].tag;
            let flags_u = self.cells[u as usize].flags;
            // Exact bookkeeping-closedness guard: reject any DupPos or non-solo DupNeg
            // because its matching partner may lie outside `comp` (across `lam_id.0`)!
            if tag_u == Tag10::DupPos
                || (tag_u == Tag10::DupNeg && (flags_u & FLAG_DUP_SOLO) == 0)
            {
                return false;
            }
            let arity = tag_u.arity();
            let start_s = if u == lam_id { 1 } else { 0 };
            for s in start_s..=arity {
                let nb = self.cells[u as usize].mates[s];
                if !nb.is_port() {
                    return false;
                }
                let v = nb.node;
                if v == dup_id || (v == lam_id && nb.slot == 0) {
                    return false;
                }
                if self.bfs_mark[v as usize] != ep {
                    if self.bfs_vis.len() >= max_k {
                        return false;
                    }
                    self.bfs_mark[v as usize] = ep;
                    self.bfs_vis.push(v);
                }
            }
        }
        true
    }

    fn drain_era(
        &mut self,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
    ) -> Result<bool, String> {
        if !self.cfg.accel.enable_eager_era || self.in_drain || self.era_queue.is_empty() {
            return Ok(true);
        }
        self.in_drain = true;
        let mut ok = true;
        while let Some(task) = self.era_queue.pop_front() {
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
                EraTask::Pair(p, n) => {
                    let cp = &self.cells[p as usize];
                    let cn = &self.cells[n as usize];
                    if cp.alive != 0
                        && cn.alive != 0
                        && cp.mates[0] == PortId::port(n, 0)
                        && cn.mates[0] == PortId::port(p, 0)
                        && cp.tag.is_pos()
                        && !cn.tag.is_pos()
                    {
                        if let Err(e) = self.step_pair(p, n, deadline) {
                            self.in_drain = false;
                            if self.evaluator.timed_out || e == "TIMEOUT" {
                                self.stats.timed_out = true;
                                return Ok(false);
                            }
                            return Err(e);
                        }
                        *steps += 1;
                    }
                }
                EraTask::DeadApp(a_id, e_id) => {
                    if self.cells[a_id as usize].alive == 0
                        || self.cells[e_id as usize].alive == 0
                        || self.cells[a_id as usize].tag != Tag10::App
                        || self.cells[e_id as usize].tag != Tag10::EraNeg
                        || self.cells[a_id as usize].mates[2] != PortId::port(e_id, 0)
                    {
                        continue;
                    }
                    let ep0 = self.cells[a_id as usize].mates[0];
                    let ep1 = self.cells[a_id as usize].mates[1];
                    let _ = self.take_wire(ep0);
                    let _ = self.take_wire(ep1);
                    for s in 0..3 {
                        self.cells[a_id as usize].wires[s] = LSRope::Id;
                        self.cells[a_id as usize].mates[s] = PortId::NONE;
                    }
                    self.cells[a_id as usize].alive = 0;
                    self.cells[e_id as usize].wires[0] = LSRope::Id;
                    self.cells[e_id as usize].mates[0] = PortId::NONE;
                    self.cells[e_id as usize].alive = 0;
                    if self.reuse_slots {
                        self.free_list.push(a_id);
                        self.free_list.push(e_id);
                    }
                    let e0 = self.alloc(Tag10::EraNeg, LSDyadicPoint::NONE, false, None, false);
                    let e1 = self.alloc(Tag10::EraNeg, LSDyadicPoint::NONE, false, None, false);
                    self.link(ep0, PortId::port(e0, 0), LSRope::Id);
                    self.link(ep1, PortId::port(e1, 0), LSRope::Id);
                    self.stats.u_commits += 1;
                    self.stats.push_commits += 1;
                    self.stats.dead_app_eras += 1;
                    self.stats.era_commits += 1;
                    self.stats.strict_ram_ops += 2;
                    *steps += 1;
                }
                EraTask::Solo(d_id, ds, e_id) => {
                    if self.cells[d_id as usize].alive == 0
                        || self.cells[e_id as usize].alive == 0
                        || self.cells[d_id as usize].tag != Tag10::DupNeg
                        || self.cells[e_id as usize].tag != Tag10::EraNeg
                        || (self.cells[d_id as usize].flags & FLAG_DUP_SOLO) == 0
                        || self.cells[d_id as usize].mates[ds as usize] != PortId::port(e_id, 0)
                    {
                        continue;
                    }
                    let ks = if ds == 1 { 2 } else { 1 };
                    let ep0 = self.cells[d_id as usize].mates[0];
                    let epk = self.cells[d_id as usize].mates[ks];
                    if (ep0.is_port() && ep0.node == d_id) || (epk.is_port() && epk.node == d_id) {
                        continue;
                    }
                    let s0 = self.rope_ops.shift_ops;
                    let r0 = self.rope_ops.ops;
                    let b0 = self.bits.ops;
                    let e0 = self.evaluator.ops;

                    // Take wire `ep0 -> d_id.0` directly from `ep0`, drop `d_id.0 -> ep0`!
                    // Keep `wk` (`d_id.ks -> epk`), drop stale wire on `epk`!
                    let w_ep0 = self.take_wire(ep0);
                    let wk = std::mem::replace(&mut self.cells[d_id as usize].wires[ks], LSRope::Id);
                    let _ = self.take_wire(epk);
                    for s in 0..3 {
                        self.cells[d_id as usize].wires[s] = LSRope::Id;
                        self.cells[d_id as usize].mates[s] = PortId::NONE;
                    }
                    self.cells[d_id as usize].iv = LSDyadicPoint::NONE;
                    self.cells[d_id as usize].alive = 0;
                    self.cells[e_id as usize].wires[0] = LSRope::Id;
                    self.cells[e_id as usize].mates[0] = PortId::NONE;
                    self.cells[e_id as usize].alive = 0;
                    if self.reuse_slots {
                        self.free_list.push(d_id);
                        self.free_list.push(e_id);
                    }
                    let w_new = self.rope_ops.cat(w_ep0, wk);
                    self.link(ep0, epk, w_new);
                    self.stats.u_commits += 1;
                    self.stats.push_commits += 1;
                    self.stats.solo_shortcuts += 1;
                    self.charge_ops(s0, r0, b0, e0, 1);
                    *steps += 1;
                }
            }
        }
        self.in_drain = false;
        Ok(ok)
    }

    #[inline]
    fn charge_ops(&mut self, s0: u64, r0: u64, b0: u64, e0: u64, base: u64) {
        let ds = self.rope_ops.shift_ops - s0;
        let dr = self.rope_ops.ops - r0;
        let db = self.bits.ops - b0;
        let de = self.evaluator.ops - e0;
        self.stats.strict_ram_ops += base + ds + dr + db + de;
    }

    #[inline]
    fn eval_pt(
        &mut self,
        rope: &LSRope,
        pt: &LSDyadicPoint,
        deadline: Option<Instant>,
    ) -> Result<LSDyadicPoint, String> {
        let calls0 = self.evaluator.total_calls;
        let ops0 = self.evaluator.ops + self.bits.ops;
        let words0 = self.evaluator.words_read + self.bits.words_read;
        let rec0 = self.evaluator.resolved_records;
        let res = self
            .evaluator
            .eval_point_dl(&mut self.bits, rope, pt, deadline)?;
        if res.slot > self.stats.max_slot {
            self.stats.max_slot = res.slot;
        }
        if let Some(ref mut sink) = self.trace_sink {
            let _ = writeln!(
                sink,
                "{{\"step\":{},\"event\":\"eval\",\"s_in\":{},\"bl_in\":{},\"s_out\":{},\"bl_out\":{},\"calls\":{},\"ram_ops\":{},\"words_read\":{},\"resolved\":{}}}",
                self.stats.u_commits,
                pt.slot,
                pt.bits.len(),
                res.slot,
                res.bits.len(),
                self.evaluator.total_calls - calls0,
                (self.evaluator.ops + self.bits.ops) - ops0,
                (self.evaluator.words_read + self.bits.words_read) - words0,
                self.evaluator.resolved_records - rec0,
            );
        }
        Ok(res)
    }

    // -------------------------------------------------------------------------
    // Layer 2: Pure-$F^+$ Mirrored Local Safe-Eta (`has_sub_unit_dup` & `rb_pinned` guarded)
    // -------------------------------------------------------------------------

    fn try_eta_at(&mut self, nid: u32) -> bool {
        if self.has_sub_unit_dup {
            return false;
        }
        if (nid as usize) >= self.cells.len() || self.cells[nid as usize].alive == 0 {
            return false;
        }
        let lam_id = match self.cells[nid as usize].tag {
            Tag10::Lam => nid,
            Tag10::App => {
                let nb = self.cells[nid as usize].mates[2];
                if !nb.is_port()
                    || nb.slot != 2
                    || self.cells[nb.node as usize].alive == 0
                    || self.cells[nb.node as usize].tag != Tag10::Lam
                {
                    return false;
                }
                nb.node
            }
            _ => return false,
        };

        if self.is_rb_pinned(lam_id) {
            return false;
        }
        let nb_body = self.cells[lam_id as usize].mates[2];
        let nb_arg = self.cells[lam_id as usize].mates[1];
        if !nb_body.is_port()
            || !nb_arg.is_port()
            || nb_body.node != nb_arg.node
            || nb_body.slot != 2
            || nb_arg.slot != 1
        {
            return false;
        }
        let app_id = nb_body.node;
        if self.is_rb_pinned(app_id)
            || self.cells[app_id as usize].alive == 0
            || self.cells[app_id as usize].tag != Tag10::App
        {
            return false;
        }
        let ep_c = self.cells[lam_id as usize].mates[0];
        let ep_f = self.cells[app_id as usize].mates[0];
        if ep_c == PortId::port(app_id, 0) || ep_f == PortId::port(lam_id, 0) {
            return false;
        }

        let w_body = self.cells[lam_id as usize].wires[2].clone();
        let w_arg = self.cells[lam_id as usize].wires[1].clone();

        let s0 = self.rope_ops.shift_ops;
        let r0 = self.rope_ops.ops;
        let b0 = self.bits.ops;
        let e0 = self.evaluator.ops;

        let checked = check_ls_safe_eta_wire(
            &mut self.rope_ops,
            &mut self.evaluator,
            &mut self.bits,
            &w_body,
            &w_arg,
            self.cfg.mirrored_eta,
        );
        let (w_merged, eta_kind) = match checked {
            Some(v) => v,
            None => {
                self.charge_ops(s0, r0, b0, e0, 0);
                return false;
            }
        };

        let w_from_c = self.take_wire(ep_c);
        let w_f = std::mem::replace(&mut self.cells[app_id as usize].wires[0], LSRope::Id);
        let _ = self.take_wire(ep_f);
        for slot in 0..3 {
            self.cells[lam_id as usize].wires[slot] = LSRope::Id;
            self.cells[app_id as usize].wires[slot] = LSRope::Id;
            self.cells[lam_id as usize].mates[slot] = PortId::NONE;
            self.cells[app_id as usize].mates[slot] = PortId::NONE;
        }
        self.cells[lam_id as usize].alive = 0;
        self.cells[app_id as usize].alive = 0;
        if self.reuse_slots {
            self.free_list.push(lam_id);
            self.free_list.push(app_id);
        }

        let w1 = self.rope_ops.cat(w_from_c, w_merged);
        let w_new = self.rope_ops.cat(w1, w_f);
        self.link(ep_c, ep_f, w_new);

        if ep_c.is_port()
            && self.cells[ep_c.node as usize].alive != 0
            && matches!(self.cells[ep_c.node as usize].tag, Tag10::Lam | Tag10::App)
        {
            self.eta_dirty.push(ep_c.node);
        }
        if ep_f.is_port()
            && self.cells[ep_f.node as usize].alive != 0
            && matches!(self.cells[ep_f.node as usize].tag, Tag10::Lam | Tag10::App)
        {
            self.eta_dirty.push(ep_f.node);
        }

        self.stats.eta_commits += 1;
        match eta_kind {
            EtaKind::Basic => self.stats.eta_basic += 1,
            EtaKind::MirroredPol => self.stats.eta_mirrored_pol += 1,
            EtaKind::MirroredMix => self.stats.eta_mirrored_mix += 1,
        }
        self.charge_ops(s0, r0, b0, e0, 1);
        true
    }

    fn drain_eta(&mut self, budget: u64) -> u64 {
        let mut fired = 0u64;
        while fired < budget {
            let nid = match self.eta_dirty.pop() {
                Some(n) => n,
                None => break,
            };
            if self.try_eta_at(nid) {
                fired += 1;
            }
        }
        fired
    }

    /// Resolve internal socket paths by value so single-owner `Arc::strong_count == 1`
    /// is preserved on all unshared wires arriving at `rope_ops.cat`!
    /// Convention on `edge_a[s]`:
    /// - If `!edge_a[s].0.is_sock()` (external endpoint): `edge_a[s].1` is oriented `ext -> sock_s`.
    /// - If `edge_a[s].0.is_sock()` (internal aux wire): `edge_a[s].1` is oriented `sock_s -> other_sock`.
    #[inline]
    fn resolve_and_link(
        &mut self,
        nsocks: usize,
        edge_a: &mut [(PortId, LSRope); 4],
        pending: &mut [(PortId, PortId, LSRope)],
    ) {
        let mut edge_b: [(PortId, LSRope); 4] = [
            (PortId::NONE, LSRope::Id),
            (PortId::NONE, LSRope::Id),
            (PortId::NONE, LSRope::Id),
            (PortId::NONE, LSRope::Id),
        ];
        for (u, v, w_slot) in pending.iter_mut() {
            let w = std::mem::replace(w_slot, LSRope::Id);
            if u.is_sock() && v.is_sock() {
                let rw = self.rope_ops.rev(&w);
                edge_b[u.node as usize] = (*v, w);
                edge_b[v.node as usize] = (*u, rw);
            } else if u.is_sock() {
                edge_b[u.node as usize] = (*v, w);
            } else if v.is_sock() {
                let rw = self.rope_ops.rev_owned(w);
                edge_b[v.node as usize] = (*u, rw);
            } else {
                self.link(*u, *v, w);
            }
        }

        let mut visited_mask = 0u8;
        for s in 0..nsocks {
            if (visited_mask & (1u8 << s)) != 0 {
                continue;
            }
            if !edge_a[s].0.is_sock() {
                let start_ep = edge_a[s].0;
                let mut acc = std::mem::replace(&mut edge_a[s].1, LSRope::Id);
                let mut cur_s = s;
                let mut entered_via_a = true;
                loop {
                    visited_mask |= 1u8 << cur_s;
                    let (next_ep, step_w) = if entered_via_a {
                        let ep = edge_b[cur_s].0;
                        let w = std::mem::replace(&mut edge_b[cur_s].1, LSRope::Id);
                        (ep, w)
                    } else {
                        let ep = edge_a[cur_s].0;
                        let raw = std::mem::replace(&mut edge_a[cur_s].1, LSRope::Id);
                        let w = if !ep.is_sock() {
                            self.rope_ops.rev_owned(raw)
                        } else {
                            raw
                        };
                        (ep, w)
                    };
                    acc = self.rope_ops.cat(acc, step_w);
                    if !next_ep.is_sock() {
                        self.link(start_ep, next_ep, acc);
                        break;
                    }
                    cur_s = next_ep.node as usize;
                    entered_via_a = !entered_via_a;
                }
            } else if !edge_b[s].0.is_sock() {
                let start_ep = edge_b[s].0;
                let raw_b = std::mem::replace(&mut edge_b[s].1, LSRope::Id);
                let mut acc = self.rope_ops.rev_owned(raw_b);
                let mut cur_s = s;
                let mut entered_via_a = false;
                loop {
                    visited_mask |= 1u8 << cur_s;
                    let (next_ep, step_w) = if entered_via_a {
                        let ep = edge_b[cur_s].0;
                        let w = std::mem::replace(&mut edge_b[cur_s].1, LSRope::Id);
                        (ep, w)
                    } else {
                        let ep = edge_a[cur_s].0;
                        let raw = std::mem::replace(&mut edge_a[cur_s].1, LSRope::Id);
                        let w = if !ep.is_sock() {
                            self.rope_ops.rev_owned(raw)
                        } else {
                            raw
                        };
                        (ep, w)
                    };
                    acc = self.rope_ops.cat(acc, step_w);
                    if !next_ep.is_sock() {
                        self.link(start_ep, next_ep, acc);
                        break;
                    }
                    cur_s = next_ep.node as usize;
                    entered_via_a = !entered_via_a;
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Core 10-Tag + ClosedBox Pure-$F^+$ Interaction Step
    // -------------------------------------------------------------------------

    pub fn step_pair(
        &mut self,
        pos_id: u32,
        neg_id: u32,
        deadline: Option<Instant>,
    ) -> Result<(), String> {
        let ta = self.cells[pos_id as usize].tag;
        let tb = self.cells[neg_id as usize].tag;

        // Accelerator A1: Level-invariant Pure-$F^+$ ClosedBox interactions
        if ta == Tag10::ClosedBox {
            let s0 = self.rope_ops.shift_ops;
            let r0 = self.rope_ops.ops;
            let b0 = self.bits.ops;
            let e0 = self.evaluator.ops;
            if tb == Tag10::EraNeg {
                self.cells[pos_id as usize].wires[0] = LSRope::Id;
                self.cells[neg_id as usize].wires[0] = LSRope::Id;
                self.cells[pos_id as usize].alive = 0;
                self.cells[neg_id as usize].alive = 0;
                self.cells[pos_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].mates[0] = PortId::NONE;
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                self.stats.u_commits += 1;
                self.stats.push_commits += 1;
                self.stats.box_eras += 1;
                self.stats.era_commits += 1;
                self.charge_ops(s0, r0, b0, e0, 1);
                return Ok(());
            }
            if tb == Tag10::DupNeg {
                let tid = self.cells[pos_id as usize].orig_id;
                let w_ab_raw = std::mem::replace(&mut self.cells[pos_id as usize].wires[0], LSRope::Id);
                self.cells[neg_id as usize].wires[0] = LSRope::Id;
                let e1 = self.cells[neg_id as usize].mates[1];
                let e2 = self.cells[neg_id as usize].mates[2];
                let w1 = std::mem::replace(&mut self.cells[neg_id as usize].wires[1], LSRope::Id);
                let w2 = std::mem::replace(&mut self.cells[neg_id as usize].wires[2], LSRope::Id);
                let _ = self.take_wire(e1);
                let _ = self.take_wire(e2);
                self.cells[pos_id as usize].alive = 0;
                self.cells[pos_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates = [PortId::NONE; 3];
                self.cells[neg_id as usize].iv = LSDyadicPoint::NONE;
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                let w_ab = if self.cfg.closed_lam_opt {
                    let (stripped, abs) = self.rope_ops.absorb_closed_left(w_ab_raw);
                    if abs {
                        self.stats.closed_lam_absorbs += 1;
                    }
                    stripped
                } else {
                    w_ab_raw
                };
                let b0_id = self.alloc(Tag10::ClosedBox, LSDyadicPoint::NONE, true, Some(tid), false);
                let b1_id = self.alloc(Tag10::ClosedBox, LSDyadicPoint::NONE, true, Some(tid), false);
                let wo1 = self.rope_ops.cat(w_ab.clone(), w1);
                let wo2 = self.rope_ops.cat(w_ab, w2);
                self.link(PortId::port(b0_id, 0), e1, wo1);
                self.link(PortId::port(b1_id, 0), e2, wo2);
                self.stats.u_commits += 1;
                self.stats.push_commits += 1;
                self.stats.box_dups += 1;
                self.charge_ops(s0, r0, b0, e0, 2);
                return Ok(());
            }
            self.unbox(pos_id);
            let lm = self.cells[neg_id as usize].mates[0];
            return self.step_pair(lm.node, neg_id, deadline);
        }

        // Accelerator A2: Bounded dynamic closed-component clone (`Lam >< DupNeg`)
        if ta == Tag10::Lam && tb == Tag10::DupNeg && self.cfg.accel.max_dyn_clone > 0 {
            if self.find_closed_component(pos_id, neg_id) {
                let s0 = self.rope_ops.shift_ops;
                let r0 = self.rope_ops.ops;
                let b0 = self.bits.ops;
                let e0 = self.evaluator.ops;

                let w_ab_raw =
                    std::mem::replace(&mut self.cells[pos_id as usize].wires[0], LSRope::Id);
                self.cells[neg_id as usize].wires[0] = LSRope::Id;
                let e1 = self.cells[neg_id as usize].mates[1];
                let e2 = self.cells[neg_id as usize].mates[2];
                let w1 = std::mem::replace(&mut self.cells[neg_id as usize].wires[1], LSRope::Id);
                let w2 = std::mem::replace(&mut self.cells[neg_id as usize].wires[2], LSRope::Id);
                let _ = self.take_wire(e1);
                let _ = self.take_wire(e2);
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates = [PortId::NONE; 3];
                self.cells[neg_id as usize].iv = LSDyadicPoint::NONE;
                if self.reuse_slots {
                    self.free_list.push(neg_id);
                }

                let w_ab = if self.cfg.closed_lam_opt {
                    let (stripped, abs) = self.rope_ops.absorb_closed_left(w_ab_raw);
                    if abs {
                        self.stats.closed_lam_absorbs += 1;
                    }
                    stripped
                } else {
                    w_ab_raw
                };

                let comp = std::mem::take(&mut self.bfs_vis);
                if self.bfs_o2n.len() < self.cells.len() {
                    self.bfs_o2n.resize(self.cells.len(), u32::MAX);
                }
                let mut ormp: Vec<(u32, u32)> = Vec::new();
                for &u in &comp {
                    let tag_u = self.cells[u as usize].tag;
                    let orig_u = self.cells[u as usize].orig_id;
                    let iv_u = self.cells[u as usize].iv.clone();
                    let closed_u = self.cells[u as usize].is_closed != 0;
                    let solo_u = (self.cells[u as usize].flags & FLAG_DUP_SOLO) != 0;
                    let noid = if tag_u.is_dup() {
                        if let Some(&(_, mapped)) = ormp.iter().find(|&&(k, _)| k == orig_u) {
                            Some(mapped)
                        } else {
                            let fresh = self.next_orig;
                            self.next_orig += 1;
                            ormp.push((orig_u, fresh));
                            Some(fresh)
                        }
                    } else if tag_u == Tag10::ClosedBox {
                        Some(orig_u)
                    } else {
                        None
                    };
                    let nu = self.alloc(tag_u, iv_u, closed_u, noid, solo_u);
                    self.bfs_o2n[u as usize] = nu;
                }
                let clone_root = self.bfs_o2n[pos_id as usize];
                for &u in &comp {
                    let arity = self.cells[u as usize].tag.arity();
                    let start_s = if u == pos_id { 1 } else { 0 };
                    for s in start_s..=arity {
                        let nb = self.cells[u as usize].mates[s];
                        if (u, s as u8) < (nb.node, nb.slot) {
                            let w = self.cells[u as usize].wires[s].clone();
                            let nu = self.bfs_o2n[u as usize];
                            let nv = self.bfs_o2n[nb.node as usize];
                            self.link(PortId::port(nu, s as u8), PortId::port(nv, nb.slot), w);
                        }
                    }
                }
                let wo1 = self.rope_ops.cat(w_ab.clone(), w1);
                let wo2 = self.rope_ops.cat(w_ab, w2);
                self.link(PortId::port(pos_id, 0), e1, wo1);
                self.link(PortId::port(clone_root, 0), e2, wo2);

                let comp_len = comp.len() as u64;
                self.bfs_vis = comp;
                self.stats.u_commits += 1;
                self.stats.push_commits += 1;
                self.stats.dyn_clones += 1;
                self.charge_ops(s0, r0, b0, e0, comp_len);
                return Ok(());
            }
        }

        let s0 = self.rope_ops.shift_ops;
        let r0 = self.rope_ops.ops;
        let b0 = self.bits.ops;
        let e0 = self.evaluator.ops;
        self.stats.u_commits += 1;

        let a_iv = std::mem::replace(&mut self.cells[pos_id as usize].iv, LSDyadicPoint::NONE);
        let b_iv = std::mem::replace(&mut self.cells[neg_id as usize].iv, LSDyadicPoint::NONE);
        let a_orig = self.cells[pos_id as usize].orig_id;
        let b_orig = self.cells[neg_id as usize].orig_id;
        let a_closed = self.cells[pos_id as usize].is_closed != 0;
        let b_solo = (self.cells[neg_id as usize].flags & FLAG_DUP_SOLO) != 0;

        let w_ab = std::mem::replace(&mut self.cells[pos_id as usize].wires[0], LSRope::Id);
        self.cells[neg_id as usize].wires[0] = LSRope::Id;
        self.cells[pos_id as usize].alive = 0;
        self.cells[neg_id as usize].alive = 0;
        self.cells[pos_id as usize].mates[0] = PortId::NONE;
        self.cells[neg_id as usize].mates[0] = PortId::NONE;

        let ka = ta.arity();
        let kb = tb.arity();
        let nsocks = ka + kb;
        let mut edge_a: [(PortId, LSRope); 4] = [
            (PortId::NONE, LSRope::Id),
            (PortId::NONE, LSRope::Id),
            (PortId::NONE, LSRope::Id),
            (PortId::NONE, LSRope::Id),
        ];

        let map_internal = |other: PortId| -> PortId {
            if other.is_pin == 0 {
                if other.node == pos_id && other.slot >= 1 {
                    return PortId::sock((other.slot - 1) as u32);
                }
                if other.node == neg_id && other.slot >= 1 {
                    return PortId::sock((ka + (other.slot as usize) - 1) as u32);
                }
            }
            other
        };

        for s in 0..ka {
            let m = self.cells[pos_id as usize].mates[s + 1];
            let w_dead = std::mem::replace(&mut self.cells[pos_id as usize].wires[s + 1], LSRope::Id);
            let mapped = map_internal(m);
            if !mapped.is_sock() {
                let w_ext = self.take_wire(m);
                drop(w_dead);
                edge_a[s] = (mapped, w_ext);
            } else {
                edge_a[s] = (mapped, w_dead);
            }
        }
        for s in 0..kb {
            let m = self.cells[neg_id as usize].mates[s + 1];
            let w_dead = std::mem::replace(&mut self.cells[neg_id as usize].wires[s + 1], LSRope::Id);
            let mapped = map_internal(m);
            if !mapped.is_sock() {
                let w_ext = self.take_wire(m);
                drop(w_dead);
                edge_a[ka + s] = (mapped, w_ext);
            } else {
                edge_a[ka + s] = (mapped, w_dead);
            }
        }
        if self.reuse_slots {
            self.free_list.push(pos_id);
            self.free_list.push(neg_id);
        }

        let sa = [PortId::sock(0), PortId::sock(1)];
        let sb = [PortId::sock(ka as u32), PortId::sock((ka + 1) as u32)];

        let mut pending: [(PortId, PortId, LSRope); 12] = [
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
            (PortId::NONE, PortId::NONE, LSRope::Id),
        ];
        let mut plen = 0usize;
        macro_rules! patch {
            ($u:expr, $v:expr, $w:expr) => {{
                pending[plen] = ($u, $v, $w);
                plen += 1;
            }};
        }

        // 1. Erasers (9 pairs)
        if ta == Tag10::EraPos || tb == Tag10::EraNeg {
            self.stats.push_commits += 1;
            self.stats.era_commits += 1;
            let (other_tag, base_sock) = if ta == Tag10::EraPos {
                (tb, ka)
            } else {
                (ta, 0)
            };
            for j in 0..other_tag.arity() {
                let e = self.alloc(
                    if other_tag.aux_pol(j) {
                        Tag10::EraPos
                    } else {
                        Tag10::EraNeg
                    },
                    LSDyadicPoint::NONE,
                    false,
                    None,
                    false,
                );
                patch!(
                    PortId::sock((base_sock + j) as u32),
                    PortId::port(e, 0),
                    LSRope::Id
                );
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // 2. Zero-eval transparent 10-tag demand-control rules (10 pairs: ZERO shifts/evals even on POL_MIX!)
        if ta == Tag10::Lapp && matches!(tb, Tag10::App | Tag10::Frc | Tag10::NfrcNeg) {
            self.stats.push_commits += 1;
            let an = self.alloc(Tag10::App, LSDyadicPoint::NONE, false, None, false);
            let cn = self.alloc(tb, LSDyadicPoint::NONE, false, None, false);
            patch!(sa[0], PortId::port(an, 1), LSRope::Id);
            patch!(sa[1], PortId::port(an, 0), LSRope::Id);
            patch!(PortId::port(an, 2), PortId::port(cn, 0), w_ab);
            for j in 0..kb {
                patch!(sb[j], PortId::port(cn, (1 + j) as u8), LSRope::Id);
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        if ta == Tag10::Lam && tb == Tag10::Frc {
            self.stats.push_commits += 1;
            let ln = self.alloc(Tag10::Lam, LSDyadicPoint::NONE, a_closed, None, false);
            patch!(PortId::port(ln, 0), sb[0], w_ab);
            patch!(sa[0], PortId::port(ln, 1), LSRope::Id);
            patch!(sa[1], PortId::port(ln, 2), LSRope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        if ta == Tag10::NfrcPos && tb == Tag10::NfrcNeg {
            self.stats.push_commits += 1;
            patch!(sa[0], sb[0], w_ab);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        if ta == Tag10::Lam && tb == Tag10::NfrcNeg {
            self.stats.push_commits += 1;
            let c0 = self.alloc(Tag10::Lam, LSDyadicPoint::NONE, a_closed, None, false);
            let f0 = self.alloc(Tag10::NfrcPos, LSDyadicPoint::NONE, false, None, false);
            let f1 = self.alloc(Tag10::NfrcNeg, LSDyadicPoint::NONE, false, None, false);
            patch!(PortId::port(c0, 0), sb[0], w_ab);
            patch!(sa[0], PortId::port(f0, 0), LSRope::Id);
            patch!(sa[1], PortId::port(f1, 0), LSRope::Id);
            patch!(PortId::port(f0, 1), PortId::port(c0, 1), LSRope::Id);
            patch!(PortId::port(f1, 1), PortId::port(c0, 2), LSRope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        if ta == Tag10::NfrcPos {
            // tb in (App, Frc, DupNeg): NfrcPos >< DupNeg preserves `b_solo`!
            self.stats.push_commits += 1;
            let c0 = self.alloc(
                tb,
                b_iv,
                false,
                if tb == Tag10::DupNeg {
                    Some(b_orig)
                } else {
                    None
                },
                tb == Tag10::DupNeg && b_solo,
            );
            patch!(sa[0], PortId::port(c0, 0), w_ab);
            for j in 0..kb {
                let fj = self.alloc(
                    if tb.aux_pol(j) {
                        Tag10::NfrcPos
                    } else {
                        Tag10::NfrcNeg
                    },
                    LSDyadicPoint::NONE,
                    false,
                    None,
                    false,
                );
                patch!(PortId::port(fj, 0), sb[j], LSRope::Id);
                patch!(
                    PortId::port(c0, (j + 1) as u8),
                    PortId::port(fj, 1),
                    LSRope::Id
                );
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        if ta == Tag10::DupPos && matches!(tb, Tag10::Frc | Tag10::NfrcNeg) {
            self.stats.push_commits += 1;
            let c0 = self.alloc(tb, LSDyadicPoint::NONE, false, None, false);
            let c1 = self.alloc(tb, LSDyadicPoint::NONE, false, None, false);
            let f0 = self.alloc(Tag10::DupPos, a_iv, false, Some(a_orig), false);
            patch!(sa[0], PortId::port(c0, 0), LSRope::Id);
            patch!(sa[1], PortId::port(c1, 0), LSRope::Id);
            patch!(PortId::port(f0, 0), sb[0], w_ab);
            patch!(PortId::port(c0, 1), PortId::port(f0, 1), LSRope::Id);
            patch!(PortId::port(c1, 1), PortId::port(f0, 2), LSRope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // 3. Beta (`lam >< app`) — Universal beta Dichotomy + `closed_lam_opt`
        if ta == Tag10::Lam && tb == Tag10::App {
            self.stats.beta_commits += 1;
            let del0_fwd = self.rope_ops.mk_bshift(0, 1, true, false);
            let w_beta = if self.rope_ops.cfg.enable_fast && w_ab.pol() != PolClass::Mix {
                self.stats.push_commits += 1;
                match w_ab {
                    LSRope::Id => del0_fwd,
                    LSRope::BShift(sb_op) => {
                        if !sb_op.towards_b() {
                            if self.cfg.closed_lam_opt && a_closed {
                                self.stats.closed_lam_absorbs += 1;
                                del0_fwd
                            } else {
                                let w_l = self.rope_ops.lift(LSRope::BShift(sb_op), 1);
                                self.rope_ops.cat(w_l, del0_fwd)
                            }
                        } else {
                            self.rope_ops.cat(del0_fwd, LSRope::BShift(sb_op))
                        }
                    }
                    LSRope::Node(_) => {
                        let mut ops_l = std::mem::take(&mut self.scratch_ops_l);
                        let mut ops_r = std::mem::take(&mut self.scratch_ops_r);
                        self.rope_ops
                            .split_polarized_into(&w_ab, &mut ops_l, &mut ops_r);
                        let w_l = if self.cfg.closed_lam_opt && a_closed {
                            if !ops_l.is_empty() {
                                self.stats.closed_lam_absorbs += 1;
                            }
                            LSRope::Id
                        } else {
                            self.rope_ops.fold_lifted_left(&ops_l)
                        };
                        let w_r = self.rope_ops.fold_pol(&ops_r, PolClass::R);
                        self.scratch_ops_l = ops_l;
                        self.scratch_ops_r = ops_r;
                        let w1 = self.rope_ops.cat(w_l, del0_fwd);
                        self.rope_ops.cat(w1, w_r)
                    }
                }
            } else {
                self.stats.eval_commits += 1;
                let w_heavy = self.rope_ops.mark_heavy(w_ab);
                let iv0 = self.eval_pt(&w_heavy, &LSDyadicPoint::integer(0), deadline)?;
                if iv0.slot == 0 {
                    self.rope_ops.cat(del0_fwd, w_heavy)
                } else {
                    let wl = self.rope_ops.lift(w_heavy, 1);
                    self.rope_ops.cat(wl, del0_fwd)
                }
            };
            patch!(sa[0], sb[0], w_beta.clone());
            patch!(sa[1], sb[1], w_beta);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // 4. `dupPos >< dupNeg` (Per-Origin Layer-0 Minimal Rule M bypass + exact Pure-F+ push/eval; preserves `b_solo`!)
        if ta == Tag10::DupPos && tb == Tag10::DupNeg {
            if self.cfg.enable_orig_bypass
                && a_orig == b_orig
                && a_orig != u32::MAX
                && !self.is_orig_dirty(a_orig)
            {
                self.stats.push_commits += 1;
                self.stats.dup_ann += 1;
                self.stats.orig_bypass_hits += 1;
                patch!(sa[0], sb[0], w_ab.clone());
                patch!(sa[1], sb[1], w_ab);
                self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
                self.charge_ops(s0, r0, b0, e0, 1);
                return Ok(());
            }

            let w_is_complex = matches!(&w_ab, LSRope::Node(n) if n.depth.get() >= 2)
                || !a_iv.is_pure_int()
                || !b_iv.is_pure_int();
            let use_push = self.rope_ops.cfg.enable_fast
                && w_ab.pol() != PolClass::Mix
                && a_iv.is_pure_int()
                && b_iv.is_pure_int();

            let (ja, jb_opt, w_ext_a, w_ext_b, w_inner, is_eq, w_heavy) = if use_push {
                self.stats.push_commits += 1;
                let mut ops_l = std::mem::take(&mut self.scratch_ops_l);
                let mut ops_r = std::mem::take(&mut self.scratch_ops_r);
                self.rope_ops
                    .split_polarized_into(&w_ab, &mut ops_l, &mut ops_r);
                let (ja, wea) = self.rope_ops.push_dup_descs(a_iv.slot, &ops_l, false);
                let (jb, web) = self.rope_ops.push_dup_descs(b_iv.slot, &ops_r, true);
                self.scratch_ops_l = ops_l;
                self.scratch_ops_r = ops_r;
                if ja.slot > self.stats.max_slot {
                    self.stats.max_slot = ja.slot;
                }
                if jb.slot > self.stats.max_slot {
                    self.stats.max_slot = jb.slot;
                }
                let eq = !b_solo && ja.slot == jb.slot;
                (ja, Some(jb), wea, web, LSRope::Id, eq, LSRope::Id)
            } else {
                self.stats.eval_commits += 1;
                let wh = self.rope_ops.mark_heavy(w_ab);
                let ja = self.eval_pt(&wh, &a_iv, deadline)?;
                let eq = !b_solo && ja.slot == b_iv.slot && self.bits.eq(&ja.bits, &b_iv.bits);
                (ja, None, LSRope::Id, LSRope::Id, wh.clone(), eq, wh)
            };

            if is_eq {
                self.stats.dup_ann += 1;
                let wa = if use_push {
                    self.rope_ops.cat(w_ext_a, w_ext_b)
                } else {
                    w_heavy
                };
                patch!(sa[0], sb[0], wa.clone());
                patch!(sa[1], sb[1], wa);
            } else {
                self.stats.dup_comm += 1;
                // v3.8: on complex higher-order `dup_comm` (non-Omega, depth >= 2 or sub-unit),
                // preserve exact free-group mirror symmetry for deep boundary-LCP cancellation!
                if w_is_complex
                    && self.rope_ops.cfg.enable_fast
                    && self.rope_ops.cfg.enable_boundary_lcp
                {
                    self.rope_ops.cfg.enable_fast = false;
                    self.rope_ops.cfg.ungated_zero_absorb = false;
                }
                // Minimal Rule M propagation: ONLY `dup_comm` marks `a_orig` & `b_orig` dirty!
                self.mark_orig_dirty(a_orig);
                self.mark_orig_dirty(b_orig);
                let jb = match jb_opt {
                    Some(v) => v,
                    None => {
                        let rev_w = self.rope_ops.rev(&w_heavy);
                        self.eval_pt(&rev_w, &b_iv, deadline)?
                    }
                };
                // `dup_comm` preserves `b_solo` on the two new DupNegs!
                let c0 = self.alloc(Tag10::DupNeg, jb.clone(), false, Some(b_orig), b_solo);
                let c1 = self.alloc(Tag10::DupNeg, jb, false, Some(b_orig), b_solo);
                let f0 = self.alloc(Tag10::DupPos, ja.clone(), false, Some(a_orig), false);
                let f1 = self.alloc(Tag10::DupPos, ja, false, Some(a_orig), false);
                patch!(sa[0], PortId::port(c0, 0), w_ext_a.clone());
                patch!(sa[1], PortId::port(c1, 0), w_ext_a);
                patch!(PortId::port(f0, 0), sb[0], w_ext_b.clone());
                patch!(PortId::port(f1, 0), sb[1], w_ext_b);
                patch!(PortId::port(c0, 1), PortId::port(f0, 1), w_inner.clone());
                patch!(PortId::port(c0, 2), PortId::port(f1, 1), w_inner.clone());
                patch!(PortId::port(c1, 1), PortId::port(f0, 2), w_inner.clone());
                patch!(PortId::port(c1, 2), PortId::port(f1, 2), w_inner);
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // 5. `dupPos >< app` (Non-Backward-Transport on POL_MIX; paired DupNeg+DupPos -> solo = false!)
        if ta == Tag10::DupPos && tb == Tag10::App {
            self.stats.dup_app += 1;
            let use_push =
                self.rope_ops.cfg.enable_fast && w_ab.pol() != PolClass::Mix && a_iv.is_pure_int();
            let (ja, w_ext_a, w_ext_b) = if use_push {
                self.stats.push_commits += 1;
                let mut ops_l = std::mem::take(&mut self.scratch_ops_l);
                let mut ops_r = std::mem::take(&mut self.scratch_ops_r);
                self.rope_ops
                    .split_polarized_into(&w_ab, &mut ops_l, &mut ops_r);
                let (ja, wea) = self.rope_ops.push_dup_descs(a_iv.slot, &ops_l, false);
                let web = self.rope_ops.fold_pol(&ops_r, PolClass::R);
                self.scratch_ops_l = ops_l;
                self.scratch_ops_r = ops_r;
                if ja.slot > self.stats.max_slot {
                    self.stats.max_slot = ja.slot;
                }
                (ja, wea, web)
            } else {
                self.stats.eval_commits += 1;
                let wh = self.rope_ops.mark_heavy(w_ab);
                let ja = self.eval_pt(&wh, &a_iv, deadline)?;
                (ja, wh, LSRope::Id)
            };
            let c0 = self.alloc(Tag10::App, LSDyadicPoint::NONE, false, None, false);
            let c1 = self.alloc(Tag10::App, LSDyadicPoint::NONE, false, None, false);
            let f0 = self.alloc(Tag10::DupNeg, ja.clone(), false, Some(a_orig), false);
            let f1 = self.alloc(Tag10::DupPos, ja, false, Some(a_orig), false);
            patch!(sa[0], PortId::port(c0, 0), w_ext_a.clone());
            patch!(sa[1], PortId::port(c1, 0), w_ext_a);
            patch!(PortId::port(f0, 0), sb[0], w_ext_b.clone());
            patch!(PortId::port(f1, 0), sb[1], w_ext_b);
            patch!(PortId::port(c0, 1), PortId::port(f0, 1), LSRope::Id);
            patch!(PortId::port(c1, 1), PortId::port(f0, 2), LSRope::Id);
            patch!(PortId::port(c0, 2), PortId::port(f1, 1), LSRope::Id);
            patch!(PortId::port(c1, 2), PortId::port(f1, 2), LSRope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // 6. `lam >< dupNeg` (Non-Backward-Transport on POL_MIX + `closed_lam_opt`; paired DupPos+DupNeg -> solo = false!)
        if ta == Tag10::Lam && tb == Tag10::DupNeg {
            self.stats.dup_lam += 1;
            let use_push =
                self.rope_ops.cfg.enable_fast && w_ab.pol() != PolClass::Mix && b_iv.is_pure_int();
            let (jb_lifted, w_ext_a, w_ext_b) = if use_push {
                self.stats.push_commits += 1;
                let mut ops_l = std::mem::take(&mut self.scratch_ops_l);
                let mut ops_r = std::mem::take(&mut self.scratch_ops_r);
                self.rope_ops
                    .split_polarized_into(&w_ab, &mut ops_l, &mut ops_r);
                let wea = if self.cfg.closed_lam_opt && a_closed {
                    if !ops_l.is_empty() {
                        self.stats.closed_lam_absorbs += 1;
                    }
                    LSRope::Id
                } else {
                    self.rope_ops.fold_lifted_left(&ops_l)
                };
                let (jb, web) = self.rope_ops.push_dup_descs(b_iv.slot, &ops_r, true);
                self.scratch_ops_l = ops_l;
                self.scratch_ops_r = ops_r;
                (LSDyadicPoint::new(jb.slot + 1, jb.bits), wea, web)
            } else {
                self.stats.eval_commits += 1;
                let wh = self.rope_ops.mark_heavy(w_ab);
                let rev_w = self.rope_ops.rev(&wh);
                let jb = self.eval_pt(&rev_w, &b_iv, deadline)?;
                (LSDyadicPoint::new(jb.slot + 1, jb.bits), LSRope::Id, wh)
            };
            if jb_lifted.slot > self.stats.max_slot {
                self.stats.max_slot = jb_lifted.slot;
            }
            let c0 = self.alloc(Tag10::Lam, LSDyadicPoint::NONE, a_closed, None, false);
            let c1 = self.alloc(Tag10::Lam, LSDyadicPoint::NONE, a_closed, None, false);
            let f0 = self.alloc(Tag10::DupPos, jb_lifted.clone(), false, Some(b_orig), false);
            let f1 = self.alloc(Tag10::DupNeg, jb_lifted, false, Some(b_orig), false);
            patch!(PortId::port(c0, 0), sb[0], w_ext_b.clone());
            patch!(PortId::port(c1, 0), sb[1], w_ext_b);
            patch!(sa[0], PortId::port(f0, 0), w_ext_a.clone());
            patch!(sa[1], PortId::port(f1, 0), w_ext_a);
            patch!(PortId::port(f0, 1), PortId::port(c0, 1), LSRope::Id);
            patch!(PortId::port(f0, 2), PortId::port(c1, 1), LSRope::Id);
            patch!(PortId::port(f1, 1), PortId::port(c0, 2), LSRope::Id);
            patch!(PortId::port(f1, 2), PortId::port(c1, 2), LSRope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // 7. `lapp >< dupNeg` (Thompson-F polarized transport + Non-Backward-Transport on POL_MIX; preserves `b_solo`!)
        if ta == Tag10::Lapp && tb == Tag10::DupNeg {
            self.stats.dup_lapp += 1;
            let use_push =
                self.rope_ops.cfg.enable_fast && w_ab.pol() != PolClass::Mix && b_iv.is_pure_int();
            let (jb, w_ext_a, w_ext_b) = if use_push {
                self.stats.push_commits += 1;
                let mut ops_l = std::mem::take(&mut self.scratch_ops_l);
                let mut ops_r = std::mem::take(&mut self.scratch_ops_r);
                self.rope_ops
                    .split_polarized_into(&w_ab, &mut ops_l, &mut ops_r);
                let wea = self.rope_ops.fold_pol(&ops_l, PolClass::L);
                let (jb, web) = self.rope_ops.push_dup_descs(b_iv.slot, &ops_r, true);
                self.scratch_ops_l = ops_l;
                self.scratch_ops_r = ops_r;
                (jb, wea, web)
            } else {
                self.stats.eval_commits += 1;
                let wh = self.rope_ops.mark_heavy(w_ab);
                let rev_w = self.rope_ops.rev(&wh);
                let jb = self.eval_pt(&rev_w, &b_iv, deadline)?;
                (jb, LSRope::Id, wh)
            };
            if jb.slot > self.stats.max_slot {
                self.stats.max_slot = jb.slot;
            }
            let c0 = self.alloc(Tag10::Lapp, LSDyadicPoint::NONE, false, None, false);
            let c1 = self.alloc(Tag10::Lapp, LSDyadicPoint::NONE, false, None, false);
            let f0 = self.alloc(Tag10::DupNeg, jb.clone(), false, Some(b_orig), b_solo);
            let f1 = self.alloc(Tag10::DupNeg, jb, false, Some(b_orig), b_solo);
            patch!(PortId::port(c0, 0), sb[0], w_ext_b.clone());
            patch!(PortId::port(c1, 0), sb[1], w_ext_b);
            patch!(sa[0], PortId::port(f0, 0), w_ext_a.clone());
            patch!(sa[1], PortId::port(f1, 0), w_ext_a);
            patch!(PortId::port(f0, 1), PortId::port(c0, 1), LSRope::Id);
            patch!(PortId::port(f0, 2), PortId::port(c1, 1), LSRope::Id);
            patch!(PortId::port(f1, 1), PortId::port(c0, 2), LSRope::Id);
            patch!(PortId::port(f1, 2), PortId::port(c1, 2), LSRope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        Err(format!("LS10Net unhandled active pair {:?} >< {:?}", ta, tb))
    }

    #[inline]
    fn pop_active(&mut self) -> Option<(u32, u32)> {
        loop {
            let pair = match self.cfg.schedule {
                Schedule::Fifo => self.fifo.pop_front(),
                Schedule::Lifo => self.lifo.pop(),
                Schedule::MinId => self.min_heap.pop().map(|r| r.0),
                Schedule::DemandPrio => self.prio_buckets[0]
                    .pop_front()
                    .or_else(|| self.prio_buckets[1].pop_front())
                    .or_else(|| self.prio_buckets[2].pop_front())
                    .or_else(|| self.prio_buckets[3].pop_front()),
                Schedule::DemandWalk => None,
            }?;
            let (p, n) = pair;
            let cp = &self.cells[p as usize];
            let cn = &self.cells[n as usize];
            if cp.alive != 0
                && cn.alive != 0
                && cp.mates[0] == PortId::port(n, 0)
                && cn.mates[0] == PortId::port(p, 0)
                && cp.tag.is_pos()
                && !cn.tag.is_pos()
            {
                return Some(pair);
            }
        }
    }

    #[inline]
    fn force_lapp_in_place(&mut self, nid: u32) {
        debug_assert_eq!(self.cells[nid as usize].tag, Tag10::Lapp);
        self.cells[nid as usize].tag = Tag10::App;
        let out_m = self.cells[nid as usize].mates[0];
        let fn_m = self.cells[nid as usize].mates[2];
        self.cells[nid as usize].mates.swap(0, 2);
        self.cells[nid as usize].wires.swap(0, 2);
        self.set_mate_port_only(out_m, PortId::port(nid, 2));
        self.set_mate_port_only(fn_m, PortId::port(nid, 0));
        if self.cfg.accel.enable_eager_era {
            if fn_m.is_port()
                && fn_m.slot == 0
                && self.cells[fn_m.node as usize].tag == Tag10::EraPos
            {
                self.era_queue.push_back(EraTask::Pair(fn_m.node, nid));
            }
            if self.cfg.accel.enable_dead_app
                && out_m.is_port()
                && out_m.slot == 0
                && self.cells[out_m.node as usize].tag == Tag10::EraNeg
            {
                self.era_queue.push_back(EraTask::DeadApp(nid, out_m.node));
            }
        }
        self.stats.strict_ram_ops += 1;
    }

    #[inline]
    fn is_live_gen(&self, ep: PortId, g: u32) -> bool {
        if ep.is_pin == 1 {
            true
        } else if ep.is_port() {
            let id = ep.node as usize;
            self.cells[id].alive != 0 && self.cell_gen[id] == g
        } else {
            false
        }
    }

    fn whnf_port(
        &mut self,
        start_ep: PortId,
        start_gen: u32,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
    ) -> Result<bool, String> {
        enum WhnfFrame {
            Enter(PortId, u32),
            AfterChild(PortId, u32, u32, u32),
        }
        let mut whnf_stack: Vec<WhnfFrame> = Vec::with_capacity(64);
        whnf_stack.push(WhnfFrame::Enter(start_ep, start_gen));

        while let Some(frame) = whnf_stack.pop() {
            if !self.drain_era(steps, max_steps, deadline)? {
                return Ok(false);
            }
            if *steps >= max_steps {
                self.stats.halted = false;
                return Ok(false);
            }
            if let Some(dl) = deadline {
                if (*steps & 1023) == 0 && Instant::now() >= dl {
                    self.stats.timed_out = true;
                    return Ok(false);
                }
            }
            if self.cfg.enable_safe_eta && !self.eta_dirty.is_empty() {
                *steps += self.drain_eta(max_steps - *steps);
                if *steps >= max_steps {
                    return Ok(false);
                }
            }

            macro_rules! do_step {
                ($p:expr, $n:expr) => {{
                    if let Err(e) = self.step_pair($p, $n, deadline) {
                        if self.evaluator.timed_out || e == "TIMEOUT" {
                            self.stats.timed_out = true;
                            return Ok(false);
                        }
                        return Err(e);
                    }
                    *steps += 1;
                }};
            }

            match frame {
                WhnfFrame::Enter(ep, eg) => {
                    if !self.is_live_gen(ep, eg) {
                        continue;
                    }
                    let target = self.get_mate_port_only(ep);
                    if !target.is_port() {
                        continue;
                    }
                    let nid = target.node;
                    let ngen = self.cell_gen[nid as usize];
                    let tag = self.cells[nid as usize].tag;
                    match (tag, target.slot) {
                        (Tag10::Lapp, 0) => {
                            self.force_lapp_in_place(nid);
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                        (Tag10::App, 2) => {
                            let fn_ep = PortId::port(nid, 0);
                            let fm = self.get_mate_port_only(fn_ep);
                            if fm.is_port() && fm.slot == 0 {
                                let ft = self.cells[fm.node as usize].tag;
                                if ft == Tag10::Lapp {
                                    self.force_lapp_in_place(fm.node);
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(fn_ep, ngen));
                                } else {
                                    do_step!(fm.node, nid);
                                    whnf_stack.push(WhnfFrame::Enter(ep, eg));
                                }
                            } else if fm.is_port()
                                && matches!(
                                    (self.cells[fm.node as usize].tag, fm.slot),
                                    (Tag10::App, 2) | (Tag10::DupNeg, 1 | 2)
                                )
                            {
                                whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                whnf_stack.push(WhnfFrame::Enter(fn_ep, ngen));
                            }
                        }
                        (Tag10::DupNeg, 1 | 2) => {
                            let p_ep = PortId::port(nid, 0);
                            let dm = self.get_mate_port_only(p_ep);
                            if dm.is_port() && dm.slot == 0 {
                                let dt = self.cells[dm.node as usize].tag;
                                if dt == Tag10::Lapp {
                                    self.force_lapp_in_place(dm.node);
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                } else {
                                    do_step!(dm.node, nid);
                                    whnf_stack.push(WhnfFrame::Enter(ep, eg));
                                }
                            } else if dm.is_port()
                                && matches!(
                                    (self.cells[dm.node as usize].tag, dm.slot),
                                    (Tag10::App, 2) | (Tag10::DupNeg, 1 | 2)
                                )
                            {
                                whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                            }
                        }
                        (Tag10::DupPos | Tag10::EraPos, 0) => {
                            if ep.is_port() && ep.slot == 0 {
                                do_step!(nid, ep.node);
                            }
                        }
                        _ => {}
                    }
                }
                WhnfFrame::AfterChild(ep, eg, child_id, child_gen) => {
                    if !self.is_live_gen(ep, eg) {
                        continue;
                    }
                    if self.cells[child_id as usize].alive == 0
                        || self.cell_gen[child_id as usize] != child_gen
                    {
                        whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        continue;
                    }
                    let c_ep = PortId::port(child_id, 0);
                    let cm = self.get_mate_port_only(c_ep);
                    if cm.is_port() && cm.slot == 0 {
                        let ct = self.cells[cm.node as usize].tag;
                        if ct == Tag10::Lapp {
                            self.force_lapp_in_place(cm.node);
                            whnf_stack.push(WhnfFrame::AfterChild(ep, eg, child_id, child_gen));
                            whnf_stack.push(WhnfFrame::Enter(c_ep, child_gen));
                        } else {
                            do_step!(cm.node, child_id);
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                    }
                }
            }
        }
        self.drain_era(steps, max_steps, deadline)
    }

    // -------------------------------------------------------------------------
    // Context-Guided Readback-Driven DemandWalk (Pure-$F^+$ Lambdascope)
    // -------------------------------------------------------------------------

    pub fn run_and_readback_demand_walk(
        &mut self,
        max_steps: u64,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<Option<(TermArena, TermId)>, String> {
        type ReadCtx = Vec<(LSDyadicPoint, Vec<u8>)>;

        fn ctx_eq(bits: &mut LocalBitOps, a: &ReadCtx, b: &ReadCtx) -> bool {
            if a.len() != b.len() {
                return false;
            }
            for ((pa, sa), (pb, sb)) in a.iter().zip(b.iter()) {
                if sa != sb || pa.slot != pb.slot || !bits.eq(&pa.bits, &pb.bits) {
                    return false;
                }
            }
            true
        }

        fn transport_ctx(
            eval: &mut LSRopeEval,
            bits: &mut LocalBitOps,
            ctx: &ReadCtx,
            w: &LSRope,
            deadline: Option<Instant>,
        ) -> Result<ReadCtx, String> {
            if ctx.is_empty() || w.is_id() {
                return Ok(ctx.clone());
            }
            let mut out: ReadCtx = Vec::with_capacity(ctx.len());
            for (pt, stk) in ctx {
                let npt = eval.eval_point_dl(bits, w, pt, deadline)?;
                let mut pos = out.len();
                for i in 0..out.len() {
                    if bits.cmp_point(&npt, &out[i].0) == Ordering::Less {
                        pos = i;
                        break;
                    }
                }
                out.insert(pos, (npt, stk.clone()));
            }
            Ok(out)
        }

        let track_pins = self.cfg.enable_safe_eta;
        let mut arena = TermArena::new();
        enum Frame {
            Enter(PortId, u32, ReadCtx),
            ExitLam(u32),
            BuildApp(u32),
        }
        let mut env: Vec<(u32, ReadCtx)> = Vec::new();
        let mut stack: Vec<Frame> = vec![Frame::Enter(PortId::PIN, 0, Vec::new())];
        let mut results: Vec<TermId> = Vec::new();
        let mut steps = 0u64;
        let mut rem = fuel;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::ExitLam(nid) => {
                    env.pop();
                    if track_pins {
                        self.unpin_rb(nid);
                    }
                    let body = results.pop().unwrap();
                    results.push(arena.lam(body));
                }
                Frame::BuildApp(nid) => {
                    if track_pins {
                        self.unpin_rb(nid);
                    }
                    let arg = results.pop().unwrap();
                    let func = results.pop().unwrap();
                    results.push(arena.app(func, arg));
                }
                Frame::Enter(mut ep, mut eg, mut ctx) => loop {
                    if rem == 0 {
                        return Err("LS10 demand-walk readback fuel exhausted".into());
                    }
                    rem -= 1;
                    if !self.whnf_port(ep, eg, &mut steps, max_steps, deadline)? {
                        self.finalize_stats();
                        return Ok(None);
                    }
                    let (nxt, w) = self.get_mate(ep);
                    if !nxt.is_port() {
                        return Err(format!("LS10 demand-walk hit non-port {:?}", nxt));
                    }
                    let nid = nxt.node;
                    let slot = nxt.slot;
                    let tag = self.cells[nid as usize].tag;
                    // CRITICAL: Check ClosedBox BEFORE transporting `ctx` across `w`!
                    if tag == Tag10::ClosedBox && slot == 0 {
                        drop(w);
                        self.unbox(nid);
                        continue;
                    }
                    ctx = match transport_ctx(&mut self.evaluator, &mut self.bits, &ctx, &w, deadline)
                    {
                        Ok(c) => c,
                        Err(e) if self.evaluator.timed_out || e == "TIMEOUT" => {
                            self.stats.timed_out = true;
                            self.finalize_stats();
                            return Ok(None);
                        }
                        Err(e) => return Err(e),
                    };
                    let ng = self.cell_gen[nid as usize];
                    match (tag, slot) {
                        (Tag10::Lam, 0) => {
                            let inner_ctx: ReadCtx = ctx
                                .iter()
                                .map(|(pt, stk)| {
                                    (LSDyadicPoint::new(pt.slot + 1, pt.bits.clone()), stk.clone())
                                })
                                .collect();
                            env.push((nid, ctx));
                            if track_pins {
                                self.pin_rb(nid);
                            }
                            stack.push(Frame::ExitLam(nid));
                            ctx = inner_ctx;
                            ep = PortId::port(nid, 2);
                            eg = ng;
                        }
                        (Tag10::Lam, 1) => {
                            let outer: ReadCtx = ctx
                                .iter()
                                .filter(|(pt, _)| pt.slot >= 1)
                                .map(|(pt, stk)| {
                                    (LSDyadicPoint::new(pt.slot - 1, pt.bits.clone()), stk.clone())
                                })
                                .collect();
                            let mut found = None;
                            for (rev_i, (bnid, bctx)) in env.iter().rev().enumerate() {
                                if *bnid == nid && ctx_eq(&mut self.bits, bctx, &outer) {
                                    found = Some(rev_i as u32);
                                    break;
                                }
                            }
                            let db = found.ok_or_else(|| {
                                format!("Unbound lam {} in LS10 demand-walk", nid)
                            })?;
                            results.push(arena.var(db));
                            break;
                        }
                        (Tag10::App, 2) => {
                            if track_pins {
                                self.pin_rb(nid);
                            }
                            stack.push(Frame::BuildApp(nid));
                            stack.push(Frame::Enter(PortId::port(nid, 1), ng, ctx.clone()));
                            ep = PortId::port(nid, 0);
                            eg = ng;
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 1 | 2) => {
                            let c_iv = self.cells[nid as usize].iv.clone();
                            let mut inserted = false;
                            let mut pos = ctx.len();
                            for i in 0..ctx.len() {
                                match self.bits.cmp_point(&c_iv, &ctx[i].0) {
                                    Ordering::Equal => {
                                        ctx[i].1.push(slot);
                                        inserted = true;
                                        break;
                                    }
                                    Ordering::Less => {
                                        pos = i;
                                        break;
                                    }
                                    Ordering::Greater => {}
                                }
                            }
                            if !inserted {
                                ctx.insert(pos, (c_iv, vec![slot]));
                            }
                            ep = PortId::port(nid, 0);
                            eg = ng;
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let c_iv = self.cells[nid as usize].iv.clone();
                            let mut found = None;
                            for i in 0..ctx.len() {
                                if self.bits.cmp_point(&c_iv, &ctx[i].0) == Ordering::Equal {
                                    found = Some(i);
                                    break;
                                }
                            }
                            let i = found.ok_or_else(|| {
                                format!(
                                    "Missing dup context at slot {} in LS10 demand-walk",
                                    c_iv.slot
                                )
                            })?;
                            let branch = ctx[i].1.pop().unwrap();
                            if ctx[i].1.is_empty() {
                                ctx.remove(i);
                            }
                            ep = PortId::port(nid, branch);
                            eg = ng;
                        }
                        (t, s) => {
                            return Err(format!("LS10 demand-walk stuck at {:?} slot {}", t, s));
                        }
                    }
                },
            }
        }
        self.stats.halted = true;
        self.finalize_stats();
        Ok(Some((arena, results.pop().unwrap())))
    }

    pub fn run(&mut self, max_steps: u64, deadline: Option<Instant>) -> Result<(), String> {
        if self.cfg.schedule == Schedule::DemandWalk {
            let _ = self.run_and_readback_demand_walk(max_steps, 5_000_000, deadline)?;
            return Ok(());
        }
        let mut steps = 0u64;
        if self.cfg.enable_safe_eta {
            steps += self.drain_eta(max_steps - steps);
        }
        while steps < max_steps {
            if !self.drain_era(&mut steps, max_steps, deadline)? {
                self.finalize_stats();
                return Ok(());
            }
            if steps >= max_steps {
                break;
            }
            if let Some(dl) = deadline {
                if (steps & 1023) == 0 && Instant::now() >= dl {
                    self.stats.timed_out = true;
                    self.finalize_stats();
                    return Ok(());
                }
            }
            if self.cfg.enable_safe_eta && !self.eta_dirty.is_empty() {
                steps += self.drain_eta(max_steps - steps);
                if steps >= max_steps {
                    break;
                }
            }
            match self.pop_active() {
                Some((p, n)) => {
                    if let Err(e) = self.step_pair(p, n, deadline) {
                        if self.evaluator.timed_out || e == "TIMEOUT" {
                            self.stats.timed_out = true;
                            self.finalize_stats();
                            return Ok(());
                        }
                        return Err(e);
                    }
                    steps += 1;
                }
                None => {
                    if self.cfg.enable_safe_eta && !self.eta_dirty.is_empty() {
                        steps += self.drain_eta(max_steps - steps);
                        if self.eta_dirty.is_empty() {
                            if let Some(p) = self.pop_active() {
                                self.repush_active(p);
                                continue;
                            }
                            self.stats.halted = true;
                            break;
                        }
                    } else {
                        self.stats.halted = true;
                        break;
                    }
                }
            }
        }
        if self.cfg.enable_safe_eta && !self.eta_dirty.is_empty() && steps < max_steps {
            let _ = self.drain_eta(max_steps - steps);
        }
        if !self.stats.halted && !self.stats.timed_out {
            if let Some(p) = self.pop_active() {
                self.repush_active(p);
            } else if !self.cfg.enable_safe_eta || self.eta_dirty.is_empty() {
                self.stats.halted = true;
            }
        }
        self.finalize_stats();
        Ok(())
    }

    fn repush_active(&mut self, p: (u32, u32)) {
        match self.cfg.schedule {
            Schedule::Fifo => self.fifo.push_front(p),
            Schedule::Lifo => self.lifo.push(p),
            Schedule::MinId => self.min_heap.push(Reverse(p)),
            Schedule::DemandPrio => {
                let bkt = self.pair_bucket(p.0, p.1);
                self.prio_buckets[bkt].push_front(p);
            }
            Schedule::DemandWalk => {}
        }
    }

    fn finalize_stats(&mut self) {
        self.stats.zero_absorbs = self.rope_ops.zero_absorbs;
        self.stats.avl_rotations = self.rope_ops.avl_rotations;
        self.stats.single_owner_rotations = self.rope_ops.single_owner_rotations;
        self.stats.shared_split_blocks = self.rope_ops.shared_split_blocks;
        self.stats.bg_mix_absorbs = self.rope_ops.bg_mix_absorbs;
        self.stats.thompson_shifts = self.rope_ops.thompson_shifts;
        self.stats.mirror_cancels = self.rope_ops.mirror_cancels;
        self.stats.rev_weak_hits = self.rope_ops.rev_weak_hits;
        self.stats.tarjan_rotations = self.evaluator.tarjan_rotations;
        self.stats.tarjan_compress_events = self.evaluator.tarjan_compress_events;
        self.stats.interval_hits = self.evaluator.interval_hits;
        self.stats.interval_inserts = self.evaluator.interval_inserts;
        self.stats.interval_coalesces = self.evaluator.interval_coalesces;
        self.stats.cpol_merges = self.evaluator.cpol_merges;
        self.stats.intern_hits = self.rope_ops.intern_hits;
        self.stats.lcp_cancels = self.rope_ops.lcp_cancels;
        self.stats.conj_pow_folds = self.rope_ops.conj_pow_folds;
        self.stats.suffix_strips = self.evaluator.suffix_strips;
        self.stats.suffix_strip_ops = self.evaluator.suffix_strip_ops;
        self.stats.pow_nodes_created = self.rope_ops.pow_nodes_created;
        self.stats.pow_merges = self.rope_ops.pow_merges;
        self.stats.max_pow_exp = self.rope_ops.max_pow_exp;
        self.stats.pow_jumps = self.evaluator.pow_jumps_fixed
            + self.evaluator.pow_jumps_shift
            + self.evaluator.pow_jumps_contract
            + self.evaluator.pow_jumps_expand;
        self.stats.pow_jumps_contract = self.evaluator.pow_jumps_contract;
        self.stats.pow_jumps_expand = self.evaluator.pow_jumps_expand;
        self.stats.pow_binary_splits = self.evaluator.pow_binary_splits;
        self.stats.repeat_nodes = self.bits.repeat_nodes;
        self.stats.cert_hits = self.bits.cert_hits;
        self.stats.cert_verifies = self.bits.cert_verifies;
        self.stats.cert_uf_hits = self.bits.cert_uf_hits;
        self.stats.transport_calls = self.bits.transport_calls;
        self.stats.transport_ops = self.bits.transport_ops;
        self.stats.transport_hits = self.bits.transport_hits;
        self.stats.transport_conj_hits = self.bits.transport_conj_hits;
        self.stats.transport_fallbacks = self.bits.transport_fallbacks;
        self.stats.deque_head_hits = self.bits.deque_head_hits;
        self.stats.deque_refills = self.bits.deque_refills;
        self.stats.deque_cache_hits = self.bits.deque_cache_hits;
        self.stats.max_bit_height = self.bits.max_bit_height;
        self.stats.rope_build_ops = self.rope_ops.ops;
        self.stats.eval_ops = self.evaluator.ops;
        self.stats.bits_ops = self.bits.ops;
        self.stats.resolved_records = self.evaluator.resolved_records;
        self.stats.words_read =
            self.rope_ops.words_read + self.evaluator.words_read + self.bits.words_read;
        self.stats.live_cells_end = self.cells.iter().filter(|c| c.alive != 0).count();
        self.stats.total_alloc_ropes = self.rope_ops.allocated;
        self.stats.total_alloc_bits = self.bits.allocated;
        self.stats.a3p_evals = self.evaluator.total_evals;
        self.stats.a3p_calls = self.evaluator.total_calls;
        self.stats.a3p_hits = self.evaluator.total_hits;
        self.stats.a3p_skips = self.evaluator.total_skips;
        self.stats.cache_evictions = self.evaluator.cache_evictions;
        self.stats.max_bit_len = self.evaluator.max_bit_len;
        self.stats.max_bit_len_exact = self.evaluator.max_bit_len_exact.clone();
        self.stats.eq_det_calls = self.bits.eq_det_calls;
        self.stats.lcp_calls = self.bits.lcp_calls;
        self.stats.has_sub_unit_dup = self.has_sub_unit_dup;
    }

    /// Iterative compressed Layer-1 readback (Pure-$F^+$ Lambdascope).
    pub fn readback(
        &mut self,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<(TermArena, TermId), String> {
        type ReadCtx = Vec<(LSDyadicPoint, Vec<u8>)>;

        fn ctx_eq(bits: &mut LocalBitOps, a: &ReadCtx, b: &ReadCtx) -> bool {
            if a.len() != b.len() {
                return false;
            }
            for ((pa, sa), (pb, sb)) in a.iter().zip(b.iter()) {
                if sa != sb || pa.slot != pb.slot || !bits.eq(&pa.bits, &pb.bits) {
                    return false;
                }
            }
            true
        }

        fn transport_ctx(
            eval: &mut LSRopeEval,
            bits: &mut LocalBitOps,
            ctx: &ReadCtx,
            w: &LSRope,
            deadline: Option<Instant>,
        ) -> Result<ReadCtx, String> {
            if ctx.is_empty() || w.is_id() {
                return Ok(ctx.clone());
            }
            let mut out: ReadCtx = Vec::with_capacity(ctx.len());
            for (pt, stk) in ctx {
                let npt = eval.eval_point_dl(bits, w, pt, deadline)?;
                let mut pos = out.len();
                for i in 0..out.len() {
                    if bits.cmp_point(&npt, &out[i].0) == Ordering::Less {
                        pos = i;
                        break;
                    }
                }
                out.insert(pos, (npt, stk.clone()));
            }
            Ok(out)
        }

        let mut arena = TermArena::new();
        enum Frame {
            Enter(PortId, ReadCtx),
            ExitLam,
            BuildApp,
        }
        let mut env: Vec<(u32, ReadCtx)> = Vec::new();
        let mut stack: Vec<Frame> = vec![Frame::Enter(PortId::PIN, Vec::new())];
        let mut results: Vec<TermId> = Vec::new();
        let mut rem = fuel;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::ExitLam => {
                    env.pop();
                    let body = results.pop().unwrap();
                    results.push(arena.lam(body));
                }
                Frame::BuildApp => {
                    let arg = results.pop().unwrap();
                    let func = results.pop().unwrap();
                    results.push(arena.app(func, arg));
                }
                Frame::Enter(mut ep, mut ctx) => loop {
                    if rem == 0 {
                        return Err("LS10 readback fuel exhausted".into());
                    }
                    if let Some(dl) = deadline {
                        if (rem & 4095) == 0 && Instant::now() >= dl {
                            return Err("TIMEOUT".into());
                        }
                    }
                    rem -= 1;
                    let (nxt, w) = self.get_mate(ep);
                    if !nxt.is_port() {
                        return Err(format!("LS10 readback hit non-port {:?}", nxt));
                    }
                    let nid = nxt.node;
                    let slot = nxt.slot;
                    let tag = self.cells[nid as usize].tag;
                    if tag == Tag10::ClosedBox && slot == 0 {
                        drop(w);
                        self.unbox(nid);
                        continue;
                    }
                    ctx = transport_ctx(&mut self.evaluator, &mut self.bits, &ctx, &w, deadline)?;
                    match (tag, slot) {
                        (Tag10::NfrcPos | Tag10::NfrcNeg | Tag10::Frc, s) => {
                            ep = PortId::port(nid, if s == 0 { 1 } else { 0 });
                        }
                        (Tag10::Lam, 0) => {
                            let inner_ctx: ReadCtx = ctx
                                .iter()
                                .map(|(pt, stk)| {
                                    (LSDyadicPoint::new(pt.slot + 1, pt.bits.clone()), stk.clone())
                                })
                                .collect();
                            env.push((nid, ctx));
                            stack.push(Frame::ExitLam);
                            ctx = inner_ctx;
                            ep = PortId::port(nid, 2);
                        }
                        (Tag10::Lam, 1) => {
                            let outer: ReadCtx = ctx
                                .iter()
                                .filter(|(pt, _)| pt.slot >= 1)
                                .map(|(pt, stk)| {
                                    (LSDyadicPoint::new(pt.slot - 1, pt.bits.clone()), stk.clone())
                                })
                                .collect();
                            let mut found = None;
                            for (rev_i, (bnid, bctx)) in env.iter().rev().enumerate() {
                                if *bnid == nid && ctx_eq(&mut self.bits, bctx, &outer) {
                                    found = Some(rev_i as u32);
                                    break;
                                }
                            }
                            let db = found
                                .ok_or_else(|| format!("Unbound lam {} in LS10 readback", nid))?;
                            results.push(arena.var(db));
                            break;
                        }
                        (Tag10::App, 2) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Enter(PortId::port(nid, 1), ctx.clone()));
                            ep = PortId::port(nid, 0);
                        }
                        (Tag10::Lapp, 0) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Enter(PortId::port(nid, 1), ctx.clone()));
                            ep = PortId::port(nid, 2);
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 1 | 2) => {
                            let c_iv = self.cells[nid as usize].iv.clone();
                            let mut inserted = false;
                            let mut pos = ctx.len();
                            for i in 0..ctx.len() {
                                match self.bits.cmp_point(&c_iv, &ctx[i].0) {
                                    Ordering::Equal => {
                                        ctx[i].1.push(slot);
                                        inserted = true;
                                        break;
                                    }
                                    Ordering::Less => {
                                        pos = i;
                                        break;
                                    }
                                    Ordering::Greater => {}
                                }
                            }
                            if !inserted {
                                ctx.insert(pos, (c_iv, vec![slot]));
                            }
                            ep = PortId::port(nid, 0);
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let c_iv = self.cells[nid as usize].iv.clone();
                            let mut found = None;
                            for i in 0..ctx.len() {
                                if self.bits.cmp_point(&c_iv, &ctx[i].0) == Ordering::Equal {
                                    found = Some(i);
                                    break;
                                }
                            }
                            let i = found.ok_or_else(|| {
                                format!("Missing dup context at slot {} in LS10 readback", c_iv.slot)
                            })?;
                            let branch = ctx[i].1.pop().unwrap();
                            if ctx[i].1.is_empty() {
                                ctx.remove(i);
                            }
                            ep = PortId::port(nid, branch);
                        }
                        (t, s) => {
                            return Err(format!("LS10 readback stuck at {:?} slot {}", t, s));
                        }
                    }
                },
            }
        }
        Ok((arena, results.pop().unwrap()))
    }
}

/// Unified 3-Layer Pure-$F^+$ `LS10` v2 reducer:
/// 1. Speculatively executes Layer-0 Zero-BK (`Layer0Net` with `ClosedBox + DynClone + EagerEra + Solo + DeadAppEra`) if `enable_orig_fast_start` is true.
/// 2. If Layer-0 halts without hitting `orig(a) != orig(b)`, reads back directly with ZERO ropes allocated!
/// 3. Otherwise falls back seamlessly to Layer-1 (`LS10Net` + `K=8/K=16` + optional Z-Node overflow + Feature 1/2/3 + optional `Safe-η`).
pub fn reduce_term(
    arena: &TermArena,
    root: TermId,
    placement: Placement,
    root_demand: RootDemand,
    cfg: EngineConfig,
    max_steps: u64,
    deadline: Option<Instant>,
    do_readback: bool,
) -> Result<(RunStats, Option<(TermArena, TermId)>), String> {
    let t0 = Instant::now();
    let mut l0_spec_u = 0u64;
    let mut l0_spec_ops = 0u64;
    let mut l0_fallback = false;

    if cfg.enable_orig_fast_start && !cfg.enable_safe_eta {
        let mut l0 = Layer0Net::new_with_accel(cfg.schedule, cfg.accel);
        l0.compile_term(arena, root, placement, root_demand);
        if cfg.schedule == Schedule::DemandWalk {
            match l0.run_and_readback_demand_walk(max_steps, 5_000_000, deadline) {
                Ok(Some(rb)) if !l0.hit_first_dup_comm => {
                    let st = RunStats {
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
                        push_commits: l0.u_commits,
                        layer0_completed: true,
                        strict_ram_ops: l0.ops,
                        halted: l0.halted,
                        timed_out: l0.timed_out,
                        wall_ns: t0.elapsed().as_nanos() as u64,
                        ..RunStats::default()
                    };
                    return Ok((st, if do_readback { Some(rb) } else { None }));
                }
                Ok(None) if !l0.hit_first_dup_comm => {
                    let st = RunStats {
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
                        push_commits: l0.u_commits,
                        layer0_completed: true,
                        strict_ram_ops: l0.ops,
                        halted: l0.halted,
                        timed_out: l0.timed_out,
                        wall_ns: t0.elapsed().as_nanos() as u64,
                        ..RunStats::default()
                    };
                    return Ok((st, None));
                }
                Ok(_) => {
                    l0_fallback = true;
                    l0_spec_u = l0.u_commits;
                    l0_spec_ops = l0.ops;
                }
                Err(e) => return Err(e),
            }
        } else {
            l0.run(max_steps, deadline);
            if !l0.hit_first_dup_comm {
                let mut st = RunStats {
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
                    push_commits: l0.u_commits,
                    layer0_completed: true,
                    strict_ram_ops: l0.ops,
                    halted: l0.halted,
                    timed_out: l0.timed_out,
                    live_cells_end: l0.cells.iter().filter(|c| c.alive != 0).count(),
                    wall_ns: 0,
                    ..RunStats::default()
                };
                let rb = if do_readback && l0.halted && !l0.timed_out {
                    match l0.readback(5_000_000, deadline) {
                        Ok(res) => Some(res),
                        Err(ref e) if e == "TIMEOUT" => {
                            st.timed_out = true;
                            st.halted = false;
                            None
                        }
                        Err(e) => return Err(e),
                    }
                } else {
                    None
                };
                st.wall_ns = t0.elapsed().as_nanos() as u64;
                return Ok((st, rb));
            }
            l0_fallback = true;
            l0_spec_u = l0.u_commits;
            l0_spec_ops = l0.ops;
        }
    }

    let is_dw = cfg.schedule == Schedule::DemandWalk;
    let mut net = LS10Net::new(cfg);
    net.compile_term(arena, root, placement, root_demand);
    let rb = if is_dw {
        let res = net.run_and_readback_demand_walk(max_steps, 5_000_000, deadline)?;
        if do_readback {
            res
        } else {
            None
        }
    } else {
        net.run(max_steps, deadline)?;
        if do_readback && net.stats.halted && !net.stats.timed_out {
            match net.readback(5_000_000, deadline) {
                Ok(res) => Some(res),
                Err(ref e) if e == "TIMEOUT" => {
                    net.stats.timed_out = true;
                    net.stats.halted = false;
                    None
                }
                Err(e) => return Err(e),
            }
        } else {
            None
        }
    };
    net.stats.layer0_fallback = l0_fallback;
    net.stats.layer0_speculative_u = l0_spec_u;
    net.stats.strict_ram_ops += l0_spec_ops;
    net.stats.wall_ns = t0.elapsed().as_nanos() as u64;
    Ok((net.stats, rb))
}

/// Run Layer-1 `LS10Net` with JSONL BK trace export (`--export-trace`) emitting per-eval records
/// and final reviewer scaling curves (`T_BK/u`, `T_BK/(u log2 u)`, `T_BK/(u log2^2 u)`, `|R(D,Q)|/u`, `words_read/u`).
#[allow(clippy::too_many_arguments)]
pub fn reduce_term_with_trace(
    arena: &TermArena,
    root: TermId,
    placement: Placement,
    root_demand: RootDemand,
    cfg: EngineConfig,
    max_steps: u64,
    deadline: Option<Instant>,
    do_readback: bool,
    bench_name: &str,
    trace_path: &str,
) -> Result<(RunStats, Option<(TermArena, TermId)>), String> {
    let t0 = Instant::now();
    let file = File::create(trace_path).map_err(|e| format!("create trace {}: {}", trace_path, e))?;
    let mut sink = BufWriter::new(file);
    let _ = writeln!(
        sink,
        "{{\"event\":\"meta\",\"engine\":\"ls10_bk_rs_v3\",\"benchmark\":\"{}\",\"tarjan\":\"{:?}\",\"sym_iv\":{},\"pow\":{},\"cert_cache\":{},\"cache_k\":{}}}",
        bench_name,
        cfg.rope.tarjan_mode,
        cfg.rope.enable_sym_intervals,
        cfg.rope.enable_pow,
        cfg.enable_cert_cache,
        cfg.rope.cache_k,
    );
    let is_dw = cfg.schedule == Schedule::DemandWalk;
    let mut net = LS10Net::new(cfg);
    net.trace_sink = Some(sink);
    net.compile_term(arena, root, placement, root_demand);
    let rb = if is_dw {
        let res = net.run_and_readback_demand_walk(max_steps, 5_000_000, deadline)?;
        if do_readback {
            res
        } else {
            None
        }
    } else {
        net.run(max_steps, deadline)?;
        if do_readback && net.stats.halted && !net.stats.timed_out {
            match net.readback(5_000_000, deadline) {
                Ok(res) => Some(res),
                Err(ref e) if e == "TIMEOUT" => {
                    net.stats.timed_out = true;
                    net.stats.halted = false;
                    None
                }
                Err(e) => return Err(e),
            }
        } else {
            None
        }
    };
    net.stats.wall_ns = t0.elapsed().as_nanos() as u64;
    if let Some(mut sink) = net.trace_sink.take() {
        let st = &net.stats;
        let ns_per_u = (st.wall_ns as f64) / (st.u_commits.max(1) as f64);
        let _ = writeln!(
            sink,
            "{{\"event\":\"summary\",\"benchmark\":\"{}\",\"u\":{},\"T_BK\":{},\"T_BK_per_u\":{:.4},\"T_BK_per_u_log2\":{:.4},\"T_BK_per_u_log2_sq\":{:.4},\"R_DQ\":{},\"R_DQ_per_u\":{:.4},\"words_read\":{},\"words_read_per_u\":{:.4},\"ns_per_u\":{:.2},\"tarjan_rots\":{},\"iv_hits\":{},\"pow_jumps\":{},\"cert_hits\":{},\"halted\":{}}}",
            bench_name,
            st.u_commits,
            st.strict_ram_ops,
            st.t_bk_per_u(),
            st.t_bk_per_u_log2(),
            st.t_bk_per_u_log2_sq(),
            st.resolved_records,
            st.r_dq_per_u(),
            st.words_read,
            st.words_read_per_u(),
            ns_per_u,
            st.tarjan_rotations,
            st.interval_hits,
            st.pow_jumps,
            st.cert_hits,
            st.halted,
        );
        let _ = sink.flush();
    }
    Ok((net.stats, rb))
}
