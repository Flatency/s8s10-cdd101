//! Layer 1 (`Proto61Net` with `GCSafeRope` + Zero-Alloc `InlineShift` + `K = 8 / 16` Ring-Buffer Cache)
//! + Layer 0 (`OriginTagZeroBKNet` Fast-Start & Inline `orig_id` Bypass)
//! + Layer 2 (Toggleable Mirrored Local `Safe-η` with `_rb_pinned` guard)
//! + Sprint 17E Accelerators (`ClosedBox` / `ClosedNFBox`, bounded `DynClone`, `EagerEra`,
//!   1-bit `solo` `dupNeg`-`eraNeg` O(1) shortcut, and `DeadAppEra` — ZERO bytes of cell growth!).

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

use crate::bits::{DyadicInterval, IntervalRel, LocalBitOps};
use crate::layer0::{
    EraTask, Layer0Net, Layer0Opts, Placement, PortId, RootDemand, Schedule, Tag10, FLAG_DUP_SOLO,
};
use crate::rope::{
    check_safe_eta_wire, EtaKind, FixedCacheRopeEval, GCSafeRopeOps, PolClass, Rope, RopeConfig,
};
use crate::term::{TermArena, TermId, TermNode};

/// Labeled-wire Proto 6.1 cell with inline zero-alloc `Rope` (Id | InlineShift | Arc)
/// and zero-alloc 16-byte `DyadicInterval` (8-byte tagged `BitSlp`: Inline56/Zeros/Arc).
/// `orig_id` holds `orig_id` for Dup± or `TermId.0` for `ClosedBox` (0 extra bytes!).
/// `flags`: bit 0 = `FLAG_ETA_DIRTY`, bit 1 = `FLAG_DUP_SOLO`.
#[repr(C)]
pub struct Proto61Cell {
    pub mates: [PortId; 3], // 24B
    pub wires: [Rope; 3],   // 72B (inline 16B Shift -> 0 heap allocs on 95%+ of wires!)
    pub iv: DyadicInterval, // 16B (slot + 8B tagged BitSlp -> 0 heap allocs for len<=56!)
    pub orig_id: u32,       //  4B
    pub tag: Tag10,         //  1B
    pub alive: u8,          //  1B
    pub flags: u8,          //  1B
    pub _pad: u8,           //  1B
} // EXACTLY 120 bytes (EVEN SMALLER than v2's 128B, matches v1's 120B!)

impl Proto61Cell {
    const FLAG_ETA_DIRTY: u8 = 1 << 0;

    #[inline]
    fn clear_refs(&mut self) {
        self.alive = 0;
        self.flags = 0;
        self.mates[0] = PortId::NONE;
        self.wires[0] = Rope::Id;
        self.wires[1] = Rope::Id;
        self.wires[2] = Rope::Id;
        self.iv = DyadicInterval::NONE;
    }
}

#[derive(Clone, Debug)]
pub struct EngineConfig {
    pub rope: RopeConfig,
    pub enable_orig_fast_start: bool,
    pub enable_orig_bypass: bool,
    pub enable_safe_eta: bool,
    pub mirrored_eta: bool,
    pub enable_eager_era: bool,
    pub enable_solo: bool,
    pub enable_dead_app: bool,
    pub enable_closed_lam: bool,
    pub enable_closed_box: bool,
    pub closed_nf_only: bool,
    pub max_dyn_clone: usize,
    pub enable_hybrid_escape: bool,
    pub schedule: Schedule,
}

impl Default for EngineConfig {
    fn default() -> Self {
        Self {
            rope: RopeConfig::default(),
            enable_orig_fast_start: true,
            enable_orig_bypass: true,
            enable_safe_eta: false,
            mirrored_eta: true,
            enable_eager_era: true,
            enable_solo: true,
            enable_dead_app: true,
            enable_closed_lam: true,
            enable_closed_box: true,
            closed_nf_only: false,
            max_dyn_clone: 16,
            enable_hybrid_escape: true,
            schedule: Schedule::DemandWalk,
        }
    }
}

impl EngineConfig {
    /// Strictly Lévy-optimal configuration (`ClosedNFBox + EagerEra + Solo + DeadAppEra`,
    /// boxes ONLY closed beta-normal-form lambdas, `max_dyn_clone = 0`, ZERO extra β steps!).
    pub fn strict_opt() -> Self {
        Self {
            closed_nf_only: true,
            max_dyn_clone: 0,
            ..Self::default()
        }
    }

    /// Legacy v1/v2 baseline configuration (no ClosedBox/Solo/DynClone) for torture parity.
    pub fn torture_baseline(cache_k: usize, safe_eta: bool, layer0_fs: bool, schedule: Schedule) -> Self {
        Self {
            rope: RopeConfig {
                enable_fast: true,
                enable_neg: true,
                enable_single_owner_avl: true,
                fast_max_len: 8,
                cache_k,
                enable_overflow_trie: false,
            },
            enable_orig_fast_start: layer0_fs,
            enable_orig_bypass: true,
            enable_safe_eta: safe_eta,
            mirrored_eta: true,
            enable_eager_era: false,
            enable_solo: false,
            enable_dead_app: false,
            enable_closed_lam: false,
            enable_closed_box: false,
            closed_nf_only: false,
            max_dyn_clone: 0,
            enable_hybrid_escape: false,
            schedule,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct RunStats {
    pub u_commits: u64,
    pub beta_commits: u64,
    pub dup_ann: u64,
    pub dup_comm: u64,
    pub push_commits: u64,
    pub eval_commits: u64,
    pub eta_commits: u64,
    pub eta_basic_commits: u64,
    pub eta_mirrored_pol_commits: u64,
    pub eta_mirrored_mix_commits: u64,
    pub orig_bypass_hits: u64,
    pub closed_lam_fusions: u64,
    pub box_dups: u64,
    pub box_eras: u64,
    pub box_unboxes: u64,
    pub dyn_clones: u64,
    pub solo_shortcuts: u64,
    pub dead_app_eras: u64,
    pub hybrid_escaped: bool,
    pub layer0_used: bool,
    pub layer0_completed: bool,
    pub layer0_fallback: bool,
    pub layer0_speculative_u: u64,
    pub safe_hit_app: u64,
    pub safe_cancel_violations: u64,
    pub branch_b_guard_blocks: u64,
    pub headon_nontight_guard_blocks: u64,
    pub avl_rotations: u64,
    pub single_owner_rotations: u64,
    pub shared_split_blocks: u64,
    pub mirror_cancels: u64,
    pub rev_weak_hits: u64,
    pub live_cells_end: usize,
    pub a3p_evals: u64,
    pub a3p_calls: u64,
    pub a3p_hits: u64,
    pub a3p_skips: u64,
    pub cache_evictions: u64,
    pub max_slot: u64,
    pub max_bit_len: u64,
    pub total_alloc_ropes: u64,
    pub total_alloc_bits: u64,
    pub strict_ram_ops: u64,
    pub halted: bool,
    pub timed_out: bool,
    pub wall_ns: u64,
}

pub struct Proto61Net<'a> {
    pub cfg: EngineConfig,
    pub bits: LocalBitOps,
    pub rope_ops: GCSafeRopeOps,
    pub evaluator: FixedCacheRopeEval,
    pub cells: Vec<Proto61Cell>,
    cell_gen: Vec<u32>,
    next_gen: u32,
    free_list: Vec<u32>,
    pub pin_mate: PortId,
    pub pin_wire: Rope,
    next_orig: u32,
    dirty_origs: Vec<u64>,
    reuse_slots: bool,

    // ClosedBox / DynClone / Safe-eta pin guard state
    src_arena: Option<&'a TermArena>,
    boxable: Option<&'a [bool]>,
    placement: Placement,
    bfs_vis: Vec<u32>,
    bfs_stamp_arr: Vec<u32>,
    bfs_o2n: Vec<u32>,
    bfs_stamp: u32,
    orig_remap: Vec<(u32, u32)>,
    rb_pinned: Vec<u16>,

    // Active pair queues
    fifo: VecDeque<(u32, u32)>,
    lifo: Vec<(u32, u32)>,
    min_heap: BinaryHeap<Reverse<(u32, u32)>>,
    prio_buckets: [VecDeque<(u32, u32)>; 4],
    era_queue: VecDeque<EraTask>,
    in_drain: bool,
    eta_dirty: Vec<u32>,

    pub stats: RunStats,
}

impl<'a> Proto61Net<'a> {
    pub fn new(cfg: EngineConfig) -> Self {
        let cache_k = cfg.rope.cache_k;
        let overflow_trie = cfg.rope.enable_overflow_trie;
        let reuse_slots = cfg.schedule != Schedule::MinId;
        let rope_ops = GCSafeRopeOps::new(cfg.rope.clone());
        Self {
            cfg,
            bits: LocalBitOps::new(),
            rope_ops,
            evaluator: FixedCacheRopeEval::new_with_overflow(cache_k, overflow_trie),
            cells: Vec::with_capacity(256),
            cell_gen: Vec::with_capacity(256),
            next_gen: 1,
            free_list: Vec::new(),
            pin_mate: PortId::NONE,
            pin_wire: Rope::Id,
            next_orig: 0,
            dirty_origs: Vec::new(),
            reuse_slots,
            src_arena: None,
            boxable: None,
            placement: Placement::AllLapp,
            bfs_vis: Vec::new(),
            bfs_stamp_arr: Vec::new(),
            bfs_o2n: Vec::new(),
            bfs_stamp: 0,
            orig_remap: Vec::new(),
            rb_pinned: Vec::new(),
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
            stats: RunStats::default(),
        }
    }

    #[inline]
    pub fn alloc(&mut self, tag: Tag10, iv: DyadicInterval, orig_id: Option<u32>) -> u32 {
        self.alloc_full(tag, iv, orig_id, false)
    }

    #[inline]
    pub fn alloc_box(&mut self, tid: TermId) -> u32 {
        self.alloc_full(Tag10::ClosedBox, DyadicInterval::NONE, Some(tid.0), false)
    }

    #[inline]
    pub fn alloc_full(
        &mut self,
        tag: Tag10,
        iv: DyadicInterval,
        orig_id: Option<u32>,
        solo: bool,
    ) -> u32 {
        if !iv.is_none() && iv.slot > self.stats.max_slot {
            self.stats.max_slot = iv.slot;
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
            orig_id.expect("ClosedBox requires TermId")
        } else {
            u32::MAX
        };
        let flags = if tag == Tag10::DupNeg && solo {
            FLAG_DUP_SOLO
        } else {
            0
        };
        let cell = Proto61Cell {
            mates: [PortId::NONE; 3],
            wires: [Rope::Id, Rope::Id, Rope::Id],
            iv,
            orig_id: oid,
            tag,
            alive: 1,
            flags,
            _pad: 0,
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
    fn set_mate(&mut self, p: PortId, target: PortId, w: Rope) {
        if p.is_pin == 1 {
            self.pin_mate = target;
            self.pin_wire = w;
        } else {
            let c = &mut self.cells[p.node as usize];
            c.mates[p.slot as usize] = target;
            c.wires[p.slot as usize] = w;
        }
    }

    #[inline]
    fn take_wire(&mut self, p: PortId) -> Rope {
        if p.is_pin == 1 {
            std::mem::replace(&mut self.pin_wire, Rope::Id)
        } else if p.is_port() {
            std::mem::replace(&mut self.cells[p.node as usize].wires[p.slot as usize], Rope::Id)
        } else {
            Rope::Id
        }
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
    fn mark_eta_dirty(&mut self, id: u32) {
        let c = &mut self.cells[id as usize];
        if c.alive != 0
            && matches!(c.tag, Tag10::Lam | Tag10::App)
            && (c.flags & Proto61Cell::FLAG_ETA_DIRTY) == 0
        {
            c.flags |= Proto61Cell::FLAG_ETA_DIRTY;
            self.eta_dirty.push(id);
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
    fn pair_bucket(&self, pos_id: u32, neg_id: u32) -> usize {
        let ta = self.cells[pos_id as usize].tag;
        let tb = self.cells[neg_id as usize].tag;
        match (ta, tb) {
            (Tag10::EraPos, _) | (_, Tag10::EraNeg) => 0,
            (Tag10::ClosedBox, Tag10::DupNeg) => 0,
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
            | (Tag10::ClosedBox, Tag10::App | Tag10::Frc | Tag10::NfrcNeg)
            | (Tag10::Lapp, Tag10::App)
            | (Tag10::Lapp, Tag10::Frc)
            | (Tag10::Lapp, Tag10::NfrcNeg) => 1,
            (Tag10::Lam, Tag10::NfrcNeg)
            | (Tag10::NfrcPos, Tag10::App)
            | (Tag10::NfrcPos, Tag10::Frc) => 2,
            _ => 3,
        }
    }

    #[inline]
    pub fn link(&mut self, a: PortId, b: PortId, w: Rope) {
        let rev_w = self.rope_ops.rev(&w);
        self.set_mate(a, b, w);
        self.set_mate(b, a, rev_w);
        if a.is_pin == 0 && b.is_pin == 0 {
            let ca = &self.cells[a.node as usize];
            let cb = &self.cells[b.node as usize];
            let ta = ca.tag;
            let tb = cb.tag;
            if a.slot == 0 && b.slot == 0 {
                let pa = ta.is_pos();
                let pb = tb.is_pos();
                debug_assert_ne!(pa, pb, "Layer1 same-polarity principal link");
                let pair = if pa { (a.node, b.node) } else { (b.node, a.node) };
                if self.cfg.enable_eager_era
                    && (self.cells[pair.0 as usize].tag == Tag10::EraPos
                        || self.cells[pair.1 as usize].tag == Tag10::EraNeg)
                {
                    self.era_queue.push_back(EraTask::Pair(pair.0, pair.1));
                } else {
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
                }
            } else if self.cfg.enable_eager_era {
                if self.cfg.enable_solo {
                    if ta == Tag10::EraNeg
                        && a.slot == 0
                        && tb == Tag10::DupNeg
                        && (b.slot == 1 || b.slot == 2)
                        && (cb.flags & FLAG_DUP_SOLO) != 0
                    {
                        self.era_queue.push_back(EraTask::Solo(b.node, b.slot, a.node));
                    } else if tb == Tag10::EraNeg
                        && b.slot == 0
                        && ta == Tag10::DupNeg
                        && (a.slot == 1 || a.slot == 2)
                        && (ca.flags & FLAG_DUP_SOLO) != 0
                    {
                        self.era_queue.push_back(EraTask::Solo(a.node, a.slot, b.node));
                    }
                }
                if self.cfg.enable_dead_app {
                    if ta == Tag10::EraNeg && a.slot == 0 && tb == Tag10::App && b.slot == 2 {
                        self.era_queue.push_back(EraTask::DeadApp(b.node, a.node));
                    } else if tb == Tag10::EraNeg && b.slot == 0 && ta == Tag10::App && a.slot == 2 {
                        self.era_queue.push_back(EraTask::DeadApp(a.node, b.node));
                    }
                }
            }
        }
        if self.cfg.enable_safe_eta {
            if a.is_pin == 0 && (a.slot == 1 || a.slot == 2) {
                self.mark_eta_dirty(a.node);
            }
            if b.is_pin == 0 && (b.slot == 1 || b.slot == 2) {
                self.mark_eta_dirty(b.node);
            }
        }
    }

    fn make_var_wire(&mut self, bd: u64, ud: u64) -> Rope {
        if self.cfg.rope.enable_fast {
            self.rope_ops.shift_ops += 1;
            let diff = (ud as i64) - (bd as i64);
            if diff == 1 {
                Rope::Id
            } else {
                self.rope_ops.mk_shift(bd, diff - 1, bd, true, false, false)
            }
        } else {
            let mut w = Rope::Id;
            for d in bd..ud {
                let s = self.rope_ops.mk_shift(d, 1, d, false, false, false);
                w = self.rope_ops.cat(w, s);
            }
            let s_end = self.rope_ops.mk_shift(ud, -1, ud, false, false, false);
            self.rope_ops.cat(w, s_end)
        }
    }

    fn bind_tree(&mut self, src: PortId, bd: u64, uses: &[(PortId, u64)]) {
        match uses.len() {
            0 => {
                let e = self.alloc(Tag10::EraNeg, DyadicInterval::NONE, None);
                self.link(src, PortId::port(e, 0), Rope::Id);
            }
            1 => {
                let w = self.make_var_wire(bd, uses[0].1);
                self.link(src, uses[0].0, w);
            }
            n => {
                let mid = n / 2;
                let fk = self.alloc_full(Tag10::DupNeg, DyadicInterval::integer(bd), None, true);
                self.link(src, PortId::port(fk, 0), Rope::Id);
                self.bind_tree(PortId::port(fk, 1), bd, &uses[..mid]);
                self.bind_tree(PortId::port(fk, 2), bd, &uses[mid..]);
            }
        }
    }

    fn emit_subterm(
        &mut self,
        arena: &TermArena,
        root: TermId,
        base_depth: u64,
        root_sink: PortId,
        root_wire: Rope,
        box_root: bool,
    ) {
        enum Frame {
            Enter(TermId, u64, usize, PortId, Rope, bool),
            ExitLam(u32, u64),
        }

        let mut env: Vec<Vec<(PortId, u64)>> = Vec::new();
        let mut stack = vec![Frame::Enter(root, base_depth, 0, root_sink, root_wire, box_root)];

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(tid, depth, path_len, sink, w_sink, allow_box) => match arena.get(tid) {
                    TermNode::Var(idx) => {
                        let slot = env.len() - 1 - (idx as usize);
                        env[slot].push((sink, depth));
                    }
                    TermNode::Lam(body) => {
                        let is_box = self.cfg.enable_closed_box
                            && allow_box
                            && self.boxable.map_or(false, |b| b[tid.0 as usize]);
                        if is_box {
                            let bid = self.alloc_box(tid);
                            // Compile ClosedBox at base_depth = 1 with conservative `safe = false` shift!
                            let w_sh = if depth == 1 {
                                Rope::Id
                            } else {
                                self.rope_ops
                                    .mk_shift(0, (depth - 1) as i64, 0, false, false, false)
                            };
                            let w_tot = self.rope_ops.cat(w_sh, w_sink);
                            self.link(PortId::port(bid, 0), sink, w_tot);
                        } else {
                            let nid = self.alloc(Tag10::Lam, DyadicInterval::integer(depth), None);
                            self.link(PortId::port(nid, 0), sink, w_sink);
                            env.push(Vec::new());
                            stack.push(Frame::ExitLam(nid, depth));
                            stack.push(Frame::Enter(
                                body,
                                depth,
                                path_len + 1,
                                PortId::port(nid, 2),
                                Rope::Id,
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
                            DyadicInterval::integer(depth),
                            None,
                        );
                        self.link(PortId::port(nid, if active { 2 } else { 0 }), sink, w_sink);
                        stack.push(Frame::Enter(
                            arg,
                            depth + 1,
                            path_len + 1,
                            PortId::port(nid, 1),
                            Rope::Id,
                            true,
                        ));
                        stack.push(Frame::Enter(
                            func,
                            depth,
                            path_len + 1,
                            PortId::port(nid, if active { 0 } else { 2 }),
                            Rope::Id,
                            true,
                        ));
                    }
                },
                Frame::ExitLam(nid, bd) => {
                    let uses = env.pop().unwrap();
                    self.bind_tree(PortId::port(nid, 1), bd, &uses);
                }
            }
        }
    }

    /// Strictly O(N) iterative Layer-1 compiler.
    pub fn compile_term(
        &mut self,
        arena: &'a TermArena,
        root: TermId,
        placement: Placement,
        root_demand: RootDemand,
        boxable: Option<&'a [bool]>,
    ) -> usize {
        self.src_arena = Some(arena);
        self.boxable = boxable;
        self.placement = placement;
        let root_sink = match root_demand {
            RootDemand::Nfrc => {
                let rd = self.alloc(Tag10::NfrcNeg, DyadicInterval::NONE, None);
                self.link(PortId::PIN, PortId::port(rd, 1), Rope::Id);
                PortId::port(rd, 0)
            }
            RootDemand::Frc => {
                let rd = self.alloc(Tag10::Frc, DyadicInterval::NONE, None);
                self.link(PortId::PIN, PortId::port(rd, 1), Rope::Id);
                PortId::port(rd, 0)
            }
            RootDemand::None => PortId::PIN,
        };
        let base_depth = if self.cfg.enable_closed_box { 1 } else { 0 };
        self.emit_subterm(arena, root, base_depth, root_sink, Rope::Id, false);
        self.cells.len()
    }

    fn unbox(&mut self, bid: u32) {
        debug_assert_eq!(self.cells[bid as usize].tag, Tag10::ClosedBox);
        let tid = TermId(self.cells[bid as usize].orig_id);
        let other = self.cells[bid as usize].mates[0];
        let w = std::mem::replace(&mut self.cells[bid as usize].wires[0], Rope::Id);
        let _ = self.take_wire(other);
        self.cells[bid as usize].clear_refs();
        if self.reuse_slots {
            self.free_list.push(bid);
        }
        self.stats.box_unboxes += 1;
        let arena = self.src_arena.expect("ClosedBox requires src_arena");
        self.emit_subterm(arena, tid, 1, other, w, false);
    }

    /// Bounded O(K) zero-alloc BFS detecting dynamically closed 1-port components rooted at `lam_id`.
    fn find_closed(&mut self, lam_id: u32, dup_id: u32) -> bool {
        let max_k = self.cfg.max_dyn_clone;
        if max_k == 0 {
            return false;
        }
        if self.bfs_stamp_arr.len() < self.cells.len() {
            self.bfs_stamp_arr.resize(self.cells.len(), 0);
        }
        self.bfs_stamp = self.bfs_stamp.wrapping_add(1);
        if self.bfs_stamp == 0 {
            self.bfs_stamp_arr.fill(0);
            self.bfs_stamp = 1;
        }
        let stamp = self.bfs_stamp;
        self.bfs_vis.clear();
        self.bfs_vis.push(lam_id);
        self.bfs_stamp_arr[lam_id as usize] = stamp;

        let mut idx = 0usize;
        while idx < self.bfs_vis.len() {
            let u = self.bfs_vis[idx];
            idx += 1;
            if self.bfs_vis.len() > max_k {
                return false;
            }
            if self.cfg.enable_safe_eta && self.is_rb_pinned(u) {
                return false;
            }
            let cu = &self.cells[u as usize];
            if cu.tag == Tag10::DupPos
                || (cu.tag == Tag10::DupNeg && (cu.flags & FLAG_DUP_SOLO) == 0)
            {
                return false;
            }
            let arity = cu.tag.arity();
            let start_s = if u == lam_id { 1 } else { 0 };
            for s in start_s..=arity {
                let nb = cu.mates[s];
                if !nb.is_port() {
                    return false;
                }
                let v = nb.node;
                if v == dup_id || (v == lam_id && nb.slot == 0) {
                    return false;
                }
                if self.bfs_stamp_arr[v as usize] != stamp {
                    self.bfs_stamp_arr[v as usize] = stamp;
                    self.bfs_vis.push(v);
                }
            }
        }
        self.bfs_vis.len() <= max_k
    }

    fn drain_era(
        &mut self,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
    ) -> Result<bool, String> {
        if !self.cfg.enable_eager_era || self.in_drain {
            return Ok(true);
        }
        self.in_drain = true;
        let mut res = Ok(true);
        while let Some(task) = self.era_queue.pop_front() {
            if *steps >= max_steps {
                self.stats.halted = false;
                res = Ok(false);
                break;
            }
            if let Some(dl) = deadline {
                if (*steps & 1023) == 0 && Instant::now() >= dl {
                    self.stats.timed_out = true;
                    res = Ok(false);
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
                            if self.evaluator.timed_out || e == "TIMEOUT" {
                                self.stats.timed_out = true;
                                res = Ok(false);
                                break;
                            }
                            res = Err(e);
                            break;
                        }
                        *steps += 1;
                    }
                }
                EraTask::DeadApp(a_id, e_id) => {
                    let ca = &self.cells[a_id as usize];
                    let ce = &self.cells[e_id as usize];
                    if ca.alive == 0
                        || ce.alive == 0
                        || ca.tag != Tag10::App
                        || ce.tag != Tag10::EraNeg
                        || ca.mates[2] != PortId::port(e_id, 0)
                        || ce.mates[0] != PortId::port(a_id, 2)
                    {
                        continue;
                    }
                    let ep0 = ca.mates[0];
                    let ep1 = ca.mates[1];
                    let _ = self.take_wire(ep0);
                    let _ = self.take_wire(ep1);
                    self.cells[a_id as usize].clear_refs();
                    self.cells[e_id as usize].clear_refs();
                    if self.reuse_slots {
                        self.free_list.push(a_id);
                        self.free_list.push(e_id);
                    }
                    let e0 = self.alloc(Tag10::EraNeg, DyadicInterval::NONE, None);
                    let e1 = self.alloc(Tag10::EraNeg, DyadicInterval::NONE, None);
                    self.link(ep0, PortId::port(e0, 0), Rope::Id);
                    self.link(ep1, PortId::port(e1, 0), Rope::Id);
                    self.stats.u_commits += 1;
                    self.stats.push_commits += 1;
                    self.stats.dead_app_eras += 1;
                    self.stats.strict_ram_ops += 2;
                    *steps += 1;
                }
                EraTask::Solo(d_id, ds, e_id) => {
                    let cd = &self.cells[d_id as usize];
                    let ce = &self.cells[e_id as usize];
                    if cd.alive == 0
                        || ce.alive == 0
                        || cd.tag != Tag10::DupNeg
                        || ce.tag != Tag10::EraNeg
                        || (cd.flags & FLAG_DUP_SOLO) == 0
                        || cd.mates[ds as usize] != PortId::port(e_id, 0)
                        || ce.mates[0] != PortId::port(d_id, ds)
                    {
                        continue;
                    }
                    let s0 = self.rope_ops.shift_ops;
                    let r0 = self.rope_ops.ops;
                    let b0 = self.bits.ops;
                    let e0 = self.evaluator.ops;

                    let ks = if ds == 1 { 2usize } else { 1usize };
                    let ep0 = self.cells[d_id as usize].mates[0];
                    let epk = self.cells[d_id as usize].mates[ks];
                    if (ep0.is_port() && ep0.node == d_id) || (epk.is_port() && epk.node == d_id) {
                        continue;
                    }
                    // Take wire `ep0 -> d_id.0` directly from `ep0`, drop stale wires so `Arc::strong_count == 1`
                    // and ZERO `rev()` calls are needed on solo shortcuts!
                    let w_ep0 = self.take_wire(ep0);
                    let wk = std::mem::replace(&mut self.cells[d_id as usize].wires[ks], Rope::Id);
                    let _ = self.take_wire(epk);
                    self.cells[d_id as usize].clear_refs();
                    self.cells[e_id as usize].clear_refs();
                    if self.reuse_slots {
                        self.free_list.push(d_id);
                        self.free_list.push(e_id);
                    }
                    let w_merged = self.rope_ops.cat(w_ep0, wk);
                    self.link(ep0, epk, w_merged);
                    self.stats.u_commits += 1;
                    self.stats.push_commits += 1;
                    self.stats.solo_shortcuts += 1;
                    self.charge_ops(s0, r0, b0, e0, 1);
                    *steps += 1;
                }
            }
        }
        self.in_drain = false;
        res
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

    // -------------------------------------------------------------------------
    // Layer 2: Mirrored Local Safe-Eta Contraction (with `_rb_pinned` guard!)
    // -------------------------------------------------------------------------

    fn try_eta_at(&mut self, nid: u32) -> bool {
        if self.cells[nid as usize].alive == 0 {
            return false;
        }
        let lam_id = match self.cells[nid as usize].tag {
            Tag10::Lam => nid,
            Tag10::App => {
                let nb = self.cells[nid as usize].mates[2];
                if !nb.is_port() || nb.slot != 2 {
                    return false;
                }
                if self.cells[nb.node as usize].alive == 0
                    || self.cells[nb.node as usize].tag != Tag10::Lam
                {
                    return false;
                }
                nb.node
            }
            _ => return false,
        };

        let nb_body = self.cells[lam_id as usize].mates[2];
        let nb_arg = self.cells[lam_id as usize].mates[1];
        if !nb_body.is_port() || !nb_arg.is_port() {
            return false;
        }
        if nb_body.node != nb_arg.node || nb_body.slot != 2 || nb_arg.slot != 1 {
            return false;
        }
        let app_id = nb_body.node;
        if self.cells[app_id as usize].alive == 0
            || self.cells[app_id as usize].tag != Tag10::App
        {
            return false;
        }
        // Sprint 17E Soundness Guard: NEVER eta-contract a lam/app pinned on DemandWalk's env/stack!
        if self.is_rb_pinned(lam_id) || self.is_rb_pinned(app_id) {
            return false;
        }
        let ep_c = self.cells[lam_id as usize].mates[0];
        let ep_f = self.cells[app_id as usize].mates[0];
        if ep_c == PortId::port(app_id, 0) || ep_f == PortId::port(lam_id, 0) {
            return false;
        }

        let w_body = self.cells[lam_id as usize].wires[2].clone();
        let w_arg = self.cells[lam_id as usize].wires[1].clone();
        let iv_l = self.cells[lam_id as usize].iv.clone();
        let iv_a = self.cells[app_id as usize].iv.clone();

        let s0 = self.rope_ops.shift_ops;
        let r0 = self.rope_ops.ops;
        let b0 = self.bits.ops;
        let e0 = self.evaluator.ops;

        let checked = check_safe_eta_wire(
            &mut self.rope_ops,
            &mut self.bits,
            &iv_l,
            &iv_a,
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
        let w_f = std::mem::replace(&mut self.cells[app_id as usize].wires[0], Rope::Id);
        let _ = self.take_wire(ep_f);

        self.cells[lam_id as usize].clear_refs();
        self.cells[app_id as usize].clear_refs();
        if self.reuse_slots {
            self.free_list.push(lam_id);
            self.free_list.push(app_id);
        }

        let tmp = self.rope_ops.cat(w_from_c, w_merged);
        let w_new = self.rope_ops.cat(tmp, w_f);
        self.link(ep_c, ep_f, w_new);
        if ep_c.is_port() {
            self.mark_eta_dirty(ep_c.node);
        }
        if ep_f.is_port() {
            self.mark_eta_dirty(ep_f.node);
        }

        self.stats.eta_commits += 1;
        match eta_kind {
            EtaKind::Basic => self.stats.eta_basic_commits += 1,
            EtaKind::MirroredPol => self.stats.eta_mirrored_pol_commits += 1,
            EtaKind::MirroredMix => self.stats.eta_mirrored_mix_commits += 1,
        }
        self.charge_ops(s0, r0, b0, e0, 1);
        true
    }

    fn drain_eta(&mut self, max_budget: u64) -> u64 {
        let mut fired = 0u64;
        while fired < max_budget {
            let nid = match self.eta_dirty.pop() {
                Some(id) => id,
                None => break,
            };
            self.cells[nid as usize].flags &= !Proto61Cell::FLAG_ETA_DIRTY;
            if self.try_eta_at(nid) {
                fired += 1;
            }
        }
        fired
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
    fn eval_iv(
        &mut self,
        rope: &Rope,
        iv: &DyadicInterval,
        deadline: Option<Instant>,
    ) -> Result<DyadicInterval, String> {
        let res = self.evaluator.eval_interval_dl(&mut self.bits, rope, iv, deadline)?;
        if res.slot > self.stats.max_slot {
            self.stats.max_slot = res.slot;
        }
        Ok(res)
    }

    /// Resolve internal socket paths by value so single-owner `Arc::strong_count == 1`
    /// is preserved on all unshared wires arriving at `rope_ops.cat` (ZERO redundant `rev`!).
    /// Convention on `edge_a[s]`:
    /// - If `!edge_a[s].0.is_sock()` (external endpoint): `edge_a[s].1` is oriented `ext -> sock_s`.
    /// - If `edge_a[s].0.is_sock()` (internal aux wire): `edge_a[s].1` is oriented `sock_s -> other_sock`.
    #[inline]
    fn resolve_and_link(
        &mut self,
        nsocks: usize,
        edge_a: &mut [(PortId, Rope); 4],
        pending: &mut [(PortId, PortId, Rope)],
    ) {
        let mut edge_b: [(PortId, Rope); 4] = [
            (PortId::NONE, Rope::Id),
            (PortId::NONE, Rope::Id),
            (PortId::NONE, Rope::Id),
            (PortId::NONE, Rope::Id),
        ];

        for item in pending.iter_mut() {
            let u = item.0;
            let v = item.1;
            let w = std::mem::replace(&mut item.2, Rope::Id);
            if u.is_sock() && v.is_sock() {
                let rw = self.rope_ops.rev(&w);
                edge_b[u.node as usize] = (v, w);
                edge_b[v.node as usize] = (u, rw);
            } else if u.is_sock() {
                edge_b[u.node as usize] = (v, w);
            } else if v.is_sock() {
                let rw = self.rope_ops.rev_owned(w);
                edge_b[v.node as usize] = (u, rw);
            } else {
                self.link(u, v, w);
            }
        }

        let mut visited_mask = 0u8;
        for s in 0..nsocks {
            if (visited_mask & (1u8 << s)) != 0 {
                continue;
            }
            if edge_a[s].0 != PortId::NONE && !edge_a[s].0.is_sock() {
                let start_ep = edge_a[s].0;
                let mut acc = std::mem::replace(&mut edge_a[s].1, Rope::Id);
                let mut cur_s = s;
                let mut entered_via_a = true;
                loop {
                    visited_mask |= 1u8 << cur_s;
                    let (next_ep, step_w) = if entered_via_a {
                        (
                            edge_b[cur_s].0,
                            std::mem::replace(&mut edge_b[cur_s].1, Rope::Id),
                        )
                    } else {
                        let ep = edge_a[cur_s].0;
                        let raw = std::mem::replace(&mut edge_a[cur_s].1, Rope::Id);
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
            } else if edge_b[s].0 != PortId::NONE && !edge_b[s].0.is_sock() {
                let start_ep = edge_b[s].0;
                let w0 = std::mem::replace(&mut edge_b[s].1, Rope::Id);
                let mut acc = self.rope_ops.rev_owned(w0);
                let mut cur_s = s;
                let mut entered_via_a = false;
                loop {
                    visited_mask |= 1u8 << cur_s;
                    let (next_ep, step_w) = if entered_via_a {
                        (
                            edge_b[cur_s].0,
                            std::mem::replace(&mut edge_b[cur_s].1, Rope::Id),
                        )
                    } else {
                        let ep = edge_a[cur_s].0;
                        let raw = std::mem::replace(&mut edge_a[cur_s].1, Rope::Id);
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

    pub fn step_pair(
        &mut self,
        pos_id: u32,
        neg_id: u32,
        deadline: Option<Instant>,
    ) -> Result<(), String> {
        let ta = self.cells[pos_id as usize].tag;
        let tb = self.cells[neg_id as usize].tag;

        // O(1) ClosedBox interactions (bulk erase, pointer copy, or shallow 1-layer unbox)
        if ta == Tag10::ClosedBox {
            if tb == Tag10::EraNeg {
                self.cells[pos_id as usize].clear_refs();
                self.cells[neg_id as usize].clear_refs();
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                self.stats.u_commits += 1;
                self.stats.push_commits += 1;
                self.stats.box_eras += 1;
                self.stats.strict_ram_ops += 1;
                return Ok(());
            }
            if tb == Tag10::DupNeg {
                let s0 = self.rope_ops.shift_ops;
                let r0 = self.rope_ops.ops;
                let b0 = self.bits.ops;
                let e0 = self.evaluator.ops;

                let tid = TermId(self.cells[pos_id as usize].orig_id);
                let w_ab = std::mem::replace(&mut self.cells[pos_id as usize].wires[0], Rope::Id);
                let e1 = self.cells[neg_id as usize].mates[1];
                let w1 = std::mem::replace(&mut self.cells[neg_id as usize].wires[1], Rope::Id);
                let e2 = self.cells[neg_id as usize].mates[2];
                let w2 = std::mem::replace(&mut self.cells[neg_id as usize].wires[2], Rope::Id);
                let _ = self.take_wire(e1);
                let _ = self.take_wire(e2);

                self.cells[pos_id as usize].clear_refs();
                self.cells[neg_id as usize].clear_refs();
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }

                let box0 = self.alloc_box(tid);
                let box1 = self.alloc_box(tid);
                let c1 = self.rope_ops.cat(w_ab.clone(), w1);
                let c2 = self.rope_ops.cat(w_ab, w2);
                self.link(PortId::port(box0, 0), e1, c1);
                self.link(PortId::port(box1, 0), e2, c2);
                self.stats.u_commits += 1;
                self.stats.push_commits += 1;
                self.stats.box_dups += 1;
                self.charge_ops(s0, r0, b0, e0, 2);
                return Ok(());
            }
            // Shallow 1-layer unbox and immediately step `lam >< neg_id`!
            self.unbox(pos_id);
            let lm = self.cells[neg_id as usize].mates[0];
            debug_assert!(lm.is_port() && lm.slot == 0);
            return self.step_pair(lm.node, neg_id, deadline);
        }

        // Bounded dynamic closed-subgraph cloning (`Y`-knots, etc.) — 0 evals even on POL_MIX!
        // Soundness theorem: ONLY valid when `neg_id` is `solo` (zero matching `DupPos` anywhere!)
        // and `comp` contains zero in-flight `DupPos` / non-solo `DupNeg` sharing nodes!
        let b_solo_pre =
            tb == Tag10::DupNeg && (self.cells[neg_id as usize].flags & FLAG_DUP_SOLO) != 0;
        if ta == Tag10::Lam && b_solo_pre && self.cfg.max_dyn_clone > 0 {
            if self.find_closed(pos_id, neg_id) {
                let s0 = self.rope_ops.shift_ops;
                let r0 = self.rope_ops.ops;
                let b0 = self.bits.ops;
                let e0 = self.evaluator.ops;

                let w_ab = std::mem::replace(&mut self.cells[pos_id as usize].wires[0], Rope::Id);
                let e1 = self.cells[neg_id as usize].mates[1];
                let w1 = std::mem::replace(&mut self.cells[neg_id as usize].wires[1], Rope::Id);
                let e2 = self.cells[neg_id as usize].mates[2];
                let w2 = std::mem::replace(&mut self.cells[neg_id as usize].wires[2], Rope::Id);
                let _ = self.take_wire(e1);
                let _ = self.take_wire(e2);

                self.cells[neg_id as usize].clear_refs();
                if self.reuse_slots {
                    self.free_list.push(neg_id);
                }

                let old_len = self.cells.len();
                if self.bfs_o2n.len() < old_len {
                    self.bfs_o2n.resize(old_len, u32::MAX);
                }
                self.orig_remap.clear();
                let vis_len = self.bfs_vis.len();
                for i in 0..vis_len {
                    let u = self.bfs_vis[i];
                    let utag = self.cells[u as usize].tag;
                    let uiv = self.cells[u as usize].iv.clone();
                    let uoid = self.cells[u as usize].orig_id;
                    let u_solo = (self.cells[u as usize].flags & FLAG_DUP_SOLO) != 0;
                    let noid = if utag.is_dup() {
                        if let Some(&(_, mapped)) = self.orig_remap.iter().find(|&&(k, _)| k == uoid) {
                            Some(mapped)
                        } else {
                            let fresh = self.next_orig;
                            self.next_orig += 1;
                            self.orig_remap.push((uoid, fresh));
                            Some(fresh)
                        }
                    } else if utag == Tag10::ClosedBox {
                        Some(uoid)
                    } else {
                        None
                    };
                    let nu = self.alloc_full(utag, uiv, noid, u_solo);
                    self.bfs_o2n[u as usize] = nu;
                }
                for i in 0..vis_len {
                    let u = self.bfs_vis[i];
                    let arity = self.cells[u as usize].tag.arity();
                    let start_s = if u == pos_id { 1 } else { 0 };
                    let nu = self.bfs_o2n[u as usize];
                    for s in start_s..=arity {
                        let nb = self.cells[u as usize].mates[s];
                        if u < nb.node || (u == nb.node && (s as u8) < nb.slot) {
                            let w = self.cells[u as usize].wires[s].clone();
                            let nv = self.bfs_o2n[nb.node as usize];
                            self.link(PortId::port(nu, s as u8), PortId::port(nv, nb.slot), w);
                        }
                    }
                }
                let clone_root = self.bfs_o2n[pos_id as usize];
                let c1 = self.rope_ops.cat(w_ab.clone(), w1);
                let c2 = self.rope_ops.cat(w_ab, w2);
                self.link(PortId::port(pos_id, 0), e1, c1);
                self.link(PortId::port(clone_root, 0), e2, c2);

                self.stats.u_commits += 1;
                self.stats.push_commits += 1;
                self.stats.dyn_clones += 1;
                self.charge_ops(s0, r0, b0, e0, vis_len as u64);
                return Ok(());
            }
        }

        let s0 = self.rope_ops.shift_ops;
        let r0 = self.rope_ops.ops;
        let b0 = self.bits.ops;
        let e0 = self.evaluator.ops;

        self.stats.u_commits += 1;

        let oa = self.cells[pos_id as usize].orig_id;
        let ob = self.cells[neg_id as usize].orig_id;
        let b_solo = tb == Tag10::DupNeg && (self.cells[neg_id as usize].flags & FLAG_DUP_SOLO) != 0;
        let a_iv = std::mem::replace(&mut self.cells[pos_id as usize].iv, DyadicInterval::NONE);
        let b_iv = std::mem::replace(&mut self.cells[neg_id as usize].iv, DyadicInterval::NONE);
        let mut w_ab = std::mem::replace(&mut self.cells[pos_id as usize].wires[0], Rope::Id);
        self.cells[neg_id as usize].wires[0] = Rope::Id;

        let ka = ta.arity();
        let kb = tb.arity();
        let nsocks = ka + kb;
        let mut edge_a: [(PortId, Rope); 4] = [
            (PortId::NONE, Rope::Id),
            (PortId::NONE, Rope::Id),
            (PortId::NONE, Rope::Id),
            (PortId::NONE, Rope::Id),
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
            let w_dead = std::mem::replace(&mut self.cells[pos_id as usize].wires[s + 1], Rope::Id);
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
            let w_dead = std::mem::replace(&mut self.cells[neg_id as usize].wires[s + 1], Rope::Id);
            let mapped = map_internal(m);
            if !mapped.is_sock() {
                let w_ext = self.take_wire(m);
                drop(w_dead);
                edge_a[ka + s] = (mapped, w_ext);
            } else {
                edge_a[ka + s] = (mapped, w_dead);
            }
        }

        self.cells[pos_id as usize].clear_refs();
        self.cells[neg_id as usize].clear_refs();
        if self.reuse_slots {
            self.free_list.push(pos_id);
            self.free_list.push(neg_id);
        }

        let sa = [PortId::sock(0), PortId::sock(1)];
        let sb = [PortId::sock(ka as u32), PortId::sock((ka + 1) as u32)];

        // Stack-allocated pending buffer (ZERO heap allocations per step!)
        let mut pending_buf: [(PortId, PortId, Rope); 12] = [
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
            (PortId::NONE, PortId::NONE, Rope::Id),
        ];
        let mut plen = 0usize;
        macro_rules! push_p {
            ($u:expr, $v:expr, $w:expr) => {{
                pending_buf[plen] = ($u, $v, $w);
                plen += 1;
            }};
        }

        // Fast transparent / structural rules
        if ta == Tag10::EraPos || tb == Tag10::EraNeg {
            self.stats.push_commits += 1;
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
                    DyadicInterval::NONE,
                    None,
                );
                push_p!(PortId::sock((base_sock + j) as u32), PortId::port(e, 0), Rope::Id);
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }
        if ta == Tag10::Lapp && matches!(tb, Tag10::App | Tag10::Frc | Tag10::NfrcNeg) {
            self.stats.push_commits += 1;
            let an = self.alloc(Tag10::App, a_iv, None);
            let cn = self.alloc(tb, b_iv, None);
            push_p!(sa[0], PortId::port(an, 1), Rope::Id);
            push_p!(sa[1], PortId::port(an, 0), Rope::Id);
            push_p!(PortId::port(an, 2), PortId::port(cn, 0), w_ab);
            for j in 0..kb {
                push_p!(sb[j], PortId::port(cn, (1 + j) as u8), Rope::Id);
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }
        if ta == Tag10::Lam && tb == Tag10::Frc {
            self.stats.push_commits += 1;
            let ln = self.alloc(Tag10::Lam, a_iv, None);
            push_p!(PortId::port(ln, 0), sb[0], w_ab);
            push_p!(sa[0], PortId::port(ln, 1), Rope::Id);
            push_p!(sa[1], PortId::port(ln, 2), Rope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }
        if ta == Tag10::NfrcPos && tb == Tag10::NfrcNeg {
            self.stats.push_commits += 1;
            push_p!(sa[0], sb[0], w_ab);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }
        // Sprint 16C Zero-Eval Transparent Demand-Control Rules (100% sound in AG98 even on POL_MIX!)
        if ta == Tag10::Lam && tb == Tag10::NfrcNeg {
            self.stats.push_commits += 1;
            let c0 = self.alloc(Tag10::Lam, a_iv, None);
            let f0 = self.alloc(Tag10::NfrcPos, DyadicInterval::NONE, None);
            let f1 = self.alloc(Tag10::NfrcNeg, DyadicInterval::NONE, None);
            push_p!(PortId::port(c0, 0), sb[0], w_ab);
            push_p!(sa[0], PortId::port(f0, 0), Rope::Id);
            push_p!(sa[1], PortId::port(f1, 0), Rope::Id);
            push_p!(PortId::port(f0, 1), PortId::port(c0, 1), Rope::Id);
            push_p!(PortId::port(f1, 1), PortId::port(c0, 2), Rope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }
        if ta == Tag10::NfrcPos {
            // tb in {App, Frc, DupNeg}; preserves `orig_id` AND `b_solo`!
            self.stats.push_commits += 1;
            let oid = if tb == Tag10::DupNeg { Some(ob) } else { None };
            let c0 = self.alloc_full(tb, b_iv, oid, b_solo);
            push_p!(sa[0], PortId::port(c0, 0), w_ab);
            for j in 0..kb {
                let fj = self.alloc(
                    if tb.aux_pol(j) {
                        Tag10::NfrcPos
                    } else {
                        Tag10::NfrcNeg
                    },
                    DyadicInterval::NONE,
                    None,
                );
                push_p!(PortId::port(fj, 0), sb[j], Rope::Id);
                push_p!(
                    PortId::port(c0, (j + 1) as u8),
                    PortId::port(fj, 1),
                    Rope::Id
                );
            }
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }
        if ta == Tag10::DupPos && matches!(tb, Tag10::Frc | Tag10::NfrcNeg) {
            self.stats.push_commits += 1;
            let c0 = self.alloc(tb, DyadicInterval::NONE, None);
            let c1 = self.alloc(tb, DyadicInterval::NONE, None);
            let f0 = self.alloc(Tag10::DupPos, a_iv, Some(oa));
            push_p!(sa[0], PortId::port(c0, 0), Rope::Id);
            push_p!(sa[1], PortId::port(c1, 0), Rope::Id);
            push_p!(PortId::port(f0, 0), sb[0], w_ab);
            push_p!(PortId::port(c0, 1), PortId::port(f0, 1), Rope::Id);
            push_p!(PortId::port(c1, 1), PortId::port(f0, 2), Rope::Id);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // Zero-Eval `Lam >< App` Beta Fast-Path on `Id` and `POL_MIX` wires!
        // In AG98, `Lam` and `App` are both deleted and neither `ja` nor `jb` appears in any
        // output cell; `Lam` simply clears `all_safe` (`mark_heavy_owned` on `POL_MIX`).
        // Eliminates 100% of wasted `eval_iv` calls on `POL_MIX` beta reductions!
        if ta == Tag10::Lam && tb == Tag10::App && (w_ab.is_id() || w_ab.pol() == PolClass::Mix) {
            #[cfg(debug_assertions)]
            {
                let ja = if w_ab.is_id() {
                    a_iv.clone()
                } else {
                    self.eval_iv(&w_ab, &a_iv, deadline)?
                };
                debug_assert_eq!(
                    self.bits
                        .interval_rel(ja.slot, &ja.bits, b_iv.slot, &b_iv.bits),
                    IntervalRel::Eq,
                    "Beta mismatch: lam({}) >< app({})",
                    ja.slot,
                    b_iv.slot
                );
            }
            self.stats.push_commits += 1;
            self.stats.beta_commits += 1;
            let wa = if w_ab.is_id() {
                Rope::Id
            } else {
                self.rope_ops.mark_heavy_owned(w_ab)
            };
            push_p!(sa[0], sb[0], wa.clone());
            push_p!(sa[1], sb[1], wa);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        // Per-Origin Layer-0 Minimal Rule M Zero-Eval Bypass (Sprint 18E Theorem P0:
        // 100% sound even across POL_MIX wires whenever `orig(a) == orig(b)` is unpolluted!)
        if self.cfg.enable_orig_bypass
            && ta == Tag10::DupPos
            && tb == Tag10::DupNeg
            && oa == ob
            && oa != u32::MAX
            && !self.is_orig_dirty(oa)
        {
            self.stats.push_commits += 1;
            self.stats.dup_ann += 1;
            self.stats.orig_bypass_hits += 1;
            push_p!(sa[0], sb[0], w_ab.clone());
            push_p!(sa[1], sb[1], w_ab);
            self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
            self.charge_ops(s0, r0, b0, e0, 1);
            return Ok(());
        }

        let use_push = self.cfg.rope.enable_fast
            && w_ab.pol() != PolClass::Mix
            && (a_iv.is_none() || a_iv.is_pure_int())
            && (b_iv.is_none() || b_iv.is_pure_int());

        let (mut iv_a_opt, mut iv_b_opt, w_ext_a, w_ext_b, w_inner) = if use_push {
            self.stats.push_commits += 1;
            let (iva, wea, ivb, web, sa_hit) = self.rope_ops.push_polarized_both(
                &w_ab,
                ta.is_transparent(),
                ta.is_dup(),
                ta == Tag10::App,
                ta == Tag10::Lam,
                &a_iv,
                tb.is_transparent(),
                tb.is_dup(),
                tb == Tag10::App,
                tb == Tag10::Lam,
                &b_iv,
            )?;
            self.stats.safe_hit_app += sa_hit;
            if !iva.is_none() && iva.slot > self.stats.max_slot {
                self.stats.max_slot = iva.slot;
            }
            if !ivb.is_none() && ivb.slot > self.stats.max_slot {
                self.stats.max_slot = ivb.slot;
            }
            (Some(iva), Some(ivb), wea, web, Rope::Id)
        } else if w_ab.is_id() {
            // Identity wire with non-integer BitSlp interval(s): ZERO eval_iv calls, ZERO rev calls!
            self.stats.push_commits += 1;
            (Some(a_iv.clone()), Some(b_iv.clone()), Rope::Id, Rope::Id, Rope::Id)
        } else {
            // AG98 Always-Move-Dup One-Sided POL_MIX Transport (Exact Local Gauge Invariance)
            self.stats.eval_commits += 1;
            w_ab = self.rope_ops.mark_heavy_owned(w_ab);
            if tb == Tag10::DupNeg && ta != Tag10::DupPos {
                (Some(a_iv.clone()), None, Rope::Id, w_ab, Rope::Id)
            } else {
                (None, Some(b_iv.clone()), w_ab, Rope::Id, Rope::Id)
            }
        };

        macro_rules! get_a {
            () => {{
                if iv_a_opt.is_none() {
                    iv_a_opt = Some(self.eval_iv(&w_ext_a, &a_iv, deadline)?);
                }
                iv_a_opt.as_ref().unwrap().clone()
            }};
        }

        macro_rules! get_b {
            () => {{
                if iv_b_opt.is_none() {
                    let rw = self.rope_ops.rev(&w_ext_b);
                    iv_b_opt = Some(self.eval_iv(&rw, &b_iv, deadline)?);
                }
                iv_b_opt.as_ref().unwrap().clone()
            }};
        }

        if ta == Tag10::Lam && tb == Tag10::App {
            let ja = get_a!();
            let jb = get_b!();
            let ok = if use_push {
                ja.slot == jb.slot
            } else {
                self.bits
                    .interval_rel(ja.slot, &ja.bits, jb.slot, &jb.bits)
                    == IntervalRel::Eq
            };
            if !ok {
                return Err(format!("Beta mismatch: lam({}) >< app({})", ja.slot, jb.slot));
            }
            self.stats.beta_commits += 1;
            let wa = if use_push {
                self.rope_ops.cat(w_ext_a, w_ext_b)
            } else {
                w_ext_a
            };
            push_p!(sa[0], sb[0], wa.clone());
            push_p!(sa[1], sb[1], wa);
        } else if ta == Tag10::DupPos && tb == Tag10::DupNeg {
            let ja = get_a!();
            let jb = get_b!();
            let rel = if b_solo {
                // 1-Bit `solo` invariant: zero matching `DupPos` exists -> guaranteed disjoint!
                debug_assert!(
                    self.bits
                        .interval_rel(ja.slot, &ja.bits, jb.slot, &jb.bits)
                        != IntervalRel::Eq
                );
                IntervalRel::Lt
            } else if use_push {
                if ja.slot == jb.slot {
                    IntervalRel::Eq
                } else {
                    IntervalRel::Lt
                }
            } else {
                self.bits
                    .interval_rel(ja.slot, &ja.bits, jb.slot, &jb.bits)
            };
            if rel == IntervalRel::Overlap {
                return Err(format!("Illegal overlap DUP><DUP at slot {}", ja.slot));
            }
            if rel == IntervalRel::Eq {
                self.stats.dup_ann += 1;
                let wa = if use_push {
                    self.rope_ops.cat(w_ext_a, w_ext_b)
                } else {
                    w_ext_a
                };
                push_p!(sa[0], sb[0], wa.clone());
                push_p!(sa[1], sb[1], wa);
            } else {
                self.stats.dup_comm += 1;
                // Minimal Rule M propagation: ONLY `dup_comm` marks `oa` & `ob` dirty!
                self.mark_orig_dirty(oa);
                self.mark_orig_dirty(ob);
                // `dup_comm` preserves `b_solo` on the two new `DupNeg` cells!
                let c0 = self.alloc_full(Tag10::DupNeg, jb.clone(), Some(ob), b_solo);
                let c1 = self.alloc_full(Tag10::DupNeg, jb, Some(ob), b_solo);
                let f0 = self.alloc(Tag10::DupPos, ja.clone(), Some(oa));
                let f1 = self.alloc(Tag10::DupPos, ja, Some(oa));
                push_p!(sa[0], PortId::port(c0, 0), w_ext_a.clone());
                push_p!(sa[1], PortId::port(c1, 0), w_ext_a);
                push_p!(PortId::port(f0, 0), sb[0], w_ext_b.clone());
                push_p!(PortId::port(f1, 0), sb[1], w_ext_b);
                for (i, c) in [c0, c1].iter().enumerate() {
                    for (j, f) in [f0, f1].iter().enumerate() {
                        push_p!(
                            PortId::port(*c, (j + 1) as u8),
                            PortId::port(*f, (i + 1) as u8),
                            w_inner.clone()
                        );
                    }
                }
            }
        } else if ta == Tag10::DupPos {
            // `DupPos >< *` creates matching DupPos/DupNeg pairs -> NEVER solo!
            let ja = get_a!();
            let jb_opt = if !tb.is_transparent() {
                let jb = get_b!();
                let ok = if use_push {
                    ja.slot < jb.slot
                } else {
                    self.bits
                        .interval_rel(ja.slot, &ja.bits, jb.slot, &jb.bits)
                        == IntervalRel::Lt
                };
                if !ok {
                    return Err(format!(
                        "Illegal dupPos({}) >< {:?}({})",
                        ja.slot, tb, jb.slot
                    ));
                }
                jb
            } else {
                DyadicInterval::NONE
            };
            let c0 = self.alloc(tb, jb_opt.clone(), None);
            let c1 = self.alloc(tb, jb_opt, None);
            push_p!(sa[0], PortId::port(c0, 0), w_ext_a.clone());
            push_p!(sa[1], PortId::port(c1, 0), w_ext_a);
            for j in 0..kb {
                let fj = self.alloc_full(
                    if tb.aux_pol(j) {
                        Tag10::DupPos
                    } else {
                        Tag10::DupNeg
                    },
                    ja.clone(),
                    Some(oa),
                    false,
                );
                push_p!(PortId::port(fj, 0), sb[j], w_ext_b.clone());
                push_p!(
                    PortId::port(c0, (j + 1) as u8),
                    PortId::port(fj, 1),
                    w_inner.clone()
                );
                push_p!(
                    PortId::port(c1, (j + 1) as u8),
                    PortId::port(fj, 2),
                    w_inner.clone()
                );
            }
        } else if tb == Tag10::DupNeg {
            // Closed-combinator `I` (`lam.1 --Id-- lam.2`) & unused-binder `lam(EraNeg)` fusion (100% AG98 sound!)
            if self.cfg.enable_closed_lam && ta == Tag10::Lam {
                if edge_a[0].0 == PortId::sock(1) && edge_a[0].1.is_id() {
                    let ja_opt = get_a!();
                    self.stats.closed_lam_fusions += 1;
                    let c0 = self.alloc(Tag10::Lam, ja_opt.clone(), None);
                    let c1 = self.alloc(Tag10::Lam, ja_opt, None);
                    push_p!(PortId::port(c0, 0), sb[0], w_ext_b.clone());
                    push_p!(PortId::port(c1, 0), sb[1], w_ext_b);
                    push_p!(PortId::port(c0, 1), PortId::port(c0, 2), Rope::Id);
                    push_p!(PortId::port(c1, 1), PortId::port(c1, 2), Rope::Id);
                    edge_a[0] = (PortId::NONE, Rope::Id);
                    edge_a[1] = (PortId::NONE, Rope::Id);
                    self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
                    self.charge_ops(s0, r0, b0, e0, 1);
                    return Ok(());
                }
                if edge_a[0].0.is_port()
                    && edge_a[0].0.slot == 0
                    && self.cells[edge_a[0].0.node as usize].alive != 0
                    && self.cells[edge_a[0].0.node as usize].tag == Tag10::EraNeg
                {
                    let ja_opt = get_a!();
                    let jb = get_b!();
                    let ok = if use_push {
                        jb.slot < ja_opt.slot
                    } else {
                        self.bits
                            .interval_rel(jb.slot, &jb.bits, ja_opt.slot, &ja_opt.bits)
                            == IntervalRel::Lt
                    };
                    if !ok {
                        return Err(format!(
                            "Illegal {:?}({}) >< dupNeg({})",
                            ta, ja_opt.slot, jb.slot
                        ));
                    }
                    let era_id = edge_a[0].0.node;
                    self.cells[era_id as usize].clear_refs();
                    if self.reuse_slots {
                        self.free_list.push(era_id);
                    }
                    edge_a[0] = (PortId::NONE, Rope::Id);
                    self.stats.closed_lam_fusions += 1;
                    let c0 = self.alloc(Tag10::Lam, ja_opt.clone(), None);
                    let c1 = self.alloc(Tag10::Lam, ja_opt, None);
                    let e0_id = self.alloc(Tag10::EraNeg, DyadicInterval::NONE, None);
                    let e1_id = self.alloc(Tag10::EraNeg, DyadicInterval::NONE, None);
                    // Because `f0 (DupPos)` is fused away with `EraNeg`, zero matching `DupPos` is created,
                    // so `f1` strictly preserves `b_solo`!
                    let f1 = self.alloc_full(Tag10::DupNeg, jb, Some(ob), b_solo);
                    push_p!(PortId::port(c0, 0), sb[0], w_ext_b.clone());
                    push_p!(PortId::port(c1, 0), sb[1], w_ext_b);
                    push_p!(PortId::port(c0, 1), PortId::port(e0_id, 0), Rope::Id);
                    push_p!(PortId::port(c1, 1), PortId::port(e1_id, 0), Rope::Id);
                    push_p!(sa[1], PortId::port(f1, 0), w_ext_a);
                    push_p!(PortId::port(f1, 1), PortId::port(c0, 2), w_inner.clone());
                    push_p!(PortId::port(f1, 2), PortId::port(c1, 2), w_inner);
                    self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
                    self.charge_ops(s0, r0, b0, e0, 1);
                    return Ok(());
                }
            }
            let jb = get_b!();
            let ja_opt = if !ta.is_transparent() {
                let ja = get_a!();
                let ok = if use_push {
                    jb.slot < ja.slot
                } else {
                    self.bits
                        .interval_rel(jb.slot, &jb.bits, ja.slot, &ja.bits)
                        == IntervalRel::Lt
                };
                if !ok {
                    return Err(format!(
                        "Illegal {:?}({}) >< dupNeg({})",
                        ta, ja.slot, jb.slot
                    ));
                }
                ja
            } else {
                DyadicInterval::NONE
            };
            let c0 = self.alloc(ta, ja_opt.clone(), None);
            let c1 = self.alloc(ta, ja_opt, None);
            push_p!(PortId::port(c0, 0), sb[0], w_ext_b.clone());
            push_p!(PortId::port(c1, 0), sb[1], w_ext_b);
            // `solo` preserved ONLY on `Lapp >< DupNeg`; cleared on `Lam >< DupNeg`!
            let child_solo = b_solo && ta == Tag10::Lapp;
            for j in 0..ka {
                let fj = self.alloc_full(
                    if ta.aux_pol(j) {
                        Tag10::DupPos
                    } else {
                        Tag10::DupNeg
                    },
                    jb.clone(),
                    Some(ob),
                    child_solo,
                );
                push_p!(sa[j], PortId::port(fj, 0), w_ext_a.clone());
                push_p!(
                    PortId::port(fj, 1),
                    PortId::port(c0, (j + 1) as u8),
                    w_inner.clone()
                );
                push_p!(
                    PortId::port(fj, 2),
                    PortId::port(c1, (j + 1) as u8),
                    w_inner.clone()
                );
            }
        } else {
            return Err(format!("Unhandled pair {:?} >< {:?}", ta, tb));
        }

        self.resolve_and_link(nsocks, &mut edge_a, &mut pending_buf[..plen]);
        self.charge_ops(s0, r0, b0, e0, 1);
        Ok(())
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
    fn get_mate_port_only(&self, p: PortId) -> PortId {
        if p.is_pin == 1 {
            self.pin_mate
        } else {
            self.cells[p.node as usize].mates[p.slot as usize]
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
        if self.cfg.enable_eager_era {
            if self.cfg.enable_dead_app
                && out_m.is_port()
                && out_m.slot == 0
                && self.cells[out_m.node as usize].tag == Tag10::EraNeg
            {
                self.era_queue.push_back(EraTask::DeadApp(nid, out_m.node));
            }
            if fn_m.is_port()
                && fn_m.slot == 0
                && self.cells[fn_m.node as usize].tag == Tag10::EraPos
            {
                self.era_queue.push_back(EraTask::Pair(fn_m.node, nid));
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

    /// Bring `start_ep` into WHNF (call-by-need, ABA-safe). Returns `Ok(true)` if WHNF reached,
    /// `Ok(false)` if step cap or timeout reached, or `Err("HYBRID_ESCAPE")` on `POL_MIX` BitNode thrash.
    fn whnf_port(
        &mut self,
        start_ep: PortId,
        start_gen: u32,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
        whnf_stack: &mut Vec<(bool, PortId, u32, u32, u32)>,
    ) -> Result<bool, String> {
        if self.cfg.enable_eager_era && !self.era_queue.is_empty() {
            if !self.drain_era(steps, max_steps, deadline)? {
                return Ok(false);
            }
        }
        whnf_stack.clear();
        whnf_stack.push((false, start_ep, start_gen, 0, 0));

        while let Some((is_after, ep, eg, child_id, child_gen)) = whnf_stack.pop() {
            if self.cfg.enable_eager_era && !self.era_queue.is_empty() {
                if !self.drain_era(steps, max_steps, deadline)? {
                    return Ok(false);
                }
            }
            if *steps >= max_steps {
                self.stats.halted = false;
                return Ok(false);
            }
            if (*steps & 1023) == 0 {
                if self.cfg.enable_hybrid_escape
                    && self.bits.allocated >= 25_000
                    && self.bits.allocated.saturating_mul(2) >= self.stats.u_commits
                {
                    return Err("HYBRID_ESCAPE".into());
                }
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        self.stats.timed_out = true;
                        return Ok(false);
                    }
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

            if !is_after {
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
                    (Tag10::ClosedBox, 0) => {
                        if ep.is_pin == 1 || ep.slot != 0 {
                            self.unbox(nid);
                            whnf_stack.push((false, ep, eg, 0, 0));
                        }
                    }
                    (Tag10::Lapp, 0) => {
                        self.force_lapp_in_place(nid);
                        whnf_stack.push((false, ep, eg, 0, 0));
                    }
                    (Tag10::App, 2) => {
                        let fn_ep = PortId::port(nid, 0);
                        let fm = self.get_mate_port_only(fn_ep);
                        if fm.is_port() && fm.slot == 0 {
                            let ft = self.cells[fm.node as usize].tag;
                            if ft == Tag10::Lapp {
                                self.force_lapp_in_place(fm.node);
                                whnf_stack.push((true, ep, eg, nid, ngen));
                                whnf_stack.push((false, fn_ep, ngen, 0, 0));
                            } else {
                                do_step!(fm.node, nid);
                                whnf_stack.push((false, ep, eg, 0, 0));
                            }
                        } else if fm.is_port()
                            && matches!(
                                (self.cells[fm.node as usize].tag, fm.slot),
                                (Tag10::App, 2) | (Tag10::DupNeg, 1 | 2)
                            )
                        {
                            whnf_stack.push((true, ep, eg, nid, ngen));
                            whnf_stack.push((false, fn_ep, ngen, 0, 0));
                        }
                    }
                    (Tag10::DupNeg, 1 | 2) => {
                        let p_ep = PortId::port(nid, 0);
                        let dm = self.get_mate_port_only(p_ep);
                        if dm.is_port() && dm.slot == 0 {
                            let dt = self.cells[dm.node as usize].tag;
                            if dt == Tag10::Lapp {
                                self.force_lapp_in_place(dm.node);
                                whnf_stack.push((true, ep, eg, nid, ngen));
                                whnf_stack.push((false, p_ep, ngen, 0, 0));
                            } else {
                                do_step!(dm.node, nid);
                                whnf_stack.push((false, ep, eg, 0, 0));
                            }
                        } else if dm.is_port()
                            && matches!(
                                (self.cells[dm.node as usize].tag, dm.slot),
                                (Tag10::App, 2) | (Tag10::DupNeg, 1 | 2)
                            )
                        {
                            whnf_stack.push((true, ep, eg, nid, ngen));
                            whnf_stack.push((false, p_ep, ngen, 0, 0));
                        }
                    }
                    (Tag10::DupPos | Tag10::EraPos, 0) => {
                        if ep.is_port() && ep.slot == 0 {
                            do_step!(nid, ep.node);
                        }
                    }
                    (Tag10::Lam, 0 | 1) => {}
                    _ => {}
                }
            } else {
                if !self.is_live_gen(ep, eg) {
                    continue;
                }
                if self.cells[child_id as usize].alive == 0
                    || self.cell_gen[child_id as usize] != child_gen
                {
                    whnf_stack.push((false, ep, eg, 0, 0));
                    continue;
                }
                let c_ep = PortId::port(child_id, 0);
                let cm = self.get_mate_port_only(c_ep);
                if cm.is_port() && cm.slot == 0 {
                    let ct = self.cells[cm.node as usize].tag;
                    if ct == Tag10::Lapp {
                        self.force_lapp_in_place(cm.node);
                        whnf_stack.push((true, ep, eg, child_id, child_gen));
                        whnf_stack.push((false, c_ep, child_gen, 0, 0));
                    } else {
                        do_step!(cm.node, child_id);
                        whnf_stack.push((false, ep, eg, 0, 0));
                    }
                }
            }
        }
        Ok(true)
    }

    /// Context-guided readback-driven DemandWalk for Layer 1 (`GCSafeRope` + `K=8/16`):
    /// reduces ONLY live reachable branches to Strong beta-NF (NEVER enters dead `DupPos` branches!)
    /// and simultaneously builds the exact de Bruijn `TermArena` normal form!
    pub fn run_and_readback_demand_walk(
        &mut self,
        max_steps: u64,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<Option<(TermArena, TermId)>, String> {
        type ReadCtx = Vec<(DyadicInterval, Vec<u8>)>;

        fn ctx_eq(bits: &mut LocalBitOps, a: &ReadCtx, b: &ReadCtx) -> bool {
            if a.len() != b.len() {
                return false;
            }
            for ((iva, sa), (ivb, sb)) in a.iter().zip(b.iter()) {
                if sa != sb
                    || bits.interval_rel(iva.slot, &iva.bits, ivb.slot, &ivb.bits) != IntervalRel::Eq
                {
                    return false;
                }
            }
            true
        }

        fn transport_ctx_in_place(
            eval: &mut FixedCacheRopeEval,
            bits: &mut LocalBitOps,
            ctx: &mut ReadCtx,
            w: &Rope,
            deadline: Option<Instant>,
        ) -> Result<(), String> {
            if ctx.is_empty() || w.is_id() {
                return Ok(());
            }
            for entry in ctx.iter_mut() {
                entry.0 = eval.eval_interval_dl(bits, w, &entry.0, deadline)?;
            }
            for i in 1..ctx.len() {
                let mut j = i;
                while j > 0
                    && bits.interval_rel(
                        ctx[j].0.slot,
                        &ctx[j].0.bits,
                        ctx[j - 1].0.slot,
                        &ctx[j - 1].0.bits,
                    ) == IntervalRel::Lt
                {
                    ctx.swap(j, j - 1);
                    j -= 1;
                }
            }
            Ok(())
        }

        fn filter_lt(bits: &mut LocalBitOps, ctx: &ReadCtx, iv: &DyadicInterval) -> ReadCtx {
            let mut out = Vec::new();
            for (k, v) in ctx {
                if bits.interval_rel(k.slot, &k.bits, iv.slot, &iv.bits) == IntervalRel::Lt {
                    out.push((k.clone(), v.clone()));
                }
            }
            out
        }

        let mut arena = TermArena::new();
        enum Frame {
            Enter(PortId, u32, ReadCtx),
            ExitLam(u32),
            BuildApp(u32),
        }
        let mut env: Vec<(u32, ReadCtx)> = Vec::new();
        let mut stack: Vec<Frame> = vec![Frame::Enter(PortId::PIN, 0, Vec::new())];
        let mut results: Vec<TermId> = Vec::new();
        let mut whnf_stack: Vec<(bool, PortId, u32, u32, u32)> = Vec::with_capacity(64);
        let mut steps = 0u64;
        let mut rem = fuel;
        let track_pins = self.cfg.enable_safe_eta;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::ExitLam(nid) => {
                    if track_pins {
                        self.unpin_rb(nid);
                    }
                    env.pop();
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
                        return Err("Layer1 demand-walk readback fuel exhausted".into());
                    }
                    rem -= 1;
                    if !self.whnf_port(ep, eg, &mut steps, max_steps, deadline, &mut whnf_stack)? {
                        self.finalize_stats();
                        return Ok(None);
                    }
                    let (nxt, w_ref): (PortId, &Rope) = if ep.is_pin == 1 {
                        (self.pin_mate, &self.pin_wire)
                    } else {
                        let c = &self.cells[ep.node as usize];
                        (c.mates[ep.slot as usize], &c.wires[ep.slot as usize])
                    };
                    if !nxt.is_port() {
                        return Err(format!("Layer1 demand-walk hit non-port {:?}", nxt));
                    }
                    if let Err(e) =
                        transport_ctx_in_place(&mut self.evaluator, &mut self.bits, &mut ctx, w_ref, deadline)
                    {
                        if self.evaluator.timed_out || e == "TIMEOUT" {
                            self.stats.timed_out = true;
                            self.finalize_stats();
                            return Ok(None);
                        }
                        return Err(e);
                    }
                    let nid = nxt.node;
                    let ng = self.cell_gen[nid as usize];
                    let slot = nxt.slot;
                    let tag = self.cells[nid as usize].tag;
                    let c_iv = self.cells[nid as usize].iv.clone();
                    match (tag, slot) {
                        (Tag10::Lam, 0) => {
                            if track_pins {
                                self.pin_rb(nid);
                            }
                            let fk = filter_lt(&mut self.bits, &ctx, &c_iv);
                            env.push((nid, fk));
                            stack.push(Frame::ExitLam(nid));
                            ep = PortId::port(nid, 2);
                            eg = ng;
                        }
                        (Tag10::Lam, 1) => {
                            let fk = filter_lt(&mut self.bits, &ctx, &c_iv);
                            let mut found = None;
                            for (rev_i, (bnid, bctx)) in env.iter().rev().enumerate() {
                                if *bnid == nid && ctx_eq(&mut self.bits, bctx, &fk) {
                                    found = Some(rev_i as u32);
                                    break;
                                }
                            }
                            let db = found.ok_or_else(|| {
                                format!("Unbound lam {} in Layer1 demand-walk", nid)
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
                            let mut inserted = false;
                            let mut pos = ctx.len();
                            for i in 0..ctx.len() {
                                match self.bits.interval_rel(
                                    c_iv.slot,
                                    &c_iv.bits,
                                    ctx[i].0.slot,
                                    &ctx[i].0.bits,
                                ) {
                                    IntervalRel::Eq => {
                                        ctx[i].1.push(slot);
                                        inserted = true;
                                        break;
                                    }
                                    IntervalRel::Lt => {
                                        pos = i;
                                        break;
                                    }
                                    _ => {}
                                }
                            }
                            if !inserted {
                                ctx.insert(pos, (c_iv, vec![slot]));
                            }
                            ep = PortId::port(nid, 0);
                            eg = ng;
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let mut found = None;
                            for i in 0..ctx.len() {
                                if self.bits.interval_rel(
                                    c_iv.slot,
                                    &c_iv.bits,
                                    ctx[i].0.slot,
                                    &ctx[i].0.bits,
                                ) == IntervalRel::Eq
                                {
                                    found = Some(i);
                                    break;
                                }
                            }
                            let i = found.ok_or_else(|| {
                                format!("Missing dup context at slot {} in Layer1 demand-walk", c_iv.slot)
                            })?;
                            let branch = ctx[i].1.pop().unwrap();
                            if ctx[i].1.is_empty() {
                                ctx.remove(i);
                            }
                            ep = PortId::port(nid, branch);
                            eg = ng;
                        }
                        (t, s) => {
                            return Err(format!("Layer1 demand-walk stuck at {:?} slot {}", t, s));
                        }
                    }
                },
            }
        }
        self.stats.halted = true;
        self.finalize_stats();
        Ok(Some((arena, results.pop().unwrap())))
    }

    pub fn run_demand_walk(
        &mut self,
        max_steps: u64,
        deadline: Option<Instant>,
    ) -> Result<(), String> {
        let _ = self.run_and_readback_demand_walk(max_steps, 5_000_000, deadline)?;
        Ok(())
    }

    pub fn run(&mut self, max_steps: u64, deadline: Option<Instant>) -> Result<(), String> {
        if self.cfg.schedule == Schedule::DemandWalk {
            return self.run_demand_walk(max_steps, deadline);
        }
        let mut steps = 0u64;
        if self.cfg.enable_safe_eta {
            steps += self.drain_eta(max_steps - steps);
        }
        while steps < max_steps {
            if self.cfg.enable_eager_era && !self.era_queue.is_empty() {
                if !self.drain_era(&mut steps, max_steps, deadline)? {
                    self.finalize_stats();
                    return Ok(());
                }
                if steps >= max_steps {
                    break;
                }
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
            if !self.era_queue.is_empty() {
                self.stats.halted = false;
            } else if let Some(p) = self.pop_active() {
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
        self.stats.safe_cancel_violations = self.rope_ops.safe_cancel_violations;
        self.stats.branch_b_guard_blocks = self.rope_ops.branch_b_guard_blocks;
        self.stats.headon_nontight_guard_blocks = self.rope_ops.headon_nontight_guard_blocks;
        self.stats.avl_rotations = self.rope_ops.avl_rotations;
        self.stats.single_owner_rotations = self.rope_ops.single_owner_rotations;
        self.stats.shared_split_blocks = self.rope_ops.shared_split_blocks;
        self.stats.mirror_cancels = self.rope_ops.mirror_cancels;
        self.stats.rev_weak_hits = self.rope_ops.rev_weak_hits;
        self.stats.live_cells_end = self.cells.iter().filter(|c| c.alive != 0).count();
        self.stats.total_alloc_ropes = self.rope_ops.allocated;
        self.stats.total_alloc_bits = self.bits.allocated;
        self.stats.a3p_evals = self.evaluator.total_evals;
        self.stats.a3p_calls = self.evaluator.total_calls;
        self.stats.a3p_hits = self.evaluator.total_hits;
        self.stats.a3p_skips = self.evaluator.total_skips;
        self.stats.cache_evictions = self.evaluator.cache_evictions;
        self.stats.max_bit_len = self.evaluator.max_bit_len;
    }

    /// Iterative compressed Layer-1 readback (keeps dyadic intervals in compressed BitNode form!).
    pub fn readback(
        &mut self,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<(TermArena, TermId), String> {
        type ReadCtx = Vec<(DyadicInterval, Vec<u8>)>;

        fn ctx_eq(bits: &mut LocalBitOps, a: &ReadCtx, b: &ReadCtx) -> bool {
            if a.len() != b.len() {
                return false;
            }
            for ((iva, sa), (ivb, sb)) in a.iter().zip(b.iter()) {
                if sa != sb
                    || bits.interval_rel(iva.slot, &iva.bits, ivb.slot, &ivb.bits) != IntervalRel::Eq
                {
                    return false;
                }
            }
            true
        }

        fn transport_ctx_in_place(
            eval: &mut FixedCacheRopeEval,
            bits: &mut LocalBitOps,
            ctx: &mut ReadCtx,
            w: &Rope,
            deadline: Option<Instant>,
        ) -> Result<(), String> {
            if ctx.is_empty() || w.is_id() {
                return Ok(());
            }
            for entry in ctx.iter_mut() {
                entry.0 = eval.eval_interval_dl(bits, w, &entry.0, deadline)?;
            }
            for i in 1..ctx.len() {
                let mut j = i;
                while j > 0
                    && bits.interval_rel(
                        ctx[j].0.slot,
                        &ctx[j].0.bits,
                        ctx[j - 1].0.slot,
                        &ctx[j - 1].0.bits,
                    ) == IntervalRel::Lt
                {
                    ctx.swap(j, j - 1);
                    j -= 1;
                }
            }
            Ok(())
        }

        fn filter_lt(bits: &mut LocalBitOps, ctx: &ReadCtx, iv: &DyadicInterval) -> ReadCtx {
            let mut out = Vec::new();
            for (k, v) in ctx {
                if bits.interval_rel(k.slot, &k.bits, iv.slot, &iv.bits) == IntervalRel::Lt {
                    out.push((k.clone(), v.clone()));
                }
            }
            out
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
                        return Err("Layer1 readback fuel exhausted".into());
                    }
                    if let Some(dl) = deadline {
                        if (rem & 4095) == 0 && Instant::now() >= dl {
                            return Err("TIMEOUT".into());
                        }
                    }
                    rem -= 1;
                    let nxt: PortId = if ep.is_pin == 1 {
                        self.pin_mate
                    } else {
                        self.cells[ep.node as usize].mates[ep.slot as usize]
                    };
                    if !nxt.is_port() {
                        return Err(format!("Layer1 readback hit non-port {:?}", nxt));
                    }
                    if self.cells[nxt.node as usize].tag == Tag10::ClosedBox && nxt.slot == 0 {
                        self.unbox(nxt.node);
                        continue;
                    }
                    let w_ref: &Rope = if ep.is_pin == 1 {
                        &self.pin_wire
                    } else {
                        &self.cells[ep.node as usize].wires[ep.slot as usize]
                    };
                    transport_ctx_in_place(
                        &mut self.evaluator,
                        &mut self.bits,
                        &mut ctx,
                        w_ref,
                        deadline,
                    )?;
                    let nid = nxt.node;
                    let slot = nxt.slot;
                    let tag = self.cells[nid as usize].tag;
                    let c_iv = self.cells[nid as usize].iv.clone();
                    match (tag, slot) {
                        (Tag10::NfrcPos | Tag10::NfrcNeg | Tag10::Frc, s) => {
                            ep = PortId::port(nid, if s == 0 { 1 } else { 0 });
                        }
                        (Tag10::Lam, 0) => {
                            let fk = filter_lt(&mut self.bits, &ctx, &c_iv);
                            env.push((nid, fk));
                            stack.push(Frame::ExitLam);
                            ep = PortId::port(nid, 2);
                        }
                        (Tag10::Lam, 1) => {
                            let fk = filter_lt(&mut self.bits, &ctx, &c_iv);
                            let mut found = None;
                            for (rev_i, (bnid, bctx)) in env.iter().rev().enumerate() {
                                if *bnid == nid && ctx_eq(&mut self.bits, bctx, &fk) {
                                    found = Some(rev_i as u32);
                                    break;
                                }
                            }
                            let db = found.ok_or_else(|| {
                                format!("Unbound lam {} in Layer1 readback", nid)
                            })?;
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
                            let mut inserted = false;
                            let mut pos = ctx.len();
                            for i in 0..ctx.len() {
                                match self.bits.interval_rel(
                                    c_iv.slot,
                                    &c_iv.bits,
                                    ctx[i].0.slot,
                                    &ctx[i].0.bits,
                                ) {
                                    IntervalRel::Eq => {
                                        ctx[i].1.push(slot);
                                        inserted = true;
                                        break;
                                    }
                                    IntervalRel::Lt => {
                                        pos = i;
                                        break;
                                    }
                                    _ => {}
                                }
                            }
                            if !inserted {
                                ctx.insert(pos, (c_iv, vec![slot]));
                            }
                            ep = PortId::port(nid, 0);
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let mut found = None;
                            for i in 0..ctx.len() {
                                if self.bits.interval_rel(
                                    c_iv.slot,
                                    &c_iv.bits,
                                    ctx[i].0.slot,
                                    &ctx[i].0.bits,
                                ) == IntervalRel::Eq
                                {
                                    found = Some(i);
                                    break;
                                }
                            }
                            let i = found.ok_or_else(|| {
                                format!("Missing dup context at slot {} in Layer1 readback", c_iv.slot)
                            })?;
                            let branch = ctx[i].1.pop().unwrap();
                            if ctx[i].1.is_empty() {
                                ctx.remove(i);
                            }
                            ep = PortId::port(nid, branch);
                        }
                        (t, s) => {
                            return Err(format!("Layer1 readback stuck at {:?} slot {}", t, s));
                        }
                    }
                },
            }
        }
        Ok((arena, results.pop().unwrap()))
    }
}

/// Unified 3-Layer Driver: runs Layer-0 zero-BK fast-start (when enabled & `!enable_safe_eta`),
/// seamlessly falling back to Layer 1 (`GCSafeRope` + K=8/K=16 inline cache) on exact first
/// `orig(a) != orig(b)`, with optional readback.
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
    let boxable_owned = if cfg.enable_closed_box {
        Some(arena.compute_boxable_lams(root, cfg.closed_nf_only))
    } else {
        None
    };
    let boxable = boxable_owned.as_deref();

    if cfg.enable_orig_fast_start && !cfg.enable_safe_eta {
        let l0_opts = Layer0Opts {
            enable_eager_era: cfg.enable_eager_era,
            enable_solo: cfg.enable_solo,
            enable_dead_app: cfg.enable_dead_app,
            enable_closed_lam: cfg.enable_closed_lam,
            enable_closed_box: cfg.enable_closed_box,
            max_dyn_clone: cfg.max_dyn_clone,
        };
        let mut l0 = Layer0Net::new_with_opts(cfg.schedule, l0_opts);
        l0.compile_term(arena, root, placement, root_demand, boxable);
        let l0_rb_direct = if cfg.schedule == Schedule::DemandWalk {
            l0.run_and_readback_demand_walk(max_steps, 5_000_000, deadline)?
        } else {
            l0.run(max_steps, deadline);
            None
        };

        if !l0.hit_first_dup_comm {
            let mut stats = RunStats::default();
            stats.layer0_used = true;
            stats.layer0_completed = l0.halted;
            stats.u_commits = l0.u_commits;
            stats.beta_commits = l0.beta_commits;
            stats.dup_ann = l0.dup_ann;
            stats.box_dups = l0.box_dups;
            stats.box_eras = l0.box_eras;
            stats.box_unboxes = l0.box_unboxes;
            stats.dyn_clones = l0.dyn_clones;
            stats.solo_shortcuts = l0.solo_shortcuts;
            stats.dead_app_eras = l0.dead_app_eras;
            stats.push_commits = l0.u_commits;
            stats.strict_ram_ops = l0.ops;
            stats.halted = l0.halted;
            stats.timed_out = l0.timed_out;
            stats.live_cells_end = l0.cells.iter().filter(|c| c.alive != 0).count();

            let rb = if do_readback && l0.halted {
                if let Some(v) = l0_rb_direct {
                    Some(v)
                } else {
                    match l0.readback(5_000_000, deadline) {
                        Ok(v) => Some(v),
                        Err(e) if e == "TIMEOUT" => {
                            stats.timed_out = true;
                            stats.halted = false;
                            None
                        }
                        Err(e) => return Err(e),
                    }
                }
            } else {
                None
            };
            stats.wall_ns = t0.elapsed().as_nanos() as u64;
            return Ok((stats, rb));
        }

        // Exact self-certifying handoff on first `orig(a) != orig(b)` -> Layer 1!
        let spec_u = l0.u_commits;
        let spec_ops = l0.ops;
        drop(l0);

        let mut net = Proto61Net::new(cfg.clone());
        net.stats.layer0_used = true;
        net.stats.layer0_fallback = true;
        net.stats.layer0_speculative_u = spec_u;
        net.stats.strict_ram_ops += spec_ops;
        net.compile_term(arena, root, placement, root_demand, boxable);
        let rb = if cfg.schedule == Schedule::DemandWalk {
            match net.run_and_readback_demand_walk(max_steps, 5_000_000, deadline) {
                Ok(r) => {
                    if do_readback { r } else { None }
                }
                Err(ref e) if e == "HYBRID_ESCAPE" => {
                    drop(net);
                    let mut esc_cfg = cfg.clone();
                    esc_cfg.schedule = Schedule::DemandPrio;
                    let mut net2 = Proto61Net::new(esc_cfg);
                    net2.stats.layer0_used = true;
                    net2.stats.layer0_fallback = true;
                    net2.stats.layer0_speculative_u = spec_u;
                    net2.stats.hybrid_escaped = true;
                    net2.compile_term(arena, root, Placement::AllLapp, RootDemand::Nfrc, boxable);
                    net2.run(max_steps, deadline)?;
                    let rb2 = if do_readback && net2.stats.halted {
                        match net2.readback(5_000_000, deadline) {
                            Ok(v) => Some(v),
                            Err(e) if e == "TIMEOUT" => {
                                net2.stats.timed_out = true;
                                net2.stats.halted = false;
                                None
                            }
                            Err(e) => return Err(e),
                        }
                    } else {
                        None
                    };
                    net2.stats.wall_ns = t0.elapsed().as_nanos() as u64;
                    return Ok((net2.stats, rb2));
                }
                Err(e) => return Err(e),
            }
        } else {
            net.run(max_steps, deadline)?;
            if do_readback && net.stats.halted {
                match net.readback(5_000_000, deadline) {
                    Ok(v) => Some(v),
                    Err(e) if e == "TIMEOUT" => {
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
        return Ok((net.stats, rb));
    }

    let is_dw = cfg.schedule == Schedule::DemandWalk;
    let mut net = Proto61Net::new(cfg.clone());
    net.compile_term(arena, root, placement, root_demand, boxable);
    let rb = if is_dw {
        match net.run_and_readback_demand_walk(max_steps, 5_000_000, deadline) {
            Ok(r) => {
                if do_readback { r } else { None }
            }
            Err(ref e) if e == "HYBRID_ESCAPE" => {
                drop(net);
                let mut esc_cfg = cfg;
                esc_cfg.schedule = Schedule::DemandPrio;
                let mut net2 = Proto61Net::new(esc_cfg);
                net2.stats.hybrid_escaped = true;
                net2.compile_term(arena, root, Placement::AllLapp, RootDemand::Nfrc, boxable);
                net2.run(max_steps, deadline)?;
                let rb2 = if do_readback && net2.stats.halted {
                    match net2.readback(5_000_000, deadline) {
                        Ok(v) => Some(v),
                        Err(e) if e == "TIMEOUT" => {
                            net2.stats.timed_out = true;
                            net2.stats.halted = false;
                            None
                        }
                        Err(e) => return Err(e),
                    }
                } else {
                    None
                };
                net2.stats.wall_ns = t0.elapsed().as_nanos() as u64;
                return Ok((net2.stats, rb2));
            }
            Err(e) => return Err(e),
        }
    } else {
        net.run(max_steps, deadline)?;
        if do_readback && net.stats.halted {
            match net.readback(5_000_000, deadline) {
                Ok(v) => Some(v),
                Err(e) if e == "TIMEOUT" => {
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
    Ok((net.stats, rb))
}
