//! Layer 0 (Theorem D1): Zero-Bookkeeping Fast-Start S8S10 Engine (`OriginTagZeroBKNet`)
//! + Sprint 17E Accelerators (`ClosedBox` / `ClosedNFBox`, bounded `DynClone`, `EagerEra`,
//! 1-bit `solo` `dupNeg`-`eraNeg` O(1) shortcut, and `DeadAppEra`).
//!
//! Flat `Vec<Layer0Cell>` arena (EXACTLY 32 bytes/cell = 0.5 cache lines, ZERO struct bloat!),
//! ZERO ropes, ZERO ShiftOps, ZERO Bit-SLPs, ZERO HashMaps per interaction step.
//! - `dupPos >< dupNeg` with `orig(a) == orig(b)` -> instant O(1) `dup_ann`.
//! - `dupPos >< dupNeg` with `orig(a) != orig(b)` -> instant self-certifying halt
//!   (`hit_first_dup_comm = true`) for handoff to Layer 1 (`GCSafeRope`).

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

use crate::term::{TermArena, TermId, TermNode};

#[repr(u8)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Tag10 {
    Lam = 0,
    App = 1,
    Lapp = 2,
    Frc = 3,
    NfrcNeg = 4,
    NfrcPos = 5,
    EraNeg = 6,
    EraPos = 7,
    DupNeg = 8,
    DupPos = 9,
    ClosedBox = 10,
}

impl Tag10 {
    #[inline]
    pub const fn is_pos(self) -> bool {
        matches!(
            self,
            Tag10::Lam
                | Tag10::Lapp
                | Tag10::NfrcPos
                | Tag10::EraPos
                | Tag10::DupPos
                | Tag10::ClosedBox
        )
    }

    #[inline]
    pub const fn is_transparent(self) -> bool {
        matches!(
            self,
            Tag10::EraPos | Tag10::EraNeg | Tag10::Frc | Tag10::NfrcPos | Tag10::NfrcNeg
        )
    }

    #[inline]
    pub const fn is_dup(self) -> bool {
        matches!(self, Tag10::DupPos | Tag10::DupNeg)
    }

    #[inline]
    pub const fn arity(self) -> usize {
        match self {
            Tag10::Lam | Tag10::App | Tag10::Lapp | Tag10::DupPos | Tag10::DupNeg => 2,
            Tag10::Frc | Tag10::NfrcPos | Tag10::NfrcNeg => 1,
            Tag10::EraPos | Tag10::EraNeg | Tag10::ClosedBox => 0,
        }
    }

    /// Polarity of auxiliary port `j` (`0` = slot 1, `1` = slot 2): true = POS, false = NEG.
    #[inline]
    pub const fn aux_pol(self, j: usize) -> bool {
        match (self, j) {
            (Tag10::Lam, 0) => true,
            (Tag10::Lam, 1) => false,
            (Tag10::App, 0) => false,
            (Tag10::App, 1) => true,
            (Tag10::Lapp, 0) => false,
            (Tag10::Lapp, 1) => false,
            (Tag10::Frc, 0) => true,
            (Tag10::NfrcNeg, 0) => true,
            (Tag10::NfrcPos, 0) => false,
            (Tag10::DupNeg, 0) | (Tag10::DupNeg, 1) => true,
            (Tag10::DupPos, 0) | (Tag10::DupPos, 1) => false,
            _ => false,
        }
    }
}

/// 8-byte port endpoint: fits in a single 64-bit register.
/// `is_pin == 0`: cell port `(node, slot)`
/// `is_pin == 1`: root interface pin
/// `is_pin == 2`: temporary contraction socket (`node` = 0..4)
/// `node == u32::MAX`: NONE
#[repr(C)]
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct PortId {
    pub node: u32,
    pub slot: u8,
    pub is_pin: u8,
    pub _pad: [u8; 2],
}

impl PortId {
    pub const NONE: Self = Self {
        node: u32::MAX,
        slot: 0xFF,
        is_pin: 0,
        _pad: [0; 2],
    };

    pub const PIN: Self = Self {
        node: 0,
        slot: 0,
        is_pin: 1,
        _pad: [0; 2],
    };

    #[inline]
    pub const fn port(node: u32, slot: u8) -> Self {
        Self {
            node,
            slot,
            is_pin: 0,
            _pad: [0; 2],
        }
    }

    #[inline]
    pub const fn sock(idx: u32) -> Self {
        Self {
            node: idx,
            slot: 0,
            is_pin: 2,
            _pad: [0; 2],
        }
    }

    #[inline]
    pub const fn is_port(self) -> bool {
        self.is_pin == 0 && self.node != u32::MAX
    }

    #[inline]
    pub const fn is_sock(self) -> bool {
        self.is_pin == 2
    }
}

/// Exact 1-bit `solo` flag (`True` iff ZERO matching `DupPos` exists anywhere in the net).
pub const FLAG_DUP_SOLO: u8 = 1 << 1;

/// Layer-0 Zero-BK cell — EXACTLY 32 bytes (0.5 L1 cache lines!).
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Layer0Cell {
    pub mates: [PortId; 3], // offset  0 (24B)
    pub orig_id: u32,       // offset 24 ( 4B) — orig_id for Dup±; TermId.0 for ClosedBox; u32::MAX otherwise
    pub tag: Tag10,         // offset 28 ( 1B)
    pub alive: u8,          // offset 29 ( 1B)
    pub flags: u8,          // offset 30 ( 1B) — bit 1 = FLAG_DUP_SOLO
    pub _pad: u8,           // offset 31 ( 1B)
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Placement {
    AllLapp,
    AllApp,
    Alt,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum RootDemand {
    Nfrc,
    Frc,
    None,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Schedule {
    Fifo,
    Lifo,
    MinId,
    DemandPrio,
    DemandWalk,
}

#[derive(Copy, Clone, Debug)]
pub enum EraTask {
    Pair(u32, u32),
    Solo(u32, u8, u32),
    DeadApp(u32, u32),
}

#[derive(Copy, Clone, Debug)]
pub struct Layer0Opts {
    pub enable_eager_era: bool,
    pub enable_solo: bool,
    pub enable_dead_app: bool,
    pub enable_closed_lam: bool,
    pub enable_closed_box: bool,
    pub max_dyn_clone: usize,
}

impl Default for Layer0Opts {
    fn default() -> Self {
        Self {
            enable_eager_era: false,
            enable_solo: false,
            enable_dead_app: false,
            enable_closed_lam: false,
            enable_closed_box: false,
            max_dyn_clone: 0,
        }
    }
}

pub struct Layer0Net<'a> {
    pub cells: Vec<Layer0Cell>,
    cell_gen: Vec<u32>,
    next_gen: u32,
    free_list: Vec<u32>,
    pub pin_mate: PortId,
    next_orig: u32,
    reuse_slots: bool,

    // ClosedBox / DynClone state
    src_arena: Option<&'a TermArena>,
    boxable: Option<&'a [bool]>,
    placement: Placement,
    bfs_vis: Vec<u32>,
    bfs_stamp_arr: Vec<u32>,
    bfs_o2n: Vec<u32>,
    bfs_stamp: u32,
    orig_remap: Vec<(u32, u32)>,

    // Active pair queues
    fifo: VecDeque<(u32, u32)>,
    lifo: Vec<(u32, u32)>,
    min_heap: BinaryHeap<Reverse<(u32, u32)>>,
    prio_buckets: [VecDeque<(u32, u32)>; 4],
    era_queue: VecDeque<EraTask>,
    in_drain: bool,
    schedule: Schedule,
    pub opts: Layer0Opts,

    // Telemetry
    pub u_commits: u64,
    pub beta_commits: u64,
    pub dup_ann: u64,
    pub box_dups: u64,
    pub box_eras: u64,
    pub box_unboxes: u64,
    pub dyn_clones: u64,
    pub solo_shortcuts: u64,
    pub dead_app_eras: u64,
    pub ops: u64,
    pub halted: bool,
    pub timed_out: bool,
    pub hit_first_dup_comm: bool,
}

impl<'a> Layer0Net<'a> {
    pub fn new(schedule: Schedule) -> Self {
        Self::new_with_opts(schedule, Layer0Opts::default())
    }

    pub fn new_with_opts(schedule: Schedule, opts: Layer0Opts) -> Self {
        Self {
            cells: Vec::with_capacity(256),
            cell_gen: Vec::with_capacity(256),
            next_gen: 1,
            free_list: Vec::new(),
            pin_mate: PortId::NONE,
            next_orig: 0,
            reuse_slots: schedule != Schedule::MinId,
            src_arena: None,
            boxable: None,
            placement: Placement::AllLapp,
            bfs_vis: Vec::new(),
            bfs_stamp_arr: Vec::new(),
            bfs_o2n: Vec::new(),
            bfs_stamp: 0,
            orig_remap: Vec::new(),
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
            schedule,
            opts,
            u_commits: 0,
            beta_commits: 0,
            dup_ann: 0,
            box_dups: 0,
            box_eras: 0,
            box_unboxes: 0,
            dyn_clones: 0,
            solo_shortcuts: 0,
            dead_app_eras: 0,
            ops: 0,
            halted: false,
            timed_out: false,
            hit_first_dup_comm: false,
        }
    }

    #[inline]
    pub fn alloc(&mut self, tag: Tag10, orig_id: Option<u32>) -> u32 {
        self.alloc_full(tag, orig_id, false)
    }

    #[inline]
    pub fn alloc_box(&mut self, tid: TermId) -> u32 {
        self.alloc_full(Tag10::ClosedBox, Some(tid.0), false)
    }

    #[inline]
    pub fn alloc_full(&mut self, tag: Tag10, orig_id: Option<u32>, solo: bool) -> u32 {
        self.ops += 1;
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
        let cell = Layer0Cell {
            mates: [PortId::NONE; 3],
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
    fn set_mate(&mut self, p: PortId, target: PortId) {
        if p.is_pin == 1 {
            self.pin_mate = target;
        } else {
            self.cells[p.node as usize].mates[p.slot as usize] = target;
        }
    }

    #[inline]
    fn get_mate(&self, p: PortId) -> PortId {
        if p.is_pin == 1 {
            self.pin_mate
        } else {
            self.cells[p.node as usize].mates[p.slot as usize]
        }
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
                if self.cells[pos_id as usize].orig_id == self.cells[neg_id as usize].orig_id {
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
    pub fn link(&mut self, a: PortId, b: PortId) {
        self.ops += 1;
        self.set_mate(a, b);
        self.set_mate(b, a);
        if a.is_pin == 0 && b.is_pin == 0 {
            let ca = &self.cells[a.node as usize];
            let cb = &self.cells[b.node as usize];
            let ta = ca.tag;
            let tb = cb.tag;
            if a.slot == 0 && b.slot == 0 {
                let pa = ta.is_pos();
                let pb = tb.is_pos();
                debug_assert_ne!(pa, pb, "Layer0 same-polarity principal link");
                let pair = if pa { (a.node, b.node) } else { (b.node, a.node) };
                if self.opts.enable_eager_era
                    && (self.cells[pair.0 as usize].tag == Tag10::EraPos
                        || self.cells[pair.1 as usize].tag == Tag10::EraNeg)
                {
                    self.era_queue.push_back(EraTask::Pair(pair.0, pair.1));
                } else {
                    match self.schedule {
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
            } else if self.opts.enable_eager_era {
                if self.opts.enable_solo {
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
                if self.opts.enable_dead_app {
                    if ta == Tag10::EraNeg && a.slot == 0 && tb == Tag10::App && b.slot == 2 {
                        self.era_queue.push_back(EraTask::DeadApp(b.node, a.node));
                    } else if tb == Tag10::EraNeg && b.slot == 0 && ta == Tag10::App && a.slot == 2 {
                        self.era_queue.push_back(EraTask::DeadApp(a.node, b.node));
                    }
                }
            }
        }
    }

    fn bind_tree(&mut self, src: PortId, uses: &[PortId]) {
        match uses.len() {
            0 => {
                let e = self.alloc(Tag10::EraNeg, None);
                self.link(src, PortId::port(e, 0));
            }
            1 => {
                self.link(src, uses[0]);
            }
            n => {
                let mid = n / 2;
                let fk = self.alloc_full(Tag10::DupNeg, None, true);
                self.link(src, PortId::port(fk, 0));
                self.bind_tree(PortId::port(fk, 1), &uses[..mid]);
                self.bind_tree(PortId::port(fk, 2), &uses[mid..]);
            }
        }
    }

    fn emit_subterm(
        &mut self,
        arena: &TermArena,
        root: TermId,
        root_sink: PortId,
        box_root: bool,
    ) {
        enum Frame {
            Enter(TermId, PortId, usize, bool),
            ExitLam(u32),
        }

        let mut env: Vec<Vec<PortId>> = Vec::new();
        let mut stack = vec![Frame::Enter(root, root_sink, 0, box_root)];

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(tid, sink, path_len, allow_box) => match arena.get(tid) {
                    TermNode::Var(idx) => {
                        let slot = env.len() - 1 - (idx as usize);
                        env[slot].push(sink);
                    }
                    TermNode::Lam(body) => {
                        let is_box = self.opts.enable_closed_box
                            && allow_box
                            && self
                                .boxable
                                .map_or(false, |b| b[tid.0 as usize]);
                        if is_box {
                            let bid = self.alloc_box(tid);
                            self.link(PortId::port(bid, 0), sink);
                        } else {
                            let nid = self.alloc(Tag10::Lam, None);
                            self.link(sink, PortId::port(nid, 0));
                            env.push(Vec::new());
                            stack.push(Frame::ExitLam(nid));
                            stack.push(Frame::Enter(body, PortId::port(nid, 2), path_len + 1, true));
                        }
                    }
                    TermNode::App(func, arg) => {
                        let active = match self.placement {
                            Placement::AllApp => true,
                            Placement::AllLapp => false,
                            Placement::Alt => path_len % 2 == 1,
                        };
                        let nid = self.alloc(if active { Tag10::App } else { Tag10::Lapp }, None);
                        self.link(sink, PortId::port(nid, if active { 2 } else { 0 }));
                        // Push arg first so func is visited first (preserves exact left-to-right use order!)
                        stack.push(Frame::Enter(arg, PortId::port(nid, 1), path_len + 1, true));
                        stack.push(Frame::Enter(
                            func,
                            PortId::port(nid, if active { 0 } else { 2 }),
                            path_len + 1,
                            true,
                        ));
                    }
                },
                Frame::ExitLam(nid) => {
                    let uses = env.pop().unwrap();
                    self.bind_tree(PortId::port(nid, 1), &uses);
                }
            }
        }
    }

    /// Strictly O(N) iterative compiler (handles 500k+ node terms with zero recursion).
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
                let rd = self.alloc(Tag10::NfrcNeg, None);
                self.link(PortId::PIN, PortId::port(rd, 1));
                PortId::port(rd, 0)
            }
            RootDemand::Frc => {
                let rd = self.alloc(Tag10::Frc, None);
                self.link(PortId::PIN, PortId::port(rd, 1));
                PortId::port(rd, 0)
            }
            RootDemand::None => PortId::PIN,
        };
        self.emit_subterm(arena, root, root_sink, false);
        self.cells.len()
    }

    fn unbox(&mut self, bid: u32) {
        debug_assert_eq!(self.cells[bid as usize].tag, Tag10::ClosedBox);
        let tid = TermId(self.cells[bid as usize].orig_id);
        let other = self.cells[bid as usize].mates[0];
        self.cells[bid as usize].alive = 0;
        self.cells[bid as usize].mates[0] = PortId::NONE;
        if self.reuse_slots {
            self.free_list.push(bid);
        }
        self.box_unboxes += 1;
        let arena = self.src_arena.expect("ClosedBox requires src_arena");
        self.emit_subterm(arena, tid, other, false);
    }

    /// Bounded O(K) zero-alloc BFS detecting dynamically closed 1-port components rooted at `lam_id`.
    /// Populates `self.bfs_vis` on success and returns `true`.
    fn find_closed(&mut self, lam_id: u32, dup_id: u32) -> bool {
        let max_k = self.opts.max_dyn_clone;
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

    fn drain_era(&mut self, steps: &mut u64, max_steps: u64, deadline: Option<Instant>) -> bool {
        if !self.opts.enable_eager_era || self.in_drain {
            return true;
        }
        self.in_drain = true;
        let mut ok = true;
        while let Some(task) = self.era_queue.pop_front() {
            if *steps >= max_steps {
                self.halted = false;
                ok = false;
                break;
            }
            if let Some(dl) = deadline {
                if (*steps & 1023) == 0 && Instant::now() >= dl {
                    self.timed_out = true;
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
                        if !self.step_one(p, n) {
                            ok = false;
                            break;
                        }
                        *steps += 1;
                    }
                }
                EraTask::DeadApp(a_id, e_id) => {
                    let ca = self.cells[a_id as usize];
                    let ce = self.cells[e_id as usize];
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
                    self.cells[a_id as usize].alive = 0;
                    self.cells[a_id as usize].mates[0] = PortId::NONE;
                    self.cells[e_id as usize].alive = 0;
                    self.cells[e_id as usize].mates[0] = PortId::NONE;
                    if self.reuse_slots {
                        self.free_list.push(a_id);
                        self.free_list.push(e_id);
                    }
                    let e0 = self.alloc(Tag10::EraNeg, None);
                    let e1 = self.alloc(Tag10::EraNeg, None);
                    self.link(ep0, PortId::port(e0, 0));
                    self.link(ep1, PortId::port(e1, 0));
                    self.u_commits += 1;
                    self.dead_app_eras += 1;
                    *steps += 1;
                }
                EraTask::Solo(d_id, ds, e_id) => {
                    let cd = self.cells[d_id as usize];
                    let ce = self.cells[e_id as usize];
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
                    let ks = if ds == 1 { 2usize } else { 1usize };
                    let ep0 = cd.mates[0];
                    let epk = cd.mates[ks];
                    self.cells[d_id as usize].alive = 0;
                    self.cells[d_id as usize].mates[0] = PortId::NONE;
                    self.cells[d_id as usize].flags = 0;
                    self.cells[e_id as usize].alive = 0;
                    self.cells[e_id as usize].mates[0] = PortId::NONE;
                    if self.reuse_slots {
                        self.free_list.push(d_id);
                        self.free_list.push(e_id);
                    }
                    self.link(ep0, epk);
                    self.u_commits += 1;
                    self.solo_shortcuts += 1;
                    *steps += 1;
                }
            }
        }
        self.in_drain = false;
        ok
    }

    #[inline]
    fn pop_active(&mut self) -> Option<(u32, u32)> {
        loop {
            let pair = match self.schedule {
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
    fn resolve_and_link(
        &mut self,
        nsocks: usize,
        edge_a: &[PortId; 4],
        pending: &[(PortId, PortId)],
    ) {
        let mut edge_b = [PortId::NONE; 4];
        for &(u, v) in pending {
            if u.is_sock() && v.is_sock() {
                edge_b[u.node as usize] = v;
                edge_b[v.node as usize] = u;
            } else if u.is_sock() {
                edge_b[u.node as usize] = v;
            } else if v.is_sock() {
                edge_b[v.node as usize] = u;
            } else {
                self.link(u, v);
            }
        }

        let mut visited_mask = 0u8;
        for s in 0..nsocks {
            if (visited_mask & (1u8 << s)) != 0 {
                continue;
            }
            if edge_a[s] != PortId::NONE && !edge_a[s].is_sock() {
                let start_ep = edge_a[s];
                let mut cur_s = s;
                let mut entered_via_a = true;
                loop {
                    visited_mask |= 1u8 << cur_s;
                    let next_ep = if entered_via_a {
                        edge_b[cur_s]
                    } else {
                        edge_a[cur_s]
                    };
                    if !next_ep.is_sock() {
                        self.link(start_ep, next_ep);
                        break;
                    }
                    cur_s = next_ep.node as usize;
                    entered_via_a = !entered_via_a;
                    self.ops += 1;
                }
            } else if edge_b[s] != PortId::NONE && !edge_b[s].is_sock() {
                let start_ep = edge_b[s];
                let mut cur_s = s;
                let mut entered_via_a = false;
                loop {
                    visited_mask |= 1u8 << cur_s;
                    let next_ep = if entered_via_a {
                        edge_b[cur_s]
                    } else {
                        edge_a[cur_s]
                    };
                    if !next_ep.is_sock() {
                        self.link(start_ep, next_ep);
                        break;
                    }
                    cur_s = next_ep.node as usize;
                    entered_via_a = !entered_via_a;
                    self.ops += 1;
                }
            }
        }
    }

    /// Convert `Lapp` to `App` in-place (exact S8S10 `lapp >< frc` semantics, 0 allocs).
    #[inline]
    fn force_lapp_in_place(&mut self, nid: u32) {
        debug_assert_eq!(self.cells[nid as usize].tag, Tag10::Lapp);
        self.cells[nid as usize].tag = Tag10::App;
        let out_m = self.cells[nid as usize].mates[0];
        let fn_m = self.cells[nid as usize].mates[2];
        self.cells[nid as usize].mates[0] = fn_m;
        self.cells[nid as usize].mates[2] = out_m;
        self.set_mate(out_m, PortId::port(nid, 2));
        self.set_mate(fn_m, PortId::port(nid, 0));
        if self.opts.enable_eager_era {
            if self.opts.enable_dead_app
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
        self.ops += 1;
    }

    /// Execute one S8S10 active pair `(pos_id, neg_id)` in Layer 0.
    /// Returns `false` if Layer-0 hit first `dup_comm` (`orig(a) != orig(b)`).
    fn step_one(&mut self, pos_id: u32, neg_id: u32) -> bool {
        let ca = self.cells[pos_id as usize];
        let cb = self.cells[neg_id as usize];
        let ta = ca.tag;
        let tb = cb.tag;

        if ta == Tag10::DupPos && tb == Tag10::DupNeg && ca.orig_id != cb.orig_id {
            self.ops += 1;
            self.hit_first_dup_comm = true;
            return false;
        }

        // O(1) ClosedBox interactions (bulk erase, pointer copy, or shallow 1-layer unbox)
        if ta == Tag10::ClosedBox {
            if tb == Tag10::EraNeg {
                self.u_commits += 1;
                self.box_eras += 1;
                self.ops += 1;
                self.cells[pos_id as usize].alive = 0;
                self.cells[pos_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates[0] = PortId::NONE;
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                return true;
            }
            if tb == Tag10::DupNeg {
                let tid = TermId(ca.orig_id);
                let e1 = cb.mates[1];
                let e2 = cb.mates[2];
                self.u_commits += 1;
                self.box_dups += 1;
                self.ops += 1;
                self.cells[pos_id as usize].alive = 0;
                self.cells[pos_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].flags = 0;
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                let b0 = self.alloc_box(tid);
                let b1 = self.alloc_box(tid);
                self.link(PortId::port(b0, 0), e1);
                self.link(PortId::port(b1, 0), e2);
                return true;
            }
            self.unbox(pos_id);
            let lm = self.cells[neg_id as usize].mates[0];
            debug_assert!(lm.is_port() && lm.slot == 0);
            return self.step_one(lm.node, neg_id);
        }

        // Bounded dynamic closed-subgraph cloning (`Y`-knots, etc.)
        // Soundness theorem: ONLY valid when `neg_id` is `solo` (zero matching `DupPos` anywhere!)
        // and `comp` contains zero in-flight `DupPos` / non-solo `DupNeg` sharing nodes!
        let b_solo_pre = tb == Tag10::DupNeg && (cb.flags & FLAG_DUP_SOLO) != 0;
        if ta == Tag10::Lam && b_solo_pre && self.opts.max_dyn_clone > 0 {
            if self.find_closed(pos_id, neg_id) {
                let e1 = cb.mates[1];
                let e2 = cb.mates[2];
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].flags = 0;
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
                    let cu = self.cells[u as usize];
                    let noid = if cu.tag.is_dup() {
                        let ou = cu.orig_id;
                        if let Some(&(_, mapped)) = self.orig_remap.iter().find(|&&(k, _)| k == ou) {
                            Some(mapped)
                        } else {
                            let fresh = self.next_orig;
                            self.next_orig += 1;
                            self.orig_remap.push((ou, fresh));
                            Some(fresh)
                        }
                    } else if cu.tag == Tag10::ClosedBox {
                        Some(cu.orig_id)
                    } else {
                        None
                    };
                    let u_solo = (cu.flags & FLAG_DUP_SOLO) != 0;
                    let nu = self.alloc_full(cu.tag, noid, u_solo);
                    self.bfs_o2n[u as usize] = nu;
                }
                for i in 0..vis_len {
                    let u = self.bfs_vis[i];
                    let cu = self.cells[u as usize];
                    let arity = cu.tag.arity();
                    let start_s = if u == pos_id { 1 } else { 0 };
                    let nu = self.bfs_o2n[u as usize];
                    for s in start_s..=arity {
                        let nb = cu.mates[s];
                        if u < nb.node || (u == nb.node && (s as u8) < nb.slot) {
                            let nv = self.bfs_o2n[nb.node as usize];
                            self.link(PortId::port(nu, s as u8), PortId::port(nv, nb.slot));
                        }
                    }
                }
                let clone_root = self.bfs_o2n[pos_id as usize];
                self.link(PortId::port(pos_id, 0), e1);
                self.link(PortId::port(clone_root, 0), e2);
                self.u_commits += 1;
                self.dyn_clones += 1;
                return true;
            }
        }

        self.u_commits += 1;
        self.ops += 1;
        let b_solo = tb == Tag10::DupNeg && (cb.flags & FLAG_DUP_SOLO) != 0;

        self.cells[pos_id as usize].alive = 0;
        self.cells[pos_id as usize].mates[0] = PortId::NONE;
        self.cells[pos_id as usize].flags = 0;
        self.cells[neg_id as usize].alive = 0;
        self.cells[neg_id as usize].mates[0] = PortId::NONE;
        self.cells[neg_id as usize].flags = 0;
        if self.reuse_slots {
            self.free_list.push(pos_id);
            self.free_list.push(neg_id);
        }

        let ka = ta.arity();
        let kb = tb.arity();
        let nsocks = ka + kb;
        let mut edge_a = [PortId::NONE; 4];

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
            edge_a[s] = map_internal(ca.mates[s + 1]);
        }
        for s in 0..kb {
            edge_a[ka + s] = map_internal(cb.mates[s + 1]);
        }

        let sa = [PortId::sock(0), PortId::sock(1)];
        let sb = [PortId::sock(ka as u32), PortId::sock((ka + 1) as u32)];

        let mut pending_buf = [(PortId::NONE, PortId::NONE); 12];
        let mut plen = 0usize;
        let mut push_p = |u: PortId, v: PortId| {
            pending_buf[plen] = (u, v);
            plen += 1;
        };

        if ta == Tag10::EraPos || tb == Tag10::EraNeg {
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
                    None,
                );
                push_p(PortId::sock((base_sock + j) as u32), PortId::port(e, 0));
            }
        } else if ta == Tag10::Lapp
            && matches!(tb, Tag10::App | Tag10::Frc | Tag10::NfrcNeg)
        {
            let an = self.alloc(Tag10::App, None);
            let cn = self.alloc(tb, None);
            push_p(sa[0], PortId::port(an, 1));
            push_p(sa[1], PortId::port(an, 0));
            push_p(PortId::port(an, 2), PortId::port(cn, 0));
            for j in 0..kb {
                push_p(sb[j], PortId::port(cn, (1 + j) as u8));
            }
        } else if ta == Tag10::Lam && tb == Tag10::Frc {
            let ln = self.alloc(Tag10::Lam, None);
            push_p(PortId::port(ln, 0), sb[0]);
            push_p(sa[0], PortId::port(ln, 1));
            push_p(sa[1], PortId::port(ln, 2));
        } else if ta == Tag10::NfrcPos && tb == Tag10::NfrcNeg {
            push_p(sa[0], sb[0]);
        } else if ta == Tag10::Lam && tb == Tag10::App {
            self.beta_commits += 1;
            push_p(sa[0], sb[0]);
            push_p(sa[1], sb[1]);
        } else if ta == Tag10::DupPos && tb == Tag10::DupNeg {
            self.dup_ann += 1;
            push_p(sa[0], sb[0]);
            push_p(sa[1], sb[1]);
        } else if ta == Tag10::DupPos {
            // `DupPos >< *` creates matching DupPos/DupNeg pairs -> NEVER solo!
            let c0 = self.alloc(tb, None);
            let c1 = self.alloc(tb, None);
            push_p(sa[0], PortId::port(c0, 0));
            push_p(sa[1], PortId::port(c1, 0));
            for j in 0..kb {
                let fj = self.alloc_full(
                    if tb.aux_pol(j) {
                        Tag10::DupPos
                    } else {
                        Tag10::DupNeg
                    },
                    Some(ca.orig_id),
                    false,
                );
                push_p(sb[j], PortId::port(fj, 0));
                push_p(PortId::port(c0, (j + 1) as u8), PortId::port(fj, 1));
                push_p(PortId::port(c1, (j + 1) as u8), PortId::port(fj, 2));
            }
        } else if tb == Tag10::DupNeg {
            if self.opts.enable_closed_lam && ta == Tag10::Lam {
                // 1-cell closed identity combinator `I = λx.x` (`lam.1 -- lam.2`): fuse directly!
                if edge_a[0] == PortId::sock(1) {
                    let c0 = self.alloc(Tag10::Lam, None);
                    let c1 = self.alloc(Tag10::Lam, None);
                    push_p(sb[0], PortId::port(c0, 0));
                    push_p(sb[1], PortId::port(c1, 0));
                    push_p(PortId::port(c0, 1), PortId::port(c0, 2));
                    push_p(PortId::port(c1, 1), PortId::port(c1, 2));
                    edge_a[0] = PortId::NONE;
                    edge_a[1] = PortId::NONE;
                    self.resolve_and_link(nsocks, &edge_a, &pending_buf[..plen]);
                    return true;
                }
                // Unused binder `lam(EraNeg) >< dupNeg`: fuse `DupPos >< EraNeg` directly!
                // Because `f0 (DupPos)` is fused away with `EraNeg`, zero matching `DupPos` is created,
                // so `f1` strictly preserves `b_solo`!
                if edge_a[0].is_port()
                    && edge_a[0].slot == 0
                    && self.cells[edge_a[0].node as usize].alive != 0
                    && self.cells[edge_a[0].node as usize].tag == Tag10::EraNeg
                {
                    let era_id = edge_a[0].node;
                    self.cells[era_id as usize].alive = 0;
                    self.cells[era_id as usize].mates[0] = PortId::NONE;
                    if self.reuse_slots {
                        self.free_list.push(era_id);
                    }
                    edge_a[0] = PortId::NONE;
                    let c0 = self.alloc(Tag10::Lam, None);
                    let c1 = self.alloc(Tag10::Lam, None);
                    let e0 = self.alloc(Tag10::EraNeg, None);
                    let e1 = self.alloc(Tag10::EraNeg, None);
                    let f1 = self.alloc_full(Tag10::DupNeg, Some(cb.orig_id), b_solo);
                    push_p(sb[0], PortId::port(c0, 0));
                    push_p(sb[1], PortId::port(c1, 0));
                    push_p(PortId::port(c0, 1), PortId::port(e0, 0));
                    push_p(PortId::port(c1, 1), PortId::port(e1, 0));
                    push_p(sa[1], PortId::port(f1, 0));
                    push_p(PortId::port(f1, 1), PortId::port(c0, 2));
                    push_p(PortId::port(f1, 2), PortId::port(c1, 2));
                    self.resolve_and_link(nsocks, &edge_a, &pending_buf[..plen]);
                    return true;
                }
            }
            let c0 = self.alloc(ta, None);
            let c1 = self.alloc(ta, None);
            push_p(sb[0], PortId::port(c0, 0));
            push_p(sb[1], PortId::port(c1, 0));
            // `solo` preserved ONLY on `Lapp >< DupNeg` (both aux ports NEG, zero DupPos created!);
            // cleared on `Lam >< DupNeg` (aux port 0 creates a matching DupPos!).
            let child_solo = b_solo && ta == Tag10::Lapp;
            for j in 0..ka {
                let fj = self.alloc_full(
                    if ta.aux_pol(j) {
                        Tag10::DupPos
                    } else {
                        Tag10::DupNeg
                    },
                    Some(cb.orig_id),
                    child_solo,
                );
                push_p(sa[j], PortId::port(fj, 0));
                push_p(PortId::port(fj, 1), PortId::port(c0, (j + 1) as u8));
                push_p(PortId::port(fj, 2), PortId::port(c1, (j + 1) as u8));
            }
        } else if ta == Tag10::Lam && tb == Tag10::NfrcNeg {
            let c0 = self.alloc(Tag10::Lam, None);
            let f0 = self.alloc(Tag10::NfrcPos, None);
            let f1 = self.alloc(Tag10::NfrcNeg, None);
            push_p(sb[0], PortId::port(c0, 0));
            push_p(sa[0], PortId::port(f0, 0));
            push_p(sa[1], PortId::port(f1, 0));
            push_p(PortId::port(f0, 1), PortId::port(c0, 1));
            push_p(PortId::port(f1, 1), PortId::port(c0, 2));
        } else if ta == Tag10::NfrcPos {
            // `NfrcPos >< DupNeg` preserves `orig_id` AND `b_solo`!
            let oid = if tb == Tag10::DupNeg { Some(cb.orig_id) } else { None };
            let c0 = self.alloc_full(tb, oid, b_solo);
            push_p(sa[0], PortId::port(c0, 0));
            for j in 0..kb {
                let fj = self.alloc(
                    if tb.aux_pol(j) {
                        Tag10::NfrcPos
                    } else {
                        Tag10::NfrcNeg
                    },
                    None,
                );
                push_p(sb[j], PortId::port(fj, 0));
                push_p(PortId::port(c0, (j + 1) as u8), PortId::port(fj, 1));
            }
        } else {
            unreachable!("Layer0 unhandled pair {:?} >< {:?}", ta, tb);
        }

        self.resolve_and_link(nsocks, &edge_a, &pending_buf[..plen]);
        true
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

    /// Bring `start_ep` into WHNF (call-by-need, ABA-safe). Returns `false` if Layer-0 hit first `dup_comm` or timeout/cap.
    fn whnf_port(
        &mut self,
        start_ep: PortId,
        start_gen: u32,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
        whnf_stack: &mut Vec<(bool, PortId, u32, u32, u32)>,
    ) -> bool {
        if self.opts.enable_eager_era && !self.era_queue.is_empty() {
            if !self.drain_era(steps, max_steps, deadline) {
                return false;
            }
        }
        whnf_stack.clear();
        whnf_stack.push((false, start_ep, start_gen, 0, 0));

        while let Some((is_after, ep, eg, child_id, child_gen)) = whnf_stack.pop() {
            if self.opts.enable_eager_era && !self.era_queue.is_empty() {
                if !self.drain_era(steps, max_steps, deadline) {
                    return false;
                }
            }
            if *steps >= max_steps {
                self.halted = false;
                return false;
            }
            if let Some(dl) = deadline {
                if (*steps & 1023) == 0 && Instant::now() >= dl {
                    self.timed_out = true;
                    return false;
                }
            }
            if !is_after {
                if !self.is_live_gen(ep, eg) {
                    continue;
                }
                let target = self.get_mate(ep);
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
                        let fm = self.get_mate(fn_ep);
                        if fm.is_port() && fm.slot == 0 {
                            let ft = self.cells[fm.node as usize].tag;
                            if ft == Tag10::Lapp {
                                self.force_lapp_in_place(fm.node);
                                whnf_stack.push((true, ep, eg, nid, ngen));
                                whnf_stack.push((false, fn_ep, ngen, 0, 0));
                            } else {
                                if !self.step_one(fm.node, nid) {
                                    return false;
                                }
                                *steps += 1;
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
                        let dm = self.get_mate(p_ep);
                        if dm.is_port() && dm.slot == 0 {
                            let dt = self.cells[dm.node as usize].tag;
                            if dt == Tag10::Lapp {
                                self.force_lapp_in_place(dm.node);
                                whnf_stack.push((true, ep, eg, nid, ngen));
                                whnf_stack.push((false, p_ep, ngen, 0, 0));
                            } else {
                                if !self.step_one(dm.node, nid) {
                                    return false;
                                }
                                *steps += 1;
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
                            if !self.step_one(nid, ep.node) {
                                return false;
                            }
                            *steps += 1;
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
                let cm = self.get_mate(c_ep);
                if cm.is_port() && cm.slot == 0 {
                    let ct = self.cells[cm.node as usize].tag;
                    if ct == Tag10::Lapp {
                        self.force_lapp_in_place(cm.node);
                        whnf_stack.push((true, ep, eg, child_id, child_gen));
                        whnf_stack.push((false, c_ep, child_gen, 0, 0));
                    } else {
                        if !self.step_one(cm.node, child_id) {
                            return false;
                        }
                        *steps += 1;
                        whnf_stack.push((false, ep, eg, 0, 0));
                    }
                }
            }
        }
        true
    }

    /// Context-guided readback-driven DemandWalk: reduces ONLY live reachable branches to Strong beta-NF
    /// and simultaneously builds the exact de Bruijn `TermArena` normal form!
    pub fn run_and_readback_demand_walk(
        &mut self,
        max_steps: u64,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<Option<(TermArena, TermId)>, String> {
        let mut arena = TermArena::new();
        enum Frame {
            Enter(PortId, u32),
            ExitLam,
            BuildApp,
            PopCtx(u32),
            PushCtx(u32, u8),
        }
        let mut env: Vec<u32> = Vec::new();
        let mut ctx: Vec<(u32, Vec<u8>)> = Vec::new();
        let mut stack: Vec<Frame> = vec![Frame::Enter(PortId::PIN, 0)];
        let mut results: Vec<TermId> = Vec::new();
        let mut whnf_stack: Vec<(bool, PortId, u32, u32, u32)> = Vec::with_capacity(64);
        let mut steps = 0u64;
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
                Frame::PopCtx(orig) => {
                    if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                        ctx[pos].1.pop();
                        if ctx[pos].1.is_empty() {
                            ctx.remove(pos);
                        }
                    }
                }
                Frame::PushCtx(orig, branch) => {
                    if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                        ctx[pos].1.push(branch);
                    } else {
                        ctx.push((orig, vec![branch]));
                    }
                }
                Frame::Enter(mut ep, mut eg) => loop {
                    if rem == 0 {
                        return Err("Layer0 demand-walk readback fuel exhausted".into());
                    }
                    rem -= 1;
                    if !self.whnf_port(ep, eg, &mut steps, max_steps, deadline, &mut whnf_stack) {
                        return Ok(None);
                    }
                    let nxt = self.get_mate(ep);
                    if !nxt.is_port() {
                        return Err(format!("Layer0 demand-walk hit non-port {:?}", nxt));
                    }
                    let nid = nxt.node;
                    let ng = self.cell_gen[nid as usize];
                    let slot = nxt.slot;
                    let cell = &self.cells[nid as usize];
                    match (cell.tag, slot) {
                        (Tag10::Lam, 0) => {
                            env.push(nid);
                            stack.push(Frame::ExitLam);
                            ep = PortId::port(nid, 2);
                            eg = ng;
                        }
                        (Tag10::Lam, 1) => {
                            let idx = env
                                .iter()
                                .rposition(|&b| b == nid)
                                .ok_or_else(|| "Unbound lam in Layer0 demand-walk".to_string())?;
                            let db = (env.len() - 1 - idx) as u32;
                            results.push(arena.var(db));
                            break;
                        }
                        (Tag10::App, 2) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Enter(PortId::port(nid, 1), ng));
                            ep = PortId::port(nid, 0);
                            eg = ng;
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 1 | 2) => {
                            let orig = cell.orig_id;
                            if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                                ctx[pos].1.push(slot);
                            } else {
                                ctx.push((orig, vec![slot]));
                            }
                            stack.push(Frame::PopCtx(orig));
                            ep = PortId::port(nid, 0);
                            eg = ng;
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let orig = cell.orig_id;
                            let pos = ctx
                                .iter()
                                .position(|(o, _)| *o == orig)
                                .ok_or_else(|| "Missing dup context in Layer0 demand-walk".to_string())?;
                            let branch = ctx[pos].1.pop().unwrap();
                            if ctx[pos].1.is_empty() {
                                ctx.remove(pos);
                            }
                            stack.push(Frame::PushCtx(orig, branch));
                            ep = PortId::port(nid, branch);
                            eg = ng;
                        }
                        (t, s) => {
                            return Err(format!("Layer0 demand-walk stuck at {:?} slot {}", t, s));
                        }
                    }
                },
            }
        }
        self.halted = true;
        Ok(Some((arena, results.pop().unwrap())))
    }

    pub fn run_demand_walk(&mut self, max_steps: u64, deadline: Option<Instant>) {
        let _ = self.run_and_readback_demand_walk(max_steps, 5_000_000, deadline);
    }

    pub fn run(&mut self, max_steps: u64, deadline: Option<Instant>) {
        if self.schedule == Schedule::DemandWalk {
            self.run_demand_walk(max_steps, deadline);
            return;
        }
        let mut steps = 0u64;
        while steps < max_steps {
            if self.opts.enable_eager_era && !self.era_queue.is_empty() {
                if !self.drain_era(&mut steps, max_steps, deadline) {
                    return;
                }
                if steps >= max_steps {
                    break;
                }
            }
            if let Some(dl) = deadline {
                if (steps & 1023) == 0 && Instant::now() >= dl {
                    self.timed_out = true;
                    return;
                }
            }
            let (pos_id, neg_id) = match self.pop_active() {
                Some(p) => p,
                None => {
                    self.halted = true;
                    return;
                }
            };
            if !self.step_one(pos_id, neg_id) {
                return;
            }
            steps += 1;
        }
        if !self.era_queue.is_empty() {
            self.halted = false;
        } else if let Some(p) = self.pop_active() {
            match self.schedule {
                Schedule::Fifo => self.fifo.push_front(p),
                Schedule::Lifo => self.lifo.push(p),
                Schedule::MinId => self.min_heap.push(Reverse(p)),
                Schedule::DemandPrio => {
                    let bkt = self.pair_bucket(p.0, p.1);
                    self.prio_buckets[bkt].push_front(p);
                }
                Schedule::DemandWalk => {}
            }
            self.halted = false;
        } else {
            self.halted = true;
        }
    }

    /// Iterative exact readback for Layer 0 (zero recursion, handles arbitrarily large NFs).
    pub fn readback(&mut self, fuel: usize, deadline: Option<Instant>) -> Result<(TermArena, TermId), String> {
        let mut arena = TermArena::new();
        enum Frame {
            Enter(PortId),
            ExitLam,
            BuildApp,
            PopCtx(u32),
            PushCtx(u32, u8),
        }
        let mut env: Vec<u32> = Vec::new();
        let mut ctx: Vec<(u32, Vec<u8>)> = Vec::new();
        let mut stack: Vec<Frame> = vec![Frame::Enter(PortId::PIN)];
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
                Frame::PopCtx(orig) => {
                    if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                        ctx[pos].1.pop();
                        if ctx[pos].1.is_empty() {
                            ctx.remove(pos);
                        }
                    }
                }
                Frame::PushCtx(orig, branch) => {
                    if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                        ctx[pos].1.push(branch);
                    } else {
                        ctx.push((orig, vec![branch]));
                    }
                }
                Frame::Enter(mut ep) => loop {
                    if rem == 0 {
                        return Err("Layer0 readback fuel exhausted".into());
                    }
                    if let Some(dl) = deadline {
                        if (rem & 4095) == 0 && Instant::now() >= dl {
                            return Err("TIMEOUT".into());
                        }
                    }
                    rem -= 1;
                    let nxt = self.get_mate(ep);
                    if !nxt.is_port() {
                        return Err(format!("Layer0 readback hit non-port {:?}", nxt));
                    }
                    let nid = nxt.node;
                    let slot = nxt.slot;
                    let tag = self.cells[nid as usize].tag;
                    let orig = self.cells[nid as usize].orig_id;
                    match (tag, slot) {
                        (Tag10::ClosedBox, 0) => {
                            self.unbox(nid);
                        }
                        (Tag10::NfrcPos | Tag10::NfrcNeg | Tag10::Frc, s) => {
                            ep = PortId::port(nid, if s == 0 { 1 } else { 0 });
                        }
                        (Tag10::Lam, 0) => {
                            env.push(nid);
                            stack.push(Frame::ExitLam);
                            ep = PortId::port(nid, 2);
                        }
                        (Tag10::Lam, 1) => {
                            let idx = env
                                .iter()
                                .rposition(|&b| b == nid)
                                .ok_or_else(|| "Unbound lam in Layer0 readback".to_string())?;
                            let db = (env.len() - 1 - idx) as u32;
                            results.push(arena.var(db));
                            break;
                        }
                        (Tag10::App, 2) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Enter(PortId::port(nid, 1)));
                            ep = PortId::port(nid, 0);
                        }
                        (Tag10::Lapp, 0) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Enter(PortId::port(nid, 1)));
                            ep = PortId::port(nid, 2);
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 1 | 2) => {
                            if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                                ctx[pos].1.push(slot);
                            } else {
                                ctx.push((orig, vec![slot]));
                            }
                            stack.push(Frame::PopCtx(orig));
                            ep = PortId::port(nid, 0);
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let pos = ctx
                                .iter()
                                .position(|(o, _)| *o == orig)
                                .ok_or_else(|| "Missing dup context in Layer0 readback".to_string())?;
                            let branch = ctx[pos].1.pop().unwrap();
                            if ctx[pos].1.is_empty() {
                                ctx.remove(pos);
                            }
                            stack.push(Frame::PushCtx(orig, branch));
                            ep = PortId::port(nid, branch);
                        }
                        (t, s) => {
                            return Err(format!("Layer0 readback stuck at {:?} slot {}", t, s));
                        }
                    }
                },
            }
        }
        Ok((arena, results.pop().unwrap()))
    }
}
