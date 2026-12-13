//! Layer 0 (Theorem D1): Zero-Bookkeeping Fast-Start S8S10 Engine (`Layer0Net`)
//! upgraded with Sprint 18B `ClosedBox` + `DynClone` + `EagerEra` + 1-Bit `solo`
//! `dupNeg`-`eraNeg` Shortcut + `DeadAppEra`.
//!
//! Flat `Vec<Layer0Cell>` arena (**EXACTLY 32 bytes/cell**, 0.5 cache lines!), ZERO ropes,
//! ZERO BShifts, ZERO Bit-SLPs, ZERO HashMaps per interaction step.
//! - `dupPos >< dupNeg` with `orig(a) == orig(b)` -> instant O(1) `dup_ann`.
//! - `dupPos >< dupNeg` with `orig(a) != orig(b)` -> instant self-certifying halt
//!   (`hit_first_dup_comm = true`) for handoff to Layer 1 (`LS10Net`).

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

use crate::term::{TermArena, TermId, TermNode};

pub const FLAG_DUP_SOLO: u8 = 1 << 0;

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

/// Layer-0 Zero-BK cell — EXACTLY 32 bytes (0.5 L1 cache lines!).
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Layer0Cell {
    pub mates: [PortId; 3], // offset  0 (24B)
    pub orig_id: u32,       // offset 24 ( 4B) — orig_id for Dup, TermId.0 for ClosedBox, u32::MAX otherwise
    pub tag: Tag10,         // offset 28 ( 1B)
    pub alive: u8,          // offset 29 ( 1B)
    pub flags: u8,          // offset 30 ( 1B) — bit 0 = FLAG_DUP_SOLO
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

/// Toggleable Sprint 18B Accelerator A (`ClosedBox` + `DynClone`) & B (`EagerEra` + `Solo` + `DeadAppEra`).
#[derive(Copy, Clone, Debug)]
pub struct AccelConfig {
    pub enable_closed_box: bool,
    pub closed_nf_only: bool,
    pub max_dyn_clone: usize,
    pub enable_eager_era: bool,
    pub enable_solo: bool,
    pub enable_dead_app: bool,
}

impl Default for AccelConfig {
    fn default() -> Self {
        Self {
            enable_closed_box: true,
            closed_nf_only: false,
            max_dyn_clone: 64,
            enable_eager_era: true,
            enable_solo: true,
            enable_dead_app: true,
        }
    }
}

impl AccelConfig {
    /// 100% strictly Lévy-optimal mode: boxes ONLY closed β-NF lambdas, disables `DynClone`,
    /// keeps `EagerEra + Solo + DeadAppEra` (ZERO duplicated β-redexes!).
    pub const fn strict_opt() -> Self {
        Self {
            enable_closed_box: true,
            closed_nf_only: true,
            max_dyn_clone: 0,
            enable_eager_era: true,
            enable_solo: true,
            enable_dead_app: true,
        }
    }

    /// All v2 accelerators disabled (exact Sprint 17B v1 behavior for ablation).
    pub const fn disabled() -> Self {
        Self {
            enable_closed_box: false,
            closed_nf_only: false,
            max_dyn_clone: 0,
            enable_eager_era: false,
            enable_solo: false,
            enable_dead_app: false,
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub enum EraTask {
    Pair(u32, u32),
    Solo(u32, u8, u32), // (dup_id, era_slot 1|2, era_id)
    DeadApp(u32, u32),  // (app_id, era_id)
}

pub struct Layer0Net<'a> {
    pub cells: Vec<Layer0Cell>,
    cell_gen: Vec<u32>,
    next_gen: u32,
    free_list: Vec<u32>,
    pub pin_mate: PortId,
    next_orig: u32,
    reuse_slots: bool,

    src_arena: Option<&'a TermArena>,
    boxable: Vec<u8>,
    placement: Placement,
    pub accel: AccelConfig,

    fifo: VecDeque<(u32, u32)>,
    lifo: Vec<(u32, u32)>,
    min_heap: BinaryHeap<Reverse<(u32, u32)>>,
    prio_buckets: [VecDeque<(u32, u32)>; 4],
    era_queue: VecDeque<EraTask>,
    in_drain: bool,
    schedule: Schedule,

    // Zero-alloc reusable BFS buffers for bounded `DynClone`
    bfs_vis: Vec<u32>,
    bfs_mark: Vec<u32>,
    bfs_o2n: Vec<u32>,
    bfs_epoch: u32,

    pub u_commits: u64,
    pub beta_commits: u64,
    pub dup_ann: u64,
    pub era_commits: u64,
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
        Self::new_with_accel(schedule, AccelConfig::default())
    }

    pub fn new_with_accel(schedule: Schedule, accel: AccelConfig) -> Self {
        Self {
            cells: Vec::with_capacity(256),
            cell_gen: Vec::with_capacity(256),
            next_gen: 1,
            free_list: Vec::new(),
            pin_mate: PortId::NONE,
            next_orig: 0,
            reuse_slots: schedule != Schedule::MinId,
            src_arena: None,
            boxable: Vec::new(),
            placement: Placement::AllLapp,
            accel,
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
            bfs_vis: Vec::with_capacity(64),
            bfs_mark: Vec::new(),
            bfs_o2n: Vec::new(),
            bfs_epoch: 0,
            u_commits: 0,
            beta_commits: 0,
            dup_ann: 0,
            era_commits: 0,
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
    pub fn alloc(&mut self, tag: Tag10, orig_id: Option<u32>, solo: bool) -> u32 {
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
            orig_id.unwrap_or(u32::MAX)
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
            (Tag10::NfrcPos, Tag10::NfrcNeg) | (Tag10::Lam, Tag10::Frc) => 0,
            (Tag10::DupPos, Tag10::DupNeg) => {
                if self.cells[pos_id as usize].orig_id == self.cells[neg_id as usize].orig_id {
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
                if self.accel.enable_eager_era
                    && matches!(ta, Tag10::EraPos | Tag10::EraNeg)
                    || (self.accel.enable_eager_era
                        && matches!(tb, Tag10::EraPos | Tag10::EraNeg))
                {
                    self.era_queue.push_back(EraTask::Pair(pair.0, pair.1));
                }
            } else if self.accel.enable_eager_era {
                if self.accel.enable_solo {
                    if ta == Tag10::EraNeg
                        && a.slot == 0
                        && tb == Tag10::DupNeg
                        && (b.slot == 1 || b.slot == 2)
                        && (cb.flags & FLAG_DUP_SOLO) != 0
                    {
                        self.era_queue
                            .push_back(EraTask::Solo(b.node, b.slot, a.node));
                    } else if tb == Tag10::EraNeg
                        && b.slot == 0
                        && ta == Tag10::DupNeg
                        && (a.slot == 1 || a.slot == 2)
                        && (ca.flags & FLAG_DUP_SOLO) != 0
                    {
                        self.era_queue
                            .push_back(EraTask::Solo(a.node, a.slot, b.node));
                    }
                }
                if self.accel.enable_dead_app {
                    if ta == Tag10::EraNeg && a.slot == 0 && tb == Tag10::App && b.slot == 2 {
                        self.era_queue.push_back(EraTask::DeadApp(b.node, a.node));
                    } else if tb == Tag10::EraNeg && b.slot == 0 && ta == Tag10::App && a.slot == 2
                    {
                        self.era_queue.push_back(EraTask::DeadApp(a.node, b.node));
                    }
                }
            }
        }
    }

    fn bind_tree(&mut self, src: PortId, uses: &[PortId]) {
        match uses.len() {
            0 => {
                let e = self.alloc(Tag10::EraNeg, None, false);
                self.link(src, PortId::port(e, 0));
            }
            1 => {
                self.link(src, uses[0]);
            }
            n => {
                let mid = n / 2;
                let fk = self.alloc(Tag10::DupNeg, None, true);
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
                        if self.accel.enable_closed_box
                            && allow_box
                            && (tid.0 as usize) < self.boxable.len()
                            && self.boxable[tid.0 as usize] != 0
                        {
                            let bid = self.alloc(Tag10::ClosedBox, Some(tid.0), false);
                            self.link(PortId::port(bid, 0), sink);
                        } else {
                            let nid = self.alloc(Tag10::Lam, None, false);
                            self.link(sink, PortId::port(nid, 0));
                            env.push(Vec::new());
                            stack.push(Frame::ExitLam(nid));
                            stack.push(Frame::Enter(
                                body,
                                PortId::port(nid, 2),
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
                            None,
                            false,
                        );
                        self.link(sink, PortId::port(nid, if active { 2 } else { 0 }));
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

    pub fn compile_term(
        &mut self,
        arena: &'a TermArena,
        root: TermId,
        placement: Placement,
        root_demand: RootDemand,
    ) -> usize {
        self.src_arena = Some(arena);
        self.placement = placement;
        if self.accel.enable_closed_box {
            self.boxable = arena.compute_boxable_lams(root, self.accel.closed_nf_only);
        } else {
            self.boxable.clear();
        }
        let root_sink = match root_demand {
            RootDemand::Nfrc => {
                let rd = self.alloc(Tag10::NfrcNeg, None, false);
                self.link(PortId::PIN, PortId::port(rd, 1));
                PortId::port(rd, 0)
            }
            RootDemand::Frc => {
                let rd = self.alloc(Tag10::Frc, None, false);
                self.link(PortId::PIN, PortId::port(rd, 1));
                PortId::port(rd, 0)
            }
            RootDemand::None => PortId::PIN,
        };
        self.emit_subterm(arena, root, root_sink, false);
        self.cells.len()
    }

    fn unbox(&mut self, bid: u32) {
        let tid = TermId(self.cells[bid as usize].orig_id);
        let other = self.cells[bid as usize].mates[0];
        self.cells[bid as usize].alive = 0;
        self.cells[bid as usize].mates[0] = PortId::NONE;
        if self.reuse_slots {
            self.free_list.push(bid);
        }
        self.box_unboxes += 1;
        let arena = self.src_arena.expect("Layer0 ClosedBox without src_arena");
        self.emit_subterm(arena, tid, other, false);
    }

    fn find_closed_component(&mut self, lam_id: u32, dup_id: u32) -> bool {
        let max_k = self.accel.max_dyn_clone;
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
            let cu = self.cells[u as usize];
            // Exact bookkeeping-closedness guard: reject any DupPos or non-solo DupNeg
            // because its matching partner may lie outside `comp` (across `lam_id.0`)!
            if cu.tag == Tag10::DupPos
                || (cu.tag == Tag10::DupNeg && (cu.flags & FLAG_DUP_SOLO) == 0)
            {
                return false;
            }
            let arity = cu.tag.arity();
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

    fn drain_era(&mut self, steps: &mut u64, max_steps: u64, deadline: Option<Instant>) -> bool {
        if !self.accel.enable_eager_era || self.in_drain || self.era_queue.is_empty() {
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
                if (*steps & 255) == 0 && Instant::now() >= dl {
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
                    self.cells[a_id as usize].alive = 0;
                    self.cells[a_id as usize].mates = [PortId::NONE; 3];
                    self.cells[e_id as usize].alive = 0;
                    self.cells[e_id as usize].mates[0] = PortId::NONE;
                    if self.reuse_slots {
                        self.free_list.push(a_id);
                        self.free_list.push(e_id);
                    }
                    let e0 = self.alloc(Tag10::EraNeg, None, false);
                    let e1 = self.alloc(Tag10::EraNeg, None, false);
                    self.link(ep0, PortId::port(e0, 0));
                    self.link(ep1, PortId::port(e1, 0));
                    self.u_commits += 1;
                    self.dead_app_eras += 1;
                    self.era_commits += 1;
                    self.ops += 2;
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
                    self.cells[d_id as usize].alive = 0;
                    self.cells[d_id as usize].mates = [PortId::NONE; 3];
                    self.cells[e_id as usize].alive = 0;
                    self.cells[e_id as usize].mates[0] = PortId::NONE;
                    if self.reuse_slots {
                        self.free_list.push(d_id);
                        self.free_list.push(e_id);
                    }
                    self.link(ep0, epk);
                    self.u_commits += 1;
                    self.solo_shortcuts += 1;
                    self.ops += 1;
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
            if !edge_a[s].is_sock() {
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
            } else if !edge_b[s].is_sock() {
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
        if self.accel.enable_eager_era {
            if fn_m.is_port()
                && fn_m.slot == 0
                && self.cells[fn_m.node as usize].tag == Tag10::EraPos
            {
                self.era_queue.push_back(EraTask::Pair(fn_m.node, nid));
            }
            if self.accel.enable_dead_app
                && out_m.is_port()
                && out_m.slot == 0
                && self.cells[out_m.node as usize].tag == Tag10::EraNeg
            {
                self.era_queue.push_back(EraTask::DeadApp(nid, out_m.node));
            }
        }
        self.ops += 1;
    }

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

        // Accelerator A1: ClosedBox interactions
        if ta == Tag10::ClosedBox {
            if tb == Tag10::EraNeg {
                self.cells[pos_id as usize].alive = 0;
                self.cells[pos_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates[0] = PortId::NONE;
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                self.u_commits += 1;
                self.box_eras += 1;
                self.era_commits += 1;
                self.ops += 1;
                return true;
            }
            if tb == Tag10::DupNeg {
                let tid = ca.orig_id;
                let e1 = cb.mates[1];
                let e2 = cb.mates[2];
                self.cells[pos_id as usize].alive = 0;
                self.cells[pos_id as usize].mates[0] = PortId::NONE;
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates = [PortId::NONE; 3];
                if self.reuse_slots {
                    self.free_list.push(pos_id);
                    self.free_list.push(neg_id);
                }
                let b0 = self.alloc(Tag10::ClosedBox, Some(tid), false);
                let b1 = self.alloc(Tag10::ClosedBox, Some(tid), false);
                self.link(PortId::port(b0, 0), e1);
                self.link(PortId::port(b1, 0), e2);
                self.u_commits += 1;
                self.box_dups += 1;
                self.ops += 2;
                return true;
            }
            self.unbox(pos_id);
            let lm = self.cells[neg_id as usize].mates[0];
            return self.step_one(lm.node, neg_id);
        }

        // Accelerator A2: Bounded dynamic closed-component clone (`Lam >< DupNeg`)
        if ta == Tag10::Lam && tb == Tag10::DupNeg && self.accel.max_dyn_clone > 0 {
            if self.find_closed_component(pos_id, neg_id) {
                let e1 = cb.mates[1];
                let e2 = cb.mates[2];
                self.cells[neg_id as usize].alive = 0;
                self.cells[neg_id as usize].mates = [PortId::NONE; 3];
                if self.reuse_slots {
                    self.free_list.push(neg_id);
                }
                let comp = std::mem::take(&mut self.bfs_vis);
                if self.bfs_o2n.len() < self.cells.len() {
                    self.bfs_o2n.resize(self.cells.len(), u32::MAX);
                }
                let mut ormp: Vec<(u32, u32)> = Vec::new();
                for &u in &comp {
                    let cu = self.cells[u as usize];
                    let noid = if cu.tag.is_dup() {
                        if let Some(&(_, mapped)) = ormp.iter().find(|&&(k, _)| k == cu.orig_id) {
                            Some(mapped)
                        } else {
                            let fresh = self.next_orig;
                            self.next_orig += 1;
                            ormp.push((cu.orig_id, fresh));
                            Some(fresh)
                        }
                    } else if cu.tag == Tag10::ClosedBox {
                        Some(cu.orig_id)
                    } else {
                        None
                    };
                    let solo = (cu.flags & FLAG_DUP_SOLO) != 0;
                    let nu = self.alloc(cu.tag, noid, solo);
                    self.bfs_o2n[u as usize] = nu;
                }
                let clone_root = self.bfs_o2n[pos_id as usize];
                for &u in &comp {
                    let arity = self.cells[u as usize].tag.arity();
                    let start_s = if u == pos_id { 1 } else { 0 };
                    for s in start_s..=arity {
                        let nb = self.cells[u as usize].mates[s];
                        if (u, s as u8) < (nb.node, nb.slot) {
                            let nu = self.bfs_o2n[u as usize];
                            let nv = self.bfs_o2n[nb.node as usize];
                            self.link(PortId::port(nu, s as u8), PortId::port(nv, nb.slot));
                        }
                    }
                }
                self.link(PortId::port(pos_id, 0), e1);
                self.link(PortId::port(clone_root, 0), e2);
                self.u_commits += 1;
                self.dyn_clones += 1;
                self.ops += comp.len() as u64;
                self.bfs_vis = comp;
                return true;
            }
        }

        let b_solo = (cb.flags & FLAG_DUP_SOLO) != 0;

        self.u_commits += 1;
        self.ops += 1;

        self.cells[pos_id as usize].alive = 0;
        self.cells[pos_id as usize].mates[0] = PortId::NONE;
        self.cells[neg_id as usize].alive = 0;
        self.cells[neg_id as usize].mates[0] = PortId::NONE;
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
            self.era_commits += 1;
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
                    false,
                );
                push_p(PortId::sock((base_sock + j) as u32), PortId::port(e, 0));
            }
        } else if ta == Tag10::Lapp && matches!(tb, Tag10::App | Tag10::Frc | Tag10::NfrcNeg) {
            let an = self.alloc(Tag10::App, None, false);
            let cn = self.alloc(tb, None, false);
            push_p(sa[0], PortId::port(an, 1));
            push_p(sa[1], PortId::port(an, 0));
            push_p(PortId::port(an, 2), PortId::port(cn, 0));
            for j in 0..kb {
                push_p(sb[j], PortId::port(cn, (1 + j) as u8));
            }
        } else if ta == Tag10::Lam && tb == Tag10::Frc {
            let ln = self.alloc(Tag10::Lam, None, false);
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
            // tb in (App, Frc, NfrcNeg): DupPos >< App creates paired (DupNeg, DupPos) -> solo = false!
            let c0 = self.alloc(tb, None, false);
            let c1 = self.alloc(tb, None, false);
            push_p(sa[0], PortId::port(c0, 0));
            push_p(sa[1], PortId::port(c1, 0));
            for j in 0..kb {
                let fj = self.alloc(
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
            // ta in (Lam, Lapp): Lapp >< DupNeg preserves `b_solo`; Lam >< DupNeg creates paired DupPos+DupNeg -> solo = false!
            let inherit_solo = ta == Tag10::Lapp && b_solo;
            let c0 = self.alloc(ta, None, false);
            let c1 = self.alloc(ta, None, false);
            push_p(sb[0], PortId::port(c0, 0));
            push_p(sb[1], PortId::port(c1, 0));
            for j in 0..ka {
                let is_dup_pos = ta.aux_pol(j);
                let fj = self.alloc(
                    if is_dup_pos {
                        Tag10::DupPos
                    } else {
                        Tag10::DupNeg
                    },
                    Some(cb.orig_id),
                    !is_dup_pos && inherit_solo,
                );
                push_p(sa[j], PortId::port(fj, 0));
                push_p(PortId::port(fj, 1), PortId::port(c0, (j + 1) as u8));
                push_p(PortId::port(fj, 2), PortId::port(c1, (j + 1) as u8));
            }
        } else if ta == Tag10::Lam && tb == Tag10::NfrcNeg {
            let c0 = self.alloc(Tag10::Lam, None, false);
            let f0 = self.alloc(Tag10::NfrcPos, None, false);
            let f1 = self.alloc(Tag10::NfrcNeg, None, false);
            push_p(sb[0], PortId::port(c0, 0));
            push_p(sa[0], PortId::port(f0, 0));
            push_p(sa[1], PortId::port(f1, 0));
            push_p(PortId::port(f0, 1), PortId::port(c0, 1));
            push_p(PortId::port(f1, 1), PortId::port(c0, 2));
        } else if ta == Tag10::NfrcPos {
            // tb in (App, Frc, DupNeg): NfrcPos >< DupNeg preserves `b_solo`!
            let c0 = self.alloc(
                tb,
                if tb == Tag10::DupNeg {
                    Some(cb.orig_id)
                } else {
                    None
                },
                tb == Tag10::DupNeg && b_solo,
            );
            push_p(sa[0], PortId::port(c0, 0));
            for j in 0..kb {
                let fj = self.alloc(
                    if tb.aux_pol(j) {
                        Tag10::NfrcPos
                    } else {
                        Tag10::NfrcNeg
                    },
                    None,
                    false,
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

    fn whnf_port(
        &mut self,
        start_ep: PortId,
        start_gen: u32,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
    ) -> bool {
        enum WhnfFrame {
            Enter(PortId, u32),
            AfterChild(PortId, u32, u32, u32),
        }
        let mut whnf_stack: Vec<WhnfFrame> = Vec::with_capacity(64);
        whnf_stack.push(WhnfFrame::Enter(start_ep, start_gen));

        while let Some(frame) = whnf_stack.pop() {
            if !self.drain_era(steps, max_steps, deadline) {
                return false;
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
            match frame {
                WhnfFrame::Enter(ep, eg) => {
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
                        (Tag10::Lapp, 0) => {
                            self.force_lapp_in_place(nid);
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                        (Tag10::App, 2) => {
                            let fn_ep = PortId::port(nid, 0);
                            let fm = self.get_mate(fn_ep);
                            if fm.is_port() && fm.slot == 0 {
                                let ft = self.cells[fm.node as usize].tag;
                                if ft == Tag10::Lapp {
                                    self.force_lapp_in_place(fm.node);
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(fn_ep, ngen));
                                } else {
                                    if !self.step_one(fm.node, nid) {
                                        return false;
                                    }
                                    *steps += 1;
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
                            let dm = self.get_mate(p_ep);
                            if dm.is_port() && dm.slot == 0 {
                                let dt = self.cells[dm.node as usize].tag;
                                if dt == Tag10::Lapp {
                                    self.force_lapp_in_place(dm.node);
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                } else {
                                    if !self.step_one(dm.node, nid) {
                                        return false;
                                    }
                                    *steps += 1;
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
                                if !self.step_one(nid, ep.node) {
                                    return false;
                                }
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
                    if self.cells[child_id as usize].alive == 0
                        || self.cell_gen[child_id as usize] != child_gen
                    {
                        whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        continue;
                    }
                    let c_ep = PortId::port(child_id, 0);
                    let cm = self.get_mate(c_ep);
                    if cm.is_port() && cm.slot == 0 {
                        let ct = self.cells[cm.node as usize].tag;
                        if ct == Tag10::Lapp {
                            self.force_lapp_in_place(cm.node);
                            whnf_stack.push(WhnfFrame::AfterChild(ep, eg, child_id, child_gen));
                            whnf_stack.push(WhnfFrame::Enter(c_ep, child_gen));
                        } else {
                            if !self.step_one(cm.node, child_id) {
                                return false;
                            }
                            *steps += 1;
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                    }
                }
            }
        }
        self.drain_era(steps, max_steps, deadline)
    }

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
                    if !self.whnf_port(ep, eg, &mut steps, max_steps, deadline) {
                        return Ok(None);
                    }
                    let nxt = self.get_mate(ep);
                    if !nxt.is_port() {
                        return Err(format!("Layer0 demand-walk hit non-port {:?}", nxt));
                    }
                    let nid = nxt.node;
                    let slot = nxt.slot;
                    if self.cells[nid as usize].tag == Tag10::ClosedBox && slot == 0 {
                        self.unbox(nid);
                        continue;
                    }
                    let ng = self.cell_gen[nid as usize];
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
                                .ok_or_else(|| {
                                    "Missing dup context in Layer0 demand-walk".to_string()
                                })?;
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

    pub fn run(&mut self, max_steps: u64, deadline: Option<Instant>) {
        if self.schedule == Schedule::DemandWalk {
            let _ = self.run_and_readback_demand_walk(max_steps, 5_000_000, deadline);
            return;
        }
        let mut steps = 0u64;
        while steps < max_steps {
            if !self.drain_era(&mut steps, max_steps, deadline) {
                return;
            }
            if steps >= max_steps {
                break;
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
        if let Some(p) = self.pop_active() {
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

    pub fn readback(
        &mut self,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<(TermArena, TermId), String> {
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
                    if self.cells[nid as usize].tag == Tag10::ClosedBox && slot == 0 {
                        self.unbox(nid);
                        continue;
                    }
                    let cell = &self.cells[nid as usize];
                    match (cell.tag, slot) {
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
                            let orig = cell.orig_id;
                            if let Some(pos) = ctx.iter().position(|(o, _)| *o == orig) {
                                ctx[pos].1.push(slot);
                            } else {
                                ctx.push((orig, vec![slot]));
                            }
                            stack.push(Frame::PopCtx(orig));
                            ep = PortId::port(nid, 0);
                        }
                        (Tag10::DupNeg | Tag10::DupPos, 0) => {
                            let orig = cell.orig_id;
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
