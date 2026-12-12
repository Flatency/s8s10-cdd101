//! Layer-0 Unified Fused S8S10 + BipolarAF Interaction Net Engine (`layer0.rs`)
//! — Candidate 101 (`s8s10-cdd101`).
//!
//! Features:
//! - 10-tag S8S10 native core agents + 3-role Lean-verified BipolarAF managers (`MgrPure±`, `MgrTwo±`)
//!   with online `(w_pure=4, w_two=6, rate=21)` potential certificate checking.
//! - Non-blocking `WaitPair` / `WaitBeta` bridge agents whose 4 Layer-0 aux ports remain live and
//!   rewritable concurrently while Layer-1 queries execute.
//! - Inline 5-port adjacency (`ports: [Endpoint; 5]`) + zero-allocation stack contraction (`<= 4` sockets).
//! - Deterministic 1T unified scheduler (`FifoSync`, `LifoSync`, `FifoInterleaved`, `L0Greedy`,
//!   `RandomInterleaved(seed)`) AND genuine Multi-Core Worker-Pool execution (`--threads 2, 4`)!
//! - Exact dyadic-point `readback()`, online reachability audit, and 100% `ERA` RC leak teardown audit.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::Instant;

use crate::bits::{BitCell, BitRef, LocalL1Stats, Pass};
use crate::layer1::{
    L1Config, L1Net1T, L1Order, L1Result, L1Worker, RopeCell, RopeCtx, RopeRef, SharedL1Store,
    ZNode, ZTrieMap,
};
use crate::num256::{FxHashMap, FxHashSet, Rng64};
use crate::term::{TermArena, TermId, TermNode};

pub const POS: bool = true;
pub const NEG: bool = false;

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum CoreTag {
    Lam,
    App,
    LApp,
    Frc,
    NfrcPos,
    NfrcNeg,
    EraPos,
    EraNeg,
    DupPos,
    DupNeg,
}

impl CoreTag {
    #[inline(always)]
    pub const fn principal_pol(self) -> bool {
        match self {
            CoreTag::Lam
            | CoreTag::LApp
            | CoreTag::NfrcPos
            | CoreTag::EraPos
            | CoreTag::DupPos => POS,
            CoreTag::App
            | CoreTag::Frc
            | CoreTag::NfrcNeg
            | CoreTag::EraNeg
            | CoreTag::DupNeg => NEG,
        }
    }

    #[inline(always)]
    pub const fn aux_arity(self) -> usize {
        match self {
            CoreTag::EraPos | CoreTag::EraNeg => 0,
            CoreTag::Frc | CoreTag::NfrcPos | CoreTag::NfrcNeg => 1,
            CoreTag::Lam | CoreTag::App | CoreTag::LApp | CoreTag::DupPos | CoreTag::DupNeg => 2,
        }
    }

    #[inline(always)]
    pub const fn aux_pol(self, idx: usize) -> bool {
        match (self, idx) {
            (CoreTag::Lam, 0) => POS,
            (CoreTag::Lam, 1) => NEG,
            (CoreTag::App, 0) => NEG,
            (CoreTag::App, 1) => POS,
            (CoreTag::LApp, 0) => NEG,
            (CoreTag::LApp, 1) => NEG,
            (CoreTag::Frc, 0) => POS,
            (CoreTag::NfrcNeg, 0) => POS,
            (CoreTag::NfrcPos, 0) => NEG,
            (CoreTag::DupNeg, 0) => POS,
            (CoreTag::DupNeg, 1) => POS,
            (CoreTag::DupPos, 0) => NEG,
            (CoreTag::DupPos, 1) => NEG,
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    pub const fn is_dup(self) -> bool {
        matches!(self, CoreTag::DupPos | CoreTag::DupNeg)
    }

    #[inline(always)]
    pub const fn is_era(self) -> bool {
        matches!(self, CoreTag::EraPos | CoreTag::EraNeg)
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Endpoint {
    Unlinked,
    Root,
    Port(u32, u8),
    Sock(u8),
}

pub enum CellKind {
    Core {
        tag: CoreTag,
        p_acc: RopeRef,
        accs: [RopeRef; 2],
        traj: Option<RopeRef>,
        orig_id: i64,
    },
    Mgr {
        orient: bool,
        fwd: RopeRef,
        bwd: RopeRef,
    },
    WaitBeta {
        w_ab: RopeRef,
        accs_a: [RopeRef; 2],
        accs_b: [RopeRef; 2],
    },
    WaitPair {
        w_ab: RopeRef,
        traj_a: RopeRef,
        traj_b: RopeRef,
        accs_a: [RopeRef; 2],
        accs_b: [RopeRef; 2],
        orig_a: i64,
        orig_b: i64,
    },
}

pub struct L0Cell {
    pub kind: CellKind,
    /// Inline adjacency table: slot 0 = principal (for core/mgr), slots 1..=4 = aux ports.
    pub ports: [Endpoint; 5],
}

impl L0Cell {
    #[inline]
    pub fn principal_pol(&self) -> bool {
        match &self.kind {
            CellKind::Core { tag, .. } => tag.principal_pol(),
            CellKind::Mgr { orient, .. } => *orient,
            CellKind::WaitBeta { .. } | CellKind::WaitPair { .. } => {
                panic!("Wait node has Layer-1 principal port, not Layer-0")
            }
        }
    }

    #[inline]
    pub fn mgr_potential(&self) -> i64 {
        match &self.kind {
            CellKind::Mgr { bwd, .. } => {
                if bwd.is_id() {
                    4
                } else {
                    6
                }
            }
            _ => 0,
        }
    }

    #[inline]
    pub fn aux_arity(&self) -> usize {
        match &self.kind {
            CellKind::Core { tag, .. } => tag.aux_arity(),
            CellKind::Mgr { .. } => 1,
            CellKind::WaitBeta { .. } | CellKind::WaitPair { .. } => 4,
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Schedule1T {
    FifoSync,
    LifoSync,
    FifoInterleaved,
    L0Greedy,
    RandomInterleaved(u64),
}

#[derive(Clone, Debug, Default)]
pub struct IN4INStats {
    pub u_commits: u64,
    pub l0_silent_steps: u64,
    pub l0_wait_spawns: u64,
    pub l0_wait_wakes: u64,
    pub beta_commits: u64,
    pub dup_ann: u64,
    pub dup_comm: u64,
    pub dup_app: u64,
    pub dup_lam: u64,
    pub dup_lapp: u64,
    pub era_commits: u64,
    pub born_managers: u64,
    pub cert_violations: u64,
    pub max_potential: i64,
    pub max_live_l0: usize,
    pub max_live_managers: usize,
    pub l0_steps_while_query_in_flight: u64,
    pub max_l0_avail_while_in_flight: usize,
    pub max_concurrent_wait_nodes: usize,
    pub mt_dispatched_queries: u64,
    pub mt_worker_executed_queries: u64,
    pub mt_inline_fast_queries: u64,
    pub halted: bool,
    pub wall_ms: f64,
}

#[derive(Clone, Debug)]
pub struct ReachabilityAudit {
    pub live_ropes: usize,
    pub reachable_ropes: usize,
    pub unreachable_ropes: usize,
    pub live_bits: usize,
    pub reachable_bits: usize,
    pub unreachable_bits: usize,
    pub unreachable_total: usize,
    pub zero_online_leaks: bool,
}

#[derive(Clone, Debug)]
pub struct TeardownAudit {
    pub allocated_memo_cells: u64,
    pub reclaimed_memo_cells: u64,
    pub live_memo_cells_after_teardown: usize,
    pub live_rope_cells_after_teardown: usize,
    pub live_bit_cells_after_teardown: usize,
    pub live_l1_agents_after_teardown: usize,
    pub rope_dir_size: usize,
    pub bit_dir_size: usize,
    pub max_live_memo_cells: usize,
    pub max_live_l1_agents: usize,
    pub leak_free: bool,
}

// =============================================================================
// Stack-Allocated Contraction Scratch (`<= 4` Sockets, ZERO Heap Allocations!)
// =============================================================================

struct ContractBuf {
    num_socks: usize,
    sock_outer: [Endpoint; 4],
    pending: [(Endpoint, Endpoint); 16],
    pending_len: usize,
}

impl ContractBuf {
    #[inline]
    fn new(num_socks: usize, sock_outer: [Endpoint; 4]) -> Self {
        Self {
            num_socks,
            sock_outer,
            pending: [(Endpoint::Unlinked, Endpoint::Unlinked); 16],
            pending_len: 0,
        }
    }

    #[inline]
    fn patch(&mut self, u: Endpoint, v: Endpoint) {
        self.pending[self.pending_len] = (u, v);
        self.pending_len += 1;
    }
}

// =============================================================================
// Multi-Core Layer-1 Task Queue & Worker Pool (`MtL1Channel`)
// =============================================================================

enum MtTask {
    Pair {
        p_ja: RopeRef,
        p_b: RopeRef,
        wait_id: u32,
    },
    Beta {
        w_ab: RopeRef,
        wait_id: u32,
    },
    Shutdown,
}

struct MtSharedQueue {
    tasks: Mutex<(VecDeque<MtTask>, usize)>,
    task_cvar: Condvar,
    task_count: AtomicUsize,
    results: Mutex<(Vec<L1Result>, bool)>,
    result_cvar: Condvar,
    result_count: AtomicUsize,
    shutdown: AtomicBool,
}

impl MtSharedQueue {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            tasks: Mutex::new((VecDeque::with_capacity(256), 0)),
            task_cvar: Condvar::new(),
            task_count: AtomicUsize::new(0),
            results: Mutex::new((Vec::with_capacity(256), false)),
            result_cvar: Condvar::new(),
            result_count: AtomicUsize::new(0),
            shutdown: AtomicBool::new(false),
        })
    }

    #[inline]
    fn push_task(&self, task: MtTask) {
        let need_wake = {
            let mut g = self.tasks.lock().unwrap();
            g.0.push_back(task);
            g.1 > 0
        };
        self.task_count.fetch_add(1, Ordering::Release);
        if need_wake {
            self.task_cvar.notify_one();
        }
    }

    #[inline]
    fn try_pop_task(&self) -> Option<MtTask> {
        if self.task_count.load(Ordering::Acquire) == 0 {
            return None;
        }
        let mut g = self.tasks.lock().unwrap();
        let t = g.0.pop_front();
        if t.is_some() {
            self.task_count.fetch_sub(1, Ordering::AcqRel);
        }
        t
    }

    fn pop_task_blocking(&self) -> MtTask {
        for _ in 0..128 {
            if self.task_count.load(Ordering::Acquire) > 0 || self.shutdown.load(Ordering::Acquire) {
                break;
            }
            std::hint::spin_loop();
        }
        let mut g = self.tasks.lock().unwrap();
        loop {
            if let Some(t) = g.0.pop_front() {
                self.task_count.fetch_sub(1, Ordering::AcqRel);
                return t;
            }
            if self.shutdown.load(Ordering::Acquire) {
                return MtTask::Shutdown;
            }
            g.1 += 1;
            g = self.task_cvar.wait(g).unwrap();
            g.1 -= 1;
        }
    }

    #[inline]
    fn push_result(&self, res: L1Result) {
        let need_wake = {
            let mut g = self.results.lock().unwrap();
            g.0.push(res);
            g.1
        };
        self.result_count.fetch_add(1, Ordering::Release);
        if need_wake {
            self.result_cvar.notify_one();
        }
    }

    #[inline]
    fn drain_results(&self, out: &mut Vec<L1Result>) {
        if self.result_count.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut g = self.results.lock().unwrap();
        if !g.0.is_empty() {
            let n = g.0.len();
            out.append(&mut g.0);
            self.result_count.fetch_sub(n, Ordering::AcqRel);
        }
    }

    fn wait_for_result(&self, out: &mut Vec<L1Result>) {
        for _ in 0..128 {
            if self.result_count.load(Ordering::Acquire) > 0 {
                self.drain_results(out);
                if !out.is_empty() {
                    return;
                }
            }
            std::hint::spin_loop();
        }
        let mut g = self.results.lock().unwrap();
        while g.0.is_empty() {
            g.1 = true;
            g = self.result_cvar.wait(g).unwrap();
            g.1 = false;
        }
        let n = g.0.len();
        out.append(&mut g.0);
        self.result_count.fetch_sub(n, Ordering::AcqRel);
    }
}

// =============================================================================
// Main Unified Fused Two-Layer S8S10-IN4IN Machine (`IN4INMachine`)
// =============================================================================

pub struct IN4INMachine {
    pub l1: L1Net1T,
    pub cells: Vec<Option<L0Cell>>,
    free_ids: Vec<u32>,
    live_l0: usize,
    next_orig_id: i64,
    pub root_mate: Endpoint,
    active_deque: VecDeque<(u32, u32)>,
    prio_buckets: [VecDeque<(u32, u32)>; 4],
    pub use_demand_prio: bool,
    ready_waits: VecDeque<(u32, bool)>,
    pub closed_loops: u64,
    current_potential: i64,
    live_managers: usize,
    live_waits: usize,
    pub stats: IN4INStats,
    mt_dispatch_sink: Option<Arc<MtSharedQueue>>,
}

impl IN4INMachine {
    pub fn new(config: L1Config) -> Self {
        let store = SharedL1Store::new(config);
        Self {
            l1: L1Net1T::new(store),
            cells: Vec::with_capacity(256),
            free_ids: Vec::with_capacity(64),
            live_l0: 0,
            next_orig_id: 0,
            root_mate: Endpoint::Unlinked,
            active_deque: VecDeque::with_capacity(256),
            prio_buckets: [
                VecDeque::new(),
                VecDeque::new(),
                VecDeque::new(),
                VecDeque::new(),
            ],
            use_demand_prio: false,
            ready_waits: VecDeque::with_capacity(64),
            closed_loops: 0,
            current_potential: 0,
            live_managers: 0,
            live_waits: 0,
            stats: IN4INStats::default(),
            mt_dispatch_sink: None,
        }
    }

    #[inline]
    fn record_l0_peak(&mut self) {
        if self.live_l0 > self.stats.max_live_l0 {
            self.stats.max_live_l0 = self.live_l0;
        }
        if self.live_managers > self.stats.max_live_managers {
            self.stats.max_live_managers = self.live_managers;
        }
    }

    fn alloc_slot(&mut self, cell: L0Cell) -> u32 {
        let id = if let Some(slot) = self.free_ids.pop() {
            self.cells[slot as usize] = Some(cell);
            slot
        } else {
            let slot = self.cells.len() as u32;
            self.cells.push(Some(cell));
            slot
        };
        self.live_l0 += 1;
        self.record_l0_peak();
        id
    }

    pub fn alloc_core(
        &mut self,
        tag: CoreTag,
        p_acc: RopeRef,
        accs: [RopeRef; 2],
        traj: Option<RopeRef>,
        lvl: Option<i64>,
        orig_id: Option<i64>,
    ) -> u32 {
        let own_traj = if tag.is_dup() {
            if let Some(t) = traj {
                Some(t)
            } else {
                let lv = lvl.expect("dup node requires traj or lvl");
                if lv == 0 {
                    Some(RopeRef::Id)
                } else {
                    Some(self.l1.ctx().mk_bshift(0, lv, false))
                }
            }
        } else {
            debug_assert!(traj.is_none());
            None
        };
        let oid = if tag.is_dup() {
            match orig_id {
                Some(v) => v,
                None => {
                    let v = self.next_orig_id;
                    self.next_orig_id += 1;
                    v
                }
            }
        } else {
            -1
        };
        self.alloc_slot(L0Cell {
            kind: CellKind::Core {
                tag,
                p_acc,
                accs,
                traj: own_traj,
                orig_id: oid,
            },
            ports: [Endpoint::Unlinked; 5],
        })
    }

    pub fn alloc_mgr(&mut self, orient: bool, fwd: RopeRef, bwd: RopeRef) -> u32 {
        let cell = L0Cell {
            kind: CellKind::Mgr { orient, fwd, bwd },
            ports: [Endpoint::Unlinked; 5],
        };
        let pot = cell.mgr_potential();
        self.live_managers += 1;
        self.current_potential += pot;
        self.alloc_slot(cell)
    }

    fn pop_node(&mut self, nid: u32) -> L0Cell {
        let cell = self.cells[nid as usize].take().expect("popped dead L0 cell");
        self.free_ids.push(nid);
        self.live_l0 -= 1;
        match &cell.kind {
            CellKind::Mgr { .. } => {
                self.live_managers -= 1;
                self.current_potential -= cell.mgr_potential();
            }
            CellKind::WaitBeta { .. } | CellKind::WaitPair { .. } => {
                self.live_waits -= 1;
            }
            CellKind::Core { .. } => {}
        }
        cell
    }

    fn release_cell_ropes(&mut self, cell: L0Cell) {
        match cell.kind {
            CellKind::Core {
                p_acc,
                accs: [a0, a1],
                traj,
                ..
            } => {
                self.l1.era.push_rope_era(p_acc);
                self.l1.era.push_rope_era(a0);
                self.l1.era.push_rope_era(a1);
                if let Some(t) = traj {
                    self.l1.era.push_rope_era(t);
                }
            }
            CellKind::Mgr { fwd, bwd, .. } => {
                self.l1.era.push_rope_era(fwd);
                self.l1.era.push_rope_era(bwd);
            }
            CellKind::WaitBeta {
                w_ab,
                accs_a: [aa0, aa1],
                accs_b: [ab0, ab1],
            } => {
                self.l1.era.push_rope_era(w_ab);
                self.l1.era.push_rope_era(aa0);
                self.l1.era.push_rope_era(aa1);
                self.l1.era.push_rope_era(ab0);
                self.l1.era.push_rope_era(ab1);
            }
            CellKind::WaitPair {
                w_ab,
                traj_a,
                traj_b,
                accs_a: [aa0, aa1],
                accs_b: [ab0, ab1],
                ..
            } => {
                self.l1.era.push_rope_era(w_ab);
                self.l1.era.push_rope_era(traj_a);
                self.l1.era.push_rope_era(traj_b);
                self.l1.era.push_rope_era(aa0);
                self.l1.era.push_rope_era(aa1);
                self.l1.era.push_rope_era(ab0);
                self.l1.era.push_rope_era(ab1);
            }
        }
    }

    #[inline]
    fn set_mate(&mut self, ep: Endpoint, target: Endpoint) {
        match ep {
            Endpoint::Root => self.root_mate = target,
            Endpoint::Port(nid, slot) => {
                self.cells[nid as usize].as_mut().unwrap().ports[slot as usize] = target;
            }
            _ => panic!("set_mate on invalid endpoint {:?}", ep),
        }
    }

    #[inline]
    fn get_mate(&self, ep: Endpoint) -> Endpoint {
        match ep {
            Endpoint::Root => self.root_mate,
            Endpoint::Port(nid, slot) => {
                self.cells[nid as usize].as_ref().unwrap().ports[slot as usize]
            }
            _ => panic!("get_mate on invalid endpoint {:?}", ep),
        }
    }

    #[inline]
    fn pair_bucket(&self, pos_id: u32, neg_id: u32) -> usize {
        let ca = self.cells[pos_id as usize].as_ref().unwrap();
        let cb = self.cells[neg_id as usize].as_ref().unwrap();
        match (&ca.kind, &cb.kind) {
            (CellKind::Mgr { .. }, _) | (_, CellKind::Mgr { .. }) => 0,
            (CellKind::Core { tag: ta, .. }, CellKind::Core { tag: tb, .. }) => match (ta, tb) {
                (CoreTag::EraPos, _) | (_, CoreTag::EraNeg) => 0,
                (CoreTag::NfrcPos, CoreTag::NfrcNeg) | (CoreTag::Lam, CoreTag::Frc) => 0,
                (CoreTag::Lam, CoreTag::App)
                | (CoreTag::LApp, CoreTag::App)
                | (CoreTag::LApp, CoreTag::Frc)
                | (CoreTag::LApp, CoreTag::NfrcNeg) => 1,
                (CoreTag::Lam, CoreTag::NfrcNeg)
                | (CoreTag::NfrcPos, CoreTag::App)
                | (CoreTag::NfrcPos, CoreTag::Frc) => 2,
                _ => 3,
            },
            _ => 3,
        }
    }

    #[inline]
    fn has_active_l0(&self) -> bool {
        if self.use_demand_prio {
            !self.prio_buckets[0].is_empty()
                || !self.prio_buckets[1].is_empty()
                || !self.prio_buckets[2].is_empty()
                || !self.prio_buckets[3].is_empty()
        } else {
            !self.active_deque.is_empty()
        }
    }

    #[inline]
    fn pop_active_l0_fifo(&mut self) -> (u32, u32) {
        if self.use_demand_prio {
            for b in 0..4 {
                if let Some(p) = self.prio_buckets[b].pop_front() {
                    return p;
                }
            }
            unreachable!()
        } else {
            self.active_deque.pop_front().unwrap()
        }
    }

    #[inline]
    pub fn link(&mut self, a: Endpoint, b: Endpoint) {
        if a == b {
            self.closed_loops += 1;
            return;
        }
        self.set_mate(a, b);
        self.set_mate(b, a);
        if let (Endpoint::Port(na, 0), Endpoint::Port(nb, 0)) = (a, b) {
            let pa = self.cells[na as usize].as_ref().unwrap().principal_pol();
            let pb = self.cells[nb as usize].as_ref().unwrap().principal_pol();
            debug_assert!(pa != pb, "Same polarity principal link: {:?} -- {:?}", a, b);
            let pair = if pa == POS { (na, nb) } else { (nb, na) };
            if self.use_demand_prio {
                let bk = self.pair_bucket(pair.0, pair.1);
                self.prio_buckets[bk].push_back(pair);
            } else {
                self.active_deque.push_back(pair);
            }
        }
    }

    // =========================================================================
    // Compilation (Closed Lambda-Term -> BipolarAF S8S10 Net with Pure Wires)
    // =========================================================================

    pub fn compile_term(&mut self, arena: &TermArena, root: TermId) -> usize {
        self.compile_term_with_placement(arena, root, false)
    }

    pub fn compile_term_with_placement(
        &mut self,
        arena: &TermArena,
        root: TermId,
        all_lapp: bool,
    ) -> usize {
        assert!(arena.is_closed(root), "IN4INMachine requires a closed lambda-term");

        #[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
        enum Joint {
            V(u32),
            Ep(Endpoint, bool),
        }

        let mut adj: FxHashMap<Joint, Vec<(Joint, RopeRef)>> = FxHashMap::default();
        let mut vid_counter = 0u32;

        fn vlink(
            adj: &mut FxHashMap<Joint, Vec<(Joint, RopeRef)>>,
            l1: &mut L1Net1T,
            a: Joint,
            b: Joint,
            w: RopeRef,
        ) {
            let w_rev = l1.ctx().mk_rev(Pass::Share(&w));
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, w_rev));
        }

        fn enc(
            m: &mut IN4INMachine,
            adj: &mut FxHashMap<Joint, Vec<(Joint, RopeRef)>>,
            vid_counter: &mut u32,
            arena: &TermArena,
            t: TermId,
            all_lapp: bool,
        ) -> (Joint, FxHashMap<u32, (Joint, i64)>) {
            match arena.get(t) {
                TermNode::Var(idx) => {
                    *vid_counter += 1;
                    let j1 = Joint::V(*vid_counter);
                    *vid_counter += 1;
                    let j2 = Joint::V(*vid_counter);
                    vlink(adj, &mut m.l1, j1, j2, RopeRef::Id);
                    let mut fvs = FxHashMap::default();
                    fvs.insert(idx, (j2, 0));
                    (j1, fvs)
                }
                TermNode::Lam(body) => {
                    let (body_root, body_fvs) = enc(m, adj, vid_counter, arena, body, all_lapp);
                    let l = m.alloc_core(CoreTag::Lam, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                    vlink(adj, &mut m.l1, Joint::Ep(Endpoint::Port(l, 2), NEG), body_root, RopeRef::Id);
                    if let Some(&(j0, cnt0)) = body_fvs.get(&0) {
                        let w0 = if cnt0 <= 0 {
                            RopeRef::Id
                        } else {
                            m.l1.ctx().mk_bshift(0, cnt0, false)
                        };
                        vlink(adj, &mut m.l1, Joint::Ep(Endpoint::Port(l, 1), POS), j0, w0);
                    } else {
                        let e = m.alloc_core(CoreTag::EraNeg, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                        vlink(
                            adj,
                            &mut m.l1,
                            Joint::Ep(Endpoint::Port(l, 1), POS),
                            Joint::Ep(Endpoint::Port(e, 0), NEG),
                            RopeRef::Id,
                        );
                    }
                    let mut out_fvs = FxHashMap::default();
                    for (k, (vj, cnt)) in body_fvs {
                        if k > 0 {
                            out_fvs.insert(k - 1, (vj, cnt + 1));
                        }
                    }
                    (Joint::Ep(Endpoint::Port(l, 0), POS), out_fvs)
                }
                TermNode::App(f, arg) => {
                    let (fn_root, fn_fvs) = enc(m, adj, vid_counter, arena, f, all_lapp);
                    let (arg_root, arg_fvs) = enc(m, adj, vid_counter, arena, arg, all_lapp);
                    let active = !all_lapp;
                    let a = m.alloc_core(
                        if active { CoreTag::App } else { CoreTag::LApp },
                        RopeRef::Id,
                        [RopeRef::Id, RopeRef::Id],
                        None,
                        None,
                        None,
                    );
                    vlink(
                        adj,
                        &mut m.l1,
                        Joint::Ep(Endpoint::Port(a, if active { 0 } else { 2 }), NEG),
                        fn_root,
                        RopeRef::Id,
                    );
                    vlink(adj, &mut m.l1, Joint::Ep(Endpoint::Port(a, 1), NEG), arg_root, RopeRef::Id);
                    let mut out_fvs = FxHashMap::default();
                    for (&x, &jc) in &fn_fvs {
                        if !arg_fvs.contains_key(&x) {
                            out_fvs.insert(x, jc);
                        }
                    }
                    for (x, (aj, acnt)) in arg_fvs {
                        if let Some(&(fj, fcnt)) = fn_fvs.get(&x) {
                            let dp = m.alloc_core(
                                CoreTag::DupNeg,
                                RopeRef::Id,
                                [RopeRef::Id, RopeRef::Id],
                                None,
                                Some(x as i64),
                                None,
                            );
                            let wf = if fcnt <= 0 {
                                RopeRef::Id
                            } else {
                                m.l1.ctx().mk_bshift(0, fcnt, false)
                            };
                            let wa = if acnt <= 0 {
                                RopeRef::Id
                            } else {
                                m.l1.ctx().mk_bshift(0, acnt, false)
                            };
                            vlink(adj, &mut m.l1, Joint::Ep(Endpoint::Port(dp, 1), POS), fj, wf);
                            vlink(adj, &mut m.l1, Joint::Ep(Endpoint::Port(dp, 2), POS), aj, wa);
                            out_fvs.insert(x, (Joint::Ep(Endpoint::Port(dp, 0), NEG), 0));
                        } else {
                            out_fvs.insert(x, (aj, acnt));
                        }
                    }
                    (Joint::Ep(Endpoint::Port(a, if active { 2 } else { 0 }), POS), out_fvs)
                }
            }
        }

        let (root_joint, fvs) = enc(self, &mut adj, &mut vid_counter, arena, root, all_lapp);
        assert!(fvs.is_empty());
        let rd = self.alloc_core(
            CoreTag::NfrcNeg,
            RopeRef::Id,
            [RopeRef::Id, RopeRef::Id],
            None,
            None,
            None,
        );
        vlink(&mut adj, &mut self.l1, Joint::Ep(Endpoint::Root, NEG), Joint::Ep(Endpoint::Port(rd, 1), POS), RopeRef::Id);
        vlink(&mut adj, &mut self.l1, Joint::Ep(Endpoint::Port(rd, 0), NEG), root_joint, RopeRef::Id);

        let keys: Vec<Joint> = adj.keys().copied().collect();
        let mut visited_eps: FxHashSet<Endpoint> = FxHashSet::default();
        for j in keys {
            let (ep1, pol1) = match j {
                Joint::Ep(ep, pol) => (ep, pol),
                Joint::V(_) => continue,
            };
            if visited_eps.contains(&ep1) {
                continue;
            }
            let (mut prev, mut curr, mut acc) = {
                let (nxt, ref w_edge) = adj[&j][0];
                (j, nxt, w_edge.clone())
            };
            while matches!(curr, Joint::V(_)) {
                let (nxt, ws) = {
                    let nbrs = &adj[&curr];
                    if nbrs[0].0 == prev {
                        (nbrs[1].0, nbrs[1].1.clone())
                    } else {
                        (nbrs[0].0, nbrs[0].1.clone())
                    }
                };
                acc = self.l1.ctx().mk_cat(Pass::Move(acc), Pass::Move(ws), 0);
                prev = curr;
                curr = nxt;
            }
            let ep2 = match curr {
                Joint::Ep(ep, _) => ep,
                Joint::V(_) => unreachable!(),
            };
            visited_eps.insert(ep1);
            visited_eps.insert(ep2);
            if acc.is_id() {
                self.link(ep1, ep2);
            } else if let Endpoint::Port(n1, s1) = ep1 {
                let can_put1 = s1 >= 1
                    && match &self.cells[n1 as usize].as_ref().unwrap().kind {
                        CellKind::Core { accs, .. } => accs[(s1 - 1) as usize].is_id(),
                        _ => false,
                    };
                if can_put1 {
                    if let CellKind::Core { accs, .. } =
                        &mut self.cells[n1 as usize].as_mut().unwrap().kind
                    {
                        self.l1.ctx().note_move_rope(&acc);
                        accs[(s1 - 1) as usize] = acc;
                    }
                    self.link(ep1, ep2);
                } else {
                    self.attach_compiled_wire(ep1, pol1, ep2, acc);
                }
            } else {
                self.attach_compiled_wire(ep1, pol1, ep2, acc);
            }
        }

        for (_, edges) in adj.drain() {
            for (_, w) in edges {
                self.l1.era.push_rope_era(w);
            }
        }
        self.l1.drain_era();
        self.live_l0
    }

    fn attach_compiled_wire(&mut self, ep1: Endpoint, pol1: bool, ep2: Endpoint, acc: RopeRef) {
        if let Endpoint::Port(n2, s2) = ep2 {
            let can_put2 = s2 >= 1
                && match &self.cells[n2 as usize].as_ref().unwrap().kind {
                    CellKind::Core { accs, .. } => accs[(s2 - 1) as usize].is_id(),
                    _ => false,
                };
            if can_put2 {
                let rev_acc = self.l1.ctx().mk_rev(Pass::Move(acc));
                if let CellKind::Core { accs, .. } =
                    &mut self.cells[n2 as usize].as_mut().unwrap().kind
                {
                    accs[(s2 - 1) as usize] = rev_acc;
                }
                self.link(ep1, ep2);
                return;
            }
        }
        let m = self.alloc_mgr(pol1, acc, RopeRef::Id);
        self.link(ep1, Endpoint::Port(m, 1));
        self.link(Endpoint::Port(m, 0), ep2);
    }

    // =========================================================================
    // Zero-Allocation Stack Contraction Helpers (`begin_contract` / `end_contract`)
    // =========================================================================

    fn begin_contract(&mut self, pos_id: u32, neg_id: u32) -> (L0Cell, L0Cell, ContractBuf, usize, usize) {
        let a = self.pop_node(pos_id);
        let b = self.pop_node(neg_id);
        debug_assert_eq!(a.ports[0], Endpoint::Port(neg_id, 0));
        debug_assert_eq!(b.ports[0], Endpoint::Port(pos_id, 0));
        let ka = a.aux_arity();
        let kb = b.aux_arity();
        let total = ka + kb;

        let map_to_sock = |ep: Endpoint| -> Option<Endpoint> {
            if let Endpoint::Port(nid, s) = ep {
                if s >= 1 {
                    if nid == pos_id && (s as usize) <= ka {
                        return Some(Endpoint::Sock(s - 1));
                    }
                    if nid == neg_id && (s as usize) <= kb {
                        return Some(Endpoint::Sock((ka + (s as usize) - 1) as u8));
                    }
                }
            }
            None
        };

        let mut sock_outer = [Endpoint::Unlinked; 4];
        for i in 0..ka {
            let other = a.ports[i + 1];
            if let Some(sk) = map_to_sock(other) {
                sock_outer[i] = sk;
            } else {
                sock_outer[i] = other;
            }
        }
        for j in 0..kb {
            let other = b.ports[j + 1];
            if let Some(sk) = map_to_sock(other) {
                sock_outer[ka + j] = sk;
            } else {
                sock_outer[ka + j] = other;
            }
        }
        (a, b, ContractBuf::new(total, sock_outer), ka, kb)
    }

    fn begin_contract_wait(&mut self, wait_id: u32) -> (L0Cell, ContractBuf) {
        let w = self.pop_node(wait_id);
        let mut sock_outer = [Endpoint::Unlinked; 4];
        for i in 0..4 {
            let other = w.ports[i + 1];
            if let Endpoint::Port(nid, s) = other {
                if nid == wait_id && (1..=4).contains(&s) {
                    sock_outer[i] = Endpoint::Sock(s - 1);
                    continue;
                }
            }
            sock_outer[i] = other;
        }
        (w, ContractBuf::new(4, sock_outer))
    }

    fn end_contract(&mut self, buf: &ContractBuf) {
        let n = buf.num_socks;
        let mut sock_inner = [Endpoint::Unlinked; 4];
        let mut inner_set = [false; 4];
        for i in 0..buf.pending_len {
            let (u, v) = buf.pending[i];
            match (u, v) {
                (Endpoint::Sock(su), Endpoint::Sock(sv)) => {
                    sock_inner[su as usize] = Endpoint::Sock(sv);
                    inner_set[su as usize] = true;
                    sock_inner[sv as usize] = Endpoint::Sock(su);
                    inner_set[sv as usize] = true;
                }
                (Endpoint::Sock(su), other) => {
                    sock_inner[su as usize] = other;
                    inner_set[su as usize] = true;
                }
                (other, Endpoint::Sock(sv)) => {
                    sock_inner[sv as usize] = other;
                    inner_set[sv as usize] = true;
                }
                (a, b) => {
                    self.link(a, b);
                }
            }
        }

        // Each socket `s in 0..n` has two neighbors: `sock_outer[s]` and `sock_inner[s]`.
        // Trace chains starting from non-socket endpoints (at most 4 sockets!).
        let mut visited_sock = [false; 4];
        for s in 0..n {
            debug_assert!(inner_set[s], "Socket {} not patched during contraction!", s);
            for start_from_outer in [true, false] {
                let start_ep = if start_from_outer {
                    buf.sock_outer[s]
                } else {
                    sock_inner[s]
                };
                if matches!(start_ep, Endpoint::Sock(_)) {
                    continue;
                }
                if visited_sock[s] {
                    continue;
                }
                // Walk from `start_ep` into socket `s`
                let mut prev = start_ep;
                let mut cur_s = s;
                let end_ep = loop {
                    visited_sock[cur_s] = true;
                    let nxt = if buf.sock_outer[cur_s] == prev {
                        sock_inner[cur_s]
                    } else {
                        buf.sock_outer[cur_s]
                    };
                    match nxt {
                        Endpoint::Sock(ns) => {
                            prev = Endpoint::Sock(cur_s as u8);
                            cur_s = ns as usize;
                        }
                        other => break other,
                    }
                };
                self.link(start_ep, end_ep);
            }
        }
        // Any remaining unvisited socket belongs to a closed socket-only loop
        for s in 0..n {
            if !visited_sock[s] {
                self.closed_loops += 1;
                let mut cur = s;
                let mut prev = Endpoint::Unlinked;
                while !visited_sock[cur] {
                    visited_sock[cur] = true;
                    let n1 = buf.sock_outer[cur];
                    let n2 = sock_inner[cur];
                    let nxt = if n1 == prev { n2 } else { n1 };
                    prev = Endpoint::Sock(cur as u8);
                    if let Endpoint::Sock(ns) = nxt {
                        cur = ns as usize;
                    } else {
                        break;
                    }
                }
            }
        }
    }

    fn emit_wire_pure(
        &mut self,
        buf: &mut ContractBuf,
        ep_from: Endpoint,
        pol_from: bool,
        ep_to: Endpoint,
        w_from_to: RopeRef,
        born: &mut u64,
    ) {
        if w_from_to.is_id() {
            buf.patch(ep_from, ep_to);
            return;
        }
        self.l1.ctx().note_move_rope(&w_from_to);
        let m = self.alloc_mgr(pol_from, w_from_to, RopeRef::Id);
        *born += 1;
        buf.patch(ep_from, Endpoint::Port(m, 1));
        buf.patch(Endpoint::Port(m, 0), ep_to);
    }

    fn emit_wire_fused(
        &mut self,
        buf: &mut ContractBuf,
        ep_a: Endpoint,
        pol_a: bool,
        acc_a: RopeRef,
        w_mid: Pass<'_, RopeRef>,
        ep_b: Endpoint,
        acc_b: RopeRef,
        born: &mut u64,
    ) {
        let fwd_part = self.l1.ctx().mk_cat(w_mid, Pass::Move(acc_b), 0);
        if acc_a.is_id() {
            if fwd_part.is_id() {
                buf.patch(ep_a, ep_b);
            } else {
                self.l1.ctx().note_move_rope(&fwd_part);
                let m = self.alloc_mgr(pol_a, fwd_part, RopeRef::Id);
                *born += 1;
                buf.patch(ep_a, Endpoint::Port(m, 1));
                buf.patch(Endpoint::Port(m, 0), ep_b);
            }
            return;
        }
        if fwd_part.is_id() {
            self.l1.ctx().note_move_rope(&acc_a);
            let m = self.alloc_mgr(!pol_a, acc_a, RopeRef::Id);
            *born += 1;
            buf.patch(ep_a, Endpoint::Port(m, 0));
            buf.patch(Endpoint::Port(m, 1), ep_b);
            return;
        }
        let bwd_part = self.l1.ctx().mk_rev(Pass::Move(acc_a));
        if RopeCtx::is_mirror(&bwd_part, &fwd_part) {
            self.l1.era.push_rope_era(fwd_part);
            self.l1.era.push_rope_era(bwd_part);
            buf.patch(ep_a, ep_b);
            return;
        }
        self.l1.ctx().note_move_rope(&fwd_part);
        self.l1.ctx().note_move_rope(&bwd_part);
        let m = self.alloc_mgr(pol_a, fwd_part, bwd_part);
        *born += 1;
        buf.patch(ep_a, Endpoint::Port(m, 1));
        buf.patch(Endpoint::Port(m, 0), ep_b);
    }

    fn absorb_mgr_into_core(
        &mut self,
        buf: &mut ContractBuf,
        mgr: L0Cell,
        ext_m: Endpoint,
        core: L0Cell,
        ext_c_start: u8,
        ext_c_len: usize,
        born: &mut u64,
    ) {
        let (orient, fwd, bwd) = match mgr.kind {
            CellKind::Mgr { orient, fwd, bwd } => (orient, fwd, bwd),
            _ => unreachable!(),
        };
        let (tag, p_acc, accs, traj, orig_id) = match core.kind {
            CellKind::Core {
                tag,
                p_acc,
                accs,
                traj,
                orig_id,
            } => (tag, p_acc, accs, traj, orig_id),
            _ => unreachable!(),
        };
        if tag.is_era() {
            self.l1.era.push_rope_era(fwd);
            self.l1.era.push_rope_era(bwd);
            self.l1.era.push_rope_era(p_acc);
            let [a0, a1] = accs;
            self.l1.era.push_rope_era(a0);
            self.l1.era.push_rope_era(a1);
            if let Some(t) = traj {
                self.l1.era.push_rope_era(t);
            }
            let ne = self.alloc_core(tag, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
            buf.patch(ext_m, Endpoint::Port(ne, 0));
            return;
        }
        let new_p_acc = {
            let mut ctx = self.l1.ctx();
            let rev_fwd = ctx.mk_rev(Pass::Move(fwd));
            ctx.mk_cat(Pass::Move(p_acc), Pass::Move(rev_fwd), 0)
        };
        self.l1.ctx().note_move_rope(&new_p_acc);
        for a in &accs {
            self.l1.ctx().note_move_rope(a);
        }
        if let Some(ref t) = traj {
            self.l1.ctx().note_move_rope(t);
        }
        let nc = self.alloc_core(
            tag,
            new_p_acc,
            accs,
            traj,
            None,
            if orig_id >= 0 { Some(orig_id) } else { None },
        );
        if bwd.is_id() {
            buf.patch(ext_m, Endpoint::Port(nc, 0));
        } else {
            let rev_bwd = self.l1.ctx().mk_rev(Pass::Move(bwd));
            self.emit_wire_pure(buf, Endpoint::Port(nc, 0), !orient, ext_m, rev_bwd, born);
        }
        for j in 0..ext_c_len {
            buf.patch(Endpoint::Sock(ext_c_start + j as u8), Endpoint::Port(nc, (j + 1) as u8));
        }
    }

    // =========================================================================
    // Layer-0 Step Execution (Wait Wakes + Silent S1–S6 + Native C1–C26)
    // =========================================================================

    #[inline]
    fn sample_concurrency(&mut self) {
        if self.live_waits > 0 {
            let avail = self.active_deque.len();
            if avail > self.stats.max_l0_avail_while_in_flight {
                self.stats.max_l0_avail_while_in_flight = avail;
            }
        }
    }

    fn step_wait_wake(&mut self, wait_id: u32, ans: bool) {
        let phi_before = self.current_potential;
        let mut born = 0u64;
        let (w, mut buf) = self.begin_contract_wait(wait_id);
        self.stats.l0_wait_wakes += 1;
        self.stats.u_commits += 1;

        match w.kind {
            CellKind::WaitBeta {
                w_ab,
                accs_a: [aa0, aa1],
                accs_b: [ab0, ab1],
            } => {
                self.stats.beta_commits += 1;
                let d0 = self.l1.store.del0_fwd_clone();
                let w_beta = if ans {
                    self.l1.ctx().mk_cat(Pass::Move(d0), Pass::Move(w_ab), 0)
                } else {
                    let mut ctx = self.l1.ctx();
                    let lifted = ctx.mk_lift(Pass::Move(w_ab), 1);
                    ctx.mk_cat(Pass::Move(lifted), Pass::Move(d0), 0)
                };
                self.emit_wire_fused(
                    &mut buf,
                    Endpoint::Sock(0),
                    NEG,
                    aa0,
                    Pass::Share(&w_beta),
                    Endpoint::Sock(2),
                    ab0,
                    &mut born,
                );
                self.emit_wire_fused(
                    &mut buf,
                    Endpoint::Sock(1),
                    POS,
                    aa1,
                    Pass::Move(w_beta),
                    Endpoint::Sock(3),
                    ab1,
                    &mut born,
                );
            }
            CellKind::WaitPair {
                w_ab,
                traj_a,
                traj_b,
                accs_a: [aa0, aa1],
                accs_b: [ab0, ab1],
                orig_a,
                orig_b,
            } => {
                if ans {
                    self.stats.dup_ann += 1;
                    self.l1.era.push_rope_era(traj_a);
                    self.l1.era.push_rope_era(traj_b);
                    self.emit_wire_fused(
                        &mut buf,
                        Endpoint::Sock(0),
                        POS,
                        aa0,
                        Pass::Share(&w_ab),
                        Endpoint::Sock(2),
                        ab0,
                        &mut born,
                    );
                    self.emit_wire_fused(
                        &mut buf,
                        Endpoint::Sock(1),
                        POS,
                        aa1,
                        Pass::Move(w_ab),
                        Endpoint::Sock(3),
                        ab1,
                        &mut born,
                    );
                } else {
                    self.stats.dup_comm += 1;
                    let (p_ja, p_jb) = {
                        let mut ctx = self.l1.ctx();
                        let p_ja = ctx.mk_cat(Pass::Move(traj_a), Pass::Share(&w_ab), 0);
                        let rev_w = ctx.mk_rev(Pass::Share(&w_ab));
                        let p_jb = ctx.mk_cat(Pass::Move(traj_b), Pass::Move(rev_w), 0);
                        (p_ja, p_jb)
                    };
                    let w0 = w_ab.clone();
                    let w1 = w_ab.clone();
                    let w2 = w_ab.clone();
                    self.l1.ctx().note_move_rope(&w_ab);
                    let w3 = w_ab;
                    let c0 = self.alloc_core(
                        CoreTag::DupNeg,
                        RopeRef::Id,
                        [w0, w1],
                        Some(p_jb.clone()),
                        None,
                        Some(orig_b),
                    );
                    self.l1.ctx().note_move_rope(&p_jb);
                    let c1 = self.alloc_core(
                        CoreTag::DupNeg,
                        RopeRef::Id,
                        [w2, w3],
                        Some(p_jb),
                        None,
                        Some(orig_b),
                    );
                    let f0 = self.alloc_core(
                        CoreTag::DupPos,
                        RopeRef::Id,
                        [RopeRef::Id, RopeRef::Id],
                        Some(p_ja.clone()),
                        None,
                        Some(orig_a),
                    );
                    self.l1.ctx().note_move_rope(&p_ja);
                    let f1 = self.alloc_core(
                        CoreTag::DupPos,
                        RopeRef::Id,
                        [RopeRef::Id, RopeRef::Id],
                        Some(p_ja),
                        None,
                        Some(orig_a),
                    );
                    let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                    let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                    self.emit_wire_pure(&mut buf, Endpoint::Sock(0), POS, Endpoint::Port(c0, 0), ra0, &mut born);
                    self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(c1, 0), ra1, &mut born);
                    self.emit_wire_pure(&mut buf, Endpoint::Port(f0, 0), POS, Endpoint::Sock(2), ab0, &mut born);
                    self.emit_wire_pure(&mut buf, Endpoint::Port(f1, 0), POS, Endpoint::Sock(3), ab1, &mut born);
                    buf.patch(Endpoint::Port(c0, 1), Endpoint::Port(f0, 1));
                    buf.patch(Endpoint::Port(c0, 2), Endpoint::Port(f1, 1));
                    buf.patch(Endpoint::Port(c1, 1), Endpoint::Port(f0, 2));
                    buf.patch(Endpoint::Port(c1, 2), Endpoint::Port(f1, 2));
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

    fn dispatch_query_beta(&mut self, w_ab: RopeRef, wait_id: u32) {
        if let Some(ref mt) = self.mt_dispatch_sink {
            // Fast O(1) BBox bridge resolution directly without cross-thread roundtrip
            if w_ab.is_id() || w_ab.lo() > 0 {
                self.l1.stats.l1_steps += 1;
                self.l1.stats.query_beta_steps += 1;
                self.l1.stats.beta_o1_skips += 1;
                self.l1.era.push_rope_era(w_ab);
                self.stats.mt_inline_fast_queries += 1;
                self.ready_waits.push_back((wait_id, true));
                return;
            }
            if w_ab.ts() == 0 {
                self.l1.stats.l1_steps += 1;
                self.l1.stats.query_beta_steps += 1;
                self.l1.stats.beta_o1_skips += 1;
                let is_s0 = w_ab.sh() == 0;
                self.l1.era.push_rope_era(w_ab);
                self.stats.mt_inline_fast_queries += 1;
                self.ready_waits.push_back((wait_id, is_s0));
                return;
            }
            // Fast lock-free OnceLock base_pt cache hit
            if let Some(rc) = w_ab.as_cell() {
                if let Some((s_c, _)) = rc.base_pt.get() {
                    let is_s0 = *s_c == 0;
                    self.l1.stats.l1_steps += 3;
                    self.l1.stats.query_beta_steps += 2;
                    self.l1.stats.memo_base_hits += 1;
                    self.l1.era.push_rope_era(w_ab);
                    self.stats.mt_inline_fast_queries += 1;
                    self.ready_waits.push_back((wait_id, is_s0));
                    return;
                }
            }
            self.l1.in_flight_queries += 1;
            if self.l1.in_flight_queries > self.l1.max_in_flight_queries {
                self.l1.max_in_flight_queries = self.l1.in_flight_queries;
            }
            self.stats.mt_dispatched_queries += 1;
            mt.push_task(MtTask::Beta { w_ab, wait_id });
        } else {
            self.l1.submit_query_beta(w_ab, wait_id);
        }
    }

    fn dispatch_query_pair(&mut self, p_ja: RopeRef, p_b: RopeRef, wait_id: u32) {
        if let Some(ref mt) = self.mt_dispatch_sink {
            if p_ja.ptr_eq(&p_b) {
                self.l1.stats.l1_steps += 1;
                self.l1.stats.query_pair_steps += 1;
                self.l1.stats.stab_cancels += 1;
                self.l1.era.push_rope_era(p_ja);
                self.l1.era.push_rope_era(p_b);
                self.stats.mt_inline_fast_queries += 1;
                self.ready_waits.push_back((wait_id, true));
                return;
            }
            // Fast O(1) stabilizer check inline before queuing across threads!
            let w_loop = {
                let mut ctx = self.l1.ctx();
                let rev_b = ctx.mk_rev(Pass::Share(&p_b));
                ctx.mk_cat(Pass::Share(&p_ja), Pass::Move(rev_b), 0)
            };
            if w_loop.is_id() || w_loop.lo() > 0 || (w_loop.ts() == 0 && w_loop.sh() == 0) {
                self.l1.stats.l1_steps += 1;
                self.l1.stats.query_pair_steps += 1;
                self.l1.stats.stab_cancels += 1;
                self.l1.era.push_rope_era(w_loop);
                self.l1.era.push_rope_era(p_ja);
                self.l1.era.push_rope_era(p_b);
                self.stats.mt_inline_fast_queries += 1;
                self.ready_waits.push_back((wait_id, true));
                return;
            }
            if w_loop.ts() == 0 && w_loop.sh() != 0 {
                self.l1.stats.l1_steps += 1;
                self.l1.stats.query_pair_steps += 1;
                self.l1.stats.stab_cancels += 1;
                self.l1.era.push_rope_era(w_loop);
                self.l1.era.push_rope_era(p_ja);
                self.l1.era.push_rope_era(p_b);
                self.stats.mt_inline_fast_queries += 1;
                self.ready_waits.push_back((wait_id, false));
                return;
            }
            self.l1.stats.l1_steps += 1;
            self.l1.stats.query_pair_steps += 1;
            self.l1.era.push_rope_era(w_loop);

            self.l1.in_flight_queries += 1;
            if self.l1.in_flight_queries > self.l1.max_in_flight_queries {
                self.l1.max_in_flight_queries = self.l1.in_flight_queries;
            }
            self.stats.mt_dispatched_queries += 1;
            mt.push_task(MtTask::Pair { p_ja, p_b, wait_id });
        } else {
            self.l1.submit_query_pair(p_ja, p_b, wait_id);
        }
    }

    fn step_pair_l0(&mut self, pos_id: u32, neg_id: u32) {
        if self.live_waits > 0 {
            self.stats.l0_steps_while_query_in_flight += 1;
        }
        let phi_before = self.current_potential;
        let (a, b, mut buf, ka, kb) = self.begin_contract(pos_id, neg_id);
        let mut born = 0u64;
        let mut is_commit = false;
        let mut is_wait_spawn = false;

        match (&a.kind, &b.kind) {
            // S6: M+ >< M-
            (CellKind::Mgr { .. }, CellKind::Mgr { .. }) => {
                let (af, ab) = match a.kind {
                    CellKind::Mgr { fwd, bwd, .. } => (fwd, bwd),
                    _ => unreachable!(),
                };
                let (bf, bb) = match b.kind {
                    CellKind::Mgr { fwd, bwd, .. } => (fwd, bwd),
                    _ => unreachable!(),
                };
                let wab = {
                    let mut ctx = self.l1.ctx();
                    let wa = ctx.mk_cat(Pass::Move(ab), Pass::Move(af), 0);
                    let wb = ctx.mk_cat(Pass::Move(bb), Pass::Move(bf), 0);
                    let rwb = ctx.mk_rev(Pass::Move(wb));
                    ctx.mk_cat(Pass::Move(wa), Pass::Move(rwb), 0)
                };
                self.emit_wire_pure(&mut buf, Endpoint::Sock(0), POS, Endpoint::Sock(1), wab, &mut born);
                self.end_contract(&buf);
            }

            // S1/S3/S4: M+ >< Core_neg
            (CellKind::Mgr { .. }, CellKind::Core { .. }) => {
                self.absorb_mgr_into_core(&mut buf, a, Endpoint::Sock(0), b, ka as u8, kb, &mut born);
                self.end_contract(&buf);
            }

            // S2/S3/S5: Core_pos >< M-
            (CellKind::Core { .. }, CellKind::Mgr { .. }) => {
                self.absorb_mgr_into_core(&mut buf, b, Endpoint::Sock(ka as u8), a, 0, ka, &mut born);
                self.end_contract(&buf);
            }

            // Native Core_pos >< Core_neg (C1–C26)
            (CellKind::Core { .. }, CellKind::Core { .. }) => {
                let (ta, pa_acc, [aa0, aa1], a_traj, a_orig) = match a.kind {
                    CellKind::Core {
                        tag,
                        p_acc,
                        accs,
                        traj,
                        orig_id,
                    } => (tag, p_acc, accs, traj, orig_id),
                    _ => unreachable!(),
                };
                let (tb, pb_acc, [ba0, ba1], b_traj, b_orig) = match b.kind {
                    CellKind::Core {
                        tag,
                        p_acc,
                        accs,
                        traj,
                        orig_id,
                    } => (tag, p_acc, accs, traj, orig_id),
                    _ => unreachable!(),
                };

                // C1–C9: Erasers FIRST
                if ta == CoreTag::EraPos || tb == CoreTag::EraNeg {
                    is_commit = true;
                    self.stats.era_commits += 1;
                    self.l1.era.push_rope_era(pa_acc);
                    self.l1.era.push_rope_era(aa0);
                    self.l1.era.push_rope_era(aa1);
                    if let Some(t) = a_traj {
                        self.l1.era.push_rope_era(t);
                    }
                    self.l1.era.push_rope_era(pb_acc);
                    self.l1.era.push_rope_era(ba0);
                    self.l1.era.push_rope_era(ba1);
                    if let Some(t) = b_traj {
                        self.l1.era.push_rope_era(t);
                    }
                    let (ext_start, other_tag) = if ta == CoreTag::EraPos {
                        (ka as u8, tb)
                    } else {
                        (0u8, ta)
                    };
                    for j in 0..other_tag.aux_arity() {
                        let etag = if other_tag.aux_pol(j) == POS {
                            CoreTag::EraPos
                        } else {
                            CoreTag::EraNeg
                        };
                        let e = self.alloc_core(etag, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                        buf.patch(Endpoint::Sock(ext_start + j as u8), Endpoint::Port(e, 0));
                    }
                    self.end_contract(&buf);
                } else {
                    let w_ab = {
                        let mut ctx = self.l1.ctx();
                        let rev_pb = ctx.mk_rev(Pass::Move(pb_acc));
                        ctx.mk_cat(Pass::Move(pa_acc), Pass::Move(rev_pb), 0)
                    };
                    match (ta, tb) {
                        // C10–C12: lapp >< {app, frc, nfrcNeg}
                        (CoreTag::LApp, CoreTag::App | CoreTag::Frc | CoreTag::NfrcNeg) => {
                            is_commit = true;
                            self.l1.ctx().note_move_rope(&aa0);
                            self.l1.ctx().note_move_rope(&w_ab);
                            let an = self.alloc_core(CoreTag::App, RopeRef::Id, [aa0, w_ab], None, None, None);
                            self.l1.ctx().note_move_rope(&ba0);
                            self.l1.ctx().note_move_rope(&ba1);
                            let cn = self.alloc_core(tb, RopeRef::Id, [ba0, ba1], None, None, None);
                            buf.patch(Endpoint::Sock(0), Endpoint::Port(an, 1));
                            let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(an, 0), ra1, &mut born);
                            buf.patch(Endpoint::Port(an, 2), Endpoint::Port(cn, 0));
                            for j in 0..kb {
                                buf.patch(Endpoint::Sock((ka + j) as u8), Endpoint::Port(cn, (j + 1) as u8));
                            }
                            self.end_contract(&buf);
                        }

                        // C13: lam >< frc
                        (CoreTag::Lam, CoreTag::Frc) => {
                            is_commit = true;
                            self.l1.ctx().note_move_rope(&w_ab);
                            self.l1.ctx().note_move_rope(&aa0);
                            self.l1.ctx().note_move_rope(&aa1);
                            let ln = self.alloc_core(CoreTag::Lam, w_ab, [aa0, aa1], None, None, None);
                            buf.patch(Endpoint::Sock(0), Endpoint::Port(ln, 1));
                            buf.patch(Endpoint::Sock(1), Endpoint::Port(ln, 2));
                            self.emit_wire_pure(&mut buf, Endpoint::Port(ln, 0), POS, Endpoint::Sock(2), ba0, &mut born);
                            self.l1.era.push_rope_era(ba1);
                            self.end_contract(&buf);
                        }

                        // C14: nfrcPos >< nfrcNeg
                        (CoreTag::NfrcPos, CoreTag::NfrcNeg) => {
                            is_commit = true;
                            self.l1.era.push_rope_era(aa1);
                            self.l1.era.push_rope_era(ba1);
                            self.emit_wire_fused(
                                &mut buf,
                                Endpoint::Sock(0),
                                POS,
                                aa0,
                                Pass::Move(w_ab),
                                Endpoint::Sock(1),
                                ba0,
                                &mut born,
                            );
                            self.end_contract(&buf);
                        }

                        // C21: lam >< nfrcNeg
                        (CoreTag::Lam, CoreTag::NfrcNeg) => {
                            is_commit = true;
                            self.l1.era.push_rope_era(ba1);
                            self.l1.ctx().note_move_rope(&w_ab);
                            let c0 = self.alloc_core(CoreTag::Lam, w_ab, [RopeRef::Id, RopeRef::Id], None, None, None);
                            let f0n = self.alloc_core(CoreTag::NfrcPos, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                            let f1n = self.alloc_core(CoreTag::NfrcNeg, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                            self.emit_wire_pure(&mut buf, Endpoint::Port(c0, 0), POS, Endpoint::Sock(2), ba0, &mut born);
                            let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                            let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(0), NEG, Endpoint::Port(f0n, 0), ra0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(f1n, 0), ra1, &mut born);
                            buf.patch(Endpoint::Port(f0n, 1), Endpoint::Port(c0, 1));
                            buf.patch(Endpoint::Port(f1n, 1), Endpoint::Port(c0, 2));
                            self.end_contract(&buf);
                        }

                        // C15, C20, C22: nfrcPos >< {frc, dupNeg, app}
                        (CoreTag::NfrcPos, _) => {
                            is_commit = true;
                            self.l1.era.push_rope_era(aa1);
                            let rev_w = self.l1.ctx().mk_rev(Pass::Move(w_ab));
                            self.l1.ctx().note_move_rope(&rev_w);
                            if let Some(ref t) = b_traj {
                                self.l1.ctx().note_move_rope(t);
                            }
                            let c0 = self.alloc_core(
                                tb,
                                rev_w,
                                [RopeRef::Id, RopeRef::Id],
                                b_traj,
                                None,
                                if tb == CoreTag::DupNeg { Some(b_orig) } else { None },
                            );
                            let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(0), POS, Endpoint::Port(c0, 0), ra0, &mut born);
                            let b_accs = [ba0, ba1];
                            let mut b_accs_iter = b_accs.into_iter();
                            for j in 0..tb.aux_arity() {
                                let pol = tb.aux_pol(j);
                                let fj = self.alloc_core(
                                    if pol == POS { CoreTag::NfrcPos } else { CoreTag::NfrcNeg },
                                    RopeRef::Id,
                                    [RopeRef::Id, RopeRef::Id],
                                    None,
                                    None,
                                    None,
                                );
                                let bj = b_accs_iter.next().unwrap();
                                self.emit_wire_pure(
                                    &mut buf,
                                    Endpoint::Port(fj, 0),
                                    pol,
                                    Endpoint::Sock((ka + j) as u8),
                                    bj,
                                    &mut born,
                                );
                                buf.patch(Endpoint::Port(c0, (j + 1) as u8), Endpoint::Port(fj, 1));
                            }
                            for rem in b_accs_iter {
                                self.l1.era.push_rope_era(rem);
                            }
                            self.end_contract(&buf);
                        }

                        // C18, C19: dupPos >< {frc, nfrcNeg}
                        (CoreTag::DupPos, CoreTag::Frc | CoreTag::NfrcNeg) => {
                            is_commit = true;
                            self.l1.era.push_rope_era(ba1);
                            let c0 = self.alloc_core(tb, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                            let c1 = self.alloc_core(tb, RopeRef::Id, [RopeRef::Id, RopeRef::Id], None, None, None);
                            self.l1.ctx().note_move_rope(&w_ab);
                            if let Some(ref t) = a_traj {
                                self.l1.ctx().note_move_rope(t);
                            }
                            let f0 = self.alloc_core(
                                CoreTag::DupPos,
                                w_ab,
                                [RopeRef::Id, RopeRef::Id],
                                a_traj,
                                None,
                                Some(a_orig),
                            );
                            let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                            let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(0), POS, Endpoint::Port(c0, 0), ra0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(c1, 0), ra1, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Port(f0, 0), POS, Endpoint::Sock(2), ba0, &mut born);
                            buf.patch(Endpoint::Port(c0, 1), Endpoint::Port(f0, 1));
                            buf.patch(Endpoint::Port(c1, 1), Endpoint::Port(f0, 2));
                            self.end_contract(&buf);
                        }

                        // C16: lam >< app (NON-BLOCKING `WaitBeta` -> Layer-1 `QueryBeta`!)
                        (CoreTag::Lam, CoreTag::App) => {
                            is_wait_spawn = true;
                            self.l1.ctx().note_move_rope(&w_ab);
                            self.l1.ctx().note_move_rope(&aa0);
                            self.l1.ctx().note_move_rope(&aa1);
                            self.l1.ctx().note_move_rope(&ba0);
                            self.l1.ctx().note_move_rope(&ba1);
                            let w_for_query = w_ab.clone();
                            let wid = self.alloc_slot(L0Cell {
                                kind: CellKind::WaitBeta {
                                    w_ab,
                                    accs_a: [aa0, aa1],
                                    accs_b: [ba0, ba1],
                                },
                                ports: [Endpoint::Unlinked; 5],
                            });
                            self.live_waits += 1;
                            self.stats.l0_wait_spawns += 1;
                            if self.live_waits > self.stats.max_concurrent_wait_nodes {
                                self.stats.max_concurrent_wait_nodes = self.live_waits;
                            }
                            buf.patch(Endpoint::Sock(0), Endpoint::Port(wid, 1));
                            buf.patch(Endpoint::Sock(1), Endpoint::Port(wid, 2));
                            buf.patch(Endpoint::Sock(2), Endpoint::Port(wid, 3));
                            buf.patch(Endpoint::Sock(3), Endpoint::Port(wid, 4));
                            self.end_contract(&buf);
                            self.dispatch_query_beta(w_for_query, wid);
                        }

                        // C17/C23: dupPos >< dupNeg (NON-BLOCKING `WaitPair` -> Layer-1 `QueryPair`!)
                        (CoreTag::DupPos, CoreTag::DupNeg) => {
                            is_wait_spawn = true;
                            let ta_r = a_traj.unwrap();
                            let tb_r = b_traj.unwrap();
                            self.l1.ctx().note_move_rope(&w_ab);
                            self.l1.ctx().note_move_rope(&ta_r);
                            self.l1.ctx().note_move_rope(&tb_r);
                            self.l1.ctx().note_move_rope(&aa0);
                            self.l1.ctx().note_move_rope(&aa1);
                            self.l1.ctx().note_move_rope(&ba0);
                            self.l1.ctx().note_move_rope(&ba1);
                            let p_ja = self.l1.ctx().mk_cat(Pass::Share(&ta_r), Pass::Share(&w_ab), 0);
                            let pb_for_q = tb_r.clone();
                            let wid = self.alloc_slot(L0Cell {
                                kind: CellKind::WaitPair {
                                    w_ab,
                                    traj_a: ta_r,
                                    traj_b: tb_r,
                                    accs_a: [aa0, aa1],
                                    accs_b: [ba0, ba1],
                                    orig_a: a_orig,
                                    orig_b: b_orig,
                                },
                                ports: [Endpoint::Unlinked; 5],
                            });
                            self.live_waits += 1;
                            self.stats.l0_wait_spawns += 1;
                            if self.live_waits > self.stats.max_concurrent_wait_nodes {
                                self.stats.max_concurrent_wait_nodes = self.live_waits;
                            }
                            buf.patch(Endpoint::Sock(0), Endpoint::Port(wid, 1));
                            buf.patch(Endpoint::Sock(1), Endpoint::Port(wid, 2));
                            buf.patch(Endpoint::Sock(2), Endpoint::Port(wid, 3));
                            buf.patch(Endpoint::Sock(3), Endpoint::Port(wid, 4));
                            self.end_contract(&buf);
                            self.dispatch_query_pair(p_ja, pb_for_q, wid);
                        }

                        // C24: dupPos >< app (ZERO evals!)
                        (CoreTag::DupPos, CoreTag::App) => {
                            is_commit = true;
                            self.stats.dup_app += 1;
                            let ta_r = a_traj.unwrap();
                            let (p_ja, rev_w) = {
                                let mut ctx = self.l1.ctx();
                                let p_ja = ctx.mk_cat(Pass::Move(ta_r), Pass::Share(&w_ab), 0);
                                let rev_w = ctx.mk_rev(Pass::Move(w_ab));
                                (p_ja, rev_w)
                            };
                            let c0 = self.alloc_core(CoreTag::App, rev_w.clone(), [RopeRef::Id, RopeRef::Id], None, None, None);
                            self.l1.ctx().note_move_rope(&rev_w);
                            let c1 = self.alloc_core(CoreTag::App, rev_w, [RopeRef::Id, RopeRef::Id], None, None, None);
                            let f0 = self.alloc_core(CoreTag::DupNeg, RopeRef::Id, [RopeRef::Id, RopeRef::Id], Some(p_ja.clone()), None, Some(a_orig));
                            self.l1.ctx().note_move_rope(&p_ja);
                            let f1 = self.alloc_core(CoreTag::DupPos, RopeRef::Id, [RopeRef::Id, RopeRef::Id], Some(p_ja), None, Some(a_orig));
                            let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                            let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(0), POS, Endpoint::Port(c0, 0), ra0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(c1, 0), ra1, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Port(f0, 0), NEG, Endpoint::Sock(2), ba0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Port(f1, 0), POS, Endpoint::Sock(3), ba1, &mut born);
                            buf.patch(Endpoint::Port(c0, 1), Endpoint::Port(f0, 1));
                            buf.patch(Endpoint::Port(c1, 1), Endpoint::Port(f0, 2));
                            buf.patch(Endpoint::Port(c0, 2), Endpoint::Port(f1, 1));
                            buf.patch(Endpoint::Port(c1, 2), Endpoint::Port(f1, 2));
                            self.end_contract(&buf);
                        }

                        // C25: lam >< dupNeg (ZERO evals! Exact orbit closure `x0 · lift(q, 1)`!)
                        (CoreTag::Lam, CoreTag::DupNeg) => {
                            is_commit = true;
                            self.stats.dup_lam += 1;
                            let tb_r = b_traj.unwrap();
                            let x0 = self.l1.store.x0_clone();
                            let p_jb_lifted = {
                                let mut ctx = self.l1.ctx();
                                let rev_w = ctx.mk_rev(Pass::Share(&w_ab));
                                let q = ctx.mk_cat(Pass::Move(tb_r), Pass::Move(rev_w), 0);
                                let lq = ctx.mk_lift(Pass::Move(q), 1);
                                ctx.mk_cat(Pass::Move(x0), Pass::Move(lq), 0)
                            };
                            let c0 = self.alloc_core(CoreTag::Lam, w_ab.clone(), [RopeRef::Id, RopeRef::Id], None, None, None);
                            self.l1.ctx().note_move_rope(&w_ab);
                            let c1 = self.alloc_core(CoreTag::Lam, w_ab, [RopeRef::Id, RopeRef::Id], None, None, None);
                            let f0 = self.alloc_core(CoreTag::DupPos, RopeRef::Id, [RopeRef::Id, RopeRef::Id], Some(p_jb_lifted.clone()), None, Some(b_orig));
                            self.l1.ctx().note_move_rope(&p_jb_lifted);
                            let f1 = self.alloc_core(CoreTag::DupNeg, RopeRef::Id, [RopeRef::Id, RopeRef::Id], Some(p_jb_lifted), None, Some(b_orig));
                            self.emit_wire_pure(&mut buf, Endpoint::Port(c0, 0), POS, Endpoint::Sock(2), ba0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Port(c1, 0), POS, Endpoint::Sock(3), ba1, &mut born);
                            let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                            let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(0), NEG, Endpoint::Port(f0, 0), ra0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(f1, 0), ra1, &mut born);
                            buf.patch(Endpoint::Port(f0, 1), Endpoint::Port(c0, 1));
                            buf.patch(Endpoint::Port(f0, 2), Endpoint::Port(c1, 1));
                            buf.patch(Endpoint::Port(f1, 1), Endpoint::Port(c0, 2));
                            buf.patch(Endpoint::Port(f1, 2), Endpoint::Port(c1, 2));
                            self.end_contract(&buf);
                        }

                        // C26: lapp >< dupNeg (ZERO evals!)
                        (CoreTag::LApp, CoreTag::DupNeg) => {
                            is_commit = true;
                            self.stats.dup_lapp += 1;
                            let tb_r = b_traj.unwrap();
                            let p_jb = {
                                let mut ctx = self.l1.ctx();
                                let rev_w = ctx.mk_rev(Pass::Share(&w_ab));
                                ctx.mk_cat(Pass::Move(tb_r), Pass::Move(rev_w), 0)
                            };
                            let c0 = self.alloc_core(CoreTag::LApp, w_ab.clone(), [RopeRef::Id, RopeRef::Id], None, None, None);
                            self.l1.ctx().note_move_rope(&w_ab);
                            let c1 = self.alloc_core(CoreTag::LApp, w_ab, [RopeRef::Id, RopeRef::Id], None, None, None);
                            let f0 = self.alloc_core(CoreTag::DupNeg, RopeRef::Id, [RopeRef::Id, RopeRef::Id], Some(p_jb.clone()), None, Some(b_orig));
                            self.l1.ctx().note_move_rope(&p_jb);
                            let f1 = self.alloc_core(CoreTag::DupNeg, RopeRef::Id, [RopeRef::Id, RopeRef::Id], Some(p_jb), None, Some(b_orig));
                            self.emit_wire_pure(&mut buf, Endpoint::Port(c0, 0), POS, Endpoint::Sock(2), ba0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Port(c1, 0), POS, Endpoint::Sock(3), ba1, &mut born);
                            let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                            let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(0), POS, Endpoint::Port(f0, 0), ra0, &mut born);
                            self.emit_wire_pure(&mut buf, Endpoint::Sock(1), POS, Endpoint::Port(f1, 0), ra1, &mut born);
                            buf.patch(Endpoint::Port(f0, 1), Endpoint::Port(c0, 1));
                            buf.patch(Endpoint::Port(f0, 2), Endpoint::Port(c1, 1));
                            buf.patch(Endpoint::Port(f1, 1), Endpoint::Port(c0, 2));
                            buf.patch(Endpoint::Port(f1, 2), Endpoint::Port(c1, 2));
                            self.end_contract(&buf);
                        }

                        _ => {
                            self.l1.era.push_rope_era(w_ab);
                            panic!("Unhandled active pair {:?} >< {:?}", ta, tb);
                        }
                    }
                }
            }
            _ => unreachable!("Wait node cannot form Layer-0 active pair"),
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

    // =========================================================================
    // Deterministic 1T Unified Scheduler (`run_1t`)
    // =========================================================================

    fn flush_l1_completed(&mut self) {
        while let Some(res) = self.l1.completed.pop_front() {
            match res {
                L1Result::Pair(wid, ans) | L1Result::Beta(wid, ans) => {
                    self.ready_waits.push_back((wid, ans));
                }
            }
        }
    }

    fn pick_l0_pair(&mut self, order: L1Order, rng: Option<&mut Rng64>) -> (u32, u32) {
        match order {
            L1Order::Fifo => self.active_deque.pop_front().unwrap(),
            L1Order::Lifo => self.active_deque.pop_back().unwrap(),
            L1Order::Random => {
                let len = self.active_deque.len();
                let idx = rng.map(|r| r.gen_range(len)).unwrap_or(0);
                self.active_deque.swap_remove_back(idx).unwrap()
            }
        }
    }

    fn pick_ready_wait(&mut self, order: L1Order, rng: Option<&mut Rng64>) -> (u32, bool) {
        match order {
            L1Order::Fifo => self.ready_waits.pop_front().unwrap(),
            L1Order::Lifo => self.ready_waits.pop_back().unwrap(),
            L1Order::Random => {
                let len = self.ready_waits.len();
                let idx = rng.map(|r| r.gen_range(len)).unwrap_or(0);
                self.ready_waits.swap_remove_back(idx).unwrap()
            }
        }
    }

    pub fn run_1t(&mut self, schedule: Schedule1T, max_commits: u64, max_wall_s: f64) {
        let t0 = Instant::now();
        let mut rng = match schedule {
            Schedule1T::RandomInterleaved(seed) => Rng64::new(seed),
            _ => Rng64::new(0),
        };
        let mut tick = 0u64;

        while (!self.active_deque.is_empty()
            || !self.ready_waits.is_empty()
            || self.l1.has_active_work())
            && self.stats.u_commits < max_commits
        {
            if max_wall_s > 0.0 && (tick & 1023) == 0 && t0.elapsed().as_secs_f64() >= max_wall_s {
                break;
            }
            tick += 1;

            match schedule {
                Schedule1T::FifoSync => {
                    if !self.ready_waits.is_empty() {
                        let (wid, ans) = self.pick_ready_wait(L1Order::Fifo, None);
                        self.step_wait_wake(wid, ans);
                    } else if self.l1.has_active_work() {
                        self.sample_concurrency();
                        self.l1.step_l1(L1Order::Fifo, None);
                        self.flush_l1_completed();
                    } else {
                        let (p, n) = self.pick_l0_pair(L1Order::Fifo, None);
                        self.step_pair_l0(p, n);
                    }
                }
                Schedule1T::LifoSync => {
                    if !self.ready_waits.is_empty() {
                        let (wid, ans) = self.pick_ready_wait(L1Order::Lifo, None);
                        self.step_wait_wake(wid, ans);
                    } else if self.l1.has_active_work() {
                        self.sample_concurrency();
                        self.l1.step_l1(L1Order::Lifo, None);
                        self.flush_l1_completed();
                    } else {
                        let (p, n) = self.pick_l0_pair(L1Order::Lifo, None);
                        self.step_pair_l0(p, n);
                    }
                }
                Schedule1T::FifoInterleaved => {
                    if (tick & 1) == 1 {
                        if !self.ready_waits.is_empty() {
                            let (wid, ans) = self.pick_ready_wait(L1Order::Fifo, None);
                            self.step_wait_wake(wid, ans);
                        } else if !self.active_deque.is_empty() {
                            self.sample_concurrency();
                            let (p, n) = self.pick_l0_pair(L1Order::Fifo, None);
                            self.step_pair_l0(p, n);
                        } else {
                            self.sample_concurrency();
                            self.l1.step_l1(L1Order::Fifo, None);
                            self.flush_l1_completed();
                        }
                    } else if self.l1.has_active_work() {
                        self.sample_concurrency();
                        self.l1.step_l1(L1Order::Fifo, None);
                        self.flush_l1_completed();
                    } else if !self.ready_waits.is_empty() {
                        let (wid, ans) = self.pick_ready_wait(L1Order::Fifo, None);
                        self.step_wait_wake(wid, ans);
                    } else {
                        let (p, n) = self.pick_l0_pair(L1Order::Fifo, None);
                        self.step_pair_l0(p, n);
                    }
                }
                Schedule1T::L0Greedy => {
                    if !self.ready_waits.is_empty() {
                        let (wid, ans) = self.pick_ready_wait(L1Order::Fifo, None);
                        self.step_wait_wake(wid, ans);
                    } else if !self.active_deque.is_empty() {
                        self.sample_concurrency();
                        let (p, n) = self.pick_l0_pair(L1Order::Fifo, None);
                        self.step_pair_l0(p, n);
                    } else {
                        self.sample_concurrency();
                        self.l1.step_l1(L1Order::Fifo, None);
                        self.flush_l1_completed();
                    }
                }
                Schedule1T::RandomInterleaved(_) => {
                    let mut choices = [0u8; 3];
                    let mut nc = 0usize;
                    if !self.active_deque.is_empty() {
                        choices[nc] = 0;
                        nc += 1;
                    }
                    if !self.ready_waits.is_empty() {
                        choices[nc] = 1;
                        nc += 1;
                    }
                    if self.l1.has_active_work() {
                        choices[nc] = 2;
                        nc += 1;
                    }
                    let pick = choices[rng.gen_range(nc)];
                    match pick {
                        0 => {
                            self.sample_concurrency();
                            let (p, n) = self.pick_l0_pair(L1Order::Random, Some(&mut rng));
                            self.step_pair_l0(p, n);
                        }
                        1 => {
                            let (wid, ans) = self.pick_ready_wait(L1Order::Random, Some(&mut rng));
                            self.step_wait_wake(wid, ans);
                        }
                        _ => {
                            self.sample_concurrency();
                            self.l1.step_l1(L1Order::Random, Some(&mut rng));
                            self.flush_l1_completed();
                        }
                    }
                }
            }
        }

        self.l1.drain_era();
        self.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.stats.halted =
            self.active_deque.is_empty() && self.ready_waits.is_empty() && self.live_waits == 0;
    }

    // =========================================================================
    // Genuine Multi-Core Non-Blocking Layer-0 + Layer-1 Execution (`run_mt`)
    // =========================================================================

    /// Apples-to-apples single-threaded execution using the same `L1Worker` evaluator as `run_mt`,
    /// with zero thread-spawn or mutex queue overhead (exact 1T baseline for 1T vs 2T vs 4T scaling!).
    pub fn run_fast_1t(&mut self, max_commits: u64, max_wall_s: f64) {
        let t0 = Instant::now();
        let queue = MtSharedQueue::new();
        self.mt_dispatch_sink = Some(queue.clone());
        let mut worker = L1Worker::new(self.l1.store.clone());
        let mut tick = 0u64;

        while (self.has_active_l0()
            || !self.ready_waits.is_empty()
            || self.l1.in_flight_queries > 0)
            && self.stats.u_commits < max_commits
        {
            if max_wall_s > 0.0 && (tick & 1023) == 0 && t0.elapsed().as_secs_f64() >= max_wall_s {
                break;
            }
            tick += 1;

            if !self.ready_waits.is_empty() {
                let (wid, ans) = self.ready_waits.pop_front().unwrap();
                self.step_wait_wake(wid, ans);
            } else if self.has_active_l0() {
                self.sample_concurrency();
                let (p, n) = self.pop_active_l0_fifo();
                self.step_pair_l0(p, n);
            } else if let Some(task) = queue.try_pop_task() {
                match task {
                    MtTask::Pair { p_ja, p_b, wait_id } => {
                        let eq = worker.eval_query_pair_post_stab(p_ja, p_b);
                        self.l1.in_flight_queries -= 1;
                        self.ready_waits.push_back((wait_id, eq));
                    }
                    MtTask::Beta { w_ab, wait_id } => {
                        let is_s0 = worker.eval_query_beta(w_ab);
                        self.l1.in_flight_queries -= 1;
                        self.ready_waits.push_back((wait_id, is_s0));
                    }
                    MtTask::Shutdown => {}
                }
            }

            if !self.l1.era.is_empty() && (self.l1.era.len() >= 4 || !self.has_active_l0()) {
                self.l1.drain_era();
            }
        }

        // Drain any remaining queued tasks so zero RopeRefs leak on early max_commits exit
        while let Some(task) = queue.try_pop_task() {
            match task {
                MtTask::Pair { p_ja, p_b, .. } => {
                    self.l1.era.push_rope_era(p_ja);
                    self.l1.era.push_rope_era(p_b);
                    self.l1.in_flight_queries -= 1;
                }
                MtTask::Beta { w_ab, .. } => {
                    self.l1.era.push_rope_era(w_ab);
                    self.l1.in_flight_queries -= 1;
                }
                MtTask::Shutdown => {}
            }
        }
        worker.drain_era();
        self.l1.stats.merge_from(&worker.stats);
        self.mt_dispatch_sink = None;
        self.l1.drain_era();
        self.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.stats.halted =
            !self.has_active_l0() && self.ready_waits.is_empty() && self.live_waits == 0;
    }

    pub fn run_mt(&mut self, num_threads: usize, max_commits: u64, max_wall_s: f64) {
        if num_threads <= 1 {
            self.run_fast_1t(max_commits, max_wall_s);
            return;
        }
        let t0 = Instant::now();
        let num_workers = num_threads - 1;
        let queue = MtSharedQueue::new();
        self.mt_dispatch_sink = Some(queue.clone());

        let worker_handles: Vec<thread::JoinHandle<(LocalL1Stats, u64)>> = (0..num_workers)
            .map(|_| {
                let q = queue.clone();
                let store = self.l1.store.clone();
                thread::spawn(move || {
                    let mut worker = L1Worker::new(store);
                    let mut executed = 0u64;
                    loop {
                        match q.pop_task_blocking() {
                            MtTask::Pair { p_ja, p_b, wait_id } => {
                                let eq = worker.eval_query_pair_post_stab(p_ja, p_b);
                                executed += 1;
                                q.push_result(L1Result::Pair(wait_id, eq));
                            }
                            MtTask::Beta { w_ab, wait_id } => {
                                let is_s0 = worker.eval_query_beta(w_ab);
                                executed += 1;
                                q.push_result(L1Result::Beta(wait_id, is_s0));
                            }
                            MtTask::Shutdown => break,
                        }
                    }
                    worker.drain_era();
                    (worker.stats, executed)
                })
            })
            .collect();

        // Thread 0 also owns a local L1Worker to assist when L0 runs out of ready work!
        let mut l0_assist = L1Worker::new(self.l1.store.clone());
        let mut res_buf: Vec<L1Result> = Vec::with_capacity(128);
        let mut tick = 0u64;

        while (!self.active_deque.is_empty()
            || !self.ready_waits.is_empty()
            || self.l1.in_flight_queries > 0)
            && self.stats.u_commits < max_commits
        {
            if max_wall_s > 0.0 && (tick & 1023) == 0 && t0.elapsed().as_secs_f64() >= max_wall_s {
                break;
            }
            tick += 1;

            // Lock-free poll of completed worker results
            queue.drain_results(&mut res_buf);
            for r in res_buf.drain(..) {
                self.l1.in_flight_queries -= 1;
                match r {
                    L1Result::Pair(wid, ans) | L1Result::Beta(wid, ans) => {
                        self.ready_waits.push_back((wid, ans));
                    }
                }
            }

            if !self.ready_waits.is_empty() {
                let (wid, ans) = self.ready_waits.pop_front().unwrap();
                self.step_wait_wake(wid, ans);
            } else if !self.active_deque.is_empty() {
                self.sample_concurrency();
                let (p, n) = self.active_deque.pop_front().unwrap();
                self.step_pair_l0(p, n);
            } else if self.l1.in_flight_queries > 0 {
                // No ready L0 redexes: steal a queued L1 task on Thread 0, or wait for workers!
                if let Some(task) = queue.try_pop_task() {
                    match task {
                        MtTask::Pair { p_ja, p_b, wait_id } => {
                            let eq = l0_assist.eval_query_pair_post_stab(p_ja, p_b);
                            self.l1.in_flight_queries -= 1;
                            self.ready_waits.push_back((wait_id, eq));
                        }
                        MtTask::Beta { w_ab, wait_id } => {
                            let is_s0 = l0_assist.eval_query_beta(w_ab);
                            self.l1.in_flight_queries -= 1;
                            self.ready_waits.push_back((wait_id, is_s0));
                        }
                        MtTask::Shutdown => {}
                    }
                } else {
                    queue.wait_for_result(&mut res_buf);
                    for r in res_buf.drain(..) {
                        self.l1.in_flight_queries -= 1;
                        match r {
                            L1Result::Pair(wid, ans) | L1Result::Beta(wid, ans) => {
                                self.ready_waits.push_back((wid, ans));
                            }
                        }
                    }
                }
            }

            // Periodically drain local L0 ERA queue to keep live MemoCells tight (critical for Omega!)
            if !self.l1.era.is_empty() && (self.l1.era.len() >= 4 || self.active_deque.is_empty()) {
                self.l1.drain_era();
            }
        }

        // Wait for all remaining in-flight tasks before shutting down workers (guarantees 0 leaks!)
        while self.l1.in_flight_queries > 0 {
            if let Some(task) = queue.try_pop_task() {
                match task {
                    MtTask::Pair { p_ja, p_b, wait_id } => {
                        let eq = l0_assist.eval_query_pair_post_stab(p_ja, p_b);
                        self.l1.in_flight_queries -= 1;
                        self.ready_waits.push_back((wait_id, eq));
                    }
                    MtTask::Beta { w_ab, wait_id } => {
                        let is_s0 = l0_assist.eval_query_beta(w_ab);
                        self.l1.in_flight_queries -= 1;
                        self.ready_waits.push_back((wait_id, is_s0));
                    }
                    MtTask::Shutdown => {}
                }
            } else {
                queue.wait_for_result(&mut res_buf);
                for r in res_buf.drain(..) {
                    self.l1.in_flight_queries -= 1;
                    match r {
                        L1Result::Pair(wid, ans) | L1Result::Beta(wid, ans) => {
                            self.ready_waits.push_back((wid, ans));
                        }
                    }
                }
            }
        }

        queue.shutdown.store(true, Ordering::Release);
        for _ in 0..num_workers {
            queue.push_task(MtTask::Shutdown);
        }
        queue.task_cvar.notify_all();

        let mut worker_exec_tot = 0u64;
        for h in worker_handles {
            let (w_stats, w_exec) = h.join().expect("L1 worker thread panicked");
            self.l1.stats.merge_from(&w_stats);
            worker_exec_tot += w_exec;
        }
        l0_assist.drain_era();
        self.l1.stats.merge_from(&l0_assist.stats);
        self.stats.mt_worker_executed_queries = worker_exec_tot;
        self.mt_dispatch_sink = None;

        self.l1.drain_era();
        self.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.stats.halted =
            self.active_deque.is_empty() && self.ready_waits.is_empty() && self.live_waits == 0;
    }

    // =========================================================================
    // Online Reachability Audit & Full Teardown 100% `ERA` RC Leak Audit
    // =========================================================================

    pub fn audit_live_reachability(&mut self) -> ReachabilityAudit {
        self.l1.drain_era();
        let mut seen_ropes: FxHashSet<u64> = FxHashSet::default();
        let mut seen_bits: FxHashSet<u64> = FxHashSet::default();

        fn walk_bit(b: &BitRef, seen_bits: &mut FxHashSet<u64>) {
            let c: &Arc<BitCell> = match b.as_cell() {
                Some(c) => c,
                None => return,
            };
            if !seen_bits.insert(c.uid) {
                return;
            }
            if let Some(ref base) = c.base {
                walk_bit(base, seen_bits);
            }
            if let Some(ref l) = c.left {
                walk_bit(l, seen_bits);
            }
            if let Some(ref r) = c.right {
                walk_bit(r, seen_bits);
            }
        }

        fn walk_ztrie(memo: &ZTrieMap, seen_bits: &mut FxHashSet<u64>) {
            let mut stk: Vec<&ZNode> = memo.values().collect();
            while let Some(nd) = stk.pop() {
                match nd {
                    ZNode::Leaf {
                        edge,
                        push,
                        full_pop,
                        ..
                    } => {
                        walk_bit(edge, seen_bits);
                        walk_bit(push, seen_bits);
                        walk_bit(full_pop, seen_bits);
                    }
                    ZNode::Branch {
                        edge,
                        children,
                        zleaf,
                    } => {
                        walk_bit(edge, seen_bits);
                        for ch in children.values() {
                            stk.push(ch);
                        }
                        if let Some(zl) = zleaf {
                            walk_bit(&zl.push, seen_bits);
                            walk_bit(&zl.full_pop, seen_bits);
                        }
                    }
                }
            }
        }

        fn walk_rope(
            r: &RopeRef,
            seen_ropes: &mut FxHashSet<u64>,
            seen_bits: &mut FxHashSet<u64>,
        ) {
            let c: &Arc<RopeCell> = match r.as_cell() {
                Some(c) => c,
                None => return,
            };
            if !seen_ropes.insert(c.uid) {
                return;
            }
            if let Some(ref l) = c.left {
                walk_rope(l, seen_ropes, seen_bits);
            }
            if let Some(ref r2) = c.right {
                walk_rope(r2, seen_ropes, seen_bits);
            }
            if let Some((_, ref b)) = c.base_pt.get() {
                walk_bit(b, seen_bits);
            }
            if let Some(lock) = c.memo_fwd.get() {
                walk_ztrie(&lock.read().unwrap(), seen_bits);
            }
            if let Some(lock) = c.memo_rev.get() {
                walk_ztrie(&lock.read().unwrap(), seen_bits);
            }
        }

        {
            let x0 = self.l1.store.x0_rope.lock().unwrap();
            walk_rope(&x0, &mut seen_ropes, &mut seen_bits);
        }
        {
            let d0 = self.l1.store.del0_fwd_rope.lock().unwrap();
            walk_rope(&d0, &mut seen_ropes, &mut seen_bits);
        }
        for cell_opt in &self.cells {
            if let Some(c) = cell_opt {
                match &c.kind {
                    CellKind::Core {
                        p_acc,
                        accs: [a0, a1],
                        traj,
                        ..
                    } => {
                        walk_rope(p_acc, &mut seen_ropes, &mut seen_bits);
                        walk_rope(a0, &mut seen_ropes, &mut seen_bits);
                        walk_rope(a1, &mut seen_ropes, &mut seen_bits);
                        if let Some(ref t) = traj {
                            walk_rope(t, &mut seen_ropes, &mut seen_bits);
                        }
                    }
                    CellKind::Mgr { fwd, bwd, .. } => {
                        walk_rope(fwd, &mut seen_ropes, &mut seen_bits);
                        walk_rope(bwd, &mut seen_ropes, &mut seen_bits);
                    }
                    CellKind::WaitBeta {
                        w_ab,
                        accs_a: [aa0, aa1],
                        accs_b: [ab0, ab1],
                    } => {
                        walk_rope(w_ab, &mut seen_ropes, &mut seen_bits);
                        walk_rope(aa0, &mut seen_ropes, &mut seen_bits);
                        walk_rope(aa1, &mut seen_ropes, &mut seen_bits);
                        walk_rope(ab0, &mut seen_ropes, &mut seen_bits);
                        walk_rope(ab1, &mut seen_ropes, &mut seen_bits);
                    }
                    CellKind::WaitPair {
                        w_ab,
                        traj_a,
                        traj_b,
                        accs_a: [aa0, aa1],
                        accs_b: [ab0, ab1],
                        ..
                    } => {
                        walk_rope(w_ab, &mut seen_ropes, &mut seen_bits);
                        walk_rope(traj_a, &mut seen_ropes, &mut seen_bits);
                        walk_rope(traj_b, &mut seen_ropes, &mut seen_bits);
                        walk_rope(aa0, &mut seen_ropes, &mut seen_bits);
                        walk_rope(aa1, &mut seen_ropes, &mut seen_bits);
                        walk_rope(ab0, &mut seen_ropes, &mut seen_bits);
                        walk_rope(ab1, &mut seen_ropes, &mut seen_bits);
                    }
                }
            }
        }

        let live_r = self.l1.store.counters.live_ropes.load(Ordering::Relaxed);
        let live_b = self.l1.store.counters.live_bits.load(Ordering::Relaxed);
        let unreach_r = live_r.saturating_sub(seen_ropes.len());
        let unreach_b = live_b.saturating_sub(seen_bits.len());
        ReachabilityAudit {
            live_ropes: live_r,
            reachable_ropes: seen_ropes.len(),
            unreachable_ropes: unreach_r,
            live_bits: live_b,
            reachable_bits: seen_bits.len(),
            unreachable_bits: unreach_b,
            unreachable_total: unreach_r + unreach_b,
            zero_online_leaks: unreach_r == 0 && unreach_b == 0 && self.l1.live_l1_agents() == 0,
        }
    }

    pub fn teardown_and_audit_rc(&mut self) -> TeardownAudit {
        while self.l1.has_active_work() {
            self.l1.step_l1(L1Order::Fifo, None);
        }
        self.l1.completed.clear();
        for idx in 0..self.cells.len() {
            if self.cells[idx].is_some() {
                let cell = self.pop_node(idx as u32);
                self.release_cell_ropes(cell);
            }
        }
        self.active_deque.clear();
        for b in &mut self.prio_buckets {
            b.clear();
        }
        self.ready_waits.clear();
        self.root_mate = Endpoint::Unlinked;
        self.l1.drain_era();
        self.l1
            .store
            .teardown_constants(&mut self.l1.stats, &mut self.l1.era);

        let alloc_r = self.l1.store.counters.rope_allocated.load(Ordering::Relaxed);
        let alloc_b = self.l1.store.counters.bit_allocated.load(Ordering::Relaxed);
        let recl_r = self.l1.store.counters.rope_reclaimed.load(Ordering::Relaxed);
        let recl_b = self.l1.store.counters.bit_reclaimed.load(Ordering::Relaxed);
        let live_r = self.l1.store.counters.live_ropes.load(Ordering::Relaxed);
        let live_b = self.l1.store.counters.live_bits.load(Ordering::Relaxed);
        let rope_dir_sz = self.l1.store.rope_dir.total_entries();
        let bit_dir_sz = self.l1.store.bit_dir.total_entries();
        let live_ag = self.l1.live_l1_agents();
        TeardownAudit {
            allocated_memo_cells: alloc_r + alloc_b,
            reclaimed_memo_cells: recl_r + recl_b,
            live_memo_cells_after_teardown: live_r + live_b,
            live_rope_cells_after_teardown: live_r,
            live_bit_cells_after_teardown: live_b,
            live_l1_agents_after_teardown: live_ag,
            rope_dir_size: rope_dir_sz,
            bit_dir_size: bit_dir_sz,
            max_live_memo_cells: self
                .l1
                .store
                .counters
                .max_live_memo_cells
                .load(Ordering::Relaxed),
            max_live_l1_agents: self
                .l1
                .max_live_l1_agents
                .max(self.l1.store.max_live_l1_agents.load(Ordering::Relaxed)),
            leak_free: (alloc_r + alloc_b == recl_r + recl_b)
                && live_r == 0
                && live_b == 0
                && live_ag == 0
                && rope_dir_sz == 0
                && bit_dir_sz == 0,
        }
    }

    // =========================================================================
    // Exact Symbolic Dyadic-Point Readback (O(1) even for 10^21-bit terms!)
    // =========================================================================

    pub fn readback(&mut self, fuel: usize) -> Result<(TermArena, TermId), String> {
        use crate::num256::U256;
        type Ctx = Vec<((i64, u32), Vec<u8>)>;

        struct BitCanon {
            reps: Vec<BitRef>,
            buckets: FxHashMap<(U256, u64, u64), Vec<u32>>,
        }

        impl BitCanon {
            fn new() -> Self {
                let mut bc = Self {
                    reps: Vec::new(),
                    buckets: FxHashMap::default(),
                };
                bc.reps.push(BitRef::Empty);
                bc.buckets
                    .entry((U256::ZERO, 0, 0))
                    .or_default()
                    .push(0);
                bc
            }

            fn intern(&mut self, m: &mut IN4INMachine, b: BitRef) -> u32 {
                if b.is_empty() {
                    return 0;
                }
                let sig = (b.length(), b.h1(), b.h2());
                if let Some(cands) = self.buckets.get(&sig) {
                    for &cid in cands {
                        let rep = &self.reps[cid as usize];
                        if m.l1.ctx().bits().bit_eq_sync(rep, &b) {
                            m.l1.era.push_bit_era(b);
                            m.l1.drain_era();
                            return cid;
                        }
                    }
                }
                let id = self.reps.len() as u32;
                self.reps.push(b);
                self.buckets.entry(sig).or_default().push(id);
                id
            }

            fn release_all(self, m: &mut IN4INMachine) {
                for b in self.reps {
                    m.l1.era.push_bit_era(b);
                }
                m.l1.drain_era();
            }
        }

        let mut arena = TermArena::new();
        let mut canon = BitCanon::new();
        let mut rb_cache: FxHashMap<(u64, i64, u32), (i64, u32)> = FxHashMap::default();

        fn transport_ctx(
            m: &mut IN4INMachine,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u64, i64, u32), (i64, u32)>,
            ctx: &Ctx,
            w: &RopeRef,
        ) -> Ctx {
            if ctx.is_empty() || w.is_id() {
                return ctx.clone();
            }
            let mut out: Ctx = Vec::with_capacity(ctx.len());
            for ((slot, bid), stk) in ctx {
                let ckey = (w.uid(), *slot, *bid);
                let hit = if let Some(&h) = rb_cache.get(&ckey) {
                    h
                } else {
                    let b_in = canon.reps[*bid as usize].clone();
                    let (s2, b2) = m.l1.eval_point_sync(w, *slot, &b_in);
                    m.l1.era.push_bit_era(b_in);
                    m.l1.drain_era();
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
            m: &mut IN4INMachine,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u64, i64, u32), (i64, u32)>,
            traj: &RopeRef,
        ) -> (i64, u32) {
            let ckey = (traj.uid(), 0, 0);
            if let Some(&h) = rb_cache.get(&ckey) {
                return h;
            }
            let (s2, b2) = m.l1.eval_point_sync(traj, 0, &BitRef::Empty);
            let bid2 = canon.intern(m, b2);
            let pair = (s2, bid2);
            rb_cache.insert(ckey, pair);
            pair
        }

        fn step_out_rope(m: &IN4INMachine, ep: Endpoint) -> RopeRef {
            match ep {
                Endpoint::Port(nid, s) => match &m.cells[nid as usize].as_ref().unwrap().kind {
                    CellKind::Core { p_acc, accs, .. } => {
                        if s == 0 {
                            p_acc.clone()
                        } else {
                            accs[(s - 1) as usize].clone()
                        }
                    }
                    _ => RopeRef::Id,
                },
                _ => RopeRef::Id,
            }
        }

        fn go(
            m: &mut IN4INMachine,
            arena: &mut TermArena,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u64, i64, u32), (i64, u32)>,
            ep: Endpoint,
            env: &[(u32, Ctx)],
            ctx: Ctx,
            rem: usize,
        ) -> Result<TermId, String> {
            if rem == 0 {
                return Err("Readback fuel exhausted".into());
            }
            let w_out = step_out_rope(m, ep);
            let mut ctx1 = transport_ctx(m, canon, rb_cache, &ctx, &w_out);
            m.l1.era.push_rope_era(w_out);
            m.l1.drain_era();

            let mut nxt = m.get_mate(ep);
            while let Endpoint::Port(nid, s_in) = nxt {
                let mgr_pair = match &m.cells[nid as usize].as_ref().unwrap().kind {
                    CellKind::Mgr { fwd, bwd, .. } => Some((fwd.clone(), bwd.clone())),
                    _ => None,
                };
                if let Some((fwd, bwd)) = mgr_pair {
                    if s_in == 1 {
                        let wm = m.l1.ctx().mk_cat(Pass::Move(bwd), Pass::Move(fwd), 0);
                        ctx1 = transport_ctx(m, canon, rb_cache, &ctx1, &wm);
                        m.l1.era.push_rope_era(wm);
                        nxt = m.get_mate(Endpoint::Port(nid, 0));
                    } else {
                        let wm = {
                            let mut c = m.l1.ctx();
                            let rf = c.mk_rev(Pass::Move(fwd));
                            let rb = c.mk_rev(Pass::Move(bwd));
                            c.mk_cat(Pass::Move(rf), Pass::Move(rb), 0)
                        };
                        ctx1 = transport_ctx(m, canon, rb_cache, &ctx1, &wm);
                        m.l1.era.push_rope_era(wm);
                        nxt = m.get_mate(Endpoint::Port(nid, 1));
                    }
                    m.l1.drain_era();
                } else {
                    break;
                }
            }

            let (nid, slot) = match nxt {
                Endpoint::Port(n, s) => (n, s),
                Endpoint::Root => return Err("Readback hit ROOT".into()),
                _ => return Err(format!("Readback hit unexpected endpoint {:?}", nxt)),
            };

            let w_out_in = step_out_rope(m, nxt);
            let w_in = m.l1.ctx().mk_rev(Pass::Move(w_out_in));
            let ctx2 = transport_ctx(m, canon, rb_cache, &ctx1, &w_in);
            m.l1.era.push_rope_era(w_in);
            m.l1.drain_era();

            let (tag, traj_opt) = match &m.cells[nid as usize].as_ref().unwrap().kind {
                CellKind::Core { tag, traj, .. } => (*tag, traj.clone()),
                _ => return Err("Readback hit non-core cell".into()),
            };

            let res = match (tag, slot) {
                (CoreTag::NfrcPos | CoreTag::NfrcNeg | CoreTag::Frc, s) => {
                    let out_s = if s == 0 { 1 } else { 0 };
                    go(m, arena, canon, rb_cache, Endpoint::Port(nid, out_s), env, ctx2, rem - 1)
                }
                (CoreTag::Lam, 0) => {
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
                        Endpoint::Port(nid, 2),
                        &new_env,
                        inner_ctx,
                        rem - 1,
                    )?;
                    Ok(arena.lam(body))
                }
                (CoreTag::Lam, 1) => {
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
                (CoreTag::App, 2) => {
                    let f = go(m, arena, canon, rb_cache, Endpoint::Port(nid, 0), env, ctx2.clone(), rem - 1)?;
                    let a = go(m, arena, canon, rb_cache, Endpoint::Port(nid, 1), env, ctx2, rem - 1)?;
                    Ok(arena.app(f, a))
                }
                (CoreTag::LApp, 0) => {
                    let f = go(m, arena, canon, rb_cache, Endpoint::Port(nid, 2), env, ctx2.clone(), rem - 1)?;
                    let a = go(m, arena, canon, rb_cache, Endpoint::Port(nid, 1), env, ctx2, rem - 1)?;
                    Ok(arena.app(f, a))
                }
                (CoreTag::DupNeg | CoreTag::DupPos, 1 | 2) => {
                    let traj = traj_opt.as_ref().unwrap();
                    let k = iv_key(m, canon, rb_cache, traj);
                    let mut next_ctx = ctx2;
                    if let Some((_, stk)) = next_ctx.iter_mut().find(|(ek, _)| *ek == k) {
                        stk.push(slot);
                    } else {
                        next_ctx.push((k, vec![slot]));
                        next_ctx.sort_by(|a, b| a.0.cmp(&b.0));
                    }
                    go(m, arena, canon, rb_cache, Endpoint::Port(nid, 0), env, next_ctx, rem - 1)
                }
                (CoreTag::DupNeg | CoreTag::DupPos, 0) => {
                    let traj = traj_opt.as_ref().unwrap();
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
                    go(m, arena, canon, rb_cache, Endpoint::Port(nid, branch), env, next_ctx, rem - 1)
                }
                _ => Err(format!("Readback stuck at {:?} slot {}", tag, slot)),
            };
            if let Some(t) = traj_opt {
                m.l1.era.push_rope_era(t);
                m.l1.drain_era();
            }
            res
        }

        let res = go(
            self,
            &mut arena,
            &mut canon,
            &mut rb_cache,
            Endpoint::Root,
            &[],
            Vec::new(),
            fuel,
        );
        canon.release_all(self);
        res.map(|root_id| (arena, root_id))
    }
}
