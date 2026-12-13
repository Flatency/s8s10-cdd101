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
use std::time::{Duration, Instant};

use crate::bits::{BitCell, BitRef, LocalL1Stats, Pass};
use crate::fast_layer0::{AccelConfig, Layer0Net, Placement, RootDemand, Schedule as FastSchedule};
use crate::layer1::{
    L1Config, L1Net1T, L1Order, L1Result, L1Worker, RopeCell, RopeCtx, RopeRef, SharedL1Store,
    ZNode, ZTrieMap,
};
use crate::bigint::{live_bigs_count, BitLen, FxHashMap, FxHashSet, Rng64};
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
    ClosedBox,
}

impl CoreTag {
    #[inline(always)]
    pub const fn principal_pol(self) -> bool {
        match self {
            CoreTag::Lam
            | CoreTag::LApp
            | CoreTag::NfrcPos
            | CoreTag::EraPos
            | CoreTag::DupPos
            | CoreTag::ClosedBox => POS,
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
            CoreTag::EraPos | CoreTag::EraNeg | CoreTag::ClosedBox => 0,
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
        solo: bool,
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
    pub box_dups: u64,
    pub box_eras: u64,
    pub box_unboxes: u64,
    pub dyn_clones: u64,
    pub solo_shortcuts: u64,
    pub dead_app_eras: u64,
    pub layer0_completed: bool,
    pub layer0_fallback: bool,
    pub timed_out: bool,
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
    pub live_bigs_after_teardown: isize,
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

#[derive(Copy, Clone, Debug)]
enum L0EraTask {
    Pair(u32, u32),
    DeadApp(u32, u32),
    Solo(u32, u8, u32),
    DeadMgr(u32, u32),
}

// =============================================================================
// Main Unified Fused Two-Layer S8S10-IN4IN Machine (`IN4INMachine`)
// =============================================================================

pub struct IN4INMachine {
    pub l1: L1Net1T,
    pub cells: Vec<Option<L0Cell>>,
    cell_gen: Vec<u32>,
    next_gen: u32,
    free_ids: Vec<u32>,
    live_l0: usize,
    next_orig_id: i64,
    pub root_mate: Endpoint,
    active_deque: VecDeque<(u32, u32)>,
    prio_buckets: [VecDeque<(u32, u32)>; 4],
    pub use_demand_prio: bool,
    pub use_demand_walk: bool,
    pub accel: AccelConfig,
    placement: Placement,
    src_arena: Option<Arc<TermArena>>,
    boxable: Vec<u8>,
    era_queue: VecDeque<L0EraTask>,
    in_drain: bool,
    dirty_origs: FxHashSet<i64>,
    bfs_vis: Vec<u32>,
    bfs_mark: Vec<u32>,
    bfs_o2n: Vec<u32>,
    bfs_epoch: u32,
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
            cell_gen: Vec::with_capacity(256),
            next_gen: 1,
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
            use_demand_walk: false,
            accel: AccelConfig::disabled(),
            placement: Placement::AllApp,
            src_arena: None,
            boxable: Vec::new(),
            era_queue: VecDeque::new(),
            in_drain: false,
            dirty_origs: FxHashSet::default(),
            bfs_vis: Vec::with_capacity(64),
            bfs_mark: Vec::new(),
            bfs_o2n: Vec::new(),
            bfs_epoch: 0,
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
        let g = self.next_gen;
        self.next_gen = self.next_gen.wrapping_add(1).max(1);
        let id = if let Some(slot) = self.free_ids.pop() {
            self.cells[slot as usize] = Some(cell);
            self.cell_gen[slot as usize] = g;
            slot
        } else {
            let slot = self.cells.len() as u32;
            self.cells.push(Some(cell));
            self.cell_gen.push(g);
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
        self.alloc_core_full(tag, p_acc, accs, traj, lvl, orig_id, false)
    }

    pub fn alloc_core_full(
        &mut self,
        tag: CoreTag,
        p_acc: RopeRef,
        accs: [RopeRef; 2],
        traj: Option<RopeRef>,
        lvl: Option<i64>,
        orig_id: Option<i64>,
        solo: bool,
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
        } else if tag == CoreTag::ClosedBox {
            orig_id.unwrap_or(-1)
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
                solo: tag == CoreTag::DupNeg && solo,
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
                | (CoreTag::ClosedBox, CoreTag::App)
                | (CoreTag::LApp, CoreTag::App)
                | (CoreTag::LApp, CoreTag::Frc)
                | (CoreTag::LApp, CoreTag::NfrcNeg) => 1,
                (CoreTag::Lam, CoreTag::NfrcNeg)
                | (CoreTag::ClosedBox, CoreTag::NfrcNeg)
                | (CoreTag::ClosedBox, CoreTag::Frc)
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
    fn pop_active_l0_lifo(&mut self) -> (u32, u32) {
        if self.use_demand_prio {
            for b in 0..4 {
                if let Some(p) = self.prio_buckets[b].pop_back() {
                    return p;
                }
            }
            unreachable!()
        } else {
            self.active_deque.pop_back().unwrap()
        }
    }

    #[inline]
    pub fn link(&mut self, a: Endpoint, b: Endpoint) {
        self.link_inner(a, b, true);
    }

    #[inline]
    fn link_inner(&mut self, a: Endpoint, b: Endpoint, enqueue: bool) {
        if a == b {
            self.closed_loops += 1;
            return;
        }
        self.set_mate(a, b);
        self.set_mate(b, a);
        if let (Endpoint::Port(na, sa), Endpoint::Port(nb, sb)) = (a, b) {
            if sa == 0 && sb == 0 {
                let pa = self.cells[na as usize].as_ref().unwrap().principal_pol();
                let pb = self.cells[nb as usize].as_ref().unwrap().principal_pol();
                debug_assert!(pa != pb, "Same polarity principal link: {:?} -- {:?}", a, b);
                let pair = if pa == POS { (na, nb) } else { (nb, na) };
                if enqueue && !self.use_demand_walk {
                    if self.use_demand_prio {
                        let bk = self.pair_bucket(pair.0, pair.1);
                        self.prio_buckets[bk].push_back(pair);
                    } else {
                        self.active_deque.push_back(pair);
                    }
                }
                if self.accel.enable_eager_era {
                    let is_era_p = matches!(
                        self.cells[pair.0 as usize].as_ref().unwrap().kind,
                        CellKind::Core { tag: CoreTag::EraPos, .. }
                    );
                    let is_era_n = matches!(
                        self.cells[pair.1 as usize].as_ref().unwrap().kind,
                        CellKind::Core { tag: CoreTag::EraNeg, .. }
                    );
                    if is_era_p || is_era_n {
                        self.era_queue.push_back(L0EraTask::Pair(pair.0, pair.1));
                    }
                }
            } else if self.accel.enable_eager_era {
                let ka = &self.cells[na as usize].as_ref().unwrap().kind;
                let kb = &self.cells[nb as usize].as_ref().unwrap().kind;
                // DeadMgr: Era.0 linked to Mgr.1 -> erase Mgr immediately!
                if sa == 0
                    && matches!(ka, CellKind::Core { tag: CoreTag::EraPos | CoreTag::EraNeg, .. })
                    && sb == 1
                    && matches!(kb, CellKind::Mgr { .. })
                {
                    self.era_queue.push_back(L0EraTask::DeadMgr(nb, na));
                } else if sb == 0
                    && matches!(kb, CellKind::Core { tag: CoreTag::EraPos | CoreTag::EraNeg, .. })
                    && sa == 1
                    && matches!(ka, CellKind::Mgr { .. })
                {
                    self.era_queue.push_back(L0EraTask::DeadMgr(na, nb));
                } else {
                    if self.accel.enable_solo {
                        if sa == 0
                            && matches!(ka, CellKind::Core { tag: CoreTag::EraNeg, .. })
                            && (sb == 1 || sb == 2)
                            && matches!(kb, CellKind::Core { tag: CoreTag::DupNeg, solo: true, .. })
                        {
                            self.era_queue.push_back(L0EraTask::Solo(nb, sb, na));
                        } else if sb == 0
                            && matches!(kb, CellKind::Core { tag: CoreTag::EraNeg, .. })
                            && (sa == 1 || sa == 2)
                            && matches!(ka, CellKind::Core { tag: CoreTag::DupNeg, solo: true, .. })
                        {
                            self.era_queue.push_back(L0EraTask::Solo(na, sa, nb));
                        }
                    }
                    if self.accel.enable_dead_app {
                        if sa == 0
                            && matches!(ka, CellKind::Core { tag: CoreTag::EraNeg, .. })
                            && sb == 2
                            && matches!(kb, CellKind::Core { tag: CoreTag::App, .. })
                        {
                            self.era_queue.push_back(L0EraTask::DeadApp(nb, na));
                        } else if sb == 0
                            && matches!(kb, CellKind::Core { tag: CoreTag::EraNeg, .. })
                            && sa == 2
                            && matches!(ka, CellKind::Core { tag: CoreTag::App, .. })
                        {
                            self.era_queue.push_back(L0EraTask::DeadApp(na, nb));
                        }
                    }
                }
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
    // O(N) Iterative Converged Compiler (ClosedBox + Solo DupNeg + DemandWalk)
    // =========================================================================

    fn bind_tree_converged(
        &mut self,
        src: Endpoint,
        uses: &[(Endpoint, u32)],
        binder_inner_depth: u32,
    ) {
        match uses.len() {
            0 => {
                let e = self.alloc_core_full(
                    CoreTag::EraNeg,
                    RopeRef::Id,
                    [RopeRef::Id, RopeRef::Id],
                    None,
                    None,
                    None,
                    false,
                );
                self.link(src, Endpoint::Port(e, 0));
            }
            1 => {
                let (u_port, u_depth) = uses[0];
                let cnt = (u_depth - binder_inner_depth) as i64;
                if cnt > 0 {
                    let w = self.l1.ctx().mk_bshift(0, cnt, false);
                    if let Endpoint::Port(sn, ss) = src {
                        debug_assert!(ss == 1 || ss == 2);
                        if let CellKind::Core { accs, .. } =
                            &mut self.cells[sn as usize].as_mut().unwrap().kind
                        {
                            accs[(ss - 1) as usize] = w;
                        }
                    } else {
                        unreachable!("bind_tree src must be aux port");
                    }
                }
                self.link(src, u_port);
            }
            n => {
                let mid = n / 2;
                let fk = self.alloc_core_full(
                    CoreTag::DupNeg,
                    RopeRef::Id,
                    [RopeRef::Id, RopeRef::Id],
                    Some(RopeRef::Id),
                    None,
                    None,
                    true,
                );
                self.link(src, Endpoint::Port(fk, 0));
                self.bind_tree_converged(
                    Endpoint::Port(fk, 1),
                    &uses[..mid],
                    binder_inner_depth,
                );
                self.bind_tree_converged(
                    Endpoint::Port(fk, 2),
                    &uses[mid..],
                    binder_inner_depth,
                );
            }
        }
    }

    /// Emit a closed subterm iteratively; `root_p_acc` is placed directly on the root node's `p_acc`
    /// (zero extra `Mgr` allocation, strictly level-invariant for `ClosedBox` unboxing!).
    /// Returns the `u32` node ID of the emitted root `Core` node.
    fn emit_subterm_converged(
        &mut self,
        arena: &TermArena,
        root: TermId,
        root_sink: Endpoint,
        root_p_acc: RopeRef,
        box_root: bool,
        enqueue_root: bool,
    ) -> u32 {
        enum Frame {
            Enter(TermId, Endpoint, RopeRef, usize, bool, bool),
            ExitLam(u32, usize),
        }

        let mut env: Vec<Vec<(Endpoint, u32)>> = Vec::new();
        let mut stack = vec![Frame::Enter(
            root,
            root_sink,
            root_p_acc,
            0,
            box_root,
            enqueue_root,
        )];
        let mut root_node_id = u32::MAX;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(tid, sink, p_acc, path_len, allow_box, enq) => match arena.get(tid) {
                    TermNode::Var(idx) => {
                        debug_assert!(p_acc.is_id());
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
                            let bid = self.alloc_core_full(
                                CoreTag::ClosedBox,
                                p_acc,
                                [RopeRef::Id, RopeRef::Id],
                                None,
                                None,
                                Some(tid.0 as i64),
                                false,
                            );
                            if root_node_id == u32::MAX {
                                root_node_id = bid;
                            }
                            self.link_inner(Endpoint::Port(bid, 0), sink, enq);
                        } else {
                            let d = env.len();
                            let nid = self.alloc_core_full(
                                CoreTag::Lam,
                                p_acc,
                                [RopeRef::Id, RopeRef::Id],
                                None,
                                None,
                                None,
                                false,
                            );
                            if root_node_id == u32::MAX {
                                root_node_id = nid;
                            }
                            self.link_inner(Endpoint::Port(nid, 0), sink, enq);
                            env.push(Vec::new());
                            stack.push(Frame::ExitLam(nid, d));
                            stack.push(Frame::Enter(
                                body,
                                Endpoint::Port(nid, 2),
                                RopeRef::Id,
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
                        let (tag, out_slot, fn_slot, pa, a1) = if active {
                            (CoreTag::App, 2u8, 0u8, RopeRef::Id, p_acc)
                        } else {
                            (CoreTag::LApp, 0u8, 2u8, p_acc, RopeRef::Id)
                        };
                        let nid = self.alloc_core_full(
                            tag,
                            pa,
                            [RopeRef::Id, a1],
                            None,
                            None,
                            None,
                            false,
                        );
                        if root_node_id == u32::MAX {
                            root_node_id = nid;
                        }
                        self.link_inner(Endpoint::Port(nid, out_slot), sink, enq);
                        stack.push(Frame::Enter(
                            arg,
                            Endpoint::Port(nid, 1),
                            RopeRef::Id,
                            path_len + 1,
                            true,
                            true,
                        ));
                        stack.push(Frame::Enter(
                            func,
                            Endpoint::Port(nid, fn_slot),
                            RopeRef::Id,
                            path_len + 1,
                            true,
                            true,
                        ));
                    }
                },
                Frame::ExitLam(nid, d) => {
                    let uses = env.pop().unwrap();
                    self.bind_tree_converged(Endpoint::Port(nid, 1), &uses, (d + 1) as u32);
                }
            }
        }
        root_node_id
    }

    pub fn compile_term_converged(
        &mut self,
        arena: Arc<TermArena>,
        root: TermId,
        placement: Placement,
        root_demand: RootDemand,
        accel: AccelConfig,
    ) -> usize {
        assert!(arena.is_closed(root), "IN4INMachine requires a closed lambda-term");
        self.placement = placement;
        self.accel = accel;
        if accel.enable_closed_box {
            self.boxable = arena.compute_boxable_lams(root, accel.closed_nf_only);
            self.src_arena = Some(arena.clone());
        } else {
            self.boxable.clear();
            self.src_arena = None;
        }
        let root_sink = match root_demand {
            RootDemand::Nfrc => {
                let rd = self.alloc_core(
                    CoreTag::NfrcNeg,
                    RopeRef::Id,
                    [RopeRef::Id, RopeRef::Id],
                    None,
                    None,
                    None,
                );
                self.link(Endpoint::Root, Endpoint::Port(rd, 1));
                Endpoint::Port(rd, 0)
            }
            RootDemand::Frc => {
                let rd = self.alloc_core(
                    CoreTag::Frc,
                    RopeRef::Id,
                    [RopeRef::Id, RopeRef::Id],
                    None,
                    None,
                    None,
                );
                self.link(Endpoint::Root, Endpoint::Port(rd, 1));
                Endpoint::Port(rd, 0)
            }
            RootDemand::None => Endpoint::Root,
        };
        self.emit_subterm_converged(&arena, root, root_sink, RopeRef::Id, false, true);
        self.live_l0
    }

    fn unbox_closed_box(&mut self, bid: u32, enqueue_root: bool) -> u32 {
        let cell = self.pop_node(bid);
        let other = cell.ports[0];
        let (tid, p_acc, [a0, a1]) = match cell.kind {
            CellKind::Core {
                tag: CoreTag::ClosedBox,
                p_acc,
                accs,
                orig_id,
                ..
            } => (TermId(orig_id as u32), p_acc, accs),
            _ => unreachable!("unbox_closed_box on non-ClosedBox"),
        };
        self.l1.era.push_rope_era(a0);
        self.l1.era.push_rope_era(a1);
        self.stats.box_unboxes += 1;
        let arena = self
            .src_arena
            .as_ref()
            .expect("IN4IN ClosedBox without src_arena")
            .clone();
        self.emit_subterm_converged(&arena, tid, other, p_acc, false, enqueue_root)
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
        let (tag, p_acc, accs, traj, orig_id, solo) = match core.kind {
            CellKind::Core {
                tag,
                p_acc,
                accs,
                traj,
                orig_id,
                solo,
            } => (tag, p_acc, accs, traj, orig_id, solo),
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
        let nc = self.alloc_core_full(
            tag,
            new_p_acc,
            accs,
            traj,
            None,
            if orig_id >= 0 { Some(orig_id) } else { None },
            solo,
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

    fn try_dyn_clone(&mut self, lam_id: u32, dup_id: u32) -> bool {
        let max_k = self.accel.max_dyn_clone;
        if max_k == 0 {
            return false;
        }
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
            let cu = match self.cells[u as usize].as_ref() {
                Some(c) => c,
                None => return false,
            };
            let arity = match &cu.kind {
                CellKind::WaitBeta { .. } | CellKind::WaitPair { .. } => return false,
                CellKind::Core { tag: CoreTag::DupPos, .. } => return false,
                CellKind::Core {
                    tag: CoreTag::DupNeg,
                    solo: false,
                    ..
                } => return false,
                CellKind::Core { tag, .. } => tag.aux_arity(),
                CellKind::Mgr { .. } => 1,
            };
            let start_s = if u == lam_id { 1 } else { 0 };
            for s in start_s..=arity {
                let nb = cu.ports[s];
                let (v, vs) = match nb {
                    Endpoint::Port(vn, vs) => (vn, vs),
                    _ => return false,
                };
                if v == dup_id || (v == lam_id && vs == 0) {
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

        // Closed component verified! Clone in place and eliminate `dup_id`.
        let dup = self.pop_node(dup_id);
        let e1 = dup.ports[1];
        let e2 = dup.ports[2];
        let (pb_acc, [ba0, ba1], b_traj) = match dup.kind {
            CellKind::Core {
                p_acc, accs, traj, ..
            } => (p_acc, accs, traj),
            _ => unreachable!(),
        };
        if let Some(t) = b_traj {
            self.l1.era.push_rope_era(t);
        }
        let pa_acc = match &mut self.cells[lam_id as usize].as_mut().unwrap().kind {
            CellKind::Core { p_acc, .. } => std::mem::replace(p_acc, RopeRef::Id),
            _ => unreachable!(),
        };
        let w_ab = {
            let mut ctx = self.l1.ctx();
            let rev_pb = ctx.mk_rev(Pass::Move(pb_acc));
            ctx.mk_cat(Pass::Move(pa_acc), Pass::Move(rev_pb), 0)
        };
        if let CellKind::Core { p_acc, .. } =
            &mut self.cells[lam_id as usize].as_mut().unwrap().kind
        {
            *p_acc = w_ab.clone();
        }

        let comp = std::mem::take(&mut self.bfs_vis);
        if self.bfs_o2n.len() < self.cells.len() {
            self.bfs_o2n.resize(self.cells.len(), u32::MAX);
        }
        let mut ormp: Vec<(i64, i64)> = Vec::new();
        for &u in &comp {
            let nu = match &self.cells[u as usize].as_ref().unwrap().kind {
                CellKind::Core {
                    tag,
                    p_acc,
                    accs,
                    traj,
                    orig_id,
                    solo,
                } => {
                    let tag = *tag;
                    let solo = *solo;
                    let p_clone = if u == lam_id {
                        w_ab.clone()
                    } else {
                        p_acc.clone()
                    };
                    let a_clone = [accs[0].clone(), accs[1].clone()];
                    let t_clone = traj.clone();
                    let oid = *orig_id;
                    let noid = if tag.is_dup() {
                        if let Some(&(_, mapped)) = ormp.iter().find(|&&(k, _)| k == oid) {
                            Some(mapped)
                        } else {
                            let fresh = self.next_orig_id;
                            self.next_orig_id += 1;
                            ormp.push((oid, fresh));
                            Some(fresh)
                        }
                    } else if tag == CoreTag::ClosedBox {
                        Some(oid)
                    } else {
                        None
                    };
                    self.alloc_core_full(tag, p_clone, a_clone, t_clone, None, noid, solo)
                }
                CellKind::Mgr { orient, fwd, bwd } => {
                    let orient = *orient;
                    let f = fwd.clone();
                    let b = bwd.clone();
                    self.alloc_mgr(orient, f, b)
                }
                _ => unreachable!(),
            };
            self.bfs_o2n[u as usize] = nu;
        }
        self.l1.era.push_rope_era(w_ab);
        let clone_root = self.bfs_o2n[lam_id as usize];
        for &u in &comp {
            let arity = self.cells[u as usize].as_ref().unwrap().aux_arity();
            let start_s = if u == lam_id { 1 } else { 0 };
            for s in start_s..=arity {
                let nb = self.cells[u as usize].as_ref().unwrap().ports[s];
                if let Endpoint::Port(vn, vs) = nb {
                    if (u, s as u8) < (vn, vs) {
                        let nu = self.bfs_o2n[u as usize];
                        let nv = self.bfs_o2n[vn as usize];
                        self.link(Endpoint::Port(nu, s as u8), Endpoint::Port(nv, vs));
                    }
                }
            }
        }
        // Connect `lam_id.0 --(ba0)--> e1` and `clone_root.0 --(ba1)--> e2`
        if ba0.is_id() {
            self.link(Endpoint::Port(lam_id, 0), e1);
        } else {
            let m0 = self.alloc_mgr(POS, ba0, RopeRef::Id);
            self.stats.born_managers += 1;
            self.link(Endpoint::Port(lam_id, 0), Endpoint::Port(m0, 1));
            self.link(Endpoint::Port(m0, 0), e1);
        }
        if ba1.is_id() {
            self.link(Endpoint::Port(clone_root, 0), e2);
        } else {
            let m1 = self.alloc_mgr(POS, ba1, RopeRef::Id);
            self.stats.born_managers += 1;
            self.link(Endpoint::Port(clone_root, 0), Endpoint::Port(m1, 1));
            self.link(Endpoint::Port(m1, 0), e2);
        }
        self.stats.u_commits += 1;
        self.stats.dyn_clones += 1;
        self.bfs_vis = comp;
        true
    }

    fn step_pair_l0(&mut self, pos_id: u32, neg_id: u32) {
        self.step_pair_l0_impl(pos_id, neg_id, None);
    }

    fn step_pair_l0_impl(&mut self, pos_id: u32, neg_id: u32, mut sync_worker: Option<&mut L1Worker>) {
        if self.live_waits > 0 {
            self.stats.l0_steps_while_query_in_flight += 1;
        }
        // Accelerator A1: ClosedBox >< {App, Frc, NfrcNeg} unboxes ClosedBox in place!
        if let (
            Some(L0Cell {
                kind: CellKind::Core {
                    tag: CoreTag::ClosedBox,
                    ..
                },
                ..
            }),
            Some(L0Cell {
                kind: CellKind::Core { tag: tb, .. },
                ..
            }),
        ) = (
            self.cells[pos_id as usize].as_ref(),
            self.cells[neg_id as usize].as_ref(),
        ) {
            if !matches!(tb, CoreTag::EraNeg | CoreTag::DupNeg) {
                let new_lam = self.unbox_closed_box(pos_id, false);
                self.step_pair_l0_impl(new_lam, neg_id, sync_worker);
                return;
            }
        }
        // Accelerator A2: Bounded dynamic closed-component clone (`Lam >< DupNeg`)
        if self.accel.max_dyn_clone > 0 {
            if let (
                Some(L0Cell {
                    kind: CellKind::Core {
                        tag: CoreTag::Lam, ..
                    },
                    ..
                }),
                Some(L0Cell {
                    kind: CellKind::Core {
                        tag: CoreTag::DupNeg,
                        ..
                    },
                    ..
                }),
            ) = (
                self.cells[pos_id as usize].as_ref(),
                self.cells[neg_id as usize].as_ref(),
            ) {
                if self.try_dyn_clone(pos_id, neg_id) {
                    return;
                }
            }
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

            // Native Core_pos >< Core_neg (C1–C26 + ClosedBox)
            (CellKind::Core { .. }, CellKind::Core { .. }) => {
                let (ta, pa_acc, [aa0, aa1], a_traj, a_orig, _a_solo) = match a.kind {
                    CellKind::Core {
                        tag,
                        p_acc,
                        accs,
                        traj,
                        orig_id,
                        solo,
                    } => (tag, p_acc, accs, traj, orig_id, solo),
                    _ => unreachable!(),
                };
                let (tb, pb_acc, [ba0, ba1], b_traj, b_orig, b_solo) = match b.kind {
                    CellKind::Core {
                        tag,
                        p_acc,
                        accs,
                        traj,
                        orig_id,
                        solo,
                    } => (tag, p_acc, accs, traj, orig_id, solo),
                    _ => unreachable!(),
                };

                // C1–C9: Erasers FIRST
                if ta == CoreTag::EraPos || tb == CoreTag::EraNeg {
                    is_commit = true;
                    self.stats.era_commits += 1;
                    if ta == CoreTag::ClosedBox {
                        self.stats.box_eras += 1;
                    }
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
                        // ClosedBox >< DupNeg: O(1) level-invariant box duplication!
                        (CoreTag::ClosedBox, CoreTag::DupNeg) => {
                            is_commit = true;
                            self.stats.box_dups += 1;
                            self.l1.era.push_rope_era(aa0);
                            self.l1.era.push_rope_era(aa1);
                            if let Some(t) = b_traj {
                                self.l1.era.push_rope_era(t);
                            }
                            let b0 = self.alloc_core_full(
                                CoreTag::ClosedBox,
                                w_ab.clone(),
                                [RopeRef::Id, RopeRef::Id],
                                None,
                                None,
                                Some(a_orig),
                                false,
                            );
                            self.l1.ctx().note_move_rope(&w_ab);
                            let b1 = self.alloc_core_full(
                                CoreTag::ClosedBox,
                                w_ab,
                                [RopeRef::Id, RopeRef::Id],
                                None,
                                None,
                                Some(a_orig),
                                false,
                            );
                            self.emit_wire_pure(
                                &mut buf,
                                Endpoint::Port(b0, 0),
                                POS,
                                Endpoint::Sock(0),
                                ba0,
                                &mut born,
                            );
                            self.emit_wire_pure(
                                &mut buf,
                                Endpoint::Port(b1, 0),
                                POS,
                                Endpoint::Sock(1),
                                ba1,
                                &mut born,
                            );
                            self.end_contract(&buf);
                        }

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
                            let c0 = self.alloc_core_full(
                                tb,
                                rev_w,
                                [RopeRef::Id, RopeRef::Id],
                                b_traj,
                                None,
                                if tb == CoreTag::DupNeg { Some(b_orig) } else { None },
                                tb == CoreTag::DupNeg && b_solo,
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

                        // C16: lam >< app (Inline O(1) in DemandWalk; NON-BLOCKING `WaitBeta` in async/MT!)
                        (CoreTag::Lam, CoreTag::App) => {
                            if let Some(worker) = sync_worker.take() {
                                is_commit = true;
                                self.stats.beta_commits += 1;
                                let ans = if w_ab.is_id() || w_ab.lo() > 0 {
                                    self.l1.stats.l1_steps += 1;
                                    self.l1.stats.query_beta_steps += 1;
                                    self.l1.stats.beta_o1_skips += 1;
                                    true
                                } else if w_ab.ts() == 0 {
                                    self.l1.stats.l1_steps += 1;
                                    self.l1.stats.query_beta_steps += 1;
                                    self.l1.stats.beta_o1_skips += 1;
                                    w_ab.sh() == 0
                                } else if let Some(rc) = w_ab.as_cell() {
                                    if let Some((s_c, _)) = rc.base_pt.get() {
                                        self.l1.stats.l1_steps += 3;
                                        self.l1.stats.query_beta_steps += 2;
                                        self.l1.stats.memo_base_hits += 1;
                                        *s_c == 0
                                    } else {
                                        worker.eval_query_beta(w_ab.clone())
                                    }
                                } else {
                                    worker.eval_query_beta(w_ab.clone())
                                };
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
                                    ba0,
                                    &mut born,
                                );
                                self.emit_wire_fused(
                                    &mut buf,
                                    Endpoint::Sock(1),
                                    POS,
                                    aa1,
                                    Pass::Move(w_beta),
                                    Endpoint::Sock(3),
                                    ba1,
                                    &mut born,
                                );
                                self.end_contract(&buf);
                            } else {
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
                        }

                        // C17/C23: dupPos >< dupNeg (Inline + Per-Origin Rule M in DemandWalk; NON-BLOCKING `WaitPair` in async/MT!)
                        (CoreTag::DupPos, CoreTag::DupNeg) => {
                            if let Some(worker) = sync_worker.take() {
                                is_commit = true;
                                let ta_r = a_traj.unwrap();
                                let tb_r = b_traj.unwrap();
                                // Per-Origin Rule M: clean identical origin => guaranteed annihilation in O(1)!
                                let ans = if a_orig == b_orig
                                    && a_orig >= 0
                                    && !self.dirty_origs.contains(&a_orig)
                                {
                                    self.l1.stats.l1_steps += 1;
                                    self.l1.stats.query_pair_steps += 1;
                                    self.l1.stats.stab_cancels += 1;
                                    true
                                } else {
                                    let p_ja = self
                                        .l1
                                        .ctx()
                                        .mk_cat(Pass::Share(&ta_r), Pass::Share(&w_ab), 0);
                                    let eq = if p_ja.ptr_eq(&tb_r) {
                                        self.l1.stats.l1_steps += 1;
                                        self.l1.stats.query_pair_steps += 1;
                                        self.l1.stats.stab_cancels += 1;
                                        self.l1.era.push_rope_era(p_ja);
                                        true
                                    } else {
                                        let w_loop = {
                                            let mut ctx = self.l1.ctx();
                                            let rev_b = ctx.mk_rev(Pass::Share(&tb_r));
                                            ctx.mk_cat(Pass::Share(&p_ja), Pass::Move(rev_b), 0)
                                        };
                                        if w_loop.is_id()
                                            || w_loop.lo() > 0
                                            || (w_loop.ts() == 0 && w_loop.sh() == 0)
                                        {
                                            self.l1.stats.l1_steps += 1;
                                            self.l1.stats.query_pair_steps += 1;
                                            self.l1.stats.stab_cancels += 1;
                                            self.l1.era.push_rope_era(w_loop);
                                            self.l1.era.push_rope_era(p_ja);
                                            true
                                        } else if w_loop.ts() == 0 && w_loop.sh() != 0 {
                                            self.l1.stats.l1_steps += 1;
                                            self.l1.stats.query_pair_steps += 1;
                                            self.l1.stats.stab_cancels += 1;
                                            self.l1.era.push_rope_era(w_loop);
                                            self.l1.era.push_rope_era(p_ja);
                                            false
                                        } else {
                                            self.l1.stats.l1_steps += 1;
                                            self.l1.stats.query_pair_steps += 1;
                                            self.l1.era.push_rope_era(w_loop);
                                            worker.eval_query_pair_post_stab(p_ja, tb_r.clone())
                                        }
                                    };
                                    if !eq {
                                        if a_orig >= 0 {
                                            self.dirty_origs.insert(a_orig);
                                        }
                                        if b_orig >= 0 {
                                            self.dirty_origs.insert(b_orig);
                                        }
                                    }
                                    eq
                                };
                                if ans {
                                    self.stats.dup_ann += 1;
                                    self.l1.era.push_rope_era(ta_r);
                                    self.l1.era.push_rope_era(tb_r);
                                    self.emit_wire_fused(
                                        &mut buf,
                                        Endpoint::Sock(0),
                                        POS,
                                        aa0,
                                        Pass::Share(&w_ab),
                                        Endpoint::Sock(2),
                                        ba0,
                                        &mut born,
                                    );
                                    self.emit_wire_fused(
                                        &mut buf,
                                        Endpoint::Sock(1),
                                        POS,
                                        aa1,
                                        Pass::Move(w_ab),
                                        Endpoint::Sock(3),
                                        ba1,
                                        &mut born,
                                    );
                                } else {
                                    self.stats.dup_comm += 1;
                                    let (p_ja, p_jb) = {
                                        let mut ctx = self.l1.ctx();
                                        let p_ja =
                                            ctx.mk_cat(Pass::Move(ta_r), Pass::Share(&w_ab), 0);
                                        let rev_w = ctx.mk_rev(Pass::Share(&w_ab));
                                        let p_jb =
                                            ctx.mk_cat(Pass::Move(tb_r), Pass::Move(rev_w), 0);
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
                                        Some(b_orig),
                                    );
                                    self.l1.ctx().note_move_rope(&p_jb);
                                    let c1 = self.alloc_core(
                                        CoreTag::DupNeg,
                                        RopeRef::Id,
                                        [w2, w3],
                                        Some(p_jb),
                                        None,
                                        Some(b_orig),
                                    );
                                    let f0 = self.alloc_core(
                                        CoreTag::DupPos,
                                        RopeRef::Id,
                                        [RopeRef::Id, RopeRef::Id],
                                        Some(p_ja.clone()),
                                        None,
                                        Some(a_orig),
                                    );
                                    self.l1.ctx().note_move_rope(&p_ja);
                                    let f1 = self.alloc_core(
                                        CoreTag::DupPos,
                                        RopeRef::Id,
                                        [RopeRef::Id, RopeRef::Id],
                                        Some(p_ja),
                                        None,
                                        Some(a_orig),
                                    );
                                    let ra0 = self.l1.ctx().mk_rev(Pass::Move(aa0));
                                    let ra1 = self.l1.ctx().mk_rev(Pass::Move(aa1));
                                    self.emit_wire_pure(
                                        &mut buf,
                                        Endpoint::Sock(0),
                                        POS,
                                        Endpoint::Port(c0, 0),
                                        ra0,
                                        &mut born,
                                    );
                                    self.emit_wire_pure(
                                        &mut buf,
                                        Endpoint::Sock(1),
                                        POS,
                                        Endpoint::Port(c1, 0),
                                        ra1,
                                        &mut born,
                                    );
                                    self.emit_wire_pure(
                                        &mut buf,
                                        Endpoint::Port(f0, 0),
                                        POS,
                                        Endpoint::Sock(2),
                                        ba0,
                                        &mut born,
                                    );
                                    self.emit_wire_pure(
                                        &mut buf,
                                        Endpoint::Port(f1, 0),
                                        POS,
                                        Endpoint::Sock(3),
                                        ba1,
                                        &mut born,
                                    );
                                    buf.patch(Endpoint::Port(c0, 1), Endpoint::Port(f0, 1));
                                    buf.patch(Endpoint::Port(c0, 2), Endpoint::Port(f1, 1));
                                    buf.patch(Endpoint::Port(c1, 1), Endpoint::Port(f0, 2));
                                    buf.patch(Endpoint::Port(c1, 2), Endpoint::Port(f1, 2));
                                }
                                self.end_contract(&buf);
                            } else {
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
                                let p_ja =
                                    self.l1.ctx().mk_cat(Pass::Share(&ta_r), Pass::Share(&w_ab), 0);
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
                            let f0 = self.alloc_core_full(
                                CoreTag::DupNeg,
                                RopeRef::Id,
                                [RopeRef::Id, RopeRef::Id],
                                Some(p_jb.clone()),
                                None,
                                Some(b_orig),
                                b_solo,
                            );
                            self.l1.ctx().note_move_rope(&p_jb);
                            let f1 = self.alloc_core_full(
                                CoreTag::DupNeg,
                                RopeRef::Id,
                                [RopeRef::Id, RopeRef::Id],
                                Some(p_jb),
                                None,
                                Some(b_orig),
                                b_solo,
                            );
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
            !self.has_active_l0() && self.ready_waits.is_empty() && self.live_waits == 0;
    }

    // =========================================================================
    // Genuine Multi-Core Non-Blocking Layer-0 + Layer-1 Execution (`run_mt`)
    // =========================================================================

    /// Apples-to-apples single-threaded execution using the same `L1Worker` evaluator as `run_mt`,
    /// with zero thread-spawn or mutex queue overhead (exact 1T baseline for 1T vs 2T vs 4T scaling!).
    pub fn run_fast_1t(&mut self, max_commits: u64, max_wall_s: f64) {
        self.run_fast_1t_sched(false, max_commits, max_wall_s);
    }

    pub fn run_fast_1t_sched(&mut self, use_lifo: bool, max_commits: u64, max_wall_s: f64) {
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
                let (wid, ans) = if use_lifo {
                    self.ready_waits.pop_back().unwrap()
                } else {
                    self.ready_waits.pop_front().unwrap()
                };
                self.step_wait_wake(wid, ans);
            } else if self.has_active_l0() {
                self.sample_concurrency();
                let (p, n) = if use_lifo {
                    self.pop_active_l0_lifo()
                } else {
                    self.pop_active_l0_fifo()
                };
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
        self.run_mt_sched(num_threads, false, max_commits, max_wall_s);
    }

    pub fn run_mt_sched(
        &mut self,
        num_threads: usize,
        use_lifo: bool,
        max_commits: u64,
        max_wall_s: f64,
    ) {
        if num_threads <= 1 {
            self.run_fast_1t_sched(use_lifo, max_commits, max_wall_s);
            return;
        }
        let t0 = Instant::now();
        let num_workers = num_threads - 1;
        let queue = MtSharedQueue::new();
        self.mt_dispatch_sink = Some(queue.clone());

        let worker_handles: Vec<thread::JoinHandle<(LocalL1Stats, u64)>> = (0..num_workers)
            .map(|wid| {
                let q = queue.clone();
                let store = self.l1.store.clone();
                thread::Builder::new()
                    .name(format!("in4in-l1-{}", wid))
                    .stack_size(16 * 1024 * 1024)
                    .spawn(move || {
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
                    .expect("spawn L1 worker thread")
            })
            .collect();

        // Thread 0 also owns a local L1Worker to assist when L0 runs out of ready work!
        let mut l0_assist = L1Worker::new(self.l1.store.clone());
        let mut res_buf: Vec<L1Result> = Vec::with_capacity(128);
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
                let (wid, ans) = if use_lifo {
                    self.ready_waits.pop_back().unwrap()
                } else {
                    self.ready_waits.pop_front().unwrap()
                };
                self.step_wait_wake(wid, ans);
            } else if self.has_active_l0() {
                self.sample_concurrency();
                let (p, n) = if use_lifo {
                    self.pop_active_l0_lifo()
                } else {
                    self.pop_active_l0_fifo()
                };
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
            if !self.l1.era.is_empty() && (self.l1.era.len() >= 4 || !self.has_active_l0()) {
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
            !self.has_active_l0() && self.ready_waits.is_empty() && self.live_waits == 0;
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
            if let Some(Some(ref sc)) = c.shortcut.get() {
                walk_rope(sc, seen_ropes, seen_bits);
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
        self.era_queue.clear();
        self.dirty_origs.clear();
        self.ready_waits.clear();
        self.src_arena = None;
        self.boxable.clear();
        self.root_mate = Endpoint::Unlinked;
        self.l1.drain_era();
        self.l1
            .store
            .teardown_constants(&mut self.l1.stats, &mut self.l1.era);
        self.l1.stats.max_bit_len = BitLen::ZERO;

        let alloc_r = self.l1.store.counters.rope_allocated.load(Ordering::Relaxed);
        let alloc_b = self.l1.store.counters.bit_allocated.load(Ordering::Relaxed);
        let recl_r = self.l1.store.counters.rope_reclaimed.load(Ordering::Relaxed);
        let recl_b = self.l1.store.counters.bit_reclaimed.load(Ordering::Relaxed);
        let live_r = self.l1.store.counters.live_ropes.load(Ordering::Relaxed);
        let live_b = self.l1.store.counters.live_bits.load(Ordering::Relaxed);
        let rope_dir_sz = self.l1.store.rope_dir.total_entries();
        let bit_dir_sz = self.l1.store.bit_dir.total_entries();
        let live_ag = self.l1.live_l1_agents();
        let live_bigs = live_bigs_count();
        TeardownAudit {
            allocated_memo_cells: alloc_r + alloc_b,
            reclaimed_memo_cells: recl_r + recl_b,
            live_memo_cells_after_teardown: live_r + live_b,
            live_rope_cells_after_teardown: live_r,
            live_bit_cells_after_teardown: live_b,
            live_l1_agents_after_teardown: live_ag,
            live_bigs_after_teardown: live_bigs,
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
        type Ctx = Vec<((i64, u32), Vec<u8>)>;

        struct BitCanon {
            reps: Vec<BitRef>,
            buckets: FxHashMap<(BitLen, u64, u64), Vec<u32>>,
        }

        impl BitCanon {
            fn new() -> Self {
                let mut bc = Self {
                    reps: Vec::new(),
                    buckets: FxHashMap::default(),
                };
                bc.reps.push(BitRef::Empty);
                bc.buckets
                    .entry((BitLen::ZERO, 0, 0))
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
            if tag == CoreTag::ClosedBox && slot == 0 {
                if let Some(t) = traj_opt {
                    m.l1.era.push_rope_era(t);
                    m.l1.drain_era();
                }
                m.unbox_closed_box(nid, false);
                return go(m, arena, canon, rb_cache, ep, env, ctx, rem - 1);
            }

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

    // =========================================================================
    // DemandWalk + EagerEra + In-Place LApp Forcing on Two-Layer Fused IN4IN
    // =========================================================================

    #[inline]
    fn is_live_gen(&self, ep: Endpoint, g: u32) -> bool {
        match ep {
            Endpoint::Root => true,
            Endpoint::Port(nid, _) => {
                let id = nid as usize;
                id < self.cells.len() && self.cells[id].is_some() && self.cell_gen[id] == g
            }
            _ => false,
        }
    }

    #[inline]
    fn is_reducible_aux(&self, nid: u32, slot: u8) -> bool {
        match &self.cells[nid as usize].as_ref().unwrap().kind {
            CellKind::Core {
                tag: CoreTag::App, ..
            } => slot == 2,
            CellKind::Core {
                tag: CoreTag::DupNeg,
                ..
            } => slot == 1 || slot == 2,
            CellKind::Mgr { .. } => slot == 1,
            _ => false,
        }
    }

    #[inline]
    fn force_lapp_in_place(&mut self, nid: u32) {
        let (out_m, fn_m) = {
            let cell = self.cells[nid as usize].as_mut().unwrap();
            match &mut cell.kind {
                CellKind::Core {
                    tag, p_acc, accs, ..
                } => {
                    debug_assert_eq!(*tag, CoreTag::LApp);
                    *tag = CoreTag::App;
                    std::mem::swap(p_acc, &mut accs[1]);
                }
                _ => unreachable!("force_lapp_in_place on non-LApp"),
            }
            let out_m = cell.ports[0];
            let fn_m = cell.ports[2];
            cell.ports[0] = fn_m;
            cell.ports[2] = out_m;
            (out_m, fn_m)
        };
        self.set_mate(out_m, Endpoint::Port(nid, 2));
        self.set_mate(fn_m, Endpoint::Port(nid, 0));
        if self.accel.enable_eager_era {
            if let Endpoint::Port(fn_id, 0) = fn_m {
                if matches!(
                    self.cells[fn_id as usize].as_ref().unwrap().kind,
                    CellKind::Core {
                        tag: CoreTag::EraPos,
                        ..
                    }
                ) {
                    self.era_queue.push_back(L0EraTask::Pair(fn_id, nid));
                }
            }
            if self.accel.enable_dead_app {
                if let Endpoint::Port(out_id, 0) = out_m {
                    if matches!(
                        self.cells[out_id as usize].as_ref().unwrap().kind,
                        CellKind::Core {
                            tag: CoreTag::EraNeg,
                            ..
                        }
                    ) {
                        self.era_queue.push_back(L0EraTask::DeadApp(nid, out_id));
                    }
                }
            }
        }
    }

    fn step_pair_sync(
        &mut self,
        pos_id: u32,
        neg_id: u32,
        _queue: &MtSharedQueue,
        worker: &mut L1Worker,
    ) {
        self.step_pair_l0_impl(pos_id, neg_id, Some(worker));
        if !self.l1.era.is_empty() && self.l1.era.len() >= 16 {
            self.l1.drain_era();
        }
        if !worker.era.is_empty() && worker.era.len() >= 16 {
            worker.drain_era();
        }
    }

    fn drain_era_l0(
        &mut self,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
        queue: &MtSharedQueue,
        worker: &mut L1Worker,
    ) -> bool {
        if !self.accel.enable_eager_era || self.in_drain || self.era_queue.is_empty() {
            return true;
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
                L0EraTask::Pair(p, n) => {
                    let valid = match (
                        self.cells[p as usize].as_ref(),
                        self.cells[n as usize].as_ref(),
                    ) {
                        (Some(cp), Some(cn)) => {
                            cp.ports[0] == Endpoint::Port(n, 0)
                                && cn.ports[0] == Endpoint::Port(p, 0)
                                && cp.principal_pol() == POS
                                && cn.principal_pol() == NEG
                        }
                        _ => false,
                    };
                    if valid {
                        self.step_pair_sync(p, n, queue, worker);
                        *steps += 1;
                    }
                }
                L0EraTask::DeadMgr(m_id, e_id) => {
                    let valid = match (
                        self.cells[m_id as usize].as_ref(),
                        self.cells[e_id as usize].as_ref(),
                    ) {
                        (
                            Some(cm @ L0Cell { kind: CellKind::Mgr { .. }, .. }),
                            Some(L0Cell {
                                kind:
                                    CellKind::Core {
                                        tag: CoreTag::EraPos | CoreTag::EraNeg,
                                        ..
                                    },
                                ..
                            }),
                        ) => cm.ports[1] == Endpoint::Port(e_id, 0),
                        _ => false,
                    };
                    if !valid {
                        continue;
                    }
                    let m = self.pop_node(m_id);
                    let other = m.ports[0];
                    self.release_cell_ropes(m);
                    self.link(other, Endpoint::Port(e_id, 0));
                    self.stats.l0_silent_steps += 1;
                }
                L0EraTask::DeadApp(a_id, e_id) => {
                    let valid = match (
                        self.cells[a_id as usize].as_ref(),
                        self.cells[e_id as usize].as_ref(),
                    ) {
                        (
                            Some(ca @ L0Cell {
                                kind: CellKind::Core { tag: CoreTag::App, .. },
                                ..
                            }),
                            Some(L0Cell {
                                kind: CellKind::Core { tag: CoreTag::EraNeg, .. },
                                ..
                            }),
                        ) => ca.ports[2] == Endpoint::Port(e_id, 0),
                        _ => false,
                    };
                    if !valid {
                        continue;
                    }
                    let app_cell = self.pop_node(a_id);
                    let era_cell = self.pop_node(e_id);
                    let ep0 = app_cell.ports[0];
                    let ep1 = app_cell.ports[1];
                    self.release_cell_ropes(app_cell);
                    self.release_cell_ropes(era_cell);
                    let e0 = self.alloc_core(
                        CoreTag::EraNeg,
                        RopeRef::Id,
                        [RopeRef::Id, RopeRef::Id],
                        None,
                        None,
                        None,
                    );
                    let e1 = self.alloc_core(
                        CoreTag::EraNeg,
                        RopeRef::Id,
                        [RopeRef::Id, RopeRef::Id],
                        None,
                        None,
                        None,
                    );
                    self.link(ep0, Endpoint::Port(e0, 0));
                    self.link(ep1, Endpoint::Port(e1, 0));
                    self.stats.u_commits += 1;
                    self.stats.era_commits += 1;
                    self.stats.dead_app_eras += 1;
                    *steps += 1;
                }
                L0EraTask::Solo(d_id, ds, e_id) => {
                    let valid = match (
                        self.cells[d_id as usize].as_ref(),
                        self.cells[e_id as usize].as_ref(),
                    ) {
                        (
                            Some(cd @ L0Cell {
                                kind:
                                    CellKind::Core {
                                        tag: CoreTag::DupNeg,
                                        solo: true,
                                        ..
                                    },
                                ..
                            }),
                            Some(L0Cell {
                                kind: CellKind::Core { tag: CoreTag::EraNeg, .. },
                                ..
                            }),
                        ) => cd.ports[ds as usize] == Endpoint::Port(e_id, 0),
                        _ => false,
                    };
                    if !valid {
                        continue;
                    }
                    let ks = if ds == 1 { 2u8 } else { 1u8 };
                    let (ep0, epk) = {
                        let cd = self.cells[d_id as usize].as_ref().unwrap();
                        (cd.ports[0], cd.ports[ks as usize])
                    };
                    if matches!(ep0, Endpoint::Port(n, _) if n == d_id)
                        || matches!(epk, Endpoint::Port(n, _) if n == d_id)
                    {
                        continue;
                    }
                    let dup_cell = self.pop_node(d_id);
                    let era_cell = self.pop_node(e_id);
                    self.release_cell_ropes(era_cell);
                    let (p_acc, [a0, a1], traj) = match dup_cell.kind {
                        CellKind::Core {
                            p_acc, accs, traj, ..
                        } => (p_acc, accs, traj),
                        _ => unreachable!(),
                    };
                    if let Some(t) = traj {
                        self.l1.era.push_rope_era(t);
                    }
                    let (keep_a, drop_a) = if ks == 1 { (a0, a1) } else { (a1, a0) };
                    self.l1.era.push_rope_era(drop_a);
                    let w = {
                        let mut ctx = self.l1.ctx();
                        let rp = ctx.mk_rev(Pass::Move(p_acc));
                        ctx.mk_cat(Pass::Move(rp), Pass::Move(keep_a), 0)
                    };
                    if w.is_id() {
                        self.link(ep0, epk);
                    } else {
                        let m = self.alloc_mgr(POS, w, RopeRef::Id);
                        self.stats.born_managers += 1;
                        self.link(ep0, Endpoint::Port(m, 1));
                        self.link(Endpoint::Port(m, 0), epk);
                    }
                    self.stats.u_commits += 1;
                    self.stats.solo_shortcuts += 1;
                    *steps += 1;
                }
            }
            if !self.l1.era.is_empty() && self.l1.era.len() >= 16 {
                self.l1.drain_era();
            }
        }
        self.in_drain = false;
        ok
    }

    fn whnf_port(
        &mut self,
        start_ep: Endpoint,
        start_gen: u32,
        steps: &mut u64,
        max_steps: u64,
        deadline: Option<Instant>,
        queue: &MtSharedQueue,
        worker: &mut L1Worker,
    ) -> bool {
        enum WhnfFrame {
            Enter(Endpoint, u32),
            AfterChild(Endpoint, u32, u32, u32),
        }
        let mut whnf_stack: Vec<WhnfFrame> = Vec::with_capacity(64);
        whnf_stack.push(WhnfFrame::Enter(start_ep, start_gen));

        while let Some(frame) = whnf_stack.pop() {
            if !self.drain_era_l0(steps, max_steps, deadline, queue, worker) {
                return false;
            }
            if *steps >= max_steps {
                self.stats.halted = false;
                return false;
            }
            if let Some(dl) = deadline {
                if (*steps & 1023) == 0 && Instant::now() >= dl {
                    self.stats.timed_out = true;
                    return false;
                }
            }
            match frame {
                WhnfFrame::Enter(ep, eg) => {
                    if !self.is_live_gen(ep, eg) {
                        continue;
                    }
                    let target = self.get_mate(ep);
                    let (nid, slot) = match target {
                        Endpoint::Port(n, s) => (n, s),
                        _ => continue,
                    };
                    let ngen = self.cell_gen[nid as usize];
                    let is_mgr = matches!(
                        self.cells[nid as usize].as_ref().unwrap().kind,
                        CellKind::Mgr { .. }
                    );
                    if is_mgr {
                        let is_pos_mgr = self.cells[nid as usize]
                            .as_ref()
                            .unwrap()
                            .principal_pol();
                        if slot == 0 {
                            if let Endpoint::Port(ep_nid, 0) = ep {
                                let (p, n) = if is_pos_mgr {
                                    (nid, ep_nid)
                                } else {
                                    (ep_nid, nid)
                                };
                                self.step_pair_sync(p, n, queue, worker);
                                *steps += 1;
                            } else {
                                whnf_stack.push(WhnfFrame::Enter(Endpoint::Port(nid, 1), ngen));
                            }
                        } else {
                            let p_ep = Endpoint::Port(nid, 0);
                            let mm = self.get_mate(p_ep);
                            if let Endpoint::Port(mid, ms) = mm {
                                if ms == 0 {
                                    let (p, n) = if is_pos_mgr {
                                        (nid, mid)
                                    } else {
                                        (mid, nid)
                                    };
                                    self.step_pair_sync(p, n, queue, worker);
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
                    let tag = match &self.cells[nid as usize].as_ref().unwrap().kind {
                        CellKind::Core { tag, .. } => *tag,
                        _ => continue,
                    };
                    match (tag, slot) {
                        (CoreTag::LApp, 0) => {
                            self.force_lapp_in_place(nid);
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                        (CoreTag::App, 2) | (CoreTag::DupNeg, 1 | 2) => {
                            let p_ep = Endpoint::Port(nid, 0);
                            let fm = self.get_mate(p_ep);
                            if let Endpoint::Port(fid, fs) = fm {
                                if fs == 0 {
                                    let is_lapp = matches!(
                                        self.cells[fid as usize].as_ref().unwrap().kind,
                                        CellKind::Core {
                                            tag: CoreTag::LApp,
                                            ..
                                        }
                                    );
                                    if is_lapp {
                                        self.force_lapp_in_place(fid);
                                        whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                        whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                    } else {
                                        self.step_pair_sync(fid, nid, queue, worker);
                                        *steps += 1;
                                        whnf_stack.push(WhnfFrame::Enter(ep, eg));
                                    }
                                } else if self.is_reducible_aux(fid, fs) {
                                    whnf_stack.push(WhnfFrame::AfterChild(ep, eg, nid, ngen));
                                    whnf_stack.push(WhnfFrame::Enter(p_ep, ngen));
                                }
                            }
                        }
                        (CoreTag::DupPos | CoreTag::EraPos, 0) => {
                            if let Endpoint::Port(ep_nid, 0) = ep {
                                self.step_pair_sync(nid, ep_nid, queue, worker);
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
                    if self.cells[child_id as usize].is_none()
                        || self.cell_gen[child_id as usize] != child_gen
                    {
                        whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        continue;
                    }
                    let c_ep = Endpoint::Port(child_id, 0);
                    let cm = self.get_mate(c_ep);
                    if let Endpoint::Port(mid, 0) = cm {
                        let child_is_mgr = matches!(
                            self.cells[child_id as usize].as_ref().unwrap().kind,
                            CellKind::Mgr { .. }
                        );
                        let is_lapp = matches!(
                            self.cells[mid as usize].as_ref().unwrap().kind,
                            CellKind::Core {
                                tag: CoreTag::LApp,
                                ..
                            }
                        );
                        let child_is_pos = self.cells[child_id as usize]
                            .as_ref()
                            .unwrap()
                            .principal_pol();
                        if is_lapp && !child_is_mgr {
                            self.force_lapp_in_place(mid);
                            whnf_stack.push(WhnfFrame::AfterChild(ep, eg, child_id, child_gen));
                            whnf_stack.push(WhnfFrame::Enter(c_ep, child_gen));
                        } else {
                            let (p, n) = if child_is_pos {
                                (child_id, mid)
                            } else {
                                (mid, child_id)
                            };
                            self.step_pair_sync(p, n, queue, worker);
                            *steps += 1;
                            whnf_stack.push(WhnfFrame::Enter(ep, eg));
                        }
                    }
                }
            }
        }
        self.drain_era_l0(steps, max_steps, deadline, queue, worker)
    }

    pub fn run_and_readback_demand_walk(
        &mut self,
        max_steps: u64,
        fuel: usize,
        deadline: Option<Instant>,
    ) -> Result<Option<(TermArena, TermId)>, String> {
        type ReadCtx = Vec<((i64, u32), Vec<u8>)>;

        struct BitCanon {
            reps: Vec<BitRef>,
            buckets: FxHashMap<(BitLen, u64, u64), Vec<u32>>,
        }

        impl BitCanon {
            fn new() -> Self {
                let mut bc = Self {
                    reps: Vec::new(),
                    buckets: FxHashMap::default(),
                };
                bc.reps.push(BitRef::Empty);
                bc.buckets
                    .entry((BitLen::ZERO, 0, 0))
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

        fn transport_ctx(
            m: &mut IN4INMachine,
            canon: &mut BitCanon,
            rb_cache: &mut FxHashMap<(u64, i64, u32), (i64, u32)>,
            ctx: &ReadCtx,
            w: &RopeRef,
        ) -> ReadCtx {
            if ctx.is_empty() || w.is_id() {
                return ctx.clone();
            }
            let mut out: ReadCtx = Vec::with_capacity(ctx.len());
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

        let t0 = Instant::now();
        self.use_demand_walk = true;
        let queue = MtSharedQueue::new();
        self.mt_dispatch_sink = Some(queue.clone());
        let mut worker = L1Worker::new(self.l1.store.clone());

        let mut arena = TermArena::new();
        let mut canon = BitCanon::new();
        let mut rb_cache: FxHashMap<(u64, i64, u32), (i64, u32)> = FxHashMap::default();
        enum Frame {
            Enter(Endpoint, u32, ReadCtx),
            ExitLam,
            BuildApp,
        }
        let mut env: Vec<(u32, ReadCtx)> = Vec::new();
        let mut stack: Vec<Frame> = vec![Frame::Enter(Endpoint::Root, 0, Vec::new())];
        let mut results: Vec<TermId> = Vec::new();
        let mut steps = 0u64;
        let mut rem = fuel;
        let mut out_res: Result<Option<(TermArena, TermId)>, String> = Ok(None);
        let mut finished = true;

        'outer: while let Some(frame) = stack.pop() {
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
                Frame::Enter(mut ep, mut eg, mut ctx) => loop {
                    if rem == 0 {
                        out_res = Err("IN4IN demand-walk readback fuel exhausted".into());
                        finished = false;
                        break 'outer;
                    }
                    rem -= 1;
                    if !self.whnf_port(ep, eg, &mut steps, max_steps, deadline, &queue, &mut worker)
                    {
                        finished = false;
                        out_res = Ok(None);
                        break 'outer;
                    }

                    // Peek past any passive Mgr chain to detect ClosedBox BEFORE transporting `ctx`!
                    let mut peek = self.get_mate(ep);
                    while let Endpoint::Port(mid, ms) = peek {
                        if matches!(
                            self.cells[mid as usize].as_ref().unwrap().kind,
                            CellKind::Mgr { .. }
                        ) {
                            peek = self.get_mate(Endpoint::Port(mid, if ms == 0 { 1 } else { 0 }));
                        } else {
                            break;
                        }
                    }
                    if let Endpoint::Port(cb_id, 0) = peek {
                        if matches!(
                            self.cells[cb_id as usize].as_ref().unwrap().kind,
                            CellKind::Core {
                                tag: CoreTag::ClosedBox,
                                ..
                            }
                        ) {
                            self.unbox_closed_box(cb_id, false);
                            continue;
                        }
                    }

                    // Now transport `ctx` across `w_out(ep)` -> Mgrs -> `rev(w_out(nxt))`!
                    let w_out = step_out_rope(self, ep);
                    let mut ctx1 = transport_ctx(self, &mut canon, &mut rb_cache, &ctx, &w_out);
                    self.l1.era.push_rope_era(w_out);
                    self.l1.drain_era();

                    let mut nxt = self.get_mate(ep);
                    while let Endpoint::Port(nid, s_in) = nxt {
                        let mgr_pair = match &self.cells[nid as usize].as_ref().unwrap().kind {
                            CellKind::Mgr { fwd, bwd, .. } => Some((fwd.clone(), bwd.clone())),
                            _ => None,
                        };
                        if let Some((fwd, bwd)) = mgr_pair {
                            if s_in == 1 {
                                let wm = self.l1.ctx().mk_cat(Pass::Move(bwd), Pass::Move(fwd), 0);
                                ctx1 = transport_ctx(self, &mut canon, &mut rb_cache, &ctx1, &wm);
                                self.l1.era.push_rope_era(wm);
                                nxt = self.get_mate(Endpoint::Port(nid, 0));
                            } else {
                                let wm = {
                                    let mut c = self.l1.ctx();
                                    let rf = c.mk_rev(Pass::Move(fwd));
                                    let rb = c.mk_rev(Pass::Move(bwd));
                                    c.mk_cat(Pass::Move(rf), Pass::Move(rb), 0)
                                };
                                ctx1 = transport_ctx(self, &mut canon, &mut rb_cache, &ctx1, &wm);
                                self.l1.era.push_rope_era(wm);
                                nxt = self.get_mate(Endpoint::Port(nid, 1));
                            }
                            self.l1.drain_era();
                        } else {
                            break;
                        }
                    }

                    let (nid, slot) = match nxt {
                        Endpoint::Port(n, s) => (n, s),
                        other => {
                            out_res = Err(format!("IN4IN demand-walk hit non-port {:?}", other));
                            finished = false;
                            break 'outer;
                        }
                    };
                    let w_out_in = step_out_rope(self, nxt);
                    let w_in = self.l1.ctx().mk_rev(Pass::Move(w_out_in));
                    let ctx2 = transport_ctx(self, &mut canon, &mut rb_cache, &ctx1, &w_in);
                    self.l1.era.push_rope_era(w_in);
                    self.l1.drain_era();

                    let ng = self.cell_gen[nid as usize];
                    let (tag, traj_opt) = match &self.cells[nid as usize].as_ref().unwrap().kind {
                        CellKind::Core { tag, traj, .. } => (*tag, traj.clone()),
                        _ => {
                            out_res = Err("IN4IN demand-walk hit non-core cell".into());
                            finished = false;
                            break 'outer;
                        }
                    };
                    match (tag, slot) {
                        (CoreTag::NfrcPos | CoreTag::NfrcNeg | CoreTag::Frc, s) => {
                            ctx = ctx2;
                            ep = Endpoint::Port(nid, if s == 0 { 1 } else { 0 });
                            eg = ng;
                        }
                        (CoreTag::Lam, 0) => {
                            let inner_ctx: ReadCtx = ctx2
                                .iter()
                                .map(|((s, bid), stk)| ((*s + 1, *bid), stk.clone()))
                                .collect();
                            env.push((nid, ctx2));
                            stack.push(Frame::ExitLam);
                            ctx = inner_ctx;
                            ep = Endpoint::Port(nid, 2);
                            eg = ng;
                        }
                        (CoreTag::Lam, 1) => {
                            let outer: ReadCtx = ctx2
                                .iter()
                                .filter(|((s, _), _)| *s >= 1)
                                .map(|((s, bid), stk)| ((*s - 1, *bid), stk.clone()))
                                .collect();
                            let found = env
                                .iter()
                                .rev()
                                .position(|(bnid, bctx)| *bnid == nid && *bctx == outer);
                            match found {
                                Some(rev_i) => {
                                    results.push(arena.var(rev_i as u32));
                                    break;
                                }
                                None => {
                                    if let Some(t) = traj_opt {
                                        self.l1.era.push_rope_era(t);
                                        self.l1.drain_era();
                                    }
                                    out_res =
                                        Err(format!("Unbound lam {} in IN4IN demand-walk", nid));
                                    finished = false;
                                    break 'outer;
                                }
                            }
                        }
                        (CoreTag::App, 2) => {
                            stack.push(Frame::BuildApp);
                            stack.push(Frame::Enter(Endpoint::Port(nid, 1), ng, ctx2.clone()));
                            ctx = ctx2;
                            ep = Endpoint::Port(nid, 0);
                            eg = ng;
                        }
                        (CoreTag::DupNeg | CoreTag::DupPos, 1 | 2) => {
                            let traj = traj_opt.as_ref().unwrap();
                            let k = iv_key(self, &mut canon, &mut rb_cache, traj);
                            let mut next_ctx = ctx2;
                            if let Some((_, stk)) = next_ctx.iter_mut().find(|(ek, _)| *ek == k) {
                                stk.push(slot);
                            } else {
                                next_ctx.push((k, vec![slot]));
                                next_ctx.sort_by(|a, b| a.0.cmp(&b.0));
                            }
                            ctx = next_ctx;
                            ep = Endpoint::Port(nid, 0);
                            eg = ng;
                        }
                        (CoreTag::DupNeg | CoreTag::DupPos, 0) => {
                            let traj = traj_opt.as_ref().unwrap();
                            let k = iv_key(self, &mut canon, &mut rb_cache, traj);
                            let mut next_ctx = ctx2;
                            let pos = match next_ctx.iter().position(|(ek, _)| *ek == k) {
                                Some(p) => p,
                                None => {
                                    if let Some(t) = traj_opt {
                                        self.l1.era.push_rope_era(t);
                                        self.l1.drain_era();
                                    }
                                    out_res =
                                        Err("Missing dup stack key in IN4IN demand-walk".into());
                                    finished = false;
                                    break 'outer;
                                }
                            };
                            let branch = next_ctx[pos].1.pop().unwrap();
                            if next_ctx[pos].1.is_empty() {
                                next_ctx.remove(pos);
                            }
                            ctx = next_ctx;
                            ep = Endpoint::Port(nid, branch);
                            eg = ng;
                        }
                        (t, s) => {
                            if let Some(tr) = traj_opt {
                                self.l1.era.push_rope_era(tr);
                                self.l1.drain_era();
                            }
                            out_res = Err(format!("IN4IN demand-walk stuck at {:?} slot {}", t, s));
                            finished = false;
                            break 'outer;
                        }
                    }
                    if let Some(t) = traj_opt {
                        self.l1.era.push_rope_era(t);
                        self.l1.drain_era();
                    }
                },
            }
        }

        // Clean up worker, canon, and dispatch sink so ZERO MemoCells leak!
        canon.release_all(self);
        worker.drain_era();
        self.l1.stats.merge_from(&worker.stats);
        self.mt_dispatch_sink = None;
        self.l1.drain_era();
        self.stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if finished {
            self.stats.halted = true;
            Ok(Some((arena, results.pop().unwrap())))
        } else {
            out_res
        }
    }
}

// =============================================================================
// Converged Two-Stage Reducer: Layer-0 32B Zero-BK Fast-Start -> Two-Layer IN4IN
// =============================================================================

#[derive(Clone, Debug)]
pub struct ConvergedConfig {
    pub l1: L1Config,
    pub accel: AccelConfig,
    pub enable_layer0_fast_start: bool,
    pub placement: Placement,
    pub root_demand: RootDemand,
    pub schedule: FastSchedule,
    pub threads: usize,
}

impl Default for ConvergedConfig {
    fn default() -> Self {
        Self {
            l1: L1Config::default(),
            accel: AccelConfig::default(),
            enable_layer0_fast_start: true,
            placement: Placement::AllLapp,
            root_demand: RootDemand::None,
            schedule: FastSchedule::DemandWalk,
            threads: 1,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ConvergedResult {
    pub stats: IN4INStats,
    pub l1_stats: LocalL1Stats,
    pub max_bit_len_bits: u32,
    pub max_bit_len_dec: String,
    pub audit: TeardownAudit,
    pub readback: Option<(TermArena, TermId)>,
}

/// Converged `in4in_fused_rs v0.3.0` reducer:
/// 1. Speculatively executes 32-byte `Layer0Net` Zero-BK fast-start (`0` Layer-1 `MemoCell`s!).
/// 2. If it finishes without `dup_comm` (`orig(a) != orig(b)`), returns immediately with `0` Layer-1 allocs.
/// 3. On the very first `dup_comm`, seamlessly promotes to Two-Layer Fused `IN4INMachine`
///    (with `DemandWalk`, `ClosedBox`, `DynClone`, `EagerEra`, `RepMod`, `Deque`, `OnceLock` shortcut,
///    and 100% iterative `ERA` zero-leak teardown!).
pub fn reduce_converged(
    arena: &TermArena,
    root: TermId,
    cfg: ConvergedConfig,
    max_steps: u64,
    max_wall_s: f64,
    do_readback: bool,
) -> Result<ConvergedResult, String> {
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
                    let stats = IN4INStats {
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
                        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
                        ..IN4INStats::default()
                    };
                    let audit = TeardownAudit {
                        allocated_memo_cells: 0,
                        reclaimed_memo_cells: 0,
                        live_memo_cells_after_teardown: 0,
                        live_rope_cells_after_teardown: 0,
                        live_bit_cells_after_teardown: 0,
                        live_l1_agents_after_teardown: 0,
                        live_bigs_after_teardown: live_bigs_count(),
                        rope_dir_size: 0,
                        bit_dir_size: 0,
                        max_live_memo_cells: 0,
                        max_live_l1_agents: 0,
                        leak_free: true,
                    };
                    return Ok(ConvergedResult {
                        stats,
                        l1_stats: LocalL1Stats::default(),
                        max_bit_len_bits: 0,
                        max_bit_len_dec: "0".to_string(),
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
                let stats = IN4INStats {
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
                    wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
                    ..IN4INStats::default()
                };
                let audit = TeardownAudit {
                    allocated_memo_cells: 0,
                    reclaimed_memo_cells: 0,
                    live_memo_cells_after_teardown: 0,
                    live_rope_cells_after_teardown: 0,
                    live_bit_cells_after_teardown: 0,
                    live_l1_agents_after_teardown: 0,
                    live_bigs_after_teardown: live_bigs_count(),
                    rope_dir_size: 0,
                    bit_dir_size: 0,
                    max_live_memo_cells: 0,
                    max_live_l1_agents: 0,
                    leak_free: true,
                };
                return Ok(ConvergedResult {
                    stats,
                    l1_stats: LocalL1Stats::default(),
                    max_bit_len_bits: 0,
                    max_bit_len_dec: "0".to_string(),
                    audit,
                    readback: rb,
                });
            }
            l0_fallback = true;
        }
    }

    // Stage 1: Promote seamlessly to Two-Layer Fused IN4INMachine!
    let mut m = IN4INMachine::new(cfg.l1);
    let shared_arena = Arc::new(arena.clone());
    if cfg.schedule == FastSchedule::DemandWalk {
        m.use_demand_walk = true;
        m.compile_term_converged(
            shared_arena,
            root,
            cfg.placement,
            cfg.root_demand,
            cfg.accel,
        );
        let rb = m.run_and_readback_demand_walk(max_steps, 5_000_000, deadline)?;
        let max_bit_len_bits = m.l1.stats.max_bit_len.bit_len();
        let max_bit_len_dec = m.l1.stats.max_bit_len.to_decimal_string();
        m.l1.stats.max_bit_len = BitLen::ZERO;
        let l1_stats = m.l1.stats.clone();
        let mut stats = m.stats.clone();
        stats.layer0_completed = false;
        stats.layer0_fallback = l0_fallback;
        stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let audit = m.teardown_and_audit_rc();
        Ok(ConvergedResult {
            stats,
            l1_stats,
            max_bit_len_bits,
            max_bit_len_dec,
            audit,
            readback: if do_readback { rb } else { None },
        })
    } else {
        m.use_demand_prio = cfg.schedule == FastSchedule::DemandPrio;
        m.compile_term_converged(
            shared_arena,
            root,
            cfg.placement,
            cfg.root_demand,
            cfg.accel,
        );
        let rem_s = if max_wall_s > 0.0 {
            (max_wall_s - t0.elapsed().as_secs_f64()).max(0.001)
        } else {
            0.0
        };
        m.run_mt_sched(
            cfg.threads.max(1),
            cfg.schedule == FastSchedule::Lifo,
            max_steps,
            rem_s,
        );
        let rb = if do_readback && m.stats.halted {
            Some(m.readback(5_000_000)?)
        } else {
            None
        };
        let max_bit_len_bits = m.l1.stats.max_bit_len.bit_len();
        let max_bit_len_dec = m.l1.stats.max_bit_len.to_decimal_string();
        m.l1.stats.max_bit_len = BitLen::ZERO;
        let l1_stats = m.l1.stats.clone();
        let mut stats = m.stats.clone();
        stats.layer0_completed = false;
        stats.layer0_fallback = l0_fallback;
        stats.wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let audit = m.teardown_and_audit_rc();
        Ok(ConvergedResult {
            stats,
            l1_stats,
            max_bit_len_bits,
            max_bit_len_dec,
            audit,
            readback: rb,
        })
    }
}
