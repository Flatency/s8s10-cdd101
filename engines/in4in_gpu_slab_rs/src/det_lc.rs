//! Track 54C / 55F / 56C / 57F (`in4in_gpu_slab_rs v0.8.6`):
//! **100%-Deterministic, Zero-Randomness, Zero-Hashing Multi-Level Iterative `DetLC` / `TurboDetLC`**
//! (4-Round Cole-Vishkin 6-Coloring Local-Minima Locally-Consistent Parsing, radius `L=1, R=5`).
//!
//! Mathematical & Algorithmic Properties (`54C` + `56C` Lean-Verified Multi-Level Grammar):
//! - `#![forbid(unsafe_code)]`, `0` external crate dependencies, `0` randomness, `0` modular hashing!
//! - Interning uses deterministic ordered `BTreeMap`s (zero hash collisions, zero PRNG seeds).
//! - Arbitrary-precision 1024-bit `FlatLen` lengths (exact up to `> 10^{308}`, effortlessly handling
//!   `FibWord(200)` = `42` decimal digits and even `FibWord(1000)` = `209` decimal digits!).
//! - **Exact Multi-Level Canonicality (`56C`)**: `flatten(u) == flatten(v) <==> u == v` in `O(1)` integer
//!   comparison across arbitrarily misaligned `CatTree`s, with `<= floor(log2 |s|) + 1` contraction levels!
//! - **Full Dynamic `O(log M)` Boundary-Reparse API**: `multi_det_lc_root_id`, `multi_det_lc_concat`,
//!   `multi_det_lc_split`, and `multi_det_lc_lcp`!
//! - **Exact `O(H)` Compressed `LCP`**: top-down canonical-ID skip resolves misaligned `CAT` ropes
//!   (such as Sturmian `FibWord(200)`: `lcp(F_200, F_198 · F_199) = |F_200| - 2`) in `~769` hops
//!   vs `326,177` hops for naive binary-search `JumpRope` (`> 400x` hop crush!).
//! - Also provides `detlc_lcp_bit_ropes` bridging `BitSlabStore` `CAT`/`LIT`/`ZEROS`/`REP`/`HeadBuf`/
//!   `TailBuf` bit-ropes directly into `TurboDetLC` for deterministic misaligned `CAT` bit-rope LCP!

use core::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::bigint::{add_mod_p1, mul_mod_p1, FlatLen, P1, SMALL_POW_B1, ZERO_H1};
use crate::bits::{BitKind, BitSlabStore, BIT_EMPTY, BIT_ONE, BIT_ZERO};
use crate::term::{TermArena, TermId, TermNode};

pub const DETLC_SYM_INF: u32 = u32::MAX;

// =============================================================================
// 1. Precomputed 100%-Deterministic 4-Round Cole-Vishkin 6-Coloring Tables
// =============================================================================

/// Cole-Vishkin 1-step deterministic color reduction for `u != v`.
#[inline(always)]
const fn cv_pair(u: u32, v: u32) -> u32 {
    let x = u ^ v;
    let p = x.trailing_zeros();
    (p << 1) | ((u >> p) & 1)
}

/// Round-2 lookup table: `u, v in 0..128` -> `c2 in 0..14`.
const CV128: [u8; 128 * 128] = {
    let mut tbl = [0u8; 128 * 128];
    let mut u = 0usize;
    while u < 128 {
        let mut v = 0usize;
        while v < 128 {
            if u != v {
                tbl[(u << 7) | v] = cv_pair(u as u32, v as u32) as u8;
            }
            v += 1;
        }
        u += 1;
    }
    tbl
};

/// Fused Round-3 + Round-4 lookup table: `(c2[i], c2[i+1], c2[i+2]) in (0..14)^3` -> `c4[i] in 0..6`.
const CV14_TRIPLE: [u8; 14 * 14 * 14] = {
    let mut tbl = [0u8; 14 * 14 * 14];
    let mut a = 0usize;
    while a < 14 {
        let mut b = 0usize;
        while b < 14 {
            if a != b {
                let c3a = cv_pair(a as u32, b as u32);
                let mut c = 0usize;
                while c < 14 {
                    if b != c {
                        let c3b = cv_pair(b as u32, c as u32);
                        if c3a != c3b {
                            tbl[(a * 14 + b) * 14 + c] = cv_pair(c3a, c3b) as u8;
                        }
                    }
                    c += 1;
                }
            }
            b += 1;
        }
        a += 1;
    }
    tbl
};

/// Compute 100%-deterministic local minima of 4-round Cole-Vishkin 6-coloring `c4 in 0..6`.
///
/// Locality Theorem (`54C`): for `1 <= i <= n - 6`, `lmin[i]` depends ONLY on `seq[i - 1 ..= i + 5]`
/// (`L = 1, R = 5`), and consecutive `true` entries have gap strictly in `[2, 10]`.
fn compute_c4_lmin(seq: &[u32]) -> Vec<bool> {
    let n = seq.len();
    if n <= 2 {
        return vec![false; n];
    }
    let nm1 = n - 1;
    let mut c1 = vec![0u8; n];
    for i in 0..nm1 {
        debug_assert_ne!(seq[i], seq[i + 1], "compute_c4_lmin requires RLE-normal adjacent != ");
        c1[i] = cv_pair(seq[i], seq[i + 1]) as u8;
    }
    c1[nm1] = if c1[nm1 - 1] == 0 { 1 } else { 0 };

    let mut c2 = vec![0u8; n];
    for i in 0..nm1 {
        c2[i] = CV128[((c1[i] as usize) << 7) | (c1[i + 1] as usize)];
    }
    c2[nm1] = if c2[nm1 - 1] == 0 { 1 } else { 0 };

    let nm2 = n - 2;
    let mut c4 = vec![0u8; n];
    for i in 0..nm2 {
        c4[i] = CV14_TRIPLE[(c2[i] as usize * 14 + c2[i + 1] as usize) * 14 + c2[i + 2] as usize];
    }
    let c3_last = cv_pair(c2[nm2] as u32, c2[nm1] as u32);
    let c3_end = if c3_last == 0 { 1 } else { 0 };
    c4[nm2] = cv_pair(c3_last, c3_end) as u8;
    c4[nm1] = if c4[nm2] == 0 { 1 } else { 0 };

    let mut lmin = vec![false; n];
    for i in 1..nm1 {
        let ci = c4[i];
        if ci < c4[i - 1] && ci < c4[i + 1] {
            lmin[i] = true;
        }
    }
    lmin
}

/// Deterministic local-minima block partition of `seq[start..end]` using read-only context.
fn partition_lmin_window(
    seq: &[u32],
    start: usize,
    end: usize,
    has_left_ctx: bool,
    has_right_ctx: bool,
) -> Vec<(usize, usize)> {
    let m = end - start;
    if m == 0 {
        return Vec::new();
    }
    if !has_left_ctx && !has_right_ctx && m <= 3 {
        return vec![(start, end)];
    }
    let lmin = compute_c4_lmin(seq);
    let mut cuts = Vec::with_capacity(m / 2 + 2);
    cuts.push(start);
    if end > start + 3 {
        for i in (start + 2)..(end - 1) {
            if lmin[i] {
                cuts.push(i);
            }
        }
    }
    cuts.push(end);
    // Sprint 56C Lean `localMinBlocks` theorem: handle the unique empty-cut length-12 mountain
    // so every block length satisfies `1 <= |blk| <= 11` and strict `<= floor(log2 |s|) + 1` levels!
    if !has_left_ctx && !has_right_ctx && cuts.len() == 2 && m == 12 {
        cuts.clear();
        cuts.push(start);
        cuts.push(start + 6);
        cuts.push(end);
    }
    let mut out = Vec::with_capacity(cuts.len() - 1);
    for k in 0..(cuts.len() - 1) {
        out.push((cuts[k], cuts[k + 1]));
    }
    out
}

// =============================================================================
// 1B. Sprint 56C `CatTree` & Exact Lean-Mirrored `ExactMultiLevelDetLC`
// =============================================================================

/// Arbitrarily nested run/concatenation tree (`56C` `CatTree`) for canonical root-ID tests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CatTree {
    Empty,
    Run { sym: u32, cnt: FlatLen },
    Cat(Box<CatTree>, Box<CatTree>),
}

impl CatTree {
    #[inline]
    pub fn run(sym: u32, cnt: FlatLen) -> Self {
        if cnt.is_zero() {
            Self::Empty
        } else {
            Self::Run { sym, cnt }
        }
    }

    #[inline]
    pub fn run_u64(sym: u32, cnt: u64) -> Self {
        if cnt == 0 {
            Self::Empty
        } else {
            Self::Run {
                sym,
                cnt: FlatLen::from_u64(cnt),
            }
        }
    }

    #[inline]
    pub fn cat(l: Self, r: Self) -> Self {
        match (&l, &r) {
            (Self::Empty, _) => r,
            (_, Self::Empty) => l,
            _ => Self::Cat(Box::new(l), Box::new(r)),
        }
    }

    /// Flatten small `CatTree` into an explicit symbol vector (iterative, stack-safe).
    pub fn flatten(&self) -> Vec<u32> {
        let mut out = Vec::new();
        let mut stk = vec![self];
        while let Some(node) = stk.pop() {
            match node {
                Self::Empty => {}
                Self::Run { sym, cnt } => {
                    let n = cnt.as_u64() as usize;
                    for _ in 0..n {
                        out.push(*sym);
                    }
                }
                Self::Cat(l, r) => {
                    stk.push(r);
                    stk.push(l);
                }
            }
        }
        out
    }

    /// Build a deterministically misaligned `CatTree` (`style`: `0`=left-skewed, `1`=right-skewed, `2`=balanced/random).
    pub fn build_misaligned(seq: &[u32], style: u8, rng_state: &mut u64) -> Self {
        let n = seq.len();
        if n == 0 {
            return Self::Empty;
        }
        if n == 1 {
            return Self::run_u64(seq[0], 1);
        }
        let next_u64 = |st: &mut u64| -> u64 {
            *st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *st
        };
        if seq.iter().all(|&x| x == seq[0]) && (next_u64(rng_state) & 1) == 0 {
            return Self::run_u64(seq[0], n as u64);
        }
        let mid = match style {
            0 => {
                let k = (next_u64(rng_state) % (5.min(n - 1) as u64) + 1) as usize;
                n.saturating_sub(k).max(1)
            }
            1 => (next_u64(rng_state) % (5.min(n - 1) as u64) + 1) as usize,
            _ => (next_u64(rng_state) % ((n - 1) as u64) + 1) as usize,
        };
        let l = Self::build_misaligned(&seq[..mid], style, rng_state);
        let r = Self::build_misaligned(&seq[mid..], style, rng_state);
        Self::cat(l, r)
    }
}

/// Summary returned by `ExactMultiLevelDetLC::multi_parse` (direct mirror of Lean `multiDetLC`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiDetLcParse {
    pub root_key: Option<(u32, u32)>,
    pub levels: u32,
    pub min_blk_len: usize,
    pub max_blk_len: usize,
}

/// Exact mirror of Sprint 56C Lean's `multiDetLC`:
/// iterates `rleCondense -> cv6Color -> localMinBlocks` to a single canonical root ID `(root_id, levels)`
/// with ZERO randomness, ZERO hashing, strict `2 * |next| <= |cur|` halving, and `levels <= floor(log2 |s|) + 1`.
pub struct ExactMultiLevelDetLC {
    run_intern: BTreeMap<(u32, usize), u32>,
    blk_intern: BTreeMap<Vec<u32>, u32>,
    next_run_id: u32,
    next_blk_id: u32,
}

impl Default for ExactMultiLevelDetLC {
    fn default() -> Self {
        Self::new()
    }
}

impl ExactMultiLevelDetLC {
    pub fn new() -> Self {
        Self {
            run_intern: BTreeMap::new(),
            blk_intern: BTreeMap::new(),
            next_run_id: 0,
            next_blk_id: 0,
        }
    }

    fn encode_run(&mut self, sym: u32, cnt: usize) -> u32 {
        let key = (sym, cnt);
        if let Some(&id) = self.run_intern.get(&key) {
            return id;
        }
        let id = 2 * self.next_run_id;
        self.next_run_id += 1;
        self.run_intern.insert(key, id);
        id
    }

    fn encode_blk(&mut self, blk: Vec<u32>) -> u32 {
        if let Some(&id) = self.blk_intern.get(&blk) {
            return id;
        }
        let id = 2 * self.next_blk_id + 1;
        self.next_blk_id += 1;
        self.blk_intern.insert(blk, id);
        id
    }

    fn rle_ids(&mut self, seq: &[u32]) -> Vec<u32> {
        let mut out = Vec::new();
        let mut i = 0usize;
        let n = seq.len();
        while i < n {
            let s = seq[i];
            let mut j = i + 1;
            while j < n && seq[j] == s {
                j += 1;
            }
            out.push(self.encode_run(s, j - i));
            i = j;
        }
        out
    }

    pub fn step_once(&mut self, seq: &[u32]) -> (Vec<u32>, Vec<usize>) {
        let rle = self.rle_ids(seq);
        if rle.len() < 2 {
            let bl = if rle.is_empty() { Vec::new() } else { vec![1] };
            return (rle, bl);
        }
        let blocks = partition_lmin_window(&rle, 0, rle.len(), false, false);
        let mut nxt = Vec::with_capacity(blocks.len());
        let mut blens = Vec::with_capacity(blocks.len());
        for (s, e) in blocks {
            blens.push(e - s);
            nxt.push(self.encode_blk(rle[s..e].to_vec()));
        }
        (nxt, blens)
    }

    pub fn multi_parse(&mut self, seq: &[u32]) -> MultiDetLcParse {
        if seq.is_empty() {
            return MultiDetLcParse {
                root_key: None,
                levels: 0,
                min_blk_len: 0,
                max_blk_len: 0,
            };
        }
        let mut cur = seq.to_vec();
        let mut levels = 0u32;
        let mut min_bl = usize::MAX;
        let mut max_bl = 0usize;
        while cur.len() > 1 {
            let cur_len = cur.len();
            let (nxt, blens) = self.step_once(&cur);
            debug_assert!(
                2 * nxt.len() <= cur_len,
                "56C halving invariant violated: {} vs {}",
                nxt.len(),
                cur_len
            );
            for bl in blens {
                if bl < min_bl {
                    min_bl = bl;
                }
                if bl > max_bl {
                    max_bl = bl;
                }
            }
            cur = nxt;
            levels += 1;
        }
        if min_bl == usize::MAX {
            min_bl = 0;
        }
        MultiDetLcParse {
            root_key: Some((cur[0], levels)),
            levels,
            min_blk_len: min_bl,
            max_blk_len: max_bl,
        }
    }
}

// =============================================================================
// 2. `TurboDetLC`: Zero-Randomness, Zero-Hash Locally-Consistent Signature Tree
// =============================================================================

pub(crate) const DETLC_KIND_SYM: u8 = 0;
pub(crate) const DETLC_KIND_RUN: u8 = 1;
pub(crate) const DETLC_KIND_BLK: u8 = 2;

const KEEP_BLK_L: usize = 6;
const KEEP_BLK_R: usize = 3;
const CTX_L: usize = 2;
const CTX_R: usize = 6;

/// 100%-Deterministic Locally-Consistent Canonical Signature Tree (`L = 1, R = 5`).
///
/// - ZERO randomness, ZERO modular hashing (`BTreeMap` exact collision-free interning).
/// - Exact Canonicality: `flatten(u) == flatten(v) <==> u == v` (`O(1)` integer equality!).
/// - Exact `lcp_with_hops(u, v)` in `O(H)` hops (`H <= 2 * floor(log2(R)) + 1`).
pub const DETLC_OWNER_NONE: u8 = 0;
pub const DETLC_OWNER_LOHREY: u8 = 1;
pub const DETLC_OWNER_BIT: u8 = 2;

pub struct TurboDetLC {
    level: Vec<i32>,
    kind: Vec<u8>,       // 0=SYM, 1=RUN, 2=BLK
    a: Vec<u32>,         // SYM: sym; RUN: child node id; BLK: 0
    b: Vec<FlatLen>,     // SYM: 1;   RUN: repeat count;  BLK: 0
    ch: Vec<Vec<u32>>,   // BLK: children node ids
    length: Vec<FlatLen>,
    first_sym: Vec<u32>,
    first_cnt: Vec<FlatLen>,
    last_sym: Vec<u32>,
    last_cnt: Vec<FlatLen>,
    owner_mask: Vec<u8>,
    active_owner: u8,
    cross_dedup_hits: u64,
    bitwidth_overflows: u64,

    intern_sym: BTreeMap<u32, u32>,
    intern_run: BTreeMap<(i32, u32, FlatLen), u32>,
    intern_blk: BTreeMap<(i32, Vec<u32>), u32>,
    concat_memo: BTreeMap<(u32, u32), u32>,
    dag_size_memo: BTreeMap<u32, usize>,
    max_level: i32,
    max_level_f2: i32,
    max_level_bit: i32,
    max_store_loglen: u32,
    max_store_loglen_f2: u32,
    max_store_loglen_bit: u32,
    intern_calls: u64,
    intern_calls_f2: u64,
    intern_calls_bit: u64,
    rb_ram_ops_f2: u64,
    rb_ram_ops_bit: u64,
    ops: u64,
    ops_f2: u64,
    ops_bit: u64,
    /// `v0.9.1` (`66C`): `false` (default) uses zero-allocation top-down `det_lc_lcp_top_down`
    /// (`0` store mutations, `O(H · cvRounds B)`); `true` selects `65C` `lcp_binsearch` for exact H2H!
    use_binsearch_lcp: bool,
    lcp_calls: u64,
    lcp_work_total: u64,
    lcp_alloc_nodes_total: u64,
    lcp_max_steps: u64,
}

impl Default for TurboDetLC {
    fn default() -> Self {
        Self::new()
    }
}

impl TurboDetLC {
    pub fn new() -> Self {
        let mut dag_size_memo = BTreeMap::new();
        dag_size_memo.insert(0, 0);
        Self {
            level: vec![-1],
            kind: vec![DETLC_KIND_SYM],
            a: vec![0],
            b: vec![FlatLen::ZERO],
            ch: vec![Vec::new()],
            length: vec![FlatLen::ZERO],
            first_sym: vec![DETLC_SYM_INF],
            first_cnt: vec![FlatLen::ZERO],
            last_sym: vec![DETLC_SYM_INF],
            last_cnt: vec![FlatLen::ZERO],
            owner_mask: vec![DETLC_OWNER_NONE],
            active_owner: DETLC_OWNER_NONE,
            cross_dedup_hits: 0,
            bitwidth_overflows: 0,
            intern_sym: BTreeMap::new(),
            intern_run: BTreeMap::new(),
            intern_blk: BTreeMap::new(),
            concat_memo: BTreeMap::new(),
            dag_size_memo,
            max_level: 0,
            max_level_f2: 0,
            max_level_bit: 0,
            max_store_loglen: 1,
            max_store_loglen_f2: 1,
            max_store_loglen_bit: 1,
            intern_calls: 0,
            intern_calls_f2: 0,
            intern_calls_bit: 0,
            rb_ram_ops_f2: 0,
            rb_ram_ops_bit: 0,
            ops: 0,
            ops_f2: 0,
            ops_bit: 0,
            use_binsearch_lcp: false,
            lcp_calls: 0,
            lcp_work_total: 0,
            lcp_alloc_nodes_total: 0,
            lcp_max_steps: 0,
        }
    }

    /// Construct a `TurboDetLC` store with explicit `66C` top-down (`false`) vs `65C` binsearch (`true`) LCP mode.
    pub fn new_with_lcp_mode(use_binsearch_lcp: bool) -> Self {
        let mut s = Self::new();
        s.use_binsearch_lcp = use_binsearch_lcp;
        s
    }

    #[inline(always)]
    pub fn set_use_binsearch_lcp(&mut self, use_binsearch_lcp: bool) {
        self.use_binsearch_lcp = use_binsearch_lcp;
    }

    #[inline(always)]
    pub fn use_binsearch_lcp(&self) -> bool {
        self.use_binsearch_lcp
    }

    #[inline(always)]
    pub fn lcp_calls(&self) -> u64 {
        self.lcp_calls
    }

    #[inline(always)]
    pub fn lcp_work_total(&self) -> u64 {
        self.lcp_work_total
    }

    #[inline(always)]
    pub fn lcp_alloc_nodes_total(&self) -> u64 {
        self.lcp_alloc_nodes_total
    }

    #[inline(always)]
    pub fn lcp_max_steps(&self) -> u64 {
        self.lcp_max_steps
    }

    /// `64C` `HeightTrackedRBDetLCStore` balanced-BST interning RAM & height accounting:
    /// charges `2 * floor(log2(|store| + 1)) + 2` per deterministic `BTreeMap` interning call!
    #[inline(always)]
    fn charge_intern(&mut self, lvl: i32, ln: FlatLen) {
        self.intern_calls += 1;
        let st_sz = self.kind.len() as u64;
        let rb_cost = 2 * cv_nat_log2(st_sz + 1) + 2;
        let ll = if ln.is_zero() { 1 } else { ln.bit_len() };
        if ll > self.max_store_loglen {
            self.max_store_loglen = ll;
        }
        if self.active_owner == DETLC_OWNER_LOHREY {
            self.intern_calls_f2 += 1;
            self.rb_ram_ops_f2 += rb_cost;
            if lvl > self.max_level_f2 {
                self.max_level_f2 = lvl;
            }
            if ll > self.max_store_loglen_f2 {
                self.max_store_loglen_f2 = ll;
            }
        } else {
            self.intern_calls_bit += 1;
            self.rb_ram_ops_bit += rb_cost;
            if lvl > self.max_level_bit {
                self.max_level_bit = lvl;
            }
            if ll > self.max_store_loglen_bit {
                self.max_store_loglen_bit = ll;
            }
        }
    }

    #[inline(always)]
    fn add_ops(&mut self, n: u64) {
        self.ops += n;
        if self.active_owner == DETLC_OWNER_LOHREY {
            self.ops_f2 += n;
        } else {
            self.ops_bit += n;
        }
    }

    #[inline(always)]
    pub fn set_active_owner(&mut self, owner: u8) -> u8 {
        let prev = self.active_owner;
        self.active_owner = owner;
        prev
    }

    #[inline(always)]
    pub fn active_owner(&self) -> u8 {
        self.active_owner
    }

    #[inline(always)]
    fn touch_owner(&mut self, nid: u32) {
        let ao = self.active_owner;
        if ao != DETLC_OWNER_NONE {
            let old = self.owner_mask[nid as usize];
            if (old & ao) == 0 {
                self.owner_mask[nid as usize] = old | ao;
                if old != DETLC_OWNER_NONE {
                    self.cross_dedup_hits += 1;
                }
            }
        }
    }

    #[inline(always)]
    pub fn non_empty_nodes(&self) -> usize {
        self.kind.len().saturating_sub(1)
    }

    pub fn shared_both_nodes(&self) -> usize {
        let both = DETLC_OWNER_LOHREY | DETLC_OWNER_BIT;
        self.owner_mask
            .iter()
            .skip(1)
            .filter(|&&m| m == both)
            .count()
    }

    pub fn lohrey_only_nodes(&self) -> usize {
        self.owner_mask
            .iter()
            .skip(1)
            .filter(|&&m| m == DETLC_OWNER_LOHREY)
            .count()
    }

    pub fn bit_only_nodes(&self) -> usize {
        self.owner_mask
            .iter()
            .skip(1)
            .filter(|&&m| m == DETLC_OWNER_BIT)
            .count()
    }

    #[inline(always)]
    pub fn cross_dedup_hits(&self) -> u64 {
        self.cross_dedup_hits
    }

    #[inline(always)]
    pub fn bitwidth_overflows(&self) -> u64 {
        self.bitwidth_overflows
    }

    #[inline(always)]
    pub fn total_ops(&self) -> u64 {
        self.ops
    }

    #[inline(always)]
    pub fn ops_f2(&self) -> u64 {
        self.ops_f2
    }

    #[inline(always)]
    pub fn ops_bit(&self) -> u64 {
        self.ops_bit
    }

    #[inline(always)]
    pub fn intern_calls(&self) -> u64 {
        self.intern_calls
    }

    #[inline(always)]
    pub fn intern_calls_f2(&self) -> u64 {
        self.intern_calls_f2
    }

    #[inline(always)]
    pub fn intern_calls_bit(&self) -> u64 {
        self.intern_calls_bit
    }

    #[inline(always)]
    pub fn rb_ram_ops_f2(&self) -> u64 {
        self.rb_ram_ops_f2
    }

    #[inline(always)]
    pub fn rb_ram_ops_bit(&self) -> u64 {
        self.rb_ram_ops_bit
    }

    #[inline(always)]
    pub fn max_level_f2(&self) -> i32 {
        self.max_level_f2
    }

    #[inline(always)]
    pub fn max_level_bit(&self) -> i32 {
        self.max_level_bit
    }

    #[inline(always)]
    pub fn max_store_loglen(&self) -> u32 {
        self.max_store_loglen
    }

    #[inline(always)]
    pub fn max_store_loglen_f2(&self) -> u32 {
        self.max_store_loglen_f2
    }

    #[inline(always)]
    pub fn max_store_loglen_bit(&self) -> u32 {
        self.max_store_loglen_bit
    }

    #[inline(always)]
    pub fn log2_store(&self) -> u64 {
        cv_nat_log2(self.non_empty_nodes() as u64 + 1).max(1)
    }

    #[inline(always)]
    pub fn reset_ops(&mut self) {
        self.ops = 0;
        self.ops_f2 = 0;
        self.ops_bit = 0;
    }

    #[inline(always)]
    pub fn node_count(&self) -> usize {
        self.kind.len()
    }

    #[inline(always)]
    pub fn max_level(&self) -> i32 {
        self.max_level
    }

    #[inline(always)]
    pub fn level(&self, u: u32) -> i32 {
        self.level[u as usize]
    }

    /// Number of multi-level `DetLC` contraction rounds for node `u` (`<= floor(log2 |s|) + 1`).
    /// Each contraction round (`rleCondense -> cv6Color -> localMinBlocks`) corresponds to 2 tree
    /// levels (`RUN` at `2k-1`, `BLK` at `2k`), so `block_levels(u) = (level(u) + 1) / 2` for `u > 0`.
    #[inline(always)]
    pub fn block_levels(&self, u: u32) -> u32 {
        if u == 0 {
            0
        } else {
            let lv = self.level[u as usize].max(0) as u32;
            (lv + 1) / 2
        }
    }

    #[inline(always)]
    pub fn length(&self, u: u32) -> FlatLen {
        self.length[u as usize]
    }

    #[inline(always)]
    pub fn first_sym(&self, u: u32) -> u32 {
        self.first_sym[u as usize]
    }

    #[inline(always)]
    pub fn first_cnt(&self, u: u32) -> FlatLen {
        self.first_cnt[u as usize]
    }

    #[inline(always)]
    pub fn last_sym(&self, u: u32) -> u32 {
        self.last_sym[u as usize]
    }

    #[inline(always)]
    pub fn last_cnt(&self, u: u32) -> FlatLen {
        self.last_cnt[u as usize]
    }

    #[inline(always)]
    pub(crate) fn node_kind(&self, u: u32) -> u8 {
        self.kind[u as usize]
    }

    #[inline(always)]
    pub(crate) fn node_a(&self, u: u32) -> u32 {
        self.a[u as usize]
    }

    #[inline(always)]
    pub(crate) fn node_b(&self, u: u32) -> FlatLen {
        self.b[u as usize]
    }

    #[inline(always)]
    pub(crate) fn node_children(&self, u: u32) -> &[u32] {
        &self.ch[u as usize]
    }

    /// Exact `O(height)` zero-allocation descent to leftmost level-1 run (60C Lean `leftmostLvl1` mirror).
    pub fn leftmost_lvl1(&self, u: u32) -> Option<(u32, FlatLen)> {
        if u == 0 {
            return None;
        }
        let mut cur = u;
        while self.level[cur as usize] > 1 {
            let ci = cur as usize;
            if self.kind[ci] == DETLC_KIND_RUN {
                cur = self.a[ci];
            } else {
                cur = self.ch[ci][0];
            }
        }
        let ci = cur as usize;
        debug_assert!(self.level[ci] == 1 && self.kind[ci] == DETLC_KIND_RUN);
        let sym_node = self.a[ci] as usize;
        Some((self.a[sym_node], self.b[ci]))
    }

    /// Exact `O(height)` zero-allocation descent to rightmost level-1 run (60C Lean `rightmostLvl1` mirror).
    pub fn rightmost_lvl1(&self, u: u32) -> Option<(u32, FlatLen)> {
        if u == 0 {
            return None;
        }
        let mut cur = u;
        while self.level[cur as usize] > 1 {
            let ci = cur as usize;
            if self.kind[ci] == DETLC_KIND_RUN {
                cur = self.a[ci];
            } else {
                cur = *self.ch[ci].last().unwrap();
            }
        }
        let ci = cur as usize;
        debug_assert!(self.level[ci] == 1 && self.kind[ci] == DETLC_KIND_RUN);
        let sym_node = self.a[ci] as usize;
        Some((self.a[sym_node], self.b[ci]))
    }

    /// Exact count of distinct reachable `DetLC` DAG nodes in subgraph rooted at `u` (`dag_size(0) == 0`).
    pub fn dag_size(&mut self, u: u32) -> usize {
        if let Some(&hit) = self.dag_size_memo.get(&u) {
            return hit;
        }
        let mut seen: BTreeSet<u32> = BTreeSet::new();
        seen.insert(u);
        let mut stk: Vec<u32> = vec![u];
        while let Some(cur) = stk.pop() {
            let ci = cur as usize;
            match self.kind[ci] {
                DETLC_KIND_RUN => {
                    let c = self.a[ci];
                    if seen.insert(c) {
                        stk.push(c);
                    }
                }
                DETLC_KIND_BLK => {
                    for &c in &self.ch[ci] {
                        if seen.insert(c) {
                            stk.push(c);
                        }
                    }
                }
                _ => {}
            }
        }
        let sz = seen.len();
        self.dag_size_memo.insert(u, sz);
        sz
    }

    #[inline(always)]
    pub fn is_canonical_bit_rope(&self, u: u32) -> bool {
        u == 0 || self.last_sym[u as usize] == 0
    }

    #[inline(always)]
    pub fn is_all_ones(&self, u: u32) -> bool {
        u == 0 || (self.first_sym[u as usize] == 1 && self.first_cnt[u as usize] == self.length[u as usize])
    }

    #[inline(always)]
    pub fn is_all_zeros(&self, u: u32) -> bool {
        u == 0 || (self.first_sym[u as usize] == 0 && self.first_cnt[u as usize] == self.length[u as usize])
    }

    /// Exact `u^n` via `O(1)` `mk_run` (if uniform) or `O(log n)` `DetLC` binary squaring!
    pub fn repeat_rope_u64(&mut self, u: u32, n: u64) -> u32 {
        if n == 0 || u == 0 {
            return 0;
        }
        let ui = u as usize;
        if self.first_cnt[ui] == self.length[ui] {
            let cnt = self.length[ui].mul_ref(&FlatLen::from_u64(n));
            return self.mk_run(self.first_sym[ui], cnt);
        }
        let mut acc = 0u32;
        let mut base = u;
        let mut k = n;
        while k > 0 {
            if (k & 1) != 0 {
                acc = self.concat(acc, base);
            }
            k >>= 1;
            if k > 0 {
                base = self.concat(base, base);
            }
        }
        acc
    }

    /// Verify zero cross-subsystem leak on `DetLCF2Rope`: alphabet `⊆ {0, 1, 2, 3}` and freely reduced!
    pub fn check_f2_rope_clean(&self, r: DetLCF2Rope) -> bool {
        if (r.fwd == 0) != (r.rev_inv == 0) {
            return false;
        }
        if r.fwd == 0 {
            return true;
        }
        let fi = r.fwd as usize;
        if self.first_sym[fi] >= 4 || self.last_sym[fi] >= 4 {
            return false;
        }
        if self.length[fi] <= FlatLen::from_u64(256) {
            let seq = self.to_vec(r.fwd);
            for (idx, &x) in seq.iter().enumerate() {
                if x >= 4 {
                    return false;
                }
                if idx > 0 && seq[idx - 1] == (x ^ 1) {
                    return false;
                }
            }
        }
        true
    }

    /// Drop maximal trailing run of `1`s (`0.111... = 1`), preserving canonical bit-rope invariant!
    pub fn strip_trailing_ones(&mut self, u: u32) -> u32 {
        if u == 0 || self.last_sym[u as usize] == 0 {
            return u;
        }
        let ln = self.length[u as usize];
        let lc = self.last_cnt[u as usize];
        if lc >= ln {
            return 0;
        }
        self.prefix(u, ln.sub_ref(&lc))
    }

    /// Check if trailing-1-padded bitstring `u` starts with `pref`; return remaining canonical tail or `None`.
    pub fn strip_prefix_padded(&mut self, u: u32, pref: u32) -> Option<u32> {
        if pref == 0 {
            return Some(u);
        }
        if u == 0 {
            return if self.is_all_ones(pref) { Some(0) } else { None };
        }
        if self.first_sym[u as usize] != self.first_sym[pref as usize] {
            return None;
        }
        let (lcp, _) = self.lcp_with_hops(u, pref);
        let lp = self.length[pref as usize];
        if lcp == lp {
            return Some(self.suffix(u, lp));
        }
        let lu = self.length[u as usize];
        if lcp == lu {
            let rem = self.suffix(pref, lu);
            return if self.is_all_ones(rem) { Some(0) } else { None };
        }
        None
    }

    fn mk_sym(&mut self, sym: u32) -> u32 {
        self.add_ops(1);
        if let Some(&nid) = self.intern_sym.get(&sym) {
            self.touch_owner(nid);
            self.charge_intern(0, FlatLen::ONE);
            return nid;
        }
        let nid = self.kind.len() as u32;
        self.level.push(0);
        self.kind.push(DETLC_KIND_SYM);
        self.a.push(sym);
        self.b.push(FlatLen::ONE);
        self.ch.push(Vec::new());
        self.length.push(FlatLen::ONE);
        self.first_sym.push(sym);
        self.first_cnt.push(FlatLen::ONE);
        self.last_sym.push(sym);
        self.last_cnt.push(FlatLen::ONE);
        self.owner_mask.push(self.active_owner);
        self.intern_sym.insert(sym, nid);
        self.charge_intern(0, FlatLen::ONE);
        nid
    }

    fn mk_run_lvl(&mut self, lvl: i32, child: u32, cnt: FlatLen) -> u32 {
        debug_assert!(!cnt.is_zero());
        self.add_ops(1);
        let key = (lvl, child, cnt);
        if let Some(&nid) = self.intern_run.get(&key) {
            self.touch_owner(nid);
            let ln = self.length[nid as usize];
            self.charge_intern(lvl, ln);
            return nid;
        }
        let nid = self.kind.len() as u32;
        let clen = self.length[child as usize];
        let ln = clen.mul_ref(&cnt);
        let fs = self.first_sym[child as usize];
        let fc = if self.first_cnt[child as usize] == clen {
            ln
        } else {
            self.first_cnt[child as usize]
        };
        let ls = self.last_sym[child as usize];
        let lc = if self.last_cnt[child as usize] == clen {
            ln
        } else {
            self.last_cnt[child as usize]
        };
        self.level.push(lvl);
        self.kind.push(DETLC_KIND_RUN);
        self.a.push(child);
        self.b.push(cnt);
        self.ch.push(Vec::new());
        self.length.push(ln);
        self.first_sym.push(fs);
        self.first_cnt.push(fc);
        self.last_sym.push(ls);
        self.last_cnt.push(lc);
        self.owner_mask.push(self.active_owner);
        self.intern_run.insert(key, nid);
        if lvl > self.max_level {
            self.max_level = lvl;
        }
        self.charge_intern(lvl, ln);
        nid
    }

    fn mk_blk_lvl(&mut self, lvl: i32, children: Vec<u32>) -> u32 {
        debug_assert!(!children.is_empty());
        self.add_ops(1);
        let key = (lvl, children);
        if let Some(&nid) = self.intern_blk.get(&key) {
            self.touch_owner(nid);
            let ln = self.length[nid as usize];
            self.charge_intern(lvl, ln);
            return nid;
        }
        let nid = self.kind.len() as u32;
        let ch_ref = &key.1;
        let mut ln = FlatLen::ZERO;
        for &c in ch_ref {
            ln = ln.add_ref(&self.length[c as usize]);
        }
        let c0 = ch_ref[0] as usize;
        let fs = self.first_sym[c0];
        let mut fc = self.first_cnt[c0];
        if fc == self.length[c0] {
            for &c in &ch_ref[1..] {
                let ci = c as usize;
                if self.first_sym[ci] == fs {
                    fc = fc.add_ref(&self.first_cnt[ci]);
                    if self.first_cnt[ci] < self.length[ci] {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        let clast = *ch_ref.last().unwrap() as usize;
        let ls = self.last_sym[clast];
        let mut lc = self.last_cnt[clast];
        if lc == self.length[clast] {
            for &c in ch_ref[..ch_ref.len() - 1].iter().rev() {
                let ci = c as usize;
                if self.last_sym[ci] == ls {
                    lc = lc.add_ref(&self.last_cnt[ci]);
                    if self.last_cnt[ci] < self.length[ci] {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.level.push(lvl);
        self.kind.push(DETLC_KIND_BLK);
        self.a.push(0);
        self.b.push(FlatLen::ZERO);
        self.ch.push(key.1.clone());
        self.length.push(ln);
        self.first_sym.push(fs);
        self.first_cnt.push(fc);
        self.last_sym.push(ls);
        self.last_cnt.push(lc);
        self.owner_mask.push(self.active_owner);
        self.intern_blk.insert(key, nid);
        if lvl > self.max_level {
            self.max_level = lvl;
        }
        self.charge_intern(lvl, ln);
        nid
    }

    pub fn mk_run(&mut self, sym: u32, cnt: FlatLen) -> u32 {
        if cnt.is_zero() {
            return 0;
        }
        let s = self.mk_sym(sym);
        self.mk_run_lvl(1, s, cnt)
    }

    pub fn mk_run_u64(&mut self, sym: u32, cnt: u64) -> u32 {
        if cnt == 0 {
            return 0;
        }
        self.mk_run(sym, FlatLen::from_u64(cnt))
    }

    /// Build the unique canonical `TurboDetLC` root directly from a flat symbol slice.
    pub fn from_seq_scratch(&mut self, seq: &[u32]) -> u32 {
        if seq.is_empty() {
            return 0;
        }
        let mut cur: Vec<u32> = Vec::new();
        let mut i = 0usize;
        let n = seq.len();
        while i < n {
            let s = seq[i];
            let mut j = i + 1;
            while j < n && seq[j] == s {
                j += 1;
            }
            let sym_id = self.mk_sym(s);
            let run_id = self.mk_run_lvl(1, sym_id, FlatLen::from_u64((j - i) as u64));
            cur.push(run_id);
            i = j;
        }
        let mut lvl = 1i32;
        while cur.len() > 1 {
            lvl += 1;
            let blocks = partition_lmin_window(&cur, 0, cur.len(), false, false);
            let mut nxt_blk: Vec<u32> = Vec::with_capacity(blocks.len());
            for (s, e) in blocks {
                nxt_blk.push(self.mk_blk_lvl(lvl, cur[s..e].to_vec()));
            }
            if nxt_blk.len() == 1 {
                return nxt_blk[0];
            }
            lvl += 1;
            let mut nxt_run: Vec<u32> = Vec::new();
            let mut k = 0usize;
            let m = nxt_blk.len();
            while k < m {
                let x = nxt_blk[k];
                let mut j = k + 1;
                while j < m && nxt_blk[j] == x {
                    j += 1;
                }
                nxt_run.push(self.mk_run_lvl(lvl, x, FlatLen::from_u64((j - k) as u64)));
                k = j;
            }
            cur = nxt_run;
        }
        cur[0]
    }

    fn get_rightmost_at_lvl(
        &self,
        nodes_by_lvl: &[Vec<u32>],
        top_lvl: usize,
        lvl: usize,
        need: usize,
    ) -> Vec<u32> {
        let mut out_rev = Vec::with_capacity(need);
        let mut stk: Vec<u32> = Vec::new();
        for lv in (lvl..=top_lvl).rev() {
            if !nodes_by_lvl[lv].is_empty() {
                stk.extend_from_slice(&nodes_by_lvl[lv]);
            }
        }
        while let Some(u) = stk.pop() {
            if out_rev.len() >= need {
                break;
            }
            let ui = u as usize;
            let lu = self.level[ui] as usize;
            if lu == lvl {
                out_rev.push(u);
            } else if self.kind[ui] == DETLC_KIND_RUN {
                let c = self.a[ui];
                let cnt = self.b[ui];
                let rem = need - out_rev.len();
                let k = cnt.saturating_u64().min(rem as u64) as usize;
                for _ in 0..k {
                    stk.push(c);
                }
            } else {
                stk.extend_from_slice(&self.ch[ui]);
            }
        }
        out_rev.reverse();
        out_rev
    }

    fn get_leftmost_rev_at_lvl(
        &self,
        nodes_by_lvl: &[Vec<u32>],
        top_lvl: usize,
        lvl: usize,
        need: usize,
    ) -> Vec<u32> {
        let mut out = Vec::with_capacity(need);
        let mut stk: Vec<u32> = Vec::new();
        for lv in (lvl..=top_lvl).rev() {
            if !nodes_by_lvl[lv].is_empty() {
                stk.extend_from_slice(&nodes_by_lvl[lv]);
            }
        }
        while let Some(u) = stk.pop() {
            if out.len() >= need {
                break;
            }
            let ui = u as usize;
            let lu = self.level[ui] as usize;
            if lu == lvl {
                out.push(u);
            } else if self.kind[ui] == DETLC_KIND_RUN {
                let c = self.a[ui];
                let cnt = self.b[ui];
                let rem = need - out.len();
                let k = cnt.saturating_u64().min(rem as u64) as usize;
                for _ in 0..k {
                    stk.push(c);
                }
            } else {
                for &c in self.ch[ui].iter().rev() {
                    stk.push(c);
                }
            }
        }
        out
    }

    fn pop_right_at_lvl(
        &mut self,
        nodes_by_lvl: &mut [Vec<u32>],
        top_lvl: usize,
        lvl: usize,
        count: usize,
    ) -> Vec<u32> {
        let mut popped_rev = Vec::with_capacity(count);
        for _ in 0..count {
            let mut found = false;
            for start_lv in lvl..=top_lvl {
                if let Some(mut u) = nodes_by_lvl[start_lv].pop() {
                    let mut lv = start_lv;
                    while lv > lvl {
                        let ui = u as usize;
                        if self.kind[ui] == DETLC_KIND_RUN {
                            let c = self.a[ui];
                            let cnt = self.b[ui];
                            if cnt > FlatLen::ONE {
                                let rem_run = self.mk_run_lvl(lv as i32, c, cnt.sub_ref(&FlatLen::ONE));
                                nodes_by_lvl[lv].push(rem_run);
                            }
                            u = c;
                            lv -= 1;
                        } else {
                            let ch_len = self.ch[ui].len();
                            if ch_len > 1 {
                                nodes_by_lvl[lv - 1].extend_from_slice(&self.ch[ui][..ch_len - 1]);
                            }
                            u = self.ch[ui][ch_len - 1];
                            lv -= 1;
                        }
                    }
                    popped_rev.push(u);
                    found = true;
                    break;
                }
            }
            if !found {
                break;
            }
        }
        popped_rev.reverse();
        popped_rev
    }

    fn pop_left_at_lvl(
        &mut self,
        nodes_by_lvl: &mut [Vec<u32>],
        top_lvl: usize,
        lvl: usize,
        count: usize,
    ) -> Vec<u32> {
        let mut popped = Vec::with_capacity(count);
        for _ in 0..count {
            let mut found = false;
            for start_lv in lvl..=top_lvl {
                if let Some(mut u) = nodes_by_lvl[start_lv].pop() {
                    let mut lv = start_lv;
                    while lv > lvl {
                        let ui = u as usize;
                        if self.kind[ui] == DETLC_KIND_RUN {
                            let c = self.a[ui];
                            let cnt = self.b[ui];
                            if cnt > FlatLen::ONE {
                                let rem_run = self.mk_run_lvl(lv as i32, c, cnt.sub_ref(&FlatLen::ONE));
                                nodes_by_lvl[lv].push(rem_run);
                            }
                            u = c;
                            lv -= 1;
                        } else {
                            let ch_len = self.ch[ui].len();
                            if ch_len > 1 {
                                for &c in self.ch[ui][1..].iter().rev() {
                                    nodes_by_lvl[lv - 1].push(c);
                                }
                            }
                            u = self.ch[ui][0];
                            lv -= 1;
                        }
                    }
                    popped.push(u);
                    found = true;
                    break;
                }
            }
            if !found {
                break;
            }
        }
        popped
    }

    /// Core `O(log M)` bottom-up locally-consistent boundary-reparse engine shared by `concat` & `split`.
    ///
    /// - `l_by[lv]` holds left-to-right nodes at level `lv` (rightmost on top of Vec).
    /// - `r_by[lv]` holds right-to-left nodes at level `lv` (leftmost on top of Vec).
    /// Returns the unique canonical `TurboDetLC` root ID of `flatten(l_by) ++ flatten(r_by)`.
    fn assemble_canonical_forest(
        &mut self,
        mut l_by: Vec<Vec<u32>>,
        mut r_by: Vec<Vec<u32>>,
        mut cur_top: usize,
    ) -> u32 {
        let mut lvl = 1usize;
        let mut mid: Vec<u32> = Vec::new();

        loop {
            if lvl + 2 >= l_by.len() {
                for _ in 0..4 {
                    l_by.push(Vec::new());
                    r_by.push(Vec::new());
                }
            }
            if (lvl & 1) == 1 {
                let l1 = self.pop_right_at_lvl(&mut l_by, cur_top, lvl, 1);
                let r1 = self.pop_left_at_lvl(&mut r_by, cur_top, lvl, 1);
                let mut merged: Vec<u32> = Vec::with_capacity(l1.len() + mid.len() + r1.len());
                for x in l1.into_iter().chain(mid.into_iter()).chain(r1.into_iter()) {
                    let cx = self.a[x as usize];
                    let cntx = self.b[x as usize];
                    if let Some(&last) = merged.last() {
                        if self.a[last as usize] == cx {
                            let new_cnt = self.b[last as usize].add_ref(&cntx);
                            let nr = self.mk_run_lvl(lvl as i32, cx, new_cnt);
                            *merged.last_mut().unwrap() = nr;
                            continue;
                        }
                    }
                    merged.push(x);
                }
                let has_l = (lvl..=cur_top).any(|k| !l_by[k].is_empty());
                let has_r = (lvl..=cur_top).any(|k| !r_by[k].is_empty());
                if !has_l && !has_r && merged.len() <= 1 {
                    return merged.first().copied().unwrap_or(0);
                }

                let l_lvl = core::mem::take(&mut l_by[lvl]);
                let mut r_lvl = core::mem::take(&mut r_by[lvl]);
                r_lvl.reverse();

                let l_blks = self.pop_right_at_lvl(&mut l_by, cur_top, lvl + 1, KEEP_BLK_L);
                let r_blks = self.pop_left_at_lvl(&mut r_by, cur_top, lvl + 1, KEEP_BLK_R);

                let mut active_runs: Vec<u32> = Vec::new();
                for bk in l_blks {
                    active_runs.extend_from_slice(&self.ch[bk as usize]);
                }
                active_runs.extend_from_slice(&l_lvl);
                active_runs.extend_from_slice(&merged);
                active_runs.extend_from_slice(&r_lvl);
                for bk in r_blks {
                    active_runs.extend_from_slice(&self.ch[bk as usize]);
                }

                let mut clean_runs: Vec<u32> = Vec::with_capacity(active_runs.len());
                for x in active_runs {
                    let cx = self.a[x as usize];
                    let cntx = self.b[x as usize];
                    if let Some(&last) = clean_runs.last() {
                        if self.a[last as usize] == cx {
                            let new_cnt = self.b[last as usize].add_ref(&cntx);
                            let nr = self.mk_run_lvl(lvl as i32, cx, new_cnt);
                            *clean_runs.last_mut().unwrap() = nr;
                            continue;
                        }
                    }
                    clean_runs.push(x);
                }

                let has_l2 = ((lvl + 1)..=cur_top).any(|k| !l_by[k].is_empty());
                let has_r2 = ((lvl + 1)..=cur_top).any(|k| !r_by[k].is_empty());
                if !has_l2 && !has_r2 && clean_runs.len() == 1 {
                    return clean_runs[0];
                }

                let ctx_l = if has_l2 {
                    self.get_rightmost_at_lvl(&l_by, cur_top, lvl, CTX_L)
                } else {
                    Vec::new()
                };
                let ctx_r = if has_r2 {
                    self.get_leftmost_rev_at_lvl(&r_by, cur_top, lvl, CTX_R)
                } else {
                    Vec::new()
                };
                let ctx_l_len = ctx_l.len();
                let clean_len = clean_runs.len();
                let mut full_seq = Vec::with_capacity(ctx_l_len + clean_len + ctx_r.len());
                full_seq.extend_from_slice(&ctx_l);
                full_seq.extend_from_slice(&clean_runs);
                full_seq.extend_from_slice(&ctx_r);

                let blocks =
                    partition_lmin_window(&full_seq, ctx_l_len, ctx_l_len + clean_len, has_l2, has_r2);
                self.add_ops(full_seq.len() as u64);
                let nxt_lvl = lvl + 1;
                let mut next_mid = Vec::with_capacity(blocks.len());
                for (s, e) in blocks {
                    next_mid.push(self.mk_blk_lvl(nxt_lvl as i32, full_seq[s..e].to_vec()));
                }
                mid = next_mid;
                lvl = nxt_lvl;
                if lvl > cur_top {
                    cur_top = lvl;
                }
            } else {
                let has_l = (lvl..=cur_top).any(|k| !l_by[k].is_empty());
                let has_r = (lvl..=cur_top).any(|k| !r_by[k].is_empty());
                if !has_l && !has_r && mid.len() == 1 {
                    return mid[0];
                }
                let l_even = core::mem::take(&mut l_by[lvl]);
                let mut r_even = core::mem::take(&mut r_by[lvl]);
                r_even.reverse();

                let mut all_blks = Vec::with_capacity(l_even.len() + mid.len() + r_even.len());
                all_blks.extend_from_slice(&l_even);
                all_blks.extend_from_slice(&mid);
                all_blks.extend_from_slice(&r_even);

                let nxt_lvl = lvl + 1;
                let mut nxt_runs = Vec::new();
                let mut i = 0usize;
                let m = all_blks.len();
                while i < m {
                    let x = all_blks[i];
                    let mut j = i + 1;
                    while j < m && all_blks[j] == x {
                        j += 1;
                    }
                    nxt_runs.push(self.mk_run_lvl(
                        nxt_lvl as i32,
                        x,
                        FlatLen::from_u64((j - i) as u64),
                    ));
                    i = j;
                }
                mid = nxt_runs;
                lvl = nxt_lvl;
                if lvl > cur_top {
                    cur_top = lvl;
                }
            }
        }
    }

    /// Deterministic locally-consistent canonical concatenation `concat(u, v)` (`O(log M)` boundary-reparse).
    /// Satisfies `concat(from_seq_scratch(A), from_seq_scratch(B)) == from_seq_scratch(A ++ B)` identically!
    pub fn concat(&mut self, u: u32, v: u32) -> u32 {
        if u == 0 {
            return v;
        }
        if v == 0 {
            return u;
        }
        let key = (u, v);
        if let Some(&hit) = self.concat_memo.get(&key) {
            return hit;
        }
        let lu = self.level[u as usize] as usize;
        let lv = self.level[v as usize] as usize;
        let cur_top = lu.max(lv);
        let mut l_by: Vec<Vec<u32>> = vec![Vec::new(); cur_top + 6];
        let mut r_by: Vec<Vec<u32>> = vec![Vec::new(); cur_top + 6];
        l_by[lu].push(u);
        r_by[lv].push(v);

        let res = self.assemble_canonical_forest(l_by, r_by, cur_top);
        self.concat_memo.insert(key, res);
        res
    }

    /// Decompose `u` at `0 <= pos <= length(u)` into level-bucketed left-prefix forest `left_by`
    /// and/or right-suffix forest `right_by` without flattening.
    fn split_into_forests(
        &mut self,
        u: u32,
        pos: FlatLen,
        mut left_by: Option<&mut Vec<Vec<u32>>>,
        mut right_by: Option<&mut Vec<Vec<u32>>>,
    ) {
        let mut cur = u;
        let mut rem = pos;
        while cur != 0 && !rem.is_zero() {
            self.add_ops(1);
            let ci = cur as usize;
            let lv = self.level[ci] as usize;
            if self.kind[ci] == DETLC_KIND_RUN {
                let c = self.a[ci];
                let cnt = self.b[ci];
                let clen = self.length[c as usize];
                let (q, r) = rem.div_rem(&clen);
                if !q.is_zero() {
                    if let Some(ref mut lb) = left_by {
                        let lrun = self.mk_run_lvl(lv as i32, c, q);
                        lb[lv].push(lrun);
                    }
                }
                if r.is_zero() {
                    if let Some(ref mut rb) = right_by {
                        let right_cnt = cnt.sub_ref(&q);
                        if !right_cnt.is_zero() {
                            let rrun = self.mk_run_lvl(lv as i32, c, right_cnt);
                            rb[lv].push(rrun);
                        }
                    }
                    break;
                } else {
                    if let Some(ref mut rb) = right_by {
                        let used = q.add_ref(&FlatLen::ONE);
                        let right_cnt = cnt.sub_ref(&used);
                        if !right_cnt.is_zero() {
                            let rrun = self.mk_run_lvl(lv as i32, c, right_cnt);
                            rb[lv].push(rrun);
                        }
                    }
                    cur = c;
                    rem = r;
                }
            } else {
                // `DETLC_KIND_BLK`: find straddling child; siblings go to `lv - 1`
                let children = self.ch[ci].clone();
                let mut acc = FlatLen::ZERO;
                let mut found_idx = children.len();
                for (idx, &child) in children.iter().enumerate() {
                    let clen = self.length[child as usize];
                    let nxt = acc.add_ref(&clen);
                    if rem <= nxt {
                        found_idx = idx;
                        rem = rem.sub_ref(&acc);
                        break;
                    }
                    acc = nxt;
                }
                debug_assert!(found_idx < children.len());
                if let Some(ref mut lb) = left_by {
                    for &c_left in &children[..found_idx] {
                        lb[lv - 1].push(c_left);
                    }
                }
                let mid_child = children[found_idx];
                if rem == self.length[mid_child as usize] {
                    if let Some(ref mut lb) = left_by {
                        lb[lv - 1].push(mid_child);
                    }
                    if let Some(ref mut rb) = right_by {
                        for &c_right in children[(found_idx + 1)..].iter().rev() {
                            rb[lv - 1].push(c_right);
                        }
                    }
                    break;
                } else {
                    if let Some(ref mut rb) = right_by {
                        for &c_right in children[(found_idx + 1)..].iter().rev() {
                            rb[lv - 1].push(c_right);
                        }
                    }
                    cur = mid_child;
                }
            }
        }
    }

    /// Deterministic `O(log M)` canonical split `split(u, pos) -> (left_root, right_root)`!
    ///
    /// Satisfies `left_root == from_seq_scratch(s[..pos])`, `right_root == from_seq_scratch(s[pos..])`,
    /// and `concat(left_root, right_root) == u` identically with ZERO flattening and arbitrary 1024-bit `pos`!
    pub fn split(&mut self, u: u32, pos: FlatLen) -> (u32, u32) {
        if u == 0 || pos.is_zero() {
            return (0, u);
        }
        let total_len = self.length[u as usize];
        if pos >= total_len {
            return (u, 0);
        }
        let top = self.level[u as usize] as usize;
        let mut left_by: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        let mut right_by: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        self.split_into_forests(u, pos, Some(&mut left_by), Some(&mut right_by));

        let empty_r: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        let left_root = self.assemble_canonical_forest(left_by, empty_r, top);
        let empty_l: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        let right_root = self.assemble_canonical_forest(empty_l, right_by, top);
        (left_root, right_root)
    }

    /// Deterministic `O(log M)` canonical prefix `u[..pos]` (single forest reparse!).
    pub fn prefix(&mut self, u: u32, pos: FlatLen) -> u32 {
        if u == 0 || pos.is_zero() {
            return 0;
        }
        if pos >= self.length[u as usize] {
            return u;
        }
        let top = self.level[u as usize] as usize;
        let mut left_by: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        self.split_into_forests(u, pos, Some(&mut left_by), None);
        let empty_r: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        self.assemble_canonical_forest(left_by, empty_r, top)
    }

    /// Deterministic `O(log M)` canonical suffix `u[pos..]` (single forest reparse!).
    pub fn suffix(&mut self, u: u32, pos: FlatLen) -> u32 {
        if u == 0 || pos >= self.length[u as usize] {
            return 0;
        }
        if pos.is_zero() {
            return u;
        }
        let top = self.level[u as usize] as usize;
        let mut right_by: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        self.split_into_forests(u, pos, None, Some(&mut right_by));
        let empty_l: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        self.assemble_canonical_forest(empty_l, right_by, top)
    }

    /// Sprint 57C fused `O(log M)` cut-and-concatenate `u[..k1] ++ v[k2..]` in a SINGLE
    /// boundary-reparse pass (eliminates intermediate prefix/suffix root reassembly)!
    pub fn cut_concat(&mut self, u: u32, k1: FlatLen, v: u32, k2: FlatLen) -> u32 {
        let len_u = self.length[u as usize];
        let len_v = self.length[v as usize];
        if k1 >= len_u && k2.is_zero() {
            return self.concat(u, v);
        }
        let has_u = u != 0 && !k1.is_zero();
        let has_v = v != 0 && k2 < len_v;
        if !has_u && !has_v {
            return 0;
        }
        if !has_u {
            return self.suffix(v, k2);
        }
        if !has_v {
            return self.prefix(u, k1);
        }
        let top_u = self.level[u as usize].max(0) as usize;
        let top_v = self.level[v as usize].max(0) as usize;
        let cur_top = top_u.max(top_v);
        let mut l_by: Vec<Vec<u32>> = vec![Vec::new(); cur_top + 6];
        let mut r_by: Vec<Vec<u32>> = vec![Vec::new(); cur_top + 6];
        if k1 >= len_u {
            l_by[top_u].push(u);
        } else {
            self.split_into_forests(u, k1, Some(&mut l_by), None);
        }
        if k2.is_zero() {
            r_by[top_v].push(v);
        } else {
            self.split_into_forests(v, k2, None, Some(&mut r_by));
        }
        self.assemble_canonical_forest(l_by, r_by, cur_top)
    }

    /// `v0.9.1` (`66C` Lean `ropeCharAt` mirror): read-only `O(H)` character lookup (`0` store allocations!).
    /// Returns `(Some(sym), hops)` if `idx < length(u)`, else `(None, 1)`.
    pub fn rope_char_at(&self, u: u32, mut idx: FlatLen) -> (Option<u32>, u64) {
        if u == 0 || idx >= self.length[u as usize] {
            return (None, 1);
        }
        let mut cur = u;
        let mut hops = 0u64;
        loop {
            hops += 1;
            let ci = cur as usize;
            match self.kind[ci] {
                DETLC_KIND_SYM => return (Some(self.a[ci]), hops),
                DETLC_KIND_RUN => {
                    let child = self.a[ci];
                    let clen = self.length[child as usize];
                    if clen.is_one() {
                        cur = child;
                        idx = FlatLen::ZERO;
                    } else if idx >= clen {
                        let (_, rem) = idx.div_rem(&clen);
                        idx = rem;
                        cur = child;
                    } else {
                        cur = child;
                    }
                }
                _ => {
                    let mut found = false;
                    for &c in &self.ch[ci] {
                        let clen = self.length[c as usize];
                        if idx < clen {
                            cur = c;
                            found = true;
                            break;
                        }
                        idx = idx.sub_ref(&clen);
                    }
                    if !found {
                        return (None, hops);
                    }
                }
            }
        }
    }

    /// Sprint 57C / 65C Lean-mirrored exact binary-search LCP via `prefix(u, mid) == prefix(v, mid)`
    /// returning `(lcp_len, total_ram_work, store_nodes_allocated)` for exact `65C` vs `66C` H2H!
    pub fn lcp_binsearch_with_work(&mut self, u: u32, v: u32) -> (FlatLen, u64, usize) {
        let nodes_before = self.kind.len();
        let ops_before = self.ops;
        let ram_before = self.rb_ram_ops_f2 + self.rb_ram_ops_bit;
        if u == 0 || v == 0 {
            self.add_ops(1);
            return (FlatLen::ZERO, 1, 0);
        }
        if u == v {
            self.add_ops(1);
            return (self.length[u as usize], 1, 0);
        }
        if self.first_sym[u as usize] != self.first_sym[v as usize] {
            self.add_ops(1);
            return (FlatLen::ZERO, 1, 0);
        }
        let mut lo = FlatLen::ZERO;
        let lu = self.length[u as usize];
        let lv = self.length[v as usize];
        let mut hi = if lu < lv { lu } else { lv };
        let mut steps = 0u64;
        while lo < hi {
            steps += 1;
            let sum = lo.add_ref(&hi).add_ref(&FlatLen::ONE);
            let mid = sum.shr_u32(1);
            let pu = self.prefix(u, mid);
            let pv = self.prefix(v, mid);
            self.add_ops(1);
            if pu == pv {
                lo = mid;
            } else {
                hi = mid.sub_ref(&FlatLen::ONE);
            }
        }
        let work = (self.ops - ops_before)
            + ((self.rb_ram_ops_f2 + self.rb_ram_ops_bit) - ram_before)
            + 1;
        let allocs = self.kind.len().saturating_sub(nodes_before);
        if steps > self.lcp_max_steps {
            self.lcp_max_steps = steps;
        }
        (lo, work, allocs)
    }

    /// Sprint 57C / 65C Lean-mirrored exact binary-search LCP via `prefix(u, mid) == prefix(v, mid)`.
    /// Cross-checks `det_lc_lcp_top_down` with 100% deterministic zero-randomness canonical prefix equality.
    pub fn lcp_binsearch(&mut self, u: u32, v: u32) -> FlatLen {
        self.lcp_binsearch_with_work(u, v).0
    }

    /// Build the unique canonical multi-level `DetLC` root directly from an arbitrary `CatTree`
    /// without flattening (iterative post-order traversal using `O(log M)` `concat`).
    pub fn from_cat_tree(&mut self, tree: &CatTree) -> u32 {
        enum Frame<'a> {
            Visit(&'a CatTree),
            Combine,
        }
        let mut stk = vec![Frame::Visit(tree)];
        let mut vals: Vec<u32> = Vec::new();
        while let Some(fr) = stk.pop() {
            match fr {
                Frame::Visit(CatTree::Empty) => vals.push(0),
                Frame::Visit(CatTree::Run { sym, cnt }) => {
                    let id = self.mk_run(*sym, *cnt);
                    vals.push(id);
                }
                Frame::Visit(CatTree::Cat(l, r)) => {
                    stk.push(Frame::Combine);
                    stk.push(Frame::Visit(r));
                    stk.push(Frame::Visit(l));
                }
                Frame::Combine => {
                    let rv = vals.pop().unwrap();
                    let lv = vals.pop().unwrap();
                    let c = self.concat(lv, rv);
                    vals.push(c);
                }
            }
        }
        vals.pop().unwrap_or(0)
    }

    /// Sprint 56C Multi-Level `DetLC` API: canonical `(root_id, block_levels)` of an arbitrary `CatTree`.
    #[inline]
    pub fn multi_det_lc_root_id(&mut self, tree: &CatTree) -> (u32, u32) {
        let root = self.from_cat_tree(tree);
        (root, self.block_levels(root))
    }

    /// Sprint 56C Multi-Level `DetLC` API: `O(log M)` canonical concatenation.
    #[inline]
    pub fn multi_det_lc_concat(&mut self, u: u32, v: u32) -> u32 {
        self.concat(u, v)
    }

    /// Sprint 56C Multi-Level `DetLC` API: `O(log M)` canonical split at arbitrary 1024-bit `pos`.
    #[inline]
    pub fn multi_det_lc_split(&mut self, u: u32, pos: FlatLen) -> (u32, u32) {
        self.split(u, pos)
    }

    /// Sprint 56C / 66C Multi-Level `DetLC` API: exact deterministic zero-alloc `O(H)` compressed `LCP`.
    #[inline]
    pub fn multi_det_lc_lcp(&mut self, u: u32, v: u32) -> (FlatLen, u64) {
        self.lcp_with_hops(u, v)
    }

    /// Deterministic `O(H)` exponentiation `u^k` via `O(1)` uniform-run fast path (`66C` Lean
    /// `detLCRepeat`) or `O(log k)` repeated squaring on `concat`.
    pub fn repeat_pow(&mut self, u: u32, mut k: FlatLen) -> u32 {
        if u == 0 || k.is_zero() {
            return 0;
        }
        if k.is_one() {
            return u;
        }
        let ui = u as usize;
        if self.first_cnt[ui] == self.length[ui] {
            let cnt = self.length[ui].mul_ref(&k);
            return self.mk_run(self.first_sym[ui], cnt);
        }
        let mut acc = 0u32;
        let mut base = u;
        while !k.is_zero() {
            if k.bit(0) {
                acc = self.concat(acc, base);
            }
            k = k.shr_u32(1);
            if !k.is_zero() {
                base = self.concat(base, base);
            }
        }
        acc
    }

    /// Core `66C` zero-allocation top-down synchronized stack machine returning
    /// `(lcp_len, loop_hops, lean_expand_top_work)` with immutable `&self` (`0` store allocations!).
    pub fn det_lc_lcp_top_down_steps_work(&self, u: u32, v: u32) -> (FlatLen, u64, u64) {
        if u == 0 || v == 0 {
            return (FlatLen::ZERO, 1, 1);
        }
        if u == v {
            return (self.length[u as usize], 1, 1);
        }
        let mut su: Vec<(u32, FlatLen)> = Vec::with_capacity(64);
        let mut sv: Vec<(u32, FlatLen)> = Vec::with_capacity(64);
        su.push((u, FlatLen::ONE));
        sv.push((v, FlatLen::ONE));
        let mut acc = FlatLen::ZERO;
        let mut hops = 0u64;
        let mut work = 0u64;

        let mut broke_mismatch = false;
        while let (Some(&(nu, cu)), Some(&(nv, cv))) = (su.last(), sv.last()) {
            hops += 1;
            if nu == nv {
                let m = if cu < cv { cu } else { cv };
                let add_len = if m.is_one() {
                    self.length[nu as usize]
                } else {
                    m.mul_ref(&self.length[nu as usize])
                };
                acc = acc.add_ref(&add_len);
                if cu <= m {
                    su.pop();
                } else {
                    su.last_mut().unwrap().1 = cu.sub_ref(&m);
                }
                if cv <= m {
                    sv.pop();
                } else {
                    sv.last_mut().unwrap().1 = cv.sub_ref(&m);
                }
                work += 2;
                continue;
            }
            let nui = nu as usize;
            let nvi = nv as usize;
            let lu = self.level[nui];
            let lv = self.level[nvi];
            if lu == 0 && lv == 0 {
                work += 1;
                broke_mismatch = true;
                break;
            }
            if lv < lu {
                su.pop();
                if cu > FlatLen::ONE {
                    su.push((nu, cu.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nui] == DETLC_KIND_RUN {
                    su.push((self.a[nui], self.b[nui]));
                    work += 2;
                } else {
                    let ch = &self.ch[nui];
                    for &c in ch.iter().rev() {
                        su.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
            } else if lu < lv {
                sv.pop();
                if cv > FlatLen::ONE {
                    sv.push((nv, cv.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nvi] == DETLC_KIND_RUN {
                    sv.push((self.a[nvi], self.b[nvi]));
                    work += 2;
                } else {
                    let ch = &self.ch[nvi];
                    for &c in ch.iter().rev() {
                        sv.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
            } else {
                su.pop();
                if cu > FlatLen::ONE {
                    su.push((nu, cu.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nui] == DETLC_KIND_RUN {
                    su.push((self.a[nui], self.b[nui]));
                    work += 2;
                } else {
                    let ch = &self.ch[nui];
                    for &c in ch.iter().rev() {
                        su.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
                sv.pop();
                if cv > FlatLen::ONE {
                    sv.push((nv, cv.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nvi] == DETLC_KIND_RUN {
                    sv.push((self.a[nvi], self.b[nvi]));
                    work += 2;
                } else {
                    let ch = &self.ch[nvi];
                    for &c in ch.iter().rev() {
                        sv.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
            }
        }
        if !broke_mismatch {
            work += 1;
        }
        (acc, hops.max(1), work)
    }

    /// **Track `66C` Pure Zero-Allocation Top-Down Synchronized `O(H · cvRounds B)` LCP**
    /// (`CubicAndTopDownLCPOnlineOpNet.lean::detLCLCPTopDown` / `lcpTopDownFuel` exact mirror!):
    ///
    /// - Immutable `&self` — **compile-time guarantee of `0` store mutations, `0` `mk_run_lvl` calls,
    ///   and `0` `BTreeMap` interning lookups/insertions!**
    /// - Maintains two `(node_id: u32, multiplicity: FlatLen)` stacks and charges exact Lean
    ///   `expandTopWork` (`2` for match/RUN, `ch.len() + 2` for BLK, `1` for terminal mismatch).
    #[inline]
    pub fn det_lc_lcp_top_down_lean(&self, u: u32, v: u32) -> (FlatLen, u64) {
        let (acc, _, work) = self.det_lc_lcp_top_down_steps_work(u, v);
        (acc, work)
    }

    /// **Track `66C` Zero-Allocation Top-Down Synchronized `O(H)` LCP (`det_lc_lcp_top_down`)**:
    /// combines `O(1)` boundary fast-exit (`u == v`, `first_sym` mismatch, differing `first_cnt`)
    /// with the pure `&self` `(node_id, multiplicity)` synchronized stack machine (`0` store allocations!).
    #[inline]
    pub fn det_lc_lcp_top_down(&self, u: u32, v: u32) -> (FlatLen, u64) {
        if u == 0 || v == 0 {
            return (FlatLen::ZERO, 1);
        }
        if u == v {
            return (self.length[u as usize], 1);
        }
        if self.first_sym[u as usize] != self.first_sym[v as usize] {
            return (FlatLen::ZERO, 1);
        }
        let c1 = self.first_cnt[u as usize];
        let c2 = self.first_cnt[v as usize];
        if c1 != c2 {
            return (if c1 < c2 { c1 } else { c2 }, 1);
        }
        self.det_lc_lcp_top_down_lean(u, v)
    }

    /// Exact deterministic `O(H)` compressed `LCP` dispatching to `66C` zero-allocation
    /// `det_lc_lcp_top_down` (default: `0` store mutations!) or `65C` `lcp_binsearch` (for H2H).
    /// Returns `(lcp_len, loop_hops)` while accumulating full Lean `expandTopWork` into `lcp_work_total`.
    pub fn lcp_with_hops(&mut self, u: u32, v: u32) -> (FlatLen, u64) {
        self.lcp_calls += 1;
        if self.use_binsearch_lcp {
            let (lcp, work, allocs) = self.lcp_binsearch_with_work(u, v);
            self.lcp_work_total += work;
            self.lcp_alloc_nodes_total += allocs as u64;
            return (lcp, work);
        }
        let nodes_before = self.kind.len();
        if u == 0 || v == 0 {
            self.lcp_work_total += 1;
            self.add_ops(1);
            return (FlatLen::ZERO, 1);
        }
        if u == v {
            self.lcp_work_total += 1;
            self.add_ops(1);
            return (self.length[u as usize], 1);
        }
        if self.first_sym[u as usize] != self.first_sym[v as usize] {
            self.lcp_work_total += 1;
            self.add_ops(1);
            return (FlatLen::ZERO, 1);
        }
        let c1 = self.first_cnt[u as usize];
        let c2 = self.first_cnt[v as usize];
        if c1 != c2 {
            self.lcp_work_total += 1;
            self.add_ops(1);
            return (if c1 < c2 { c1 } else { c2 }, 1);
        }
        let (lcp, hops, work) = self.det_lc_lcp_top_down_steps_work(u, v);
        debug_assert_eq!(
            self.kind.len(),
            nodes_before,
            "66C det_lc_lcp_top_down MUST perform 0 store allocations!"
        );
        self.lcp_work_total += work;
        self.add_ops(work);
        (lcp, hops)
    }

    /// Pure `&self` zero-allocation deterministic lexicographic comparison `(ord, lcp, work)`
    /// using `(node_id, multiplicity)` synchronized stacks (`0` store allocations!).
    pub fn cmp_lex_top_down(&self, u: u32, v: u32) -> (Ordering, FlatLen, u64) {
        if u == v {
            return (Ordering::Equal, self.length[u as usize], 1);
        }
        if u == 0 {
            return (Ordering::Less, FlatLen::ZERO, 1);
        }
        if v == 0 {
            return (Ordering::Greater, FlatLen::ZERO, 1);
        }
        let fs_u = self.first_sym[u as usize];
        let fs_v = self.first_sym[v as usize];
        if fs_u != fs_v {
            return (fs_u.cmp(&fs_v), FlatLen::ZERO, 1);
        }
        let mut su: Vec<(u32, FlatLen)> = Vec::with_capacity(64);
        let mut sv: Vec<(u32, FlatLen)> = Vec::with_capacity(64);
        su.push((u, FlatLen::ONE));
        sv.push((v, FlatLen::ONE));
        let mut lcp = FlatLen::ZERO;
        let mut work = 0u64;

        while let (Some(&(nu, cu)), Some(&(nv, cv))) = (su.last(), sv.last()) {
            if nu == nv {
                let m = if cu < cv { cu } else { cv };
                let add_len = if m.is_one() {
                    self.length[nu as usize]
                } else {
                    m.mul_ref(&self.length[nu as usize])
                };
                lcp = lcp.add_ref(&add_len);
                if cu <= m {
                    su.pop();
                } else {
                    su.last_mut().unwrap().1 = cu.sub_ref(&m);
                }
                if cv <= m {
                    sv.pop();
                } else {
                    sv.last_mut().unwrap().1 = cv.sub_ref(&m);
                }
                work += 2;
                continue;
            }
            let nui = nu as usize;
            let nvi = nv as usize;
            let lu = self.level[nui];
            let lv = self.level[nvi];
            if lu == 0 && lv == 0 {
                return (self.a[nui].cmp(&self.a[nvi]), lcp, work + 1);
            }
            if lv < lu {
                su.pop();
                if cu > FlatLen::ONE {
                    su.push((nu, cu.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nui] == DETLC_KIND_RUN {
                    su.push((self.a[nui], self.b[nui]));
                    work += 2;
                } else {
                    let ch = &self.ch[nui];
                    for &c in ch.iter().rev() {
                        su.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
            } else if lu < lv {
                sv.pop();
                if cv > FlatLen::ONE {
                    sv.push((nv, cv.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nvi] == DETLC_KIND_RUN {
                    sv.push((self.a[nvi], self.b[nvi]));
                    work += 2;
                } else {
                    let ch = &self.ch[nvi];
                    for &c in ch.iter().rev() {
                        sv.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
            } else {
                su.pop();
                if cu > FlatLen::ONE {
                    su.push((nu, cu.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nui] == DETLC_KIND_RUN {
                    su.push((self.a[nui], self.b[nui]));
                    work += 2;
                } else {
                    let ch = &self.ch[nui];
                    for &c in ch.iter().rev() {
                        su.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
                sv.pop();
                if cv > FlatLen::ONE {
                    sv.push((nv, cv.sub_ref(&FlatLen::ONE)));
                }
                if self.kind[nvi] == DETLC_KIND_RUN {
                    sv.push((self.a[nvi], self.b[nvi]));
                    work += 2;
                } else {
                    let ch = &self.ch[nvi];
                    for &c in ch.iter().rev() {
                        sv.push((c, FlatLen::ONE));
                    }
                    work += ch.len() as u64 + 2;
                }
            }
        }
        let ord = match (su.is_empty(), sv.is_empty()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => unreachable!(),
        };
        (ord, lcp, work + 1)
    }

    /// Exact deterministic lexicographic comparison `(ord, lcp, hops)` using zero-alloc top-down skip.
    pub fn cmp_lex_with_hops(&mut self, u: u32, v: u32) -> (Ordering, FlatLen, u64) {
        let (ord, lcp, work) = self.cmp_lex_top_down(u, v);
        self.add_ops(work);
        (ord, lcp, work)
    }

    /// Flatten small trees back into an explicit symbol vector (for tests & verification).
    pub fn to_vec(&self, u: u32) -> Vec<u32> {
        if u == 0 {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut stk = vec![u];
        while let Some(x) = stk.pop() {
            let xi = x as usize;
            match self.kind[xi] {
                DETLC_KIND_SYM => out.push(self.a[xi]),
                DETLC_KIND_RUN => {
                    let c = self.a[xi];
                    let cnt = self.b[xi].as_u64() as usize;
                    for _ in 0..cnt {
                        stk.push(c);
                    }
                }
                _ => {
                    for &c in self.ch[xi].iter().rev() {
                        stk.push(c);
                    }
                }
            }
        }
        out
    }
}

// =============================================================================
// 2B. Top-Level Sprint 56C Multi-Level `DetLC` Free-Function API
// =============================================================================

/// Compute canonical `(root_id, block_levels)` of an arbitrary `CatTree` (`<= floor(log2 |s|) + 1` levels).
#[inline]
pub fn multi_det_lc_root_id(td: &mut TurboDetLC, tree: &CatTree) -> (u32, u32) {
    td.multi_det_lc_root_id(tree)
}

/// Deterministic `O(log M)` canonical concatenation of two multi-level `DetLC` roots.
#[inline]
pub fn multi_det_lc_concat(td: &mut TurboDetLC, u: u32, v: u32) -> u32 {
    td.multi_det_lc_concat(u, v)
}

/// Deterministic `O(log M)` canonical split of a multi-level `DetLC` root at 1024-bit offset `pos`.
#[inline]
pub fn multi_det_lc_split(td: &mut TurboDetLC, u: u32, pos: FlatLen) -> (u32, u32) {
    td.multi_det_lc_split(u, pos)
}

/// Exact deterministic `O(H)` compressed `LCP` `(lcp_len, hops)` of two multi-level `DetLC` roots.
#[inline]
pub fn multi_det_lc_lcp(td: &mut TurboDetLC, u: u32, v: u32) -> (FlatLen, u64) {
    td.multi_det_lc_lcp(u, v)
}

/// Top-level `66C` free-function API: pure read-only zero-allocation synchronized top-down `O(H)` LCP.
#[inline]
pub fn det_lc_lcp_top_down(td: &TurboDetLC, u: u32, v: u32) -> (FlatLen, u64) {
    td.det_lc_lcp_top_down(u, v)
}

// =============================================================================
// 3. `BitSlabStore` Escalation Bridge: Zero-Randomness `TurboDetLC` Bit-Rope LCP
// =============================================================================

/// Convert an arbitrary `BitSlabStore` bit-rope (`LIT`/`ZEROS`/`REP`/`HeadBuf`/`TailBuf`/`CAT`/
/// `DequeCons`/`DequeSnoc`) into its canonical `TurboDetLC` signature node (memoized per `BitIdx`)
/// and compute exact `lcp_with_hops(u, v)` with ZERO randomness and ZERO modular hashing!
///
/// Returns `(lcp_len, detlc_hops, detlc_nodes_created)`.
pub fn detlc_lcp_bit_ropes(store: &BitSlabStore, u: u32, v: u32) -> (FlatLen, u64, usize) {
    let mut td = TurboDetLC::new();
    let mut memo: BTreeMap<u32, u32> = BTreeMap::new();
    let su = bit_to_detlc(store, u, &mut td, &mut memo);
    let sv = bit_to_detlc(store, v, &mut td, &mut memo);
    let (lcp, hops) = td.lcp_with_hops(su, sv);
    (lcp, hops, td.node_count())
}

fn bit_to_detlc(
    store: &BitSlabStore,
    root: u32,
    td: &mut TurboDetLC,
    memo: &mut BTreeMap<u32, u32>,
) -> u32 {
    if root == BIT_EMPTY {
        return 0;
    }
    if root == BIT_ZERO {
        return td.mk_run_u64(0, 1);
    }
    if root == BIT_ONE {
        return td.mk_run_u64(1, 1);
    }
    if let Some(&hit) = memo.get(&root) {
        return hit;
    }
    enum Frame {
        Visit(u32),
        CombineCat(u32, u32, u32),
        CombineHeadBuf(u32, u32, u32),
        CombineTailBuf(u32, u32, u32),
        CombineRep(u32, u32, FlatLen),
    }
    let bits_to_detlc = |td: &mut TurboDetLC, val_msb: u64, blen: usize| -> u32 {
        let mut seq = Vec::with_capacity(blen);
        for i in 0..blen {
            seq.push(((val_msb >> (63 - i)) & 1) as u32);
        }
        td.from_seq_scratch(&seq)
    };
    let mut stk = vec![Frame::Visit(root)];
    while let Some(fr) = stk.pop() {
        match fr {
            Frame::Visit(idx) => {
                if idx == BIT_EMPTY {
                    memo.insert(idx, 0);
                    continue;
                }
                if idx == BIT_ZERO {
                    let s = td.mk_run_u64(0, 1);
                    memo.insert(idx, s);
                    continue;
                }
                if idx == BIT_ONE {
                    let s = td.mk_run_u64(1, 1);
                    memo.insert(idx, s);
                    continue;
                }
                if memo.contains_key(&idx) {
                    continue;
                }
                match store.kind(idx) {
                    BitKind::Empty => {
                        memo.insert(idx, 0);
                    }
                    BitKind::Lit => {
                        let blen = store.buf_len(idx) as usize;
                        let val = store.lit_or_head_val(idx);
                        let s = bits_to_detlc(td, val, blen);
                        memo.insert(idx, s);
                    }
                    BitKind::Zeros => {
                        let ln = store.length(idx);
                        let s = td.mk_run(0, ln);
                        memo.insert(idx, s);
                    }
                    BitKind::HeadBuf => {
                        let blen = store.buf_len(idx) as usize;
                        let val = store.lit_or_head_val(idx);
                        let head_s = bits_to_detlc(td, val, blen);
                        let tail = store.right(idx);
                        stk.push(Frame::CombineHeadBuf(idx, head_s, tail));
                        if !memo.contains_key(&tail) {
                            stk.push(Frame::Visit(tail));
                        }
                    }
                    BitKind::TailBuf => {
                        let blen = store.buf_len(idx) as usize;
                        let val = store.tail_val(idx);
                        let tail_s = bits_to_detlc(td, val, blen);
                        let init = store.left(idx);
                        stk.push(Frame::CombineTailBuf(idx, init, tail_s));
                        if !memo.contains_key(&init) {
                            stk.push(Frame::Visit(init));
                        }
                    }
                    BitKind::Rep => {
                        let base = store.left(idx);
                        let cnt = store.rep_count(idx);
                        stk.push(Frame::CombineRep(idx, base, cnt));
                        if !memo.contains_key(&base) {
                            stk.push(Frame::Visit(base));
                        }
                    }
                    BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                        let l = store.left(idx);
                        let r = store.right(idx);
                        stk.push(Frame::CombineCat(idx, l, r));
                        if !memo.contains_key(&r) {
                            stk.push(Frame::Visit(r));
                        }
                        if !memo.contains_key(&l) {
                            stk.push(Frame::Visit(l));
                        }
                    }
                }
            }
            Frame::CombineHeadBuf(idx, head_s, tail) => {
                let st = memo[&tail];
                let res = td.concat(head_s, st);
                memo.insert(idx, res);
            }
            Frame::CombineTailBuf(idx, init, tail_s) => {
                let si = memo[&init];
                let res = td.concat(si, tail_s);
                memo.insert(idx, res);
            }
            Frame::CombineRep(idx, base, cnt) => {
                let sb = memo[&base];
                let res = td.repeat_pow(sb, cnt);
                memo.insert(idx, res);
            }
            Frame::CombineCat(idx, l, r) => {
                let sl = memo[&l];
                let sr = memo[&r];
                let res = td.concat(sl, sr);
                memo.insert(idx, res);
            }
        }
    }
    memo[&root]
}

// =============================================================================
// 4. Exact `52C` Dual-Spine Binary-Lifting `NaiveJumpCatRope` Comparison Baseline
// =============================================================================

#[inline(always)]
fn run_geom_and_pow_p1_flat(cnt: &FlatLen) -> (u64, u64) {
    if cnt.fits_u64() {
        let c = cnt.as_u64();
        if c <= 64 {
            let i = c as usize;
            return (ZERO_H1[i], SMALL_POW_B1[i]);
        }
    }
    let mut g = 0u64;
    let mut p = 1u64;
    let bl = cnt.bit_len();
    for bi in (0..bl).rev() {
        // Double: (g, p) -> (g * p + g, p * p)
        g = add_mod_p1(mul_mod_p1(g, p), g);
        p = mul_mod_p1(p, p);
        if cnt.bit(bi) {
            let b1 = SMALL_POW_B1[1];
            g = add_mod_p1(mul_mod_p1(g, b1), 1);
            p = mul_mod_p1(p, b1);
        }
    }
    (g, p)
}

#[inline(always)]
fn run_hash_p1_flat(sym: u32, cnt: &FlatLen) -> (u64, u64) {
    let (g, p) = run_geom_and_pow_p1_flat(cnt);
    let h = mul_mod_p1((sym as u64 + 1) % P1, g);
    (h, p)
}

/// Faithful safe-Rust port of Sprint 52C's `LeftSpineJumpRopeStore` binary-search `lcp_with_hops`
/// (with dual-spine power-of-2 binary lifting, Mersenne `P1` prefix hash, and exact `slice_eq`
/// verification) — used strictly for apples-to-apples misaligned `FibWord(10..200)` comparison
/// against `54C`'s zero-hash `TurboDetLC`!
pub struct NaiveJumpCatRope {
    kind: Vec<u8>,       // 0=EMPTY, 1=RUN, 2=CAT
    a: Vec<u32>,         // RUN: sym; CAT: left
    b: Vec<u32>,         // RUN: 0;   CAT: right
    length: Vec<FlatLen>,
    first_sym: Vec<u32>,
    first_cnt: Vec<FlatLen>,
    last_sym: Vec<u32>,
    last_cnt: Vec<FlatLen>,
    h1: Vec<u64>,
    p1: Vec<u64>,
    ljump: Vec<Option<Vec<(u32, u32, FlatLen)>>>,
    rjump: Vec<Option<Vec<(u32, u32, FlatLen)>>>,
    intern_run: BTreeMap<(u32, FlatLen), u32>,
    intern_cat: BTreeMap<(u32, u32), u32>,
    eq_memo: BTreeMap<(u32, FlatLen, u32, FlatLen, FlatLen), ()>,
}

impl Default for NaiveJumpCatRope {
    fn default() -> Self {
        Self::new()
    }
}

impl NaiveJumpCatRope {
    pub fn new() -> Self {
        Self {
            kind: vec![0],
            a: vec![0],
            b: vec![0],
            length: vec![FlatLen::ZERO],
            first_sym: vec![DETLC_SYM_INF],
            first_cnt: vec![FlatLen::ZERO],
            last_sym: vec![DETLC_SYM_INF],
            last_cnt: vec![FlatLen::ZERO],
            h1: vec![0],
            p1: vec![1],
            ljump: vec![None],
            rjump: vec![None],
            intern_run: BTreeMap::new(),
            intern_cat: BTreeMap::new(),
            eq_memo: BTreeMap::new(),
        }
    }

    pub fn length(&self, u: u32) -> FlatLen {
        self.length[u as usize]
    }

    pub fn clear_eq_memo(&mut self) {
        self.eq_memo.clear();
    }

    pub fn mk_run(&mut self, sym: u32, cnt: FlatLen) -> u32 {
        if cnt.is_zero() {
            return 0;
        }
        let key = (sym, cnt);
        if let Some(&nid) = self.intern_run.get(&key) {
            return nid;
        }
        let nid = self.kind.len() as u32;
        let (hv, pv) = run_hash_p1_flat(sym, &cnt);
        self.kind.push(1);
        self.a.push(sym);
        self.b.push(0);
        self.length.push(cnt);
        self.first_sym.push(sym);
        self.first_cnt.push(cnt);
        self.last_sym.push(sym);
        self.last_cnt.push(cnt);
        self.h1.push(hv);
        self.p1.push(pv);
        self.ljump.push(None);
        self.rjump.push(None);
        self.intern_run.insert(key, nid);
        nid
    }

    fn mk_cat_raw(&mut self, l: u32, r: u32) -> u32 {
        if l == 0 {
            return r;
        }
        if r == 0 {
            return l;
        }
        let key = (l, r);
        if let Some(&nid) = self.intern_cat.get(&key) {
            return nid;
        }
        let li = l as usize;
        let ri = r as usize;
        debug_assert_ne!(self.last_sym[li], self.first_sym[ri]);
        let nid = self.kind.len() as u32;
        let ln = self.length[li].add_ref(&self.length[ri]);
        let pr = self.p1[ri];
        let hv = add_mod_p1(mul_mod_p1(self.h1[li], pr), self.h1[ri]);
        let pv = mul_mod_p1(self.p1[li], pr);
        self.kind.push(2);
        self.a.push(l);
        self.b.push(r);
        self.length.push(ln);
        self.first_sym.push(self.first_sym[li]);
        self.first_cnt.push(self.first_cnt[li]);
        self.last_sym.push(self.last_sym[ri]);
        self.last_cnt.push(self.last_cnt[ri]);
        self.h1.push(hv);
        self.p1.push(pv);
        self.ljump.push(None);
        self.rjump.push(None);
        self.intern_cat.insert(key, nid);
        nid
    }

    fn drop_left_run_jump(&mut self, u: u32) -> u32 {
        if u == 0 || self.kind[u as usize] == 1 {
            return 0;
        }
        self.ensure_ljump(u);
        let mut cur = u;
        let mut right_stack = Vec::new();
        while self.kind[cur as usize] == 2 {
            self.ensure_ljump(cur);
            let &(tgt, rs, _) = self.ljump[cur as usize].as_ref().unwrap().last().unwrap();
            right_stack.push(rs);
            cur = tgt;
        }
        let mut res = right_stack[0];
        for &rs in &right_stack[1..] {
            res = self.mk_cat_raw(rs, res);
        }
        if res != 0 && self.kind[res as usize] == 2 {
            self.ensure_ljump(res);
            self.ensure_rjump(res);
        }
        res
    }

    fn drop_right_run_jump(&mut self, u: u32) -> u32 {
        if u == 0 || self.kind[u as usize] == 1 {
            return 0;
        }
        self.ensure_rjump(u);
        let mut cur = u;
        let mut left_stack = Vec::new();
        while self.kind[cur as usize] == 2 {
            self.ensure_rjump(cur);
            let &(tgt, lp, _) = self.rjump[cur as usize].as_ref().unwrap().last().unwrap();
            left_stack.push(lp);
            cur = tgt;
        }
        let mut res = left_stack[0];
        for &lp in &left_stack[1..] {
            res = self.mk_cat_raw(res, lp);
        }
        if res != 0 && self.kind[res as usize] == 2 {
            self.ensure_ljump(res);
            self.ensure_rjump(res);
        }
        res
    }

    fn mk_cat_indexed(&mut self, l: u32, r: u32) -> u32 {
        let nid = self.mk_cat_raw(l, r);
        if nid != 0 && self.kind[nid as usize] == 2 {
            self.ensure_ljump(nid);
            self.ensure_rjump(nid);
        }
        nid
    }

    pub fn concat(&mut self, u: u32, v: u32) -> u32 {
        if u == 0 {
            return v;
        }
        if v == 0 {
            return u;
        }
        let ui = u as usize;
        let vi = v as usize;
        if self.last_sym[ui] == self.first_sym[vi] {
            let sym = self.last_sym[ui];
            let merged_cnt = self.last_cnt[ui].add_ref(&self.first_cnt[vi]);
            let left_trim = self.drop_right_run_jump(u);
            let right_trim = self.drop_left_run_jump(v);
            let mid = self.mk_run(sym, merged_cnt);
            let tmp = if right_trim == 0 {
                mid
            } else {
                self.mk_cat_indexed(mid, right_trim)
            };
            if left_trim == 0 {
                tmp
            } else {
                self.mk_cat_indexed(left_trim, tmp)
            }
        } else {
            self.mk_cat_indexed(u, v)
        }
    }

    fn ensure_ljump(&mut self, u: u32) {
        if u == 0 || self.kind[u as usize] != 2 || self.ljump[u as usize].is_some() {
            return;
        }
        let mut chain = Vec::new();
        let mut cur = u;
        while cur != 0 && self.kind[cur as usize] == 2 && self.ljump[cur as usize].is_none() {
            chain.push(cur);
            cur = self.a[cur as usize];
        }
        for x in chain.into_iter().rev() {
            let xi = x as usize;
            let l_ch = self.a[xi];
            let r_ch = self.b[xi];
            let mut ju = vec![(l_ch, r_ch, self.length[r_ch as usize])];
            let mut j = 0usize;
            loop {
                let (mid, rs1, len1) = ju[j];
                let next_entry = self.ljump[mid as usize].as_ref().and_then(|jm| jm.get(j).copied());
                let Some((tgt, rs2, len2)) = next_entry else {
                    break;
                };
                let rs_new = self.mk_cat_raw(rs2, rs1);
                let tot_len = len1.add_ref(&len2);
                ju.push((tgt, rs_new, tot_len));
                j += 1;
            }
            self.ljump[xi] = Some(ju);
        }
    }

    fn ensure_rjump(&mut self, u: u32) {
        if u == 0 || self.kind[u as usize] != 2 || self.rjump[u as usize].is_some() {
            return;
        }
        let mut chain = Vec::new();
        let mut cur = u;
        while cur != 0 && self.kind[cur as usize] == 2 && self.rjump[cur as usize].is_none() {
            chain.push(cur);
            cur = self.b[cur as usize];
        }
        for x in chain.into_iter().rev() {
            let xi = x as usize;
            let l_ch = self.a[xi];
            let r_ch = self.b[xi];
            let mut rju = vec![(r_ch, l_ch, self.length[l_ch as usize])];
            let mut j = 0usize;
            loop {
                let (mid, lp1, len1) = rju[j];
                let next_entry = self.rjump[mid as usize].as_ref().and_then(|jm| jm.get(j).copied());
                let Some((tgt, lp2, len2)) = next_entry else {
                    break;
                };
                let lp_new = self.mk_cat_raw(lp1, lp2);
                let tot_len = len1.add_ref(&len2);
                rju.push((tgt, lp_new, tot_len));
                j += 1;
            }
            self.rjump[xi] = Some(rju);
        }
    }

    fn prefix_hash_with_hops(&mut self, u: u32, k: FlatLen) -> (u64, u64) {
        if k.is_zero() {
            return (0, 0);
        }
        if k == self.length[u as usize] {
            return (self.h1[u as usize], 0);
        }
        let mut acc1 = 0u64;
        let mut cur = u;
        let mut rem = k;
        let mut hops = 0u64;
        while !rem.is_zero() {
            let ci = cur as usize;
            if rem == self.length[ci] {
                acc1 = add_mod_p1(mul_mod_p1(acc1, self.p1[ci]), self.h1[ci]);
                break;
            }
            if self.kind[ci] == 1 {
                let (rh, pw) = run_hash_p1_flat(self.a[ci], &rem);
                acc1 = add_mod_p1(mul_mod_p1(acc1, pw), rh);
                break;
            }
            let ll = self.length[self.a[ci] as usize];
            if rem <= ll {
                self.ensure_ljump(cur);
                let mut j = self.ljump[cur as usize].as_ref().unwrap().len();
                while j > 0 {
                    j -= 1;
                    let tgt = {
                        let ju = self.ljump[cur as usize].as_ref().unwrap();
                        if j >= ju.len() {
                            continue;
                        }
                        ju[j].0
                    };
                    if self.length[tgt as usize] >= rem {
                        cur = tgt;
                        hops += 1;
                        if rem == self.length[cur as usize] || self.kind[cur as usize] != 2 {
                            break;
                        }
                        self.ensure_ljump(cur);
                        let new_len = self.ljump[cur as usize].as_ref().unwrap().len();
                        if j > new_len {
                            j = new_len;
                        }
                    }
                }
            } else {
                self.ensure_rjump(cur);
                let mut j = self.rjump[cur as usize].as_ref().unwrap().len();
                while j > 0 {
                    j -= 1;
                    let (rtgt, lp, llen) = {
                        let rju = self.rjump[cur as usize].as_ref().unwrap();
                        if j >= rju.len() {
                            continue;
                        }
                        rju[j]
                    };
                    if llen <= rem {
                        acc1 = add_mod_p1(mul_mod_p1(acc1, self.p1[lp as usize]), self.h1[lp as usize]);
                        rem = rem.sub_ref(&llen);
                        cur = rtgt;
                        hops += 1;
                        if rem.is_zero() || rem == self.length[cur as usize] || self.kind[cur as usize] != 2
                        {
                            break;
                        }
                        self.ensure_rjump(cur);
                        let new_len = self.rjump[cur as usize].as_ref().unwrap().len();
                        if j > new_len {
                            j = new_len;
                        }
                    }
                }
            }
        }
        (acc1, hops)
    }

    fn descend_slice(&mut self, mut u: u32, mut ou: FlatLen, l: FlatLen) -> (u32, FlatLen, u64) {
        let mut hops = 0u64;
        while self.kind[u as usize] == 2 {
            let lul = self.length[self.a[u as usize] as usize];
            let end_pos = ou.add_ref(&l);
            if end_pos <= lul {
                self.ensure_ljump(u);
                let mut j = self.ljump[u as usize].as_ref().unwrap().len();
                while j > 0 {
                    j -= 1;
                    let tgt = {
                        let ju = self.ljump[u as usize].as_ref().unwrap();
                        if j >= ju.len() {
                            continue;
                        }
                        ju[j].0
                    };
                    if end_pos <= self.length[tgt as usize] {
                        u = tgt;
                        hops += 1;
                        if self.kind[u as usize] != 2 {
                            break;
                        }
                        self.ensure_ljump(u);
                        let new_len = self.ljump[u as usize].as_ref().unwrap().len();
                        if j > new_len {
                            j = new_len;
                        }
                    }
                }
            } else if ou >= lul {
                self.ensure_rjump(u);
                let mut j = self.rjump[u as usize].as_ref().unwrap().len();
                while j > 0 {
                    j -= 1;
                    let (rtgt, _lp, llen) = {
                        let rju = self.rjump[u as usize].as_ref().unwrap();
                        if j >= rju.len() {
                            continue;
                        }
                        rju[j]
                    };
                    if llen <= ou {
                        ou = ou.sub_ref(&llen);
                        u = rtgt;
                        hops += 1;
                        if self.kind[u as usize] != 2 {
                            break;
                        }
                        self.ensure_rjump(u);
                        let new_len = self.rjump[u as usize].as_ref().unwrap().len();
                        if j > new_len {
                            j = new_len;
                        }
                    }
                }
            } else {
                break;
            }
        }
        (u, ou, hops)
    }

    fn slice_eq_with_hops(
        &mut self,
        u0: u32,
        ou0: FlatLen,
        v0: u32,
        ov0: FlatLen,
        l0: FlatLen,
    ) -> (bool, u64) {
        if l0.is_zero() {
            return (true, 0);
        }
        enum Fr {
            Check(u32, FlatLen, u32, FlatLen, FlatLen),
            Mark((u32, FlatLen, u32, FlatLen, FlatLen)),
        }
        let mut hops = 0u64;
        let mut stk = vec![Fr::Check(u0, ou0, v0, ov0, l0)];
        while let Some(fr) = stk.pop() {
            match fr {
                Fr::Mark(k) => {
                    self.eq_memo.insert(k, ());
                }
                Fr::Check(u, ou, v, ov, l) => {
                    if l.is_zero() {
                        continue;
                    }
                    let (u, ou, hu) = self.descend_slice(u, ou, l);
                    let (v, ov, hv) = self.descend_slice(v, ov, l);
                    hops += hu + hv;
                    if u == v && ou == ov {
                        continue;
                    }
                    let ui = u as usize;
                    let vi = v as usize;
                    let is_full =
                        ou.is_zero() && ov.is_zero() && l == self.length[ui] && l == self.length[vi];
                    if is_full && self.h1[ui] != self.h1[vi] {
                        return (false, hops);
                    }
                    let key = if u < v || (u == v && ou <= ov) {
                        (u, ou, v, ov, l)
                    } else {
                        (v, ov, u, ou, l)
                    };
                    if self.eq_memo.contains_key(&key) {
                        continue;
                    }
                    let ku = self.kind[ui];
                    let kv = self.kind[vi];
                    if ku == 1 && kv == 1 {
                        if self.a[ui] != self.a[vi] {
                            return (false, hops);
                        }
                        continue;
                    }
                    if ku == 1 || kv == 1 {
                        return (false, hops);
                    }
                    hops += 1;
                    let ul = self.a[ui];
                    let ur = self.b[ui];
                    let vl = self.a[vi];
                    let vr = self.b[vi];
                    let lu = self.length[ul as usize].sub_ref(&ou);
                    let lv = self.length[vl as usize].sub_ref(&ov);
                    stk.push(Fr::Mark(key));
                    if lu == lv {
                        stk.push(Fr::Check(ur, FlatLen::ZERO, vr, FlatLen::ZERO, l.sub_ref(&lu)));
                        stk.push(Fr::Check(ul, ou, vl, ov, lu));
                    } else if lu < lv {
                        stk.push(Fr::Check(ur, FlatLen::ZERO, v, ov.add_ref(&lu), l.sub_ref(&lu)));
                        stk.push(Fr::Check(ul, ou, vl, ov, lu));
                    } else {
                        stk.push(Fr::Check(u, ou.add_ref(&lv), vr, FlatLen::ZERO, l.sub_ref(&lv)));
                        stk.push(Fr::Check(ul, ou, vl, ov, lv));
                    }
                }
            }
        }
        (true, hops)
    }

    /// Exact `52C` binary-search `lcp_with_hops(u, v)` for apples-to-apples misaligned comparison!
    pub fn lcp_with_hops(&mut self, u: u32, v: u32) -> (FlatLen, u64) {
        if u == v {
            return (self.length[u as usize], 0);
        }
        if u == 0 || v == 0 || self.first_sym[u as usize] != self.first_sym[v as usize] {
            return (FlatLen::ZERO, 0);
        }
        let ui = u as usize;
        let vi = v as usize;
        if self.length[ui] == self.length[vi] && self.h1[ui] == self.h1[vi] {
            let (ok, h_eq) = self.slice_eq_with_hops(u, FlatLen::ZERO, v, FlatLen::ZERO, self.length[ui]);
            if ok {
                return (self.length[ui], h_eq);
            }
        }
        let c1 = self.first_cnt[ui];
        let c2 = self.first_cnt[vi];
        if c1 != c2 {
            return (if c1 < c2 { c1 } else { c2 }, 0);
        }
        let mut lo = c1;
        let mut hi = if self.length[ui] < self.length[vi] {
            self.length[ui]
        } else {
            self.length[vi]
        };
        let mut hops = 0u64;
        while lo < hi {
            let mid = lo.add_ref(&hi).add_ref(&FlatLen::ONE).shr_u32(1);
            let (hu, h1_u) = self.prefix_hash_with_hops(u, mid);
            let (hv, h1_v) = self.prefix_hash_with_hops(v, mid);
            hops += h1_u + h1_v + 1;
            if hu == hv {
                let (ok, h_se) = self.slice_eq_with_hops(u, FlatLen::ZERO, v, FlatLen::ZERO, mid);
                hops += h_se;
                if ok {
                    lo = mid;
                } else {
                    hi = mid.sub_ref(&FlatLen::ONE);
                }
            } else {
                hi = mid.sub_ref(&FlatLen::ONE);
            }
        }
        (lo, hops)
    }
}

// =============================================================================
// 5. Sprint 57C / 58C Exact Zero-Randomness Lohrey `CompWP(F_2)` Engine
//    (`DetLCF2Rope` 4-Tuples, `detlc_f2_mul`, `reduce_f2_slp`, `lohrey_comp_wp_f2_equal`,
//     Exponential `2^{208}` Adversarial SLPs, & Online Closed-UTLC `W = *_o C_2` Tracker)
// =============================================================================

/// Free group `F_2 = <a, b>` literal alphabet:
/// - `0 = a`, `1 = a^{-1}`, `2 = b`, `3 = b^{-1}`
/// - `f2_lit_inv(x)   = x ^ 1`
/// - `f2_lit_sigma(x) = x` if `x < 2` else `x ^ 1` (`a^{±1} -> a^{±1}`, `b^{±1} -> b^{∓1}`).
pub const F2_LIT_A: u32 = 0;
pub const F2_LIT_AI: u32 = 1;
pub const F2_LIT_B: u32 = 2;
pub const F2_LIT_BI: u32 = 3;

#[inline(always)]
pub const fn f2_lit_inv(x: u32) -> u32 {
    x ^ 1
}

#[inline(always)]
pub const fn f2_lit_sigma(x: u32) -> u32 {
    if x < 2 {
        x
    } else {
        x ^ 1
    }
}

/// Exact reference free-group reducer on explicit words (used solely for small-SLP ground-truth checks).
pub fn ref_reduce_f2(word: &[u32]) -> Vec<u32> {
    let mut st: Vec<u32> = Vec::with_capacity(word.len());
    for &x in word {
        if let Some(&top) = st.last() {
            if top == (x ^ 1) {
                st.pop();
                continue;
            }
        }
        st.push(x);
    }
    st
}

/// Exact reference free-group inverse on explicit words.
pub fn ref_inv_f2(word: &[u32]) -> Vec<u32> {
    word.iter().rev().map(|&x| f2_lit_inv(x)).collect()
}

/// Exact reference `F_2` automorphism `σ` (`a^{±1} -> a^{±1}`, `b^{±1} -> b^{∓1}`) on explicit words.
pub fn ref_sigma_f2(word: &[u32]) -> Vec<u32> {
    word.iter().map(|&x| f2_lit_sigma(x)).collect()
}

/// Sprint 57C Canonical `DetLC` 4-Tuple representing a freely-reduced word `w ∈ F_2`:
/// `(fwd = w, rev_inv = w^{-1}, sigma = σ(w), sigma_rev_inv = σ(w^{-1}))`.
///
/// Both `rev_inv` and `sigma` are `O(1)` tuple permutations!
/// Equality `a == b` and triviality `a.is_empty()` are `O(1)` integer comparisons!
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct DetLCF2Rope {
    pub fwd: u32,
    pub rev_inv: u32,
    pub sigma: u32,
    pub sigma_rev_inv: u32,
}

impl DetLCF2Rope {
    pub const EMPTY: Self = Self {
        fwd: 0,
        rev_inv: 0,
        sigma: 0,
        sigma_rev_inv: 0,
    };

    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        self.fwd == 0
    }

    #[inline(always)]
    pub const fn rev_inv(self) -> Self {
        Self {
            fwd: self.rev_inv,
            rev_inv: self.fwd,
            sigma: self.sigma_rev_inv,
            sigma_rev_inv: self.sigma,
        }
    }

    #[inline(always)]
    pub const fn sigma(self) -> Self {
        Self {
            fwd: self.sigma,
            rev_inv: self.sigma_rev_inv,
            sigma: self.fwd,
            sigma_rev_inv: self.rev_inv,
        }
    }
}

/// Straight-Line Program (SLP) gate over `F_2` with involutions `Inv` and `Sigma`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum F2SlpGate {
    Empty,
    Lit(u32),
    Cat(usize, usize),
    Inv(usize),
    Sigma(usize),
}

/// Exact reference expansion of small `F2SlpGate` circuits (errors cleanly if expanded length > `max_len`).
pub fn eval_f2_slp_reference_expanded(
    gates: &[F2SlpGate],
    max_len: usize,
) -> Result<Vec<u32>, String> {
    let mut vals: Vec<Vec<u32>> = Vec::with_capacity(gates.len());
    for &g in gates {
        match g {
            F2SlpGate::Empty => vals.push(Vec::new()),
            F2SlpGate::Lit(x) => vals.push(vec![x]),
            F2SlpGate::Cat(l, r) => {
                let u = &vals[l];
                let v = &vals[r];
                if u.len() + v.len() > max_len {
                    return Err("Reference F2 SLP expand overflow".into());
                }
                let mut out = Vec::with_capacity(u.len() + v.len());
                out.extend_from_slice(u);
                out.extend_from_slice(v);
                vals.push(out);
            }
            F2SlpGate::Inv(u) => vals.push(ref_inv_f2(&vals[u])),
            F2SlpGate::Sigma(u) => vals.push(ref_sigma_f2(&vals[u])),
        }
    }
    Ok(vals.pop().unwrap_or_default())
}

/// Sprint 57C / 58C **100%-Deterministic, Zero-Randomness, Zero-Hashing Lohrey `CompWP(F_2)` Engine**
/// backed by `TurboDetLC` (`#![forbid(unsafe_code)]`, `0` external crates, `FlatLen` 1024-bit lengths!).
///
/// Supports:
/// - `empty()` / `single(lit)` / `pow_lit(lit, cnt)` in `O(1)`
/// - `rev_inv(r)` / `sigma(r)` in `O(1)` tuple permutation
/// - `mul(a, b)` via exact `c = detLC_lcp(a.rev_inv, b.fwd)` + fused `cut_concat`
/// - `is_trivial(r)` & `eq(a, b)` in `O(1)` integer comparison
/// - `nielsen_atom(o)` & `semi_conj(h, l)` for exact closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2`!
pub struct LohreyDetLCF2Engine {
    pub store: TurboDetLC,
    pub use_binsearch_lcp: bool,
    pub track_sigma: bool,
    pub lcp_calls: u64,
    pub total_lcp_hops: u64,
    pub mul_calls: u64,
    pub max_reduced_len: FlatLen,
}

impl Default for LohreyDetLCF2Engine {
    fn default() -> Self {
        Self::new(true)
    }
}

impl LohreyDetLCF2Engine {
    pub fn new(track_sigma: bool) -> Self {
        Self::new_with_mode(false, track_sigma)
    }

    pub fn new_with_mode(use_binsearch_lcp: bool, track_sigma: bool) -> Self {
        Self {
            store: TurboDetLC::new(),
            use_binsearch_lcp,
            track_sigma,
            lcp_calls: 0,
            total_lcp_hops: 0,
            mul_calls: 0,
            max_reduced_len: FlatLen::ZERO,
        }
    }

    #[inline(always)]
    pub fn ops(&self) -> u64 {
        self.store.total_ops()
    }

    #[inline(always)]
    pub const fn empty(&self) -> DetLCF2Rope {
        DetLCF2Rope::EMPTY
    }

    #[inline]
    pub fn single(&mut self, lit: u32) -> DetLCF2Rope {
        self.pow_lit_u64(lit, 1)
    }

    #[inline]
    pub fn pow_lit_u64(&mut self, lit: u32, cnt: u64) -> DetLCF2Rope {
        if cnt == 0 {
            return DetLCF2Rope::EMPTY;
        }
        self.pow_lit(lit, FlatLen::from_u64(cnt))
    }

    pub fn pow_lit(&mut self, lit: u32, cnt: FlatLen) -> DetLCF2Rope {
        if cnt.is_zero() {
            return DetLCF2Rope::EMPTY;
        }
        let fwd = self.store.mk_run(lit, cnt);
        let rev_inv = self.store.mk_run(f2_lit_inv(lit), cnt);
        let (sigma, sigma_rev_inv) = if self.track_sigma {
            (
                self.store.mk_run(f2_lit_sigma(lit), cnt),
                self.store.mk_run(f2_lit_sigma(f2_lit_inv(lit)), cnt),
            )
        } else {
            (0, 0)
        };
        if cnt > self.max_reduced_len {
            self.max_reduced_len = cnt;
        }
        DetLCF2Rope {
            fwd,
            rev_inv,
            sigma,
            sigma_rev_inv,
        }
    }

    #[inline(always)]
    pub fn length(&self, r: DetLCF2Rope) -> FlatLen {
        self.store.length(r.fwd)
    }

    #[inline(always)]
    pub const fn rev_inv(&self, r: DetLCF2Rope) -> DetLCF2Rope {
        r.rev_inv()
    }

    #[inline(always)]
    pub const fn sigma(&self, r: DetLCF2Rope) -> DetLCF2Rope {
        debug_assert!(self.track_sigma);
        r.sigma()
    }

    #[inline(always)]
    pub const fn is_trivial(&self, r: DetLCF2Rope) -> bool {
        r.fwd == 0
    }

    #[inline(always)]
    pub const fn eq(&self, a: DetLCF2Rope, b: DetLCF2Rope) -> bool {
        a.fwd == b.fwd
    }

    /// Exact Lohrey free-group multiplication `mul(a, b)`:
    /// finds maximal cancellation length `c = lcp(a.rev_inv, b.fwd)` and splices via fused `cut_concat`!
    pub fn mul(&mut self, a: DetLCF2Rope, b: DetLCF2Rope) -> DetLCF2Rope {
        if a.fwd == 0 {
            return b;
        }
        if b.fwd == 0 {
            return a;
        }
        self.mul_calls += 1;
        self.lcp_calls += 1;
        let c = if self.use_binsearch_lcp {
            self.store.lcp_binsearch(a.rev_inv, b.fwd)
        } else {
            let (lcp, hops) = self.store.lcp_with_hops(a.rev_inv, b.fwd);
            self.total_lcp_hops += hops;
            lcp
        };
        let n_a = self.store.length(a.fwd);
        let n_b = self.store.length(b.fwd);
        let keep_a = n_a.sub_ref(&c);
        let keep_b = n_b.sub_ref(&c);
        let w00 = self.store.cut_concat(a.fwd, keep_a, b.fwd, c);
        let w01 = self.store.cut_concat(b.rev_inv, keep_b, a.rev_inv, c);
        let (w10, w11) = if self.track_sigma {
            (
                self.store.cut_concat(a.sigma, keep_a, b.sigma, c),
                self.store.cut_concat(b.sigma_rev_inv, keep_b, a.sigma_rev_inv, c),
            )
        } else {
            (0, 0)
        };
        let ln = self.store.length(w00);
        if ln > self.max_reduced_len {
            self.max_reduced_len = ln;
        }
        DetLCF2Rope {
            fwd: w00,
            rev_inv: w01,
            sigma: w10,
            sigma_rev_inv: w11,
        }
    }

    /// Exact Nielsen-Schreier image of reflection generator `s_o ∈ W = *_o C_2` inside `F_2 ⋊_σ C_2`:
    /// `φ(s_o) = (a^o · b^{-1} · a^{-o}, 1)` (already freely reduced!).
    pub fn nielsen_atom(&mut self, o: u64) -> DetLCF2Rope {
        if o == 0 {
            return self.single(F2_LIT_BI);
        }
        let ap = self.pow_lit_u64(F2_LIT_A, o);
        let bi = self.single(F2_LIT_BI);
        let am = self.pow_lit_u64(F2_LIT_AI, o);
        let left = self.mul(ap, bi);
        self.mul(left, am)
    }

    /// Exact semidirect reflection conjugation in `F_2 ⋊_σ C_2`:
    /// `(h, 1) · (l, 1) · (h, 1) = (h · σ(l) · h, 1)`!
    pub fn semi_conj(&mut self, h: DetLCF2Rope, l: DetLCF2Rope) -> DetLCF2Rope {
        let sl = self.sigma(l);
        let hl = self.mul(h, sl);
        self.mul(hl, h)
    }
}

/// Top-level `57C` free function: exact Lohrey `DetLC`-backed `F_2` free-group product `mul(a, b)`.
#[inline]
pub fn detlc_f2_mul(
    eng: &mut LohreyDetLCF2Engine,
    a: DetLCF2Rope,
    b: DetLCF2Rope,
) -> DetLCF2Rope {
    eng.mul(a, b)
}

/// Top-level `57C` free function: reduce an arbitrary `F_2` SLP (with optional `Sigma` gates)
/// to canonical freely-reduced `DetLCF2Rope`s with ZERO randomness and ZERO hashing!
pub fn reduce_f2_slp_with_opts(
    gates: &[F2SlpGate],
    use_binsearch_lcp: bool,
    track_sigma: bool,
) -> (LohreyDetLCF2Engine, Vec<DetLCF2Rope>) {
    let mut eng = LohreyDetLCF2Engine::new_with_mode(use_binsearch_lcp, track_sigma);
    let mut vals = Vec::with_capacity(gates.len());
    for &g in gates {
        let v = match g {
            F2SlpGate::Empty => eng.empty(),
            F2SlpGate::Lit(x) => eng.single(x),
            F2SlpGate::Cat(l, r) => detlc_f2_mul(&mut eng, vals[l], vals[r]),
            F2SlpGate::Inv(u) => eng.rev_inv(vals[u]),
            F2SlpGate::Sigma(u) => eng.sigma(vals[u]),
        };
        vals.push(v);
    }
    (eng, vals)
}

/// Top-level `57C` free function: reduce an `F_2` SLP with automatic `track_sigma` detection.
pub fn reduce_f2_slp(gates: &[F2SlpGate]) -> (LohreyDetLCF2Engine, Vec<DetLCF2Rope>) {
    let track_sigma = gates.iter().any(|g| matches!(g, F2SlpGate::Sigma(_)));
    reduce_f2_slp_with_opts(gates, false, track_sigma)
}

/// Top-level `57C` free function: decide `CompWP(F_2)` (`eval(gates) == 1` in `F_2`) deterministically!
pub fn lohrey_comp_wp_f2_trivial(gates: &[F2SlpGate]) -> (bool, FlatLen, LohreyDetLCF2Engine) {
    let (eng, vals) = reduce_f2_slp(gates);
    let last = vals.last().copied().unwrap_or(DetLCF2Rope::EMPTY);
    let triv = eng.is_trivial(last);
    let len = eng.length(last);
    (triv, len, eng)
}

/// Top-level `57C` free function: decide `CompWP(F_2)` equality `eval(gates_a) == eval(gates_b)`
/// in a single shared zero-randomness `LohreyDetLCF2Engine`, verifying BOTH `O(1)` canonical root
/// equality `ra.fwd == rb.fwd` AND `is_trivial(detlc_f2_mul(ra, rb.rev_inv()))`!
pub fn lohrey_comp_wp_f2_equal(
    gates_a: &[F2SlpGate],
    gates_b: &[F2SlpGate],
) -> (bool, LohreyDetLCF2Engine) {
    let track_sigma = gates_a
        .iter()
        .chain(gates_b.iter())
        .any(|g| matches!(g, F2SlpGate::Sigma(_)));
    let mut eng = LohreyDetLCF2Engine::new(track_sigma);
    let eval_in = |eng: &mut LohreyDetLCF2Engine, gates: &[F2SlpGate]| -> DetLCF2Rope {
        let mut vals = Vec::with_capacity(gates.len());
        for &g in gates {
            let v = match g {
                F2SlpGate::Empty => eng.empty(),
                F2SlpGate::Lit(x) => eng.single(x),
                F2SlpGate::Cat(l, r) => detlc_f2_mul(eng, vals[l], vals[r]),
                F2SlpGate::Inv(u) => eng.rev_inv(vals[u]),
                F2SlpGate::Sigma(u) => eng.sigma(vals[u]),
            };
            vals.push(v);
        }
        vals.last().copied().unwrap_or(DetLCF2Rope::EMPTY)
    };
    let ra = eval_in(&mut eng, gates_a);
    let rb = eval_in(&mut eng, gates_b);
    let eq_o1 = eng.eq(ra, rb);
    let prod = detlc_f2_mul(&mut eng, ra, rb.rev_inv());
    let eq_mul = eng.is_trivial(prod);
    debug_assert_eq!(eq_o1, eq_mul, "Lohrey O(1) root equality vs mul-inv mismatch!");
    (eq_o1 && eq_mul, eng)
}

// =============================================================================
// 5B. Sprint 57C Exponential `F_2` SLP Benchmarks (up to `> 2^{208}`)
// =============================================================================

/// Build Thue-Morse SLP `T_k · T_k^{-1}` over `{a, b}` of exact expanded length `2^{k+1}`.
/// When `perturb_mid == true`, flips 1 letter at exact midpoint `2^{k-1}`, giving reduced length `2^k + 2`.
pub fn build_thue_morse_f2_slp(k: usize, perturb_mid: bool) -> (Vec<F2SlpGate>, FlatLen) {
    let mut gates = Vec::with_capacity(3 * k + 6);
    gates.push(F2SlpGate::Lit(F2_LIT_A)); // 0: T_0
    gates.push(F2SlpGate::Lit(F2_LIT_B)); // 1: B_0
    let mut t_idx = Vec::with_capacity(k + 1);
    let mut b_idx = Vec::with_capacity(k + 1);
    t_idx.push(0usize);
    b_idx.push(1usize);
    for i in 1..=k {
        let nt = gates.len();
        gates.push(F2SlpGate::Cat(t_idx[i - 1], b_idx[i - 1]));
        let nb = gates.len();
        gates.push(F2SlpGate::Cat(b_idx[i - 1], t_idx[i - 1]));
        t_idx.push(nt);
        b_idx.push(nb);
    }
    let exp_len = FlatLen::pow2((k + 1) as u32);
    if !perturb_mid {
        let inv_tk = gates.len();
        gates.push(F2SlpGate::Inv(t_idx[k]));
        gates.push(F2SlpGate::Cat(t_idx[k], inv_tk));
    } else {
        let mut bp = 0usize; // B'_0 = a (flipped from b = B_0)
        for j in 1..k {
            let nxt = gates.len();
            gates.push(F2SlpGate::Cat(bp, t_idx[j - 1]));
            bp = nxt;
        }
        let t_prime = gates.len();
        gates.push(F2SlpGate::Cat(t_idx[k - 1], bp));
        let inv_tk = gates.len();
        gates.push(F2SlpGate::Inv(t_idx[k]));
        gates.push(F2SlpGate::Cat(t_prime, inv_tk));
    }
    (gates, exp_len)
}

/// Build Sturmian Fibonacci SLP `F_n · (F_{n-2}^{-1} · F_{n-1}^{-1})` (misaligned cancellation!).
/// For `n = 300`, expanded length `2 · Fib(300) > 4.4 × 10^{62} > 2^{208}`!
/// When `perturb_mid == true`, flips 1 letter at position `Fib(n-1)`, giving reduced length `2 · Fib(n-1) + 2`.
pub fn build_fib_f2_slp(n: usize, perturb_mid: bool) -> (Vec<F2SlpGate>, FlatLen) {
    assert!(n >= 4);
    let mut gates = Vec::with_capacity(2 * n + 8);
    gates.push(F2SlpGate::Lit(F2_LIT_A)); // 0: F_0
    gates.push(F2SlpGate::Lit(F2_LIT_B)); // 1: F_1
    let mut fib_idx = Vec::with_capacity(n + 1);
    let mut flens = Vec::with_capacity(n + 1);
    fib_idx.push(0usize);
    fib_idx.push(1usize);
    flens.push(FlatLen::ONE);
    flens.push(FlatLen::ONE);
    for i in 2..=n {
        let idx = gates.len();
        gates.push(F2SlpGate::Cat(fib_idx[i - 1], fib_idx[i - 2]));
        fib_idx.push(idx);
        let nl = flens[i - 1].add_ref(&flens[i - 2]);
        flens.push(nl);
    }
    let exp_len = flens[n].add_ref(&flens[n]);
    if !perturb_mid {
        let inv_a = gates.len();
        gates.push(F2SlpGate::Inv(fib_idx[n - 2]));
        let inv_b = gates.len();
        gates.push(F2SlpGate::Inv(fib_idx[n - 1]));
        let rhs = gates.len();
        gates.push(F2SlpGate::Cat(inv_a, inv_b));
        gates.push(F2SlpGate::Cat(fib_idx[n], rhs));
    } else {
        let mut fp = gates.len();
        gates.push(F2SlpGate::Cat(0, 0)); // F'_2 = a·a vs F_2 = b·a
        for j in 3..(n - 1) {
            let nxt = gates.len();
            gates.push(F2SlpGate::Cat(fp, fib_idx[j - 2]));
            fp = nxt;
        }
        let f_prime = gates.len();
        gates.push(F2SlpGate::Cat(fib_idx[n - 1], fp));
        let inv_fn = gates.len();
        gates.push(F2SlpGate::Inv(fib_idx[n]));
        gates.push(F2SlpGate::Cat(f_prime, inv_fn));
    }
    (gates, exp_len)
}

/// Build deep nested commutator SLP `[W_d, b] · [b, W_d]` (`= 1` if `!perturb`, `!= 1` if `perturb`).
/// For `depth = 100`, expanded length `> 2^{103}`!
pub fn build_nested_comm_f2_slp(depth: usize, perturb: bool) -> (Vec<F2SlpGate>, FlatLen) {
    let mut gates = Vec::with_capacity(3 * depth + 16);
    gates.push(F2SlpGate::Lit(F2_LIT_A)); // 0
    gates.push(F2SlpGate::Lit(F2_LIT_B)); // 1
    let mut w = 0usize;
    let mut wlen = FlatLen::ONE;
    let two = FlatLen::from_u64(2);
    for i in 0..depth {
        let sep1 = if (i & 1) == 0 { 0usize } else { 1usize };
        let sep2 = 1 - sep1;
        let g1 = gates.len();
        gates.push(F2SlpGate::Cat(w, sep1));
        let g2 = gates.len();
        gates.push(F2SlpGate::Cat(g1, w));
        let g3 = gates.len();
        gates.push(F2SlpGate::Cat(g2, sep2));
        w = g3;
        wlen = wlen.add_ref(&wlen).add_ref(&two);
    }
    let wi = gates.len();
    gates.push(F2SlpGate::Inv(w));
    let bi = gates.len();
    gates.push(F2SlpGate::Inv(1));
    let c1 = gates.len();
    gates.push(F2SlpGate::Cat(w, 1));
    let c2 = gates.len();
    gates.push(F2SlpGate::Cat(c1, wi));
    let comm_wb = gates.len();
    gates.push(F2SlpGate::Cat(c2, bi));

    let four_w = wlen.add_ref(&wlen).add_ref(&wlen).add_ref(&wlen);
    if !perturb {
        let d1 = gates.len();
        gates.push(F2SlpGate::Cat(1, w));
        let d2 = gates.len();
        gates.push(F2SlpGate::Cat(d1, bi));
        let comm_bw = gates.len();
        gates.push(F2SlpGate::Cat(d2, wi));
        gates.push(F2SlpGate::Cat(comm_wb, comm_bw));
        (gates, four_w.add_ref(&FlatLen::from_u64(4)))
    } else {
        let d1 = gates.len();
        gates.push(F2SlpGate::Cat(1, w));
        let d1p = gates.len();
        gates.push(F2SlpGate::Cat(d1, 0));
        let d2 = gates.len();
        gates.push(F2SlpGate::Cat(d1p, bi));
        let comm_bw_p = gates.len();
        gates.push(F2SlpGate::Cat(d2, wi));
        gates.push(F2SlpGate::Cat(comm_wb, comm_bw_p));
        (gates, four_w.add_ref(&FlatLen::from_u64(5)))
    }
}

/// Build multi-stage interior cancellation ladder (`U_{i+1} = U_i · V_i · V_i^{-1} · U_i · b`,
/// `V_{i+1} = V_i · U_i · U_i^{-1} · V_i · a`, final query `U_k · U_k^{-1}` or `U_k · a · U_k^{-1}`).
pub fn build_deep_cancel_ladder_slp(k: usize, perturb_pos: bool) -> (Vec<F2SlpGate>, FlatLen) {
    let mut gates = Vec::with_capacity(10 * k + 8);
    gates.push(F2SlpGate::Lit(F2_LIT_A)); // 0
    gates.push(F2SlpGate::Lit(F2_LIT_B)); // 1
    let mut u = 0usize;
    let mut v = 1usize;
    let mut ulen = FlatLen::ONE;
    let mut vlen = FlatLen::ONE;
    for _ in 0..k {
        let vi = gates.len();
        gates.push(F2SlpGate::Inv(v));
        let ui = gates.len();
        gates.push(F2SlpGate::Inv(u));
        let a1 = gates.len();
        gates.push(F2SlpGate::Cat(u, v));
        let a2 = gates.len();
        gates.push(F2SlpGate::Cat(vi, u));
        let a3 = gates.len();
        gates.push(F2SlpGate::Cat(a1, a2));
        let nu = gates.len();
        gates.push(F2SlpGate::Cat(a3, 1));

        let b1 = gates.len();
        gates.push(F2SlpGate::Cat(v, u));
        let b2 = gates.len();
        gates.push(F2SlpGate::Cat(ui, v));
        let b3 = gates.len();
        gates.push(F2SlpGate::Cat(b1, b2));
        let nv = gates.len();
        gates.push(F2SlpGate::Cat(b3, 0));

        u = nu;
        v = nv;
        let next_len = ulen
            .add_ref(&ulen)
            .add_ref(&vlen)
            .add_ref(&vlen)
            .add_ref(&FlatLen::ONE);
        ulen = next_len;
        vlen = next_len;
    }
    let ui_fin = gates.len();
    gates.push(F2SlpGate::Inv(u));
    let two_u = ulen.add_ref(&ulen);
    if !perturb_pos {
        gates.push(F2SlpGate::Cat(u, ui_fin));
        (gates, two_u)
    } else {
        let mid_p = gates.len();
        gates.push(F2SlpGate::Cat(u, 0));
        gates.push(F2SlpGate::Cat(mid_p, ui_fin));
        (gates, two_u.add_ref(&FlatLen::ONE))
    }
}

// =============================================================================
// 5C. Online Closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2` Lohrey Audit Tracker
// =============================================================================

/// High-bit tag distinguishing a conjugated `OnlineLohreyReflTracker` rope handle inside
/// `L0BkSlot.w[6..8]` (`u64`) from `SL2_UNKNOWN` (`0`) and `SL2_ID` (unconjugated origin atom).
pub const LOHREY_KEY_TAG: u64 = 1u64 << 63;

/// Exact online zero-randomness Lohrey `CompWP(F_2)` reflection-key tracker for live
/// closed-UTLC `IN4INHwMachine` reductions (`W = *_o C_2 ↪ F_2 ⋊_σ C_2`, `57C`/`58C`)!
///
/// Activated ONLY when `V08Config::audit_lohrey_w == true` (ZERO overhead on default `v087_sound()`!).
pub struct OnlineLohreyReflTracker {
    pub eng: LohreyDetLCF2Engine,
    origin_atom: BTreeMap<u32, DetLCF2Rope>,
    next_rank: u64,
    ropes: Vec<DetLCF2Rope>,
    pub pn_queries: u64,
    pub comm_conjs: u64,
    pub slp_gates: u64,
    pub mismatches: u64,
    pub o1_eq_mismatches: u64,
    pub mul_inv_mismatches: u64,
    pub binsearch_checks: u64,
    pub binsearch_mismatches: u64,
    pub verify_mul_inv: bool,
    pub max_binsearch_checks: u64,
}

impl Default for OnlineLohreyReflTracker {
    fn default() -> Self {
        Self::new()
    }
}

impl OnlineLohreyReflTracker {
    pub fn new() -> Self {
        Self {
            eng: LohreyDetLCF2Engine::new(true),
            origin_atom: BTreeMap::new(),
            next_rank: 0,
            ropes: Vec::new(),
            pn_queries: 0,
            comm_conjs: 0,
            slp_gates: 0,
            mismatches: 0,
            o1_eq_mismatches: 0,
            mul_inv_mismatches: 0,
            binsearch_checks: 0,
            binsearch_mismatches: 0,
            verify_mul_inv: true,
            max_binsearch_checks: 8,
        }
    }

    pub fn reset(&mut self) {
        self.eng = LohreyDetLCF2Engine::new(true);
        self.origin_atom.clear();
        self.next_rank = 0;
        self.ropes.clear();
        self.pn_queries = 0;
        self.comm_conjs = 0;
        self.slp_gates = 0;
        self.mismatches = 0;
        self.o1_eq_mismatches = 0;
        self.mul_inv_mismatches = 0;
        self.binsearch_checks = 0;
        self.binsearch_mismatches = 0;
    }

    fn atom_for_origin(&mut self, orig_id: u32) -> DetLCF2Rope {
        if let Some(&r) = self.origin_atom.get(&orig_id) {
            return r;
        }
        let rank = self.next_rank;
        self.next_rank += 1;
        let r = self.eng.nielsen_atom(rank);
        let bits = (u64::BITS - (rank + 1).leading_zeros()).max(1) as u64;
        self.slp_gates += 2 * bits + 3;
        self.origin_atom.insert(orig_id, r);
        r
    }

    #[inline]
    pub fn resolve_key(&mut self, orig_id: u32, key: u64) -> Option<DetLCF2Rope> {
        if key == 0 || orig_id == 0 {
            return None;
        }
        if (key & LOHREY_KEY_TAG) != 0 {
            let idx = (key & !LOHREY_KEY_TAG) as usize;
            self.ropes.get(idx).copied()
        } else {
            // Unconjugated origin key (`SL2_ID`): exact Nielsen atom `a^r · b^{-1} · a^{-r}`!
            Some(self.atom_for_origin(orig_id))
        }
    }

    fn intern_handle(&mut self, r: DetLCF2Rope) -> u64 {
        let idx = self.ropes.len() as u64;
        self.ropes.push(r);
        LOHREY_KEY_TAG | idx
    }

    /// Audit a live `DupPos >< DupNeg` (`PN`) query against the exact Lohrey `W = *_o C_2` verdict.
    /// Checks BOTH `O(1)` canonical root equality `ra.fwd == rb.fwd` AND `is_trivial(mul(ra, rb^{-1}))`,
    /// plus spot-checks `lcp_binsearch == lcp_with_hops`!
    pub fn audit_pn_query(
        &mut self,
        a_orig: u32,
        a_key: u64,
        b_orig: u32,
        b_key: u64,
        true_is_ann: bool,
    ) {
        let (Some(ra), Some(rb)) = (
            self.resolve_key(a_orig, a_key),
            self.resolve_key(b_orig, b_key),
        ) else {
            self.mismatches += 1;
            return;
        };
        self.pn_queries += 1;
        let eq_o1 = self.eng.eq(ra, rb);
        if eq_o1 != true_is_ann {
            self.o1_eq_mismatches += 1;
            self.mismatches += 1;
        }
        if self.verify_mul_inv {
            let prod = detlc_f2_mul(&mut self.eng, ra, rb.rev_inv());
            let eq_mul = self.eng.is_trivial(prod);
            if eq_mul != true_is_ann {
                self.mul_inv_mismatches += 1;
                self.mismatches += 1;
            }
            if self.binsearch_checks < self.max_binsearch_checks && ra.fwd != 0 && rb.fwd != 0 {
                self.binsearch_checks += 1;
                let (c_td, _) = self.eng.store.lcp_with_hops(ra.rev_inv, rb.rev_inv);
                let c_bs = self.eng.store.lcp_binsearch(ra.rev_inv, rb.rev_inv);
                if c_td != c_bs {
                    self.binsearch_mismatches += 1;
                    self.mismatches += 1;
                }
            }
        }
    }

    /// Compute the 4 child Lohrey key handles `(c0_k, c1_k, f0_k, f1_k)` after `COMM(a, b, ord)`:
    /// - `ord > 0` (`a = DupPos` HIGH, `b = DupNeg` LOW): `(b_key, semi_conj(a, b), a_key, a_key)`
    /// - `ord < 0` (`b = DupNeg` HIGH, `a = DupPos` LOW): `(b_key, b_key, a_key, semi_conj(b, a))`
    pub fn comm_children(
        &mut self,
        a_orig: u32,
        a_key: u64,
        b_orig: u32,
        b_key: u64,
        ord: i8,
    ) -> (u64, u64, u64, u64) {
        if ord == 0 {
            self.mismatches += 1;
            return (0, 0, 0, 0);
        }
        let (Some(ra), Some(rb)) = (
            self.resolve_key(a_orig, a_key),
            self.resolve_key(b_orig, b_key),
        ) else {
            self.mismatches += 1;
            return (0, 0, 0, 0);
        };
        self.comm_conjs += 1;
        self.slp_gates += 4;
        if ord > 0 {
            let conj = self.eng.semi_conj(ra, rb);
            let ck = self.intern_handle(conj);
            (b_key, ck, a_key, a_key)
        } else {
            let conj = self.eng.semi_conj(rb, ra);
            let ck = self.intern_handle(conj);
            (b_key, b_key, a_key, ck)
        }
    }
}


// =============================================================================
// 6. Sprint 60C / 61F: Executable Safe-Rust `DetLCBitDyadic` Engine,
//    `DetLCBitPiece` (Unmerged & Adjacent-Interval-Merged), `RleStackEvaluator`,
//    Abstract `F`-SLPs, & Dual-Mode `BF`/`NB` `DetLCBitOpNet` (`60C`/`60D`!)
// =============================================================================

/// Exact canonical point in Thompson's group $F$ dyadic action (`60C` `DetLCBitDyadic`):
/// - `(slot, 0)` represents integer `slot + 1` (trailing-1-padded `slot + 0.111...`), so `(0, 0) == 1`.
/// - `(slot, frac)` with `frac != 0` (`last_sym(frac) == 0`, length `m`) represents
///   `slot + sum_{i=0}^{m-1} b_i * 2^{-(i+1)} + 2^{-m}`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct DetLCBitPoint {
    pub slot: u64,
    pub frac: u32,
}

impl DetLCBitPoint {
    pub const ONE: Self = Self { slot: 0, frac: 0 };
}

/// Exact zero-randomness, zero-hashing multi-level `DetLC` bitstring store over `{0, 1}`
/// with all 6 Thompson-$F$ generators, power-run skips, and `O(1)` `compare_to_one`!
pub struct DetLCBitStore {
    pub td: TurboDetLC,
}

impl Default for DetLCBitStore {
    fn default() -> Self {
        Self::new()
    }
}

impl DetLCBitStore {
    pub fn new() -> Self {
        Self {
            td: TurboDetLC::new(),
        }
    }

    #[inline(always)]
    pub fn ops(&self) -> u64 {
        self.td.total_ops()
    }

    #[inline(always)]
    pub fn node_count(&self) -> usize {
        self.td.node_count()
    }

    #[inline(always)]
    pub fn max_level(&self) -> i32 {
        self.td.max_level()
    }

    #[inline(always)]
    pub fn frac_len(&self, frac: u32) -> FlatLen {
        self.td.length(frac)
    }

    #[inline(always)]
    pub fn is_canonical_bit_rope(&self, frac: u32) -> bool {
        self.td.is_canonical_bit_rope(frac)
    }

    #[inline(always)]
    pub fn dag_size(&mut self, frac: u32) -> usize {
        self.td.dag_size(frac)
    }

    /// `O(1)` exact `TopSign` comparison against `1 = (0, 0)`!
    #[inline(always)]
    pub fn compare_to_one(&self, pt: DetLCBitPoint) -> Ordering {
        if pt.slot > 0 {
            Ordering::Greater
        } else if pt.frac == 0 {
            Ordering::Equal
        } else {
            Ordering::Less
        }
    }

    /// Exact dyadic ordering between any two canonical `DetLCBitPoint`s (`0.u111... < 0.v111...`).
    pub fn cmp_points(&mut self, a: DetLCBitPoint, b: DetLCBitPoint) -> Ordering {
        match a.slot.cmp(&b.slot) {
            Ordering::Equal => {}
            ord => return ord,
        }
        if a.frac == b.frac {
            return Ordering::Equal;
        }
        if a.frac == 0 {
            return Ordering::Greater;
        }
        if b.frac == 0 {
            return Ordering::Less;
        }
        let (ord_lex, lcp, _) = self.td.cmp_lex_with_hops(a.frac, b.frac);
        let la = self.td.length(a.frac);
        let lb = self.td.length(b.frac);
        if lcp < la && lcp < lb {
            // Differ at a real bit before either ends -> standard bit order (`0 < 1`).
            ord_lex
        } else if lcp == la {
            // `a` ended with implicit `111...`, while canonical `b` has trailing `0` -> `a > b`!
            Ordering::Greater
        } else {
            // `b` ended with implicit `111...`, while canonical `a` has trailing `0` -> `a < b`!
            Ordering::Less
        }
    }

    /// Construct exact `DetLCBitPoint` from dyadic rational `num / 2^exp2` (`num >= 1`).
    pub fn from_dyadic(&mut self, mut num: u64, mut exp2: u32) -> DetLCBitPoint {
        assert!(num >= 1, "DetLCBitPoint represents strictly positive dyadics");
        while exp2 > 0 && (num & 1) == 0 {
            num >>= 1;
            exp2 -= 1;
        }
        if exp2 == 0 {
            return DetLCBitPoint {
                slot: num - 1,
                frac: 0,
            };
        }
        let denom = 1u64 << exp2;
        let slot = num / denom;
        let rem = num % denom; // odd, 1 <= rem < denom
        // rem / 2^exp2 = 0.b_0...b_{exp2-2} 0 111... where (rem - 1) has `exp2` bits ending in `0`!
        let prefix_val = rem - 1;
        let mut bits = Vec::with_capacity(exp2 as usize);
        for shift in (0..exp2).rev() {
            bits.push(((prefix_val >> shift) & 1) as u32);
        }
        debug_assert_eq!(*bits.last().unwrap(), 0);
        let frac = self.td.from_seq_scratch(&bits);
        DetLCBitPoint { slot, frac }
    }

    /// Convert small `DetLCBitPoint` (`|frac| <= 56`) to reduced `(num, exp2)` meaning `num / 2^exp2`.
    pub fn to_dyadic_u64(&self, pt: DetLCBitPoint) -> Option<(u64, u32)> {
        if pt.frac == 0 {
            return Some((pt.slot.checked_add(1)?, 0));
        }
        let fl = self.td.length(pt.frac);
        if !fl.fits_u64() || fl.as_u64() > 56 {
            return None;
        }
        let bits = self.td.to_vec(pt.frac);
        let m = bits.len() as u32;
        let mut acc: u64 = 0;
        for b in bits {
            acc = (acc << 1) | (b as u64);
        }
        let mut num = pt.slot.checked_shl(m)?.checked_add(acc)?.checked_add(1)?;
        let mut exp2 = m;
        while exp2 > 0 && (num & 1) == 0 {
            num >>= 1;
            exp2 -= 1;
        }
        Some((num, exp2))
    }

    /// Construct canonical `DetLCBitPoint` from RLE run list `[(bit, count)]`.
    pub fn from_rle(&mut self, slot: u64, runs: &[(bool, u64)]) -> DetLCBitPoint {
        let mut cur = 0u32;
        for &(bit, cnt) in runs {
            if cnt > 0 {
                let r = self.td.mk_run_u64(if bit { 1 } else { 0 }, cnt);
                cur = self.td.concat(cur, r);
            }
        }
        DetLCBitPoint { slot, frac: cur }
    }

    /// Expand small `DetLCBitPoint` (`|frac| <= 250_000`) back to RLE runs for exact cross-checking.
    pub fn to_rle(&self, pt: DetLCBitPoint) -> (u64, Vec<(bool, u64)>) {
        if pt.frac == 0 {
            return (pt.slot, Vec::new());
        }
        let seq = self.td.to_vec(pt.frac);
        let mut runs = Vec::new();
        let mut i = 0usize;
        let n = seq.len();
        while i < n {
            let s = seq[i];
            let mut j = i + 1;
            while j < n && seq[j] == s {
                j += 1;
            }
            runs.push((s != 0, (j - i) as u64));
            i = j;
        }
        (pt.slot, runs)
    }

    // --- All 6 Thompson-$F$ Generators with Power-Run Skips (`M` Arbitrary) ---

    /// Generator `x_0^M` (`paXInv^M`, raises `[0,1]` by `2^M` and shifts `[1, ∞)` by `+M`).
    pub fn x0_pow(&mut self, pt: DetLCBitPoint, m: u64) -> DetLCBitPoint {
        if m == 0 {
            return pt;
        }
        if pt.slot > 0 {
            return DetLCBitPoint {
                slot: pt.slot + m,
                frac: pt.frac,
            };
        }
        if pt.frac == 0 {
            return DetLCBitPoint { slot: m, frac: 0 };
        }
        let fs = self.td.first_sym(pt.frac);
        let fc = self.td.first_cnt(pt.frac);
        let m_fl = FlatLen::from_u64(m);
        if fs == 0 {
            if m_fl <= fc {
                let f = self.td.suffix(pt.frac, m_fl);
                return DetLCBitPoint { slot: 0, frac: f };
            }
            let fc_u = fc.as_u64();
            let rem = m - fc_u;
            if fc == self.td.length(pt.frac) {
                return DetLCBitPoint { slot: rem, frac: 0 };
            }
            // Bit at index `fc` is guaranteed `1`!
            let f = self.td.suffix(pt.frac, fc.add_ref(&FlatLen::ONE));
            return DetLCBitPoint { slot: rem, frac: f };
        }
        let f = self.td.suffix(pt.frac, FlatLen::ONE);
        DetLCBitPoint { slot: m, frac: f }
    }

    /// Generator `X_0^M` (`paX^M`, halves `[0,2]` and shifts `[2, ∞)` by `-M`).
    pub fn cap_x0_pow(&mut self, pt: DetLCBitPoint, m: u64) -> DetLCBitPoint {
        if m == 0 {
            return pt;
        }
        if pt.slot >= m + 1 {
            return DetLCBitPoint {
                slot: pt.slot - m,
                frac: pt.frac,
            };
        }
        if pt.slot >= 1 {
            let rem = m - (pt.slot - 1);
            let r1 = if pt.frac == 0 {
                0
            } else {
                let one1 = self.td.mk_run_u64(1, 1);
                self.td.concat(one1, pt.frac)
            };
            let r2 = if rem <= 1 {
                r1
            } else {
                let z = self.td.mk_run_u64(0, rem - 1);
                self.td.concat(z, r1)
            };
            return DetLCBitPoint { slot: 0, frac: r2 };
        }
        let z = self.td.mk_run_u64(0, m);
        let f = self.td.concat(z, pt.frac);
        DetLCBitPoint { slot: 0, frac: f }
    }

    /// Generator `x_1^M` (`lift(x_0)^M`).
    pub fn x1_pow(&mut self, pt: DetLCBitPoint, m: u64) -> DetLCBitPoint {
        if pt.slot == 0 || m == 0 {
            return pt;
        }
        let r = self.x0_pow(
            DetLCBitPoint {
                slot: pt.slot - 1,
                frac: pt.frac,
            },
            m,
        );
        DetLCBitPoint {
            slot: r.slot + 1,
            frac: r.frac,
        }
    }

    /// Generator `X_1^M` (`lift(X_0)^M`).
    pub fn cap_x1_pow(&mut self, pt: DetLCBitPoint, m: u64) -> DetLCBitPoint {
        if pt.slot == 0 || m == 0 {
            return pt;
        }
        let r = self.cap_x0_pow(
            DetLCBitPoint {
                slot: pt.slot - 1,
                frac: pt.frac,
            },
            m,
        );
        DetLCBitPoint {
            slot: r.slot + 1,
            frac: r.frac,
        }
    }

    /// Generator `F_c^M` (conjugator bump on `(0, 1)`, identity on `[1, ∞)`).
    pub fn fc_pow(&mut self, pt: DetLCBitPoint, m: u64) -> DetLCBitPoint {
        if m == 0 || pt.slot > 0 || pt.frac == 0 {
            return pt;
        }
        let fs = self.td.first_sym(pt.frac);
        let fc = self.td.first_cnt(pt.frac);
        if fs == 0 {
            let z = self.td.mk_run_u64(0, m);
            let f = self.td.concat(z, pt.frac);
            return DetLCBitPoint { slot: 0, frac: f };
        }
        let fc_m1 = fc.sub_ref(&FlatLen::ONE);
        let m_fl = FlatLen::from_u64(m);
        if m_fl <= fc_m1 {
            let f = self.td.suffix(pt.frac, m_fl);
            return DetLCBitPoint { slot: 0, frac: f };
        }
        let rem = m - fc_m1.as_u64(); // >= 1
        let tail = self.td.suffix(pt.frac, fc.add_ref(&FlatLen::ONE));
        let r1 = if tail == 0 {
            0
        } else {
            let one1 = self.td.mk_run_u64(1, 1);
            self.td.concat(one1, tail)
        };
        let z = self.td.mk_run_u64(0, rem);
        let f = self.td.concat(z, r1);
        DetLCBitPoint { slot: 0, frac: f }
    }

    /// Generator `F_c^{-M}` (inverse conjugator bump on `(0, 1)`, identity on `[1, ∞)`).
    pub fn fc_inv_pow(&mut self, pt: DetLCBitPoint, m: u64) -> DetLCBitPoint {
        if m == 0 || pt.slot > 0 || pt.frac == 0 {
            return pt;
        }
        let fs = self.td.first_sym(pt.frac);
        let fc = self.td.first_cnt(pt.frac);
        if fs == 1 {
            let o = self.td.mk_run_u64(1, m);
            let f = self.td.concat(o, pt.frac);
            return DetLCBitPoint { slot: 0, frac: f };
        }
        let fc_m1 = fc.sub_ref(&FlatLen::ONE);
        let m_fl = FlatLen::from_u64(m);
        if m_fl <= fc_m1 {
            let f = self.td.suffix(pt.frac, m_fl);
            return DetLCBitPoint { slot: 0, frac: f };
        }
        let rem = m - fc_m1.as_u64(); // >= 1
        let o = self.td.mk_run_u64(1, rem);
        if fc == self.td.length(pt.frac) {
            let z1 = self.td.mk_run_u64(0, 1);
            let f = self.td.concat(o, z1);
            return DetLCBitPoint { slot: 0, frac: f };
        }
        let tail = self.td.suffix(pt.frac, fc.add_ref(&FlatLen::ONE));
        let z1 = self.td.mk_run_u64(0, 1);
        let r1 = self.td.concat(z1, tail);
        let f = self.td.concat(o, r1);
        DetLCBitPoint { slot: 0, frac: f }
    }
}

/// Compressed Thompson-$F$ wire DAG node (`60C` `words` format, signed IDs `k < 0` = inverse!).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum WireOp {
    Id,
    /// `X_0` (`paX`); inverse `-1` is `x_0` (`paXInv`).
    X,
    /// `x_0^k` (`paShift k`).
    Raise0(u64),
    /// `lift(u)` (`paLift u`, acts as identity on `[0, 1]` and shifted `u` on `[1, ∞)`).
    Lift(i32),
    /// `u ; v` (`paComp u v`: apply `u` first, then `v`).
    Cat(i32, i32),
    /// `bridge(u, b)`: if `b` then `X_0 ; u`, else `lift(u) ; X_0`.
    Bridge(i32, bool),
}

/// Deterministic deduplicated `WireDag` (`BTreeMap`, zero hashing, zero randomness!).
#[derive(Clone, Debug)]
pub struct WireDag {
    pub ops: Vec<WireOp>,
    intern: BTreeMap<WireOp, i32>,
}

impl Default for WireDag {
    fn default() -> Self {
        Self::new()
    }
}

impl WireDag {
    pub const ID: i32 = 0;
    pub const X: i32 = 1;
    pub const X_INV: i32 = -1;

    pub fn new() -> Self {
        let mut intern = BTreeMap::new();
        intern.insert(WireOp::Id, 0);
        intern.insert(WireOp::X, 1);
        Self {
            ops: vec![WireOp::Id, WireOp::X],
            intern,
        }
    }

    pub fn intern_op(&mut self, op: WireOp) -> i32 {
        if let Some(&id) = self.intern.get(&op) {
            return id;
        }
        let id = self.ops.len() as i32;
        self.ops.push(op);
        self.intern.insert(op, id);
        id
    }

    #[inline(always)]
    pub fn inv(u: i32) -> i32 {
        -u
    }

    pub fn raise0(&mut self, k: u64) -> i32 {
        if k == 0 {
            0
        } else if k == 1 {
            Self::X_INV
        } else {
            self.intern_op(WireOp::Raise0(k))
        }
    }

    pub fn lift(&mut self, u: i32) -> i32 {
        if u == 0 {
            0
        } else if u < 0 {
            -self.intern_op(WireOp::Lift(-u))
        } else {
            self.intern_op(WireOp::Lift(u))
        }
    }

    pub fn cat(&mut self, u: i32, v: i32) -> i32 {
        if u == 0 {
            return v;
        }
        if v == 0 {
            return u;
        }
        if u == -v {
            return 0;
        }
        // Basic associative/cancellation simplification (100% sound in Thompson's F!)
        if u > 0 {
            if let WireOp::Cat(a, b) = self.ops[u as usize] {
                if b == -v {
                    return a;
                }
            }
        } else if let WireOp::Cat(a, b) = self.ops[(-u) as usize] {
            if -a == -v {
                return -b;
            }
        }
        if v > 0 {
            if let WireOp::Cat(a, b) = self.ops[v as usize] {
                if u == -a {
                    return b;
                }
            }
        } else if let WireOp::Cat(a, b) = self.ops[(-v) as usize] {
            if u == b {
                return -a;
            }
        }
        self.intern_op(WireOp::Cat(u, v))
    }

    pub fn bridge(&mut self, u: i32, bit: bool) -> i32 {
        if u == 0 {
            return Self::X;
        }
        self.intern_op(WireOp::Bridge(u, bit))
    }
}

/// Canonical piecewise-linear dyadic map piece for `DetLCBitPieceEvaluator`:
/// generalizes `60C`'s `Ray(min_slot, shift)` to contiguous `SlotRange { lo_slot, hi_slot, shift }`
/// (`hi_slot == u64::MAX` for infinite rays!) to support exact **adjacent-interval merging**!
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum DetLCBitPiece {
    SlotRange {
        lo_slot: u64,
        hi_slot: u64,
        shift: i64,
    },
    Cell {
        s1: u64,
        p1: u32,
        s2: u64,
        p2: u32,
    },
}

impl DetLCBitPiece {
    #[inline(always)]
    pub const fn ray(min_slot: u64, shift: i64) -> Self {
        Self::SlotRange {
            lo_slot: min_slot,
            hi_slot: u64::MAX,
            shift,
        }
    }

    #[inline(always)]
    pub const fn id_all() -> Self {
        Self::ray(0, 0)
    }

    #[inline(always)]
    pub fn normalize(self, merge_intervals: bool) -> Self {
        if merge_intervals {
            if let Self::Cell { s1, p1: 0, s2, p2: 0 } = self {
                return Self::SlotRange {
                    lo_slot: s1,
                    hi_slot: s1,
                    shift: (s2 as i128 - s1 as i128) as i64,
                };
            }
        }
        self
    }

    #[inline(always)]
    pub fn lift(self, merge_intervals: bool) -> Self {
        match self {
            Self::SlotRange {
                lo_slot,
                hi_slot,
                shift,
            } => Self::SlotRange {
                lo_slot: lo_slot.saturating_add(1),
                hi_slot: if hi_slot == u64::MAX {
                    u64::MAX
                } else {
                    hi_slot.saturating_add(1)
                },
                shift,
            },
            Self::Cell { s1, p1, s2, p2 } => Self::Cell {
                s1: s1 + 1,
                p1,
                s2: s2 + 1,
                p2,
            }
            .normalize(merge_intervals),
        }
    }
}

pub fn apply_detlc_piece(
    st: &mut DetLCBitStore,
    pc: DetLCBitPiece,
    pt: DetLCBitPoint,
) -> Option<DetLCBitPoint> {
    match pc {
        DetLCBitPiece::SlotRange {
            lo_slot,
            hi_slot,
            shift,
        } => {
            if pt.slot >= lo_slot && pt.slot <= hi_slot {
                let ns = (pt.slot as i128 + shift as i128) as u64;
                Some(DetLCBitPoint {
                    slot: ns,
                    frac: pt.frac,
                })
            } else {
                None
            }
        }
        DetLCBitPiece::Cell { s1, p1, s2, p2 } => {
            if pt.slot != s1 {
                return None;
            }
            let tail = st.td.strip_prefix_padded(pt.frac, p1)?;
            let raw = st.td.concat(p2, tail);
            let clean = st.td.strip_trailing_ones(raw);
            Some(DetLCBitPoint {
                slot: s2,
                frac: clean,
            })
        }
    }
}

pub fn comp_detlc_pieces(
    st: &mut DetLCBitStore,
    pu: DetLCBitPiece,
    pv: DetLCBitPiece,
    merge_intervals: bool,
) -> DetLCBitPiece {
    let raw = match (pu, pv) {
        (
            DetLCBitPiece::SlotRange {
                lo_slot: lo1,
                hi_slot: hi1,
                shift: a1,
            },
            DetLCBitPiece::SlotRange {
                lo_slot: lo2,
                hi_slot: hi2,
                shift: a2,
            },
        ) => {
            let lo = (lo1 as i128).max(lo2 as i128 - a1 as i128).max(0) as u64;
            let hi = if hi2 == u64::MAX {
                hi1
            } else {
                let h2s = (hi2 as i128 - a1 as i128).max(0) as u64;
                hi1.min(h2s)
            };
            debug_assert!(lo <= hi);
            DetLCBitPiece::SlotRange {
                lo_slot: lo,
                hi_slot: hi,
                shift: a1 + a2,
            }
        }
        (
            DetLCBitPiece::SlotRange { shift: a1, .. },
            DetLCBitPiece::Cell {
                s1: s2,
                p1: q1,
                s2: s3,
                p2: q2,
            },
        ) => DetLCBitPiece::Cell {
            s1: (s2 as i128 - a1 as i128) as u64,
            p1: q1,
            s2: s3,
            p2: q2,
        },
        (
            DetLCBitPiece::Cell { s1, p1, s2, p2 },
            DetLCBitPiece::SlotRange { shift: a2, .. },
        ) => DetLCBitPiece::Cell {
            s1,
            p1,
            s2: (s2 as i128 + a2 as i128) as u64,
            p2,
        },
        (
            DetLCBitPiece::Cell { s1, p1, s2, p2 },
            DetLCBitPiece::Cell {
                s1: s2b,
                p1: q1,
                s2: s3,
                p2: q2,
            },
        ) => {
            debug_assert_eq!(s2, s2b);
            let (lcp, _) = st.td.lcp_with_hops(p2, q1);
            let lp2 = st.td.length(p2);
            let lq1 = st.td.length(q1);
            if lcp == lq1 {
                let rem = st.td.suffix(p2, lq1);
                let nq2 = st.td.concat(q2, rem);
                DetLCBitPiece::Cell {
                    s1,
                    p1,
                    s2: s3,
                    p2: nq2,
                }
            } else {
                debug_assert_eq!(lcp, lp2);
                let need = st.td.suffix(q1, lp2);
                let np1 = st.td.concat(p1, need);
                DetLCBitPiece::Cell {
                    s1,
                    p1: np1,
                    s2: s3,
                    p2: q2,
                }
            }
        }
    };
    raw.normalize(merge_intervals)
}

fn piece_detlc_x0_pow(st: &mut DetLCBitStore, pt: DetLCBitPoint, m: u64, merge: bool) -> DetLCBitPiece {
    let raw = if m == 0 {
        DetLCBitPiece::id_all()
    } else if pt.slot >= 1 {
        DetLCBitPiece::ray(1, m as i64)
    } else if pt.frac == 0 || st.td.first_sym(pt.frac) == 1 {
        let o1 = st.td.mk_run_u64(1, 1);
        DetLCBitPiece::Cell {
            s1: 0,
            p1: o1,
            s2: m,
            p2: 0,
        }
    } else {
        let kf = st.td.first_cnt(pt.frac);
        let m_fl = FlatLen::from_u64(m);
        if kf >= m_fl {
            let zm = st.td.mk_run_u64(0, m);
            DetLCBitPiece::Cell {
                s1: 0,
                p1: zm,
                s2: 0,
                p2: 0,
            }
        } else {
            let kf_u = kf.as_u64();
            let zkf = st.td.mk_run_u64(0, kf_u);
            let o1 = st.td.mk_run_u64(1, 1);
            let p1 = st.td.concat(zkf, o1);
            DetLCBitPiece::Cell {
                s1: 0,
                p1,
                s2: m - kf_u,
                p2: 0,
            }
        }
    };
    raw.normalize(merge)
}

fn piece_detlc_cap_x0_pow(
    st: &mut DetLCBitStore,
    pt: DetLCBitPoint,
    m: u64,
    merge: bool,
) -> DetLCBitPiece {
    let raw = if m == 0 {
        DetLCBitPiece::id_all()
    } else if pt.slot >= m + 1 {
        DetLCBitPiece::ray(m + 1, -(m as i64))
    } else if pt.slot >= 1 {
        let rem = m - (pt.slot - 1);
        let o1 = st.td.mk_run_u64(1, 1);
        let outp = if rem > 1 {
            let zr = st.td.mk_run_u64(0, rem - 1);
            st.td.concat(zr, o1)
        } else {
            o1
        };
        DetLCBitPiece::Cell {
            s1: pt.slot,
            p1: 0,
            s2: 0,
            p2: outp,
        }
    } else {
        let zm = st.td.mk_run_u64(0, m);
        DetLCBitPiece::Cell {
            s1: 0,
            p1: 0,
            s2: 0,
            p2: zm,
        }
    };
    raw.normalize(merge)
}

/// Checks whether `Cell(s1, p1_a, s2, p2_a)` subsumes `Cell(s1, p1_b, s2, p2_b)`
/// (i.e., `p1_b = p1_a ++ t` and `p2_b = p2_a ++ t` for a common tail `t`).
fn cell_subsumes(
    st: &mut DetLCBitStore,
    s1_a: u64,
    p1_a: u32,
    s2_a: u64,
    p2_a: u32,
    s1_b: u64,
    p1_b: u32,
    s2_b: u64,
    p2_b: u32,
) -> bool {
    if s1_a != s1_b || s2_a != s2_b {
        return false;
    }
    if p1_a == p1_b && p2_a == p2_b {
        return true;
    }
    let l1a = st.td.length(p1_a);
    let l1b = st.td.length(p1_b);
    let l2a = st.td.length(p2_a);
    let l2b = st.td.length(p2_b);
    if l1a > l1b || l2a > l2b {
        return false;
    }
    let d1 = l1b.sub_ref(&l1a);
    let d2 = l2b.sub_ref(&l2a);
    if d1 != d2 {
        return false;
    }
    if p1_a != 0 {
        if st.td.first_sym(p1_a) != st.td.first_sym(p1_b) {
            return false;
        }
        let (lcp1, _) = st.td.lcp_with_hops(p1_a, p1_b);
        if lcp1 != l1a {
            return false;
        }
    }
    let tail = st.td.suffix(p1_b, l1a);
    st.td.concat(p2_a, tail) == p2_b
}

/// Checks if two `Cell`s are exact dyadic siblings `(u++0, v++0)` and `(u++1, v++1)` on identical `(s1, s2)`.
/// If so, returns the sound merged parent `Cell(s1, u, s2, v)` (normalized to `SlotRange` if `u==0 && v==0`).
fn try_merge_dyadic_sibling_cells(
    st: &mut DetLCBitStore,
    a: DetLCBitPiece,
    b: DetLCBitPiece,
) -> Option<DetLCBitPiece> {
    let (
        DetLCBitPiece::Cell {
            s1: s1a,
            p1: p1a,
            s2: s2a,
            p2: p2a,
        },
        DetLCBitPiece::Cell {
            s1: s1b,
            p1: p1b,
            s2: s2b,
            p2: p2b,
        },
    ) = (a, b)
    else {
        return None;
    };
    if s1a != s1b || s2a != s2b || p1a == 0 || p1b == 0 || p2a == 0 || p2b == 0 {
        return None;
    }
    let l1a = st.td.length(p1a);
    let l1b = st.td.length(p1b);
    if l1a != l1b {
        return None;
    }
    let l2a = st.td.length(p2a);
    let l2b = st.td.length(p2b);
    if l2a != l2b {
        return None;
    }
    let b1a = st.td.last_sym(p1a);
    let b1b = st.td.last_sym(p1b);
    let b2a = st.td.last_sym(p2a);
    let b2b = st.td.last_sym(p2b);
    if b1a == b1b || b1a != b2a || b1b != b2b {
        return None;
    }
    let u_a = st.td.prefix(p1a, l1a.sub_ref(&FlatLen::ONE));
    let u_b = st.td.prefix(p1b, l1b.sub_ref(&FlatLen::ONE));
    if u_a != u_b {
        return None;
    }
    let v_a = st.td.prefix(p2a, l2a.sub_ref(&FlatLen::ONE));
    let v_b = st.td.prefix(p2b, l2b.sub_ref(&FlatLen::ONE));
    if v_a != v_b {
        return None;
    }
    Some(
        DetLCBitPiece::Cell {
            s1: s1a,
            p1: u_a,
            s2: s2a,
            p2: v_a,
        }
        .normalize(true),
    )
}

/// Inserts `pc` into `pcs`, applying exact **adjacent-interval merging** when `merge_intervals == true`:
/// 1. Promotes `Cell(s1, 0, s2, 0)` to `SlotRange(s1, s1, s2 - s1)`;
/// 2. Coalesces overlapping/adjacent `SlotRange`s with identical `shift` and drops subsumed identity `Cell`s;
/// 3. Eliminates subsumed `Cell`s and cascades exact dyadic sibling merges `(u0,v0)+(u1,v1) -> (u,v)` to fixed point!
fn insert_detlc_piece(
    st: &mut DetLCBitStore,
    pcs: &mut Vec<DetLCBitPiece>,
    pc: DetLCBitPiece,
    merge_intervals: bool,
    merge_counter: &mut u64,
) {
    if !merge_intervals {
        pcs.push(pc);
        return;
    }
    let mut cur = pc.normalize(true);
    'outer: loop {
        match cur {
            DetLCBitPiece::SlotRange {
                mut lo_slot,
                mut hi_slot,
                shift,
            } => {
                // Check if already subsumed by an existing SlotRange
                for &ex in pcs.iter() {
                    if let DetLCBitPiece::SlotRange {
                        lo_slot: elo,
                        hi_slot: ehi,
                        shift: esh,
                    } = ex
                    {
                        if esh == shift && elo <= lo_slot && hi_slot <= ehi {
                            *merge_counter += 1;
                            return;
                        }
                    }
                }
                // Merge any overlapping or adjacent SlotRange with equal shift
                let mut i = 0usize;
                while i < pcs.len() {
                    match pcs[i] {
                        DetLCBitPiece::SlotRange {
                            lo_slot: elo,
                            hi_slot: ehi,
                            shift: esh,
                        } if esh == shift => {
                            let touch_l = (lo_slot as u128) <= (ehi as u128) + 1;
                            let touch_r = (elo as u128) <= (hi_slot as u128) + 1;
                            if touch_l && touch_r {
                                lo_slot = lo_slot.min(elo);
                                hi_slot = hi_slot.max(ehi);
                                pcs.swap_remove(i);
                                *merge_counter += 1;
                                continue;
                            }
                        }
                        DetLCBitPiece::Cell { s1, p1, s2, p2 }
                            if p1 == p2
                                && s1 >= lo_slot
                                && s1 <= hi_slot
                                && (s1 as i128 + shift as i128) == (s2 as i128) =>
                        {
                            pcs.swap_remove(i);
                            *merge_counter += 1;
                            continue;
                        }
                        _ => {}
                    }
                    i += 1;
                }
                pcs.push(DetLCBitPiece::SlotRange {
                    lo_slot,
                    hi_slot,
                    shift,
                });
                return;
            }
            DetLCBitPiece::Cell { s1, p1, s2, p2 } => {
                // Check subsumption by existing SlotRange or Cell
                for &ex in pcs.iter() {
                    match ex {
                        DetLCBitPiece::SlotRange {
                            lo_slot,
                            hi_slot,
                            shift,
                        } => {
                            if p1 == p2
                                && s1 >= lo_slot
                                && s1 <= hi_slot
                                && (s1 as i128 + shift as i128) == (s2 as i128)
                            {
                                *merge_counter += 1;
                                return;
                            }
                        }
                        DetLCBitPiece::Cell {
                            s1: es1,
                            p1: ep1,
                            s2: es2,
                            p2: ep2,
                        } => {
                            if cell_subsumes(st, es1, ep1, es2, ep2, s1, p1, s2, p2) {
                                *merge_counter += 1;
                                return;
                            }
                        }
                    }
                }
                // Drop any existing Cell subsumed by `cur`, and try dyadic sibling merge!
                let mut i = 0usize;
                while i < pcs.len() {
                    let ex = pcs[i];
                    if let DetLCBitPiece::Cell {
                        s1: es1,
                        p1: ep1,
                        s2: es2,
                        p2: ep2,
                    } = ex
                    {
                        if cell_subsumes(st, s1, p1, s2, p2, es1, ep1, es2, ep2) {
                            pcs.swap_remove(i);
                            *merge_counter += 1;
                            continue;
                        }
                        if let Some(merged) = try_merge_dyadic_sibling_cells(st, cur, ex) {
                            pcs.swap_remove(i);
                            cur = merged;
                            *merge_counter += 1;
                            continue 'outer;
                        }
                    }
                    i += 1;
                }
                pcs.push(cur);
                return;
            }
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub struct DetLCEvalResult {
    pub pt: DetLCBitPoint,
    pub piece_ops: u64,
    pub max_pt_dag_nodes: usize,
    pub max_trace_dag_nodes: usize,
}

#[derive(Copy, Clone, Debug)]
pub struct DetLCFreshEvalResult {
    pub slot: u64,
    pub frac_len: FlatLen,
    pub cmp_one: Ordering,
    pub piece_ops: u64,
    pub max_pt_dag_nodes: usize,
    pub max_trace_dag_nodes: usize,
    pub store_nodes: usize,
    pub store_ops: u64,
    pub max_piece_tbl: usize,
    pub total_merges: u64,
}

/// Iterative zero-randomness, zero-hashing `DetLCBitPieceEvaluator` supporting both
/// unmerged (`60C` exact baseline) and adjacent-interval-merged (`61F`) piece tables!
pub struct DetLCBitPieceEvaluator {
    pub st: DetLCBitStore,
    pub merge_intervals: bool,
    cache: BTreeMap<i32, Vec<DetLCBitPiece>>,
    pub total_piece_ops: u64,
    pub total_merges: u64,
}

impl DetLCBitPieceEvaluator {
    pub fn new(merge_intervals: bool) -> Self {
        Self {
            st: DetLCBitStore::new(),
            merge_intervals,
            cache: BTreeMap::new(),
            total_piece_ops: 0,
            total_merges: 0,
        }
    }

    pub fn max_piece_tbl(&self) -> usize {
        self.cache.values().map(|v| v.len()).max().unwrap_or(0)
    }

    pub fn total_piece_entries(&self) -> usize {
        self.cache.values().map(|v| v.len()).sum()
    }

    pub fn cached_wire_count(&self) -> usize {
        self.cache.len()
    }

    fn piece_dag_size(&mut self, pc: DetLCBitPiece) -> usize {
        match pc {
            DetLCBitPiece::SlotRange { .. } => 0,
            DetLCBitPiece::Cell { p1, p2, .. } => self.st.dag_size(p1).max(self.st.dag_size(p2)),
        }
    }

    /// 100% iterative stack-safe evaluation of `words[k]` at arbitrary `pt`!
    pub fn eval_online_at_pt(
        &mut self,
        words: &[WireOp],
        k0: i32,
        pt0: DetLCBitPoint,
    ) -> DetLCEvalResult {
        enum Frame {
            Eval { k: i32, pt: DetLCBitPoint },
            LiftDone { k: i32 },
            CatMid { k: i32, v: i32 },
            CatDone { k: i32, pu: DetLCBitPiece },
            BridgePosDone { k: i32, p1: DetLCBitPiece },
            BridgeNegX0 { k: i32 },
            BridgeInvPosX0 { k: i32 },
            BridgeInvNegLift { k: i32, p1: DetLCBitPiece },
        }

        let mut piece_ops = 0u64;
        let mut max_pt_dag = self.st.dag_size(pt0.frac);
        let mut max_pc_dag = 0usize;
        let mut stk: Vec<Frame> = Vec::with_capacity(64);
        stk.push(Frame::Eval { k: k0, pt: pt0 });

        let mut cur_pc = DetLCBitPiece::id_all();
        let mut cur_pt = pt0;

        while let Some(fr) = stk.pop() {
            match fr {
                Frame::Eval { k, pt } => {
                    piece_ops += 1;
                    let dp = self.st.dag_size(pt.frac);
                    if dp > max_pt_dag {
                        max_pt_dag = dp;
                    }
                    if k == 0 {
                        cur_pc = DetLCBitPiece::id_all();
                        cur_pt = pt;
                        continue;
                    }
                    // Check cached pieces for `k`
                    let mut hit: Option<(DetLCBitPiece, DetLCBitPoint)> = None;
                    if let Some(pcs) = self.cache.get(&k) {
                        for &pc in pcs {
                            if let Some(y) = apply_detlc_piece(&mut self.st, pc, pt) {
                                hit = Some((pc, y));
                                break;
                            }
                        }
                    }
                    if let Some((pc, y)) = hit {
                        let dy = self.st.dag_size(y.frac);
                        if dy > max_pt_dag {
                            max_pt_dag = dy;
                        }
                        let dpc = self.piece_dag_size(pc);
                        if dpc > max_pc_dag {
                            max_pc_dag = dpc;
                        }
                        cur_pc = pc;
                        cur_pt = y;
                        continue;
                    }

                    let inv = k < 0;
                    let op = words[k.unsigned_abs() as usize];
                    let merge = self.merge_intervals;
                    match op {
                        WireOp::Id => {
                            let pc = DetLCBitPiece::id_all();
                            self.finish_wire_cache(k, pc, pt, &mut max_pt_dag, &mut max_pc_dag);
                            cur_pc = pc;
                            cur_pt = pt;
                        }
                        WireOp::X => {
                            let pc = if inv {
                                piece_detlc_x0_pow(&mut self.st, pt, 1, merge)
                            } else {
                                piece_detlc_cap_x0_pow(&mut self.st, pt, 1, merge)
                            };
                            let y = apply_detlc_piece(&mut self.st, pc, pt).unwrap();
                            self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                            cur_pc = pc;
                            cur_pt = y;
                        }
                        WireOp::Raise0(m) => {
                            let pc = if inv {
                                piece_detlc_cap_x0_pow(&mut self.st, pt, m, merge)
                            } else {
                                piece_detlc_x0_pow(&mut self.st, pt, m, merge)
                            };
                            let y = apply_detlc_piece(&mut self.st, pc, pt).unwrap();
                            self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                            cur_pc = pc;
                            cur_pt = y;
                        }
                        WireOp::Lift(u) => {
                            if pt.slot == 0 {
                                let pc = DetLCBitPiece::Cell {
                                    s1: 0,
                                    p1: 0,
                                    s2: 0,
                                    p2: 0,
                                }
                                .normalize(merge);
                                self.finish_wire_cache(k, pc, pt, &mut max_pt_dag, &mut max_pc_dag);
                                cur_pc = pc;
                                cur_pt = pt;
                            } else {
                                stk.push(Frame::LiftDone { k });
                                stk.push(Frame::Eval {
                                    k: if inv { -u } else { u },
                                    pt: DetLCBitPoint {
                                        slot: pt.slot - 1,
                                        frac: pt.frac,
                                    },
                                });
                            }
                        }
                        WireOp::Cat(u, v) => {
                            let (first, second) = if inv { (-v, -u) } else { (u, v) };
                            stk.push(Frame::CatMid { k, v: second });
                            stk.push(Frame::Eval { k: first, pt });
                        }
                        WireOp::Bridge(u, b) => {
                            if !inv {
                                if b {
                                    let p1 = piece_detlc_cap_x0_pow(&mut self.st, pt, 1, merge);
                                    let y1 = apply_detlc_piece(&mut self.st, p1, pt).unwrap();
                                    stk.push(Frame::BridgePosDone { k, p1 });
                                    stk.push(Frame::Eval { k: u, pt: y1 });
                                } else if pt.slot == 0 {
                                    let p1 = DetLCBitPiece::Cell {
                                        s1: 0,
                                        p1: 0,
                                        s2: 0,
                                        p2: 0,
                                    }
                                    .normalize(merge);
                                    let p2 = piece_detlc_cap_x0_pow(&mut self.st, pt, 1, merge);
                                    let y = apply_detlc_piece(&mut self.st, p2, pt).unwrap();
                                    let pc = comp_detlc_pieces(&mut self.st, p1, p2, merge);
                                    self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                                    cur_pc = pc;
                                    cur_pt = y;
                                } else {
                                    stk.push(Frame::BridgeNegX0 { k });
                                    stk.push(Frame::Eval {
                                        k: u,
                                        pt: DetLCBitPoint {
                                            slot: pt.slot - 1,
                                            frac: pt.frac,
                                        },
                                    });
                                }
                            } else if b {
                                stk.push(Frame::BridgeInvPosX0 { k });
                                stk.push(Frame::Eval { k: -u, pt });
                            } else {
                                let p1 = piece_detlc_x0_pow(&mut self.st, pt, 1, merge);
                                let y1 = apply_detlc_piece(&mut self.st, p1, pt).unwrap();
                                if y1.slot == 0 {
                                    let p2 = DetLCBitPiece::Cell {
                                        s1: 0,
                                        p1: 0,
                                        s2: 0,
                                        p2: 0,
                                    }
                                    .normalize(merge);
                                    let pc = comp_detlc_pieces(&mut self.st, p1, p2, merge);
                                    self.finish_wire_cache(k, pc, y1, &mut max_pt_dag, &mut max_pc_dag);
                                    cur_pc = pc;
                                    cur_pt = y1;
                                } else {
                                    stk.push(Frame::BridgeInvNegLift { k, p1 });
                                    stk.push(Frame::Eval {
                                        k: -u,
                                        pt: DetLCBitPoint {
                                            slot: y1.slot - 1,
                                            frac: y1.frac,
                                        },
                                    });
                                }
                            }
                        }
                    }
                }
                Frame::LiftDone { k } => {
                    let pc = cur_pc.lift(self.merge_intervals);
                    let y = DetLCBitPoint {
                        slot: cur_pt.slot + 1,
                        frac: cur_pt.frac,
                    };
                    self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::CatMid { k, v } => {
                    stk.push(Frame::CatDone { k, pu: cur_pc });
                    stk.push(Frame::Eval { k: v, pt: cur_pt });
                }
                Frame::CatDone { k, pu } => {
                    let pc = comp_detlc_pieces(&mut self.st, pu, cur_pc, self.merge_intervals);
                    self.finish_wire_cache(k, pc, cur_pt, &mut max_pt_dag, &mut max_pc_dag);
                    cur_pc = pc;
                }
                Frame::BridgePosDone { k, p1 } => {
                    let pc = comp_detlc_pieces(&mut self.st, p1, cur_pc, self.merge_intervals);
                    self.finish_wire_cache(k, pc, cur_pt, &mut max_pt_dag, &mut max_pc_dag);
                    cur_pc = pc;
                }
                Frame::BridgeNegX0 { k } => {
                    let merge = self.merge_intervals;
                    let p1 = cur_pc.lift(merge);
                    let y1 = DetLCBitPoint {
                        slot: cur_pt.slot + 1,
                        frac: cur_pt.frac,
                    };
                    let p2 = piece_detlc_cap_x0_pow(&mut self.st, y1, 1, merge);
                    let y = apply_detlc_piece(&mut self.st, p2, y1).unwrap();
                    let pc = comp_detlc_pieces(&mut self.st, p1, p2, merge);
                    self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::BridgeInvPosX0 { k } => {
                    let merge = self.merge_intervals;
                    let p2 = piece_detlc_x0_pow(&mut self.st, cur_pt, 1, merge);
                    let y = apply_detlc_piece(&mut self.st, p2, cur_pt).unwrap();
                    let pc = comp_detlc_pieces(&mut self.st, cur_pc, p2, merge);
                    self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::BridgeInvNegLift { k, p1 } => {
                    let merge = self.merge_intervals;
                    let p2 = cur_pc.lift(merge);
                    let y = DetLCBitPoint {
                        slot: cur_pt.slot + 1,
                        frac: cur_pt.frac,
                    };
                    let pc = comp_detlc_pieces(&mut self.st, p1, p2, merge);
                    self.finish_wire_cache(k, pc, y, &mut max_pt_dag, &mut max_pc_dag);
                    cur_pc = pc;
                    cur_pt = y;
                }
            }
        }

        self.total_piece_ops += piece_ops;
        DetLCEvalResult {
            pt: cur_pt,
            piece_ops,
            max_pt_dag_nodes: max_pt_dag,
            max_trace_dag_nodes: max_pt_dag.max(max_pc_dag),
        }
    }

    fn finish_wire_cache(
        &mut self,
        k: i32,
        pc: DetLCBitPiece,
        y: DetLCBitPoint,
        max_pt_dag: &mut usize,
        max_pc_dag: &mut usize,
    ) {
        let entry = self.cache.entry(k).or_default();
        insert_detlc_piece(
            &mut self.st,
            entry,
            pc,
            self.merge_intervals,
            &mut self.total_merges,
        );
        let dy = self.st.dag_size(y.frac);
        if dy > *max_pt_dag {
            *max_pt_dag = dy;
        }
        let dpc = self.piece_dag_size(pc);
        if dpc > *max_pc_dag {
            *max_pc_dag = dpc;
        }
    }

    #[inline]
    pub fn eval_online_at_one(&mut self, words: &[WireOp], k: i32) -> DetLCEvalResult {
        self.eval_online_at_pt(words, k, DetLCBitPoint::ONE)
    }

    pub fn eval_fresh_at_one(
        words: &[WireOp],
        k: i32,
        merge_intervals: bool,
    ) -> DetLCFreshEvalResult {
        let mut ev = Self::new(merge_intervals);
        let r = ev.eval_online_at_one(words, k);
        DetLCFreshEvalResult {
            slot: r.pt.slot,
            frac_len: ev.st.frac_len(r.pt.frac),
            cmp_one: ev.st.compare_to_one(r.pt),
            piece_ops: r.piece_ops,
            max_pt_dag_nodes: r.max_pt_dag_nodes,
            max_trace_dag_nodes: r.max_trace_dag_nodes,
            store_nodes: ev.st.node_count(),
            store_ops: ev.st.ops(),
            max_piece_tbl: ev.max_piece_tbl(),
            total_merges: ev.total_merges,
        }
    }
}

// =============================================================================
// 6B. Exact `RleStackEvaluator` (`59C` Baseline for Head-to-Head Verification!)
// =============================================================================

pub type RleRuns = Vec<(bool, u64)>;
pub type RlePoint = (u64, RleRuns);

pub fn rle_is_canonical(runs: &[(bool, u64)]) -> bool {
    if runs.is_empty() {
        return true;
    }
    if runs.last().unwrap().0 {
        return false;
    }
    for i in 0..runs.len() {
        if runs[i].1 == 0 {
            return false;
        }
        if i + 1 < runs.len() && runs[i].0 == runs[i + 1].0 {
            return false;
        }
    }
    true
}

#[inline(always)]
pub fn rle_compare_to_one(pt: &RlePoint) -> Ordering {
    if pt.0 > 0 {
        Ordering::Greater
    } else if pt.1.is_empty() {
        Ordering::Equal
    } else {
        Ordering::Less
    }
}

pub fn rle_d_fwd(runs: &[(bool, u64)]) -> u128 {
    runs.iter().map(|&(_, m)| m as u128).sum()
}

pub fn rle_concat(a: &[(bool, u64)], b: &[(bool, u64)]) -> RleRuns {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    for &(bit, m) in b {
        if m == 0 {
            continue;
        }
        if let Some(last) = out.last_mut() {
            if last.0 == bit {
                last.1 += m;
                continue;
            }
        }
        out.push((bit, m));
    }
    out
}

pub fn rle_strip_trailing_ones(mut runs: RleRuns) -> RleRuns {
    while let Some(&(b, _)) = runs.last() {
        if b {
            runs.pop();
        } else {
            break;
        }
    }
    runs
}

pub fn rle_drop_front(runs: &[(bool, u64)], mut k: u64) -> RleRuns {
    let mut i = 0usize;
    while i < runs.len() && k >= runs[i].1 {
        k -= runs[i].1;
        i += 1;
    }
    if i >= runs.len() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(runs.len() - i);
    if k > 0 {
        out.push((runs[i].0, runs[i].1 - k));
        out.extend_from_slice(&runs[i + 1..]);
    } else {
        out.extend_from_slice(&runs[i..]);
    }
    out
}

pub fn rle_is_all_ones(runs: &[(bool, u64)]) -> bool {
    runs.iter().all(|&(b, _)| b)
}

pub fn rle_lcp(a: &[(bool, u64)], b: &[(bool, u64)]) -> u64 {
    let mut ia = 0usize;
    let mut ib = 0usize;
    let mut ra = if a.is_empty() { 0 } else { a[0].1 };
    let mut rb = if b.is_empty() { 0 } else { b[0].1 };
    let mut tot = 0u64;
    while ia < a.len() && ib < b.len() {
        if a[ia].0 != b[ib].0 {
            break;
        }
        let step = ra.min(rb);
        tot += step;
        ra -= step;
        rb -= step;
        if ra == 0 {
            ia += 1;
            if ia < a.len() {
                ra = a[ia].1;
            }
        }
        if rb == 0 {
            ib += 1;
            if ib < b.len() {
                rb = b[ib].1;
            }
        }
    }
    tot
}

pub fn rle_strip_prefix_padded(u: &[(bool, u64)], pref: &[(bool, u64)]) -> Option<RleRuns> {
    if pref.is_empty() {
        return Some(u.to_vec());
    }
    if u.is_empty() {
        return if rle_is_all_ones(pref) {
            Some(Vec::new())
        } else {
            None
        };
    }
    if u[0].0 != pref[0].0 {
        return None;
    }
    let lcp = rle_lcp(u, pref);
    let lp = rle_d_fwd(pref) as u64;
    if lcp == lp {
        return Some(rle_drop_front(u, lp));
    }
    let lu = rle_d_fwd(u) as u64;
    if lcp == lu {
        let rem = rle_drop_front(pref, lu);
        return if rle_is_all_ones(&rem) {
            Some(Vec::new())
        } else {
            None
        };
    }
    None
}

pub fn rle_x0_pow(slot: u64, runs: &[(bool, u64)], m: u64) -> RlePoint {
    if m == 0 {
        return (slot, runs.to_vec());
    }
    if slot > 0 {
        return (slot + m, runs.to_vec());
    }
    if runs.is_empty() {
        return (m, Vec::new());
    }
    let (fs, fc) = runs[0];
    if !fs {
        if m <= fc {
            return (0, rle_drop_front(runs, m));
        }
        let rem = m - fc;
        if runs.len() == 1 {
            return (rem, Vec::new());
        }
        return (rem, rle_drop_front(runs, fc + 1));
    }
    (m, rle_drop_front(runs, 1))
}

pub fn rle_cap_x0_pow(slot: u64, runs: &[(bool, u64)], m: u64) -> RlePoint {
    if m == 0 {
        return (slot, runs.to_vec());
    }
    if slot >= m + 1 {
        return (slot - m, runs.to_vec());
    }
    if slot >= 1 {
        let rem = m - (slot - 1);
        let r1 = if runs.is_empty() {
            Vec::new()
        } else {
            rle_concat(&[(true, 1)], runs)
        };
        let r2 = if rem <= 1 {
            r1
        } else {
            rle_concat(&[(false, rem - 1)], &r1)
        };
        return (0, r2);
    }
    (0, rle_concat(&[(false, m)], runs))
}

pub fn rle_x1_pow(slot: u64, runs: &[(bool, u64)], m: u64) -> RlePoint {
    if slot == 0 || m == 0 {
        return (slot, runs.to_vec());
    }
    let (s1, r1) = rle_x0_pow(slot - 1, runs, m);
    (s1 + 1, r1)
}

pub fn rle_cap_x1_pow(slot: u64, runs: &[(bool, u64)], m: u64) -> RlePoint {
    if slot == 0 || m == 0 {
        return (slot, runs.to_vec());
    }
    let (s1, r1) = rle_cap_x0_pow(slot - 1, runs, m);
    (s1 + 1, r1)
}

pub fn rle_fc_pow(slot: u64, runs: &[(bool, u64)], m: u64) -> RlePoint {
    if m == 0 || slot > 0 || runs.is_empty() {
        return (slot, runs.to_vec());
    }
    let (fs, fc) = runs[0];
    if !fs {
        return (0, rle_concat(&[(false, m)], runs));
    }
    if m <= fc - 1 {
        return (0, rle_drop_front(runs, m));
    }
    let rem = m - (fc - 1);
    let tail = rle_drop_front(runs, fc + 1);
    let r1 = if tail.is_empty() {
        Vec::new()
    } else {
        rle_concat(&[(true, 1)], &tail)
    };
    (0, rle_concat(&[(false, rem)], &r1))
}

pub fn rle_fc_inv_pow(slot: u64, runs: &[(bool, u64)], m: u64) -> RlePoint {
    if m == 0 || slot > 0 || runs.is_empty() {
        return (slot, runs.to_vec());
    }
    let (fs, fc) = runs[0];
    if fs {
        return (0, rle_concat(&[(true, m)], runs));
    }
    if m <= fc - 1 {
        return (0, rle_drop_front(runs, m));
    }
    let rem = m - (fc - 1);
    if runs.len() == 1 {
        return (0, rle_concat(&[(true, rem)], &[(false, 1)]));
    }
    let tail = rle_drop_front(runs, fc + 1);
    let r1 = rle_concat(&[(false, 1)], &tail);
    (0, rle_concat(&[(true, rem)], &r1))
}

#[derive(Clone, Debug)]
enum RlePiece {
    Ray(u64, i64),
    Cell(u64, RleRuns, u64, RleRuns),
}

impl RlePiece {
    fn max_runs(&self) -> usize {
        match self {
            Self::Ray(_, _) => 0,
            Self::Cell(_, p1, _, p2) => p1.len().max(p2.len()),
        }
    }

    fn lift(&self) -> Self {
        match self {
            Self::Ray(r, a) => Self::Ray(r + 1, *a),
            Self::Cell(s1, p1, s2, p2) => Self::Cell(s1 + 1, p1.clone(), s2 + 1, p2.clone()),
        }
    }
}

fn apply_rle_piece(pc: &RlePiece, pt: &RlePoint) -> Option<RlePoint> {
    match pc {
        RlePiece::Ray(r, a) => {
            if pt.0 >= *r {
                Some(((pt.0 as i128 + *a as i128) as u64, pt.1.clone()))
            } else {
                None
            }
        }
        RlePiece::Cell(s1, p1, s2, p2) => {
            if pt.0 != *s1 {
                return None;
            }
            let tail = rle_strip_prefix_padded(&pt.1, p1)?;
            let raw = rle_concat(p2, &tail);
            Some((*s2, rle_strip_trailing_ones(raw)))
        }
    }
}

fn comp_rle_pieces(pu: &RlePiece, pv: &RlePiece) -> RlePiece {
    match (pu, pv) {
        (RlePiece::Ray(r1, a1), RlePiece::Ray(r2, a2)) => {
            let r = (*r1 as i128).max(*r2 as i128 - *a1 as i128).max(0) as u64;
            RlePiece::Ray(r, a1 + a2)
        }
        (RlePiece::Ray(_, a1), RlePiece::Cell(s2, q1, s3, q2)) => {
            RlePiece::Cell((*s2 as i128 - *a1 as i128) as u64, q1.clone(), *s3, q2.clone())
        }
        (RlePiece::Cell(s1, p1, s2, p2), RlePiece::Ray(_, a2)) => {
            RlePiece::Cell(*s1, p1.clone(), (*s2 as i128 + *a2 as i128) as u64, p2.clone())
        }
        (RlePiece::Cell(s1, p1, s2, p2), RlePiece::Cell(s2b, q1, s3, q2)) => {
            debug_assert_eq!(s2, s2b);
            let lcp = rle_lcp(p2, q1);
            let lp2 = rle_d_fwd(p2) as u64;
            let lq1 = rle_d_fwd(q1) as u64;
            if lcp == lq1 {
                let rem = rle_drop_front(p2, lq1);
                RlePiece::Cell(*s1, p1.clone(), *s3, rle_concat(q2, &rem))
            } else {
                debug_assert_eq!(lcp, lp2);
                let need = rle_drop_front(q1, lp2);
                RlePiece::Cell(*s1, rle_concat(p1, &need), *s3, q2.clone())
            }
        }
    }
}

fn piece_rle_x0_pow(pt: &RlePoint, m: u64) -> RlePiece {
    if m == 0 {
        RlePiece::Ray(0, 0)
    } else if pt.0 >= 1 {
        RlePiece::Ray(1, m as i64)
    } else if pt.1.is_empty() || pt.1[0].0 {
        RlePiece::Cell(0, vec![(true, 1)], m, Vec::new())
    } else {
        let kf = pt.1[0].1;
        if kf >= m {
            RlePiece::Cell(0, vec![(false, m)], 0, Vec::new())
        } else {
            RlePiece::Cell(0, vec![(false, kf), (true, 1)], m - kf, Vec::new())
        }
    }
}

fn piece_rle_cap_x0_pow(pt: &RlePoint, m: u64) -> RlePiece {
    if m == 0 {
        RlePiece::Ray(0, 0)
    } else if pt.0 >= m + 1 {
        RlePiece::Ray(m + 1, -(m as i64))
    } else if pt.0 >= 1 {
        let rem = m - (pt.0 - 1);
        let outp = if rem > 1 {
            vec![(false, rem - 1), (true, 1)]
        } else {
            vec![(true, 1)]
        };
        RlePiece::Cell(pt.0, Vec::new(), 0, outp)
    } else {
        RlePiece::Cell(0, Vec::new(), 0, vec![(false, m)])
    }
}

#[derive(Clone, Debug)]
pub struct RleEvalResult {
    pub pt: RlePoint,
    pub piece_ops: u64,
    pub max_pt_runs: usize,
    pub max_trace_runs: usize,
}

/// Iterative exact `59C` `RleStackEvaluator` for head-to-head comparison against `DetLCBitPieceEvaluator`.
pub struct RleStackEvaluator {
    cache: BTreeMap<i32, Vec<RlePiece>>,
    pub total_ops: u64,
}

impl Default for RleStackEvaluator {
    fn default() -> Self {
        Self::new()
    }
}

impl RleStackEvaluator {
    pub fn new() -> Self {
        Self {
            cache: BTreeMap::new(),
            total_ops: 0,
        }
    }

    pub fn eval_online_at_one(&mut self, words: &[WireOp], k0: i32) -> RleEvalResult {
        enum Frame {
            Eval { k: i32, pt: RlePoint },
            LiftDone { k: i32 },
            CatMid { k: i32, v: i32 },
            CatDone { k: i32, pu: RlePiece },
            BridgePosDone { k: i32, p1: RlePiece },
            BridgeNegX0 { k: i32 },
            BridgeInvPosX0 { k: i32 },
            BridgeInvNegLift { k: i32, p1: RlePiece },
        }

        let mut ops = 0u64;
        let mut max_pt_runs = 0usize;
        let mut max_pc_runs = 0usize;
        let mut stk = vec![Frame::Eval {
            k: k0,
            pt: (0, Vec::new()),
        }];
        let mut cur_pc = RlePiece::Ray(0, 0);
        let mut cur_pt: RlePoint = (0, Vec::new());

        while let Some(fr) = stk.pop() {
            match fr {
                Frame::Eval { k, pt } => {
                    ops += 1;
                    max_pt_runs = max_pt_runs.max(pt.1.len());
                    if k == 0 {
                        cur_pc = RlePiece::Ray(0, 0);
                        cur_pt = pt;
                        continue;
                    }
                    let mut hit: Option<(RlePiece, RlePoint)> = None;
                    if let Some(pcs) = self.cache.get(&k) {
                        for pc in pcs {
                            if let Some(y) = apply_rle_piece(pc, &pt) {
                                hit = Some((pc.clone(), y));
                                break;
                            }
                        }
                    }
                    if let Some((pc, y)) = hit {
                        max_pt_runs = max_pt_runs.max(y.1.len());
                        max_pc_runs = max_pc_runs.max(pc.max_runs());
                        cur_pc = pc;
                        cur_pt = y;
                        continue;
                    }
                    let inv = k < 0;
                    let op = words[k.unsigned_abs() as usize];
                    match op {
                        WireOp::Id => {
                            let pc = RlePiece::Ray(0, 0);
                            self.cache.entry(k).or_default().push(pc.clone());
                            cur_pc = pc;
                            cur_pt = pt;
                        }
                        WireOp::X => {
                            let pc = if inv {
                                piece_rle_x0_pow(&pt, 1)
                            } else {
                                piece_rle_cap_x0_pow(&pt, 1)
                            };
                            let y = apply_rle_piece(&pc, &pt).unwrap();
                            max_pt_runs = max_pt_runs.max(y.1.len());
                            max_pc_runs = max_pc_runs.max(pc.max_runs());
                            self.cache.entry(k).or_default().push(pc.clone());
                            cur_pc = pc;
                            cur_pt = y;
                        }
                        WireOp::Raise0(m) => {
                            let pc = if inv {
                                piece_rle_cap_x0_pow(&pt, m)
                            } else {
                                piece_rle_x0_pow(&pt, m)
                            };
                            let y = apply_rle_piece(&pc, &pt).unwrap();
                            max_pt_runs = max_pt_runs.max(y.1.len());
                            max_pc_runs = max_pc_runs.max(pc.max_runs());
                            self.cache.entry(k).or_default().push(pc.clone());
                            cur_pc = pc;
                            cur_pt = y;
                        }
                        WireOp::Lift(u) => {
                            if pt.0 == 0 {
                                let pc = RlePiece::Cell(0, Vec::new(), 0, Vec::new());
                                self.cache.entry(k).or_default().push(pc.clone());
                                cur_pc = pc;
                                cur_pt = pt;
                            } else {
                                stk.push(Frame::LiftDone { k });
                                stk.push(Frame::Eval {
                                    k: if inv { -u } else { u },
                                    pt: (pt.0 - 1, pt.1),
                                });
                            }
                        }
                        WireOp::Cat(u, v) => {
                            let (first, second) = if inv { (-v, -u) } else { (u, v) };
                            stk.push(Frame::CatMid { k, v: second });
                            stk.push(Frame::Eval { k: first, pt });
                        }
                        WireOp::Bridge(u, b) => {
                            if !inv {
                                if b {
                                    let p1 = piece_rle_cap_x0_pow(&pt, 1);
                                    let y1 = apply_rle_piece(&p1, &pt).unwrap();
                                    stk.push(Frame::BridgePosDone { k, p1 });
                                    stk.push(Frame::Eval { k: u, pt: y1 });
                                } else if pt.0 == 0 {
                                    let p1 = RlePiece::Cell(0, Vec::new(), 0, Vec::new());
                                    let p2 = piece_rle_cap_x0_pow(&pt, 1);
                                    let y = apply_rle_piece(&p2, &pt).unwrap();
                                    let pc = comp_rle_pieces(&p1, &p2);
                                    max_pt_runs = max_pt_runs.max(y.1.len());
                                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                                    self.cache.entry(k).or_default().push(pc.clone());
                                    cur_pc = pc;
                                    cur_pt = y;
                                } else {
                                    stk.push(Frame::BridgeNegX0 { k });
                                    stk.push(Frame::Eval {
                                        k: u,
                                        pt: (pt.0 - 1, pt.1),
                                    });
                                }
                            } else if b {
                                stk.push(Frame::BridgeInvPosX0 { k });
                                stk.push(Frame::Eval { k: -u, pt });
                            } else {
                                let p1 = piece_rle_x0_pow(&pt, 1);
                                let y1 = apply_rle_piece(&p1, &pt).unwrap();
                                if y1.0 == 0 {
                                    let p2 = RlePiece::Cell(0, Vec::new(), 0, Vec::new());
                                    let pc = comp_rle_pieces(&p1, &p2);
                                    max_pt_runs = max_pt_runs.max(y1.1.len());
                                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                                    self.cache.entry(k).or_default().push(pc.clone());
                                    cur_pc = pc;
                                    cur_pt = y1;
                                } else {
                                    stk.push(Frame::BridgeInvNegLift { k, p1 });
                                    stk.push(Frame::Eval {
                                        k: -u,
                                        pt: (y1.0 - 1, y1.1),
                                    });
                                }
                            }
                        }
                    }
                }
                Frame::LiftDone { k } => {
                    let pc = cur_pc.lift();
                    cur_pt.0 += 1;
                    max_pt_runs = max_pt_runs.max(cur_pt.1.len());
                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                    self.cache.entry(k).or_default().push(pc.clone());
                    cur_pc = pc;
                }
                Frame::CatMid { k, v } => {
                    let pu = core::mem::replace(&mut cur_pc, RlePiece::Ray(0, 0));
                    let pt = core::mem::take(&mut cur_pt);
                    stk.push(Frame::CatDone { k, pu });
                    stk.push(Frame::Eval { k: v, pt });
                }
                Frame::CatDone { k, pu } => {
                    let pc = comp_rle_pieces(&pu, &cur_pc);
                    max_pt_runs = max_pt_runs.max(cur_pt.1.len());
                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                    self.cache.entry(k).or_default().push(pc.clone());
                    cur_pc = pc;
                }
                Frame::BridgePosDone { k, p1 } => {
                    let pc = comp_rle_pieces(&p1, &cur_pc);
                    max_pt_runs = max_pt_runs.max(cur_pt.1.len());
                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                    self.cache.entry(k).or_default().push(pc.clone());
                    cur_pc = pc;
                }
                Frame::BridgeNegX0 { k } => {
                    let p1 = cur_pc.lift();
                    let mut y1 = core::mem::take(&mut cur_pt);
                    y1.0 += 1;
                    let p2 = piece_rle_cap_x0_pow(&y1, 1);
                    let y = apply_rle_piece(&p2, &y1).unwrap();
                    let pc = comp_rle_pieces(&p1, &p2);
                    max_pt_runs = max_pt_runs.max(y.1.len());
                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                    self.cache.entry(k).or_default().push(pc.clone());
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::BridgeInvPosX0 { k } => {
                    let p2 = piece_rle_x0_pow(&cur_pt, 1);
                    let y = apply_rle_piece(&p2, &cur_pt).unwrap();
                    let pc = comp_rle_pieces(&cur_pc, &p2);
                    max_pt_runs = max_pt_runs.max(y.1.len());
                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                    self.cache.entry(k).or_default().push(pc.clone());
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::BridgeInvNegLift { k, p1 } => {
                    let p2 = cur_pc.lift();
                    let mut y = core::mem::take(&mut cur_pt);
                    y.0 += 1;
                    let pc = comp_rle_pieces(&p1, &p2);
                    max_pt_runs = max_pt_runs.max(y.1.len());
                    max_pc_runs = max_pc_runs.max(pc.max_runs());
                    self.cache.entry(k).or_default().push(pc.clone());
                    cur_pc = pc;
                    cur_pt = y;
                }
            }
        }
        self.total_ops += ops;
        RleEvalResult {
            pt: cur_pt,
            piece_ops: ops,
            max_pt_runs,
            max_trace_runs: max_pt_runs.max(max_pc_runs),
        }
    }

    pub fn eval_fresh_at_one(words: &[WireOp], k: i32) -> RleEvalResult {
        let mut ev = Self::new();
        ev.eval_online_at_one(words, k)
    }
}

// =============================================================================
// 6C. Sprint 60C Abstract `F`-SLP Exponential Separation Builders
// =============================================================================

/// `59C`/`60C` exact alternating `F`-SLP `altTraceFSLP(k)`:
/// `p ; u^{2^k} ; u^{-2^k} ; p^{-1} ; X_0`, where `u = X_1 ; X_1 ; x_0`, `p = x_0 ; X_1 ; x_0`.
/// At peak, `RLE-Stack` needs `2^{k+1} + 1` runs (`2.147B` at `k = 30`), while `DetLCBitDyadic` needs `11` DAG nodes!
pub fn build_alt_trace_fslp(k: usize) -> (Vec<WireOp>, i32, i32) {
    let mut words = vec![
        WireOp::Id,         // 0
        WireOp::X,          // 1 = X_0, -1 = x_0
        WireOp::Lift(1),    // 2 = X_1
        WireOp::Cat(2, 2),  // 3 = X_1 ; X_1
        WireOp::Cat(3, -1), // 4 = u = X_1 ; X_1 ; x_0
        WireOp::Cat(-1, 2), // 5 = x_0 ; X_1
        WireOp::Cat(5, -1), // 6 = p = x_0 ; X_1 ; x_0
    ];
    let mut cur = 4i32;
    for _ in 0..k {
        let nxt = words.len() as i32;
        words.push(WireOp::Cat(cur, cur));
        cur = nxt;
    }
    let mid_g = words.len() as i32;
    words.push(WireOp::Cat(6, cur));
    let canc_g = words.len() as i32;
    words.push(WireOp::Cat(mid_g, -cur));
    let back_g = words.len() as i32;
    words.push(WireOp::Cat(canc_g, -6));
    let final_g = words.len() as i32;
    words.push(WireOp::Cat(back_g, 1));
    (words, mid_g, final_g)
}

/// `60C` Aperiodic Thue-Morse `F`-SLP (`TM_k` bitstring of length `2^k` pushed onto slot 1, cancelled to `1/2`).
pub fn build_thue_morse_fslp(k: usize) -> (Vec<WireOp>, i32) {
    let mut words = vec![
        WireOp::Id,         // 0
        WireOp::X,          // 1 = X_0, -1 = x_0
        WireOp::Lift(1),    // 2 = g0 = X_1 (slot 1: push 0)
        WireOp::Cat(-1, 2), // 3 = g1 = x_0 ; X_1 (slot 1: push 1; sends 1 -> (1, "0"))
    ];
    let mut a_id = 2i32;
    let mut b_id = 3i32;
    for _ in 0..k {
        let na = words.len() as i32;
        words.push(WireOp::Cat(b_id, a_id));
        let nb = words.len() as i32;
        words.push(WireOp::Cat(a_id, b_id));
        a_id = na;
        b_id = nb;
    }
    let mid_g = words.len() as i32;
    words.push(WireOp::Cat(3, a_id));
    let c1 = words.len() as i32;
    words.push(WireOp::Cat(mid_g, -a_id));
    let c2 = words.len() as i32;
    words.push(WireOp::Cat(c1, -3));
    let final_g = words.len() as i32;
    words.push(WireOp::Cat(c2, 1));
    (words, final_g)
}

/// `60C` Aperiodic Sturmian Fibonacci `F`-SLP (`Fib_k` bitstring pushed onto slot 1, cancelled to `1/2`).
pub fn build_fibonacci_fslp(k: usize) -> (Vec<WireOp>, i32) {
    let mut words = vec![
        WireOp::Id,         // 0
        WireOp::X,          // 1 = X_0, -1 = x_0
        WireOp::Lift(1),    // 2 = g0 (push 0)
        WireOp::Cat(-1, 2), // 3 = g1 (push 1; sends 1 -> (1, "0"))
    ];
    let mut f0 = 2i32;
    let mut f1 = 3i32;
    for _ in 0..k {
        let nxt = words.len() as i32;
        words.push(WireOp::Cat(f0, f1));
        f0 = f1;
        f1 = nxt;
    }
    let mid_g = words.len() as i32;
    words.push(WireOp::Cat(3, f1));
    let c1 = words.len() as i32;
    words.push(WireOp::Cat(mid_g, -f1));
    let c2 = words.len() as i32;
    words.push(WireOp::Cat(c1, -3));
    let final_g = words.len() as i32;
    words.push(WireOp::Cat(c2, 1));
    (words, final_g)
}

/// `60C` `ExpDfwd(k)` `F`-SLP: outputs `(1, 0^{2^k})` (`d_fwd = 2^k = 1.07B` at `k = 30`).
pub fn build_exp_dfwd_fslp(k: usize) -> (Vec<WireOp>, i32) {
    let mut words = vec![WireOp::Id, WireOp::X];
    let mut cur = 1i32;
    for _ in 0..k {
        let nxt = words.len() as i32;
        words.push(WireOp::Cat(cur, cur));
        cur = nxt;
    }
    let lid = words.len() as i32;
    words.push(WireOp::Lift(cur));
    let gp = words.len() as i32;
    words.push(WireOp::Cat(-1, lid));
    (words, gp)
}

// =============================================================================
// 6D. Exact Safe-Rust `s8` Operational Net Driven by `DetLCBitDyadic` (`60C` + `60D`)
// =============================================================================

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum S8Tag {
    L,
    A,
    P,
    N,
    Ep,
    En,
    H,
    K,
}

impl S8Tag {
    #[inline(always)]
    pub const fn is_pos(self) -> bool {
        matches!(self, Self::L | Self::P | Self::Ep | Self::H)
    }

    #[inline(always)]
    pub const fn aux_pols(self) -> &'static [bool] {
        match self {
            Self::L => &[true, false],
            Self::A => &[false, true],
            Self::P => &[false, false],
            Self::N => &[true, true],
            Self::Ep | Self::En => &[],
            Self::H => &[false],
            Self::K => &[true],
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum S8Loc {
    Root,
    Nd(u32),
    Sk(u32),
}

impl S8Loc {
    #[inline(always)]
    const fn is_sock(self) -> bool {
        matches!(self, Self::Sk(_))
    }
}

pub type S8Port = (S8Loc, u8);

#[derive(Copy, Clone, Debug)]
pub struct S8Node {
    pub nid: u32,
    pub tag: S8Tag,
    pub fw: i32,
    pub orig: u32,
}

#[derive(Clone, Debug)]
pub struct S8PosFanSnapshot {
    pub nid: u32,
    pub wire: i32,
    pub w_one: (u64, u32),
    pub beta_p: (u64, u32),
    pub fan_pt: (u64, u32),
    pub w_beta_p: (u64, u32),
}

#[derive(Clone, Debug)]
pub struct S8HeadPnSnapshot {
    pub comm_count: u64,
    pub p: (u64, u32),
    pub q: (u64, u32),
    pub w_beta_u: (u64, u32),
    pub beta_v: (u64, u32),
    pub g1: (u64, u32),
    pub gi: (u64, u32),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct S8SingleLSnapshot {
    pub halted: bool,
    pub comm_count: u64,
    pub root_vals: [(u64, u32); 4],
    pub loop_vals: [(u64, u32); 4],
}

/// Exact mirror of Lean 62D `s8HeadBetaInspect`: captures head `L >< A` beta pair `(i, j, w(1), cut=B(1), t1=B(1 + w^{-1}(1)))`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct S8HeadBetaSnapshot {
    pub i: u32,
    pub j: u32,
    pub w_one: (u64, u32),
    pub cut: (u64, u32),
    pub t1: (u64, u32),
}

#[derive(Clone, Debug, Default)]
pub struct S8InvariantAudit {
    pub pos_fans_checked: u64,
    pub pos_fan_beta_violations: u64,
    pub pos_fan_wire_beta_violations: u64,
    pub lam_binders_checked: u64,
    pub lam_binder_violations: u64,
    pub pn_comms_checked: u64,
    pub fan_interval_disjoint_violations: u64,
}

/// Exact safe-Rust mirror of Lean 60D `S8Net` (`s8CompileNet`/`s8FirePair`) + `60C` `DetLCBitPieceEvaluator`,
/// with optional lockstep `RleStackEvaluator` cross-check and `60D` operational invariant checks!
pub struct DetLCBitOpNet {
    pub beta_free: bool,
    pub words: WireDag,
    pub eval: DetLCBitPieceEvaluator,
    pub rle_eval: Option<RleStackEvaluator>,
    pub rle_cap_runs: usize,
    pub rle_skipped: bool,
    pub nodes: BTreeMap<u32, S8Node>,
    pub mates: BTreeMap<S8Port, (S8Port, i32)>,
    pub todo: VecDeque<(u32, u32)>,
    next_nid: u32,
    next_orig: u32,
    pub steps: u64,
    pub pns: u64,
    pub same_orig_pns: u64,
    pub same_orig_comms: u64,
    pub comm_count: u64,
    pub ann_count: u64,
    pub mismatches: u64,
    pub max_dfwd: FlatLen,
    pub max_detlc_pt_dag: usize,
    pub max_detlc_trace_dag: usize,
    pub max_detlc_trace_same_o: usize,
    pub max_detlc_query_ops: u64,
    pub max_rle_sep: usize,
    pub max_rle_trace: usize,
    pub inv_audit: S8InvariantAudit,
}

impl DetLCBitOpNet {
    pub fn compile_term(
        arena: &TermArena,
        root: TermId,
        beta_free: bool,
        merge_intervals: bool,
        enable_rle_crosscheck: bool,
    ) -> Self {
        let mut net = Self {
            beta_free,
            words: WireDag::new(),
            eval: DetLCBitPieceEvaluator::new(merge_intervals),
            rle_eval: if enable_rle_crosscheck {
                Some(RleStackEvaluator::new())
            } else {
                None
            },
            rle_cap_runs: 100_000,
            rle_skipped: false,
            nodes: BTreeMap::new(),
            mates: BTreeMap::new(),
            todo: VecDeque::new(),
            next_nid: 0,
            next_orig: 1,
            steps: 0,
            pns: 0,
            same_orig_pns: 0,
            same_orig_comms: 0,
            comm_count: 0,
            ann_count: 0,
            mismatches: 0,
            max_dfwd: FlatLen::ZERO,
            max_detlc_pt_dag: 0,
            max_detlc_trace_dag: 0,
            max_detlc_trace_same_o: 0,
            max_detlc_query_ops: 0,
            max_rle_sep: 0,
            max_rle_trace: 0,
            inv_audit: S8InvariantAudit::default(),
        };
        let mut fresh_sk = 0u32;
        let mut arcs: Vec<(S8Port, S8Port, i32)> = Vec::new();
        let (root_p, _vs) = net.compile_go(arena, root, &mut fresh_sk, &mut arcs);
        let ki = net.alloc_node(S8Tag::K, WireDag::ID, 0);
        arcs.push(((S8Loc::Nd(ki), 0), root_p, WireDag::ID));
        arcs.push(((S8Loc::Root, 0), (S8Loc::Nd(ki), 1), WireDag::ID));
        // Reverse arcs to mirror Lean's head-prepended list `foldl` order identically!
        arcs.reverse();
        net.splice_arcs(&arcs);
        net
    }

    pub fn next_nid(&self) -> u32 {
        self.next_nid
    }

    fn alloc_node(&mut self, tag: S8Tag, fw: i32, orig: u32) -> u32 {
        let nid = self.next_nid;
        self.next_nid += 1;
        self.nodes.insert(nid, S8Node { nid, tag, fw, orig });
        nid
    }

    fn fresh_orig(&mut self) -> u32 {
        let o = self.next_orig;
        self.next_orig += 1;
        o
    }

    fn compile_go(
        &mut self,
        arena: &TermArena,
        tid: TermId,
        fresh_sk: &mut u32,
        arcs: &mut Vec<(S8Port, S8Port, i32)>,
    ) -> (S8Port, Vec<(u32, S8Port, u64)>) {
        match arena.nodes[tid.0 as usize] {
            TermNode::Var(k) => {
                let sk = *fresh_sk;
                *fresh_sk += 1;
                let p = (S8Loc::Sk(sk), 0);
                (p, vec![(k, p, 0)])
            }
            TermNode::Lam(b) => {
                let (body_p, vs) = self.compile_go(arena, b, fresh_sk, arcs);
                let li = self.alloc_node(S8Tag::L, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(li), 2), body_p, WireDag::ID));
                if let Some(&(_, vp, k)) = vs.iter().find(|&&(j, _, _)| j == 0) {
                    let sh = self.words.raise0(k);
                    arcs.push(((S8Loc::Nd(li), 1), vp, sh));
                } else {
                    let ei = self.alloc_node(S8Tag::En, WireDag::ID, 0);
                    arcs.push(((S8Loc::Nd(li), 1), (S8Loc::Nd(ei), 0), WireDag::ID));
                }
                let vs_next: Vec<(u32, S8Port, u64)> = vs
                    .into_iter()
                    .filter_map(|(j, p, h)| if j == 0 { None } else { Some((j - 1, p, h + 1)) })
                    .collect();
                ((S8Loc::Nd(li), 0), vs_next)
            }
            TermNode::App(f, a) => {
                let (fn_p, vf) = self.compile_go(arena, f, fresh_sk, arcs);
                let (arg_p, va) = self.compile_go(arena, a, fresh_sk, arcs);
                let ai = self.alloc_node(S8Tag::A, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(ai), 1), arg_p, WireDag::ID));
                arcs.push(((S8Loc::Nd(ai), 0), fn_p, WireDag::ID));

                let mut vs_final: Vec<(u32, S8Port, u64)> = vf
                    .iter()
                    .copied()
                    .filter(|&(k, _, _)| !va.iter().any(|&(j, _, _)| j == k))
                    .collect();
                for (j, p, k) in va {
                    if let Some(&(_, q, h)) = vf.iter().find(|&&(jj, _, _)| jj == j) {
                        let fw = self.words.raise0(j as u64);
                        let orig = self.fresh_orig();
                        let di = self.alloc_node(S8Tag::N, fw, orig);
                        let sh_k = self.words.raise0(k);
                        let sh_h = self.words.raise0(h);
                        arcs.push(((S8Loc::Nd(di), 2), p, sh_k));
                        arcs.push(((S8Loc::Nd(di), 1), q, sh_h));
                        vs_final.insert(0, (j, (S8Loc::Nd(di), 0), 0));
                    } else {
                        vs_final.insert(0, (j, p, k));
                    }
                }
                ((S8Loc::Nd(ai), 2), vs_final)
            }
        }
    }

    fn link_ports(&mut self, a: S8Port, b: S8Port, w: i32) {
        if a == b {
            return;
        }
        self.mates.insert(a, (b, w));
        self.mates.insert(b, (a, WireDag::inv(w)));
        if let ((S8Loc::Nd(i), 0), (S8Loc::Nd(j), 0)) = (a, b) {
            if let Some(ni) = self.nodes.get(&i) {
                if ni.tag.is_pos() {
                    self.todo.push_back((i, j));
                } else {
                    self.todo.push_back((j, i));
                }
            }
        }
    }

    fn splice_arcs(&mut self, arcs: &[(S8Port, S8Port, i32)]) {
        let mut sock_arcs = Vec::new();
        for &(a, b, w) in arcs {
            if !a.0.is_sock() && !b.0.is_sock() {
                self.link_ports(a, b, w);
            } else {
                sock_arcs.push((a, b, w));
            }
        }
        if sock_arcs.is_empty() {
            return;
        }
        let mut adj: BTreeMap<S8Port, Vec<(S8Port, i32)>> = BTreeMap::new();
        let mut starts: Vec<(S8Port, S8Port, i32)> = Vec::new();
        // Mirror Lean `s8BuildAdj` (`foldl` prepending `(a,b,w) :: (b,a,inv w) :: acc`),
        // which reverses `sockArcs` and places `(a,b)` before `(b,a)` at each reversed step!
        for &(a, b, w) in sock_arcs.iter().rev() {
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, WireDag::inv(w)));
            if !a.0.is_sock() {
                starts.push((a, b, w));
            }
            if !b.0.is_sock() {
                starts.push((b, a, WireDag::inv(w)));
            }
        }
        for (a, mut cur, mut w) in starts {
            if self.mates.contains_key(&a) {
                continue;
            }
            let mut prev = a;
            while cur.0.is_sock() {
                let next_opt = adj.get(&cur).and_then(|v| {
                    v.iter().copied().find(|&(dst, _)| dst != prev)
                });
                match next_opt {
                    Some((dst, v_w)) => {
                        w = self.words.cat(w, v_w);
                        prev = cur;
                        cur = dst;
                    }
                    None => break,
                }
            }
            self.link_ports(a, cur, w);
        }
    }

    fn lift_aux(
        &mut self,
        i: u32,
        j: u32,
        x: u32,
        tag: S8Tag,
        arcs: &mut Vec<(S8Port, S8Port, i32)>,
    ) {
        let arity = tag.aux_pols().len();
        for idx in 0..arity {
            let k = (idx + 1) as u8;
            let pk = (S8Loc::Nd(x), k);
            if let Some((yh, v)) = self.mates.remove(&pk) {
                self.mates.remove(&yh);
                let dst = match yh {
                    (S8Loc::Nd(yid), yp) if yid == i || yid == j => (S8Loc::Sk(yid), yp),
                    other => other,
                };
                arcs.push(((S8Loc::Sk(x), k), dst, v));
            }
        }
    }

    /// Evaluates one FIFO reduction step; returns `false` if halted.
    pub fn step(&mut self, check_invariants: bool) -> bool {
        if check_invariants {
            self.check_60d_invariants_now();
        }
        let Some((i, j)) = self.todo.pop_front() else {
            return false;
        };
        let (Some(&ni), Some(&nj)) = (self.nodes.get(&i), self.nodes.get(&j)) else {
            return true;
        };
        let Some(&(mate_p, w)) = self.mates.get(&(S8Loc::Nd(i), 0)) else {
            return true;
        };
        debug_assert_eq!(mate_p, (S8Loc::Nd(j), 0));
        self.steps += 1;

        let a = ni.tag;
        let wa = ni.fw;
        let oa = ni.orig;
        let b = nj.tag;
        let wb = nj.fw;
        let ob = nj.orig;

        // Pre-compute `PN` decision (and optional `RleStackEvaluator` + `60D` FanIntervalDisjoint check!)
        let mut pn_is_ann = false;
        if a == S8Tag::P && b == S8Tag::N {
            self.pns += 1;
            let is_same_o = oa != 0 && oa == ob;
            if is_same_o {
                self.same_orig_pns += 1;
            }
            let wa_w = self.words.cat(wa, w);
            let g = self.words.cat(wa_w, WireDag::inv(wb));
            let res = self.eval.eval_online_at_one(&self.words.ops, g);
            let ord = self.eval.st.compare_to_one(res.pt);
            if !self.eval.st.is_canonical_bit_rope(res.pt.frac) {
                self.mismatches += 1;
            }
            let df = self.eval.st.frac_len(res.pt.frac);
            if df > self.max_dfwd {
                self.max_dfwd = df;
            }
            if res.max_pt_dag_nodes > self.max_detlc_pt_dag {
                self.max_detlc_pt_dag = res.max_pt_dag_nodes;
            }
            if res.max_trace_dag_nodes > self.max_detlc_trace_dag {
                self.max_detlc_trace_dag = res.max_trace_dag_nodes;
            }
            if is_same_o && res.max_trace_dag_nodes > self.max_detlc_trace_same_o {
                self.max_detlc_trace_same_o = res.max_trace_dag_nodes;
            }
            if res.piece_ops > self.max_detlc_query_ops {
                self.max_detlc_query_ops = res.piece_ops;
            }

            if !self.rle_skipped {
                if let Some(ref mut rev) = self.rle_eval {
                    let rr = rev.eval_online_at_one(&self.words.ops, g);
                    let ord_r = rle_compare_to_one(&rr.pt);
                    if ord_r != ord {
                        self.mismatches += 1;
                    }
                    let df_r = rle_d_fwd(&rr.pt.1);
                    if df.fits_u64() && (df.as_u64() as u128) != df_r {
                        self.mismatches += 1;
                    }
                    if df_r <= 50_000 && self.eval.st.to_rle(res.pt) != rr.pt {
                        self.mismatches += 1;
                    }
                    if rr.pt.1.len() > self.max_rle_sep {
                        self.max_rle_sep = rr.pt.1.len();
                    }
                    if rr.max_trace_runs > self.max_rle_trace {
                        self.max_rle_trace = rr.max_trace_runs;
                    }
                    if rr.max_trace_runs > self.rle_cap_runs {
                        self.rle_skipped = true;
                    }
                }
            }

            pn_is_ann = ord == Ordering::Equal;
            if !pn_is_ann {
                if is_same_o {
                    self.same_orig_comms += 1;
                }
                if check_invariants {
                    self.inv_audit.pn_comms_checked += 1;
                    let half = self.eval.st.from_dyadic(1, 1);
                    let p_pt = self.eval.eval_online_at_one(&self.words.ops, wa_w).pt;
                    let q_pt = self.eval.eval_online_at_one(&self.words.ops, wb).pt;
                    let wbu = self.eval.eval_online_at_pt(&self.words.ops, wa_w, half).pt;
                    let bv = self.eval.eval_online_at_pt(&self.words.ops, wb, half).pt;
                    let ok = match self.eval.st.cmp_points(p_pt, q_pt) {
                        Ordering::Less => {
                            self.eval.st.cmp_points(p_pt, bv) != Ordering::Greater
                                && self.eval.st.compare_to_one(bv) != Ordering::Less
                                && self.eval.st.compare_to_one(wbu) != Ordering::Less
                        }
                        Ordering::Greater => {
                            self.eval.st.cmp_points(q_pt, wbu) != Ordering::Greater
                                && self.eval.st.compare_to_one(wbu) != Ordering::Less
                        }
                        Ordering::Equal => false,
                    };
                    if !ok {
                        self.inv_audit.fan_interval_disjoint_violations += 1;
                    }
                }
            }
        }

        // Remove active pair & lift auxiliary ports to sockets
        self.nodes.remove(&i);
        self.nodes.remove(&j);
        self.mates.remove(&(S8Loc::Nd(i), 0));
        self.mates.remove(&(S8Loc::Nd(j), 0));
        let mut arcs: Vec<(S8Port, S8Port, i32)> = Vec::new();
        self.lift_aux(i, j, i, a, &mut arcs);
        self.lift_aux(i, j, j, b, &mut arcs);
        let l1 = (S8Loc::Sk(i), 1);
        let l2 = (S8Loc::Sk(i), 2);
        let r1 = (S8Loc::Sk(j), 1);
        let r2 = (S8Loc::Sk(j), 2);

        if a == S8Tag::Ep || b == S8Tag::En {
            let (ends, pols) = if a == S8Tag::Ep {
                ([r1, r2], b.aux_pols())
            } else {
                ([l1, l2], a.aux_pols())
            };
            for (&x, &pol) in ends.iter().zip(pols.iter()) {
                let tg = if pol { S8Tag::Ep } else { S8Tag::En };
                let ni = self.alloc_node(tg, WireDag::ID, 0);
                arcs.push((x, (S8Loc::Nd(ni), 0), WireDag::ID));
            }
        } else if (a == S8Tag::L && b == S8Tag::A)
            || (a == S8Tag::H && b == S8Tag::K)
            || (a == S8Tag::P && b == S8Tag::N && pn_is_ann)
        {
            let v = if a == S8Tag::L && b == S8Tag::A {
                if self.beta_free {
                    self.words.bridge(w, false)
                } else {
                    let r = self.eval.eval_online_at_one(&self.words.ops, w);
                    let bit = self.eval.st.compare_to_one(r.pt) != Ordering::Greater;
                    self.words.bridge(w, bit)
                }
            } else {
                w
            };
            if a == S8Tag::H {
                arcs.push((l1, r1, v));
            } else {
                arcs.push((l2, r2, v));
                arcs.push((l1, r1, v));
            }
            if a == S8Tag::P && b == S8Tag::N {
                self.ann_count += 1;
            }
        } else if a == S8Tag::L && b == S8Tag::K {
            let h = self.alloc_node(S8Tag::L, WireDag::ID, 0);
            let x = self.alloc_node(S8Tag::H, WireDag::ID, 0);
            let y = self.alloc_node(S8Tag::K, WireDag::ID, 0);
            arcs.push(((S8Loc::Nd(y), 1), (S8Loc::Nd(h), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(x), 1), (S8Loc::Nd(h), 1), WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(y), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(x), 0), WireDag::ID));
            arcs.push(((S8Loc::Nd(h), 0), r1, w));
        } else if a == S8Tag::H {
            let h = self.alloc_node(b, wb, ob);
            arcs.push((l1, (S8Loc::Nd(h), 0), w));
            let ends = [r1, r2];
            for (idx, (&rk, &pol)) in ends.iter().zip(b.aux_pols().iter()).enumerate() {
                let vtg = if pol { S8Tag::H } else { S8Tag::K };
                let ni = self.alloc_node(vtg, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(h), (idx + 1) as u8), (S8Loc::Nd(ni), 1), WireDag::ID));
                arcs.push(((S8Loc::Nd(ni), 0), rk, WireDag::ID));
            }
        } else if a == S8Tag::P && b == S8Tag::K {
            let h = self.alloc_node(S8Tag::K, WireDag::ID, 0);
            let g = self.alloc_node(S8Tag::K, WireDag::ID, 0);
            let v = self.alloc_node(S8Tag::P, wa, oa);
            arcs.push(((S8Loc::Nd(g), 1), (S8Loc::Nd(v), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(h), 1), (S8Loc::Nd(v), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(v), 0), r1, w));
            arcs.push((l2, (S8Loc::Nd(g), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(h), 0), WireDag::ID));
        } else if a == S8Tag::P && b == S8Tag::N {
            let u = self.words.cat(wb, WireDag::inv(w));
            let v = self.words.cat(wa, w);
            let c0 = self.alloc_node(S8Tag::N, u, ob);
            let c1 = self.alloc_node(S8Tag::N, u, ob);
            let f0 = self.alloc_node(S8Tag::P, v, oa);
            let f1 = self.alloc_node(S8Tag::P, v, oa);
            arcs.push(((S8Loc::Nd(c1), 2), (S8Loc::Nd(f1), 2), w));
            arcs.push(((S8Loc::Nd(c1), 1), (S8Loc::Nd(f0), 2), w));
            arcs.push(((S8Loc::Nd(c0), 2), (S8Loc::Nd(f1), 1), w));
            arcs.push(((S8Loc::Nd(c0), 1), (S8Loc::Nd(f0), 1), w));
            arcs.push(((S8Loc::Nd(f1), 0), r2, WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 0), r1, WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(c1), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(c0), 0), WireDag::ID));
            self.comm_count += 1;
        } else if a == S8Tag::P && b == S8Tag::A {
            let v = self.words.cat(wa, w);
            let c0 = self.alloc_node(S8Tag::A, WireDag::ID, 0);
            let c1 = self.alloc_node(S8Tag::A, WireDag::ID, 0);
            let f0 = self.alloc_node(S8Tag::N, v, oa);
            let f1 = self.alloc_node(S8Tag::P, v, oa);
            arcs.push(((S8Loc::Nd(c1), 2), (S8Loc::Nd(f1), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(c1), 1), (S8Loc::Nd(f0), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(c0), 2), (S8Loc::Nd(f1), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(c0), 1), (S8Loc::Nd(f0), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(f1), 0), r2, WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 0), r1, WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(c1), 0), w));
            arcs.push((l1, (S8Loc::Nd(c0), 0), w));
        } else if a == S8Tag::L && b == S8Tag::N {
            let inner = self.words.cat(wb, WireDag::inv(w));
            let lifted = self.words.lift(inner);
            let v = self.words.cat(WireDag::X_INV, lifted);
            let c0 = self.alloc_node(S8Tag::L, WireDag::ID, 0);
            let c1 = self.alloc_node(S8Tag::L, WireDag::ID, 0);
            let f0 = self.alloc_node(S8Tag::P, v, ob);
            let f1 = self.alloc_node(S8Tag::N, v, ob);
            arcs.push(((S8Loc::Nd(f1), 2), (S8Loc::Nd(c1), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(f1), 1), (S8Loc::Nd(c0), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 2), (S8Loc::Nd(c1), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 1), (S8Loc::Nd(c0), 1), WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(f1), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(f0), 0), WireDag::ID));
            arcs.push(((S8Loc::Nd(c1), 0), r2, w));
            arcs.push(((S8Loc::Nd(c0), 0), r1, w));
        }

        arcs.reverse();
        self.splice_arcs(&arcs);
        true
    }

    pub fn run_steps(&mut self, max_steps: u64, check_invariants: bool) {
        for _ in 0..max_steps {
            if !self.step(check_invariants) {
                break;
            }
        }
        if check_invariants {
            self.check_60d_invariants_now();
        }
    }

    /// Checks Sprint `60D` `PosFanBetaGeOne`, `PosFanWireBetaGeOne`, & `LamBinderWireGeOne` on live net!
    pub fn check_60d_invariants_now(&mut self) {
        let half = self.eval.st.from_dyadic(1, 1);
        let snap: Vec<(u32, S8Tag, i32, Option<i32>, Option<i32>)> = self
            .nodes
            .values()
            .map(|nd| {
                let w0 = self.mates.get(&(S8Loc::Nd(nd.nid), 0)).map(|x| x.1);
                let w1 = self.mates.get(&(S8Loc::Nd(nd.nid), 1)).map(|x| x.1);
                (nd.nid, nd.tag, nd.fw, w0, w1)
            })
            .collect();
        for (_nid, tag, fw, w0, w1) in snap {
            if tag == S8Tag::P {
                self.inv_audit.pos_fans_checked += 1;
                let beta = self.eval.eval_online_at_pt(&self.words.ops, fw, half).pt;
                if self.eval.st.compare_to_one(beta) == Ordering::Less {
                    self.inv_audit.pos_fan_beta_violations += 1;
                }
                if let Some(w) = w0 {
                    let w_beta = self.eval.eval_online_at_pt(&self.words.ops, w, beta).pt;
                    if self.eval.st.compare_to_one(w_beta) == Ordering::Less {
                        self.inv_audit.pos_fan_wire_beta_violations += 1;
                    }
                }
            } else if tag == S8Tag::L {
                if let Some(w) = w1 {
                    self.inv_audit.lam_binders_checked += 1;
                    let w_one = self.eval.eval_online_at_one(&self.words.ops, w).pt;
                    if self.eval.st.compare_to_one(w_one) == Ordering::Less {
                        self.inv_audit.lam_binder_violations += 1;
                    }
                }
            }
        }
    }

    /// Exact mirror of Lean 60D `s8InspectPosFans`.
    pub fn inspect_pos_fans(&mut self) -> Vec<S8PosFanSnapshot> {
        let half = self.eval.st.from_dyadic(1, 1);
        let p_nodes: Vec<(u32, i32, i32)> = self
            .nodes
            .values()
            .filter(|nd| nd.tag == S8Tag::P)
            .filter_map(|nd| {
                self.mates
                    .get(&(S8Loc::Nd(nd.nid), 0))
                    .map(|&(_, w)| (nd.nid, nd.fw, w))
            })
            .collect();
        let mut out = Vec::with_capacity(p_nodes.len());
        for (nid, fw, w) in p_nodes {
            let w_one_pt = self.eval.eval_online_at_one(&self.words.ops, w).pt;
            let beta_pt = self.eval.eval_online_at_pt(&self.words.ops, fw, half).pt;
            let fan_pt = self.eval.eval_online_at_one(&self.words.ops, fw).pt;
            let w_beta_pt = self.eval.eval_online_at_pt(&self.words.ops, w, beta_pt).pt;
            out.push(S8PosFanSnapshot {
                nid,
                wire: w,
                w_one: self.eval.st.to_dyadic_u64(w_one_pt).unwrap(),
                beta_p: self.eval.st.to_dyadic_u64(beta_pt).unwrap(),
                fan_pt: self.eval.st.to_dyadic_u64(fan_pt).unwrap(),
                w_beta_p: self.eval.st.to_dyadic_u64(w_beta_pt).unwrap(),
            });
        }
        out
    }

    /// Exact mirror of Lean 60D `s8HeadPNInspect`.
    pub fn inspect_head_pn(&mut self) -> Option<S8HeadPnSnapshot> {
        let &(i, j) = self.todo.front()?;
        let ni = *self.nodes.get(&i)?;
        let nj = *self.nodes.get(&j)?;
        if ni.tag != S8Tag::P || nj.tag != S8Tag::N {
            return None;
        }
        let &(_, w) = self.mates.get(&(S8Loc::Nd(i), 0))?;
        let half = self.eval.st.from_dyadic(1, 1);
        let wa_w = self.words.cat(ni.fw, w);
        let p_pt = self.eval.eval_online_at_one(&self.words.ops, wa_w).pt;
        let q_pt = self.eval.eval_online_at_one(&self.words.ops, nj.fw).pt;
        let wbu_pt = self.eval.eval_online_at_pt(&self.words.ops, wa_w, half).pt;
        let bv_pt = self.eval.eval_online_at_pt(&self.words.ops, nj.fw, half).pt;
        let g1_pt = self
            .eval
            .eval_online_at_pt(&self.words.ops, WireDag::inv(nj.fw), p_pt)
            .pt;
        let gi_pt = self
            .eval
            .eval_online_at_pt(&self.words.ops, WireDag::inv(wa_w), q_pt)
            .pt;
        Some(S8HeadPnSnapshot {
            comm_count: self.comm_count,
            p: self.eval.st.to_dyadic_u64(p_pt)?,
            q: self.eval.st.to_dyadic_u64(q_pt)?,
            w_beta_u: self.eval.st.to_dyadic_u64(wbu_pt)?,
            beta_v: self.eval.st.to_dyadic_u64(bv_pt)?,
            g1: self.eval.st.to_dyadic_u64(g1_pt)?,
            gi: self.eval.st.to_dyadic_u64(gi_pt)?,
        })
    }

    /// Exact mirror of Lean 60D `s8SingleLInspect` at 4 dyadic probes `(num, exp2)`.
    pub fn inspect_single_l(&mut self, pts: [(u64, u32); 4]) -> Option<S8SingleLSnapshot> {
        if self.nodes.len() != 1 {
            return None;
        }
        let nd = *self.nodes.values().next()?;
        if nd.tag != S8Tag::L {
            return None;
        }
        let &(_, wr) = self.mates.get(&(S8Loc::Root, 0))?;
        let &(dst, wl) = self.mates.get(&(S8Loc::Nd(nd.nid), 1))?;
        if dst != (S8Loc::Nd(nd.nid), 2) {
            return None;
        }
        let mut root_vals = [(0u64, 0u32); 4];
        let mut loop_vals = [(0u64, 0u32); 4];
        for idx in 0..4 {
            let p = self.eval.st.from_dyadic(pts[idx].0, pts[idx].1);
            let rv = self.eval.eval_online_at_pt(&self.words.ops, wr, p).pt;
            let lv = self.eval.eval_online_at_pt(&self.words.ops, wl, p).pt;
            root_vals[idx] = self.eval.st.to_dyadic_u64(rv)?;
            loop_vals[idx] = self.eval.st.to_dyadic_u64(lv)?;
        }
        Some(S8SingleLSnapshot {
            halted: self.todo.is_empty(),
            comm_count: self.comm_count,
            root_vals,
            loop_vals,
        })
    }

    /// Exact mirror of Lean 62D `s8HeadBetaInspect` for the head `L >< A` beta pair!
    pub fn inspect_head_beta(&mut self) -> Option<S8HeadBetaSnapshot> {
        let &(i, j) = self.todo.front()?;
        let ni = *self.nodes.get(&i)?;
        let nj = *self.nodes.get(&j)?;
        if ni.tag != S8Tag::L || nj.tag != S8Tag::A {
            return None;
        }
        let &(_, w) = self.mates.get(&(S8Loc::Nd(i), 0))?;
        let w_one_pt = self.eval.eval_online_at_one(&self.words.ops, w).pt;
        let bit = if self.beta_free {
            false
        } else {
            self.eval.st.compare_to_one(w_one_pt) != Ordering::Greater
        };
        let b_wire = self.words.bridge(w, bit);
        let cut_pt = self.eval.eval_online_at_one(&self.words.ops, b_wire).pt;
        let w_inv_one = self
            .eval
            .eval_online_at_one(&self.words.ops, WireDag::inv(w))
            .pt;
        let one_plus_winv1 = DetLCBitPoint {
            slot: w_inv_one.slot + 1,
            frac: w_inv_one.frac,
        };
        let t1_pt = self
            .eval
            .eval_online_at_pt(&self.words.ops, b_wire, one_plus_winv1)
            .pt;
        Some(S8HeadBetaSnapshot {
            i,
            j,
            w_one: self.eval.st.to_dyadic_u64(w_one_pt)?,
            cut: self.eval.st.to_dyadic_u64(cut_pt)?,
            t1: self.eval.st.to_dyadic_u64(t1_pt)?,
        })
    }
}

// =============================================================================
// 7. Sprint 62C / 63F: Unified Shared-Arena `F_2` Lohrey + `FusedDetLCRangeTable`
//    (`DetLCBitDyadic` + `lift_peel` + Interval Coalescing + `FixedGermJump` +
//     `PeriodicOrbitJump` + `ScaleOrbitJump` + ALL 8 Abstract Exponential Separators!)
//    ZERO Randomness | ZERO Hashing | ZERO `unsafe` | ZERO External Crates!
// =============================================================================

/// Exact Lean-proved `ConcreteCV` constant (`lcpNodeBudget B H <= 2660 * (B + H + 1)^4`).
pub const CONCRETE_CV_CNODE: u64 = 2660;

#[inline(always)]
pub const fn cv_nat_log2(n: u64) -> u64 {
    if n <= 1 {
        0
    } else {
        (u64::BITS - 1 - n.leading_zeros()) as u64
    }
}

/// Exact mirror of Lean `cvRounds`: adaptive Cole–Vishkin rounds reducing `< 2^bits` to `< 6` colors.
#[inline]
pub const fn cv_rounds_for_bits(bits: u64) -> u64 {
    let mut b = if bits < 3 { 3 } else { bits };
    let mut r = 0u64;
    while b > 3 {
        r += 1;
        let v = 2 * b - 1;
        b = (u64::BITS - v.leading_zeros()) as u64;
    }
    r + 1
}

#[inline]
pub const fn concrete_cv_iter_nodes(b: u64, h: u64) -> u128 {
    (cv_rounds_for_bits(b) as u128 + 18) * (h as u128 + 35)
}

#[inline]
pub const fn concrete_cv_op_nodes(b: u64, h: u64) -> u128 {
    (h as u128 + 2) * concrete_cv_iter_nodes(b, h)
}

/// `66C` Zero-Allocation `detLCLCPTopDown` node budget (`lcpNodeBudget _B _H := 0`!).
#[inline]
pub const fn concrete_cv_lcp_nodes(_b: u64, _h: u64) -> u128 {
    0
}

#[inline]
pub const fn concrete_cv_fused_step_nodes(b: u64, h: u64, log_n: u64) -> u128 {
    (2 * log_n as u128 + 6) * concrete_cv_op_nodes(b, h) + concrete_cv_lcp_nodes(b, h) + 8
}

#[inline]
pub const fn lohrey_bits_exact(slp_len: u64) -> u64 {
    5 * cv_nat_log2(slp_len + 37) + 20
}

#[inline]
pub const fn concrete_cv_fused_bits(w_fused: u64, h_max: u64, log_n_max: u64, s_init: u64) -> u64 {
    let m = CONCRETE_CV_CNODE + w_fused + h_max + log_n_max + s_init + 37;
    7 * cv_nat_log2(m) + 26
}

/// Unified Shared-Arena `ConcreteCV` bitwidth `lohreyFusedBits(n, u)` covering BOTH
/// Tier-1 Lohrey `CompWP(F_2)` AND Tier-2 `FusedDetLCRangeTable` inside ONE shared arena!
#[inline]
pub const fn lohrey_fused_bits(
    n: u64,
    u: u64,
    slp_len: u64,
    w_fused: u64,
    h_max: u64,
    log_n_max: u64,
    s_init: u64,
) -> u64 {
    let slp_or_nu = {
        let nu = n + 3 * u;
        if slp_len > nu {
            slp_len
        } else {
            nu
        }
    };
    let b_loh = lohrey_bits_exact(slp_or_nu);
    let b_fus = concrete_cv_fused_bits(w_fused, h_max, log_n_max, s_init);
    if b_loh > b_fus {
        b_loh
    } else {
        b_fus
    }
}

/// Exact check of Lean's unified shared-arena bitwidth cap:
/// `s_init + w_fused * concrete_cv_fused_step_nodes(B, h_max, log_n_max) <= 2^B`!
#[inline]
pub fn check_concrete_cv_bitwidth_free(
    b_exact: u64,
    w_fused: u64,
    h_max: u64,
    log_n_max: u64,
    s_init: u64,
) -> bool {
    let lhs = s_init as u128 + (w_fused as u128) * concrete_cv_fused_step_nodes(b_exact, h_max, log_n_max);
    if b_exact >= 127 {
        true
    } else {
        lhs <= (1u128 << b_exact)
    }
}

// -----------------------------------------------------------------------------
// 7B. Shared-Arena Tier-1 Lohrey `CompWP(F_2)` Engine (`&mut TurboDetLC`)
// -----------------------------------------------------------------------------

/// Exact Lohrey `CompWP(F_2)` engine operating on an externally shared `&mut TurboDetLC` arena
/// (tagged with `DETLC_OWNER_LOHREY`)! Zero randomness, zero hashing, zero `unsafe`!
pub struct SharedLohreyF2Ops {
    pub track_sigma: bool,
    pub lcp_calls: u64,
    pub total_lcp_hops: u64,
    pub mul_calls: u64,
    pub max_reduced_len: FlatLen,
}

impl SharedLohreyF2Ops {
    pub fn new(track_sigma: bool) -> Self {
        Self {
            track_sigma,
            lcp_calls: 0,
            total_lcp_hops: 0,
            mul_calls: 0,
            max_reduced_len: FlatLen::ZERO,
        }
    }

    #[inline(always)]
    pub const fn empty(&self) -> DetLCF2Rope {
        DetLCF2Rope::EMPTY
    }

    pub fn pow_lit(&mut self, td: &mut TurboDetLC, lit: u32, cnt: FlatLen) -> DetLCF2Rope {
        if cnt.is_zero() {
            return DetLCF2Rope::EMPTY;
        }
        let prev = td.set_active_owner(DETLC_OWNER_LOHREY);
        let fwd = td.mk_run(lit, cnt);
        let rev_inv = td.mk_run(f2_lit_inv(lit), cnt);
        let (sigma, sigma_rev_inv) = if self.track_sigma {
            (
                td.mk_run(f2_lit_sigma(lit), cnt),
                td.mk_run(f2_lit_sigma(f2_lit_inv(lit)), cnt),
            )
        } else {
            (0, 0)
        };
        td.set_active_owner(prev);
        if cnt > self.max_reduced_len {
            self.max_reduced_len = cnt;
        }
        DetLCF2Rope {
            fwd,
            rev_inv,
            sigma,
            sigma_rev_inv,
        }
    }

    #[inline]
    pub fn single(&mut self, td: &mut TurboDetLC, lit: u32) -> DetLCF2Rope {
        self.pow_lit(td, lit, FlatLen::ONE)
    }

    pub fn mul(&mut self, td: &mut TurboDetLC, a: DetLCF2Rope, b: DetLCF2Rope) -> DetLCF2Rope {
        if a.fwd == 0 {
            return b;
        }
        if b.fwd == 0 {
            return a;
        }
        let prev = td.set_active_owner(DETLC_OWNER_LOHREY);
        self.mul_calls += 1;
        self.lcp_calls += 1;
        let (c, hops) = td.lcp_with_hops(a.rev_inv, b.fwd);
        self.total_lcp_hops += hops;
        let n_a = td.length(a.fwd);
        let n_b = td.length(b.fwd);
        let keep_a = n_a.sub_ref(&c);
        let keep_b = n_b.sub_ref(&c);
        let w00 = td.cut_concat(a.fwd, keep_a, b.fwd, c);
        let w01 = td.cut_concat(b.rev_inv, keep_b, a.rev_inv, c);
        let (w10, w11) = if self.track_sigma {
            (
                td.cut_concat(a.sigma, keep_a, b.sigma, c),
                td.cut_concat(b.sigma_rev_inv, keep_b, a.sigma_rev_inv, c),
            )
        } else {
            (0, 0)
        };
        let ln = td.length(w00);
        td.set_active_owner(prev);
        if ln > self.max_reduced_len {
            self.max_reduced_len = ln;
        }
        DetLCF2Rope {
            fwd: w00,
            rev_inv: w01,
            sigma: w10,
            sigma_rev_inv: w11,
        }
    }

    /// Direct already-reduced `a^o · b^{-1} · a^{-o}` via `concat` (zero cancellation, exact `62C` mirror!).
    pub fn nielsen_atom(&mut self, td: &mut TurboDetLC, o: u64) -> DetLCF2Rope {
        if o == 0 {
            return self.single(td, F2_LIT_BI);
        }
        let prev = td.set_active_owner(DETLC_OWNER_LOHREY);
        let ap = td.mk_run_u64(F2_LIT_A, o);
        let am = td.mk_run_u64(F2_LIT_AI, o);
        let bp = td.mk_run_u64(F2_LIT_B, 1);
        let bm = td.mk_run_u64(F2_LIT_BI, 1);
        let tmp_m = td.concat(ap, bm);
        let w_bm = td.concat(tmp_m, am);
        let tmp_p = td.concat(ap, bp);
        let w_bp = td.concat(tmp_p, am);
        td.set_active_owner(prev);
        let ln = FlatLen::from_u64(2 * o + 1);
        if ln > self.max_reduced_len {
            self.max_reduced_len = ln;
        }
        DetLCF2Rope {
            fwd: w_bm,
            rev_inv: w_bp,
            sigma: w_bp,
            sigma_rev_inv: w_bm,
        }
    }

    pub fn semi_conj(&mut self, td: &mut TurboDetLC, h: DetLCF2Rope, l: DetLCF2Rope) -> DetLCF2Rope {
        let sl = l.sigma();
        let hl = self.mul(td, h, sl);
        self.mul(td, hl, h)
    }
}

/// Online zero-randomness `64C` Incremental `IncF2Inv` Lohrey `W = *_o C_2 ↪ F_2 ⋊_σ C_2`
/// tracker operating on the shared balanced-BST `&mut TurboDetLC` arena!
///
/// Maintains:
/// - Exact incremental `F2SlpGate` circuit log (`slp_log`) + incrementally reduced `gate_ropes`
///   via `inc_f2_add_gate` / `inc_f2_append_comm_conj` (ZERO batch `reduce_f2_slp` re-scans!),
/// - `O(1)` exact equality decision `inc_f2_decide_eq(i, j)` (`1` canonical root-ID compare),
/// - Direct parity oracle `verify_against_batch_lohrey(i, j)` against from-scratch `reduce_f2_slp`,
/// - Exact `f2_inc_detlc_ops` vs `63C` batch `f2_batch_63c_ops` speedup telemetry!
pub struct SharedOnlineLohreyTracker {
    pub eng: SharedLohreyF2Ops,
    pub node_rope: BTreeMap<u32, DetLCF2Rope>,
    pub node_gate: BTreeMap<u32, usize>,
    pub slp_log: Vec<F2SlpGate>,
    pub gate_ropes: Vec<DetLCF2Rope>,
    pub slp_gates: u64,
    pub pn_queries: u64,
    pub comm_conjs: u64,
    pub f2_inc_detlc_ops: u64,
    pub f2_inc_query_ops: u64,
    pub f2_batch_63c_ops: u64,
    pub o1_eq_mismatches: u64,
    pub mismatches: u64,
    pub leaks: u64,
}

impl SharedOnlineLohreyTracker {
    /// Incrementally evaluate and append a single `F2SlpGate` inside the shared `&mut TurboDetLC`
    /// arena (`DETLC_OWNER_LOHREY`) — exact safe-Rust mirror of `64C` Lean `incF2AddGate`!
    pub fn inc_f2_add_gate(&mut self, td: &mut TurboDetLC, g: F2SlpGate) -> (usize, DetLCF2Rope) {
        let ops0 = td.total_ops();
        let r = match g {
            F2SlpGate::Empty => self.eng.empty(),
            F2SlpGate::Lit(lit) => self.eng.single(td, lit),
            F2SlpGate::Cat(l, r) => {
                let rl = self.gate_ropes[l];
                let rr = self.gate_ropes[r];
                self.eng.mul(td, rl, rr)
            }
            F2SlpGate::Inv(u) => self.gate_ropes[u].rev_inv(),
            F2SlpGate::Sigma(u) => self.gate_ropes[u].sigma(),
        };
        self.f2_inc_detlc_ops += td.total_ops().saturating_sub(ops0);
        let idx = self.slp_log.len();
        self.slp_log.push(g);
        self.gate_ropes.push(r);
        self.slp_gates = self.slp_log.len() as u64;
        (idx, r)
    }

    /// Incrementally append a `dup_comm` semidirect conjugation `h · σ(l) · h` (`3` SLP gates:
    /// `Sigma` + `Cat` + `Cat`) — exact mirror of `64C` Lean `incF2AppendCommConj`!
    pub fn inc_f2_append_comm_conj(
        &mut self,
        td: &mut TurboDetLC,
        g_h: usize,
        g_l: usize,
    ) -> (usize, DetLCF2Rope) {
        let (g_sl, _) = self.inc_f2_add_gate(td, F2SlpGate::Sigma(g_l));
        let (g_hl, _) = self.inc_f2_add_gate(td, F2SlpGate::Cat(g_h, g_sl));
        self.inc_f2_add_gate(td, F2SlpGate::Cat(g_hl, g_h))
    }

    pub fn from_initial_nodes(td: &mut TurboDetLC, nodes: &BTreeMap<u32, S8Node>) -> Self {
        let mut tr = Self {
            eng: SharedLohreyF2Ops::new(true),
            node_rope: BTreeMap::new(),
            node_gate: BTreeMap::new(),
            slp_log: Vec::new(),
            gate_ropes: Vec::new(),
            slp_gates: 0,
            pn_queries: 0,
            comm_conjs: 0,
            f2_inc_detlc_ops: 0,
            f2_inc_query_ops: 0,
            f2_batch_63c_ops: 0,
            o1_eq_mismatches: 0,
            mismatches: 0,
            leaks: 0,
        };
        let push_slp_only = |tr: &mut Self, g: F2SlpGate, rope: DetLCF2Rope| -> usize {
            let idx = tr.slp_log.len();
            tr.slp_log.push(g);
            tr.gate_ropes.push(rope);
            tr.slp_gates = tr.slp_log.len() as u64;
            idx
        };
        let mut g_bi_opt: Option<usize> = None;
        let mut a_pows: Vec<usize> = Vec::new();
        let mut ai_pows: Vec<usize> = Vec::new();
        let mut rank = 0u64;
        for (&nid, nd) in nodes.iter() {
            if nd.tag == S8Tag::P || nd.tag == S8Tag::N {
                let ops0 = td.total_ops();
                let r = tr.eng.nielsen_atom(td, rank);
                tr.f2_inc_detlc_ops += td.total_ops().saturating_sub(ops0);
                let g_bi = match g_bi_opt {
                    Some(g) => g,
                    None => {
                        let g = push_slp_only(&mut tr, F2SlpGate::Lit(F2_LIT_BI), r);
                        g_bi_opt = Some(g);
                        g
                    }
                };
                let gid = if rank == 0 {
                    tr.gate_ropes[g_bi] = r;
                    g_bi
                } else {
                    if a_pows.is_empty() {
                        let ga = push_slp_only(&mut tr, F2SlpGate::Lit(F2_LIT_A), DetLCF2Rope::EMPTY);
                        let gai = push_slp_only(&mut tr, F2SlpGate::Lit(F2_LIT_AI), DetLCF2Rope::EMPTY);
                        a_pows.push(ga);
                        ai_pows.push(gai);
                    }
                    let need_bits = (u64::BITS - rank.leading_zeros()) as usize;
                    while a_pows.len() < need_bits {
                        let prev_a = *a_pows.last().unwrap();
                        let prev_ai = *ai_pows.last().unwrap();
                        let na = push_slp_only(&mut tr, F2SlpGate::Cat(prev_a, prev_a), DetLCF2Rope::EMPTY);
                        let nai = push_slp_only(&mut tr, F2SlpGate::Cat(prev_ai, prev_ai), DetLCF2Rope::EMPTY);
                        a_pows.push(na);
                        ai_pows.push(nai);
                    }
                    let mut g_ap: Option<usize> = None;
                    let mut g_aip: Option<usize> = None;
                    let mut rem = rank;
                    let mut b = 0usize;
                    while rem > 0 {
                        if (rem & 1) != 0 {
                            g_ap = Some(match g_ap {
                                None => a_pows[b],
                                Some(acc) => push_slp_only(&mut tr, F2SlpGate::Cat(acc, a_pows[b]), DetLCF2Rope::EMPTY),
                            });
                            g_aip = Some(match g_aip {
                                None => ai_pows[b],
                                Some(acc) => push_slp_only(&mut tr, F2SlpGate::Cat(acc, ai_pows[b]), DetLCF2Rope::EMPTY),
                            });
                        }
                        rem >>= 1;
                        b += 1;
                    }
                    let ga_o = g_ap.unwrap();
                    let gai_o = g_aip.unwrap();
                    let g_mid = push_slp_only(&mut tr, F2SlpGate::Cat(ga_o, g_bi), DetLCF2Rope::EMPTY);
                    push_slp_only(&mut tr, F2SlpGate::Cat(g_mid, gai_o), r)
                };
                tr.node_gate.insert(nid, gid);
                tr.node_rope.insert(nid, r);
                rank += 1;
            }
        }
        tr
    }

    /// `64C` `O(1)` incremental `F_2` equality decision (`1` canonical root-ID compare,
    /// ZERO batch `reduce_f2_slp` re-scan!). Records exact `f2_inc_query_ops` and `63C` batch baseline.
    #[inline]
    pub fn inc_f2_decide_eq(&mut self, i: u32, j: u32) -> bool {
        self.pn_queries += 1;
        self.f2_inc_query_ops += 1;
        self.f2_batch_63c_ops += self.f2_inc_detlc_ops.max(1);
        let (Some(&ri), Some(&rj)) = (self.node_rope.get(&i), self.node_rope.get(&j)) else {
            self.mismatches += 1;
            return false;
        };
        ri.fwd == rj.fwd
    }

    pub fn query_pn(&mut self, td: &mut TurboDetLC, i: u32, j: u32, verify_mul_inv: bool) -> bool {
        let eq_o1 = self.inc_f2_decide_eq(i, j);
        if verify_mul_inv {
            if let (Some(&ri), Some(&rj)) = (self.node_rope.get(&i), self.node_rope.get(&j)) {
                let prod = self.eng.mul(td, ri, rj.rev_inv());
                let eq_mul = prod.fwd == 0;
                if eq_o1 != eq_mul {
                    self.o1_eq_mismatches += 1;
                    self.mismatches += 1;
                }
            }
        }
        eq_o1
    }

    /// Direct parity cross-check against from-scratch batch `reduce_f2_slp(&self.slp_log)`!
    /// Returns `Some((inc_eq, batch_eq, batch_ops))` for live `P`/`N` nodes `i`, `j`.
    pub fn verify_against_batch_lohrey(&self, i: u32, j: u32) -> Option<(bool, bool, u64)> {
        let (&ri, &rj) = (self.node_rope.get(&i)?, self.node_rope.get(&j)?);
        let (&gi, &gj) = (self.node_gate.get(&i)?, self.node_gate.get(&j)?);
        let inc_eq = ri.fwd == rj.fwd;
        let (batch_eng, batch_vals) = reduce_f2_slp(&self.slp_log);
        let batch_eq = batch_vals[gi].fwd == batch_vals[gj].fwd;
        Some((inc_eq, batch_eq, batch_eng.store.total_ops()))
    }

    /// Exact speedup ratio of `64C` Incremental `IncF2Inv` vs `63C` Batch `reduce_f2_slp`!
    #[inline]
    pub fn f2_inc_vs_batch_speedup(&self) -> f64 {
        self.f2_batch_63c_ops as f64 / self.f2_inc_detlc_ops.max(1) as f64
    }

    pub fn check_clean(&mut self, td: &TurboDetLC, nid: u32) {
        if let Some(&r) = self.node_rope.get(&nid) {
            if !td.check_f2_rope_clean(r) {
                self.leaks += 1;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn update_after_step(
        &mut self,
        td: &mut TurboDetLC,
        i: u32,
        j: u32,
        a: S8Tag,
        b: S8Tag,
        sgn: Option<i8>,
        created_ids: &[u32],
    ) {
        let ri = self.node_rope.remove(&i);
        let rj = self.node_rope.remove(&j);
        let gi = self.node_gate.remove(&i);
        let gj = self.node_gate.remove(&j);
        match (a, b) {
            (S8Tag::H, S8Tag::P) | (S8Tag::H, S8Tag::N) => {
                if let (Some(r), Some(g), Some(&h_id)) = (rj, gj, created_ids.first()) {
                    self.node_rope.insert(h_id, r);
                    self.node_gate.insert(h_id, g);
                }
            }
            (S8Tag::P, S8Tag::K) => {
                if let (Some(r), Some(g), Some(&v_id)) = (ri, gi, created_ids.first()) {
                    self.node_rope.insert(v_id, r);
                    self.node_gate.insert(v_id, g);
                }
            }
            (S8Tag::P, S8Tag::A) => {
                if let (Some(r), Some(g), [f0, f1]) = (ri, gi, created_ids) {
                    self.node_rope.insert(*f0, r);
                    self.node_rope.insert(*f1, r);
                    self.node_gate.insert(*f0, g);
                    self.node_gate.insert(*f1, g);
                }
            }
            (S8Tag::L, S8Tag::N) => {
                if let (Some(r), Some(g), [f0, f1]) = (rj, gj, created_ids) {
                    self.node_rope.insert(*f0, r);
                    self.node_rope.insert(*f1, r);
                    self.node_gate.insert(*f0, g);
                    self.node_gate.insert(*f1, g);
                }
            }
            (S8Tag::P, S8Tag::N) => {
                if let (Some(s), Some(ra), Some(rb), Some(ga), Some(gb), [c0, c1, f0, f1]) =
                    (sgn, ri, rj, gi, gj, created_ids)
                {
                    if s != 0 {
                        self.comm_conjs += 1;
                        if s > 0 {
                            let (g_conj, conj) = self.inc_f2_append_comm_conj(td, ga, gb);
                            self.node_rope.insert(*c0, rb);
                            self.node_rope.insert(*c1, conj);
                            self.node_rope.insert(*f0, ra);
                            self.node_rope.insert(*f1, ra);
                            self.node_gate.insert(*c0, gb);
                            self.node_gate.insert(*c1, g_conj);
                            self.node_gate.insert(*f0, ga);
                            self.node_gate.insert(*f1, ga);
                        } else {
                            let (g_conj, conj) = self.inc_f2_append_comm_conj(td, gb, ga);
                            self.node_rope.insert(*c0, rb);
                            self.node_rope.insert(*c1, rb);
                            self.node_rope.insert(*f0, ra);
                            self.node_rope.insert(*f1, conj);
                            self.node_gate.insert(*c0, gb);
                            self.node_gate.insert(*c1, gb);
                            self.node_gate.insert(*f0, ga);
                            self.node_gate.insert(*f1, g_conj);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

// -----------------------------------------------------------------------------
// 7C. Tier-2 `FusedDetLCRangeTable` (`FusedPiece` + Coalescing + `lift_peel` + `FixedGermJump`)
// -----------------------------------------------------------------------------

/// Canonical fused Thompson-$F$ piece inside the shared `TurboDetLC` arena:
/// - `Ray { min_slot, shift }`: for all `slot >= min_slot`, `(slot, frac) -> (slot + shift, frac)`
/// - `ZeroRay { min_z, slope_sh }`: for `slot == 0` with `>= min_z` leading zeros (`slope_sh <= min_z`),
///   `x -> 2^{slope_sh} * x`
/// - `Cell { s1, p1, s2, p2 }`: dyadic interval `(s1, p1 ++ tail) -> (s2, strip(p2 ++ tail))`!
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum FusedPiece {
    Ray { min_slot: u64, shift: i64 },
    ZeroRay { min_z: u64, slope_sh: i64 },
    Cell { s1: u64, p1: u32, s2: u64, p2: u32 },
}

pub fn normalize_fused_piece(td: &TurboDetLC, pc: FusedPiece) -> FusedPiece {
    if let FusedPiece::Cell { s1: 0, p1, s2: 0, p2 } = pc {
        if td.is_all_zeros(p1)
            && td.is_all_zeros(p2)
            && td.length(p1).fits_u64()
            && td.length(p2).fits_u64()
        {
            let l1 = td.length(p1).as_u64();
            let l2 = td.length(p2).as_u64();
            let sh = l1 as i128 - l2 as i128;
            if sh >= i64::MIN as i128 && sh <= i64::MAX as i128 {
                return FusedPiece::ZeroRay {
                    min_z: l1,
                    slope_sh: sh as i64,
                };
            }
        }
    }
    pc
}

pub fn apply_fused_piece(td: &mut TurboDetLC, pc: FusedPiece, pt: DetLCBitPoint) -> Option<DetLCBitPoint> {
    match pc {
        FusedPiece::Ray { min_slot, shift } => {
            if pt.slot >= min_slot {
                let ns = (pt.slot as i128 + shift as i128) as u64;
                Some(DetLCBitPoint { slot: ns, frac: pt.frac })
            } else {
                None
            }
        }
        FusedPiece::ZeroRay { min_z, slope_sh } => {
            if pt.slot != 0 {
                return None;
            }
            if min_z > 0 {
                if pt.frac == 0
                    || td.first_sym(pt.frac) != 0
                    || td.first_cnt(pt.frac) < FlatLen::from_u64(min_z)
                {
                    return None;
                }
            }
            if slope_sh == 0 {
                Some(DetLCBitPoint { slot: 0, frac: pt.frac })
            } else if slope_sh < 0 {
                let z = td.mk_run_u64(0, slope_sh.unsigned_abs());
                let f = td.concat(z, pt.frac);
                Some(DetLCBitPoint { slot: 0, frac: f })
            } else {
                let f = td.suffix(pt.frac, FlatLen::from_u64(slope_sh as u64));
                Some(DetLCBitPoint { slot: 0, frac: f })
            }
        }
        FusedPiece::Cell { s1, p1, s2, p2 } => {
            if pt.slot != s1 {
                return None;
            }
            let tail = td.strip_prefix_padded(pt.frac, p1)?;
            let raw = td.concat(p2, tail);
            let f = td.strip_trailing_ones(raw);
            Some(DetLCBitPoint { slot: s2, frac: f })
        }
    }
}

pub(crate) fn zero_ray_to_cell(td: &mut TurboDetLC, min_z: u64, slope_sh: i64) -> FusedPiece {
    let in_p = if min_z > 0 { td.mk_run_u64(0, min_z) } else { 0 };
    let out_z = (min_z as i128 - slope_sh as i128).max(0) as u64;
    let out_p = if out_z > 0 { td.mk_run_u64(0, out_z) } else { 0 };
    FusedPiece::Cell {
        s1: 0,
        p1: in_p,
        s2: 0,
        p2: out_p,
    }
}

pub(crate) fn lift_fused_piece(td: &mut TurboDetLC, pc: FusedPiece) -> FusedPiece {
    match pc {
        FusedPiece::Ray { min_slot, shift } => FusedPiece::Ray {
            min_slot: min_slot + 1,
            shift,
        },
        FusedPiece::ZeroRay { min_z, slope_sh } => {
            let c = zero_ray_to_cell(td, min_z, slope_sh);
            match c {
                FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell {
                    s1: s1 + 1,
                    p1,
                    s2: s2 + 1,
                    p2,
                },
                _ => unreachable!(),
            }
        }
        FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell {
            s1: s1 + 1,
            p1,
            s2: s2 + 1,
            p2,
        },
    }
}

pub fn comp_fused_pieces(td: &mut TurboDetLC, mut pu: FusedPiece, mut pv: FusedPiece) -> FusedPiece {
    if let FusedPiece::Ray { min_slot: r1, shift: a1 } = pu {
        return match pv {
            FusedPiece::Ray { min_slot: r2, shift: a2 } => {
                let r = (r1 as i128).max(r2 as i128 - a1 as i128).max(0) as u64;
                FusedPiece::Ray {
                    min_slot: r,
                    shift: a1 + a2,
                }
            }
            FusedPiece::ZeroRay { min_z, slope_sh } => {
                let c = zero_ray_to_cell(td, min_z, slope_sh);
                if let FusedPiece::Cell { s1: s2, p1: q1, s2: s3, p2: q2 } = c {
                    normalize_fused_piece(
                        td,
                        FusedPiece::Cell {
                            s1: (s2 as i128 - a1 as i128) as u64,
                            p1: q1,
                            s2: s3,
                            p2: q2,
                        },
                    )
                } else {
                    unreachable!()
                }
            }
            FusedPiece::Cell { s1: s2, p1: q1, s2: s3, p2: q2 } => normalize_fused_piece(
                td,
                FusedPiece::Cell {
                    s1: (s2 as i128 - a1 as i128) as u64,
                    p1: q1,
                    s2: s3,
                    p2: q2,
                },
            ),
        };
    }
    if let (
        FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 },
        FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 },
    ) = (pu, pv)
    {
        let k_need = (k1 as i128)
            .max(k2 as i128 + d1 as i128)
            .max(d1 as i128 + d2 as i128)
            .max(0) as u64;
        return FusedPiece::ZeroRay {
            min_z: k_need,
            slope_sh: d1 + d2,
        };
    }
    if let FusedPiece::ZeroRay { min_z, slope_sh } = pu {
        pu = zero_ray_to_cell(td, min_z, slope_sh);
    }
    if let FusedPiece::ZeroRay { min_z, slope_sh } = pv {
        pv = zero_ray_to_cell(td, min_z, slope_sh);
    }
    let FusedPiece::Cell { s1, p1, s2, p2 } = pu else {
        unreachable!()
    };
    if let FusedPiece::Ray { shift: a2, .. } = pv {
        return normalize_fused_piece(
            td,
            FusedPiece::Cell {
                s1,
                p1,
                s2: (s2 as i128 + a2 as i128) as u64,
                p2,
            },
        );
    }
    let FusedPiece::Cell { s1: s2b, p1: q1, s2: s3, p2: q2 } = pv else {
        unreachable!()
    };
    debug_assert_eq!(s2, s2b);
    let (lcp, _) = td.lcp_with_hops(p2, q1);
    let lp2 = td.length(p2);
    let lq1 = td.length(q1);
    if lcp == lq1 {
        let rem = td.suffix(p2, lq1);
        let np2 = td.concat(q2, rem);
        normalize_fused_piece(td, FusedPiece::Cell { s1, p1, s2: s3, p2: np2 })
    } else {
        debug_assert_eq!(lcp, lp2);
        let need = td.suffix(q1, lp2);
        let np1 = td.concat(p1, need);
        normalize_fused_piece(td, FusedPiece::Cell { s1, p1: np1, s2: s3, p2: q2 })
    }
}

fn fused_piece_subsumes(td: &mut TurboDetLC, big: FusedPiece, small: FusedPiece) -> bool {
    if big == small {
        return true;
    }
    match (big, small) {
        (FusedPiece::Ray { min_slot: r_b, shift: a_b }, FusedPiece::Ray { min_slot: r_s, shift: a_s }) => {
            a_s == a_b && r_s >= r_b
        }
        (FusedPiece::Ray { min_slot: r_b, shift: a_b }, FusedPiece::Cell { s1, p1, s2, p2 }) => {
            s1 >= r_b && (s1 as i128 + a_b as i128) == (s2 as i128) && p1 == p2
        }
        (FusedPiece::ZeroRay { min_z: k_b, slope_sh: d_b }, FusedPiece::ZeroRay { min_z: k_s, slope_sh: d_s }) => {
            d_s == d_b && k_s >= k_b
        }
        (FusedPiece::ZeroRay { min_z: k_b, slope_sh: d_b }, FusedPiece::Cell { s1, p1, s2, p2 }) => {
            if s1 != 0 || s2 != 0 {
                return false;
            }
            let l1 = td.length(p1);
            let l2 = td.length(p2);
            if !l1.fits_u64() || !l2.fits_u64() {
                return false;
            }
            if (l1.as_u64() as i128 - l2.as_u64() as i128) != d_b as i128 {
                return false;
            }
            let z1 = if p1 != 0 && td.first_sym(p1) == 0 {
                td.first_cnt(p1)
            } else {
                FlatLen::ZERO
            };
            if z1 < FlatLen::from_u64(k_b) {
                return false;
            }
            if d_b <= 0 {
                let z = td.mk_run_u64(0, d_b.unsigned_abs());
                p2 == td.concat(z, p1)
            } else {
                p2 == td.suffix(p1, FlatLen::from_u64(d_b as u64))
            }
        }
        (
            FusedPiece::Cell { s1, p1, s2, p2 },
            FusedPiece::Cell { s1: t1, p1: q1, s2: t2, p2: q2 },
        ) => {
            if s1 != t1 || s2 != t2 {
                return false;
            }
            let lp1 = td.length(p1);
            let lq1 = td.length(q1);
            let lp2 = td.length(p2);
            let lq2 = td.length(q2);
            if lp1 > lq1 || lp2 > lq2 || lq1.sub_ref(&lp1) != lq2.sub_ref(&lp2) {
                return false;
            }
            if !lp1.is_zero() && td.prefix(q1, lp1) != p1 {
                return false;
            }
            if !lp2.is_zero() && td.prefix(q2, lp2) != p2 {
                return false;
            }
            td.suffix(q1, lp1) == td.suffix(q2, lp2)
        }
        _ => false,
    }
}

fn try_coalesce_fused_pair(td: &mut TurboDetLC, a: FusedPiece, b: FusedPiece) -> Option<FusedPiece> {
    if fused_piece_subsumes(td, a, b) {
        return Some(a);
    }
    if fused_piece_subsumes(td, b, a) {
        return Some(b);
    }
    match (a, b) {
        (FusedPiece::Ray { min_slot: r1, shift: s1 }, FusedPiece::Ray { min_slot: r2, shift: s2 })
            if s1 == s2 =>
        {
            Some(FusedPiece::Ray {
                min_slot: r1.min(r2),
                shift: s1,
            })
        }
        (FusedPiece::Ray { min_slot: r, shift: sh }, FusedPiece::Cell { s1, p1, s2, p2 })
        | (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::Ray { min_slot: r, shift: sh }) => {
            if p1 == 0 && p2 == 0 && s1 + 1 == r && (s1 as i128 + sh as i128) == (s2 as i128) {
                Some(FusedPiece::Ray { min_slot: s1, shift: sh })
            } else {
                None
            }
        }
        (
            FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 },
            FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 },
        ) if d1 == d2 => Some(FusedPiece::ZeroRay {
            min_z: k1.min(k2),
            slope_sh: d1,
        }),
        (
            FusedPiece::ZeroRay { min_z: kp1, slope_sh: d },
            FusedPiece::Cell { s1: 0, p1, s2: 0, p2 },
        )
        | (
            FusedPiece::Cell { s1: 0, p1, s2: 0, p2 },
            FusedPiece::ZeroRay { min_z: kp1, slope_sh: d },
        ) => {
            if kp1 >= 1 {
                let k = kp1 - 1;
                if (d as i128) <= (k as i128) {
                    let kd = (k as i128 - d as i128) as u64;
                    if td.length(p1) == FlatLen::from_u64(k + 1)
                        && td.length(p2) == FlatLen::from_u64(kd + 1)
                        && p1 != 0
                        && p2 != 0
                        && td.last_sym(p1) == 1
                        && td.last_sym(p2) == 1
                    {
                        let pref1 = if k > 0 { td.prefix(p1, FlatLen::from_u64(k)) } else { 0 };
                        let pref2 = if kd > 0 { td.prefix(p2, FlatLen::from_u64(kd)) } else { 0 };
                        if td.is_all_zeros(pref1) && td.is_all_zeros(pref2) {
                            return Some(FusedPiece::ZeroRay { min_z: k, slope_sh: d });
                        }
                    }
                }
            }
            None
        }
        (
            FusedPiece::Cell { s1: s1a, p1: p1a, s2: s2a, p2: p2a },
            FusedPiece::Cell { s1: s1b, p1: p1b, s2: s2b, p2: p2b },
        ) => {
            if s1a == s1b && s2a == s2b && p1a != 0 && p1b != 0 && p2a != 0 && p2b != 0 {
                let l1a = td.length(p1a);
                let l1b = td.length(p1b);
                let l2a = td.length(p2a);
                let l2b = td.length(p2b);
                if l1a == l1b
                    && l2a == l2b
                    && td.last_sym(p1a) == td.last_sym(p2a)
                    && td.last_sym(p1b) == td.last_sym(p2b)
                    && td.last_sym(p1a) != td.last_sym(p1b)
                {
                    let par1a = if l1a > FlatLen::ONE {
                        td.prefix(p1a, l1a.sub_ref(&FlatLen::ONE))
                    } else {
                        0
                    };
                    let par1b = if l1b > FlatLen::ONE {
                        td.prefix(p1b, l1b.sub_ref(&FlatLen::ONE))
                    } else {
                        0
                    };
                    if par1a == par1b {
                        let par2a = if l2a > FlatLen::ONE {
                            td.prefix(p2a, l2a.sub_ref(&FlatLen::ONE))
                        } else {
                            0
                        };
                        let par2b = if l2b > FlatLen::ONE {
                            td.prefix(p2b, l2b.sub_ref(&FlatLen::ONE))
                        } else {
                            0
                        };
                        if par2a == par2b {
                            return Some(normalize_fused_piece(
                                td,
                                FusedPiece::Cell {
                                    s1: s1a,
                                    p1: par1a,
                                    s2: s2a,
                                    p2: par2a,
                                },
                            ));
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub fn insert_coalesce_fused(td: &mut TurboDetLC, tbl: &mut Vec<FusedPiece>, pc: FusedPiece) -> u64 {
    let mut cur = normalize_fused_piece(td, pc);
    let mut merges = 0u64;
    loop {
        let mut found: Option<(usize, FusedPiece)> = None;
        for (idx, &ex) in tbl.iter().enumerate() {
            if let Some(m) = try_coalesce_fused_pair(td, cur, ex) {
                found = Some((idx, m));
                break;
            }
        }
        if let Some((idx, m)) = found {
            tbl.swap_remove(idx);
            cur = m;
            merges += 1;
        } else {
            break;
        }
    }
    tbl.push(cur);
    merges
}

pub(crate) fn piece_fused_x0_pow(td: &mut TurboDetLC, pt: DetLCBitPoint, m: u64) -> FusedPiece {
    if m == 0 {
        return FusedPiece::Ray { min_slot: 0, shift: 0 };
    }
    if pt.slot >= 1 {
        return FusedPiece::Ray {
            min_slot: 1,
            shift: m as i64,
        };
    }
    if pt.frac == 0 || td.first_sym(pt.frac) == 1 {
        return FusedPiece::Cell {
            s1: 0,
            p1: td.mk_run_u64(1, 1),
            s2: m,
            p2: 0,
        };
    }
    let kf = td.first_cnt(pt.frac);
    let m_fl = FlatLen::from_u64(m);
    if kf >= m_fl {
        return FusedPiece::ZeroRay {
            min_z: m,
            slope_sh: m as i64,
        };
    }
    let kf_u = kf.as_u64();
    let z = td.mk_run_u64(0, kf_u);
    let o = td.mk_run_u64(1, 1);
    let p1 = td.concat(z, o);
    FusedPiece::Cell {
        s1: 0,
        p1,
        s2: m - kf_u,
        p2: 0,
    }
}

pub(crate) fn piece_fused_cap_x0_pow(td: &mut TurboDetLC, pt: DetLCBitPoint, m: u64) -> FusedPiece {
    if m == 0 {
        return FusedPiece::Ray { min_slot: 0, shift: 0 };
    }
    if pt.slot >= m + 1 {
        return FusedPiece::Ray {
            min_slot: m + 1,
            shift: -(m as i64),
        };
    }
    if pt.slot >= 1 {
        let rem = m - (pt.slot - 1);
        let o = td.mk_run_u64(1, 1);
        let outp = if rem > 1 {
            let z = td.mk_run_u64(0, rem - 1);
            td.concat(z, o)
        } else {
            o
        };
        return FusedPiece::Cell {
            s1: pt.slot,
            p1: 0,
            s2: 0,
            p2: outp,
        };
    }
    FusedPiece::ZeroRay {
        min_z: 0,
        slope_sh: -(m as i64),
    }
}

#[derive(Copy, Clone, Debug)]
pub struct FusedTopSignResult {
    pub sgn: i8,
    pub pt: DetLCBitPoint,
    pub fused_ops: u64,
    pub max_trace_dag_nodes: usize,
}

/// `v0.9.0` (`64C` / `63B`) Deterministic Ordered Per-Gate Interval Tree (`GateIntervalTree`):
/// zero-randomness, zero-hashing ordered storage of disjoint canonical `FusedPiece`s
/// (`Ray` in `O(1)`, `ZeroRay` in `O(1)`, slot-indexed `BTreeMap<u64, Vec<FusedPiece>>` in `O(log |slots|)`)
/// with exact `63B/63C` conservation invariant `misses == len() + merges`!
#[derive(Clone, Debug, Default)]
pub struct GateIntervalTree {
    pub ray: Option<(u64, i64)>,
    pub zero_ray: Option<(u64, i64)>,
    pub extra_rays: Vec<FusedPiece>,
    pub cells: BTreeMap<u64, Vec<FusedPiece>>,
    cell_count: usize,
    pub misses: u64,
    pub merges: u64,
    pub hits: u64,
}

impl GateIntervalTree {
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.cell_count
            + usize::from(self.ray.is_some())
            + usize::from(self.zero_ray.is_some())
            + self.extra_rays.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline(always)]
    pub fn conservation_ok(&self) -> bool {
        self.misses == (self.len() as u64) + self.merges
    }

    pub fn lookup(
        &mut self,
        td: &mut TurboDetLC,
        pt: DetLCBitPoint,
    ) -> Option<(FusedPiece, DetLCBitPoint)> {
        if let Some((min_slot, shift)) = self.ray {
            let pc = FusedPiece::Ray { min_slot, shift };
            if let Some(y) = apply_fused_piece(td, pc, pt) {
                self.hits += 1;
                return Some((pc, y));
            }
        }
        if pt.slot == 0 {
            if let Some((min_z, slope_sh)) = self.zero_ray {
                let pc = FusedPiece::ZeroRay { min_z, slope_sh };
                if let Some(y) = apply_fused_piece(td, pc, pt) {
                    self.hits += 1;
                    return Some((pc, y));
                }
            }
        }
        if !self.extra_rays.is_empty() {
            for &pc in &self.extra_rays {
                if let Some(y) = apply_fused_piece(td, pc, pt) {
                    self.hits += 1;
                    return Some((pc, y));
                }
            }
        }
        if let Some(bucket) = self.cells.get(&pt.slot) {
            for &pc in bucket {
                if let Some(y) = apply_fused_piece(td, pc, pt) {
                    self.hits += 1;
                    return Some((pc, y));
                }
            }
        }
        None
    }

    /// Coalescing-OFF insertion (PR #9 §4): records `misses += 1`, inserts directly with `J_g = 0`
    /// so `M_g == |T_g^final|` identically on every gate!
    pub fn insert_no_coalesce(&mut self, td: &TurboDetLC, pc: FusedPiece) -> u64 {
        self.misses += 1;
        let cur = normalize_fused_piece(td, pc);
        match cur {
            FusedPiece::Ray { min_slot, shift } => {
                if self.ray.is_none() {
                    self.ray = Some((min_slot, shift));
                } else {
                    self.extra_rays.push(cur);
                }
            }
            FusedPiece::ZeroRay { min_z, slope_sh } => {
                if self.zero_ray.is_none() {
                    self.zero_ray = Some((min_z, slope_sh));
                } else {
                    self.extra_rays.push(cur);
                }
            }
            FusedPiece::Cell { s1, .. } => {
                self.cells.entry(s1).or_default().push(cur);
                self.cell_count += 1;
            }
        }
        0
    }

    pub fn insert_coalesce(&mut self, td: &mut TurboDetLC, pc: FusedPiece) -> u64 {
        self.misses += 1;
        let mut cur = normalize_fused_piece(td, pc);
        let mut merges = 0u64;
        loop {
            if let Some((r, sh)) = self.ray {
                if let Some(m) = try_coalesce_fused_pair(td, cur, FusedPiece::Ray { min_slot: r, shift: sh }) {
                    self.ray = None;
                    cur = m;
                    merges += 1;
                    continue;
                }
            }
            if let Some((mz, sh)) = self.zero_ray {
                if let Some(m) = try_coalesce_fused_pair(td, cur, FusedPiece::ZeroRay { min_z: mz, slope_sh: sh }) {
                    self.zero_ray = None;
                    cur = m;
                    merges += 1;
                    continue;
                }
            }
            let mut found_cell: Option<(u64, usize, FusedPiece)> = None;
            match cur {
                FusedPiece::Cell { s1, .. } => {
                    if let Some(bucket) = self.cells.get(&s1) {
                        for (idx, &ex) in bucket.iter().enumerate() {
                            if let Some(m) = try_coalesce_fused_pair(td, cur, ex) {
                                found_cell = Some((s1, idx, m));
                                break;
                            }
                        }
                    }
                }
                FusedPiece::ZeroRay { .. } => {
                    if let Some(bucket) = self.cells.get(&0) {
                        for (idx, &ex) in bucket.iter().enumerate() {
                            if let Some(m) = try_coalesce_fused_pair(td, cur, ex) {
                                found_cell = Some((0, idx, m));
                                break;
                            }
                        }
                    }
                }
                FusedPiece::Ray { min_slot, .. } => {
                    let lo_key = min_slot.saturating_sub(1);
                    'scan: for (&s1, bucket) in self.cells.range(lo_key..) {
                        for (idx, &ex) in bucket.iter().enumerate() {
                            if let Some(m) = try_coalesce_fused_pair(td, cur, ex) {
                                found_cell = Some((s1, idx, m));
                                break 'scan;
                            }
                        }
                    }
                }
            }
            if let Some((s1, idx, m)) = found_cell {
                let remove_bucket = if let Some(bucket) = self.cells.get_mut(&s1) {
                    bucket.swap_remove(idx);
                    self.cell_count -= 1;
                    bucket.is_empty()
                } else {
                    false
                };
                if remove_bucket {
                    self.cells.remove(&s1);
                }
                cur = m;
                merges += 1;
            } else {
                break;
            }
        }
        match cur {
            FusedPiece::Ray { min_slot, shift } => {
                debug_assert!(self.ray.is_none());
                self.ray = Some((min_slot, shift));
            }
            FusedPiece::ZeroRay { min_z, slope_sh } => {
                debug_assert!(self.zero_ray.is_none());
                self.zero_ray = Some((min_z, slope_sh));
            }
            FusedPiece::Cell { s1, .. } => {
                self.cells.entry(s1).or_default().push(cur);
                self.cell_count += 1;
            }
        }
        self.merges += merges;
        merges
    }
}

/// **PR #9 §4 Exact Per-Gate Conservation & Top-Level vs Recursive Telemetry** (`+0B` POD bloat!):
/// Reports `(max_g |T_g^final|, max_g J_g, max_g M_g)` + argmax gates + sums + top-level vs recursive
/// queries/hits/misses for BOTH coalescing-ON and coalescing-OFF (`M_g = |T_g^final| + J_g`, `J_g = 0` OFF!).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pr9Sec4Telemetry {
    pub coalesce_enabled: bool,
    pub active_gates: usize,
    pub sum_t_final: u64,
    pub sum_j: u64,
    pub sum_m: u64,
    pub max_t_final: u64,
    pub argmax_t_gate: i32,
    pub max_j: u64,
    pub argmax_j_gate: i32,
    pub max_m: u64,
    pub argmax_m_gate: i32,
    pub top_level_queries: u64,
    pub top_level_eval_calls: u64,
    pub recursive_eval_calls: u64,
    pub total_calls: u64,
    pub top_level_hits: u64,
    pub top_level_misses: u64,
    pub recursive_hits: u64,
    pub recursive_misses: u64,
    pub per_gate_conservation_ok: bool,
    pub zero_j_when_off_ok: bool,
}

/// **Grand Fusion Engine (`FusedDetLCRangeTable`, `62C` + `64C` + `66B`/`66C` + PR #9 §4 -> Safe Rust)**
/// operating on an externally shared `&mut TurboDetLC` arena (`DETLC_OWNER_BIT`)!
pub struct FusedDetLCRangeTable {
    pub(crate) cache: BTreeMap<i32, GateIntervalTree>,
    sq_info: Vec<(i32, u32)>,
    z_memo: BTreeMap<i32, (i128, i128)>,
    t_memo: BTreeMap<i32, (i128, i128)>,
    pub coalesce_enabled: bool,
    pub enable_germ_jump: bool,
    pub track_calltree_strahler: bool,
    pub max_calltree_1q_global: u32,
    pub max_strahler_1q_global: u32,
    pub max_1q_gate_miss_global: u64,
    cur_query_gate_misses: BTreeMap<i32, u64>,
    in_topsign_query: bool,
    pub total_queries: u64,
    pub total_calls: u64,
    pub total_hits: u64,
    pub total_misses: u64,
    pub top_level_eval_calls: u64,
    pub recursive_eval_calls: u64,
    pub top_level_hits: u64,
    pub top_level_misses: u64,
    pub recursive_hits: u64,
    pub recursive_misses: u64,
    pub total_fused_ops: u64,
    pub coalesce_merges: u64,
    pub germ_jumps: u64,
    pub lift_peels: u64,
    pub ray_shortcuts: u64,
    pub table_corruptions: u64,
    pub leaks: u64,
    expand_checks: u64,
}

impl Default for FusedDetLCRangeTable {
    fn default() -> Self {
        Self::new()
    }
}

impl FusedDetLCRangeTable {
    pub fn new() -> Self {
        Self::new_with_coalescing(true)
    }

    pub fn new_with_coalescing(coalesce_enabled: bool) -> Self {
        Self {
            cache: BTreeMap::new(),
            sq_info: Vec::new(),
            z_memo: BTreeMap::new(),
            t_memo: BTreeMap::new(),
            coalesce_enabled,
            enable_germ_jump: true,
            track_calltree_strahler: false,
            max_calltree_1q_global: 0,
            max_strahler_1q_global: 0,
            max_1q_gate_miss_global: 0,
            cur_query_gate_misses: BTreeMap::new(),
            in_topsign_query: false,
            total_queries: 0,
            total_calls: 0,
            total_hits: 0,
            total_misses: 0,
            top_level_eval_calls: 0,
            recursive_eval_calls: 0,
            top_level_hits: 0,
            top_level_misses: 0,
            recursive_hits: 0,
            recursive_misses: 0,
            total_fused_ops: 0,
            coalesce_merges: 0,
            germ_jumps: 0,
            lift_peels: 0,
            ray_shortcuts: 0,
            table_corruptions: 0,
            leaks: 0,
            expand_checks: 0,
        }
    }

    #[inline(always)]
    pub fn set_track_calltree_strahler(&mut self, enabled: bool) {
        self.track_calltree_strahler = enabled;
    }

    #[inline(always)]
    pub fn set_enable_germ_jump(&mut self, enabled: bool) {
        self.enable_germ_jump = enabled;
    }

    #[inline(always)]
    pub fn max_calltree_1q(&self) -> u32 {
        self.max_calltree_1q_global
    }

    #[inline(always)]
    pub fn max_strahler_1q(&self) -> u32 {
        self.max_strahler_1q_global
    }

    #[inline(always)]
    pub fn max_1q_gate_miss(&self) -> u64 {
        self.max_1q_gate_miss_global
    }

    /// Compute full **PR #9 §4** `(max_g |T_g^final|, max_g J_g, max_g M_g)` + argmax gates +
    /// top-level vs recursive telemetry across all gates (`O(|active_gates|)`, zero hot-path overhead!).
    pub fn pr9_sec4_telemetry(&self) -> Pr9Sec4Telemetry {
        let mut active_gates = 0usize;
        let mut sum_t_final = 0u64;
        let mut sum_j = 0u64;
        let mut sum_m = 0u64;
        let mut max_t_final = 0u64;
        let mut argmax_t_gate = 0i32;
        let mut max_j = 0u64;
        let mut argmax_j_gate = 0i32;
        let mut max_m = 0u64;
        let mut argmax_m_gate = 0i32;
        let mut per_gate_ok = self.table_corruptions == 0;

        for (&g, tree) in &self.cache {
            let tg = tree.len() as u64;
            let jg = tree.merges;
            let mg = tree.misses;
            if tg > 0 || mg > 0 {
                active_gates += 1;
            }
            if mg != tg + jg {
                per_gate_ok = false;
            }
            sum_t_final += tg;
            sum_j += jg;
            sum_m += mg;
            if tg > max_t_final {
                max_t_final = tg;
                argmax_t_gate = g;
            }
            if jg > max_j {
                max_j = jg;
                argmax_j_gate = g;
            }
            if mg > max_m {
                max_m = mg;
                argmax_m_gate = g;
            }
        }
        let calls_ok = self.total_calls == self.top_level_eval_calls + self.recursive_eval_calls;
        let hits_ok = self.total_hits == self.top_level_hits + self.recursive_hits;
        let misses_ok = self.total_misses == self.top_level_misses + self.recursive_misses
            && sum_m == self.total_misses
            && sum_j == self.coalesce_merges
            && sum_m == sum_t_final + sum_j;
        let zero_j_when_off_ok = self.coalesce_enabled || (sum_j == 0 && max_j == 0);

        Pr9Sec4Telemetry {
            coalesce_enabled: self.coalesce_enabled,
            active_gates,
            sum_t_final,
            sum_j,
            sum_m,
            max_t_final,
            argmax_t_gate,
            max_j,
            argmax_j_gate,
            max_m,
            argmax_m_gate,
            top_level_queries: self.total_queries,
            top_level_eval_calls: self.top_level_eval_calls,
            recursive_eval_calls: self.recursive_eval_calls,
            total_calls: self.total_calls,
            top_level_hits: self.top_level_hits,
            top_level_misses: self.top_level_misses,
            recursive_hits: self.recursive_hits,
            recursive_misses: self.recursive_misses,
            per_gate_conservation_ok: per_gate_ok && calls_ok && hits_ok && misses_ok,
            zero_j_when_off_ok,
        }
    }

    pub fn max_fused_width(&self) -> usize {
        self.cache.values().map(|v| v.len()).max().unwrap_or(0)
    }

    pub fn max_w_online(&self) -> u64 {
        self.cache.values().map(|v| v.misses).max().unwrap_or(0)
    }

    pub fn gate_width(&self, k: i32) -> usize {
        self.cache.get(&k).map(|v| v.len()).unwrap_or(0)
    }

    pub fn gate_misses(&self, k: i32) -> u64 {
        self.cache.get(&k).map(|v| v.misses).unwrap_or(0)
    }

    pub fn total_table_entries(&self) -> u64 {
        self.cache.values().map(|v| v.len() as u64).sum()
    }

    pub fn active_gate_count(&self) -> usize {
        self.cache.values().filter(|v| !v.is_empty()).count()
    }

    pub fn conservation_ok(&self) -> bool {
        self.total_misses == self.total_table_entries() + self.coalesce_merges
            && self.table_corruptions == 0
            && self.cache.values().all(|t| t.conservation_ok())
    }

    /// Amortized `O(1)` per new gate: populates `sq_info[gid] = (sq_base, sq_exp)` so squaring-tower
    /// lookups in `eval_core` run in strict `O(1)` (`64C` `sqInfo` upgrade!).
    #[inline]
    pub(crate) fn sync_sq_info(&mut self, words: &[WireOp]) {
        if self.sq_info.len() < words.len() {
            let start = self.sq_info.len();
            self.sq_info.reserve(words.len() - start);
            for gid in start..words.len() {
                let entry = match words[gid] {
                    WireOp::Cat(u, v) if u == v && u != 0 => {
                        let ua = u.unsigned_abs() as usize;
                        if ua < self.sq_info.len() {
                            let (b, s) = self.sq_info[ua];
                            let base = if u < 0 { -b } else { b };
                            (base, (s + 1).min(62))
                        } else {
                            (gid as i32, 0)
                        }
                    }
                    _ => (gid as i32, 0),
                };
                self.sq_info.push(entry);
            }
        }
    }

    #[inline(always)]
    pub(crate) fn sq_chain_o1(&self, k: i32) -> (i32, u32) {
        if k == 0 {
            return (0, 0);
        }
        let ka = k.unsigned_abs() as usize;
        if ka < self.sq_info.len() {
            let (b, s) = self.sq_info[ka];
            if k < 0 {
                (-b, s)
            } else {
                (b, s)
            }
        } else {
            (k, 0)
        }
    }

    /// Exact iterative bottom-up origin germ `(a, p0)`: on `(0, 2^{p0}]`, `w_k(x) = 2^a * x`.
    pub fn z_aff(&mut self, words: &[WireOp], k0: i32) -> (i128, i128) {
        if k0 == 0 {
            return (0, 0);
        }
        if let Some(&hit) = self.z_memo.get(&k0) {
            return hit;
        }
        let mut stk: Vec<(i32, bool)> = vec![(k0, false)];
        while let Some((k, post)) = stk.pop() {
            if k == 0 || self.z_memo.contains_key(&k) {
                continue;
            }
            if k < 0 {
                if !post {
                    stk.push((k, true));
                    stk.push((-k, false));
                } else {
                    let (a, p) = self.z_memo[&(-k)];
                    self.z_memo.insert(k, (-a, p + a));
                }
                continue;
            }
            match words[k as usize] {
                WireOp::Id | WireOp::Lift(_) => {
                    self.z_memo.insert(k, (0, 0));
                }
                WireOp::X => {
                    self.z_memo.insert(k, (-1, 1));
                }
                WireOp::Raise0(m) => {
                    let mi = m as i128;
                    self.z_memo.insert(k, (mi, 1 - mi));
                }
                WireOp::Cat(u, v) => {
                    if !post {
                        stk.push((k, true));
                        if v != 0 && !self.z_memo.contains_key(&v) {
                            stk.push((v, false));
                        }
                        if u != 0 && !self.z_memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let (au, pu) = if u == 0 { (0, 0) } else { self.z_memo[&u] };
                        let (av, pv) = if v == 0 { (0, 0) } else { self.z_memo[&v] };
                        self.z_memo.insert(k, (au + av, pu.min(pv - au)));
                    }
                }
                WireOp::Bridge(u, b) => {
                    if b {
                        if !post {
                            stk.push((k, true));
                            if u != 0 && !self.z_memo.contains_key(&u) {
                                stk.push((u, false));
                            }
                        } else {
                            let (av, pv) = if u == 0 { (0, 0) } else { self.z_memo[&u] };
                            self.z_memo.insert(k, (-1 + av, 1i128.min(pv + 1)));
                        }
                    } else {
                        // lift(u) ; X_0 -> (0,0) ; (-1, 1) = (-1, 0)
                        self.z_memo.insert(k, (-1, 0));
                    }
                }
            }
        }
        self.z_memo[&k0]
    }

    /// Exact iterative bottom-up infinity germ `(d, r0)`: on `slot >= r0`, `w_k(slot, frac) = (slot + d, frac)`.
    pub fn top_aff(&mut self, words: &[WireOp], k0: i32) -> (i128, i128) {
        if k0 == 0 {
            return (0, 0);
        }
        if let Some(&hit) = self.t_memo.get(&k0) {
            return hit;
        }
        let mut stk: Vec<(i32, bool)> = vec![(k0, false)];
        while let Some((k, post)) = stk.pop() {
            if k == 0 || self.t_memo.contains_key(&k) {
                continue;
            }
            if k < 0 {
                if !post {
                    stk.push((k, true));
                    stk.push((-k, false));
                } else {
                    let (d, r0) = self.t_memo[&(-k)];
                    self.t_memo.insert(k, (-d, (r0 + d).max(0)));
                }
                continue;
            }
            match words[k as usize] {
                WireOp::Id => {
                    self.t_memo.insert(k, (0, 0));
                }
                WireOp::X => {
                    self.t_memo.insert(k, (-1, 2));
                }
                WireOp::Raise0(m) => {
                    self.t_memo.insert(k, (m as i128, 1));
                }
                WireOp::Lift(u) => {
                    if !post {
                        stk.push((k, true));
                        if u != 0 && !self.t_memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let (du, ru) = if u == 0 { (0, 0) } else { self.t_memo[&u] };
                        self.t_memo.insert(k, (du, ru + 1));
                    }
                }
                WireOp::Cat(u, v) => {
                    if !post {
                        stk.push((k, true));
                        if v != 0 && !self.t_memo.contains_key(&v) {
                            stk.push((v, false));
                        }
                        if u != 0 && !self.t_memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let (du, ru) = if u == 0 { (0, 0) } else { self.t_memo[&u] };
                        let (dv, rv) = if v == 0 { (0, 0) } else { self.t_memo[&v] };
                        self.t_memo.insert(k, (du + dv, ru.max(rv - du)));
                    }
                }
                WireOp::Bridge(u, b) => {
                    if !post {
                        stk.push((k, true));
                        if u != 0 && !self.t_memo.contains_key(&u) {
                            stk.push((u, false));
                        }
                    } else {
                        let (du0, ru0) = if u == 0 { (0, 0) } else { self.t_memo[&u] };
                        if b {
                            self.t_memo.insert(k, (-1 + du0, 2i128.max(ru0 + 1)));
                        } else {
                            let ru = ru0 + 1;
                            self.t_memo.insert(k, (du0 - 1, ru.max(2 - du0)));
                        }
                    }
                }
            }
        }
        self.t_memo[&k0]
    }

    #[inline]
    pub(crate) fn piece_dag_size(td: &mut TurboDetLC, pc: FusedPiece) -> usize {
        match pc {
            FusedPiece::Cell { p1, p2, .. } => td.dag_size(p1).max(td.dag_size(p2)),
            _ => 0,
        }
    }

    #[inline]
    pub(crate) fn cache_insert(&mut self, td: &mut TurboDetLC, k: i32, pc: FusedPiece, is_top_level: bool) {
        let coal = self.coalesce_enabled;
        let entry = self.cache.entry(k).or_default();
        let m = if coal {
            entry.insert_coalesce(td, pc)
        } else {
            entry.insert_no_coalesce(td, pc)
        };
        self.total_misses += 1;
        if self.track_calltree_strahler {
            let cnt = self.cur_query_gate_misses.entry(k).or_insert(0);
            *cnt += 1;
            if *cnt > self.max_1q_gate_miss_global {
                self.max_1q_gate_miss_global = *cnt;
            }
        }
        if is_top_level {
            self.top_level_misses += 1;
        } else {
            self.recursive_misses += 1;
        }
        self.coalesce_merges += m;
        if !entry.conservation_ok() {
            self.table_corruptions += 1;
        }
    }

    /// 100% iterative stack-safe evaluation of `words[k0]` at `pt0` on shared `&mut TurboDetLC`!
    /// Tracks exact PR #9 §4 top-level vs recursive queries/hits/misses AND optional `66B`
    /// Horton-Strahler balanced-doubling order `D_strahler^{1Q}`!
    pub fn eval_core(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k0: i32,
        pt0: DetLCBitPoint,
    ) -> (FusedPiece, DetLCBitPoint, u64, usize) {
        enum Frame {
            Eval { k: i32, pt: DetLCBitPoint, allow_germ: bool, is_top_level: bool, ct_enter: bool },
            CtPop { k: i32, miss_before: u64 },
            FixedGermDone { k: i32, sq_s: u32, pt: DetLCBitPoint, is_top_level: bool },
            LiftDone { k: i32, is_top_level: bool },
            CatMid { k: i32, v: i32, is_top_level: bool },
            CatDone { k: i32, pu: FusedPiece, is_top_level: bool },
            BridgePosDone { k: i32, p1: FusedPiece, is_top_level: bool },
            BridgeNegX0 { k: i32, is_top_level: bool },
            BridgeInvPosX0 { k: i32, is_top_level: bool },
            BridgeInvNegLift { k: i32, p1: FusedPiece, is_top_level: bool },
        }

        self.sync_sq_info(words);
        let prev_owner = td.set_active_owner(DETLC_OWNER_BIT);
        let mut ops = 0u64;
        let mut max_pt_dag = td.dag_size(pt0.frac);
        let mut max_pc_dag = 0usize;
        let track_ct = self.track_calltree_strahler;
        if track_ct && !self.in_topsign_query {
            self.cur_query_gate_misses.clear();
        }
        let mut ct_frames: Vec<(i32, Vec<(BTreeMap<i32, u32>, BTreeMap<i32, u32>)>)> = Vec::new();
        let mut stk = vec![Frame::Eval {
            k: k0,
            pt: pt0,
            allow_germ: true,
            is_top_level: true,
            ct_enter: true,
        }];
        let mut cur_pc = FusedPiece::Ray { min_slot: 0, shift: 0 };
        let mut cur_pt = pt0;

        while let Some(fr) = stk.pop() {
            match fr {
                Frame::CtPop { k, miss_before } => {
                    let (_, chs) = ct_frames.pop().unwrap();
                    let was_miss = self.gate_misses(k) > miss_before;
                    if was_miss {
                        let (mut my_ct, mut my_st) = if chs.is_empty() {
                            (BTreeMap::new(), BTreeMap::new())
                        } else if chs.len() == 1 {
                            chs.into_iter().next().unwrap()
                        } else {
                            let mut it = chs.into_iter();
                            let (mut ct1, mut st1) = it.next().unwrap();
                            for (ct2, st2) in it {
                                for (g, dv) in ct2 {
                                    let sv = st2[&g];
                                    if let Some(prev) = ct1.get_mut(&g) {
                                        let mx = if *prev >= dv { *prev } else { dv };
                                        *prev = mx + 1;
                                        let ps = st1.get_mut(&g).unwrap();
                                        *ps = if *ps == sv { *ps + 1 } else if *ps > sv { *ps } else { sv };
                                    } else {
                                        ct1.insert(g, dv);
                                        st1.insert(g, sv);
                                    }
                                }
                            }
                            (ct1, st1)
                        };
                        my_ct.insert(k, 0);
                        my_st.insert(k, 0);
                        if let Some(parent) = ct_frames.last_mut() {
                            parent.1.push((my_ct, my_st));
                        } else {
                            for &dv in my_ct.values() {
                                if dv > self.max_calltree_1q_global {
                                    self.max_calltree_1q_global = dv;
                                }
                            }
                            for &sv in my_st.values() {
                                if sv > self.max_strahler_1q_global {
                                    self.max_strahler_1q_global = sv;
                                }
                            }
                        }
                    }
                }
                Frame::Eval { k, pt, allow_germ, is_top_level, ct_enter } => {
                    ops += 1;
                    if ct_enter {
                        self.total_calls += 1;
                        if is_top_level {
                            self.top_level_eval_calls += 1;
                        } else {
                            self.recursive_eval_calls += 1;
                        }
                    }
                    max_pt_dag = max_pt_dag.max(td.dag_size(pt.frac));
                    if k == 0 {
                        self.total_hits += 1;
                        if is_top_level {
                            self.top_level_hits += 1;
                        } else {
                            self.recursive_hits += 1;
                        }
                        cur_pc = FusedPiece::Ray { min_slot: 0, shift: 0 };
                        cur_pt = pt;
                        continue;
                    }
                    if track_ct && ct_enter {
                        let miss_before = self.gate_misses(k);
                        ct_frames.push((k, Vec::new()));
                        stk.push(Frame::CtPop { k, miss_before });
                    }
                    // 1. Ordered `GateIntervalTree` cache lookup (`O(1)` Ray/ZeroRay + `O(log |slots|)` BTree!)
                    let hit = self.cache.get_mut(&k).and_then(|tree| tree.lookup(td, pt));
                    if let Some((pc, y)) = hit {
                        self.total_hits += 1;
                        if is_top_level {
                            self.top_level_hits += 1;
                        } else {
                            self.recursive_hits += 1;
                        }
                        max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                        max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                        cur_pc = pc;
                        cur_pt = y;
                        continue;
                    }
                    // 2. Exact `O(1)` `top_aff` (`Ray`) & `z_aff` (`ZeroRay`) fast paths
                    let (d_top, r_top) = self.top_aff(words, k);
                    if r_top >= 0
                        && r_top <= u64::MAX as i128
                        && (pt.slot as i128) >= r_top
                        && d_top >= i64::MIN as i128
                        && d_top <= i64::MAX as i128
                    {
                        let pc = FusedPiece::Ray {
                            min_slot: r_top as u64,
                            shift: d_top as i64,
                        };
                        let y = DetLCBitPoint {
                            slot: (pt.slot as i128 + d_top) as u64,
                            frac: pt.frac,
                        };
                        self.ray_shortcuts += 1;
                        self.cache_insert(td, k, pc, is_top_level);
                        cur_pc = pc;
                        cur_pt = y;
                        continue;
                    }
                    if pt.slot == 0 {
                        let (a_z, p_z) = self.z_aff(words, k);
                        let req_z = (-p_z).max(0);
                        if req_z <= u64::MAX as i128
                            && a_z <= req_z
                            && a_z >= i64::MIN as i128
                            && a_z <= i64::MAX as i128
                        {
                            let req_u = req_z as u64;
                            let ok_z = req_u == 0
                                || (pt.frac != 0
                                    && td.first_sym(pt.frac) == 0
                                    && td.first_cnt(pt.frac) >= FlatLen::from_u64(req_u));
                            if ok_z {
                                let pc = FusedPiece::ZeroRay {
                                    min_z: req_u,
                                    slope_sh: a_z as i64,
                                };
                                let y = apply_fused_piece(td, pc, pt).unwrap();
                                self.ray_shortcuts += 1;
                                self.cache_insert(td, k, pc, is_top_level);
                                max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                                cur_pc = pc;
                                cur_pt = y;
                                continue;
                            }
                        }
                    }
                    // 3. `O(1)` `sq_info` squaring tower `g^{2^s}` (`2 <= s <= 62`): Native `DetLC` `FixedGermJump`!
                    if self.enable_germ_jump && allow_germ {
                        let (base_k, sq_s) = self.sq_chain_o1(k);
                        if sq_s >= 2 {
                            stk.push(Frame::FixedGermDone { k, sq_s, pt, is_top_level });
                            stk.push(Frame::Eval {
                                k: base_k,
                                pt,
                                allow_germ: true,
                                is_top_level: false,
                                ct_enter: true,
                            });
                            continue;
                        }
                    }
                    // 4. Standard structural recursion
                    let inv = k < 0;
                    let op = words[k.unsigned_abs() as usize];
                    match op {
                        WireOp::Id => {
                            let pc = FusedPiece::Ray { min_slot: 0, shift: 0 };
                            self.cache_insert(td, k, pc, is_top_level);
                            cur_pc = pc;
                            cur_pt = pt;
                        }
                        WireOp::X => {
                            let pc = if inv {
                                piece_fused_x0_pow(td, pt, 1)
                            } else {
                                piece_fused_cap_x0_pow(td, pt, 1)
                            };
                            let y = apply_fused_piece(td, pc, pt).unwrap();
                            max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                            max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                            self.cache_insert(td, k, pc, is_top_level);
                            cur_pc = pc;
                            cur_pt = y;
                        }
                        WireOp::Raise0(m) => {
                            let pc = if inv {
                                piece_fused_cap_x0_pow(td, pt, m)
                            } else {
                                piece_fused_x0_pow(td, pt, m)
                            };
                            let y = apply_fused_piece(td, pc, pt).unwrap();
                            max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                            max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                            self.cache_insert(td, k, pc, is_top_level);
                            cur_pc = pc;
                            cur_pt = y;
                        }
                        WireOp::Lift(u) => {
                            if pt.slot == 0 {
                                let pc = FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 };
                                self.cache_insert(td, k, pc, is_top_level);
                                cur_pc = pc;
                                cur_pt = pt;
                            } else {
                                stk.push(Frame::LiftDone { k, is_top_level });
                                stk.push(Frame::Eval {
                                    k: if inv { -u } else { u },
                                    pt: DetLCBitPoint {
                                        slot: pt.slot - 1,
                                        frac: pt.frac,
                                    },
                                    allow_germ: true,
                                    is_top_level: false,
                                    ct_enter: true,
                                });
                            }
                        }
                        WireOp::Cat(u, v) => {
                            let (first, second) = if inv { (-v, -u) } else { (u, v) };
                            stk.push(Frame::CatMid { k, v: second, is_top_level });
                            stk.push(Frame::Eval {
                                k: first,
                                pt,
                                allow_germ: true,
                                is_top_level: false,
                                ct_enter: true,
                            });
                        }
                        WireOp::Bridge(u, b) => {
                            if !inv {
                                if b {
                                    let p1 = piece_fused_cap_x0_pow(td, pt, 1);
                                    let y1 = apply_fused_piece(td, p1, pt).unwrap();
                                    stk.push(Frame::BridgePosDone { k, p1, is_top_level });
                                    stk.push(Frame::Eval {
                                        k: u,
                                        pt: y1,
                                        allow_germ: true,
                                        is_top_level: false,
                                        ct_enter: true,
                                    });
                                } else if pt.slot == 0 {
                                    let p1 = FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 };
                                    let p2 = piece_fused_cap_x0_pow(td, pt, 1);
                                    let y = apply_fused_piece(td, p2, pt).unwrap();
                                    let pc = comp_fused_pieces(td, p1, p2);
                                    max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                                    self.cache_insert(td, k, pc, is_top_level);
                                    cur_pc = pc;
                                    cur_pt = y;
                                } else {
                                    stk.push(Frame::BridgeNegX0 { k, is_top_level });
                                    stk.push(Frame::Eval {
                                        k: u,
                                        pt: DetLCBitPoint {
                                            slot: pt.slot - 1,
                                            frac: pt.frac,
                                        },
                                        allow_germ: true,
                                        is_top_level: false,
                                        ct_enter: true,
                                    });
                                }
                            } else if b {
                                stk.push(Frame::BridgeInvPosX0 { k, is_top_level });
                                stk.push(Frame::Eval {
                                    k: -u,
                                    pt,
                                    allow_germ: true,
                                    is_top_level: false,
                                    ct_enter: true,
                                });
                            } else {
                                let p1 = piece_fused_x0_pow(td, pt, 1);
                                let y1 = apply_fused_piece(td, p1, pt).unwrap();
                                if y1.slot == 0 {
                                    let p2 = FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 };
                                    let pc = comp_fused_pieces(td, p1, p2);
                                    max_pt_dag = max_pt_dag.max(td.dag_size(y1.frac));
                                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                                    self.cache_insert(td, k, pc, is_top_level);
                                    cur_pc = pc;
                                    cur_pt = y1;
                                } else {
                                    stk.push(Frame::BridgeInvNegLift { k, p1, is_top_level });
                                    stk.push(Frame::Eval {
                                        k: -u,
                                        pt: DetLCBitPoint {
                                            slot: y1.slot - 1,
                                            frac: y1.frac,
                                        },
                                        allow_germ: true,
                                        is_top_level: false,
                                        ct_enter: true,
                                    });
                                }
                            }
                        }
                    }
                }
                Frame::FixedGermDone { k, sq_s, pt, is_top_level } => {
                    let n_steps = 1u64 << sq_s;
                    let mut jumped: Option<(FusedPiece, DetLCBitPoint)> = None;
                    match cur_pc {
                        FusedPiece::ZeroRay { min_z, slope_sh } if slope_sh <= 0 => {
                            let nsh = slope_sh as i128 * n_steps as i128;
                            if nsh >= i64::MIN as i128 && nsh <= i64::MAX as i128 {
                                let new_pc = FusedPiece::ZeroRay {
                                    min_z,
                                    slope_sh: nsh as i64,
                                };
                                if let Some(y) = apply_fused_piece(td, new_pc, pt) {
                                    jumped = Some((new_pc, y));
                                }
                            }
                        }
                        FusedPiece::Ray { min_slot, shift } if shift >= 0 && pt.slot >= min_slot => {
                            let nsh = shift as i128 * n_steps as i128;
                            if nsh <= i64::MAX as i128 {
                                let new_pc = FusedPiece::Ray {
                                    min_slot,
                                    shift: nsh as i64,
                                };
                                let y = DetLCBitPoint {
                                    slot: (pt.slot as i128 + nsh) as u64,
                                    frac: pt.frac,
                                };
                                jumped = Some((new_pc, y));
                            }
                        }
                        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s2 => {
                            let lp1 = td.length(p1);
                            let lp2 = td.length(p2);
                            if lp2 > lp1 && (lp1.is_zero() || td.prefix(p2, lp1) == p1) {
                                let delta = if lp1.is_zero() { p2 } else { td.suffix(p2, lp1) };
                                let delta_pow = td.repeat_rope_u64(delta, n_steps);
                                let out_p = td.concat(p1, delta_pow);
                                let new_pc = normalize_fused_piece(
                                    td,
                                    FusedPiece::Cell {
                                        s1,
                                        p1,
                                        s2: s1,
                                        p2: out_p,
                                    },
                                );
                                if let Some(y) = apply_fused_piece(td, new_pc, pt) {
                                    jumped = Some((new_pc, y));
                                }
                            }
                        }
                        _ => {}
                    }
                    if let Some((pc, y)) = jumped {
                        self.germ_jumps += 1;
                        self.cache_insert(td, k, pc, is_top_level);
                        max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                        max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                        cur_pc = pc;
                        cur_pt = y;
                    } else {
                        if track_ct {
                            if let Some(top) = ct_frames.last_mut() {
                                top.1.clear();
                            }
                        }
                        // Not a fixed germ -> fall through to structural decomposition of `k` without retrying germ jump
                        stk.push(Frame::Eval {
                            k,
                            pt,
                            allow_germ: false,
                            is_top_level,
                            ct_enter: false,
                        });
                    }
                }
                Frame::LiftDone { k, is_top_level } => {
                    let pc = lift_fused_piece(td, cur_pc);
                    cur_pt.slot += 1;
                    max_pt_dag = max_pt_dag.max(td.dag_size(cur_pt.frac));
                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                    self.cache_insert(td, k, pc, is_top_level);
                    cur_pc = pc;
                }
                Frame::CatMid { k, v, is_top_level } => {
                    let pu = cur_pc;
                    let pt = cur_pt;
                    stk.push(Frame::CatDone { k, pu, is_top_level });
                    stk.push(Frame::Eval {
                        k: v,
                        pt,
                        allow_germ: true,
                        is_top_level: false,
                        ct_enter: true,
                    });
                }
                Frame::CatDone { k, pu, is_top_level } => {
                    let pc = comp_fused_pieces(td, pu, cur_pc);
                    max_pt_dag = max_pt_dag.max(td.dag_size(cur_pt.frac));
                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                    self.cache_insert(td, k, pc, is_top_level);
                    cur_pc = pc;
                }
                Frame::BridgePosDone { k, p1, is_top_level } => {
                    let pc = comp_fused_pieces(td, p1, cur_pc);
                    max_pt_dag = max_pt_dag.max(td.dag_size(cur_pt.frac));
                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                    self.cache_insert(td, k, pc, is_top_level);
                    cur_pc = pc;
                }
                Frame::BridgeNegX0 { k, is_top_level } => {
                    let p1 = lift_fused_piece(td, cur_pc);
                    let y1 = DetLCBitPoint {
                        slot: cur_pt.slot + 1,
                        frac: cur_pt.frac,
                    };
                    let p2 = piece_fused_cap_x0_pow(td, y1, 1);
                    let y = apply_fused_piece(td, p2, y1).unwrap();
                    let pc = comp_fused_pieces(td, p1, p2);
                    max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                    self.cache_insert(td, k, pc, is_top_level);
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::BridgeInvPosX0 { k, is_top_level } => {
                    let p2 = piece_fused_x0_pow(td, cur_pt, 1);
                    let y = apply_fused_piece(td, p2, cur_pt).unwrap();
                    let pc = comp_fused_pieces(td, cur_pc, p2);
                    max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                    self.cache_insert(td, k, pc, is_top_level);
                    cur_pc = pc;
                    cur_pt = y;
                }
                Frame::BridgeInvNegLift { k, p1, is_top_level } => {
                    let p2 = lift_fused_piece(td, cur_pc);
                    let y = DetLCBitPoint {
                        slot: cur_pt.slot + 1,
                        frac: cur_pt.frac,
                    };
                    let pc = comp_fused_pieces(td, p1, p2);
                    max_pt_dag = max_pt_dag.max(td.dag_size(y.frac));
                    max_pc_dag = max_pc_dag.max(Self::piece_dag_size(td, pc));
                    self.cache_insert(td, k, pc, is_top_level);
                    cur_pc = pc;
                    cur_pt = y;
                }
            }
        }
        td.set_active_owner(prev_owner);
        (cur_pc, cur_pt, ops, max_pt_dag.max(max_pc_dag))
    }

    fn unpack_topsign_factors(words: &[WireOp], wid: i32, depth: u32, out: &mut Vec<i32>) {
        if wid == 0 {
            return;
        }
        if depth >= 4 {
            out.push(wid);
            return;
        }
        match words[wid.unsigned_abs() as usize] {
            WireOp::Id => {}
            WireOp::Cat(u, v) => {
                if u == v {
                    out.push(wid); // preserve squaring tower for `FixedGermJump` & DAG sharing!
                } else {
                    let (first, second) = if wid < 0 { (-v, -u) } else { (u, v) };
                    Self::unpack_topsign_factors(words, first, depth + 1, out);
                    Self::unpack_topsign_factors(words, second, depth + 1, out);
                }
            }
            _ => out.push(wid),
        }
    }

    /// Exact `O(1)`-depth free cancellation (`u ; -u = id`) + dual `lift`-peeling for `TopSign(g)`!
    pub fn peel_topsign_factors(&mut self, words: &[WireOp], k: i32) -> Vec<i32> {
        let mut facs = Vec::with_capacity(16);
        Self::unpack_topsign_factors(words, k, 0, &mut facs);
        let orig_len = facs.len();
        let mut red: Vec<i32> = Vec::with_capacity(orig_len);
        for f in facs {
            if f == 0 {
                continue;
            }
            if red.last().copied() == Some(-f) {
                red.pop();
            } else {
                red.push(f);
            }
        }
        let mut peeled = false;
        let mut changed = true;
        while changed && !red.is_empty() {
            changed = false;
            let mut start = 0usize;
            while start < red.len() && matches!(words[red[start].unsigned_abs() as usize], WireOp::Lift(_)) {
                start += 1;
                changed = true;
                peeled = true;
            }
            if start > 0 {
                red.drain(0..start);
            }
            while let Some(&last) = red.last() {
                if matches!(words[last.unsigned_abs() as usize], WireOp::Lift(_)) {
                    red.pop();
                    changed = true;
                    peeled = true;
                } else {
                    break;
                }
            }
            if changed {
                let mut red2: Vec<i32> = Vec::with_capacity(red.len());
                for f in red {
                    if red2.last().copied() == Some(-f) {
                        red2.pop();
                    } else {
                        red2.push(f);
                    }
                }
                red = red2;
            }
        }
        if peeled || red.len() < orig_len {
            self.lift_peels += 1;
        }
        red
    }

    #[inline]
    pub(crate) fn check_bit_rope_clean(&mut self, td: &TurboDetLC, frac: u32) {
        if frac == 0 {
            return;
        }
        if td.first_sym(frac) > 1 || td.last_sym(frac) != 0 {
            self.leaks += 1;
            return;
        }
        if self.expand_checks < 16 && td.length(frac) <= FlatLen::from_u64(128) {
            self.expand_checks += 1;
            let seq = td.to_vec(frac);
            if seq.iter().any(|&x| x > 1) || seq.last().copied() == Some(1) {
                self.leaks += 1;
            }
        }
    }

    /// Exact `TopSign(g) = cmp(g(1), 1)` with dual `lift`-peeling + `FusedDetLCRangeTable` on shared `&mut TurboDetLC`!
    pub fn eval_topsign_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
    ) -> FusedTopSignResult {
        self.total_queries += 1;
        if self.track_calltree_strahler {
            self.cur_query_gate_misses.clear();
        }
        let facs = self.peel_topsign_factors(words, k);
        if facs.is_empty() {
            self.total_fused_ops += 1;
            return FusedTopSignResult {
                sgn: 0,
                pt: DetLCBitPoint::ONE,
                fused_ops: 1,
                max_trace_dag_nodes: 0,
            };
        }
        let prev_in = self.in_topsign_query;
        self.in_topsign_query = true;
        let mut cur_pt = DetLCBitPoint::ONE;
        let mut tot_ops = 0u64;
        let mut max_dag = 0usize;
        for f in facs {
            let (_, y, ops, dag) = self.eval_core(td, words, f, cur_pt);
            cur_pt = y;
            tot_ops += ops;
            max_dag = max_dag.max(dag);
        }
        self.in_topsign_query = prev_in;
        self.total_fused_ops += tot_ops;
        self.check_bit_rope_clean(td, cur_pt.frac);
        let sgn = if cur_pt.slot > 0 {
            1
        } else if cur_pt.frac == 0 {
            0
        } else {
            -1
        };
        FusedTopSignResult {
            sgn,
            pt: cur_pt,
            fused_ops: tot_ops,
            max_trace_dag_nodes: max_dag,
        }
    }

    /// Full exact `g(1)` evaluation (NO `lift`-peeling) for exact point-value tests!
    pub fn eval_exact_point_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
    ) -> (DetLCBitPoint, u64, usize) {
        self.eval_point_online(td, words, k, DetLCBitPoint::ONE)
    }

    /// Full exact `g(pt)` evaluation at an arbitrary dyadic point `pt` (NO `lift`-peeling)!
    pub fn eval_point_online(
        &mut self,
        td: &mut TurboDetLC,
        words: &[WireOp],
        k: i32,
        pt: DetLCBitPoint,
    ) -> (DetLCBitPoint, u64, usize) {
        self.total_queries += 1;
        let (_, out_pt, ops, dag) = self.eval_core(td, words, k, pt);
        self.total_fused_ops += ops;
        self.check_bit_rope_clean(td, out_pt.frac);
        (out_pt, ops, dag)
    }
}

// -----------------------------------------------------------------------------
// 7D. `S8` Core Graph + Lockstep Separate-vs-Shared Arena Auditor (`62C`)
// -----------------------------------------------------------------------------

/// Lightweight pure `S8Net` topology + `WireDag` (decoupled from evaluator so Separate & Shared
/// Tier-1/Tier-2 engines can drive it in lockstep with ZERO cross-contamination!).
pub struct S8Graph {
    pub words: WireDag,
    pub nodes: BTreeMap<u32, S8Node>,
    pub mates: BTreeMap<S8Port, (S8Port, i32)>,
    pub todo: VecDeque<(u32, u32)>,
    next_nid: u32,
    next_orig: u32,
}

impl S8Graph {
    pub fn compile(arena: &TermArena, root: TermId) -> Self {
        let mut g = Self {
            words: WireDag::new(),
            nodes: BTreeMap::new(),
            mates: BTreeMap::new(),
            todo: VecDeque::new(),
            next_nid: 0,
            next_orig: 1,
        };
        let mut fresh_sk = 0u32;
        let mut arcs: Vec<(S8Port, S8Port, i32)> = Vec::new();
        let (root_p, _vs) = g.compile_go(arena, root, &mut fresh_sk, &mut arcs);
        let ki = g.alloc_node(S8Tag::K, WireDag::ID, 0);
        arcs.push(((S8Loc::Nd(ki), 0), root_p, WireDag::ID));
        arcs.push(((S8Loc::Root, 0), (S8Loc::Nd(ki), 1), WireDag::ID));
        arcs.reverse();
        g.splice_arcs(&arcs);
        g
    }

    /// Exact post-order `colors.Net.compile` (`67B2` / `68B2`) compilation order:
    /// preserves forward post-order `arcs` without reversal so inner closed subterms (such as
    /// `BUMP_BF_1` inside `CascUTLC_BF`, `TinyChurchBF`, `SubBumpBF`) reduce to single-`L`
    /// self-loops prior to outer `let`-duplication!
    pub fn compile_colors_order(arena: &TermArena, root: TermId) -> Self {
        let mut g = Self {
            words: WireDag::new(),
            nodes: BTreeMap::new(),
            mates: BTreeMap::new(),
            todo: VecDeque::new(),
            next_nid: 0,
            next_orig: 1,
        };
        let mut fresh_sk = 0u32;
        let mut arcs: Vec<(S8Port, S8Port, i32)> = Vec::new();
        let (root_p, _vs) = g.compile_go_colors(arena, root, &mut fresh_sk, &mut arcs);
        let ki = g.alloc_node(S8Tag::K, WireDag::ID, 0);
        arcs.push(((S8Loc::Root, 0), (S8Loc::Nd(ki), 1), WireDag::ID));
        arcs.push(((S8Loc::Nd(ki), 0), root_p, WireDag::ID));
        g.splice_arcs_colors_compile(&arcs);
        g
    }

    fn compile_go_colors(
        &mut self,
        arena: &TermArena,
        tid: TermId,
        fresh_sk: &mut u32,
        arcs: &mut Vec<(S8Port, S8Port, i32)>,
    ) -> (S8Port, Vec<(u32, S8Port, u64)>) {
        match arena.nodes[tid.0 as usize] {
            TermNode::Var(k) => {
                let sk = *fresh_sk;
                *fresh_sk += 1;
                let p = (S8Loc::Sk(sk), 0);
                (p, vec![(k, p, 0)])
            }
            TermNode::Lam(b) => {
                let (body_p, vs) = self.compile_go_colors(arena, b, fresh_sk, arcs);
                let li = self.alloc_node(S8Tag::L, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(li), 2), body_p, WireDag::ID));
                if let Some(&(_, vp, k)) = vs.iter().find(|&&(j, _, _)| j == 0) {
                    let sh = self.words.raise0(k);
                    arcs.push(((S8Loc::Nd(li), 1), vp, sh));
                } else {
                    let ei = self.alloc_node(S8Tag::En, WireDag::ID, 0);
                    arcs.push(((S8Loc::Nd(li), 1), (S8Loc::Nd(ei), 0), WireDag::ID));
                }
                let vs_next: Vec<(u32, S8Port, u64)> = vs
                    .into_iter()
                    .filter_map(|(j, p, h)| if j == 0 { None } else { Some((j - 1, p, h + 1)) })
                    .collect();
                ((S8Loc::Nd(li), 0), vs_next)
            }
            TermNode::App(f, a) => {
                let (fn_p, vf) = self.compile_go_colors(arena, f, fresh_sk, arcs);
                let (arg_p, va) = self.compile_go_colors(arena, a, fresh_sk, arcs);
                let ai = self.alloc_node(S8Tag::A, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(ai), 0), fn_p, WireDag::ID));
                arcs.push(((S8Loc::Nd(ai), 1), arg_p, WireDag::ID));

                let mut vs_final: Vec<(u32, S8Port, u64)> = vf
                    .iter()
                    .copied()
                    .filter(|&(k, _, _)| !va.iter().any(|&(j, _, _)| j == k))
                    .collect();
                for (j, p, k) in va {
                    if let Some(&(_, q, h)) = vf.iter().find(|&&(jj, _, _)| jj == j) {
                        let fw = self.words.raise0(j as u64);
                        let orig = self.fresh_orig();
                        let di = self.alloc_node(S8Tag::N, fw, orig);
                        let sh_h = self.words.raise0(h);
                        let sh_k = self.words.raise0(k);
                        arcs.push(((S8Loc::Nd(di), 1), q, sh_h));
                        arcs.push(((S8Loc::Nd(di), 2), p, sh_k));
                        vs_final.push((j, (S8Loc::Nd(di), 0), 0));
                    } else {
                        vs_final.push((j, p, k));
                    }
                }
                ((S8Loc::Nd(ai), 2), vs_final)
            }
        }
    }

    fn splice_arcs_colors_compile(&mut self, arcs: &[(S8Port, S8Port, i32)]) {
        let mut adj: BTreeMap<S8Port, Vec<(S8Port, i32)>> = BTreeMap::new();
        let mut real_keys: Vec<S8Port> = Vec::new();
        for &(a, b, w) in arcs {
            if !a.0.is_sock() && !adj.contains_key(&a) {
                real_keys.push(a);
            }
            if !b.0.is_sock() && !adj.contains_key(&b) {
                real_keys.push(b);
            }
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, WireDag::inv(w)));
        }
        for a in real_keys {
            if self.mates.contains_key(&a) {
                continue;
            }
            let Some(&(mut cur, mut w)) = adj.get(&a).and_then(|v| v.first()) else {
                continue;
            };
            let mut prev = a;
            while cur.0.is_sock() {
                let next_opt = adj
                    .get(&cur)
                    .and_then(|v| v.iter().copied().find(|&(dst, _)| dst != prev));
                match next_opt {
                    Some((dst, v_w)) => {
                        w = self.words.cat(w, v_w);
                        prev = cur;
                        cur = dst;
                    }
                    None => break,
                }
            }
            self.link_ports(a, cur, w);
        }
    }

    pub fn next_nid(&self) -> u32 {
        self.next_nid
    }

    fn alloc_node(&mut self, tag: S8Tag, fw: i32, orig: u32) -> u32 {
        let nid = self.next_nid;
        self.next_nid += 1;
        self.nodes.insert(nid, S8Node { nid, tag, fw, orig });
        nid
    }

    fn fresh_orig(&mut self) -> u32 {
        let o = self.next_orig;
        self.next_orig += 1;
        o
    }

    fn compile_go(
        &mut self,
        arena: &TermArena,
        tid: TermId,
        fresh_sk: &mut u32,
        arcs: &mut Vec<(S8Port, S8Port, i32)>,
    ) -> (S8Port, Vec<(u32, S8Port, u64)>) {
        match arena.nodes[tid.0 as usize] {
            TermNode::Var(k) => {
                let sk = *fresh_sk;
                *fresh_sk += 1;
                let p = (S8Loc::Sk(sk), 0);
                (p, vec![(k, p, 0)])
            }
            TermNode::Lam(b) => {
                let (body_p, vs) = self.compile_go(arena, b, fresh_sk, arcs);
                let li = self.alloc_node(S8Tag::L, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(li), 2), body_p, WireDag::ID));
                if let Some(&(_, vp, k)) = vs.iter().find(|&&(j, _, _)| j == 0) {
                    let sh = self.words.raise0(k);
                    arcs.push(((S8Loc::Nd(li), 1), vp, sh));
                } else {
                    let ei = self.alloc_node(S8Tag::En, WireDag::ID, 0);
                    arcs.push(((S8Loc::Nd(li), 1), (S8Loc::Nd(ei), 0), WireDag::ID));
                }
                let vs_next: Vec<(u32, S8Port, u64)> = vs
                    .into_iter()
                    .filter_map(|(j, p, h)| if j == 0 { None } else { Some((j - 1, p, h + 1)) })
                    .collect();
                ((S8Loc::Nd(li), 0), vs_next)
            }
            TermNode::App(f, a) => {
                let (fn_p, vf) = self.compile_go(arena, f, fresh_sk, arcs);
                let (arg_p, va) = self.compile_go(arena, a, fresh_sk, arcs);
                let ai = self.alloc_node(S8Tag::A, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(ai), 1), arg_p, WireDag::ID));
                arcs.push(((S8Loc::Nd(ai), 0), fn_p, WireDag::ID));

                let mut vs_final: Vec<(u32, S8Port, u64)> = vf
                    .iter()
                    .copied()
                    .filter(|&(k, _, _)| !va.iter().any(|&(j, _, _)| j == k))
                    .collect();
                for (j, p, k) in va {
                    if let Some(&(_, q, h)) = vf.iter().find(|&&(jj, _, _)| jj == j) {
                        let fw = self.words.raise0(j as u64);
                        let orig = self.fresh_orig();
                        let di = self.alloc_node(S8Tag::N, fw, orig);
                        let sh_k = self.words.raise0(k);
                        let sh_h = self.words.raise0(h);
                        arcs.push(((S8Loc::Nd(di), 2), p, sh_k));
                        arcs.push(((S8Loc::Nd(di), 1), q, sh_h));
                        vs_final.insert(0, (j, (S8Loc::Nd(di), 0), 0));
                    } else {
                        vs_final.insert(0, (j, p, k));
                    }
                }
                ((S8Loc::Nd(ai), 2), vs_final)
            }
        }
    }

    fn link_ports(&mut self, a: S8Port, b: S8Port, w: i32) {
        if a == b {
            return;
        }
        self.mates.insert(a, (b, w));
        self.mates.insert(b, (a, WireDag::inv(w)));
        if let ((S8Loc::Nd(i), 0), (S8Loc::Nd(j), 0)) = (a, b) {
            if let Some(ni) = self.nodes.get(&i) {
                if ni.tag.is_pos() {
                    self.todo.push_back((i, j));
                } else {
                    self.todo.push_back((j, i));
                }
            }
        }
    }

    fn splice_arcs(&mut self, arcs: &[(S8Port, S8Port, i32)]) {
        let mut sock_arcs = Vec::new();
        for &(a, b, w) in arcs {
            if !a.0.is_sock() && !b.0.is_sock() {
                self.link_ports(a, b, w);
            } else {
                sock_arcs.push((a, b, w));
            }
        }
        if sock_arcs.is_empty() {
            return;
        }
        let mut adj: BTreeMap<S8Port, Vec<(S8Port, i32)>> = BTreeMap::new();
        let mut starts: Vec<(S8Port, S8Port, i32)> = Vec::new();
        for &(a, b, w) in sock_arcs.iter().rev() {
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, WireDag::inv(w)));
            if !a.0.is_sock() {
                starts.push((a, b, w));
            }
            if !b.0.is_sock() {
                starts.push((b, a, WireDag::inv(w)));
            }
        }
        for (a, mut cur, mut w) in starts {
            if self.mates.contains_key(&a) {
                continue;
            }
            let mut prev = a;
            while cur.0.is_sock() {
                let next_opt = adj
                    .get(&cur)
                    .and_then(|v| v.iter().copied().find(|&(dst, _)| dst != prev));
                match next_opt {
                    Some((dst, v_w)) => {
                        w = self.words.cat(w, v_w);
                        prev = cur;
                        cur = dst;
                    }
                    None => break,
                }
            }
            self.link_ports(a, cur, w);
        }
    }

    fn lift_aux(&mut self, i: u32, j: u32, x: u32, tag: S8Tag, arcs: &mut Vec<(S8Port, S8Port, i32)>) {
        let arity = tag.aux_pols().len();
        for idx in 0..arity {
            let k = (idx + 1) as u8;
            let pk = (S8Loc::Nd(x), k);
            if let Some((yh, v)) = self.mates.remove(&pk) {
                self.mates.remove(&yh);
                let dst = match yh {
                    (S8Loc::Nd(yid), yp) if yid == i || yid == j => (S8Loc::Sk(yid), yp),
                    other => other,
                };
                arcs.push(((S8Loc::Sk(x), k), dst, v));
            }
        }
    }

    /// Execute one pre-decided step `(pn_is_ann, la_bit)` and return newly allocated `P`/`N` node ids
    /// for Lohrey reflection tracking!
    pub fn fire_step(&mut self, pn_is_ann: bool, la_bit: bool) -> Option<(u32, u32, S8Tag, S8Tag, Vec<u32>)> {
        let (i, j) = self.todo.pop_front()?;
        let (ni, nj) = (*self.nodes.get(&i)?, *self.nodes.get(&j)?);
        let &(_, w) = self.mates.get(&(S8Loc::Nd(i), 0))?;
        let a = ni.tag;
        let wa = ni.fw;
        let oa = ni.orig;
        let b = nj.tag;
        let wb = nj.fw;
        let ob = nj.orig;

        self.nodes.remove(&i);
        self.nodes.remove(&j);
        self.mates.remove(&(S8Loc::Nd(i), 0));
        self.mates.remove(&(S8Loc::Nd(j), 0));
        let mut arcs: Vec<(S8Port, S8Port, i32)> = Vec::new();
        self.lift_aux(i, j, i, a, &mut arcs);
        self.lift_aux(i, j, j, b, &mut arcs);
        let l1 = (S8Loc::Sk(i), 1);
        let l2 = (S8Loc::Sk(i), 2);
        let r1 = (S8Loc::Sk(j), 1);
        let r2 = (S8Loc::Sk(j), 2);
        let mut created_pn: Vec<u32> = Vec::new();

        if a == S8Tag::Ep || b == S8Tag::En {
            let (ends, pols) = if a == S8Tag::Ep {
                ([r1, r2], b.aux_pols())
            } else {
                ([l1, l2], a.aux_pols())
            };
            for (&x, &pol) in ends.iter().zip(pols.iter()) {
                let tg = if pol { S8Tag::Ep } else { S8Tag::En };
                let ni_new = self.alloc_node(tg, WireDag::ID, 0);
                arcs.push((x, (S8Loc::Nd(ni_new), 0), WireDag::ID));
            }
        } else if (a == S8Tag::L && b == S8Tag::A)
            || (a == S8Tag::H && b == S8Tag::K)
            || (a == S8Tag::P && b == S8Tag::N && pn_is_ann)
        {
            let v = if a == S8Tag::L && b == S8Tag::A {
                self.words.bridge(w, la_bit)
            } else {
                w
            };
            if a == S8Tag::H {
                arcs.push((l1, r1, v));
            } else {
                arcs.push((l2, r2, v));
                arcs.push((l1, r1, v));
            }
        } else if a == S8Tag::L && b == S8Tag::K {
            let h = self.alloc_node(S8Tag::L, WireDag::ID, 0);
            let x = self.alloc_node(S8Tag::H, WireDag::ID, 0);
            let y = self.alloc_node(S8Tag::K, WireDag::ID, 0);
            arcs.push(((S8Loc::Nd(y), 1), (S8Loc::Nd(h), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(x), 1), (S8Loc::Nd(h), 1), WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(y), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(x), 0), WireDag::ID));
            arcs.push(((S8Loc::Nd(h), 0), r1, w));
        } else if a == S8Tag::H {
            let h = self.alloc_node(b, wb, ob);
            if b == S8Tag::P || b == S8Tag::N {
                created_pn.push(h);
            }
            arcs.push((l1, (S8Loc::Nd(h), 0), w));
            let ends = [r1, r2];
            for (idx, (&rk, &pol)) in ends.iter().zip(b.aux_pols().iter()).enumerate() {
                let vtg = if pol { S8Tag::H } else { S8Tag::K };
                let ni_new = self.alloc_node(vtg, WireDag::ID, 0);
                arcs.push(((S8Loc::Nd(h), (idx + 1) as u8), (S8Loc::Nd(ni_new), 1), WireDag::ID));
                arcs.push(((S8Loc::Nd(ni_new), 0), rk, WireDag::ID));
            }
        } else if a == S8Tag::P && b == S8Tag::K {
            let h = self.alloc_node(S8Tag::K, WireDag::ID, 0);
            let g = self.alloc_node(S8Tag::K, WireDag::ID, 0);
            let v = self.alloc_node(S8Tag::P, wa, oa);
            created_pn.push(v);
            arcs.push(((S8Loc::Nd(g), 1), (S8Loc::Nd(v), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(h), 1), (S8Loc::Nd(v), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(v), 0), r1, w));
            arcs.push((l2, (S8Loc::Nd(g), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(h), 0), WireDag::ID));
        } else if a == S8Tag::P && b == S8Tag::N {
            let u = self.words.cat(wb, WireDag::inv(w));
            let v = self.words.cat(wa, w);
            let c0 = self.alloc_node(S8Tag::N, u, ob);
            let c1 = self.alloc_node(S8Tag::N, u, ob);
            let f0 = self.alloc_node(S8Tag::P, v, oa);
            let f1 = self.alloc_node(S8Tag::P, v, oa);
            created_pn.extend_from_slice(&[c0, c1, f0, f1]);
            arcs.push(((S8Loc::Nd(c1), 2), (S8Loc::Nd(f1), 2), w));
            arcs.push(((S8Loc::Nd(c1), 1), (S8Loc::Nd(f0), 2), w));
            arcs.push(((S8Loc::Nd(c0), 2), (S8Loc::Nd(f1), 1), w));
            arcs.push(((S8Loc::Nd(c0), 1), (S8Loc::Nd(f0), 1), w));
            arcs.push(((S8Loc::Nd(f1), 0), r2, WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 0), r1, WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(c1), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(c0), 0), WireDag::ID));
        } else if a == S8Tag::P && b == S8Tag::A {
            let v = self.words.cat(wa, w);
            let c0 = self.alloc_node(S8Tag::A, WireDag::ID, 0);
            let c1 = self.alloc_node(S8Tag::A, WireDag::ID, 0);
            let f0 = self.alloc_node(S8Tag::N, v, oa);
            let f1 = self.alloc_node(S8Tag::P, v, oa);
            created_pn.extend_from_slice(&[f0, f1]);
            arcs.push(((S8Loc::Nd(c1), 2), (S8Loc::Nd(f1), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(c1), 1), (S8Loc::Nd(f0), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(c0), 2), (S8Loc::Nd(f1), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(c0), 1), (S8Loc::Nd(f0), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(f1), 0), r2, WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 0), r1, WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(c1), 0), w));
            arcs.push((l1, (S8Loc::Nd(c0), 0), w));
        } else if a == S8Tag::L && b == S8Tag::N {
            let inner = self.words.cat(wb, WireDag::inv(w));
            let lifted = self.words.lift(inner);
            let v = self.words.cat(WireDag::X_INV, lifted);
            let c0 = self.alloc_node(S8Tag::L, WireDag::ID, 0);
            let c1 = self.alloc_node(S8Tag::L, WireDag::ID, 0);
            let f0 = self.alloc_node(S8Tag::P, v, ob);
            let f1 = self.alloc_node(S8Tag::N, v, ob);
            created_pn.extend_from_slice(&[f0, f1]);
            arcs.push(((S8Loc::Nd(f1), 2), (S8Loc::Nd(c1), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(f1), 1), (S8Loc::Nd(c0), 2), WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 2), (S8Loc::Nd(c1), 1), WireDag::ID));
            arcs.push(((S8Loc::Nd(f0), 1), (S8Loc::Nd(c0), 1), WireDag::ID));
            arcs.push((l2, (S8Loc::Nd(f1), 0), WireDag::ID));
            arcs.push((l1, (S8Loc::Nd(f0), 0), WireDag::ID));
            arcs.push(((S8Loc::Nd(c1), 0), r2, w));
            arcs.push(((S8Loc::Nd(c0), 0), r1, w));
        }

        arcs.reverse();
        self.splice_arcs(&arcs);
        Some((i, j, a, b, created_pn))
    }
}

/// Complete telemetry report for a single closed-UTLC Unified Shared-Arena (`62C`) run!
#[derive(Clone, Debug)]
pub struct SharedArenaCaseResult {
    pub name: String,
    pub family: String,
    pub n_init: usize,
    pub u: u64,
    pub halted: bool,
    pub pn: u64,
    pub comm: u64,
    pub ann: u64,
    pub s0_origin_hits: u64,
    pub lohrey_hits: u64,
    pub s24_fused_queries: u64,
    pub w_fused_bf: usize,
    pub w_fused_nb: usize,
    pub fused_ops_bf: u64,
    pub fused_ops_nb: u64,
    pub sep_lohrey_nodes: usize,
    pub sep_bit_nodes_bf: usize,
    pub sep_bit_nodes_nb: usize,
    pub separate_arena_nodes_bf: usize,
    pub shared_arena_nodes_bf: usize,
    pub dedup_saved_bf: isize,
    pub shared_overlap_bf: usize,
    pub cross_dedup_hits_bf: u64,
    pub separate_arena_nodes_nb: usize,
    pub shared_arena_nodes_nb: usize,
    pub dedup_saved_nb: isize,
    pub shared_overlap_nb: usize,
    pub cross_dedup_hits_nb: u64,
    pub total_cv_work_bf: u64,
    pub total_cv_work_nb: u64,
    pub shared_max_level_bf: i32,
    pub shared_max_level_nb: i32,
    pub slp_gates: u64,
    pub lohrey_fused_bits: u64,
    pub cv_rounds_lean_b: u64,
    pub bitwidth_overflow_free: bool,
    pub coalesce_merges_bf: u64,
    pub coalesce_merges_nb: u64,
    pub lift_peels_bf: u64,
    pub lift_peels_nb: u64,
    pub ray_shortcuts_bf: u64,
    pub ray_shortcuts_nb: u64,
    pub germ_jumps: u64,
    pub max_d_fwd_bf: u64,
    pub max_d_fwd_nb: u64,
    pub max_detlc_dag_bf: usize,
    pub max_detlc_dag_nb: usize,
    // `v0.9.0` (`64C` Incremental `IncF2Inv` + Balanced-BST `DetLC` + `GateIntervalTree` Telemetry)
    pub f2_inc_detlc_ops: u64,
    pub f2_inc_query_ops: u64,
    pub f2_batch_63c_ops: u64,
    pub f2_inc_vs_batch_speedup: f64,
    pub w_online_bf: u64,
    pub w_online_nb: u64,
    pub total_misses_bf: u64,
    pub total_misses_nb: u64,
    pub total_hits_bf: u64,
    pub total_hits_nb: u64,
    pub conservation_ok_bf: bool,
    pub conservation_ok_nb: bool,
    pub h_tree_bf: i32,
    pub h_tree_nb: i32,
    pub h_loglen_bf: u32,
    pub h_loglen_nb: u32,
    pub log2_store_bf: u64,
    pub log2_store_nb: u64,
    pub rb_ram_ops_f2: u64,
    pub rb_ram_ops_bit_bf: u64,
    pub rb_ram_ops_bit_nb: u64,
    pub t_ram_bf: u64,
    pub t_ram_nb: u64,
    // `v0.9.1` (`66C` Zero-Alloc Top-Down LCP + PR #9 §4 Coalescing-ON/OFF & Top-Level/Recursive + `66B` Strahler!)
    pub lcp_calls_bf: u64,
    pub lcp_work_bf: u64,
    pub lcp_allocs_bf: u64,
    pub lcp_calls_nb: u64,
    pub lcp_work_nb: u64,
    pub lcp_allocs_nb: u64,
    pub pr9_bf_coal_on: Pr9Sec4Telemetry,
    pub pr9_bf_coal_off: Pr9Sec4Telemetry,
    pub pr9_nb_coal_on: Pr9Sec4Telemetry,
    pub pr9_nb_coal_off: Pr9Sec4Telemetry,
    pub max_calltree_1q_bf: u32,
    pub max_strahler_1q_bf: u32,
    pub mismatches: u64,
    pub leaks: u64,
    pub wall_ms: f64,
}

/// Run lockstep Separate-vs-Shared Arena (`Tier-1 Lohrey CompWP(F_2)` + `Tier-2 FusedDetLCRangeTable`)
/// across BOTH `BF` and `NB` AND BOTH coalescing-ON and coalescing-OFF (PR #9 §4!) on a closed-UTLC term!
pub fn run_shared_arena_opnet_case(
    name: &str,
    family: &str,
    arena: &TermArena,
    root: TermId,
    max_steps: u64,
) -> SharedArenaCaseResult {
    run_shared_arena_opnet_case_with_opts(name, family, arena, root, max_steps, false, false)
}

/// Parameterized variant supporting `use_binsearch_lcp` (`65C` H2H) and `track_calltree_strahler` (`66B` `D_strahler^{1Q}`)!
pub fn run_shared_arena_opnet_case_with_opts(
    name: &str,
    family: &str,
    arena: &TermArena,
    root: TermId,
    max_steps: u64,
    use_binsearch_lcp: bool,
    track_calltree_strahler: bool,
) -> SharedArenaCaseResult {
    let t0 = std::time::Instant::now();

    let mut g_bf = S8Graph::compile(arena, root);
    let mut g_nb = S8Graph::compile(arena, root);
    let n_init = g_bf.nodes.len();

    // Independent oracle for verifying ANN & COMM ground truth without affecting Separate/Shared arena counts
    let mut ref_bf_eval = DetLCBitPieceEvaluator::new(true);

    // Separate arenas
    let mut sep_lohrey_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut sep_bf_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut sep_nb_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut lohrey_sep = SharedOnlineLohreyTracker::from_initial_nodes(&mut sep_lohrey_td, &g_bf.nodes);
    let mut ft_bf_sep = FusedDetLCRangeTable::new();
    let mut ft_nb_sep = FusedDetLCRangeTable::new();

    // Unified Shared arenas (ONE single Cole-Vishkin `TurboDetLC` for BOTH `F_2` Lohrey AND `DetLCBit`!)
    let mut sh_bf_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut lohrey_sh_bf = SharedOnlineLohreyTracker::from_initial_nodes(&mut sh_bf_td, &g_bf.nodes);
    let mut ft_bf_sh = FusedDetLCRangeTable::new();
    ft_bf_sh.set_track_calltree_strahler(track_calltree_strahler);

    let mut sh_nb_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut lohrey_sh_nb = SharedOnlineLohreyTracker::from_initial_nodes(&mut sh_nb_td, &g_nb.nodes);
    let mut ft_nb_sh = FusedDetLCRangeTable::new();

    // PR #9 §4 Coalescing-OFF lockstep tables (`J_g = 0`, `M_g = |T_g^final|`)
    let mut nocoal_bf_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut ft_bf_nocoal = FusedDetLCRangeTable::new_with_coalescing(false);
    let mut nocoal_nb_td = TurboDetLC::new_with_lcp_mode(use_binsearch_lcp);
    let mut ft_nb_nocoal = FusedDetLCRangeTable::new_with_coalescing(false);

    let mut u = 0u64;
    let mut pn = 0u64;
    let mut comm = 0u64;
    let mut ann = 0u64;
    let mut s0_origin_hits = 0u64;
    let mut lohrey_hits = 0u64;
    let mut s24_fused_queries = 0u64;
    let mut mismatches = 0u64;
    let mut leaks = 0u64;
    let mut max_d_fwd_bf = 0u64;
    let mut max_d_fwd_nb = 0u64;
    let mut max_dag_bf = 0usize;
    let mut max_dag_nb = 0usize;

    for _ in 0..max_steps {
        let Some(&(i_p, j_p)) = g_bf.todo.front() else {
            break;
        };
        if g_nb.todo.front().copied() != Some((i_p, j_p)) {
            mismatches += 1;
            break;
        }
        let ni_bf = g_bf.nodes[&i_p];
        let nj_bf = g_bf.nodes[&j_p];
        let ni_nb = g_nb.nodes[&i_p];
        let nj_nb = g_nb.nodes[&j_p];
        if ni_bf.tag != ni_nb.tag || nj_bf.tag != nj_nb.tag {
            mismatches += 1;
            break;
        }

        let mut pn_is_ann = false;
        let mut pn_sgn_opt: Option<i8> = None;
        let mut la_bit_nb = false;

        if ni_bf.tag == S8Tag::P && nj_bf.tag == S8Tag::N {
            pn += 1;
            let w_bf = g_bf.mates[&(S8Loc::Nd(i_p), 0)].1;
            let wa_w_bf = g_bf.words.cat(ni_bf.fw, w_bf);
            let g_word_bf = g_bf.words.cat(wa_w_bf, WireDag::inv(nj_bf.fw));

            let w_nb = g_nb.mates[&(S8Loc::Nd(i_p), 0)].1;
            let wa_w_nb = g_nb.words.cat(ni_nb.fw, w_nb);
            let g_word_nb = g_nb.words.cat(wa_w_nb, WireDag::inv(nj_nb.fw));

            let is_ann = if ni_bf.orig != nj_bf.orig {
                s0_origin_hits += 1;
                false
            } else {
                let verify_mul = pn <= 1;
                let a_sep = lohrey_sep.query_pn(&mut sep_lohrey_td, i_p, j_p, verify_mul);
                let a_sh_b = lohrey_sh_bf.query_pn(&mut sh_bf_td, i_p, j_p, verify_mul);
                let a_sh_n = lohrey_sh_nb.query_pn(&mut sh_nb_td, i_p, j_p, verify_mul);
                if !(a_sep == a_sh_b && a_sh_b == a_sh_n) {
                    mismatches += 1;
                }
                if pn <= 8 {
                    lohrey_sh_bf.check_clean(&sh_bf_td, i_p);
                    lohrey_sh_nb.check_clean(&sh_nb_td, j_p);
                }
                if a_sh_b {
                    lohrey_hits += 1;
                    // Cross-check ANN ground truth against independent oracle without touching shared arena!
                    let r_ref = ref_bf_eval.eval_online_at_one(&g_bf.words.ops, g_word_bf);
                    if ref_bf_eval.st.compare_to_one(r_ref.pt) != Ordering::Equal {
                        mismatches += 1;
                    }
                }
                a_sh_b
            };

            if is_ann {
                pn_is_ann = true;
                pn_sgn_opt = Some(0);
                ann += 1;
            } else {
                s24_fused_queries += 1;
                comm += 1;
                let rb_sep = ft_bf_sep.eval_topsign_online(&mut sep_bf_td, &g_bf.words.ops, g_word_bf);
                let rb_sh = ft_bf_sh.eval_topsign_online(&mut sh_bf_td, &g_bf.words.ops, g_word_bf);
                let rb_nc = ft_bf_nocoal.eval_topsign_online(&mut nocoal_bf_td, &g_bf.words.ops, g_word_bf);
                let rn_sep = ft_nb_sep.eval_topsign_online(&mut sep_nb_td, &g_nb.words.ops, g_word_nb);
                let rn_sh = ft_nb_sh.eval_topsign_online(&mut sh_nb_td, &g_nb.words.ops, g_word_nb);
                let rn_nc = ft_nb_nocoal.eval_topsign_online(&mut nocoal_nb_td, &g_nb.words.ops, g_word_nb);

                if rb_sep.sgn == 0
                    || rb_sep.sgn != rb_sh.sgn
                    || rb_sh.sgn != rb_nc.sgn
                    || rb_sh.sgn != rn_sep.sgn
                    || rn_sep.sgn != rn_sh.sgn
                    || rn_sh.sgn != rn_nc.sgn
                    || rb_sep.pt.slot != rb_sh.pt.slot
                    || rb_sh.pt.slot != rb_nc.pt.slot
                    || sep_bf_td.length(rb_sep.pt.frac) != sh_bf_td.length(rb_sh.pt.frac)
                    || sh_bf_td.length(rb_sh.pt.frac) != nocoal_bf_td.length(rb_nc.pt.frac)
                    || rn_sep.pt.slot != rn_sh.pt.slot
                    || rn_sh.pt.slot != rn_nc.pt.slot
                    || sep_nb_td.length(rn_sep.pt.frac) != sh_nb_td.length(rn_sh.pt.frac)
                    || sh_nb_td.length(rn_sh.pt.frac) != nocoal_nb_td.length(rn_nc.pt.frac)
                {
                    mismatches += 1;
                }
                if !sh_bf_td.is_canonical_bit_rope(rb_sh.pt.frac)
                    || !sh_nb_td.is_canonical_bit_rope(rn_sh.pt.frac)
                {
                    leaks += 1;
                }
                let df_b = sh_bf_td.length(rb_sh.pt.frac).as_u64();
                let df_n = sh_nb_td.length(rn_sh.pt.frac).as_u64();
                max_d_fwd_bf = max_d_fwd_bf.max(df_b);
                max_d_fwd_nb = max_d_fwd_nb.max(df_n);
                max_dag_bf = max_dag_bf.max(rb_sh.max_trace_dag_nodes);
                max_dag_nb = max_dag_nb.max(rn_sh.max_trace_dag_nodes);
                pn_sgn_opt = Some(rb_sh.sgn);
            }
        } else if ni_bf.tag == S8Tag::L && nj_bf.tag == S8Tag::A {
            let w_nb = g_nb.mates[&(S8Loc::Nd(i_p), 0)].1;
            let r_la_sep = ft_nb_sep.eval_topsign_online(&mut sep_nb_td, &g_nb.words.ops, w_nb);
            let r_la_sh = ft_nb_sh.eval_topsign_online(&mut sh_nb_td, &g_nb.words.ops, w_nb);
            let r_la_nc = ft_nb_nocoal.eval_topsign_online(&mut nocoal_nb_td, &g_nb.words.ops, w_nb);
            if r_la_sep.sgn != r_la_sh.sgn || r_la_sh.sgn != r_la_nc.sgn {
                mismatches += 1;
            }
            la_bit_nb = r_la_sh.sgn <= 0;
        }

        let Some((ii_b, jj_b, a_b, b_b, created_b)) = g_bf.fire_step(pn_is_ann, false) else {
            break;
        };
        let Some((ii_n, jj_n, a_n, b_n, created_n)) = g_nb.fire_step(pn_is_ann, la_bit_nb) else {
            mismatches += 1;
            break;
        };
        if (ii_b, jj_b, a_b, b_b) != (ii_n, jj_n, a_n, b_n) || created_b != created_n {
            mismatches += 1;
        }

        lohrey_sep.update_after_step(&mut sep_lohrey_td, ii_b, jj_b, a_b, b_b, pn_sgn_opt, &created_b);
        lohrey_sh_bf.update_after_step(&mut sh_bf_td, ii_b, jj_b, a_b, b_b, pn_sgn_opt, &created_b);
        lohrey_sh_nb.update_after_step(&mut sh_nb_td, ii_n, jj_n, a_n, b_n, pn_sgn_opt, &created_n);
        u += 1;
    }

    leaks += lohrey_sh_bf.leaks
        + lohrey_sh_nb.leaks
        + ft_bf_sh.leaks
        + ft_nb_sh.leaks
        + sh_bf_td.bitwidth_overflows()
        + sh_nb_td.bitwidth_overflows();
    mismatches += lohrey_sep.mismatches + lohrey_sh_bf.mismatches + lohrey_sh_nb.mismatches;

    let pr9_bf_coal_on = ft_bf_sh.pr9_sec4_telemetry();
    let pr9_bf_coal_off = ft_bf_nocoal.pr9_sec4_telemetry();
    let pr9_nb_coal_on = ft_nb_sh.pr9_sec4_telemetry();
    let pr9_nb_coal_off = ft_nb_nocoal.pr9_sec4_telemetry();

    let conservation_ok_bf = ft_bf_sh.conservation_ok()
        && ft_bf_sep.conservation_ok()
        && ft_bf_nocoal.conservation_ok()
        && pr9_bf_coal_on.per_gate_conservation_ok
        && pr9_bf_coal_off.per_gate_conservation_ok
        && pr9_bf_coal_off.zero_j_when_off_ok;
    let conservation_ok_nb = ft_nb_sh.conservation_ok()
        && ft_nb_sep.conservation_ok()
        && ft_nb_nocoal.conservation_ok()
        && pr9_nb_coal_on.per_gate_conservation_ok
        && pr9_nb_coal_off.per_gate_conservation_ok
        && pr9_nb_coal_off.zero_j_when_off_ok;
    if !conservation_ok_bf || !conservation_ok_nb {
        mismatches += 1;
    }
    if !use_binsearch_lcp && (sh_bf_td.lcp_alloc_nodes_total() != 0 || sh_nb_td.lcp_alloc_nodes_total() != 0) {
        leaks += 1;
    }

    let w_fused_bf = ft_bf_sh.max_fused_width();
    let w_fused_nb = ft_nb_sh.max_fused_width();
    let w_online_bf = ft_bf_sh.max_w_online();
    let w_online_nb = ft_nb_sh.max_w_online();
    let f2_inc_detlc_ops = lohrey_sh_bf.f2_inc_detlc_ops;
    let f2_inc_query_ops = lohrey_sh_bf.f2_inc_query_ops;
    let f2_batch_63c_ops = lohrey_sh_bf.f2_batch_63c_ops;
    let f2_inc_vs_batch_speedup = lohrey_sh_bf.f2_inc_vs_batch_speedup();
    let rb_ram_ops_f2 = sh_bf_td.rb_ram_ops_f2();
    let rb_ram_ops_bit_bf = sh_bf_td.rb_ram_ops_bit();
    let rb_ram_ops_bit_nb = sh_nb_td.rb_ram_ops_bit();
    let t_ram_bf = rb_ram_ops_f2
        + f2_inc_detlc_ops
        + f2_inc_query_ops
        + rb_ram_ops_bit_bf
        + sh_bf_td.ops_bit()
        + ft_bf_sh.total_fused_ops
        + 17 * u
        + 1;
    let t_ram_nb = sh_nb_td.rb_ram_ops_f2()
        + lohrey_sh_nb.f2_inc_detlc_ops
        + lohrey_sh_nb.f2_inc_query_ops
        + rb_ram_ops_bit_nb
        + sh_nb_td.ops_bit()
        + ft_nb_sh.total_fused_ops
        + 17 * u
        + 1;

    let sep_lohrey_nodes = sep_lohrey_td.non_empty_nodes();
    let sep_bit_nodes_bf = sep_bf_td.non_empty_nodes();
    let sep_bit_nodes_nb = sep_nb_td.non_empty_nodes();
    let separate_arena_nodes_bf = sep_lohrey_nodes + sep_bit_nodes_bf;
    let separate_arena_nodes_nb = sep_lohrey_nodes + sep_bit_nodes_nb;
    let shared_arena_nodes_bf = sh_bf_td.non_empty_nodes();
    let shared_arena_nodes_nb = sh_nb_td.non_empty_nodes();
    let dedup_saved_bf = separate_arena_nodes_bf as isize - shared_arena_nodes_bf as isize;
    let dedup_saved_nb = separate_arena_nodes_nb as isize - shared_arena_nodes_nb as isize;

    let h_max_bf = 2u64
        .max(cv_nat_log2(max_d_fwd_bf.max(1)) + 2)
        .max(lohrey_sh_bf.slp_gates + 2);
    let h_max_nb = 2u64
        .max(cv_nat_log2(max_d_fwd_nb.max(1)) + 2)
        .max(lohrey_sh_nb.slp_gates + 2);
    let h_max = h_max_bf.max(h_max_nb);
    let log_n_max = 2u64.max(cv_nat_log2(u.max(1)) + 2);
    let s_init = shared_arena_nodes_bf.max(shared_arena_nodes_nb) as u64;
    let w_max = w_fused_bf.max(w_fused_nb) as u64;
    let b_exact = lohrey_fused_bits(
        n_init as u64,
        u,
        lohrey_sh_bf.slp_gates,
        w_max,
        h_max,
        log_n_max,
        s_init,
    );
    let bitwidth_overflow_free = check_concrete_cv_bitwidth_free(b_exact, w_max, h_max, log_n_max, s_init);
    if !bitwidth_overflow_free {
        mismatches += 1;
    }

    SharedArenaCaseResult {
        name: name.to_string(),
        family: family.to_string(),
        n_init,
        u,
        halted: g_bf.todo.is_empty(),
        pn,
        comm,
        ann,
        s0_origin_hits,
        lohrey_hits,
        s24_fused_queries,
        w_fused_bf,
        w_fused_nb,
        fused_ops_bf: ft_bf_sh.total_fused_ops,
        fused_ops_nb: ft_nb_sh.total_fused_ops,
        sep_lohrey_nodes,
        sep_bit_nodes_bf,
        sep_bit_nodes_nb,
        separate_arena_nodes_bf,
        shared_arena_nodes_bf,
        dedup_saved_bf,
        shared_overlap_bf: sh_bf_td.shared_both_nodes(),
        cross_dedup_hits_bf: sh_bf_td.cross_dedup_hits(),
        separate_arena_nodes_nb,
        shared_arena_nodes_nb,
        dedup_saved_nb,
        shared_overlap_nb: sh_nb_td.shared_both_nodes(),
        cross_dedup_hits_nb: sh_nb_td.cross_dedup_hits(),
        total_cv_work_bf: sh_bf_td.total_ops(),
        total_cv_work_nb: sh_nb_td.total_ops(),
        shared_max_level_bf: sh_bf_td.max_level(),
        shared_max_level_nb: sh_nb_td.max_level(),
        slp_gates: lohrey_sh_bf.slp_gates,
        lohrey_fused_bits: b_exact,
        cv_rounds_lean_b: cv_rounds_for_bits(b_exact),
        bitwidth_overflow_free,
        coalesce_merges_bf: ft_bf_sh.coalesce_merges,
        coalesce_merges_nb: ft_nb_sh.coalesce_merges,
        lift_peels_bf: ft_bf_sh.lift_peels,
        lift_peels_nb: ft_nb_sh.lift_peels,
        ray_shortcuts_bf: ft_bf_sh.ray_shortcuts,
        ray_shortcuts_nb: ft_nb_sh.ray_shortcuts,
        germ_jumps: ft_bf_sh.germ_jumps + ft_nb_sh.germ_jumps,
        max_d_fwd_bf,
        max_d_fwd_nb,
        max_detlc_dag_bf: max_dag_bf,
        max_detlc_dag_nb: max_dag_nb,
        f2_inc_detlc_ops,
        f2_inc_query_ops,
        f2_batch_63c_ops,
        f2_inc_vs_batch_speedup,
        w_online_bf,
        w_online_nb,
        total_misses_bf: ft_bf_sh.total_misses,
        total_misses_nb: ft_nb_sh.total_misses,
        total_hits_bf: ft_bf_sh.total_hits,
        total_hits_nb: ft_nb_sh.total_hits,
        conservation_ok_bf,
        conservation_ok_nb,
        h_tree_bf: sh_bf_td.max_level(),
        h_tree_nb: sh_nb_td.max_level(),
        h_loglen_bf: sh_bf_td.max_store_loglen(),
        h_loglen_nb: sh_nb_td.max_store_loglen(),
        log2_store_bf: sh_bf_td.log2_store(),
        log2_store_nb: sh_nb_td.log2_store(),
        rb_ram_ops_f2,
        rb_ram_ops_bit_bf,
        rb_ram_ops_bit_nb,
        t_ram_bf,
        t_ram_nb,
        lcp_calls_bf: sh_bf_td.lcp_calls(),
        lcp_work_bf: sh_bf_td.lcp_work_total(),
        lcp_allocs_bf: sh_bf_td.lcp_alloc_nodes_total(),
        lcp_calls_nb: sh_nb_td.lcp_calls(),
        lcp_work_nb: sh_nb_td.lcp_work_total(),
        lcp_allocs_nb: sh_nb_td.lcp_alloc_nodes_total(),
        pr9_bf_coal_on,
        pr9_bf_coal_off,
        pr9_nb_coal_on,
        pr9_nb_coal_off,
        max_calltree_1q_bf: ft_bf_sh.max_calltree_1q(),
        max_strahler_1q_bf: ft_bf_sh.max_strahler_1q(),
        mismatches,
        leaks,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

// -----------------------------------------------------------------------------
// 7E. Exact Floating-Exponent `BigDyad` + `FusedCompDAGEvaluator` + ALL 8 Abstract
//     Exponential Separators + Tier-4 Boundary + Shared-Arena Interleaved Stress!
// -----------------------------------------------------------------------------

/// Exact canonical floating-exponent arbitrary-precision dyadic `±mag * 2^exp`
/// (`mag` little-endian `Vec<u64>`, odd or empty for `0`). Zero external crates, zero `unsafe`!
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigDyad {
    pub neg: bool,
    pub mag: Vec<u64>,
    pub exp: i64,
}

impl BigDyad {
    pub fn zero() -> Self {
        Self {
            neg: false,
            mag: Vec::new(),
            exp: 0,
        }
    }

    pub fn one() -> Self {
        Self {
            neg: false,
            mag: vec![1],
            exp: 0,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }

    pub fn from_i64_exp(m: i64, e: i64) -> Self {
        if m == 0 {
            return Self::zero();
        }
        let neg = m < 0;
        let u = m.unsigned_abs();
        let tz = u.trailing_zeros();
        Self {
            neg,
            mag: vec![u >> tz],
            exp: e + tz as i64,
        }
    }

    pub fn from_u64_exp(u: u64, e: i64) -> Self {
        if u == 0 {
            return Self::zero();
        }
        let tz = u.trailing_zeros();
        Self {
            neg: false,
            mag: vec![u >> tz],
            exp: e + tz as i64,
        }
    }

    fn normalize(neg: bool, mut mag: Vec<u64>, mut exp: i64) -> Self {
        while mag.last().copied() == Some(0) {
            mag.pop();
        }
        if mag.is_empty() {
            return Self::zero();
        }
        let mut zero_words = 0usize;
        while zero_words < mag.len() && mag[zero_words] == 0 {
            zero_words += 1;
        }
        let tz_bits = mag[zero_words].trailing_zeros() as usize;
        if zero_words > 0 || tz_bits > 0 {
            let total_tz = zero_words * 64 + tz_bits;
            exp += total_tz as i64;
            if tz_bits == 0 {
                mag.drain(0..zero_words);
            } else {
                let n = mag.len() - zero_words;
                let mut out = vec![0u64; n];
                for i in 0..n {
                    let lo = mag[i + zero_words] >> tz_bits;
                    let hi = if i + zero_words + 1 < mag.len() {
                        mag[i + zero_words + 1] << (64 - tz_bits)
                    } else {
                        0
                    };
                    out[i] = lo | hi;
                }
                while out.last().copied() == Some(0) {
                    out.pop();
                }
                mag = out;
            }
        }
        Self { neg, mag, exp }
    }

    fn shl_vec(mag: &[u64], shift: usize) -> Vec<u64> {
        if mag.is_empty() || shift == 0 {
            return mag.to_vec();
        }
        let ws = shift / 64;
        let bs = shift % 64;
        let mut out = vec![0u64; mag.len() + ws + if bs > 0 { 1 } else { 0 }];
        if bs == 0 {
            out[ws..ws + mag.len()].copy_from_slice(mag);
        } else {
            let mut carry = 0u64;
            for (i, &w) in mag.iter().enumerate() {
                out[ws + i] = (w << bs) | carry;
                carry = w >> (64 - bs);
            }
            if carry != 0 {
                out[ws + mag.len()] = carry;
            } else {
                while out.last().copied() == Some(0) {
                    out.pop();
                }
            }
        }
        out
    }

    fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u128;
        for i in 0..n {
            let va = *a.get(i).unwrap_or(&0) as u128;
            let vb = *b.get(i).unwrap_or(&0) as u128;
            let s = va + vb + carry;
            out.push(s as u64);
            carry = s >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        out
    }

    fn cmp_mag(a: &[u64], b: &[u64]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn sub_mag_ge(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0u128;
        for i in 0..a.len() {
            let va = a[i] as u128;
            let vb = *b.get(i).unwrap_or(&0) as u128 + borrow;
            if va >= vb {
                out.push((va - vb) as u64);
                borrow = 0;
            } else {
                out.push(((1u128 << 64) + va - vb) as u64);
                borrow = 1;
            }
        }
        out
    }

    #[inline]
    fn bit_len(&self) -> usize {
        if let Some(&top) = self.mag.last() {
            (self.mag.len() - 1) * 64 + (u64::BITS - top.leading_zeros()) as usize
        } else {
            0
        }
    }

    pub fn scale2(&self, s: i64) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: self.neg,
                mag: self.mag.clone(),
                exp: self.exp + s,
            }
        }
    }

    pub fn negate(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
                exp: self.exp,
            }
        }
    }

    pub fn mul_u64(&self, k: u64) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        let tz = k.trailing_zeros();
        let ko = (k >> tz) as u128;
        let mut out = Vec::with_capacity(self.mag.len() + 1);
        let mut carry = 0u128;
        for &w in &self.mag {
            let p = (w as u128) * ko + carry;
            out.push(p as u64);
            carry = p >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        Self::normalize(self.neg, out, self.exp + tz as i64)
    }

    pub fn add(&self, o: &Self) -> Self {
        if self.is_zero() {
            return o.clone();
        }
        if o.is_zero() {
            return self.clone();
        }
        let (base_exp, a_vec, b_vec) = if self.exp >= o.exp {
            (o.exp, Self::shl_vec(&self.mag, (self.exp - o.exp) as usize), o.mag.clone())
        } else {
            (self.exp, self.mag.clone(), Self::shl_vec(&o.mag, (o.exp - self.exp) as usize))
        };
        if self.neg == o.neg {
            Self::normalize(self.neg, Self::add_mag(&a_vec, &b_vec), base_exp)
        } else {
            match Self::cmp_mag(&a_vec, &b_vec) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => Self::normalize(self.neg, Self::sub_mag_ge(&a_vec, &b_vec), base_exp),
                Ordering::Less => Self::normalize(o.neg, Self::sub_mag_ge(&b_vec, &a_vec), base_exp),
            }
        }
    }

    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.negate())
    }

    pub fn to_short_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let sign = if self.neg { "-" } else { "" };
        if self.mag.len() == 1 {
            format!("{}{}*2^{}", sign, self.mag[0], self.exp)
        } else {
            format!("{}({}b)*2^{}", sign, self.bit_len(), self.exp)
        }
    }
}

impl Ord for BigDyad {
    fn cmp(&self, o: &Self) -> Ordering {
        if self == o {
            return Ordering::Equal;
        }
        if self.is_zero() {
            return if o.neg { Ordering::Greater } else { Ordering::Less };
        }
        if o.is_zero() {
            return if self.neg { Ordering::Less } else { Ordering::Greater };
        }
        if self.neg != o.neg {
            return if self.neg { Ordering::Less } else { Ordering::Greater };
        }
        let s_top = self.bit_len() as i128 + self.exp as i128;
        let o_top = o.bit_len() as i128 + o.exp as i128;
        let mag_ord = if s_top != o_top {
            s_top.cmp(&o_top)
        } else if self.exp >= o.exp {
            let a = Self::shl_vec(&self.mag, (self.exp - o.exp) as usize);
            Self::cmp_mag(&a, &o.mag)
        } else {
            let b = Self::shl_vec(&o.mag, (o.exp - self.exp) as usize);
            Self::cmp_mag(&self.mag, &b)
        };
        if self.neg {
            mag_ord.reverse()
        } else {
            mag_ord
        }
    }
}

impl PartialOrd for BigDyad {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug)]
enum CompDagNode {
    Leaf { dx: BigDyad, slope: i64 },
    Shift { c: usize, da: i64, db: i64 },
    Cat { l: usize, r: usize },
    Comp { f: usize, g: usize },
}

#[derive(Clone, Debug)]
pub struct CompDagEvalResult {
    pub val: BigDyad,
    pub fused_width: usize,
    pub fused_ops: u64,
    pub jump_kind: &'static str,
    pub germ_jumps: u64,
}

/// Unified `FusedDetLCRangeTable` evaluator over `CompDAG` (`.leaf`, `.shift`, `.cat`, `.comp`)
/// with exact `BigDyad`, Adjacent Interval Coalescing, `FixedGermJump`, `PeriodicOrbitJump`,
/// and `ScaleOrbitJump` (`62C` -> Safe Rust)!
pub struct FusedCompDAGEvaluator {
    nodes: Vec<CompDagNode>,
    spans: Vec<(BigDyad, BigDyad)>,
}

impl Default for FusedCompDAGEvaluator {
    fn default() -> Self {
        Self::new()
    }
}

impl FusedCompDAGEvaluator {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            spans: Vec::new(),
        }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn add_leaf(&mut self, dx: BigDyad, slope: i64) -> usize {
        let idx = self.nodes.len();
        let dy = dx.scale2(slope);
        self.nodes.push(CompDagNode::Leaf { dx: dx.clone(), slope });
        self.spans.push((dx, dy));
        idx
    }

    pub fn add_shift(&mut self, c: usize, da: i64, db: i64) -> usize {
        let idx = self.nodes.len();
        let wc = self.spans[c].0.scale2(da);
        let hc = self.spans[c].1.scale2(da + db);
        self.nodes.push(CompDagNode::Shift { c, da, db });
        self.spans.push((wc, hc));
        idx
    }

    pub fn add_cat(&mut self, l: usize, r: usize) -> usize {
        let idx = self.nodes.len();
        let w = self.spans[l].0.add(&self.spans[r].0);
        let h = self.spans[l].1.add(&self.spans[r].1);
        self.nodes.push(CompDagNode::Cat { l, r });
        self.spans.push((w, h));
        idx
    }

    pub fn add_comp(&mut self, f: usize, g: usize) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(CompDagNode::Comp { f, g });
        self.spans.push((BigDyad::zero(), BigDyad::zero()));
        idx
    }

    fn eval_leaf_piece(&self, idx: usize, x: &BigDyad) -> (BigDyad, (BigDyad, Option<BigDyad>, i64, BigDyad), u64) {
        let (ref w_tot, ref h_tot) = self.spans[idx];
        if x >= w_tot {
            let off = h_tot.sub(w_tot);
            let y = h_tot.add(&x.sub(w_tot));
            return (y, (w_tot.clone(), None, 0, off), 1);
        }
        let mut da = 0i64;
        let mut db = 0i64;
        let mut rem = x.clone();
        let mut x_lo = BigDyad::zero();
        let mut y_lo = BigDyad::zero();
        let mut cur = idx;
        let mut ops = 0u64;
        loop {
            ops += 1;
            match self.nodes[cur] {
                CompDagNode::Leaf { ref dx, slope } => {
                    let dx_s = dx.scale2(da);
                    let sl = slope + db;
                    let y = y_lo.add(&rem.scale2(sl));
                    let off = y_lo.sub(&x_lo.scale2(sl));
                    let hi = x_lo.add(&dx_s);
                    return (y, (x_lo, Some(hi), sl, off), ops);
                }
                CompDagNode::Shift { c, da: d1, db: d2 } => {
                    da += d1;
                    db += d2;
                    cur = c;
                }
                CompDagNode::Cat { l, r } => {
                    let wl = self.spans[l].0.scale2(da);
                    if rem <= wl {
                        cur = l;
                    } else {
                        y_lo = y_lo.add(&self.spans[l].1.scale2(da + db));
                        x_lo = x_lo.add(&wl);
                        rem = rem.sub(&wl);
                        cur = r;
                    }
                }
                CompDagNode::Comp { .. } => unreachable!("eval_leaf_piece on Comp"),
            }
        }
    }

    fn sq_chain(&self, mut cur: usize) -> (usize, u32) {
        let mut s = 0u32;
        while let CompDagNode::Comp { f, g } = self.nodes[cur] {
            if f == g && s < 62 {
                s += 1;
                cur = f;
            } else {
                break;
            }
        }
        (cur, s)
    }

    fn certify_periodic(&self, g0: usize, x0: &BigDyad, n_steps: u64) -> Option<BigDyad> {
        let (y1, _, _) = self.eval_leaf_piece(g0, x0);
        let p = y1.sub(x0);
        if p <= BigDyad::zero() {
            return None;
        }
        let CompDagNode::Cat { l: head, r: train } = self.nodes[g0] else {
            return None;
        };
        let (ref w_head, ref h_head) = self.spans[head];
        if x0 <= w_head {
            return None;
        }
        let mut cur = train;
        while let CompDagNode::Cat { l, r } = self.nodes[cur] {
            if l == r {
                cur = l;
            } else {
                break;
            }
        }
        let (ref w_cell, ref h_cell) = self.spans[cur];
        if w_cell != &p || h_cell != &p || h_head.sub(w_head) != p {
            return None;
        }
        let end_x = x0.add(&p.mul_u64(n_steps - 1));
        if &end_x > &self.spans[g0].0 {
            return None;
        }
        let (y2, _, _) = self.eval_leaf_piece(g0, &x0.add(&p));
        if y2 != y1.add(&p) {
            return None;
        }
        Some(p)
    }

    fn certify_scale(&self, g0: usize, x0: &BigDyad, n_steps: u64) -> Option<i64> {
        let (y1, (_, _, sl1, c1), _) = self.eval_leaf_piece(g0, x0);
        if sl1 <= 0 || !c1.is_zero() || y1 != x0.scale2(sl1) {
            return None;
        }
        let CompDagNode::Cat { l: head, r: train } = self.nodes[g0] else {
            return None;
        };
        let (ref w_head, ref h_head) = self.spans[head];
        if x0 <= w_head || h_head != &w_head.scale2(sl1) {
            return None;
        }
        let mut cur = train;
        let mut shifts: Vec<i64> = Vec::new();
        while let CompDagNode::Cat { l, r } = self.nodes[cur] {
            if let CompDagNode::Shift { c, da, db } = self.nodes[r] {
                if c == l && db == 0 {
                    shifts.push(da);
                    cur = l;
                    continue;
                }
            }
            break;
        }
        if shifts.is_empty() {
            return None;
        }
        shifts.reverse();
        for (i, &sh) in shifts.iter().enumerate() {
            if i >= 62 || sh != (1i64 << i) {
                return None;
            }
        }
        let (ref w_cell, ref h_cell) = self.spans[cur];
        if w_cell != w_head || h_cell != &w_cell.scale2(sl1) {
            return None;
        }
        if shifts.len() < 63 && n_steps > (1u64 << shifts.len()) {
            return None;
        }
        let (y2, _, _) = self.eval_leaf_piece(g0, &y1);
        if y2 != y1.scale2(sl1) {
            return None;
        }
        Some(sl1)
    }

    pub fn eval_fused(&self, root: usize, x0: &BigDyad) -> CompDagEvalResult {
        let (g0, s) = self.sq_chain(root);
        if s >= 1 && !matches!(self.nodes[g0], CompDagNode::Comp { .. }) {
            let n_steps = 1u64 << s;
            let (_y1, (lo, hi, sl, c), p_ops) = self.eval_leaf_piece(g0, x0);
            if sl < 0 && c.is_zero() && lo.is_zero() && hi.as_ref().map(|h| x0 <= h).unwrap_or(true) {
                return CompDagEvalResult {
                    val: x0.scale2((n_steps as i64) * sl),
                    fused_width: 1,
                    fused_ops: p_ops + 1,
                    jump_kind: "fixed_germ",
                    germ_jumps: 1,
                };
            }
            if let Some(p) = self.certify_periodic(g0, x0, n_steps) {
                return CompDagEvalResult {
                    val: x0.add(&p.mul_u64(n_steps)),
                    fused_width: 1,
                    fused_ops: p_ops + s as u64 + 2,
                    jump_kind: "periodic_orbit_jump",
                    germ_jumps: 1,
                };
            }
            if let Some(r) = self.certify_scale(g0, x0, n_steps) {
                return CompDagEvalResult {
                    val: x0.scale2((n_steps as i64) * r),
                    fused_width: 1,
                    fused_ops: p_ops + s as u64 + 2,
                    jump_kind: "scale_orbit_jump",
                    germ_jumps: 1,
                };
            }
        }

        // General iterative lazy coalesced RangeTable_DAG evaluation
        let mut tables: BTreeMap<usize, Vec<(BigDyad, Option<BigDyad>, i64, BigDyad)>> = BTreeMap::new();
        let mut ops = 0u64;
        enum GoFr {
            Eval(usize, BigDyad),
            AfterG(usize),
        }
        let mut stk = vec![GoFr::Eval(root, x0.clone())];
        let mut cur_val = BigDyad::zero();
        while let Some(fr) = stk.pop() {
            match fr {
                GoFr::Eval(nid, x) => {
                    ops += 1;
                    if let CompDagNode::Comp { f, g } = self.nodes[nid] {
                        stk.push(GoFr::AfterG(f));
                        stk.push(GoFr::Eval(g, x));
                        continue;
                    }
                    if let Some(tbl) = tables.get(&nid) {
                        let mut hit = None;
                        for (lo_i, hi_i, sl_i, c_i) in tbl {
                            if lo_i <= &x && hi_i.as_ref().map(|h| &x <= h).unwrap_or(true) {
                                hit = Some(x.scale2(*sl_i).add(c_i));
                                break;
                            }
                        }
                        if let Some(v) = hit {
                            cur_val = v;
                            continue;
                        }
                    }
                    let (y, (mut lo_n, mut hi_n, sl_n, c_n), l_ops) = self.eval_leaf_piece(nid, &x);
                    ops += l_ops;
                    let entry = tables.entry(nid).or_default();
                    let mut out_tbl = Vec::with_capacity(entry.len() + 1);
                    for (lo_i, hi_i, sl_i, c_i) in entry.drain(..) {
                        if sl_i == sl_n && c_i == c_n {
                            let touch_a = hi_n.as_ref().map(|h| h >= &lo_i).unwrap_or(true);
                            let touch_b = hi_i.as_ref().map(|h| h >= &lo_n).unwrap_or(true);
                            if touch_a && touch_b {
                                if lo_i < lo_n {
                                    lo_n = lo_i;
                                }
                                hi_n = match (hi_n, hi_i) {
                                    (None, _) | (_, None) => None,
                                    (Some(a), Some(b)) => Some(if a >= b { a } else { b }),
                                };
                                continue;
                            }
                        }
                        out_tbl.push((lo_i, hi_i, sl_i, c_i));
                    }
                    out_tbl.push((lo_n, hi_n, sl_n, c_n));
                    *entry = out_tbl;
                    cur_val = y;
                }
                GoFr::AfterG(f) => {
                    let yg = core::mem::replace(&mut cur_val, BigDyad::zero());
                    stk.push(GoFr::Eval(f, yg));
                }
            }
        }
        let w = tables.values().map(|v| v.len()).max().unwrap_or(1);
        CompDagEvalResult {
            val: cur_val,
            fused_width: w,
            fused_ops: ops,
            jump_kind: if s == 0 { "lazy_compdag" } else { "tier4_no_jump" },
            germ_jumps: 0,
        }
    }
}

pub fn build_vernier_dag(k: u32) -> (FusedCompDAGEvaluator, usize) {
    let mut dag = FusedCompDAGEvaluator::new();
    let u1 = dag.add_leaf(BigDyad::from_u64_exp((1u64 << k) - 1, -(k as i64)), 0);
    let u2 = dag.add_leaf(BigDyad::from_u64_exp(1, -(k as i64)), 1);
    let mut g = dag.add_cat(u1, u2);
    for _ in 0..(k - 1) {
        g = dag.add_cat(g, g);
    }
    let mut f = dag.add_leaf(BigDyad::one(), 0);
    for i in 0..k {
        let f_sh = dag.add_shift(f, 0, 1i64 << (i + 1));
        f = dag.add_cat(f, f_sh);
    }
    let root = dag.add_comp(f, g);
    (dag, root)
}

pub fn build_periodic_staircase_dag(k: u32) -> (FusedCompDAGEvaluator, usize) {
    let mut dag = FusedCompDAGEvaluator::new();
    let p0a = dag.add_leaf(BigDyad::from_u64_exp(1, -1), 3);
    let p0b = dag.add_leaf(BigDyad::from_u64_exp(1, -1), 1);
    let head = dag.add_cat(p0a, p0b);
    let w0 = dag.add_leaf(BigDyad::one(), 0);
    let w1 = dag.add_leaf(BigDyad::one(), 1);
    let w2 = dag.add_leaf(BigDyad::from_u64_exp(2, 0), -1);
    let w12 = dag.add_cat(w1, w2);
    let cell = dag.add_cat(w0, w12);
    let mut train = cell;
    for _ in 0..k {
        train = dag.add_cat(train, train);
    }
    let g0 = dag.add_cat(head, train);
    let mut cur = g0;
    for _ in 0..k {
        cur = dag.add_comp(cur, cur);
    }
    (dag, cur)
}

pub fn build_geom_staircase_dag(k: u32) -> (FusedCompDAGEvaluator, usize) {
    let mut dag = FusedCompDAGEvaluator::new();
    let head = dag.add_leaf(BigDyad::from_u64_exp(4, 0), 1);
    let c0 = dag.add_leaf(BigDyad::one(), 1);
    let c1 = dag.add_leaf(BigDyad::one(), 2);
    let c2 = dag.add_leaf(BigDyad::from_u64_exp(2, 0), 0);
    let c12 = dag.add_cat(c1, c2);
    let cell = dag.add_cat(c0, c12);
    let mut train = cell;
    for i in 0..k {
        let sh = dag.add_shift(train, 1i64 << i, 0);
        train = dag.add_cat(train, sh);
    }
    let g0 = dag.add_cat(head, train);
    let mut cur = g0;
    for _ in 0..k {
        cur = dag.add_comp(cur, cur);
    }
    (dag, cur)
}

pub fn build_tier4_nss_dag(k: u32) -> (FusedCompDAGEvaluator, usize) {
    let mut dag = FusedCompDAGEvaluator::new();
    let h0 = dag.add_leaf(BigDyad::one(), 2);
    let h1 = dag.add_leaf(BigDyad::from_u64_exp(15, 0), 1);
    let head = dag.add_cat(h0, h1);
    let a0 = dag.add_leaf(BigDyad::from_u64_exp(4, 0), 1);
    let a1 = dag.add_leaf(BigDyad::from_u64_exp(4, 0), 2);
    let a2 = dag.add_leaf(BigDyad::from_u64_exp(8, 0), 0);
    let a12 = dag.add_cat(a1, a2);
    let ca = dag.add_cat(a0, a12);
    let b0 = dag.add_leaf(BigDyad::from_u64_exp(4, 0), 1);
    let b1 = dag.add_leaf(BigDyad::from_u64_exp(8, 0), 0);
    let b2 = dag.add_leaf(BigDyad::from_u64_exp(4, 0), 2);
    let b12 = dag.add_cat(b1, b2);
    let cb = dag.add_cat(b0, b12);
    let mut cur_a = ca;
    let mut cur_b = cb;
    for i in 0..k {
        let sh_b = dag.add_shift(cur_b, 1i64 << i, 0);
        let nxt_a = dag.add_cat(cur_a, sh_b);
        let sh_a = dag.add_shift(cur_a, 1i64 << i, 0);
        let nxt_b = dag.add_cat(cur_b, sh_a);
        cur_a = nxt_a;
        cur_b = nxt_b;
    }
    let g0 = dag.add_cat(head, cur_a);
    let mut cur = g0;
    for _ in 0..k {
        cur = dag.add_comp(cur, cur);
    }
    (dag, cur)
}

/// 3-gen Thompson-$F$ word `g_23 = x0^3 ; lift(X0)^2 ; X0^2` with exact interior non-dyadic
/// self-capturing fixed germ `cell(0, "01", 0, "0101")` (`p* = 1/3`), raised to `2^k` via squaring!
/// Triggers `FusedDetLCRangeTable`'s live `FixedGermJump` inside `eval_core`!
pub fn build_fixed_germ_fslp(k: usize) -> (Vec<WireOp>, i32) {
    let mut words = vec![
        WireOp::Id,         // 0
        WireOp::X,          // 1 = X_0, -1 = x_0
        WireOp::Lift(1),    // 2 = lift(X_0)
        WireOp::Cat(-1, -1),// 3 = x_0^2
        WireOp::Cat(3, -1), // 4 = x_0^3
        WireOp::Cat(2, 2),  // 5 = lift(X_0)^2
        WireOp::Cat(1, 1),  // 6 = X_0^2
        WireOp::Cat(4, 5),  // 7 = x_0^3 ; lift(X_0)^2
        WireOp::Cat(7, 6),  // 8 = g_23
    ];
    let mut cur = 8i32;
    for _ in 0..k {
        let nxt = words.len() as i32;
        words.push(WireOp::Cat(cur, cur));
        cur = nxt;
    }
    let prep1 = words.len() as i32;
    words.push(WireOp::Cat(-1, 2)); // x_0 ; lift(X_0)
    let prep = words.len() as i32;
    words.push(WireOp::Cat(prep1, 6)); // prep = x_0 ; lift(X_0) ; X_0^2 -> 3/8 = (0, "010")
    let fin = words.len() as i32;
    words.push(WireOp::Cat(prep, cur)); // prep ; g_23^{2^k}
    (words, fin)
}

#[derive(Clone, Debug)]
pub struct AbstractSepRow {
    pub separator: String,
    pub k: u32,
    pub dag_nodes: usize,
    pub fused_width: usize,
    pub fused_ops: u64,
    pub detlc_nodes: usize,
    pub germ_jumps: u64,
    pub jump_kind: String,
    pub detail: String,
    pub ok: bool,
}

#[derive(Clone, Debug)]
pub struct AbstractSeparatorsSummary {
    pub total_checks: usize,
    pub mismatches: u64,
    pub rows: Vec<AbstractSepRow>,
    pub wall_ms: f64,
}

/// Run ALL 8 Abstract Exponential Separators + direct Interior `FixedGermJump(2^30)` + Tier-4 Boundary
/// (`nonSelfSimilarStaircase(1..8)`) in Safe Rust (`0` mismatches, sub-ms)!
pub fn run_all_8_abstract_separators() -> AbstractSeparatorsSummary {
    let t0 = std::time::Instant::now();
    let mut mismatches = 0u64;
    let mut rows = Vec::new();

    // 1. 57B vernierCantorDAG(2, 4, 8, 12, 16)
    for &k in &[2u32, 4, 8, 12, 16] {
        let (dag, root) = build_vernier_dag(k);
        let r = dag.eval_fused(root, &BigDyad::from_u64_exp(3, -1));
        let expected = BigDyad::from_u64_exp(3, 0).add(&BigDyad::from_u64_exp(1, 2 - k as i64));
        let ok = r.val == expected;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "1_VernierCantorDAG_57B".into(),
            k,
            dag_nodes: dag.node_count(),
            fused_width: r.fused_width,
            fused_ops: r.fused_ops,
            detlc_nodes: 0,
            germ_jumps: r.germ_jumps,
            jump_kind: r.jump_kind.into(),
            detail: r.val.to_short_string(),
            ok,
        });
    }

    // 2. 58B periodicStaircaseSqDAG(2, 4, 8, 12, 16)
    for &k in &[2u32, 4, 8, 12, 16] {
        let (dag, root) = build_periodic_staircase_dag(k);
        let r = dag.eval_fused(root, &BigDyad::from_u64_exp(3, -1));
        let expected = BigDyad::from_u64_exp(3, -1).add(&BigDyad::from_u64_exp(4u64 << k, 0));
        let ok = r.val == expected && r.fused_width == 1 && r.germ_jumps == 1;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "2_PeriodicStaircaseSqDAG_58B".into(),
            k,
            dag_nodes: dag.node_count(),
            fused_width: r.fused_width,
            fused_ops: r.fused_ops,
            detlc_nodes: 0,
            germ_jumps: r.germ_jumps,
            jump_kind: r.jump_kind.into(),
            detail: r.val.to_short_string(),
            ok,
        });
    }

    // 3. 59B geomNonPeriodicStaircase(2, 4, 8, 12, 16)
    for &k in &[2u32, 4, 8, 12, 16] {
        let (dag, root) = build_geom_staircase_dag(k);
        let r = dag.eval_fused(root, &BigDyad::from_u64_exp(9, -1));
        let expected = BigDyad::from_u64_exp(9, (1i64 << k) - 1);
        let ok = r.val == expected && r.fused_width == 1 && r.germ_jumps == 1;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "3_GeomNonPeriodicStaircase_59B".into(),
            k,
            dag_nodes: dag.node_count(),
            fused_width: r.fused_width,
            fused_ops: r.fused_ops,
            detlc_nodes: 0,
            germ_jumps: r.germ_jumps,
            jump_kind: r.jump_kind.into(),
            detail: r.val.to_short_string(),
            ok,
        });
    }

    // 4. 59C/60C altTraceFSLP(8, 16, 24, 30)
    for &k in &[8u32, 16, 24, 30] {
        let (words, _mid_g, final_g) = build_alt_trace_fslp(k as usize);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        let (pt, ops, tr_dag) = ft.eval_exact_point_online(&mut td, &words, final_g);
        let ok = pt.slot == 0 && td.length(pt.frac) == FlatLen::ONE && td.first_sym(pt.frac) == 0;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "4_altTraceFSLP_59C_60C".into(),
            k,
            dag_nodes: words.len(),
            fused_width: ft.max_fused_width(),
            fused_ops: ops,
            detlc_nodes: td.non_empty_nodes(),
            germ_jumps: ft.germ_jumps,
            jump_kind: format!("max_trace_dag={}", tr_dag),
            detail: format!("rle_lb={}", (1u64 << (k + 1)) + 1),
            ok,
        });
    }

    // 5. Thue-Morse F-SLP(8, 16, 30)
    for &k in &[8u32, 16, 30] {
        let (words, final_g) = build_thue_morse_fslp(k as usize);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        let (pt, ops, tr_dag) = ft.eval_exact_point_online(&mut td, &words, final_g);
        let ok = pt.slot == 0 && td.length(pt.frac) == FlatLen::ONE && td.first_sym(pt.frac) == 0;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "5_ThueMorse_FSLP_60C".into(),
            k,
            dag_nodes: words.len(),
            fused_width: ft.max_fused_width(),
            fused_ops: ops,
            detlc_nodes: td.non_empty_nodes(),
            germ_jumps: ft.germ_jumps,
            jump_kind: format!("max_trace_dag={}", tr_dag),
            detail: format!("bits=2^{}", k),
            ok,
        });
    }

    // 6. Fibonacci F-SLP(14, 20, 40)
    for &k in &[14u32, 20, 40] {
        let (words, final_g) = build_fibonacci_fslp(k as usize);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        let (pt, ops, tr_dag) = ft.eval_exact_point_online(&mut td, &words, final_g);
        let ok = pt.slot == 0 && td.length(pt.frac) == FlatLen::ONE && td.first_sym(pt.frac) == 0;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "6_Fibonacci_FSLP_60C".into(),
            k,
            dag_nodes: words.len(),
            fused_width: ft.max_fused_width(),
            fused_ops: ops,
            detlc_nodes: td.non_empty_nodes(),
            germ_jumps: ft.germ_jumps,
            jump_kind: format!("max_trace_dag={}", tr_dag),
            detail: format!("fib_order={}", k),
            ok,
        });
    }

    // 7. ExpDfwd(12, 24, 30)
    for &k in &[12u32, 24, 30] {
        let (words, final_g) = build_exp_dfwd_fslp(k as usize);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        let (pt, ops, tr_dag) = ft.eval_exact_point_online(&mut td, &words, final_g);
        let ok = pt.slot == 1
            && td.length(pt.frac) == FlatLen::from_u64(1u64 << k)
            && td.is_all_zeros(pt.frac);
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "7_ExpDfwd_FSLP_60C".into(),
            k,
            dag_nodes: words.len(),
            fused_width: ft.max_fused_width(),
            fused_ops: ops,
            detlc_nodes: td.non_empty_nodes(),
            germ_jumps: ft.germ_jumps,
            jump_kind: format!("ray_sc={},dag={}", ft.ray_shortcuts, tr_dag),
            detail: format!("d_fwd=2^{}", k),
            ok,
        });
    }

    // 8a. LIVE FixedGermFSLP(10, 20, 30) (p* = 1/3, live `FixedGermJump` inside `eval_core`!)
    for &k in &[10u32, 20, 30] {
        let (words, final_g) = build_fixed_germ_fslp(k as usize);
        let mut td = TurboDetLC::new();
        let mut ft = FusedDetLCRangeTable::new();
        let (pt, ops, tr_dag) = ft.eval_exact_point_online(&mut td, &words, final_g);
        let expected_len = 2 * ((1u64 << k) + 1) + 1;
        let ok = pt.slot == 0
            && td.length(pt.frac) == FlatLen::from_u64(expected_len)
            && ft.germ_jumps >= 1;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "8_FixedGermFSLP_61C".into(),
            k,
            dag_nodes: words.len(),
            fused_width: ft.max_fused_width(),
            fused_ops: ops,
            detlc_nodes: td.non_empty_nodes(),
            germ_jumps: ft.germ_jumps,
            jump_kind: format!("live_fixed_germ_dag={}", tr_dag),
            detail: format!("out_len={}", expected_len),
            ok,
        });
    }

    // 8b. Direct Native-DetLC Interior Non-Dyadic FixedGermJump(2^30) on p*=1/12 & p*=225/254
    {
        let mut fg_td = TurboDetLC::new();
        let mk_bits = |td: &mut TurboDetLC, bs: &str| -> u32 {
            let mut r = 0u32;
            for ch in bs.bytes() {
                let s = if ch == b'1' { 1 } else { 0 };
                let bit = td.mk_run_u64(s, 1);
                r = td.concat(r, bit);
            }
            r
        };
        for &(lbl, p1_s, delta_s) in &[
            ("8b_DirectFixedGerm_p*=1/12", "0001", "01"),
            ("8b_DirectFixedGerm_p*=225/254", "1", "1100010"),
        ] {
            let p1_r = mk_bits(&mut fg_td, p1_s);
            let del_r = mk_bits(&mut fg_td, delta_s);
            let p2_r = fg_td.concat(p1_r, del_r);
            let pc_base = FusedPiece::Cell {
                s1: 0,
                p1: p1_r,
                s2: 0,
                p2: p2_r,
            };
            let z1 = fg_td.mk_run_u64(0, 1);
            let x0 = DetLCBitPoint {
                slot: 0,
                frac: fg_td.concat(p1_r, z1),
            };
            let mut cur_pt = x0;
            for _ in 0..8 {
                cur_pt = apply_fused_piece(&mut fg_td, pc_base, cur_pt).unwrap();
            }
            let rep8 = fg_td.repeat_rope_u64(del_r, 8);
            let pc_jmp8 = FusedPiece::Cell {
                s1: 0,
                p1: p1_r,
                s2: 0,
                p2: fg_td.concat(p1_r, rep8),
            };
            let jmp8 = apply_fused_piece(&mut fg_td, pc_jmp8, x0).unwrap();
            let n_big = 1u64 << 30;
            let rep_big = fg_td.repeat_rope_u64(del_r, n_big);
            let pc_jmp_big = FusedPiece::Cell {
                s1: 0,
                p1: p1_r,
                s2: 0,
                p2: fg_td.concat(p1_r, rep_big),
            };
            let jmp_big = apply_fused_piece(&mut fg_td, pc_jmp_big, x0).unwrap();
            let exp_len = p1_s.len() as u64 + (delta_s.len() as u64) * n_big + 1;
            let ok = jmp8 == cur_pt && fg_td.length(jmp_big.frac) == FlatLen::from_u64(exp_len);
            if !ok {
                mismatches += 1;
            }
            rows.push(AbstractSepRow {
                separator: lbl.into(),
                k: 30,
                dag_nodes: fg_td.dag_size(jmp_big.frac),
                fused_width: 1,
                fused_ops: 30,
                detlc_nodes: fg_td.non_empty_nodes(),
                germ_jumps: 1,
                jump_kind: "direct_fixed_germ_2pow30".into(),
                detail: format!("out_len={}", exp_len),
                ok,
            });
        }
    }

    // 9. Crisp Tier-4 Boundary: 60B nonSelfSimilarStaircase(1..8)
    for k in 1u32..=8 {
        let (dag, root) = build_tier4_nss_dag(k);
        let r = dag.eval_fused(root, &BigDyad::from_u64_exp(17, 0));
        let expected = BigDyad::from_u64_exp(19, 1i64 << k).sub(&BigDyad::from_u64_exp(2, 0));
        let ok = r.val == expected && r.fused_width == (1usize << k) && r.germ_jumps == 0;
        if !ok {
            mismatches += 1;
        }
        rows.push(AbstractSepRow {
            separator: "Tier4_NonSelfSimilarStaircase_60B".into(),
            k,
            dag_nodes: dag.node_count(),
            fused_width: r.fused_width,
            fused_ops: r.fused_ops,
            detlc_nodes: 0,
            germ_jumps: r.germ_jumps,
            jump_kind: r.jump_kind.into(),
            detail: format!("W=2^{}={}", k, r.fused_width),
            ok,
        });
    }

    AbstractSeparatorsSummary {
        total_checks: rows.len(),
        mismatches,
        rows,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

#[derive(Clone, Debug)]
pub struct SharedArenaInterleavedStressResult {
    pub mismatches: u64,
    pub leaks: u64,
    pub separate_f2_nodes: usize,
    pub separate_bit_nodes: usize,
    pub separate_total_nodes: usize,
    pub shared_total_nodes: usize,
    pub dedup_saved_nodes: isize,
    pub shared_overlap_nodes: usize,
    pub cross_dedup_hits: u64,
    pub shared_total_cv_ops: u64,
    pub wall_ms: f64,
}

/// Sprint `62C` Shared-Arena Interleaved Stress Test: interleaves Tier-1 Lohrey `CompWP(F_2)`
/// (`ThueMorse_F2(14)` + `Fib_F2(24)`) AND Tier-2 `FusedDetLCRangeTable` (`altTrace(30)`,
/// `Thue-Morse(20)`, `Fibonacci(30)`, `ExpDfwd(30)`, `FixedGerm(30)`) inside ONE SINGLE shared
/// `TurboDetLC` arena vs two separate arenas (`0` mismatches, `0` leaks)!
pub fn run_shared_arena_interleaved_stress() -> SharedArenaInterleavedStressResult {
    let t0 = std::time::Instant::now();
    let mut sep_f2_td = TurboDetLC::new();
    let mut sep_bit_td = TurboDetLC::new();
    let mut sh_td = TurboDetLC::new();
    let mut mismatches = 0u64;

    let (g_tm, _) = build_thue_morse_f2_slp(14, false);
    let (g_fb, _) = build_fib_f2_slp(24, false);

    let run_f2 = |td: &mut TurboDetLC, gates: &[F2SlpGate]| -> bool {
        let mut eng = SharedLohreyF2Ops::new(false);
        let mut vals: Vec<DetLCF2Rope> = Vec::with_capacity(gates.len());
        for &g in gates {
            let v = match g {
                F2SlpGate::Empty => eng.empty(),
                F2SlpGate::Lit(x) => eng.single(td, x),
                F2SlpGate::Cat(l, r) => eng.mul(td, vals[l], vals[r]),
                F2SlpGate::Inv(u) => vals[u].rev_inv(),
                F2SlpGate::Sigma(u) => vals[u].sigma(),
            };
            vals.push(v);
        }
        vals.last().map(|r| r.fwd == 0).unwrap_or(true)
    };

    if !run_f2(&mut sep_f2_td, &g_tm) || !run_f2(&mut sh_td, &g_tm) {
        mismatches += 1;
    }
    if !run_f2(&mut sep_f2_td, &g_fb) || !run_f2(&mut sh_td, &g_fb) {
        mismatches += 1;
    }

    let (w_alt, _, gid_alt) = build_alt_trace_fslp(30);
    let (w_tm, gid_tm) = build_thue_morse_fslp(20);
    let (w_fb, gid_fb) = build_fibonacci_fslp(30);
    let (w_df, gid_df) = build_exp_dfwd_fslp(30);
    let (w_fg, gid_fg) = build_fixed_germ_fslp(30);

    let cases: [(&[WireOp], i32, u8); 5] = [
        (&w_alt, gid_alt, 0),
        (&w_tm, gid_tm, 0),
        (&w_fb, gid_fb, 0),
        (&w_df, gid_df, 1),
        (&w_fg, gid_fg, 2),
    ];

    for &(words, gid, kind) in &cases {
        let mut ft_sep = FusedDetLCRangeTable::new();
        let mut ft_sh = FusedDetLCRangeTable::new();
        let (pt1, _, _) = ft_sep.eval_exact_point_online(&mut sep_bit_td, words, gid);
        let (pt2, _, _) = ft_sh.eval_exact_point_online(&mut sh_td, words, gid);
        if pt1.slot != pt2.slot || sep_bit_td.length(pt1.frac) != sh_td.length(pt2.frac) {
            mismatches += 1;
        }
        match kind {
            0 => {
                if pt2.slot != 0 || sh_td.length(pt2.frac) != FlatLen::ONE || sh_td.first_sym(pt2.frac) != 0 {
                    mismatches += 1;
                }
            }
            1 => {
                if pt2.slot != 1
                    || sh_td.length(pt2.frac) != FlatLen::from_u64(1u64 << 30)
                    || !sh_td.is_all_zeros(pt2.frac)
                {
                    mismatches += 1;
                }
            }
            _ => {
                let exp_len = 2 * ((1u64 << 30) + 1) + 1;
                if pt2.slot != 0
                    || sh_td.length(pt2.frac) != FlatLen::from_u64(exp_len)
                    || ft_sh.germ_jumps < 1
                {
                    mismatches += 1;
                }
            }
        }
    }

    let sep_f2 = sep_f2_td.non_empty_nodes();
    let sep_bit = sep_bit_td.non_empty_nodes();
    let sep_tot = sep_f2 + sep_bit;
    let sh_tot = sh_td.non_empty_nodes();
    SharedArenaInterleavedStressResult {
        mismatches,
        leaks: sh_td.bitwidth_overflows(),
        separate_f2_nodes: sep_f2,
        separate_bit_nodes: sep_bit,
        separate_total_nodes: sep_tot,
        shared_total_nodes: sh_tot,
        dedup_saved_nodes: sep_tot as isize - sh_tot as isize,
        shared_overlap_nodes: sh_td.shared_both_nodes(),
        cross_dedup_hits: sh_td.cross_dedup_hits(),
        shared_total_cv_ops: sh_td.total_ops(),
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

// =============================================================================
// 8. Sprint 64B `CascadingSplitDAG(k)` (`W = 2^k` from `Q = 1`) vs `bfBridge` (`W = 1` on `Q = 16`)
// =============================================================================

/// Exact canonical encoding of positive dyadic `p / 2^q` (`p >= 1`) into `DetLCBitPoint`!
/// Convention: `1 = (0, 0)`, integers `n >= 1` are `(n - 1, 0)`, and non-integers `slot + rem / 2^q`
/// (`rem in 1..2^q` odd) have canonical `q`-bit MSB-first binary fractional part of `rem - 1`
/// (which always ends in `0`!).
pub fn encode_dyadic_to_detlc(td: &mut TurboDetLC, mut p: u64, mut q: u32) -> DetLCBitPoint {
    debug_assert!(p >= 1, "Thompson-F domain is strictly positive dyadics");
    while q > 0 && (p & 1) == 0 {
        p >>= 1;
        q -= 1;
    }
    if q == 0 {
        return DetLCBitPoint {
            slot: p - 1,
            frac: 0,
        };
    }
    let denom = 1u64 << q;
    let slot = (p - 1) / denom;
    let rem = p - slot * denom; // 1 <= rem < denom, odd -> rem - 1 is even, < denom
    let val = rem - 1;
    let mut seq = Vec::with_capacity(q as usize);
    for bit_idx in (0..q).rev() {
        seq.push(((val >> bit_idx) & 1) as u32);
    }
    let raw = td.from_seq_scratch(&seq);
    let frac = td.strip_trailing_ones(raw);
    DetLCBitPoint { slot, frac }
}

/// Exact mirror of Sprint 64B Lean Theorem 2 `cascadingSplitDAG k`:
/// `S = 6k + 7` Thompson-$F$ DAG gates where SINGLE query `x_0 = 5/2` produces exact
/// `W_online(comb) = W_online(step_g) = 2^k` and `iter_chain = [1, 2, 4, ..., 2^k]`!
pub fn build_cascading_split_dag_words(k: usize) -> (Vec<WireOp>, i32, i32, Vec<i32>) {
    let mut words: Vec<WireOp> = vec![
        WireOp::Id,        // 0: id
        WireOp::X,         // 1: X_0
        WireOp::Raise0(1), // 2: x_0
        WireOp::Lift(1),   // 3: X_1 = lift(X_0)
        WireOp::Cat(2, 3), // 4: uStep = x_0 ; X_1
        WireOp::Lift(4),   // 5: c_0 = lift(uStep)
    ];
    let mut x_pows: Vec<i32> = vec![2];
    let mut cap_x_pows: Vec<i32> = vec![1];
    for _ in 0..k {
        let xp = *x_pows.last().unwrap();
        words.push(WireOp::Cat(xp, xp));
        x_pows.push((words.len() - 1) as i32);
        let cap_xp = *cap_x_pows.last().unwrap();
        words.push(WireOp::Cat(cap_xp, cap_xp));
        cap_x_pows.push((words.len() - 1) as i32);
    }
    let mut comb: i32 = 5;
    for j in 0..k {
        words.push(WireOp::Cat(cap_x_pows[j + 1], comb));
        let t1 = (words.len() - 1) as i32;
        words.push(WireOp::Cat(t1, x_pows[j + 1]));
        let sh = (words.len() - 1) as i32;
        words.push(WireOp::Cat(comb, sh));
        comb = (words.len() - 1) as i32;
    }
    words.push(WireOp::Cat(comb, x_pows[1]));
    let step_g = (words.len() - 1) as i32;
    let mut it = step_g;
    let mut iters = vec![step_g];
    for _ in 0..k {
        words.push(WireOp::Cat(it, it));
        it = (words.len() - 1) as i32;
        iters.push(it);
    }
    (words, comb, step_g, iters)
}

#[derive(Clone, Debug)]
pub struct CascadingSplitContrastRow {
    pub k: usize,
    pub s_gates: usize,
    pub target_2_pow_k: usize,
    pub unshielded_w_comb: usize,
    pub unshielded_w_step: usize,
    pub unshielded_w_online_comb: u64,
    pub unshielded_iter_chain: Vec<usize>,
    pub unshielded_total_misses: u64,
    pub unshielded_conservation_ok: bool,
    pub bf_shielded_w_max: usize,
    pub bf_shielded_w_comb: usize,
    pub bf_shielded_total_misses: u64,
    pub bf_shielded_conservation_ok: bool,
    pub exact_value_ok: bool,
    pub ok: bool,
}

/// Run exact `64B` `CascadingSplitDAG(k)` (`Q = 1` at `5/2` -> `W = 2^k`) vs
/// `bfBridge(CascadingSplitDAG(k))` (`Q = 16` points `(2m+1)/32` -> `W_max = 1, W_comb = 0, misses = 1`)!
pub fn run_cascading_split_contrast(k: usize) -> CascadingSplitContrastRow {
    let (words, comb, step_g, iters) = build_cascading_split_dag_words(k);
    let root = *iters.last().unwrap();
    let target = 1usize << k;

    // A. Unshielded `CascadingSplitDAG(k)` on SINGLE query `x_0 = 5/2`!
    //    (Disable speculative `FixedGermJump` probe so the exact `66B` binary call-tree Strahler = `k`
    //    is measured cleanly without pre-caching leaf 1 out of `2^k`!)
    let mut td_u = TurboDetLC::new();
    let mut ft_u = FusedDetLCRangeTable::new();
    ft_u.set_enable_germ_jump(false);
    ft_u.set_track_calltree_strahler(true);
    let x0 = encode_dyadic_to_detlc(&mut td_u, 5, 1);
    let (pt_u, _, _) = ft_u.eval_point_online(&mut td_u, &words, root, x0);
    let exp_slot = 2 * (1u64 << k) + 2;
    let ones = td_u.mk_run_u64(1, 1u64 << k);
    let zero = td_u.mk_run_u64(0, 1);
    let exp_frac = td_u.concat(ones, zero);
    let mut exact_ok = pt_u.slot == exp_slot && pt_u.frac == exp_frac;
    let strahler_u = ft_u.max_strahler_1q();
    if strahler_u as usize != k {
        exact_ok = false;
    }
    // Also cross-check production `enable_germ_jump = true` yields the exact same value & `W = 2^k`!
    {
        let mut td_p = TurboDetLC::new();
        let mut ft_p = FusedDetLCRangeTable::new();
        let x0_p = encode_dyadic_to_detlc(&mut td_p, 5, 1);
        let (pt_p, _, _) = ft_p.eval_point_online(&mut td_p, &words, root, x0_p);
        if pt_p.slot != exp_slot || td_p.length(pt_p.frac) != td_u.length(exp_frac) || ft_p.gate_width(comb) != target {
            exact_ok = false;
        }
    }

    let w_comb = ft_u.gate_width(comb);
    let w_step = ft_u.gate_width(step_g);
    let w_on_comb = ft_u.gate_misses(comb);
    let iter_chain: Vec<usize> = iters.iter().rev().map(|&g| ft_u.gate_width(g)).collect();
    let exp_chain: Vec<usize> = (0..=k).map(|j| 1usize << j).collect();
    let cons_u = ft_u.conservation_ok();

    // B. `bfBridge(CascadingSplitDAG(k))` (`Bridge(root, false)`) queried on Q = 16 points `(2m+1)/32`!
    let mut words_bf = words.clone();
    words_bf.push(WireOp::Bridge(root, false));
    let bf_gid = (words_bf.len() - 1) as i32;
    let mut td_bf = TurboDetLC::new();
    let mut ft_bf = FusedDetLCRangeTable::new();
    for m in 0..16u64 {
        let qpt = encode_dyadic_to_detlc(&mut td_bf, 2 * m + 1, 5);
        let (y_bf, _, _) = ft_bf.eval_point_online(&mut td_bf, &words_bf, bf_gid, qpt);
        let exp_y = encode_dyadic_to_detlc(&mut td_bf, 2 * m + 1, 6);
        if y_bf != exp_y {
            exact_ok = false;
        }
    }
    let bf_w_max = ft_bf.max_fused_width();
    let bf_w_comb = ft_bf.gate_width(comb);
    let bf_misses = ft_bf.total_misses;
    let cons_bf = ft_bf.conservation_ok();

    let ok = exact_ok
        && cons_u
        && cons_bf
        && w_comb == target
        && w_step == target
        && iter_chain == exp_chain
        && bf_w_max == 1
        && bf_w_comb == 0
        && bf_misses == 1;

    CascadingSplitContrastRow {
        k,
        s_gates: words.len(),
        target_2_pow_k: target,
        unshielded_w_comb: w_comb,
        unshielded_w_step: w_step,
        unshielded_w_online_comb: w_on_comb,
        unshielded_iter_chain: iter_chain,
        unshielded_total_misses: ft_u.total_misses,
        unshielded_conservation_ok: cons_u,
        bf_shielded_w_max: bf_w_max,
        bf_shielded_w_comb: bf_w_comb,
        bf_shielded_total_misses: bf_misses,
        bf_shielded_conservation_ok: cons_bf,
        exact_value_ok: exact_ok,
        ok,
    }
}

// =============================================================================
// 9. Track `66B` `SamePieceMergedDiamondDAG(k)` Collapse + Track `66C` Zero-Alloc
//    `det_lc_lcp_top_down` Height-Scaling & Head-to-Head Benchmark Suite (`v0.9.1`)
// =============================================================================

/// Exact mirror of Track `66B` Lean Theorem 1 `samePieceMergedDiamondDAG k`:
/// `k + 1` active gates (`1 = WireOp::X`, `j + 1 = WireOp::Cat(j, j)` for `1 <= j <= k`) —
/// **100% UNSHIELDED** (`0` `.lift`, `0` `.bridge`), exact `2^k` static paths, YET collapses
/// purely via `SamePieceMerged` to `W_max <= 2`, `total_misses <= 2(k + 1)`, `D_strahler^{1Q} == 0`!
pub fn build_same_piece_merged_diamond_dag(k: usize) -> (Vec<WireOp>, i32) {
    let mut words = Vec::with_capacity(k + 2);
    words.push(WireOp::Id); // 0
    words.push(WireOp::X);  // 1: genX (`x/2` on `(0, 2]`, `x - 1` on `(2, ∞)`)
    for j in 1..=k {
        words.push(WireOp::Cat(j as i32, j as i32));
    }
    let root = (k + 1) as i32;
    (words, root)
}

#[derive(Clone, Debug)]
pub struct SamePieceDiamondRow {
    pub k: usize,
    pub static_paths: u64,
    pub w_max_coal_on: usize,
    pub total_misses_coal_on: u64,
    pub w_max_coal_off: usize,
    pub total_misses_coal_off: u64,
    pub strahler_1q: u32,
    pub calltree_1q: u32,
    pub pr9_on: Pr9Sec4Telemetry,
    pub pr9_off: Pr9Sec4Telemetry,
    pub ok: bool,
}

/// Run exact `66B` Theorem 1 `SamePieceMergedDiamondDAG(k)` across mixed unshielded queries
/// (`x_1 = 3/2 ∈ (1, 2]` strictly non-linear + `x_2 = 2^k + 2 ∈ (2^k + 1, ∞)`) with BOTH
/// coalescing-ON and coalescing-OFF + Horton-Strahler `D_strahler^{1Q}` tracking!
pub fn run_same_piece_merged_diamond_contrast(k: usize) -> SamePieceDiamondRow {
    let (words, root) = build_same_piece_merged_diamond_dag(k);
    let mut td_on = TurboDetLC::new();
    let mut ft_on = FusedDetLCRangeTable::new_with_coalescing(true);
    ft_on.set_track_calltree_strahler(true);

    let mut td_off = TurboDetLC::new();
    let mut ft_off = FusedDetLCRangeTable::new_with_coalescing(false);
    ft_off.set_track_calltree_strahler(true);

    // Query 1: x = 3/4 (slot = 0, frac = [1, 0]), strictly non-linear contracting region (0, 1]
    // Query 2: x = 2^k + 2 (slot = 2^k + 1, frac = 0), high ray (2^k + 1, ∞)
    // Query 3: x = 5/8 (slot = 0, frac = [1, 0, 0]), distinct point hitting same cached piece!
    let q_specs = [
        (3u64, 2u32),
        ((1u64 << k) + 2, 0u32),
        (5u64, 3u32),
    ];
    let mut exact_ok = true;
    for &(p, q) in &q_specs {
        let x_on = encode_dyadic_to_detlc(&mut td_on, p, q);
        let x_off = encode_dyadic_to_detlc(&mut td_off, p, q);
        let (y_on, _, _) = ft_on.eval_point_online(&mut td_on, &words, root, x_on);
        let (y_off, _, _) = ft_off.eval_point_online(&mut td_off, &words, root, x_off);
        if y_on.slot != y_off.slot || td_on.length(y_on.frac) != td_off.length(y_off.frac) {
            exact_ok = false;
        }
    }
    let pr9_on = ft_on.pr9_sec4_telemetry();
    let pr9_off = ft_off.pr9_sec4_telemetry();
    let ok = exact_ok
        && pr9_on.per_gate_conservation_ok
        && pr9_off.per_gate_conservation_ok
        && pr9_off.zero_j_when_off_ok
        && ft_on.max_fused_width() <= 2
        && ft_on.total_misses <= 2 * (k as u64 + 1)
        && ft_off.max_fused_width() <= 2
        && ft_off.total_misses <= 2 * (k as u64 + 1)
        && ft_on.max_strahler_1q() == 0
        && ft_off.max_strahler_1q() == 0
        && td_on.lcp_alloc_nodes_total() == 0;

    SamePieceDiamondRow {
        k,
        static_paths: 1u64 << k,
        w_max_coal_on: ft_on.max_fused_width(),
        total_misses_coal_on: ft_on.total_misses,
        w_max_coal_off: ft_off.max_fused_width(),
        total_misses_coal_off: ft_off.total_misses,
        strahler_1q: ft_on.max_strahler_1q(),
        calltree_1q: ft_on.max_calltree_1q(),
        pr9_on,
        pr9_off,
        ok,
    }
}

/// Build canonical Thue-Morse rope pair `(TM_k, TM_k_bar)` of length `2^k` in `O(k)` concats.
pub fn build_thue_morse_detlc_pair(td: &mut TurboDetLC, k: u32) -> (u32, u32) {
    let mut a = td.mk_run_u64(0, 1);
    let mut b = td.mk_run_u64(1, 1);
    for _ in 0..k {
        let na = td.concat(a, b);
        let nb = td.concat(b, a);
        a = na;
        b = nb;
    }
    (a, b)
}

#[derive(Clone, Debug)]
pub struct LcpScalingRow {
    pub k: u32,
    pub rope_len: u64,
    pub expected_lcp: u64,
    pub got_lcp_66c: u64,
    pub got_lcp_65c: u64,
    pub h_tree: i32,
    pub h_loglen: u32,
    pub work_65c_binsearch: u64,
    pub work_66c_topdown: u64,
    pub work_66c_lean: u64,
    pub allocs_65c: usize,
    pub allocs_66c: usize,
    pub speedup_x: f64,
    pub char_at_boundary_ok: bool,
    pub ok: bool,
}

/// Track `66C` Height-Scaling LCP Sweep (`k = 4, 8, 12, 16, 20, 24, 30` -> up to `2^{30}`-bit ropes!):
/// directly compares `65C lcp_binsearch` (`O(H^2 · r · B)` + store allocs) vs `66C det_lc_lcp_top_down`
/// (`O(H · r)`, **`0` store allocations**!), verifying exact LCP + `rope_char_at` boundary check!
pub fn run_lcp_height_scaling_bench() -> Vec<LcpScalingRow> {
    let mut rows = Vec::new();
    for &k in &[4u32, 8, 12, 16, 20, 24, 30] {
        let mut td66 = TurboDetLC::new_with_lcp_mode(false);
        let mut td65 = TurboDetLC::new_with_lcp_mode(true);
        let (a66, b66) = build_thue_morse_detlc_pair(&mut td66, k);
        let (a65, b65) = build_thue_morse_detlc_pair(&mut td65, k);
        // Construct length-(2^{k+1} + 2^{k-1} + 1) canonical ropes sharing an exact prefix of length 2^k + 2^{k-1}!
        let half = 1u64 << (k - 1);
        let pref_b66 = td66.prefix(b66, FlatLen::from_u64(half));
        let pref66 = td66.concat(a66, pref_b66);
        let z66 = td66.mk_run_u64(0, 1);
        let o66 = td66.mk_run_u64(1, 1);
        let r1_66_a = td66.concat(pref66, z66);
        let r1_66 = td66.concat(r1_66_a, a66);
        let r2_66_a = td66.concat(pref66, o66);
        let r2_66 = td66.concat(r2_66_a, b66);

        let pref_b65 = td65.prefix(b65, FlatLen::from_u64(half));
        let pref65 = td65.concat(a65, pref_b65);
        let z65 = td65.mk_run_u64(0, 1);
        let o65 = td65.mk_run_u64(1, 1);
        let r1_65_a = td65.concat(pref65, z65);
        let r1_65 = td65.concat(r1_65_a, a65);
        let r2_65_a = td65.concat(pref65, o65);
        let r2_65 = td65.concat(r2_65_a, b65);

        let nodes_before_66 = td66.node_count();
        let (lcp66_fl, work66) = td66.det_lc_lcp_top_down(r1_66, r2_66);
        let (lcp66_lean_fl, work66_lean) = td66.det_lc_lcp_top_down_lean(r1_66, r2_66);
        let allocs66 = td66.node_count() - nodes_before_66;

        let (lcp65_fl, work65, allocs65) = td65.lcp_binsearch_with_work(r1_65, r2_65);

        let expected_lcp = (1u64 << k) + half;
        let rope_len = td66.length(r1_66).as_u64();
        let got66 = lcp66_fl.as_u64();
        let got65 = lcp65_fl.as_u64();

        // Verify `rope_char_at` boundary: equal at `lcp - 1`, distinct at `lcp` (`0` and `1`)!
        let (c1_prev, _) = td66.rope_char_at(r1_66, FlatLen::from_u64(expected_lcp - 1));
        let (c2_prev, _) = td66.rope_char_at(r2_66, FlatLen::from_u64(expected_lcp - 1));
        let (c1_diff, _) = td66.rope_char_at(r1_66, FlatLen::from_u64(expected_lcp));
        let (c2_diff, _) = td66.rope_char_at(r2_66, FlatLen::from_u64(expected_lcp));
        let boundary_ok = c1_prev.is_some()
            && c1_prev == c2_prev
            && c1_diff == Some(0)
            && c2_diff == Some(1)
            && td66.node_count() == nodes_before_66;

        let speedup_x = work65 as f64 / work66.max(1) as f64;
        let ok = got66 == expected_lcp
            && lcp66_lean_fl.as_u64() == expected_lcp
            && got65 == expected_lcp
            && allocs66 == 0
            && boundary_ok;

        rows.push(LcpScalingRow {
            k,
            rope_len,
            expected_lcp,
            got_lcp_66c: got66,
            got_lcp_65c: got65,
            h_tree: td66.max_level(),
            h_loglen: td66.max_store_loglen(),
            work_65c_binsearch: work65,
            work_66c_topdown: work66,
            work_66c_lean: work66_lean,
            allocs_65c: allocs65,
            allocs_66c: allocs66,
            speedup_x,
            char_at_boundary_ok: boundary_ok,
            ok,
        });
    }
    rows
}

#[derive(Clone, Debug)]
pub struct LcpSepCompareRow {
    pub separator: String,
    pub k: u32,
    pub nodes_65c: usize,
    pub nodes_66c: usize,
    pub lcp_calls: u64,
    pub lcp_work_65c: u64,
    pub lcp_work_66c: u64,
    pub lcp_allocs_65c: u64,
    pub lcp_allocs_66c: u64,
    pub lcp_speedup_x: f64,
    pub total_ram_65c: u64,
    pub total_ram_66c: u64,
    pub ram_speedup_x: f64,
    pub ok: bool,
}

/// Direct `65C lcp_binsearch` vs `66C det_lc_lcp_top_down` comparison across ALL 5 `DetLC`-backed
/// abstract exponential separators (`sep4_alt_trace`, `sep5_thue_morse`, `sep6_fibonacci`, `sep7_exp_dfwd`, `sep8_fixed_germ`)!
pub fn run_abstract_separators_lcp_compare() -> Vec<LcpSepCompareRow> {
    let mut rows = Vec::new();
    let specs: Vec<(&str, u32, Vec<WireOp>, i32)> = vec![
        {
            let (w, _, g) = build_alt_trace_fslp(30);
            ("sep4_alt_trace(k=30)", 30, w, g)
        },
        {
            let (w, g) = build_thue_morse_fslp(30);
            ("sep5_thue_morse(k=30)", 30, w, g)
        },
        {
            let (w, g) = build_fibonacci_fslp(40);
            ("sep6_fibonacci(k=40)", 40, w, g)
        },
        {
            let (w, g) = build_exp_dfwd_fslp(30);
            ("sep7_exp_dfwd(k=30)", 30, w, g)
        },
        {
            let (w, g) = build_fixed_germ_fslp(30);
            ("sep8_fixed_germ(k=30)", 30, w, g)
        },
    ];
    for (name, k, words, gid) in specs {
        let mut td65 = TurboDetLC::new_with_lcp_mode(true);
        let mut ft65 = FusedDetLCRangeTable::new();
        let (pt65, ops65, _) = ft65.eval_exact_point_online(&mut td65, &words, gid);

        let mut td66 = TurboDetLC::new_with_lcp_mode(false);
        let mut ft66 = FusedDetLCRangeTable::new();
        let (pt66, ops66, _) = ft66.eval_exact_point_online(&mut td66, &words, gid);

        let ram65 = td65.total_ops() + td65.rb_ram_ops_bit() + td65.rb_ram_ops_f2() + ops65;
        let ram66 = td66.total_ops() + td66.rb_ram_ops_bit() + td66.rb_ram_ops_f2() + ops66;
        let ok = pt65.slot == pt66.slot
            && td65.length(pt65.frac) == td66.length(pt66.frac)
            && td66.lcp_alloc_nodes_total() == 0
            && ft66.conservation_ok();
        rows.push(LcpSepCompareRow {
            separator: name.to_string(),
            k,
            nodes_65c: td65.non_empty_nodes(),
            nodes_66c: td66.non_empty_nodes(),
            lcp_calls: td66.lcp_calls(),
            lcp_work_65c: td65.lcp_work_total(),
            lcp_work_66c: td66.lcp_work_total(),
            lcp_allocs_65c: td65.lcp_alloc_nodes_total(),
            lcp_allocs_66c: td66.lcp_alloc_nodes_total(),
            lcp_speedup_x: td65.lcp_work_total() as f64 / td66.lcp_work_total().max(1) as f64,
            total_ram_65c: ram65,
            total_ram_66c: ram66,
            ram_speedup_x: ram65 as f64 / ram66.max(1) as f64,
            ok,
        });
    }
    rows
}

#[derive(Clone, Debug)]
pub struct SharedArenaLcpH2HRow {
    pub name: String,
    pub family: String,
    pub u: u64,
    pub w_fused_bf: usize,
    pub h_tree: i32,
    pub h_loglen: u32,
    pub lcp_calls: u64,
    pub lcp_work_65c: u64,
    pub lcp_work_66c: u64,
    pub lcp_allocs_65c: u64,
    pub lcp_allocs_66c: u64,
    pub lcp_speedup_x: f64,
    pub t_ram_65c: u64,
    pub t_ram_66c: u64,
    pub t_ram_speedup_x: f64,
    pub wall_65c_ms: f64,
    pub wall_66c_ms: f64,
    pub wall_speedup_x: f64,
    pub ok: bool,
}

/// Direct `65C lcp_binsearch` vs `66C det_lc_lcp_top_down` head-to-head on a closed-UTLC titan!
pub fn run_shared_arena_lcp_h2h_case(
    name: &str,
    family: &str,
    arena: &TermArena,
    root: TermId,
    max_steps: u64,
) -> SharedArenaLcpH2HRow {
    let r65 = run_shared_arena_opnet_case_with_opts(name, family, arena, root, max_steps, true, false);
    let r66 = run_shared_arena_opnet_case_with_opts(name, family, arena, root, max_steps, false, false);
    let ok = r65.mismatches == 0
        && r66.mismatches == 0
        && r65.leaks == 0
        && r66.leaks == 0
        && r65.comm == r66.comm
        && r65.ann == r66.ann
        && r66.lcp_allocs_bf == 0
        && r66.lcp_allocs_nb == 0;
    SharedArenaLcpH2HRow {
        name: name.to_string(),
        family: family.to_string(),
        u: r66.u,
        w_fused_bf: r66.w_fused_bf,
        h_tree: r66.h_tree_bf,
        h_loglen: r66.h_loglen_bf,
        lcp_calls: r66.lcp_calls_bf,
        lcp_work_65c: r65.lcp_work_bf,
        lcp_work_66c: r66.lcp_work_bf,
        lcp_allocs_65c: r65.lcp_allocs_bf,
        lcp_allocs_66c: r66.lcp_allocs_bf,
        lcp_speedup_x: r65.lcp_work_bf as f64 / r66.lcp_work_bf.max(1) as f64,
        t_ram_65c: r65.t_ram_bf,
        t_ram_66c: r66.t_ram_bf,
        t_ram_speedup_x: r65.t_ram_bf as f64 / r66.t_ram_bf.max(1) as f64,
        wall_65c_ms: r65.wall_ms,
        wall_66c_ms: r66.wall_ms,
        wall_speedup_x: r65.wall_ms / r66.wall_ms.max(0.001),
        ok,
    }
}
