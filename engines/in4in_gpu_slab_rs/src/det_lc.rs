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

const DETLC_KIND_SYM: u8 = 0;
const DETLC_KIND_RUN: u8 = 1;
const DETLC_KIND_BLK: u8 = 2;

const KEEP_BLK_L: usize = 6;
const KEEP_BLK_R: usize = 3;
const CTX_L: usize = 2;
const CTX_R: usize = 6;

/// 100%-Deterministic Locally-Consistent Canonical Signature Tree (`L = 1, R = 5`).
///
/// - ZERO randomness, ZERO modular hashing (`BTreeMap` exact collision-free interning).
/// - Exact Canonicality: `flatten(u) == flatten(v) <==> u == v` (`O(1)` integer equality!).
/// - Exact `lcp_with_hops(u, v)` in `O(H)` hops (`H <= 2 * floor(log2(R)) + 1`).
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

    intern_sym: BTreeMap<u32, u32>,
    intern_run: BTreeMap<(i32, u32, FlatLen), u32>,
    intern_blk: BTreeMap<(i32, Vec<u32>), u32>,
    concat_memo: BTreeMap<(u32, u32), u32>,
    dag_size_memo: BTreeMap<u32, usize>,
    max_level: i32,
    ops: u64,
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
            intern_sym: BTreeMap::new(),
            intern_run: BTreeMap::new(),
            intern_blk: BTreeMap::new(),
            concat_memo: BTreeMap::new(),
            dag_size_memo,
            max_level: 0,
            ops: 0,
        }
    }

    #[inline(always)]
    pub fn total_ops(&self) -> u64 {
        self.ops
    }

    #[inline(always)]
    pub fn reset_ops(&mut self) {
        self.ops = 0;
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
        self.ops += 1;
        if let Some(&nid) = self.intern_sym.get(&sym) {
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
        self.intern_sym.insert(sym, nid);
        nid
    }

    fn mk_run_lvl(&mut self, lvl: i32, child: u32, cnt: FlatLen) -> u32 {
        debug_assert!(!cnt.is_zero());
        self.ops += 1;
        let key = (lvl, child, cnt);
        if let Some(&nid) = self.intern_run.get(&key) {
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
        self.intern_run.insert(key, nid);
        if lvl > self.max_level {
            self.max_level = lvl;
        }
        nid
    }

    fn mk_blk_lvl(&mut self, lvl: i32, children: Vec<u32>) -> u32 {
        debug_assert!(!children.is_empty());
        self.ops += 1;
        let key = (lvl, children);
        if let Some(&nid) = self.intern_blk.get(&key) {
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
        self.intern_blk.insert(key, nid);
        if lvl > self.max_level {
            self.max_level = lvl;
        }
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
                self.ops += full_seq.len() as u64;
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
            self.ops += 1;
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

    /// Sprint 57C Lean-mirrored exact binary-search LCP via `prefix(u, mid) == prefix(v, mid)`!
    /// Cross-checks `lcp_with_hops` with 100% deterministic zero-randomness canonical prefix equality.
    pub fn lcp_binsearch(&mut self, u: u32, v: u32) -> FlatLen {
        if u == v {
            return self.length[u as usize];
        }
        if u == 0 || v == 0 || self.first_sym[u as usize] != self.first_sym[v as usize] {
            return FlatLen::ZERO;
        }
        let mut lo = FlatLen::ZERO;
        let lu = self.length[u as usize];
        let lv = self.length[v as usize];
        let mut hi = if lu < lv { lu } else { lv };
        while lo < hi {
            let sum = lo.add_ref(&hi).add_ref(&FlatLen::ONE);
            let mid = sum.shr_u32(1);
            let pu = self.prefix(u, mid);
            let pv = self.prefix(v, mid);
            if pu == pv {
                lo = mid;
            } else {
                hi = mid.sub_ref(&FlatLen::ONE);
            }
        }
        lo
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

    /// Sprint 56C Multi-Level `DetLC` API: exact deterministic `O(H)` compressed `LCP`.
    #[inline]
    pub fn multi_det_lc_lcp(&mut self, u: u32, v: u32) -> (FlatLen, u64) {
        self.lcp_with_hops(u, v)
    }

    /// Deterministic `O(H)` exponentiation `u^k` via repeated squaring on `concat`.
    pub fn repeat_pow(&mut self, u: u32, mut k: FlatLen) -> u32 {
        if u == 0 || k.is_zero() {
            return 0;
        }
        if k.is_one() {
            return u;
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

    /// Exact deterministic `O(H)` compressed `LCP` via top-down canonical-ID skip.
    ///
    /// 100%-honest hop counter: increments `+1` for every single node pop/skip/unpack!
    pub fn lcp_with_hops(&mut self, u: u32, v: u32) -> (FlatLen, u64) {
        if u == v {
            return (self.length[u as usize], 0);
        }
        if u == 0 || v == 0 || self.first_sym[u as usize] != self.first_sym[v as usize] {
            return (FlatLen::ZERO, 0);
        }
        let c1 = self.first_cnt[u as usize];
        let c2 = self.first_cnt[v as usize];
        if c1 != c2 {
            return (if c1 < c2 { c1 } else { c2 }, 0);
        }
        let mut su: Vec<u32> = vec![u];
        let mut sv: Vec<u32> = vec![v];
        let mut lcp = FlatLen::ZERO;
        let mut hops = 0u64;

        while let (Some(&nu), Some(&nv)) = (su.last(), sv.last()) {
            if nu == nv {
                lcp = lcp.add_ref(&self.length[nu as usize]);
                su.pop();
                sv.pop();
                hops += 1;
                continue;
            }
            let nui = nu as usize;
            let nvi = nv as usize;
            let lu = self.level[nui];
            let lv = self.level[nvi];
            if lu > lv {
                su.pop();
                hops += 1;
                if self.kind[nui] == DETLC_KIND_RUN {
                    let c = self.a[nui];
                    let cnt = self.b[nui];
                    if cnt > FlatLen::ONE {
                        let rem = self.mk_run_lvl(lu, c, cnt.sub_ref(&FlatLen::ONE));
                        su.push(rem);
                    }
                    su.push(c);
                } else {
                    for &c in self.ch[nui].iter().rev() {
                        su.push(c);
                    }
                }
            } else if lv > lu {
                sv.pop();
                hops += 1;
                if self.kind[nvi] == DETLC_KIND_RUN {
                    let c = self.a[nvi];
                    let cnt = self.b[nvi];
                    if cnt > FlatLen::ONE {
                        let rem = self.mk_run_lvl(lv, c, cnt.sub_ref(&FlatLen::ONE));
                        sv.push(rem);
                    }
                    sv.push(c);
                } else {
                    for &c in self.ch[nvi].iter().rev() {
                        sv.push(c);
                    }
                }
            } else {
                if lu == 0 {
                    break;
                }
                if self.kind[nui] == DETLC_KIND_RUN {
                    let cu = self.a[nui];
                    let cntu = self.b[nui];
                    let cv = self.a[nvi];
                    let cntv = self.b[nvi];
                    if cu == cv {
                        let mn = if cntu < cntv { cntu } else { cntv };
                        lcp = lcp.add_ref(&mn.mul_ref(&self.length[cu as usize]));
                        su.pop();
                        sv.pop();
                        if cntu > mn {
                            let ru = self.mk_run_lvl(lu, cu, cntu.sub_ref(&mn));
                            su.push(ru);
                        }
                        if cntv > mn {
                            let rv = self.mk_run_lvl(lv, cv, cntv.sub_ref(&mn));
                            sv.push(rv);
                        }
                        hops += 1;
                    } else {
                        su.pop();
                        sv.pop();
                        if cntu > FlatLen::ONE {
                            let ru = self.mk_run_lvl(lu, cu, cntu.sub_ref(&FlatLen::ONE));
                            su.push(ru);
                        }
                        su.push(cu);
                        if cntv > FlatLen::ONE {
                            let rv = self.mk_run_lvl(lv, cv, cntv.sub_ref(&FlatLen::ONE));
                            sv.push(rv);
                        }
                        sv.push(cv);
                        hops += 1;
                    }
                } else {
                    su.pop();
                    sv.pop();
                    for &c in self.ch[nui].iter().rev() {
                        su.push(c);
                    }
                    for &c in self.ch[nvi].iter().rev() {
                        sv.push(c);
                    }
                    hops += 1;
                }
            }
        }
        self.ops += hops;
        (lcp, hops)
    }

    /// Exact deterministic lexicographic comparison `(ord, lcp, hops)` using top-down canonical skip.
    pub fn cmp_lex_with_hops(&mut self, u: u32, v: u32) -> (Ordering, FlatLen, u64) {
        if u == v {
            return (Ordering::Equal, self.length[u as usize], 0);
        }
        let mut su: Vec<u32> = if u == 0 { Vec::new() } else { vec![u] };
        let mut sv: Vec<u32> = if v == 0 { Vec::new() } else { vec![v] };
        let mut lcp = FlatLen::ZERO;
        let mut hops = 0u64;

        while let (Some(&nu), Some(&nv)) = (su.last(), sv.last()) {
            if nu == nv {
                lcp = lcp.add_ref(&self.length[nu as usize]);
                su.pop();
                sv.pop();
                hops += 1;
                continue;
            }
            let nui = nu as usize;
            let nvi = nv as usize;
            let lu = self.level[nui];
            let lv = self.level[nvi];
            if lu > lv {
                su.pop();
                hops += 1;
                if self.kind[nui] == DETLC_KIND_RUN {
                    let c = self.a[nui];
                    let cnt = self.b[nui];
                    if cnt > FlatLen::ONE {
                        let rem = self.mk_run_lvl(lu, c, cnt.sub_ref(&FlatLen::ONE));
                        su.push(rem);
                    }
                    su.push(c);
                } else {
                    for &c in self.ch[nui].iter().rev() {
                        su.push(c);
                    }
                }
            } else if lv > lu {
                sv.pop();
                hops += 1;
                if self.kind[nvi] == DETLC_KIND_RUN {
                    let c = self.a[nvi];
                    let cnt = self.b[nvi];
                    if cnt > FlatLen::ONE {
                        let rem = self.mk_run_lvl(lv, c, cnt.sub_ref(&FlatLen::ONE));
                        sv.push(rem);
                    }
                    sv.push(c);
                } else {
                    for &c in self.ch[nvi].iter().rev() {
                        sv.push(c);
                    }
                }
            } else if lu == 0 {
                return (self.a[nui].cmp(&self.a[nvi]), lcp, hops);
            } else if self.kind[nui] == DETLC_KIND_RUN {
                let cu = self.a[nui];
                let cntu = self.b[nui];
                let cv = self.a[nvi];
                let cntv = self.b[nvi];
                if cu == cv {
                    let mn = if cntu < cntv { cntu } else { cntv };
                    lcp = lcp.add_ref(&mn.mul_ref(&self.length[cu as usize]));
                    su.pop();
                    sv.pop();
                    if cntu > mn {
                        let ru = self.mk_run_lvl(lu, cu, cntu.sub_ref(&mn));
                        su.push(ru);
                    }
                    if cntv > mn {
                        let rv = self.mk_run_lvl(lv, cv, cntv.sub_ref(&mn));
                        sv.push(rv);
                    }
                    hops += 1;
                } else {
                    su.pop();
                    sv.pop();
                    if cntu > FlatLen::ONE {
                        let ru = self.mk_run_lvl(lu, cu, cntu.sub_ref(&FlatLen::ONE));
                        su.push(ru);
                    }
                    su.push(cu);
                    if cntv > FlatLen::ONE {
                        let rv = self.mk_run_lvl(lv, cv, cntv.sub_ref(&FlatLen::ONE));
                        sv.push(rv);
                    }
                    sv.push(cv);
                    hops += 1;
                }
            } else {
                su.pop();
                sv.pop();
                for &c in self.ch[nui].iter().rev() {
                    su.push(c);
                }
                for &c in self.ch[nvi].iter().rev() {
                    sv.push(c);
                }
                hops += 1;
            }
        }
        let ord = match (su.is_empty(), sv.is_empty()) {
            (true, true) => Ordering::Equal,
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => unreachable!(),
        };
        (ord, lcp, hops)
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

#[derive(Clone, Debug)]
pub struct S8SingleLSnapshot {
    pub halted: bool,
    pub comm_count: u64,
    pub root_vals: [(u64, u32); 4],
    pub loop_vals: [(u64, u32); 4],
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
}
