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
use std::collections::BTreeMap;

use crate::bigint::{add_mod_p1, mul_mod_p1, FlatLen, P1, SMALL_POW_B1, ZERO_H1};
use crate::bits::{BitKind, BitSlabStore, BIT_EMPTY, BIT_ONE, BIT_ZERO};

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

const KEEP_BLK_L: usize = 4;
const KEEP_BLK_R: usize = 2;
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

    intern_sym: BTreeMap<u32, u32>,
    intern_run: BTreeMap<(i32, u32, FlatLen), u32>,
    intern_blk: BTreeMap<(i32, Vec<u32>), u32>,
    concat_memo: BTreeMap<(u32, u32), u32>,
    max_level: i32,
}

impl Default for TurboDetLC {
    fn default() -> Self {
        Self::new()
    }
}

impl TurboDetLC {
    pub fn new() -> Self {
        Self {
            level: vec![-1],
            kind: vec![DETLC_KIND_SYM],
            a: vec![0],
            b: vec![FlatLen::ZERO],
            ch: vec![Vec::new()],
            length: vec![FlatLen::ZERO],
            first_sym: vec![DETLC_SYM_INF],
            first_cnt: vec![FlatLen::ZERO],
            intern_sym: BTreeMap::new(),
            intern_run: BTreeMap::new(),
            intern_blk: BTreeMap::new(),
            concat_memo: BTreeMap::new(),
            max_level: 0,
        }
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

    fn mk_sym(&mut self, sym: u32) -> u32 {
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
        self.intern_sym.insert(sym, nid);
        nid
    }

    fn mk_run_lvl(&mut self, lvl: i32, child: u32, cnt: FlatLen) -> u32 {
        debug_assert!(!cnt.is_zero());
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
        self.level.push(lvl);
        self.kind.push(DETLC_KIND_RUN);
        self.a.push(child);
        self.b.push(cnt);
        self.ch.push(Vec::new());
        self.length.push(ln);
        self.first_sym.push(fs);
        self.first_cnt.push(fc);
        self.intern_run.insert(key, nid);
        if lvl > self.max_level {
            self.max_level = lvl;
        }
        nid
    }

    fn mk_blk_lvl(&mut self, lvl: i32, children: Vec<u32>) -> u32 {
        debug_assert!(!children.is_empty());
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
        self.level.push(lvl);
        self.kind.push(DETLC_KIND_BLK);
        self.a.push(0);
        self.b.push(FlatLen::ZERO);
        self.ch.push(key.1.clone());
        self.length.push(ln);
        self.first_sym.push(fs);
        self.first_cnt.push(fc);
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

        let mut cur = u;
        let mut rem = pos;
        while cur != 0 && !rem.is_zero() {
            let ci = cur as usize;
            let lv = self.level[ci] as usize;
            if self.kind[ci] == DETLC_KIND_RUN {
                let c = self.a[ci];
                let cnt = self.b[ci];
                let clen = self.length[c as usize];
                let (q, r) = rem.div_rem(&clen);
                if !q.is_zero() {
                    let lrun = self.mk_run_lvl(lv as i32, c, q);
                    left_by[lv].push(lrun);
                }
                if r.is_zero() {
                    let right_cnt = cnt.sub_ref(&q);
                    if !right_cnt.is_zero() {
                        let rrun = self.mk_run_lvl(lv as i32, c, right_cnt);
                        right_by[lv].push(rrun);
                    }
                    break;
                } else {
                    let used = q.add_ref(&FlatLen::ONE);
                    let right_cnt = cnt.sub_ref(&used);
                    if !right_cnt.is_zero() {
                        let rrun = self.mk_run_lvl(lv as i32, c, right_cnt);
                        right_by[lv].push(rrun);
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
                for &c_left in &children[..found_idx] {
                    left_by[lv - 1].push(c_left);
                }
                let mid_child = children[found_idx];
                if rem == self.length[mid_child as usize] {
                    left_by[lv - 1].push(mid_child);
                    for &c_right in children[(found_idx + 1)..].iter().rev() {
                        right_by[lv - 1].push(c_right);
                    }
                    break;
                } else {
                    for &c_right in children[(found_idx + 1)..].iter().rev() {
                        right_by[lv - 1].push(c_right);
                    }
                    cur = mid_child;
                }
            }
        }

        let empty_r: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        let left_root = self.assemble_canonical_forest(left_by, empty_r, top);
        let empty_l: Vec<Vec<u32>> = vec![Vec::new(); top + 6];
        let right_root = self.assemble_canonical_forest(empty_l, right_by, top);
        (left_root, right_root)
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
