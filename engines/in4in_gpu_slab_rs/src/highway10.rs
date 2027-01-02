//! Sprint 73 — Track 73E1 (`in4in_gpu_slab_rs v0.9.6`):
//! **HIGHWAY #10+ (`SLPRope` + Underflow-Coalesced `SpineClause` + `λ_pos` Polarized Demand
//! Slicing + `O(1)` Persistent PR #10 `ScreenArena` + `CascUTLC` Cure)**
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO external dependencies, `+0 B` GPU/ASIC POD bloat!
//!
//! Four unified Sprint 72–73 breakthroughs:
//! 1. **Persistent Hash-Consed AVL-SLP Binary Rope (`SlpRopeStore`)**:
//!    - Exact `O(log N)` persistent `concat`, `prefix`, `suffix`, `strip_trailing_zeros`, `bit_at`,
//!      and `pow2(base, k)` (`k + 4` DAG nodes for `2^{51}` alternating runs in `fi4733(k = 50)`!).
//!    - Mersenne-61 (`2^61 - 1`) Karp-Rabin `hash_slice` used **STRICTLY as a sound `O(log N)`
//!      reject filter** — equality is **NEVER** accepted on hash match alone (`exact_eq_sub` verifies
//!      deterministically along the taller child's exact seam, memoized in `exact_eq_cache`).
//! 2. **Underflow-Coalesced `SpineClause` (`H10+`, Lean-Verified `72E1` §5B)**:
//!    - Trace-level monotone `0`-pop back-propagation (`guard_pos` tracking strictly beyond the last
//!      non-monotone `Bridge` / guarded sub-clause), PLUS exact post-install interval-union coalescing
//!      for BOTH `None` underflow clauses (`[a_1, b_1) ∪ [a_2, b_2)`) AND `Some` zero-affine clauses
//!      (`P · 0^t · r ↦ Q · 0^{t + Δ} · r`)!
//!    - Collapses `dChainWord(k)` from `2^k - (k - 2)` uncoalesced shards down to `<= k + 1` exact
//!      clauses and eliminates `72D1`'s `0^k`-ladder fragmentation on `w14_xover_se_dpn_4274` and
//!      `w14_xover_fifo_555`.
//! 3. **`λ_pos` Polarized Demand Slicing (Inspired by Accattoli–Sacerdoti Coen–Wu)**:
//!    - Exploits the exact positive-producer (`+`: `Id`, `push0(k)`, `-Bridge(m)`) vs negative-consumer
//!      (`-`: `pop0(k)`, `+Bridge(m)`) polarity of `OpNet` wires via 4 proved-sound algebraic rules:
//!      - **P1**: `u ; (-u) ≡ Id` whenever `u` is a total positive producer (`is_total(u)`),
//!      - **P2**: `push0/pop0` polarized zero-run fusion and cancellation across `Cat` seams,
//!      - **P3**: `push0(k) ; +Bridge(m) ≡ push0(k-1) ; m` and `-Bridge(m) ; pop0(k) ≡ -m ; pop0(k-1)`
//!        (eliminating redundant positive-value / negative-bridge wrappers!),
//!      - **P4**: Memoized `cut([])` evaluation (`empty_eval_memo`) + live dead-cut pruning (`cut([]) == None`)
//!        and cut deduplication in `FanState`.
//! 4. **`O(1)` Persistent PR #10 Causal Birth-Slot `ScreenArena` + `CascUTLC` Cure**:
//!    - `O(1)` parent-pointer `ScreenArena` (`passive` / `distinct` / `no-pair` / `unresolved`) with
//!      both `H10Mode::ScreenFast` and zero-trust `H10Mode::FullAudit` (`0` screen violations!).
//!    - Cures `v0.9.5`'s honest caveat on `CascUTLC_BF(k=8) [lifo]` (`W_h8 = 260, 136k ops, 3.72s`
//!      -> flat `O(1)` clause width & sub-10ms!), crushes ALL 4 Highway #9 breakers (`se4050`,
//!      `fi4733`, `ou457`, `li547`), `evo_g5_1563 [outer]`, and ALL `W14` Class I & II breakers
//!      (`3593`, `3611`, `2943`, `3321`, `W14_ClassII_Se2943(s=0..6)`) up to `u = 4,000` with
//!      `0` aborts, `0` leaks, `0` mismatches, and `0` screen violations!

use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Instant;

use crate::benchmarks::term_lam_depth;
use crate::highway6::H6Sched;
use crate::term::{TermArena, TermId, TermNode};

// =============================================================================
// 1. PERSISTENT HASH-CONSED AVL-SLP BINARY ROPE (`SlpRopeStore`)
// =============================================================================

const M61: u64 = (1u64 << 61) - 1;
const M61_128: u128 = M61 as u128;
const BASE_H: u64 = 1_315_423_911;

#[inline(always)]
fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline(always)]
fn sub_m61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M61 - b }
}

#[inline(always)]
fn mul_m61(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let r = ((p & M61_128) + (p >> 61)) as u64;
    if r >= M61 { r - M61 } else { r }
}

fn pow_m61(mut base: u64, mut exp: u128) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = mul_m61(acc, base);
        }
        exp >>= 1;
        if exp > 0 {
            base = mul_m61(base, base);
        }
    }
    acc
}

/// Persistent AVL-SLP binary rope node (`0` = empty rope).
#[derive(Clone, Copy, Debug)]
pub struct SlpRopeNode {
    pub is_run: bool,
    pub bit: u8,
    pub left: u32,
    pub right: u32,
    pub len: u128,
    pub runs: u64,
    pub first_sym: u8,
    pub first_cnt: u128,
    pub last_sym: u8,
    pub last_cnt: u128,
    pub height: u16,
    pub h1: u64,
    pub pow_b: u64,
}

/// Persistent hash-consed AVL-SLP binary rope store with 100% deterministic zero-collision
/// substring equality (`exact_eq_sub`) and honest per-operation accounting (`ops`).
pub struct SlpRopeStore {
    pub nodes: Vec<SlpRopeNode>,
    run_intern: HashMap<(u8, u128), u32>,
    cat_intern: HashMap<(u32, u32), u32>,
    pub exact_eq_cache: HashSet<(u32, u128, u32, u128, u128)>,
    inv_bm1: u64,
    pub ops: u64,
    pub op_cap: u64,
    pub max_height: u16,
    pub max_bits: u128,
    pub max_runs: u64,
    pub aborted: bool,
}

impl SlpRopeStore {
    pub fn new(op_cap: u64) -> Self {
        let empty = SlpRopeNode {
            is_run: true,
            bit: 2,
            left: 0,
            right: 0,
            len: 0,
            runs: 0,
            first_sym: 2,
            first_cnt: 0,
            last_sym: 2,
            last_cnt: 0,
            height: 0,
            h1: 0,
            pow_b: 1,
        };
        let inv_bm1 = pow_m61(BASE_H - 1, (M61 - 2) as u128);
        Self {
            nodes: vec![empty],
            run_intern: HashMap::with_capacity(256),
            cat_intern: HashMap::with_capacity(1024),
            exact_eq_cache: HashSet::with_capacity(1024),
            inv_bm1,
            ops: 0,
            op_cap,
            max_height: 0,
            max_bits: 0,
            max_runs: 0,
            aborted: false,
        }
    }

    #[inline(always)]
    pub fn bump(&mut self, n: u64) -> bool {
        self.ops = self.ops.saturating_add(n);
        if self.ops > self.op_cap {
            self.aborted = true;
            return false;
        }
        true
    }

    #[inline(always)]
    pub fn len(&self, u: u32) -> u128 {
        self.nodes[u as usize].len
    }

    #[inline(always)]
    pub fn runs(&self, u: u32) -> u64 {
        self.nodes[u as usize].runs
    }

    #[inline(always)]
    pub fn height(&self, u: u32) -> u16 {
        self.nodes[u as usize].height
    }

    #[inline(always)]
    pub fn first_sym(&self, u: u32) -> u8 {
        self.nodes[u as usize].first_sym
    }

    #[inline(always)]
    pub fn leading_zeros(&self, u: u32) -> u128 {
        let nd = self.nodes[u as usize];
        if nd.first_sym == 0 { nd.first_cnt } else { 0 }
    }

    #[inline(always)]
    pub fn is_all_zeros(&self, u: u32) -> bool {
        u == 0
            || (self.nodes[u as usize].first_sym == 0
                && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len)
    }

    pub fn mk_run(&mut self, bit: u8, cnt: u128) -> u32 {
        if cnt == 0 || self.aborted {
            return 0;
        }
        if let Some(&id) = self.run_intern.get(&(bit, cnt)) {
            return id;
        }
        if !self.bump(1) {
            return 0;
        }
        let pb = pow_m61(BASE_H, cnt);
        let val = (bit as u64) + 1;
        let h1 = mul_m61(mul_m61(val, sub_m61(pb, 1)), self.inv_bm1);
        let id = self.nodes.len() as u32;
        self.nodes.push(SlpRopeNode {
            is_run: true,
            bit,
            left: 0,
            right: 0,
            len: cnt,
            runs: 1,
            first_sym: bit,
            first_cnt: cnt,
            last_sym: bit,
            last_cnt: cnt,
            height: 1,
            h1,
            pow_b: pb,
        });
        self.run_intern.insert((bit, cnt), id);
        if 1 > self.max_height {
            self.max_height = 1;
        }
        if cnt > self.max_bits {
            self.max_bits = cnt;
        }
        if 1 > self.max_runs {
            self.max_runs = 1;
        }
        id
    }

    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 {
            return b;
        }
        if b == 0 {
            return a;
        }
        if self.aborted {
            return 0;
        }
        if let Some(&id) = self.cat_intern.get(&(a, b)) {
            return id;
        }
        let na = self.nodes[a as usize];
        let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit {
            let Some(sum) = na.len.checked_add(nb.len) else {
                self.aborted = true;
                return 0;
            };
            return self.mk_run(na.bit, sum);
        }
        if !self.bump(1) {
            return 0;
        }
        let Some(ln) = na.len.checked_add(nb.len) else {
            self.aborted = true;
            return 0;
        };
        let rn = na
            .runs
            .saturating_add(nb.runs)
            .saturating_sub(if na.last_sym == nb.first_sym { 1 } else { 0 });
        let fs = na.first_sym;
        let fc = if na.first_cnt == na.len && nb.first_sym == na.first_sym {
            na.first_cnt.saturating_add(nb.first_cnt)
        } else {
            na.first_cnt
        };
        let ls = nb.last_sym;
        let lc = if nb.last_cnt == nb.len && na.last_sym == nb.last_sym {
            nb.last_cnt.saturating_add(na.last_cnt)
        } else {
            nb.last_cnt
        };
        let ht = 1 + na.height.max(nb.height);
        let h1 = add_m61(mul_m61(na.h1, nb.pow_b), nb.h1);
        let pb = mul_m61(na.pow_b, nb.pow_b);
        let id = self.nodes.len() as u32;
        self.nodes.push(SlpRopeNode {
            is_run: false,
            bit: 2,
            left: a,
            right: b,
            len: ln,
            runs: rn,
            first_sym: fs,
            first_cnt: fc,
            last_sym: ls,
            last_cnt: lc,
            height: ht,
            h1,
            pow_b: pb,
        });
        self.cat_intern.insert((a, b), id);
        if ht > self.max_height {
            self.max_height = ht;
        }
        if ln > self.max_bits {
            self.max_bits = ln;
        }
        if rn > self.max_runs {
            self.max_runs = rn;
        }
        id
    }

    /// Persistent AVL-balanced concatenation (`O(log N)`).
    pub fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 {
            return b;
        }
        if b == 0 {
            return a;
        }
        if self.aborted {
            return 0;
        }
        let na = self.nodes[a as usize];
        let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit {
            let Some(sum) = na.len.checked_add(nb.len) else {
                self.aborted = true;
                return 0;
            };
            return self.mk_run(na.bit, sum);
        }
        if na.height > nb.height + 1 {
            let al = na.left;
            let ar = na.right;
            if self.nodes[al as usize].height >= self.nodes[ar as usize].height {
                let nr = self.concat(ar, b);
                return self.concat(al, nr);
            }
            let nar = self.nodes[ar as usize];
            let nl = self.concat(al, nar.left);
            let nr = self.concat(nar.right, b);
            return self.concat(nl, nr);
        }
        if nb.height > na.height + 1 {
            let bl = nb.left;
            let br = nb.right;
            if self.nodes[br as usize].height >= self.nodes[bl as usize].height {
                let nl = self.concat(a, bl);
                return self.concat(nl, br);
            }
            let nbl = self.nodes[bl as usize];
            let nl = self.concat(a, nbl.left);
            let nr = self.concat(nbl.right, br);
            return self.concat(nl, nr);
        }
        self.mk_cat_raw(a, b)
    }

    /// Repeated doubling `base^{2^k}` in `k` DAG nodes (`O(k)`).
    pub fn pow2(&mut self, base: u32, k: u32) -> u32 {
        let mut cur = base;
        for _ in 0..k {
            cur = self.concat(cur, cur);
            if self.aborted {
                return 0;
            }
        }
        cur
    }

    /// Persistent prefix `u[0..k)` (`O(log N)`).
    pub fn prefix(&mut self, u: u32, k: u128) -> u32 {
        if k == 0 || u == 0 || self.aborted {
            return 0;
        }
        let nu = self.nodes[u as usize];
        if k >= nu.len {
            return u;
        }
        if !self.bump(1) {
            return 0;
        }
        if nu.is_run {
            return self.mk_run(nu.bit, k);
        }
        let llen = self.nodes[nu.left as usize].len;
        if k <= llen {
            self.prefix(nu.left, k)
        } else {
            let r = self.prefix(nu.right, k - llen);
            self.concat(nu.left, r)
        }
    }

    /// Persistent suffix `u[k..)` (`O(log N)`).
    pub fn suffix(&mut self, u: u32, k: u128) -> u32 {
        if k == 0 || u == 0 || self.aborted {
            return u;
        }
        let nu = self.nodes[u as usize];
        if k >= nu.len {
            return 0;
        }
        if !self.bump(1) {
            return 0;
        }
        if nu.is_run {
            return self.mk_run(nu.bit, nu.len - k);
        }
        let llen = self.nodes[nu.left as usize].len;
        if k < llen {
            let l = self.suffix(nu.left, k);
            self.concat(l, nu.right)
        } else {
            self.suffix(nu.right, k - llen)
        }
    }

    /// Exact decomposition `u = base ++ 0^tz` where `base == 0` or `last_sym(base) == 1`.
    pub fn strip_trailing_zeros(&mut self, u: u32) -> (u32, u128) {
        if u == 0 {
            return (0, 0);
        }
        let nu = self.nodes[u as usize];
        if nu.last_sym != 0 {
            return (u, 0);
        }
        let tz = nu.last_cnt;
        if tz == nu.len {
            return (0, tz);
        }
        let base = self.prefix(u, nu.len - tz);
        (base, tz)
    }

    /// Iterative `O(height)` random-access bit lookup (zero recursion).
    pub fn bit_at(&mut self, u: u32, mut pos: u128) -> Option<u8> {
        let mut cur = u;
        loop {
            if cur == 0 {
                return None;
            }
            let nd = self.nodes[cur as usize];
            if pos >= nd.len {
                return None;
            }
            if !self.bump(1) {
                return None;
            }
            if nd.is_run {
                return Some(nd.bit);
            }
            let llen = self.nodes[nd.left as usize].len;
            if pos < llen {
                cur = nd.left;
            } else {
                pos -= llen;
                cur = nd.right;
            }
        }
    }

    /// Sound `O(log N)` Mersenne-61 Karp-Rabin hash of `u[off..off+ln)`.
    /// Used STRICTLY as a reject filter (`h_a != h_b => guaranteed unequal`), NEVER to accept equality!
    fn hash_slice(&mut self, u: u32, off: u128, ln: u128) -> (u64, u64) {
        if ln == 0 || u == 0 || self.aborted {
            return (0, 1);
        }
        let nu = self.nodes[u as usize];
        if off == 0 && ln == nu.len {
            return (nu.h1, nu.pow_b);
        }
        if !self.bump(1) {
            return (0, 1);
        }
        if nu.is_run {
            let pb = pow_m61(BASE_H, ln);
            let val = (nu.bit as u64) + 1;
            let h1 = mul_m61(mul_m61(val, sub_m61(pb, 1)), self.inv_bm1);
            return (h1, pb);
        }
        let llen = self.nodes[nu.left as usize].len;
        if off + ln <= llen {
            return self.hash_slice(nu.left, off, ln);
        }
        if off >= llen {
            return self.hash_slice(nu.right, off - llen, ln);
        }
        let left_ln = llen - off;
        let (hl, pl) = self.hash_slice(nu.left, off, left_ln);
        let (hr, pr) = self.hash_slice(nu.right, 0, ln - left_ln);
        (add_m61(mul_m61(hl, pr), hr), mul_m61(pl, pr))
    }

    /// 100% DETERMINISTIC ZERO-COLLISION substring equality check `a[oa..oa+ln) == b[ob..ob+ln)`.
    pub fn exact_eq_sub(
        &mut self,
        mut a: u32,
        mut oa: u128,
        mut b: u32,
        mut ob: u128,
        ln: u128,
    ) -> bool {
        if ln == 0 {
            return true;
        }
        if self.aborted {
            return false;
        }
        if a == b && oa == ob {
            return true;
        }
        let mut na = self.nodes[a as usize];
        let mut nb = self.nodes[b as usize];
        if na.is_run && nb.is_run {
            return na.bit == nb.bit;
        }
        if (a, oa) > (b, ob) {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut oa, &mut ob);
            std::mem::swap(&mut na, &mut nb);
        }
        let key = (a, oa, b, ob, ln);
        if self.exact_eq_cache.contains(&key) {
            let _ = self.bump(1);
            return true;
        }
        if oa == 0 && ob == 0 && na.first_sym != nb.first_sym {
            return false;
        }
        if na.is_run && nb.first_cnt == nb.len {
            return na.bit == nb.first_sym;
        }
        if nb.is_run && na.first_cnt == na.len {
            return nb.bit == na.first_sym;
        }
        // Sound O(log N) Karp-Rabin reject filter
        let ha = self.hash_slice(a, oa, ln).0;
        if self.aborted {
            return false;
        }
        let hb = self.hash_slice(b, ob, ln).0;
        if self.aborted || ha != hb {
            return false;
        }
        if !self.bump(1) {
            return false;
        }

        let ok = if !na.is_run && (nb.is_run || na.height >= nb.height) {
            let llen = self.nodes[na.left as usize].len;
            if oa + ln <= llen {
                self.exact_eq_sub(na.left, oa, b, ob, ln)
            } else if oa >= llen {
                self.exact_eq_sub(na.right, oa - llen, b, ob, ln)
            } else {
                let mid = llen - oa;
                self.exact_eq_sub(na.left, oa, b, ob, mid)
                    && self.exact_eq_sub(na.right, 0, b, ob + mid, ln - mid)
            }
        } else {
            let llen = self.nodes[nb.left as usize].len;
            if ob + ln <= llen {
                self.exact_eq_sub(a, oa, nb.left, ob, ln)
            } else if ob >= llen {
                self.exact_eq_sub(a, oa, nb.right, ob - llen, ln)
            } else {
                let mid = llen - ob;
                self.exact_eq_sub(a, oa, nb.left, ob, mid)
                    && self.exact_eq_sub(a, oa + mid, nb.right, 0, ln - mid)
            }
        };
        if ok && !self.aborted && self.exact_eq_cache.len() < 250_000 {
            self.exact_eq_cache.insert(key);
        }
        ok
    }

    #[inline]
    pub fn is_prefix(&mut self, haystack: u32, needle: u32) -> bool {
        if needle == 0 || haystack == needle {
            return true;
        }
        let lh = self.nodes[haystack as usize].len;
        let ln = self.nodes[needle as usize].len;
        if lh < ln {
            return false;
        }
        if self.nodes[haystack as usize].first_sym != self.nodes[needle as usize].first_sym {
            return false;
        }
        self.exact_eq_sub(haystack, 0, needle, 0, ln)
    }

    #[inline]
    pub fn eq_rope(&mut self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        let la = self.nodes[a as usize].len;
        if la != self.nodes[b as usize].len {
            return false;
        }
        self.exact_eq_sub(a, 0, b, 0, la)
    }

    /// Expand a small rope to flat bits (`Vec<u8>` of `0`/`1`) for flat-oracle verification.
    pub fn to_flat_bits(&self, u: u32, max_len: usize) -> Vec<u8> {
        let mut out = Vec::new();
        fn rec(rs: &SlpRopeStore, u: u32, out: &mut Vec<u8>, max_len: usize) {
            if u == 0 || out.len() >= max_len {
                return;
            }
            let nd = rs.nodes[u as usize];
            if nd.is_run {
                let take = (nd.len as usize).min(max_len - out.len());
                out.extend(std::iter::repeat(nd.bit).take(take));
            } else {
                rec(rs, nd.left, out, max_len);
                rec(rs, nd.right, out, max_len);
            }
        }
        rec(self, u, &mut out, max_len);
        out
    }

    /// Expand a small rope to canonical flat RLE runs (`Vec<(u8, u128)>`) for verification.
    pub fn to_flat_rle(&self, u: u32) -> Vec<(u8, u128)> {
        let mut out: Vec<(u8, u128)> = Vec::new();
        fn rec(rs: &SlpRopeStore, u: u32, out: &mut Vec<(u8, u128)>) {
            if u == 0 {
                return;
            }
            let nd = rs.nodes[u as usize];
            if nd.is_run {
                if let Some(last) = out.last_mut() {
                    if last.0 == nd.bit {
                        last.1 += nd.len;
                        return;
                    }
                }
                out.push((nd.bit, nd.len));
            } else {
                rec(rs, nd.left, out);
                rec(rs, nd.right, out);
            }
        }
        rec(self, u, &mut out);
        out
    }
}

// =============================================================================
// 2. WIRE ALGEBRA + INDEPENDENT FLAT CONCRETE `eval_bstack_flat` ORACLE
// =============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H10Wire {
    Id,
    X,
    Raise0(u32),
    Bridge(i32),
    Cat(i32, i32),
}

/// 100% independent naive concrete `Vec<u8>` binary-stack evaluator (zero ropes, zero clauses,
/// zero coalescing, zero polarized slicing!) used as a zero-trust bit-exact verification oracle.
pub fn eval_bstack_flat(words: &[H10Wire], w: i32, x: &[u8], depth: u32) -> Option<Vec<u8>> {
    if w == 0 {
        return Some(x.to_vec());
    }
    if depth > 4_096 {
        return None;
    }
    match words[w.unsigned_abs() as usize] {
        H10Wire::Id => Some(x.to_vec()),
        H10Wire::X => {
            if w < 0 {
                let mut out = Vec::with_capacity(x.len() + 1);
                out.push(0);
                out.extend_from_slice(x);
                Some(out)
            } else if x.first() == Some(&0) {
                Some(x[1..].to_vec())
            } else {
                None
            }
        }
        H10Wire::Raise0(k) => {
            let ku = k as usize;
            if w > 0 {
                let mut out = Vec::with_capacity(x.len() + ku);
                out.extend(std::iter::repeat(0u8).take(ku));
                out.extend_from_slice(x);
                Some(out)
            } else if x.len() >= ku && x[..ku].iter().all(|&b| b == 0) {
                Some(x[ku..].to_vec())
            } else {
                None
            }
        }
        H10Wire::Cat(u, v) => {
            let (a, b) = if w > 0 { (u, v) } else { (-v, -u) };
            let mid = eval_bstack_flat(words, a, x, depth + 1)?;
            eval_bstack_flat(words, b, &mid, depth + 1)
        }
        H10Wire::Bridge(main) => {
            if w < 0 {
                match eval_bstack_flat(words, -main, x, depth + 1) {
                    Some(y) => {
                        let mut out = Vec::with_capacity(y.len() + 1);
                        out.push(0);
                        out.extend_from_slice(&y);
                        Some(out)
                    }
                    None => {
                        let mut out = Vec::with_capacity(x.len() + 1);
                        out.push(1);
                        out.extend_from_slice(x);
                        Some(out)
                    }
                }
            } else {
                let (&first, rest) = x.split_first()?;
                if first == 0 {
                    eval_bstack_flat(words, main, rest, depth + 1)
                } else if eval_bstack_flat(words, -main, rest, depth + 1).is_none() {
                    Some(rest.to_vec())
                } else {
                    None
                }
            }
        }
    }
}

// =============================================================================
// 3. UNDERFLOW-COALESCED `SpineClause` + `Highway10Engine` (`H10+`)
// =============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineClause {
    pub req_rope: u32,
    pub ub_rem: u128, // 0 = unbounded; u > 0 => leading_zeros(rem) < u
    pub need_eof: bool,
    pub out_some: bool,
    pub out_rope: u32,
    pub out_is_eof: bool,
}

#[inline(always)]
fn intervals_touch_or_overlap(
    lo1: u128,
    hi1: Option<u128>,
    lo2: u128,
    hi2: Option<u128>,
) -> bool {
    let max_lo = lo1.max(lo2);
    let ok1 = match hi1 {
        None => true,
        Some(h1) => max_lo <= h1,
    };
    let ok2 = match hi2 {
        None => true,
        Some(h2) => max_lo <= h2,
    };
    ok1 && ok2
}

#[inline(always)]
fn union_intervals(
    lo1: u128,
    hi1: Option<u128>,
    lo2: u128,
    hi2: Option<u128>,
) -> (u128, Option<u128>) {
    let lo = lo1.min(lo2);
    let hi = match (hi1, hi2) {
        (None, _) | (_, None) => None,
        (Some(a), Some(b)) => Some(a.max(b)),
    };
    (lo, hi)
}

#[inline(always)]
fn point_in_interval(t: u128, lo: u128, hi: Option<u128>) -> bool {
    t >= lo && match hi {
        None => true,
        Some(h) => t < h,
    }
}

struct WordCache {
    clauses: Vec<SpineClause>,
    indexed: bool,
    idx_bit0: Vec<usize>,
    idx_bit1: Vec<usize>,
    idx_eof: Vec<usize>,
    idx_any: Vec<usize>,
}

impl WordCache {
    fn new() -> Self {
        Self {
            clauses: Vec::with_capacity(2),
            indexed: false,
            idx_bit0: Vec::new(),
            idx_bit1: Vec::new(),
            idx_eof: Vec::new(),
            idx_any: Vec::new(),
        }
    }

    #[inline]
    fn classify_clause(rs: &SlpRopeStore, cl: &SpineClause) -> u8 {
        if cl.req_rope != 0 {
            return rs.first_sym(cl.req_rope);
        }
        if cl.need_eof {
            return 2;
        }
        3
    }

    fn rebuild_index(&mut self, rs: &SlpRopeStore) {
        self.idx_bit0.clear();
        self.idx_bit1.clear();
        self.idx_eof.clear();
        self.idx_any.clear();
        if self.clauses.len() > 8 {
            self.indexed = true;
            for (i, c) in self.clauses.iter().enumerate() {
                match Self::classify_clause(rs, c) {
                    0 => self.idx_bit0.push(i),
                    1 => self.idx_bit1.push(i),
                    2 => self.idx_eof.push(i),
                    _ => self.idx_any.push(i),
                }
            }
        } else {
            self.indexed = false;
        }
    }

    fn push_clause_raw(&mut self, rs: &SlpRopeStore, cl: SpineClause) {
        let idx = self.clauses.len();
        if self.indexed {
            match Self::classify_clause(rs, &cl) {
                0 => self.idx_bit0.push(idx),
                1 => self.idx_bit1.push(idx),
                2 => self.idx_eof.push(idx),
                _ => self.idx_any.push(idx),
            }
        }
        self.clauses.push(cl);
        if !self.indexed && self.clauses.len() > 8 {
            self.rebuild_index(rs);
        }
    }

    /// Install `cl` with exact proved-sound interval-union coalescing (Law 2A `None` underflow
    /// coalescing + Law 2B `Some` zero-affine interval coalescing).
    /// Returns `(final_clause, net_clause_delta, merges_done)`.
    fn push_clause_coalesced(
        &mut self,
        rs: &mut SlpRopeStore,
        mut cl: SpineClause,
    ) -> (SpineClause, isize, u64) {
        let old_len = self.clauses.len();
        let mut merges = 0u64;

        // Law 2A: Exact `None` Underflow Interval-Union Coalescing (`!out_some && !need_eof`)
        if !cl.out_some && !cl.need_eof {
            let (base_p, mut lo) = rs.strip_trailing_zeros(cl.req_rope);
            let mut hi = if cl.ub_rem == 0 {
                None
            } else {
                Some(lo.saturating_add(cl.ub_rem))
            };
            let mut changed = true;
            while changed && !rs.aborted {
                changed = false;
                let mut i = 0;
                while i < self.clauses.len() {
                    let old = self.clauses[i];
                    if !old.out_some && !old.need_eof {
                        let (op, olo) = rs.strip_trailing_zeros(old.req_rope);
                        let ohi = if old.ub_rem == 0 {
                            None
                        } else {
                            Some(olo.saturating_add(old.ub_rem))
                        };
                        if !rs.aborted
                            && intervals_touch_or_overlap(lo, hi, olo, ohi)
                            && rs.eq_rope(base_p, op)
                        {
                            let (nlo, nhi) = union_intervals(lo, hi, olo, ohi);
                            lo = nlo;
                            hi = nhi;
                            self.clauses.swap_remove(i);
                            merges += 1;
                            changed = true;
                            continue;
                        }
                    } else if !old.out_some && old.need_eof {
                        // A `need_eof` `None` clause strictly inside `[lo, hi)` is subsumed!
                        let (op, olo) = rs.strip_trailing_zeros(old.req_rope);
                        if !rs.aborted
                            && point_in_interval(olo, lo, hi)
                            && rs.eq_rope(base_p, op)
                        {
                            self.clauses.swap_remove(i);
                            merges += 1;
                            continue;
                        }
                    }
                    i += 1;
                }
            }
            if merges > 0 && !rs.aborted {
                let z = rs.mk_run(0, lo);
                let new_req = rs.concat(base_p, z);
                let new_ub = match hi {
                    None => 0,
                    Some(h) => h - lo,
                };
                cl = SpineClause {
                    req_rope: new_req,
                    ub_rem: new_ub,
                    need_eof: false,
                    out_some: false,
                    out_rope: 0,
                    out_is_eof: false,
                };
            }
        }
        // Law 2B: Exact `Some` Zero-Affine Interval-Union Coalescing
        // (`out_some && !need_eof && !out_is_eof`: `P · 0^t · r ↦ Q · 0^{t + delta} · r`)
        else if cl.out_some && !cl.need_eof && !cl.out_is_eof {
            let (base_p, mut lo) = rs.strip_trailing_zeros(cl.req_rope);
            let (base_q, mut b_lo) = rs.strip_trailing_zeros(cl.out_rope);
            let delta = (b_lo as i128) - (lo as i128);
            let mut hi = if cl.ub_rem == 0 {
                None
            } else {
                Some(lo.saturating_add(cl.ub_rem))
            };
            let mut changed = true;
            while changed && !rs.aborted {
                changed = false;
                let mut i = 0;
                while i < self.clauses.len() {
                    let old = self.clauses[i];
                    if old.out_some && !old.need_eof && !old.out_is_eof {
                        let (op, olo) = rs.strip_trailing_zeros(old.req_rope);
                        let ohi = if old.ub_rem == 0 {
                            None
                        } else {
                            Some(olo.saturating_add(old.ub_rem))
                        };
                        if !rs.aborted && intervals_touch_or_overlap(lo, hi, olo, ohi) {
                            let (oq, ob_lo) = rs.strip_trailing_zeros(old.out_rope);
                            let odelta = (ob_lo as i128) - (olo as i128);
                            if odelta == delta
                                && !rs.aborted
                                && rs.eq_rope(base_p, op)
                                && rs.eq_rope(base_q, oq)
                            {
                                let (nlo, nhi) = union_intervals(lo, hi, olo, ohi);
                                if olo < lo {
                                    b_lo = ob_lo;
                                }
                                lo = nlo;
                                hi = nhi;
                                self.clauses.swap_remove(i);
                                merges += 1;
                                changed = true;
                                continue;
                            }
                        }
                    }
                    i += 1;
                }
            }
            if merges > 0 && !rs.aborted {
                let zr = rs.mk_run(0, lo);
                let zo = rs.mk_run(0, b_lo);
                let new_req = rs.concat(base_p, zr);
                let new_out = rs.concat(base_q, zo);
                let new_ub = match hi {
                    None => 0,
                    Some(h) => h - lo,
                };
                cl = SpineClause {
                    req_rope: new_req,
                    ub_rem: new_ub,
                    need_eof: false,
                    out_some: true,
                    out_rope: new_out,
                    out_is_eof: false,
                };
            }
        }

        if merges > 0 {
            self.clauses.push(cl);
            self.rebuild_index(rs);
        } else {
            self.push_clause_raw(rs, cl);
        }
        let delta_cnt = (self.clauses.len() as isize) - (old_len as isize);
        (cl, delta_cnt, merges)
    }
}

#[derive(Clone, Copy)]
struct RopeCursor {
    rem_x: u32,
    req_rope: u32,
    ub_rem: u128,
    need_eof: bool,
    /// Length of `req_rope` at the last non-monotone guard (`Bridge`, `1`-bit, `EOF`, or
    /// guarded sub-clause). Trailing `0`s strictly after `guard_pos` came ONLY from monotone
    /// `X`/`Raise0` zero-pops and can be back-propagated on `None` underflow!
    guard_pos: u128,
}

impl RopeCursor {
    #[inline]
    fn new(x: u32) -> Self {
        Self {
            rem_x: x,
            req_rope: 0,
            ub_rem: 0,
            need_eof: false,
            guard_pos: 0,
        }
    }

    #[inline]
    fn lock_guard(&mut self, rs: &SlpRopeStore) {
        let cur_len = rs.len(self.req_rope);
        if cur_len > self.guard_pos {
            self.guard_pos = cur_len;
        }
    }

    #[inline]
    fn diff_since(&self, rs: &mut SlpRopeStore, snap: RopeCursor) -> (u32, bool) {
        let old_len = rs.len(snap.req_rope);
        (rs.suffix(self.req_rope, old_len), self.need_eof)
    }

    fn demand_prefix(&mut self, rs: &mut SlpRopeStore, need: u32) -> bool {
        if need == 0 {
            return true;
        }
        if !rs.is_prefix(self.rem_x, need) {
            return false;
        }
        let n_len = rs.len(need);
        self.rem_x = rs.suffix(self.rem_x, n_len);
        self.req_rope = rs.concat(self.req_rope, need);
        if rs.is_all_zeros(need) {
            if self.ub_rem > 0 {
                debug_assert!(self.ub_rem > n_len);
                self.ub_rem -= n_len;
            }
        } else {
            self.ub_rem = 0;
            self.lock_guard(rs);
        }
        true
    }

    fn demand_zeros_ge(&mut self, rs: &mut SlpRopeStore, k: u128) -> bool {
        if rs.leading_zeros(self.rem_x) >= k {
            self.rem_x = rs.suffix(self.rem_x, k);
            let z = rs.mk_run(0, k);
            self.req_rope = rs.concat(self.req_rope, z);
            if self.ub_rem > 0 {
                debug_assert!(self.ub_rem > k);
                self.ub_rem -= k;
            }
            return true;
        }
        if self.ub_rem == 0 || k < self.ub_rem {
            self.ub_rem = k;
        }
        false
    }

    fn demand_zeros_lt(&mut self, rs: &SlpRopeStore, k: u128) -> bool {
        if rs.leading_zeros(self.rem_x) < k {
            if self.ub_rem == 0 || k < self.ub_rem {
                self.ub_rem = k;
            }
            self.lock_guard(rs);
            return true;
        }
        false
    }

    fn demand_eof(&mut self, rs: &SlpRopeStore) -> bool {
        if self.rem_x == 0 {
            self.ub_rem = 0;
            self.need_eof = true;
            self.lock_guard(rs);
            return true;
        }
        false
    }

    fn demand_peek(&mut self, rs: &mut SlpRopeStore) -> u8 {
        if self.rem_x == 0 {
            self.ub_rem = 0;
            self.need_eof = true;
            self.lock_guard(rs);
            return 2;
        }
        let b = rs.first_sym(self.rem_x);
        self.rem_x = rs.suffix(self.rem_x, 1);
        let r1 = rs.mk_run(b, 1);
        self.req_rope = rs.concat(self.req_rope, r1);
        self.lock_guard(rs);
        if b == 0 {
            if self.ub_rem > 0 {
                self.ub_rem -= 1;
            }
            0
        } else {
            self.ub_rem = 0;
            1
        }
    }
}

/// Exact `O(1)` polarized image signature for a wire `u`:
/// Every `y ∈ Im(u)` satisfies `len(y) >= min_len`, `leading_zeros(y) >= min_lz`,
/// and if `must_first < 2`, `y` is non-empty with `first_sym(y) == must_first`.
/// Dually, for `eval(-u, x) != None`, `x` MUST satisfy `WireSig(u)`!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WireSig {
    pub min_len: u32,
    pub min_lz: u32,
    pub must_first: u8, // 0, 1, or 2 = unknown
}

impl WireSig {
    pub const ANY: Self = Self {
        min_len: 0,
        min_lz: 0,
        must_first: 2,
    };

    #[inline(always)]
    pub fn accepts(&self, rs: &SlpRopeStore, x: u32) -> bool {
        if self.min_len > 0 && rs.len(x) < (self.min_len as u128) {
            return false;
        }
        if self.min_lz > 0 && rs.leading_zeros(x) < (self.min_lz as u128) {
            return false;
        }
        if self.must_first < 2 && (x == 0 || rs.first_sym(x) != self.must_first) {
            return false;
        }
        true
    }
}

/// Core Highway #10+ engine: `SlpRopeStore` + Underflow-Coalesced `SpineClause` caches +
/// `λ_pos` polarized domain filter, demand-only tail slicing, and empty-stack cut memo.
pub struct Highway10Engine {
    pub rs: SlpRopeStore,
    caches: HashMap<i32, WordCache>,
    pub empty_eval_memo: HashMap<i32, Option<u32>>,
    pub coalesce_underflow: bool,
    pub polarized_slicing: bool,
    pub total_clauses: usize,
    pub max_clauses_per_word: usize,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub coalesced_merges: u64,
    pub trace_backprop_coalesces: u64,
    pub empty_memo_hits: u64,
    pub pol_sig_rejects: u64,
    pub pol_tail_slices: u64,
}

impl Highway10Engine {
    pub fn new(op_cap: u64, coalesce_underflow: bool, polarized_slicing: bool) -> Self {
        Self {
            rs: SlpRopeStore::new(op_cap),
            caches: HashMap::with_capacity(512),
            empty_eval_memo: HashMap::with_capacity(512),
            coalesce_underflow,
            polarized_slicing,
            total_clauses: 0,
            max_clauses_per_word: 0,
            cache_hits: 0,
            cache_misses: 0,
            coalesced_merges: 0,
            trace_backprop_coalesces: 0,
            empty_memo_hits: 0,
            pol_sig_rejects: 0,
            pol_tail_slices: 0,
        }
    }

    pub fn words_cached(&self) -> usize {
        self.caches.len()
    }

    pub fn word_clause_count(&self, w: i32) -> usize {
        self.caches.get(&w).map(|wc| wc.clauses.len()).unwrap_or(0)
    }

    #[inline]
    fn match_clause_concrete(&mut self, cl: SpineClause, x: u32) -> (bool, Option<u32>) {
        if cl.need_eof {
            if !self.rs.eq_rope(x, cl.req_rope) {
                return (false, None);
            }
            return (true, if cl.out_some { Some(cl.out_rope) } else { None });
        }
        if !self.rs.is_prefix(x, cl.req_rope) {
            return (false, None);
        }
        let rem = if cl.req_rope != 0 {
            let rl = self.rs.len(cl.req_rope);
            self.rs.suffix(x, rl)
        } else {
            x
        };
        if self.rs.aborted {
            return (false, None);
        }
        if cl.ub_rem > 0 && self.rs.leading_zeros(rem) >= cl.ub_rem {
            return (false, None);
        }
        if !cl.out_some {
            return (true, None);
        }
        let out = if cl.out_is_eof {
            cl.out_rope
        } else {
            self.rs.concat(cl.out_rope, rem)
        };
        (true, Some(out))
    }

    fn match_clause_sym(
        &mut self,
        cl: SpineClause,
        frag: (u32, bool),
        cursor: &mut RopeCursor,
    ) -> (bool, Option<(u32, bool)>) {
        let snap = *cursor;
        let (f_rope, f_eof) = frag;
        let r_len = self.rs.len(cl.req_rope);
        let f_len = self.rs.len(f_rope);
        let (cur_rope, cur_eof) = if f_len >= r_len {
            if !self.rs.is_prefix(f_rope, cl.req_rope) {
                return (false, None);
            }
            let cr = if r_len > 0 {
                self.rs.suffix(f_rope, r_len)
            } else {
                f_rope
            };
            (cr, f_eof)
        } else {
            if f_eof {
                return (false, None);
            }
            if f_len > 0 && !self.rs.is_prefix(cl.req_rope, f_rope) {
                return (false, None);
            }
            let need = if f_len > 0 {
                self.rs.suffix(cl.req_rope, f_len)
            } else {
                cl.req_rope
            };
            if self.rs.aborted || !cursor.demand_prefix(&mut self.rs, need) {
                *cursor = snap;
                return (false, None);
            }
            (0, false)
        };
        if self.rs.aborted {
            *cursor = snap;
            return (false, None);
        }

        if cl.need_eof {
            if cur_rope != 0 {
                *cursor = snap;
                return (false, None);
            }
            if !cur_eof && !cursor.demand_eof(&self.rs) {
                *cursor = snap;
                return (false, None);
            }
            cursor.lock_guard(&self.rs);
            return (
                true,
                if cl.out_some {
                    Some((cl.out_rope, cl.out_is_eof))
                } else {
                    None
                },
            );
        }

        if cl.ub_rem > 0 {
            let lz_f = self.rs.leading_zeros(cur_rope);
            if lz_f >= cl.ub_rem {
                *cursor = snap;
                return (false, None);
            }
            if !cur_eof && self.rs.is_all_zeros(cur_rope) {
                if !cursor.demand_zeros_lt(&self.rs, cl.ub_rem - lz_f) {
                    *cursor = snap;
                    return (false, None);
                }
            }
        }

        // Soundness lock: any sub-clause that inspected input (req != 0 or ub_rem > 0 or None or EOF)
        // locks `guard_pos` so we NEVER back-propagate zeros past an opaque cached sub-word!
        if cl.req_rope != 0 || cl.ub_rem > 0 || !cl.out_some || cl.out_is_eof {
            cursor.lock_guard(&self.rs);
        }

        if !cl.out_some {
            return (true, None);
        }
        if cl.out_is_eof {
            return (true, Some((cl.out_rope, true)));
        }
        let out_r = self.rs.concat(cl.out_rope, cur_rope);
        (true, Some((out_r, cur_eof)))
    }

    fn consume_zeros_sym(
        &mut self,
        frag: (u32, bool),
        k: u128,
        cursor: &mut RopeCursor,
    ) -> Option<(u32, bool)> {
        let (f_rope, f_eof) = frag;
        let lz = self.rs.leading_zeros(f_rope);
        if lz >= k {
            return Some((self.rs.suffix(f_rope, k), f_eof));
        }
        if f_eof || !self.rs.is_all_zeros(f_rope) {
            return None;
        }
        if cursor.demand_zeros_ge(&mut self.rs, k - lz) {
            Some((0, false))
        } else {
            None
        }
    }

    fn peek_one_sym(
        &mut self,
        frag: (u32, bool),
        cursor: &mut RopeCursor,
    ) -> (u8, (u32, bool)) {
        let (f_rope, f_eof) = frag;
        if f_rope != 0 {
            let b = self.rs.first_sym(f_rope);
            return (b, (self.rs.suffix(f_rope, 1), f_eof));
        }
        if f_eof {
            return (2, (0, true));
        }
        let sym = cursor.demand_peek(&mut self.rs);
        (sym, if sym == 2 { (0, true) } else { (0, false) })
    }

    fn try_lookup_concrete(&mut self, w: i32, x: u32) -> Option<Option<u32>> {
        let (indexed, n_cl) = match self.caches.get(&w) {
            None => return None,
            Some(wc) => (wc.indexed, wc.clauses.len()),
        };
        if !indexed {
            for idx in 0..n_cl {
                if !self.rs.bump(1) {
                    return Some(None);
                }
                let cl = self.caches[&w].clauses[idx];
                let (ok, res) = self.match_clause_concrete(cl, x);
                if self.rs.aborted {
                    return Some(None);
                }
                if ok {
                    self.cache_hits += 1;
                    return Some(res);
                }
            }
            return None;
        }
        let bucket_id = if x == 0 {
            2u8
        } else {
            self.rs.first_sym(x)
        };
        let b_len = {
            let wc = &self.caches[&w];
            match bucket_id {
                0 => wc.idx_bit0.len(),
                1 => wc.idx_bit1.len(),
                _ => wc.idx_eof.len(),
            }
        };
        for bi in 0..b_len {
            if !self.rs.bump(1) {
                return Some(None);
            }
            let cl = {
                let wc = &self.caches[&w];
                let idx = match bucket_id {
                    0 => wc.idx_bit0[bi],
                    1 => wc.idx_bit1[bi],
                    _ => wc.idx_eof[bi],
                };
                wc.clauses[idx]
            };
            let (ok, res) = self.match_clause_concrete(cl, x);
            if self.rs.aborted {
                return Some(None);
            }
            if ok {
                self.cache_hits += 1;
                return Some(res);
            }
        }
        let any_len = self.caches[&w].idx_any.len();
        for ai in 0..any_len {
            if !self.rs.bump(1) {
                return Some(None);
            }
            let cl = {
                let wc = &self.caches[&w];
                wc.clauses[wc.idx_any[ai]]
            };
            let (ok, res) = self.match_clause_concrete(cl, x);
            if self.rs.aborted {
                return Some(None);
            }
            if ok {
                self.cache_hits += 1;
                return Some(res);
            }
        }
        None
    }

    fn try_lookup_sym(
        &mut self,
        w: i32,
        frag: (u32, bool),
        cursor: &mut RopeCursor,
    ) -> Option<Option<(u32, bool)>> {
        let (indexed, n_cl) = match self.caches.get(&w) {
            None => return None,
            Some(wc) => (wc.indexed, wc.clauses.len()),
        };
        if !indexed {
            for idx in 0..n_cl {
                if !self.rs.bump(1) {
                    return Some(None);
                }
                let cl = self.caches[&w].clauses[idx];
                let (ok, res) = self.match_clause_sym(cl, frag, cursor);
                if self.rs.aborted {
                    return Some(None);
                }
                if ok {
                    self.cache_hits += 1;
                    return Some(res);
                }
            }
            return None;
        }
        let bucket_id = if frag.0 != 0 {
            self.rs.first_sym(frag.0)
        } else if frag.1 || cursor.rem_x == 0 {
            2u8
        } else {
            self.rs.first_sym(cursor.rem_x)
        };
        let b_len = {
            let wc = &self.caches[&w];
            match bucket_id {
                0 => wc.idx_bit0.len(),
                1 => wc.idx_bit1.len(),
                _ => wc.idx_eof.len(),
            }
        };
        for bi in 0..b_len {
            if !self.rs.bump(1) {
                return Some(None);
            }
            let cl = {
                let wc = &self.caches[&w];
                let idx = match bucket_id {
                    0 => wc.idx_bit0[bi],
                    1 => wc.idx_bit1[bi],
                    _ => wc.idx_eof[bi],
                };
                wc.clauses[idx]
            };
            let (ok, res) = self.match_clause_sym(cl, frag, cursor);
            if self.rs.aborted {
                return Some(None);
            }
            if ok {
                self.cache_hits += 1;
                return Some(res);
            }
        }
        let any_len = self.caches[&w].idx_any.len();
        for ai in 0..any_len {
            if !self.rs.bump(1) {
                return Some(None);
            }
            let cl = {
                let wc = &self.caches[&w];
                wc.clauses[wc.idx_any[ai]]
            };
            let (ok, res) = self.match_clause_sym(cl, frag, cursor);
            if self.rs.aborted {
                return Some(None);
            }
            if ok {
                self.cache_hits += 1;
                return Some(res);
            }
        }
        None
    }

    fn trace_and_install(
        &mut self,
        words: &[H10Wire],
        w: i32,
        x: u32,
        depth: u32,
    ) -> (Option<(u32, bool)>, u32, SpineClause) {
        let dummy = SpineClause {
            req_rope: 0,
            ub_rem: 0,
            need_eof: false,
            out_some: false,
            out_rope: 0,
            out_is_eof: false,
        };
        if depth > 16_384 {
            self.rs.aborted = true;
            return (None, x, dummy);
        }
        let mut cursor = RopeCursor::new(x);
        let out_frag = self.eval_with_cursor(words, w, Some((0, false)), &mut cursor, depth + 1);
        if self.rs.aborted {
            return (None, x, dummy);
        }

        // Mechanism A: Monotone `0`-pop trace back-propagation on `None` underflow!
        let mut req_final = cursor.req_rope;
        let mut ub_final = cursor.ub_rem;
        if self.coalesce_underflow && out_frag.is_none() && !cursor.need_eof && ub_final > 0 {
            let req_len = self.rs.len(req_final);
            if cursor.guard_pos < req_len {
                let z_back = req_len - cursor.guard_pos;
                let nd = self.rs.nodes[req_final as usize];
                if nd.last_sym == 0 && nd.last_cnt >= z_back {
                    req_final = self.rs.prefix(req_final, cursor.guard_pos);
                    ub_final = ub_final.saturating_add(z_back);
                    self.trace_backprop_coalesces += 1;
                }
            }
        }

        let raw_cl = match out_frag {
            None => SpineClause {
                req_rope: req_final,
                ub_rem: ub_final,
                need_eof: cursor.need_eof,
                out_some: false,
                out_rope: 0,
                out_is_eof: false,
            },
            Some((or, oe)) => SpineClause {
                req_rope: cursor.req_rope,
                ub_rem: cursor.ub_rem,
                need_eof: cursor.need_eof,
                out_some: true,
                out_rope: or,
                out_is_eof: oe,
            },
        };

        let wc = self.caches.entry(w).or_insert_with(WordCache::new);
        let installed_cl = if self.coalesce_underflow {
            let (merged_cl, delta_cnt, merges) = wc.push_clause_coalesced(&mut self.rs, raw_cl);
            self.total_clauses = ((self.total_clauses as isize) + delta_cnt) as usize;
            self.coalesced_merges += merges;
            merged_cl
        } else {
            wc.push_clause_raw(&self.rs, raw_cl);
            self.total_clauses += 1;
            raw_cl
        };
        let n = wc.clauses.len();
        if n > self.max_clauses_per_word {
            self.max_clauses_per_word = n;
        }
        (out_frag, cursor.rem_x, installed_cl)
    }

    fn eval_with_cursor(
        &mut self,
        words: &[H10Wire],
        w: i32,
        frag: Option<(u32, bool)>,
        cursor: &mut RopeCursor,
        depth: u32,
    ) -> Option<(u32, bool)> {
        let f = frag?;
        if w == 0 {
            return Some(f);
        }
        if depth > 16_384 || !self.rs.bump(1) {
            self.rs.aborted = true;
            return None;
        }
        match words[w.unsigned_abs() as usize] {
            H10Wire::Id => Some(f),
            H10Wire::Cat(u, v) => {
                let (a, b) = if w > 0 { (u, v) } else { (-v, -u) };
                let mid = self.apply_sym(words, a, Some(f), cursor, depth + 1)?;
                if self.rs.aborted {
                    return None;
                }
                self.apply_sym(words, b, Some(mid), cursor, depth + 1)
            }
            H10Wire::Raise0(k) => {
                if w > 0 {
                    let z = self.rs.mk_run(0, k as u128);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, k as u128, cursor)
                }
            }
            H10Wire::X => {
                if w < 0 {
                    let z = self.rs.mk_run(0, 1);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, 1, cursor)
                }
            }
            H10Wire::Bridge(main) => {
                cursor.lock_guard(&self.rs);
                let res = if w < 0 {
                    let snap = *cursor;
                    let y = self.apply_sym(words, -main, Some(f), cursor, depth + 1);
                    if self.rs.aborted {
                        return None;
                    }
                    match y {
                        None => {
                            let (p_rope, p_eof) = cursor.diff_since(&mut self.rs, snap);
                            let orig_r = if f.1 {
                                f.0
                            } else {
                                self.rs.concat(f.0, p_rope)
                            };
                            let orig_e = if f.1 { true } else { p_eof };
                            let one = self.rs.mk_run(1, 1);
                            Some((self.rs.concat(one, orig_r), orig_e))
                        }
                        Some((yr, ye)) => {
                            let z = self.rs.mk_run(0, 1);
                            Some((self.rs.concat(z, yr), ye))
                        }
                    }
                } else {
                    let (sym, rest_f) = self.peek_one_sym(f, cursor);
                    if sym == 2 {
                        return None;
                    }
                    if sym == 0 {
                        self.apply_sym(words, main, Some(rest_f), cursor, depth + 1)
                    } else {
                        let snap = *cursor;
                        let y = self.apply_sym(words, -main, Some(rest_f), cursor, depth + 1);
                        if self.rs.aborted {
                            return None;
                        }
                        if y.is_none() {
                            let (p_rope, p_eof) = cursor.diff_since(&mut self.rs, snap);
                            let orig_r = if rest_f.1 {
                                rest_f.0
                            } else {
                                self.rs.concat(rest_f.0, p_rope)
                            };
                            let orig_e = if rest_f.1 { true } else { p_eof };
                            Some((orig_r, orig_e))
                        } else {
                            None
                        }
                    }
                };
                cursor.lock_guard(&self.rs);
                res
            }
        }
    }

    fn apply_sym(
        &mut self,
        words: &[H10Wire],
        w: i32,
        frag: Option<(u32, bool)>,
        cursor: &mut RopeCursor,
        depth: u32,
    ) -> Option<(u32, bool)> {
        let f = frag?;
        if w == 0 {
            return Some(f);
        }
        if depth > 16_384 {
            self.rs.aborted = true;
            return None;
        }
        match words[w.unsigned_abs() as usize] {
            H10Wire::Id => return Some(f),
            H10Wire::Raise0(k) => {
                if !self.rs.bump(1) {
                    return None;
                }
                return if w > 0 {
                    let z = self.rs.mk_run(0, k as u128);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, k as u128, cursor)
                };
            }
            H10Wire::X => {
                if !self.rs.bump(1) {
                    return None;
                }
                return if w < 0 {
                    let z = self.rs.mk_run(0, 1);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, 1, cursor)
                };
            }
            _ => {}
        }

        if let Some(hit) = self.try_lookup_sym(w, f, cursor) {
            return hit;
        }
        if self.rs.aborted {
            return None;
        }

        let conc_x = if f.1 {
            f.0
        } else {
            self.rs.concat(f.0, cursor.rem_x)
        };
        if self.rs.aborted {
            return None;
        }
        self.cache_misses += 1;
        let (_, _, installed_cl) = self.trace_and_install(words, w, conc_x, depth + 1);
        if self.rs.aborted {
            return None;
        }
        if !self.rs.bump(1) {
            return None;
        }
        let (ok, res) = self.match_clause_sym(installed_cl, f, cursor);
        if self.rs.aborted {
            return None;
        }
        debug_assert!(
            ok,
            "Highway #10+ invariant violation: newly traced/coalesced SpineClause must match!"
        );
        res
    }

    pub fn eval_word(&mut self, words: &[H10Wire], w: i32, x: Option<u32>) -> Option<u32> {
        let xv = x?;
        if w == 0 || self.rs.aborted {
            return if self.rs.aborted { None } else { Some(xv) };
        }
        match words[w.unsigned_abs() as usize] {
            H10Wire::Id => return Some(xv),
            H10Wire::Raise0(k) => {
                if !self.rs.bump(1) {
                    return None;
                }
                let ku = k as u128;
                if w > 0 {
                    let z = self.rs.mk_run(0, ku);
                    return Some(self.rs.concat(z, xv));
                }
                if self.rs.leading_zeros(xv) < ku {
                    return None;
                }
                return Some(self.rs.suffix(xv, ku));
            }
            H10Wire::X => {
                if !self.rs.bump(1) {
                    return None;
                }
                if w < 0 {
                    let z = self.rs.mk_run(0, 1);
                    return Some(self.rs.concat(z, xv));
                }
                if self.rs.leading_zeros(xv) < 1 {
                    return None;
                }
                return Some(self.rs.suffix(xv, 1));
            }
            _ => {}
        }

        if let Some(hit) = self.try_lookup_concrete(w, xv) {
            return hit;
        }
        if self.rs.aborted {
            return None;
        }

        self.cache_misses += 1;
        let (out_frag, rem_x, _) = self.trace_and_install(words, w, xv, 0);
        if self.rs.aborted {
            return None;
        }
        let (or, oe) = out_frag?;
        Some(if oe {
            or
        } else {
            self.rs.concat(or, rem_x)
        })
    }

    /// Rule P4 (`λ_pos` cut-value memoization): memoized `eval_word(w, Some(0))` for fan `cuts`.
    pub fn eval_word_empty(&mut self, words: &[H10Wire], w: i32) -> Option<u32> {
        if w == 0 {
            return Some(0);
        }
        if !self.polarized_slicing {
            return self.eval_word(words, w, Some(0));
        }
        if let Some(&cached) = self.empty_eval_memo.get(&w) {
            let _ = self.rs.bump(1);
            self.empty_memo_hits += 1;
            return cached;
        }
        let res = self.eval_word(words, w, Some(0));
        if !self.rs.aborted {
            self.empty_eval_memo.insert(w, res);
        }
        res
    }

    /// Rule P4 + P5 (`λ_pos` Polarized Demand Slicing for `P–N` survival queries `eval(w, x).is_some()`):
    /// 1. Peel trailing total positive-producer suffixes (`Cat(a, b)` with `is_total(b) => a`) in `O(1)`,
    /// 2. `O(1)` total-producer short-circuit (`is_total(w) => true`),
    /// 3. `O(1)` polarized domain/image reject (`!WireSig(-w).accepts(x) => false`),
    /// 4. Delegate residual non-trivial `w` to cached `eval_word` (preserving `O(1)` `SpineClause` memoization!).
    pub fn eval_survives(
        &mut self,
        words: &[H10Wire],
        wire_tot: &[(bool, bool)],
        wire_sig: &[(WireSig, WireSig)],
        mut w: i32,
        x_opt: Option<u32>,
    ) -> bool {
        let mut x = match x_opt {
            Some(v) => v,
            None => return false,
        };
        if !self.polarized_slicing {
            return self.eval_word(words, w, Some(x)).is_some();
        }
        loop {
            if w == 0 {
                return true;
            }
            if self.rs.aborted {
                return false;
            }
            let idx = w.unsigned_abs() as usize;
            let is_tot = if w > 0 { wire_tot[idx].0 } else { wire_tot[idx].1 };
            if is_tot {
                let _ = self.rs.bump(1);
                self.pol_tail_slices += 1;
                return true;
            }
            // Domain of `w` is `Im(-w)`: `sig(-w)` is `(wire_sig[idx].1 if w > 0 else wire_sig[idx].0)`
            let dom_sig = if w > 0 { wire_sig[idx].1 } else { wire_sig[idx].0 };
            if !dom_sig.accepts(&self.rs, x) {
                let _ = self.rs.bump(1);
                self.pol_sig_rejects += 1;
                return false;
            }
            match words[idx] {
                H10Wire::Id => return true,
                H10Wire::X => {
                    let _ = self.rs.bump(1);
                    return w < 0 || self.rs.leading_zeros(x) >= 1;
                }
                H10Wire::Raise0(k) => {
                    let _ = self.rs.bump(1);
                    return w > 0 || self.rs.leading_zeros(x) >= (k as u128);
                }
                H10Wire::Cat(u, v) => {
                    let (a, b) = if w > 0 { (u, v) } else { (-v, -u) };
                    let b_tot = if b == 0 {
                        true
                    } else if b > 0 {
                        wire_tot[b as usize].0
                    } else {
                        wire_tot[(-b) as usize].1
                    };
                    if b_tot {
                        // Slice off total positive producer suffix `b` without evaluating `b`!
                        let _ = self.rs.bump(1);
                        self.pol_tail_slices += 1;
                        w = a;
                        continue;
                    }
                    // Also check `dom_sig(a)` before tracing `Cat(a, b)`!
                    let a_dom = if a == 0 {
                        WireSig::ANY
                    } else if a > 0 {
                        wire_sig[a as usize].1
                    } else {
                        wire_sig[(-a) as usize].0
                    };
                    if !a_dom.accepts(&self.rs, x) {
                        let _ = self.rs.bump(1);
                        self.pol_sig_rejects += 1;
                        return false;
                    }
                    // Preserve `WordCache` memoization for non-total `Cat(a, b)`!
                    return self.eval_word(words, w, Some(x)).is_some();
                }
                H10Wire::Bridge(main) => {
                    if w < 0 {
                        return true;
                    }
                    if x == 0 {
                        let _ = self.rs.bump(1);
                        return false;
                    }
                    let b0 = self.rs.first_sym(x);
                    let rest = self.rs.suffix(x, 1);
                    if self.rs.aborted {
                        return false;
                    }
                    if b0 == 0 {
                        w = main;
                        x = rest;
                        continue;
                    } else {
                        return !self.eval_survives(words, wire_tot, wire_sig, -main, Some(rest));
                    }
                }
            }
        }
    }
}

// =============================================================================
// 4. `O(1)` PERSISTENT PR #10 CAUSAL BIRTH-SLOT `ScreenArena` + POLARIZED `H10OpNet`
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct RecNode {
    parent: u32,
    other_birth: u32,
    slot: u8,
    depth: u32,
}

/// Persistent `O(1)` parent-pointer PR #10 causal birth-slot screen arena (`71D1`/`71I1`/`72D1`).
pub struct ScreenArena {
    nodes: Vec<RecNode>,
}

impl Default for ScreenArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ScreenArena {
    pub fn new() -> Self {
        Self {
            nodes: vec![RecNode {
                parent: 0,
                other_birth: 0,
                slot: 0,
                depth: 0,
            }],
        }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn push(&mut self, parent: u32, other_birth: u32, slot: u8) -> u32 {
        let depth = self.nodes[parent as usize].depth + 1;
        let id = self.nodes.len() as u32;
        self.nodes.push(RecNode {
            parent,
            other_birth,
            slot,
            depth,
        });
        id
    }

    /// Returns `0 = passive`, `1 = distinct`, `2 = no-pair`, `3 = unresolved`.
    pub fn classify(
        &self,
        p_birth: Option<u32>,
        p_rec: u32,
        q_birth: Option<u32>,
        q_rec: u32,
    ) -> u8 {
        if q_birth.is_none() {
            return 0;
        }
        if p_birth != q_birth {
            return 1;
        }
        let mut a = p_rec;
        let mut b = q_rec;
        let mut da = self.nodes[a as usize].depth;
        let mut db = self.nodes[b as usize].depth;
        let mut p_tail: Vec<(u32, u8)> = Vec::new();
        let mut q_tail: Vec<(u32, u8)> = Vec::new();
        while da > db {
            let nd = self.nodes[a as usize];
            p_tail.push((nd.other_birth, nd.slot));
            a = nd.parent;
            da -= 1;
        }
        while db > da {
            let nd = self.nodes[b as usize];
            q_tail.push((nd.other_birth, nd.slot));
            b = nd.parent;
            db -= 1;
        }
        while a != b {
            let na = self.nodes[a as usize];
            let nb = self.nodes[b as usize];
            p_tail.push((na.other_birth, na.slot));
            q_tail.push((nb.other_birth, nb.slot));
            a = na.parent;
            b = nb.parent;
        }
        if p_tail.is_empty() || q_tail.is_empty() {
            return 2;
        }
        for &(ob2, sl2) in &q_tail {
            let want = 1 - sl2;
            if p_tail.iter().any(|&(ob1, sl1)| ob1 == ob2 && sl1 == want) {
                return 3;
            }
        }
        2
    }
}

#[derive(Clone)]
struct FanState {
    cuts: Vec<i32>,
    birth: Option<u32>,
    rec_head: u32,
    full: i32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H10Sched {
    Fifo,
    Lifo,
    Outer,
    SeDpn,
}

impl H10Sched {
    pub fn name(&self) -> &'static str {
        match self {
            Self::Fifo => "fifo",
            Self::Lifo => "lifo",
            Self::Outer => "outer",
            Self::SeDpn => "se_dpn",
        }
    }

    pub fn from_h6(s: H6Sched) -> Self {
        match s {
            H6Sched::Fifo | H6Sched::SeFifo => Self::Fifo,
            H6Sched::Lifo | H6Sched::Inner => Self::Lifo,
            H6Sched::Outer => Self::Outer,
            H6Sched::SeDpn | H6Sched::SeDpnLnpa => Self::SeDpn,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum H10Mode {
    ScreenFast,
    FullAudit,
}

impl H10Mode {
    pub fn name(&self) -> &'static str {
        match self {
            Self::ScreenFast => "H10+_ScreenFast",
            Self::FullAudit => "H10+_FullAudit",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct H10Config {
    pub mode: H10Mode,
    pub coalesce_underflow: bool,
    pub polarized_slicing: bool,
    pub op_cap: u64,
    pub flat_verify_steps: usize,
}

impl H10Config {
    pub const fn h10_plus_fast(op_cap: u64, flat_verify_steps: usize) -> Self {
        Self {
            mode: H10Mode::ScreenFast,
            coalesce_underflow: true,
            polarized_slicing: true,
            op_cap,
            flat_verify_steps,
        }
    }

    pub const fn h10_plus_audit(op_cap: u64, flat_verify_steps: usize) -> Self {
        Self {
            mode: H10Mode::FullAudit,
            coalesce_underflow: true,
            polarized_slicing: true,
            op_cap,
            flat_verify_steps,
        }
    }

    pub const fn h10_raw_fast(op_cap: u64) -> Self {
        Self {
            mode: H10Mode::ScreenFast,
            coalesce_underflow: false,
            polarized_slicing: false,
            op_cap,
            flat_verify_steps: 0,
        }
    }

    pub const fn h10_raw_audit(op_cap: u64) -> Self {
        Self {
            mode: H10Mode::FullAudit,
            coalesce_underflow: false,
            polarized_slicing: false,
            op_cap,
            flat_verify_steps: 0,
        }
    }
}

#[inline]
fn aux_pol(tag: u8) -> &'static [u8] {
    match tag {
        b'L' => b"+-",
        b'A' => b"-+",
        b'P' => b"--",
        b'N' => b"++",
        b'+' | b'-' => b"",
        b'H' => b"-",
        b'K' => b"+",
        _ => unreachable!(),
    }
}

#[inline]
fn is_pos_principal(tag: u8) -> bool {
    matches!(tag, b'L' | b'P' | b'+' | b'H')
}

struct H10OpNet {
    sched: H10Sched,
    d_max: usize,
    polarized_slicing: bool,
    todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, u8>,
    nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>,
    words: Vec<H10Wire>,
    /// Parallel polarity table: `(is_total(+w), is_total(-w))` for every `words[idx]`.
    wire_tot: Vec<(bool, bool)>,
    /// Parallel polarized image signature table: `(sig(+w), sig(-w))` for every `words[idx]`.
    wire_sig: Vec<(WireSig, WireSig)>,
    cat_memo: HashMap<(i32, i32), i32>,
    raise0_memo: HashMap<u32, i32>,
    fan_states: HashMap<i32, FanState>,
    screen_arena: ScreenArena,
    screen_counts: [u64; 4],
    screen_violations: u64,
    unresolved_max_1q: u64,
    unresolved_ops: u64,
    max_cuts_live: usize,
    pol_bridge_cuts: u64,
    pol_bridge_collapses: u64,
    pol_inv_cancels: u64,
    pol_zero_fusions: u64,
    pol_dead_cuts_pruned: u64,
    steps: usize,
    pn_steps: usize,
    comm_hits: usize,
    pn_hash: u64,
}

impl H10OpNet {
    fn new(arena: &TermArena, root: TermId, sched: H10Sched, polarized_slicing: bool) -> Self {
        let d_max = term_lam_depth(arena, root) as usize;
        let mut net = Self {
            sched,
            d_max,
            polarized_slicing,
            todo: VecDeque::with_capacity(128),
            nodes: HashMap::with_capacity(256),
            nid: 0,
            mate: HashMap::with_capacity(512),
            words: vec![H10Wire::Id, H10Wire::X],
            wire_tot: vec![(true, true), (false, true)],
            wire_sig: vec![
                (WireSig::ANY, WireSig::ANY),
                (
                    WireSig::ANY,
                    WireSig {
                        min_len: 1,
                        min_lz: 1,
                        must_first: 0,
                    },
                ),
            ],
            cat_memo: HashMap::with_capacity(256),
            raise0_memo: HashMap::with_capacity(32),
            fan_states: HashMap::with_capacity(128),
            screen_arena: ScreenArena::new(),
            screen_counts: [0; 4],
            screen_violations: 0,
            unresolved_max_1q: 0,
            unresolved_ops: 0,
            max_cuts_live: 0,
            pol_bridge_cuts: 0,
            pol_bridge_collapses: 0,
            pol_inv_cancels: 0,
            pol_zero_fusions: 0,
            pol_dead_cuts_pruned: 0,
            steps: 0,
            pn_steps: 0,
            comm_hits: 0,
            pn_hash: 0xcbf29ce484222325,
        };
        net.compile(arena, root);
        let init_n: Vec<i32> = net
            .nodes
            .iter()
            .filter(|(_, &t)| t == b'N')
            .map(|(&id, _)| id)
            .collect();
        for id in init_n {
            net.fan_states.insert(
                id,
                FanState {
                    cuts: Vec::new(),
                    birth: None,
                    rec_head: 0,
                    full: 0,
                },
            );
        }
        net
    }

    #[inline(always)]
    fn is_total(&self, w: i32) -> bool {
        if w == 0 {
            true
        } else if w > 0 {
            self.wire_tot[w as usize].0
        } else {
            self.wire_tot[(-w) as usize].1
        }
    }

    #[inline(always)]
    fn sig_of(&self, w: i32) -> WireSig {
        if w == 0 {
            WireSig::ANY
        } else if w > 0 {
            self.wire_sig[w as usize].0
        } else {
            self.wire_sig[(-w) as usize].1
        }
    }

    fn compute_cat_sig(&self, a: i32, b: i32) -> WireSig {
        let sa = self.sig_of(a);
        if let Some(db) = self.as_zero_shift(b) {
            if db > 0 {
                let k = db as u32;
                return WireSig {
                    min_len: sa.min_len.saturating_add(k),
                    min_lz: sa.min_lz.saturating_add(k),
                    must_first: 0,
                };
            } else if db < 0 {
                let k = (-db) as u32;
                return WireSig {
                    min_len: sa.min_len.saturating_sub(k),
                    min_lz: sa.min_lz.saturating_sub(k),
                    must_first: if sa.min_lz > k { 0 } else { 2 },
                };
            } else {
                return sa;
            }
        }
        if b < 0 {
            if let H10Wire::Bridge(m) = self.words[(-b) as usize] {
                let dom_neg_m = self.sig_of(m); // Domain of `-m` is `Im(+m)`
                if dom_neg_m.must_first == 0 && sa.must_first == 1 {
                    return WireSig {
                        min_len: sa.min_len.saturating_add(1),
                        min_lz: 0,
                        must_first: 1,
                    };
                }
                if dom_neg_m.must_first == 1 && sa.must_first == 0 {
                    return WireSig {
                        min_len: sa.min_len.saturating_add(1),
                        min_lz: 0,
                        must_first: 1,
                    };
                }
                return WireSig {
                    min_len: 1,
                    min_lz: 0,
                    must_first: 2,
                };
            }
        }
        self.sig_of(b)
    }

    #[inline]
    fn make(&mut self, w: H10Wire) -> i32 {
        let tot = match w {
            H10Wire::Id => (true, true),
            H10Wire::X => (false, true),
            H10Wire::Raise0(_) => (true, false),
            H10Wire::Bridge(_) => (false, true),
            H10Wire::Cat(u, v) => (
                self.is_total(u) && self.is_total(v),
                self.is_total(-v) && self.is_total(-u),
            ),
        };
        let sig = match w {
            H10Wire::Id => (WireSig::ANY, WireSig::ANY),
            H10Wire::X => (
                WireSig::ANY,
                WireSig {
                    min_len: 1,
                    min_lz: 1,
                    must_first: 0,
                },
            ),
            H10Wire::Raise0(k) => (
                if k > 0 {
                    WireSig {
                        min_len: k,
                        min_lz: k,
                        must_first: 0,
                    }
                } else {
                    WireSig::ANY
                },
                WireSig::ANY,
            ),
            H10Wire::Bridge(_) => (
                WireSig::ANY,
                WireSig {
                    min_len: 1,
                    min_lz: 0,
                    must_first: 2,
                },
            ),
            H10Wire::Cat(u, v) => (
                self.compute_cat_sig(u, v),
                self.compute_cat_sig(-v, -u),
            ),
        };
        self.words.push(w);
        self.wire_tot.push(tot);
        self.wire_sig.push(sig);
        (self.words.len() - 1) as i32
    }

    /// Rule P0 (`λ_pos` Polarized Bridge Collapse):
    /// Whenever `is_total(-m)` is true, `+Bridge(m) ≡ Cat(+X, m)` and `-Bridge(m) ≡ Cat(-m, -X)`
    /// identically on EVERY binary stack `x`!
    #[inline]
    fn make_bridge(&mut self, main: i32) -> i32 {
        if self.polarized_slicing && self.is_total(-main) {
            self.pol_bridge_collapses += 1;
            return self.cat(1, main);
        }
        self.make(H10Wire::Bridge(main))
    }

    /// Returns `Some(+k)` for `push0(k)`, `Some(-k)` for `pop0(k)`, `Some(0)` for `Id`, else `None`.
    #[inline]
    fn as_zero_shift(&self, w: i32) -> Option<i64> {
        if w == 0 {
            return Some(0);
        }
        match self.words[w.unsigned_abs() as usize] {
            H10Wire::Id => Some(0),
            H10Wire::X => Some(if w < 0 { 1 } else { -1 }),
            H10Wire::Raise0(k) => Some(if w > 0 { k as i64 } else { -(k as i64) }),
            _ => None,
        }
    }

    #[inline]
    fn mk_zero_shift(&mut self, delta: i64) -> i32 {
        if delta == 0 {
            return 0;
        }
        if delta == 1 {
            return -1;
        }
        if delta == -1 {
            return 1;
        }
        let k = delta.unsigned_abs() as u32;
        let pos_id = if let Some(&id) = self.raise0_memo.get(&k) {
            id
        } else {
            let id = self.make(H10Wire::Raise0(k));
            self.raise0_memo.insert(k, id);
            id
        };
        if delta > 0 { pos_id } else { -pos_id }
    }

    #[inline]
    fn signed_cat_parts(&self, w: i32) -> Option<(i32, i32)> {
        if w == 0 {
            return None;
        }
        match self.words[w.unsigned_abs() as usize] {
            H10Wire::Cat(u, v) => Some(if w > 0 { (u, v) } else { (-v, -u) }),
            _ => None,
        }
    }

    #[inline]
    fn can_pair_slice(&self, a: i32, b: i32) -> bool {
        if a == 0 || b == 0 {
            return true;
        }
        if a == -b && self.is_total(a) {
            return true;
        }
        let za = self.as_zero_shift(a);
        let zb = self.as_zero_shift(b);
        if let (Some(da), Some(db)) = (za, zb) {
            if !(da < 0 && db > 0) {
                return true;
            }
        }
        if let Some(da) = za {
            if da > 0 && b > 0 && matches!(self.words[b as usize], H10Wire::Bridge(_)) {
                return true;
            }
        }
        if let Some(db) = zb {
            if db < 0 && a < 0 && matches!(self.words[(-a) as usize], H10Wire::Bridge(_)) {
                return true;
            }
        }
        false
    }

    #[inline]
    fn cat(&mut self, w: i32, v: i32) -> i32 {
        self.cat_rec(w, v, 0)
    }

    fn cat_rec(&mut self, w: i32, v: i32, depth: u32) -> i32 {
        if w == 0 {
            return v;
        }
        if v == 0 {
            return w;
        }
        if let Some(&id) = self.cat_memo.get(&(w, v)) {
            return id;
        }
        if let Some(&id) = self.cat_memo.get(&(-v, -w)) {
            return -id;
        }

        if self.polarized_slicing && depth < 32 {
            // Rule P1: Exact Positive-Producer Inverse Cancellation (`u ; -u == Id` for total `u`)!
            if w == -v && self.is_total(w) {
                self.pol_inv_cancels += 1;
                return 0;
            }

            let zw = self.as_zero_shift(w);
            let zv = self.as_zero_shift(v);

            // Rule P2: Exact Polarized Zero-Run Coalescing & Cancellation!
            if let (Some(dw), Some(dv)) = (zw, zv) {
                if !(dw < 0 && dv > 0) {
                    if let Some(sum) = dw.checked_add(dv) {
                        if sum.unsigned_abs() <= (u32::MAX as u64) {
                            self.pol_zero_fusions += 1;
                            let res = self.mk_zero_shift(sum);
                            self.cat_memo.insert((w, v), res);
                            return res;
                        }
                    }
                }
            }

            // Rule P3A: `push0(k) ; +Bridge(m) ≡ push0(k - 1) ; m`!
            if let Some(dw) = zw {
                if dw > 0 && v > 0 {
                    if let H10Wire::Bridge(m) = self.words[v as usize] {
                        self.pol_bridge_cuts += 1;
                        let sh = self.mk_zero_shift(dw - 1);
                        let res = self.cat_rec(sh, m, depth + 1);
                        self.cat_memo.insert((w, v), res);
                        return res;
                    }
                }
            }

            // Rule P3B: `-Bridge(m) ; pop0(k) ≡ -m ; pop0(k - 1)`!
            if let Some(dv) = zv {
                if dv < 0 && w < 0 {
                    if let H10Wire::Bridge(m) = self.words[(-w) as usize] {
                        self.pol_bridge_cuts += 1;
                        let sh = self.mk_zero_shift(dv + 1);
                        let res = self.cat_rec(-m, sh, depth + 1);
                        self.cat_memo.insert((w, v), res);
                        return res;
                    }
                }
            }

            // Seam Peeling across `Cat` boundaries (strictly decreases syntax size!)
            if let Some((w1, w2)) = self.signed_cat_parts(w) {
                if self.can_pair_slice(w2, v) {
                    let mid = self.cat_rec(w2, v, depth + 1);
                    let res = self.cat_rec(w1, mid, depth + 1);
                    self.cat_memo.insert((w, v), res);
                    return res;
                }
                if let Some((v1, v2)) = self.signed_cat_parts(v) {
                    if self.can_pair_slice(w2, v1) {
                        let mid = self.cat_rec(w2, v1, depth + 1);
                        let rhs = self.cat_rec(mid, v2, depth + 1);
                        let res = self.cat_rec(w1, rhs, depth + 1);
                        self.cat_memo.insert((w, v), res);
                        return res;
                    }
                }
            } else if let Some((v1, v2)) = self.signed_cat_parts(v) {
                if self.can_pair_slice(w, v1) {
                    let lhs = self.cat_rec(w, v1, depth + 1);
                    let res = self.cat_rec(lhs, v2, depth + 1);
                    self.cat_memo.insert((w, v), res);
                    return res;
                }
            }
        }

        let id = self.make(H10Wire::Cat(w, v));
        self.cat_memo.insert((w, v), id);
        id
    }

    #[inline]
    fn shift(&mut self, k: u32) -> i32 {
        if k == 0 {
            0
        } else if k == 1 {
            -1
        } else if self.polarized_slicing {
            self.mk_zero_shift(k as i64)
        } else {
            self.make(H10Wire::Raise0(k))
        }
    }

    #[inline]
    fn new_node(&mut self, t: u8) -> i32 {
        let i = self.nid;
        self.nid += 1;
        self.nodes.insert(i, t);
        i
    }

    fn link(&mut self, a: (i32, u8), b: (i32, u8), w: i32) {
        if a == b {
            return;
        }
        self.mate.insert(a, (b, w));
        self.mate.insert(b, (a, -w));
        if a.1 == 0 && b.1 == 0 && a.0 >= 0 && b.0 >= 0 {
            let (mut i, mut j) = (a.0, b.0);
            if !is_pos_principal(self.nodes[&i]) {
                std::mem::swap(&mut i, &mut j);
            }
            self.todo.push_back((i, j));
        }
    }

    fn splice(&mut self, arcs: Vec<((i32, u8), (i32, u8), i32)>, compile_mode: bool) {
        let mut adj: HashMap<(i32, u8), Vec<((i32, u8), i32)>> =
            HashMap::with_capacity(arcs.len() * 2);
        let mut real_keys: Vec<(i32, u8)> = Vec::new();
        for (a, b, w) in arcs {
            if !compile_mode && a.0 >= -1 && b.0 >= -1 {
                self.link(a, b, w);
                continue;
            }
            if !adj.contains_key(&a) && a.0 >= -1 {
                real_keys.push(a);
            }
            if !adj.contains_key(&b) && b.0 >= -1 {
                real_keys.push(b);
            }
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, -w));
        }
        for a in real_keys {
            if self.mate.contains_key(&a) {
                continue;
            }
            let mut prev = a;
            let (mut cur, mut w) = adj[&a][0];
            while cur.0 < -1 {
                let nb = &adj[&cur];
                let (dest, v) = if nb[0].0 == prev { nb[1] } else { nb[0] };
                prev = cur;
                cur = dest;
                w = self.cat(w, v);
            }
            self.link(a, cur, w);
        }
    }

    fn compile(&mut self, arena: &TermArena, root: TermId) {
        let mut arcs: Vec<((i32, u8), (i32, u8), i32)> = Vec::new();
        let mut fresh = -2i32;
        fn go(
            net: &mut H10OpNet,
            arena: &TermArena,
            tid: TermId,
            arcs: &mut Vec<((i32, u8), (i32, u8), i32)>,
            fresh: &mut i32,
        ) -> ((i32, u8), Vec<(u32, ((i32, u8), u32))>) {
            match arena.get(tid) {
                TermNode::Var(u) => {
                    let f = *fresh;
                    *fresh -= 1;
                    ((f, 0), vec![(u, ((f, 0), 0))])
                }
                TermNode::Lam(b) => {
                    let (body, mut vs) = go(net, arena, b, arcs, fresh);
                    let i = net.new_node(b'L');
                    arcs.push(((i, 2), body, 0));
                    let (port, k) = if let Some(pos) = vs.iter().position(|&(var, _)| var == 0) {
                        vs.remove(pos).1
                    } else {
                        let e = net.new_node(b'-');
                        ((e, 0), 0)
                    };
                    let sh = net.shift(k);
                    arcs.push(((i, 1), port, sh));
                    let nvs = vs
                        .into_iter()
                        .map(|(j, (p, h))| (j - 1, (p, h + 1)))
                        .collect();
                    ((i, 0), nvs)
                }
                TermNode::App(f, a) => {
                    let (fn_p, vf) = go(net, arena, f, arcs, fresh);
                    let (arg_p, va) = go(net, arena, a, arcs, fresh);
                    let i = net.new_node(b'A');
                    arcs.push(((i, 0), fn_p, 0));
                    arcs.push(((i, 1), arg_p, 0));
                    let mut vs: Vec<(u32, ((i32, u8), u32))> =
                        Vec::with_capacity(vf.len() + va.len());
                    for &(k, q) in &vf {
                        if !va.iter().any(|&(vk, _)| vk == k) {
                            vs.push((k, q));
                        }
                    }
                    for &(j, (p, k)) in &va {
                        if let Some(&(_, (q, h))) = vf.iter().find(|&&(fk, _)| fk == j) {
                            let d = net.new_node(b'N');
                            let sh = net.shift(h);
                            let sk = net.shift(k);
                            arcs.push(((d, 1), q, sh));
                            arcs.push(((d, 2), p, sk));
                            vs.push((j, ((d, 0), 0)));
                        } else {
                            vs.push((j, (p, k)));
                        }
                    }
                    ((i, 2), vs)
                }
            }
        }
        let (root_p, fv) = go(self, arena, root, &mut arcs, &mut fresh);
        debug_assert!(fv.is_empty());
        let d = self.new_node(b'K');
        arcs.push(((-1, 0), (d, 1), 0));
        arcs.push(((d, 0), root_p, 0));
        self.splice(arcs, true);
    }

    fn move_fan(
        &mut self,
        x: &FanState,
        word: i32,
        st_idx: u32,
        mark: bool,
        other: Option<&FanState>,
        slot: u8,
        empty_memo: Option<&HashMap<i32, Option<u32>>>,
    ) -> FanState {
        let mut cuts = Vec::with_capacity(x.cuts.len() + if mark { 1 } else { 0 });
        for &v in &x.cuts {
            if self.polarized_slicing {
                // Rule P4: Any cut already proven `v([]) == None` is permanently dead!
                if let Some(em) = empty_memo {
                    if matches!(em.get(&v), Some(None)) {
                        self.pol_dead_cuts_pruned += 1;
                        continue;
                    }
                }
            }
            let nw = self.cat(v, word);
            if self.polarized_slicing {
                // Check static immediate pop-on-empty (`nw == pop0(k)`)!
                if let Some(d) = self.as_zero_shift(nw) {
                    if d < 0 {
                        self.pol_dead_cuts_pruned += 1;
                        continue;
                    }
                }
                if cuts.contains(&nw) {
                    self.pol_dead_cuts_pruned += 1;
                    continue;
                }
            }
            cuts.push(nw);
        }
        let mut birth = x.birth;
        if mark {
            if !self.polarized_slicing || !cuts.contains(&0) {
                cuts.push(0);
            } else {
                self.pol_dead_cuts_pruned += 1;
            }
            if birth.is_none() {
                birth = Some(st_idx);
            }
        }
        if cuts.len() > self.max_cuts_live {
            self.max_cuts_live = cuts.len();
        }
        let mut rec_head = x.rec_head;
        if let (Some(ob), Some(_)) = (other.and_then(|o| o.birth), birth) {
            rec_head = self.screen_arena.push(rec_head, ob, slot);
        }
        let full = self.cat(x.full, word);
        FanState {
            cuts,
            birth,
            rec_head,
            full,
        }
    }

    fn pop_next_redex(&mut self) -> Option<(i32, i32)> {
        if self.todo.is_empty() {
            return None;
        }
        match self.sched {
            H10Sched::Fifo => self.todo.pop_front(),
            H10Sched::Lifo => self.todo.pop_back(),
            H10Sched::Outer => {
                let mut bi = 0;
                let mut bv = i32::MAX;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let v = i.min(j);
                    if v < bv {
                        bv = v;
                        bi = idx;
                    }
                }
                self.todo.remove(bi)
            }
            H10Sched::SeDpn => {
                let mut bi = 0;
                let mut bt = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let a = self.nodes[&i];
                    let b = self.nodes[&j];
                    let t = if a == b'+' || b == b'-' || (a == b'H' && b == b'K') {
                        0
                    } else if a == b'L' && b == b'A' {
                        1
                    } else if a == b'H' || b == b'K' {
                        2
                    } else if a == b'P' && b == b'A' {
                        3
                    } else if a == b'L' && b == b'N' {
                        4
                    } else {
                        5
                    };
                    if t < bt {
                        bt = t;
                        bi = idx;
                        if t == 0 {
                            break;
                        }
                    }
                }
                self.todo.remove(bi)
            }
        }
    }

    /// Execute one non-PN or post-decision PN rewrite step cleanly (zero leaks: every removed node
    /// frees all its ports & fan_state).
    fn fire_step(
        &mut self,
        i: i32,
        j: i32,
        a: u8,
        b: u8,
        w: i32,
        fp: Option<FanState>,
        fq: Option<FanState>,
        sgn: i8,
        empty_memo: Option<&HashMap<i32, Option<u32>>>,
    ) {
        let is_pn = a == b'P' && b == b'N';
        let is_la = a == b'L' && b == b'A';
        let mut arcs = Vec::with_capacity(12);
        let aux = |x: i32, k: u8| (-x - 2, k);
        for &(x, t) in &[(i, a), (j, b)] {
            for k in 1..=(aux_pol(t).len() as u8) {
                if let Some(((y, h), v)) = self.mate.remove(&(x, k)) {
                    self.mate.remove(&(y, h));
                    let dst = if y == i || y == j { aux(y, h) } else { (y, h) };
                    arcs.push((aux(x, k), dst, v));
                }
            }
        }
        let l = [aux(i, 1), aux(i, 2)];
        let r = [aux(j, 1), aux(j, 2)];
        let st_u32 = self.steps as u32;

        if a == b'+' || b == b'-' {
            let (ends, t) = if a == b'+' { (r, b) } else { (l, a) };
            for (idx, &pol) in aux_pol(t).iter().enumerate() {
                let nn = self.new_node(pol);
                arcs.push((ends[idx], (nn, 0), 0));
            }
        } else if is_la || (a, b) == (b'H', b'K') || (is_pn && sgn == 0) {
            let v = if is_la {
                self.make_bridge(w)
            } else {
                w
            };
            for t in 0..aux_pol(a).len() {
                arcs.push((l[t], r[t], v));
            }
        } else if (a, b) == (b'L', b'K') {
            let h = self.new_node(b'L');
            let x = self.new_node(b'H');
            let y = self.new_node(b'K');
            arcs.push(((h, 0), r[0], w));
            arcs.push((l[0], (x, 0), 0));
            arcs.push((l[1], (y, 0), 0));
            arcs.push(((x, 1), (h, 1), 0));
            arcs.push(((y, 1), (h, 2), 0));
        } else if a == b'H' {
            let h = self.new_node(b);
            if let Some(st_q) = fq {
                self.fan_states.insert(h, st_q);
            }
            arcs.push((l[0], (h, 0), w));
            for (k, &pol) in aux_pol(b).iter().enumerate() {
                let v = self.new_node(if pol == b'+' { b'H' } else { b'K' });
                arcs.push(((v, 0), r[k], 0));
                arcs.push(((h, (k + 1) as u8), (v, 1), 0));
            }
        } else if (a, b) == (b'P', b'K') {
            let h = self.new_node(b'K');
            let g = self.new_node(b'K');
            let v = self.new_node(b'P');
            if let Some(st_p) = fp {
                self.fan_states.insert(v, st_p);
            }
            arcs.push((l[0], (h, 0), 0));
            arcs.push((l[1], (g, 0), 0));
            arcs.push(((v, 0), r[0], w));
            arcs.push(((h, 1), (v, 1), 0));
            arcs.push(((g, 1), (v, 2), 0));
        } else if is_pn {
            let cs = [self.new_node(b'N'), self.new_node(b'N')];
            let fs = [self.new_node(b'P'), self.new_node(b'P')];
            let st_p = fp.as_ref().unwrap();
            let st_q = fq.as_ref().unwrap();
            for k in 0..2 {
                let sq_m =
                    self.move_fan(st_q, -w, st_u32, false, Some(st_p), k as u8, empty_memo);
                let sp_m =
                    self.move_fan(st_p, w, st_u32, false, Some(st_q), k as u8, empty_memo);
                self.fan_states.insert(cs[k], sq_m);
                self.fan_states.insert(fs[k], sp_m);
                arcs.push((l[k], (cs[k], 0), 0));
                arcs.push(((fs[k], 0), r[k], 0));
            }
            for k in 0..2 {
                for t in 0..2 {
                    arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w));
                }
            }
        } else if (a, b) == (b'P', b'A') {
            let cs = [self.new_node(b'A'), self.new_node(b'A')];
            let fs = [self.new_node(b'N'), self.new_node(b'P')];
            let st_p = fp.as_ref().unwrap();
            let sp_m = self.move_fan(st_p, w, st_u32, false, None, 0, empty_memo);
            self.fan_states.insert(fs[0], sp_m.clone());
            self.fan_states.insert(fs[1], sp_m);
            for k in 0..2 {
                arcs.push((l[k], (cs[k], 0), w));
                arcs.push(((fs[k], 0), r[k], 0));
            }
            for k in 0..2 {
                for t in 0..2 {
                    arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0));
                }
            }
        } else if (a, b) == (b'L', b'N') {
            let cs = [self.new_node(b'L'), self.new_node(b'L')];
            let fs = [self.new_node(b'P'), self.new_node(b'N')];
            let st_q = fq.as_ref().unwrap();
            let ln_w = self.cat(-w, -1);
            let sq_m = self.move_fan(st_q, ln_w, st_u32, true, None, 0, empty_memo);
            self.fan_states.insert(fs[0], sq_m.clone());
            self.fan_states.insert(fs[1], sq_m);
            for k in 0..2 {
                arcs.push(((cs[k], 0), r[k], w));
                arcs.push((l[k], (fs[k], 0), 0));
                for t in 0..2 {
                    arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0));
                }
            }
        }
        self.splice(arcs, false);
        self.steps += 1;
    }

    /// Audit that no orphan `fan_states` or dangling `mate` entries exist (`0` leaks).
    fn leak_count(&self) -> u64 {
        let mut leaks = 0u64;
        for &fid in self.fan_states.keys() {
            if !self.nodes.contains_key(&fid) {
                leaks += 1;
            }
        }
        for (&(nid, _), _) in &self.mate {
            if nid >= 0 && !self.nodes.contains_key(&nid) {
                leaks += 1;
            }
        }
        leaks
    }
}

// =============================================================================
// 5. CLOSED-UTLC DRIVER WITH LOCKSTEP INDEPENDENT FLAT `eval_bstack_flat` ORACLE
// =============================================================================

#[derive(Clone, Debug)]
pub struct H10RunResult {
    pub name: String,
    pub sched: &'static str,
    pub mode: &'static str,
    pub coalesce_underflow: bool,
    pub polarized_slicing: bool,
    pub ast_size: usize,
    pub d_max: usize,
    pub u: usize,
    pub halted: bool,
    pub pn: usize,
    pub ann: usize,
    pub comm: usize,
    pub pn_hash: u64,
    pub words_total: usize,
    pub words_cached: usize,
    pub total_clauses: usize,
    pub clauses_per_word: f64,
    pub max_clauses_per_word: usize,
    pub rope_nodes: usize,
    pub max_rope_height: u16,
    pub max_rope_runs: u64,
    pub exact_eq_memo_size: usize,
    pub max_cuts: usize,
    pub ops: u64,
    pub ops_per_u: f64,
    pub max_1q_ops: u64,
    pub unresolved_max_1q: u64,
    pub unresolved_ops: u64,
    pub cache_hits: u64,
    pub cache_misses: u64,
    pub coalesced_merges: u64,
    pub trace_backprop_coalesces: u64,
    pub pol_bridge_cuts: u64,
    pub pol_bridge_collapses: u64,
    pub pol_inv_cancels: u64,
    pub pol_zero_fusions: u64,
    pub pol_dead_cuts_pruned: u64,
    pub pol_empty_memo_hits: u64,
    pub pol_sig_rejects: u64,
    pub pol_tail_slices: u64,
    pub screen_arena_nodes: usize,
    pub screen_passive: u64,
    pub screen_distinct: u64,
    pub screen_nopair: u64,
    pub screen_unresolved: u64,
    pub screen_violations: u64,
    pub flat_steps_checked: usize,
    pub flat_pns_checked: usize,
    pub flat_mismatches: u64,
    pub leaks: u64,
    pub aborted: bool,
    pub wall_ms: f64,
}

/// Run Highway #10+ on any closed UTLC `TermId`, with optional lockstep zero-trust flat
/// `eval_bstack_flat` verification over an independent un-sliced `H10OpNet` for `flat_verify_steps`.
pub fn run_highway10_utlc_case(
    name: &str,
    arena: &TermArena,
    root: TermId,
    sched: H10Sched,
    max_steps: usize,
    cfg: H10Config,
) -> H10RunResult {
    let t0 = Instant::now();
    let mut eng = Highway10Engine::new(cfg.op_cap, cfg.coalesce_underflow, cfg.polarized_slicing);
    let mut net = H10OpNet::new(arena, root, sched, cfg.polarized_slicing);
    let mut flat_net = if cfg.flat_verify_steps > 0 {
        Some(H10OpNet::new(arena, root, sched, false))
    } else {
        None
    };

    let mut max_1q_obs = 0u64;
    let mut flat_steps_checked = 0usize;
    let mut flat_pns_checked = 0usize;
    let mut flat_mismatches = 0u64;
    let mut halted = false;

    while net.steps < max_steps && !eng.rs.aborted {
        let Some((i, j)) = net.pop_next_redex() else {
            halted = true;
            break;
        };
        let a = net.nodes.remove(&i).unwrap();
        let b = net.nodes.remove(&j).unwrap();
        let fp = net.fan_states.remove(&i);
        let fq = net.fan_states.remove(&j);
        let (_, w) = net.mate.remove(&(i, 0)).unwrap();
        net.mate.remove(&(j, 0));

        let mut sgn: i8 = 0;
        let is_pn = a == b'P' && b == b'N';

        if is_pn {
            net.pn_steps += 1;
            let st_p = fp.as_ref().unwrap();
            let st_q = fq.as_ref().unwrap();
            let stag =
                net.screen_arena
                    .classify(st_p.birth, st_p.rec_head, st_q.birth, st_q.rec_head);
            net.screen_counts[stag as usize] += 1;

            let o0 = eng.rs.ops;
            match cfg.mode {
                H10Mode::ScreenFast => {
                    if stag == 0 {
                        sgn = 1;
                    } else if stag == 2 {
                        sgn = 0;
                    } else if stag == 1 {
                        let mut pos = false;
                        for &cut_a in &st_p.cuts {
                            let r1 = eng.eval_word_empty(&net.words, cut_a);
                            let r2 = eng.eval_word(&net.words, w, r1);
                            let ok = eng.eval_survives(&net.words, &net.wire_tot, &net.wire_sig, -st_q.full, r2);
                            if eng.rs.aborted {
                                break;
                            }
                            if ok {
                                pos = true;
                                break;
                            }
                        }
                        sgn = if pos { 1 } else { -1 };
                    } else {
                        let mut pos = false;
                        for &cut_a in &st_p.cuts {
                            let r1 = eng.eval_word_empty(&net.words, cut_a);
                            let r2 = eng.eval_word(&net.words, w, r1);
                            let ok = eng.eval_survives(&net.words, &net.wire_tot, &net.wire_sig, -st_q.full, r2);
                            if eng.rs.aborted {
                                break;
                            }
                            if ok {
                                pos = true;
                                break;
                            }
                        }
                        if !eng.rs.aborted {
                            if pos {
                                sgn = 1;
                            } else {
                                let mut neg = false;
                                for &cut_b in &st_q.cuts {
                                    let r1 = eng.eval_word_empty(&net.words, cut_b);
                                    let r2 = eng.eval_word(&net.words, -w, r1);
                                    let ok = eng.eval_survives(&net.words, &net.wire_tot, &net.wire_sig, -st_p.full, r2);
                                    if eng.rs.aborted {
                                        break;
                                    }
                                    if ok {
                                        neg = true;
                                        break;
                                    }
                                }
                                sgn = if neg { -1 } else { 0 };
                            }
                        }
                    }
                }
                H10Mode::FullAudit => {
                    let mut pos = false;
                    for &cut_a in &st_p.cuts {
                        let r1 = eng.eval_word_empty(&net.words, cut_a);
                        let r2 = eng.eval_word(&net.words, w, r1);
                        let ok = eng.eval_survives(&net.words, &net.wire_tot, &net.wire_sig, -st_q.full, r2);
                        if eng.rs.aborted {
                            break;
                        }
                        if ok {
                            pos = true;
                            break;
                        }
                    }
                    let mut neg = false;
                    if !eng.rs.aborted {
                        for &cut_b in &st_q.cuts {
                            let r1 = eng.eval_word_empty(&net.words, cut_b);
                            let r2 = eng.eval_word(&net.words, -w, r1);
                            let ok = eng.eval_survives(&net.words, &net.wire_tot, &net.wire_sig, -st_p.full, r2);
                            if eng.rs.aborted {
                                break;
                            }
                            if ok {
                                neg = true;
                                break;
                            }
                        }
                    }
                    if !eng.rs.aborted {
                        if pos && neg {
                            net.screen_violations += 1;
                            flat_mismatches += 1;
                        }
                        sgn = (pos as i8) - (neg as i8);
                        if (stag == 0 && sgn != 1)
                            || (stag == 2 && sgn != 0)
                            || (stag == 1 && sgn == 0)
                        {
                            net.screen_violations += 1;
                        }
                    }
                }
            }

            if eng.rs.aborted {
                break;
            }
            let qops = eng.rs.ops - o0;
            if qops > max_1q_obs {
                max_1q_obs = qops;
            }
            if stag == 3 {
                net.unresolved_ops += qops;
                if qops > net.unresolved_max_1q {
                    net.unresolved_max_1q = qops;
                }
            }
            net.pn_hash ^= (sgn + 2) as u64;
            net.pn_hash = net.pn_hash.wrapping_mul(0x100000001b3);
            if sgn != 0 {
                net.comm_hits += 1;
            }
        }

        // Independent lockstep flat concrete `Vec<u8>` oracle verification (un-sliced OpNet!)
        if let Some(ref mut fnet) = flat_net {
            if flat_steps_checked < cfg.flat_verify_steps {
                let fpair = fnet.pop_next_redex();
                if fpair != Some((i, j)) {
                    flat_mismatches += 1;
                } else {
                    let fa = fnet.nodes.remove(&i).unwrap();
                    let fb = fnet.nodes.remove(&j).unwrap();
                    let ffp = fnet.fan_states.remove(&i);
                    let ffq = fnet.fan_states.remove(&j);
                    let (_, fw) = fnet.mate.remove(&(i, 0)).unwrap();
                    fnet.mate.remove(&(j, 0));
                    let mut fsgn: i8 = 0;
                    if fa == b'P' && fb == b'N' {
                        flat_pns_checked += 1;
                        let sp = ffp.as_ref().unwrap();
                        let sq = ffq.as_ref().unwrap();
                        let mut fpos = false;
                        for &ca in &sp.cuts {
                            if let Some(r1) = eval_bstack_flat(&fnet.words, ca, &[], 0) {
                                if let Some(r2) = eval_bstack_flat(&fnet.words, fw, &r1, 0) {
                                    if eval_bstack_flat(&fnet.words, -sq.full, &r2, 0).is_some() {
                                        fpos = true;
                                        break;
                                    }
                                }
                            }
                        }
                        let mut fneg = false;
                        for &cb in &sq.cuts {
                            if let Some(r1) = eval_bstack_flat(&fnet.words, cb, &[], 0) {
                                if let Some(r2) = eval_bstack_flat(&fnet.words, -fw, &r1, 0) {
                                    if eval_bstack_flat(&fnet.words, -sp.full, &r2, 0).is_some() {
                                        fneg = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if fpos && fneg {
                            flat_mismatches += 1;
                        }
                        fsgn = (fpos as i8) - (fneg as i8);
                        if fsgn != sgn {
                            flat_mismatches += 1;
                        }
                    }
                    fnet.fire_step(i, j, fa, fb, fw, ffp, ffq, fsgn, None);
                    flat_steps_checked += 1;
                }
            }
        }

        net.fire_step(i, j, a, b, w, fp, fq, sgn, Some(&eng.empty_eval_memo));
    }

    let words_cached = eng.words_cached();
    let cpw = (eng.total_clauses as f64) / (words_cached.max(1) as f64);
    let ops_per_u = (eng.rs.ops as f64) / (net.steps.max(1) as f64);
    let leaks = net.leak_count();

    H10RunResult {
        name: name.to_string(),
        sched: sched.name(),
        mode: cfg.mode.name(),
        coalesce_underflow: cfg.coalesce_underflow,
        polarized_slicing: cfg.polarized_slicing,
        ast_size: arena.ast_size(root),
        d_max: net.d_max,
        u: net.steps,
        halted,
        pn: net.pn_steps,
        ann: net.pn_steps - net.comm_hits,
        comm: net.comm_hits,
        pn_hash: net.pn_hash,
        words_total: net.words.len(),
        words_cached,
        total_clauses: eng.total_clauses,
        clauses_per_word: cpw,
        max_clauses_per_word: eng.max_clauses_per_word,
        rope_nodes: eng.rs.nodes.len(),
        max_rope_height: eng.rs.max_height,
        max_rope_runs: eng.rs.max_runs,
        exact_eq_memo_size: eng.rs.exact_eq_cache.len(),
        max_cuts: net.max_cuts_live,
        ops: eng.rs.ops,
        ops_per_u,
        max_1q_ops: max_1q_obs,
        unresolved_max_1q: net.unresolved_max_1q,
        unresolved_ops: net.unresolved_ops,
        cache_hits: eng.cache_hits,
        cache_misses: eng.cache_misses,
        coalesced_merges: eng.coalesced_merges,
        trace_backprop_coalesces: eng.trace_backprop_coalesces,
        pol_bridge_cuts: net.pol_bridge_cuts,
        pol_bridge_collapses: net.pol_bridge_collapses,
        pol_inv_cancels: net.pol_inv_cancels,
        pol_zero_fusions: net.pol_zero_fusions,
        pol_dead_cuts_pruned: net.pol_dead_cuts_pruned,
        pol_empty_memo_hits: eng.empty_memo_hits,
        pol_sig_rejects: eng.pol_sig_rejects,
        pol_tail_slices: eng.pol_tail_slices,
        screen_arena_nodes: net.screen_arena.node_count(),
        screen_passive: net.screen_counts[0],
        screen_distinct: net.screen_counts[1],
        screen_nopair: net.screen_counts[2],
        screen_unresolved: net.screen_counts[3],
        screen_violations: net.screen_violations,
        flat_steps_checked,
        flat_pns_checked,
        flat_mismatches,
        leaks,
        aborted: eng.rs.aborted,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

// =============================================================================
// 6. SYMBOLIC SUITE A (`fi4733(k=1..50)` — `2^{51}` ALTERNATING RUNS) &
//    SYMBOLIC SUITE B (`dChainWord(k=1..30)` — UNDERFLOW COALESCING SEPARATION)
// =============================================================================

#[derive(Clone, Debug)]
pub struct Fi4733BenchRow {
    pub k: u32,
    pub total_runs: u64,
    pub total_bits: u128,
    pub wire_gates: usize,
    pub slp_rope_nodes: usize,
    pub slp_rope_height: u16,
    pub clauses_total: usize,
    pub max_clauses_per_word: usize,
    pub ops_h10: u64,
    pub roundtrip_ok: bool,
    pub bit_probes_ok: bool,
    pub flat_runs_checked: Option<usize>,
    pub flat_parity_ok: Option<bool>,
    pub mismatches: u64,
    pub wall_ms: f64,
}

/// Build `Fi4733Word(k)` (`O(k)` `H10Wire` gates producing `((0,5), (1,2))^{2^k}` onto `[]`!)
/// and evaluate BOTH forward `+Fi4733Word(k)([]) == fi4733Rope(k)` AND inverse
/// `-Fi4733Word(k)(fi4733Rope(k)) == []` via `Highway10Engine`, plus `O(height)` `bit_at`
/// probes and exact flat `Vec<u8>` / flat RLE verification for `k <= 8`!
pub fn run_symbolic_fi4733(k: u32, check_flat: bool) -> Fi4733BenchRow {
    let t0 = Instant::now();
    let mut words = vec![H10Wire::Id, H10Wire::X];
    let r6 = words.len() as i32;
    words.push(H10Wire::Raise0(6));
    let b6 = words.len() as i32;
    words.push(H10Wire::Bridge(r6));
    let r5 = words.len() as i32;
    words.push(H10Wire::Raise0(5));
    let one2 = words.len() as i32;
    words.push(H10Wire::Cat(-b6, -b6));
    let mut cur_w = words.len() as i32;
    words.push(H10Wire::Cat(one2, r5));
    for _ in 0..k {
        let next_w = words.len() as i32;
        words.push(H10Wire::Cat(cur_w, cur_w));
        cur_w = next_w;
    }

    let mut eng = Highway10Engine::new(500_000, true, true);
    let mut mismatches = 0u64;

    // 1. Direct `SLPRope` reference `dagFi4733(k)` (`k + 4` nodes!)
    let z5 = eng.rs.mk_run(0, 5);
    let o2 = eng.rs.mk_run(1, 2);
    let period = eng.rs.concat(z5, o2);
    let expected_rope = eng.rs.pow2(period, k);
    let expected_bits = 7u128 << k;
    let expected_runs = 2u64 << k;

    // 2. Forward & inverse `Highway10Engine` `SpineClause` execution on `Fi4733Word(k)`
    let fwd = eng.eval_word(&words, cur_w, Some(0));
    let fwd_ok = match fwd {
        Some(r) => {
            eng.rs.len(r) == expected_bits
                && eng.rs.runs(r) == expected_runs
                && eng.rs.eq_rope(r, expected_rope)
        }
        None => false,
    };
    let inv = eng.eval_word(&words, -cur_w, fwd);
    let inv_ok = inv == Some(0);
    let roundtrip_ok = fwd_ok && inv_ok && !eng.rs.aborted;
    if !roundtrip_ok {
        mismatches += 1;
    }

    // 3. `O(height)` random-access `bit_at` probes (matching Track 72E1 Lean `witness_7` indices!)
    let mut bit_probes_ok = true;
    if let Some(r) = fwd {
        let half = 7u128 << k.saturating_sub(1);
        let probes: &[(u128, Option<u8>)] = &[
            (0, Some(0)),
            (4, Some(0)),
            (5, Some(1)),
            (6, Some(1)),
            (half + 5, Some(1)),
            (expected_bits - 1, Some(1)),
            (expected_bits, None),
        ];
        for &(pos, want) in probes {
            if eng.rs.bit_at(r, pos) != want {
                bit_probes_ok = false;
                mismatches += 1;
            }
        }
    } else {
        bit_probes_ok = false;
    }

    // 4. Exact flat `Vec<u8>` & flat RLE parity for `k <= 8`
    let (flat_runs_checked, flat_parity_ok) = if check_flat && k <= 8 {
        let flat_fwd = eval_bstack_flat(&words, cur_w, &[], 0);
        let flat_inv = flat_fwd
            .as_deref()
            .and_then(|bits| eval_bstack_flat(&words, -cur_w, bits, 0));
        let ok = match (fwd, flat_fwd, flat_inv) {
            (Some(r), Some(fb), Some(fi)) => {
                let rope_bits = eng.rs.to_flat_bits(r, fb.len() + 1);
                let flat_rle = eng.rs.to_flat_rle(r);
                let rle_ok = flat_rle.len() == (expected_runs as usize)
                    && flat_rle
                        .iter()
                        .enumerate()
                        .all(|(idx, &(b, c))| if idx % 2 == 0 { b == 0 && c == 5 } else { b == 1 && c == 2 });
                rope_bits == fb && fi.is_empty() && rle_ok
            }
            _ => false,
        };
        if !ok {
            mismatches += 1;
        }
        (Some(expected_runs as usize), Some(ok))
    } else {
        (None, None)
    };

    Fi4733BenchRow {
        k,
        total_runs: expected_runs,
        total_bits: expected_bits,
        wire_gates: words.len(),
        slp_rope_nodes: eng.rs.nodes.len(),
        slp_rope_height: eng.rs.max_height,
        clauses_total: eng.total_clauses,
        max_clauses_per_word: eng.max_clauses_per_word,
        ops_h10: eng.rs.ops,
        roundtrip_ok,
        bit_probes_ok,
        flat_runs_checked,
        flat_parity_ok,
        mismatches,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

#[derive(Clone, Debug)]
pub struct DChainBenchRow {
    pub k: u32,
    pub queries_tested: usize,
    pub uncoalesced_clauses: usize,
    pub coalesced_clauses: usize,
    pub theoretical_cap_k_plus_1: usize,
    pub coalesced_merges: u64,
    pub ops_uncoalesced: u64,
    pub ops_coalesced: u64,
    pub flat_parity_ok: Option<bool>,
    pub mismatches: u64,
    pub wall_ms: f64,
}

/// Build Lean Track `72E1` §5B's exact Level-2-safe `dChainWord(k) = D_1 ; ... ; D_k`
/// (`D_j = (-B(pow2_negX j)) ; raise0 1 ; (+B(pow2_negX j))`, where `pow2_negX j` is
/// `Cat`-doubled `-X` so `-pow2_negX j` pops `2^j` zeros via `X` chains!) and directly contrast
/// uncoalesced `H10` (`2^k - (k - 2)` fragmented shards!) vs underflow-coalesced `H10+`
/// (`<= k + 1` coalesced clauses!), with exact `eval_bstack_flat` verification for `k <= 8`!
pub fn run_symbolic_dchain(k: u32, check_flat: bool) -> DChainBenchRow {
    let t0 = Instant::now();
    let mut words = vec![H10Wire::Id, H10Wire::X];
    // Shared `Cat`-doubled `-X` tower: `pow2_push0[j]` pushes `2^j` zeros (`-pow2_push0[j]` pops `2^j` zeros via `X`!)
    let mut pow2_push0: Vec<i32> = Vec::with_capacity((k as usize) + 1);
    pow2_push0.push(-1); // 2^0 = 1 zero push (`-X`)
    for j in 1..=k {
        let prev = pow2_push0[(j - 1) as usize];
        let cur = words.len() as i32;
        words.push(H10Wire::Cat(prev, prev));
        pow2_push0.push(cur);
    }
    let mut cur_w = 0i32;
    for j in 1..=k {
        let r = pow2_push0[j as usize];
        let b = words.len() as i32;
        words.push(H10Wire::Bridge(r));
        let step1 = words.len() as i32;
        words.push(H10Wire::Cat(-b, -1)); // (-B) ; raise0 1
        let stage = words.len() as i32;
        words.push(H10Wire::Cat(step1, b)); // (-B) ; raise0 1 ; (+B)
        cur_w = if cur_w == 0 {
            stage
        } else {
            let next_w = words.len() as i32;
            words.push(H10Wire::Cat(cur_w, stage));
            next_w
        };
    }

    // Build concrete test set of `0^t` inputs covering all thresholds `t_j = 2^j - (j - 1)`:
    // - For `k <= 8`: exhaustive `t = 0..=(2^k)` (demonstrating the exact `2^k - (k-2)` uncoalesced blowup!),
    // - For `k > 8`: dense sample around every threshold `t_j` (`[t_j - 4, t_j + 4]`) plus `[0, 64]`.
    let mut ts: Vec<u128> = Vec::new();
    if k <= 8 {
        for t in 0..=(1u128 << k) {
            ts.push(t);
        }
    } else {
        for t in 0..=64u128 {
            ts.push(t);
        }
        for j in 1..=k {
            let tj = (1u128 << j) - ((j - 1) as u128);
            for d in 0..=4u128 {
                if tj >= d {
                    ts.push(tj - d);
                }
                ts.push(tj + d);
            }
        }
        ts.sort_unstable();
        ts.dedup();
    }

    let mut eng_raw = Highway10Engine::new(2_000_000, false, false);
    let mut eng_coal = Highway10Engine::new(2_000_000, true, true);
    let mut mismatches = 0u64;
    let mut flat_ok = true;

    for &t in &ts {
        let xr = eng_raw.rs.mk_run(0, t);
        let xc = eng_coal.rs.mk_run(0, t);
        let out_r = eng_raw.eval_word(&words, cur_w, Some(xr));
        let out_c = eng_coal.eval_word(&words, cur_w, Some(xc));
        match (out_r, out_c) {
            (Some(rr), Some(rc)) => {
                if eng_raw.rs.len(rr) != eng_coal.rs.len(rc)
                    || eng_raw.rs.runs(rr) != eng_coal.rs.runs(rc)
                {
                    mismatches += 1;
                }
                if check_flat && k <= 8 {
                    let xflat = vec![0u8; t as usize];
                    let f = eval_bstack_flat(&words, cur_w, &xflat, 0);
                    let cb = eng_coal.rs.to_flat_bits(rc, (eng_coal.rs.len(rc) as usize) + 1);
                    if f.as_deref() != Some(cb.as_slice()) {
                        flat_ok = false;
                        mismatches += 1;
                    }
                }
            }
            (None, None) => {}
            _ => {
                mismatches += 1;
                flat_ok = false;
            }
        }
    }

    DChainBenchRow {
        k,
        queries_tested: ts.len(),
        uncoalesced_clauses: eng_raw.word_clause_count(cur_w),
        coalesced_clauses: eng_coal.word_clause_count(cur_w),
        theoretical_cap_k_plus_1: (k as usize) + 1,
        coalesced_merges: eng_coal.coalesced_merges,
        ops_uncoalesced: eng_raw.rs.ops,
        ops_coalesced: eng_coal.rs.ops,
        flat_parity_ok: if check_flat && k <= 8 {
            Some(flat_ok)
        } else {
            None
        },
        mismatches,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}
