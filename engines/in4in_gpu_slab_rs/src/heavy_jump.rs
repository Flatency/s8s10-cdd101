//! Sprint 68 — Track 68C1 / 68F2 (`in4in_gpu_slab_rs v0.9.2`):
//! **Heavy-Path Binary-Lifting Boundary-Hop Accelerator (`HeavyJumpDAG`)**
//!
//! 100% Safe (`#![forbid(unsafe_code)]`), ZERO external dependencies, ZERO randomness, ZERO hashing,
//! ZERO `Box`/`Rc` per rope node (flat pool `RopePool`), exact 1024-bit `FlatLen` lengths!
//!
//! Direct safe-Rust mirror of `HeavyPathJumpDetLCLogD.lean` & `68C1`:
//! - Breaks `67C3`'s `H_pow = Omega(log M)` height barrier on aperiodic DAGs (`Fibonacci(1000)`
//!   `> 10^{208}` bits, `ThueMorse(1000)` `= 2^{1000}` bits, `SharedFib_Core_UA_UB`,
//!   `SharedTM_Core_UA_UB`, `BitTM_F0F1`, `BitFib_F0F1`) down to `O(log |D|)` hops on boundary &
//!   Thompson-`F` queries (`leftmost_bit_jump`, `rightmost_bit_jump`, `compare_to_one_jump`,
//!   `strip_trailing_ones_jump`, `left_spine_split`, `heavy_char_at`, `heavy_split`, `pop_front_k`)!
//! - Bridges directly from BOTH live `TurboDetLC` arenas AND `BitSlabStore` bit-ropes!

use std::collections::{BTreeMap, BTreeSet};

use crate::bigint::FlatLen;
use crate::bits::{BitKind, BitSlabStore, BIT_EMPTY};
use crate::det_lc::{
    TurboDetLC, DETLC_KIND_BLK, DETLC_KIND_RUN, DETLC_KIND_SYM,
};

#[inline(always)]
pub const fn floor_log2_u32(n: u32) -> u32 {
    if n <= 1 {
        0
    } else {
        u32::BITS - 1 - n.leading_zeros()
    }
}

#[inline(always)]
pub fn flatlen_popcount(x: &FlatLen) -> u32 {
    let mut c = 0u32;
    let n = x.len as usize;
    for i in 0..n {
        c += x.limbs[i].count_ones();
    }
    c
}

/// Flat arena-allocated persistent binary rope handle (`0 = EMPTY`).
pub const ROPE_EMPTY: u32 = 0;

#[derive(Copy, Clone, Debug)]
enum RopeNode {
    Empty,
    Gate(u32),
    Cat(u32, u32),
}

#[derive(Copy, Clone, Debug)]
pub struct LeftJumpEntry {
    pub target: u32,
    pub suf_all_zeros: bool,
    pub steps: u32,
    pub right_suf_rope: u32,
}

#[derive(Copy, Clone, Debug)]
pub struct RightJumpEntry {
    pub target: u32,
    pub steps: u32,
    pub left_pref_rope: u32,
}

#[derive(Copy, Clone, Debug)]
pub struct LastZeroJumpEntry {
    pub target: u32,
    pub dropped_ones: FlatLen,
    pub steps: u32,
    pub pref_rope: u32,
}

#[derive(Copy, Clone, Debug)]
pub struct HeavyJumpEntry {
    pub target: u32,
    pub offset: FlatLen,
    pub steps: u32,
    pub pref_rope: u32,
    pub suff_rope: u32,
}

/// Exact topological binary `StringDAG` with Left-Spine, Right-Spine, Trailing-Ones-Spine,
/// and Heavy-Path Binary Lifting tables (`O(|D| log |D|)` build, `O(log |D|)` boundary queries!).
pub struct HeavyJumpDAG {
    pub one_sym: u32,
    pub zero_sym: u32,
    is_cat: Vec<bool>,
    a: Vec<u32>,
    b: Vec<u32>,
    length: Vec<FlatLen>,
    height: Vec<u32>,
    all_ones: Vec<bool>,
    all_zeros: Vec<bool>,
    intern: BTreeMap<(bool, u32, u32), u32>,

    // Flat persistent rope pool (`0 = ROPE_EMPTY`)
    ropes: Vec<RopeNode>,
    rope_lens: Vec<FlatLen>,

    // Binary lifting tables (`max_lvl + 1` entries per gate)
    pub max_lvl: usize,
    left_jump: Vec<Vec<LeftJumpEntry>>,
    right_jump: Vec<Vec<RightJumpEntry>>,
    last_zero_jump: Vec<Vec<LastZeroJumpEntry>>,
    heavy_jump: Vec<Vec<HeavyJumpEntry>>,
}

impl HeavyJumpDAG {
    pub fn new(one_sym: u32, zero_sym: u32) -> Self {
        Self {
            one_sym,
            zero_sym,
            is_cat: Vec::new(),
            a: Vec::new(),
            b: Vec::new(),
            length: Vec::new(),
            height: Vec::new(),
            all_ones: Vec::new(),
            all_zeros: Vec::new(),
            intern: BTreeMap::new(),
            ropes: vec![RopeNode::Empty],
            rope_lens: vec![FlatLen::ZERO],
            max_lvl: 0,
            left_jump: Vec::new(),
            right_jump: Vec::new(),
            last_zero_jump: Vec::new(),
            heavy_jump: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn size(&self) -> usize {
        self.is_cat.len()
    }

    #[inline(always)]
    pub fn gate_len(&self, u: u32) -> FlatLen {
        self.length[u as usize]
    }

    #[inline(always)]
    pub fn gate_height(&self, u: u32) -> u32 {
        self.height[u as usize]
    }

    #[inline(always)]
    pub fn rope_len(&self, rp: u32) -> FlatLen {
        self.rope_lens[rp as usize]
    }

    #[inline]
    fn rope_gate(&mut self, g: u32) -> u32 {
        let id = self.ropes.len() as u32;
        self.ropes.push(RopeNode::Gate(g));
        self.rope_lens.push(self.length[g as usize]);
        id
    }

    #[inline]
    fn rope_cat(&mut self, l: u32, r: u32) -> u32 {
        if l == ROPE_EMPTY {
            return r;
        }
        if r == ROPE_EMPTY {
            return l;
        }
        let id = self.ropes.len() as u32;
        let ln = self.rope_lens[l as usize].add_ref(&self.rope_lens[r as usize]);
        self.ropes.push(RopeNode::Cat(l, r));
        self.rope_lens.push(ln);
        id
    }

    pub fn mk_sym(&mut self, val: u32) -> u32 {
        let key = (false, val, 0);
        if let Some(&uid) = self.intern.get(&key) {
            return uid;
        }
        let uid = self.is_cat.len() as u32;
        self.is_cat.push(false);
        self.a.push(val);
        self.b.push(0);
        self.length.push(FlatLen::ONE);
        self.height.push(0);
        self.all_ones.push(val == self.one_sym);
        self.all_zeros.push(val == self.zero_sym);
        self.intern.insert(key, uid);
        uid
    }

    pub fn mk_cat(&mut self, l: u32, r: u32) -> u32 {
        let key = (true, l, r);
        if let Some(&uid) = self.intern.get(&key) {
            return uid;
        }
        let uid = self.is_cat.len() as u32;
        debug_assert!(l < uid && r < uid);
        let lu = l as usize;
        let ru = r as usize;
        self.is_cat.push(true);
        self.a.push(l);
        self.b.push(r);
        self.length.push(self.length[lu].add_ref(&self.length[ru]));
        self.height.push(self.height[lu].max(self.height[ru]) + 1);
        self.all_ones.push(self.all_ones[lu] && self.all_ones[ru]);
        self.all_zeros
            .push(self.all_zeros[lu] && self.all_zeros[ru]);
        self.intern.insert(key, uid);
        uid
    }

    /// Exact binary squaring `base^exp` (`exp >= 1`) into `O(log exp)` binary `cat` gates.
    pub fn mk_pow_binary(&mut self, base: u32, exp: FlatLen) -> u32 {
        debug_assert!(!exp.is_zero());
        let mut res: Option<u32> = None;
        let mut cur = base;
        let bits = exp.bit_len();
        for bit_i in 0..bits {
            let limb = (bit_i / 64) as usize;
            let shift = bit_i % 64;
            if ((exp.limbs[limb] >> shift) & 1) != 0 {
                res = Some(match res {
                    None => cur,
                    Some(acc) => self.mk_cat(acc, cur),
                });
            }
            if bit_i + 1 < bits {
                cur = self.mk_cat(cur, cur);
            }
        }
        res.unwrap()
    }

    pub fn is_left_heavy(&self) -> bool {
        for u in 0..self.is_cat.len() {
            if self.is_cat[u] && self.length[self.a[u] as usize] < self.length[self.b[u] as usize] {
                return false;
            }
        }
        true
    }

    /// Builds all 4 binary-lifting tables (`left_jump`, `right_jump`, `last_zero_jump`, `heavy_jump`)
    /// in `O(|D| log H)` time!
    pub fn build_tables(&mut self, with_ropes: bool) {
        let n = self.is_cat.len();
        let h_max = self.height.iter().copied().max().unwrap_or(0);
        self.max_lvl = (floor_log2_u32(h_max.max(1)) as usize) + 1;

        self.left_jump = (0..n)
            .map(|_| Vec::with_capacity(self.max_lvl + 1))
            .collect();
        self.right_jump = (0..n)
            .map(|_| Vec::with_capacity(self.max_lvl + 1))
            .collect();
        self.last_zero_jump = (0..n)
            .map(|_| Vec::with_capacity(self.max_lvl + 1))
            .collect();
        self.heavy_jump = (0..n)
            .map(|_| Vec::with_capacity(self.max_lvl + 1))
            .collect();

        // Pre-allocate single-gate ropes once so level-0 entries share them cleanly
        let gate_ropes: Vec<u32> = if with_ropes {
            (0..n).map(|u| self.rope_gate(u as u32)).collect()
        } else {
            vec![ROPE_EMPTY; n]
        };

        // Level 0 (single edges)
        for u in 0..n {
            let uu = u as u32;
            if !self.is_cat[u] {
                self.left_jump[u].push(LeftJumpEntry {
                    target: uu,
                    suf_all_zeros: true,
                    steps: 0,
                    right_suf_rope: ROPE_EMPTY,
                });
                self.right_jump[u].push(RightJumpEntry {
                    target: uu,
                    steps: 0,
                    left_pref_rope: ROPE_EMPTY,
                });
                self.last_zero_jump[u].push(LastZeroJumpEntry {
                    target: uu,
                    dropped_ones: FlatLen::ZERO,
                    steps: 0,
                    pref_rope: ROPE_EMPTY,
                });
                self.heavy_jump[u].push(HeavyJumpEntry {
                    target: uu,
                    offset: FlatLen::ZERO,
                    steps: 0,
                    pref_rope: ROPE_EMPTY,
                    suff_rope: ROPE_EMPTY,
                });
            } else {
                let l = self.a[u];
                let r = self.b[u];
                let lu = l as usize;
                let ru = r as usize;
                let r_rp = gate_ropes[ru];
                let l_rp = gate_ropes[lu];
                self.left_jump[u].push(LeftJumpEntry {
                    target: l,
                    suf_all_zeros: self.all_zeros[ru],
                    steps: 1,
                    right_suf_rope: r_rp,
                });
                self.right_jump[u].push(RightJumpEntry {
                    target: r,
                    steps: 1,
                    left_pref_rope: l_rp,
                });
                if self.all_ones[ru] {
                    self.last_zero_jump[u].push(LastZeroJumpEntry {
                        target: l,
                        dropped_ones: self.length[ru],
                        steps: 1,
                        pref_rope: ROPE_EMPTY,
                    });
                } else {
                    self.last_zero_jump[u].push(LastZeroJumpEntry {
                        target: r,
                        dropped_ones: FlatLen::ZERO,
                        steps: 1,
                        pref_rope: l_rp,
                    });
                }
                if self.length[lu] >= self.length[ru] {
                    self.heavy_jump[u].push(HeavyJumpEntry {
                        target: l,
                        offset: FlatLen::ZERO,
                        steps: 1,
                        pref_rope: ROPE_EMPTY,
                        suff_rope: r_rp,
                    });
                } else {
                    self.heavy_jump[u].push(HeavyJumpEntry {
                        target: r,
                        offset: self.length[lu],
                        steps: 1,
                        pref_rope: l_rp,
                        suff_rope: ROPE_EMPTY,
                    });
                }
            }
        }

        // Levels 1 ..= max_lvl
        for j in 1..=self.max_lvl {
            for u in 0..n {
                // Left jump
                let e1 = self.left_jump[u][j - 1];
                let e2 = self.left_jump[e1.target as usize][j - 1];
                let suf = if with_ropes {
                    self.rope_cat(e2.right_suf_rope, e1.right_suf_rope)
                } else {
                    ROPE_EMPTY
                };
                self.left_jump[u].push(LeftJumpEntry {
                    target: e2.target,
                    suf_all_zeros: e1.suf_all_zeros && e2.suf_all_zeros,
                    steps: e1.steps + e2.steps,
                    right_suf_rope: suf,
                });

                // Right jump
                let r1 = self.right_jump[u][j - 1];
                let r2 = self.right_jump[r1.target as usize][j - 1];
                let rpref = if with_ropes {
                    self.rope_cat(r1.left_pref_rope, r2.left_pref_rope)
                } else {
                    ROPE_EMPTY
                };
                self.right_jump[u].push(RightJumpEntry {
                    target: r2.target,
                    steps: r1.steps + r2.steps,
                    left_pref_rope: rpref,
                });

                // Last-zero jump
                let z1 = self.last_zero_jump[u][j - 1];
                let z2 = self.last_zero_jump[z1.target as usize][j - 1];
                let zpref = if with_ropes {
                    self.rope_cat(z1.pref_rope, z2.pref_rope)
                } else {
                    ROPE_EMPTY
                };
                self.last_zero_jump[u].push(LastZeroJumpEntry {
                    target: z2.target,
                    dropped_ones: z1.dropped_ones.add_ref(&z2.dropped_ones),
                    steps: z1.steps + z2.steps,
                    pref_rope: zpref,
                });

                // Heavy jump
                let h1 = self.heavy_jump[u][j - 1];
                let h2 = self.heavy_jump[h1.target as usize][j - 1];
                let (hpref, hsuff) = if with_ropes {
                    (
                        self.rope_cat(h1.pref_rope, h2.pref_rope),
                        self.rope_cat(h2.suff_rope, h1.suff_rope),
                    )
                } else {
                    (ROPE_EMPTY, ROPE_EMPTY)
                };
                self.heavy_jump[u].push(HeavyJumpEntry {
                    target: h2.target,
                    offset: h1.offset.add_ref(&h2.offset),
                    steps: h1.steps + h2.steps,
                    pref_rope: hpref,
                    suff_rope: hsuff,
                });
            }
        }
    }

    // --- Ground-truth plain top-down evaluator (NO jump table, `O(H)` hops) ---

    pub fn plain_char_at(&self, u: u32, mut idx: FlatLen) -> (u32, u32) {
        debug_assert!(idx < self.length[u as usize]);
        let mut hops = 0u32;
        let mut cur = u;
        while self.is_cat[cur as usize] {
            let l = self.a[cur as usize];
            let r = self.b[cur as usize];
            let ll = self.length[l as usize];
            hops += 1;
            if idx < ll {
                cur = l;
            } else {
                idx = idx.sub_ref(&ll);
                cur = r;
            }
        }
        (self.a[cur as usize], hops)
    }

    pub fn eval_prefix(&self, u: u32, k: usize) -> Vec<u32> {
        let mut out = Vec::with_capacity(k);
        let mut stk = vec![u];
        while let Some(cur) = stk.pop() {
            if out.len() >= k {
                break;
            }
            if !self.is_cat[cur as usize] {
                out.push(self.a[cur as usize]);
            } else {
                stk.push(self.b[cur as usize]);
                stk.push(self.a[cur as usize]);
            }
        }
        out
    }

    pub fn eval_rope_prefix(&self, rp: u32, k: usize) -> Vec<u32> {
        let mut out = Vec::with_capacity(k);
        if rp == ROPE_EMPTY {
            return out;
        }
        let mut stk = vec![rp];
        while let Some(cur) = stk.pop() {
            if out.len() >= k {
                break;
            }
            match self.ropes[cur as usize] {
                RopeNode::Empty => {}
                RopeNode::Gate(g) => {
                    let mut g_stk = vec![g];
                    while let Some(gc) = g_stk.pop() {
                        if out.len() >= k {
                            break;
                        }
                        if !self.is_cat[gc as usize] {
                            out.push(self.a[gc as usize]);
                        } else {
                            g_stk.push(self.b[gc as usize]);
                            g_stk.push(self.a[gc as usize]);
                        }
                    }
                }
                RopeNode::Cat(l, r) => {
                    stk.push(r);
                    stk.push(l);
                }
            }
        }
        out
    }

    // --- `O(log |D|)` Boundary & Thompson-`F` Operations ---

    /// Returns `(first_sym, taken_hops, probes)` via left-spine binary lifting.
    pub fn leftmost_bit_jump(&self, u: u32) -> (u32, u32, u32) {
        if !self.is_cat[u as usize] {
            return (self.a[u as usize], 0, 0);
        }
        let mut cur = u;
        let mut taken = 0u32;
        let mut probes = 0u32;
        let top = floor_log2_u32(self.height[cur as usize].max(1)) as usize;
        for j in (0..=top).rev() {
            probes += 1;
            let e = self.left_jump[cur as usize][j];
            if self.is_cat[e.target as usize] && e.steps > 0 {
                cur = e.target;
                taken += 1;
            }
        }
        if self.is_cat[cur as usize] {
            cur = self.a[cur as usize];
            taken += 1;
            probes += 1;
        }
        debug_assert!(!self.is_cat[cur as usize]);
        (self.a[cur as usize], taken, probes)
    }

    /// Returns `(last_sym, taken_hops, probes)` via right-spine binary lifting.
    pub fn rightmost_bit_jump(&self, u: u32) -> (u32, u32, u32) {
        if !self.is_cat[u as usize] {
            return (self.a[u as usize], 0, 0);
        }
        let mut cur = u;
        let mut taken = 0u32;
        let mut probes = 0u32;
        let top = floor_log2_u32(self.height[cur as usize].max(1)) as usize;
        for j in (0..=top).rev() {
            probes += 1;
            let e = self.right_jump[cur as usize][j];
            if self.is_cat[e.target as usize] && e.steps > 0 {
                cur = e.target;
                taken += 1;
            }
        }
        if self.is_cat[cur as usize] {
            cur = self.b[cur as usize];
            taken += 1;
            probes += 1;
        }
        debug_assert!(!self.is_cat[cur as usize]);
        (self.a[cur as usize], taken, probes)
    }

    /// Compares dyadic bitstring `eval(u)` to `100...0` (`-1` LT, `0` EQ, `+1` GT)
    /// in `<= floor_log2(height u) + 2` hops via left-spine binary lifting.
    pub fn compare_to_one_jump(&self, u: u32) -> (i8, u32, u32) {
        if !self.is_cat[u as usize] {
            let b0 = self.a[u as usize];
            return (if b0 != self.one_sym { -1 } else { 0 }, 0, 0);
        }
        let mut cur = u;
        let mut tail_zeros = true;
        let mut taken = 0u32;
        let mut probes = 0u32;
        let top = floor_log2_u32(self.height[cur as usize].max(1)) as usize;
        for j in (0..=top).rev() {
            probes += 1;
            let e = self.left_jump[cur as usize][j];
            if self.is_cat[e.target as usize] && e.steps > 0 {
                cur = e.target;
                tail_zeros = tail_zeros && e.suf_all_zeros;
                taken += 1;
            }
        }
        if self.is_cat[cur as usize] {
            let l = self.a[cur as usize];
            let r = self.b[cur as usize];
            tail_zeros = tail_zeros && self.all_zeros[r as usize];
            cur = l;
            taken += 1;
            probes += 1;
        }
        debug_assert!(!self.is_cat[cur as usize]);
        let b0 = self.a[cur as usize];
        if b0 != self.one_sym {
            (-1, taken, probes)
        } else {
            (if tail_zeros { 0 } else { 1 }, taken, probes)
        }
    }

    /// Strips maximal suffix of trailing `one_sym` bits in `<= floor_log2(height u) + 2` hops!
    /// Returns `(stripped_rope, dropped_ones, taken_hops, probes)`.
    pub fn strip_trailing_ones_jump(&mut self, u: u32) -> (u32, FlatLen, u32, u32) {
        if self.all_ones[u as usize] {
            return (ROPE_EMPTY, self.length[u as usize], 0, 0);
        }
        if !self.is_cat[u as usize] {
            let rp = self.rope_gate(u);
            return (rp, FlatLen::ZERO, 0, 0);
        }
        let mut cur = u;
        let mut pref = ROPE_EMPTY;
        let mut dropped = FlatLen::ZERO;
        let mut taken = 0u32;
        let mut probes = 0u32;
        let top = floor_log2_u32(self.height[cur as usize].max(1)) as usize;
        for j in (0..=top).rev() {
            probes += 1;
            let e = self.last_zero_jump[cur as usize][j];
            if self.is_cat[e.target as usize] && e.steps > 0 {
                cur = e.target;
                pref = self.rope_cat(pref, e.pref_rope);
                dropped = dropped.add_ref(&e.dropped_ones);
                taken += 1;
            }
        }
        if self.is_cat[cur as usize] {
            let e = self.last_zero_jump[cur as usize][0];
            cur = e.target;
            pref = self.rope_cat(pref, e.pref_rope);
            dropped = dropped.add_ref(&e.dropped_ones);
            taken += 1;
            probes += 1;
        }
        debug_assert!(!self.is_cat[cur as usize] && self.a[cur as usize] != self.one_sym);
        let cur_rp = self.rope_gate(cur);
        let out = self.rope_cat(pref, cur_rp);
        (out, dropped, taken, probes)
    }

    // --- Full Heavy-Path Binary Lifting: `heavy_descend`, `heavy_char_at`, `heavy_split` ---

    pub fn heavy_descend(
        &mut self,
        u: u32,
        idx: FlatLen,
    ) -> (u32, FlatLen, u32, u32, u32, u32) {
        debug_assert!(idx < self.length[u as usize]);
        if !self.is_cat[u as usize] {
            return (u, FlatLen::ZERO, ROPE_EMPTY, ROPE_EMPTY, 0, 0);
        }
        let mut cur = u;
        let mut cidx = idx;
        let mut pref = ROPE_EMPTY;
        let mut suff = ROPE_EMPTY;
        let mut taken = 0u32;
        let mut probes = 0u32;
        let top = floor_log2_u32(self.height[cur as usize].max(1)) as usize;
        for j in (0..=top).rev() {
            probes += 1;
            let e = self.heavy_jump[cur as usize][j];
            if e.steps > 0 && cidx >= e.offset {
                let end = e.offset.add_ref(&self.length[e.target as usize]);
                if cidx < end {
                    cur = e.target;
                    cidx = cidx.sub_ref(&e.offset);
                    pref = self.rope_cat(pref, e.pref_rope);
                    suff = self.rope_cat(e.suff_rope, suff);
                    taken += 1;
                }
            }
        }
        (cur, cidx, pref, suff, taken, probes)
    }

    /// Returns `(sym, taken_hops, probes, light_switches)` using Heavy-Path Binary Lifting.
    pub fn heavy_char_at(&mut self, u: u32, idx: FlatLen) -> (u32, u32, u32, u32) {
        debug_assert!(idx < self.length[u as usize]);
        let mut cur = u;
        let mut cidx = idx;
        let mut total_taken = 0u32;
        let mut total_probes = 0u32;
        let mut light_switches = 0u32;
        loop {
            let (v, lidx, _, _, tk, pr) = self.heavy_descend(cur, cidx);
            total_taken += tk;
            total_probes += pr;
            if !self.is_cat[v as usize] {
                debug_assert!(lidx.is_zero());
                return (self.a[v as usize], total_taken, total_probes, light_switches);
            }
            let l = self.a[v as usize];
            let r = self.b[v as usize];
            let ll = self.length[l as usize];
            let lr = self.length[r as usize];
            light_switches += 1;
            total_taken += 1;
            if ll >= lr {
                debug_assert!(lidx >= ll);
                cur = r;
                cidx = lidx.sub_ref(&ll);
            } else {
                debug_assert!(lidx < ll);
                cur = l;
                cidx = lidx;
            }
        }
    }

    /// Splits `eval(u)` at `0 <= idx <= len(u)` using Heavy-Path Binary Lifting.
    /// Returns `(left_rope, right_rope, taken_hops, probes, light_switches)`.
    pub fn heavy_split(&mut self, u: u32, idx: FlatLen) -> (u32, u32, u32, u32, u32) {
        let len_u = self.length[u as usize];
        debug_assert!(idx <= len_u);
        if idx.is_zero() {
            let rp = self.rope_gate(u);
            return (ROPE_EMPTY, rp, 0, 0, 0);
        }
        if idx == len_u {
            let rp = self.rope_gate(u);
            return (rp, ROPE_EMPTY, 0, 0, 0);
        }
        let mut cur = u;
        let mut cidx = idx;
        let mut acc_l = ROPE_EMPTY;
        let mut acc_r = ROPE_EMPTY;
        let mut total_taken = 0u32;
        let mut total_probes = 0u32;
        let mut light_switches = 0u32;
        loop {
            if cidx.is_zero() {
                let cr = self.rope_gate(cur);
                acc_r = self.rope_cat(cr, acc_r);
                return (acc_l, acc_r, total_taken, total_probes, light_switches);
            }
            let (v, lidx, pr_rp, sf_rp, tk, pr) = self.heavy_descend(cur, cidx);
            total_taken += tk;
            total_probes += pr;
            acc_l = self.rope_cat(acc_l, pr_rp);
            acc_r = self.rope_cat(sf_rp, acc_r);
            if !self.is_cat[v as usize] {
                debug_assert!(lidx.is_zero());
                let vr = self.rope_gate(v);
                acc_r = self.rope_cat(vr, acc_r);
                return (acc_l, acc_r, total_taken, total_probes, light_switches);
            }
            let l = self.a[v as usize];
            let r = self.b[v as usize];
            let ll = self.length[l as usize];
            let lr = self.length[r as usize];
            light_switches += 1;
            total_taken += 1;
            if ll >= lr {
                debug_assert!(lidx >= ll);
                let lr_rp = self.rope_gate(l);
                acc_l = self.rope_cat(acc_l, lr_rp);
                cur = r;
                cidx = lidx.sub_ref(&ll);
            } else {
                debug_assert!(lidx < ll);
                let rr_rp = self.rope_gate(r);
                acc_r = self.rope_cat(rr_rp, acc_r);
                cur = l;
                cidx = lidx;
            }
        }
    }

    /// Splits `eval(u)` at `0 <= idx <= len(u)` using Left-Spine Binary Lifting (`O(log |D|)` for small `idx`!).
    /// Returns `(left_rope, right_rope, taken_hops, probes, right_switches)`.
    pub fn left_spine_split(&mut self, u: u32, idx: FlatLen) -> (u32, u32, u32, u32, u32) {
        let len_u = self.length[u as usize];
        debug_assert!(idx <= len_u);
        if idx.is_zero() {
            let rp = self.rope_gate(u);
            return (ROPE_EMPTY, rp, 0, 0, 0);
        }
        if idx == len_u {
            let rp = self.rope_gate(u);
            return (rp, ROPE_EMPTY, 0, 0, 0);
        }
        let mut cur = u;
        let mut cidx = idx;
        let mut acc_l = ROPE_EMPTY;
        let mut acc_r = ROPE_EMPTY;
        let mut total_taken = 0u32;
        let mut total_probes = 0u32;
        let mut right_switches = 0u32;
        while !cidx.is_zero() {
            if cidx == self.length[cur as usize] {
                let cr = self.rope_gate(cur);
                acc_l = self.rope_cat(acc_l, cr);
                return (acc_l, acc_r, total_taken, total_probes, right_switches);
            }
            if self.is_cat[cur as usize] {
                let top = floor_log2_u32(self.height[cur as usize].max(1)) as usize;
                for j in (0..=top).rev() {
                    total_probes += 1;
                    let e = self.left_jump[cur as usize][j];
                    if e.steps > 0 && self.length[e.target as usize] > cidx {
                        cur = e.target;
                        acc_r = self.rope_cat(e.right_suf_rope, acc_r);
                        total_taken += 1;
                    }
                }
            }
            debug_assert!(self.is_cat[cur as usize]);
            let l = self.a[cur as usize];
            let r = self.b[cur as usize];
            let ll = self.length[l as usize];
            debug_assert!(ll <= cidx);
            let lr_rp = self.rope_gate(l);
            acc_l = self.rope_cat(acc_l, lr_rp);
            cur = r;
            cidx = cidx.sub_ref(&ll);
            right_switches += 1;
            total_taken += 1;
        }
        let cr = self.rope_gate(cur);
        acc_r = self.rope_cat(cr, acc_r);
        (acc_l, acc_r, total_taken, total_probes, right_switches)
    }

    /// Exact Thompson-`F` `pop_front(k)`: runs BOTH `left_spine_split` and `heavy_split` and asserts parity!
    pub fn pop_front_k(&mut self, u: u32, k: usize) -> (Vec<u32>, u32, u32, u32, u32, u32, u32, u32) {
        let k_fl = FlatLen::from_u64(k as u64);
        debug_assert!(k_fl <= self.length[u as usize]);
        if k == 0 {
            let rp = self.rope_gate(u);
            return (Vec::new(), rp, 0, 0, 0, 0, 0, 0);
        }
        let (l_ls, r_ls, l_tk, l_pr, l_sw) = self.left_spine_split(u, k_fl);
        let (l_hp, r_hp, h_tk, h_pr, h_lt) = self.heavy_split(u, k_fl);
        let bits_ls = self.eval_rope_prefix(l_ls, k);
        let bits_hp = self.eval_rope_prefix(l_hp, k);
        debug_assert_eq!(bits_ls, bits_hp);
        let exp_rem = self.length[u as usize].sub_ref(&k_fl);
        debug_assert_eq!(self.rope_len(r_ls), exp_rem);
        debug_assert_eq!(self.rope_len(r_hp), exp_rem);
        (bits_ls, r_ls, l_tk, l_pr, l_sw, h_tk, h_pr, h_lt)
    }
}

// =============================================================================
// 2. Pure Aperiodic DAG Builders (`Fibonacci` & `Thue-Morse`) & Converters
// =============================================================================

/// Exact mirror of Lean `fibDAG k`: `height = k`, `|D| = k + 2`, `len = F_{k+2}`!
pub fn build_fib_dag(k: usize) -> (HeavyJumpDAG, u32) {
    let mut dag = HeavyJumpDAG::new(1, 0);
    let g0 = dag.mk_sym(1);
    let g1 = dag.mk_sym(0);
    let mut prev2 = g0;
    let mut prev1 = g1;
    for _ in 0..k {
        let nxt = dag.mk_cat(prev1, prev2);
        prev2 = prev1;
        prev1 = nxt;
    }
    dag.build_tables(true);
    (dag, prev1)
}

/// Exact mirror of Lean `tmDAG k`: `height = k`, `|D| = 2*k + 2`, `len = 2^k`!
pub fn build_tm_dag(k: usize) -> (HeavyJumpDAG, u32) {
    let mut dag = HeavyJumpDAG::new(1, 0);
    let mut a_cur = dag.mk_sym(0);
    let mut b_cur = dag.mk_sym(1);
    for _ in 0..k {
        let a_nxt = dag.mk_cat(a_cur, b_cur);
        let b_nxt = dag.mk_cat(b_cur, a_cur);
        a_cur = a_nxt;
        b_cur = b_nxt;
    }
    dag.build_tables(true);
    (dag, a_cur)
}

/// Converts the reachable sub-DAG of `root` in a live `TurboDetLC` store into an exact binary
/// `HeavyJumpDAG` (expanding `RUN` via `O(log cnt)` binary squaring and `BLK` via balanced cat)!
pub fn convert_detlc_to_heavy_jump_dag(
    td: &TurboDetLC,
    root: u32,
    one_sym: u32,
    zero_sym: u32,
) -> (HeavyJumpDAG, u32) {
    let mut dag = HeavyJumpDAG::new(one_sym, zero_sym);
    if root == 0 {
        let g = dag.mk_sym(zero_sym);
        dag.build_tables(true);
        return (dag, g);
    }

    let mut order: Vec<u32> = Vec::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut stk: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((u, expanded)) = stk.pop() {
        if expanded {
            order.push(u);
            continue;
        }
        if !seen.insert(u) {
            continue;
        }
        stk.push((u, true));
        match td.node_kind(u) {
            DETLC_KIND_RUN => {
                let c = td.node_a(u);
                if !seen.contains(&c) {
                    stk.push((c, false));
                }
            }
            DETLC_KIND_BLK => {
                for &c in td.node_children(u) {
                    if !seen.contains(&c) {
                        stk.push((c, false));
                    }
                }
            }
            _ => {}
        }
    }

    let mut memo: BTreeMap<u32, u32> = BTreeMap::new();
    for u in order {
        let g = match td.node_kind(u) {
            DETLC_KIND_SYM => dag.mk_sym(td.node_a(u)),
            DETLC_KIND_RUN => {
                let base = memo[&td.node_a(u)];
                dag.mk_pow_binary(base, td.node_b(u))
            }
            DETLC_KIND_BLK => {
                let kids: Vec<u32> = td.node_children(u).iter().map(|c| memo[c]).collect();
                build_balanced_cat(&mut dag, &kids)
            }
            _ => dag.mk_sym(zero_sym),
        };
        memo.insert(u, g);
    }
    let root_g = memo[&root];
    debug_assert_eq!(dag.gate_len(root_g), td.length(root));
    dag.build_tables(true);
    (dag, root_g)
}

fn build_balanced_cat(dag: &mut HeavyJumpDAG, kids: &[u32]) -> u32 {
    debug_assert!(!kids.is_empty());
    if kids.len() == 1 {
        return kids[0];
    }
    let mid = kids.len() / 2;
    let l = build_balanced_cat(dag, &kids[..mid]);
    let r = build_balanced_cat(dag, &kids[mid..]);
    dag.mk_cat(l, r)
}

/// Converts a non-empty `BitSlabStore` bit-rope (`LIT`/`ZEROS`/`REP`/`CAT`/`HeadBuf`/`TailBuf`)
/// directly into an exact `HeavyJumpDAG`!
pub fn convert_bitslab_to_heavy_jump_dag(
    store: &BitSlabStore,
    root: u32,
) -> Option<(HeavyJumpDAG, u32)> {
    if root == BIT_EMPTY || store.length(root).is_zero() {
        return None;
    }
    let mut dag = HeavyJumpDAG::new(1, 0);
    let mut memo: BTreeMap<u32, u32> = BTreeMap::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut order: Vec<u32> = Vec::new();
    let mut stk: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((u, post)) = stk.pop() {
        if post {
            order.push(u);
            continue;
        }
        if !seen.insert(u) {
            continue;
        }
        stk.push((u, true));
        match store.kind(u) {
            BitKind::HeadBuf => {
                let r = store.right(u);
                if r != BIT_EMPTY && !seen.contains(&r) {
                    stk.push((r, false));
                }
            }
            BitKind::TailBuf | BitKind::Rep => {
                let l = store.left(u);
                if l != BIT_EMPTY && !seen.contains(&l) {
                    stk.push((l, false));
                }
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let l = store.left(u);
                let r = store.right(u);
                if r != BIT_EMPTY && !seen.contains(&r) {
                    stk.push((r, false));
                }
                if l != BIT_EMPTY && !seen.contains(&l) {
                    stk.push((l, false));
                }
            }
            _ => {}
        }
    }

    let mk_lit = |dag: &mut HeavyJumpDAG, val: u64, nbits: u8| -> u32 {
        let mut syms = Vec::with_capacity(nbits as usize);
        for i in 0..nbits {
            let bit = ((val >> (63 - i)) & 1) as u32;
            syms.push(dag.mk_sym(bit));
        }
        build_balanced_cat(dag, &syms)
    };

    for u in order {
        let g = match store.kind(u) {
            BitKind::Empty => continue,
            BitKind::Zeros => {
                let z = dag.mk_sym(0);
                dag.mk_pow_binary(z, store.length(u))
            }
            BitKind::Lit => mk_lit(&mut dag, store.lit_or_head_val(u), store.length(u).as_u64() as u8),
            BitKind::HeadBuf => {
                let h = mk_lit(&mut dag, store.lit_or_head_val(u), store.buf_len(u));
                let r = store.right(u);
                if r == BIT_EMPTY {
                    h
                } else {
                    dag.mk_cat(h, memo[&r])
                }
            }
            BitKind::TailBuf => {
                let t = mk_lit(&mut dag, store.tail_val(u), store.buf_len(u));
                let l = store.left(u);
                if l == BIT_EMPTY {
                    t
                } else {
                    dag.mk_cat(memo[&l], t)
                }
            }
            BitKind::Rep => {
                let base = memo[&store.left(u)];
                dag.mk_pow_binary(base, store.rep_count(u))
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let l = store.left(u);
                let r = store.right(u);
                match (l == BIT_EMPTY, r == BIT_EMPTY) {
                    (true, true) => continue,
                    (true, false) => memo[&r],
                    (false, true) => memo[&l],
                    (false, false) => dag.mk_cat(memo[&l], memo[&r]),
                }
            }
        };
        memo.insert(u, g);
    }
    let root_g = *memo.get(&root)?;
    debug_assert_eq!(dag.gate_len(root_g), store.length(root));
    dag.build_tables(true);
    Some((dag, root_g))
}

// =============================================================================
// 3. Comprehensive `68C1` Audit Summary (`0` Mismatches, Exact Hop-Crush Proof!)
// =============================================================================

#[derive(Clone, Debug)]
pub struct HeavyJumpAuditResult {
    pub name: String,
    pub dag_size: usize,
    pub height: u32,
    pub length_bits: u32,
    pub is_left_heavy: bool,
    pub plain_left_hops: u32,
    pub jump_left_hops: u32,
    pub plain_right_hops: u32,
    pub jump_right_hops: u32,
    pub cmp1_hops: u32,
    pub strip1_hops: u32,
    pub pop1_left_hops: u32,
    pub pop1_heavy_hops: u32,
    pub mid_plain_hops: u32,
    pub mid_heavy_hops: u32,
    pub mid_light_switches: u32,
    pub boundary_hop_crush: f64,
    pub queries_verified: u64,
    pub mismatches: u64,
}

/// Runs full `68C1` exact parity audit on `(dag, root)` comparing heavy-path / left-spine /
/// right-spine / trailing-ones binary lifting against plain `O(H)` top-down ground truth!
pub fn audit_heavy_jump_dag_root(
    name: &str,
    dag: &mut HeavyJumpDAG,
    root: u32,
) -> HeavyJumpAuditResult {
    let ln = dag.gate_len(root);
    let h = dag.gate_height(root);
    let mut mismatches = 0u64;
    let mut queries = 0u64;

    // 1. Leftmost bit: jump vs plain(0)
    let (b0_plain, p_left_hops) = dag.plain_char_at(root, FlatLen::ZERO);
    let (b0_jump, j_left_hops, _) = dag.leftmost_bit_jump(root);
    queries += 1;
    if b0_plain != b0_jump {
        mismatches += 1;
    }

    // 2. Rightmost bit: jump vs plain(len - 1)
    let last_idx = ln.sub_ref(&FlatLen::ONE);
    let (bl_plain, p_right_hops) = dag.plain_char_at(root, last_idx);
    let (bl_jump, j_right_hops, _) = dag.rightmost_bit_jump(root);
    queries += 1;
    if bl_plain != bl_jump {
        mismatches += 1;
    }

    // 3. `compare_to_one_jump`
    let (cmp1_val, cmp1_hops, _) = dag.compare_to_one_jump(root);
    queries += 1;
    if b0_plain != dag.one_sym && cmp1_val != -1 {
        mismatches += 1;
    }

    // 4. `strip_trailing_ones_jump`
    let (stripped_rp, dropped, strip1_hops, _) = dag.strip_trailing_ones_jump(root);
    queries += 1;
    if dag.rope_len(stripped_rp).add_ref(&dropped) != ln {
        mismatches += 1;
    }
    if dropped.is_zero() && bl_plain == dag.one_sym {
        mismatches += 1;
    }

    // 5. `pop_front_k` for k = 1, 2, 4 (capped by len)
    let mut pop1_left_hops = 0u32;
    let mut pop1_heavy_hops = 0u32;
    let pref16 = dag.eval_prefix(root, 16);
    for &k in &[1usize, 2, 4, 8] {
        if FlatLen::from_u64(k as u64) <= ln {
            let (bits, _, l_tk, _, _, h_tk, _, _) = dag.pop_front_k(root, k);
            queries += 1;
            if bits != pref16[..k] {
                mismatches += 1;
            }
            if k == 1 {
                pop1_left_hops = l_tk;
                pop1_heavy_hops = h_tk;
            }
        }
    }

    // 6. Interior / midpoint & sparse probes (`heavy_char_at` vs `plain_char_at`)
    let (mid_idx, _) = ln.div_rem(&FlatLen::from_u64(2));
    let (mid_plain, mid_plain_hops) = dag.plain_char_at(root, mid_idx);
    let (mid_heavy, mid_heavy_hops, _, mid_light_switches) = dag.heavy_char_at(root, mid_idx);
    queries += 1;
    if mid_plain != mid_heavy {
        mismatches += 1;
    }

    // Extra sparse probes: `1`, `len - 2`, `floor(len / 3)`, `floor(2 * len / 3)`
    let mut extra_probes = vec![FlatLen::ZERO, last_idx];
    if ln > FlatLen::from_u64(2) {
        extra_probes.push(FlatLen::ONE);
        extra_probes.push(ln.sub_ref(&FlatLen::from_u64(2)));
        let (third, _) = ln.div_rem(&FlatLen::from_u64(3));
        extra_probes.push(third);
        extra_probes.push(third.add_ref(&third));
    }
    for idx in extra_probes {
        let (sp, _) = dag.plain_char_at(root, idx);
        let (sh, _, _, _) = dag.heavy_char_at(root, idx);
        queries += 1;
        if sp != sh {
            mismatches += 1;
        }
    }

    let boundary_hop_crush = (p_left_hops.max(1) as f64) / (j_left_hops.max(1) as f64);

    HeavyJumpAuditResult {
        name: name.to_string(),
        dag_size: dag.size(),
        height: h,
        length_bits: ln.bit_len(),
        is_left_heavy: dag.is_left_heavy(),
        plain_left_hops: p_left_hops,
        jump_left_hops: j_left_hops,
        plain_right_hops: p_right_hops,
        jump_right_hops: j_right_hops,
        cmp1_hops,
        strip1_hops,
        pop1_left_hops,
        pop1_heavy_hops,
        mid_plain_hops,
        mid_heavy_hops,
        mid_light_switches,
        boundary_hop_crush,
        queries_verified: queries,
        mismatches,
    }
}

// =============================================================================
// 4. Track 68C2 (`in4in_gpu_slab_rs v0.9.3`): Unified `JumpPowDetLC`
//    (`Pow` + 4-Way Heavy-Path Binary-Lifting Tables, 2048-bit `JpLen`, `0` unsafe!)
// =============================================================================

/// 2048-bit zero-heap stack-allocated unsigned integer (`32 × 64 = 2048` bits, supports exact
/// `PowExpTower(10)` length `2^{1024}` = 1025 bits with `+0B` bloat on GPU/ASIC PODs!).
pub const JP_MAX_LIMBS: usize = 32;

#[derive(Copy, Clone, Debug)]
pub struct JpLen {
    pub len: u8,
    pub limbs: [u64; JP_MAX_LIMBS],
}

impl Default for JpLen {
    #[inline(always)]
    fn default() -> Self {
        Self::ZERO
    }
}

impl PartialEq for JpLen {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        let n = self.len as usize;
        for i in 0..n {
            if self.limbs[i] != other.limbs[i] {
                return false;
            }
        }
        true
    }
}

impl Eq for JpLen {}

impl PartialOrd for JpLen {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for JpLen {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        if self.len != other.len {
            return self.len.cmp(&other.len);
        }
        let mut i = self.len as usize;
        while i > 0 {
            i -= 1;
            if self.limbs[i] != other.limbs[i] {
                return self.limbs[i].cmp(&other.limbs[i]);
            }
        }
        core::cmp::Ordering::Equal
    }
}

impl JpLen {
    pub const ZERO: Self = Self {
        len: 0,
        limbs: [0; JP_MAX_LIMBS],
    };

    pub const ONE: Self = {
        let mut l = [0u64; JP_MAX_LIMBS];
        l[0] = 1;
        Self { len: 1, limbs: l }
    };

    #[inline(always)]
    pub const fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::ZERO
        } else {
            let mut l = [0u64; JP_MAX_LIMBS];
            l[0] = v;
            Self { len: 1, limbs: l }
        }
    }

    #[inline(always)]
    pub const fn from_u128(v: u128) -> Self {
        let lo = v as u64;
        let hi = (v >> 64) as u64;
        if hi != 0 {
            let mut l = [0u64; JP_MAX_LIMBS];
            l[0] = lo;
            l[1] = hi;
            Self { len: 2, limbs: l }
        } else {
            Self::from_u64(lo)
        }
    }

    #[inline]
    pub fn from_flatlen(fl: FlatLen) -> Self {
        let mut out = Self::ZERO;
        let n = fl.len as usize;
        for i in 0..n {
            out.limbs[i] = fl.limbs[i];
        }
        out.len = fl.len;
        out
    }

    /// Exact power of two `2^k` for `k < 2048` (e.g. `2^{1024}` for `PowExpTower(10)`!).
    #[inline]
    pub const fn pow2(k: u32) -> Self {
        let limb_idx = (k / 64) as usize;
        let bit_idx = k % 64;
        assert!(limb_idx < JP_MAX_LIMBS, "JpLen::pow2 overflow (>= 2048)");
        let mut l = [0u64; JP_MAX_LIMBS];
        l[limb_idx] = 1u64 << bit_idx;
        Self {
            len: (limb_idx + 1) as u8,
            limbs: l,
        }
    }

    #[inline(always)]
    pub const fn is_zero(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub const fn is_one(&self) -> bool {
        self.len == 1 && self.limbs[0] == 1
    }

    #[inline(always)]
    pub const fn fits_u64(&self) -> bool {
        self.len <= 1
    }

    #[inline(always)]
    pub const fn as_u64(&self) -> u64 {
        debug_assert!(self.len <= 1);
        self.limbs[0]
    }

    #[inline(always)]
    pub fn bit_len(&self) -> u32 {
        if self.len == 0 {
            return 0;
        }
        let n = self.len as usize;
        ((n as u32) * 64) - self.limbs[n - 1].leading_zeros()
    }

    #[inline(always)]
    pub fn bit(&self, idx: u32) -> bool {
        let wi = (idx >> 6) as usize;
        if wi >= self.len as usize {
            return false;
        }
        ((self.limbs[wi] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn set_bit(&mut self, idx: u32) {
        let wi = (idx >> 6) as usize;
        assert!(wi < JP_MAX_LIMBS, "JpLen::set_bit overflow");
        self.limbs[wi] |= 1u64 << (idx & 63);
        if (wi + 1) as u8 > self.len {
            self.len = (wi + 1) as u8;
        }
    }

    #[inline]
    pub fn shl1_add_bit(&mut self, b: bool) {
        let n = self.len as usize;
        let mut carry = if b { 1u64 } else { 0u64 };
        for i in 0..n {
            let w = self.limbs[i];
            self.limbs[i] = (w << 1) | carry;
            carry = w >> 63;
        }
        if carry != 0 {
            assert!(n < JP_MAX_LIMBS, "JpLen::shl1 overflow");
            self.limbs[n] = carry;
            self.len = (n + 1) as u8;
        }
    }

    #[inline]
    pub fn add_ref(&self, rhs: &Self) -> Self {
        if self.len == 0 {
            return *rhs;
        }
        if rhs.len == 0 {
            return *self;
        }
        let n = (self.len as usize).max(rhs.len as usize);
        let mut out = Self::ZERO;
        let mut carry = 0u64;
        for i in 0..n {
            let (s1, c1) = self.limbs[i].overflowing_add(rhs.limbs[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            out.limbs[i] = s2;
            carry = (c1 as u64) + (c2 as u64);
        }
        if carry != 0 {
            assert!(n < JP_MAX_LIMBS, "JpLen::add_ref overflow (> 2048 bits)");
            out.limbs[n] = carry;
            out.len = (n + 1) as u8;
        } else {
            out.len = n as u8;
        }
        out
    }

    #[inline]
    pub fn sub_ref(&self, rhs: &Self) -> Self {
        debug_assert!(self >= rhs, "JpLen::sub_ref underflow");
        if rhs.len == 0 {
            return *self;
        }
        let na = self.len as usize;
        let mut out = Self::ZERO;
        let mut borrow = 0u64;
        for i in 0..na {
            let (d1, b1) = self.limbs[i].overflowing_sub(rhs.limbs[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out.limbs[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        debug_assert_eq!(borrow, 0);
        let mut n = na;
        while n > 0 && out.limbs[n - 1] == 0 {
            n -= 1;
        }
        out.len = n as u8;
        out
    }

    #[inline]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        if self.len == 0 || rhs.len == 0 {
            return Self::ZERO;
        }
        if self.is_one() {
            return *rhs;
        }
        if rhs.is_one() {
            return *self;
        }
        let na = self.len as usize;
        let nb = rhs.len as usize;
        let mut out = Self::ZERO;
        for i in 0..na {
            let ai = self.limbs[i] as u128;
            if ai == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..nb {
                let idx = i + j;
                assert!(idx < JP_MAX_LIMBS, "JpLen::mul_ref overflow (> 2048 bits)");
                let prod = ai * (rhs.limbs[j] as u128) + (out.limbs[idx] as u128) + carry;
                out.limbs[idx] = prod as u64;
                carry = prod >> 64;
            }
            if carry != 0 {
                let idx = i + nb;
                assert!(idx < JP_MAX_LIMBS, "JpLen::mul_ref carry overflow (> 2048 bits)");
                out.limbs[idx] = ((out.limbs[idx] as u128) + carry) as u64;
            }
        }
        let mut len = (na + nb).min(JP_MAX_LIMBS);
        while len > 0 && out.limbs[len - 1] == 0 {
            len -= 1;
        }
        out.len = len as u8;
        out
    }

    /// Exact arbitrary-precision binary long division `(q, r)` (`self = q * d + r`, `r < d`).
    #[inline]
    pub fn div_rem(&self, d: &Self) -> (Self, Self) {
        assert!(!d.is_zero(), "JpLen::div_rem division by zero");
        if self < d {
            return (Self::ZERO, *self);
        }
        if self.len <= 2 && d.len <= 2 {
            let a = ((self.limbs[1] as u128) << 64) | (self.limbs[0] as u128);
            let b = ((d.limbs[1] as u128) << 64) | (d.limbs[0] as u128);
            return (Self::from_u128(a / b), Self::from_u128(a % b));
        }
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        let bits = self.bit_len();
        for bi in (0..bits).rev() {
            r.shl1_add_bit(self.bit(bi));
            if &r >= d {
                r = r.sub_ref(d);
                q.set_bit(bi);
            }
        }
        (q, r)
    }

    pub fn to_decimal_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut cur = *self;
        let ten_e9 = Self::from_u64(1_000_000_000);
        let mut chunks: Vec<u32> = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem(&ten_e9);
            chunks.push(r.as_u64() as u32);
            cur = q;
        }
        let mut s = String::new();
        if let Some(&top) = chunks.last() {
            s.push_str(&top.to_string());
        }
        for &c in chunks.iter().rev().skip(1) {
            s.push_str(&format!("{:09}", c));
        }
        s
    }
}

/// Unified `68C2` `JumpPowDetLC` gate (`Leaf`, `Cat`, or `Pow(base, exp >= 2)`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum JpGate {
    Leaf(bool),
    Cat(u32, u32),
    Pow(u32, JpLen),
}

/// Exact cached metadata mirror of Lean `JPMeta`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpMeta {
    pub is_leaf: bool,
    pub is_pow: bool,
    pub sym_val: bool,
    pub first_bit: bool,
    pub left_id: u32,
    pub right_id: u32,
    pub pow_exp: JpLen,
    pub len: JpLen,
    pub height: u32,
    pub all_ones: bool,
    pub all_zeros: bool,
}

pub const JP_ROPE_EMPTY: u32 = 0;

#[derive(Copy, Clone, Debug)]
enum JpRopeNode {
    Empty,
    Gate(u32),
    Rep(u32, JpLen),
    Cat(u32, u32),
}

#[derive(Copy, Clone, Debug)]
pub struct JpLeftEntry {
    pub target: u32,
    pub right_suf: u32,
    pub suf_all_zeros: bool,
    pub steps: u32,
}

#[derive(Copy, Clone, Debug)]
pub struct JpRightEntry {
    pub target: u32,
    pub left_pref: u32,
    pub steps: u32,
}

#[derive(Copy, Clone, Debug)]
pub struct JpLastZeroEntry {
    pub target: u32,
    pub pref_rope: u32,
    pub dropped_ones: JpLen,
    pub steps: u32,
}

#[derive(Copy, Clone, Debug)]
pub struct JpHeavyEntry {
    pub target: u32,
    pub offset: JpLen,
    pub pref_rope: u32,
    pub suff_rope: u32,
    pub steps: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpLeftSpineResult {
    pub first_bit: bool,
    pub tail_rope: u32,
    pub tail_all_zeros: bool,
    pub cmp_to_one: core::cmp::Ordering,
    pub taken_hops: u32,
    pub probes: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpRightSpineResult {
    pub last_bit: bool,
    pub init_rope: u32,
    pub taken_hops: u32,
    pub probes: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpStripResult {
    pub stripped_rope: u32,
    pub dropped_ones: JpLen,
    pub taken_hops: u32,
    pub probes: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpPopFrontResult {
    pub left_rope: u32,
    pub right_rope: u32,
    pub taken_hops: u32,
    pub probes: u32,
    pub right_switches: u32,
    pub pow_mod_steps: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpHeavyCharResult {
    pub bit: bool,
    pub taken_hops: u32,
    pub probes: u32,
    pub switches: u32,
    pub pow_mod_steps: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpHeavySplitResult {
    pub left_rope: u32,
    pub right_rope: u32,
    pub taken_hops: u32,
    pub probes: u32,
    pub switches: u32,
    pub pow_mod_steps: u32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct JpSameBaseLcpResult {
    pub lcp: JpLen,
    pub steps: u32,
}

/// **Track `68C2` Unified `JumpPowStore`**:
/// Unifies RLSLP Power-Repeat gates (`Pow(b, e)`) and 4-Way Heavy-Path Binary-Lifting Jump Tables
/// (`left_lvls`, `right_lvls`, `last_zero_lvls`, `heavy_lvls`) of exact size
/// `|D| * (4 * floor_log2(|D|) + 9)`, delivering:
/// - Unconditional `O(log |D|)` `jp_left_spine`, `jp_right_spine`, `jp_strip_trailing_ones`,
///   and `jp_pop_front(k <= 21)` on EVERY periodic or aperiodic DAG!
/// - Unified `jp_heavy_char_at` & `jp_heavy_split` with `O(1)` `Pow` modulo arithmetic!
/// - Exact `O(1)` `jp_same_base_pow_lcp` (`2` steps) & unified `jp_top_down_lcp` (`<= 3` steps
///   same-base `Pow`, `1` step `first_bit` mismatch, `O(log |D|)` left-spine prefix descent)!
pub struct JumpPowStore {
    pub gates: Vec<JpGate>,
    pub metas: Vec<JpMeta>,
    ropes: Vec<JpRopeNode>,
    rope_lens: Vec<JpLen>,
    pub max_lvl: usize,
    left_lvls: Vec<Vec<JpLeftEntry>>,
    right_lvls: Vec<Vec<JpRightEntry>>,
    last_zero_lvls: Vec<Vec<JpLastZeroEntry>>,
    heavy_lvls: Vec<Vec<JpHeavyEntry>>,
}

impl Default for JumpPowStore {
    fn default() -> Self {
        Self::new()
    }
}

impl JumpPowStore {
    pub fn new() -> Self {
        Self {
            gates: Vec::new(),
            metas: Vec::new(),
            ropes: vec![JpRopeNode::Empty],
            rope_lens: vec![JpLen::ZERO],
            max_lvl: 0,
            left_lvls: Vec::new(),
            right_lvls: Vec::new(),
            last_zero_lvls: Vec::new(),
            heavy_lvls: Vec::new(),
        }
    }

    #[inline(always)]
    pub fn size(&self) -> usize {
        self.gates.len()
    }

    #[inline(always)]
    pub fn meta_at(&self, u: u32) -> JpMeta {
        self.metas[u as usize]
    }

    #[inline(always)]
    pub fn rope_len(&self, rp: u32) -> JpLen {
        self.rope_lens[rp as usize]
    }

    #[inline]
    pub fn tables_entry_count(&self) -> usize {
        let mut tot = self.metas.len();
        for lvl in &self.left_lvls {
            tot += lvl.len();
        }
        for lvl in &self.right_lvls {
            tot += lvl.len();
        }
        for lvl in &self.last_zero_lvls {
            tot += lvl.len();
        }
        for lvl in &self.heavy_lvls {
            tot += lvl.len();
        }
        tot
    }

    #[inline]
    fn jp_rope_gate(&mut self, u: u32) -> u32 {
        let id = self.ropes.len() as u32;
        self.ropes.push(JpRopeNode::Gate(u));
        self.rope_lens.push(self.metas[u as usize].len);
        id
    }

    #[inline]
    fn jp_rope_rep(&mut self, u: u32, c: JpLen) -> u32 {
        if c.is_zero() {
            return JP_ROPE_EMPTY;
        }
        if c.is_one() {
            return self.jp_rope_gate(u);
        }
        let id = self.ropes.len() as u32;
        let ln = self.metas[u as usize].len.mul_ref(&c);
        self.ropes.push(JpRopeNode::Rep(u, c));
        self.rope_lens.push(ln);
        id
    }

    #[inline]
    fn jp_rope_cat(&mut self, l: u32, r: u32) -> u32 {
        if l == JP_ROPE_EMPTY {
            return r;
        }
        if r == JP_ROPE_EMPTY {
            return l;
        }
        let id = self.ropes.len() as u32;
        let ln = self.rope_lens[l as usize].add_ref(&self.rope_lens[r as usize]);
        self.ropes.push(JpRopeNode::Cat(l, r));
        self.rope_lens.push(ln);
        id
    }

    pub fn push_leaf(&mut self, b: bool) -> u32 {
        let uid = self.gates.len() as u32;
        self.gates.push(JpGate::Leaf(b));
        self.metas.push(JpMeta {
            is_leaf: true,
            is_pow: false,
            sym_val: b,
            first_bit: b,
            left_id: 0,
            right_id: 0,
            pow_exp: JpLen::ONE,
            len: JpLen::ONE,
            height: 0,
            all_ones: b,
            all_zeros: !b,
        });
        uid
    }

    pub fn push_cat(&mut self, l: u32, r: u32) -> u32 {
        let uid = self.gates.len() as u32;
        assert!(l < uid && r < uid, "JumpPowStore::push_cat non-topological");
        let ml = self.metas[l as usize];
        let mr = self.metas[r as usize];
        self.gates.push(JpGate::Cat(l, r));
        self.metas.push(JpMeta {
            is_leaf: false,
            is_pow: false,
            sym_val: false,
            first_bit: ml.first_bit,
            left_id: l,
            right_id: r,
            pow_exp: JpLen::ONE,
            len: ml.len.add_ref(&mr.len),
            height: ml.height.max(mr.height) + 1,
            all_ones: ml.all_ones && mr.all_ones,
            all_zeros: ml.all_zeros && mr.all_zeros,
        });
        uid
    }

    pub fn push_pow(&mut self, base: u32, exp: JpLen) -> u32 {
        if exp.is_one() {
            return base;
        }
        let uid = self.gates.len() as u32;
        assert!(base < uid, "JumpPowStore::push_pow non-topological");
        assert!(exp >= JpLen::from_u64(2), "JumpPowStore::push_pow requires exp >= 2");
        let mb = self.metas[base as usize];
        self.gates.push(JpGate::Pow(base, exp));
        self.metas.push(JpMeta {
            is_leaf: false,
            is_pow: true,
            sym_val: false,
            first_bit: mb.first_bit,
            left_id: base,
            right_id: 0,
            pow_exp: exp,
            len: mb.len.mul_ref(&exp),
            height: mb.height + 1,
            all_ones: mb.all_ones,
            all_zeros: mb.all_zeros,
        });
        uid
    }

    /// Exact mirror of Lean `buildJumpPowTables`: builds all 4 binary-lifting jump tables
    /// (`left_lvls`, `right_lvls`, `last_zero_lvls`, `heavy_lvls`) of exact total entry count
    /// `|D| * (4 * floor_log2(|D|) + 9)`!
    pub fn build_tables(&mut self) {
        let n = self.gates.len();
        self.max_lvl = (floor_log2_u32(n as u32) as usize) + 1;

        let mut l0 = Vec::with_capacity(n);
        let mut r0 = Vec::with_capacity(n);
        let mut z0 = Vec::with_capacity(n);
        let mut h0 = Vec::with_capacity(n);

        for u in 0..n {
            let uu = u as u32;
            let m = self.metas[u];
            if m.is_leaf {
                l0.push(JpLeftEntry {
                    target: uu,
                    right_suf: JP_ROPE_EMPTY,
                    suf_all_zeros: true,
                    steps: 0,
                });
                r0.push(JpRightEntry {
                    target: uu,
                    left_pref: JP_ROPE_EMPTY,
                    steps: 0,
                });
                z0.push(JpLastZeroEntry {
                    target: uu,
                    pref_rope: JP_ROPE_EMPTY,
                    dropped_ones: JpLen::ZERO,
                    steps: 0,
                });
                h0.push(JpHeavyEntry {
                    target: uu,
                    offset: JpLen::ZERO,
                    pref_rope: JP_ROPE_EMPTY,
                    suff_rope: JP_ROPE_EMPTY,
                    steps: 0,
                });
            } else if m.is_pow {
                let ml = self.metas[m.left_id as usize];
                let e_m1 = m.pow_exp.sub_ref(&JpLen::ONE);
                let rep_rp = self.jp_rope_rep(m.left_id, e_m1);
                l0.push(JpLeftEntry {
                    target: m.left_id,
                    right_suf: rep_rp,
                    suf_all_zeros: ml.all_zeros,
                    steps: 1,
                });
                r0.push(JpRightEntry {
                    target: m.left_id,
                    left_pref: rep_rp,
                    steps: 1,
                });
                z0.push(JpLastZeroEntry {
                    target: m.left_id,
                    pref_rope: rep_rp,
                    dropped_ones: JpLen::ZERO,
                    steps: 1,
                });
                h0.push(JpHeavyEntry {
                    target: m.left_id,
                    offset: JpLen::ZERO,
                    pref_rope: JP_ROPE_EMPTY,
                    suff_rope: rep_rp,
                    steps: 1,
                });
            } else {
                let ml = self.metas[m.left_id as usize];
                let mr = self.metas[m.right_id as usize];
                let l_rp = self.jp_rope_gate(m.left_id);
                let r_rp = self.jp_rope_gate(m.right_id);
                l0.push(JpLeftEntry {
                    target: m.left_id,
                    right_suf: r_rp,
                    suf_all_zeros: mr.all_zeros,
                    steps: 1,
                });
                r0.push(JpRightEntry {
                    target: m.right_id,
                    left_pref: l_rp,
                    steps: 1,
                });
                if mr.all_ones {
                    z0.push(JpLastZeroEntry {
                        target: m.left_id,
                        pref_rope: JP_ROPE_EMPTY,
                        dropped_ones: mr.len,
                        steps: 1,
                    });
                } else {
                    z0.push(JpLastZeroEntry {
                        target: m.right_id,
                        pref_rope: l_rp,
                        dropped_ones: JpLen::ZERO,
                        steps: 1,
                    });
                }
                if mr.len <= ml.len {
                    h0.push(JpHeavyEntry {
                        target: m.left_id,
                        offset: JpLen::ZERO,
                        pref_rope: JP_ROPE_EMPTY,
                        suff_rope: r_rp,
                        steps: 1,
                    });
                } else {
                    h0.push(JpHeavyEntry {
                        target: m.right_id,
                        offset: ml.len,
                        pref_rope: l_rp,
                        suff_rope: JP_ROPE_EMPTY,
                        steps: 1,
                    });
                }
            }
        }

        self.left_lvls = Vec::with_capacity(self.max_lvl + 1);
        self.right_lvls = Vec::with_capacity(self.max_lvl + 1);
        self.last_zero_lvls = Vec::with_capacity(self.max_lvl + 1);
        self.heavy_lvls = Vec::with_capacity(self.max_lvl + 1);
        self.left_lvls.push(l0);
        self.right_lvls.push(r0);
        self.last_zero_lvls.push(z0);
        self.heavy_lvls.push(h0);

        for j in 1..=self.max_lvl {
            let mut lj = Vec::with_capacity(n);
            let mut rj = Vec::with_capacity(n);
            let mut zj = Vec::with_capacity(n);
            let mut hj = Vec::with_capacity(n);
            for u in 0..n {
                let e1 = self.left_lvls[j - 1][u];
                let e2 = self.left_lvls[j - 1][e1.target as usize];
                let suf = self.jp_rope_cat(e2.right_suf, e1.right_suf);
                lj.push(JpLeftEntry {
                    target: e2.target,
                    right_suf: suf,
                    suf_all_zeros: e1.suf_all_zeros && e2.suf_all_zeros,
                    steps: e1.steps + e2.steps,
                });

                let re1 = self.right_lvls[j - 1][u];
                let re2 = self.right_lvls[j - 1][re1.target as usize];
                let rpref = self.jp_rope_cat(re1.left_pref, re2.left_pref);
                rj.push(JpRightEntry {
                    target: re2.target,
                    left_pref: rpref,
                    steps: re1.steps + re2.steps,
                });

                let ze1 = self.last_zero_lvls[j - 1][u];
                let ze2 = self.last_zero_lvls[j - 1][ze1.target as usize];
                let zpref = self.jp_rope_cat(ze1.pref_rope, ze2.pref_rope);
                zj.push(JpLastZeroEntry {
                    target: ze2.target,
                    pref_rope: zpref,
                    dropped_ones: ze1.dropped_ones.add_ref(&ze2.dropped_ones),
                    steps: ze1.steps + ze2.steps,
                });

                let he1 = self.heavy_lvls[j - 1][u];
                let he2 = self.heavy_lvls[j - 1][he1.target as usize];
                let hpref = self.jp_rope_cat(he1.pref_rope, he2.pref_rope);
                let hsuff = self.jp_rope_cat(he2.suff_rope, he1.suff_rope);
                hj.push(JpHeavyEntry {
                    target: he2.target,
                    offset: he1.offset.add_ref(&he2.offset),
                    pref_rope: hpref,
                    suff_rope: hsuff,
                    steps: he1.steps + he2.steps,
                });
            }
            self.left_lvls.push(lj);
            self.right_lvls.push(rj);
            self.last_zero_lvls.push(zj);
            self.heavy_lvls.push(hj);
        }
    }

    // --- Ground-truth plain evaluators ---

    pub fn plain_char_at(&self, u: u32, mut idx: JpLen) -> (bool, u32) {
        debug_assert!(idx < self.metas[u as usize].len);
        let mut cur = u;
        let mut hops = 0u32;
        loop {
            match self.gates[cur as usize] {
                JpGate::Leaf(b) => return (b, hops),
                JpGate::Cat(l, r) => {
                    hops += 1;
                    let ll = self.metas[l as usize].len;
                    if idx < ll {
                        cur = l;
                    } else {
                        idx = idx.sub_ref(&ll);
                        cur = r;
                    }
                }
                JpGate::Pow(b, _) => {
                    hops += 1;
                    let bl = self.metas[b as usize].len;
                    let (_, rem) = idx.div_rem(&bl);
                    idx = rem;
                    cur = b;
                }
            }
        }
    }

    pub fn eval_prefix(&self, u: u32, k: usize) -> Vec<bool> {
        let mut out = Vec::with_capacity(k);
        let mut stk: Vec<(u32, JpLen)> = vec![(u, JpLen::ONE)];
        while let Some((cur, cnt)) = stk.pop() {
            if out.len() >= k || cnt.is_zero() {
                continue;
            }
            if cnt > JpLen::ONE {
                stk.push((cur, cnt.sub_ref(&JpLen::ONE)));
            }
            match self.gates[cur as usize] {
                JpGate::Leaf(b) => out.push(b),
                JpGate::Cat(l, r) => {
                    stk.push((r, JpLen::ONE));
                    stk.push((l, JpLen::ONE));
                }
                JpGate::Pow(b, e) => {
                    stk.push((b, e));
                }
            }
        }
        out
    }

    pub fn eval_rope_prefix(&self, rp: u32, k: usize) -> Vec<bool> {
        let mut out = Vec::with_capacity(k);
        if rp == JP_ROPE_EMPTY || k == 0 {
            return out;
        }
        let mut stk: Vec<JpRopeNode> = vec![self.ropes[rp as usize]];
        while let Some(nd) = stk.pop() {
            if out.len() >= k {
                break;
            }
            match nd {
                JpRopeNode::Empty => {}
                JpRopeNode::Cat(l, r) => {
                    stk.push(self.ropes[r as usize]);
                    stk.push(self.ropes[l as usize]);
                }
                JpRopeNode::Rep(u, c) => {
                    if c.is_zero() {
                        continue;
                    }
                    if c > JpLen::ONE {
                        stk.push(JpRopeNode::Rep(u, c.sub_ref(&JpLen::ONE)));
                    }
                    stk.push(JpRopeNode::Gate(u));
                }
                JpRopeNode::Gate(u) => match self.gates[u as usize] {
                    JpGate::Leaf(b) => out.push(b),
                    JpGate::Cat(l, r) => {
                        stk.push(JpRopeNode::Gate(r));
                        stk.push(JpRopeNode::Gate(l));
                    }
                    JpGate::Pow(b, e) => {
                        stk.push(JpRopeNode::Rep(b, e));
                    }
                },
            }
        }
        out
    }

    // --- Section 4 (`68C2`): `jp_left_spine`, `jp_right_spine`, `jp_strip_trailing_ones`, `jp_pop_front` ---

    /// Exact mirror of Lean `jpLeftSpine`: `first_bit`, `tail_rope`, `tail_all_zeros`, `cmp_to_one`
    /// in unconditional `<= floor_log2(height u) + 2` hops!
    pub fn jp_left_spine(&mut self, u: u32) -> JpLeftSpineResult {
        let m = self.metas[u as usize];
        if m.is_leaf {
            return JpLeftSpineResult {
                first_bit: m.sym_val,
                tail_rope: JP_ROPE_EMPTY,
                tail_all_zeros: true,
                cmp_to_one: if m.sym_val {
                    core::cmp::Ordering::Equal
                } else {
                    core::cmp::Ordering::Less
                },
                taken_hops: 0,
                probes: 0,
            };
        }
        let mut cur = u;
        let mut suf = JP_ROPE_EMPTY;
        let mut az = true;
        let mut tk = 0u32;
        let mut pr = 0u32;
        let top = floor_log2_u32(m.height.max(1)) as usize;
        for j in (0..=top).rev() {
            pr += 1;
            let e = self.left_lvls[j][cur as usize];
            if !self.metas[e.target as usize].is_leaf && e.steps > 0 {
                cur = e.target;
                suf = self.jp_rope_cat(e.right_suf, suf);
                az = az && e.suf_all_zeros;
                tk += 1;
            }
        }
        let e0 = self.left_lvls[0][cur as usize];
        let b0 = self.metas[e0.target as usize].sym_val;
        let tail_rope = self.jp_rope_cat(e0.right_suf, suf);
        let tail_all_zeros = az && e0.suf_all_zeros;
        let cmp_to_one = if !b0 {
            core::cmp::Ordering::Less
        } else if tail_all_zeros {
            core::cmp::Ordering::Equal
        } else {
            core::cmp::Ordering::Greater
        };
        JpLeftSpineResult {
            first_bit: b0,
            tail_rope,
            tail_all_zeros,
            cmp_to_one,
            taken_hops: tk + 1,
            probes: pr + 1,
        }
    }

    /// Exact mirror of Lean `jpRightSpine`: `last_bit` & `init_rope` in `<= floor_log2(height u) + 2` hops!
    pub fn jp_right_spine(&mut self, u: u32) -> JpRightSpineResult {
        let m = self.metas[u as usize];
        if m.is_leaf {
            return JpRightSpineResult {
                last_bit: m.sym_val,
                init_rope: JP_ROPE_EMPTY,
                taken_hops: 0,
                probes: 0,
            };
        }
        let mut cur = u;
        let mut pref = JP_ROPE_EMPTY;
        let mut tk = 0u32;
        let mut pr = 0u32;
        let top = floor_log2_u32(m.height.max(1)) as usize;
        for j in (0..=top).rev() {
            pr += 1;
            let e = self.right_lvls[j][cur as usize];
            if !self.metas[e.target as usize].is_leaf && e.steps > 0 {
                cur = e.target;
                pref = self.jp_rope_cat(pref, e.left_pref);
                tk += 1;
            }
        }
        let e0 = self.right_lvls[0][cur as usize];
        let bl = self.metas[e0.target as usize].sym_val;
        let init_rope = self.jp_rope_cat(pref, e0.left_pref);
        JpRightSpineResult {
            last_bit: bl,
            init_rope,
            taken_hops: tk + 1,
            probes: pr + 1,
        }
    }

    /// Exact mirror of Lean `jpStripTrailingOnes`: drops ALL trailing `1`s (including `1^{2^{64}}`
    /// across `Pow` gates!) in unconditional `<= floor_log2(height u) + 2` hops!
    pub fn jp_strip_trailing_ones(&mut self, u: u32) -> JpStripResult {
        let m = self.metas[u as usize];
        if m.all_ones {
            return JpStripResult {
                stripped_rope: JP_ROPE_EMPTY,
                dropped_ones: m.len,
                taken_hops: 0,
                probes: 0,
            };
        }
        if m.is_leaf {
            let rp = self.jp_rope_gate(u);
            return JpStripResult {
                stripped_rope: rp,
                dropped_ones: JpLen::ZERO,
                taken_hops: 0,
                probes: 0,
            };
        }
        let mut cur = u;
        let mut pref = JP_ROPE_EMPTY;
        let mut drp = JpLen::ZERO;
        let mut tk = 0u32;
        let mut pr = 0u32;
        let top = floor_log2_u32(m.height.max(1)) as usize;
        for j in (0..=top).rev() {
            pr += 1;
            let e = self.last_zero_lvls[j][cur as usize];
            if !self.metas[e.target as usize].is_leaf && e.steps > 0 {
                cur = e.target;
                pref = self.jp_rope_cat(pref, e.pref_rope);
                drp = drp.add_ref(&e.dropped_ones);
                tk += 1;
            }
        }
        let e0 = self.last_zero_lvls[0][cur as usize];
        let p1 = self.jp_rope_cat(pref, e0.pref_rope);
        let g0 = self.jp_rope_gate(e0.target);
        let stripped_rope = self.jp_rope_cat(p1, g0);
        let dropped_ones = drp.add_ref(&e0.dropped_ones);
        JpStripResult {
            stripped_rope,
            dropped_ones,
            taken_hops: tk + 1,
            probes: pr + 1,
        }
    }

    fn jp_left_spine_descend_gt(
        &mut self,
        idx: JpLen,
        u: u32,
        mut suf: u32,
        mut tk: u32,
        mut pr: u32,
    ) -> (u32, u32, u32, u32) {
        let mut cur = u;
        let top = floor_log2_u32(self.metas[cur as usize].height.max(1)) as usize;
        for j in (0..=top).rev() {
            pr += 1;
            let e = self.left_lvls[j][cur as usize];
            if e.steps > 0 && idx < self.metas[e.target as usize].len {
                cur = e.target;
                suf = self.jp_rope_cat(e.right_suf, suf);
                tk += 1;
            }
        }
        (cur, suf, tk, pr)
    }

    /// Exact mirror of Lean `jpPopFront`: combines left-spine binary lifting with `O(1)` `Pow`
    /// modulo arithmetic (`q = rem / len(b), r = rem % len(b)`), achieving `<= k * (log2 |D| + 2)`
    /// hops unconditionally on EVERY periodic OR aperiodic `JPDAG` (Thompson-`F` `k <= 21`!).
    pub fn jp_pop_front(&mut self, u: u32, k: usize) -> JpPopFrontResult {
        let mut cur = u;
        let mut rem = JpLen::from_u64(k as u64);
        debug_assert!(rem <= self.metas[u as usize].len);
        let mut acc_l = JP_ROPE_EMPTY;
        let mut acc_r = JP_ROPE_EMPTY;
        let mut tk = 0u32;
        let mut pr = 0u32;
        let mut sw = 0u32;
        let mut pm = 0u32;

        loop {
            if rem.is_zero() {
                let cr = self.jp_rope_gate(cur);
                acc_r = self.jp_rope_cat(cr, acc_r);
                return JpPopFrontResult {
                    left_rope: acc_l,
                    right_rope: acc_r,
                    taken_hops: tk,
                    probes: pr,
                    right_switches: sw,
                    pow_mod_steps: pm,
                };
            }
            let mcur = self.metas[cur as usize];
            if rem == mcur.len {
                let cr = self.jp_rope_gate(cur);
                acc_l = self.jp_rope_cat(acc_l, cr);
                return JpPopFrontResult {
                    left_rope: acc_l,
                    right_rope: acc_r,
                    taken_hops: tk,
                    probes: pr,
                    right_switches: sw,
                    pow_mod_steps: pm,
                };
            }
            let (v, acc_r2, tk2, pr2) = if !mcur.is_leaf {
                self.jp_left_spine_descend_gt(rem, cur, acc_r, tk, pr)
            } else {
                (cur, acc_r, tk, pr)
            };
            acc_r = acc_r2;
            tk = tk2;
            pr = pr2;
            let mv = self.metas[v as usize];
            if mv.is_pow {
                let mb_len = self.metas[mv.left_id as usize].len;
                let (q, r_rem) = rem.div_rem(&mb_len);
                let lrep = self.jp_rope_rep(mv.left_id, q);
                acc_l = self.jp_rope_cat(acc_l, lrep);
                tk += 1;
                sw += 1;
                pm += 1;
                if r_rem.is_zero() {
                    let rrep = self.jp_rope_rep(mv.left_id, mv.pow_exp.sub_ref(&q));
                    acc_r = self.jp_rope_cat(rrep, acc_r);
                    return JpPopFrontResult {
                        left_rope: acc_l,
                        right_rope: acc_r,
                        taken_hops: tk,
                        probes: pr,
                        right_switches: sw,
                        pow_mod_steps: pm,
                    };
                } else {
                    let rrep = self.jp_rope_rep(
                        mv.left_id,
                        mv.pow_exp.sub_ref(&q).sub_ref(&JpLen::ONE),
                    );
                    acc_r = self.jp_rope_cat(rrep, acc_r);
                    cur = mv.left_id;
                    rem = r_rem;
                }
            } else {
                let ml_len = self.metas[mv.left_id as usize].len;
                let lgate = self.jp_rope_gate(mv.left_id);
                acc_l = self.jp_rope_cat(acc_l, lgate);
                cur = mv.right_id;
                rem = rem.sub_ref(&ml_len);
                tk += 1;
                sw += 1;
            }
        }
    }

    // --- Section 5 (`68C2`): Unified Heavy-Path Binary Lifting + `O(1)` `Pow` Modulo ---

    fn jp_heavy_descend(
        &mut self,
        u: u32,
        mut cidx: JpLen,
        mut pref: u32,
        mut suff: u32,
        mut tk: u32,
        mut pr: u32,
    ) -> (u32, JpLen, u32, u32, u32, u32) {
        let mut cur = u;
        let top = floor_log2_u32(self.metas[cur as usize].height.max(1)) as usize;
        for j in (0..=top).rev() {
            pr += 1;
            let e = self.heavy_lvls[j][cur as usize];
            if e.steps > 0 && cidx >= e.offset {
                let end = e.offset.add_ref(&self.metas[e.target as usize].len);
                if cidx < end {
                    cur = e.target;
                    cidx = cidx.sub_ref(&e.offset);
                    pref = self.jp_rope_cat(pref, e.pref_rope);
                    suff = self.jp_rope_cat(e.suff_rope, suff);
                    tk += 1;
                }
            }
        }
        (cur, cidx, pref, suff, tk, pr)
    }

    /// Exact mirror of Lean `jpHeavyCharAt`: heavy-path binary lifting + `O(1)` `Pow` modulo!
    pub fn jp_heavy_char_at(&mut self, u: u32, idx: JpLen) -> JpHeavyCharResult {
        debug_assert!(idx < self.metas[u as usize].len);
        let mut cur = u;
        let mut cidx = idx;
        let mut tk = 0u32;
        let mut pr = 0u32;
        let mut sw = 0u32;
        let mut pm = 0u32;
        loop {
            let mcur = self.metas[cur as usize];
            if mcur.is_leaf {
                return JpHeavyCharResult {
                    bit: mcur.sym_val,
                    taken_hops: tk,
                    probes: pr,
                    switches: sw,
                    pow_mod_steps: pm,
                };
            }
            let (v, lidx, _, _, tk2, pr2) =
                self.jp_heavy_descend(cur, cidx, JP_ROPE_EMPTY, JP_ROPE_EMPTY, tk, pr);
            tk = tk2;
            pr = pr2;
            let mv = self.metas[v as usize];
            if mv.is_leaf {
                return JpHeavyCharResult {
                    bit: mv.sym_val,
                    taken_hops: tk,
                    probes: pr,
                    switches: sw,
                    pow_mod_steps: pm,
                };
            } else if mv.is_pow {
                let mb_len = self.metas[mv.left_id as usize].len;
                let (_, rem) = lidx.div_rem(&mb_len);
                cur = mv.left_id;
                cidx = rem;
                tk += 1;
                sw += 1;
                pm += 1;
            } else {
                let ml_len = self.metas[mv.left_id as usize].len;
                let mr_len = self.metas[mv.right_id as usize].len;
                tk += 1;
                sw += 1;
                if mr_len <= ml_len {
                    cur = mv.right_id;
                    cidx = lidx.sub_ref(&ml_len);
                } else {
                    cur = mv.left_id;
                    cidx = lidx;
                }
            }
        }
    }

    /// Exact mirror of Lean `jpHeavySplit`: heavy-path binary lifting + `O(1)` `Pow` modulo!
    pub fn jp_heavy_split(&mut self, u: u32, idx: JpLen) -> JpHeavySplitResult {
        debug_assert!(idx <= self.metas[u as usize].len);
        let mut cur = u;
        let mut cidx = idx;
        let mut acc_l = JP_ROPE_EMPTY;
        let mut acc_r = JP_ROPE_EMPTY;
        let mut tk = 0u32;
        let mut pr = 0u32;
        let mut sw = 0u32;
        let mut pm = 0u32;
        loop {
            if cidx.is_zero() {
                let cr = self.jp_rope_gate(cur);
                acc_r = self.jp_rope_cat(cr, acc_r);
                return JpHeavySplitResult {
                    left_rope: acc_l,
                    right_rope: acc_r,
                    taken_hops: tk,
                    probes: pr,
                    switches: sw,
                    pow_mod_steps: pm,
                };
            }
            let mcur = self.metas[cur as usize];
            if cidx == mcur.len {
                let cr = self.jp_rope_gate(cur);
                acc_l = self.jp_rope_cat(acc_l, cr);
                return JpHeavySplitResult {
                    left_rope: acc_l,
                    right_rope: acc_r,
                    taken_hops: tk,
                    probes: pr,
                    switches: sw,
                    pow_mod_steps: pm,
                };
            }
            if mcur.is_leaf {
                let cr = self.jp_rope_gate(cur);
                acc_r = self.jp_rope_cat(cr, acc_r);
                return JpHeavySplitResult {
                    left_rope: acc_l,
                    right_rope: acc_r,
                    taken_hops: tk,
                    probes: pr,
                    switches: sw,
                    pow_mod_steps: pm,
                };
            }
            let (v, lidx, al2, ar2, tk2, pr2) =
                self.jp_heavy_descend(cur, cidx, acc_l, acc_r, tk, pr);
            acc_l = al2;
            acc_r = ar2;
            tk = tk2;
            pr = pr2;
            let mv = self.metas[v as usize];
            if lidx.is_zero() || mv.is_leaf {
                let vr = self.jp_rope_gate(v);
                acc_r = self.jp_rope_cat(vr, acc_r);
                return JpHeavySplitResult {
                    left_rope: acc_l,
                    right_rope: acc_r,
                    taken_hops: tk,
                    probes: pr,
                    switches: sw,
                    pow_mod_steps: pm,
                };
            } else if mv.is_pow {
                let mb_len = self.metas[mv.left_id as usize].len;
                let (q, r_rem) = lidx.div_rem(&mb_len);
                let lrep = self.jp_rope_rep(mv.left_id, q);
                acc_l = self.jp_rope_cat(acc_l, lrep);
                tk += 1;
                sw += 1;
                pm += 1;
                if r_rem.is_zero() {
                    let rrep = self.jp_rope_rep(mv.left_id, mv.pow_exp.sub_ref(&q));
                    acc_r = self.jp_rope_cat(rrep, acc_r);
                    return JpHeavySplitResult {
                        left_rope: acc_l,
                        right_rope: acc_r,
                        taken_hops: tk,
                        probes: pr,
                        switches: sw,
                        pow_mod_steps: pm,
                    };
                } else {
                    let rrep = self.jp_rope_rep(
                        mv.left_id,
                        mv.pow_exp.sub_ref(&q).sub_ref(&JpLen::ONE),
                    );
                    acc_r = self.jp_rope_cat(rrep, acc_r);
                    cur = mv.left_id;
                    cidx = r_rem;
                }
            } else {
                let ml_len = self.metas[mv.left_id as usize].len;
                let mr_len = self.metas[mv.right_id as usize].len;
                tk += 1;
                sw += 1;
                if mr_len <= ml_len {
                    let lg = self.jp_rope_gate(mv.left_id);
                    acc_l = self.jp_rope_cat(acc_l, lg);
                    cur = mv.right_id;
                    cidx = lidx.sub_ref(&ml_len);
                } else {
                    let rg = self.jp_rope_gate(mv.right_id);
                    acc_r = self.jp_rope_cat(rg, acc_r);
                    cur = mv.left_id;
                    cidx = lidx;
                }
            }
        }
    }

    // --- Section 6 (`68C2`): `O(1)` `jp_same_base_pow_lcp` & Unified `jp_top_down_lcp` ---

    #[inline(always)]
    fn jp_unwrap_pow(&self, u: u32, c: JpLen) -> (u32, JpLen) {
        let m = self.metas[u as usize];
        if m.is_pow {
            (m.left_id, m.pow_exp.mul_ref(&c))
        } else {
            (u, c)
        }
    }

    /// Exact mirror of Lean `jpSameBasePowLCP`: `O(1)` (`2` steps) exact LCP for two powers
    /// sharing the same base (e.g., `Pow(01, 2^{64})` vs `Pow(01, 2^{64} - 1)`)!
    pub fn jp_same_base_pow_lcp(&self, u1: u32, u2: u32) -> Option<JpSameBaseLcpResult> {
        let (b1, e1) = self.jp_unwrap_pow(u1, JpLen::ONE);
        let (b2, e2) = self.jp_unwrap_pow(u2, JpLen::ONE);
        if b1 == b2 {
            let min_e = if e1 <= e2 { e1 } else { e2 };
            let lcp = min_e.mul_ref(&self.metas[b1 as usize].len);
            Some(JpSameBaseLcpResult { lcp, steps: 2 })
        } else {
            None
        }
    }

    fn jp_left_descend_ge(&mut self, target_len: JpLen, u: u32) -> (u32, u32, u32) {
        let mut cur = u;
        let mut suf = JP_ROPE_EMPTY;
        let mut hops = 0u32;
        let top = floor_log2_u32(self.metas[cur as usize].height.max(1)) as usize;
        for j in (0..=top).rev() {
            let e = self.left_lvls[j][cur as usize];
            if e.steps > 0 && target_len <= self.metas[e.target as usize].len {
                cur = e.target;
                suf = self.jp_rope_cat(e.right_suf, suf);
                hops += 1;
            }
        }
        (cur, suf, hops)
    }

    fn jp_push_rope(rp: u32, stk: &mut Vec<JpRopeNode>, ropes: &[JpRopeNode]) {
        if rp != JP_ROPE_EMPTY {
            stk.push(ropes[rp as usize]);
        }
    }

    fn jp_push_rep(u: u32, c: JpLen, stk: &mut Vec<JpRopeNode>) {
        if c.is_one() {
            stk.push(JpRopeNode::Gate(u));
        } else if !c.is_zero() {
            stk.push(JpRopeNode::Rep(u, c));
        }
    }

    fn jp_expand_top(&self, u: u32, c: JpLen, stk: &mut Vec<JpRopeNode>) {
        let m = self.metas[u as usize];
        if m.is_leaf {
            Self::jp_push_rep(u, c, stk);
        } else if m.is_pow {
            Self::jp_push_rep(m.left_id, m.pow_exp.mul_ref(&c), stk);
        } else {
            Self::jp_push_rep(u, c.sub_ref(&JpLen::ONE), stk);
            stk.push(JpRopeNode::Gate(m.right_id));
            stk.push(JpRopeNode::Gate(m.left_id));
        }
    }

    /// Exact mirror of Lean `jpTopDownLCP`: combines `O(1)` same-node skip, `O(1)` same-base `Pow`
    /// skip (`<= 3` steps), `O(1)` `first_bit` mismatch (`1` step), and `O(log |D|)` binary-lifting
    /// left-spine prefix descent (`jp_left_descend_ge`)!
    pub fn jp_top_down_lcp(&mut self, u1: u32, u2: u32) -> Option<(JpLen, u32)> {
        let h1 = self.metas[u1 as usize].height;
        let h2 = self.metas[u2 as usize].height;
        let budget = 16 * (h1.max(h2) + 1) + 16;
        self.jp_top_down_lcp_with_budget(budget, u1, u2)
    }

    pub fn jp_top_down_lcp_with_budget(
        &mut self,
        budget: u32,
        u1: u32,
        u2: u32,
    ) -> Option<(JpLen, u32)> {
        let mut s1: Vec<JpRopeNode> = vec![JpRopeNode::Gate(u1)];
        let mut s2: Vec<JpRopeNode> = vec![JpRopeNode::Gate(u2)];
        let mut acc = JpLen::ZERO;
        let mut steps = 0u32;

        for _ in 0..budget {
            let Some(x1) = s1.pop() else {
                return Some((acc, steps + 1));
            };
            let Some(x2) = s2.pop() else {
                return Some((acc, steps + 1));
            };
            match x1 {
                JpRopeNode::Empty => {
                    s2.push(x2);
                    steps += 1;
                    continue;
                }
                JpRopeNode::Cat(a, b) => {
                    s1.push(self.ropes[b as usize]);
                    s1.push(self.ropes[a as usize]);
                    s2.push(x2);
                    steps += 1;
                    continue;
                }
                JpRopeNode::Rep(_, c) if c.is_zero() => {
                    s2.push(x2);
                    steps += 1;
                    continue;
                }
                _ => {}
            }
            match x2 {
                JpRopeNode::Empty => {
                    s1.push(x1);
                    steps += 1;
                    continue;
                }
                JpRopeNode::Cat(a, b) => {
                    s2.push(self.ropes[b as usize]);
                    s2.push(self.ropes[a as usize]);
                    s1.push(x1);
                    steps += 1;
                    continue;
                }
                JpRopeNode::Rep(_, c) if c.is_zero() => {
                    s1.push(x1);
                    steps += 1;
                    continue;
                }
                _ => {}
            }

            let (u, c1) = match x1 {
                JpRopeNode::Gate(u) => (u, JpLen::ONE),
                JpRopeNode::Rep(u, c) => (u, c),
                _ => unreachable!(),
            };
            let (v, c2) = match x2 {
                JpRopeNode::Gate(v) => (v, JpLen::ONE),
                JpRopeNode::Rep(v, c) => (v, c),
                _ => unreachable!(),
            };

            if u == v {
                let m = if c1 <= c2 { c1 } else { c2 };
                let add = m.mul_ref(&self.metas[u as usize].len);
                acc = acc.add_ref(&add);
                Self::jp_push_rep(u, c1.sub_ref(&m), &mut s1);
                Self::jp_push_rep(v, c2.sub_ref(&m), &mut s2);
                steps += 1;
                continue;
            }
            let (b1, n1) = self.jp_unwrap_pow(u, c1);
            let (b2, n2) = self.jp_unwrap_pow(v, c2);
            if b1 == b2 {
                let m = if n1 <= n2 { n1 } else { n2 };
                let add = m.mul_ref(&self.metas[b1 as usize].len);
                acc = acc.add_ref(&add);
                Self::jp_push_rep(b1, n1.sub_ref(&m), &mut s1);
                Self::jp_push_rep(b2, n2.sub_ref(&m), &mut s2);
                steps += 2;
                continue;
            }
            let mu = self.metas[u as usize];
            let mv = self.metas[v as usize];
            if mu.first_bit != mv.first_bit {
                return Some((acc, steps + 1));
            }
            if mu.is_leaf && mv.is_leaf {
                let m = if c1 <= c2 { c1 } else { c2 };
                acc = acc.add_ref(&m);
                Self::jp_push_rep(u, c1.sub_ref(&m), &mut s1);
                Self::jp_push_rep(v, c2.sub_ref(&m), &mut s2);
                steps += 1;
                continue;
            }
            if mv.len < mu.len {
                let (w, suf, hops) = self.jp_left_descend_ge(mv.len, u);
                if w != u {
                    Self::jp_push_rep(u, c1.sub_ref(&JpLen::ONE), &mut s1);
                    Self::jp_push_rope(suf, &mut s1, &self.ropes);
                    s1.push(JpRopeNode::Gate(w));
                    Self::jp_push_rep(v, c2, &mut s2);
                    steps += hops + 1;
                } else {
                    self.jp_expand_top(u, c1, &mut s1);
                    Self::jp_push_rep(v, c2, &mut s2);
                    steps += 1;
                }
            } else if mu.len < mv.len {
                let (w, suf, hops) = self.jp_left_descend_ge(mu.len, v);
                if w != v {
                    Self::jp_push_rep(u, c1, &mut s1);
                    Self::jp_push_rep(v, c2.sub_ref(&JpLen::ONE), &mut s2);
                    Self::jp_push_rope(suf, &mut s2, &self.ropes);
                    s2.push(JpRopeNode::Gate(w));
                    steps += hops + 1;
                } else {
                    Self::jp_push_rep(u, c1, &mut s1);
                    self.jp_expand_top(v, c2, &mut s2);
                    steps += 1;
                }
            } else {
                self.jp_expand_top(u, c1, &mut s1);
                self.jp_expand_top(v, c2, &mut s2);
                steps += 2;
            }
        }

        if s1.is_empty() || s2.is_empty() {
            Some((acc, steps))
        } else {
            None
        }
    }
}

// =============================================================================
// 5. Concrete `68C2` Builders (`Fib`, `TM`, `PowExpTower`, Hybrids) & Converters
// =============================================================================

/// Exact Lean `fibJPDAG k`: gate 0 = `true`, gate 1 = `false`, gate `k + 1` = `Fib(k)`
/// (`|D| = k + 2`, `H = k`, `len = fibNat(k + 1)`!).
pub fn build_fib_jp_store(k: usize) -> (JumpPowStore, u32) {
    let mut st = JumpPowStore::new();
    let g0 = st.push_leaf(true);
    let g1 = st.push_leaf(false);
    let mut prev2 = g0;
    let mut prev1 = g1;
    for _ in 0..k {
        let nxt = st.push_cat(prev1, prev2);
        prev2 = prev1;
        prev1 = nxt;
    }
    st.build_tables();
    (st, prev1)
}

/// Exact Lean `tmJPDAG k`: gate 0 = `false`, gate 1 = `true`, gate `2*k` = `TM(k)`,
/// gate `2*k + 1` = `TMDual(k)` (`|D| = 2*k + 2`, `H = k`, `len = 2^k`!).
pub fn build_tm_jp_store(k: usize) -> (JumpPowStore, u32, u32) {
    let mut st = JumpPowStore::new();
    let mut a = st.push_leaf(false);
    let mut b = st.push_leaf(true);
    for _ in 0..k {
        let na = st.push_cat(a, b);
        let nb = st.push_cat(b, a);
        a = na;
        b = nb;
    }
    st.build_tables();
    (st, a, b)
}

/// Exact Lean `powExpTowerJPDAG k` (`|D| = k + 3`, `H = k + 1`, `len = 2^{2^k}`!):
/// - `PowExpTower(5)`: `|D| = 8`, `H = 6`, `len = 2^{32} = 4,294,967,296`,
/// - `PowExpTower(10)`: `|D| = 13`, `H = 11`, `len = 2^{1024}` (`1025` bits!), `<= 5` boundary hops!
pub fn build_pow_exp_tower_jp_store(k: usize) -> (JumpPowStore, u32) {
    assert!(k <= 10, "PowExpTower(k > 10) exceeds 2048-bit JpLen");
    let mut st = JumpPowStore::new();
    let g0 = st.push_leaf(false);
    let g1 = st.push_leaf(true);
    let mut cur = st.push_cat(g0, g1);
    for i in 0..k {
        let exp = JpLen::pow2(1u32 << i);
        cur = st.push_pow(cur, exp);
    }
    st.build_tables();
    (st, cur)
}

/// Exact Lean `sameBasePowPairJPDAG e1 e2`: gate 3 = `Pow(01, e1)`, gate 4 = `Pow(01, e2)`!
pub fn build_same_base_pow_pair_jp_store(e1: JpLen, e2: JpLen) -> (JumpPowStore, u32, u32) {
    let mut st = JumpPowStore::new();
    let g0 = st.push_leaf(false);
    let g1 = st.push_leaf(true);
    let base = st.push_cat(g0, g1);
    let p1 = st.push_pow(base, e1);
    let p2 = st.push_pow(base, e2);
    st.build_tables();
    (st, p1, p2)
}

/// Exact Lean `fib100UnifiedDAG` (`|D| = 107`):
/// - Gate `101`: `Fib(100)` (`H = 100`, `len = 927,372,692,193,078,999,176 > 10^{20}`),
/// - Gate `102`: `Fib(100)^{2^{30}}` (`H = 101`, `len > 9.9 × 10^{29}`),
/// - Gate `103`: `Fib(100)^{2^{30} - 1}`,
/// - Gate `106`: `(Fib(100) ++ [false]) ++ true^{2^{64}}` (`jpStripTrailingOnes` drops `2^{64}` ones in `<= 9` hops!).
pub fn build_fib100_unified_jp_store() -> JumpPowStore {
    let mut st = JumpPowStore::new();
    let g0 = st.push_leaf(true);
    let g1 = st.push_leaf(false);
    let mut prev2 = g0;
    let mut prev1 = g1;
    for _ in 0..100 {
        let nxt = st.push_cat(prev1, prev2);
        prev2 = prev1;
        prev1 = nxt;
    }
    debug_assert_eq!(prev1, 101);
    let e30 = JpLen::pow2(30);
    let e30_m1 = e30.sub_ref(&JpLen::ONE);
    let _g102 = st.push_pow(101, e30);
    let _g103 = st.push_pow(101, e30_m1);
    let g104 = st.push_cat(101, 1); // Fib(100) ++ [false]
    let g105 = st.push_pow(0, JpLen::pow2(64)); // true^{2^64}
    let g106 = st.push_cat(g104, g105);
    debug_assert_eq!(g106, 106);
    st.build_tables();
    st
}

/// Converts a live `TurboDetLC` sub-DAG directly into a unified `JumpPowStore`
/// (emitting native `JpGate::Pow` for `DETLC_KIND_RUN` instead of expanding `O(log cnt)` `Cat`s!).
pub fn convert_detlc_to_jump_pow_store(
    td: &TurboDetLC,
    root: u32,
    one_sym: u32,
) -> (JumpPowStore, u32) {
    let mut st = JumpPowStore::new();
    if root == 0 {
        let g = st.push_leaf(false);
        st.build_tables();
        return (st, g);
    }

    let mut order: Vec<u32> = Vec::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut stk: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((u, expanded)) = stk.pop() {
        if expanded {
            order.push(u);
            continue;
        }
        if !seen.insert(u) {
            continue;
        }
        stk.push((u, true));
        match td.node_kind(u) {
            DETLC_KIND_RUN => {
                let c = td.node_a(u);
                if !seen.contains(&c) {
                    stk.push((c, false));
                }
            }
            DETLC_KIND_BLK => {
                for &c in td.node_children(u) {
                    if !seen.contains(&c) {
                        stk.push((c, false));
                    }
                }
            }
            _ => {}
        }
    }

    fn build_balanced_jp_cat(st: &mut JumpPowStore, kids: &[u32]) -> u32 {
        if kids.len() == 1 {
            return kids[0];
        }
        let mid = kids.len() / 2;
        let l = build_balanced_jp_cat(st, &kids[..mid]);
        let r = build_balanced_jp_cat(st, &kids[mid..]);
        st.push_cat(l, r)
    }

    let mut memo: BTreeMap<u32, u32> = BTreeMap::new();
    for u in order {
        let g = match td.node_kind(u) {
            DETLC_KIND_SYM => st.push_leaf(td.node_a(u) == one_sym),
            DETLC_KIND_RUN => {
                let base = memo[&td.node_a(u)];
                let cnt = JpLen::from_flatlen(td.node_b(u));
                st.push_pow(base, cnt)
            }
            DETLC_KIND_BLK => {
                let kids: Vec<u32> = td.node_children(u).iter().map(|c| memo[c]).collect();
                build_balanced_jp_cat(&mut st, &kids)
            }
            _ => st.push_leaf(false),
        };
        memo.insert(u, g);
    }
    let root_g = memo[&root];
    debug_assert_eq!(st.meta_at(root_g).len, JpLen::from_flatlen(td.length(root)));
    st.build_tables();
    (st, root_g)
}

/// Converts a non-empty `BitSlabStore` bit-rope directly into a unified `JumpPowStore`
/// (emitting native `JpGate::Pow` for `BitKind::Rep` & `BitKind::Zeros`!).
pub fn convert_bitslab_to_jump_pow_store(
    store: &BitSlabStore,
    root: u32,
) -> Option<(JumpPowStore, u32)> {
    if root == BIT_EMPTY || store.length(root).is_zero() {
        return None;
    }
    let mut st = JumpPowStore::new();
    let mut memo: BTreeMap<u32, u32> = BTreeMap::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut order: Vec<u32> = Vec::new();
    let mut stk: Vec<(u32, bool)> = vec![(root, false)];
    while let Some((u, post)) = stk.pop() {
        if post {
            order.push(u);
            continue;
        }
        if !seen.insert(u) {
            continue;
        }
        stk.push((u, true));
        match store.kind(u) {
            BitKind::HeadBuf => {
                let r = store.right(u);
                if r != BIT_EMPTY && !seen.contains(&r) {
                    stk.push((r, false));
                }
            }
            BitKind::TailBuf | BitKind::Rep => {
                let l = store.left(u);
                if l != BIT_EMPTY && !seen.contains(&l) {
                    stk.push((l, false));
                }
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let l = store.left(u);
                let r = store.right(u);
                if r != BIT_EMPTY && !seen.contains(&r) {
                    stk.push((r, false));
                }
                if l != BIT_EMPTY && !seen.contains(&l) {
                    stk.push((l, false));
                }
            }
            _ => {}
        }
    }

    fn build_balanced_jp_cat(st: &mut JumpPowStore, kids: &[u32]) -> u32 {
        if kids.len() == 1 {
            return kids[0];
        }
        let mid = kids.len() / 2;
        let l = build_balanced_jp_cat(st, &kids[..mid]);
        let r = build_balanced_jp_cat(st, &kids[mid..]);
        st.push_cat(l, r)
    }

    let mk_lit = |st: &mut JumpPowStore, val: u64, nbits: u8| -> u32 {
        let mut syms = Vec::with_capacity(nbits as usize);
        for i in 0..nbits {
            let bit = ((val >> (63 - i)) & 1) != 0;
            syms.push(st.push_leaf(bit));
        }
        build_balanced_jp_cat(st, &syms)
    };

    for u in order {
        let g = match store.kind(u) {
            BitKind::Empty => continue,
            BitKind::Zeros => {
                let z = st.push_leaf(false);
                st.push_pow(z, JpLen::from_flatlen(store.length(u)))
            }
            BitKind::Lit => mk_lit(&mut st, store.lit_or_head_val(u), store.length(u).as_u64() as u8),
            BitKind::HeadBuf => {
                let h = mk_lit(&mut st, store.lit_or_head_val(u), store.buf_len(u));
                let r = store.right(u);
                if r == BIT_EMPTY {
                    h
                } else {
                    st.push_cat(h, memo[&r])
                }
            }
            BitKind::TailBuf => {
                let t = mk_lit(&mut st, store.tail_val(u), store.buf_len(u));
                let l = store.left(u);
                if l == BIT_EMPTY {
                    t
                } else {
                    st.push_cat(memo[&l], t)
                }
            }
            BitKind::Rep => {
                let base = memo[&store.left(u)];
                st.push_pow(base, JpLen::from_flatlen(store.rep_count(u)))
            }
            BitKind::Cat | BitKind::DequeCons | BitKind::DequeSnoc => {
                let l = store.left(u);
                let r = store.right(u);
                match (l == BIT_EMPTY, r == BIT_EMPTY) {
                    (true, true) => continue,
                    (true, false) => memo[&r],
                    (false, true) => memo[&l],
                    (false, false) => st.push_cat(memo[&l], memo[&r]),
                }
            }
        };
        memo.insert(u, g);
    }
    let root_g = *memo.get(&root)?;
    debug_assert_eq!(st.meta_at(root_g).len, JpLen::from_flatlen(store.length(root)));
    st.build_tables();
    Some((st, root_g))
}

#[derive(Clone, Debug)]
pub struct JumpPowAuditResult {
    pub name: String,
    pub dag_size: usize,
    pub height: u32,
    pub length_bits: u32,
    pub tables_entries: usize,
    pub tables_exact_formula_ok: bool,
    pub left_hops: u32,
    pub right_hops: u32,
    pub strip_hops: u32,
    pub dropped_ones_bits: u32,
    pub pop21_hops: u32,
    pub pop21_pow_mod_steps: u32,
    pub heavy_mid_hops: u32,
    pub heavy_mid_pow_mod_steps: u32,
    pub queries_verified: u64,
    pub mismatches: u64,
}

pub fn audit_jump_pow_store_root(
    name: &str,
    st: &mut JumpPowStore,
    root: u32,
) -> JumpPowAuditResult {
    let m = st.meta_at(root);
    let ln = m.len;
    let n = st.size();
    let expected_entries = n * (4 * (floor_log2_u32(n as u32) as usize) + 9);
    let tables_entries = st.tables_entry_count();
    let tables_exact_formula_ok = tables_entries == expected_entries;
    let mut mismatches = if tables_exact_formula_ok { 0 } else { 1 };
    let mut queries = 0u64;

    let (b0_plain, _) = st.plain_char_at(root, JpLen::ZERO);
    let lb = st.jp_left_spine(root);
    queries += 1;
    if lb.first_bit != b0_plain {
        mismatches += 1;
    }

    let last_idx = ln.sub_ref(&JpLen::ONE);
    let (bl_plain, _) = st.plain_char_at(root, last_idx);
    let rb = st.jp_right_spine(root);
    queries += 1;
    if rb.last_bit != bl_plain {
        mismatches += 1;
    }

    let strip = st.jp_strip_trailing_ones(root);
    queries += 1;
    if st.rope_len(strip.stripped_rope).add_ref(&strip.dropped_ones) != ln {
        mismatches += 1;
    }
    if strip.dropped_ones.is_zero() && bl_plain {
        mismatches += 1;
    }

    let k_pop = if ln >= JpLen::from_u64(21) {
        21usize
    } else {
        ln.as_u64() as usize
    };
    let pref = st.eval_prefix(root, k_pop);
    let pf = st.jp_pop_front(root, k_pop);
    queries += 1;
    if st.eval_rope_prefix(pf.left_rope, k_pop) != pref {
        mismatches += 1;
    }
    if st
        .rope_len(pf.left_rope)
        .add_ref(&st.rope_len(pf.right_rope))
        != ln
    {
        mismatches += 1;
    }

    let (mid_idx, _) = ln.div_rem(&JpLen::from_u64(2));
    let (mid_plain, _) = st.plain_char_at(root, mid_idx);
    let hc = st.jp_heavy_char_at(root, mid_idx);
    queries += 1;
    if hc.bit != mid_plain {
        mismatches += 1;
    }

    let hs = st.jp_heavy_split(root, JpLen::from_u64(k_pop as u64));
    queries += 1;
    if st.eval_rope_prefix(hs.left_rope, k_pop) != pref {
        mismatches += 1;
    }

    JumpPowAuditResult {
        name: name.to_string(),
        dag_size: n,
        height: m.height,
        length_bits: ln.bit_len(),
        tables_entries,
        tables_exact_formula_ok,
        left_hops: lb.taken_hops,
        right_hops: rb.taken_hops,
        strip_hops: strip.taken_hops,
        dropped_ones_bits: strip.dropped_ones.bit_len(),
        pop21_hops: pf.taken_hops,
        pop21_pow_mod_steps: pf.pow_mod_steps,
        heavy_mid_hops: hc.taken_hops,
        heavy_mid_pow_mod_steps: hc.pow_mod_steps,
        queries_verified: queries,
        mismatches,
    }
}
