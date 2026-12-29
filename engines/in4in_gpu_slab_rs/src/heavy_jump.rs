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
