#![forbid(unsafe_code)]
//! Sprint 74 — Track 74B1: Highway #11 (`Plandowski Periodic Q^m-Motif Coalescing +
//! Single-Query Multi-Visit Clause-Split Microscope ΔC_1q & ΔC_1cut`) Compiled Safe-Rust
//! (`-C opt-level=3`, ZERO `unsafe`, ZERO external crates) `50,000`-Unique-Term Hunter
//! + NEW Weapon 19 (`AntiH11_SingleQuery_MultiVisit_ClauseSplit_Hunter`)!
//!
//! Direct Major `v5.0` Lemma B1-A Falsifier/Prover:
//!   1. **Upgrade 4 (Plandowski Periodic `Q^m`-Motif Coalescing — 100% Sound, Zero Extrapolation)**:
//!      - Unified `Clause11`: covers proven consecutive integers `m in [m_lo, m_hi]` for BOTH:
//!          * Mode A (Linear `Q_out^m`, including `m_out = 0` offset shifts), AND
//!          * Mode B (Periodic Exponential Tail `out(m) = B . Q^m . S . R^{e(m)}` via `tail_r` + `motif_tails`).
//!      - Collapses Track 73B1 Mechanism #2 (`w14_xover_lifo_1081`, `min109_Qm`, `w14_xover_fifo_1406`)
//!        from `16..27` clauses down to `O(1)` (`<= 7`) with bit-exact parity!
//!   2. **Single-Query & Single-Cut Multi-Visit Microscope (`ΔC_1q` & `ΔC_1cut`)**:
//!      - Instruments EVERY live `PN` query `t` AND EVERY individual cut evaluation `c`:
//!          * `ΔC_1q_coal(t, w)` / `ΔC_1q_raw(t, w)` & `ΔC_1q_total_coal(t)` / `ΔC_1q_total_raw(t)`
//!          * `ΔC_1cut_coal(t, c, w)` / `ΔC_1cut_raw(t, c, w)`
//!          * `visits_1q(t, w)` / `visits_1cut(t, c, w)`
//!          * `distinct_hit_1q(t, w)` / `distinct_st_hit_1q(t, w)` / `distinct_st_hit_1cut(t, c, w)`
//!   3. **NEW Weapon 19 (`F17`: `AntiH11_SingleQuery_MultiVisit_ClauseSplit_Hunter`, 8 sub-modes)**:
//!      - Explicitly hunts closed UTLCs that visit the SAME wire `w` `2^k` times along distinct
//!        `some = true` clauses inside ONE cut / ONE `PN` query (including direct `59`-node
//!        triangular staircase amplification, `C2^k` iterated composition, `C2_self`/`C3_self`
//!        multi-share towers, Thue-Morse non-periodic self-visits, and `ΔC_1cut`-fitness evolution)!
//!
//! Strictly isolated inside:
//!   `sprint_74/02_highway11_qm_motif_and_single_query_clause_split_v50/`
//!
//! Compile:
//!   `rustc -C opt-level=3 -C codegen-units=4 highway11_50k_delta1q_hunter.rs -o highway11_50k_delta1q_hunter.exe`

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::thread;
use std::time::Instant;

// =============================================================================
// 1. DE BRUIJN CLOSED-UTLC AST + JSON PARSER + CORE COMBINATORS
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Term {
    Var(u32),
    Lam(Box<Term>),
    App(Box<Term>, Box<Term>),
}

fn lam(b: Term) -> Term { Term::Lam(Box::new(b)) }
fn lams(n: u32, mut b: Term) -> Term { for _ in 0..n { b = lam(b); } b }
fn app(f: Term, a: Term) -> Term { Term::App(Box::new(f), Box::new(a)) }
fn apps(mut f: Term, xs: &[Term]) -> Term { for x in xs { f = app(f, x.clone()); } f }

fn shift_db(t: &Term, d: i32, cutoff: u32) -> Term {
    match t {
        Term::Var(k) => if *k >= cutoff { Term::Var((*k as i32 + d) as u32) } else { Term::Var(*k) },
        Term::Lam(b) => lam(shift_db(b, d, cutoff + 1)),
        Term::App(f, a) => app(shift_db(f, d, cutoff), shift_db(a, d, cutoff)),
    }
}
fn lift_db(t: &Term, d: u32) -> Term { if d == 0 { t.clone() } else { shift_db(t, d as i32, 0) } }
fn is_closed_at(t: &Term, depth: u32) -> bool {
    match t {
        Term::Var(k) => *k < depth,
        Term::Lam(b) => is_closed_at(b, depth + 1),
        Term::App(f, a) => is_closed_at(f, depth) && is_closed_at(a, depth),
    }
}
fn is_closed(t: &Term) -> bool { is_closed_at(t, 0) }
fn ast_size(t: &Term) -> usize {
    match t {
        Term::Var(_) => 1,
        Term::Lam(b) => 1 + ast_size(b),
        Term::App(f, a) => 1 + ast_size(f) + ast_size(a),
    }
}
fn lam_depth(t: &Term, d: i64) -> i64 {
    match t {
        Term::Var(_) => d,
        Term::Lam(b) => lam_depth(b, d + 1),
        Term::App(f, a) => lam_depth(f, d).max(lam_depth(a, d)),
    }
}
fn term_to_py_json(t: &Term, out: &mut String) {
    match t {
        Term::Var(k) => out.push_str(&k.to_string()),
        Term::Lam(b) => { out.push('['); term_to_py_json(b, out); out.push(']'); }
        Term::App(f, a) => { out.push('['); term_to_py_json(f, out); out.push(','); term_to_py_json(a, out); out.push(']'); }
    }
}
fn term_to_py_string(t: &Term) -> String { let mut s = String::new(); term_to_py_json(t, &mut s); s }

fn parse_term_json(s: &str) -> Term {
    let bytes = s.as_bytes();
    let mut pos = 0usize;
    fn skip_ws(b: &[u8], p: &mut usize) { while *p < b.len() && b[*p].is_ascii_whitespace() { *p += 1; } }
    fn parse_rec(b: &[u8], p: &mut usize) -> Term {
        skip_ws(b, p);
        assert!(*p < b.len(), "unexpected EOF in term json");
        if b[*p] == b'[' {
            *p += 1;
            let first = parse_rec(b, p);
            skip_ws(b, p);
            if b[*p] == b']' {
                *p += 1;
                Term::Lam(Box::new(first))
            } else {
                assert_eq!(b[*p], b',', "expected ',' in App json");
                *p += 1;
                let second = parse_rec(b, p);
                skip_ws(b, p);
                assert_eq!(b[*p], b']', "expected ']' in App json");
                *p += 1;
                Term::App(Box::new(first), Box::new(second))
            }
        } else {
            let start = *p;
            while *p < b.len() && b[*p].is_ascii_digit() { *p += 1; }
            let n: u32 = std::str::from_utf8(&b[start..*p]).unwrap().parse().unwrap();
            Term::Var(n)
        }
    }
    let t = parse_rec(bytes, &mut pos);
    assert!(is_closed(&t), "parsed open term!");
    t
}

// Core combinators
fn comb_i() -> Term { lam(Term::Var(0)) }
fn comb_d() -> Term { lam(app(Term::Var(0), Term::Var(0))) }
fn comb_k() -> Term { lams(2, Term::Var(1)) }
fn comb_s() -> Term { lams(3, app(app(Term::Var(2), Term::Var(0)), app(Term::Var(1), Term::Var(0)))) }
fn comb_c2() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), Term::Var(0)))) }
fn comb_c3() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), Term::Var(0))))) }
fn comb_c5() -> Term {
    lams(2, app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), Term::Var(0)))))))
}
fn comb_l_op() -> Term { lams(2, app(Term::Var(1), Term::Var(0))) }
fn comb_fc() -> Term { lam(app(lam(app(Term::Var(0), comb_i())), lam(Term::Var(1)))) }
fn comb_exp() -> Term { lam(app(app(comb_k(), Term::Var(0)), comb_i())) }
fn comb_ut_s509() -> Term { app(comb_c2(), lams(2, app(Term::Var(1), app(comb_d(), lam(Term::Var(1)))))) }
fn comb_bump_bf1() -> Term { lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0)))) }
fn comb_bump_bf2() -> Term { lam(app(lift_db(&comb_fc(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), Term::Var(0)))) }
fn comb_bump_bf1_inv() -> Term { lam(app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), app(lift_db(&comb_fc(), 1), Term::Var(0)))) }
fn comb_c2_self() -> Term { lams(2, app(Term::Var(1), app(app(Term::Var(1), Term::Var(1)), lam(app(Term::Var(2), Term::Var(0)))))) }
fn comb_c3_self() -> Term { lams(2, app(Term::Var(1), app(app(Term::Var(1), Term::Var(1)), app(Term::Var(1), lam(app(Term::Var(2), Term::Var(0))))))) }
fn comb_b_alt() -> Term { lam(apps(lams(2, app(Term::Var(1), Term::Var(0))), &[app(lift_db(&comb_fc(), 1), Term::Var(0)), lift_db(&comb_i(), 1)])) }
fn comb_b_alt_swap() -> Term { lam(apps(lams(2, app(Term::Var(0), Term::Var(1))), &[app(lift_db(&comb_exp(), 1), Term::Var(0)), lift_db(&comb_d(), 1)])) }
fn comb_clos_escape() -> Term { lams(2, app(Term::Var(1), lam(app(Term::Var(2), lam(app(Term::Var(1), Term::Var(0))))))) }
fn comb_evo1563_kernel() -> Term {
    let f = lams(2, app(Term::Var(1), app(app(Term::Var(0), Term::Var(1)), lam(app(Term::Var(1), Term::Var(0))))));
    app(app(comb_c2(), f), comb_d())
}
fn k_ret(s: u32, e: &Term) -> Term { let mut t = e.clone(); for _ in 0..s { t = app(lam(lift_db(&t, 1)), comb_i()); } t }
fn make_liftband2_inline(targ: &Term) -> Term { app(app(comb_exp(), app(app(comb_l_op(), comb_fc()), comb_k())), k_ret(2, targ)) }

fn make_strad_bump(base: &Term, n_conj: u32) -> Term {
    if n_conj == 0 { return base.clone(); }
    let mut c = Term::Var(0);
    for _ in 0..n_conj { c = app(lift_db(&comb_fc(), 1), c); }
    c = app(lift_db(base, 1), c);
    for _ in 0..n_conj { c = app(lift_db(&comb_exp(), 1), c); }
    lam(c)
}

fn comb_l_of(b: &Term) -> Term { lam(app(app(lift_db(&comb_l_op(), 1), lift_db(b, 1)), Term::Var(0))) }
fn comb_l_pow_of(m: u32, b: &Term) -> Term {
    let mut cur = b.clone();
    for _ in 0..m { cur = comb_l_of(&cur); }
    cur
}
fn comb_bouncing_a() -> Term { let lb1i = comb_l_of(&comb_bump_bf1_inv()); lam(app(lift_db(&comb_bump_bf1(), 1), app(lift_db(&lb1i, 1), Term::Var(0)))) }
fn comb_bouncing_b() -> Term { let lb1 = comb_l_of(&comb_bump_bf1()); lam(app(lift_db(&lb1, 1), app(lift_db(&comb_bump_bf1_inv(), 1), Term::Var(0)))) }
fn comb_bouncing_c() -> Term { let lb2 = comb_l_of(&comb_bump_bf2()); lam(app(lift_db(&comb_bump_bf1(), 1), app(lift_db(&lb2, 1), Term::Var(0)))) }
fn comb_bouncing_d() -> Term { let lb1 = comb_l_of(&comb_bump_bf1()); lam(app(lift_db(&comb_bump_bf2(), 1), app(lift_db(&lb1, 1), Term::Var(0)))) }
fn comb_blocked_g_bump() -> Term {
    let exp_blk = lam(apps(Term::Var(2), &[lift_db(&comb_k(), 3), Term::Var(0), lift_db(&comb_i(), 3)]));
    let fc_blk = lam(apps(Term::Var(2), &[lam(app(Term::Var(0), lift_db(&comb_i(), 4))), lam(Term::Var(1))]));
    let l_fc = apps(Term::Var(1), &[apps(Term::Var(1), &[lift_db(&comb_l_op(), 2), fc_blk]), Term::Var(0)]);
    lams(2, apps(Term::Var(1), &[exp_blk, l_fc]))
}

struct LetBuilder { env: HashMap<String, u32>, rhss: Vec<Term> }
impl LetBuilder {
    fn new() -> Self { LetBuilder { env: HashMap::new(), rhss: Vec::new() } }
    fn depth(&self) -> u32 { self.env.len() as u32 }
    fn push(&mut self, nm: &str, rhs: Term) {
        self.rhss.push(rhs);
        for v in self.env.values_mut() { *v += 1; }
        self.env.insert(nm.to_string(), 0);
    }
    fn push_closed(&mut self, nm: &str, t: &Term) { let d = self.depth(); self.push(nm, lift_db(t, d)); }
    fn var(&self, nm: &str, extra: u32) -> Term { Term::Var(self.env[nm] + extra) }
    fn finish(mut self, mut body: Term) -> Term {
        while let Some(rhs) = self.rhss.pop() { body = app(lam(body), rhs); }
        debug_assert!(is_closed(&body));
        body
    }
}

fn apply_trigger(lb: &LetBuilder, fv_nm: &str, trig: u8) -> Term {
    let fv = lb.env[fv_nm];
    let dv = lb.env["D"];
    let d_now = lb.depth();
    match trig % 5 {
        0 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
        1 => app(Term::Var(dv), lam(apps(lb.var("C2", 1), &[lam(app(Term::Var(dv + 2), app(Term::Var(fv + 2), Term::Var(0)))), Term::Var(0)]))),
        2 => app(Term::Var(dv), lam(app(app(Term::Var(fv + 1), Term::Var(0)), app(Term::Var(fv + 1), Term::Var(0))))),
        3 => app(Term::Var(dv), app(Term::Var(fv), Term::Var(dv))),
        _ => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), app(lift_db(&comb_ut_s509(), d_now + 1), Term::Var(0)))))),
    }
}

fn select_gen_pair(gkind: u8, n_conj: u32) -> (Term, Term) {
    let (a, b) = match gkind % 6 {
        0 => (comb_bump_bf1(), comb_bump_bf2()),
        1 => (comb_bump_bf1(), comb_l_of(&comb_bump_bf2())),
        2 => (comb_bump_bf1(), comb_l_of(&comb_bump_bf1())),
        3 => (comb_bump_bf1(), comb_l_of(&comb_bump_bf1_inv())),
        4 => (comb_bouncing_a(), comb_bouncing_b()),
        _ => (comb_bouncing_c(), comb_bouncing_d()),
    };
    (make_strad_bump(&a, n_conj), make_strad_bump(&b, n_conj))
}

fn iter_c2_pow(c2_var: Term, c4_var: Term, p: u8, sp: Term) -> Term {
    match p % 4 {
        0 => app(c2_var, sp),
        1 => app(c4_var, sp),
        2 => app(c2_var, app(c4_var, sp)),
        _ => app(c4_var.clone(), app(c4_var, sp)),
    }
}

// =============================================================================
// 2. ALL 17 PARAMETRIC WEAPON FAMILIES (`F0..F15` + NEW WEAPON 18 `F16`!)
// =============================================================================

fn fam0_tinychurch_overlap(k_p: u8, s_mode: u8, aux1: u8, gkind: u8, n_conj: u32) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("E", &comb_exp());
    let d_now = lb.depth();
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    let mode = aux1 % 4;
    let body = if mode == 0 || mode == 1 {
        let (b_next, a_next) = if mode == 0 {
            (lam(app(Term::Var(3), app(Term::Var(2), Term::Var(0)))),
             lam(app(Term::Var(2), app(Term::Var(3), Term::Var(0)))))
        } else {
            (lam(app(Term::Var(3), app(Term::Var(2), app(Term::Var(3), Term::Var(0))))),
             lam(app(Term::Var(2), app(Term::Var(3), app(Term::Var(2), Term::Var(0))))))
        };
        let sp = lam(app(Term::Var(0), lams(3, apps(Term::Var(0), &[b_next, a_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&g0, d_now + 1), lift_db(&g1, d_now + 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let f0 = lam(app(Term::Var(2), app(lb.var("E", 3), Term::Var(0))));
        let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 2), &[lb.var("C4", 2), f0]) } else { apps(lb.var("C4", 2), &[lb.var("C2", 2), f0]) };
        let d2 = lift_db(&comb_d(), d_now + 2); let d3 = lift_db(&comb_d(), d_now + 3);
        app(pk, lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0)))))))
    } else {
        let s_next = if mode == 2 { Term::Var(3) } else { lam(app(lift_db(&comb_l_op(), d_now + 5), app(Term::Var(4), Term::Var(0)))) };
        let b_next = lam(app(Term::Var(3), app(app(Term::Var(4), Term::Var(2)), Term::Var(0))));
        let a_next = lam(app(Term::Var(2), app(app(Term::Var(4), Term::Var(3)), Term::Var(0))));
        let sp = lam(app(Term::Var(0), lams(4, apps(Term::Var(0), &[s_next, b_next, a_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&comb_l_op(), d_now + 1), lift_db(&g0, d_now + 1), lift_db(&g1, d_now + 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let f0 = if mode == 2 { lam(app(Term::Var(2), app(lb.var("E", 4), Term::Var(0)))) } else { lam(app(Term::Var(2), app(lb.var("E", 4), app(lb.var("E", 4), Term::Var(0))))) };
        let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 3), &[lb.var("C4", 3), f0]) } else { apps(lb.var("C4", 3), &[lb.var("C2", 3), f0]) };
        let d3 = lift_db(&comb_d(), d_now + 3); let d4 = lift_db(&comb_d(), d_now + 4);
        app(pk, lams(3, app(d3, lam(app(d4, app(lift_db(&fs, 1), Term::Var(0)))))))
    };
    lb.finish(body)
}

fn fam1_openbox_v1_v3(k: u32, s: u32, var: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    if var % 3 == 0 {
        let h0 = if (gkind & 1) == 0 {
            lams(2, app(lb.var("B0", 2), app(Term::Var(1), Term::Var(0))))
        } else {
            lams(2, app(Term::Var(1), app(lb.var("B0", 2), Term::Var(0))))
        };
        lb.push("H0", h0);
        let s0 = app(lb.var("C2", 0), lb.var("L", 0)); lb.push("S0", s0);
        for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 2); let sp = lb.var(&format!("S{}", i - 1), 2);
            lb.push(&format!("H{}", i), lams(2, app(app(hp.clone(), app(sp, app(hp, Term::Var(1)))), Term::Var(0))));
        }
        let hk = lb.var(&format!("H{}", k), 1); let i1 = lift_db(&comb_i(), lb.depth() + 1);
        lb.push("F0", lam(apps(hk, &[i1, app(lb.var("E", 1), Term::Var(0))])));
    } else if var % 3 == 1 {
        lb.push("H0", lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0))))));
        lb.push("G0", lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("A0", 3), Term::Var(0))))));
        let s0 = app(lb.var("C2", 0), lb.var("L", 0)); lb.push("S0", s0);
        for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 3); let gp = lb.var(&format!("G{}", i - 1), 3); let sp = lb.var(&format!("S{}", i - 1), 3);
            lb.push(&format!("H{}", i), lams(3, apps(hp, &[Term::Var(2), app(sp, apps(gp, &[Term::Var(2), Term::Var(1)])), Term::Var(0)])));
            let hp2 = lb.var(&format!("H{}", i - 1), 3); let gp2 = lb.var(&format!("G{}", i - 1), 3); let sp2 = lb.var(&format!("S{}", i - 1), 3);
            lb.push(&format!("G{}", i), lams(3, apps(gp2, &[Term::Var(2), app(sp2, apps(hp2, &[Term::Var(2), Term::Var(1)])), Term::Var(0)])));
        }
        let hk = lb.var(&format!("H{}", k), 1); let i1 = lift_db(&comb_i(), lb.depth() + 1);
        lb.push("F0", lam(apps(hk, &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))])));
    } else {
        lb.push("H0", lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0))))));
        lb.push("G0", lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("A0", 3), Term::Var(0))))));
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 3); let gp = lb.var(&format!("G{}", i - 1), 3);
            lb.push(&format!("H{}", i), lams(3, apps(hp, &[Term::Var(2), apps(gp, &[Term::Var(2), Term::Var(1)]), Term::Var(0)])));
            let hp2 = lb.var(&format!("H{}", i - 1), 3); let gp2 = lb.var(&format!("G{}", i - 1), 3);
            lb.push(&format!("G{}", i), lams(3, apps(gp2, &[Term::Var(2), apps(hp2, &[Term::Var(2), Term::Var(1)]), Term::Var(0)])));
        }
        let hk = lb.var(&format!("H{}", k), 1); let i1 = lift_db(&comb_i(), lb.depth() + 1);
        lb.push("F0", lam(apps(hk, &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))])));
    }
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam2_lb2_blockedg_overlap(k: u32, s: u32, mode: u8, n_conj: u32, trig: u8) -> Term {
    let lb_c2 = lam(apps(lift_db(&make_liftband2_inline(&comb_c2()), 1), &[lift_db(&comb_i(), 1), lift_db(&comb_i(), 1), Term::Var(0)]));
    let blk = comb_blocked_g_bump();
    let s1 = make_strad_bump(&lam(app(lift_db(&lb_c2, 1), app(app(lift_db(&blk, 1), lift_db(&comb_i(), 1)), Term::Var(0)))), n_conj);
    let s2 = make_strad_bump(&lam(app(lift_db(&lb_c2, 1), app(app(lift_db(&comb_l_op(), 1), lam(app(app(lift_db(&blk, 2), lift_db(&comb_i(), 2)), Term::Var(0)))), Term::Var(0)))), n_conj);
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    lb.push_closed("B0", &s1); lb.push_closed("A0", &s2);
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1); let ap = lb.var(&format!("A{}", i - 1), 1); let lp = lb.var("L", 1);
        match mode % 3 {
            0 => {
                lb.push(&format!("B{}", i), lam(app(bp, app(ap, Term::Var(0)))));
                let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1);
                lb.push(&format!("A{}", i), lam(app(ap2, app(bp2, Term::Var(0)))));
            }
            1 => {
                lb.push(&format!("B{}", i), lam(app(bp, app(app(lp, ap), Term::Var(0)))));
                let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1); let lp2 = lb.var("L", 1);
                lb.push(&format!("A{}", i), lam(app(ap2, app(app(lp2, bp2), Term::Var(0)))));
            }
            _ => {
                lb.push(&format!("B{}", i), lam(app(bp.clone(), app(ap, app(bp, Term::Var(0))))));
                let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1);
                lb.push(&format!("A{}", i), lam(app(ap2.clone(), app(bp2, app(ap2, Term::Var(0))))));
            }
        }
    }
    lb.push("F0", lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0)))));
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam3_cpb_attack(k: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    if (aux1 & 1) == 0 {
        lb.push("H0", lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0))))));
        let s0 = app(lb.var("C2", 0), lb.var("L", 0)); lb.push("S0", s0);
        for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 3); let sp = lb.var(&format!("S{}", i - 1), 3);
            lb.push(&format!("H{}", i), lams(3, apps(hp.clone(), &[Term::Var(2), app(sp, apps(hp, &[Term::Var(2), Term::Var(1)])), Term::Var(0)])));
        }
        let hk = lb.var(&format!("H{}", k), 1); let i1 = lift_db(&comb_i(), lb.depth() + 1);
        lb.push("F0", lam(apps(hk, &[i1.clone(), i1, app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0)))])));
    } else {
        for i in 1..=k {
            let bp = lb.var(&format!("B{}", i - 1), 1); let ap = lb.var(&format!("A{}", i - 1), 1);
            if (aux1 & 2) == 0 {
                lb.push(&format!("B{}", i), lam(app(bp, app(ap, Term::Var(0)))));
                let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1);
                lb.push(&format!("A{}", i), lam(app(ap2, app(bp2, Term::Var(0)))));
            } else {
                let lp = lb.var("L", 1);
                lb.push(&format!("B{}", i), lam(app(bp, app(app(lp, ap), Term::Var(0)))));
                let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1); let lp2 = lb.var("L", 1);
                lb.push(&format!("A{}", i), lam(app(ap2, app(app(lp2, bp2), Term::Var(0)))));
            }
        }
        lb.push("F0", lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0)))));
    }
    let fs = apps(lb.var("C4", 0), &[lb.var("C4", 0), lb.var("F0", 0)]);
    lb.push("Fs", fs);
    let body = apply_trigger(&lb, "Fs", trig);
    lb.finish(body)
}

fn fam4_strad_c3_overlap(k: u32, s: u32, n_conj: u32, aux1: u8, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("C3", &comb_c3());
    lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    let s0 = if (aux1 & 1) == 0 { lb.var("L", 0) } else { app(lb.var("C2", 0), lb.var("L", 0)) };
    lb.push("S0", s0);
    for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1); let ap = lb.var(&format!("A{}", i - 1), 1); let sp = lb.var(&format!("S{}", i - 1), 1);
        lb.push(&format!("B{}", i), lam(app(bp, app(app(sp, ap), Term::Var(0)))));
        let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1); let sp2 = lb.var(&format!("S{}", i - 1), 1);
        lb.push(&format!("A{}", i), lam(app(ap2, app(app(sp2, bp2), Term::Var(0)))));
    }
    lb.push("F0", lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0)))));
    let it_nm = if (aux1 & 2) != 0 { "C3" } else { "C2" };
    for j in 1..=s { let fj = app(lb.var(it_nm, 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam5_bflw_bouncing(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1); let ap = lb.var(&format!("A{}", i - 1), 1); let lp = lb.var("L", 1);
        if (aux1 & 1) == 0 {
            lb.push(&format!("B{}", i), lam(app(bp.clone(), app(app(lp, ap), app(bp, Term::Var(0))))));
            let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1); let lp2 = lb.var("L", 1);
            lb.push(&format!("A{}", i), lam(app(ap2.clone(), app(app(lp2, bp2), app(ap2, Term::Var(0))))));
        } else {
            lb.push(&format!("B{}", i), lam(app(bp.clone(), app(ap, app(bp, Term::Var(0))))));
            let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1);
            lb.push(&format!("A{}", i), lam(app(ap2.clone(), app(bp2, app(ap2, Term::Var(0))))));
        }
    }
    lb.push("F0", lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0)))));
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam6_tinychurch_mixed_dbl(k_p: u8, s_mode: u8, gkind: u8, n_conj: u32) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("E", &comb_exp());
    let d_now = lb.depth();
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    let c2_5 = lb.var("C2", 5);
    let b_next = lam(app(Term::Var(3), app(app(Term::Var(4), Term::Var(2)), Term::Var(0))));
    let a_next = lam(app(Term::Var(2), app(app(Term::Var(4), Term::Var(3)), Term::Var(0))));
    let sp = lam(app(Term::Var(0), lams(4, apps(Term::Var(0), &[app(c2_5, Term::Var(3)), b_next, a_next]))));
    let s0 = app(lb.var("C2", 0), lift_db(&comb_l_op(), d_now));
    let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&g0, d_now + 1), lift_db(&g1, d_now + 1)]));
    let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
    let f0 = lam(app(Term::Var(2), app(lb.var("E", 4), app(lb.var("E", 4), Term::Var(0)))));
    let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 3), &[lb.var("C4", 3), f0]) } else { apps(lb.var("C4", 3), &[lb.var("C2", 3), f0]) };
    let d3 = lift_db(&comb_d(), d_now + 3); let d4 = lift_db(&comb_d(), d_now + 4);
    let cont = lams(3, app(d3, lam(app(d4, app(lift_db(&fs, 1), Term::Var(0))))));
    lb.finish(app(pk, cont))
}

fn fam7_nonperiodic_outer(k: u32, s: u32, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0)); lb.push("S0", s0);
    for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1); let ap = lb.var(&format!("A{}", i - 1), 1); let sp = lb.var(&format!("S{}", i - 1), 1);
        lb.push(&format!("B{}", i), lam(app(bp, app(app(sp, ap), Term::Var(0)))));
        let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1); let sp2 = lb.var(&format!("S{}", i - 1), 1);
        lb.push(&format!("A{}", i), lam(app(ap2, app(app(sp2, bp2), Term::Var(0)))));
    }
    lb.push("F0", lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0)))));
    lb.push("G0", lam(app(lb.var(&format!("A{}", k), 1), app(lb.var("FC", 1), Term::Var(0)))));
    for j in 1..=s {
        let fp = lb.var(&format!("F{}", j - 1), 1); let gp = lb.var(&format!("G{}", j - 1), 1);
        lb.push(&format!("F{}", j), lam(app(fp, app(gp, Term::Var(0)))));
        let fp2 = lb.var(&format!("F{}", j - 1), 1); let gp2 = lb.var(&format!("G{}", j - 1), 1);
        lb.push(&format!("G{}", j), lam(app(gp2, app(fp2, Term::Var(0)))));
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam8_tinychurch_openbox(k_p: u8, s_mode: u8, aux1: u8, n_conj: u32, gkind: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp());
    let (g0, _) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0);
    let d_now = lb.depth();
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    let body = if (aux1 & 1) == 0 {
        let h0 = lams(2, app(lb.var("B0", 2), app(Term::Var(1), Term::Var(0))));
        let h_next = lams(2, app(app(Term::Var(3), app(Term::Var(4), app(Term::Var(3), Term::Var(1)))), Term::Var(0)));
        let sp = lam(app(Term::Var(0), lams(3, apps(Term::Var(0), &[app(lb.var("C2", 4), Term::Var(2)), h_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&h0, 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let f0 = lam(apps(Term::Var(1), &[lift_db(&comb_i(), d_now + 3), app(lb.var("E", 3), Term::Var(0))]));
        let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 2), &[lb.var("C4", 2), f0]) } else { apps(lb.var("C4", 2), &[lb.var("C2", 2), f0]) };
        let d2 = lift_db(&comb_d(), d_now + 2); let d3 = lift_db(&comb_d(), d_now + 3);
        app(pk, lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0)))))))
    } else {
        let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0)))));
        let h_next = lams(3, apps(Term::Var(4), &[Term::Var(2), app(Term::Var(5), apps(Term::Var(4), &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
        let sp = lam(app(Term::Var(0), lams(3, apps(Term::Var(0), &[app(lb.var("C2", 4), Term::Var(2)), h_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&h0, 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let i3 = lift_db(&comb_i(), d_now + 3);
        let f0 = lam(apps(Term::Var(1), &[i3.clone(), i3, app(lb.var("E", 3), Term::Var(0))]));
        let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 2), &[lb.var("C4", 2), f0]) } else { apps(lb.var("C4", 2), &[lb.var("C2", 2), f0]) };
        let d2 = lift_db(&comb_d(), d_now + 2); let d3 = lift_db(&comb_d(), d_now + 3);
        app(pk, lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0)))))))
    };
    lb.finish(body)
}

fn fam9_ss_overlap(n: u32, s: u32, wmode: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    lb.push("G0", lb.var("B0", 0));
    for i in 1..=n {
        let gp = lb.var(&format!("G{}", i - 1), 1);
        let w = match wmode % 3 { 0 => 1u32, 1 => (i % 3) + 1, _ => ((i * 2) % 5) + 1 };
        let mut sh = gp.clone();
        for _ in 0..w { sh = app(lb.var("L", 1), sh); }
        let gi = if (i & 1) == 0 { lam(app(gp, app(sh, Term::Var(0)))) } else { lam(app(lb.var("A0", 1), app(gp, app(sh, Term::Var(0))))) };
        lb.push(&format!("G{}", i), gi);
    }
    lb.push("F0", lam(app(lb.var(&format!("G{}", n), 1), app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0))))));
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam10_highpot_nop0r1_overlap(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("P1", &comb_i()); lb.push_closed("P2", &comb_k()); lb.push_closed("P3", &comb_l_op());
    lb.push_closed("C2", &comb_c2()); lb.push_closed("C3", &comb_c3());
    lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    let (raw0, raw1) = select_gen_pair(gkind, 0);
    let c1 = 1 + (n_conj % 3); let c2 = 1 + ((n_conj + 1) % 3);
    let b1 = lam(app(lift_db(&comb_l_pow_of(1, &raw0), 1), app(lift_db(&make_strad_bump(&raw1, c1), 1), Term::Var(0))));
    let b2 = lam(app(lift_db(&comb_l_pow_of(2, &raw1), 1), app(lift_db(&make_strad_bump(&raw0, c2), 1), Term::Var(0))));
    lb.push_closed("H0", &b1); lb.push_closed("K0", &b2);
    for i in 1..=k {
        let hp = lb.var(&format!("H{}", i - 1), 1); let kp = lb.var(&format!("K{}", i - 1), 1); let lp = lb.var("L", 1);
        let hi = match aux1 % 3 {
            0 => lam(app(hp, app(kp, Term::Var(0)))),
            1 => lam(app(hp.clone(), app(app(lp, kp), app(hp, Term::Var(0))))),
            _ => lam(app(lb.var("E", 1), app(hp, app(lb.var("FC", 1), app(kp, Term::Var(0)))))),
        };
        lb.push(&format!("H{}", i), hi);
        let hp2 = lb.var(&format!("H{}", i - 1), 1); let kp2 = lb.var(&format!("K{}", i - 1), 1);
        let ki = match aux1 % 3 {
            0 => lam(app(kp2, app(hp2, Term::Var(0)))),
            1 => lam(app(kp2.clone(), app(hp2, app(kp2, Term::Var(0))))),
            _ => lam(app(lb.var("FC", 1), app(kp2, app(lb.var("E", 1), app(hp2, Term::Var(0)))))),
        };
        lb.push(&format!("K{}", i), ki);
    }
    let f0 = if (aux1 & 1) == 0 {
        lam(app(lb.var(&format!("H{}", k), 1), app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0)))))
    } else {
        lam(app(lb.var(&format!("H{}", k), 1), app(lb.var("E", 1), Term::Var(0))))
    };
    lb.push("F0", f0);
    let it_nm = if (aux1 & 2) != 0 { "C3" } else { "C2" };
    for j in 1..=s { let fj = app(lb.var(it_nm, 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam11_crossdepth_delta_osc(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let d1 = comb_d();
    let d2 = lams(2, app(Term::Var(0), Term::Var(0)));
    let d3 = lams(3, app(Term::Var(0), Term::Var(0)));
    let d21 = lams(2, app(app(Term::Var(1), Term::Var(1)), app(Term::Var(0), Term::Var(0))));
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &d1);
    lb.push_closed("D2", &d2); lb.push_closed("D3", &d3); lb.push_closed("D21", &d21);
    lb.push_closed("S509", &comb_ut_s509());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    let seed0 = match aux1 % 4 {
        0 => lam(app(lb.var("D", 1), app(lb.var("D2", 1), app(lb.var("B0", 1), Term::Var(0))))),
        1 => lam(apps(lb.var("D21", 1), &[app(lb.var("B0", 1), Term::Var(0)), app(lb.var("D3", 1), app(lb.var("A0", 1), Term::Var(0)))])),
        2 => lam(apps(lb.var("S509", 1), &[app(lb.var("B0", 1), Term::Var(0)), app(lb.var("D2", 1), app(lb.var("A0", 1), Term::Var(0)))])),
        _ => lam(app(app(lb.var("D", 1), lb.var("D2", 1)), app(lb.var("B0", 1), app(lb.var("E", 1), Term::Var(0))))),
    };
    lb.push("M0", seed0);
    for i in 1..=k {
        let mp = lb.var(&format!("M{}", i - 1), 1);
        let mi = match i % 3 {
            0 => lam(app(lb.var("D2", 1), app(mp, app(lb.var("FC", 1), Term::Var(0))))),
            1 => lam(app(lb.var("D", 1), app(lb.var("B0", 1), app(mp, app(lb.var("E", 1), Term::Var(0)))))),
            _ => lam(apps(lb.var("D3", 1), &[lb.var("A0", 1), mp, Term::Var(0)])),
        };
        lb.push(&format!("M{}", i), mi);
    }
    lb.push("F0", lam(app(lb.var(&format!("M{}", k), 1), app(lb.var("E", 1), Term::Var(0)))));
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

fn fam12_multiband_c3_c5(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("C3", &comb_c3()); lb.push_closed("C5", &comb_c5());
    lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    let s3 = lams(2, app(lb.var("E", 2), app(Term::Var(1), app(lb.var("FC", 2), app(Term::Var(1), app(lb.var("E", 2), app(Term::Var(1), Term::Var(0))))))));
    lb.push("S3", s3);
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1); let ap = lb.var(&format!("A{}", i - 1), 1); let lp = lb.var("L", 1);
        let bi = match (aux1 + (i as u8)) % 3 {
            0 => lam(app(bp, app(ap, Term::Var(0)))),
            1 => lam(app(bp, app(app(lp, ap), Term::Var(0)))),
            _ => lam(app(lb.var("E", 1), app(bp, app(lb.var("FC", 1), app(ap, Term::Var(0)))))),
        };
        lb.push(&format!("B{}", i), bi);
        let bp2 = lb.var(&format!("B{}", i - 1), 1); let ap2 = lb.var(&format!("A{}", i - 1), 1);
        let ai = if (i & 1) == 0 { lam(app(ap2, app(bp2, Term::Var(0)))) } else { lam(app(ap2.clone(), app(bp2, app(ap2, Term::Var(0))))) };
        lb.push(&format!("A{}", i), ai);
    }
    let f0 = if (aux1 & 1) == 0 {
        lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0))))
    } else {
        lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("FC", 1), app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0))))))
    };
    lb.push("F0", f0);
    let s_cap = s.clamp(1, 4);
    for j in 1..=s_cap {
        let op = match (aux1 as u32 + j) % 3 { 0 => "C3", 1 => "C5", _ => "S3" };
        let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
    lb.finish(body)
}

fn fam13_multislot_crossseam_selfapp(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("CS2", &comb_c2_self()); lb.push_closed("CS3", &comb_c3_self());
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("S0", &g0); lb.push_closed("S1", &comb_l_of(&g1));
    lb.push_closed("S2", &comb_l_pow_of(2, &g0)); lb.push_closed("S3", &comb_l_pow_of(3, &g1));
    let seed = match aux1 % 4 {
        0 => lam(app(lb.var("S1", 1), app(lb.var("E", 1), app(lb.var("S2", 1), app(lb.var("FC", 1), app(lb.var("S0", 1), Term::Var(0))))))),
        1 => lam(app(lb.var("S2", 1), app(lb.var("S1", 1), app(lb.var("FC", 1), app(lb.var("S3", 1), app(lb.var("E", 1), Term::Var(0))))))),
        2 => lam(app(lb.var("E", 1), app(lb.var("S1", 1), app(lb.var("S0", 1), app(lb.var("L", 1), app(lb.var("S2", 1), Term::Var(0))))))),
        _ => lam(app(app(lb.var("L", 1), lb.var("S1", 1)), app(lb.var("E", 1), app(lb.var("S0", 1), app(lb.var("FC", 1), Term::Var(0)))))),
    };
    lb.push("B0", seed);
    let k_cap = k.clamp(2, 6);
    for i in 1..=k_cap {
        let bp = lb.var(&format!("B{}", i - 1), 1);
        let bi = match (aux1 as u32 + i) % 4 {
            0 => lam(app(bp, app(lb.var("S1", 1), app(lb.var("E", 1), Term::Var(0))))),
            1 => lam(app(lb.var("FC", 1), app(bp, app(lb.var("S2", 1), Term::Var(0))))),
            2 => lam(app(app(lb.var("L", 1), bp), app(lb.var("S0", 1), app(lb.var("E", 1), Term::Var(0))))),
            _ => lam(app(bp.clone(), app(lb.var("E", 1), app(lb.var("FC", 1), app(bp, Term::Var(0)))))),
        };
        lb.push(&format!("B{}", i), bi);
    }
    let f0 = if (aux1 & 1) == 0 {
        lam(app(lb.var(&format!("B{}", k_cap), 1), app(lb.var("E", 1), Term::Var(0))))
    } else {
        lams(2, app(lb.var(&format!("B{}", k_cap), 2), app(Term::Var(1), Term::Var(0))))
    };
    lb.push("F0", f0);
    let s_cap = s.clamp(1, 4);
    for j in 1..=s_cap {
        let iter_op = if (aux1 as u32 + j) % 3 == 2 { "CS3" } else { "CS2" };
        let fj = app(lb.var(iter_op, 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
    lb.finish(body)
}

fn fam14_weapon16_anti_rle_dyck(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("C3", &comb_c3());
    lb.push_closed("CS2", &comb_c2_self()); lb.push_closed("CS3", &comb_c3_self());
    lb.push_closed("S", &comb_s()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    lb.push_closed("BA", &comb_b_alt()); lb.push_closed("BS", &comb_b_alt_swap());
    lb.push_closed("CE", &comb_clos_escape()); lb.push_closed("EV", &comb_evo1563_kernel());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("G0", &g0); lb.push_closed("G1", &g1);
    let mode = (aux1 as u32 + gkind as u32) % 6;
    let k_cap = k.clamp(2, 5);
    let s_cap = s.clamp(1, 4);
    match mode {
        0 => {
            let alt_step = lams(2, app(lam(app(Term::Var(2), app(Term::Var(0), Term::Var(1)))), app(lb.var("BA", 2), app(lb.var("G0", 2), Term::Var(0)))));
            lb.push("A0", alt_step);
            for i in 1..=k_cap {
                let ap = lb.var(&format!("A{}", i - 1), 1);
                let ai = if (i & 1) == 0 { lam(app(lb.var("BA", 1), app(ap, app(lb.var("G1", 1), Term::Var(0))))) } else { lam(apps(lb.var("CE", 1), &[ap, Term::Var(0)])) };
                lb.push(&format!("A{}", i), ai);
            }
            lb.push("F0", lam(app(lb.var(&format!("A{}", k_cap), 1), app(lb.var("BS", 1), Term::Var(0)))));
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "CS2" } else { "C2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        1 => {
            let d2 = lams(2, app(Term::Var(0), Term::Var(0)));
            lb.push_closed("D2", &d2); lb.push_closed("S509", &comb_ut_s509());
            let mut cur = lb.var("G0", 1);
            for i in 0..k_cap {
                let b = if (i & 1) == 0 { lb.var("BA", 1) } else { lb.var("G1", 1) };
                cur = app(lb.var("D2", 1), app(b, cur));
            }
            lb.push("M0", lam(app(cur, Term::Var(0))));
            for j in 1..=s_cap {
                let mp = lb.var(&format!("M{}", j - 1), 1);
                let mj = if (j & 1) == 0 { lam(apps(lb.var("S509", 1), &[mp, Term::Var(0)])) } else { lam(app(lb.var("C3", 1), app(lb.var("D", 1), app(mp, Term::Var(0))))) };
                lb.push(&format!("M{}", j), mj);
            }
            let body = apply_trigger(&lb, &format!("M{}", s_cap), trig);
            lb.finish(body)
        }
        2 => {
            let dip = lams(2, app(Term::Var(1), app(app(Term::Var(0), Term::Var(1)), lam(app(Term::Var(1), app(lb.var("FC", 3), Term::Var(0)))))));
            lb.push("F0", dip);
            for j in 1..=s_cap {
                let fp = lb.var(&format!("F{}", j - 1), 0);
                let iter_op = match (aux1 as u32 + j) % 3 { 0 => "CS2", 1 => "C2", _ => "C3" };
                let fj = app(lb.var(iter_op, 0), fp);
                lb.push(&format!("F{}", j), fj);
            }
            let top = app(app(lb.var(&format!("F{}", s_cap), 0), lb.var("EV", 0)), app(lb.var("D", 0), lb.var("EV", 0)));
            lb.finish(top)
        }
        3 => {
            let btrue = lams(2, Term::Var(1)); let bfalse = lams(2, Term::Var(0));
            let bnot = lams(3, apps(Term::Var(2), &[Term::Var(0), Term::Var(1)]));
            lb.push_closed("T", &btrue); lb.push_closed("F", &bfalse); lb.push_closed("NOT", &bnot);
            let pstep = lams(2, apps(Term::Var(1), &[app(lb.var("G0", 2), Term::Var(0)), app(lb.var("G1", 2), Term::Var(0))]));
            lb.push("PS", pstep);
            let mut acc = app(lb.var("PS", 0), lb.var("T", 0));
            for i in 0..k_cap {
                let bit = if (i & 1) == 0 { app(lb.var("NOT", 0), lb.var("T", 0)) } else { app(lb.var("NOT", 0), lb.var("F", 0)) };
                acc = apps(lb.var("S", 0), &[app(lb.var("PS", 0), bit), acc]);
            }
            lb.push("F0", acc);
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "CS2" } else { "C3" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        4 => {
            let esc = lams(3, app(apps(lams(2, Term::Var(1)), &[app(Term::Var(2), Term::Var(0)), app(Term::Var(1), Term::Var(0))]), Term::Var(0)));
            lb.push("ESC", esc);
            lb.push("F0", apps(lb.var("ESC", 0), &[lb.var("G0", 0), lb.var("BA", 0)]));
            for j in 1..=s_cap {
                let fp = lb.var(&format!("F{}", j - 1), 0);
                let fj = if (j & 1) == 0 { app(lb.var("CS2", 0), app(lb.var("CE", 0), fp)) } else { app(lb.var("C2", 0), apps(lb.var("ESC", 0), &[fp, lb.var("G1", 0)])) };
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        _ => {
            lb.push("F0", lam(app(lb.var("EV", 1), app(lb.var("BA", 1), app(lb.var("G0", 1), Term::Var(0))))));
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "CS3" } else { "CS2" };
                let fp = lb.var(&format!("F{}", j - 1), 0);
                let fj = app(lb.var(op, 0), lam(app(app(lb.var("L", 1), lift_db(&fp, 1)), app(lb.var("BS", 1), Term::Var(0)))));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
    }
}

fn fam15_weapon17_maxc_explosion(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("C3", &comb_c3());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("CS2", &comb_c2_self());
    lb.push_closed("S", &comb_s());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    lb.push_closed("BA", &comb_b_alt());
    lb.push_closed("EV", &comb_evo1563_kernel());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("G0", &g0);
    lb.push_closed("G1", &g1);
    lb.push_closed("GI", &comb_bump_bf1_inv());

    let mode = (aux1 as u32 + (n_conj as u32)) % 6;
    let k_cap = k.clamp(2, 5);
    let s_cap = s.clamp(1, 4);

    match mode {
        0 => {
            let w_shared = lam(app(lb.var("G0", 1), app(lb.var("E", 1), app(lb.var("G1", 1), app(lb.var("FC", 1), Term::Var(0))))));
            lb.push("W", w_shared);
            let bstep = lams(2, app(
                app(Term::Var(1), app(lb.var("E", 2), Term::Var(0))),
                app(Term::Var(1), app(lb.var("BA", 2), Term::Var(0))),
            ));
            lb.push("BS", bstep);
            let mut cur = lb.var("W", 0);
            for _ in 0..k_cap { cur = app(lb.var("BS", 0), cur); }
            lb.push("F0", cur);
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "CS2" } else { "C2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        1 => {
            let comm = lams(4, app(Term::Var(3), app(Term::Var(2), app(Term::Var(1), app(Term::Var(0), Term::Var(3))))));
            lb.push("CM", comm);
            lb.push("T0", lam(app(lb.var("G0", 1), app(lb.var("GI", 1), Term::Var(0)))));
            for i in 1..=k_cap {
                let tp = lb.var(&format!("T{}", i - 1), 1);
                let gi = if (i & 1) == 0 { lb.var("G0", 1) } else { lb.var("G1", 1) };
                let ti = lam(app(
                    app(gi, app(tp.clone(), app(lb.var("GI", 1), app(lb.var("FC", 1), Term::Var(0))))),
                    app(tp, app(lb.var("E", 1), Term::Var(0))),
                ));
                lb.push(&format!("T{}", i), ti);
            }
            lb.push("F0", lb.var(&format!("T{}", k_cap), 0));
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "C3" } else { "CS2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        2 => {
            let shared = lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("G1", 1), Term::Var(0)))));
            lb.push("SH", shared);
            let mut acc = app(lb.var("SH", 1), Term::Var(0));
            for depth_i in 1..=k_cap {
                let mut shifted = Term::Var(0);
                for _ in 0..depth_i { shifted = app(lb.var("E", 1), shifted); }
                let call_i = app(lb.var("SH", 1), app(lb.var("FC", 1), shifted));
                acc = app(acc, call_i);
            }
            lb.push("F0", lam(acc));
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "C2" } else { "C3" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        3 => {
            let pair = lams(3, apps(Term::Var(0), &[Term::Var(2), Term::Var(1)]));
            let b0 = lams(2, Term::Var(1));
            let b1 = lams(2, Term::Var(0));
            lb.push_closed("PAIR", &pair); lb.push_closed("B0", &b0); lb.push_closed("B1", &b1);
            lb.push("PR", lam(app(lb.var("G0", 1), app(lb.var("E", 1), app(lb.var("BA", 1), Term::Var(0))))));
            let step_bit = lams(3, apps(Term::Var(1), &[
                apps(lb.var("PAIR", 3), &[lb.var("B1", 3), app(lb.var("PR", 3), Term::Var(0))]),
                apps(lb.var("PAIR", 3), &[lb.var("B0", 3), app(Term::Var(2), app(lb.var("FC", 3), Term::Var(0)))]),
            ]));
            lb.push("SB", step_bit);
            let mut inc = lam(app(Term::Var(0), app(lb.var("SB", 1), lb.var("PR", 1))));
            for _ in 0..k_cap { inc = lam(app(Term::Var(0), app(lb.var("SB", 1), lift_db(&inc, 1)))); }
            lb.push("INC", inc);
            let mut st = lb.var("D", 0);
            for _ in 0..k_cap { st = apps(lb.var("PAIR", 0), &[lb.var("B0", 0), st]); }
            lb.push("ST0", st);
            let iter_inc = if (s_cap & 1) == 0 {
                apps(lb.var("C4", 0), &[lb.var("C2", 0), lb.var("INC", 0)])
            } else {
                app(lb.var("CS2", 0), lb.var("INC", 0))
            };
            let body = app(app(iter_inc, lb.var("ST0", 0)), lams(2, app(Term::Var(1), app(Term::Var(0), lb.var("D", 2)))));
            lb.finish(body)
        }
        4 => {
            lb.push("A0", lam(app(lb.var("G0", 1), app(lb.var("BA", 1), Term::Var(0)))));
            lb.push("B0", lam(app(lb.var("G1", 1), app(lb.var("FC", 1), Term::Var(0)))));
            for i in 1..=k_cap {
                let ap = lb.var(&format!("A{}", i - 1), 1); let bp = lb.var(&format!("B{}", i - 1), 1);
                let ai = lam(app(ap, app(lb.var("E", 1), app(bp, app(lb.var("BA", 1), Term::Var(0))))));
                lb.push(&format!("A{}", i), ai);
                let ap2 = lb.var(&format!("A{}", i - 1), 1); let bp2 = lb.var(&format!("B{}", i - 1), 1);
                let bi = if (aux1 & 1) == 0 {
                    lam(app(bp2, app(lb.var("FC", 1), app(ap2.clone(), app(app(lb.var("L", 1), ap2), Term::Var(0))))))
                } else {
                    lam(app(bp2, app(ap2, app(lb.var("E", 1), Term::Var(0)))))
                };
                lb.push(&format!("B{}", i), bi);
            }
            lb.push("F0", lam(app(lb.var(&format!("A{}", k_cap), 1), app(lb.var(&format!("B{}", k_cap), 1), Term::Var(0)))));
            for j in 1..=s_cap {
                let op = if (j & 1) == 0 { "CS2" } else { "C2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
            lb.finish(body)
        }
        _ => {
            let s1_step = lam(app(
                Term::Var(0),
                lams(4, apps(Term::Var(0), &[
                    lam(app(lb.var("L", 5), app(Term::Var(4), Term::Var(0)))),
                    lam(app(Term::Var(3), app(app(Term::Var(4), Term::Var(2)), Term::Var(0)))),
                    lam(app(Term::Var(2), app(app(Term::Var(4), Term::Var(3)), Term::Var(0)))),
                ])),
            ));
            let p0 = lam(apps(Term::Var(0), &[lb.var("L", 1), lb.var("G0", 1), lb.var("G1", 1)]));
            let pk = app(apps(lb.var("C4", 0), &[lb.var("C2", 0), s1_step]), p0);
            let body = app(pk, lams(3, apps(lb.var("S", 3), &[
                app(lb.var("CS2", 3), Term::Var(1)),
                app(lb.var("C2", 3), Term::Var(0)),
                lb.var("EV", 3),
            ])));
            lb.finish(body)
        }
    }
}

/// **NEW WEAPON 18 (`Fam 16`): `AntiH10Plus_CombCross_MaxCSomeTrue_Hunter`**
/// Explicitly engineered to try to BREAK `maxC_someTrue <= 7` inside real closed UTLC by
/// attempting to realize Track 72E1's `combCrossWord` (`2^k`-bump comb) and `dChainWord(k>=8)`
/// threshold ladders via 8 surgical sub-modes:
///   Mode 0 (`CombCross_Direct_UTLC`): Recursive `2^k` shifted bump comb `U_i = U_{i-1} . L^{2^{i-1}}(U_{i-1})` + depth-sweeping walker!
///   Mode 1 (`DChain_ThresholdLadder`): Level-2-safe `dChainWord` threshold ladder `D_1;...;D_k` + multi-depth `LN` probe fan!
///   Mode 2 (`Nested_SelfApp_IfElse`): Nested self-applying `if/else` discriminators forking `2^k` `L`/`R` paths into ONE shared wire!
///   Mode 3 (`MultiCopy_LR_Interleaver`): Multi-copy Church `L`/`R` pair/swap interleavers + `S`/`C2_self`/`C3_self`!
///   Mode 4 (`CrossBridge_Swap_Entangler`): Cross-closure bridge swap entangler (`λf.λg.λx. f(g x)(g(f x))`) + `evo1563`!
///   Mode 5 (`DeBruijn_DepthSweeper`): Invokes ONE rich shared wire from `m = 6..12` nested de Bruijn depths `0^0..0^{m-1}`!
///   Mode 6 (`C2Self_MultiBranch_Amplifier`): Deep stacked `C2_self`/`C3_self`/`S` multi-prefix discriminator generalizing `72D1` champs!
///   Mode 7 (`KBit_Parity_Router_Comb`): `k`-bit Church binary multiplexer routing `2^k` addresses through `k` depth-conjugated bumps!
fn fam16_weapon18_comb_cross_maxc_sometrue(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("C3", &comb_c3());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("CS2", &comb_c2_self());
    lb.push_closed("CS3", &comb_c3_self());
    lb.push_closed("S", &comb_s());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    lb.push_closed("BA", &comb_b_alt());
    lb.push_closed("BS", &comb_b_alt_swap());
    lb.push_closed("CE", &comb_clos_escape());
    lb.push_closed("EV", &comb_evo1563_kernel());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("G0", &g0);
    lb.push_closed("G1", &g1);
    lb.push_closed("GI", &comb_bump_bf1_inv());

    let mode = ((aux1 as u32) * 3 + (gkind as u32) + (n_conj as u32)) % 8;
    let k_cap = k.clamp(3, 7);
    let s_cap = s.clamp(1, 4);

    match mode {
        0 => {
            // Mode 0: Direct UTLC CombCross Synthesis: U_i = λx. U_{i-1} (S_i(U_{i-1}) x) + depth-sweeper!
            let base = if (aux1 & 1) == 0 {
                lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("GI", 1), Term::Var(0)))))
            } else {
                lam(app(lb.var("BA", 1), app(lb.var("G0", 1), app(lb.var("BS", 1), Term::Var(0)))))
            };
            lb.push("U0", base);
            let s0 = app(lb.var("C2", 0), lb.var("L", 0)); lb.push("S0", s0);
            let k_lim = k_cap.min(5);
            for i in 1..=k_lim {
                let sp = lb.var(&format!("S{}", i - 1), 0);
                let si = app(lb.var("C2", 0), sp);
                lb.push(&format!("S{}", i), si);
                let up = lb.var(&format!("U{}", i - 1), 1);
                let s_cur = lb.var(&format!("S{}", i - 1), 1);
                let ui = lam(app(up.clone(), app(app(s_cur, up), Term::Var(0))));
                lb.push(&format!("U{}", i), ui);
            }
            // Depth-sweeping walker querying ONE shared `U_k` across `k_lim + 3` distinct depths!
            let uk = lb.var(&format!("U{}", k_lim), 1);
            let mut sweep = app(uk.clone(), Term::Var(0));
            for d_i in 1..=(k_lim + 3) {
                let mut arg = Term::Var(0);
                for _ in 0..d_i { arg = app(lb.var("E", 1), arg); }
                if (d_i & 1) == 0 { arg = app(lb.var("BA", 1), arg); }
                sweep = app(sweep, app(uk.clone(), arg));
            }
            lb.push("F0", lam(sweep));
            for j in 1..=s_cap.min(3) {
                let op = if (j & 1) == 0 { "CS2" } else { "C2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap.min(3)), trig);
            lb.finish(body)
        }
        1 => {
            // Mode 1: Direct UTLC `dChainWord(k)` threshold ladder `D_1;...;D_k` + multi-depth LN probe!
            let mut chain = Term::Var(0);
            let n_st = k_cap.clamp(4, 7);
            for j in 1..=n_st {
                // Stage j: conjugate `BA`/`G0` by j layers of `E`/`FC`!
                let mut inner = chain;
                for _ in 0..j { inner = app(lb.var("FC", 1), inner); }
                let bump = if (j & 1) == 0 { lb.var("BA", 1) } else { lb.var("G0", 1) };
                inner = app(bump, inner);
                for _ in 0..j { inner = app(lb.var("E", 1), inner); }
                chain = inner;
            }
            lb.push("DC", lam(chain));
            // Drive ONE shared `DC` at `n_st + 3` distinct `E^m` / `FC` depths!
            let mut acc = app(lb.var("DC", 1), Term::Var(0));
            for m in 1..=(n_st + 3) {
                let mut x_m = Term::Var(0);
                for _ in 0..m { x_m = app(lb.var("E", 1), x_m); }
                acc = app(acc, app(lb.var("DC", 1), x_m));
            }
            lb.push("F0", lam(acc));
            let f1 = app(lb.var("CS2", 0), lb.var("F0", 0));
            lb.push("F1", f1);
            let body = apply_trigger(&lb, "F1", trig);
            lb.finish(body)
        }
        2 => {
            // Mode 2: Nested Self-Applying `if/else` Discriminators targeting ONE shared bridge core!
            let b_t = lams(2, Term::Var(1));
            let b_f = lams(2, Term::Var(0));
            let b_if = lams(3, apps(Term::Var(2), &[Term::Var(1), Term::Var(0)]));
            lb.push_closed("TT", &b_t); lb.push_closed("FF", &b_f); lb.push_closed("IF", &b_if);
            let core = lams(2, app(
                app(lb.var("BA", 2), app(Term::Var(1), app(lb.var("G0", 2), Term::Var(0)))),
                app(lb.var("BS", 2), app(Term::Var(0), app(lb.var("G1", 2), Term::Var(1)))),
            ));
            lb.push("CORE", core);
            // Self-applying discriminator step: D_step(f) = λc. λx. IF c (f (D c) (E x)) (f (D x) (BA x))
            let dstep = lams(3, apps(lb.var("IF", 3), &[
                Term::Var(1),
                apps(Term::Var(2), &[app(lb.var("D", 3), Term::Var(1)), app(lb.var("E", 3), Term::Var(0))]),
                apps(Term::Var(2), &[app(lb.var("D", 3), Term::Var(0)), app(lb.var("BA", 3), Term::Var(0))]),
            ]));
            lb.push("DS", dstep);
            let mut cur = lb.var("CORE", 0);
            for _ in 0..k_cap.min(5) { cur = app(lb.var("DS", 0), cur); }
            lb.push("F0", lam(app(apps(cur, &[lb.var("TT", 1), Term::Var(0)]), apps(lb.var("CORE", 1), &[lb.var("FF", 1), app(lb.var("FC", 1), Term::Var(0))]))));
            let it_op = if (aux1 & 1) == 0 { "CS2" } else { "CS3" };
            let f1 = app(lb.var(it_op, 0), lb.var("F0", 0));
            lb.push("F1", f1);
            let body = apply_trigger(&lb, "F1", trig);
            lb.finish(body)
        }
        3 => {
            // Mode 3: Multi-Copy `L`/`R` Pair/Swap Interleaver Comb!
            let pair = lams(3, apps(Term::Var(0), &[Term::Var(2), Term::Var(1)]));
            let fst = lams(2, Term::Var(1));
            let snd = lams(2, Term::Var(0));
            let swap = lam(app(Term::Var(0), lams(2, apps(lift_db(&pair, 3), &[Term::Var(0), Term::Var(1)]))));
            lb.push_closed("PAIR", &pair); lb.push_closed("FST", &fst); lb.push_closed("SND", &snd); lb.push_closed("SWAP", &swap);
            // Shared multi-copy collector wire `COL`
            lb.push("COL", lam(app(lb.var("G0", 1), app(lb.var("CE", 1), app(lb.var("BA", 1), Term::Var(0))))));
            // Interleaver step: splits pair `(a, b)` into TWO interleaved copies calling `COL` on L & R!
            let ilv = lams(2, app(Term::Var(0), lams(2, apps(lb.var("PAIR", 4), &[
                apps(lb.var("S", 4), &[lb.var("COL", 4), app(lb.var("L", 4), Term::Var(3)), app(lb.var("E", 4), Term::Var(1))]),
                apps(lb.var("S", 4), &[lb.var("COL", 4), Term::Var(3), app(lb.var("FC", 4), Term::Var(0))]),
            ]))));
            lb.push("ILV", ilv);
            let p0 = apps(lb.var("PAIR", 0), &[lb.var("G0", 0), lb.var("G1", 0)]);
            let mut cur = p0;
            for i in 0..k_cap.min(5) {
                cur = apps(lb.var("ILV", 0), &[lb.var("COL", 0), cur]);
                if (i & 1) == 1 { cur = app(lb.var("SWAP", 0), cur); }
            }
            lb.push("F0", lam(app(app(cur, lb.var("FST", 1)), app(app(lb.var("COL", 1), Term::Var(0)), app(lb.var("BS", 1), Term::Var(0))))));
            let f1 = app(lb.var("CS2", 0), lb.var("F0", 0));
            lb.push("F1", f1);
            let body = apply_trigger(&lb, "F1", trig);
            lb.finish(body)
        }
        4 => {
            // Mode 4: Cross-Bridge Swap Entangler (`λf.λg.λx. f (g x) (g (f x))`) + `evo1563`!
            let ent = lams(3, app(
                app(Term::Var(2), app(Term::Var(1), Term::Var(0))),
                app(Term::Var(1), app(Term::Var(2), Term::Var(0))),
            ));
            lb.push("ENT", ent);
            lb.push("W0", lam(app(lb.var("EV", 1), app(lb.var("BA", 1), Term::Var(0)))));
            lb.push("W1", lam(app(lb.var("G0", 1), app(lb.var("BS", 1), app(lb.var("FC", 1), Term::Var(0))))));
            for i in 1..=k_cap.min(5) {
                let prev = lb.var(&format!("W{}", i), 0);
                let prev2 = lb.var(&format!("W{}", i - 1), 0);
                let wi = if (i & 1) == 1 {
                    apps(lb.var("ENT", 0), &[prev, prev2])
                } else {
                    apps(lb.var("ENT", 0), &[app(lb.var("L", 0), prev), app(lb.var("CS2", 0), prev2)])
                };
                lb.push(&format!("W{}", i + 1), wi);
            }
            let top_nm = format!("W{}", k_cap.min(5) + 1);
            let f0 = app(lb.var("CS2", 0), lb.var(&top_nm, 0));
            lb.push("F0", f0);
            let body = apply_trigger(&lb, "F0", trig);
            lb.finish(body)
        }
        5 => {
            // Mode 5: De Bruijn Depth-Sweeper — calls ONE shared multi-bridge wire `SH` from `m = 6..12` lambda depths!
            let sh = if (aux1 & 1) == 0 {
                lam(app(lb.var("CS2", 1), app(lb.var("BA", 1), app(lb.var("G0", 1), app(lb.var("FC", 1), Term::Var(0))))))
            } else {
                lam(app(lb.var("EV", 1), app(lb.var("G0", 1), app(lb.var("E", 1), app(lb.var("G1", 1), Term::Var(0))))))
            };
            lb.push("SH", sh);
            let m_depths = (k_cap + 4).clamp(6, 12);
            // Build `λx_1..λx_m. (SH x_0) (SH x_1) ... (SH x_{m-1})` applied to distinct discriminators!
            let mut inner = app(lb.var("SH", m_depths), Term::Var(0));
            for v in 1..m_depths {
                let probe = if (v % 3) == 0 {
                    app(lb.var("SH", m_depths), app(lb.var("BA", m_depths), Term::Var(v)))
                } else if (v % 3) == 1 {
                    app(lb.var("SH", m_depths), app(lb.var("E", m_depths), Term::Var(v)))
                } else {
                    app(lb.var("SH", m_depths), Term::Var(v))
                };
                inner = app(inner, probe);
            }
            let fn_m = lams(m_depths, inner);
            // Supply `m_depths` distinct arguments (alternating `D`, `G0`, `BA`, `EV`, `CS2`)!
            let mut call = fn_m;
            for v in 0..m_depths {
                let arg = match v % 5 {
                    0 => lb.var("D", 0),
                    1 => lb.var("BA", 0),
                    2 => lb.var("G0", 0),
                    3 => lb.var("EV", 0),
                    _ => lb.var("CS2", 0),
                };
                call = app(call, arg);
            }
            let f0 = app(lb.var("C2", 0), lam(app(lift_db(&call, 1), Term::Var(0))));
            lb.push("F0", f0);
            let body = apply_trigger(&lb, "F0", trig);
            lb.finish(body)
        }
        6 => {
            // Mode 6: `C2_self` + `C3_self` + `S` Multi-Branch Clause Amplifier (generalizing 72D1 champions!)
            let shared = lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("G1", 1), app(lb.var("BS", 1), Term::Var(0))))));
            lb.push("SH", shared);
            let k_fan = k_cap.clamp(4, 7);
            let mut acc = app(lb.var("SH", 1), Term::Var(0));
            for d_i in 1..=k_fan {
                let mut shifted = Term::Var(0);
                for _ in 0..d_i { shifted = app(lb.var("E", 1), shifted); }
                let wrapped = if (d_i & 1) == 0 {
                    app(lb.var("FC", 1), shifted)
                } else {
                    app(lb.var("BA", 1), app(lb.var("FC", 1), shifted))
                };
                acc = apps(lb.var("S", 1), &[acc, app(lb.var("SH", 1), wrapped)]);
            }
            lb.push("F0", lam(acc));
            for j in 1..=s_cap.min(3) {
                let op = match (aux1 as u32 + j) % 3 { 0 => "CS2", 1 => "CS3", _ => "C3" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap.min(3)), trig);
            lb.finish(body)
        }
        _ => {
            // Mode 7: `k`-Bit Parity Router Comb (`MUX_k`) driving ONE shared collector across `2^k` paths!
            let b_t = lams(2, Term::Var(1));
            let b_f = lams(2, Term::Var(0));
            lb.push_closed("TT", &b_t); lb.push_closed("FF", &b_f);
            lb.push("COL", lam(app(lb.var("BA", 1), app(lb.var("G0", 1), app(lb.var("FC", 1), Term::Var(0))))));
            let bits = k_cap.clamp(3, 5);
            // Build `λb_1..λb_bits. λx. b_1 (B1 x) x ...` routed into `COL`
            let mut pipe = Term::Var(0);
            for bi in 1..=bits {
                let mut bumped = pipe.clone();
                for _ in 0..bi { bumped = app(lb.var("FC", bits + 1), bumped); }
                bumped = app(if (bi & 1) == 0 { lb.var("BA", bits + 1) } else { lb.var("G1", bits + 1) }, bumped);
                for _ in 0..bi { bumped = app(lb.var("E", bits + 1), bumped); }
                pipe = apps(Term::Var(bi), &[bumped, pipe]);
            }
            let router = lams(bits + 1, app(lb.var("COL", bits + 1), pipe));
            lb.push("MUX", router);
            // Enumerate all `2^bits` addresses via `ENUM(f) = (f TT) (f FF)` nested `bits` times!
            let mut enum_fn = lam(app(Term::Var(0), lb.var("D", 1)));
            for _ in 0..bits {
                let prev = lift_db(&enum_fn, 1);
                enum_fn = lam(app(app(prev.clone(), app(Term::Var(0), lb.var("TT", 1))), app(prev, app(Term::Var(0), lb.var("FF", 1)))));
            }
            let body = app(enum_fn, lb.var("MUX", 0));
            lb.finish(body)
        }
    }
}

// =============================================================================

/// Exact `59`-node `Θ(√u)` non-periodic triangular staircase discovered in Track `73B1` (`d_max = 19`)!
const STAIR59_JSON: &str = "[[[[[[[[[[[[[[[[[[[[[0,0]],[[[[[1,[[2,[[1,0]]]]]]],[[[[[5,2],1],0]]]]]]]]],[0,0]]],0]],[[[[2,[1,0]]]]]]]]]]]]]]],[0]]";

/// **NEW WEAPON 19 (`Fam 17`): `AntiH11_SingleQuery_MultiVisit_ClauseSplit_Hunter`**
/// Explicitly engineered to force ONE shared wire `w` to be visited `2^k` times along genuinely
/// distinct `some = true` clauses inside a SINGLE cut (`ΔC_1cut`) / SINGLE `PN` query (`ΔC_1q`)!
///   Mode 0 (`IterComp_C2Pow_MultiVisit`): `C2^k`/`C3^k` iterating `λx. W (E (W (BA x)))`!
///   Mode 1 (`MultiShare_SelfApply_Tower`): `λf. f (E (f (BA (f (FC (f x))))))` + `C2_self`/`C3_self`/`S`!
///   Mode 2 (`Staircase59_Amplifier`): Direct `59`-node triangular staircase wrapped in `C2`/`CS2`/`CS3`/`S`/`D`/`L`!
///   Mode 3 (`MultiCut_Fan_Bombardment`): Deep nested `LN`-cut fan colliding against a shared multi-branch wire in 1 PN!
///   Mode 4 (`CounterDriven_SharedWire_1q`): `k`-bit Church binary counter calling ONE shared wire `W` per count!
///   Mode 5 (`NonPeriodic_ThueMorse_SelfVisit`): Non-periodic Thue-Morse substitution visiting ONE shared wire `W` `2^k` times!
///   Mode 6 (`DoubleC2Self_CrossVisit`): Cross-interleaved `C2_self` + `C3_self` + `S` + `evo1563` + `CE` multi-visit loop!
///   Mode 7 (`Nested_LetShare_CombCross_1q`): `Let`-bound shared wire `W` in a `2^k` binary tree with depth-dependent shifts!
fn fam17_weapon19_single_query_multivisit_hunter(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("C3", &comb_c3());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0)); lb.push("C4", c4);
    lb.push_closed("CS2", &comb_c2_self());
    lb.push_closed("CS3", &comb_c3_self());
    lb.push_closed("S", &comb_s());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    lb.push_closed("BA", &comb_b_alt());
    lb.push_closed("BS", &comb_b_alt_swap());
    lb.push_closed("CE", &comb_clos_escape());
    lb.push_closed("EV", &comb_evo1563_kernel());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("G0", &g0);
    lb.push_closed("G1", &g1);
    lb.push_closed("GI", &comb_bump_bf1_inv());

    let mode = ((aux1 as u32) * 5 + (gkind as u32) + (n_conj as u32)) % 8;
    let k_cap = k.clamp(2, 6);
    let s_cap = s.clamp(1, 4);

    match mode {
        0 => {
            // Mode 0: `IterComp_C2Pow_MultiVisit` — iterate ONE shared multi-bridge wire `W` 2^k times in ONE cut!
            let w_core = if (aux1 & 1) == 0 {
                lam(app(lb.var("BA", 1), app(lb.var("G0", 1), app(lb.var("BS", 1), Term::Var(0)))))
            } else {
                lam(app(lb.var("G0", 1), app(lb.var("EV", 1), app(lb.var("G1", 1), Term::Var(0)))))
            };
            lb.push("W", w_core);
            // Step: `λx. W (E (W (BA (FC x))))` (every step visits `W` twice with distinct prefixes!)
            let step = lam(app(
                lb.var("W", 1),
                app(lb.var("E", 1), app(lb.var("W", 1), app(lb.var("BA", 1), app(lb.var("FC", 1), Term::Var(0))))),
            ));
            lb.push("ST", step);
            let iter_it = match k_cap % 4 {
                0 => app(lb.var("C2", 0), lb.var("ST", 0)),
                1 => app(lb.var("C3", 0), lb.var("ST", 0)),
                2 => app(lb.var("C4", 0), lb.var("ST", 0)),
                _ => apps(lb.var("C4", 0), &[lb.var("C2", 0), lb.var("ST", 0)]),
            };
            lb.push("F0", iter_it);
            for j in 1..=s_cap.min(3) {
                let op = if (j & 1) == 0 { "CS2" } else { "C2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap.min(3)), trig);
            lb.finish(body)
        }
        1 => {
            // Mode 1: `MultiShare_SelfApply_Tower` — `λf. λx. f (E (f (BA (f (FC (f x))))))` iterated via `C2_self`/`S`!
            let quad = lams(2, app(
                Term::Var(1),
                app(lb.var("E", 2), app(
                    Term::Var(1),
                    app(lb.var("BA", 2), app(
                        Term::Var(1),
                        app(lb.var("FC", 2), app(Term::Var(1), Term::Var(0))),
                    )),
                )),
            ));
            lb.push("Q4", quad);
            lb.push("W0", lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("GI", 1), Term::Var(0))))));
            for i in 1..=k_cap.min(4) {
                let wp = lb.var(&format!("W{}", i - 1), 0);
                let wi = match (aux1 as u32 + i) % 3 {
                    0 => app(lb.var("Q4", 0), wp),
                    1 => app(lb.var("CS2", 0), app(lb.var("Q4", 0), wp)),
                    _ => apps(lb.var("S", 0), &[app(lb.var("Q4", 0), wp.clone()), app(lb.var("CS3", 0), wp)]),
                };
                lb.push(&format!("W{}", i), wi);
            }
            let top = format!("W{}", k_cap.min(4));
            let body = apply_trigger(&lb, &top, trig);
            lb.finish(body)
        }
        2 => {
            // Mode 2: `Staircase59_Amplifier` — directly embeds Track 73B1's `59`-node `Θ(√u)` staircase!
            let st59 = parse_term_json(STAIR59_JSON);
            lb.push_closed("ST59", &st59);
            let m2 = (aux1 as u32 + gkind as u32) % 5;
            let amp = match m2 {
                0 => app(lb.var("CS2", 0), lb.var("ST59", 0)),
                1 => app(lb.var("C2", 0), app(lb.var("D", 0), lb.var("ST59", 0))),
                2 => apps(lb.var("S", 0), &[lb.var("ST59", 0), app(lb.var("BA", 0), lb.var("ST59", 0)), lb.var("D", 0)]),
                3 => app(lb.var("CS3", 0), lam(app(lb.var("ST59", 1), app(lb.var("E", 1), app(lb.var("ST59", 1), Term::Var(0)))))),
                _ => app(
                    lam(app(app(Term::Var(0), app(lb.var("E", 1), Term::Var(0))), app(Term::Var(0), app(lb.var("BA", 1), Term::Var(0))))),
                    lb.var("ST59", 0),
                ),
            };
            let body = match s_cap % 3 {
                0 => amp,
                1 => app(lb.var("D", 0), amp),
                _ => app(app(lb.var("L", 0), amp), lb.var("G0", 0)),
            };
            lb.finish(body)
        }
        3 => {
            // Mode 3: `MultiCut_Fan_Bombardment` — deep `LN`-cut tower colliding with a shared wire in 1 PN!
            lb.push("SH", lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("G1", 1), app(lb.var("CE", 1), Term::Var(0)))))));
            // Build `m` nested lambdas creating `m` distinct LN cuts on a single fan!
            let m_cuts = (k_cap + 4).clamp(6, 12);
            let mut inner = app(lb.var("SH", m_cuts), Term::Var(0));
            for v in 1..m_cuts {
                let mut t = Term::Var(v);
                if (v & 1) == 0 { t = app(lb.var("BA", m_cuts), t); }
                else { t = app(lb.var("E", m_cuts), t); }
                inner = app(inner, app(lb.var("SH", m_cuts), t));
            }
            let tower = lams(m_cuts, app(app(Term::Var(0), inner), Term::Var(m_cuts - 1)));
            lb.push("TW", tower);
            let mut call = app(lb.var("CS2", 0), lb.var("TW", 0));
            for v in 0..m_cuts {
                let arg = if (v & 1) == 0 { lb.var("D", 0) } else { lb.var("SH", 0) };
                call = app(call, arg);
            }
            let body = app(lb.var("D", 0), lam(app(lift_db(&call, 1), Term::Var(0))));
            lb.finish(body)
        }
        4 => {
            // Mode 4: `CounterDriven_SharedWire_1q` — `k`-bit Church counter invoking ONE shared `W` per tick!
            let pair = lams(3, apps(Term::Var(0), &[Term::Var(2), Term::Var(1)]));
            let b0 = lams(2, Term::Var(1));
            let b1 = lams(2, Term::Var(0));
            lb.push_closed("PAIR", &pair); lb.push_closed("B0", &b0); lb.push_closed("B1", &b1);
            lb.push("W", lam(app(lb.var("BA", 1), app(lb.var("G0", 1), app(lb.var("BS", 1), Term::Var(0))))));
            let step_bit = lams(3, apps(Term::Var(1), &[
                apps(lb.var("PAIR", 3), &[lb.var("B1", 3), app(lb.var("W", 3), app(lb.var("E", 3), Term::Var(0)))]),
                apps(lb.var("PAIR", 3), &[lb.var("B0", 3), app(Term::Var(2), app(lb.var("W", 3), app(lb.var("FC", 3), Term::Var(0))))]),
            ]));
            lb.push("SB", step_bit);
            let bits = k_cap.clamp(3, 5);
            let mut inc = lam(app(Term::Var(0), app(lb.var("SB", 1), lb.var("W", 1))));
            for _ in 0..bits { inc = lam(app(Term::Var(0), app(lb.var("SB", 1), lift_db(&inc, 1)))); }
            lb.push("INC", inc);
            let mut st = lb.var("W", 0);
            for _ in 0..bits { st = apps(lb.var("PAIR", 0), &[lb.var("B0", 0), st]); }
            lb.push("ST0", st);
            let iter_inc = match s_cap % 3 {
                0 => apps(lb.var("C4", 0), &[lb.var("C2", 0), lb.var("INC", 0)]),
                1 => app(lb.var("CS2", 0), lb.var("INC", 0)),
                _ => app(lb.var("C3", 0), app(lb.var("C2", 0), lb.var("INC", 0))),
            };
            let body = app(lb.var("D", 0), app(app(iter_inc, lb.var("ST0", 0)), lams(2, app(Term::Var(1), app(lb.var("W", 2), Term::Var(0))))));
            lb.finish(body)
        }
        5 => {
            // Mode 5: `NonPeriodic_ThueMorse_SelfVisit` — Thue-Morse substitution visiting ONE shared wire `W`!
            lb.push("W", lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("G1", 1), Term::Var(0))))));
            lb.push("A0", lam(app(lb.var("W", 1), app(lb.var("E", 1), Term::Var(0)))));
            lb.push("B0", lam(app(lb.var("W", 1), app(lb.var("BA", 1), app(lb.var("FC", 1), Term::Var(0))))));
            let kl = k_cap.clamp(2, 5);
            for i in 1..=kl {
                let ap = lb.var(&format!("A{}", i - 1), 1);
                let bp = lb.var(&format!("B{}", i - 1), 1);
                lb.push(&format!("A{}", i), lam(app(ap, app(bp, Term::Var(0)))));
                let ap2 = lb.var(&format!("A{}", i - 1), 1);
                let bp2 = lb.var(&format!("B{}", i - 1), 1);
                let bi = if (aux1 & 1) == 0 {
                    lam(app(bp2, app(ap2, Term::Var(0))))
                } else {
                    lam(app(bp2, app(lb.var("W", 1), app(ap2, Term::Var(0)))))
                };
                lb.push(&format!("B{}", i), bi);
            }
            lb.push("F0", lb.var(&format!("A{}", kl), 0));
            for j in 1..=s_cap.min(3) {
                let op = if (j & 1) == 0 { "CS2" } else { "C2" };
                let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
                lb.push(&format!("F{}", j), fj);
            }
            let body = apply_trigger(&lb, &format!("F{}", s_cap.min(3)), trig);
            lb.finish(body)
        }
        6 => {
            // Mode 6: `DoubleC2Self_CrossVisit` — cross-interleaved `CS2` + `CS3` + `S` + `EV` + `CE` multi-visit!
            lb.push("W", lam(app(lb.var("EV", 1), app(lb.var("BA", 1), app(lb.var("CE", 1), Term::Var(0))))));
            let cross = lams(2, app(
                app(Term::Var(1), app(lb.var("W", 2), app(lb.var("E", 2), Term::Var(0)))),
                app(app(Term::Var(1), Term::Var(1)), app(lb.var("W", 2), app(lb.var("BS", 2), Term::Var(0)))),
            ));
            lb.push("CR", cross);
            let mut cur = lb.var("W", 0);
            for i in 0..k_cap.min(4) {
                cur = match (aux1 as u32 + i) % 3 {
                    0 => app(lb.var("CR", 0), cur),
                    1 => app(lb.var("CS2", 0), cur),
                    _ => apps(lb.var("S", 0), &[app(lb.var("CS3", 0), cur.clone()), app(lb.var("L", 0), cur)]),
                };
            }
            lb.push("F0", cur);
            let body = apply_trigger(&lb, "F0", trig);
            lb.finish(body)
        }
        _ => {
            // Mode 7: `Nested_LetShare_CombCross_1q` — `Let`-bound shared wire `W` in a `2^k` shifted binary tree!
            lb.push("W", lam(app(lb.var("BA", 1), app(lb.var("G0", 1), app(lb.var("GI", 1), Term::Var(0))))));
            let fork = lams(2, app(
                app(Term::Var(1), app(lb.var("W", 2), app(lb.var("E", 2), Term::Var(0)))),
                app(Term::Var(1), app(lb.var("W", 2), app(lb.var("BA", 2), app(lb.var("FC", 2), Term::Var(0))))),
            ));
            lb.push("FK", fork);
            lb.push("T0", lb.var("W", 0));
            let kl = k_cap.clamp(2, 5);
            for i in 1..=kl {
                let tp = lb.var(&format!("T{}", i - 1), 0);
                let ti = if (i & 1) == 0 {
                    app(lb.var("FK", 0), app(lb.var("L", 0), tp))
                } else {
                    app(lb.var("FK", 0), tp)
                };
                lb.push(&format!("T{}", i), ti);
            }
            let f0 = app(lb.var("CS2", 0), lb.var(&format!("T{}", kl), 0));
            lb.push("F0", f0);
            let body = apply_trigger(&lb, "F0", trig);
            lb.finish(body)
        }
    }
}

// =============================================================================
// 2B. WEAPON 14 (Fam 18): `ΔC_1cut` & `ΔC_1q`-TARGETED FREE-AST CROSSOVER & RANDOM (Fam 19)
// =============================================================================

struct XorShift64(u64);
impl XorShift64 {
    fn new(seed: u64) -> Self { XorShift64(if seed == 0 { 0x9E3779B97F4A7C15 } else { seed }) }
    fn next_u64(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn gen(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

fn max_free_var_plus1(t: &Term, bound: u32) -> u32 {
    match t {
        Term::Var(k) => if *k >= bound { *k - bound + 1 } else { 0 },
        Term::Lam(b) => max_free_var_plus1(b, bound + 1),
        Term::App(f, a) => max_free_var_plus1(f, bound).max(max_free_var_plus1(a, bound)),
    }
}

fn collect_sites(t: &Term, depth: u32, path: &mut Vec<u8>, out: &mut Vec<(Vec<u8>, u32, u32)>) {
    let need = max_free_var_plus1(t, 0);
    out.push((path.clone(), depth, need));
    match t {
        Term::Var(_) => {}
        Term::Lam(b) => { path.push(0); collect_sites(b, depth + 1, path, out); path.pop(); }
        Term::App(f, a) => {
            path.push(1); collect_sites(f, depth, path, out); path.pop();
            path.push(2); collect_sites(a, depth, path, out); path.pop();
        }
    }
}

fn get_at_path<'a>(mut t: &'a Term, path: &[u8]) -> &'a Term {
    for &step in path {
        t = match (t, step) {
            (Term::Lam(b), 0) => b,
            (Term::App(f, _), 1) => f,
            (Term::App(_, a), 2) => a,
            _ => unreachable!(),
        };
    }
    t
}

fn replace_at_path(t: &Term, path: &[u8], repl: Term) -> Term {
    if path.is_empty() { return repl; }
    match (t, path[0]) {
        (Term::Lam(b), 0) => lam(replace_at_path(b, &path[1..], repl)),
        (Term::App(f, a), 1) => app(replace_at_path(f, &path[1..], repl), a.as_ref().clone()),
        (Term::App(f, a), 2) => app(f.as_ref().clone(), replace_at_path(a, &path[1..], repl)),
        _ => unreachable!(),
    }
}


fn weapon14_crossover_or_mutate(rng: &mut XorShift64, p1: &Term, p2: Option<&Term>) -> Option<Term> {
    let mut sites1 = Vec::new();
    let mut path = Vec::new();
    collect_sites(p1, 0, &mut path, &mut sites1);
    if sites1.len() <= 1 { return None; }
    let (ref site_path, site_d, _) = sites1[1 + rng.gen(sites1.len() - 1)];
    let target = get_at_path(p1, site_path);

    let atoms = [
        comb_c2(), comb_c3(), comb_c5(), comb_c2_self(), comb_c3_self(),
        comb_s(), comb_l_op(), comb_exp(), comb_fc(), comb_d(), comb_i(),
        comb_b_alt(), comb_b_alt_swap(), comb_clos_escape(), comb_evo1563_kernel(),
        comb_bump_bf1(), comb_bump_bf2(), comb_bump_bf1_inv(), comb_bouncing_a(), comb_bouncing_b(),
        make_strad_bump(&comb_bump_bf1(), 2), make_strad_bump(&comb_bump_bf2(), 2),
        comb_l_of(&comb_bump_bf1()), comb_l_pow_of(2, &comb_bump_bf1()), comb_ut_s509(),
        lams(2, app(Term::Var(0), Term::Var(0))),
    ];

    let op_kind = if p2.is_some() { rng.gen(9) } else { 2 + rng.gen(7) };
    let new_sub = match op_kind {
        0 | 1 => {
            let p2_t = p2.unwrap();
            let mut sites2 = Vec::new();
            let mut path2 = Vec::new();
            collect_sites(p2_t, 0, &mut path2, &mut sites2);
            let mut compat: Vec<usize> = Vec::new();
            for (idx, &(_, _, need)) in sites2.iter().enumerate() {
                if need <= site_d {
                    let sub_ref = get_at_path(p2_t, &sites2[idx].0);
                    let sz = ast_size(sub_ref);
                    if sz >= 2 && sz <= 140 { compat.push(idx); }
                }
            }
            if compat.is_empty() { return None; }
            let pick = compat[rng.gen(compat.len())];
            let sub = get_at_path(p2_t, &sites2[pick].0);
            if sites2[pick].2 == 0 { lift_db(sub, site_d) } else { sub.clone() }
        }
        2 => {
            if site_d == 0 { return None; }
            Term::Var(rng.gen(site_d as usize) as u32)
        }
        3 => {
            let a = lift_db(&atoms[rng.gen(atoms.len())], site_d);
            if rng.gen(2) == 0 { app(a, target.clone()) } else { app(target.clone(), a) }
        }
        4 => {
            match rng.gen(3) {
                0 => app(target.clone(), target.clone()),
                1 => app(lam(app(Term::Var(0), Term::Var(0))), target.clone()),
                _ => app(lams(2, app(Term::Var(0), Term::Var(0))), target.clone()),
            }
        }
        5 => {
            let t1 = lift_db(target, 1);
            if rng.gen(2) == 0 {
                lam(app(t1, Term::Var(0)))
            } else {
                lam(app(lift_db(&comb_exp(), site_d + 1), app(t1, app(lift_db(&comb_fc(), site_d + 1), Term::Var(0)))))
            }
        }
        6 => {
            // Single-cut multi-visit share mutation: `(λf. λx. f (E (f (BA (f x))))) target`!
            let e2 = lift_db(&comb_exp(), site_d + 2);
            let ba2 = lift_db(&comb_b_alt(), site_d + 2);
            let tri = lams(2, app(Term::Var(1), app(e2, app(Term::Var(1), app(ba2, app(Term::Var(1), Term::Var(0)))))));
            app(tri, target.clone())
        }
        7 => {
            let t1 = lift_db(target, 1);
            let e1 = lift_db(&comb_exp(), site_d + 1);
            let ba1 = lift_db(&comb_b_alt(), site_d + 1);
            if rng.gen(2) == 0 {
                lam(app(app(t1.clone(), app(e1, Term::Var(0))), app(t1, app(ba1, Term::Var(0)))))
            } else {
                app(lift_db(&comb_c2_self(), site_d), target.clone())
            }
        }
        _ => {
            let a = lift_db(&atoms[rng.gen(atoms.len())], site_d);
            let b = lift_db(&atoms[rng.gen(atoms.len())], site_d);
            app(a, b)
        }
    };

    let cand = replace_at_path(p1, site_path, new_sub);
    if is_closed(&cand) && ast_size(&cand) <= 600 && lam_depth(&cand, 0) <= 48 {
        Some(cand)
    } else {
        None
    }
}
fn gen_random_closed_dmax(rng: &mut XorShift64, target_dmax: u32, with_atoms: bool) -> Term {
    fn gen_rec(rng: &mut XorShift64, depth: u32, max_d: u32, budget: &mut usize, must_reach: bool) -> Term {
        if must_reach && depth == max_d { return Term::Var(rng.gen(depth as usize) as u32); }
        if must_reach {
            if *budget <= (max_d - depth) as usize + 1 || rng.gen(3) != 0 {
                *budget = budget.saturating_sub(1);
                return lam(gen_rec(rng, depth + 1, max_d, budget, true));
            }
            *budget = budget.saturating_sub(1);
            let left_reach = rng.gen(2) == 0;
            let f = gen_rec(rng, depth, max_d, budget, left_reach);
            let a = gen_rec(rng, depth, max_d, budget, !left_reach);
            return app(f, a);
        }
        if *budget == 0 || (depth > 0 && rng.gen(4) == 0) {
            if depth == 0 { return lam(Term::Var(0)); }
            return Term::Var(rng.gen(depth as usize) as u32);
        }
        *budget = budget.saturating_sub(1);
        if depth == 0 || (depth < max_d && rng.gen(3) == 0) {
            lam(gen_rec(rng, depth + 1, max_d, budget, false))
        } else {
            let f = gen_rec(rng, depth, max_d, budget, false);
            let a = gen_rec(rng, depth, max_d, budget, false);
            app(f, a)
        }
    }

    if !with_atoms {
        let mut budget = (target_dmax as usize) * 2 + 6 + rng.gen(18);
        let t = gen_rec(rng, 0, target_dmax, &mut budget, true);
        let mut b2 = 4 + rng.gen(10);
        let arg = gen_rec(rng, 0, target_dmax, &mut b2, false);
        let out = if matches!(t, Term::Lam(_)) { app(t, arg) } else { t };
        debug_assert!(is_closed(&out));
        return out;
    }

    let atoms = [
        comb_c2(), comb_c3(), comb_c2_self(), comb_s(), comb_l_op(), comb_exp(), comb_fc(), comb_d(), comb_i(),
        comb_b_alt(), comb_b_alt_swap(), comb_clos_escape(), comb_evo1563_kernel(),
        comb_bump_bf1(), comb_bump_bf2(), comb_bump_bf1_inv(), comb_bouncing_a(), comb_ut_s509(),
    ];
    let mut t = atoms[rng.gen(atoms.len())].clone();
    let n_apps = 3 + rng.gen(6);
    for _ in 0..n_apps {
        let a = atoms[rng.gen(atoms.len())].clone();
        t = if rng.gen(3) == 0 { app(a, t) } else { app(t, a) };
    }
    let cur_d = lam_depth(&t, 0) as u32;
    if cur_d < target_dmax {
        let pad = (target_dmax - cur_d).min(10);
        for _ in 0..pad {
            t = app(lam(app(lift_db(&t, 1), Term::Var(0))), comb_i());
        }
    }
    debug_assert!(is_closed(&t));
    t
}

// =============================================================================
// 3. UPGRADE 3: DETERMINISTIC PLANDOWSKI/LOHREY BALANCED AVL-SLP `RopeStorePlus`
// =============================================================================

#[derive(Clone, Copy, Debug)]
enum Wire {
    Id,
    X,
    Raise0(u32),
    Bridge(i32),
    Cat(i32, i32),
}

const M61: u64 = (1u64 << 61) - 1;
const M61_128: u128 = M61 as u128;
const BASE_H: u64 = 1315423911;

#[inline]
fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}
#[inline]
fn sub_m61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M61 - b }
}
#[inline]
fn mul_m61(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let r = ((p & M61_128) + (p >> 61)) as u64;
    if r >= M61 { r - M61 } else { r }
}
fn pow_m61(mut base: u64, mut exp: u128) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if (exp & 1) != 0 { acc = mul_m61(acc, base); }
        exp >>= 1;
        if exp > 0 { base = mul_m61(base, base); }
    }
    acc
}

#[derive(Clone, Copy, Debug)]
struct RopeNode {
    is_run: bool,
    bit: u8,
    left: u32,
    right: u32,
    len: u128,
    runs: u64,
    first_sym: u8,
    first_cnt: u128,
    last_sym: u8,
    last_cnt: u128,
    height: u16,
    h1: u64,
    pow_b: u64,
}

struct RopeStorePlus {
    nodes: Vec<RopeNode>,
    run_intern: HashMap<(u8, u128), u32>,
    cat_intern: HashMap<(u32, u32), u32>,
    /// 4-tuple Lohrey proven-equality / LCP memo: `(a, oa, b, ob) -> (proven_eq_len, is_exact_lcp)`
    rep_intern: HashMap<(u32, u128), u32>,
    lcp_memo: HashMap<(u32, u128, u32, u128), (u128, bool)>,
    inv_bm1: u64,
    ops: u64,
    op_cap: u64,
    time_cap_ms: u128,
    t0: Instant,
    max_height: u16,
    max_bits: u128,
    max_runs: u64,
    lcp_memo_hits: u64,
    period_halvings: u64,
    aborted: bool,
}

impl RopeStorePlus {
    fn new(op_cap: u64, time_cap_ms: u128, t0: Instant) -> Self {
        let empty = RopeNode {
            is_run: true, bit: 2, left: 0, right: 0, len: 0, runs: 0,
            first_sym: 2, first_cnt: 0, last_sym: 2, last_cnt: 0,
            height: 0, h1: 0, pow_b: 1,
        };
        let inv_bm1 = pow_m61(BASE_H - 1, (M61 - 2) as u128);
        RopeStorePlus {
            nodes: vec![empty],
            run_intern: HashMap::with_capacity(256),
            cat_intern: HashMap::with_capacity(1024),
            rep_intern: HashMap::with_capacity(256),
            lcp_memo: HashMap::with_capacity(1024),
            inv_bm1,
            ops: 0, op_cap, time_cap_ms, t0,
            max_height: 0, max_bits: 0, max_runs: 0,
            lcp_memo_hits: 0, period_halvings: 0,
            aborted: false,
        }
    }

    #[inline]
    fn bump(&mut self, n: u64) -> bool {
        self.ops = self.ops.saturating_add(n);
        if self.ops > self.op_cap {
            self.aborted = true;
            return false;
        }
        if (self.ops & 4095) == 0 && self.t0.elapsed().as_millis() > self.time_cap_ms {
            self.aborted = true;
            return false;
        }
        true
    }

    #[inline] fn len(&self, u: u32) -> u128 { self.nodes[u as usize].len }
    #[inline] fn first_sym(&self, u: u32) -> u8 { self.nodes[u as usize].first_sym }
    #[inline] fn leading_zeros(&self, u: u32) -> u128 {
        let nd = self.nodes[u as usize];
        if nd.first_sym == 0 { nd.first_cnt } else { 0 }
    }
    #[inline] fn trailing_zeros(&self, u: u32) -> u128 {
        let nd = self.nodes[u as usize];
        if nd.last_sym == 0 { nd.last_cnt } else { 0 }
    }
    #[inline] fn is_all_zeros(&self, u: u32) -> bool {
        u == 0 || (self.nodes[u as usize].first_sym == 0 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len)
    }

    fn mk_run(&mut self, bit: u8, cnt: u128) -> u32 {
        if cnt == 0 || self.aborted { return 0; }
        if let Some(&id) = self.run_intern.get(&(bit, cnt)) { return id; }
        if !self.bump(1) { return 0; }
        let pb = pow_m61(BASE_H, cnt);
        let val = (bit as u64) + 1;
        let h1 = mul_m61(mul_m61(val, sub_m61(pb, 1)), self.inv_bm1);
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode {
            is_run: true, bit, left: 0, right: 0, len: cnt, runs: 1,
            first_sym: bit, first_cnt: cnt, last_sym: bit, last_cnt: cnt,
            height: 1, h1, pow_b: pb,
        });
        self.run_intern.insert((bit, cnt), id);
        if 1 > self.max_height { self.max_height = 1; }
        if cnt > self.max_bits { self.max_bits = cnt; }
        if 1 > self.max_runs { self.max_runs = 1; }
        id
    }

    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; }
        if b == 0 { return a; }
        if self.aborted { return 0; }
        if let Some(&id) = self.cat_intern.get(&(a, b)) { return id; }
        let na = self.nodes[a as usize];
        let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit {
            let Some(sum) = na.len.checked_add(nb.len) else { self.aborted = true; return 0; };
            return self.mk_run(na.bit, sum);
        }
        if !self.bump(1) { return 0; }
        let Some(ln) = na.len.checked_add(nb.len) else { self.aborted = true; return 0; };
        let rn = na.runs.saturating_add(nb.runs).saturating_sub(if na.last_sym == nb.first_sym { 1 } else { 0 });
        let fs = na.first_sym;
        let fc = if na.first_cnt == na.len && nb.first_sym == na.first_sym {
            na.first_cnt.saturating_add(nb.first_cnt)
        } else { na.first_cnt };
        let ls = nb.last_sym;
        let lc = if nb.last_cnt == nb.len && na.last_sym == nb.last_sym {
            nb.last_cnt.saturating_add(na.last_cnt)
        } else { nb.last_cnt };
        let ht = 1 + na.height.max(nb.height);
        let h1 = add_m61(mul_m61(na.h1, nb.pow_b), nb.h1);
        let pb = mul_m61(na.pow_b, nb.pow_b);
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode {
            is_run: false, bit: 2, left: a, right: b, len: ln, runs: rn,
            first_sym: fs, first_cnt: fc, last_sym: ls, last_cnt: lc,
            height: ht, h1, pow_b: pb,
        });
        self.cat_intern.insert((a, b), id);
        if ht > self.max_height { self.max_height = ht; }
        if ln > self.max_bits { self.max_bits = ln; }
        if rn > self.max_runs { self.max_runs = rn; }
        id
    }

    fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; }
        if b == 0 { return a; }
        if self.aborted { return 0; }
        let na = self.nodes[a as usize];
        let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit {
            let Some(sum) = na.len.checked_add(nb.len) else { self.aborted = true; return 0; };
            return self.mk_run(na.bit, sum);
        }
        if na.height > nb.height + 1 {
            let al = na.left; let ar = na.right;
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
            let bl = nb.left; let br = nb.right;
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

    fn prefix(&mut self, u: u32, k: u128) -> u32 {
        if k == 0 || u == 0 || self.aborted { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return u; }
        if !self.bump(1) { return 0; }
        if nu.is_run { return self.mk_run(nu.bit, k); }
        let llen = self.nodes[nu.left as usize].len;
        if k <= llen {
            self.prefix(nu.left, k)
        } else {
            let r = self.prefix(nu.right, k - llen);
            self.concat(nu.left, r)
        }
    }

    fn suffix(&mut self, u: u32, k: u128) -> u32 {
        if k == 0 || u == 0 || self.aborted { return u; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return 0; }
        if !self.bump(1) { return 0; }
        if nu.is_run { return self.mk_run(nu.bit, nu.len - k); }
        let llen = self.nodes[nu.left as usize].len;
        if k < llen {
            let l = self.suffix(nu.left, k);
            self.concat(l, nu.right)
        } else {
            self.suffix(nu.right, k - llen)
        }
    }

    /// Exact length of leading `bit`-run in `u[off .. off + lim)` in `O(height)`.
    fn leading_bit_run(&mut self, mut u: u32, mut off: u128, bit: u8, lim: u128) -> u128 {
        if lim == 0 || u == 0 || self.aborted { return 0; }
        loop {
            let nu = self.nodes[u as usize];
            if off == 0 {
                return if nu.first_sym == bit { nu.first_cnt.min(lim) } else { 0 };
            }
            if nu.is_run {
                return if nu.bit == bit { (nu.len - off).min(lim) } else { 0 };
            }
            if !self.bump(1) { return 0; }
            let llen = self.nodes[nu.left as usize].len;
            if off >= llen {
                u = nu.right;
                off -= llen;
            } else if off + lim <= llen {
                u = nu.left;
            } else {
                let left_rem = llen - off;
                let got_l = self.leading_bit_run(nu.left, off, bit, left_rem);
                if got_l < left_rem || self.aborted { return got_l; }
                return got_l + self.leading_bit_run(nu.right, 0, bit, lim - left_rem);
            }
        }
    }

    /// Lohrey tight-hull minimal spanning node descent.
    #[inline]
    fn tight_descend(&mut self, mut u: u32, mut off: u128, ln: u128) -> (u32, u128) {
        while u != 0 && !self.aborted {
            let nu = self.nodes[u as usize];
            if nu.is_run { break; }
            let llen = self.nodes[nu.left as usize].len;
            if off + ln <= llen {
                if !self.bump(1) { break; }
                u = nu.left;
            } else if off >= llen {
                if !self.bump(1) { break; }
                u = nu.right;
                off -= llen;
            } else {
                break;
            }
        }
        (u, off)
    }

    /// Sound `O(log N)` Mersenne-61 Karp-Rabin reject filter ONLY (`h_a != h_b => GUARANTEED unequal`).
    fn hash_slice(&mut self, u: u32, off: u128, ln: u128) -> (u64, u64) {
        if ln == 0 || u == 0 || self.aborted { return (0, 1); }
        let nu = self.nodes[u as usize];
        if off == 0 && ln == nu.len { return (nu.h1, nu.pow_b); }
        if !self.bump(1) { return (0, 1); }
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

    #[inline]
    fn record_proven_eq(&mut self, key: (u32, u128, u32, u128), ln: u128, exact: bool) {
        if self.aborted { return; }
        if let Some(entry) = self.lcp_memo.get_mut(&key) {
            if exact {
                *entry = (ln, true);
            } else if !entry.1 && ln > entry.0 {
                entry.0 = ln;
            }
        } else if self.lcp_memo.len() < 250_000 {
            self.lcp_memo.insert(key, (ln, exact));
        }
    }

    /// 100% DETERMINISTIC ZERO-COLLISION Balanced-SLP Substring Equality with Lohrey Tight-Hull,
    /// 4-tuple `lcp_memo`, `O(height)` run matching, and exact Plandowski Period-Halving.
    fn exact_eq_sub(&mut self, a0: u32, oa0: u128, b0: u32, ob0: u128, ln: u128) -> bool {
        if ln == 0 { return true; }
        if self.aborted { return false; }
        let (mut a, mut oa) = self.tight_descend(a0, oa0, ln);
        let (mut b, mut ob) = self.tight_descend(b0, ob0, ln);
        if self.aborted { return false; }
        if a == b && oa == ob { return true; }
        let mut na = self.nodes[a as usize];
        let mut nb = self.nodes[b as usize];
        if na.is_run && nb.is_run { return na.bit == nb.bit; }
        if na.is_run { return self.leading_bit_run(b, ob, na.bit, ln) == ln; }
        if nb.is_run { return self.leading_bit_run(a, oa, nb.bit, ln) == ln; }

        if (a, oa) > (b, ob) {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut oa, &mut ob);
            std::mem::swap(&mut na, &mut nb);
        }

        let key = (a, oa, b, ob);
        if let Some(&(peq, exact)) = self.lcp_memo.get(&key) {
            if !self.bump(1) { return false; }
            self.lcp_memo_hits += 1;
            if peq >= ln { return true; }
            if exact { return false; }
            if peq > 0 {
                let ok_rest = self.exact_eq_sub(a, oa + peq, b, ob + peq, ln - peq);
                if ok_rest && !self.aborted { self.record_proven_eq(key, ln, false); }
                return ok_rest;
            }
        }

        // Exact O(1) first-run and last-run deterministic filters
        if oa == 0 && ob == 0 {
            if na.first_sym != nb.first_sym { return false; }
            let fca = na.first_cnt.min(ln);
            let fcb = nb.first_cnt.min(ln);
            if fca != fcb { return false; }
            if fca == ln { return true; }
        }
        if oa + ln == na.len && ob + ln == nb.len {
            if na.last_sym != nb.last_sym { return false; }
            let lca = na.last_cnt.min(ln);
            let lcb = nb.last_cnt.min(ln);
            if lca != lcb { return false; }
            if lca == ln { return true; }
        }

        // Sound O(log N) Karp-Rabin reject filter (NEVER accepts on hash match!)
        let ha = self.hash_slice(a, oa, ln).0;
        if self.aborted { return false; }
        let hb = self.hash_slice(b, ob, ln).0;
        if self.aborted || ha != hb { return false; }

        // Plandowski Period-Halving Self-Reduction for overlapping slices of the same SLP node!
        if a == b && oa < ob {
            let p = ob - oa;
            if ln >= 2 * p {
                if !self.bump(1) { return false; }
                self.period_halvings += 1;
                let r = (ln / (2 * p)) * p;
                let tail = ln + p - 2 * r;
                let mut ok = self.exact_eq_sub(a, oa, a, oa + p, r);
                if ok && r > p {
                    ok = self.exact_eq_sub(a, oa, a, oa + r, r);
                }
                if ok {
                    if tail <= 2 * r {
                        ok = self.exact_eq_sub(a, oa, a, oa + 2 * r, tail);
                    } else {
                        ok = self.exact_eq_sub(a, oa, a, oa + 2 * p, p)
                            && self.exact_eq_sub(a, oa, a, oa + 3 * p, p)
                            && self.exact_eq_sub(a, oa, a, oa + 4 * p, ln - 3 * p);
                    }
                }
                if ok && !self.aborted { self.record_proven_eq(key, ln, false); }
                return ok;
            }
        }

        if !self.bump(1) { return false; }
        // Deterministic Lohrey seam split along taller minimal-spanning node
        let ok = if na.height >= nb.height {
            let llen = self.nodes[na.left as usize].len;
            let mid = llen - oa;
            self.exact_eq_sub(na.left, oa, b, ob, mid) && self.exact_eq_sub(na.right, 0, b, ob + mid, ln - mid)
        } else {
            let llen = self.nodes[nb.left as usize].len;
            let mid = llen - ob;
            self.exact_eq_sub(a, oa, nb.left, ob, mid) && self.exact_eq_sub(a, oa + mid, nb.right, 0, ln - mid)
        };
        if ok && !self.aborted { self.record_proven_eq(key, ln, false); }
        ok
    }

    /// 100% DETERMINISTIC ZERO-COLLISION Balanced-SLP Longest Common Prefix.
    fn exact_lcp_sub(&mut self, a0: u32, oa0: u128, b0: u32, ob0: u128, max_ln: u128) -> u128 {
        if max_ln == 0 || self.aborted { return 0; }
        let (mut a, mut oa) = self.tight_descend(a0, oa0, max_ln);
        let (mut b, mut ob) = self.tight_descend(b0, ob0, max_ln);
        if self.aborted { return 0; }
        if a == b && oa == ob { return max_ln; }
        let mut na = self.nodes[a as usize];
        let mut nb = self.nodes[b as usize];
        if na.is_run && nb.is_run { return if na.bit == nb.bit { max_ln } else { 0 }; }
        if na.is_run { return self.leading_bit_run(b, ob, na.bit, max_ln); }
        if nb.is_run { return self.leading_bit_run(a, oa, nb.bit, max_ln); }

        if (a, oa) > (b, ob) {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut oa, &mut ob);
            std::mem::swap(&mut na, &mut nb);
        }

        let key = (a, oa, b, ob);
        if let Some(&(peq, exact)) = self.lcp_memo.get(&key) {
            if !self.bump(1) { return 0; }
            self.lcp_memo_hits += 1;
            if peq >= max_ln { return max_ln; }
            if exact { return peq; }
            if peq > 0 {
                let rest = self.exact_lcp_sub(a, oa + peq, b, ob + peq, max_ln - peq);
                let tot = peq + rest;
                if !self.aborted { self.record_proven_eq(key, tot, tot < max_ln); }
                return tot;
            }
        }

        if self.exact_eq_sub(a, oa, b, ob, max_ln) { return max_ln; }
        if self.aborted || !self.bump(1) { return 0; }

        let tot = if na.height >= nb.height {
            let llen = self.nodes[na.left as usize].len;
            let mid = llen - oa;
            let l1 = self.exact_lcp_sub(na.left, oa, b, ob, mid);
            if l1 < mid || self.aborted { l1 } else { mid + self.exact_lcp_sub(na.right, 0, b, ob + mid, max_ln - mid) }
        } else {
            let llen = self.nodes[nb.left as usize].len;
            let mid = llen - ob;
            let l1 = self.exact_lcp_sub(a, oa, nb.left, ob, mid);
            if l1 < mid || self.aborted { l1 } else { mid + self.exact_lcp_sub(a, oa + mid, nb.right, 0, max_ln - mid) }
        };
        if !self.aborted { self.record_proven_eq(key, tot, tot < max_ln); }
        tot
    }

    fn exact_lcp(&mut self, a: u32, b: u32) -> u128 {
        if a == 0 || b == 0 { return 0; }
        if a == b { return self.nodes[a as usize].len; }
        let lim = self.nodes[a as usize].len.min(self.nodes[b as usize].len);
        self.exact_lcp_sub(a, 0, b, 0, lim)
    }

    #[inline]
    fn is_prefix(&mut self, haystack: u32, needle: u32) -> bool {
        if needle == 0 || haystack == needle { return true; }
        let lh = self.nodes[haystack as usize].len;
        let ln = self.nodes[needle as usize].len;
        if lh < ln { return false; }
        if self.nodes[haystack as usize].first_sym != self.nodes[needle as usize].first_sym { return false; }
        self.exact_eq_sub(haystack, 0, needle, 0, ln)
    }

    fn slice_rope(&mut self, u: u32, off: u128, ln: u128) -> u32 {
        if ln == 0 || u == 0 || self.aborted { return 0; }
        let nu_len = self.nodes[u as usize].len;
        if off == 0 && ln >= nu_len { return u; }
        if off == 0 { return self.prefix(u, ln); }
        if off.saturating_add(ln) >= nu_len { return self.suffix(u, off); }
        let s = self.suffix(u, off);
        self.prefix(s, ln)
    }

    fn repeat_rope(&mut self, q: u32, m: u128) -> u32 {
        if m == 0 || q == 0 || self.aborted { return 0; }
        if m == 1 { return q; }
        if let Some(&ex) = self.rep_intern.get(&(q, m)) { return ex; }
        let nu = self.nodes[q as usize];
        if nu.is_run {
            let Some(tot) = nu.len.checked_mul(m) else { self.aborted = true; return 0; };
            let res = self.mk_run(nu.bit, tot);
            if !self.aborted && self.rep_intern.len() < 100_000 {
                self.rep_intern.insert((q, m), res);
            }
            return res;
        }
        let mut acc = 0u32;
        let mut base = q;
        let mut k = m;
        while k > 0 && !self.aborted {
            if (k & 1) != 0 {
                acc = if acc != 0 { self.concat(acc, base) } else { base };
            }
            k >>= 1;
            if k > 0 && !self.aborted {
                base = self.concat(base, base);
            }
        }
        if !self.aborted && self.rep_intern.len() < 100_000 {
            self.rep_intern.insert((q, m), acc);
        }
        acc
    }

    #[inline]
    fn eq_rope(&mut self, a: u32, b: u32) -> bool {
        if a == b { return true; }
        let la = self.nodes[a as usize].len;
        if la != self.nodes[b as usize].len { return false; }
        self.exact_eq_sub(a, 0, b, 0, la)
    }
}


// =============================================================================
// 4. HIGHWAY #11 ENGINE (`Q^m`-Motif Coalescing + Polarized Slicing + ΔC_1q/ΔC_1cut)
// =============================================================================

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
fn bicyclic_comp(a: (u128, u128), b: (u128, u128)) -> Option<(u128, u128)> {
    let (p1, q1) = a;
    let (p2, q2) = b;
    if q1 >= p2 {
        Some((p1, (q1 - p2).checked_add(q2)?))
    } else {
        Some((p1.checked_add(p2 - q1)?, q2))
    }
}

#[inline]
fn inv_ps(a: (u128, u128)) -> (u128, u128) { (a.1, a.0) }

#[derive(Clone, Copy, Debug)]
enum PolarSlice {
    Pure(u128, u128),
    BridgePure(u128, u128),
    BridgeGen(i32),
    Wrapped { pre: (u128, u128), core: i32, post: (u128, u128) },
    Split { pre: (u128, u128), left: i32, mid: (u128, u128), right: i32, post: (u128, u128) },
    RawCat(i32, i32),
}

#[derive(Clone, Copy, Debug)]
enum SignedSlice {
    Pure(u128, u128),
    PosBridgePure(u128, u128),
    NegBridgePure(u128, u128),
    PosBridgeGen(i32),
    NegBridgeGen(i32),
    Wrapped { pre: (u128, u128), core: i32, post: (u128, u128) },
    Split { pre: (u128, u128), left: i32, mid: (u128, u128), right: i32, post: (u128, u128) },
    RawCat(i32, i32),
}

/// Unified Highway #11 `SpineClause` / `MotifClause` (`Copy`, zero-allocation on lookup!).
///   - Ordinary clause: `motif_q == 0` (`req = pre_req`, `out = pre_out`).
///   - Periodic `Q^m`-MotifClause (`motif_q != 0`), proven for EVERY integer `m in [m_lo, m_hi]`:
///       req(m) = pre_req ++ motif_q^m ++ suf_req
///       out(m) = pre_out ++ motif_out^m ++ suf_out (++ tail_r^{motif_tails[tail_idx-1][m - m_lo]} if tail_r != 0)
#[derive(Clone, Copy, Debug)]
struct Clause11 {
    uid: u32,
    pre_req: u32,
    motif_q: u32,
    m_lo: u128,
    m_hi: u128,
    suf_req: u32,
    ub_rem: u128,
    need_eof: bool,
    out_some: bool,
    pre_out: u32,
    motif_out: u32,
    suf_out: u32,
    tail_r: u32,
    tail_idx: u32, // 0 => none; else 1-based index into `Highway11Engine::motif_tails`
    out_is_eof: bool,
}

impl Clause11 {
    #[inline]
    fn new_plain(uid: u32, req_rope: u32, ub_rem: u128, need_eof: bool, out_some: bool, out_rope: u32, out_is_eof: bool) -> Self {
        Clause11 {
            uid, pre_req: req_rope, motif_q: 0, m_lo: 0, m_hi: 0, suf_req: 0,
            ub_rem, need_eof, out_some, pre_out: out_rope, motif_out: 0, suf_out: 0,
            tail_r: 0, tail_idx: 0, out_is_eof,
        }
    }
    #[inline]
    fn is_motif(&self) -> bool { self.motif_q != 0 }
}

struct WordCache {
    clauses: Vec<Clause11>,
    indexed: bool,
    idx_bit0: Vec<usize>,
    idx_bit1: Vec<usize>,
    idx_eof: Vec<usize>,
    idx_any: Vec<usize>,
}

impl WordCache {
    fn new() -> Self {
        WordCache {
            clauses: Vec::with_capacity(2),
            indexed: false,
            idx_bit0: Vec::new(), idx_bit1: Vec::new(), idx_eof: Vec::new(), idx_any: Vec::new(),
        }
    }

    #[inline]
    fn classify_clause(rs: &RopeStorePlus, cl: &Clause11) -> u8 {
        if cl.pre_req != 0 { return rs.first_sym(cl.pre_req); }
        if cl.motif_q != 0 {
            return if cl.m_lo >= 1 { rs.first_sym(cl.motif_q) } else { 3 };
        }
        if cl.need_eof { return 2; }
        3
    }

    fn rebuild_buckets(&mut self, rs: &RopeStorePlus) {
        self.idx_bit0.clear(); self.idx_bit1.clear(); self.idx_eof.clear(); self.idx_any.clear();
        if self.clauses.len() <= 8 { self.indexed = false; return; }
        self.indexed = true;
        for (i, c) in self.clauses.iter().enumerate() {
            match Self::classify_clause(rs, c) {
                0 => self.idx_bit0.push(i),
                1 => self.idx_bit1.push(i),
                2 => self.idx_eof.push(i),
                _ => self.idx_any.push(i),
            }
        }
    }

    fn count_some_true(&self) -> usize {
        self.clauses.iter().filter(|c| c.out_some).count()
    }
}

#[derive(Clone, Copy)]
struct RopeCursorPlus {
    rem_x: u32,
    req_rope: u32,
    ub_rem: u128,
    need_eof: bool,
    commit_len: u128,
}

impl RopeCursorPlus {
    #[inline] fn new(x: u32) -> Self { RopeCursorPlus { rem_x: x, req_rope: 0, ub_rem: 0, need_eof: false, commit_len: 0 } }
    #[inline] fn commit(&mut self, rs: &RopeStorePlus) { self.commit_len = rs.len(self.req_rope); }
    #[inline] fn diff_since(&self, rs: &mut RopeStorePlus, snap: RopeCursorPlus) -> (u32, bool) {
        let old_len = rs.len(snap.req_rope);
        (rs.suffix(self.req_rope, old_len), self.need_eof)
    }
    fn demand_prefix(&mut self, rs: &mut RopeStorePlus, need: u32, monotone_safe: bool) -> bool {
        if need == 0 { return true; }
        if !rs.is_prefix(self.rem_x, need) { return false; }
        let n_len = rs.len(need);
        self.rem_x = rs.suffix(self.rem_x, n_len);
        self.req_rope = rs.concat(self.req_rope, need);
        if rs.is_all_zeros(need) {
            if self.ub_rem > 0 { debug_assert!(self.ub_rem > n_len); self.ub_rem -= n_len; }
        } else {
            self.ub_rem = 0;
        }
        if !monotone_safe { self.commit_len = rs.len(self.req_rope); }
        true
    }
    fn demand_zeros_ge(&mut self, rs: &mut RopeStorePlus, k: u128) -> bool {
        if rs.leading_zeros(self.rem_x) >= k {
            self.rem_x = rs.suffix(self.rem_x, k);
            let z = rs.mk_run(0, k);
            self.req_rope = rs.concat(self.req_rope, z);
            if self.ub_rem > 0 { debug_assert!(self.ub_rem > k); self.ub_rem -= k; }
            return true;
        }
        if self.ub_rem == 0 || k < self.ub_rem { self.ub_rem = k; }
        false
    }
    fn demand_zeros_lt(&mut self, rs: &RopeStorePlus, k: u128) -> bool {
        if rs.leading_zeros(self.rem_x) < k {
            if self.ub_rem == 0 || k < self.ub_rem { self.ub_rem = k; }
            return true;
        }
        false
    }
    fn demand_eof(&mut self, rs: &RopeStorePlus) -> bool {
        if self.rem_x == 0 {
            self.ub_rem = 0; self.need_eof = true; self.commit_len = rs.len(self.req_rope);
            return true;
        }
        false
    }
    fn demand_peek(&mut self, rs: &mut RopeStorePlus) -> u8 {
        if self.rem_x == 0 {
            self.ub_rem = 0; self.need_eof = true; self.commit_len = rs.len(self.req_rope);
            return 2;
        }
        let b = rs.first_sym(self.rem_x);
        self.rem_x = rs.suffix(self.rem_x, 1);
        let r1 = rs.mk_run(b, 1);
        self.req_rope = rs.concat(self.req_rope, r1);
        if b == 0 {
            if self.ub_rem > 0 { self.ub_rem -= 1; }
            self.commit_len = rs.len(self.req_rope);
            0
        } else {
            self.ub_rem = 0;
            self.commit_len = rs.len(self.req_rope);
            1
        }
    }
}

/// Fast Reusable Single-Query + Single-Cut Multi-Visit Clause-Split Microscope (`ΔC_1q` & `ΔC_1cut`).
struct QueryMicroscope {
    // Per-PN-query maps
    q_new_st_raw: HashMap<i32, u32>,
    q_new_st_coal: HashMap<i32, u32>,
    q_visits: HashMap<i32, u32>,
    q_hit_uids: HashMap<i32, Vec<u32>>,
    q_hit_st_uids: HashMap<i32, Vec<u32>>,
    // Per-single-cut maps
    c_new_st_raw: HashMap<i32, u32>,
    c_new_st_coal: HashMap<i32, u32>,
    c_visits: HashMap<i32, u32>,
    c_hit_uids: HashMap<i32, Vec<u32>>,
    c_hit_st_uids: HashMap<i32, Vec<u32>>,
    // Running maxima across the whole reduction
    max_dc1q_coal: u32,
    max_dc1q_raw: u32,
    max_dc1q_tot_coal: u32,
    max_dc1q_tot_raw: u32,
    max_visits_1q: u32,
    max_dist_hit_1q: u32,
    max_dist_st_hit_1q: u32,
    peak_dc1q_step: usize,
    peak_dc1q_word: i32,
    max_dc1cut_coal: u32,
    max_dc1cut_raw: u32,
    max_visits_1cut: u32,
    max_dist_hit_1cut: u32,
    max_dist_st_hit_1cut: u32,
    peak_dc1cut_step: usize,
    peak_dc1cut_word: i32,
}

impl QueryMicroscope {
    fn new() -> Self {
        QueryMicroscope {
            q_new_st_raw: HashMap::with_capacity(16),
            q_new_st_coal: HashMap::with_capacity(16),
            q_visits: HashMap::with_capacity(32),
            q_hit_uids: HashMap::with_capacity(32),
            q_hit_st_uids: HashMap::with_capacity(32),
            c_new_st_raw: HashMap::with_capacity(16),
            c_new_st_coal: HashMap::with_capacity(16),
            c_visits: HashMap::with_capacity(16),
            c_hit_uids: HashMap::with_capacity(16),
            c_hit_st_uids: HashMap::with_capacity(16),
            max_dc1q_coal: 0, max_dc1q_raw: 0, max_dc1q_tot_coal: 0, max_dc1q_tot_raw: 0,
            max_visits_1q: 0, max_dist_hit_1q: 0, max_dist_st_hit_1q: 0,
            peak_dc1q_step: 0, peak_dc1q_word: 0,
            max_dc1cut_coal: 0, max_dc1cut_raw: 0,
            max_visits_1cut: 0, max_dist_hit_1cut: 0, max_dist_st_hit_1cut: 0,
            peak_dc1cut_step: 0, peak_dc1cut_word: 0,
        }
    }

    #[inline]
    fn reset_query(&mut self) {
        if !self.q_visits.is_empty() {
            self.q_new_st_raw.clear();
            self.q_new_st_coal.clear();
            self.q_visits.clear();
            self.q_hit_uids.clear();
            self.q_hit_st_uids.clear();
        }
        self.reset_cut();
    }

    #[inline]
    fn reset_cut(&mut self) {
        if !self.c_visits.is_empty() {
            self.c_new_st_raw.clear();
            self.c_new_st_coal.clear();
            self.c_visits.clear();
            self.c_hit_uids.clear();
            self.c_hit_st_uids.clear();
        }
    }

    #[inline]
    fn record_visit(&mut self, w: i32) {
        *self.q_visits.entry(w).or_insert(0) += 1;
        *self.c_visits.entry(w).or_insert(0) += 1;
    }

    #[inline]
    fn push_uniq(map: &mut HashMap<i32, Vec<u32>>, w: i32, uid: u32) {
        let v = map.entry(w).or_default();
        if !v.contains(&uid) { v.push(uid); }
    }

    #[inline]
    fn record_hit(&mut self, w: i32, uid: u32, out_some: bool) {
        Self::push_uniq(&mut self.q_hit_uids, w, uid);
        Self::push_uniq(&mut self.c_hit_uids, w, uid);
        if out_some {
            Self::push_uniq(&mut self.q_hit_st_uids, w, uid);
            Self::push_uniq(&mut self.c_hit_st_uids, w, uid);
        }
    }

    #[inline]
    fn record_trace(&mut self, w: i32, out_some: bool, net_delta: i32, uid: u32) {
        if out_some {
            *self.q_new_st_raw.entry(w).or_insert(0) += 1;
            *self.c_new_st_raw.entry(w).or_insert(0) += 1;
            if net_delta > 0 {
                let d = net_delta as u32;
                *self.q_new_st_coal.entry(w).or_insert(0) += d;
                *self.c_new_st_coal.entry(w).or_insert(0) += d;
            }
        }
        self.record_hit(w, uid, out_some);
    }

    fn finish_cut(&mut self, step: usize) {
        if self.c_visits.is_empty() { return; }
        for (&w, &c) in &self.c_new_st_coal {
            if c > self.max_dc1cut_coal { self.max_dc1cut_coal = c; self.peak_dc1cut_step = step; self.peak_dc1cut_word = w; }
        }
        for &c in self.c_new_st_raw.values() {
            if c > self.max_dc1cut_raw { self.max_dc1cut_raw = c; }
        }
        for &v in self.c_visits.values() {
            if v > self.max_visits_1cut { self.max_visits_1cut = v; }
        }
        for u in self.c_hit_uids.values() {
            let l = u.len() as u32;
            if l > self.max_dist_hit_1cut { self.max_dist_hit_1cut = l; }
        }
        for u in self.c_hit_st_uids.values() {
            let l = u.len() as u32;
            if l > self.max_dist_st_hit_1cut { self.max_dist_st_hit_1cut = l; }
        }
    }

    fn finish_query(&mut self, step: usize) {
        if self.q_visits.is_empty() { return; }
        let mut tot_c = 0u32;
        for (&w, &c) in &self.q_new_st_coal {
            tot_c = tot_c.saturating_add(c);
            if c > self.max_dc1q_coal { self.max_dc1q_coal = c; self.peak_dc1q_step = step; self.peak_dc1q_word = w; }
        }
        let mut tot_r = 0u32;
        for &c in self.q_new_st_raw.values() {
            tot_r = tot_r.saturating_add(c);
            if c > self.max_dc1q_raw { self.max_dc1q_raw = c; }
        }
        if tot_c > self.max_dc1q_tot_coal { self.max_dc1q_tot_coal = tot_c; }
        if tot_r > self.max_dc1q_tot_raw { self.max_dc1q_tot_raw = tot_r; }
        for &v in self.q_visits.values() {
            if v > self.max_visits_1q { self.max_visits_1q = v; }
        }
        for u in self.q_hit_uids.values() {
            let l = u.len() as u32;
            if l > self.max_dist_hit_1q { self.max_dist_hit_1q = l; }
        }
        for u in self.q_hit_st_uids.values() {
            let l = u.len() as u32;
            if l > self.max_dist_st_hit_1q { self.max_dist_st_hit_1q = l; }
        }
    }
}

struct Highway11Engine {
    rs: RopeStorePlus,
    enable_motif: bool,
    caches: HashMap<i32, WordCache>,
    slices: Vec<PolarSlice>,
    motif_tails: Vec<Vec<u128>>,
    next_uid: u32,
    total_clauses: usize,
    peak_clauses_per_word: usize,
    peak_some_true_per_word: usize,
    cache_hits: u64,
    cache_misses: u64,
    underflow_coalesced_traces: u64,
    interval_merges: u64,
    motif_clauses_created: u64,
    motif_merges: u64,
    polarized_slice_hits: u64,
    qm: QueryMicroscope,
}

impl Highway11Engine {
    fn new(op_cap: u64, time_cap_ms: u128, t0: Instant, enable_motif: bool) -> Self {
        Highway11Engine {
            rs: RopeStorePlus::new(op_cap, time_cap_ms, t0),
            enable_motif,
            caches: HashMap::with_capacity(512),
            slices: Vec::with_capacity(512),
            motif_tails: Vec::with_capacity(32),
            next_uid: 1,
            total_clauses: 0,
            peak_clauses_per_word: 0,
            peak_some_true_per_word: 0,
            cache_hits: 0,
            cache_misses: 0,
            underflow_coalesced_traces: 0,
            interval_merges: 0,
            motif_clauses_created: 0,
            motif_merges: 0,
            polarized_slice_hits: 0,
            qm: QueryMicroscope::new(),
        }
    }

    #[inline]
    fn alloc_uid(&mut self) -> u32 {
        let u = self.next_uid;
        self.next_uid = self.next_uid.wrapping_add(1);
        u
    }

    #[inline]
    fn signed_slice(&self, w: i32) -> SignedSlice {
        if w == 0 { return SignedSlice::Pure(0, 0); }
        let s = self.slices[w.unsigned_abs() as usize];
        if w > 0 {
            match s {
                PolarSlice::Pure(p, q) => SignedSlice::Pure(p, q),
                PolarSlice::BridgePure(p, q) => SignedSlice::PosBridgePure(p, q),
                PolarSlice::BridgeGen(m) => SignedSlice::PosBridgeGen(m),
                PolarSlice::Wrapped { pre, core, post } => SignedSlice::Wrapped { pre, core, post },
                PolarSlice::Split { pre, left, mid, right, post } => SignedSlice::Split { pre, left, mid, right, post },
                PolarSlice::RawCat(u, v) => SignedSlice::RawCat(u, v),
            }
        } else {
            match s {
                PolarSlice::Pure(p, q) => SignedSlice::Pure(q, p),
                PolarSlice::BridgePure(p, q) => SignedSlice::NegBridgePure(p, q),
                PolarSlice::BridgeGen(m) => SignedSlice::NegBridgeGen(m),
                PolarSlice::Wrapped { pre, core, post } => SignedSlice::Wrapped { pre: inv_ps(post), core: -core, post: inv_ps(pre) },
                PolarSlice::Split { pre, left, mid, right, post } => SignedSlice::Split {
                    pre: inv_ps(post), left: -right, mid: inv_ps(mid), right: -left, post: inv_ps(pre),
                },
                PolarSlice::RawCat(u, v) => SignedSlice::RawCat(-v, -u),
            }
        }
    }

    fn sync_slices(&mut self, words: &[Wire]) {
        while self.slices.len() < words.len() {
            let wid = self.slices.len();
            let sl = match words[wid] {
                Wire::Id => PolarSlice::Pure(0, 0),
                Wire::X => PolarSlice::Pure(1, 0),
                Wire::Raise0(k) => PolarSlice::Pure(0, k as u128),
                Wire::Bridge(m) => match self.signed_slice(m) {
                    SignedSlice::Pure(p, 0) => match p.checked_add(1) {
                        Some(p1) => PolarSlice::Pure(p1, 0),
                        None => PolarSlice::BridgeGen(m),
                    },
                    SignedSlice::Pure(p, q) => PolarSlice::BridgePure(p, q),
                    _ => PolarSlice::BridgeGen(m),
                },
                Wire::Cat(u, v) => {
                    let su = self.signed_slice(u);
                    let sv = self.signed_slice(v);
                    match (su, sv) {
                        (SignedSlice::Pure(a0, a1), SignedSlice::Pure(b0, b1)) => {
                            match bicyclic_comp((a0, a1), (b0, b1)) {
                                Some((p, q)) => PolarSlice::Pure(p, q),
                                None => PolarSlice::RawCat(u, v),
                            }
                        }
                        (SignedSlice::Pure(a0, a1), other) => match other {
                            SignedSlice::Wrapped { pre, core, post } => match bicyclic_comp((a0, a1), pre) {
                                Some(np) => PolarSlice::Wrapped { pre: np, core, post },
                                None => PolarSlice::RawCat(u, v),
                            },
                            SignedSlice::Split { pre, left, mid, right, post } => match bicyclic_comp((a0, a1), pre) {
                                Some(np) => PolarSlice::Split { pre: np, left, mid, right, post },
                                None => PolarSlice::RawCat(u, v),
                            },
                            _ => PolarSlice::Wrapped { pre: (a0, a1), core: v, post: (0, 0) },
                        },
                        (other, SignedSlice::Pure(b0, b1)) => match other {
                            SignedSlice::Wrapped { pre, core, post } => match bicyclic_comp(post, (b0, b1)) {
                                Some(nq) => PolarSlice::Wrapped { pre, core, post: nq },
                                None => PolarSlice::RawCat(u, v),
                            },
                            SignedSlice::Split { pre, left, mid, right, post } => match bicyclic_comp(post, (b0, b1)) {
                                Some(nq) => PolarSlice::Split { pre, left, mid, right, post: nq },
                                None => PolarSlice::RawCat(u, v),
                            },
                            _ => PolarSlice::Wrapped { pre: (0, 0), core: u, post: (b0, b1) },
                        },
                        (su_o, sv_o) => {
                            let (pre_u, core_u, post_u) = match su_o {
                                SignedSlice::Wrapped { pre, core, post } => (pre, core, post),
                                _ => ((0, 0), u, (0, 0)),
                            };
                            let (pre_v, core_v, post_v) = match sv_o {
                                SignedSlice::Wrapped { pre, core, post } => (pre, core, post),
                                _ => ((0, 0), v, (0, 0)),
                            };
                            match bicyclic_comp(post_u, pre_v) {
                                Some(mid) => PolarSlice::Split { pre: pre_u, left: core_u, mid, right: core_v, post: post_v },
                                None => PolarSlice::RawCat(u, v),
                            }
                        }
                    }
                }
            };
            self.slices.push(sl);
        }
    }

    fn inst_motif_req(&mut self, cl: Clause11, m: u128) -> u32 {
        let qm = self.rs.repeat_rope(cl.motif_q, m);
        let p1 = self.rs.concat(cl.pre_req, qm);
        self.rs.concat(p1, cl.suf_req)
    }

    fn inst_motif_out(&mut self, cl: Clause11, m: u128) -> u32 {
        if !cl.out_some { return 0; }
        let qm = self.rs.repeat_rope(cl.motif_out, m);
        let p1 = self.rs.concat(cl.pre_out, qm);
        let base = self.rs.concat(p1, cl.suf_out);
        if cl.tail_r != 0 && cl.tail_idx != 0 {
            let exp = self.motif_tails[(cl.tail_idx - 1) as usize][(m - cl.m_lo) as usize];
            if exp > 0 {
                let tr = self.rs.repeat_rope(cl.tail_r, exp);
                return self.rs.concat(base, tr);
            }
        }
        base
    }

    fn find_matching_m(&mut self, cl: Clause11, x: u32) -> Option<u128> {
        let pre_len = self.rs.len(cl.pre_req);
        let q_len = self.rs.len(cl.motif_q);
        let suf_len = self.rs.len(cl.suf_req);
        let x_len = self.rs.len(x);
        if q_len == 0 { return None; }
        let min_q = cl.m_lo.checked_mul(q_len)?;
        let min_tot = pre_len.checked_add(min_q)?.checked_add(suf_len)?;
        if x_len < min_tot { return None; }
        if pre_len > 0 && !self.rs.is_prefix(x, cl.pre_req) { return None; }
        if self.rs.aborted { return None; }
        let x1 = if pre_len > 0 { self.rs.suffix(x, pre_len) } else { x };
        let x1_len = x_len - pre_len;
        if cl.m_lo > 0 {
            let q_lo = self.rs.repeat_rope(cl.motif_q, cl.m_lo);
            if self.rs.aborted || !self.rs.is_prefix(x1, q_lo) { return None; }
        }
        let max_fit = cl.m_hi.min((x1_len - suf_len) / q_len);
        if max_fit < cl.m_lo { return None; }

        let mut lo = cl.m_lo;
        let mut hi = max_fit;
        while lo < hi && !self.rs.aborted {
            let mid = lo + (hi - lo + 1) / 2;
            let q_mid = self.rs.repeat_rope(cl.motif_q, mid);
            if self.rs.aborted { return None; }
            if self.rs.is_prefix(x1, q_mid) {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        let k_max = lo;
        let max_back = if suf_len > 0 { suf_len / q_len + 1 } else { 0 };
        for back in 0..=max_back {
            if self.rs.aborted || k_max < back { break; }
            let m = k_max - back;
            if m < cl.m_lo { break; }
            let off = m * q_len;
            if suf_len > 0 && !self.rs.exact_eq_sub(x1, off, cl.suf_req, 0, suf_len) {
                continue;
            }
            if self.rs.aborted { return None; }
            let rem_off = off + suf_len;
            if cl.need_eof {
                if rem_off == x1_len { return Some(m); }
                continue;
            }
            if cl.ub_rem > 0 {
                if self.rs.leading_bit_run(x1, rem_off, 0, cl.ub_rem) >= cl.ub_rem {
                    continue;
                }
            }
            if self.rs.aborted { return None; }
            return Some(m);
        }
        None
    }

    fn try_extend_motif(&mut self, mc: &mut Clause11, plain: Clause11) -> bool {
        if plain.need_eof != mc.need_eof || plain.ub_rem != mc.ub_rem || plain.out_some != mc.out_some { return false; }
        if plain.out_some && plain.out_is_eof != mc.out_is_eof { return false; }
        let req_len = self.rs.len(plain.pre_req);
        let out_len = if plain.out_some { self.rs.len(plain.pre_out) } else { 0 };
        let pre_r_len = self.rs.len(mc.pre_req);
        let q_r_len = self.rs.len(mc.motif_q);
        let suf_r_len = self.rs.len(mc.suf_req);
        let pre_o_len = if mc.out_some { self.rs.len(mc.pre_out) } else { 0 };
        let q_o_len = if mc.out_some { self.rs.len(mc.motif_out) } else { 0 };
        let suf_o_len = if mc.out_some { self.rs.len(mc.suf_out) } else { 0 };

        let mut cands = [0u128; 2];
        let mut nc = 0usize;
        if let Some(hi1) = mc.m_hi.checked_add(1) { cands[nc] = hi1; nc += 1; }
        if mc.m_lo >= 1 { cands[nc] = mc.m_lo - 1; nc += 1; }

        for ci in 0..nc {
            let m_c = cands[ci];
            let Some(mq_r) = m_c.checked_mul(q_r_len) else { continue; };
            let Some(exp_r_len) = pre_r_len.checked_add(mq_r).and_then(|v| v.checked_add(suf_r_len)) else { continue; };
            if req_len != exp_r_len { continue; }
            let inst_r = self.inst_motif_req(*mc, m_c);
            if self.rs.aborted || !self.rs.eq_rope(plain.pre_req, inst_r) { continue; }
            if plain.out_some {
                let Some(mq_o) = m_c.checked_mul(q_o_len) else { continue; };
                let Some(base_o_len) = pre_o_len.checked_add(mq_o).and_then(|v| v.checked_add(suf_o_len)) else { continue; };
                if mc.tail_r == 0 {
                    if out_len != base_o_len { continue; }
                    let qm = self.rs.repeat_rope(mc.motif_out, m_c);
                    let p1 = self.rs.concat(mc.pre_out, qm);
                    let base_o = self.rs.concat(p1, mc.suf_out);
                    if self.rs.aborted || !self.rs.eq_rope(plain.pre_out, base_o) { continue; }
                } else {
                    if out_len < base_o_len { continue; }
                    let rem_len = out_len - base_o_len;
                    let tr_len = self.rs.len(mc.tail_r);
                    if tr_len == 0 || rem_len % tr_len != 0 { continue; }
                    let exp_c = rem_len / tr_len;
                    let qm = self.rs.repeat_rope(mc.motif_out, m_c);
                    let p1 = self.rs.concat(mc.pre_out, qm);
                    let base_o = self.rs.concat(p1, mc.suf_out);
                    let full_o = if exp_c > 0 {
                        let tr = self.rs.repeat_rope(mc.tail_r, exp_c);
                        self.rs.concat(base_o, tr)
                    } else { base_o };
                    if self.rs.aborted || !self.rs.eq_rope(plain.pre_out, full_o) { continue; }
                    let tvec = &mut self.motif_tails[(mc.tail_idx - 1) as usize];
                    if m_c > mc.m_hi { tvec.push(exp_c); } else { tvec.insert(0, exp_c); }
                }
            }
            if m_c > mc.m_hi { mc.m_hi = m_c; } else { mc.m_lo = m_c; }
            self.motif_merges += 1;
            return true;
        }
        false
    }

    fn try_form_motif(&mut self, mut c1: Clause11, mut c2: Clause11) -> Option<Clause11> {
        if c1.is_motif() || c2.is_motif() { return None; }
        if c1.need_eof || c2.need_eof || c1.ub_rem != c2.ub_rem || c1.out_some != c2.out_some { return None; }
        if c1.out_some && (c1.out_is_eof || c2.out_is_eof) { return None; }
        let mut r1 = c1.pre_req; let mut r2 = c2.pre_req;
        let mut o1 = c1.pre_out; let mut o2 = c2.pre_out;
        let mut lr1 = self.rs.len(r1); let mut lr2 = self.rs.len(r2);
        if lr1 == lr2 { return None; }
        if lr1 > lr2 {
            std::mem::swap(&mut c1, &mut c2);
            std::mem::swap(&mut r1, &mut r2);
            std::mem::swap(&mut o1, &mut o2);
            std::mem::swap(&mut lr1, &mut lr2);
        }
        let p_req = lr2 - lr1;
        if p_req == 0 || lr1 < p_req { return None; }
        let lcp_r = self.rs.exact_lcp(r1, r2);
        if self.rs.aborted || lcp_r < p_req { return None; }
        let pos_a0 = lcp_r - p_req;
        let suf_r_len = lr1 - lcp_r;
        if !self.rs.exact_eq_sub(r2, lcp_r, r1, pos_a0, p_req) { return None; }
        if suf_r_len > 0 && !self.rs.exact_eq_sub(r2, lcp_r + p_req, r1, lcp_r, suf_r_len) { return None; }
        if self.rs.aborted { return None; }

        // Underflow (`out_some = false`) motif
        if !c1.out_some {
            let mut pos_a = pos_a0;
            let mut m_lo = 1u128; let mut m_hi = 2u128;
            while pos_a >= p_req && !self.rs.aborted && self.rs.exact_eq_sub(r1, pos_a - p_req, r1, pos_a0, p_req) {
                pos_a -= p_req; m_lo += 1; m_hi += 1;
            }
            let pre_req = self.rs.prefix(r1, pos_a);
            let motif_q = self.rs.slice_rope(r1, pos_a0, p_req);
            let suf_req = self.rs.suffix(r1, lcp_r);
            if self.rs.aborted || (suf_req == 0 && self.rs.is_all_zeros(motif_q)) { return None; }
            self.motif_clauses_created += 1;
            self.motif_merges += 1;
            return Some(Clause11 {
                uid: c1.uid, pre_req, motif_q, m_lo, m_hi, suf_req,
                ub_rem: c1.ub_rem, need_eof: false, out_some: false,
                pre_out: 0, motif_out: 0, suf_out: 0, tail_r: 0, tail_idx: 0, out_is_eof: false,
            });
        }

        // Mode A: Linear `Q_out^m` (allowing `m_out = 0` offset + simultaneous left-shift!)
        let lo1 = self.rs.len(o1);
        let lo2 = self.rs.len(o2);
        if lo2 > lo1 {
            let p_out = lo2 - lo1;
            let lcp_o = self.rs.exact_lcp(o1, o2);
            let suf_o_len = lo1 - lcp_o;
            if !self.rs.aborted && (suf_o_len == 0 || self.rs.exact_eq_sub(o2, lcp_o + p_out, o1, lcp_o, suf_o_len)) {
                let mut pos_a = lcp_r;
                let mut pos_b = lcp_o;
                let mut m_lo = 0u128;
                let mut m_hi = 1u128;
                let q_out_ref = self.rs.slice_rope(o2, lcp_o, p_out);
                while pos_a >= p_req && pos_b >= p_out && !self.rs.aborted
                    && self.rs.exact_eq_sub(r1, pos_a - p_req, r1, pos_a0, p_req)
                    && self.rs.exact_eq_sub(o1, pos_b - p_out, q_out_ref, 0, p_out)
                {
                    pos_a -= p_req; pos_b -= p_out; m_lo += 1; m_hi += 1;
                }
                let pre_req = self.rs.prefix(r1, pos_a);
                let motif_q = self.rs.slice_rope(r1, pos_a0, p_req);
                let suf_req = self.rs.suffix(r1, lcp_r);
                let pre_out = self.rs.prefix(o1, pos_b);
                let suf_out = self.rs.suffix(o1, lcp_o);
                if !self.rs.aborted && !(suf_req == 0 && self.rs.is_all_zeros(motif_q) && suf_out == 0 && self.rs.is_all_zeros(q_out_ref)) {
                    self.motif_clauses_created += 1;
                    self.motif_merges += 1;
                    return Some(Clause11 {
                        uid: c1.uid, pre_req, motif_q, m_lo, m_hi, suf_req,
                        ub_rem: c1.ub_rem, need_eof: false, out_some: true,
                        pre_out, motif_out: q_out_ref, suf_out,
                        tail_r: 0, tail_idx: 0, out_is_eof: false,
                    });
                }
            }
        }

        // Mode B: Periodic Exponential / Geometric Tail `out(m) = B . Q^m . S . R^{e(m)}`!
        let mut pos_a = pos_a0;
        let mut m_lo = 1u128; let mut m_hi = 2u128;
        while pos_a >= p_req && !self.rs.aborted && self.rs.exact_eq_sub(r1, pos_a - p_req, r1, pos_a0, p_req) {
            pos_a -= p_req; m_lo += 1; m_hi += 1;
        }
        let motif_q = self.rs.slice_rope(r1, pos_a0, p_req);
        let suf_req = self.rs.suffix(r1, lcp_r);
        let lcp_o = self.rs.exact_lcp(o1, o2);
        if self.rs.aborted { return None; }
        let mq_lo = m_lo.checked_mul(p_req)?;
        let mq_hi = m_hi.checked_mul(p_req)?;
        if lcp_o < mq_lo { return None; }
        let pos_b = lcp_o - mq_lo;
        let base1_end = pos_b.checked_add(mq_lo)?.checked_add(suf_r_len)?;
        let base2_end = pos_b.checked_add(mq_hi)?.checked_add(suf_r_len)?;
        if lo1 < base1_end || lo2 < base2_end { return None; }
        let qm_lo = self.rs.repeat_rope(motif_q, m_lo);
        let qm_hi = self.rs.repeat_rope(motif_q, m_hi);
        if self.rs.aborted { return None; }
        if !self.rs.exact_eq_sub(o1, pos_b, qm_lo, 0, mq_lo) { return None; }
        if !self.rs.exact_eq_sub(o2, pos_b, qm_hi, 0, mq_hi) { return None; }
        if suf_r_len > 0 {
            if !self.rs.exact_eq_sub(o1, pos_b + mq_lo, suf_req, 0, suf_r_len) { return None; }
            if !self.rs.exact_eq_sub(o2, pos_b + mq_hi, suf_req, 0, suf_r_len) { return None; }
        }
        let t1_len = lo1 - base1_end;
        let t2_len = lo2 - base2_end;
        if t1_len == 0 || t2_len == 0 { return None; }
        let g = gcd_u128(t1_len, t2_len);
        if g == 0 || g > 64 { return None; }
        let tail_r = self.rs.slice_rope(o2, base2_end, g);
        let e1 = t1_len / g;
        let e2 = t2_len / g;
        let rep2 = self.rs.repeat_rope(tail_r, e2);
        let rep1 = self.rs.repeat_rope(tail_r, e1);
        if self.rs.aborted { return None; }
        if !self.rs.exact_eq_sub(o2, base2_end, rep2, 0, t2_len) { return None; }
        if !self.rs.exact_eq_sub(o1, base1_end, rep1, 0, t1_len) { return None; }
        let pre_req = self.rs.prefix(r1, pos_a);
        let pre_out = self.rs.prefix(o1, pos_b);
        if self.rs.aborted { return None; }
        self.motif_tails.push(vec![e1, e2]);
        let tail_idx = self.motif_tails.len() as u32;
        self.motif_clauses_created += 1;
        self.motif_merges += 1;
        Some(Clause11 {
            uid: c1.uid, pre_req, motif_q, m_lo, m_hi, suf_req,
            ub_rem: c1.ub_rem, need_eof: false, out_some: true,
            pre_out, motif_out: motif_q, suf_out: suf_req,
            tail_r, tail_idx, out_is_eof: false,
        })
    }

    fn insert_coalesced(&mut self, w: i32, mut cl: Clause11) -> (Clause11, i32) {
        if !self.caches.contains_key(&w) {
            let mut wc = WordCache::new();
            wc.clauses.push(cl);
            self.total_clauses += 1;
            if 1 > self.peak_clauses_per_word { self.peak_clauses_per_word = 1; }
            if cl.out_some && 1 > self.peak_some_true_per_word { self.peak_some_true_per_word = 1; }
            self.caches.insert(w, wc);
            return (cl, 1);
        }

        let mut wc = self.caches.remove(&w).unwrap();
        let before_n = wc.clauses.len() as i32;

        // Pass 1: Upgrade 1B (`0^k` interval coalescing & EOF subsumption) on ordinary clauses
        if !cl.need_eof && (!cl.out_some || !cl.out_is_eof) && !self.rs.aborted {
            let tz = self.rs.trailing_zeros(cl.pre_req);
            let base_len = self.rs.len(cl.pre_req) - tz;
            let base_p = if tz > 0 { self.rs.prefix(cl.pre_req, base_len) } else { cl.pre_req };
            let mut a1 = tz;
            let mut hi1: Option<u128> = if cl.ub_rem == 0 { None } else { a1.checked_add(cl.ub_rem) };
            let mut out_r = cl.pre_out;
            let out_some = cl.out_some;

            let mut merged_any = true;
            while merged_any && !self.rs.aborted {
                merged_any = false;
                for idx in 0..wc.clauses.len() {
                    let old = wc.clauses[idx];
                    if old.is_motif() || old.need_eof || old.out_some != out_some || (out_some && old.out_is_eof) { continue; }
                    let o_tz = self.rs.trailing_zeros(old.pre_req);
                    let o_blen = self.rs.len(old.pre_req) - o_tz;
                    if o_blen != base_len { continue; }
                    let o_base = if o_tz > 0 { self.rs.prefix(old.pre_req, o_blen) } else { old.pre_req };
                    if self.rs.aborted || !self.rs.eq_rope(base_p, o_base) { continue; }
                    let a2 = o_tz;
                    let hi2: Option<u128> = if old.ub_rem == 0 { None } else { a2.checked_add(old.ub_rem) };
                    if let Some(h1) = hi1 { if a2 > h1 { continue; } }
                    if let Some(h2) = hi2 { if a1 > h2 { continue; } }

                    if !out_some {
                        a1 = a1.min(a2);
                        hi1 = match (hi1, hi2) { (Some(x), Some(y)) => Some(x.max(y)), _ => None };
                        cl.uid = old.uid;
                        wc.clauses.remove(idx);
                        self.total_clauses -= 1;
                        self.interval_merges += 1;
                        merged_any = true;
                        break;
                    } else {
                        let (lo_a, lo_out, hi_a, hi_out) = if a1 <= a2 { (a1, out_r, a2, old.pre_out) } else { (a2, old.pre_out, a1, out_r) };
                        let diff = hi_a - lo_a;
                        let lo_len = self.rs.len(lo_out);
                        let hi_len = self.rs.len(hi_out);
                        if hi_len == lo_len.saturating_add(diff)
                            && self.rs.trailing_zeros(hi_out) >= diff
                            && self.rs.exact_eq_sub(hi_out, 0, lo_out, 0, lo_len)
                        {
                            a1 = lo_a;
                            hi1 = match (hi1, hi2) { (Some(x), Some(y)) => Some(x.max(y)), _ => None };
                            out_r = lo_out;
                            cl.uid = old.uid;
                            wc.clauses.remove(idx);
                            self.total_clauses -= 1;
                            self.interval_merges += 1;
                            merged_any = true;
                            break;
                        }
                    }
                }
            }

            if !self.rs.aborted {
                cl.pre_req = if a1 > 0 {
                    let z = self.rs.mk_run(0, a1);
                    self.rs.concat(base_p, z)
                } else { base_p };
                cl.ub_rem = match hi1 { None => 0, Some(h) => h - a1 };
                cl.pre_out = out_r;

                if !out_some {
                    let mut i = 0;
                    while i < wc.clauses.len() && !self.rs.aborted {
                        let old = wc.clauses[i];
                        if !old.is_motif() && old.need_eof && !old.out_some {
                            let o_tz = self.rs.trailing_zeros(old.pre_req);
                            let o_blen = self.rs.len(old.pre_req) - o_tz;
                            if o_blen == base_len {
                                let o_base = if o_tz > 0 { self.rs.prefix(old.pre_req, o_blen) } else { old.pre_req };
                                if !self.rs.aborted && self.rs.eq_rope(base_p, o_base)
                                    && o_tz >= a1 && hi1.map_or(true, |h| o_tz < h)
                                {
                                    wc.clauses.remove(i);
                                    self.total_clauses -= 1;
                                    self.interval_merges += 1;
                                    continue;
                                }
                            }
                        }
                        i += 1;
                    }
                }
            }
        }

        // Pass 2: Upgrade 4 — Plandowski Periodic `Q^m`-Motif Coalescing!
        let mut installed_motif: Option<Clause11> = None;
        if self.enable_motif && !cl.need_eof && (!cl.out_some || !cl.out_is_eof) && !self.rs.aborted {
            // 2A: Extend existing MotifClause
            let mut hit_idx: Option<usize> = None;
            for idx in 0..wc.clauses.len() {
                if wc.clauses[idx].is_motif() {
                    let mut mc = wc.clauses[idx];
                    if self.try_extend_motif(&mut mc, cl) {
                        wc.clauses[idx] = mc;
                        hit_idx = Some(idx);
                        break;
                    }
                }
            }
            if let Some(mut m_idx) = hit_idx {
                let mut absorbed = true;
                while absorbed && !self.rs.aborted {
                    absorbed = false;
                    let mut mc = wc.clauses[m_idx];
                    for j in 0..wc.clauses.len() {
                        if j == m_idx || wc.clauses[j].is_motif() { continue; }
                        let other = wc.clauses[j];
                        if self.try_extend_motif(&mut mc, other) {
                            wc.clauses[m_idx] = mc;
                            wc.clauses.remove(j);
                            if j < m_idx { m_idx -= 1; }
                            self.total_clauses -= 1;
                            absorbed = true;
                            break;
                        }
                    }
                }
                installed_motif = Some(wc.clauses[m_idx]);
            } else {
                // 2B: Form new MotifClause with an existing ordinary clause
                let mut formed_idx: Option<usize> = None;
                for idx in 0..wc.clauses.len() {
                    if wc.clauses[idx].is_motif() { continue; }
                    let old = wc.clauses[idx];
                    if let Some(mc) = self.try_form_motif(old, cl) {
                        wc.clauses[idx] = mc;
                        formed_idx = Some(idx);
                        break;
                    }
                    if self.rs.aborted { break; }
                }
                if let Some(mut m_idx) = formed_idx {
                    let mut absorbed = true;
                    while absorbed && !self.rs.aborted {
                        absorbed = false;
                        let mut mc = wc.clauses[m_idx];
                        for j in 0..wc.clauses.len() {
                            if j == m_idx || wc.clauses[j].is_motif() { continue; }
                            let other = wc.clauses[j];
                            if self.try_extend_motif(&mut mc, other) {
                                wc.clauses[m_idx] = mc;
                                wc.clauses.remove(j);
                                if j < m_idx { m_idx -= 1; }
                                self.total_clauses -= 1;
                                absorbed = true;
                                break;
                            }
                        }
                    }
                    installed_motif = Some(wc.clauses[m_idx]);
                }
            }
        }

        let res_cl = if let Some(mc) = installed_motif {
            mc
        } else {
            wc.clauses.push(cl);
            self.total_clauses += 1;
            cl
        };

        wc.rebuild_buckets(&self.rs);
        let n = wc.clauses.len();
        let st = wc.count_some_true();
        if n > self.peak_clauses_per_word { self.peak_clauses_per_word = n; }
        if st > self.peak_some_true_per_word { self.peak_some_true_per_word = st; }
        let net_delta = (n as i32) - before_n;
        self.caches.insert(w, wc);
        (res_cl, net_delta)
    }

    fn match_clause_concrete(&mut self, cl: Clause11, x: u32) -> (bool, Option<u32>) {
        if cl.is_motif() {
            let Some(m) = self.find_matching_m(cl, x) else { return (false, None); };
            if self.rs.aborted { return (false, None); }
            if !cl.out_some { return (true, None); }
            let out_r = self.inst_motif_out(cl, m);
            if self.rs.aborted { return (false, None); }
            if cl.out_is_eof { return (true, Some(out_r)); }
            let used = self.rs.len(cl.pre_req) + m * self.rs.len(cl.motif_q) + self.rs.len(cl.suf_req);
            let rem = if used > 0 { self.rs.suffix(x, used) } else { x };
            return (true, Some(self.rs.concat(out_r, rem)));
        }
        if cl.need_eof {
            if !self.rs.eq_rope(x, cl.pre_req) { return (false, None); }
            return (true, if cl.out_some { Some(cl.pre_out) } else { None });
        }
        if !self.rs.is_prefix(x, cl.pre_req) { return (false, None); }
        let rem = if cl.pre_req != 0 {
            let rl = self.rs.len(cl.pre_req);
            self.rs.suffix(x, rl)
        } else { x };
        if self.rs.aborted { return (false, None); }
        if cl.ub_rem > 0 && self.rs.leading_zeros(rem) >= cl.ub_rem { return (false, None); }
        if !cl.out_some { return (true, None); }
        let out = if cl.out_is_eof { cl.pre_out } else { self.rs.concat(cl.pre_out, rem) };
        (true, Some(out))
    }

    fn match_plain_sym(
        &mut self, req_rope: u32, ub_rem: u128, need_eof: bool,
        out_some: bool, out_rope: u32, out_is_eof: bool,
        frag: (u32, bool), cursor: &mut RopeCursorPlus,
    ) -> (bool, Option<(u32, bool)>) {
        let snap = *cursor;
        let (f_rope, f_eof) = frag;
        let r_len = self.rs.len(req_rope);
        let f_len = self.rs.len(f_rope);
        let (cur_rope, cur_eof) = if f_len >= r_len {
            if !self.rs.is_prefix(f_rope, req_rope) { return (false, None); }
            let cr = if r_len > 0 { self.rs.suffix(f_rope, r_len) } else { f_rope };
            (cr, f_eof)
        } else {
            if f_eof { return (false, None); }
            if f_len > 0 && !self.rs.is_prefix(req_rope, f_rope) { return (false, None); }
            let need = if f_len > 0 { self.rs.suffix(req_rope, f_len) } else { req_rope };
            if self.rs.aborted || !cursor.demand_prefix(&mut self.rs, need, false) {
                *cursor = snap;
                return (false, None);
            }
            (0, false)
        };
        if self.rs.aborted { *cursor = snap; return (false, None); }

        if need_eof {
            if cur_rope != 0 { *cursor = snap; return (false, None); }
            if !cur_eof && !cursor.demand_eof(&self.rs) { *cursor = snap; return (false, None); }
            return (true, if out_some { Some((out_rope, out_is_eof)) } else { None });
        }

        if ub_rem > 0 {
            let lz_f = self.rs.leading_zeros(cur_rope);
            if lz_f >= ub_rem { *cursor = snap; return (false, None); }
            if !cur_eof && self.rs.is_all_zeros(cur_rope) {
                if !cursor.demand_zeros_lt(&self.rs, ub_rem - lz_f) {
                    *cursor = snap;
                    return (false, None);
                }
            }
        }

        if !out_some { return (true, None); }
        if out_is_eof { return (true, Some((out_rope, true))); }
        let out_r = self.rs.concat(out_rope, cur_rope);
        (true, Some((out_r, cur_eof)))
    }

    fn match_clause_sym(&mut self, cl: Clause11, frag: (u32, bool), cursor: &mut RopeCursorPlus) -> (bool, Option<(u32, bool)>) {
        if cl.is_motif() {
            let conc_x = if frag.1 { frag.0 } else { self.rs.concat(frag.0, cursor.rem_x) };
            if self.rs.aborted { return (false, None); }
            let Some(m) = self.find_matching_m(cl, conc_x) else { return (false, None); };
            if self.rs.aborted { return (false, None); }
            let req_m = self.inst_motif_req(cl, m);
            let out_m = self.inst_motif_out(cl, m);
            if self.rs.aborted { return (false, None); }
            return self.match_plain_sym(req_m, cl.ub_rem, cl.need_eof, cl.out_some, out_m, cl.out_is_eof, frag, cursor);
        }
        self.match_plain_sym(cl.pre_req, cl.ub_rem, cl.need_eof, cl.out_some, cl.pre_out, cl.out_is_eof, frag, cursor)
    }

    fn consume_zeros_sym(&mut self, frag: (u32, bool), k: u128, cursor: &mut RopeCursorPlus) -> Option<(u32, bool)> {
        if k == 0 { return Some(frag); }
        let (f_rope, f_eof) = frag;
        let lz = self.rs.leading_zeros(f_rope);
        if lz >= k { return Some((self.rs.suffix(f_rope, k), f_eof)); }
        if f_eof || !self.rs.is_all_zeros(f_rope) { return None; }
        if cursor.demand_zeros_ge(&mut self.rs, k - lz) { Some((0, false)) } else { None }
    }

    #[inline]
    fn apply_pure_shift_sym(&mut self, p: u128, q: u128, mut frag: (u32, bool), cursor: &mut RopeCursorPlus) -> Option<(u32, bool)> {
        if p > 0 {
            frag = self.consume_zeros_sym(frag, p, cursor)?;
            if self.rs.aborted { return None; }
        }
        if q > 0 {
            let z = self.rs.mk_run(0, q);
            frag = (self.rs.concat(z, frag.0), frag.1);
            if self.rs.aborted { return None; }
        }
        Some(frag)
    }

    #[inline]
    fn apply_pure_shift_concrete(&mut self, p: u128, q: u128, mut x: u32) -> Option<u32> {
        if p > 0 {
            if self.rs.leading_zeros(x) < p { return None; }
            x = self.rs.suffix(x, p);
            if self.rs.aborted { return None; }
        }
        if q > 0 {
            let z = self.rs.mk_run(0, q);
            x = self.rs.concat(z, x);
            if self.rs.aborted { return None; }
        }
        Some(x)
    }

    fn apply_bridge_pure_sym(&mut self, is_pos: bool, p: u128, q: u128, frag: (u32, bool), cursor: &mut RopeCursorPlus) -> Option<(u32, bool)> {
        self.polarized_slice_hits += 1;
        if !is_pos {
            let (f_rope, f_eof) = frag;
            let lz = self.rs.leading_zeros(f_rope);
            if lz >= q {
                cursor.commit(&self.rs);
                let rest = self.rs.suffix(f_rope, q);
                let z = self.rs.mk_run(0, p + 1);
                return Some((self.rs.concat(z, rest), f_eof));
            }
            if f_eof || !self.rs.is_all_zeros(f_rope) {
                cursor.commit(&self.rs);
                let one = self.rs.mk_run(1, 1);
                return Some((self.rs.concat(one, f_rope), f_eof));
            }
            if cursor.demand_zeros_ge(&mut self.rs, q - lz) {
                cursor.commit(&self.rs);
                let z = self.rs.mk_run(0, p + 1);
                return Some((z, false));
            }
            cursor.commit(&self.rs);
            let one = self.rs.mk_run(1, 1);
            return Some((self.rs.concat(one, f_rope), false));
        }

        let (sym, rest_f) = self.peek_one_sym(frag, cursor);
        cursor.commit(&self.rs);
        if self.rs.aborted || sym == 2 { return None; }
        if sym == 0 { return self.apply_pure_shift_sym(p, q, rest_f, cursor); }
        let (r_rope, r_eof) = rest_f;
        let lz = self.rs.leading_zeros(r_rope);
        if lz >= q { return None; }
        if r_eof || !self.rs.is_all_zeros(r_rope) { return Some(rest_f); }
        if cursor.demand_zeros_lt(&self.rs, q - lz) { return Some(rest_f); }
        let ok = cursor.demand_zeros_ge(&mut self.rs, q - lz);
        debug_assert!(ok || self.rs.aborted);
        cursor.commit(&self.rs);
        None
    }

    fn apply_bridge_pure_concrete(&mut self, is_pos: bool, p: u128, q: u128, x: u32) -> Option<u32> {
        self.polarized_slice_hits += 1;
        if !is_pos {
            if self.rs.leading_zeros(x) >= q {
                let rest = self.rs.suffix(x, q);
                let z = self.rs.mk_run(0, p + 1);
                return Some(self.rs.concat(z, rest));
            }
            let one = self.rs.mk_run(1, 1);
            return Some(self.rs.concat(one, x));
        }
        if x == 0 { return None; }
        let b = self.rs.first_sym(x);
        let rest = self.rs.suffix(x, 1);
        if self.rs.aborted { return None; }
        if b == 0 { return self.apply_pure_shift_concrete(p, q, rest); }
        if self.rs.leading_zeros(rest) < q { Some(rest) } else { None }
    }

    fn peek_one_sym(&mut self, frag: (u32, bool), cursor: &mut RopeCursorPlus) -> (u8, (u32, bool)) {
        let (f_rope, f_eof) = frag;
        if f_rope != 0 {
            let b = self.rs.first_sym(f_rope);
            return (b, (self.rs.suffix(f_rope, 1), f_eof));
        }
        if f_eof { return (2, (0, true)); }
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
                if !self.rs.bump(1) { return Some(None); }
                let cl = self.caches[&w].clauses[idx];
                let (ok, res) = self.match_clause_concrete(cl, x);
                if self.rs.aborted { return Some(None); }
                if ok {
                    self.cache_hits += 1;
                    self.qm.record_hit(w, cl.uid, cl.out_some);
                    return Some(res);
                }
            }
            return None;
        }
        let bucket_id = if x == 0 { 2u8 } else { self.rs.first_sym(x) };
        let b_len = {
            let wc = &self.caches[&w];
            match bucket_id { 0 => wc.idx_bit0.len(), 1 => wc.idx_bit1.len(), _ => wc.idx_eof.len() }
        };
        for bi in 0..b_len {
            if !self.rs.bump(1) { return Some(None); }
            let cl = {
                let wc = &self.caches[&w];
                let idx = match bucket_id { 0 => wc.idx_bit0[bi], 1 => wc.idx_bit1[bi], _ => wc.idx_eof[bi] };
                wc.clauses[idx]
            };
            let (ok, res) = self.match_clause_concrete(cl, x);
            if self.rs.aborted { return Some(None); }
            if ok {
                self.cache_hits += 1;
                self.qm.record_hit(w, cl.uid, cl.out_some);
                return Some(res);
            }
        }
        let any_len = self.caches[&w].idx_any.len();
        for ai in 0..any_len {
            if !self.rs.bump(1) { return Some(None); }
            let cl = { let wc = &self.caches[&w]; wc.clauses[wc.idx_any[ai]] };
            let (ok, res) = self.match_clause_concrete(cl, x);
            if self.rs.aborted { return Some(None); }
            if ok {
                self.cache_hits += 1;
                self.qm.record_hit(w, cl.uid, cl.out_some);
                return Some(res);
            }
        }
        None
    }

    fn try_lookup_sym(&mut self, w: i32, frag: (u32, bool), cursor: &mut RopeCursorPlus) -> Option<Option<(u32, bool)>> {
        let (indexed, n_cl) = match self.caches.get(&w) {
            None => return None,
            Some(wc) => (wc.indexed, wc.clauses.len()),
        };
        if !indexed {
            for idx in 0..n_cl {
                if !self.rs.bump(1) { return Some(None); }
                let cl = self.caches[&w].clauses[idx];
                let (ok, res) = self.match_clause_sym(cl, frag, cursor);
                if self.rs.aborted { return Some(None); }
                if ok {
                    self.cache_hits += 1;
                    self.qm.record_hit(w, cl.uid, cl.out_some);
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
            match bucket_id { 0 => wc.idx_bit0.len(), 1 => wc.idx_bit1.len(), _ => wc.idx_eof.len() }
        };
        for bi in 0..b_len {
            if !self.rs.bump(1) { return Some(None); }
            let cl = {
                let wc = &self.caches[&w];
                let idx = match bucket_id { 0 => wc.idx_bit0[bi], 1 => wc.idx_bit1[bi], _ => wc.idx_eof[bi] };
                wc.clauses[idx]
            };
            let (ok, res) = self.match_clause_sym(cl, frag, cursor);
            if self.rs.aborted { return Some(None); }
            if ok {
                self.cache_hits += 1;
                self.qm.record_hit(w, cl.uid, cl.out_some);
                return Some(res);
            }
        }
        let any_len = self.caches[&w].idx_any.len();
        for ai in 0..any_len {
            if !self.rs.bump(1) { return Some(None); }
            let cl = { let wc = &self.caches[&w]; wc.clauses[wc.idx_any[ai]] };
            let (ok, res) = self.match_clause_sym(cl, frag, cursor);
            if self.rs.aborted { return Some(None); }
            if ok {
                self.cache_hits += 1;
                self.qm.record_hit(w, cl.uid, cl.out_some);
                return Some(res);
            }
        }
        None
    }

    fn trace_and_install(&mut self, w: i32, x: u32, depth: u32) -> (Option<(u32, bool)>, u32, Clause11) {
        let dummy = Clause11::new_plain(0, 0, 0, false, false, 0, false);
        if depth > 16_384 { self.rs.aborted = true; return (None, x, dummy); }
        let mut cursor = RopeCursorPlus::new(x);
        let out_frag = self.eval_with_cursor(w, Some((0, false)), &mut cursor, depth + 1);
        if self.rs.aborted { return (None, x, dummy); }
        let uid = self.alloc_uid();
        let cl = match out_frag {
            None => {
                let mut req_r = cursor.req_rope;
                let mut ub_r = cursor.ub_rem;
                if !cursor.need_eof && ub_r > 0 {
                    let r_len = self.rs.len(req_r);
                    if r_len > cursor.commit_len {
                        let m = r_len - cursor.commit_len;
                        if let Some(new_ub) = ub_r.checked_add(m) {
                            req_r = self.rs.prefix(req_r, cursor.commit_len);
                            ub_r = new_ub;
                            self.underflow_coalesced_traces += 1;
                        }
                    }
                }
                Clause11::new_plain(uid, req_r, ub_r, cursor.need_eof, false, 0, false)
            }
            Some((or, oe)) => Clause11::new_plain(uid, cursor.req_rope, cursor.ub_rem, cursor.need_eof, true, or, oe),
        };
        if self.rs.aborted { return (None, x, dummy); }
        let (installed, net_delta) = self.insert_coalesced(w, cl);
        if !self.rs.aborted {
            self.qm.record_trace(w, out_frag.is_some(), net_delta, installed.uid);
        }
        (out_frag, cursor.rem_x, installed)
    }

    fn eval_with_cursor(&mut self, w: i32, frag: Option<(u32, bool)>, cursor: &mut RopeCursorPlus, depth: u32) -> Option<(u32, bool)> {
        let f = frag?;
        if w == 0 { return Some(f); }
        if depth > 16_384 || !self.rs.bump(1) { self.rs.aborted = true; return None; }
        match self.signed_slice(w) {
            SignedSlice::Pure(p, q) => {
                self.polarized_slice_hits += 1;
                self.apply_pure_shift_sym(p, q, f, cursor)
            }
            SignedSlice::PosBridgePure(p, q) => self.apply_bridge_pure_sym(true, p, q, f, cursor),
            SignedSlice::NegBridgePure(p, q) => self.apply_bridge_pure_sym(false, p, q, f, cursor),
            SignedSlice::Wrapped { pre, core, post } => {
                self.polarized_slice_hits += 1;
                let m1 = self.apply_pure_shift_sym(pre.0, pre.1, f, cursor)?;
                let m2 = self.apply_sym(core, Some(m1), cursor, depth + 1)?;
                self.apply_pure_shift_sym(post.0, post.1, m2, cursor)
            }
            SignedSlice::Split { pre, left, mid, right, post } => {
                let c1 = self.apply_pure_shift_sym(pre.0, pre.1, f, cursor)?;
                let c2 = self.apply_sym(left, Some(c1), cursor, depth + 1)?;
                if self.rs.aborted { return None; }
                let c3 = self.apply_pure_shift_sym(mid.0, mid.1, c2, cursor)?;
                let c4 = self.apply_sym(right, Some(c3), cursor, depth + 1)?;
                if self.rs.aborted { return None; }
                self.apply_pure_shift_sym(post.0, post.1, c4, cursor)
            }
            SignedSlice::RawCat(a, b) => {
                let m = self.apply_sym(a, Some(f), cursor, depth + 1)?;
                if self.rs.aborted { return None; }
                self.apply_sym(b, Some(m), cursor, depth + 1)
            }
            SignedSlice::NegBridgeGen(main) => {
                cursor.commit(&self.rs);
                let snap = *cursor;
                let y = self.apply_sym(-main, Some(f), cursor, depth + 1);
                cursor.commit(&self.rs);
                if self.rs.aborted { return None; }
                match y {
                    None => {
                        let (p_rope, p_eof) = cursor.diff_since(&mut self.rs, snap);
                        let orig_r = if f.1 { f.0 } else { self.rs.concat(f.0, p_rope) };
                        let orig_e = if f.1 { true } else { p_eof };
                        let one = self.rs.mk_run(1, 1);
                        Some((self.rs.concat(one, orig_r), orig_e))
                    }
                    Some((yr, ye)) => {
                        let z = self.rs.mk_run(0, 1);
                        Some((self.rs.concat(z, yr), ye))
                    }
                }
            }
            SignedSlice::PosBridgeGen(main) => {
                cursor.commit(&self.rs);
                let (sym, rest_f) = self.peek_one_sym(f, cursor);
                cursor.commit(&self.rs);
                if self.rs.aborted || sym == 2 { return None; }
                if sym == 0 { return self.apply_sym(main, Some(rest_f), cursor, depth + 1); }
                let snap = *cursor;
                let y = self.apply_sym(-main, Some(rest_f), cursor, depth + 1);
                cursor.commit(&self.rs);
                if self.rs.aborted { return None; }
                if y.is_none() {
                    let (p_rope, p_eof) = cursor.diff_since(&mut self.rs, snap);
                    let orig_r = if rest_f.1 { rest_f.0 } else { self.rs.concat(rest_f.0, p_rope) };
                    let orig_e = if rest_f.1 { true } else { p_eof };
                    Some((orig_r, orig_e))
                } else {
                    None
                }
            }
        }
    }

    fn apply_sym(&mut self, w: i32, frag: Option<(u32, bool)>, cursor: &mut RopeCursorPlus, depth: u32) -> Option<(u32, bool)> {
        let f = frag?;
        if w == 0 { return Some(f); }
        if depth > 16_384 { self.rs.aborted = true; return None; }
        match self.signed_slice(w) {
            SignedSlice::Pure(p, q) => {
                if !self.rs.bump(1) { return None; }
                self.polarized_slice_hits += 1;
                return self.apply_pure_shift_sym(p, q, f, cursor);
            }
            SignedSlice::PosBridgePure(p, q) => {
                if !self.rs.bump(1) { return None; }
                return self.apply_bridge_pure_sym(true, p, q, f, cursor);
            }
            SignedSlice::NegBridgePure(p, q) => {
                if !self.rs.bump(1) { return None; }
                return self.apply_bridge_pure_sym(false, p, q, f, cursor);
            }
            SignedSlice::Wrapped { pre, core, post } => {
                if !self.rs.bump(1) { return None; }
                self.polarized_slice_hits += 1;
                let m1 = self.apply_pure_shift_sym(pre.0, pre.1, f, cursor)?;
                let m2 = self.apply_sym(core, Some(m1), cursor, depth + 1)?;
                return self.apply_pure_shift_sym(post.0, post.1, m2, cursor);
            }
            _ => {}
        }

        self.qm.record_visit(w);
        if let Some(hit) = self.try_lookup_sym(w, f, cursor) {
            return hit;
        }
        if self.rs.aborted { return None; }

        let conc_x = if f.1 { f.0 } else { self.rs.concat(f.0, cursor.rem_x) };
        if self.rs.aborted { return None; }
        self.cache_misses += 1;
        let (_, _, installed) = self.trace_and_install(w, conc_x, depth + 1);
        if self.rs.aborted { return None; }
        if !self.rs.bump(1) { return None; }
        let (ok, res) = self.match_clause_sym(installed, f, cursor);
        if self.rs.aborted { return None; }
        debug_assert!(ok, "Highway #11 invariant violation: newly traced/motif-coalesced Clause11 must match!");
        res
    }

    fn eval_word(&mut self, words: &[Wire], w: i32, x: Option<u32>) -> Option<u32> {
        let xv = x?;
        if w == 0 || self.rs.aborted { return if self.rs.aborted { None } else { Some(xv) }; }
        self.sync_slices(words);
        self.eval_word_synced(w, xv, 0)
    }

    fn eval_word_synced(&mut self, w: i32, xv: u32, depth: u32) -> Option<u32> {
        if w == 0 || self.rs.aborted { return if self.rs.aborted { None } else { Some(xv) }; }
        if depth > 16_384 { self.rs.aborted = true; return None; }
        match self.signed_slice(w) {
            SignedSlice::Pure(p, q) => {
                if !self.rs.bump(1) { return None; }
                self.polarized_slice_hits += 1;
                return self.apply_pure_shift_concrete(p, q, xv);
            }
            SignedSlice::PosBridgePure(p, q) => {
                if !self.rs.bump(1) { return None; }
                return self.apply_bridge_pure_concrete(true, p, q, xv);
            }
            SignedSlice::NegBridgePure(p, q) => {
                if !self.rs.bump(1) { return None; }
                return self.apply_bridge_pure_concrete(false, p, q, xv);
            }
            SignedSlice::Wrapped { pre, core, post } => {
                if !self.rs.bump(1) { return None; }
                self.polarized_slice_hits += 1;
                let m1 = self.apply_pure_shift_concrete(pre.0, pre.1, xv)?;
                let m2 = self.eval_word_synced(core, m1, depth + 1)?;
                return self.apply_pure_shift_concrete(post.0, post.1, m2);
            }
            _ => {}
        }

        self.qm.record_visit(w);
        if let Some(hit) = self.try_lookup_concrete(w, xv) {
            return hit;
        }
        if self.rs.aborted { return None; }

        self.cache_misses += 1;
        let (out_frag, rem_x, _) = self.trace_and_install(w, xv, depth + 1);
        if self.rs.aborted { return None; }
        let (or, oe) = out_frag?;
        Some(if oe { or } else { self.rs.concat(or, rem_x) })
    }

    fn eval_cut(&mut self, words: &[Wire], step: usize, cut_a: i32, mid_w: i32, end_w: i32) -> bool {
        self.qm.reset_cut();
        let r1 = self.eval_word(words, cut_a, Some(0));
        let r2 = self.eval_word(words, mid_w, r1);
        let r3 = self.eval_word(words, end_w, r2);
        if !self.rs.aborted {
            self.qm.finish_cut(step);
        }
        r3.is_some()
    }

    fn final_clause_stats(&self) -> (usize, usize, usize) {
        let mut max_all = 0usize;
        let mut max_st = 0usize;
        let mut max_uf = 0usize;
        for wc in self.caches.values() {
            let n = wc.clauses.len();
            let st = wc.count_some_true();
            let uf = n - st;
            if n > max_all { max_all = n; }
            if st > max_st { max_st = st; }
            if uf > max_uf { max_uf = uf; }
        }
        (max_all, max_st, max_uf)
    }
}
// =============================================================================
// 5. O(1) PERSISTENT PR #10 CAUSAL BIRTH-SLOT SCREEN ARENA + EXACT OPNET
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct RecNode { parent: u32, other_birth: u32, slot: u8, depth: u32 }

struct ScreenArena { nodes: Vec<RecNode> }
impl ScreenArena {
    fn new() -> Self { ScreenArena { nodes: vec![RecNode { parent: 0, other_birth: 0, slot: 0, depth: 0 }] } }
    #[inline]
    fn push(&mut self, parent: u32, other_birth: u32, slot: u8) -> u32 {
        let depth = self.nodes[parent as usize].depth + 1;
        let id = self.nodes.len() as u32;
        self.nodes.push(RecNode { parent, other_birth, slot, depth });
        id
    }
    fn classify(&self, p_birth: Option<u32>, p_rec: u32, q_birth: Option<u32>, q_rec: u32) -> u8 {
        if q_birth.is_none() { return 0; }
        if p_birth != q_birth { return 1; }
        let mut a = p_rec; let mut b = q_rec;
        let mut da = self.nodes[a as usize].depth;
        let mut db = self.nodes[b as usize].depth;
        let mut p_tail: Vec<(u32, u8)> = Vec::new();
        let mut q_tail: Vec<(u32, u8)> = Vec::new();
        while da > db { let nd = self.nodes[a as usize]; p_tail.push((nd.other_birth, nd.slot)); a = nd.parent; da -= 1; }
        while db > da { let nd = self.nodes[b as usize]; q_tail.push((nd.other_birth, nd.slot)); b = nd.parent; db -= 1; }
        while a != b {
            let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
            p_tail.push((na.other_birth, na.slot)); q_tail.push((nb.other_birth, nb.slot));
            a = na.parent; b = nb.parent;
        }
        if p_tail.is_empty() || q_tail.is_empty() { return 2; }
        for &(ob2, sl2) in &q_tail {
            let want = 1 - sl2;
            if p_tail.iter().any(|&(ob1, sl1)| ob1 == ob2 && sl1 == want) { return 3; }
        }
        2
    }
}

#[derive(Clone)]
struct FanState { cuts: Vec<i32>, birth: Option<u32>, rec_head: u32, full: i32 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sched { Fifo, Lifo, Outer, SeDpn }
impl Sched {
    fn name(&self) -> &'static str { match self { Sched::Fifo => "fifo", Sched::Lifo => "lifo", Sched::Outer => "outer", Sched::SeDpn => "se_dpn" } }
    fn from_str(s: &str) -> Self {
        match s { "fifo" => Sched::Fifo, "lifo" => Sched::Lifo, "outer" => Sched::Outer, "se_dpn" => Sched::SeDpn, _ => panic!("unknown sched {}", s) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum H11Mode { ScreenFast, FullAudit }
impl H11Mode {
    fn name(&self) -> &'static str { match self { H11Mode::ScreenFast => "H11_ScreenFast", H11Mode::FullAudit => "H11_FullAudit" } }
    fn from_str(s: &str) -> Self {
        match s {
            "H11_ScreenFast" | "H10Plus_ScreenFast" | "ScreenFast" | "fast" => H11Mode::ScreenFast,
            "H11_FullAudit" | "H10Plus_FullAudit" | "FullAudit" | "audit" => H11Mode::FullAudit,
            _ => panic!("unknown mode {}", s),
        }
    }
}

fn aux_pol(tag: u8) -> &'static [u8] {
    match tag { b'L' => b"+-", b'A' => b"-+", b'P' => b"--", b'N' => b"++", b'+' | b'-' => b"", b'H' => b"-", b'K' => b"+", _ => unreachable!() }
}
fn is_pos_principal(tag: u8) -> bool { matches!(tag, b'L' | b'P' | b'+' | b'H') }

struct OpNet {
    sched: Sched, d_max: i64,
    todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, u8>,
    nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>,
    words: Vec<Wire>,
    cat_memo: HashMap<(i32, i32), i32>,
    fan_states: HashMap<i32, FanState>,
    screen_arena: ScreenArena,
    screen_counts: [u64; 4],
    screen_violations: u64,
    unresolved_max_1q: u64,
    unresolved_ops: u64,
    max_cuts_live: usize,
    steps: usize, pn_steps: usize, comm_hits: usize, pn_hash: u64,
}

impl OpNet {
    fn new(tm: &Term, sched: Sched) -> Self {
        let d_max = lam_depth(tm, 0);
        let mut net = OpNet {
            sched, d_max,
            todo: VecDeque::with_capacity(128),
            nodes: HashMap::with_capacity(256),
            nid: 0,
            mate: HashMap::with_capacity(512),
            words: vec![Wire::Id, Wire::X],
            cat_memo: HashMap::with_capacity(256),
            fan_states: HashMap::with_capacity(128),
            screen_arena: ScreenArena::new(),
            screen_counts: [0; 4], screen_violations: 0,
            unresolved_max_1q: 0, unresolved_ops: 0, max_cuts_live: 0,
            steps: 0, pn_steps: 0, comm_hits: 0, pn_hash: 0xcbf29ce484222325,
        };
        net.compile(tm);
        let init_n: Vec<i32> = net.nodes.iter().filter(|(_, &t)| t == b'N').map(|(&id, _)| id).collect();
        for id in init_n {
            net.fan_states.insert(id, FanState { cuts: Vec::new(), birth: None, rec_head: 0, full: 0 });
        }
        net
    }

    #[inline] fn make(&mut self, w: Wire) -> i32 { self.words.push(w); (self.words.len() - 1) as i32 }
    #[inline] fn cat(&mut self, w: i32, v: i32) -> i32 {
        if w == 0 { return v; } if v == 0 { return w; }
        if let Some(&id) = self.cat_memo.get(&(w, v)) { return id; }
        if let Some(&id) = self.cat_memo.get(&(-v, -w)) { return -id; }
        let id = self.make(Wire::Cat(w, v));
        self.cat_memo.insert((w, v), id);
        id
    }
    #[inline] fn shift(&mut self, k: u32) -> i32 { if k == 0 { 0 } else if k == 1 { -1 } else { self.make(Wire::Raise0(k)) } }
    #[inline] fn new_node(&mut self, t: u8) -> i32 { let i = self.nid; self.nid += 1; self.nodes.insert(i, t); i }

    fn link(&mut self, a: (i32, u8), b: (i32, u8), w: i32) {
        if a == b { return; }
        self.mate.insert(a, (b, w));
        self.mate.insert(b, (a, -w));
        if a.1 == 0 && b.1 == 0 && a.0 >= 0 && b.0 >= 0 {
            let (mut i, mut j) = (a.0, b.0);
            if !is_pos_principal(self.nodes[&i]) { std::mem::swap(&mut i, &mut j); }
            self.todo.push_back((i, j));
        }
    }

    fn splice(&mut self, arcs: Vec<((i32, u8), (i32, u8), i32)>, compile_mode: bool) {
        let mut adj: HashMap<(i32, u8), Vec<((i32, u8), i32)>> = HashMap::with_capacity(arcs.len() * 2);
        let mut real_keys: Vec<(i32, u8)> = Vec::new();
        for (a, b, w) in arcs {
            if !compile_mode && a.0 >= -1 && b.0 >= -1 { self.link(a, b, w); continue; }
            if !adj.contains_key(&a) && a.0 >= -1 { real_keys.push(a); }
            if !adj.contains_key(&b) && b.0 >= -1 { real_keys.push(b); }
            adj.entry(a).or_default().push((b, w));
            adj.entry(b).or_default().push((a, -w));
        }
        for a in real_keys {
            if self.mate.contains_key(&a) { continue; }
            let mut prev = a;
            let (mut cur, mut w) = adj[&a][0];
            while cur.0 < -1 {
                let nb = &adj[&cur];
                let (dest, v) = if nb[0].0 == prev { nb[1] } else { nb[0] };
                prev = cur; cur = dest; w = self.cat(w, v);
            }
            self.link(a, cur, w);
        }
    }

    fn compile(&mut self, tm: &Term) {
        let mut arcs: Vec<((i32, u8), (i32, u8), i32)> = Vec::new();
        let mut fresh = -2i32;
        fn go(net: &mut OpNet, t: &Term, arcs: &mut Vec<((i32, u8), (i32, u8), i32)>, fresh: &mut i32)
            -> ((i32, u8), Vec<(u32, ((i32, u8), u32))>)
        {
            match t {
                Term::Var(u) => { let f = *fresh; *fresh -= 1; ((f, 0), vec![(*u, ((f, 0), 0))]) }
                Term::Lam(b) => {
                    let (body, mut vs) = go(net, b, arcs, fresh);
                    let i = net.new_node(b'L');
                    arcs.push(((i, 2), body, 0));
                    let (port, k) = if let Some(pos) = vs.iter().position(|&(var, _)| var == 0) {
                        vs.remove(pos).1
                    } else { let e = net.new_node(b'-'); ((e, 0), 0) };
                    let sh = net.shift(k);
                    arcs.push(((i, 1), port, sh));
                    let nvs = vs.into_iter().map(|(j, (p, h))| (j - 1, (p, h + 1))).collect();
                    ((i, 0), nvs)
                }
                Term::App(f, a) => {
                    let (fn_p, vf) = go(net, f, arcs, fresh);
                    let (arg_p, va) = go(net, a, arcs, fresh);
                    let i = net.new_node(b'A');
                    arcs.push(((i, 0), fn_p, 0));
                    arcs.push(((i, 1), arg_p, 0));
                    let mut vs: Vec<(u32, ((i32, u8), u32))> = Vec::with_capacity(vf.len() + va.len());
                    for &(k, q) in &vf { if !va.iter().any(|&(vk, _)| vk == k) { vs.push((k, q)); } }
                    for &(j, (p, k)) in &va {
                        if let Some(&(_, (q, h))) = vf.iter().find(|&&(fk, _)| fk == j) {
                            let d = net.new_node(b'N');
                            let sh = net.shift(h); let sk = net.shift(k);
                            arcs.push(((d, 1), q, sh)); arcs.push(((d, 2), p, sk));
                            vs.push((j, ((d, 0), 0)));
                        } else { vs.push((j, (p, k))); }
                    }
                    ((i, 2), vs)
                }
            }
        }
        let (root, fv) = go(self, tm, &mut arcs, &mut fresh);
        debug_assert!(fv.is_empty());
        let d = self.new_node(b'K');
        arcs.push(((-1, 0), (d, 1), 0));
        arcs.push(((d, 0), root, 0));
        self.splice(arcs, true);
    }

    fn move_fan(&mut self, x: &FanState, word: i32, st_idx: u32, mark: bool, other: Option<&FanState>, slot: u8) -> FanState {
        let mut cuts = Vec::with_capacity(x.cuts.len() + if mark { 1 } else { 0 });
        for &v in &x.cuts { cuts.push(self.cat(v, word)); }
        let mut birth = x.birth;
        if mark { cuts.push(0); if birth.is_none() { birth = Some(st_idx); } }
        if cuts.len() > self.max_cuts_live { self.max_cuts_live = cuts.len(); }
        let mut rec_head = x.rec_head;
        if let (Some(ob), Some(_)) = (other.and_then(|o| o.birth), birth) {
            rec_head = self.screen_arena.push(rec_head, ob, slot);
        }
        let full = self.cat(x.full, word);
        FanState { cuts, birth, rec_head, full }
    }

    fn pop_next_redex(&mut self) -> Option<(i32, i32)> {
        if self.todo.is_empty() { return None; }
        match self.sched {
            Sched::Fifo => self.todo.pop_front(),
            Sched::Lifo => self.todo.pop_back(),
            Sched::Outer => {
                let mut bi = 0; let mut bv = i32::MAX;
                for (idx, &(i, j)) in self.todo.iter().enumerate() { let v = i.min(j); if v < bv { bv = v; bi = idx; } }
                self.todo.remove(bi)
            }
            Sched::SeDpn => {
                let mut bi = 0; let mut bt = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let a = self.nodes[&i]; let b = self.nodes[&j];
                    let t = if a == b'+' || b == b'-' || (a == b'H' && b == b'K') { 0 }
                            else if a == b'L' && b == b'A' { 1 }
                            else if a == b'H' || b == b'K' { 2 }
                            else if a == b'P' && b == b'A' { 3 }
                            else if a == b'L' && b == b'N' { 4 }
                            else { 5 };
                    if t < bt { bt = t; bi = idx; if t == 0 { break; } }
                }
                self.todo.remove(bi)
            }
        }
    }
}


#[derive(Clone, Debug)]
struct RunRes {
    name: String, family: u8, sched: String, mode: String, ast: usize, d_max: i64,
    u: usize, pn: usize, comm: usize,
    words_cached: usize, total_clauses: usize, clauses_per_word: f64,
    max_clauses_per_word: usize, peak_clauses_per_word: usize,
    max_some_true_per_word: usize, peak_some_true_per_word: usize,
    max_underflow_per_word: usize,
    // Track 74B1 Lemma B1-A Single-Query & Single-Cut Microscope metrics!
    max_delta_c1q_coal: u32, max_delta_c1q_raw: u32,
    max_delta_c1q_total_coal: u32, max_delta_c1q_total_raw: u32,
    max_visits_1q: u32, max_distinct_hit_1q: u32, max_distinct_st_hit_1q: u32,
    peak_dc1q_step: usize, peak_dc1q_word: i32,
    max_delta_c1cut_coal: u32, max_delta_c1cut_raw: u32,
    max_visits_1cut: u32, max_distinct_hit_1cut: u32, max_distinct_st_hit_1cut: u32,
    peak_dc1cut_step: usize, peak_dc1cut_word: i32,
    // Highway #11 Motif + SLP telemetry
    motif_clauses_created: u64, motif_merges: u64,
    rope_nodes: usize, max_rope_height: u16, max_rope_runs: u64,
    lcp_memo_size: usize, lcp_memo_hits: u64, period_halvings: u64,
    underflow_coalesced_traces: u64, interval_merges: u64, polarized_slice_hits: u64,
    max_cuts: usize,
    ops: u64, ops_per_u: f64, max_1q_ops: u64, unresolved_max_1q: u64, unresolved_ops: u64,
    cache_hits: u64, cache_misses: u64,
    screen_passive: u64, screen_distinct: u64, screen_nopair: u64, screen_unresolved: u64,
    screen_violations: u64,
    aborted: bool, pn_hash: u64, wall_ms: f64, fitness: u64, term_db: String,
}

fn compute_fitness(r: &RunRes) -> u64 {
    // Track 74B1 Lemma B1-A Hunter Fitness:
    // MASSIVELY rewards single-cut multi-visit clause splits (`ΔC_1cut_coal`, `ΔC_1cut_raw`, `dst_1cut`),
    // followed by per-PN-query splits (`ΔC_1q_coal`, `dst_1q`, `maxC_someTrue`, `ΔC_1q_raw`),
    // visit multiplicity (`visits_1cut`, `visits_1q`), `max_1q_ops`, and `aborted`!
    let base = (r.max_delta_c1cut_coal as u64).saturating_mul(500_000)
        .saturating_add((r.max_delta_c1cut_raw as u64).saturating_mul(80_000))
        .saturating_add((r.max_distinct_st_hit_1cut as u64).saturating_mul(60_000))
        .saturating_add((r.max_delta_c1q_coal as u64).saturating_mul(40_000))
        .saturating_add((r.max_distinct_st_hit_1q as u64).saturating_mul(25_000))
        .saturating_add((r.max_some_true_per_word as u64).saturating_mul(20_000))
        .saturating_add((r.max_delta_c1q_raw as u64).saturating_mul(5_000))
        .saturating_add((r.max_visits_1cut as u64).saturating_mul(300))
        .saturating_add((r.max_visits_1q as u64).saturating_mul(50))
        .saturating_add((r.max_clauses_per_word as u64).saturating_mul(5_000))
        .saturating_add(r.unresolved_max_1q.saturating_mul(4))
        .saturating_add(r.max_1q_ops);
    if r.aborted { base.saturating_add(5_000_000) } else { base }
}

fn eval_h11(
    name: &str, family: u8, tm: &Term, sched: Sched, mode: H11Mode,
    max_steps: usize, op_cap: u64, time_cap_ms: u128, keep_db: bool, enable_motif: bool,
) -> RunRes {
    let t0 = Instant::now();
    let mut eng = Highway11Engine::new(op_cap, time_cap_ms, t0, enable_motif);
    let mut net = OpNet::new(tm, sched);
    let mut max_1q_obs = 0u64;

    while net.steps < max_steps && !eng.rs.aborted {
        if (net.steps & 31) == 0 && t0.elapsed().as_millis() > time_cap_ms {
            eng.rs.aborted = true;
            break;
        }
        let Some((i, j)) = net.pop_next_redex() else { break; };
        let a = net.nodes.remove(&i).unwrap();
        let b = net.nodes.remove(&j).unwrap();
        let fp = net.fan_states.remove(&i);
        let fq = net.fan_states.remove(&j);
        let (_, w) = net.mate.remove(&(i, 0)).unwrap();
        net.mate.remove(&(j, 0));

        let mut sgn: i8 = 0;
        let is_pn = a == b'P' && b == b'N';
        let is_la = a == b'L' && b == b'A';

        if is_pn {
            net.pn_steps += 1;
            let st_p = fp.as_ref().unwrap();
            let st_q = fq.as_ref().unwrap();
            let stag = net.screen_arena.classify(st_p.birth, st_p.rec_head, st_q.birth, st_q.rec_head);
            net.screen_counts[stag as usize] += 1;
            let cur_step = net.steps;

            let o0 = eng.rs.ops;
            eng.qm.reset_query();
            match mode {
                H11Mode::ScreenFast => {
                    if stag == 0 {
                        sgn = 1;
                    } else if stag == 2 {
                        sgn = 0;
                    } else if stag == 1 {
                        let mut pos = false;
                        for &cut_a in &st_p.cuts {
                            let hit = eng.eval_cut(&net.words, cur_step, cut_a, w, -st_q.full);
                            if eng.rs.aborted { break; }
                            if hit { pos = true; break; }
                        }
                        sgn = if pos { 1 } else { -1 };
                    } else {
                        let mut pos = false;
                        for &cut_a in &st_p.cuts {
                            let hit = eng.eval_cut(&net.words, cur_step, cut_a, w, -st_q.full);
                            if eng.rs.aborted { break; }
                            if hit { pos = true; break; }
                        }
                        if !eng.rs.aborted {
                            if pos {
                                sgn = 1;
                            } else {
                                let mut neg = false;
                                for &cut_b in &st_q.cuts {
                                    let hit = eng.eval_cut(&net.words, cur_step, cut_b, -w, -st_p.full);
                                    if eng.rs.aborted { break; }
                                    if hit { neg = true; break; }
                                }
                                sgn = if neg { -1 } else { 0 };
                            }
                        }
                    }
                }
                H11Mode::FullAudit => {
                    let mut pos = false;
                    for &cut_a in &st_p.cuts {
                        let hit = eng.eval_cut(&net.words, cur_step, cut_a, w, -st_q.full);
                        if eng.rs.aborted { break; }
                        if hit { pos = true; break; }
                    }
                    let mut neg = false;
                    if !eng.rs.aborted {
                        for &cut_b in &st_q.cuts {
                            let hit = eng.eval_cut(&net.words, cur_step, cut_b, -w, -st_p.full);
                            if eng.rs.aborted { break; }
                            if hit { neg = true; break; }
                        }
                    }
                    if !eng.rs.aborted {
                        assert!(!(pos && neg), "[{} {}@st{}] Mutual exclusion violation!", name, sched.name(), net.steps);
                        sgn = (pos as i8) - (neg as i8);
                        if (stag == 0 && sgn != 1) || (stag == 2 && sgn != 0) || (stag == 1 && sgn == 0) {
                            net.screen_violations += 1;
                            panic!("[{} {}@st{}] PR10 SCREEN VIOLATION: stag={} sgn={}!", name, sched.name(), net.steps, stag, sgn);
                        }
                    }
                }
            }

            if eng.rs.aborted { break; }
            eng.qm.finish_query(cur_step);
            let qops = eng.rs.ops - o0;
            if qops > max_1q_obs { max_1q_obs = qops; }
            if stag == 3 {
                net.unresolved_ops += qops;
                if qops > net.unresolved_max_1q { net.unresolved_max_1q = qops; }
            }
            net.pn_hash ^= (sgn + 2) as u64;
            net.pn_hash = net.pn_hash.wrapping_mul(0x100000001b3);
            if sgn != 0 { net.comm_hits += 1; }
        }

        let mut arcs = Vec::with_capacity(12);
        let aux = |x: i32, k: u8| (-x - 2, k);
        for &(x, t) in &[(i, a), (j, b)] {
            for k in 1..=(aux_pol(t).len() as u8) {
                if let Some(((y, h), v)) = net.mate.remove(&(x, k)) {
                    net.mate.remove(&(y, h));
                    let dst = if y == i || y == j { aux(y, h) } else { (y, h) };
                    arcs.push((aux(x, k), dst, v));
                }
            }
        }
        let l = [aux(i, 1), aux(i, 2)];
        let r = [aux(j, 1), aux(j, 2)];
        let st_u32 = net.steps as u32;

        if a == b'+' || b == b'-' {
            let (ends, t) = if a == b'+' { (r, b) } else { (l, a) };
            for (idx, &pol) in aux_pol(t).iter().enumerate() {
                let nn = net.new_node(pol);
                arcs.push((ends[idx], (nn, 0), 0));
            }
        } else if is_la || (a, b) == (b'H', b'K') || (is_pn && sgn == 0) {
            let v = if is_la { net.make(Wire::Bridge(w)) } else { w };
            for t in 0..aux_pol(a).len() { arcs.push((l[t], r[t], v)); }
        } else if (a, b) == (b'L', b'K') {
            let h = net.new_node(b'L'); let x = net.new_node(b'H'); let y = net.new_node(b'K');
            arcs.push(((h, 0), r[0], w));
            arcs.push((l[0], (x, 0), 0)); arcs.push((l[1], (y, 0), 0));
            arcs.push(((x, 1), (h, 1), 0)); arcs.push(((y, 1), (h, 2), 0));
        } else if a == b'H' {
            let h = net.new_node(b);
            if let Some(st_q) = fq { net.fan_states.insert(h, st_q); }
            arcs.push((l[0], (h, 0), w));
            for (k, &pol) in aux_pol(b).iter().enumerate() {
                let v = net.new_node(if pol == b'+' { b'H' } else { b'K' });
                arcs.push(((v, 0), r[k], 0));
                arcs.push(((h, (k + 1) as u8), (v, 1), 0));
            }
        } else if (a, b) == (b'P', b'K') {
            let h = net.new_node(b'K'); let g = net.new_node(b'K'); let v = net.new_node(b'P');
            if let Some(st_p) = fp { net.fan_states.insert(v, st_p); }
            arcs.push((l[0], (h, 0), 0)); arcs.push((l[1], (g, 0), 0));
            arcs.push(((v, 0), r[0], w));
            arcs.push(((h, 1), (v, 1), 0)); arcs.push(((g, 1), (v, 2), 0));
        } else if is_pn {
            let cs = [net.new_node(b'N'), net.new_node(b'N')];
            let fs = [net.new_node(b'P'), net.new_node(b'P')];
            let st_p = fp.as_ref().unwrap();
            let st_q = fq.as_ref().unwrap();
            for k in 0..2 {
                let sq_m = net.move_fan(st_q, -w, st_u32, false, Some(st_p), k as u8);
                let sp_m = net.move_fan(st_p, w, st_u32, false, Some(st_q), k as u8);
                net.fan_states.insert(cs[k], sq_m);
                net.fan_states.insert(fs[k], sp_m);
                arcs.push((l[k], (cs[k], 0), 0));
                arcs.push(((fs[k], 0), r[k], 0));
            }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w)); } }
        } else if (a, b) == (b'P', b'A') {
            let cs = [net.new_node(b'A'), net.new_node(b'A')];
            let fs = [net.new_node(b'N'), net.new_node(b'P')];
            let st_p = fp.as_ref().unwrap();
            let sp_m = net.move_fan(st_p, w, st_u32, false, None, 0);
            net.fan_states.insert(fs[0], sp_m.clone());
            net.fan_states.insert(fs[1], sp_m);
            for k in 0..2 {
                arcs.push((l[k], (cs[k], 0), w));
                arcs.push(((fs[k], 0), r[k], 0));
            }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0)); } }
        } else if (a, b) == (b'L', b'N') {
            let cs = [net.new_node(b'L'), net.new_node(b'L')];
            let fs = [net.new_node(b'P'), net.new_node(b'N')];
            let st_q = fq.as_ref().unwrap();
            let ln_w = net.cat(-w, -1);
            let sq_m = net.move_fan(st_q, ln_w, st_u32, true, None, 0);
            net.fan_states.insert(fs[0], sq_m.clone());
            net.fan_states.insert(fs[1], sq_m);
            for k in 0..2 {
                arcs.push(((cs[k], 0), r[k], w));
                arcs.push((l[k], (fs[k], 0), 0));
                for t in 0..2 { arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0)); }
            }
        }
        net.splice(arcs, false);
        net.steps += 1;
    }

    let words_cached = eng.caches.len();
    let cpw = (eng.total_clauses as f64) / (words_cached.max(1) as f64);
    let ops_per_u = (eng.rs.ops as f64) / (net.steps.max(1) as f64);
    let (final_max_c, final_max_st, final_max_uf) = eng.final_clause_stats();

    let mut r = RunRes {
        name: name.to_string(), family, sched: sched.name().into(), mode: mode.name().into(),
        ast: ast_size(tm), d_max: net.d_max,
        u: net.steps, pn: net.pn_steps, comm: net.comm_hits,
        words_cached, total_clauses: eng.total_clauses, clauses_per_word: cpw,
        max_clauses_per_word: final_max_c, peak_clauses_per_word: eng.peak_clauses_per_word,
        max_some_true_per_word: final_max_st, peak_some_true_per_word: eng.peak_some_true_per_word,
        max_underflow_per_word: final_max_uf,
        max_delta_c1q_coal: eng.qm.max_dc1q_coal,
        max_delta_c1q_raw: eng.qm.max_dc1q_raw,
        max_delta_c1q_total_coal: eng.qm.max_dc1q_tot_coal,
        max_delta_c1q_total_raw: eng.qm.max_dc1q_tot_raw,
        max_visits_1q: eng.qm.max_visits_1q,
        max_distinct_hit_1q: eng.qm.max_dist_hit_1q,
        max_distinct_st_hit_1q: eng.qm.max_dist_st_hit_1q,
        peak_dc1q_step: eng.qm.peak_dc1q_step,
        peak_dc1q_word: eng.qm.peak_dc1q_word,
        max_delta_c1cut_coal: eng.qm.max_dc1cut_coal,
        max_delta_c1cut_raw: eng.qm.max_dc1cut_raw,
        max_visits_1cut: eng.qm.max_visits_1cut,
        max_distinct_hit_1cut: eng.qm.max_dist_hit_1cut,
        max_distinct_st_hit_1cut: eng.qm.max_dist_st_hit_1cut,
        peak_dc1cut_step: eng.qm.peak_dc1cut_step,
        peak_dc1cut_word: eng.qm.peak_dc1cut_word,
        motif_clauses_created: eng.motif_clauses_created,
        motif_merges: eng.motif_merges,
        rope_nodes: eng.rs.nodes.len(), max_rope_height: eng.rs.max_height,
        max_rope_runs: eng.rs.max_runs,
        lcp_memo_size: eng.rs.lcp_memo.len(), lcp_memo_hits: eng.rs.lcp_memo_hits,
        period_halvings: eng.rs.period_halvings,
        underflow_coalesced_traces: eng.underflow_coalesced_traces,
        interval_merges: eng.interval_merges,
        polarized_slice_hits: eng.polarized_slice_hits,
        max_cuts: net.max_cuts_live,
        ops: eng.rs.ops, ops_per_u, max_1q_ops: max_1q_obs,
        unresolved_max_1q: net.unresolved_max_1q, unresolved_ops: net.unresolved_ops,
        cache_hits: eng.cache_hits, cache_misses: eng.cache_misses,
        screen_passive: net.screen_counts[0], screen_distinct: net.screen_counts[1],
        screen_nopair: net.screen_counts[2], screen_unresolved: net.screen_counts[3],
        screen_violations: net.screen_violations,
        aborted: eng.rs.aborted, pn_hash: net.pn_hash,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
        fitness: 0,
        term_db: if keep_db { term_to_py_string(tm) } else { String::new() },
    };
    r.fitness = compute_fitness(&r);
    r
}

fn json_esc(s: &str) -> String { s.replace('\\', "\\\\").replace('"', "\\\"") }

fn res_to_json(r: &RunRes) -> String {
    format!(
        "{{\"name\":\"{}\",\"family\":{},\"sched\":\"{}\",\"mode\":\"{}\",\"ast\":{},\"d_max\":{},\"u\":{},\"pn\":{},\"comm\":{},\"words_cached\":{},\"total_clauses\":{},\"clauses_per_word\":{:.3},\"max_clauses_per_word\":{},\"peak_clauses_per_word\":{},\"max_some_true_per_word\":{},\"peak_some_true_per_word\":{},\"max_underflow_per_word\":{},\"max_delta_c1q_coal\":{},\"max_delta_c1q_raw\":{},\"max_delta_c1q_total_coal\":{},\"max_delta_c1q_total_raw\":{},\"max_visits_1q\":{},\"max_distinct_hit_1q\":{},\"max_distinct_st_hit_1q\":{},\"peak_dc1q_step\":{},\"peak_dc1q_word\":{},\"max_delta_c1cut_coal\":{},\"max_delta_c1cut_raw\":{},\"max_visits_1cut\":{},\"max_distinct_hit_1cut\":{},\"max_distinct_st_hit_1cut\":{},\"peak_dc1cut_step\":{},\"peak_dc1cut_word\":{},\"motif_clauses_created\":{},\"motif_merges\":{},\"rope_nodes\":{},\"max_rope_height\":{},\"max_rope_runs\":{},\"lcp_memo_size\":{},\"lcp_memo_hits\":{},\"period_halvings\":{},\"underflow_coalesced_traces\":{},\"interval_merges\":{},\"polarized_slice_hits\":{},\"max_cuts\":{},\"ops\":{},\"ops_per_u\":{:.2},\"max_1q_ops\":{},\"unresolved_max_1q\":{},\"unresolved_ops\":{},\"cache_hits\":{},\"cache_misses\":{},\"screen_passive\":{},\"screen_distinct\":{},\"screen_nopair\":{},\"screen_unresolved\":{},\"screen_violations\":{},\"aborted\":{},\"pn_hash\":\"{:016x}\",\"wall_ms\":{:.2},\"fitness\":{},\"term_db\":\"{}\"}}",
        json_esc(&r.name), r.family, r.sched, r.mode, r.ast, r.d_max,
        r.u, r.pn, r.comm,
        r.words_cached, r.total_clauses, r.clauses_per_word,
        r.max_clauses_per_word, r.peak_clauses_per_word,
        r.max_some_true_per_word, r.peak_some_true_per_word, r.max_underflow_per_word,
        r.max_delta_c1q_coal, r.max_delta_c1q_raw,
        r.max_delta_c1q_total_coal, r.max_delta_c1q_total_raw,
        r.max_visits_1q, r.max_distinct_hit_1q, r.max_distinct_st_hit_1q,
        r.peak_dc1q_step, r.peak_dc1q_word,
        r.max_delta_c1cut_coal, r.max_delta_c1cut_raw,
        r.max_visits_1cut, r.max_distinct_hit_1cut, r.max_distinct_st_hit_1cut,
        r.peak_dc1cut_step, r.peak_dc1cut_word,
        r.motif_clauses_created, r.motif_merges,
        r.rope_nodes, r.max_rope_height, r.max_rope_runs,
        r.lcp_memo_size, r.lcp_memo_hits, r.period_halvings,
        r.underflow_coalesced_traces, r.interval_merges, r.polarized_slice_hits,
        r.max_cuts, r.ops, r.ops_per_u, r.max_1q_ops, r.unresolved_max_1q, r.unresolved_ops,
        r.cache_hits, r.cache_misses,
        r.screen_passive, r.screen_distinct, r.screen_nopair, r.screen_unresolved,
        r.screen_violations, r.aborted, r.pn_hash, r.wall_ms, r.fitness, json_esc(&r.term_db)
    )
}

// =============================================================================
// 6. SELF-TEST & BENCH SUBCOMMANDS
// =============================================================================

fn run_selftest() {
    let t0 = Instant::now();
    let mut rs = RopeStorePlus::new(2_000_000, 10_000, t0);
    let r0 = rs.mk_run(0, 5);
    let r1 = rs.mk_run(1, 2);
    let r_base = rs.concat(r0, r1);
    let r = rs.repeat_rope(r_base, 256);
    let mut s = Vec::with_capacity(7 * 256);
    for _ in 0..256 { s.extend_from_slice(&[0u8, 0, 0, 0, 0, 1, 1]); }
    assert_eq!(rs.len(r) as usize, s.len());
    let sl = rs.slice_rope(r, 11, 29);
    assert_eq!(rs.len(sl), 29);
    assert!(rs.exact_eq_sub(r, 11, sl, 0, 29));
    for &p in &[7usize, 14, 21, 28, 35, 70, 3, 5, 13] {
        for &oa in &[0usize, 3, 5, 11, 29] {
            for &ln in &[1usize, 6, 7, 15, 22, 24, 25, 27, 45, 200, 500] {
                if oa + p + ln > s.len() { continue; }
                let got = rs.exact_eq_sub(r, oa as u128, r, (oa + p) as u128, ln as u128);
                let exp = s[oa..oa + ln] == s[oa + p..oa + p + ln];
                assert_eq!(got, exp, "exact_eq_sub mismatch p={} oa={} ln={}", p, oa, ln);
            }
        }
    }
    let mut_pos = 719usize;
    let flip = 1 - s[mut_pos];
    let p_pre = rs.prefix(r, mut_pos as u128);
    let p_mid = rs.mk_run(flip, 1);
    let p_suf = rs.suffix(r, (mut_pos + 1) as u128);
    let p_pre_mid = rs.concat(p_pre, p_mid);
    let r_mut = rs.concat(p_pre_mid, p_suf);
    assert_eq!(rs.exact_lcp(r, r_mut), mut_pos as u128);
    assert!(!rs.eq_rope(r, r_mut));
    assert_eq!(rs.exact_lcp(r, r), s.len() as u128);

    // Quick end-to-end check on embedded 59-node triangular staircase & Weapon 19 all 8 modes!
    let st59 = parse_term_json(STAIR59_JSON);
    let r59_f = eval_h11("min59_Stair", 17, &st59, Sched::Lifo, H11Mode::ScreenFast, 1000, 1_000_000, 5_000, false, true);
    let r59_a = eval_h11("min59_Stair", 17, &st59, Sched::Lifo, H11Mode::FullAudit,  1000, 1_000_000, 5_000, false, true);
    assert_eq!(r59_f.pn_hash, 0xad514aaec4a81f2b, "min59_Stair hash mismatch!");
    assert_eq!(r59_f.pn_hash, r59_a.pn_hash);
    assert_eq!(r59_a.screen_violations, 0);
    for m in 0u8..8 {
        let tm = fam17_weapon19_single_query_multivisit_hunter(4, 2, m, 0, m % 6, m % 5);
        assert!(is_closed(&tm), "Weapon 19 mode {} produced open term!", m);
    }
    println!("[Rust H11 Self-Test PASSED] period_halvings={}, nodes={}, min59_hash={:016x} st={} dc1q={} dc1cut={} v1cut={}",
             rs.period_halvings, rs.nodes.len(), r59_f.pn_hash, r59_f.max_some_true_per_word,
             r59_f.max_delta_c1q_coal, r59_f.max_delta_c1cut_coal, r59_f.max_visits_1cut);
}

struct BenchSpec { name: String, sched: Sched, max_steps: usize, op_cap: u64, term: Term }

fn load_bench_tsv(path: &str) -> Vec<BenchSpec> {
    let txt = fs::read_to_string(path).expect("read bench tsv");
    let mut out = Vec::new();
    for line in txt.lines() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') { continue; }
        let parts: Vec<&str> = l.split('\t').collect();
        assert!(parts.len() >= 5, "bad bench tsv line: {}", l);
        out.push(BenchSpec {
            name: parts[0].to_string(),
            sched: Sched::from_str(parts[1]),
            max_steps: parts[2].parse().unwrap(),
            op_cap: parts[3].parse().unwrap(),
            term: parse_term_json(parts[4]),
        });
    }
    out
}

fn run_bench_cmd(in_tsv: &str, out_json: &str, enable_motif: bool) {
    let t0 = Instant::now();
    let specs = load_bench_tsv(in_tsv);
    let mut results: Vec<(usize, RunRes, RunRes)> = Vec::with_capacity(specs.len());
    let n_threads = 12usize.min(specs.len().max(1));
    let chunk_sz = (specs.len() + n_threads - 1) / n_threads;

    thread::scope(|s| {
        let mut handles = Vec::new();
        for (ci, chunk) in specs.chunks(chunk_sz).enumerate() {
            let base = ci * chunk_sz;
            let h = thread::Builder::new().stack_size(32 * 1024 * 1024).spawn_scoped(s, move || {
                let mut loc = Vec::with_capacity(chunk.len());
                for (off, sp) in chunk.iter().enumerate() {
                    let r_fast = eval_h11(&sp.name, 0, &sp.term, sp.sched, H11Mode::ScreenFast, sp.max_steps, sp.op_cap, 30_000, false, enable_motif);
                    let r_full = eval_h11(&sp.name, 0, &sp.term, sp.sched, H11Mode::FullAudit, sp.max_steps, sp.op_cap, 30_000, false, enable_motif);
                    if !r_fast.aborted && !r_full.aborted {
                        assert_eq!(r_fast.pn_hash, r_full.pn_hash, "Fast vs FullAudit hash mismatch on {} [{}]!", sp.name, sp.sched.name());
                        assert_eq!(r_fast.pn, r_full.pn);
                        assert_eq!(r_fast.comm, r_full.comm);
                    }
                    assert_eq!(r_full.screen_violations, 0);
                    loc.push((base + off, r_fast, r_full));
                }
                loc
            }).expect("spawn bench worker");
            handles.push(h);
        }
        for h in handles { results.extend(h.join().expect("join bench worker")); }
    });
    results.sort_by_key(|&(i, _, _)| i);

    let mut tot_sv = 0u64;
    let mut tot_ab_fast = 0usize;
    let mut tot_ab_full = 0usize;
    for (_, rf, ra) in &results {
        tot_sv += ra.screen_violations;
        if rf.aborted { tot_ab_fast += 1; }
        if ra.aborted { tot_ab_full += 1; }
    }

    let file = File::create(out_json).expect("create bench json");
    let mut w = BufWriter::new(file);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"track\": \"74B1\", \"enable_motif\": {},", enable_motif).unwrap();
    writeln!(w, "  \"count\": {}, \"wall_s\": {:.3},", results.len(), t0.elapsed().as_secs_f64()).unwrap();
    writeln!(w, "  \"total_screen_violations\": {}, \"aborts_fast\": {}, \"aborts_full\": {},", tot_sv, tot_ab_fast, tot_ab_full).unwrap();
    writeln!(w, "  \"benchmarks\": [").unwrap();
    for (i, (_, rf, ra)) in results.iter().enumerate() {
        let cm = if i + 1 < results.len() { "," } else { "" };
        writeln!(w, "    {{\"name\":\"{}\",\"sched\":\"{}\",\"H11_ScreenFast\":{},\"H11_FullAudit\":{}}}{}",
                 json_esc(&rf.name), rf.sched, res_to_json(rf), res_to_json(ra), cm).unwrap();
    }
    writeln!(w, "  ]").unwrap();
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
    println!("[H11 Bench COMPLETE] motif={} n={} wall={:.2}s screen_viol={} ab_fast={} ab_full={} -> {}",
             enable_motif, results.len(), t0.elapsed().as_secs_f64(), tot_sv, tot_ab_fast, tot_ab_full, out_json);
}

// =============================================================================
// 7. 50,000-TERM SAFE-RUST `ΔC_1q` & `ΔC_1cut` HUNTER (`F0..F19`, INCL. WEAPON 19!)
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Genome18 { family: u8, k: u8, s: u8, n_conj: u8, aux1: u8, gkind: u8, trig: u8, wrap: u8 }

fn build_genome18(g: &Genome18, sched_tag: &str) -> (String, Term) {
    let base = match g.family % 18 {
        0 => fam0_tinychurch_overlap(g.k % 4, g.s, g.aux1, g.gkind, (g.n_conj % 4) as u32),
        1 => fam1_openbox_v1_v3(g.k.clamp(2, 8) as u32, g.s.clamp(2, 6) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        2 => fam2_lb2_blockedg_overlap(g.k.clamp(2, 7) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.trig),
        3 => fam3_cpb_attack(g.k.clamp(2, 7) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        4 => fam4_strad_c3_overlap(g.k.clamp(2, 7) as u32, g.s.clamp(2, 5) as u32, (1 + g.n_conj % 3) as u32, g.aux1, g.gkind, g.trig),
        5 => fam5_bflw_bouncing(g.k.clamp(2, 6) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        6 => fam6_tinychurch_mixed_dbl(g.k % 4, g.s, g.gkind, (g.n_conj % 4) as u32),
        7 => fam7_nonperiodic_outer(g.k.clamp(2, 6) as u32, g.s.clamp(2, 5) as u32, (g.n_conj % 4) as u32, g.gkind, g.trig),
        8 => fam8_tinychurch_openbox(g.k % 4, g.s, g.aux1, (g.n_conj % 4) as u32, g.gkind),
        9 => fam9_ss_overlap(g.k.clamp(3, 8) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        10 => fam10_highpot_nop0r1_overlap(g.k.clamp(2, 6) as u32, g.s.clamp(2, 5) as u32, g.aux1, g.n_conj as u32, g.gkind, g.trig),
        11 => fam11_crossdepth_delta_osc(g.k.clamp(2, 7) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        12 => fam12_multiband_c3_c5(g.k.clamp(2, 6) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        13 => fam13_multislot_crossseam_selfapp(g.k.clamp(2, 6) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        14 => fam14_weapon16_anti_rle_dyck(g.k.clamp(2, 5) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        15 => fam15_weapon17_maxc_explosion(g.k.clamp(2, 5) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        16 => fam16_weapon18_comb_cross_maxc_sometrue(g.k.clamp(3, 7) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        _ => fam17_weapon19_single_query_multivisit_hunter(g.k.clamp(2, 6) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
    };
    let tm = match g.wrap % 6 {
        0 => base,
        1 => app(comb_d(), base),
        2 => app(make_liftband2_inline(&base), comb_i()),
        3 => k_ret(2, &base),
        4 => app(comb_c2(), base),
        _ => k_ret(4, &base),
    };
    let nm = format!("f{}_{}_k{}s{}c{}a{}g{}t{}w{}", g.family, sched_tag, g.k, g.s, g.n_conj, g.aux1, g.gkind, g.trig, g.wrap);
    (nm, tm)
}

fn rand_genome18(rng: &mut XorShift64) -> Genome18 {
    // Heavy weight on NEW Weapon 19 (`F17`: ΔC_1cut/ΔC_1q hunter) + Weapon 18 (`F16`) + Weapon 17 (`F15`) + all `F0..F14`!
    let r = rng.gen(20);
    let family = if r < 8 { 17u8 } else if r < 12 { 16u8 } else if r < 15 { 15u8 } else if r < 17 { 14u8 } else { rng.gen(18) as u8 };
    Genome18 {
        family,
        k: (2 + rng.gen(7)) as u8, s: (1 + rng.gen(6)) as u8,
        n_conj: rng.gen(4) as u8, aux1: rng.gen(8) as u8,
        gkind: rng.gen(6) as u8, trig: rng.gen(5) as u8, wrap: rng.gen(6) as u8,
    }
}

fn mutate_genome18(rng: &mut XorShift64, g: &Genome18) -> Genome18 {
    let mut ng = g.clone();
    let flips = 1 + rng.gen(2);
    for _ in 0..flips {
        match rng.gen(8) {
            0 => ng.family = if rng.gen(3) == 0 { 17 } else { rng.gen(18) as u8 },
            1 => ng.k = (2 + rng.gen(7)) as u8,
            2 => ng.s = (1 + rng.gen(6)) as u8,
            3 => ng.n_conj = rng.gen(4) as u8,
            4 => ng.aux1 = rng.gen(8) as u8,
            5 => ng.gkind = rng.gen(6) as u8,
            6 => ng.trig = rng.gen(5) as u8,
            _ => ng.wrap = rng.gen(6) as u8,
        }
    }
    ng
}

fn c_bucket(c: usize) -> usize {
    match c {
        0 => 0, 1 => 1, 2 => 2, 3 => 3, 4 => 4,
        5 => 5, 6 => 6, 7 => 7, 8 => 8,
        9..=12 => 9, 13..=16 => 10, 17..=32 => 11, _ => 12,
    }
}

fn hist_to_json(h: &[usize; 13]) -> String {
    format!(
        "{{\"0\":{},\"1\":{},\"2\":{},\"3\":{},\"4\":{},\"5\":{},\"6\":{},\"7\":{},\"8\":{},\"9_12\":{},\"13_16\":{},\"17_32\":{},\"33_plus\":{}}}",
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], h[8], h[9], h[10], h[11], h[12]
    )
}

const N_FAMS: usize = 20; // F0..F17 parametric (F17 = Weapon 19!), F18 = W14 xover, F19 = random d_max=2..16

struct CampaignSummary {
    label: String,
    evaluated: usize,
    wall_s: f64,
    max_cpw: f64,
    max_clauses_per_word: usize,
    max_some_true_per_word: usize,
    max_underflow_per_word: usize,
    max_dc1q_coal: u32,
    max_dc1q_raw: u32,
    max_dc1q_tot_coal: u32,
    max_visits_1q: u32,
    max_dist_st_hit_1q: u32,
    max_dc1cut_coal: u32,
    max_dc1cut_raw: u32,
    max_visits_1cut: u32,
    max_dist_st_hit_1cut: u32,
    tot_motif_created: u64,
    tot_motif_merges: u64,
    max_rope_nodes: usize,
    max_rope_height: u16,
    max_rope_runs: u64,
    max_lcp_memo: usize,
    tot_underflow_coal: u64,
    tot_interval_merges: u64,
    tot_polarized_hits: u64,
    tot_period_halvings: u64,
    max_1q_ops: u64,
    max_unresolved_1q: u64,
    max_ops_per_u: f64,
    maxc_hist: [usize; 13],
    maxc_st_hist: [usize; 13],
    dc1q_coal_hist: [usize; 13],
    dc1q_raw_hist: [usize; 13],
    dc1cut_coal_hist: [usize; 13],
    dc1cut_raw_hist: [usize; 13],
    dst1q_hist: [usize; 13],
    aborted: usize,
    tot_pns: u64,
    tot_screen_viol: u64,
    tot_screen_counts: [u64; 4],
    fam_counts: [usize; N_FAMS],
    fam_max_c: [usize; N_FAMS],
    fam_max_st: [usize; N_FAMS],
    fam_max_dc1q: [u32; N_FAMS],
    fam_max_dc1cut: [u32; N_FAMS],
    fam_max_dst1q: [u32; N_FAMS],
    fam_max_v1cut: [u32; N_FAMS],
    fam_max_q1: [u64; N_FAMS],
    fam_aborted: [usize; N_FAMS],
    top_champions: Vec<RunRes>,
    top_dc1q_champions: Vec<RunRes>,
    top_dc1cut_champions: Vec<RunRes>,
}

fn run_campaign(
    label: &str, scheds: &[Sched], mode: H11Mode, n_target: usize, n_pure_rnd_dmax: usize,
    max_steps: usize, op_cap: u64, seed: u64, seed_asts: &[Term], global_seen_asts: &mut HashSet<String>,
) -> CampaignSummary {
    let t0 = Instant::now();
    let mut rng = XorShift64::new(seed);
    let mut elite_genomes: Vec<(Genome18, u64)> = Vec::new();
    let mut elite_asts: Vec<(Term, u64)> = Vec::new();
    for tm in seed_asts { elite_asts.push((tm.clone(), 1_000_000)); }

    let mut top_champions: Vec<RunRes> = Vec::new();
    let mut top_dc1q_champions: Vec<RunRes> = Vec::new();
    let mut top_dc1cut_champions: Vec<RunRes> = Vec::new();

    let mut fam_counts = [0usize; N_FAMS];
    let mut fam_max_c = [0usize; N_FAMS];
    let mut fam_max_st = [0usize; N_FAMS];
    let mut fam_max_dc1q = [0u32; N_FAMS];
    let mut fam_max_dc1cut = [0u32; N_FAMS];
    let mut fam_max_dst1q = [0u32; N_FAMS];
    let mut fam_max_v1cut = [0u32; N_FAMS];
    let mut fam_max_q1 = [0u64; N_FAMS];
    let mut fam_aborted = [0usize; N_FAMS];

    let mut maxc_hist = [0usize; 13];
    let mut maxc_st_hist = [0usize; 13];
    let mut dc1q_coal_hist = [0usize; 13];
    let mut dc1q_raw_hist = [0usize; 13];
    let mut dc1cut_coal_hist = [0usize; 13];
    let mut dc1cut_raw_hist = [0usize; 13];
    let mut dst1q_hist = [0usize; 13];

    let mut max_cpw = 0.0f64;
    let mut max_clauses_per_word = 0usize;
    let mut max_some_true_per_word = 0usize;
    let mut max_underflow_per_word = 0usize;
    let mut max_dc1q_coal = 0u32;
    let mut max_dc1q_raw = 0u32;
    let mut max_dc1q_tot_coal = 0u32;
    let mut max_visits_1q = 0u32;
    let mut max_dist_st_hit_1q = 0u32;
    let mut max_dc1cut_coal = 0u32;
    let mut max_dc1cut_raw = 0u32;
    let mut max_visits_1cut = 0u32;
    let mut max_dist_st_hit_1cut = 0u32;
    let mut tot_motif_created = 0u64;
    let mut tot_motif_merges = 0u64;
    let mut max_rope_nodes = 0usize;
    let mut max_rope_height = 0u16;
    let mut max_rope_runs = 0u64;
    let mut max_lcp_memo = 0usize;
    let mut tot_underflow_coal = 0u64;
    let mut tot_interval_merges = 0u64;
    let mut tot_polarized_hits = 0u64;
    let mut tot_period_halvings = 0u64;
    let mut max_1q_ops = 0u64;
    let mut max_unresolved_1q = 0u64;
    let mut max_ops_per_u = 0.0f64;
    let mut aborted = 0usize;
    let mut tot_pns = 0u64;
    let mut tot_screen_viol = 0u64;
    let mut tot_screen_counts = [0u64; 4];

    let n_evo = n_target.saturating_sub(n_pure_rnd_dmax);
    let batch_size = 96usize;
    let n_threads = 12usize;
    let mut done_evo = 0usize;
    let mut done_rnd = 0usize;
    let mut crossover_seq = 0usize;

    println!("[Campaign {} | mode={}] Launching {} evo (F0..F18 incl. W18+NEW W19 ΔC_1cut/ΔC_1q Hunter) + {} random d_max=2..16 = {} unique closed-UTLCs...",
             label, mode.name(), n_evo, n_pure_rnd_dmax, n_target);

    while done_evo + done_rnd < n_target {
        let mut batch: Vec<(String, u8, Sched, Term, Option<Genome18>)> = Vec::with_capacity(batch_size);
        let mut attempts = 0usize;
        while batch.len() < batch_size && (done_evo + done_rnd + batch.len()) < n_target && attempts < batch_size * 50 {
            attempts += 1;
            let remaining_evo = n_evo.saturating_sub(done_evo + batch.iter().filter(|x| x.1 < 19).count());
            let sc = scheds[(done_evo + done_rnd + batch.len()) % scheds.len()];

            if remaining_evo > 0 {
                let use_w14 = !elite_asts.is_empty() && (done_evo >= 120 || !seed_asts.is_empty()) && rng.gen(7) < 3;
                if use_w14 {
                    let i1 = rng.gen(elite_asts.len());
                    let p2 = if elite_asts.len() >= 2 && rng.gen(3) != 0 { Some(&elite_asts[rng.gen(elite_asts.len())].0) } else { None };
                    if let Some(tm) = weapon14_crossover_or_mutate(&mut rng, &elite_asts[i1].0, p2) {
                        let s = term_to_py_string(&tm);
                        if global_seen_asts.insert(s) {
                            crossover_seq += 1;
                            let nm = format!("w19_xover_{}_{}", sc.name(), crossover_seq);
                            batch.push((nm, 18, sc, tm, None));
                        }
                    }
                } else {
                    let g = if done_evo < 400 || elite_genomes.is_empty() || rng.gen(4) == 0 {
                        rand_genome18(&mut rng)
                    } else {
                        let idx = rng.gen(elite_genomes.len());
                        mutate_genome18(&mut rng, &elite_genomes[idx].0)
                    };
                    let (nm, tm) = build_genome18(&g, sc.name());
                    let s = term_to_py_string(&tm);
                    if global_seen_asts.insert(s) {
                        batch.push((nm, g.family % 18, sc, tm, Some(g)));
                    }
                }
            } else {
                let target_d = (2 + rng.gen(15)) as u32;
                let with_atoms = rng.gen(2) == 0;
                let tm = gen_random_closed_dmax(&mut rng, target_d, with_atoms);
                let s = term_to_py_string(&tm);
                if global_seen_asts.insert(s) {
                    let idx = done_rnd + batch.iter().filter(|x| x.1 == 19).count() + 1;
                    let nm = format!("rnd_d{}_{}_{}", lam_depth(&tm, 0), sc.name(), idx);
                    batch.push((nm, 19, sc, tm, None));
                }
            }
        }
        if batch.is_empty() { break; }

        let chunk_sz = (batch.len() + n_threads - 1) / n_threads;
        let mut batch_res: Vec<(usize, RunRes)> = Vec::with_capacity(batch.len());
        thread::scope(|s| {
            let mut handles = Vec::new();
            for (ci, chunk) in batch.chunks(chunk_sz).enumerate() {
                let base_idx = ci * chunk_sz;
                let h = thread::Builder::new().stack_size(32 * 1024 * 1024).spawn_scoped(s, move || {
                    let mut loc = Vec::with_capacity(chunk.len());
                    for (off, (nm, fam, sc, tm, _)) in chunk.iter().enumerate() {
                        let r = eval_h11(nm, *fam, tm, *sc, mode, max_steps, op_cap, 600, false, true);
                        loc.push((base_idx + off, r));
                    }
                    loc
                }).expect("spawn siege worker");
                handles.push(h);
            }
            for h in handles { batch_res.extend(h.join().expect("join siege worker")); }
        });
        batch_res.sort_by_key(|&(idx, _)| idx);

        for (idx, mut r) in batch_res {
            let (_, fam, _, ref tm, ref g_opt) = batch[idx];
            if fam < 19 { done_evo += 1; } else { done_rnd += 1; }
            let f = (fam as usize).min(N_FAMS - 1);
            fam_counts[f] += 1;
            maxc_hist[c_bucket(r.max_clauses_per_word)] += 1;
            maxc_st_hist[c_bucket(r.max_some_true_per_word)] += 1;
            dc1q_coal_hist[c_bucket(r.max_delta_c1q_coal as usize)] += 1;
            dc1q_raw_hist[c_bucket(r.max_delta_c1q_raw as usize)] += 1;
            dc1cut_coal_hist[c_bucket(r.max_delta_c1cut_coal as usize)] += 1;
            dc1cut_raw_hist[c_bucket(r.max_delta_c1cut_raw as usize)] += 1;
            dst1q_hist[c_bucket(r.max_distinct_st_hit_1q as usize)] += 1;

            if r.max_clauses_per_word > fam_max_c[f] { fam_max_c[f] = r.max_clauses_per_word; }
            if r.max_some_true_per_word > fam_max_st[f] { fam_max_st[f] = r.max_some_true_per_word; }
            if r.max_delta_c1q_coal > fam_max_dc1q[f] { fam_max_dc1q[f] = r.max_delta_c1q_coal; }
            if r.max_delta_c1cut_coal > fam_max_dc1cut[f] { fam_max_dc1cut[f] = r.max_delta_c1cut_coal; }
            if r.max_distinct_st_hit_1q > fam_max_dst1q[f] { fam_max_dst1q[f] = r.max_distinct_st_hit_1q; }
            if r.max_visits_1cut > fam_max_v1cut[f] { fam_max_v1cut[f] = r.max_visits_1cut; }
            if r.max_1q_ops > fam_max_q1[f] { fam_max_q1[f] = r.max_1q_ops; }
            if r.aborted { fam_aborted[f] += 1; aborted += 1; }

            if r.clauses_per_word > max_cpw { max_cpw = r.clauses_per_word; }
            if r.max_clauses_per_word > max_clauses_per_word { max_clauses_per_word = r.max_clauses_per_word; }
            if r.max_some_true_per_word > max_some_true_per_word { max_some_true_per_word = r.max_some_true_per_word; }
            if r.max_underflow_per_word > max_underflow_per_word { max_underflow_per_word = r.max_underflow_per_word; }
            if r.max_delta_c1q_coal > max_dc1q_coal { max_dc1q_coal = r.max_delta_c1q_coal; }
            if r.max_delta_c1q_raw > max_dc1q_raw { max_dc1q_raw = r.max_delta_c1q_raw; }
            if r.max_delta_c1q_total_coal > max_dc1q_tot_coal { max_dc1q_tot_coal = r.max_delta_c1q_total_coal; }
            if r.max_visits_1q > max_visits_1q { max_visits_1q = r.max_visits_1q; }
            if r.max_distinct_st_hit_1q > max_dist_st_hit_1q { max_dist_st_hit_1q = r.max_distinct_st_hit_1q; }
            if r.max_delta_c1cut_coal > max_dc1cut_coal { max_dc1cut_coal = r.max_delta_c1cut_coal; }
            if r.max_delta_c1cut_raw > max_dc1cut_raw { max_dc1cut_raw = r.max_delta_c1cut_raw; }
            if r.max_visits_1cut > max_visits_1cut { max_visits_1cut = r.max_visits_1cut; }
            if r.max_distinct_st_hit_1cut > max_dist_st_hit_1cut { max_dist_st_hit_1cut = r.max_distinct_st_hit_1cut; }
            tot_motif_created += r.motif_clauses_created;
            tot_motif_merges += r.motif_merges;
            if r.rope_nodes > max_rope_nodes { max_rope_nodes = r.rope_nodes; }
            if r.max_rope_height > max_rope_height { max_rope_height = r.max_rope_height; }
            if r.max_rope_runs > max_rope_runs { max_rope_runs = r.max_rope_runs; }
            if r.lcp_memo_size > max_lcp_memo { max_lcp_memo = r.lcp_memo_size; }
            tot_underflow_coal += r.underflow_coalesced_traces;
            tot_interval_merges += r.interval_merges;
            tot_polarized_hits += r.polarized_slice_hits;
            tot_period_halvings += r.period_halvings;
            if r.max_1q_ops > max_1q_ops { max_1q_ops = r.max_1q_ops; }
            if r.unresolved_max_1q > max_unresolved_1q { max_unresolved_1q = r.unresolved_max_1q; }
            if r.ops_per_u > max_ops_per_u { max_ops_per_u = r.ops_per_u; }

            tot_pns += r.pn as u64;
            tot_screen_viol += r.screen_violations;
            tot_screen_counts[0] += r.screen_passive;
            tot_screen_counts[1] += r.screen_distinct;
            tot_screen_counts[2] += r.screen_nopair;
            tot_screen_counts[3] += r.screen_unresolved;

            if let Some(g) = g_opt {
                if elite_genomes.len() < 48 || r.fitness >= elite_genomes.last().unwrap().1 {
                    elite_genomes.push((g.clone(), r.fitness));
                    elite_genomes.sort_by(|a, b| b.1.cmp(&a.1));
                    elite_genomes.truncate(48);
                }
            }
            if fam < 19 && (elite_asts.len() < 64 || r.fitness >= elite_asts.last().unwrap().1) {
                elite_asts.push((tm.clone(), r.fitness));
                elite_asts.sort_by(|a, b| b.1.cmp(&a.1));
                elite_asts.truncate(64);
            }
            let dc1q_key = |x: &RunRes| (x.max_delta_c1q_coal, x.max_distinct_st_hit_1q, x.max_delta_c1q_raw, x.max_some_true_per_word, usize::MAX - x.ast);
            if top_dc1q_champions.len() < 20 || dc1q_key(&r) > dc1q_key(top_dc1q_champions.last().unwrap()) {
                let mut rc = r.clone();
                rc.term_db = term_to_py_string(tm);
                top_dc1q_champions.push(rc);
                top_dc1q_champions.sort_by(|a, b| dc1q_key(b).cmp(&dc1q_key(a)));
                top_dc1q_champions.truncate(20);
            }
            let dc1cut_key = |x: &RunRes| (x.max_delta_c1cut_coal, x.max_delta_c1cut_raw, x.max_distinct_st_hit_1cut, x.max_visits_1cut, usize::MAX - x.ast);
            if top_dc1cut_champions.len() < 20 || dc1cut_key(&r) > dc1cut_key(top_dc1cut_champions.last().unwrap()) {
                let mut rc = r.clone();
                rc.term_db = term_to_py_string(tm);
                top_dc1cut_champions.push(rc);
                top_dc1cut_champions.sort_by(|a, b| dc1cut_key(b).cmp(&dc1cut_key(a)));
                top_dc1cut_champions.truncate(20);
            }
            if top_champions.len() < 25 || r.fitness >= top_champions.last().unwrap().fitness {
                r.term_db = term_to_py_string(tm);
                top_champions.push(r);
                top_champions.sort_by(|a, b| b.fitness.cmp(&a.fitness));
                top_champions.truncate(25);
            }
        }

        let tot_done = done_evo + done_rnd;
        let report_iv = if n_target <= 4000 { 1000 } else { 4000 };
        if tot_done % report_iv < batch.len() || tot_done == n_target {
            println!("  [{} {:5}/{}] {:.1}s | ΔC1cut={}(raw={},dst={},v={}) | ΔC1q={}(raw={},dst={},v={}) | maxC={}(st={}) | motif={} | 1q={} | ab={} sv={}",
                     label, tot_done, n_target, t0.elapsed().as_secs_f64(),
                     max_dc1cut_coal, max_dc1cut_raw, max_dist_st_hit_1cut, max_visits_1cut,
                     max_dc1q_coal, max_dc1q_raw, max_dist_st_hit_1q, max_visits_1q,
                     max_clauses_per_word, max_some_true_per_word, tot_motif_merges,
                     max_1q_ops, aborted, tot_screen_viol);
        }
    }

    CampaignSummary {
        label: label.to_string(), evaluated: done_evo + done_rnd, wall_s: t0.elapsed().as_secs_f64(),
        max_cpw, max_clauses_per_word, max_some_true_per_word, max_underflow_per_word,
        max_dc1q_coal, max_dc1q_raw, max_dc1q_tot_coal, max_visits_1q, max_dist_st_hit_1q,
        max_dc1cut_coal, max_dc1cut_raw, max_visits_1cut, max_dist_st_hit_1cut,
        tot_motif_created, tot_motif_merges,
        max_rope_nodes, max_rope_height, max_rope_runs, max_lcp_memo,
        tot_underflow_coal, tot_interval_merges, tot_polarized_hits, tot_period_halvings,
        max_1q_ops, max_unresolved_1q, max_ops_per_u,
        maxc_hist, maxc_st_hist, dc1q_coal_hist, dc1q_raw_hist, dc1cut_coal_hist, dc1cut_raw_hist, dst1q_hist,
        aborted, tot_pns, tot_screen_viol, tot_screen_counts,
        fam_counts, fam_max_c, fam_max_st, fam_max_dc1q, fam_max_dc1cut, fam_max_dst1q, fam_max_v1cut, fam_max_q1, fam_aborted,
        top_champions, top_dc1q_champions, top_dc1cut_champions,
    }
}

fn write_campaign_json(w: &mut BufWriter<File>, c: &CampaignSummary, trailing_comma: bool) {
    writeln!(w, "    \"{}\": {{", c.label).unwrap();
    writeln!(w, "      \"evaluated\": {}, \"wall_s\": {:.3}, \"total_pns\": {},", c.evaluated, c.wall_s, c.tot_pns).unwrap();
    writeln!(w, "      \"max_clauses_per_word\": {:.3}, \"max_single_word_clauses\": {}, \"max_some_true_clauses\": {}, \"max_underflow_clauses\": {},",
             c.max_cpw, c.max_clauses_per_word, c.max_some_true_per_word, c.max_underflow_per_word).unwrap();
    writeln!(w, "      \"max_delta_c1q_coal\": {}, \"max_delta_c1q_raw\": {}, \"max_delta_c1q_total_coal\": {}, \"max_visits_1q\": {}, \"max_distinct_st_hit_1q\": {},",
             c.max_dc1q_coal, c.max_dc1q_raw, c.max_dc1q_tot_coal, c.max_visits_1q, c.max_dist_st_hit_1q).unwrap();
    writeln!(w, "      \"max_delta_c1cut_coal\": {}, \"max_delta_c1cut_raw\": {}, \"max_visits_1cut\": {}, \"max_distinct_st_hit_1cut\": {},",
             c.max_dc1cut_coal, c.max_dc1cut_raw, c.max_visits_1cut, c.max_dist_st_hit_1cut).unwrap();
    writeln!(w, "      \"total_motif_clauses_created\": {}, \"total_motif_merges\": {},", c.tot_motif_created, c.tot_motif_merges).unwrap();
    writeln!(w, "      \"max_rope_nodes\": {}, \"max_rope_height\": {}, \"max_rope_runs\": {}, \"max_lcp_memo\": {},",
             c.max_rope_nodes, c.max_rope_height, c.max_rope_runs, c.max_lcp_memo).unwrap();
    writeln!(w, "      \"total_underflow_coalesced_traces\": {}, \"total_interval_merges\": {}, \"total_polarized_slice_hits\": {}, \"total_period_halvings\": {},",
             c.tot_underflow_coal, c.tot_interval_merges, c.tot_polarized_hits, c.tot_period_halvings).unwrap();
    writeln!(w, "      \"max_1q_ops\": {}, \"max_unresolved_1q\": {}, \"max_ops_per_u\": {:.2},", c.max_1q_ops, c.max_unresolved_1q, c.max_ops_per_u).unwrap();
    writeln!(w, "      \"maxC_histogram\": {},", hist_to_json(&c.maxc_hist)).unwrap();
    writeln!(w, "      \"maxC_someTrue_histogram\": {},", hist_to_json(&c.maxc_st_hist)).unwrap();
    writeln!(w, "      \"delta_c1q_coal_histogram\": {},", hist_to_json(&c.dc1q_coal_hist)).unwrap();
    writeln!(w, "      \"delta_c1q_raw_histogram\": {},", hist_to_json(&c.dc1q_raw_hist)).unwrap();
    writeln!(w, "      \"delta_c1cut_coal_histogram\": {},", hist_to_json(&c.dc1cut_coal_hist)).unwrap();
    writeln!(w, "      \"delta_c1cut_raw_histogram\": {},", hist_to_json(&c.dc1cut_raw_hist)).unwrap();
    writeln!(w, "      \"distinct_st_hit_1q_histogram\": {},", hist_to_json(&c.dst1q_hist)).unwrap();
    writeln!(w, "      \"aborted\": {}, \"screen_violations\": {},", c.aborted, c.tot_screen_viol).unwrap();
    writeln!(w, "      \"screen_counts\": {{\"passive\":{},\"distinct\":{},\"no-pair\":{},\"unresolved\":{}}},",
             c.tot_screen_counts[0], c.tot_screen_counts[1], c.tot_screen_counts[2], c.tot_screen_counts[3]).unwrap();
    writeln!(w, "      \"family_summary\": [").unwrap();
    for f in 0..N_FAMS {
        let cm = if f + 1 < N_FAMS { "," } else { "" };
        writeln!(w, "        {{\"family\":{},\"count\":{},\"max_C\":{},\"max_C_someTrue\":{},\"max_dc1q\":{},\"max_dc1cut\":{},\"max_dst1q\":{},\"max_v1cut\":{},\"max_1q\":{},\"aborted\":{}}}{}",
                 f, c.fam_counts[f], c.fam_max_c[f], c.fam_max_st[f],
                 c.fam_max_dc1q[f], c.fam_max_dc1cut[f], c.fam_max_dst1q[f], c.fam_max_v1cut[f],
                 c.fam_max_q1[f], c.fam_aborted[f], cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"top_champions\": [").unwrap();
    for (i, r) in c.top_champions.iter().enumerate() {
        let cm = if i + 1 < c.top_champions.len() { "," } else { "" };
        writeln!(w, "        {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"top_dc1q_champions\": [").unwrap();
    for (i, r) in c.top_dc1q_champions.iter().enumerate() {
        let cm = if i + 1 < c.top_dc1q_champions.len() { "," } else { "" };
        writeln!(w, "        {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"top_dc1cut_champions\": [").unwrap();
    for (i, r) in c.top_dc1cut_champions.iter().enumerate() {
        let cm = if i + 1 < c.top_dc1cut_champions.len() { "," } else { "" };
        writeln!(w, "        {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "      ]").unwrap();
    writeln!(w, "    }}{}", if trailing_comma { "," } else { "" }).unwrap();
}

fn load_seed_asts(path_opt: Option<&str>) -> Vec<Term> {
    let mut out = Vec::new();
    out.push(parse_term_json(STAIR59_JSON));
    for mode in 0u8..8 {
        out.push(fam17_weapon19_single_query_multivisit_hunter(4, 2, mode, 0, mode % 6, mode % 5));
        out.push(fam16_weapon18_comb_cross_maxc_sometrue(5, 2, mode, 0, mode % 6, mode % 5));
    }
    if let Some(p) = path_opt {
        if let Ok(txt) = fs::read_to_string(p) {
            for line in txt.lines() {
                let l = line.trim();
                if l.is_empty() || l.starts_with('#') { continue; }
                out.push(parse_term_json(l));
            }
        }
    }
    out
}

fn run_siege_cmd(
    mode_str: &str, out_json: &str,
    n_sedpn: usize, n_fifo: usize, n_lifo: usize, n_outer: usize, n_rnd: usize,
    seeds_path: Option<&str>,
) {
    let t_all = Instant::now();
    let mode = H11Mode::from_str(mode_str);
    let max_steps = 1_000usize;
    let op_cap = 500_000u64;
    let seed_asts = load_seed_asts(seeds_path);
    println!("[Track 74B1 Highway #11 ΔC_1q/ΔC_1cut Hunter] mode={} | targets: se_dpn={}, fifo={}, lifo={}, outer={}, rnd_d2_16={} (total={}) | pre-seeds={}",
             mode.name(), n_sedpn, n_fifo, n_lifo, n_outer, n_rnd,
             n_sedpn + n_fifo + n_lifo + n_outer + n_rnd, seed_asts.len());

    let mut global_seen: HashSet<String> = HashSet::with_capacity(n_sedpn + n_fifo + n_lifo + n_outer + n_rnd + 4096);
    let c_sedpn = run_campaign("se_dpn_20k", &[Sched::SeDpn], mode, n_sedpn, 0, max_steps, op_cap, 0x74B1_5ED0_CAFE_0001, &seed_asts, &mut global_seen);
    let c_fifo  = run_campaign("fifo_20k", &[Sched::Fifo], mode, n_fifo, 0, max_steps, op_cap, 0x74B1_F1F0_BEEF_0002, &seed_asts, &mut global_seen);
    let c_lifo  = run_campaign("xsched_lifo_4k", &[Sched::Lifo], mode, n_lifo, 0, max_steps, op_cap, 0x74B1_11F0_DEAD_0003, &seed_asts, &mut global_seen);
    let c_outer = run_campaign("xsched_outer_4k", &[Sched::Outer], mode, n_outer, 0, max_steps, op_cap, 0x74B1_007E_C0DE_0004, &seed_asts, &mut global_seen);
    let c_rnd   = run_campaign("xsched_random_d2_16_2k", &[Sched::SeDpn, Sched::Fifo, Sched::Lifo, Sched::Outer], mode, n_rnd, n_rnd, max_steps, op_cap, 0x74B1_BA5E_D00D_0005, &[], &mut global_seen);

    let all_camps = [&c_sedpn, &c_fifo, &c_lifo, &c_outer, &c_rnd];
    let total_eval: usize = all_camps.iter().map(|c| c.evaluated).sum();
    let total_pns: u64 = all_camps.iter().map(|c| c.tot_pns).sum();
    let total_aborts: usize = all_camps.iter().map(|c| c.aborted).sum();
    let total_sv: u64 = all_camps.iter().map(|c| c.tot_screen_viol).sum();
    let global_max_c = all_camps.iter().map(|c| c.max_clauses_per_word).max().unwrap_or(0);
    let global_max_st = all_camps.iter().map(|c| c.max_some_true_per_word).max().unwrap_or(0);
    let global_max_dc1q_coal = all_camps.iter().map(|c| c.max_dc1q_coal).max().unwrap_or(0);
    let global_max_dc1q_raw = all_camps.iter().map(|c| c.max_dc1q_raw).max().unwrap_or(0);
    let global_max_dc1q_tot = all_camps.iter().map(|c| c.max_dc1q_tot_coal).max().unwrap_or(0);
    let global_max_v1q = all_camps.iter().map(|c| c.max_visits_1q).max().unwrap_or(0);
    let global_max_dst1q = all_camps.iter().map(|c| c.max_dist_st_hit_1q).max().unwrap_or(0);
    let global_max_dc1cut_coal = all_camps.iter().map(|c| c.max_dc1cut_coal).max().unwrap_or(0);
    let global_max_dc1cut_raw = all_camps.iter().map(|c| c.max_dc1cut_raw).max().unwrap_or(0);
    let global_max_v1cut = all_camps.iter().map(|c| c.max_visits_1cut).max().unwrap_or(0);
    let global_max_dst1cut = all_camps.iter().map(|c| c.max_dist_st_hit_1cut).max().unwrap_or(0);
    let total_motif_created: u64 = all_camps.iter().map(|c| c.tot_motif_created).sum();
    let total_motif_merges: u64 = all_camps.iter().map(|c| c.tot_motif_merges).sum();
    let global_max_runs = all_camps.iter().map(|c| c.max_rope_runs).max().unwrap_or(0);
    let global_max_1q = all_camps.iter().map(|c| c.max_1q_ops).max().unwrap_or(0);

    let mut global_maxc_hist = [0usize; 13];
    let mut global_maxc_st_hist = [0usize; 13];
    let mut global_dc1q_coal_hist = [0usize; 13];
    let mut global_dc1q_raw_hist = [0usize; 13];
    let mut global_dc1cut_coal_hist = [0usize; 13];
    let mut global_dc1cut_raw_hist = [0usize; 13];
    let mut global_dst1q_hist = [0usize; 13];
    for c in &all_camps {
        for i in 0..13 {
            global_maxc_hist[i] += c.maxc_hist[i];
            global_maxc_st_hist[i] += c.maxc_st_hist[i];
            global_dc1q_coal_hist[i] += c.dc1q_coal_hist[i];
            global_dc1q_raw_hist[i] += c.dc1q_raw_hist[i];
            global_dc1cut_coal_hist[i] += c.dc1cut_coal_hist[i];
            global_dc1cut_raw_hist[i] += c.dc1cut_raw_hist[i];
            global_dst1q_hist[i] += c.dst1q_hist[i];
        }
    }
    let total_wall = t_all.elapsed().as_secs_f64();

    let mut global_top: Vec<RunRes> = Vec::new();
    let mut global_top_dc1q: Vec<RunRes> = Vec::new();
    let mut global_top_dc1cut: Vec<RunRes> = Vec::new();
    for c in &all_camps {
        global_top.extend(c.top_champions.iter().cloned());
        global_top_dc1q.extend(c.top_dc1q_champions.iter().cloned());
        global_top_dc1cut.extend(c.top_dc1cut_champions.iter().cloned());
    }
    global_top.sort_by(|a, b| b.fitness.cmp(&a.fitness));
    global_top.truncate(40);
    global_top_dc1q.sort_by(|a, b| {
        (b.max_delta_c1q_coal, b.max_distinct_st_hit_1q, b.max_delta_c1q_raw, b.max_some_true_per_word, usize::MAX - b.ast)
            .cmp(&(a.max_delta_c1q_coal, a.max_distinct_st_hit_1q, a.max_delta_c1q_raw, a.max_some_true_per_word, usize::MAX - a.ast))
    });
    global_top_dc1q.truncate(30);
    global_top_dc1cut.sort_by(|a, b| {
        (b.max_delta_c1cut_coal, b.max_delta_c1cut_raw, b.max_distinct_st_hit_1cut, b.max_visits_1cut, usize::MAX - b.ast)
            .cmp(&(a.max_delta_c1cut_coal, a.max_delta_c1cut_raw, a.max_distinct_st_hit_1cut, a.max_visits_1cut, usize::MAX - a.ast))
    });
    global_top_dc1cut.truncate(30);

    println!("\n=== [Track 74B1 Highway #11 Hunter COMPLETE] unique={} | mode={} | wall={:.2}s | PNs={} | aborts={} | sv={} ===",
             total_eval, mode.name(), total_wall, total_pns, total_aborts, total_sv);
    println!("  GLOBAL MAX: ΔC1cut={}(raw={},dst={},v={}) | ΔC1q={}(raw={},tot={},dst={},v={}) | maxC={}(st={}) | motif={}({}) | 1q={}",
             global_max_dc1cut_coal, global_max_dc1cut_raw, global_max_dst1cut, global_max_v1cut,
             global_max_dc1q_coal, global_max_dc1q_raw, global_max_dc1q_tot, global_max_dst1q, global_max_v1q,
             global_max_c, global_max_st, total_motif_merges, total_motif_created, global_max_1q);
    for c in &all_camps {
        println!("  {:24}: n={:5} ΔC1cut={:2}(raw={:2},dst={:2},v={:4}) ΔC1q={:2}(raw={:2},dst={:2},v={:4}) maxC={:2}(st={:2}) motif={:7} 1q={:6} ab={:2} ({:.1}s)",
                 c.label, c.evaluated, c.max_dc1cut_coal, c.max_dc1cut_raw, c.max_dist_st_hit_1cut, c.max_visits_1cut,
                 c.max_dc1q_coal, c.max_dc1q_raw, c.max_dist_st_hit_1q, c.max_visits_1q,
                 c.max_clauses_per_word, c.max_some_true_per_word, c.tot_motif_merges, c.max_1q_ops, c.aborted, c.wall_s);
    }

    let file = File::create(out_json).expect("create siege json");
    let mut w = BufWriter::new(file);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"track\": \"74B1\",").unwrap();
    writeln!(w, "  \"mode\": \"{}\",", mode.name()).unwrap();
    writeln!(w, "  \"max_steps\": {}, \"op_cap\": {},", max_steps, op_cap).unwrap();
    writeln!(w, "  \"total_unique_terms\": {}, \"total_pns\": {}, \"total_aborts\": {}, \"total_screen_violations\": {},",
             total_eval, total_pns, total_aborts, total_sv).unwrap();
    writeln!(w, "  \"global_maxC\": {}, \"global_maxC_someTrue\": {},", global_max_c, global_max_st).unwrap();
    writeln!(w, "  \"global_max_delta_c1q_coal\": {}, \"global_max_delta_c1q_raw\": {}, \"global_max_delta_c1q_total_coal\": {}, \"global_max_visits_1q\": {}, \"global_max_distinct_st_hit_1q\": {},",
             global_max_dc1q_coal, global_max_dc1q_raw, global_max_dc1q_tot, global_max_v1q, global_max_dst1q).unwrap();
    writeln!(w, "  \"global_max_delta_c1cut_coal\": {}, \"global_max_delta_c1cut_raw\": {}, \"global_max_visits_1cut\": {}, \"global_max_distinct_st_hit_1cut\": {},",
             global_max_dc1cut_coal, global_max_dc1cut_raw, global_max_v1cut, global_max_dst1cut).unwrap();
    writeln!(w, "  \"total_motif_clauses_created\": {}, \"total_motif_merges\": {},", total_motif_created, total_motif_merges).unwrap();
    writeln!(w, "  \"global_max_rope_runs\": {}, \"global_max_1q\": {}, \"wall_s\": {:.3},",
             global_max_runs, global_max_1q, total_wall).unwrap();
    writeln!(w, "  \"global_maxC_histogram\": {},", hist_to_json(&global_maxc_hist)).unwrap();
    writeln!(w, "  \"global_maxC_someTrue_histogram\": {},", hist_to_json(&global_maxc_st_hist)).unwrap();
    writeln!(w, "  \"global_delta_c1q_coal_histogram\": {},", hist_to_json(&global_dc1q_coal_hist)).unwrap();
    writeln!(w, "  \"global_delta_c1q_raw_histogram\": {},", hist_to_json(&global_dc1q_raw_hist)).unwrap();
    writeln!(w, "  \"global_delta_c1cut_coal_histogram\": {},", hist_to_json(&global_dc1cut_coal_hist)).unwrap();
    writeln!(w, "  \"global_delta_c1cut_raw_histogram\": {},", hist_to_json(&global_dc1cut_raw_hist)).unwrap();
    writeln!(w, "  \"global_distinct_st_hit_1q_histogram\": {},", hist_to_json(&global_dst1q_hist)).unwrap();
    writeln!(w, "  \"campaigns\": {{").unwrap();
    for (idx, c) in all_camps.iter().enumerate() {
        write_campaign_json(&mut w, c, idx + 1 < all_camps.len());
    }
    writeln!(w, "  }},").unwrap();
    writeln!(w, "  \"top40_global_champions\": [").unwrap();
    for (i, r) in global_top.iter().enumerate() {
        let cm = if i + 1 < global_top.len() { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"top30_global_delta1q_champions\": [").unwrap();
    for (i, r) in global_top_dc1q.iter().enumerate() {
        let cm = if i + 1 < global_top_dc1q.len() { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"top30_global_delta1cut_champions\": [").unwrap();
    for (i, r) in global_top_dc1cut.iter().enumerate() {
        let cm = if i + 1 < global_top_dc1cut.len() { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "  ]").unwrap();
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
    println!("Saved: {}", out_json);
    assert_eq!(total_sv, 0);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage:");
        eprintln!("  highway11_50k_delta1q_hunter selftest");
        eprintln!("  highway11_50k_delta1q_hunter bench <in.tsv> <out.json> [nomotif]");
        eprintln!("  highway11_50k_delta1q_hunter siege <H11_ScreenFast|H11_FullAudit> <out.json> [n_se=20000] [n_fi=20000] [n_li=4000] [n_ou=4000] [n_rnd=2000] [seeds.txt]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "selftest" => run_selftest(),
        "bench" => {
            assert!(args.len() >= 4, "bench requires <in.tsv> <out.json>");
            let enable_motif = args.get(4).map(|s| s.as_str() != "nomotif").unwrap_or(true);
            run_bench_cmd(&args[2], &args[3], enable_motif);
        }
        "siege" => {
            assert!(args.len() >= 4, "siege requires <mode> <out.json>");
            let n_se = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(20_000);
            let n_fi = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(20_000);
            let n_li = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(4_000);
            let n_ou = args.get(7).and_then(|s| s.parse().ok()).unwrap_or(4_000);
            let n_rn = args.get(8).and_then(|s| s.parse().ok()).unwrap_or(2_000);
            let seeds = args.get(9).map(|s| s.as_str());
            run_siege_cmd(&args[2], &args[3], n_se, n_fi, n_li, n_ou, n_rn, seeds);
        }
        other => panic!("unknown subcommand: {}", other),
    }
}
