#![forbid(unsafe_code)]
//! Sprint 72 — Track 72D1: Highway #10 (`SLP-Rope SpineClause Dyck-DT` — Persistent Hash-Consed
//! Balanced AVL/SLP Binary Rope `RopeStore` with 100% Deterministic Zero-Collision Substring
//! Equality + Canonical Single-Rope `SpineClause` + O(1) Persistent PR #10 `screen` Arena)
//! Compiled Safe-Rust (`-C opt-level=3`, ZERO `unsafe`, ZERO external crates) 30,000-Term Siege
//! + NEW Weapon 17 (`AntiH10_MaxC_ClauseExplosion`)!
//!
//! Strictly isolated inside:
//!   `sprint_72/04_highway10_slp_rope_spineclause_and_maxc_siege/`
//!
//! Compile:
//!   `rustc -C opt-level=3 -C codegen-units=4 highway10_slp_siege.rs -o highway10_slp_siege.exe`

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
// 2. ALL 16 PARAMETRIC WEAPON FAMILIES (`F0..F14` + NEW WEAPON 17 `F15`!)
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

/// **NEW WEAPON 17 (`Fam 15`): `AntiH10_MaxC_ClauseExplosion`**
/// Explicitly engineered to attack Highway #10 (`SLP-Rope SpineClause Dyck-DT`) by trying to force:
///   1. Exponential clause-table growth (`maxC = Ω(2^k)`) on a SINGLE shared wire `w`, OR
///   2. Non-periodic shifted SLP drift (`exact_eq_sub` stress) via Thue-Morse/Fibonacci/BFLW commutators!
/// 6 Surgical Sub-Modes:
///   Mode 0 (`Nested_IfElse_Multiplexer`): `k`-bit Church-boolean decision tree applying ONE shared bridge wire `W` to `2^k` distinct `0`/`1` stack prefixes!
///   Mode 1 (`BFLW_TQBF_CommutatorTree`): Nested `[g_k, [g_{k-1}, ... [g_1, h]...]]` commutator trees forcing `2^k` parity branches on shared wires!
///   Mode 2 (`MultiBranch_PN_Discriminator`): Converges `k` distinct `LN` cuts with differing `raise0` thresholds (`0^0 1, 0^1 1, ..., 0^k`) into ONE shared `PN` bridge!
///   Mode 3 (`BinaryCounter_CarryRipple`): `k`-bit Church binary counter incremented `2^k` times via `C2^k` feeding a single shared transducer!
///   Mode 4 (`ThueMorse_Morphism_Drift`): Non-periodic Thue-Morse / Fibonacci alternating `0`/`1` bridge morphisms with level-dependent shifts!
///   Mode 5 (`TC_S1Grow_SelfApp_MaxC`): Amplifies `TC_S1Grow`'s multi-clause `C4(C4)` overlap (`maxC = 6` in H9!) with `C2_self`, `S`, and `evo1563_kernel`!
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
            // Mode 0: Nested If/Else Multiplexer feeding ONE shared bridge wire `W` across 2^k prefix paths!
            // Shared target wire W = λx. G0 (E (G1 (FC x)))
            let w_shared = lam(app(lb.var("G0", 1), app(lb.var("E", 1), app(lb.var("G1", 1), app(lb.var("FC", 1), Term::Var(0))))));
            lb.push("W", w_shared);
            // Branching step: B_step(f) = λx. (f (E x)) (f (BA x))  -> doubles distinct input prefixes into f!
            let bstep = lams(2, app(
                app(Term::Var(1), app(lb.var("E", 2), Term::Var(0))),
                app(Term::Var(1), app(lb.var("BA", 2), Term::Var(0))),
            ));
            lb.push("BS", bstep);
            // Apply BS^{k_cap} to W, then wrap in D/C2/CS2 to trigger PN comparisons on all 2^k branches!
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
            // Mode 1: BFLW TQBF Commutator Tree `[a, b] = λx. a (b (a^{-1} (b^{-1} x)))`!
            let comm = lams(4, app(Term::Var(3), app(Term::Var(2), app(Term::Var(1), app(Term::Var(0), Term::Var(3))))));
            lb.push("CM", comm);
            lb.push("T0", lam(app(lb.var("G0", 1), app(lb.var("GI", 1), Term::Var(0)))));
            for i in 1..=k_cap {
                let tp = lb.var(&format!("T{}", i - 1), 1);
                let gi = if (i & 1) == 0 { lb.var("G0", 1) } else { lb.var("G1", 1) };
                let ti = lam(app(
                    app(gi.clone(), app(tp.clone(), app(lb.var("GI", 1), app(lb.var("FC", 1), Term::Var(0))))),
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
            // Mode 2: MultiBranch PN Discriminator — converge k distinct raise0-shifted LN cuts into ONE shared wire!
            let shared = lam(app(lb.var("G0", 1), app(lb.var("BA", 1), app(lb.var("G1", 1), Term::Var(0)))));
            lb.push("SH", shared);
            // Build k-way fan tuple of distinct depths `0^0, 0^1, ..., 0^{k-1}` all calling SH!
            let mut acc = app(lb.var("SH", 1), Term::Var(0));
            for depth_i in 1..=k_cap {
                // Shift by `depth_i` nested `E`s + lambda barrier!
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
            // Mode 3: Church Binary Counter / Carry-Ripple Transducer driving a shared wire through 2^k states!
            let pair = lams(3, apps(Term::Var(0), &[Term::Var(2), Term::Var(1)]));
            let b0 = lams(2, Term::Var(1)); // bit 0
            let b1 = lams(2, Term::Var(0)); // bit 1
            lb.push_closed("PAIR", &pair);
            lb.push_closed("B0", &b0);
            lb.push_closed("B1", &b1);
            // Shared probe wire evaluated on EVERY counter state!
            lb.push("PR", lam(app(lb.var("G0", 1), app(lb.var("E", 1), app(lb.var("BA", 1), Term::Var(0))))));
            // Counter step on `(bit, rest)` + probe invocation:
            // INC(p) = p (λb. λr. b (PAIR B1 (PR r)) (PAIR B0 (INC_inner r)))
            let step_bit = lams(3, apps(Term::Var(1), &[
                apps(lb.var("PAIR", 3), &[lb.var("B1", 3), app(lb.var("PR", 3), Term::Var(0))]),
                apps(lb.var("PAIR", 3), &[lb.var("B0", 3), app(Term::Var(2), app(lb.var("FC", 3), Term::Var(0)))]),
            ]));
            lb.push("SB", step_bit);
            let mut inc = lam(app(Term::Var(0), app(lb.var("SB", 1), lb.var("PR", 1))));
            for _ in 0..k_cap {
                inc = lam(app(Term::Var(0), app(lb.var("SB", 1), lift_db(&inc, 1))));
            }
            lb.push("INC", inc);
            // Start state = nested PAIRs of B0, run C4(INC) or CS2(INC)!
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
            // Mode 4: Non-Periodic Thue-Morse / Fibonacci Alternating Bridge Morphism with Shifted Drift!
            // A_i = A_{i-1} ; E ; B_{i-1} ; BA
            // B_i = B_{i-1} ; FC ; A_{i-1} ; L(A_{i-1})
            lb.push("A0", lam(app(lb.var("G0", 1), app(lb.var("BA", 1), Term::Var(0)))));
            lb.push("B0", lam(app(lb.var("G1", 1), app(lb.var("FC", 1), Term::Var(0)))));
            for i in 1..=k_cap {
                let ap = lb.var(&format!("A{}", i - 1), 1);
                let bp = lb.var(&format!("B{}", i - 1), 1);
                let ai = lam(app(ap, app(lb.var("E", 1), app(bp, app(lb.var("BA", 1), Term::Var(0))))));
                lb.push(&format!("A{}", i), ai);
                let ap2 = lb.var(&format!("A{}", i - 1), 1);
                let bp2 = lb.var(&format!("B{}", i - 1), 1);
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
            // Mode 5: TC_S1Grow + C2_self + S-combinator Multi-Clause Amplifier!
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

// =============================================================================
// 2B. WEAPON 14 (Fam 16): FREE-AST SUBTREE CROSSOVER & MUTATOR + RANDOM d_max=2..14 (Fam 17)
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

    let op_kind = if p2.is_some() { rng.gen(7) } else { 2 + rng.gen(5) };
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
                    if sz >= 2 && sz <= 120 { compat.push(idx); }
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
        _ => {
            let a = lift_db(&atoms[rng.gen(atoms.len())], site_d);
            let b = lift_db(&atoms[rng.gen(atoms.len())], site_d);
            app(a, b)
        }
    };

    let cand = replace_at_path(p1, site_path, new_sub);
    if is_closed(&cand) && ast_size(&cand) <= 550 && lam_depth(&cand, 0) <= 45 {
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
        comb_c2(), comb_c3(), comb_s(), comb_l_op(), comb_exp(), comb_fc(), comb_d(), comb_i(),
        comb_b_alt(), comb_clos_escape(), comb_bump_bf1(), comb_bump_bf2(), comb_bump_bf1_inv(),
        comb_bouncing_a(), comb_ut_s509(),
    ];
    let mut t = atoms[rng.gen(atoms.len())].clone();
    let n_apps = 3 + rng.gen(6);
    for _ in 0..n_apps {
        let a = atoms[rng.gen(atoms.len())].clone();
        t = if rng.gen(3) == 0 { app(a, t) } else { app(t, a) };
    }
    let cur_d = lam_depth(&t, 0) as u32;
    if cur_d < target_dmax {
        let pad = (target_dmax - cur_d).min(8);
        for _ in 0..pad {
            t = app(lam(app(lift_db(&t, 1), Term::Var(0))), comb_i());
        }
    }
    debug_assert!(is_closed(&t));
    t
}

// =============================================================================
// 3. HIGHWAY #10 (`SLP-Rope SpineClause Dyck-DT`): DETERMINISTIC AVL-SLP ROPE STORE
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

struct RopeStore {
    nodes: Vec<RopeNode>,
    run_intern: HashMap<(u8, u128), u32>,
    cat_intern: HashMap<(u32, u32), u32>,
    exact_eq_cache: HashSet<(u32, u128, u32, u128, u128)>,
    inv_bm1: u64,
    ops: u64,
    op_cap: u64,
    time_cap_ms: u128,
    t0: Instant,
    max_height: u16,
    max_bits: u128,
    max_runs: u64,
    aborted: bool,
}

impl RopeStore {
    fn new(op_cap: u64, time_cap_ms: u128, t0: Instant) -> Self {
        let empty = RopeNode {
            is_run: true, bit: 2, left: 0, right: 0, len: 0, runs: 0,
            first_sym: 2, first_cnt: 0, last_sym: 2, last_cnt: 0,
            height: 0, h1: 0, pow_b: 1,
        };
        let inv_bm1 = pow_m61(BASE_H - 1, (M61 - 2) as u128);
        RopeStore {
            nodes: vec![empty],
            run_intern: HashMap::with_capacity(256),
            cat_intern: HashMap::with_capacity(1024),
            exact_eq_cache: HashSet::with_capacity(1024),
            inv_bm1,
            ops: 0, op_cap, time_cap_ms, t0,
            max_height: 0, max_bits: 0, max_runs: 0,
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

    /// 100% DETERMINISTIC ZERO-COLLISION substring equality check `a[oa..oa+ln) == b[ob..ob+ln)`.
    /// NEVER accepts on hash equality alone! Uses Karp-Rabin `hash_slice` ONLY as a sound O(log N) reject filter.
    fn exact_eq_sub(&mut self, mut a: u32, mut oa: u128, mut b: u32, mut ob: u128, ln: u128) -> bool {
        if ln == 0 { return true; }
        if self.aborted { return false; }
        if a == b && oa == ob { return true; }
        let mut na = self.nodes[a as usize];
        let mut nb = self.nodes[b as usize];
        if na.is_run && nb.is_run { return na.bit == nb.bit; }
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
        if oa == 0 && ob == 0 && na.first_sym != nb.first_sym { return false; }
        // Fast O(1) run-vs-uniform check
        if na.is_run && nb.first_cnt == nb.len { return na.bit == nb.first_sym; }
        if nb.is_run && na.first_cnt == na.len { return nb.bit == na.first_sym; }
        // Sound O(log N) Karp-Rabin reject filter
        let ha = self.hash_slice(a, oa, ln).0;
        if self.aborted { return false; }
        let hb = self.hash_slice(b, ob, ln).0;
        if self.aborted || ha != hb { return false; }
        if !self.bump(1) { return false; }

        let ok = if !na.is_run && (nb.is_run || na.height >= nb.height) {
            let llen = self.nodes[na.left as usize].len;
            if oa + ln <= llen {
                self.exact_eq_sub(na.left, oa, b, ob, ln)
            } else if oa >= llen {
                self.exact_eq_sub(na.right, oa - llen, b, ob, ln)
            } else {
                let mid = llen - oa;
                self.exact_eq_sub(na.left, oa, b, ob, mid) && self.exact_eq_sub(na.right, 0, b, ob + mid, ln - mid)
            }
        } else {
            let llen = self.nodes[nb.left as usize].len;
            if ob + ln <= llen {
                self.exact_eq_sub(a, oa, nb.left, ob, ln)
            } else if ob >= llen {
                self.exact_eq_sub(a, oa, nb.right, ob - llen, ln)
            } else {
                let mid = llen - ob;
                self.exact_eq_sub(a, oa, nb.left, ob, mid) && self.exact_eq_sub(a, oa + mid, nb.right, 0, ln - mid)
            }
        };
        if ok && !self.aborted && self.exact_eq_cache.len() < 250_000 {
            self.exact_eq_cache.insert(key);
        }
        ok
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

    #[inline]
    fn eq_rope(&mut self, a: u32, b: u32) -> bool {
        if a == b { return true; }
        let la = self.nodes[a as usize].len;
        if la != self.nodes[b as usize].len { return false; }
        self.exact_eq_sub(a, 0, b, 0, la)
    }
}

#[derive(Clone, Copy, Debug)]
struct SpineClause {
    req_rope: u32,
    ub_rem: u128, // 0 = None
    need_eof: bool,
    out_some: bool,
    out_rope: u32,
    out_is_eof: bool,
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
        WordCache {
            clauses: Vec::with_capacity(2),
            indexed: false,
            idx_bit0: Vec::new(),
            idx_bit1: Vec::new(),
            idx_eof: Vec::new(),
            idx_any: Vec::new(),
        }
    }

    #[inline]
    fn classify_clause(rs: &RopeStore, cl: &SpineClause) -> u8 {
        if cl.req_rope != 0 { return rs.first_sym(cl.req_rope); } // 0 or 1
        if cl.need_eof { return 2; }
        3
    }

    fn push_clause(&mut self, rs: &RopeStore, cl: SpineClause) {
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
    }
}

#[derive(Clone, Copy)]
struct RopeCursor {
    rem_x: u32,
    req_rope: u32,
    ub_rem: u128,
    need_eof: bool,
}

impl RopeCursor {
    #[inline]
    fn new(x: u32) -> Self { RopeCursor { rem_x: x, req_rope: 0, ub_rem: 0, need_eof: false } }

    #[inline]
    fn diff_since(&self, rs: &mut RopeStore, snap: RopeCursor) -> (u32, bool) {
        let old_len = rs.len(snap.req_rope);
        (rs.suffix(self.req_rope, old_len), self.need_eof)
    }

    fn demand_prefix(&mut self, rs: &mut RopeStore, need: u32) -> bool {
        if need == 0 { return true; }
        if !rs.is_prefix(self.rem_x, need) { return false; }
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
        }
        true
    }

    fn demand_zeros_ge(&mut self, rs: &mut RopeStore, k: u128) -> bool {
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
        if self.ub_rem == 0 || k < self.ub_rem { self.ub_rem = k; }
        false
    }

    fn demand_zeros_lt(&mut self, rs: &RopeStore, k: u128) -> bool {
        if rs.leading_zeros(self.rem_x) < k {
            if self.ub_rem == 0 || k < self.ub_rem { self.ub_rem = k; }
            return true;
        }
        false
    }

    fn demand_eof(&mut self) -> bool {
        if self.rem_x == 0 {
            self.ub_rem = 0;
            self.need_eof = true;
            return true;
        }
        false
    }

    fn demand_peek(&mut self, rs: &mut RopeStore) -> u8 {
        if self.rem_x == 0 {
            self.ub_rem = 0;
            self.need_eof = true;
            return 2;
        }
        let b = rs.first_sym(self.rem_x);
        self.rem_x = rs.suffix(self.rem_x, 1);
        let r1 = rs.mk_run(b, 1);
        self.req_rope = rs.concat(self.req_rope, r1);
        if b == 0 {
            if self.ub_rem > 0 { self.ub_rem -= 1; }
            0
        } else {
            self.ub_rem = 0;
            1
        }
    }
}

struct Highway10Engine {
    rs: RopeStore,
    caches: HashMap<i32, WordCache>,
    total_clauses: usize,
    max_clauses_per_word: usize,
    cache_hits: u64,
    cache_misses: u64,
}

impl Highway10Engine {
    fn new(op_cap: u64, time_cap_ms: u128, t0: Instant) -> Self {
        Highway10Engine {
            rs: RopeStore::new(op_cap, time_cap_ms, t0),
            caches: HashMap::with_capacity(512),
            total_clauses: 0,
            max_clauses_per_word: 0,
            cache_hits: 0,
            cache_misses: 0,
        }
    }

    #[inline]
    fn match_clause_concrete(&mut self, cl: SpineClause, x: u32) -> (bool, Option<u32>) {
        if cl.need_eof {
            if !self.rs.eq_rope(x, cl.req_rope) { return (false, None); }
            return (true, if cl.out_some { Some(cl.out_rope) } else { None });
        }
        if !self.rs.is_prefix(x, cl.req_rope) { return (false, None); }
        let rem = if cl.req_rope != 0 {
            let rl = self.rs.len(cl.req_rope);
            self.rs.suffix(x, rl)
        } else { x };
        if self.rs.aborted { return (false, None); }
        if cl.ub_rem > 0 && self.rs.leading_zeros(rem) >= cl.ub_rem {
            return (false, None);
        }
        if !cl.out_some { return (true, None); }
        let out = if cl.out_is_eof { cl.out_rope } else { self.rs.concat(cl.out_rope, rem) };
        (true, Some(out))
    }

    fn match_clause_sym(&mut self, cl: SpineClause, frag: (u32, bool), cursor: &mut RopeCursor) -> (bool, Option<(u32, bool)>) {
        let snap = *cursor;
        let (f_rope, f_eof) = frag;
        let r_len = self.rs.len(cl.req_rope);
        let f_len = self.rs.len(f_rope);
        let (cur_rope, cur_eof) = if f_len >= r_len {
            if !self.rs.is_prefix(f_rope, cl.req_rope) { return (false, None); }
            let cr = if r_len > 0 { self.rs.suffix(f_rope, r_len) } else { f_rope };
            (cr, f_eof)
        } else {
            if f_eof { return (false, None); }
            if f_len > 0 && !self.rs.is_prefix(cl.req_rope, f_rope) { return (false, None); }
            let need = if f_len > 0 { self.rs.suffix(cl.req_rope, f_len) } else { cl.req_rope };
            if self.rs.aborted || !cursor.demand_prefix(&mut self.rs, need) {
                *cursor = snap;
                return (false, None);
            }
            (0, false)
        };
        if self.rs.aborted { *cursor = snap; return (false, None); }

        if cl.need_eof {
            if cur_rope != 0 { *cursor = snap; return (false, None); }
            if !cur_eof && !cursor.demand_eof() { *cursor = snap; return (false, None); }
            return (true, if cl.out_some { Some((cl.out_rope, cl.out_is_eof)) } else { None });
        }

        if cl.ub_rem > 0 {
            let lz_f = self.rs.leading_zeros(cur_rope);
            if lz_f >= cl.ub_rem { *cursor = snap; return (false, None); }
            if !cur_eof && self.rs.is_all_zeros(cur_rope) {
                if !cursor.demand_zeros_lt(&self.rs, cl.ub_rem - lz_f) {
                    *cursor = snap;
                    return (false, None);
                }
            }
        }

        if !cl.out_some { return (true, None); }
        if cl.out_is_eof { return (true, Some((cl.out_rope, true))); }
        let out_r = self.rs.concat(cl.out_rope, cur_rope);
        (true, Some((out_r, cur_eof)))
    }

    fn consume_zeros_sym(&mut self, frag: (u32, bool), k: u128, cursor: &mut RopeCursor) -> Option<(u32, bool)> {
        let (f_rope, f_eof) = frag;
        let lz = self.rs.leading_zeros(f_rope);
        if lz >= k {
            return Some((self.rs.suffix(f_rope, k), f_eof));
        }
        if f_eof || !self.rs.is_all_zeros(f_rope) { return None; }
        if cursor.demand_zeros_ge(&mut self.rs, k - lz) { Some((0, false)) } else { None }
    }

    fn peek_one_sym(&mut self, frag: (u32, bool), cursor: &mut RopeCursor) -> (u8, (u32, bool)) {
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
                if ok { self.cache_hits += 1; return Some(res); }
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
            if ok { self.cache_hits += 1; return Some(res); }
        }
        let any_len = self.caches[&w].idx_any.len();
        for ai in 0..any_len {
            if !self.rs.bump(1) { return Some(None); }
            let cl = {
                let wc = &self.caches[&w];
                wc.clauses[wc.idx_any[ai]]
            };
            let (ok, res) = self.match_clause_concrete(cl, x);
            if self.rs.aborted { return Some(None); }
            if ok { self.cache_hits += 1; return Some(res); }
        }
        None
    }

    fn try_lookup_sym(&mut self, w: i32, frag: (u32, bool), cursor: &mut RopeCursor) -> Option<Option<(u32, bool)>> {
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
                if ok { self.cache_hits += 1; return Some(res); }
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
            if ok { self.cache_hits += 1; return Some(res); }
        }
        let any_len = self.caches[&w].idx_any.len();
        for ai in 0..any_len {
            if !self.rs.bump(1) { return Some(None); }
            let cl = {
                let wc = &self.caches[&w];
                wc.clauses[wc.idx_any[ai]]
            };
            let (ok, res) = self.match_clause_sym(cl, frag, cursor);
            if self.rs.aborted { return Some(None); }
            if ok { self.cache_hits += 1; return Some(res); }
        }
        None
    }

    fn trace_and_install(&mut self, words: &[Wire], w: i32, x: u32, depth: u32) -> (Option<(u32, bool)>, u32) {
        if depth > 16_384 { self.rs.aborted = true; return (None, x); }
        let mut cursor = RopeCursor::new(x);
        let out_frag = self.eval_with_cursor(words, w, Some((0, false)), &mut cursor, depth + 1);
        if self.rs.aborted { return (None, x); }
        let cl = match out_frag {
            None => SpineClause {
                req_rope: cursor.req_rope, ub_rem: cursor.ub_rem, need_eof: cursor.need_eof,
                out_some: false, out_rope: 0, out_is_eof: false,
            },
            Some((or, oe)) => SpineClause {
                req_rope: cursor.req_rope, ub_rem: cursor.ub_rem, need_eof: cursor.need_eof,
                out_some: true, out_rope: or, out_is_eof: oe,
            },
        };
        let wc = self.caches.entry(w).or_insert_with(WordCache::new);
        wc.push_clause(&self.rs, cl);
        let n = wc.clauses.len();
        self.total_clauses += 1;
        if n > self.max_clauses_per_word { self.max_clauses_per_word = n; }
        (out_frag, cursor.rem_x)
    }

    fn eval_with_cursor(&mut self, words: &[Wire], w: i32, frag: Option<(u32, bool)>, cursor: &mut RopeCursor, depth: u32) -> Option<(u32, bool)> {
        let f = frag?;
        if w == 0 { return Some(f); }
        if depth > 16_384 || !self.rs.bump(1) { self.rs.aborted = true; return None; }
        match words[w.unsigned_abs() as usize] {
            Wire::Id => Some(f),
            Wire::Cat(u, v) => {
                let (a, b) = if w > 0 { (u, v) } else { (-v, -u) };
                let mid = self.apply_sym(words, a, Some(f), cursor, depth + 1)?;
                if self.rs.aborted { return None; }
                self.apply_sym(words, b, Some(mid), cursor, depth + 1)
            }
            Wire::Raise0(k) => {
                if w > 0 {
                    let z = self.rs.mk_run(0, k as u128);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, k as u128, cursor)
                }
            }
            Wire::X => {
                if w < 0 {
                    let z = self.rs.mk_run(0, 1);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, 1, cursor)
                }
            }
            Wire::Bridge(main) => {
                if w < 0 {
                    let snap = *cursor;
                    let y = self.apply_sym(words, -main, Some(f), cursor, depth + 1);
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
                } else {
                    let (sym, rest_f) = self.peek_one_sym(f, cursor);
                    if sym == 2 { return None; }
                    if sym == 0 { return self.apply_sym(words, main, Some(rest_f), cursor, depth + 1); }
                    let snap = *cursor;
                    let y = self.apply_sym(words, -main, Some(rest_f), cursor, depth + 1);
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
    }

    fn apply_sym(&mut self, words: &[Wire], w: i32, frag: Option<(u32, bool)>, cursor: &mut RopeCursor, depth: u32) -> Option<(u32, bool)> {
        let f = frag?;
        if w == 0 { return Some(f); }
        if depth > 16_384 { self.rs.aborted = true; return None; }
        match words[w.unsigned_abs() as usize] {
            Wire::Id => return Some(f),
            Wire::Raise0(k) => {
                if !self.rs.bump(1) { return None; }
                return if w > 0 {
                    let z = self.rs.mk_run(0, k as u128);
                    Some((self.rs.concat(z, f.0), f.1))
                } else {
                    self.consume_zeros_sym(f, k as u128, cursor)
                };
            }
            Wire::X => {
                if !self.rs.bump(1) { return None; }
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
        if self.rs.aborted { return None; }

        let conc_x = if f.1 { f.0 } else { self.rs.concat(f.0, cursor.rem_x) };
        if self.rs.aborted { return None; }
        self.cache_misses += 1;
        self.trace_and_install(words, w, conc_x, depth + 1);
        if self.rs.aborted { return None; }
        let cl = *self.caches[&w].clauses.last().unwrap();
        if !self.rs.bump(1) { return None; }
        let (ok, res) = self.match_clause_sym(cl, f, cursor);
        if self.rs.aborted { return None; }
        debug_assert!(ok, "Highway #10 invariant violation: newly traced SLP SpineClause must match!");
        res
    }

    fn eval_word(&mut self, words: &[Wire], w: i32, x: Option<u32>) -> Option<u32> {
        let xv = x?;
        if w == 0 || self.rs.aborted { return if self.rs.aborted { None } else { Some(xv) }; }
        match words[w.unsigned_abs() as usize] {
            Wire::Id => return Some(xv),
            Wire::Raise0(k) => {
                if !self.rs.bump(1) { return None; }
                let ku = k as u128;
                if w > 0 {
                    let z = self.rs.mk_run(0, ku);
                    return Some(self.rs.concat(z, xv));
                }
                if self.rs.leading_zeros(xv) < ku { return None; }
                return Some(self.rs.suffix(xv, ku));
            }
            Wire::X => {
                if !self.rs.bump(1) { return None; }
                if w < 0 {
                    let z = self.rs.mk_run(0, 1);
                    return Some(self.rs.concat(z, xv));
                }
                if self.rs.leading_zeros(xv) < 1 { return None; }
                return Some(self.rs.suffix(xv, 1));
            }
            _ => {}
        }

        if let Some(hit) = self.try_lookup_concrete(w, xv) {
            return hit;
        }
        if self.rs.aborted { return None; }

        self.cache_misses += 1;
        let (out_frag, rem_x) = self.trace_and_install(words, w, xv, 0);
        if self.rs.aborted { return None; }
        let (or, oe) = out_frag?;
        Some(if oe { or } else { self.rs.concat(or, rem_x) })
    }
}

// =============================================================================
// 4. O(1) PERSISTENT PR #10 CAUSAL BIRTH-SLOT SCREEN ARENA + EXACT OPNET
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
enum H10Mode { ScreenFast, FullAudit }
impl H10Mode {
    fn name(&self) -> &'static str { match self { H10Mode::ScreenFast => "H10_ScreenFast", H10Mode::FullAudit => "H10_FullAudit" } }
    fn from_str(s: &str) -> Self {
        match s {
            "H10_ScreenFast" | "ScreenFast" | "fast" => H10Mode::ScreenFast,
            "H10_FullAudit" | "FullAudit" | "audit" => H10Mode::FullAudit,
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
    words_cached: usize, total_clauses: usize, clauses_per_word: f64, max_clauses_per_word: usize,
    rope_nodes: usize, max_rope_height: u16, max_rope_runs: u64, exact_eq_memo_size: usize, max_cuts: usize,
    ops: u64, ops_per_u: f64, max_1q_ops: u64, unresolved_max_1q: u64, unresolved_ops: u64,
    cache_hits: u64, cache_misses: u64,
    screen_passive: u64, screen_distinct: u64, screen_nopair: u64, screen_unresolved: u64,
    screen_violations: u64,
    aborted: bool, pn_hash: u64, wall_ms: f64, fitness: u64, term_db: String,
}

fn compute_fitness(r: &RunRes) -> u64 {
    // Heavily targets `maxC` clause explosion + `unresolved_max_1q` + `max_1q_ops` + `aborted`!
    let base = (r.max_clauses_per_word as u64).saturating_mul(25_000)
        .saturating_add((r.clauses_per_word * 5_000.0) as u64)
        .saturating_add(r.unresolved_max_1q.saturating_mul(4))
        .saturating_add(r.max_1q_ops)
        .saturating_add((r.ops_per_u * 80.0) as u64)
        .saturating_add((r.exact_eq_memo_size as u64).saturating_mul(2));
    if r.aborted { base.saturating_add(500_000) } else { base }
}

fn eval_h10(
    name: &str, family: u8, tm: &Term, sched: Sched, mode: H10Mode,
    max_steps: usize, op_cap: u64, time_cap_ms: u128, keep_db: bool,
) -> RunRes {
    let t0 = Instant::now();
    let mut eng = Highway10Engine::new(op_cap, time_cap_ms, t0);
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

            let o0 = eng.rs.ops;
            match mode {
                H10Mode::ScreenFast => {
                    if stag == 0 {
                        sgn = 1;
                    } else if stag == 2 {
                        sgn = 0;
                    } else if stag == 1 {
                        let mut pos = false;
                        for &cut_a in &st_p.cuts {
                            let r1 = eng.eval_word(&net.words, cut_a, Some(0));
                            let r2 = eng.eval_word(&net.words, w, r1);
                            let r3 = eng.eval_word(&net.words, -st_q.full, r2);
                            if eng.rs.aborted { break; }
                            if r3.is_some() { pos = true; break; }
                        }
                        sgn = if pos { 1 } else { -1 };
                    } else {
                        let mut pos = false;
                        for &cut_a in &st_p.cuts {
                            let r1 = eng.eval_word(&net.words, cut_a, Some(0));
                            let r2 = eng.eval_word(&net.words, w, r1);
                            let r3 = eng.eval_word(&net.words, -st_q.full, r2);
                            if eng.rs.aborted { break; }
                            if r3.is_some() { pos = true; break; }
                        }
                        if !eng.rs.aborted {
                            if pos {
                                sgn = 1;
                            } else {
                                let mut neg = false;
                                for &cut_b in &st_q.cuts {
                                    let r1 = eng.eval_word(&net.words, cut_b, Some(0));
                                    let r2 = eng.eval_word(&net.words, -w, r1);
                                    let r3 = eng.eval_word(&net.words, -st_p.full, r2);
                                    if eng.rs.aborted { break; }
                                    if r3.is_some() { neg = true; break; }
                                }
                                sgn = if neg { -1 } else { 0 };
                            }
                        }
                    }
                }
                H10Mode::FullAudit => {
                    let mut pos = false;
                    for &cut_a in &st_p.cuts {
                        let r1 = eng.eval_word(&net.words, cut_a, Some(0));
                        let r2 = eng.eval_word(&net.words, w, r1);
                        let r3 = eng.eval_word(&net.words, -st_q.full, r2);
                        if eng.rs.aborted { break; }
                        if r3.is_some() { pos = true; break; }
                    }
                    let mut neg = false;
                    if !eng.rs.aborted {
                        for &cut_b in &st_q.cuts {
                            let r1 = eng.eval_word(&net.words, cut_b, Some(0));
                            let r2 = eng.eval_word(&net.words, -w, r1);
                            let r3 = eng.eval_word(&net.words, -st_p.full, r2);
                            if eng.rs.aborted { break; }
                            if r3.is_some() { neg = true; break; }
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

    let mut r = RunRes {
        name: name.to_string(), family, sched: sched.name().into(), mode: mode.name().into(),
        ast: ast_size(tm), d_max: net.d_max,
        u: net.steps, pn: net.pn_steps, comm: net.comm_hits,
        words_cached, total_clauses: eng.total_clauses, clauses_per_word: cpw,
        max_clauses_per_word: eng.max_clauses_per_word,
        rope_nodes: eng.rs.nodes.len(), max_rope_height: eng.rs.max_height,
        max_rope_runs: eng.rs.max_runs, exact_eq_memo_size: eng.rs.exact_eq_cache.len(),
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
        "{{\"name\":\"{}\",\"family\":{},\"sched\":\"{}\",\"mode\":\"{}\",\"ast\":{},\"d_max\":{},\"u\":{},\"pn\":{},\"comm\":{},\"words_cached\":{},\"total_clauses\":{},\"clauses_per_word\":{:.3},\"max_clauses_per_word\":{},\"rope_nodes\":{},\"max_rope_height\":{},\"max_rope_runs\":{},\"exact_eq_memo_size\":{},\"max_cuts\":{},\"ops\":{},\"ops_per_u\":{:.2},\"max_1q_ops\":{},\"unresolved_max_1q\":{},\"unresolved_ops\":{},\"cache_hits\":{},\"cache_misses\":{},\"screen_passive\":{},\"screen_distinct\":{},\"screen_nopair\":{},\"screen_unresolved\":{},\"screen_violations\":{},\"aborted\":{},\"pn_hash\":\"{:016x}\",\"wall_ms\":{:.2},\"fitness\":{},\"term_db\":\"{}\"}}",
        json_esc(&r.name), r.family, r.sched, r.mode, r.ast, r.d_max,
        r.u, r.pn, r.comm,
        r.words_cached, r.total_clauses, r.clauses_per_word, r.max_clauses_per_word,
        r.rope_nodes, r.max_rope_height, r.max_rope_runs, r.exact_eq_memo_size, r.max_cuts,
        r.ops, r.ops_per_u, r.max_1q_ops, r.unresolved_max_1q, r.unresolved_ops,
        r.cache_hits, r.cache_misses,
        r.screen_passive, r.screen_distinct, r.screen_nopair, r.screen_unresolved,
        r.screen_violations, r.aborted, r.pn_hash, r.wall_ms, r.fitness, json_esc(&r.term_db)
    )
}

// =============================================================================
// 5. BENCH SUBCOMMAND (EXACT DUAL-MODE `H10_ScreenFast` & `H10_FullAudit` AUDIT)
// =============================================================================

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

fn run_bench_cmd(in_tsv: &str, out_json: &str) {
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
                    let r_fast = eval_h10(&sp.name, 0, &sp.term, sp.sched, H10Mode::ScreenFast, sp.max_steps, sp.op_cap, 20_000, false);
                    let r_full = eval_h10(&sp.name, 0, &sp.term, sp.sched, H10Mode::FullAudit, sp.max_steps, sp.op_cap, 20_000, false);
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
    writeln!(w, "  \"track\": \"72D1\",").unwrap();
    writeln!(w, "  \"count\": {}, \"wall_s\": {:.3},", results.len(), t0.elapsed().as_secs_f64()).unwrap();
    writeln!(w, "  \"total_screen_violations\": {}, \"aborts_fast\": {}, \"aborts_full\": {},", tot_sv, tot_ab_fast, tot_ab_full).unwrap();
    writeln!(w, "  \"benchmarks\": [").unwrap();
    for (i, (_, rf, ra)) in results.iter().enumerate() {
        let cm = if i + 1 < results.len() { "," } else { "" };
        writeln!(w, "    {{\"name\":\"{}\",\"sched\":\"{}\",\"H10_ScreenFast\":{},\"H10_FullAudit\":{}}}{}",
                 json_esc(&rf.name), rf.sched, res_to_json(rf), res_to_json(ra), cm).unwrap();
    }
    writeln!(w, "  ]").unwrap();
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
    println!("[H10 Bench COMPLETE] n={} wall={:.2}s screen_viol={} ab_fast={} ab_full={} -> {}",
             results.len(), t0.elapsed().as_secs_f64(), tot_sv, tot_ab_fast, tot_ab_full, out_json);
}

// =============================================================================
// 6. 30,000-TERM SAFE-RUST ANTI-HIGHWAY #10 COUNTER-SIEGE (`F0..F17` INCL. WEAPON 17!)
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Genome16 { family: u8, k: u8, s: u8, n_conj: u8, aux1: u8, gkind: u8, trig: u8, wrap: u8 }

fn build_genome16(g: &Genome16, sched_tag: &str) -> (String, Term) {
    let base = match g.family % 16 {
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
        _ => fam15_weapon17_maxc_explosion(g.k.clamp(2, 5) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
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

fn rand_genome16(rng: &mut XorShift64) -> Genome16 {
    // Heavy weight on NEW Weapon 17 (Fam 15: AntiH10_MaxC) + Weapon 16 (Fam 14) + Weapon 15 (Fam 13) + all F0..F12!
    let r = rng.gen(12);
    let family = if r < 4 { 15u8 } else if r < 6 { 14u8 } else if r < 8 { 13u8 } else { rng.gen(16) as u8 };
    Genome16 {
        family,
        k: (2 + rng.gen(7)) as u8, s: (1 + rng.gen(6)) as u8,
        n_conj: rng.gen(4) as u8, aux1: rng.gen(6) as u8,
        gkind: rng.gen(6) as u8, trig: rng.gen(5) as u8, wrap: rng.gen(6) as u8,
    }
}

fn mutate_genome16(rng: &mut XorShift64, g: &Genome16) -> Genome16 {
    let mut ng = g.clone();
    let flips = 1 + rng.gen(2);
    for _ in 0..flips {
        match rng.gen(8) {
            0 => ng.family = rng.gen(16) as u8,
            1 => ng.k = (2 + rng.gen(7)) as u8,
            2 => ng.s = (1 + rng.gen(6)) as u8,
            3 => ng.n_conj = rng.gen(4) as u8,
            4 => ng.aux1 = rng.gen(6) as u8,
            5 => ng.gkind = rng.gen(6) as u8,
            6 => ng.trig = rng.gen(5) as u8,
            _ => ng.wrap = rng.gen(6) as u8,
        }
    }
    ng
}

struct CampaignSummary {
    label: String,
    evaluated: usize,
    wall_s: f64,
    max_cpw: f64,
    max_clauses_per_word: usize,
    max_rope_nodes: usize,
    max_rope_height: u16,
    max_rope_runs: u64,
    max_eq_memo: usize,
    max_1q_ops: u64,
    max_unresolved_1q: u64,
    max_ops_per_u: f64,
    maxc_hist: [usize; 10], // buckets: 0, 1, 2, 3, 4, 5-8, 9-16, 17-32, 33-64, 65+
    aborted: usize,
    tot_pns: u64,
    tot_screen_viol: u64,
    tot_screen_counts: [u64; 4],
    fam_counts: [usize; 18],
    fam_max_cpw: [f64; 18],
    fam_max_c: [usize; 18],
    fam_max_runs: [u64; 18],
    fam_max_q1: [u64; 18],
    fam_max_unr_q1: [u64; 18],
    fam_aborted: [usize; 18],
    top_champions: Vec<RunRes>,
    breaches: Vec<RunRes>,
}

fn maxc_bucket(c: usize) -> usize {
    match c {
        0 => 0, 1 => 1, 2 => 2, 3 => 3, 4 => 4,
        5..=8 => 5, 9..=16 => 6, 17..=32 => 7, 33..=64 => 8, _ => 9,
    }
}

fn run_campaign(
    label: &str, scheds: &[Sched], mode: H10Mode, n_target: usize, n_pure_rnd_dmax: usize,
    max_steps: usize, op_cap: u64, seed: u64, global_seen_asts: &mut HashSet<String>,
) -> CampaignSummary {
    let t0 = Instant::now();
    let mut rng = XorShift64::new(seed);
    let mut elite_genomes: Vec<(Genome16, u64)> = Vec::new();
    let mut elite_asts: Vec<(Term, u64)> = Vec::new();
    let mut top_champions: Vec<RunRes> = Vec::new();
    let mut breaches: Vec<RunRes> = Vec::new();

    let mut fam_counts = [0usize; 18];
    let mut fam_max_cpw = [0.0f64; 18];
    let mut fam_max_c = [0usize; 18];
    let mut fam_max_runs = [0u64; 18];
    let mut fam_max_q1 = [0u64; 18];
    let mut fam_max_unr_q1 = [0u64; 18];
    let mut fam_aborted = [0usize; 18];
    let mut maxc_hist = [0usize; 10];

    let mut max_cpw = 0.0f64;
    let mut max_clauses_per_word = 0usize;
    let mut max_rope_nodes = 0usize;
    let mut max_rope_height = 0u16;
    let mut max_rope_runs = 0u64;
    let mut max_eq_memo = 0usize;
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

    println!("[Campaign {} | mode={}] Launching {} evo (F0..F16 incl. W15+W16+NEW W17+W14xover) + {} random d_max=2..14 = {} unique closed-UTLCs...",
             label, mode.name(), n_evo, n_pure_rnd_dmax, n_target);

    while done_evo + done_rnd < n_target {
        let mut batch: Vec<(String, u8, Sched, Term, Option<Genome16>)> = Vec::with_capacity(batch_size);
        let mut attempts = 0usize;
        while batch.len() < batch_size && (done_evo + done_rnd + batch.len()) < n_target && attempts < batch_size * 40 {
            attempts += 1;
            let remaining_evo = n_evo.saturating_sub(done_evo + batch.iter().filter(|x| x.1 < 17).count());
            let sc = scheds[(done_evo + done_rnd + batch.len()) % scheds.len()];

            if remaining_evo > 0 {
                let use_w14 = !elite_asts.is_empty() && done_evo >= 200 && rng.gen(7) < 2;
                if use_w14 {
                    let i1 = rng.gen(elite_asts.len());
                    let p2 = if elite_asts.len() >= 2 && rng.gen(3) != 0 { Some(&elite_asts[rng.gen(elite_asts.len())].0) } else { None };
                    if let Some(tm) = weapon14_crossover_or_mutate(&mut rng, &elite_asts[i1].0, p2) {
                        let s = term_to_py_string(&tm);
                        if global_seen_asts.insert(s) {
                            crossover_seq += 1;
                            let nm = format!("w14_xover_{}_{}", sc.name(), crossover_seq);
                            batch.push((nm, 16, sc, tm, None));
                        }
                    }
                } else {
                    let g = if done_evo < 400 || elite_genomes.is_empty() || rng.gen(4) == 0 {
                        rand_genome16(&mut rng)
                    } else {
                        let idx = rng.gen(elite_genomes.len());
                        mutate_genome16(&mut rng, &elite_genomes[idx].0)
                    };
                    let (nm, tm) = build_genome16(&g, sc.name());
                    let s = term_to_py_string(&tm);
                    if global_seen_asts.insert(s) {
                        batch.push((nm, g.family % 16, sc, tm, Some(g)));
                    }
                }
            } else {
                let target_d = (2 + rng.gen(13)) as u32;
                let with_atoms = rng.gen(2) == 0;
                let tm = gen_random_closed_dmax(&mut rng, target_d, with_atoms);
                let s = term_to_py_string(&tm);
                if global_seen_asts.insert(s) {
                    let idx = done_rnd + batch.iter().filter(|x| x.1 == 17).count() + 1;
                    let nm = format!("rnd_d{}_{}_{}", lam_depth(&tm, 0), sc.name(), idx);
                    batch.push((nm, 17, sc, tm, None));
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
                        let r = eval_h10(nm, *fam, tm, *sc, mode, max_steps, op_cap, 550, false);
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
            if fam < 17 { done_evo += 1; } else { done_rnd += 1; }
            let f = (fam as usize).min(17);
            fam_counts[f] += 1;
            maxc_hist[maxc_bucket(r.max_clauses_per_word)] += 1;
            if r.clauses_per_word > fam_max_cpw[f] { fam_max_cpw[f] = r.clauses_per_word; }
            if r.max_clauses_per_word > fam_max_c[f] { fam_max_c[f] = r.max_clauses_per_word; }
            if r.max_rope_runs > fam_max_runs[f] { fam_max_runs[f] = r.max_rope_runs; }
            if r.max_1q_ops > fam_max_q1[f] { fam_max_q1[f] = r.max_1q_ops; }
            if r.unresolved_max_1q > fam_max_unr_q1[f] { fam_max_unr_q1[f] = r.unresolved_max_1q; }
            if r.aborted { fam_aborted[f] += 1; aborted += 1; }

            if r.clauses_per_word > max_cpw { max_cpw = r.clauses_per_word; }
            if r.max_clauses_per_word > max_clauses_per_word { max_clauses_per_word = r.max_clauses_per_word; }
            if r.rope_nodes > max_rope_nodes { max_rope_nodes = r.rope_nodes; }
            if r.max_rope_height > max_rope_height { max_rope_height = r.max_rope_height; }
            if r.max_rope_runs > max_rope_runs { max_rope_runs = r.max_rope_runs; }
            if r.exact_eq_memo_size > max_eq_memo { max_eq_memo = r.exact_eq_memo_size; }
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
                if elite_genomes.len() < 40 || r.fitness >= elite_genomes.last().unwrap().1 {
                    elite_genomes.push((g.clone(), r.fitness));
                    elite_genomes.sort_by(|a, b| b.1.cmp(&a.1));
                    elite_genomes.truncate(40);
                }
            }
            if fam < 17 && (elite_asts.len() < 48 || r.fitness >= elite_asts.last().unwrap().1) {
                elite_asts.push((tm.clone(), r.fitness));
                elite_asts.sort_by(|a, b| b.1.cmp(&a.1));
                elite_asts.truncate(48);
            }
            let is_breach = r.aborted || r.max_clauses_per_word >= 16 || r.max_1q_ops >= 80_000;
            if is_breach && breaches.len() < 40 {
                let mut rc = r.clone();
                rc.term_db = term_to_py_string(tm);
                breaches.push(rc);
            }
            if top_champions.len() < 20 || r.fitness >= top_champions.last().unwrap().fitness {
                r.term_db = term_to_py_string(tm);
                top_champions.push(r);
                top_champions.sort_by(|a, b| b.fitness.cmp(&a.fitness));
                top_champions.truncate(20);
            }
        }

        let tot_done = done_evo + done_rnd;
        let report_iv = if n_target <= 2500 { 500 } else { 2000 };
        if tot_done % report_iv < batch.len() || tot_done == n_target {
            println!("  [{} {:5}/{}] {:.1}s | max_cl/w={:.2}(maxC={}) rope(nd={},h={},runs={}) | max_1q={}(unr={}) | ops/u={:.1} | ab={} | sv={}",
                     label, tot_done, n_target, t0.elapsed().as_secs_f64(),
                     max_cpw, max_clauses_per_word, max_rope_nodes, max_rope_height, max_rope_runs,
                     max_1q_ops, max_unresolved_1q, max_ops_per_u, aborted, tot_screen_viol);
        }
    }

    breaches.sort_by(|a, b| b.fitness.cmp(&a.fitness));
    CampaignSummary {
        label: label.to_string(), evaluated: done_evo + done_rnd, wall_s: t0.elapsed().as_secs_f64(),
        max_cpw, max_clauses_per_word, max_rope_nodes, max_rope_height, max_rope_runs, max_eq_memo,
        max_1q_ops, max_unresolved_1q, max_ops_per_u, maxc_hist, aborted,
        tot_pns, tot_screen_viol, tot_screen_counts,
        fam_counts, fam_max_cpw, fam_max_c, fam_max_runs, fam_max_q1, fam_max_unr_q1, fam_aborted,
        top_champions, breaches,
    }
}

fn write_campaign_json(w: &mut BufWriter<File>, c: &CampaignSummary, trailing_comma: bool) {
    writeln!(w, "    \"{}\": {{", c.label).unwrap();
    writeln!(w, "      \"evaluated\": {}, \"wall_s\": {:.3}, \"total_pns\": {},", c.evaluated, c.wall_s, c.tot_pns).unwrap();
    writeln!(w, "      \"max_clauses_per_word\": {:.3}, \"max_single_word_clauses\": {},", c.max_cpw, c.max_clauses_per_word).unwrap();
    writeln!(w, "      \"max_rope_nodes\": {}, \"max_rope_height\": {}, \"max_rope_runs\": {}, \"max_eq_memo\": {},",
             c.max_rope_nodes, c.max_rope_height, c.max_rope_runs, c.max_eq_memo).unwrap();
    writeln!(w, "      \"max_1q_ops\": {}, \"max_unresolved_1q\": {}, \"max_ops_per_u\": {:.2},", c.max_1q_ops, c.max_unresolved_1q, c.max_ops_per_u).unwrap();
    writeln!(w, "      \"maxC_histogram\": {{\"0\":{},\"1\":{},\"2\":{},\"3\":{},\"4\":{},\"5_8\":{},\"9_16\":{},\"17_32\":{},\"33_64\":{},\"65_plus\":{}}},",
             c.maxc_hist[0], c.maxc_hist[1], c.maxc_hist[2], c.maxc_hist[3], c.maxc_hist[4],
             c.maxc_hist[5], c.maxc_hist[6], c.maxc_hist[7], c.maxc_hist[8], c.maxc_hist[9]).unwrap();
    writeln!(w, "      \"aborted\": {}, \"screen_violations\": {},", c.aborted, c.tot_screen_viol).unwrap();
    writeln!(w, "      \"screen_counts\": {{\"passive\":{},\"distinct\":{},\"no-pair\":{},\"unresolved\":{}}},",
             c.tot_screen_counts[0], c.tot_screen_counts[1], c.tot_screen_counts[2], c.tot_screen_counts[3]).unwrap();
    writeln!(w, "      \"family_summary\": [").unwrap();
    for f in 0..=17 {
        let cm = if f < 17 { "," } else { "" };
        writeln!(w, "        {{\"family\":{},\"count\":{},\"max_cpw\":{:.3},\"max_C\":{},\"max_runs\":{},\"max_1q\":{},\"max_unr_1q\":{},\"aborted\":{}}}{}",
                 f, c.fam_counts[f], c.fam_max_cpw[f], c.fam_max_c[f], c.fam_max_runs[f], c.fam_max_q1[f], c.fam_max_unr_q1[f], c.fam_aborted[f], cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"top_champions\": [").unwrap();
    for (i, r) in c.top_champions.iter().enumerate() {
        let cm = if i + 1 < c.top_champions.len() { "," } else { "" };
        writeln!(w, "        {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"breaches\": [").unwrap();
    let nb = c.breaches.len().min(30);
    for (i, r) in c.breaches.iter().take(nb).enumerate() {
        let cm = if i + 1 < nb { "," } else { "" };
        writeln!(w, "        {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "      ]").unwrap();
    writeln!(w, "    }}{}", if trailing_comma { "," } else { "" }).unwrap();
}

fn run_siege_cmd(mode_str: &str, out_json: &str, n_sedpn: usize, n_fifo: usize, n_xsched: usize) {
    let t_all = Instant::now();
    let mode = H10Mode::from_str(mode_str);
    let max_steps = 1_000usize;
    let op_cap = 500_000u64;
    let mut global_seen: HashSet<String> = HashSet::with_capacity(n_sedpn + n_fifo + n_xsched + 2048);

    let c_sedpn = run_campaign("se_dpn_12k", &[Sched::SeDpn], mode, n_sedpn, 0, max_steps, op_cap, 0x72D1_5ED0_CAFE_0001, &mut global_seen);
    let c_fifo  = run_campaign("fifo_12k", &[Sched::Fifo], mode, n_fifo, 0, max_steps, op_cap, 0x72D1_F1F0_BEEF_0002, &mut global_seen);
    let n_lifo = n_xsched / 3;
    let n_outer = n_xsched / 3;
    let n_rnd = n_xsched.saturating_sub(n_lifo + n_outer);
    let c_lifo  = run_campaign("xsched_lifo", &[Sched::Lifo], mode, n_lifo, 0, max_steps, op_cap, 0x72D1_11F0_DEAD_0003, &mut global_seen);
    let c_outer = run_campaign("xsched_outer", &[Sched::Outer], mode, n_outer, 0, max_steps, op_cap, 0x72D1_007E_C0DE_0004, &mut global_seen);
    let c_rnd   = run_campaign("xsched_random_d2_14", &[Sched::SeDpn, Sched::Fifo, Sched::Lifo, Sched::Outer], mode, n_rnd, n_rnd, max_steps, op_cap, 0x72D1_BA5E_D00D_0005, &mut global_seen);

    let all_camps = [&c_sedpn, &c_fifo, &c_lifo, &c_outer, &c_rnd];
    let total_eval: usize = all_camps.iter().map(|c| c.evaluated).sum();
    let total_pns: u64 = all_camps.iter().map(|c| c.tot_pns).sum();
    let total_aborts: usize = all_camps.iter().map(|c| c.aborted).sum();
    let total_sv: u64 = all_camps.iter().map(|c| c.tot_screen_viol).sum();
    let total_wall = t_all.elapsed().as_secs_f64();

    let mut global_top: Vec<RunRes> = Vec::new();
    for c in &all_camps { global_top.extend(c.top_champions.iter().cloned()); }
    global_top.sort_by(|a, b| b.fitness.cmp(&a.fitness));
    global_top.truncate(30);

    println!("\n=== [Track 72D1 30K Highway #10 (`SLP-Rope SpineClause`) Siege COMPLETE] total_unique={} | mode={} | wall={:.2}s | total_pns={} | aborts={} | screen_viol={} ===",
             total_eval, mode.name(), total_wall, total_pns, total_aborts, total_sv);
    for c in &all_camps {
        println!("  {:20}: n={:5} max_cl/w={:5.2}(maxC={:3}) rope(nd={:6},h={:2},runs={:10}) max_1q={:6}(unr={:6}) ops/u={:6.1} ab={:4} ({:.1}s)",
                 c.label, c.evaluated, c.max_cpw, c.max_clauses_per_word, c.max_rope_nodes, c.max_rope_height, c.max_rope_runs,
                 c.max_1q_ops, c.max_unresolved_1q, c.max_ops_per_u, c.aborted, c.wall_s);
    }

    let file = File::create(out_json).expect("create siege json");
    let mut w = BufWriter::new(file);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"track\": \"72D1\",").unwrap();
    writeln!(w, "  \"mode\": \"{}\",", mode.name()).unwrap();
    writeln!(w, "  \"max_steps\": {}, \"op_cap\": {},", max_steps, op_cap).unwrap();
    writeln!(w, "  \"total_unique_terms\": {}, \"total_pns\": {}, \"total_aborts\": {}, \"total_screen_violations\": {}, \"wall_s\": {:.3},",
             total_eval, total_pns, total_aborts, total_sv, total_wall).unwrap();
    writeln!(w, "  \"campaigns\": {{").unwrap();
    for (idx, c) in all_camps.iter().enumerate() {
        write_campaign_json(&mut w, c, idx + 1 < all_camps.len());
    }
    writeln!(w, "  }},").unwrap();
    writeln!(w, "  \"top30_global_champions\": [").unwrap();
    for (i, r) in global_top.iter().enumerate() {
        let cm = if i + 1 < global_top.len() { "," } else { "" };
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
        eprintln!("  highway10_slp_siege bench <in.tsv> <out.json>");
        eprintln!("  highway10_slp_siege siege <H10_ScreenFast|H10_FullAudit> <out.json> [n_sedpn=12000] [n_fifo=12000] [n_xsched=6000]");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "bench" => {
            assert!(args.len() >= 4, "bench requires <in.tsv> <out.json>");
            run_bench_cmd(&args[2], &args[3]);
        }
        "siege" => {
            assert!(args.len() >= 4, "siege requires <mode> <out.json>");
            let n_se = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(12_000);
            let n_fi = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(12_000);
            let n_xs = args.get(6).and_then(|s| s.parse().ok()).unwrap_or(6_000);
            run_siege_cmd(&args[2], &args[3], n_se, n_fi, n_xs);
        }
        other => panic!("unknown subcommand: {}", other),
    }
}
