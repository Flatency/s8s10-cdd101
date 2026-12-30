#![forbid(unsafe_code)]
//! Sprint 71 — Track 71A1: Highway #8 Multi-Slot Compact-Window `[s_lo, s_hi)` `BandSLP`
//! + Lifted `fg.cost <= 48` Cliff + Periodic Multi-Symbol Run Compression (`FgKind::Repeat`)
//! + Width-&-Budget-Dovetailed Dual-View (`P0_R1 || M0`)
//! Compiled Safe-Rust (`-O`, ZERO `unsafe`, ZERO external crates) 30,000-Term Counter-Siege Engine!
//!
//! Isolated strictly to:
//!   `sprint_71/01_highway8_multislot_compact_bandslp_and_30k_counter_siege/`
//!
//! Compile: `rustc -O highway8_siege.rs -o highway8_siege.exe`

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::thread;
use std::time::Instant;

// =============================================================================
// 1. DE BRUIJN CLOSED-UTLC AST + JSON PARSER + RANDOM d_max=2..14 GENERATOR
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
fn comb_bouncing_a() -> Term {
    let lb1i = comb_l_of(&comb_bump_bf1_inv());
    lam(app(lift_db(&comb_bump_bf1(), 1), app(lift_db(&lb1i, 1), Term::Var(0))))
}
fn comb_bouncing_b() -> Term {
    let lb1 = comb_l_of(&comb_bump_bf1());
    lam(app(lift_db(&lb1, 1), app(lift_db(&comb_bump_bf1_inv(), 1), Term::Var(0))))
}
fn comb_bouncing_c() -> Term {
    let lb2 = comb_l_of(&comb_bump_bf2());
    lam(app(lift_db(&comb_bump_bf1(), 1), app(lift_db(&lb2, 1), Term::Var(0))))
}
fn comb_bouncing_d() -> Term {
    let lb1 = comb_l_of(&comb_bump_bf1());
    lam(app(lift_db(&comb_bump_bf2(), 1), app(lift_db(&lb1, 1), Term::Var(0))))
}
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
// 2. ALL 14 ADVERSARIAL WEAPON FAMILIES (10 FROM 69G3 + 4 NEW ANTI-P0_R1/H7!)
// =============================================================================

fn fam0_tinychurch_overlap(k_p: u8, s_mode: u8, aux1: u8, gkind: u8, n_conj: u32) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0));
    lb.push("C4", c4);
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

/// WEAPON 11 (Fam 10): `HighPot_NoP0R1_NestedOverlap`
/// Deep `let`-shifted `phi >= 3..5` overlapping non-commuting bumps in `[1, 4]` designed to dodge `phi = 0 OR R_ub <= 1`!
fn fam10_highpot_nop0r1_overlap(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    // Pad >= 3 nested `let` bindings so ambient phi >= 3 on every body port!
    lb.push_closed("P1", &comb_i());
    lb.push_closed("P2", &comb_k());
    lb.push_closed("P3", &comb_l_op());
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("C3", &comb_c3());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let (raw0, raw1) = select_gen_pair(gkind, 0);
    // Lift into `[1, 4]` via BOTH `L^m` (R_ub = m+1 >= 2) AND `E^c ; B ; FC^c` (R_ub = c+1 >= 2)
    let c1 = 1 + (n_conj % 3); // 1..3
    let c2 = 1 + ((n_conj + 1) % 3); // 1..3
    let b1 = lam(app(
        lift_db(&comb_l_pow_of(1, &raw0), 1),
        app(lift_db(&make_strad_bump(&raw1, c1), 1), Term::Var(0)),
    ));
    let b2 = lam(app(
        lift_db(&comb_l_pow_of(2, &raw1), 1),
        app(lift_db(&make_strad_bump(&raw0, c2), 1), Term::Var(0)),
    ));
    lb.push_closed("H0", &b1);
    lb.push_closed("K0", &b2);
    for i in 1..=k {
        let hp = lb.var(&format!("H{}", i - 1), 1);
        let kp = lb.var(&format!("K{}", i - 1), 1);
        let lp = lb.var("L", 1);
        let hi = match aux1 % 3 {
            0 => lam(app(hp, app(kp, Term::Var(0)))),
            1 => lam(app(hp.clone(), app(app(lp, kp), app(hp, Term::Var(0))))),
            _ => {
                // Conjugate across `[1,4]` with E and FC while keeping nested overlap
                lam(app(lb.var("E", 1), app(hp, app(lb.var("FC", 1), app(kp, Term::Var(0))))))
            }
        };
        lb.push(&format!("H{}", i), hi);
        let hp2 = lb.var(&format!("H{}", i - 1), 1);
        let kp2 = lb.var(&format!("K{}", i - 1), 1);
        let ki = match aux1 % 3 {
            0 => lam(app(kp2, app(hp2, Term::Var(0)))),
            1 => lam(app(kp2.clone(), app(hp2, app(kp2, Term::Var(0))))),
            _ => lam(app(lb.var("FC", 1), app(kp2, app(lb.var("E", 1), app(hp2, Term::Var(0)))))),
        };
        lb.push(&format!("K{}", i), ki);
    }
    // Compose with E^2 or E/FC so orbit probes `[1, 4]` directly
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

/// WEAPON 12 (Fam 11): `CrossDepth_DeltaNonZero_Osc`
/// Cross-depth `COMM` loops with alternating `Delta = +1, -1, +2, -2` inspired by `70B1`'s `diffDepthTerm`!
fn fam11_crossdepth_delta_osc(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let d1 = comb_d();                                                       // depth-1 fan: λx. x x
    let d2 = lams(2, app(Term::Var(0), Term::Var(0)));                       // depth-2 fan: λa.λb. b b
    let d3 = lams(3, app(Term::Var(0), Term::Var(0)));                       // depth-3 fan: λa.λb.λc. c c
    let d21 = lams(2, app(app(Term::Var(1), Term::Var(1)), app(Term::Var(0), Term::Var(0)))); // mixed depth 1 & 2
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &d1);
    lb.push_closed("D2", &d2); lb.push_closed("D3", &d3); lb.push_closed("D21", &d21);
    lb.push_closed("S509", &comb_ut_s509());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    // Build alternating cross-depth fan chain where Delta oscillates +1, -1, +2, -2!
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

/// WEAPON 13 (Fam 12): `MultiBand_Interleaved_C3_C5`
/// Prime-period conjugated powers `C_3, C_5` interleaved with `E/FC` seam crossings & non-disjoint
/// sub-DAG overlaps (`z_hi - z_lo <= 24`) to hammer `_band_eval_cache` (`W_be`) & `Conj(M, sub)`!
fn fam12_multiband_c3_c5(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("C3", &comb_c3());
    lb.push_closed("C5", &comb_c5());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0);
    lb.push_closed("A0", &g1);
    // Seam-crossing C3 and C5 custom iterators:
    // S3 = λf.λx. E (f (FC (f (E (f x)))))
    let s3 = lams(2, app(lb.var("E", 2), app(Term::Var(1), app(lb.var("FC", 2), app(Term::Var(1), app(lb.var("E", 2), app(Term::Var(1), Term::Var(0))))))));
    lb.push("S3", s3);
    // Non-disjoint overlapping sub-DAG recurrence (small shifts 0 or 1 so z_hi - z_lo stays <= 24!)
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1);
        let ap = lb.var(&format!("A{}", i - 1), 1);
        let lp = lb.var("L", 1);
        let bi = match (aux1 + (i as u8)) % 3 {
            0 => lam(app(bp, app(ap, Term::Var(0)))),
            1 => lam(app(bp, app(app(lp, ap), Term::Var(0)))),
            _ => lam(app(lb.var("E", 1), app(bp, app(lb.var("FC", 1), app(ap, Term::Var(0)))))),
        };
        lb.push(&format!("B{}", i), bi);
        let bp2 = lb.var(&format!("B{}", i - 1), 1);
        let ap2 = lb.var(&format!("A{}", i - 1), 1);
        let ai = if (i & 1) == 0 {
            lam(app(ap2, app(bp2, Term::Var(0))))
        } else {
            lam(app(ap2.clone(), app(bp2, app(ap2, Term::Var(0)))))
        };
        lb.push(&format!("A{}", i), ai);
    }
    let f0 = if (aux1 & 1) == 0 {
        lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0))))
    } else {
        lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("FC", 1), app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0))))))
    };
    lb.push("F0", f0);
    // Alternate prime periods C3, C5, S3!
    let s_cap = s.clamp(1, 4);
    for j in 1..=s_cap {
        let op = match (aux1 as u32 + j) % 3 { 0 => "C3", 1 => "C5", _ => "S3" };
        let fj = app(lb.var(op, 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
    lb.finish(body)
}

fn comb_c2_self() -> Term {
    // Self-applicative `C2_self = λf.λx. f ((f f) (λy. f y))` — exact Class II generator from 70I1!
    lams(2, app(Term::Var(1), app(app(Term::Var(1), Term::Var(1)), lam(app(Term::Var(2), Term::Var(0))))))
}
fn comb_c3_self() -> Term {
    // Higher-order self-applicative `C3_self = λf.λx. f ((f f) (f (λy. f y)))`
    lams(2, app(Term::Var(1), app(app(Term::Var(1), Term::Var(1)), app(Term::Var(1), lam(app(Term::Var(2), Term::Var(0)))))))
}

/// WEAPON 15 (Fam 14): `MultiSlot_CrossSeam_SelfApp_Mutator`
/// Engineered specifically to attack Highway #8's Multi-Slot `[s_lo, s_hi)` `BandNodeH8`
/// + Lifted `cost<=48` + Dual-View (`P0_R1 || M0`) simultaneously:
///   - Combines `C2_self` / `C3_self` non-zero-slope binary recurrences with multi-slot lifted
///     bumps `L^1(B), L^2(B), L^3(B)` targeting `[1,2)`, `[2,3)`, `[3,4)` simultaneously,
///   - Interleaves cross-seam `E` / `FC` / `L` conjugators so bumps straddle slot seams with `R_ub >= 4`,
///   - Injects asymmetric free-end wraps alongside deep `OpenBox` lambda towers to stress BOTH views!
fn fam14_multislot_crossseam_selfapp(k: u32, s: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("CS2", &comb_c2_self());
    lb.push_closed("CS3", &comb_c3_self());
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    // Multi-slot bumps localized in [0,1), [1,2), [2,3), [3,4)
    lb.push_closed("S0", &g0);
    lb.push_closed("S1", &comb_l_of(&g1));
    lb.push_closed("S2", &comb_l_pow_of(2, &g0));
    lb.push_closed("S3", &comb_l_pow_of(3, &g1));
    // Build cross-seam multi-slot composite generator B_i straddling slots 0..3!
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
    // Feed into self-applicative iterator CS2 / CS3 (and optional open-box lambda trap for Dual-View!)
    let f0 = if (aux1 & 1) == 0 {
        lam(app(lb.var(&format!("B{}", k_cap), 1), app(lb.var("E", 1), Term::Var(0))))
    } else {
        lams(2, app(lb.var(&format!("B{}", k_cap), 2), app(Term::Var(1), Term::Var(0))))
    };
    lb.push("F0", f0);
    let s_cap = s.clamp(1, 4);
    for j in 1..=s_cap {
        let iter_op = match (aux1 as u32 + j) % 3 {
            0 => "CS2",
            1 => "CS2",
            _ => "CS3",
        };
        let fj = app(lb.var(iter_op, 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s_cap), trig);
    lb.finish(body)
}

// =============================================================================
// 2B. WEAPON 14 (Fam 13): FREE-AST SUBTREE CROSSOVER & DE BRUIJN MUTATOR
//     + WEAPON 15 (Fam 14) SELF-APP CROSSOVER MUTATOR
//     + PURE RANDOM CLOSED UTLC GENERATOR (`d_max = 2..14`)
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
    // Store `(path, depth, needed_free_depth)`
    let need = max_free_var_plus1(t, 0);
    out.push((path.clone(), depth, need));
    match t {
        Term::Var(_) => {}
        Term::Lam(b) => {
            path.push(0);
            collect_sites(b, depth + 1, path, out);
            path.pop();
        }
        Term::App(f, a) => {
            path.push(1);
            collect_sites(f, depth, path, out);
            path.pop();
            path.push(2);
            collect_sites(a, depth, path, out);
            path.pop();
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
        comb_l_op(), comb_exp(), comb_fc(), comb_d(), comb_i(),
        comb_bump_bf1(), comb_bump_bf2(), comb_bump_bf1_inv(), comb_bouncing_a(), comb_bouncing_b(),
        make_strad_bump(&comb_bump_bf1(), 2), make_strad_bump(&comb_bump_bf2(), 2),
        comb_l_of(&comb_bump_bf1()), comb_l_pow_of(2, &comb_bump_bf1()), comb_ut_s509(),
        lams(2, app(Term::Var(0), Term::Var(0))), // D2 cross-depth fan
    ];

    let op_kind = if p2.is_some() { rng.gen(7) } else { 2 + rng.gen(5) };
    let new_sub = match op_kind {
        0 | 1 => {
            // Free-AST subtree crossover from parent `p2`!
            let p2_t = p2.unwrap();
            let mut sites2 = Vec::new();
            let mut path2 = Vec::new();
            collect_sites(p2_t, 0, &mut path2, &mut sites2);
            // Filter subtrees from `p2` compatible with `site_d`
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
            // De Bruijn variable rebinding (if site is Var or contains Var)
            if site_d == 0 { return None; }
            Term::Var(rng.gen(site_d as usize) as u32)
        }
        3 => {
            // Wrap subterm with an adversarial combinator `OP target` or `target OP`
            let a = lift_db(&atoms[rng.gen(atoms.len())], site_d);
            if rng.gen(2) == 0 { app(a, target.clone()) } else { app(target.clone(), a) }
        }
        4 => {
            // Self-duplication / cross-depth let-wrap!
            match rng.gen(3) {
                0 => app(target.clone(), target.clone()),
                1 => app(lam(app(Term::Var(0), Term::Var(0))), target.clone()),
                _ => app(lams(2, app(Term::Var(0), Term::Var(0))), target.clone()),
            }
        }
        5 => {
            // Eta-openbox / seam conjugation wrap: `λx. E (target (FC x))` or `λx. target x`
            let t1 = lift_db(target, 1);
            if rng.gen(2) == 0 {
                lam(app(t1, Term::Var(0)))
            } else {
                lam(app(lift_db(&comb_exp(), site_d + 1), app(t1, app(lift_db(&comb_fc(), site_d + 1), Term::Var(0)))))
            }
        }
        _ => {
            // Replace with a lifted random closed combinator pair `app(A, B)`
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

/// Pure random closed UTLC with controlled lambda depth `target_dmax in 2..=14`!
fn gen_random_closed_dmax(rng: &mut XorShift64, target_dmax: u32, with_atoms: bool) -> Term {
    fn gen_rec(rng: &mut XorShift64, depth: u32, max_d: u32, budget: &mut usize, must_reach: bool) -> Term {
        if must_reach && depth == max_d {
            return Term::Var(rng.gen(depth as usize) as u32);
        }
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
            if depth == 0 {
                return lam(Term::Var(0));
            }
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
        // Ensure top-level redex activity by applying to a second random closed term of depth <= target_dmax
        let mut b2 = 4 + rng.gen(10);
        let arg = gen_rec(rng, 0, target_dmax, &mut b2, false);
        let out = if matches!(t, Term::Lam(_)) { app(t, arg) } else { t };
        debug_assert!(is_closed(&out));
        return out;
    }

    // Adversarial-atom random AST capped strictly at `d_max <= 14`
    let atoms = [
        comb_c2(), comb_c3(), comb_l_op(), comb_exp(), comb_fc(), comb_d(), comb_i(),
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
        let pad = (target_dmax - cur_d).min(8);
        for _ in 0..pad {
            t = app(lam(app(lift_db(&t, 1), Term::Var(0))), comb_i());
        }
    }
    debug_assert!(is_closed(&t));
    t
}

// =============================================================================
// 3. EXACT BITSTORE + AVL FREE-GROUP STORE + HYBRID H7 ENGINE
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct RopeNode {
    is_run: bool, bit: u8, left: u32, right: u32, len: u64,
    first_sym: u8, first_cnt: u64, last_sym: u8, last_cnt: u64, height: u16,
}
struct BitStore { nodes: Vec<RopeNode>, run_intern: HashMap<(u8, u64), u32>, cat_intern: HashMap<(u32, u32), u32>, aborted: bool }
impl BitStore {
    fn new() -> Self {
        let empty = RopeNode { is_run: true, bit: 2, left: 0, right: 0, len: 0, first_sym: 2, first_cnt: 0, last_sym: 2, last_cnt: 0, height: 0 };
        BitStore { nodes: vec![empty], run_intern: HashMap::with_capacity(256), cat_intern: HashMap::with_capacity(1024), aborted: false }
    }
    #[inline] fn len(&self, u: u32) -> u64 { self.nodes[u as usize].len }
    #[inline] fn first_sym(&self, u: u32) -> u8 { self.nodes[u as usize].first_sym }
    #[inline] fn first_cnt(&self, u: u32) -> u64 { self.nodes[u as usize].first_cnt }
    #[inline] fn last_sym(&self, u: u32) -> u8 { self.nodes[u as usize].last_sym }
    #[inline] fn last_cnt(&self, u: u32) -> u64 { self.nodes[u as usize].last_cnt }
    #[inline] fn is_all_ones(&self, u: u32) -> bool { u == 0 || (self.nodes[u as usize].first_sym == 1 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len) }
    #[inline] fn is_all_zeros(&self, u: u32) -> bool { u == 0 || (self.nodes[u as usize].first_sym == 0 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len) }
    fn mk_run(&mut self, bit: u8, cnt: u64) -> u32 {
        if cnt == 0 { return 0; }
        if let Some(&id) = self.run_intern.get(&(bit, cnt)) { return id; }
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode { is_run: true, bit, left: 0, right: 0, len: cnt, first_sym: bit, first_cnt: cnt, last_sym: bit, last_cnt: cnt, height: 1 });
        self.run_intern.insert((bit, cnt), id); id
    }
    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; } if b == 0 { return a; }
        if let Some(&id) = self.cat_intern.get(&(a, b)) { return id; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit { return self.mk_run(na.bit, na.len.saturating_add(nb.len)); }
        let len = na.len.saturating_add(nb.len);
        let first_sym = na.first_sym;
        let first_cnt = if na.first_cnt == na.len && nb.first_sym == na.first_sym { na.first_cnt.saturating_add(nb.first_cnt) } else { na.first_cnt };
        let last_sym = nb.last_sym;
        let last_cnt = if nb.last_cnt == nb.len && na.last_sym == nb.last_sym { nb.last_cnt.saturating_add(na.last_cnt) } else { nb.last_cnt };
        let height = 1 + na.height.max(nb.height);
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode { is_run: false, bit: 2, left: a, right: b, len, first_sym, first_cnt, last_sym, last_cnt, height });
        self.cat_intern.insert((a, b), id); id
    }
    fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; } if b == 0 { return a; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit { return self.mk_run(na.bit, na.len.saturating_add(nb.len)); }
        if na.height > nb.height + 1 {
            let al = na.left; let ar = na.right;
            if self.nodes[al as usize].height >= self.nodes[ar as usize].height { let nr = self.concat(ar, b); return self.concat(al, nr); }
            let arl = self.nodes[ar as usize].left; let arr = self.nodes[ar as usize].right;
            let nl = self.concat(al, arl); let nr = self.concat(arr, b); return self.concat(nl, nr);
        }
        if nb.height > na.height + 1 {
            let bl = nb.left; let br = nb.right;
            if self.nodes[br as usize].height >= self.nodes[bl as usize].height { let nl = self.concat(a, bl); return self.concat(nl, br); }
            let bll = self.nodes[bl as usize].left; let blr = self.nodes[bl as usize].right;
            let nl = self.concat(a, bll); let nr = self.concat(blr, br); return self.concat(nl, nr);
        }
        self.mk_cat_raw(a, b)
    }
    fn prefix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 || u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return u; }
        if nu.is_run { return self.mk_run(nu.bit, k); }
        let llen = self.nodes[nu.left as usize].len;
        if k <= llen { self.prefix(nu.left, k) } else { let r = self.prefix(nu.right, k - llen); self.concat(nu.left, r) }
    }
    fn suffix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 { return u; } if u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return 0; }
        if nu.is_run { return self.mk_run(nu.bit, nu.len - k); }
        let llen = self.nodes[nu.left as usize].len;
        if k < llen { let l = self.suffix(nu.left, k); self.concat(l, nu.right) } else { self.suffix(nu.right, k - llen) }
    }
    fn strip_trailing_ones(&mut self, u: u32) -> u32 {
        if u == 0 || self.last_sym(u) == 0 { return u; }
        let rem = self.len(u) - self.last_cnt(u);
        if rem == 0 { 0 } else { self.prefix(u, rem) }
    }
    fn repeat_rope(&mut self, u: u32, mut n: u64) -> u32 {
        if n == 0 || u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if nu.first_cnt == nu.len { return self.mk_run(nu.first_sym, nu.len.saturating_mul(n)); }
        let mut acc = 0u32; let mut base = u;
        while n > 0 {
            if (n & 1) != 0 { acc = self.concat(acc, base); }
            n >>= 1;
            if n > 0 { base = self.concat(base, base); }
        }
        acc
    }
    fn lcp(&mut self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 || self.aborted { return 0; }
        if u == v { return self.nodes[u as usize].len; }
        let mut s1 = Vec::with_capacity(64); let mut s2 = Vec::with_capacity(64);
        s1.push((u, 0u64)); s2.push((v, 0u64));
        let mut matched = 0u64;
        let mut iters = 0u32;
        while let (Some((a, oa)), Some((b, ob))) = (s1.pop(), s2.pop()) {
            iters += 1;
            if iters > 100_000 { self.aborted = true; return matched; }
            let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
            let rem_a = na.len - oa; let rem_b = nb.len - ob;
            if rem_a == 0 { s2.push((b, ob)); continue; }
            if rem_b == 0 { s1.push((a, oa)); continue; }
            if a == b && oa == ob { matched += rem_a; continue; }
            if na.is_run && nb.is_run {
                if na.bit != nb.bit { break; }
                let m = rem_a.min(rem_b); matched += m;
                if rem_a > m { s1.push((a, oa + m)); }
                if rem_b > m { s2.push((b, ob + m)); }
                continue;
            }
            if oa == 0 && ob == 0 && na.first_sym != nb.first_sym { break; }
            let expand_a = !na.is_run && (nb.is_run || na.height >= nb.height);
            let expand_b = !nb.is_run && (na.is_run || nb.height >= na.height);
            if expand_a {
                let llen = self.nodes[na.left as usize].len;
                if oa < llen { s1.push((na.right, 0)); s1.push((na.left, oa)); } else { s1.push((na.right, oa - llen)); }
            } else { s1.push((a, oa)); }
            if expand_b {
                let llen = self.nodes[nb.left as usize].len;
                if ob < llen { s2.push((nb.right, 0)); s2.push((nb.left, ob)); } else { s2.push((nb.right, ob - llen)); }
            } else { s2.push((b, ob)); }
        }
        matched
    }
    #[inline] fn eq_rope(&mut self, u: u32, v: u32) -> bool { u == v || (self.nodes[u as usize].len == self.nodes[v as usize].len && self.lcp(u, v) == self.nodes[u as usize].len) }
    fn strip_prefix_padded(&mut self, u: u32, pref: u32) -> Option<u32> {
        if pref == 0 { return Some(u); }
        if u == 0 { return if self.is_all_ones(pref) { Some(0) } else { None }; }
        if self.first_sym(u) != self.first_sym(pref) { return None; }
        let l = self.lcp(u, pref); let lp = self.len(pref);
        if l == lp { return Some(self.suffix(u, lp)); }
        let lu = self.len(u);
        if l == lu { let rem = self.suffix(pref, lu); return if self.is_all_ones(rem) { Some(0) } else { None }; }
        None
    }
    fn expand_bits(&self, u: u32, limit: usize, out: &mut Vec<u8>) {
        if u == 0 || out.len() >= limit { return; }
        let n = self.nodes[u as usize];
        if n.is_run {
            let take = (n.len as usize).min(limit - out.len());
            for _ in 0..take { out.push(n.bit); }
        } else {
            self.expand_bits(n.left, limit, out);
            self.expand_bits(n.right, limit, out);
        }
    }
}

#[inline] fn z_comp(z1: (i64, i64), z2: (i64, i64)) -> (i64, i64) { (z1.0.saturating_add(z2.0), z1.1.min(z2.1.saturating_sub(z1.0))) }
#[inline] fn z_pow(z: (i64, i64), n: u64) -> (i64, i64) {
    if n == 0 { return (0, 0); } if n == 1 { return z; }
    let ni = n.min(1_000_000_000) as i64;
    if z.0 >= 0 { (ni.saturating_mul(z.0), z.1.saturating_sub((ni - 1).saturating_mul(z.0))) }
    else { (ni.saturating_mul(z.0), z.1) }
}
#[inline] fn top_comp(t1: (i64, i64), t2: (i64, i64)) -> (i64, i64) { (t1.0.saturating_add(t2.0), t1.1.max(t2.1.saturating_sub(t1.0))) }
#[inline] fn top_pow(t: (i64, i64), n: u64) -> (i64, i64) {
    if n == 0 { return (0, 0); } if n == 1 { return t; }
    let ni = n.min(1_000_000_000) as i64;
    if t.0 >= 0 { (ni.saturating_mul(t.0), t.1) }
    else { (ni.saturating_mul(t.0), t.1.saturating_sub((ni - 1).saturating_mul(t.0))) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FgKind {
    Run { sym: i32 },
    Repeat { base: u32, cnt: u64 },
    Cat { left: u32, right: u32 },
}

#[derive(Clone, Copy, Debug)]
struct FgNode {
    kind: FgKind,
    len: u64,
    first_sym: i32,
    first_cnt: u64,
    height: u16,
    z_aff: (i64, i64),
    top_aff: (i64, i64),
    cost: u32,
    eff_cost: u32,
}

struct FgStore {
    nodes: Vec<FgNode>,
    run_intern: HashMap<(i32, u64), u32>,
    rep_intern: HashMap<(u32, u64), u32>,
    cat_intern: HashMap<(u32, u32), u32>,
    sym_z: HashMap<i32, (i64, i64)>,
    sym_top: HashMap<i32, (i64, i64)>,
    sym_cost: HashMap<i32, u32>,
    sym_eff: HashMap<i32, u32>,
    lift_atoms: HashMap<u32, i32>,
    sym_to_lift: HashMap<i32, u32>,
    sym_to_lift_inv: HashMap<i32, u32>,
    sym_to_lift_wid: HashMap<i32, i32>,
    next_sym: i32,
    memo: HashMap<i32, (u32, u32)>,
    aborted: bool,
    enable_repeat: bool,
}

impl FgStore {
    fn new(enable_repeat: bool) -> Self {
        let empty = FgNode {
            kind: FgKind::Run { sym: 0 }, len: 0, first_sym: 0, first_cnt: 0, height: 0,
            z_aff: (0, 0), top_aff: (0, 0), cost: 0, eff_cost: 0,
        };
        let mut sym_z = HashMap::new(); sym_z.insert(1, (-1, 1)); sym_z.insert(-1, (1, 0));
        let mut sym_top = HashMap::new(); sym_top.insert(1, (-1, 2)); sym_top.insert(-1, (1, 1));
        let mut sym_cost = HashMap::new(); sym_cost.insert(1, 1); sym_cost.insert(-1, 1);
        let mut sym_eff = HashMap::new(); sym_eff.insert(1, 1); sym_eff.insert(-1, 1);
        let mut memo = HashMap::with_capacity(512); memo.insert(0, (0, 0));
        FgStore {
            nodes: vec![empty], run_intern: HashMap::with_capacity(256),
            rep_intern: HashMap::with_capacity(128), cat_intern: HashMap::with_capacity(1024),
            sym_z, sym_top, sym_cost, sym_eff, lift_atoms: HashMap::new(), sym_to_lift: HashMap::new(),
            sym_to_lift_inv: HashMap::new(), sym_to_lift_wid: HashMap::new(), next_sym: 2,
            memo, aborted: false, enable_repeat,
        }
    }
    #[inline] fn len(&self, u: u32) -> u64 { self.nodes[u as usize].len }
    #[inline] fn z(&self, u: u32) -> (i64, i64) { self.nodes[u as usize].z_aff }
    #[inline] fn top(&self, u: u32) -> (i64, i64) { self.nodes[u as usize].top_aff }
    #[inline] fn cost(&self, u: u32) -> u32 { self.nodes[u as usize].cost }
    #[inline] fn eff_cost(&self, u: u32) -> u32 { self.nodes[u as usize].eff_cost }

    fn mk_run(&mut self, sym: i32, cnt: u64) -> u32 {
        if cnt == 0 { return 0; }
        if let Some(&id) = self.run_intern.get(&(sym, cnt)) { return id; }
        let z_aff = z_pow(self.sym_z[&sym], cnt);
        let top_aff = top_pow(self.sym_top[&sym], cnt);
        let cost = if sym.abs() == 1 { 1 } else { (self.sym_cost[&sym] as u64).saturating_mul(cnt).min(1000) as u32 };
        let eff_cost = if sym.abs() == 1 { 1 } else { (self.sym_eff[&sym] + if cnt > 1 { 1 } else { 0 }).min(1000) };
        let id = self.nodes.len() as u32;
        self.nodes.push(FgNode {
            kind: FgKind::Run { sym }, len: cnt, first_sym: sym, first_cnt: cnt, height: 1,
            z_aff, top_aff, cost, eff_cost,
        });
        self.run_intern.insert((sym, cnt), id); id
    }

    fn mk_repeat(&mut self, base: u32, cnt: u64) -> u32 {
        if cnt == 0 || base == 0 { return 0; }
        if cnt == 1 { return base; }
        let nb = self.nodes[base as usize];
        match nb.kind {
            FgKind::Run { sym } => return self.mk_run(sym, nb.len.saturating_mul(cnt)),
            FgKind::Repeat { base: b0, cnt: c0 } => return self.mk_repeat(b0, c0.saturating_mul(cnt)),
            FgKind::Cat { .. } => {}
        }
        if let Some(&id) = self.rep_intern.get(&(base, cnt)) { return id; }
        let len = nb.len.saturating_mul(cnt);
        let first_sym = nb.first_sym;
        let first_cnt = if nb.first_cnt == nb.len { len } else { nb.first_cnt };
        let z_aff = z_pow(nb.z_aff, cnt);
        let top_aff = top_pow(nb.top_aff, cnt);
        let cost = (nb.cost as u64).saturating_mul(cnt).min(1000) as u32;
        let eff_cost = nb.eff_cost.saturating_add(1).min(1000);
        let id = self.nodes.len() as u32;
        // Keep height = 1 so Repeat stays an atomic periodic-run leaf in AVL balancing!
        self.nodes.push(FgNode {
            kind: FgKind::Repeat { base, cnt }, len, first_sym, first_cnt, height: 1,
            z_aff, top_aff, cost, eff_cost,
        });
        self.rep_intern.insert((base, cnt), id); id
    }

    fn try_fuse_direct(&mut self, a: u32, b: u32) -> Option<u32> {
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        if let (FgKind::Run { sym: sa }, FgKind::Run { sym: sb }) = (na.kind, nb.kind) {
            if sa == sb { return Some(self.mk_run(sa, na.len.saturating_add(nb.len))); }
        }
        if !self.enable_repeat { return None; }
        if a == b && na.len <= 16 { return Some(self.mk_repeat(a, 2)); }
        match (na.kind, nb.kind) {
            (FgKind::Repeat { base: b1, cnt: c1 }, FgKind::Repeat { base: b2, cnt: c2 }) if b1 == b2 => {
                Some(self.mk_repeat(b1, c1.saturating_add(c2)))
            }
            (FgKind::Repeat { base, cnt }, _) if b == base => Some(self.mk_repeat(base, cnt.saturating_add(1))),
            (_, FgKind::Repeat { base, cnt }) if a == base => Some(self.mk_repeat(base, cnt.saturating_add(1))),
            _ => None,
        }
    }

    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; } if b == 0 { return a; }
        if let Some(fused) = self.try_fuse_direct(a, b) { return fused; }
        if let Some(&id) = self.cat_intern.get(&(a, b)) { return id; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        let len = na.len.saturating_add(nb.len);
        let first_sym = na.first_sym;
        let first_cnt = if na.first_cnt == na.len && nb.first_sym == na.first_sym { na.first_cnt.saturating_add(nb.first_cnt) } else { na.first_cnt };
        let height = 1 + na.height.max(nb.height);
        let z_aff = z_comp(na.z_aff, nb.z_aff);
        let top_aff = top_comp(na.top_aff, nb.top_aff);
        let cost = na.cost.saturating_add(nb.cost).min(1000);
        let eff_cost = na.eff_cost.saturating_add(nb.eff_cost).min(1000);
        let id = self.nodes.len() as u32;
        self.nodes.push(FgNode {
            kind: FgKind::Cat { left: a, right: b }, len, first_sym, first_cnt, height,
            z_aff, top_aff, cost, eff_cost,
        });
        self.cat_intern.insert((a, b), id); id
    }

    fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; } if b == 0 { return a; }
        if let Some(fused) = self.try_fuse_direct(a, b) { return fused; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        // Seam periodic-run peeling for left- and right-associative chains:
        // e.g. `((x_0 ; lift(X_0)) ; x_0) ; lift(X_0)` -> `Repeat(cat(x_0, lift(X_0)), 2)`!
        if self.enable_repeat {
            if let FgKind::Cat { left: al, right: ar } = na.kind {
                if let Some(f2) = self.try_fuse_direct(ar, b) {
                    return self.concat(al, f2);
                }
                if self.nodes[ar as usize].len + nb.len <= 8 {
                    let cand = self.mk_cat_raw(ar, b);
                    if let Some(f2) = self.try_fuse_direct(al, cand) {
                        return f2;
                    }
                    if let FgKind::Cat { left: all, right: alr } = self.nodes[al as usize].kind {
                        if let Some(f3) = self.try_fuse_direct(alr, cand) {
                            return self.concat(all, f3);
                        }
                    }
                }
            }
            if let FgKind::Cat { left: bl, right: br } = nb.kind {
                if let Some(f2) = self.try_fuse_direct(a, bl) {
                    return self.concat(f2, br);
                }
                if na.len + self.nodes[bl as usize].len <= 8 {
                    let cand = self.mk_cat_raw(a, bl);
                    if let Some(f2) = self.try_fuse_direct(cand, br) {
                        return f2;
                    }
                    if let FgKind::Cat { left: brl, right: brr } = self.nodes[br as usize].kind {
                        if let Some(f3) = self.try_fuse_direct(cand, brl) {
                            return self.concat(f3, brr);
                        }
                    }
                }
            }
        }
        if na.height > nb.height + 1 {
            if let FgKind::Cat { left: al, right: ar } = na.kind {
                if self.nodes[al as usize].height >= self.nodes[ar as usize].height {
                    let nr = self.concat(ar, b); return self.concat(al, nr);
                }
                if let FgKind::Cat { left: arl, right: arr } = self.nodes[ar as usize].kind {
                    let nl = self.concat(al, arl); let nr = self.concat(arr, b); return self.concat(nl, nr);
                }
            }
        }
        if nb.height > na.height + 1 {
            if let FgKind::Cat { left: bl, right: br } = nb.kind {
                if self.nodes[br as usize].height >= self.nodes[bl as usize].height {
                    let nl = self.concat(a, bl); return self.concat(nl, br);
                }
                if let FgKind::Cat { left: bll, right: blr } = self.nodes[bl as usize].kind {
                    let nl = self.concat(a, bll); let nr = self.concat(blr, br); return self.concat(nl, nr);
                }
            }
        }
        self.mk_cat_raw(a, b)
    }

    fn prefix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 || u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return u; }
        match nu.kind {
            FgKind::Run { sym } => self.mk_run(sym, k),
            FgKind::Repeat { base, .. } => {
                let bl = self.nodes[base as usize].len;
                let q = k / bl; let r = k % bl;
                let p1 = self.mk_repeat(base, q);
                let p2 = self.prefix(base, r);
                self.concat(p1, p2)
            }
            FgKind::Cat { left, right } => {
                let llen = self.nodes[left as usize].len;
                if k <= llen { self.prefix(left, k) } else { let r = self.prefix(right, k - llen); self.concat(left, r) }
            }
        }
    }

    fn suffix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 { return u; } if u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return 0; }
        match nu.kind {
            FgKind::Run { sym } => self.mk_run(sym, nu.len - k),
            FgKind::Repeat { base, cnt } => {
                let bl = self.nodes[base as usize].len;
                let q = k / bl; let r = k % bl;
                if r == 0 { self.mk_repeat(base, cnt - q) }
                else {
                    let s1 = self.suffix(base, r);
                    let s2 = self.mk_repeat(base, cnt - q - 1);
                    self.concat(s1, s2)
                }
            }
            FgKind::Cat { left, right } => {
                let llen = self.nodes[left as usize].len;
                if k < llen { let l = self.suffix(left, k); self.concat(l, right) } else { self.suffix(right, k - llen) }
            }
        }
    }

    fn lcp(&mut self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 || self.aborted { return 0; }
        if u == v { return self.nodes[u as usize].len; }
        let mut s1 = Vec::with_capacity(64); let mut s2 = Vec::with_capacity(64);
        s1.push((u, 0u64)); s2.push((v, 0u64));
        let mut matched = 0u64;
        let mut iters = 0u32;
        while let (Some((a, oa)), Some((b, ob))) = (s1.pop(), s2.pop()) {
            iters += 1;
            if iters > 100_000 { self.aborted = true; return matched; }
            let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
            let rem_a = na.len - oa; let rem_b = nb.len - ob;
            if rem_a == 0 { s2.push((b, ob)); continue; }
            if rem_b == 0 { s1.push((a, oa)); continue; }
            if a == b && oa == ob { matched += rem_a; continue; }
            match (na.kind, nb.kind) {
                (FgKind::Run { sym: sa }, FgKind::Run { sym: sb }) => {
                    if sa != sb { break; }
                    let m = rem_a.min(rem_b); matched += m;
                    if rem_a > m { s1.push((a, oa + m)); }
                    if rem_b > m { s2.push((b, ob + m)); }
                    continue;
                }
                (FgKind::Repeat { base: ba, .. }, FgKind::Repeat { base: bb, .. }) if ba == bb => {
                    let bl = self.nodes[ba as usize].len;
                    if (oa % bl) == (ob % bl) {
                        let m = rem_a.min(rem_b); matched += m;
                        if rem_a > m { s1.push((a, oa + m)); }
                        if rem_b > m { s2.push((b, ob + m)); }
                        continue;
                    }
                }
                _ => {}
            }
            if oa == 0 && ob == 0 && na.first_sym != nb.first_sym { break; }
            // Peel one occurrence of Repeat before Cat expansion
            if let FgKind::Repeat { base: ba, cnt: ca } = na.kind {
                let bl = self.nodes[ba as usize].len;
                let idx = oa / bl; let off = oa % bl;
                if idx + 1 < ca { s1.push((a, (idx + 1) * bl)); }
                s1.push((ba, off));
                s2.push((b, ob));
                continue;
            }
            if let FgKind::Repeat { base: bb, cnt: cb } = nb.kind {
                let bl = self.nodes[bb as usize].len;
                let idx = ob / bl; let off = ob % bl;
                if idx + 1 < cb { s2.push((b, (idx + 1) * bl)); }
                s2.push((bb, off));
                s1.push((a, oa));
                continue;
            }
            let a_is_cat = matches!(na.kind, FgKind::Cat { .. });
            let b_is_cat = matches!(nb.kind, FgKind::Cat { .. });
            let expand_a = a_is_cat && (!b_is_cat || na.height >= nb.height);
            let expand_b = b_is_cat && (!a_is_cat || nb.height >= na.height);
            if expand_a {
                if let FgKind::Cat { left, right } = na.kind {
                    let llen = self.nodes[left as usize].len;
                    if oa < llen { s1.push((right, 0)); s1.push((left, oa)); } else { s1.push((right, oa - llen)); }
                }
            } else { s1.push((a, oa)); }
            if expand_b {
                if let FgKind::Cat { left, right } = nb.kind {
                    let llen = self.nodes[left as usize].len;
                    if ob < llen { s2.push((right, 0)); s2.push((left, ob)); } else { s2.push((right, ob - llen)); }
                }
            } else { s2.push((b, ob)); }
        }
        matched
    }
    fn fg_concat(&mut self, a: (u32, u32), b: (u32, u32)) -> (u32, u32) {
        let (af, ai) = a; let (bf, bi) = b;
        if af == 0 { return b; } if bf == 0 { return a; }
        let c = self.lcp(ai, bf);
        if c == 0 { return (self.concat(af, bf), self.concat(bi, ai)); }
        let la = self.len(af); let lb = self.len(bf);
        let af2 = if c < la { self.prefix(af, la - c) } else { 0 };
        let ai2 = if c < la { self.suffix(ai, c) } else { 0 };
        let bf2 = if c < lb { self.suffix(bf, c) } else { 0 };
        let bi2 = if c < lb { self.prefix(bi, lb - c) } else { 0 };
        (self.concat(af2, bf2), self.concat(bi2, ai2))
    }
    fn fg_inv(&self, a: (u32, u32)) -> (u32, u32) { (a.1, a.0) }
    fn fg_lift(&mut self, inner: (u32, u32), inner_wid: i32) -> (u32, u32) {
        if inner.0 == 0 { return (0, 0); }
        let s = if let Some(&ex) = self.lift_atoms.get(&inner.0) {
            if inner_wid != 0 { self.sym_to_lift_wid.entry(ex).or_insert(inner_wid); }
            ex
        } else {
            let ns = self.next_sym; self.next_sym += 1;
            self.lift_atoms.insert(inner.0, ns);
            self.sym_to_lift.insert(ns, inner.0);
            self.sym_to_lift_inv.insert(ns, inner.1);
            if inner_wid != 0 { self.sym_to_lift_wid.insert(ns, inner_wid); }
            self.sym_z.insert(ns, (0, 0)); self.sym_z.insert(-ns, (0, 0));
            let (du, ru) = self.top(inner.0);
            self.sym_top.insert(ns, (du, ru + 1));
            self.sym_top.insert(-ns, (-du, (ru + 1 + du).max(1)));
            let ic = (1 + self.cost(inner.0)).min(1000);
            self.sym_cost.insert(ns, ic); self.sym_cost.insert(-ns, ic);
            let ie = if inner_wid != 0 && self.len(inner.0) <= 256 { 2 } else { (1 + self.eff_cost(inner.0)).min(1000) };
            self.sym_eff.insert(ns, ie); self.sym_eff.insert(-ns, ie);
            ns
        };
        (self.mk_run(s, 1), self.mk_run(-s, 1))
    }
    fn canon(&mut self, words: &[Wire], wid: i32) -> (u32, u32) {
        if self.aborted { return (0, 0); }
        if let Some(&r) = self.memo.get(&wid) { return r; }
        let mut stack: Vec<(i32, bool)> = vec![(wid, false)];
        while let Some((cur, done)) = stack.pop() {
            if self.aborted { return (0, 0); }
            if self.memo.contains_key(&cur) { continue; }
            if cur < 0 {
                if let Some(&pos) = self.memo.get(&(-cur)) {
                    let r = self.fg_inv(pos);
                    self.memo.insert(cur, r);
                } else {
                    stack.push((cur, true));
                    stack.push((-cur, false));
                }
                continue;
            }
            match words[cur as usize] {
                Wire::Id => { self.memo.insert(cur, (0, 0)); }
                Wire::X => {
                    let r = (self.mk_run(1, 1), self.mk_run(-1, 1));
                    self.memo.insert(cur, r);
                }
                Wire::Raise0(m) => {
                    let r = if m == 0 { (0, 0) } else { (self.mk_run(-1, m as u64), self.mk_run(1, m as u64)) };
                    self.memo.insert(cur, r);
                }
                Wire::Lift(u) => {
                    if done || self.memo.contains_key(&u) {
                        let cu = self.memo[&u];
                        let r = self.fg_lift(cu, u);
                        self.memo.insert(cur, r);
                    } else {
                        stack.push((cur, true));
                        stack.push((u, false));
                    }
                }
                Wire::Cat(u, v) => {
                    if done || (self.memo.contains_key(&u) && self.memo.contains_key(&v)) {
                        let cu = self.memo[&u];
                        let cv = self.memo[&v];
                        let r = self.fg_concat(cu, cv);
                        self.memo.insert(cur, r);
                    } else {
                        stack.push((cur, true));
                        if !self.memo.contains_key(&v) { stack.push((v, false)); }
                        if !self.memo.contains_key(&u) { stack.push((u, false)); }
                    }
                }
            }
        }
        self.memo[&wid]
    }
    fn fg_concat_list(&mut self, words: &[Wire], lst: &[i32]) -> (u32, u32) {
        let mut acc = (0, 0);
        for &w in lst { let cw = self.canon(words, w); acc = self.fg_concat(acc, cw); }
        acc
    }
}

#[derive(Clone, Copy, Debug)]
enum FusedPiece { Ray { r: i64, shift: i64 }, ZeroRay { min_z: u64, slope_sh: i64 }, Cell { s1: i64, p1: u32, s2: i64, p2: u32 } }
fn normalize_piece(st: &BitStore, pc: FusedPiece) -> FusedPiece {
    if let FusedPiece::Cell { s1, p1, s2, p2 } = pc {
        if s1 == 0 && s2 == 0 && st.is_all_zeros(p1) && st.is_all_zeros(p2) {
            let l1 = st.len(p1); let l2 = st.len(p2);
            return FusedPiece::ZeroRay { min_z: l1, slope_sh: (l1 as i64) - (l2 as i64) };
        }
    }
    pc
}
fn apply_piece(st: &mut BitStore, pc: FusedPiece, slot: i64, frac: u32) -> Option<(i64, u32)> {
    match pc {
        FusedPiece::Ray { r, shift } => if slot >= r { Some((slot + shift, frac)) } else { None },
        FusedPiece::ZeroRay { min_z, slope_sh } => {
            if slot != 0 { return None; }
            if min_z > 0 && (frac == 0 || st.first_sym(frac) != 0 || st.first_cnt(frac) < min_z) { return None; }
            if slope_sh == 0 { Some((0, frac)) }
            else if slope_sh < 0 { let zp = st.mk_run(0, (-slope_sh) as u64); Some((0, st.concat(zp, frac))) }
            else { Some((0, st.suffix(frac, slope_sh as u64))) }
        }
        FusedPiece::Cell { s1, p1, s2, p2 } => {
            if slot != s1 { return None; }
            let tail = st.strip_prefix_padded(frac, p1)?;
            let raw = st.concat(p2, tail);
            Some((s2, st.strip_trailing_ones(raw)))
        }
    }
}
fn zero_ray_to_cell(st: &mut BitStore, min_z: u64, slope_sh: i64) -> FusedPiece {
    let in_p = if min_z > 0 { st.mk_run(0, min_z) } else { 0 };
    let out_z = ((min_z as i64) - slope_sh) as u64;
    let out_p = if out_z > 0 { st.mk_run(0, out_z) } else { 0 };
    FusedPiece::Cell { s1: 0, p1: in_p, s2: 0, p2: out_p }
}
fn comp_pieces(st: &mut BitStore, mut pu: FusedPiece, mut pv: FusedPiece) -> FusedPiece {
    match (pu, pv) {
        (FusedPiece::Ray { r: r1, shift: a1 }, FusedPiece::Ray { r: r2, shift: a2 }) => return FusedPiece::Ray { r: r1.max(r2 - a1), shift: a1 + a2 },
        (FusedPiece::Ray { shift: a1, .. }, other) => {
            let c2 = match other { FusedPiece::ZeroRay { min_z, slope_sh } => zero_ray_to_cell(st, min_z, slope_sh), x => x };
            if let FusedPiece::Cell { s1: s2, p1: q1, s2: s3, p2: q2 } = c2 { return normalize_piece(st, FusedPiece::Cell { s1: s2 - a1, p1: q1, s2: s3, p2: q2 }); }
            unreachable!()
        }
        (FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 }, FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 }) => {
            let k_need = (k1 as i64).max((k2 as i64) + d1).max(d1 + d2).max(0) as u64;
            return FusedPiece::ZeroRay { min_z: k_need, slope_sh: d1 + d2 };
        }
        _ => {}
    }
    if let FusedPiece::ZeroRay { min_z, slope_sh } = pu { pu = zero_ray_to_cell(st, min_z, slope_sh); }
    if let FusedPiece::ZeroRay { min_z, slope_sh } = pv { pv = zero_ray_to_cell(st, min_z, slope_sh); }
    let (s1, p1, s2, p2) = match pu { FusedPiece::Cell { s1, p1, s2, p2 } => (s1, p1, s2, p2), _ => unreachable!() };
    if let FusedPiece::Ray { shift: a2, .. } = pv { return normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s2 + a2, p2 }); }
    let (s2b, q1, s3, q2) = match pv { FusedPiece::Cell { s1, p1, s2, p2 } => (s1, p1, s2, p2), _ => unreachable!() };
    debug_assert_eq!(s2, s2b);
    let lcp = st.lcp(p2, q1);
    if st.aborted { return FusedPiece::Ray { r: 0, shift: 0 }; }
    let lp2 = st.len(p2); let lq1 = st.len(q1);
    if lcp == lq1 { let rem = st.suffix(p2, lq1); let out_p = st.concat(q2, rem); normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s3, p2: out_p }) }
    else if lcp == lp2 { let need = st.suffix(q1, lp2); let in_p = st.concat(p1, need); normalize_piece(st, FusedPiece::Cell { s1, p1: in_p, s2: s3, p2: q2 }) }
    else { panic!("Incompatible fused piece comp: pu={:?} pv={:?}", pu, pv); }
}
fn piece_eq(st: &mut BitStore, a: FusedPiece, b: FusedPiece) -> bool {
    match (a, b) {
        (FusedPiece::Ray { r: r1, shift: s1 }, FusedPiece::Ray { r: r2, shift: s2 }) => r1 == r2 && s1 == s2,
        (FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 }, FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 }) => k1 == k2 && d1 == d2,
        (FusedPiece::Cell { s1: a1, p1: pa1, s2: a2, p2: pa2 }, FusedPiece::Cell { s1: b1, p1: pb1, s2: b2, p2: pb2 }) => a1 == b1 && a2 == b2 && st.eq_rope(pa1, pb1) && st.eq_rope(pa2, pb2),
        _ => false,
    }
}
fn piece_subsumes(st: &mut BitStore, big: FusedPiece, small: FusedPiece) -> bool {
    if piece_eq(st, big, small) { return true; }
    match (big, small) {
        (FusedPiece::Ray { r: rb, shift: ab }, FusedPiece::Ray { r: rs, shift: as_ }) => as_ == ab && rs >= rb,
        (FusedPiece::Ray { r: rb, shift: ab }, FusedPiece::Cell { s1, p1, s2, p2 }) => s1 >= rb && s2 == s1 + ab && st.eq_rope(p1, p2),
        (FusedPiece::ZeroRay { min_z: kb, slope_sh: db }, FusedPiece::ZeroRay { min_z: ks, slope_sh: ds }) => ds == db && ks >= kb,
        (FusedPiece::ZeroRay { min_z: kb, slope_sh: db }, FusedPiece::Cell { s1, p1, s2, p2 }) => {
            if s1 != 0 || s2 != 0 { return false; }
            let l1 = st.len(p1) as i64; let l2 = st.len(p2) as i64;
            if l1 - l2 != db { return false; }
            let z1 = if p1 != 0 && st.first_sym(p1) == 0 { st.first_cnt(p1) } else { 0 };
            if z1 < kb { return false; }
            if db <= 0 { let zp = st.mk_run(0, (-db) as u64); let cat = st.concat(zp, p1); st.eq_rope(p2, cat) }
            else { let suf = st.suffix(p1, db as u64); st.eq_rope(p2, suf) }
        }
        (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::Cell { s1: t1, p1: q1, s2: t2, p2: q2 }) => {
            if s1 != t1 || s2 != t2 { return false; }
            let lp1 = st.len(p1); let lq1 = st.len(q1); let lp2 = st.len(p2); let lq2 = st.len(q2);
            if lp1 > lq1 || (lq1 - lp1) != (lq2 - lp2) { return false; }
            if lp1 > 0 && st.lcp(q1, p1) < lp1 { return false; }
            if lp2 > 0 && st.lcp(q2, p2) < lp2 { return false; }
            let sq1 = st.suffix(q1, lp1); let sq2 = st.suffix(q2, lp2); st.eq_rope(sq1, sq2)
        }
        _ => false,
    }
}
fn try_coalesce_pair(st: &mut BitStore, a: FusedPiece, b: FusedPiece) -> Option<FusedPiece> {
    if piece_subsumes(st, a, b) { return Some(a); }
    if piece_subsumes(st, b, a) { return Some(b); }
    match (a, b) {
        (FusedPiece::Ray { r: r1, shift: s1 }, FusedPiece::Ray { r: r2, shift: s2 }) if s1 == s2 => Some(FusedPiece::Ray { r: r1.min(r2), shift: s1 }),
        (FusedPiece::Ray { r, shift: sh }, FusedPiece::Cell { s1, p1, s2, p2 })
        | (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::Ray { r, shift: sh }) => {
            if p1 == 0 && p2 == 0 && s1 + 1 == r && s2 == s1 + sh { Some(FusedPiece::Ray { r: s1, shift: sh }) } else { None }
        }
        (FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 }, FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 }) if d1 == d2 => Some(FusedPiece::ZeroRay { min_z: k1.min(k2), slope_sh: d1 }),
        (FusedPiece::ZeroRay { min_z: kp1, slope_sh: d }, FusedPiece::Cell { s1, p1, s2, p2 })
        | (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::ZeroRay { min_z: kp1, slope_sh: d }) => {
            if kp1 >= 1 && s1 == 0 && s2 == 0 {
                let k = kp1 - 1;
                if d <= (k as i64) && st.len(p1) == k + 1 && st.len(p2) == ((k as i64) - d + 1) as u64
                    && st.last_sym(p1) == 1 && st.last_sym(p2) == 1 {
                    let pref1 = if k > 0 { st.prefix(p1, k) } else { 0 };
                    let l2p = ((k as i64) - d) as u64;
                    let pref2 = if l2p > 0 { st.prefix(p2, l2p) } else { 0 };
                    if st.is_all_zeros(pref1) && st.is_all_zeros(pref2) { return Some(FusedPiece::ZeroRay { min_z: k, slope_sh: d }); }
                }
            }
            None
        }
        (FusedPiece::Cell { s1: s1a, p1: p1a, s2: s2a, p2: p2a }, FusedPiece::Cell { s1: s1b, p1: p1b, s2: s2b, p2: p2b }) => {
            if s1a == s1b && s2a == s2b {
                let l1a = st.len(p1a); let l1b = st.len(p1b); let l2a = st.len(p2a); let l2b = st.len(p2b);
                if l1a == l1b && l2a == l2b && l1a >= 1 && l2a >= 1
                    && st.last_sym(p1a) == st.last_sym(p2a) && st.last_sym(p1b) == st.last_sym(p2b) && st.last_sym(p1a) != st.last_sym(p1b) {
                    let par1a = if l1a > 1 { st.prefix(p1a, l1a - 1) } else { 0 };
                    let par1b = if l1b > 1 { st.prefix(p1b, l1b - 1) } else { 0 };
                    if st.eq_rope(par1a, par1b) {
                        let par2a = if l2a > 1 { st.prefix(p2a, l2a - 1) } else { 0 };
                        let par2b = if l2b > 1 { st.prefix(p2b, l2b - 1) } else { 0 };
                        if st.eq_rope(par2a, par2b) {
                            return Some(normalize_piece(st, FusedPiece::Cell { s1: s1a, p1: par1a, s2: s2a, p2: par2a }));
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}
fn piece_x0_pow(st: &mut BitStore, slot: i64, frac: u32, m: u64) -> FusedPiece {
    if m == 0 { return FusedPiece::Ray { r: 0, shift: 0 }; }
    if slot >= 1 { return FusedPiece::Ray { r: 1, shift: m as i64 }; }
    if frac == 0 || st.first_sym(frac) == 1 { return FusedPiece::Cell { s1: 0, p1: st.mk_run(1, 1), s2: m as i64, p2: 0 }; }
    let kf = st.first_cnt(frac);
    if kf >= m { return FusedPiece::ZeroRay { min_z: m, slope_sh: m as i64 }; }
    let z = st.mk_run(0, kf); let o = st.mk_run(1, 1);
    FusedPiece::Cell { s1: 0, p1: st.concat(z, o), s2: (m - kf) as i64, p2: 0 }
}
fn piece_cap_x0_pow(st: &mut BitStore, slot: i64, _frac: u32, m: u64) -> FusedPiece {
    if m == 0 { return FusedPiece::Ray { r: 0, shift: 0 }; }
    if slot >= (m as i64) + 1 { return FusedPiece::Ray { r: (m as i64) + 1, shift: -(m as i64) }; }
    if slot >= 1 {
        let rem = m - ((slot - 1) as u64);
        let outp = if rem > 1 { let z = st.mk_run(0, rem - 1); let o = st.mk_run(1, 1); st.concat(z, o) } else { st.mk_run(1, 1) };
        return FusedPiece::Cell { s1: slot, p1: 0, s2: 0, p2: outp };
    }
    FusedPiece::ZeroRay { min_z: 0, slope_sh: -(m as i64) }
}
fn lift_piece(st: &mut BitStore, pu: FusedPiece, s: i64) -> FusedPiece {
    if s == 0 { return pu; }
    match pu {
        FusedPiece::Ray { r, shift } => FusedPiece::Ray { r: r + s, shift },
        FusedPiece::ZeroRay { min_z, slope_sh } => {
            if let FusedPiece::Cell { s1, p1, s2, p2 } = zero_ray_to_cell(st, min_z, slope_sh) {
                FusedPiece::Cell { s1: s1 + s, p1, s2: s2 + s, p2 }
            } else { unreachable!() }
        }
        FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell { s1: s1 + s, p1, s2: s2 + s, p2 },
    }
}

fn invert_piece(pc: FusedPiece) -> FusedPiece {
    match pc {
        FusedPiece::Ray { r, shift } => FusedPiece::Ray { r: r + shift, shift: -shift },
        FusedPiece::ZeroRay { min_z, slope_sh } => FusedPiece::ZeroRay { min_z: ((min_z as i64) - slope_sh).max(0) as u64, slope_sh: -slope_sh },
        FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell { s1: s2, p1: p2, s2: s1, p2: p1 },
    }
}
fn is_identity_piece(st: &mut BitStore, pc: FusedPiece) -> bool {
    match pc {
        FusedPiece::Ray { shift, .. } => shift == 0,
        FusedPiece::ZeroRay { slope_sh, .. } => slope_sh == 0,
        FusedPiece::Cell { s1, p1, s2, p2 } => s1 == s2 && st.eq_rope(p1, p2),
    }
}

#[derive(Clone, Copy, Debug)]
enum Wire { Id, X, Raise0(u32), Lift(i32), Cat(i32, i32) }

#[derive(Clone, Debug)]
enum BandKind { Base(i32), Lift(i64, usize), Conj((u32, u32), i32, usize), Comp(Vec<(i64, usize)>) }
#[derive(Clone, Debug)]
struct BandNode { kind: BandKind, s_lo: i64, r_hi: i64, z_lo: i64, z_hi: i64, disjoint: bool, conj_depth: u8 }
impl BandNode { #[inline] fn is_unit(&self) -> bool { self.s_lo == 0 && self.r_hi == 1 } }
#[derive(Clone, Copy, Debug)]
struct BandForm { rl: (u32, u32), c: Option<usize>, rr: (u32, u32), rl_wid: i32, rr_wid: i32 }
#[derive(Clone, Debug)]
struct ConjPowDesc { base_g: i32, power: u64, l_facs: Vec<i32>, r_facs: Vec<i32> }

struct H7Engine {
    enable_h8: bool,
    st: BitStore,
    fg: FgStore,
    cache: HashMap<i32, Vec<FusedPiece>>,
    fg_cache: HashMap<u32, Vec<FusedPiece>>,
    band_eval_cache: HashMap<usize, Vec<FusedPiece>>,
    z_memo: HashMap<i32, (i64, i64)>,
    t_memo: HashMap<i32, (i64, i64)>,
    pow_memo: HashMap<i32, Option<ConjPowDesc>>,
    unit_supp_memo: HashMap<i32, Option<(i64, i64)>>,
    band_nodes: Vec<BandNode>,
    band_intern_base: HashMap<(u32, i64, i64), usize>,
    band_intern_lift: HashMap<(i64, usize), usize>,
    band_intern_conj: HashMap<(u32, usize), usize>,
    band_intern_comp: HashMap<Vec<(i64, usize)>, usize>,
    band_inv_memo: HashMap<usize, usize>,
    bf_memo: HashMap<i32, Option<BandForm>>,
    bf_analyzing: HashSet<i32>,
    trav_cache: HashMap<(usize, i64, i64, i64), Vec<(u64, i64, i64, FusedPiece)>>,
    wid_cat_intern: HashMap<(i32, i32), i32>,
    wid_lift_intern: HashMap<i32, i32>,
    fg2wid_memo: HashMap<u32, i32>,
    fg_jumped: bool,
    in_analysis: bool,
    in_cert: bool,
    rec_depth: u32,
    total_calls: u64,
    ops_h7: u64,
    max_1q_ops: u64,
    band_route_hits: u64,
    band_trav_hits: u64,
    band_memo_hits: u64,
    conj_nodes_built: u64,
    h8_conj_fusions: u64,
    h8_conj_id_shortcuts: u64,
    h8_fg_run_jumps: u64,
    mpow_hits: u64,
    cell_germ_jumps: u64,
    max_canon_fgl: u64,
    op_cap: u64,
    slice_limit: u64,
    slice_hit: bool,
    start_time: Instant,
    time_cap_ms: u128,
    aborted: bool,
}

impl H7Engine {
    fn new(op_cap: u64, time_cap_ms: u128, enable_h8: bool) -> Self {
        let mut fg2wid_memo = HashMap::with_capacity(64);
        fg2wid_memo.insert(0, 0);
        H7Engine {
            enable_h8,
            st: BitStore::new(), fg: FgStore::new(enable_h8),
            cache: HashMap::with_capacity(256), fg_cache: HashMap::with_capacity(128),
            band_eval_cache: HashMap::with_capacity(64),
            z_memo: HashMap::with_capacity(512), t_memo: HashMap::with_capacity(512),
            pow_memo: HashMap::new(), unit_supp_memo: HashMap::new(),
            band_nodes: Vec::new(), band_intern_base: HashMap::new(), band_intern_lift: HashMap::new(),
            band_intern_conj: HashMap::new(), band_intern_comp: HashMap::new(), band_inv_memo: HashMap::new(),
            bf_memo: HashMap::new(), bf_analyzing: HashSet::new(), trav_cache: HashMap::new(),
            wid_cat_intern: HashMap::new(), wid_lift_intern: HashMap::new(), fg2wid_memo,
            fg_jumped: false, in_analysis: false, in_cert: false, rec_depth: 0,
            total_calls: 0, ops_h7: 0, max_1q_ops: 0,
            band_route_hits: 0, band_trav_hits: 0, band_memo_hits: 0,
            conj_nodes_built: 0, h8_conj_fusions: 0, h8_conj_id_shortcuts: 0,
            h8_fg_run_jumps: 0, mpow_hits: 0, cell_germ_jumps: 0,
            max_canon_fgl: 0, op_cap, slice_limit: u64::MAX, slice_hit: false,
            start_time: Instant::now(), time_cap_ms, aborted: false,
        }
    }
    #[inline] fn stopped(&self) -> bool { self.aborted || self.slice_hit }
    #[inline] fn check_abort(&mut self) -> bool {
        if self.aborted || self.slice_hit { return true; }
        if self.total_calls > self.slice_limit {
            self.slice_hit = true;
            return true;
        }
        if self.st.aborted || self.fg.aborted || self.total_calls > self.op_cap || self.rec_depth > 1500 {
            self.aborted = true;
            return true;
        }
        if (self.total_calls & 1023) == 0 && self.start_time.elapsed().as_millis() > self.time_cap_ms {
            self.aborted = true;
            return true;
        }
        false
    }
    #[inline] fn max_widths(&self) -> (usize, usize, usize, usize) {
        let wt = self.cache.values().map(|v| v.len()).max().unwrap_or(0);
        let wfg = self.fg_cache.values().map(|v| v.len()).max().unwrap_or(0);
        let wbe = self.band_eval_cache.values().map(|v| v.len()).max().unwrap_or(0);
        (wt.max(wfg).max(wbe), wt, wfg, wbe)
    }
    fn mk_wid_cat(&mut self, words: &mut Vec<Wire>, a: i32, b: i32) -> i32 {
        if a == 0 { return b; } if b == 0 { return a; } if a == -b { return 0; }
        if let Some(&id) = self.wid_cat_intern.get(&(a, b)) { return id; }
        if let Some(&id) = self.wid_cat_intern.get(&(-b, -a)) { return -id; }
        let id = words.len() as i32;
        words.push(Wire::Cat(a, b));
        self.wid_cat_intern.insert((a, b), id); id
    }
    fn mk_wid_lift(&mut self, words: &mut Vec<Wire>, a: i32) -> i32 {
        if a == 0 { return 0; }
        let aa = a.abs();
        let id = if let Some(&ex) = self.wid_lift_intern.get(&aa) { ex } else {
            let nid = words.len() as i32;
            words.push(Wire::Lift(aa));
            self.wid_lift_intern.insert(aa, nid); nid
        };
        if a > 0 { id } else { -id }
    }
    fn fg_to_wid(&mut self, words: &mut Vec<Wire>, u: u32) -> i32 {
        if let Some(&w) = self.fg2wid_memo.get(&u) { return w; }
        let node = self.fg.nodes[u as usize];
        let res = match node.kind {
            FgKind::Run { sym } => {
                let cnt = node.len;
                if sym == 1 {
                    if cnt == 1 { 1 } else if cnt <= 1_000_000 { let id = words.len() as i32; words.push(Wire::Raise0(cnt as u32)); -id } else { 0 }
                } else if sym == -1 {
                    if cnt == 1 { -1 } else if cnt <= 1_000_000 { let id = words.len() as i32; words.push(Wire::Raise0(cnt as u32)); id } else { 0 }
                } else {
                    let pos_s = sym.abs();
                    let w = self.fg.sym_to_lift_wid.get(&pos_s).copied().unwrap_or(0);
                    if w == 0 { return 0; }
                    let lw = self.mk_wid_lift(words, w);
                    let base = if sym > 0 { lw } else { -lw };
                    let mut acc = 0i32; let mut b = base; let mut n = cnt;
                    while n > 0 { if (n & 1) != 0 { acc = self.mk_wid_cat(words, acc, b); } n >>= 1; if n > 0 { b = self.mk_wid_cat(words, b, b); } }
                    acc
                }
            }
            FgKind::Repeat { base, cnt } => {
                let cw = self.fg_to_wid(words, base);
                if cw == 0 { return 0; }
                let mut acc = 0i32; let mut b = cw; let mut n = cnt;
                while n > 0 { if (n & 1) != 0 { acc = self.mk_wid_cat(words, acc, b); } n >>= 1; if n > 0 { b = self.mk_wid_cat(words, b, b); } }
                acc
            }
            FgKind::Cat { left, right } => {
                let wl = self.fg_to_wid(words, left);
                if wl == 0 { return 0; }
                let wr = self.fg_to_wid(words, right);
                if wr == 0 { return 0; }
                self.mk_wid_cat(words, wl, wr)
            }
        };
        self.fg2wid_memo.insert(u, res); res
    }
    fn split_suffix_wid(&mut self, words: &mut Vec<Wire>, full_fg: (u32, u32), full_wid: i32, keep_prefix_len: u64) -> i32 {
        let l = self.fg.len(full_fg.0);
        if keep_prefix_len == 0 { return 0; }
        if keep_prefix_len >= l { return full_wid; }
        let rem = l - keep_prefix_len;
        if keep_prefix_len <= 32 { let p = self.fg.prefix(full_fg.0, keep_prefix_len); return self.fg_to_wid(words, p); }
        if full_wid != 0 && rem <= 64 {
            let si = self.fg.prefix(full_fg.1, rem);
            let sw = self.fg_to_wid(words, si);
            if sw != 0 { return self.mk_wid_cat(words, full_wid, sw); }
        }
        let pref = self.fg.prefix(full_fg.0, keep_prefix_len);
        if self.fg.eff_cost(pref) <= 64 { return self.fg_to_wid(words, pref); }
        0
    }
    fn split_prefix_wid(&mut self, words: &mut Vec<Wire>, full_fg: (u32, u32), full_wid: i32, strip_prefix_len: u64) -> i32 {
        let l = self.fg.len(full_fg.0);
        if strip_prefix_len >= l { return 0; }
        if strip_prefix_len == 0 { return full_wid; }
        let keep_len = l - strip_prefix_len;
        if keep_len <= 32 { let s = self.fg.suffix(full_fg.0, strip_prefix_len); return self.fg_to_wid(words, s); }
        if full_wid != 0 && strip_prefix_len <= 64 {
            let pi = self.fg.suffix(full_fg.1, keep_len);
            let pw = self.fg_to_wid(words, pi);
            if pw != 0 { return self.mk_wid_cat(words, pw, full_wid); }
        }
        let suf = self.fg.suffix(full_fg.0, strip_prefix_len);
        if self.fg.eff_cost(suf) <= 64 { return self.fg_to_wid(words, suf); }
        0
    }
    fn cat_res(&mut self, words: &mut Vec<Wire>, a_fg: (u32, u32), a_w: i32, b_fg: (u32, u32), b_w: i32) -> ((u32, u32), i32) {
        let n_fg = self.fg.fg_concat(a_fg, b_fg);
        if n_fg.0 == 0 { return ((0, 0), 0); }
        if a_fg.0 == 0 { return (n_fg, b_w); }
        if b_fg.0 == 0 { return (n_fg, a_w); }
        if self.enable_h8 && a_w != 0 && b_w != 0 {
            let nw = self.mk_wid_cat(words, a_w, b_w);
            return (n_fg, nw);
        }
        (n_fg, 0)
    }
    fn eval_res(&mut self, words: &mut Vec<Wire>, u_fg: u32, wid: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        if u_fg == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if !self.enable_h8 || self.fg.eff_cost(u_fg) <= 32 || wid == 0 {
            return self.eval_fg_rope(words, u_fg, slot, frac);
        }
        self.eval_core(words, wid, slot, frac)
    }
    #[inline] fn piece_len(&self, pc: FusedPiece) -> u64 {
        match pc { FusedPiece::Cell { p1, p2, .. } => self.st.len(p1) + self.st.len(p2), _ => 0 }
    }
    #[inline] fn z_count(&self, frac: u32) -> i64 { if frac != 0 && self.st.first_sym(frac) == 0 { self.st.first_cnt(frac) as i64 } else { 0 } }
    fn shift_z(&mut self, frac: u32, d: i64) -> u32 {
        if d == 0 { return frac; }
        if d < 0 { let zp = self.st.mk_run(0, (-d) as u64); return self.st.concat(zp, frac); }
        let suf = self.st.suffix(frac, d as u64); self.st.strip_trailing_ones(suf)
    }
    fn prepend_zeros(&mut self, u: u32, c: i64) -> u32 {
        if c == 0 { return u; }
        let zp = self.st.mk_run(0, c as u64); self.st.concat(zp, u)
    }
    fn shift_piece_pos_fast(&mut self, pc: FusedPiece, c: i64) -> FusedPiece {
        if c == 0 { return pc; }
        match pc {
            FusedPiece::ZeroRay { min_z, slope_sh } => FusedPiece::ZeroRay { min_z: min_z + (c as u64), slope_sh },
            FusedPiece::Cell { s1: 0, p1, s2: 0, p2 } => {
                let q1 = self.prepend_zeros(p1, c); let q2 = self.prepend_zeros(p2, c);
                normalize_piece(&self.st, FusedPiece::Cell { s1: 0, p1: q1, s2: 0, p2: q2 })
            }
            _ => {
                let a = comp_pieces(&mut self.st, FusedPiece::ZeroRay { min_z: c as u64, slope_sh: c }, pc);
                comp_pieces(&mut self.st, a, FusedPiece::ZeroRay { min_z: 0, slope_sh: -c })
            }
        }
    }
    fn z_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.z_memo.get(&k) { return r; }
        let mut stack: Vec<(i32, bool)> = vec![(k, false)];
        while let Some((cur, done)) = stack.pop() {
            if cur == 0 { self.z_memo.insert(0, (0, 0)); continue; }
            if self.z_memo.contains_key(&cur) { continue; }
            if cur < 0 {
                if let Some(&(a, p)) = self.z_memo.get(&(-cur)) {
                    self.z_memo.insert(cur, (-a, p + a));
                } else {
                    stack.push((cur, true));
                    stack.push((-cur, false));
                }
                continue;
            }
            match words[cur as usize] {
                Wire::Id | Wire::Lift(_) => { self.z_memo.insert(cur, (0, 0)); }
                Wire::X => { self.z_memo.insert(cur, (-1, 1)); }
                Wire::Raise0(m) => { self.z_memo.insert(cur, (m as i64, 1 - (m as i64))); }
                Wire::Cat(u, v) => {
                    if done || (self.z_memo.contains_key(&u) && self.z_memo.contains_key(&v)) {
                        let zu = if u == 0 { (0, 0) } else { self.z_memo[&u] };
                        let zv = if v == 0 { (0, 0) } else { self.z_memo[&v] };
                        self.z_memo.insert(cur, z_comp(zu, zv));
                    } else {
                        stack.push((cur, true));
                        if v != 0 && !self.z_memo.contains_key(&v) { stack.push((v, false)); }
                        if u != 0 && !self.z_memo.contains_key(&u) { stack.push((u, false)); }
                    }
                }
            }
        }
        self.z_memo[&k]
    }
    fn top_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.t_memo.get(&k) { return r; }
        let mut stack: Vec<(i32, bool)> = vec![(k, false)];
        while let Some((cur, done)) = stack.pop() {
            if cur == 0 { self.t_memo.insert(0, (0, 0)); continue; }
            if self.t_memo.contains_key(&cur) { continue; }
            if cur < 0 {
                if let Some(&(d, r0)) = self.t_memo.get(&(-cur)) {
                    self.t_memo.insert(cur, (-d, (r0 + d).max(0)));
                } else {
                    stack.push((cur, true));
                    stack.push((-cur, false));
                }
                continue;
            }
            match words[cur as usize] {
                Wire::Id => { self.t_memo.insert(cur, (0, 0)); }
                Wire::X => { self.t_memo.insert(cur, (-1, 2)); }
                Wire::Raise0(m) => { self.t_memo.insert(cur, (m as i64, 1)); }
                Wire::Lift(u) => {
                    if done || u == 0 || self.t_memo.contains_key(&u) {
                        let (du, ru) = if u == 0 { (0, 0) } else { self.t_memo[&u] };
                        self.t_memo.insert(cur, (du, ru + 1));
                    } else {
                        stack.push((cur, true));
                        stack.push((u, false));
                    }
                }
                Wire::Cat(u, v) => {
                    if done || ((u == 0 || self.t_memo.contains_key(&u)) && (v == 0 || self.t_memo.contains_key(&v))) {
                        let tu = if u == 0 { (0, 0) } else { self.t_memo[&u] };
                        let tv = if v == 0 { (0, 0) } else { self.t_memo[&v] };
                        self.t_memo.insert(cur, top_comp(tu, tv));
                    } else {
                        stack.push((cur, true));
                        if v != 0 && !self.t_memo.contains_key(&v) { stack.push((v, false)); }
                        if u != 0 && !self.t_memo.contains_key(&u) { stack.push((u, false)); }
                    }
                }
            }
        }
        self.t_memo[&k]
    }
    #[inline] fn is_pure_zray_val(z: (i64, i64)) -> bool { (z.0 <= 0 && z.1 >= 0) || (z.0 >= 0 && z.1 >= -z.0) }
    #[inline] fn is_usable_zray_val(z: (i64, i64)) -> bool { 0i64.max(-z.1).max(z.0) <= 64 }
    #[inline] fn req_z_stay_unit(z: (i64, i64)) -> i64 { 0i64.max(-z.1).max(z.0) }
    fn is_pure_zray(&mut self, words: &[Wire], w: i32) -> bool { Self::is_pure_zray_val(self.z_aff(words, w)) }

    fn insert_cache(&mut self, k: i32, pc: FusedPiece) {
        if self.stopped() { return; }
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.cache.remove(&k).unwrap_or_default();
        if items.len() < 256 && !self.st.aborted {
            loop {
                let mut found = None;
                for (idx, &ex) in items.iter().enumerate() {
                    if self.st.aborted { break; }
                    if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) { found = Some((idx, m)); break; }
                }
                if let Some((idx, m)) = found { items.remove(idx); cur = m; } else { break; }
            }
        }
        items.push(cur);
        self.cache.insert(k, items);
    }
    fn insert_fg_cache(&mut self, u: u32, pc: FusedPiece) {
        if self.stopped() { return; }
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.fg_cache.remove(&u).unwrap_or_default();
        if items.len() < 256 && !self.st.aborted {
            loop {
                let mut found = None;
                for (idx, &ex) in items.iter().enumerate() {
                    if self.st.aborted { break; }
                    if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) { found = Some((idx, m)); break; }
                }
                if let Some((idx, m)) = found { items.remove(idx); cur = m; } else { break; }
            }
        }
        items.push(cur);
        self.fg_cache.insert(u, items);
    }
    fn insert_band_eval_cache(&mut self, nid: usize, pc: FusedPiece) {
        if self.stopped() { return; }
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.band_eval_cache.remove(&nid).unwrap_or_default();
        if items.len() >= 512 { self.band_eval_cache.insert(nid, items); return; }
        loop {
            let mut found = None;
            for (idx, &ex) in items.iter().enumerate() {
                if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) { found = Some((idx, m)); break; }
            }
            if let Some((idx, m)) = found { items.remove(idx); cur = m; } else { break; }
        }
        items.push(cur);
        self.band_eval_cache.insert(nid, items);
    }

    fn try_piece_power_jump(&mut self, pc1: FusedPiece, cur_s: i64, cur_f: u32, rem: u64) -> Option<(u64, FusedPiece, (i64, u32))> {
        if rem < 2 { return None; }
        match pc1 {
            FusedPiece::ZeroRay { min_z, slope_sh: dz } if cur_s == 0 => {
                if dz <= 0 {
                    let sh = dz.checked_mul(rem as i64)?;
                    let pj = FusedPiece::ZeroRay { min_z, slope_sh: sh };
                    if let Some(yj) = apply_piece(&mut self.st, pj, 0, cur_f) { return Some((rem, pj, yj)); }
                } else {
                    let zn = self.z_count(cur_f) as u64;
                    if zn >= min_z {
                        let ts = rem.min((zn - min_z) / (dz as u64) + 1);
                        if ts >= 2 {
                            let add_z = (ts - 1).checked_mul(dz as u64)?;
                            let new_mz = min_z.checked_add(add_z)?;
                            let sh = dz.checked_mul(ts as i64)?;
                            let pj = FusedPiece::ZeroRay { min_z: new_mz, slope_sh: sh };
                            if let Some(yj) = apply_piece(&mut self.st, pj, 0, cur_f) { return Some((ts, pj, yj)); }
                        }
                    }
                }
                None
            }
            FusedPiece::Ray { r, shift } if cur_s >= r => {
                if shift >= 0 {
                    let sh = shift.checked_mul(rem as i64)?;
                    let ns = cur_s.checked_add(sh)?;
                    let pj = FusedPiece::Ray { r, shift: sh };
                    return Some((rem, pj, (ns, cur_f)));
                }
                let m = (-shift) as u64;
                let ts = rem.min(((cur_s - r) as u64) / m + 1);
                if ts >= 2 {
                    let step_m = (ts - 1).checked_mul(m)?;
                    let tot_m = ts.checked_mul(m)?;
                    let pj = FusedPiece::Ray { r: r.checked_add(step_m as i64)?, shift: -(tot_m as i64) };
                    return Some((ts, pj, (cur_s - (tot_m as i64), cur_f)));
                }
                None
            }
            FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s2 && cur_s == s1 => {
                if self.st.eq_rope(p1, p2) { return Some((rem, pc1, (cur_s, cur_f))); }
                let l1 = self.st.len(p1); let l2 = self.st.len(p2);
                if l1 < l2 && (l1 == 0 || self.st.lcp(p1, p2) == l1) {
                    let delta = if l1 > 0 { self.st.suffix(p2, l1) } else { p2 };
                    let dp = self.st.repeat_rope(delta, rem);
                    let p2j = self.st.concat(p1, dp);
                    let pj = normalize_piece(&self.st, FusedPiece::Cell { s1, p1, s2: s1, p2: p2j });
                    if let Some(yj) = apply_piece(&mut self.st, pj, cur_s, cur_f) {
                        self.cell_germ_jumps += 1;
                        return Some((rem, pj, yj));
                    }
                } else if l2 < l1 && (l2 == 0 || self.st.lcp(p1, p2) == l2) {
                    let delta = if l2 > 0 { self.st.suffix(p1, l2) } else { p1 };
                    if delta != 0 && self.st.first_cnt(delta) == self.st.len(delta) {
                        let sym = self.st.first_sym(delta);
                        let d_cnt = self.st.len(delta);
                        if let Some(tail) = self.st.strip_prefix_padded(cur_f, p2) {
                            let ts = if sym == 1 {
                                if tail == 0 { rem }
                                else if self.st.first_sym(tail) == 1 { rem.min(self.st.first_cnt(tail) / d_cnt) }
                                else { 0 }
                            } else {
                                if tail != 0 && self.st.first_sym(tail) == 0 { rem.min(self.st.first_cnt(tail) / d_cnt) }
                                else { 0 }
                            };
                            if ts >= 2 {
                                let rlen = d_cnt.checked_mul(ts)?;
                                let run = self.st.mk_run(sym, rlen);
                                let p1j = self.st.concat(p2, run);
                                let pj = normalize_piece(&self.st, FusedPiece::Cell { s1, p1: p1j, s2: s1, p2 });
                                if let Some(yj) = apply_piece(&mut self.st, pj, cur_s, cur_f) {
                                    self.cell_germ_jumps += 1;
                                    return Some((ts, pj, yj));
                                }
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn detect_mpow_step(&mut self, words: &[Wire], g: i32, allow_unbal: bool) -> Option<(i32, u64, Vec<i32>, Vec<i32>, bool)> {
        if g == 0 { return None; }
        let Wire::Cat(u0, v0) = words[g.unsigned_abs() as usize] else { return None; };
        if u0 == v0 { return Some((if g < 0 { -u0 } else { u0 }, 2, Vec::new(), Vec::new(), true)); }
        let cf0 = self.fg.canon(words, g).0;
        if self.fg.len(cf0) < 16 { return None; }

        let mut fr = vec![g];
        let mut best_unbal: Option<(i32, u64, Vec<i32>, Vec<i32>, bool)> = None;
        for _ in 0..14 {
            let mut occ: HashMap<i32, Vec<usize>> = HashMap::new();
            let mut has_dup = false;
            for (idx, &f) in fr.iter().enumerate() {
                if f.abs() > 1 && !self.is_pure_zray(words, f) {
                    let e = occ.entry(f).or_default();
                    e.push(idx);
                    if e.len() >= 2 { has_dup = true; }
                }
            }
            let mut exp_target: Option<usize> = None;
            if has_dup {
                for (&cand_g, idxs) in &occ {
                    if idxs.len() < 2 { continue; }
                    let mut mids_ok = true;
                    for t in 0..(idxs.len() - 1) {
                        let mid = &fr[(idxs[t] + 1)..idxs[t + 1]];
                        if !mid.is_empty() && self.fg.fg_concat_list(words, mid).0 != 0 { mids_ok = false; break; }
                    }
                    if !mids_ok { continue; }
                    let ll = fr[..idxs[0]].to_vec();
                    let rr = fr[(idxs[idxs.len() - 1] + 1)..].to_vec();
                    let cl = self.fg.fg_concat_list(words, &ll);
                    let cr = self.fg.fg_concat_list(words, &rr);
                    if self.fg.fg_concat(cl, cr).0 == 0 {
                        return Some((cand_g, idxs.len() as u64, ll, rr, true));
                    }
                    if allow_unbal {
                        if best_unbal.as_ref().map(|x| idxs.len() as u64 > x.1).unwrap_or(true) {
                            best_unbal = Some((cand_g, idxs.len() as u64, ll, rr, false));
                        }
                    }
                    let mut ba = cand_g.abs();
                    for (idx_o, &f_o) in fr.iter().enumerate() {
                        if idx_o < idxs[0] || idx_o > idxs[idxs.len() - 1] {
                            let ao = f_o.abs();
                            if ao > ba && matches!(words[ao as usize], Wire::Cat(_, _)) && !self.is_pure_zray(words, f_o) {
                                ba = ao; exp_target = Some(idx_o);
                            }
                        }
                    }
                }
            }
            let bi = if let Some(t) = exp_target { Some(t) } else {
                let mut bi_l = None; let mut ba = -1i32;
                for (idx, &f) in fr.iter().enumerate() {
                    let a = f.abs();
                    if a > ba && matches!(words[a as usize], Wire::Cat(_, _)) && !self.is_pure_zray(words, f) { ba = a; bi_l = Some(idx); }
                }
                bi_l
            };
            let Some(idx) = bi else { break; };
            if fr.len() >= 32 { break; }
            let f = fr[idx];
            if let Wire::Cat(ua, va) = words[f.unsigned_abs() as usize] {
                let (u, v) = if f < 0 { (-va, -ua) } else { (ua, va) };
                fr.splice(idx..=idx, [u, v]);
            }
        }
        if allow_unbal { best_unbal } else { None }
    }

    fn get_conj_pow_desc(&mut self, words: &[Wire], g: i32) -> Option<ConjPowDesc> {
        if let Some(hit) = self.pow_memo.get(&g) { return hit.clone(); }
        if g == 0 || !matches!(words[g.unsigned_abs() as usize], Wire::Cat(_, _)) { self.pow_memo.insert(g, None); return None; }
        let mut cur = g; let mut power = 1u64;
        let mut l_acc: Vec<i32> = Vec::new(); let mut r_acc: Vec<i32> = Vec::new();
        while power < (1u64 << 50) {
            let Some((gg, m, ll, rr, bal)) = self.detect_mpow_step(words, cur, power == 1) else { break; };
            if power > 1 && !bal { break; }
            l_acc.extend(ll);
            let mut nr = rr; nr.extend(r_acc); r_acc = nr;
            cur = gg; power = power.saturating_mul(m);
            if m >= 3 { self.mpow_hits += 1; }
        }
        let res = if power >= 2 { Some(ConjPowDesc { base_g: cur, power, l_facs: l_acc, r_facs: r_acc }) } else { None };
        if !self.stopped() { self.pow_memo.insert(g, res.clone()); }
        res
    }

    fn mk_base_band(&mut self, words: &mut Vec<Wire>, gate: i32, s_lo: i64, r_hi: i64, z_lo: i64, z_hi: i64) -> usize {
        let cf = self.fg.canon(words, gate).0;
        if let Some(&nid) = self.band_intern_base.get(&(cf, s_lo, r_hi)) { return nid; }
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Base(gate), s_lo, r_hi, z_lo, z_hi, disjoint: true, conj_depth: 0 });
        self.band_intern_base.insert((cf, s_lo, r_hi), nid); nid
    }
    fn mk_lift_band(&mut self, s: i64, node: usize) -> usize {
        if s == 0 { return node; }
        let (s_tot, sub) = match self.band_nodes[node].kind { BandKind::Lift(ls, sub_id) => (s + ls, sub_id), _ => (s, node) };
        if s_tot == 0 { return sub; }
        if let Some(&nid) = self.band_intern_lift.get(&(s_tot, sub)) { return nid; }
        let s_lo = self.band_nodes[sub].s_lo + s_tot;
        let r_hi = self.band_nodes[sub].r_hi + s_tot;
        let disj = self.band_nodes[sub].disjoint;
        let cd = self.band_nodes[sub].conj_depth;
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Lift(s_tot, sub), s_lo, r_hi, z_lo: 0, z_hi: 0, disjoint: disj, conj_depth: cd });
        self.band_intern_lift.insert((s_tot, sub), nid); nid
    }
    fn check_disjoint(&self, flat: &[(i64, usize)]) -> bool {
        if flat.len() <= 1 { return true; }
        for i in 0..flat.len() {
            let (ci, ai) = flat[i];
            let ba = &self.band_nodes[ai];
            for j in (i + 1)..flat.len() {
                let (cj, aj) = flat[j];
                let bb = &self.band_nodes[aj];
                if ba.r_hi <= bb.s_lo || bb.r_hi <= ba.s_lo { continue; }
                if ba.is_unit() && bb.is_unit() {
                    if (ci + ba.z_hi) <= (cj + bb.z_lo) || (cj + bb.z_hi) <= (ci + ba.z_lo) { continue; }
                }
                return false;
            }
        }
        true
    }
    fn mk_comp_band(&mut self, raw: Vec<(i64, usize)>) -> usize {
        let mut flat: Vec<(i64, usize)> = Vec::with_capacity(raw.len());
        for (c, ch) in raw {
            if let BandKind::Comp(ref chs) = self.band_nodes[ch].kind {
                if chs.len() == 1 { let (c2, sub) = chs[0]; flat.push((c + c2, sub)); continue; }
                if self.enable_h8 && c == 0 && chs.len() <= 4 { flat.extend_from_slice(chs); continue; }
            }
            flat.push((c, ch));
        }
        // Highway #8: exact disjoint-slot adjacent commutation (`b.r_hi <= a.s_lo`) + Conj(M, A);Conj(M, B) fusion!
        if self.enable_h8 {
            if flat.len() > 1 && flat.len() <= 16 {
                let mut changed = true;
                while changed {
                    changed = false;
                    for i in 0..(flat.len() - 1) {
                        let a = &self.band_nodes[flat[i].1];
                        let b = &self.band_nodes[flat[i + 1].1];
                        if b.r_hi <= a.s_lo {
                            flat.swap(i, i + 1);
                            changed = true;
                        }
                    }
                }
            }
            let mut fused: Vec<(i64, usize)> = Vec::with_capacity(flat.len());
            for (c, ch) in flat {
                let can_fuse = if let Some(&(pc, pch)) = fused.last() {
                    if c == 0 && pc == 0 {
                        match (&self.band_nodes[pch].kind, &self.band_nodes[ch].kind) {
                            (BandKind::Conj(m1, _, _), BandKind::Conj(m2, _, _)) => m1.0 == m2.0,
                            _ => false,
                        }
                    } else { false }
                } else { false };
                if can_fuse {
                    let (_, pch) = fused.pop().unwrap();
                    let pbn = self.band_nodes[pch].clone();
                    let cbn = self.band_nodes[ch].clone();
                    let (m1, mw1, sub1) = match pbn.kind { BandKind::Conj(m, mw, s) => (m, mw, s), _ => unreachable!() };
                    let sub2 = match cbn.kind { BandKind::Conj(_, _, s) => s, _ => unreachable!() };
                    let inner_comp = self.mk_comp_band(vec![(0, sub1), (0, sub2)]);
                    let s_lo = pbn.s_lo.min(cbn.s_lo);
                    let r_hi = pbn.r_hi.max(cbn.r_hi);
                    let (z_lo, z_hi) = if s_lo == 0 && r_hi == 1 {
                        (pbn.z_lo.min(cbn.z_lo), pbn.z_hi.max(cbn.z_hi))
                    } else if s_lo == 0 {
                        let z1 = if pbn.s_lo == 0 { pbn.z_hi } else { 0 };
                        let z2 = if cbn.s_lo == 0 { cbn.z_hi } else { 0 };
                        (0, z1.max(z2))
                    } else { (0, 0) };
                    let id = if let Some(&ex) = self.band_intern_conj.get(&(m1.0, inner_comp)) { ex } else {
                        let nid = self.band_nodes.len();
                        let disj = self.band_nodes[inner_comp].disjoint;
                        let cd = pbn.conj_depth.max(cbn.conj_depth);
                        self.band_nodes.push(BandNode {
                            kind: BandKind::Conj(m1, mw1, inner_comp), s_lo, r_hi, z_lo, z_hi, disjoint: disj, conj_depth: cd,
                        });
                        self.band_intern_conj.insert((m1.0, inner_comp), nid); nid
                    };
                    self.h8_conj_fusions += 1;
                    fused.push((0, id));
                } else {
                    fused.push((c, ch));
                }
            }
            flat = fused;
        }
        if flat.len() == 1 && flat[0].0 == 0 { return flat[0].1; }
        if let Some(&nid) = self.band_intern_comp.get(&flat) { return nid; }
        let s_lo = flat.iter().map(|&(_, ch)| self.band_nodes[ch].s_lo).min().unwrap();
        let r_hi = flat.iter().map(|&(_, ch)| self.band_nodes[ch].r_hi).max().unwrap();
        let (z_lo, z_hi) = if s_lo == 0 && r_hi == 1 {
            (flat.iter().map(|&(c, ch)| c + self.band_nodes[ch].z_lo).min().unwrap(),
             flat.iter().map(|&(c, ch)| c + self.band_nodes[ch].z_hi).max().unwrap())
        } else if self.enable_h8 && s_lo == 0 {
            // Preserve exact slot-0 z_hi across multi-slot Comp (fixes H7 z_hi=0 bug!)
            let any_zero = flat.iter().any(|&(_, ch)| self.band_nodes[ch].s_lo == 0 && self.band_nodes[ch].z_hi == 0);
            if any_zero { (0, 0) } else {
                let zh = flat.iter().map(|&(c, ch)| if self.band_nodes[ch].s_lo == 0 && self.band_nodes[ch].z_hi > 0 { c + self.band_nodes[ch].z_hi } else { 0 }).max().unwrap_or(0);
                (0, zh)
            }
        } else { (0, 0) };
        let disjoint = self.check_disjoint(&flat);
        let cd = flat.iter().map(|&(_, ch)| self.band_nodes[ch].conj_depth).max().unwrap_or(0);
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Comp(flat.clone()), s_lo, r_hi, z_lo, z_hi, disjoint, conj_depth: cd });
        self.band_intern_comp.insert(flat, nid); nid
    }
    fn exact_supp_endpoints(&mut self, nid: usize) -> Option<((i64, u32), (i64, u32))> {
        let bn = &self.band_nodes[nid];
        if bn.is_unit() {
            let zlo = bn.z_lo; let zhi = bn.z_hi;
            let plo = if zhi > 0 { self.st.mk_run(0, zhi as u64) } else { 0 };
            let phi = if zlo > 0 { self.st.mk_run(0, zlo as u64) } else { 0 };
            Some(((0i64, plo), (0i64, phi)))
        } else if bn.s_lo >= 1 {
            Some(((bn.s_lo - 1, 0u32), (bn.r_hi - 1, 0u32)))
        } else if self.enable_h8 && bn.s_lo == 0 && bn.z_hi > 0 {
            let zhi = bn.z_hi; let rh = bn.r_hi;
            let plo = self.st.mk_run(0, zhi as u64);
            Some(((0i64, plo), (rh - 1, 0u32)))
        } else { None }
    }
    fn mk_conj_band(&mut self, words: &mut Vec<Wire>, mut m: (u32, u32), mut m_wid: i32, mut sub: usize) -> Option<usize> {
        if m.0 == 0 { return Some(sub); }
        if self.enable_h8 && self.band_nodes[sub].conj_depth >= 6 { return None; }
        if self.enable_h8 && self.fg.len(m.0) > 1024 { return None; }
        while let BandKind::Conj(m0, mw0, inner) = self.band_nodes[sub].kind {
            let (nm, nmw) = self.cat_res(words, m, m_wid, m0, mw0);
            m = nm; m_wid = nmw; sub = inner;
            if m.0 == 0 { return Some(sub); }
            if self.enable_h8 && self.fg.len(m.0) > 1024 { return None; }
        }
        if let Some(&nid) = self.band_intern_conj.get(&(m.0, sub)) { return Some(nid); }
        let (pt_lo, pt_hi) = self.exact_supp_endpoints(sub)?;
        let prev = self.in_analysis; let prev_c = self.in_cert;
        self.in_analysis = false; self.in_cert = true;
        let (_, y_lo) = self.eval_res(words, m.1, -m_wid, pt_lo.0, pt_lo.1);
        let (_, y_hi) = self.eval_res(words, m.1, -m_wid, pt_hi.0, pt_hi.1);
        self.in_analysis = prev; self.in_cert = prev_c;
        if self.stopped() { return None; }
        let (s_lo_n, r_n, z_lo_n, z_hi_n) = if y_hi.0 == 0 {
            let zlo = self.z_count(y_hi.1);
            let z0l = self.z_count(y_lo.1);
            let zhi = if y_lo.1 == 0 || self.st.is_all_zeros(y_lo.1) { z0l } else { z0l + 1 };
            if zlo >= zhi { return None; }
            (0, 1, zlo, zhi)
        } else if y_lo.0 >= 1 || (y_lo.0 == 0 && y_lo.1 == 0) {
            let slo = if y_lo.1 == 0 { y_lo.0 + 1 } else { y_lo.0 };
            let rh = y_hi.0 + 1;
            if slo >= rh { return None; }
            (slo, rh, 0, 0)
        } else if self.enable_h8 {
            let z0l = self.z_count(y_lo.1);
            let zhi = if y_lo.1 == 0 || self.st.is_all_zeros(y_lo.1) { z0l } else { z0l + 1 };
            (0, y_hi.0 + 1, 0, zhi)
        } else { return None; };
        let disj = self.band_nodes[sub].disjoint;
        let cd = self.band_nodes[sub].conj_depth.saturating_add(1);
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode {
            kind: BandKind::Conj(m, m_wid, sub), s_lo: s_lo_n, r_hi: r_n, z_lo: z_lo_n, z_hi: z_hi_n, disjoint: disj, conj_depth: cd,
        });
        self.band_intern_conj.insert((m.0, sub), nid);
        self.conj_nodes_built += 1;
        Some(nid)
    }
    fn invert_band_node(&mut self, words: &mut Vec<Wire>, nid: usize) -> usize {
        if let Some(&inv) = self.band_inv_memo.get(&nid) { return inv; }
        let bn = self.band_nodes[nid].clone();
        let inv = match bn.kind {
            BandKind::Base(g) => self.mk_base_band(words, -g, bn.s_lo, bn.r_hi, bn.z_lo, bn.z_hi),
            BandKind::Lift(s, sub) => { let isub = self.invert_band_node(words, sub); self.mk_lift_band(s, isub) }
            BandKind::Conj(m, mw, sub) => {
                let isub = self.invert_band_node(words, sub);
                if let Some(&id) = self.band_intern_conj.get(&(m.0, isub)) { id } else {
                    let id = self.band_nodes.len();
                    self.band_nodes.push(BandNode {
                        kind: BandKind::Conj(m, mw, isub), s_lo: bn.s_lo, r_hi: bn.r_hi, z_lo: bn.z_lo, z_hi: bn.z_hi, disjoint: bn.disjoint, conj_depth: bn.conj_depth,
                    });
                    self.band_intern_conj.insert((m.0, isub), id); id
                }
            }
            BandKind::Comp(chs) => {
                let mut ichs = Vec::with_capacity(chs.len());
                for (c, ch) in chs.into_iter().rev() { let ich = self.invert_band_node(words, ch); ichs.push((c, ich)); }
                self.mk_comp_band(ichs)
            }
        };
        self.band_inv_memo.insert(nid, inv); self.band_inv_memo.insert(inv, nid); inv
    }
    fn invert_band_form(&mut self, words: &mut Vec<Wire>, bf: BandForm) -> BandForm {
        BandForm {
            rl: self.fg.fg_inv(bf.rr), c: bf.c.map(|id| self.invert_band_node(words, id)),
            rr: self.fg.fg_inv(bf.rl), rl_wid: -bf.rr_wid, rr_wid: -bf.rl_wid,
        }
    }
    fn can_push_right_fast(&mut self, m: (u32, u32), c: usize) -> Option<usize> {
        if m.0 == 0 { return Some(c); }
        let bn = self.band_nodes[c].clone();
        if bn.is_unit() {
            let (a_inv, p_inv) = self.fg.z(m.1);
            if a_inv <= 0 && bn.z_lo + p_inv >= 0 {
                let sh = -a_inv;
                return Some(if sh == 0 { c } else { self.mk_comp_band(vec![(sh, c)]) });
            }
        } else if bn.s_lo >= 1 {
            let (d_inv, r_inv) = self.fg.top(m.1);
            let can_sh = d_inv >= 0 || matches!(bn.kind, BandKind::Lift(ls, _) if ls + d_inv >= 0);
            if r_inv <= bn.s_lo && bn.s_lo + d_inv >= 1 && can_sh { return Some(self.mk_lift_band(d_inv, c)); }
        } else if self.enable_h8 {
            if let BandKind::Comp(chs) = bn.kind {
                if chs.len() <= 8 {
                    let (a_inv, p_inv) = self.fg.z(m.1);
                    let mut nch = Vec::with_capacity(chs.len());
                    for (cj, chj) in chs {
                        if self.band_nodes[chj].is_unit() {
                            if a_inv <= 0 && (cj + self.band_nodes[chj].z_lo + p_inv) >= 0 {
                                nch.push((cj - a_inv, chj)); continue;
                            }
                            return None;
                        }
                        if cj != 0 { return None; }
                        let pj = self.can_push_right_fast(m, chj)?;
                        nch.push((0, pj));
                    }
                    return Some(self.mk_comp_band(nch));
                }
            }
        }
        None
    }
    fn can_push_left_fast(&mut self, c: usize, m: (u32, u32)) -> Option<usize> {
        if m.0 == 0 { return Some(c); }
        let bn = self.band_nodes[c].clone();
        if bn.is_unit() {
            let (a_fwd, p_fwd) = self.fg.z(m.0);
            if a_fwd <= 0 && bn.z_lo + p_fwd >= 0 {
                let sh = -a_fwd;
                return Some(if sh == 0 { c } else { self.mk_comp_band(vec![(sh, c)]) });
            }
        } else if bn.s_lo >= 1 {
            let (d_fwd, r_fwd) = self.fg.top(m.0);
            let can_sh = d_fwd >= 0 || matches!(bn.kind, BandKind::Lift(ls, _) if ls + d_fwd >= 0);
            if r_fwd <= bn.s_lo && bn.s_lo + d_fwd >= 1 && can_sh { return Some(self.mk_lift_band(d_fwd, c)); }
        } else if self.enable_h8 {
            if let BandKind::Comp(chs) = bn.kind {
                if chs.len() <= 8 {
                    let (a_fwd, p_fwd) = self.fg.z(m.0);
                    let mut nch = Vec::with_capacity(chs.len());
                    for (cj, chj) in chs {
                        if self.band_nodes[chj].is_unit() {
                            if a_fwd <= 0 && (cj + self.band_nodes[chj].z_lo + p_fwd) >= 0 {
                                nch.push((cj - a_fwd, chj)); continue;
                            }
                            return None;
                        }
                        if cj != 0 { return None; }
                        let pj = self.can_push_left_fast(chj, m)?;
                        nch.push((0, pj));
                    }
                    return Some(self.mk_comp_band(nch));
                }
            }
        }
        None
    }
    fn can_push_right_ex(&mut self, words: &mut Vec<Wire>, m: (u32, u32), m_wid: i32, c: usize, depth: u8) -> Option<usize> {
        if let Some(f) = self.can_push_right_fast(m, c) { return Some(f); }
        let max_d = if self.enable_h8 { 3 } else { 2 };
        if self.in_cert || depth > max_d || m.0 == 0 { return None; }
        if !self.enable_h8 && self.fg.len(m.0) > 1024 { return None; }
        if self.enable_h8 && self.fg.len(m.0) > 1024 { return None; }
        let bn = self.band_nodes[c].clone();
        let max_ch = if self.enable_h8 { 10 } else { 8 };
        if let BandKind::Comp(chs) = bn.kind {
            if chs.len() <= max_ch {
                let (a_inv, p_inv) = self.fg.z(m.1);
                let mut nch = Vec::with_capacity(chs.len());
                let mut ok_ch = true;
                for (cj, chj) in chs {
                    if self.band_nodes[chj].is_unit() && a_inv <= 0 && (cj + self.band_nodes[chj].z_lo + p_inv) >= 0 {
                        nch.push((cj - a_inv, chj)); continue;
                    }
                    let ch_eff = if cj > 0 {
                        if !self.band_nodes[chj].is_unit() { ok_ch = false; break; }
                        let sm = (self.fg.mk_run(-1, cj as u64), self.fg.mk_run(1, cj as u64));
                        let smw = if self.enable_h8 { self.fg_to_wid(words, sm.0) } else { 0 };
                        match self.mk_conj_band(words, sm, smw, chj) { Some(v) => v, None => { ok_ch = false; break; } }
                    } else { chj };
                    match self.can_push_right_ex(words, m, m_wid, ch_eff, depth + 1) {
                        Some(p) => nch.push((0, p)),
                        None => { ok_ch = false; break; }
                    }
                }
                if ok_ch { return Some(self.mk_comp_band(nch)); }
                // Highway #8 direct Comp Conj fallback!
                if self.enable_h8 && self.exact_supp_endpoints(c).is_some() && (self.fg.z(m.1).0 <= 0 || self.fg.top(m.0).0 == 0 || bn.s_lo >= 1) {
                    if let Some(cand) = self.mk_conj_band(words, m, m_wid, c) {
                        let cb = &self.band_nodes[cand];
                        if cb.is_unit() || cb.s_lo >= 1 || (cb.s_lo == 0 && cb.r_hi <= 12 && cb.z_hi > 0) { return Some(cand); }
                    }
                }
            }
            return None;
        }
        if self.fg.z(m.1).0 <= 0 || self.fg.top(m.0).0 == 0 || (self.enable_h8 && bn.s_lo >= 1) {
            if let Some(cand) = self.mk_conj_band(words, m, m_wid, c) {
                let cb = &self.band_nodes[cand];
                if !self.enable_h8 || cb.is_unit() || cb.s_lo >= 1 || (cb.s_lo == 0 && cb.r_hi <= 12 && cb.z_hi > 0) {
                    return Some(cand);
                }
            }
        }
        None
    }
    fn can_push_left_ex(&mut self, words: &mut Vec<Wire>, c: usize, m: (u32, u32), m_wid: i32, depth: u8) -> Option<usize> {
        if let Some(f) = self.can_push_left_fast(c, m) { return Some(f); }
        let max_d = if self.enable_h8 { 3 } else { 2 };
        if self.in_cert || depth > max_d || m.0 == 0 { return None; }
        if !self.enable_h8 && self.fg.len(m.0) > 1024 { return None; }
        if self.enable_h8 && self.fg.len(m.0) > 1024 { return None; }
        let bn = self.band_nodes[c].clone();
        let max_ch = if self.enable_h8 { 10 } else { 8 };
        if let BandKind::Comp(chs) = bn.kind {
            if chs.len() <= max_ch {
                let (a_fwd, p_fwd) = self.fg.z(m.0);
                let mut nch = Vec::with_capacity(chs.len());
                let mut ok_ch = true;
                for (cj, chj) in chs {
                    if self.band_nodes[chj].is_unit() && a_fwd <= 0 && (cj + self.band_nodes[chj].z_lo + p_fwd) >= 0 {
                        nch.push((cj - a_fwd, chj)); continue;
                    }
                    let ch_eff = if cj > 0 {
                        if !self.band_nodes[chj].is_unit() { ok_ch = false; break; }
                        let sm = (self.fg.mk_run(-1, cj as u64), self.fg.mk_run(1, cj as u64));
                        let smw = if self.enable_h8 { self.fg_to_wid(words, sm.0) } else { 0 };
                        match self.mk_conj_band(words, sm, smw, chj) { Some(v) => v, None => { ok_ch = false; break; } }
                    } else { chj };
                    match self.can_push_left_ex(words, ch_eff, m, m_wid, depth + 1) {
                        Some(p) => nch.push((0, p)),
                        None => { ok_ch = false; break; }
                    }
                }
                if ok_ch { return Some(self.mk_comp_band(nch)); }
                if self.enable_h8 && self.exact_supp_endpoints(c).is_some() && (self.fg.z(m.0).0 <= 0 || self.fg.top(m.0).0 == 0 || bn.s_lo >= 1) {
                    let mi = self.fg.fg_inv(m);
                    if let Some(cand) = self.mk_conj_band(words, mi, -m_wid, c) {
                        let cb = &self.band_nodes[cand];
                        if cb.is_unit() || cb.s_lo >= 1 || (cb.s_lo == 0 && cb.r_hi <= 12 && cb.z_hi > 0) { return Some(cand); }
                    }
                }
            }
            return None;
        }
        if self.fg.z(m.0).0 <= 0 || self.fg.top(m.0).0 == 0 || (self.enable_h8 && bn.s_lo >= 1) {
            let mi = self.fg.fg_inv(m);
            if let Some(cand) = self.mk_conj_band(words, mi, -m_wid, c) {
                let cb = &self.band_nodes[cand];
                if !self.enable_h8 || cb.is_unit() || cb.s_lo >= 1 || (cb.s_lo == 0 && cb.r_hi <= 12 && cb.z_hi > 0) {
                    return Some(cand);
                }
            }
        }
        None
    }
    fn normalize_band_form(&mut self, words: &mut Vec<Wire>, bf: BandForm) -> BandForm {
        let Some(c) = bf.c else {
            if bf.rr.0 == 0 { return bf; }
            let (tot, tot_w) = self.cat_res(words, bf.rl, bf.rl_wid, bf.rr, bf.rr_wid);
            return BandForm { rl: tot, c: None, rr: (0, 0), rl_wid: tot_w, rr_wid: 0 };
        };
        if bf.rl.0 != 0 {
            if let Some(c2) = self.can_push_right_fast(bf.rl, c) {
                let (nrr, nrr_w) = self.cat_res(words, bf.rl, bf.rl_wid, bf.rr, bf.rr_wid);
                return BandForm { rl: (0, 0), c: Some(c2), rr: nrr, rl_wid: 0, rr_wid: nrr_w };
            }
        }
        if bf.rr.0 != 0 {
            if let Some(c1) = self.can_push_left_fast(c, bf.rr) {
                let (nrl, nrl_w) = self.cat_res(words, bf.rl, bf.rl_wid, bf.rr, bf.rr_wid);
                return BandForm { rl: nrl, c: Some(c1), rr: (0, 0), rl_wid: nrl_w, rr_wid: 0 };
            }
        }
        bf
    }
    fn compose_band_forms(&mut self, words: &mut Vec<Wire>, b1: BandForm, b2: BandForm) -> Option<BandForm> {
        let Some(c1) = b1.c else {
            let (t, tw) = self.cat_res(words, b1.rl, b1.rl_wid, b1.rr, b1.rr_wid);
            let (rl, rl_w) = self.cat_res(words, t, tw, b2.rl, b2.rl_wid);
            return Some(self.normalize_band_form(words, BandForm { rl, c: b2.c, rr: b2.rr, rl_wid: rl_w, rr_wid: b2.rr_wid }));
        };
        let Some(c2) = b2.c else {
            let (t, tw) = self.cat_res(words, b2.rl, b2.rl_wid, b2.rr, b2.rr_wid);
            let (rr, rr_w) = self.cat_res(words, b1.rr, b1.rr_wid, t, tw);
            return Some(self.normalize_band_form(words, BandForm { rl: b1.rl, c: Some(c1), rr, rl_wid: b1.rl_wid, rr_wid: rr_w }));
        };
        let (m, mw) = self.cat_res(words, b1.rr, b1.rr_wid, b2.rl, b2.rl_wid);
        if m.0 == 0 {
            let cc = self.mk_comp_band(vec![(0, c1), (0, c2)]);
            return Some(self.normalize_band_form(words, BandForm { rl: b1.rl, c: Some(cc), rr: b2.rr, rl_wid: b1.rl_wid, rr_wid: b2.rr_wid }));
        }
        if let Some(c2p) = self.can_push_right_fast(m, c2) {
            let cc = self.mk_comp_band(vec![(0, c1), (0, c2p)]);
            let (rr, rr_w) = self.cat_res(words, m, mw, b2.rr, b2.rr_wid);
            return Some(self.normalize_band_form(words, BandForm { rl: b1.rl, c: Some(cc), rr, rl_wid: b1.rl_wid, rr_wid: rr_w }));
        }
        if let Some(c1p) = self.can_push_left_fast(c1, m) {
            let cc = self.mk_comp_band(vec![(0, c1p), (0, c2)]);
            let (rl, rl_w) = self.cat_res(words, b1.rl, b1.rl_wid, m, mw);
            return Some(self.normalize_band_form(words, BandForm { rl, c: Some(cc), rr: b2.rr, rl_wid: rl_w, rr_wid: b2.rr_wid }));
        }
        let c_lcp = self.fg.lcp(b1.rr.1, b2.rl.0);
        let la = self.fg.len(b1.rr.0); let lb = self.fg.len(b2.rl.0);
        let m1 = if c_lcp < la { (self.fg.prefix(b1.rr.0, la - c_lcp), self.fg.suffix(b1.rr.1, c_lcp)) } else { (0, 0) };
        let m2 = if c_lcp < lb { (self.fg.suffix(b2.rl.0, c_lcp), self.fg.prefix(b2.rl.1, lb - c_lcp)) } else { (0, 0) };
        if let (Some(c1s), Some(c2s)) = (self.can_push_left_fast(c1, m1), self.can_push_right_fast(m2, c2)) {
            let m1_w = if self.enable_h8 && m1.0 != 0 { self.split_suffix_wid(words, b1.rr, b1.rr_wid, la - c_lcp) } else { 0 };
            let m2_w = if self.enable_h8 && m2.0 != 0 { self.split_prefix_wid(words, b2.rl, b2.rl_wid, c_lcp) } else { 0 };
            let cc = self.mk_comp_band(vec![(0, c1s), (0, c2s)]);
            let (rl, rl_w) = self.cat_res(words, b1.rl, b1.rl_wid, m1, m1_w);
            let (rr, rr_w) = self.cat_res(words, m2, m2_w, b2.rr, b2.rr_wid);
            return Some(self.normalize_band_form(words, BandForm { rl, c: Some(cc), rr, rl_wid: rl_w, rr_wid: rr_w }));
        }
        let len_m = self.fg.len(m.0);
        let k1 = self.fg.lcp(b1.rl.1, m.0); let k2 = self.fg.lcp(m.1, b2.rr.0);
        if k1 > 0 && k2 > 0 && k1 + k2 == len_m {
            let p1 = (self.fg.prefix(m.0, k1), self.fg.suffix(m.1, len_m - k1));
            let p2 = (self.fg.suffix(m.0, k1), self.fg.prefix(m.1, k2));
            if let (Some(c1b), Some(c2b)) = (self.can_push_left_fast(c1, p1), self.can_push_right_fast(p2, c2)) {
                let cc = self.mk_comp_band(vec![(0, c1b), (0, c2b)]);
                let rl = self.fg.fg_concat(b1.rl, p1); let rr = self.fg.fg_concat(p2, b2.rr);
                let rl_w = if self.enable_h8 && rl.0 != 0 { let lrl = self.fg.len(b1.rl.0); self.split_suffix_wid(words, b1.rl, b1.rl_wid, lrl - k1) } else { 0 };
                let rr_w = if self.enable_h8 && rr.0 != 0 { self.split_prefix_wid(words, b2.rr, b2.rr_wid, k2) } else { 0 };
                return Some(self.normalize_band_form(words, BandForm { rl, c: Some(cc), rr, rl_wid: rl_w, rr_wid: rr_w }));
            }
        }
        let a_inv = self.fg.z(m.1).0; let a_fwd = self.fg.z(m.0).0;
        let try_right_first = a_inv <= a_fwd;
        for step in 0..2 {
            let do_right = (step == 0) == try_right_first;
            if do_right {
                if let Some(c2p) = self.can_push_right_ex(words, m, mw, c2, 0) {
                    let cc = self.mk_comp_band(vec![(0, c1), (0, c2p)]);
                    let (rr, rr_w) = self.cat_res(words, m, mw, b2.rr, b2.rr_wid);
                    return Some(self.normalize_band_form(words, BandForm { rl: b1.rl, c: Some(cc), rr, rl_wid: b1.rl_wid, rr_wid: rr_w }));
                }
            } else {
                if let Some(c1p) = self.can_push_left_ex(words, c1, m, mw, 0) {
                    let cc = self.mk_comp_band(vec![(0, c1p), (0, c2)]);
                    let (rl, rl_w) = self.cat_res(words, b1.rl, b1.rl_wid, m, mw);
                    return Some(self.normalize_band_form(words, BandForm { rl, c: Some(cc), rr: b2.rr, rl_wid: rl_w, rr_wid: b2.rr_wid }));
                }
            }
        }
        if self.enable_h8 {
            let m1_w = if m1.0 != 0 { self.split_suffix_wid(words, b1.rr, b1.rr_wid, la - c_lcp) } else { 0 };
            let m2_w = if m2.0 != 0 { self.split_prefix_wid(words, b2.rl, b2.rl_wid, c_lcp) } else { 0 };
            if let Some(c1s) = self.can_push_left_ex(words, c1, m1, m1_w, 0) {
                if let Some(c2s) = self.can_push_right_ex(words, m2, m2_w, c2, 0) {
                    let cc = self.mk_comp_band(vec![(0, c1s), (0, c2s)]);
                    let (rl, rl_w) = self.cat_res(words, b1.rl, b1.rl_wid, m1, m1_w);
                    let (rr, rr_w) = self.cat_res(words, m2, m2_w, b2.rr, b2.rr_wid);
                    return Some(self.normalize_band_form(words, BandForm { rl, c: Some(cc), rr, rl_wid: rl_w, rr_wid: rr_w }));
                }
            }
        }
        None
    }

    fn verify_base_unit_support(&mut self, words: &mut Vec<Wire>, g: i32) -> Option<(i64, i64)> {
        if let Some(&hit) = self.unit_supp_memo.get(&g) { return hit; }
        let (ag, pg) = self.z_aff(words, g);
        if ag != 0 { self.unit_supp_memo.insert(g, None); return None; }
        let z_hi = (-pg).max(0);
        if z_hi == 0 { self.unit_supp_memo.insert(g, None); return None; }
        let (dt, rt) = self.top_aff(words, g);
        if dt != 0 || rt > 24 { self.unit_supp_memo.insert(g, None); return None; }
        let prev = self.in_analysis; self.in_analysis = true;
        let mut ok_all = true;
        for s in 1..rt {
            let (pc, _) = self.eval_flat(words, g, s, 0);
            if self.stopped() { ok_all = false; break; }
            let ok = match pc {
                FusedPiece::Ray { r, shift } => r <= s && shift == 0,
                FusedPiece::Cell { s1, p1, s2, p2 } => s1 == s && p1 == 0 && s2 == s && p2 == 0,
                _ => false,
            };
            if !ok { ok_all = false; break; }
        }
        let mut z_lo = 0i64;
        if ok_all {
            for j in 0..z_hi.min(12) {
                let mut cur_bits: Vec<u8> = vec![0u8; j as usize];
                let mut band_id_ok = false;
                for _ in 0..16 {
                    let mut pt_f = 0u32;
                    for &b in &cur_bits { let r1 = self.st.mk_run(b, 1); pt_f = self.st.concat(pt_f, r1); }
                    pt_f = self.st.strip_trailing_ones(pt_f);
                    let (pc, _) = self.eval_flat(words, g, 0, pt_f);
                    if self.stopped() { break; }
                    match pc {
                        FusedPiece::ZeroRay { min_z, slope_sh } if slope_sh == 0 && (min_z as i64) <= j => { band_id_ok = true; break; }
                        FusedPiece::Cell { s1: 0, p1, s2: 0, p2 } if self.st.eq_rope(p1, p2) => {
                            let lp1 = self.st.len(p1) as i64;
                            if lp1 <= j + 1 { band_id_ok = true; break; }
                            let mut p1_bits = Vec::new(); self.st.expand_bits(p1, 64, &mut p1_bits);
                            let mut li = -1i64;
                            for idx in (0..p1_bits.len()).rev() { if p1_bits[idx] == 1 { li = idx as i64; break; } }
                            if li <= j { band_id_ok = true; break; }
                            cur_bits = p1_bits[..(li as usize)].to_vec(); cur_bits.push(0);
                        }
                        _ => break,
                    }
                }
                if band_id_ok { z_lo = j + 1; } else { break; }
            }
        }
        self.in_analysis = prev;
        let res = if ok_all && !self.stopped() { Some((z_lo, z_hi)) } else { None };
        if !self.stopped() { self.unit_supp_memo.insert(g, res); }
        res
    }

    fn get_band_form(&mut self, words: &mut Vec<Wire>, g: i32) -> Option<BandForm> {
        if self.stopped() || self.rec_depth > 1200 { return None; }
        if let Some(&hit) = self.bf_memo.get(&g) { return hit; }
        if let Some(&neg) = self.bf_memo.get(&(-g)) {
            let res = neg.map(|b| self.invert_band_form(words, b));
            self.bf_memo.insert(g, res); return res;
        }
        if g == 0 || self.bf_analyzing.contains(&g.abs()) { return None; }
        self.bf_analyzing.insert(g.abs());
        self.rec_depth += 1;
        let cf = self.fg.canon(words, g);
        let res = if cf.0 == 0 {
            Some(BandForm { rl: (0, 0), c: None, rr: (0, 0), rl_wid: 0, rr_wid: 0 })
        } else {
            let wnode = words[g.unsigned_abs() as usize];
            match wnode {
                Wire::Id | Wire::X | Wire::Raise0(_) => Some(BandForm { rl: cf, c: None, rr: (0, 0), rl_wid: g, rr_wid: 0 }),
                _ => {
                    let fgl = self.fg.len(cf.0);
                    let (ag, pg) = self.fg.z(cf.0);
                    let (dt, rt) = self.fg.top(cf.0);
                    if ag == 0 && pg < 0 && dt == 0 && fgl <= 36 && (-pg) <= 10 && rt <= 24 {
                        if let Some((zlo, zhi)) = self.verify_base_unit_support(words, g) {
                            let bn = self.mk_base_band(words, g, 0, 1, zlo, zhi);
                            self.rec_depth -= 1;
                            self.bf_analyzing.remove(&g.abs());
                            let bf = Some(BandForm { rl: (0, 0), c: Some(bn), rr: (0, 0), rl_wid: 0, rr_wid: 0 });
                            if !self.stopped() { self.bf_memo.insert(g, bf); }
                            return bf;
                        }
                    }
                    match wnode {
                        Wire::Lift(u0) => {
                            let u = if g < 0 { -u0 } else { u0 };
                            if let Some(bu) = self.get_band_form(words, u) {
                                if let Some(cu) = bu.c {
                                    let rl_in_w = bu.rl_wid; let rr_in_w = bu.rr_wid;
                                    let rl_w = if self.enable_h8 && bu.rl.0 != 0 && rl_in_w != 0 { self.mk_wid_lift(words, rl_in_w) } else { 0 };
                                    let rr_w = if self.enable_h8 && bu.rr.0 != 0 && rr_in_w != 0 { self.mk_wid_lift(words, rr_in_w) } else { 0 };
                                    let rl = self.fg.fg_lift(bu.rl, rl_in_w);
                                    let rr = self.fg.fg_lift(bu.rr, rr_in_w);
                                    let lc = self.mk_lift_band(1, cu);
                                    Some(self.normalize_band_form(words, BandForm { rl, c: Some(lc), rr, rl_wid: rl_w, rr_wid: rr_w }))
                                } else { Some(BandForm { rl: cf, c: None, rr: (0, 0), rl_wid: g, rr_wid: 0 }) }
                            } else { Some(BandForm { rl: cf, c: None, rr: (0, 0), rl_wid: g, rr_wid: 0 }) }
                        }
                        Wire::Cat(u0, v0) => {
                            let (u, v) = if g < 0 { (-v0, -u0) } else { (u0, v0) };
                            let bu = self.get_band_form(words, u);
                            let bv = self.get_band_form(words, v);
                            if let (Some(b1), Some(b2)) = (bu, bv) {
                                if b1.c.is_some() || b2.c.is_some() {
                                    if let Some(comp) = self.compose_band_forms(words, b1, b2) {
                                        self.rec_depth -= 1;
                                        self.bf_analyzing.remove(&g.abs());
                                        let bf = Some(comp);
                                        if !self.stopped() { self.bf_memo.insert(g, bf); }
                                        return bf;
                                    }
                                }
                            }
                            // Algebraic multi-slot BandNodeH8 (lift + Conj) already handles [s_lo, s_hi) without breaking free-group cancellation!
                            Some(BandForm { rl: cf, c: None, rr: (0, 0), rl_wid: g, rr_wid: 0 })
                        }
                        _ => Some(BandForm { rl: cf, c: None, rr: (0, 0), rl_wid: g, rr_wid: 0 }),
                    }
                }
            }
        };
        self.rec_depth -= 1;
        self.bf_analyzing.remove(&g.abs());
        if !self.stopped() { self.bf_memo.insert(g, res); }
        res
    }

    fn eval_fg_rope(&mut self, words: &mut Vec<Wire>, u: u32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        self.total_calls += 1; self.ops_h7 += 1;
        if self.check_abort() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if u == 0 { self.fg_jumped = false; return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        self.rec_depth += 1;
        let res = self.eval_fg_rope_inner(words, u, slot, frac);
        self.rec_depth -= 1;
        res
    }
    fn eval_fg_rope_inner(&mut self, words: &mut Vec<Wire>, u: u32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        if let Some(pcs) = self.fg_cache.get(&u) {
            for i in 0..pcs.len() {
                let pc = self.fg_cache[&u][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) { self.fg_jumped = false; return (pc, y); }
            }
        }
        let (dt, rt) = self.fg.top(u);
        if slot >= rt {
            let pc = FusedPiece::Ray { r: rt, shift: dt };
            self.insert_fg_cache(u, pc);
            self.fg_jumped = false;
            return (pc, (slot + dt, frac));
        }
        if slot == 0 {
            let (az, pz) = self.fg.z(u);
            let req_z = (-pz).max(0) as u64;
            if az <= (req_z as i64) && (req_z == 0 || (frac != 0 && self.st.first_sym(frac) == 0 && self.st.first_cnt(frac) >= req_z)) {
                let pc = FusedPiece::ZeroRay { min_z: req_z, slope_sh: az };
                let y = apply_piece(&mut self.st, pc, 0, frac).unwrap();
                self.insert_fg_cache(u, pc);
                self.fg_jumped = false;
                return (pc, y);
            }
        }
        let node = self.fg.nodes[u as usize];
        match node.kind {
            FgKind::Run { sym } => {
                let cnt = node.len;
                if sym == 1 {
                    self.fg_jumped = false;
                    let pc = piece_cap_x0_pow(&mut self.st, slot, frac, cnt);
                    let y = apply_piece(&mut self.st, pc, slot, frac).unwrap();
                    return (pc, y);
                }
                if sym == -1 {
                    self.fg_jumped = false;
                    let pc = piece_x0_pow(&mut self.st, slot, frac, cnt);
                    let y = apply_piece(&mut self.st, pc, slot, frac).unwrap();
                    return (pc, y);
                }
                if slot == 0 {
                    self.fg_jumped = false;
                    return (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac));
                }
                let mut cs = slot; let mut cf = frac; let mut acc = FusedPiece::Ray { r: 0, shift: 0 };
                let pos_s = sym.abs(); let mut rem = cnt; let mut iters = 0u64; let mut jumped = false;
                while rem > 0 && !self.stopped() {
                    self.total_calls += 1;
                    if self.check_abort() { break; }
                    iters += 1;
                    let (pu, yu) = if sym > 0 {
                        let inf = self.fg.sym_to_lift[&pos_s];
                        let wid = self.fg.sym_to_lift_wid.get(&pos_s).copied().unwrap_or(0);
                        if wid != 0 && self.fg.cost(inf) > 24 { self.eval_core(words, wid, cs - 1, cf) } else { self.eval_fg_rope(words, inf, cs - 1, cf) }
                    } else {
                        let ini = self.fg.sym_to_lift_inv[&pos_s];
                        let wid = self.fg.sym_to_lift_wid.get(&pos_s).copied().unwrap_or(0);
                        if wid != 0 && self.fg.cost(ini) > 24 { self.eval_core(words, -wid, cs - 1, cf) } else { self.eval_fg_rope(words, ini, cs - 1, cf) }
                    };
                    if self.stopped() { break; }
                    let pl = lift_piece(&mut self.st, pu, 1);
                    if let Some((tsk, pj, yj)) = self.try_piece_power_jump(pl, cs, cf, rem) {
                        acc = comp_pieces(&mut self.st, acc, pj);
                        cs = yj.0; cf = yj.1; rem -= tsk; jumped = true; self.h8_fg_run_jumps += 1; continue;
                    }
                    acc = comp_pieces(&mut self.st, acc, pl);
                    cs = yu.0 + 1; cf = yu.1; rem -= 1;
                }
                if !self.stopped() && (!self.enable_h8 || matches!(acc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. }) || (!jumped && iters > 6 && self.fg.cost(self.fg.sym_to_lift[&pos_s]) <= 24)) {
                    self.insert_fg_cache(u, acc);
                }
                self.fg_jumped = jumped;
                (acc, (cs, cf))
            }
            FgKind::Repeat { base, cnt } => {
                // Zero-bloat periodic multi-symbol run jumping (cures (x_0;lift(X_0))^255 in O(1)!)
                let mut cs = slot; let mut cf = frac; let mut acc = FusedPiece::Ray { r: 0, shift: 0 };
                let mut rem = cnt; let mut iters = 0u64; let mut jumped = false;
                while rem > 0 && !self.stopped() {
                    self.total_calls += 1;
                    if self.check_abort() { break; }
                    iters += 1;
                    let (p1, y1) = self.eval_fg_rope(words, base, cs, cf);
                    if self.stopped() { break; }
                    if let Some((tsk, pj, yj)) = self.try_piece_power_jump(p1, cs, cf, rem) {
                        acc = comp_pieces(&mut self.st, acc, pj);
                        cs = yj.0; cf = yj.1; rem -= tsk; jumped = true; self.h8_fg_run_jumps += 1; continue;
                    }
                    acc = comp_pieces(&mut self.st, acc, p1);
                    cs = y1.0; cf = y1.1; rem -= 1;
                }
                if !self.stopped() && (matches!(acc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. }) || (!jumped && iters > 6 && self.fg.cost(base) <= 24)) {
                    self.insert_fg_cache(u, acc);
                }
                self.fg_jumped = jumped;
                (acc, (cs, cf))
            }
            FgKind::Cat { left, right } => {
                let o0 = self.ops_h7;
                let (p1, y1) = self.eval_fg_rope(words, left, slot, frac);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let j1 = self.fg_jumped; let heavy1 = self.ops_h7 - o0 >= 6;
                let o1 = self.ops_h7;
                let (p2, y2) = self.eval_fg_rope(words, right, y1.0, y1.1);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let j2 = self.fg_jumped; let heavy2 = self.ops_h7 - o1 >= 6;
                let pc = comp_pieces(&mut self.st, p1, p2);
                let any_jmp = j1 || j2;
                let ucost = self.fg.cost(u);
                if !self.enable_h8 || matches!(pc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. }) || ucost <= 16 || (ucost <= 24 && !any_jmp && heavy1 && heavy2) {
                    self.insert_fg_cache(u, pc);
                }
                self.fg_jumped = any_jmp;
                (pc, y2)
            }
        }
    }

    fn eval_band_unit_shifted(&mut self, words: &mut Vec<Wire>, nid: usize, acc_c: i64, cur_f: u32) -> (FusedPiece, u32) {
        self.total_calls += 1;
        if self.check_abort() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
        self.rec_depth += 1;
        let res = self.eval_band_unit_shifted_inner(words, nid, acc_c, cur_f);
        self.rec_depth -= 1;
        res
    }
    fn eval_band_unit_shifted_inner(&mut self, words: &mut Vec<Wire>, nid: usize, acc_c: i64, cur_f: u32) -> (FusedPiece, u32) {
        let z = self.z_count(cur_f);
        let bn = self.band_nodes[nid].clone();
        if z < acc_c + bn.z_lo {
            let p_id = if z > 0 { let zp = self.st.mk_run(0, z as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
            return (FusedPiece::Cell { s1: 0, p1: p_id, s2: 0, p2: p_id }, cur_f);
        }
        if z >= acc_c + bn.z_hi { return (FusedPiece::ZeroRay { min_z: (acc_c + bn.z_hi) as u64, slope_sh: 0 }, cur_f); }
        match bn.kind {
            BandKind::Base(g) => {
                self.band_route_hits += 1;
                let loc_f = if acc_c > 0 { self.shift_z(cur_f, acc_c) } else { cur_f };
                let (pc_loc, y_loc) = self.eval_flat(words, g, 0, loc_f);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                let out_f = if acc_c > 0 { self.prepend_zeros(y_loc.1, acc_c) } else { y_loc.1 };
                let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                (pc_out, out_f)
            }
            BandKind::Conj(m, mw, sub) => {
                let loc_f = if acc_c > 0 { self.shift_z(cur_f, acc_c) } else { cur_f };
                let (p1, y1) = self.eval_res(words, m.0, mw, 0, loc_f);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                let (p2, y2) = self.eval_band_node(words, sub, y1.0, y1.1);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                if self.enable_h8 && y2.0 == y1.0 && y2.1 == y1.1 && is_identity_piece(&mut self.st, p2) {
                    self.h8_conj_id_shortcuts += 1;
                    let p12 = comp_pieces(&mut self.st, p1, p2);
                    let pc_loc = comp_pieces(&mut self.st, p12, invert_piece(p1));
                    let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                    return (pc_out, cur_f);
                }
                let (p3, y3) = self.eval_res(words, m.1, -mw, y2.0, y2.1);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                let p12 = comp_pieces(&mut self.st, p1, p2);
                let pc_loc = comp_pieces(&mut self.st, p12, p3);
                let out_f = if acc_c > 0 { self.prepend_zeros(y3.1, acc_c) } else { y3.1 };
                let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                (pc_out, out_f)
            }
            BandKind::Comp(chs) => {
                let use_memo = !bn.disjoint && (bn.z_hi - bn.z_lo) <= 24;
                if use_memo {
                    let loc_f = if acc_c > 0 { self.shift_z(cur_f, acc_c) } else { cur_f };
                    if let Some(pcs) = self.band_eval_cache.get(&nid) {
                        for i in 0..pcs.len() {
                            let pc_loc = self.band_eval_cache[&nid][i];
                            if let Some((0, yf)) = apply_piece(&mut self.st, pc_loc, 0, loc_f) {
                                self.band_memo_hits += 1;
                                let out_f = if acc_c > 0 { self.prepend_zeros(yf, acc_c) } else { yf };
                                let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                                return (pc_out, out_f);
                            }
                        }
                    }
                    let mut f_now = loc_f; let mut pc_acc: Option<FusedPiece> = None;
                    for (c, ch) in chs {
                        if self.stopped() { break; }
                        let zc = self.z_count(f_now);
                        let czlo = self.band_nodes[ch].z_lo; let czhi = self.band_nodes[ch].z_hi;
                        let pc_step = if zc < c + czlo {
                            let p_id = if zc > 0 { let zp = self.st.mk_run(0, zc as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                            FusedPiece::Cell { s1: 0, p1: p_id, s2: 0, p2: p_id }
                        } else if zc >= c + czhi {
                            FusedPiece::ZeroRay { min_z: (c + czhi) as u64, slope_sh: 0 }
                        } else {
                            let (ps, nf) = self.eval_band_unit_shifted(words, ch, c, f_now);
                            if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                            f_now = nf; ps
                        };
                        pc_acc = Some(match pc_acc { None => pc_step, Some(a) => comp_pieces(&mut self.st, a, pc_step) });
                    }
                    if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                    let pc_loc = pc_acc.unwrap_or(FusedPiece::Ray { r: 0, shift: 0 });
                    self.insert_band_eval_cache(nid, pc_loc);
                    let out_f = if acc_c > 0 { self.prepend_zeros(f_now, acc_c) } else { f_now };
                    let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                    return (pc_out, out_f);
                }
                let mut f_now = cur_f; let mut pc_acc: Option<FusedPiece> = None;
                for (c, ch) in chs {
                    if self.stopped() { break; }
                    let zc = self.z_count(f_now);
                    let c_tot = acc_c + c;
                    let czlo = self.band_nodes[ch].z_lo; let czhi = self.band_nodes[ch].z_hi;
                    let pc_step = if zc < c_tot + czlo {
                        let p_id = if zc > 0 { let zp = self.st.mk_run(0, zc as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                        FusedPiece::Cell { s1: 0, p1: p_id, s2: 0, p2: p_id }
                    } else if zc >= c_tot + czhi {
                        FusedPiece::ZeroRay { min_z: (c_tot + czhi) as u64, slope_sh: 0 }
                    } else {
                        let (ps, nf) = self.eval_band_unit_shifted(words, ch, c_tot, f_now);
                        if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                        f_now = nf; ps
                    };
                    pc_acc = Some(match pc_acc { None => pc_step, Some(a) => comp_pieces(&mut self.st, a, pc_step) });
                }
                (pc_acc.unwrap_or(FusedPiece::Ray { r: 0, shift: 0 }), f_now)
            }
            BandKind::Lift(_, _) => unreachable!(),
        }
    }

    fn eval_band_node(&mut self, words: &mut Vec<Wire>, nid: usize, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        self.total_calls += 1;
        if self.check_abort() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        self.rec_depth += 1;
        let res = self.eval_band_node_inner(words, nid, slot, frac);
        self.rec_depth -= 1;
        res
    }
    fn eval_band_node_inner(&mut self, words: &mut Vec<Wire>, nid: usize, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        let bn = self.band_nodes[nid].clone();
        if slot >= bn.r_hi { return (FusedPiece::Ray { r: bn.r_hi, shift: 0 }, (slot, frac)); }
        if slot < bn.s_lo {
            let pc = if slot == 0 { FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 } } else { FusedPiece::Cell { s1: slot, p1: 0, s2: slot, p2: 0 } };
            return (pc, (slot, frac));
        }
        if bn.is_unit() { let (pc, of) = self.eval_band_unit_shifted(words, nid, 0, frac); return (pc, (0, of)); }
        if self.enable_h8 && slot == 0 && bn.z_hi > 0 && self.z_count(frac) >= bn.z_hi {
            return (FusedPiece::ZeroRay { min_z: bn.z_hi as u64, slope_sh: 0 }, (0, frac));
        }
        // Compact higher-slot memo (`s_lo >= 1 and r_hi - s_lo <= 4`) for Conj & non-disjoint Comp
        let use_memo = self.enable_h8 && bn.s_lo >= 1 && (bn.r_hi - bn.s_lo) <= 4
            && (matches!(bn.kind, BandKind::Conj(_, _, _)) || (matches!(bn.kind, BandKind::Comp(_)) && !bn.disjoint));
        if use_memo {
            if let Some(pcs) = self.band_eval_cache.get(&nid) {
                for i in 0..pcs.len() {
                    let pc = self.band_eval_cache[&nid][i];
                    if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) {
                        self.band_memo_hits += 1;
                        return (pc, y);
                    }
                }
            }
            let o0 = self.ops_h7;
            let (pc, y) = self.eval_band_node_body(words, &bn, slot, frac);
            if !self.stopped() && (matches!(pc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. }) || (self.ops_h7 - o0) >= 12) {
                self.insert_band_eval_cache(nid, pc);
            }
            return (pc, y);
        }
        self.eval_band_node_body(words, &bn, slot, frac)
    }
    fn eval_band_node_body(&mut self, words: &mut Vec<Wire>, bn: &BandNode, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        match &bn.kind {
            BandKind::Lift(s, sub) => {
                let s = *s; let sub = *sub;
                let (pu, yu) = self.eval_band_node(words, sub, slot - s, frac);
                (lift_piece(&mut self.st, pu, s), (yu.0 + s, yu.1))
            }
            BandKind::Conj(m, mw, sub) => {
                let m = *m; let mw = *mw; let sub = *sub;
                let (p1, y1) = self.eval_res(words, m.0, mw, slot, frac);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let (p2, y2) = self.eval_band_node(words, sub, y1.0, y1.1);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                if self.enable_h8 && y2.0 == y1.0 && y2.1 == y1.1 && is_identity_piece(&mut self.st, p2) {
                    self.h8_conj_id_shortcuts += 1;
                    let p12 = comp_pieces(&mut self.st, p1, p2);
                    return (comp_pieces(&mut self.st, p12, invert_piece(p1)), (slot, frac));
                }
                let (p3, y3) = self.eval_res(words, m.1, -mw, y2.0, y2.1);
                let p12 = comp_pieces(&mut self.st, p1, p2);
                (comp_pieces(&mut self.st, p12, p3), y3)
            }
            BandKind::Base(g) => { self.band_route_hits += 1; self.eval_flat(words, *g, slot, frac) }
            BandKind::Comp(chs) => {
                if self.enable_h8 && bn.disjoint {
                    // O(1) disjoint-slot dispatch!
                    for &(zsh, ch) in chs {
                        let ch_slo = self.band_nodes[ch].s_lo; let ch_r = self.band_nodes[ch].r_hi;
                        if ch_slo <= slot && slot < ch_r {
                            if ch_slo == 0 && ch_r == 1 {
                                let z = self.z_count(frac);
                                if zsh + self.band_nodes[ch].z_lo <= z && z < zsh + self.band_nodes[ch].z_hi {
                                    let (p, nf) = self.eval_band_unit_shifted(words, ch, zsh, frac);
                                    return (p, (0, nf));
                                }
                            } else {
                                return self.eval_band_node(words, ch, slot, frac);
                            }
                        }
                    }
                    if slot == 0 {
                        let z = self.z_count(frac);
                        let p_id = if z > 0 { let zp = self.st.mk_run(0, z as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                        return (FusedPiece::Cell { s1: 0, p1: p_id, s2: 0, p2: p_id }, (0, frac));
                    }
                    return (FusedPiece::Cell { s1: slot, p1: 0, s2: slot, p2: 0 }, (slot, frac));
                }
                let mut cs = slot; let mut cf = frac; let mut acc = FusedPiece::Ray { r: 0, shift: 0 };
                for &(zsh, ch) in chs {
                    if self.stopped() { break; }
                    let ch_slo = self.band_nodes[ch].s_lo; let ch_r = self.band_nodes[ch].r_hi;
                    let ps = if cs >= ch_r { FusedPiece::Ray { r: ch_r, shift: 0 } }
                    else if cs < ch_slo { if cs == 0 { FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 } } else { FusedPiece::Cell { s1: cs, p1: 0, s2: cs, p2: 0 } } }
                    else if ch_slo == 0 && ch_r == 1 { let (p, nf) = self.eval_band_unit_shifted(words, ch, zsh, cf); cf = nf; p }
                    else { let (p, ny) = self.eval_band_node(words, ch, cs, cf); cs = ny.0; cf = ny.1; p };
                    acc = comp_pieces(&mut self.st, acc, ps);
                }
                (acc, (cs, cf))
            }
        }
    }

    fn traverse_band_nt(&mut self, words: &mut Vec<Wire>, nid: usize, base_shift: i64, cur_f: u32, rem: u64, a_pre: i64, req_pre: i64, a_post: i64, req_post: i64) -> (u64, FusedPiece, u32, i64, i64, bool) {
        self.total_calls += 1;
        if self.check_abort() { return (0, FusedPiece::Ray { r: 0, shift: 0 }, cur_f, 0, 0, false); }
        self.rec_depth += 1;
        let res = self.traverse_band_nt_inner(words, nid, base_shift, cur_f, rem, a_pre, req_pre, a_post, req_post);
        self.rec_depth -= 1;
        res
    }
    fn traverse_band_nt_inner(&mut self, words: &mut Vec<Wire>, nid: usize, base_shift: i64, cur_f: u32, rem: u64, a_pre: i64, req_pre: i64, a_post: i64, req_post: i64) -> (u64, FusedPiece, u32, i64, i64, bool) {
        let net_dz = -(a_pre + a_post);
        let z_start = self.z_count(cur_f);
        let rel_z_in = z_start - base_shift;
        let l_abs = base_shift + self.band_nodes[nid].z_lo;
        let r_abs = base_shift + self.band_nodes[nid].z_hi;
        let tkey = (nid, rel_z_in, a_pre, a_post);
        if rel_z_in >= 0 {
            if let Some(entries) = self.trav_cache.get(&tkey).cloned() {
                let loc_f = if base_shift > 0 { self.shift_z(cur_f, base_shift) } else { cur_f };
                for (t_c, mzi_r, mzm_r, pc_rel) in entries {
                    if t_c <= rem && (mzi_r + base_shift) >= req_pre && (mzm_r + base_shift) >= req_post {
                        if let Some((0, yf)) = apply_piece(&mut self.st, pc_rel, 0, loc_f) {
                            let new_f = if base_shift > 0 { self.prepend_zeros(yf, base_shift) } else { yf };
                            let pc_glob = if base_shift > 0 { self.shift_piece_pos_fast(pc_rel, base_shift) } else { pc_rel };
                            self.band_trav_hits += 1;
                            return (t_c, pc_glob, new_f, mzi_r + base_shift, mzm_r + base_shift, true);
                        }
                    }
                }
            }
        }
        let mut steps_used = 0u64; let mut pc_acc = FusedPiece::Ray { r: 0, shift: 0 };
        let mut f_now = cur_f; let mut min_zi = i64::MAX / 2; let mut min_zm = i64::MAX / 2;
        let mut exited = false;
        let is_leaf = matches!(self.band_nodes[nid].kind, BandKind::Base(_) | BandKind::Conj(_, _, _));
        let children_copy = match self.band_nodes[nid].kind { BandKind::Comp(ref chs) => chs.clone(), _ => Vec::new() };

        while steps_used < rem && !self.stopped() {
            self.total_calls += 1;
            if self.check_abort() { break; }
            let z_now = self.z_count(f_now);
            let z1 = z_now - a_pre;
            // Soundness fix #2 (Track 71D1 TC_S1Grow bug): exit on BOTH boundaries!
            if z1 < l_abs || z1 >= r_abs { exited = true; break; }
            if z_now < req_pre { break; }
            if !is_leaf {
                let mut active: Vec<(usize, i64, usize)> = Vec::new();
                for (idx_c, &(c, ch)) in children_copy.iter().enumerate() {
                    let lo = base_shift + c + self.band_nodes[ch].z_lo;
                    let hi = base_shift + c + self.band_nodes[ch].z_hi;
                    if lo <= z1 && z1 < hi { active.push((idx_c, base_shift + c, ch)); }
                }
                if active.is_empty() {
                    let t_gap: u64 = if net_dz > 0 {
                        let z1_stop = children_copy.iter().map(|&(c, ch)| base_shift + c + self.band_nodes[ch].z_lo).filter(|&v| v > z1).min().unwrap_or(r_abs);
                        if z1 >= req_post { (rem - steps_used).min(((z1_stop - 1 - z1) / net_dz + 1) as u64) } else { 0 }
                    } else {
                        let z1_stop = children_copy.iter().map(|&(c, ch)| base_shift + c + self.band_nodes[ch].z_hi).filter(|&v| v <= z1).max().unwrap_or(l_abs);
                        let z_floor = req_pre.max(req_post + a_pre).max(z1_stop + a_pre);
                        if z_now >= z_floor { (rem - steps_used).min(((z_now - z_floor) / (-net_dz) + 1) as u64) } else { 0 }
                    };
                    if t_gap >= 1 {
                        if let Some(dz_tot) = (t_gap as i64).checked_mul(net_dz) {
                            let p_in = if z_now > 0 { let zp = self.st.mk_run(0, z_now as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                            let z_out = z_now + dz_tot;
                            let p_out = if z_out > 0 { let zp = self.st.mk_run(0, z_out as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                            let pc_g = normalize_piece(&self.st, FusedPiece::Cell { s1: 0, p1: p_in, s2: 0, p2: p_out });
                            pc_acc = comp_pieces(&mut self.st, pc_acc, pc_g);
                            let z_last = z_now + ((t_gap - 1) as i64) * net_dz;
                            min_zi = min_zi.min(z_now).min(z_last);
                            min_zm = min_zm.min(z1).min(z_last - a_pre);
                            f_now = self.shift_z(f_now, -dz_tot);
                            steps_used += t_gap; continue;
                        }
                    }
                    break;
                } else if active.len() == 1 {
                    let (idx_act, c_act, ch_act) = active[0];
                    let act_lo = c_act + self.band_nodes[ch_act].z_lo;
                    let act_hi = c_act + self.band_nodes[ch_act].z_hi;
                    let mut isolated = true;
                    for (idx_o, &(c_o, ch_o)) in children_copy.iter().enumerate() {
                        // Soundness fix #1 & #3: index-based self-skip + FULL two-sided disjointness!
                        if idx_o == idx_act { continue; }
                        let o_lo = base_shift + c_o + self.band_nodes[ch_o].z_lo;
                        let o_hi = base_shift + c_o + self.band_nodes[ch_o].z_hi;
                        if o_lo < act_hi && o_hi > act_lo { isolated = false; break; }
                    }
                    if isolated {
                        let (t_sub, pc_sub, f_sub, mzi_s, mzm_s, _) = self.traverse_band_nt(words, ch_act, c_act, f_now, rem - steps_used, a_pre, req_pre, a_post, req_post);
                        if t_sub == 0 || self.stopped() { break; }
                        pc_acc = comp_pieces(&mut self.st, pc_acc, pc_sub);
                        f_now = f_sub; min_zi = min_zi.min(mzi_s); min_zm = min_zm.min(mzm_s);
                        steps_used += t_sub; continue;
                    }
                }
            }
            let f1 = self.shift_z(f_now, a_pre);
            let (pc_c, f_mid) = self.eval_band_unit_shifted(words, nid, base_shift, f1);
            if self.stopped() { break; }
            let z_mid = self.z_count(f_mid);
            if z_mid < req_post { break; }
            let f_nxt = self.shift_z(f_mid, a_post);
            let mut pc_1 = pc_c;
            if a_pre != 0 || req_pre != 0 { pc_1 = comp_pieces(&mut self.st, FusedPiece::ZeroRay { min_z: req_pre as u64, slope_sh: a_pre }, pc_1); }
            if a_post != 0 || req_post != 0 { pc_1 = comp_pieces(&mut self.st, pc_1, FusedPiece::ZeroRay { min_z: req_post as u64, slope_sh: a_post }); }
            pc_acc = comp_pieces(&mut self.st, pc_acc, pc_1);
            min_zi = min_zi.min(z_now); min_zm = min_zm.min(z_mid);
            f_now = f_nxt; steps_used += 1;
        }
        if !exited && steps_used == rem {
            let z1_end = self.z_count(f_now) - a_pre;
            if z1_end < l_abs || z1_end >= r_abs { exited = true; }
        }
        if exited && !self.stopped() && steps_used >= 2 && rel_z_in >= 0 && !is_leaf {
            if let FusedPiece::Cell { s1: 0, p1, s2: 0, p2 } = pc_acc {
                if self.z_count(p1) >= base_shift && self.z_count(p2) >= base_shift {
                    let p1_r = if base_shift > 0 { self.st.suffix(p1, base_shift as u64) } else { p1 };
                    let p2_r = if base_shift > 0 { self.st.suffix(p2, base_shift as u64) } else { p2 };
                    let pc_rel = normalize_piece(&self.st, FusedPiece::Cell { s1: 0, p1: p1_r, s2: 0, p2: p2_r });
                    let lst = self.trav_cache.entry(tkey).or_default();
                    if lst.len() < 24 { lst.push((steps_used, min_zi - base_shift, min_zm - base_shift, pc_rel)); }
                }
            }
        }
        (steps_used, pc_acc, f_now, min_zi, min_zm, exited)
    }

    fn eval_power_orbit(&mut self, words: &mut Vec<Wire>, base_g: i32, total_steps: u64, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        let bf = self.get_band_form(words, base_g);
        let mut cur_s = slot; let mut cur_f = frac; let mut pc_total = FusedPiece::Ray { r: 0, shift: 0 };
        let mut rem = total_steps;
        let unit_params = if let Some(b) = bf {
            if let Some(cid) = b.c {
                if self.band_nodes[cid].is_unit() {
                    let zl = self.fg.z(b.rl.0); let zr = self.fg.z(b.rr.0);
                    if Self::is_usable_zray_val(zl) && Self::is_usable_zray_val(zr) {
                        Some((cid, zl.0, Self::req_z_stay_unit(zl), zr.0, Self::req_z_stay_unit(zr)))
                    } else { None }
                } else { None }
            } else { None }
        } else { None };

        while rem > 0 && !self.stopped() {
            self.total_calls += 1;
            if self.check_abort() { break; }
            if let Some((bn, a_pre, req_pre, a_post, req_post)) = unit_params {
                let net_dz = -(a_pre + a_post);
                if cur_s == 0 && net_dz != 0 {
                    let z_cur = self.z_count(cur_f);
                    let z1 = z_cur - a_pre;
                    let bn_zlo = self.band_nodes[bn].z_lo; let bn_zhi = self.band_nodes[bn].z_hi;
                    if z_cur >= req_pre && z1 < bn_zlo && z1 >= req_post {
                        let t_skip = if net_dz > 0 { rem.min(((bn_zlo - 1 - z1) / net_dz + 1) as u64) }
                                     else { let zf = req_pre.max(req_post + a_pre); if z_cur >= zf { rem.min(((z_cur - zf) / (-net_dz) + 1) as u64) } else { 0 } };
                        if t_skip >= 2 {
                            if let Some(dz_tot) = (t_skip as i64).checked_mul(net_dz) {
                                let p_in = if z_cur > 0 { let zp = self.st.mk_run(0, z_cur as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                                let z_out = z_cur + dz_tot;
                                let p_out = if z_out > 0 { let zp = self.st.mk_run(0, z_out as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                                let pc_j = normalize_piece(&self.st, FusedPiece::Cell { s1: 0, p1: p_in, s2: 0, p2: p_out });
                                cur_f = self.shift_z(cur_f, -dz_tot);
                                pc_total = comp_pieces(&mut self.st, pc_total, pc_j);
                                rem -= t_skip; continue;
                            }
                        }
                    }
                    if z_cur >= req_pre && z1 >= bn_zhi && z1 >= req_post {
                        let t_skip = if net_dz > 0 { rem }
                                     else { let zf = req_pre.max(req_post + a_pre).max(bn_zhi + a_pre); if z_cur >= zf { rem.min(((z_cur - zf) / (-net_dz) + 1) as u64) } else { 0 } };
                        if t_skip >= 2 {
                            if let Some(dz_tot) = (t_skip as i64).checked_mul(net_dz) {
                                let mut rz = req_pre.max(req_post + a_pre).max(bn_zhi + a_pre);
                                if net_dz < 0 {
                                    if let Some(extra) = ((t_skip - 1) as i64).checked_mul(-net_dz) {
                                        rz = rz.max(rz.saturating_add(extra));
                                    }
                                }
                                let pc_j = FusedPiece::ZeroRay { min_z: rz as u64, slope_sh: -dz_tot };
                                cur_f = self.shift_z(cur_f, -dz_tot);
                                pc_total = comp_pieces(&mut self.st, pc_total, pc_j);
                                rem -= t_skip; continue;
                            }
                        }
                    }
                    if z_cur >= req_pre && bn_zlo <= z1 && z1 < bn_zhi {
                        let (t_sub, pc_sub, f_sub, _, _, _) = self.traverse_band_nt(words, bn, 0, cur_f, rem, a_pre, req_pre, a_post, req_post);
                        if self.stopped() { break; }
                        if t_sub >= 1 {
                            pc_total = comp_pieces(&mut self.st, pc_total, pc_sub);
                            cur_f = f_sub; rem -= t_sub; continue;
                        }
                    }
                }
            }
            let (pc1, y1) = self.eval_core(words, base_g, cur_s, cur_f);
            if self.stopped() { break; }
            if let Some((tsk, pj, yj)) = self.try_piece_power_jump(pc1, cur_s, cur_f, rem) {
                pc_total = comp_pieces(&mut self.st, pc_total, pj);
                cur_s = yj.0; cur_f = yj.1; rem -= tsk; continue;
            }
            pc_total = comp_pieces(&mut self.st, pc_total, pc1); cur_s = y1.0; cur_f = y1.1; rem -= 1;
        }
        (pc_total, (cur_s, cur_f))
    }

    fn eval_flat(&mut self, words: &mut Vec<Wire>, k: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        self.total_calls += 1; self.ops_h7 += 1;
        if self.check_abort() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if k == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        self.rec_depth += 1;
        let res = self.eval_flat_inner(words, k, slot, frac);
        self.rec_depth -= 1;
        res
    }
    fn eval_flat_inner(&mut self, words: &mut Vec<Wire>, k: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        if let Some(pcs) = self.cache.get(&k) {
            for i in 0..pcs.len() {
                let pc = self.cache[&k][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) { return (pc, y); }
            }
        }
        let (dt, rt) = if self.enable_h8 {
            let cf_k = self.fg.canon(words, k).0;
            if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
            self.fg.top(cf_k)
        } else { self.top_aff(words, k) };
        if slot >= rt { let pc = FusedPiece::Ray { r: rt, shift: dt }; self.insert_cache(k, pc); return (pc, (slot + dt, frac)); }
        if slot == 0 {
            let (az, pz) = if self.enable_h8 {
                let cf_k = self.fg.canon(words, k).0;
                self.fg.z(cf_k)
            } else { self.z_aff(words, k) };
            let rq = (-pz).max(0) as u64;
            if az <= (rq as i64) && (rq == 0 || (frac != 0 && self.st.first_sym(frac) == 0 && self.st.first_cnt(frac) >= rq)) {
                let pc = FusedPiece::ZeroRay { min_z: rq, slope_sh: az };
                let y = apply_piece(&mut self.st, pc, 0, frac).unwrap(); self.insert_cache(k, pc); return (pc, y);
            }
        }
        let inv = k < 0;
        let wnode = words[k.unsigned_abs() as usize];
        match wnode {
            Wire::Id => (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)),
            Wire::X => {
                let pc = if inv { piece_x0_pow(&mut self.st, slot, frac, 1) } else { piece_cap_x0_pow(&mut self.st, slot, frac, 1) };
                let y = apply_piece(&mut self.st, pc, slot, frac).unwrap();
                self.insert_cache(k, pc); (pc, y)
            }
            Wire::Raise0(m) => {
                let pc = if inv { piece_cap_x0_pow(&mut self.st, slot, frac, m as u64) } else { piece_x0_pow(&mut self.st, slot, frac, m as u64) };
                let y = apply_piece(&mut self.st, pc, slot, frac).unwrap();
                self.insert_cache(k, pc); (pc, y)
            }
            Wire::Lift(u) => {
                if slot == 0 { (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac)) }
                else {
                    let ch = if inv { -u } else { u };
                    let (pu, yu) = if self.in_analysis { self.eval_flat(words, ch, slot - 1, frac) } else { self.eval_core(words, ch, slot - 1, frac) };
                    if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                    let pl = lift_piece(&mut self.st, pu, 1);
                    if !self.enable_h8 { self.insert_cache(k, pl); }
                    (pl, (yu.0 + 1, yu.1))
                }
            }
            Wire::Cat(u0, v0) => {
                let (u, v) = if inv { (-v0, -u0) } else { (u0, v0) };
                let o0 = self.ops_h7;
                let (pu, y1) = if self.in_analysis { self.eval_flat(words, u, slot, frac) } else { self.eval_core(words, u, slot, frac) };
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let ops_u = self.ops_h7 - o0;
                let o1 = self.ops_h7;
                let (pv, y2) = if self.in_analysis { self.eval_flat(words, v, y1.0, y1.1) } else { self.eval_core(words, v, y1.0, y1.1) };
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let ops_v = self.ops_h7 - o1;
                let pc = comp_pieces(&mut self.st, pu, pv);
                if !self.enable_h8 {
                    self.insert_cache(k, pc);
                } else {
                    let max_ch = self.piece_len(pu).max(self.piece_len(pv));
                    let cur_pl = self.piece_len(pc);
                    let cur_w = self.cache.get(&k).map(|v| v.len()).unwrap_or(0);
                    if cur_w < 8
                        || matches!(pc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. })
                        || (ops_u >= 6 && ops_v >= 6)
                        || (ops_u + ops_v >= 28)
                        || (max_ch >= 4 && cur_pl < max_ch && cur_pl <= 12)
                    {
                        self.insert_cache(k, pc);
                    }
                }
                (pc, y2)
            }
        }
    }

    fn eval_core(&mut self, words: &mut Vec<Wire>, k: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        if self.in_analysis || k == 0 { return self.eval_flat(words, k, slot, frac); }
        self.total_calls += 1; self.ops_h7 += 1;
        if self.check_abort() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        self.rec_depth += 1;
        let res = self.eval_core_inner(words, k, slot, frac);
        self.rec_depth -= 1;
        res
    }
    fn eval_core_inner(&mut self, words: &mut Vec<Wire>, k: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        let cf = self.fg.canon(words, k).0;
        if self.check_abort() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        let fgl = self.fg.len(cf);
        if fgl > self.max_canon_fgl { self.max_canon_fgl = fgl; }
        if cf == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }

        if let Some(pcs) = self.cache.get(&k) {
            for i in 0..pcs.len() {
                let pc = self.cache[&k][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) { return (pc, y); }
            }
        }
        let (dt, rt) = self.fg.top(cf);
        if slot >= rt { let pc = FusedPiece::Ray { r: rt, shift: dt }; self.insert_cache(k, pc); return (pc, (slot + dt, frac)); }
        if slot == 0 {
            let (az, pz) = self.fg.z(cf); let rq = (-pz).max(0) as u64;
            if az <= (rq as i64) && (rq == 0 || (frac != 0 && self.st.first_sym(frac) == 0 && self.st.first_cnt(frac) >= rq)) {
                let pc = FusedPiece::ZeroRay { min_z: rq, slope_sh: az };
                let y = apply_piece(&mut self.st, pc, 0, frac).unwrap(); self.insert_cache(k, pc); return (pc, y);
            }
        }
        let wnode = words[k.unsigned_abs() as usize];
        if self.enable_h8 {
            if let Wire::Lift(u0) = wnode {
                if slot == 0 { return (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac)); }
                let ch = if k < 0 { -u0 } else { u0 };
                let (pu, yu) = self.eval_core(words, ch, slot - 1, frac);
                if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                return (lift_piece(&mut self.st, pu, 1), (yu.0 + 1, yu.1));
            }
        }
        let pd_opt = self.get_conj_pow_desc(words, k);
        // Weapon A1: High-power ConjPow (H7: power >= 2; H8: power >= 4 before BandForm!)
        if let Some(ref pd) = pd_opt {
            if !self.enable_h8 || pd.power >= 4 {
                let o0 = self.ops_h7;
                let mut cs = slot; let mut cf_b = frac; let mut pc_l = FusedPiece::Ray { r: 0, shift: 0 };
                for &w in &pd.l_facs { let (p, y) = self.eval_core(words, w, cs, cf_b); if self.stopped() { return (pc_l, y); } pc_l = comp_pieces(&mut self.st, pc_l, p); cs = y.0; cf_b = y.1; }
                let (pc_p, y_p) = self.eval_power_orbit(words, pd.base_g, pd.power, cs, cf_b);
                if self.stopped() { return (pc_p, y_p); }
                cs = y_p.0; cf_b = y_p.1; let mut pc_r = FusedPiece::Ray { r: 0, shift: 0 };
                for &w in &pd.r_facs { let (p, y) = self.eval_core(words, w, cs, cf_b); if self.stopped() { return (pc_r, y); } pc_r = comp_pieces(&mut self.st, pc_r, p); cs = y.0; cf_b = y.1; }
                let pc_lp = comp_pieces(&mut self.st, pc_l, pc_p);
                let pc = comp_pieces(&mut self.st, pc_lp, pc_r);
                if !self.enable_h8 || matches!(pc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. }) || (self.ops_h7 - o0) > 48 {
                    self.insert_cache(k, pc);
                }
                return (pc, (cs, cf_b));
            }
        }
        // Weapon B: Zero-bloat periodic run / short rope
        let rope_ok = if self.enable_h8 { self.fg.eff_cost(cf) <= 24 } else { self.fg.cost(cf) <= 32 };
        if rope_ok && matches!(wnode, Wire::Cat(_, _)) {
            return self.eval_fg_rope(words, cf, slot, frac);
        }
        // Weapon C: Multi-Slot DAG-Backed BandFormH8 (lifts fg.cost <= 48 cliff!)
        if let Some(bf) = self.get_band_form(words, k) {
            if let Some(cid) = bf.c {
                let ok_l = bf.rl.0 == 0 || if self.enable_h8 {
                    self.fg.len(bf.rl.0) <= 1024 && (self.fg.eff_cost(bf.rl.0) <= 64 || bf.rl_wid != 0)
                } else { self.fg.cost(bf.rl.0) <= 48 };
                let ok_r = bf.rr.0 == 0 || if self.enable_h8 {
                    self.fg.len(bf.rr.0) <= 1024 && (self.fg.eff_cost(bf.rr.0) <= 64 || bf.rr_wid != 0)
                } else { self.fg.cost(bf.rr.0) <= 48 };
                if ok_l && ok_r {
                    let o0 = self.ops_h7;
                    let (p1, y1) = self.eval_res(words, bf.rl.0, bf.rl_wid, slot, frac);
                    if self.stopped() { return (p1, y1); }
                    let (p2, y2) = self.eval_band_node(words, cid, y1.0, y1.1);
                    if self.stopped() { return (p2, y2); }
                    let (p3, y3) = self.eval_res(words, bf.rr.0, bf.rr_wid, y2.0, y2.1);
                    if self.stopped() { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                    let p12 = comp_pieces(&mut self.st, p1, p2);
                    let pc = comp_pieces(&mut self.st, p12, p3);
                    if self.enable_h8 && (matches!(pc, FusedPiece::Ray { .. } | FusedPiece::ZeroRay { .. }) || ((self.ops_h7 - o0) >= 64 && self.cache.get(&k).map(|v| v.len()).unwrap_or(0) < 12)) {
                        self.insert_cache(k, pc);
                    }
                    return (pc, y3);
                }
            }
        }
        // Weapon A2 (H8 only): Small-power ConjPow (power == 2..3) AFTER BandForm without cache bloat!
        if self.enable_h8 {
            if let Some(pd) = pd_opt {
                let mut cs = slot; let mut cf_b = frac; let mut pc_l = FusedPiece::Ray { r: 0, shift: 0 };
                for w in pd.l_facs { let (p, y) = self.eval_core(words, w, cs, cf_b); if self.stopped() { return (pc_l, y); } pc_l = comp_pieces(&mut self.st, pc_l, p); cs = y.0; cf_b = y.1; }
                let (pc_p, y_p) = self.eval_power_orbit(words, pd.base_g, pd.power, cs, cf_b);
                if self.stopped() { return (pc_p, y_p); }
                cs = y_p.0; cf_b = y_p.1; let mut pc_r = FusedPiece::Ray { r: 0, shift: 0 };
                for w in pd.r_facs { let (p, y) = self.eval_core(words, w, cs, cf_b); if self.stopped() { return (pc_r, y); } pc_r = comp_pieces(&mut self.st, pc_r, p); cs = y.0; cf_b = y.1; }
                let pc_lp = comp_pieces(&mut self.st, pc_l, pc_p);
                return (comp_pieces(&mut self.st, pc_lp, pc_r), (cs, cf_b));
            }
        }
        self.ops_h7 -= 1; self.total_calls -= 1;
        self.eval_flat(words, k, slot, frac)
    }

    fn eval_topsign_slice(&mut self, words: &mut Vec<Wire>, k: i32, slice_ops: u64) -> Option<(i8, u64)> {
        let old_lim = self.slice_limit;
        self.slice_hit = false;
        self.slice_limit = if slice_ops < u64::MAX / 2 { self.total_calls.saturating_add(slice_ops) } else { u64::MAX };
        let ops0 = self.ops_h7;
        let sgn = self.eval_topsign_online(words, k);
        let used = self.ops_h7.saturating_sub(ops0);
        let hit = self.slice_hit;
        self.slice_hit = false;
        self.slice_limit = old_lim;
        if hit { None } else { Some((sgn, used)) }
    }

    fn eval_topsign_online(&mut self, words: &mut Vec<Wire>, k: i32) -> i8 {
        if k == 0 { return 0; }
        let cf0 = self.fg.canon(words, k).0;
        if self.check_abort() { return 0; }
        if cf0 == 0 { return 0; }
        let fgl0 = self.fg.len(cf0);
        if fgl0 > self.max_canon_fgl { self.max_canon_fgl = fgl0; }
        let ops0 = self.ops_h7;
        let mut facs = Vec::with_capacity(16);
        fn unpack(words: &[Wire], wid: i32, depth: u32, out: &mut Vec<i32>) {
            if wid == 0 { return; }
            if depth >= 4 { out.push(wid); return; }
            match words[wid.unsigned_abs() as usize] {
                Wire::Id => {}
                Wire::Cat(u0, v0) => {
                    if u0 == v0 { out.push(wid); return; }
                    let (u, v) = if wid < 0 { (-v0, -u0) } else { (u0, v0) };
                    unpack(words, u, depth + 1, out); unpack(words, v, depth + 1, out);
                }
                _ => out.push(wid),
            }
        }
        unpack(words, k, 0, &mut facs);
        let mut red: Vec<i32> = Vec::with_capacity(facs.len());
        for f in facs { if f == 0 { continue; } if red.last().copied() == Some(-f) { red.pop(); } else { red.push(f); } }
        loop {
            let mut ch = false;
            while !red.is_empty() && matches!(words[red[0].unsigned_abs() as usize], Wire::Lift(_)) { red.remove(0); ch = true; }
            while !red.is_empty() && matches!(words[red.last().unwrap().unsigned_abs() as usize], Wire::Lift(_)) { red.pop(); ch = true; }
            if ch {
                let mut r2 = Vec::with_capacity(red.len());
                for f in red { if r2.last().copied() == Some(-f) { r2.pop(); } else { r2.push(f); } }
                red = r2;
            } else { break; }
        }
        let mut slot = 0i64; let mut frac = 0u32;
        for f in red {
            let (_, y) = self.eval_core(words, f, slot, frac);
            if self.stopped() { return 0; }
            slot = y.0; frac = y.1;
        }
        let q_ops = self.ops_h7 - ops0;
        if q_ops > self.max_1q_ops { self.max_1q_ops = q_ops; }
        if slot > 0 { 1 } else if frac == 0 { 0 } else { -1 }
    }
}

// =============================================================================
// 4. EXACT OPNET + O(1) PORT POTENTIAL + BANDDESC + COLLAPSE MODES
// =============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sched { Fifo, Lifo, Outer, SeDpn }
impl Sched {
    fn name(&self) -> &'static str { match self { Sched::Fifo => "fifo", Sched::Lifo => "lifo", Sched::Outer => "outer", Sched::SeDpn => "se_dpn" } }
    fn from_str(s: &str) -> Self {
        match s { "fifo" => Sched::Fifo, "lifo" => Sched::Lifo, "outer" => Sched::Outer, "se_dpn" => Sched::SeDpn, _ => panic!("unknown sched {}", s) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CollapseMode { H7M0, H7P0R1, H8M0, H8P0R1, H8DualView }
impl CollapseMode {
    fn name(&self) -> &'static str {
        match self {
            CollapseMode::H7M0 => "H7_M0",
            CollapseMode::H7P0R1 => "H7_P0R1",
            CollapseMode::H8M0 => "H8_M0",
            CollapseMode::H8P0R1 => "H8_P0R1",
            CollapseMode::H8DualView => "H8_DualView",
        }
    }
    fn from_str(s: &str) -> Self {
        match s {
            "H7_M0" | "M0" => CollapseMode::H7M0,
            "H7_P0R1" | "P0_R1" | "P0R1" => CollapseMode::H7P0R1,
            "H8_M0" => CollapseMode::H8M0,
            "H8_P0R1" => CollapseMode::H8P0R1,
            "H8_DualView" | "H8_DV" | "DualView" => CollapseMode::H8DualView,
            _ => panic!("unknown mode {}", s),
        }
    }
    #[inline] fn is_h8(&self) -> bool { matches!(self, CollapseMode::H8M0 | CollapseMode::H8P0R1 | CollapseMode::H8DualView) }
    #[inline] fn use_p0r1(&self) -> bool { matches!(self, CollapseMode::H7P0R1 | CollapseMode::H8P0R1 | CollapseMode::H8DualView) }
    #[inline] fn is_dual_view(&self) -> bool { matches!(self, CollapseMode::H8DualView) }
}

type ScreenState = (Option<usize>, Vec<(usize, usize, u8)>);
fn screen_classify(p: &ScreenState, q: &ScreenState) -> u8 {
    if q.0.is_none() { return 0; } // passive
    if p.0 != q.0 { return 1; }    // distinct
    let lim = p.1.len().min(q.1.len());
    let mut k = 0;
    while k < lim && p.1[k] == q.1[k] { k += 1; }
    for &(_, b2, r2) in &q.1[k..] {
        let want_r = 1 - r2;
        if p.1[k..].iter().any(|&(_, b1, r1)| b1 == b2 && r1 == want_r) {
            return 3; // unresolved
        }
    }
    2 // no-pair
}
fn screen_move(x: &ScreenState, step: usize, mark: bool, other: Option<&ScreenState>, slot: u8) -> ScreenState {
    let mut birth = x.0;
    if mark && birth.is_none() { birth = Some(step); }
    let mut recs = x.1.clone();
    if let (Some(ob), Some(_)) = (other.and_then(|o| o.0), birth) {
        recs.push((step, ob, slot));
    }
    (birth, recs)
}

fn aux_pol(tag: u8) -> &'static [u8] {
    match tag { b'L' => b"+-", b'A' => b"-+", b'P' => b"--", b'N' => b"++", b'+' | b'-' => b"", b'H' => b"-", b'K' => b"+", _ => unreachable!() }
}
fn is_pos_principal(tag: u8) -> bool { matches!(tag, b'L' | b'P' | b'+' | b'H') }

struct OpNet {
    sched: Sched,
    mode: CollapseMode,
    d_max: i64,
    pot_ready: bool,
    todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, (u8, i32, i32, i32)>, // (tag, orig, wa_clamped, wa_raw)
    phi_nodes: Vec<[i64; 3]>,
    nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32, i32)>, // (dst, w_clamped, w_raw)
    words: Vec<Wire>,
    band_desc: Vec<(i64, i64)>, // parallel O(1) BandDesc = (R_ub, Delta)
    cat_memo: HashMap<(i32, i32), i32>,
    lift_memo: HashMap<i32, i32>,
    // PR #10 exact causal birth-slot screen differential oracle
    screen_states: HashMap<i32, ScreenState>,
    screen_counts: [u64; 4], // [passive, distinct, no-pair, unresolved]
    screen_violations: u64,
    unresolved_max_1q: u64,
    unresolved_ops: u64,
    // Telemetry
    pot_checks: u64,
    pot_violations: u64,
    max_r_live: i64,
    p0_collapses: u64,
    r1_collapses: u64,
    p0r1_collapses: u64,
    dv_cl_wins: u64,
    dv_raw_wins: u64,
    dv_switches: u64,
    dv_dovetail_rounds: u64,
    steps: usize,
    pn_steps: usize,
    comm_hits: usize,
    pn_hash: u64,
}

impl OpNet {
    fn new(tm: &Term, sched: Sched, mode: CollapseMode) -> Self {
        let d_max = lam_depth(tm, 0);
        let mut net = OpNet {
            sched, mode, d_max, pot_ready: false,
            todo: VecDeque::with_capacity(128),
            nodes: HashMap::with_capacity(256),
            phi_nodes: Vec::with_capacity(256),
            nid: 0,
            mate: HashMap::with_capacity(512),
            words: vec![Wire::Id, Wire::X],
            band_desc: vec![(0, 0), (2, -1)],
            cat_memo: HashMap::with_capacity(256),
            lift_memo: HashMap::with_capacity(128),
            screen_states: HashMap::with_capacity(128),
            screen_counts: [0; 4],
            screen_violations: 0,
            unresolved_max_1q: 0,
            unresolved_ops: 0,
            pot_checks: 0, pot_violations: 0, max_r_live: 0,
            p0_collapses: 0, r1_collapses: 0, p0r1_collapses: 0,
            dv_cl_wins: 0, dv_raw_wins: 0, dv_switches: 0, dv_dovetail_rounds: 0,
            steps: 0, pn_steps: 0, comm_hits: 0, pn_hash: 0xcbf29ce484222325,
        };
        net.compile(tm);
        let init_n_ids: Vec<i32> = net.nodes.iter().filter(|(_, &(t, _, _, _))| t == b'N').map(|(&id, _)| id).collect();
        for id in init_n_ids { net.screen_states.insert(id, (None, Vec::new())); }
        net.pot_ready = true;
        // Audit PotBandOK on every initial compiled wire!
        let edges: Vec<((i32, u8), (i32, u8), i32)> = net.mate.iter().map(|(&a, &(b, w, _))| (a, b, w)).collect();
        for (a, b, w) in edges {
            let pa = net.phi_of(a);
            let pb = net.phi_of(b);
            net.verify_pot_band(pa, pb, w);
        }
        net
    }

    #[inline] fn phi_of(&self, p: (i32, u8)) -> i64 {
        if p.0 < 0 { 0 } else { self.phi_nodes[p.0 as usize][p.1 as usize] }
    }
    #[inline] fn set_phi(&mut self, nid: i32, p0: i64, p1: i64, p2: i64) {
        self.phi_nodes[nid as usize] = [p0, p1, p2];
    }
    fn sync_band_desc(&mut self) {
        while self.band_desc.len() < self.words.len() {
            let idx = self.band_desc.len();
            let bd = match self.words[idx] {
                Wire::Id => (0, 0),
                Wire::X => (2, -1),
                Wire::Raise0(m) => (if m > 0 { 1 } else { 0 }, m as i64),
                Wire::Lift(u) => {
                    let (r, d) = self.band_of(u);
                    if r == 0 && d == 0 { (0, 0) } else { (r + 1, d) }
                }
                Wire::Cat(u, v) => {
                    let (r1, d1) = self.band_of(u);
                    let (r2, d2) = self.band_of(v);
                    (r1.max(r2 - d1), d1 + d2)
                }
            };
            self.band_desc.push(bd);
        }
    }
    #[inline] fn band_of(&self, k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if k > 0 { return self.band_desc[k as usize]; }
        let (r, d) = self.band_desc[(-k) as usize];
        (r + d, -d)
    }
    #[inline] fn verify_pot_band(&mut self, pa: i64, pb: i64, w: i32) {
        if (w.unsigned_abs() as usize) >= self.band_desc.len() { self.sync_band_desc(); }
        let (r, d) = self.band_of(w);
        self.pot_checks += 1;
        if r > self.max_r_live { self.max_r_live = r; }
        let ok = pa >= 0 && pa <= self.d_max && pb >= 0 && pb <= self.d_max && d == pb - pa && r <= pa + 1;
        if !ok { self.pot_violations += 1; }
    }
    #[inline] fn make(&mut self, w: Wire) -> i32 {
        self.sync_band_desc();
        let bd = match w {
            Wire::Id => (0, 0),
            Wire::X => (2, -1),
            Wire::Raise0(m) => (if m > 0 { 1 } else { 0 }, m as i64),
            Wire::Lift(u) => {
                let (r, d) = self.band_of(u);
                if r == 0 && d == 0 { (0, 0) } else { (r + 1, d) }
            }
            Wire::Cat(u, v) => {
                let (r1, d1) = self.band_of(u);
                let (r2, d2) = self.band_of(v);
                (r1.max(r2 - d1), d1 + d2)
            }
        };
        self.words.push(w);
        self.band_desc.push(bd);
        (self.words.len() - 1) as i32
    }
    #[inline] fn cat(&mut self, w: i32, v: i32) -> i32 {
        if w == 0 { return v; } if v == 0 { return w; } if w == -v { return 0; }
        if let Some(&id) = self.cat_memo.get(&(w, v)) { return id; }
        if let Some(&id) = self.cat_memo.get(&(-v, -w)) { return -id; }
        let id = self.make(Wire::Cat(w, v));
        self.cat_memo.insert((w, v), id);
        id
    }
    #[inline] fn lift_w(&mut self, w: i32) -> i32 {
        if w == 0 { return 0; }
        let aw = w.abs();
        let id = if let Some(&ex) = self.lift_memo.get(&aw) { ex } else {
            let nid = self.make(Wire::Lift(aw));
            self.lift_memo.insert(aw, nid);
            nid
        };
        if w > 0 { id } else { -id }
    }
    #[inline] fn shift(&mut self, k: u32) -> i32 { if k == 0 { 0 } else if k == 1 { -1 } else { self.make(Wire::Raise0(k)) } }
    #[inline] fn is_free_end(&self, p: (i32, u8)) -> bool {
        if p.0 < 0 { return false; }
        let tag = self.nodes[&p.0].0;
        (tag == b'A' && (p.1 == 0 || p.1 == 1)) || (tag == b'L' && p.1 == 2)
    }

    fn apply_p0_r1(&mut self, fe_a: bool, pa: i64, fe_b: bool, pb: i64, w: i32) -> i32 {
        if fe_a && pa == 0 {
            let w_new = self.shift(pb as u32);
            if w != w_new { self.p0_collapses += 1; self.p0r1_collapses += 1; }
            return w_new;
        }
        if fe_b && pb == 0 {
            let w_new = -self.shift(pa as u32);
            if w != w_new { self.p0_collapses += 1; self.p0r1_collapses += 1; }
            return w_new;
        }
        if fe_a {
            let (rw, dw) = self.band_of(w);
            if rw <= 1 {
                debug_assert!(dw >= 0);
                let w_new = self.shift(dw as u32);
                if w != w_new { self.r1_collapses += 1; self.p0r1_collapses += 1; }
                return w_new;
            }
        }
        if fe_b {
            let (rw, dw) = self.band_of(-w);
            if rw <= 1 {
                debug_assert!(dw >= 0);
                let w_new = -self.shift(dw as u32);
                if w != w_new { self.r1_collapses += 1; self.p0r1_collapses += 1; }
                return w_new;
            }
        }
        w
    }

    #[inline] fn new_node(&mut self, t: u8, o: Option<i32>, w: i32, w_raw: i32) -> i32 {
        let i = self.nid; self.nid += 1;
        let orig = match o { Some(v) => v, None => if t == b'P' || t == b'N' { i } else { -1 } };
        self.nodes.insert(i, (t, orig, w, w_raw));
        self.phi_nodes.push([0, 0, 0]);
        i
    }

    fn link_raw(&mut self, a: (i32, u8), b: (i32, u8), w: i32, w_raw: i32) {
        if a == b { return; }
        self.mate.insert(a, (b, w, w_raw));
        self.mate.insert(b, (a, -w, -w_raw));
        if a.1 == 0 && b.1 == 0 && a.0 >= 0 && b.0 >= 0 {
            let (mut i, mut j) = (a.0, b.0);
            if !is_pos_principal(self.nodes[&i].0) { std::mem::swap(&mut i, &mut j); }
            self.todo.push_back((i, j));
        }
    }

    fn link_with_mode(&mut self, a: (i32, u8), b: (i32, u8), mut w: i32, w_raw: i32) {
        if a == b { return; }
        if self.pot_ready {
            let pa = self.phi_of(a);
            let pb = self.phi_of(b);
            self.verify_pot_band(pa, pb, w);
            if self.mode.is_dual_view() {
                self.verify_pot_band(pa, pb, w_raw);
            }
            if w != 0 && self.mode.use_p0r1() {
                let fe_a = self.is_free_end(a);
                let fe_b = self.is_free_end(b);
                if fe_a || fe_b {
                    w = self.apply_p0_r1(fe_a, pa, fe_b, pb, w);
                    self.verify_pot_band(pa, pb, w);
                }
            }
        }
        self.link_raw(a, b, w, w_raw);
    }

    fn splice(&mut self, arcs: Vec<((i32, u8), (i32, u8), i32, i32)>, compile_mode: bool) {
        let dual = self.mode.is_dual_view();
        let mut adj: HashMap<(i32, u8), Vec<((i32, u8), i32, i32)>> = HashMap::with_capacity(arcs.len() * 2);
        let mut real_keys: Vec<(i32, u8)> = Vec::new();
        for (a, b, w, wr) in arcs {
            if !compile_mode && a.0 >= -1 && b.0 >= -1 {
                self.link_with_mode(a, b, w, wr);
                continue;
            }
            if !adj.contains_key(&a) && a.0 >= -1 { real_keys.push(a); }
            if !adj.contains_key(&b) && b.0 >= -1 { real_keys.push(b); }
            adj.entry(a).or_default().push((b, w, wr));
            adj.entry(b).or_default().push((a, -w, -wr));
        }
        for a in real_keys {
            if self.mate.contains_key(&a) { continue; }
            let mut prev = a;
            let (mut cur, mut w, mut wr) = adj[&a][0];
            while cur.0 < -1 {
                let nb = &adj[&cur];
                let (dest, v, vr) = if nb[0].0 == prev { nb[1] } else { nb[0] };
                prev = cur; cur = dest;
                w = self.cat(w, v);
                if dual { wr = self.cat(wr, vr); }
            }
            self.link_with_mode(a, cur, w, wr);
        }
    }

    /// Bit-exact Python `colors.Net.compile` insertion order + exact `phi_nodes` initialization!
    fn compile(&mut self, tm: &Term) {
        let mut arcs: Vec<((i32, u8), (i32, u8), i32, i32)> = Vec::new();
        let mut fresh = -2i32;
        fn go(
            net: &mut OpNet,
            t: &Term,
            depth: i64,
            arcs: &mut Vec<((i32, u8), (i32, u8), i32, i32)>,
            fresh: &mut i32,
        ) -> ((i32, u8), Vec<(u32, ((i32, u8), u32))>) {
            match t {
                Term::Var(u) => {
                    let f = *fresh; *fresh -= 1;
                    ((f, 0), vec![(*u, ((f, 0), 0))])
                }
                Term::Lam(b) => {
                    let (body, mut vs) = go(net, b, depth + 1, arcs, fresh);
                    let i = net.new_node(b'L', None, 0, 0);
                    net.set_phi(i, depth, depth + 1, depth + 1);
                    arcs.push(((i, 2), body, 0, 0));
                    let (port, k) = if let Some(pos) = vs.iter().position(|&(var, _)| var == 0) {
                        vs.remove(pos).1
                    } else {
                        let e = net.new_node(b'-', None, 0, 0);
                        net.set_phi(e, depth + 1, 0, 0);
                        ((e, 0), 0)
                    };
                    let sh = net.shift(k);
                    arcs.push(((i, 1), port, sh, sh));
                    let nvs = vs.into_iter().map(|(j, (p, h))| (j - 1, (p, h + 1))).collect();
                    ((i, 0), nvs)
                }
                Term::App(f, a) => {
                    let (fn_p, vf) = go(net, f, depth, arcs, fresh);
                    let (arg_p, va) = go(net, a, depth, arcs, fresh);
                    let i = net.new_node(b'A', None, 0, 0);
                    net.set_phi(i, depth, depth, depth);
                    arcs.push(((i, 0), fn_p, 0, 0));
                    arcs.push(((i, 1), arg_p, 0, 0));
                    // Preserve exact Python dict insertion order:
                    // first `vf` keys not in `va`, then `va` keys in `va` order!
                    let mut vs: Vec<(u32, ((i32, u8), u32))> = Vec::with_capacity(vf.len() + va.len());
                    for &(k, q) in &vf {
                        if !va.iter().any(|&(vk, _)| vk == k) { vs.push((k, q)); }
                    }
                    for &(j, (p, k)) in &va {
                        if let Some(&(_, (q, h))) = vf.iter().find(|&&(fk, _)| fk == j) {
                            let sj = net.shift(j);
                            let d = net.new_node(b'N', None, sj, sj);
                            net.set_phi(d, depth, depth, depth);
                            let sh = net.shift(h);
                            let sk = net.shift(k);
                            arcs.push(((d, 1), q, sh, sh));
                            arcs.push(((d, 2), p, sk, sk));
                            vs.push((j, ((d, 0), 0)));
                        } else {
                            vs.push((j, (p, k)));
                        }
                    }
                    ((i, 2), vs)
                }
            }
        }
        let (root, fv) = go(self, tm, 0, &mut arcs, &mut fresh);
        debug_assert!(fv.is_empty());
        let d = self.new_node(b'K', None, 0, 0);
        self.set_phi(d, 0, 0, 0);
        arcs.push(((-1, 0), (d, 1), 0, 0));
        arcs.push(((d, 0), root, 0, 0));
        self.splice(arcs, true);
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
                    let a = self.nodes[&i].0; let b = self.nodes[&j].0;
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
    name: String, family: u8, sched: String, mode: String, ast: usize, d_max: i64, r_live: i64,
    u: usize, pn: usize, comm: usize,
    w_h8: usize, w_table: usize, w_fg: usize, w_be: usize,
    ops_h8: u64, total_calls: u64, max_1q_ops: u64,
    p0_collapses: u64, r1_collapses: u64, p0r1_collapses: u64,
    dv_cl_wins: u64, dv_raw_wins: u64, dv_switches: u64, dv_dovetail_rounds: u64,
    pot_checks: u64, pot_violations: u64,
    screen_passive: u64, screen_distinct: u64, screen_nopair: u64, screen_unresolved: u64,
    unresolved_max_1q: u64, unresolved_ops: u64, screen_violations: u64,
    route_hits: u64, memo_hits: u64, conj_fusions: u64, conj_id_shortcuts: u64, fg_run_jumps: u64,
    max_canon_fgl: u64,
    aborted: bool, pn_hash: u64, wall_ms: f64, fitness: u64, term_db: String,
}

fn compute_fitness(r: &RunRes) -> u64 {
    let ops_u = (r.ops_h8 as f64) / (r.u.max(1) as f64);
    let base = (r.w_h8 as u64).saturating_mul(1000)
        .saturating_add((r.w_be as u64).saturating_mul(10))
        .saturating_add(r.max_1q_ops)
        .saturating_add((ops_u * 50.0) as u64);
    if r.aborted { base.saturating_add(5_000) } else { base }
}

fn eval_h8_mode(name: &str, family: u8, tm: &Term, sched: Sched, mode: CollapseMode, max_steps: usize, op_cap: u64, time_cap_ms: u128, keep_db: bool) -> RunRes {
    let t0 = Instant::now();
    let is_h8 = mode.is_h8();
    let dual = mode.is_dual_view();
    let mut eng_cl = H7Engine::new(op_cap, time_cap_ms, is_h8);
    let mut eng_raw = if dual { Some(H7Engine::new(op_cap, time_cap_ms, is_h8)) } else { None };
    let mut net = OpNet::new(tm, sched, mode);
    let mut prefer_raw = false;
    let mut max_1q_obs = 0u64;
    let mut any_aborted = false;

    while net.steps < max_steps && !any_aborted {
        if t0.elapsed().as_millis() > time_cap_ms { any_aborted = true; break; }
        let Some((i, j)) = net.pop_next_redex() else { break; };
        let (a, o, wa, wa_r) = net.nodes.remove(&i).unwrap();
        let (b, p, wb, wb_r) = net.nodes.remove(&j).unwrap();
        let sp = net.screen_states.remove(&i);
        let sq = net.screen_states.remove(&j);
        let phi_i = net.phi_nodes[i as usize];
        let phi_j = net.phi_nodes[j as usize];
        let (_, w, w_r) = net.mate.remove(&(i, 0)).unwrap();
        net.mate.remove(&(j, 0));

        let mut sgn: i8 = 0;
        let is_pn = a == b'P' && b == b'N';
        let is_la = a == b'L' && b == b'A';
        if is_pn {
            net.pn_steps += 1;
            let gw1 = net.cat(wa, w);
            let g_cl = net.cat(gw1, -wb);
            let qops: u64;
            if dual {
                let gw1_r = net.cat(wa_r, w_r);
                let g_rw = net.cat(gw1_r, -wb_r);
                let er = eng_raw.as_mut().unwrap();
                // 1. O(1) fg.canon == 0 check on BOTH views!
                if eng_cl.fg.canon(&net.words, g_cl).0 == 0 {
                    net.dv_cl_wins += 1; sgn = 0; qops = 1;
                } else if er.fg.canon(&net.words, g_rw).0 == 0 {
                    net.dv_raw_wins += 1; sgn = 0; qops = 1;
                } else {
                    let w_cl = eng_cl.max_widths().0;
                    let w_raw = er.max_widths().0;
                    let mut done = false;
                    let mut tot_q = 0u64;
                    // 2. Width-triggered sticky probing (prevents Class I from building huge W on P0_R1!)
                    if !prefer_raw && w_cl >= 8 && w_cl > w_raw + 2 {
                        if let Some((s, uo)) = er.eval_topsign_slice(&mut net.words, g_rw, 4096) {
                            tot_q += uo; sgn = s; done = true;
                            if er.max_widths().0 < w_cl { prefer_raw = true; net.dv_switches += 1; }
                            net.dv_raw_wins += 1;
                        } else { tot_q += 4096; }
                    } else if prefer_raw && w_raw >= 8 && w_raw > w_cl + 2 {
                        if let Some((s, uo)) = eng_cl.eval_topsign_slice(&mut net.words, g_cl, 4096) {
                            tot_q += uo; sgn = s; done = true;
                            if eng_cl.max_widths().0 < w_raw { prefer_raw = false; net.dv_switches += 1; }
                            net.dv_cl_wins += 1;
                        } else { tot_q += 4096; }
                    }
                    // 3. Lower-width-first geometric op-budget dovetailing!
                    if !done {
                        let gap_favors_raw = w_cl >= w_raw + 4;
                        let gap_favors_cl = w_raw >= w_cl + 4;
                        let first_is_raw = if gap_favors_raw { true } else if gap_favors_cl { false } else { prefer_raw };
                        let pri_w = if first_is_raw { w_raw } else { w_cl };
                        let mut sl = if (gap_favors_raw || gap_favors_cl) && pri_w < 16 { 4096u64 }
                                     else if pri_w < 8 { 256u64 } else { 128u64 };
                        for rnd in 0..16 {
                            let order = if first_is_raw { [true, false] } else { [false, true] };
                            for &use_raw in &order {
                                if eng_cl.aborted || er.aborted || eng_cl.total_calls + er.total_calls > op_cap {
                                    any_aborted = true; break;
                                }
                                if rnd > 0 || use_raw != first_is_raw { net.dv_dovetail_rounds += 1; }
                                let res = if use_raw {
                                    er.eval_topsign_slice(&mut net.words, g_rw, sl)
                                } else {
                                    eng_cl.eval_topsign_slice(&mut net.words, g_cl, sl)
                                };
                                if let Some((s, uo)) = res {
                                    tot_q += uo; sgn = s; done = true;
                                    if use_raw {
                                        net.dv_raw_wins += 1;
                                        if !prefer_raw && er.max_widths().0 + 2 < eng_cl.max_widths().0 {
                                            prefer_raw = true; net.dv_switches += 1;
                                        }
                                    } else {
                                        net.dv_cl_wins += 1;
                                        if prefer_raw && eng_cl.max_widths().0 + 2 < er.max_widths().0 {
                                            prefer_raw = false; net.dv_switches += 1;
                                        }
                                    }
                                    break;
                                } else {
                                    tot_q += sl;
                                }
                            }
                            if done || any_aborted { break; }
                            sl = sl.saturating_mul(3);
                        }
                        if !done && !any_aborted {
                            let (s, uo) = if first_is_raw {
                                let o0 = er.ops_h7; let s = er.eval_topsign_online(&mut net.words, g_rw); (s, er.ops_h7 - o0)
                            } else {
                                let o0 = eng_cl.ops_h7; let s = eng_cl.eval_topsign_online(&mut net.words, g_cl); (s, eng_cl.ops_h7 - o0)
                            };
                            tot_q += uo; sgn = s;
                        }
                    }
                    qops = tot_q;
                    if eng_cl.aborted || er.aborted || eng_cl.total_calls + er.total_calls > op_cap { any_aborted = true; }
                }
            } else {
                let o0 = eng_cl.ops_h7;
                sgn = eng_cl.eval_topsign_online(&mut net.words, g_cl);
                qops = eng_cl.ops_h7 - o0;
                if eng_cl.aborted { any_aborted = true; }
            }
            net.sync_band_desc();
            if any_aborted { break; }
            if qops > max_1q_obs { max_1q_obs = qops; }
            if o != p && sgn == 0 { panic!("[{} {} {}@st{}] oa!=ob ANN!", name, sched.name(), mode.name(), net.steps); }
            // PR #10 independent causal birth-slot screen differential check!
            if let (Some(ref st_p), Some(ref st_q)) = (&sp, &sq) {
                let stag = screen_classify(st_p, st_q);
                net.screen_counts[stag as usize] += 1;
                if stag == 3 {
                    net.unresolved_ops += qops;
                    if qops > net.unresolved_max_1q { net.unresolved_max_1q = qops; }
                }
                if (stag == 0 && sgn != 1) || (stag == 2 && sgn != 0) || (stag == 1 && sgn == 0) {
                    net.screen_violations += 1;
                    if is_h8 {
                        panic!("[{} {} {}@st{}] PR10 SCREEN VIOLATION: stag={} sgn={}!", name, sched.name(), mode.name(), net.steps, stag, sgn);
                    }
                }
            }
            net.pn_hash ^= (sgn + 2) as u64;
            net.pn_hash = net.pn_hash.wrapping_mul(0x100000001b3);
            if sgn != 0 { net.comm_hits += 1; }
        }

        let mut arcs = Vec::with_capacity(12);
        let aux = |x: i32, k: u8| (-x - 2, k);
        for &(x, t) in &[(i, a), (j, b)] {
            for k in 1..=(aux_pol(t).len() as u8) {
                if let Some(((y, h), v, vr)) = net.mate.remove(&(x, k)) {
                    net.mate.remove(&(y, h));
                    let dst = if y == i || y == j { aux(y, h) } else { (y, h) };
                    arcs.push((aux(x, k), dst, v, vr));
                }
            }
        }
        let l = [aux(i, 1), aux(i, 2)]; let r = [aux(j, 1), aux(j, 2)];
        if a == b'+' || b == b'-' {
            let (ends, t, end_phis) = if a == b'+' { (r, b, [phi_j[1], phi_j[2]]) } else { (l, a, [phi_i[1], phi_i[2]]) };
            for (idx, &pol) in aux_pol(t).iter().enumerate() {
                let nn = net.new_node(pol, None, 0, 0);
                net.set_phi(nn, end_phis[idx], 0, 0);
                arcs.push((ends[idx], (nn, 0), 0, 0));
            }
        } else if (a, b) == (b'L', b'A') || (a, b) == (b'H', b'K') || (is_pn && sgn == 0) {
            let v = if is_la { let lw = net.lift_w(w); net.cat(lw, 1) } else { w };
            let vr = if dual {
                if is_la { let lwr = net.lift_w(w_r); net.cat(lwr, 1) } else { w_r }
            } else { 0 };
            for t in 0..aux_pol(a).len() { arcs.push((l[t], r[t], v, vr)); }
        } else if (a, b) == (b'L', b'K') {
            let h = net.new_node(b'L', None, 0, 0);
            let x = net.new_node(b'H', None, 0, 0);
            let y = net.new_node(b'K', None, 0, 0);
            let p0 = phi_i[0];
            net.set_phi(h, p0, p0 + 1, p0 + 1);
            net.set_phi(x, p0 + 1, p0 + 1, 0);
            net.set_phi(y, p0 + 1, p0 + 1, 0);
            arcs.push(((h, 0), r[0], w, w_r));
            arcs.push((l[0], (x, 0), 0, 0)); arcs.push((l[1], (y, 0), 0, 0));
            arcs.push(((x, 1), (h, 1), 0, 0)); arcs.push(((y, 1), (h, 2), 0, 0));
        } else if a == b'H' {
            let h = net.new_node(b, Some(p), wb, wb_r);
            if let Some(st_q) = sq { net.screen_states.insert(h, st_q); }
            net.set_phi(h, phi_j[0], phi_j[1], phi_j[2]);
            arcs.push((l[0], (h, 0), w, w_r));
            for (k, &pol) in aux_pol(b).iter().enumerate() {
                let v = net.new_node(if pol == b'+' { b'H' } else { b'K' }, None, 0, 0);
                net.set_phi(v, phi_j[k + 1], phi_j[k + 1], 0);
                arcs.push(((v, 0), r[k], 0, 0));
                arcs.push(((h, (k + 1) as u8), (v, 1), 0, 0));
            }
        } else if (a, b) == (b'P', b'K') {
            let h = net.new_node(b'K', None, 0, 0);
            let g = net.new_node(b'K', None, 0, 0);
            let v = net.new_node(b'P', Some(o), wa, wa_r);
            if let Some(st_p) = sp { net.screen_states.insert(v, st_p); }
            net.set_phi(h, phi_i[1], phi_i[1], 0);
            net.set_phi(g, phi_i[2], phi_i[2], 0);
            net.set_phi(v, phi_i[0], phi_i[1], phi_i[2]);
            arcs.push((l[0], (h, 0), 0, 0)); arcs.push((l[1], (g, 0), 0, 0));
            arcs.push(((v, 0), r[0], w, w_r));
            arcs.push(((h, 1), (v, 1), 0, 0)); arcs.push(((g, 1), (v, 2), 0, 0));
        } else if is_pn {
            let u = net.cat(wb, -w); let v = net.cat(wa, w);
            let (ur, vr) = if dual { (net.cat(wb_r, -w_r), net.cat(wa_r, w_r)) } else { (0, 0) };
            let cs = [net.new_node(b'N', Some(p), u, ur), net.new_node(b'N', Some(p), u, ur)];
            let fs = [net.new_node(b'P', Some(o), v, vr), net.new_node(b'P', Some(o), v, vr)];
            if let (Some(ref st_p), Some(ref st_q)) = (&sp, &sq) {
                for k in 0..2 {
                    net.screen_states.insert(cs[k], screen_move(st_q, net.steps, false, Some(st_p), k as u8));
                    net.screen_states.insert(fs[k], screen_move(st_p, net.steps, false, Some(st_q), k as u8));
                }
            }
            for k in 0..2 {
                net.set_phi(cs[k], phi_i[0], phi_i[0], phi_i[0]);
                net.set_phi(fs[k], phi_j[0], phi_j[0], phi_j[0]);
                arcs.push((l[k], (cs[k], 0), 0, 0));
                arcs.push(((fs[k], 0), r[k], 0, 0));
            }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w, w_r)); } }
        } else if (a, b) == (b'P', b'A') {
            let v = net.cat(wa, w);
            let vr = if dual { net.cat(wa_r, w_r) } else { 0 };
            let cs = [net.new_node(b'A', None, 0, 0), net.new_node(b'A', None, 0, 0)];
            let fs = [net.new_node(b'N', Some(o), v, vr), net.new_node(b'P', Some(o), v, vr)];
            if let Some(ref st_p) = sp {
                let st_m = screen_move(st_p, net.steps, false, None, 0);
                net.screen_states.insert(fs[0], st_m.clone());
                net.screen_states.insert(fs[1], st_m);
            }
            for k in 0..2 {
                net.set_phi(cs[k], phi_j[0], phi_j[0], phi_j[0]);
                net.set_phi(fs[k], phi_j[0], phi_j[0], phi_j[0]);
                arcs.push((l[k], (cs[k], 0), w, w_r));
                arcs.push(((fs[k], 0), r[k], 0, 0));
            }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0, 0)); } }
        } else if (a, b) == (b'L', b'N') {
            let bw = net.cat(wb, -w); let lbw = net.lift_w(bw); let sh1 = net.shift(1); let v = net.cat(sh1, lbw);
            let vr = if dual {
                let bwr = net.cat(wb_r, -w_r); let lbwr = net.lift_w(bwr); net.cat(sh1, lbwr)
            } else { 0 };
            let cs = [net.new_node(b'L', None, 0, 0), net.new_node(b'L', None, 0, 0)];
            let fs = [net.new_node(b'P', Some(p), v, vr), net.new_node(b'N', Some(p), v, vr)];
            if let Some(ref st_q) = sq {
                let st_m = screen_move(st_q, net.steps, true, None, 0);
                net.screen_states.insert(fs[0], st_m.clone());
                net.screen_states.insert(fs[1], st_m);
            }
            let p0 = phi_i[0];
            for k in 0..2 {
                net.set_phi(cs[k], p0, p0 + 1, p0 + 1);
                net.set_phi(fs[k], p0 + 1, p0 + 1, p0 + 1);
                arcs.push(((cs[k], 0), r[k], w, w_r));
                arcs.push((l[k], (fs[k], 0), 0, 0));
                for t in 0..2 { arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0, 0)); }
            }
        }
        net.splice(arcs, false);
        net.steps += 1;
    }

    assert_eq!(net.pot_violations, 0, "PotBandOK violation detected on {}!", name);
    let (w1, wt1, wfg1, wbe1) = eng_cl.max_widths();
    let (w2, wt2, wfg2, wbe2) = eng_raw.as_ref().map(|e| e.max_widths()).unwrap_or((0, 0, 0, 0));
    let w_table = wt1.max(wt2);
    let w_fg = wfg1.max(wfg2);
    let w_be = wbe1.max(wbe2);
    let w_h8 = w1.max(w2);
    let ops_h8 = eng_cl.ops_h7 + eng_raw.as_ref().map(|e| e.ops_h7).unwrap_or(0);
    let total_calls = eng_cl.total_calls + eng_raw.as_ref().map(|e| e.total_calls).unwrap_or(0);
    let route_hits = eng_cl.band_route_hits + eng_raw.as_ref().map(|e| e.band_route_hits).unwrap_or(0);
    let memo_hits = eng_cl.band_memo_hits + eng_raw.as_ref().map(|e| e.band_memo_hits).unwrap_or(0);
    let conj_fusions = eng_cl.h8_conj_fusions + eng_raw.as_ref().map(|e| e.h8_conj_fusions).unwrap_or(0);
    let conj_id_shortcuts = eng_cl.h8_conj_id_shortcuts + eng_raw.as_ref().map(|e| e.h8_conj_id_shortcuts).unwrap_or(0);
    let fg_run_jumps = eng_cl.h8_fg_run_jumps + eng_raw.as_ref().map(|e| e.h8_fg_run_jumps).unwrap_or(0);
    let max_canon_fgl = eng_cl.max_canon_fgl.max(eng_raw.as_ref().map(|e| e.max_canon_fgl).unwrap_or(0));

    let mut r = RunRes {
        name: name.to_string(), family, sched: sched.name().into(), mode: mode.name().into(),
        ast: ast_size(tm), d_max: net.d_max, r_live: net.max_r_live,
        u: net.steps, pn: net.pn_steps, comm: net.comm_hits,
        w_h8, w_table, w_fg, w_be,
        ops_h8, total_calls, max_1q_ops: max_1q_obs,
        p0_collapses: net.p0_collapses, r1_collapses: net.r1_collapses, p0r1_collapses: net.p0r1_collapses,
        dv_cl_wins: net.dv_cl_wins, dv_raw_wins: net.dv_raw_wins, dv_switches: net.dv_switches, dv_dovetail_rounds: net.dv_dovetail_rounds,
        pot_checks: net.pot_checks, pot_violations: net.pot_violations,
        screen_passive: net.screen_counts[0], screen_distinct: net.screen_counts[1],
        screen_nopair: net.screen_counts[2], screen_unresolved: net.screen_counts[3],
        unresolved_max_1q: net.unresolved_max_1q, unresolved_ops: net.unresolved_ops, screen_violations: net.screen_violations,
        route_hits, memo_hits, conj_fusions, conj_id_shortcuts, fg_run_jumps, max_canon_fgl,
        aborted: any_aborted, pn_hash: net.pn_hash,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
        fitness: 0,
        term_db: if keep_db { term_to_py_string(tm) } else { String::new() },
    };
    r.fitness = compute_fitness(&r);
    r
}

fn json_esc(s: &str) -> String { s.replace('\\', "\\\\").replace('"', "\\\"") }
fn res_to_json(r: &RunRes) -> String {
    let ops_u = (r.ops_h8 as f64) / (r.u.max(1) as f64);
    format!(
        "{{\"name\":\"{}\",\"family\":{},\"sched\":\"{}\",\"mode\":\"{}\",\"ast\":{},\"d_max\":{},\"R_live\":{},\"u\":{},\"pn\":{},\"comm\":{},\"W_h8\":{},\"W_table\":{},\"W_fg\":{},\"W_be\":{},\"ops_h8\":{},\"total_calls\":{},\"ops_per_u\":{:.2},\"max_1q_ops\":{},\"p0_collapses\":{},\"r1_collapses\":{},\"p0r1_collapses\":{},\"dv_cl_wins\":{},\"dv_raw_wins\":{},\"dv_switches\":{},\"dv_dovetail_rounds\":{},\"pot_checks\":{},\"pot_violations\":{},\"screen_passive\":{},\"screen_distinct\":{},\"screen_nopair\":{},\"screen_unresolved\":{},\"unresolved_max_1q\":{},\"unresolved_ops\":{},\"screen_violations\":{},\"route_hits\":{},\"memo_hits\":{},\"conj_fusions\":{},\"conj_id_shortcuts\":{},\"fg_run_jumps\":{},\"max_canon_fgl\":{},\"aborted\":{},\"pn_hash\":\"{:016x}\",\"wall_ms\":{:.2},\"fitness\":{},\"term_db\":\"{}\"}}",
        json_esc(&r.name), r.family, r.sched, r.mode, r.ast, r.d_max, r.r_live,
        r.u, r.pn, r.comm, r.w_h8, r.w_table, r.w_fg, r.w_be,
        r.ops_h8, r.total_calls, ops_u, r.max_1q_ops,
        r.p0_collapses, r.r1_collapses, r.p0r1_collapses,
        r.dv_cl_wins, r.dv_raw_wins, r.dv_switches, r.dv_dovetail_rounds,
        r.pot_checks, r.pot_violations,
        r.screen_passive, r.screen_distinct, r.screen_nopair, r.screen_unresolved,
        r.unresolved_max_1q, r.unresolved_ops, r.screen_violations,
        r.route_hits, r.memo_hits, r.conj_fusions, r.conj_id_shortcuts, r.fg_run_jumps, r.max_canon_fgl,
        r.aborted, r.pn_hash, r.wall_ms, r.fitness, json_esc(&r.term_db)
    )
}

// =============================================================================
// 5. BENCHMARK HARNESS (`bench` SUBCOMMAND: PHASE 2 HEAD-TO-HEAD A/B & LADDERS)
// =============================================================================

struct BenchSpec { name: String, sched: Sched, max_steps: usize, op_cap: u64, term: Term }

/// Minimal line-oriented bench spec loader: each line is `name\tsched\tmax_steps\top_cap\tterm_db`
fn load_bench_tsv(path: &str) -> Vec<BenchSpec> {
    let txt = fs::read_to_string(path).expect("read bench tsv");
    let mut out = Vec::new();
    for line in txt.lines() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') { continue; }
        let parts: Vec<&str> = l.split('\t').collect();
        assert_eq!(parts.len(), 5, "expected 5 tab-separated fields: {}", l);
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
    let modes = [
        CollapseMode::H7M0, CollapseMode::H7P0R1,
        CollapseMode::H8M0, CollapseMode::H8P0R1, CollapseMode::H8DualView,
    ];
    let mut tasks: Vec<(usize, usize)> = Vec::new();
    for si in 0..specs.len() {
        for mi in 0..modes.len() { tasks.push((si, mi)); }
    }
    let n_threads = 12usize.min(tasks.len().max(1));
    let chunk_sz = (tasks.len() + n_threads - 1) / n_threads;
    let mut results_flat: Vec<(usize, usize, RunRes)> = Vec::with_capacity(tasks.len());
    thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in tasks.chunks(chunk_sz) {
            let sp = &specs;
            let h = thread::Builder::new().stack_size(32 * 1024 * 1024).spawn_scoped(s, move || {
                let mut local = Vec::with_capacity(chunk.len());
                for &(si, mi) in chunk {
                    let spec = &sp[si];
                    let r = eval_h8_mode(&spec.name, 0, &spec.term, spec.sched, modes[mi], spec.max_steps, spec.op_cap, 5_000, false);
                    local.push((si, mi, r));
                }
                local
            }).expect("spawn bench worker");
            handles.push(h);
        }
        for h in handles { results_flat.extend(h.join().expect("join bench worker")); }
    });
    results_flat.sort_by_key(|&(si, mi, _)| (si, mi));

    let mut hash_mismatches = 0usize;
    let mut tot_pot_checks = 0u64;
    let mut tot_pot_viol = 0u64;
    let mut tot_screen_viol_h8 = 0u64;
    let file = File::create(out_json).expect("create bench out json");
    let mut w = BufWriter::new(file);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"wall_s\": {:.3},", t0.elapsed().as_secs_f64()).unwrap();
    writeln!(w, "  \"benchmarks\": [").unwrap();
    for si in 0..specs.len() {
        let slice = &results_flat[(si * modes.len())..((si + 1) * modes.len())];
        // Cross-mode PN hash check (when both runs completed exact same step count & neither aborted!)
        let mut ref_h: Option<(usize, u64)> = None;
        for (_, mi, r) in slice {
            tot_pot_checks += r.pot_checks;
            tot_pot_viol += r.pot_violations;
            if modes[*mi].is_h8() { tot_screen_viol_h8 += r.screen_violations; }
            if !r.aborted {
                if let Some((ru, rh)) = ref_h {
                    if r.u == ru && r.pn_hash != rh { hash_mismatches += 1; }
                } else { ref_h = Some((r.u, r.pn_hash)); }
            }
        }
        let comma = if si + 1 < specs.len() { "," } else { "" };
        writeln!(w, "    {{\"name\":\"{}\",\"sched\":\"{}\",\"d_max\":{},\"modes\":{{",
                 json_esc(&specs[si].name), specs[si].sched.name(), lam_depth(&specs[si].term, 0)).unwrap();
        for (mi, (_, _, r)) in slice.iter().enumerate() {
            let mc = if mi + 1 < modes.len() { "," } else { "" };
            writeln!(w, "      \"{}\": {}{}", modes[mi].name(), res_to_json(r), mc).unwrap();
        }
        writeln!(w, "    }}}}{}", comma).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"total_pot_checks\": {}, \"total_pot_violations\": {}, \"total_screen_violations_h8\": {}, \"cross_mode_hash_mismatches\": {}",
             tot_pot_checks, tot_pot_viol, tot_screen_viol_h8, hash_mismatches).unwrap();
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
    println!("[Bench DONE] {} benchmarks x {} modes in {:.2}s | pot_checks={} (viol={}) | screen_viol_h8={} | cross_mode_hash_mm={}",
             specs.len(), modes.len(), t0.elapsed().as_secs_f64(), tot_pot_checks, tot_pot_viol, tot_screen_viol_h8, hash_mismatches);
    assert_eq!(tot_pot_viol, 0);
    assert_eq!(tot_screen_viol_h8, 0);
    assert_eq!(hash_mismatches, 0);
}

// =============================================================================
// 6. MASSIVE 30,000-TERM ANTI-H8 ADVERSARIAL EVOLUTIONARY COUNTER-SIEGE (16 FAMILIES!)
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Genome14 { family: u8, k: u8, s: u8, n_conj: u8, aux1: u8, gkind: u8, trig: u8, wrap: u8 }

fn build_genome14(g: &Genome14, sched_tag: &str) -> (String, Term) {
    let base = match g.family % 14 {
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
        _ => fam14_multislot_crossseam_selfapp(g.k.clamp(2, 6) as u32, g.s.clamp(1, 4) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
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

fn rand_genome14(rng: &mut XorShift64) -> Genome14 {
    // Emphasize Weapon 15 (Fam 13: MultiSlot_CrossSeam_SelfApp) + Anti-P0R1/H7 (Fam 10..12) + all 69G3 families (Fam 0..9)!
    let r = rng.gen(10);
    let family = if r < 2 { 13u8 } else if r < 4 { (10 + rng.gen(3)) as u8 } else { rng.gen(14) as u8 };
    Genome14 {
        family,
        k: (2 + rng.gen(7)) as u8, s: (1 + rng.gen(6)) as u8,
        n_conj: rng.gen(4) as u8, aux1: rng.gen(4) as u8,
        gkind: rng.gen(6) as u8, trig: rng.gen(5) as u8, wrap: rng.gen(6) as u8,
    }
}

fn mutate_genome14(rng: &mut XorShift64, g: &Genome14) -> Genome14 {
    let mut ng = g.clone();
    let flips = 1 + rng.gen(2);
    for _ in 0..flips {
        match rng.gen(8) {
            0 => ng.family = rng.gen(14) as u8,
            1 => ng.k = (2 + rng.gen(7)) as u8,
            2 => ng.s = (1 + rng.gen(6)) as u8,
            3 => ng.n_conj = rng.gen(4) as u8,
            4 => ng.aux1 = rng.gen(4) as u8,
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
    max_w_h8: usize,
    max_w_table: usize,
    max_w_fg: usize,
    max_w_be: usize,
    max_1q_ops: u64,
    max_unresolved_1q: u64,
    max_ops_per_u: f64,
    w_ge_36: usize,
    w_ge_40: usize,
    q1_ge_2000: usize,
    aborted: usize,
    tot_pot_checks: u64,
    tot_pot_viol: u64,
    tot_screen_viol: u64,
    tot_screen_counts: [u64; 4],
    tot_p0_collapses: u64,
    tot_r1_collapses: u64,
    tot_dv_switches: u64,
    fam_counts: [usize; 16],
    fam_max_w: [usize; 16],
    fam_max_wt: [usize; 16],
    fam_max_be: [usize; 16],
    fam_max_q1: [u64; 16],
    fam_w40: [usize; 16],
    fam_aborted: [usize; 16],
    top_champions: Vec<RunRes>,
    breaches: Vec<RunRes>,
}

fn run_campaign(
    label: &str,
    scheds: &[Sched],
    mode: CollapseMode,
    n_target: usize,
    n_pure_rnd_dmax: usize,
    max_steps: usize,
    op_cap: u64,
    seed: u64,
    global_seen_asts: &mut HashSet<String>,
) -> CampaignSummary {
    let t0 = Instant::now();
    let mut rng = XorShift64::new(seed);
    let mut elite_genomes: Vec<(Genome14, u64)> = Vec::new();
    let mut elite_asts: Vec<(Term, u64)> = Vec::new();
    let mut top_champions: Vec<RunRes> = Vec::new();
    let mut breaches: Vec<RunRes> = Vec::new();

    let mut fam_counts = [0usize; 16];
    let mut fam_max_w = [0usize; 16];
    let mut fam_max_wt = [0usize; 16];
    let mut fam_max_be = [0usize; 16];
    let mut fam_max_q1 = [0u64; 16];
    let mut fam_w40 = [0usize; 16];
    let mut fam_aborted = [0usize; 16];

    let mut max_w_h8 = 0usize;
    let mut max_w_table = 0usize;
    let mut max_w_fg = 0usize;
    let mut max_w_be = 0usize;
    let mut max_1q_ops = 0u64;
    let mut max_unresolved_1q = 0u64;
    let mut max_ops_per_u = 0.0f64;
    let mut w_ge_36 = 0usize;
    let mut w_ge_40 = 0usize;
    let mut q1_ge_2000 = 0usize;
    let mut aborted = 0usize;
    let mut tot_pot_checks = 0u64;
    let mut tot_pot_viol = 0u64;
    let mut tot_screen_viol = 0u64;
    let mut tot_screen_counts = [0u64; 4];
    let mut tot_p0_collapses = 0u64;
    let mut tot_r1_collapses = 0u64;
    let mut tot_dv_switches = 0u64;

    let n_evo = n_target.saturating_sub(n_pure_rnd_dmax);
    let batch_size = 96usize;
    let n_threads = 12usize;
    let mut done_evo = 0usize;
    let mut done_rnd = 0usize;
    let mut crossover_seq = 0usize;

    println!("[Campaign {} | mode={}] Launching {} evo (15 weapons incl. W14+W15) + {} random d_max=2..14 = {} unique closed-UTLCs...",
             label, mode.name(), n_evo, n_pure_rnd_dmax, n_target);

    while done_evo + done_rnd < n_target {
        let mut batch: Vec<(String, u8, Sched, Term, Option<Genome14>)> = Vec::with_capacity(batch_size);
        let mut attempts = 0usize;
        while batch.len() < batch_size && (done_evo + done_rnd + batch.len()) < n_target && attempts < batch_size * 40 {
            attempts += 1;
            let remaining_evo = n_evo.saturating_sub(done_evo + batch.iter().filter(|x| x.1 < 15).count());
            let sc = scheds[(done_evo + done_rnd + batch.len()) % scheds.len()];

            if remaining_evo > 0 {
                // Weapon 14 (`Fam 14`: FreeCrossover_EvoMutator) runs ~28% of evolutionary evaluations once elite_asts is populated!
                let use_w14 = !elite_asts.is_empty() && done_evo >= 200 && rng.gen(7) < 2;
                if use_w14 {
                    let i1 = rng.gen(elite_asts.len());
                    let p2 = if elite_asts.len() >= 2 && rng.gen(3) != 0 { Some(&elite_asts[rng.gen(elite_asts.len())].0) } else { None };
                    if let Some(tm) = weapon14_crossover_or_mutate(&mut rng, &elite_asts[i1].0, p2) {
                        let s = term_to_py_string(&tm);
                        if global_seen_asts.insert(s) {
                            crossover_seq += 1;
                            let nm = format!("w14_xover_{}_{}", sc.name(), crossover_seq);
                            batch.push((nm, 14, sc, tm, None));
                        }
                    }
                } else {
                    let g = if done_evo < 400 || elite_genomes.is_empty() || rng.gen(4) == 0 {
                        rand_genome14(&mut rng)
                    } else {
                        let idx = rng.gen(elite_genomes.len());
                        mutate_genome14(&mut rng, &elite_genomes[idx].0)
                    };
                    let (nm, tm) = build_genome14(&g, sc.name());
                    let s = term_to_py_string(&tm);
                    if global_seen_asts.insert(s) {
                        batch.push((nm, g.family % 14, sc, tm, Some(g)));
                    }
                }
            } else {
                // Pure Random Closed UTLC with controlled `d_max = 2..14` (`Fam 15`)!
                let target_d = (2 + (rng.gen(13))) as u32;
                let with_atoms = rng.gen(2) == 0;
                let tm = gen_random_closed_dmax(&mut rng, target_d, with_atoms);
                let s = term_to_py_string(&tm);
                if global_seen_asts.insert(s) {
                    let idx = done_rnd + batch.iter().filter(|x| x.1 == 15).count() + 1;
                    let nm = format!("rnd_d{}_{}_{}", lam_depth(&tm, 0), sc.name(), idx);
                    batch.push((nm, 15, sc, tm, None));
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
                        let r = eval_h8_mode(nm, *fam, tm, *sc, mode, max_steps, op_cap, 550, false);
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
            if fam < 15 { done_evo += 1; } else { done_rnd += 1; }
            let f = (fam as usize).min(15);
            fam_counts[f] += 1;
            if r.w_h8 > fam_max_w[f] { fam_max_w[f] = r.w_h8; }
            if r.w_table > fam_max_wt[f] { fam_max_wt[f] = r.w_table; }
            if r.w_be > fam_max_be[f] { fam_max_be[f] = r.w_be; }
            if r.max_1q_ops > fam_max_q1[f] { fam_max_q1[f] = r.max_1q_ops; }
            if r.w_h8 >= 36 { w_ge_36 += 1; }
            if r.w_h8 >= 40 { fam_w40[f] += 1; w_ge_40 += 1; }
            if r.max_1q_ops >= 2000 { q1_ge_2000 += 1; }
            if r.aborted { fam_aborted[f] += 1; aborted += 1; }

            if r.w_h8 > max_w_h8 { max_w_h8 = r.w_h8; }
            if r.w_table > max_w_table { max_w_table = r.w_table; }
            if r.w_fg > max_w_fg { max_w_fg = r.w_fg; }
            if r.w_be > max_w_be { max_w_be = r.w_be; }
            if r.max_1q_ops > max_1q_ops { max_1q_ops = r.max_1q_ops; }
            if r.unresolved_max_1q > max_unresolved_1q { max_unresolved_1q = r.unresolved_max_1q; }
            let ou = (r.ops_h8 as f64) / (r.u.max(1) as f64);
            if ou > max_ops_per_u { max_ops_per_u = ou; }

            tot_pot_checks += r.pot_checks;
            tot_pot_viol += r.pot_violations;
            tot_screen_viol += r.screen_violations;
            tot_screen_counts[0] += r.screen_passive;
            tot_screen_counts[1] += r.screen_distinct;
            tot_screen_counts[2] += r.screen_nopair;
            tot_screen_counts[3] += r.screen_unresolved;
            tot_p0_collapses += r.p0_collapses;
            tot_r1_collapses += r.r1_collapses;
            tot_dv_switches += r.dv_switches;

            if let Some(g) = g_opt {
                if elite_genomes.len() < 40 || r.fitness >= elite_genomes.last().unwrap().1 {
                    elite_genomes.push((g.clone(), r.fitness));
                    elite_genomes.sort_by(|a, b| b.1.cmp(&a.1));
                    elite_genomes.truncate(40);
                }
            }
            if fam < 15 && (elite_asts.len() < 48 || r.fitness >= elite_asts.last().unwrap().1) {
                elite_asts.push((tm.clone(), r.fitness));
                elite_asts.sort_by(|a, b| b.1.cmp(&a.1));
                elite_asts.truncate(48);
            }
            let is_breach = r.w_h8 >= 40 || r.aborted;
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
            println!("  [{} {:5}/{}] {:.1}s | max_W8={} (Wt={},Wfg={},Wbe={}) | max_1q={} (unr={}) | ops/u={:.1} | W>=40:{} | ab:{} | dv_sw={} | sv={} | pv={}",
                     label, tot_done, n_target, t0.elapsed().as_secs_f64(),
                     max_w_h8, max_w_table, max_w_fg, max_w_be, max_1q_ops, max_unresolved_1q, max_ops_per_u,
                     w_ge_40, aborted, tot_dv_switches, tot_screen_viol, tot_pot_viol);
        }
    }

    breaches.sort_by(|a, b| b.fitness.cmp(&a.fitness));
    CampaignSummary {
        label: label.to_string(), evaluated: done_evo + done_rnd, wall_s: t0.elapsed().as_secs_f64(),
        max_w_h8, max_w_table, max_w_fg, max_w_be, max_1q_ops, max_unresolved_1q, max_ops_per_u,
        w_ge_36, w_ge_40, q1_ge_2000, aborted, tot_pot_checks, tot_pot_viol, tot_screen_viol, tot_screen_counts,
        tot_p0_collapses, tot_r1_collapses, tot_dv_switches,
        fam_counts, fam_max_w, fam_max_wt, fam_max_be, fam_max_q1, fam_w40, fam_aborted,
        top_champions, breaches,
    }
}

fn write_campaign_json(w: &mut BufWriter<File>, c: &CampaignSummary, trailing_comma: bool) {
    writeln!(w, "    \"{}\": {{", c.label).unwrap();
    writeln!(w, "      \"evaluated\": {}, \"wall_s\": {:.3},", c.evaluated, c.wall_s).unwrap();
    writeln!(w, "      \"max_W_h8\": {}, \"max_W_table\": {}, \"max_W_fg\": {}, \"max_W_be\": {},", c.max_w_h8, c.max_w_table, c.max_w_fg, c.max_w_be).unwrap();
    writeln!(w, "      \"max_1q_ops\": {}, \"max_unresolved_1q\": {}, \"max_ops_per_u\": {:.2},", c.max_1q_ops, c.max_unresolved_1q, c.max_ops_per_u).unwrap();
    writeln!(w, "      \"w_ge_36\": {}, \"w_ge_40\": {}, \"q1_ge_2000\": {}, \"aborted\": {},", c.w_ge_36, c.w_ge_40, c.q1_ge_2000, c.aborted).unwrap();
    writeln!(w, "      \"pot_checks\": {}, \"pot_violations\": {}, \"screen_violations\": {},", c.tot_pot_checks, c.tot_pot_viol, c.tot_screen_viol).unwrap();
    writeln!(w, "      \"screen_counts\": {{\"passive\":{},\"distinct\":{},\"no-pair\":{},\"unresolved\":{}}},",
             c.tot_screen_counts[0], c.tot_screen_counts[1], c.tot_screen_counts[2], c.tot_screen_counts[3]).unwrap();
    writeln!(w, "      \"p0_collapses\": {}, \"r1_collapses\": {}, \"p0r1_collapses\": {}, \"dv_switches\": {},",
             c.tot_p0_collapses, c.tot_r1_collapses, c.tot_p0_collapses + c.tot_r1_collapses, c.tot_dv_switches).unwrap();
    writeln!(w, "      \"family_summary\": [").unwrap();
    for f in 0..=15 {
        let cm = if f < 15 { "," } else { "" };
        writeln!(w, "        {{\"family\":{},\"count\":{},\"max_W_h8\":{},\"max_W_table\":{},\"max_W_be\":{},\"max_1q_ops\":{},\"w_ge_40\":{},\"aborted\":{}}}{}",
                 f, c.fam_counts[f], c.fam_max_w[f], c.fam_max_wt[f], c.fam_max_be[f], c.fam_max_q1[f], c.fam_w40[f], c.fam_aborted[f], cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"top_champions\": [").unwrap();
    for (i, r) in c.top_champions.iter().enumerate() {
        let cm = if i + 1 < c.top_champions.len() { "," } else { "" };
        writeln!(w, "        {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "      ],").unwrap();
    writeln!(w, "      \"breaches_w40_or_ab\": [").unwrap();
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
    let mode = CollapseMode::from_str(mode_str);
    let max_steps = 1_000usize;
    let op_cap = 500_000u64;
    let mut global_seen: HashSet<String> = HashSet::with_capacity(n_sedpn + n_fifo + n_xsched + 2048);

    // Campaign 1: 12,000 Dedicated `se_dpn`
    let c_sedpn = run_campaign("se_dpn_12k", &[Sched::SeDpn], mode, n_sedpn, 0, max_steps, op_cap, 0x71A1_5ED0_CAFE_0001, &mut global_seen);
    // Campaign 2: 12,000 Dedicated `FIFO`
    let c_fifo = run_campaign("fifo_12k", &[Sched::Fifo], mode, n_fifo, 0, max_steps, op_cap, 0x71A1_F1F0_BEEF_0002, &mut global_seen);
    // Campaign 3: 6,000 Cross-Schedule (`2,000 LIFO` + `2,000 Outermost` + `2,000 Pure Random d_max=2..14`)
    let n_lifo = n_xsched / 3;
    let n_outer = n_xsched / 3;
    let n_rnd = n_xsched.saturating_sub(n_lifo + n_outer);
    let c_lifo = run_campaign("xsched_lifo", &[Sched::Lifo], mode, n_lifo, 0, max_steps, op_cap, 0x71A1_11F0_DEAD_0003, &mut global_seen);
    let c_outer = run_campaign("xsched_outer", &[Sched::Outer], mode, n_outer, 0, max_steps, op_cap, 0x71A1_007E_C0DE_0004, &mut global_seen);
    let c_rnd = run_campaign("xsched_random_d2_14", &[Sched::SeDpn, Sched::Fifo, Sched::Lifo, Sched::Outer], mode, n_rnd, n_rnd, max_steps, op_cap, 0x71A1_BA5E_D00D_0005, &mut global_seen);

    let all_camps = [&c_sedpn, &c_fifo, &c_lifo, &c_outer, &c_rnd];
    let total_eval: usize = all_camps.iter().map(|c| c.evaluated).sum();
    let total_pot_checks: u64 = all_camps.iter().map(|c| c.tot_pot_checks).sum();
    let total_pot_viol: u64 = all_camps.iter().map(|c| c.tot_pot_viol).sum();
    let total_screen_viol: u64 = all_camps.iter().map(|c| c.tot_screen_viol).sum();
    let total_wall = t_all.elapsed().as_secs_f64();

    let mut global_top: Vec<RunRes> = Vec::new();
    let mut sedpn_fifo_top: Vec<RunRes> = Vec::new();
    for c in &all_camps { global_top.extend(c.top_champions.iter().cloned()); }
    for c in [&c_sedpn, &c_fifo] { sedpn_fifo_top.extend(c.top_champions.iter().cloned()); }
    global_top.sort_by(|a, b| b.fitness.cmp(&a.fitness));
    global_top.truncate(15);
    sedpn_fifo_top.sort_by(|a, b| b.fitness.cmp(&a.fitness));
    sedpn_fifo_top.truncate(15);

    println!("\n=== [Track 71A1 30K Anti-H8 Counter-Siege COMPLETE] total_unique={} | mode={} | wall={:.2}s | pot_checks={} (viol={}) | screen_viol={} ===",
             total_eval, mode.name(), total_wall, total_pot_checks, total_pot_viol, total_screen_viol);
    for c in &all_camps {
        println!("  {:20}: n={:5} max_W8={:3}(Wt={:3},Wfg={:2},Wbe={:2}) max_1q={:6}(unr={:6}) ops/u={:6.1} W>=40:{:4} ab:{:3} dv_sw={:6} ({:.1}s)",
                 c.label, c.evaluated, c.max_w_h8, c.max_w_table, c.max_w_fg, c.max_w_be,
                 c.max_1q_ops, c.max_unresolved_1q, c.max_ops_per_u, c.w_ge_40, c.aborted, c.tot_dv_switches, c.wall_s);
    }

    let file = File::create(out_json).expect("create siege json");
    let mut w = BufWriter::new(file);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"track\": \"71A1\",").unwrap();
    writeln!(w, "  \"mode\": \"{}\",", mode.name()).unwrap();
    writeln!(w, "  \"max_steps\": {}, \"op_cap\": {},", max_steps, op_cap).unwrap();
    writeln!(w, "  \"total_unique_terms\": {}, \"wall_s\": {:.3},", total_eval, total_wall).unwrap();
    writeln!(w, "  \"total_pot_checks\": {}, \"total_pot_violations\": {}, \"total_screen_violations\": {},", total_pot_checks, total_pot_viol, total_screen_viol).unwrap();
    writeln!(w, "  \"campaigns\": {{").unwrap();
    for (idx, c) in all_camps.iter().enumerate() {
        write_campaign_json(&mut w, c, idx + 1 < all_camps.len());
    }
    writeln!(w, "  }},").unwrap();
    writeln!(w, "  \"top15_sedpn_fifo_champions\": [").unwrap();
    for (i, r) in sedpn_fifo_top.iter().enumerate() {
        let cm = if i + 1 < sedpn_fifo_top.len() { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"top15_global_champions\": [").unwrap();
    for (i, r) in global_top.iter().enumerate() {
        let cm = if i + 1 < global_top.len() { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), cm).unwrap();
    }
    writeln!(w, "  ]").unwrap();
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
    println!("Saved: {}", out_json);
    assert_eq!(total_pot_viol, 0);
    assert_eq!(total_screen_viol, 0);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage:");
        eprintln!("  highway8_siege bench <in.tsv> <out.json>");
        eprintln!("  highway8_siege siege <mode> <out.json> [n_sedpn=12000] [n_fifo=12000] [n_xsched=6000]");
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
