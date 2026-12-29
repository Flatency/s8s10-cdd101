//! Sprint 69 — Track 69B4 (`Dedicated Siege on se_dpn + Mode 2 & Highway #5 PieceSLP`)
//! Phase 1 Compiled Rust (`-C opt-level=3`) Adversarial Red-Team Siege Engine Targeting `se_dpn + Mode 2`!
//!
//! Strictly isolated to:
//!   `sprint_69/04_se_dpn_and_pieceslp_highway5_boss1_siege/`
//!
//! Tests:
//!   1. High-`k` scaling ladders:
//!      - `OpenBox2Lam_v3(k=2..10)` under `se_dpn` (and `se_dpn_lnpa`, `se_dpn_cbv`, `se_dpn_lifopn`, `se_dpn_lifo_all`)
//!      - `FibComb_BF(k=3..13)` under `se_dpn` & variants
//!      - `OpenBox2Lam_v3_NoBump(k=2..6)` (`BUMP_BF_1 -> I` check)
//!   2. Curated surgical `se_dpn` attack arsenal (10 families):
//!      - `FibOpenBox`, `OpenBox3Lam`, `OpenBox4Lam`, `DoubleRecurOpenBox`,
//!      - `LiftBand2_OpenBox_Hybrid`, `TinyChurchMixed_OpenBox`, `FibTinyChurch`,
//!      - `PN_Delay_Trap`, `LA_Starvation_Trap`, `ThueMorseOpenBox`, `BFLW_Signed_OpenBox`, `TribonacciComb`
//!   3. `>= 6,500` unique evolutionary + random Rust `-O3` Mode-2 attacks specifically evolved
//!      to maximize `(D_strahler_1Q, pn_strahler, max_1q_pn_miss, W_table)` on `se_dpn + Mode 2`
//!      and `se_dpn_lnpa + Mode 2`, with exact PR #9 §4 conservation `M_g == |T_g^final| + J_g`
//!      and M0/M2 FNV-1a PN-trace hash parity checks (`0` mismatches!).
//!
//! Compile: `rustc -C opt-level=3 se_dpn_siege.rs -o se_dpn_siege.exe`

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

// =============================================================================
// 1. DE BRUIJN CLOSED-UTLC AST + COMBINATOR ARSENAL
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
fn apps(mut f: Term, xs: &[Term]) -> Term {
    for x in xs { f = app(f, x.clone()); }
    f
}

fn shift_db(t: &Term, d: i32, cutoff: u32) -> Term {
    match t {
        Term::Var(k) => if *k >= cutoff { Term::Var((*k as i32 + d) as u32) } else { Term::Var(*k) },
        Term::Lam(b) => lam(shift_db(b, d, cutoff + 1)),
        Term::App(f, a) => app(shift_db(f, d, cutoff), shift_db(a, d, cutoff)),
    }
}

fn lift_db(t: &Term, d: u32) -> Term {
    if d == 0 { t.clone() } else { shift_db(t, d as i32, 0) }
}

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

fn term_to_py_json(t: &Term, out: &mut String) {
    match t {
        Term::Var(k) => out.push_str(&k.to_string()),
        Term::Lam(b) => { out.push('['); term_to_py_json(b, out); out.push(']'); }
        Term::App(f, a) => {
            out.push('['); term_to_py_json(f, out); out.push(','); term_to_py_json(a, out); out.push(']');
        }
    }
}

fn term_to_py_string(t: &Term) -> String {
    let mut s = String::new();
    term_to_py_json(t, &mut s);
    s
}

fn parse_py_json_term(s: &str) -> Result<Term, String> {
    let bytes = s.as_bytes();
    let mut pos = 0usize;
    fn skip_ws(b: &[u8], p: &mut usize) {
        while *p < b.len() && b[*p].is_ascii_whitespace() { *p += 1; }
    }
    fn parse_one(b: &[u8], p: &mut usize) -> Result<Term, String> {
        skip_ws(b, p);
        if *p >= b.len() { return Err("unexpected EOF".into()); }
        if b[*p] == b'[' {
            *p += 1;
            let first = parse_one(b, p)?;
            skip_ws(b, p);
            if *p < b.len() && b[*p] == b',' {
                *p += 1;
                let second = parse_one(b, p)?;
                skip_ws(b, p);
                if *p >= b.len() || b[*p] != b']' { return Err("expected ']'".into()); }
                *p += 1;
                Ok(app(first, second))
            } else if *p < b.len() && b[*p] == b']' {
                *p += 1;
                Ok(lam(first))
            } else {
                Err("expected ',' or ']'".into())
            }
        } else if b[*p].is_ascii_digit() {
            let start = *p;
            while *p < b.len() && b[*p].is_ascii_digit() { *p += 1; }
            let v: u32 = std::str::from_utf8(&b[start..*p]).unwrap().parse().map_err(|e| format!("{e}"))?;
            Ok(Term::Var(v))
        } else {
            Err(format!("unexpected char '{}' at {}", b[*p] as char, *p))
        }
    }
    let tm = parse_one(bytes, &mut pos)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() { return Err("trailing chars".into()); }
    Ok(tm)
}

// Core combinators
fn comb_i() -> Term { lam(Term::Var(0)) }
fn comb_d() -> Term { lam(app(Term::Var(0), Term::Var(0))) }
fn comb_k() -> Term { lams(2, Term::Var(1)) }
fn comb_c2() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), Term::Var(0)))) }
fn comb_l_op() -> Term { lams(2, app(Term::Var(1), Term::Var(0))) }
fn comb_fc() -> Term { lam(app(lam(app(Term::Var(0), comb_i())), lam(Term::Var(1)))) }
fn comb_exp() -> Term { lam(app(app(comb_k(), Term::Var(0)), comb_i())) }
fn comb_ut_s509() -> Term {
    app(comb_c2(), lams(2, app(Term::Var(1), app(comb_d(), lam(Term::Var(1))))))
}
fn comb_bump_bf1() -> Term {
    lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))
}
fn comb_bump_bf2() -> Term {
    lam(app(lift_db(&comb_fc(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), Term::Var(0))))
}
fn comb_bump_bf1_inv() -> Term {
    lam(app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), app(lift_db(&comb_fc(), 1), Term::Var(0))))
}
fn church_n(n: u32) -> Term {
    let mut cur = Term::Var(0);
    for _ in 0..n { cur = app(Term::Var(1), cur); }
    lams(2, cur)
}
fn k_ret(s: u32, e: &Term) -> Term {
    let mut t = e.clone();
    for _ in 0..s { t = app(lam(lift_db(&t, 1)), comb_i()); }
    t
}
fn make_lift_band(s: u32, f: &Term, targ: &Term) -> Term {
    app(app(f.clone(), comb_k()), k_ret(s, targ))
}
fn make_lift_band_inline(s: u32, targ: &Term) -> Term {
    app(app(comb_exp(), app(app(comb_l_op(), comb_fc()), comb_k())), k_ret(s, targ))
}
fn make_liftband_seed(variant: u8) -> Term {
    match variant % 6 {
        0 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_i()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        1 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_exp()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        2 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_fc()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        3 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_d()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        4 => lam(apps(lift_db(&make_lift_band_inline(2, &comb_c2()), 1), &[lift_db(&comb_i(), 1), lift_db(&comb_i(), 1), Term::Var(0)])),
        _ => lam(app(app(lift_db(&make_lift_band(2, &comb_bump_bf1(), &comb_exp()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
    }
}
fn make_blocked_g_bump() -> Term {
    let exp_blk = lam(apps(Term::Var(2), &[lift_db(&comb_k(), 3), Term::Var(0), lift_db(&comb_i(), 3)]));
    let fc_blk = lam(apps(Term::Var(2), &[lam(app(Term::Var(0), lift_db(&comb_i(), 4))), lam(Term::Var(1))]));
    let l_fc = apps(Term::Var(1), &[apps(Term::Var(1), &[lift_db(&comb_l_op(), 2), fc_blk]), Term::Var(0)]);
    lams(2, apps(Term::Var(1), &[exp_blk, l_fc]))
}

// Helper for let-binding chains
struct LetBuilder {
    env: HashMap<String, u32>,
    rhss: Vec<Term>,
}
impl LetBuilder {
    fn new() -> Self { LetBuilder { env: HashMap::new(), rhss: Vec::new() } }
    fn depth(&self) -> u32 { self.env.len() as u32 }
    fn push(&mut self, nm: &str, rhs: Term) {
        self.rhss.push(rhs);
        for v in self.env.values_mut() { *v += 1; }
        self.env.insert(nm.to_string(), 0);
    }
    fn push_closed(&mut self, nm: &str, t: &Term) {
        let d = self.depth();
        self.push(nm, lift_db(t, d));
    }
    fn var(&self, nm: &str, extra: u32) -> Term { Term::Var(self.env[nm] + extra) }
    fn finish(mut self, mut body: Term) -> Term {
        while let Some(rhs) = self.rhss.pop() { body = app(lam(body), rhs); }
        debug_assert!(is_closed(&body));
        body
    }
}

/// Apply one of 8 adversarial `PN`-delay / `LA`-starvation triggers to `fv` (a 1-arg function in `lb`).
fn apply_trigger(lb: &LetBuilder, fv_nm: &str, trig: u8) -> Term {
    let fv = lb.env[fv_nm];
    let dv = lb.env["D"];
    let d_now = lb.depth();
    match trig % 8 {
        // 0: standard D (λx. D (F x))
        0 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
        // 1: triple D-barrier: D (λx. D (F (D x)))
        1 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), app(Term::Var(dv + 1), Term::Var(0)))))),
        // 2: D-self-applied F: D (F D)
        2 => app(Term::Var(dv), app(Term::Var(fv), Term::Var(dv))),
        // 3: UT_S509 trigger: D (λx. D (F (UT_S509 x)))
        3 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), app(lift_db(&comb_ut_s509(), d_now + 1), Term::Var(0)))))),
        // 4: C2-squared self-barrier: (C2 C2) F D I
        4 => apps(app(lb.var("C2", 0), lb.var("C2", 0)), &[Term::Var(fv), Term::Var(dv), lift_db(&comb_i(), d_now)]),
        // 5: D (λx. (F x) (F x))  (forces N-fan on BOTH output and input of F!)
        5 => app(Term::Var(dv), lam(app(app(Term::Var(fv + 1), Term::Var(0)), app(Term::Var(fv + 1), Term::Var(0))))),
        // 6: Double-nested D (λx. D (λy. D (F (x y)))) (LA starved behind 2 layers of D!)
        6 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), lam(app(Term::Var(dv + 2), app(Term::Var(fv + 2), app(Term::Var(1), Term::Var(0)))))))),
        // 7: C2-barriers: D (λx. C2 (λy. D (F y)) x)
        _ => app(Term::Var(dv), lam(apps(lb.var("C2", 1), &[lam(app(Term::Var(dv + 2), app(Term::Var(fv + 2), Term::Var(0)))), Term::Var(0)]))),
    }
}

// =============================================================================
// 2. SURGICAL `se_dpn` ATTACK CONSTRUCTORS (10 FAMILIES!)
// =============================================================================

/// Family 0: Exact `OpenBox2Lam_v3(k, s)` (mode 0 = BUMP_BF_1, 1 = I_inline, 2 = direct no-bump, 3 = BUMP_BF_2, 4 = LiftBand2)
fn make_open_box_v3(k: u32, s: u32, bump_mode: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let d3 = lb.depth() + 3;
    let h0 = match bump_mode % 5 {
        0 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("E", 3), app(app(lb.var("L", 3), lb.var("FC", 3)), Term::Var(0)))))),
        1 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&comb_i(), d3), Term::Var(0))))),
        2 => lams(3, app(Term::Var(2), app(Term::Var(1), Term::Var(0)))),
        3 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("FC", 3), app(app(lb.var("L", 3), lb.var("E", 3)), Term::Var(0)))))),
        _ => lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&make_liftband_seed(1), d3), Term::Var(0))))),
    };
    lb.push("H0", h0);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    for i in 1..k {
        let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0));
        lb.push(&format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = lb.var(&format!("H{}", i - 1), 3);
        let sp = lb.var(&format!("S{}", i - 1), 3);
        let hi = lams(3, apps(hp.clone(), &[Term::Var(2), app(sp, apps(hp, &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
        lb.push(&format!("H{}", i), hi);
    }
    let i1 = lift_db(&comb_i(), lb.depth() + 1);
    let f0 = lam(apps(lb.var(&format!("H{}", k), 1), &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))]));
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 1: Exact `FibComb_BF(k, s)` (with optional bump variants: 0 = BF1/BF2, 1 = LB2/BF2, 2 = BF1/LB2, 3 = BF1/BF1_inv)
fn make_fib_comb(k: u32, s: u32, bvar: u8, shift_cnt: u32, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let (b0, b1) = match bvar % 4 {
        0 => (comb_bump_bf1(), comb_bump_bf2()),
        1 => (make_liftband_seed(1), comb_bump_bf2()),
        2 => (comb_bump_bf1(), make_liftband_seed(4)),
        _ => (comb_bump_bf1(), comb_bump_bf1_inv()),
    };
    lb.push_closed("B0", &b0);
    lb.push_closed("B1", &b1);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    let s1 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S1", s1);
    for i in 2..=k {
        let si = lam(app(lb.var(&format!("S{}", i - 1), 1), app(lb.var(&format!("S{}", i - 2), 1), Term::Var(0))));
        lb.push(&format!("S{}", i), si);
    }
    for i in 2..=k {
        let bi = lam(app(
            lb.var(&format!("B{}", i - 1), 1),
            app(app(lb.var(&format!("S{}", i - 1), 1), lb.var(&format!("B{}", i - 2), 1)), Term::Var(0)),
        ));
        lb.push(&format!("B{}", i), bi);
    }
    let mut cur = Term::Var(0);
    for _ in 0..shift_cnt { cur = app(lb.var("E", 1), cur); }
    let f0 = lam(app(lb.var(&format!("B{}", k), 1), cur));
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 2: `FibOpenBox(k, s)` — Fibonacci `PN`-barrier DAG + `3-λ` OpenBox (`H_i` uses BOTH `H_{i-1}` & `H_{i-2}`!)
fn make_fib_open_box(k: u32, s: u32, variant: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let d3 = lb.depth() + 3;
    let h0 = match variant % 3 {
        0 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("E", 3), app(app(lb.var("L", 3), lb.var("FC", 3)), Term::Var(0)))))),
        1 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&make_liftband_seed(1), d3), Term::Var(0))))),
        _ => lams(3, app(Term::Var(2), app(Term::Var(1), Term::Var(0)))),
    };
    let h1 = match (variant / 3) % 2 {
        0 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("FC", 3), app(app(lb.var("L", 3), lb.var("E", 3)), Term::Var(0)))))),
        _ => lams(3, app(Term::Var(1), app(Term::Var(2), app(lift_db(&make_liftband_seed(4), d3), Term::Var(0))))),
    };
    lb.push("H0", h0);
    lb.push("H1", h1);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    let s1 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S1", s1);
    for i in 2..=k {
        let si = lam(app(lb.var(&format!("S{}", i - 1), 1), app(lb.var(&format!("S{}", i - 2), 1), Term::Var(0))));
        lb.push(&format!("S{}", i), si);
    }
    for i in 2..=k {
        let hm1 = lb.var(&format!("H{}", i - 1), 3);
        let hm2 = lb.var(&format!("H{}", i - 2), 3);
        let sm1 = lb.var(&format!("S{}", i - 1), 3);
        let hi = if (variant & 1) == 0 {
            // H_i = λf.λg.λx. H_{i-1} f (S_{i-1} (H_{i-2} f g)) x
            lams(3, apps(hm1, &[Term::Var(2), app(sm1, apps(hm2, &[Term::Var(2), Term::Var(1)])), Term::Var(0)]))
        } else {
            // Swapped f/g + nested!
            lams(3, apps(hm1, &[app(sm1, apps(hm2, &[Term::Var(2), Term::Var(1)])), Term::Var(2), Term::Var(0)]))
        };
        lb.push(&format!("H{}", i), hi);
    }
    let i1 = lift_db(&comb_i(), lb.depth() + 1);
    let e1 = lb.var("E", 1);
    let f0 = if (variant & 2) == 0 {
        lam(apps(lb.var(&format!("H{}", k), 1), &[i1.clone(), i1, app(e1, Term::Var(0))]))
    } else {
        // Feed `D` or `E` as continuation `f` or `g`!
        lam(apps(lb.var(&format!("H{}", k), 1), &[e1.clone(), i1, app(e1, Term::Var(0))]))
    };
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 3: `OpenBox3Lam(k, s)` & `OpenBox4Lam(k, s)` — 4-λ & 5-λ multi-continuation open boxes!
fn make_open_box_mlam(k: u32, s: u32, arity: u32, variant: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let n_lams = arity.clamp(4, 5); // 4 = (f,g,h,x), 5 = (f,g,h,u,x)
    let da = lb.depth() + n_lams;
    let core = if (variant & 1) == 0 {
        app(lb.var("E", n_lams), app(app(lb.var("L", n_lams), lb.var("FC", n_lams)), Term::Var(0)))
    } else {
        app(lift_db(&make_liftband_seed(variant), da), Term::Var(0))
    };
    let mut h0_body = core;
    for idx in 1..n_lams {
        h0_body = app(Term::Var(idx), h0_body);
    }
    lb.push("H0", lams(n_lams, h0_body));
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    for i in 1..k {
        let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0));
        lb.push(&format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = lb.var(&format!("H{}", i - 1), n_lams);
        let sp = lb.var(&format!("S{}", i - 1), n_lams);
        let hi = if n_lams == 4 {
            // λf.λg.λh.λx. (f=3, g=2, h=1, x=0)
            match (variant >> 1) % 3 {
                0 => lams(4, apps(hp.clone(), &[
                    Term::Var(3),
                    Term::Var(2),
                    app(sp, apps(hp, &[Term::Var(3), Term::Var(2), Term::Var(1)])),
                    Term::Var(0),
                ])),
                1 => lams(4, apps(hp.clone(), &[
                    Term::Var(3),
                    app(sp.clone(), Term::Var(2)),
                    app(sp, apps(hp, &[Term::Var(3), Term::Var(2), Term::Var(1)])),
                    Term::Var(0),
                ])),
                _ => lams(4, apps(hp.clone(), &[
                    app(sp.clone(), Term::Var(3)),
                    apps(hp.clone(), &[Term::Var(3), Term::Var(2), Term::Var(1)]),
                    app(sp, Term::Var(1)),
                    Term::Var(0),
                ])),
            }
        } else {
            // 5-lam: λf.λg.λh.λu.λx. (4,3,2,1,0)
            lams(5, apps(hp.clone(), &[
                Term::Var(4),
                Term::Var(3),
                app(sp.clone(), Term::Var(2)),
                app(sp, apps(hp, &[Term::Var(4), Term::Var(3), Term::Var(2), Term::Var(1)])),
                Term::Var(0),
            ]))
        };
        lb.push(&format!("H{}", i), hi);
    }
    let i1 = lift_db(&comb_i(), lb.depth() + 1);
    let mut args_f0: Vec<Term> = Vec::new();
    for _ in 0..(n_lams - 1) { args_f0.push(i1.clone()); }
    args_f0.push(app(lb.var("E", 1), Term::Var(0)));
    let f0 = lam(apps(lb.var(&format!("H{}", k), 1), &args_f0));
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 4: `DoubleRecurOpenBox(k, s)` — BOTH `f` and `g` recursively transformed OR `D`-shared continuation!
fn make_double_recur_openbox(k: u32, s: u32, variant: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let d3 = lb.depth() + 3;
    let h0 = match variant % 3 {
        0 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("E", 3), app(app(lb.var("L", 3), lb.var("FC", 3)), Term::Var(0)))))),
        1 => lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&make_liftband_seed(2), d3), Term::Var(0))))),
        _ => lams(3, app(Term::Var(2), app(app(Term::Var(1), Term::Var(0)), Term::Var(0)))), // nonlinear in x!
    };
    lb.push("H0", h0);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    for i in 1..k {
        let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0));
        lb.push(&format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = lb.var(&format!("H{}", i - 1), 3);
        let sp = lb.var(&format!("S{}", i - 1), 3);
        let hi = match (variant / 3) % 3 {
            0 => lams(3, apps(hp.clone(), &[
                app(sp.clone(), Term::Var(2)),
                app(sp, apps(hp, &[Term::Var(2), Term::Var(1)])),
                Term::Var(0),
            ])),
            1 => lams(3, apps(hp.clone(), &[
                apps(hp.clone(), &[Term::Var(2), Term::Var(1)]),
                app(sp, Term::Var(1)),
                Term::Var(0),
            ])),
            _ => {
                // D-shared continuation: λf.λg.λx. (λz. H_{i-1} f (S_{i-1} z) x) (H_{i-1} f g) -> or D applied to H_{i-1} f!
                lams(3, apps(hp.clone(), &[
                    Term::Var(2),
                    app(lb.var("C2", 3), app(sp, apps(hp, &[Term::Var(2), Term::Var(1)]))),
                    Term::Var(0),
                ]))
            }
        };
        lb.push(&format!("H{}", i), hi);
    }
    let i1 = lift_db(&comb_i(), lb.depth() + 1);
    let f0 = if (variant & 1) == 0 {
        lam(apps(lb.var(&format!("H{}", k), 1), &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))]))
    } else {
        // Feed `D`-shared continuation `λy. y`: `(λu. H_k u u (E x)) I`!
        lam(app(lam(apps(lb.var(&format!("H{}", k), 2), &[Term::Var(0), Term::Var(0), app(lb.var("E", 2), Term::Var(1))])), i1))
    };
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 5: `TinyChurchMixed_OpenBox(k, s)` — `TinyChurch` Church-encoded pair/triple iterating `OpenBox` / `LiftBand_2` / `Fib`!
fn make_tiny_church_openbox(k_mode: u8, s_mode: u8, variant: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0));
    lb.push("C4", c4);
    lb.push_closed("E", &comb_exp());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let depth = lb.depth();

    let body = match variant % 3 {
        0 => {
            // TinyChurch iterating 3-λ OpenBox2Lam_v3!
            // pair = (s, h) where h : f -> g -> x -> ...
            // sp = λp. p (λs. λh. λc. c (C2 s) (λf. λg. λx. h f (s (h f g)) x))
            // inside λs.λh.λc.: c=0, h=1, s=2; inside λf.λg.λx.: x=0, g=1, f=2, c=3, h=4, s=5
            let h_next = lams(3, apps(Term::Var(4), &[
                Term::Var(2),
                app(Term::Var(5), apps(Term::Var(4), &[Term::Var(2), Term::Var(1)])),
                Term::Var(0),
            ]));
            let sp = lam(app(Term::Var(0), lams(3, apps(Term::Var(0), &[app(lb.var("C2", 4), Term::Var(2)), h_next]))));
            let s0 = app(lb.var("C2", 0), lb.var("L", 0));
            let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("E", 3), app(app(lb.var("L", 3), lb.var("FC", 3)), Term::Var(0))))));
            let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&h0, 1)]));
            let pk = match k_mode % 3 {
                0 => apps(lift_db(&church_n(3), depth), &[sp, p0]),
                1 => apps(lb.var("C4", 0), &[sp, p0]),
                _ => apps(lb.var("C2", 0), &[app(lb.var("C4", 0), sp), p0]),
            };
            // cont = λs. λh. let f0 = λx. h I I (E x) in trigger(C2^s f0)
            let i3 = lift_db(&comb_i(), depth + 3);
            let f0 = lam(apps(Term::Var(1), &[i3.clone(), i3, app(lb.var("E", 3), Term::Var(0))]));
            let c2_2 = lb.var("C2", 2);
            let c4_2 = lb.var("C4", 2);
            let fs = match s_mode % 3 {
                0 => app(c2_2.clone(), app(c2_2.clone(), app(c2_2, f0))),
                1 => apps(c4_2, &[c2_2, f0]),
                _ => apps(c4_2.clone(), &[c4_2, f0]),
            };
            let d2 = lb.var("D", 2);
            let d3 = lb.var("D", 3);
            let cont = if (trig & 1) == 0 {
                lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0))))))
            } else {
                lams(2, app(d2.clone(), app(fs, d2)))
            };
            app(pk, cont)
        }
        1 => {
            // FibTinyChurch! 4-tuple (sa, sb, ba, bb) iterated by Church k!
            // sp = λp. p (λsa. λsb. λba. λbb. λc. c sb (λx. sb (sa x)) bb (λx. bb (sb ba x)))
            // inside λsa.λsb.λba.λbb.λc.: c=0, bb=1, ba=2, sb=3, sa=4
            let s_next = lam(app(Term::Var(4), app(Term::Var(5), Term::Var(0))));
            let b_next = lam(app(Term::Var(2), app(app(Term::Var(4), Term::Var(3)), Term::Var(0))));
            let sp = lam(app(Term::Var(0), lams(5, apps(Term::Var(0), &[Term::Var(3), s_next, Term::Var(1), b_next]))));
            let s0 = app(lb.var("C2", 0), lb.var("L", 0));
            let b0 = lift_db(&comb_bump_bf1(), depth);
            let b1 = lift_db(&make_liftband_seed(1), depth);
            let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&s0, 1), lift_db(&b0, 1), lift_db(&b1, 1)]));
            let pk = match k_mode % 3 {
                0 => apps(lift_db(&church_n(5), depth), &[sp, p0]),
                1 => apps(lift_db(&church_n(7), depth), &[sp, p0]),
                _ => apps(lb.var("C2", 0), &[app(lb.var("C4", 0), sp), p0]),
            };
            // cont = λsa.λsb.λba.λbb. ... (bb = Var(0))
            let f0 = lam(app(Term::Var(1), app(lb.var("E", 5), app(lb.var("E", 5), Term::Var(0)))));
            let c2_4 = lb.var("C2", 4);
            let c4_4 = lb.var("C4", 4);
            let fs = match s_mode % 3 {
                0 => app(c2_4.clone(), app(c2_4.clone(), app(c2_4, f0))),
                1 => apps(c4_4, &[c2_4, f0]),
                _ => apps(c4_4.clone(), &[c4_4, f0]),
            };
            let d4 = lb.var("D", 4);
            let d5 = lb.var("D", 5);
            let cont = lams(4, app(d4, lam(app(d5, app(lift_db(&fs, 1), Term::Var(0))))));
            app(pk, cont)
        }
        _ => {
            // TinyChurchMixed_v0 (Thue-Morse triple) with LiftBand_2 + OpenBox!
            let b_next = lam(app(3.into(), app(app(4.into(), 2.into()), Term::Var(0))));
            let a_next = lam(app(2.into(), app(app(4.into(), 3.into()), Term::Var(0))));
            let sp = lam(app(Term::Var(0), lams(4, apps(Term::Var(0), &[app(lb.var("C2", 5), Term::Var(3)), b_next, a_next]))));
            let s0 = app(lb.var("C2", 0), lb.var("L", 0));
            let b0 = lift_db(&make_liftband_seed(1), depth);
            let a0 = lift_db(&make_liftband_seed(4), depth);
            let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&b0, 1), lift_db(&a0, 1)]));
            let pk = match k_mode % 3 {
                0 => apps(lb.var("C4", 0), &[sp, p0]),
                1 => apps(lift_db(&church_n(6), depth), &[sp, p0]),
                _ => apps(lb.var("C2", 0), &[app(lb.var("C4", 0), sp), p0]),
            };
            let f0 = lam(app(Term::Var(2), app(lb.var("E", 4), app(lb.var("E", 4), Term::Var(0)))));
            let c2_3 = lb.var("C2", 3);
            let c4_3 = lb.var("C4", 3);
            let fs = match s_mode % 3 {
                0 => app(c2_3.clone(), app(c2_3.clone(), app(c2_3, f0))),
                1 => apps(c4_3, &[c2_3, f0]),
                _ => apps(c4_3.clone(), &[c4_3, f0]),
            };
            let d3 = lb.var("D", 3);
            let d4 = lb.var("D", 4);
            let cont = lams(3, app(d3, lam(app(d4, app(lift_db(&fs, 1), Term::Var(0))))));
            app(pk, cont)
        }
    };
    lb.finish(body)
}

impl From<u32> for Term {
    fn from(v: u32) -> Self { Term::Var(v) }
}

/// Family 6: `ThueMorseOpenBox(k, s)` & `BFLW_Signed_OpenBox(k, s)` — 2-NT mutually recursive 3-λ open boxes!
fn make_mutrec_openbox(k: u32, s: u32, signed: bool, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let d3 = lb.depth() + 3;
    let b0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&comb_bump_bf1(), d3), Term::Var(0)))));
    let a0 = if signed {
        lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&comb_bump_bf1_inv(), d3), Term::Var(0)))))
    } else {
        lams(3, app(Term::Var(2), app(Term::Var(1), app(lift_db(&comb_bump_bf2(), d3), Term::Var(0)))))
    };
    lb.push("B0", b0);
    lb.push("A0", a0);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    for i in 1..k {
        let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0));
        lb.push(&format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 3);
        let ap = lb.var(&format!("A{}", i - 1), 3);
        let sp = lb.var(&format!("S{}", i - 1), 3);
        let bi = lams(3, apps(bp, &[Term::Var(2), app(sp, apps(ap, &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
        lb.push(&format!("B{}", i), bi);
        let bp2 = lb.var(&format!("B{}", i - 1), 3);
        let ap2 = lb.var(&format!("A{}", i - 1), 3);
        let sp2 = lb.var(&format!("S{}", i - 1), 3);
        let ai = lams(3, apps(ap2, &[Term::Var(2), app(sp2, apps(bp2, &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
        lb.push(&format!("A{}", i), ai);
    }
    let i1 = lift_db(&comb_i(), lb.depth() + 1);
    let f0 = lam(apps(lb.var(&format!("B{}", k), 1), &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))]));
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 7: `TribonacciComb(k, s)` — 3-way DAG sharing (`B_i` calls `B_{i-1}`, `B_{i-2}`, `B_{i-3}` -> massive `PN`-barrier DAG!)
fn make_tribonacci_comb(k: u32, s: u32, use_lb: bool, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("D", &comb_d());
    let b0 = if use_lb { make_liftband_seed(1) } else { comb_bump_bf1() };
    let b1 = if use_lb { make_liftband_seed(4) } else { comb_bump_bf2() };
    let b2 = comb_bump_bf1_inv();
    lb.push_closed("B0", &b0);
    lb.push_closed("B1", &b1);
    lb.push_closed("B2", &b2);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    let s1 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S1", s1);
    let s2 = app(lb.var("C2", 0), lb.var("S0", 0));
    lb.push("S2", s2);
    for i in 3..=k {
        let si = lam(app(lb.var(&format!("S{}", i - 1), 1), app(lb.var(&format!("S{}", i - 2), 1), Term::Var(0))));
        lb.push(&format!("S{}", i), si);
    }
    for i in 3..=k {
        let b_1 = lb.var(&format!("B{}", i - 1), 1);
        let b_2 = lb.var(&format!("B{}", i - 2), 1);
        let b_3 = lb.var(&format!("B{}", i - 3), 1);
        let s_1 = lb.var(&format!("S{}", i - 1), 1);
        let s_2 = lb.var(&format!("S{}", i - 2), 1);
        // B_i = λx. B_{i-1} (S_{i-1} B_{i-2} (S_{i-2} B_{i-3} x))
        let bi = lam(app(b_1, app(app(s_1, b_2), app(app(s_2, b_3), Term::Var(0)))));
        lb.push(&format!("B{}", i), bi);
    }
    let f0 = lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0)))));
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 8: `BlockedG_OpenBox_v3(k, s)` — ZERO `LA` redexes inside `H_0..H_k` (`g`-blocked!) + `OpenBox2Lam_v3`!
fn make_blocked_g_openbox(k: u32, s: u32, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("D", &comb_d());
    let blk = make_blocked_g_bump();
    let d4 = lb.depth() + 4;
    // H0 = λg.λf.λh.λx. g (f (g (h (blk g x))))  (0 internal LA!)
    let h0 = lams(4, app(Term::Var(3), app(Term::Var(2), app(Term::Var(3), app(Term::Var(1), apps(lift_db(&blk, d4), &[Term::Var(3), Term::Var(0)]))))));
    lb.push("H0", h0);
    let s0 = app(lb.var("C2", 0), lb.var("L", 0));
    lb.push("S0", s0);
    for i in 1..k {
        let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0));
        lb.push(&format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = lb.var(&format!("H{}", i - 1), 4);
        let sp = lb.var(&format!("S{}", i - 1), 4);
        let hi = lams(4, apps(hp.clone(), &[
            Term::Var(3),
            Term::Var(2),
            app(sp, apps(hp, &[Term::Var(3), Term::Var(2), Term::Var(1)])),
            Term::Var(0),
        ]));
        lb.push(&format!("H{}", i), hi);
    }
    let eg = lams(2, apps(Term::Var(1), &[lift_db(&comb_k(), lb.depth() + 2), Term::Var(0), lift_db(&comb_i(), lb.depth() + 2)]));
    lb.push("Eg", eg);
    let i1 = lift_db(&comb_i(), lb.depth() + 1);
    let f0 = lam(apps(lb.var(&format!("H{}", k), 1), &[i1.clone(), i1.clone(), i1.clone(), app(app(lb.var("Eg", 1), i1), Term::Var(0))]));
    lb.push("F0", f0);
    for j in 1..=s {
        let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0));
        lb.push(&format!("F{}", j), fj);
    }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Family 9: `ChurchPowerBarrier_Comb(k, s)` — Pure Church-numeral `C_2^s` tower applied directly to `FibComb`/`OpenBox` (forces `PN` sharing BEFORE `LA` can unroll `F_s`!)
fn make_church_power_barrier(k: u32, variant: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0));
    lb.push("C4", c4);
    lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp());
    lb.push_closed("FC", &comb_fc());
    lb.push_closed("D", &comb_d());
    let inner = match variant % 4 {
        0 => {
            // FibComb B_k as a standalone closed combinator
            let mut sub = LetBuilder::new();
            sub.push_closed("C2", &comb_c2());
            sub.push_closed("L", &comb_l_op());
            sub.push_closed("B0", &comb_bump_bf1());
            sub.push_closed("B1", &comb_bump_bf2());
            let s0 = app(sub.var("C2", 0), sub.var("L", 0)); sub.push("S0", s0);
            let s1 = app(sub.var("C2", 0), sub.var("L", 0)); sub.push("S1", s1);
            for i in 2..=k { let si = lam(app(sub.var(&format!("S{}", i - 1), 1), app(sub.var(&format!("S{}", i - 2), 1), Term::Var(0)))); sub.push(&format!("S{}", i), si); }
            for i in 2..=k { let bi = lam(app(sub.var(&format!("B{}", i - 1), 1), app(app(sub.var(&format!("S{}", i - 1), 1), sub.var(&format!("B{}", i - 2), 1)), Term::Var(0)))); sub.push(&format!("B{}", i), bi); }
            let bk = sub.var(&format!("B{}", k), 0);
            sub.finish(bk)
        }
        1 => {
            // OpenBox2Lam_v3 H_k I I
            let mut sub = LetBuilder::new();
            sub.push_closed("C2", &comb_c2());
            sub.push_closed("L", &comb_l_op());
            sub.push_closed("E", &comb_exp());
            sub.push_closed("FC", &comb_fc());
            let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(sub.var("E", 3), app(app(sub.var("L", 3), sub.var("FC", 3)), Term::Var(0))))));
            sub.push("H0", h0);
            let s0 = app(sub.var("C2", 0), sub.var("L", 0)); sub.push("S0", s0);
            for i in 1..k { let si = app(sub.var("C2", 0), sub.var(&format!("S{}", i - 1), 0)); sub.push(&format!("S{}", i), si); }
            for i in 1..=k {
                let hp = sub.var(&format!("H{}", i - 1), 3);
                let sp = sub.var(&format!("S{}", i - 1), 3);
                let hi = lams(3, apps(hp.clone(), &[Term::Var(2), app(sp, apps(hp, &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
                sub.push(&format!("H{}", i), hi);
            }
            let i0 = lift_db(&comb_i(), sub.depth());
            let hk = apps(sub.var(&format!("H{}", k), 0), &[i0.clone(), i0]);
            sub.finish(hk)
        }
        2 => {
            // LiftBand2 + BlockedG seed comb
            let lb_s = make_liftband_seed(4);
            let blk = make_blocked_g_bump();
            lam(app(lift_db(&lb_s, 1), app(app(lift_db(&blk, 1), lift_db(&comb_i(), 1)), Term::Var(0))))
        }
        _ => make_liftband_seed(1),
    };
    lb.push_closed("G", &inner);
    let f0 = lam(app(lb.var("G", 1), app(lb.var("E", 1), app(lb.var("E", 1), Term::Var(0)))));
    lb.push("F0", f0);
    // Church power tower: C4 C2 F0 (16x), C4 C4 F0 (256x), (C2 C4) C2 F0!
    let fs = match (variant / 4) % 3 {
        0 => apps(lb.var("C4", 0), &[lb.var("C2", 0), lb.var("F0", 0)]),
        1 => apps(lb.var("C4", 0), &[lb.var("C4", 0), lb.var("F0", 0)]),
        _ => apps(app(lb.var("C2", 0), lb.var("C4", 0)), &[lb.var("C2", 0), lb.var("F0", 0)]),
    };
    lb.push("Fs", fs);
    let body = apply_trigger(&lb, "Fs", trig);
    lb.finish(body)
}

// =============================================================================
// 3. EXACT BITSTORE + FUSED RANGE-TABLE + OPNET (BIT-IDENTICAL TO 69B1!)
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct RopeNode {
    is_run: bool, bit: u8, left: u32, right: u32, len: u64,
    first_sym: u8, first_cnt: u64, last_sym: u8, last_cnt: u64, height: u16,
}

struct BitStore {
    nodes: Vec<RopeNode>,
    run_intern: HashMap<(u8, u64), u32>,
    cat_intern: HashMap<(u32, u32), u32>,
}

impl BitStore {
    fn new() -> Self {
        let empty = RopeNode {
            is_run: true, bit: 2, left: 0, right: 0, len: 0,
            first_sym: 2, first_cnt: 0, last_sym: 2, last_cnt: 0, height: 0,
        };
        BitStore { nodes: vec![empty], run_intern: HashMap::with_capacity(256), cat_intern: HashMap::with_capacity(1024) }
    }
    #[inline] fn len(&self, u: u32) -> u64 { self.nodes[u as usize].len }
    #[inline] fn first_sym(&self, u: u32) -> u8 { self.nodes[u as usize].first_sym }
    #[inline] fn first_cnt(&self, u: u32) -> u64 { self.nodes[u as usize].first_cnt }
    #[inline] fn last_sym(&self, u: u32) -> u8 { self.nodes[u as usize].last_sym }
    #[inline] fn last_cnt(&self, u: u32) -> u64 { self.nodes[u as usize].last_cnt }
    #[inline] fn is_all_ones(&self, u: u32) -> bool {
        u == 0 || (self.nodes[u as usize].first_sym == 1 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len)
    }
    #[inline] fn is_all_zeros(&self, u: u32) -> bool {
        u == 0 || (self.nodes[u as usize].first_sym == 0 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len)
    }
    fn is_zeros_then_one(&self, u: u32, z: u64) -> bool {
        if u == 0 { return false; }
        let nu = self.nodes[u as usize];
        if nu.len != z + 1 { return false; }
        if z == 0 { nu.first_sym == 1 && nu.first_cnt == 1 }
        else { nu.first_sym == 0 && nu.first_cnt == z && nu.last_sym == 1 && nu.last_cnt == 1 }
    }
    fn mk_run(&mut self, bit: u8, cnt: u64) -> u32 {
        if cnt == 0 { return 0; }
        if let Some(&id) = self.run_intern.get(&(bit, cnt)) { return id; }
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode { is_run: true, bit, left: 0, right: 0, len: cnt, first_sym: bit, first_cnt: cnt, last_sym: bit, last_cnt: cnt, height: 1 });
        self.run_intern.insert((bit, cnt), id);
        id
    }
    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; }
        if b == 0 { return a; }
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
        self.cat_intern.insert((a, b), id);
        id
    }
    fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; }
        if b == 0 { return a; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit { return self.mk_run(na.bit, na.len.saturating_add(nb.len)); }
        if na.height > nb.height + 1 {
            let al = na.left; let ar = na.right;
            if self.nodes[al as usize].height >= self.nodes[ar as usize].height {
                let nr = self.concat(ar, b); return self.concat(al, nr);
            } else {
                let arl = self.nodes[ar as usize].left; let arr = self.nodes[ar as usize].right;
                let nl = self.concat(al, arl); let nr = self.concat(arr, b); return self.concat(nl, nr);
            }
        }
        if nb.height > na.height + 1 {
            let bl = nb.left; let br = nb.right;
            if self.nodes[br as usize].height >= self.nodes[bl as usize].height {
                let nl = self.concat(a, bl); return self.concat(nl, br);
            } else {
                let bll = self.nodes[bl as usize].left; let blr = self.nodes[bl as usize].right;
                let nl = self.concat(a, bll); let nr = self.concat(blr, br); return self.concat(nl, nr);
            }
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
        if k == 0 { return u; }
        if u == 0 { return 0; }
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
    fn lcp(&self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 { return 0; }
        if u == v { return self.nodes[u as usize].len; }
        let mut s1: Vec<(u32, u64)> = Vec::with_capacity(64);
        let mut s2: Vec<(u32, u64)> = Vec::with_capacity(64);
        s1.push((u, 0)); s2.push((v, 0));
        let mut matched: u64 = 0;
        while let (Some((a, oa)), Some((b, ob))) = (s1.pop(), s2.pop()) {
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
    #[inline] fn eq_rope(&self, u: u32, v: u32) -> bool {
        u == v || (self.nodes[u as usize].len == self.nodes[v as usize].len && self.lcp(u, v) == self.nodes[u as usize].len)
    }
    fn strip_prefix_padded(&mut self, u: u32, pref: u32) -> Option<u32> {
        if pref == 0 { return Some(u); }
        if u == 0 { return if self.is_all_ones(pref) { Some(0) } else { None }; }
        if self.first_sym(u) != self.first_sym(pref) { return None; }
        let l = self.lcp(u, pref);
        let lp = self.len(pref);
        if l == lp { return Some(self.suffix(u, lp)); }
        let lu = self.len(u);
        if l == lu {
            let rem = self.suffix(pref, lu);
            return if self.is_all_ones(rem) { Some(0) } else { None };
        }
        None
    }
}

#[derive(Clone, Copy, Debug)]
enum FusedPiece {
    Ray { r: i64, shift: i64 },
    ZeroRay { min_z: u64, slope_sh: i64 },
    Cell { s1: i64, p1: u32, s2: i64, p2: u32 },
}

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
        (FusedPiece::Ray { r: r1, shift: a1 }, FusedPiece::Ray { r: r2, shift: a2 }) => {
            return FusedPiece::Ray { r: r1.max(r2 - a1), shift: a1 + a2 };
        }
        (FusedPiece::Ray { shift: a1, .. }, other) => {
            let c2 = match other { FusedPiece::ZeroRay { min_z, slope_sh } => zero_ray_to_cell(st, min_z, slope_sh), x => x };
            if let FusedPiece::Cell { s1: s2, p1: q1, s2: s3, p2: q2 } = c2 {
                return normalize_piece(st, FusedPiece::Cell { s1: s2 - a1, p1: q1, s2: s3, p2: q2 });
            }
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
    if let FusedPiece::Ray { shift: a2, .. } = pv {
        return normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s2 + a2, p2 });
    }
    let (s2b, q1, s3, q2) = match pv { FusedPiece::Cell { s1, p1, s2, p2 } => (s1, p1, s2, p2), _ => unreachable!() };
    debug_assert_eq!(s2, s2b);
    let lcp = st.lcp(p2, q1); let lp2 = st.len(p2); let lq1 = st.len(q1);
    if lcp == lq1 {
        let rem = st.suffix(p2, lq1); let out_p = st.concat(q2, rem);
        normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s3, p2: out_p })
    } else if lcp == lp2 {
        let need = st.suffix(q1, lp2); let in_p = st.concat(p1, need);
        normalize_piece(st, FusedPiece::Cell { s1, p1: in_p, s2: s3, p2: q2 })
    } else { panic!("Incompatible fused piece composition"); }
}
fn piece_eq(st: &BitStore, a: FusedPiece, b: FusedPiece) -> bool {
    match (a, b) {
        (FusedPiece::Ray { r: r1, shift: s1 }, FusedPiece::Ray { r: r2, shift: s2 }) => r1 == r2 && s1 == s2,
        (FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 }, FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 }) => k1 == k2 && d1 == d2,
        (FusedPiece::Cell { s1: a1, p1: pa1, s2: a2, p2: pa2 }, FusedPiece::Cell { s1: b1, p1: pb1, s2: b2, p2: pb2 }) => {
            a1 == b1 && a2 == b2 && st.eq_rope(pa1, pb1) && st.eq_rope(pa2, pb2)
        }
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

#[derive(Clone, Copy, Debug)]
enum Wire { Id, X, Raise0(u32), Lift(i32), Cat(i32, i32) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum QMode { Baseline = 0, LoopErase = 1, HighRayClamp = 2 }
impl QMode {
    fn from_u8(v: u8) -> Self { match v { 1 => QMode::LoopErase, 2 => QMode::HighRayClamp, _ => QMode::Baseline } }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sched {
    SeDpn,         // +/-,HK > LA[FIFO] > LK,PK > PA > LN > PN  (exact 69B1 survivor!)
    SeDpnLnPa,     // +/-,HK > LA[FIFO] > LK,PK > LN > PA > PN  (LN before PA!)
    SeDpnCbv,      // +/-,HK > LA[Inner] > LK,PK > PA > LN > PN
    SeDpnLifoPn,   // +/-,HK > LA[FIFO] > LK,PK > PA > LN > PN[LIFO]
    SeDpnLifoAll,  // +/-,HK > LA[LIFO] > LK,PK > PA[LIFO] > LN[LIFO] > PN[LIFO]
    SeFifo,        // +/-,HK > LA[FIFO] > LK,PK > PN > PA > LN
    Fifo,
    Lifo,
    Outermost,
}
impl Sched {
    fn name(&self) -> &'static str {
        match self {
            Sched::SeDpn => "se_dpn",
            Sched::SeDpnLnPa => "se_dpn_lnpa",
            Sched::SeDpnCbv => "se_dpn_cbv",
            Sched::SeDpnLifoPn => "se_dpn_lifopn",
            Sched::SeDpnLifoAll => "se_dpn_lifoall",
            Sched::SeFifo => "se_fifo",
            Sched::Fifo => "fifo",
            Sched::Lifo => "lifo",
            Sched::Outermost => "outer",
        }
    }
    fn from_str(s: &str) -> Self {
        match s {
            "se_dpn" => Sched::SeDpn,
            "se_dpn_lnpa" => Sched::SeDpnLnPa,
            "se_dpn_cbv" => Sched::SeDpnCbv,
            "se_dpn_lifopn" => Sched::SeDpnLifoPn,
            "se_dpn_lifoall" => Sched::SeDpnLifoAll,
            "se_fifo" => Sched::SeFifo,
            "fifo" => Sched::Fifo,
            "lifo" => Sched::Lifo,
            "outer" => Sched::Outermost,
            _ => Sched::SeDpn,
        }
    }
}

struct XorShift64(u64);
impl XorShift64 {
    fn new(seed: u64) -> Self { XorShift64(if seed == 0 { 0x9E3779B97F4A7C15 } else { seed }) }
    fn next_u64(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn gen_range(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

fn aux_pol(tag: u8) -> &'static [u8] {
    match tag { b'L' => b"+-", b'A' => b"-+", b'P' => b"--", b'N' => b"++", b'+' | b'-' => b"", b'H' => b"-", b'K' => b"+", _ => unreachable!() }
}
fn is_pos_principal(tag: u8) -> bool { matches!(tag, b'L' | b'P' | b'+' | b'H') }
#[inline]
fn is_free_end_port(nodes: &HashMap<i32, (u8, i32, i32)>, port: (i32, u8)) -> bool {
    if port.0 < 0 { return false; }
    let tag = nodes[&port.0].0;
    (tag == b'A' && (port.1 == 0 || port.1 == 1)) || (tag == b'L' && port.1 == 2)
}

struct RangeTableEngine {
    st: BitStore,
    cache: HashMap<i32, Vec<FusedPiece>>,
    z_memo: HashMap<i32, (i64, i64)>,
    t_memo: HashMap<i32, (i64, i64)>,
    fixes_memo: HashMap<i32, bool>,
    clamp_memo: HashMap<i32, (i32, u8)>,
    per_gate_misses: HashMap<i32, u64>,
    per_gate_merges: HashMap<i32, u64>,
    total_recursive_calls: u64,
    total_recursive_misses: u64,
    cur_q_misses: HashMap<i32, u64>,
    max_1q_gate_miss: u64,
    max_1q_pn_miss: u64,
    max_1q_cert_miss: u64,
    global_max_strahler: u32,
    pn_max_strahler: u32,
    cert_max_strahler: u32,
    max_strahler_step: usize,
    cur_step: usize,
    clamps_total: u64,
    nontrivial_highray_seen: u64,
    op_cap: u64,
    aborted: bool,
}

impl RangeTableEngine {
    fn new(op_cap: u64) -> Self {
        RangeTableEngine {
            st: BitStore::new(),
            cache: HashMap::with_capacity(256), z_memo: HashMap::with_capacity(512), t_memo: HashMap::with_capacity(512),
            fixes_memo: HashMap::with_capacity(256), clamp_memo: HashMap::with_capacity(256),
            per_gate_misses: HashMap::with_capacity(256), per_gate_merges: HashMap::with_capacity(64),
            total_recursive_calls: 0, total_recursive_misses: 0, cur_q_misses: HashMap::with_capacity(64),
            max_1q_gate_miss: 0, max_1q_pn_miss: 0, max_1q_cert_miss: 0,
            global_max_strahler: 0, pn_max_strahler: 0, cert_max_strahler: 0,
            max_strahler_step: 0, cur_step: 0, clamps_total: 0, nontrivial_highray_seen: 0,
            op_cap, aborted: false,
        }
    }
    fn z_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.z_memo.get(&k) { return r; }
        let r = if k < 0 { let (a, p) = self.z_aff(words, -k); (-a, p + a) } else {
            match words[k as usize] {
                Wire::Id | Wire::Lift(_) => (0, 0),
                Wire::X => (-1, 1),
                Wire::Raise0(m) => (m as i64, 1 - (m as i64)),
                Wire::Cat(u, v) => { let (au, pu) = self.z_aff(words, u); let (av, pv) = self.z_aff(words, v); (au + av, pu.min(pv - au)) }
            }
        };
        self.z_memo.insert(k, r); r
    }
    fn top_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.t_memo.get(&k) { return r; }
        let r = if k < 0 { let (d, r0) = self.top_aff(words, -k); (-d, (r0 + d).max(0)) } else {
            match words[k as usize] {
                Wire::Id => (0, 0), Wire::X => (-1, 2), Wire::Raise0(m) => (m as i64, 1),
                Wire::Lift(u) => { let (du, ru) = self.top_aff(words, u); (du, ru + 1) }
                Wire::Cat(u, v) => { let (du, ru) = self.top_aff(words, u); let (dv, rv) = self.top_aff(words, v); (du + dv, ru.max(rv - du)) }
            }
        };
        self.t_memo.insert(k, r); r
    }
    fn sq_chain(words: &[Wire], mut k: i32) -> (i32, u32) {
        let mut s = 0u32;
        while k != 0 {
            let inv = k < 0;
            if let Wire::Cat(u, v) = words[k.unsigned_abs() as usize] {
                if u == v { s += 1; k = if inv { -u } else { u }; continue; }
            }
            break;
        }
        (k, s)
    }
    fn insert_piece(&mut self, k: i32, pc: FusedPiece) {
        *self.cur_q_misses.entry(k).or_insert(0) += 1;
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.cache.remove(&k).unwrap_or_default();
        let mut merges: u64 = 0;
        loop {
            let mut found: Option<(usize, FusedPiece)> = None;
            for (idx, &ex) in items.iter().enumerate() {
                if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) { found = Some((idx, m)); break; }
            }
            if let Some((idx, m)) = found { items.remove(idx); cur = m; merges += 1; } else { break; }
        }
        items.push(cur);
        self.cache.insert(k, items);
        if merges > 0 { *self.per_gate_merges.entry(k).or_insert(0) += merges; }
    }
    fn merge_child_maps(k: i32, mut chs: Vec<HashMap<i32, (u32, u64)>>) -> HashMap<i32, (u32, u64)> {
        if chs.is_empty() { let mut m = HashMap::with_capacity(1); m.insert(k, (0, 1)); return m; }
        let mut acc = chs.remove(0);
        for d in chs {
            for (g, (s2, l2)) in d {
                acc.entry(g).and_modify(|e| {
                    let (s1, l1) = *e;
                    *e = (if s1 == s2 { s1 + 1 } else { s1.max(s2) }, l1 + l2);
                }).or_insert((s2, l2));
            }
        }
        acc.insert(k, (0, 1)); acc
    }
    fn eval_core(&mut self, words: &[Wire], k: i32, slot: i64, frac: u32, track_tree: bool) -> (FusedPiece, (i64, u32), bool, Option<HashMap<i32, (u32, u64)>>) {
        self.total_recursive_calls += 1;
        if self.total_recursive_calls > self.op_cap {
            self.aborted = true;
            return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None);
        }
        if k == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None); }
        if let Some(pcs) = self.cache.get(&k) {
            for i in 0..pcs.len() {
                let pc = self.cache[&k][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) { return (pc, y, false, None); }
            }
        }
        self.total_recursive_misses += 1;
        *self.per_gate_misses.entry(k).or_insert(0) += 1;
        let (d_top, r_top) = self.top_aff(words, k);
        if slot >= r_top {
            let pc = FusedPiece::Ray { r: r_top, shift: d_top };
            self.insert_piece(k, pc);
            let m = if track_tree { let mut h = HashMap::new(); h.insert(k, (0, 1)); Some(h) } else { None };
            return (pc, (slot + d_top, frac), true, m);
        }
        if slot == 0 {
            let (a_z, p_z) = self.z_aff(words, k);
            let req_z = (-p_z).max(0) as u64;
            if a_z <= (req_z as i64) {
                let ok_z = req_z == 0 || (frac != 0 && self.st.first_sym(frac) == 0 && self.st.first_cnt(frac) >= req_z);
                if ok_z {
                    let pc = FusedPiece::ZeroRay { min_z: req_z, slope_sh: a_z };
                    let y = apply_piece(&mut self.st, pc, 0, frac).unwrap();
                    self.insert_piece(k, pc);
                    let m = if track_tree { let mut h = HashMap::new(); h.insert(k, (0, 1)); Some(h) } else { None };
                    return (pc, y, true, m);
                }
            }
        }
        let mut child_maps: Vec<HashMap<i32, (u32, u64)>> = Vec::new();
        let (base_k, sq_s) = Self::sq_chain(words, k);
        if sq_s >= 2 && sq_s <= 60 {
            let (bpc, _, bmiss, bmap) = self.eval_core(words, base_k, slot, frac, track_tree);
            if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
            if bmiss { if let Some(m) = bmap { child_maps.push(m); } }
            let n_steps = 1u64 << sq_s;
            let jumped: Option<(FusedPiece, (i64, u32))> = match bpc {
                FusedPiece::ZeroRay { min_z, slope_sh: d } if d <= 0 => {
                    let npc = FusedPiece::ZeroRay { min_z, slope_sh: d.saturating_mul(n_steps as i64) };
                    apply_piece(&mut self.st, npc, slot, frac).map(|y| (npc, y))
                }
                FusedPiece::Ray { r, shift: a } if a >= 0 && slot >= r => {
                    let npc = FusedPiece::Ray { r, shift: a.saturating_mul(n_steps as i64) };
                    Some((npc, (slot + a.saturating_mul(n_steps as i64), frac)))
                }
                FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s2 && self.st.len(p2) > self.st.len(p1) => {
                    let lp1 = self.st.len(p1);
                    if lp1 == 0 || self.st.lcp(p2, p1) == lp1 {
                        let delta = if lp1 > 0 { self.st.suffix(p2, lp1) } else { p2 };
                        let dpow = self.st.repeat_rope(delta, n_steps);
                        let out_p = self.st.concat(p1, dpow);
                        let npc = normalize_piece(&self.st, FusedPiece::Cell { s1, p1, s2: s1, p2: out_p });
                        apply_piece(&mut self.st, npc, slot, frac).map(|y| (npc, y))
                    } else { None }
                }
                _ => None,
            };
            if let Some((pc, y)) = jumped {
                self.insert_piece(k, pc);
                let res_m = if track_tree { Some(Self::merge_child_maps(k, child_maps)) } else { None };
                return (pc, y, true, res_m);
            }
        }
        let inv = k < 0;
        let wnode = words[k.unsigned_abs() as usize];
        let (pc, y) = match wnode {
            Wire::Id => (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)),
            Wire::X => {
                let pc = if inv { piece_x0_pow(&mut self.st, slot, frac, 1) } else { piece_cap_x0_pow(&mut self.st, slot, frac, 1) };
                let y = apply_piece(&mut self.st, pc, slot, frac).unwrap(); (pc, y)
            }
            Wire::Raise0(m) => {
                let pc = if inv { piece_cap_x0_pow(&mut self.st, slot, frac, m as u64) } else { piece_x0_pow(&mut self.st, slot, frac, m as u64) };
                let y = apply_piece(&mut self.st, pc, slot, frac).unwrap(); (pc, y)
            }
            Wire::Lift(u) => {
                if slot == 0 { (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac)) } else {
                    let ch = if inv { -u } else { u };
                    let (pu, yu, cm, cmap) = self.eval_core(words, ch, slot - 1, frac, track_tree);
                    if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                    if cm { if let Some(m) = cmap { child_maps.push(m); } }
                    let pc = match pu {
                        FusedPiece::Ray { r, shift } => FusedPiece::Ray { r: r + 1, shift },
                        FusedPiece::ZeroRay { min_z, slope_sh } => {
                            if let FusedPiece::Cell { s1, p1, s2, p2 } = zero_ray_to_cell(&mut self.st, min_z, slope_sh) {
                                FusedPiece::Cell { s1: s1 + 1, p1, s2: s2 + 1, p2 }
                            } else { unreachable!() }
                        }
                        FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell { s1: s1 + 1, p1, s2: s2 + 1, p2 },
                    };
                    (pc, (yu.0 + 1, yu.1))
                }
            }
            Wire::Cat(u0, v0) => {
                let (u, v) = if inv { (-v0, -u0) } else { (u0, v0) };
                let (pu, y1, m1, mp1) = self.eval_core(words, u, slot, frac, track_tree);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                if m1 { if let Some(m) = mp1 { child_maps.push(m); } }
                let (pv, y, m2, mp2) = self.eval_core(words, v, y1.0, y1.1, track_tree);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                if m2 { if let Some(m) = mp2 { child_maps.push(m); } }
                (comp_pieces(&mut self.st, pu, pv), y)
            }
        };
        self.insert_piece(k, pc);
        let res_m = if track_tree { Some(Self::merge_child_maps(k, child_maps)) } else { None };
        (pc, y, true, res_m)
    }
    fn record_tree_map(&mut self, map_opt: Option<HashMap<i32, (u32, u64)>>, is_pn: bool) {
        if let Some(m) = map_opt {
            for (_g, (s, _l)) in m {
                if is_pn { if s > self.pn_max_strahler { self.pn_max_strahler = s; } }
                else { if s > self.cert_max_strahler { self.cert_max_strahler = s; } }
                if s > self.global_max_strahler { self.global_max_strahler = s; self.max_strahler_step = self.cur_step; }
            }
        }
    }
    fn flush_query_1q(&mut self, is_pn: bool) {
        for &cnt in self.cur_q_misses.values() {
            if cnt > self.max_1q_gate_miss { self.max_1q_gate_miss = cnt; }
            if is_pn { if cnt > self.max_1q_pn_miss { self.max_1q_pn_miss = cnt; } }
            else { if cnt > self.max_1q_cert_miss { self.max_1q_cert_miss = cnt; } }
        }
        self.cur_q_misses.clear();
    }
    fn is_certified_fixes_ge_one(&mut self, words: &[Wire], w: i32, track_tree: bool) -> bool {
        if w == 0 { return true; }
        if let Some(&ok) = self.fixes_memo.get(&w) { return ok; }
        let (d_top, r_top) = self.top_aff(words, w);
        if d_top != 0 { self.fixes_memo.insert(w, false); return false; }
        if r_top <= 1 { self.fixes_memo.insert(w, true); return true; }
        if r_top > 65 { self.fixes_memo.insert(w, false); return false; }
        self.cur_q_misses.clear();
        let mut s = 1i64; let mut ok = false;
        while s <= 64 {
            let (pc, _, _, mp) = self.eval_core(words, w, s, 0, track_tree);
            self.record_tree_map(mp, false);
            if self.aborted { break; }
            match pc {
                FusedPiece::Ray { r, shift } => { ok = r <= s && shift == 0; break; }
                FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s && p2 == 0 => { s += 1; }
                _ => { ok = false; break; }
            }
        }
        self.flush_query_1q(false);
        self.fixes_memo.insert(w, ok); ok
    }
    fn check_pure_highray_shift(&mut self, words: &[Wire], w_out: i32, track_tree: bool) -> Option<i64> {
        if w_out == 0 { return Some(0); }
        let (d_top, r_top) = self.top_aff(words, w_out);
        if d_top >= 0 {
            if r_top <= 1 { return Some(d_top); }
            if r_top > 65 { return None; }
            self.cur_q_misses.clear();
            let mut s = 1i64; let mut ok = false;
            while s <= 64 {
                let (pc, _, _, mp) = self.eval_core(words, w_out, s, 0, track_tree);
                self.record_tree_map(mp, false);
                if self.aborted { break; }
                match pc {
                    FusedPiece::Ray { r, shift } => { ok = r <= s && shift == d_top; break; }
                    FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s + d_top && p2 == 0 => { s += 1; }
                    _ => { ok = false; break; }
                }
            }
            self.flush_query_1q(false);
            if ok { Some(d_top) } else { None }
        } else {
            let m = (-d_top) as u64;
            if m > 64 || r_top > 65 { return None; }
            self.cur_q_misses.clear();
            let mut s = 1i64; let mut ok = false;
            while s <= 65 {
                let (pc, _, _, mp) = self.eval_core(words, w_out, s, 0, track_tree);
                self.record_tree_map(mp, false);
                if self.aborted { break; }
                if s <= m as i64 {
                    match pc {
                        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == 0 => {
                            if self.st.is_zeros_then_one(p2, m - (s as u64)) { s += 1; } else { ok = false; break; }
                        }
                        _ => { ok = false; break; }
                    }
                } else {
                    match pc {
                        FusedPiece::Ray { r, shift } => { ok = r <= s && shift == d_top; break; }
                        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s + d_top && p2 == 0 => { s += 1; }
                        _ => { ok = false; break; }
                    }
                }
            }
            self.flush_query_1q(false);
            if ok { Some(d_top) } else { None }
        }
    }
    fn peel_topsign_factors(words: &[Wire], k: i32) -> Vec<i32> {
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
        let mut facs = Vec::with_capacity(16);
        unpack(words, k, 0, &mut facs);
        let mut red: Vec<i32> = Vec::with_capacity(facs.len());
        for f in facs { if f == 0 { continue; } if red.last().copied() == Some(-f) { red.pop(); } else { red.push(f); } }
        loop {
            let mut changed = false;
            while !red.is_empty() && matches!(words[red[0].unsigned_abs() as usize], Wire::Lift(_)) { red.remove(0); changed = true; }
            while !red.is_empty() && matches!(words[red.last().unwrap().unsigned_abs() as usize], Wire::Lift(_)) { red.pop(); changed = true; }
            if changed {
                let mut red2 = Vec::with_capacity(red.len());
                for f in red { if red2.last().copied() == Some(-f) { red2.pop(); } else { red2.push(f); } }
                red = red2;
            } else { break; }
        }
        red
    }
    fn eval_topsign_online(&mut self, words: &[Wire], k: i32, track_tree: bool) -> i8 {
        self.cur_q_misses.clear();
        let facs = Self::peel_topsign_factors(words, k);
        let mut slot: i64 = 0; let mut frac: u32 = 0;
        for f in facs {
            let (_, y, _, map_opt) = self.eval_core(words, f, slot, frac, track_tree);
            if self.aborted { return 0; }
            slot = y.0; frac = y.1;
            self.record_tree_map(map_opt, true);
        }
        self.flush_query_1q(true);
        if slot > 0 { 1 } else if frac == 0 { 0 } else { -1 }
    }
}

struct OpNet {
    qmode: QMode, sched: Sched, todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, (u8, i32, i32)>, nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>, words: Vec<Wire>,
    steps: usize, pn_steps: usize, ann_hits: usize, comm_hits: usize, pn_hash: u64,
}

impl OpNet {
    fn new(tm: &Term, qmode: QMode, sched: Sched, eng: &mut RangeTableEngine, track_tree: bool) -> Self {
        let mut net = OpNet {
            qmode, sched, todo: VecDeque::with_capacity(128), nodes: HashMap::with_capacity(256), nid: 0,
            mate: HashMap::with_capacity(512), words: vec![Wire::Id, Wire::X],
            steps: 0, pn_steps: 0, ann_hits: 0, comm_hits: 0, pn_hash: 0xcbf29ce484222325,
        };
        net.compile(tm, eng, track_tree); net
    }
    #[inline] fn make(&mut self, w: Wire) -> i32 { self.words.push(w); (self.words.len() - 1) as i32 }
    #[inline] fn cat(&mut self, w: i32, v: i32) -> i32 {
        if w == 0 { return v; } if v == 0 { return w; } if w == -v { return 0; }
        self.make(Wire::Cat(w, v))
    }
    #[inline] fn shift(&mut self, k: u32) -> i32 { if k == 0 { 0 } else if k == 1 { -1 } else { self.make(Wire::Raise0(k)) } }
    #[inline] fn is_primitive_canonical(&self, w: i32) -> bool {
        if w == 0 || w == 1 || w == -1 { return true; }
        matches!(self.words[w.unsigned_abs() as usize], Wire::Raise0(_))
    }
    fn highray_clamp(&mut self, w_out: i32, eng: &mut RangeTableEngine, track_tree: bool) -> i32 {
        if self.is_primitive_canonical(w_out) { return w_out; }
        if let Some(&(wn, kind)) = eng.clamp_memo.get(&w_out) {
            if kind <= 4 { eng.clamps_total += 1; } else { eng.nontrivial_highray_seen += 1; }
            return wn;
        }
        if let Some(sh) = eng.check_pure_highray_shift(&self.words, w_out, track_tree) {
            let (wn, kind) = if sh == 0 { (0, 1u8) } else if sh > 0 { (self.shift(sh as u32), 2u8) } else { (-self.shift((-sh) as u32), 3u8) };
            eng.clamps_total += 1; eng.clamp_memo.insert(w_out, (wn, kind)); return wn;
        }
        if eng.aborted { return w_out; }
        fn unpack_cat(words: &[Wire], wid: i32, depth: u32, out: &mut Vec<i32>) {
            if wid == 0 { return; }
            if depth >= 6 { out.push(wid); return; }
            match words[wid.unsigned_abs() as usize] {
                Wire::Id => {}
                Wire::Cat(u0, v0) => { let (u, v) = if wid < 0 { (-v0, -u0) } else { (u0, v0) }; unpack_cat(words, u, depth + 1, out); unpack_cat(words, v, depth + 1, out); }
                _ => out.push(wid),
            }
        }
        let mut raw_facs = Vec::with_capacity(16);
        unpack_cat(&self.words, w_out, 0, &mut raw_facs);
        if raw_facs.len() >= 2 {
            let mut kept: Vec<i32> = Vec::with_capacity(raw_facs.len());
            let mut dropped = false; let mut lb: i64 = 1;
            for f in raw_facs {
                if f == 0 { dropped = true; continue; }
                if lb >= 1 && eng.is_certified_fixes_ge_one(&self.words, f, track_tree) { dropped = true; continue; }
                if eng.aborted { return w_out; }
                if kept.last().copied() == Some(-f) { kept.pop(); dropped = true; lb = if kept.is_empty() { 1 } else { 0 }; continue; }
                kept.push(f);
                if lb >= 1 {
                    if f == -1 { lb += 1; } else if f == 1 { lb = if lb >= 2 { lb - 1 } else { 0 }; }
                    else {
                        match self.words[f.unsigned_abs() as usize] {
                            Wire::Id => {}
                            Wire::X => { lb = if f < 0 { lb + 1 } else if lb >= 2 { lb - 1 } else { 0 }; }
                            Wire::Raise0(m) => { if f > 0 { lb += m as i64; } else { lb = if lb >= (m as i64) + 1 { lb - (m as i64) } else { 0 }; } }
                            Wire::Lift(_) => { lb = 1; }
                            Wire::Cat(_, _) => { let (df, rf) = eng.top_aff(&self.words, f); if rf <= lb && lb + df >= 1 { lb += df; } else { lb = 0; } }
                        }
                    }
                }
            }
            if dropped {
                let mut wn = 0i32;
                for f in kept { wn = self.cat(wn, f); }
                if !self.is_primitive_canonical(wn) {
                    if let Some(sh) = eng.check_pure_highray_shift(&self.words, wn, track_tree) {
                        wn = if sh == 0 { 0 } else if sh > 0 { self.shift(sh as u32) } else { -self.shift((-sh) as u32) };
                    }
                }
                eng.clamps_total += 1; eng.clamp_memo.insert(w_out, (wn, 4)); return wn;
            }
        }
        eng.nontrivial_highray_seen += 1; eng.clamp_memo.insert(w_out, (w_out, 5)); w_out
    }
    #[inline] fn new_node(&mut self, t: u8, o: Option<i32>, w: i32) -> i32 {
        let i = self.nid; self.nid += 1;
        let orig = match o { Some(v) => v, None => if t == b'P' || t == b'N' { i } else { -1 } };
        self.nodes.insert(i, (t, orig, w)); i
    }
    fn link(&mut self, a: (i32, u8), b: (i32, u8), mut w: i32, eng: &mut RangeTableEngine, track_tree: bool) {
        if a == b { return; }
        if self.qmode == QMode::HighRayClamp && w != 0 && !eng.aborted {
            if is_free_end_port(&self.nodes, a) { w = self.highray_clamp(w, eng, track_tree); }
            else if is_free_end_port(&self.nodes, b) { w = -self.highray_clamp(-w, eng, track_tree); }
        }
        self.mate.insert(a, (b, w)); self.mate.insert(b, (a, -w));
        if a.1 == 0 && b.1 == 0 && a.0 >= 0 && b.0 >= 0 {
            let (mut i, mut j) = (a.0, b.0);
            if !is_pos_principal(self.nodes[&i].0) { std::mem::swap(&mut i, &mut j); }
            self.todo.push_back((i, j));
        }
    }
    fn splice(&mut self, arcs: Vec<((i32, u8), (i32, u8), i32)>, compile_mode: bool, eng: &mut RangeTableEngine, track_tree: bool) {
        let mut adj: HashMap<(i32, u8), Vec<((i32, u8), i32)>> = HashMap::with_capacity(arcs.len() * 2);
        let mut real_keys: Vec<(i32, u8)> = Vec::new();
        for (a, b, w) in arcs {
            if !compile_mode && a.0 >= -1 && b.0 >= -1 { self.link(a, b, w, eng, track_tree); continue; }
            if !adj.contains_key(&a) && a.0 >= -1 { real_keys.push(a); }
            if !adj.contains_key(&b) && b.0 >= -1 { real_keys.push(b); }
            adj.entry(a).or_default().push((b, w)); adj.entry(b).or_default().push((a, -w));
        }
        for a in real_keys {
            if self.mate.contains_key(&a) { continue; }
            let mut prev = a; let (mut cur, mut w) = adj[&a][0];
            while cur.0 < -1 {
                let nb = &adj[&cur];
                let (dest, v) = if nb[0].0 == prev { nb[1] } else { nb[0] };
                prev = cur; cur = dest; w = self.cat(w, v);
            }
            self.link(a, cur, w, eng, track_tree);
        }
    }
    fn compile(&mut self, tm: &Term, eng: &mut RangeTableEngine, track_tree: bool) {
        let mut arcs: Vec<((i32, u8), (i32, u8), i32)> = Vec::new();
        let mut fresh: i32 = -2;
        fn go(net: &mut OpNet, t: &Term, arcs: &mut Vec<((i32, u8), (i32, u8), i32)>, fresh: &mut i32) -> ((i32, u8), HashMap<u32, ((i32, u8), u32)>) {
            match t {
                Term::Var(u) => { let f = *fresh; *fresh -= 1; let mut m = HashMap::new(); m.insert(*u, ((f, 0), 0)); ((f, 0), m) }
                Term::Lam(b) => {
                    let (body, mut vs) = go(net, b, arcs, fresh);
                    let i = net.new_node(b'L', None, 0);
                    arcs.push(((i, 2), body, 0));
                    let (port, k) = match vs.remove(&0) { Some(pk) => pk, None => ((net.new_node(b'-', None, 0), 0), 0) };
                    let sh = net.shift(k); arcs.push(((i, 1), port, sh));
                    let mut nvs = HashMap::with_capacity(vs.len());
                    for (j, (p, h)) in vs { nvs.insert(j - 1, (p, h + 1)); }
                    ((i, 0), nvs)
                }
                Term::App(f, a) => {
                    let (fn_p, vf) = go(net, f, arcs, fresh); let (arg_p, va) = go(net, a, arcs, fresh);
                    let i = net.new_node(b'A', None, 0);
                    arcs.push(((i, 0), fn_p, 0)); arcs.push(((i, 1), arg_p, 0));
                    let mut vs: HashMap<u32, ((i32, u8), u32)> = HashMap::new();
                    for (&k, &q) in vf.iter() { if !va.contains_key(&k) { vs.insert(k, q); } }
                    let mut va_keys: Vec<u32> = va.keys().copied().collect(); va_keys.sort_unstable();
                    for j in va_keys {
                        let (p, k) = va[&j];
                        if let Some(&(q, h)) = vf.get(&j) {
                            let sj = net.shift(j); let d = net.new_node(b'N', None, sj);
                            let sh = net.shift(h); let sk = net.shift(k);
                            arcs.push(((d, 1), q, sh)); arcs.push(((d, 2), p, sk)); vs.insert(j, ((d, 0), 0));
                        } else { vs.insert(j, (p, k)); }
                    }
                    ((i, 2), vs)
                }
            }
        }
        let (root, fv) = go(self, tm, &mut arcs, &mut fresh);
        debug_assert!(fv.is_empty());
        let d = self.new_node(b'K', None, 0);
        arcs.push(((-1, 0), (d, 1), 0)); arcs.push(((d, 0), root, 0));
        self.splice(arcs, true, eng, track_tree);
    }
    #[inline]
    fn redex_tier(&self, i: i32, j: i32, mode: u8) -> u8 {
        let a = self.nodes[&i].0; let b = self.nodes[&j].0;
        if a == b'+' || b == b'-' || (a == b'H' && b == b'K') { return 0; }
        if a == b'L' && b == b'A' { return 1; }
        if a == b'H' || b == b'K' { return 2; }
        match mode {
            0 => { // se_fifo: PN > PA > LN
                if a == b'P' && b == b'N' { 3 } else if a == b'P' && b == b'A' { 4 } else { 5 }
            }
            1 => { // se_dpn: PA > LN > PN
                if a == b'P' && b == b'A' { 3 } else if a == b'L' && b == b'N' { 4 } else { 5 }
            }
            _ => { // se_dpn_lnpa: LN > PA > PN
                if a == b'L' && b == b'N' { 3 } else if a == b'P' && b == b'A' { 4 } else { 5 }
            }
        }
    }
    fn pop_next_redex(&mut self) -> Option<(i32, i32)> {
        if self.todo.is_empty() { return None; }
        match self.sched {
            Sched::Fifo => self.todo.pop_front(),
            Sched::Lifo => self.todo.pop_back(),
            Sched::Outermost => {
                let mut bi = 0; let mut bv = i32::MAX;
                for (idx, &(i, j)) in self.todo.iter().enumerate() { let v = i.min(j); if v < bv { bv = v; bi = idx; } }
                self.todo.remove(bi)
            }
            Sched::SeFifo => {
                let mut bi = 0; let mut bt = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() { let t = self.redex_tier(i, j, 0); if t < bt { bt = t; bi = idx; if t == 0 { break; } } }
                self.todo.remove(bi)
            }
            Sched::SeDpn => {
                let mut bi = 0; let mut bt = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() { let t = self.redex_tier(i, j, 1); if t < bt { bt = t; bi = idx; if t == 0 { break; } } }
                self.todo.remove(bi)
            }
            Sched::SeDpnLnPa => {
                let mut bi = 0; let mut bt = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() { let t = self.redex_tier(i, j, 2); if t < bt { bt = t; bi = idx; if t == 0 { break; } } }
                self.todo.remove(bi)
            }
            Sched::SeDpnCbv => {
                let mut bi = 0; let mut bt = 255u8; let mut bid = i32::MIN;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let t = self.redex_tier(i, j, 1);
                    let key = if t == 1 { i.max(j) } else { -(idx as i32) };
                    if t < bt || (t == bt && key > bid) { bt = t; bid = key; bi = idx; }
                }
                self.todo.remove(bi)
            }
            Sched::SeDpnLifoPn => {
                let mut bi = 0; let mut bt = 255u8; let mut bkey = i32::MIN;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let t = self.redex_tier(i, j, 1);
                    let key = if t == 5 { idx as i32 } else { -(idx as i32) };
                    if t < bt || (t == bt && key > bkey) { bt = t; bkey = key; bi = idx; }
                }
                self.todo.remove(bi)
            }
            Sched::SeDpnLifoAll => {
                let mut bi = 0; let mut bt = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let t = self.redex_tier(i, j, 1);
                    if t <= bt { bt = t; bi = idx; }
                }
                self.todo.remove(bi)
            }
        }
    }
}

#[derive(Clone, Debug)]
struct RunMetrics {
    name: String, vector: String, qmode: u8, sched: String, ast_size: usize,
    u_steps: usize, halted: bool, aborted: bool, pn_steps: usize, ann_hits: usize, comm_hits: usize, pn_hash: u64,
    rec_calls: u64, rec_misses: u64, w_table: u64, w_raw: u64,
    d_strahler_1q: u32, pn_strahler: u32, cert_strahler: u32,
    max_1q_gate_miss: u64, max_1q_pn_miss: u64, max_1q_cert_miss: u64,
    max_str_step: usize, clamps_total: u64, nontrivial_highray: u64, wall_ms: f64, term_db: String,
}

fn run_term(name: &str, vector: &str, tm: &Term, qmode: QMode, sched: Sched, max_steps: usize, op_cap: u64, keep_term_json: bool) -> RunMetrics {
    let t0 = Instant::now();
    debug_assert!(is_closed(tm));
    let mut eng = RangeTableEngine::new(op_cap);
    let mut net = OpNet::new(tm, qmode, sched, &mut eng, true);

    while net.steps < max_steps && !eng.aborted {
        let Some((i, j)) = net.pop_next_redex() else { break; };
        eng.cur_step = net.steps;
        let (a, o, wa) = net.nodes.remove(&i).unwrap();
        let (b, p, wb) = net.nodes.remove(&j).unwrap();
        let (dest, w) = net.mate.remove(&(i, 0)).unwrap();
        net.mate.remove(&(j, 0));
        debug_assert_eq!(dest, (j, 0));

        let mut sgn: i8 = 0;
        let is_pn = a == b'P' && b == b'N';
        let is_la = a == b'L' && b == b'A';
        if is_pn {
            net.pn_steps += 1;
            let gw1 = net.cat(wa, w); let g_bf = net.cat(gw1, -wb);
            sgn = eng.eval_topsign_online(&net.words, g_bf, true);
            if eng.aborted { break; }
            if o != p && sgn == 0 { panic!("[{}@st{}] oa!=ob ANN violation!", name, net.steps); }
            net.pn_hash ^= (sgn + 2) as u64;
            net.pn_hash = net.pn_hash.wrapping_mul(0x100000001b3);
            if sgn == 0 { net.ann_hits += 1; } else { net.comm_hits += 1; }
        }
        let mut arcs: Vec<((i32, u8), (i32, u8), i32)> = Vec::with_capacity(12);
        let aux = |x: i32, k: u8| (-x - 2, k);
        for &(x, t) in &[(i, a), (j, b)] {
            let naux = aux_pol(t).len() as u8;
            for k in 1..=naux {
                if let Some(((y, h), v)) = net.mate.remove(&(x, k)) {
                    net.mate.remove(&(y, h));
                    let dst = if y == i || y == j { aux(y, h) } else { (y, h) };
                    arcs.push((aux(x, k), dst, v));
                }
            }
        }
        let l = [aux(i, 1), aux(i, 2)]; let r = [aux(j, 1), aux(j, 2)];
        let ab = (a, b);
        if a == b'+' || b == b'-' {
            let (ends, t) = if a == b'+' { (r, b) } else { (l, a) };
            for (idx, &pol) in aux_pol(t).iter().enumerate() { let nn = net.new_node(pol, None, 0); arcs.push((ends[idx], (nn, 0), 0)); }
        } else if ab == (b'L', b'A') || ab == (b'H', b'K') || (is_pn && sgn == 0) {
            let v = if is_la { let lw = net.make(Wire::Lift(w)); net.cat(lw, 1) } else { w };
            for t in 0..aux_pol(a).len() { arcs.push((l[t], r[t], v)); }
        } else if ab == (b'L', b'K') {
            let h = net.new_node(b'L', None, 0); let x = net.new_node(b'H', None, 0); let y = net.new_node(b'K', None, 0);
            arcs.push(((h, 0), r[0], w)); arcs.push((l[0], (x, 0), 0)); arcs.push((l[1], (y, 0), 0));
            arcs.push(((x, 1), (h, 1), 0)); arcs.push(((y, 1), (h, 2), 0));
        } else if a == b'H' {
            let h = net.new_node(b, Some(p), wb); arcs.push((l[0], (h, 0), w));
            for (k, &pol) in aux_pol(b).iter().enumerate() {
                let v = net.new_node(if pol == b'+' { b'H' } else { b'K' }, None, 0);
                arcs.push(((v, 0), r[k], 0)); arcs.push(((h, (k + 1) as u8), (v, 1), 0));
            }
        } else if ab == (b'P', b'K') {
            let h = net.new_node(b'K', None, 0); let g = net.new_node(b'K', None, 0); let v = net.new_node(b'P', Some(o), wa);
            arcs.push((l[0], (h, 0), 0)); arcs.push((l[1], (g, 0), 0)); arcs.push(((v, 0), r[0], w));
            arcs.push(((h, 1), (v, 1), 0)); arcs.push(((g, 1), (v, 2), 0));
        } else if is_pn {
            let u = net.cat(wb, -w); let v = net.cat(wa, w);
            let cs = [net.new_node(b'N', Some(p), u), net.new_node(b'N', Some(p), u)];
            let fs = [net.new_node(b'P', Some(o), v), net.new_node(b'P', Some(o), v)];
            for k in 0..2 { arcs.push((l[k], (cs[k], 0), 0)); arcs.push(((fs[k], 0), r[k], 0)); }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w)); } }
        } else if ab == (b'P', b'A') {
            let v = net.cat(wa, w);
            let cs = [net.new_node(b'A', None, 0), net.new_node(b'A', None, 0)];
            let fs = [net.new_node(b'N', Some(o), v), net.new_node(b'P', Some(o), v)];
            for k in 0..2 { arcs.push((l[k], (cs[k], 0), w)); arcs.push(((fs[k], 0), r[k], 0)); }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0)); } }
        } else if ab == (b'L', b'N') {
            let bw = net.cat(wb, -w); let lbw = net.make(Wire::Lift(bw)); let sh1 = net.shift(1); let v = net.cat(sh1, lbw);
            let cs = [net.new_node(b'L', None, 0), net.new_node(b'L', None, 0)];
            let fs = [net.new_node(b'P', Some(p), v), net.new_node(b'N', Some(p), v)];
            for k in 0..2 { arcs.push(((cs[k], 0), r[k], w)); arcs.push((l[k], (fs[k], 0), 0)); for t in 0..2 { arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0)); } }
        } else { panic!("Unexpected pair"); }
        net.splice(arcs, false, &mut eng, true);
        net.steps += 1;
    }

    let mut w_table: u64 = 0; let mut w_raw: u64 = 0;
    for (&g, &mg) in &eng.per_gate_misses {
        let tg = eng.cache.get(&g).map(|v| v.len() as u64).unwrap_or(0);
        let jg = *eng.per_gate_merges.get(&g).unwrap_or(&0);
        if !eng.aborted {
            assert_eq!(mg, tg + jg, "PR #9 §4 failure on {} gate {}: M={} != T={} + J={}", name, g, mg, tg, jg);
        }
        if tg > w_table { w_table = tg; }
        if mg > w_raw { w_raw = mg; }
    }
    RunMetrics {
        name: name.to_string(), vector: vector.to_string(), qmode: qmode as u8, sched: sched.name().into(),
        ast_size: ast_size(tm), u_steps: net.steps, halted: net.todo.is_empty() && !eng.aborted, aborted: eng.aborted,
        pn_steps: net.pn_steps, ann_hits: net.ann_hits, comm_hits: net.comm_hits, pn_hash: net.pn_hash,
        rec_calls: eng.total_recursive_calls, rec_misses: eng.total_recursive_misses, w_table, w_raw,
        d_strahler_1q: eng.global_max_strahler, pn_strahler: eng.pn_max_strahler, cert_strahler: eng.cert_max_strahler,
        max_1q_gate_miss: eng.max_1q_gate_miss, max_1q_pn_miss: eng.max_1q_pn_miss, max_1q_cert_miss: eng.max_1q_cert_miss,
        max_str_step: eng.max_strahler_step, clamps_total: eng.clamps_total, nontrivial_highray: eng.nontrivial_highray_seen,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
        term_db: if keep_term_json { term_to_py_string(tm) } else { String::new() },
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for c in s.chars() { match c { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), '\n' => out.push_str("\\n"), _ => out.push(c) } }
    out
}

fn metrics_to_json(m: &RunMetrics) -> String {
    format!(
        "{{\"name\":\"{}\",\"vector\":\"{}\",\"qmode\":{},\"sched\":\"{}\",\"ast_size\":{},\"u\":{},\"halted\":{},\"aborted\":{},\"pn\":{},\"ann\":{},\"comm\":{},\"pn_hash\":\"{:016x}\",\"rec_calls\":{},\"rec_misses\":{},\"W_table\":{},\"W_raw\":{},\"D_strahler_1Q\":{},\"pn_strahler\":{},\"cert_strahler\":{},\"max_1q_gate_miss\":{},\"max_1q_pn_miss\":{},\"max_1q_cert_miss\":{},\"max_str_step\":{},\"clamps_total\":{},\"nontrivial_highray\":{},\"wall_ms\":{:.3},\"term_db\":\"{}\"}}",
        json_escape(&m.name), json_escape(&m.vector), m.qmode, m.sched,
        m.ast_size, m.u_steps, m.halted, m.aborted, m.pn_steps, m.ann_hits, m.comm_hits,
        m.pn_hash, m.rec_calls, m.rec_misses, m.w_table, m.w_raw,
        m.d_strahler_1q, m.pn_strahler, m.cert_strahler, m.max_1q_gate_miss, m.max_1q_pn_miss, m.max_1q_cert_miss,
        m.max_str_step, m.clamps_total, m.nontrivial_highray, m.wall_ms, json_escape(&m.term_db)
    )
}

// =============================================================================
// 4. DEDICATED `se_dpn` EVOLUTIONARY GENOME + `>= 6,500` SIEGE RUNNER!
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct SeDpnGenome {
    family: u8,   // 0..9
    variant: u8,  // 0..11
    k: u8,        // 2..9
    s: u8,        // 2..7
    trig: u8,     // 0..7
    wrap: u8,     // 0..7
    aux: u8,      // 0..7
}

fn build_sedpn_attack(g: &SeDpnGenome) -> (String, Term) {
    let base = match g.family % 10 {
        0 => make_open_box_v3(g.k.clamp(2, 6) as u32, g.s.clamp(2, 6) as u32, g.variant % 5, g.trig),
        1 => make_fib_comb(g.k.clamp(3, 10) as u32, g.s.clamp(2, 7) as u32, g.variant % 4, ((g.aux % 2) + 1) as u32, g.trig),
        2 => make_fib_open_box(g.k.clamp(2, 7) as u32, g.s.clamp(2, 6) as u32, g.variant, g.trig),
        3 => make_open_box_mlam(g.k.clamp(2, 5) as u32, g.s.clamp(2, 5) as u32, 4 + (g.aux & 1) as u32, g.variant, g.trig),
        4 => make_double_recur_openbox(g.k.clamp(2, 5) as u32, g.s.clamp(2, 5) as u32, g.variant, g.trig),
        5 => make_tiny_church_openbox(g.k % 3, g.s % 3, g.variant % 3, g.trig),
        6 => make_mutrec_openbox(g.k.clamp(2, 5) as u32, g.s.clamp(2, 5) as u32, (g.variant & 1) == 1, g.trig),
        7 => make_tribonacci_comb(g.k.clamp(3, 8) as u32, g.s.clamp(2, 6) as u32, (g.variant & 1) == 1, g.trig),
        8 => make_blocked_g_openbox(g.k.clamp(2, 5) as u32, g.s.clamp(2, 5) as u32, g.trig),
        _ => make_church_power_barrier(g.k.clamp(2, 7) as u32, g.variant, g.trig),
    };
    let tm = match g.wrap % 8 {
        0 => base,
        1 => app(comb_d(), base),
        2 => app(comb_c2(), base),
        3 => app(make_lift_band(2, &base, &comb_i()), comb_i()),
        4 => app(comb_d(), make_lift_band(2, &base, &comb_d())),
        5 => k_ret((g.aux % 3) as u32 + 1, &base),
        6 => app(comb_ut_s509(), base),
        _ => app(lam(app(Term::Var(0), Term::Var(0))), lam(app(lift_db(&base, 1), Term::Var(0)))),
    };
    let nm = format!("dpn_f{}_v{}_k{}s{}_t{}w{}a{}", g.family, g.variant, g.k, g.s, g.trig, g.wrap, g.aux);
    (nm, tm)
}

fn rand_genome(rng: &mut XorShift64) -> SeDpnGenome {
    SeDpnGenome {
        family: rng.gen_range(10) as u8,
        variant: rng.gen_range(12) as u8,
        k: (2 + rng.gen_range(8)) as u8,
        s: (2 + rng.gen_range(6)) as u8,
        trig: rng.gen_range(8) as u8,
        wrap: rng.gen_range(8) as u8,
        aux: rng.gen_range(8) as u8,
    }
}

fn mutate_genome(rng: &mut XorShift64, g: &SeDpnGenome) -> SeDpnGenome {
    let mut ng = g.clone();
    let flips = 1 + rng.gen_range(2);
    for _ in 0..flips {
        match rng.gen_range(7) {
            0 => ng.family = rng.gen_range(10) as u8,
            1 => ng.variant = rng.gen_range(12) as u8,
            2 => ng.k = (2 + rng.gen_range(8)) as u8,
            3 => ng.s = (2 + rng.gen_range(6)) as u8,
            4 => ng.trig = rng.gen_range(8) as u8,
            5 => ng.wrap = rng.gen_range(8) as u8,
            _ => ng.aux = rng.gen_range(8) as u8,
        }
    }
    ng
}

fn gen_random_adversarial_term(rng: &mut XorShift64, depth: u32, budget: usize) -> Term {
    let atoms: [fn() -> Term; 13] = [
        comb_i, comb_d, comb_k, comb_c2, comb_l_op, comb_fc, comb_exp,
        comb_bump_bf1, comb_bump_bf2, comb_ut_s509, make_blocked_g_bump,
        || make_liftband_seed(1), || make_liftband_seed(4),
    ];
    if budget <= 1 {
        if depth > 0 && rng.gen_range(10) < 6 { return Term::Var(rng.gen_range(depth as usize) as u32); }
        return lift_db(&atoms[rng.gen_range(atoms.len())](), depth);
    }
    let r = rng.gen_range(12);
    if depth > 0 && r < 3 { Term::Var(rng.gen_range(depth as usize) as u32) }
    else if r < 6 { lam(gen_random_adversarial_term(rng, depth + 1, budget - 1)) }
    else if r < 10 {
        let b1 = 1 + rng.gen_range(budget - 1);
        let b2 = (budget - 1).saturating_sub(b1).max(1);
        app(gen_random_adversarial_term(rng, depth, b1), gen_random_adversarial_term(rng, depth, b2))
    } else { lift_db(&atoms[rng.gen_range(atoms.len())](), depth) }
}

fn run_phase1_siege(out_path: &str) {
    let t_global = Instant::now();
    let mut rng = XorShift64::new(69042026);
    let mut hash_mismatches: u64 = 0;

    let dpn_variants = [
        Sched::SeDpn,
        Sched::SeDpnLnPa,
        Sched::SeDpnCbv,
        Sched::SeDpnLifoPn,
        Sched::SeDpnLifoAll,
    ];

    // -------------------------------------------------------------------------
    // 1. SCALING LADDERS: `OpenBox2Lam_v3(k=2..10)` & `FibComb_BF(k=3..13)`
    // -------------------------------------------------------------------------
    eprintln!("[P1-1] High-k Scaling Ladders (`OpenBox2Lam_v3(k=2..10)` & `FibComb_BF(k=3..13)`) across `se_dpn` variants...");
    let mut scaling_rows: Vec<RunMetrics> = Vec::new();
    for k in 2..=10u32 {
        let tm = make_open_box_v3(k, k, 0, 0);
        let ms = if k <= 6 { 2200 } else if k <= 8 { 4200 } else { 7500 };
        let cap = if k <= 7 { 500_000 } else { 700_000 };
        let scheds: &[Sched] = if k <= 6 { &dpn_variants } else { &[Sched::SeDpn, Sched::SeDpnLnPa] };
        for &sc in scheds {
            let m2 = run_term(&format!("OpenBox2Lam_v3(k={})", k), "Scale_OpenBox_v3", &tm, QMode::HighRayClamp, sc, ms, cap, k <= 6);
            if k <= 5 {
                let m0 = run_term(&format!("OpenBox2Lam_v3(k={})", k), "Scale_OpenBox_v3_M0", &tm, QMode::Baseline, sc, ms, cap, false);
                if !m0.aborted && !m2.aborted && m0.u_steps == m2.u_steps && m0.pn_hash != m2.pn_hash { hash_mismatches += 1; }
            }
            if sc == Sched::SeDpn {
                eprintln!("  OpenBox2Lam_v3(k={:2}) [se_dpn] u={:4} ab={} pn={:4} STR={}(pn={}) 1Q={:3}(pn={}) W={:4} @st={}",
                    k, m2.u_steps, m2.aborted, m2.pn_steps, m2.d_strahler_1q, m2.pn_strahler, m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.w_table, m2.max_str_step);
            }
            scaling_rows.push(m2);
        }
    }
    for k in 3..=13u32 {
        let tm = make_fib_comb(k, k.min(10), 0, 2, 0);
        let ms = 1600 + (k as usize) * 260;
        let cap = 500_000;
        let scheds: &[Sched] = if k <= 10 { &dpn_variants } else { &[Sched::SeDpn, Sched::SeDpnLnPa, Sched::SeDpnLifoPn] };
        for &sc in scheds {
            let m2 = run_term(&format!("FibComb_BF(k={})", k), "Scale_FibComb", &tm, QMode::HighRayClamp, sc, ms, cap, k <= 11);
            if k <= 8 {
                let m0 = run_term(&format!("FibComb_BF(k={})", k), "Scale_FibComb_M0", &tm, QMode::Baseline, sc, ms, cap, false);
                if !m0.aborted && !m2.aborted && m0.u_steps == m2.u_steps && m0.pn_hash != m2.pn_hash { hash_mismatches += 1; }
            }
            if sc == Sched::SeDpn {
                eprintln!("  FibComb_BF(k={:2})     [se_dpn] u={:4} ab={} pn={:4} STR={}(pn={}) 1Q={:3}(pn={}) W={:4} @st={}",
                    k, m2.u_steps, m2.aborted, m2.pn_steps, m2.d_strahler_1q, m2.pn_strahler, m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.w_table, m2.max_str_step);
            }
            scaling_rows.push(m2);
        }
    }

    // -------------------------------------------------------------------------
    // 2. CURATED SURGICAL `se_dpn` ATTACKS ACROSS ALL 5 `se_dpn` VARIANTS!
    // -------------------------------------------------------------------------
    eprintln!("[P1-2] Curated Surgical `se_dpn` Attack Matrix (10 families x 5 `se_dpn` ordering variants)...");
    let mut curated_rows: Vec<RunMetrics> = Vec::new();
    let curated_terms: Vec<(String, String, Term)> = vec![
        ("FibOpenBox(k=4,v0,t0)".into(), "Cur_FibOpenBox".into(), make_fib_open_box(4, 4, 0, 0)),
        ("FibOpenBox(k=5,v0,t0)".into(), "Cur_FibOpenBox".into(), make_fib_open_box(5, 5, 0, 0)),
        ("FibOpenBox(k=6,v0,t0)".into(), "Cur_FibOpenBox".into(), make_fib_open_box(6, 5, 0, 0)),
        ("FibOpenBox(k=5,v1,t0)".into(), "Cur_FibOpenBox".into(), make_fib_open_box(5, 5, 1, 0)),
        ("FibOpenBox(k=5,v2,t5)".into(), "Cur_FibOpenBox".into(), make_fib_open_box(5, 5, 2, 5)),
        ("FibOpenBox(k=6,v3,t1)".into(), "Cur_FibOpenBox".into(), make_fib_open_box(6, 5, 3, 1)),
        ("OpenBox3Lam(k=4,v0,t0)".into(), "Cur_OpenBox3Lam".into(), make_open_box_mlam(4, 4, 4, 0, 0)),
        ("OpenBox3Lam(k=5,v0,t0)".into(), "Cur_OpenBox3Lam".into(), make_open_box_mlam(5, 5, 4, 0, 0)),
        ("OpenBox3Lam(k=4,v1,t0)".into(), "Cur_OpenBox3Lam".into(), make_open_box_mlam(4, 4, 4, 1, 0)),
        ("OpenBox3Lam(k=4,v2,t0)".into(), "Cur_OpenBox3Lam".into(), make_open_box_mlam(4, 4, 4, 2, 0)),
        ("OpenBox3Lam(k=4,v4,t5)".into(), "Cur_OpenBox3Lam".into(), make_open_box_mlam(4, 4, 4, 4, 5)),
        ("OpenBox4Lam(k=4,v0,t0)".into(), "Cur_OpenBox4Lam".into(), make_open_box_mlam(4, 4, 5, 0, 0)),
        ("DoubleRecurOpenBox(k=4,v0)".into(), "Cur_DoubleRecur".into(), make_double_recur_openbox(4, 4, 0, 0)),
        ("DoubleRecurOpenBox(k=4,v3)".into(), "Cur_DoubleRecur".into(), make_double_recur_openbox(4, 4, 3, 0)),
        ("DoubleRecurOpenBox(k=4,v6)".into(), "Cur_DoubleRecur".into(), make_double_recur_openbox(4, 4, 6, 0)),
        ("DoubleRecurOpenBox(k=4,v7)".into(), "Cur_DoubleRecur".into(), make_double_recur_openbox(4, 4, 7, 5)),
        ("LiftBand2_OpenBox_v3(k=4)".into(), "Cur_LB2_OpenBox".into(), make_open_box_v3(4, 4, 4, 0)),
        ("LiftBand2_OpenBox_v3(k=5)".into(), "Cur_LB2_OpenBox".into(), make_open_box_v3(5, 5, 4, 0)),
        ("TinyChurch_OpenBox(k4,s4)".into(), "Cur_TC_OpenBox".into(), make_tiny_church_openbox(1, 1, 0, 0)),
        ("TinyChurch_OpenBox(k8,s8)".into(), "Cur_TC_OpenBox".into(), make_tiny_church_openbox(2, 2, 0, 0)),
        ("FibTinyChurch(k7,s4)".into(), "Cur_FibTC".into(), make_tiny_church_openbox(1, 1, 1, 0)),
        ("FibTinyChurch(k8,s8)".into(), "Cur_FibTC".into(), make_tiny_church_openbox(2, 2, 1, 0)),
        ("TinyChurchMixed_LB2(k8,s8)".into(), "Cur_TCMix_LB2".into(), make_tiny_church_openbox(2, 2, 2, 0)),
        ("ThueMorseOpenBox(k=4)".into(), "Cur_TM_OpenBox".into(), make_mutrec_openbox(4, 4, false, 0)),
        ("BFLW_Signed_OpenBox(k=4)".into(), "Cur_BFLW_OpenBox".into(), make_mutrec_openbox(4, 4, true, 0)),
        ("TribonacciComb(k=6,BF)".into(), "Cur_Trib".into(), make_tribonacci_comb(6, 5, false, 0)),
        ("TribonacciComb(k=7,LB2)".into(), "Cur_Trib".into(), make_tribonacci_comb(7, 5, true, 0)),
        ("BlockedG_OpenBox(k=4,t0)".into(), "Cur_BlkG_OpenBox".into(), make_blocked_g_openbox(4, 4, 0)),
        ("BlockedG_OpenBox(k=4,t6)".into(), "Cur_BlkG_OpenBox".into(), make_blocked_g_openbox(4, 4, 6)),
        ("ChurchPowerBarrier_Fib(k=7,v4)".into(), "Cur_CPB".into(), make_church_power_barrier(7, 4, 0)),
        ("ChurchPowerBarrier_OB(k=4,v5)".into(), "Cur_CPB".into(), make_church_power_barrier(4, 5, 0)),
        ("ChurchPowerBarrier_OB(k=4,v9)".into(), "Cur_CPB".into(), make_church_power_barrier(4, 9, 5)),
    ];
    for (nm, vec_tag, tm) in &curated_terms {
        for &sc in &dpn_variants {
            let m2 = run_term(nm, vec_tag, tm, QMode::HighRayClamp, sc, 1400, 220_000, true);
            if sc == Sched::SeDpn {
                let m0 = run_term(nm, vec_tag, tm, QMode::Baseline, sc, 1400, 220_000, false);
                if !m0.aborted && !m2.aborted && m0.u_steps == m2.u_steps && m0.pn_hash != m2.pn_hash { hash_mismatches += 1; }
            }
            if m2.d_strahler_1q >= 2 || m2.w_table >= 80 {
                eprintln!("  [CUR HIT] {:30} [{:14}] u={:4} pn={:3} STR={}(pn={}) 1Q={:3}(pn={:2}) W={:4} @st={}",
                    m2.name, m2.sched, m2.u_steps, m2.pn_steps, m2.d_strahler_1q, m2.pn_strahler,
                    m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.w_table, m2.max_str_step);
            }
            curated_rows.push(m2);
        }
    }

    // -------------------------------------------------------------------------
    // 3. `>= 6,500` UNIQUE EVOLUTIONARY + RANDOM SIEGE TARGETING `se_dpn + Mode 2`!
    // -------------------------------------------------------------------------
    eprintln!("[P1-3] Launching 6,500+ Unique Evolutionary + Random Siege Targeting `se_dpn + Mode 2`...");
    let mut seen_dpn: HashSet<Term> = HashSet::with_capacity(8192);
    let mut seen_lnpa: HashSet<Term> = HashSet::with_capacity(2048);
    let mut hist_evo_str: HashMap<u32, u64> = HashMap::new();
    let mut hist_evo_w: HashMap<u32, u64> = HashMap::new();
    let mut hist_evo_lnpa: HashMap<u32, u64> = HashMap::new();
    let mut hist_rnd: HashMap<u32, u64> = HashMap::new();

    // 3A: 3,500 Evo runs maximizing `(D_strahler_1Q, pn_strahler, max_1q_pn_miss, W_table)` on `se_dpn + Mode 2`
    let t_3a = Instant::now();
    let mut evo_str_n = 0usize;
    let mut beam_str: Vec<((u32, u32, u64, u64), SeDpnGenome, RunMetrics)> = Vec::new();
    for gen in 0..220 {
        if evo_str_n >= 3500 { break; }
        let mut cands = Vec::with_capacity(220);
        if gen == 0 {
            for _ in 0..350 { cands.push(rand_genome(&mut rng)); }
        } else {
            for idx in 0..beam_str.len().min(25) {
                for _ in 0..4 { cands.push(mutate_genome(&mut rng, &beam_str[idx].1)); }
            }
            for _ in 0..110 { cands.push(rand_genome(&mut rng)); }
        }
        for g in cands {
            if evo_str_n >= 3500 { break; }
            let (nm, tm) = build_sedpn_attack(&g);
            if ast_size(&tm) > 420 || !seen_dpn.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "Evo_SeDpn_MaxSTR", &tm, QMode::HighRayClamp, Sched::SeDpn, 900, 75_000, false);
            evo_str_n += 1;
            *hist_evo_str.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.pn_strahler, m.max_1q_pn_miss, m.w_table);
            if beam_str.len() < 25 || fit > beam_str.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                beam_str.push((fit, g, mc));
                beam_str.sort_by(|a, b| b.0.cmp(&a.0));
                if beam_str.len() > 25 { beam_str.truncate(25); }
            }
        }
    }
    eprintln!("  [3A Evo-se_dpn MaxSTR Done] n={} hist_STR={:?} top1={:?} ({:.2}s)",
        evo_str_n, hist_evo_str, beam_str.first().map(|x| (&x.2.name, x.0)), t_3a.elapsed().as_secs_f64());

    // 3B: 1,500 Evo runs maximizing `(W_table, D_strahler_1Q, max_1q_gate_miss)` on `se_dpn + Mode 2`
    let t_3b = Instant::now();
    let mut evo_w_n = 0usize;
    let mut beam_w: Vec<((u64, u32, u64), SeDpnGenome, RunMetrics)> = Vec::new();
    for gen in 0..140 {
        if evo_w_n >= 1500 { break; }
        let mut cands = Vec::with_capacity(200);
        if gen == 0 {
            for _ in 0..250 { cands.push(rand_genome(&mut rng)); }
        } else {
            for idx in 0..beam_w.len().min(20) {
                for _ in 0..4 { cands.push(mutate_genome(&mut rng, &beam_w[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_genome(&mut rng)); }
        }
        for g in cands {
            if evo_w_n >= 1500 { break; }
            let (nm, tm) = build_sedpn_attack(&g);
            if ast_size(&tm) > 420 || !seen_dpn.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "Evo_SeDpn_MaxW", &tm, QMode::HighRayClamp, Sched::SeDpn, 950, 75_000, false);
            evo_w_n += 1;
            *hist_evo_w.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.w_table, m.d_strahler_1q, m.max_1q_gate_miss);
            if beam_w.len() < 20 || fit > beam_w.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                beam_w.push((fit, g, mc));
                beam_w.sort_by(|a, b| b.0.cmp(&a.0));
                if beam_w.len() > 20 { beam_w.truncate(20); }
            }
        }
    }
    eprintln!("  [3B Evo-se_dpn MaxW   Done] n={} hist_STR={:?} top1={:?} ({:.2}s)",
        evo_w_n, hist_evo_w, beam_w.first().map(|x| (&x.2.name, x.0)), t_3b.elapsed().as_secs_f64());

    // 3C: 1,000 Evo runs maximizing `(D_strahler_1Q, pn_strahler, max_1q_pn_miss, W_table)` on `se_dpn_lnpa + Mode 2`
    let t_3c = Instant::now();
    let mut evo_lnpa_n = 0usize;
    let mut beam_lnpa: Vec<((u32, u32, u64, u64), SeDpnGenome, RunMetrics)> = Vec::new();
    for gen in 0..100 {
        if evo_lnpa_n >= 1000 { break; }
        let mut cands = Vec::with_capacity(200);
        if gen == 0 {
            for _ in 0..220 { cands.push(rand_genome(&mut rng)); }
        } else {
            for idx in 0..beam_lnpa.len().min(20) {
                for _ in 0..4 { cands.push(mutate_genome(&mut rng, &beam_lnpa[idx].1)); }
            }
            for _ in 0..90 { cands.push(rand_genome(&mut rng)); }
        }
        for g in cands {
            if evo_lnpa_n >= 1000 { break; }
            let (nm, tm) = build_sedpn_attack(&g);
            if ast_size(&tm) > 420 || !seen_lnpa.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "Evo_SeDpnLnPa_MaxSTR", &tm, QMode::HighRayClamp, Sched::SeDpnLnPa, 900, 75_000, false);
            evo_lnpa_n += 1;
            *hist_evo_lnpa.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.pn_strahler, m.max_1q_pn_miss, m.w_table);
            if beam_lnpa.len() < 20 || fit > beam_lnpa.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                beam_lnpa.push((fit, g, mc));
                beam_lnpa.sort_by(|a, b| b.0.cmp(&a.0));
                if beam_lnpa.len() > 20 { beam_lnpa.truncate(20); }
            }
        }
    }
    eprintln!("  [3C Evo-se_dpn_lnpa    Done] n={} hist_STR={:?} top1={:?} ({:.2}s)",
        evo_lnpa_n, hist_evo_lnpa, beam_lnpa.first().map(|x| (&x.2.name, x.0)), t_3c.elapsed().as_secs_f64());

    // 3D: 500 Random Adversarial-Atom ASTs on `se_dpn + Mode 2`
    let mut rnd_n = 0usize; let mut att = 0usize;
    while rnd_n < 500 && att < 15_000 {
        att += 1;
        let bud = 6 + rng.gen_range(24);
        let tm = gen_random_adversarial_term(&mut rng, 0, bud);
        let asz = ast_size(&tm);
        if asz < 6 || asz > 180 || !seen_dpn.insert(tm.clone()) { continue; }
        let m = run_term(&format!("rnd_dpn_{}", rnd_n), "Rnd_SeDpn", &tm, QMode::HighRayClamp, Sched::SeDpn, 700, 60_000, false);
        rnd_n += 1;
        *hist_rnd.entry(m.d_strahler_1q).or_insert(0) += 1;
    }

    // -------------------------------------------------------------------------
    // 4. DEEP CROSS-VARIANT RE-EVALUATION OF TOP CHAMPIONS (1,800 STEPS + M0/M2 HASH PARITY!)
    // -------------------------------------------------------------------------
    let mut deep_champs: Vec<RunMetrics> = Vec::new();
    let mut seen_champ_db: HashSet<String> = HashSet::new();
    let mut push_deep = |m: &RunMetrics| {
        if !m.term_db.is_empty() && seen_champ_db.insert(m.term_db.clone()) {
            let tm = parse_py_json_term(&m.term_db).unwrap();
            for &sc in &dpn_variants {
                let m0 = run_term(&m.name, "DeepChamp_M0", &tm, QMode::Baseline, sc, 1600, 350_000, false);
                let m2 = run_term(&m.name, "DeepChamp_M2", &tm, QMode::HighRayClamp, sc, 1600, 350_000, true);
                if !m0.aborted && !m2.aborted && m0.u_steps == m2.u_steps && m0.pn_hash != m2.pn_hash { hash_mismatches += 1; }
                deep_champs.push(m2);
            }
        }
    };
    for (_, _, m) in beam_str.iter().take(12) { push_deep(m); }
    for (_, _, m) in beam_w.iter().take(8) { push_deep(m); }
    for (_, _, m) in beam_lnpa.iter().take(8) { push_deep(m); }

    // Aggregate per-schedule maxima
    let mut sched_max_str: HashMap<String, u32> = HashMap::new();
    let mut sched_max_pn_str: HashMap<String, u32> = HashMap::new();
    let mut sched_max_1q: HashMap<String, u64> = HashMap::new();
    let mut sched_max_pn_1q: HashMap<String, u64> = HashMap::new();
    let mut sched_max_w: HashMap<String, u64> = HashMap::new();
    let mut sched_str_ge3: HashMap<String, u64> = HashMap::new();

    let mut upd = |m: &RunMetrics| {
        if m.qmode == 2 {
            let e_s = sched_max_str.entry(m.sched.clone()).or_insert(0); if m.d_strahler_1q > *e_s { *e_s = m.d_strahler_1q; }
            let e_ps = sched_max_pn_str.entry(m.sched.clone()).or_insert(0); if m.pn_strahler > *e_ps { *e_ps = m.pn_strahler; }
            let e_q = sched_max_1q.entry(m.sched.clone()).or_insert(0); if m.max_1q_gate_miss > *e_q { *e_q = m.max_1q_gate_miss; }
            let e_pq = sched_max_pn_1q.entry(m.sched.clone()).or_insert(0); if m.max_1q_pn_miss > *e_pq { *e_pq = m.max_1q_pn_miss; }
            let e_w = sched_max_w.entry(m.sched.clone()).or_insert(0); if m.w_table > *e_w { *e_w = m.w_table; }
            if m.d_strahler_1q >= 3 { *sched_str_ge3.entry(m.sched.clone()).or_insert(0) += 1; }
        }
    };
    for r in scaling_rows.iter().chain(curated_rows.iter()).chain(deep_champs.iter()) { upd(r); }
    for (_, _, r) in &beam_str { upd(r); }
    for (_, _, r) in &beam_w { upd(r); }
    for (_, _, r) in &beam_lnpa { upd(r); }
    for (&k, &v) in &hist_evo_str { if k >= 3 { *sched_str_ge3.entry("se_dpn".into()).or_insert(0) += v; } }
    for (&k, &v) in &hist_evo_w { if k >= 3 { *sched_str_ge3.entry("se_dpn".into()).or_insert(0) += v; } }
    for (&k, &v) in &hist_rnd { if k >= 3 { *sched_str_ge3.entry("se_dpn".into()).or_insert(0) += v; } }
    for (&k, &v) in &hist_evo_lnpa { if k >= 3 { *sched_str_ge3.entry("se_dpn_lnpa".into()).or_insert(0) += v; } }

    let total_evo_rnd = evo_str_n + evo_w_n + evo_lnpa_n + rnd_n;
    let total_mode2_runs = scaling_rows.len() + curated_rows.len() + deep_champs.len() + total_evo_rnd;

    eprintln!("\n[PHASE 1 RUST SUMMARY] total_mode2_runs={} (evo+rnd={}) | M0/M2 hash mismatches={} | {:.2}s",
        total_mode2_runs, total_evo_rnd, hash_mismatches, t_global.elapsed().as_secs_f64());
    for sc in ["se_dpn", "se_dpn_lnpa", "se_dpn_cbv", "se_dpn_lifopn", "se_dpn_lifoall"] {
        eprintln!("  sched={:15} | max_STR={:2} (pn={:2}) | max_1Q={:4} (pn={:3}) | max_W={:4} | STR>=3 count={}",
            sc,
            sched_max_str.get(sc).copied().unwrap_or(0),
            sched_max_pn_str.get(sc).copied().unwrap_or(0),
            sched_max_1q.get(sc).copied().unwrap_or(0),
            sched_max_pn_1q.get(sc).copied().unwrap_or(0),
            sched_max_w.get(sc).copied().unwrap_or(0),
            sched_str_ge3.get(sc).copied().unwrap_or(0));
    }

    // Write structured JSON
    let f = File::create(out_path).expect("create json");
    let mut w = BufWriter::new(f);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"total_mode2_runs\": {},", total_mode2_runs).unwrap();
    writeln!(w, "  \"total_evo_rnd_runs\": {},", total_evo_rnd).unwrap();
    writeln!(w, "  \"evo_str_n\": {}, \"evo_w_n\": {}, \"evo_lnpa_n\": {}, \"rnd_n\": {},", evo_str_n, evo_w_n, evo_lnpa_n, rnd_n).unwrap();
    writeln!(w, "  \"m0_m2_hash_mismatches\": {},", hash_mismatches).unwrap();
    writeln!(w, "  \"wall_s\": {:.3},", t_global.elapsed().as_secs_f64()).unwrap();

    let write_hist = |w: &mut BufWriter<File>, key: &str, h: &HashMap<u32, u64>| {
        let mut ks: Vec<u32> = h.keys().copied().collect(); ks.sort_unstable();
        write!(w, "  \"{}\": {{", key).unwrap();
        for (i, k) in ks.iter().enumerate() { if i > 0 { write!(w, ", ").unwrap(); } write!(w, "\"{}\": {}", k, h[k]).unwrap(); }
        writeln!(w, "}},").unwrap();
    };
    write_hist(&mut w, "hist_evo_str", &hist_evo_str);
    write_hist(&mut w, "hist_evo_w", &hist_evo_w);
    write_hist(&mut w, "hist_evo_lnpa", &hist_evo_lnpa);
    write_hist(&mut w, "hist_rnd", &hist_rnd);

    write!(w, "  \"per_sched_summary\": {{").unwrap();
    for (idx, sc) in ["se_dpn", "se_dpn_lnpa", "se_dpn_cbv", "se_dpn_lifopn", "se_dpn_lifoall"].iter().enumerate() {
        if idx > 0 { write!(w, ", ").unwrap(); }
        write!(w, "\"{}\": {{\"max_STR\": {}, \"max_pn_STR\": {}, \"max_1Q\": {}, \"max_pn_1Q\": {}, \"max_W\": {}, \"str_ge3_count\": {}}}",
            sc,
            sched_max_str.get(*sc).copied().unwrap_or(0),
            sched_max_pn_str.get(*sc).copied().unwrap_or(0),
            sched_max_1q.get(*sc).copied().unwrap_or(0),
            sched_max_pn_1q.get(*sc).copied().unwrap_or(0),
            sched_max_w.get(*sc).copied().unwrap_or(0),
            sched_str_ge3.get(*sc).copied().unwrap_or(0)).unwrap();
    }
    writeln!(w, "}},").unwrap();

    let write_arr = |w: &mut BufWriter<File>, key: &str, rows: &[RunMetrics], comma: bool| {
        writeln!(w, "  \"{}\": [", key).unwrap();
        for (i, m) in rows.iter().enumerate() {
            write!(w, "    {}", metrics_to_json(m)).unwrap();
            if i + 1 < rows.len() { writeln!(w, ",").unwrap(); } else { writeln!(w).unwrap(); }
        }
        writeln!(w, "  ]{}", if comma { "," } else { "" }).unwrap();
    };
    write_arr(&mut w, "scaling_ladders", &scaling_rows, true);
    write_arr(&mut w, "curated_matrix", &curated_rows, true);
    let bs_rows: Vec<RunMetrics> = beam_str.into_iter().take(15).map(|x| x.2).collect();
    let bw_rows: Vec<RunMetrics> = beam_w.into_iter().take(15).map(|x| x.2).collect();
    let bl_rows: Vec<RunMetrics> = beam_lnpa.into_iter().take(15).map(|x| x.2).collect();
    write_arr(&mut w, "evo_se_dpn_str_top15", &bs_rows, true);
    write_arr(&mut w, "evo_se_dpn_w_top15", &bw_rows, true);
    write_arr(&mut w, "evo_se_dpn_lnpa_top15", &bl_rows, true);
    write_arr(&mut w, "deep_champions_cross_variant", &deep_champs, false);
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 6 && args[1] == "--verify" {
        let tm = parse_py_json_term(&args[2]).expect("parse term");
        let qm: u8 = args[3].parse().unwrap();
        let sched = Sched::from_str(&args[4]);
        let ms: usize = args[5].parse().unwrap();
        let cap: u64 = if args.len() >= 7 { args[6].parse().unwrap() } else { 1_000_000 };
        let m = run_term("verify", "verify", &tm, QMode::from_u8(qm), sched, ms, cap, false);
        println!("{}", metrics_to_json(&m));
    } else {
        let out_path = if args.len() >= 3 && args[1] == "--out" { args[2].clone() } else { "rust_phase1_se_dpn.json".into() };
        run_phase1_siege(&out_path);
    }
}
