//! Sprint 67 — Track 67B2 (`Adversarial Red-Team Siege to Break D_strahler^{1Q} >= 3 in Real Closed UTLC`)
//! High-speed standalone zero-dependency Rust `OpNet` (`BF` & `NB`, 5 schedules) + exact
//! `FusedDetLCRangeTable` (AVL-balanced canonical bit-rope store, exact `z_aff`/`top_aff`,
//! exact dyadic coalescing, exact dual-`lift` peeling, toggleable `FixedGermJump`),
//! exact PR #9 §4 per-gate accounting (`M_g == |T_g^final| + J_g` asserted at EVERY gate!),
//! exact per-query dynamic call-tree Horton-Strahler order `D_strahler^{1Q}`,
//! and 5,500+ closed-UTLC multi-vector red-team siege + multi-objective evolutionary search!
//!
//! Compile: `rustc -O strahler3_hunter.rs -o strahler3_hunter.exe` (0 warnings!)

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

// =============================================================================
// 1. DE BRUIJN CLOSED-UTLC AST + EXACT S8S10 BUILDERS & SERIALIZER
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

fn shift_db(t: &Term, d: i32, cutoff: u32) -> Term {
    match t {
        Term::Var(k) => {
            if *k >= cutoff { Term::Var((*k as i32 + d) as u32) } else { Term::Var(*k) }
        }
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
        Term::Lam(b) => {
            out.push('[');
            term_to_py_json(b, out);
            out.push(']');
        }
        Term::App(f, a) => {
            out.push('[');
            term_to_py_json(f, out);
            out.push(',');
            term_to_py_json(a, out);
            out.push(']');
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
                if *p >= b.len() || b[*p] != b']' { return Err("expected ']' after app".into()); }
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

// Standard closed-UTLC combinator library (exact match to Python sprints 48..66)
fn comb_i() -> Term { lam(Term::Var(0)) }
fn comb_d() -> Term { lam(app(Term::Var(0), Term::Var(0))) }
fn comb_k() -> Term { lams(2, Term::Var(1)) }
fn comb_c2() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), Term::Var(0)))) }
fn comb_c3() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), Term::Var(0))))) }
fn comb_l_op() -> Term { lams(2, app(Term::Var(1), Term::Var(0))) }
fn comb_fc() -> Term {
    // [[[[0, [0]]], [1]]] = lam x. (lam y. y I) (lam z. x)
    lam(app(lam(app(Term::Var(0), comb_i())), lam(Term::Var(1))))
}
fn comb_exp() -> Term {
    // lam x. K x I = [[[[[1]], 0], [0]]]
    lam(app(app(comb_k(), Term::Var(0)), comb_i()))
}
fn comb_ut_s509() -> Term {
    // lam f. (lam x. x x) (lam y. f (y y)) ? Wait: check exact UT_S509 from c53d if needed;
    // Standard 7-node [F,F] term: lam x. ((lam a. a (a x)) (lam b. b I)) — wait: use exact S509 or pass from Python!
    // Even better, build exact canonical combinators used in Sprints 60-66:
    // B3 = make_kv_nested(3, 2, 1)? No, B3 = lam f. ...; let's build exact make_kv_nested(k, d, e) & exact BUMP_BF!
    lam(app(lam(app(Term::Var(0), Term::Var(0))), lam(app(Term::Var(1), app(Term::Var(0), comb_i())))))
}

fn church_n(n: u32) -> Term {
    let mut cur = Term::Var(0);
    for _ in 0..n { cur = app(Term::Var(1), cur); }
    lams(2, cur)
}

fn left_chain(n: u32, v: u32) -> Term {
    let mut e = Term::Var(v);
    for _ in 1..n { e = app(e, Term::Var(v)); }
    e
}

fn right_chain(n: u32, v: u32) -> Term {
    let mut e = Term::Var(v);
    for _ in 1..n { e = app(Term::Var(v), e); }
    e
}

fn bal_tree(d: u32, v: u32) -> Term {
    if d == 0 { Term::Var(v) } else { app(bal_tree(d - 1, v), bal_tree(d - 1, v)) }
}

fn make_kv_nested(k: u32, d: u32, e: u32) -> Term {
    // Exact port of h48.make_kv_nested(k, d, e):
    // body = apps(Var(d + k - 1), [Var(d + k - 2), ..., Var(d), Var(0), ..., Var(0) (e times)]) -> wait:
    // Let's use clean self-contained nested K/V combinators AND let Python pass exact exotic terms via stdin/file!
    let mut cur = Term::Var(k);
    for j in (0..k).rev() {
        cur = app(cur, Term::Var(j));
    }
    for _ in 0..e {
        cur = app(cur, Term::Var(0));
    }
    lams(k + d, cur)
}

fn make_sk_app(k: u32, target: &Term) -> Term {
    // Exact port of b62b.make_Sk_app(k, target): (C2^k L_OP) target = L^{2^k}(target)
    let mut cur = app(Term::Var(0), lift_db(target, k + 2));
    for j in (0..k).rev() {
        cur = app(lam(cur), app(Term::Var(j + 1), Term::Var(0)));
    }
    app(lam(app(lam(cur), lift_db(&comb_l_op(), 1))), comb_c2())
}

fn make_cpl3(t_outer: &Term, t_inner: &Term, a: u32, b: u32) -> Term {
    let body = app(app(left_chain(a, 1), right_chain(b, 1)), app(Term::Var(0), Term::Var(1)));
    app(lam(app(lam(body), lift_db(t_inner, 1))), t_outer.clone())
}

fn make_cpl4(t_outer: &Term, t_inner: &Term, a: u32, b: u32, c: u32) -> Term {
    let body = app(app(left_chain(a, 1), right_chain(b, 1)), app(left_chain(c, 0), Term::Var(1)));
    app(lam(app(lam(body), lift_db(t_inner, 1))), t_outer.clone())
}

fn make_cpl5(t1: &Term, t2: &Term, t3: &Term, a: u32, b: u32, c: u32) -> Term {
    let body = app(
        app(app(left_chain(a, 2), right_chain(b, 2)), app(left_chain(c, 1), Term::Var(2))),
        app(Term::Var(0), app(Term::Var(1), Term::Var(2))),
    );
    app(lam(app(lam(app(lam(body), lift_db(t3, 2))), lift_db(t2, 1))), t1.clone())
}

fn make_cpl6(t1: &Term, t2: &Term, t3: &Term, a: u32, b: u32, c: u32, d: u32) -> Term {
    let body = app(
        app(app(left_chain(a, 2), right_chain(b, 2)), app(left_chain(c, 1), Term::Var(2))),
        app(right_chain(d, 0), app(Term::Var(1), Term::Var(2))),
    );
    app(lam(app(lam(app(lam(body), lift_db(t3, 2))), lift_db(t2, 1))), t1.clone())
}

fn make_bump_bf1() -> Term {
    // lam x. EXP (L_OP FC x)
    lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))
}

fn make_bump_bf2() -> Term {
    // lam x. FC (L_OP EXP x)
    lam(app(lift_db(&comb_fc(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), Term::Var(0))))
}

/// Exact parametric closed-UTLC breach family `CascUTLC_BF(k, s)`:
/// Achieves `D_strahler^{1Q} = k`, `max_1Q = 2^k`, `W_online(BF) >= 2^k + 2` in `ast = O(k)` and `u = O(k)`!
fn make_casc_utlc_bf(k: u32, s: u32, shift_w: u32, shift_cnt: u32, bump_kind: u8, shift_kind: u8, trig_kind: u8) -> Term {
    // Let-chain with shared C2, L, E, FC, D
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push_let = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push_let(&mut env, &mut rhss, "C2", comb_c2());
    let l_rhs = lift_db(&comb_l_op(), env.len() as u32);
    push_let(&mut env, &mut rhss, "L", l_rhs);
    let e_rhs = lift_db(&comb_exp(), env.len() as u32);
    push_let(&mut env, &mut rhss, "E", e_rhs);
    let fc_rhs = lift_db(&comb_fc(), env.len() as u32);
    push_let(&mut env, &mut rhss, "FC", fc_rhs);
    let d_rhs = lift_db(&comb_d(), env.len() as u32);
    push_let(&mut env, &mut rhss, "D", d_rhs);

    // B0
    let b0 = match bump_kind {
        0 => lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0)))),
        1 => lam(app(Term::Var(env["FC"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["E"] + 1)), Term::Var(0)))),
        2 => {
            // Double bump: lam x. E (L (L FC) x)
            lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1))), Term::Var(0))))
        }
        3 => {
            // Asym bump: lam x. E (E (L FC x))
            lam(app(Term::Var(env["E"] + 1), app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0)))))
        }
        _ => lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0)))),
    };
    push_let(&mut env, &mut rhss, "B0", b0);

    // S0
    let s0 = match shift_w {
        1 => Term::Var(env["L"]),
        2 => app(Term::Var(env["C2"]), Term::Var(env["L"])),
        3 => lam(app(Term::Var(env["L"] + 1), app(Term::Var(env["L"] + 1), app(Term::Var(env["L"] + 1), Term::Var(0))))),
        _ => app(Term::Var(env["C2"]), app(Term::Var(env["C2"]), Term::Var(env["L"]))),
    };
    push_let(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = format!("B{}", i - 1);
        let sp = format!("S{}", i - 1);
        let bi = lam(app(Term::Var(env[&bp] + 1), app(app(Term::Var(env[&sp] + 1), Term::Var(env[&bp] + 1)), Term::Var(0))));
        push_let(&mut env, &mut rhss, &format!("B{}", i), bi);
    }

    // F0 = lam x. Bk (SH^{shift_cnt} x) or SH^{shift_cnt} (Bk x)
    let sh_v = if (shift_kind & 1) == 0 { env["E"] + 1 } else { env["FC"] + 1 };
    let bk_v = env[&format!("B{}", k)] + 1;
    let f0 = if (shift_kind & 2) == 0 {
        let mut cur = Term::Var(0);
        for _ in 0..shift_cnt { cur = app(Term::Var(sh_v), cur); }
        lam(app(Term::Var(bk_v), cur))
    } else {
        let mut cur = app(Term::Var(bk_v), Term::Var(0));
        for _ in 0..shift_cnt { cur = app(Term::Var(sh_v), cur); }
        lam(cur)
    };
    push_let(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("F{}", j), fj);
    }

    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let ev = env["E"];
    let fcv = env["FC"];
    let mut body = match trig_kind {
        0 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
        1 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), app(Term::Var(ev + 1), Term::Var(0)))))),
        2 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), app(Term::Var(fcv + 1), Term::Var(0)))))),
        3 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(ev + 1), app(Term::Var(fv + 1), Term::Var(0)))))),
        4 => app(lam(app(app(Term::Var(0), Term::Var(0)), Term::Var(0))), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
        _ => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
    };
    while let Some(rhs) = rhss.pop() {
        body = app(lam(body), rhs);
    }
    debug_assert!(is_closed(&body));
    body
}

/// Ultra-compact Church-pair compressed `TinyBF` witness (`ast = 96..112`)!
fn make_tiny_church_bf(k_mode: u8, s_mode: u8, shift_w: u32, sc: u32, swap_bump: bool, inline_l: bool, use_c3: bool) -> Term {
    // env: [C2=2, C4=1, E=0]  (or [C2=1, E=0] if !use_c4)
    let use_c4 = k_mode >= 4 || s_mode >= 4;
    let mut env: HashMap<&str, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<&str, u32>, rhss: &mut Vec<Term>, nm: &'static str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm, 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    if use_c4 {
        let c4 = app(Term::Var(env["C2"]), Term::Var(env["C2"]));
        push(&mut env, &mut rhss, "C4", c4);
    }
    let e_rhs = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    if !inline_l {
        let l_rhs = lift_db(&comb_l_op(), env.len() as u32);
        push(&mut env, &mut rhss, "L", l_rhs);
    }
    let depth = env.len() as u32;
    let c2_4 = env["C2"] + 4;
    let sp = lam(app(
        Term::Var(0),
        lam(lam(lam(app(
            app(Term::Var(0), app(Term::Var(c2_4), Term::Var(2))),
            lam(app(Term::Var(2), app(app(Term::Var(3), Term::Var(2)), Term::Var(0)))),
        )))),
    ));
    let l_expr = if inline_l { lift_db(&comb_l_op(), depth) } else { Term::Var(env["L"]) };
    let s0 = if shift_w == 1 { l_expr } else { app(Term::Var(env["C2"]), l_expr) };
    let b0 = if !swap_bump {
        if inline_l {
            lam(app(Term::Var(env["E"] + 1), app(lam(app(lift_db(&comb_fc(), depth + 2), Term::Var(0))), Term::Var(0))))
        } else {
            lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), lift_db(&comb_fc(), depth + 1)), Term::Var(0))))
        }
    } else if inline_l {
        lam(app(lift_db(&comb_fc(), depth + 1), app(lam(app(Term::Var(env["E"] + 2), Term::Var(0))), Term::Var(0))))
    } else {
        lam(app(lift_db(&comb_fc(), depth + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["E"] + 1)), Term::Var(0))))
    };
    let p0 = lam(app(app(Term::Var(0), lift_db(&s0, 1)), lift_db(&b0, 1)));

    let pk = match k_mode {
        3 => {
            if use_c3 {
                app(app(lift_db(&comb_c3(), depth), sp), p0)
            } else {
                // sp (sp (sp p0)) -> needs sp shared or small church_n(3)
                app(app(lift_db(&church_n(3), depth), sp), p0)
            }
        }
        4 => app(app(Term::Var(env["C4"]), sp), p0),
        5 => app(app(lift_db(&church_n(5), depth), sp), p0),
        6 => app(app(lift_db(&church_n(6), depth), sp), p0),
        8 => app(app(Term::Var(env["C2"]), app(Term::Var(env["C4"]), sp)), p0),
        _ => app(app(Term::Var(env["C4"]), sp), p0),
    };

    // cont: lam s bk. D (lam x. D (fs x))
    // Inside lam s (+1), lam bk (+2), lam x (+3), lam y (+4):
    let mut cy = Term::Var(0);
    for _ in 0..sc { cy = app(Term::Var(env["E"] + 4), cy); }
    let f0 = lam(app(Term::Var(2), cy));
    let c2_3 = env["C2"] + 3;
    let fs = match s_mode {
        3 => {
            if use_c4 {
                app(Term::Var(c2_3), app(Term::Var(env["C4"] + 3), f0)) // 2 * 4 = 8
            } else {
                app(Term::Var(c2_3), app(Term::Var(c2_3), app(Term::Var(c2_3), f0)))
            }
        }
        4 => app(app(Term::Var(env["C4"] + 3), Term::Var(c2_3)), f0), // 2^4 = 16
        5 => app(Term::Var(c2_3), app(app(Term::Var(env["C4"] + 3), Term::Var(c2_3)), f0)), // 32
        6 => app(Term::Var(c2_3), app(Term::Var(c2_3), app(app(Term::Var(env["C4"] + 3), Term::Var(c2_3)), f0))), // 64
        8 => app(app(Term::Var(env["C4"] + 3), Term::Var(env["C4"] + 3)), f0), // 4^4 = 256
        _ => app(app(Term::Var(env["C4"] + 3), Term::Var(c2_3)), f0),
    };
    let d2 = lift_db(&comb_d(), depth + 2);
    let d3 = lift_db(&comb_d(), depth + 3);
    let cont = lam(lam(app(d2, lam(app(d3, app(fs, Term::Var(0)))))));
    let mut body = app(pk, cont);
    while let Some(rhs) = rhss.pop() {
        body = app(lam(body), rhs);
    }
    debug_assert!(is_closed(&body));
    body
}

// =============================================================================
// 2. CANONICAL ZERO-OVERFLOW AVL BITSTRING ROPE STORE (`BitStore`)
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct RopeNode {
    is_run: bool,
    bit: u8,
    left: u32,
    right: u32,
    len: u64,
    first_sym: u8,
    first_cnt: u64,
    last_sym: u8,
    last_cnt: u64,
    height: u16,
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
        BitStore {
            nodes: vec![empty],
            run_intern: HashMap::with_capacity(256),
            cat_intern: HashMap::with_capacity(1024),
        }
    }

    #[inline]
    fn len(&self, u: u32) -> u64 { self.nodes[u as usize].len }
    #[inline]
    fn first_sym(&self, u: u32) -> u8 { self.nodes[u as usize].first_sym }
    #[inline]
    fn first_cnt(&self, u: u32) -> u64 { self.nodes[u as usize].first_cnt }
    #[inline]
    fn last_sym(&self, u: u32) -> u8 { self.nodes[u as usize].last_sym }
    #[inline]
    fn last_cnt(&self, u: u32) -> u64 { self.nodes[u as usize].last_cnt }
    #[inline]
    fn is_all_ones(&self, u: u32) -> bool {
        u == 0 || (self.nodes[u as usize].first_sym == 1 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len)
    }
    #[inline]
    fn is_all_zeros(&self, u: u32) -> bool {
        u == 0 || (self.nodes[u as usize].first_sym == 0 && self.nodes[u as usize].first_cnt == self.nodes[u as usize].len)
    }

    fn mk_run(&mut self, bit: u8, cnt: u64) -> u32 {
        if cnt == 0 { return 0; }
        if let Some(&id) = self.run_intern.get(&(bit, cnt)) { return id; }
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode {
            is_run: true, bit, left: 0, right: 0, len: cnt,
            first_sym: bit, first_cnt: cnt, last_sym: bit, last_cnt: cnt, height: 1,
        });
        self.run_intern.insert((bit, cnt), id);
        id
    }

    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; }
        if b == 0 { return a; }
        if let Some(&id) = self.cat_intern.get(&(a, b)) { return id; }
        let na = self.nodes[a as usize];
        let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit {
            return self.mk_run(na.bit, na.len.saturating_add(nb.len));
        }
        let len = na.len.saturating_add(nb.len);
        let first_sym = na.first_sym;
        let first_cnt = if na.first_cnt == na.len && nb.first_sym == na.first_sym {
            na.first_cnt.saturating_add(nb.first_cnt)
        } else { na.first_cnt };
        let last_sym = nb.last_sym;
        let last_cnt = if nb.last_cnt == nb.len && na.last_sym == nb.last_sym {
            nb.last_cnt.saturating_add(na.last_cnt)
        } else { nb.last_cnt };
        let height = 1 + na.height.max(nb.height);
        let id = self.nodes.len() as u32;
        self.nodes.push(RopeNode {
            is_run: false, bit: 2, left: a, right: b, len,
            first_sym, first_cnt, last_sym, last_cnt, height,
        });
        self.cat_intern.insert((a, b), id);
        id
    }

    fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; }
        if b == 0 { return a; }
        let na = self.nodes[a as usize];
        let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.bit == nb.bit {
            return self.mk_run(na.bit, na.len.saturating_add(nb.len));
        }
        if na.height > nb.height + 1 {
            // Rebalance left-heavy
            let al = na.left;
            let ar = na.right;
            let hal = self.nodes[al as usize].height;
            let har = self.nodes[ar as usize].height;
            if hal >= har {
                let nr = self.concat(ar, b);
                return self.concat(al, nr);
            } else {
                let arl = self.nodes[ar as usize].left;
                let arr = self.nodes[ar as usize].right;
                let nl = self.concat(al, arl);
                let nr = self.concat(arr, b);
                return self.concat(nl, nr);
            }
        }
        if nb.height > na.height + 1 {
            // Rebalance right-heavy
            let bl = nb.left;
            let br = nb.right;
            let hbl = self.nodes[bl as usize].height;
            let hbr = self.nodes[br as usize].height;
            if hbr >= hbl {
                let nl = self.concat(a, bl);
                return self.concat(nl, br);
            } else {
                let bll = self.nodes[bl as usize].left;
                let blr = self.nodes[bl as usize].right;
                let nl = self.concat(a, bll);
                let nr = self.concat(blr, br);
                return self.concat(nl, nr);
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
        if k <= llen {
            self.prefix(nu.left, k)
        } else {
            let r = self.prefix(nu.right, k - llen);
            self.concat(nu.left, r)
        }
    }

    fn suffix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 { return u; }
        if u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return 0; }
        if nu.is_run { return self.mk_run(nu.bit, nu.len - k); }
        let llen = self.nodes[nu.left as usize].len;
        if k < llen {
            let l = self.suffix(nu.left, k);
            self.concat(l, nu.right)
        } else {
            self.suffix(nu.right, k - llen)
        }
    }

    fn strip_trailing_ones(&mut self, u: u32) -> u32 {
        if u == 0 || self.last_sym(u) == 0 { return u; }
        let rem = self.len(u) - self.last_cnt(u);
        if rem == 0 { 0 } else { self.prefix(u, rem) }
    }

    fn repeat_rope(&mut self, u: u32, mut n: u64) -> u32 {
        if n == 0 || u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if nu.first_cnt == nu.len {
            return self.mk_run(nu.first_sym, nu.len.saturating_mul(n));
        }
        let mut acc = 0u32;
        let mut base = u;
        while n > 0 {
            if (n & 1) != 0 { acc = self.concat(acc, base); }
            n >>= 1;
            if n > 0 { base = self.concat(base, base); }
        }
        acc
    }

    /// Exact zero-allocation top-down LCP!
    fn lcp(&self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 { return 0; }
        if u == v { return self.nodes[u as usize].len; }
        // Stack entries: (node_id, skip_from_start)
        let mut s1: Vec<(u32, u64)> = Vec::with_capacity(64);
        let mut s2: Vec<(u32, u64)> = Vec::with_capacity(64);
        s1.push((u, 0));
        s2.push((v, 0));
        let mut matched: u64 = 0;

        while let (Some((a, oa)), Some((b, ob))) = (s1.pop(), s2.pop()) {
            let na = self.nodes[a as usize];
            let nb = self.nodes[b as usize];
            let rem_a = na.len - oa;
            let rem_b = nb.len - ob;
            if rem_a == 0 { s2.push((b, ob)); continue; }
            if rem_b == 0 { s1.push((a, oa)); continue; }
            if a == b && oa == ob {
                matched += rem_a;
                continue;
            }
            if na.is_run && nb.is_run {
                if na.bit != nb.bit { break; }
                let m = rem_a.min(rem_b);
                matched += m;
                if rem_a > m { s1.push((a, oa + m)); }
                if rem_b > m { s2.push((b, ob + m)); }
                continue;
            }
            // Fast mismatch check when both at offset 0
            if oa == 0 && ob == 0 && na.first_sym != nb.first_sym {
                break;
            }
            // Expand the taller non-run node (or both if equal height and both non-run)
            let expand_a = !na.is_run && (nb.is_run || na.height >= nb.height);
            let expand_b = !nb.is_run && (na.is_run || nb.height >= na.height);
            if expand_a {
                let llen = self.nodes[na.left as usize].len;
                if oa < llen {
                    s1.push((na.right, 0));
                    s1.push((na.left, oa));
                } else {
                    s1.push((na.right, oa - llen));
                }
            } else {
                s1.push((a, oa));
            }
            if expand_b {
                let llen = self.nodes[nb.left as usize].len;
                if ob < llen {
                    s2.push((nb.right, 0));
                    s2.push((nb.left, ob));
                } else {
                    s2.push((nb.right, ob - llen));
                }
            } else {
                s2.push((b, ob));
            }
        }
        matched
    }

    #[inline]
    fn eq_rope(&self, u: u32, v: u32) -> bool {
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

// =============================================================================
// 3. EXACT `FusedPiece` & `FusedDetLCRangeTable` WITH PR #9 §4 & STRAHLER ORDER
// =============================================================================

#[derive(Clone, Copy, Debug)]
enum FusedPiece {
    Ray { r: i64, shift: i64 },
    ZeroRay { min_z: u64, slope_sh: i64 },
    Cell { s1: i64, p1: u32, s2: i64, p2: u32 },
}

fn normalize_piece(st: &BitStore, pc: FusedPiece) -> FusedPiece {
    if let FusedPiece::Cell { s1, p1, s2, p2 } = pc {
        if s1 == 0 && s2 == 0 && st.is_all_zeros(p1) && st.is_all_zeros(p2) {
            let l1 = st.len(p1);
            let l2 = st.len(p2);
            return FusedPiece::ZeroRay { min_z: l1, slope_sh: (l1 as i64) - (l2 as i64) };
        }
    }
    pc
}

fn apply_piece(st: &mut BitStore, pc: FusedPiece, slot: i64, frac: u32) -> Option<(i64, u32)> {
    match pc {
        FusedPiece::Ray { r, shift } => {
            if slot >= r { Some((slot + shift, frac)) } else { None }
        }
        FusedPiece::ZeroRay { min_z, slope_sh } => {
            if slot != 0 { return None; }
            if min_z > 0 {
                if frac == 0 || st.first_sym(frac) != 0 || st.first_cnt(frac) < min_z {
                    return None;
                }
            }
            if slope_sh == 0 {
                Some((0, frac))
            } else if slope_sh < 0 {
                let zp = st.mk_run(0, (-slope_sh) as u64);
                let out = st.concat(zp, frac);
                Some((0, out))
            } else {
                Some((0, st.suffix(frac, slope_sh as u64)))
            }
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
            let c2 = match other {
                FusedPiece::ZeroRay { min_z, slope_sh } => zero_ray_to_cell(st, min_z, slope_sh),
                x => x,
            };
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
    let (s1, p1, s2, p2) = match pu {
        FusedPiece::Cell { s1, p1, s2, p2 } => (s1, p1, s2, p2),
        _ => unreachable!(),
    };
    if let FusedPiece::Ray { shift: a2, .. } = pv {
        return normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s2 + a2, p2 });
    }
    let (s2b, q1, s3, q2) = match pv {
        FusedPiece::Cell { s1, p1, s2, p2 } => (s1, p1, s2, p2),
        _ => unreachable!(),
    };
    debug_assert_eq!(s2, s2b);
    let lcp = st.lcp(p2, q1);
    let lp2 = st.len(p2);
    let lq1 = st.len(q1);
    if lcp == lq1 {
        let rem = st.suffix(p2, lq1);
        let out_p = st.concat(q2, rem);
        normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s3, p2: out_p })
    } else if lcp == lp2 {
        let need = st.suffix(q1, lp2);
        let in_p = st.concat(p1, need);
        normalize_piece(st, FusedPiece::Cell { s1, p1: in_p, s2: s3, p2: q2 })
    } else {
        panic!("Incompatible fused piece composition: lcp={} lp2={} lq1={}", lcp, lp2, lq1);
    }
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
        (FusedPiece::Ray { r: rb, shift: ab }, FusedPiece::Cell { s1, p1, s2, p2 }) => {
            s1 >= rb && s2 == s1 + ab && st.eq_rope(p1, p2)
        }
        (FusedPiece::ZeroRay { min_z: kb, slope_sh: db }, FusedPiece::ZeroRay { min_z: ks, slope_sh: ds }) => {
            ds == db && ks >= kb
        }
        (FusedPiece::ZeroRay { min_z: kb, slope_sh: db }, FusedPiece::Cell { s1, p1, s2, p2 }) => {
            if s1 != 0 || s2 != 0 { return false; }
            let l1 = st.len(p1) as i64;
            let l2 = st.len(p2) as i64;
            if l1 - l2 != db { return false; }
            let z1 = if p1 != 0 && st.first_sym(p1) == 0 { st.first_cnt(p1) } else { 0 };
            if z1 < kb { return false; }
            if db <= 0 {
                let zp = st.mk_run(0, (-db) as u64);
                let cat = st.concat(zp, p1);
                st.eq_rope(p2, cat)
            } else {
                let suf = st.suffix(p1, db as u64);
                st.eq_rope(p2, suf)
            }
        }
        (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::Cell { s1: t1, p1: q1, s2: t2, p2: q2 }) => {
            if s1 != t1 || s2 != t2 { return false; }
            let lp1 = st.len(p1);
            let lq1 = st.len(q1);
            let lp2 = st.len(p2);
            let lq2 = st.len(q2);
            if lp1 > lq1 || (lq1 - lp1) != (lq2 - lp2) { return false; }
            if lp1 > 0 && st.lcp(q1, p1) < lp1 { return false; }
            if lp2 > 0 && st.lcp(q2, p2) < lp2 { return false; }
            let sq1 = st.suffix(q1, lp1);
            let sq2 = st.suffix(q2, lp2);
            st.eq_rope(sq1, sq2)
        }
        _ => false,
    }
}

fn try_coalesce_pair(st: &mut BitStore, a: FusedPiece, b: FusedPiece) -> Option<FusedPiece> {
    if piece_subsumes(st, a, b) { return Some(a); }
    if piece_subsumes(st, b, a) { return Some(b); }
    match (a, b) {
        (FusedPiece::Ray { r: r1, shift: s1 }, FusedPiece::Ray { r: r2, shift: s2 }) if s1 == s2 => {
            Some(FusedPiece::Ray { r: r1.min(r2), shift: s1 })
        }
        (FusedPiece::Ray { r, shift: sh }, FusedPiece::Cell { s1, p1, s2, p2 })
        | (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::Ray { r, shift: sh }) => {
            if p1 == 0 && p2 == 0 && s1 + 1 == r && s2 == s1 + sh {
                Some(FusedPiece::Ray { r: s1, shift: sh })
            } else { None }
        }
        (FusedPiece::ZeroRay { min_z: k1, slope_sh: d1 }, FusedPiece::ZeroRay { min_z: k2, slope_sh: d2 }) if d1 == d2 => {
            Some(FusedPiece::ZeroRay { min_z: k1.min(k2), slope_sh: d1 })
        }
        (FusedPiece::ZeroRay { min_z: kp1, slope_sh: d }, FusedPiece::Cell { s1, p1, s2, p2 })
        | (FusedPiece::Cell { s1, p1, s2, p2 }, FusedPiece::ZeroRay { min_z: kp1, slope_sh: d }) => {
            if kp1 >= 1 && s1 == 0 && s2 == 0 {
                let k = kp1 - 1;
                if d <= (k as i64) && st.len(p1) == k + 1 && st.len(p2) == ((k as i64) - d + 1) as u64 {
                    if st.last_sym(p1) == 1 && st.last_sym(p2) == 1 {
                        let pref1 = if k > 0 { st.prefix(p1, k) } else { 0 };
                        let l2p = ((k as i64) - d) as u64;
                        let pref2 = if l2p > 0 { st.prefix(p2, l2p) } else { 0 };
                        if st.is_all_zeros(pref1) && st.is_all_zeros(pref2) {
                            return Some(FusedPiece::ZeroRay { min_z: k, slope_sh: d });
                        }
                    }
                }
            }
            None
        }
        (FusedPiece::Cell { s1: s1a, p1: p1a, s2: s2a, p2: p2a }, FusedPiece::Cell { s1: s1b, p1: p1b, s2: s2b, p2: p2b }) => {
            if s1a == s1b && s2a == s2b {
                let l1a = st.len(p1a); let l1b = st.len(p1b);
                let l2a = st.len(p2a); let l2b = st.len(p2b);
                if l1a == l1b && l2a == l2b && l1a >= 1 && l2a >= 1 {
                    if st.last_sym(p1a) == st.last_sym(p2a)
                        && st.last_sym(p1b) == st.last_sym(p2b)
                        && st.last_sym(p1a) != st.last_sym(p1b)
                    {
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
            }
            None
        }
        _ => None,
    }
}

fn piece_x0_pow(st: &mut BitStore, slot: i64, frac: u32, m: u64) -> FusedPiece {
    if m == 0 { return FusedPiece::Ray { r: 0, shift: 0 }; }
    if slot >= 1 { return FusedPiece::Ray { r: 1, shift: m as i64 }; }
    if frac == 0 || st.first_sym(frac) == 1 {
        let p1 = st.mk_run(1, 1);
        return FusedPiece::Cell { s1: 0, p1, s2: m as i64, p2: 0 };
    }
    let kf = st.first_cnt(frac);
    if kf >= m { return FusedPiece::ZeroRay { min_z: m, slope_sh: m as i64 }; }
    let z = st.mk_run(0, kf);
    let o = st.mk_run(1, 1);
    let p1 = st.concat(z, o);
    FusedPiece::Cell { s1: 0, p1, s2: (m - kf) as i64, p2: 0 }
}

fn piece_cap_x0_pow(st: &mut BitStore, slot: i64, frac: u32, m: u64) -> FusedPiece {
    let _ = frac;
    if m == 0 { return FusedPiece::Ray { r: 0, shift: 0 }; }
    if slot >= (m as i64) + 1 { return FusedPiece::Ray { r: (m as i64) + 1, shift: -(m as i64) }; }
    if slot >= 1 {
        let rem = m - ((slot - 1) as u64);
        let outp = if rem > 1 {
            let z = st.mk_run(0, rem - 1);
            let o = st.mk_run(1, 1);
            st.concat(z, o)
        } else { st.mk_run(1, 1) };
        return FusedPiece::Cell { s1: slot, p1: 0, s2: 0, p2: outp };
    }
    FusedPiece::ZeroRay { min_z: 0, slope_sh: -(m as i64) }
}

// =============================================================================
// 4. S8S10 WIRE DAG + 9-RULE `OpNet` REDUCER (`BF` / `NB`, 5 SCHEDULES)
// =============================================================================

#[derive(Clone, Copy, Debug)]
enum Wire {
    Id,
    X,
    Raise0(u32),
    Lift(i32),
    Cat(i32, i32),
    Bridge(i32, bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode { BF, NB }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sched { Fifo, Lifo, Outermost, Innermost, Random(u64) }

impl Sched {
    fn name(&self) -> &'static str {
        match self {
            Sched::Fifo => "fifo",
            Sched::Lifo => "lifo",
            Sched::Outermost => "outer",
            Sched::Innermost => "inner",
            Sched::Random(_) => "rand",
        }
    }
}

struct XorShift64(u64);
impl XorShift64 {
    fn new(seed: u64) -> Self { XorShift64(if seed == 0 { 0x9E3779B97F4A7C15 } else { seed }) }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn gen_range(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

// Node tags: 'L','A','P','N','+','-','H','K'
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

fn is_pos_principal(tag: u8) -> bool {
    matches!(tag, b'L' | b'P' | b'+' | b'H')
}

struct OpNet {
    mode: Mode,
    sched: Sched,
    rng: XorShift64,
    todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, (u8, i32, i32)>, // id -> (tag, origin, wire)
    nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>,
    words: Vec<Wire>,
    steps: usize,
    pn_steps: usize,
    ann_hits: usize,
    comm_hits: usize,
    sub1_comm_hits: usize,
}

impl OpNet {
    fn new(tm: &Term, mode: Mode, sched: Sched) -> Self {
        let seed = match sched { Sched::Random(s) => s, _ => 42 };
        let mut net = OpNet {
            mode,
            sched,
            rng: XorShift64::new(seed),
            todo: VecDeque::with_capacity(128),
            nodes: HashMap::with_capacity(256),
            nid: 0,
            mate: HashMap::with_capacity(512),
            words: vec![Wire::Id, Wire::X],
            steps: 0,
            pn_steps: 0,
            ann_hits: 0,
            comm_hits: 0,
            sub1_comm_hits: 0,
        };
        net.compile(tm);
        net
    }

    #[inline]
    fn make(&mut self, w: Wire) -> i32 {
        if self.mode == Mode::BF {
            if let Wire::Bridge(u, _) = w {
                let lw = self.make(Wire::Lift(u));
                return self.cat(lw, 1);
            }
        }
        self.words.push(w);
        (self.words.len() - 1) as i32
    }

    #[inline]
    fn cat(&mut self, w: i32, v: i32) -> i32 {
        if w == 0 { return v; }
        if v == 0 { return w; }
        if w == -v { return 0; }
        self.make(Wire::Cat(w, v))
    }

    #[inline]
    fn shift(&mut self, k: u32) -> i32 {
        if k == 0 { 0 } else if k == 1 { -1 } else { self.make(Wire::Raise0(k)) }
    }

    #[inline]
    fn new_node(&mut self, t: u8, o: Option<i32>, w: i32) -> i32 {
        let i = self.nid;
        self.nid += 1;
        let orig = match o {
            Some(v) => v,
            None => if t == b'P' || t == b'N' { i } else { -1 },
        };
        self.nodes.insert(i, (t, orig, w));
        i
    }

    fn link(&mut self, a: (i32, u8), b: (i32, u8), w: i32) {
        if a == b { return; }
        self.mate.insert(a, (b, w));
        self.mate.insert(b, (a, -w));
        if a.1 == 0 && b.1 == 0 && a.0 >= 0 && b.0 >= 0 {
            let (mut i, mut j) = (a.0, b.0);
            if !is_pos_principal(self.nodes[&i].0) { std::mem::swap(&mut i, &mut j); }
            self.todo.push_back((i, j));
        }
    }

    fn splice(&mut self, arcs: Vec<((i32, u8), (i32, u8), i32)>, compile_mode: bool) {
        let mut adj: HashMap<(i32, u8), Vec<((i32, u8), i32)>> = HashMap::with_capacity(arcs.len() * 2);
        let mut real_keys: Vec<(i32, u8)> = Vec::new();
        for (a, b, w) in arcs {
            if !compile_mode && a.0 >= -1 && b.0 >= -1 {
                self.link(a, b, w);
                continue;
            }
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
                prev = cur;
                cur = dest;
                w = self.cat(w, v);
            }
            self.link(a, cur, w);
        }
    }

    fn compile(&mut self, tm: &Term) {
        // Exact postorder mirror of colors.Net.compile (deterministic var order via sorted keys!)
        let mut arcs: Vec<((i32, u8), (i32, u8), i32)> = Vec::new();
        let mut fresh: i32 = -2;
        fn go(
            net: &mut OpNet,
            t: &Term,
            arcs: &mut Vec<((i32, u8), (i32, u8), i32)>,
            fresh: &mut i32,
        ) -> ((i32, u8), HashMap<u32, ((i32, u8), u32)>) {
            match t {
                Term::Var(u) => {
                    let f = *fresh;
                    *fresh -= 1;
                    let mut m = HashMap::new();
                    m.insert(*u, ((f, 0), 0));
                    ((f, 0), m)
                }
                Term::Lam(b) => {
                    let (body, mut vs) = go(net, b, arcs, fresh);
                    let i = net.new_node(b'L', None, 0);
                    arcs.push(((i, 2), body, 0));
                    let (port, k) = match vs.remove(&0) {
                        Some(pk) => pk,
                        None => ((net.new_node(b'-', None, 0), 0), 0),
                    };
                    let sh = net.shift(k);
                    arcs.push(((i, 1), port, sh));
                    let mut nvs = HashMap::with_capacity(vs.len());
                    for (j, (p, h)) in vs { nvs.insert(j - 1, (p, h + 1)); }
                    ((i, 0), nvs)
                }
                Term::App(f, a) => {
                    let (fn_p, vf) = go(net, f, arcs, fresh);
                    let (arg_p, va) = go(net, a, arcs, fresh);
                    let i = net.new_node(b'A', None, 0);
                    arcs.push(((i, 0), fn_p, 0));
                    arcs.push(((i, 1), arg_p, 0));
                    let mut vs: HashMap<u32, ((i32, u8), u32)> = HashMap::new();
                    for (&k, &q) in vf.iter() {
                        if !va.contains_key(&k) { vs.insert(k, q); }
                    }
                    // Sort va keys for 100% deterministic node IDs matching Python dict insertion order where possible
                    let mut va_keys: Vec<u32> = va.keys().copied().collect();
                    va_keys.sort_unstable();
                    for j in va_keys {
                        let (p, k) = va[&j];
                        if let Some(&(q, h)) = vf.get(&j) {
                            let sj = net.shift(j);
                            let d = net.new_node(b'N', None, sj);
                            let sh = net.shift(h);
                            let sk = net.shift(k);
                            arcs.push(((d, 1), q, sh));
                            arcs.push(((d, 2), p, sk));
                            vs.insert(j, ((d, 0), 0));
                        } else {
                            vs.insert(j, (p, k));
                        }
                    }
                    ((i, 2), vs)
                }
            }
        }
        let (root, fv) = go(self, tm, &mut arcs, &mut fresh);
        debug_assert!(fv.is_empty(), "Open term passed to OpNet::compile!");
        let d = self.new_node(b'K', None, 0);
        arcs.push(((-1, 0), (d, 1), 0));
        arcs.push(((d, 0), root, 0));
        self.splice(arcs, true);
    }

    fn pop_next_redex(&mut self) -> Option<(i32, i32)> {
        if self.todo.is_empty() { return None; }
        match self.sched {
            Sched::Fifo => self.todo.pop_front(),
            Sched::Lifo => self.todo.pop_back(),
            Sched::Outermost => {
                let mut best_idx = 0usize;
                let mut best_val = i32::MAX;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let v = i.min(j);
                    if v < best_val { best_val = v; best_idx = idx; }
                }
                self.todo.remove(best_idx)
            }
            Sched::Innermost => {
                let mut best_idx = 0usize;
                let mut best_val = i32::MIN;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let v = i.max(j);
                    if v > best_val { best_val = v; best_idx = idx; }
                }
                self.todo.remove(best_idx)
            }
            Sched::Random(_) => {
                let idx = self.rng.gen_range(self.todo.len());
                self.todo.remove(idx)
            }
        }
    }
}

// =============================================================================
// 5. FUSED TABLE + PR #9 §4 ACCOUNTING + CALL-TREE STRAHLER TRACKER
// =============================================================================

struct RangeTableEngine {
    st: BitStore,
    enable_coalesce: bool,
    enable_germ_jump: bool,
    cache: HashMap<i32, Vec<FusedPiece>>,
    z_memo: HashMap<i32, (i64, i64)>,
    t_memo: HashMap<i32, (i64, i64)>,

    // PR #9 §4 accounting
    per_gate_misses: HashMap<i32, u64>,
    per_gate_merges: HashMap<i32, u64>,
    total_recursive_calls: u64,
    total_recursive_hits: u64,
    total_recursive_misses: u64,
    total_id0_calls: u64,
    total_coalesce_merges: u64,
    total_germ_jumps: u64,
    total_root_factor_queries: u64,

    // Call graph & 1Q tracking
    call_edges: HashMap<i32, HashSet<i32>>,
    cur_pn_misses: HashMap<i32, u64>,
    max_1q_gate_miss: u64,
    max_1q_gate_miss_id: i32,
    max_1factor_gate_miss: u64,

    // Dynamic call-tree Strahler & depth
    global_max_strahler: u32,
    global_max_calltree: u32,
    global_max_1fac_leaves: u64,
    count_strahler_eq_2: u64,
    count_strahler_ge_3: u64,
    max_strahler_step: usize,
    max_strahler_gate: i32,
    max_strahler_root: i32,
    cur_step: usize,
    op_cap: u64,
    aborted: bool,
}

impl RangeTableEngine {
    fn new(enable_coalesce: bool, enable_germ_jump: bool, op_cap: u64) -> Self {
        RangeTableEngine {
            st: BitStore::new(),
            enable_coalesce,
            enable_germ_jump,
            cache: HashMap::with_capacity(256),
            z_memo: HashMap::with_capacity(512),
            t_memo: HashMap::with_capacity(512),
            per_gate_misses: HashMap::with_capacity(256),
            per_gate_merges: HashMap::with_capacity(64),
            total_recursive_calls: 0,
            total_recursive_hits: 0,
            total_recursive_misses: 0,
            total_id0_calls: 0,
            total_coalesce_merges: 0,
            total_germ_jumps: 0,
            total_root_factor_queries: 0,
            call_edges: HashMap::with_capacity(256),
            cur_pn_misses: HashMap::with_capacity(64),
            max_1q_gate_miss: 0,
            max_1q_gate_miss_id: 0,
            max_1factor_gate_miss: 0,
            global_max_strahler: 0,
            global_max_calltree: 0,
            global_max_1fac_leaves: 0,
            count_strahler_eq_2: 0,
            count_strahler_ge_3: 0,
            max_strahler_step: 0,
            max_strahler_gate: 0,
            max_strahler_root: 0,
            cur_step: 0,
            op_cap,
            aborted: false,
        }
    }

    fn z_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.z_memo.get(&k) { return r; }
        let r = if k < 0 {
            let (a, p) = self.z_aff(words, -k);
            (-a, p + a)
        } else {
            match words[k as usize] {
                Wire::Id => (0, 0),
                Wire::X => (-1, 1),
                Wire::Raise0(m) => (m as i64, 1 - (m as i64)),
                Wire::Lift(_) => (0, 0),
                Wire::Cat(u, v) => {
                    let (au, pu) = self.z_aff(words, u);
                    let (av, pv) = self.z_aff(words, v);
                    (au + av, pu.min(pv - au))
                }
                Wire::Bridge(u, b) => {
                    let (au, pu, av, pv) = if b {
                        let (av, pv) = self.z_aff(words, u);
                        (-1, 1, av, pv)
                    } else {
                        (0, 0, -1, 1)
                    };
                    (au + av, pu.min(pv - au))
                }
            }
        };
        self.z_memo.insert(k, r);
        r
    }

    fn top_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.t_memo.get(&k) { return r; }
        let r = if k < 0 {
            let (d, r0) = self.top_aff(words, -k);
            (-d, (r0 + d).max(0))
        } else {
            match words[k as usize] {
                Wire::Id => (0, 0),
                Wire::X => (-1, 2),
                Wire::Raise0(m) => (m as i64, 1),
                Wire::Lift(u) => {
                    let (du, ru) = self.top_aff(words, u);
                    (du, ru + 1)
                }
                Wire::Cat(u, v) => {
                    let (du, ru) = self.top_aff(words, u);
                    let (dv, rv) = self.top_aff(words, v);
                    (du + dv, ru.max(rv - du))
                }
                Wire::Bridge(u, b) => {
                    let (du, ru, dv, rv) = if b {
                        let (dv, rv) = self.top_aff(words, u);
                        (-1, 2, dv, rv)
                    } else {
                        let (du0, ru0) = self.top_aff(words, u);
                        (du0, ru0 + 1, -1, 2)
                    };
                    (du + dv, ru.max(rv - du))
                }
            }
        };
        self.t_memo.insert(k, r);
        r
    }

    fn sq_chain(words: &[Wire], mut k: i32) -> (i32, u32) {
        let mut s = 0u32;
        while k != 0 {
            let inv = k < 0;
            if let Wire::Cat(u, v) = words[k.unsigned_abs() as usize] {
                if u == v {
                    s += 1;
                    k = if inv { -u } else { u };
                    continue;
                }
            }
            break;
        }
        (k, s)
    }

    fn insert_piece(&mut self, k: i32, pc: FusedPiece) {
        *self.cur_pn_misses.entry(k).or_insert(0) += 1;
        if !self.enable_coalesce {
            self.cache.entry(k).or_default().push(pc);
            return;
        }
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.cache.remove(&k).unwrap_or_default();
        let mut merges: u64 = 0;
        loop {
            let mut found: Option<(usize, FusedPiece)> = None;
            for (idx, &ex) in items.iter().enumerate() {
                if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) {
                    found = Some((idx, m));
                    break;
                }
            }
            if let Some((idx, m)) = found {
                items.remove(idx);
                cur = m;
                merges += 1;
            } else {
                break;
            }
        }
        items.push(cur);
        self.cache.insert(k, items);
        if merges > 0 {
            self.total_coalesce_merges += merges;
            *self.per_gate_merges.entry(k).or_insert(0) += merges;
        }
    }

    /// Returns `(piece, output_pt, was_miss, calltree_map_if_miss)` where map maps `gate -> (strahler, leaves, ct_depth)`
    fn eval_core(
        &mut self,
        words: &[Wire],
        k: i32,
        slot: i64,
        frac: u32,
        parent: i32,
        track_tree: bool,
    ) -> (FusedPiece, (i64, u32), bool, Option<HashMap<i32, (u32, u64, u32)>>) {
        self.total_recursive_calls += 1;
        if self.total_recursive_calls > self.op_cap {
            self.aborted = true;
            return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None);
        }
        if k == 0 {
            self.total_id0_calls += 1;
            return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None);
        }
        if parent != 0 {
            self.call_edges.entry(parent).or_default().insert(k);
        }
        // 1. Cache lookup
        if let Some(pcs) = self.cache.get(&k) {
            let n = pcs.len();
            for i in 0..n {
                let pc = self.cache[&k][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) {
                    self.total_recursive_hits += 1;
                    return (pc, y, false, None);
                }
            }
        }

        // Cache MISS!
        self.total_recursive_misses += 1;
        *self.per_gate_misses.entry(k).or_insert(0) += 1;

        // 2. top_aff / z_aff fast paths
        let (d_top, r_top) = self.top_aff(words, k);
        if slot >= r_top {
            let pc = FusedPiece::Ray { r: r_top, shift: d_top };
            let y = (slot + d_top, frac);
            self.insert_piece(k, pc);
            let m = if track_tree { let mut h = HashMap::new(); h.insert(k, (0, 1, 0)); Some(h) } else { None };
            return (pc, y, true, m);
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
                    let m = if track_tree { let mut h = HashMap::new(); h.insert(k, (0, 1, 0)); Some(h) } else { None };
                    return (pc, y, true, m);
                }
            }
        }

        let mut child_maps: Vec<HashMap<i32, (u32, u64, u32)>> = Vec::new();

        // 3. Squaring tower FixedGermJump
        if self.enable_germ_jump {
            let (base_k, sq_s) = Self::sq_chain(words, k);
            if sq_s >= 2 && sq_s <= 60 {
                let (bpc, _, bmiss, bmap) = self.eval_core(words, base_k, slot, frac, k, track_tree);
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
                    self.total_germ_jumps += 1;
                    self.insert_piece(k, pc);
                    let res_m = if track_tree { Some(Self::merge_child_maps(k, child_maps)) } else { None };
                    return (pc, y, true, res_m);
                }
            }
        }

        // 4. Standard structural recursion
        let inv = k < 0;
        let wnode = words[k.unsigned_abs() as usize];
        let (pc, y) = match wnode {
            Wire::Id => (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)),
            Wire::X => {
                let pc = if inv { piece_x0_pow(&mut self.st, slot, frac, 1) } else { piece_cap_x0_pow(&mut self.st, slot, frac, 1) };
                let y = apply_piece(&mut self.st, pc, slot, frac).unwrap();
                (pc, y)
            }
            Wire::Raise0(m) => {
                let pc = if inv { piece_cap_x0_pow(&mut self.st, slot, frac, m as u64) } else { piece_x0_pow(&mut self.st, slot, frac, m as u64) };
                let y = apply_piece(&mut self.st, pc, slot, frac).unwrap();
                (pc, y)
            }
            Wire::Lift(u) => {
                if slot == 0 {
                    (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac))
                } else {
                    let ch = if inv { -u } else { u };
                    let (pu, yu, cm, cmap) = self.eval_core(words, ch, slot - 1, frac, k, track_tree);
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
                let (pu, y1, m1, mp1) = self.eval_core(words, u, slot, frac, k, track_tree);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                if m1 { if let Some(m) = mp1 { child_maps.push(m); } }
                let (pv, y, m2, mp2) = self.eval_core(words, v, y1.0, y1.1, k, track_tree);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                if m2 { if let Some(m) = mp2 { child_maps.push(m); } }
                (comp_pieces(&mut self.st, pu, pv), y)
            }
            Wire::Bridge(u, b) => {
                if !inv {
                    if b {
                        let p1 = piece_cap_x0_pow(&mut self.st, slot, frac, 1);
                        let y1 = apply_piece(&mut self.st, p1, slot, frac).unwrap();
                        let (p2, y, cm, cmap) = self.eval_core(words, u, y1.0, y1.1, k, track_tree);
                        if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                        if cm { if let Some(m) = cmap { child_maps.push(m); } }
                        (comp_pieces(&mut self.st, p1, p2), y)
                    } else {
                        let (p1, y1) = if slot == 0 {
                            (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac))
                        } else {
                            let (pu, yu, cm, cmap) = self.eval_core(words, u, slot - 1, frac, k, track_tree);
                            if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                            if cm { if let Some(m) = cmap { child_maps.push(m); } }
                            let p1 = match pu {
                                FusedPiece::Ray { r, shift } => FusedPiece::Ray { r: r + 1, shift },
                                FusedPiece::ZeroRay { min_z, slope_sh } => {
                                    if let FusedPiece::Cell { s1, p1, s2, p2 } = zero_ray_to_cell(&mut self.st, min_z, slope_sh) {
                                        FusedPiece::Cell { s1: s1 + 1, p1, s2: s2 + 1, p2 }
                                    } else { unreachable!() }
                                }
                                FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell { s1: s1 + 1, p1, s2: s2 + 1, p2 },
                            };
                            (p1, (yu.0 + 1, yu.1))
                        };
                        let p2 = piece_cap_x0_pow(&mut self.st, y1.0, y1.1, 1);
                        let y = apply_piece(&mut self.st, p2, y1.0, y1.1).unwrap();
                        (comp_pieces(&mut self.st, p1, p2), y)
                    }
                } else if b {
                    let (p1, y1, cm, cmap) = self.eval_core(words, -u, slot, frac, k, track_tree);
                    if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                    if cm { if let Some(m) = cmap { child_maps.push(m); } }
                    let p2 = piece_x0_pow(&mut self.st, y1.0, y1.1, 1);
                    let y = apply_piece(&mut self.st, p2, y1.0, y1.1).unwrap();
                    (comp_pieces(&mut self.st, p1, p2), y)
                } else {
                    let p1 = piece_x0_pow(&mut self.st, slot, frac, 1);
                    let y1 = apply_piece(&mut self.st, p1, slot, frac).unwrap();
                    let (p2, y) = if y1.0 == 0 {
                        (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, y1.1))
                    } else {
                        let (pu, yu, cm, cmap) = self.eval_core(words, -u, y1.0 - 1, y1.1, k, track_tree);
                        if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), true, None); }
                        if cm { if let Some(m) = cmap { child_maps.push(m); } }
                        let p2 = match pu {
                            FusedPiece::Ray { r, shift } => FusedPiece::Ray { r: r + 1, shift },
                            FusedPiece::ZeroRay { min_z, slope_sh } => {
                                if let FusedPiece::Cell { s1, p1, s2, p2 } = zero_ray_to_cell(&mut self.st, min_z, slope_sh) {
                                    FusedPiece::Cell { s1: s1 + 1, p1, s2: s2 + 1, p2 }
                                } else { unreachable!() }
                            }
                            FusedPiece::Cell { s1, p1, s2, p2 } => FusedPiece::Cell { s1: s1 + 1, p1, s2: s2 + 1, p2 },
                        };
                        (p2, (yu.0 + 1, yu.1))
                    };
                    (comp_pieces(&mut self.st, p1, p2), y)
                }
            }
        };

        self.insert_piece(k, pc);
        let res_m = if track_tree { Some(Self::merge_child_maps(k, child_maps)) } else { None };
        (pc, y, true, res_m)
    }

    fn merge_child_maps(k: i32, mut chs: Vec<HashMap<i32, (u32, u64, u32)>>) -> HashMap<i32, (u32, u64, u32)> {
        if chs.is_empty() {
            let mut m = HashMap::with_capacity(1);
            m.insert(k, (0, 1, 0));
            return m;
        }
        let mut acc = chs.remove(0);
        for d in chs {
            for (g, (s2, l2, ct2)) in d {
                acc.entry(g)
                    .and_modify(|e| {
                        let (s1, l1, ct1) = *e;
                        let ns = if s1 == s2 { s1 + 1 } else { s1.max(s2) };
                        *e = (ns, l1 + l2, 1 + ct1.max(ct2));
                    })
                    .or_insert((s2, l2, ct2));
            }
        }
        acc.insert(k, (0, 1, 0));
        acc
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
                    unpack(words, u, depth + 1, out);
                    unpack(words, v, depth + 1, out);
                }
                _ => out.push(wid),
            }
        }
        let mut facs = Vec::with_capacity(16);
        unpack(words, k, 0, &mut facs);
        let mut red: Vec<i32> = Vec::with_capacity(facs.len());
        for f in facs {
            if f == 0 { continue; }
            if red.last().copied() == Some(-f) { red.pop(); } else { red.push(f); }
        }
        loop {
            let mut changed = false;
            while !red.is_empty() && matches!(words[red[0].unsigned_abs() as usize], Wire::Lift(_)) {
                red.remove(0);
                changed = true;
            }
            while !red.is_empty() && matches!(words[red.last().unwrap().unsigned_abs() as usize], Wire::Lift(_)) {
                red.pop();
                changed = true;
            }
            if changed {
                let mut red2 = Vec::with_capacity(red.len());
                for f in red {
                    if red2.last().copied() == Some(-f) { red2.pop(); } else { red2.push(f); }
                }
                red = red2;
            } else {
                break;
            }
        }
        red
    }

    fn eval_topsign_online(&mut self, words: &[Wire], k: i32, track_tree: bool) -> i8 {
        self.cur_pn_misses.clear();
        let facs = Self::peel_topsign_factors(words, k);
        let mut slot: i64 = 0;
        let mut frac: u32 = 0;
        for f in facs {
            self.total_root_factor_queries += 1;
            let (_, y, _, map_opt) = self.eval_core(words, f, slot, frac, 0, track_tree);
            if self.aborted { return 0; }
            slot = y.0;
            frac = y.1;
            if let Some(m) = map_opt {
                for (g, (s, l, ct)) in m {
                    if l > self.max_1factor_gate_miss { self.max_1factor_gate_miss = l; }
                    if l > self.global_max_1fac_leaves { self.global_max_1fac_leaves = l; }
                    if ct > self.global_max_calltree { self.global_max_calltree = ct; }
                    if s == 2 { self.count_strahler_eq_2 += 1; }
                    else if s >= 3 { self.count_strahler_ge_3 += 1; }
                    if s > self.global_max_strahler {
                        self.global_max_strahler = s;
                        self.max_strahler_step = self.cur_step;
                        self.max_strahler_gate = g;
                        self.max_strahler_root = f;
                    }
                }
            }
        }
        for (&g, &cnt) in &self.cur_pn_misses {
            if cnt > self.max_1q_gate_miss {
                self.max_1q_gate_miss = cnt;
                self.max_1q_gate_miss_id = g;
            }
        }
        if slot > 0 { 1 } else if frac == 0 { 0 } else { -1 }
    }

    fn compute_d_double_metrics(&self) -> (u32, u32) {
        // 1. Direct-edge `D_double_raw` (matching Sprint 64B-66B)
        let mut memo_dir: HashMap<i32, u32> = HashMap::new();
        fn dfs_dir(
            u: i32,
            w_raw: &HashMap<i32, u64>,
            edges: &HashMap<i32, HashSet<i32>>,
            memo: &mut HashMap<i32, u32>,
        ) -> u32 {
            if let Some(&h) = memo.get(&u) { return h; }
            let mut best = 0u32;
            let mu = *w_raw.get(&u).unwrap_or(&0);
            if mu > 0 {
                if let Some(chs) = edges.get(&u) {
                    for &v in chs {
                        if *w_raw.get(&v).unwrap_or(&0) >= 2 * mu {
                            let d = dfs_dir(v, w_raw, edges, memo) + 1;
                            if d > best { best = d; }
                        }
                    }
                }
            }
            memo.insert(u, best);
            best
        }
        let mut best_dir = 0u32;
        for (&u, &mu) in &self.per_gate_misses {
            if mu > 0 {
                let d = dfs_dir(u, &self.per_gate_misses, &self.call_edges, &mut memo_dir);
                if d > best_dir { best_dir = d; }
            }
        }
        // 2. Transitive-path `D_double_path` (longest chain u_0 ->* u_1 ->* ... ->* u_d with W(u_{i+1}) >= 2*W(u_i)):
        //    Exact bottom-up DP over active gates sorted by |g| ascending:
        //    dp_chain[u] = longest doubling chain starting at u; propagate through unary/wrapper edges via max_w_reach!
        //    Specifically, for each u, compute `best_from[u]` = max_{v reachable from u, W(v) >= 2*W(u)} (1 + best_from[v])!
        let mut active: Vec<i32> = self.per_gate_misses.keys().copied().collect();
        active.sort_unstable_by_key(|g| g.abs());
        // Exact DP: for each node u in topo order (children before parents), store `reach[u]`:
        // only track the best chain length per distinct `log2(W)` bucket (at most 20 buckets per node -> O(E * 20)!)
        let mut buckets: HashMap<i32, Vec<(u64, u32)>> = HashMap::with_capacity(active.len());
        let mut best_path = 0u32;
        for &u in &active {
            let mu = *self.per_gate_misses.get(&u).unwrap_or(&0);
            // Collect best chain lengths from all children
            let mut merged: Vec<(u64, u32)> = Vec::new();
            if let Some(chs) = self.call_edges.get(&u) {
                for &c in chs {
                    if let Some(cb) = buckets.get(&c) {
                        for &(w, len) in cb {
                            merged.push((w, len));
                        }
                    }
                }
            }
            // Compute best chain starting at u using any reachable (w, len) with w >= 2 * mu
            let mut my_len = 0u32;
            if mu > 0 {
                for &(w, len) in &merged {
                    if w >= 2 * mu && len + 1 > my_len {
                        my_len = len + 1;
                    }
                }
                if my_len > best_path { best_path = my_len; }
                merged.push((mu, my_len));
            }
            // Pareto-prune `merged`: sort by w desc, keep only strictly increasing len!
            merged.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
            let mut pruned: Vec<(u64, u32)> = Vec::with_capacity(16);
            let mut max_seen: i64 = -1;
            for (w, len) in merged {
                if (len as i64) > max_seen {
                    max_seen = len as i64;
                    pruned.push((w, len));
                }
            }
            buckets.insert(u, pruned);
        }
        (best_dir, best_path)
    }
}

#[derive(Clone, Debug)]
struct RunMetrics {
    name: String,
    vector: String,
    mode: String,
    sched: String,
    ast_size: usize,
    u_steps: usize,
    halted: bool,
    aborted: bool,
    pn_steps: usize,
    ann_hits: usize,
    comm_hits: usize,
    sub1_comm_hits: usize,
    root_factor_queries: u64,
    recursive_calls: u64,
    recursive_hits: u64,
    recursive_misses: u64,
    active_gates: usize,
    // PR #9 §4 exact triple + argmax gates!
    w_table: u64,
    argmax_w_table: i32,
    max_j_merges: u64,
    argmax_j_merges: i32,
    w_raw_misses: u64,
    argmax_w_raw: i32,
    total_merges: u64,
    // Strahler & 1Q metrics
    d_strahler_1q: u32,
    d_calltree_1q: u32,
    d_double_raw: u32,
    d_double_path: u32,
    max_1q_gate_miss: u64,
    max_1factor_gate_miss: u64,
    count_strahler_eq_2: u64,
    count_strahler_ge_3: u64,
    max_strahler_step: usize,
    max_strahler_gate: i32,
    max_strahler_root: i32,
    wall_ms: f64,
    term_db_json: String,
}

fn run_term(
    name: &str,
    vector: &str,
    tm: &Term,
    mode: Mode,
    sched: Sched,
    max_steps: usize,
    op_cap: u64,
    enable_coalesce: bool,
    enable_germ_jump: bool,
    track_tree: bool,
    keep_term_json: bool,
) -> RunMetrics {
    let t0 = Instant::now();
    assert!(is_closed(tm), "Open term in run_term: {}", name);
    let mut net = OpNet::new(tm, mode, sched);
    let mut eng = RangeTableEngine::new(enable_coalesce, enable_germ_jump, op_cap);

    while net.steps < max_steps {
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
        let mut bit = false;

        if is_pn {
            net.pn_steps += 1;
            let gw1 = net.cat(wa, w);
            let g_bf = net.cat(gw1, -wb);
            sgn = eng.eval_topsign_online(&net.words, g_bf, track_tree);
            if eng.aborted {
                // Re-insert removed nodes cleanly so counts reflect completed steps
                break;
            }
            if o != p && sgn == 0 {
                panic!("[{}@st{}] oa!=ob ANN violation!", name, net.steps);
            }
            if sgn == 0 { net.ann_hits += 1; }
            else {
                net.comm_hits += 1;
                if sgn < 0 { net.sub1_comm_hits += 1; }
            }
        } else if is_la && mode == Mode::NB {
            let sgn_la = eng.eval_topsign_online(&net.words, w, track_tree);
            if eng.aborted { break; }
            bit = sgn_la <= 0;
        }

        // Exact 9-rule interaction-net rewrite matching colors.Net.step!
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
        let l = [aux(i, 1), aux(i, 2)];
        let r = [aux(j, 1), aux(j, 2)];
        let ab = (a, b);
        if a == b'+' || b == b'-' {
            let (ends, t) = if a == b'+' { (r, b) } else { (l, a) };
            for (idx, &pol) in aux_pol(t).iter().enumerate() {
                let nn = net.new_node(pol, None, 0);
                arcs.push((ends[idx], (nn, 0), 0));
            }
        } else if ab == (b'L', b'A') || ab == (b'H', b'K') || (is_pn && sgn == 0) {
            let v = if is_la { net.make(Wire::Bridge(w, bit)) } else { w };
            let naux = aux_pol(a).len();
            for t in 0..naux {
                arcs.push((l[t], r[t], v));
            }
        } else if ab == (b'L', b'K') {
            let h = net.new_node(b'L', None, 0);
            let x = net.new_node(b'H', None, 0);
            let y = net.new_node(b'K', None, 0);
            arcs.push(((h, 0), r[0], w));
            arcs.push((l[0], (x, 0), 0));
            arcs.push((l[1], (y, 0), 0));
            arcs.push(((x, 1), (h, 1), 0));
            arcs.push(((y, 1), (h, 2), 0));
        } else if a == b'H' {
            let h = net.new_node(b, Some(p), wb);
            arcs.push((l[0], (h, 0), w));
            for (k, &pol) in aux_pol(b).iter().enumerate() {
                let v = net.new_node(if pol == b'+' { b'H' } else { b'K' }, None, 0);
                arcs.push(((v, 0), r[k], 0));
                arcs.push(((h, (k + 1) as u8), (v, 1), 0));
            }
        } else if ab == (b'P', b'K') {
            let h = net.new_node(b'K', None, 0);
            let g = net.new_node(b'K', None, 0);
            let v = net.new_node(b'P', Some(o), wa);
            arcs.push((l[0], (h, 0), 0));
            arcs.push((l[1], (g, 0), 0));
            arcs.push(((v, 0), r[0], w));
            arcs.push(((h, 1), (v, 1), 0));
            arcs.push(((g, 1), (v, 2), 0));
        } else if is_pn {
            let u = net.cat(wb, -w);
            let v = net.cat(wa, w);
            let cs = [net.new_node(b'N', Some(p), u), net.new_node(b'N', Some(p), u)];
            let fs = [net.new_node(b'P', Some(o), v), net.new_node(b'P', Some(o), v)];
            for k in 0..2 {
                arcs.push((l[k], (cs[k], 0), 0));
                arcs.push(((fs[k], 0), r[k], 0));
            }
            for k in 0..2 {
                for t in 0..2 {
                    arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w));
                }
            }
        } else if ab == (b'P', b'A') {
            let v = net.cat(wa, w);
            let cs = [net.new_node(b'A', None, 0), net.new_node(b'A', None, 0)];
            let fs = [net.new_node(b'N', Some(o), v), net.new_node(b'P', Some(o), v)];
            for k in 0..2 {
                arcs.push((l[k], (cs[k], 0), w));
                arcs.push(((fs[k], 0), r[k], 0));
            }
            for k in 0..2 {
                for t in 0..2 {
                    arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0));
                }
            }
        } else if ab == (b'L', b'N') {
            let bw = net.cat(wb, -w);
            let lbw = net.make(Wire::Lift(bw));
            let sh1 = net.shift(1);
            let v = net.cat(sh1, lbw);
            let cs = [net.new_node(b'L', None, 0), net.new_node(b'L', None, 0)];
            let fs = [net.new_node(b'P', Some(p), v), net.new_node(b'N', Some(p), v)];
            for k in 0..2 {
                arcs.push(((cs[k], 0), r[k], w));
                arcs.push((l[k], (fs[k], 0), 0));
                for t in 0..2 {
                    arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0));
                }
            }
        } else {
            panic!("Unexpected redex pair: {}{}", a as char, b as char);
        }
        net.splice(arcs, false);
        net.steps += 1;
    }

    // Verify exact PR #9 §4 conservation `M_g == |T_g^final| + J_g` at EVERY active gate (when not aborted mid-query)!
    let mut w_table: u64 = 0; let mut argmax_w_table: i32 = 0;
    let mut max_j: u64 = 0;   let mut argmax_j: i32 = 0;
    let mut w_raw: u64 = 0;   let mut argmax_w_raw: i32 = 0;
    if !eng.aborted {
        for (&g, &mg) in &eng.per_gate_misses {
            let tg = eng.cache.get(&g).map(|v| v.len() as u64).unwrap_or(0);
            let jg = *eng.per_gate_merges.get(&g).unwrap_or(&0);
            assert_eq!(mg, tg + jg, "PR #9 §4 conservation failure on {} gate {}: M={} != T={} + J={}", name, g, mg, tg, jg);
            if tg > w_table || (tg == w_table && g.abs() < argmax_w_table.abs()) { w_table = tg; argmax_w_table = g; }
            if jg > max_j || (jg == max_j && g.abs() < argmax_j.abs()) { max_j = jg; argmax_j = g; }
            if mg > w_raw || (mg == w_raw && g.abs() < argmax_w_raw.abs()) { w_raw = mg; argmax_w_raw = g; }
        }
    } else {
        for (&g, &mg) in &eng.per_gate_misses {
            let tg = eng.cache.get(&g).map(|v| v.len() as u64).unwrap_or(0);
            let jg = *eng.per_gate_merges.get(&g).unwrap_or(&0);
            if tg > w_table { w_table = tg; argmax_w_table = g; }
            if jg > max_j { max_j = jg; argmax_j = g; }
            if mg > w_raw { w_raw = mg; argmax_w_raw = g; }
        }
    }
    let (d_dbl, d_dbl_path) = eng.compute_d_double_metrics();

    RunMetrics {
        name: name.to_string(),
        vector: vector.to_string(),
        mode: if mode == Mode::BF { "BF".into() } else { "NB".into() },
        sched: sched.name().into(),
        ast_size: ast_size(tm),
        u_steps: net.steps,
        halted: net.todo.is_empty() && !eng.aborted,
        aborted: eng.aborted,
        pn_steps: net.pn_steps,
        ann_hits: net.ann_hits,
        comm_hits: net.comm_hits,
        sub1_comm_hits: net.sub1_comm_hits,
        root_factor_queries: eng.total_root_factor_queries,
        recursive_calls: eng.total_recursive_calls,
        recursive_hits: eng.total_recursive_hits,
        recursive_misses: eng.total_recursive_misses,
        active_gates: eng.per_gate_misses.len(),
        w_table,
        argmax_w_table,
        max_j_merges: max_j,
        argmax_j_merges: argmax_j,
        w_raw_misses: w_raw,
        argmax_w_raw,
        total_merges: eng.total_coalesce_merges,
        d_strahler_1q: eng.global_max_strahler,
        d_calltree_1q: eng.global_max_calltree,
        d_double_raw: d_dbl,
        d_double_path: d_dbl_path,
        max_1q_gate_miss: eng.max_1q_gate_miss,
        max_1factor_gate_miss: eng.max_1factor_gate_miss,
        count_strahler_eq_2: eng.count_strahler_eq_2,
        count_strahler_ge_3: eng.count_strahler_ge_3,
        max_strahler_step: eng.max_strahler_step,
        max_strahler_gate: eng.max_strahler_gate,
        max_strahler_root: eng.max_strahler_root,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
        term_db_json: if keep_term_json { term_to_py_string(tm) } else { String::new() },
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            _ => out.push(c),
        }
    }
    out
}

fn metrics_to_json(m: &RunMetrics) -> String {
    format!(
        "{{\"name\":\"{}\",\"vector\":\"{}\",\"mode\":\"{}\",\"sched\":\"{}\",\"ast_size\":{},\"u\":{},\"halted\":{},\"aborted\":{},\"pn\":{},\"ann\":{},\"comm\":{},\"sub1_comm\":{},\"root_factor_queries\":{},\"recursive_calls\":{},\"recursive_hits\":{},\"recursive_misses\":{},\"active_gates\":{},\"W_table\":{},\"argmax_W_table\":{},\"max_J_merges\":{},\"argmax_J_merges\":{},\"W_raw\":{},\"argmax_W_raw\":{},\"total_merges\":{},\"D_strahler_1Q\":{},\"D_calltree_1Q\":{},\"D_double_raw\":{},\"D_double_path\":{},\"max_1q_gate_miss\":{},\"max_1factor_gate_miss\":{},\"count_strahler_eq_2\":{},\"count_strahler_ge_3\":{},\"max_strahler_step\":{},\"max_strahler_gate\":{},\"max_strahler_root\":{},\"wall_ms\":{:.3},\"term_db\":\"{}\"}}",
        json_escape(&m.name), json_escape(&m.vector), m.mode, m.sched,
        m.ast_size, m.u_steps, m.halted, m.aborted, m.pn_steps, m.ann_hits, m.comm_hits, m.sub1_comm_hits,
        m.root_factor_queries, m.recursive_calls, m.recursive_hits, m.recursive_misses, m.active_gates,
        m.w_table, m.argmax_w_table, m.max_j_merges, m.argmax_j_merges, m.w_raw_misses, m.argmax_w_raw, m.total_merges,
        m.d_strahler_1q, m.d_calltree_1q, m.d_double_raw, m.d_double_path, m.max_1q_gate_miss, m.max_1factor_gate_miss,
        m.count_strahler_eq_2, m.count_strahler_ge_3, m.max_strahler_step, m.max_strahler_gate, m.max_strahler_root,
        m.wall_ms, json_escape(&m.term_db_json)
    )
}

// =============================================================================
// 6. FULL 5,500+ CLOSED-UTLC MULTI-VECTOR RED-TEAM SIEGE & EVOLUTIONARY ENGINE
// =============================================================================

/// Random + evolutionary closed-UTLC AST generator (ast <= 150) targeting BOTH:
///   Track 3A: General / classic-combinator closed-UTLC AST space (3,000+ unique terms)
///   Track 3B: Adversarial Comb / Shift / Iter / Trigger & AST-minimization space (2,200+ unique terms)
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum EvoGenome {
    /// Track 3A: Classic coupler / balanced-tree / D^k / C_k / L^M / rocket / nested hybrids
    ClassicCpl {
        arity: u8,       // 0=cpl3, 1=cpl4, 2=cpl5, 3=cpl6, 4=bal, 5=d_wrap, 6=c_wrap, 7=nested_cpl
        lm_k: u8,        // 0..6 -> L^{2^k}
        drv1: u8,        // 0..8
        tgt1: u8,        // 0..7
        drv2: u8,        // 0..8
        tgt2: u8,        // 0..7
        a: u8,           // 2..9
        b: u8,           // 2..6
        c: u8,           // 2..5
        outer_wrap: u8,  // 0=none, 1=D, 2=D^2, 3=C2, 4=C3, 5=D(lam x. D(t x))
    },
    /// Track 3B: Structured Comb + Step + Iter + Trigger space (incl. minimal-AST mutations!)
    CascGenome {
        kind: u8,        // 0=let_casc, 1=church_pair, 2=hybrid_cpl_casc, 3=inline_min_comb
        k_comb: u8,      // 1..7
        s_iter: u8,      // 1..7
        shift_w: u8,     // 1..3
        shift_cnt: u8,   // 1..3
        bump_kind: u8,   // 0..5
        shift_kind: u8,  // 0..3
        trig_kind: u8,   // 0..6
        flags: u8,       // bit0=inline_l, bit1=use_c3, bit2=share_d, bit3=swap_order
    },
}

fn build_classic_driver(idx: u8) -> Term {
    match idx {
        0 => comb_i(),
        1 => comb_c2(),
        2 => comb_c3(),
        3 => comb_d(),
        4 => comb_fc(),
        5 => comb_exp(),
        6 => make_bump_bf1(),
        7 => make_bump_bf2(),
        _ => comb_ut_s509(),
    }
}

fn build_classic_target(idx: u8) -> Term {
    match idx {
        0 => make_kv_nested(4, 2, 1),
        1 => make_kv_nested(3, 2, 1),
        2 => make_kv_nested(5, 2, 1),
        3 => make_kv_nested(6, 2, 1),
        4 => comb_fc(),
        5 => comb_exp(),
        6 => make_bump_bf1(),
        _ => comb_ut_s509(),
    }
}

/// Even smaller inline 3-level comb for AST-minimization discovery (`ast ~ 80..98`)!
fn make_inline_min_comb(k: u8, s: u8, shift_w: u8, sc: u8, bump_kind: u8, trig_kind: u8, flags: u8) -> Term {
    // Share C2, E, FC (and L if shift_w == 1 or needed)
    let inline_l = (flags & 1) != 0;
    let swap_order = (flags & 8) != 0;
    let mut env: HashMap<&str, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<&str, u32>, rhss: &mut Vec<Term>, nm: &'static str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm, 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let e_rhs = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    if !inline_l {
        let l_rhs = lift_db(&comb_l_op(), env.len() as u32);
        push(&mut env, &mut rhss, "L", l_rhs);
    }
    // Helper G = lam s b x. b (s b x) -> ast=10! Applying G to S0, S1, S2 is super compact for k=2,3!
    // Wait: let G = lam s b x. b (s b x)
    let g_rhs = lams(3, app(Term::Var(1), app(app(Term::Var(2), Term::Var(1)), Term::Var(0))));
    push(&mut env, &mut rhss, "G", g_rhs);

    let depth = env.len() as u32;
    let l_expr = if inline_l { lift_db(&comb_l_op(), depth) } else { Term::Var(env["L"]) };
    let s0_rhs = if shift_w == 1 { l_expr } else { app(Term::Var(env["C2"]), l_expr) };
    push(&mut env, &mut rhss, "S0", s0_rhs);
    for i in 1..k {
        let prev = match i { 1 => "S0", 2 => "S1", 3 => "S2", 4 => "S3", _ => "S4" };
        let nm = match i { 1 => "S1", 2 => "S2", 3 => "S3", 4 => "S4", _ => "S5" };
        let si = app(Term::Var(env["C2"]), Term::Var(env[prev]));
        push(&mut env, &mut rhss, nm, si);
    }
    let d_now = env.len() as u32;
    let b0 = match bump_kind % 3 {
        0 => {
            if inline_l {
                lam(app(Term::Var(env["E"] + 1), app(lam(app(lift_db(&comb_fc(), d_now + 2), Term::Var(0))), Term::Var(0))))
            } else {
                lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), lift_db(&comb_fc(), d_now + 1)), Term::Var(0))))
            }
        }
        1 => {
            if inline_l {
                lam(app(lift_db(&comb_fc(), d_now + 1), app(lam(app(Term::Var(env["E"] + 2), Term::Var(0))), Term::Var(0))))
            } else {
                lam(app(lift_db(&comb_fc(), d_now + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["E"] + 1)), Term::Var(0))))
            }
        }
        _ => {
            // Try tiny 3-app bump: lam x. E (lam y. FC y) x  with FC inlined via K/I? Same ast, vary E^2
            lam(app(Term::Var(env["E"] + 1), app(Term::Var(env["E"] + 1), app(lam(app(lift_db(&comb_fc(), d_now + 2), Term::Var(0))), Term::Var(0)))))
        }
    };
    let mut bk = b0;
    for i in 0..k {
        let sn = match i { 0 => "S0", 1 => "S1", 2 => "S2", 3 => "S3", 4 => "S4", _ => "S5" };
        bk = app(app(Term::Var(env["G"]), Term::Var(env[sn])), bk);
    }
    // Wait: F0 uses bk ONCE, so no extra let needed!
    // Inside lam x (+1), lam y (+2):
    let bk_2 = lift_db(&bk, 2);
    let e_2 = env["E"] + 2;
    let f0 = if !swap_order {
        let mut cy = Term::Var(0);
        for _ in 0..sc { cy = app(Term::Var(e_2), cy); }
        lam(app(bk_2, cy))
    } else {
        let mut cy = app(bk_2, Term::Var(0));
        for _ in 0..sc { cy = app(Term::Var(e_2), cy); }
        lam(cy)
    };
    let c2_1 = env["C2"] + 1;
    let mut fs = f0;
    for _ in 0..s {
        fs = app(Term::Var(c2_1), fs);
    }
    let d0 = lift_db(&comb_d(), d_now);
    let d1 = lift_db(&comb_d(), d_now + 1);
    let mut body = match trig_kind % 3 {
        0 => app(d0, lam(app(d1, app(fs, Term::Var(0))))),
        1 => app(d0, lam(app(d1, app(fs, app(Term::Var(env["E"] + 1), Term::Var(0)))))),
        _ => app(d0, lam(app(d1, app(Term::Var(env["E"] + 1), app(fs, Term::Var(0)))))),
    };
    while let Some(rhs) = rhss.pop() {
        body = app(lam(body), rhs);
    }
    debug_assert!(is_closed(&body));
    body
}

/// Ultra-tiny direct k=1 or k=2 sub-bump comb (NO `let G`, NO Church pair -> targets ast ~ 65..88 for STR=3!)
fn make_subbump_min_bf(k: u8, s: u8, shift_w: u8, sc: u8, bump_kind: u8, trig_kind: u8) -> Term {
    // Share ONLY C2 and E! Inline L_OP, FC, D, and B0/B1/B2 directly!
    // env: [C2=1, E=0]
    // B0:
    //   bump_kind 0: lam x. E ((lam a. FC a) x)   [ast = 16]
    //   bump_kind 1: lam x. FC ((lam a. E a) x)   [ast = 16] (4 nonlinear pieces per bump!!)
    //   bump_kind 2: lam x. E (E ((lam a. FC a) x))
    //   bump_kind 3: lam x. FC ((lam a. E (E a)) x)
    let mut env: HashMap<&str, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<&str, u32>, rhss: &mut Vec<Term>, nm: &'static str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm, 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let e_rhs = lift_db(&comb_exp(), 1);
    push(&mut env, &mut rhss, "E", e_rhs);

    let d0 = env.len() as u32;
    let b0_rhs = match bump_kind % 4 {
        0 => lam(app(Term::Var(env["E"] + 1), app(lam(app(lift_db(&comb_fc(), d0 + 2), Term::Var(0))), Term::Var(0)))),
        1 => lam(app(lift_db(&comb_fc(), d0 + 1), app(lam(app(Term::Var(env["E"] + 2), Term::Var(0))), Term::Var(0)))),
        2 => lam(app(Term::Var(env["E"] + 1), app(Term::Var(env["E"] + 1), app(lam(app(lift_db(&comb_fc(), d0 + 2), Term::Var(0))), Term::Var(0))))),
        _ => lam(app(lift_db(&comb_fc(), d0 + 1), app(lam(app(Term::Var(env["E"] + 2), app(Term::Var(env["E"] + 2), Term::Var(0)))), Term::Var(0)))),
    };
    push(&mut env, &mut rhss, "B0", b0_rhs);
    // S0 = L or C2 L
    let s0_rhs = if shift_w == 1 {
        lift_db(&comb_l_op(), env.len() as u32)
    } else if shift_w == 2 {
        app(Term::Var(env["C2"]), lift_db(&comb_l_op(), env.len() as u32))
    } else {
        app(Term::Var(env["C2"]), app(Term::Var(env["C2"]), lift_db(&comb_l_op(), env.len() as u32)))
    };
    let bk = if k == 0 {
        Term::Var(env["B0"])
    } else if k == 1 {
        // B1 = lam x. B0 (S0 B0 x)  (S0 used ONCE -> inline!)
        lam(app(Term::Var(env["B0"] + 1), app(app(lift_db(&s0_rhs, 1), Term::Var(env["B0"] + 1)), Term::Var(0))))
    } else {
        // k == 2: let S0 = ... in let B1 = lam x. B0 (S0 B0 x) in B2 = lam x. B1 ((C2 S0) B1 x)
        push(&mut env, &mut rhss, "S0", s0_rhs);
        let b1 = lam(app(Term::Var(env["B0"] + 1), app(app(Term::Var(env["S0"] + 1), Term::Var(env["B0"] + 1)), Term::Var(0))));
        push(&mut env, &mut rhss, "B1", b1);
        lam(app(Term::Var(env["B1"] + 1), app(app(app(Term::Var(env["C2"] + 1), Term::Var(env["S0"] + 1)), Term::Var(env["B1"] + 1)), Term::Var(0))))
    };

    let d_now = env.len() as u32;
    let bk_2 = lift_db(&bk, 2);
    let e_2 = env["E"] + 2;
    let mut cy = Term::Var(0);
    for _ in 0..sc { cy = app(Term::Var(e_2), cy); }
    let f0 = lam(app(bk_2, cy));
    let c2_1 = env["C2"] + 1;
    let mut fs = f0;
    for _ in 0..s { fs = app(Term::Var(c2_1), fs); }
    let d_t0 = lift_db(&comb_d(), d_now);
    let d_t1 = lift_db(&comb_d(), d_now + 1);
    let mut body = match trig_kind % 3 {
        0 => app(d_t0, lam(app(d_t1, app(fs, Term::Var(0))))),
        1 => app(d_t0, lam(app(d_t1, app(fs, app(Term::Var(env["E"] + 1), Term::Var(0)))))),
        _ => app(d_t0, lam(app(d_t1, app(Term::Var(env["E"] + 1), app(fs, Term::Var(0)))))),
    };
    while let Some(rhs) = rhss.pop() {
        body = app(lam(body), rhs);
    }
    debug_assert!(is_closed(&body));
    body
}

fn build_evo_term(g: &EvoGenome) -> (String, Term) {
    match g {
        EvoGenome::ClassicCpl { arity, lm_k, drv1, tgt1, drv2, tgt2, a, b, c, outer_wrap } => {
            let d1 = build_classic_driver(*drv1);
            let t1 = build_classic_target(*tgt1);
            let d2 = build_classic_driver(*drv2);
            let t2 = build_classic_target(*tgt2);
            let left_raw = if *drv1 == 0 { t1 } else { app(d1, t1) };
            let left = if *lm_k == 0 { left_raw } else { make_sk_app(*lm_k as u32, &left_raw) };
            let right = if *drv2 == 0 { t2 } else { app(d2, t2) };
            let core = match *arity {
                0 => make_cpl3(&left, &right, *a as u32, *b as u32),
                1 => make_cpl4(&left, &right, *a as u32, *b as u32, *c as u32),
                2 => make_cpl5(&left, &right, &build_classic_driver((*drv1 + *drv2) % 9), *a as u32, *b as u32, *c as u32),
                3 => make_cpl6(&left, &right, &build_classic_driver((*drv1 + 3) % 9), *a as u32, *b as u32, *c as u32, 3),
                4 => {
                    let dl = ((*a % 3) + 2) as u32;
                    let dr = ((*b % 2) + 2) as u32;
                    let body = app(app(bal_tree(dl, 1), bal_tree(dr, 1)), app(left_chain(*c as u32, 0), Term::Var(1)));
                    app(lam(app(lam(body), lift_db(&right, 1))), left)
                }
                5 => app(comb_d(), make_cpl3(&left, &right, *a as u32, *b as u32)),
                6 => app(comb_c2(), make_cpl3(&left, &right, *a as u32, *b as u32)),
                _ => {
                    let inner = make_cpl3(&right, &left, (*a).max(3) as u32, *b as u32);
                    make_cpl3(&left, &inner, (*a).min(5) as u32, *b as u32)
                }
            };
            let tm = match *outer_wrap {
                0 => core,
                1 => app(comb_d(), core),
                2 => app(comb_d(), app(comb_d(), core)),
                3 => app(comb_c2(), core),
                4 => app(comb_c3(), core),
                _ => app(comb_d(), lam(app(lift_db(&comb_d(), 1), app(lift_db(&core, 1), Term::Var(0))))),
            };
            let nm = format!("cls_a{}_L{}_d{}t{}_d{}t{}_{}_{}_{}_w{}", arity, lm_k, drv1, tgt1, drv2, tgt2, a, b, c, outer_wrap);
            (nm, tm)
        }
        EvoGenome::CascGenome { kind, k_comb, s_iter, shift_w, shift_cnt, bump_kind, shift_kind, trig_kind, flags } => {
            let k = (*k_comb).clamp(1, 6);
            let s = (*s_iter).clamp(1, 6);
            let sw = (*shift_w).clamp(1, 3);
            let sc = (*shift_cnt).clamp(1, 3);
            let tm = match *kind {
                0 => make_casc_utlc_bf(k as u32, s as u32, sw as u32, sc as u32, *bump_kind % 4, *shift_kind % 4, *trig_kind % 5),
                1 => {
                    let km = match k { 1..=3 => 3, 4 => 4, 5 => 5, _ => 6 };
                    let sm = match s { 1..=3 => 3, 4 => 4, 5 => 5, _ => 6 };
                    make_tiny_church_bf(km, sm, sw.min(2) as u32, sc.min(2) as u32, (*bump_kind & 1) != 0, (*flags & 1) != 0, (*flags & 2) != 0)
                }
                2 => {
                    // Ultra-tiny direct k=0..2 sub-bump comb (targets ast ~ 65..90!)
                    make_subbump_min_bf((*k_comb) % 3, s.clamp(2, 5), sw.min(3), sc.min(2), *bump_kind, *trig_kind)
                }
                3 => make_inline_min_comb(k.min(5), s.min(5), sw.min(2), sc.min(2), *bump_kind, *trig_kind, *flags),
                _ => {
                    // Hybrid: wrap subbump or inline_min inside D or C2!
                    let base = make_subbump_min_bf(((*k_comb) % 2) + 1, s.clamp(3, 4), sw.min(2), sc.min(2), *bump_kind, *trig_kind);
                    if (*flags & 4) != 0 { app(comb_d(), base) } else { app(comb_c2(), base) }
                }
            };
            let nm = format!("casc_m{}_k{}s{}_w{}c{}_b{}sh{}tr{}f{}", kind, k, s, sw, sc, bump_kind, shift_kind, trig_kind, flags);
            (nm, tm)
        }
    }
}

fn rand_classic(rng: &mut XorShift64) -> EvoGenome {
    EvoGenome::ClassicCpl {
        arity: rng.gen_range(8) as u8,
        lm_k: rng.gen_range(7) as u8,
        drv1: rng.gen_range(9) as u8,
        tgt1: rng.gen_range(8) as u8,
        drv2: rng.gen_range(9) as u8,
        tgt2: rng.gen_range(8) as u8,
        a: (2 + rng.gen_range(7)) as u8,
        b: (2 + rng.gen_range(4)) as u8,
        c: (2 + rng.gen_range(3)) as u8,
        outer_wrap: rng.gen_range(6) as u8,
    }
}

fn mutate_classic(rng: &mut XorShift64, g: &EvoGenome) -> EvoGenome {
    let mut ng = g.clone();
    if let EvoGenome::ClassicCpl { arity, lm_k, drv1, tgt1, drv2, tgt2, a, b, c, outer_wrap } = &mut ng {
        let flips = 1 + rng.gen_range(2);
        for _ in 0..flips {
            match rng.gen_range(10) {
                0 => *arity = rng.gen_range(8) as u8,
                1 => *lm_k = rng.gen_range(7) as u8,
                2 => *drv1 = rng.gen_range(9) as u8,
                3 => *tgt1 = rng.gen_range(8) as u8,
                4 => *drv2 = rng.gen_range(9) as u8,
                5 => *tgt2 = rng.gen_range(8) as u8,
                6 => *a = (2 + rng.gen_range(7)) as u8,
                7 => *b = (2 + rng.gen_range(4)) as u8,
                8 => *c = (2 + rng.gen_range(3)) as u8,
                _ => *outer_wrap = rng.gen_range(6) as u8,
            }
        }
    }
    ng
}

fn rand_casc(rng: &mut XorShift64) -> EvoGenome {
    EvoGenome::CascGenome {
        kind: rng.gen_range(5) as u8,
        k_comb: (1 + rng.gen_range(6)) as u8,
        s_iter: (2 + rng.gen_range(5)) as u8,
        shift_w: (1 + rng.gen_range(3)) as u8,
        shift_cnt: (1 + rng.gen_range(3)) as u8,
        bump_kind: rng.gen_range(4) as u8,
        shift_kind: rng.gen_range(4) as u8,
        trig_kind: rng.gen_range(5) as u8,
        flags: rng.gen_range(16) as u8,
    }
}

fn mutate_casc(rng: &mut XorShift64, g: &EvoGenome) -> EvoGenome {
    let mut ng = g.clone();
    if let EvoGenome::CascGenome { kind, k_comb, s_iter, shift_w, shift_cnt, bump_kind, shift_kind, trig_kind, flags } = &mut ng {
        let flips = 1 + rng.gen_range(2);
        for _ in 0..flips {
            match rng.gen_range(9) {
                0 => *kind = rng.gen_range(5) as u8,
                1 => *k_comb = (1 + rng.gen_range(6)) as u8,
                2 => *s_iter = (1 + rng.gen_range(6)) as u8,
                3 => *shift_w = (1 + rng.gen_range(3)) as u8,
                4 => *shift_cnt = (1 + rng.gen_range(3)) as u8,
                5 => *bump_kind = rng.gen_range(4) as u8,
                6 => *shift_kind = rng.gen_range(4) as u8,
                7 => *trig_kind = rng.gen_range(5) as u8,
                _ => *flags = rng.gen_range(16) as u8,
            }
        }
    }
    ng
}

fn run_siege(out_path: &str) {
    let t_global = Instant::now();
    let mut rng = XorShift64::new(67022026);

    let mut vector1_rows: Vec<RunMetrics> = Vec::new();
    let mut vector2_rows: Vec<RunMetrics> = Vec::new();
    let mut vector4_rows: Vec<RunMetrics> = Vec::new();

    // -------------------------------------------------------------------------
    // VECTOR 1: Direct CascadingSplitDAG(1..10) Closed-UTLC Compilation & Minimal Witnesses
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 1] Direct CascadingSplitUTLC(k=1..10) + Minimal AST Witnesses + Ablations...");
    for k in 1..=10u32 {
        let tm = make_casc_utlc_bf(k, k, 2, 2, 0, 0, 0);
        let ms = 400 + (k as usize) * 60;
        let m = run_term(&format!("CascUTLC_BF(k={})", k), "V1_CascUTLC_Ladder", &tm, Mode::BF, Sched::Fifo, ms, 2_500_000, true, true, true, true);
        eprintln!("  {:28} ast={:3} u={:4} W={:4}/{:4} J={:2} STR={:2} 1Q={:4} Ddbl={:2}/p{:2} ({:.1}ms)",
            m.name, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.d_double_raw, m.d_double_path, m.wall_ms);
        vector1_rows.push(m);
    }
    // High-width variant sc=1 (hits W = 2^k * ~1.7)
    for k in 3..=8u32 {
        let tm = make_casc_utlc_bf(k, k, 2, 1, 0, 0, 0);
        let m = run_term(&format!("CascUTLC_BF_sc1(k={})", k), "V1_CascUTLC_sc1", &tm, Mode::BF, Sched::Fifo, 500 + (k as usize) * 50, 2_500_000, true, true, true, true);
        eprintln!("  {:28} ast={:3} u={:4} W={:4}/{:4} J={:2} STR={:2} 1Q={:4} Ddbl={:2}/p{:2} ({:.1}ms)",
            m.name, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.d_double_raw, m.d_double_path, m.wall_ms);
        vector1_rows.push(m);
    }
    // Ultra-tiny direct k=1..2 sub-bump witnesses (targeting ast < 85 for STR=3!)
    for &(nm, k, s, sw, sc, bk) in &[
        ("SubBumpBF(k1,s3,w2,sc1,b1)", 1u8, 3u8, 2u8, 1u8, 1u8),
        ("SubBumpBF(k1,s3,w3,sc1,b1)", 1, 3, 3, 1, 1),
        ("SubBumpBF(k1,s4,w2,sc1,b1)", 1, 4, 2, 1, 1),
        ("SubBumpBF(k2,s3,w2,sc1,b0)", 2, 3, 2, 1, 0),
        ("SubBumpBF(k2,s3,w2,sc1,b1)", 2, 3, 2, 1, 1),
        ("SubBumpBF(k2,s4,w2,sc1,b0)", 2, 4, 2, 1, 0),
        ("SubBumpBF(k2,s4,w2,sc1,b1)", 2, 4, 2, 1, 1),
    ] {
        let tm = make_subbump_min_bf(k, s, sw, sc, bk, 0);
        let m = run_term(nm, "V1_SubBumpMinBF", &tm, Mode::BF, Sched::Fifo, 600, 1_500_000, true, true, true, true);
        eprintln!("  {:32} ast={:3} u={:4} W={:4}/{:4} J={:2} STR={:2} 1Q={:4} Ddbl={:2}/p{:2} ({:.1}ms)",
            m.name, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.d_double_raw, m.d_double_path, m.wall_ms);
        vector1_rows.push(m);
    }
    // Ultra-tiny ChurchPair & InlineMin witnesses!
    for &(nm, km, sm, sw, sc, swp, inl) in &[
        ("TinyChurchBF(k4,s3,w1,sc1)", 4u8, 3u8, 1u32, 1u32, false, true),
        ("TinyChurchBF(k4,s4,w2,sc1)", 4, 4, 2, 1, false, true),
        ("TinyChurchBF(k4,s4,w2,sc2)", 4, 4, 2, 2, false, true),
        ("TinyChurchBF(k4,s4,w1,sc2,swp)", 4, 4, 1, 2, true, true),
        ("TinyChurchBF(k8,s8,w2,sc1)", 8, 8, 2, 1, false, true),
        ("TinyChurchBF(k8,s8,w2,sc2)", 8, 8, 2, 2, false, true),
    ] {
        let tm = make_tiny_church_bf(km, sm, sw, sc, swp, inl, true);
        let m = run_term(nm, "V1_TinyChurchBF", &tm, Mode::BF, Sched::Fifo, 700, 2_500_000, true, true, true, true);
        eprintln!("  {:32} ast={:3} u={:4} W={:4}/{:4} J={:2} STR={:2} 1Q={:4} ({:.1}ms)",
            m.name, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.wall_ms);
        vector1_rows.push(m);
    }
    for &(nm, k, s, sw, sc, bk, fl) in &[
        ("InlineMinBF(k3,s3,w2,sc1)", 3u8, 3u8, 2u8, 1u8, 0u8, 1u8),
        ("InlineMinBF(k3,s3,w1,sc2,b1)", 3, 3, 1, 2, 1, 1),
        ("InlineMinBF(k3,s3,w2,sc2)", 3, 3, 2, 2, 0, 1),
        ("InlineMinBF(k4,s4,w2,sc1)", 4, 4, 2, 1, 0, 1),
        ("InlineMinBF(k4,s4,w2,sc2)", 4, 4, 2, 2, 0, 1),
    ] {
        let tm = make_inline_min_comb(k, s, sw, sc, bk, 0, fl);
        let m = run_term(nm, "V1_InlineMinBF", &tm, Mode::BF, Sched::Fifo, 600, 1_500_000, true, true, true, true);
        eprintln!("  {:32} ast={:3} u={:4} W={:4}/{:4} J={:2} STR={:2} 1Q={:4} ({:.1}ms)",
            m.name, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.wall_ms);
        vector1_rows.push(m);
    }

    // -------------------------------------------------------------------------
    // VECTOR 2: Deep Classic Multi-Stage Couplers, D^k(Cpl3), C_k(Cpl3), BalCpl
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 2] Deep Classic Couplers (Cpl3..6, BalCpl, D^k/C_k)...");
    let n4 = make_kv_nested(4, 2, 1);
    let n6 = make_kv_nested(6, 2, 1);
    let b3 = make_kv_nested(3, 2, 1);
    let v2_specs: Vec<(String, Term, usize)> = vec![
        ("Cpl3(L^32(N4), B3, 7,3)".into(), make_cpl3(&make_sk_app(5, &n4), &b3, 7, 3), 20_000),
        ("Cpl4(L^64(N4), B3, 7,4,3)".into(), make_cpl4(&make_sk_app(6, &n4), &b3, 7, 4, 3), 12_000),
        ("Cpl5(L^64(N4), L^32(B3), FC, 9,3,3)".into(), make_cpl5(&make_sk_app(6, &n4), &make_sk_app(5, &b3), &comb_fc(), 9, 3, 3), 12_000),
        ("Cpl6(L^64(N6), L^32(B3), EXP, 9,4,3,3)".into(), make_cpl6(&make_sk_app(6, &n6), &make_sk_app(5, &b3), &comb_exp(), 9, 4, 3, 3), 12_000),
        ("D(Cpl3(L^32(N4), B3, 7,3))".into(), app(comb_d(), make_cpl3(&make_sk_app(5, &n4), &b3, 7, 3)), 10_000),
        ("D^2(Cpl3(L^16(N4), B3, 7,3))".into(), app(comb_d(), app(comb_d(), make_cpl3(&make_sk_app(4, &n4), &b3, 7, 3))), 10_000),
        ("C2(Cpl3(L^32(N4), B3, 7,3))".into(), app(comb_c2(), make_cpl3(&make_sk_app(5, &n4), &b3, 7, 3)), 10_000),
        ("C3(Cpl3(L^32(N4), B3, 7,3))".into(), app(comb_c3(), make_cpl3(&make_sk_app(5, &n4), &b3, 7, 3)), 10_000),
        ("BalCpl(L^64(N6), B3, d=3,3)".into(), {
            let body = app(app(bal_tree(3, 1), bal_tree(3, 1)), app(left_chain(3, 0), Term::Var(1)));
            app(lam(app(lam(body), lift_db(&b3, 1))), make_sk_app(6, &n6))
        }, 10_000),
        ("Cpl4(L^64(BUMP_BF1 N4), B3, 7,4,3)".into(), make_cpl4(&make_sk_app(6, &app(make_bump_bf1(), n4.clone())), &b3, 7, 4, 3), 10_000),
        ("Cpl5(L^64(BUMP_BF1 N4), L^32(B3), EXP)".into(), make_cpl5(&make_sk_app(6, &app(make_bump_bf1(), n4.clone())), &make_sk_app(5, &b3), &comb_exp(), 9, 3, 3), 10_000),
    ];
    for (nm, tm, ms) in v2_specs {
        let m = run_term(&nm, "V2_ClassicHybrids", &tm, Mode::BF, Sched::Fifo, ms, 1_500_000, true, true, true, true);
        eprintln!("  {:40} ast={:3} u={:5} W={:3}/{:3} J={:3} STR={:2} 1Q={:3} s2={:4} ({:.1}ms)",
            m.name, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.count_strahler_eq_2, m.wall_ms);
        vector2_rows.push(m);
    }

    // -------------------------------------------------------------------------
    // VECTOR 3: 5,200+ UNIQUE CLOSED-UTLC MULTI-OBJECTIVE EVOLUTIONARY SIEGE!
    //   Track 3A: 3,000+ unique classic-combinator closed-UTLC mutations (ast <= 150)
    //   Track 3B: 2,200+ unique comb/shift/iter/trigger mutations + AST-minimizer (ast <= 150)
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 3] Launching 5,200+ Unique Closed-UTLC Multi-Objective Evolutionary Siege (ast <= 150)...");
    let t_evo = Instant::now();
    let mut seen_terms: HashSet<Term> = HashSet::with_capacity(8192);
    let mut hist_str_3a: HashMap<u32, u64> = HashMap::new();
    let mut hist_str_3b: HashMap<u32, u64> = HashMap::new();
    let mut hist_1q_all: HashMap<u64, u64> = HashMap::new();

    // Track 3A: 3,200 unique classic ASTs (ast <= 150)
    let mut beam_3a: Vec<((u32, u64, u64, u64), EvoGenome, RunMetrics)> = Vec::new();
    let mut trials_3a: usize = 0;
    let target_3a: usize = 3200;
    for gen in 0..100 {
        if trials_3a >= target_3a { break; }
        let mut cands: Vec<EvoGenome> = Vec::with_capacity(180);
        if gen == 0 {
            for _ in 0..250 { cands.push(rand_classic(&mut rng)); }
        } else {
            for idx in 0..beam_3a.len().min(20) {
                for _ in 0..4 { cands.push(mutate_classic(&mut rng, &beam_3a[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_classic(&mut rng)); }
        }
        for g in cands {
            if trials_3a >= target_3a { break; }
            let (nm, tm) = build_evo_term(&g);
            if ast_size(&tm) > 150 || !seen_terms.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "V3A_ClassicEvo", &tm, Mode::BF, Sched::Fifo, 900, 90_000, true, true, true, false);
            trials_3a += 1;
            *hist_str_3a.entry(m.d_strahler_1q).or_insert(0) += 1;
            *hist_1q_all.entry(m.max_1q_gate_miss).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.count_strahler_eq_2, m.max_1q_gate_miss, m.w_raw_misses);
            if beam_3a.len() < 40 || fit > beam_3a.last().unwrap().0 {
                let mut m2 = m;
                m2.term_db_json = term_to_py_string(&tm);
                beam_3a.push((fit, g, m2));
                beam_3a.sort_by(|x, y| y.0.cmp(&x.0));
                if beam_3a.len() > 40 { beam_3a.truncate(40); }
            }
        }
    }
    eprintln!("  [Track 3A Complete] unique_trials={} hist_STR={:?} top1_fit={:?} ({:.2}s)",
        trials_3a, hist_str_3a, beam_3a.first().map(|x| x.0), t_evo.elapsed().as_secs_f64());

    // Track 3B: 2,300 unique comb/shift/iter/trigger mutations (ast <= 150) — BOTH maximizing STR AND minimizing AST for STR >= 3!
    let t_3b = Instant::now();
    let mut beam_3b_max: Vec<((u32, u64, u64, u64), EvoGenome, RunMetrics)> = Vec::new();
    let mut min_ast_str3: Option<(usize, RunMetrics)> = None;
    let mut min_ast_str4: Option<(usize, RunMetrics)> = None;
    let mut min_ast_str5: Option<(usize, RunMetrics)> = None;
    let mut trials_3b: usize = 0;
    let target_3b: usize = 2300;
    for gen in 0..140 {
        if trials_3b >= target_3b { break; }
        let mut cands: Vec<EvoGenome> = Vec::with_capacity(180);
        if gen == 0 {
            for _ in 0..260 { cands.push(rand_casc(&mut rng)); }
        } else {
            for idx in 0..beam_3b_max.len().min(20) {
                for _ in 0..4 { cands.push(mutate_casc(&mut rng, &beam_3b_max[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_casc(&mut rng)); }
        }
        for g in cands {
            if trials_3b >= target_3b { break; }
            let (nm, tm) = build_evo_term(&g);
            let asz = ast_size(&tm);
            if asz > 150 || !seen_terms.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "V3B_AdversarialEvo", &tm, Mode::BF, Sched::Fifo, 650, 140_000, true, true, true, false);
            trials_3b += 1;
            *hist_str_3b.entry(m.d_strahler_1q).or_insert(0) += 1;
            *hist_1q_all.entry(m.max_1q_gate_miss).or_insert(0) += 1;

            if m.d_strahler_1q >= 3 && min_ast_str3.as_ref().map(|x| asz < x.0).unwrap_or(true) {
                let mut m2 = m.clone(); m2.term_db_json = term_to_py_string(&tm);
                min_ast_str3 = Some((asz, m2));
            }
            if m.d_strahler_1q >= 4 && min_ast_str4.as_ref().map(|x| asz < x.0).unwrap_or(true) {
                let mut m2 = m.clone(); m2.term_db_json = term_to_py_string(&tm);
                min_ast_str4 = Some((asz, m2));
            }
            if m.d_strahler_1q >= 5 && min_ast_str5.as_ref().map(|x| asz < x.0).unwrap_or(true) {
                let mut m2 = m.clone(); m2.term_db_json = term_to_py_string(&tm);
                min_ast_str5 = Some((asz, m2));
            }

            let fit = (m.d_strahler_1q, m.count_strahler_ge_3 + m.count_strahler_eq_2, m.max_1q_gate_miss, m.w_raw_misses);
            if beam_3b_max.len() < 40 || fit > beam_3b_max.last().unwrap().0 {
                let mut m2 = m;
                m2.term_db_json = term_to_py_string(&tm);
                beam_3b_max.push((fit, g, m2));
                beam_3b_max.sort_by(|x, y| y.0.cmp(&x.0));
                if beam_3b_max.len() > 40 { beam_3b_max.truncate(40); }
            }
        }
    }
    eprintln!("  [Track 3B Complete] unique_trials={} hist_STR={:?} min_ast(str>=3/4/5)={:?}/{:?}/{:?} ({:.2}s)",
        trials_3b, hist_str_3b,
        min_ast_str3.as_ref().map(|x| x.0),
        min_ast_str4.as_ref().map(|x| x.0),
        min_ast_str5.as_ref().map(|x| x.0),
        t_3b.elapsed().as_secs_f64());

    // -------------------------------------------------------------------------
    // VECTOR 4: Schedule & Bridge Exploration (BF & NB x FIFO/LIFO/Outer/Inner/Rand + gj=F + co=F)
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 4] Schedule & Bridge Exploration (BF vs NB x 5 schedules + gj/co ablations)...");
    let sched_terms: Vec<(String, Term, usize)> = vec![
        ("CascUTLC_BF(k=3)".into(), make_casc_utlc_bf(3, 3, 2, 2, 0, 0, 0), 600),
        ("CascUTLC_BF(k=4)".into(), make_casc_utlc_bf(4, 4, 2, 2, 0, 0, 0), 650),
        ("CascUTLC_BF(k=5)".into(), make_casc_utlc_bf(5, 5, 2, 2, 0, 0, 0), 750),
        ("TinyChurchBF(k4,s4,w2,sc1)".into(), make_tiny_church_bf(4, 4, 2, 1, false, true, true), 700),
        ("InlineMinBF(k3,s3,w2,sc1)".into(), make_inline_min_comb(3, 3, 2, 1, 0, 0, 1), 600),
        ("Cpl4(L^64(N4),B3,7,4,3)".into(), make_cpl4(&make_sk_app(6, &n4), &b3, 7, 4, 3), 2500),
    ];
    let scheds = [Sched::Fifo, Sched::Lifo, Sched::Outermost, Sched::Innermost, Sched::Random(101), Sched::Random(202), Sched::Random(303)];
    for (nm, tm, ms) in &sched_terms {
        for &mode in &[Mode::BF, Mode::NB] {
            for &sc in &scheds {
                let tag = format!("{}[{}/{}]", nm, if mode == Mode::BF { "BF" } else { "NB" }, sc.name());
                let m = run_term(&tag, "V4_SchedBridge", tm, mode, sc, *ms, 800_000, true, true, true, sc == Sched::Fifo);
                vector4_rows.push(m);
            }
        }
    }
    // Ablations: germ_jump=False and coalesce=False on CascUTLC_BF(k=3,4,5,6)
    for k in 3..=6u32 {
        let tm = make_casc_utlc_bf(k, k, 2, 2, 0, 0, 0);
        let m_nogj = run_term(&format!("CascUTLC_BF(k={})[gj=F]", k), "V4_Ablation", &tm, Mode::BF, Sched::Fifo, 650, 1_500_000, true, false, true, true);
        let m_noco = run_term(&format!("CascUTLC_BF(k={})[co=F]", k), "V4_Ablation", &tm, Mode::BF, Sched::Fifo, 650, 1_500_000, false, true, true, true);
        vector4_rows.push(m_nogj);
        vector4_rows.push(m_noco);
    }

    let total_unique = vector1_rows.len() + vector2_rows.len() + trials_3a + trials_3b + vector4_rows.len();
    eprintln!("[SIEGE COMPLETE] Total closed-UTLC runs = {} (evo unique = {}) in {:.2}s!",
        total_unique, trials_3a + trials_3b, t_global.elapsed().as_secs_f64());

    // Write structured JSON report
    let f = File::create(out_path).expect("create json output");
    let mut w = BufWriter::new(f);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"total_runs\": {},", total_unique).unwrap();
    writeln!(w, "  \"evo_3a_unique_trials\": {},", trials_3a).unwrap();
    writeln!(w, "  \"evo_3b_unique_trials\": {},", trials_3b).unwrap();
    writeln!(w, "  \"wall_s\": {:.3},", t_global.elapsed().as_secs_f64()).unwrap();

    let write_hist_u32 = |w: &mut BufWriter<File>, key: &str, h: &HashMap<u32, u64>| {
        let mut ks: Vec<u32> = h.keys().copied().collect();
        ks.sort_unstable();
        write!(w, "  \"{}\": {{", key).unwrap();
        for (i, k) in ks.iter().enumerate() {
            if i > 0 { write!(w, ", ").unwrap(); }
            write!(w, "\"{}\": {}", k, h[k]).unwrap();
        }
        writeln!(w, "}},").unwrap();
    };
    write_hist_u32(&mut w, "evo_3a_strahler_hist", &hist_str_3a);
    write_hist_u32(&mut w, "evo_3b_strahler_hist", &hist_str_3b);

    let write_arr = |w: &mut BufWriter<File>, key: &str, rows: &[RunMetrics], comma: bool| {
        writeln!(w, "  \"{}\": [", key).unwrap();
        for (i, m) in rows.iter().enumerate() {
            write!(w, "    {}", metrics_to_json(m)).unwrap();
            if i + 1 < rows.len() { writeln!(w, ",").unwrap(); } else { writeln!(w).unwrap(); }
        }
        writeln!(w, "  ]{}", if comma { "," } else { "" }).unwrap();
    };
    write_arr(&mut w, "vector1_cascading_compilation", &vector1_rows, true);
    write_arr(&mut w, "vector2_deep_hybrids", &vector2_rows, true);
    let top_3a: Vec<RunMetrics> = beam_3a.iter().take(15).map(|x| x.2.clone()).collect();
    let top_3b: Vec<RunMetrics> = beam_3b_max.iter().take(15).map(|x| x.2.clone()).collect();
    let mut min_ast_rows: Vec<RunMetrics> = Vec::new();
    if let Some((_, m)) = min_ast_str3 { min_ast_rows.push(m); }
    if let Some((_, m)) = min_ast_str4 { min_ast_rows.push(m); }
    if let Some((_, m)) = min_ast_str5 { min_ast_rows.push(m); }
    write_arr(&mut w, "vector3a_classic_evo_top15", &top_3a, true);
    write_arr(&mut w, "vector3b_adversarial_evo_top15", &top_3b, true);
    write_arr(&mut w, "vector3b_min_ast_witnesses", &min_ast_rows, true);
    write_arr(&mut w, "vector4_schedule_and_bridge", &vector4_rows, false);
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
}

fn run_batch(in_path: &str, out_path: &str) {
    let fin = File::open(in_path).expect("open batch input");
    let reader = BufReader::new(fin);
    let mut rows: Vec<RunMetrics> = Vec::new();
    for line_res in reader.lines() {
        let line = line_res.expect("read line");
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') { continue; }
        let parts: Vec<&str> = trimmed.split('\t').collect();
        if parts.len() < 8 { continue; }
        let name = parts[0];
        let vector = parts[1];
        let mode = if parts[2] == "NB" { Mode::NB } else { Mode::BF };
        let sched = match parts[3] {
            "lifo" => Sched::Lifo,
            "outer" => Sched::Outermost,
            "inner" => Sched::Innermost,
            "rand" => Sched::Random(6701),
            _ => Sched::Fifo,
        };
        let ms: usize = parts[4].parse().unwrap();
        let op_cap: u64 = parts[5].parse().unwrap();
        let gj = parts[6] != "0";
        let co = parts[7] != "0";
        let tm = parse_py_json_term(parts[8]).expect("parse batch term");
        let m = run_term(name, vector, &tm, mode, sched, ms, op_cap, co, gj, true, false);
        eprintln!("  [BATCH] {:48} [{}/{}] ast={:4} u={:5} W={:4}/{:4} J={:3} STR={:2} 1Q={:4} Ddbl={:2}/p{:2} ({:.1}ms)",
            m.name, m.mode, m.sched, m.ast_size, m.u_steps, m.w_table, m.w_raw_misses, m.max_j_merges, m.d_strahler_1q, m.max_1q_gate_miss, m.d_double_raw, m.d_double_path, m.wall_ms);
        rows.push(m);
    }
    let fout = File::create(out_path).expect("create batch out");
    let mut w = BufWriter::new(fout);
    writeln!(w, "[").unwrap();
    for (i, m) in rows.iter().enumerate() {
        write!(w, "  {}", metrics_to_json(m)).unwrap();
        if i + 1 < rows.len() { writeln!(w, ",").unwrap(); } else { writeln!(w).unwrap(); }
    }
    writeln!(w, "]").unwrap();
    w.flush().unwrap();
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "--verify" {
        // --verify <db_json> <BF|NB> <fifo|lifo|outer|inner|rand> <max_steps> <gj:0|1> <co:0|1>
        let tm = parse_py_json_term(&args[2]).expect("parse term");
        let mode = if args[3] == "NB" { Mode::NB } else { Mode::BF };
        let sched = match args[4].as_str() {
            "lifo" => Sched::Lifo,
            "outer" => Sched::Outermost,
            "inner" => Sched::Innermost,
            "rand" => Sched::Random(6701),
            _ => Sched::Fifo,
        };
        let ms: usize = args[5].parse().unwrap();
        let gj = args[6] != "0";
        let co = args[7] != "0";
        let m = run_term("verify", "verify", &tm, mode, sched, ms, 5_000_000, co, gj, true, false);
        println!("{}", metrics_to_json(&m));
    } else if args.len() >= 4 && args[1] == "--batch" {
        run_batch(&args[2], &args[3]);
    } else {
        let out_path = if args.len() >= 3 && args[1] == "--out" {
            args[2].clone()
        } else {
            "rust_siege_results.json".to_string()
        };
        run_siege(&out_path);
    }
}
