//! Sprint 68 — Track 68G1 (`High-Ray Quotient BF Siege & Copy-Tax Crucible`)
//! Candidate 101 (`s8s10-cdd101`).
//!
//! Blazing-fast zero-dependency Safe-Rust `BF` `OpNet` Evaluator with 3 Quotient Modes:
//!   - Mode 0 (`Baseline`):   Standard `BF` `OpNet` + `PR9StrahlerTable` (no erasure/clamping)
//!   - Mode 1 (`LoopErase`):  Sound certified `FixesGeOne` single-`L` self-loop erasure (`w -> id`)
//!   - Mode 2 (`HighRayClamp`): Full sound `Germs/README.md` §3 Free-End High-Ray Clamp at EVERY
//!       `APP` func port `(A, 0)`, `APP` arg port `(A, 1)`, and `λ` body port `(L, 2)`:
//!       * Rule 2.1: Certified pure shift `w|_{[1,∞)}(t) = t + d` (`d >= 0`, incl. `FixesGeOne` `d=0`) -> `Id` / `x_0^d`
//!       * Rule 2.2: Certified pure negative shift `w|_{[1,∞)}(t) = X^m(t)` (`m >= 1`) -> `X^m`
//!       * Rule 2.3: Certified factor-level `FixesGeOne` prefix & `[1,∞)`-guarded interior stripping
//!       ALL certification queries run on the SAME `RangeTableEngine` so zero hidden complexity is ever masked!
//!
//! Includes:
//!   - Exact PR #9 §4 per-gate conservation assertion (`M_g == |T_g^final| + J_g` at EVERY active gate!)
//!   - Exact per-query Horton-Strahler order `D_strahler^{1Q}` (tracked across BOTH `PN` and `Clamp` queries!)
//!   - 5-Vector 10,000+ Closed-UTLC Adversarial Red-Team Siege & Copy-Tax Crucible!
//!
//! Compile: `rustc -C opt-level=3 highray_quotient_siege.rs -o highray_quotient_siege.exe`

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

// =============================================================================
// 1. DE BRUIJN CLOSED-UTLC AST + EXACT S8S10 COMBINATOR LIBRARY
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

// Exact S8S10 closed-UTLC combinators (verified against comm_dir_redteam_audit.py & AltShape/terms.json!)
fn comb_i() -> Term { lam(Term::Var(0)) }
fn comb_d() -> Term { lam(app(Term::Var(0), Term::Var(0))) }
fn comb_k() -> Term { lams(2, Term::Var(1)) }
fn comb_ct() -> Term { lams(2, Term::Var(1)) }
fn comb_cf() -> Term { lams(2, Term::Var(0)) }
fn comb_c2() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), Term::Var(0)))) }
fn comb_c3() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), Term::Var(0))))) }
fn comb_l_op() -> Term { lams(2, app(Term::Var(1), Term::Var(0))) }
fn comb_fc() -> Term { lam(app(lam(app(Term::Var(0), comb_i())), lam(Term::Var(1)))) }
fn comb_exp() -> Term { lam(app(app(comb_k(), Term::Var(0)), comb_i())) }
fn comb_kdup() -> Term { lam(app(lam(Term::Var(1)), Term::Var(0))) }

// Exact UT_S509 = app(C2, lams(2, app(1, app(D, lam(1)))))
fn comb_ut_s509() -> Term {
    app(comb_c2(), lams(2, app(Term::Var(1), app(comb_d(), lam(Term::Var(1))))))
}
fn comb_s50() -> Term { lam(app(Term::Var(0), lam(Term::Var(1)))) }
fn comb_swap1() -> Term { lams(2, app(Term::Var(0), Term::Var(1))) }
fn comb_ut_ua() -> Term {
    lam(apps(app(comb_d(), comb_s50()), &[app(comb_swap1(), Term::Var(0)), comb_i()]))
}
fn comb_m0_body() -> Term {
    lam(app(Term::Var(0), lam(app(Term::Var(1), lam(app(Term::Var(0), Term::Var(1)))))))
}
fn comb_m1_body() -> Term {
    lam(app(Term::Var(0), lam(app(Term::Var(1), lam(app(Term::Var(1), Term::Var(0)))))))
}
fn comb_m0() -> Term { app(comb_d(), comb_m0_body()) }
fn comb_m1() -> Term { app(comb_d(), comb_m1_body()) }
fn comb_tm11() -> Term {
    parse_py_json_term("[[[[1],0]],[[[0,[[1,[[1,[1]]]]]]],[[0,[[1,[[1,0]]]]]]]]").unwrap()
}
fn comb_tm215() -> Term {
    parse_py_json_term("[[[[1,1]]],[[[[1],0]],[[[0,[[1,[[[[[0,[0]]],[1]]],[[1,[1]]]]]]]],[[0,[[[[1],0]],[[[[[[[1]],0],[0]]],[1,[[[1,0],0]]]]]]]]]]]").unwrap()
}
fn comb_drd() -> Term {
    app(app(comb_d(), lams(2, app(Term::Var(0), app(Term::Var(0), Term::Var(1))))), comb_d())
}
fn comb_b68() -> Term {
    parse_py_json_term("[[[[[[[1,[1,0]]]],[[[[[1,0],[0]]]],[[[[[1,0]]],[1]]]]],[[1,0]]],[[[[[[1,[[1,0],[0]]],[0]]]],[[[[[1,0]]],[1]]]],[[[0]],[0]]]]]").unwrap()
}
fn comb_f0r() -> Term {
    parse_py_json_term("[[[[[2,[2,1]],[[[3,1],0]]]]]]").unwrap()
}
fn comb_read_pn(b: Term) -> Term {
    apps(b, &[lam(app(Term::Var(0), lift_db(&comb_d(), 1))), lam(app(Term::Var(0), lift_db(&comb_i(), 1))), comb_kdup()])
}

fn comb_bump_bf1() -> Term {
    lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))
}
fn comb_bump_bf2() -> Term {
    lam(app(lift_db(&comb_fc(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), Term::Var(0))))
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
fn make_kv_nested(k: u32, d: u32, e: u32) -> Term {
    let mut cur = Term::Var(k);
    for j in (0..k).rev() { cur = app(cur, Term::Var(j)); }
    for _ in 0..e { cur = app(cur, Term::Var(0)); }
    lams(k + d, cur)
}
fn make_sk_app(k: u32, target: &Term) -> Term {
    let mut cur = app(Term::Var(0), lift_db(target, k + 2));
    for j in (0..k).rev() { cur = app(lam(cur), app(Term::Var(j + 1), Term::Var(0))); }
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
fn make_l_pow(m: u32, t: &Term) -> Term {
    let mut cur = t.clone();
    for _ in 0..m { cur = app(comb_l_op(), cur); }
    cur
}

fn make_casc_utlc_bf(k: u32, s: u32, shift_w: u32, shift_cnt: u32, bump_kind: u8, shift_kind: u8, trig_kind: u8) -> Term {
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

    let b0 = match bump_kind {
        0 => lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0)))),
        1 => lam(app(Term::Var(env["FC"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["E"] + 1)), Term::Var(0)))),
        2 => lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1))), Term::Var(0)))),
        _ => lam(app(Term::Var(env["E"] + 1), app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0))))),
    };
    push_let(&mut env, &mut rhss, "B0", b0);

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
        _ => app(lam(app(app(Term::Var(0), Term::Var(0)), Term::Var(0))), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
    };
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

fn make_tiny_church_bf(k_mode: u8, s_mode: u8, shift_w: u32, sc: u32) -> Term {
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
    let depth = env.len() as u32;
    let c2_4 = env["C2"] + 4;
    let sp = lam(app(
        Term::Var(0),
        lam(lam(lam(app(
            app(Term::Var(0), app(Term::Var(c2_4), Term::Var(2))),
            lam(app(Term::Var(2), app(app(Term::Var(3), Term::Var(2)), Term::Var(0)))),
        )))),
    ));
    let l_expr = lift_db(&comb_l_op(), depth);
    let s0 = if shift_w == 1 { l_expr } else { app(Term::Var(env["C2"]), l_expr) };
    let b0 = lam(app(Term::Var(env["E"] + 1), app(lam(app(lift_db(&comb_fc(), depth + 2), Term::Var(0))), Term::Var(0))));
    let p0 = lam(app(app(Term::Var(0), lift_db(&s0, 1)), lift_db(&b0, 1)));
    let pk = match k_mode {
        4 => app(app(Term::Var(env["C4"]), sp), p0),
        8 => app(app(Term::Var(env["C2"]), app(Term::Var(env["C4"]), sp)), p0),
        _ => app(app(lift_db(&church_n(k_mode as u32), depth), sp), p0),
    };
    let mut cy = Term::Var(0);
    for _ in 0..sc { cy = app(Term::Var(env["E"] + 4), cy); }
    let f0 = lam(app(Term::Var(2), cy));
    let c2_3 = env["C2"] + 3;
    let fs = match s_mode {
        4 => app(app(Term::Var(env["C4"] + 3), Term::Var(c2_3)), f0),
        8 => app(app(Term::Var(env["C4"] + 3), Term::Var(env["C4"] + 3)), f0),
        _ => app(Term::Var(c2_3), app(Term::Var(c2_3), app(Term::Var(c2_3), f0))),
    };
    let d2 = lift_db(&comb_d(), depth + 2);
    let d3 = lift_db(&comb_d(), depth + 3);
    let cont = lam(lam(app(d2, lam(app(d3, app(fs, Term::Var(0)))))));
    let mut body = app(pk, cont);
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Parametric comb with ARBITRARY closed seed `seed_b0` (for testing non-FixesGeOne / open-box / COMM-built bumps!).
fn make_seeded_comb(seed_b0: &Term, k: u32, s: u32, shift_w: u32, pre_l: u32, trig_kind: u8) -> Term {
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
    let d_rhs = lift_db(&comb_d(), env.len() as u32);
    push_let(&mut env, &mut rhss, "D", d_rhs);

    let mut b0 = lift_db(seed_b0, env.len() as u32);
    for _ in 0..pre_l {
        b0 = app(Term::Var(env["L"]), b0);
    }
    push_let(&mut env, &mut rhss, "B0", b0);

    let s0 = match shift_w {
        0 => Term::Var(env["C2"]),
        1 => Term::Var(env["L"]),
        2 => app(Term::Var(env["C2"]), Term::Var(env["L"])),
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
    let bk_v = env[&format!("B{}", k)] + 1;
    let f0 = match trig_kind & 3 {
        0 => lam(app(Term::Var(bk_v), app(Term::Var(env["E"] + 1), Term::Var(0)))),
        1 => lam(app(Term::Var(bk_v), Term::Var(0))),
        2 => lam(app(Term::Var(env["E"] + 1), app(Term::Var(bk_v), Term::Var(0)))),
        _ => lam(app(Term::Var(bk_v), app(Term::Var(env["E"] + 1), app(Term::Var(env["E"] + 1), Term::Var(0))))),
    };
    push_let(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let d_now = env.len() as u32;
    let mut body = match (trig_kind >> 2) & 3 {
        0 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
        1 => app(app(Term::Var(fv), lift_db(&comb_d(), d_now)), lift_db(&comb_i(), d_now)),
        2 => app(Term::Var(dv), app(Term::Var(fv), lift_db(&comb_d(), d_now))),
        _ => app(app(lift_db(&comb_ut_s509(), d_now), app(Term::Var(fv), lift_db(&comb_d(), d_now))), lift_db(&comb_i(), d_now)),
    };
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Multi-`λ` open-box bump cascades (NOT single-`L` self-loops — explicitly crafted to bypass Mode 1 & attack Mode 2!).
fn make_open_box_seed(variant: u8) -> Term {
    match variant {
        // 0: λf. λx. f (EXP (L_OP FC x)) -> applied to I or cascaded as 2-arg box!
        0 => lams(2, app(Term::Var(1), app(lift_db(&comb_exp(), 2), app(app(lift_db(&comb_l_op(), 2), lift_db(&comb_fc(), 2)), Term::Var(0))))),
        // 1: λf. λx. EXP (L_OP FC (f x))
        1 => lams(2, app(lift_db(&comb_exp(), 2), app(app(lift_db(&comb_l_op(), 2), lift_db(&comb_fc(), 2)), app(Term::Var(1), Term::Var(0))))),
        // 2: λx. D (EXP (L_OP FC x)) -> bump enters (N, 0) fan directly!
        2 => lam(app(lift_db(&comb_d(), 1), app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))),
        // 3: λx. (λy. y (y I)) (EXP (L_OP FC x)) -> bump into N fan with asymmetric continuation
        3 => lam(app(lam(app(Term::Var(0), app(Term::Var(0), lift_db(&comb_i(), 2)))), app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))),
        // 4: λx. (λy. y x) (EXP (L_OP FC x)) -> fan splits x into both direct and bumped paths!
        4 => lam(app(lam(app(Term::Var(0), Term::Var(1))), app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))),
        // 5: λf. λx. D (f (EXP (L_OP FC x)))
        5 => lams(2, app(lift_db(&comb_d(), 2), app(Term::Var(1), app(lift_db(&comb_exp(), 2), app(app(lift_db(&comb_l_op(), 2), lift_db(&comb_fc(), 2)), Term::Var(0)))))),
        // 6: λx. UT_S509 (EXP (L_OP FC x)) I  (non-FixesGeOne + bump hybrid!)
        6 => lam(apps(lift_db(&comb_ut_s509(), 1), &[app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))), lift_db(&comb_i(), 1)])),
        // 7: λx. EXP (L_OP FC (UT_S509 x I))
        7 => lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), apps(lift_db(&comb_ut_s509(), 1), &[Term::Var(0), lift_db(&comb_i(), 1)])))),
        // 8: λx. KDUP (EXP (L_OP FC x))
        8 => lam(app(lift_db(&comb_kdup(), 1), app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))),
        // 9: λf. (λg. g (g I)) (λx. f (EXP (L_OP FC x)))
        _ => lam(app(
            lam(app(Term::Var(0), app(Term::Var(0), lift_db(&comb_i(), 2)))),
            lam(app(Term::Var(1), app(lift_db(&comb_exp(), 2), app(app(lift_db(&comb_l_op(), 2), lift_db(&comb_fc(), 2)), Term::Var(0))))),
        )),
    }
}

/// 2-lambda open-box cascade where NO intermediate box is a single-`L` self-loop!
fn make_open_box_2lam_casc(variant: u8, k: u32, s: u32) -> Term {
    // H0 = λf. λx. f (EXP (L_OP FC x))  [or variant 1: λf. λx. EXP (L_OP FC (f x))]
    // H_{i+1} = λf. λx. H_i (S_i (H_i f)) x
    // Final: D (λx. D (C2^s (H_k I) x))   or   D (λx. D (H_k (H_k ... I) x))!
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

    let h0 = if variant == 0 {
        lams(2, app(Term::Var(1), app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), Term::Var(0)))))
    } else {
        lams(2, app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), app(Term::Var(1), Term::Var(0)))))
    };
    push_let(&mut env, &mut rhss, "H0", h0);
    let s0 = app(Term::Var(env["C2"]), Term::Var(env["L"]));
    push_let(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = format!("H{}", i - 1);
        let sp = format!("S{}", i - 1);
        // H_i = λf. λx. H_{i-1} (S_{i-1} (H_{i-1} f)) x
        let hi = lams(2, app(app(Term::Var(env[&hp] + 2), app(Term::Var(env[&sp] + 2), app(Term::Var(env[&hp] + 2), Term::Var(1)))), Term::Var(0)));
        push_let(&mut env, &mut rhss, &format!("H{}", i), hi);
    }
    let hk_v = env[&format!("H{}", k)] + 1;
    let f0 = lam(app(app(Term::Var(hk_v), lift_db(&comb_i(), env.len() as u32 + 1)), app(Term::Var(env["E"] + 1), Term::Var(0))));
    push_let(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let mut body = app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0)))));
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Pure-{C2, L_OP, D, I} ablation (ZERO EXP, ZERO FC, ZERO BUMP_BF_1!) AND optional inline-D for standard FIFO!
fn make_pure_tower_comb(k: u32, s: u32, inline_d: bool, use_bump: bool) -> Term {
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
    if use_bump {
        let e_rhs = lift_db(&comb_exp(), env.len() as u32);
        push_let(&mut env, &mut rhss, "E", e_rhs);
        let fc_rhs = lift_db(&comb_fc(), env.len() as u32);
        push_let(&mut env, &mut rhss, "FC", fc_rhs);
        let h0 = lams(2, app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), app(Term::Var(1), Term::Var(0)))));
        push_let(&mut env, &mut rhss, "H0", h0);
    } else {
        // Pure identity-2lam: λf. λx. f x (ZERO EXP, ZERO FC, ZERO BUMP!)
        push_let(&mut env, &mut rhss, "H0", lams(2, app(Term::Var(1), Term::Var(0))));
    }
    let s0 = app(Term::Var(env["C2"]), Term::Var(env["L"]));
    push_let(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = format!("H{}", i - 1);
        let sp = format!("S{}", i - 1);
        let hi = lams(2, app(app(Term::Var(env[&hp] + 2), app(Term::Var(env[&sp] + 2), app(Term::Var(env[&hp] + 2), Term::Var(1)))), Term::Var(0)));
        push_let(&mut env, &mut rhss, &format!("H{}", i), hi);
    }
    let hk_v = env[&format!("H{}", k)] + 1;
    let f0 = if use_bump {
        lam(app(app(Term::Var(hk_v), lift_db(&comb_i(), env.len() as u32 + 1)), app(Term::Var(env["E"] + 1), Term::Var(0))))
    } else {
        lam(app(app(Term::Var(hk_v), lift_db(&comb_i(), env.len() as u32 + 1)), Term::Var(0)))
    };
    push_let(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push_let(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let d_now = env.len() as u32;
    let mut body = if inline_d {
        // Inline D directly in body so `(λy. y y) (λx. ...)` is the VERY FIRST redex in standard FIFO!!
        app(lift_db(&comb_d(), d_now), lam(app(lift_db(&comb_d(), d_now + 1), app(Term::Var(fv + 1), Term::Var(0)))))
    } else {
        let d_rhs = lift_db(&comb_d(), d_now);
        push_let(&mut env, &mut rhss, "D", d_rhs);
        let fv2 = env[&format!("F{}", s)];
        let dv = env["D"];
        app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv2 + 1), Term::Var(0)))))
    };
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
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

    /// Check if `u` is EXACTLY `0^{z} 1` (i.e. `z` zeros followed by a single `1`).
    fn is_zeros_then_one(&self, u: u32, z: u64) -> bool {
        if u == 0 { return false; }
        let nu = self.nodes[u as usize];
        if nu.len != z + 1 { return false; }
        if z == 0 {
            nu.first_sym == 1 && nu.first_cnt == 1
        } else {
            nu.first_sym == 0 && nu.first_cnt == z && nu.last_sym == 1 && nu.last_cnt == 1
        }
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
            let al = na.left; let ar = na.right;
            if self.nodes[al as usize].height >= self.nodes[ar as usize].height {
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
            let bl = nb.left; let br = nb.right;
            if self.nodes[br as usize].height >= self.nodes[bl as usize].height {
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
        if k <= llen { self.prefix(nu.left, k) }
        else { let r = self.prefix(nu.right, k - llen); self.concat(nu.left, r) }
    }

    fn suffix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 { return u; }
        if u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return 0; }
        if nu.is_run { return self.mk_run(nu.bit, nu.len - k); }
        let llen = self.nodes[nu.left as usize].len;
        if k < llen { let l = self.suffix(nu.left, k); self.concat(l, nu.right) }
        else { self.suffix(nu.right, k - llen) }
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

    fn lcp(&self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 { return 0; }
        if u == v { return self.nodes[u as usize].len; }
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
            if a == b && oa == ob { matched += rem_a; continue; }
            if na.is_run && nb.is_run {
                if na.bit != nb.bit { break; }
                let m = rem_a.min(rem_b);
                matched += m;
                if rem_a > m { s1.push((a, oa + m)); }
                if rem_b > m { s2.push((b, ob + m)); }
                continue;
            }
            if oa == 0 && ob == 0 && na.first_sym != nb.first_sym { break; }
            let expand_a = !na.is_run && (nb.is_run || na.height >= nb.height);
            let expand_b = !nb.is_run && (na.is_run || nb.height >= na.height);
            if expand_a {
                let llen = self.nodes[na.left as usize].len;
                if oa < llen { s1.push((na.right, 0)); s1.push((na.left, oa)); }
                else { s1.push((na.right, oa - llen)); }
            } else { s1.push((a, oa)); }
            if expand_b {
                let llen = self.nodes[nb.left as usize].len;
                if ob < llen { s2.push((nb.right, 0)); s2.push((nb.left, ob)); }
                else { s2.push((nb.right, ob - llen)); }
            } else { s2.push((b, ob)); }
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
// 3. EXACT `FusedPiece` & `RangeTableEngine` WITH PR #9 §4 + STRAHLER ORDER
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
            if slope_sh == 0 { Some((0, frac)) }
            else if slope_sh < 0 {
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
            let lp1 = st.len(p1); let lq1 = st.len(q1);
            let lp2 = st.len(p2); let lq2 = st.len(q2);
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
// 4. S8S10 WIRE DAG + 9-RULE `BF` `OpNet` WITH MODES 0, 1, 2
// =============================================================================

#[derive(Clone, Copy, Debug)]
enum Wire {
    Id,
    X,
    Raise0(u32),
    Lift(i32),
    Cat(i32, i32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum QMode {
    Baseline = 0,
    LoopErase = 1,
    HighRayClamp = 2,
}

impl QMode {
    fn from_u8(v: u8) -> Self {
        match v {
            1 => QMode::LoopErase,
            2 => QMode::HighRayClamp,
            _ => QMode::Baseline,
        }
    }
    fn name(&self) -> &'static str {
        match self {
            QMode::Baseline => "M0_Base",
            QMode::LoopErase => "M1_LoopErase",
            QMode::HighRayClamp => "M2_HighRayClamp",
        }
    }
}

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
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x;
        x
    }
    fn gen_range(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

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

fn is_pos_principal(tag: u8) -> bool { matches!(tag, b'L' | b'P' | b'+' | b'H') }

/// Exact `Germs/README.md` §3 free-end port test:
/// `A_0` (APP func), `A_1` (APP arg), and `L_2` (λ body) — ALL three have `-` polarity!
#[inline]
fn is_free_end_port(nodes: &HashMap<i32, (u8, i32, i32)>, port: (i32, u8)) -> bool {
    if port.0 < 0 { return false; }
    let tag = nodes[&port.0].0;
    (tag == b'A' && (port.1 == 0 || port.1 == 1)) || (tag == b'L' && port.1 == 2)
}

struct RangeTableEngine {
    st: BitStore,
    enable_coalesce: bool,
    enable_germ_jump: bool,
    cache: HashMap<i32, Vec<FusedPiece>>,
    z_memo: HashMap<i32, (i64, i64)>,
    t_memo: HashMap<i32, (i64, i64)>,
    fixes_memo: HashMap<i32, bool>,
    clamp_memo: HashMap<i32, (i32, u8)>, // w_out -> (w_new, kind: 0=unchanged_canon, 1=fixes->id, 2=shift_pos, 3=shift_X, 4=strip_cat, 5=nontrivial_highray)

    // PR #9 §4 accounting
    per_gate_misses: HashMap<i32, u64>,
    per_gate_merges: HashMap<i32, u64>,
    total_recursive_calls: u64,
    total_recursive_hits: u64,
    total_recursive_misses: u64,
    total_coalesce_merges: u64,
    total_germ_jumps: u64,

    // Per-query & Strahler tracking (overall = PN + Cert; plus PN-only & Cert-only breakdowns!)
    cur_q_misses: HashMap<i32, u64>,
    max_1q_gate_miss: u64,
    max_1q_pn_miss: u64,
    max_1q_cert_miss: u64,

    global_max_strahler: u32,
    pn_max_strahler: u32,
    cert_max_strahler: u32,
    global_max_calltree: u32,
    count_strahler_eq_2: u64,
    count_strahler_ge_3: u64,
    max_strahler_step: usize,
    max_strahler_gate: i32,
    cur_step: usize,

    // Quotienting stats
    loops_erased: u64,
    clamps_fixes_id: u64,
    clamps_shift_pos: u64,
    clamps_shift_x: u64,
    clamps_strip_cat: u64,
    nontrivial_highray_seen: u64,
    cert_queries: u64,

    op_cap: u64,
    aborted: bool,
}

impl RangeTableEngine {
    fn new(op_cap: u64) -> Self {
        RangeTableEngine {
            st: BitStore::new(),
            enable_coalesce: true,
            enable_germ_jump: true,
            cache: HashMap::with_capacity(256),
            z_memo: HashMap::with_capacity(512),
            t_memo: HashMap::with_capacity(512),
            fixes_memo: HashMap::with_capacity(256),
            clamp_memo: HashMap::with_capacity(256),
            per_gate_misses: HashMap::with_capacity(256),
            per_gate_merges: HashMap::with_capacity(64),
            total_recursive_calls: 0,
            total_recursive_hits: 0,
            total_recursive_misses: 0,
            total_coalesce_merges: 0,
            total_germ_jumps: 0,
            cur_q_misses: HashMap::with_capacity(64),
            max_1q_gate_miss: 0,
            max_1q_pn_miss: 0,
            max_1q_cert_miss: 0,
            global_max_strahler: 0,
            pn_max_strahler: 0,
            cert_max_strahler: 0,
            global_max_calltree: 0,
            count_strahler_eq_2: 0,
            count_strahler_ge_3: 0,
            max_strahler_step: 0,
            max_strahler_gate: 0,
            cur_step: 0,
            loops_erased: 0,
            clamps_fixes_id: 0,
            clamps_shift_pos: 0,
            clamps_shift_x: 0,
            clamps_strip_cat: 0,
            nontrivial_highray_seen: 0,
            cert_queries: 0,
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
        *self.cur_q_misses.entry(k).or_insert(0) += 1;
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
            } else { break; }
        }
        items.push(cur);
        self.cache.insert(k, items);
        if merges > 0 {
            self.total_coalesce_merges += merges;
            *self.per_gate_merges.entry(k).or_insert(0) += merges;
        }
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

    fn eval_core(
        &mut self,
        words: &[Wire],
        k: i32,
        slot: i64,
        frac: u32,
        track_tree: bool,
    ) -> (FusedPiece, (i64, u32), bool, Option<HashMap<i32, (u32, u64, u32)>>) {
        self.total_recursive_calls += 1;
        if self.total_recursive_calls > self.op_cap {
            self.aborted = true;
            return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None);
        }
        if k == 0 {
            return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None);
        }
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
        self.total_recursive_misses += 1;
        *self.per_gate_misses.entry(k).or_insert(0) += 1;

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

        if self.enable_germ_jump {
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
                    self.total_germ_jumps += 1;
                    self.insert_piece(k, pc);
                    let res_m = if track_tree { Some(Self::merge_child_maps(k, child_maps)) } else { None };
                    return (pc, y, true, res_m);
                }
            }
        }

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

    fn record_tree_map(&mut self, map_opt: Option<HashMap<i32, (u32, u64, u32)>>, is_pn: bool) {
        if let Some(m) = map_opt {
            for (g, (s, _l, ct)) in m {
                if ct > self.global_max_calltree { self.global_max_calltree = ct; }
                if s == 2 { self.count_strahler_eq_2 += 1; }
                else if s >= 3 { self.count_strahler_ge_3 += 1; }
                if is_pn {
                    if s > self.pn_max_strahler { self.pn_max_strahler = s; }
                } else {
                    if s > self.cert_max_strahler { self.cert_max_strahler = s; }
                }
                if s > self.global_max_strahler {
                    self.global_max_strahler = s;
                    self.max_strahler_step = self.cur_step;
                    self.max_strahler_gate = g;
                }
            }
        }
    }

    fn flush_query_1q(&mut self, is_pn: bool) {
        for &cnt in self.cur_q_misses.values() {
            if cnt > self.max_1q_gate_miss { self.max_1q_gate_miss = cnt; }
            if is_pn {
                if cnt > self.max_1q_pn_miss { self.max_1q_pn_miss = cnt; }
            } else {
                if cnt > self.max_1q_cert_miss { self.max_1q_cert_miss = cnt; }
            }
        }
        self.cur_q_misses.clear();
    }

    /// Sound O(r) `FixesGeOne` certificate strictly on slots >= 1 (NEVER enters slot 0!).
    fn is_certified_fixes_ge_one(&mut self, words: &[Wire], w: i32, track_tree: bool) -> bool {
        if w == 0 { return true; }
        if let Some(&ok) = self.fixes_memo.get(&w) { return ok; }
        let (d_top, r_top) = self.top_aff(words, w);
        if d_top != 0 {
            self.fixes_memo.insert(w, false);
            return false;
        }
        if r_top <= 1 {
            self.fixes_memo.insert(w, true);
            return true;
        }
        if r_top > 65 {
            self.fixes_memo.insert(w, false);
            return false;
        }
        self.cert_queries += 1;
        self.cur_q_misses.clear();
        let mut s = 1i64;
        let mut ok = false;
        while s <= 64 {
            let (pc, _, _, mp) = self.eval_core(words, w, s, 0, track_tree);
            self.record_tree_map(mp, false);
            if self.aborted { break; }
            match pc {
                FusedPiece::Ray { r, shift } => {
                    ok = r <= s && shift == 0;
                    break;
                }
                FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s && p2 == 0 => {
                    s += 1;
                }
                _ => { ok = false; break; }
            }
        }
        self.flush_query_1q(false);
        self.fixes_memo.insert(w, ok);
        ok
    }

    /// Check if `w_out` agrees on ALL of `[1, ∞)` with a pure shift `t + d` (`d >= 0`, incl. `Id`)
    /// or pure `X^m` (`m >= 1`). Returns `Some(shift_signed)` where `>= 0` means `x_0^d` and `< 0` means `X^{-d}`!
    fn check_pure_highray_shift(&mut self, words: &[Wire], w_out: i32, track_tree: bool) -> Option<i64> {
        if w_out == 0 { return Some(0); }
        let (d_top, r_top) = self.top_aff(words, w_out);
        if d_top >= 0 {
            if r_top <= 1 { return Some(d_top); }
            if r_top > 65 { return None; }
            self.cert_queries += 1;
            self.cur_q_misses.clear();
            let mut s = 1i64;
            let mut ok = false;
            while s <= 64 {
                let (pc, _, _, mp) = self.eval_core(words, w_out, s, 0, track_tree);
                self.record_tree_map(mp, false);
                if self.aborted { break; }
                match pc {
                    FusedPiece::Ray { r, shift } => {
                        ok = r <= s && shift == d_top;
                        break;
                    }
                    FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s + d_top && p2 == 0 => {
                        s += 1;
                    }
                    _ => { ok = false; break; }
                }
            }
            self.flush_query_1q(false);
            if ok { Some(d_top) } else { None }
        } else {
            let m = (-d_top) as u64;
            if m > 64 || r_top > 65 { return None; }
            self.cert_queries += 1;
            self.cur_q_misses.clear();
            let mut s = 1i64;
            let mut ok = false;
            while s <= 65 {
                let (pc, _, _, mp) = self.eval_core(words, w_out, s, 0, track_tree);
                self.record_tree_map(mp, false);
                if self.aborted { break; }
                if s <= m as i64 {
                    match pc {
                        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == 0 => {
                            let need_z = m - (s as u64);
                            if self.st.is_zeros_then_one(p2, need_z) {
                                s += 1;
                            } else { ok = false; break; }
                        }
                        _ => { ok = false; break; }
                    }
                } else {
                    match pc {
                        FusedPiece::Ray { r, shift } => {
                            ok = r <= s && shift == d_top;
                            break;
                        }
                        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s + d_top && p2 == 0 => {
                            s += 1;
                        }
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
                red.remove(0); changed = true;
            }
            while !red.is_empty() && matches!(words[red.last().unwrap().unsigned_abs() as usize], Wire::Lift(_)) {
                red.pop(); changed = true;
            }
            if changed {
                let mut red2 = Vec::with_capacity(red.len());
                for f in red {
                    if red2.last().copied() == Some(-f) { red2.pop(); } else { red2.push(f); }
                }
                red = red2;
            } else { break; }
        }
        red
    }

    fn eval_topsign_online(&mut self, words: &[Wire], k: i32, track_tree: bool) -> i8 {
        self.cur_q_misses.clear();
        let facs = Self::peel_topsign_factors(words, k);
        let mut slot: i64 = 0;
        let mut frac: u32 = 0;
        for f in facs {
            let (_, y, _, map_opt) = self.eval_core(words, f, slot, frac, track_tree);
            if self.aborted { return 0; }
            slot = y.0;
            frac = y.1;
            self.record_tree_map(map_opt, true);
        }
        self.flush_query_1q(true);
        if slot > 0 { 1 } else if frac == 0 { 0 } else { -1 }
    }
}

struct OpNet {
    qmode: QMode,
    sched: Sched,
    rng: XorShift64,
    todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, (u8, i32, i32)>,
    nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>,
    words: Vec<Wire>,
    steps: usize,
    pn_steps: usize,
    ann_hits: usize,
    comm_hits: usize,
    sub1_comm_hits: usize,
    pn_hash: u64,
}

impl OpNet {
    fn new(tm: &Term, qmode: QMode, sched: Sched, eng: &mut RangeTableEngine, track_tree: bool) -> Self {
        let seed = match sched { Sched::Random(s) => s, _ => 42 };
        let mut net = OpNet {
            qmode,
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
            pn_hash: 0xcbf29ce484222325,
        };
        net.compile(tm, eng, track_tree);
        net
    }

    #[inline]
    fn make(&mut self, w: Wire) -> i32 {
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
    fn is_primitive_canonical(&self, w: i32) -> bool {
        if w == 0 || w == 1 || w == -1 { return true; }
        matches!(self.words[w.unsigned_abs() as usize], Wire::Raise0(_))
    }

    /// Sound `Germs/README.md` §3 High-Ray Clamp for wire `w_out` directed OUT OF a free-end port (`A_0`, `A_1`, or `L_2`).
    fn highray_clamp(&mut self, w_out: i32, eng: &mut RangeTableEngine, track_tree: bool) -> i32 {
        if self.is_primitive_canonical(w_out) {
            return w_out;
        }
        if let Some(&(wn, kind)) = eng.clamp_memo.get(&w_out) {
            match kind {
                1 => eng.clamps_fixes_id += 1,
                2 => eng.clamps_shift_pos += 1,
                3 => eng.clamps_shift_x += 1,
                4 => eng.clamps_strip_cat += 1,
                5 => eng.nontrivial_highray_seen += 1,
                _ => {}
            }
            return wn;
        }
        // Rules 2.1 & 2.2: Exact pure shift `t + d` (`d >= 0`) or `X^m` (`m >= 1`) on `[1, ∞)`!
        if let Some(sh) = eng.check_pure_highray_shift(&self.words, w_out, track_tree) {
            let (wn, kind) = if sh == 0 {
                eng.clamps_fixes_id += 1;
                (0, 1u8)
            } else if sh > 0 {
                eng.clamps_shift_pos += 1;
                (self.shift(sh as u32), 2u8)
            } else {
                eng.clamps_shift_x += 1;
                (-self.shift((-sh) as u32), 3u8)
            };
            eng.clamp_memo.insert(w_out, (wn, kind));
            return wn;
        }
        if eng.aborted { return w_out; }

        // Rule 2.3: Factor-level `FixesGeOne` prefix & `[1, ∞)`-guarded interior stripping!
        fn unpack_cat(words: &[Wire], wid: i32, depth: u32, out: &mut Vec<i32>) {
            if wid == 0 { return; }
            if depth >= 6 { out.push(wid); return; }
            match words[wid.unsigned_abs() as usize] {
                Wire::Id => {}
                Wire::Cat(u0, v0) => {
                    let (u, v) = if wid < 0 { (-v0, -u0) } else { (u0, v0) };
                    unpack_cat(words, u, depth + 1, out);
                    unpack_cat(words, v, depth + 1, out);
                }
                _ => out.push(wid),
            }
        }
        let mut raw_facs = Vec::with_capacity(16);
        unpack_cat(&self.words, w_out, 0, &mut raw_facs);
        if raw_facs.len() >= 2 {
            let mut kept: Vec<i32> = Vec::with_capacity(raw_facs.len());
            let mut dropped = false;
            let mut lb: i64 = 1; // guaranteed lower bound on current image of `1` (0 = unknown/<1)
            for f in raw_facs {
                if f == 0 { dropped = true; continue; }
                if lb >= 1 && eng.is_certified_fixes_ge_one(&self.words, f, track_tree) {
                    dropped = true;
                    continue;
                }
                if eng.aborted { return w_out; }
                if kept.last().copied() == Some(-f) {
                    kept.pop();
                    dropped = true;
                    // Recompute conservative lb (reset to 1 only if kept is empty, else 0)
                    lb = if kept.is_empty() { 1 } else { 0 };
                    continue;
                }
                kept.push(f);
                if lb >= 1 {
                    if f == -1 { lb += 1; }
                    else if f == 1 { lb = if lb >= 2 { lb - 1 } else { 0 }; }
                    else {
                        match self.words[f.unsigned_abs() as usize] {
                            Wire::Id => {}
                            Wire::X => { lb = if f < 0 { lb + 1 } else if lb >= 2 { lb - 1 } else { 0 }; }
                            Wire::Raise0(m) => {
                                if f > 0 { lb += m as i64; }
                                else { lb = if lb >= (m as i64) + 1 { lb - (m as i64) } else { 0 }; }
                            }
                            Wire::Lift(_) => { lb = 1; } // Lift(u)(1)=1, strictly increasing => image of [1,∞) stays in [1,∞)!
                            Wire::Cat(_, _) => {
                                let (df, rf) = eng.top_aff(&self.words, f);
                                if rf <= lb && lb + df >= 1 { lb += df; } else { lb = 0; }
                            }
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
                eng.clamps_strip_cat += 1;
                eng.clamp_memo.insert(w_out, (wn, 4));
                return wn;
            }
        }
        eng.nontrivial_highray_seen += 1;
        eng.clamp_memo.insert(w_out, (w_out, 5));
        w_out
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

    fn link(&mut self, a: (i32, u8), b: (i32, u8), mut w: i32, eng: &mut RangeTableEngine, track_tree: bool) {
        if a == b { return; }
        match self.qmode {
            QMode::Baseline => {}
            QMode::LoopErase => {
                if w != 0 && a.0 >= 0 && a.0 == b.0 && self.nodes[&a.0].0 == b'L'
                    && ((a.1 == 1 && b.1 == 2) || (a.1 == 2 && b.1 == 1))
                {
                    if eng.is_certified_fixes_ge_one(&self.words, w, track_tree) {
                        w = 0;
                        eng.loops_erased += 1;
                    }
                }
            }
            QMode::HighRayClamp => {
                if w != 0 && !eng.aborted {
                    if is_free_end_port(&self.nodes, a) {
                        w = self.highray_clamp(w, eng, track_tree);
                    } else if is_free_end_port(&self.nodes, b) {
                        let clamped = self.highray_clamp(-w, eng, track_tree);
                        w = -clamped;
                    }
                }
            }
        }
        self.mate.insert(a, (b, w));
        self.mate.insert(b, (a, -w));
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
            if !compile_mode && a.0 >= -1 && b.0 >= -1 {
                self.link(a, b, w, eng, track_tree);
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
            self.link(a, cur, w, eng, track_tree);
        }
    }

    fn compile(&mut self, tm: &Term, eng: &mut RangeTableEngine, track_tree: bool) {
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
                    let f = *fresh; *fresh -= 1;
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
        self.splice(arcs, true, eng, track_tree);
    }

    fn pop_next_redex(&mut self) -> Option<(i32, i32)> {
        if self.todo.is_empty() { return None; }
        match self.sched {
            Sched::Fifo => self.todo.pop_front(),
            Sched::Lifo => self.todo.pop_back(),
            Sched::Outermost => {
                let mut best_idx = 0usize; let mut best_val = i32::MAX;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let v = i.min(j);
                    if v < best_val { best_val = v; best_idx = idx; }
                }
                self.todo.remove(best_idx)
            }
            Sched::Innermost => {
                let mut best_idx = 0usize; let mut best_val = i32::MIN;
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

#[derive(Clone, Debug)]
struct RunMetrics {
    name: String,
    vector: String,
    qmode: u8,
    sched: String,
    ast_size: usize,
    u_steps: usize,
    halted: bool,
    aborted: bool,
    pn_steps: usize,
    ann_hits: usize,
    comm_hits: usize,
    sub1_comm_hits: usize,
    pn_hash: u64,
    recursive_calls: u64,
    recursive_misses: u64,
    active_gates: usize,
    w_table: u64,
    w_raw: u64,
    max_j: u64,
    d_strahler_1q: u32,
    pn_strahler: u32,
    cert_strahler: u32,
    d_calltree_1q: u32,
    max_1q_gate_miss: u64,
    max_1q_pn_miss: u64,
    max_1q_cert_miss: u64,
    count_str2: u64,
    count_str3: u64,
    max_str_step: usize,
    loops_erased: u64,
    clamps_fixes_id: u64,
    clamps_shift_pos: u64,
    clamps_shift_x: u64,
    clamps_strip_cat: u64,
    nontrivial_highray: u64,
    cert_queries: u64,
    wall_ms: f64,
    term_db: String,
}

fn run_term(
    name: &str,
    vector: &str,
    tm: &Term,
    qmode: QMode,
    sched: Sched,
    max_steps: usize,
    op_cap: u64,
    track_tree: bool,
    keep_term_json: bool,
) -> RunMetrics {
    let t0 = Instant::now();
    debug_assert!(is_closed(tm));
    let mut eng = RangeTableEngine::new(op_cap);
    let mut net = OpNet::new(tm, qmode, sched, &mut eng, track_tree);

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
            let gw1 = net.cat(wa, w);
            let g_bf = net.cat(gw1, -wb);
            sgn = eng.eval_topsign_online(&net.words, g_bf, track_tree);
            if eng.aborted { break; }
            if o != p && sgn == 0 {
                panic!("[{}@st{}] oa!=ob ANN violation in {}!", name, net.steps, qmode.name());
            }
            // Mix PN decision into deterministic FNV-1a trace hash for instant M0==M1==M2 cross-verification!
            net.pn_hash ^= (sgn + 2) as u64;
            net.pn_hash = net.pn_hash.wrapping_mul(0x100000001b3);
            if sgn == 0 { net.ann_hits += 1; }
            else {
                net.comm_hits += 1;
                if sgn < 0 { net.sub1_comm_hits += 1; }
            }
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
            let v = if is_la {
                // Exact Beta-Free bridge `[w]X = cat(Lift(w), X)`!
                let lw = net.make(Wire::Lift(w));
                net.cat(lw, 1)
            } else { w };
            let naux = aux_pol(a).len();
            for t in 0..naux { arcs.push((l[t], r[t], v)); }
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
                for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w)); }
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
                for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0)); }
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
                for t in 0..2 { arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0)); }
            }
        } else {
            panic!("Unexpected redex pair: {}{}", a as char, b as char);
        }
        net.splice(arcs, false, &mut eng, track_tree);
        net.steps += 1;
    }

    // Exact PR #9 §4 conservation check `M_g == |T_g^final| + J_g` at EVERY active gate!
    let mut w_table: u64 = 0; let mut w_raw: u64 = 0; let mut max_j: u64 = 0;
    for (&g, &mg) in &eng.per_gate_misses {
        let tg = eng.cache.get(&g).map(|v| v.len() as u64).unwrap_or(0);
        let jg = *eng.per_gate_merges.get(&g).unwrap_or(&0);
        if !eng.aborted {
            assert_eq!(mg, tg + jg, "PR #9 §4 failure on {} gate {}: M={} != T={} + J={}", name, g, mg, tg, jg);
        }
        if tg > w_table { w_table = tg; }
        if mg > w_raw { w_raw = mg; }
        if jg > max_j { max_j = jg; }
    }

    RunMetrics {
        name: name.to_string(),
        vector: vector.to_string(),
        qmode: qmode as u8,
        sched: sched.name().into(),
        ast_size: ast_size(tm),
        u_steps: net.steps,
        halted: net.todo.is_empty() && !eng.aborted,
        aborted: eng.aborted,
        pn_steps: net.pn_steps,
        ann_hits: net.ann_hits,
        comm_hits: net.comm_hits,
        sub1_comm_hits: net.sub1_comm_hits,
        pn_hash: net.pn_hash,
        recursive_calls: eng.total_recursive_calls,
        recursive_misses: eng.total_recursive_misses,
        active_gates: eng.per_gate_misses.len(),
        w_table,
        w_raw,
        max_j,
        d_strahler_1q: eng.global_max_strahler,
        pn_strahler: eng.pn_max_strahler,
        cert_strahler: eng.cert_max_strahler,
        d_calltree_1q: eng.global_max_calltree,
        max_1q_gate_miss: eng.max_1q_gate_miss,
        max_1q_pn_miss: eng.max_1q_pn_miss,
        max_1q_cert_miss: eng.max_1q_cert_miss,
        count_str2: eng.count_strahler_eq_2,
        count_str3: eng.count_strahler_ge_3,
        max_str_step: eng.max_strahler_step,
        loops_erased: eng.loops_erased,
        clamps_fixes_id: eng.clamps_fixes_id,
        clamps_shift_pos: eng.clamps_shift_pos,
        clamps_shift_x: eng.clamps_shift_x,
        clamps_strip_cat: eng.clamps_strip_cat,
        nontrivial_highray: eng.nontrivial_highray_seen,
        cert_queries: eng.cert_queries,
        wall_ms: t0.elapsed().as_secs_f64() * 1000.0,
        term_db: if keep_term_json { term_to_py_string(tm) } else { String::new() },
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
        "{{\"name\":\"{}\",\"vector\":\"{}\",\"qmode\":{},\"sched\":\"{}\",\"ast_size\":{},\"u\":{},\"halted\":{},\"aborted\":{},\"pn\":{},\"ann\":{},\"comm\":{},\"sub1_comm\":{},\"pn_hash\":\"{:016x}\",\"rec_calls\":{},\"rec_misses\":{},\"active_gates\":{},\"W_table\":{},\"W_raw\":{},\"max_J\":{},\"D_strahler_1Q\":{},\"pn_strahler\":{},\"cert_strahler\":{},\"D_calltree_1Q\":{},\"max_1q_gate_miss\":{},\"max_1q_pn_miss\":{},\"max_1q_cert_miss\":{},\"count_str2\":{},\"count_str3\":{},\"max_str_step\":{},\"loops_erased\":{},\"clamps_fixes_id\":{},\"clamps_shift_pos\":{},\"clamps_shift_x\":{},\"clamps_strip_cat\":{},\"nontrivial_highray\":{},\"cert_queries\":{},\"wall_ms\":{:.3},\"term_db\":\"{}\"}}",
        json_escape(&m.name), json_escape(&m.vector), m.qmode, m.sched,
        m.ast_size, m.u_steps, m.halted, m.aborted, m.pn_steps, m.ann_hits, m.comm_hits, m.sub1_comm_hits,
        m.pn_hash, m.recursive_calls, m.recursive_misses, m.active_gates,
        m.w_table, m.w_raw, m.max_j, m.d_strahler_1q, m.pn_strahler, m.cert_strahler, m.d_calltree_1q,
        m.max_1q_gate_miss, m.max_1q_pn_miss, m.max_1q_cert_miss, m.count_str2, m.count_str3, m.max_str_step,
        m.loops_erased, m.clamps_fixes_id, m.clamps_shift_pos, m.clamps_shift_x, m.clamps_strip_cat,
        m.nontrivial_highray, m.cert_queries, m.wall_ms, json_escape(&m.term_db)
    )
}

// =============================================================================
// 5. RANDOM & EVOLUTIONARY CLOSED-UTLC GENERATORS FOR 10,000+ MODE-2 RED-TEAM SIEGE
// =============================================================================

fn build_comb_atom(idx: u8) -> Term {
    match idx % 18 {
        0 => comb_i(),
        1 => comb_d(),
        2 => comb_k(),
        3 => comb_c2(),
        4 => comb_c3(),
        5 => comb_l_op(),
        6 => comb_fc(),
        7 => comb_exp(),
        8 => comb_kdup(),
        9 => comb_bump_bf1(),
        10 => comb_bump_bf2(),
        11 => comb_ut_s509(),
        12 => comb_ut_ua(),
        13 => comb_m0_body(),
        14 => comb_m1_body(),
        15 => make_kv_nested(4, 2, 1),
        16 => make_kv_nested(3, 2, 1),
        _ => comb_read_pn(comb_ct()),
    }
}

/// Generate a pure random closed de Bruijn UTLC term (mix of raw λ/app/var AND lifted combinator atoms!).
fn gen_random_closed_term(rng: &mut XorShift64, depth: u32, budget: usize, allow_atoms: bool) -> Term {
    if budget <= 1 {
        if depth > 0 && (!allow_atoms || rng.gen_range(10) < 7) {
            return Term::Var(rng.gen_range(depth as usize) as u32);
        }
        return if allow_atoms { lift_db(&build_comb_atom(rng.gen_range(18) as u8), depth) } else { comb_i() };
    }
    if depth == 0 {
        let r = rng.gen_range(10);
        if r < 4 {
            return lam(gen_random_closed_term(rng, 1, budget - 1, allow_atoms));
        } else if r < 9 {
            let b1 = 1 + rng.gen_range(budget - 1);
            let b2 = (budget - 1).saturating_sub(b1).max(1);
            return app(
                gen_random_closed_term(rng, 0, b1, allow_atoms),
                gen_random_closed_term(rng, 0, b2, allow_atoms),
            );
        } else {
            return build_comb_atom(rng.gen_range(18) as u8);
        }
    }
    let r = rng.gen_range(12);
    if r < 3 {
        Term::Var(rng.gen_range(depth as usize) as u32)
    } else if r < 6 {
        lam(gen_random_closed_term(rng, depth + 1, budget - 1, allow_atoms))
    } else if r < 11 {
        let b1 = 1 + rng.gen_range(budget - 1);
        let b2 = (budget - 1).saturating_sub(b1).max(1);
        app(
            gen_random_closed_term(rng, depth, b1, allow_atoms),
            gen_random_closed_term(rng, depth, b2, allow_atoms),
        )
    } else if allow_atoms {
        lift_db(&build_comb_atom(rng.gen_range(18) as u8), depth)
    } else {
        Term::Var(rng.gen_range(depth as usize) as u32)
    }
}

/// High-ray attack genome explicitly targeting Mode 2 (non-FixesGeOne seeds, open-box bumps,
/// L_OP^m lifts, C2^k cascades, couplers, fan injections, AND schedule choice!).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct AttackGenome {
    family: u8,     // 0=seeded_comb, 1=open_box_2lam, 2=lifted_casc, 3=cpl_hybrid, 4=c2_tower_comm, 5=let_dag_mix
    seed_id: u8,    // 0..19
    k: u8,          // 1..5
    s: u8,          // 1..5
    shift_w: u8,    // 0..3
    pre_l: u8,      // 0..4
    trig: u8,       // 0..15
    wrap: u8,       // 0..7
    sched_id: u8,   // 0=fifo, 1=lifo, 2=outer, 3=inner
}

fn build_attack_seed(id: u8) -> Term {
    match id % 20 {
        0 => comb_bump_bf1(),
        1 => comb_bump_bf2(),
        2 => lam(apps(lift_db(&comb_ut_s509(), 1), &[Term::Var(0), lift_db(&comb_i(), 1)])),
        3 => lam(apps(lift_db(&comb_ut_s509(), 1), &[lift_db(&comb_i(), 1), Term::Var(0)])),
        4 => lam(apps(lift_db(&comb_ut_s509(), 1), &[Term::Var(0), Term::Var(0)])),
        5 => comb_kdup(),
        6 => comb_ut_ua(),
        7 => lam(app(lift_db(&comb_b68(), 1), Term::Var(0))),
        8 => lam(app(lift_db(&comb_d(), 1), lam(app(Term::Var(0), lam(app(Term::Var(1), lam(app(Term::Var(3), app(Term::Var(0), Term::Var(1)))))))))),
        9 => lam(app(lift_db(&comb_d(), 1), lam(app(Term::Var(0), lam(app(Term::Var(1), lam(app(Term::Var(3), app(Term::Var(1), Term::Var(0)))))))))),
        10 => lam(app(app(lift_db(&comb_d(), 1), lams(2, app(Term::Var(0), app(Term::Var(0), app(Term::Var(2), Term::Var(1)))))), lift_db(&comb_d(), 1))),
        11 => make_open_box_seed(0),
        12 => make_open_box_seed(1),
        13 => make_open_box_seed(2),
        14 => make_open_box_seed(3),
        15 => make_open_box_seed(4),
        16 => make_open_box_seed(6),
        17 => make_open_box_seed(7),
        18 => make_open_box_seed(8),
        _ => lam(app(Term::Var(0), lift_db(&comb_read_pn(comb_ct()), 1))),
    }
}

fn build_attack_term(g: &AttackGenome) -> (String, Term, Sched) {
    let sc = match g.sched_id % 4 {
        0 => Sched::Fifo,
        1 => Sched::Lifo,
        2 => Sched::Outermost,
        _ => Sched::Innermost,
    };
    let k = g.k.clamp(1, 5) as u32;
    let s = g.s.clamp(1, 5) as u32;
    let base = match g.family % 6 {
        0 => {
            let seed = build_attack_seed(g.seed_id);
            make_seeded_comb(&seed, k.min(4), s.min(4), g.shift_w as u32, g.pre_l as u32, g.trig)
        }
        1 => make_open_box_2lam_casc(g.seed_id & 1, k.min(4), s.min(4)),
        2 => {
            let core = make_casc_utlc_bf(k.min(4), s.min(4), (g.shift_w % 3 + 1) as u32, (g.pre_l % 2 + 1) as u32, g.seed_id % 4, g.trig % 4, (g.trig >> 2) % 5);
            make_l_pow((g.pre_l % 4 + 1) as u32, &core)
        }
        3 => {
            let t1 = build_attack_seed(g.seed_id);
            let t2 = build_attack_seed(g.seed_id.wrapping_add(5));
            let left = if g.pre_l > 0 { make_sk_app(g.pre_l.min(4) as u32, &t1) } else { t1 };
            let a = (g.k % 5 + 2) as u32;
            let b = (g.s % 4 + 2) as u32;
            if (g.trig & 1) == 0 { make_cpl3(&left, &t2, a, b) }
            else { make_cpl4(&left, &t2, a, b, (g.shift_w % 3 + 2) as u32) }
        }
        4 => {
            let mut cur = build_attack_seed(g.seed_id);
            for _ in 0..(g.pre_l % 3) { cur = app(comb_l_op(), cur); }
            for _ in 0..k.min(4) { cur = app(comb_c2(), cur); }
            match g.trig % 4 {
                0 => app(comb_d(), lam(app(lift_db(&comb_d(), 1), app(lift_db(&cur, 1), Term::Var(0))))),
                1 => app(app(cur, comb_d()), comb_i()),
                2 => app(comb_d(), app(cur, comb_d())),
                _ => app(cur, comb_m0()),
            }
        }
        _ => {
            // Let-DAG mixing two different seeds with C2, L_OP, and D!
            let s1 = build_attack_seed(g.seed_id);
            let s2 = build_attack_seed(g.seed_id.wrapping_add(7));
            let inner = match g.trig % 4 {
                0 => app(app(Term::Var(1), app(Term::Var(0), lift_db(&comb_d(), 2))), lift_db(&comb_i(), 2)),
                1 => app(lift_db(&comb_d(), 2), lam(app(Term::Var(2), app(Term::Var(1), Term::Var(0))))),
                2 => app(app(lift_db(&comb_c2(), 2), lam(app(Term::Var(2), app(Term::Var(1), Term::Var(0))))), lift_db(&comb_d(), 2)),
                _ => make_cpl3(&Term::Var(1), &Term::Var(0), 3, 2),
            };
            let t_mid = app(lam(inner), lift_db(&s2, 1));
            app(lam(t_mid), s1)
        }
    };
    let tm = match g.wrap % 8 {
        0 => base,
        1 => app(comb_d(), base),
        2 => app(comb_c2(), base),
        3 => app(comb_l_op(), base),
        4 => app(app(comb_l_op(), base), comb_d()),
        5 => app(comb_d(), lam(app(lift_db(&comb_d(), 1), app(lift_db(&base, 1), Term::Var(0))))),
        6 => app(base, comb_d()),
        _ => app(base, comb_i()),
    };
    let nm = format!("atk_f{}_sd{}_k{}s{}_w{}l{}_t{}wr{}_{}", g.family, g.seed_id, g.k, g.s, g.shift_w, g.pre_l, g.trig, g.wrap, sc.name());
    (nm, tm, sc)
}

fn rand_attack(rng: &mut XorShift64) -> AttackGenome {
    AttackGenome {
        family: rng.gen_range(6) as u8,
        seed_id: rng.gen_range(20) as u8,
        k: (1 + rng.gen_range(5)) as u8,
        s: (1 + rng.gen_range(5)) as u8,
        shift_w: rng.gen_range(4) as u8,
        pre_l: rng.gen_range(5) as u8,
        trig: rng.gen_range(16) as u8,
        wrap: rng.gen_range(8) as u8,
        sched_id: rng.gen_range(4) as u8,
    }
}

fn mutate_attack(rng: &mut XorShift64, g: &AttackGenome) -> AttackGenome {
    let mut ng = g.clone();
    let flips = 1 + rng.gen_range(2);
    for _ in 0..flips {
        match rng.gen_range(9) {
            0 => ng.family = rng.gen_range(6) as u8,
            1 => ng.seed_id = rng.gen_range(20) as u8,
            2 => ng.k = (1 + rng.gen_range(5)) as u8,
            3 => ng.s = (1 + rng.gen_range(5)) as u8,
            4 => ng.shift_w = rng.gen_range(4) as u8,
            5 => ng.pre_l = rng.gen_range(5) as u8,
            6 => ng.trig = rng.gen_range(16) as u8,
            7 => ng.wrap = rng.gen_range(8) as u8,
            _ => ng.sched_id = rng.gen_range(4) as u8,
        }
    }
    ng
}

// =============================================================================
// 6. FULL 10,000+ TERM ADVERSARIAL RED-TEAM SIEGE
// =============================================================================

fn run_siege(out_path: &str) {
    let t_global = Instant::now();
    let mut rng = XorShift64::new(68012026);

    let mut v1_rows: Vec<RunMetrics> = Vec::new();
    let mut v2_rows: Vec<RunMetrics> = Vec::new();
    let mut v3_rows: Vec<RunMetrics> = Vec::new();
    let mut v4_rows: Vec<RunMetrics> = Vec::new();
    let mut m0_m1_m2_hash_mismatches: u64 = 0;

    let mut run_all_3_modes = |nm: &str, vec_tag: &str, tm: &Term, sc: Sched, ms: usize, rows: &mut Vec<RunMetrics>, keep_json: bool| {
        let m0 = run_term(nm, vec_tag, tm, QMode::Baseline, sc, ms, 600_000, true, keep_json);
        let m1 = run_term(nm, vec_tag, tm, QMode::LoopErase, sc, ms, 600_000, true, false);
        let m2 = run_term(nm, vec_tag, tm, QMode::HighRayClamp, sc, ms, 600_000, true, keep_json);
        if !m0.aborted && !m1.aborted && m0.u_steps == m1.u_steps && (m0.pn_hash != m1.pn_hash || m0.pn_steps != m1.pn_steps) {
            m0_m1_m2_hash_mismatches += 1;
            eprintln!("  [ERROR] M0 vs M1 PN hash mismatch on {}!", nm);
        }
        if !m0.aborted && !m2.aborted && m0.u_steps == m2.u_steps && (m0.pn_hash != m2.pn_hash || m0.pn_steps != m2.pn_steps) {
            m0_m1_m2_hash_mismatches += 1;
            eprintln!("  [ERROR] M0 vs M2 PN hash mismatch on {}!", nm);
        }
        rows.push(m0);
        rows.push(m1);
        rows.push(m2);
    };

    // -------------------------------------------------------------------------
    // VECTOR 1: 67B2 Breach Retest (Mode 0 vs Mode 1 vs Mode 2 Side-by-Side)
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 1] 67B2 Breach Champions (Mode 0 vs Mode 1 vs Mode 2)...");
    for k in 1..=10u32 {
        let tm = make_casc_utlc_bf(k, k, 2, 2, 0, 0, 0);
        run_all_3_modes(&format!("CascUTLC_BF(k={})", k), "V1_67B2_Breach", &tm, Sched::Fifo, 350 + (k as usize) * 55, &mut v1_rows, k <= 6 || k == 10);
    }
    for k in 3..=7u32 {
        let tm = make_casc_utlc_bf(k, k, 2, 1, 0, 0, 0);
        run_all_3_modes(&format!("CascUTLC_BF_sc1(k={})", k), "V1_67B2_Breach", &tm, Sched::Fifo, 450 + (k as usize) * 50, &mut v1_rows, k == 4 || k == 7);
    }
    for &(nm, km, sm, sw, sc) in &[
        ("TinyChurchBF(k4,s4,w2,sc1)", 4u8, 4u8, 2u32, 1u32),
        ("TinyChurchBF(k8,s8,w2,sc1)", 8, 8, 2, 1),
        ("TinyChurchBF(k8,s8,w2,sc2)", 8, 8, 2, 2),
    ] {
        let tm = make_tiny_church_bf(km, sm, sw, sc);
        run_all_3_modes(nm, "V1_67B2_Breach", &tm, Sched::Fifo, 650, &mut v1_rows, true);
    }
    let n4 = make_kv_nested(4, 2, 1);
    let b3 = make_kv_nested(3, 2, 1);
    run_all_3_modes("Cpl3(L^32(N4),B3,7,3)", "V1_Classic", &make_cpl3(&make_sk_app(5, &n4), &b3, 7, 3), Sched::Fifo, 6000, &mut v1_rows, true);
    run_all_3_modes("Cpl4(L^64(N4),B3,7,4,3)", "V1_Classic", &make_cpl4(&make_sk_app(6, &n4), &b3, 7, 4, 3), Sched::Fifo, 4000, &mut v1_rows, true);
    for chunk in v1_rows.chunks(3) {
        let (m0, m1, m2) = (&chunk[0], &chunk[1], &chunk[2]);
        eprintln!("  {:28} | M0:STR={:2} 1Q={:4} W={:4} | M1:STR={:2} 1Q={:3} W={:3} er={:2} | M2:STR={:2} 1Q={:3} W={:3} cl={:3} nt={:3}",
            m0.name, m0.d_strahler_1q, m0.max_1q_gate_miss, m0.w_table,
            m1.d_strahler_1q, m1.max_1q_gate_miss, m1.w_table, m1.loops_erased,
            m2.d_strahler_1q, m2.max_1q_gate_miss, m2.w_table,
            m2.clamps_fixes_id + m2.clamps_shift_pos + m2.clamps_shift_x + m2.clamps_strip_cat, m2.nontrivial_highray);
    }

    // -------------------------------------------------------------------------
    // VECTOR 2: Non-Self-Loop Open-Box, Multi-λ Bumps, L_OP^m(Casc), & Shifted Combs
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 2] Multi-λ Open-Box Bumps, L_OP^m(CascUTLC), & Shifted Combs (M0 vs M1 vs M2)...");
    for var in 0..=1u8 {
        for k in 2..=5u32 {
            let tm = make_open_box_2lam_casc(var, k, k);
            for &sc in &[Sched::Fifo, Sched::Lifo, Sched::Outermost] {
                run_all_3_modes(&format!("OpenBox2Lam_v{}(k={},s={})[{}]", var, k, k, sc.name()), "V2_OpenBox", &tm, sc, 650, &mut v2_rows, sc == Sched::Fifo || k == 4);
            }
        }
    }
    for var in 0..=9u8 {
        let seed = make_open_box_seed(var);
        for k in 2..=4u32 {
            let tm = make_seeded_comb(&seed, k, k, 2, 0, 0);
            run_all_3_modes(&format!("SeededOpenBox_v{}(k={})", var, k), "V2_OpenBox", &tm, Sched::Fifo, 650, &mut v2_rows, k == 3);
        }
    }
    for m_l in 1..=5u32 {
        for k in 2..=4u32 {
            let tm = app(make_l_pow(m_l, &make_casc_utlc_bf(k, k, 2, 2, 0, 0, 0)), comb_i());
            for &sc in &[Sched::Fifo, Sched::Lifo, Sched::Outermost, Sched::Innermost] {
                run_all_3_modes(&format!("L^{}(Casc(k={}))I[{}]", m_l, k, sc.name()), "V2_LiftedCasc", &tm, sc, 650, &mut v2_rows, k == 4 && m_l <= 2);
            }
        }
    }
    // L_OP^m(BUMP_BF_1) cascaded under C2 & shifted combs!
    for m_l in 1..=4u32 {
        let tm = make_seeded_comb(&comb_bump_bf1(), 4, 4, 2, m_l, 0);
        for &sc in &[Sched::Fifo, Sched::Lifo, Sched::Outermost] {
            run_all_3_modes(&format!("PreL{}_BumpComb(k=4)[{}]", m_l, sc.name()), "V2_ShiftedComb", &tm, sc, 650, &mut v2_rows, true);
        }
    }
    // VECTOR 2B: Mode-2 Counterexample Scaling Ladder (k=2..8) + Pure-{C2,L_OP,D,I} Ablation + Standard FIFO Inline-D!
    for k in 2..=8u32 {
        let ms = 400 + (k as usize) * 80;
        let tm_ob = make_open_box_2lam_casc(1, k, k);
        if k >= 6 {
            run_all_3_modes(&format!("OpenBox2Lam_v1(k={},s={})[outer]", k, k), "V2B_M2BreachLadder", &tm_ob, Sched::Outermost, ms, &mut v2_rows, true);
        }
        let tm_pure_outer = make_pure_tower_comb(k, k, false, false);
        run_all_3_modes(&format!("PureC2L_Comb(k={})[outer]", k), "V2B_PureI_Ablation", &tm_pure_outer, Sched::Outermost, ms, &mut v2_rows, true);
        let tm_fifo_bump = make_pure_tower_comb(k, k, true, true);
        run_all_3_modes(&format!("FIFO_InlineD_OpenBox(k={})", k), "V2B_FIFO_Breach", &tm_fifo_bump, Sched::Fifo, ms, &mut v2_rows, true);
        let tm_fifo_pure = make_pure_tower_comb(k, k, true, false);
        run_all_3_modes(&format!("FIFO_InlineD_PureC2L(k={})", k), "V2B_FIFO_PureI", &tm_fifo_pure, Sched::Fifo, ms, &mut v2_rows, true);
    }
    let v2_m1_max_str = v2_rows.iter().filter(|r| r.qmode == 1).map(|r| r.d_strahler_1q).max().unwrap_or(0);
    let v2_m2_max_str = v2_rows.iter().filter(|r| r.qmode == 2).map(|r| r.d_strahler_1q).max().unwrap_or(0);
    let v2_m1_max_w = v2_rows.iter().filter(|r| r.qmode == 1).map(|r| r.w_table).max().unwrap_or(0);
    let v2_m2_max_w = v2_rows.iter().filter(|r| r.qmode == 2).map(|r| r.w_table).max().unwrap_or(0);
    eprintln!("  [V2 Summary] rows={} | M1 max STR={} max W={} | M2 max STR={} max W={}", v2_rows.len(), v2_m1_max_str, v2_m1_max_w, v2_m2_max_str, v2_m2_max_w);
    for chunk in v2_rows.chunks(3) {
        let (m0, m1, m2) = (&chunk[0], &chunk[1], &chunk[2]);
        if m2.d_strahler_1q >= 2 || m1.d_strahler_1q >= 3 {
            eprintln!("    [V2 HIT] {:36} | M0:STR={:2} 1Q={:4} W={:4} | M1:STR={:2} 1Q={:3} W={:3} | M2:STR={:2}(pn={},ct={}) 1Q={:3}(pn={},ct={}) W={:3} u={:4} comm={:3} nt={:3}",
                m0.name, m0.d_strahler_1q, m0.max_1q_gate_miss, m0.w_table,
                m1.d_strahler_1q, m1.max_1q_gate_miss, m1.w_table,
                m2.d_strahler_1q, m2.pn_strahler, m2.cert_strahler, m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.max_1q_cert_miss,
                m2.w_table, m2.u_steps, m2.comm_hits, m2.nontrivial_highray);
        }
    }

    // -------------------------------------------------------------------------
    // VECTOR 3: COMM-Built [1, ∞)-Active High-Ray Bumps & Exact Copy-Tax Crucible!
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 3] COMM-Built [1, ∞)-Active High-Ray Gadgets & Copy-Tax Crucible...");
    let comm_seeds: Vec<(&str, Term)> = vec![
        ("UT_S509_xI", lam(apps(lift_db(&comb_ut_s509(), 1), &[Term::Var(0), lift_db(&comb_i(), 1)]))),
        ("UT_S509_Ix", lam(apps(lift_db(&comb_ut_s509(), 1), &[lift_db(&comb_i(), 1), Term::Var(0)]))),
        ("UT_S509_xx", lam(apps(lift_db(&comb_ut_s509(), 1), &[Term::Var(0), Term::Var(0)]))),
        ("KDUP", comb_kdup()),
        ("ReadPN_T_x", lam(app(Term::Var(0), lift_db(&comb_read_pn(comb_ct()), 1)))),
        ("ReadPN_F_x", lam(app(Term::Var(0), lift_db(&comb_read_pn(comb_cf()), 1)))),
        ("B68_x", lam(app(lift_db(&comb_b68(), 1), Term::Var(0)))),
        ("UT_UA", comb_ut_ua()),
        ("M0_wrap", lam(app(lift_db(&comb_d(), 1), lam(app(Term::Var(0), lam(app(Term::Var(1), lam(app(Term::Var(3), app(Term::Var(0), Term::Var(1))))))))))),
        ("M1_wrap", lam(app(lift_db(&comb_d(), 1), lam(app(Term::Var(0), lam(app(Term::Var(1), lam(app(Term::Var(3), app(Term::Var(1), Term::Var(0))))))))))),
        ("DRD_wrap", lam(app(app(lift_db(&comb_d(), 1), lams(2, app(Term::Var(0), app(Term::Var(0), app(Term::Var(2), Term::Var(1)))))), lift_db(&comb_d(), 1)))),
        ("TM11_x", lam(app(lift_db(&comb_tm11(), 1), Term::Var(0)))),
        ("TM215_x", lam(app(lift_db(&comb_tm215(), 1), Term::Var(0)))),
        ("BUMP_S509", lam(app(lift_db(&comb_bump_bf1(), 1), apps(lift_db(&comb_ut_s509(), 1), &[Term::Var(0), lift_db(&comb_i(), 1)])))),
        ("S509_BUMP", lam(apps(lift_db(&comb_ut_s509(), 1), &[app(lift_db(&comb_bump_bf1(), 1), Term::Var(0)), lift_db(&comb_i(), 1)]))),
    ];
    for (snm, seed) in &comm_seeds {
        // 3A. C_2^k(seed) D I  (copy-tax ladder!)
        for k in 1..=5u32 {
            let mut cur = seed.clone();
            for _ in 0..k { cur = app(comb_c2(), cur); }
            let tm = app(app(cur, comb_d()), comb_i());
            run_all_3_modes(&format!("C2^{}({})DI", k, snm), "V3_CopyTax_C2", &tm, Sched::Fifo, 2500, &mut v3_rows, k <= 3);
        }
        // 3B. SeededComb(seed, k=2,3,4, s=2,3)
        for k in 2..=3u32 {
            let tm = make_seeded_comb(seed, k, k, 2, 0, 0);
            run_all_3_modes(&format!("Comb(k={},{})", k, snm), "V3_CopyTax_Comb", &tm, Sched::Fifo, 2000, &mut v3_rows, true);
            let tm_l = make_seeded_comb(seed, k, k, 2, 2, 1);
            run_all_3_modes(&format!("L2Comb(k={},{})", k, snm), "V3_CopyTax_LComb", &tm_l, Sched::Fifo, 2000, &mut v3_rows, k == 3);
        }
    }
    // 3C. Standalone M0, M1, TM11, TM215, DRD, C2^k(UT_S509) I I, B68_AltS1(m=2..6)
    for (nm, tm, ms) in [
        ("M0", comb_m0(), 1500),
        ("M1", comb_m1(), 1500),
        ("TM11", comb_tm11(), 1500),
        ("TM215", comb_tm215(), 1500),
        ("DRD", comb_drd(), 1500),
        ("ReadPN(CT)", comb_read_pn(comb_ct()), 1500),
        ("ReadPN(CF)", comb_read_pn(comb_cf()), 1500),
    ] {
        run_all_3_modes(nm, "V3_CoreGadgets", &tm, Sched::Fifo, ms, &mut v3_rows, true);
    }
    for m in 2..=6usize {
        let mut t = parse_py_json_term("[[[1,0]]]").unwrap();
        let b68 = comb_b68();
        for _ in 0..m { t = app(b68.clone(), app(Term::Var(0), t)); }
        let c = comb_c2();
        let alt = app(lams(1, app(app(t, c.clone()), c.clone())), app(c, comb_f0r()));
        let d_alt = app(comb_d(), alt);
        run_all_3_modes(&format!("D(AltS1_B68(m={}))", m), "V3_AltS1", &d_alt, Sched::Fifo, 4000, &mut v3_rows, m <= 4);
    }
    let v3_m2_max_str = v3_rows.iter().filter(|r| r.qmode == 2).map(|r| r.d_strahler_1q).max().unwrap_or(0);
    let v3_m2_max_w = v3_rows.iter().filter(|r| r.qmode == 2).map(|r| r.w_table).max().unwrap_or(0);
    let v3_m2_max_1q = v3_rows.iter().filter(|r| r.qmode == 2).map(|r| r.max_1q_gate_miss).max().unwrap_or(0);
    eprintln!("  [V3 Summary] rows={} | M2 max STR={} max 1Q={} max W={}", v3_rows.len(), v3_m2_max_str, v3_m2_max_1q, v3_m2_max_w);

    // -------------------------------------------------------------------------
    // VECTOR 4: All-5-Schedule Stress on Mode 1 & Mode 2
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 4] 5-Schedule Stress (FIFO/LIFO/Outer/Inner/Rand) on Mode 1 & Mode 2...");
    let sched_targets: Vec<(&str, Term, usize)> = vec![
        ("CascUTLC_BF(k=4)", make_casc_utlc_bf(4, 4, 2, 2, 0, 0, 0), 650),
        ("CascUTLC_BF(k=6)", make_casc_utlc_bf(6, 6, 2, 2, 0, 0, 0), 800),
        ("TinyChurchBF(k4,s4,w2,sc1)", make_tiny_church_bf(4, 4, 2, 1), 700),
        ("OpenBox2Lam_v0(k=4)", make_open_box_2lam_casc(0, 4, 4), 700),
        ("OpenBox2Lam_v1(k=4)", make_open_box_2lam_casc(1, 4, 4), 700),
        ("SeededOpenBox_v2(k=4)", make_seeded_comb(&make_open_box_seed(2), 4, 4, 2, 0, 0), 700),
        ("Comb(k=3,UT_S509_xI)", make_seeded_comb(&comm_seeds[0].1, 3, 3, 2, 0, 0), 1500),
        ("Cpl4(L^64(N4),B3,7,4,3)", make_cpl4(&make_sk_app(6, &n4), &b3, 7, 4, 3), 2500),
    ];
    let scheds = [Sched::Fifo, Sched::Lifo, Sched::Outermost, Sched::Innermost, Sched::Random(101), Sched::Random(202), Sched::Random(303)];
    for (nm, tm, ms) in &sched_targets {
        for &sc in &scheds {
            run_all_3_modes(&format!("{}[{}]", nm, sc.name()), "V4_SchedStress", tm, sc, *ms, &mut v4_rows, sc == Sched::Lifo || sc == Sched::Outermost);
        }
    }
    let v4_m2_max_str = v4_rows.iter().filter(|r| r.qmode == 2).map(|r| r.d_strahler_1q).max().unwrap_or(0);
    let v4_m2_max_w = v4_rows.iter().filter(|r| r.qmode == 2).map(|r| r.w_table).max().unwrap_or(0);
    eprintln!("  [V4 Summary] rows={} | M2 max STR={} max W={}", v4_rows.len(), v4_m2_max_str, v4_m2_max_w);

    // -------------------------------------------------------------------------
    // VECTOR 5: MASSIVE 9,000+ DISTINCT CLOSED-UTLC RANDOM + EVO RED-TEAM SIEGE ON MODE 2!
    //   Track 5A: 3,200 Pure Random Closed-UTLC ASTs (raw + combinator atoms, ast <= 140)
    //   Track 5B: 3,200 Evolutionary Strahler / 1Q / W_table Hunter directly on Mode 2!
    //   Track 5C: 2,600 Evolutionary Anti-Copy-Tax (`W_table / (comm+1)`) Hunter on Mode 2!
    // -------------------------------------------------------------------------
    eprintln!("[VECTOR 5] Launching 9,000+ Unique Closed-UTLC Red-Team Siege DIRECTLY on Mode 2...");
    let t_v5 = Instant::now();
    let mut seen_terms: HashSet<Term> = HashSet::with_capacity(16384);
    let mut hist_str_5a: HashMap<u32, u64> = HashMap::new();
    let mut hist_str_5b: HashMap<u32, u64> = HashMap::new();
    let mut hist_str_5c: HashMap<u32, u64> = HashMap::new();
    let mut hist_1q_v5: HashMap<u64, u64> = HashMap::new();
    let mut all_str_ge_2_champions: Vec<RunMetrics> = Vec::new();
    let mut seen_champ_names: HashSet<String> = HashSet::new();

    // Track 5A: 3,200 Pure Random Closed UTLC ASTs (FIFO & LIFO)
    let mut trials_5a = 0usize;
    let target_5a = 3200usize;
    let mut beam_5a: Vec<((u32, u64, u64, u64), RunMetrics)> = Vec::new();
    let mut attempts_5a = 0usize;
    while trials_5a < target_5a && attempts_5a < 40_000 {
        attempts_5a += 1;
        let allow_atoms = (attempts_5a % 5) != 0; // 20% pure raw de Bruijn, 80% combinator-enriched!
        let budget = 8 + rng.gen_range(28);
        let tm = gen_random_closed_term(&mut rng, 0, budget, allow_atoms);
        let asz = ast_size(&tm);
        if asz < 5 || asz > 140 || !seen_terms.insert(tm.clone()) { continue; }
        let sc = match trials_5a % 4 { 0 | 1 => Sched::Fifo, 2 => Sched::Lifo, _ => Sched::Outermost };
        let nm = format!("rnd5a_{}_{}", trials_5a, sc.name());
        let m = run_term(&nm, "V5A_RandomClosedUTLC", &tm, QMode::HighRayClamp, sc, 600, 75_000, true, false);
        trials_5a += 1;
        *hist_str_5a.entry(m.d_strahler_1q).or_insert(0) += 1;
        *hist_1q_v5.entry(m.max_1q_gate_miss).or_insert(0) += 1;
        if m.d_strahler_1q >= 2 && all_str_ge_2_champions.len() < 120 && seen_champ_names.insert(nm.clone()) {
            let mut m2 = m.clone(); m2.term_db = term_to_py_string(&tm);
            all_str_ge_2_champions.push(m2);
        }
        let fit = (m.d_strahler_1q, m.max_1q_gate_miss, m.w_table, m.w_raw);
        if beam_5a.len() < 25 || fit > beam_5a.last().unwrap().0 {
            let mut m2 = m; m2.term_db = term_to_py_string(&tm);
            beam_5a.push((fit, m2));
            beam_5a.sort_by(|x, y| y.0.cmp(&x.0));
            if beam_5a.len() > 25 { beam_5a.truncate(25); }
        }
    }
    eprintln!("  [Track 5A Done] unique={} hist_STR={:?} top1={:?} ({:.2}s)",
        trials_5a, hist_str_5a, beam_5a.first().map(|x| x.0), t_v5.elapsed().as_secs_f64());

    // Track 5B: 3,200 Evolutionary Max-(STR, 1Q, W_table, W_raw) directly on Mode 2!
    let t_5b = Instant::now();
    let mut trials_5b = 0usize;
    let target_5b = 3200usize;
    let mut beam_5b: Vec<((u32, u64, u64, u64), AttackGenome, RunMetrics)> = Vec::new();
    for gen in 0..150 {
        if trials_5b >= target_5b { break; }
        let mut cands = Vec::with_capacity(200);
        if gen == 0 {
            for _ in 0..300 { cands.push(rand_attack(&mut rng)); }
        } else {
            for idx in 0..beam_5b.len().min(25) {
                for _ in 0..4 { cands.push(mutate_attack(&mut rng, &beam_5b[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_attack(&mut rng)); }
        }
        for g in cands {
            if trials_5b >= target_5b { break; }
            let (nm, tm, sc) = build_attack_term(&g);
            if ast_size(&tm) > 260 || !seen_terms.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "V5B_EvoMaxSTR_M2", &tm, QMode::HighRayClamp, sc, 750, 90_000, true, false);
            trials_5b += 1;
            *hist_str_5b.entry(m.d_strahler_1q).or_insert(0) += 1;
            *hist_1q_v5.entry(m.max_1q_gate_miss).or_insert(0) += 1;
            if m.d_strahler_1q >= 2 && all_str_ge_2_champions.len() < 160 && seen_champ_names.insert(nm.clone()) {
                let mut m2 = m.clone(); m2.term_db = term_to_py_string(&tm);
                all_str_ge_2_champions.push(m2);
            }
            let fit = (m.d_strahler_1q, m.max_1q_gate_miss, m.w_table, m.w_raw);
            if beam_5b.len() < 30 || fit > beam_5b.last().unwrap().0 {
                let mut m2 = m; m2.term_db = term_to_py_string(&tm);
                beam_5b.push((fit, g, m2));
                beam_5b.sort_by(|x, y| y.0.cmp(&x.0));
                if beam_5b.len() > 30 { beam_5b.truncate(30); }
            }
        }
    }
    eprintln!("  [Track 5B Done] unique={} hist_STR={:?} top1={:?} ({:.2}s)",
        trials_5b, hist_str_5b, beam_5b.first().map(|x| x.0), t_5b.elapsed().as_secs_f64());

    // Track 5C: 2,600 Evolutionary Anti-Copy-Tax Hunter maximizing `(STR, W_table / (comm+1), 1Q / (comm+1))`!
    let t_5c = Instant::now();
    let mut trials_5c = 0usize;
    let target_5c = 2600usize;
    let mut beam_5c: Vec<((u32, u64, u64, u64), AttackGenome, RunMetrics)> = Vec::new();
    for gen in 0..140 {
        if trials_5c >= target_5c { break; }
        let mut cands = Vec::with_capacity(200);
        if gen == 0 {
            for _ in 0..300 { cands.push(rand_attack(&mut rng)); }
        } else {
            for idx in 0..beam_5c.len().min(25) {
                for _ in 0..4 { cands.push(mutate_attack(&mut rng, &beam_5c[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_attack(&mut rng)); }
        }
        for g in cands {
            if trials_5c >= target_5c { break; }
            let (nm, tm, sc) = build_attack_term(&g);
            if ast_size(&tm) > 260 || !seen_terms.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "V5C_EvoAntiCopyTax_M2", &tm, QMode::HighRayClamp, sc, 750, 90_000, true, false);
            trials_5c += 1;
            *hist_str_5c.entry(m.d_strahler_1q).or_insert(0) += 1;
            *hist_1q_v5.entry(m.max_1q_gate_miss).or_insert(0) += 1;
            if m.d_strahler_1q >= 2 && all_str_ge_2_champions.len() < 200 && seen_champ_names.insert(nm.clone()) {
                let mut m2 = m.clone(); m2.term_db = term_to_py_string(&tm);
                all_str_ge_2_champions.push(m2);
            }
            let w_per_comm = (m.w_table * 1000) / ((m.comm_hits as u64) + 1);
            let q_per_comm = (m.max_1q_gate_miss * 1000) / ((m.comm_hits as u64) + 1);
            let fit = (m.d_strahler_1q, w_per_comm, q_per_comm, m.w_table);
            if beam_5c.len() < 30 || fit > beam_5c.last().unwrap().0 {
                let mut m2 = m; m2.term_db = term_to_py_string(&tm);
                beam_5c.push((fit, g, m2));
                beam_5c.sort_by(|x, y| y.0.cmp(&x.0));
                if beam_5c.len() > 30 { beam_5c.truncate(30); }
            }
        }
    }
    eprintln!("  [Track 5C Done] unique={} hist_STR={:?} top1={:?} ({:.2}s)",
        trials_5c, hist_str_5c, beam_5c.first().map(|x| x.0), t_5c.elapsed().as_secs_f64());

    // Re-evaluate top champions from 5A, 5B, 5C across M0, M1, M2 for direct comparison & hash check!
    let mut top_champions_3mode: Vec<RunMetrics> = Vec::new();
    let mut champ_seen_db: HashSet<String> = HashSet::new();
    let mut push_champ = |m: &RunMetrics| {
        if !m.term_db.is_empty() && champ_seen_db.insert(m.term_db.clone()) {
            let tm = parse_py_json_term(&m.term_db).unwrap();
            let sc = match m.sched.as_str() {
                "lifo" => Sched::Lifo, "outer" => Sched::Outermost, "inner" => Sched::Innermost, _ => Sched::Fifo,
            };
            run_all_3_modes(&m.name, "V5_Champion_3Mode", &tm, sc, 1500, &mut top_champions_3mode, true);
        }
    };
    for (_, m) in beam_5a.iter().take(10) { push_champ(m); }
    for (_, _, m) in beam_5b.iter().take(15) { push_champ(m); }
    for (_, _, m) in beam_5c.iter().take(15) { push_champ(m); }
    for m in all_str_ge_2_champions.iter().take(20) { push_champ(m); }

    // Global Mode-2 aggregate statistics across ALL runs!
    let total_mode2_runs = (v1_rows.len() + v2_rows.len() + v3_rows.len() + v4_rows.len()) / 3 + trials_5a + trials_5b + trials_5c;
    let total_all_runs = v1_rows.len() + v2_rows.len() + v3_rows.len() + v4_rows.len() + trials_5a + trials_5b + trials_5c + top_champions_3mode.len();

    let mut global_m2_max_str = 0u32;
    let mut global_m2_max_pn_str = 0u32;
    let mut global_m2_max_cert_str = 0u32;
    let mut global_m2_max_1q = 0u64;
    let mut global_m2_max_w = 0u64;
    let mut global_m2_max_w_raw = 0u64;
    let mut global_m2_str_ge_3_count = 0u64;
    let mut check_m2 = |m: &RunMetrics| {
        if m.qmode == 2 {
            if m.d_strahler_1q > global_m2_max_str { global_m2_max_str = m.d_strahler_1q; }
            if m.pn_strahler > global_m2_max_pn_str { global_m2_max_pn_str = m.pn_strahler; }
            if m.cert_strahler > global_m2_max_cert_str { global_m2_max_cert_str = m.cert_strahler; }
            if m.max_1q_gate_miss > global_m2_max_1q { global_m2_max_1q = m.max_1q_gate_miss; }
            if m.w_table > global_m2_max_w { global_m2_max_w = m.w_table; }
            if m.w_raw > global_m2_max_w_raw { global_m2_max_w_raw = m.w_raw; }
            if m.d_strahler_1q >= 3 { global_m2_str_ge_3_count += 1; }
        }
    };
    for m in &v1_rows { check_m2(m); }
    for m in &v2_rows { check_m2(m); }
    for m in &v3_rows { check_m2(m); }
    for m in &v4_rows { check_m2(m); }
    for (_, m) in &beam_5a { check_m2(m); }
    for (_, _, m) in &beam_5b { check_m2(m); }
    for (_, _, m) in &beam_5c { check_m2(m); }
    for m in &top_champions_3mode { check_m2(m); }
    for (&k, &v) in &hist_str_5a { if k >= 3 { global_m2_str_ge_3_count += v; } }
    for (&k, &v) in &hist_str_5b { if k >= 3 { global_m2_str_ge_3_count += v; } }
    for (&k, &v) in &hist_str_5c { if k >= 3 { global_m2_str_ge_3_count += v; } }

    eprintln!("[SIEGE COMPLETE] total_runs={} (Mode2_runs={}) | M2 max STR={} (PN={}, Cert={}) | M2 max 1Q={} | M2 max W={} (raw={}) | STR>=3 count={} | M0/M1/M2 hash mismatches={} | {:.2}s",
        total_all_runs, total_mode2_runs, global_m2_max_str, global_m2_max_pn_str, global_m2_max_cert_str,
        global_m2_max_1q, global_m2_max_w, global_m2_max_w_raw, global_m2_str_ge_3_count,
        m0_m1_m2_hash_mismatches, t_global.elapsed().as_secs_f64());

    // Write structured JSON
    let f = File::create(out_path).expect("create json output");
    let mut w = BufWriter::new(f);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"total_all_runs\": {},", total_all_runs).unwrap();
    writeln!(w, "  \"total_mode2_runs\": {},", total_mode2_runs).unwrap();
    writeln!(w, "  \"v5a_unique\": {},", trials_5a).unwrap();
    writeln!(w, "  \"v5b_unique\": {},", trials_5b).unwrap();
    writeln!(w, "  \"v5c_unique\": {},", trials_5c).unwrap();
    writeln!(w, "  \"m0_m1_m2_hash_mismatches\": {},", m0_m1_m2_hash_mismatches).unwrap();
    writeln!(w, "  \"global_m2_max_strahler\": {},", global_m2_max_str).unwrap();
    writeln!(w, "  \"global_m2_max_pn_strahler\": {},", global_m2_max_pn_str).unwrap();
    writeln!(w, "  \"global_m2_max_cert_strahler\": {},", global_m2_max_cert_str).unwrap();
    writeln!(w, "  \"global_m2_max_1q\": {},", global_m2_max_1q).unwrap();
    writeln!(w, "  \"global_m2_max_w_table\": {},", global_m2_max_w).unwrap();
    writeln!(w, "  \"global_m2_max_w_raw\": {},", global_m2_max_w_raw).unwrap();
    writeln!(w, "  \"global_m2_str_ge_3_count\": {},", global_m2_str_ge_3_count).unwrap();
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
    write_hist_u32(&mut w, "hist_str_5a", &hist_str_5a);
    write_hist_u32(&mut w, "hist_str_5b", &hist_str_5b);
    write_hist_u32(&mut w, "hist_str_5c", &hist_str_5c);

    let write_arr = |w: &mut BufWriter<File>, key: &str, rows: &[RunMetrics], comma: bool| {
        writeln!(w, "  \"{}\": [", key).unwrap();
        for (i, m) in rows.iter().enumerate() {
            write!(w, "    {}", metrics_to_json(m)).unwrap();
            if i + 1 < rows.len() { writeln!(w, ",").unwrap(); } else { writeln!(w).unwrap(); }
        }
        writeln!(w, "  ]{}", if comma { "," } else { "" }).unwrap();
    };
    write_arr(&mut w, "vector1_67b2_retest", &v1_rows, true);
    write_arr(&mut w, "vector2_openbox_and_lifted", &v2_rows, true);
    write_arr(&mut w, "vector3_comm_copytax", &v3_rows, true);
    write_arr(&mut w, "vector4_sched_stress", &v4_rows, true);
    let top_5a: Vec<RunMetrics> = beam_5a.into_iter().take(15).map(|x| x.1).collect();
    let top_5b: Vec<RunMetrics> = beam_5b.into_iter().take(20).map(|x| x.2).collect();
    let top_5c: Vec<RunMetrics> = beam_5c.into_iter().take(20).map(|x| x.2).collect();
    write_arr(&mut w, "vector5a_random_top15", &top_5a, true);
    write_arr(&mut w, "vector5b_evo_maxstr_top20", &top_5b, true);
    write_arr(&mut w, "vector5c_evo_anticopytax_top20", &top_5c, true);
    write_arr(&mut w, "vector5_champions_3mode", &top_champions_3mode, false);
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
        if parts.len() < 7 { continue; }
        let name = parts[0];
        let vector = parts[1];
        let qm: u8 = parts[2].parse().unwrap();
        let sched = match parts[3] {
            "lifo" => Sched::Lifo, "outer" => Sched::Outermost, "inner" => Sched::Innermost, "rand" => Sched::Random(6801), _ => Sched::Fifo,
        };
        let ms: usize = parts[4].parse().unwrap();
        let op_cap: u64 = parts[5].parse().unwrap();
        let tm = parse_py_json_term(parts[6]).expect("parse batch term");
        let m = run_term(name, vector, &tm, QMode::from_u8(qm), sched, ms, op_cap, true, false);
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
    if args.len() >= 6 && args[1] == "--verify" {
        let tm = parse_py_json_term(&args[2]).expect("parse term");
        let qm: u8 = args[3].parse().unwrap();
        let sched = match args[4].as_str() {
            "lifo" => Sched::Lifo, "outer" => Sched::Outermost, "inner" => Sched::Innermost, "rand" => Sched::Random(6801), _ => Sched::Fifo,
        };
        let ms: usize = args[5].parse().unwrap();
        let m = run_term("verify", "verify", &tm, QMode::from_u8(qm), sched, ms, 2_000_000, true, false);
        println!("{}", metrics_to_json(&m));
    } else if args.len() >= 4 && args[1] == "--batch" {
        run_batch(&args[2], &args[3]);
    } else {
        let out_path = if args.len() >= 3 && args[1] == "--out" {
            args[2].clone()
        } else {
            "rust_highray_siege.json".to_string()
        };
        run_siege(&out_path);
    }
}
