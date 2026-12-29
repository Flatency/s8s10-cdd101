//! Sprint 69 — Track 69B1 (`Safe-Eager/FIFO + HighRayQuotient + Highway #4 Boss-1 Crucible`)
//! Battery A Compiled Rust (`-C opt-level=3`) Adversarial Red-Team Siege Engine.
//!
//! Strictly isolated to:
//!   `sprint_69/01_fifo_safe_eager_highray_boss1_crucible/`
//!
//! Evaluates `>= 7,000` unique adversarial closed-UTLC terms against:
//!   - `FIFO + Mode 2` (`HighRayClamp`)
//!   - `Safe-Eager + Mode 2` (`+/-, HK` > `LA[FIFO]` > `LK, PK` > `PN` > `PA` > `LN`)
//!   - `Safe-Eager-CBV + Mode 2` (`+/-, HK` > `LA[Innermost]` > `LK, PK` > `PN` > `PA` > `LN`)
//!   - Plus M0 (`Baseline`) & M1 (`LoopErase`) parity cross-checks (exact FNV-1a PN-trace hashes
//!     and exact PR #9 §4 conservation `M_g == |T_g^final| + J_g` at EVERY active gate!).
//!
//! Attack Vectors crafted specifically to defeat `FIFO` & `Safe-Eager`:
//!   - A-V1: Delayed `BUMP_BF_1` behind `m` dummy `λ`-binders, `K`-guards, `C_2`-wrappers, AND
//!           variable-blocked `LA`-free `BlockedG` combs & `BlockedG_TinyChurch` (forces `LN`
//!           duplication BEFORE `BUMP_BF_1` can reduce to a `FixesGeOne` loop!).
//!   - A-V2: Track 68G3's `LiftBand_2(F) = app(app(F, K), k_ret(2, T))` (and `0`-loop inlined
//!           `LiftBand2_Inline`) wrapping `BUMP_BF_1`, `Comb_BF(k)`, `G_n(SUBSET-SUM)`, and
//!           `TinyChurchBF` — placing bumps strictly inside `(2, 3) ⊂ [1, ∞)`!
//!   - A-V3: Genuine `Y`-combinator (Scott-fuel) & `Ω`-guarded delayed bumps, `NB_S509_Casc`,
//!           and 6 distinct multi-`λ` open-box cascades (`OpenBox2Lam_v1..v6`).
//!   - A-V4: `7,000+` unique closed-UTLC Random + Dual Evolutionary Siege (`2,000` Random/Mixed +
//!           `2,500` Evo-MaxSTR on `FIFO + Mode 2` + `2,500` Evo-MaxSTR on `Safe-Eager + Mode 2`).
//!
//! Compile: `rustc -C opt-level=3 safe_eager_fifo_crucible.rs -o safe_eager_fifo_crucible.exe`

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

// =============================================================================
// 1. DE BRUIJN CLOSED-UTLC AST + ADVERSARIAL COMBINATOR ARSENAL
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

// Core S8S10 closed-UTLC combinators
fn comb_i() -> Term { lam(Term::Var(0)) }
fn comb_d() -> Term { lam(app(Term::Var(0), Term::Var(0))) }
fn comb_k() -> Term { lams(2, Term::Var(1)) }
fn comb_c2() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), Term::Var(0)))) }
fn comb_l_op() -> Term { lams(2, app(Term::Var(1), Term::Var(0))) }
fn comb_fc() -> Term { lam(app(lam(app(Term::Var(0), comb_i())), lam(Term::Var(1)))) }
fn comb_exp() -> Term { lam(app(app(comb_k(), Term::Var(0)), comb_i())) }
fn comb_kdup() -> Term { lam(app(lam(Term::Var(1)), Term::Var(0))) }
fn comb_omega() -> Term { app(comb_d(), comb_d()) }
fn comb_y() -> Term {
    let w = lam(app(Term::Var(1), app(Term::Var(0), Term::Var(0))));
    lam(app(w.clone(), w))
}
fn comb_ut_s509() -> Term {
    app(comb_c2(), lams(2, app(Term::Var(1), app(comb_d(), lam(Term::Var(1))))))
}
fn comb_bump_bf1() -> Term {
    lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0))))
}
fn comb_bump_bf2() -> Term {
    lam(app(lift_db(&comb_fc(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), Term::Var(0))))
}
fn comb_bump_fc() -> Term {
    // BUMP_FC = λx. FC (L_OP (L_OP EXP) x) or FC-based bump used in NB_S509_Casc
    // Exact sprint_61/02 BUMP_FC = lam(app(lift(FC, 1), app(app(lift(L_OP, 1), lift(EXP, 1)), 0))) = comb_bump_bf2
    comb_bump_bf2()
}

fn church_n(n: u32) -> Term {
    let mut cur = Term::Var(0);
    for _ in 0..n { cur = app(Term::Var(1), cur); }
    lams(2, cur)
}

/// Scott numeral `scott(n)`: `0 = λz.λs. z`, `succ m = λz.λs. s m` (O(1) predecessor for `Y`!).
fn scott_n(n: u32) -> Term {
    let mut cur = lams(2, Term::Var(1));
    for _ in 0..n {
        cur = lams(2, app(Term::Var(0), lift_db(&cur, 2)));
    }
    cur
}

/// Exact `68G3` `k_ret(s, e)`: `s` nested `((λ_. lift(e, 1)) I)` frames.
fn k_ret(s: u32, e: &Term) -> Term {
    let mut t = e.clone();
    for _ in 0..s {
        t = app(lam(lift_db(&t, 1)), comb_i());
    }
    t
}

/// Exact `68G3` `LiftBand_s(F, T) = app(app(F, K), k_ret(s, T))` (places `F` strictly in `(s, s+1) ⊂ [1, ∞)`!).
fn make_lift_band(s: u32, f: &Term, targ: &Term) -> Term {
    app(app(f.clone(), comb_k()), k_ret(s, targ))
}

/// `0`-loop inlined `LiftBand_2` directly on `EXP (L_OP FC K)` so NO intermediate `BUMP_BF_1` single-`L` exists!
fn make_lift_band_inline(s: u32, targ: &Term) -> Term {
    app(app(comb_exp(), app(app(comb_l_op(), comb_fc()), comb_k())), k_ret(s, targ))
}

/// `m` dummy `λ`-binders wrapping `t` and immediately applied to `m` copies of `I` (or unapplied if `apply=false`).
fn wrap_dummy_lams(m: u32, t: &Term, apply_i: bool) -> Term {
    let mut cur = lams(m, lift_db(t, m));
    if apply_i {
        for _ in 0..m { cur = app(cur, comb_i()); }
    }
    cur
}

/// `m` nested `(λz. z)` beta-delay wrappers around `t`.
fn wrap_beta_delay(m: u32, t: &Term) -> Term {
    let mut cur = t.clone();
    for _ in 0..m { cur = app(comb_i(), cur); }
    cur
}

/// Exact `68G3` `0`-`COMM` monotone `#SUBSET-SUM` comb `G_n(weights)`.
fn make_zero_comm_ss(weights: &[u32]) -> Term {
    let max_w = weights.iter().copied().max().unwrap_or(1);
    let max_bit = (32 - (2 * max_w).leading_zeros()).max(1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "L0", comb_l_op());
    let er = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", er);
    let fcr = lift_db(&comb_fc(), env.len() as u32);
    push(&mut env, &mut rhss, "FC", fcr);
    for b in 1..max_bit {
        let lp = env[&format!("L{}", b - 1)] + 1;
        let lb = lam(app(Term::Var(lp), app(Term::Var(lp), Term::Var(0))));
        push(&mut env, &mut rhss, &format!("L{}", b), lb);
    }
    let g0 = lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L0"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0))));
    push(&mut env, &mut rhss, "G0", g0);
    for (idx, &w) in weights.iter().enumerate() {
        let shift = 2 * w;
        let gp = env[&format!("G{}", idx)] + 1;
        let mut cur = Term::Var(gp);
        for b in 0..max_bit {
            if ((shift >> b) & 1) != 0 {
                cur = app(Term::Var(env[&format!("L{}", b)] + 1), cur);
            }
        }
        let gi = lam(app(Term::Var(gp), app(cur, Term::Var(0))));
        push(&mut env, &mut rhss, &format!("G{}", idx + 1), gi);
    }
    let mut body = Term::Var(env[&format!("G{}", weights.len())]);
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Pure `Comb_BF(k)` (returns the `2^k`-bump combinator `B_k` itself, NOT triggered yet!).
fn make_comb_bf_only(k: u32, shift_w: u32) -> Term {
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let lr = lift_db(&comb_l_op(), env.len() as u32);
    push(&mut env, &mut rhss, "L", lr);
    let er = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", er);
    let fcr = lift_db(&comb_fc(), env.len() as u32);
    push(&mut env, &mut rhss, "FC", fcr);
    let b0 = lam(app(Term::Var(env["E"] + 1), app(app(Term::Var(env["L"] + 1), Term::Var(env["FC"] + 1)), Term::Var(0))));
    push(&mut env, &mut rhss, "B0", b0);
    let s0 = if shift_w == 1 { Term::Var(env["L"]) } else { app(Term::Var(env["C2"]), Term::Var(env["L"])) };
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = format!("B{}", i - 1);
        let sp = format!("S{}", i - 1);
        let bi = lam(app(Term::Var(env[&bp] + 1), app(app(Term::Var(env[&sp] + 1), Term::Var(env[&bp] + 1)), Term::Var(0))));
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }
    let mut body = Term::Var(env[&format!("B{}", k)]);
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Parametric `CascUTLC_BF` with arbitrary closed `seed_b0` and optional delay/wrapper modes!
fn make_casc_with_seed(seed_b0: &Term, k: u32, s: u32, shift_w: u32, shift_cnt: u32, trig_kind: u8) -> Term {
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let lr = lift_db(&comb_l_op(), env.len() as u32);
    push(&mut env, &mut rhss, "L", lr);
    let er = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", er);
    let dr = lift_db(&comb_d(), env.len() as u32);
    push(&mut env, &mut rhss, "D", dr);
    let b0 = lift_db(seed_b0, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0);

    let s0 = match shift_w {
        1 => Term::Var(env["L"]),
        2 => app(Term::Var(env["C2"]), Term::Var(env["L"])),
        _ => app(Term::Var(env["C2"]), app(Term::Var(env["C2"]), Term::Var(env["L"]))),
    };
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = format!("B{}", i - 1);
        let sp = format!("S{}", i - 1);
        let bi = lam(app(Term::Var(env[&bp] + 1), app(app(Term::Var(env[&sp] + 1), Term::Var(env[&bp] + 1)), Term::Var(0))));
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }
    let bk = env[&format!("B{}", k)] + 1;
    let mut cur = Term::Var(0);
    for _ in 0..shift_cnt { cur = app(Term::Var(env["E"] + 1), cur); }
    let f0 = lam(app(Term::Var(bk), cur));
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let d_now = env.len() as u32;
    let mut body = match trig_kind {
        0 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0))))),
        1 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(app(Term::Var(fv + 1), lift_db(&comb_i(), d_now + 1)), Term::Var(0))))),
        2 => app(app(Term::Var(fv), lift_db(&comb_d(), d_now)), lift_db(&comb_i(), d_now)),
        _ => app(Term::Var(dv), app(Term::Var(fv), lift_db(&comb_d(), d_now))),
    };
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

// =============================================================================
// ATTACK FAMILY A1: VARIABLE-BLOCKED (0-`LA`) `BUMP_BF_1` COMBS & TINY-CHURCH!
// =============================================================================

/// `B0_blocked` = `λg. λx. g (λy. g K y I) (g (g L (λz. g (λu. u I) (λw. z))) x)`.
/// Note: Contains LITERALLY ZERO `LA` redexes until `g = I` is substituted!
fn make_blocked_g_bump() -> Term {
    // Inside `λg. λx.` (g = Var(1), x = Var(0)):
    //   exp_blk = λy. g K y I  (g = Var(2), y = Var(0))
    let exp_blk = lam(apps(Term::Var(2), &[lift_db(&comb_k(), 3), Term::Var(0), lift_db(&comb_i(), 3)]));
    //   fc_blk = λz. g (λu. u I) (λw. z)  (g = Var(2), z = Var(0))
    let fc_blk = lam(apps(Term::Var(2), &[lam(app(Term::Var(0), lift_db(&comb_i(), 4))), lam(Term::Var(1))]));
    //   l_fc = g (g L fc_blk) x
    let l_fc = apps(Term::Var(1), &[apps(Term::Var(1), &[lift_db(&comb_l_op(), 2), fc_blk]), Term::Var(0)]);
    lams(2, apps(Term::Var(1), &[exp_blk, l_fc]))
}

/// `BlockedG_Casc(k, s)`: Threads `g` through the ENTIRE `B_k` comb and `C_2^s` tower,
/// applying `g = I` ONLY AT THE VERY END so `LN` duplication runs BEFORE ANY `BUMP_BF_1` `LA` exists!
fn make_blocked_g_casc(k: u32, s: u32, mode: u8) -> Term {
    // mode 0: `F_s` is `C_2^s` on 2-arg `step2 = λf. λg. λx. f g (f g x)`, then `D (λx. D (F_s I x))`
    // mode 1: `D` applied to `λg.` FIRST (`(λh. h I) (λg. D (λx. D (F_s g x)))`), wait: `λh` is LA!
    //         Better: `app(C_2, lam(g. ...))` or `D (λx. D ((F_s_no_g) I x))` where `F_s` builds `λg. ...` via `LN`!
    // mode 2: `step_comb` threads `g` inside `TinyChurch`-style pair AND `g = I` is fed INSIDE `cont` AFTER `pk` duplicates!
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let lr = lift_db(&comb_l_op(), env.len() as u32);
    push(&mut env, &mut rhss, "L", lr);
    let dr = lift_db(&comb_d(), env.len() as u32);
    push(&mut env, &mut rhss, "D", dr);
    // C2_2 = λf. λg. λx. f g (f g x)  (ZERO internal LA!)
    let c2_2 = lams(3, app(app(Term::Var(2), Term::Var(1)), app(app(Term::Var(2), Term::Var(1)), Term::Var(0))));
    push(&mut env, &mut rhss, "C2_2", c2_2);
    // B0_g = make_blocked_g_bump() (ZERO internal LA!)
    let b0g = lift_db(&make_blocked_g_bump(), env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0g);

    let s0 = app(Term::Var(env["C2"]), Term::Var(env["L"]));
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = format!("B{}", i - 1);
        let sp = format!("S{}", i - 1);
        // B_i = λg. λx. B_{i-1} g (S_{i-1} (B_{i-1} g) x)
        let bi = lams(2, app(
            app(Term::Var(env[&bp] + 2), Term::Var(1)),
            app(app(Term::Var(env[&sp] + 2), app(Term::Var(env[&bp] + 2), Term::Var(1))), Term::Var(0)),
        ));
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }
    // E_g = λg. λx. g K x I (blocked EXP, ZERO LA!)
    let eg = lams(2, apps(Term::Var(1), &[lift_db(&comb_k(), env.len() as u32 + 2), Term::Var(0), lift_db(&comb_i(), env.len() as u32 + 2)]));
    push(&mut env, &mut rhss, "Eg", eg);
    let bk = env[&format!("B{}", k)] + 2;
    let egv = env["Eg"] + 2;
    let f0 = lams(2, app(
        app(Term::Var(bk), Term::Var(1)),
        app(app(Term::Var(egv), Term::Var(1)), app(app(Term::Var(egv), Term::Var(1)), Term::Var(0))),
    ));
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2_2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let d_now = env.len() as u32;
    let mut body = match mode {
        0 => app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(app(Term::Var(fv + 1), lift_db(&comb_i(), d_now + 1)), Term::Var(0))))),
        1 => {
            // Feed `g = I` ONLY AFTER `D (λy. D (y))` has duplicated the `λg` closure!
            // `((D (λh. λg. ...)) I)` -> `app(app(D, lam(lam(app(Term::Var(1), app(app(Term::Var(fv + 2), Term::Var(0)), Term::Var(0)))))), I)`
            let inner = lams(2, app(Term::Var(dv + 2), lam(app(Term::Var(dv + 3), app(app(Term::Var(fv + 3), Term::Var(1)), Term::Var(0))))));
            app(app(app(Term::Var(dv), inner), lift_db(&comb_i(), d_now)), lift_db(&comb_i(), d_now))
        }
        _ => {
            // Feed `I` behind `m = 6` beta-delays so `FIFO` processes `LN` first!
            let delayed_i = lift_db(&wrap_beta_delay(8, &comb_i()), d_now + 1);
            app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(app(Term::Var(fv + 1), delayed_i), Term::Var(0)))))
        }
    };
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// **`BlockedG_TinyChurch`**: `68G1`'s Ideal-Mode-2+-breaking `TinyChurchBF`, upgraded so `B0` and `E`
/// are BLOCKED by `g` (ZERO `LA` redexes inside `B0`!), and `g = I` is only fed AFTER `pk` duplicates `B0` via `LN`!
fn make_blocked_g_tiny_church(k_mode: u8, s_mode: u8, shift_w: u32, sc: u32, feed_mode: u8) -> Term {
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
    let c2_2 = lams(3, app(app(Term::Var(2), Term::Var(1)), app(app(Term::Var(2), Term::Var(1)), Term::Var(0))));
    push(&mut env, &mut rhss, "C2_2", c2_2);
    let eg = lams(2, apps(Term::Var(1), &[lift_db(&comb_k(), env.len() as u32 + 2), Term::Var(0), lift_db(&comb_i(), env.len() as u32 + 2)]));
    push(&mut env, &mut rhss, "Eg", eg);

    let depth = env.len() as u32;
    let c2_4 = env["C2"] + 4;
    // sp: λp. p (λs. λb. λc. c (C2 s) (λg. λx. b g (s (b g) x)))
    let sp = lam(app(
        Term::Var(0),
        lams(3, app(
            app(Term::Var(0), app(Term::Var(c2_4), Term::Var(2))),
            lams(2, app(
                app(Term::Var(3), Term::Var(1)),
                app(app(Term::Var(4), app(Term::Var(3), Term::Var(1))), Term::Var(0)),
            )),
        )),
    ));
    let l_expr = lift_db(&comb_l_op(), depth);
    let s0 = if shift_w == 1 { l_expr } else { app(Term::Var(env["C2"]), l_expr) };
    // b0 is ZERO-`LA` blocked bump!
    let b0 = lift_db(&make_blocked_g_bump(), depth);
    let p0 = lam(app(app(Term::Var(0), lift_db(&s0, 1)), lift_db(&b0, 1)));
    let pk = match k_mode {
        4 => app(app(Term::Var(env["C4"]), sp), p0),
        8 => app(app(Term::Var(env["C2"]), app(Term::Var(env["C4"]), sp)), p0),
        _ => app(app(lift_db(&church_n(k_mode as u32), depth), sp), p0),
    };
    // cont: λs. λb. ...
    // Inside `λs. λb.` (depth + 2): `b` is Var(0), `s` is Var(1)!
    // If feed_mode == 0: `f0 = λg. λx. b g (Eg^sc g x)`, `fs = (C_2^s C2_2) f0`, then `D (λx. D (fs I x))`
    // If feed_mode == 1: `f0 = λx. b I (Eg^sc I x)`, `fs = (C_2^s C2) f0`, then `D (λx. D (fs x))`
    let cont = if feed_mode == 0 {
        let mut cy = Term::Var(0);
        for _ in 0..sc { cy = app(app(Term::Var(env["Eg"] + 4), Term::Var(1)), cy); }
        let f0 = lams(2, app(app(Term::Var(2), Term::Var(1)), cy));
        let c2_2_in = env["C2_2"] + 2;
        let fs = match s_mode {
            4 => app(app(Term::Var(env["C4"] + 2), Term::Var(c2_2_in)), f0),
            8 => app(app(Term::Var(env["C4"] + 2), app(Term::Var(env["C4"] + 2), Term::Var(c2_2_in))), f0),
            _ => app(Term::Var(c2_2_in), app(Term::Var(c2_2_in), app(Term::Var(c2_2_in), f0))),
        };
        let d2 = lift_db(&comb_d(), depth + 2);
        let d3 = lift_db(&comb_d(), depth + 3);
        let i3 = lift_db(&comb_i(), depth + 3);
        lams(2, app(d2, lam(app(d3, app(app(lift_db(&fs, 1), i3), Term::Var(0))))))
    } else {
        let i4 = lift_db(&comb_i(), depth + 3);
        let mut cy = Term::Var(0);
        for _ in 0..sc { cy = app(app(Term::Var(env["Eg"] + 3), i4.clone()), cy); }
        let f0 = lam(app(app(Term::Var(1), i4), cy));
        let c2_in = env["C2"] + 2;
        let fs = match s_mode {
            4 => app(app(Term::Var(env["C4"] + 2), Term::Var(c2_in)), f0),
            8 => app(app(Term::Var(env["C4"] + 2), Term::Var(env["C4"] + 2)), f0),
            _ => app(Term::Var(c2_in), app(Term::Var(c2_in), app(Term::Var(c2_in), f0))),
        };
        let d2 = lift_db(&comb_d(), depth + 2);
        let d3 = lift_db(&comb_d(), depth + 3);
        lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0))))))
    };
    let mut body = app(pk, cont);
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

// =============================================================================
// ATTACK FAMILY A2: `68G3`'s `LiftBand_2` WRAPPED IN `CascUTLC_BF` & `TinyChurchBF`!
// =============================================================================

/// Exact `TinyChurchBF` (from 68G1) with pluggable seed `b0_closed` (for `LiftBand_2` / `BUMP_BF_1` / `KGuard`!).
fn make_tiny_church_seeded(b0_closed: &Term, k_mode: u8, s_mode: u8, shift_w: u32, sc: u32) -> Term {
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
    let er = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", er);
    let depth = env.len() as u32;
    let c2_4 = env["C2"] + 4;
    let sp = lam(app(
        Term::Var(0),
        lams(3, app(
            app(Term::Var(0), app(Term::Var(c2_4), Term::Var(2))),
            lam(app(Term::Var(2), app(app(Term::Var(3), Term::Var(2)), Term::Var(0)))),
        )),
    ));
    let l_expr = lift_db(&comb_l_op(), depth);
    let s0 = if shift_w == 1 { l_expr } else { app(Term::Var(env["C2"]), l_expr) };
    let b0 = lift_db(b0_closed, depth);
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
    let cont = lams(2, app(d2, lam(app(d3, app(fs, Term::Var(0))))));
    let mut body = app(pk, cont);
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Build `LiftBand_2`-activated seeds that are GENUINELY NON-`FixesGeOne` on `(2, 3) ⊂ [1, ∞)`!
fn make_liftband_seed(variant: u8) -> Term {
    match variant {
        // 0: λx. (LiftBand_2(BUMP_BF_1, I) I) x
        0 => lam(app(app(lift_db(&make_lift_band(2, &comb_bump_bf1(), &comb_i()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        // 1: λx. (LiftBand2_Inline(I) I) x  (0-loop inlined!)
        1 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_i()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        // 2: λx. (LiftBand2_Inline(EXP) I) x  (non-canceling EXP inside `(2,3)`!)
        2 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_exp()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        // 3: λx. (LiftBand2_Inline(FC) I) x  (non-canceling FC inside `(2,3)`!)
        3 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_fc()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        // 4: λx. (LiftBand2_Inline(BUMP_BF_1) I) x
        4 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_bump_bf1()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        // 5: λx. (LiftBand2_Inline(D) I) x  (W_23 enters `N`-fan directly!)
        5 => lam(app(app(lift_db(&make_lift_band_inline(2, &comb_d()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
        // 6: λx. (LiftBand_2(BUMP_BF_1, L_OP) I) I x
        6 => lam(apps(lift_db(&make_lift_band(2, &comb_bump_bf1(), &comb_l_op()), 1), &[lift_db(&comb_i(), 1), lift_db(&comb_i(), 1), Term::Var(0)])),
        // 7: λx. (LiftBand2_Inline(C2) I) I x
        7 => lam(apps(lift_db(&make_lift_band_inline(2, &comb_c2()), 1), &[lift_db(&comb_i(), 1), lift_db(&comb_i(), 1), Term::Var(0)])),
        // 8: λx. (LiftBand_2(BUMP_BF_1, UT_S509) I) x I
        8 => lam(apps(lift_db(&make_lift_band(2, &comb_bump_bf1(), &comb_ut_s509()), 1), &[lift_db(&comb_i(), 1), Term::Var(0), lift_db(&comb_i(), 1)])),
        // 9: Direct unapplied `LiftBand2_Inline(I)` (3-node multi-λ wire in `(2,3)`!)
        _ => make_lift_band_inline(2, &comb_i()),
    }
}

/// Wrap `LiftBand_2(payload)` (`payload = Comb_BF(k)` or `G_n(SUBSET-SUM)`) inside `C_2^s` + `D` trigger!
fn make_liftband_wrapped_trigger(s_band: u32, payload: &Term, targ: &Term, s_iter: u32, trig: u8) -> Term {
    let lb = make_lift_band(s_band, payload, targ);
    let mut f = match trig & 3 {
        0 => lam(app(app(lift_db(&lb, 1), lift_db(&comb_i(), 1)), app(lift_db(&comb_exp(), 1), Term::Var(0)))),
        1 => lam(app(app(lift_db(&lb, 1), Term::Var(0)), lift_db(&comb_i(), 1))),
        2 => lam(app(lift_db(&lb, 1), app(lift_db(&comb_exp(), 1), Term::Var(0)))),
        _ => lam(app(app(lift_db(&lb, 1), lift_db(&comb_d(), 1)), Term::Var(0))),
    };
    for _ in 0..s_iter {
        f = app(comb_c2(), f);
    }
    match (trig >> 2) & 1 {
        0 => app(comb_d(), lam(app(lift_db(&comb_d(), 1), app(lift_db(&f, 1), Term::Var(0))))),
        _ => app(comb_d(), app(f, comb_d())),
    }
}

// =============================================================================
// ATTACK FAMILY A3: `Y`-COMBINATOR / `Ω`-GUARDED DELAYED BUMPS + `NB_S509_Casc` + `OpenBox2Lam_v1..v6`!
// =============================================================================

/// Genuine `Y`-combinator (`λf. (λx. f (x x)) (λx. f (x x))`) building a `2^k`-bump comb
/// via Scott numeral fuel `scott(k)` and iterating via `C_2^s`!
fn make_y_comb_delayed_bump(k: u32, s: u32, use_liftband: bool) -> Term {
    // Rec step: `F = λrec. λn. n base (λm. λx. (rec m) (S (rec m) x))`
    // where `S = C2 L` (or `L`). Note: `n` is a Scott numeral (`0 = λz.λs.z`, `succ m = λz.λs. s m`),
    // so `rec` is ONLY unfolded by `Y` lazily on demand!
    let base = if use_liftband { make_liftband_seed(2) } else { comb_bump_bf1() };
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "Y", comb_y());
    let c2r = lift_db(&comb_c2(), env.len() as u32);
    push(&mut env, &mut rhss, "C2", c2r);
    let lr = lift_db(&comb_l_op(), env.len() as u32);
    push(&mut env, &mut rhss, "L", lr);
    let er = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", er);
    let dr = lift_db(&comb_d(), env.len() as u32);
    push(&mut env, &mut rhss, "D", dr);
    let br = lift_db(&base, env.len() as u32);
    push(&mut env, &mut rhss, "B0", br);

    // Step function `F = λrec. λn. n B0 (λm. λx. let r = rec m in r (C2 L r x))`
    // Depth inside `λrec. λn. λm. λx.`: rec=3, n=2, m=1, x=0
    let rec_m = app(Term::Var(3), Term::Var(1));
    let c2l = app(Term::Var(env["C2"] + 4), Term::Var(env["L"] + 4));
    let step_body = app(
        lam(app(Term::Var(0), app(app(lift_db(&c2l, 1), Term::Var(0)), Term::Var(1)))),
        rec_m,
    );
    let f_rec = lams(2, apps(Term::Var(0), &[Term::Var(env["B0"] + 2), lams(2, step_body)]));
    push(&mut env, &mut rhss, "Frec", f_rec);

    let bk = apps(Term::Var(env["Y"]), &[Term::Var(env["Frec"]), lift_db(&scott_n(k), env.len() as u32)]);
    push(&mut env, &mut rhss, "Bk", bk);

    let f0 = lam(app(Term::Var(env["Bk"] + 1), app(Term::Var(env["E"] + 1), app(Term::Var(env["E"] + 1), Term::Var(0)))));
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let mut body = app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0)))));
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// `Ω`-guarded delayed bump: guards `B0` / `CascUTLC` with `(K (...) Ω)` and `(λ_. B0) Ω`!
fn make_omega_guarded_casc(k: u32, s: u32, guard_mode: u8) -> Term {
    let guarded_b0 = match guard_mode {
        0 => apps(comb_k(), &[comb_bump_bf1(), comb_omega()]),
        1 => app(lam(lift_db(&comb_bump_bf1(), 1)), comb_omega()),
        _ => lam(apps(lift_db(&comb_k(), 1), &[app(lift_db(&comb_bump_bf1(), 1), Term::Var(0)), lift_db(&comb_omega(), 1)])),
    };
    make_casc_with_seed(&guarded_b0, k, s, 2, 2, 0)
}

/// Exact `NB_S509_Casc(k)` (from `68B3`)!
fn make_nb_s509_casc(k: u32) -> Term {
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let lr = lift_db(&comb_l_op(), env.len() as u32);
    push(&mut env, &mut rhss, "L", lr);
    let fcr = lift_db(&comb_fc(), env.len() as u32);
    push(&mut env, &mut rhss, "FC", fcr);
    let dr = lift_db(&comb_d(), env.len() as u32);
    push(&mut env, &mut rhss, "D", dr);
    let b0r = lift_db(&comb_bump_fc(), env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0r);
    let s0 = app(Term::Var(env["C2"]), Term::Var(env["L"]));
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = format!("B{}", i - 1);
        let sp = format!("S{}", i - 1);
        let bi = lam(app(Term::Var(env[&bp] + 1), app(app(Term::Var(env[&sp] + 1), Term::Var(env[&bp] + 1)), Term::Var(0))));
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }
    let bk = env[&format!("B{}", k)] + 1;
    let f0 = lam(app(Term::Var(bk), app(Term::Var(env["FC"] + 1), app(Term::Var(env["FC"] + 1), Term::Var(0)))));
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=k {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", k)];
    let dv = env["D"];
    let d_now = env.len() as u32;
    let mut body = app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), app(lift_db(&comb_ut_s509(), d_now + 1), Term::Var(0))))));
    while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
    debug_assert!(is_closed(&body));
    body
}

/// Six distinct Multi-`λ` Open-Box Cascades `OpenBox2Lam_v1..v6(k, s)`!
fn make_open_box_v(variant: u8, k: u32, s: u32) -> Term {
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<Term> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<Term>, nm: &str, rhs: Term| {
        rhss.push(rhs);
        for v in env.values_mut() { *v += 1; }
        env.insert(nm.to_string(), 0);
    };
    push(&mut env, &mut rhss, "C2", comb_c2());
    let lr = lift_db(&comb_l_op(), env.len() as u32);
    push(&mut env, &mut rhss, "L", lr);
    let er = lift_db(&comb_exp(), env.len() as u32);
    push(&mut env, &mut rhss, "E", er);
    let fcr = lift_db(&comb_fc(), env.len() as u32);
    push(&mut env, &mut rhss, "FC", fcr);
    let dr = lift_db(&comb_d(), env.len() as u32);
    push(&mut env, &mut rhss, "D", dr);

    if variant == 3 {
        // v3: 3-lambda open box: H0 = λf. λg. λx. f (g (E (L FC x)))
        let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(Term::Var(env["E"] + 3), app(app(Term::Var(env["L"] + 3), Term::Var(env["FC"] + 3)), Term::Var(0))))));
        push(&mut env, &mut rhss, "H0", h0);
        let s0 = app(Term::Var(env["C2"]), Term::Var(env["L"]));
        push(&mut env, &mut rhss, "S0", s0);
        for i in 1..k {
            let prev = format!("S{}", i - 1);
            let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
            push(&mut env, &mut rhss, &format!("S{}", i), si);
        }
        for i in 1..=k {
            let hp = format!("H{}", i - 1);
            let sp = format!("S{}", i - 1);
            // H_i = λf. λg. λx. H_{i-1} f (S_{i-1} (H_{i-1} f g)) x
            let hi = lams(3, apps(Term::Var(env[&hp] + 3), &[
                Term::Var(2),
                app(Term::Var(env[&sp] + 3), apps(Term::Var(env[&hp] + 3), &[Term::Var(2), Term::Var(1)])),
                Term::Var(0),
            ]));
            push(&mut env, &mut rhss, &format!("H{}", i), hi);
        }
        let hk = env[&format!("H{}", k)] + 1;
        let i1 = lift_db(&comb_i(), env.len() as u32 + 1);
        let f0 = lam(apps(Term::Var(hk), &[i1.clone(), i1, app(Term::Var(env["E"] + 1), Term::Var(0))]));
        push(&mut env, &mut rhss, "F0", f0);
        for j in 1..=s {
            let prev = format!("F{}", j - 1);
            let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
            push(&mut env, &mut rhss, &format!("F{}", j), fj);
        }
        let fv = env[&format!("F{}", s)];
        let dv = env["D"];
        let mut body = app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0)))));
        while let Some(rhs) = rhss.pop() { body = app(lam(body), rhs); }
        debug_assert!(is_closed(&body));
        return body;
    }

    let h0 = match variant {
        // v1 (68G1 Outermost breaker): λf. λx. E (L FC (f x))
        1 => lams(2, app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), app(Term::Var(1), Term::Var(0))))),
        // v2: λf. λx. f (E (L FC x))
        2 => lams(2, app(Term::Var(1), app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), Term::Var(0))))),
        // v4: λf. λx. D (E (L FC (f x)))  (bump feeds directly into N-fan!)
        4 => lams(2, app(Term::Var(env["D"] + 2), app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), app(Term::Var(1), Term::Var(0)))))),
        // v5: λf. λx. (λy. y (f x)) (E (L FC x))  (splits x across bumped/unbumped!)
        5 => lams(2, app(lam(app(Term::Var(0), app(Term::Var(2), Term::Var(1)))), app(Term::Var(env["E"] + 2), app(app(Term::Var(env["L"] + 2), Term::Var(env["FC"] + 2)), Term::Var(0))))),
        // v6: LiftBand_2-powered 2-λ open box: λf. λx. (LiftBand2_Inline(L_OP) I) f x
        _ => lams(2, apps(lift_db(&make_lift_band_inline(2, &comb_l_op()), env.len() as u32 + 2), &[lift_db(&comb_i(), env.len() as u32 + 2), Term::Var(1), Term::Var(0)])),
    };
    push(&mut env, &mut rhss, "H0", h0);
    let s0 = app(Term::Var(env["C2"]), Term::Var(env["L"]));
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let prev = format!("S{}", i - 1);
        let si = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = format!("H{}", i - 1);
        let sp = format!("S{}", i - 1);
        let hi = lams(2, app(app(Term::Var(env[&hp] + 2), app(Term::Var(env[&sp] + 2), app(Term::Var(env[&hp] + 2), Term::Var(1)))), Term::Var(0)));
        push(&mut env, &mut rhss, &format!("H{}", i), hi);
    }
    let hk = env[&format!("H{}", k)] + 1;
    let f0 = lam(app(app(Term::Var(hk), lift_db(&comb_i(), env.len() as u32 + 1)), app(Term::Var(env["E"] + 1), Term::Var(0))));
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let prev = format!("F{}", j - 1);
        let fj = app(Term::Var(env["C2"]), Term::Var(env[&prev]));
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let fv = env[&format!("F{}", s)];
    let dv = env["D"];
    let mut body = app(Term::Var(dv), lam(app(Term::Var(dv + 1), app(Term::Var(fv + 1), Term::Var(0)))));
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
            else if slope_sh < 0 {
                let zp = st.mk_run(0, (-slope_sh) as u64);
                Some((0, st.concat(zp, frac)))
            } else { Some((0, st.suffix(frac, slope_sh as u64))) }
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
        let rem = st.suffix(p2, lq1);
        let out_p = st.concat(q2, rem);
        normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s3, p2: out_p })
    } else if lcp == lp2 {
        let need = st.suffix(q1, lp2);
        let in_p = st.concat(p1, need);
        normalize_piece(st, FusedPiece::Cell { s1, p1: in_p, s2: s3, p2: q2 })
    } else {
        panic!("Incompatible fused piece composition");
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
        (FusedPiece::ZeroRay { min_z: kb, slope_sh: db }, FusedPiece::ZeroRay { min_z: ks, slope_sh: ds }) => ds == db && ks >= kb,
        (FusedPiece::ZeroRay { min_z: kb, slope_sh: db }, FusedPiece::Cell { s1, p1, s2, p2 }) => {
            if s1 != 0 || s2 != 0 { return false; }
            let l1 = st.len(p1) as i64; let l2 = st.len(p2) as i64;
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
            let sq1 = st.suffix(q1, lp1); let sq2 = st.suffix(q2, lp2);
            st.eq_rope(sq1, sq2)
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
                if d <= (k as i64) && st.len(p1) == k + 1 && st.len(p2) == ((k as i64) - d + 1) as u64 {
                    if st.last_sym(p1) == 1 && st.last_sym(p2) == 1 {
                        let pref1 = if k > 0 { st.prefix(p1, k) } else { 0 };
                        let l2p = ((k as i64) - d) as u64;
                        let pref2 = if l2p > 0 { st.prefix(p2, l2p) } else { 0 };
                        if st.is_all_zeros(pref1) && st.is_all_zeros(pref2) { return Some(FusedPiece::ZeroRay { min_z: k, slope_sh: d }); }
                    }
                }
            }
            None
        }
        (FusedPiece::Cell { s1: s1a, p1: p1a, s2: s2a, p2: p2a }, FusedPiece::Cell { s1: s1b, p1: p1b, s2: s2b, p2: p2b }) => {
            if s1a == s1b && s2a == s2b {
                let l1a = st.len(p1a); let l1b = st.len(p1b);
                let l2a = st.len(p2a); let l2b = st.len(p2b);
                if l1a == l1b && l2a == l2b && l1a >= 1 && l2a >= 1
                    && st.last_sym(p1a) == st.last_sym(p2a)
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
            None
        }
        _ => None,
    }
}

fn piece_x0_pow(st: &mut BitStore, slot: i64, frac: u32, m: u64) -> FusedPiece {
    if m == 0 { return FusedPiece::Ray { r: 0, shift: 0 }; }
    if slot >= 1 { return FusedPiece::Ray { r: 1, shift: m as i64 }; }
    if frac == 0 || st.first_sym(frac) == 1 {
        return FusedPiece::Cell { s1: 0, p1: st.mk_run(1, 1), s2: m as i64, p2: 0 };
    }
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
        let outp = if rem > 1 {
            let z = st.mk_run(0, rem - 1); let o = st.mk_run(1, 1); st.concat(z, o)
        } else { st.mk_run(1, 1) };
        return FusedPiece::Cell { s1: slot, p1: 0, s2: 0, p2: outp };
    }
    FusedPiece::ZeroRay { min_z: 0, slope_sh: -(m as i64) }
}

// =============================================================================
// 4. S8S10 WIRE DAG + 9-RULE `BF` `OpNet` WITH MODES 0/1/2 + `Safe-Eager`!
// =============================================================================

#[derive(Clone, Copy, Debug)]
enum Wire { Id, X, Raise0(u32), Lift(i32), Cat(i32, i32) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum QMode { Baseline = 0, LoopErase = 1, HighRayClamp = 2 }

impl QMode {
    fn from_u8(v: u8) -> Self {
        match v { 1 => QMode::LoopErase, 2 => QMode::HighRayClamp, _ => QMode::Baseline }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sched { Fifo, SafeEager, SafeEagerCBV, SafeEagerDelayPN, Lifo, Outermost, Innermost }

impl Sched {
    fn name(&self) -> &'static str {
        match self {
            Sched::Fifo => "fifo",
            Sched::SafeEager => "se_fifo",
            Sched::SafeEagerCBV => "se_cbv",
            Sched::SafeEagerDelayPN => "se_dpn",
            Sched::Lifo => "lifo",
            Sched::Outermost => "outer",
            Sched::Innermost => "inner",
        }
    }
    fn from_str(s: &str) -> Self {
        match s {
            "se_fifo" => Sched::SafeEager,
            "se_cbv" => Sched::SafeEagerCBV,
            "se_dpn" => Sched::SafeEagerDelayPN,
            "lifo" => Sched::Lifo,
            "outer" => Sched::Outermost,
            "inner" => Sched::Innermost,
            _ => Sched::Fifo,
        }
    }
}

struct XorShift64(u64);
impl XorShift64 {
    fn new(seed: u64) -> Self { XorShift64(if seed == 0 { 0x9E3779B97F4A7C15 } else { seed }) }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    fn gen_range(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

fn aux_pol(tag: u8) -> &'static [u8] {
    match tag {
        b'L' => b"+-", b'A' => b"-+", b'P' => b"--", b'N' => b"++",
        b'+' | b'-' => b"", b'H' => b"-", b'K' => b"+", _ => unreachable!(),
    }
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
    global_max_calltree: u32,
    max_strahler_step: usize,
    cur_step: usize,
    loops_erased: u64,
    clamps_total: u64,
    nontrivial_highray_seen: u64,
    op_cap: u64,
    aborted: bool,
}

impl RangeTableEngine {
    fn new(op_cap: u64) -> Self {
        RangeTableEngine {
            st: BitStore::new(),
            cache: HashMap::with_capacity(256),
            z_memo: HashMap::with_capacity(512),
            t_memo: HashMap::with_capacity(512),
            fixes_memo: HashMap::with_capacity(256),
            clamp_memo: HashMap::with_capacity(256),
            per_gate_misses: HashMap::with_capacity(256),
            per_gate_merges: HashMap::with_capacity(64),
            total_recursive_calls: 0,
            total_recursive_misses: 0,
            cur_q_misses: HashMap::with_capacity(64),
            max_1q_gate_miss: 0,
            max_1q_pn_miss: 0,
            max_1q_cert_miss: 0,
            global_max_strahler: 0,
            pn_max_strahler: 0,
            cert_max_strahler: 0,
            global_max_calltree: 0,
            max_strahler_step: 0,
            cur_step: 0,
            loops_erased: 0,
            clamps_total: 0,
            nontrivial_highray_seen: 0,
            op_cap,
            aborted: false,
        }
    }

    fn z_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.z_memo.get(&k) { return r; }
        let r = if k < 0 {
            let (a, p) = self.z_aff(words, -k); (-a, p + a)
        } else {
            match words[k as usize] {
                Wire::Id | Wire::Lift(_) => (0, 0),
                Wire::X => (-1, 1),
                Wire::Raise0(m) => (m as i64, 1 - (m as i64)),
                Wire::Cat(u, v) => {
                    let (au, pu) = self.z_aff(words, u);
                    let (av, pv) = self.z_aff(words, v);
                    (au + av, pu.min(pv - au))
                }
            }
        };
        self.z_memo.insert(k, r); r
    }

    fn top_aff(&mut self, words: &[Wire], k: i32) -> (i64, i64) {
        if k == 0 { return (0, 0); }
        if let Some(&r) = self.t_memo.get(&k) { return r; }
        let r = if k < 0 {
            let (d, r0) = self.top_aff(words, -k); (-d, (r0 + d).max(0))
        } else {
            match words[k as usize] {
                Wire::Id => (0, 0),
                Wire::X => (-1, 2),
                Wire::Raise0(m) => (m as i64, 1),
                Wire::Lift(u) => { let (du, ru) = self.top_aff(words, u); (du, ru + 1) }
                Wire::Cat(u, v) => {
                    let (du, ru) = self.top_aff(words, u);
                    let (dv, rv) = self.top_aff(words, v);
                    (du + dv, ru.max(rv - du))
                }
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
                if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) {
                    found = Some((idx, m)); break;
                }
            }
            if let Some((idx, m)) = found { items.remove(idx); cur = m; merges += 1; }
            else { break; }
        }
        items.push(cur);
        self.cache.insert(k, items);
        if merges > 0 { *self.per_gate_merges.entry(k).or_insert(0) += merges; }
    }

    fn merge_child_maps(k: i32, mut chs: Vec<HashMap<i32, (u32, u64, u32)>>) -> HashMap<i32, (u32, u64, u32)> {
        if chs.is_empty() { let mut m = HashMap::with_capacity(1); m.insert(k, (0, 1, 0)); return m; }
        let mut acc = chs.remove(0);
        for d in chs {
            for (g, (s2, l2, ct2)) in d {
                acc.entry(g).and_modify(|e| {
                    let (s1, l1, ct1) = *e;
                    let ns = if s1 == s2 { s1 + 1 } else { s1.max(s2) };
                    *e = (ns, l1 + l2, 1 + ct1.max(ct2));
                }).or_insert((s2, l2, ct2));
            }
        }
        acc.insert(k, (0, 1, 0)); acc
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
        if k == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac), false, None); }
        if let Some(pcs) = self.cache.get(&k) {
            for i in 0..pcs.len() {
                let pc = self.cache[&k][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) {
                    return (pc, y, false, None);
                }
            }
        }
        self.total_recursive_misses += 1;
        *self.per_gate_misses.entry(k).or_insert(0) += 1;

        let (d_top, r_top) = self.top_aff(words, k);
        if slot >= r_top {
            let pc = FusedPiece::Ray { r: r_top, shift: d_top };
            self.insert_piece(k, pc);
            let m = if track_tree { let mut h = HashMap::new(); h.insert(k, (0, 1, 0)); Some(h) } else { None };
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
                    let m = if track_tree { let mut h = HashMap::new(); h.insert(k, (0, 1, 0)); Some(h) } else { None };
                    return (pc, y, true, m);
                }
            }
        }

        let mut child_maps: Vec<HashMap<i32, (u32, u64, u32)>> = Vec::new();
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
            for (_g, (s, _l, ct)) in m {
                if ct > self.global_max_calltree { self.global_max_calltree = ct; }
                if is_pn { if s > self.pn_max_strahler { self.pn_max_strahler = s; } }
                else { if s > self.cert_max_strahler { self.cert_max_strahler = s; } }
                if s > self.global_max_strahler {
                    self.global_max_strahler = s;
                    self.max_strahler_step = self.cur_step;
                }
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
    qmode: QMode,
    sched: Sched,
    todo: VecDeque<(i32, i32)>,
    nodes: HashMap<i32, (u8, i32, i32)>,
    nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>,
    words: Vec<Wire>,
    steps: usize,
    pn_steps: usize,
    ann_hits: usize,
    comm_hits: usize,
    pn_hash: u64,
}

impl OpNet {
    fn new(tm: &Term, qmode: QMode, sched: Sched, eng: &mut RangeTableEngine, track_tree: bool) -> Self {
        let mut net = OpNet {
            qmode, sched,
            todo: VecDeque::with_capacity(128),
            nodes: HashMap::with_capacity(256),
            nid: 0,
            mate: HashMap::with_capacity(512),
            words: vec![Wire::Id, Wire::X],
            steps: 0, pn_steps: 0, ann_hits: 0, comm_hits: 0,
            pn_hash: 0xcbf29ce484222325,
        };
        net.compile(tm, eng, track_tree);
        net
    }

    #[inline] fn make(&mut self, w: Wire) -> i32 { self.words.push(w); (self.words.len() - 1) as i32 }
    #[inline] fn cat(&mut self, w: i32, v: i32) -> i32 {
        if w == 0 { return v; } if v == 0 { return w; } if w == -v { return 0; }
        self.make(Wire::Cat(w, v))
    }
    #[inline] fn shift(&mut self, k: u32) -> i32 {
        if k == 0 { 0 } else if k == 1 { -1 } else { self.make(Wire::Raise0(k)) }
    }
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
            let (wn, kind) = if sh == 0 { (0, 1u8) }
            else if sh > 0 { (self.shift(sh as u32), 2u8) }
            else { (-self.shift((-sh) as u32), 3u8) };
            eng.clamps_total += 1;
            eng.clamp_memo.insert(w_out, (wn, kind));
            return wn;
        }
        if eng.aborted { return w_out; }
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
            let mut lb: i64 = 1;
            for f in raw_facs {
                if f == 0 { dropped = true; continue; }
                if lb >= 1 && eng.is_certified_fixes_ge_one(&self.words, f, track_tree) {
                    dropped = true; continue;
                }
                if eng.aborted { return w_out; }
                if kept.last().copied() == Some(-f) {
                    kept.pop(); dropped = true;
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
                            Wire::Lift(_) => { lb = 1; }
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
                eng.clamps_total += 1;
                eng.clamp_memo.insert(w_out, (wn, 4));
                return wn;
            }
        }
        eng.nontrivial_highray_seen += 1;
        eng.clamp_memo.insert(w_out, (w_out, 5));
        w_out
    }

    #[inline] fn new_node(&mut self, t: u8, o: Option<i32>, w: i32) -> i32 {
        let i = self.nid; self.nid += 1;
        let orig = match o { Some(v) => v, None => if t == b'P' || t == b'N' { i } else { -1 } };
        self.nodes.insert(i, (t, orig, w)); i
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
                        w = 0; eng.loops_erased += 1;
                    }
                }
            }
            QMode::HighRayClamp => {
                if w != 0 && !eng.aborted {
                    if is_free_end_port(&self.nodes, a) { w = self.highray_clamp(w, eng, track_tree); }
                    else if is_free_end_port(&self.nodes, b) { w = -self.highray_clamp(-w, eng, track_tree); }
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
                self.link(a, b, w, eng, track_tree); continue;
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
                Term::Var(u) => {
                    let f = *fresh; *fresh -= 1;
                    let mut m = HashMap::new(); m.insert(*u, ((f, 0), 0)); ((f, 0), m)
                }
                Term::Lam(b) => {
                    let (body, mut vs) = go(net, b, arcs, fresh);
                    let i = net.new_node(b'L', None, 0);
                    arcs.push(((i, 2), body, 0));
                    let (port, k) = match vs.remove(&0) {
                        Some(pk) => pk, None => ((net.new_node(b'-', None, 0), 0), 0),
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
                    for (&k, &q) in vf.iter() { if !va.contains_key(&k) { vs.insert(k, q); } }
                    let mut va_keys: Vec<u32> = va.keys().copied().collect();
                    va_keys.sort_unstable();
                    for j in va_keys {
                        let (p, k) = va[&j];
                        if let Some(&(q, h)) = vf.get(&j) {
                            let sj = net.shift(j);
                            let d = net.new_node(b'N', None, sj);
                            let sh = net.shift(h); let sk = net.shift(k);
                            arcs.push(((d, 1), q, sh)); arcs.push(((d, 2), p, sk));
                            vs.insert(j, ((d, 0), 0));
                        } else { vs.insert(j, (p, k)); }
                    }
                    ((i, 2), vs)
                }
            }
        }
        let (root, fv) = go(self, tm, &mut arcs, &mut fresh);
        debug_assert!(fv.is_empty());
        let d = self.new_node(b'K', None, 0);
        arcs.push(((-1, 0), (d, 1), 0));
        arcs.push(((d, 0), root, 0));
        self.splice(arcs, true, eng, track_tree);
    }

    #[inline]
    fn redex_tier(&self, i: i32, j: i32, delay_pn: bool) -> u8 {
        let a = self.nodes[&i].0;
        let b = self.nodes[&j].0;
        if a == b'+' || b == b'-' || (a == b'H' && b == b'K') { return 0; }
        if a == b'L' && b == b'A' { return 1; }
        if a == b'H' || b == b'K' { return 2; } // LK, PK, H*
        if !delay_pn {
            if a == b'P' && b == b'N' { return 3; }
            if a == b'P' && b == b'A' { return 4; }
            5 // LN
        } else {
            if a == b'P' && b == b'A' { return 3; }
            if a == b'L' && b == b'N' { return 4; }
            5 // PN
        }
    }

    fn pop_next_redex(&mut self) -> Option<(i32, i32)> {
        if self.todo.is_empty() { return None; }
        match self.sched {
            Sched::Fifo => self.todo.pop_front(),
            Sched::Lifo => self.todo.pop_back(),
            Sched::SafeEager => {
                let mut best_idx = 0usize; let mut best_tier = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let t = self.redex_tier(i, j, false);
                    if t < best_tier { best_tier = t; best_idx = idx; if t == 0 { break; } }
                }
                self.todo.remove(best_idx)
            }
            Sched::SafeEagerCBV => {
                let mut best_idx = 0usize; let mut best_tier = 255u8; let mut best_id = i32::MIN;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let t = self.redex_tier(i, j, false);
                    let id_key = if t == 1 { i.max(j) } else { -(idx as i32) };
                    if t < best_tier || (t == best_tier && id_key > best_id) {
                        best_tier = t; best_id = id_key; best_idx = idx;
                    }
                }
                self.todo.remove(best_idx)
            }
            Sched::SafeEagerDelayPN => {
                let mut best_idx = 0usize; let mut best_tier = 255u8;
                for (idx, &(i, j)) in self.todo.iter().enumerate() {
                    let t = self.redex_tier(i, j, true);
                    if t < best_tier { best_tier = t; best_idx = idx; if t == 0 { break; } }
                }
                self.todo.remove(best_idx)
            }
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
    pn_hash: u64,
    rec_calls: u64,
    rec_misses: u64,
    w_table: u64,
    w_raw: u64,
    d_strahler_1q: u32,
    pn_strahler: u32,
    cert_strahler: u32,
    max_1q_gate_miss: u64,
    max_1q_pn_miss: u64,
    max_1q_cert_miss: u64,
    max_str_step: usize,
    clamps_total: u64,
    nontrivial_highray: u64,
    wall_ms: f64,
    term_db: String,
}

fn run_term(
    name: &str, vector: &str, tm: &Term, qmode: QMode, sched: Sched,
    max_steps: usize, op_cap: u64, keep_term_json: bool,
) -> RunMetrics {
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
            let gw1 = net.cat(wa, w);
            let g_bf = net.cat(gw1, -wb);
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
            let v = if is_la { let lw = net.make(Wire::Lift(w)); net.cat(lw, 1) } else { w };
            let naux = aux_pol(a).len();
            for t in 0..naux { arcs.push((l[t], r[t], v)); }
        } else if ab == (b'L', b'K') {
            let h = net.new_node(b'L', None, 0);
            let x = net.new_node(b'H', None, 0);
            let y = net.new_node(b'K', None, 0);
            arcs.push(((h, 0), r[0], w));
            arcs.push((l[0], (x, 0), 0)); arcs.push((l[1], (y, 0), 0));
            arcs.push(((x, 1), (h, 1), 0)); arcs.push(((y, 1), (h, 2), 0));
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
            arcs.push((l[0], (h, 0), 0)); arcs.push((l[1], (g, 0), 0));
            arcs.push(((v, 0), r[0], w));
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
            let bw = net.cat(wb, -w); let lbw = net.make(Wire::Lift(bw)); let sh1 = net.shift(1);
            let v = net.cat(sh1, lbw);
            let cs = [net.new_node(b'L', None, 0), net.new_node(b'L', None, 0)];
            let fs = [net.new_node(b'P', Some(p), v), net.new_node(b'N', Some(p), v)];
            for k in 0..2 {
                arcs.push(((cs[k], 0), r[k], w)); arcs.push((l[k], (fs[k], 0), 0));
                for t in 0..2 { arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0)); }
            }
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
    for c in s.chars() {
        match c { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), '\n' => out.push_str("\\n"), _ => out.push(c) }
    }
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
// 5. ADVERSARIAL EVOLUTIONARY GENOME TARGETING `FIFO` & `Safe-Eager`!
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct FifoAttackGenome {
    family: u8,   // 0..9: DelayedCasc, BlockedG_Casc, BlockedG_TinyChurch, LiftBand_Casc, LiftBand_TinyChurch, LiftBand_Comb, Y_Scott, OmegaGuard, OpenBox_v1_6, MixDag
    variant: u8,  // 0..11
    k: u8,        // 1..5
    s: u8,        // 1..5
    delay: u8,    // 0..6
    shift_w: u8,  // 1..3
    trig: u8,     // 0..7
    wrap: u8,     // 0..7
}

fn build_fifo_attack(g: &FifoAttackGenome) -> (String, Term) {
    let k = g.k.clamp(1, 5) as u32;
    let s = g.s.clamp(1, 5) as u32;
    let d = g.delay as u32;
    let sw = g.shift_w.clamp(1, 3) as u32;
    let base = match g.family % 10 {
        0 => {
            // Delayed BUMP_BF_1 inside CascUTLC (dummy lams, K-guards, beta-delay, C2-wrap!)
            let seed = match g.variant % 5 {
                0 => wrap_dummy_lams(d + 1, &comb_bump_bf1(), true),
                1 => k_ret(d + 1, &comb_bump_bf1()),
                2 => wrap_beta_delay(d + 1, &comb_bump_bf1()),
                3 => app(comb_c2(), lam(app(lift_db(&comb_bump_bf1(), 1), Term::Var(0)))),
                _ => lam(app(lift_db(&k_ret(d + 1, &comb_bump_bf1()), 1), Term::Var(0))),
            };
            make_casc_with_seed(&seed, k.min(4), s.min(4), sw, (g.trig & 1) as u32 + 1, (g.trig >> 1) & 3)
        }
        1 => make_blocked_g_casc(k.min(4), s.min(4), g.variant % 3),
        2 => {
            let km = match g.variant % 3 { 0 => 3, 1 => 4, _ => 8 };
            let sm = match g.s % 3 { 0 => 3, 1 => 4, _ => 8 };
            make_blocked_g_tiny_church(km, sm, if (g.shift_w & 1) == 0 { 2 } else { 1 }, ((g.delay % 2) + 1) as u32, g.trig & 1)
        }
        3 => {
            let seed = make_liftband_seed(g.variant % 10);
            make_casc_with_seed(&seed, k.min(4), s.min(4), sw, (g.trig & 1) as u32 + 1, (g.trig >> 1) & 3)
        }
        4 => {
            let seed = make_liftband_seed(g.variant % 10);
            let km = if (g.k & 1) == 0 { 4 } else { 3 };
            let sm = if (g.s & 1) == 0 { 4 } else { 3 };
            make_tiny_church_seeded(&seed, km, sm, if (g.shift_w & 1) == 0 { 2 } else { 1 }, ((g.delay % 2) + 1) as u32)
        }
        5 => {
            let payload = if (g.variant & 1) == 0 {
                make_comb_bf_only(k.min(4), sw.min(2))
            } else {
                let ws: Vec<u32> = match g.variant % 4 {
                    1 => vec![1, 2, 4],
                    3 => vec![1, 3, 7],
                    _ => vec![2, 3, 5],
                };
                make_zero_comm_ss(&ws)
            };
            let targ = match (g.variant >> 1) % 4 {
                0 => comb_i(), 1 => comb_exp(), 2 => comb_d(), _ => comb_l_op(),
            };
            make_liftband_wrapped_trigger((d % 3) + 1, &payload, &targ, s.min(4), g.trig)
        }
        6 => make_y_comb_delayed_bump(k.min(3), s.min(3), (g.variant & 1) == 1),
        7 => make_omega_guarded_casc(k.min(3), s.min(3), g.variant % 3),
        8 => make_open_box_v((g.variant % 6) + 1, k.min(4), s.min(4)),
        _ => {
            // Mix: NB_S509_Casc or BlockedG + LiftBand hybrid!
            if (g.variant & 1) == 0 {
                make_nb_s509_casc(k.min(4))
            } else {
                let lb = make_liftband_seed(g.variant % 9);
                let blk = make_blocked_g_bump();
                let seed = lam(app(lift_db(&lb, 1), app(app(lift_db(&blk, 1), lift_db(&comb_i(), 1)), Term::Var(0))));
                make_casc_with_seed(&seed, k.min(3), s.min(3), sw.min(2), 1, g.trig & 3)
            }
        }
    };
    let tm = match g.wrap % 8 {
        0 => base,
        1 => k_ret((d % 3) + 1, &base),
        2 => wrap_dummy_lams((d % 3) + 1, &base, true),
        3 => make_lift_band(2, &base, &comb_i()),
        4 => app(make_lift_band(2, &base, &comb_d()), comb_i()),
        5 => app(comb_d(), base),
        6 => app(comb_c2(), base),
        _ => app(lam(app(lift_db(&comb_k(), 1), app(Term::Var(0), lift_db(&comb_i(), 1)))), base),
    };
    let nm = format!("fa_f{}_v{}_k{}s{}_d{}w{}_t{}wr{}", g.family, g.variant, g.k, g.s, g.delay, g.shift_w, g.trig, g.wrap);
    (nm, tm)
}

fn rand_genome(rng: &mut XorShift64) -> FifoAttackGenome {
    FifoAttackGenome {
        family: rng.gen_range(10) as u8,
        variant: rng.gen_range(12) as u8,
        k: (1 + rng.gen_range(5)) as u8,
        s: (1 + rng.gen_range(5)) as u8,
        delay: rng.gen_range(7) as u8,
        shift_w: (1 + rng.gen_range(3)) as u8,
        trig: rng.gen_range(8) as u8,
        wrap: rng.gen_range(8) as u8,
    }
}

fn mutate_genome(rng: &mut XorShift64, g: &FifoAttackGenome) -> FifoAttackGenome {
    let mut ng = g.clone();
    let flips = 1 + rng.gen_range(2);
    for _ in 0..flips {
        match rng.gen_range(8) {
            0 => ng.family = rng.gen_range(10) as u8,
            1 => ng.variant = rng.gen_range(12) as u8,
            2 => ng.k = (1 + rng.gen_range(5)) as u8,
            3 => ng.s = (1 + rng.gen_range(5)) as u8,
            4 => ng.delay = rng.gen_range(7) as u8,
            5 => ng.shift_w = (1 + rng.gen_range(3)) as u8,
            6 => ng.trig = rng.gen_range(8) as u8,
            _ => ng.wrap = rng.gen_range(8) as u8,
        }
    }
    ng
}

fn gen_random_adversarial_term(rng: &mut XorShift64, depth: u32, budget: usize) -> Term {
    let atoms: [fn() -> Term; 14] = [
        comb_i, comb_d, comb_k, comb_c2, comb_l_op, comb_fc, comb_exp, comb_kdup,
        comb_bump_bf1, comb_bump_bf2, comb_ut_s509, make_blocked_g_bump,
        || make_liftband_seed(2), || make_liftband_seed(5),
    ];
    if budget <= 1 {
        if depth > 0 && rng.gen_range(10) < 6 {
            return Term::Var(rng.gen_range(depth as usize) as u32);
        }
        return lift_db(&atoms[rng.gen_range(atoms.len())](), depth);
    }
    let r = rng.gen_range(12);
    if depth > 0 && r < 3 {
        Term::Var(rng.gen_range(depth as usize) as u32)
    } else if r < 6 {
        lam(gen_random_adversarial_term(rng, depth + 1, budget - 1))
    } else if r < 10 {
        let b1 = 1 + rng.gen_range(budget - 1);
        let b2 = (budget - 1).saturating_sub(b1).max(1);
        app(gen_random_adversarial_term(rng, depth, b1), gen_random_adversarial_term(rng, depth, b2))
    } else {
        lift_db(&atoms[rng.gen_range(atoms.len())](), depth)
    }
}

// =============================================================================
// 6. FULL BATTERY-A CRUCIBLE RUNNER (`>= 7,000` UNIQUE MODE-2 RUNS!)
// =============================================================================

fn run_battery_a(out_path: &str) {
    let t_global = Instant::now();
    let mut rng = XorShift64::new(69012026);
    let mut hash_mismatches: u64 = 0;

    let mut av1_rows: Vec<RunMetrics> = Vec::new();
    let mut av2_rows: Vec<RunMetrics> = Vec::new();
    let mut av3_rows: Vec<RunMetrics> = Vec::new();

    let mut run_sched_modes = |nm: &str, vec_tag: &str, tm: &Term, scheds: &[Sched], ms: usize, rows: &mut Vec<RunMetrics>| {
        for &sc in scheds {
            let m0 = run_term(nm, vec_tag, tm, QMode::Baseline, sc, ms, 500_000, false);
            let m2 = run_term(nm, vec_tag, tm, QMode::HighRayClamp, sc, ms, 500_000, true);
            if !m0.aborted && !m2.aborted && m0.u_steps == m2.u_steps && (m0.pn_hash != m2.pn_hash || m0.pn_steps != m2.pn_steps) {
                hash_mismatches += 1;
                eprintln!("  [HASH MISMATCH] {} [{}]", nm, sc.name());
            }
            rows.push(m0);
            rows.push(m2);
        }
    };

    let core_scheds = [Sched::Fifo, Sched::SafeEager, Sched::SafeEagerCBV, Sched::SafeEagerDelayPN];

    // -------------------------------------------------------------------------
    // A-V1: Delayed BUMP_BF_1 (Dummy-λ, K-guard, C2-wrap) & Variable-Blocked `BlockedG`!
    // -------------------------------------------------------------------------
    eprintln!("[A-V1] Delayed BUMP_BF_1 & Variable-Blocked `BlockedG` (FIFO / SafeEager / SafeEagerCBV / SafeEagerDelayPN)...");
    for m in [1u32, 2, 4, 8] {
        let s_dl = wrap_dummy_lams(m, &comb_bump_bf1(), true);
        run_sched_modes(&format!("DelayLam{}_Casc(k=4)", m), "AV1_DelayLam", &make_casc_with_seed(&s_dl, 4, 4, 2, 2, 0), &core_scheds, 750, &mut av1_rows);
        let s_kg = k_ret(m, &comb_bump_bf1());
        run_sched_modes(&format!("KGuard{}_Casc(k=4)", m), "AV1_KGuard", &make_casc_with_seed(&s_kg, 4, 4, 2, 2, 0), &core_scheds, 750, &mut av1_rows);
        let s_bd = wrap_beta_delay(m, &comb_bump_bf1());
        run_sched_modes(&format!("BetaDelay{}_Casc(k=4)", m), "AV1_BetaDelay", &make_casc_with_seed(&s_bd, 4, 4, 2, 2, 0), &core_scheds, 750, &mut av1_rows);
    }
    let s_c2w = app(comb_c2(), comb_bump_bf1());
    run_sched_modes("C2Wrap_BUMP_Casc(k=4)", "AV1_C2Wrap", &make_casc_with_seed(&s_c2w, 4, 4, 2, 2, 0), &core_scheds, 750, &mut av1_rows);

    for k in [2u32, 3, 4, 5, 6] {
        for mode in 0..=2u8 {
            let tm = make_blocked_g_casc(k, k, mode);
            run_sched_modes(&format!("BlockedG_Casc(k={},m{})", k, mode), "AV1_BlockedG", &tm, &core_scheds, 650 + (k as usize) * 120, &mut av1_rows);
        }
    }
    for &(nm, km, sm, sw, sc, fm) in &[
        ("BlockedG_TinyChurch(k4,s3,w1,fm0)", 4u8, 3u8, 1u32, 1u32, 0u8),
        ("BlockedG_TinyChurch(k4,s4,w2,fm0)", 4, 4, 2, 1, 0),
        ("BlockedG_TinyChurch(k4,s4,w2,fm1)", 4, 4, 2, 1, 1),
        ("BlockedG_TinyChurch(k8,s8,w2,fm0)", 8, 8, 2, 1, 0),
        ("BlockedG_TinyChurch(k8,s8,w2,fm1)", 8, 8, 2, 1, 1),
    ] {
        let tm = make_blocked_g_tiny_church(km, sm, sw, sc, fm);
        run_sched_modes(nm, "AV1_BlockedG_TC", &tm, &core_scheds, 1100, &mut av1_rows);
    }

    for chunk in av1_rows.chunks(2) {
        let (m0, m2) = (&chunk[0], &chunk[1]);
        if m2.d_strahler_1q >= 2 || m2.w_table >= 40 {
            eprintln!("  [AV1 HIT] {:36} [{:6}] | M0:STR={:2} 1Q={:4} W={:4} | M2:STR={:2}(pn={},ct={}) 1Q={:4}(pn={}) W={:4} u={:4} comm={:3} nt={:3}",
                m2.name, m2.sched, m0.d_strahler_1q, m0.max_1q_gate_miss, m0.w_table,
                m2.d_strahler_1q, m2.pn_strahler, m2.cert_strahler, m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.w_table, m2.u_steps, m2.comm_hits, m2.nontrivial_highray);
        }
    }

    // -------------------------------------------------------------------------
    // A-V2: Track 68G3's `LiftBand_2` Assault (`BUMP_BF_1`, `Comb_BF(k)`, `SUBSET-SUM`, `TinyChurchBF`)!
    // -------------------------------------------------------------------------
    eprintln!("[A-V2] Track 68G3 `LiftBand_2` Assault under FIFO / SafeEager / SafeEagerCBV / SafeEagerDelayPN...");
    for var in 0..=9u8 {
        let seed = make_liftband_seed(var);
        run_sched_modes(&format!("LiftBand2_Seed{}_Casc(k=4)", var), "AV2_LiftBand_Casc", &make_casc_with_seed(&seed, 4, 4, 2, 2, 0), &core_scheds, 900, &mut av2_rows);
        run_sched_modes(&format!("LiftBand2_Seed{}_TC(k4,s4)", var), "AV2_LiftBand_TC", &make_tiny_church_seeded(&seed, 4, 4, 2, 1), &core_scheds, 900, &mut av2_rows);
    }
    for k in [2u32, 3, 4, 5, 6] {
        let comb_k = make_comb_bf_only(k, 2);
        for &(tnm, ref targ) in &[("I", comb_i()), ("EXP", comb_exp()), ("D", comb_d()), ("L", comb_l_op())] {
            for trig in [0u8, 1, 2, 4] {
                let tm = make_liftband_wrapped_trigger(2, &comb_k, targ, k, trig);
                run_sched_modes(&format!("LiftBand2(Comb(k={}),{},t{})", k, tnm, trig), "AV2_LiftBand_Comb", &tm, &core_scheds, 900, &mut av2_rows);
            }
        }
    }
    // `LiftBand_2(G_n(SUBSET-SUM))` inside CascUTLC & TinyChurch & trigger!
    for &(wnm, ws) in &[("SS_1_2_4_8", &[1u32, 2, 4, 8][..]), ("SS_1_3_7_15", &[1, 3, 7, 15][..]), ("SS_2_3_5_7", &[2, 3, 5, 7][..])] {
        let gss = make_zero_comm_ss(ws);
        for &(tnm, ref targ) in &[("I", comb_i()), ("EXP", comb_exp()), ("D", comb_d())] {
            let lb_ss = make_lift_band(2, &gss, targ);
            let tm_tr = make_liftband_wrapped_trigger(2, &gss, targ, 4, 0);
            run_sched_modes(&format!("LiftBand2({},{})_Trig", wnm, tnm), "AV2_LiftBand_SS", &tm_tr, &core_scheds, 900, &mut av2_rows);
            let tm_cs = make_casc_with_seed(&lam(app(app(lift_db(&lb_ss, 1), lift_db(&comb_i(), 1)), Term::Var(0))), 3, 3, 2, 1, 0);
            run_sched_modes(&format!("LiftBand2({},{})_Casc", wnm, tnm), "AV2_LiftBand_SS", &tm_cs, &core_scheds, 900, &mut av2_rows);
            let tm_tc = make_tiny_church_seeded(&lam(app(app(lift_db(&lb_ss, 1), lift_db(&comb_i(), 1)), Term::Var(0))), 4, 4, 2, 1);
            run_sched_modes(&format!("LiftBand2({},{})_TC", wnm, tnm), "AV2_LiftBand_SS", &tm_tc, &core_scheds, 900, &mut av2_rows);
        }
    }
    // `LiftBand_2(TinyChurchBF)` itself!
    let tc4 = make_tiny_church_seeded(&comb_bump_bf1(), 4, 4, 2, 1);
    let tc8 = make_tiny_church_seeded(&comb_bump_bf1(), 8, 8, 2, 1);
    for (nm, tc) in [("TC4", &tc4), ("TC8", &tc8)] {
        let tm1 = app(make_lift_band(2, tc, &comb_i()), comb_i());
        let tm2 = app(comb_d(), make_lift_band(2, tc, &comb_d()));
        run_sched_modes(&format!("LiftBand2({})_I", nm), "AV2_LiftBand_TCWrap", &tm1, &core_scheds, 1000, &mut av2_rows);
        run_sched_modes(&format!("D(LiftBand2({},D))", nm), "AV2_LiftBand_TCWrap", &tm2, &core_scheds, 1000, &mut av2_rows);
    }

    for chunk in av2_rows.chunks(2) {
        let (m0, m2) = (&chunk[0], &chunk[1]);
        if m2.d_strahler_1q >= 2 || m2.w_table >= 40 {
            eprintln!("  [AV2 HIT] {:36} [{:6}] | M0:STR={:2} 1Q={:4} W={:4} | M2:STR={:2}(pn={},ct={}) 1Q={:4}(pn={}) W={:4} u={:4} comm={:3} nt={:3}",
                m2.name, m2.sched, m0.d_strahler_1q, m0.max_1q_gate_miss, m0.w_table,
                m2.d_strahler_1q, m2.pn_strahler, m2.cert_strahler, m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.w_table, m2.u_steps, m2.comm_hits, m2.nontrivial_highray);
        }
    }

    // -------------------------------------------------------------------------
    // A-V3: `Y`-Combinator / `Ω`-Guarded + `NB_S509_Casc` + `OpenBox2Lam_v1..v6`!
    // -------------------------------------------------------------------------
    eprintln!("[A-V3] Y-Combinator / Omega-Guarded + NB_S509_Casc + OpenBox2Lam_v1..v6...");
    for k in [2u32, 3, 4] {
        for use_lb in [false, true] {
            let tm = make_y_comb_delayed_bump(k, k, use_lb);
            run_sched_modes(&format!("Y_Scott_Comb(k={},lb={})", k, use_lb as u8), "AV3_YComb", &tm, &core_scheds, 1200, &mut av3_rows);
        }
        for gm in 0..=2u8 {
            let tm = make_omega_guarded_casc(k, k, gm);
            run_sched_modes(&format!("OmegaGuard_m{}_Casc(k={})", gm, k), "AV3_OmegaGuard", &tm, &core_scheds, 900, &mut av3_rows);
        }
    }
    for k in 2..=6u32 {
        let tm = make_nb_s509_casc(k);
        run_sched_modes(&format!("NB_S509_Casc_BF(k={})", k), "AV3_NB_S509_Casc", &tm, &core_scheds, 900, &mut av3_rows);
    }
    for v in 1..=6u8 {
        for k in [2u32, 3, 4, 5, 6] {
            let tm = make_open_box_v(v, k, k);
            run_sched_modes(&format!("OpenBox2Lam_v{}(k={})", v, k), "AV3_OpenBox_v1_6", &tm, &core_scheds, 800 + (k as usize) * 80, &mut av3_rows);
        }
    }

    for chunk in av3_rows.chunks(2) {
        let (m0, m2) = (&chunk[0], &chunk[1]);
        if m2.d_strahler_1q >= 2 || m2.w_table >= 40 {
            eprintln!("  [AV3 HIT] {:36} [{:6}] | M0:STR={:2} 1Q={:4} W={:4} | M2:STR={:2}(pn={},ct={}) 1Q={:4}(pn={}) W={:4} u={:4} comm={:3} nt={:3}",
                m2.name, m2.sched, m0.d_strahler_1q, m0.max_1q_gate_miss, m0.w_table,
                m2.d_strahler_1q, m2.pn_strahler, m2.cert_strahler, m2.max_1q_gate_miss, m2.max_1q_pn_miss, m2.w_table, m2.u_steps, m2.comm_hits, m2.nontrivial_highray);
        }
    }

    // -------------------------------------------------------------------------
    // A-V4: `7,000+` UNIQUE CLOSED-UTLC ADVERSARIAL SIEGE ON `FIFO + M2` & `SafeEager + M2`!
    // -------------------------------------------------------------------------
    eprintln!("[A-V4] Launching 7,000+ Unique Closed-UTLC Red-Team Siege on FIFO + Mode 2 & SafeEager + Mode 2...");
    let t_av4 = Instant::now();
    let mut seen_fifo: HashSet<Term> = HashSet::with_capacity(8192);
    let mut seen_se: HashSet<Term> = HashSet::with_capacity(8192);
    let mut hist_rnd_fifo: HashMap<u32, u64> = HashMap::new();
    let mut hist_rnd_se: HashMap<u32, u64> = HashMap::new();
    let mut hist_evo_fifo: HashMap<u32, u64> = HashMap::new();
    let mut hist_evo_se: HashMap<u32, u64> = HashMap::new();

    // 4A: 2,000 Random Adversarial-Atom Closed UTLC (1,000 FIFO + 1,000 SafeEager)
    let mut rnd_fifo_n = 0usize; let mut rnd_se_n = 0usize;
    let mut top_rnd: Vec<((u32, u64, u64), RunMetrics)> = Vec::new();
    let mut att = 0usize;
    while (rnd_fifo_n < 1000 || rnd_se_n < 1000) && att < 30_000 {
        att += 1;
        let budget = 6 + rng.gen_range(24);
        let tm = gen_random_adversarial_term(&mut rng, 0, budget);
        let asz = ast_size(&tm);
        if asz < 6 || asz > 180 { continue; }
        if rnd_fifo_n < 1000 && seen_fifo.insert(tm.clone()) {
            let m = run_term(&format!("rnd_fifo_{}", rnd_fifo_n), "AV4A_Rnd_FIFO", &tm, QMode::HighRayClamp, Sched::Fifo, 650, 70_000, false);
            rnd_fifo_n += 1;
            *hist_rnd_fifo.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.max_1q_gate_miss, m.w_table);
            if top_rnd.len() < 15 || fit > top_rnd.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                top_rnd.push((fit, mc));
                top_rnd.sort_by(|a, b| b.0.cmp(&a.0));
                if top_rnd.len() > 15 { top_rnd.truncate(15); }
            }
        } else if rnd_se_n < 1000 && seen_se.insert(tm.clone()) {
            let m = run_term(&format!("rnd_se_{}", rnd_se_n), "AV4A_Rnd_SafeEager", &tm, QMode::HighRayClamp, Sched::SafeEager, 650, 70_000, false);
            rnd_se_n += 1;
            *hist_rnd_se.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.max_1q_gate_miss, m.w_table);
            if top_rnd.len() < 15 || fit > top_rnd.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                top_rnd.push((fit, mc));
                top_rnd.sort_by(|a, b| b.0.cmp(&a.0));
                if top_rnd.len() > 15 { top_rnd.truncate(15); }
            }
        }
    }
    eprintln!("  [AV4A Done] rnd_fifo={} hist={:?} | rnd_se={} hist={:?} ({:.2}s)",
        rnd_fifo_n, hist_rnd_fifo, rnd_se_n, hist_rnd_se, t_av4.elapsed().as_secs_f64());

    // 4B: 2,500 Evolutionary Max-(STR, 1Q, W_table) specifically attacking `FIFO + Mode 2`!
    let t_4b = Instant::now();
    let mut evo_fifo_n = 0usize;
    let mut beam_fifo: Vec<((u32, u64, u64, u64), FifoAttackGenome, RunMetrics)> = Vec::new();
    for gen in 0..160 {
        if evo_fifo_n >= 2500 { break; }
        let mut cands = Vec::with_capacity(200);
        if gen == 0 {
            for _ in 0..300 { cands.push(rand_genome(&mut rng)); }
        } else {
            for idx in 0..beam_fifo.len().min(25) {
                for _ in 0..4 { cands.push(mutate_genome(&mut rng, &beam_fifo[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_genome(&mut rng)); }
        }
        for g in cands {
            if evo_fifo_n >= 2500 { break; }
            let (nm, tm) = build_fifo_attack(&g);
            if ast_size(&tm) > 360 || !seen_fifo.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "AV4B_Evo_FIFO_M2", &tm, QMode::HighRayClamp, Sched::Fifo, 800, 90_000, false);
            evo_fifo_n += 1;
            *hist_evo_fifo.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.max_1q_gate_miss, m.w_table, m.w_raw);
            if beam_fifo.len() < 25 || fit > beam_fifo.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                beam_fifo.push((fit, g, mc));
                beam_fifo.sort_by(|a, b| b.0.cmp(&a.0));
                if beam_fifo.len() > 25 { beam_fifo.truncate(25); }
            }
        }
    }
    eprintln!("  [AV4B Evo-FIFO Done] n={} hist_STR={:?} top1={:?} ({:.2}s)",
        evo_fifo_n, hist_evo_fifo, beam_fifo.first().map(|x| (&x.2.name, x.0)), t_4b.elapsed().as_secs_f64());

    // 4C: 2,500 Evolutionary Max-(STR, 1Q, W_table) specifically attacking `SafeEager + Mode 2`!
    let t_4c = Instant::now();
    let mut evo_se_n = 0usize;
    let mut beam_se: Vec<((u32, u64, u64, u64), FifoAttackGenome, RunMetrics)> = Vec::new();
    for gen in 0..160 {
        if evo_se_n >= 2500 { break; }
        let mut cands = Vec::with_capacity(200);
        if gen == 0 {
            for _ in 0..300 { cands.push(rand_genome(&mut rng)); }
        } else {
            for idx in 0..beam_se.len().min(25) {
                for _ in 0..4 { cands.push(mutate_genome(&mut rng, &beam_se[idx].1)); }
            }
            for _ in 0..100 { cands.push(rand_genome(&mut rng)); }
        }
        for g in cands {
            if evo_se_n >= 2500 { break; }
            let (nm, tm) = build_fifo_attack(&g);
            if ast_size(&tm) > 360 || !seen_se.insert(tm.clone()) { continue; }
            let m = run_term(&nm, "AV4C_Evo_SafeEager_M2", &tm, QMode::HighRayClamp, Sched::SafeEager, 800, 90_000, false);
            evo_se_n += 1;
            *hist_evo_se.entry(m.d_strahler_1q).or_insert(0) += 1;
            let fit = (m.d_strahler_1q, m.max_1q_gate_miss, m.w_table, m.w_raw);
            if beam_se.len() < 25 || fit > beam_se.last().unwrap().0 {
                let mut mc = m; mc.term_db = term_to_py_string(&tm);
                beam_se.push((fit, g, mc));
                beam_se.sort_by(|a, b| b.0.cmp(&a.0));
                if beam_se.len() > 25 { beam_se.truncate(25); }
            }
        }
    }
    eprintln!("  [AV4C Evo-SafeEager Done] n={} hist_STR={:?} top1={:?} ({:.2}s)",
        evo_se_n, hist_evo_se, beam_se.first().map(|x| (&x.2.name, x.0)), t_4c.elapsed().as_secs_f64());

    // Re-evaluate top champions across ALL 3 schedules (FIFO, SafeEager, SafeEagerCBV) x (M0, M2) for deep verification!
    let mut top_champs: Vec<RunMetrics> = Vec::new();
    let mut seen_db: HashSet<String> = HashSet::new();
    let mut push_champ = |m: &RunMetrics| {
        if !m.term_db.is_empty() && seen_db.insert(m.term_db.clone()) {
            let tm = parse_py_json_term(&m.term_db).unwrap();
            run_sched_modes(&m.name, "TopChamp_CrossSched", &tm, &[Sched::Fifo, Sched::SafeEager, Sched::SafeEagerCBV], 1400, &mut top_champs);
        }
    };
    // Collect top curated hits from AV1/AV2/AV3 + top beams from AV4B/AV4C
    let mut curated_m2: Vec<&RunMetrics> = av1_rows.iter().chain(av2_rows.iter()).chain(av3_rows.iter())
        .filter(|r| r.qmode == 2).collect();
    curated_m2.sort_by(|a, b| (b.d_strahler_1q, b.max_1q_gate_miss, b.w_table).cmp(&(a.d_strahler_1q, a.max_1q_gate_miss, a.w_table)));
    for m in curated_m2.iter().take(20) { push_champ(m); }
    for (_, _, m) in beam_fifo.iter().take(15) { push_champ(m); }
    for (_, _, m) in beam_se.iter().take(15) { push_champ(m); }

    // Aggregate per-schedule Mode-2 maxima!
    let mut sched_max_str: HashMap<String, u32> = HashMap::new();
    let mut sched_max_pn_str: HashMap<String, u32> = HashMap::new();
    let mut sched_max_1q: HashMap<String, u64> = HashMap::new();
    let mut sched_max_w: HashMap<String, u64> = HashMap::new();
    let mut sched_str_ge3: HashMap<String, u64> = HashMap::new();
    let mut upd = |m: &RunMetrics| {
        if m.qmode == 2 {
            let e_s = sched_max_str.entry(m.sched.clone()).or_insert(0);
            if m.d_strahler_1q > *e_s { *e_s = m.d_strahler_1q; }
            let e_ps = sched_max_pn_str.entry(m.sched.clone()).or_insert(0);
            if m.pn_strahler > *e_ps { *e_ps = m.pn_strahler; }
            let e_q = sched_max_1q.entry(m.sched.clone()).or_insert(0);
            if m.max_1q_gate_miss > *e_q { *e_q = m.max_1q_gate_miss; }
            let e_w = sched_max_w.entry(m.sched.clone()).or_insert(0);
            if m.w_table > *e_w { *e_w = m.w_table; }
            if m.d_strahler_1q >= 3 { *sched_str_ge3.entry(m.sched.clone()).or_insert(0) += 1; }
        }
    };
    for r in av1_rows.iter().chain(av2_rows.iter()).chain(av3_rows.iter()).chain(top_champs.iter()) { upd(r); }
    for (_, r) in &top_rnd { upd(r); }
    for (_, _, r) in &beam_fifo { upd(r); }
    for (_, _, r) in &beam_se { upd(r); }
    for (&k, &v) in &hist_rnd_fifo { if k >= 3 { *sched_str_ge3.entry("fifo".into()).or_insert(0) += v; } }
    for (&k, &v) in &hist_evo_fifo { if k >= 3 { *sched_str_ge3.entry("fifo".into()).or_insert(0) += v; } }
    for (&k, &v) in &hist_rnd_se { if k >= 3 { *sched_str_ge3.entry("se_fifo".into()).or_insert(0) += v; } }
    for (&k, &v) in &hist_evo_se { if k >= 3 { *sched_str_ge3.entry("se_fifo".into()).or_insert(0) += v; } }

    let total_m2_runs = (av1_rows.len() + av2_rows.len() + av3_rows.len() + top_champs.len()) / 2 + rnd_fifo_n + rnd_se_n + evo_fifo_n + evo_se_n;
    let total_all_runs = av1_rows.len() + av2_rows.len() + av3_rows.len() + top_champs.len() + rnd_fifo_n + rnd_se_n + evo_fifo_n + evo_se_n;

    eprintln!("\n[BATTERY-A RUST SUMMARY] total_runs={} (Mode2_runs={}) | M0/M2 hash mismatches={} | {:.2}s",
        total_all_runs, total_m2_runs, hash_mismatches, t_global.elapsed().as_secs_f64());
    for sc in ["fifo", "se_fifo", "se_cbv", "se_dpn"] {
        eprintln!("  sched={:8} | max_STR={:2} (pn={:2}) | max_1Q={:4} | max_W={:4} | STR>=3 count={}",
            sc,
            sched_max_str.get(sc).copied().unwrap_or(0),
            sched_max_pn_str.get(sc).copied().unwrap_or(0),
            sched_max_1q.get(sc).copied().unwrap_or(0),
            sched_max_w.get(sc).copied().unwrap_or(0),
            sched_str_ge3.get(sc).copied().unwrap_or(0));
    }

    // Write structured JSON
    let f = File::create(out_path).expect("create json");
    let mut w = BufWriter::new(f);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"total_all_runs\": {},", total_all_runs).unwrap();
    writeln!(w, "  \"total_mode2_runs\": {},", total_m2_runs).unwrap();
    writeln!(w, "  \"m0_m2_hash_mismatches\": {},", hash_mismatches).unwrap();
    writeln!(w, "  \"rnd_fifo_n\": {}, \"rnd_se_n\": {}, \"evo_fifo_n\": {}, \"evo_se_n\": {},", rnd_fifo_n, rnd_se_n, evo_fifo_n, evo_se_n).unwrap();
    writeln!(w, "  \"wall_s\": {:.3},", t_global.elapsed().as_secs_f64()).unwrap();

    let write_hist = |w: &mut BufWriter<File>, key: &str, h: &HashMap<u32, u64>| {
        let mut ks: Vec<u32> = h.keys().copied().collect(); ks.sort_unstable();
        write!(w, "  \"{}\": {{", key).unwrap();
        for (i, k) in ks.iter().enumerate() {
            if i > 0 { write!(w, ", ").unwrap(); }
            write!(w, "\"{}\": {}", k, h[k]).unwrap();
        }
        writeln!(w, "}},").unwrap();
    };
    write_hist(&mut w, "hist_rnd_fifo", &hist_rnd_fifo);
    write_hist(&mut w, "hist_rnd_se", &hist_rnd_se);
    write_hist(&mut w, "hist_evo_fifo", &hist_evo_fifo);
    write_hist(&mut w, "hist_evo_se", &hist_evo_se);

    write!(w, "  \"per_sched_summary\": {{").unwrap();
    for (idx, sc) in ["fifo", "se_fifo", "se_cbv", "se_dpn"].iter().enumerate() {
        if idx > 0 { write!(w, ", ").unwrap(); }
        write!(w, "\"{}\": {{\"max_STR\": {}, \"max_pn_STR\": {}, \"max_1Q\": {}, \"max_W\": {}, \"str_ge3_count\": {}}}",
            sc,
            sched_max_str.get(*sc).copied().unwrap_or(0),
            sched_max_pn_str.get(*sc).copied().unwrap_or(0),
            sched_max_1q.get(*sc).copied().unwrap_or(0),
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
    write_arr(&mut w, "av1_delayed_and_blockedg", &av1_rows, true);
    write_arr(&mut w, "av2_liftband2_assault", &av2_rows, true);
    write_arr(&mut w, "av3_y_omega_nb_openbox", &av3_rows, true);
    let bf_rows: Vec<RunMetrics> = beam_fifo.into_iter().take(20).map(|x| x.2).collect();
    let bs_rows: Vec<RunMetrics> = beam_se.into_iter().take(20).map(|x| x.2).collect();
    write_arr(&mut w, "av4b_evo_fifo_top20", &bf_rows, true);
    write_arr(&mut w, "av4c_evo_se_top20", &bs_rows, true);
    write_arr(&mut w, "top_champions_cross_sched", &top_champs, false);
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
        let m = run_term("verify", "verify", &tm, QMode::from_u8(qm), sched, ms, 2_000_000, false);
        println!("{}", metrics_to_json(&m));
    } else {
        let out_path = if args.len() >= 3 && args[1] == "--out" { args[2].clone() } else { "rust_battery_a.json".into() };
        run_battery_a(&out_path);
    }
}
