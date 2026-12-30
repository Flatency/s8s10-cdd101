//! Sprint 69 — Track 69G2 (`Highway #6 BandSLP + Exact Free-Group Cancellation Adversarial Siege`)
//! Zero-Dependency Safe Rust (`-C opt-level=3`) Highway #6 Engine & `>= 3,500`-Candidate Evolutionary Siege!
//!
//! Strictly isolated to:
//!   `sprint_69/11_highway6_bandslp_adversarial_siege_to_find_breaker_or_boss1/`
//!
//! Implements:
//!   1. Exact `OpNet` (bit-identical to `s8s10-cdd101/prototypes/pspace_beta/BetaGeneral/colors.py`)
//!      with `FIFO`, `LIFO`, `Outermost`, `se_dpn` schedules & FNV-1a PN-trace hash!
//!   2. Exact AVL-balanced `FgStore` (`ExactFGBandStore` over `{±X, ±lift(u)}`) with:
//!      - `O(log N)` free-group cancellation via top-down `lcp`,
//!      - Exact associative `z_aff = (a, p)`, `top_aff = (d, r0)`, `cost_node`, `canon_fgl` on EVERY node!
//!   3. Exact Highway #6 `BandSLP` solver (`BandNode`, `BandForm(R_L, C, R_R)` with all 5 composition rules,
//!      `ConjPow` tower unwinding, `_eval_fg_rope`, `_eval_band_unit_shifted` + `_traverse_band_nt`,
//!      plus exact `FusedDetLCRangeTable` fallback with PR #9 §4 conservation check!).
//!   4. Evolutionary + Random Search across `>= 3,500` unique closed-UTLC candidates (10 adversarial
//!      attack families + 500 random adversarial-atom ASTs across `fifo`, `lifo`, `outer`, `se_dpn`)
//!      optimizing `(W_h6, ops_h6 / u, max_1q_ops, canon_fgl)`!
//!
//! Compile: `rustc -C opt-level=3 highway6_evo_siege.rs -o highway6_evo_siege.exe`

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
fn term_to_py_json(t: &Term, out: &mut String) {
    match t {
        Term::Var(k) => out.push_str(&k.to_string()),
        Term::Lam(b) => { out.push('['); term_to_py_json(b, out); out.push(']'); }
        Term::App(f, a) => { out.push('['); term_to_py_json(f, out); out.push(','); term_to_py_json(a, out); out.push(']'); }
    }
}
fn term_to_py_string(t: &Term) -> String { let mut s = String::new(); term_to_py_json(t, &mut s); s }

// Core combinators
fn comb_i() -> Term { lam(Term::Var(0)) }
fn comb_d() -> Term { lam(app(Term::Var(0), Term::Var(0))) }
fn comb_k() -> Term { lams(2, Term::Var(1)) }
fn comb_c2() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), Term::Var(0)))) }
fn comb_c3() -> Term { lams(2, app(Term::Var(1), app(Term::Var(1), app(Term::Var(1), Term::Var(0))))) }
fn comb_l_op() -> Term { lams(2, app(Term::Var(1), Term::Var(0))) }
fn comb_fc() -> Term { lam(app(lam(app(Term::Var(0), comb_i())), lam(Term::Var(1)))) }
fn comb_exp() -> Term { lam(app(app(comb_k(), Term::Var(0)), comb_i())) }
fn comb_ut_s509() -> Term { app(comb_c2(), lams(2, app(Term::Var(1), app(comb_d(), lam(Term::Var(1)))))) }
fn comb_bump_bf1() -> Term { lam(app(lift_db(&comb_exp(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), Term::Var(0)))) }
fn comb_bump_bf2() -> Term { lam(app(lift_db(&comb_fc(), 1), app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), Term::Var(0)))) }
fn comb_bump_bf1_inv() -> Term { lam(app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_exp(), 1)), app(lift_db(&comb_fc(), 1), Term::Var(0)))) }
fn church_n(n: u32) -> Term { let mut c = Term::Var(0); for _ in 0..n { c = app(Term::Var(1), c); } lams(2, c) }
fn k_ret(s: u32, e: &Term) -> Term { let mut t = e.clone(); for _ in 0..s { t = app(lam(lift_db(&t, 1)), comb_i()); } t }
fn make_liftband2_inline(targ: &Term) -> Term { app(app(comb_exp(), app(app(comb_l_op(), comb_fc()), comb_k())), k_ret(2, targ)) }

/// Straddling R>=2 seed: `λx. E^n (bump (FC^n x))` (`n = 0` -> unmodified bump; `n >= 2` -> straddles slot 0 & slot 1+!)
fn make_strad_bump(base: &Term, n_conj: u32) -> Term {
    if n_conj == 0 { return base.clone(); }
    let mut c = Term::Var(0);
    for _ in 0..n_conj { c = app(lift_db(&comb_fc(), 1), c); }
    c = app(lift_db(base, 1), c);
    for _ in 0..n_conj { c = app(lift_db(&comb_exp(), 1), c); }
    lam(c)
}

fn select_bump(kind: u8, n_conj: u32) -> Term {
    let base = match kind % 5 {
        0 => comb_bump_bf1(),
        1 => comb_bump_bf2(),
        2 => comb_bump_bf1_inv(),
        3 => lam(app(lift_db(&comb_bump_bf1(), 1), app(lift_db(&comb_bump_bf2(), 1), Term::Var(0)))),
        _ => lam(app(app(lift_db(&make_liftband2_inline(&comb_bump_bf1()), 1), lift_db(&comb_i(), 1)), Term::Var(0))),
    };
    make_strad_bump(&base, n_conj)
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

// =============================================================================

// =============================================================================
// 2. 10 PHASE-2 ADVERSARIAL HYBRID-H7 ATTACK FAMILIES (NON-FREE-END OVERLAP & ASYMMETRIC CLAMP!)
// =============================================================================

fn comb_bump_bf2_inv() -> Term {
    lam(app(app(lift_db(&comb_l_op(), 1), lift_db(&comb_fc(), 1)), app(lift_db(&comb_exp(), 1), Term::Var(0))))
}
fn comb_bump_fc() -> Term {
    // BUMP_FC = λx. FC (E (L_OP FC x))? Actually exact b61b.BUMP_FC = λx. E (FC x) or L_OP(FC)
    lam(app(lift_db(&comb_fc(), 1), app(lift_db(&comb_exp(), 1), Term::Var(0))))
}
fn comb_l_of(b: &Term) -> Term {
    lam(app(app(lift_db(&comb_l_op(), 1), lift_db(b, 1)), Term::Var(0)))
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

/// Fam 0: Exact 68G1/69B1 TinyChurch (`C2^p` LN/PA non-free-end bypass!) + Overlapping / Bouncing / S1Grow / BFLW!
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
        let fs = if (s_mode & 1) == 0 {
            apps(lb.var("C4", 2), &[lb.var("C4", 2), f0])
        } else {
            apps(lb.var("C4", 2), &[lb.var("C2", 2), f0])
        };
        let d2 = lift_db(&comb_d(), d_now + 2);
        let d3 = lift_db(&comb_d(), d_now + 3);
        let cont = lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0))))));
        app(pk, cont)
    } else {
        // Triple (S, B, A): mode 2 = fixed S=L_OP (s1_tm), mode 3 = linear S_next = L_OP ∘ S (s1_grow)!
        let s_next = if mode == 2 {
            Term::Var(3)
        } else {
            lam(app(lift_db(&comb_l_op(), d_now + 5), app(Term::Var(4), Term::Var(0))))
        };
        let b_next = lam(app(Term::Var(3), app(app(Term::Var(4), Term::Var(2)), Term::Var(0))));
        let a_next = lam(app(Term::Var(2), app(app(Term::Var(4), Term::Var(3)), Term::Var(0))));
        let sp = lam(app(Term::Var(0), lams(4, apps(Term::Var(0), &[s_next, b_next, a_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&comb_l_op(), d_now + 1), lift_db(&g0, d_now + 1), lift_db(&g1, d_now + 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let f0 = if mode == 2 {
            lam(app(Term::Var(2), app(lb.var("E", 4), Term::Var(0))))
        } else {
            lam(app(Term::Var(2), app(lb.var("E", 4), app(lb.var("E", 4), Term::Var(0)))))
        };
        let fs = if (s_mode & 1) == 0 {
            apps(lb.var("C4", 3), &[lb.var("C4", 3), f0])
        } else {
            apps(lb.var("C4", 3), &[lb.var("C2", 3), f0])
        };
        let d3 = lift_db(&comb_d(), d_now + 3);
        let d4 = lift_db(&comb_d(), d_now + 4);
        let cont = lams(3, app(d3, lam(app(d4, app(lift_db(&fs, 1), Term::Var(0))))));
        app(pk, cont)
    };
    lb.finish(body)
}

/// Fam 1: OpenBox2Lam_v1 / v3 / OpenBox_mLam with Overlap / Strad / Bouncing (attacks Outermost asymmetric clamp & se_dpn!)
fn fam1_openbox_v1_v3(k: u32, s: u32, var: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op());
    lb.push_closed("E", &comb_exp()); lb.push_closed("FC", &comb_fc()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    if var % 3 == 0 {
        // Classic OpenBox2Lam_v1 (2-lambda: H0 = λf.λx. B0 (f x) or f (B0 x))!
        let h0 = if (gkind & 1) == 0 {
            lams(2, app(lb.var("B0", 2), app(Term::Var(1), Term::Var(0))))
        } else {
            lams(2, app(Term::Var(1), app(lb.var("B0", 2), Term::Var(0))))
        };
        lb.push("H0", h0);
        let s0 = app(lb.var("C2", 0), lb.var("L", 0));
        lb.push("S0", s0);
        for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 2);
            let sp = lb.var(&format!("S{}", i - 1), 2);
            let hi = lams(2, app(app(hp.clone(), app(sp, app(hp, Term::Var(1)))), Term::Var(0)));
            lb.push(&format!("H{}", i), hi);
        }
        let hk = lb.var(&format!("H{}", k), 1);
        let i1 = lift_db(&comb_i(), lb.depth() + 1);
        let f0 = lam(apps(hk, &[i1, app(lb.var("E", 1), Term::Var(0))]));
        lb.push("F0", f0);
    } else if var % 3 == 1 {
        // 3-lambda OpenBox2Lam_v3 with alternating H_i, G_i!
        let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0)))));
        let g0_h = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("A0", 3), Term::Var(0)))));
        lb.push("H0", h0); lb.push("G0", g0_h);
        let s0 = app(lb.var("C2", 0), lb.var("L", 0));
        lb.push("S0", s0);
        for i in 1..k { let si = app(lb.var("C2", 0), lb.var(&format!("S{}", i - 1), 0)); lb.push(&format!("S{}", i), si); }
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 3);
            let gp = lb.var(&format!("G{}", i - 1), 3);
            let sp = lb.var(&format!("S{}", i - 1), 3);
            let hi = lams(3, apps(hp.clone(), &[Term::Var(2), app(sp.clone(), apps(gp.clone(), &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
            lb.push(&format!("H{}", i), hi);
            let hp2 = lb.var(&format!("H{}", i - 1), 3);
            let gp2 = lb.var(&format!("G{}", i - 1), 3);
            let sp2 = lb.var(&format!("S{}", i - 1), 3);
            let gi = lams(3, apps(gp2, &[Term::Var(2), app(sp2, apps(hp2, &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
            lb.push(&format!("G{}", i), gi);
        }
        let hk = lb.var(&format!("H{}", k), 1);
        let i1 = lift_db(&comb_i(), lb.depth() + 1);
        let f0 = lam(apps(hk, &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))]));
        lb.push("F0", f0);
    } else {
        // Overlapping zero-shift OpenBox2Lam_v3!
        let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0)))));
        let g0_h = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("A0", 3), Term::Var(0)))));
        lb.push("H0", h0); lb.push("G0", g0_h);
        for i in 1..=k {
            let hp = lb.var(&format!("H{}", i - 1), 3);
            let gp = lb.var(&format!("G{}", i - 1), 3);
            let hi = lams(3, apps(hp.clone(), &[Term::Var(2), apps(gp.clone(), &[Term::Var(2), Term::Var(1)]), Term::Var(0)]));
            lb.push(&format!("H{}", i), hi);
            let hp2 = lb.var(&format!("H{}", i - 1), 3);
            let gp2 = lb.var(&format!("G{}", i - 1), 3);
            let gi = lams(3, apps(gp2, &[Term::Var(2), apps(hp2, &[Term::Var(2), Term::Var(1)]), Term::Var(0)]));
            lb.push(&format!("G{}", i), gi);
        }
        let hk = lb.var(&format!("H{}", k), 1);
        let i1 = lift_db(&comb_i(), lb.depth() + 1);
        let f0 = lam(apps(hk, &[i1.clone(), i1, app(lb.var("E", 1), Term::Var(0))]));
        lb.push("F0", f0);
    }
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Fam 2: LiftBand2_BlockedG (69B1 FIFO+Mode2 bypass) + Overlap / Strad / BFLW!
fn fam2_lb2_blockedg_overlap(k: u32, s: u32, mode: u8, n_conj: u32, trig: u8) -> Term {
    let lb_c2 = lam(apps(lift_db(&make_liftband2_inline(&comb_c2()), 1), &[lift_db(&comb_i(), 1), lift_db(&comb_i(), 1), Term::Var(0)]));
    let blk = comb_blocked_g_bump();
    let s1 = make_strad_bump(&lam(app(lift_db(&lb_c2, 1), app(app(lift_db(&blk, 1), lift_db(&comb_i(), 1)), Term::Var(0)))), n_conj);
    let s2 = make_strad_bump(&lam(app(lift_db(&lb_c2, 1), app(app(lift_db(&comb_l_op(), 1), lam(app(app(lift_db(&blk, 2), lift_db(&comb_i(), 2)), Term::Var(0)))), Term::Var(0)))), n_conj);
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2()); lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    lb.push_closed("B0", &s1); lb.push_closed("A0", &s2);
    for i in 1..=k {
        let bp = lb.var(&format!("B{}", i - 1), 1);
        let ap = lb.var(&format!("A{}", i - 1), 1);
        let lp = lb.var("L", 1);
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
    let f0 = lam(app(lb.var(&format!("B{}", k), 1), app(lb.var("E", 1), Term::Var(0))));
    lb.push("F0", f0);
    for j in 1..=s { let fj = app(lb.var("C2", 0), lb.var(&format!("F{}", j - 1), 0)); lb.push(&format!("F{}", j), fj); }
    let body = apply_trigger(&lb, &format!("F{}", s), trig);
    lb.finish(body)
}

/// Fam 3: ChurchPowerBarrier (`C4 C4`) wrapping OpenBox / Strad / Overlap / Bouncing!
fn fam3_cpb_attack(k: u32, aux1: u8, n_conj: u32, gkind: u8, trig: u8) -> Term {
    let mut lb = LetBuilder::new();
    lb.push_closed("C2", &comb_c2());
    let c4 = app(lb.var("C2", 0), lb.var("C2", 0));
    lb.push("C4", c4);
    lb.push_closed("L", &comb_l_op()); lb.push_closed("E", &comb_exp()); lb.push_closed("D", &comb_d());
    let (g0, g1) = select_gen_pair(gkind, n_conj);
    lb.push_closed("B0", &g0); lb.push_closed("A0", &g1);
    if (aux1 & 1) == 0 {
        let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0)))));
        lb.push("H0", h0);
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

/// Fam 4: Strad2/3 + Overlap + C3^s / C2^s (upgraded 69G2 Evo #1!)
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

/// Fam 5: BFLW Iterated Non-Commuting Commutators & Bouncing F-Generators!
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

/// Fam 6: TinyChurchMixed(C2^p) triple with doubling S + Strad / Bouncing / BUMP_FC!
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

/// Fam 7: Non-Periodic Mixed-Dir Outer Orbits (E vs FC bouncing!) + Strad / Overlap!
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

/// Fam 8: TinyChurch(OpenBox2Lam_v1/v3) Hybrid (`C2^p` LN/PA bypass + OpenBox!)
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
        // 2-lambda OpenBox2Lam_v1 inside TinyChurch!
        let h0 = lams(2, app(lb.var("B0", 2), app(Term::Var(1), Term::Var(0))));
        let h_next = lams(2, app(app(Term::Var(3), app(Term::Var(4), app(Term::Var(3), Term::Var(1)))), Term::Var(0)));
        let sp = lam(app(Term::Var(0), lams(3, apps(Term::Var(0), &[app(lb.var("C2", 4), Term::Var(2)), h_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&h0, 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let f0 = lam(apps(Term::Var(1), &[lift_db(&comb_i(), d_now + 3), app(lb.var("E", 3), Term::Var(0))]));
        let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 2), &[lb.var("C4", 2), f0]) } else { apps(lb.var("C4", 2), &[lb.var("C2", 2), f0]) };
        let d2 = lift_db(&comb_d(), d_now + 2); let d3 = lift_db(&comb_d(), d_now + 3);
        let cont = lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0))))));
        app(pk, cont)
    } else {
        // 3-lambda OpenBox2Lam_v3 inside TinyChurch!
        let h0 = lams(3, app(Term::Var(2), app(Term::Var(1), app(lb.var("B0", 3), Term::Var(0)))));
        let h_next = lams(3, apps(Term::Var(4), &[Term::Var(2), app(Term::Var(5), apps(Term::Var(4), &[Term::Var(2), Term::Var(1)])), Term::Var(0)]));
        let sp = lam(app(Term::Var(0), lams(3, apps(Term::Var(0), &[app(lb.var("C2", 4), Term::Var(2)), h_next]))));
        let p0 = lam(apps(Term::Var(0), &[lift_db(&s0, 1), lift_db(&h0, 1)]));
        let pk = app(iter_c2_pow(lb.var("C2", 0), lb.var("C4", 0), k_p, sp), p0);
        let i3 = lift_db(&comb_i(), d_now + 3);
        let f0 = lam(apps(Term::Var(1), &[i3.clone(), i3, app(lb.var("E", 3), Term::Var(0))]));
        let fs = if (s_mode & 1) == 0 { apps(lb.var("C4", 2), &[lb.var("C4", 2), f0]) } else { apps(lb.var("C4", 2), &[lb.var("C2", 2), f0]) };
        let d2 = lift_db(&comb_d(), d_now + 2); let d3 = lift_db(&comb_d(), d_now + 3);
        let cont = lams(2, app(d2, lam(app(d3, app(lift_db(&fs, 1), Term::Var(0))))));
        app(pk, cont)
    };
    lb.finish(body)
}

/// Fam 9: SUBSET-SUM Duplicate/Irregular Weights + Overlap / Strad!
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

// =============================================================================
// 3. EXACT BITSTORE + AVL FREE-GROUP STORE (`ExactFGBandStore`) + HIGHWAY #6 ENGINE
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct RopeNode {
    is_run: bool, bit: u8, left: u32, right: u32, len: u64,
    first_sym: u8, first_cnt: u64, last_sym: u8, last_cnt: u64, height: u16,
}
struct BitStore { nodes: Vec<RopeNode>, run_intern: HashMap<(u8, u64), u32>, cat_intern: HashMap<(u32, u32), u32> }
impl BitStore {
    fn new() -> Self {
        let empty = RopeNode { is_run: true, bit: 2, left: 0, right: 0, len: 0, first_sym: 2, first_cnt: 0, last_sym: 2, last_cnt: 0, height: 0 };
        BitStore { nodes: vec![empty], run_intern: HashMap::with_capacity(256), cat_intern: HashMap::with_capacity(1024) }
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
    fn lcp(&self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 { return 0; }
        if u == v { return self.nodes[u as usize].len; }
        let mut s1 = Vec::with_capacity(64); let mut s2 = Vec::with_capacity(64);
        s1.push((u, 0u64)); s2.push((v, 0u64));
        let mut matched = 0u64;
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
    #[inline] fn eq_rope(&self, u: u32, v: u32) -> bool { u == v || (self.nodes[u as usize].len == self.nodes[v as usize].len && self.lcp(u, v) == self.nodes[u as usize].len) }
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

// --- AVL-Balanced Free-Group Canonical Store (`ExactFGBandStore`) ---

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

#[derive(Clone, Copy, Debug)]
struct FgNode {
    is_run: bool, sym: i32, left: u32, right: u32, len: u64,
    first_sym: i32, first_cnt: u64, height: u16,
    z_aff: (i64, i64), top_aff: (i64, i64), cost: u32,
}

struct FgStore {
    nodes: Vec<FgNode>,
    run_intern: HashMap<(i32, u64), u32>,
    cat_intern: HashMap<(u32, u32), u32>,
    sym_z: HashMap<i32, (i64, i64)>,
    sym_top: HashMap<i32, (i64, i64)>,
    sym_cost: HashMap<i32, u32>,
    lift_atoms: HashMap<u32, i32>,
    sym_to_lift: HashMap<i32, u32>,
    sym_to_lift_inv: HashMap<i32, u32>,
    sym_to_lift_wid: HashMap<i32, i32>,
    next_sym: i32,
    memo: HashMap<i32, (u32, u32)>,
}

impl FgStore {
    fn new() -> Self {
        let empty = FgNode { is_run: true, sym: 0, left: 0, right: 0, len: 0, first_sym: 0, first_cnt: 0, height: 0, z_aff: (0, 0), top_aff: (0, 0), cost: 0 };
        let mut sym_z = HashMap::new(); sym_z.insert(1, (-1, 1)); sym_z.insert(-1, (1, 0));
        let mut sym_top = HashMap::new(); sym_top.insert(1, (-1, 2)); sym_top.insert(-1, (1, 1));
        let mut sym_cost = HashMap::new(); sym_cost.insert(1, 1); sym_cost.insert(-1, 1);
        let mut memo = HashMap::with_capacity(512); memo.insert(0, (0, 0));
        FgStore {
            nodes: vec![empty], run_intern: HashMap::with_capacity(256), cat_intern: HashMap::with_capacity(1024),
            sym_z, sym_top, sym_cost, lift_atoms: HashMap::new(), sym_to_lift: HashMap::new(),
            sym_to_lift_inv: HashMap::new(), sym_to_lift_wid: HashMap::new(), next_sym: 2, memo,
        }
    }
    #[inline] fn len(&self, u: u32) -> u64 { self.nodes[u as usize].len }
    #[inline] fn z(&self, u: u32) -> (i64, i64) { self.nodes[u as usize].z_aff }
    #[inline] fn top(&self, u: u32) -> (i64, i64) { self.nodes[u as usize].top_aff }
    #[inline] fn cost(&self, u: u32) -> u32 { self.nodes[u as usize].cost }

    fn mk_run(&mut self, sym: i32, cnt: u64) -> u32 {
        if cnt == 0 { return 0; }
        if let Some(&id) = self.run_intern.get(&(sym, cnt)) { return id; }
        let z_aff = z_pow(self.sym_z[&sym], cnt);
        let top_aff = top_pow(self.sym_top[&sym], cnt);
        let cost = if sym.abs() == 1 { 1 } else { (self.sym_cost[&sym] as u64).saturating_mul(cnt).min(1000) as u32 };
        let id = self.nodes.len() as u32;
        self.nodes.push(FgNode { is_run: true, sym, left: 0, right: 0, len: cnt, first_sym: sym, first_cnt: cnt, height: 1, z_aff, top_aff, cost });
        self.run_intern.insert((sym, cnt), id); id
    }
    fn mk_cat_raw(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; } if b == 0 { return a; }
        if let Some(&id) = self.cat_intern.get(&(a, b)) { return id; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.sym == nb.sym { return self.mk_run(na.sym, na.len.saturating_add(nb.len)); }
        let len = na.len.saturating_add(nb.len);
        let first_sym = na.first_sym;
        let first_cnt = if na.first_cnt == na.len && nb.first_sym == na.first_sym { na.first_cnt.saturating_add(nb.first_cnt) } else { na.first_cnt };
        let height = 1 + na.height.max(nb.height);
        let z_aff = z_comp(na.z_aff, nb.z_aff);
        let top_aff = top_comp(na.top_aff, nb.top_aff);
        let cost = na.cost.saturating_add(nb.cost).min(1000);
        let id = self.nodes.len() as u32;
        self.nodes.push(FgNode { is_run: false, sym: 0, left: a, right: b, len, first_sym, first_cnt, height, z_aff, top_aff, cost });
        self.cat_intern.insert((a, b), id); id
    }
    fn concat(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 { return b; } if b == 0 { return a; }
        let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
        if na.is_run && nb.is_run && na.sym == nb.sym { return self.mk_run(na.sym, na.len.saturating_add(nb.len)); }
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
        if nu.is_run { return self.mk_run(nu.sym, k); }
        let llen = self.nodes[nu.left as usize].len;
        if k <= llen { self.prefix(nu.left, k) } else { let r = self.prefix(nu.right, k - llen); self.concat(nu.left, r) }
    }
    fn suffix(&mut self, u: u32, k: u64) -> u32 {
        if k == 0 { return u; } if u == 0 { return 0; }
        let nu = self.nodes[u as usize];
        if k >= nu.len { return 0; }
        if nu.is_run { return self.mk_run(nu.sym, nu.len - k); }
        let llen = self.nodes[nu.left as usize].len;
        if k < llen { let l = self.suffix(nu.left, k); self.concat(l, nu.right) } else { self.suffix(nu.right, k - llen) }
    }
    fn lcp(&self, u: u32, v: u32) -> u64 {
        if u == 0 || v == 0 { return 0; }
        if u == v { return self.nodes[u as usize].len; }
        let mut s1 = Vec::with_capacity(64); let mut s2 = Vec::with_capacity(64);
        s1.push((u, 0u64)); s2.push((v, 0u64));
        let mut matched = 0u64;
        while let (Some((a, oa)), Some((b, ob))) = (s1.pop(), s2.pop()) {
            let na = self.nodes[a as usize]; let nb = self.nodes[b as usize];
            let rem_a = na.len - oa; let rem_b = nb.len - ob;
            if rem_a == 0 { s2.push((b, ob)); continue; }
            if rem_b == 0 { s1.push((a, oa)); continue; }
            if a == b && oa == ob { matched += rem_a; continue; }
            if na.is_run && nb.is_run {
                if na.sym != nb.sym { break; }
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
            ns
        };
        (self.mk_run(s, 1), self.mk_run(-s, 1))
    }
    fn canon(&mut self, words: &[Wire], wid: i32) -> (u32, u32) {
        if let Some(&r) = self.memo.get(&wid) { return r; }
        if wid < 0 { let c = self.canon(words, -wid); let r = self.fg_inv(c); self.memo.insert(wid, r); return r; }
        let r = match words[wid as usize] {
            Wire::Id => (0, 0),
            Wire::X => (self.mk_run(1, 1), self.mk_run(-1, 1)),
            Wire::Raise0(m) => if m == 0 { (0, 0) } else { (self.mk_run(-1, m as u64), self.mk_run(1, m as u64)) },
            Wire::Lift(u) => { let cu = self.canon(words, u); self.fg_lift(cu, u) }
            Wire::Cat(u, v) => { let cu = self.canon(words, u); let cv = self.canon(words, v); self.fg_concat(cu, cv) }
        };
        self.memo.insert(wid, r); r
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
    let lcp = st.lcp(p2, q1); let lp2 = st.len(p2); let lq1 = st.len(q1);
    if lcp == lq1 { let rem = st.suffix(p2, lq1); let out_p = st.concat(q2, rem); normalize_piece(st, FusedPiece::Cell { s1, p1, s2: s3, p2: out_p }) }
    else if lcp == lp2 { let need = st.suffix(q1, lp2); let in_p = st.concat(p1, need); normalize_piece(st, FusedPiece::Cell { s1, p1: in_p, s2: s3, p2: q2 }) }
    else { panic!("Incompatible fused piece comp: pu={:?} pv={:?} lp2={} lq1={} lcp={}", pu, pv, lp2, lq1, lcp); }
}
fn piece_eq(st: &BitStore, a: FusedPiece, b: FusedPiece) -> bool {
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

#[derive(Clone, Copy, Debug)]
enum Wire { Id, X, Raise0(u32), Lift(i32), Cat(i32, i32) }

// =============================================================================
// 3B. HYBRID H7 ENGINE (Seam-Crossing Conj + m-ary ConjPow + Cell FixedGermJump
//     + Memoized Localized Non-Disjoint BandEval + ConjPow-Preserving HighRayClamp!)
// =============================================================================

#[derive(Clone, Debug)]
enum BandKind { Base(i32), Lift(i64, usize), Conj((u32, u32), usize), Comp(Vec<(i64, usize)>) }
#[derive(Clone, Debug)]
struct BandNode {
    kind: BandKind, s_lo: i64, r_hi: i64, z_lo: i64, z_hi: i64, disjoint: bool,
}
impl BandNode {
    #[inline] fn is_unit(&self) -> bool { self.s_lo == 0 && self.r_hi == 1 }
}
#[derive(Clone, Copy, Debug)]
struct BandForm { rl: (u32, u32), c: Option<usize>, rr: (u32, u32) }

#[derive(Clone, Debug)]
struct ConjPowDesc { base_g: i32, power: u64, l_facs: Vec<i32>, r_facs: Vec<i32> }

struct H7Engine {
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
    band_intern_base: HashMap<u32, usize>,
    band_intern_lift: HashMap<(i64, usize), usize>,
    band_intern_conj: HashMap<(u32, usize), usize>,
    band_intern_comp: HashMap<Vec<(i64, usize)>, usize>,
    band_inv_memo: HashMap<usize, usize>,
    bf_memo: HashMap<i32, Option<BandForm>>,
    bf_analyzing: HashSet<i32>,
    trav_cache: HashMap<(usize, i64, i64, i64), Vec<(u64, i64, i64, FusedPiece)>>,
    in_analysis: bool,
    in_cert: bool,
    total_calls: u64,
    ops_h7: u64,
    cert_ops: u64,
    max_1q_ops: u64,
    band_route_hits: u64,
    band_trav_hits: u64,
    band_memo_hits: u64,
    conj_nodes_built: u64,
    mpow_hits: u64,
    cell_germ_jumps: u64,
    max_canon_fgl: u64,
    op_cap: u64,
    aborted: bool,
}

impl H7Engine {
    fn new(op_cap: u64) -> Self {
        H7Engine {
            st: BitStore::new(), fg: FgStore::new(),
            cache: HashMap::with_capacity(256), fg_cache: HashMap::with_capacity(128),
            band_eval_cache: HashMap::with_capacity(64),
            z_memo: HashMap::with_capacity(512), t_memo: HashMap::with_capacity(512),
            pow_memo: HashMap::new(), unit_supp_memo: HashMap::new(),
            band_nodes: Vec::new(), band_intern_base: HashMap::new(), band_intern_lift: HashMap::new(),
            band_intern_conj: HashMap::new(), band_intern_comp: HashMap::new(), band_inv_memo: HashMap::new(),
            bf_memo: HashMap::new(), bf_analyzing: HashSet::new(), trav_cache: HashMap::new(),
            in_analysis: false, in_cert: false,
            total_calls: 0, ops_h7: 0, cert_ops: 0, max_1q_ops: 0,
            band_route_hits: 0, band_trav_hits: 0, band_memo_hits: 0,
            conj_nodes_built: 0, mpow_hits: 0, cell_germ_jumps: 0,
            max_canon_fgl: 0, op_cap, aborted: false,
        }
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
        let r = if k < 0 { let (a, p) = self.z_aff(words, -k); (-a, p + a) } else {
            match words[k as usize] {
                Wire::Id | Wire::Lift(_) => (0, 0), Wire::X => (-1, 1),
                Wire::Raise0(m) => (m as i64, 1 - (m as i64)),
                Wire::Cat(u, v) => { let zu = self.z_aff(words, u); let zv = self.z_aff(words, v); z_comp(zu, zv) }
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
                Wire::Cat(u, v) => { let tu = self.top_aff(words, u); let tv = self.top_aff(words, v); top_comp(tu, tv) }
            }
        };
        self.t_memo.insert(k, r); r
    }
    #[inline] fn is_pure_zray_val(z: (i64, i64)) -> bool { (z.0 <= 0 && z.1 >= 0) || (z.0 >= 0 && z.1 >= -z.0) }
    #[inline] fn is_usable_zray_val(z: (i64, i64)) -> bool { 0i64.max(-z.1).max(z.0) <= 64 }
    #[inline] fn req_z_stay_unit(z: (i64, i64)) -> i64 { 0i64.max(-z.1).max(z.0) }
    fn is_pure_zray(&mut self, words: &[Wire], w: i32) -> bool { Self::is_pure_zray_val(self.z_aff(words, w)) }

    fn insert_cache(&mut self, k: i32, pc: FusedPiece) {
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.cache.remove(&k).unwrap_or_default();
        loop {
            let mut found = None;
            for (idx, &ex) in items.iter().enumerate() {
                if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) { found = Some((idx, m)); break; }
            }
            if let Some((idx, m)) = found { items.remove(idx); cur = m; } else { break; }
        }
        items.push(cur);
        self.cache.insert(k, items);
    }
    fn insert_fg_cache(&mut self, u: u32, pc: FusedPiece) {
        let mut cur = normalize_piece(&self.st, pc);
        let mut items = self.fg_cache.remove(&u).unwrap_or_default();
        loop {
            let mut found = None;
            for (idx, &ex) in items.iter().enumerate() {
                if let Some(m) = try_coalesce_pair(&mut self.st, cur, ex) { found = Some((idx, m)); break; }
            }
            if let Some((idx, m)) = found { items.remove(idx); cur = m; } else { break; }
        }
        items.push(cur);
        self.fg_cache.insert(u, items);
    }
    fn insert_band_eval_cache(&mut self, nid: usize, pc: FusedPiece) {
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

    // --- Exact DetLC Self-Mapping Cell & Ray FixedGermJump ---
    fn try_piece_power_jump(&mut self, pc1: FusedPiece, cur_s: i64, cur_f: u32, rem: u64) -> Option<(u64, FusedPiece, (i64, u32))> {
        if rem < 2 { return None; }
        match pc1 {
            FusedPiece::ZeroRay { min_z, slope_sh: dz } if cur_s == 0 => {
                if dz <= 0 {
                    let pj = FusedPiece::ZeroRay { min_z, slope_sh: dz.saturating_mul(rem as i64) };
                    if let Some(yj) = apply_piece(&mut self.st, pj, 0, cur_f) { return Some((rem, pj, yj)); }
                } else {
                    let zn = self.z_count(cur_f) as u64;
                    if zn >= min_z {
                        let ts = rem.min((zn - min_z) / (dz as u64) + 1);
                        if ts >= 2 {
                            let pj = FusedPiece::ZeroRay { min_z: min_z + (ts - 1) * (dz as u64), slope_sh: dz * (ts as i64) };
                            if let Some(yj) = apply_piece(&mut self.st, pj, 0, cur_f) { return Some((ts, pj, yj)); }
                        }
                    }
                }
                None
            }
            FusedPiece::Ray { r, shift } if cur_s >= r => {
                if shift >= 0 {
                    let pj = FusedPiece::Ray { r, shift: shift.saturating_mul(rem as i64) };
                    return Some((rem, pj, (cur_s.saturating_add(shift.saturating_mul(rem as i64)), cur_f)));
                }
                let m = (-shift) as u64;
                let ts = rem.min(((cur_s - r) as u64) / m + 1);
                if ts >= 2 {
                    let pj = FusedPiece::Ray { r: r + ((ts - 1) * m) as i64, shift: -(ts as i64) * (m as i64) };
                    return Some((ts, pj, (cur_s - (ts * m) as i64, cur_f)));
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
                                let run = self.st.mk_run(sym, d_cnt.saturating_mul(ts));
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

    // --- General m-ary Conjugated Power Unwinding (`C_2, C_3, ..., C_m`) ---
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
        self.pow_memo.insert(g, res.clone());
        res
    }

    // --- BandNode & Seam-Crossing Conj(M, sub) ---
    fn mk_base_band(&mut self, words: &[Wire], gate: i32, z_lo: i64, z_hi: i64) -> usize {
        let cf = self.fg.canon(words, gate).0;
        if let Some(&nid) = self.band_intern_base.get(&cf) { return nid; }
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Base(gate), s_lo: 0, r_hi: 1, z_lo, z_hi, disjoint: true });
        self.band_intern_base.insert(cf, nid); nid
    }
    fn mk_lift_band(&mut self, s: i64, node: usize) -> usize {
        if s == 0 { return node; }
        let (s_tot, sub) = match self.band_nodes[node].kind { BandKind::Lift(ls, sub_id) => (s + ls, sub_id), _ => (s, node) };
        if s_tot == 0 { return sub; }
        if let Some(&nid) = self.band_intern_lift.get(&(s_tot, sub)) { return nid; }
        let s_lo = self.band_nodes[sub].s_lo + s_tot;
        let r_hi = self.band_nodes[sub].r_hi + s_tot;
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Lift(s_tot, sub), s_lo, r_hi, z_lo: 0, z_hi: 0, disjoint: true });
        self.band_intern_lift.insert((s_tot, sub), nid); nid
    }
    fn check_disjoint(&self, flat: &[(i64, usize)]) -> bool {
        if flat.len() <= 1 { return true; }
        if flat.iter().all(|&(_, ch)| self.band_nodes[ch].is_unit()) {
            let mut ivs: Vec<(i64, i64)> = flat.iter().map(|&(c, ch)| (c + self.band_nodes[ch].z_lo, c + self.band_nodes[ch].z_hi)).collect();
            ivs.sort_unstable();
            for i in 0..(ivs.len() - 1) { if ivs[i].1 > ivs[i + 1].0 { return false; } }
            return true;
        }
        false
    }
    fn mk_comp_band(&mut self, raw: Vec<(i64, usize)>) -> usize {
        let mut flat: Vec<(i64, usize)> = Vec::with_capacity(raw.len());
        for (c, ch) in raw {
            if let BandKind::Comp(ref chs) = self.band_nodes[ch].kind {
                if chs.len() == 1 { let (c2, sub) = chs[0]; flat.push((c + c2, sub)); continue; }
            }
            flat.push((c, ch));
        }
        if flat.len() == 1 && flat[0].0 == 0 { return flat[0].1; }
        if let Some(&nid) = self.band_intern_comp.get(&flat) { return nid; }
        let s_lo = flat.iter().map(|&(_, ch)| self.band_nodes[ch].s_lo).min().unwrap();
        let r_hi = flat.iter().map(|&(_, ch)| self.band_nodes[ch].r_hi).max().unwrap();
        let (z_lo, z_hi) = if s_lo == 0 && r_hi == 1 {
            (flat.iter().map(|&(c, ch)| c + self.band_nodes[ch].z_lo).min().unwrap(),
             flat.iter().map(|&(c, ch)| c + self.band_nodes[ch].z_hi).max().unwrap())
        } else { (0, 0) };
        let disjoint = self.check_disjoint(&flat);
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Comp(flat.clone()), s_lo, r_hi, z_lo, z_hi, disjoint });
        self.band_intern_comp.insert(flat, nid); nid
    }
    fn mk_conj_band(&mut self, words: &[Wire], mut m: (u32, u32), mut sub: usize) -> Option<usize> {
        if m.0 == 0 { return Some(sub); }
        while let BandKind::Conj(m0, inner) = self.band_nodes[sub].kind {
            m = self.fg.fg_concat(m, m0);
            sub = inner;
            if m.0 == 0 { return Some(sub); }
        }
        if let Some(&nid) = self.band_intern_conj.get(&(m.0, sub)) { return Some(nid); }
        let bn = self.band_nodes[sub].clone();
        let (pt_lo, pt_hi) = if bn.is_unit() {
            let plo = if bn.z_hi > 0 { self.st.mk_run(0, bn.z_hi as u64) } else { 0 };
            let phi = if bn.z_lo > 0 { self.st.mk_run(0, bn.z_lo as u64) } else { 0 };
            ((0i64, plo), (0i64, phi))
        } else if bn.s_lo >= 1 {
            ((bn.s_lo - 1, 0u32), (bn.r_hi - 1, 0u32))
        } else { return None; };
        let prev = self.in_analysis; self.in_analysis = false;
        let (_, y_lo) = self.eval_fg_rope(words, m.1, pt_lo.0, pt_lo.1);
        let (_, y_hi) = self.eval_fg_rope(words, m.1, pt_hi.0, pt_hi.1);
        self.in_analysis = prev;
        if self.aborted { return None; }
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
        } else { return None; };
        let nid = self.band_nodes.len();
        self.band_nodes.push(BandNode { kind: BandKind::Conj(m, sub), s_lo: s_lo_n, r_hi: r_n, z_lo: z_lo_n, z_hi: z_hi_n, disjoint: bn.disjoint });
        self.band_intern_conj.insert((m.0, sub), nid);
        self.conj_nodes_built += 1;
        Some(nid)
    }
    fn invert_band_node(&mut self, words: &[Wire], nid: usize) -> usize {
        if let Some(&inv) = self.band_inv_memo.get(&nid) { return inv; }
        let bn = self.band_nodes[nid].clone();
        let inv = match bn.kind {
            BandKind::Base(g) => self.mk_base_band(words, -g, bn.z_lo, bn.z_hi),
            BandKind::Lift(s, sub) => { let isub = self.invert_band_node(words, sub); self.mk_lift_band(s, isub) }
            BandKind::Conj(m, sub) => {
                let isub = self.invert_band_node(words, sub);
                if let Some(&id) = self.band_intern_conj.get(&(m.0, isub)) { id } else {
                    let id = self.band_nodes.len();
                    self.band_nodes.push(BandNode { kind: BandKind::Conj(m, isub), s_lo: bn.s_lo, r_hi: bn.r_hi, z_lo: bn.z_lo, z_hi: bn.z_hi, disjoint: bn.disjoint });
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
    fn invert_band_form(&mut self, words: &[Wire], bf: BandForm) -> BandForm {
        BandForm { rl: self.fg.fg_inv(bf.rr), c: bf.c.map(|id| self.invert_band_node(words, id)), rr: self.fg.fg_inv(bf.rl) }
    }
    fn can_push_right_fast(&mut self, m: (u32, u32), c: usize) -> Option<usize> {
        if m.0 == 0 { return Some(c); }
        let bn = &self.band_nodes[c];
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
        }
        None
    }
    fn can_push_left_fast(&mut self, c: usize, m: (u32, u32)) -> Option<usize> {
        if m.0 == 0 { return Some(c); }
        let bn = &self.band_nodes[c];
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
        }
        None
    }
    fn can_push_right_ex(&mut self, words: &[Wire], m: (u32, u32), c: usize, depth: u8) -> Option<usize> {
        if let Some(f) = self.can_push_right_fast(m, c) { return Some(f); }
        if self.in_cert || depth > 2 || m.0 == 0 || self.fg.len(m.0) > 1024 { return None; }
        let bn = self.band_nodes[c].clone();
        if let BandKind::Comp(chs) = bn.kind {
            if chs.len() <= 8 {
                let (a_inv, p_inv) = self.fg.z(m.1);
                let mut nch = Vec::with_capacity(chs.len());
                for (cj, chj) in chs {
                    if self.band_nodes[chj].is_unit() && a_inv <= 0 && (cj + self.band_nodes[chj].z_lo + p_inv) >= 0 {
                        nch.push((cj - a_inv, chj)); continue;
                    }
                    let ch_eff = if cj > 0 {
                        if !self.band_nodes[chj].is_unit() { return None; }
                        let sm = (self.fg.mk_run(-1, cj as u64), self.fg.mk_run(1, cj as u64));
                        self.mk_conj_band(words, sm, chj)?
                    } else { chj };
                    let p = self.can_push_right_ex(words, m, ch_eff, depth + 1)?;
                    nch.push((0, p));
                }
                return Some(self.mk_comp_band(nch));
            }
            return None;
        }
        if self.fg.z(m.1).0 <= 0 || self.fg.top(m.0).0 == 0 {
            return self.mk_conj_band(words, m, c);
        }
        None
    }
    fn can_push_left_ex(&mut self, words: &[Wire], c: usize, m: (u32, u32), depth: u8) -> Option<usize> {
        if let Some(f) = self.can_push_left_fast(c, m) { return Some(f); }
        if self.in_cert || depth > 2 || m.0 == 0 || self.fg.len(m.0) > 1024 { return None; }
        let bn = self.band_nodes[c].clone();
        if let BandKind::Comp(chs) = bn.kind {
            if chs.len() <= 8 {
                let (a_fwd, p_fwd) = self.fg.z(m.0);
                let mut nch = Vec::with_capacity(chs.len());
                for (cj, chj) in chs {
                    if self.band_nodes[chj].is_unit() && a_fwd <= 0 && (cj + self.band_nodes[chj].z_lo + p_fwd) >= 0 {
                        nch.push((cj - a_fwd, chj)); continue;
                    }
                    let ch_eff = if cj > 0 {
                        if !self.band_nodes[chj].is_unit() { return None; }
                        let sm = (self.fg.mk_run(-1, cj as u64), self.fg.mk_run(1, cj as u64));
                        self.mk_conj_band(words, sm, chj)?
                    } else { chj };
                    let p = self.can_push_left_ex(words, ch_eff, m, depth + 1)?;
                    nch.push((0, p));
                }
                return Some(self.mk_comp_band(nch));
            }
            return None;
        }
        if self.fg.z(m.0).0 <= 0 || self.fg.top(m.0).0 == 0 {
            let mi = self.fg.fg_inv(m);
            return self.mk_conj_band(words, mi, c);
        }
        None
    }
    fn normalize_band_form(&mut self, bf: BandForm) -> BandForm {
        let Some(c) = bf.c else {
            return if bf.rr.0 == 0 { bf } else { BandForm { rl: self.fg.fg_concat(bf.rl, bf.rr), c: None, rr: (0, 0) } };
        };
        if bf.rl.0 != 0 { if let Some(c2) = self.can_push_right_fast(bf.rl, c) { return BandForm { rl: (0, 0), c: Some(c2), rr: self.fg.fg_concat(bf.rl, bf.rr) }; } }
        if bf.rr.0 != 0 { if let Some(c1) = self.can_push_left_fast(c, bf.rr) { return BandForm { rl: self.fg.fg_concat(bf.rl, bf.rr), c: Some(c1), rr: (0, 0) }; } }
        bf
    }
    fn compose_band_forms(&mut self, words: &[Wire], b1: BandForm, b2: BandForm) -> Option<BandForm> {
        let Some(c1) = b1.c else {
            let t = self.fg.fg_concat(b1.rl, b1.rr); let rl = self.fg.fg_concat(t, b2.rl);
            return Some(self.normalize_band_form(BandForm { rl, c: b2.c, rr: b2.rr }));
        };
        let Some(c2) = b2.c else {
            let t = self.fg.fg_concat(b2.rl, b2.rr); let rr = self.fg.fg_concat(b1.rr, t);
            return Some(self.normalize_band_form(BandForm { rl: b1.rl, c: Some(c1), rr }));
        };
        let m = self.fg.fg_concat(b1.rr, b2.rl);
        if m.0 == 0 {
            let cc = self.mk_comp_band(vec![(0, c1), (0, c2)]);
            return Some(self.normalize_band_form(BandForm { rl: b1.rl, c: Some(cc), rr: b2.rr }));
        }
        if let Some(c2p) = self.can_push_right_fast(m, c2) {
            let cc = self.mk_comp_band(vec![(0, c1), (0, c2p)]);
            let rr = self.fg.fg_concat(m, b2.rr);
            return Some(self.normalize_band_form(BandForm { rl: b1.rl, c: Some(cc), rr }));
        }
        if let Some(c1p) = self.can_push_left_fast(c1, m) {
            let cc = self.mk_comp_band(vec![(0, c1p), (0, c2)]);
            let rl = self.fg.fg_concat(b1.rl, m);
            return Some(self.normalize_band_form(BandForm { rl, c: Some(cc), rr: b2.rr }));
        }
        let c_lcp = self.fg.lcp(b1.rr.1, b2.rl.0);
        let la = self.fg.len(b1.rr.0); let lb = self.fg.len(b2.rl.0);
        let m1 = if c_lcp < la { (self.fg.prefix(b1.rr.0, la - c_lcp), self.fg.suffix(b1.rr.1, c_lcp)) } else { (0, 0) };
        let m2 = if c_lcp < lb { (self.fg.suffix(b2.rl.0, c_lcp), self.fg.prefix(b2.rl.1, lb - c_lcp)) } else { (0, 0) };
        if let (Some(c1s), Some(c2s)) = (self.can_push_left_fast(c1, m1), self.can_push_right_fast(m2, c2)) {
            let cc = self.mk_comp_band(vec![(0, c1s), (0, c2s)]);
            let rl = self.fg.fg_concat(b1.rl, m1); let rr = self.fg.fg_concat(m2, b2.rr);
            return Some(self.normalize_band_form(BandForm { rl, c: Some(cc), rr }));
        }
        let len_m = self.fg.len(m.0);
        let k1 = self.fg.lcp(b1.rl.1, m.0); let k2 = self.fg.lcp(m.1, b2.rr.0);
        if k1 > 0 && k2 > 0 && k1 + k2 == len_m {
            let p1 = (self.fg.prefix(m.0, k1), self.fg.suffix(m.1, len_m - k1));
            let p2 = (self.fg.suffix(m.0, k1), self.fg.prefix(m.1, k2));
            if let (Some(c1b), Some(c2b)) = (self.can_push_left_fast(c1, p1), self.can_push_right_fast(p2, c2)) {
                let cc = self.mk_comp_band(vec![(0, c1b), (0, c2b)]);
                let rl = self.fg.fg_concat(b1.rl, p1); let rr = self.fg.fg_concat(p2, b2.rr);
                return Some(self.normalize_band_form(BandForm { rl, c: Some(cc), rr }));
            }
        }
        // Highway #7 Rule 6: Seam-crossing Conj push!
        let a_inv = self.fg.z(m.1).0; let a_fwd = self.fg.z(m.0).0;
        let try_right_first = a_inv <= a_fwd;
        for step in 0..2 {
            let do_right = (step == 0) == try_right_first;
            if do_right {
                if let Some(c2p) = self.can_push_right_ex(words, m, c2, 0) {
                    let cc = self.mk_comp_band(vec![(0, c1), (0, c2p)]);
                    let rr = self.fg.fg_concat(m, b2.rr);
                    return Some(self.normalize_band_form(BandForm { rl: b1.rl, c: Some(cc), rr }));
                }
            } else {
                if let Some(c1p) = self.can_push_left_ex(words, c1, m, 0) {
                    let cc = self.mk_comp_band(vec![(0, c1p), (0, c2)]);
                    let rl = self.fg.fg_concat(b1.rl, m);
                    return Some(self.normalize_band_form(BandForm { rl, c: Some(cc), rr: b2.rr }));
                }
            }
        }
        None
    }

    fn verify_base_unit_support(&mut self, words: &[Wire], g: i32) -> Option<(i64, i64)> {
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
            if self.aborted { ok_all = false; break; }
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
                    if self.aborted { break; }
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
        let res = if ok_all && !self.aborted { Some((z_lo, z_hi)) } else { None };
        self.unit_supp_memo.insert(g, res); res
    }

    fn get_band_form(&mut self, words: &[Wire], g: i32) -> Option<BandForm> {
        if let Some(&hit) = self.bf_memo.get(&g) { return hit; }
        if let Some(&neg) = self.bf_memo.get(&(-g)) {
            let res = neg.map(|b| self.invert_band_form(words, b));
            self.bf_memo.insert(g, res); return res;
        }
        if g == 0 || self.bf_analyzing.contains(&g.abs()) { return None; }
        self.bf_analyzing.insert(g.abs());
        let cf = self.fg.canon(words, g);
        let res = if cf.0 == 0 {
            Some(BandForm { rl: (0, 0), c: None, rr: (0, 0) })
        } else {
            let wnode = words[g.unsigned_abs() as usize];
            match wnode {
                Wire::Id | Wire::X | Wire::Raise0(_) => Some(BandForm { rl: cf, c: None, rr: (0, 0) }),
                _ => {
                    let fgl = self.fg.len(cf.0);
                    let (ag, pg) = self.fg.z(cf.0);
                    let (dt, rt) = self.fg.top(cf.0);
                    if ag == 0 && pg < 0 && dt == 0 && fgl <= 36 && (-pg) <= 10 && rt <= 24 {
                        if let Some((zlo, zhi)) = self.verify_base_unit_support(words, g) {
                            let bn = self.mk_base_band(words, g, zlo, zhi);
                            self.bf_analyzing.remove(&g.abs());
                            let bf = Some(BandForm { rl: (0, 0), c: Some(bn), rr: (0, 0) });
                            self.bf_memo.insert(g, bf); return bf;
                        }
                    }
                    match wnode {
                        Wire::Lift(u0) => {
                            let u = if g < 0 { -u0 } else { u0 };
                            if let Some(bu) = self.get_band_form(words, u) {
                                if let Some(cu) = bu.c {
                                    let rl = self.fg.fg_lift(bu.rl, 0);
                                    let rr = self.fg.fg_lift(bu.rr, 0);
                                    let lc = self.mk_lift_band(1, cu);
                                    Some(self.normalize_band_form(BandForm { rl, c: Some(lc), rr }))
                                } else { Some(BandForm { rl: cf, c: None, rr: (0, 0) }) }
                            } else { Some(BandForm { rl: cf, c: None, rr: (0, 0) }) }
                        }
                        Wire::Cat(u0, v0) => {
                            let (u, v) = if g < 0 { (-v0, -u0) } else { (u0, v0) };
                            let bu = self.get_band_form(words, u);
                            let bv = self.get_band_form(words, v);
                            if let (Some(b1), Some(b2)) = (bu, bv) {
                                if let Some(comp) = self.compose_band_forms(words, b1, b2) { Some(comp) }
                                else { Some(BandForm { rl: cf, c: None, rr: (0, 0) }) }
                            } else { Some(BandForm { rl: cf, c: None, rr: (0, 0) }) }
                        }
                        _ => Some(BandForm { rl: cf, c: None, rr: (0, 0) }),
                    }
                }
            }
        };
        self.bf_analyzing.remove(&g.abs());
        self.bf_memo.insert(g, res); res
    }

    // --- Evaluation Engines (with O(log cnt) run jumping & Memoized BandEval!) ---
    fn eval_fg_rope(&mut self, words: &[Wire], u: u32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        self.total_calls += 1; self.ops_h7 += 1;
        if self.total_calls > self.op_cap { self.aborted = true; return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if u == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if let Some(pcs) = self.fg_cache.get(&u) {
            for i in 0..pcs.len() {
                let pc = self.fg_cache[&u][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) { return (pc, y); }
            }
        }
        let (dt, rt) = self.fg.top(u);
        if slot >= rt {
            let pc = FusedPiece::Ray { r: rt, shift: dt };
            self.insert_fg_cache(u, pc);
            return (pc, (slot + dt, frac));
        }
        if slot == 0 {
            let (az, pz) = self.fg.z(u);
            let req_z = (-pz).max(0) as u64;
            if az <= (req_z as i64) && (req_z == 0 || (frac != 0 && self.st.first_sym(frac) == 0 && self.st.first_cnt(frac) >= req_z)) {
                let pc = FusedPiece::ZeroRay { min_z: req_z, slope_sh: az };
                let y = apply_piece(&mut self.st, pc, 0, frac).unwrap();
                self.insert_fg_cache(u, pc);
                return (pc, y);
            }
        }
        let node = self.fg.nodes[u as usize];
        let (pc, y) = if node.is_run {
            let sym = node.sym; let cnt = node.len;
            if sym == 1 { let pc = piece_cap_x0_pow(&mut self.st, slot, frac, cnt); let y = apply_piece(&mut self.st, pc, slot, frac).unwrap(); (pc, y) }
            else if sym == -1 { let pc = piece_x0_pow(&mut self.st, slot, frac, cnt); let y = apply_piece(&mut self.st, pc, slot, frac).unwrap(); (pc, y) }
            else if slot == 0 { (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac)) }
            else {
                let mut cs = slot; let mut cf = frac; let mut acc = FusedPiece::Ray { r: 0, shift: 0 };
                let pos_s = sym.abs(); let mut rem = cnt;
                while rem > 0 && !self.aborted {
                    let (pu, yu) = if sym > 0 {
                        let inf = self.fg.sym_to_lift[&pos_s];
                        let wid = self.fg.sym_to_lift_wid.get(&pos_s).copied().unwrap_or(0);
                        if wid != 0 && self.fg.cost(inf) > 24 { self.eval_core(words, wid, cs - 1, cf) } else { self.eval_fg_rope(words, inf, cs - 1, cf) }
                    } else {
                        let ini = self.fg.sym_to_lift_inv[&pos_s];
                        let wid = self.fg.sym_to_lift_wid.get(&pos_s).copied().unwrap_or(0);
                        if wid != 0 && self.fg.cost(ini) > 24 { self.eval_core(words, -wid, cs - 1, cf) } else { self.eval_fg_rope(words, ini, cs - 1, cf) }
                    };
                    if self.aborted { break; }
                    let pl = lift_piece(&mut self.st, pu, 1);
                    if let Some((tsk, pj, yj)) = self.try_piece_power_jump(pl, cs, cf, rem) {
                        acc = comp_pieces(&mut self.st, acc, pj);
                        cs = yj.0; cf = yj.1; rem -= tsk; continue;
                    }
                    acc = comp_pieces(&mut self.st, acc, pl);
                    cs = yu.0 + 1; cf = yu.1; rem -= 1;
                }
                (acc, (cs, cf))
            }
        } else {
            let (p1, y1) = self.eval_fg_rope(words, node.left, slot, frac);
            if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
            let (p2, y2) = self.eval_fg_rope(words, node.right, y1.0, y1.1);
            if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
            (comp_pieces(&mut self.st, p1, p2), y2)
        };
        self.insert_fg_cache(u, pc); (pc, y)
    }

    fn eval_band_unit_shifted(&mut self, words: &[Wire], nid: usize, acc_c: i64, cur_f: u32) -> (FusedPiece, u32) {
        self.total_calls += 1;
        if self.total_calls > self.op_cap { self.aborted = true; return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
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
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                let out_f = if acc_c > 0 { self.prepend_zeros(y_loc.1, acc_c) } else { y_loc.1 };
                let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                (pc_out, out_f)
            }
            BandKind::Conj(m, sub) => {
                let loc_f = if acc_c > 0 { self.shift_z(cur_f, acc_c) } else { cur_f };
                let (p1, y1) = self.eval_fg_rope(words, m.0, 0, loc_f);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                let (p2, y2) = self.eval_band_node(words, sub, y1.0, y1.1);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                let (p3, y3) = self.eval_fg_rope(words, m.1, y2.0, y2.1);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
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
                        if self.aborted { break; }
                        let zc = self.z_count(f_now);
                        let czlo = self.band_nodes[ch].z_lo; let czhi = self.band_nodes[ch].z_hi;
                        let pc_step = if zc < c + czlo {
                            let p_id = if zc > 0 { let zp = self.st.mk_run(0, zc as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                            FusedPiece::Cell { s1: 0, p1: p_id, s2: 0, p2: p_id }
                        } else if zc >= c + czhi {
                            FusedPiece::ZeroRay { min_z: (c + czhi) as u64, slope_sh: 0 }
                        } else {
                            let (ps, nf) = self.eval_band_unit_shifted(words, ch, c, f_now);
                            if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                            f_now = nf; ps
                        };
                        pc_acc = Some(match pc_acc { None => pc_step, Some(a) => comp_pieces(&mut self.st, a, pc_step) });
                    }
                    let pc_loc = pc_acc.unwrap_or(FusedPiece::Ray { r: 0, shift: 0 });
                    self.insert_band_eval_cache(nid, pc_loc);
                    let out_f = if acc_c > 0 { self.prepend_zeros(f_now, acc_c) } else { f_now };
                    let pc_out = if acc_c > 0 { self.shift_piece_pos_fast(pc_loc, acc_c) } else { pc_loc };
                    return (pc_out, out_f);
                }
                let mut f_now = cur_f; let mut pc_acc: Option<FusedPiece> = None;
                for (c, ch) in chs {
                    if self.aborted { break; }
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
                        if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, cur_f); }
                        f_now = nf; ps
                    };
                    pc_acc = Some(match pc_acc { None => pc_step, Some(a) => comp_pieces(&mut self.st, a, pc_step) });
                }
                (pc_acc.unwrap_or(FusedPiece::Ray { r: 0, shift: 0 }), f_now)
            }
            BandKind::Lift(_, _) => unreachable!(),
        }
    }

    fn eval_band_node(&mut self, words: &[Wire], nid: usize, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        self.total_calls += 1;
        if self.total_calls > self.op_cap { self.aborted = true; return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        let bn = self.band_nodes[nid].clone();
        if slot >= bn.r_hi { return (FusedPiece::Ray { r: bn.r_hi, shift: 0 }, (slot, frac)); }
        if slot < bn.s_lo {
            let pc = if slot == 0 { FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 } } else { FusedPiece::Cell { s1: slot, p1: 0, s2: slot, p2: 0 } };
            return (pc, (slot, frac));
        }
        if bn.is_unit() { let (pc, of) = self.eval_band_unit_shifted(words, nid, 0, frac); return (pc, (0, of)); }
        match bn.kind {
            BandKind::Lift(s, sub) => {
                let (pu, yu) = self.eval_band_node(words, sub, slot - s, frac);
                (lift_piece(&mut self.st, pu, s), (yu.0 + s, yu.1))
            }
            BandKind::Conj(m, sub) => {
                let (p1, y1) = self.eval_fg_rope(words, m.0, slot, frac);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let (p2, y2) = self.eval_band_node(words, sub, y1.0, y1.1);
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let (p3, y3) = self.eval_fg_rope(words, m.1, y2.0, y2.1);
                let p12 = comp_pieces(&mut self.st, p1, p2);
                (comp_pieces(&mut self.st, p12, p3), y3)
            }
            BandKind::Base(g) => { self.band_route_hits += 1; self.eval_flat(words, g, slot, frac) }
            BandKind::Comp(chs) => {
                let mut cs = slot; let mut cf = frac; let mut acc = FusedPiece::Ray { r: 0, shift: 0 };
                for (zsh, ch) in chs {
                    if self.aborted { break; }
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

    fn traverse_band_nt(&mut self, words: &[Wire], nid: usize, base_shift: i64, cur_f: u32, rem: u64, a_pre: i64, req_pre: i64, a_post: i64, req_post: i64) -> (u64, FusedPiece, u32, i64, i64, bool) {
        self.total_calls += 1;
        if self.total_calls > self.op_cap { self.aborted = true; return (0, FusedPiece::Ray { r: 0, shift: 0 }, cur_f, 0, 0, false); }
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
        let is_leaf = matches!(self.band_nodes[nid].kind, BandKind::Base(_) | BandKind::Conj(_, _));
        let children_copy = match self.band_nodes[nid].kind { BandKind::Comp(ref chs) => chs.clone(), _ => Vec::new() };

        while steps_used < rem && !self.aborted {
            let z_now = self.z_count(f_now);
            let z1 = z_now - a_pre;
            if (net_dz > 0 && z1 >= r_abs) || (net_dz < 0 && z1 < l_abs) { exited = true; break; }
            if z_now < req_pre { break; }
            if !is_leaf {
                let mut active: Vec<(i64, usize)> = Vec::new();
                for &(c, ch) in &children_copy {
                    let lo = base_shift + c + self.band_nodes[ch].z_lo;
                    let hi = base_shift + c + self.band_nodes[ch].z_hi;
                    if lo <= z1 && z1 < hi { active.push((base_shift + c, ch)); }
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
                        let p_in = if z_now > 0 { let zp = self.st.mk_run(0, z_now as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                        let z_out = z_now + (t_gap as i64) * net_dz;
                        let p_out = if z_out > 0 { let zp = self.st.mk_run(0, z_out as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                        let pc_g = normalize_piece(&self.st, FusedPiece::Cell { s1: 0, p1: p_in, s2: 0, p2: p_out });
                        pc_acc = comp_pieces(&mut self.st, pc_acc, pc_g);
                        let z_last = z_now + ((t_gap - 1) as i64) * net_dz;
                        min_zi = min_zi.min(z_now).min(z_last);
                        min_zm = min_zm.min(z1).min(z_last - a_pre);
                        f_now = self.shift_z(f_now, -(t_gap as i64) * net_dz);
                        steps_used += t_gap; continue;
                    }
                    break;
                } else if active.len() == 1 {
                    let (c_act, ch_act) = active[0];
                    let act_lo = c_act + self.band_nodes[ch_act].z_lo;
                    let act_hi = c_act + self.band_nodes[ch_act].z_hi;
                    let mut isolated = true;
                    for &(c_o, ch_o) in &children_copy {
                        if base_shift + c_o == c_act && ch_o == ch_act { continue; }
                        let o_lo = base_shift + c_o + self.band_nodes[ch_o].z_lo;
                        let o_hi = base_shift + c_o + self.band_nodes[ch_o].z_hi;
                        if (net_dz > 0 && o_lo < act_hi && o_hi > z1) || (net_dz < 0 && o_hi > act_lo && o_lo <= z1) { isolated = false; break; }
                    }
                    if isolated {
                        let (t_sub, pc_sub, f_sub, mzi_s, mzm_s, _) = self.traverse_band_nt(words, ch_act, c_act, f_now, rem - steps_used, a_pre, req_pre, a_post, req_post);
                        if t_sub == 0 || self.aborted { break; }
                        pc_acc = comp_pieces(&mut self.st, pc_acc, pc_sub);
                        f_now = f_sub; min_zi = min_zi.min(mzi_s); min_zm = min_zm.min(mzm_s);
                        steps_used += t_sub; continue;
                    }
                }
            }
            let f1 = self.shift_z(f_now, a_pre);
            let (pc_c, f_mid) = self.eval_band_unit_shifted(words, nid, base_shift, f1);
            if self.aborted { break; }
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
            if (net_dz > 0 && z1_end >= r_abs) || (net_dz < 0 && z1_end < l_abs) { exited = true; }
        }
        if exited && steps_used >= 2 && rel_z_in >= 0 && !is_leaf {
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

    fn eval_power_orbit(&mut self, words: &[Wire], base_g: i32, total_steps: u64, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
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

        while rem > 0 && !self.aborted {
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
                            let p_in = if z_cur > 0 { let zp = self.st.mk_run(0, z_cur as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                            let z_out = z_cur + (t_skip as i64) * net_dz;
                            let p_out = if z_out > 0 { let zp = self.st.mk_run(0, z_out as u64); let o = self.st.mk_run(1, 1); self.st.concat(zp, o) } else { self.st.mk_run(1, 1) };
                            let pc_j = normalize_piece(&self.st, FusedPiece::Cell { s1: 0, p1: p_in, s2: 0, p2: p_out });
                            cur_f = self.shift_z(cur_f, -(t_skip as i64) * net_dz);
                            pc_total = comp_pieces(&mut self.st, pc_total, pc_j);
                            rem -= t_skip; continue;
                        }
                    }
                    if z_cur >= req_pre && z1 >= bn_zhi && z1 >= req_post {
                        let t_skip = if net_dz > 0 { rem }
                                     else { let zf = req_pre.max(req_post + a_pre).max(bn_zhi + a_pre); if z_cur >= zf { rem.min(((z_cur - zf) / (-net_dz) + 1) as u64) } else { 0 } };
                        if t_skip >= 2 {
                            let mut rz = req_pre.max(req_post + a_pre).max(bn_zhi + a_pre);
                            if net_dz < 0 { rz = rz.max(rz + ((t_skip - 1) as i64) * (-net_dz)); }
                            let pc_j = FusedPiece::ZeroRay { min_z: rz as u64, slope_sh: -(t_skip as i64) * net_dz };
                            cur_f = self.shift_z(cur_f, -(t_skip as i64) * net_dz);
                            pc_total = comp_pieces(&mut self.st, pc_total, pc_j);
                            rem -= t_skip; continue;
                        }
                    }
                    if z_cur >= req_pre && bn_zlo <= z1 && z1 < bn_zhi {
                        let (t_sub, pc_sub, f_sub, _, _, _) = self.traverse_band_nt(words, bn, 0, cur_f, rem, a_pre, req_pre, a_post, req_post);
                        if t_sub >= 1 {
                            pc_total = comp_pieces(&mut self.st, pc_total, pc_sub);
                            cur_f = f_sub; rem -= t_sub; continue;
                        }
                    }
                }
            }
            let (pc1, y1) = self.eval_core(words, base_g, cur_s, cur_f);
            if self.aborted { break; }
            if let Some((tsk, pj, yj)) = self.try_piece_power_jump(pc1, cur_s, cur_f, rem) {
                pc_total = comp_pieces(&mut self.st, pc_total, pj);
                cur_s = yj.0; cur_f = yj.1; rem -= tsk; continue;
            }
            pc_total = comp_pieces(&mut self.st, pc_total, pc1); cur_s = y1.0; cur_f = y1.1; rem -= 1;
        }
        (pc_total, (cur_s, cur_f))
    }

    fn eval_flat(&mut self, words: &[Wire], k: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        self.total_calls += 1; self.ops_h7 += 1;
        if self.total_calls > self.op_cap { self.aborted = true; return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if k == 0 { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
        if let Some(pcs) = self.cache.get(&k) {
            for i in 0..pcs.len() {
                let pc = self.cache[&k][i];
                if let Some(y) = apply_piece(&mut self.st, pc, slot, frac) { return (pc, y); }
            }
        }
        let (dt, rt) = self.top_aff(words, k);
        if slot >= rt { let pc = FusedPiece::Ray { r: rt, shift: dt }; self.insert_cache(k, pc); return (pc, (slot + dt, frac)); }
        if slot == 0 {
            let (az, pz) = self.z_aff(words, k); let rq = (-pz).max(0) as u64;
            if az <= (rq as i64) && (rq == 0 || (frac != 0 && self.st.first_sym(frac) == 0 && self.st.first_cnt(frac) >= rq)) {
                let pc = FusedPiece::ZeroRay { min_z: rq, slope_sh: az };
                let y = apply_piece(&mut self.st, pc, 0, frac).unwrap(); self.insert_cache(k, pc); return (pc, y);
            }
        }
        let inv = k < 0;
        let (pc, y) = match words[k.unsigned_abs() as usize] {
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
                if slot == 0 { (FusedPiece::ZeroRay { min_z: 0, slope_sh: 0 }, (0, frac)) }
                else {
                    let ch = if inv { -u } else { u };
                    let (pu, yu) = if self.in_analysis { self.eval_flat(words, ch, slot - 1, frac) } else { self.eval_core(words, ch, slot - 1, frac) };
                    (lift_piece(&mut self.st, pu, 1), (yu.0 + 1, yu.1))
                }
            }
            Wire::Cat(u0, v0) => {
                let (u, v) = if inv { (-v0, -u0) } else { (u0, v0) };
                let (pu, y1) = if self.in_analysis { self.eval_flat(words, u, slot, frac) } else { self.eval_core(words, u, slot, frac) };
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                let (pv, y2) = if self.in_analysis { self.eval_flat(words, v, y1.0, y1.1) } else { self.eval_core(words, v, y1.0, y1.1) };
                if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                (comp_pieces(&mut self.st, pu, pv), y2)
            }
        };
        self.insert_cache(k, pc); (pc, y)
    }

    fn eval_core(&mut self, words: &[Wire], k: i32, slot: i64, frac: u32) -> (FusedPiece, (i64, u32)) {
        if self.in_analysis || k == 0 { return self.eval_flat(words, k, slot, frac); }
        self.total_calls += 1; self.ops_h7 += 1;
        if self.total_calls > self.op_cap { self.aborted = true; return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }

        let cf = self.fg.canon(words, k).0;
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
        if let Some(pd) = self.get_conj_pow_desc(words, k) {
            let mut cs = slot; let mut cf_b = frac; let mut pc_l = FusedPiece::Ray { r: 0, shift: 0 };
            for w in pd.l_facs { let (p, y) = self.eval_core(words, w, cs, cf_b); if self.aborted { return (pc_l, y); } pc_l = comp_pieces(&mut self.st, pc_l, p); cs = y.0; cf_b = y.1; }
            let (pc_p, y_p) = self.eval_power_orbit(words, pd.base_g, pd.power, cs, cf_b);
            if self.aborted { return (pc_p, y_p); }
            cs = y_p.0; cf_b = y_p.1; let mut pc_r = FusedPiece::Ray { r: 0, shift: 0 };
            for w in pd.r_facs { let (p, y) = self.eval_core(words, w, cs, cf_b); if self.aborted { return (pc_r, y); } pc_r = comp_pieces(&mut self.st, pc_r, p); cs = y.0; cf_b = y.1; }
            let pc_lp = comp_pieces(&mut self.st, pc_l, pc_p);
            let pc = comp_pieces(&mut self.st, pc_lp, pc_r);
            self.insert_cache(k, pc); return (pc, (cs, cf_b));
        }
        if self.fg.cost(cf) <= 32 && matches!(words[k.unsigned_abs() as usize], Wire::Cat(_, _)) {
            return self.eval_fg_rope(words, cf, slot, frac);
        }
        if let Some(bf) = self.get_band_form(words, k) {
            if let Some(cid) = bf.c {
                if self.fg.cost(bf.rl.0) <= 48 && self.fg.cost(bf.rr.0) <= 48 {
                    let (p1, y1) = if bf.rl.0 != 0 { self.eval_fg_rope(words, bf.rl.0, slot, frac) } else { (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)) };
                    if self.aborted { return (p1, y1); }
                    let (p2, y2) = self.eval_band_node(words, cid, y1.0, y1.1);
                    if self.aborted { return (p2, y2); }
                    let (p3, y3) = if bf.rr.0 != 0 { self.eval_fg_rope(words, bf.rr.0, y2.0, y2.1) } else { (FusedPiece::Ray { r: 0, shift: 0 }, y2) };
                    if self.aborted { return (FusedPiece::Ray { r: 0, shift: 0 }, (slot, frac)); }
                    let p12 = comp_pieces(&mut self.st, p1, p2);
                    return (comp_pieces(&mut self.st, p12, p3), y3);
                }
            }
        }
        self.ops_h7 -= 1; self.total_calls -= 1;
        self.eval_flat(words, k, slot, frac)
    }

    // --- HighRayClamp Mode 2 Certification Helpers (O(1) fg.top fast path!) ---
    fn is_zeros_then_one(&self, u: u32, z: u64) -> bool {
        if u == 0 || self.st.len(u) != z + 1 { return false; }
        if z == 0 { return self.st.first_sym(u) == 1 && self.st.first_cnt(u) == 1; }
        self.st.first_sym(u) == 0 && self.st.first_cnt(u) == z && self.st.last_sym(u) == 1 && self.st.last_cnt(u) == 1
    }
    fn check_pure_highray_shift(&mut self, words: &[Wire], w_out: i32) -> Option<i64> {
        if w_out == 0 { return Some(0); }
        let cf = self.fg.canon(words, w_out).0;
        if cf == 0 { return Some(0); }
        let (d_top, r_top) = self.fg.top(cf);
        let prev_c = self.in_cert; self.in_cert = true;
        let ops0 = self.ops_h7;
        let res = if d_top >= 0 {
            if r_top <= 1 { Some(d_top) }
            else if r_top > 33 { None }
            else {
                let mut s = 1i64; let mut ans = None;
                while s <= 32 && !self.aborted {
                    let (pc, _) = self.eval_core(words, w_out, s, 0);
                    match pc {
                        FusedPiece::Ray { r, shift } => { if r <= s && shift == d_top { ans = Some(d_top); } break; }
                        FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s + d_top && p2 == 0 => { s += 1; }
                        _ => break,
                    }
                }
                ans
            }
        } else {
            let m = -d_top;
            if m > 32 || r_top > 33 { None }
            else {
                let mut s = 1i64; let mut ans = None;
                while s <= 33 && !self.aborted {
                    let (pc, _) = self.eval_core(words, w_out, s, 0);
                    if s <= m {
                        match pc {
                            FusedPiece::Cell { s1, p1, s2: 0, p2 } if s1 == s && p1 == 0 && self.is_zeros_then_one(p2, (m - s) as u64) => { s += 1; }
                            _ => break,
                        }
                    } else {
                        match pc {
                            FusedPiece::Ray { r, shift } => { if r <= s && shift == d_top { ans = Some(d_top); } break; }
                            FusedPiece::Cell { s1, p1, s2, p2 } if s1 == s && p1 == 0 && s2 == s + d_top && p2 == 0 => { s += 1; }
                            _ => break,
                        }
                    }
                }
                ans
            }
        };
        self.cert_ops += self.ops_h7 - ops0;
        self.in_cert = prev_c;
        res
    }

    fn eval_topsign_online(&mut self, words: &[Wire], k: i32) -> i8 {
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
            if self.aborted { return 0; }
            slot = y.0; frac = y.1;
        }
        let q_ops = self.ops_h7 - ops0;
        if q_ops > self.max_1q_ops { self.max_1q_ops = q_ops; }
        if slot > 0 { 1 } else if frac == 0 { 0 } else { -1 }
    }
}

// =============================================================================
// 4. EXACT OPNET + HYBRID H7 CONJPOW-PRESERVING HIGHRAYCLAMP MODE 2
// =============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sched { Fifo, Lifo, Outer, SeDpn }
impl Sched {
    fn name(&self) -> &'static str { match self { Sched::Fifo => "fifo", Sched::Lifo => "lifo", Sched::Outer => "outer", Sched::SeDpn => "se_dpn" } }
    fn from_u8(v: u8) -> Self { match v % 4 { 0 => Sched::Fifo, 1 => Sched::Lifo, 2 => Sched::Outer, _ => Sched::SeDpn } }
}

fn aux_pol(tag: u8) -> &'static [u8] {
    match tag { b'L' => b"+-", b'A' => b"-+", b'P' => b"--", b'N' => b"++", b'+' | b'-' => b"", b'H' => b"-", b'K' => b"+", _ => unreachable!() }
}
fn is_pos_principal(tag: u8) -> bool { matches!(tag, b'L' | b'P' | b'+' | b'H') }

struct OpNet {
    sched: Sched, todo: VecDeque<(i32, i32)>, nodes: HashMap<i32, (u8, i32, i32)>, nid: i32,
    mate: HashMap<(i32, u8), ((i32, u8), i32)>, words: Vec<Wire>,
    clamp_memo: HashMap<i32, i32>, clamps: u64,
    steps: usize, pn_steps: usize, comm_hits: usize, pn_hash: u64,
}
impl OpNet {
    fn new(tm: &Term, sched: Sched) -> Self {
        let mut net = OpNet {
            sched, todo: VecDeque::with_capacity(128), nodes: HashMap::with_capacity(256), nid: 0,
            mate: HashMap::with_capacity(512), words: vec![Wire::Id, Wire::X],
            clamp_memo: HashMap::with_capacity(256), clamps: 0,
            steps: 0, pn_steps: 0, comm_hits: 0, pn_hash: 0xcbf29ce484222325,
        };
        net.compile(tm); net
    }
    #[inline] fn make(&mut self, w: Wire) -> i32 { self.words.push(w); (self.words.len() - 1) as i32 }
    #[inline] fn cat(&mut self, w: i32, v: i32) -> i32 { if w == 0 { v } else if v == 0 { w } else if w == -v { 0 } else { self.make(Wire::Cat(w, v)) } }
    #[inline] fn shift(&mut self, k: u32) -> i32 { if k == 0 { 0 } else if k == 1 { -1 } else { self.make(Wire::Raise0(k)) } }
    #[inline] fn is_prim(&self, w: i32) -> bool { w == 0 || w == 1 || w == -1 || matches!(self.words[w.unsigned_abs() as usize], Wire::Raise0(_)) }
    #[inline] fn is_free_end(&self, p: (i32, u8)) -> bool {
        if p.0 < 0 { return false; }
        let tag = self.nodes[&p.0].0;
        (tag == b'A' && (p.1 == 0 || p.1 == 1)) || (tag == b'L' && p.1 == 2)
    }
    fn highray_clamp(&mut self, eng: &mut H7Engine, w_out: i32) -> i32 {
        if self.is_prim(w_out) { return w_out; }
        if let Some(&wn) = self.clamp_memo.get(&w_out) {
            if wn != w_out { self.clamps += 1; }
            return wn;
        }
        let wn = if let Some(sh) = eng.check_pure_highray_shift(&self.words, w_out) {
            self.clamps += 1;
            if sh == 0 { 0 } else if sh > 0 { self.shift(sh as u32) } else { -self.shift((-sh) as u32) }
        } else { w_out };
        self.clamp_memo.insert(w_out, wn);
        wn
    }
    #[inline] fn new_node(&mut self, t: u8, o: Option<i32>, w: i32) -> i32 {
        let i = self.nid; self.nid += 1;
        let orig = match o { Some(v) => v, None => if t == b'P' || t == b'N' { i } else { -1 } };
        self.nodes.insert(i, (t, orig, w)); i
    }
    fn link_raw(&mut self, a: (i32, u8), b: (i32, u8), w: i32) {
        if a == b { return; }
        self.mate.insert(a, (b, w)); self.mate.insert(b, (a, -w));
        if a.1 == 0 && b.1 == 0 && a.0 >= 0 && b.0 >= 0 {
            let (mut i, mut j) = (a.0, b.0);
            if !is_pos_principal(self.nodes[&i].0) { std::mem::swap(&mut i, &mut j); }
            self.todo.push_back((i, j));
        }
    }
    fn link_m2(&mut self, eng: &mut H7Engine, a: (i32, u8), b: (i32, u8), mut w: i32) {
        if a == b { return; }
        if w != 0 && !eng.aborted {
            if self.is_free_end(a) { w = self.highray_clamp(eng, w); }
            else if self.is_free_end(b) { w = -self.highray_clamp(eng, -w); }
        }
        self.link_raw(a, b, w);
    }
    fn splice(&mut self, mut eng: Option<&mut H7Engine>, arcs: Vec<((i32, u8), (i32, u8), i32)>, compile_mode: bool) {
        let mut adj: HashMap<(i32, u8), Vec<((i32, u8), i32)>> = HashMap::with_capacity(arcs.len() * 2);
        let mut real_keys: Vec<(i32, u8)> = Vec::new();
        for (a, b, w) in arcs {
            if !compile_mode && a.0 >= -1 && b.0 >= -1 {
                if let Some(e) = eng.as_deref_mut() { self.link_m2(e, a, b, w); } else { self.link_raw(a, b, w); }
                continue;
            }
            if !adj.contains_key(&a) && a.0 >= -1 { real_keys.push(a); }
            if !adj.contains_key(&b) && b.0 >= -1 { real_keys.push(b); }
            adj.entry(a).or_default().push((b, w)); adj.entry(b).or_default().push((a, -w));
        }
        for a in real_keys {
            if self.mate.contains_key(&a) { continue; }
            let mut prev = a; let (mut cur, mut w) = adj[&a][0];
            while cur.0 < -1 {
                let nb = &adj[&cur]; let (dest, v) = if nb[0].0 == prev { nb[1] } else { nb[0] };
                prev = cur; cur = dest; w = self.cat(w, v);
            }
            if let Some(e) = eng.as_deref_mut() { self.link_m2(e, a, cur, w); } else { self.link_raw(a, cur, w); }
        }
    }
    fn compile(&mut self, tm: &Term) {
        let mut arcs = Vec::new(); let mut fresh = -2i32;
        fn go(net: &mut OpNet, t: &Term, arcs: &mut Vec<((i32, u8), (i32, u8), i32)>, fresh: &mut i32) -> ((i32, u8), HashMap<u32, ((i32, u8), u32)>) {
            match t {
                Term::Var(u) => { let f = *fresh; *fresh -= 1; let mut m = HashMap::new(); m.insert(*u, ((f, 0), 0)); ((f, 0), m) }
                Term::Lam(b) => {
                    let (body, mut vs) = go(net, b, arcs, fresh);
                    let i = net.new_node(b'L', None, 0); arcs.push(((i, 2), body, 0));
                    let (port, k) = match vs.remove(&0) { Some(pk) => pk, None => ((net.new_node(b'-', None, 0), 0), 0) };
                    let sh = net.shift(k); arcs.push(((i, 1), port, sh));
                    let mut nvs = HashMap::with_capacity(vs.len());
                    for (j, (p, h)) in vs { nvs.insert(j - 1, (p, h + 1)); }
                    ((i, 0), nvs)
                }
                Term::App(f, a) => {
                    let (fn_p, vf) = go(net, f, arcs, fresh); let (arg_p, va) = go(net, a, arcs, fresh);
                    let i = net.new_node(b'A', None, 0); arcs.push(((i, 0), fn_p, 0)); arcs.push(((i, 1), arg_p, 0));
                    let mut vs = HashMap::new();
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
        self.splice(None, arcs, true);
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
    name: String, family: u8, sched: String, ast: usize, u: usize, pn: usize, comm: usize,
    w_h7: usize, w_table: usize, w_fg: usize, w_be: usize,
    ops_h7: u64, cert_ops: u64, total_calls: u64, max_1q_ops: u64,
    route_hits: u64, memo_hits: u64, clamps: u64, max_canon_fgl: u64,
    aborted: bool, pn_hash: u64, term_db: String,
}

fn eval_h7_rust(name: &str, family: u8, tm: &Term, sched: Sched, max_steps: usize, op_cap: u64, keep_db: bool) -> RunRes {
    let mut eng = H7Engine::new(op_cap);
    let mut net = OpNet::new(tm, sched);
    while net.steps < max_steps && !eng.aborted {
        let Some((i, j)) = net.pop_next_redex() else { break; };
        let (a, o, wa) = net.nodes.remove(&i).unwrap();
        let (b, p, wb) = net.nodes.remove(&j).unwrap();
        let (_, w) = net.mate.remove(&(i, 0)).unwrap();
        net.mate.remove(&(j, 0));
        let mut sgn: i8 = 0;
        let is_pn = a == b'P' && b == b'N';
        let is_la = a == b'L' && b == b'A';
        if is_pn {
            net.pn_steps += 1;
            let gw1 = net.cat(wa, w); let g_bf = net.cat(gw1, -wb);
            sgn = eng.eval_topsign_online(&net.words, g_bf);
            if eng.aborted { break; }
            if o != p && sgn == 0 { panic!("[{}@st{}] oa!=ob ANN!", name, net.steps); }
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
        let l = [aux(i, 1), aux(i, 2)]; let r = [aux(j, 1), aux(j, 2)];
        if a == b'+' || b == b'-' {
            let (ends, t) = if a == b'+' { (r, b) } else { (l, a) };
            for (idx, &pol) in aux_pol(t).iter().enumerate() { let nn = net.new_node(pol, None, 0); arcs.push((ends[idx], (nn, 0), 0)); }
        } else if (a, b) == (b'L', b'A') || (a, b) == (b'H', b'K') || (is_pn && sgn == 0) {
            let v = if is_la { let lw = net.make(Wire::Lift(w)); net.cat(lw, 1) } else { w };
            for t in 0..aux_pol(a).len() { arcs.push((l[t], r[t], v)); }
        } else if (a, b) == (b'L', b'K') {
            let h = net.new_node(b'L', None, 0); let x = net.new_node(b'H', None, 0); let y = net.new_node(b'K', None, 0);
            arcs.push(((h, 0), r[0], w)); arcs.push((l[0], (x, 0), 0)); arcs.push((l[1], (y, 0), 0));
            arcs.push(((x, 1), (h, 1), 0)); arcs.push(((y, 1), (h, 2), 0));
        } else if a == b'H' {
            let h = net.new_node(b, Some(p), wb); arcs.push((l[0], (h, 0), w));
            for (k, &pol) in aux_pol(b).iter().enumerate() {
                let v = net.new_node(if pol == b'+' { b'H' } else { b'K' }, None, 0);
                arcs.push(((v, 0), r[k], 0)); arcs.push(((h, (k + 1) as u8), (v, 1), 0));
            }
        } else if (a, b) == (b'P', b'K') {
            let h = net.new_node(b'K', None, 0); let g = net.new_node(b'K', None, 0); let v = net.new_node(b'P', Some(o), wa);
            arcs.push((l[0], (h, 0), 0)); arcs.push((l[1], (g, 0), 0)); arcs.push(((v, 0), r[0], w));
            arcs.push(((h, 1), (v, 1), 0)); arcs.push(((g, 1), (v, 2), 0));
        } else if is_pn {
            let u = net.cat(wb, -w); let v = net.cat(wa, w);
            let cs = [net.new_node(b'N', Some(p), u), net.new_node(b'N', Some(p), u)];
            let fs = [net.new_node(b'P', Some(o), v), net.new_node(b'P', Some(o), v)];
            for k in 0..2 { arcs.push((l[k], (cs[k], 0), 0)); arcs.push(((fs[k], 0), r[k], 0)); }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), w)); } }
        } else if (a, b) == (b'P', b'A') {
            let v = net.cat(wa, w);
            let cs = [net.new_node(b'A', None, 0), net.new_node(b'A', None, 0)];
            let fs = [net.new_node(b'N', Some(o), v), net.new_node(b'P', Some(o), v)];
            for k in 0..2 { arcs.push((l[k], (cs[k], 0), w)); arcs.push(((fs[k], 0), r[k], 0)); }
            for k in 0..2 { for t in 0..2 { arcs.push(((cs[k], (t + 1) as u8), (fs[t], (k + 1) as u8), 0)); } }
        } else if (a, b) == (b'L', b'N') {
            let bw = net.cat(wb, -w); let lbw = net.make(Wire::Lift(bw)); let sh1 = net.shift(1); let v = net.cat(sh1, lbw);
            let cs = [net.new_node(b'L', None, 0), net.new_node(b'L', None, 0)];
            let fs = [net.new_node(b'P', Some(p), v), net.new_node(b'N', Some(p), v)];
            for k in 0..2 { arcs.push(((cs[k], 0), r[k], w)); arcs.push((l[k], (fs[k], 0), 0)); for t in 0..2 { arcs.push(((fs[k], (t + 1) as u8), (cs[t], (k + 1) as u8), 0)); } }
        }
        net.splice(Some(&mut eng), arcs, false);
        net.steps += 1;
    }
    let w_table = eng.cache.values().map(|v| v.len()).max().unwrap_or(0);
    let w_fg = eng.fg_cache.values().map(|v| v.len()).max().unwrap_or(0);
    let w_be = eng.band_eval_cache.values().map(|v| v.len()).max().unwrap_or(0);
    let w_h7 = w_table.max(w_fg).max(w_be);
    RunRes {
        name: name.to_string(), family, sched: sched.name().into(), ast: ast_size(tm),
        u: net.steps, pn: net.pn_steps, comm: net.comm_hits, w_h7, w_table, w_fg, w_be,
        ops_h7: eng.ops_h7, cert_ops: eng.cert_ops, total_calls: eng.total_calls, max_1q_ops: eng.max_1q_ops,
        route_hits: eng.band_route_hits, memo_hits: eng.band_memo_hits, clamps: net.clamps,
        max_canon_fgl: eng.max_canon_fgl, aborted: eng.aborted, pn_hash: net.pn_hash,
        term_db: if keep_db { term_to_py_string(tm) } else { String::new() },
    }
}

// =============================================================================
// 5. EVOLUTIONARY SIEGE DRIVER (`3,000` EVO + `500` RANDOM = `3,500` CANDIDATES!)
// =============================================================================

struct XorShift64(u64);
impl XorShift64 {
    fn new(seed: u64) -> Self { XorShift64(if seed == 0 { 0x9E3779B97F4A7C15 } else { seed }) }
    fn next_u64(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn gen(&mut self, n: usize) -> usize { (self.next_u64() as usize) % n }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct H7Genome { family: u8, sched: u8, k: u8, s: u8, n_conj: u8, aux1: u8, gkind: u8, trig: u8, wrap: u8 }

fn build_genome(g: &H7Genome) -> (String, Term) {
    let base = match g.family % 10 {
        0 => fam0_tinychurch_overlap(g.k % 4, g.s, g.aux1, g.gkind, (g.n_conj % 4) as u32),
        1 => fam1_openbox_v1_v3(g.k.clamp(2, 8) as u32, g.s.clamp(2, 6) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        2 => fam2_lb2_blockedg_overlap(g.k.clamp(2, 7) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.trig),
        3 => fam3_cpb_attack(g.k.clamp(2, 7) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        4 => fam4_strad_c3_overlap(g.k.clamp(2, 7) as u32, g.s.clamp(2, 5) as u32, (1 + g.n_conj % 3) as u32, g.aux1, g.gkind, g.trig),
        5 => fam5_bflw_bouncing(g.k.clamp(2, 6) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
        6 => fam6_tinychurch_mixed_dbl(g.k % 4, g.s, g.gkind, (g.n_conj % 4) as u32),
        7 => fam7_nonperiodic_outer(g.k.clamp(2, 6) as u32, g.s.clamp(2, 5) as u32, (g.n_conj % 4) as u32, g.gkind, g.trig),
        8 => fam8_tinychurch_openbox(g.k % 4, g.s, g.aux1, (g.n_conj % 4) as u32, g.gkind),
        _ => fam9_ss_overlap(g.k.clamp(3, 8) as u32, g.s.clamp(2, 5) as u32, g.aux1, (g.n_conj % 4) as u32, g.gkind, g.trig),
    };
    let tm = match g.wrap % 5 {
        0 => base,
        1 => app(comb_d(), base),
        2 => app(make_liftband2_inline(&base), comb_i()),
        3 => k_ret(2, &base),
        _ => app(comb_c2(), base),
    };
    let nm = format!("h7_f{}_s{}_k{}p{}_c{}a{}g{}t{}w{}", g.family, g.sched, g.k, g.s, g.n_conj, g.aux1, g.gkind, g.trig, g.wrap);
    (nm, tm)
}

fn rand_genome(rng: &mut XorShift64) -> H7Genome {
    H7Genome {
        family: rng.gen(10) as u8, sched: rng.gen(4) as u8,
        k: (2 + rng.gen(7)) as u8, s: (2 + rng.gen(5)) as u8,
        n_conj: rng.gen(4) as u8, aux1: rng.gen(4) as u8, gkind: rng.gen(6) as u8,
        trig: rng.gen(5) as u8, wrap: rng.gen(5) as u8,
    }
}
fn mutate_genome(rng: &mut XorShift64, g: &H7Genome) -> H7Genome {
    let mut ng = g.clone();
    let flips = 1 + rng.gen(2);
    for _ in 0..flips {
        match rng.gen(9) {
            0 => ng.family = rng.gen(10) as u8,
            1 => ng.sched = rng.gen(4) as u8,
            2 => ng.k = (2 + rng.gen(7)) as u8,
            3 => ng.s = (2 + rng.gen(5)) as u8,
            4 => ng.n_conj = rng.gen(4) as u8,
            5 => ng.aux1 = rng.gen(4) as u8,
            6 => ng.gkind = rng.gen(6) as u8,
            7 => ng.trig = rng.gen(5) as u8,
            _ => ng.wrap = rng.gen(5) as u8,
        }
    }
    ng
}

fn build_random_atom_ast(rng: &mut XorShift64, idx: usize) -> (String, Term) {
    let atoms = [
        comb_c2(), comb_c3(), comb_l_op(), comb_exp(), comb_fc(), comb_d(), comb_i(),
        comb_bump_bf1(), comb_bump_bf2(), comb_bump_bf1_inv(), comb_bouncing_a(), comb_bouncing_b(),
        make_strad_bump(&comb_bump_bf1(), 2), make_liftband2_inline(&comb_bump_bf1()), comb_ut_s509(),
    ];
    let mut t = atoms[rng.gen(atoms.len())].clone();
    let n_apps = 4 + rng.gen(8);
    for _ in 0..n_apps {
        let a = atoms[rng.gen(atoms.len())].clone();
        t = if rng.gen(3) == 0 { app(a, t) } else { app(t, a) };
    }
    let body = app(comb_d(), lam(app(lift_db(&comb_d(), 1), app(lift_db(&t, 1), Term::Var(0)))));
    (format!("h7_rnd_{}", idx), body)
}

fn json_esc(s: &str) -> String { s.replace('\\', "\\\\").replace('"', "\\\"") }
fn res_to_json(r: &RunRes) -> String {
    let ops_u = (r.ops_h7 as f64) / (r.u.max(1) as f64);
    let calls_u = (r.total_calls as f64) / (r.u.max(1) as f64);
    format!(
        "{{\"name\":\"{}\",\"family\":{},\"sched\":\"{}\",\"ast\":{},\"u\":{},\"pn\":{},\"comm\":{},\"W_h7\":{},\"W_table\":{},\"W_fg\":{},\"W_be\":{},\"ops_h7\":{},\"cert_ops\":{},\"total_calls\":{},\"ops_per_u\":{:.2},\"calls_per_u\":{:.2},\"max_1q_ops\":{},\"route_hits\":{},\"memo_hits\":{},\"clamps\":{},\"max_canon_fgl\":{},\"aborted\":{},\"pn_hash\":\"{:016x}\",\"term_db\":\"{}\"}}",
        json_esc(&r.name), r.family, r.sched, r.ast, r.u, r.pn, r.comm,
        r.w_h7, r.w_table, r.w_fg, r.w_be, r.ops_h7, r.cert_ops, r.total_calls, ops_u, calls_u,
        r.max_1q_ops, r.route_hits, r.memo_hits, r.clamps, r.max_canon_fgl, r.aborted, r.pn_hash, json_esc(&r.term_db)
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let out_path = if args.len() > 1 { args[1].clone() } else { "rust_h7_evo_siege.json".to_string() };
    let lock_sched: Option<u8> = if args.len() > 2 {
        match args[2].as_str() {
            "fifo" => Some(0),
            "lifo" => Some(1),
            "outer" => Some(2),
            "se_dpn" => Some(3),
            _ => None,
        }
    } else { None };
    let n_evo: usize = if args.len() > 3 { args[3].parse().unwrap_or(3000) } else { 3000 };
    let n_rnd: usize = if args.len() > 4 { args[4].parse().unwrap_or(500) } else { 500 };
    let t0 = Instant::now();
    let seed = 0x6967_3007_FEED_CAFEu64 ^ ((lock_sched.unwrap_or(99) as u64) * 0x9E3779B97F4A7C15);
    let mut rng = XorShift64::new(seed);
    let mut seen: HashSet<H7Genome> = HashSet::with_capacity(4096);
    let mut elite_w: Vec<(H7Genome, RunRes)> = Vec::new();
    let mut elite_q1: Vec<(H7Genome, RunRes)> = Vec::new();
    let mut elite_ops: Vec<(H7Genome, RunRes)> = Vec::new();

    let mut fam_max_w = [0usize; 11];
    let mut fam_max_wt = [0usize; 11];
    let mut fam_max_q1 = [0u64; 11];
    let mut fam_max_ops_u = [0.0f64; 11];
    let mut fam_counts = [0usize; 11];
    let mut fam_w40_cnt = [0usize; 11];
    let mut fam_aborted_cnt = [0usize; 11];

    let mut sched_max_w: HashMap<String, usize> = HashMap::new();
    let mut sched_max_wt: HashMap<String, usize> = HashMap::new();
    let mut sched_max_q1: HashMap<String, u64> = HashMap::new();
    let mut sched_max_ops_u: HashMap<String, f64> = HashMap::new();
    let mut sched_aborted: HashMap<String, usize> = HashMap::new();
    let mut sched_top_w: HashMap<String, RunRes> = HashMap::new();
    let mut sched_top_q1: HashMap<String, RunRes> = HashMap::new();

    let max_steps = 800usize;
    let op_cap = 100_000u64;

    println!("[Track 69G3 Rust -O3 Hybrid H7 Siege] Launching {} evo + {} rnd closed-UTLC attacks (lock_sched={:?})...", n_evo, n_rnd, lock_sched);

    let mut eval_count = 0usize;
    for step in 0..n_evo {
        let g = loop {
            let mut cand = if step < 300 || (elite_w.is_empty() && elite_q1.is_empty()) || rng.gen(5) == 0 {
                rand_genome(&mut rng)
            } else {
                let pick = rng.gen(3);
                if pick == 0 && !elite_w.is_empty() { let idx = rng.gen(elite_w.len()); mutate_genome(&mut rng, &elite_w[idx].0) }
                else if pick == 1 && !elite_q1.is_empty() { let idx = rng.gen(elite_q1.len()); mutate_genome(&mut rng, &elite_q1[idx].0) }
                else if !elite_ops.is_empty() { let idx = rng.gen(elite_ops.len()); mutate_genome(&mut rng, &elite_ops[idx].0) }
                else { rand_genome(&mut rng) }
            };
            if let Some(ls) = lock_sched { cand.sched = ls; }
            if seen.insert(cand.clone()) { break cand; }
        };
        let (nm, tm) = build_genome(&g);
        let sc = Sched::from_u8(g.sched);
        let mut r = eval_h7_rust(&nm, g.family, &tm, sc, max_steps, op_cap, false);
        eval_count += 1;

        let f = (g.family % 10) as usize;
        fam_counts[f] += 1;
        if r.w_h7 > fam_max_w[f] { fam_max_w[f] = r.w_h7; }
        if r.w_table > fam_max_wt[f] { fam_max_wt[f] = r.w_table; }
        if r.max_1q_ops > fam_max_q1[f] { fam_max_q1[f] = r.max_1q_ops; }
        if r.w_h7 >= 40 { fam_w40_cnt[f] += 1; }
        if r.aborted { fam_aborted_cnt[f] += 1; }
        let ou = (r.ops_h7 as f64) / (r.u.max(1) as f64);
        if ou > fam_max_ops_u[f] { fam_max_ops_u[f] = ou; }

        let sw = sched_max_w.entry(r.sched.clone()).or_insert(0);
        if r.w_h7 > *sw { *sw = r.w_h7; let mut rc = r.clone(); rc.term_db = term_to_py_string(&tm); sched_top_w.insert(r.sched.clone(), rc); }
        let swt = sched_max_wt.entry(r.sched.clone()).or_insert(0);
        if r.w_table > *swt { *swt = r.w_table; }
        let sq = sched_max_q1.entry(r.sched.clone()).or_insert(0);
        if r.max_1q_ops > *sq { *sq = r.max_1q_ops; let mut rc = r.clone(); rc.term_db = term_to_py_string(&tm); sched_top_q1.insert(r.sched.clone(), rc); }
        let sou = sched_max_ops_u.entry(r.sched.clone()).or_insert(0.0);
        if ou > *sou { *sou = ou; }
        if r.aborted { *sched_aborted.entry(r.sched.clone()).or_insert(0) += 1; }

        let keep_w = elite_w.len() < 25 || r.w_h7 >= elite_w.last().unwrap().1.w_h7;
        let keep_q = elite_q1.len() < 25 || r.max_1q_ops >= elite_q1.last().unwrap().1.max_1q_ops;
        let keep_o = elite_ops.len() < 25 || ou >= (elite_ops.last().unwrap().1.ops_h7 as f64) / (elite_ops.last().unwrap().1.u.max(1) as f64);
        if keep_w || keep_q || keep_o { r.term_db = term_to_py_string(&tm); }
        if keep_w {
            elite_w.push((g.clone(), r.clone()));
            elite_w.sort_by(|a, b| b.1.w_h7.cmp(&a.1.w_h7).then_with(|| b.1.max_1q_ops.cmp(&a.1.max_1q_ops)));
            elite_w.truncate(25);
        }
        if keep_q {
            elite_q1.push((g.clone(), r.clone()));
            elite_q1.sort_by(|a, b| b.1.max_1q_ops.cmp(&a.1.max_1q_ops).then_with(|| b.1.w_h7.cmp(&a.1.w_h7)));
            elite_q1.truncate(25);
        }
        if keep_o {
            elite_ops.push((g.clone(), r));
            elite_ops.sort_by(|a, b| {
                let oa = (a.1.ops_h7 as f64) / (a.1.u.max(1) as f64);
                let ob = (b.1.ops_h7 as f64) / (b.1.u.max(1) as f64);
                ob.partial_cmp(&oa).unwrap_or(std::cmp::Ordering::Equal)
            });
            elite_ops.truncate(25);
        }
        if (step + 1) % 600 == 0 {
            let bw = elite_w.first().map(|x| x.1.w_h7).unwrap_or(0);
            let bq = elite_q1.first().map(|x| x.1.max_1q_ops).unwrap_or(0);
            let bo = elite_ops.first().map(|x| (x.1.ops_h7 as f64) / (x.1.u.max(1) as f64)).unwrap_or(0.0);
            println!("  [evo {:4}/{}] elapsed={:.1}s | best_W_h7={} | best_1q_ops={} | best_ops/u={:.1} | aborted={}",
                     step + 1, n_evo, t0.elapsed().as_secs_f64(), bw, bq, bo, fam_aborted_cnt.iter().sum::<usize>());
        }
    }

    let mut rnd_seen: HashSet<String> = HashSet::new();
    for i in 0..n_rnd {
        let (nm, tm) = loop {
            let (n, t) = build_random_atom_ast(&mut rng, i);
            let s = term_to_py_string(&t);
            if rnd_seen.insert(s) { break (n, t); }
        };
        let sc = Sched::from_u8(lock_sched.unwrap_or((i % 4) as u8));
        let r = eval_h7_rust(&nm, 10, &tm, sc, 500, 50_000, false);
        eval_count += 1;
        fam_counts[10] += 1;
        if r.w_h7 > fam_max_w[10] { fam_max_w[10] = r.w_h7; }
        if r.w_table > fam_max_wt[10] { fam_max_wt[10] = r.w_table; }
        if r.max_1q_ops > fam_max_q1[10] { fam_max_q1[10] = r.max_1q_ops; }
        if r.w_h7 >= 40 { fam_w40_cnt[10] += 1; }
        if r.aborted { fam_aborted_cnt[10] += 1; *sched_aborted.entry(r.sched.clone()).or_insert(0) += 1; }
        let ou = (r.ops_h7 as f64) / (r.u.max(1) as f64);
        if ou > fam_max_ops_u[10] { fam_max_ops_u[10] = ou; }
        let sw = sched_max_w.entry(r.sched.clone()).or_insert(0); if r.w_h7 > *sw { *sw = r.w_h7; }
        let sq = sched_max_q1.entry(r.sched.clone()).or_insert(0); if r.max_1q_ops > *sq { *sq = r.max_1q_ops; }
    }

    let elapsed = t0.elapsed().as_secs_f64();
    println!("[Track 69G3 Rust -O3 Hybrid H7 Siege] DONE: {} unique closed-UTLC candidates in {:.2}s!", eval_count, elapsed);
    for f in 0..=10 {
        println!("  Fam {:2}: n={:4} max_W7={:4} (Wt={:4}) max_1q={:6} W>=40={:4} aborted={:4} max_ops/u={:7.1}",
                 f, fam_counts[f], fam_max_w[f], fam_max_wt[f], fam_max_q1[f], fam_w40_cnt[f], fam_aborted_cnt[f], fam_max_ops_u[f]);
    }
    println!("  Per-Schedule Summary:");
    for sc in ["fifo", "se_dpn", "lifo", "outer"] {
        println!("    [{:6}]: max_W7={:4} (Wt={:4}) max_1q={:6} max_ops/u={:7.1} aborted={}",
                 sc, sched_max_w.get(sc).copied().unwrap_or(0), sched_max_wt.get(sc).copied().unwrap_or(0),
                 sched_max_q1.get(sc).copied().unwrap_or(0), sched_max_ops_u.get(sc).copied().unwrap_or(0.0),
                 sched_aborted.get(sc).copied().unwrap_or(0));
    }

    let file = File::create(&out_path).expect("create json");
    let mut w = BufWriter::new(file);
    writeln!(w, "{{").unwrap();
    writeln!(w, "  \"total_unique_candidates\": {},", eval_count).unwrap();
    writeln!(w, "  \"n_evo\": {}, \"n_rnd\": {}, \"wall_s\": {:.3},", n_evo, n_rnd, elapsed).unwrap();
    writeln!(w, "  \"max_W_h7_overall\": {},", fam_max_w.iter().max().copied().unwrap_or(0)).unwrap();
    writeln!(w, "  \"max_1q_ops_overall\": {},", fam_max_q1.iter().max().copied().unwrap_or(0)).unwrap();
    writeln!(w, "  \"total_W_ge_40\": {},", fam_w40_cnt.iter().sum::<usize>()).unwrap();
    writeln!(w, "  \"total_aborted_opcap\": {},", fam_aborted_cnt.iter().sum::<usize>()).unwrap();
    writeln!(w, "  \"per_sched_summary\": {{").unwrap();
    let scs = ["fifo", "se_dpn", "lifo", "outer"];
    for (idx, sc) in scs.iter().enumerate() {
        let comma = if idx + 1 < scs.len() { "," } else { "" };
        writeln!(w, "    \"{}\": {{\"max_W_h7\":{},\"max_W_table\":{},\"max_1q_ops\":{},\"max_ops_per_u\":{:.2},\"aborted\":{}}}{}",
                 sc, sched_max_w.get(*sc).copied().unwrap_or(0), sched_max_wt.get(*sc).copied().unwrap_or(0),
                 sched_max_q1.get(*sc).copied().unwrap_or(0), sched_max_ops_u.get(*sc).copied().unwrap_or(0.0),
                 sched_aborted.get(*sc).copied().unwrap_or(0), comma).unwrap();
    }
    writeln!(w, "  }},").unwrap();
    writeln!(w, "  \"family_summary\": [").unwrap();
    for f in 0..=10 {
        let comma = if f < 10 { "," } else { "" };
        writeln!(w, "    {{\"family\":{},\"count\":{},\"max_W_h7\":{},\"max_W_table\":{},\"max_1q_ops\":{},\"w_ge_40\":{},\"aborted\":{},\"max_ops_per_u\":{:.2}}}{}",
                 f, fam_counts[f], fam_max_w[f], fam_max_wt[f], fam_max_q1[f], fam_w40_cnt[f], fam_aborted_cnt[f], fam_max_ops_u[f], comma).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"per_sched_top_W\": {{").unwrap();
    for (idx, sc) in scs.iter().enumerate() {
        let comma = if idx + 1 < scs.len() { "," } else { "" };
        if let Some(r) = sched_top_w.get(*sc) { writeln!(w, "    \"{}\": {}{}", sc, res_to_json(r), comma).unwrap(); }
        else { writeln!(w, "    \"{}\": null{}", sc, comma).unwrap(); }
    }
    writeln!(w, "  }},").unwrap();
    writeln!(w, "  \"per_sched_top_1q\": {{").unwrap();
    for (idx, sc) in scs.iter().enumerate() {
        let comma = if idx + 1 < scs.len() { "," } else { "" };
        if let Some(r) = sched_top_q1.get(*sc) { writeln!(w, "    \"{}\": {}{}", sc, res_to_json(r), comma).unwrap(); }
        else { writeln!(w, "    \"{}\": null{}", sc, comma).unwrap(); }
    }
    writeln!(w, "  }},").unwrap();
    writeln!(w, "  \"top15_by_W_h7\": [").unwrap();
    let n1 = elite_w.len().min(15);
    for (idx, (_, r)) in elite_w.iter().take(n1).enumerate() {
        let comma = if idx + 1 < n1 { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), comma).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"top15_by_1q_ops\": [").unwrap();
    let n2 = elite_q1.len().min(15);
    for (idx, (_, r)) in elite_q1.iter().take(n2).enumerate() {
        let comma = if idx + 1 < n2 { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), comma).unwrap();
    }
    writeln!(w, "  ],").unwrap();
    writeln!(w, "  \"top15_by_ops_per_u\": [").unwrap();
    let n3 = elite_ops.len().min(15);
    for (idx, (_, r)) in elite_ops.iter().take(n3).enumerate() {
        let comma = if idx + 1 < n3 { "," } else { "" };
        writeln!(w, "    {}{}", res_to_json(r), comma).unwrap();
    }
    writeln!(w, "  ]").unwrap();
    writeln!(w, "}}").unwrap();
    w.flush().unwrap();
    println!("Saved: {}", out_path);
}
