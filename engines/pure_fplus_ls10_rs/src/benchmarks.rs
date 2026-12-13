//! Sprint 10–16 canonical torture benchmark term constructors (including `LM_B_8`).

use std::collections::HashMap;

use crate::term::{parse_named, TermArena, TermId};

pub fn std_env(arena: &mut TermArena) -> HashMap<String, TermId> {
    let mut env = HashMap::new();
    let empty = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λx. x", &empty).unwrap());
    env.insert("K".into(), parse_named(arena, "λx y. x", &empty).unwrap());
    env.insert("S".into(), parse_named(arena, "λx y z. x z (y z)", &empty).unwrap());
    env.insert("SUCC".into(), parse_named(arena, "λn f x. f (n f x)", &empty).unwrap());
    env.insert("PLUS".into(), parse_named(arena, "λm n f x. m f (n f x)", &empty).unwrap());
    env.insert("MUL".into(), parse_named(arena, "λm n f. m (n f)", &empty).unwrap());
    env.insert("MULT".into(), parse_named(arena, "λm n f x. m (n f) x", &empty).unwrap());
    env.insert(
        "PRED".into(),
        parse_named(arena, "λn f x. n (λg h. h (g f)) (λu. x) (λu. u)", &empty).unwrap(),
    );
    for i in 0..10 {
        env.insert(format!("C{}", i), arena.church(i));
    }
    env
}

pub fn make_c2_tower(arena: &mut TermArena, k: usize) -> TermId {
    let c2 = arena.church(2);
    let mut cur = c2;
    for _ in 1..k {
        let next = arena.church(2);
        cur = arena.app(cur, next);
    }
    cur
}

/// `LM_B_n = (C_n C_2 (λx. x I) I)` — classic Lamping-Mairson tower benchmark (normalizes to `I`).
pub fn make_lm_b(arena: &mut TermArena, n: usize) -> TermId {
    let env = std_env(arena);
    let cn = arena.church(n);
    let c2 = env["C2"];
    let i_term = env["I"];
    let a_coerc = parse_named(arena, "λx. x I", &env).unwrap();
    let t1 = arena.app(cn, c2);
    let t2 = arena.app(t1, a_coerc);
    arena.app(t2, i_term)
}

pub fn make_dist_k(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let inner = "((λv2.λv3.λv4.v2 (v3 v4)) v0 v0 \
        ((λv2.v2 ((λv3.v3 (λv4.(λv5.λv6.v5 (λv7.v5 (v7 v6))) v2 (v1 v4))) (v0 v2))) (v0 v1)))";
    let mut body = inner.to_string();
    for _ in 0..k {
        body = format!("(v0 {})", body);
    }
    let s = format!(
        "(λv0.λv1.{}) (λv0.λv1.λv2.v0 (v0 v1) (λv3.v0 v2 v3)) (λv0.λv1.v0 v1) \
         (λv0.(λv1.λv2.v1 (v1 (v1 v2))) (v0 (v0 v0)) v0)",
        body
    );
    parse_named(arena, &s, &empty).unwrap()
}

pub fn make_ls_btree(arena: &mut TermArena, n: usize) -> TermId {
    let empty = HashMap::new();
    let cn = arena.church(n);
    let step = parse_named(arena, "λf x y. f (f x) (λz. f y z)", &empty).unwrap();
    let base = parse_named(arena, "λa b. a b", &empty).unwrap();
    let a1 = arena.app(cn, step);
    arena.app(a1, base)
}

pub fn make_unsafe_ls_btree_v1(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let ck = arena.church(k);
    let step = parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap();
    let base = parse_named(arena, "λa b. a b", &empty).unwrap();
    let a1 = arena.app(ck, step);
    arena.app(a1, base)
}

pub fn make_evo_cubic_chain(arena: &mut TermArena, k: usize, with_self_app: bool) -> TermId {
    let empty = HashMap::new();
    let step = "λf x y. (λg. (λw. g w) (g x) (λz. z)) (λa b. f a b)";
    let base = "λa b. a b";
    let mut body = "v1".to_string();
    for _ in 0..k {
        body = format!("(v0 {})", body);
    }
    if with_self_app {
        body = format!("(λh. h h (λz. z)) {}", body);
    }
    let s = format!("(λv0 v1. {}) ({}) ({})", body, step, base);
    parse_named(arena, &s, &empty).unwrap()
}

pub fn make_g_l(arena: &mut TermArena, l: usize) -> TermId {
    let env = std_env(arena);
    let c2 = env["C2"];
    let succ = env["SUCC"];
    let mul = env["MUL"];
    let mut t = c2;
    for _ in 0..l {
        let m1 = arena.app(mul, c2);
        let m2 = arena.app(m1, t);
        t = arena.app(succ, m2);
    }
    let f1 = parse_named(arena, "(λn. SUCC (n n)) MUL", &env).unwrap();
    let a1 = arena.app(f1, t);
    let xx = parse_named(arena, "λx. x x", &env).unwrap();
    let a2 = arena.app(xx, a1);
    let head = parse_named(arena, "λn. n (n n) n", &env).unwrap();
    arena.app(head, a2)
}

pub fn make_evo_1034(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let s = "(λv0.λv1.λv2.(λv3.λv4.λv5.v4 (v3 v4 v5)) (v2 (λv3.λv4.v3 v4 v4))) \
        ((λv0.v0 ((λv1.λv2.λv3.v1 (v2 v3)) v0)) ((λv0.(λv1.λv2.λv3.v2 (v1 v2 v3)) (v0 v0)) \
        (λv0.λv1.λv2.v0 (v1 v2)) ((λv0.λv1.λv2.v1 (v0 v1 v2)) \
        (λv0.λv1.v0 (v0 (v0 v1))) (λv0.λv1.v0 (v0 v1))))) \
        (λv0.λv1.(λv2.λv3.λv4.λv5.λv6.v5 (λv7.v5 (λv8.v6 (λv9.v7 (λv10.v8 (v9 v10)))))) \
        (λv2.v1 v2)) (λv0.λv1.v1 (v0 v1))";
    parse_named(arena, s, &empty).unwrap()
}

pub fn make_barrington_4wire_cvp(arena: &mut TermArena, d: usize) -> TermId {
    fn compose(p: [usize; 5], q: [usize; 5]) -> [usize; 5] {
        [p[q[0]], p[q[1]], p[q[2]], p[q[3]], p[q[4]]]
    }
    fn inv(p: [usize; 5]) -> [usize; 5] {
        let mut r = [0; 5];
        for i in 0..5 {
            r[p[i]] = i;
        }
        r
    }
    fn is_even(p: [usize; 5]) -> bool {
        let mut cnt = 0;
        for i in 0..5 {
            for j in (i + 1)..5 {
                if p[i] > p[j] {
                    cnt += 1;
                }
            }
        }
        cnt % 2 == 0
    }
    fn order(p: [usize; 5]) -> usize {
        let mut cur = p;
        for k in 1..10 {
            if cur == [0, 1, 2, 3, 4] {
                return k;
            }
            cur = compose(cur, p);
        }
        0
    }
    fn all_perms() -> Vec<[usize; 5]> {
        let mut out = Vec::new();
        let mut a = [0usize, 1, 2, 3, 4];
        fn gen(k: usize, a: &mut [usize; 5], out: &mut Vec<[usize; 5]>) {
            if k == 5 {
                out.push(*a);
                return;
            }
            for i in k..5 {
                a.swap(k, i);
                gen(k + 1, a, out);
                a.swap(k, i);
            }
        }
        gen(0, &mut a, &mut out);
        out.sort();
        out
    }

    let a5: Vec<[usize; 5]> = all_perms().into_iter().filter(|&p| is_even(p)).collect();
    let five_cycles: Vec<[usize; 5]> = a5.iter().copied().filter(|&p| order(p) == 5).collect();
    let a_p = [1, 2, 3, 4, 0];
    let e_p = [0, 1, 2, 3, 4];
    let mut found = None;
    for &b_p in &five_cycles {
        let c = compose(compose(compose(a_p, b_p), inv(a_p)), inv(b_p));
        if order(c) == 5 {
            let u = a5.iter().copied().find(|&x| compose(compose(x, c), inv(x)) == a_p);
            let v = a5.iter().copied().find(|&x| compose(compose(x, c), inv(x)) == b_p);
            if let (Some(u_p), Some(v_p)) = (u, v) {
                found = Some((c, u_p, v_p));
                break;
            }
        }
    }
    let (c_p, u_p, v_p) = found.unwrap();
    let perm_term = |arena: &mut TermArena, p: [usize; 5]| -> TermId {
        let empty = HashMap::new();
        let s = format!(
            "λp x0 x1 x2 x3 x4. p x{} x{} x{} x{} x{}",
            p[0], p[1], p[2], p[3], p[4]
        );
        parse_named(arena, &s, &empty).unwrap()
    };

    let mut env = HashMap::new();
    let empty = HashMap::new();
    env.insert("PE".into(), perm_term(arena, e_p));
    env.insert("PC".into(), perm_term(arena, c_p));
    env.insert("PCi".into(), perm_term(arena, inv(c_p)));
    env.insert("PU".into(), perm_term(arena, u_p));
    env.insert("PUi".into(), perm_term(arena, inv(u_p)));
    env.insert("PV".into(), perm_term(arena, v_p));
    env.insert("PVi".into(), perm_term(arena, inv(v_p)));
    env.insert("E0".into(), parse_named(arena, "λx0 x1 x2 x3 x4. x0", &empty).unwrap());
    env.insert("PAIR".into(), parse_named(arena, "λx y k. k x y", &empty).unwrap());

    let t = parse_named(arena, "λx p. PU (x (PUi p))", &env).unwrap();
    env.insert("CONJU".into(), t);
    let t = parse_named(arena, "λy p. PV (y (PVi p))", &env).unwrap();
    env.insert("CONJV".into(), t);
    let t = parse_named(arena, "PAIR PE PE", &env).unwrap();
    env.insert("P_PE".into(), t);
    let t = parse_named(arena, "PAIR PC PCi", &env).unwrap();
    env.insert("P_PC".into(), t);
    let t = parse_named(
        arena,
        "λa. a (λx xi. PAIR (λp. PC (xi p)) (λp. x (PCi p)))",
        &env,
    )
    .unwrap();
    env.insert("P_NOT".into(), t);
    let t = parse_named(
        arena,
        "λa b. a (λx xi. b (λy yi. \
         (λux uxi vy vyi. PAIR \
         (λp. ux (vy (uxi (vyi p)))) \
         (λp. vy (ux (vyi (uxi p))))) \
         (CONJU x) (CONJU xi) (CONJV y) (CONJV yi)))",
        &env,
    )
    .unwrap();
    env.insert("P_AND".into(), t);
    let t = parse_named(arena, "λa b. P_NOT (P_AND (P_NOT a) (P_NOT b))", &env).unwrap();
    env.insert("P_OR".into(), t);
    let t = parse_named(arena, "λa. a (λx xi. x E0)", &env).unwrap();
    env.insert("P_READ".into(), t);

    let mut s = format!("P_READ a{}", d);
    for i in (1..=d).rev() {
        s = format!(
            "(λa{i} b{i} c{i} d{i}. {s}) \
             (P_AND a{p} c{p}) (P_OR b{p} (P_NOT d{p})) \
             (P_OR a{p} b{p}) (P_AND c{p} d{p})",
            i = i,
            p = i - 1,
            s = s
        );
    }
    s = format!("(λa0 b0 c0 d0. {}) P_PC P_PE P_PC P_PC", s);
    parse_named(arena, &s, &env).unwrap()
}

/// `Omega = (λx. x x) (λy. y y)` (Track 2 Theorem T2.3: exact 8-node O(1) HYB loop!).
pub fn make_omega(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    parse_named(arena, "(λx. x x) (λy. y y)", &empty).unwrap()
}

/// Track 3 Theorem 1.3 linear-step 2^{Θ(u)} coordinate bomb:
/// `RC2^k_NOT_C2g := C2 (R_{C2}^k(NOT_lin) P_mix) X_self`
/// Exact Pure-$F^+$ `max_bit_len = 3 * 2^k + k + 3` in `u = 13k + 56, dc = 4`!
pub fn make_rc2_not_c2g(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let c2 = arena.church(2);
    let not_lin = parse_named(arena, "λp x0 x1. p x1 x0", &empty).unwrap();
    let p_mix = parse_named(arena, "λa b. a (b a)", &empty).unwrap();
    let x_self = parse_named(arena, "λx. x x", &empty).unwrap();
    let mut cur = not_lin;
    for _ in 0..k {
        let c2_i = arena.church(2);
        cur = arena.app(c2_i, cur);
    }
    let a1 = arena.app(cur, p_mix);
    let a2 = arena.app(c2, a1);
    arena.app(a2, x_self)
}

/// Hybrid EAL + Higher-Order benchmark `pair(BarrA5_CVP(d), C2^k I)` for Per-Origin Rule M!
pub fn make_mixed_barr_c2(arena: &mut TermArena, d: usize, k: usize) -> TermId {
    let empty = HashMap::new();
    let pair = parse_named(arena, "λx y p. p x y", &empty).unwrap();
    let i_term = parse_named(arena, "λx. x", &empty).unwrap();
    let barr = make_barrington_4wire_cvp(arena, d);
    let c2k = make_c2_tower(arena, k);
    let c2k_i = arena.app(c2k, i_term);
    let p1 = arena.app(pair, barr);
    arena.app(p1, c2k_i)
}

/// Track 3 / Track 19A `MultiQuery_Term(k)` — explicit Bit-SLP $\Omega(u^2)$ killer
/// shattered to $\Theta(u)$ by `Pow(R, e)` + `Repeat` orbit-jump!
pub fn make_multiquery(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let c2 = arena.church(2);
    let not_lin = parse_named(arena, "λp x0 x1. p x1 x0", &empty).unwrap();
    let p_mix = parse_named(arena, "λa b. a (b a)", &empty).unwrap();
    let x_self = parse_named(arena, "λx. x x", &empty).unwrap();
    let mut env = HashMap::new();
    env.insert("C2".into(), c2);
    env.insert("XSELF".into(), x_self);
    let step_t = parse_named(
        arena,
        "λnext g out. next (λa b. (λu. g a b) (λr. r)) (λsel. sel out (C2 g XSELF))",
        &env,
    )
    .unwrap();
    let mut rk = not_lin;
    for _ in 0..k {
        let c2_i = arena.church(2);
        rk = arena.app(c2_i, rk);
    }
    let g_tm = arena.app(rk, p_mix);
    let ck = arena.church(k);
    let base_cont = parse_named(arena, "λg out. out", &empty).unwrap();
    let id_t = parse_named(arena, "λz. z", &empty).unwrap();
    let a1 = arena.app(ck, step_t);
    let a2 = arena.app(a1, base_cont);
    let a3 = arena.app(a2, g_tm);
    arena.app(a3, id_t)
}

/// Wall A2 / Mechanism B killer `SqAltF0F1(d)` (non-periodic `F0/F1` squaring DAG, 19.4% true bit flips).
pub fn make_sq_alt_f0f1(arena: &mut TermArena, d: usize) -> TermId {
    let empty = HashMap::new();
    let mut env = HashMap::new();
    env.insert(
        "F0".into(),
        parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert(
        "F1".into(),
        parse_named(arena, "λf x y. (λg. g (λz. g x z) (g y)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert("BASE".into(), parse_named(arena, "λa b. a b", &empty).unwrap());
    env.insert("C2".into(), arena.church(2));
    let mut s = format!("h{} BASE C2 C2", d);
    for i in (1..=d).rev() {
        s = format!("(λh{i}. {s}) (λf. h{p} (F1 (h{p} f)))", i = i, p = i - 1, s = s);
    }
    s = format!("(λh0. {}) F0", s);
    parse_named(arena, &s, &env).unwrap()
}

/// Wall A2 / Mechanism B killer `Comm4_Sq(d)` (4 non-commuting F0..F3 between squares, 20.2% true flips).
pub fn make_comm4_sq(arena: &mut TermArena, d: usize) -> TermId {
    let empty = HashMap::new();
    let mut env = HashMap::new();
    env.insert("BASE2".into(), parse_named(arena, "λa b. a b", &empty).unwrap());
    env.insert("C2".into(), arena.church(2));
    env.insert(
        "F0".into(),
        parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert(
        "F1".into(),
        parse_named(arena, "λf x y. (λg. g (λz. g x z) (g y)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert(
        "F2".into(),
        parse_named(
            arena,
            "λf x y. (λg. g (g (λz. x z)) (λw. g y w)) (λa b. f a b)",
            &empty,
        )
        .unwrap(),
    );
    env.insert(
        "F3".into(),
        parse_named(
            arena,
            "λf x y. (λg. g (λz. g x z) (λw. g (g y) w)) (λa b. f a b)",
            &empty,
        )
        .unwrap(),
    );
    let mut s = format!("h{} BASE2 C2 C2", d);
    for i in (1..=d).rev() {
        s = format!(
            "(λh{i}. {s}) (λf. F0 (h{p} (F1 (h{p} (F2 (h{p} (F3 (h{p} f))))))))",
            i = i,
            p = i - 1,
            s = s
        );
    }
    s = format!("(λh0. {}) F0", s);
    parse_named(arena, &s, &env).unwrap()
}

/// Closed-λ Dead-Fan Lazy-vs-Eager Benchmark Family (`DeadFan_k`).
pub fn make_dead_fan(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let chain_len = 2 * k.max(1);

    let mut lam_binders = String::new();
    let mut app_args = String::new();
    let mut chain_body_v = String::from("v");
    let mut chain_body_res = String::from("((λp. K (p");
    for i in 0..chain_len {
        lam_binders.push_str(&format!("u{} ", i));
        app_args.push_str(" I");
        chain_body_v = format!("(u{} {})", i, chain_body_v);
    }
    chain_body_res.push_str(&app_args);
    chain_body_res.push_str(") (p");
    chain_body_res.push_str(&app_args);
    chain_body_res.push_str(")) t)");
    for i in (0..chain_len).rev() {
        chain_body_res = format!("(u{} {})", i, chain_body_res);
    }

    let mut env = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λx. x", &empty).unwrap());
    env.insert("K".into(), parse_named(arena, "λx y. x", &empty).unwrap());
    env.insert("C2".into(), arena.church(2));
    env.insert(
        "F0".into(),
        parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert(
        "F1".into(),
        parse_named(arena, "λf x y. (λg. g (λz. g x z) (g y)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert("BASE".into(), parse_named(arena, "λa b. a b", &empty).unwrap());

    let f_step_src = format!(
        "λt. λ{binders}. {body}",
        binders = lam_binders.trim_end(),
        body = chain_body_res,
    );
    let f_step = parse_named(arena, &f_step_src, &env).unwrap();
    env.insert("FSTEP".into(), f_step);

    let term_src = format!(
        "λv. ((λh0. (λh1. (λh2. h2 BASE C2 C2 FSTEP (λ{binders}. {body_v}){args}) \
         (λf. h1 (F1 (h1 f)))) (λf. h0 (F1 (h0 f)))) F0)",
        binders = lam_binders.trim_end(),
        body_v = chain_body_v,
        args = app_args,
    );
    parse_named(arena, &term_src, &env).unwrap()
}

/// Track 26E Simply-Typed Non-Unary `Rep` Adversarial Family (`FC{r}_4step`):
/// `FC_r := λf x y. f (C2^r f x) (λz. f y z)` iterated 4 times on `BASE = λa b. a b` and `C2 C2`.
pub fn make_fc_4step(arena: &mut TermArena, r: usize) -> TermId {
    let empty = HashMap::new();
    let mut env = HashMap::new();
    env.insert("BASE".into(), parse_named(arena, "λa b. a b", &empty).unwrap());
    env.insert("C2".into(), arena.church(2));
    let mut c2r_f = String::from("f");
    for _ in 0..r {
        c2r_f = format!("(C2 {})", c2r_f);
    }
    let fc_src = format!("λf x y. f ({} x) (λz. f y z)", c2r_f);
    let fc_id = parse_named(arena, &fc_src, &env).unwrap();
    env.insert("FC".into(), fc_id);
    parse_named(arena, "FC (FC (FC (FC BASE))) C2 C2", &env).unwrap()
}

fn make_bb_src(bstr: &str) -> String {
    let mut left = String::from("(λa. f a)");
    let mut right = String::from("((λu. λq. q) (λr. r))");
    for ch in bstr.chars() {
        left = format!("(I5 {})", left);
        let gad = if ch == '0' { "I4" } else { "I5" };
        right = format!("({} {})", gad, right);
    }
    format!("(λf. {} {})", left, right)
}

fn make_bb68_src(bstr: &str) -> String {
    let mut left = String::from("(λa. f a)");
    let mut right = String::from("((λu. λq. q) (λr. r))");
    for ch in bstr.chars() {
        left = format!("(I8 {})", left);
        let gad = if ch == '0' { "I6" } else { "I8" };
        right = format!("({} {})", gad, right);
    }
    format!("(λf. {} {})", left, right)
}

fn make_bb68_arg_src(bstr: &str, payload: &str) -> String {
    let mut left = String::from("(λa. f a)");
    let mut right = format!("((λu. {}) (λr. r))", payload);
    for ch in bstr.chars() {
        left = format!("(I8 {})", left);
        let gad = if ch == '0' { "I6" } else { "I8" };
        right = format!("({} {})", gad, right);
    }
    format!("(λf. {} {})", left, right)
}

fn track27b_env(arena: &mut TermArena) -> HashMap<String, TermId> {
    let empty = HashMap::new();
    let mut env = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λx. x", &empty).unwrap());
    env.insert("C2".into(), arena.church(2));
    env.insert("C3".into(), arena.church(3));
    env.insert("BASE2".into(), parse_named(arena, "λa b. a b", &empty).unwrap());
    env.insert(
        "F0".into(),
        parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert(
        "F1".into(),
        parse_named(arena, "λf x y. (λg. g (λz. g x z) (g y)) (λa b. f a b)", &empty).unwrap(),
    );
    env.insert(
        "F2".into(),
        parse_named(
            arena,
            "λf x y. (λg. g (g (λz. x z)) (λw. g y w)) (λa b. f a b)",
            &empty,
        )
        .unwrap(),
    );
    env.insert(
        "F3".into(),
        parse_named(
            arena,
            "λf x y. (λg. g (λz. g x z) (λw. g (g y) w)) (λa b. f a b)",
            &empty,
        )
        .unwrap(),
    );
    env.insert(
        "I4".into(),
        parse_named(
            arena,
            "(λtA tB. λx. tA (tB x (λu. u)) (λv. v)) (λx. (λg a. g a) (λy. x)) (λx. (λg a. (λh. h a) g) (λy. x))",
            &empty,
        )
        .unwrap(),
    );
    env.insert(
        "I5".into(),
        parse_named(
            arena,
            "(λtA tB. λx. tB (tA x (λu. u)) (λv. v)) (λx. (λg a. g a) (λy. x)) (λx. (λg a. (λh. h a) g) (λy. x))",
            &empty,
        )
        .unwrap(),
    );
    env.insert(
        "I6".into(),
        parse_named(
            arena,
            "(λt. λx. t (t x (λu. u)) (λv. v)) (λx. (λg a. g a) (λy. x))",
            &empty,
        )
        .unwrap(),
    );
    env.insert(
        "I8".into(),
        parse_named(
            arena,
            "(λf. λx. f (f x)) ((λt. λx. t x (λu. u)) (λx. (λg a. g a) (λy. x)))",
            &empty,
        )
        .unwrap(),
    );
    let b01 = parse_named(arena, &make_bb_src("01"), &env).unwrap();
    let b0101 = parse_named(arena, &make_bb_src("0101"), &env).unwrap();
    let b68 = parse_named(arena, &make_bb68_src("0"), &env).unwrap();
    let b68_01 = parse_named(arena, &make_bb68_src("01"), &env).unwrap();
    let bbase2 = parse_named(arena, &format!("{} (λz. z)", make_bb68_arg_src("0", "BASE2")), &env).unwrap();
    env.insert("B01".into(), b01);
    env.insert("B0101".into(), b0101);
    env.insert("B68".into(), b68);
    env.insert("B68_01".into(), b68_01);
    env.insert("BBASE2".into(), bbase2);
    env
}

/// Track 26D / 27B `Min_B68F0_Lin(k)`: halting closed-UTLC ladder (`B_total = Theta(u^2)`).
pub fn make_min_b68f0_lin(arena: &mut TermArena, k: usize) -> TermId {
    let env = track27b_env(arena);
    let mut body = String::from("I");
    for _ in 0..k {
        body = format!("A ({})", body);
    }
    let src = format!("(λA. ({}) C3 C2) (λf. B68 (F0 f))", body);
    parse_named(arena, &src, &env).unwrap()
}

/// Track 26D / 27B `DoubleConj_m(m)`: halting closed-UTLC ladder (`W_piece = Theta(u^3)`, `B_total = Theta(u^4)`).
pub fn make_double_conj_m(arena: &mut TermArena, alt_m: usize) -> TermId {
    let env = track27b_env(arena);
    let mut body = String::from("f");
    for _ in 0..alt_m {
        body = format!("A (B ({}))", body);
    }
    let core = format!("(λH. H (H BBASE2) C3 C2) (λf. {})", body);
    let src = format!(
        "(λA B. {}) (λf. B68 (F0 (B0101 (F1 f)))) (λf. B68_01 (F2 (B01 (F3 f))))",
        core
    );
    parse_named(arena, &src, &env).unwrap()
}
