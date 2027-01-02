//! Canonical torture benchmark term constructors + `DeadFan_k` + `FC{r}_4step` for `in4in_gpu_slab_rs`.

use std::collections::HashMap;

use crate::term::{parse_named, TermArena, TermId, TermNode};

pub fn std_env(arena: &mut TermArena) -> HashMap<String, TermId> {
    let mut env = HashMap::new();
    let empty = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λx. x", &empty).unwrap());
    env.insert("K".into(), parse_named(arena, "λx y. x", &empty).unwrap());
    env.insert("S".into(), parse_named(arena, "λx y z. x z (y z)", &empty).unwrap());
    env.insert("SUCC".into(), parse_named(arena, "λn f x. f (n f x)", &empty).unwrap());
    env.insert("PLUS".into(), parse_named(arena, "λm n f x. m f (n f x)", &empty).unwrap());
    env.insert("MUL".into(), parse_named(arena, "λm n f. m (n f)", &empty).unwrap());
    for i in 0..10 {
        env.insert(format!("C{}", i), arena.church(i));
    }
    env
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

pub fn make_unsafe_ls_btree(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let ck = arena.church(k);
    let step = parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap();
    let base = parse_named(arena, "λa b. a b", &empty).unwrap();
    let a1 = arena.app(ck, step);
    arena.app(a1, base)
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

pub fn make_omega(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    parse_named(arena, "(λx. x x) (λy. y y)", &empty).unwrap()
}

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

fn build_double_conj_env(arena: &mut TermArena) -> HashMap<String, TermId> {
    let empty = HashMap::new();
    let mut env = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λz. z", &empty).unwrap());
    env.insert("C2".into(), arena.church(2));
    env.insert("C3".into(), arena.church(3));
    env.insert("BASE2".into(), parse_named(arena, "λa b. a b", &empty).unwrap());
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
    let b01 = parse_named(arena, &make_bb_src("01"), &env).unwrap();
    env.insert("B01".into(), b01);
    let b0101 = parse_named(arena, &make_bb_src("0101"), &env).unwrap();
    env.insert("B0101".into(), b0101);
    let b68 = parse_named(arena, &make_bb68_arg_src("0", "λq. q"), &env).unwrap();
    env.insert("B68".into(), b68);
    let b68_01 = parse_named(arena, &make_bb68_arg_src("01", "λq. q"), &env).unwrap();
    env.insert("B68_01".into(), b68_01);
    let bbase2_src = format!("{} (λz. z)", make_bb68_arg_src("0", "BASE2"));
    let bbase2 = parse_named(arena, &bbase2_src, &env).unwrap();
    env.insert("BBASE2".into(), bbase2);
    env
}

/// Track 26D / 27B Closed-UTLC `cBr = 4` / `W = Θ(u^3)` / `B_total = Θ(u^4)` Family `DoubleConj_m(m)`.
/// Exact definition from `sprint_27/02_cert_size_vs_btotal/bench_cert_vs_btotal.py::make_double_conj("C3", m, 1)`.
pub fn make_double_conj_m(arena: &mut TermArena, alt_m: usize) -> TermId {
    let env = build_double_conj_env(arena);
    let mut body = String::from("f");
    for _ in 0..alt_m {
        body = format!("A (B ({}))", body);
    }
    let src = format!(
        "(λA B. (λH. H (H BBASE2) C3 C2) (λf. {})) (λf. B68 (F0 (B0101 (F1 f)))) (λf. B68_01 (F2 (B01 (F3 f))))",
        body
    );
    parse_named(arena, &src, &env).unwrap()
}

/// Track 26D / 27B `Min_B68F0_Lin(k)`: minimal `W = Θ(u)`, `B_total = Θ(u^2)` halting closed-UTLC witness.
pub fn make_min_b68f0_lin(arena: &mut TermArena, k: usize) -> TermId {
    let env = build_double_conj_env(arena);
    let mut body = String::from("I");
    for _ in 0..k {
        body = format!("A ({})", body);
    }
    let src = format!("(λA. ({}) C3 C2) (λf. B68 (F0 f))", body);
    parse_named(arena, &src, &env).unwrap()
}

/// Sprint 28 Track 28E (`05_crosscut_cert_size_bound`) `AltB68B0101_S1(m)`:
/// Alternating `B68` / `B0101` conjugate wrappers separated by `S = C2 F0R` doubling spine.
pub fn make_alt_b68_b0101_s1(arena: &mut TermArena, m: usize) -> TermId {
    let empty = HashMap::new();
    let mut env = build_double_conj_env(arena);
    env.insert(
        "F0R".into(),
        parse_named(arena, "λf x y. f (f x) (λz. f y z)", &empty).unwrap(),
    );
    let mut chain = String::from("BASE2");
    for i in 0..m {
        let op = if i % 2 == 0 { "B68" } else { "B0101" };
        chain = format!("{} (S ({}))", op, chain);
    }
    let src = format!("(λS. ({}) C2 C2) (C2 F0R)", chain);
    parse_named(arena, &src, &env).unwrap()
}

/// Track 47C `T44` closed-UTLC off-by-one rank-reuse discriminator.
pub fn make_t44(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let s = "(λf x. f x) (λu. u u) \
             ((λf. (λc. (λb. (λa. f a) b) c) (f (λv. v))) \
              (λx. (λg. g x) (λy. x ((λh. h y) (λz. y)))))";
    parse_named(arena, s, &empty).unwrap()
}

/// Track 47C `PairDup_T44_T44`: paired duplication of `T44`.
pub fn make_pairdup_t44(arena: &mut TermArena) -> TermId {
    let mut env = HashMap::new();
    let t44 = make_t44(arena);
    env.insert("T44".into(), t44);
    parse_named(arena, "(λf x. f x) (λu. u u) (T44 T44)", &env).unwrap()
}

/// Track 47C / 47E `old_ld`: classic non-terminating closed-UTLC commutator benchmark.
/// `[[[0, [0, 0]]], [[[[[[[1, [1, 0]]]], [[[2, 0], [1, 0]]]], 1]]]]`
pub fn make_old_ld(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    parse_named(
        arena,
        "(λx. x (x x)) (λa b. ((λf y. f (f y)) (λc. (a c) (b c))) a)",
        &empty,
    )
    .unwrap()
}

/// Track 47E `t_old_swap`: 22-cell closed-UTLC reachable `K_3` odd-cycle / `r_reach >= 3` breaker!
/// `B_sw = [[[[[[1, [1, 0]]]], [[[1, 0], [2, 0]]]], 1]]`, `t_sw = [[[0, [0, 0]]], [B_sw]]`.
pub fn make_t_old_swap(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    parse_named(
        arena,
        "(λx. x (x x)) (λa b. ((λf y. f (f y)) (λc. (b c) (a c))) a)",
        &empty,
    )
    .unwrap()
}

/// Track 47B `NestSZ3_dist01(d)`: nested eta-expanded `SZ3` chain with distinct eta depths `0..d`.
pub fn make_nest_sz3_distinct(arena: &mut TermArena, d: usize) -> TermId {
    fn eta_expand_str(base: &str, k: usize, prefix: &str) -> String {
        let mut cur = base.to_string();
        for i in 0..k {
            cur = format!("(λ{p}{i}. {cur} {p}{i})", p = prefix, i = i, cur = cur);
        }
        cur
    }
    let empty = HashMap::new();
    let mut cur: Option<TermId> = None;
    for idx in 0..d.max(1) {
        let ek = eta_expand_str("f", idx, &format!("s{}_", idx));
        cur = Some(match cur {
            None => {
                let s = format!(
                    "(λf x. f x) (λu. u u) ((λf. {} (f (λv. v))) (λx. (λg. g x) (λy. (λh. h y) (λz. y))))",
                    ek
                );
                parse_named(arena, &s, &empty).unwrap()
            }
            Some(prev) => {
                let mut env = HashMap::new();
                env.insert("CUR".into(), prev);
                let s = format!(
                    "(λf x. f x) (λu. u u) ((λf. {} (f (λv. v))) (λx. (λg. g x) (λy. CUR ((λh. h y) (λz. y)))))",
                    ek
                );
                parse_named(arena, &s, &env).unwrap()
            }
        });
    }
    cur.unwrap()
}

/// Track 48E Parametric Halting `K_m` Clique-Scaling Family:
/// `T_swap(d) = driver_R(d) B_3`, where `B_3 = λa b d. C_2 (λc. (d (b (a c))) (d c)) d`
/// and `driver_R(d) = λx. x (x (... (x x)))` (`d` copies of `x`, right-associated).
/// Produces exact reachable cliques `K_{floor(d/2)+1}` (`T_swap(4) -> K_3`, `T_swap(6) -> K_4`)!
pub fn make_t_swap(arena: &mut TermArena, d: usize) -> TermId {
    let d = d.max(2);
    let mut drv = String::from("x");
    for _ in 1..d {
        drv = format!("(x {})", drv);
    }
    let mut env = HashMap::new();
    env.insert("C2".into(), arena.church(2));
    let src = format!(
        "(λx. {}) (λa b d. C2 (λc. (d (b (a c))) (d c)) d)",
        drv
    );
    let root = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Track 48E Crown-Jewel Reachable Type-II `C_5` Odd-Hole Term (`r_K = 2 < 3 = r_+ = r_NFA`):
/// `nest_L_k3_d4 = driver_L(4) B_3`, where `driver_L(4) = λx. ((x x) x) x`.
pub fn make_nest_l_k3_d4(arena: &mut TermArena) -> TermId {
    let mut env = HashMap::new();
    env.insert("C2".into(), arena.church(2));
    let src = "(λx. (((x x) x) x)) (λa b d. C2 (λc. (d (b (a c))) (d c)) d)";
    let root = parse_named(arena, src, &env).unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 49A / 50C Gate-2 Killer: `D(AltS1(m)) = (λx. x x) AltS1(m)`.
/// Defeats `OnlineGramCut_Q` (`CutChain g` timeout on `m >= 3`) and explicit-list `RangeTable`
/// (`max_p_len` blowup up to `3.15M`), while compressed `RangeTable_DAG` keeps `W_ext_dag <= 9`, `H <= 27`!
pub fn make_d_alt_s1(arena: &mut TermArena, m: usize) -> TermId {
    let empty = HashMap::new();
    let d_comb = parse_named(arena, "λx. x x", &empty).unwrap();
    let alts1 = make_alt_b68_b0101_s1(arena, m);
    let root = arena.app(d_comb, alts1);
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 50C / 50E Parametric Closed-UTLC Tower `right_tower(B2_SOL, depth)`
/// where `B2_SOL = λa b. (λx. (λy. x) x) (λc. b (a c))`.
pub fn make_ut_tower_b2sol_depth(arena: &mut TermArena, depth: usize) -> TermId {
    let empty = HashMap::new();
    let b2_sol = parse_named(arena, "λa b. (λx. (λy. x) x) (λc. b (a c))", &empty).unwrap();
    let mut cur = b2_sol;
    for _ in 1..depth.max(1) {
        let b2_i = parse_named(arena, "λa b. (λx. (λy. x) x) (λc. b (a c))", &empty).unwrap();
        cur = arena.app(b2_i, cur);
    }
    debug_assert!(arena.is_closed(cur));
    cur
}

/// Sprint 50C Halting `utTowerB2Sol(m) = right_tower(B2_SOL, 2*m + 2)` (`m >= 1`).
pub fn make_ut_tower_b2sol(arena: &mut TermArena, m: usize) -> TermId {
    make_ut_tower_b2sol_depth(arena, 2 * m.max(1) + 2)
}

/// Sprint 49B / 50C `SqPowFF(k)`: iterated squaring of `[F, F]` gadget `A1` (`k >= 1`).
pub fn make_sqpow_ff(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let mut env = HashMap::new();
    env.insert("I".into(), parse_named(arena, "λx. x", &empty).unwrap());
    let mut body = format!("f{} I", k);
    for i in (0..k).rev() {
        body = format!("((λf{n}. {b}) (λz. f{i} (f{i} z)))", n = i + 1, b = body, i = i);
    }
    let src = format!(
        "(λf0. {}) (λd. ((λu. (((λp q. p) (λv. d) I) I)) I))",
        body
    );
    let root = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 50D Minimal Size-19 Internal 4-Piece `[F, F]` Normal-Form Witness `utS509` (`w(1) = 3/2 > 1`).
pub fn make_ut_s509(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let root = parse_named(
        arena,
        "((λa b. a (a b)) (λa b. a ((λc. c c) (λc. b))))",
        &empty,
    )
    .unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 50D Minimal Size-22 1-Node Root-Interface `[F, F]` Normal-Form Witness `utS284`.
pub fn make_ut_s284(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let root = parse_named(
        arena,
        "((((λa. a a) (λa. a (λb. a))) ((λa b. b a) (λx. x))) (λx. x))",
        &empty,
    )
    .unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 50D Size-22 Reusable Commuting `[F, F]` Bump Combinator `utUA` (`λz. (((D S) (SWAP1 z)) I)`).
pub fn make_ut_ua(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let root = parse_named(
        arena,
        "λz. ((((λa. a a) (λa. a (λb. a))) ((λa b. b a) z)) (λx. x))",
        &empty,
    )
    .unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 50E Zero-Church-Numeral 24-Cell Non-`B_3` `C_5` Witness `utD5R_Dkeep1`.
pub fn make_ut_d5r_dkeep1(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let root = parse_named(
        arena,
        "(λx. x (x (x (x x)))) (λa b d. (λf. (λx. f x) f) (λc. d (b (a c))))",
        &empty,
    )
    .unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Sprint 52B Second Reusable `[F, F]` Bump Combinator `utUB`:
/// `λz. ((((λa. a a) (λa. a (λb. (λc. c c) (λc. a)))) ((λa b. b a) z)) (λx. x))`.
pub fn make_ut_ub(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let root = parse_named(
        arena,
        "λz. ((((λa. a a) (λa. a (λb. (λc. c c) (λc. a)))) ((λa b. b a) z)) (λx. x))",
        &empty,
    )
    .unwrap();
    debug_assert!(arena.is_closed(root));
    root
}

/// Helper `K_I_k(base) = (λ_. ... (λ_. base) I ... ) I` (Sprint 51B / 52B).
pub fn make_ki_depth(arena: &mut TermArena, k: usize, base: TermId) -> TermId {
    let mut cur = base;
    for _ in 0..k {
        let lam_cur = arena.lam(cur);
        let v0 = arena.var(0);
        let id = arena.lam(v0);
        cur = arena.app(lam_cur, id);
    }
    debug_assert!(arena.is_closed(cur));
    cur
}

/// Sprint 51B Pure-Kernel Machine-Certified `[F, F]` Self-Squaring Closed-UTLC Witness:
/// `utDirectUA3KI3 = utUA (utUA (utUA (KI_3 I)))`.
pub fn make_ut_direct_ua3_ki3(arena: &mut TermArena) -> TermId {
    let v0 = arena.var(0);
    let id = arena.lam(v0);
    let mut cur = make_ki_depth(arena, 3, id);
    for _ in 0..3 {
        let ua = make_ut_ua(arena);
        cur = arena.app(ua, cur);
    }
    debug_assert!(arena.is_closed(cur));
    cur
}

/// Sprint 52B Adversarial Non-Periodic Thue-Morse `[F, F]` Composition Siege Family:
/// `TM_UA_UB(n)_KI(ki) = f_0 (f_1 (... (f_{n-1} (KI_{ki} I))))` where `f_i = utUB` if
/// `popcount(i)` is odd else `utUA` (specifically `TM_UA_UB(12)_KI3`!).
pub fn make_tm_ua_ub(arena: &mut TermArena, n: usize, ki: usize) -> TermId {
    let v0 = arena.var(0);
    let id = arena.lam(v0);
    let mut cur = make_ki_depth(arena, ki, id);
    for i in (0..n).rev() {
        let fn_term = if (i.count_ones() & 1) == 1 {
            make_ut_ub(arena)
        } else {
            make_ut_ua(arena)
        };
        cur = arena.app(fn_term, cur);
    }
    debug_assert!(arena.is_closed(cur));
    cur
}

// =============================================================================
// Sprint 53D / 54A / 54B / 54D Closed-UTLC Witness Constructors (`v0.8.5`)
// =============================================================================

fn db_lams(arena: &mut TermArena, count: usize, mut body: TermId) -> TermId {
    for _ in 0..count {
        body = arena.lam(body);
    }
    body
}

fn db_lift_rec(arena: &mut TermArena, tid: TermId, d: u32, cutoff: u32) -> TermId {
    match arena.get(tid) {
        crate::term::TermNode::Var(i) => {
            if i >= cutoff {
                arena.var(i + d)
            } else {
                tid
            }
        }
        crate::term::TermNode::Lam(b) => {
            let nb = db_lift_rec(arena, b, d, cutoff + 1);
            arena.lam(nb)
        }
        crate::term::TermNode::App(f, a) => {
            let nf = db_lift_rec(arena, f, d, cutoff);
            let na = db_lift_rec(arena, a, d, cutoff);
            arena.app(nf, na)
        }
    }
}

fn db_lift(arena: &mut TermArena, tid: TermId, d: u32) -> TermId {
    if d == 0 {
        return tid;
    }
    db_lift_rec(arena, tid, d, 0)
}

fn db_id(arena: &mut TermArena) -> TermId {
    let v0 = arena.var(0);
    arena.lam(v0)
}

fn db_d(arena: &mut TermArena) -> TermId {
    let v0 = arena.var(0);
    let vv = arena.app(v0, v0);
    arena.lam(vv)
}

fn db_k(arena: &mut TermArena) -> TermId {
    let v1 = arena.var(1);
    let l1 = arena.lam(v1);
    arena.lam(l1)
}

fn db_kdup(arena: &mut TermArena) -> TermId {
    // λx. (λy. x) x
    let v1 = arena.var(1);
    let inner = arena.lam(v1);
    let v0 = arena.var(0);
    let ap = arena.app(inner, v0);
    arena.lam(ap)
}

fn db_fc(arena: &mut TermArena) -> TermId {
    // FC = λx. (λy. y I) (λz. x)
    let id = db_id(arena);
    let v0 = arena.var(0);
    let left_ap = arena.app(v0, id);
    let left = arena.lam(left_ap);
    let v1 = arena.var(1);
    let right = arena.lam(v1);
    let body = arena.app(left, right);
    arena.lam(body)
}

fn db_ut_exp_lam(arena: &mut TermArena) -> TermId {
    // UT_EXP_LAM = λx. K x I
    let k = db_k(arena);
    let v0 = arena.var(0);
    let id = db_id(arena);
    let kx = arena.app(k, v0);
    let kxi = arena.app(kx, id);
    arena.lam(kxi)
}

fn db_l_pow(arena: &mut TermArena, k: usize, mut u: TermId) -> TermId {
    for _ in 0..k {
        let lu = db_lift(arena, u, 1);
        let v0 = arena.var(0);
        let ap = arena.app(lu, v0);
        u = arena.lam(ap);
    }
    u
}

fn db_k_ret(arena: &mut TermArena, s: usize, mut e: TermId) -> TermId {
    for _ in 0..s {
        let le = db_lift(arena, e, 1);
        let lam_le = arena.lam(le);
        let id = db_id(arena);
        e = arena.app(lam_le, id);
    }
    e
}

fn db_let_sq<F: FnOnce(&mut TermArena, u32) -> TermId>(
    arena: &mut TermArena,
    base: TermId,
    k: usize,
    use_fn: F,
) -> TermId {
    let mut body = use_fn(arena, 0);
    for _ in 0..k {
        let lam_body = arena.lam(body);
        let v1 = arena.var(1);
        let v0 = arena.var(0);
        let f0 = arena.app(v1, v0);
        let ff0 = arena.app(v1, f0);
        let sq = arena.lam(ff0);
        body = arena.app(lam_body, sq);
    }
    let lam_outer = arena.lam(body);
    let tm = arena.app(lam_outer, base);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 53D / 54C `T_BF(k)`: `let f_0 = λx. K x I; f_{i+1} = λx. f_i (f_i x) in D (f_k D)`.
/// Divergent closed-UTLC exponential-squeeze stress witness for `54A` / `54C` bounded audit!
pub fn make_t_bf(arena: &mut TermArena, k: usize) -> TermId {
    let base = db_ut_exp_lam(arena);
    db_let_sq(arena, base, k, |a, f_idx| {
        let d1 = db_d(a);
        let d2 = db_d(a);
        let vf = a.var(f_idx);
        let fd = a.app(vf, d2);
        a.app(d1, fd)
    })
}

/// Sprint 53D / 54C `T_NB(k)`: `let f_0 = F_c; f_{i+1} = λx. f_i (f_i x) in (f_k D) D`.
/// Divergent closed-UTLC exponential-squeeze stress witness for `54A` / `54C` bounded audit!
pub fn make_t_nb(arena: &mut TermArena, k: usize) -> TermId {
    let base = db_fc(arena);
    db_let_sq(arena, base, k, |a, f_idx| {
        let d1 = db_d(a);
        let d2 = db_d(a);
        let vf = a.var(f_idx);
        let fd = a.app(vf, d1);
        a.app(fd, d2)
    })
}

/// Sprint 54D `TM11_Lams(m)`: `KDUP (left right)` where `left = λa. a (λb. a (λc. b (λ^m. var(m))))`
/// and `right = λa. a (λb. a (λc. b c))` (`m >= 1`).
pub fn make_tm11_lams(arena: &mut TermArena, m: usize) -> TermId {
    let m = m.max(1);
    let vm = arena.var(m as u32);
    let lm = db_lams(arena, m, vm);
    let v1_a = arena.var(1);
    let c_body = arena.app(v1_a, lm);
    let c_lam = arena.lam(c_body);
    let v1_b = arena.var(1);
    let b_body = arena.app(v1_b, c_lam);
    let b_lam = arena.lam(b_body);
    let v0_a = arena.var(0);
    let a_body = arena.app(v0_a, b_lam);
    let left = arena.lam(a_body);

    let v0_r = arena.var(0);
    let v1_r1 = arena.var(1);
    let rc_body = arena.app(v1_r1, v0_r);
    let rc_lam = arena.lam(rc_body);
    let v1_r2 = arena.var(1);
    let rb_body = arena.app(v1_r2, rc_lam);
    let rb_lam = arena.lam(rb_body);
    let v0_r2 = arena.var(0);
    let ra_body = arena.app(v0_r2, rb_lam);
    let right = arena.lam(ra_body);

    let lr = arena.app(left, right);
    let kd = db_kdup(arena);
    let tm = arena.app(kd, lr);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 54D Halting 0-COMM Witness `W_FC_Below1(k)`:
/// `let f_0 = F_c; f_{i+1} = λx. f_i (f_i x) in (λz. λ^r. (var(r) I)) (f_k (k_ret(s, I)))`
/// (`s = r = k + 1`), producing exact `w^{-1}(1) = 1 - 2^{-(2^k + 1)}` with `0` COMMs!
pub fn make_w_fc_below1(arena: &mut TermArena, k: usize) -> TermId {
    let s = k + 1;
    let r = k + 1;
    let base = db_fc(arena);
    db_let_sq(arena, base, k, |a, f_idx| {
        let vr = a.var(r as u32);
        let id1 = db_id(a);
        let ap_r = a.app(vr, id1);
        let lam_r = db_lams(a, r, ap_r);
        let outer_lam = a.lam(lam_r);
        let id2 = db_id(a);
        let kr = db_k_ret(a, s, id2);
        let vf = a.var(f_idx);
        let f_kr = a.app(vf, kr);
        a.app(outer_lam, f_kr)
    })
}

/// Sprint 54B Halting Two-Large-`[F, F]` Collision Siege Witness `DistinctG6(m)` (`1 <= m <= 18`):
/// `dg6[0] (dg6[1] (... (dg6[m-1] (KI_3 I))))`, where each `dg6[i]` wraps a distinct 6-bit
/// `(utUA, utUB)` sequence around alternating `core_ua` / `core_ub`!
pub fn make_distinct_g6(arena: &mut TermArena, m: usize) -> TermId {
    let empty = HashMap::new();
    let core_ua = parse_named(arena, "((λa. a a) (λa. a (λb. a)))", &empty).unwrap();
    let core_ub = parse_named(
        arena,
        "((λa. a a) (λa. a (λb. (λc. c c) (λc. a))))",
        &empty,
    )
    .unwrap();
    let mut pats6: Vec<[u8; 6]> = Vec::new();
    for v in 0u32..64 {
        let pc = v.count_ones();
        if (2..=4).contains(&pc) {
            let mut pat = [0u8; 6];
            for i in 0..6 {
                pat[i] = ((v >> i) & 1) as u8;
            }
            pats6.push(pat);
        }
    }
    let count = m.clamp(1, pats6.len());
    let mut gadgets: Vec<TermId> = Vec::with_capacity(count);
    for (idx, pat) in pats6.iter().take(count).enumerate() {
        let mut bc = if idx % 2 == 0 { core_ua } else { core_ub };
        for &bit in pat.iter().rev() {
            let f = if bit == 0 {
                make_ut_ua(arena)
            } else {
                make_ut_ub(arena)
            };
            bc = arena.app(f, bc);
        }
        let mut env = HashMap::new();
        env.insert("BC".into(), bc);
        let g = parse_named(arena, "λz. ((BC ((λa b. b a) z)) (λx. x))", &env).unwrap();
        gadgets.push(g);
    }
    let id = db_id(arena);
    let mut cur = make_ki_depth(arena, 3, id);
    for &g in gadgets.iter().rev() {
        cur = arena.app(g, cur);
    }
    debug_assert!(arena.is_closed(cur));
    cur
}

/// Quantified Boolean Formula (QBF) matrix AST for Sprint 54D `T_TopSign(Phi)`.
/// `Var(0)` is the innermost quantified variable (`prefix` last char), matching PR #6 `reduction.py`.
#[derive(Clone, Debug)]
pub enum QbfMatrix {
    Bool(bool),
    Var(usize),
    Not(Box<QbfMatrix>),
    And(Box<QbfMatrix>, Box<QbfMatrix>),
    Or(Box<QbfMatrix>, Box<QbfMatrix>),
}

/// Sprint 54D Halting 0-COMM PSPACE-Complete Single-Wire TopSign Witness `T_TopSign(Phi)`:
/// compiles strict QBF `(prefix, matrix)` via PR #6 `Program::layered` + `bf_gen_{pos,neg}`
/// (`L_pow(5 + idx, FC / UT_EXP_LAM)`) wrapped in `(λz. λ^{s-1}. var(s-1) I) (fo (k_ret(s, I)))`
/// (`s = depth + 7`). Returns `(root, circuit_depth, gate_count)`.
pub fn make_t_topsign_qbf(
    arena: &mut TermArena,
    prefix: &str,
    matrix: &QbfMatrix,
) -> (TermId, usize, usize) {
    use std::collections::{BTreeSet, HashMap as StdMap};

    enum Op {
        Gen,
        Mul(i32, i32),
    }
    struct Prog {
        ops: Vec<Op>, // index 0 unused; 1 = c, 2 = c1
        memo: StdMap<(i32, i32), i32>,
    }
    impl Prog {
        fn new() -> Self {
            Self {
                ops: vec![Op::Gen, Op::Gen, Op::Gen],
                memo: StdMap::new(),
            }
        }
        fn mul2(&mut self, a: i32, b: i32) -> i32 {
            if let Some(&id) = self.memo.get(&(a, b)) {
                return id;
            }
            let id = self.ops.len() as i32;
            self.ops.push(Op::Mul(a, b));
            self.memo.insert((a, b), id);
            id
        }
        fn mul(&mut self, items: &[i32]) -> i32 {
            let mut acc = items[0];
            for &b in &items[1..] {
                acc = self.mul2(acc, b);
            }
            acc
        }
        fn conj(&mut self, a: i32, b: i32) -> i32 {
            self.mul(&[-b, a, b])
        }
    }

    let pref_bytes = prefix.as_bytes();
    let n = pref_bytes.len();
    let mut p = Prog::new();
    let (c, c1) = (1i32, 2i32);
    let c2 = p.conj(c1, c);
    let c3 = p.conj(c2, c);
    let b = p.mul(&[c1, c1, -c2, -c1]);
    let d = p.mul(&[c1, c2, c2, -c3, -c2, -c1]);
    let e = p.conj(d, b);
    let ce_b = p.conj(e, b);
    let g_reg = p.mul(&[ce_b, -e]);

    let mut powers = vec![c];
    for _ in 0..n {
        let last = *powers.last().unwrap();
        let nxt = p.mul2(last, last);
        powers.push(nxt);
    }
    let repeat = |p: &mut Prog, mut u: i32, start: usize, end: usize| -> i32 {
        for k in start..end {
            let cu = p.conj(u, powers[k]);
            u = p.mul2(u, cu);
        }
        u
    };
    let big_b = repeat(&mut p, b, 0, n);
    let big_d = repeat(&mut p, d, 0, n);
    let big_t = repeat(&mut p, g_reg, 0, n);
    let mut variables = Vec::with_capacity(n);
    for i in 0..n {
        let r0 = repeat(&mut p, g_reg, 0, i);
        let cj = p.conj(r0, powers[i]);
        variables.push(repeat(&mut p, cj, i + 1, n));
    }

    fn negate(p: &mut Prog, big_t: i32, u: i32) -> i32 {
        p.mul2(-u, big_t)
    }
    fn conjunction(p: &mut Prog, big_b: i32, big_d: i32, u: i32, v: i32) -> i32 {
        let a = p.conj(u, big_d);
        let mbd = p.mul2(-big_b, big_d);
        let z = p.conj(v, mbd);
        p.mul(&[-a, -z, a, z])
    }
    fn disjunction(p: &mut Prog, big_b: i32, big_d: i32, big_t: i32, u: i32, v: i32) -> i32 {
        let nu = negate(p, big_t, u);
        let nv = negate(p, big_t, v);
        let c_uv = conjunction(p, big_b, big_d, nu, nv);
        negate(p, big_t, c_uv)
    }
    fn eval_ast(
        p: &mut Prog,
        vars: &[i32],
        big_b: i32,
        big_d: i32,
        big_t: i32,
        m: &QbfMatrix,
    ) -> i32 {
        match m {
            QbfMatrix::Bool(true) => big_t,
            QbfMatrix::Bool(false) => p.mul2(-big_t, big_t),
            QbfMatrix::Var(idx) => vars[*idx],
            QbfMatrix::Not(sub) => {
                let s = eval_ast(p, vars, big_b, big_d, big_t, sub);
                negate(p, big_t, s)
            }
            QbfMatrix::And(l, r) => {
                let x = eval_ast(p, vars, big_b, big_d, big_t, l);
                let y = eval_ast(p, vars, big_b, big_d, big_t, r);
                conjunction(p, big_b, big_d, x, y)
            }
            QbfMatrix::Or(l, r) => {
                let x = eval_ast(p, vars, big_b, big_d, big_t, l);
                let y = eval_ast(p, vars, big_b, big_d, big_t, r);
                disjunction(p, big_b, big_d, big_t, x, y)
            }
        }
    }

    let mut u = eval_ast(&mut p, &variables, big_b, big_d, big_t, matrix);
    for (i, &qb) in pref_bytes.iter().rev().enumerate() {
        let shifted = p.conj(u, -powers[i]);
        u = if qb == b'A' {
            conjunction(&mut p, big_b, big_d, u, shifted)
        } else {
            disjunction(&mut p, big_b, big_d, big_t, u, shifted)
        };
    }
    let h = p.mul(&[c1, c2, c3, -c1, -c1, -c]);
    let mut out = negate(&mut p, big_t, u);
    // Strict mode: turn id/G into G^{-1}/G
    out = p.mul(&[out, out, -g_reg]);
    let output = p.conj(out, h);

    // `Program::layered(output)`
    enum Gate {
        Gen(i32),
        Pass(usize),
        Mul(usize, usize),
    }
    let ins = |p: &Prog, i: i32| -> (bool, i32, i32) {
        match p.ops[i.unsigned_abs() as usize] {
            Op::Gen => (true, i, 0),
            Op::Mul(a, b) => {
                if i > 0 {
                    (false, a, b)
                } else {
                    (false, -b, -a)
                }
            }
        }
    };
    let mut live: BTreeSet<i32> = BTreeSet::new();
    live.insert(output);
    for i in (3..p.ops.len() as i32).rev() {
        for k in [i, -i] {
            if live.contains(&k) {
                let (is_gen, a, b) = ins(&p, k);
                if !is_gen {
                    live.insert(a);
                    live.insert(b);
                }
            }
        }
    }
    let mut live_sorted: Vec<i32> = live.into_iter().collect();
    live_sorted.sort_by_key(|&x| (x.unsigned_abs(), x));
    let mut gates: Vec<Gate> = Vec::new();
    let mut gdepth: Vec<usize> = Vec::new();
    let mut reg: StdMap<i32, usize> = StdMap::new();
    let mut pad: StdMap<usize, usize> = StdMap::new();
    let extend = |gates: &mut Vec<Gate>,
                  gdepth: &mut Vec<usize>,
                  pad: &mut StdMap<usize, usize>,
                  mut idx: usize,
                  target_d: usize|
     -> usize {
        while gdepth[idx] < target_d {
            if let Some(&nxt) = pad.get(&idx) {
                idx = nxt;
            } else {
                let nid = gates.len();
                let nd = gdepth[idx] + 1;
                gates.push(Gate::Pass(idx));
                gdepth.push(nd);
                pad.insert(idx, nid);
                idx = nid;
            }
        }
        idx
    };
    for i in live_sorted {
        let (is_gen, a, b) = ins(&p, i);
        if is_gen {
            let nid = gates.len();
            gates.push(Gate::Gen(a));
            gdepth.push(0);
            reg.insert(i, nid);
        } else {
            let ra = reg[&a];
            let rb = reg[&b];
            let d = gdepth[ra].max(gdepth[rb]);
            let ea = extend(&mut gates, &mut gdepth, &mut pad, ra, d);
            let eb = extend(&mut gates, &mut gdepth, &mut pad, rb, d);
            let nid = gates.len();
            gates.push(Gate::Mul(ea, eb));
            gdepth.push(d + 1);
            reg.insert(i, nid);
        }
    }
    let depth = *gdepth.last().unwrap();
    let gate_count = gates.len();

    // Compile layered gates into closed UTLC `fo` (`make_bf_tqbf_fo`)
    let mut fo = arena.var(0);
    for i in (0..gates.len()).rev() {
        let t = match gates[i] {
            Gate::Gen(g_signed) => {
                let idx = (g_signed.unsigned_abs() as usize) - 1;
                let base = if g_signed > 0 {
                    db_fc(arena)
                } else {
                    db_ut_exp_lam(arena)
                };
                db_l_pow(arena, 5 + idx, base)
            }
            Gate::Pass(j_idx) => {
                let v = arena.var((i - j_idx) as u32);
                let v0 = arena.var(0);
                let ap = arena.app(v, v0);
                arena.lam(ap)
            }
            Gate::Mul(j0, j1) => {
                let mut cur = arena.var(0);
                let v0 = arena.var((i - j0) as u32);
                cur = arena.app(v0, cur);
                let v1 = arena.var((i - j1) as u32);
                cur = arena.app(v1, cur);
                arena.lam(cur)
            }
        };
        let lam_fo = arena.lam(fo);
        fo = arena.app(lam_fo, t);
    }
    debug_assert!(arena.is_closed(fo));

    // Wrap in `T_TopSign(Phi) = (λz. λ^r. (var(r) I)) (fo (k_ret(s, I)))`, s = depth + 7, r = s - 1
    let s = depth + 7;
    let r = s - 1;
    let vr = arena.var(r as u32);
    let id1 = db_id(arena);
    let ap_r = arena.app(vr, id1);
    let lam_r = db_lams(arena, r, ap_r);
    let outer_lam = arena.lam(lam_r);
    let id2 = db_id(arena);
    let kr = db_k_ret(arena, s, id2);
    let fo_kr = arena.app(fo, kr);
    let root = arena.app(outer_lam, fo_kr);
    debug_assert!(arena.is_closed(root));
    (root, depth, gate_count)
}

// =============================================================================
// Sprint 56 Monster Suite & Witnesses (`56A` / `56B` / `56D`):
// `SharedNestSq_UA(k)`, `SharedNestCant_UA(k)`, `utG_hybrid`, `utG_mini`,
// `T_DUAL_TQBF(Phi)`, `ctT2`, `ctArgLoop`!
// =============================================================================

/// Sprint 56B Halting Exponential-Sharing Composition Witness `SharedNestSq_UA(k)` (`k >= 1`):
/// `((λf0. ... ((λf_k. f_k ARG) (λz. (((f_{k-1} (f_{k-1} CORE)) ((λa b. b a) z)) I))) ...) UT_UA)`
/// with `CORE = ((λa. a a) (λa. a (λb. a)))` and `ARG = KI_3 I`.
pub fn make_shared_nest_sq_ua(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let id = db_id(arena);
    let base = make_ut_ua(arena);
    let core = parse_named(arena, "((λa. a a) (λa. a (λb. a)))", &empty).unwrap();
    let arg = make_ki_depth(arena, 3, id);
    let mut env = HashMap::new();
    env.insert("I".into(), id);
    env.insert("BASE".into(), base);
    env.insert("CORE".into(), core);
    env.insert("ARG".into(), arg);

    let mut body = format!("f{} ARG", k);
    for i in (0..k).rev() {
        body = format!(
            "((λf{ip1}. {body}) (λz. (((f{i} (f{i} CORE)) ((λa b. b a) z)) I)))",
            ip1 = i + 1,
            i = i,
            body = body
        );
    }
    let src = format!("((λf0. {}) BASE)", body);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 56B Halting Closed-UTLC Composition-Killer `SharedNestCant_UA(k)` (`k >= 1`):
/// `((λf0. ... ((λf_k. f_k ARG) (λz. (((f_{k-1} (H (f_{k-1} CORE))) ((λa b. b a) z)) I))) ...) UT_UA)`
/// with spacer `H = UT_UB`, `CORE = ((λa. a a) (λa. a (λb. a)))`, `ARG = KI_3 I`.
/// Explicit `PAHomeo` has `1,060,093+` pieces & `delta = Omega(1.5^k)`!
pub fn make_shared_nest_cant_ua(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let id = db_id(arena);
    let base = make_ut_ua(arena);
    let spacer = make_ut_ub(arena);
    let core = parse_named(arena, "((λa. a a) (λa. a (λb. a)))", &empty).unwrap();
    let arg = make_ki_depth(arena, 3, id);
    let mut env = HashMap::new();
    env.insert("I".into(), id);
    env.insert("BASE".into(), base);
    env.insert("H".into(), spacer);
    env.insert("CORE".into(), core);
    env.insert("ARG".into(), arg);

    let mut body = format!("f{} ARG", k);
    for i in (0..k).rev() {
        body = format!(
            "((λf{ip1}. {body}) (λz. (((f{i} (H (f{i} CORE))) ((λa b. b a) z)) I)))",
            ip1 = i + 1,
            i = i,
            body = body
        );
    }
    let src = format!("((λf0. {}) BASE)", body);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

fn db_s_comb(arena: &mut TermArena) -> TermId {
    // S_COMB = λx. x I
    let v0 = arena.var(0);
    let id = db_id(arena);
    let ap = arena.app(v0, id);
    arena.lam(ap)
}

fn db_w_wrap(arena: &mut TermArena, t: TermId) -> TermId {
    // w_wrap(t) = (λ_. lift(t, 1)) I
    let lt = db_lift(arena, t, 1);
    let l = arena.lam(lt);
    let id = db_id(arena);
    arena.app(l, id)
}

fn db_c_comp(arena: &mut TermArena, f: TermId, g: TermId) -> TermId {
    // c_comp(f, g) = λx. lift(g, 1) (lift(f, 1) x)
    let lf = db_lift(arena, f, 1);
    let lg = db_lift(arena, g, 1);
    let v0 = arena.var(0);
    let fx = arena.app(lf, v0);
    let gfx = arena.app(lg, fx);
    arena.lam(gfx)
}

fn db_u_pr6(arena: &mut TermArena, f: TermId) -> TermId {
    // u_pr6(f) = λx. w_wrap(S_COMB) ((lift(f, 1) K) x)
    let sc = db_s_comb(arena);
    let ws = db_w_wrap(arena, sc);
    let lf = db_lift(arena, f, 1);
    let k = db_k(arena);
    let fk = arena.app(lf, k);
    let v0 = arena.var(0);
    let fkx = arena.app(fk, v0);
    let body = arena.app(ws, fkx);
    arena.lam(body)
}

fn db_e_pr6(arena: &mut TermArena) -> TermId {
    let fc1 = db_fc(arena);
    let fc2 = db_fc(arena);
    let cc = db_c_comp(arena, fc1, fc2);
    db_u_pr6(arena, cc)
}

fn db_n0_pr6(arena: &mut TermArena) -> TermId {
    let fc = db_fc(arena);
    let l3 = db_l_pow(arena, 3, fc);
    let u3 = db_u_pr6(arena, l3);
    let e = db_e_pr6(arena);
    db_c_comp(arena, u3, e)
}

fn db_n1_pr6(arena: &mut TermArena) -> TermId {
    let fc = db_fc(arena);
    let l4 = db_l_pow(arena, 4, fc);
    let u4 = db_u_pr6(arena, l4);
    let e = db_e_pr6(arena);
    db_c_comp(arena, u4, e)
}

/// Sprint 56D Dual-Surviving Closed-UTLC Carrier `utG_hybrid = c_comp(UT_EXP_LAM, E_PR6)` (`0` COMM).
pub fn make_ut_g_hybrid(arena: &mut TermArena) -> TermId {
    let exp = db_ut_exp_lam(arena);
    let e = db_e_pr6(arena);
    let tm = db_c_comp(arena, exp, e);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 56D Minimal Dual-Surviving Closed-UTLC Carrier `utG_mini` (`ast = 36`, `0` COMM):
/// `λx. (((λa b. a I) ((FC (FC K)) x)) I)`.
pub fn make_ut_g_mini(arena: &mut TermArena) -> TermId {
    let v1 = arena.var(1);
    let id1 = db_id(arena);
    let ap1 = arena.app(v1, id1);
    let l1 = arena.lam(ap1);
    let head = arena.lam(l1);

    let fc1 = db_fc(arena);
    let fc2 = db_fc(arena);
    let k = db_k(arena);
    let fck = arena.app(fc2, k);
    let fcfck = arena.app(fc1, fck);
    let v0 = arena.var(0);
    let arg = arena.app(fcfck, v0);

    let id2 = db_id(arena);
    let ap_head = arena.app(head, arg);
    let body = arena.app(ap_head, id2);
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 56D Simultaneous NB-∩-BF PSPACE-Complete 0-COMM Witness `T_DUAL_TQBF(Phi)`:
/// compiles strict QBF `(prefix, matrix)` via PR #6 `Program::layered` with dual-surviving
/// generators `{+1: L^6(FC), +2: L^7(FC), -1: C(N0_PR6, L^5(ExpLam)), -2: C(N1_PR6, L^6(ExpLam))}`
/// wrapped in `app(lam(lams(d + 7, app(d + 7, I))), app(var(0), k_ret(d + 8, I)))`.
/// Returns `(root, circuit_depth, gate_count)`.
pub fn make_t_dual_tqbf(
    arena: &mut TermArena,
    prefix: &str,
    matrix: &QbfMatrix,
) -> (TermId, usize, usize) {
    use std::collections::{BTreeSet, HashMap as StdMap};

    enum Op {
        Gen,
        Mul(i32, i32),
    }
    struct Prog {
        ops: Vec<Op>,
        memo: StdMap<(i32, i32), i32>,
    }
    impl Prog {
        fn new() -> Self {
            Self {
                ops: vec![Op::Gen, Op::Gen, Op::Gen],
                memo: StdMap::new(),
            }
        }
        fn mul2(&mut self, a: i32, b: i32) -> i32 {
            if let Some(&id) = self.memo.get(&(a, b)) {
                return id;
            }
            let id = self.ops.len() as i32;
            self.ops.push(Op::Mul(a, b));
            self.memo.insert((a, b), id);
            id
        }
        fn mul(&mut self, items: &[i32]) -> i32 {
            let mut acc = items[0];
            for &b in &items[1..] {
                acc = self.mul2(acc, b);
            }
            acc
        }
        fn conj(&mut self, a: i32, b: i32) -> i32 {
            self.mul(&[-b, a, b])
        }
    }

    let pref_bytes = prefix.as_bytes();
    let n = pref_bytes.len();
    let mut p = Prog::new();
    let (c, c1) = (1i32, 2i32);
    let c2 = p.conj(c1, c);
    let c3 = p.conj(c2, c);
    let b = p.mul(&[c1, c1, -c2, -c1]);
    let d = p.mul(&[c1, c2, c2, -c3, -c2, -c1]);
    let e = p.conj(d, b);
    let ce_b = p.conj(e, b);
    let g_reg = p.mul(&[ce_b, -e]);

    let mut powers = vec![c];
    for _ in 0..n {
        let last = *powers.last().unwrap();
        let nxt = p.mul2(last, last);
        powers.push(nxt);
    }
    let repeat = |p: &mut Prog, mut u: i32, start: usize, end: usize| -> i32 {
        for k in start..end {
            let cu = p.conj(u, powers[k]);
            u = p.mul2(u, cu);
        }
        u
    };
    let big_b = repeat(&mut p, b, 0, n);
    let big_d = repeat(&mut p, d, 0, n);
    let big_t = repeat(&mut p, g_reg, 0, n);
    let mut variables = Vec::with_capacity(n);
    for i in 0..n {
        let r0 = repeat(&mut p, g_reg, 0, i);
        let cj = p.conj(r0, powers[i]);
        variables.push(repeat(&mut p, cj, i + 1, n));
    }

    fn negate(p: &mut Prog, big_t: i32, u: i32) -> i32 {
        p.mul2(-u, big_t)
    }
    fn conjunction(p: &mut Prog, big_b: i32, big_d: i32, u: i32, v: i32) -> i32 {
        let a = p.conj(u, big_d);
        let mbd = p.mul2(-big_b, big_d);
        let z = p.conj(v, mbd);
        p.mul(&[-a, -z, a, z])
    }
    fn disjunction(p: &mut Prog, big_b: i32, big_d: i32, big_t: i32, u: i32, v: i32) -> i32 {
        let nu = negate(p, big_t, u);
        let nv = negate(p, big_t, v);
        let c_uv = conjunction(p, big_b, big_d, nu, nv);
        negate(p, big_t, c_uv)
    }
    fn eval_ast(
        p: &mut Prog,
        vars: &[i32],
        big_b: i32,
        big_d: i32,
        big_t: i32,
        m: &QbfMatrix,
    ) -> i32 {
        match m {
            QbfMatrix::Bool(true) => big_t,
            QbfMatrix::Bool(false) => p.mul2(-big_t, big_t),
            QbfMatrix::Var(idx) => vars[*idx],
            QbfMatrix::Not(sub) => {
                let s = eval_ast(p, vars, big_b, big_d, big_t, sub);
                negate(p, big_t, s)
            }
            QbfMatrix::And(l, r) => {
                let x = eval_ast(p, vars, big_b, big_d, big_t, l);
                let y = eval_ast(p, vars, big_b, big_d, big_t, r);
                conjunction(p, big_b, big_d, x, y)
            }
            QbfMatrix::Or(l, r) => {
                let x = eval_ast(p, vars, big_b, big_d, big_t, l);
                let y = eval_ast(p, vars, big_b, big_d, big_t, r);
                disjunction(p, big_b, big_d, big_t, x, y)
            }
        }
    }

    let mut u = eval_ast(&mut p, &variables, big_b, big_d, big_t, matrix);
    for (i, &qb) in pref_bytes.iter().rev().enumerate() {
        let shifted = p.conj(u, -powers[i]);
        u = if qb == b'A' {
            conjunction(&mut p, big_b, big_d, u, shifted)
        } else {
            disjunction(&mut p, big_b, big_d, big_t, u, shifted)
        };
    }
    let h = p.mul(&[c1, c2, c3, -c1, -c1, -c]);
    let mut out = negate(&mut p, big_t, u);
    out = p.mul(&[out, out, -g_reg]);
    let output = p.conj(out, h);

    enum Gate {
        Gen(i32),
        Pass(usize),
        Mul(usize, usize),
    }
    let ins = |p: &Prog, i: i32| -> (bool, i32, i32) {
        match p.ops[i.unsigned_abs() as usize] {
            Op::Gen => (true, i, 0),
            Op::Mul(a, b) => {
                if i > 0 {
                    (false, a, b)
                } else {
                    (false, -b, -a)
                }
            }
        }
    };
    let mut live: BTreeSet<i32> = BTreeSet::new();
    live.insert(output);
    for i in (3..p.ops.len() as i32).rev() {
        for k in [i, -i] {
            if live.contains(&k) {
                let (is_gen, a, b) = ins(&p, k);
                if !is_gen {
                    live.insert(a);
                    live.insert(b);
                }
            }
        }
    }
    let mut live_sorted: Vec<i32> = live.into_iter().collect();
    live_sorted.sort_by_key(|&x| (x.unsigned_abs(), x));
    let mut gates: Vec<Gate> = Vec::new();
    let mut gdepth: Vec<usize> = Vec::new();
    let mut reg: StdMap<i32, usize> = StdMap::new();
    let mut pad: StdMap<usize, usize> = StdMap::new();
    let extend = |gates: &mut Vec<Gate>,
                  gdepth: &mut Vec<usize>,
                  pad: &mut StdMap<usize, usize>,
                  mut idx: usize,
                  target_d: usize|
     -> usize {
        while gdepth[idx] < target_d {
            if let Some(&nxt) = pad.get(&idx) {
                idx = nxt;
            } else {
                let nid = gates.len();
                let nd = gdepth[idx] + 1;
                gates.push(Gate::Pass(idx));
                gdepth.push(nd);
                pad.insert(idx, nid);
                idx = nid;
            }
        }
        idx
    };
    for i in live_sorted {
        let (is_gen, a, b) = ins(&p, i);
        if is_gen {
            let nid = gates.len();
            gates.push(Gate::Gen(a));
            gdepth.push(0);
            reg.insert(i, nid);
        } else {
            let ra = reg[&a];
            let rb = reg[&b];
            let d = gdepth[ra].max(gdepth[rb]);
            let ea = extend(&mut gates, &mut gdepth, &mut pad, ra, d);
            let eb = extend(&mut gates, &mut gdepth, &mut pad, rb, d);
            let nid = gates.len();
            gates.push(Gate::Mul(ea, eb));
            gdepth.push(d + 1);
            reg.insert(i, nid);
        }
    }
    let depth = *gdepth.last().unwrap();
    let gate_count = gates.len();

    // Inner body: `app(lam(lams(d + 7, app(d + 7, I))), app(var(0), k_ret(d + 8, I)))`
    let r = depth + 7;
    let s = depth + 8;
    let vr = arena.var(r as u32);
    let id1 = db_id(arena);
    let ap_r = arena.app(vr, id1);
    let lam_r = db_lams(arena, r, ap_r);
    let outer_lam = arena.lam(lam_r);
    let id2 = db_id(arena);
    let kr = db_k_ret(arena, s, id2);
    let v0_top = arena.var(0);
    let call_top = arena.app(v0_top, kr);
    let mut body = arena.app(outer_lam, call_top);

    for i in (0..gates.len()).rev() {
        let t = match gates[i] {
            Gate::Gen(g_signed) => match g_signed {
                1 => {
                    let fc = db_fc(arena);
                    db_l_pow(arena, 6, fc)
                }
                2 => {
                    let fc = db_fc(arena);
                    db_l_pow(arena, 7, fc)
                }
                -1 => {
                    let n0 = db_n0_pr6(arena);
                    let ex = db_ut_exp_lam(arena);
                    let l5 = db_l_pow(arena, 5, ex);
                    db_c_comp(arena, n0, l5)
                }
                -2 => {
                    let n1 = db_n1_pr6(arena);
                    let ex = db_ut_exp_lam(arena);
                    let l6 = db_l_pow(arena, 6, ex);
                    db_c_comp(arena, n1, l6)
                }
                other => panic!("unexpected QBF generator {}", other),
            },
            Gate::Pass(j_idx) => {
                let v = arena.var((i - j_idx) as u32);
                let v0 = arena.var(0);
                let ap = arena.app(v, v0);
                arena.lam(ap)
            }
            Gate::Mul(j0, j1) => {
                let mut cur = arena.var(0);
                let v0 = arena.var((i - j0) as u32);
                cur = arena.app(v0, cur);
                let v1 = arena.var((i - j1) as u32);
                cur = arena.app(v1, cur);
                arena.lam(cur)
            }
        };
        let lam_body = arena.lam(body);
        body = arena.app(lam_body, t);
    }
    debug_assert!(arena.is_closed(body));
    (body, depth, gate_count)
}

/// Sprint 56A DR-Acyclic & Box-Pairing `0`-COMM Witness `ctT2`:
/// `(λf. f (f I)) (λx. (λy. y) x)`.
pub fn make_ct_t2(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let tm = parse_named(arena, "(λf. f (f (λx. x))) (λx. (λy. y) x)", &empty).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 56A DR-Acyclic & Box-Pairing `0`-COMM Witness `ctArgLoop`:
/// `(λf. f (λy0. f I y0) I) (λk a. (λy. k y) a)`.
pub fn make_ct_arg_loop(arena: &mut TermArena) -> TermId {
    let empty = HashMap::new();
    let tm = parse_named(
        arena,
        "(λf. f (λy0. f (λx. x) y0) (λx. x)) (λk a. (λy. k y) a)",
        &empty,
    )
    .unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

// =============================================================================
// Sprint 57C / 58B / 58D Closed-UTLC Witness & Adversarial Crucible Builders (`v0.8.7`)
// =============================================================================

/// Sprint 53C / 57C Active Nested `L^4 / K / D^5 / E=I` Witness `utNestLK4D5E1`:
/// generates `~2^{163}` freely reduced `F_2` reflection-key lengths in `W = *_o C_2`!
pub fn make_ut_nest_lk4d5e1(arena: &mut TermArena) -> TermId {
    let mut d_chain = db_d(arena);
    for _ in 0..4 {
        let d = db_d(arena);
        let v0 = arena.var(0);
        let lifted = db_lift(arena, d_chain, 1);
        let ap1 = arena.app(v0, lifted);
        let ap2 = arena.app(d, ap1);
        d_chain = arena.lam(ap2);
    }
    let k = db_k(arena);
    let v0 = arena.var(0);
    let id1 = db_id(arena);
    let id2 = db_id(arena);
    let v0_i = arena.app(v0, id1);
    let k_v0i = arena.app(k, v0_i);
    let k_v0i_id2 = arena.app(k_v0i, id2);
    let inner = arena.lam(k_v0i_id2);
    let l4 = db_l_pow(arena, 4, inner);
    let d_end = db_d(arena);
    let a1 = arena.app(l4, d_chain);
    let tm = arena.app(a1, d_end);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 53C / 57C Shifted-Duplicator `RC2_Dsh1(k)` = `(C2 ((C2^k FLIP) C2G)) D_SH1`:
/// `FLIP = λ^3. (2 0 1)`, `C2G = λ^2. (1 (0 1))`, `D_SH1 = λ. ((λ. (1 1)) I)`.
pub fn make_rc2_dsh1(arena: &mut TermArena, k: usize) -> TermId {
    let flip = {
        let v2 = arena.var(2);
        let v0 = arena.var(0);
        let v1 = arena.var(1);
        let a1 = arena.app(v2, v0);
        let a2 = arena.app(a1, v1);
        db_lams(arena, 3, a2)
    };
    let c2g = {
        let v1a = arena.var(1);
        let v0 = arena.var(0);
        let v1b = arena.var(1);
        let a1 = arena.app(v0, v1b);
        let a2 = arena.app(v1a, a1);
        db_lams(arena, 2, a2)
    };
    let d_sh1 = {
        let v1a = arena.var(1);
        let v1b = arena.var(1);
        let v1_ab = arena.app(v1a, v1b);
        let l1 = arena.lam(v1_ab);
        let id = db_id(arena);
        let l1_id = arena.app(l1, id);
        arena.lam(l1_id)
    };
    let mut t = flip;
    for _ in 0..k {
        let c2 = arena.church(2);
        t = arena.app(c2, t);
    }
    let c2_top = arena.church(2);
    let tc2g = arena.app(t, c2g);
    let c2_tc2g = arena.app(c2_top, tc2g);
    let tm = arena.app(c2_tc2g, d_sh1);
    debug_assert!(arena.is_closed(tm));
    tm
}

fn make_cant_fn_ua(arena: &mut TermArena, k: usize) -> TermId {
    let empty = HashMap::new();
    let id = db_id(arena);
    let base = make_ut_ua(arena);
    let spacer = make_ut_ub(arena);
    let core = parse_named(arena, "((λa. a a) (λa. a (λb. a)))", &empty).unwrap();
    let mut env = HashMap::new();
    env.insert("I".into(), id);
    env.insert("BASE".into(), base);
    env.insert("H".into(), spacer);
    env.insert("CORE".into(), core);

    let mut body = format!("f{}", k);
    for i in (0..k).rev() {
        body = format!(
            "((λf{ip1}. {body}) (λz. (((f{i} (H (f{i} CORE))) ((λa b. b a) z)) I)))",
            ip1 = i + 1,
            i = i,
            body = body
        );
    }
    let src = format!("((λf0. {}) BASE)", body);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58B Adversarial Crucible `SqC2_Cant(k, s)` (`k >= 1, s >= 1`):
/// squares a `2^k`-piece Cantor wire `2^s` times via Church `C2^s` and applies to `ARG = KI_3 I`!
pub fn make_sq_c2_on_cant(arena: &mut TermArena, k: usize, s: usize) -> TermId {
    let id = db_id(arena);
    let wk = make_cant_fn_ua(arena, k);
    let arg = make_ki_depth(arena, 3, id);
    let mut env = HashMap::new();
    env.insert("WK".into(), wk);
    env.insert("ARG".into(), arg);

    let mut body = format!("g{} ARG", s);
    for j in (0..s).rev() {
        body = format!(
            "((λg{jp1}. {body}) (C2 g{j}))",
            jp1 = j + 1,
            j = j,
            body = body
        );
    }
    let src = format!("((λC2. ((λg0. {}) WK)) (λf x. f (f x)))", body);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58B Adversarial Crucible `CantThenSqBox(k, s)` (`k >= 1, s >= 1`):
/// `k` Cantor layers piped directly into `s` `SharedNestSq` inside-box squaring layers, applied to `KI_3 I`!
pub fn make_cant_then_sq_box(arena: &mut TermArena, k: usize, s: usize) -> TermId {
    let empty = HashMap::new();
    let id = db_id(arena);
    let base = make_ut_ua(arena);
    let spacer = make_ut_ub(arena);
    let core = parse_named(arena, "((λa. a a) (λa. a (λb. a)))", &empty).unwrap();
    let arg = make_ki_depth(arena, 3, id);
    let mut env = HashMap::new();
    env.insert("I".into(), id);
    env.insert("BASE".into(), base);
    env.insert("H".into(), spacer);
    env.insert("CORE".into(), core);
    env.insert("ARG".into(), arg);

    let mut body = format!("g{} ARG", s);
    for j in (0..s).rev() {
        body = format!(
            "((λg{jp1}. {body}) (λz. (((g{j} (g{j} CORE)) ((λa b. b a) z)) I)))",
            jp1 = j + 1,
            j = j,
            body = body
        );
    }
    body = format!("((λg0. {}) f{})", body, k);
    for i in (0..k).rev() {
        body = format!(
            "((λf{ip1}. {body}) (λz. (((f{i} (H (f{i} CORE))) ((λa b. b a) z)) I)))",
            ip1 = i + 1,
            i = i,
            body = body
        );
    }
    let src = format!("((λf0. {}) BASE)", body);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58B Adversarial Crucible `HO_CantSq(k, s)`:
/// Higher-Order DoubleConj-Cantor + Squaring (`HO_CantSq(3, 1)` reaches `7.84 × 10^{45}` naive ops!).
pub fn make_ho_cant_sq(arena: &mut TermArena, k: usize, s: usize) -> TermId {
    let env = build_double_conj_env(arena);
    let mut body = format!("g{} BBASE2 C3 C2", s);
    for j in (0..s).rev() {
        body = format!(
            "(λg{jp1}. {body}) (λx. g{j} (g{j} x))",
            jp1 = j + 1,
            j = j,
            body = body
        );
    }
    body = format!("(λg0. {}) f{}", body, k);
    for i in (0..k).rev() {
        body = format!(
            "(λf{ip1}. {body}) (λx. f{i} (HB (f{i} x)))",
            ip1 = i + 1,
            i = i,
            body = body
        );
    }
    let src = format!(
        "(λFA HB. (λf0. {}) FA) (λf. B68 (F0 (B0101 (F1 f)))) (λf. B68_01 (F2 (B01 (F3 f))))",
        body
    );
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Helper: exact `52A` `make_bf_exact_slpZ0(j, "loop_only")` (`[g^{2^j}, c_alt]^{2^j}` in `0`-COMM Beta-Free).
fn db_bf_exact_slp_z0(arena: &mut TermArena, j: usize) -> TermId {
    use std::collections::{BTreeSet, HashMap as StdMap};

    enum Op {
        Gen,
        Mul(i32, i32),
    }
    struct Prog {
        ops: Vec<Op>,
        memo: StdMap<(i32, i32), i32>,
    }
    impl Prog {
        fn new() -> Self {
            Self {
                ops: vec![Op::Gen, Op::Gen, Op::Gen],
                memo: StdMap::new(),
            }
        }
        fn mul2(&mut self, a: i32, b: i32) -> i32 {
            if let Some(&id) = self.memo.get(&(a, b)) {
                return id;
            }
            let id = self.ops.len() as i32;
            self.ops.push(Op::Mul(a, b));
            self.memo.insert((a, b), id);
            id
        }
        fn mul(&mut self, items: &[i32]) -> i32 {
            let mut acc = items[0];
            for &b in &items[1..] {
                acc = self.mul2(acc, b);
            }
            acc
        }
    }

    let mut p = Prog::new();
    let g = p.mul2(1, -2);
    let c_alt = p.mul2(-2, 1);
    let mut h = g;
    for _ in 0..j {
        h = p.mul2(h, h);
    }
    let u0 = p.mul(&[h, c_alt, -h, -c_alt]);
    let mut u = u0;
    for _ in 0..j {
        u = p.mul2(u, u);
    }

    enum Gate {
        Gen(i32),
        Pass(usize),
        Mul(usize, usize),
    }
    let ins = |p: &Prog, i: i32| -> (bool, i32, i32) {
        match p.ops[i.unsigned_abs() as usize] {
            Op::Gen => (true, i, 0),
            Op::Mul(a, b) => {
                if i > 0 {
                    (false, a, b)
                } else {
                    (false, -b, -a)
                }
            }
        }
    };
    let mut live: BTreeSet<i32> = BTreeSet::new();
    live.insert(u);
    for i in (3..p.ops.len() as i32).rev() {
        for k in [i, -i] {
            if live.contains(&k) {
                let (is_gen, a, b) = ins(&p, k);
                if !is_gen {
                    live.insert(a);
                    live.insert(b);
                }
            }
        }
    }
    let mut live_sorted: Vec<i32> = live.into_iter().collect();
    live_sorted.sort_by_key(|&x| (x.unsigned_abs(), x));
    let mut gates: Vec<Gate> = Vec::new();
    let mut gdepth: Vec<usize> = Vec::new();
    let mut reg: StdMap<i32, usize> = StdMap::new();
    let mut pad: StdMap<usize, usize> = StdMap::new();
    let extend = |gates: &mut Vec<Gate>,
                  gdepth: &mut Vec<usize>,
                  pad: &mut StdMap<usize, usize>,
                  mut idx: usize,
                  target_d: usize|
     -> usize {
        while gdepth[idx] < target_d {
            if let Some(&nxt) = pad.get(&idx) {
                idx = nxt;
            } else {
                let nid = gates.len();
                let nd = gdepth[idx] + 1;
                gates.push(Gate::Pass(idx));
                gdepth.push(nd);
                pad.insert(idx, nid);
                idx = nid;
            }
        }
        idx
    };
    for i in live_sorted {
        let (is_gen, a, b) = ins(&p, i);
        if is_gen {
            let nid = gates.len();
            gates.push(Gate::Gen(a));
            gdepth.push(0);
            reg.insert(i, nid);
        } else {
            let ra = reg[&a];
            let rb = reg[&b];
            let d = gdepth[ra].max(gdepth[rb]);
            let ea = extend(&mut gates, &mut gdepth, &mut pad, ra, d);
            let eb = extend(&mut gates, &mut gdepth, &mut pad, rb, d);
            let nid = gates.len();
            gates.push(Gate::Mul(ea, eb));
            gdepth.push(d + 1);
            reg.insert(i, nid);
        }
    }
    let mut body = arena.var(0);
    for i in (0..gates.len()).rev() {
        let t = match gates[i] {
            Gate::Gen(g_signed) => {
                let idx = (g_signed.unsigned_abs() as usize) - 1;
                let base = if g_signed > 0 {
                    db_fc(arena)
                } else {
                    db_ut_exp_lam(arena)
                };
                db_l_pow(arena, idx, base)
            }
            Gate::Pass(j_idx) => {
                let v = arena.var((i - j_idx) as u32);
                let v0 = arena.var(0);
                let ap = arena.app(v, v0);
                arena.lam(ap)
            }
            Gate::Mul(j0, j1) => {
                let mut cur = arena.var(0);
                let v0 = arena.var((i - j0) as u32);
                cur = arena.app(v0, cur);
                let v1 = arena.var((i - j1) as u32);
                cur = arena.app(v1, cur);
                arena.lam(cur)
            }
        };
        let lam_body = arena.lam(body);
        body = arena.app(lam_body, t);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 58B Adversarial Crucible `VerI_Sq(j, m, s)`:
/// `53A` `VerI_slpZ0(j, m)` `0`-COMM high-`W_ext` ladder composed with `s` layers of let-squaring (`2^s`).
pub fn make_veri_sq(arena: &mut TermArena, j: usize, m: usize, s: usize) -> TermId {
    enum LetGate {
        Val(TermId),
        Id,
        Mul(usize, usize),
    }
    let slp_j = db_bf_exact_slp_z0(arena, j);
    let mut gates: Vec<LetGate> = vec![LetGate::Val(slp_j)];
    while gates.len() < m {
        gates.push(LetGate::Id);
    }
    let mut h_idxs: Vec<usize> = Vec::with_capacity(m);
    for r in 1..=m {
        let dist = gates.len() as u32;
        let v_dr1 = arena.var(dist + (r as u32));
        let v_dr2 = arena.var(dist + (r as u32));
        let vr = arena.var(r as u32);
        let ap1 = arena.app(v_dr2, vr);
        let inner = arena.app(v_dr1, ap1);
        let mut t_h = db_lams(arena, r, inner);
        for _ in 0..r {
            let id = db_id(arena);
            t_h = arena.app(t_h, id);
        }
        let lam_h = arena.lam(t_h);
        h_idxs.push(gates.len());
        gates.push(LetGate::Val(lam_h));
    }
    let mut cur = h_idxs[0];
    for &hi in &h_idxs[1..] {
        let nxt = gates.len();
        gates.push(LetGate::Mul(hi, cur));
        cur = nxt;
    }
    for _ in 0..s {
        let nxt = gates.len();
        gates.push(LetGate::Mul(cur, cur));
        cur = nxt;
    }
    // compile_let_gates
    let mut body = arena.var(0);
    for i in (0..gates.len()).rev() {
        let t = match gates[i] {
            LetGate::Val(tid) => tid,
            LetGate::Id => db_id(arena),
            LetGate::Mul(a_idx, b_idx) => {
                let mut cur_t = arena.var(0);
                let va = arena.var((i - a_idx) as u32);
                cur_t = arena.app(va, cur_t);
                let vb = arena.var((i - b_idx) as u32);
                cur_t = arena.app(vb, cur_t);
                arena.lam(cur_t)
            }
        };
        let lam_body = arena.lam(body);
        body = arena.app(lam_body, t);
    }
    debug_assert!(arena.is_closed(body));
    body
}

fn db_chain(arena: &mut TermArena, fs: &[TermId]) -> TermId {
    let mut body = arena.var(0);
    for &f in fs {
        let lf = db_lift(arena, f, 1);
        body = arena.app(lf, body);
    }
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

fn db_ut_s284_lam(arena: &mut TermArena) -> TermId {
    // utS50 = λ(0 (λ1)), utSwap1 = λ^2(0 1), utS284 = (((D utS50) (utSwap1 I)) I), utS284Lam = λ(utS284 0)
    let v1 = arena.var(1);
    let l1 = arena.lam(v1);
    let v0 = arena.var(0);
    let v0_l1 = arena.app(v0, l1);
    let ut_s50 = arena.lam(v0_l1);

    let sw_v0 = arena.var(0);
    let sw_v1 = arena.var(1);
    let sw_app = arena.app(sw_v0, sw_v1);
    let ut_swap1 = db_lams(arena, 2, sw_app);

    let d = db_d(arena);
    let id1 = db_id(arena);
    let id2 = db_id(arena);
    let a1 = arena.app(d, ut_s50);
    let a2 = arena.app(ut_swap1, id1);
    let a3 = arena.app(a1, a2);
    let ut_s284 = arena.app(a3, id2);

    let v0_top = arena.var(0);
    let s284_v0 = arena.app(ut_s284, v0_top);
    let tm = arena.lam(s284_v0);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58D Parametric Global `w_NB = w_BF` Strictly Expanding `(H2)` Refutation Family `utEqExp_H2(k)` (`k >= 3`):
/// `utEqExp_H2(3)` has exact `ast_size == 95`, `0` COMM, `w_NB = w_BF = d_1 · d_4^{-1} · d_3^{-1}`!
pub fn make_ut_eq_exp_h2(arena: &mut TermArena, k: usize) -> TermId {
    assert!(k >= 3, "utEqExp_H2 requires k >= 3");
    let mut fk = db_k(arena);
    for _ in 0..k {
        let fc = db_fc(arena);
        fk = arena.app(fc, fk);
    }
    let sc = db_s_comb(arena);
    let kret_s = db_k_ret(arena, 1, sc);
    let l_kret_s = db_lift(arena, kret_s, 1);
    let l_fk = db_lift(arena, fk, 1);
    let v0 = arena.var(0);
    let l_fk_v0 = arena.app(l_fk, v0);
    let g_inline = arena.app(l_kret_s, l_fk_v0);

    let fc_top = db_fc(arena);
    let kret_fc = db_k_ret(arena, 1, fc_top);
    let l_kret_fc = db_lift(arena, kret_fc, 1);
    let mut body = arena.app(l_kret_fc, g_inline);
    for j in (2..=k).rev() {
        let exp = db_ut_exp_lam(arena);
        let lj = db_l_pow(arena, j, exp);
        let lifted = db_lift(arena, lj, 1);
        body = arena.app(lifted, body);
    }
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58D `COMM = 3` `(H2)` Refutation Witness `utEqExp_H2_comm3 = c_comp(utS284Lam, utEqExp_H2(3))`.
pub fn make_ut_eq_exp_h2_comm3(arena: &mut TermArena) -> TermId {
    let s284 = db_ut_s284_lam(arena);
    let h2_3 = make_ut_eq_exp_h2(arena, 3);
    let tm = db_c_comp(arena, s284, h2_3);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58D Globally `w_NB = w_BF` `0`-COMM PSPACE-Complete TopSign Witness `T_EQ_TQBF(Phi)`:
/// compiles strict QBF `(prefix, matrix)` with generators:
/// `{+1: L^6(FC), +2: L^7(FC), -1: chain(H2_3, L^1(H2_3), L^4(FC)), -2: chain(H2_3, L^2(H2_3), L^5(FC))}`.
/// Returns `(root, circuit_depth, gate_count)`.
pub fn make_t_eq_tqbf(
    arena: &mut TermArena,
    prefix: &str,
    matrix: &QbfMatrix,
) -> (TermId, usize, usize) {
    use std::collections::{BTreeSet, HashMap as StdMap};

    enum Op {
        Gen,
        Mul(i32, i32),
    }
    struct Prog {
        ops: Vec<Op>,
        memo: StdMap<(i32, i32), i32>,
    }
    impl Prog {
        fn new() -> Self {
            Self {
                ops: vec![Op::Gen, Op::Gen, Op::Gen],
                memo: StdMap::new(),
            }
        }
        fn mul2(&mut self, a: i32, b: i32) -> i32 {
            if let Some(&id) = self.memo.get(&(a, b)) {
                return id;
            }
            let id = self.ops.len() as i32;
            self.ops.push(Op::Mul(a, b));
            self.memo.insert((a, b), id);
            id
        }
        fn mul(&mut self, items: &[i32]) -> i32 {
            let mut acc = items[0];
            for &b in &items[1..] {
                acc = self.mul2(acc, b);
            }
            acc
        }
        fn conj(&mut self, a: i32, b: i32) -> i32 {
            self.mul(&[-b, a, b])
        }
    }

    let pref_bytes = prefix.as_bytes();
    let n = pref_bytes.len();
    let mut p = Prog::new();
    let (c, c1) = (1i32, 2i32);
    let c2 = p.conj(c1, c);
    let c3 = p.conj(c2, c);
    let b = p.mul(&[c1, c1, -c2, -c1]);
    let d = p.mul(&[c1, c2, c2, -c3, -c2, -c1]);
    let e = p.conj(d, b);
    let ce_b = p.conj(e, b);
    let g_reg = p.mul(&[ce_b, -e]);

    let mut powers = vec![c];
    for _ in 0..n {
        let last = *powers.last().unwrap();
        let nxt = p.mul2(last, last);
        powers.push(nxt);
    }
    let repeat = |p: &mut Prog, mut u: i32, start: usize, end: usize| -> i32 {
        for k in start..end {
            let cu = p.conj(u, powers[k]);
            u = p.mul2(u, cu);
        }
        u
    };
    let big_b = repeat(&mut p, b, 0, n);
    let big_d = repeat(&mut p, d, 0, n);
    let big_t = repeat(&mut p, g_reg, 0, n);
    let mut variables = Vec::with_capacity(n);
    for i in 0..n {
        let r0 = repeat(&mut p, g_reg, 0, i);
        let cj = p.conj(r0, powers[i]);
        variables.push(repeat(&mut p, cj, i + 1, n));
    }

    fn negate(p: &mut Prog, big_t: i32, u: i32) -> i32 {
        p.mul2(-u, big_t)
    }
    fn conjunction(p: &mut Prog, big_b: i32, big_d: i32, u: i32, v: i32) -> i32 {
        let a = p.conj(u, big_d);
        let mbd = p.mul2(-big_b, big_d);
        let z = p.conj(v, mbd);
        p.mul(&[-a, -z, a, z])
    }
    fn disjunction(p: &mut Prog, big_b: i32, big_d: i32, big_t: i32, u: i32, v: i32) -> i32 {
        let nu = negate(p, big_t, u);
        let nv = negate(p, big_t, v);
        let c_uv = conjunction(p, big_b, big_d, nu, nv);
        negate(p, big_t, c_uv)
    }
    fn eval_ast(
        p: &mut Prog,
        vars: &[i32],
        big_b: i32,
        big_d: i32,
        big_t: i32,
        m: &QbfMatrix,
    ) -> i32 {
        match m {
            QbfMatrix::Bool(true) => big_t,
            QbfMatrix::Bool(false) => p.mul2(-big_t, big_t),
            QbfMatrix::Var(idx) => vars[*idx],
            QbfMatrix::Not(sub) => {
                let s = eval_ast(p, vars, big_b, big_d, big_t, sub);
                negate(p, big_t, s)
            }
            QbfMatrix::And(l, r) => {
                let x = eval_ast(p, vars, big_b, big_d, big_t, l);
                let y = eval_ast(p, vars, big_b, big_d, big_t, r);
                conjunction(p, big_b, big_d, x, y)
            }
            QbfMatrix::Or(l, r) => {
                let x = eval_ast(p, vars, big_b, big_d, big_t, l);
                let y = eval_ast(p, vars, big_b, big_d, big_t, r);
                disjunction(p, big_b, big_d, big_t, x, y)
            }
        }
    }

    let mut u = eval_ast(&mut p, &variables, big_b, big_d, big_t, matrix);
    for (i, &qb) in pref_bytes.iter().rev().enumerate() {
        let shifted = p.conj(u, -powers[i]);
        u = if qb == b'A' {
            conjunction(&mut p, big_b, big_d, u, shifted)
        } else {
            disjunction(&mut p, big_b, big_d, big_t, u, shifted)
        };
    }
    let h = p.mul(&[c1, c2, c3, -c1, -c1, -c]);
    let mut out = negate(&mut p, big_t, u);
    out = p.mul(&[out, out, -g_reg]);
    let output = p.conj(out, h);

    enum Gate {
        Gen(i32),
        Pass(usize),
        Mul(usize, usize),
    }
    let ins = |p: &Prog, i: i32| -> (bool, i32, i32) {
        match p.ops[i.unsigned_abs() as usize] {
            Op::Gen => (true, i, 0),
            Op::Mul(a, b) => {
                if i > 0 {
                    (false, a, b)
                } else {
                    (false, -b, -a)
                }
            }
        }
    };
    let mut live: BTreeSet<i32> = BTreeSet::new();
    live.insert(output);
    for i in (3..p.ops.len() as i32).rev() {
        for k in [i, -i] {
            if live.contains(&k) {
                let (is_gen, a, b) = ins(&p, k);
                if !is_gen {
                    live.insert(a);
                    live.insert(b);
                }
            }
        }
    }
    let mut live_sorted: Vec<i32> = live.into_iter().collect();
    live_sorted.sort_by_key(|&x| (x.unsigned_abs(), x));
    let mut gates: Vec<Gate> = Vec::new();
    let mut gdepth: Vec<usize> = Vec::new();
    let mut reg: StdMap<i32, usize> = StdMap::new();
    let mut pad: StdMap<usize, usize> = StdMap::new();
    let extend = |gates: &mut Vec<Gate>,
                  gdepth: &mut Vec<usize>,
                  pad: &mut StdMap<usize, usize>,
                  mut idx: usize,
                  target_d: usize|
     -> usize {
        while gdepth[idx] < target_d {
            if let Some(&nxt) = pad.get(&idx) {
                idx = nxt;
            } else {
                let nid = gates.len();
                let nd = gdepth[idx] + 1;
                gates.push(Gate::Pass(idx));
                gdepth.push(nd);
                pad.insert(idx, nid);
                idx = nid;
            }
        }
        idx
    };
    for i in live_sorted {
        let (is_gen, a, b) = ins(&p, i);
        if is_gen {
            let nid = gates.len();
            gates.push(Gate::Gen(a));
            gdepth.push(0);
            reg.insert(i, nid);
        } else {
            let ra = reg[&a];
            let rb = reg[&b];
            let d = gdepth[ra].max(gdepth[rb]);
            let ea = extend(&mut gates, &mut gdepth, &mut pad, ra, d);
            let eb = extend(&mut gates, &mut gdepth, &mut pad, rb, d);
            let nid = gates.len();
            gates.push(Gate::Mul(ea, eb));
            gdepth.push(d + 1);
            reg.insert(i, nid);
        }
    }
    let depth = *gdepth.last().unwrap();
    let gate_count = gates.len();

    let r = depth + 7;
    let s = depth + 8;
    let vr = arena.var(r as u32);
    let id1 = db_id(arena);
    let ap_r = arena.app(vr, id1);
    let lam_r = db_lams(arena, r, ap_r);
    let outer_lam = arena.lam(lam_r);
    let id2 = db_id(arena);
    let kr = db_k_ret(arena, s, id2);
    let v0_top = arena.var(0);
    let call_top = arena.app(v0_top, kr);
    let mut body = arena.app(outer_lam, call_top);

    for i in (0..gates.len()).rev() {
        let t = match gates[i] {
            Gate::Gen(g_signed) => match g_signed {
                1 => {
                    let fc = db_fc(arena);
                    db_l_pow(arena, 6, fc)
                }
                2 => {
                    let fc = db_fc(arena);
                    db_l_pow(arena, 7, fc)
                }
                -1 => {
                    let h1 = make_ut_eq_exp_h2(arena, 3);
                    let h2 = make_ut_eq_exp_h2(arena, 3);
                    let l1h = db_l_pow(arena, 1, h2);
                    let fc = db_fc(arena);
                    let l4fc = db_l_pow(arena, 4, fc);
                    db_chain(arena, &[h1, l1h, l4fc])
                }
                -2 => {
                    let h1 = make_ut_eq_exp_h2(arena, 3);
                    let h2 = make_ut_eq_exp_h2(arena, 3);
                    let l2h = db_l_pow(arena, 2, h2);
                    let fc = db_fc(arena);
                    let l5fc = db_l_pow(arena, 5, fc);
                    db_chain(arena, &[h1, l2h, l5fc])
                }
                other => panic!("unexpected T_EQ_TQBF generator {}", other),
            },
            Gate::Pass(j_idx) => {
                let v = arena.var((i - j_idx) as u32);
                let v0 = arena.var(0);
                let ap = arena.app(v, v0);
                arena.lam(ap)
            }
            Gate::Mul(j0, j1) => {
                let mut cur = arena.var(0);
                let v0 = arena.var((i - j0) as u32);
                cur = arena.app(v0, cur);
                let v1 = arena.var((i - j1) as u32);
                cur = arena.app(v1, cur);
                arena.lam(cur)
            }
        };
        let lam_body = arena.lam(body);
        body = arena.app(lam_body, t);
    }
    debug_assert!(arena.is_closed(body));
    (body, depth, gate_count)
}

/// Sprint 58D `j = 0` Half-Barrier Witness `utM1` (`ast_size == 15`):
/// `D (λ(0 (λ(1 (λ(1 0))))))`.
pub fn make_ut_m1(arena: &mut TermArena) -> TermId {
    let v1a = arena.var(1);
    let v0a = arena.var(0);
    let ap_in = arena.app(v1a, v0a);
    let l_inner = arena.lam(ap_in);
    let v1b = arena.var(1);
    let ap_mid = arena.app(v1b, l_inner);
    let l_mid = arena.lam(ap_mid);
    let v0b = arena.var(0);
    let ap_out = arena.app(v0b, l_mid);
    let l_out = arena.lam(ap_out);
    let d = db_d(arena);
    let tm = arena.app(d, l_out);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 58D Direct Church-Boolean Live-`PN` Readout Witness `ReadPN(val)` (`ast_size == 23`):
/// `(((if val { CT } else { CF }) (λ(0 D))) (λ(0 I))) KDUP` (`True`: `COMM=1, ANN=2`; `False`: `COMM=0, ANN=1`).
pub fn make_read_pn(arena: &mut TermArena, val: bool) -> TermId {
    let b = if val {
        db_k(arena) // CT = λ^2 1
    } else {
        let v0 = arena.var(0);
        db_lams(arena, 2, v0) // CF = λ^2 0
    };
    let d = db_d(arena);
    let v0d = arena.var(0);
    let ap_t = arena.app(v0d, d);
    let br_t = arena.lam(ap_t);
    let id = db_id(arena);
    let v0i = arena.var(0);
    let ap_f = arena.app(v0i, id);
    let br_f = arena.lam(ap_f);
    let kdup = db_kdup(arena);
    let a1 = arena.app(b, br_t);
    let a2 = arena.app(a1, br_f);
    let tm = arena.app(a2, kdup);
    debug_assert!(arena.is_closed(tm));
    tm
}

// =============================================================================
// Sprint 60B / 60D / 60E Closed-UTLC Verification & Coupled-Family Constructors
// =============================================================================

fn db_left_chain(arena: &mut TermArena, n: usize, var_idx: u32) -> TermId {
    assert!(n >= 1);
    let mut e = arena.var(var_idx);
    for _ in 1..n {
        let v = arena.var(var_idx);
        e = arena.app(e, v);
    }
    e
}

fn db_right_chain(arena: &mut TermArena, n: usize, var_idx: u32) -> TermId {
    assert!(n >= 1);
    let mut e = arena.var(var_idx);
    for _ in 1..n {
        let v = arena.var(var_idx);
        e = arena.app(v, e);
    }
    e
}

/// Sprint 60D Minimal `P.0` Contraction Witness `utP0Contract` (`ast_size == 13`):
/// `D (λ ((λ (1 0)) I))`.
/// At step 4 (both `NB` and `BF`), live `P` fan has `w = X` (`w(1) = 1/2 < 1`),
/// while `β(P) = 2` (`fanPt = 5/2`) and `w(β(P)) = 1 >= 1`!
pub fn make_ut_p0_contract(arena: &mut TermArena) -> TermId {
    let d = db_d(arena);
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let ap_in = arena.app(v1, v0);
    let lam_in = arena.lam(ap_in);
    let id = db_id(arena);
    let ap_body = arena.app(lam_in, id);
    let lam_out = arena.lam(ap_body);
    let tm = arena.app(d, lam_out);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 13);
    tm
}

/// Sprint 60D Machine-Proved `COMM = 3` `(H1)` Witness `utComm3Kret` (`ast_size == 39`):
/// halts at `62` steps (`COMM = 3`, single-`L` NF `root = id`) with exact Lean-certified
/// `NB` loop `(1/16, 1/8, 1/4, 1/2) -> (1/32, 1/16, 1/4, 1/2)` and
/// `BF` loop `(1/16, 1/8, 1/4, 1/2) -> (1/32, 1/16, 1/8, 1/2)`.
pub fn make_ut_comm3_kret(arena: &mut TermArena) -> TermId {
    // kret = λ^2 ((λ (0 I)) (λ 1))
    let id0 = db_id(arena);
    let v0a = arena.var(0);
    let ap_0i = arena.app(v0a, id0);
    let l_0i = arena.lam(ap_0i);
    let v1a = arena.var(1);
    let l_1 = arena.lam(v1a);
    let ap_kr = arena.app(l_0i, l_1);
    let kret = db_lams(arena, 2, ap_kr);

    // inner = (((D (λ (0 (λ 1)))) ((λ^2 (0 1)) I)) I) I
    let d = db_d(arena);
    let v1b = arena.var(1);
    let l_v1 = arena.lam(v1b);
    let v0b = arena.var(0);
    let ap_s50 = arena.app(v0b, l_v1);
    let s50 = arena.lam(ap_s50);
    let d_s50 = arena.app(d, s50);

    let sw0 = arena.var(0);
    let sw1 = arena.var(1);
    let sw_ap = arena.app(sw0, sw1);
    let swap1 = db_lams(arena, 2, sw_ap);
    let id1 = db_id(arena);
    let sw_id = arena.app(swap1, id1);

    let a1 = arena.app(d_s50, sw_id);
    let id2 = db_id(arena);
    let a2 = arena.app(a1, id2);
    let id3 = db_id(arena);
    let inner = arena.app(a2, id3);

    // λ ((kret inner) 0)
    let kret_in = arena.app(kret, inner);
    let v0_top = arena.var(0);
    let top_ap = arena.app(kret_in, v0_top);
    let tm = arena.lam(top_ap);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 39);
    tm
}

/// Sprint 48E / 59C / 60B Parametric Nested Block `make_kv_nested(k, c_num, end_idx)`:
/// `λx_{k-1}..x_0. C_{c_num} (λc. (x_0 (x_1 (... (x_{k-1} c)))) (x_0 c)) x_{end_idx}`.
pub fn make_kv_nested(arena: &mut TermArena, k: usize, c_num: usize, end_idx: u32) -> TermId {
    assert!(k >= 1 && (end_idx as usize) < k);
    let mut inner = arena.var(0);
    for v in (1..=k).rev() {
        let vv = arena.var(v as u32);
        inner = arena.app(vv, inner);
    }
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let ap10 = arena.app(v1, v0);
    let body_ap = arena.app(inner, ap10);
    let body = arena.lam(body_ap);
    let cn = arena.church(c_num);
    let cn_body = arena.app(cn, body);
    let ve = arena.var(end_idx);
    let top = arena.app(cn_body, ve);
    let tm = db_lams(arena, k, top);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 59C / 60B / 60E Driver `make_drv_h7(a, b, right_inner)`:
/// `λ (left_chain(a, 0) (0 (inner_chain(b, 0))))`.
pub fn make_drv_h7(arena: &mut TermArena, a: usize, b: usize, right_inner: bool) -> TermId {
    let lc = db_left_chain(arena, a, 0);
    let inner = if right_inner {
        db_right_chain(arena, b, 0)
    } else {
        db_left_chain(arena, b, 0)
    };
    let v0 = arena.var(0);
    let r_ap = arena.app(v0, inner);
    let body = arena.app(lc, r_ap);
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 59C / 60B / 60C Parametric Coupled Family `Cpl_H7jK1_n{k}e{end_idx}`:
/// `make_drv_h7(5, 3, false) (make_kv_nested(k, 2, end_idx))`.
pub fn make_cpl_h7_nke(arena: &mut TermArena, k: usize, end_idx: u32) -> TermId {
    let drv = make_drv_h7(arena, 5, 3, false);
    let blk = make_kv_nested(arena, k, 2, end_idx);
    let tm = arena.app(drv, blk);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 59C / 60C 3-Way Coupled Term `Cpl_3way_L5R3_B3_N5`:
/// `(λ ((λ (((left_chain(5, 1) right_chain(3, 1)) (0 1)))) B3)) N5_E1`.
pub fn make_cpl_3way_l5r3(arena: &mut TermArena) -> TermId {
    let lc5 = db_left_chain(arena, 5, 1);
    let rc3 = db_right_chain(arena, 3, 1);
    let ap_lr = arena.app(lc5, rc3);
    let v0 = arena.var(0);
    let v1 = arena.var(1);
    let ap_01 = arena.app(v0, v1);
    let core = arena.app(ap_lr, ap_01);
    let lam_in = arena.lam(core);
    let b3 = make_kv_nested(arena, 3, 2, 0);
    let ap_b3 = arena.app(lam_in, b3);
    let lam_out = arena.lam(ap_b3);
    let n5_e1 = make_kv_nested(arena, 5, 2, 1);
    let tm = arena.app(lam_out, n5_e1);
    debug_assert!(arena.is_closed(tm));
    tm
}

fn make_cpl_h7jk1_zeroc4_body(arena: &mut TermArena, end_var_under_dbl: u32) -> TermId {
    // λ^4 ((λ (0 (0 end_var))) (λ ((1 (2 (3 (4 0)))) (1 0))))
    let ve = arena.var(end_var_under_dbl);
    let v0a = arena.var(0);
    let ap_0e = arena.app(v0a, ve);
    let v0b = arena.var(0);
    let ap_dbl = arena.app(v0b, ap_0e);
    let dbl = arena.lam(ap_dbl);

    let mut chain = arena.var(0);
    for v in (1..=4u32).rev() {
        let vv = arena.var(v);
        chain = arena.app(vv, chain);
    }
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let ap10 = arena.app(v1, v0);
    let ap_body = arena.app(chain, ap10);
    let body = arena.lam(ap_body);

    let ap_top = arena.app(dbl, body);
    let tm = db_lams(arena, 4, ap_top);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 60E 38-Cell Zero-Church Coupled Twin Side-A Witness `Cpl_H7jK1_ZeroC4e1` (`ast_size == 44`):
/// `utDrvH7jK1 (λ^4 ((λ (0 (0 2))) (λ ((1 (2 (3 (4 0)))) (1 0)))))`.
pub fn make_cpl_h7jk1_zeroc4e1(arena: &mut TermArena) -> TermId {
    let drv = make_drv_h7(arena, 5, 3, false);
    let body = make_cpl_h7jk1_zeroc4_body(arena, 2);
    let tm = arena.app(drv, body);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 44);
    tm
}

/// Sprint 60E 38-Cell Zero-Church Coupled Twin Side-B Witness `Cpl_H7jK1_ZeroC4e2` (`ast_size == 44`):
/// `utDrvH7jK1 (λ^4 ((λ (0 (0 3))) (λ ((1 (2 (3 (4 0)))) (1 0)))))`.
pub fn make_cpl_h7jk1_zeroc4e2(arena: &mut TermArena) -> TermId {
    let drv = make_drv_h7(arena, 5, 3, false);
    let body = make_cpl_h7jk1_zeroc4_body(arena, 3);
    let tm = arena.app(drv, body);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 44);
    tm
}

// =============================================================================
// Sprint 62B / 62D / 62E Closed-UTLC Verification & Pantheon Constructors (`v0.8.9`)
// =============================================================================

/// Sprint 55D / 60B / 61B / 62B primitive bump wrapper `u_pr6(f) = λ(w_wrap(S_COMB) ((lift(f, 1) K) 0))`.
pub fn make_u_pr6(arena: &mut TermArena, f: TermId) -> TermId {
    let tm = db_u_pr6(arena, f);
    debug_assert!(arena.is_closed(tm));
    tm
}

fn db_l_op(arena: &mut TermArena) -> TermId {
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let ap = arena.app(v1, v0);
    db_lams(arena, 2, ap)
}

/// Sprint 62B `O(k)`-AST closed-UTLC shift operator `(C2^k L_OP) target = L^{2^k}(target)`.
pub fn make_sk_app(arena: &mut TermArena, k: usize, target: TermId) -> TermId {
    let v0 = arena.var(0);
    let lt = db_lift(arena, target, (k + 2) as u32);
    let mut cur = arena.app(v0, lt);
    for j in (0..k).rev() {
        let lam_cur = arena.lam(cur);
        let vj1 = arena.var((j + 1) as u32);
        let v0j = arena.var(0);
        let ap_j = arena.app(vj1, v0j);
        cur = arena.app(lam_cur, ap_j);
    }
    let l_op = db_l_op(arena);
    let l_op_1 = db_lift(arena, l_op, 1);
    let lam_cur = arena.lam(cur);
    let inner = arena.app(lam_cur, l_op_1);
    let outer_lam = arena.lam(inner);
    let c2 = arena.church(2);
    let tm = arena.app(outer_lam, c2);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 60B / 62B generalized 3-way coupled driver:
/// `(λ ((λ (((left_chain(a, 1) right_chain(b, 1)) (0 1)))) t_inner)) t_outer`.
pub fn make_cpl_3way_custom(
    arena: &mut TermArena,
    t_outer: TermId,
    t_inner: TermId,
    a: usize,
    b: usize,
) -> TermId {
    let lca = db_left_chain(arena, a, 1);
    let rcb = db_right_chain(arena, b, 1);
    let ap_lr = arena.app(lca, rcb);
    let v0 = arena.var(0);
    let v1 = arena.var(1);
    let ap_01 = arena.app(v0, v1);
    let core = arena.app(ap_lr, ap_01);
    let lam_in = arena.lam(core);
    let ap_in = arena.app(lam_in, t_inner);
    let lam_out = arena.lam(ap_in);
    let tm = arena.app(lam_out, t_outer);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 62B Record-Holder `Cpl3way(L^16(N4)_Sk, B3)` (`ast_size == 114`, `W_fused(BF) = 20`!):
/// `make_cpl_3way_custom(make_sk_app(4, make_kv_nested(4, 2, 1)), make_kv_nested(3, 2, 0), 5, 3)`.
pub fn make_cpl_3way_l16_n4_sk_b3(arena: &mut TermArena) -> TermId {
    let n4_e1 = make_kv_nested(arena, 4, 2, 1);
    let sk4_n4 = make_sk_app(arena, 4, n4_e1);
    let b3 = make_kv_nested(arena, 3, 2, 0);
    let tm = make_cpl_3way_custom(arena, sk4_n4, b3, 5, 3);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 114);
    tm
}

/// Sprint 61B / 62B Closed-UTLC Transient-Crossing Rocket `ExpRocket(k)` (`|t| = 15k + 167`):
/// `let C2 = C2; S0 = L_OP; S_{i} = C2 S_{i-1} (1..=k+1); B0 = u_pr6(FC);`
/// `B_i = λ(B_{i-1} ((S_i B_{i-1}) 0)) (1..=k) in λ(FC (B_k ((S_{k+1} (L^2(H2_3))) 0)))`.
pub fn make_exp_rocket(arena: &mut TermArena, k: usize) -> TermId {
    let c2 = arena.church(2);
    let l_op = db_l_op(arena);
    let fc0 = db_fc(arena);
    let bump_fc = make_u_pr6(arena, fc0);

    // Build let-chain environments matching `boss1_singularity_audit.py::make_exp_B_rocket`:
    // Binding order: C2 (idx 0), S0 (1), S1..S_{k+1} (2..k+2), B0 (k+3), B1..B_k (k+4..2k+3).
    // Total bindings = 2k + 4. At binding index `idx`, variable bound at earlier `j` has DB index `idx - 1 - j`.
    let mut rhss: Vec<TermId> = Vec::with_capacity(2 * k + 4);
    // idx 0: C2
    rhss.push(c2);
    // idx 1: S0 = lift(L_OP, 1)
    rhss.push(db_lift(arena, l_op, 1));
    // idx 2..=k+2: S_i = C2 S_{i-1}
    for i in 1..=(k + 1) {
        let cur_depth = 1 + i; // number of bound vars before this rhs
        let v_c2 = arena.var((cur_depth - 1) as u32); // C2 is at binding 0
        let v_prev = arena.var(0); // S_{i-1} is immediately preceding binding
        rhss.push(arena.app(v_c2, v_prev));
    }
    // idx k+3: B0 = lift(bump_fc, k+3)
    rhss.push(db_lift(arena, bump_fc, (k + 3) as u32));
    // idx k+4..=2k+3: B_i = λ(B_{i-1} ((S_i B_{i-1}) 0))
    for i in 1..=k {
        let cur_depth = (k + 3) + i; // bindings 0..cur_depth-1 exist outside λ
        let s_i_bind = 1 + i;
        let b_prev_bind = (k + 3) + (i - 1);
        let db_si = (cur_depth - 1 - s_i_bind + 1) as u32;
        let db_bi = (cur_depth - 1 - b_prev_bind + 1) as u32;
        let v_bi1 = arena.var(db_bi);
        let v_si = arena.var(db_si);
        let v_bi2 = arena.var(db_bi);
        let v0 = arena.var(0);
        let si_bi = arena.app(v_si, v_bi2);
        let si_bi_0 = arena.app(si_bi, v0);
        let ap = arena.app(v_bi1, si_bi_0);
        rhss.push(arena.lam(ap));
    }

    // Body under `2k + 4` lets + 1 inner λ (`d = 2k + 5`):
    // `λ(lift(FC, d) (B_k ((S_{k+1} lift(L^2(H2_3), d)) 0)))`
    let n_lets = rhss.len();
    let d = (n_lets + 1) as u32;
    let bk_bind = n_lets - 1;
    let sk1_bind = k + 2;
    let db_bk = (n_lets - 1 - bk_bind + 1) as u32;
    let db_sk1 = (n_lets - 1 - sk1_bind + 1) as u32;
    let fc_b = db_fc(arena);
    let l_fc = db_lift(arena, fc_b, d);
    let h2_3 = make_ut_eq_exp_h2(arena, 3);
    let l2_h2_3 = db_l_pow(arena, 2, h2_3);
    let l_germ = db_lift(arena, l2_h2_3, d);
    let v_sk1 = arena.var(db_sk1);
    let v_bk = arena.var(db_bk);
    let v0 = arena.var(0);
    let sk1_germ = arena.app(v_sk1, l_germ);
    let sk1_germ_0 = arena.app(sk1_germ, v0);
    let bk_ap = arena.app(v_bk, sk1_germ_0);
    let fc_ap = arena.app(l_fc, bk_ap);
    let mut tm = arena.lam(fc_ap);
    for &rhs in rhss.iter().rev() {
        let lam_tm = arena.lam(tm);
        tm = arena.app(lam_tm, rhs);
    }
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 15 * k + 167);
    tm
}

/// Sprint 62B Closed-UTLC Thue-Morse Aperiodic Shell Rocket `TM_ExpRocket(k)` (`|t| = 25k + 198`):
/// alternating `A_i = λ(A_{i-1} ((S_i B_{i-1}) 0))`, `B_i = λ(B_{i-1} ((S_i A_{i-1}) 0))`.
pub fn make_tm_exp_rocket(arena: &mut TermArena, k: usize) -> TermId {
    let c2 = arena.church(2);
    let l_op = db_l_op(arena);
    let fc0 = db_fc(arena);
    let bump_a = make_u_pr6(arena, fc0);
    let fc1 = db_fc(arena);
    let l1_fc = db_l_pow(arena, 1, fc1);
    let bump_b = make_u_pr6(arena, l1_fc);

    // Binding order: C2 (0), S0 (1), S1..S_{k+1} (2..k+2), A0 (k+3), B0 (k+4),
    // then for i=1..=k: A_i (k+3+2i), B_i (k+4+2i).
    let mut rhss: Vec<TermId> = Vec::with_capacity(3 * k + 5);
    rhss.push(c2);
    rhss.push(db_lift(arena, l_op, 1));
    for i in 1..=(k + 1) {
        let cur_depth = 1 + i;
        let v_c2 = arena.var((cur_depth - 1) as u32);
        let v_prev = arena.var(0);
        rhss.push(arena.app(v_c2, v_prev));
    }
    rhss.push(db_lift(arena, bump_a, (k + 3) as u32));
    rhss.push(db_lift(arena, bump_b, (k + 4) as u32));
    for i in 1..=k {
        let s_i_bind = 1 + i;
        let a_prev_bind = (k + 3) + 2 * (i - 1);
        let b_prev_bind = (k + 4) + 2 * (i - 1);
        // A_i at depth `d_a = k + 5 + 2*(i-1)`
        let d_a = rhss.len();
        let db_ap_a = (d_a - 1 - a_prev_bind + 1) as u32;
        let db_bp_a = (d_a - 1 - b_prev_bind + 1) as u32;
        let db_si_a = (d_a - 1 - s_i_bind + 1) as u32;
        let va1 = arena.var(db_ap_a);
        let vsi1 = arena.var(db_si_a);
        let vb1 = arena.var(db_bp_a);
        let v0a = arena.var(0);
        let s_b = arena.app(vsi1, vb1);
        let s_b_0 = arena.app(s_b, v0a);
        let ai_body = arena.app(va1, s_b_0);
        rhss.push(arena.lam(ai_body));
        // B_i at depth `d_b = d_a + 1` (A_i was just pushed!)
        let d_b = rhss.len();
        let db_ap_b = (d_b - 1 - a_prev_bind + 1) as u32;
        let db_bp_b = (d_b - 1 - b_prev_bind + 1) as u32;
        let db_si_b = (d_b - 1 - s_i_bind + 1) as u32;
        let vb2 = arena.var(db_bp_b);
        let vsi2 = arena.var(db_si_b);
        let va2 = arena.var(db_ap_b);
        let v0b = arena.var(0);
        let s_a = arena.app(vsi2, va2);
        let s_a_0 = arena.app(s_a, v0b);
        let bi_body = arena.app(vb2, s_a_0);
        rhss.push(arena.lam(bi_body));
    }

    let n_lets = rhss.len();
    let d = (n_lets + 1) as u32;
    let ak_bind = (k + 3) + 2 * k;
    let sk1_bind = k + 2;
    let db_ak = (n_lets - 1 - ak_bind + 1) as u32;
    let db_sk1 = (n_lets - 1 - sk1_bind + 1) as u32;
    let fc_b = db_fc(arena);
    let l_fc = db_lift(arena, fc_b, d);
    let h2_3 = make_ut_eq_exp_h2(arena, 3);
    let l2_h2_3 = db_l_pow(arena, 2, h2_3);
    let l_germ = db_lift(arena, l2_h2_3, d);
    let v_sk1 = arena.var(db_sk1);
    let v_ak = arena.var(db_ak);
    let v0 = arena.var(0);
    let sk1_germ = arena.app(v_sk1, l_germ);
    let sk1_germ_0 = arena.app(sk1_germ, v0);
    let ak_ap = arena.app(v_ak, sk1_germ_0);
    let fc_ap = arena.app(l_fc, ak_ap);
    let mut tm = arena.lam(fc_ap);
    for &rhs in rhss.iter().rev() {
        let lam_tm = arena.lam(tm);
        tm = arena.app(lam_tm, rhs);
    }
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 25 * k + 198);
    tm
}

/// Sprint 62D Minimal `low_dl0_at_A2` Sub-Interval Witness `utD_DI = D (D I)` (`ast_size == 12`).
pub fn make_ut_d_di(arena: &mut TermArena) -> TermId {
    let d1 = db_d(arena);
    let d2 = db_d(arena);
    let id = db_id(arena);
    let di = arena.app(d2, id);
    let tm = arena.app(d1, di);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 12);
    tm
}

/// Sprint 62D `COMM = 1` Operational `(H1)` vs `BF` Separator `utC2_D_KXI = C2 D (λx. K x I)` (`ast_size == 22`).
pub fn make_ut_c2_d_kxi(arena: &mut TermArena) -> TermId {
    let c2 = arena.church(2);
    let d = db_d(arena);
    let k = db_k(arena);
    let v0 = arena.var(0);
    let k0 = arena.app(k, v0);
    let id = db_id(arena);
    let k0i = arena.app(k0, id);
    let lam_kxi = arena.lam(k0i);
    let c2d = arena.app(c2, d);
    let tm = arena.app(c2d, lam_kxi);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 22);
    tm
}

/// Sprint 62D `COMM = 2` Multi-COMM Operational `(H1)` Witness `utC3_D_I = C3 D I` (`ast_size == 17`).
pub fn make_ut_c3_d_i(arena: &mut TermArena) -> TermId {
    let c3 = arena.church(3);
    let d = db_d(arena);
    let id = db_id(arena);
    let c3d = arena.app(c3, d);
    let tm = arena.app(c3d, id);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 17);
    tm
}

/// Sprint 61E / 62E Zero-Church body `utZeroC{k}E{end}` (`end_var_under_dbl = end_idx + 1`, so `e1 => 2`, `e2 => 3`).
pub fn make_zeroc_body(arena: &mut TermArena, k: usize, end_var_under_dbl: u32) -> TermId {
    assert!(k >= 2 && (end_var_under_dbl as usize) <= k);
    let ve = arena.var(end_var_under_dbl);
    let v0a = arena.var(0);
    let ap_0e = arena.app(v0a, ve);
    let v0b = arena.var(0);
    let ap_dbl = arena.app(v0b, ap_0e);
    let dbl = arena.lam(ap_dbl);

    let mut chain = arena.var(0);
    for v in (1..=(k as u32)).rev() {
        let vv = arena.var(v);
        chain = arena.app(vv, chain);
    }
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let ap10 = arena.app(v1, v0);
    let ap_body = arena.app(chain, ap10);
    let body = arena.lam(ap_body);

    let ap_top = arena.app(dbl, body);
    let tm = db_lams(arena, k, ap_top);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 62E `62`-Cell Exact Twin Side-A Witness `DblZeroC_k4e1_k5e1` (`ast_size == 76`, `62` `S8Net` cells):
/// `(λ. (λ. (left_chain(5, 1) left_chain(5, 0))) utZeroC5E1Body) utZeroC4E1Body`.
pub fn make_dbl_zeroc_k4e1_k5e1(arena: &mut TermArena) -> TermId {
    let lc1 = db_left_chain(arena, 5, 1);
    let lc0 = db_left_chain(arena, 5, 0);
    let core = arena.app(lc1, lc0);
    let lam_in = arena.lam(core);
    let zc5e1 = make_zeroc_body(arena, 5, 2);
    let ap_in = arena.app(lam_in, zc5e1);
    let lam_out = arena.lam(ap_in);
    let zc4e1 = make_zeroc_body(arena, 4, 2);
    let tm = arena.app(lam_out, zc4e1);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 76);
    tm
}

/// Sprint 62E `62`-Cell Exact Twin Side-B Witness `DblZeroC_k5e1_k4e2` (`ast_size == 76`, `62` `S8Net` cells):
/// `(λ. (λ. (left_chain(5, 1) left_chain(5, 0))) utZeroC4E2Body) utZeroC5E1Body`.
pub fn make_dbl_zeroc_k5e1_k4e2(arena: &mut TermArena) -> TermId {
    let lc1 = db_left_chain(arena, 5, 1);
    let lc0 = db_left_chain(arena, 5, 0);
    let core = arena.app(lc1, lc0);
    let lam_in = arena.lam(core);
    let zc4e2 = make_zeroc_body(arena, 4, 3);
    let ap_in = arena.app(lam_in, zc4e2);
    let lam_out = arena.lam(ap_in);
    let zc5e1 = make_zeroc_body(arena, 5, 2);
    let tm = arena.app(lam_out, zc5e1);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 76);
    tm
}

/// Sprint 61E `58`-Cell Double-Zero-Church Witness `DblZeroC_k4e1_k4e2` (`ast_size == 71`).
pub fn make_dbl_zeroc_k4e1_k4e2(arena: &mut TermArena) -> TermId {
    let lc1 = db_left_chain(arena, 5, 1);
    let lc0 = db_left_chain(arena, 5, 0);
    let core = arena.app(lc1, lc0);
    let lam_in = arena.lam(core);
    let zc4e2 = make_zeroc_body(arena, 4, 3);
    let ap_in = arena.app(lam_in, zc4e2);
    let lam_out = arena.lam(ap_in);
    let zc4e1 = make_zeroc_body(arena, 4, 2);
    let tm = arena.app(lam_out, zc4e1);
    debug_assert!(arena.is_closed(tm));
    tm
}

// =============================================================================
// Sprint 64B / 64D / 64E Closed-UTLC World-Record & Crucible Constructors (`v0.9.0`)
// =============================================================================

/// Sprint 64B Boss-1 World Record `Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7, 3)` (`ast_size == 609`, `W_online = 37`!).
pub fn make_cpl_3way_l32_rk5_n4_sk_rk5_b3(arena: &mut TermArena) -> TermId {
    let rk5_a = make_exp_rocket(arena, 5);
    let n4_e1 = make_kv_nested(arena, 4, 2, 1);
    let rk5_n4 = arena.app(rk5_a, n4_e1);
    let outer = make_sk_app(arena, 5, rk5_n4);
    let rk5_b = make_exp_rocket(arena, 5);
    let b3 = make_kv_nested(arena, 3, 2, 0);
    let inner = arena.app(rk5_b, b3);
    let tm = make_cpl_3way_custom(arena, outer, inner, 7, 3);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 609);
    tm
}

/// Sprint 64B Tier-4 Thue-Morse Boss-1 Record `Cpl3(L^32(tmrk4 N4)_Sk, B3, 7, 3)` (`ast_size == 422`, `W = 34`!).
pub fn make_cpl_3way_l32_tmrk4_n4_sk_b3(arena: &mut TermArena) -> TermId {
    let tmrk4 = make_tm_exp_rocket(arena, 4);
    let n4_e1 = make_kv_nested(arena, 4, 2, 1);
    let tmrk4_n4 = arena.app(tmrk4, n4_e1);
    let outer = make_sk_app(arena, 5, tmrk4_n4);
    let b3 = make_kv_nested(arena, 3, 2, 0);
    let tm = make_cpl_3way_custom(arena, outer, b3, 7, 3);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 422);
    tm
}

/// Sprint 64B Pure `L^32` Record `Cpl3(L^32(N4)_Sk, B3, 7, 3)` (`ast_size == 123`, `W = 30`!).
pub fn make_cpl_3way_l32_n4_sk_b3(arena: &mut TermArena) -> TermId {
    let n4_e1 = make_kv_nested(arena, 4, 2, 1);
    let outer = make_sk_app(arena, 5, n4_e1);
    let b3 = make_kv_nested(arena, 3, 2, 0);
    let tm = make_cpl_3way_custom(arena, outer, b3, 7, 3);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 123);
    tm
}

/// Sprint 64B Compact `ast <= 90` Record `Cpl3(L^16(N4)_Sk, I, 5, 2)` (`ast_size == 89`, `W = 25`!).
pub fn make_cpl_3way_l16_n4_sk_i_5_2(arena: &mut TermArena) -> TermId {
    let n4_e1 = make_kv_nested(arena, 4, 2, 1);
    let outer = make_sk_app(arena, 4, n4_e1);
    let id = db_id(arena);
    let tm = make_cpl_3way_custom(arena, outer, id, 5, 2);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 89);
    tm
}

/// Sprint 64D Double-Parametric Nested Multi-`COMM` `(H1)` Witness `C_m (C_n D) (λx. K x I)`:
/// emits `COMM = m * n - 1`, NB reaches exact `id` (`(H1)` holds), BF refutes `(H1)` (`1/2 ↦ 3/4`)!
pub fn make_ut_cm_cn_d_kxi(arena: &mut TermArena, m: usize, n: usize) -> TermId {
    let cm = arena.church(m);
    let cn = arena.church(n);
    let d = db_d(arena);
    let cnd = arena.app(cn, d);
    let cm_cnd = arena.app(cm, cnd);
    let k = db_k(arena);
    let v0 = arena.var(0);
    let k0 = arena.app(k, v0);
    let id = db_id(arena);
    let k0i = arena.app(k0, id);
    let lam_kxi = arena.lam(k0i);
    let tm = arena.app(cm_cnd, lam_kxi);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 64D Zero-Axiom Kernel Witness #1: `utC2C3_D_KXI = C2 (C3 D) (λx. K x I)` (`ast == 32`, `53` steps, `COMM == 5`).
pub fn make_ut_c2c3_d_kxi(arena: &mut TermArena) -> TermId {
    let tm = make_ut_cm_cn_d_kxi(arena, 2, 3);
    debug_assert_eq!(arena.ast_size(tm), 32);
    tm
}

/// Sprint 64D Zero-Axiom Kernel Witness #2: `utC3C3_D_KXI = C3 (C3 D) (λx. K x I)` (`ast == 34`, `74` steps, `COMM == 8`).
pub fn make_ut_c3c3_d_kxi(arena: &mut TermArena) -> TermId {
    let tm = make_ut_cm_cn_d_kxi(arena, 3, 3);
    debug_assert_eq!(arena.ast_size(tm), 34);
    tm
}

/// Sprint 64D Zero-Axiom Kernel Witness #3: `utC2C2C2_D_KXI = C2 (C2 (C2 D)) (λx. K x I)` (`ast == 38`, `67` steps, `COMM == 7`).
pub fn make_ut_c2c2c2_d_kxi(arena: &mut TermArena) -> TermId {
    let c2a = arena.church(2);
    let c2b = arena.church(2);
    let c2c = arena.church(2);
    let d = db_d(arena);
    let inner = arena.app(c2c, d);
    let mid = arena.app(c2b, inner);
    let outer = arena.app(c2a, mid);
    let k = db_k(arena);
    let v0 = arena.var(0);
    let k0 = arena.app(k, v0);
    let id = db_id(arena);
    let k0i = arena.app(k0, id);
    let lam_kxi = arena.lam(k0i);
    let tm = arena.app(outer, lam_kxi);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 38);
    tm
}

/// Sprint 64D `HIGH_B_GAP` Boundary Discovery Witness `evo_325` (`ast_size == 23`):
/// `I (λ (((λ ((λ 1) (λ ((0 I) (0 I))))) 0) I))` — triggers strict `eff.lo = 5/4 > 1 = fan.hi`
/// `HighSlackIntv` gap at Step 5 (`NB`) with `0` `UnifiedSubIntvSlackCtxCert` violations!
pub fn make_evo_325(arena: &mut TermArena) -> TermId {
    let id_top = db_id(arena);
    let v1 = arena.var(1);
    let l1 = arena.lam(v1);
    let v0a = arena.var(0);
    let id_a = db_id(arena);
    let a0 = arena.app(v0a, id_a);
    let v0b = arena.var(0);
    let id_b = db_id(arena);
    let a1 = arena.app(v0b, id_b);
    let a01 = arena.app(a0, a1);
    let l_dup = arena.lam(a01);
    let ap_in = arena.app(l1, l_dup);
    let l_in = arena.lam(ap_in);
    let v0_out = arena.var(0);
    let ap1 = arena.app(l_in, v0_out);
    let id_c = db_id(arena);
    let ap2 = arena.app(ap1, id_c);
    let l_out = arena.lam(ap2);
    let tm = arena.app(id_top, l_out);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 23);
    tm
}

/// Sprint 64E Atlas #21 (`e3` Mirror Twin Side A, dormant-`e3`, `ast == 76`, `62` S8Net cells):
/// `(λ. (λ. (left_chain(6, 1) right_chain(4, 0))) utZeroC5E3Body) utZeroC4E1Body`.
pub fn make_asym_l6r4_zc4e1_zc5e3(arena: &mut TermArena) -> TermId {
    let lc6 = db_left_chain(arena, 6, 1);
    let rc4 = db_right_chain(arena, 4, 0);
    let core = arena.app(lc6, rc4);
    let lam_in = arena.lam(core);
    let zc5e3 = make_zeroc_body(arena, 5, 4);
    let ap_in = arena.app(lam_in, zc5e3);
    let lam_out = arena.lam(ap_in);
    let zc4e1 = make_zeroc_body(arena, 4, 2);
    let tm = arena.app(lam_out, zc4e1);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 76);
    tm
}

/// Sprint 64E Atlas #22 (`e3` Mirror Twin Side B, active-`e3` `1^4`, `ast == 76`, `62` S8Net cells):
/// `(λ. (λ. (right_chain(4, 1) left_chain(6, 0))) utZeroC5E3Body) utZeroC4E1Body`.
pub fn make_asym_r4l6_zc4e1_zc5e3(arena: &mut TermArena) -> TermId {
    let rc4 = db_right_chain(arena, 4, 1);
    let lc6 = db_left_chain(arena, 6, 0);
    let core = arena.app(rc4, lc6);
    let lam_in = arena.lam(core);
    let zc5e3 = make_zeroc_body(arena, 5, 4);
    let ap_in = arena.app(lam_in, zc5e3);
    let lam_out = arena.lam(ap_in);
    let zc4e1 = make_zeroc_body(arena, 4, 2);
    let tm = arena.app(lam_out, zc4e1);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 76);
    tm
}

/// Sprint 64E Sharp `K_5` Cliff Witness `ZeroC_k5_d6_e1 = (λ. left_chain(6, 0)) utZeroC5E1Body` (`ast == 41`).
pub fn make_zeroc_k5_d6_e1(arena: &mut TermArena) -> TermId {
    let lc6 = db_left_chain(arena, 6, 0);
    let lam_lc = arena.lam(lc6);
    let zc5e1 = make_zeroc_body(arena, 5, 2);
    let tm = arena.app(lam_lc, zc5e1);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 41);
    tm
}

/// Sprint 64E Active-`e3` Delay Law Witness `ZeroC_k5_d6_e3 = (λ. left_chain(6, 0)) utZeroC5E3Body` (`ast == 41`).
pub fn make_zeroc_k5_d6_e3(arena: &mut TermArena) -> TermId {
    let lc6 = db_left_chain(arena, 6, 0);
    let lam_lc = arena.lam(lc6);
    let zc5e3 = make_zeroc_body(arena, 5, 4);
    let tm = arena.app(lam_lc, zc5e3);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 41);
    tm
}

// =============================================================================
// Sprint 65B / 66A / 66B / 66D / 66E Closed-UTLC Crucible Constructors (`v0.9.1`)
// =============================================================================

/// Sprint 65B/66B 4-way coupled driver:
/// `(λ. (λ. ((left_chain(a, 1) right_chain(b, 1)) (left_chain(c, 0) 1))) (lift t_inner 1)) t_outer`.
pub fn make_cpl_4way_custom(
    arena: &mut TermArena,
    t_outer: TermId,
    t_inner: TermId,
    a: usize,
    b: usize,
    c: usize,
) -> TermId {
    let lca = db_left_chain(arena, a, 1);
    let rcb = db_right_chain(arena, b, 1);
    let lcc = db_left_chain(arena, c, 0);
    let v1 = arena.var(1);
    let rhs = arena.app(lcc, v1);
    let lhs = arena.app(lca, rcb);
    let core = arena.app(lhs, rhs);
    let lam_in = arena.lam(core);
    let lifted_in = db_lift(arena, t_inner, 1);
    let ap_in = arena.app(lam_in, lifted_in);
    let lam_out = arena.lam(ap_in);
    let tm = arena.app(lam_out, t_outer);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 65B/66B/66C Titan `Cpl4(L^64(rk6 N4), rk6 B3, 7, 4, 3)` (`ast_size == 650`).
pub fn make_cpl_4_l64_rk6_n4_rk6_b3_743(arena: &mut TermArena) -> TermId {
    let rk6_a = make_exp_rocket(arena, 6);
    let n4_e1 = make_kv_nested(arena, 4, 2, 1);
    let rk6_n4 = arena.app(rk6_a, n4_e1);
    let l64 = make_sk_app(arena, 6, rk6_n4);
    let rk6_b = make_exp_rocket(arena, 6);
    let b3 = make_kv_nested(arena, 3, 2, 0);
    let rk6_b3 = arena.app(rk6_b, b3);
    let tm = make_cpl_4way_custom(arena, l64, rk6_b3, 7, 4, 3);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 66A Deep Multi-`COMM` Refutation of `65A`'s `synthGenSplitCertV2` (`adv_deep_comm_B`):
/// `(λx. (λy. y (x y)) (x D)) C2` (12 `dup_comm` steps under `dup_first`, passes `66A` SCC-separated `V3`!).
pub fn make_adv_deep_comm_b(arena: &mut TermArena) -> TermId {
    let v0a = arena.var(0);
    let v1 = arena.var(1);
    let v0b = arena.var(0);
    let xy = arena.app(v1, v0b);
    let y_xy = arena.app(v0a, xy);
    let lam_y = arena.lam(y_xy);
    let v0c = arena.var(0);
    let d = db_d(arena);
    let x_d = arena.app(v0c, d);
    let body = arena.app(lam_y, x_d);
    let lam_x = arena.lam(body);
    let c2 = arena.church(2);
    let tm = arena.app(lam_x, c2);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 66D `inOut_has_lam` Pure-Kernel Witness #1 (`utDInOutHasLam`, `ast == 16`):
/// `D ((λx. (λy. x) x) (I I))`.
pub fn make_ut_d_inout_has_lam(arena: &mut TermArena) -> TermId {
    let d = db_d(arena);
    let v1 = arena.var(1);
    let lam_y = arena.lam(v1);
    let v0 = arena.var(0);
    let ap_in = arena.app(lam_y, v0);
    let lam_x = arena.lam(ap_in);
    let i1 = db_id(arena);
    let i2 = db_id(arena);
    let ii = arena.app(i1, i2);
    let mid = arena.app(lam_x, ii);
    let tm = arena.app(d, mid);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 16);
    tm
}

/// Sprint 66D Simultaneous `inOut_has_lam + inArg_has_fan` Witness #2 (`utInOutHasLamArgFan`, `ast == 13`):
/// `(λx. (λy. x) x) (I D)`.
pub fn make_ut_inout_has_lam_arg_fan(arena: &mut TermArena) -> TermId {
    let v1 = arena.var(1);
    let lam_y = arena.lam(v1);
    let v0 = arena.var(0);
    let ap_in = arena.app(lam_y, v0);
    let lam_x = arena.lam(ap_in);
    let id = db_id(arena);
    let d = db_d(arena);
    let id_d = arena.app(id, d);
    let tm = arena.app(lam_x, id_d);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 13);
    tm
}

/// Sprint 66D Flagship Heterogeneous `NBH1Program` (`utHetProgComm16`, `ast == 61`, `135` steps, `COMM == 16`):
/// `C2 (C3 (seq (C2 D) (seq KXI D))) KXI` where `seq p1 p2 = λx. p1 (p2 x)` and `KXI = λx. K x I`.
/// NB obeys `(H1)` (`root == id`, `loop == id`); BF refutes `(H1)` (`loop: 1/2 ↦ 3/4`).
pub fn make_ut_het_prog_comm16(arena: &mut TermArena) -> TermId {
    let mk_kxi = |arena: &mut TermArena| -> TermId {
        let k = db_k(arena);
        let v0 = arena.var(0);
        let k0 = arena.app(k, v0);
        let id = db_id(arena);
        let k0i = arena.app(k0, id);
        arena.lam(k0i)
    };
    let mk_seq_closed = |arena: &mut TermArena, p1: TermId, p2: TermId| -> TermId {
        let v0 = arena.var(0);
        let p2_0 = arena.app(p2, v0);
        let p1_p2_0 = arena.app(p1, p2_0);
        arena.lam(p1_p2_0)
    };
    let kxi1 = mk_kxi(arena);
    let d1 = db_d(arena);
    let seq_kxi_d = mk_seq_closed(arena, kxi1, d1);
    let c2_in = arena.church(2);
    let d2 = db_d(arena);
    let c2_d = arena.app(c2_in, d2);
    let seq_outer = mk_seq_closed(arena, c2_d, seq_kxi_d);
    let c3 = arena.church(3);
    let c3_blk = arena.app(c3, seq_outer);
    let c2_out = arena.church(2);
    let c2_c3_blk = arena.app(c2_out, c3_blk);
    let kxi2 = mk_kxi(arena);
    let tm = arena.app(c2_c3_blk, kxi2);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 61);
    tm
}

/// Sprint 66E Atlas #25 (`e5`-Containing Dormant-`e5` Side-A Sharp Onset, `ast == 86`):
/// `(λ. (λ. (left_chain(8, 1) right_chain(4, 0))) utZc7E5Body) utZc4E1Body`.
pub fn make_asym_l8r4_zc4e1_zc7e5(arena: &mut TermArena) -> TermId {
    let lc8 = db_left_chain(arena, 8, 1);
    let rc4 = db_right_chain(arena, 4, 0);
    let core = arena.app(lc8, rc4);
    let lam_in = arena.lam(core);
    let zc7e5 = make_zeroc_body(arena, 7, 6);
    let ap_in = arena.app(lam_in, zc7e5);
    let lam_out = arena.lam(ap_in);
    let zc4e1 = make_zeroc_body(arena, 4, 2);
    let tm = arena.app(lam_out, zc4e1);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 86);
    tm
}

/// Sprint 66E Pillar 1/3 Second Closed-UTLC Pure-Kernel `K_5` Cliff Witness (`NestL_k5_d6_e2`, `ast == 44`):
/// `(λ. left_chain(6, 0)) (make_kv_nested(5, 2, 2))` (`W = 1,645` at `step = 4,926`).
pub fn make_nestl_k5_d6_e2(arena: &mut TermArena) -> TermId {
    let lc6 = db_left_chain(arena, 6, 0);
    let lam_lc = arena.lam(lc6);
    let body = make_kv_nested(arena, 5, 2, 2);
    let tm = arena.app(lam_lc, body);
    debug_assert!(arena.is_closed(tm));
    debug_assert_eq!(arena.ast_size(tm), 44);
    tm
}

// =============================================================================
// Sprint 67 / 68 Closed-UTLC Highway #4, Gauge-Erasure, & Heavy-Jump Constructors (`v0.9.2`)
// =============================================================================

/// Sprint 67B2 / 68B2 primitive Beta-Free bump `BUMP_BF_1 = λx. EXP (L_OP FC x)`.
pub fn make_bump_bf1(arena: &mut TermArena) -> TermId {
    let exp = db_ut_exp_lam(arena);
    let l_op = db_l_op(arena);
    let fc = db_fc(arena);
    let e1 = db_lift(arena, exp, 1);
    let l1 = db_lift(arena, l_op, 1);
    let f1 = db_lift(arena, fc, 1);
    let lf = arena.app(l1, f1);
    let v0 = arena.var(0);
    let lfx = arena.app(lf, v0);
    let body = arena.app(e1, lfx);
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 61B / 68B3 primitive Native-Beta bump `BUMP_FC = u_pr6(FC)`.
pub fn make_bump_fc(arena: &mut TermArena) -> TermId {
    let fc = db_fc(arena);
    make_u_pr6(arena, fc)
}

/// Sprint 67B2 / 68B3 parametric cascading breach family `CascUTLC_BF(k, s, shift_w, shift_cnt)`:
/// Standard `CascUTLC_BF(k)` (`s = k, shift_w = 2, shift_cnt = 2`) has exact `ast = 20*k + 72`,
/// `2^k` disjoint zero-ray bumps, `u_breach ≈ 47*k + 42`, `W_flat >= 2^k + 2`, crushed by
/// Highway #4 `SymbolicCombSolver` to `W <= 13` even at `k = 20` (`1,048,576` bumps)!
pub fn make_casc_utlc_bf_custom(
    arena: &mut TermArena,
    k: usize,
    s: usize,
    shift_w: usize,
    shift_cnt: usize,
) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push_let = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push_let(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push_let(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push_let(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push_let(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push_let(&mut env, &mut rhss, "D", d_rhs);

    // B0 = λx. E ((L FC) x)
    let ve = arena.var(env["E"] + 1);
    let vl = arena.var(env["L"] + 1);
    let vfc = arena.var(env["FC"] + 1);
    let v0 = arena.var(0);
    let l_fc = arena.app(vl, vfc);
    let l_fc_0 = arena.app(l_fc, v0);
    let e_ap = arena.app(ve, l_fc_0);
    let b0 = arena.lam(e_ap);
    push_let(&mut env, &mut rhss, "B0", b0);

    // S0
    let s0 = if shift_w == 1 {
        arena.var(env["L"])
    } else if shift_w == 2 {
        let vc2 = arena.var(env["C2"]);
        let vl0 = arena.var(env["L"]);
        arena.app(vc2, vl0)
    } else {
        let vc2a = arena.var(env["C2"]);
        let vc2b = arena.var(env["C2"]);
        let vl0 = arena.var(env["L"]);
        let inner = arena.app(vc2b, vl0);
        arena.app(vc2a, inner)
    };
    push_let(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2 = arena.var(env["C2"]);
        let vprev = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2, vprev);
        push_let(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp_idx = env[&format!("B{}", i - 1)] + 1;
        let sp_idx = env[&format!("S{}", i - 1)] + 1;
        let vbp1 = arena.var(bp_idx);
        let vsp = arena.var(sp_idx);
        let vbp2 = arena.var(bp_idx);
        let v0i = arena.var(0);
        let sp_bp = arena.app(vsp, vbp2);
        let sp_bp_0 = arena.app(sp_bp, v0i);
        let ap = arena.app(vbp1, sp_bp_0);
        let bi = arena.lam(ap);
        push_let(&mut env, &mut rhss, &format!("B{}", i), bi);
    }

    // F0 = λx. Bk (E^{shift_cnt} x)
    let mut cur = arena.var(0);
    let e_in = env["E"] + 1;
    for _ in 0..shift_cnt {
        let vei = arena.var(e_in);
        cur = arena.app(vei, cur);
    }
    let vbk = arena.var(env[&format!("B{}", k)] + 1);
    let bk_cur = arena.app(vbk, cur);
    let f0 = arena.lam(bk_cur);
    push_let(&mut env, &mut rhss, "F0", f0);

    for j in 1..=s {
        let vc2 = arena.var(env["C2"]);
        let vprev = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2, vprev);
        push_let(&mut env, &mut rhss, &format!("F{}", j), fj);
    }

    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d_fs_0 = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d_fs_0);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Standard Sprint 67B2 / 68B3 `CascUTLC_BF(k)` (`ast_size == 20*k + 72`).
pub fn make_casc_utlc_bf(arena: &mut TermArena, k: usize) -> TermId {
    let tm = make_casc_utlc_bf_custom(arena, k, k, 2, 2);
    debug_assert_eq!(arena.ast_size(tm), 20 * k + 72);
    tm
}

/// Sprint 67B2 Minimal `D_strahler^{1Q} == 3` Witness `SubBumpBF(k2,s4,w2,sc1,b0)` (`ast_size == 94`).
pub fn make_sub_bump_bf_k2s4(arena: &mut TermArena) -> TermId {
    let mut env: HashMap<&str, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<&str, u32>, rhss: &mut Vec<TermId>, nm: &'static str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm, 0);
    };
    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, 1);
    push(&mut env, &mut rhss, "E", e_rhs);

    let d0 = env.len() as u32;
    let fc0 = db_fc(arena);
    let lfc = db_lift(arena, fc0, d0 + 2);
    let v0a = arena.var(0);
    let fc_a = arena.app(lfc, v0a);
    let lam_a = arena.lam(fc_a);
    let v0x = arena.var(0);
    let ap_in = arena.app(lam_a, v0x);
    let ve = arena.var(env["E"] + 1);
    let ap_e = arena.app(ve, ap_in);
    let b0_rhs = arena.lam(ap_e);
    push(&mut env, &mut rhss, "B0", b0_rhs);

    let l_op = db_l_op(arena);
    let l_lifted = db_lift(arena, l_op, env.len() as u32);
    let vc2 = arena.var(env["C2"]);
    let s0_rhs = arena.app(vc2, l_lifted);
    push(&mut env, &mut rhss, "S0", s0_rhs);

    let vb0a = arena.var(env["B0"] + 1);
    let vs0a = arena.var(env["S0"] + 1);
    let vb0b = arena.var(env["B0"] + 1);
    let v0b = arena.var(0);
    let s0_b0 = arena.app(vs0a, vb0b);
    let s0_b0_0 = arena.app(s0_b0, v0b);
    let b1_ap = arena.app(vb0a, s0_b0_0);
    let b1 = arena.lam(b1_ap);
    push(&mut env, &mut rhss, "B1", b1);

    let vb1a = arena.var(env["B1"] + 1);
    let vc2_1 = arena.var(env["C2"] + 1);
    let vs0_1 = arena.var(env["S0"] + 1);
    let c2_s0 = arena.app(vc2_1, vs0_1);
    let vb1b = arena.var(env["B1"] + 1);
    let c2_s0_b1 = arena.app(c2_s0, vb1b);
    let v0c = arena.var(0);
    let ap_c = arena.app(c2_s0_b1, v0c);
    let bk_body = arena.app(vb1a, ap_c);
    let bk = arena.lam(bk_body);

    let d_now = env.len() as u32;
    let bk_2 = db_lift(arena, bk, 2);
    let ve_2 = arena.var(env["E"] + 2);
    let v0y = arena.var(0);
    let e_y = arena.app(ve_2, v0y);
    let f0_ap = arena.app(bk_2, e_y);
    let mut fs = arena.lam(f0_ap);
    let c2_1 = env["C2"] + 1;
    for _ in 0..4 {
        let vc = arena.var(c2_1);
        fs = arena.app(vc, fs);
    }
    let d_raw0 = db_d(arena);
    let d_t0 = db_lift(arena, d_raw0, d_now);
    let d_raw1 = db_d(arena);
    let d_t1 = db_lift(arena, d_raw1, d_now + 1);
    let v0z = arena.var(0);
    let fs_0 = arena.app(fs, v0z);
    let d1_fs = arena.app(d_t1, fs_0);
    let lam_z = arena.lam(d1_fs);
    let mut body = arena.app(d_t0, lam_z);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    debug_assert_eq!(arena.ast_size(body), 94);
    body
}

/// Sprint 67B2 / 68B3 Ultra-Compact Church-Pair Compressed Witness `TinyChurchBF(k_mode, s_mode, shift_w, sc)`:
/// - `TinyChurchBF(4, 4, 2, 1)` has `ast_size == 102`, `W_flat = 30 -> W_h4 = 7`!
/// - `TinyChurchBF(8, 8, 2, 1)` has `ast_size == 104`, `W_flat = 394 -> W_h4 = 7`!
pub fn make_tiny_church_bf(
    arena: &mut TermArena,
    k_mode: u8,
    s_mode: u8,
    shift_w: usize,
    sc: usize,
) -> TermId {
    assert!(k_mode == 4 || k_mode == 8);
    assert!(s_mode == 4 || s_mode == 8);
    let mut env: HashMap<&str, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<&str, u32>, rhss: &mut Vec<TermId>, nm: &'static str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm, 0);
    };
    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let vc2a = arena.var(env["C2"]);
    let vc2b = arena.var(env["C2"]);
    let c4 = arena.app(vc2a, vc2b);
    push(&mut env, &mut rhss, "C4", c4);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);

    let depth = env.len() as u32;
    let c2_4 = env["C2"] + 4;
    // sp = λp. p (λs b k. k (C2 s) (λx. b ((s b) x)))
    let v0_k = arena.var(0);
    let vc2_4 = arena.var(c2_4);
    let v2_s = arena.var(2);
    let c2_s = arena.app(vc2_4, v2_s);
    let k_c2s = arena.app(v0_k, c2_s);
    let v2_b1 = arena.var(2);
    let v3_s = arena.var(3);
    let v2_b2 = arena.var(2);
    let v0_x = arena.var(0);
    let sb = arena.app(v3_s, v2_b2);
    let sbx = arena.app(sb, v0_x);
    let b_sbx = arena.app(v2_b1, sbx);
    let lam_x = arena.lam(b_sbx);
    let k_body = arena.app(k_c2s, lam_x);
    let lam3 = db_lams(arena, 3, k_body);
    let v0_p = arena.var(0);
    let p_ap = arena.app(v0_p, lam3);
    let sp = arena.lam(p_ap);

    let l_raw = db_l_op(arena);
    let l_expr = db_lift(arena, l_raw, depth);
    let s0 = if shift_w == 1 {
        l_expr
    } else {
        let vc = arena.var(env["C2"]);
        arena.app(vc, l_expr)
    };

    let fc_raw = db_fc(arena);
    let lfc = db_lift(arena, fc_raw, depth + 2);
    let v0a = arena.var(0);
    let lfc_0 = arena.app(lfc, v0a);
    let lam_fc = arena.lam(lfc_0);
    let v0b = arena.var(0);
    let ap_fc = arena.app(lam_fc, v0b);
    let ve1 = arena.var(env["E"] + 1);
    let e_ap = arena.app(ve1, ap_fc);
    let b0 = arena.lam(e_ap);

    let s0_1 = db_lift(arena, s0, 1);
    let b0_1 = db_lift(arena, b0, 1);
    let v0c = arena.var(0);
    let p0_a = arena.app(v0c, s0_1);
    let p0_b = arena.app(p0_a, b0_1);
    let p0 = arena.lam(p0_b);

    let pk = if k_mode == 4 {
        let vc4 = arena.var(env["C4"]);
        let c4_sp = arena.app(vc4, sp);
        arena.app(c4_sp, p0)
    } else {
        let vc2 = arena.var(env["C2"]);
        let vc4 = arena.var(env["C4"]);
        let c4_sp = arena.app(vc4, sp);
        let c2_c4_sp = arena.app(vc2, c4_sp);
        arena.app(c2_c4_sp, p0)
    };

    // cont = λs bk. D (λx. D (fs x))
    let mut cy = arena.var(0);
    for _ in 0..sc {
        let ve4 = arena.var(env["E"] + 4);
        cy = arena.app(ve4, cy);
    }
    let v2_bk = arena.var(2);
    let bk_cy = arena.app(v2_bk, cy);
    let f0 = arena.lam(bk_cy);
    let c2_3 = env["C2"] + 3;
    let c4_3 = env["C4"] + 3;
    let fs = if s_mode == 4 {
        let vc4 = arena.var(c4_3);
        let vc2 = arena.var(c2_3);
        let c4_c2 = arena.app(vc4, vc2);
        arena.app(c4_c2, f0)
    } else {
        let vc4a = arena.var(c4_3);
        let vc4b = arena.var(c4_3);
        let c4_c4 = arena.app(vc4a, vc4b);
        arena.app(c4_c4, f0)
    };

    let d_raw2 = db_d(arena);
    let d2 = db_lift(arena, d_raw2, depth + 2);
    let d_raw3 = db_d(arena);
    let d3 = db_lift(arena, d_raw3, depth + 3);
    let v0_z = arena.var(0);
    let fs_z = arena.app(fs, v0_z);
    let d3_fs = arena.app(d3, fs_z);
    let lam_z = arena.lam(d3_fs);
    let d2_ap = arena.app(d2, lam_z);
    let cont = db_lams(arena, 2, d2_ap);

    let mut body = arena.app(pk, cont);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 67B2 / 68B3 Native-Beta Cascading Breach Family `NB_S509_Casc(k)` (`ast = 20*k + 99`):
/// `k = 3, 4, 5` -> `ast = 159, 179, 199`; `W_flat(NB) = 17, 24, 34 -> W_h4(NB) = 6`!
pub fn make_nb_s509_casc(arena: &mut TermArena, k: usize) -> TermId {
    assert!(k >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let bfc = make_bump_fc(arena);
    let b0_rhs = db_lift(arena, bfc, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0_rhs);

    let vc2 = arena.var(env["C2"]);
    let vl = arena.var(env["L"]);
    let s0 = arena.app(vc2, vl);
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2_i = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2_i, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp_idx = env[&format!("B{}", i - 1)] + 1;
        let sp_idx = env[&format!("S{}", i - 1)] + 1;
        let vbp1 = arena.var(bp_idx);
        let vsp = arena.var(sp_idx);
        let vbp2 = arena.var(bp_idx);
        let v0i = arena.var(0);
        let sp_bp = arena.app(vsp, vbp2);
        let sp_bp_0 = arena.app(sp_bp, v0i);
        let ap = arena.app(vbp1, sp_bp_0);
        let bi = arena.lam(ap);
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }

    // F0 = λx. Bk (FC (FC x))
    let vbk = arena.var(env[&format!("B{}", k)] + 1);
    let vfc1 = arena.var(env["FC"] + 1);
    let vfc2 = arena.var(env["FC"] + 1);
    let v0f = arena.var(0);
    let fc_0 = arena.app(vfc2, v0f);
    let fc_fc_0 = arena.app(vfc1, fc_0);
    let bk_ap = arena.app(vbk, fc_fc_0);
    let f0 = arena.lam(bk_ap);
    push(&mut env, &mut rhss, "F0", f0);

    for j in 1..=k {
        let vc2_j = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2_j, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }

    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfk = arena.var(env[&format!("F{}", k)] + 1);
    let s509 = make_ut_s509(arena);
    let l_s509 = db_lift(arena, s509, (env.len() + 1) as u32);
    let v0t = arena.var(0);
    let s509_0 = arena.app(l_s509, v0t);
    let fk_ap = arena.app(vfk, s509_0);
    let d1_ap = arena.app(vd1, fk_ap);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    debug_assert_eq!(arena.ast_size(body), 20 * k + 99);
    body
}

/// Sprint 67C3 / 68C1 Deliberate Closed-UTLC Shared-DAG Fibonacci Morphism `SharedFib_Core_UA_UB(k)`:
/// emits exponential-length 9-power-free aperiodic `F_2` words in `u = 83*k + 117` steps!
pub fn make_shared_fib_core_ua_ub(arena: &mut TermArena, k: usize) -> TermId {
    let id_ki = db_id(arena);
    let arg_ki3 = make_ki_depth(arena, 3, id_ki);
    let rev_app = {
        let v0 = arena.var(0);
        let v1 = arena.var(1);
        let ap = arena.app(v0, v1);
        db_lams(arena, 2, ap)
    };
    let core_ua = {
        let v0a = arena.var(0);
        let v0b = arena.var(0);
        let a00 = arena.app(v0a, v0b);
        let l1 = arena.lam(a00);
        let v0c = arena.var(0);
        let v1 = arena.var(1);
        let lb = arena.lam(v1);
        let a0b = arena.app(v0c, lb);
        let l2 = arena.lam(a0b);
        arena.app(l1, l2)
    };
    let id_top = db_id(arena);

    let v0_init = arena.var(0);
    let mut body = arena.app(v0_init, arg_ki3);
    for _ in 0..k {
        let v1 = arena.var(1);
        let v2 = arena.var(2);
        let a2c = arena.app(v2, core_ua);
        let a1 = arena.app(v1, a2c);
        let v0_i = arena.var(0);
        let ra0 = arena.app(rev_app, v0_i);
        let a_mid = arena.app(a1, ra0);
        let a_end = arena.app(a_mid, id_top);
        let f_next = arena.lam(a_end);
        let lb2 = db_lams(arena, 2, body);
        let v0_carry = arena.var(0);
        let ap1 = arena.app(lb2, v0_carry);
        body = arena.app(ap1, f_next);
    }
    let ua = make_ut_ua(arena);
    let ub = make_ut_ub(arena);
    let lb_out = db_lams(arena, 2, body);
    let ap_ua = arena.app(lb_out, ua);
    let tm = arena.app(ap_ua, ub);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 67C3 / 68C1 Deliberate Closed-UTLC Shared-DAG Thue-Morse Morphism `SharedTM_Core_UA_UB(k)`:
/// emits exponential-length overlap-free aperiodic `F_2` words in `u = 164*k + 117` steps!
pub fn make_shared_tm_core_ua_ub(arena: &mut TermArena, k: usize) -> TermId {
    let id_ki = db_id(arena);
    let arg_ki3 = make_ki_depth(arena, 3, id_ki);
    let rev_app = {
        let v0 = arena.var(0);
        let v1 = arena.var(1);
        let ap = arena.app(v0, v1);
        db_lams(arena, 2, ap)
    };
    let core_ua = {
        let v0a = arena.var(0);
        let v0b = arena.var(0);
        let a00 = arena.app(v0a, v0b);
        let l1 = arena.lam(a00);
        let v0c = arena.var(0);
        let v1 = arena.var(1);
        let lb = arena.lam(v1);
        let a0b = arena.app(v0c, lb);
        let l2 = arena.lam(a0b);
        arena.app(l1, l2)
    };
    let id_top = db_id(arena);

    let v1_init = arena.var(1);
    let mut body = arena.app(v1_init, arg_ki3);
    for _ in 0..k {
        let mk_branch = |arena: &mut TermArena, outer_v: u32, inner_v: u32| -> TermId {
            let vo = arena.var(outer_v);
            let vi = arena.var(inner_v);
            let a_in = arena.app(vi, core_ua);
            let a_o = arena.app(vo, a_in);
            let v0 = arena.var(0);
            let ra0 = arena.app(rev_app, v0);
            let a_mid = arena.app(a_o, ra0);
            let a_end = arena.app(a_mid, id_top);
            arena.lam(a_end)
        };
        let a_next = mk_branch(arena, 2, 1);
        let b_next = mk_branch(arena, 1, 2);
        let lb2 = db_lams(arena, 2, body);
        let ap1 = arena.app(lb2, a_next);
        body = arena.app(ap1, b_next);
    }
    let ua = make_ut_ua(arena);
    let ub = make_ut_ub(arena);
    let lb_out = db_lams(arena, 2, body);
    let ap_ua = arena.app(lb_out, ua);
    let tm = arena.app(ap_ua, ub);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 67C3 / 68C1 Deliberate Closed-UTLC `{0, 1}` Bitstring Thue-Morse `BitTM_F0F1(d)`.
pub fn make_bit_tm_f0f1(arena: &mut TermArena, d: usize) -> TermId {
    let empty = HashMap::new();
    let f0 = parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap();
    let f1 = parse_named(arena, "λf x y. (λg. g (λz. g x z) (g y)) (λa b. f a b)", &empty).unwrap();
    let base = parse_named(arena, "λa b. a b", &empty).unwrap();
    let c2 = arena.church(2);
    let mut env = HashMap::new();
    env.insert("F0".into(), f0);
    env.insert("F1".into(), f1);
    env.insert("BASE".into(), base);
    env.insert("C2".into(), c2);

    let mut s = format!("a{} BASE C2 C2", d);
    for i in (1..=d).rev() {
        s = format!(
            "(λa{i} b{i}. {s}) (λf. a{im1} (b{im1} f)) (λf. b{im1} (a{im1} f))",
            i = i,
            im1 = i - 1,
            s = s
        );
    }
    let src = format!("(λa0 b0. {}) F0 F1", s);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 67C3 / 68C1 Deliberate Closed-UTLC `{0, 1}` Bitstring Fibonacci `BitFib_F0F1(d)`.
pub fn make_bit_fib_f0f1(arena: &mut TermArena, d: usize) -> TermId {
    assert!(d >= 2);
    let empty = HashMap::new();
    let f0 = parse_named(arena, "λf x y. (λg. g (g x) (λz. g y z)) (λa b. f a b)", &empty).unwrap();
    let f1 = parse_named(arena, "λf x y. (λg. g (λz. g x z) (g y)) (λa b. f a b)", &empty).unwrap();
    let base = parse_named(arena, "λa b. a b", &empty).unwrap();
    let c2 = arena.church(2);
    let mut env = HashMap::new();
    env.insert("F0".into(), f0);
    env.insert("F1".into(), f1);
    env.insert("BASE".into(), base);
    env.insert("C2".into(), c2);

    let mut s = format!("g{} BASE C2 C2", d);
    for i in (2..=d).rev() {
        s = format!(
            "(λg{i}. {s}) (λf. g{im1} (g{im2} f))",
            i = i,
            im1 = i - 1,
            im2 = i - 2,
            s = s
        );
    }
    let src = format!("(λg0 g1. {}) F0 F1", s);
    let tm = parse_named(arena, &src, &env).unwrap();
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 68B2 Battery 2 Monotone-Inflating `<BUMP_BF_1, L_OP, C_2>+` `SUBSET-SUM` Comb `G_n(weights)`:
/// exact `#SUBSET-SUM` multiplicity law `2^{m_t} * G_n(2^{-m_t}) == 2 - 2^{-c(T)}` at `m_t = n + 2 + 2*T`
/// (`ast([1,2])=79`, `ast([1,2,4])=94`, `ast([2,4,6])=96`, `ast([1,1,2,2])=99`)!
pub fn make_subset_sum_comb_utlc(arena: &mut TermArena, weights: &[usize]) -> TermId {
    let max_w = weights.iter().copied().max().unwrap_or(1);
    let max_bit = (usize::BITS - (2 * max_w).leading_zeros()) as usize;
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L0", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);

    for b in 1..max_bit {
        let vc2 = arena.var(env["C2"]);
        let vprev = arena.var(env[&format!("L{}", b - 1)]);
        let lb = arena.app(vc2, vprev);
        push(&mut env, &mut rhss, &format!("L{}", b), lb);
    }

    // G0 = λx. E ((L0 FC) x)
    let ve = arena.var(env["E"] + 1);
    let vl0 = arena.var(env["L0"] + 1);
    let vfc = arena.var(env["FC"] + 1);
    let v0g = arena.var(0);
    let l0_fc = arena.app(vl0, vfc);
    let l0_fc_0 = arena.app(l0_fc, v0g);
    let g0_ap = arena.app(ve, l0_fc_0);
    let g0 = arena.lam(g0_ap);
    push(&mut env, &mut rhss, "G0", g0);

    for (idx, &w) in weights.iter().enumerate() {
        let shift = 2 * w;
        let gp_idx = env[&format!("G{}", idx)] + 1;
        let mut cur = arena.var(gp_idx);
        for b in 0..max_bit {
            if ((shift >> b) & 1) != 0 {
                let vlb = arena.var(env[&format!("L{}", b)] + 1);
                cur = arena.app(vlb, cur);
            }
        }
        let v0i = arena.var(0);
        let cur_0 = arena.app(cur, v0i);
        let vgp = arena.var(gp_idx);
        let gi_ap = arena.app(vgp, cur_0);
        let gi = arena.lam(gi_ap);
        push(&mut env, &mut rhss, &format!("G{}", idx + 1), gi);
    }

    let mut body = arena.var(env[&format!("G{}", weights.len())]);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 68B2 Battery 5 Monotone `0`-COMM `SUBSET-SUM` Comb `G(weights)` using `BUMP_BF_1`:
/// replaces `C2` on `L_OP` with `λf x. L_{b-1} (L_{b-1} f) x` for `0` COMM (`ast([1,4,8]) == ast([2,4,8]) == 114`)!
pub fn make_zero_comm_subset_sum_comb(arena: &mut TermArena, weights: &[usize]) -> TermId {
    let max_w = weights.iter().copied().max().unwrap_or(1);
    let max_bit = (usize::BITS - (2 * max_w).leading_zeros()) as usize;
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let l_op = db_l_op(arena);
    push(&mut env, &mut rhss, "L0", l_op);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);

    for b in 1..max_bit {
        let lb_prev = env[&format!("L{}", b - 1)] + 2;
        let vlb1 = arena.var(lb_prev);
        let vlb2 = arena.var(lb_prev);
        let v1 = arena.var(1);
        let v0 = arena.var(0);
        let inner = arena.app(vlb2, v1);
        let mid = arena.app(vlb1, inner);
        let ap = arena.app(mid, v0);
        let lb = db_lams(arena, 2, ap);
        push(&mut env, &mut rhss, &format!("L{}", b), lb);
    }

    // G0 = λx. E ((L0 FC) x)
    let ve = arena.var(env["E"] + 1);
    let vl0 = arena.var(env["L0"] + 1);
    let vfc = arena.var(env["FC"] + 1);
    let v0g = arena.var(0);
    let l0_fc = arena.app(vl0, vfc);
    let l0_fc_0 = arena.app(l0_fc, v0g);
    let g0_ap = arena.app(ve, l0_fc_0);
    let g0 = arena.lam(g0_ap);
    push(&mut env, &mut rhss, "G0", g0);

    for (idx, &w) in weights.iter().enumerate() {
        let shift = 2 * w;
        let gp_idx = env[&format!("G{}", idx)] + 1;
        let mut cur = arena.var(gp_idx);
        for b in 0..max_bit {
            if ((shift >> b) & 1) != 0 {
                let vlb = arena.var(env[&format!("L{}", b)] + 1);
                cur = arena.app(vlb, cur);
            }
        }
        let v0i = arena.var(0);
        let cur_0 = arena.app(cur, v0i);
        let vgp = arena.var(gp_idx);
        let gi_ap = arena.app(vgp, cur_0);
        let gi = arena.lam(gi_ap);
        push(&mut env, &mut rhss, &format!("G{}", idx + 1), gi);
    }

    let mut body = arena.var(env[&format!("G{}", weights.len())]);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}


// =============================================================================
// Sprint 69 Closed-UTLC Highway #5 (`PieceSLP`) Breaker Constructors (`v0.9.3`)
// =============================================================================

/// Sprint 69B1 / 69B4 second primitive Beta-Free bump `BUMP_BF_2 = λx. FC ((L_OP EXP) x)`.
pub fn make_bump_bf2(arena: &mut TermArena) -> TermId {
    let fc = db_fc(arena);
    let l_op = db_l_op(arena);
    let exp = db_ut_exp_lam(arena);
    let fc1 = db_lift(arena, fc, 1);
    let l1 = db_lift(arena, l_op, 1);
    let e1 = db_lift(arena, exp, 1);
    let le = arena.app(l1, e1);
    let v0 = arena.var(0);
    let lex = arena.app(le, v0);
    let body = arena.app(fc1, lex);
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 69B1 / 69B4 inverse primitive Beta-Free bump `BUMP_BF_1_INV = λx. (L_OP EXP) (FC x)`.
pub fn make_bump_bf1_inv(arena: &mut TermArena) -> TermId {
    let l_op = db_l_op(arena);
    let exp = db_ut_exp_lam(arena);
    let fc = db_fc(arena);
    let l1 = db_lift(arena, l_op, 1);
    let e1 = db_lift(arena, exp, 1);
    let fc1 = db_lift(arena, fc, 1);
    let le = arena.app(l1, e1);
    let v0 = arena.var(0);
    let fcx = arena.app(fc1, v0);
    let body = arena.app(le, fcx);
    let tm = arena.lam(body);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 69B1 / 69B4 Heterogeneous 2-Bump Thue-Morse Comb `ThueMorseComb_BF(k, s, shift_w, shift_cnt)`.
pub fn make_thue_morse_comb_casc(
    arena: &mut TermArena,
    k: usize,
    s: usize,
    shift_w: usize,
    shift_cnt: usize,
) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let b1 = make_bump_bf1(arena);
    let b0_rhs = db_lift(arena, b1, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0_rhs);
    let b2 = make_bump_bf2(arena);
    let a0_rhs = db_lift(arena, b2, env.len() as u32);
    push(&mut env, &mut rhss, "A0", a0_rhs);

    let s0 = if shift_w == 1 {
        arena.var(env["L"])
    } else {
        let vc2 = arena.var(env["C2"]);
        let vl = arena.var(env["L"]);
        arena.app(vc2, vl)
    };
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2 = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = env[&format!("B{}", i - 1)] + 1;
        let ap = env[&format!("A{}", i - 1)] + 1;
        let sp = env[&format!("S{}", i - 1)] + 1;
        let vbp = arena.var(bp);
        let vsp = arena.var(sp);
        let vap = arena.var(ap);
        let v0 = arena.var(0);
        let sp_ap = arena.app(vsp, vap);
        let sp_ap_0 = arena.app(sp_ap, v0);
        let bi_body = arena.app(vbp, sp_ap_0);
        let bi = arena.lam(bi_body);
        push(&mut env, &mut rhss, &format!("B{}", i), bi);

        let bp2 = env[&format!("B{}", i - 1)] + 1;
        let ap2 = env[&format!("A{}", i - 1)] + 1;
        let sp2 = env[&format!("S{}", i - 1)] + 1;
        let vap2 = arena.var(ap2);
        let vsp2 = arena.var(sp2);
        let vbp2 = arena.var(bp2);
        let v0_2 = arena.var(0);
        let sp2_bp2 = arena.app(vsp2, vbp2);
        let sp2_bp2_0 = arena.app(sp2_bp2, v0_2);
        let ai_body = arena.app(vap2, sp2_bp2_0);
        let ai = arena.lam(ai_body);
        push(&mut env, &mut rhss, &format!("A{}", i), ai);
    }

    let mut cur = arena.var(0);
    let e_in = env["E"] + 1;
    for _ in 0..shift_cnt {
        let ve = arena.var(e_in);
        cur = arena.app(ve, cur);
    }
    let vbk = arena.var(env[&format!("B{}", k)] + 1);
    let f0_body = arena.app(vbk, cur);
    let f0 = arena.lam(f0_body);
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let vc2 = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B1 / 69B4 Aperiodic Fibonacci 2-Bump Comb `FibComb_BF(k, s, shift_cnt)`.
pub fn make_fib_comb_casc(arena: &mut TermArena, k: usize, s: usize, shift_cnt: usize) -> TermId {
    assert!(k >= 2 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let b1 = make_bump_bf1(arena);
    let b0_rhs = db_lift(arena, b1, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0_rhs);
    let b2 = make_bump_bf2(arena);
    let b1_rhs = db_lift(arena, b2, env.len() as u32);
    push(&mut env, &mut rhss, "B1", b1_rhs);

    let vc2_0 = arena.var(env["C2"]);
    let vl_0 = arena.var(env["L"]);
    let s0 = arena.app(vc2_0, vl_0);
    push(&mut env, &mut rhss, "S0", s0);
    let vc2_1 = arena.var(env["C2"]);
    let vl_1 = arena.var(env["L"]);
    let s1 = arena.app(vc2_1, vl_1);
    push(&mut env, &mut rhss, "S1", s1);

    for i in 2..=k {
        let s1_idx = env[&format!("S{}", i - 1)] + 1;
        let s2_idx = env[&format!("S{}", i - 2)] + 1;
        let vs1 = arena.var(s1_idx);
        let vs2 = arena.var(s2_idx);
        let v0 = arena.var(0);
        let s2_0 = arena.app(vs2, v0);
        let si_body = arena.app(vs1, s2_0);
        let si = arena.lam(si_body);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 2..=k {
        let b1_idx = env[&format!("B{}", i - 1)] + 1;
        let b2_idx = env[&format!("B{}", i - 2)] + 1;
        let si_idx = env[&format!("S{}", i - 1)] + 1;
        let vb1 = arena.var(b1_idx);
        let vsi = arena.var(si_idx);
        let vb2 = arena.var(b2_idx);
        let v0 = arena.var(0);
        let si_b2 = arena.app(vsi, vb2);
        let si_b2_0 = arena.app(si_b2, v0);
        let bi_body = arena.app(vb1, si_b2_0);
        let bi = arena.lam(bi_body);
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }

    let mut cur = arena.var(0);
    let e_in = env["E"] + 1;
    for _ in 0..shift_cnt {
        let ve = arena.var(e_in);
        cur = arena.app(ve, cur);
    }
    let vbk = arena.var(env[&format!("B{}", k)] + 1);
    let f0_body = arena.app(vbk, cur);
    let f0 = arena.lam(f0_body);
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let vc2 = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B1 / 69B4 Irregular-Weight Subset-Sum Cascade `SS_AltCasc(weights, s, shift_cnt, bump_alt)`.
pub fn make_subset_sum_casc(
    arena: &mut TermArena,
    weights: &[usize],
    s: usize,
    shift_cnt: usize,
    bump_alt: bool,
) -> TermId {
    assert!(s >= 1);
    let max_w = weights.iter().copied().max().unwrap_or(1).max(1);
    let max_bit = (usize::BITS - (2 * max_w).leading_zeros()) as usize;
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l0_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L0", l0_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);

    for b in 1..max_bit {
        let lp = env[&format!("L{}", b - 1)] + 1;
        let vlp1 = arena.var(lp);
        let vlp2 = arena.var(lp);
        let v0 = arena.var(0);
        let lp_0 = arena.app(vlp2, v0);
        let lb_body = arena.app(vlp1, lp_0);
        let lb = arena.lam(lb_body);
        push(&mut env, &mut rhss, &format!("L{}", b), lb);
    }

    let b1 = make_bump_bf1(arena);
    let g0_rhs = db_lift(arena, b1, env.len() as u32);
    push(&mut env, &mut rhss, "G0", g0_rhs);

    for (idx0, &w) in weights.iter().enumerate() {
        let idx = idx0 + 1;
        let sh = 2 * w;
        let gp = env[&format!("G{}", idx - 1)] + 1;
        let mut cur = arena.var(gp);
        for b in 0..max_bit {
            if ((sh >> b) & 1) != 0 {
                let vlb = arena.var(env[&format!("L{}", b)] + 1);
                cur = arena.app(vlb, cur);
            }
        }
        let v0 = arena.var(0);
        let cur_0 = arena.app(cur, v0);
        let vgp = arena.var(gp);
        let gp_cur0 = arena.app(vgp, cur_0);
        let gi_body = if bump_alt && (idx % 2 == 1) {
            let b2 = make_bump_bf2(arena);
            let b2_l = db_lift(arena, b2, (env.len() + 1) as u32);
            arena.app(b2_l, gp_cur0)
        } else {
            gp_cur0
        };
        let gi = arena.lam(gi_body);
        push(&mut env, &mut rhss, &format!("G{}", idx), gi);
    }

    let mut xcur = arena.var(0);
    let e_in = env["E"] + 1;
    for _ in 0..shift_cnt {
        let ve = arena.var(e_in);
        xcur = arena.app(ve, xcur);
    }
    let vgn = arena.var(env[&format!("G{}", weights.len())] + 1);
    let f0_body = arena.app(vgn, xcur);
    let f0 = arena.lam(f0_body);
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let vc2 = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B1 / 69B4 Signed & Nested `BFLW` Commutator Comb `BFLW_SignedComb_v1(k, s, variant)`.
pub fn make_bflw_comm_comb_casc(
    arena: &mut TermArena,
    k: usize,
    s: usize,
    variant: u8,
) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let b1 = make_bump_bf1(arena);
    let b1_rhs = db_lift(arena, b1, env.len() as u32);
    push(&mut env, &mut rhss, "B1", b1_rhs);
    let b1i = make_bump_bf1_inv(arena);
    let b1i_rhs = db_lift(arena, b1i, env.len() as u32);
    push(&mut env, &mut rhss, "B1I", b1i_rhs);

    if variant == 0 {
        let vl1 = arena.var(env["L"]);
        let vb1 = arena.var(env["B1"]);
        let u = arena.app(vl1, vb1);
        push(&mut env, &mut rhss, "U", u);
        let vl2 = arena.var(env["L"]);
        let vb1i = arena.var(env["B1I"]);
        let ui = arena.app(vl2, vb1i);
        push(&mut env, &mut rhss, "UI", ui);
        let vl3 = arena.var(env["L"]);
        let vu = arena.var(env["U"]);
        let v = arena.app(vl3, vu);
        push(&mut env, &mut rhss, "V", v);
        let vl4 = arena.var(env["L"]);
        let vui = arena.var(env["UI"]);
        let vi = arena.app(vl4, vui);
        push(&mut env, &mut rhss, "VI", vi);

        let vu1 = arena.var(env["U"] + 1);
        let vv1 = arena.var(env["V"] + 1);
        let vui1 = arena.var(env["UI"] + 1);
        let vvi1 = arena.var(env["VI"] + 1);
        let v0 = arena.var(0);
        let a4 = arena.app(vvi1, v0);
        let a3 = arena.app(vui1, a4);
        let a2 = arena.app(vv1, a3);
        let a1 = arena.app(vu1, a2);
        let b0 = arena.lam(a1);
        push(&mut env, &mut rhss, "B0", b0);

        let vl_a = arena.var(env["L"] + 1);
        let vl_b = arena.var(env["L"] + 1);
        let vl_c = arena.var(env["L"] + 1);
        let v0s = arena.var(0);
        let l_0 = arena.app(vl_c, v0s);
        let ll_0 = arena.app(vl_b, l_0);
        let lll_0 = arena.app(vl_a, ll_0);
        let s0 = arena.lam(lll_0);
        push(&mut env, &mut rhss, "S0", s0);

        for i in 1..k {
            let vc2 = arena.var(env["C2"]);
            let vp = arena.var(env[&format!("S{}", i - 1)]);
            let si = arena.app(vc2, vp);
            push(&mut env, &mut rhss, &format!("S{}", i), si);
        }
        for i in 1..=k {
            let bp = env[&format!("B{}", i - 1)] + 1;
            let sp = env[&format!("S{}", i - 1)] + 1;
            let vbp1 = arena.var(bp);
            let vsp = arena.var(sp);
            let vbp2 = arena.var(bp);
            let v0i = arena.var(0);
            let sp_bp = arena.app(vsp, vbp2);
            let sp_bp_0 = arena.app(sp_bp, v0i);
            let bi_body = arena.app(vbp1, sp_bp_0);
            let bi = arena.lam(bi_body);
            push(&mut env, &mut rhss, &format!("B{}", i), bi);
        }
    } else {
        let vb1 = arena.var(env["B1"]);
        push(&mut env, &mut rhss, "B0", vb1);
        let vb1i = arena.var(env["B1I"]);
        push(&mut env, &mut rhss, "I0", vb1i);
        let vc2 = arena.var(env["C2"]);
        let vl = arena.var(env["L"]);
        let s0 = arena.app(vc2, vl);
        push(&mut env, &mut rhss, "S0", s0);
        for i in 1..k {
            let vc2_i = arena.var(env["C2"]);
            let vp = arena.var(env[&format!("S{}", i - 1)]);
            let si = arena.app(vc2_i, vp);
            push(&mut env, &mut rhss, &format!("S{}", i), si);
        }
        for i in 1..=k {
            let bp = env[&format!("B{}", i - 1)] + 1;
            let ip = env[&format!("I{}", i - 1)] + 1;
            let sp = env[&format!("S{}", i - 1)] + 1;
            let vbp = arena.var(bp);
            let vsp = arena.var(sp);
            let vip = arena.var(ip);
            let v0 = arena.var(0);
            let sp_ip = arena.app(vsp, vip);
            let sp_ip_0 = arena.app(sp_ip, v0);
            let bi_body = arena.app(vbp, sp_ip_0);
            let bi = arena.lam(bi_body);
            push(&mut env, &mut rhss, &format!("B{}", i), bi);

            let bp2 = env[&format!("B{}", i - 1)] + 1;
            let ip2 = env[&format!("I{}", i - 1)] + 1;
            let sp2 = env[&format!("S{}", i - 1)] + 1;
            let vip2 = arena.var(ip2);
            let vsp2 = arena.var(sp2);
            let vbp2 = arena.var(bp2);
            let v0_2 = arena.var(0);
            let sp2_bp2 = arena.app(vsp2, vbp2);
            let sp2_bp2_0 = arena.app(sp2_bp2, v0_2);
            let ii_body = arena.app(vip2, sp2_bp2_0);
            let ii = arena.lam(ii_body);
            push(&mut env, &mut rhss, &format!("I{}", i), ii);
        }
    }

    let vbk = arena.var(env[&format!("B{}", k)] + 1);
    let ve1 = arena.var(env["E"] + 1);
    let ve2 = arena.var(env["E"] + 1);
    let v0f = arena.var(0);
    let e_0 = arena.app(ve2, v0f);
    let ee_0 = arena.app(ve1, e_0);
    let f0_body = arena.app(vbk, ee_0);
    let f0 = arena.lam(f0_body);
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let vc2 = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B1 / 69B4 Ultra-Compact Mixed Church-Triple Witness `TinyChurchMixed(k_mode, s_mode, variant)`:
/// - `TinyChurchMixed_v0(k=8, s=8)[LIFO]` has `ast = 114`, `W_flat = 319`, breaks Highway #4 (`W_h4 = 319`),
///   and is crushed by Highway #5 (`PieceSLP`) to `W_h5 <= 8` (`5`)!
pub fn make_tiny_church_mixed(
    arena: &mut TermArena,
    k_mode: u8,
    s_mode: u8,
    variant: u8,
) -> TermId {
    let use_c4 = k_mode >= 4 || s_mode >= 4;
    let mut env: HashMap<&str, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<&str, u32>, rhss: &mut Vec<TermId>, nm: &'static str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm, 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    if use_c4 {
        let vc2a = arena.var(env["C2"]);
        let vc2b = arena.var(env["C2"]);
        let c4 = arena.app(vc2a, vc2b);
        push(&mut env, &mut rhss, "C4", c4);
    }
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let depth = env.len() as u32;

    let (pk, cont) = if variant == 0 {
        let c2_5 = env["C2"] + 5;
        // b_next = λx. 3 ((4 2) 0)
        let b_next = {
            let v3 = arena.var(3);
            let v4 = arena.var(4);
            let v2 = arena.var(2);
            let v0 = arena.var(0);
            let a42 = arena.app(v4, v2);
            let a420 = arena.app(a42, v0);
            let b = arena.app(v3, a420);
            arena.lam(b)
        };
        // a_next = λx. 2 ((4 3) 0)
        let a_next = {
            let v2 = arena.var(2);
            let v4 = arena.var(4);
            let v3 = arena.var(3);
            let v0 = arena.var(0);
            let a43 = arena.app(v4, v3);
            let a430 = arena.app(a43, v0);
            let b = arena.app(v2, a430);
            arena.lam(b)
        };
        // sp = λp. 0 (λ4. ((0 (c2_5 3)) b_next) a_next)
        let sp = {
            let v0_k = arena.var(0);
            let vc2_5 = arena.var(c2_5);
            let v3_s = arena.var(3);
            let c2_s = arena.app(vc2_5, v3_s);
            let a1 = arena.app(v0_k, c2_s);
            let a2 = arena.app(a1, b_next);
            let a3 = arena.app(a2, a_next);
            let l4 = db_lams(arena, 4, a3);
            let v0_p = arena.var(0);
            let p_l4 = arena.app(v0_p, l4);
            arena.lam(p_l4)
        };
        let l_raw = db_l_op(arena);
        let l_d = db_lift(arena, l_raw, depth);
        let vc2 = arena.var(env["C2"]);
        let s0 = arena.app(vc2, l_d);
        let b1_raw = make_bump_bf1(arena);
        let b0 = db_lift(arena, b1_raw, depth);
        let b2_raw = make_bump_bf2(arena);
        let a0 = db_lift(arena, b2_raw, depth);
        let s0_1 = db_lift(arena, s0, 1);
        let b0_1 = db_lift(arena, b0, 1);
        let a0_1 = db_lift(arena, a0, 1);
        let v0_p0 = arena.var(0);
        let p0_1 = arena.app(v0_p0, s0_1);
        let p0_2 = arena.app(p0_1, b0_1);
        let p0_3 = arena.app(p0_2, a0_1);
        let p0 = arena.lam(p0_3);

        let pk = if k_mode == 4 {
            let vc4 = arena.var(env["C4"]);
            let c4_sp = arena.app(vc4, sp);
            arena.app(c4_sp, p0)
        } else if k_mode == 8 {
            let vc2_k = arena.var(env["C2"]);
            let vc4_k = arena.var(env["C4"]);
            let c4_sp = arena.app(vc4_k, sp);
            let c2_c4_sp = arena.app(vc2_k, c4_sp);
            arena.app(c2_c4_sp, p0)
        } else {
            let cn = arena.church(k_mode as usize);
            let cn_d = db_lift(arena, cn, depth);
            let cn_sp = arena.app(cn_d, sp);
            arena.app(cn_sp, p0)
        };

        // f0 = λx. 2 ((E+4) ((E+4) 0))
        let f0 = {
            let v2 = arena.var(2);
            let ve1 = arena.var(env["E"] + 4);
            let ve2 = arena.var(env["E"] + 4);
            let v0 = arena.var(0);
            let e_0 = arena.app(ve2, v0);
            let ee_0 = arena.app(ve1, e_0);
            let b = arena.app(v2, ee_0);
            arena.lam(b)
        };
        let c2_3 = env["C2"] + 3;
        let fs = if s_mode == 4 {
            let vc4 = arena.var(env["C4"] + 3);
            let vc2_s = arena.var(c2_3);
            let c4_c2 = arena.app(vc4, vc2_s);
            arena.app(c4_c2, f0)
        } else if s_mode == 8 {
            let vc4a = arena.var(env["C4"] + 3);
            let vc4b = arena.var(env["C4"] + 3);
            let c4_c4 = arena.app(vc4a, vc4b);
            arena.app(c4_c4, f0)
        } else {
            let vc2a = arena.var(c2_3);
            let vc2b = arena.var(c2_3);
            let vc2c = arena.var(c2_3);
            let t1 = arena.app(vc2c, f0);
            let t2 = arena.app(vc2b, t1);
            arena.app(vc2a, t2)
        };
        let d_raw3 = db_d(arena);
        let d3 = db_lift(arena, d_raw3, depth + 3);
        let d_raw4 = db_d(arena);
        let d4 = db_lift(arena, d_raw4, depth + 4);
        let fs_1 = db_lift(arena, fs, 1);
        let v0_c = arena.var(0);
        let fs_0 = arena.app(fs_1, v0_c);
        let d4_ap = arena.app(d4, fs_0);
        let lam_c = arena.lam(d4_ap);
        let d3_ap = arena.app(d3, lam_c);
        let cont = db_lams(arena, 3, d3_ap);
        (pk, cont)
    } else {
        let c2_4 = env["C2"] + 4;
        // sp = λp. 0 (λ3. (0 (c2_4 2)) (λx. 2 ((3 2) 0)))
        let sp = {
            let v0_k = arena.var(0);
            let vc2_4 = arena.var(c2_4);
            let v2_s = arena.var(2);
            let c2_s = arena.app(vc2_4, v2_s);
            let a1 = arena.app(v0_k, c2_s);
            let v2_b1 = arena.var(2);
            let v3_s = arena.var(3);
            let v2_b2 = arena.var(2);
            let v0_x = arena.var(0);
            let a32 = arena.app(v3_s, v2_b2);
            let a320 = arena.app(a32, v0_x);
            let b_lam_body = arena.app(v2_b1, a320);
            let b_lam = arena.lam(b_lam_body);
            let a2 = arena.app(a1, b_lam);
            let l3 = db_lams(arena, 3, a2);
            let v0_p = arena.var(0);
            let p_l3 = arena.app(v0_p, l3);
            arena.lam(p_l3)
        };
        let l_raw = db_l_op(arena);
        let l_d = db_lift(arena, l_raw, depth);
        let l_d1a = db_lift(arena, l_d, 1);
        let l_d1b = db_lift(arena, l_d, 1);
        let l_d1c = db_lift(arena, l_d, 1);
        let v0_s0 = arena.var(0);
        let s0_1 = arena.app(l_d1c, v0_s0);
        let s0_2 = arena.app(l_d1b, s0_1);
        let s0_3 = arena.app(l_d1a, s0_2);
        let s0 = arena.lam(s0_3);

        let b1_raw = make_bump_bf1(arena);
        let b1_d1 = db_lift(arena, b1_raw, depth + 1);
        let l_raw2 = db_l_op(arena);
        let l_d1 = db_lift(arena, l_raw2, depth + 1);
        let bfc_raw = make_bump_fc(arena);
        let bfc_d1 = db_lift(arena, bfc_raw, depth + 1);
        let l_bfc = arena.app(l_d1, bfc_d1);
        let v0_b0 = arena.var(0);
        let l_bfc_0 = arena.app(l_bfc, v0_b0);
        let b0_body = arena.app(b1_d1, l_bfc_0);
        let b0 = arena.lam(b0_body);

        let s0_1l = db_lift(arena, s0, 1);
        let b0_1l = db_lift(arena, b0, 1);
        let v0_p0 = arena.var(0);
        let p0_1 = arena.app(v0_p0, s0_1l);
        let p0_2 = arena.app(p0_1, b0_1l);
        let p0 = arena.lam(p0_2);

        let pk = if k_mode == 4 {
            let vc4 = arena.var(env["C4"]);
            let c4_sp = arena.app(vc4, sp);
            arena.app(c4_sp, p0)
        } else if k_mode == 8 {
            let vc2_k = arena.var(env["C2"]);
            let vc4_k = arena.var(env["C4"]);
            let c4_sp = arena.app(vc4_k, sp);
            let c2_c4_sp = arena.app(vc2_k, c4_sp);
            arena.app(c2_c4_sp, p0)
        } else {
            let cn = arena.church(k_mode as usize);
            let cn_d = db_lift(arena, cn, depth);
            let cn_sp = arena.app(cn_d, sp);
            arena.app(cn_sp, p0)
        };

        let f0 = {
            let v2 = arena.var(2);
            let ve1 = arena.var(env["E"] + 4);
            let ve2 = arena.var(env["E"] + 4);
            let v0 = arena.var(0);
            let e_0 = arena.app(ve2, v0);
            let ee_0 = arena.app(ve1, e_0);
            let b = arena.app(v2, ee_0);
            arena.lam(b)
        };
        let c2_3 = env["C2"] + 3;
        let fs = if s_mode == 4 {
            let vc4 = arena.var(env["C4"] + 3);
            let vc2_s = arena.var(c2_3);
            let c4_c2 = arena.app(vc4, vc2_s);
            arena.app(c4_c2, f0)
        } else if s_mode == 8 {
            let vc4a = arena.var(env["C4"] + 3);
            let vc4b = arena.var(env["C4"] + 3);
            let c4_c4 = arena.app(vc4a, vc4b);
            arena.app(c4_c4, f0)
        } else {
            let vc2a = arena.var(c2_3);
            let vc2b = arena.var(c2_3);
            let vc2c = arena.var(c2_3);
            let t1 = arena.app(vc2c, f0);
            let t2 = arena.app(vc2b, t1);
            arena.app(vc2a, t2)
        };
        let d_raw2 = db_d(arena);
        let d2 = db_lift(arena, d_raw2, depth + 2);
        let d_raw3 = db_d(arena);
        let d3 = db_lift(arena, d_raw3, depth + 3);
        let v0_c = arena.var(0);
        let fs_0 = arena.app(fs, v0_c);
        let d3_ap = arena.app(d3, fs_0);
        let lam_c = arena.lam(d3_ap);
        let d2_ap = arena.app(d2, lam_c);
        let cont = db_lams(arena, 2, d2_ap);
        (pk, cont)
    };

    let mut body = arena.app(pk, cont);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

// =============================================================================
// Sprint 69 / 70 (`v0.9.4`) Closed-UTLC Highway #6 (`BandSLP`) & `69G1` Constructors
// =============================================================================

/// Exact maximum λ-nesting depth `d_max(t)` of a De Bruijn term (matches `69G1` `lamDepth`).
pub fn term_lam_depth(arena: &TermArena, root: TermId) -> u32 {
    let mut stack: Vec<(TermId, u32)> = vec![(root, 0)];
    let mut max_d = 0u32;
    while let Some((tid, d)) = stack.pop() {
        match arena.nodes[tid.0 as usize] {
            crate::term::TermNode::Var(_) => {
                if d > max_d {
                    max_d = d;
                }
            }
            crate::term::TermNode::Lam(b) => {
                stack.push((b, d + 1));
            }
            crate::term::TermNode::App(f, a) => {
                stack.push((a, d));
                stack.push((f, d));
            }
        }
    }
    max_d
}

/// Zero-dependency recursive De Bruijn JSON parser (`0` = Var(0), `[b]` = Lam(b), `[f, a]` = App(f, a)).
pub fn parse_db_json(arena: &mut TermArena, src: &str) -> Result<TermId, String> {
    let bytes = src.as_bytes();
    let mut pos = 0usize;

    fn skip_ws(b: &[u8], pos: &mut usize) {
        while *pos < b.len() && matches!(b[*pos], b' ' | b'\t' | b'\r' | b'\n') {
            *pos += 1;
        }
    }

    fn parse_rec(arena: &mut TermArena, b: &[u8], pos: &mut usize) -> Result<TermId, String> {
        skip_ws(b, pos);
        if *pos >= b.len() {
            return Err("unexpected EOF in db_json".into());
        }
        if b[*pos] == b'[' {
            *pos += 1;
            let first = parse_rec(arena, b, pos)?;
            skip_ws(b, pos);
            if *pos >= b.len() {
                return Err("unclosed '[' in db_json".into());
            }
            if b[*pos] == b']' {
                *pos += 1;
                return Ok(arena.lam(first));
            }
            if b[*pos] == b',' {
                *pos += 1;
                let second = parse_rec(arena, b, pos)?;
                skip_ws(b, pos);
                if *pos >= b.len() || b[*pos] != b']' {
                    return Err("expected ']' after app in db_json".into());
                }
                *pos += 1;
                return Ok(arena.app(first, second));
            }
            return Err(format!("unexpected byte '{}' in db_json at {}", b[*pos] as char, *pos));
        }
        if b[*pos].is_ascii_digit() {
            let start = *pos;
            while *pos < b.len() && b[*pos].is_ascii_digit() {
                *pos += 1;
            }
            let num: u32 = core::str::from_utf8(&b[start..*pos])
                .map_err(|_| "invalid utf8")?
                .parse()
                .map_err(|_| "invalid integer")?;
            return Ok(arena.var(num));
        }
        Err(format!("unexpected char '{}' at {}", b[*pos] as char, *pos))
    }

    let root = parse_rec(arena, bytes, &mut pos)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(format!("trailing bytes in db_json at {}", pos));
    }
    Ok(root)
}

/// Sprint 68B7 / 69B6 2-`λ` Open-Box Cascade `OpenBox2Lam(var, k, s)` (`var = 1` is `OpenBox2Lam_v1`).
pub fn make_open_box_2lam(arena: &mut TermArena, var: u8, k: usize, s: usize) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);

    let h0 = if var == 0 {
        let v1 = arena.var(1);
        let ve = arena.var(env["E"] + 2);
        let vl = arena.var(env["L"] + 2);
        let vfc = arena.var(env["FC"] + 2);
        let v0 = arena.var(0);
        let lfc = arena.app(vl, vfc);
        let lfc0 = arena.app(lfc, v0);
        let el = arena.app(ve, lfc0);
        let ap = arena.app(v1, el);
        db_lams(arena, 2, ap)
    } else {
        let ve = arena.var(env["E"] + 2);
        let vl = arena.var(env["L"] + 2);
        let vfc = arena.var(env["FC"] + 2);
        let v1 = arena.var(1);
        let v0 = arena.var(0);
        let lfc = arena.app(vl, vfc);
        let a10 = arena.app(v1, v0);
        let lfc10 = arena.app(lfc, a10);
        let ap = arena.app(ve, lfc10);
        db_lams(arena, 2, ap)
    };
    push(&mut env, &mut rhss, "H0", h0);

    let vc2 = arena.var(env["C2"]);
    let vl = arena.var(env["L"]);
    let s0 = arena.app(vc2, vl);
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2_i = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2_i, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = env[&format!("H{}", i - 1)] + 2;
        let sp = env[&format!("S{}", i - 1)] + 2;
        let vhp1 = arena.var(hp);
        let vsp = arena.var(sp);
        let vhp2 = arena.var(hp);
        let v1 = arena.var(1);
        let v0 = arena.var(0);
        let hp_1 = arena.app(vhp2, v1);
        let sp_hp1 = arena.app(vsp, hp_1);
        let out1 = arena.app(vhp1, sp_hp1);
        let out2 = arena.app(out1, v0);
        let hi = db_lams(arena, 2, out2);
        push(&mut env, &mut rhss, &format!("H{}", i), hi);
    }

    let hk = env[&format!("H{}", k)] + 1;
    let id_raw = db_id(arena);
    let i1 = db_lift(arena, id_raw, (env.len() + 1) as u32);
    let vhk = arena.var(hk);
    let ve1 = arena.var(env["E"] + 1);
    let v0f = arena.var(0);
    let e_0 = arena.app(ve1, v0f);
    let hk_i = arena.app(vhk, i1);
    let f0_ap = arena.app(hk_i, e_0);
    let f0 = arena.lam(f0_ap);
    push(&mut env, &mut rhss, "F0", f0);

    for j in 1..=s {
        let vc2_j = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2_j, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B1 / 69B6 3-`λ` Open-Box Cascade `OpenBox2Lam_v3(k, s)` (with inline `BUMP_BF_1`, `OpenBox2Lam_v3_B`).
pub fn make_open_box_v3(arena: &mut TermArena, k: usize, s: usize) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let fc = db_fc(arena);
    let fc_rhs = db_lift(arena, fc, env.len() as u32);
    push(&mut env, &mut rhss, "FC", fc_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);

    let v2 = arena.var(2);
    let v1 = arena.var(1);
    let ve = arena.var(env["E"] + 3);
    let vl = arena.var(env["L"] + 3);
    let vfc = arena.var(env["FC"] + 3);
    let v0 = arena.var(0);
    let lfc = arena.app(vl, vfc);
    let lfc0 = arena.app(lfc, v0);
    let el = arena.app(ve, lfc0);
    let a1 = arena.app(v1, el);
    let a2 = arena.app(v2, a1);
    let h0 = db_lams(arena, 3, a2);
    push(&mut env, &mut rhss, "H0", h0);

    let vc2 = arena.var(env["C2"]);
    let vl0 = arena.var(env["L"]);
    let s0 = arena.app(vc2, vl0);
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2_i = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2_i, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = env[&format!("H{}", i - 1)] + 3;
        let sp = env[&format!("S{}", i - 1)] + 3;
        let vhp1 = arena.var(hp);
        let v2a = arena.var(2);
        let vsp = arena.var(sp);
        let vhp2 = arena.var(hp);
        let v2b = arena.var(2);
        let v1b = arena.var(1);
        let v0b = arena.var(0);
        let hp2_2 = arena.app(vhp2, v2b);
        let hp2_2_1 = arena.app(hp2_2, v1b);
        let sp_in = arena.app(vsp, hp2_2_1);
        let hp1_2 = arena.app(vhp1, v2a);
        let hp1_2_sp = arena.app(hp1_2, sp_in);
        let out = arena.app(hp1_2_sp, v0b);
        let hi = db_lams(arena, 3, out);
        push(&mut env, &mut rhss, &format!("H{}", i), hi);
    }

    let hk = env[&format!("H{}", k)] + 1;
    let id_a = db_id(arena);
    let i1a = db_lift(arena, id_a, (env.len() + 1) as u32);
    let id_b = db_id(arena);
    let i1b = db_lift(arena, id_b, (env.len() + 1) as u32);
    let vhk = arena.var(hk);
    let ve1 = arena.var(env["E"] + 1);
    let v0f = arena.var(0);
    let e_0 = arena.app(ve1, v0f);
    let a1 = arena.app(vhk, i1a);
    let a2 = arena.app(a1, i1b);
    let f0_ap = arena.app(a2, e_0);
    let f0 = arena.lam(f0_ap);
    push(&mut env, &mut rhss, "F0", f0);

    for j in 1..=s {
        let vc2_j = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2_j, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B4 / 69B6 1-to-1 graph-aligned `OpenBox2Lam_v3(k, s)` with `let B0 = BUMP_BF_1` vs `let B0 = I`!
/// (`use_bump = false` is bump-free `OpenBox2Lam_v3_I(k)`!).
pub fn make_open_box_v3_let_bump(
    arena: &mut TermArena,
    k: usize,
    s: usize,
    use_bump: bool,
) -> TermId {
    make_open_box_mlam(arena, 3, k, s, if use_bump { 1 } else { 0 }, false)
}

/// Sprint 69G1 Generalized `OpenBox_mLam(m, k, s, seed, use_c4_bar)` (`m >= 2`):
/// - `seed = 0`: `I` (bump-free; `m = 3, use_c4_bar = false` is exact `OpenBox2Lam_v3_I(k)`),
/// - `seed = 1`: `BUMP_BF_1`,
/// - `seed = 2`: `UT_S509`.
pub fn make_open_box_mlam(
    arena: &mut TermArena,
    m: usize,
    k: usize,
    s: usize,
    seed: u8,
    use_c4_bar: bool,
) -> TermId {
    assert!(m >= 2 && k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let b0_raw = match seed {
        0 => db_id(arena),
        1 => make_bump_bf1(arena),
        _ => make_ut_s509(arena),
    };
    let b0_rhs = db_lift(arena, b0_raw, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0_rhs);

    let vb0 = arena.var(env["B0"] + m as u32);
    let v0 = arena.var(0);
    let mut inner = arena.app(vb0, v0);
    for j in 1..m {
        let vj = arena.var(j as u32);
        inner = arena.app(vj, inner);
    }
    let h0 = db_lams(arena, m, inner);
    push(&mut env, &mut rhss, "H0", h0);

    let vc2 = arena.var(env["C2"]);
    let vl0 = arena.var(env["L"]);
    let s0 = arena.app(vc2, vl0);
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2_i = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2_i, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = env[&format!("H{}", i - 1)] + m as u32;
        let sp = env[&format!("S{}", i - 1)] + m as u32;
        let mut inner_call = arena.var(hp);
        for j in (1..m).rev() {
            let vj = arena.var(j as u32);
            inner_call = arena.app(inner_call, vj);
        }
        let vsp = arena.var(sp);
        let sp_in = arena.app(vsp, inner_call);
        let mut outer_call = arena.var(hp);
        for j in (2..m).rev() {
            let vj = arena.var(j as u32);
            outer_call = arena.app(outer_call, vj);
        }
        outer_call = arena.app(outer_call, sp_in);
        let v0i = arena.var(0);
        outer_call = arena.app(outer_call, v0i);
        let hi = db_lams(arena, m, outer_call);
        push(&mut env, &mut rhss, &format!("H{}", i), hi);
    }

    let hk = env[&format!("H{}", k)] + 1;
    let mut call_h = arena.var(hk);
    for _ in 0..(m - 1) {
        let id_raw = db_id(arena);
        let i1 = db_lift(arena, id_raw, (env.len() + 1) as u32);
        call_h = arena.app(call_h, i1);
    }
    let ve1 = arena.var(env["E"] + 1);
    let v0f = arena.var(0);
    let e_0 = arena.app(ve1, v0f);
    let f0_ap = arena.app(call_h, e_0);
    let f0 = arena.lam(f0_ap);
    push(&mut env, &mut rhss, "F0", f0);

    let mut body = if use_c4_bar {
        let c2a = arena.church(2);
        let c2b = arena.church(2);
        let c4_raw = arena.app(c2a, c2b);
        let c4_rhs = db_lift(arena, c4_raw, env.len() as u32);
        push(&mut env, &mut rhss, "C4", c4_rhs);
        let vc4a = arena.var(env["C4"] + 1);
        let vc4b = arena.var(env["C4"] + 1);
        let vf0 = arena.var(env["F0"] + 1);
        let c4c4 = arena.app(vc4a, vc4b);
        let fv = arena.app(c4c4, vf0);
        let vd0 = arena.var(env["D"]);
        let vd1 = arena.var(env["D"] + 1);
        let v0t = arena.var(0);
        let fv_0 = arena.app(fv, v0t);
        let d1_ap = arena.app(vd1, fv_0);
        let lam_in = arena.lam(d1_ap);
        arena.app(vd0, lam_in)
    } else {
        for j in 1..=s {
            let vc2_j = arena.var(env["C2"]);
            let vp = arena.var(env[&format!("F{}", j - 1)]);
            let fj = arena.app(vc2_j, vp);
            push(&mut env, &mut rhss, &format!("F{}", j), fj);
        }
        let vd0 = arena.var(env["D"]);
        let vd1 = arena.var(env["D"] + 1);
        let vfs = arena.var(env[&format!("F{}", s)] + 1);
        let v0t = arena.var(0);
        let fs_0 = arena.app(vfs, v0t);
        let d1_ap = arena.app(vd1, fs_0);
        let lam_in = arena.lam(d1_ap);
        arena.app(vd0, lam_in)
    };
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69G1 `C_2^k` tower constructor (`kind = 0`: `L_OP`, `1`: `EXP`, `2`: `K`).
pub fn make_c2_tower(arena: &mut TermArena, kind: u8, k: usize) -> TermId {
    assert!(k >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);

    let mut body = match kind {
        0 => {
            let l_op = db_l_op(arena);
            let b_rhs = db_lift(arena, l_op, env.len() as u32);
            push(&mut env, &mut rhss, "B", b_rhs);
            let vc2 = arena.var(env["C2"]);
            let vb = arena.var(env["B"]);
            let s0 = arena.app(vc2, vb);
            push(&mut env, &mut rhss, "S0", s0);
            for i in 1..k {
                let vc2_i = arena.var(env["C2"]);
                let vp = arena.var(env[&format!("S{}", i - 1)]);
                let si = arena.app(vc2_i, vp);
                push(&mut env, &mut rhss, &format!("S{}", i), si);
            }
            let vd0 = arena.var(env["D"]);
            let vd1 = arena.var(env["D"] + 1);
            let vsv = arena.var(env[&format!("S{}", k - 1)] + 1);
            let id_raw = db_id(arena);
            let i1 = db_lift(arena, id_raw, (env.len() + 1) as u32);
            let v0 = arena.var(0);
            let sv_i = arena.app(vsv, i1);
            let sv_i_0 = arena.app(sv_i, v0);
            let d1_ap = arena.app(vd1, sv_i_0);
            let lam_in = arena.lam(d1_ap);
            arena.app(vd0, lam_in)
        }
        1 => {
            let exp = db_ut_exp_lam(arena);
            let f0_rhs = db_lift(arena, exp, env.len() as u32);
            push(&mut env, &mut rhss, "F0", f0_rhs);
            for i in 1..=k {
                let vc2_i = arena.var(env["C2"]);
                let vp = arena.var(env[&format!("F{}", i - 1)]);
                let fi = arena.app(vc2_i, vp);
                push(&mut env, &mut rhss, &format!("F{}", i), fi);
            }
            let vd0 = arena.var(env["D"]);
            let vd1 = arena.var(env["D"] + 1);
            let vfk = arena.var(env[&format!("F{}", k)] + 1);
            let v0 = arena.var(0);
            let fk_0 = arena.app(vfk, v0);
            let d1_ap = arena.app(vd1, fk_0);
            let lam_in = arena.lam(d1_ap);
            arena.app(vd0, lam_in)
        }
        _ => {
            let kk = db_k(arena);
            let s0_rhs = db_lift(arena, kk, env.len() as u32);
            push(&mut env, &mut rhss, "S0", s0_rhs);
            for i in 1..=k {
                let vc2_i = arena.var(env["C2"]);
                let vp = arena.var(env[&format!("S{}", i - 1)]);
                let si = arena.app(vc2_i, vp);
                push(&mut env, &mut rhss, &format!("S{}", i), si);
            }
            let vsk = arena.var(env[&format!("S{}", k)]);
            let id_raw = db_id(arena);
            let i0 = db_lift(arena, id_raw, env.len() as u32);
            arena.app(vsk, i0)
        }
    };
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Sprint 69B4 / 69B6 `STR = 7` Champion #1: `dpn_f9_v5_k5s2_t7w0a2` (`ast = 257`, `d_max = 23`, `W_M2 = 221`).
pub fn make_dpn_f9_v5_k5s2_t7w0a2(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[[[[[[[3,[[[9,[[5,[2,0]]]],0]]]],[[6,6],0]]],[[1,[4,[4,0]]]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0,[0]],[0]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[8,2],[7,[[8,2],1]]],0]]]]]],[8,0]]],[7,0]]],[6,0]]],[5,0]]],[4,3]]],[[[[2,[1,[4,[[5,3],0]]]]]]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[0,0]]],[[[1,[1,0]]]]]";
    let tm = parse_db_json(arena, DB).expect("valid dpn_f9_v5_k5s2_t7w0a2");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 69B4 / 69B6 `STR = 7` Champion #2: `dpn_f9_v9_k6s7_t7w5a5` (`ast = 294`, `d_max = 28`, `W_M2 = 256`).
pub fn make_dpn_f9_v9_k6s7_t7w5a5(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[[[[[[[[[[[[[3,[[[9,[[5,[2,0]]]],0]]]],[[[7,6],7],0]]],[[1,[4,[4,0]]]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0,[0]],[0]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[9,2],[8,[[9,2],1]]],0]]]]]],[9,0]]],[8,0]]],[7,0]]],[6,0]]],[5,0]]],[4,3]]],[[[[2,[1,[4,[[5,3],0]]]]]]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[0,0]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid dpn_f9_v9_k6s7_t7w5a5");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Sprint 69B4 / 69B6 `STR = 5` Secondary Champion: `dpn_f4_v7_k7s5_t0w6a4` (`ast = 302`, `d_max = 23`).
pub fn make_dpn_f4_v7_k7s5_t0w6a4(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[1,[1,0]]]],[[[1,[[[0,0]],[1]]]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[17,[[18,[1,0]]]]],[20,0]]],[19,0]]],[18,0]]],[17,0]]],[16,0]]],[[[[[[2,0],0],[15,1]]],[0]]]]],[[[[[[3,2],[17,[7,[[3,2],1]]]],0]]]]]],[[[[[[3,2],[16,[7,[[3,2],1]]]],0]]]]]],[[[[[[3,2],[15,[7,[[3,2],1]]]],0]]]]]],[[[[[[3,2],[14,[7,[[3,2],1]]]],0]]]]]],[[[[[[8,2],[13,[7,[[8,2],1]]]],0]]]]]],[9,0]]],[8,0]]],[7,0]]],[6,0]]],[5,4]]],[[[[2,[1,[[[[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[[0,[0]]],[1]]]],[0]]],[0]]],[0]],0]],0]]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]]";
    let tm = parse_db_json(arena, DB).expect("valid dpn_f4_v7_k7s5_t0w6a4");
    debug_assert!(arena.is_closed(tm));
    tm
}

// =============================================================================
// Sprint 70–71 (`v0.9.5`) Track 70I1 Weapon 14 Breaker Class I & II Champions,
// `70C1` Strad2/3 & `φ = 0` Double-Squeeze, `70B1` `d_max = 1` `T_n T_m`,
// & `70L1` `d_max <= 3` Turner `{S, K, I, B, C}` Bracket Abstraction Builders!
// =============================================================================

/// Track `70I1` Weapon 14 Breaker Class I (`se_dpn` asymmetric free-end clamp trap):
/// `w14_xover_se_dpn_3593` (`ast = 440`, `d_max = 34`; `M0` holds `W = 4`, `P0_R1`/`M2` explode to `161..225`).
pub fn make_w14_xover_se_dpn_3593(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[24,[[23,[1,0]]]]],[26,0]]],[25,[[[[[[[1]],0],[0]]],[1,[[[[[0,[0]]],[1]]],0]]]]]]],[24,0]]],[23,0]]],[22,0]]],[[[[[0,0]],3],[20,0]]]],0]]],[[2,[0,0]]]]],[[2,[[18,1],0]]]]],[[2,[[17,3],[[[[[[[1]],0],[0]]],[1,[[[[[1,[1,0]]]],[[[[0,[21]]],[1]]]],0]]]]]]]]],[[[0],[[16,[[[[1]],0],[0]]],0]]]]],[[2,[[15,3],0]]]]],[[2,[[14,1],0]]]]],[[2,[[13,4],0]]]]],[[3,[[12,1],0]]]]],[[3,[[11,4],0]]]],0]]],[[2,[[9,1],0]]]]],[[2,[[8,3],0]]]]],[[2,[[7,1],0]]]]],[[[2,[[6,3],0]]],[[[[1,0]]],[[2,[[[[[1,[1,[1,[1,[1,0]]]]]]],[6,3]],0]]]]]]],[[2,[[5,1],0]]]]],[[[[[[[1]],0],[0]]],[1,[1,0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,1],0]]]],[0]],[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]],[[[[[0,[0]]],[1]]],0]]]]]],3]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],3],[[[1,0]]]]],[0]]],[0]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid w14_xover_se_dpn_3593");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `70I1` Weapon 14 Breaker Class I (`fifo` asymmetric free-end clamp trap):
/// `w14_xover_fifo_3611` (`ast = 461`, `d_max = 27`; `M0` holds `W = 8`, `P0_R1`/`M2` explode to `260..463`).
pub fn make_w14_xover_fifo_3611(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[19,[[[1,0],[1,0]]]]],[21,0]]],[[[[[[[[1]],0],[0]]],[11,[[[[[0,[0]]],[1]]],0]]]],0]]],[19,0]]],0]],[[2,[16,0]]]]],[[2,[[[[[1]],0],[0]],[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[[[3,[2,[3,0]]]],0]]]],[[[[3,[4,[3,0]]]],0]]]],[0]]],[[[[[[3,[0]],[0]],0]],[[[[[1,0]]],[[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]],0]]]]],[[[[[[[[[[[[1]],0],[0]]],[[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[4,[1]]]],[[1]]]],[[[[[[[1,[1,0]]]]],[0]]],[0]]],[0]],[[[[[0,[0]]],[1]]],0]]]],[0]],0]],[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]]]],[[0,0]]],[[[[[1]],0],[0]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,[[[[[[[1]],0],4]],[1,[[[[[0,[0]]],[1]]],0]]]]]]]]]],[0]]],[[[[[[[[0,0]]],[1,[1,0]]]]],0]]]";
    let tm = parse_db_json(arena, DB).expect("valid w14_xover_fifo_3611");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `70I1` Weapon 14 Breaker Class II (`se_dpn` all-mode `[1, 2)`-slot trap via `C2_self`):
/// `w14_xover_se_dpn_2943` (`ast = 512`, `d_max = 38`; shatters ALL 6 `H7` modes `W = 300..616`!).
pub fn make_w14_xover_se_dpn_2943(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[28,[[[1,[[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]],0]],[1,0]]]]],[31,0]]],[30,0]]],[29,0]]],[28,0]]],[[2,[[[[26,26],0]],0]]]]],[8]]],[[[[0,0]],[2,[[13,1],0]]]]]],[[[[3,[[14,4],1]],0]]]]],[[2,[[12,1],0]]]]],[[2,[[12,3],0]]]]],[[2,[[11,1],0]]]]],[[2,[[[[[1,[1,0]]]],[11,3]],0]]]]],[[2,[4,0]]]]],[[[[3,[[11,4],0]]],0]]]],[[2,[[9,1],0]]]]],[[2,[[9,3],0]]]]],[[2,[[8,1],0]]]]],[[9,[[8,10],0]]]]],[[9,[[7,8],0]]]]],[12,0]]],[11,0]]],[[[0,0]],[10,0]]]],[9,0]]],[8,0]]],[7,0]]],[6,4]]],[[[[[[[1]],0],[0]]],[[[[[[[1,0]]],[[[[[[1,0]]],[[6,[[[[[[1,1],0]]],[[[[0,[0]]],[1]]]],0]]]],0]]],[[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[[[[[1,0]]],[[[1,0]]]]]]],[1]]],0]]],0]]],[[[[[[[[[0,[0]]],[1]]],[0,[0]]]],[1]]],0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[[[1,0]]],[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]]],0]],0]]],[[[[[0,[0]]],[1]]],0]]]]]],[[0,0]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],0]],[[[1,[[1,1],[[1,0]]]]]]]";
    let tm = parse_db_json(arena, DB).expect("valid w14_xover_se_dpn_2943");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `70I1` Weapon 14 Breaker Class II (`fifo` high-residual `BandForm` cliff + `[1, 2)` trap):
/// `w14_xover_fifo_3321` (`ast = 516`, `d_max = 34`; shatters ALL 6 `H7` modes `W = 86..372`!).
pub fn make_w14_xover_fifo_3321(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[26,[[27,[2,0]]]]],[[2,[3,0]]]]],[[2,16]]]],[[2,[3,0]]]]],[[2,[20,0]]]]],[20]]],[[[[3,[24,0]]],0]]]],[[2,[[12,[3,3]],0]]]]],[[2,[[11,1],0]]]]],[[2,[[[[[[0,0]],0]]],1]]]]],[[2,[[10,1],0]]]]],[[2,[[10,3],0]]]]],[[2,[[9,1],0]]]]],[[2,[[9,3],0]]]]],[[2,[[8,1],0]]]]],[[2,[[[[9,0]],3],0]]]]],[[2,[[7,[[2,0]]],0]]]]],[[8,[[0],[[11,1],0]]]]]],[[8,[[6,7],0]]]]],[11,0]]],[10,0]]],[9,0]]],[8,0]]],[[[[[1,[1,[1,0]]]]],7],0]]],[6,5]]],[[[[[[[1]],0],[0]]],[[[[[[[1,0]]],[[[[[[[[1]],0],[0]]],[[[[[1]],0],[0]]]],[[[[[[[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]],1],0]]],[[[[0,[0]]],[1]]]],0]]]],0]],[[[[[0,[0]]],[1]]],0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[[0,[0]]],[1]]],[[[[0,[0]]],[1]]]]],0]]],[[[[[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]],[[0,[0]]]],[1]]],0]]]]]],[[0,0]]]],[[[[[1,0],[0]]],[1]]]]],[[[[[[5]],0],[[0,0]]],[[0,0]]]]]],[[[1,0]]]],[[[0,0]]]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid w14_xover_fifo_3321");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `70B1` `d_max = 1` multi-fan self-application `T_n T_m` (`T_n = λx. x x ... x`, `n, m >= 2`).
pub fn make_t_n_t_m(arena: &mut TermArena, n: usize, m: usize) -> TermId {
    assert!(n >= 2 && m >= 2);
    let mk_t = |arena: &mut TermArena, cnt: usize| -> TermId {
        let mut cur = arena.var(0);
        for _ in 1..cnt {
            let v0 = arena.var(0);
            cur = arena.app(cur, v0);
        }
        arena.lam(cur)
    };
    let tn = mk_t(arena, n);
    let tm = mk_t(arena, m);
    let out = arena.app(tn, tm);
    debug_assert!(arena.is_closed(out));
    debug_assert_eq!(term_lam_depth(arena, out), 1);
    out
}

/// Helper: `Strad_n(base) = λx. E^n (base (FC^n x))` (seam-straddling bump from `69G3` / `70C1`).
fn db_strad_bump(arena: &mut TermArena, base: TermId, n_conj: usize) -> TermId {
    if n_conj == 0 {
        return base;
    }
    let mut cur = arena.var(0);
    for _ in 0..n_conj {
        let fc = db_fc(arena);
        let fc1 = db_lift(arena, fc, 1);
        cur = arena.app(fc1, cur);
    }
    let b1 = db_lift(arena, base, 1);
    cur = arena.app(b1, cur);
    for _ in 0..n_conj {
        let ex = db_ut_exp_lam(arena);
        let ex1 = db_lift(arena, ex, 1);
        cur = arena.app(ex1, cur);
    }
    arena.lam(cur)
}

/// `69G3` / `70C1` `Strad{n_conj}_OpenBox(k, s)`: seam-straddling 2-lambda OpenBox cascade.
pub fn make_strad_openbox(arena: &mut TermArena, n_conj: usize, k: usize, s: usize) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };
    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let b1 = make_bump_bf1(arena);
    let sb = db_strad_bump(arena, b1, n_conj);
    let b0_rhs = db_lift(arena, sb, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0_rhs);

    let vb0 = arena.var(env["B0"] + 2);
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let a1 = arena.app(v1, v0);
    let a2 = arena.app(vb0, a1);
    let h0 = db_lams(arena, 2, a2);
    push(&mut env, &mut rhss, "H0", h0);

    let vc2 = arena.var(env["C2"]);
    let vl = arena.var(env["L"]);
    let s0 = arena.app(vc2, vl);
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2_i = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2_i, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let hp = env[&format!("H{}", i - 1)] + 2;
        let sp = env[&format!("S{}", i - 1)] + 2;
        let vhp1 = arena.var(hp);
        let vsp = arena.var(sp);
        let vhp2 = arena.var(hp);
        let v1i = arena.var(1);
        let v0i = arena.var(0);
        let hp_1 = arena.app(vhp2, v1i);
        let sp_hp1 = arena.app(vsp, hp_1);
        let out1 = arena.app(vhp1, sp_hp1);
        let out2 = arena.app(out1, v0i);
        let hi = db_lams(arena, 2, out2);
        push(&mut env, &mut rhss, &format!("H{}", i), hi);
    }
    let hk = env[&format!("H{}", k)] + 1;
    let id_raw = db_id(arena);
    let i1 = db_lift(arena, id_raw, (env.len() + 1) as u32);
    let vhk = arena.var(hk);
    let ve1 = arena.var(env["E"] + 1);
    let v0f = arena.var(0);
    let e_0 = arena.app(ve1, v0f);
    let hk_i = arena.app(vhk, i1);
    let f0_ap = arena.app(hk_i, e_0);
    let f0 = arena.lam(f0_ap);
    push(&mut env, &mut rhss, "F0", f0);
    for j in 1..=s {
        let vc2_j = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vc2_j, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// `69G3` / `70C1` `Strad{n_conj}_Casc(k, s)` (with `use_c3 = false` for `C2`, `true` for `Strad3_Dbl_C3`).
pub fn make_strad_casc(
    arena: &mut TermArena,
    n_conj: usize,
    k: usize,
    s: usize,
    use_c3: bool,
) -> TermId {
    assert!(k >= 1 && s >= 1);
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };
    let c2 = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2);
    let c3 = arena.church(3);
    let c3_rhs = db_lift(arena, c3, env.len() as u32);
    push(&mut env, &mut rhss, "C3", c3_rhs);
    let l_op = db_l_op(arena);
    let l_rhs = db_lift(arena, l_op, env.len() as u32);
    push(&mut env, &mut rhss, "L", l_rhs);
    let exp = db_ut_exp_lam(arena);
    let e_rhs = db_lift(arena, exp, env.len() as u32);
    push(&mut env, &mut rhss, "E", e_rhs);
    let d = db_d(arena);
    let d_rhs = db_lift(arena, d, env.len() as u32);
    push(&mut env, &mut rhss, "D", d_rhs);
    let b1 = make_bump_bf1(arena);
    let sb = db_strad_bump(arena, b1, n_conj);
    let b0_rhs = db_lift(arena, sb, env.len() as u32);
    push(&mut env, &mut rhss, "B0", b0_rhs);
    let vc2 = arena.var(env["C2"]);
    let vl = arena.var(env["L"]);
    let s0 = arena.app(vc2, vl);
    push(&mut env, &mut rhss, "S0", s0);
    for i in 1..k {
        let vc2_i = arena.var(env["C2"]);
        let vp = arena.var(env[&format!("S{}", i - 1)]);
        let si = arena.app(vc2_i, vp);
        push(&mut env, &mut rhss, &format!("S{}", i), si);
    }
    for i in 1..=k {
        let bp = env[&format!("B{}", i - 1)] + 1;
        let sp = env[&format!("S{}", i - 1)] + 1;
        let vbp1 = arena.var(bp);
        let vsp = arena.var(sp);
        let vbp2 = arena.var(bp);
        let v0 = arena.var(0);
        let sh = arena.app(vsp, vbp2);
        let sh0 = arena.app(sh, v0);
        let bi_ap = arena.app(vbp1, sh0);
        let bi = arena.lam(bi_ap);
        push(&mut env, &mut rhss, &format!("B{}", i), bi);
    }
    let vbk = arena.var(env[&format!("B{}", k)] + 1);
    let ve = arena.var(env["E"] + 1);
    let v0f = arena.var(0);
    let e0 = arena.app(ve, v0f);
    let f0_ap = arena.app(vbk, e0);
    let f0 = arena.lam(f0_ap);
    push(&mut env, &mut rhss, "F0", f0);
    let it_nm = if use_c3 { "C3" } else { "C2" };
    for j in 1..=s {
        let vit = arena.var(env[it_nm]);
        let vp = arena.var(env[&format!("F{}", j - 1)]);
        let fj = arena.app(vit, vp);
        push(&mut env, &mut rhss, &format!("F{}", j), fj);
    }
    let vd0 = arena.var(env["D"]);
    let vd1 = arena.var(env["D"] + 1);
    let vfs = arena.var(env[&format!("F{}", s)] + 1);
    let v0t = arena.var(0);
    let fs_0 = arena.app(vfs, v0t);
    let d1_ap = arena.app(vd1, fs_0);
    let lam_in = arena.lam(d1_ap);
    let mut body = arena.app(vd0, lam_in);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}

/// Track `70C1` top-level `APP` term with rich live `φ = 0` free-end links (`AppTop_C22BUMP_D`):
/// `((C2 (C2 BUMP_BF_1)) D) (UT_S509 D I)`.
pub fn make_app_top_zero_pot(arena: &mut TermArena) -> TermId {
    let c2a = arena.church(2);
    let c2b = arena.church(2);
    let b1 = make_bump_bf1(arena);
    let d1 = db_d(arena);
    let s509 = make_ut_s509(arena);
    let d2 = db_d(arena);
    let id = db_id(arena);
    let inner = arena.app(c2b, b1);
    let c2_in = arena.app(c2a, inner);
    let lhs = arena.app(c2_in, d1);
    let s_d = arena.app(s509, d2);
    let rhs = arena.app(s_d, id);
    let tm = arena.app(lhs, rhs);
    debug_assert!(arena.is_closed(tm));
    tm
}

// =============================================================================
// Track `70L1` `d_max <= 3` SKI / `{S, K, I, B, C}` Constant-Window `[1, 4]` Builders
// =============================================================================

fn db_ski_s(arena: &mut TermArena) -> TermId {
    // Schönfinkel S = λx.λy.λz. (x z) (y z) (`d_max = 3`)
    let v2 = arena.var(2);
    let v0a = arena.var(0);
    let v1 = arena.var(1);
    let v0b = arena.var(0);
    let xz = arena.app(v2, v0a);
    let yz = arena.app(v1, v0b);
    let body = arena.app(xz, yz);
    db_lams(arena, 3, body)
}

fn db_b_comb(arena: &mut TermArena) -> TermId {
    // B = λx.λy.λz. x (y z) (`d_max = 3`, linear!)
    let v2 = arena.var(2);
    let v1 = arena.var(1);
    let v0 = arena.var(0);
    let yz = arena.app(v1, v0);
    let xyz = arena.app(v2, yz);
    db_lams(arena, 3, xyz)
}

fn db_c_comb(arena: &mut TermArena) -> TermId {
    // C = λx.λy.λz. x z y (`d_max = 3`, linear!)
    let v2 = arena.var(2);
    let v0 = arena.var(0);
    let v1 = arena.var(1);
    let xz = arena.app(v2, v0);
    let xzy = arena.app(xz, v1);
    db_lams(arena, 3, xzy)
}

fn db_b_ski(arena: &mut TermArena) -> TermId {
    // B_SKI = S (K S) K
    let s1 = db_ski_s(arena);
    let k1 = db_k(arena);
    let s2 = db_ski_s(arena);
    let k2 = db_k(arena);
    let ks = arena.app(k1, s2);
    let sks = arena.app(s1, ks);
    arena.app(sks, k2)
}

fn db_c_ski(arena: &mut TermArena) -> TermId {
    // C_SKI = S (B B S) (K K)
    let s1 = db_ski_s(arena);
    let b1 = db_b_ski(arena);
    let b2 = db_b_ski(arena);
    let s2 = db_ski_s(arena);
    let k1 = db_k(arena);
    let k2 = db_k(arena);
    let bb = arena.app(b1, b2);
    let bbs = arena.app(bb, s2);
    let kk = arena.app(k1, k2);
    let sbbs = arena.app(s1, bbs);
    arena.app(sbbs, kk)
}

/// Track `70L1` constructive Turner bracket abstraction compiling ANY closed De Bruijn λ-term
/// into a closed `d_max <= 3` combinator term (`pure_ski = false`: `{S, K, I, B, C}`;
/// `pure_ski = true`: pure `{S, K, I}`).
pub fn compile_to_skibc(arena: &mut TermArena, root: TermId, pure_ski: bool) -> TermId {
    assert!(arena.is_closed(root), "compile_to_skibc requires a closed term!");

    #[derive(Clone)]
    enum CExpr {
        Comb(u8), // 0=S, 1=K, 2=I, 3=B, 4=C
        Var(u32),
        App(Box<CExpr>, Box<CExpr>),
    }

    fn has_var0(e: &CExpr) -> bool {
        match e {
            CExpr::Comb(_) => false,
            CExpr::Var(k) => *k == 0,
            CExpr::App(a, b) => has_var0(a) || has_var0(b),
        }
    }

    fn shift_down(e: CExpr) -> CExpr {
        match e {
            CExpr::Comb(c) => CExpr::Comb(c),
            CExpr::Var(k) => CExpr::Var(k.checked_sub(1).expect("shift_down on var(0)")),
            CExpr::App(a, b) => CExpr::App(Box::new(shift_down(*a)), Box::new(shift_down(*b))),
        }
    }

    fn abs0(e: CExpr, use_bc: bool) -> CExpr {
        if !has_var0(&e) {
            return CExpr::App(Box::new(CExpr::Comb(1)), Box::new(shift_down(e)));
        }
        match e {
            CExpr::Var(0) => CExpr::Comb(2),
            CExpr::App(a, b) => {
                if matches!(*b, CExpr::Var(0)) && !has_var0(&a) {
                    return shift_down(*a);
                }
                let h1 = has_var0(&a);
                let h2 = has_var0(&b);
                if use_bc {
                    if !h1 && h2 {
                        return CExpr::App(
                            Box::new(CExpr::App(
                                Box::new(CExpr::Comb(3)),
                                Box::new(shift_down(*a)),
                            )),
                            Box::new(abs0(*b, use_bc)),
                        );
                    }
                    if h1 && !h2 {
                        return CExpr::App(
                            Box::new(CExpr::App(
                                Box::new(CExpr::Comb(4)),
                                Box::new(abs0(*a, use_bc)),
                            )),
                            Box::new(shift_down(*b)),
                        );
                    }
                }
                CExpr::App(
                    Box::new(CExpr::App(
                        Box::new(CExpr::Comb(0)),
                        Box::new(abs0(*a, use_bc)),
                    )),
                    Box::new(abs0(*b, use_bc)),
                )
            }
            _ => unreachable!(),
        }
    }

    fn to_cexpr(arena: &TermArena, tid: TermId, use_bc: bool) -> CExpr {
        match arena.get(tid) {
            TermNode::Var(k) => CExpr::Var(k),
            TermNode::Lam(b) => abs0(to_cexpr(arena, b, use_bc), use_bc),
            TermNode::App(f, a) => {
                CExpr::App(Box::new(to_cexpr(arena, f, use_bc)), Box::new(to_cexpr(arena, a, use_bc)))
            }
        }
    }

    fn emit(arena: &mut TermArena, e: &CExpr, pure_ski: bool) -> TermId {
        match e {
            CExpr::Comb(0) => db_ski_s(arena),
            CExpr::Comb(1) => db_k(arena),
            CExpr::Comb(2) => db_id(arena),
            CExpr::Comb(3) => if pure_ski { db_b_ski(arena) } else { db_b_comb(arena) },
            CExpr::Comb(4) => if pure_ski { db_c_ski(arena) } else { db_c_comb(arena) },
            CExpr::App(a, b) => {
                let fa = emit(arena, a, pure_ski);
                let fb = emit(arena, b, pure_ski);
                arena.app(fa, fb)
            }
            _ => unreachable!("Closed term compiled with leftover free variable!"),
        }
    }

    let cexpr = to_cexpr(arena, root, true);
    let out = emit(arena, &cexpr, pure_ski);
    debug_assert!(arena.is_closed(out));
    debug_assert!(term_lam_depth(arena, out) <= 3);
    out
}

/// Track `70L1` `Omega_SKI = (S I I) (S I I)` (`d_max = 3`, `ast = 33`).
pub fn make_omega_ski(arena: &mut TermArena) -> TermId {
    let mk_sii = |arena: &mut TermArena| -> TermId {
        let s = db_ski_s(arena);
        let i1 = db_id(arena);
        let i2 = db_id(arena);
        let si = arena.app(s, i1);
        arena.app(si, i2)
    };
    let a = mk_sii(arena);
    let b = mk_sii(arena);
    let tm = arena.app(a, b);
    debug_assert!(arena.is_closed(tm) && term_lam_depth(arena, tm) == 3);
    tm
}

/// Track `70L1` `BUMP1_D3 = B EXP (L_OP FC)` (`d_max = 3`).
pub fn make_bump1_d3(arena: &mut TermArena) -> TermId {
    let b = db_b_comb(arena);
    let ex = db_ut_exp_lam(arena);
    let l = db_l_op(arena);
    let fc = db_fc(arena);
    let lfc = arena.app(l, fc);
    let bex = arena.app(b, ex);
    let tm = arena.app(bex, lfc);
    debug_assert!(arena.is_closed(tm) && term_lam_depth(arena, tm) == 3);
    tm
}

/// Track `70L1` `Small_0COMM_FSLP` (`0`-`COMM` stratified `F`-SLP, `d_max = 6`; preserved `0`-`COMM` under `SKIBC`!).
pub fn make_small_0comm_fslp(arena: &mut TermArena) -> TermId {
    let b1 = make_bump_bf1(arena);
    let v0_a = arena.var(0);
    let ex3 = {
        let e = db_ut_exp_lam(arena);
        db_lift(arena, e, 3)
    };
    let i3 = {
        let id = db_id(arena);
        db_lift(arena, id, 3)
    };
    let ex_i = arena.app(ex3, i3);
    let inner_body = arena.app(v0_a, ex_i);
    let lam_inner = arena.lam(inner_body);
    let sq1 = {
        let v1a = arena.var(1);
        let v1b = arena.var(1);
        let v0 = arena.var(0);
        let a1 = arena.app(v1b, v0);
        let a2 = arena.app(v1a, a1);
        arena.lam(a2)
    };
    let l2_body = arena.app(lam_inner, sq1);
    let lam_l2 = arena.lam(l2_body);
    let sq2 = {
        let v1a = arena.var(1);
        let v1b = arena.var(1);
        let v0 = arena.var(0);
        let a1 = arena.app(v1b, v0);
        let a2 = arena.app(v1a, a1);
        arena.lam(a2)
    };
    let l1_body = arena.app(lam_l2, sq2);
    let lam_l1 = arena.lam(l1_body);
    let tm = arena.app(lam_l1, b1);
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `70L1` `Casc_D3(k, s)` (`d_max = 3`, `R_live <= 4` constant-window `[1, 4]` Boss-1 cascade!).
pub fn make_casc_d3(arena: &mut TermArena, k: usize, s: usize) -> TermId {
    let raw = make_casc_utlc_bf(arena, k.max(1));
    let _ = s;
    compile_to_skibc(arena, raw, false)
}

/// Sprint `69G3` / Track `71D1` `TC_S1Grow(k = 2^{k_p + 1})` (`k_p = 3` -> `TC_S1Grow(k=16)`)!
/// Exact bit-for-bit mirror of `69G3`'s `make_tc_overlap(k_p, "ov_s1grow")`:
/// Track `71D1` caught a silent `f^{-1}(f(1)) != 1` invertibility bug in unfixed `BandSLPSolver`
/// at `TC_S1Grow(k=16) [lifo]` step `1198` (on a `1,017`-bit slot-1 fraction where `wb(1) == w(wa(1))`
/// gives `ANN`, `d = 0`, full `1,200`-step hash `0xdfef740068a79e0c`, `pn = 422, comm = 89`, whereas
/// the one-sided `isolated` child-overlap bug returned `d = +1`, hash `0xebe2964beb0ded79`).
pub fn make_tc_s1grow(arena: &mut TermArena, k_p: usize) -> TermId {
    let mut env: HashMap<String, u32> = HashMap::new();
    let mut rhss: Vec<TermId> = Vec::new();
    let push = |env: &mut HashMap<String, u32>, rhss: &mut Vec<TermId>, nm: &str, rhs: TermId| {
        rhss.push(rhs);
        for v in env.values_mut() {
            *v += 1;
        }
        env.insert(nm.to_string(), 0);
    };

    // push_c("C2", C2); push("C4", app(C2, C2)); push_c("E", EXP)
    let c2_raw = arena.church(2);
    push(&mut env, &mut rhss, "C2", c2_raw);
    let vc2_a = arena.var(env["C2"]);
    let vc2_b = arena.var(env["C2"]);
    let c4_rhs = arena.app(vc2_a, vc2_b);
    push(&mut env, &mut rhss, "C4", c4_rhs);
    let exp_raw = db_ut_exp_lam(arena);
    let exp_rhs = db_lift(arena, exp_raw, env.len() as u32);
    push(&mut env, &mut rhss, "E", exp_rhs);

    let d = env.len() as u32; // d = 3
    let c2_idx = env["C2"];
    let c4_idx = env["C4"];
    let e_idx = env["E"];

    // s_next = lam(app(lift(L_OP, d + 5), app(4, 0)))
    let l_op_s = db_l_op(arena);
    let l_op_s_l = db_lift(arena, l_op_s, d + 5);
    let v4_s = arena.var(4);
    let v0_s = arena.var(0);
    let a40 = arena.app(v4_s, v0_s);
    let s_next_b = arena.app(l_op_s_l, a40);
    let s_next = arena.lam(s_next_b);

    // b_next = lam(app(3, app(app(4, 2), 0)))
    let v3_b = arena.var(3);
    let v4_b = arena.var(4);
    let v2_b = arena.var(2);
    let v0_b = arena.var(0);
    let a42 = arena.app(v4_b, v2_b);
    let a420 = arena.app(a42, v0_b);
    let b_next_b = arena.app(v3_b, a420);
    let b_next = arena.lam(b_next_b);

    // a_next = lam(app(2, app(app(4, 3), 0)))
    let v2_a = arena.var(2);
    let v4_a = arena.var(4);
    let v3_a = arena.var(3);
    let v0_a = arena.var(0);
    let a43 = arena.app(v4_a, v3_a);
    let a430 = arena.app(a43, v0_a);
    let a_next_b = arena.app(v2_a, a430);
    let a_next = arena.lam(a_next_b);

    // sp = lam(app(0, lams(4, apps(0, s_next, b_next, a_next))))
    let v0_k = arena.var(0);
    let sp1 = arena.app(v0_k, s_next);
    let sp2 = arena.app(sp1, b_next);
    let sp3 = arena.app(sp2, a_next);
    let sp_l4 = db_lams(arena, 4, sp3);
    let v0_sp = arena.var(0);
    let sp_body = arena.app(v0_sp, sp_l4);
    let sp = arena.lam(sp_body);

    // p0 = lam(apps(0, lift(L_OP, d + 1), lift(BUMP_BF1, d + 1), lift(BUMP_BF2, d + 1)))
    let l_p0 = db_l_op(arena);
    let l_p0_l = db_lift(arena, l_p0, d + 1);
    let bf1 = make_bump_bf1(arena);
    let bf1_l = db_lift(arena, bf1, d + 1);
    let bf2 = make_bump_bf2(arena);
    let bf2_l = db_lift(arena, bf2, d + 1);
    let v0_p0 = arena.var(0);
    let p0_1 = arena.app(v0_p0, l_p0_l);
    let p0_2 = arena.app(p0_1, bf1_l);
    let p0_3 = arena.app(p0_2, bf2_l);
    let p0 = arena.lam(p0_3);

    // iter_sp(sp)
    let iter_sp = match k_p {
        0 => {
            let vc2 = arena.var(c2_idx);
            arena.app(vc2, sp)
        }
        1 => {
            let vc4 = arena.var(c4_idx);
            arena.app(vc4, sp)
        }
        2 => {
            let vc2 = arena.var(c2_idx);
            let vc4 = arena.var(c4_idx);
            let c4_sp = arena.app(vc4, sp);
            arena.app(vc2, c4_sp)
        }
        _ => {
            let vc4_1 = arena.var(c4_idx);
            let vc4_2 = arena.var(c4_idx);
            let c4_sp = arena.app(vc4_2, sp);
            arena.app(vc4_1, c4_sp)
        }
    };
    let pk = arena.app(iter_sp, p0);

    // f0 = lam(app(2, app(E + 4, app(E + 4, 0))))
    let v2_f0 = arena.var(2);
    let ve1 = arena.var(e_idx + 4);
    let ve2 = arena.var(e_idx + 4);
    let v0_f0 = arena.var(0);
    let e_0 = arena.app(ve2, v0_f0);
    let ee_0 = arena.app(ve1, e_0);
    let f0_b = arena.app(v2_f0, ee_0);
    let f0 = arena.lam(f0_b);

    // fs = apps(C4 + 3, C4 + 3, f0) = app(app(C4 + 3, C4 + 3), f0)
    let vc4_a = arena.var(c4_idx + 3);
    let vc4_b = arena.var(c4_idx + 3);
    let c4_c4 = arena.app(vc4_a, vc4_b);
    let fs = arena.app(c4_c4, f0);

    // cont = lams(3, app(lift(D, d + 3), lam(app(lift(D, d + 4), app(lift(fs, 1), 0)))))
    let d1_raw = db_d(arena);
    let d1 = db_lift(arena, d1_raw, d + 3);
    let d2_raw = db_d(arena);
    let d2 = db_lift(arena, d2_raw, d + 4);
    let fs_l1 = db_lift(arena, fs, 1);
    let v0_c = arena.var(0);
    let fs_0 = arena.app(fs_l1, v0_c);
    let d2_fs0 = arena.app(d2, fs_0);
    let inner_lam = arena.lam(d2_fs0);
    let d1_in = arena.app(d1, inner_lam);
    let cont = db_lams(arena, 3, d1_in);

    let mut body = arena.app(pk, cont);
    while let Some(rhs) = rhss.pop() {
        let lb = arena.lam(body);
        body = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(body));
    body
}


// =============================================================================
// Sprint 72–73 (`v0.9.6`) Highway #10+ Benchmark Builders:
// - `evo_g5_1563 [outer]` (`71H1` / `72B1` / `72D1` `B`-guard chain benchmark)
// - All 4 `72B1` Highway #9 exponential-run breakers (`se4050`, `fi4733`, `ou457`, `li547`)
// - Exact `W14_ClassII_Se2943(s = 0..=6)` parametric ladder (`s == 4` reproduces `2943` verbatim!)
// - `72D1` `#1 maxC` underflow-fragmentation champions (`w14_xover_se_dpn_4274`, `w14_xover_fifo_555`)
// =============================================================================

/// Track `71H1` / `72B1` / `72D1` `evo_g5_1563 [outer]` (`B`-guard chain overhead benchmark;
/// `ast = 61`, `d_max = 15`, `u = 4,000` -> `pn = 3,847`, `unr = 1,735`, `pn_hash = 6ec20b7814440bf7`).
pub fn make_evo_g5_1563(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[1,[[1,1],[[2,0]]]]]],[[[[[[[[[[[2,[1,0]]]]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[[[0,[0]]],[1]]],[[[[[1,[1,0]]]],[[[1,[1,0]]]]],0]]],0]]]]";
    let tm = parse_db_json(arena, DB).expect("valid evo_g5_1563");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `72B1` / `72D1` Highway #9 Breaker #1: `w14_xover_se_dpn_4050 [se_dpn]`
/// (`ast = 543`, `d_max = 33`; period-doubling `460 -> 44,404` flat runs -> `5,281,717` runs at `u = 4,000`!).
pub fn make_h9_break_se4050(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[1]],0],[0]]],[[[[[[[0,1],[0]],0]]],[[[[[[0,[[0],[0]]]],[1]]],0]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[17,[[[[[[[[[1]],0],[0]]],[[19,[2,[[[[[[[0,[[[[[[[[1]],0],[0]]],[1,[[[[[0,[0]]],[1]]],0]]]]]]],[1]]]],[[[1,[[[0,0]],[1]]]]]],1]]],[[[[12],[1]]],0]]]],17]]]],[[[0,0]],[19,0]]]],[18,0]]],[[2,[[[17,0]],0]]]]],[[2,11]]]],[[2,[[15,1],[2,0]]]]]],[2,[[15,1],[2,0]]]]],[[2,[[13,1],[2,0]]]]]],[[2,[[12,3],[2,0]]]]]],[[2,[4,[2,0]]]]]],[[2,[[10,[3,3]],[2,0]]]]]],[[[[[[1,[1,[[1,0]]]]]],[[[1,[[0,1],[2,0]]]]]],9],[[2,[[9,1],[2,0]]]]]]],[[2,[[8,3],[2,0]]]]]],[[2,[[7,1],[2,0]]]]]],[[2,[[6,3],[2,0]]]]]],[[2,[[5,[[[0,0]],1]],[2,0]]]]]],[[[[[[[[[2],0]]],0],[0]]],[[[[[[1]],0],[[[[0,[0]]],[1]]]]],[7,[[[[[0,6]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]]],[[[[[[[[[1]],0],[6]]],[[[[[[[[2,0]]]],0],[0]]],[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],1]]]]],0]]]]],[[0,0]]]],[[[[[[[1]],1],0]],[0]]]]],[[[[[[[[[1]],0],[0]]],[[2,1],[[[[[0,[0]]],[1]]],0]]]]]]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid h9_break_se4050");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `72B1` / `72D1` Highway #9 Breaker #2: `w14_xover_fifo_4733 [fifo]`
/// (`((0,5),(1,2))^{2^k}` alternating runs -> `8,812,804` runs at `u = 4,000`!).
pub fn make_h9_break_fi4733(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[22,[[23,[1,[[[[[3,[1,0]]]],[[2,1]]],6]]]]]],[26,0]]],[25,0]]],[24,0]]],[[[[[2,0]],[0]],[22,0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[[0],[2,1]]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[9,[8,[[[10,2],0]]]],0]]]]],[[[[0,0]]],[15,0]]]],[14,0]]],[13,0]]],[12,[[[0,0]],[[3,0]]]]]],[[[[0,0]],11],0]]],[10,0]]],[[1],[[[[1,0]]],8]]]],[[[1,[4,0]]]]]],[5,[[[0,0]]]]],0]]],[[4,[[[[[[[[[1,0]]],[[[[[[0,[0]]],[1]]],[[[[[1,[[[[[[[1]],0],[0]]],[1,[[[[[0,[0]]],[1]]],0]]]]]]],[[[[[1]],0],11]]],0]]]],0]],1],0]]]]],[[[[3],[[[[[[[[[[[0,0]],2],0],[[[2,1],0]]]]]],[[[1]],0]],[0]]]],[[[[[[0,[0]]],[1]],[[[0,[0]]],[1]]]],0]]]]],[[0,0]]]],0]],[[[[[0],[0,[0,0]]]],[1]]]]],[[[[[[[[[[[[1]],0],[0]]],[2,[[[[[0,[0]]],[1]]],0]]]]]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid h9_break_fi4733");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `72B1` / `72D1` Highway #9 Breaker #3: `w14_xover_outer_457 [outer]`
/// (exact `2^k` alternating-run doubling -> `57,346` runs at `u = 4,000`!).
pub fn make_h9_break_ou457(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0,0]]],[[[[[[[[[[[[[15,[[16,[1,[[[[[1,[1,0]]]],[[[1,[[[0,0]],[1]]]]]],0]]]]]],[[17,17],0]]],[[[[1,[0]],[0]],[15,[15,0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],2],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]]],[[[[[[[[[[1]],0],[0]]],[[[[9,3],[8,[[9,3],2]]],1],[[[[[0,[0]]],[1]]],0]]]]]]]]],[11,0]]],[10,0]]],[9,0]]],[8,0]]],[7,5]]],[[[[2,[1,[4,0]]]]]]]],[[[[[[1,0]]],[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]]],0]]]],[[[[[[[1]],0],[3,2]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]]],[[0,0]]]],[[[[[1]],0],[0]]]]],[[[[[2,0]],0]]]]],[0,0]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid h9_break_ou457");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `72B1` / `72D1` Highway #9 Breaker #4: `w14_xover_lifo_547 [lifo]`
/// (`+32` block growth -> `14,034` runs at `u = 4,000`!).
pub fn make_h9_break_li547(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[22,[[23,[1,[[[[[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[1,[[[0,0]],[1]]]]]],0]]]]]],[25,0]]],[24,0]]],[23,0]]],[22,0]]],[[[1,[0]],[20,0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,2]],0]]]]],[[[[9,[8,[9,1]]],0]]]]],[13,0]]],[12,0]]],[11,0]]],[10,0]]],[9,0]]],[8,0]]],[7,6]]],[[[3,[1,0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[1]],0],[0]]],[[[[[[1]],0],[0]]],[[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]]]]],[[[[[[[1]],0],[0]]],[[[[[[1]],0],[0]]],[[[[[[1]],0],[0]]],[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid h9_break_li547");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `71A1` / `72B1` / `72D1` parametric `W14_ClassII_Se2943(s)` ladder (`s = 0..=6`;
/// `s == 4` reproduces `w14_xover_se_dpn_2943` verbatim!).
pub fn make_w14_classii_se2943(arena: &mut TermArena, s: usize) -> TermId {
    let base = make_w14_xover_se_dpn_2943(arena);
    let mut lets: Vec<TermId> = Vec::with_capacity(33);
    let mut cur = base;
    while let TermNode::App(f, rhs) = arena.get(cur) {
        if let TermNode::Lam(inner) = arena.get(f) {
            lets.push(rhs);
            cur = inner;
        } else {
            break;
        }
    }
    assert_eq!(lets.len(), 33, "Expected 33 let-bindings in w14_xover_se_dpn_2943");
    let body_s4 = cur;
    let mut new_lets: Vec<TermId> = lets[..29].to_vec();
    for j in 0..s {
        let vf = arena.var((28 + j) as u32);
        let v0 = arena.var(0);
        let ap = arena.app(vf, v0);
        new_lets.push(ap);
    }
    let delta: i32 = (s as i32) - 4;
    fn shift_body(arena: &mut TermArena, tid: TermId, cutoff: u32, delta: i32) -> TermId {
        match arena.get(tid) {
            TermNode::Var(k) => {
                if k == cutoff {
                    arena.var(cutoff)
                } else if k > cutoff {
                    arena.var(((k as i32) + delta) as u32)
                } else {
                    arena.var(k)
                }
            }
            TermNode::Lam(b) => {
                let b2 = shift_body(arena, b, cutoff + 1, delta);
                arena.lam(b2)
            }
            TermNode::App(f, a) => {
                let f2 = shift_body(arena, f, cutoff, delta);
                let a2 = shift_body(arena, a, cutoff, delta);
                arena.app(f2, a2)
            }
        }
    }
    let mut res = shift_body(arena, body_s4, 0, delta);
    for &rhs in new_lets.iter().rev() {
        let lb = arena.lam(res);
        res = arena.app(lb, rhs);
    }
    debug_assert!(arena.is_closed(res));
    res
}

/// Track `72D1` Global `#1 maxC` underflow-fragmentation champion: `w14_xover_se_dpn_4274 [se_dpn]`
/// (uncoalesced `H10` hit `maxC = 13` via `0^k`-ladder fragmentation; `H10+` coalesces cleanly!).
pub fn make_h10_maxc_se4274(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[[[[[[[[[[[2,[[[[[[0,0]]],0],[[[[[[[1,0]],[[[[[[[[[[[[[[[[1,[1,0]]]],[[[1,[[[0,0]],[16]]]]]],[[1,0]]],[0]]],[1]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]],[[0,[[[[[1]],10],0]]],[[[[7,11]],[2,[[[[[0,7]],[1]]],0]]]]]],0]]],[[[[[[[[[[1,[1,0]]]],[[[1,[[[0,0]],[1]]]]]],[[1,0]]],[0]]],[1]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]],[[[[[[[[0,[0]]],0],[0]]],[[[1,[[[[[[1,1],1]]]],[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[[[0],0]]]]],0]]]]]]]],[[[1,[1,[[[[[3,0]],[[0],[2,1]]],0]]]]]]]]]]]]]]],[[[0,[[[[[[0,0]],[[[[1]],0],[0]]]],[[[[[[1]],0],[0]]],[[[[[[1]],0],[0]]],[[[[[[1],0]],[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]],[[[[[0,[[[[[[[1]],0],[0]]],[[0],[[[[[0,[0]]],[1]]],0]]]]]],[1]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]]],[[[[[[[1]],0],[[0,[0]]]]],[[[[[[1]],0],[0]]],[[[[[[1]],0],[0]]],[0]]]]]]]],[[[[[0,0]],[[[[0,0]],[[[4,4],[[3,[4,0]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,[0,[[[[[[[[[[1]],0],[0]],[[[[[[[[2,0]],0]]],[[[1,0]]]],0]]]],[[1,[[[[0,[0]]],[1]]]],0]]],[[[[[[[1,0]]],[[[[[[1,0]]],[[[1,0]]]],[[[[[0,[0]]],[1]]],0]]]],0]],0]]]]]]],[[[1,[1,0]]]]]],[0]]],[0]]";
    let tm = parse_db_json(arena, DB).expect("valid h10_maxc_se4274");
    debug_assert!(arena.is_closed(tm));
    tm
}

/// Track `72D1` `FullAudit` `#1 maxC` champion: `w14_xover_fifo_555 [fifo]`
/// (uncoalesced `H10_FullAudit` hit `maxC = 15`; reaches normal form at `u = 1,132`!).
pub fn make_h10_maxc_fi555(arena: &mut TermArena) -> TermId {
    const DB: &str = "[[[0,0]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[17,1],0],[[[1,[0,14]]]]]],[[5,4],[[5,4],[[5,4],13]]]]],[[0,[1,[[[[[[[[1,0]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]],0]],[0,[2,[[0,[3,[[0,[4,[[0,[5,[[0,[6,7]]]]]]]]]]]]]]]]]]]]],[[[[[[[0,0]],[[[[[1]],0],[0]]]],[[6,5],[2,[13,0]]]]]]]]],[[6,[11,[8,0]]]]]],[[0]]]],[[1]]]],[[[[[0,2],1]]]]]],[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]]]],[[[[[[[1]],0],[0]]],[[[[[0,0]],[[[[1]],0],[0]]]],[[[[[[[1,0]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]],0]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]],[[[[[[[1]],0],[0]]],[[[[0,[0]]]],[[[1,[[[[[1,0]]],[[[[[[[0,0]]],[0,[0]]]],[1]]]],0]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]],[[[[[1,[1,0]]]],[[[1,[[0,1],[[1,0]]]]]]],[[0,0]]]]],[[[[[[1,0]]],[[[[[0,[0]]],[1]]],0]],[0]]]]],[[0,0]]]],1]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[[[2,0],[1,0]]]]]]],[[[1,[[1,1],[[2,0]]]]]]]],[1,1]]],[[[1,[1,[1,0]]]]]]],[[[1,[1,0]]]]]]";
    let tm = parse_db_json(arena, DB).expect("valid h10_maxc_fi555");
    debug_assert!(arena.is_closed(tm));
    tm
}
