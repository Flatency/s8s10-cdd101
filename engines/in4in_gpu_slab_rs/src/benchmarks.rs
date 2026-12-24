//! Canonical torture benchmark term constructors + `DeadFan_k` + `FC{r}_4step` for `in4in_gpu_slab_rs`.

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
