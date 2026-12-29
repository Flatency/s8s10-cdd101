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
