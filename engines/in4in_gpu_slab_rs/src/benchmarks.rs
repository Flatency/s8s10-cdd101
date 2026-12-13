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
